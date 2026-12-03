"""Read the operator's offline signature index without opening files on member requests."""

import json
import re
from itertools import chain, islice
from pathlib import Path

from .guard import is_base_import


PAGE_BYTES = 8192
MAX_OFFSET = 2**63 - 1
MODULE_NAME = re.compile(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*")


def extension_module(name):
    return (isinstance(name, str) and len(name) <= 256 and MODULE_NAME.fullmatch(name)
            and not is_base_import(name) and name.split(".")[0] not in {"Init", "Lean", "Std", "Lake"})


def json_bytes(value):
    return len(json.dumps(value, ensure_ascii=False).encode("utf-8"))


class SignatureIndex:
    def __init__(self, path=None):
        self.revision = None
        self.modules = {}
        if path is None:
            return
        catalog = json.loads(Path(path).read_text(encoding="utf-8"))
        if not isinstance(catalog, dict) or catalog.keys() != {"revision", "modules"}:
            raise ValueError("expected revision and modules in signature index")
        revision = catalog["revision"]
        if not isinstance(revision, str) or not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]{0,127}", revision):
            raise ValueError("invalid signature index revision")
        self.revision = revision
        if not isinstance(catalog["modules"], dict):
            raise ValueError("expected signature index modules")
        for module, declarations in catalog["modules"].items():
            if not extension_module(module) or not isinstance(declarations, list):
                raise ValueError("invalid signature index module")
            rows = []
            for decl in declarations:
                if not isinstance(decl, dict) or decl.keys() != {"name", "type"}:
                    raise ValueError("expected a declaration name and type")
                name, typ = decl["name"], decl["type"]
                if (not isinstance(name, str) or not 0 < len(name.encode()) <= 1024
                        or not isinstance(typ, str) or not typ.strip()):
                    raise ValueError("invalid declaration in signature index")
                row = dict(module=module, name=name, type=typ)
                rows.append((row, json_bytes(row)))
            self.modules[module] = sorted(rows, key=lambda item: item[0]["name"])

    def page(self, allowed, target, module_name, offset):
        if type(offset) is not int or not 0 <= offset <= MAX_OFFSET:
            raise ValueError("offset must be a nonnegative 63-bit integer")
        if module_name is not None:
            if not extension_module(module_name) or module_name == target or module_name not in allowed:
                raise PermissionError("module is outside the task signature scope")
            if module_name not in self.modules:
                raise ValueError("no signature index registered for this module")
            modules = [module_name]
        else:
            modules = sorted((set(allowed) & self.modules.keys()) - {target})
        page = dict(revision=self.revision, signatures=[], next_offset=None)
        total = sum(len(self.modules[module]) for module in modules)
        if offset >= total:
            return page
        rows = chain.from_iterable(self.modules[module] for module in modules)
        empty_bytes = json_bytes(page)  # Includes [] and the four bytes for null.
        rows_bytes = 0
        for index, (row, size) in enumerate(islice(rows, offset, None), start=offset):
            cursor = index + 1 if index + 1 < total else None
            header_bytes = empty_bytes - len("null") + json_bytes(cursor)
            if header_bytes + size > PAGE_BYTES:
                row = dict(row, type=None, type_omitted="byte_limit")
                size = json_bytes(row)
            added = size + (2 if page["signatures"] else 0)
            if header_bytes + rows_bytes + added > PAGE_BYTES:
                break  # The previous row already set the cursor for this page.
            page["signatures"].append(row.copy())
            page["next_offset"] = cursor
            rows_bytes += added
        return page
