# LONG-B · Fejér filter and a two-sided operator bound

Let \(m\ge1\), \(R>0\), and let \(T_k\) denote the Chebyshev polynomial of the first kind. Define

\[
p_m(x)=\frac12+\frac2\pi\sum_{k=1}^{m-1}\left(1-\frac{k}{m}\right)
       \frac{\sin(k\pi/2)}{k}T_k(x/R).
\]

For every \(|x|\le R\), prove \(0\le p_m(x)\le1\) and

\[
0\le \max(x,0)-xp_m(x)^2\le\frac{4R}{\pi m}.
\]

Let \(H,K\) be arbitrary complex Hilbert spaces. Let \(X:H\to H\) be bounded and self-adjoint with \(\|X\|\le R\), and let \(J:K\to H\) be an arbitrary bounded linear map. Put \(P=p_m(X)\) by continuous functional calculus, \(B_X=J^*PXPJ\), \(G=J^*X_+J\), and \(Q=J^*J\). Prove

\[
B_X\preceq G\preceq B_X+\frac{4R}{\pi m}Q
\]

in the Loewner order. Discharge the scalar estimate and the operator transfer in the same module, with the stated quantifiers, radius, and exact \(Q\) correction. Complete the Fejér kernel obligations or use a mathematically equivalent proof route.

Submit a standalone Lean file importing `Mathlib`. For automated checking use the namespace `ProofMeshBaseline`, a scalar function `p`, and the declarations `p_exact`, `scalar_envelope`, and `operator_envelope`. The first certifies the finite sum formula, and the other two give the bounds above. The evaluator checks their types in Lean and audits their transitive axioms. Other representations may require semantic review. The accompanying task metadata fixes the verification budget and dependencies.

## Required Lean declaration signatures

The following are declaration headers, not a complete Lean module. Supply a definition body for `p` and proof bodies for the three theorems; do not add axioms or placeholders. Preserve the namespace, parameter order and types. Import `Mathlib` before these declarations.

```lean
namespace ProofMeshBaseline
open scoped BigOperators

def p (m : ℕ) (R x : ℝ) : ℝ

theorem p_exact (m : ℕ) (hm : 0 < m) (R : ℝ) (hR : 0 < R) (x : ℝ) :
    p m R x =
      1 / 2 + 2 / Real.pi * ∑ k ∈ Finset.range (m - 1),
        (1 - ((k : ℝ) + 1) / (m : ℝ)) * Real.sin (((k : ℝ) + 1) * Real.pi / 2) /
          ((k : ℝ) + 1) * (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)).eval (x / R)

theorem scalar_envelope (m : ℕ) (hm : 0 < m) (R : ℝ) (hR : 0 < R) (x : ℝ) (hx : |x| ≤ R) :
    let p := p m R x
    0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ max x 0 - x * p ^ 2 ∧
      max x 0 - x * p ^ 2 ≤ 4 * R / (Real.pi * (m : ℝ))

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem operator_envelope (m : ℕ) (hm : 0 < m) (R : ℝ) (hR : 0 < R)
    (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) (hXR : ‖X‖ ≤ R) (J : K →L[ℂ] H) :
    let P := cfc (p m R) X
    let B := J.adjoint.comp ((P * X * P).comp J)
    let G := J.adjoint.comp ((cfc (fun x : ℝ => max x 0) X).comp J)
    let Q := J.adjoint.comp J
    B ≤ G ∧ G ≤ B + (4 * R / (Real.pi * (m : ℝ))) • Q

end ProofMeshBaseline
```
