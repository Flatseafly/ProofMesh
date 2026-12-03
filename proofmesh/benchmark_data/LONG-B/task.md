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
