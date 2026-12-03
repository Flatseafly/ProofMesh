
namespace ProofMeshBenchmarkContract
open scoped BigOperators

theorem exact_polynomial (m : ℕ) (hm : 0 < m) (R : ℝ) (hR : 0 < R) (x : ℝ) :
    _root_.ProofMeshBaseline.p m R x =
      1 / 2 + 2 / Real.pi * ∑ k ∈ Finset.range (m - 1),
        (1 - ((k : ℝ) + 1) / (m : ℝ)) * Real.sin (((k : ℝ) + 1) * Real.pi / 2) /
          ((k : ℝ) + 1) * (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)).eval (x / R) :=
  _root_.ProofMeshBaseline.p_exact m hm R hR x

theorem scalar_bounds (m : ℕ) (hm : 0 < m) (R : ℝ) (hR : 0 < R) (x : ℝ) (hx : |x| ≤ R) :
    let p := _root_.ProofMeshBaseline.p m R x
    0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ max x 0 - x * p ^ 2 ∧
      max x 0 - x * p ^ 2 ≤ 4 * R / (Real.pi * (m : ℝ)) :=
  _root_.ProofMeshBaseline.scalar_envelope m hm R hR x hx

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem operator_bounds (m : ℕ) (hm : 0 < m) (R : ℝ) (hR : 0 < R)
    (X : H →L[ℂ] H) (hX : IsSelfAdjoint X) (hXR : ‖X‖ ≤ R) (J : K →L[ℂ] H) :
    let P := cfc (_root_.ProofMeshBaseline.p m R) X
    let B := J.adjoint.comp ((P * X * P).comp J)
    let G := J.adjoint.comp ((cfc (fun x : ℝ => max x 0) X).comp J)
    let Q := J.adjoint.comp J
    B ≤ G ∧ G ≤ B + (4 * R / (Real.pi * (m : ℝ))) • Q :=
  _root_.ProofMeshBaseline.operator_envelope m hm R hR X hX hXR J

end ProofMeshBenchmarkContract
