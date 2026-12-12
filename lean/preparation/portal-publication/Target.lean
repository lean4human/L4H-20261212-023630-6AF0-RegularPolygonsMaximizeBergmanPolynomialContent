import Mathlib

def wishpool_target_prop : Prop :=
  let isConvexPolygon (n : ℕ) (Ω : Set ℂ) : Prop :=
    ∃ vertices : Fin n → ℂ,
      Function.Injective vertices ∧
        (∀ i : Fin n, vertices i ∉ convexHull ℝ {z : ℂ | ∃ j : Fin n, j ≠ i ∧ z = vertices j}) ∧
        Ω = interior (convexHull ℝ (Set.range vertices))
  let isRegularPolygon (n : ℕ) (Ω : Set ℂ) : Prop :=
    ∃ (center : ℂ) (radius phase : ℝ), 0 < radius ∧
      Ω = interior (convexHull ℝ (Set.range fun i : Fin n =>
        center + Complex.ofReal radius *
          Complex.exp (Complex.ofReal (phase + 2 * Real.pi * (i.val : ℝ) / (n : ℝ)) *
            Complex.I)))
  let rho (N : ℕ) (Ω : Set ℂ) : ℝ :=
    sInf {value : ℝ | ∃ p : Polynomial ℂ, p.natDegree ≤ N ∧
      value = MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume Ω)
        (fun z : ℂ => ‖star z - p.eval z‖ ^ 2)}
  ∀ (n N : ℕ), 3 ≤ n → 0 < N →
    ∃ R : Set ℂ, isConvexPolygon n R ∧ MeasureTheory.volume R = 1 ∧
      isRegularPolygon n R ∧
      ∀ Ω : Set ℂ, isConvexPolygon n Ω → MeasureTheory.volume Ω = 1 →
        rho N Ω ≤ rho N R ∧ (rho N Ω = rho N R ↔ isRegularPolygon n Ω)
