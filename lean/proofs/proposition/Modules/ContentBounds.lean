import TrapezoidBound

open MeasureTheory Complex Polynomial Set

namespace Bergman

noncomputable def contentSq (S : Set ℂ) : ℝ :=
  sInf {value : ℝ | ∃ p : Polynomial ℂ, p.natDegree≤1 ∧
    value = ∫ z in S, ‖star z-p.eval z‖^2}

theorem contentSq_le_const (S : Set ℂ) (center : ℂ) :
    contentSq S ≤ ∫ z in S, ‖z-center‖^2 := by
  unfold contentSq
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro x ⟨p,_,rfl⟩
    exact integral_nonneg (fun z => sq_nonneg _)
  · refine ⟨C (star center),by simp,?_⟩
    apply integral_congr_ae
    filter_upwards [] with z
    simp only [eval_C,←star_sub,norm_star]

theorem trapezoid_content_lower : (65/378:ℝ) ≤ contentSq trapezoid :=
  trapezoid_sInf_lower


end Bergman
