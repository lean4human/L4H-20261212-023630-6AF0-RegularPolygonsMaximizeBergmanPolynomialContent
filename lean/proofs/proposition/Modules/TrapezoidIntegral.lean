import TrapezoidGeometry
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Set MeasureTheory Complex
open scoped ENNReal

namespace Bergman

noncomputable section

def trapProd : Set (ℝ×ℝ) := {z | 0<z.2 ∧ z.2<1 ∧ -(2-z.2)/3<z.1 ∧ z.1<(2-z.2)/3}

theorem trapProd_preimage : (Complex.measurableEquivRealProd : ℂ→ℝ×ℝ) ⁻¹' trapProd = trapezoid := by
  ext z
  change (0<z.im ∧ z.im<1 ∧ -(2-z.im)/3<z.re ∧ z.re<(2-z.im)/3) ↔
    0<z.im ∧ z.im<1 ∧ 3*z.re+z.im<2 ∧ -3*z.re+z.im<2
  constructor <;> rintro ⟨h0,h1,h2,h3⟩ <;> exact ⟨h0,h1,by linarith,by linarith⟩

theorem trapProd_open : IsOpen trapProd := by
  have h0 : IsOpen {z : ℝ×ℝ | 0<z.2} := isOpen_lt continuous_const continuous_snd
  have h1 : IsOpen {z : ℝ×ℝ | z.2<1} := isOpen_lt continuous_snd continuous_const
  have h2 : IsOpen {z : ℝ×ℝ | -(2-z.2)/3<z.1} := isOpen_lt (by fun_prop) continuous_fst
  have h3 : IsOpen {z : ℝ×ℝ | z.1<(2-z.2)/3} := isOpen_lt continuous_fst (by fun_prop)
  exact h0.inter (h1.inter (h2.inter h3))

theorem trapProd_bdd : trapProd ⊆ Icc (-1:ℝ) 1 ×ˢ Icc (0:ℝ) 1 := by
  rintro ⟨x,y⟩ ⟨h0,h1,h2,h3⟩
  exact ⟨⟨by linarith,by linarith⟩,⟨h0.le,h1.le⟩⟩

theorem trapezoid_integrable {f : ℂ→ℝ} (hf : Continuous f) : IntegrableOn f trapezoid := by
  have hsub : trapezoid ⊆ Metric.closedBall (0:ℂ) 2 := by
    intro z hz
    rcases hz with ⟨hz0,hz1,hzp,hzm⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (Complex.norm_le_abs_re_add_abs_im z).trans
    rw [abs_of_nonneg hz0.le]
    have h : |z.re|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
    linarith
  exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hsub

theorem integral_trapezoid (F : ℝ→ℝ→ℝ) (hF : Continuous (fun z : ℝ×ℝ => F z.1 z.2)) :
    ∫ z in trapezoid, F z.re z.im =
      ∫ y in Ioo (0:ℝ) 1, ∫ x in Ioo (-(2-y)/3) ((2-y)/3), F x y := by
  have he := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding (fun z : ℝ×ℝ => F z.1 z.2) trapProd
  rw [trapProd_preimage] at he
  change (∫ z in trapezoid, F z.re z.im) = _ at he
  rw [he,←integral_indicator trapProd_open.measurableSet]
  have hint : Integrable (trapProd.indicator fun z : ℝ×ℝ => F z.1 z.2) (volume : Measure (ℝ×ℝ)) :=
    ((hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set trapProd_bdd).integrable_indicator trapProd_open.measurableSet
  change Integrable _ ((volume : Measure ℝ).prod (volume : Measure ℝ)) at hint
  change (∫ z, trapProd.indicator (fun z : ℝ×ℝ => F z.1 z.2) z ∂(volume : Measure ℝ).prod volume) = _
  rw [integral_prod_symm _ hint,←integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards [] with y
  by_cases hy : y ∈ Ioo (0:ℝ) 1
  · rw [indicator_of_mem hy,←integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards [] with x
    have hx : (x,y)∈trapProd ↔ x∈Ioo (-(2-y)/3) ((2-y)/3) := by
      change (0<y ∧ y<1 ∧ -(2-y)/3<x ∧ x<(2-y)/3) ↔ _
      simp [hy.1,hy.2]
    by_cases h : x∈Ioo (-(2-y)/3) ((2-y)/3)
    · rw [indicator_of_mem (hx.mpr h),indicator_of_mem h]
    · rw [indicator_of_notMem (hx.not.mpr h),indicator_of_notMem h]
  · rw [indicator_of_notMem hy]
    have hzero : ∀ x : ℝ, trapProd.indicator (fun z : ℝ×ℝ => F z.1 z.2) (x,y)=0 := by
      intro x
      apply indicator_of_notMem
      intro hxy
      exact hy ⟨hxy.1,hxy.2.1⟩
    simp [hzero]


end
end Bergman
