import SquareGeometry
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Set MeasureTheory Complex intervalIntegral
open scoped ENNReal

namespace Bergman

theorem axis_preimage (a : ℝ) :
    (Complex.measurableEquivRealProd : ℂ→ℝ×ℝ) ⁻¹' (Ioo (-a) a ×ˢ Ioo (-a) a) = axisSquare a := rfl

theorem axis_volume (a : ℝ) (ha : 0<a) : volume (axisSquare a) = ENNReal.ofReal (4*a^2) := by
  rw [←axis_preimage]
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet]
  change (volume : Measure ℝ).prod volume (Ioo (-a) a ×ˢ Ioo (-a) a) = _
  rw [Measure.prod_prod,Real.volume_Ioo,←ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

theorem axis_integrable (a : ℝ) (_ha : 0<a) {f : ℂ→ℝ} (hf : Continuous f) : IntegrableOn f (axisSquare a) := by
  have hs : axisSquare a ⊆ Metric.closedBall (0:ℂ) (2*a) := by
    intro z hz
    change z.re∈Ioo (-a) a ∧ z.im∈Ioo (-a) a at hz
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (norm_le_abs_re_add_abs_im z).trans
    have h := add_le_add (abs_le.mpr ⟨hz.1.1.le,hz.1.2.le⟩) (abs_le.mpr ⟨hz.2.1.le,hz.2.2.le⟩)
    linarith
  exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hs

theorem axis_integral_prod (a : ℝ) (f g : ℝ→ℝ) :
    ∫ z in axisSquare a, f z.re*g z.im = (∫ x in Ioo (-a) a, f x)*(∫ y in Ioo (-a) a, g y) := by
  have he := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding (fun z : ℝ×ℝ => f z.1*g z.2)
    (Ioo (-a) a ×ˢ Ioo (-a) a)
  rw [axis_preimage] at he
  change (∫ z in axisSquare a, f z.re*g z.im) = _ at he
  rw [he]
  exact setIntegral_prod_mul f g _ _

theorem interval_square_moment (a : ℝ) (ha : 0<a) : ∫ x in Ioo (-a) a, x^2 = 2*a^3/3 := by
  rw [←integral_Ioc_eq_integral_Ioo,←integral_of_le (show -a≤a by linarith),integral_pow]
  norm_num
  ring

theorem interval_square_length (a : ℝ) (ha : 0<a) : ∫ _x in Ioo (-a) a, (1:ℝ) = 2*a := by
  rw [←integral_Ioc_eq_integral_Ioo,←integral_of_le (show -a≤a by linarith),intervalIntegral.integral_const]
  simp
  ring

theorem axis_moment (a : ℝ) (ha : 0<a) : ∫ z in axisSquare a, ‖z‖^2 = 8*a^4/3 := by
  have h (z : ℂ) : ‖z‖^2=z.re^2+z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
  simp_rw [h]
  rw [integral_add (axis_integrable a ha (by fun_prop)) (axis_integrable a ha (by fun_prop))]
  have h₁ : (∫ z in axisSquare a, z.re^2) = (2*a^3/3)*(2*a) := by
    have h := axis_integral_prod a (fun x => x^2) (fun _=>1)
    simpa only [mul_one,interval_square_moment a ha,interval_square_length a ha] using h
  have h₂ : (∫ z in axisSquare a, z.im^2) = (2*a)*(2*a^3/3) := by
    have h := axis_integral_prod a (fun _=>1) (fun y => y^2)
    simpa only [one_mul,interval_square_moment a ha,interval_square_length a ha] using h
  rw [h₁,h₂]
  ring

theorem axis_moment_of_volume_one (a : ℝ) (ha : 0<a) (hv : volume (axisSquare a)=1) :
    ∫ z in axisSquare a, ‖z‖^2 = (1/6:ℝ) := by
  rw [axis_volume a ha] at hv
  have hs := congrArg ENNReal.toReal hv
  rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_one] at hs
  have hsa : a^2=1/4 := by linarith
  rw [axis_moment a ha,show a^4=(a^2)^2 by ring,hsa]
  norm_num


end Bergman
