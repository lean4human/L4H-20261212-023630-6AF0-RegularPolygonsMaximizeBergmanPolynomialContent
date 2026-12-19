import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

open Set Complex

namespace Bergman

noncomputable section

def vertex : Fin 4 → ℂ := ![⟨-2/3,0⟩,⟨2/3,0⟩,⟨1/3,1⟩,⟨-1/3,1⟩]

def trapezoidClosed : Set ℂ := {z | 0≤z.im ∧ z.im≤1 ∧ 3*z.re+z.im≤2 ∧ -3*z.re+z.im≤2}

def trapezoid : Set ℂ := {z | 0<z.im ∧ z.im<1 ∧ 3*z.re+z.im<2 ∧ -3*z.re+z.im<2}

theorem trapezoidClosed_convex : Convex ℝ trapezoidClosed := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx0,hx1,hxp,hxm⟩
  rcases hy with ⟨hy0,hy1,hyp,hym⟩
  simp only [trapezoidClosed,mem_ofPred_eq,add_re,add_im,smul_re,smul_im,smul_eq_mul]
  constructor
  · positivity
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hx1 ha,mul_le_mul_of_nonneg_left hy1 hb]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hxp ha,mul_le_mul_of_nonneg_left hyp hb]
  · nlinarith [mul_le_mul_of_nonneg_left hxm ha,mul_le_mul_of_nonneg_left hym hb]

theorem hull_eq_trapezoidClosed : convexHull ℝ (range vertex) = trapezoidClosed := by
  apply Subset.antisymm
  · apply convexHull_min _ trapezoidClosed_convex
    rintro _ ⟨i,rfl⟩
    fin_cases i <;> norm_num [vertex,trapezoidClosed]
  · intro z hz
    rcases hz with ⟨hy0,hy1,hxp,hxm⟩
    let t : ℝ := (1+3*z.re/(2-z.im))/2
    have hd : 0<2-z.im := by linarith
    have ht0 : 0≤t := by
      dsimp [t]
      have h : -1≤3*z.re/(2-z.im) := (le_div_iff₀ hd).2 (by linarith)
      linarith
    have ht1 : t≤1 := by
      dsimp [t]
      have h : 3*z.re/(2-z.im)≤1 := (div_le_iff₀ hd).2 (by linarith)
      linarith
    let H := convexHull ℝ (range vertex)
    have hv (i:Fin 4) : vertex i∈H := subset_convexHull ℝ _ (mem_range_self i)
    have hbot := (convex_convexHull ℝ (range vertex)) (hv 0) (hv 1) (show 0≤1-t by linarith) ht0 (show 1-t+t=1 by ring)
    have htop := (convex_convexHull ℝ (range vertex)) (hv 3) (hv 2) (show 0≤1-t by linarith) ht0 (show 1-t+t=1 by ring)
    have hp := (convex_convexHull ℝ (range vertex)) hbot htop (show 0≤1-z.im by linarith) hy0 (show 1-z.im+z.im=1 by ring)
    have he : (1-z.im) • ((1-t) • vertex 0+t • vertex 1)+z.im • ((1-t) • vertex 3+t • vertex 2)=z := by
      apply Complex.ext <;> norm_num [vertex,add_re,add_im,smul_re,smul_im]
      · have ht : 2*t*(2-z.im)=(2-z.im)+3*z.re := by
          dsimp [t]
          field_simp
        nlinarith [ht]
      · ring
    exact he ▸ hp

abbrev plusForm : ℂ →L[ℝ] ℝ := (3:ℝ) • reCLM + imCLM
abbrev minusForm : ℂ →L[ℝ] ℝ := (-3:ℝ) • reCLM + imCLM

theorem plusForm_surj : Function.Surjective plusForm := by
  intro x
  refine ⟨⟨0,x⟩,?_⟩
  simp

theorem minusForm_surj : Function.Surjective minusForm := by
  intro x
  refine ⟨⟨0,x⟩,?_⟩
  simp

theorem interior_trapezoidClosed : interior trapezoidClosed = trapezoid := by
  have hclosed : trapezoidClosed = im ⁻¹' Icc 0 1 ∩ plusForm ⁻¹' Iic 2 ∩ minusForm ⁻¹' Iic 2 := by
    ext z
    simp [trapezoidClosed,and_assoc]
  have hopen : trapezoid = im ⁻¹' Ioo 0 1 ∩ plusForm ⁻¹' Iio 2 ∩ minusForm ⁻¹' Iio 2 := by
    ext z
    simp [trapezoid,and_assoc]
  have hp : IsOpenMap (plusForm : ℂ→ℝ) := LinearMap.isOpenMap_of_finiteDimensional plusForm.toLinearMap plusForm_surj
  have hm : IsOpenMap (minusForm : ℂ→ℝ) := LinearMap.isOpenMap_of_finiteDimensional minusForm.toLinearMap minusForm_surj
  rw [hclosed,hopen,interior_inter,interior_inter,interior_preimage_im,interior_Icc,
    ← hp.preimage_interior_eq_interior_preimage plusForm.continuous,
    ← hm.preimage_interior_eq_interior_preimage minusForm.continuous,interior_Iic]

theorem trapezoid_hull : trapezoid = interior (convexHull ℝ (range vertex)) := by
  rw [hull_eq_trapezoidClosed,interior_trapezoidClosed]

def supportForm (i : Fin 4) : ℂ →L[ℝ] ℝ :=
  ![(-1:ℝ) • reCLM + (-2:ℝ) • imCLM, reCLM + (-2:ℝ) • imCLM,
    reCLM + (2:ℝ) • imCLM, (-1:ℝ) • reCLM + (2:ℝ) • imCLM] i

theorem vertex_injective : Function.Injective vertex := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exfalso; all_goals
    norm_num [vertex,Complex.ext_iff] at hij

theorem vertex_extreme (i : Fin 4) : vertex i ∉ convexHull ℝ {z : ℂ | ∃ j : Fin 4, j≠i ∧ z=vertex j} := by
  let f := supportForm i
  have h (j : Fin 4) (hj : j≠i) : f (vertex j) ≤ f (vertex i) - 1/3 := by
    fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [f,supportForm,vertex]
  have hs : {z : ℂ | ∃ j : Fin 4, j≠i ∧ z=vertex j} ⊆ {z | f z≤f (vertex i)-1/3} := by
    rintro _ ⟨j,hj,rfl⟩
    exact h j hj
  have hc : Convex ℝ {z | f z≤f (vertex i)-1/3} := convex_halfSpace_le f.toLinearMap.isLinear _
  intro hv
  have hh := convexHull_min hs hc hv
  change f (vertex i) ≤ f (vertex i)-1/3 at hh
  linarith


end
end Bergman
