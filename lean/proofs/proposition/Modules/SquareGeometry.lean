import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

open Set Complex
open scoped ComplexOrder

namespace Bergman
noncomputable section

def axisSquare (a : ℝ) : Set ℂ := Ioo (-a) a ×ℂ Ioo (-a) a

def axisVertices (a : ℝ) : Fin 4 → ℂ :=
  ![⟨a,a⟩,⟨-a,a⟩,⟨-a,-a⟩,⟨a,-a⟩]

theorem axis_interior (a : ℝ) (ha : 0 < a) :
    interior (convexHull ℝ (Set.range (axisVertices a))) = axisSquare a := by
  have hr : Set.range (axisVertices a) = ({-a,a} : Set ℝ) ×ℂ ({-a,a} : Set ℝ) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [axisVertices, Complex.reProdIm]
    · intro h
      have hz : (z.re = -a ∨ z.re = a) ∧ (z.im = -a ∨ z.im = a) := by
        simpa [Complex.reProdIm] using h
      rcases hz with ⟨hx|hx,hy|hy⟩
      · refine ⟨2,?_⟩
        apply Complex.ext <;> simp [axisVertices,hx,hy]
      · refine ⟨1,?_⟩
        apply Complex.ext <;> simp [axisVertices,hx,hy]
      · refine ⟨3,?_⟩
        apply Complex.ext <;> simp [axisVertices,hx,hy]
      · refine ⟨0,?_⟩
        apply Complex.ext <;> simp [axisVertices,hx,hy]
  rw [hr,Complex.convexHull_reProdIm,convexHull_pair,segment_eq_Icc (by linarith : -a ≤ a),
    Complex.interior_reProdIm,interior_Icc]
  rfl

def regularVertices (center : ℂ) (r phase : ℝ) : Fin 4 → ℂ :=
  fun i => center + Complex.ofReal r *
    Complex.exp (Complex.ofReal (phase + 2 * Real.pi * (i.val : ℝ) / 4) * Complex.I)

theorem regular_axis (center : ℂ) (r phase : ℝ) (hr : 0 < r) :
    ∃ a : ℝ, 0 < a ∧ ∃ u : Circle,
      interior (convexHull ℝ (Set.range (regularVertices center r phase))) =
        (fun z => center + rotation u z) '' axisSquare a := by
  let a := r / Real.sqrt 2
  have ha : 0 < a := by positivity
  let w : ℂ := (r:ℂ) * Complex.exp ((phase:ℂ)*I)
  let d : ℂ := ⟨a,a⟩
  have hd : ‖d‖ = r := by
    rw [Complex.norm_def, Complex.normSq_apply]
    change Real.sqrt (a*a+a*a) = r
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have ha2 : a^2 = r^2/2 := by
      dsimp [a]
      rw [div_pow, hs]
    rw [show a*a+a*a=r^2 by nlinarith]
    exact Real.sqrt_sq hr.le
  have hw : ‖w‖ = r := by
    simp [w,Complex.norm_exp_ofReal_mul_I,hr.le]
  have hdn : d ≠ 0 := by intro h; rw [h,norm_zero] at hd; linarith
  let u : Circle := ⟨w/d, by
    simp [Submonoid.unitSphere,hw,hd,hr.ne']⟩
  let L := rotation u
  have hL : L d = w := by
    change ((w/d)*d) = w
    exact div_mul_cancel₀ w hdn
  have haxis (i : Fin 4) : axisVertices a i = I ^ i.val * d := by
    fin_cases i <;> apply Complex.ext <;> simp [axisVertices,d,pow_succ,Complex.mul_re,Complex.mul_im]
  have hphase (i : Fin 4) :
      Complex.exp (Complex.ofReal (phase + 2 * Real.pi * (i.val : ℝ) / 4) * I) =
      Complex.exp ((phase:ℂ)*I) * I ^ i.val := by
    rw [Complex.ofReal_add,add_mul,Complex.exp_add]
    congr 1
    rw [show Complex.ofReal (2 * Real.pi * (i.val : ℝ) / 4) * I =
      (i.val : ℂ) * ((Real.pi : ℂ)/2*I) by push_cast; ring,
      Complex.exp_nat_mul,Complex.exp_pi_div_two_mul_I]
  have hvert : Set.range (regularVertices center r phase) =
      (fun z => center + L z) '' Set.range (axisVertices a) := by
    rw [← Set.range_comp]
    congr 1
    funext i
    simp only [regularVertices,hphase,Function.comp_apply,haxis]
    change center + (r:ℂ)*(Complex.exp ((phase:ℂ)*I)*I^i.val) =
      center + (w/d)*(I^i.val*d)
    dsimp [w]
    field_simp
  let e : ℂ ≃ᵃ[ℝ] ℂ := L.toLinearEquiv.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ ℂ center)
  have he (z : ℂ) : e z = center + L z := rfl
  let h : ℂ ≃ₜ ℂ := L.toHomeomorph.trans (Homeomorph.addLeft center)
  have hh (z : ℂ) : h z = e z := rfl
  refine ⟨a,ha,u,?_⟩
  rw [hvert]
  change interior (convexHull ℝ (e '' Set.range (axisVertices a))) = e '' axisSquare a
  have heh := e.toAffineMap.image_convexHull (Set.range (axisVertices a))
  change e '' convexHull ℝ (Set.range (axisVertices a)) = convexHull ℝ (e '' Set.range (axisVertices a)) at heh
  rw [← heh]
  change interior (h '' convexHull ℝ (Set.range (axisVertices a))) = h '' axisSquare a
  rw [← h.image_interior,axis_interior a ha]

end
end Bergman
