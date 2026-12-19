import TrapezoidMoments
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

open Set MeasureTheory Complex Polynomial

namespace Bergman

theorem integral_trap_quad (a b c d e f : ℝ) :
    ∫ z in trapezoid, a*z.re^2+b*z.im^2+c*(z.re*z.im)+d*z.re+e*z.im+f =
      a*(5/54)+b*(5/18)+e*(4/9)+f := by
  rw [integral_add (trapezoid_integrable (by fun_prop)) (trapezoid_integrable (by fun_prop)),
    integral_add (trapezoid_integrable (by fun_prop)) (trapezoid_integrable (by fun_prop)),
    integral_add (trapezoid_integrable (by fun_prop)) (trapezoid_integrable (by fun_prop)),
    integral_add (trapezoid_integrable (by fun_prop)) (trapezoid_integrable (by fun_prop)),
    integral_add (trapezoid_integrable (by fun_prop)) (trapezoid_integrable (by fun_prop)),
    integral_const_mul a (fun z : ℂ => z.re^2),
    integral_const_mul b (fun z : ℂ => z.im^2),
    integral_const_mul c (fun z : ℂ => z.re*z.im),
    integral_const_mul d Complex.re,integral_const_mul e Complex.im,
    integral_trap_xx,integral_trap_yy,integral_trap_xy,integral_trap_x,integral_trap_y,
    setIntegral_const,measureReal_def,volume_trap,ENNReal.toReal_one,one_smul]
  ring

theorem affine_error (a b : ℂ) :
    ∫ z in trapezoid, ‖star z-(a*z+b)‖^2 =
      (((1-a.re)^2+a.im^2)*(5/54)+((1+a.re)^2+a.im^2)*(5/18)+
        (-2*a.im*b.re+2*(1+a.re)*b.im)*(4/9)+b.re^2+b.im^2) := by
  have he (z : ℂ) : ‖star z-(a*z+b)‖^2 =
      ((1-a.re)^2+a.im^2)*z.re^2+((1+a.re)^2+a.im^2)*z.im^2+
      (4*a.im)*(z.re*z.im)+(-2*(1-a.re)*b.re+2*a.im*b.im)*z.re+
      (-2*a.im*b.re+2*(1+a.re)*b.im)*z.im+(b.re^2+b.im^2) := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [sub_re,sub_im,add_re,add_im,mul_re,mul_im,Complex.star_def,conj_re,conj_im]
    ring
  simp_rw [he]
  rw [integral_trap_quad]
  ring

theorem trapezoid_affine_lower (a b : ℂ) : (65/378:ℝ) ≤ ∫ z in trapezoid, ‖star z-(a*z+b)‖^2 := by
  rw [affine_error]
  have h₁ : 0≤(7/40:ℝ)*(a.re-1/14)^2 := by positivity
  have h₂ : 0≤(7/40:ℝ)*a.im^2 := by positivity
  have h₃ := sq_nonneg (b.re-a.im*(4/9))
  have h₄ := sq_nonneg (b.im+(1+a.re)*(4/9))
  have h : (((1-a.re)^2+a.im^2)*(5/54)+((1+a.re)^2+a.im^2)*(5/18)+
        (-2*a.im*b.re+2*(1+a.re)*b.im)*(4/9)+b.re^2+b.im^2) =
      65/378+(14/81)*(a.re-1/14)^2+(14/81)*a.im^2+
        (b.re-a.im*(4/9))^2+(b.im+(1+a.re)*(4/9))^2 := by ring
  rw [h]
  linarith [show 0≤(14/81:ℝ)*(a.re-1/14)^2 by positivity,
    show 0≤(14/81:ℝ)*a.im^2 by positivity]

theorem trapezoid_poly_lower (p : Polynomial ℂ) (hp : p.natDegree≤1) :
    (65/378:ℝ) ≤ ∫ z in trapezoid, ‖star z-p.eval z‖^2 := by
  obtain ⟨a,b,rfl⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hp
  simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] using trapezoid_affine_lower a b

theorem trapezoid_sInf_lower :
    (65/378:ℝ) ≤ sInf {value : ℝ | ∃ p : Polynomial ℂ, p.natDegree≤1 ∧
      value = ∫ z in trapezoid, ‖star z-p.eval z‖^2} := by
  apply le_csInf
  · exact ⟨∫ z in trapezoid, ‖star z-(0:Polynomial ℂ).eval z‖^2,0,by simp,rfl⟩
  · rintro v ⟨p,hp,rfl⟩
    exact trapezoid_poly_lower p hp


end Bergman
