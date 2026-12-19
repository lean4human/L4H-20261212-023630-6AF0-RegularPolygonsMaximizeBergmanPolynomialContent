import TrapezoidIntegral

open Set MeasureTheory Complex intervalIntegral

namespace Bergman

theorem trap_monomial (i j : ℕ) :
    ∫ z in trapezoid, z.re^i*z.im^j =
      ∫ y in (0:ℝ)..1, (((2-y)/3)^(i+1)-(-(2-y)/3)^(i+1))/(i+1)*y^j := by
  rw [integral_trapezoid (fun x y => x^i*y^j) (by fun_prop)]
  rw [integral_of_le (by norm_num : (0:ℝ)≤1),integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  dsimp only
  rw [←integral_Ioc_eq_integral_Ioo,←integral_of_le (by linarith [hy.2] : -(2-y)/3≤(2-y)/3)]
  rw [intervalIntegral.integral_mul_const,integral_pow]

theorem integral_cubic (a b c d : ℝ) :
    ∫ y in (0:ℝ)..1, a+b*y+c*y^2+d*y^3 = a+b/2+c/3+d/4 := by
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [intervalIntegral.integral_const_mul b (fun x : ℝ => x),integral_id]
  simp only [intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul,integral_pow]
  norm_num
  ring

theorem integral_trap_one : ∫ _z in trapezoid, (1:ℝ) = 1 := by
  have h := trap_monomial 0 0
  simp only [pow_zero,mul_one] at h
  rw [h]
  calc
    _ = ∫ y in (0:ℝ)..1, (4/3)+(-2/3)*y+(0)*y^2+(0)*y^3 := by
      apply intervalIntegral.integral_congr
      intro y _
      norm_num; ring
    _ = _ := by rw [integral_cubic]; norm_num

theorem integral_trap_x : ∫ z in trapezoid, z.re = 0 := by
  have h := trap_monomial 1 0
  simp only [pow_zero,pow_one,mul_one] at h
  rw [h]
  calc
    _ = ∫ y in (0:ℝ)..1, (0)+(0)*y+(0)*y^2+(0)*y^3 := by
      apply intervalIntegral.integral_congr
      intro y _
      norm_num; ring
    _ = _ := by rw [integral_cubic]; norm_num

theorem integral_trap_y : ∫ z in trapezoid, z.im = 4/9 := by
  have h := trap_monomial 0 1
  simp only [pow_zero,pow_one,one_mul] at h
  rw [h]
  calc
    _ = ∫ y in (0:ℝ)..1, (0)+(4/3)*y+(-2/3)*y^2+(0)*y^3 := by
      apply intervalIntegral.integral_congr
      intro y _
      norm_num; ring
    _ = _ := by rw [integral_cubic]; norm_num

theorem integral_trap_xx : ∫ z in trapezoid, z.re^2 = 5/54 := by
  have h := trap_monomial 2 0
  simp only [pow_zero,mul_one] at h
  rw [h]
  calc
    _ = ∫ y in (0:ℝ)..1, (16/81)+(-24/81)*y+(12/81)*y^2+(-2/81)*y^3 := by
      apply intervalIntegral.integral_congr
      intro y _
      norm_num; ring
    _ = _ := by rw [integral_cubic]; norm_num

theorem integral_trap_xy : ∫ z in trapezoid, z.re*z.im = 0 := by
  have h := trap_monomial 1 1
  simp only [pow_one] at h
  rw [h]
  calc
    _ = ∫ y in (0:ℝ)..1, (0)+(0)*y+(0)*y^2+(0)*y^3 := by
      apply intervalIntegral.integral_congr
      intro y _
      norm_num; ring_nf; exact Or.inl True.intro
    _ = _ := by rw [integral_cubic]; norm_num

theorem integral_trap_yy : ∫ z in trapezoid, z.im^2 = 5/18 := by
  have h := trap_monomial 0 2
  simp only [pow_zero,one_mul] at h
  rw [h]
  calc
    _ = ∫ y in (0:ℝ)..1, (0)+(0)*y+(4/3)*y^2+(-2/3)*y^3 := by
      apply intervalIntegral.integral_congr
      intro y _
      norm_num; ring
    _ = _ := by rw [integral_cubic]; norm_num

theorem volume_trap : volume trapezoid=1 := by
  have harea := integral_trap_one
  rw [setIntegral_const,smul_eq_mul,mul_one] at harea
  change (volume trapezoid).toReal=1 at harea
  have hfin : volume trapezoid≠⊤ := by
    intro ht
    rw [ht,ENNReal.toReal_top] at harea
    norm_num at harea
  rw [←ENNReal.ofReal_toReal hfin,harea,ENNReal.ofReal_one]


end Bergman
