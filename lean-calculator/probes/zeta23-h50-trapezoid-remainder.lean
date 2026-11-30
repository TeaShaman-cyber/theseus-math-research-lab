import Zeta23.GammaFacts.Mu
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Issue 189: finite-cell remainder and rational margins

This probe checks only finite real-valued quadrature and scalar inequalities.
The real projection of the complex integrand, the infinite-cell sum,
the integrability estimate, and the digamma composition are separate
obligations. The sharper margin uses an explicit scalar premise; it does
not formalize Nemes's estimate (5.1).
-/

noncomputable section

namespace H50Remainder

open MeasureTheory

def kernel (n t : ℝ) : ℝ := (t - n) * (n + 1 - t) / 2

def kernelDeriv (n t : ℝ) : ℝ := n + 1 / 2 - t

theorem kernel_bounds {n t : ℝ} (hl : n ≤ t) (hr : t ≤ n + 1) :
    0 ≤ kernel n t ∧ kernel n t ≤ 1 / 8 := by
  unfold kernel
  constructor
  · exact div_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)) (by norm_num)
  · nlinarith [sq_nonneg (t - n - 1 / 2)]

theorem kernel_hasDerivAt (n t : ℝ) :
    HasDerivAt (kernel n) (kernelDeriv n t) t := by
  have hl : HasDerivAt (fun x : ℝ => x - n) 1 t := by
    simpa using (hasDerivAt_id t).sub_const n
  have hr : HasDerivAt (fun x : ℝ => n + 1 - x) (-1) t := by
    simpa only [id_eq, zero_sub] using
      ((hasDerivAt_const t (n + 1)).fun_sub (hasDerivAt_id t))
  have h := (hl.fun_mul hr).div_const (2 : ℝ)
  exact h.congr_deriv (by dsimp [kernelDeriv]; ring)

theorem kernelDeriv_hasDerivAt (n t : ℝ) :
    HasDerivAt (kernelDeriv n) (-1) t := by
  change HasDerivAt (fun x : ℝ => n + 1 / 2 - x) (-1) t
  simpa only [id_eq, zero_sub] using
    ((hasDerivAt_const t (n + 1 / 2)).fun_sub (hasDerivAt_id t))

theorem trapezoid_cell_identity (f f' f'' : ℝ → ℝ) (n : ℝ)
    (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    (hc : Continuous f'') :
    (f n + f (n + 1)) / 2 - (∫ t in n..n+1, f t) =
      ∫ t in n..n+1, kernel n t * f'' t := by
  have hc' : Continuous f' := continuous_iff_continuousAt.mpr fun t => (hf' t).continuousAt
  have hK' : Continuous (kernelDeriv n) :=
    continuous_iff_continuousAt.mpr fun t => (kernelDeriv_hasDerivAt n t).continuousAt
  have hfirst := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := n) (b := n + 1) (u := kernel n) (u' := kernelDeriv n)
    (v := f') (v' := f'')
    (fun t _ => kernel_hasDerivAt n t) (fun t _ => hf' t)
    (hK'.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  have hsecond := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := n) (b := n + 1) (u := kernelDeriv n) (u' := fun _ => -1)
    (v := f) (v' := f')
    (fun t _ => kernelDeriv_hasDerivAt n t) (fun t _ => hf t)
    intervalIntegrable_const (hc'.intervalIntegrable _ _)
  have hleft : kernel n n = 0 := by unfold kernel; ring
  have hright : kernel n (n + 1) = 0 := by unfold kernel; ring
  have hdleft : kernelDeriv n n = 1 / 2 := by unfold kernelDeriv; ring
  have hdright : kernelDeriv n (n + 1) = -1 / 2 := by unfold kernelDeriv; ring
  rw [hleft, hright] at hfirst
  simp only [zero_mul, sub_zero, zero_sub] at hfirst
  rw [hdleft, hdright] at hsecond
  simp only [neg_one_mul, intervalIntegral.integral_neg] at hsecond
  linarith only [hfirst, hsecond]

/-- Centering the cell kernel halves its uniform absolute bound. -/
theorem centered_kernel_bound {n t : ℝ} (hl : n ≤ t) (hr : t ≤ n + 1) :
    |kernel n t - 1 / 16| ≤ 1 / 16 := by
  obtain ⟨h0, h1⟩ := kernel_bounds hl hr
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Keep the endpoint contribution instead of bounding the whole kernel. -/
theorem centered_cell_identity (f f' f'' : ℝ → ℝ) (n : ℝ)
    (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    (hc : Continuous f'') :
    (f n + f (n + 1)) / 2 - (∫ t in n..n+1, f t) =
      (f' (n + 1) - f' n) / 16 +
      ∫ t in n..n+1, (kernel n t - 1 / 16) * f'' t := by
  have hcell := trapezoid_cell_identity f f' f'' n hf hf' hc
  have hFTC : (∫ t in n..n+1, f'' t) = f' (n + 1) - f' n :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hf' t) (hc.intervalIntegrable _ _)
  have hK : Continuous (kernel n) := by unfold kernel; fun_prop
  have h₁ : IntervalIntegrable (fun t => kernel n t * f'' t) volume n (n+1) :=
    (hK.mul hc).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun t => (1 / 16 : ℝ) * f'' t) volume n (n+1) :=
    (continuous_const.mul hc).intervalIntegrable _ _
  have heq : (∫ t in n..n+1, (kernel n t - 1 / 16) * f'' t) =
      (∫ t in n..n+1, kernel n t * f'' t) -
        (1 / 16 : ℝ) * (∫ t in n..n+1, f'' t) := by
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_const_mul]
  rw [heq, hFTC]
  linarith only [hcell]

/-- Sufficient real scalar lower bound from the published 7/6 remainder.
This theorem does not establish that remainder premise for digamma. -/
theorem nemes_margin (a v : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1 / 2)
    (hv : 3 / 2 ≤ v) :
    2 / (49 * v) ≤ (v - a^2 - 7/6) / (v + a^2)^2 := by
  have hvpos : 0 < v := by linarith
  have ha2 : a^2 ≤ 1/4 := by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha')]
  have hn : v / 18 ≤ v - a^2 - 7/6 := by linarith
  have hd : v + a^2 ≤ (7/6) * v := by linarith
  have hdp : 0 < v + a^2 := by positivity
  calc
    2 / (49 * v) = (v / 18) / (((7/6) * v)^2) := by
      field_simp
      <;> ring
    _ ≤ (v / 18) / (v + a^2)^2 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr
    _ ≤ (v - a^2 - 7/6) / (v + a^2)^2 :=
      div_le_div_of_nonneg_right hn (by positivity)

/-! Real rational algebra for the H50 curvature series.  These are
standalone building blocks, not yet the series-to-digamma theorem. -/

def curvature (u v : ℝ) : ℝ :=
  2 * u * (3 * v - u^2) / (u^2 + v)^3

def curvatureD (u v : ℝ) : ℝ :=
  6 * (u^4 - 6*u^2*v + v^2) / (u^2 + v)^4

def curvatureDD (u v : ℝ) : ℝ :=
  -24 * u * (u^4 - 10*u^2*v + 5*v^2) / (u^2 + v)^5

theorem curvature_hasDerivAt (u v : ℝ) (hv : 0 < v) :
    HasDerivAt (fun t : ℝ => curvature t v) (curvatureD u v) u := by
  have hne : u^2+v ≠ 0 := ne_of_gt (by positivity : 0 < u^2+v)
  have h2 : HasDerivAt (fun t : ℝ => t^2) (2*u) u := by
    convert (hasDerivAt_pow 2 u) using 1 <;> first | rfl | ring
  have hb : HasDerivAt (fun t : ℝ => t^2+v) (2*u) u := by
    simpa only [Pi.add_apply] using h2.add_const v
  have hd : HasDerivAt (fun t : ℝ => (t^2+v)^3)
      (3*(u^2+v)^2*(2*u)) u := by
    convert (hasDerivAt_pow 3 (u^2+v)).comp u hb using 1 <;>
      first | rfl | ring
  have hl : HasDerivAt (fun t : ℝ => 2*t) 2 u := by
    simpa using (hasDerivAt_id u).const_mul (2:ℝ)
  have hr : HasDerivAt (fun t : ℝ => 3*v-t^2) (-(2*u)) u :=
    h2.const_sub (3*v)
  have h := (hl.fun_mul hr).fun_div hd (pow_ne_zero 3 hne)
  change HasDerivAt (fun t : ℝ => 2*t*(3*v-t^2)/(t^2+v)^3) (curvatureD u v) u
  refine h.congr_deriv ?_
  unfold curvatureD
  field_simp [hne] <;> ring

theorem curvatureD_hasDerivAt (u v : ℝ) (hv : 0 < v) :
    HasDerivAt (fun t : ℝ => curvatureD t v) (curvatureDD u v) u := by
  have hne : u^2+v ≠ 0 := ne_of_gt (by positivity : 0 < u^2+v)
  have h2 : HasDerivAt (fun t : ℝ => t^2) (2*u) u := by
    convert (hasDerivAt_pow 2 u) using 1 <;> first | rfl | ring
  have h4 : HasDerivAt (fun t : ℝ => t^4) (4*u^3) u := by
    convert (hasDerivAt_pow 4 u) using 1 <;> first | rfl | ring
  have hb : HasDerivAt (fun t : ℝ => t^2+v) (2*u) u := by
    simpa only [Pi.add_apply] using h2.add_const v
  have hd : HasDerivAt (fun t : ℝ => (t^2+v)^4)
      (4*(u^2+v)^3*(2*u)) u := by
    convert (hasDerivAt_pow 4 (u^2+v)).comp u hb using 1 <;>
      first | rfl | ring
  have hm : HasDerivAt (fun t : ℝ => 6*t^2*v) (6*(2*u)*v) u :=
    (h2.const_mul (6:ℝ)).mul_const v
  have hn := ((h4.fun_sub hm).add_const (v^2)).const_mul (6:ℝ)
  have h := hn.fun_div hd (pow_ne_zero 4 hne)
  change HasDerivAt (fun t : ℝ => 6*(t^4-6*t^2*v+v^2)/(t^2+v)^4)
    (curvatureDD u v) u
  refine h.congr_deriv ?_
  unfold curvatureDD
  field_simp [hne] <;> ring

/-- The bound on the second derivative numerator is a real sum of squares. -/
theorem curvatureDD_square_identity (u v : ℝ) :
    (u^2 + v)^5 - (u * (u^4 - 10*u^2*v + 5*v^2))^2 =
      v * (5*u^4 - 10*u^2*v + v^2)^2 := by ring

theorem curvatureD_numerator_bound (u v : ℝ) (hv : 0 ≤ v) :
    |u^4 - 6*u^2*v + v^2| ≤ (u^2 + v)^2 := by
  apply abs_le.mpr
  constructor
  · nlinarith [sq_nonneg (u^2-v)]
  · nlinarith [mul_nonneg (sq_nonneg u) hv]

/-- Square-root-free version of the majorant, with the denominators cleared. -/
theorem curvatureDD_numerator_sq_le (u v : ℝ) (hv : 0 ≤ v) :
    (u * (u^4 - 10*u^2*v + 5*v^2))^2 ≤ (u^2 + v)^5 := by
  have h := curvatureDD_square_identity u v
  have hp := mul_nonneg hv (sq_nonneg (5*u^4 - 10*u^2*v + v^2))
  linarith only [h, hp]

/-- A primitive written in terms of the bounded variable U=t/sqrt(t²+r²)
has an elementary polynomial upper bound; no improper integral limit needed. -/
theorem primitive_polynomial_bound (U : ℝ) (hU : 0 ≤ U) (hU' : U ≤ 1) :
    U - U^3 / 3 ≤ 2 / 3 := by
  have h := mul_nonneg (sq_nonneg (1-U)) (show 0 ≤ U+2 by linarith)
  nlinarith only [h]

#print axioms H50Remainder.kernel_bounds
#print axioms H50Remainder.trapezoid_cell_identity
#print axioms H50Remainder.nemes_margin
#print axioms H50Remainder.centered_kernel_bound
#print axioms H50Remainder.centered_cell_identity

#print axioms H50Remainder.curvature_hasDerivAt
#print axioms H50Remainder.curvatureD_hasDerivAt
#print axioms H50Remainder.curvatureDD_square_identity
#print axioms H50Remainder.curvatureD_numerator_bound
#print axioms H50Remainder.curvatureDD_numerator_sq_le
#print axioms H50Remainder.primitive_polynomial_bound

end H50Remainder
