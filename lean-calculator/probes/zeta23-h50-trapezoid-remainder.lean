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

#print axioms H50Remainder.kernel_bounds
#print axioms H50Remainder.trapezoid_cell_identity
#print axioms H50Remainder.nemes_margin
#print axioms H50Remainder.centered_kernel_bound
#print axioms H50Remainder.centered_cell_identity

end H50Remainder
