import Zeta23.GammaFacts.Mu
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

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

/-- Bounded variable used to construct an elementary majorant primitive. -/
def unitRatio (b t : ℝ) : ℝ := t / Real.sqrt (t^2+b)

def majorantPrimitive (b t : ℝ) : ℝ :=
  (unitRatio b t - (unitRatio b t)^3/3)/b^2

theorem unitRatio_hasDerivAt (b t : ℝ) (hb : 0 < b) :
    HasDerivAt (unitRatio b) (b / (Real.sqrt (t^2+b))^3) t := by
  have hpos : 0 < t^2+b := by positivity
  have hs : 0 < Real.sqrt (t^2+b) := Real.sqrt_pos.mpr hpos
  have hsq := Real.sq_sqrt hpos.le
  have h2 : HasDerivAt (fun x : ℝ => x^2) (2*t) t := by
    convert (hasDerivAt_pow 2 t) using 1 <;> first | rfl | ring
  have hbase : HasDerivAt (fun x : ℝ => x^2+b) (2*t) t := by
    simpa only [Pi.add_apply] using h2.add_const b
  have hroot := hbase.sqrt hpos.ne'
  have hid : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  have h := hid.fun_div hroot hs.ne'
  change HasDerivAt (fun x : ℝ => x/Real.sqrt (x^2+b))
    (b/(Real.sqrt (t^2+b))^3) t
  refine h.congr_deriv ?_
  change (1 * Real.sqrt (t^2+b) - t * (2*t/(2*Real.sqrt (t^2+b)))) /
    (Real.sqrt (t^2+b))^2 = b/(Real.sqrt (t^2+b))^3
  calc
    _ = ((Real.sqrt (t^2+b))^2-t^2)/(Real.sqrt (t^2+b))^3 := by
      field_simp [hs.ne'] <;> ring
    _ = _ := by rw [hsq]; ring

theorem majorantPrimitive_hasDerivAt (b t : ℝ) (hb : 0 < b) :
    HasDerivAt (majorantPrimitive b) (1/(Real.sqrt (t^2+b))^5) t := by
  have hpos : 0 < t^2+b := by positivity
  have hs : 0 < Real.sqrt (t^2+b) := Real.sqrt_pos.mpr hpos
  have hsq := Real.sq_sqrt hpos.le
  have hU := unitRatio_hasDerivAt b t hb
  have h := (hU.fun_sub ((hU.pow 3).div_const 3)).div_const (b^2)
  have heq : 1 - (unitRatio b t)^2 = b/(Real.sqrt (t^2+b))^2 := by
    unfold unitRatio
    rw [div_pow]
    field_simp [hs.ne'] <;> nlinarith only [hsq]
  change HasDerivAt (fun x : ℝ => (unitRatio b x-(unitRatio b x)^3/3)/b^2)
    (1/(Real.sqrt (t^2+b))^5) t
  refine h.congr_deriv ?_
  calc
    _ = (1-(unitRatio b t)^2)*(b/(Real.sqrt (t^2+b))^3)/b^2 := by
      norm_num <;> ring
    _ = _ := by rw [heq]; field_simp [hs.ne',hb.ne'] <;> ring

theorem majorantPrimitive_bound (b t : ℝ) (hb : 0 < b) (ht : 0 ≤ t) :
    majorantPrimitive b t ≤ 2/(3*b^2) := by
  have hpos : 0 < t^2+b := by positivity
  have hs : 0 < Real.sqrt (t^2+b) := Real.sqrt_pos.mpr hpos
  have hU : 0 ≤ unitRatio b t := div_nonneg ht hs.le
  have hU' : unitRatio b t ≤ 1 := by
    unfold unitRatio
    apply (div_le_iff₀ hs).2
    rw [one_mul]
    calc t = Real.sqrt (t^2) := (Real.sqrt_sq ht).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
  unfold majorantPrimitive
  calc
    _ ≤ (2/3:ℝ)/b^2 := div_le_div_of_nonneg_right
      (primitive_polynomial_bound _ hU hU') (sq_nonneg b)
    _ = _ := by ring

theorem majorantPrimitive_zero (b : ℝ) : majorantPrimitive b 0 = 0 := by
  simp [majorantPrimitive, unitRatio]

/-! Finite interval error propagation. A primitive of a nonnegative
majorant gives a telescoping budget, without any improper integral. -/

theorem centered_cell_error_le (f f' f'' g G F : ℝ → ℝ) (n : ℝ)
    (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    (hc : Continuous f'')
    (hF : ∀ t, HasDerivAt F (f t) t)
    (hG : ∀ t, HasDerivAt G (g t) t)
    (hg : Continuous g)
    (hbound : ∀ t ∈ Set.Icc n (n+1), |f'' t| ≤ g t) :
    |f n - (F (n+1) - F n + (f n - f (n+1))/2 +
        (f' (n+1) - f' n)/16)| ≤ (G (n+1) - G n)/16 := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have hK : Continuous (fun t => kernel n t - 1/16) := by unfold kernel; fun_prop
  have hcont : Continuous (fun t => (kernel n t - 1/16)*f'' t) := hK.mul hc
  have hFTC : (∫ t in n..n+1, f t) = F (n+1)-F n :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
      (hfc.intervalIntegrable _ _)
  have hGT : (∫ t in n..n+1, g t) = G (n+1)-G n :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t)
      (hg.intervalIntegrable _ _)
  have hcell := centered_cell_identity f f' f'' n hf hf' hc
  rw [hFTC] at hcell
  have heq : f n - (F (n+1) - F n + (f n-f (n+1))/2 +
      (f' (n+1)-f' n)/16) =
      ∫ t in n..n+1, (kernel n t - 1/16)*f'' t := by linarith only [hcell]
  rw [heq, ← Real.norm_eq_abs]
  calc
    ‖∫ t in n..n+1, (kernel n t - 1/16)*f'' t‖ ≤
        ∫ t in n..n+1, ‖(kernel n t - 1/16)*f'' t‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ ≤ ∫ t in n..n+1, (1/16:ℝ)*g t := by
      apply intervalIntegral.integral_mono_on (by linarith)
        (hcont.norm.intervalIntegrable _ _) ((continuous_const.mul hg).intervalIntegrable _ _)
      intro t ht
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (centered_kernel_bound ht.1 ht.2) (hbound t ht)
        (abs_nonneg _) (by norm_num)
    _ = (G (n+1)-G n)/16 := by
      rw [intervalIntegral.integral_const_mul, hGT]
      ring

/-- The signed errors of consecutive cells telescope in the budget. -/
theorem finite_error_telescope (f F d G : ℝ → ℝ)
    (h : ∀ n : ℕ, |f n - (F (n+1) - F n + (f n-f (n+1))/2 +
      (d (n+1)-d n)/16)| ≤ (G (n+1)-G n)/16) (N : ℕ) :
    |(∑ n ∈ Finset.range N, f n) -
      (F N - F 0 + (f 0-f N)/2 + (d N-d 0)/16)| ≤ (G N-G 0)/16 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have heq : (∑ n ∈ Finset.range N, f n) + f N -
        (F (N+1)-F 0+(f 0-f (N+1))/2+(d (N+1)-d 0)/16) =
        ((∑ n ∈ Finset.range N, f n) -
          (F N-F 0+(f 0-f N)/2+(d N-d 0)/16)) +
        (f N-(F (N+1)-F N+(f N-f (N+1))/2+(d (N+1)-d N)/16)) := by ring
    rw [heq]
    calc
      _ ≤ |(∑ n ∈ Finset.range N, f n) -
          (F N-F 0+(f 0-f N)/2+(d N-d 0)/16)| +
          |f N-(F (N+1)-F N+(f N-f (N+1))/2+(d (N+1)-d N)/16)| :=
        abs_add_le _ _
      _ ≤ (G N-G 0)/16+(G (N+1)-G N)/16 := add_le_add ih (h N)
      _ = _ := by ring

/-! Specialization to the real curvature series. -/

def curvaturePrimitive (u v : ℝ) : ℝ := (u^2-v)/(u^2+v)^2

theorem curvaturePrimitive_hasDerivAt (u v : ℝ) (hv : 0 < v) :
    HasDerivAt (fun t : ℝ => curvaturePrimitive t v) (curvature u v) u := by
  have hne : u^2+v ≠ 0 := ne_of_gt (by positivity : 0 < u^2+v)
  have h2 : HasDerivAt (fun t : ℝ => t^2) (2*u) u := by
    convert (hasDerivAt_pow 2 u) using 1 <;> first | rfl | ring
  have hb : HasDerivAt (fun t : ℝ => t^2+v) (2*u) u := by
    simpa only [Pi.add_apply] using h2.add_const v
  have hd : HasDerivAt (fun t : ℝ => (t^2+v)^2) (2*(u^2+v)*(2*u)) u := by
    convert (hasDerivAt_pow 2 (u^2+v)).comp u hb using 1 <;> first | rfl | ring
  have h := (h2.sub_const v).fun_div hd (pow_ne_zero 2 hne)
  change HasDerivAt (fun t : ℝ => (t^2-v)/(t^2+v)^2) (curvature u v) u
  refine h.congr_deriv ?_
  unfold curvature
  field_simp [hne] <;> ring

theorem curvatureD_abs_le (u v : ℝ) (hv : 0 < v) :
    |curvatureD u v| ≤ 6/(u^2+v)^2 := by
  have hp : 0 < u^2+v := by positivity
  unfold curvatureD
  rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6),
    abs_of_nonneg (by positivity : 0 ≤ (u^2+v)^4)]
  calc
    _ ≤ 6*(u^2+v)^2/(u^2+v)^4 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (curvatureD_numerator_bound u v hv.le) (by norm_num))
        (by positivity)
    _ = _ := by field_simp [hp.ne'] <;> ring

theorem curvatureDD_abs_le (u v : ℝ) (hv : 0 < v) :
    |curvatureDD u v| ≤ 24/(Real.sqrt (u^2+v))^5 := by
  have hp : 0 < u^2+v := by positivity
  have hs : 0 < Real.sqrt (u^2+v) := Real.sqrt_pos.mpr hp
  have hsq := Real.sq_sqrt hp.le
  have hn := curvatureDD_numerator_sq_le u v hv.le
  have hpow : ((Real.sqrt (u^2+v))^5)^2 = (u^2+v)^5 := by
    rw [show ((Real.sqrt (u^2+v))^5)^2 = ((Real.sqrt (u^2+v))^2)^5 by ring, hsq]
  have hab : |u*(u^4-10*u^2*v+5*v^2)| ≤ (Real.sqrt (u^2+v))^5 := by
    rw [← hpow] at hn
    exact abs_le_of_sq_le_sq' hn (by positivity) |>.elim (fun h1 h2 => abs_le.mpr ⟨h1,h2⟩)
  unfold curvatureDD
  rw [show -24*u*(u^4-10*u^2*v+5*v^2) =
    -24*(u*(u^4-10*u^2*v+5*v^2)) by ring, abs_div, abs_mul,
    abs_of_nonpos (by norm_num : (-24:ℝ) ≤ 0), neg_neg,
    abs_of_nonneg (by positivity : 0 ≤ (u^2+v)^5)]
  calc
    _ ≤ 24*(Real.sqrt (u^2+v))^5/(u^2+v)^5 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab (by norm_num)) (by positivity)
    _ = _ := by
      have heq : (u^2+v)^5 = (Real.sqrt (u^2+v))^10 := by
        calc
          _ = ((Real.sqrt (u^2+v))^2)^5 := congrArg (fun x : ℝ => x^5) hsq.symm
          _ = _ := by ring
      rw [heq]
      field_simp [hs.ne'] <;> ring

theorem shifted_curvatureDD_abs_le (a v t : ℝ) (ha : 0 ≤ a)
    (hv : 0 < v) (ht : 0 ≤ t) :
    |curvatureDD (t+a) v| ≤ 24/(Real.sqrt (t^2+(v+a^2)))^5 := by
  apply (curvatureDD_abs_le (t+a) v hv).trans
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  have hroot : Real.sqrt (t^2+(v+a^2)) ≤ Real.sqrt ((t+a)^2+v) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_nonneg ht ha])
  gcongr

/-- A finite partial sum with all boundary terms retained. -/
theorem curvature_finite_remainder (a v : ℝ) (ha : 0 ≤ a) (hv : 0 < v) (N : ℕ) :
    |(∑ n ∈ Finset.range N, curvature ((n:ℝ)+a) v) -
      (curvaturePrimitive ((N:ℝ)+a) v-curvaturePrimitive a v +
        (curvature a v-curvature ((N:ℝ)+a) v)/2 +
        (curvatureD ((N:ℝ)+a) v-curvatureD a v)/16)| ≤ 1/(v+a^2)^2 := by
  let b := v+a^2
  have hb : 0 < b := by dsimp [b]; positivity
  have hshift (t : ℝ) : HasDerivAt (fun x : ℝ => x+a) 1 t := by
    simpa using (hasDerivAt_id t).add_const a
  have hf (t : ℝ) : HasDerivAt (fun x : ℝ => curvature (x+a) v) (curvatureD (t+a) v) t := by
    simpa only [Function.comp_def, mul_one] using
      (curvature_hasDerivAt (t+a) v hv).comp t (hshift t)
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ => curvatureD (x+a) v) (curvatureDD (t+a) v) t := by
    simpa only [Function.comp_def, mul_one] using
      (curvatureD_hasDerivAt (t+a) v hv).comp t (hshift t)
  have hF (t : ℝ) : HasDerivAt (fun x : ℝ => curvaturePrimitive (x+a) v) (curvature (t+a) v) t := by
    simpa only [Function.comp_def, mul_one] using
      (curvaturePrimitive_hasDerivAt (t+a) v hv).comp t (hshift t)
  have hc : Continuous (fun x : ℝ => curvatureDD (x+a) v) := by
    unfold curvatureDD
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro x
    exact pow_ne_zero _ (ne_of_gt (by positivity))
  have hG (t : ℝ) : HasDerivAt (fun x : ℝ => 24*majorantPrimitive b x)
      (24/(Real.sqrt (t^2+b))^5) t := by
    have h := (majorantPrimitive_hasDerivAt b t hb).const_mul (24:ℝ)
    exact h.congr_deriv (by ring)
  have hg : Continuous (fun t : ℝ => 24/(Real.sqrt (t^2+b))^5) := by
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro t
    exact pow_ne_zero _ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcell (n : ℕ) := centered_cell_error_le
    (fun x => curvature (x+a) v) (fun x => curvatureD (x+a) v)
    (fun x => curvatureDD (x+a) v) (fun x => 24/(Real.sqrt (x^2+b))^5)
    (fun x => 24*majorantPrimitive b x) (fun x => curvaturePrimitive (x+a) v)
    (n:ℝ) hf hd hc hF hG hg
    (fun t ht => shifted_curvatureDD_abs_le a v t ha hv (le_trans (Nat.cast_nonneg n) ht.1))
  have h := finite_error_telescope
    (fun x => curvature (x+a) v) (fun x => curvaturePrimitive (x+a) v)
    (fun x => curvatureD (x+a) v) (fun x => 24*majorantPrimitive b x) hcell N
  simp only [zero_add, majorantPrimitive_zero, mul_zero, sub_zero] at h
  apply h.trans
  have hm := majorantPrimitive_bound b (N:ℝ) hb (Nat.cast_nonneg N)
  change 24*majorantPrimitive b (N:ℝ)/16 ≤ 1/b^2
  calc
    _ ≤ 24*(2/(3*b^2))/16 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) (by norm_num)
    _ = _ := by field_simp [hb.ne'] <;> ring

/-! Boundary decay and the infinite-sum bridge. -/
open Filter
open scoped Topology

theorem curvaturePrimitive_tendsto_zero (v : ℝ) (hv : 0 < v) :
    Tendsto (fun u : ℝ => curvaturePrimitive u v) atTop (𝓝 0) := by
  let F : ℝ → ℝ := fun x => x^2*(1-v*x^2)/(1+v*x^2)^2
  have hc : ContinuousAt F 0 := by
    unfold F
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    norm_num
  have ht := hc.tendsto.comp (tendsto_inv_atTop_zero :
    Tendsto (fun u : ℝ => u⁻¹) atTop (𝓝 0))
  have he : (fun u : ℝ => F u⁻¹) =ᶠ[atTop] (fun u => curvaturePrimitive u v) := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
    have hne : u ≠ 0 := by linarith
    unfold F curvaturePrimitive
    have hd : u^2+v ≠ 0 := ne_of_gt (by positivity)
    have hn : 1+v*(u⁻¹)^2 ≠ 0 := ne_of_gt (by positivity)
    field_simp [hne,hd,hn] <;> ring
  have h := ht.congr' he
  simpa [F] using h

theorem curvature_tendsto_zero (v : ℝ) (hv : 0 < v) :
    Tendsto (fun u : ℝ => curvature u v) atTop (𝓝 0) := by
  let F : ℝ → ℝ := fun x => 2*x^3*(3*v*x^2-1)/(1+v*x^2)^3
  have hc : ContinuousAt F 0 := by
    unfold F
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    norm_num
  have ht := hc.tendsto.comp (tendsto_inv_atTop_zero :
    Tendsto (fun u : ℝ => u⁻¹) atTop (𝓝 0))
  have he : (fun u : ℝ => F u⁻¹) =ᶠ[atTop] (fun u => curvature u v) := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
    have hne : u ≠ 0 := by linarith
    have hd : u^2+v ≠ 0 := ne_of_gt (by positivity)
    unfold F curvature
    have hn : 1+v*(u⁻¹)^2 ≠ 0 := ne_of_gt (by positivity)
    field_simp [hne,hd,hn] <;> ring
  simpa [F] using ht.congr' he

theorem curvatureD_tendsto_zero (v : ℝ) (hv : 0 < v) :
    Tendsto (fun u : ℝ => curvatureD u v) atTop (𝓝 0) := by
  let F : ℝ → ℝ := fun x => 6*x^4*(1-6*v*x^2+v^2*x^4)/(1+v*x^2)^4
  have hc : ContinuousAt F 0 := by
    unfold F
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    norm_num
  have ht := hc.tendsto.comp (tendsto_inv_atTop_zero :
    Tendsto (fun u : ℝ => u⁻¹) atTop (𝓝 0))
  have he : (fun u : ℝ => F u⁻¹) =ᶠ[atTop] (fun u => curvatureD u v) := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
    have hne : u ≠ 0 := by linarith
    have hd : u^2+v ≠ 0 := ne_of_gt (by positivity)
    unfold F curvatureD
    have hn : 1+v*(u⁻¹)^2 ≠ 0 := ne_of_gt (by positivity)
    field_simp [hne,hd,hn] <;> ring
  simpa [F] using ht.congr' he

/-- Infinite curvature bound for the summable real series. The summability
premise is an explicit separate obligation, not a scientific acceptance claim. -/
theorem curvature_tsum_remainder (a v : ℝ) (ha : 0 ≤ a) (hv : 0 < v)
    (hs : Summable (fun n : ℕ => curvature ((n:ℝ)+a) v)) :
    |(∑' n : ℕ, curvature ((n:ℝ)+a) v) -
      (-curvaturePrimitive a v + curvature a v/2 - curvatureD a v/16)| ≤
      1/(v+a^2)^2 := by
  have htop : Tendsto (fun n : ℕ => (n:ℝ)+a) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop
  have hF := (curvaturePrimitive_tendsto_zero v hv).comp htop
  have hf := (curvature_tendsto_zero v hv).comp htop
  have hd := (curvatureD_tendsto_zero v hv).comp htop
  have hFc : Tendsto (fun _ : ℕ => curvaturePrimitive a v) atTop (𝓝 (curvaturePrimitive a v)) :=
    tendsto_const_nhds
  have hfc : Tendsto (fun _ : ℕ => curvature a v) atTop (𝓝 (curvature a v)) :=
    tendsto_const_nhds
  have hdc : Tendsto (fun _ : ℕ => curvatureD a v) atTop (𝓝 (curvatureD a v)) :=
    tendsto_const_nhds
  have h := (hs.tendsto_sum_tsum_nat.sub
    (((hF.sub hFc).add ((hfc.sub hf).div_const 2)).add
      ((hd.sub hdc).div_const 16))).abs
  have hlim : Tendsto (fun N : ℕ =>
    |(∑ n ∈ Finset.range N, curvature ((n:ℝ)+a) v) -
      (curvaturePrimitive ((N:ℝ)+a) v-curvaturePrimitive a v +
        (curvature a v-curvature ((N:ℝ)+a) v)/2 +
        (curvatureD ((N:ℝ)+a) v-curvatureD a v)/16)|) atTop
    (𝓝 |(∑' n : ℕ, curvature ((n:ℝ)+a) v) -
      (-curvaturePrimitive a v + curvature a v/2 - curvatureD a v/16)|) := by
    simpa [Function.comp_def, sub_eq_add_neg, neg_div] using h
  exact le_of_tendsto' hlim (curvature_finite_remainder a v ha hv)

/-- Retaining the cubic endpoint term gives the full positive v numerator. -/
theorem curvature_leading_lower (a v : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hv : 11/8 < v) :
    v/(v+a^2)^2 ≤ -curvaturePrimitive a v + curvature a v/2 := by
  have hp : 0 < a^2+v := by positivity
  have ha2 : a^2 ≤ a := by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha')]
  have hva : a^2 ≤ v := by linarith
  have h1 : a*(a^2+v) ≤ a*(3*v-a^2) :=
    mul_le_mul_of_nonneg_left (by linarith) ha
  have h2 : a^2*(a^2+v) ≤ a*(a^2+v) :=
    mul_le_mul_of_nonneg_right ha2 hp.le
  unfold curvaturePrimitive curvature
  have he : -((a^2-v)/(a^2+v)^2) +
      (2*a*(3*v-a^2)/(a^2+v)^3)/2 - v/(v+a^2)^2 =
      (a*(3*v-a^2)-a^2*(a^2+v))/(a^2+v)^3 := by
    field_simp [hp.ne', show v+a^2 ≠ 0 by positivity] <;> ring
  have hn : 0 ≤ (a*(3*v-a^2)-a^2*(a^2+v))/(a^2+v)^3 :=
    div_nonneg (sub_nonneg.mpr (h2.trans h1)) (by positivity)
  linarith only [he, hn]

theorem curvature_tsum_positive (a v : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hv : 11/8 < v) (hs : Summable (fun n : ℕ => curvature ((n:ℝ)+a) v)) :
    0 < ∑' n : ℕ, curvature ((n:ℝ)+a) v := by
  have hv0 : 0 < v := by linarith
  have h := (abs_le.mp (curvature_tsum_remainder a v ha hv0 hs)).1
  have hd := (abs_le.mp (curvatureD_abs_le a v hv0)).2
  have hl := curvature_leading_lower a v ha ha' hv
  rw [add_comm (a^2) v] at hd
  have hm : 0 < (v-11/8)/(v+a^2)^2 := div_pos (by linarith) (by positivity)
  have he : (v-11/8)/(v+a^2)^2 =
      v/(v+a^2)^2 - (6/(v+a^2)^2)/16 - 1/(v+a^2)^2 := by ring
  linarith only [h,hd,hl,hm,he]

/-! Direct bridge from the source trigamma series.  Working off the real
axis also handles a=0 and both signs of the ordinate. -/

theorem inv_square_summable : Summable (fun n : ℕ => 1/((n:ℝ)+1)^2) := by
  have h : Summable (fun n : ℕ => ((n:ℝ)^2)⁻¹) := by
    have h0 := Real.summable_nat_rpow_inv.mpr (by norm_num : (1:ℝ)<2)
    have heq : (fun n : ℕ => ((n:ℝ)^(2:ℝ))⁻¹) =
        fun n : ℕ => ((n:ℝ)^2)⁻¹ := by
      funext n
      rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    rwa [heq] at h0
  have hs := (summable_nat_add_iff 1).mpr h
  simpa only [Nat.cast_add, Nat.cast_one, one_div] using hs

theorem integerComplement_of_offreal {w : ℂ} (hw : w.im ≠ 0) :
    w ∈ Complex.integerComplement := by
  rintro ⟨k,hk⟩
  have hh := congrArg Complex.im hk
  simp at hh
  exact hw hh.symm

theorem trigamma_term_hasDerivAt (w : ℂ) (n : ℕ) (h : w+(n:ℂ) ≠ 0) :
    HasDerivAt (fun x : ℂ => 1/(x+(n:ℂ))^2) (-2/(w+(n:ℂ))^3) w := by
  have hlin : HasDerivAt (fun x : ℂ => x+(n:ℂ)) 1 w := by
    simpa using (hasDerivAt_id w).add_const (n:ℂ)
  have hs : HasDerivAt (fun x : ℂ => (x+(n:ℂ))^2) (2*(w+(n:ℂ))) w := by
    convert (hlin.pow 2) using 1 <;> first | rfl | ring
  have hi := hs.inv (pow_ne_zero 2 h)
  have heq : (fun x : ℂ => 1/(x+(n:ℂ))^2) =
      fun x : ℂ => ((x+(n:ℂ))^2)⁻¹ := by funext x; rw [one_div]
  rw [heq]
  refine hi.congr_deriv ?_
  field_simp [h] <;> ring

/-- The actual second complex derivative, not a surrogate real function. -/
theorem hasSum_digamma_second {z : ℂ} (ha : 0 ≤ z.re) (hy : z.im ≠ 0) :
    HasSum (fun n : ℕ => -2/(z+(n:ℂ))^3) (deriv (deriv Complex.digamma) z) := by
  let U : Set ℂ := {w : ℂ | -(1/2:ℝ) < w.re} ∩
    {w : ℂ | |z.im|/2 < |w.im|}
  have hypos : 0 < |z.im| := abs_pos.mpr hy
  have hy2 : 0 < z.im^2 := sq_pos_of_ne_zero hy
  have hUopen : IsOpen U := by
    apply IsOpen.inter
    · exact isOpen_lt continuous_const Complex.continuous_re
    · exact isOpen_lt continuous_const (continuous_abs.comp Complex.continuous_im)
  have hzU : z ∈ U := by
    change (-(1/2:ℝ) < z.re) ∧ (|z.im|/2 < |z.im|)
    constructor <;> linarith
  have hmem (w : ℂ) (hw : w ∈ U) : w ∈ Complex.integerComplement := by
    apply integerComplement_of_offreal
    intro he
    have hh : |z.im|/2 < |w.im| := hw.2
    rw [he, abs_zero] at hh
    linarith
  have hne (w : ℂ) (hw : w ∈ U) (n : ℕ) : w+(n:ℂ) ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    simp at hi
    have hh : |z.im|/2 < |w.im| := hw.2
    rw [hi, abs_zero] at hh
    linarith
  let F : ℕ → ℂ → ℂ := fun n w => 1/(w+(n:ℂ))^2
  let C : ℝ := 16+4/z.im^2
  let m : ℕ → ℝ := fun n => C/((n:ℝ)+1)^2
  have hms : Summable m := by
    have h := inv_square_summable.mul_left C
    simpa [m, div_eq_mul_inv, mul_assoc] using h
  have hdiff : ∀ n : ℕ, DifferentiableOn ℂ (F n) U := by
    intro n w hw
    exact (trigamma_term_hasDerivAt w n (hne w hw n)).differentiableAt.differentiableWithinAt
  have hbound : ∀ (n : ℕ) (w : ℂ), w ∈ U → ‖F n w‖ ≤ m n := by
    intro n w hw
    have hp : 0 < ‖w+(n:ℂ)‖ := norm_pos_iff.mpr (hne w hw n)
    have hn1 : 0 < (n:ℝ)+1 := by positivity
    change ‖(1:ℂ)/(w+(n:ℂ))^2‖ ≤ C/((n:ℝ)+1)^2
    rw [norm_div, norm_one, norm_pow]
    by_cases hn : n = 0
    · subst n
      simp only [Nat.cast_zero, add_zero, zero_add, one_pow, div_one] at hp ⊢
      have hi : |z.im|/2 < |w.im| := hw.2
      have hab := Complex.abs_im_le_norm w
      have hsq := pow_le_pow_left₀ (show 0 ≤ |z.im|/2 by positivity)
        (le_of_lt (lt_of_lt_of_le hi hab)) 2
      have hsq' : z.im^2 ≤ 4*‖w‖^2 := by nlinarith [sq_abs z.im]
      calc
        _ ≤ 4/z.im^2 := (div_le_div_iff₀ (pow_pos hp 2) hy2).2 (by linarith)
        _ ≤ C := by dsimp [C]; linarith
    · have hn0 : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hr : -(1/2:ℝ) < w.re := hw.1
      have hre : w.re+(n:ℝ) ≤ ‖w+(n:ℂ)‖ := by
        have h := (le_abs_self (w+(n:ℂ)).re).trans (Complex.abs_re_le_norm _)
        simpa only [Complex.add_re, Complex.natCast_re] using h
      have h4 : (n:ℝ)+1 ≤ 4*‖w+(n:ℂ)‖ := by linarith
      have hsq := pow_le_pow_left₀ hn1.le h4 2
      calc
        _ ≤ 16/((n:ℝ)+1)^2 :=
          (div_le_div_iff₀ (pow_pos hp 2) (pow_pos hn1 2)).2 (by nlinarith)
        _ ≤ C/((n:ℝ)+1)^2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          dsimp [C]
          have hpos : 0 ≤ 4/z.im^2 := by positivity
          linarith
  have hkey := Complex.hasSum_deriv_of_summable_norm hms hdiff hUopen hbound hzU
  have heq : (fun w : ℂ => ∑' n : ℕ, F n w) =ᶠ[nhds z]
      (deriv Complex.digamma) := by
    filter_upwards [hUopen.mem_nhds hzU] with w hw
    exact (Zeta23.Stirling.hasSum_trigamma (hmem w hw)).tsum_eq
  rw [heq.deriv_eq] at hkey
  have hfun : (fun n : ℕ => deriv (F n) z) =
      fun n : ℕ => -2/(z+(n:ℂ))^3 := by
    funext n
    exact (trigamma_term_hasDerivAt z n (hne z hzU n)).deriv
  rw [hfun] at hkey
  exact hkey

theorem re_second_term (u y : ℝ) (hy : y ≠ 0) :
    ((-2:ℂ)/((u:ℂ)+Complex.I*(y:ℂ))^3).re = curvature u (y^2) := by
  let w : ℂ := (u:ℂ)+Complex.I*(y:ℂ)
  have hre : w.re = u := by simp [w]
  have him : w.im = y := by simp [w]
  have hns : Complex.normSq w = u^2+y^2 := by
    rw [Complex.normSq_apply,hre,him]
    ring
  have hpow : Complex.normSq (w^3) = (u^2+y^2)^3 := by
    rw [map_pow, hns]
  have hrpow : (w^3).re = u^3-3*u*y^2 := by
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, hre, him]
    ring
  change ((-2:ℂ)/(w^3)).re = curvature u (y^2)
  rw [div_eq_mul_inv, Complex.mul_re, Complex.inv_re, hpow, hrpow]
  have h2re : (-2:ℂ).re = -2 := by norm_num
  have h2im : (-2:ℂ).im = 0 := by norm_num
  rw [h2re, h2im, zero_mul, sub_zero]
  unfold curvature
  ring

/-- Explicit nonconditional curvature theorem for the actual digamma. -/
theorem digamma_second_re_pos (a y : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hy : 11/8 < y^2) :
    0 < (deriv (deriv Complex.digamma) ((a:ℂ)+Complex.I*(y:ℂ))).re := by
  have hy0 : y ≠ 0 := by intro h; rw [h] at hy; norm_num at hy
  let z : ℂ := (a:ℂ)+Complex.I*(y:ℂ)
  have hza : 0 ≤ z.re := by simpa [z] using ha
  have hzy : z.im ≠ 0 := by simpa [z] using hy0
  have hc := hasSum_digamma_second hza hzy
  have hr := Complex.reCLM.hasSum hc
  have hseries : HasSum (fun n : ℕ => curvature ((n:ℝ)+a) (y^2))
      (deriv (deriv Complex.digamma) z).re := by
    refine hr.congr_fun fun n => ?_
    symm
    change ((-2:ℂ)/(z+(n:ℂ))^3).re = curvature ((n:ℝ)+a) (y^2)
    rw [show z+(n:ℂ) = ((((n:ℝ)+a):ℝ):ℂ)+Complex.I*(y:ℂ) by
      dsimp [z]; push_cast; ring]
    exact re_second_term _ y hy0
  have hp := curvature_tsum_positive a (y^2) ha ha' hy hseries.summable
  rw [hseries.tsum_eq] at hp
  exact hp

/-! Sharp threshold: scalar comparison on the compact intermediate range.
The slightly weaker tail budget 5/8 simplifies the formal proof without
changing the threshold theorem. -/

def sharpMargin (v : ℝ) : ℝ :=
  2*(3*v-1/4)/(v+1/4)^3-6/(1+v)^2-5/8

def sharpPoly (v : ℝ) : ℝ :=
  -309+1914*v+3219*v^2-860*v^3-880*v^4-320*v^5

theorem sharpPoly_certificate (v : ℝ) :
    512*9^5*sharpPoly v =
      180992*(11-8*v)^5 + 2806336*(8*v-2)*(11-8*v)^4 +
      10837136*(8*v-2)^2*(11-8*v)^3 +
      16069052*(8*v-2)^3*(11-8*v)^2 +
      8897320*(8*v-2)^4*(11-8*v) + 744815*(8*v-2)^5 := by
  unfold sharpPoly
  ring

theorem sharpPoly_pos (v : ℝ) (hl : 1/4 ≤ v) (hr : v ≤ 11/8) :
    0 < sharpPoly v := by
  have hx : 0 ≤ 8*v-2 := by linarith
  have hy : 0 ≤ 11-8*v := by linarith
  have h : 0 < 512*9^5*sharpPoly v := by
    rw [sharpPoly_certificate]
    rcases lt_or_eq_of_le hy with hy' | hy'
    · have h0 : 0 < 180992*(11-8*v)^5 := by positivity
      have h1 : 0 ≤ 2806336*(8*v-2)*(11-8*v)^4 := by positivity
      have h2 : 0 ≤ 10837136*(8*v-2)^2*(11-8*v)^3 := by positivity
      have h3 : 0 ≤ 16069052*(8*v-2)^3*(11-8*v)^2 := by positivity
      have h4 : 0 ≤ 8897320*(8*v-2)^4*(11-8*v) := by positivity
      have h5 : 0 ≤ 744815*(8*v-2)^5 := by positivity
      linarith only [h0,h1,h2,h3,h4,h5]
    · have hv : v = 11/8 := by linarith
      rw [hv]
      norm_num
  nlinarith only [h]

theorem sharpMargin_pos (v : ℝ) (hl : 1/4 ≤ v) (hr : v ≤ 11/8) :
    0 < sharpMargin v := by
  have hv : 0 < v := by linarith
  have h1 : 0 < v+1/4 := by positivity
  have h2 : 0 < 1+v := by positivity
  have heq : 512*(v+1/4)^3*(1+v)^2*sharpMargin v = sharpPoly v := by
    unfold sharpMargin sharpPoly
    field_simp [h1.ne',h2.ne'] <;> ring
  by_contra! hn
  have h := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 512*(v+1/4)^3*(1+v)^2 by positivity) hn
  rw [heq] at h
  exact (not_lt_of_ge h) (sharpPoly_pos v hl hr)

theorem curvature_head_lower (a v : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hv : 1/4 ≤ v) :
    a*(2*(3*v-1/4)/(v+1/4)^3) ≤ curvature a v := by
  have ha2 : a^2 ≤ 1/4 := by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha')]
  have hv0 : 0 < v := by linarith
  have hn : 0 ≤ 2*(3*v-1/4) := by linarith
  unfold curvature
  rw [show 2*a*(3*v-a^2)/(a^2+v)^3 =
    a*(2*(3*v-a^2)/(a^2+v)^3) by ring]
  apply mul_le_mul_of_nonneg_left _ ha
  calc
    _ ≤ 2*(3*v-1/4)/(a^2+v)^3 := by
      apply div_le_div_of_nonneg_left hn (by positivity)
      exact pow_le_pow_left₀ (by positivity) (show a^2+v ≤ v+1/4 by linarith) 3
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Use the previously audited derivative bound instead of minimizing blocks. -/
theorem curvature_shift_lower (x a v : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hv : 0 < v) :
    curvature x v - a*(6/(x^2+v)^2) ≤ curvature (x+a) v := by
  have hbound (t : ℝ) (ht : t ∈ Set.Icc x (x+a)) :
      ‖curvatureD t v‖ ≤ 6/(x^2+v)^2 := by
    rw [Real.norm_eq_abs]
    apply (curvatureD_abs_le t v hv).trans
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have ht0 : 0 ≤ t := hx.trans ht.1
    have hs : x^2 ≤ t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht.1) (show 0 ≤ t+x by linarith)]
    gcongr
  have h := (convex_Icc x (x+a)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (curvature_hasDerivAt t v hv).hasDerivWithinAt)
    hbound (show x ∈ Set.Icc x (x+a) from ⟨le_rfl,by linarith⟩)
    (show x+a ∈ Set.Icc x (x+a) from ⟨by linarith,le_rfl⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show x+a-x=a by ring, abs_of_nonneg ha] at h
  have hl := (abs_le.mp h).1
  linarith only [hl]

/-- Exact telescope for the fourth-power tail; no integration needed. -/
theorem recip_four_le_telescoping (x : ℝ) (hx : 2 ≤ x) :
    1/x^4 ≤ (1/3:ℝ)*(1/(x-1)^3-1/x^3) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x-1 := by linarith
  have heq : (1/3:ℝ)*(1/(x-1)^3-1/x^3) =
      (3*x^2-3*x+1)/(3*(x-1)^3*x^3) := by
    field_simp [hx0.ne',hx1.ne'] <;> ring
  rw [heq]
  apply (div_le_div_iff₀ (pow_pos hx0 4) (by positivity)).2
  have hb : 3*(x-1)^3 ≤ x*(3*x^2-3*x+1) := by
    nlinarith [sq_nonneg (x-1)]
  have hs := mul_le_mul_of_nonneg_right hb (pow_nonneg hx0.le 3)
  nlinarith only [hs]

theorem fourth_tail_partial (N : ℕ) :
    (∑ n ∈ Finset.range N, 1/((n:ℝ)+3)^4) ≤ 1/24 := by
  let pot : ℕ → ℝ := fun n => 1/(3*((n:ℝ)+2)^3)
  have h : ∀ j : ℕ, (∑ n ∈ Finset.range j, 1/((n:ℝ)+3)^4)+pot j ≤ pot 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ]
      have ht := recip_four_le_telescoping ((j:ℝ)+3) (by linarith [Nat.cast_nonneg (α := ℝ) j])
      have he : 1/((j:ℝ)+3)^4 ≤ pot j-pot (j+1) := by
        dsimp [pot]
        push_cast
        rw [show (j:ℝ)+1+2=(j:ℝ)+3 by ring]
        rw [show (j:ℝ)+3-1=(j:ℝ)+2 by ring] at ht
        have h2 : (j:ℝ)+2 ≠ 0 := ne_of_gt (by positivity)
        have h3 : (j:ℝ)+3 ≠ 0 := ne_of_gt (by positivity)
        convert ht using 1 <;> field_simp [h2,h3] <;> ring
      linarith only [ih,he]
  have hN := h N
  have hn : 0 ≤ pot N := by dsimp [pot]; positivity
  have hz : pot 0 = 1/24 := by norm_num [pot]
  linarith only [hN,hn,hz]

/-- Differentiation in squared height, rather than in abscissa. -/
theorem curvature_v_hasDerivAt (x v : ℝ) (hv : 0 < v) :
    HasDerivAt (curvature x) (12*x*(x^2-v)/(x^2+v)^4) v := by
  have hp : 0 < x^2+v := by positivity
  have hb : HasDerivAt (fun t : ℝ => x^2+t) 1 v := by
    simpa using (hasDerivAt_id v).const_add (x^2)
  have hd : HasDerivAt (fun t : ℝ => (x^2+t)^3) (3*(x^2+v)^2) v := by
    convert hb.pow 3 using 1 <;> first | rfl | ring
  have hn : HasDerivAt (fun t : ℝ => 2*x*(3*t-x^2)) (2*x*3) v := by
    have h := (((hasDerivAt_id v).const_mul (3:ℝ)).sub_const (x^2)).const_mul (2*x)
    simpa using h
  have h := hn.fun_div hd (pow_ne_zero 3 hp.ne')
  change HasDerivAt (fun t : ℝ => 2*x*(3*t-x^2)/(x^2+t)^3)
    (12*x*(x^2-v)/(x^2+v)^4) v
  refine h.congr_deriv ?_
  field_simp [hp.ne'] <;> ring

theorem axial_term_strictMono (x : ℝ) (hx : 1 ≤ x) :
    StrictMonoOn (curvature x) (Set.Ioc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc 0 1)
  · intro v hv
    exact (curvature_v_hasDerivAt x v hv.1).continuousAt.continuousWithinAt
  · intro v hv
    rw [interior_Ioc] at hv
    rw [(curvature_v_hasDerivAt x v hv.1).deriv]
    have hxs : 1 ≤ x^2 := by nlinarith [mul_nonneg (show 0 ≤ x-1 by linarith) (show 0 ≤ x+1 by linarith)]
    have h : 0 < x^2-v := by linarith [hv.2]
    have hx0 : 0 < x := by linarith
    have hv0 : 0 < v := hv.1
    exact div_pos (mul_pos (mul_pos (by norm_num) hx0) h)
      (pow_pos (add_pos_of_nonneg_of_pos (sq_nonneg x) hv0) 4)

/-! Sum-level comparison: use the actual complex derivative series,
not an abstract summability assumption. -/

def curvatureSum (a v : ℝ) : ℝ :=
  ∑' n : ℕ, curvature ((n:ℝ)+a) v

theorem curvature_hasSum_real (a y : ℝ) (ha : 0 ≤ a) (hy : y ≠ 0) :
    HasSum (fun n : ℕ => curvature ((n:ℝ)+a) (y^2))
      (deriv (deriv Complex.digamma) ((a:ℂ)+Complex.I*(y:ℂ))).re := by
  let z : ℂ := (a:ℂ)+Complex.I*(y:ℂ)
  have hza : 0 ≤ z.re := by simpa [z] using ha
  have hzy : z.im ≠ 0 := by simpa [z] using hy
  have hc := hasSum_digamma_second hza hzy
  have hr := Complex.reCLM.hasSum hc
  change HasSum (fun n : ℕ => curvature ((n:ℝ)+a) (y^2))
    (deriv (deriv Complex.digamma) z).re
  refine hr.congr_fun fun n => ?_
  symm
  change ((-2:ℂ)/(z+(n:ℂ))^3).re = curvature ((n:ℝ)+a) (y^2)
  rw [show z+(n:ℂ) = ((((n:ℝ)+a):ℝ):ℂ)+Complex.I*(y:ℂ) by
    dsimp [z]; push_cast; ring]
  exact re_second_term _ y hy

theorem curvatureSum_eq_digamma (a y : ℝ) (ha : 0 ≤ a) (hy : y ≠ 0) :
    curvatureSum a (y^2) =
      (deriv (deriv Complex.digamma) ((a:ℂ)+Complex.I*(y:ℂ))).re :=
  (curvature_hasSum_real a y ha hy).tsum_eq

theorem curvature_summable (a v : ℝ) (ha : 0 ≤ a) (hv : 0 < v) :
    Summable (fun n : ℕ => curvature ((n:ℝ)+a) v) := by
  have h := (curvature_hasSum_real a (Real.sqrt v) ha
    (Real.sqrt_pos.mpr hv).ne').summable
  rwa [Real.sq_sqrt hv.le] at h

theorem curvature_shift_coarse (x a v : ℝ) (hx : 0 < x)
    (ha : 0 ≤ a) (hv : 0 < v) :
    -(6*a)*(1/x^4) ≤ curvature (x+a) v-curvature x v := by
  have h := curvature_shift_lower x a v hx.le ha hv
  have hd : 6/(x^2+v)^2 ≤ 6/x^4 := by
    rw [show x^4=(x^2)^2 by ring]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    gcongr
    linarith
  have hm := mul_le_mul_of_nonneg_left hd ha
  have he : a*(6/x^4) = (6*a)*(1/x^4) := by ring
  linarith only [h,hm,he]

theorem curvature_tail_diff_partial (a v : ℝ) (ha : 0 ≤ a)
    (hv : 0 < v) (N : ℕ) :
    -a/4 ≤ ∑ n ∈ Finset.range N,
      (curvature ((n:ℝ)+3+a) v-curvature ((n:ℝ)+3) v) := by
  have h : (-(6*a))*(∑ n ∈ Finset.range N, 1/((n:ℝ)+3)^4) ≤
      ∑ n ∈ Finset.range N, (curvature ((n:ℝ)+3+a) v-curvature ((n:ℝ)+3) v) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n _
    exact curvature_shift_coarse ((n:ℝ)+3) a v (by positivity) ha hv
  have hb := mul_le_mul_of_nonneg_left (fourth_tail_partial N)
    (show 0 ≤ 6*a by positivity)
  have he : -(6*a)*(∑ n ∈ Finset.range N, 1/((n:ℝ)+3)^4) =
      -(6*a*(∑ n ∈ Finset.range N, 1/((n:ℝ)+3)^4)) := by ring
  rw [he] at h
  linarith only [h,hb]

theorem curvature_tail_diff_lower (a v : ℝ) (ha : 0 ≤ a) (hv : 0 < v) :
    -a/4 ≤ (∑' n : ℕ, curvature ((n:ℝ)+3+a) v) -
      (∑' n : ℕ, curvature ((n:ℝ)+3) v) := by
  have hsa : Summable (fun n : ℕ => curvature ((n:ℝ)+3+a) v) := by
    have h := (summable_nat_add_iff 3).mpr (curvature_summable a v ha hv)
    simpa only [Nat.cast_add, Nat.cast_ofNat] using h
  have hs0 : Summable (fun n : ℕ => curvature ((n:ℝ)+3) v) := by
    have h := (summable_nat_add_iff 3).mpr (curvature_summable 0 v le_rfl hv)
    simpa only [Nat.cast_add, Nat.cast_ofNat, add_zero] using h
  have hd := hsa.sub hs0
  have hh : -a/4 ≤ ∑' n : ℕ,
      (curvature ((n:ℝ)+3+a) v-curvature ((n:ℝ)+3) v) :=
    ge_of_tendsto hd.tendsto_sum_tsum_nat
      (Filter.Eventually.of_forall (curvature_tail_diff_partial a v ha hv))
  rw [hsa.tsum_sub hs0] at hh
  exact hh

theorem curvatureSum_split3 (a v : ℝ) (ha : 0 ≤ a) (hv : 0 < v) :
    curvatureSum a v = curvature a v + curvature (1+a) v +
      curvature (2+a) v + (∑' n : ℕ, curvature ((n:ℝ)+3+a) v) := by
  unfold curvatureSum
  have h := (curvature_summable a v ha hv).sum_add_tsum_nat_add 3
  simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Nat.cast_add] using h.symm

/-- Uniform comparison to the imaginary axis throughout the intermediate strip. -/
theorem curvatureSum_axis_lower (a v : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hl : 1/4 ≤ v) (hr : v ≤ 11/8) :
    curvatureSum 0 v + a*sharpMargin v ≤ curvatureSum a v := by
  have hv : 0 < v := by linarith
  have hhead := curvature_head_lower a v ha ha' hl
  have h1 := curvature_shift_lower 1 a v (by norm_num) ha hv
  have h2 := curvature_shift_coarse 2 a v (by norm_num) ha hv
  have ht := curvature_tail_diff_lower a v ha hv
  have hzero : curvature 0 v = 0 := by simp [curvature]
  rw [curvatureSum_split3 a v ha hv, curvatureSum_split3 0 v le_rfl hv]
  simp only [add_zero,hzero,zero_add]
  norm_num at h1 h2
  have he : a*sharpMargin v =
      a*(2*(3*v-1/4)/(v+1/4)^3)-a*(6/(1+v)^2)-3*a/8-a/4 := by
    unfold sharpMargin
    ring
  rw [he]
  linarith only [hhead,h1,h2,ht]

theorem curvatureSum_axis_strict (a v : ℝ) (ha : 0 < a) (ha' : a ≤ 1/2)
    (hl : 1/4 ≤ v) (hr : v ≤ 11/8) :
    curvatureSum 0 v < curvatureSum a v := by
  have h := curvatureSum_axis_lower a v ha.le ha' hl hr
  have hp := mul_pos ha (sharpMargin_pos v hl hr)
  linarith

theorem axialSum_strictMono : StrictMonoOn (curvatureSum 0) (Set.Ioc 0 1) := by
  intro u hu v hv huv
  have hsu := curvature_summable 0 u le_rfl hu.1
  have hsv := curvature_summable 0 v le_rfl hv.1
  unfold curvatureSum
  apply Summable.tsum_lt_tsum (i := 1) _ _ hsu hsv
  · intro n
    by_cases hn : n=0
    · subst n
      simp [curvature]
    · have hnx : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      simpa only [add_zero] using (axial_term_strictMono _ hnx hu hv huv).le
  · simpa only [Nat.cast_one,add_zero] using
      axial_term_strictMono 1 (by norm_num) hu hv huv

/-! Existence and uniqueness of the sharp axial zero. -/

theorem curvature_ge_neg_cube (x v : ℝ) (hx : 0 < x) (hv : 0 < v) :
    -2/x^3 ≤ curvature x v := by
  have hp : 0 < x^2+v := by positivity
  unfold curvature
  apply (div_le_div_iff₀ (pow_pos hx 3) (pow_pos hp 3)).2
  have he : 2*x*(3*v-x^2)*x^3 - (-2)*(x^2+v)^3 =
      12*x^4*v+6*x^2*v^2+2*v^3 := by ring
  have hn : 0 ≤ 12*x^4*v+6*x^2*v^2+2*v^3 := by positivity
  linarith only [he,hn]

theorem cube_tail4_partial (N : ℕ) :
    (∑ n ∈ Finset.range N, 2/((n:ℝ)+4)^3) ≤ 1/9 := by
  let pot : ℕ → ℝ := fun n => 1/((n:ℝ)+3)^2
  have h : ∀ j : ℕ,
      (∑ n ∈ Finset.range j, 2/((n:ℝ)+4)^3)+pot j ≤ pot 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ]
      have hstep : 2/((j:ℝ)+4)^3 ≤ pot j-pot (j+1) := by
        dsimp [pot]
        push_cast
        rw [show (j:ℝ)+1+3=(j:ℝ)+4 by ring]
        have h3 : 0 < (j:ℝ)+3 := by positivity
        have h4 : 0 < (j:ℝ)+4 := by positivity
        have he : 1/((j:ℝ)+3)^2-1/((j:ℝ)+4)^2 =
            (2*(j:ℝ)+7)/(((j:ℝ)+3)^2*((j:ℝ)+4)^2) := by
          field_simp [h3.ne',h4.ne'] <;> ring
        rw [he]
        apply (div_le_div_iff₀ (pow_pos h4 3) (by positivity)).2
        have hb : 2*((j:ℝ)+3)^2 ≤ (2*(j:ℝ)+7)*((j:ℝ)+4) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) j]
        have hs := mul_le_mul_of_nonneg_right hb (sq_nonneg ((j:ℝ)+4))
        nlinarith only [hs]
      linarith only [ih,hstep]
  have hN := h N
  have hp : 0 ≤ pot N := by dsimp [pot]; positivity
  have hz : pot 0 = 1/9 := by norm_num [pot]
  linarith only [hN,hp,hz]

theorem axial_tail4_lower (v : ℝ) (hv : 0 < v) :
    -(1/9:ℝ) ≤ ∑' n : ℕ, curvature ((n:ℝ)+4) v := by
  have hs : Summable (fun n : ℕ => curvature ((n:ℝ)+4) v) := by
    have h := (summable_nat_add_iff 4).mpr (curvature_summable 0 v le_rfl hv)
    simpa only [Nat.cast_add,Nat.cast_ofNat,add_zero] using h
  apply ge_of_tendsto hs.tendsto_sum_tsum_nat
  apply Filter.Eventually.of_forall
  intro N
  have h : -(∑ n ∈ Finset.range N, 2/((n:ℝ)+4)^3) ≤
      ∑ n ∈ Finset.range N, curvature ((n:ℝ)+4) v := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro n _
    have ht := curvature_ge_neg_cube ((n:ℝ)+4) v (by positivity) hv
    simpa only [neg_div] using ht
  linarith only [h,cube_tail4_partial N]

theorem axial_head4_lower (v : ℝ) (hv : 0 < v) :
    curvature 1 v+curvature 2 v+curvature 3 v-1/9 ≤ curvatureSum 0 v := by
  have hs := (curvature_summable 0 v le_rfl hv).sum_add_tsum_nat_add 4
  have he : curvatureSum 0 v = curvature 1 v+curvature 2 v+curvature 3 v+
      (∑' n : ℕ, curvature ((n:ℝ)+4) v) := by
    unfold curvatureSum
    have hz : curvature 0 v=0 := by simp [curvature]
    simpa only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
      Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,Nat.cast_add,add_zero,zero_add,hz] using hs.symm
  rw [he]
  linarith only [axial_tail4_lower v hv]

theorem axial_quarter_neg : curvatureSum 0 (1/4) < 0 := by
  have hs := curvature_summable 0 (1/4) le_rfl (by norm_num)
  unfold curvatureSum
  have hz : Summable (fun _ : ℕ => (0:ℝ)) := summable_zero
  have hle (n : ℕ) : curvature ((n:ℝ)+0) (1/4) ≤ 0 := by
    by_cases hn : n=0
    · subst n
      simp [curvature]
    · have hnx : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hsq : 1 ≤ (n:ℝ)^2 := by
        nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)-1 by linarith)
          (show 0 ≤ (n:ℝ)+1 by linarith)]
      simp only [add_zero,curvature]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (by positivity)
  have hlt : curvature ((1:ℕ):ℝ) (1/4) < 0 := by norm_num [curvature]
  have h := Summable.tsum_lt_tsum
    (f := fun n : ℕ => curvature ((n:ℝ)+0) (1/4))
    (g := fun _ : ℕ => (0:ℝ)) (i := 1) hle (by simpa only [add_zero] using hlt) hs hz
  simpa using h

theorem axial_half_pos : 0 < curvatureSum 0 (1/2) := by
  have h := axial_head4_lower (1/2) (by norm_num)
  have hp : 0 < curvature 1 (1/2)+curvature 2 (1/2)+curvature 3 (1/2)-1/9 := by
    norm_num [curvature]
  exact hp.trans_le h

theorem axial_large_pos (v : ℝ) (hl : 1 ≤ v) (hr : v ≤ 11/8) :
    0 < curvatureSum 0 v := by
  have hv : 0 < v := by linarith
  have hmono : AntitoneOn (curvature 1) (Set.Icc 1 (11/8)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 1 (11/8))
    · intro t ht
      exact (curvature_v_hasDerivAt 1 t (by linarith [ht.1])).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (curvature_v_hasDerivAt 1 t (by linarith [ht.1])).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(curvature_v_hasDerivAt 1 t (by linarith [ht.1])).deriv]
      apply div_nonpos_of_nonpos_of_nonneg
      · nlinarith [ht.1]
      · positivity
  have h1 := hmono (show v ∈ Set.Icc (1:ℝ) (11/8) from ⟨hl,hr⟩)
    (show (11/8:ℝ) ∈ Set.Icc 1 (11/8) from ⟨by norm_num,le_rfl⟩) hr
  have h2 := curvature_ge_neg_cube 2 v (by norm_num) hv
  have h3 := curvature_ge_neg_cube 3 v (by norm_num) hv
  have ht := axial_head4_lower v hv
  have hc : curvature 1 (11/8) = 3200/6859 := by norm_num [curvature]
  rw [hc] at h1
  norm_num at h2 h3
  linarith only [h1,h2,h3,ht]

theorem axialSum_continuousOn : ContinuousOn (curvatureSum 0) (Set.Ioi 0) := by
  let U : Set ℂ := {z : ℂ | z.im ≠ 0}
  have hU : IsOpen U := by
    change IsOpen (Complex.im ⁻¹' {r : ℝ | r ≠ 0})
    exact isOpen_ne.preimage Complex.continuous_im
  have hd : DifferentiableOn ℂ Complex.digamma U := fun w hw =>
    (Zeta23.Stirling.differentiableAt_digamma
      (integerComplement_of_offreal hw)).differentiableWithinAt
  have hA := hd.analyticOnNhd hU
  have hpath : Continuous (fun v : ℝ => (0:ℂ)+Complex.I*(Real.sqrt v:ℂ)) := by fun_prop
  have hmap : Set.MapsTo (fun v : ℝ => (0:ℂ)+Complex.I*(Real.sqrt v:ℂ))
      (Set.Ioi 0) U := by
    intro v hv
    change ((0:ℂ)+Complex.I*(Real.sqrt v:ℂ)).im ≠ 0
    simpa using (Real.sqrt_pos.mpr hv).ne'
  have hc := hA.deriv.deriv.continuousOn.comp hpath.continuousOn hmap
  have hr := Complex.continuous_re.comp_continuousOn hc
  apply hr.congr
  intro v hv
  have he := curvatureSum_eq_digamma 0 (Real.sqrt v) le_rfl
    (Real.sqrt_pos.mpr hv).ne'
  rw [Real.sq_sqrt (le_of_lt hv)] at he
  simpa only [Complex.ofReal_zero,Function.comp_def] using he

theorem axial_root_exists : ∃ u : ℝ, 1/4 < u ∧ u < 1/2 ∧ curvatureSum 0 u = 0 := by
  have hc : ContinuousOn (curvatureSum 0) (Set.Icc (1/4) (1/2)) :=
    axialSum_continuousOn.mono (fun x hx => by
      change 0 < x
      linarith [hx.1])
  have hz : (0:ℝ) ∈ Set.Icc (curvatureSum 0 (1/4)) (curvatureSum 0 (1/2)) :=
    ⟨axial_quarter_neg.le,axial_half_pos.le⟩
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc (by norm_num : (1/4:ℝ) ≤ 1/2) hc hz
  have hl : 1/4 < u := by
    rcases lt_or_eq_of_le hu.1 with h | h
    · exact h
    · rw [← h] at he
      linarith only [axial_quarter_neg,he]
  have hr : u < 1/2 := by
    rcases lt_or_eq_of_le hu.2 with h | h
    · exact h
    · rw [h] at he
      linarith only [axial_half_pos,he]
  exact ⟨u,hl,hr,he⟩

/-- Sharp threshold for the real series, with existence and uniqueness
of the positive axial zero explicit, not assumed. -/
theorem sharp_threshold_exists :
    ∃ u : ℝ, 1/4 < u ∧ u < 1/2 ∧
      (∀ v : ℝ, 0 < v → (curvatureSum 0 v = 0 ↔ v = u)) ∧
      (∀ v : ℝ, 0 < v → ((∀ a : ℝ, 0 ≤ a → a ≤ 1/2 →
        0 < curvatureSum a v) ↔ u < v)) := by
  obtain ⟨u,hl,hr,hu⟩ := axial_root_exists
  have huI : u ∈ Set.Ioc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hneg (v : ℝ) (hv : 0 < v) (hvu : v < u) : curvatureSum 0 v < 0 := by
    have hvI : v ∈ Set.Ioc (0:ℝ) 1 := ⟨hv,by linarith⟩
    have h := axialSum_strictMono hvI huI hvu
    rw [hu] at h
    exact h
  have hpos (v : ℝ) (hvu : u < v) : 0 < curvatureSum 0 v := by
    have hv : 0 < v := by linarith
    by_cases h1 : v ≤ 1
    · have hvI : v ∈ Set.Ioc (0:ℝ) 1 := ⟨hv,h1⟩
      have h := axialSum_strictMono huI hvI hvu
      rw [hu] at h
      exact h
    · by_cases h2 : v ≤ 11/8
      · exact axial_large_pos v (by linarith) h2
      · exact curvature_tsum_positive 0 v le_rfl (by norm_num) (by linarith)
          (curvature_summable 0 v le_rfl hv)
  refine ⟨u,hl,hr,?_,?_⟩
  · intro v hv
    constructor
    · intro he
      rcases lt_trichotomy v u with h | h | h
      · exact False.elim ((ne_of_lt (hneg v hv h)) he)
      · exact h
      · exact False.elim ((ne_of_gt (hpos v h)) he)
    · intro he
      rwa [he]
  · intro v hv
    constructor
    · intro h
      have h0 := h 0 le_rfl (by norm_num)
      by_contra! hle
      rcases lt_or_eq_of_le hle with hlt | he
      · linarith only [hneg v hv hlt,h0]
      · rw [he,hu] at h0
        exact (lt_irrefl 0) h0
    · intro huv a ha ha'
      by_cases hupper : v ≤ 11/8
      · have hvq : 1/4 ≤ v := by linarith
        have hb := curvatureSum_axis_lower a v ha ha' hvq hupper
        have hm := mul_nonneg ha (sharpMargin_pos v hvq hupper).le
        linarith only [hb,hm,hpos v huv]
      · exact curvature_tsum_positive a v ha ha' (by linarith)
          (curvature_summable a v ha hv)

/-- Sharp positivity of the original complex digamma derivative. -/
theorem digamma_sharp_threshold :
    ∃ u : ℝ, 1/4 < u ∧ u < 1/2 ∧
      (∀ v : ℝ, 0 < v →
        ((deriv (deriv Complex.digamma) (Complex.I*(Real.sqrt v:ℂ))).re = 0 ↔ v=u)) ∧
      (∀ y : ℝ, y ≠ 0 →
        ((∀ a : ℝ, 0 ≤ a → a ≤ 1/2 →
          0 < (deriv (deriv Complex.digamma) ((a:ℂ)+Complex.I*(y:ℂ))).re) ↔ u < y^2)) := by
  obtain ⟨u,hl,hr,hzero,hpos⟩ := sharp_threshold_exists
  refine ⟨u,hl,hr,?_,?_⟩
  · intro v hv
    have he := curvatureSum_eq_digamma 0 (Real.sqrt v) le_rfl (Real.sqrt_pos.mpr hv).ne'
    rw [Real.sq_sqrt hv.le] at he
    simp only [Complex.ofReal_zero,zero_add] at he
    rw [← he]
    exact hzero v hv
  · intro y hy
    have hv : 0 < y^2 := sq_pos_of_ne_zero hy
    have h := hpos (y^2) hv
    constructor
    · intro hp
      apply h.mp
      intro a ha ha'
      rw [curvatureSum_eq_digamma a y ha hy]
      exact hp a ha ha'
    · intro hu a ha ha'
      rw [← curvatureSum_eq_digamma a y ha hy]
      exact (h.mpr hu) a ha ha'

/-! Symmetric curvature: reuse the accepted real series for duplication and
derive the actual horizontal real derivatives on the entire off-real line. -/

theorem curvature_double (t v : ℝ) (hv : 0 < v) :
    curvature (2*t) (4*v) = curvature t v / 8 := by
  have h1 : t^2+v ≠ 0 := ne_of_gt (by positivity)
  have h2 : (2*t)^2+4*v ≠ 0 := ne_of_gt (by positivity)
  unfold curvature
  field_simp [h1,h2] <;> ring

/-- Twice-differentiated duplication, via the even/odd split of the already
accepted absolutely convergent real series. The coefficient is 8, not 4. -/
theorem curvatureSum_duplication (a v : ℝ) (ha : 0 ≤ a) (hv : 0 < v) :
    curvatureSum a v + curvatureSum (a+1/2) v = 8*curvatureSum (2*a) (4*v) := by
  let f : ℕ → ℝ := fun n => curvature ((n:ℝ)+2*a) (4*v)
  have he : HasSum (fun n : ℕ => f (2*n)) ((1/8:ℝ)*curvatureSum a v) := by
    have h := (curvature_summable a v ha hv).hasSum.mul_left (1/8:ℝ)
    apply h.congr_fun
    intro n
    dsimp [f]
    rw [show (((2*n:ℕ):ℝ)+2*a)=2*((n:ℝ)+a) by push_cast; ring]
    rw [curvature_double _ v hv]
    ring
  have ho : HasSum (fun n : ℕ => f (2*n+1)) ((1/8:ℝ)*curvatureSum (a+1/2) v) := by
    have h := (curvature_summable (a+1/2) v (by linarith) hv).hasSum.mul_left (1/8:ℝ)
    apply h.congr_fun
    intro n
    dsimp [f]
    rw [show (((2*n+1:ℕ):ℝ)+2*a)=2*((n:ℝ)+(a+1/2)) by push_cast; ring]
    rw [curvature_double _ v hv]
    ring
  have h := (he.even_add_odd ho).tsum_eq
  change curvatureSum (2*a) (4*v) =
      (1/8:ℝ)*curvatureSum a v+(1/8:ℝ)*curvatureSum (a+1/2) v at h
  linarith only [h]

theorem curvatureSum_at_root_pos (u a : ℝ) (hl : 1/4 < u) (hr : u < 1/2)
    (hu : curvatureSum 0 u = 0) (ha : 0 < a) (ha' : a ≤ 1/2) :
    0 < curvatureSum a u := by
  have h := curvatureSum_axis_strict a u ha ha' hl.le (by linarith)
  rwa [hu] at h

theorem curvatureSum_axis_neg_below_root (u v : ℝ) (hl : 1/4 < u) (hr : u < 1/2)
    (hu : curvatureSum 0 u = 0) (hv : 0 < v) (hvu : v < u) :
    curvatureSum 0 v < 0 := by
  have huI : u ∈ Set.Ioc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hvI : v ∈ Set.Ioc (0:ℝ) 1 := ⟨hv,by linarith⟩
  have h := axialSum_strictMono hvI huI hvu
  rwa [hu] at h

theorem digamma_analytic_offreal :
    AnalyticOnNhd ℂ Complex.digamma {z : ℂ | z.im ≠ 0} := by
  have hU : IsOpen {z : ℂ | z.im ≠ 0} := by
    change IsOpen (Complex.im ⁻¹' {r : ℝ | r ≠ 0})
    exact isOpen_ne.preimage Complex.continuous_im
  have hd : DifferentiableOn ℂ Complex.digamma {z : ℂ | z.im ≠ 0} :=
    fun w hw => (Zeta23.Stirling.differentiableAt_digamma
      (integerComplement_of_offreal hw)).differentiableWithinAt
  exact hd.analyticOnNhd hU

/-- Restrict a complex derivative to a real horizontal line. -/
theorem horizontal_re_hasDerivAt {f : ℂ → ℂ} {d : ℂ} (x y : ℝ)
    (h : HasDerivAt f d ((x:ℂ)+Complex.I*(y:ℂ))) :
    HasDerivAt (fun t : ℝ => (f ((t:ℂ)+Complex.I*(y:ℂ))).re) d.re x := by
  have ht : HasDerivAt (fun z : ℂ => z+Complex.I*(y:ℂ)) 1 (x:ℂ) := by
    simpa using (hasDerivAt_id (x:ℂ)).add_const (Complex.I*(y:ℂ))
  have hh := h.comp (x:ℂ) ht
  simpa only [Function.comp_def,mul_one] using hh.real_of_complex

def realDigammaLine (y x : ℝ) : ℝ :=
  (Complex.digamma ((x:ℂ)+Complex.I*(y:ℂ))).re

def symmetricDigamma (y x : ℝ) : ℝ :=
  realDigammaLine y x + realDigammaLine y (1/2-x)

theorem realDigammaLine_first (y x : ℝ) (hy : y ≠ 0) :
    HasDerivAt (realDigammaLine y)
      (deriv Complex.digamma ((x:ℂ)+Complex.I*(y:ℂ))).re x := by
  have hz : ((x:ℂ)+Complex.I*(y:ℂ)) ∈ {z : ℂ | z.im ≠ 0} := by
    change ((x:ℂ)+Complex.I*(y:ℂ)).im ≠ 0
    simpa using hy
  exact horizontal_re_hasDerivAt x y
    (digamma_analytic_offreal _ hz).differentiableAt.hasDerivAt

theorem realDigammaLine_second (y x : ℝ) (hy : y ≠ 0) :
    HasDerivAt (deriv (realDigammaLine y))
      (deriv (deriv Complex.digamma) ((x:ℂ)+Complex.I*(y:ℂ))).re x := by
  have he : deriv (realDigammaLine y) =
      fun t : ℝ => (deriv Complex.digamma ((t:ℂ)+Complex.I*(y:ℂ))).re := by
    funext t
    exact (realDigammaLine_first y t hy).deriv
  rw [he]
  have hz : ((x:ℂ)+Complex.I*(y:ℂ)) ∈ {z : ℂ | z.im ≠ 0} := by
    change ((x:ℂ)+Complex.I*(y:ℂ)).im ≠ 0
    simpa using hy
  exact horizontal_re_hasDerivAt x y
    (digamma_analytic_offreal.deriv _ hz).differentiableAt.hasDerivAt

theorem symmetricDigamma_first (y x : ℝ) (hy : y ≠ 0) :
    HasDerivAt (symmetricDigamma y)
      (deriv (realDigammaLine y) x - deriv (realDigammaLine y) (1/2-x)) x := by
  have h1 := (realDigammaLine_first y x hy)
  have h2 := (realDigammaLine_first y (1/2-x) hy)
  have ht : HasDerivAt (fun t : ℝ => 1/2-t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1/2:ℝ)
  have h1' := h1.congr_deriv h1.deriv.symm
  have h2' := h2.congr_deriv h2.deriv.symm
  have h := h1'.fun_add (h2'.comp x ht)
  change HasDerivAt (fun t : ℝ => realDigammaLine y t+realDigammaLine y (1/2-t))
    (deriv (realDigammaLine y) x-deriv (realDigammaLine y) (1/2-x)) x
  simpa only [Function.comp_def,mul_neg_one,sub_eq_add_neg] using h

theorem symmetricDigamma_second (y x : ℝ) (hy : y ≠ 0) :
    HasDerivAt (deriv (symmetricDigamma y))
      ((deriv (deriv Complex.digamma) ((x:ℂ)+Complex.I*(y:ℂ))).re +
       (deriv (deriv Complex.digamma) (((1/2-x:ℝ):ℂ)+Complex.I*(y:ℂ))).re) x := by
  have he : deriv (symmetricDigamma y) =
      fun t : ℝ => deriv (realDigammaLine y) t - deriv (realDigammaLine y) (1/2-t) := by
    funext t
    exact (symmetricDigamma_first y t hy).deriv
  rw [he]
  have ht : HasDerivAt (fun t : ℝ => 1/2-t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1/2:ℝ)
  have h := (realDigammaLine_second y x hy).fun_sub
    ((realDigammaLine_second y (1/2-x) hy).comp x ht)
  simpa only [Function.comp_def,mul_neg_one,sub_neg_eq_add] using h

theorem symmetricDigamma_curvature_eq (y x : ℝ) (hy : y ≠ 0)
    (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    deriv (deriv (symmetricDigamma y)) x =
      curvatureSum x (y^2)+curvatureSum (1/2-x) (y^2) := by
  rw [(symmetricDigamma_second y x hy).deriv,
    curvatureSum_eq_digamma x y hx hy,
    curvatureSum_eq_digamma (1/2-x) y (by linarith) hy]

/-! Reflection from Euler's actual Gamma product, differentiated twice
on the open off-real domain. No assumed reflection premise. -/

theorem offreal_open : IsOpen {z : ℂ | z.im ≠ 0} := by
  change IsOpen (Complex.im ⁻¹' {r : ℝ | r ≠ 0})
  exact isOpen_ne.preimage Complex.continuous_im

theorem offreal_not_neg_nat (z : ℂ) (hz : z.im ≠ 0) :
    ∀ n : ℕ, z ≠ -(n:ℂ) := by
  intro n he
  have h := congrArg Complex.im he
  simp at h
  exact hz h

theorem reflected_offreal (z : ℂ) (hz : z.im ≠ 0) :
    (1-z).im ≠ 0 := by simp [Complex.sub_im,hz]

theorem sin_pi_ne_zero_offreal (z : ℂ) (hz : z.im ≠ 0) :
    Complex.sin ((Real.pi:ℂ)*z) ≠ 0 := by
  intro he
  have h := Complex.Gamma_mul_Gamma_one_sub z
  rw [he,div_zero] at h
  exact mul_ne_zero (Complex.Gamma_ne_zero (offreal_not_neg_nat z hz))
    (Complex.Gamma_ne_zero (offreal_not_neg_nat (1-z) (reflected_offreal z hz))) h

theorem sin_pi_hasDerivAt (z : ℂ) :
    HasDerivAt (fun w : ℂ => Complex.sin ((Real.pi:ℂ)*w))
      (Complex.cos ((Real.pi:ℂ)*z)*(Real.pi:ℂ)) z := by
  have h : HasDerivAt (fun w : ℂ => (Real.pi:ℂ)*w) (Real.pi:ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (Real.pi:ℂ)
  simpa only [Function.comp_def] using
    (Complex.hasDerivAt_sin ((Real.pi:ℂ)*z)).comp z h

theorem cos_pi_hasDerivAt (z : ℂ) :
    HasDerivAt (fun w : ℂ => Complex.cos ((Real.pi:ℂ)*w))
      (-Complex.sin ((Real.pi:ℂ)*z)*(Real.pi:ℂ)) z := by
  have h : HasDerivAt (fun w : ℂ => (Real.pi:ℂ)*w) (Real.pi:ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (Real.pi:ℂ)
  simpa only [Function.comp_def] using
    (Complex.hasDerivAt_cos ((Real.pi:ℂ)*z)).comp z h

def reflectionCot (z : ℂ) : ℂ :=
  (Real.pi:ℂ)*Complex.cos ((Real.pi:ℂ)*z)/Complex.sin ((Real.pi:ℂ)*z)

def reflectionCotD (z : ℂ) : ℂ :=
  -(Real.pi:ℂ)^2/(Complex.sin ((Real.pi:ℂ)*z))^2

theorem reflectionCot_hasDerivAt (z : ℂ) (hz : z.im ≠ 0) :
    HasDerivAt reflectionCot (reflectionCotD z) z := by
  have hs := sin_pi_ne_zero_offreal z hz
  have h := ((cos_pi_hasDerivAt z).const_mul (Real.pi:ℂ)).fun_div
    (sin_pi_hasDerivAt z) hs
  unfold reflectionCot reflectionCotD
  refine h.congr_deriv ?_
  calc
    _ = -(Real.pi:ℂ)^2 *
      ((Complex.sin ((Real.pi:ℂ)*z))^2+(Complex.cos ((Real.pi:ℂ)*z))^2) /
      (Complex.sin ((Real.pi:ℂ)*z))^2 := by ring
    _ = _ := by rw [Complex.sin_sq_add_cos_sq]; ring

theorem reflectionCotD_hasDerivAt (z : ℂ) (hz : z.im ≠ 0) :
    HasDerivAt reflectionCotD
      (2*(Real.pi:ℂ)^3*Complex.cos ((Real.pi:ℂ)*z)/
        (Complex.sin ((Real.pi:ℂ)*z))^3) z := by
  have hs := sin_pi_ne_zero_offreal z hz
  have h := (hasDerivAt_const z (-(Real.pi:ℂ)^2)).fun_div
    ((sin_pi_hasDerivAt z).pow 2) (pow_ne_zero 2 hs)
  unfold reflectionCotD
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp [hs] <;> ring

theorem one_sub_complex_hasDerivAt (z : ℂ) :
    HasDerivAt (fun w : ℂ => 1-w) (-1) z := by
  simpa using (hasDerivAt_id z).const_sub (1:ℂ)

theorem digamma_reflection_offreal (z : ℂ) (hz : z.im ≠ 0) :
    Complex.digamma (1-z)-Complex.digamma z = reflectionCot z := by
  have hz1 := reflected_offreal z hz
  have hn := offreal_not_neg_nat z hz
  have hn1 := offreal_not_neg_nat (1-z) hz1
  have hG := Complex.differentiableAt_Gamma z hn
  have hG1 := Complex.differentiableAt_Gamma (1-z) hn1
  have ht := one_sub_complex_hasDerivAt z
  have hs := sin_pi_ne_zero_offreal z hz
  have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcomp : logDeriv (fun w : ℂ => Complex.Gamma (1-w)) z =
      -Complex.digamma (1-z) := by
    have h := logDeriv_comp (f := Complex.Gamma) (g := fun w : ℂ => 1-w)
      hG1 ht.differentiableAt
    simpa only [Function.comp_def,← Complex.digamma_def,ht.deriv,mul_neg_one] using h
  have hmul : logDeriv (fun w : ℂ => Complex.Gamma w*Complex.Gamma (1-w)) z =
      Complex.digamma z-Complex.digamma (1-z) := by
    rw [logDeriv_mul (f := Complex.Gamma) (g := fun w : ℂ => Complex.Gamma (1-w))
      z (Complex.Gamma_ne_zero hn) (Complex.Gamma_ne_zero hn1)
      hG (hG1.comp z ht.differentiableAt), ← Complex.digamma_def, hcomp]
    ring
  have he : (fun w : ℂ => Complex.Gamma w*Complex.Gamma (1-w)) =
      fun w => (Real.pi:ℂ)/Complex.sin ((Real.pi:ℂ)*w) := by
    funext w
    exact Complex.Gamma_mul_Gamma_one_sub w
  have hR : logDeriv (fun w : ℂ => (Real.pi:ℂ)/Complex.sin ((Real.pi:ℂ)*w)) z =
      -reflectionCot z := by
    rw [logDeriv_div z hp hs (hasDerivAt_const z (Real.pi:ℂ)).differentiableAt
      (sin_pi_hasDerivAt z).differentiableAt, logDeriv_const]
    simp only [Pi.zero_apply,zero_sub,logDeriv_apply,(sin_pi_hasDerivAt z).deriv]
    unfold reflectionCot
    ring
  rw [he,hR] at hmul
  linear_combination hmul

theorem digamma_reflection_first (z : ℂ) (hz : z.im ≠ 0) :
    deriv Complex.digamma (1-z)+deriv Complex.digamma z = -reflectionCotD z := by
  have h1 := (digamma_analytic_offreal (1-z) (reflected_offreal z hz)).differentiableAt.hasDerivAt
  have h2 := (digamma_analytic_offreal z hz).differentiableAt.hasDerivAt
  have hleft : HasDerivAt (fun w : ℂ => Complex.digamma (1-w)-Complex.digamma w)
      (deriv Complex.digamma (1-z)*(-1)-deriv Complex.digamma z) z := by
    simpa only [Function.comp_def] using
      (h1.comp z (one_sub_complex_hasDerivAt z)).fun_sub h2
  have he : (fun w : ℂ => Complex.digamma (1-w)-Complex.digamma w)
      =ᶠ[nhds z] reflectionCot := by
    filter_upwards [offreal_open.mem_nhds hz] with w hw
    exact digamma_reflection_offreal w hw
  have hd := he.deriv_eq
  rw [hleft.deriv,(reflectionCot_hasDerivAt z hz).deriv] at hd
  linear_combination -hd

theorem digamma_reflection_second (z : ℂ) (hz : z.im ≠ 0) :
    deriv (deriv Complex.digamma) (1-z)-deriv (deriv Complex.digamma) z =
      2*(Real.pi:ℂ)^3*Complex.cos ((Real.pi:ℂ)*z)/
        (Complex.sin ((Real.pi:ℂ)*z))^3 := by
  have h1 := (digamma_analytic_offreal.deriv (1-z)
    (reflected_offreal z hz)).differentiableAt.hasDerivAt
  have h2 := (digamma_analytic_offreal.deriv z hz).differentiableAt.hasDerivAt
  have hleft : HasDerivAt
      (fun w : ℂ => deriv Complex.digamma (1-w)+deriv Complex.digamma w)
      (deriv (deriv Complex.digamma) (1-z)*(-1)+deriv (deriv Complex.digamma) z) z := by
    simpa only [Function.comp_def] using
      (h1.comp z (one_sub_complex_hasDerivAt z)).fun_add h2
  have he : (fun w : ℂ => deriv Complex.digamma (1-w)+deriv Complex.digamma w)
      =ᶠ[nhds z] (fun w => -reflectionCotD w) := by
    filter_upwards [offreal_open.mem_nhds hz] with w hw
    exact digamma_reflection_first w hw
  have hd := he.deriv_eq
  have hright : HasDerivAt (fun w : ℂ => -reflectionCotD w)
      (-(2*(Real.pi:ℂ)^3*Complex.cos ((Real.pi:ℂ)*z)/
        (Complex.sin ((Real.pi:ℂ)*z))^3)) z :=
    (reflectionCotD_hasDerivAt z hz).neg
  rw [hleft.deriv,hright.deriv] at hd
  linear_combination -hd

/-- Exact reduction of the symmetric curvature to doubled squared height. -/
theorem symmetricDigamma_curvature_reduction (y x : ℝ) (hy : y ≠ 0)
    (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    deriv (deriv (symmetricDigamma y)) x =
      8*curvatureSum (2*x) (4*y^2) -
      2*Real.pi^3*(Complex.cos ((Real.pi:ℂ)*(((1/2-x:ℝ):ℂ)+Complex.I*(y:ℂ)))/
        (Complex.sin ((Real.pi:ℂ)*(((1/2-x:ℝ):ℂ)+Complex.I*(y:ℂ))))^3).re := by
  let z : ℂ := ((1/2-x:ℝ):ℂ)+Complex.I*(y:ℂ)
  have hz : z.im ≠ 0 := by simpa [z] using hy
  have hr := congrArg Complex.re (digamma_reflection_second z hz)
  rw [Complex.sub_re] at hr
  have h1 : 1-z = ((x+1/2:ℝ):ℂ)+Complex.I*((-y:ℝ):ℂ) := by
    dsimp [z]
    push_cast
    ring
  rw [h1] at hr
  have hR : (2*(Real.pi:ℂ)^3*Complex.cos ((Real.pi:ℂ)*z)/
      (Complex.sin ((Real.pi:ℂ)*z))^3).re =
      2*Real.pi^3*(Complex.cos ((Real.pi:ℂ)*z)/
        (Complex.sin ((Real.pi:ℂ)*z))^3).re := by
    rw [show (2*(Real.pi:ℂ)^3*Complex.cos ((Real.pi:ℂ)*z)/
      (Complex.sin ((Real.pi:ℂ)*z))^3) =
      ((2*Real.pi^3:ℝ):ℂ)*(Complex.cos ((Real.pi:ℂ)*z)/
        (Complex.sin ((Real.pi:ℂ)*z))^3) by push_cast; ring]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [hR] at hr
  have hneg := curvatureSum_eq_digamma (x+1/2) (-y) (by linarith)
    (neg_ne_zero.mpr hy)
  have hpos := curvatureSum_eq_digamma (1/2-x) y (by linarith) hy
  change (deriv (deriv Complex.digamma) (((x+1/2:ℝ):ℂ)+Complex.I*((-y:ℝ):ℂ))).re -
      (deriv (deriv Complex.digamma) (((1/2-x:ℝ):ℂ)+Complex.I*(y:ℂ))).re = _ at hr
  rw [← hneg,← hpos,neg_sq] at hr
  rw [symmetricDigamma_curvature_eq y x hy hx hx']
  change curvatureSum x (y^2)+curvatureSum (1/2-x) (y^2) =
    8*curvatureSum (2*x) (4*y^2)-2*Real.pi^3*
      (Complex.cos ((Real.pi:ℂ)*z)/(Complex.sin ((Real.pi:ℂ)*z))^3).re
  have hd := curvatureSum_duplication x (y^2) hx (sq_pos_of_ne_zero hy)
  linarith only [hr,hd]

/-! Final sharp convexity threshold, including the equality case. -/

theorem reflection_trig_numerator (s c A B : ℝ) (hA : A^2 = B^2+1) :
    let w : ℂ := ⟨s*A,c*B⟩
    let r : ℂ := ⟨c*A,-s*B⟩
    r.re*(w^3).re+r.im*(w^3).im =
      s*c*(s^2*(1+B^2)*(1-2*B^2)-c^2*B^2*(3+2*B^2)) := by
  dsimp
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]
  have h : A^2*A^2 = (B^2+1)^2 := by rw [hA]; ring
  calc
    _ = s*c*(s^2*A^2*(A^2-3*B^2)-c^2*B^2*(3*A^2-B^2)) := by ring
    _ = _ := by rw [hA]; ring

theorem reflection_trig_nonpos (z : ℂ)
    (hs : 0 ≤ Real.sin z.re) (hc : 0 ≤ Real.cos z.re)
    (hB : 1/2 ≤ Real.sinh z.im ^ 2) :
    (Complex.cos z / Complex.sin z ^ 3).re ≤ 0 := by
  let s := Real.sin z.re
  let c := Real.cos z.re
  let A := Real.cosh z.im
  let B := Real.sinh z.im
  have hsin : Complex.sin z = (⟨s*A,c*B⟩ : ℂ) := by
    rw [Complex.sin_eq]
    apply Complex.ext <;> simp [s,c,A,B,← Complex.ofReal_sin,← Complex.ofReal_cos,
      ← Complex.ofReal_cosh,← Complex.ofReal_sinh,Complex.mul_re,Complex.mul_im]
  have hcos : Complex.cos z = (⟨c*A,-s*B⟩ : ℂ) := by
    rw [Complex.cos_eq]
    apply Complex.ext <;> simp [s,c,A,B,← Complex.ofReal_sin,← Complex.ofReal_cos,
      ← Complex.ofReal_cosh,← Complex.ofReal_sinh,Complex.mul_re,Complex.mul_im]
  have hA : A^2=B^2+1 := Real.cosh_sq _
  have hn := reflection_trig_numerator s c A B hA
  dsimp only at hn
  rw [Complex.div_re,← add_div,hsin,hcos,hn]
  apply div_nonpos_of_nonpos_of_nonneg _ (Complex.normSq_nonneg _)
  have h1 : 0 ≤ s*c := mul_nonneg hs hc
  have h2 : s^2*(1+B^2)*(1-2*B^2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hB])
  have h3 : 0 ≤ c^2*B^2*(3+2*B^2) := by positivity
  exact mul_nonpos_of_nonneg_of_nonpos h1 (sub_nonpos.mpr (h2.trans h3))

theorem reflection_trig_zero (z : ℂ) (hz : z.re = Real.pi/2) :
    (Complex.cos z / Complex.sin z ^ 3).re = 0 := by
  have hsin : Complex.sin z = ((Real.cosh z.im:ℝ):ℂ) := by
    rw [Complex.sin_eq,hz,← Complex.ofReal_sin,← Complex.ofReal_cos,
      Real.sin_pi_div_two,Real.cos_pi_div_two,← Complex.ofReal_cosh]
    simp
  have hcos : Complex.cos z = -((Real.sinh z.im:ℝ):ℂ)*Complex.I := by
    rw [Complex.cos_eq,hz,← Complex.ofReal_sin,← Complex.ofReal_cos,
      Real.sin_pi_div_two,Real.cos_pi_div_two,← Complex.ofReal_sinh]
    simp
  rw [hsin,hcos,← Complex.ofReal_pow,Complex.div_re]
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
    sub_self, zero_sub, zero_div, add_zero, neg_zero, mul_one, one_mul]

theorem sinh_sq_ge_sq (t : ℝ) : t^2 ≤ Real.sinh t ^ 2 := by
  rcases le_total 0 t with ht | ht
  · have h := (Real.self_le_sinh_iff).mpr ht
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ Real.sinh t+t by linarith)]
  · have h := (Real.sinh_le_self_iff).mpr ht
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ -(Real.sinh t+t) by linarith)]

theorem symmetric_reflection_nonpos (u y x : ℝ) (hu : 1/4 < u)
    (hy : u ≤ 4*y^2) (hx : 0 ≤ x) (hx' : x ≤ 1/4) :
    (Complex.cos ((Real.pi:ℂ)*(((1/2-x:ℝ):ℂ)+Complex.I*(y:ℂ)))/
      (Complex.sin ((Real.pi:ℂ)*(((1/2-x:ℝ):ℂ)+Complex.I*(y:ℂ))))^3).re ≤ 0 := by
  let z : ℂ := (Real.pi:ℂ)*(((1/2-x:ℝ):ℂ)+Complex.I*(y:ℂ))
  have hre : z.re = Real.pi*(1/2-x) := by simp [z,Complex.mul_re,Complex.mul_im]
  have him : z.im = Real.pi*y := by simp [z,Complex.mul_re,Complex.mul_im]
  have hp := Real.pi_pos
  have h1 : 0 < z.re := by rw [hre]; exact mul_pos hp (by linarith)
  have h2 : z.re ≤ Real.pi/2 := by
    rw [hre]
    nlinarith [mul_nonneg hp.le hx]
  have h3 : z.re < Real.pi := by linarith
  have h4 : -(Real.pi/2) ≤ z.re := by linarith
  have hy2 : 1/16 < y^2 := by linarith
  have hpi : 9 ≤ Real.pi^2 := by
    nlinarith [mul_nonneg (show 0 ≤ Real.pi-3 by linarith [Real.pi_gt_three]) (show 0 ≤ Real.pi+3 by positivity)]
  have hmul := mul_le_mul_of_nonneg_right hpi (sq_nonneg y)
  have hB := sinh_sq_ge_sq (Real.pi*y)
  change (Complex.cos z / Complex.sin z^3).re ≤ 0
  apply reflection_trig_nonpos z (Real.sin_pos_of_pos_of_lt_pi h1 h3).le
    (Real.cos_nonneg_of_mem_Icc ⟨h4,h2⟩)
  rw [him]
  nlinarith only [hB,hmul,hy2]

theorem symmetric_curvature_zero_endpoint (y : ℝ) (hy : y ≠ 0) :
    deriv (deriv (symmetricDigamma y)) 0 = 8*curvatureSum 0 (4*y^2) := by
  rw [symmetricDigamma_curvature_reduction y 0 hy le_rfl (by norm_num)]
  have he : ((Real.pi:ℂ)*(((1/2-0:ℝ):ℂ)+Complex.I*(y:ℂ))).re = Real.pi/2 := by
    simp [Complex.mul_re,Complex.mul_im]; ring
  rw [reflection_trig_zero _ he]
  ring

theorem symmetric_curvature_symmetry (y x : ℝ) (hy : y ≠ 0)
    (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    deriv (deriv (symmetricDigamma y)) (1/2-x) =
      deriv (deriv (symmetricDigamma y)) x := by
  rw [symmetricDigamma_curvature_eq y _ hy (by linarith) (by linarith),
    symmetricDigamma_curvature_eq y x hy hx hx']
  rw [show (1/2:ℝ)-(1/2-x)=x by ring]
  ring

theorem symmetric_strictConvex_iff :
    ∃ u : ℝ, 1/4 < u ∧ u < 1/2 ∧ curvatureSum 0 u = 0 ∧
      (∀ v : ℝ, 0 < v → (curvatureSum 0 v = 0 ↔ v = u)) ∧
      ∀ y : ℝ, y ≠ 0 →
        (StrictConvexOn ℝ (Set.Icc 0 (1/2)) (symmetricDigamma y) ↔ u ≤ 4*y^2) := by
  obtain ⟨u,hl,hr,hzero,hpos⟩ := sharp_threshold_exists
  have hu : curvatureSum 0 u=0 := (hzero u (by linarith)).2 rfl
  refine ⟨u,hl,hr,hu,hzero,?_⟩
  intro y hy
  have hdiff : ∀ x : ℝ, DifferentiableAt ℝ (symmetricDigamma y) x :=
    fun x => (symmetricDigamma_first y x hy).differentiableAt
  have hcont : Continuous (symmetricDigamma y) := continuous_iff_continuousAt.mpr
    (fun x => (hdiff x).continuousAt)
  constructor
  · intro h
    by_contra! hlt
    have hneg := curvatureSum_axis_neg_below_root u (4*y^2) hl hr hu
      (by positivity) hlt
    have hm := h.convexOn.monotoneOn_deriv (fun x _ => hdiff x)
    have hnon := hm.derivWithin_nonneg (x := (0:ℝ))
    have huniq : UniqueDiffWithinAt ℝ (Set.Icc (0:ℝ) (1/2)) 0 :=
      uniqueDiffOn_Icc (by norm_num : (0:ℝ)<1/2) 0 ⟨le_rfl,by norm_num⟩
    rw [(symmetricDigamma_second y 0 hy).hasDerivWithinAt.derivWithin huniq] at hnon
    have he := (symmetricDigamma_second y 0 hy).deriv
    rw [symmetric_curvature_zero_endpoint y hy] at he
    linarith only [hnon,he,hneg]
  · intro hheight
    have hleft (x : ℝ) (hx : 0 < x) (hx' : x ≤ 1/4) :
        0 < deriv (deriv (symmetricDigamma y)) x := by
      have hq : 0 < curvatureSum (2*x) (4*y^2) := by
        rcases lt_or_eq_of_le hheight with hlt | he
        · exact ((hpos (4*y^2) (by positivity)).2 hlt) (2*x) (by linarith) (by linarith)
        · rw [← he]
          exact curvatureSum_at_root_pos u (2*x) hl hr hu (by linarith) (by linarith)
      have ht := symmetric_reflection_nonpos u y x hl hheight hx.le hx'
      rw [symmetricDigamma_curvature_reduction y x hy hx.le (by linarith)]
      have hm := mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ 2*Real.pi^3 by positivity) ht
      linarith only [hq,hm]
    apply strictConvexOn_of_deriv2_pos (convex_Icc 0 (1/2)) hcont.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    change 0 < deriv (deriv (symmetricDigamma y)) x
    by_cases h : x ≤ 1/4
    · exact hleft x hx.1 h
    · have hp := hleft (1/2-x) (by linarith [hx.2]) (by linarith)
      rwa [symmetric_curvature_symmetry y x hy hx.1.le hx.2.le] at hp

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

#print axioms H50Remainder.centered_cell_error_le
#print axioms H50Remainder.finite_error_telescope

#print axioms H50Remainder.unitRatio_hasDerivAt
#print axioms H50Remainder.majorantPrimitive_hasDerivAt
#print axioms H50Remainder.majorantPrimitive_bound
#print axioms H50Remainder.majorantPrimitive_zero

#print axioms H50Remainder.curvaturePrimitive_hasDerivAt
#print axioms H50Remainder.curvatureD_abs_le
#print axioms H50Remainder.curvatureDD_abs_le
#print axioms H50Remainder.shifted_curvatureDD_abs_le
#print axioms H50Remainder.curvature_finite_remainder

#print axioms H50Remainder.curvaturePrimitive_tendsto_zero
#print axioms H50Remainder.curvature_tendsto_zero
#print axioms H50Remainder.curvatureD_tendsto_zero
#print axioms H50Remainder.curvature_tsum_remainder
#print axioms H50Remainder.curvature_leading_lower
#print axioms H50Remainder.curvature_tsum_positive

#print axioms H50Remainder.inv_square_summable
#print axioms H50Remainder.integerComplement_of_offreal
#print axioms H50Remainder.trigamma_term_hasDerivAt
#print axioms H50Remainder.hasSum_digamma_second
#print axioms H50Remainder.re_second_term
#print axioms H50Remainder.digamma_second_re_pos

#print axioms H50Remainder.sharpPoly_certificate
#print axioms H50Remainder.sharpPoly_pos
#print axioms H50Remainder.sharpMargin_pos
#print axioms H50Remainder.curvature_head_lower
#print axioms H50Remainder.curvature_shift_lower
#print axioms H50Remainder.recip_four_le_telescoping
#print axioms H50Remainder.fourth_tail_partial
#print axioms H50Remainder.curvature_v_hasDerivAt
#print axioms H50Remainder.axial_term_strictMono

#print axioms H50Remainder.curvature_hasSum_real
#print axioms H50Remainder.curvatureSum_eq_digamma
#print axioms H50Remainder.curvature_summable
#print axioms H50Remainder.curvature_shift_coarse
#print axioms H50Remainder.curvature_tail_diff_partial
#print axioms H50Remainder.curvature_tail_diff_lower
#print axioms H50Remainder.curvatureSum_split3
#print axioms H50Remainder.curvatureSum_axis_lower
#print axioms H50Remainder.curvatureSum_axis_strict
#print axioms H50Remainder.axialSum_strictMono

#print axioms H50Remainder.curvature_ge_neg_cube
#print axioms H50Remainder.cube_tail4_partial
#print axioms H50Remainder.axial_tail4_lower
#print axioms H50Remainder.axial_head4_lower
#print axioms H50Remainder.axial_quarter_neg
#print axioms H50Remainder.axial_half_pos
#print axioms H50Remainder.axial_large_pos
#print axioms H50Remainder.axialSum_continuousOn
#print axioms H50Remainder.axial_root_exists
#print axioms H50Remainder.sharp_threshold_exists
#print axioms H50Remainder.digamma_sharp_threshold

#print axioms H50Remainder.curvature_double
#print axioms H50Remainder.curvatureSum_duplication
#print axioms H50Remainder.curvatureSum_at_root_pos
#print axioms H50Remainder.curvatureSum_axis_neg_below_root
#print axioms H50Remainder.digamma_analytic_offreal
#print axioms H50Remainder.horizontal_re_hasDerivAt
#print axioms H50Remainder.realDigammaLine_first
#print axioms H50Remainder.realDigammaLine_second
#print axioms H50Remainder.symmetricDigamma_first
#print axioms H50Remainder.symmetricDigamma_second
#print axioms H50Remainder.symmetricDigamma_curvature_eq

#print axioms H50Remainder.offreal_open
#print axioms H50Remainder.offreal_not_neg_nat
#print axioms H50Remainder.reflected_offreal
#print axioms H50Remainder.sin_pi_ne_zero_offreal
#print axioms H50Remainder.sin_pi_hasDerivAt
#print axioms H50Remainder.cos_pi_hasDerivAt
#print axioms H50Remainder.reflectionCot_hasDerivAt
#print axioms H50Remainder.reflectionCotD_hasDerivAt
#print axioms H50Remainder.one_sub_complex_hasDerivAt
#print axioms H50Remainder.digamma_reflection_offreal
#print axioms H50Remainder.digamma_reflection_first
#print axioms H50Remainder.digamma_reflection_second
#print axioms H50Remainder.symmetricDigamma_curvature_reduction

#print axioms H50Remainder.reflection_trig_numerator
#print axioms H50Remainder.reflection_trig_nonpos
#print axioms H50Remainder.reflection_trig_zero
#print axioms H50Remainder.sinh_sq_ge_sq
#print axioms H50Remainder.symmetric_reflection_nonpos
#print axioms H50Remainder.symmetric_curvature_zero_endpoint
#print axioms H50Remainder.symmetric_curvature_symmetry
#print axioms H50Remainder.symmetric_strictConvex_iff

end H50Remainder
