import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Spectral loss and its discounted propagation for complex Gram matrices.
The supplied unitary diagonal representation is explicit; this does not
verify an implementation of SVD or floating-point arithmetic. -/
open Matrix
open scoped ComplexOrder

namespace CausalSketchSpectral
set_option warningAsError true

variable {n : Type*} [Fintype n] [DecidableEq n]

def bounded (E : Matrix n n ℂ) (rho : ℝ) : Prop :=
  E.PosSemidef ∧ ((rho • (1 : Matrix n n ℂ)) - E).PosSemidef

omit [Fintype n] [DecidableEq n] in
theorem gram_psd {m : Type*} [Fintype m] (F : Matrix m n ℂ) :
    (Fᴴ * F).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self F

def realDiagonal (d : n → ℝ) : Matrix n n ℂ :=
  Matrix.diagonal (fun i => (d i : ℂ))

omit [Fintype n] in
theorem diagonal_bounded (d : n → ℝ) (rho : ℝ)
    (h : ∀ i, 0 ≤ d i ∧ d i ≤ rho) : bounded (realDiagonal d) rho := by
  constructor
  · apply Matrix.PosSemidef.diagonal
    intro i
    exact RCLike.ofReal_nonneg.mpr (h i).1
  · have he : rho • (1 : Matrix n n ℂ) - realDiagonal d =
        realDiagonal (fun i => rho - d i) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [realDiagonal, RCLike.real_smul_eq_coe_mul, Complex.ofReal_sub]
      · simp [realDiagonal, hij]
    rw [he]
    apply Matrix.PosSemidef.diagonal
    intro i
    exact RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (h i).2)

theorem unitary_bounded (E U : Matrix n n ℂ) (rho : ℝ)
    (h : bounded E rho) (hu : Uᴴ * U = 1) :
    bounded (Uᴴ * E * U) rho := by
  constructor
  · exact h.1.conjTranspose_mul_mul_same U
  · have hh := h.2.conjTranspose_mul_mul_same U
    simpa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hu] using hh

theorem spectral_local_loss (U : Matrix n n ℂ) (d : n → ℝ) (delta : ℝ)
    (hu : Uᴴ * U = 1) (h : ∀ i, 0 ≤ d i ∧ d i ≤ delta) :
    bounded (Uᴴ * realDiagonal d * U) delta :=
  unitary_bounded _ U delta (diagonal_bounded d delta h) hu

theorem shrink_loss (s delta : ℝ) (hs : 0 ≤ s) (hd : 0 ≤ delta) :
    0 ≤ s - max (s-delta) 0 ∧ s - max (s-delta) 0 ≤ delta := by
  constructor
  · exact sub_nonneg.mpr (max_le (by linarith) hs)
  · have h := le_max_left (s-delta) 0
    linarith

theorem spectral_shrink_bounded (U : Matrix n n ℂ) (s : n → ℝ) (delta : ℝ)
    (hu : Uᴴ * U = 1) (hs : ∀ i, 0 ≤ s i) (hd : 0 ≤ delta) :
    bounded (Uᴴ * realDiagonal (fun i => s i - max (s i-delta) 0) * U) delta :=
  spectral_local_loss U _ delta hu (fun i => shrink_loss (s i) delta (hs i) hd)

omit [Fintype n] in
theorem bound_step (E L : Matrix n n ℂ) (a rho delta : ℝ)
    (ha : 0 ≤ a) (hE : bounded E rho) (hL : bounded L delta) :
    bounded (a • E + L) (a*rho+delta) := by
  constructor
  · exact (hE.1.smul ha).add hL.1
  · have hh := (hE.2.smul ha).add hL.2
    convert hh using 1
    module

noncomputable def matrixHistory (a : ℝ) (L : Nat → Matrix n n ℂ) : Nat → Matrix n n ℂ
  | 0 => 0
  | t+1 => a • matrixHistory a L t + L t

def budget (a : ℝ) (delta : Nat → ℝ) : Nat → ℝ
  | 0 => 0
  | t+1 => a * budget a delta t + delta t

omit [Fintype n] in
theorem matrix_history_bound (a : ℝ) (L : Nat → Matrix n n ℂ) (delta : Nat → ℝ)
    (ha : 0 ≤ a) (h : ∀ t, bounded (L t) (delta t)) :
    ∀ t, bounded (matrixHistory a L t) (budget a delta t) := by
  intro t
  induction t with
  | zero => simp [matrixHistory, budget, bounded, Matrix.PosSemidef.zero]
  | succ t ih => exact bound_step _ _ a _ _ ha ih (h t)

noncomputable def qform (A : Matrix n n ℂ) (q : n → ℂ) : ℝ :=
  RCLike.re (star q ⬝ᵥ (A *ᵥ q))

theorem qform_bound (E : Matrix n n ℂ) (rho : ℝ) (h : bounded E rho) (q : n → ℂ) :
    0 ≤ qform E q ∧ qform E q ≤ rho * RCLike.re (star q ⬝ᵥ q) := by
  constructor
  · exact h.1.re_dotProduct_nonneg q
  · have hh := h.2.re_dotProduct_nonneg q
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, map_sub, RCLike.smul_re] at hh
    exact sub_nonneg.mp hh

#print axioms gram_psd
#print axioms diagonal_bounded
#print axioms unitary_bounded
#print axioms spectral_local_loss
#print axioms shrink_loss
#print axioms spectral_shrink_bounded
#print axioms bound_step
#print axioms matrix_history_bound
#print axioms qform_bound
end CausalSketchSpectral

/-! #270: OptiLean-inspired assume/guarantee contract for a scalar spectral bin.
All physical and implementation error envelopes are assumptions, not measured facts.
The previous spectral declarations above remain unchanged. -/
namespace MeasurementContract
set_option warningAsError true

def affine (y p m a : ℝ) : ℝ := y + a * (p - m)

theorem affine_delta (y Y p P m M a A : ℝ) :
    affine Y P M A - affine y p m a =
      (Y-y) + a*((P-p)-(M-m)) + (A-a)*(P-M) := by
  unfold affine
  ring

set_option maxHeartbeats 2000000 in
theorem affine_bound (y Y p P m M a A bybar bq ba gain slope span : ℝ)
    (hy : |Y-y| ≤ bybar) (hq : |P-p| ≤ bq) (hm : |M-m| ≤ ba)
    (hg : |a| ≤ gain) (hs : |A-a| ≤ slope) (ht : |P-M| ≤ span) :
    |affine Y P M A - affine y p m a| ≤
      bybar + gain*(bq+ba) + slope*span := by
  have hdiff : |(P-p)-(M-m)| ≤ bq+ba := by
    have h := abs_add_le (P-p) (-(M-m))
    rw [abs_neg, ← sub_eq_add_neg] at h
    exact h.trans (add_le_add hq hm)
  have hg0 : 0 ≤ gain := (abs_nonneg _).trans hg
  have hs0 : 0 ≤ slope := (abs_nonneg _).trans hs
  have h1 : |a*((P-p)-(M-m))| ≤ gain*(bq+ba) := by
    rw [abs_mul]
    exact mul_le_mul hg hdiff (abs_nonneg _) hg0
  have h2 : |(A-a)*(P-M)| ≤ slope*span := by
    rw [abs_mul]
    exact mul_le_mul hs ht (abs_nonneg _) hs0
  rw [affine_delta]
  calc
    |(Y-y)+a*((P-p)-(M-m))+(A-a)*(P-M)| ≤
        |(Y-y)+a*((P-p)-(M-m))|+|(A-a)*(P-M)| := abs_add_le _ _
    _ ≤ (|Y-y|+|a*((P-p)-(M-m))|)+|(A-a)*(P-M)| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ bybar+gain*(bq+ba)+slope*span := add_le_add (add_le_add hy h1) h2

def budget (b0 bybar bq ba gain slope span bfp : ℝ) : ℝ :=
  b0 + bybar + gain*(bq+ba) + slope*span + bfp

set_option maxHeartbeats 2000000 in
theorem reference_bound (R H y Y p P m M a A b0 bybar bq ba gain slope span bfp : ℝ)
    (h0 : |affine y p m a - R| ≤ b0)
    (hy : |Y-y| ≤ bybar) (hq : |P-p| ≤ bq) (hm : |M-m| ≤ ba)
    (hg : |a| ≤ gain) (hs : |A-a| ≤ slope) (ht : |P-M| ≤ span)
    (hf : |H-affine Y P M A| ≤ bfp) :
    |H-R| ≤ budget b0 bybar bq ba gain slope span bfp := by
  have hc := affine_bound y Y p P m M a A bybar bq ba gain slope span hy hq hm hg hs ht
  have htriangle : |H-R| ≤ |H-affine Y P M A| +
      |affine Y P M A-affine y p m a| + |affine y p m a-R| := by
    calc
      |H-R| = |(H-affine Y P M A)+(affine Y P M A-affine y p m a)+(affine y p m a-R)| := by
        congr 1
        ring
      _ ≤ |(H-affine Y P M A)+(affine Y P M A-affine y p m a)| +
          |affine y p m a-R| := abs_add_le _ _
      _ ≤ |H-affine Y P M A| + |affine Y P M A-affine y p m a| +
          |affine y p m a-R| := add_le_add
            (abs_add_le (H-affine Y P M A) (affine Y P M A-affine y p m a)) le_rfl
  unfold budget
  calc
    |H-R| ≤ |H-affine Y P M A| + |affine Y P M A-affine y p m a| +
        |affine y p m a-R| := htriangle
    _ ≤ bfp + (bybar + gain*(bq+ba) + slope*span) + b0 :=
      add_le_add (add_le_add hf hc) h0
    _ = b0 + bybar + gain*(bq+ba) + slope*span + bfp := by ring

theorem positive_log_bound (R H D floor : ℝ)
    (hf : 0 < floor) (hR : floor ≤ R) (hD : 0 ≤ D)
    (hd : D < floor) (herr : |H-R| ≤ D) :
    0 < H ∧ |Real.log (H/R)| ≤ -Real.log (1-D/floor) := by
  have hRp : 0 < R := hf.trans_le hR
  have hH : 0 < H := by linarith [(abs_le.mp herr).1]
  have hratio : 0 < H/R := div_pos hH hRp
  have he : 0 < 1-D/floor := by
    have := (div_lt_one hf).2 hd
    linarith
  have hrel : D/R ≤ D/floor := div_le_div_of_nonneg_left hD hf hR
  have hloR : 1-D/R ≤ H/R := by
    rw [le_div_iff₀ hRp]
    have hne : R ≠ 0 := ne_of_gt hRp
    field_simp [hne]
    nlinarith [(abs_le.mp herr).1]
  have hhiR : H/R ≤ 1+D/R := by
    rw [div_le_iff₀ hRp]
    have hne : R ≠ 0 := ne_of_gt hRp
    field_simp [hne]
    nlinarith [(abs_le.mp herr).2]
  have hlo : 1-D/floor ≤ H/R := by linarith
  have hhi : H/R ≤ 1+D/floor := by linarith
  have hu : H/R ≤ 1/(1-D/floor) := by
    apply (le_div_iff₀ he).2
    calc
      H/R*(1-D/floor) ≤ (1+D/floor)*(1-D/floor) :=
        mul_le_mul_of_nonneg_right hhi he.le
      _ ≤ 1 := by nlinarith [sq_nonneg (D/floor)]
  have llo := Real.log_le_log he hlo
  have lhi := Real.log_le_log hratio hu
  rw [Real.log_div one_ne_zero (ne_of_gt he), Real.log_one, zero_sub] at lhi
  exact ⟨hH, abs_le.mpr ⟨by linarith, lhi⟩⟩

theorem compose_log_contract
    (R H y Y p P m M a A b0 bybar bq ba gain slope span bfp floor : ℝ)
    (h0 : |affine y p m a - R| ≤ b0)
    (hy : |Y-y| ≤ bybar) (hq : |P-p| ≤ bq) (hm : |M-m| ≤ ba)
    (hg : |a| ≤ gain) (hs : |A-a| ≤ slope) (ht : |P-M| ≤ span)
    (hf : |H-affine Y P M A| ≤ bfp)
    (hfloor : 0 < floor) (hR : floor ≤ R)
    (hd : budget b0 bybar bq ba gain slope span bfp < floor) :
    0 < H ∧ |Real.log (H/R)| ≤
      -Real.log (1-budget b0 bybar bq ba gain slope span bfp/floor) := by
  have h := reference_bound R H y Y p P m M a A b0 bybar bq ba gain slope span bfp
    h0 hy hq hm hg hs ht hf
  exact positive_log_bound R H _ floor hfloor hR ((abs_nonneg _).trans h) hd h

-- A small negative control: omitting slope variation would certify zero error.
theorem slope_omission_counterexample :
    |affine 1 2 0 2 - affine 1 2 0 1| = (2 : ℝ) := by
  norm_num [affine]

#print axioms affine_delta
#print axioms affine_bound
#print axioms reference_bound
#print axioms positive_log_bound
#print axioms compose_log_contract
#print axioms slope_omission_counterexample
end MeasurementContract

/-! Calibration threshold: exact real model, not the floating-point branch. -/
namespace CalibrationSlope
set_option warningAsError true

def clip (x : ℝ) : ℝ := min 2 (max 0 x)

noncomputable def hard (c v t rho : ℝ) : ℝ :=
  if v ≤ t then 1 else clip ((c + rho*v)/((1+rho)*v))

-- Same slope above the threshold, continuous regularization below it.
noncomputable def guarded (c v t rho : ℝ) : ℝ :=
  clip (1+(c-v)/((1+rho)*max v t))

theorem hard_jump (t e : ℝ) (ht : 0 < t) (he : 0 < e) :
    |hard 0 (t+e) t 1-hard 0 t t 1| = (1/2 : ℝ) := by
  have h : ¬ t+e ≤ t := by linarith
  have hp : t+e ≠ 0 := by linarith
  unfold hard
  rw [ite_eq_right h, ite_eq_left (le_refl t)]
  have heq : ((0:ℝ)+1*(t+e))/((1+1)*(t+e)) = 1/2 := by
    field_simp [hp]
    ring
  rw [heq]
  norm_num [clip]

theorem guarded_agrees (c v t rho : ℝ) (hv : t < v) (ht : 0 < t)
    (hr : 0 ≤ rho) : guarded c v t rho = hard c v t rho := by
  have hp : 0 < v := ht.trans hv
  have hq : 0 < 1+rho := by linarith
  unfold guarded hard
  rw [ite_eq_right (not_le.mpr hv), max_eq_left hv.le]
  congr 1
  field_simp [ne_of_gt hp, ne_of_gt hq]
  ring

theorem guarded_zero (t rho : ℝ) (ht : 0 < t) :
    guarded 0 0 t rho = 1 := by
  norm_num [guarded, clip, max_eq_right ht.le]

-- Clipping is nonexpansive. Explicit case analysis avoids dependency on
-- Mathlib naming changes for min/max Lipschitz lemmas.
theorem clip_bound (x y : ℝ) : |clip x-clip y| ≤ |x-y| := by
  have h1 := le_abs_self (x-y)
  have h2 := neg_le_abs (x-y)
  have h3 := abs_nonneg (x-y)
  apply abs_le.mpr
  unfold clip
  simp only [min_def, max_def]
  constructor <;> split_ifs <;> linarith

-- Quotient stability with a positive denominator floor. Both d and D can
-- arise from different anchor windows; no independence assumption.
theorem quotient_bound (n N d D t dn dd B : ℝ)
    (ht : 0 < t) (hd : t ≤ d) (hD : t ≤ D)
    (hn : |N-n| ≤ dn) (he : |D-d| ≤ dd) (hB : |n| ≤ B) :
    |N/D-n/d| ≤ dn/t+B*dd/(t*t) := by
  have hdpos : 0 < d := ht.trans_le hd
  have hDpos : 0 < D := ht.trans_le hD
  have hB0 : 0 ≤ B := (abs_nonneg n).trans hB
  have hdn0 : 0 ≤ dn := (abs_nonneg _).trans hn
  have hdd0 : 0 ≤ dd := (abs_nonneg _).trans he
  have hid : N/D-n/d = (N-n)/D+n*(d-D)/(D*d) := by
    field_simp [ne_of_gt hdpos, ne_of_gt hDpos]
    ring
  have hprod : t*t ≤ D*d := mul_le_mul hD hd ht.le hDpos.le
  have hnum : |n*(d-D)| ≤ B*dd := by
    rw [abs_mul, abs_sub_comm d D]
    exact mul_le_mul hB he (abs_nonneg _) hB0
  have hleft : |(N-n)/D| ≤ dn/t := by
    rw [abs_div, abs_of_pos hDpos]
    exact (div_le_div_of_nonneg_right hn hDpos.le).trans
      (div_le_div_of_nonneg_left hdn0 ht hD)
  have hright : |n*(d-D)/(D*d)| ≤ B*dd/(t*t) := by
    rw [abs_div, abs_of_pos (mul_pos hDpos hdpos)]
    exact (div_le_div_of_nonneg_right hnum (mul_nonneg hDpos.le hdpos.le)).trans
      (div_le_div_of_nonneg_left (mul_nonneg hB0 hdd0) (mul_pos ht ht) hprod)
  rw [hid]
  exact (abs_add_le _ _).trans (add_le_add hleft hright)

theorem guarded_bound (c C v V t rho dc dv B : ℝ)
    (ht : 0 < t) (hr : 0 ≤ rho)
    (hc : |C-c| ≤ dc) (hv : |V-v| ≤ dv) (hb : |c-v| ≤ B) :
    |guarded C V t rho-guarded c v t rho| ≤
      (dc+dv)/((1+rho)*t) +
      B*((1+rho)*dv)/(((1+rho)*t)*((1+rho)*t)) := by
  have hq : 0 < 1+rho := by linarith
  have hn : |(C-V)-(c-v)| ≤ dc+dv := by
    have h := abs_add_le (C-c) (-(V-v))
    rw [abs_neg] at h
    have heq : (C-V)-(c-v) = (C-c)+(-(V-v)) := by ring
    rw [heq]
    exact h.trans (add_le_add hc hv)
  have hm0 : |max V t-max v t| ≤ |V-v| := by
    have h1 := le_abs_self (V-v)
    have h2 := neg_le_abs (V-v)
    have h3 := abs_nonneg (V-v)
    apply abs_le.mpr
    simp only [max_def]
    constructor <;> split_ifs <;> linarith
  have hm : |max V t-max v t| ≤ dv := hm0.trans hv
  have hden : |(1+rho)*max V t-(1+rho)*max v t| ≤ (1+rho)*dv := by
    rw [← mul_sub, abs_mul, abs_of_pos hq]
    exact mul_le_mul_of_nonneg_left hm hq.le
  have h := quotient_bound (c-v) (C-V) ((1+rho)*max v t)
    ((1+rho)*max V t) ((1+rho)*t) (dc+dv) ((1+rho)*dv) B
    (mul_pos hq ht) (mul_le_mul_of_nonneg_left (le_max_right v t) hq.le)
    (mul_le_mul_of_nonneg_left (le_max_right V t) hq.le) hn hden hb
  unfold guarded
  refine (clip_bound _ _).trans ?_
  have heq : (1+(C-V)/((1+rho)*max V t))-(1+(c-v)/((1+rho)*max v t)) =
      (C-V)/((1+rho)*max V t)-(c-v)/((1+rho)*max v t) := by ring
  rw [heq]
  exact h

#print axioms hard_jump
#print axioms guarded_agrees
#print axioms guarded_zero
#print axioms clip_bound
#print axioms quotient_bound
#print axioms guarded_bound
end CalibrationSlope

namespace MeasurementDesign
open scoped BigOperators
set_option warningAsError true

-- A shot-level certificate: d i is the sensitivity of shot i in a
-- candidate dual direction; sigma i is its positive noise SD.
-- Independence and zero-mean noise justify the variance expression
-- outside this exact-real inequality. No assumption of equal weights.
theorem design_dual_bound {ι : Type*} (s : Finset ι)
    (w sigma d cost : ι → ℝ) (target C : ℝ)
    (hs : ∀ i ∈ s, 0 < sigma i)
    (hd : ∀ i ∈ s, (d i / sigma i)^2 ≤ cost i)
    (hc : (∑ i ∈ s, cost i) ≤ C)
    (hw : (∑ i ∈ s, w i * d i) = target) :
    target^2 ≤ (∑ i ∈ s, (w i * sigma i)^2) * C := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i => w i * sigma i) (fun i => d i / sigma i)
  have he : (∑ i ∈ s, (w i * sigma i) * (d i / sigma i)) = target := by
    rw [← hw]
    apply Finset.sum_congr rfl
    intro i hi
    field_simp [ne_of_gt (hs i hi)]
  rw [he] at h
  have hcost : (∑ i ∈ s, (d i / sigma i)^2) ≤ C :=
    (Finset.sum_le_sum hd).trans hc
  exact h.trans (mul_le_mul_of_nonneg_left hcost
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

-- Independent ON/OFF means, per-shot variance 4 and 1, total count
-- at most 12. Positive real counts are a relaxation of integer counts.
theorem two_type_lower (n m : ℝ) (hn : 0 < n) (hm : 0 < m)
    (hbudget : n + m ≤ 12) : (3/4 : ℝ) ≤ 4/n + 1/m := by
  have hnm : 0 < n*m := mul_pos hn hm
  have hid : (4/n+1/m)*(n+m) = 9+(n-2*m)^2/(n*m) := by
    field_simp [ne_of_gt hn, ne_of_gt hm]
    <;> ring
  have hv : 0 ≤ 4/n+1/m := by positivity
  have h1 : 9 ≤ (4/n+1/m)*(n+m) := by
    rw [hid]
    have hq := div_nonneg (sq_nonneg (n-2*m)) hnm.le
    linarith
  have h2 := mul_le_mul_of_nonneg_left hbudget hv
  linarith

theorem two_type_attains :
    (4/(8:ℝ)+1/4) = 3/4 := by norm_num

theorem balanced_penalty :
    (4/(8:ℝ)+1/4) = (9/10)*(4/6+1/6) := by norm_num

-- Numerical certification of the dual direction (3,-1) for
-- ON, OFF and an optional noisier ON channel, all unit cost.
theorem example_dual_feasible :
    ((2:ℝ)/2)^2 ≤ 1 ∧ ((-1:ℝ)/1)^2 ≤ 1 ∧ ((2:ℝ)/3)^2 ≤ 1 := by
  norm_num

#print axioms design_dual_bound
#print axioms two_type_lower
#print axioms two_type_attains
#print axioms balanced_penalty
#print axioms example_dual_feasible
end MeasurementDesign
