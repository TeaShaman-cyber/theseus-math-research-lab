import Mathlib.Analysis.Matrix.PosDef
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
