import Std

/-! Exact rational model of the discounted compression budget.
The local spectral inequality is a premise here, not a formalization of SVD.
Quadratic evaluations are represented as functions on arbitrary queries. -/
namespace CausalSketchLoss

set_option warningAsError true

def history (a : Rat) (input : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => a * history a input n + input n

def sketch (a : Rat) (input loss : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => a * sketch a input loss n + input n - loss n

theorem difference_eq_history (a : Rat) (input loss : Nat → Rat) (n : Nat) :
    history a input n - sketch a input loss n = history a loss n := by
  induction n with
  | zero => simp [history, sketch] <;> grind
  | succ n ih =>
    simp only [history, sketch]
    grind

theorem loss_budget (a : Rat) (delta : Nat → Rat) {Q : Type}
    (scale : Q → Rat) (loss : Nat → Q → Rat) (ha : 0 ≤ a)
    (hl : ∀ n q, 0 ≤ loss n q ∧ loss n q ≤ delta n * scale q) :
    ∀ n q, 0 ≤ history a (fun i => loss i q) n ∧
      history a (fun i => loss i q) n ≤ history a delta n * scale q := by
  intro n
  induction n with
  | zero => intro q; simp [history]
  | succ n ih =>
    intro q
    have h := ih q
    have hlocal := hl n q
    have hlow := Rat.mul_nonneg ha h.1
    have hhigh := Rat.mul_le_mul_of_nonneg_left h.2 ha
    simp only [history]
    grind

theorem gram_evaluation_budget (a : Rat) (delta : Nat → Rat) {Q : Type}
    (scale : Q → Rat) (input loss : Nat → Q → Rat) (ha : 0 ≤ a)
    (hl : ∀ n q, 0 ≤ loss n q ∧ loss n q ≤ delta n * scale q)
    (n : Nat) (q : Q) :
    0 ≤ history a (fun i => input i q) n - sketch a (fun i => input i q) (fun i => loss i q) n ∧
    history a (fun i => input i q) n - sketch a (fun i => input i q) (fun i => loss i q) n
      ≤ history a delta n * scale q := by
  rw [difference_eq_history]
  exact loss_budget a delta scale loss ha hl n q

theorem signed_channel_bounds (p n pl pu nl nu : Rat)
    (hp : pl ≤ p ∧ p ≤ pu) (hn : nl ≤ n ∧ n ≤ nu) :
    pl - nu ≤ p - n ∧ p - n ≤ pu - nl := by
  grind

theorem quotient_interval (n d nl nu dl du : Rat)
    (hD : 0 < dl) (hdlo : dl ≤ d) (hdhi : d ≤ du)
    (hnlo : nl ≤ n) (hnhi : n ≤ nu) :
    min (nl / dl) (nl / du) ≤ n / d ∧
    n / d ≤ max (nu / dl) (nu / du) := by
  have hd : 0 < d := by grind
  have hu : 0 < du := by grind
  let l := min (nl / dl) (nl / du)
  let u := max (nu / dl) (nu / du)
  have hl1 : l ≤ nl / dl := by dsimp [l]; rw [Rat.min_def]; split <;> grind
  have hl2 : l ≤ nl / du := by dsimp [l]; rw [Rat.min_def]; split <;> grind
  have hu1 : nu / dl ≤ u := by dsimp [u]; rw [Rat.max_def]; split <;> grind
  have hu2 : nu / du ≤ u := by dsimp [u]; rw [Rat.max_def]; split <;> grind
  have h1 := Rat.mul_le_mul_of_nonneg_right hl1 (Rat.le_of_lt hD)
  have h2 := Rat.mul_le_mul_of_nonneg_right hl2 (Rat.le_of_lt hu)
  have h3 := Rat.mul_le_mul_of_nonneg_right hu1 (Rat.le_of_lt hD)
  have h4 := Rat.mul_le_mul_of_nonneg_right hu2 (Rat.le_of_lt hu)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hD)] at h1 h3
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hu)] at h2 h4
  have low : l*d ≤ n := by
    by_cases h : 0 ≤ l
    · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hdhi h) (Rat.le_trans h2 hnlo)
    · have hneg : 0 ≤ -l := by grind
      have hm := Rat.mul_le_mul_of_nonneg_left hdlo hneg
      rw [Rat.neg_mul, Rat.neg_mul] at hm
      exact Rat.le_trans (Rat.neg_le_neg_iff.mp hm) (Rat.le_trans h1 hnlo)
  have high : n ≤ u*d := by
    by_cases h : 0 ≤ u
    · exact Rat.le_trans hnhi (Rat.le_trans h3 (Rat.mul_le_mul_of_nonneg_left hdlo h))
    · have hneg : 0 ≤ -u := by grind
      have hm := Rat.mul_le_mul_of_nonneg_left hdhi hneg
      rw [Rat.neg_mul, Rat.neg_mul] at hm
      exact Rat.le_trans hnhi (Rat.le_trans h4 (Rat.neg_le_neg_iff.mp hm))
  constructor
  · apply Rat.le_of_mul_le_mul_right _ hd
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hd)]
    exact low
  · apply Rat.le_of_mul_le_mul_right _ hd
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hd)]
    exact high

theorem midpoint_radius (l u x : Rat) (hl : l ≤ x) (hu : x ≤ u) :
    -( (u-l)/2) ≤ x-(l+u)/2 ∧ x-(l+u)/2 ≤ (u-l)/2 := by
  grind

theorem tail_budget (ell k rho tail : Rat) (hk : k < ell)
    (htrace : ell*rho ≤ k*rho+tail) : rho ≤ tail/(ell-k) := by
  have hp : 0 < ell-k := by grind
  apply Rat.le_of_mul_le_mul_right _ hp
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)]
  grind

#print axioms difference_eq_history
#print axioms loss_budget
#print axioms gram_evaluation_budget
#print axioms signed_channel_bounds
#print axioms quotient_interval
#print axioms midpoint_radius
#print axioms tail_budget
/-! Coupled normalization: scalar algebra of the centered loss budget.
The local spectral bounds and computed denominator bounds remain premises. -/
theorem centered_history (a z : Rat) (num den : Nat → Rat) (t : Nat) :
    history a (fun i => num i - z * den i) t =
      history a num t - z * history a den t := by
  induction t with
  | zero => simp [history] <;> grind
  | succ t ih =>
    simp only [history, ih]
    grind

theorem interpolate_centered_loss (en ed z0 z1 t l0 u0 l1 u1 : Rat)
    (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (h0 : l0 ≤ en-z0*ed ∧ en-z0*ed ≤ u0)
    (h1 : l1 ≤ en-z1*ed ∧ en-z1*ed ≤ u1) :
    (1-t)*l0+t*l1 ≤ en-((1-t)*z0+t*z1)*ed ∧
    en-((1-t)*z0+t*z1)*ed ≤ (1-t)*u0+t*u1 := by
  have ht0 : 0 ≤ 1-t := by grind
  have a := Rat.mul_le_mul_of_nonneg_left h0.1 ht0
  have b := Rat.mul_le_mul_of_nonneg_left h1.1 ht
  have c := Rat.mul_le_mul_of_nonneg_left h0.2 ht0
  have e := Rat.mul_le_mul_of_nonneg_left h1.2 ht
  grind

theorem centered_ratio_identity (n d z : Rat) (hd : 0 < d) :
    z + (n-z*d)/d = n/d := by
  apply Rat.le_antisymm
  · apply Rat.le_of_mul_le_mul_right _ hd
    simp only [Rat.add_mul, Rat.div_mul_cancel (Rat.ne_of_gt hd)]
    grind
  · apply Rat.le_of_mul_le_mul_right _ hd
    simp only [Rat.add_mul, Rat.div_mul_cancel (Rat.ne_of_gt hd)]
    grind

theorem centered_ratio_interval (n d nh dh z el eu dl du : Rat)
    (hD : 0 < dl) (hdlo : dl ≤ d) (hdhi : d ≤ du)
    (hl : -el ≤ (n-nh)-z*(d-dh))
    (hu : (n-nh)-z*(d-dh) ≤ eu) :
    z + min ((nh-z*dh-el)/dl) ((nh-z*dh-el)/du) ≤ n/d ∧
    n/d ≤ z + max ((nh-z*dh+eu)/dl) ((nh-z*dh+eu)/du) := by
  have hd : 0 < d := by grind
  have hfl : nh-z*dh-el ≤ n-z*d := by grind
  have hfu : n-z*d ≤ nh-z*dh+eu := by grind
  have h := quotient_interval (n-z*d) d (nh-z*dh-el) (nh-z*dh+eu)
    dl du hD hdlo hdhi hfl hfu
  rw [← centered_ratio_identity n d z hd]
  exact ⟨Rat.add_le_add_left.mpr h.1, Rat.add_le_add_left.mpr h.2⟩

#print axioms centered_history
#print axioms interpolate_centered_loss
#print axioms centered_ratio_identity
#print axioms centered_ratio_interval
/-! Weighted range bound with the epsilon-weighted zero observation. -/
theorem weighted_range_point (w v l u : Rat)
    (hw : 0 ≤ w) (hl : l ≤ v) (hu : v ≤ u) :
    w*(v*v) ≤ (l+u)*(w*v)-l*u*w := by
  have h1 : 0 ≤ v-l := by grind
  have h2 : 0 ≤ u-v := by grind
  have h3 := Rat.mul_nonneg h1 h2
  have h4 := Rat.mul_nonneg hw h3
  grind

theorem discounted_range_moments (a l u : Rat) (w v : Nat → Rat)
    (ha : 0 ≤ a) (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ i, l ≤ v i ∧ v i ≤ u) :
    ∀ t, history a (fun i => w i*(v i*v i)) t ≤
      (l+u)*history a (fun i => w i*v i) t-l*u*history a w t := by
  intro t
  induction t with
  | zero => simp [history] <;> grind
  | succ t ih =>
    have h1 := Rat.mul_le_mul_of_nonneg_left ih ha
    have h2 := weighted_range_point (w t) (v t) l u (hw t) (hv t).1 (hv t).2
    simp only [history]
    grind

theorem centered_variance_epsilon (mass first second y eps l u : Rat)
    (he : 0 ≤ eps) (hl : l ≤ 0) (hu : 0 ≤ u)
    (hmean : first = y*(mass+eps))
    (hmoment : second ≤ (l+u)*first-l*u*mass) :
    second-2*y*first+y*y*mass ≤
      (mass+eps)*(u-y)*(y-l)-eps*y*y := by
  have hneg : 0 ≤ -l := by grind
  have hprod := Rat.mul_nonneg (Rat.mul_nonneg hneg hu) he
  calc
    second-2*y*first+y*y*mass ≤
        (l+u)*first-l*u*mass-2*y*first+y*y*mass := by grind
    _ = (mass+eps)*(u-y)*(y-l)-eps*y*y+l*u*eps := by
      rw [hmean]
      grind
    _ ≤ (mass+eps)*(u-y)*(y-l)-eps*y*y := by grind

#print axioms weighted_range_point
#print axioms discounted_range_moments
#print axioms centered_variance_epsilon
end CausalSketchLoss
