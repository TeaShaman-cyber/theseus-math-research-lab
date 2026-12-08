import Std
import FloatLib.Floats.Formats.BinaryInterchange.Analysis.ExactRational
import FloatLib.Floats.Formats.BinaryInterchange.Analysis.StandardModel
namespace Pilot241Dag
abbrev Terms := List (Nat × Rat)
def dot (v : Nat → Rat) : Terms → Rat
  | [] => 0
  | (i,w)::xs => w * v i + dot v xs

def insertTerm (i : Nat) (w : Rat) : Terms → Terms
  | [] => [(i,w)]
  | (j,c)::xs => if i = j then (j,w+c)::xs else (j,c)::insertTerm i w xs

theorem dot_insert (v : Nat → Rat) (i : Nat) (w : Rat) (xs : Terms) :
    dot v (insertTerm i w xs) = w * v i + dot v xs := by
  induction xs with
  | nil => simp [insertTerm,dot]
  | cons hd tl ih =>
    obtain ⟨j,c⟩ := hd
    by_cases h : i = j
    · subst j
      simp [insertTerm, dot] <;> grind
    · simp only [insertTerm, if_neg h, dot, ih]
      grind

def inject (w : Rat) (ps : Terms) (xs : Terms) : Terms :=
  match ps with
  | [] => xs
  | (j,c)::tl => inject w tl (insertTerm j (w*c) xs)

theorem dot_inject (v : Nat → Rat) (w : Rat) (ps xs : Terms) :
    dot v (inject w ps xs) = w * dot v ps + dot v xs := by
  induction ps generalizing xs with
  | nil => simp [inject,dot] <;> grind
  | cons hd tl ih =>
    obtain ⟨j,c⟩ := hd
    simp only [inject, ih, dot, dot_insert]
    grind

theorem midpoint_product (x y X Y e Z : Rat) (h : Z = X*Y+e) :
    Z-x*y = (Y+y)/2*(X-x)+(X+x)/2*(Y-y)+e := by
  grind

structure State where
  live : Terms
  done : Terms

def val (d e : Nat → Rat) (s : State) : Rat := dot d s.live + dot e s.done

inductive Step (d e : Nat → Rat) : State → State → Prop where
  | elim (i : Nat) (w : Rat) (ps rest done : Terms)
      (localEq : d i = dot d ps + e i) :
      Step d e ⟨(i,w)::rest,done⟩
        ⟨inject w ps rest,insertTerm i w done⟩

theorem step_preserves (d e : Nat → Rat) (s t : State) (h : Step d e s t) :
    val d e s = val d e t := by
  cases h with
  | elim i w ps rest done h =>
    simp only [val,dot,dot_inject,dot_insert,h]
    grind

inductive Trace (d e : Nat → Rat) : State → State → Prop where
  | nil (s : State) : Trace d e s s
  | cons (s t u : State) : Step d e s t → Trace d e t u → Trace d e s u

theorem trace_preserves (d e : Nat → Rat) (s t : State) (h : Trace d e s t) :
    val d e s = val d e t := by
  induction h with
  | nil => rfl
  | cons s t u hstep _ ih => exact (step_preserves d e s t hstep).trans ih

theorem output_residuals (d e : Nat → Rat) (roots residuals : Terms)
    (h : Trace d e ⟨roots,[]⟩ ⟨[],residuals⟩) :
    dot d roots = dot e residuals := by
  have hp := trace_preserves d e _ _ h
  simp [val,dot] at hp
  grind

#print axioms midpoint_product
#print axioms dot_insert
#print axioms output_residuals

def mag (w : Rat) : Rat := if 0 ≤ w then w else -w

def budget (rad : Nat → Rat) : Terms → Rat
  | [] => 0
  | (i,w)::xs => mag w * rad i + budget rad xs

theorem weighted_term (w v b : Rat) (hl : -b ≤ v) (hu : v ≤ b) :
    -(mag w * b) ≤ w*v ∧ w*v ≤ mag w*b := by
  by_cases hw : 0 ≤ w
  · have h1 := Rat.mul_le_mul_of_nonneg_left hl hw
    have h2 := Rat.mul_le_mul_of_nonneg_left hu hw
    simp [mag,hw]
    grind
  · have hn : 0 ≤ -w := by grind
    have h1 := Rat.mul_le_mul_of_nonneg_left hl hn
    have h2 := Rat.mul_le_mul_of_nonneg_left hu hn
    simp [mag,hw]
    grind

theorem weighted_budget (v rad : Nat → Rat) (xs : Terms)
    (bounds : ∀ i, -rad i ≤ v i ∧ v i ≤ rad i) :
    -budget rad xs ≤ dot v xs ∧ dot v xs ≤ budget rad xs := by
  induction xs with
  | nil => simp [budget,dot] <;> grind
  | cons hd tl ih =>
    obtain ⟨i,w⟩ := hd
    have h := weighted_term w (v i) (rad i) (bounds i).1 (bounds i).2
    simp only [dot,budget]
    grind

#print axioms weighted_term
#print axioms weighted_budget

theorem mag_nonneg (w : Rat) : 0 ≤ mag w := by
  by_cases hw : 0 ≤ w <;> simp [mag,hw] <;> grind

theorem mag_add_le (a b : Rat) : mag (a+b) ≤ mag a+mag b := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;>
    by_cases hc : 0 ≤ a+b <;> simp [mag,ha,hb,hc] <;> grind

theorem mag_mul (a b : Rat) : mag (a*b) = mag a*mag b := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · have hc := Rat.mul_nonneg ha hb
      simp [mag,ha,hb,hc]
    · have hn : 0 ≤ -b := by grind
      have hc := Rat.mul_nonneg ha hn
      by_cases hp : 0 ≤ a*b <;> simp [mag,ha,hb,hp] <;> grind
  · by_cases hb : 0 ≤ b
    · have hn : 0 ≤ -a := by grind
      have hc := Rat.mul_nonneg hn hb
      by_cases hp : 0 ≤ a*b <;> simp [mag,ha,hb,hp] <;> grind
    · have hn : 0 ≤ -a := by grind
      have hm : 0 ≤ -b := by grind
      have hc := Rat.mul_nonneg hn hm
      have hp : 0 ≤ a*b := by grind
      simp [mag,ha,hb,hp] <;> grind

theorem budget_insert_le (rad : Nat → Rat) (i : Nat) (w : Rat) (xs : Terms)
    (hr : ∀ i, 0 ≤ rad i) :
    budget rad (insertTerm i w xs) ≤ mag w*rad i+budget rad xs := by
  induction xs with
  | nil => simp [insertTerm,budget] <;> grind
  | cons hd tl ih =>
    obtain ⟨j,c⟩ := hd
    by_cases h : i = j
    · subst j
      have h := Rat.mul_le_mul_of_nonneg_right (mag_add_le w c) (hr i)
      simp [insertTerm,budget] <;> grind
    · simp [insertTerm,budget,h] <;> grind

theorem budget_inject_le (rad : Nat → Rat) (w : Rat) (ps xs : Terms)
    (hr : ∀ i, 0 ≤ rad i) :
    budget rad (inject w ps xs) ≤ mag w*budget rad ps+budget rad xs := by
  induction ps generalizing xs with
  | nil => simp [inject,budget] <;> grind
  | cons hd tl ih =>
    obtain ⟨j,c⟩ := hd
    have h1 := ih (insertTerm j (w*c) xs)
    have h2 := budget_insert_le rad j (w*c) xs hr
    rw [mag_mul] at h2
    simp only [inject,budget]
    grind

def cost (rad beta : Nat → Rat) (s : State) : Rat :=
    budget rad s.live + budget beta s.done

inductive SafeStep (d e rad beta : Nat → Rat) : State → State → Prop where
  | elim (i : Nat) (w : Rat) (ps rest done : Terms)
      (localEq : d i = dot d ps + e i)
      (localBound : budget rad ps+beta i ≤ rad i) :
      SafeStep d e rad beta ⟨(i,w)::rest,done⟩
        ⟨inject w ps rest,insertTerm i w done⟩

theorem safeStep_value (d e rad beta : Nat → Rat) (s t : State)
    (h : SafeStep d e rad beta s t) : val d e s = val d e t := by
  cases h with
  | elim i w ps rest done h _ =>
    exact step_preserves d e _ _ (Step.elim i w ps rest done h)

theorem safeStep_cost (d e rad beta : Nat → Rat) (s t : State)
    (h : SafeStep d e rad beta s t) (hr : ∀ i, 0 ≤ rad i)
    (hb : ∀ i, 0 ≤ beta i) : cost rad beta t ≤ cost rad beta s := by
  cases h with
  | elim i w ps rest done _ h =>
    have h1 := budget_inject_le rad w ps rest hr
    have h2 := budget_insert_le beta i w done hb
    have h3 := Rat.mul_le_mul_of_nonneg_left h (mag_nonneg w)
    simp only [cost,budget]
    grind

inductive SafeTrace (d e rad beta : Nat → Rat) : State → State → Prop where
  | nil (s : State) : SafeTrace d e rad beta s s
  | cons (s t u : State) : SafeStep d e rad beta s t →
      SafeTrace d e rad beta t u → SafeTrace d e rad beta s u

theorem safeTrace_result (d e rad beta : Nat → Rat) (s t : State)
    (h : SafeTrace d e rad beta s t) (hr : ∀ i, 0 ≤ rad i)
    (hb : ∀ i, 0 ≤ beta i) :
    val d e s = val d e t ∧ cost rad beta t ≤ cost rad beta s := by
  induction h with
  | nil => exact ⟨rfl, Rat.le_refl⟩
  | cons s t u hstep _ ih =>
    exact ⟨(safeStep_value d e rad beta s t hstep).trans ih.1,
      Rat.le_trans ih.2 (safeStep_cost d e rad beta s t hstep hr hb)⟩

theorem certified_contraction (d e rad beta : Nat → Rat) (roots residuals : Terms)
    (h : SafeTrace d e rad beta ⟨roots,[]⟩ ⟨[],residuals⟩)
    (hr : ∀ i, 0 ≤ rad i) (hb : ∀ i, 0 ≤ beta i)
    (he : ∀ i, -beta i ≤ e i ∧ e i ≤ beta i) :
    dot d roots = dot e residuals ∧
      -budget beta residuals ≤ dot d roots ∧
      dot d roots ≤ budget beta residuals ∧
      budget beta residuals ≤ budget rad roots := by
  have hh := safeTrace_result d e rad beta _ _ h hr hb
  have he' := weighted_budget e beta residuals he
  simp [val,cost,dot,budget] at hh
  grind

#print axioms budget_insert_le
#print axioms certified_contraction

structure Ball where
  c : Rat
  r : Rat
def encl (B : Ball) (x : Rat) : Prop := mag (x-B.c) ≤ B.r
def cap (B : Ball) : Rat := mag B.c+B.r
def badd (A B : Ball) : Ball := ⟨A.c+B.c,A.r+B.r⟩
def bmul (A B : Ball) : Ball :=
  ⟨A.c*B.c, mag A.c*B.r+mag B.c*A.r+A.r*B.r⟩

theorem encl_add (A B : Ball) (x y : Rat) (hx : encl A x) (hy : encl B y) :
    encl (badd A B) (x+y) := by
  have he : x+y-(A.c+B.c) = (x-A.c)+(y-B.c) := by grind
  have ht := mag_add_le (x-A.c) (y-B.c)
  simp [encl,badd] at *
  rw [he]
  grind

theorem encl_mul (A B : Ball) (x y : Rat) (hx : encl A x) (hy : encl B y) :
    encl (bmul A B) (x*y) := by
  have he : x*y-A.c*B.c = A.c*(y-B.c)+B.c*(x-A.c)+(x-A.c)*(y-B.c) := by grind
  have h1 := mag_add_le (A.c*(y-B.c)+B.c*(x-A.c)) ((x-A.c)*(y-B.c))
  have h2 := mag_add_le (A.c*(y-B.c)) (B.c*(x-A.c))
  simp only [mag_mul] at h1 h2
  have h3 := Rat.mul_le_mul_of_nonneg_left hy (mag_nonneg A.c)
  have h4 := Rat.mul_le_mul_of_nonneg_left hx (mag_nonneg B.c)
  have hr : 0 ≤ B.r := Rat.le_trans (mag_nonneg (y-B.c)) hy
  have h5 := Rat.mul_le_mul_of_nonneg_left hy (mag_nonneg (x-A.c))
  have h6 := Rat.mul_le_mul_of_nonneg_right hx hr
  simp [encl,bmul] at *
  rw [he]
  grind

theorem encl_cap (A : Ball) (x : Rat) (hx : encl A x) : mag x ≤ cap A := by
  have h := mag_add_le A.c (x-A.c)
  have he : A.c+(x-A.c) = x := by grind
  rw [he] at h
  simp [encl,cap] at *
  grind

theorem cap_add_le (A B : Ball) : cap (badd A B) ≤ cap A+cap B := by
  have h := mag_add_le A.c B.c
  simp [cap,badd]
  grind

theorem cap_mul (A B : Ball) : cap (bmul A B) = cap A*cap B := by
  simp [cap,bmul,mag_mul]
  grind

def half (A : Ball) : Ball := bmul ⟨1/2,0⟩ A

theorem midpoint_encl (A B : Ball) (x y : Rat) (hx : encl A x) (hy : encl B y) :
    encl (half (badd A B)) ((x+y)/2) := by
  have h : encl ⟨1/2,0⟩ (1/2) := by simp [encl,mag] <;> grind
  have hm := encl_mul ⟨1/2,0⟩ (badd A B) (1/2) (x+y) h (encl_add A B x y hx hy)
  have he : (1/2:Rat)*(x+y) = (x+y)/2 := by grind
  rw [he] at hm
  exact hm

theorem merge_before_bound (A B : Ball) (x y beta : Rat)
    (hx : encl A x) (hy : encl B y) (hb : 0 ≤ beta) :
    mag (x+y)*beta ≤ cap (badd A B)*beta ∧
      cap (badd A B)*beta ≤ (cap A+cap B)*beta := by
  exact ⟨Rat.mul_le_mul_of_nonneg_right (encl_cap _ _ (encl_add A B x y hx hy)) hb,
         Rat.mul_le_mul_of_nonneg_right (cap_add_le A B) hb⟩

#print axioms encl_add
#print axioms encl_mul
#print axioms midpoint_encl
#print axioms merge_before_bound
#print axioms cap_mul

abbrev BTerms := List (Nat × Ball)
inductive Matches : Terms → BTerms → Prop where
  | nil : Matches [] []
  | cons (i : Nat) (w : Rat) (A : Ball) (xs : Terms) (ys : BTerms) :
      encl A w → Matches xs ys → Matches ((i,w)::xs) ((i,A)::ys)

def bInsert (i : Nat) (A : Ball) : BTerms → BTerms
  | [] => [(i,A)]
  | (j,B)::ys => if i=j then (j,badd A B)::ys else (j,B)::bInsert i A ys

theorem matches_insert (i : Nat) (w : Rat) (A : Ball) (xs : Terms) (ys : BTerms)
    (hw : encl A w) (hm : Matches xs ys) :
    Matches (insertTerm i w xs) (bInsert i A ys) := by
  induction hm with
  | nil => exact Matches.cons i w A [] [] hw Matches.nil
  | cons j v B xs ys hv hm ih =>
    by_cases h : i=j
    · subst j
      simpa [insertTerm,bInsert] using Matches.cons i (w+v) (badd A B) xs ys (encl_add A B w v hw hv) hm
    · simpa [insertTerm,bInsert,h] using Matches.cons j v B _ _ hv ih

def bInject (A : Ball) (ps : BTerms) (xs : BTerms) : BTerms :=
  match ps with
  | [] => xs
  | (j,B)::tl => bInject A tl (bInsert j (bmul A B) xs)

theorem matches_inject (w : Rat) (A : Ball) (ps : Terms) (qs : BTerms)
    (hw : encl A w) (hm : Matches ps qs) (xs : Terms) (ys : BTerms)
    (hxy : Matches xs ys) : Matches (inject w ps xs) (bInject A qs ys) := by
  induction hm generalizing xs ys with
  | nil => exact hxy
  | cons j v B ps qs hv hm ih =>
    simp only [inject,bInject]
    exact ih _ _ (matches_insert j (w*v) (bmul A B) xs ys (encl_mul A B w v hw hv) hxy)

def bBudget (rad : Nat → Rat) : BTerms → Rat
  | [] => 0
  | (i,A)::xs => cap A*rad i+bBudget rad xs

theorem matches_budget (rad : Nat → Rat) (xs : Terms) (ys : BTerms)
    (hm : Matches xs ys) (hr : ∀ i, 0 ≤ rad i) :
    budget rad xs ≤ bBudget rad ys := by
  induction hm with
  | nil => exact Rat.le_refl
  | cons i w A xs ys hw hm ih =>
    have h := Rat.mul_le_mul_of_nonneg_right (encl_cap A w hw) (hr i)
    simp only [budget,bBudget]
    grind

theorem bBudget_insert (rad : Nat → Rat) (i : Nat) (A : Ball) (ys : BTerms)
    (hr : ∀ i, 0 ≤ rad i) :
    bBudget rad (bInsert i A ys) ≤ cap A*rad i+bBudget rad ys := by
  induction ys with
  | nil => simp [bInsert,bBudget] <;> grind
  | cons hd tl ih =>
    obtain ⟨j,B⟩ := hd
    by_cases h : i=j
    · subst j
      have hh := Rat.mul_le_mul_of_nonneg_right (cap_add_le A B) (hr i)
      simp [bInsert,bBudget] <;> grind
    · simp [bInsert,bBudget,h] <;> grind

theorem bBudget_inject (rad : Nat → Rat) (A : Ball) (ps xs : BTerms)
    (hr : ∀ i, 0 ≤ rad i) :
    bBudget rad (bInject A ps xs) ≤ cap A*bBudget rad ps+bBudget rad xs := by
  induction ps generalizing xs with
  | nil => simp [bInject,bBudget] <;> grind
  | cons hd tl ih =>
    obtain ⟨j,B⟩ := hd
    have h1 := ih (bInsert j (bmul A B) xs)
    have h2 := bBudget_insert rad j (bmul A B) xs hr
    rw [cap_mul] at h2
    simp only [bInject,bBudget]
    grind

structure BState where
  live : BTerms
  done : BTerms

def bCost (rad beta : Nat → Rat) (s : BState) : Rat :=
    bBudget rad s.live + bBudget beta s.done

def stateMatches (s : State) (t : BState) : Prop :=
    Matches s.live t.live ∧ Matches s.done t.done

inductive BStep (d e rad beta : Nat → Rat) : State → BState → State → BState → Prop where
  | elim (i : Nat) (w : Rat) (A : Ball) (ps rest done : Terms) (qs bs ds : BTerms)
      (hw : encl A w) (hp : Matches ps qs)
      (localEq : d i = dot d ps + e i)
      (localBound : bBudget rad qs+beta i ≤ rad i) :
      BStep d e rad beta ⟨(i,w)::rest,done⟩ ⟨(i,A)::bs,ds⟩
        ⟨inject w ps rest,insertTerm i w done⟩ ⟨bInject A qs bs,bInsert i A ds⟩

theorem bstep_invariant (d e rad beta : Nat → Rat) (s : State) (S : BState)
    (t : State) (T : BState) (h : BStep d e rad beta s S t T)
    (hm : stateMatches s S) (hr : ∀ i, 0 ≤ rad i) (hb : ∀ i, 0 ≤ beta i) :
    val d e s = val d e t ∧ stateMatches t T ∧ bCost rad beta T ≤ bCost rad beta S := by
  cases h with
  | elim i w A ps rest done qs bs ds hw hp he hl =>
    have hrest : Matches rest bs := by
      have h := hm.1
      cases h with
      | cons _ _ _ _ _ _ h => exact h
    have hdone : Matches done ds := hm.2
    have hcap : 0 ≤ cap A := Rat.le_trans (mag_nonneg w) (encl_cap A w hw)
    have h1 := bBudget_inject rad A qs bs hr
    have h2 := bBudget_insert beta i A ds hb
    have h3 := Rat.mul_le_mul_of_nonneg_left hl hcap
    refine ⟨step_preserves d e _ _ (Step.elim i w ps rest done he),
      ⟨matches_inject w A ps qs hw hp rest bs hrest,
       matches_insert i w A done ds hw hdone⟩, ?_⟩
    simp only [bCost,bBudget]
    grind

inductive BTrace (d e rad beta : Nat → Rat) : State → BState → State → BState → Prop where
  | nil (s : State) (S : BState) : BTrace d e rad beta s S s S
  | cons (s : State) (S : BState) (t : State) (T : BState) (u : State) (U : BState) :
      BStep d e rad beta s S t T → BTrace d e rad beta t T u U → BTrace d e rad beta s S u U

theorem btrace_invariant (d e rad beta : Nat → Rat) (s : State) (S : BState)
    (t : State) (T : BState) (h : BTrace d e rad beta s S t T)
    (hm : stateMatches s S) (hr : ∀ i, 0 ≤ rad i) (hb : ∀ i, 0 ≤ beta i) :
    val d e s = val d e t ∧ stateMatches t T ∧ bCost rad beta T ≤ bCost rad beta S := by
  induction h with
  | nil => exact ⟨rfl,hm,Rat.le_refl⟩
  | cons s S t T u U hstep _ ih =>
    have h1 := bstep_invariant d e rad beta s S t T hstep hm hr hb
    have h2 := ih h1.2.1
    exact ⟨h1.1.trans h2.1,h2.2.1,Rat.le_trans h2.2.2 h1.2.2⟩

theorem interval_contraction (d e rad beta : Nat → Rat) (roots residuals : Terms)
    (R W : BTerms)
    (h : BTrace d e rad beta ⟨roots,[]⟩ ⟨R,[]⟩ ⟨[],residuals⟩ ⟨[],W⟩)
    (hm : Matches roots R) (hr : ∀ i, 0 ≤ rad i) (hb : ∀ i, 0 ≤ beta i)
    (he : ∀ i, -beta i ≤ e i ∧ e i ≤ beta i) :
    dot d roots = dot e residuals ∧
      -bBudget beta W ≤ dot d roots ∧ dot d roots ≤ bBudget beta W ∧
      bBudget beta W ≤ bBudget rad R := by
  have hh := btrace_invariant d e rad beta _ _ _ _ h ⟨hm,Matches.nil⟩ hr hb
  have h1 := matches_budget beta residuals W hh.2.1.2 hb
  have h2 := weighted_budget e beta residuals he
  simp [val,dot,bCost,bBudget] at hh
  grind

#print axioms matches_insert
#print axioms matches_inject
#print axioms bBudget_inject
#print axioms interval_contraction

theorem encl_inflate (A : Ball) (x e b : Rat) (hx : encl A x) (he : mag e ≤ b) :
    encl ⟨A.c,A.r+b⟩ (x+e) := by
  have hh : x+e-A.c = (x-A.c)+e := by grind
  have h := mag_add_le (x-A.c) e
  simp [encl] at *
  rw [hh]
  grind

theorem encl_outward (A B : Ball) (x : Rat) (hx : encl A x)
    (h : A.r+mag (A.c-B.c) ≤ B.r) : encl B x := by
  have hh : x-B.c = (x-A.c)+(A.c-B.c) := by grind
  have ht := mag_add_le (x-A.c) (A.c-B.c)
  simp only [encl] at hx ⊢
  rw [hh]
  grind

theorem safe_min (x a b : Rat) (ha : mag x ≤ a) (hb : mag x ≤ b) :
    mag x ≤ (if a ≤ b then a else b) := by
  split <;> assumption

#print axioms encl_inflate
#print axioms encl_outward
#print axioms safe_min

theorem dot_append (v : Nat → Rat) (xs ys : Terms) :
    dot v (xs++ys)=dot v xs+dot v ys := by
  induction xs with
  | nil => simp [dot] <;> grind
  | cons hd tl ih =>
    obtain ⟨i,w⟩ := hd
    simp [dot,ih] <;> grind

theorem bBudget_append (rad : Nat → Rat) (xs ys : BTerms) :
    bBudget rad (xs++ys)=bBudget rad xs+bBudget rad ys := by
  induction xs with
  | nil => simp [bBudget] <;> grind
  | cons hd tl ih =>
    obtain ⟨i,w⟩ := hd
    simp [bBudget,ih] <;> grind

theorem matches_append (xs ys : Terms) (X Y : BTerms)
    (hx : Matches xs X) (hy : Matches ys Y) : Matches (xs++ys) (X++Y) := by
  induction hx with
  | nil => exact hy
  | cons i w A xs X hw _ ih => exact Matches.cons i w A _ _ hw ih

-- Selecting a node from any list position, then applying the existing head-step,
-- preserves value, enclosures and budget. No assumption of sorted insertTerm.
theorem select_and_eliminate (d e rad beta : Nat → Rat)
    (i : Nat) (w : Rat) (A : Ball)
    (pre post done ps : Terms) (P Q D qs : BTerms)
    (hp : Matches pre P) (hq : Matches post Q) (hd : Matches done D)
    (hw : encl A w) (hm : Matches ps qs)
    (he : d i=dot d ps+e i)
    (hl : bBudget rad qs+beta i≤rad i)
    (hr : ∀ i, 0≤rad i) (hb : ∀ i, 0≤beta i) :
    val d e ⟨pre++(i,w)::post,done⟩ =
      val d e ⟨inject w ps (pre++post),insertTerm i w done⟩ ∧
    stateMatches ⟨inject w ps (pre++post),insertTerm i w done⟩
      ⟨bInject A qs (P++Q),bInsert i A D⟩ ∧
    bCost rad beta ⟨bInject A qs (P++Q),bInsert i A D⟩ ≤
      bCost rad beta ⟨P++(i,A)::Q,D⟩ := by
  have hmatch : stateMatches ⟨(i,w)::(pre++post),done⟩
      ⟨(i,A)::(P++Q),D⟩ :=
    ⟨Matches.cons i w A _ _ hw (matches_append _ _ _ _ hp hq),hd⟩
  have hs : BStep d e rad beta ⟨(i,w)::(pre++post),done⟩
      ⟨(i,A)::(P++Q),D⟩
      ⟨inject w ps (pre++post),insertTerm i w done⟩
      ⟨bInject A qs (P++Q),bInsert i A D⟩ :=
    BStep.elim i w A ps (pre++post) done qs (P++Q) D hw hm he hl
  have h := bstep_invariant d e rad beta _ _ _ _ hs hmatch hr hb
  have hv : val d e ⟨pre++(i,w)::post,done⟩ =
      val d e ⟨(i,w)::(pre++post),done⟩ := by
    simp [val,dot_append,dot] <;> grind
  have hc : bCost rad beta ⟨(i,A)::(P++Q),D⟩ =
      bCost rad beta ⟨P++(i,A)::Q,D⟩ := by
    simp [bCost,bBudget_append,bBudget] <;> grind
  exact ⟨hv.trans h.1,h.2.1,hc ▸ h.2.2⟩

#print axioms select_and_eliminate

-- Concrete nonvacuity: two outputs share one residual, but have distinct
-- local residuals. Their ideal roots agree; D=3-2=1.
def witnessD (i : Nat) : Rat := if i=0 then 1 else if i=1 then 3 else 2
def witnessE (i : Nat) : Rat := if i=1 then 2 else 1
def witnessR (i : Nat) : Rat := if i=0 then 1 else if i=1 then 3 else 2
def pt (x : Rat) : Ball := ⟨x,0⟩

theorem pt_encl (x : Rat) : encl (pt x) x := by
  simp [encl,pt,mag] <;> grind

def rootsEx : Terms := [(1,1),(2,-1)]
def ballsEx : BTerms := [(1,pt 1),(2,pt (-1))]
def residualsEx : Terms := [(1,1),(2,-1),(0,0)]
def resBallsEx : BTerms := [(1,pt 1),(2,pt (-1)),(0,pt 0)]

theorem shared_witness_bounds :
    dot witnessD rootsEx = 1 ∧
    dot witnessE residualsEx = 1 ∧
    bBudget witnessE resBallsEx = 3 ∧
    bBudget witnessR ballsEx = 5 := by
  simp [dot,witnessD,witnessE,witnessR,rootsEx,residualsEx,ballsEx,resBallsEx,bBudget,cap,pt,mag] <;> grind

theorem shared_witness_nontrivial :
    BTrace witnessD witnessE witnessR witnessE
      ⟨rootsEx,[]⟩ ⟨ballsEx,[]⟩ ⟨[],residualsEx⟩ ⟨[],resBallsEx⟩ := by
  have hm : Matches [(0,1)] [(0,pt 1)] :=
    Matches.cons 0 1 (pt 1) [] [] (pt_encl 1) Matches.nil
  have h1 := @BStep.elim witnessD witnessE witnessR witnessE 1 1 (pt 1)
      [(0,1)] [(2,-1)] [] [(0,pt 1)] [(2,pt (-1))] [] (pt_encl 1) hm
      (by simp [witnessD,witnessE,dot] <;> grind)
      (by simp [witnessR,witnessE,bBudget,cap,pt,mag] <;> grind)
  have h2 := @BStep.elim witnessD witnessE witnessR witnessE 2 (-1) (pt (-1))
      [(0,1)] [(0,1)] [(1,1)] [(0,pt 1)] [(0,pt 1)] [(1,pt 1)] (pt_encl (-1)) hm
      (by simp [witnessD,witnessE,dot] <;> grind)
      (by simp [witnessR,witnessE,bBudget,cap,pt,mag] <;> grind)
  have h3 := @BStep.elim witnessD witnessE witnessR witnessE 0 0 (pt 0)
      [] [] [(1,1),(2,-1)] [] [] [(1,pt 1),(2,pt (-1))] (pt_encl 0) Matches.nil
      (by simp [witnessD,witnessE,dot] <;> grind)
      (by simp [witnessR,witnessE,bBudget] <;> grind)
  have zz : (0:Rat)+0=0 := by grind
  have oo : (-1:Rat)+1=0 := by grind
  have q1 : BStep witnessD witnessE witnessR witnessE
      ⟨rootsEx,[]⟩ ⟨ballsEx,[]⟩
      ⟨[(2,-1),(0,1)],[(1,1)]⟩ ⟨[(2,pt (-1)),(0,pt 1)],[(1,pt 1)]⟩ := by
    simpa [rootsEx,ballsEx,inject,insertTerm,bInject,bInsert,bmul,badd,pt,mag,zz,oo] using h1
  have q2 : BStep witnessD witnessE witnessR witnessE
      ⟨[(2,-1),(0,1)],[(1,1)]⟩ ⟨[(2,pt (-1)),(0,pt 1)],[(1,pt 1)]⟩
      ⟨[(0,0)],[(1,1),(2,-1)]⟩ ⟨[(0,pt 0)],[(1,pt 1),(2,pt (-1))]⟩ := by
    simpa [inject,insertTerm,bInject,bInsert,bmul,badd,pt,mag,zz,oo] using h2
  have q3 : BStep witnessD witnessE witnessR witnessE
      ⟨[(0,0)],[(1,1),(2,-1)]⟩ ⟨[(0,pt 0)],[(1,pt 1),(2,pt (-1))]⟩
      ⟨[],residualsEx⟩ ⟨[],resBallsEx⟩ := by
    simpa [inject,insertTerm,bInject,bInsert,residualsEx,resBallsEx] using h3
  exact BTrace.cons _ _ _ _ _ _ q1 (BTrace.cons _ _ _ _ _ _ q2 (BTrace.cons _ _ _ _ _ _ q3 (BTrace.nil _ _)))

#print axioms shared_witness_bounds
#print axioms shared_witness_nontrivial

def pointBalls (xs : Terms) : BTerms :=
  xs.map (fun p => (p.1, pt p.2))

theorem pointBalls_match (xs : Terms) : Matches xs (pointBalls xs) := by
  induction xs with
  | nil => exact Matches.nil
  | cons hd tl ih =>
    obtain ⟨i,w⟩ := hd
    exact Matches.cons i w (pt w) _ _ (pt_encl w) ih

theorem pointBalls_budget (rad : Nat → Rat) (xs : Terms) :
    bBudget rad (pointBalls xs)=budget rad xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨i,w⟩ := hd
    simp [pointBalls,bBudget,budget,cap,pt] at *
    grind

theorem interval_contraction_point_roots (d e rad beta : Nat → Rat)
    (roots residuals : Terms) (W : BTerms)
    (h : BTrace d e rad beta ⟨roots,[]⟩ ⟨pointBalls roots,[]⟩ ⟨[],residuals⟩ ⟨[],W⟩)
    (hr : ∀ i, 0 ≤ rad i) (hb : ∀ i, 0 ≤ beta i)
    (he : ∀ i, -beta i ≤ e i ∧ e i ≤ beta i) :
    dot d roots = dot e residuals ∧
      -bBudget beta W ≤ dot d roots ∧ dot d roots ≤ bBudget beta W ∧
      bBudget beta W ≤ budget rad roots := by
  have hh := interval_contraction d e rad beta roots residuals (pointBalls roots) W h
    (pointBalls_match roots) hr hb he
  rw [pointBalls_budget] at hh
  exact hh

theorem shared_witness_certificate :
    dot witnessD rootsEx = dot witnessE residualsEx ∧
    -bBudget witnessE resBallsEx ≤ dot witnessD rootsEx ∧
    dot witnessD rootsEx ≤ bBudget witnessE resBallsEx ∧
    bBudget witnessE resBallsEx ≤ bBudget witnessR ballsEx := by
  have hm : Matches rootsEx ballsEx := pointBalls_match rootsEx
  have hr : ∀ i, 0 ≤ witnessR i := by
    intro i
    unfold witnessR
    split <;> try grind
  have hb : ∀ i, 0 ≤ witnessE i := by
    intro i
    simp [witnessE]
    split <;> grind
  have he : ∀ i, -witnessE i ≤ witnessE i ∧ witnessE i ≤ witnessE i := by
    intro i
    have hh := hb i
    grind
  exact interval_contraction witnessD witnessE witnessR witnessE rootsEx residualsEx
    ballsEx resBallsEx shared_witness_nontrivial hm hr hb he

#print axioms pointBalls_budget
#print axioms interval_contraction_point_roots
#print axioms shared_witness_certificate

-- A proof-carrying graph-level sweep over the ranks n-1,...,0.
def extract {α : Type} (add : α → α → α) (zero : α)
    (i : Nat) : List (Nat × α) → α × List (Nat × α)
  | [] => (zero,[])
  | (j,w)::xs =>
    let (a,rest) := extract add zero i xs
    if i=j then (add w a,rest) else (a,(j,w)::rest)

def takeT := extract (·+· : Rat → Rat → Rat) 0
def takeB := extract badd ⟨0,0⟩

def below {α : Type} (n : Nat) (xs : List (Nat × α)) : Prop :=
  ∀ p ∈ xs, p.1 < n

theorem takeT_value (d : Nat → Rat) (i : Nat) (xs : Terms) :
    dot d xs = (takeT i xs).1*d i + dot d (takeT i xs).2 := by
  induction xs with
  | nil => simp [takeT,extract,dot] <;> grind
  | cons p xs ih =>
    obtain ⟨j,w⟩ := p
    by_cases h : i=j
    · subst j
      simp [takeT,extract,dot] at *
      grind
    · simp [takeT,extract,dot,h] at *
      grind

theorem takeB_cost (rad : Nat → Rat) (i : Nat) (xs : BTerms)
    (hr : ∀ i, 0≤rad i) :
    cap (takeB i xs).1*rad i+bBudget rad (takeB i xs).2 ≤ bBudget rad xs := by
  induction xs with
  | nil =>
    have hz : cap ⟨0,0⟩ = 0 := by simp [cap,mag] <;> grind
    simp [takeB,extract,bBudget,hz] <;> grind
  | cons p xs ih =>
    obtain ⟨j,A⟩ := p
    by_cases h : i=j
    · subst j
      have hh := Rat.mul_le_mul_of_nonneg_right (cap_add_le A (takeB i xs).1) (hr i)
      simp [takeB,extract,bBudget] at *
      grind
    · simp [takeB,extract,bBudget,h] at *
      grind

theorem extract_below {α : Type} (add : α → α → α) (zero : α)
    (n : Nat) (xs : List (Nat × α)) (h : below (n+1) xs) :
    below n (extract add zero n xs).2 := by
  induction xs with
  | nil => simp [extract,below]
  | cons p xs ih =>
    obtain ⟨j,w⟩ := p
    have hj := h (j,w) (by simp)
    have ht : below (n+1) xs := by
      intro p hp
      exact h p (List.mem_cons_of_mem _ hp)
    have hh := ih ht
    by_cases he : n=j
    · simpa only [extract,if_pos he] using hh
    · have hlt : j < n := by omega
      simp only [extract,if_neg he,below,List.mem_cons]
      intro p hp
      rcases hp with heq | hm
      · subst p
        exact hlt
      · exact hh p hm

theorem take_match (i : Nat) (xs : Terms) (ys : BTerms) (h : Matches xs ys) :
    encl (takeB i ys).1 (takeT i xs).1 ∧
    Matches (takeT i xs).2 (takeB i ys).2 := by
  induction h with
  | nil =>
    exact ⟨by simp [takeB,takeT,extract,encl,mag] <;> grind,Matches.nil⟩
  | cons j w A xs ys hw hm ih =>
    by_cases he : i=j
    · have h := encl_add A (takeB i ys).1 w (takeT i xs).1 hw ih.1
      simpa [takeB,takeT,extract,he] using And.intro h ih.2
    · have h := Matches.cons j w A _ _ hw ih.2
      simpa [takeB,takeT,extract,he] using And.intro ih.1 h

theorem insert_below (n i : Nat) (w : Rat) (xs : Terms)
    (hi : i < n) (hx : below n xs) : below n (insertTerm i w xs) := by
  induction xs with
  | nil => simpa [insertTerm,below] using hi
  | cons p xs ih =>
    obtain ⟨j,v⟩ := p
    have hj := hx (j,v) (by simp)
    have ht : below n xs := by intro p hp; exact hx p (List.mem_cons_of_mem _ hp)
    by_cases h : i=j
    · subst j
      simp [insertTerm,below]
      exact ⟨hi,by intro a b h; exact ht (a,b) h⟩
    · simp [insertTerm,h,below]
      exact ⟨hj,by intro a b h; exact ih ht (a,b) h⟩

theorem inject_below (n : Nat) (w : Rat) (ps xs : Terms)
    (hp : below n ps) (hx : below n xs) : below n (inject w ps xs) := by
  induction ps generalizing xs with
  | nil => exact hx
  | cons p ps ih =>
    obtain ⟨j,v⟩ := p
    have hj := hp (j,v) (by simp)
    have ht : below n ps := by intro p hm; exact hp p (List.mem_cons_of_mem _ hm)
    exact ih _ ht (insert_below n j (w*v) xs hj hx)

structure RankedContract where
  parents : Nat → Terms
  balls : Nat → BTerms
  lower : ∀ i, below i (parents i)
  paired : ∀ i, Matches (parents i) (balls i)

def sweepStep (g : RankedContract) (i : Nat) (s : State) : State :=
  let (w,rest) := takeT i s.live
  ⟨inject w (g.parents i) rest, insertTerm i w s.done⟩

def bsweepStep (g : RankedContract) (i : Nat) (s : BState) : BState :=
  let (A,rest) := takeB i s.live
  ⟨bInject A (g.balls i) rest, bInsert i A s.done⟩

def sweep (g : RankedContract) : Nat → State → State
  | 0,s => s
  | n+1,s => sweep g n (sweepStep g n s)

def bsweep (g : RankedContract) : Nat → BState → BState
  | 0,s => s
  | n+1,s => bsweep g n (bsweepStep g n s)

theorem sweepStep_lower (g : RankedContract) (n : Nat) (s : State)
    (h : below (n+1) s.live) : below n (sweepStep g n s).live := by
  exact inject_below n (takeT n s.live).1 (g.parents n) (takeT n s.live).2
    (g.lower n) (extract_below _ _ n s.live h)

theorem sweepStep_sound (g : RankedContract) (i : Nat) (d e rad beta : Nat → Rat)
    (s : State) (S : BState) (hm : stateMatches s S)
    (he : d i=dot d (g.parents i)+e i)
    (hl : bBudget rad (g.balls i)+beta i≤rad i)
    (hr : ∀ j, 0≤rad j) (hb : ∀ j, 0≤beta j) :
    val d e s=val d e (sweepStep g i s) ∧
    stateMatches (sweepStep g i s) (bsweepStep g i S) ∧
    bCost rad beta (bsweepStep g i S)≤bCost rad beta S := by
  let w := (takeT i s.live).1
  let rest := (takeT i s.live).2
  let A := (takeB i S.live).1
  let bs := (takeB i S.live).2
  have hp := take_match i s.live S.live hm.1
  have hmatch : stateMatches ⟨(i,w)::rest,s.done⟩ ⟨(i,A)::bs,S.done⟩ :=
    ⟨Matches.cons i w A rest bs hp.1 hp.2,hm.2⟩
  have hs : BStep d e rad beta ⟨(i,w)::rest,s.done⟩ ⟨(i,A)::bs,S.done⟩
      (sweepStep g i s) (bsweepStep g i S) := by
    exact BStep.elim i w A (g.parents i) rest s.done (g.balls i) bs S.done hp.1 (g.paired i) he hl
  have h := bstep_invariant d e rad beta _ _ _ _ hs hmatch hr hb
  have hv := takeT_value d i s.live
  have hc := takeB_cost rad i S.live hr
  have hv' : val d e s=val d e ⟨(i,w)::rest,s.done⟩ := by
    simp only [val,dot,w,rest]
    grind
  have hc' : bCost rad beta ⟨(i,A)::bs,S.done⟩≤bCost rad beta S := by
    simp only [bCost,bBudget,A,bs]
    grind
  exact ⟨hv'.trans h.1,h.2.1,Rat.le_trans h.2.2 hc'⟩

theorem sweep_sound (g : RankedContract) (n : Nat) (d e rad beta : Nat → Rat)
    (s : State) (S : BState) (hm : stateMatches s S) (hlo : below n s.live)
    (he : ∀ i, i < n → d i=dot d (g.parents i)+e i)
    (hl : ∀ i, i < n → bBudget rad (g.balls i)+beta i≤rad i)
    (hr : ∀ j, 0≤rad j) (hb : ∀ j, 0≤beta j) :
    (sweep g n s).live=[] ∧
    val d e s=val d e (sweep g n s) ∧
    stateMatches (sweep g n s) (bsweep g n S) ∧
    bCost rad beta (bsweep g n S)≤bCost rad beta S := by
  induction n generalizing s S with
  | zero =>
    have hnil : s.live=[] := by
      cases h : s.live with
      | nil => rfl
      | cons p ps =>
        have hh := hlo p (by rw [h]; simp)
        omega
    exact ⟨hnil,rfl,hm,Rat.le_refl⟩
  | succ n ih =>
    have hs := sweepStep_sound g n d e rad beta s S hm
      (he n (by omega)) (hl n (by omega)) hr hb
    have hh := ih (sweepStep g n s) (bsweepStep g n S) hs.2.1
      (sweepStep_lower g n s hlo) (fun i hi => he i (by omega))
      (fun i hi => hl i (by omega))
    exact ⟨hh.1,hs.1.trans hh.2.1,hh.2.2.1,Rat.le_trans hh.2.2.2 hs.2.2⟩

theorem matches_nil_right (ys : BTerms) (h : Matches [] ys) : ys=[] := by
  cases h
  rfl

theorem ranked_contraction (g : RankedContract) (n : Nat) (d e rad beta : Nat → Rat)
    (roots : Terms) (hlo : below n roots)
    (he : ∀ i, i < n → d i=dot d (g.parents i)+e i)
    (hl : ∀ i, i < n → bBudget rad (g.balls i)+beta i≤rad i)
    (hr : ∀ j, 0≤rad j) (hb : ∀ j, 0≤beta j)
    (hres : ∀ i, -beta i≤e i ∧ e i≤beta i) :
    let s := sweep g n ⟨roots,[]⟩
    let S := bsweep g n ⟨pointBalls roots,[]⟩
    s.live=[] ∧ S.live=[] ∧
    dot d roots=dot e s.done ∧
    -bBudget beta S.done≤dot d roots ∧ dot d roots≤bBudget beta S.done ∧
    bBudget beta S.done≤budget rad roots := by
  dsimp only
  have hs := sweep_sound g n d e rad beta ⟨roots,[]⟩ ⟨pointBalls roots,[]⟩
    ⟨pointBalls_match roots,Matches.nil⟩ hlo he hl hr hb
  have hnil : (bsweep g n ⟨pointBalls roots,[]⟩).live=[] := by
    have h := hs.2.2.1.1
    rw [hs.1] at h
    exact matches_nil_right _ h
  have h1 := matches_budget beta _ _ hs.2.2.1.2 hb
  have h2 := weighted_budget e beta (sweep g n ⟨roots,[]⟩).done hres
  have hv := hs.2.1
  have hc := hs.2.2.2
  simp only [val,hs.1,dot] at hv
  simp only [bCost,hnil,bBudget,pointBalls_budget] at hc
  exact ⟨hs.1,hnil,by grind,by grind,by grind,by grind⟩

#print axioms ranked_contraction

theorem matched_below (n : Nat) (xs : Terms) (ys : BTerms)
    (hm : Matches xs ys) (hx : below n xs) : below n ys := by
  induction hm with
  | nil => simp [below]
  | cons i w A xs ys hw hm ih =>
    have hi := hx (i,w) (by simp)
    have ht : below n xs := by intro p hp; exact hx p (List.mem_cons_of_mem _ hp)
    intro p hp
    rcases List.mem_cons.mp hp with heq | hp
    · subst p
      exact hi
    · exact ih ht p hp

theorem bBudget_congr_below (n : Nat) (r s : Nat → Rat) (ys : BTerms)
    (h : below n ys) (he : ∀ i, i < n → r i=s i) :
    bBudget r ys=bBudget s ys := by
  induction ys with
  | nil => rfl
  | cons p ys ih =>
    obtain ⟨i,A⟩ := p
    have hi := h (i,A) (by simp)
    have ht : below n ys := by intro p hp; exact h p (List.mem_cons_of_mem _ hp)
    simp only [bBudget,he i hi,ih ht]

theorem matched_budget_nonneg (r : Nat → Rat) (xs : Terms) (ys : BTerms)
    (hm : Matches xs ys) (hr : ∀ i, 0≤r i) : 0≤bBudget r ys := by
  induction hm with
  | nil => simp [bBudget] <;> grind
  | cons i w A xs ys hw hm ih =>
    have hc : 0≤cap A := Rat.le_trans (mag_nonneg w) (encl_cap A w hw)
    exact Rat.add_nonneg (Rat.mul_nonneg hc (hr i)) ih

def forwardRad (g : RankedContract) (beta : Nat → Rat) : Nat → Nat → Rat
  | 0,_ => 0
  | n+1,i => if i=n then bBudget (forwardRad g beta n) (g.balls n)+beta n
    else forwardRad g beta n i

theorem forwardRad_nonneg (g : RankedContract) (beta : Nat → Rat)
    (hb : ∀ i, 0≤beta i) (n : Nat) : ∀ i, 0≤forwardRad g beta n i := by
  induction n with
  | zero => intro i; simp [forwardRad] <;> grind
  | succ n ih =>
    intro i
    by_cases h : i=n
    · subst i
      simp only [forwardRad,if_true]
      exact Rat.add_nonneg (matched_budget_nonneg _ _ _ (g.paired n) ih) (hb n)
    · simp only [forwardRad,if_neg h]
      exact ih i

theorem forwardRad_old (g : RankedContract) (beta : Nat → Rat) (n i : Nat)
    (hi : i < n) : forwardRad g beta (n+1) i=forwardRad g beta n i := by
  have hn : i≠n := by omega
  simp only [forwardRad,if_neg hn]

theorem forwardRad_local (g : RankedContract) (beta : Nat → Rat) (n : Nat) :
    ∀ i, i < n → bBudget (forwardRad g beta n) (g.balls i)+beta i=forwardRad g beta n i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    have hbelow := matched_below i _ _ (g.paired i) (g.lower i)
    have hcongr : bBudget (forwardRad g beta (n+1)) (g.balls i)=
        bBudget (forwardRad g beta n) (g.balls i) :=
      bBudget_congr_below i _ _ _ hbelow (fun j hj => forwardRad_old g beta n j (by omega))
    rw [hcongr]
    by_cases h : i=n
    · subst i
      simp only [forwardRad,if_true]
    · have hlt : i < n := by omega
      rw [forwardRad_old g beta n i hlt]
      exact ih i hlt

theorem ranked_contraction_computed (g : RankedContract) (n : Nat) (d e beta : Nat → Rat)
    (roots : Terms) (hlo : below n roots)
    (he : ∀ i, i < n → d i=dot d (g.parents i)+e i)
    (hb : ∀ j, 0≤beta j)
    (hres : ∀ i, -beta i≤e i ∧ e i≤beta i) :
    let s := sweep g n ⟨roots,[]⟩
    let S := bsweep g n ⟨pointBalls roots,[]⟩
    s.live=[] ∧ S.live=[] ∧
    dot d roots=dot e s.done ∧
    -bBudget beta S.done≤dot d roots ∧ dot d roots≤bBudget beta S.done ∧
    bBudget beta S.done≤budget (forwardRad g beta n) roots := by
  exact ranked_contraction g n d e (forwardRad g beta n) beta roots hlo he
    (fun i hi => by rw [forwardRad_local g beta n i hi] <;> exact Rat.le_refl)
    (forwardRad_nonneg g beta hb n) hb hres

#print axioms forwardRad_local
#print axioms ranked_contraction_computed

inductive ArithmeticGate where
  | input
  | add (j k : Nat)
  | sub (j k : Nat)
  | mul (j k : Nat)
  | cast (j : Nat)

def gateLower (i : Nat) : ArithmeticGate → Prop
  | .input => True
  | .add j k | .sub j k | .mul j k => j < i ∧ k < i
  | .cast j => j < i

def gateValue (v : Nat → Rat) (input : Rat) : ArithmeticGate → Rat
  | .input => input
  | .add j k => v j+v k
  | .sub j k => v j-v k
  | .mul j k => v j*v k
  | .cast j => v j

def gateParents (x X : Nat → Rat) : ArithmeticGate → Terms
  | .input => []
  | .add j k => [(j,1),(k,1)]
  | .sub j k => [(j,1),(k,-1)]
  | .mul j k => [(j,(X k+x k)/2),(k,(X j+x j)/2)]
  | .cast j => [(j,1)]

def gateBalls (I F : Nat → Ball) : ArithmeticGate → BTerms
  | .input => []
  | .add j k => [(j,pt 1),(k,pt 1)]
  | .sub j k => [(j,pt 1),(k,pt (-1))]
  | .mul j k => [(j,half (badd (F k) (I k))),(k,half (badd (F j) (I j)))]
  | .cast j => [(j,pt 1)]

theorem gate_parents_lower (x X : Nat → Rat) (i : Nat) (a : ArithmeticGate)
    (h : gateLower i a) : below i (gateParents x X a) := by
  cases a <;> simp [gateLower,gateParents,below] at * <;> omega

theorem gate_matches (x X : Nat → Rat) (I F : Nat → Ball) (a : ArithmeticGate)
    (hi : ∀ i, encl (I i) (x i)) (hf : ∀ i, encl (F i) (X i)) :
    Matches (gateParents x X a) (gateBalls I F a) := by
  cases a with
  | input => exact Matches.nil
  | add j k => exact Matches.cons j 1 _ _ _ (pt_encl 1) (Matches.cons k 1 _ _ _ (pt_encl 1) Matches.nil)
  | sub j k => exact Matches.cons j 1 _ _ _ (pt_encl 1) (Matches.cons k (-1) _ _ _ (pt_encl (-1)) Matches.nil)
  | cast j => exact Matches.cons j 1 _ _ _ (pt_encl 1) Matches.nil
  | mul j k =>
    exact Matches.cons j _ _ _ _ (midpoint_encl _ _ _ _ (hf k) (hi k))
      (Matches.cons k _ _ _ _ (midpoint_encl _ _ _ _ (hf j) (hi j)) Matches.nil)

def arithmeticResidual (g : Nat → ArithmeticGate) (x X : Nat → Rat) (i : Nat) :=
  X i - gateValue X (x i) (g i)

theorem gate_local_eq (g : Nat → ArithmeticGate) (x X : Nat → Rat) (i : Nat)
    (hi : x i=gateValue x (x i) (g i)) :
    X i-x i=dot (fun j => X j-x j) (gateParents x X (g i)) + arithmeticResidual g x X i := by
  unfold arithmeticResidual
  cases h : g i with
  | input => simp [gateParents,gateValue,dot] <;> grind
  | add j k => simp [gateParents,gateValue,dot] at * <;> grind
  | sub j k => simp [gateParents,gateValue,dot] at * <;> grind
  | cast j => simp [gateParents,gateValue,dot] at * <;> grind
  | mul j k => simp [gateParents,gateValue,dot] at * <;> grind

def arithmeticContract (g : Nat → ArithmeticGate) (x X : Nat → Rat) (I F : Nat → Ball)
    (hl : ∀ i, gateLower i (g i))
    (hi : ∀ i, encl (I i) (x i)) (hf : ∀ i, encl (F i) (X i)) : RankedContract :=
  ⟨fun i => gateParents x X (g i),fun i => gateBalls I F (g i),
    fun i => gate_parents_lower x X i (g i) (hl i),
    fun i => gate_matches x X I F (g i) hi hf⟩

theorem arithmetic_contraction (g : Nat → ArithmeticGate) (n : Nat)
    (x X beta : Nat → Rat) (I F : Nat → Ball) (roots : Terms)
    (hl : ∀ i, gateLower i (g i))
    (hi : ∀ i, encl (I i) (x i)) (hf : ∀ i, encl (F i) (X i))
    (hideal : ∀ i, i < n → x i=gateValue x (x i) (g i))
    (hlo : below n roots) (hb : ∀ i, 0≤beta i)
    (hres : ∀ i, -beta i≤arithmeticResidual g x X i ∧ arithmeticResidual g x X i≤beta i) :
    let G := arithmeticContract g x X I F hl hi hf
    let d := fun j => X j-x j
    let e := arithmeticResidual g x X
    let s := sweep G n ⟨roots,[]⟩
    let S := bsweep G n ⟨pointBalls roots,[]⟩
    s.live=[] ∧ S.live=[] ∧
    dot d roots=dot e s.done ∧
    -bBudget beta S.done≤dot d roots ∧ dot d roots≤bBudget beta S.done ∧
    bBudget beta S.done≤budget (forwardRad G beta n) roots := by
  exact ranked_contraction_computed (arithmeticContract g x X I F hl hi hf) n
    (fun j => X j-x j) (arithmeticResidual g x X) beta roots hlo
    (fun i hi => gate_local_eq g x X i (hideal i hi)) hb hres

#print axioms gate_local_eq
#print axioms arithmetic_contraction

def bneg (A : Ball) : Ball := ⟨-A.c,A.r⟩
theorem encl_neg (A : Ball) (x : Rat) (h : encl A x) : encl (bneg A) (-x) := by
  have he : -x - -A.c = -(x-A.c) := by grind
  simp only [encl,bneg] at *
  rw [he]
  have hn : mag (-(x-A.c))=mag (x-A.c) := by unfold mag; split <;> split <;> grind
  rw [hn]
  exact h

def evalBall (v : Nat → Ball) (input : Ball) : ArithmeticGate → Ball
  | .input => input
  | .add j k => badd (v j) (v k)
  | .sub j k => badd (v j) (bneg (v k))
  | .mul j k => bmul (v j) (v k)
  | .cast j => v j

theorem evalBall_sound (v : Nat → Ball) (x : Nat → Rat) (i : Nat)
    (a : ArithmeticGate) (B : Ball) (b : Rat)
    (h : gateLower i a) (hv : ∀ j, j < i → encl (v j) (x j))
    (hb : a = .input → encl B b) : encl (evalBall v B a) (gateValue x b a) := by
  cases a with
  | input => exact hb rfl
  | add j k => exact encl_add _ _ _ _ (hv j h.1) (hv k h.2)
  | sub j k =>
    have hh := encl_add _ _ _ _ (hv j h.1) (encl_neg _ _ (hv k h.2))
    have he : x j-x k=x j+(-x k) := by grind
    simp only [evalBall,gateValue,he]
    exact hh
  | mul j k => exact encl_mul _ _ _ _ (hv j h.1) (hv k h.2)
  | cast j => exact hv j h

-- Inputs describe the exact ideal input domain, not the realized rounded input.
-- Local input conversion is included in beta, just as for every other gate.
def enclose (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (beta : Nat → Rat) : Nat → Nat → Ball
  | 0,_ => ⟨0,0⟩
  | n+1,i => if i=n then
      let A := evalBall (enclose g inputs beta n) (inputs n) (g n)
      ⟨A.c,A.r+beta n⟩
    else enclose g inputs beta n i

theorem enclose_sound (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (beta x X : Nat → Rat) (n : Nat)
    (hl : ∀ i, gateLower i (g i))
    (hi : ∀ i, i < n → g i = .input → encl (inputs i) (x i))
    (he : ∀ i, i < n → mag (X i-gateValue X (x i) (g i))≤beta i) :
    ∀ i, i < n → encl (enclose g inputs beta n i) (X i) := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hit
    have hh := ih (fun j hj => hi j (by omega)) (fun j hj => he j (by omega))
    by_cases h : i=n
    · subst i
      have ha := evalBall_sound (enclose g inputs beta n) X n (g n)
        (inputs n) (x n) (hl n) hh (hi n (by omega))
      have hc := encl_inflate _ _ _ _ ha (he n (by omega))
      have eq : gateValue X (x n) (g n)+(X n-gateValue X (x n) (g n))=X n := by grind
      rw [eq] at hc
      simpa only [enclose,if_true] using hc
    · have hlt : i < n := by omega
      simpa only [enclose,if_neg h] using hh i hlt

#print axioms enclose_sound

def roundedEnclose (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (u eta : Nat → Rat) : Nat → Nat → Ball × Rat
  | 0,_ => (⟨0,0⟩,0)
  | n+1,i => if i=n then
      let A := evalBall (fun j => (roundedEnclose g inputs u eta n j).1) (inputs n) (g n)
      let b := u n*cap A+eta n
      (⟨A.c,A.r+b⟩,b)
    else roundedEnclose g inputs u eta n i

theorem roundedEnclose_sound (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (u eta x X : Nat → Rat) (n : Nat)
    (hl : ∀ i, gateLower i (g i))
    (hi : ∀ i, i < n → g i = .input → encl (inputs i) (x i))
    (hu : ∀ i, 0≤u i) (heta : ∀ i, 0≤eta i)
    (he : ∀ i, i < n → mag (arithmeticResidual g x X i) ≤
      u i*mag (gateValue X (x i) (g i))+eta i) :
    ∀ i, i < n →
      encl (roundedEnclose g inputs u eta n i).1 (X i) ∧
      0≤(roundedEnclose g inputs u eta n i).2 ∧
      mag (arithmeticResidual g x X i)≤(roundedEnclose g inputs u eta n i).2 := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hit
    have hh := ih (fun j hj => hi j (by omega)) (fun j hj => he j (by omega))
    by_cases h : i=n
    · subst i
      let A := evalBall (fun j => (roundedEnclose g inputs u eta n j).1) (inputs n) (g n)
      let b := u n*cap A+eta n
      have ha : encl A (gateValue X (x n) (g n)) :=
        evalBall_sound _ X n (g n) (inputs n) (x n) (hl n) (fun j hj => (hh j hj).1) (hi n (by omega))
      have hc := encl_cap _ _ ha
      have hm := Rat.mul_le_mul_of_nonneg_left hc (hu n)
      have hr : mag (arithmeticResidual g x X n)≤b := by
        have h := he n (by omega)
        dsimp [b]
        grind
      have hn : 0≤b := Rat.le_trans (mag_nonneg _) hr
      have hball := encl_inflate _ _ _ _ ha hr
      have eq : gateValue X (x n) (g n)+arithmeticResidual g x X n=X n := by
        unfold arithmeticResidual
        grind
      rw [eq] at hball
      simpa only [roundedEnclose,if_true] using And.intro hball (And.intro hn hr)
    · have hlt : i < n := by omega
      simpa only [roundedEnclose,if_neg h] using hh i hlt

#print axioms roundedEnclose_sound

-- Prefix-only contract: unused off-prefix nodes are empty, rather than
-- requiring enclosures of arbitrary off-prefix semantic values.
def prefixContract (g : Nat → ArithmeticGate) (n : Nat)
    (x X : Nat → Rat) (I F : Nat → Ball)
    (hl : ∀ i, gateLower i (g i))
    (hi : ∀ i, i < n → encl (I i) (x i))
    (hf : ∀ i, i < n → encl (F i) (X i)) : RankedContract where
  parents i := if i < n then gateParents x X (g i) else []
  balls i := if i < n then gateBalls I F (g i) else []
  lower i := by
    by_cases h : i < n
    · simp only [if_pos h]
      exact gate_parents_lower x X i (g i) (hl i)
    · simp [if_neg h,below]
  paired i := by
    by_cases h : i < n
    · simp only [if_pos h]
      cases he : g i with
      | input => exact Matches.nil
      | add j k => exact Matches.cons j 1 _ _ _ (pt_encl 1) (Matches.cons k 1 _ _ _ (pt_encl 1) Matches.nil)
      | sub j k => exact Matches.cons j 1 _ _ _ (pt_encl 1) (Matches.cons k (-1) _ _ _ (pt_encl (-1)) Matches.nil)
      | cast j => exact Matches.cons j 1 _ _ _ (pt_encl 1) Matches.nil
      | mul j k =>
        have hh := hl i
        rw [he] at hh
        have hj : j < i := hh.1
        have hk : k < i := hh.2
        exact Matches.cons j _ _ _ _ (midpoint_encl _ _ _ _ (hf k (by omega)) (hi k (by omega)))
          (Matches.cons k _ _ _ _ (midpoint_encl _ _ _ _ (hf j (by omega)) (hi j (by omega))) Matches.nil)
    · simp only [if_neg h]
      exact Matches.nil

theorem computed_enclosure_contraction (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (u eta x X : Nat → Rat) (n : Nat) (roots : Terms)
    (hl : ∀ i, gateLower i (g i))
    (hin : ∀ i, i < n → g i = .input → encl (inputs i) (x i))
    (hideal : ∀ i, i < n → x i=gateValue x (x i) (g i))
    (hu : ∀ i, 0≤u i) (heta : ∀ i, 0≤eta i)
    (he : ∀ i, i < n → mag (arithmeticResidual g x X i) ≤
      u i*mag (gateValue X (x i) (g i))+eta i)
    (hlo : below n roots) :
    let I := enclose g inputs (fun _ => 0) n
    let F := fun i => (roundedEnclose g inputs u eta n i).1
    let beta := fun i => if i < n then (roundedEnclose g inputs u eta n i).2 else 0
    ∃ G : RankedContract,
      (∀ i, i < n → G.balls i=gateBalls I F (g i)) ∧
      let S := bsweep G n ⟨pointBalls roots,[]⟩
      S.live=[] ∧
      -bBudget beta S.done ≤ dot (fun j => X j-x j) roots ∧
      dot (fun j => X j-x j) roots ≤ bBudget beta S.done ∧
      bBudget beta S.done ≤ budget (forwardRad G beta n) roots := by
  dsimp only
  let I := enclose g inputs (fun _ => 0) n
  let F := fun i => (roundedEnclose g inputs u eta n i).1
  let beta := fun i => if i < n then (roundedEnclose g inputs u eta n i).2 else 0
  have hi : ∀ i, i < n → encl (I i) (x i) := by
    apply enclose_sound g inputs (fun _ => 0) x x n hl hin
    intro i hi
    rw [←hideal i hi]
    simp [mag] <;> grind
  have hf := roundedEnclose_sound g inputs u eta x X n hl hin hu heta he
  let G := prefixContract g n x X I F hl hi (fun i hi => (hf i hi).1)
  have hb : ∀ i, 0≤beta i := by
    intro i
    by_cases h : i < n
    · simpa only [beta,if_pos h] using (hf i h).2.1
    · simp [beta,h] <;> grind
  let e := fun i => if i < n then arithmeticResidual g x X i else 0
  have hr : ∀ i, -beta i≤e i ∧ e i≤beta i := by
    intro i
    by_cases h : i < n
    · have hmag := (hf i h).2.2
      simp only [beta,e,if_pos h]
      unfold mag at hmag
      split at hmag <;> grind
    · simp [beta,e,h] <;> grind
  have hlocal : ∀ i, i < n → X i-x i=dot (fun j => X j-x j) (G.parents i)+e i := by
    intro i h
    simpa only [G,prefixContract,e,if_pos h] using gate_local_eq g x X i (hideal i h)
  have hh := ranked_contraction_computed G n (fun j => X j-x j) e beta roots hlo hlocal hb hr
  refine ⟨G,?_,hh.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2⟩
  intro i h
  simp only [G,prefixContract,if_pos h]
  rfl

#print axioms computed_enclosure_contraction

-- The executable analyzer does not take x, X or any proof witness.
def reverseBalls (parents : Nat → BTerms) : Nat → BState → BState
  | 0,s => s
  | n+1,s =>
    let (A,rest) := takeB n s.live
    reverseBalls parents n ⟨bInject A (parents n) rest,bInsert n A s.done⟩
def independentRad (parents : Nat → BTerms) (beta : Nat → Rat) : Nat → Nat → Rat
  | 0,_ => 0
  | n+1,i => if i=n then bBudget (independentRad parents beta n) (parents n)+beta n
    else independentRad parents beta n i
theorem reverseBalls_eq (G : RankedContract) (n : Nat) (s : BState) :
    reverseBalls G.balls n s=bsweep G n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [reverseBalls,bsweep,bsweepStep,ih]
theorem independentRad_eq (G : RankedContract) (beta : Nat → Rat) (n i : Nat) :
    independentRad G.balls beta n i=forwardRad G beta n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have hh : independentRad G.balls beta n=forwardRad G beta n := funext ih
    simp only [independentRad,forwardRad,hh]

def computedParents (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (u eta : Nat → Rat) (n : Nat) (i : Nat) : BTerms :=
  if i < n then gateBalls (enclose g inputs (fun _ => 0) n)
    (fun j => (roundedEnclose g inputs u eta n j).1) (g i) else []

def computedBeta (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (u eta : Nat → Rat) (n : Nat) (i : Nat) : Rat :=
  if i < n then (roundedEnclose g inputs u eta n i).2 else 0

def analyze (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (u eta : Nat → Rat) (n : Nat) (roots : Terms) : Rat × Rat :=
  let parents := computedParents g inputs u eta n
  let beta := computedBeta g inputs u eta n
  let S := reverseBalls parents n ⟨pointBalls roots,[]⟩
  (bBudget beta S.done,budget (independentRad parents beta n) roots)

theorem analyze_sound (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (u eta x X : Nat → Rat) (n : Nat) (roots : Terms)
    (hl : ∀ i, gateLower i (g i))
    (hin : ∀ i, i < n → g i = .input → encl (inputs i) (x i))
    (hideal : ∀ i, i < n → x i=gateValue x (x i) (g i))
    (hu : ∀ i, 0≤u i) (heta : ∀ i, 0≤eta i)
    (he : ∀ i, i < n → mag (arithmeticResidual g x X i) ≤
      u i*mag (gateValue X (x i) (g i))+eta i)
    (hlo : below n roots) :
    -(analyze g inputs u eta n roots).1 ≤ dot (fun j => X j-x j) roots ∧
    dot (fun j => X j-x j) roots ≤ (analyze g inputs u eta n roots).1 ∧
    (analyze g inputs u eta n roots).1 ≤ (analyze g inputs u eta n roots).2 := by
  let I := enclose g inputs (fun _ => 0) n
  let F := fun i => (roundedEnclose g inputs u eta n i).1
  let beta := computedBeta g inputs u eta n
  have hi : ∀ i, i < n → encl (I i) (x i) := by
    apply enclose_sound g inputs (fun _ => 0) x x n hl hin
    intro i hi
    rw [←hideal i hi]
    simp [mag] <;> grind
  have hf := roundedEnclose_sound g inputs u eta x X n hl hin hu heta he
  let G := prefixContract g n x X I F hl hi (fun i hi => (hf i hi).1)
  have hp : computedParents g inputs u eta n=G.balls := rfl
  have hb : ∀ i, 0≤beta i := by
    intro i
    by_cases h : i < n
    · simpa only [beta,computedBeta,if_pos h] using (hf i h).2.1
    · simp [beta,computedBeta,h] <;> grind
  let e := fun i => if i < n then arithmeticResidual g x X i else 0
  have hr : ∀ i, -beta i≤e i ∧ e i≤beta i := by
    intro i
    by_cases h : i < n
    · have hmag := (hf i h).2.2
      simp only [beta,computedBeta,e,if_pos h]
      unfold mag at hmag
      split at hmag <;> grind
    · simp [beta,computedBeta,e,h] <;> grind
  have hlocal : ∀ i, i < n → X i-x i=dot (fun j => X j-x j) (G.parents i)+e i := by
    intro i h
    simpa only [G,prefixContract,e,if_pos h] using gate_local_eq g x X i (hideal i h)
  have hh := ranked_contraction_computed G n (fun j => X j-x j) e beta roots hlo hlocal hb hr
  have hrad : independentRad G.balls beta n=forwardRad G beta n := funext (independentRad_eq G beta n)
  simp only [analyze,hp,← show beta=computedBeta g inputs u eta n from rfl,reverseBalls_eq,hrad]
  exact ⟨hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2⟩

#print axioms analyze_sound

def preBall (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (u eta : Nat → Rat) (i : Nat) : Ball :=
  evalBall (fun j => (roundedEnclose g inputs u eta i j).1) (inputs i) (g i)

def rangeCheck (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (u eta limit : Nat → Rat) : Nat → Bool
  | 0 => true
  | i+1 => rangeCheck g inputs u eta limit i &&
      decide (cap (preBall g inputs u eta i) ≤ limit i)

-- Local machine interface: given finite predecessors and a conservative
-- pre-round range bound, establish finite output and a numeric error contract.
-- This interface still needs an IEEE implementation proof.
theorem guardedEnclose_sound (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (u eta limit x X : Nat → Rat) (finite : Nat → Prop) (n : Nat)
    (hl : ∀ i, gateLower i (g i))
    (hin : ∀ i, i < n → g i = .input → encl (inputs i) (x i))
    (hu : ∀ i, 0≤u i)
    (hstep : ∀ i, i < n → (∀ j, j < i → finite j) →
      mag (gateValue X (x i) (g i)) ≤ limit i →
      finite i ∧ mag (arithmeticResidual g x X i) ≤
        u i*mag (gateValue X (x i) (g i))+eta i)
    (hcheck : rangeCheck g inputs u eta limit n=true) :
    ∀ i, i < n → finite i ∧
      encl (roundedEnclose g inputs u eta n i).1 (X i) ∧
      mag (arithmeticResidual g x X i) ≤
        u i*mag (gateValue X (x i) (g i))+eta i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have hc : rangeCheck g inputs u eta limit n=true ∧
        decide (cap (preBall g inputs u eta n)≤limit n)=true := by
      simp only [rangeCheck, Bool.and_eq_true] at hcheck
      exact hcheck
    have hg : cap (preBall g inputs u eta n)≤limit n := of_decide_eq_true hc.2
    have hh := ih (fun j hj => hin j (by omega)) (fun j hj => hstep j (by omega)) hc.1
    intro i hi
    by_cases h : i=n
    · subst i
      let A := preBall g inputs u eta n
      have ha : encl A (gateValue X (x n) (g n)) :=
        evalBall_sound _ X n (g n) (inputs n) (x n) (hl n)
          (fun j hj => (hh j hj).2.1) (hin n (by omega))
      have hcap := encl_cap _ _ ha
      have hlim : mag (gateValue X (x n) (g n))≤limit n :=
        Rat.le_trans hcap hg
      have hf := hstep n (by omega) (fun j hj => (hh j hj).1) hlim
      have hm := Rat.mul_le_mul_of_nonneg_left hcap (hu n)
      have hr : mag (arithmeticResidual g x X n)≤u n*cap A+eta n := by
        have h := hf.2
        grind
      have hball := encl_inflate _ _ _ _ ha hr
      have eq : gateValue X (x n) (g n)+arithmeticResidual g x X n=X n := by
        unfold arithmeticResidual
        grind
      rw [eq] at hball
      exact ⟨hf.1,by simpa only [roundedEnclose,if_true,preBall,A] using hball,hf.2⟩
    · have hlt : i < n := by omega
      simpa only [roundedEnclose,if_neg h] using hh i hlt

def guardedAnalyze (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (u eta limit : Nat → Rat) (n : Nat) (roots : Terms) : Option (Rat × Rat) :=
  if rangeCheck g inputs u eta limit n then some (analyze g inputs u eta n roots) else none

theorem guardedAnalyze_sound (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (u eta limit x X : Nat → Rat) (finite : Nat → Prop) (n : Nat) (roots : Terms)
    (hl : ∀ i, gateLower i (g i))
    (hin : ∀ i, i < n → g i = .input → encl (inputs i) (x i))
    (hideal : ∀ i, i < n → x i=gateValue x (x i) (g i))
    (hu : ∀ i, 0≤u i) (heta : ∀ i, 0≤eta i)
    (hstep : ∀ i, i < n → (∀ j, j < i → finite j) →
      mag (gateValue X (x i) (g i)) ≤ limit i →
      finite i ∧ mag (arithmeticResidual g x X i) ≤
        u i*mag (gateValue X (x i) (g i))+eta i)
    (hlo : below n roots) (B C : Rat)
    (h : guardedAnalyze g inputs u eta limit n roots=some (B,C)) :
    (∀ i, i < n → finite i) ∧
      -B ≤ dot (fun j => X j-x j) roots ∧
      dot (fun j => X j-x j) roots ≤ B ∧ B≤C := by
  unfold guardedAnalyze at h
  split at h
  next hc =>
    have hh := guardedEnclose_sound g inputs u eta limit x X finite n hl hin hu hstep hc
    have hs := analyze_sound g inputs u eta x X n roots hl hin hideal hu heta
      (fun i hi => (hh i hi).2.2) hlo
    have heq : analyze g inputs u eta n roots=(B,C) := Option.some.inj h
    rw [heq] at hs
    exact ⟨fun i hi => (hh i hi).1,hs⟩
  next hc => contradiction

#print axioms guardedEnclose_sound
#print axioms guardedAnalyze_sound
end Pilot241Dag

-- Pilot 11 candidate. The prefix is byte-preserved from b840f1e.
-- This is homogeneous IEEE nearest-even Model semantics; cast denotes
-- an exact word alias, not a conversion between formats.
namespace Pilot241IEEE
open Pilot241Dag
open FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model

def decodeQ {fmt : FloatFormat} (a : Model fmt) : Rat :=
  (toRat? a).getD 0

def unitQ (fmt : FloatFormat) : Rat := (2 : Rat)^(-((fmt.fracWidth : Int)+1))
def underQ (fmt : FloatFormat) : Rat := (2 : Rat)^(fmt.minSubnormalExponent-1)
def maxQ (fmt : FloatFormat) : Rat := decodeQ (posMaxFinite fmt)

theorem mag_abs (q : Rat) : mag q = |q| := by
  by_cases h : 0 ≤ q
  · simp [mag,h,abs_of_nonneg h]
  · simp [mag,h,abs_of_neg (lt_of_not_ge h)]

theorem decode_real {fmt : FloatFormat} (a : Model fmt) :
    (decodeQ a : ℝ) = toReal a := cast_toRat_eq_toReal a

theorem unit_real (fmt : FloatFormat) :
    (unitQ fmt : ℝ) = unitRoundoffAt fmt := by
  rw [unitRoundoffAt_eq, unitQ, Rat.cast_zpow] <;> norm_num

theorem under_real (fmt : FloatFormat) :
    (underQ fmt : ℝ) = underflowErrorAt fmt := by
  rw [underflowErrorAt_eq, underQ, Rat.cast_zpow] <;> norm_num

theorem unit_nonneg (fmt : FloatFormat) : 0 ≤ unitQ fmt := by
  have h : (0 : ℝ) ≤ (unitQ fmt : ℝ) := by
    rw [unit_real]
    exact (unitRoundoffAt_pos fmt).le
  exact_mod_cast h

theorem under_nonneg (fmt : FloatFormat) : 0 ≤ underQ fmt := by
  have h : (0 : ℝ) ≤ (underQ fmt : ℝ) := by
    rw [under_real]
    exact (underflowErrorAt_pos fmt).le
  exact_mod_cast h

theorem range_real (fmt : FloatFormat) (q : Rat) (h : |q| ≤ maxQ fmt) :
    |(q : ℝ)| ≤ toReal (posMaxFinite fmt) := by
  rw [← decode_real (posMaxFinite fmt)]
  exact_mod_cast h

theorem literal_contract {fmt : FloatFormat} (q : Rat)
    (hf : fmt.isIEEE = true) (hr : |q| ≤ maxQ fmt) :
    isFinite (ofRat fmt q) = true ∧
      |decodeQ (ofRat fmt q)-q| ≤ unitQ fmt*|q|+underQ fmt := by
  have hfinite := isFinite_ofRat q hf (range_real fmt q hr)
  have he := abs_roundAt_sub_le_unitRoundoffAt fmt (q : ℝ)
  rw [← toReal_ofRat_eq_roundAt q hf hfinite,
      ← decode_real (ofRat fmt q), ← unit_real fmt, ← under_real fmt] at he
  exact ⟨hfinite, by exact_mod_cast he⟩

theorem add_contract {fmt : FloatFormat} (a b : Model fmt)
    (hf : fmt.isIEEE = true) (ha : isFinite a = true) (hb : isFinite b = true)
    (hr : |decodeQ a+decodeQ b| ≤ maxQ fmt) :
    isFinite (add a b) = true ∧
      |decodeQ (add a b)-(decodeQ a+decodeQ b)| ≤ unitQ fmt*|decodeQ a+decodeQ b| := by
  have hreal := range_real fmt _ hr
  rw [Rat.cast_add, decode_real a, decode_real b] at hreal
  have hout := isFinite_add_of_abs_toReal_add_le_posMaxFinite a b hf ha hb hreal
  have he := abs_toReal_add_sub_le_unitRoundoffAt a b hf hout
  rw [← decode_real (add a b), ← decode_real a, ← decode_real b, ← unit_real fmt] at he
  exact ⟨hout, by exact_mod_cast he⟩

theorem sub_contract {fmt : FloatFormat} (a b : Model fmt)
    (hf : fmt.isIEEE = true) (ha : isFinite a = true) (hb : isFinite b = true)
    (hr : |decodeQ a-decodeQ b| ≤ maxQ fmt) :
    isFinite (sub a b) = true ∧
      |decodeQ (sub a b)-(decodeQ a-decodeQ b)| ≤ unitQ fmt*|decodeQ a-decodeQ b| := by
  have hreal := range_real fmt _ hr
  rw [Rat.cast_sub, decode_real a, decode_real b] at hreal
  have hout := isFinite_sub_of_abs_toReal_sub_le_posMaxFinite a b hf ha hb hreal
  have he := abs_toReal_sub_sub_le_unitRoundoffAt a b hf hout
  rw [← decode_real (sub a b), ← decode_real a, ← decode_real b, ← unit_real fmt] at he
  exact ⟨hout, by exact_mod_cast he⟩

theorem mul_contract {fmt : FloatFormat} (a b : Model fmt)
    (hf : fmt.isIEEE = true) (ha : isFinite a = true) (hb : isFinite b = true)
    (hr : |decodeQ a*decodeQ b| ≤ maxQ fmt) :
    isFinite (mul a b) = true ∧
      |decodeQ (mul a b)-decodeQ a*decodeQ b| ≤
        unitQ fmt*|decodeQ a*decodeQ b|+underQ fmt := by
  have hreal := range_real fmt _ hr
  rw [Rat.cast_mul, decode_real a, decode_real b, abs_mul] at hreal
  have hout := isFinite_mul_of_abs_mul_le_posMaxFinite a b hf ha hb hreal
  have he := abs_roundAt_sub_le_unitRoundoffAt fmt (toReal a*toReal b)
  rw [← toReal_mul_eq_roundAt a b hf hout, ← decode_real (mul a b),
      ← decode_real a, ← decode_real b, ← unit_real fmt, ← under_real fmt] at he
  exact ⟨hout, by exact_mod_cast he⟩

def etaAt (fmt : FloatFormat) (g : Nat → ArithmeticGate) (i : Nat) : Rat :=
  match g i with
  | .input | .mul _ _ => underQ fmt
  | _ => 0

def wordStep (fmt : FloatFormat) (w : Nat → Model fmt) (q : Rat) :
    ArithmeticGate → Model fmt
  | .input => ofRat fmt q
  | .add j k => add (w j) (w k)
  | .sub j k => sub (w j) (w k)
  | .mul j k => mul (w j) (w k)
  | .cast j => w j

theorem word_contract (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (x : Nat → Rat) (w : Nat → Model fmt) (i : Nat)
    (hf : fmt.isIEEE = true) (hl : gateLower i (g i))
    (hw : w i = wordStep fmt w (x i) (g i))
    (hp : ∀ j, j < i → isFinite (w j) = true)
    (hr : mag (gateValue (fun j => decodeQ (w j)) (x i) (g i)) ≤ maxQ fmt) :
    isFinite (w i) = true ∧
      mag (arithmeticResidual g x (fun j => decodeQ (w j)) i) ≤
        unitQ fmt*mag (gateValue (fun j => decodeQ (w j)) (x i) (g i)) + etaAt fmt g i := by
  rw [mag_abs] at hr
  cases hg : g i with
  | input =>
    have hword : w i = ofRat fmt (x i) := by simpa [hg,wordStep] using hw
    have h := literal_contract (x i) hf (by simpa [hg,gateValue] using hr)
    exact ⟨by rw [hword]; exact h.1,
      by simpa [arithmeticResidual,hg,gateValue,etaAt,hword,mag_abs] using h.2⟩
  | add j k =>
    have hlow : j < i ∧ k < i := by simpa [hg,gateLower] using hl
    have hword : w i = add (w j) (w k) := by simpa [hg,wordStep] using hw
    have h := add_contract (w j) (w k) hf (hp j hlow.1) (hp k hlow.2)
      (by simpa [hg,gateValue] using hr)
    exact ⟨by rw [hword]; exact h.1,
      by simpa [arithmeticResidual,hg,gateValue,etaAt,hword,mag_abs] using h.2⟩
  | sub j k =>
    have hlow : j < i ∧ k < i := by simpa [hg,gateLower] using hl
    have hword : w i = sub (w j) (w k) := by simpa [hg,wordStep] using hw
    have h := sub_contract (w j) (w k) hf (hp j hlow.1) (hp k hlow.2)
      (by simpa [hg,gateValue] using hr)
    exact ⟨by rw [hword]; exact h.1,
      by simpa [arithmeticResidual,hg,gateValue,etaAt,hword,mag_abs] using h.2⟩
  | mul j k =>
    have hlow : j < i ∧ k < i := by simpa [hg,gateLower] using hl
    have hword : w i = mul (w j) (w k) := by simpa [hg,wordStep] using hw
    have h := mul_contract (w j) (w k) hf (hp j hlow.1) (hp k hlow.2)
      (by simpa [hg,gateValue] using hr)
    exact ⟨by rw [hword]; exact h.1,
      by simpa [arithmeticResidual,hg,gateValue,etaAt,hword,mag_abs] using h.2⟩
  | cast j =>
    have hlow : j < i := by simpa [hg,gateLower] using hl
    have hword : w i = w j := by simpa [hg,wordStep] using hw
    exact ⟨by rw [hword]; exact hp j hlow, by
      simpa [arithmeticResidual,hg,gateValue,etaAt,hword,mag_abs] using
        (mul_nonneg (unit_nonneg fmt) (abs_nonneg (decodeQ (w j))))⟩

-- A successful range guard proves finite Model evaluation and the exact
-- rational signed error bound, without assuming the local error model.
theorem guarded_ieee_sound (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (x : Nat → Rat) (w : Nat → Model fmt)
    (n : Nat) (roots : Terms) (hf : fmt.isIEEE = true)
    (hl : ∀ i, gateLower i (g i))
    (hin : ∀ i, i < n → g i = .input → encl (inputs i) (x i))
    (hideal : ∀ i, i < n → x i=gateValue x (x i) (g i))
    (hw : ∀ i, i < n → w i=wordStep fmt w (x i) (g i))
    (hlo : below n roots) (B C : Rat)
    (h : guardedAnalyze g inputs (fun _ => unitQ fmt) (etaAt fmt g)
      (fun _ => maxQ fmt) n roots=some (B,C)) :
    (∀ i, i < n → isFinite (w i)=true) ∧
      -B ≤ dot (fun j => decodeQ (w j)-x j) roots ∧
      dot (fun j => decodeQ (w j)-x j) roots ≤ B ∧ B≤C := by
  apply guardedAnalyze_sound g inputs (fun _ => unitQ fmt) (etaAt fmt g)
    (fun _ => maxQ fmt) x (fun j => decodeQ (w j))
    (fun i => isFinite (w i)=true) n roots hl hin hideal
    (fun _ => unit_nonneg fmt) _ _ hlo B C h
  · intro i
    unfold etaAt
    cases g i <;> simp [under_nonneg]
  · intro i hi hp hr
    exact word_contract fmt g x w i hf (hl i) (hw i hi) hp hr

#print axioms literal_contract
#print axioms add_contract
#print axioms sub_contract
#print axioms mul_contract
#print axioms word_contract
#print axioms guarded_ieee_sound
end Pilot241IEEE

namespace Pilot241Dag
-- Generic finite prefix evaluator, independent of the scalar carrier.
def evalPrefix {α : Type} (zero : α) (step : (Nat → α) → Nat → α) :
    Nat → Nat → α
  | 0,_ => zero
  | n+1,i => if i=n then step (evalPrefix zero step n) n
    else evalPrefix zero step n i

theorem evalPrefix_old {α : Type} (zero : α)
    (step : (Nat → α) → Nat → α) (n i : Nat) (hi : i < n) :
    evalPrefix zero step (n+1) i=evalPrefix zero step n i := by
  have hn : i≠n := by omega
  simp only [evalPrefix,if_neg hn]

theorem evalPrefix_local {α : Type} (zero : α)
    (step : (Nat → α) → Nat → α)
    (hstep : ∀ i (v w : Nat → α), (∀ j, j < i → v j=w j) → step v i=step w i)
    (n : Nat) :
    ∀ i, i < n → evalPrefix zero step n i=step (evalPrefix zero step n) i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    have hc : step (evalPrefix zero step n) i=step (evalPrefix zero step (n+1)) i :=
      hstep i _ _ (fun j hj => (evalPrefix_old zero step n j (by omega)).symm)
    by_cases h : i=n
    · subst i
      simpa only [evalPrefix,if_true] using hc
    · have hlt : i < n := by omega
      rw [evalPrefix_old zero step n i hlt, ih i hlt, hc]

theorem gateValue_local (g : Nat → ArithmeticGate) (q : Nat → Rat)
    (hl : ∀ i, gateLower i (g i)) (i : Nat)
    (v w : Nat → Rat) (h : ∀ j, j < i → v j=w j) :
    gateValue v (q i) (g i)=gateValue w (q i) (g i) := by
  have hh := hl i
  cases hg : g i with
  | input => rfl
  | add j k =>
    rw [hg] at hh
    simp only [gateValue,h j hh.1,h k hh.2]
  | sub j k =>
    rw [hg] at hh
    simp only [gateValue,h j hh.1,h k hh.2]
  | mul j k =>
    rw [hg] at hh
    simp only [gateValue,h j hh.1,h k hh.2]
  | cast j =>
    rw [hg] at hh
    exact h j hh

def idealEval (g : Nat → ArithmeticGate) (q : Nat → Rat) (n : Nat) : Nat → Rat :=
  evalPrefix 0 (fun v i => gateValue v (q i) (g i)) n

theorem idealEval_literal (g : Nat → ArithmeticGate) (q : Nat → Rat)
    (hl : ∀ i, gateLower i (g i)) (n i : Nat) (hi : i < n)
    (hg : g i = .input) : idealEval g q n i=q i := by
  have hh := evalPrefix_local (0:Rat) (fun v i => gateValue v (q i) (g i))
    (gateValue_local g q hl) n i hi
  simpa only [idealEval,hg,gateValue] using hh

theorem idealEval_semantics (g : Nat → ArithmeticGate) (q : Nat → Rat)
    (hl : ∀ i, gateLower i (g i)) (n i : Nat) (hi : i < n) :
    idealEval g q n i=gateValue (idealEval g q n) (idealEval g q n i) (g i) := by
  have hh := evalPrefix_local (0:Rat) (fun v i => gateValue v (q i) (g i))
    (gateValue_local g q hl) n i hi
  change idealEval g q n i=gateValue (idealEval g q n) (q i) (g i) at hh
  cases hg : g i <;> simp only [hg,gateValue] at hh ⊢ <;> first | rfl | exact hh

#print axioms evalPrefix_local
#print axioms gateValue_local
#print axioms idealEval_literal
#print axioms idealEval_semantics
end Pilot241Dag

namespace Pilot241IEEE
open Pilot241Dag
open FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model

theorem wordStep_local (fmt : FloatFormat) (g : Nat → ArithmeticGate) (q : Nat → Rat)
    (hl : ∀ i, gateLower i (g i)) (i : Nat)
    (v w : Nat → Model fmt) (h : ∀ j, j < i → v j=w j) :
    wordStep fmt v (q i) (g i)=wordStep fmt w (q i) (g i) := by
  have hh := hl i
  cases hg : g i with
  | input => rfl
  | add j k =>
    rw [hg] at hh
    simp only [wordStep,h j hh.1,h k hh.2]
  | sub j k =>
    rw [hg] at hh
    simp only [wordStep,h j hh.1,h k hh.2]
  | mul j k =>
    rw [hg] at hh
    simp only [wordStep,h j hh.1,h k hh.2]
  | cast j =>
    rw [hg] at hh
    exact h j hh

def wordEval (fmt : FloatFormat) (g : Nat → ArithmeticGate) (q : Nat → Rat)
    (n : Nat) : Nat → Model fmt :=
  evalPrefix (ofRat fmt 0) (fun v i => wordStep fmt v (q i) (g i)) n

theorem wordEval_semantics (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (q : Nat → Rat) (hl : ∀ i, gateLower i (g i)) (n i : Nat) (hi : i < n) :
    wordEval fmt g q n i=wordStep fmt (wordEval fmt g q n)
      (idealEval g q n i) (g i) := by
  have hh := evalPrefix_local (ofRat fmt 0) (fun v i => wordStep fmt v (q i) (g i))
    (wordStep_local fmt g q hl) n i hi
  change wordEval fmt g q n i=wordStep fmt (wordEval fmt g q n) (q i) (g i) at hh
  cases hg : g i
  · rw [idealEval_literal g q hl n i hi hg]
    simpa only [hg,wordStep] using hh
  all_goals simpa only [hg,wordStep] using hh

-- The certificate depends only on the graph, input boxes and format.
-- The two evaluations are computed from literals, not supplied as premises.
theorem guarded_eval_sound (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (q : Nat → Rat) (n : Nat) (roots : Terms)
    (hf : fmt.isIEEE = true) (hl : ∀ i, gateLower i (g i))
    (hin : ∀ i, i < n → g i = .input → encl (inputs i) (q i))
    (hlo : below n roots) (B C : Rat)
    (h : guardedAnalyze g inputs (fun _ => unitQ fmt) (etaAt fmt g)
      (fun _ => maxQ fmt) n roots=some (B,C)) :
    (∀ i, i < n → isFinite (wordEval fmt g q n i)=true) ∧
      -B ≤ dot (fun j => decodeQ (wordEval fmt g q n j)-idealEval g q n j) roots ∧
      dot (fun j => decodeQ (wordEval fmt g q n j)-idealEval g q n j) roots ≤ B ∧ B≤C := by
  exact guarded_ieee_sound fmt g inputs (idealEval g q n) (wordEval fmt g q n)
    n roots hf hl
    (fun i hi hg => by rw [idealEval_literal g q hl n i hi hg]; exact hin i hi hg)
    (idealEval_semantics g q hl n) (wordEval_semantics fmt g q hl n) hlo B C h

#print axioms wordStep_local
#print axioms wordEval_semantics
#print axioms guarded_eval_sound
end Pilot241IEEE

namespace Pilot241IEEE
open Pilot241Dag
open FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model

theorem rewrite_eval_sound (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (q : Nat → Rat) (n l r : Nat)
    (hf : fmt.isIEEE = true) (hl : ∀ i, gateLower i (g i))
    (hin : ∀ i, i < n → g i = .input → encl (inputs i) (q i))
    (hleft : l < n) (hright : r < n)
    (heq : idealEval g q n l = idealEval g q n r)
    (B C : Rat)
    (h : guardedAnalyze g inputs (fun _ => unitQ fmt) (etaAt fmt g)
      (fun _ => maxQ fmt) n [(l,1),(r,-1)]=some (B,C)) :
    (∀ i, i < n → isFinite (wordEval fmt g q n i)=true) ∧
      mag (decodeQ (wordEval fmt g q n l)-decodeQ (wordEval fmt g q n r)) ≤ B ∧
      B ≤ C := by
  have hroots : below n ([(l,1),(r,-1)] : Terms) := by
    simp [below,hleft,hright]
  have hs := guarded_eval_sound fmt g inputs q n [(l,1),(r,-1)]
    hf hl hin hroots B C h
  have hv : dot (fun j => decodeQ (wordEval fmt g q n j)-idealEval g q n j)
      [(l,1),(r,-1)] =
      decodeQ (wordEval fmt g q n l)-decodeQ (wordEval fmt g q n r) := by
    simp only [dot]
    grind
  rw [hv] at hs
  refine ⟨hs.1,?_,hs.2.2.2⟩
  unfold mag
  split <;> grind

#print axioms rewrite_eval_sound

-- Deterministic controls of the actual FloatLib Model + executable analyzer.
-- Two exact-equal roots, with a shared rounded intermediate.
def controlGate (i : Nat) : ArithmeticGate :=
  if i=2 then .add 0 1 else if i=3 then .add 2 1 else
  if i=4 then .sub 3 1 else .input
def controlQ (i : Nat) : Rat :=
  if i=0 then 9007199254740992 else if i=1 then 1 else 0
def controlInput (i : Nat) : Ball := pt (controlQ i)
def controlCert (roots : Terms) : Option (Rat × Rat) :=
  guardedAnalyze controlGate controlInput (fun _ => unitQ FloatFormat.binary64)
    (etaAt FloatFormat.binary64 controlGate) (fun _ => maxQ FloatFormat.binary64) 5 roots

#guard FloatFormat.binary64.isIEEE
#guard idealEval controlGate controlQ 5 4 == idealEval controlGate controlQ 5 2
#guard decodeQ (wordEval FloatFormat.binary64 controlGate controlQ 5 4) -
    decodeQ (wordEval FloatFormat.binary64 controlGate controlQ 5 2) == (-1:Rat)
#guard (List.range 5).all (fun i => isFinite (wordEval FloatFormat.binary64 controlGate controlQ 5 i))
#guard match controlCert [(4,1),(2,-1)] with
  | none => false
  | some (B,C) => decide (1 ≤ B ∧ B < C)
#guard match controlCert [(4,1),(4,-1)] with
  | none => false
  | some (B,C) => decide (B=0 ∧ 0 < C)
def overflowGate (i : Nat) : ArithmeticGate := if i=2 then .add 0 1 else .input
def overflowQ (_ : Nat) : Rat := maxQ FloatFormat.binary64
#guard !(isFinite (wordEval FloatFormat.binary64 overflowGate overflowQ 3 2))
#guard (guardedAnalyze overflowGate (fun i => pt (overflowQ i))
  (fun _ => unitQ FloatFormat.binary64) (etaAt FloatFormat.binary64 overflowGate)
  (fun _ => maxQ FloatFormat.binary64) 3 [(2,1)]).isNone

-- Underflow to zero is a finite result; its absolute residual must be covered.
def tinyFmt : FloatFormat := FloatFormat.ieee 3 2
def tinyGate (i : Nat) : ArithmeticGate := if i=1 then .mul 0 0 else .input
def tinyQ (_ : Nat) : Rat := 1/16
#guard tinyFmt.isIEEE
#guard isFinite (wordEval tinyFmt tinyGate tinyQ 2 1)
#guard decodeQ (wordEval tinyFmt tinyGate tinyQ 2 1) == (0:Rat)
#guard match guardedAnalyze tinyGate (fun i => pt (tinyQ i))
  (fun _ => unitQ tinyFmt) (etaAt tinyFmt tinyGate)
  (fun _ => maxQ tinyFmt) 2 [(1,1)] with
  | none => false
  | some (B,C) => decide (1/256 ≤ B ∧ B ≤ C)

end Pilot241IEEE

namespace Pilot241Dag
-- Inputs 0..9: a,b,c,z,s (real,imaginary). Common p=b*c at 14,15.
-- Unfused complex multiplication uses four scalar products and two sums.
def complexPilotGate : Nat → ArithmeticGate
  | 10 => .mul 2 4
  | 11 => .mul 3 5
  | 12 => .mul 2 5
  | 13 => .mul 3 4
  | 14 => .sub 10 11
  | 15 => .add 12 13
  | 16 => .mul 14 8
  | 17 => .mul 15 9
  | 18 => .mul 14 9
  | 19 => .mul 15 8
  | 20 => .sub 16 17
  | 21 => .add 18 19
  | 22 => .mul 6 8
  | 23 => .mul 7 9
  | 24 => .mul 6 9
  | 25 => .mul 7 8
  | 26 => .sub 22 23
  | 27 => .add 24 25
  | 28 => .add 0 20
  | 29 => .add 1 21
  | 30 => .add 28 26
  | 31 => .add 29 27
  | 32 => .add 6 14
  | 33 => .add 7 15
  | 34 => .mul 32 8
  | 35 => .mul 33 9
  | 36 => .mul 32 9
  | 37 => .mul 33 8
  | 38 => .sub 34 35
  | 39 => .add 36 37
  | 40 => .add 0 38
  | 41 => .add 1 39
  | _ => .input

theorem complexPilot_rank (i : Nat) : gateLower i (complexPilotGate i) := by
  unfold complexPilotGate
  split <;> simp_all [gateLower] <;> omega

theorem complex_distrib_real (a pr pi zr zi sr si : Rat) :
    (a+(pr*sr-pi*si))+(zr*sr-zi*si)=a+((zr+pr)*sr-(zi+pi)*si) := by grind

theorem complex_distrib_imag (a pr pi zr zi sr si : Rat) :
    (a+(pr*si+pi*sr))+(zr*si+zi*sr)=a+((zr+pr)*si+(zi+pi)*sr) := by grind

theorem complexPilot_ideal (q : Nat → Rat) :
    idealEval complexPilotGate q 42 30 = idealEval complexPilotGate q 42 40 ∧
    idealEval complexPilotGate q 42 31 = idealEval complexPilotGate q 42 41 := by
  have h16 := idealEval_semantics complexPilotGate q complexPilot_rank 42 16 (by decide)
  simp only [complexPilotGate,gateValue] at h16
  have h17 := idealEval_semantics complexPilotGate q complexPilot_rank 42 17 (by decide)
  simp only [complexPilotGate,gateValue] at h17
  have h18 := idealEval_semantics complexPilotGate q complexPilot_rank 42 18 (by decide)
  simp only [complexPilotGate,gateValue] at h18
  have h19 := idealEval_semantics complexPilotGate q complexPilot_rank 42 19 (by decide)
  simp only [complexPilotGate,gateValue] at h19
  have h20 := idealEval_semantics complexPilotGate q complexPilot_rank 42 20 (by decide)
  simp only [complexPilotGate,gateValue] at h20
  have h21 := idealEval_semantics complexPilotGate q complexPilot_rank 42 21 (by decide)
  simp only [complexPilotGate,gateValue] at h21
  have h22 := idealEval_semantics complexPilotGate q complexPilot_rank 42 22 (by decide)
  simp only [complexPilotGate,gateValue] at h22
  have h23 := idealEval_semantics complexPilotGate q complexPilot_rank 42 23 (by decide)
  simp only [complexPilotGate,gateValue] at h23
  have h24 := idealEval_semantics complexPilotGate q complexPilot_rank 42 24 (by decide)
  simp only [complexPilotGate,gateValue] at h24
  have h25 := idealEval_semantics complexPilotGate q complexPilot_rank 42 25 (by decide)
  simp only [complexPilotGate,gateValue] at h25
  have h26 := idealEval_semantics complexPilotGate q complexPilot_rank 42 26 (by decide)
  simp only [complexPilotGate,gateValue] at h26
  have h27 := idealEval_semantics complexPilotGate q complexPilot_rank 42 27 (by decide)
  simp only [complexPilotGate,gateValue] at h27
  have h28 := idealEval_semantics complexPilotGate q complexPilot_rank 42 28 (by decide)
  simp only [complexPilotGate,gateValue] at h28
  have h29 := idealEval_semantics complexPilotGate q complexPilot_rank 42 29 (by decide)
  simp only [complexPilotGate,gateValue] at h29
  have h30 := idealEval_semantics complexPilotGate q complexPilot_rank 42 30 (by decide)
  simp only [complexPilotGate,gateValue] at h30
  have h31 := idealEval_semantics complexPilotGate q complexPilot_rank 42 31 (by decide)
  simp only [complexPilotGate,gateValue] at h31
  have h32 := idealEval_semantics complexPilotGate q complexPilot_rank 42 32 (by decide)
  simp only [complexPilotGate,gateValue] at h32
  have h33 := idealEval_semantics complexPilotGate q complexPilot_rank 42 33 (by decide)
  simp only [complexPilotGate,gateValue] at h33
  have h34 := idealEval_semantics complexPilotGate q complexPilot_rank 42 34 (by decide)
  simp only [complexPilotGate,gateValue] at h34
  have h35 := idealEval_semantics complexPilotGate q complexPilot_rank 42 35 (by decide)
  simp only [complexPilotGate,gateValue] at h35
  have h36 := idealEval_semantics complexPilotGate q complexPilot_rank 42 36 (by decide)
  simp only [complexPilotGate,gateValue] at h36
  have h37 := idealEval_semantics complexPilotGate q complexPilot_rank 42 37 (by decide)
  simp only [complexPilotGate,gateValue] at h37
  have h38 := idealEval_semantics complexPilotGate q complexPilot_rank 42 38 (by decide)
  simp only [complexPilotGate,gateValue] at h38
  have h39 := idealEval_semantics complexPilotGate q complexPilot_rank 42 39 (by decide)
  simp only [complexPilotGate,gateValue] at h39
  have h40 := idealEval_semantics complexPilotGate q complexPilot_rank 42 40 (by decide)
  simp only [complexPilotGate,gateValue] at h40
  have h41 := idealEval_semantics complexPilotGate q complexPilot_rank 42 41 (by decide)
  simp only [complexPilotGate,gateValue] at h41
  constructor
  · simp only [h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41]
    exact complex_distrib_real _ _ _ _ _ _ _
  · simp only [h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41]
    exact complex_distrib_imag _ _ _ _ _ _ _

#print axioms complexPilot_rank
#print axioms complexPilot_ideal
end Pilot241Dag

namespace Pilot241IEEE
open Pilot241Dag
open FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model

def complexCert (fmt : FloatFormat) (inputs : Nat → Ball) (roots : Terms) :=
  guardedAnalyze complexPilotGate inputs (fun _ => unitQ fmt)
    (etaAt fmt complexPilotGate) (fun _ => maxQ fmt) 42 roots

-- The original unfused complex rewrite, componentwise and in complex L1 norm.
theorem complexPilot_ieee (fmt : FloatFormat) (inputs : Nat → Ball)
    (q : Nat → Rat) (hf : fmt.isIEEE = true)
    (hin : ∀ i, i < 42 → complexPilotGate i = .input → encl (inputs i) (q i))
    (Br Cr Bi Ci : Rat)
    (hr : complexCert fmt inputs [(30,1),(40,-1)] = some (Br,Cr))
    (hi : complexCert fmt inputs [(31,1),(41,-1)] = some (Bi,Ci)) :
    let w := wordEval fmt complexPilotGate q 42
    (∀ i, i < 42 → isFinite (w i)=true) ∧
    mag (decodeQ (w 30)-decodeQ (w 40)) ≤ Br ∧
    mag (decodeQ (w 31)-decodeQ (w 41)) ≤ Bi ∧
    mag (decodeQ (w 30)-decodeQ (w 40))+
      mag (decodeQ (w 31)-decodeQ (w 41)) ≤ Br+Bi ∧ Br+Bi ≤ Cr+Ci := by
  dsimp only
  have he := complexPilot_ideal q
  have hR := rewrite_eval_sound fmt complexPilotGate inputs q 42 30 40 hf
    complexPilot_rank hin (by decide) (by decide) he.1 Br Cr hr
  have hI := rewrite_eval_sound fmt complexPilotGate inputs q 42 31 41 hf
    complexPilot_rank hin (by decide) (by decide) he.2 Bi Ci hi
  exact ⟨hR.1,hR.2.1,hI.2.1,add_le_add hR.2.1 hI.2.1,add_le_add hR.2.2 hI.2.2⟩

#print axioms complexPilot_ieee

-- Nontrivial real-axis witness: L=(2^53+1)+1 rounds to 2^53,
-- R=2^53+(1+1) rounds to 2^53+2. Imaginary inputs are zero.
def complexControlQ (i : Nat) : Rat :=
  if i=0 then 9007199254740992 else if i=2 ∨ i=4 ∨ i=6 ∨ i=8 then 1 else 0
def complexControlInput (i : Nat) : Ball := pt (complexControlQ i)
#guard idealEval complexPilotGate complexControlQ 42 30 ==
    idealEval complexPilotGate complexControlQ 42 40
#guard decodeQ (wordEval FloatFormat.binary64 complexPilotGate complexControlQ 42 30) -
    decodeQ (wordEval FloatFormat.binary64 complexPilotGate complexControlQ 42 40) == (-2:Rat)
#guard match complexCert FloatFormat.binary64 complexControlInput [(30,1),(40,-1)],
    complexCert FloatFormat.binary64 complexControlInput [(31,1),(41,-1)] with
  | some (Br,Cr),some (Bi,Ci) => decide (2 ≤ Br ∧ Br ≤ Cr ∧ Bi ≤ Ci ∧ Br+Bi < Cr+Ci)
  | _,_ => false

end Pilot241IEEE

namespace Pilot241Dag

def sterbenzPositive (A B : Ball) : Bool :=
  decide (0 ≤ A.c-A.r ∧ 0 ≤ B.c-B.r ∧
    A.c+A.r ≤ 2*(B.c-B.r) ∧ B.c+B.r ≤ 2*(A.c-A.r))

def sterbenzCheck (A B : Ball) : Bool :=
  sterbenzPositive A B || sterbenzPositive (bneg A) (bneg B)

theorem encl_endpoints (A : Ball) (x : Rat) (h : encl A x) :
    A.c-A.r ≤ x ∧ x ≤ A.c+A.r := by
  unfold encl mag at h
  split at h <;> grind

theorem sterbenzPositive_sound (A B : Ball) (x y : Rat)
    (hx : encl A x) (hy : encl B y) (h : sterbenzPositive A B = true) :
    0 ≤ x ∧ 0 ≤ y ∧ x ≤ 2*y ∧ y ≤ 2*x := by
  have hh : 0 ≤ A.c-A.r ∧ 0 ≤ B.c-B.r ∧
      A.c+A.r ≤ 2*(B.c-B.r) ∧ B.c+B.r ≤ 2*(A.c-A.r) :=
    of_decide_eq_true h
  have ha := encl_endpoints A x hx
  have hb := encl_endpoints B y hy
  grind

theorem sterbenzCheck_sound (A B : Ball) (x y : Rat)
    (hx : encl A x) (hy : encl B y) (h : sterbenzCheck A B = true) :
    0 ≤ x*y ∧ mag x ≤ 2*mag y ∧ mag y ≤ 2*mag x := by
  simp only [sterbenzCheck,Bool.or_eq_true] at h
  rcases h with hp | hn
  · have hh := sterbenzPositive_sound A B x y hx hy hp
    have hm := Rat.mul_nonneg hh.1 hh.2.1
    simp only [mag,if_pos hh.1,if_pos hh.2.1]
    exact ⟨hm,hh.2.2.1,hh.2.2.2⟩
  · have hh := sterbenzPositive_sound (bneg A) (bneg B) (-x) (-y)
      (encl_neg A x hx) (encl_neg B y hy) hn
    have hm := Rat.mul_nonneg hh.1 hh.2.1
    unfold mag
    split <;> split <;> grind

#print axioms encl_endpoints
#print axioms sterbenzCheck_sound
#guard sterbenzCheck ⟨3/2,1/8⟩ ⟨3/2,1/8⟩
#guard sterbenzCheck ⟨-3/2,1/8⟩ ⟨-3/2,1/8⟩
#guard !(sterbenzCheck ⟨1,0⟩ ⟨3,0⟩)
#guard !(sterbenzCheck ⟨1,0⟩ ⟨-1,0⟩)
#guard !(sterbenzCheck ⟨1,1⟩ ⟨1,1⟩)
end Pilot241Dag

namespace Pilot241Dag

theorem matched_budget_mono (r t : Nat → Rat) (xs : Terms) (ys : BTerms)
    (hm : Matches xs ys) (h : ∀ i, r i ≤ t i) :
    bBudget r ys ≤ bBudget t ys := by
  induction hm with
  | nil => exact Rat.le_refl
  | cons i w A xs ys hw hm ih =>
    have hc : 0 ≤ cap A := Rat.le_trans (mag_nonneg w) (encl_cap A w hw)
    have hmul := Rat.mul_le_mul_of_nonneg_left (h i) hc
    simp only [bBudget]
    grind

theorem budget_mono (r t : Nat → Rat) (xs : Terms) (h : ∀ i, r i ≤ t i) :
    budget r xs ≤ budget t xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons p xs ih =>
    obtain ⟨i,w⟩ := p
    have hh := Rat.mul_le_mul_of_nonneg_left (h i) (mag_nonneg w)
    simp only [budget]
    grind

theorem forwardRad_mono (G : RankedContract) (r t : Nat → Rat)
    (h : ∀ i, r i ≤ t i) (n : Nat) :
    ∀ i, forwardRad G r n i ≤ forwardRad G t n i := by
  induction n with
  | zero => intro i; exact Rat.le_refl
  | succ n ih =>
    intro i
    by_cases he : i=n
    · subst i
      simp only [forwardRad,if_true]
      have hh := matched_budget_mono _ _ _ _ (G.paired n) ih
      have ht := h n
      grind
    · simp only [forwardRad,if_neg he]
      exact ih i

def fixedAnalyze (g : Nat → ArithmeticGate) (I F : Nat → Ball)
    (beta : Nat → Rat) (n : Nat) (roots : Terms) : Rat × Rat :=
  let parents := fun i => if i < n then gateBalls I F (g i) else []
  let S := reverseBalls parents n ⟨pointBalls roots,[]⟩
  (bBudget beta S.done,budget (independentRad parents beta n) roots)

-- A new local-contract oracle may tighten beta without changing the existing
-- enclosing coefficient balls. No proof of a tighter forward pass is needed.
theorem fixedAnalyze_sound_mono (g : Nat → ArithmeticGate) (I F : Nat → Ball)
    (x X beta old : Nat → Rat) (n : Nat) (roots : Terms)
    (hl : ∀ i, gateLower i (g i))
    (hi : ∀ i, i < n → encl (I i) (x i))
    (hf : ∀ i, i < n → encl (F i) (X i))
    (hideal : ∀ i, i < n → x i=gateValue x (x i) (g i))
    (hb : ∀ i, 0 ≤ beta i)
    (he : ∀ i, i < n → mag (arithmeticResidual g x X i) ≤ beta i)
    (ht : ∀ i, beta i ≤ old i)
    (hlo : below n roots) :
    let a := fixedAnalyze g I F beta n roots
    let b := fixedAnalyze g I F old n roots
    (-a.1 ≤ dot (fun j => X j-x j) roots ∧
    dot (fun j => X j-x j) roots ≤ a.1 ∧ a.1 ≤ a.2 ∧
    a.1 ≤ b.1 ∧ a.2 ≤ b.2) := by
  let G := prefixContract g n x X I F hl hi hf
  let e := fun i => if i < n then arithmeticResidual g x X i else 0
  let d := fun j => X j-x j
  have hr : ∀ i, -beta i ≤ e i ∧ e i ≤ beta i := by
    intro i
    by_cases h : i < n
    · have hmag := he i h
      simp only [e,if_pos h]
      unfold mag at hmag
      split at hmag <;> grind
    · simp [e,h] <;> grind
  have hlocal : ∀ i, i < n → d i=dot d (G.parents i)+e i := by
    intro i h
    simpa only [d,G,prefixContract,e,if_pos h] using gate_local_eq g x X i (hideal i h)
  have hh := ranked_contraction_computed G n d e beta roots hlo hlocal hb hr
  have hs := sweep_sound G n d e (forwardRad G beta n) beta
    ⟨roots,[]⟩ ⟨pointBalls roots,[]⟩ ⟨pointBalls_match roots,Matches.nil⟩
    hlo hlocal (fun i hi => by rw [forwardRad_local G beta n i hi] <;> exact Rat.le_refl)
    (forwardRad_nonneg G beta hb n) hb
  have hB := matched_budget_mono beta old _ _ hs.2.2.1.2 ht
  have hC := budget_mono (forwardRad G beta n) (forwardRad G old n) roots
    (forwardRad_mono G beta old ht n)
  have hp : (fun i => if i < n then gateBalls I F (g i) else [])=G.balls := rfl
  have hrad (b : Nat → Rat) : independentRad G.balls b n=forwardRad G b n :=
    funext (independentRad_eq G b n)
  simp only [fixedAnalyze,hp,reverseBalls_eq,hrad]
  exact ⟨hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2,hB,hC⟩

#print axioms matched_budget_mono
#print axioms forwardRad_mono
#print axioms fixedAnalyze_sound_mono
end Pilot241Dag

namespace Pilot241IEEE
open Pilot241Dag
open FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model

-- Concrete first refinement: point literals can be rounded exactly once
-- in the software Model; aliases never round. Use the existing forward
-- enclosure for everything else. No new imported rules.
def exactHint (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (old : Nat → Rat) (i : Nat) : Rat :=
  match g i with
  | .input => if (inputs i).r=0 then
      mag (decodeQ (ofRat fmt (inputs i).c)-(inputs i).c) else old i
  | .cast _ => 0
  | _ => old i

def exactBeta (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (n i : Nat) : Rat :=
  if i < n then
    let old := computedBeta g inputs (fun _ => unitQ fmt) (etaAt fmt g) n
    min (old i) (exactHint fmt g inputs old i)
  else 0

def exactRefine (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (n : Nat) (roots : Terms) : Option (Rat × Rat) :=
  if rangeCheck g inputs (fun _ => unitQ fmt) (etaAt fmt g) (fun _ => maxQ fmt) n then
    some (fixedAnalyze g (enclose g inputs (fun _ => 0) n)
      (fun i => (roundedEnclose g inputs (fun _ => unitQ fmt) (etaAt fmt g) n i).1)
      (exactBeta fmt g inputs n) n roots)
  else none

theorem exactHint_sound (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (x : Nat → Rat) (w : Nat → Model fmt) (old : Nat → Rat)
    (i : Nat) (hw : w i=wordStep fmt w (x i) (g i))
    (hin : g i = .input → encl (inputs i) (x i))
    (hb : mag (arithmeticResidual g x (fun j => decodeQ (w j)) i) ≤ old i) :
    mag (arithmeticResidual g x (fun j => decodeQ (w j)) i) ≤ exactHint fmt g inputs old i := by
  cases hg : g i with
  | input =>
    by_cases hz : (inputs i).r=0
    · have he := encl_endpoints (inputs i) (x i) (hin hg)
      have hx : x i=(inputs i).c := by grind
      have hw' : w i=ofRat fmt (x i) := by simpa only [hg,wordStep] using hw
      simp only [exactHint,hg,if_pos hz,arithmeticResidual,gateValue,hw',hx] <;> exact Rat.le_refl
    · simpa only [exactHint,hg,if_neg hz] using hb
  | cast j =>
    have hw' : w i=w j := by simpa only [hg,wordStep] using hw
    simp [exactHint,hg,arithmeticResidual,gateValue,hw',mag]
  | add j k => simpa only [exactHint,hg] using hb
  | sub j k => simpa only [exactHint,hg] using hb
  | mul j k => simpa only [exactHint,hg] using hb

theorem exactRefine_sound (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (q : Nat → Rat) (n : Nat) (roots : Terms)
    (hf : fmt.isIEEE = true) (hl : ∀ i, gateLower i (g i))
    (hin : ∀ i, i < n → g i = .input → encl (inputs i) (q i))
    (hlo : below n roots) (B C : Rat)
    (h : exactRefine fmt g inputs n roots=some (B,C)) :
    let w := wordEval fmt g q n
    let x := idealEval g q n
    let base := analyze g inputs (fun _ => unitQ fmt) (etaAt fmt g) n roots
    (∀ i, i < n → isFinite (w i)=true) ∧
      -B ≤ dot (fun j => decodeQ (w j)-x j) roots ∧
      dot (fun j => decodeQ (w j)-x j) roots ≤ B ∧
      B ≤ C ∧ B ≤ base.1 ∧ C ≤ base.2 := by
  dsimp only
  unfold exactRefine at h
  split at h
  next hc =>
    let x := idealEval g q n
    let w := wordEval fmt g q n
    let X := fun j => decodeQ (w j)
    let u := fun _ : Nat => unitQ fmt
    let eta := etaAt fmt g
    let old := computedBeta g inputs u eta n
    have hi : ∀ i, i < n → g i = .input → encl (inputs i) (x i) := by
      intro i hi hg
      simpa only [x,idealEval_literal g q hl n i hi hg] using hin i hi hg
    have hid := idealEval_semantics g q hl n
    have hword := wordEval_semantics fmt g q hl n
    have hu : ∀ i, 0 ≤ u i := fun _ => unit_nonneg fmt
    have heta : ∀ i, 0 ≤ eta i := by
      intro i
      unfold eta etaAt
      cases g i <;> simp [under_nonneg]
    have hstep : ∀ i, i < n → (∀ j, j < i → isFinite (w j)=true) →
        mag (gateValue X (x i) (g i)) ≤ maxQ fmt →
        isFinite (w i)=true ∧ mag (arithmeticResidual g x X i) ≤
          u i*mag (gateValue X (x i) (g i))+eta i :=
      fun i hi hp hr => word_contract fmt g x w i hf (hl i) (hword i hi) hp hr
    have hguard := guardedEnclose_sound g inputs u eta (fun _ => maxQ fmt)
      x X (fun i => isFinite (w i)=true) n hl hi hu hstep hc
    have hround := roundedEnclose_sound g inputs u eta x X n hl hi hu heta
      (fun i hi => (hguard i hi).2.2)
    have hI : ∀ i, i < n → encl (enclose g inputs (fun _ => 0) n i) (x i) := by
      apply enclose_sound g inputs (fun _ => 0) x x n hl hi
      intro i hi
      have he : x i=gateValue x (x i) (g i) := hid i hi
      rw [← he]
      simp [mag]
    have hbeta : ∀ i, i < n → mag (arithmeticResidual g x X i) ≤ exactBeta fmt g inputs n i := by
      intro i hi'
      have hbase : mag (arithmeticResidual g x X i) ≤ old i := by
        simpa only [old,computedBeta,if_pos hi'] using (hround i hi').2.2
      simp only [exactBeta,if_pos hi']
      exact le_min hbase (exactHint_sound fmt g inputs x w old i (hword i hi') (hi i hi') hbase)
    have hnonneg : ∀ i, 0 ≤ exactBeta fmt g inputs n i := by
      intro i
      by_cases hi' : i < n
      · exact Rat.le_trans (mag_nonneg _) (hbeta i hi')
      · simp only [exactBeta,if_neg hi']
        exact Rat.le_refl
    have hmono : ∀ i, exactBeta fmt g inputs n i ≤ old i := by
      intro i
      by_cases hi' : i < n
      · simp only [exactBeta,if_pos hi']
        exact min_le_left _ _
      · simp only [exactBeta,if_neg hi',old,computedBeta]
        exact Rat.le_refl
    have hm := fixedAnalyze_sound_mono g (enclose g inputs (fun _ => 0) n)
      (fun i => (roundedEnclose g inputs u eta n i).1) x X
      (exactBeta fmt g inputs n) old n roots hl hI
      (fun i hi => (hguard i hi).2.1) hid hnonneg hbeta
      hmono hlo
    have hbase : fixedAnalyze g (enclose g inputs (fun _ => 0) n)
        (fun i => (roundedEnclose g inputs u eta n i).1) old n roots =
        analyze g inputs u eta n roots := rfl
    have heq := Option.some.inj h
    dsimp only at hm
    rw [heq,hbase] at hm
    exact ⟨fun i hi => (hguard i hi).1,hm⟩
  next hc => contradiction

#print axioms exactHint_sound
#print axioms exactRefine_sound

-- One literal (exactly representable) followed by a same-word alias.
def aliasGate (i : Nat) : ArithmeticGate := if i=1 then .cast 0 else .input
#guard match exactRefine FloatFormat.binary64 aliasGate (fun _ => pt 1) 2 [(1,1)] with
  | some (B,C) => decide (B=0 ∧ C=0)
  | none => false
#guard match exactRefine FloatFormat.binary64 complexPilotGate complexControlInput 42 [(30,1),(40,-1)] with
  | some (B,C) => decide (2 ≤ B ∧ B ≤ C ∧ B < (analyze complexPilotGate complexControlInput
      (fun _ => unitQ FloatFormat.binary64) (etaAt FloatFormat.binary64 complexPilotGate) 42 [(30,1),(40,-1)]).1)
  | none => false
end Pilot241IEEE

namespace Pilot241Dag

-- Exponent estimator is untrusted: the strict rational bound is checked.
-- A fallback never assumes anything about Nat.log2 accuracy.
def upperBinade (q : Rat) : Option Int :=
  let e : Int := Int.ofNat q.num.natAbs.log2 - Int.ofNat q.den.log2
  let k := if q < (2:Rat)^e then e else e+1
  if q < (2:Rat)^k then some k else none

theorem upperBinade_sound (q : Rat) (k : Int)
    (h : upperBinade q=some k) : q < (2:Rat)^k := by
  let e : Int := Int.ofNat q.num.natAbs.log2 - Int.ofNat q.den.log2
  let j := if q < (2:Rat)^e then e else e+1
  change (if q < (2:Rat)^j then some j else none)=some k at h
  by_cases hp : q < (2:Rat)^j
  · have hk := Option.some.inj (show some j=some k by simpa only [if_pos hp] using h)
    rw [←hk]
    exact hp
  · simp only [if_neg hp] at h
    contradiction

#guard upperBinade (0:Rat) == some 0
#guard upperBinade (1:Rat) == some 1
#guard upperBinade (1/2:Rat) == some 0
#guard upperBinade (3/2:Rat) == some 1
#guard upperBinade (1/3:Rat) == some (-1)
#guard upperBinade ((2:Rat)^(-1074:Int)) == some (-1073)
#print axioms upperBinade_sound
end Pilot241Dag

namespace Pilot241IEEE
open Pilot241Dag
open FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model
open FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics (binaryRadix)

def binadeBudget (fmt : FloatFormat) (k : Int) : Rat :=
  (2:Rat)^(max (k-Int.ofNat (fmt.fracWidth+1)) fmt.minSubnormalExponent) / 2

theorem halfUlp_binade (fmt : FloatFormat) (t : ℝ) (k : Int)
    (ht : |t| < (2:ℝ)^k) : halfUlpAt fmt t ≤ (binadeBudget fmt k : ℝ) := by
  let e := max (k-Int.ofNat (fmt.fracWidth+1)) fmt.minSubnormalExponent
  have he : (binadeBudget fmt k : ℝ)=FloatLib.Floats.Formats.Flocq.bpow binaryRadix e / 2 := by
    rw [FloatLib.Floats.Formats.Flocq.bpow_binaryRadix]
    simp [binadeBudget,e,Rat.cast_zpow]
  rw [he]
  change ulpAt fmt t / 2 ≤ FloatLib.Floats.Formats.Flocq.bpow binaryRadix e / 2
  apply div_le_div_of_nonneg_right _ (by norm_num)
  by_cases hz : t=0
  · subst t
    have hzero : ulpAt fmt 0 = FloatLib.Floats.Formats.Flocq.bpow binaryRadix fmt.minSubnormalExponent :=
      ulpAt_eq_of_abs_lt_minNormalAt fmt (by
        simpa only [abs_zero,minNormalAt] using
          FloatLib.Floats.Formats.Flocq.bpow.pos binaryRadix fmt.minNormalExponent)
    rw [hzero]
    exact (bpow_le_bpow_iff _ _ _).mpr (le_max_right _ _)
  · have hm := magnitude_le_of_abs_lt_bpow binaryRadix t k hz (by
      simpa only [FloatLib.Floats.Formats.Flocq.bpow_binaryRadix] using ht)
    rw [ulpAt,ulp.of_ne_zero _ _ t hz]
    apply (bpow_le_bpow_iff _ _ _).mpr
    simp only [cexp,fexpOf,fltExp,e,Int.ofNat_eq_natCast,Nat.cast_add,Nat.cast_one]
    exact max_le_max (sub_le_sub_right hm _) (le_refl _)

theorem word_halfUlp (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (x : Nat → Rat) (w : Nat → Model fmt) (i : Nat)
    (hf : fmt.isIEEE=true) (hw : w i=wordStep fmt w (x i) (g i))
    (hfinite : isFinite (w i)=true) (k : Int)
    (hr : mag (gateValue (fun j => decodeQ (w j)) (x i) (g i)) < (2:Rat)^k) :
    mag (arithmeticResidual g x (fun j => decodeQ (w j)) i) ≤ binadeBudget fmt k := by
  let t := gateValue (fun j => decodeQ (w j)) (x i) (g i)
  have ht : |(t:ℝ)| < (2:ℝ)^k := by
    change mag t < (2:Rat)^k at hr
    rw [mag_abs] at hr
    have hc : ((|t| : Rat) : ℝ) < (((2:Rat)^k : Rat) : ℝ) :=
      Rat.cast_lt.mpr hr
    simpa only [Rat.cast_abs, Rat.cast_zpow, Rat.cast_ofNat] using hc
  have hb := halfUlp_binade fmt (t:ℝ) k ht
  have hround : |(decodeQ (w i):ℝ)-(t:ℝ)| ≤ halfUlpAt fmt (t:ℝ) := by
    cases hg : g i with
    | input =>
      have hw' : w i=ofRat fmt (x i) := by simpa only [hg,wordStep] using hw
      have hfin : isFinite (ofRat fmt (x i))=true := hw' ▸ hfinite
      simpa only [t,hg,gateValue,hw',decode_real,toReal_ofRat_eq_roundAt (x i) hf hfin]
        using abs_roundAt_sub_le fmt (x i:ℝ)
    | add j l =>
      have hw' : w i=add (w j) (w l) := by simpa only [hg,wordStep] using hw
      have hfin : isFinite (add (w j) (w l))=true := hw' ▸ hfinite
      simpa only [t,hg,gateValue,hw',Rat.cast_add,decode_real]
        using abs_toReal_add_sub_le (w j) (w l) hf hfin
    | sub j l =>
      have hw' : w i=sub (w j) (w l) := by simpa only [hg,wordStep] using hw
      have hfin : isFinite (sub (w j) (w l))=true := hw' ▸ hfinite
      simpa only [t,hg,gateValue,hw',Rat.cast_sub,decode_real]
        using abs_toReal_sub_sub_le (w j) (w l) hf hfin
    | mul j l =>
      have hw' : w i=mul (w j) (w l) := by simpa only [hg,wordStep] using hw
      have hfin : isFinite (mul (w j) (w l))=true := hw' ▸ hfinite
      simpa only [t,hg,gateValue,hw',Rat.cast_mul,decode_real]
        using abs_toReal_mul_sub_le (w j) (w l) hf hfin
    | cast j =>
      have hw' : w i=w j := by simpa only [hg,wordStep] using hw
      simp only [t,hg,gateValue,hw',sub_self,abs_zero]
      exact (abs_nonneg _).trans (abs_roundAt_sub_le fmt (decodeQ (w j):ℝ))
  rw [mag_abs,arithmeticResidual]
  change |decodeQ (w i)-t| ≤ binadeBudget fmt k
  exact_mod_cast (hround.trans hb)

#print axioms halfUlp_binade
#print axioms word_halfUlp

def ulpHint (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (n i : Nat) : Rat :=
  let old := exactBeta fmt g inputs n i
  match upperBinade (cap (preBall g inputs (fun _ => unitQ fmt) (etaAt fmt g) i)) with
  | none => old
  | some k => min old (binadeBudget fmt k)

theorem ulpHint_sound (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (x : Nat → Rat) (w : Nat → Model fmt) (n i : Nat)
    (hf : fmt.isIEEE=true) (hw : w i=wordStep fmt w (x i) (g i))
    (hfinite : isFinite (w i)=true)
    (hpre : encl (preBall g inputs (fun _ => unitQ fmt) (etaAt fmt g) i)
      (gateValue (fun j => decodeQ (w j)) (x i) (g i)))
    (hb : mag (arithmeticResidual g x (fun j => decodeQ (w j)) i) ≤ exactBeta fmt g inputs n i) :
    mag (arithmeticResidual g x (fun j => decodeQ (w j)) i) ≤ ulpHint fmt g inputs n i := by
  unfold ulpHint
  split
  next => exact hb
  next k hk =>
    apply le_min hb
    apply word_halfUlp fmt g x w i hf hw hfinite k
    exact lt_of_le_of_lt (encl_cap _ _ hpre) (upperBinade_sound _ k hk)

#print axioms ulpHint_sound
end Pilot241IEEE

namespace Pilot241Dag
theorem rangeCheck_prefix (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (u eta limit : Nat → Rat) (n i : Nat) (hi : i ≤ n)
    (h : rangeCheck g inputs u eta limit n=true) :
    rangeCheck g inputs u eta limit i=true := by
  induction n with
  | zero => have he : i=0 := by omega
            subst i
            exact h
  | succ n ih =>
    by_cases he : i=n+1
    · subst i
      exact h
    · have h' : rangeCheck g inputs u eta limit n=true := by
        simp only [rangeCheck,Bool.and_eq_true] at h
        exact h.1
      exact ih (by omega) h'
#print axioms rangeCheck_prefix
end Pilot241Dag

namespace Pilot241IEEE
open Pilot241Dag
open FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model

def ulpBeta (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (n i : Nat) : Rat :=
  if i < n then ulpHint fmt g inputs n i else 0

theorem ulpBeta_le_exact (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (n i : Nat) :
    ulpBeta fmt g inputs n i ≤ exactBeta fmt g inputs n i := by
  by_cases h : i < n
  · simp only [ulpBeta,if_pos h,ulpHint]
    split
    · exact Rat.le_refl
    · exact min_le_left _ _
  · simp only [ulpBeta,exactBeta,if_neg h]
    exact Rat.le_refl

def ulpRefine (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (n : Nat) (roots : Terms) : Option (Rat × Rat) :=
  if rangeCheck g inputs (fun _ => unitQ fmt) (etaAt fmt g) (fun _ => maxQ fmt) n then
    some (fixedAnalyze g (enclose g inputs (fun _ => 0) n)
      (fun i => (roundedEnclose g inputs (fun _ => unitQ fmt) (etaAt fmt g) n i).1)
      (ulpBeta fmt g inputs n) n roots)
  else none
end Pilot241IEEE

namespace Pilot241IEEE
open Pilot241Dag
open FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model
theorem ulpRefine_sound (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (q : Nat → Rat) (n : Nat) (roots : Terms)
    (hf : fmt.isIEEE = true) (hl : ∀ i, gateLower i (g i))
    (hin : ∀ i, i < n → g i = .input → encl (inputs i) (q i))
    (hlo : below n roots) (B C : Rat)
    (h : ulpRefine fmt g inputs n roots=some (B,C)) :
    let w := wordEval fmt g q n
    let x := idealEval g q n
    let base := fixedAnalyze g (enclose g inputs (fun _ => 0) n)
      (fun i => (roundedEnclose g inputs (fun _ => unitQ fmt) (etaAt fmt g) n i).1)
      (exactBeta fmt g inputs n) n roots
    (∀ i, i < n → isFinite (w i)=true) ∧
      -B ≤ dot (fun j => decodeQ (w j)-x j) roots ∧
      dot (fun j => decodeQ (w j)-x j) roots ≤ B ∧
      B ≤ C ∧ B ≤ base.1 ∧ C ≤ base.2 := by
  dsimp only
  unfold ulpRefine at h
  split at h
  next hc =>
    let x := idealEval g q n
    let w := wordEval fmt g q n
    let X := fun j => decodeQ (w j)
    let u := fun _ : Nat => unitQ fmt
    let eta := etaAt fmt g
    let old := computedBeta g inputs u eta n
    have hi : ∀ i, i < n → g i = .input → encl (inputs i) (x i) := by
      intro i hi hg
      simpa only [x,idealEval_literal g q hl n i hi hg] using hin i hi hg
    have hid := idealEval_semantics g q hl n
    have hword := wordEval_semantics fmt g q hl n
    have hu : ∀ i, 0 ≤ u i := fun _ => unit_nonneg fmt
    have heta : ∀ i, 0 ≤ eta i := by
      intro i
      unfold eta etaAt
      cases g i <;> simp [under_nonneg]
    have hstep : ∀ i, i < n → (∀ j, j < i → isFinite (w j)=true) →
        mag (gateValue X (x i) (g i)) ≤ maxQ fmt →
        isFinite (w i)=true ∧ mag (arithmeticResidual g x X i) ≤
          u i*mag (gateValue X (x i) (g i))+eta i :=
      fun i hi hp hr => word_contract fmt g x w i hf (hl i) (hword i hi) hp hr
    have hguard := guardedEnclose_sound g inputs u eta (fun _ => maxQ fmt)
      x X (fun i => isFinite (w i)=true) n hl hi hu hstep hc
    have hround := roundedEnclose_sound g inputs u eta x X n hl hi hu heta
      (fun i hi => (hguard i hi).2.2)
    have hI : ∀ i, i < n → encl (enclose g inputs (fun _ => 0) n i) (x i) := by
      apply enclose_sound g inputs (fun _ => 0) x x n hl hi
      intro i hi
      have he : x i=gateValue x (x i) (g i) := hid i hi
      rw [← he]
      simp [mag]
    have hbeta : ∀ i, i < n → mag (arithmeticResidual g x X i) ≤ ulpBeta fmt g inputs n i := by
      intro i hi'
      have hbase : mag (arithmeticResidual g x X i) ≤ old i := by
        simpa only [old,computedBeta,if_pos hi'] using (hround i hi').2.2
      have hex : mag (arithmeticResidual g x X i) ≤ exactBeta fmt g inputs n i := by
        simp only [exactBeta,if_pos hi']
        exact le_min hbase (exactHint_sound fmt g inputs x w old i (hword i hi') (hi i hi') hbase)
      have hprefix := guardedEnclose_sound g inputs u eta (fun _ => maxQ fmt)
        x X (fun j => isFinite (w j)=true) i hl
        (fun j hj => hi j (by omega)) hu (fun j hj => hstep j (by omega))
        (rangeCheck_prefix g inputs u eta (fun _ => maxQ fmt) n i (by omega) hc)
      have hpre : encl (preBall g inputs u eta i) (gateValue X (x i) (g i)) :=
        evalBall_sound _ X i (g i) (inputs i) (x i) (hl i)
          (fun j hj => (hprefix j hj).2.1) (hi i hi')
      simp only [ulpBeta,if_pos hi']
      exact ulpHint_sound fmt g inputs x w n i hf (hword i hi') (hguard i hi').1 hpre hex
    have hnonneg : ∀ i, 0 ≤ ulpBeta fmt g inputs n i := by
      intro i
      by_cases hi' : i < n
      · exact Rat.le_trans (mag_nonneg _) (hbeta i hi')
      · simp only [ulpBeta,if_neg hi']
        exact Rat.le_refl
    have hm := fixedAnalyze_sound_mono g (enclose g inputs (fun _ => 0) n)
      (fun i => (roundedEnclose g inputs u eta n i).1) x X
      (ulpBeta fmt g inputs n) (exactBeta fmt g inputs n) n roots hl hI
      (fun i hi => (hguard i hi).2.1) hid hnonneg hbeta
      (ulpBeta_le_exact fmt g inputs n) hlo
    have heq := Option.some.inj h
    dsimp only at hm
    rw [heq] at hm
    exact ⟨fun i hi => (hguard i hi).1,hm⟩
  next hc => contradiction


#print axioms ulpRefine_sound
end Pilot241IEEE

namespace Pilot241IEEE
open Pilot241Dag
open FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model
#guard binadeBudget FloatFormat.binary64 1 == (1/2^53:Rat)
#guard binadeBudget FloatFormat.binary64 2 == (1/2^52:Rat)
#guard binadeBudget FloatFormat.binary64 (-1073) == underQ FloatFormat.binary64
#guard binadeBudget tinyFmt (-3) == (1/32:Rat)
#guard match ulpRefine tinyFmt tinyGate (fun i => pt (tinyQ i)) 2 [(1,1)] with
  | none => false
  | some (B,C) => decide (1/256 ≤ B ∧ B ≤ C)
#guard (ulpRefine FloatFormat.binary64 overflowGate (fun i => pt (overflowQ i)) 3 [(2,1)]).isNone
#guard match ulpRefine FloatFormat.binary64 aliasGate (fun _ => pt 1) 2 [(1,1)] with
  | none => false
  | some (B,C) => decide (B=0 ∧ C=0)
#guard match ulpRefine FloatFormat.binary64 complexPilotGate complexControlInput 42 [(30,1),(40,-1)],
    exactRefine FloatFormat.binary64 complexPilotGate complexControlInput 42 [(30,1),(40,-1)] with
  | some (B,C),some (D,E) => decide (2 ≤ B ∧ B ≤ C ∧ B < D ∧ C ≤ E)
  | _,_ => false
end Pilot241IEEE

namespace Pilot241Dag
structure DBall where
  c : Dyadic
  r : Dyadic
def DBall.toBall (A : DBall) : Ball := ⟨A.c.toRat,A.r.toRat⟩
def dmag (x : Dyadic) : Dyadic := if 0 ≤ x then x else -x
theorem dmag_toRat (x : Dyadic) : (dmag x).toRat = mag x.toRat := by
  have h : (0 : Dyadic) ≤ x ↔ (0 : Rat) ≤ x.toRat := by
    rw [← Dyadic.toRat_le_toRat_iff,Dyadic.toRat_zero]
  by_cases hx : (0 : Dyadic) ≤ x
  · simp [dmag,mag,hx,h.mp hx]
  · have hn : ¬ (0 : Rat) ≤ x.toRat := fun hp => hx (h.mpr hp)
    simp [dmag,mag,hx,hn,Dyadic.toRat_neg]
def dcap (A : DBall) : Dyadic := dmag A.c+A.r
def dadd (A B : DBall) : DBall := ⟨A.c+B.c,A.r+B.r⟩
def dneg (A : DBall) : DBall := ⟨-A.c,A.r⟩
def dmul (A B : DBall) : DBall :=
  ⟨A.c*B.c,dmag A.c*B.r+dmag B.c*A.r+A.r*B.r⟩
def dinflate (A : DBall) (b : Dyadic) : DBall := ⟨A.c,A.r+b⟩
theorem dcap_toRat (A : DBall) : (dcap A).toRat = cap A.toBall := by
  simp [dcap,cap,DBall.toBall,Dyadic.toRat_add,dmag_toRat]
theorem dadd_toBall (A B : DBall) : (dadd A B).toBall=badd A.toBall B.toBall := by
  simp [dadd,badd,DBall.toBall,Dyadic.toRat_add]
theorem dneg_toBall (A : DBall) : (dneg A).toBall=bneg A.toBall := by
  simp [dneg,bneg,DBall.toBall,Dyadic.toRat_neg]
theorem dmul_toBall (A B : DBall) : (dmul A B).toBall=bmul A.toBall B.toBall := by
  simp [dmul,bmul,DBall.toBall,Dyadic.toRat_add,Dyadic.toRat_mul,dmag_toRat]
theorem dinflate_toBall (A : DBall) (b : Dyadic) :
    (dinflate A b).toBall=⟨A.c.toRat,A.r.toRat+b.toRat⟩ := by
  simp [dinflate,DBall.toBall,Dyadic.toRat_add]
theorem dmul_sound (A B : DBall) (x y : Rat)
    (hx : encl A.toBall x) (hy : encl B.toBall y) :
    encl (dmul A B).toBall (x*y) := by
  rw [dmul_toBall]
  exact encl_mul A.toBall B.toBall x y hx hy
#print axioms dmag_toRat
#print axioms dcap_toRat
#print axioms dadd_toBall
#print axioms dneg_toBall
#print axioms dmul_toBall
#print axioms dinflate_toBall
#print axioms dmul_sound
end Pilot241Dag

namespace Pilot241Dag
def devalBall (v : Nat → DBall) (input : DBall) : ArithmeticGate → DBall
  | .input => input
  | .add j k => dadd (v j) (v k)
  | .sub j k => dadd (v j) (dneg (v k))
  | .mul j k => dmul (v j) (v k)
  | .cast j => v j
theorem devalBall_toBall (v : Nat → DBall) (input : DBall) (a : ArithmeticGate) :
    (devalBall v input a).toBall=evalBall (fun j => (v j).toBall) input.toBall a := by
  cases a <;> simp [devalBall,evalBall,dadd_toBall,dneg_toBall,dmul_toBall]

def denclose (g : Nat → ArithmeticGate) (inputs : Nat → DBall)
    (beta : Nat → Dyadic) : Nat → Nat → DBall
  | 0,_ => ⟨0,0⟩
  | n+1,i => if i=n then
      dinflate (devalBall (denclose g inputs beta n) (inputs n) (g n)) (beta n)
    else denclose g inputs beta n i

theorem denclose_toBall (g : Nat → ArithmeticGate) (inputs : Nat → DBall)
    (beta : Nat → Dyadic) (n i : Nat) :
    (denclose g inputs beta n i).toBall =
      enclose g (fun j => (inputs j).toBall) (fun j => (beta j).toRat) n i := by
  induction n generalizing i with
  | zero => simp [denclose,enclose,DBall.toBall,Dyadic.toRat_zero]
  | succ n ih =>
    by_cases h : i=n
    · subst i
      simp only [denclose,enclose,if_true,dinflate_toBall]
      have he := devalBall_toBall (denclose g inputs beta n) (inputs n) (g n)
      simp only [ih] at he
      change (⟨(devalBall (denclose g inputs beta n) (inputs n) (g n)).toBall.c, (devalBall (denclose g inputs beta n) (inputs n) (g n)).toBall.r+(beta n).toRat⟩ : Ball) = _
      rw [he]
    · simp only [denclose,enclose,if_neg h,ih]

def droundedEnclose (g : Nat → ArithmeticGate) (inputs : Nat → DBall)
    (u eta : Nat → Dyadic) : Nat → Nat → DBall × Dyadic
  | 0,_ => (⟨0,0⟩,0)
  | n+1,i => if i=n then
      let A := devalBall (fun j => (droundedEnclose g inputs u eta n j).1) (inputs n) (g n)
      let b := u n*dcap A+eta n
      (dinflate A b,b)
    else droundedEnclose g inputs u eta n i

def projectRounded (v : DBall × Dyadic) : Ball × Rat := (v.1.toBall,v.2.toRat)

theorem droundedEnclose_toRat (g : Nat → ArithmeticGate) (inputs : Nat → DBall)
    (u eta : Nat → Dyadic) (n i : Nat) :
    projectRounded (droundedEnclose g inputs u eta n i) =
      roundedEnclose g (fun j => (inputs j).toBall) (fun j => (u j).toRat)
        (fun j => (eta j).toRat) n i := by
  induction n generalizing i with
  | zero => simp [projectRounded,droundedEnclose,roundedEnclose,DBall.toBall,Dyadic.toRat_zero]
  | succ n ih =>
    by_cases h : i=n
    · subst i
      let A := devalBall (fun j => (droundedEnclose g inputs u eta n j).1) (inputs n) (g n)
      have hp (j : Nat) := congrArg Prod.fst (ih j)
      have ha := devalBall_toBall (fun j => (droundedEnclose g inputs u eta n j).1) (inputs n) (g n)
      change A.toBall = _ at ha
      have hp' (j : Nat) : (droundedEnclose g inputs u eta n j).1.toBall =
          (roundedEnclose g (fun j => (inputs j).toBall) (fun j => (u j).toRat)
            (fun j => (eta j).toRat) n j).1 := hp j
      simp only [hp'] at ha
      let b := u n*dcap A+eta n
      have hb : b.toRat=(u n).toRat*cap A.toBall+(eta n).toRat := by
        simp [b,Dyadic.toRat_add,Dyadic.toRat_mul,dcap_toRat]
      simp only [droundedEnclose,if_true]
      change projectRounded (dinflate A b,b) = _
      simp only [projectRounded,dinflate_toBall]
      change ((⟨A.toBall.c,A.toBall.r+b.toRat⟩ : Ball),b.toRat) = _
      rw [hb,ha]
      simp only [roundedEnclose,if_true]
    · simp only [droundedEnclose,roundedEnclose,if_neg h,ih]

#print axioms devalBall_toBall
#print axioms denclose_toBall
#print axioms droundedEnclose_toRat
end Pilot241Dag

namespace Pilot241Dag
def dpreBall (g : Nat → ArithmeticGate) (inputs : Nat → DBall)
    (u eta : Nat → Dyadic) (i : Nat) : DBall :=
  devalBall (fun j => (droundedEnclose g inputs u eta i j).1) (inputs i) (g i)

theorem dpreBall_toBall (g : Nat → ArithmeticGate) (inputs : Nat → DBall)
    (u eta : Nat → Dyadic) (i : Nat) :
    (dpreBall g inputs u eta i).toBall =
      preBall g (fun j => (inputs j).toBall) (fun j => (u j).toRat)
        (fun j => (eta j).toRat) i := by
  have hp (j : Nat) : (droundedEnclose g inputs u eta i j).1.toBall =
      (roundedEnclose g (fun j => (inputs j).toBall) (fun j => (u j).toRat)
        (fun j => (eta j).toRat) i j).1 :=
    congrArg Prod.fst (droundedEnclose_toRat g inputs u eta i j)
  simp only [dpreBall,preBall,devalBall_toBall,hp]

def drangeCheck (g : Nat → ArithmeticGate) (inputs : Nat → DBall)
    (u eta limit : Nat → Dyadic) : Nat → Bool
  | 0 => true
  | i+1 => drangeCheck g inputs u eta limit i &&
      decide (dcap (dpreBall g inputs u eta i) ≤ limit i)

theorem drangeCheck_eq (g : Nat → ArithmeticGate) (inputs : Nat → DBall)
    (u eta limit : Nat → Dyadic) (n : Nat) :
    drangeCheck g inputs u eta limit n =
      rangeCheck g (fun j => (inputs j).toBall) (fun j => (u j).toRat)
        (fun j => (eta j).toRat) (fun j => (limit j).toRat) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [drangeCheck,rangeCheck,ih]
    have hp : (dcap (dpreBall g inputs u eta n) ≤ limit n) ↔
        (cap (preBall g (fun j => (inputs j).toBall) (fun j => (u j).toRat)
          (fun j => (eta j).toRat) n) ≤ (limit n).toRat) := by
      rw [← Dyadic.toRat_le_toRat_iff,dcap_toRat,dpreBall_toBall]
    simp only [hp]

def dcomputedParents (g : Nat → ArithmeticGate) (inputs : Nat → DBall)
    (u eta : Nat → Dyadic) (n i : Nat) : BTerms :=
  if i<n then gateBalls (fun j => (denclose g inputs (fun _ => 0) n j).toBall)
    (fun j => (droundedEnclose g inputs u eta n j).1.toBall) (g i) else []

def dcomputedBeta (g : Nat → ArithmeticGate) (inputs : Nat → DBall)
    (u eta : Nat → Dyadic) (n i : Nat) : Rat :=
  if i<n then (droundedEnclose g inputs u eta n i).2.toRat else 0

theorem dcomputedParents_eq (g : Nat → ArithmeticGate) (inputs : Nat → DBall)
    (u eta : Nat → Dyadic) (n : Nat) :
    dcomputedParents g inputs u eta n =
      computedParents g (fun j => (inputs j).toBall) (fun j => (u j).toRat)
        (fun j => (eta j).toRat) n := by
  funext i
  have hp (j : Nat) : (droundedEnclose g inputs u eta n j).1.toBall =
      (roundedEnclose g (fun j => (inputs j).toBall) (fun j => (u j).toRat)
        (fun j => (eta j).toRat) n j).1 :=
    congrArg Prod.fst (droundedEnclose_toRat g inputs u eta n j)
  simp only [dcomputedParents,computedParents,denclose_toBall,Dyadic.toRat_zero,hp]

theorem dcomputedBeta_eq (g : Nat → ArithmeticGate) (inputs : Nat → DBall)
    (u eta : Nat → Dyadic) (n : Nat) :
    dcomputedBeta g inputs u eta n =
      computedBeta g (fun j => (inputs j).toBall) (fun j => (u j).toRat)
        (fun j => (eta j).toRat) n := by
  funext i
  have hb : (droundedEnclose g inputs u eta n i).2.toRat =
      (roundedEnclose g (fun j => (inputs j).toBall) (fun j => (u j).toRat)
        (fun j => (eta j).toRat) n i).2 :=
    congrArg Prod.snd (droundedEnclose_toRat g inputs u eta n i)
  simp only [dcomputedBeta,computedBeta,hb]

def danalyze (g : Nat → ArithmeticGate) (inputs : Nat → DBall)
    (u eta : Nat → Dyadic) (n : Nat) (roots : Terms) : Rat × Rat :=
  let parents := dcomputedParents g inputs u eta n
  let beta := dcomputedBeta g inputs u eta n
  let S := reverseBalls parents n ⟨pointBalls roots,[]⟩
  (bBudget beta S.done,budget (independentRad parents beta n) roots)

theorem danalyze_eq (g : Nat → ArithmeticGate) (inputs : Nat → DBall)
    (u eta : Nat → Dyadic) (n : Nat) (roots : Terms) :
    danalyze g inputs u eta n roots =
      analyze g (fun j => (inputs j).toBall) (fun j => (u j).toRat)
        (fun j => (eta j).toRat) n roots := by
  simp only [danalyze,analyze,dcomputedParents_eq,dcomputedBeta_eq]

def dguardedAnalyze (g : Nat → ArithmeticGate) (inputs : Nat → DBall)
    (u eta limit : Nat → Dyadic) (n : Nat) (roots : Terms) : Option (Rat × Rat) :=
  if drangeCheck g inputs u eta limit n then some (danalyze g inputs u eta n roots) else none

theorem dguardedAnalyze_eq (g : Nat → ArithmeticGate) (inputs : Nat → DBall)
    (u eta limit : Nat → Dyadic) (n : Nat) (roots : Terms) :
    dguardedAnalyze g inputs u eta limit n roots =
      guardedAnalyze g (fun j => (inputs j).toBall) (fun j => (u j).toRat)
        (fun j => (eta j).toRat) (fun j => (limit j).toRat) n roots := by
  simp only [dguardedAnalyze,guardedAnalyze,drangeCheck_eq,danalyze_eq]

#print axioms dpreBall_toBall
#print axioms drangeCheck_eq
#print axioms dcomputedParents_eq
#print axioms dcomputedBeta_eq
#print axioms danalyze_eq
#print axioms dguardedAnalyze_eq

def dyadicControlGate (i : Nat) : ArithmeticGate :=
  if i=1 then .mul 0 0 else if i=2 then .sub 1 0 else .input
def dyadicControlBox (_ : Nat) : DBall := ⟨Dyadic.ofIntWithPrec 3 1,Dyadic.ofIntWithPrec 1 3⟩
def dyadicControlU (_ : Nat) : Dyadic := Dyadic.ofIntWithPrec 1 53
def dyadicControlEta (_ : Nat) : Dyadic := Dyadic.ofIntWithPrec 1 1075
#guard (dguardedAnalyze dyadicControlGate dyadicControlBox dyadicControlU dyadicControlEta
    (fun _ => Dyadic.ofIntWithPrec 16 0) 3 [(2,1)]).isSome
#guard (dguardedAnalyze dyadicControlGate dyadicControlBox dyadicControlU dyadicControlEta
    (fun _ => Dyadic.ofIntWithPrec 2 0) 3 [(2,1)]).isNone
end Pilot241Dag

namespace Pilot241Materialize
def ref {α : Type} (z : α) (step : (Nat → α) → Nat → α) : Nat → Nat → α
  | 0,_ => z
  | n+1,i => if i=n then step (ref z step n) n else ref z step n i

def tab {α : Type} (z : α) (step : (Nat → α) → Nat → α) : Nat → Array α
  | 0 => #[]
  | n+1 =>
    let a := tab z step n
    a.push (step (fun j => a[j]?.getD z) n)

theorem tab_size {α : Type} (z : α) (step : (Nat → α) → Nat → α) (n : Nat) :
    (tab z step n).size=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tab,Array.size_push,ih]

theorem tab_ref {α : Type} (z : α) (step : (Nat → α) → Nat → α) (n i : Nat) :
    (tab z step n)[i]?.getD z=ref z step n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have hv : (fun j => (tab z step n)[j]?.getD z) = ref z step n := funext ih
    simp only [tab,Array.getElem?_push,tab_size,hv,ref]
    by_cases h : i=n <;> simp [h,ih]

def exStep (v : Nat → Nat) (i : Nat) : Nat :=
  if i=0 then 1 else v (i-1)+v (i-1)
#guard tab 0 exStep 6 == #[1,2,4,8,16,32]
#print axioms tab_size
#print axioms tab_ref
end Pilot241Materialize

namespace Pilot241Dag
def droundStep (g : Nat → ArithmeticGate) (inputs : Nat → DBall)
    (u eta : Nat → Dyadic) (v : Nat → DBall × Dyadic) (i : Nat) : DBall × Dyadic :=
  let A := devalBall (fun j => (v j).1) (inputs i) (g i)
  let b := u i*dcap A+eta i
  (dinflate A b,b)
def dZero : DBall × Dyadic := (⟨0,0⟩,0)
theorem dround_ref (g : Nat → ArithmeticGate) (inputs : Nat → DBall)
    (u eta : Nat → Dyadic) (n i : Nat) :
    Pilot241Materialize.ref dZero (droundStep g inputs u eta) n i =
      droundedEnclose g inputs u eta n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have hh := funext ih
    simp only [Pilot241Materialize.ref,droundedEnclose,hh,droundStep]
def droundTable (g : Nat → ArithmeticGate) (inputs : Nat → DBall)
    (u eta : Nat → Dyadic) (n : Nat) : Array (DBall × Dyadic) :=
  Pilot241Materialize.tab dZero (droundStep g inputs u eta) n

theorem droundTable_exact (g : Nat → ArithmeticGate) (inputs : Nat → DBall)
    (u eta : Nat → Dyadic) (n i : Nat) :
    projectRounded ((droundTable g inputs u eta n)[i]?.getD dZero) =
      roundedEnclose g (fun j => (inputs j).toBall) (fun j => (u j).toRat)
        (fun j => (eta j).toRat) n i := by
  rw [droundTable,Pilot241Materialize.tab_ref,dround_ref,droundedEnclose_toRat]
#print axioms dround_ref
#print axioms droundTable_exact

#guard ((droundTable dyadicControlGate dyadicControlBox dyadicControlU dyadicControlEta 3).size == 3)
end Pilot241Dag

namespace Pilot241Dag
theorem rounded_prefix_stable (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (u eta : Nat → Rat) (n m j : Nat) (hj : j < m) (hm : m ≤ n) :
    roundedEnclose g inputs u eta n j=roundedEnclose g inputs u eta m j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : m=n+1
    · subst m; rfl
    · have hne : j≠n := by omega
      simp only [roundedEnclose,if_neg hne]
      exact ih (by omega)

theorem evalBall_rank_congr (v w : Nat → Ball) (A : Ball) (g : ArithmeticGate)
    (i : Nat) (hl : gateLower i g) (h : ∀ j, j < i → v j = w j) :
    evalBall v A g=evalBall w A g := by
  cases g with
  | input => rfl
  | add j k => simp only [evalBall,h j hl.1,h k hl.2]
  | sub j k => simp only [evalBall,h j hl.1,h k hl.2]
  | mul j k => simp only [evalBall,h j hl.1,h k hl.2]
  | cast j => exact h j hl

def dtableIdeal (g : Nat → ArithmeticGate) (inputs : Nat → DBall) (n : Nat) :
    Array (DBall × Dyadic) :=
  droundTable g inputs (fun _ => 0) (fun _ => 0) n

theorem rounded_zero_eq (g : Nat → ArithmeticGate) (inputs : Nat → Ball) (n i : Nat) :
    (roundedEnclose g inputs (fun _ => 0) (fun _ => 0) n i).1 =
      enclose g inputs (fun _ => 0) n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    by_cases h : i=n
    · subst i
      simp only [roundedEnclose,enclose,if_true,ih]
      simp <;> grind
    · simp only [roundedEnclose,enclose,if_neg h,ih]

theorem dtableIdeal_exact (g : Nat → ArithmeticGate) (inputs : Nat → DBall)
    (n i : Nat) :
    ((dtableIdeal g inputs n)[i]?.getD dZero).1.toBall =
      enclose g (fun j => (inputs j).toBall) (fun _ => 0) n i := by
  have h := congrArg Prod.fst (droundTable_exact g inputs (fun _ => 0) (fun _ => 0) n i)
  simpa only [dtableIdeal,projectRounded,Dyadic.toRat_zero,rounded_zero_eq] using h

def tablePre (g : Nat → ArithmeticGate) (inputs : Nat → DBall)
    (a : Array (DBall × Dyadic)) (i : Nat) : DBall :=
  devalBall (fun j => (a[j]?.getD dZero).1) (inputs i) (g i)

theorem tablePre_exact (g : Nat → ArithmeticGate) (inputs : Nat → DBall)
    (u eta : Nat → Dyadic) (n i : Nat) (hi : i ≤ n)
    (hl : gateLower i (g i)) :
    (tablePre g inputs (droundTable g inputs u eta n) i).toBall =
      preBall g (fun j => (inputs j).toBall) (fun j => (u j).toRat)
        (fun j => (eta j).toRat) i := by
  have hp (j : Nat) : ((droundTable g inputs u eta n)[j]?.getD dZero).1.toBall =
      (roundedEnclose g (fun j => (inputs j).toBall) (fun j => (u j).toRat)
        (fun j => (eta j).toRat) n j).1 :=
    congrArg Prod.fst (droundTable_exact g inputs u eta n j)
  simp only [tablePre,devalBall_toBall,hp,preBall]
  apply evalBall_rank_congr _ _ _ _ i hl
  intro j hj
  rw [rounded_prefix_stable _ _ _ _ n i j hj hi]

def tableGuard (g : Nat → ArithmeticGate) (inputs : Nat → DBall)
    (a : Array (DBall × Dyadic)) (limit : Nat → Dyadic) : Nat → Bool
  | 0 => true
  | i+1 => tableGuard g inputs a limit i &&
      decide (dcap (tablePre g inputs a i) ≤ limit i)

theorem tableGuard_exact (g : Nat → ArithmeticGate) (inputs : Nat → DBall)
    (u eta limit : Nat → Dyadic) (n m : Nat) (hm : m ≤ n)
    (hl : ∀ i, gateLower i (g i)) :
    tableGuard g inputs (droundTable g inputs u eta n) limit m =
      rangeCheck g (fun j => (inputs j).toBall) (fun j => (u j).toRat)
        (fun j => (eta j).toRat) (fun j => (limit j).toRat) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [tableGuard,rangeCheck,ih (by omega)]
    have hp : (dcap (tablePre g inputs (droundTable g inputs u eta n) m) ≤ limit m) ↔
        (cap (preBall g (fun j => (inputs j).toBall) (fun j => (u j).toRat)
          (fun j => (eta j).toRat) m) ≤ (limit m).toRat) := by
      rw [← Dyadic.toRat_le_toRat_iff,dcap_toRat,tablePre_exact g inputs u eta n m (by omega) (hl m)]
    simp only [hp]

def tableAnalyze (g : Nat → ArithmeticGate) (inputs : Nat → DBall)
    (u eta : Nat → Dyadic) (n : Nat) (roots : Terms) : Rat × Rat :=
  let a := dtableIdeal g inputs n
  let f := droundTable g inputs u eta n
  let parents := fun i => if i<n then gateBalls
    (fun j => (a[j]?.getD dZero).1.toBall)
    (fun j => (f[j]?.getD dZero).1.toBall) (g i) else []
  let beta := fun i => if i<n then (f[i]?.getD dZero).2.toRat else 0
  let S := reverseBalls parents n ⟨pointBalls roots,[]⟩
  (bBudget beta S.done,budget (independentRad parents beta n) roots)

theorem tableAnalyze_exact (g : Nat → ArithmeticGate) (inputs : Nat → DBall)
    (u eta : Nat → Dyadic) (n : Nat) (roots : Terms) :
    tableAnalyze g inputs u eta n roots =
      analyze g (fun j => (inputs j).toBall) (fun j => (u j).toRat)
        (fun j => (eta j).toRat) n roots := by
  have hf (j : Nat) : ((droundTable g inputs u eta n)[j]?.getD dZero).1.toBall =
      (roundedEnclose g (fun j => (inputs j).toBall) (fun j => (u j).toRat)
        (fun j => (eta j).toRat) n j).1 :=
    congrArg Prod.fst (droundTable_exact g inputs u eta n j)
  have hb (j : Nat) : ((droundTable g inputs u eta n)[j]?.getD dZero).2.toRat =
      (roundedEnclose g (fun j => (inputs j).toBall) (fun j => (u j).toRat)
        (fun j => (eta j).toRat) n j).2 :=
    congrArg Prod.snd (droundTable_exact g inputs u eta n j)
  simp only [tableAnalyze,analyze,dtableIdeal_exact,hf,hb] <;> rfl

def tableGuarded (g : Nat → ArithmeticGate) (inputs : Nat → DBall)
    (u eta limit : Nat → Dyadic) (n : Nat) (roots : Terms) : Option (Rat × Rat) :=
  if tableGuard g inputs (droundTable g inputs u eta n) limit n then
    some (tableAnalyze g inputs u eta n roots) else none

theorem tableGuarded_exact (g : Nat → ArithmeticGate) (inputs : Nat → DBall)
    (u eta limit : Nat → Dyadic) (n : Nat) (roots : Terms)
    (hl : ∀ i, gateLower i (g i)) :
    tableGuarded g inputs u eta limit n roots =
      guardedAnalyze g (fun j => (inputs j).toBall) (fun j => (u j).toRat)
        (fun j => (eta j).toRat) (fun j => (limit j).toRat) n roots := by
  simp only [tableGuarded,guardedAnalyze,tableGuard_exact g inputs u eta limit n n (by omega) hl,tableAnalyze_exact]

#print axioms rounded_prefix_stable
#print axioms dtableIdeal_exact
#print axioms tablePre_exact
#print axioms tableGuard_exact
#print axioms tableAnalyze_exact
#print axioms tableGuarded_exact
end Pilot241Dag

namespace Pilot241IEEE
open Pilot241Dag
open FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model

-- Use the same prepared actual table for range checks, coefficient
-- enclosures, original budgets and the half-ULP refinement.
def tableUlpBeta (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → DBall) (f : Array (DBall × Dyadic)) (n i : Nat) : Rat :=
  if i<n then
    let old := fun j => if j<n then (f[j]?.getD dZero).2.toRat else 0
    let b := min (old i) (exactHint fmt g (fun j => (inputs j).toBall) old i)
    match upperBinade (dcap (tablePre g inputs f i)).toRat with
    | none => b
    | some k => min b (binadeBudget fmt k)
  else 0

theorem tableUlpBeta_exact (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → DBall) (u eta : Nat → Dyadic) (n i : Nat)
    (hl : ∀ j, gateLower j (g j))
    (hu : (fun j => (u j).toRat) = (fun _ => unitQ fmt))
    (he : (fun j => (eta j).toRat) = etaAt fmt g) :
    tableUlpBeta fmt g inputs (droundTable g inputs u eta n) n i =
      ulpBeta fmt g (fun j => (inputs j).toBall) n i := by
  by_cases hi : i<n
  · have hb (j : Nat) :
        ((droundTable g inputs u eta n)[j]?.getD dZero).2.toRat =
          (roundedEnclose g (fun j => (inputs j).toBall) (fun _ => unitQ fmt)
            (etaAt fmt g) n j).2 := by
      have hh := congrArg Prod.snd (droundTable_exact g inputs u eta n j)
      simpa only [projectRounded,hu,he] using hh
    have ho : (fun j => if j<n then ((droundTable g inputs u eta n)[j]?.getD dZero).2.toRat else 0) =
        computedBeta g (fun j => (inputs j).toBall) (fun _ => unitQ fmt) (etaAt fmt g) n := by
      funext j
      simp only [computedBeta,hb]
    have hp : (dcap (tablePre g inputs (droundTable g inputs u eta n) i)).toRat =
        cap (preBall g (fun j => (inputs j).toBall) (fun _ => unitQ fmt) (etaAt fmt g) i) := by
      rw [dcap_toRat,tablePre_exact g inputs u eta n i (by omega) (hl i),hu,he]
    have hoi := congrFun ho i
    simp only [if_pos hi] at hoi
    simp only [tableUlpBeta,ulpBeta,ulpHint,exactBeta,if_pos hi,ho,hp,hoi]
  · simp only [tableUlpBeta,ulpBeta,if_neg hi]

def tableUlpRefine (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → DBall) (u eta limit : Nat → Dyadic) (n : Nat) (roots : Terms) :
    Option (Rat × Rat) :=
  let f := droundTable g inputs u eta n
  if tableGuard g inputs f limit n then
    let a := dtableIdeal g inputs n
    some (fixedAnalyze g (fun j => (a[j]?.getD dZero).1.toBall)
      (fun j => (f[j]?.getD dZero).1.toBall) (tableUlpBeta fmt g inputs f n) n roots)
  else none

theorem tableUlpRefine_eq (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → DBall) (u eta limit : Nat → Dyadic) (n : Nat) (roots : Terms)
    (hl : ∀ j, gateLower j (g j))
    (hu : (fun j => (u j).toRat) = (fun _ => unitQ fmt))
    (he : (fun j => (eta j).toRat) = etaAt fmt g)
    (hm : (fun j => (limit j).toRat) = (fun _ => maxQ fmt)) :
    tableUlpRefine fmt g inputs u eta limit n roots =
      ulpRefine fmt g (fun j => (inputs j).toBall) n roots := by
  have hf (j : Nat) : ((droundTable g inputs u eta n)[j]?.getD dZero).1.toBall =
      (roundedEnclose g (fun j => (inputs j).toBall) (fun _ => unitQ fmt)
        (etaAt fmt g) n j).1 := by
    have hh := congrArg Prod.fst (droundTable_exact g inputs u eta n j)
    simpa only [projectRounded,hu,he] using hh
  have hb : tableUlpBeta fmt g inputs (droundTable g inputs u eta n) n =
      ulpBeta fmt g (fun j => (inputs j).toBall) n :=
    funext (fun i => tableUlpBeta_exact fmt g inputs u eta n i hl hu he)
  have hc := tableGuard_exact g inputs u eta limit n n (by omega) hl
  simp only [hu,he,hm] at hc
  simp only [tableUlpRefine,ulpRefine,hc,dtableIdeal_exact,hf,hb]

#print axioms tableUlpBeta_exact
#print axioms tableUlpRefine_eq

-- Executable inputs for binary64, not a proof of automatic conversion.
def table64Eta (g : Nat → ArithmeticGate) (i : Nat) : Dyadic :=
  match g i with
  | .input | .mul _ _ => Dyadic.ofIntWithPrec 1 1075
  | _ => 0
def table64Max (_ : Nat) : Dyadic :=
  Dyadic.ofIntWithPrec (2^53-1) (-971)
#guard (tableUlpRefine FloatFormat.binary64 dyadicControlGate dyadicControlBox
  dyadicControlU (table64Eta dyadicControlGate) table64Max 3 [(2,1)]) ==
  ulpRefine FloatFormat.binary64 dyadicControlGate (fun j => (dyadicControlBox j).toBall) 3 [(2,1)]
#guard (tableUlpRefine FloatFormat.binary64 aliasGate (fun _ => ⟨1,0⟩)
  dyadicControlU (table64Eta aliasGate) table64Max 2 [(1,1)]) == some (0,0)
#guard (tableUlpRefine FloatFormat.binary64 overflowGate
  (fun _ => ⟨table64Max 0,0⟩) dyadicControlU (table64Eta overflowGate) table64Max 3 [(2,1)]).isNone
end Pilot241IEEE

namespace Pilot241CheckedDyadic
def checkedDyadic (q : Rat) : Option Dyadic :=
  let d := Dyadic.ofIntWithPrec q.num (Int.ofNat q.den.log2)
  if d.toRat=q then some d else none

theorem checkedDyadic_sound (q : Rat) (d : Dyadic)
    (h : checkedDyadic q=some d) : d.toRat=q := by
  unfold checkedDyadic at h
  dsimp only at h
  split at h
  next he =>
    have hd := Option.some.inj h
    rw [←hd]
    exact he
  next => contradiction

def checkedBox (c r : Rat) : Option (Dyadic × Dyadic) := do
  let a ← checkedDyadic c
  let b ← checkedDyadic r
  return (a,b)
theorem checkedBox_sound (c r : Rat) (d : Dyadic × Dyadic)
    (h : checkedBox c r=some d) : d.1.toRat=c ∧ d.2.toRat=r := by
  cases hc : checkedDyadic c with
  | none => simp [checkedBox,hc] at h
  | some a =>
    cases hr : checkedDyadic r with
    | none => simp [checkedBox,hc,hr] at h
    | some b =>
      have hd : (a,b)=d := by simpa [checkedBox,hc,hr] using h
      rw [←hd]
      exact ⟨checkedDyadic_sound c a hc,checkedDyadic_sound r b hr⟩

def runExact (q : Rat) (ref : Rat → Rat) (fast : Dyadic → Rat) : Rat :=
  match checkedDyadic q with
  | some d => fast d
  | none => ref q
theorem runExact_eq (q : Rat) (ref : Rat → Rat) (fast : Dyadic → Rat)
    (h : ∀ d, fast d=ref d.toRat) : runExact q ref fast=ref q := by
  unfold runExact
  split
  next d hd => rw [h,checkedDyadic_sound q d hd]
  next => rfl

#guard (checkedDyadic (1/3:Rat)).isNone
#guard (checkedDyadic (-1/7:Rat)).isNone
#guard (checkedDyadic (0:Rat)).isSome
#guard (checkedDyadic (-3/8:Rat)).isSome
#guard (checkedDyadic (1/2^1075:Rat)).isSome
#guard (checkedBox (1/2) (1/3)).isNone
#guard (checkedBox (-3/2) (1/8)).isSome
#print axioms checkedDyadic_sound
#print axioms checkedBox_sound
#print axioms runExact_eq
end Pilot241CheckedDyadic

namespace Pilot241CheckedDyadic
def checkedVector (q : Nat → Rat) : Nat → Option (Array Dyadic)
  | 0 => some #[]
  | n+1 => do
    let a ← checkedVector q n
    let d ← checkedDyadic (q n)
    return a.push d

theorem checkedVector_sound (q : Nat → Rat) (n : Nat) (a : Array Dyadic)
    (h : checkedVector q n = some a) :
    a.size = n ∧ ∀ i, i < n → (a[i]?.getD 0).toRat = q i := by
  induction n generalizing a with
  | zero =>
    have ha : (#[] : Array Dyadic) = a := by simpa [checkedVector] using h
    subst a
    exact ⟨rfl,fun i hi => by omega⟩
  | succ n ih =>
    cases hc : checkedVector q n with
    | none => simp [checkedVector,hc] at h
    | some b =>
      cases hd : checkedDyadic (q n) with
      | none => simp [checkedVector,hc,hd] at h
      | some d =>
        have ha : b.push d = a := by simpa [checkedVector,hc,hd] using h
        subst a
        obtain ⟨hs,hp⟩ := ih b hc
        constructor
        · simp [Array.size_push,hs]
        · intro i hi
          by_cases he : i = n
          · subst i
            simp only [Array.getElem?_push,hs,if_true,Option.getD_some]
            exact checkedDyadic_sound (q n) d hd
          · simp only [Array.getElem?_push,hs,if_neg he]
            exact hp i (by omega)

def runVector {α : Type} (q : Nat → Rat) (n : Nat)
    (ref : (Nat → Rat) → α) (fast : (Nat → Dyadic) → α) : α :=
  match checkedVector q n with
  | none => ref q
  | some a => fast (fun i => a[i]?.getD 0)

theorem runVector_eq {α : Type} (q : Nat → Rat) (n : Nat)
    (ref : (Nat → Rat) → α) (fast : (Nat → Dyadic) → α)
    (hlocal : ∀ v w, (∀ i, i < n → v i = w i) → ref v = ref w)
    (hfast : ∀ d, fast d = ref (fun i => (d i).toRat)) :
    runVector q n ref fast = ref q := by
  unfold runVector
  split
  next => rfl
  next a ha =>
    rw [hfast]
    exact hlocal _ _ (checkedVector_sound q n a ha).2

#guard (checkedVector (fun i => if i = 3 then 1/3 else 1/2) 3).isSome
#guard (checkedVector (fun i => if i = 3 then 1/3 else 1/2) 4).isNone
#guard (checkedVector (fun _ => 1/3) 0).isSome
#print axioms checkedVector_sound
#print axioms runVector_eq
end Pilot241CheckedDyadic

namespace Pilot241Dag
open Pilot241CheckedDyadic

theorem enclose_inputs_congr (g : Nat → ArithmeticGate) (A B : Nat → Ball)
    (beta : Nat → Rat) (n : Nat) (h : ∀ i, i < n → A i = B i) :
    enclose g A beta n = enclose g B beta n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh := ih (fun i hi => h i (by omega))
    funext j
    simp only [enclose,hh,h n (by omega)]

theorem rounded_inputs_congr (g : Nat → ArithmeticGate) (A B : Nat → Ball)
    (u eta : Nat → Rat) (n : Nat) (h : ∀ i, i < n → A i = B i) :
    roundedEnclose g A u eta n = roundedEnclose g B u eta n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh := ih (fun i hi => h i (by omega))
    funext j
    simp only [roundedEnclose,hh,h n (by omega)]

theorem range_inputs_congr (g : Nat → ArithmeticGate) (A B : Nat → Ball)
    (u eta limit : Nat → Rat) (n : Nat) (h : ∀ i, i < n → A i = B i) :
    rangeCheck g A u eta limit n = rangeCheck g B u eta limit n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh := ih (fun i hi => h i (by omega))
    have hr := rounded_inputs_congr g A B u eta n (fun i hi => h i (by omega))
    simp only [rangeCheck,hh,preBall,hr,h n (by omega)] <;> rfl

theorem guarded_inputs_congr (g : Nat → ArithmeticGate) (A B : Nat → Ball)
    (u eta limit : Nat → Rat) (n : Nat) (roots : Terms)
    (h : ∀ i, i < n → A i = B i) :
    guardedAnalyze g A u eta limit n roots = guardedAnalyze g B u eta limit n roots := by
  have he := enclose_inputs_congr g A B (fun _ => 0) n h
  have hr := rounded_inputs_congr g A B u eta n h
  have hp : computedParents g A u eta n = computedParents g B u eta n := by
    funext i
    simp only [computedParents,he,hr]
  have hb : computedBeta g A u eta n = computedBeta g B u eta n := by
    funext i
    simp only [computedBeta,hr]
  simp only [guardedAnalyze,range_inputs_congr g A B u eta limit n h,analyze,hp,hb]

def dispatchGuarded (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (u eta limit : Nat → Dyadic) (n : Nat) (roots : Terms) : Option (Rat × Rat) :=
  let fallback := fun _ : Unit => guardedAnalyze g inputs (fun i => (u i).toRat)
    (fun i => (eta i).toRat) (fun i => (limit i).toRat) n roots
  match checkedVector (fun i => (inputs i).c) n, checkedVector (fun i => (inputs i).r) n with
  | some c, some r =>
    tableGuarded g (fun i => ⟨c[i]?.getD 0,r[i]?.getD 0⟩) u eta limit n roots
  | _,_ => fallback ()

theorem dispatchGuarded_exact (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (u eta limit : Nat → Dyadic) (n : Nat) (roots : Terms)
    (hl : ∀ i, gateLower i (g i)) :
    dispatchGuarded g inputs u eta limit n roots =
      guardedAnalyze g inputs (fun i => (u i).toRat) (fun i => (eta i).toRat)
        (fun i => (limit i).toRat) n roots := by
  cases hc : checkedVector (fun i => (inputs i).c) n with
  | none => simp [dispatchGuarded,hc]
  | some c =>
    cases hr : checkedVector (fun i => (inputs i).r) n with
    | none => simp [dispatchGuarded,hc,hr]
    | some r =>
      simp only [dispatchGuarded,hc,hr,tableGuarded_exact _ _ _ _ _ _ _ hl]
      apply guarded_inputs_congr
      intro i hi
      have h₁ := (checkedVector_sound (fun i => (inputs i).c) n c hc).2 i hi
      have h₂ := (checkedVector_sound (fun i => (inputs i).r) n r hr).2 i hi
      cases h : inputs i
      simp only [h] at h₁ h₂
      simp [DBall.toBall,h₁,h₂]

#print axioms enclose_inputs_congr
#print axioms rounded_inputs_congr
#print axioms range_inputs_congr
#print axioms guarded_inputs_congr
#print axioms dispatchGuarded_exact

#guard (dispatchGuarded dyadicControlGate (fun _ => ⟨3/2,1/8⟩)
  dyadicControlU dyadicControlEta (fun _ => 16) 3 [(2,1)]).isSome
#guard (dispatchGuarded dyadicControlGate (fun _ => ⟨3/2,1/8⟩)
  dyadicControlU dyadicControlEta (fun _ => 2) 3 [(2,1)]).isNone
#guard (dispatchGuarded dyadicControlGate (fun _ => ⟨1/3,1/7⟩)
  dyadicControlU dyadicControlEta (fun _ => 16) 3 [(2,1)]) ==
    guardedAnalyze dyadicControlGate (fun _ => ⟨1/3,1/7⟩)
      (fun i => (dyadicControlU i).toRat) (fun i => (dyadicControlEta i).toRat)
      (fun _ => 16) 3 [(2,1)]
end Pilot241Dag

namespace Pilot241IEEE
open Pilot241Dag
open Pilot241CheckedDyadic
open FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model

theorem ulpRefine_inputs_congr (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (A B : Nat → Ball) (n : Nat) (roots : Terms)
    (h : ∀ i, i < n → A i = B i) :
    ulpRefine fmt g A n roots = ulpRefine fmt g B n roots := by
  let u := fun _ : Nat => unitQ fmt
  let eta := etaAt fmt g
  have hI := enclose_inputs_congr g A B (fun _ => 0) n h
  have hF := rounded_inputs_congr g A B u eta n h
  have hguard := range_inputs_congr g A B u eta (fun _ => maxQ fmt) n h
  have hb : computedBeta g A u eta n = computedBeta g B u eta n := by
    funext j
    simp only [computedBeta,hF]
  have hx : exactBeta fmt g A n = exactBeta fmt g B n := by
    funext i
    by_cases hi : i < n
    · simp only [exactBeta,if_pos hi]
      change min (computedBeta g A u eta n i)
        (exactHint fmt g A (computedBeta g A u eta n) i) =
        min (computedBeta g B u eta n i)
          (exactHint fmt g B (computedBeta g B u eta n) i)
      rw [hb]
      cases hg : g i <;> simp only [exactHint,hg,h i hi]
    · simp only [exactBeta,if_neg hi]
  have hβ : ulpBeta fmt g A n = ulpBeta fmt g B n := by
    funext i
    by_cases hi : i < n
    · have hp : preBall g A u eta i = preBall g B u eta i := by
        have hh := rounded_inputs_congr g A B u eta i (fun j hj => h j (by omega))
        simp only [preBall,hh,h i hi]
      simp only [ulpBeta,if_pos hi,ulpHint,hx]
      change (match upperBinade (cap (preBall g A u eta i)) with
        | none => exactBeta fmt g B n i
        | some k => min (exactBeta fmt g B n i) (binadeBudget fmt k)) =
        (match upperBinade (cap (preBall g B u eta i)) with
        | none => exactBeta fmt g B n i
        | some k => min (exactBeta fmt g B n i) (binadeBudget fmt k))
      rw [hp]
    · simp only [ulpBeta,if_neg hi]
  unfold ulpRefine
  change (if rangeCheck g A u eta (fun _ => maxQ fmt) n then
    some (fixedAnalyze g (enclose g A (fun _ => 0) n)
      (fun j => (roundedEnclose g A u eta n j).1) (ulpBeta fmt g A n) n roots)
    else none) = _
  rw [hguard,hI,hF,hβ]

def formatScalars (fmt : FloatFormat) : Nat → Rat
  | 0 => unitQ fmt
  | 1 => underQ fmt
  | _ => maxQ fmt

def vectorEta (g : Nat → ArithmeticGate) (p : Array Dyadic) (i : Nat) : Dyadic :=
  match g i with
  | .input | .mul _ _ => p[1]?.getD 0
  | _ => 0

def dispatchUlpRefine (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (n : Nat) (roots : Terms) : Option (Rat × Rat) :=
  match checkedVector (formatScalars fmt) 3,
      checkedVector (fun i => (inputs i).c) n,
      checkedVector (fun i => (inputs i).r) n with
  | some p, some c, some r =>
    tableUlpRefine fmt g (fun i => ⟨c[i]?.getD 0,r[i]?.getD 0⟩)
      (fun _ => p[0]?.getD 0) (vectorEta g p) (fun _ => p[2]?.getD 0) n roots
  | _,_,_ => ulpRefine fmt g inputs n roots

theorem dispatchUlpRefine_eq (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (n : Nat) (roots : Terms)
    (hl : ∀ i, gateLower i (g i)) :
    dispatchUlpRefine fmt g inputs n roots = ulpRefine fmt g inputs n roots := by
  cases hp : checkedVector (formatScalars fmt) 3 with
  | none => simp [dispatchUlpRefine,hp]
  | some p =>
    cases hc : checkedVector (fun i => (inputs i).c) n with
    | none => simp [dispatchUlpRefine,hp,hc]
    | some c =>
      cases hr : checkedVector (fun i => (inputs i).r) n with
      | none => simp [dispatchUlpRefine,hp,hc,hr]
      | some r =>
        have hs := (checkedVector_sound (formatScalars fmt) 3 p hp).2
        have hu : (fun _ : Nat => (p[0]?.getD 0).toRat) = (fun _ => unitQ fmt) := by
          funext i
          exact hs 0 (by omega)
        have hη : (p[1]?.getD 0).toRat = underQ fmt := hs 1 (by omega)
        have he : (fun i => (vectorEta g p i).toRat) = etaAt fmt g := by
          funext i
          cases hg : g i <;> simp only [vectorEta,etaAt,hg,hη,Dyadic.toRat_zero]
        have hm : (fun _ : Nat => (p[2]?.getD 0).toRat) = (fun _ => maxQ fmt) := by
          funext i
          exact hs 2 (by omega)
        simp only [dispatchUlpRefine,hp,hc,hr]
        rw [tableUlpRefine_eq _ _ _ _ _ _ _ _ hl hu he hm]
        apply ulpRefine_inputs_congr
        intro i hi
        have h₁ := (checkedVector_sound (fun i => (inputs i).c) n c hc).2 i hi
        have h₂ := (checkedVector_sound (fun i => (inputs i).r) n r hr).2 i hi
        cases hh : inputs i
        simp only [hh] at h₁ h₂
        simp [DBall.toBall,h₁,h₂]

#print axioms ulpRefine_inputs_congr
#print axioms dispatchUlpRefine_eq

#guard (checkedVector (formatScalars FloatFormat.binary64) 3).isSome
#guard (dispatchUlpRefine FloatFormat.binary64 dyadicControlGate
    (fun _ => ⟨3/2,1/8⟩) 3 [(2,1)]) ==
    ulpRefine FloatFormat.binary64 dyadicControlGate (fun _ => ⟨3/2,1/8⟩) 3 [(2,1)]
#guard (dispatchUlpRefine FloatFormat.binary64 dyadicControlGate
    (fun _ => ⟨1/3,1/7⟩) 3 [(2,1)]) ==
    ulpRefine FloatFormat.binary64 dyadicControlGate (fun _ => ⟨1/3,1/7⟩) 3 [(2,1)]
#guard (dispatchUlpRefine FloatFormat.binary64 aliasGate
    (fun _ => ⟨1,0⟩) 2 [(1,1)]) == some (0,0)
#guard (dispatchUlpRefine FloatFormat.binary64 overflowGate
    (fun _ => ⟨maxQ FloatFormat.binary64,0⟩) 3 [(2,1)]).isNone
end Pilot241IEEE

namespace Pilot241IEEE
open Pilot241Dag
open FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model

def timingRatZero : Ball × Rat := (⟨0,0⟩,0)
def timingRatStep (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (u eta : Nat → Rat) (v : Nat → Ball × Rat) (i : Nat) : Ball × Rat :=
  let A := evalBall (fun j => (v j).1) (inputs i) (g i)
  let b := u i*cap A+eta i
  (⟨A.c,A.r+b⟩,b)
def timingRatTable (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (u eta : Nat → Rat) (n : Nat) : Array (Ball × Rat) :=
  Pilot241Materialize.tab timingRatZero (timingRatStep g inputs u eta) n

def timingRatGuard (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (f : Array (Ball × Rat)) : Nat → Bool
  | 0 => true
  | i+1 => timingRatGuard fmt g inputs f i &&
      decide (cap (evalBall (fun j => (f[j]?.getD timingRatZero).1) (inputs i) (g i)) ≤ maxQ fmt)

def timingRatUlp (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (n : Nat) (roots : Terms) : Option (Rat × Rat) :=
  let f := timingRatTable g inputs (fun _ => unitQ fmt) (etaAt fmt g) n
  let F := fun j => (f[j]?.getD timingRatZero).1
  if timingRatGuard fmt g inputs f n then
    let a := timingRatTable g inputs (fun _ => 0) (fun _ => 0) n
    let old := fun j => if j < n then (f[j]?.getD timingRatZero).2 else 0
    let beta := fun i => if i < n then
      let b := min (old i) (exactHint fmt g inputs old i)
      match upperBinade (cap (evalBall F (inputs i) (g i))) with
      | none => b
      | some k => min b (binadeBudget fmt k)
      else 0
    some (fixedAnalyze g (fun j => (a[j]?.getD timingRatZero).1) F beta n roots)
  else none

def timingInput (s i : Nat) : Ball :=
  if i < 10 then
    let a := Int.ofNat (((s+1)*6364136223846793005 + (i+1)*1442695040888963407) % (2^53)) - Int.ofNat (2^52)
    let r : Rat := if s%3=0 then 0 else if s%3=1 then 1/64 else 1
    ⟨(a:Rat)/2^50,r⟩
  else ⟨0,0⟩
def timingRoots : Terms := [(30,1),(40,-1)]
def timingCase (mode s : Nat) : Option (Rat × Rat) :=
  if mode=0 then timingRatUlp FloatFormat.binary64 complexPilotGate (timingInput s) 42 timingRoots
  else dispatchUlpRefine FloatFormat.binary64 complexPilotGate (timingInput s) 42 timingRoots

def timingPass (mode : Nat) : IO (Nat × Int) := do
  let t ← IO.monoNanosNow
  let mut chk : Int := 0
  for s in [:120] do
    match timingCase mode s with
    | none => throw (IO.userError "unexpected reject")
    | some (b,c) => chk := chk + b.num % 1009 + c.num % 1009
  let t2 ← IO.monoNanosNow
  return (t2-t,chk)

-- All equality controls are deterministic; elapsed time is advisory only.
#eval do
  for s in [:120] do
    let a := timingCase 0 s
    let b := timingCase 1 s
    unless a.isSome && a==b do throw (IO.userError s!"IEEE mismatch {s}")
  for s in [:6] do
    unless timingCase 0 s == ulpRefine FloatFormat.binary64 complexPilotGate (timingInput s) 42 timingRoots do
      throw (IO.userError s!"IEEE reference mismatch {s}")
  let q := fun i => if i=0 then (⟨1/3,1/7⟩ : Ball) else timingInput 0 i
  unless timingRatUlp FloatFormat.binary64 complexPilotGate q 42 timingRoots ==
      dispatchUlpRefine FloatFormat.binary64 complexPilotGate q 42 timingRoots do
    throw (IO.userError "IEEE rational fallback mismatch")
  IO.println "IEEE_TIMING_EQUALITY 120 dyadic graphs, 6 reference controls, 1 fallback"
  for i in [:7] do
    let modes := if i%2=0 then [0,1] else [1,0]
    for m in modes do
      let (t,c) ← timingPass m
      IO.println s!"IEEE_TIMING mode={m} ns={t} checksum={c}"
end Pilot241IEEE

namespace Pilot241Dag
def nestedBall (A B : Ball) : Prop :=
  A.c = B.c ∧ 0 ≤ A.r ∧ A.r ≤ B.r

theorem nestedBall_refl (A : Ball) (h : 0 ≤ A.r) : nestedBall A A :=
  ⟨rfl,h,Rat.le_refl⟩

theorem nestedBall_cap (A B : Ball) (h : nestedBall A B) : cap A ≤ cap B := by
  rcases h with ⟨hc,_,hr⟩
  unfold cap
  rw [hc]
  grind

theorem nestedBall_add (A A' B B' : Ball)
    (ha : nestedBall A A') (hb : nestedBall B B') :
    nestedBall (badd A B) (badd A' B') := by
  rcases ha with ⟨hc,ha,hr⟩
  rcases hb with ⟨hd,hb,hs⟩
  refine ⟨?_,Rat.add_nonneg ha hb,?_⟩
  · simp only [badd,hc,hd]
  · change A.r+B.r ≤ A'.r+B'.r
    grind

theorem nestedBall_neg (A B : Ball) (h : nestedBall A B) :
    nestedBall (bneg A) (bneg B) := by
  rcases h with ⟨hc,h0,hr⟩
  exact ⟨by simp only [bneg,hc],h0,hr⟩

theorem nestedBall_mul (A A' B B' : Ball)
    (ha : nestedBall A A') (hb : nestedBall B B') :
    nestedBall (bmul A B) (bmul A' B') := by
  rcases ha with ⟨hc,ha,hr⟩
  rcases hb with ⟨hd,hb,hs⟩
  have ha' : 0 ≤ A'.r := Rat.le_trans ha hr
  have h1 := Rat.mul_le_mul_of_nonneg_left hs (mag_nonneg A'.c)
  have h2 := Rat.mul_le_mul_of_nonneg_left hr (mag_nonneg B'.c)
  have h3 := Rat.mul_le_mul_of_nonneg_right hr hb
  have h4 := Rat.mul_le_mul_of_nonneg_left hs ha'
  refine ⟨?_,?_,?_⟩
  · simp only [bmul,hc,hd]
  · exact Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg (mag_nonneg _) hb)
      (Rat.mul_nonneg (mag_nonneg _) ha)) (Rat.mul_nonneg ha hb)
  · simp only [bmul,hc,hd]
    grind

theorem nestedBall_inflate (A B : Ball) (a b : Rat)
    (h : nestedBall A B) (ha : 0 ≤ a) (hab : a ≤ b) :
    nestedBall ⟨A.c,A.r+a⟩ ⟨B.c,B.r+b⟩ := by
  rcases h with ⟨hc,h0,hr⟩
  exact ⟨hc,Rat.add_nonneg h0 ha,by grind⟩

theorem nestedBall_eval (v w : Nat → Ball) (A B : Ball)
    (g : ArithmeticGate) (h : ∀ j, nestedBall (v j) (w j))
    (hAB : nestedBall A B) : nestedBall (evalBall v A g) (evalBall w B g) := by
  cases g with
  | input => exact hAB
  | add j k => exact nestedBall_add _ _ _ _ (h j) (h k)
  | sub j k => exact nestedBall_add _ _ _ _ (h j) (nestedBall_neg _ _ (h k))
  | mul j k => exact nestedBall_mul _ _ _ _ (h j) (h k)
  | cast j => exact h j

theorem enclose_nested (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (a b : Nat → Rat) (n i : Nat)
    (hinput : ∀ j, 0 ≤ (inputs j).r)
    (h0 : ∀ j, 0 ≤ a j) (hab : ∀ j, a j ≤ b j) :
    nestedBall (enclose g inputs a n i) (enclose g inputs b n i) := by
  induction n generalizing i with
  | zero => exact ⟨rfl,Rat.le_refl,Rat.le_refl⟩
  | succ n ih =>
    by_cases h : i = n
    · subst i
      simp only [enclose,if_true]
      exact nestedBall_inflate _ _ _ _ (nestedBall_eval _ _ _ _ _ ih
        (nestedBall_refl _ (hinput n))) (h0 n) (hab n)
    · simp only [enclose,if_neg h]
      exact ih i

#print axioms nestedBall_cap
#print axioms nestedBall_mul
#print axioms nestedBall_eval
#print axioms enclose_nested
end Pilot241Dag

namespace Pilot241Dag
-- The old budget is an independently valid cap; the new oracle may use
-- the smaller pre-round ball. No monotonicity of the oracle is assumed.
def refinedEnclose (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (old : Nat → Rat) (oracle : Nat → Ball → Rat) : Nat → Nat → Ball × Rat
  | 0,_ => (⟨0,0⟩,0)
  | n+1,i => if i = n then
      let A := evalBall (fun j => (refinedEnclose g inputs old oracle n j).1) (inputs n) (g n)
      let b := min (old n) (oracle n A)
      (⟨A.c,A.r+b⟩,b)
    else refinedEnclose g inputs old oracle n i

theorem refinedEnclose_sound (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (old : Nat → Rat) (oracle : Nat → Ball → Rat) (x X : Nat → Rat) (n : Nat)
    (hl : ∀ i, gateLower i (g i))
    (hin : ∀ i, i < n → g i = .input → encl (inputs i) (x i))
    (hold : ∀ i, i < n → mag (arithmeticResidual g x X i) ≤ old i)
    (hnew : ∀ i, i < n → ∀ A, encl A (gateValue X (x i) (g i)) →
      mag (arithmeticResidual g x X i) ≤ oracle i A) :
    ∀ i, i < n → encl (refinedEnclose g inputs old oracle n i).1 (X i) ∧
      mag (arithmeticResidual g x X i) ≤ (refinedEnclose g inputs old oracle n i).2 ∧
      (refinedEnclose g inputs old oracle n i).2 ≤ old i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have hh := ih (fun i hi => hin i (by omega)) (fun i hi => hold i (by omega))
      (fun i hi => hnew i (by omega))
    intro i hi
    by_cases h : i = n
    · subst i
      let A := evalBall (fun j => (refinedEnclose g inputs old oracle n j).1) (inputs n) (g n)
      have ha : encl A (gateValue X (x n) (g n)) :=
        evalBall_sound _ X n (g n) (inputs n) (x n) (hl n)
          (fun j hj => (hh j hj).1) (hin n (by omega))
      have hb : mag (arithmeticResidual g x X n) ≤ min (old n) (oracle n A) := by
        have h1 := hold n (by omega)
        have h2 := hnew n (by omega) A ha
        grind
      have hc := encl_inflate _ _ _ _ ha hb
      have eq : gateValue X (x n) (g n)+arithmeticResidual g x X n = X n := by
        simp only [arithmeticResidual]
        grind
      rw [eq] at hc
      simp only [refinedEnclose,if_true]
      exact ⟨hc,hb,by grind⟩
    · simp only [refinedEnclose,if_neg h]
      exact hh i (by omega)

theorem refinedEnclose_nested (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (old : Nat → Rat) (oracle : Nat → Ball → Rat) (n i : Nat)
    (hin : ∀ j, 0 ≤ (inputs j).r)
    (ho : ∀ j, 0 ≤ old j)
    (hn : ∀ j A, 0 ≤ oracle j A) :
    nestedBall (refinedEnclose g inputs old oracle n i).1 (enclose g inputs old n i) := by
  induction n generalizing i with
  | zero => exact ⟨rfl,Rat.le_refl,Rat.le_refl⟩
  | succ n ih =>
    by_cases h : i = n
    · subst i
      simp only [refinedEnclose,enclose,if_true]
      apply nestedBall_inflate
      · exact nestedBall_eval _ _ _ _ _ ih (nestedBall_refl _ (hin n))
      · have h1 := ho n
        have h2 := hn n (evalBall (fun j => (refinedEnclose g inputs old oracle n j).1)
          (inputs n) (g n))
        grind
      · grind
    · simp only [refinedEnclose,enclose,if_neg h]
      exact ih i

#print axioms refinedEnclose_sound
#print axioms refinedEnclose_nested
end Pilot241Dag

namespace Pilot241Threshold
def refine (old low t q : Rat) : Rat :=
  if q < t then min old low else old

theorem refine_le_old (old low t q : Rat) : refine old low t q ≤ old := by
  unfold refine
  split <;> grind
theorem refine_nonneg (old low t q : Rat) (ho : 0 ≤ old) (hl : 0 ≤ low) :
    0 ≤ refine old low t q := by
  unfold refine
  split <;> grind
theorem refine_mono (old low t a b : Rat) (hab : a ≤ b) :
    refine old low t a ≤ refine old low t b := by
  by_cases hb : b < t
  · have ha : a < t := by grind
    simp [refine,ha,hb]
  · simp only [refine,if_neg hb]
    exact refine_le_old old low t a
theorem refine_sound (old low t q e : Rat) (ho : e ≤ old)
    (hl : q < t → e ≤ low) : e ≤ refine old low t q := by
  by_cases h : q < t
  · have h' := hl h
    simp only [refine,if_pos h]
    grind
  · simpa only [refine,if_neg h] using ho

def target (old low t ideal : Rat) : Bool := decide (ideal < t ∧ low < old)

theorem skip_exact (old low t ideal q : Rat) (hq : ideal ≤ q)
    (hs : target old low t ideal = false) :
    refine old low t q = old := by
  by_cases h : q < t
  · have hi : ideal < t := by grind
    have hl : old ≤ low := by
      by_cases hh : low < old
      · simp [target,hi,hh] at hs
      · grind
    simp only [refine,if_pos h]
    grind
  · simp [refine,h]

#guard refine 1 (1/2) 1 (1-1/1024) == (1/2:Rat)
#guard refine 1 (1/2) 1 1 == (1:Rat)
#guard refine 1 (1/2) 1 (1+1/1024) == (1:Rat)
#guard target 1 (1/2) 1 1 == false
#guard target 1 (1/2) 1 (1-1/1024) == true
#print axioms refine_le_old
#print axioms refine_nonneg
#print axioms refine_mono
#print axioms refine_sound
#print axioms skip_exact
end Pilot241Threshold

namespace Pilot241IEEE
open Pilot241Dag
open FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model

-- The old beta remains an independently valid cap. Both policies
-- use a checked strict threshold, so no binade-search completeness is needed.
def adaptiveBinade (single : Bool) (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (i : Nat) (A : Ball) : Option Int :=
  if single then
    (upperBinade (cap (preBall g inputs (fun _ => unitQ fmt) (etaAt fmt g) i))).map (fun k => k-1)
  else upperBinade (cap A)

def adaptiveOracle (single : Bool) (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (n i : Nat) (A : Ball) : Rat :=
  let old := ulpBeta fmt g inputs n i
  match adaptiveBinade single fmt g inputs i A with
  | none => old
  | some k => if cap A < (2:Rat)^k then binadeBudget fmt k else old

theorem adaptiveOracle_sound (single : Bool) (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (x : Nat → Rat) (w : Nat → Model fmt) (n i : Nat)
    (hf : fmt.isIEEE=true) (hw : w i=wordStep fmt w (x i) (g i))
    (hfinite : isFinite (w i)=true)
    (hold : mag (arithmeticResidual g x (fun j => decodeQ (w j)) i) ≤ ulpBeta fmt g inputs n i)
    (A : Ball) (hA : encl A (gateValue (fun j => decodeQ (w j)) (x i) (g i))) :
    mag (arithmeticResidual g x (fun j => decodeQ (w j)) i) ≤
      adaptiveOracle single fmt g inputs n i A := by
  unfold adaptiveOracle
  split
  next => exact hold
  next k hk =>
    split
    next ht =>
      exact word_halfUlp fmt g x w i hf hw hfinite k
        (lt_of_le_of_lt (encl_cap _ _ hA) ht)
    next => exact hold

def adaptiveBeta (single : Bool) (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (n i : Nat) : Rat :=
  (refinedEnclose g inputs (ulpBeta fmt g inputs n)
    (adaptiveOracle single fmt g inputs n) n i).2

def adaptiveRefine (single : Bool) (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (n : Nat) (roots : Terms) : Option (Rat × Rat) :=
  if rangeCheck g inputs (fun _ => unitQ fmt) (etaAt fmt g) (fun _ => maxQ fmt) n then
    some (fixedAnalyze g (enclose g inputs (fun _ => 0) n)
      (fun i => (roundedEnclose g inputs (fun _ => unitQ fmt) (etaAt fmt g) n i).1)
      (adaptiveBeta single fmt g inputs n) n roots)
  else none

theorem refinedEnclose_outside (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (old : Nat → Rat) (oracle : Nat → Ball → Rat) (n i : Nat) (hi : n ≤ i) :
    refinedEnclose g inputs old oracle n i = (⟨0,0⟩,0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hne : i ≠ n := by omega
    simp only [refinedEnclose,if_neg hne]
    exact ih (by omega)

theorem adaptiveRefine_sound (single : Bool) (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (q : Nat → Rat) (n : Nat) (roots : Terms)
    (hf : fmt.isIEEE = true) (hl : ∀ i, gateLower i (g i))
    (hin : ∀ i, i < n → g i = .input → encl (inputs i) (q i))
    (hlo : below n roots) (B C : Rat)
    (h : adaptiveRefine single fmt g inputs n roots=some (B,C)) :
    let w := wordEval fmt g q n
    let x := idealEval g q n
    let base := fixedAnalyze g (enclose g inputs (fun _ => 0) n)
      (fun i => (roundedEnclose g inputs (fun _ => unitQ fmt) (etaAt fmt g) n i).1)
      (ulpBeta fmt g inputs n) n roots
    (∀ i, i < n → isFinite (w i)=true) ∧
      -B ≤ dot (fun j => decodeQ (w j)-x j) roots ∧
      dot (fun j => decodeQ (w j)-x j) roots ≤ B ∧
      B ≤ C ∧ B ≤ base.1 ∧ C ≤ base.2 := by
  dsimp only
  unfold adaptiveRefine at h
  split at h
  next hc =>
    let x := idealEval g q n
    let w := wordEval fmt g q n
    let X := fun j => decodeQ (w j)
    let u := fun _ : Nat => unitQ fmt
    let eta := etaAt fmt g
    let old := computedBeta g inputs u eta n
    have hi : ∀ i, i < n → g i = .input → encl (inputs i) (x i) := by
      intro i hi hg
      simpa only [x,idealEval_literal g q hl n i hi hg] using hin i hi hg
    have hid := idealEval_semantics g q hl n
    have hword := wordEval_semantics fmt g q hl n
    have hu : ∀ i, 0 ≤ u i := fun _ => unit_nonneg fmt
    have heta : ∀ i, 0 ≤ eta i := by
      intro i
      unfold eta etaAt
      cases g i <;> simp [under_nonneg]
    have hstep : ∀ i, i < n → (∀ j, j < i → isFinite (w j)=true) →
        mag (gateValue X (x i) (g i)) ≤ maxQ fmt →
        isFinite (w i)=true ∧ mag (arithmeticResidual g x X i) ≤
          u i*mag (gateValue X (x i) (g i))+eta i :=
      fun i hi hp hr => word_contract fmt g x w i hf (hl i) (hword i hi) hp hr
    have hguard := guardedEnclose_sound g inputs u eta (fun _ => maxQ fmt)
      x X (fun i => isFinite (w i)=true) n hl hi hu hstep hc
    have hround := roundedEnclose_sound g inputs u eta x X n hl hi hu heta
      (fun i hi => (hguard i hi).2.2)
    have hI : ∀ i, i < n → encl (enclose g inputs (fun _ => 0) n i) (x i) := by
      apply enclose_sound g inputs (fun _ => 0) x x n hl hi
      intro i hi
      have he : x i=gateValue x (x i) (g i) := hid i hi
      rw [← he]
      simp [mag]
    have hbeta : ∀ i, i < n → mag (arithmeticResidual g x X i) ≤ ulpBeta fmt g inputs n i := by
      intro i hi'
      have hbase : mag (arithmeticResidual g x X i) ≤ old i := by
        simpa only [old,computedBeta,if_pos hi'] using (hround i hi').2.2
      have hex : mag (arithmeticResidual g x X i) ≤ exactBeta fmt g inputs n i := by
        simp only [exactBeta,if_pos hi']
        exact le_min hbase (exactHint_sound fmt g inputs x w old i (hword i hi') (hi i hi') hbase)
      have hprefix := guardedEnclose_sound g inputs u eta (fun _ => maxQ fmt)
        x X (fun j => isFinite (w j)=true) i hl
        (fun j hj => hi j (by omega)) hu (fun j hj => hstep j (by omega))
        (rangeCheck_prefix g inputs u eta (fun _ => maxQ fmt) n i (by omega) hc)
      have hpre : encl (preBall g inputs u eta i) (gateValue X (x i) (g i)) :=
        evalBall_sound _ X i (g i) (inputs i) (x i) (hl i)
          (fun j hj => (hprefix j hj).2.1) (hi i hi')
      simp only [ulpBeta,if_pos hi']
      exact ulpHint_sound fmt g inputs x w n i hf (hword i hi') (hguard i hi').1 hpre hex

    have hnew : ∀ i, i < n → ∀ A, encl A (gateValue X (x i) (g i)) →
        mag (arithmeticResidual g x X i) ≤ adaptiveOracle single fmt g inputs n i A := by
      intro i hi' A hA
      exact adaptiveOracle_sound single fmt g inputs x w n i hf (hword i hi')
        (hguard i hi').1 (hbeta i hi') A hA
    have hr := refinedEnclose_sound g inputs (ulpBeta fmt g inputs n)
      (adaptiveOracle single fmt g inputs n) x X n hl hi hbeta hnew
    have he : ∀ i, i < n → mag (arithmeticResidual g x X i) ≤
        adaptiveBeta single fmt g inputs n i := fun i hi' => (hr i hi').2.1
    have hnonneg : ∀ i, 0 ≤ adaptiveBeta single fmt g inputs n i := by
      intro i
      by_cases hi' : i < n
      · exact Rat.le_trans (mag_nonneg _) (he i hi')
      · simp only [adaptiveBeta,refinedEnclose_outside _ _ _ _ _ _ (by omega : n ≤ i)] <;> exact Rat.le_refl
    have hle : ∀ i, adaptiveBeta single fmt g inputs n i ≤ ulpBeta fmt g inputs n i := by
      intro i
      by_cases hi' : i < n
      · exact (hr i hi').2.2
      · simp only [adaptiveBeta,refinedEnclose_outside _ _ _ _ _ _ (by omega : n ≤ i),
          ulpBeta,if_neg hi'] <;> exact Rat.le_refl
    have hm := fixedAnalyze_sound_mono g (enclose g inputs (fun _ => 0) n)
      (fun i => (roundedEnclose g inputs u eta n i).1) x X
      (adaptiveBeta single fmt g inputs n) (ulpBeta fmt g inputs n) n roots hl hI
      (fun i hi => (hguard i hi).2.1) hid hnonneg he hle hlo
    have heq := Option.some.inj h
    dsimp only at hm
    rw [heq] at hm
    exact ⟨fun i hi => (hguard i hi).1,hm⟩
  next hc => contradiction

#print axioms adaptiveOracle_sound
#print axioms refinedEnclose_outside
#print axioms adaptiveRefine_sound

-- Keep the overflow guard and alias zero behavior.
#guard (adaptiveRefine false FloatFormat.binary64 aliasGate
  (fun _ => ⟨1,0⟩) 2 [(1,1)]) == some (0,0)
#guard (adaptiveRefine true FloatFormat.binary64 aliasGate
  (fun _ => ⟨1,0⟩) 2 [(1,1)]) == some (0,0)
#guard (adaptiveRefine false FloatFormat.binary64 overflowGate
  (fun _ => ⟨maxQ FloatFormat.binary64,0⟩) 3 [(2,1)]).isNone
end Pilot241IEEE

namespace Pilot241Closure
def mark (dep : Nat → Nat → Bool) (s : Nat → Bool) (i : Nat) : Nat → Bool :=
  fun j => s j || (s i && dep i j)
def close (dep : Nat → Nat → Bool) : Nat → (Nat → Bool) → Nat → Bool
  | 0, s => s
  | n+1, s => close dep n (mark dep s n)

theorem mark_ext (dep : Nat → Nat → Bool) (s : Nat → Bool) (i j : Nat)
    (h : s j = true) : mark dep s i j = true := by simp [mark,h]
theorem close_ext (dep : Nat → Nat → Bool) (n : Nat) (s : Nat → Bool) (j : Nat)
    (h : s j = true) : close dep n s j = true := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih => exact ih (mark dep s n) (mark_ext dep s n j h)
theorem close_high (dep : Nat → Nat → Bool)
    (hr : ∀ i j, dep i j = true → j < i)
    (n : Nat) (s : Nat → Bool) (j : Nat) (hj : n ≤ j) :
    close dep n s j = s j := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have hn : dep n j = false := by
      cases h : dep n j
      · rfl
      · have := hr n j h
        omega
    rw [close,ih (mark dep s n) (by omega)]
    simp [mark,hn]
theorem close_closed (dep : Nat → Nat → Bool)
    (hr : ∀ i j, dep i j = true → j < i)
    (n : Nat) (s : Nat → Bool) :
    ∀ i j, i < n → close dep n s i = true → dep i j = true →
      close dep n s j = true := by
  induction n generalizing s with
  | zero => intro i j hi; omega
  | succ n ih =>
    intro i j hi hs hd
    by_cases h : i=n
    · subst i
      change close dep n (mark dep s n) n = true at hs
      rw [close_high dep hr n (mark dep s n) n (by omega)] at hs
      have hself : dep n n = false := by
        cases hh : dep n n
        · rfl
        · have := hr n n hh
          omega
      have hn : s n = true := by simpa [mark,hself] using hs
      exact close_ext dep n (mark dep s n) j (by simp [mark,hn,hd])
    · exact ih (mark dep s n) i j (by omega) hs hd

theorem close_min (dep : Nat → Nat → Bool) (n : Nat) (s t : Nat → Bool)
    (ht : ∀ i j, i < n → t i = true → dep i j = true → t j = true)
    (hst : ∀ j, s j = true → t j = true) :
    ∀ j, close dep n s j = true → t j = true := by
  induction n generalizing s with
  | zero => exact hst
  | succ n ih =>
    apply ih (fun i j hi => ht i j (by omega)) (s := mark dep s n)
    intro j h
    simp only [mark,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h | ⟨h,hd⟩
    · exact hst j h
    · exact ht n j (by omega) (hst n h) hd

def exampleDep (i j : Nat) : Bool :=
  (i==4 && j==2) || (i==2 && j==0) || (i==3 && j==1)
#guard (List.range 5).filter (close exampleDep 5 (fun i => i==4)) == [0,2,4]
#print axioms close_ext
#print axioms close_high
#print axioms close_closed
#print axioms close_min
end Pilot241Closure

namespace Pilot241Closure
def full {α : Type} (z : α) (step : (Nat → α) → Nat → α) : Nat → Nat → α
  | 0,_ => z
  | n+1,i => if i = n then step (full z step n) n else full z step n i

def selected {α : Type} (z : α) (step : (Nat → α) → Nat → α)
    (s : Nat → Bool) : Nat → Nat → α
  | 0,_ => z
  | n+1,i => if i = n then
      if s n then step (selected z step s n) n else z
    else selected z step s n i

theorem selected_eq {α : Type} (z : α) (step : (Nat → α) → Nat → α)
    (dep : Nat → Nat → Bool) (s : Nat → Bool) (n i : Nat)
    (congrStep : ∀ v w j, (∀ k, dep j k = true → v k = w k) → step v j = step w j)
    (closed : ∀ j k, j < n → s j = true → dep j k = true → s k = true)
    (hi : s i = true) :
    selected z step s n i = full z step n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have hc : ∀ j k, j < n → s j = true → dep j k = true → s k = true :=
      fun j k hj => closed j k (by omega)
    by_cases h : i = n
    · subst i
      simp only [selected,full,if_true,hi]
      apply congrStep
      intro k hk
      exact ih k hc (closed n k (by omega) hi hk)
    · simp only [selected,full,if_neg h]
      exact ih i hc hi

def selectedOutput {α β : Type} (z : α) (step : (Nat → α) → Nat → α)
    (s : Nat → Bool) (proj : α → β) (old : Nat → β) (n i : Nat) : β :=
  if s i then proj (selected z step s n i) else old i

theorem selectedOutput_eq {α β : Type} (z : α) (step : (Nat → α) → Nat → α)
    (dep : Nat → Nat → Bool) (targets : Nat → Bool) (proj : α → β)
    (old : Nat → β) (n i : Nat) (hi : i < n)
    (rank : ∀ j k, dep j k = true → k < j)
    (congrStep : ∀ v w j, (∀ k, dep j k = true → v k = w k) → step v j = step w j)
    (skip : ∀ j, j < n → targets j = false → proj (full z step n j) = old j) :
    selectedOutput z step (close dep n targets) proj old n i =
      proj (full z step n i) := by
  by_cases hs : close dep n targets i = true
  · simp only [selectedOutput,hs,if_true]
    rw [selected_eq z step dep _ n i congrStep (close_closed dep rank n targets) hs]
  · have ht : targets i = false := by
      cases h : targets i
      · rfl
      · exact False.elim (hs (close_ext dep n targets i h))
    simp only [selectedOutput,hs,if_false]
    exact (skip i hi ht).symm

def stepEx (v : Nat → Nat) (i : Nat) : Nat :=
  if i = 0 then 1 else v (i-1)+1
def depEx (i j : Nat) : Bool := i != 0 && j == i-1
#guard selected 0 stepEx (close depEx 6 (fun i => i == 3)) 6 3 == 4
#guard selected 0 stepEx (close depEx 6 (fun i => i == 3)) 6 5 == 0
#print axioms selected_eq
#print axioms selectedOutput_eq
end Pilot241Closure

namespace Pilot241Dag
open Pilot241Threshold

def gateDep (g : Nat → ArithmeticGate) (i j : Nat) : Bool :=
  match g i with
  | .input => false
  | .add k l | .sub k l | .mul k l => j == k || j == l
  | .cast k => j == k

theorem gateDep_rank (g : Nat → ArithmeticGate) (hl : ∀ i, gateLower i (g i))
    (i j : Nat) (h : gateDep g i j = true) : j < i := by
  have hh := hl i
  cases hg : g i <;> simp [gateDep,hg] at h <;> simp [gateLower,hg] at hh <;> omega

def thresholdStep (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (old low t : Nat → Rat) (v : Nat → Ball × Rat) (i : Nat) : Ball × Rat :=
  let A := evalBall (fun j => (v j).1) (inputs i) (g i)
  let b := refine (old i) (low i) (t i) (cap A)
  (⟨A.c,A.r+b⟩,b)

theorem thresholdStep_congr (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (old low t : Nat → Rat) (v w : Nat → Ball × Rat) (i : Nat)
    (h : ∀ j, gateDep g i j = true → v j = w j) :
    thresholdStep g inputs old low t v i = thresholdStep g inputs old low t w i := by
  unfold thresholdStep
  have he : evalBall (fun j => (v j).1) (inputs i) (g i) =
      evalBall (fun j => (w j).1) (inputs i) (g i) := by
    cases hg : g i with
    | input => rfl
    | add k l =>
      have hk := h k (by simp [gateDep,hg])
      have hl := h l (by simp [gateDep,hg])
      simp only [evalBall,hk,hl]
    | sub k l =>
      have hk := h k (by simp [gateDep,hg])
      have hl := h l (by simp [gateDep,hg])
      simp only [evalBall,hk,hl]
    | mul k l =>
      have hk := h k (by simp [gateDep,hg])
      have hl := h l (by simp [gateDep,hg])
      simp only [evalBall,hk,hl]
    | cast k =>
      have hk := h k (by simp [gateDep,hg])
      simp only [evalBall,hk]
  rw [he]

def thresholdZero : Ball × Rat := (⟨0,0⟩,0)

def thresholdFull (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (old low t : Nat → Rat) (n i : Nat) : Ball × Rat :=
  Pilot241Closure.full thresholdZero (thresholdStep g inputs old low t) n i

theorem thresholdFull_lower (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (old low t : Nat → Rat) (n i : Nat)
    (hin : ∀ j, 0 ≤ (inputs j).r)
    (ho : ∀ j, 0 ≤ old j) (hb : ∀ j, 0 ≤ low j) :
    nestedBall (enclose g inputs (fun _ => 0) n i)
      (thresholdFull g inputs old low t n i).1 := by
  induction n generalizing i with
  | zero => exact ⟨rfl,Rat.le_refl,Rat.le_refl⟩
  | succ n ih =>
    by_cases h : i = n
    · subst i
      simp only [enclose,thresholdFull,Pilot241Closure.full,if_true,thresholdStep]
      apply nestedBall_inflate
      · exact nestedBall_eval _ _ _ _ _ (fun j => ih j) (nestedBall_refl _ (hin n))
      · exact Rat.le_refl
      · apply refine_nonneg _ _ _ _ (ho n) (hb n)
    · simp only [enclose,thresholdFull,Pilot241Closure.full,if_neg h]
      exact ih i

def thresholdTargets (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (old low t : Nat → Rat) (i : Nat) : Bool :=
  target (old i) (low i) (t i)
    (cap (evalBall (enclose g inputs (fun _ => 0) i) (inputs i) (g i)))

theorem full_stable {α : Type} (z : α) (step : (Nat → α) → Nat → α)
    (n i : Nat) (hi : i < n) :
    Pilot241Closure.full z step n i = Pilot241Closure.full z step (i+1) i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i = n
    · subst i; rfl
    · calc
        Pilot241Closure.full z step (n+1) i = Pilot241Closure.full z step n i := by
          simp only [Pilot241Closure.full,if_neg h]
        _ = Pilot241Closure.full z step (i+1) i := ih (by omega)

theorem thresholdFull_skip (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (old low t : Nat → Rat) (n i : Nat) (hi : i < n)
    (hin : ∀ j, 0 ≤ (inputs j).r)
    (ho : ∀ j, 0 ≤ old j) (hb : ∀ j, 0 ≤ low j)
    (hs : thresholdTargets g inputs old low t i = false) :
    (thresholdFull g inputs old low t n i).2 = old i := by
  have h := full_stable thresholdZero (thresholdStep g inputs old low t) n i hi
  unfold thresholdFull
  rw [h]
  simp only [Pilot241Closure.full,if_true,thresholdStep]
  apply skip_exact (ideal := cap (evalBall (enclose g inputs (fun _ => 0) i) (inputs i) (g i)))
  · apply nestedBall_cap
    exact nestedBall_eval _ _ _ _ _ (fun j => thresholdFull_lower g inputs old low t i j hin ho hb)
      (nestedBall_refl _ (hin i))
  · exact hs

def thresholdSelective (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (old low t : Nat → Rat) (n i : Nat) : Rat :=
  Pilot241Closure.selectedOutput thresholdZero (thresholdStep g inputs old low t)
    (Pilot241Closure.close (gateDep g) n (thresholdTargets g inputs old low t))
    Prod.snd old n i

theorem thresholdSelective_eq (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (old low t : Nat → Rat) (n i : Nat) (hi : i < n)
    (hl : ∀ i, gateLower i (g i))
    (hin : ∀ j, 0 ≤ (inputs j).r)
    (ho : ∀ j, 0 ≤ old j) (hb : ∀ j, 0 ≤ low j) :
    thresholdSelective g inputs old low t n i = (thresholdFull g inputs old low t n i).2 := by
  exact Pilot241Closure.selectedOutput_eq thresholdZero (thresholdStep g inputs old low t)
    (gateDep g) (thresholdTargets g inputs old low t) Prod.snd old n i hi
    (gateDep_rank g hl) (thresholdStep_congr g inputs old low t)
    (fun j hj hs => thresholdFull_skip g inputs old low t n j hj hin ho hb hs)

#print axioms gateDep_rank
#print axioms thresholdFull_lower
#print axioms thresholdFull_skip
#print axioms thresholdSelective_eq
end Pilot241Dag

namespace Pilot241Dag
open Pilot241Threshold

def thresholdOracle (old low t : Nat → Rat) (i : Nat) (A : Ball) : Rat :=
  if cap A < t i then low i else old i

theorem min_thresholdOracle (old low t : Nat → Rat) (i : Nat) (A : Ball) :
    min (old i) (thresholdOracle old low t i A) =
      refine (old i) (low i) (t i) (cap A) := by
  by_cases h : cap A < t i
  · simp [thresholdOracle,refine,h]
  · simp [thresholdOracle,refine,h] <;> grind

theorem thresholdFull_refined (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (old low t : Nat → Rat) (n i : Nat) :
    thresholdFull g inputs old low t n i =
      refinedEnclose g inputs old (thresholdOracle old low t) n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    by_cases h : i = n
    · subst i
      have hh := funext ih
      change Pilot241Closure.full thresholdZero (thresholdStep g inputs old low t) n =
        refinedEnclose g inputs old (thresholdOracle old low t) n at hh
      simp only [thresholdFull,Pilot241Closure.full,refinedEnclose,if_true,
        thresholdStep,hh,min_thresholdOracle]
    · simp only [thresholdFull,Pilot241Closure.full,refinedEnclose,if_neg h]
      exact ih i

theorem thresholdSelective_refined_eq (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (old low t : Nat → Rat) (n i : Nat) (hi : i < n)
    (hl : ∀ i, gateLower i (g i))
    (hin : ∀ j, 0 ≤ (inputs j).r)
    (ho : ∀ j, 0 ≤ old j) (hb : ∀ j, 0 ≤ low j) :
    thresholdSelective g inputs old low t n i =
      (refinedEnclose g inputs old (thresholdOracle old low t) n i).2 := by
  rw [thresholdSelective_eq g inputs old low t n i hi hl hin ho hb,
      thresholdFull_refined]

#print axioms min_thresholdOracle
#print axioms thresholdFull_refined
#print axioms thresholdSelective_refined_eq
end Pilot241Dag

namespace Pilot241IEEE
open Pilot241Dag
open FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model

def oneBinade (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (i : Nat) : Option Int :=
  (upperBinade (cap (preBall g inputs (fun _ => unitQ fmt) (etaAt fmt g) i))).map (fun k => k-1)

def oneLow (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (n i : Nat) : Rat :=
  match oneBinade fmt g inputs i with
  | none => ulpBeta fmt g inputs n i
  | some k => binadeBudget fmt k

def oneThreshold (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (i : Nat) : Rat :=
  match oneBinade fmt g inputs i with
  | none => 0
  | some k => (2:Rat)^k

theorem oneOracle_eq (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (n : Nat) :
    thresholdOracle (ulpBeta fmt g inputs n) (oneLow fmt g inputs n)
      (oneThreshold fmt g inputs) = adaptiveOracle true fmt g inputs n := by
  funext i A
  unfold thresholdOracle oneLow oneThreshold adaptiveOracle adaptiveBinade
  simp only [if_true]
  change (if cap A < (match oneBinade fmt g inputs i with
    | none => 0 | some k => (2:Rat)^k) then
      (match oneBinade fmt g inputs i with
       | none => ulpBeta fmt g inputs n i | some k => binadeBudget fmt k)
    else ulpBeta fmt g inputs n i) =
    (match oneBinade fmt g inputs i with
     | none => ulpBeta fmt g inputs n i
     | some k => if cap A < (2:Rat)^k then binadeBudget fmt k else ulpBeta fmt g inputs n i)
  cases oneBinade fmt g inputs i <;> simp

theorem oneLow_nonneg (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (n : Nat) (ho : ∀ i, 0 ≤ ulpBeta fmt g inputs n i) :
    ∀ i, 0 ≤ oneLow fmt g inputs n i := by
  intro i
  unfold oneLow
  split
  next => exact ho i
  next k hk => unfold binadeBudget; positivity

def selectiveBeta (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (n i : Nat) : Rat :=
  if i < n then thresholdSelective g inputs (ulpBeta fmt g inputs n)
    (oneLow fmt g inputs n) (oneThreshold fmt g inputs) n i else 0

theorem selectiveBeta_eq (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (n : Nat)
    (hl : ∀ i, gateLower i (g i))
    (hinr : ∀ j, 0 ≤ (inputs j).r)
    (ho : ∀ i, 0 ≤ ulpBeta fmt g inputs n i) :
    selectiveBeta fmt g inputs n = adaptiveBeta true fmt g inputs n := by
  funext i
  by_cases hi : i < n
  · simp only [selectiveBeta,if_pos hi,adaptiveBeta]
    rw [thresholdSelective_refined_eq g inputs _ _ _ n i hi hl hinr ho
      (oneLow_nonneg fmt g inputs n ho),oneOracle_eq]
  · simp only [selectiveBeta,if_neg hi,adaptiveBeta,
      refinedEnclose_outside _ _ _ _ _ _ (by omega : n ≤ i)]

def selectiveRefine (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (n : Nat) (roots : Terms) : Option (Rat × Rat) :=
  if rangeCheck g inputs (fun _ => unitQ fmt) (etaAt fmt g) (fun _ => maxQ fmt) n then
    some (fixedAnalyze g (enclose g inputs (fun _ => 0) n)
      (fun i => (roundedEnclose g inputs (fun _ => unitQ fmt) (etaAt fmt g) n i).1)
      (selectiveBeta fmt g inputs n) n roots)
  else none

theorem selectiveRefine_eq (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (n : Nat) (roots : Terms)
    (hl : ∀ i, gateLower i (g i))
    (hinr : ∀ j, 0 ≤ (inputs j).r)
    (ho : ∀ i, 0 ≤ ulpBeta fmt g inputs n i) :
    selectiveRefine fmt g inputs n roots = adaptiveRefine true fmt g inputs n roots := by
  simp only [selectiveRefine,adaptiveRefine,selectiveBeta_eq fmt g inputs n hl hinr ho]

theorem selectiveRefine_sound (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (q : Nat → Rat) (n : Nat) (roots : Terms)
    (hf : fmt.isIEEE = true) (hl : ∀ i, gateLower i (g i))
    (hin : ∀ i, i < n → g i = .input → encl (inputs i) (q i))
    (hlo : below n roots) (hinr : ∀ j, 0 ≤ (inputs j).r)
    (ho : ∀ i, 0 ≤ ulpBeta fmt g inputs n i) (B C : Rat)
    (h : selectiveRefine fmt g inputs n roots=some (B,C)) :
    let w := wordEval fmt g q n
    let x := idealEval g q n
    let base := fixedAnalyze g (enclose g inputs (fun _ => 0) n)
      (fun i => (roundedEnclose g inputs (fun _ => unitQ fmt) (etaAt fmt g) n i).1)
      (ulpBeta fmt g inputs n) n roots
    (∀ i, i < n → isFinite (w i)=true) ∧
      -B ≤ dot (fun j => decodeQ (w j)-x j) roots ∧
      dot (fun j => decodeQ (w j)-x j) roots ≤ B ∧
      B ≤ C ∧ B ≤ base.1 ∧ C ≤ base.2 := by
  rw [selectiveRefine_eq fmt g inputs n roots hl hinr ho] at h
  exact adaptiveRefine_sound true fmt g inputs q n roots hf hl hin hlo B C h

#print axioms oneOracle_eq
#print axioms oneLow_nonneg
#print axioms selectiveBeta_eq
#print axioms selectiveRefine_eq
#print axioms selectiveRefine_sound

#guard selectiveRefine FloatFormat.binary64 aliasGate (fun _ => ⟨1,0⟩) 2 [(1,1)] ==
  adaptiveRefine true FloatFormat.binary64 aliasGate (fun _ => ⟨1,0⟩) 2 [(1,1)]
#guard (selectiveRefine FloatFormat.binary64 overflowGate
  (fun _ => ⟨maxQ FloatFormat.binary64,0⟩) 3 [(2,1)]).isNone
end Pilot241IEEE

namespace Pilot241Closure
def maskRead (a : Array Bool) (i : Nat) : Bool := a[i]?.getD false
def setParents : Array Bool → List Nat → Array Bool
  | a, [] => a
  | a, p::ps => setParents (a.setIfInBounds p true) ps
theorem setParents_size (a : Array Bool) (ps : List Nat) :
    (setParents a ps).size = a.size := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih => simp only [setParents,ih,Array.size_setIfInBounds]
theorem setParents_read (a : Array Bool) (ps : List Nat) (j : Nat) (hj : j < a.size) :
    maskRead (setParents a ps) j = (maskRead a j || decide (j ∈ ps)) := by
  induction ps generalizing a with
  | nil => simp [setParents]
  | cons p ps ih =>
    rw [setParents,ih (a.setIfInBounds p true) (by simpa only [Array.size_setIfInBounds] using hj)]
    by_cases h : p = j
    · subst p
      simp [maskRead,Array.getElem?_setIfInBounds,hj]
    · have h' : j ≠ p := Ne.symm h
      simp [maskRead,Array.getElem?_setIfInBounds,h,h',Bool.or_assoc]

def listDep (parents : Nat → List Nat) (i j : Nat) : Bool := decide (j ∈ parents i)
def maskClose (parents : Nat → List Nat) : Nat → Array Bool → Array Bool
  | 0,a => a
  | n+1,a => maskClose parents n (if maskRead a n then setParents a (parents n) else a)
theorem maskClose_size (parents : Nat → List Nat) (n : Nat) (a : Array Bool) :
    (maskClose parents n a).size = a.size := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [maskClose,ih]
    split <;> simp [setParents_size]
theorem maskClose_eq (parents : Nat → List Nat) (n : Nat) (a : Array Bool)
    (s : Nat → Bool) (hn : n ≤ a.size)
    (hs : ∀ j, j < a.size → maskRead a j = s j) (i : Nat) (hi : i < a.size) :
    maskRead (maskClose parents n a) i = close (listDep parents) n s i := by
  induction n generalizing a s with
  | zero => exact hs i hi
  | succ n ih =>
    have hsn := hs n (by omega)
    simp only [maskClose,close]
    by_cases h : maskRead a n = true
    · have hst : s n = true := hsn.symm.trans h
      simp only [h,if_true]
      have hsize := setParents_size a (parents n)
      apply ih _ _ (by omega) _ (by omega)
      intro j hj
      rw [setParents_read a (parents n) j (by omega),hs j (by omega)]
      simp [mark,listDep,hst]
    · have hst : s n = false := by
        cases hh : s n
        · rfl
        · exact False.elim (h (hsn.trans hh))
      simp only [h,if_false]
      apply ih _ _ (by omega) _ hi
      intro j hj
      simp [mark,listDep,hst,hs j hj]

def maskInit (n : Nat) (targets : Nat → Bool) : Array Bool :=
  Array.ofFn (fun j : Fin n => targets j.val)
def closureMask (parents : Nat → List Nat) (n : Nat) (targets : Nat → Bool) : Array Bool :=
  maskClose parents n (maskInit n targets)
theorem closureMask_eq (parents : Nat → List Nat) (n : Nat) (targets : Nat → Bool)
    (i : Nat) (hi : i < n) :
    maskRead (closureMask parents n targets) i = close (listDep parents) n targets i := by
  unfold closureMask
  apply maskClose_eq parents n _ targets
  · simp [maskInit]
  · intro j hj
    have h : j < n := by simpa [maskInit] using hj
    simp [maskRead,maskInit,Array.getElem?_ofFn,h]
  · simpa [maskInit] using hi

def selectedTable {α : Type} (z : α) (step : (Nat → α) → Nat → α)
    (s : Nat → Bool) (n : Nat) : Array α :=
  Pilot241Materialize.tab z (fun v j => if s j then step v j else z) n
theorem selected_ref {α : Type} (z : α) (step : (Nat → α) → Nat → α)
    (s : Nat → Bool) (n i : Nat) :
    Pilot241Materialize.ref z (fun v j => if s j then step v j else z) n i =
      selected z step s n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have hh := funext ih
    simp only [Pilot241Materialize.ref,selected,hh]
theorem selectedTable_eq {α : Type} (z : α) (step : (Nat → α) → Nat → α)
    (s : Nat → Bool) (n i : Nat) :
    (selectedTable z step s n)[i]?.getD z = selected z step s n i := by
  rw [selectedTable,Pilot241Materialize.tab_ref,selected_ref]

def chainParents (i : Nat) : List Nat := if i=0 then [] else [i-1]
#guard (closureMask chainParents 6 (fun i => i == 3)) == #[true,true,true,true,false,false]
#guard (selectedTable 0 stepEx (maskRead (closureMask chainParents 6 (fun i => i == 3))) 6) ==
  #[1,2,3,4,0,0]
#guard closureMask chainParents 0 (fun _ => true) == #[]
#print axioms setParents_read
#print axioms maskClose_eq
#print axioms closureMask_eq
#print axioms selectedTable_eq
end Pilot241Closure

namespace Pilot241Closure
theorem selected_mask_congr {α : Type} (z : α) (step : (Nat → α) → Nat → α)
    (s t : Nat → Bool) (n i : Nat)
    (h : ∀ j, j < n → s j = t j) :
    selected z step s n i = selected z step t n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have hh : selected z step s n = selected z step t n :=
      funext (fun j => ih j (fun k hk => h k (by omega)))
    simp only [selected,hh,h n (by omega)]

def maskOutput {α β : Type} (z : α) (step : (Nat → α) → Nat → α)
    (parents : Nat → List Nat) (targets : Nat → Bool)
    (proj : α → β) (old : Nat → β) (n : Nat) : Nat → β :=
  let a := closureMask parents n targets
  let v := selectedTable z step (maskRead a) n
  fun i => if maskRead a i then proj (v[i]?.getD z) else old i

theorem maskOutput_eq {α β : Type} (z : α) (step : (Nat → α) → Nat → α)
    (parents : Nat → List Nat) (targets : Nat → Bool) (proj : α → β)
    (old : Nat → β) (n i : Nat) (hi : i < n) :
    maskOutput z step parents targets proj old n i =
      selectedOutput z step (close (listDep parents) n targets) proj old n i := by
  have hh (j : Nat) (hj : j < n) := closureMask_eq parents n targets j hj
  simp only [maskOutput,selectedOutput,selectedTable_eq,hh i hi,
    selected_mask_congr z step _ _ n i hh]
#print axioms selected_mask_congr
#print axioms maskOutput_eq
end Pilot241Closure

namespace Pilot241Dag
def gateParentIds (g : Nat → ArithmeticGate) (i : Nat) : List Nat :=
  match g i with
  | .input => []
  | .add k l | .sub k l | .mul k l => [k,l]
  | .cast k => [k]
theorem gateParentIds_dep (g : Nat → ArithmeticGate) :
    Pilot241Closure.listDep (gateParentIds g) = gateDep g := by
  have hd (a b : Nat) : decide (a = b) = (a == b) := by
    by_cases h : a = b <;> simp [h]
  funext i j
  cases hg : g i <;> simp [Pilot241Closure.listDep,gateParentIds,gateDep,hg,hd]

def thresholdArray (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (old low t : Nat → Rat) (n : Nat) : Nat → Rat :=
  Pilot241Closure.maskOutput thresholdZero (thresholdStep g inputs old low t)
    (gateParentIds g) (thresholdTargets g inputs old low t) Prod.snd old n
theorem thresholdArray_eq (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (old low t : Nat → Rat) (n i : Nat) (hi : i < n) :
    thresholdArray g inputs old low t n i = thresholdSelective g inputs old low t n i := by
  unfold thresholdArray thresholdSelective
  rw [Pilot241Closure.maskOutput_eq _ _ _ _ _ _ _ _ hi,gateParentIds_dep]
theorem thresholdArray_refined_eq (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (old low t : Nat → Rat) (n i : Nat) (hi : i < n)
    (hl : ∀ i, gateLower i (g i))
    (hin : ∀ j, 0 ≤ (inputs j).r)
    (ho : ∀ j, 0 ≤ old j) (hb : ∀ j, 0 ≤ low j) :
    thresholdArray g inputs old low t n i =
      (refinedEnclose g inputs old (thresholdOracle old low t) n i).2 := by
  rw [thresholdArray_eq g inputs old low t n i hi,
      thresholdSelective_refined_eq g inputs old low t n i hi hl hin ho hb]
#print axioms gateParentIds_dep
#print axioms thresholdArray_eq
#print axioms thresholdArray_refined_eq
end Pilot241Dag

namespace Pilot241Closure
theorem maskInit_congr (n : Nat) (s t : Nat → Bool)
    (h : ∀ i, i < n → s i = t i) :
    maskInit n s = maskInit n t := by
  unfold maskInit
  congr 1
  funext j
  exact h j.val j.isLt

theorem maskOutput_targets_congr {α β : Type} (z : α) (step : (Nat → α) → Nat → α)
    (parents : Nat → List Nat) (s t : Nat → Bool)
    (proj : α → β) (old : Nat → β) (n : Nat)
    (h : ∀ i, i < n → s i = t i) :
    maskOutput z step parents s proj old n = maskOutput z step parents t proj old n := by
  simp only [maskOutput,closureMask,maskInit_congr n s t h] <;> rfl
end Pilot241Closure

namespace Pilot241Dag
open Pilot241Threshold

theorem enclose_node_stable (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (beta : Nat → Rat) (n i : Nat) (hi : i < n) :
    enclose g inputs beta n i = enclose g inputs beta (i+1) i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i = n
    · subst i; rfl
    · calc
        enclose g inputs beta (n+1) i = enclose g inputs beta n i := by
          simp only [enclose,if_neg h]
        _ = enclose g inputs beta (i+1) i := ih (by omega)

theorem ideal_pre_eq (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (n i : Nat) (hi : i < n) :
    enclose g inputs (fun _ => 0) n i =
      evalBall (enclose g inputs (fun _ => 0) i) (inputs i) (g i) := by
  rw [enclose_node_stable _ _ _ _ _ hi]
  simp only [enclose,if_true]
  generalize evalBall (enclose g inputs (fun _ => 0) i) (inputs i) (g i) = A
  cases A
  simp <;> grind

def preparedTargets (ideal : Nat → Ball) (old low t : Nat → Rat) (i : Nat) : Bool :=
  target (old i) (low i) (t i) (cap (ideal i))

def thresholdPrepared (g : Nat → ArithmeticGate) (inputs ideal : Nat → Ball)
    (old low t : Nat → Rat) (n : Nat) : Nat → Rat :=
  Pilot241Closure.maskOutput thresholdZero (thresholdStep g inputs old low t)
    (gateParentIds g) (preparedTargets ideal old low t) Prod.snd old n

theorem thresholdPrepared_eq (g : Nat → ArithmeticGate) (inputs ideal : Nat → Ball)
    (old low t : Nat → Rat) (n : Nat)
    (hI : ∀ i, i < n → ideal i = enclose g inputs (fun _ => 0) n i) :
    thresholdPrepared g inputs ideal old low t n = thresholdArray g inputs old low t n := by
  unfold thresholdPrepared thresholdArray
  apply Pilot241Closure.maskOutput_targets_congr
  intro i hi
  simp only [preparedTargets,thresholdTargets,hI i hi,ideal_pre_eq g inputs n i hi]

theorem thresholdPrepared_refined_eq (g : Nat → ArithmeticGate) (inputs ideal : Nat → Ball)
    (old low t : Nat → Rat) (n i : Nat) (hi : i < n)
    (hI : ∀ j, j < n → ideal j = enclose g inputs (fun _ => 0) n j)
    (hl : ∀ j, gateLower j (g j))
    (hin : ∀ j, 0 ≤ (inputs j).r)
    (ho : ∀ j, 0 ≤ old j) (hb : ∀ j, 0 ≤ low j) :
    thresholdPrepared g inputs ideal old low t n i =
      (refinedEnclose g inputs old (thresholdOracle old low t) n i).2 := by
  rw [thresholdPrepared_eq g inputs ideal old low t n hI,
      thresholdArray_refined_eq g inputs old low t n i hi hl hin ho hb]

#print axioms Pilot241Closure.maskOutput_targets_congr
#print axioms ideal_pre_eq
#print axioms thresholdPrepared_refined_eq
end Pilot241Dag

namespace Pilot241Materialize
-- Materialize exactly the finite prefix, retaining the original function
-- outside that prefix. No rounding and no eager fallback for in-range reads.
def memoPrefix {α : Type} (z : α) (f : Nat → α) (n : Nat) : Nat → α :=
  let a := Array.ofFn (fun j : Fin n => f j.val)
  fun i => if i < n then a[i]?.getD z else f i

theorem memoPrefix_eq {α : Type} (z : α) (f : Nat → α) (n : Nat) :
    memoPrefix z f n = f := by
  funext i
  by_cases h : i < n <;> simp [memoPrefix,h,Array.getElem?_ofFn]
#print axioms memoPrefix_eq
end Pilot241Materialize

namespace Pilot241IEEE
open Pilot241Dag
open Pilot241Materialize
open FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model

def tableOneBinade (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → DBall) (f : Array (DBall × Dyadic)) (n i : Nat) : Option Int :=
  if i < n then
    (upperBinade (dcap (tablePre g inputs f i)).toRat).map (fun k => k-1)
  else oneBinade fmt g (fun j => (inputs j).toBall) i

theorem tableOneBinade_eq (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → DBall) (u eta : Nat → Dyadic) (n : Nat)
    (hl : ∀ j, gateLower j (g j))
    (hu : (fun j => (u j).toRat) = (fun _ => unitQ fmt))
    (he : (fun j => (eta j).toRat) = etaAt fmt g) :
    tableOneBinade fmt g inputs (droundTable g inputs u eta n) n =
      oneBinade fmt g (fun j => (inputs j).toBall) := by
  funext i
  by_cases hi : i < n
  · simp only [tableOneBinade,if_pos hi,dcap_toRat,
      tablePre_exact g inputs u eta n i (by omega) (hl i),hu,he,oneBinade]
  · simp only [tableOneBinade,if_neg hi]

def preparedTableBeta (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → DBall) (a f : Array (DBall × Dyadic)) (n : Nat) : Nat → Rat :=
  let old := memoPrefix 0 (tableUlpBeta fmt g inputs f n) n
  let k := memoPrefix none (tableOneBinade fmt g inputs f n) n
  let low := memoPrefix 0 (fun i => match k i with
    | none => old i
    | some j => binadeBudget fmt j) n
  let t := memoPrefix 0 (fun i => match k i with
    | none => 0
    | some j => (2:Rat)^j) n
  let beta := thresholdPrepared g (fun j => (inputs j).toBall)
    (fun j => (a[j]?.getD dZero).1.toBall) old low t n
  fun i => if i < n then beta i else 0

theorem preparedTableBeta_eq (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → DBall) (u eta : Nat → Dyadic) (n : Nat)
    (hl : ∀ j, gateLower j (g j))
    (hu : (fun j => (u j).toRat) = (fun _ => unitQ fmt))
    (he : (fun j => (eta j).toRat) = etaAt fmt g)
    (hinr : ∀ j, 0 ≤ ((inputs j).toBall).r)
    (ho : ∀ i, 0 ≤ ulpBeta fmt g (fun j => (inputs j).toBall) n i) :
    preparedTableBeta fmt g inputs (dtableIdeal g inputs n)
      (droundTable g inputs u eta n) n =
      adaptiveBeta true fmt g (fun j => (inputs j).toBall) n := by
  have hb : tableUlpBeta fmt g inputs (droundTable g inputs u eta n) n =
      ulpBeta fmt g (fun j => (inputs j).toBall) n :=
    funext (fun i => tableUlpBeta_exact fmt g inputs u eta n i hl hu he)
  have hk := tableOneBinade_eq fmt g inputs u eta n hl hu he
  funext i
  by_cases hi : i < n
  · simp only [preparedTableBeta,memoPrefix_eq,hb,hk,if_pos hi]
    change thresholdPrepared g (fun j => (inputs j).toBall)
      (fun j => ((dtableIdeal g inputs n)[j]?.getD dZero).1.toBall)
      (ulpBeta fmt g (fun j => (inputs j).toBall) n)
      (oneLow fmt g (fun j => (inputs j).toBall) n)
      (oneThreshold fmt g (fun j => (inputs j).toBall)) n i = _
    rw [thresholdPrepared_refined_eq g _ _ _ _ _ n i hi
      (fun j _ => dtableIdeal_exact g inputs n j) hl hinr ho
      (oneLow_nonneg fmt g _ n ho),oneOracle_eq] <;> rfl
  · simp only [preparedTableBeta,if_neg hi,adaptiveBeta,
      refinedEnclose_outside _ _ _ _ _ _ (by omega : n ≤ i)]

def preparedTableRefine (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → DBall) (u eta limit : Nat → Dyadic) (n : Nat) (roots : Terms) :
    Option (Rat × Rat) :=
  let f := droundTable g inputs u eta n
  if tableGuard g inputs f limit n then
    let a := dtableIdeal g inputs n
    some (fixedAnalyze g (fun j => (a[j]?.getD dZero).1.toBall)
      (fun j => (f[j]?.getD dZero).1.toBall)
      (preparedTableBeta fmt g inputs a f n) n roots)
  else none

theorem preparedTableRefine_eq (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → DBall) (u eta limit : Nat → Dyadic) (n : Nat) (roots : Terms)
    (hl : ∀ j, gateLower j (g j))
    (hu : (fun j => (u j).toRat) = (fun _ => unitQ fmt))
    (he : (fun j => (eta j).toRat) = etaAt fmt g)
    (hm : (fun j => (limit j).toRat) = (fun _ => maxQ fmt))
    (hinr : ∀ j, 0 ≤ ((inputs j).toBall).r)
    (ho : ∀ i, 0 ≤ ulpBeta fmt g (fun j => (inputs j).toBall) n i) :
    preparedTableRefine fmt g inputs u eta limit n roots =
      adaptiveRefine true fmt g (fun j => (inputs j).toBall) n roots := by
  have hf (j : Nat) : ((droundTable g inputs u eta n)[j]?.getD dZero).1.toBall =
      (roundedEnclose g (fun j => (inputs j).toBall) (fun _ => unitQ fmt)
        (etaAt fmt g) n j).1 := by
    have hh := congrArg Prod.fst (droundTable_exact g inputs u eta n j)
    simpa only [projectRounded,hu,he] using hh
  have hb := preparedTableBeta_eq fmt g inputs u eta n hl hu he hinr ho
  have hc := tableGuard_exact g inputs u eta limit n n (by omega) hl
  simp only [hu,he,hm] at hc
  simp only [preparedTableRefine,adaptiveRefine,hc,dtableIdeal_exact,hf,hb]

#print axioms tableOneBinade_eq
#print axioms preparedTableBeta_eq
#print axioms preparedTableRefine_eq

#guard preparedTableRefine FloatFormat.binary64 aliasGate (fun _ => ⟨1,0⟩)
  dyadicControlU (table64Eta aliasGate) table64Max 2 [(1,1)] == some (0,0)
#guard (preparedTableRefine FloatFormat.binary64 overflowGate
  (fun _ => ⟨table64Max 0,0⟩) dyadicControlU (table64Eta overflowGate)
  table64Max 3 [(2,1)]).isNone
#guard preparedTableRefine FloatFormat.binary64 dyadicControlGate dyadicControlBox
  dyadicControlU (table64Eta dyadicControlGate) table64Max 3 [(2,1)] ==
  adaptiveRefine true FloatFormat.binary64 dyadicControlGate
    (fun j => (dyadicControlBox j).toBall) 3 [(2,1)]
end Pilot241IEEE

namespace Pilot241Dag
theorem rounded_nonneg (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (u eta : Nat → Rat) (n i : Nat)
    (hin : ∀ j, j < n → 0 ≤ (inputs j).r)
    (hu : ∀ j, 0 ≤ u j) (he : ∀ j, 0 ≤ eta j) :
    0 ≤ (roundedEnclose g inputs u eta n i).1.r ∧
      0 ≤ (roundedEnclose g inputs u eta n i).2 := by
  induction n generalizing i with
  | zero => exact ⟨Rat.le_refl,Rat.le_refl⟩
  | succ n ih =>
    have hh (j : Nat) := ih j (fun k hk => hin k (by omega))
    by_cases h : i = n
    · subst i
      let v := fun j => (roundedEnclose g inputs u eta n j).1
      let A := evalBall v (inputs n) (g n)
      have ha : 0 ≤ A.r :=
        (nestedBall_eval v v (inputs n) (inputs n) (g n)
          (fun j => nestedBall_refl _ (hh j).1)
          (nestedBall_refl _ (hin n (by omega)))).2.1
      have hc : 0 ≤ cap A := Rat.add_nonneg (mag_nonneg _) ha
      have hb : 0 ≤ u n * cap A + eta n :=
        Rat.add_nonneg (Rat.mul_nonneg (hu n) hc) (he n)
      simp only [roundedEnclose,if_true]
      exact ⟨Rat.add_nonneg ha hb,hb⟩
    · simp only [roundedEnclose,if_neg h]
      exact hh i

theorem computedBeta_nonneg (g : Nat → ArithmeticGate) (inputs : Nat → Ball)
    (u eta : Nat → Rat) (n i : Nat)
    (hin : ∀ j, j < n → 0 ≤ (inputs j).r)
    (hu : ∀ j, 0 ≤ u j) (he : ∀ j, 0 ≤ eta j) :
    0 ≤ computedBeta g inputs u eta n i := by
  by_cases h : i < n
  · simp only [computedBeta,if_pos h]
    exact (rounded_nonneg g inputs u eta n i hin hu he).2
  · simp [computedBeta,h]

#print axioms rounded_nonneg
#print axioms computedBeta_nonneg
end Pilot241Dag

namespace Pilot241Dag
theorem refinedEnclose_prefix_congr (g : Nat → ArithmeticGate) (A B : Nat → Ball)
    (old new : Nat → Rat) (oracle other : Nat → Ball → Rat) (n : Nat)
    (h : ∀ i, i < n → A i = B i)
    (hb : ∀ i, i < n → old i = new i)
    (ho : ∀ i, i < n → oracle i = other i) :
    refinedEnclose g A old oracle n = refinedEnclose g B new other n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh := ih (fun i hi => h i (by omega))
      (fun i hi => hb i (by omega)) (fun i hi => ho i (by omega))
    funext j
    simp only [refinedEnclose,hh,h n (by omega),hb n (by omega),ho n (by omega)] <;> rfl
#print axioms refinedEnclose_prefix_congr
end Pilot241Dag

namespace Pilot241IEEE
open Pilot241Dag
open Pilot241CheckedDyadic
open FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.Model

-- Isolate the point hint from the recursive old budget.
set_option maxHeartbeats 2000000 in
theorem exactHint_nonneg_aux (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (old : Nat → Rat) (i : Nat)
    (h0 : 0 ≤ old i) : 0 ≤ exactHint fmt g inputs old i := by
  cases hg : g i with
  | input =>
    simp only [exactHint,hg]
    split
    · exact mag_nonneg _
    · exact h0
  | add j k => simpa only [exactHint,hg] using h0
  | sub j k => simpa only [exactHint,hg] using h0
  | mul j k => simpa only [exactHint,hg] using h0
  | cast j =>
    simp only [exactHint,hg]
    exact Rat.le_refl

set_option maxHeartbeats 2000000 in
theorem ieeeBeta_nonneg (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (n i : Nat)
    (hin : ∀ j, j < n → 0 ≤ (inputs j).r) :
    0 ≤ ulpBeta fmt g inputs n i := by
  let old := computedBeta g inputs (fun _ => unitQ fmt) (etaAt fmt g) n
  have he (j : Nat) : 0 ≤ etaAt fmt g j := by
    cases hg : g j <;> simp [etaAt,hg,under_nonneg]
  have h0 : 0 ≤ old i := computedBeta_nonneg g inputs _ _ n i hin
    (fun _ => unit_nonneg fmt) he
  have hh : 0 ≤ exactHint fmt g inputs old i :=
    exactHint_nonneg_aux fmt g inputs old i h0
  have hx : 0 ≤ exactBeta fmt g inputs n i := by
    by_cases hi : i < n
    · simp only [exactBeta,if_pos hi]
      exact le_min h0 hh
    · simp [exactBeta,hi]
  by_cases hi : i < n
  · simp only [ulpBeta,if_pos hi,ulpHint]
    split
    next => exact hx
    next k hk =>
      apply le_min hx
      unfold binadeBudget
      positivity
  · simp [ulpBeta,hi]

theorem preBall_inputs_congr (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (A B : Nat → Ball) (n i : Nat) (hi : i < n)
    (h : ∀ j, j < n → A j = B j) :
    preBall g A (fun _ => unitQ fmt) (etaAt fmt g) i =
      preBall g B (fun _ => unitQ fmt) (etaAt fmt g) i := by
  have hh := rounded_inputs_congr g A B (fun _ => unitQ fmt) (etaAt fmt g) i
    (fun j hj => h j (by omega))
  simp only [preBall,hh,h i hi]

theorem ulpBeta_inputs_congr (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (A B : Nat → Ball) (n : Nat)
    (h : ∀ i, i < n → A i = B i) :
    ulpBeta fmt g A n = ulpBeta fmt g B n := by
  let u := fun _ : Nat => unitQ fmt
  let eta := etaAt fmt g
  have hF := rounded_inputs_congr g A B u eta n h
  have hb : computedBeta g A u eta n = computedBeta g B u eta n := by
    funext j
    simp only [computedBeta,hF]
  have hx : exactBeta fmt g A n = exactBeta fmt g B n := by
    funext i
    by_cases hi : i < n
    · simp only [exactBeta,if_pos hi]
      change min (computedBeta g A u eta n i)
        (exactHint fmt g A (computedBeta g A u eta n) i) =
        min (computedBeta g B u eta n i)
          (exactHint fmt g B (computedBeta g B u eta n) i)
      rw [hb]
      cases hg : g i <;> simp only [exactHint,hg,h i hi]
    · simp only [exactBeta,if_neg hi]
  funext i
  by_cases hi : i < n
  · simp only [ulpBeta,if_pos hi,ulpHint,hx,preBall_inputs_congr fmt g A B n i hi h]
  · simp only [ulpBeta,if_neg hi]

theorem adaptiveRefine_inputs_congr (single : Bool) (fmt : FloatFormat)
    (g : Nat → ArithmeticGate) (A B : Nat → Ball) (n : Nat) (roots : Terms)
    (h : ∀ i, i < n → A i = B i) :
    adaptiveRefine single fmt g A n roots = adaptiveRefine single fmt g B n roots := by
  let u := fun _ : Nat => unitQ fmt
  let eta := etaAt fmt g
  have hI := enclose_inputs_congr g A B (fun _ => 0) n h
  have hF := rounded_inputs_congr g A B u eta n h
  have hc := range_inputs_congr g A B u eta (fun _ => maxQ fmt) n h
  have hb := ulpBeta_inputs_congr fmt g A B n h
  have ho : ∀ i, i < n → adaptiveOracle single fmt g A n i =
      adaptiveOracle single fmt g B n i := by
    intro i hi
    funext T
    simp only [adaptiveOracle,adaptiveBinade,hb,preBall_inputs_congr fmt g A B n i hi h]
  have hr := refinedEnclose_prefix_congr g A B _ _ _ _ n h
    (fun i _ => congrFun hb i) ho
  have hβ : adaptiveBeta single fmt g A n = adaptiveBeta single fmt g B n := by
    funext i
    simp only [adaptiveBeta,hr]
  dsimp only [u,eta] at hc hF
  simp only [adaptiveRefine,hc,hI,hF,hβ]

def dispatchPreparedRefine (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (n : Nat) (roots : Terms) : Option (Rat × Rat) :=
  match checkedVector (formatScalars fmt) 3,
      checkedVector (fun i => (inputs i).c) n,
      checkedVector (fun i => (inputs i).r) n with
  | some p, some c, some r =>
    preparedTableRefine fmt g (fun i => ⟨c[i]?.getD 0,r[i]?.getD 0⟩)
      (fun _ => p[0]?.getD 0) (vectorEta g p) (fun _ => p[2]?.getD 0) n roots
  | _,_,_ => adaptiveRefine true fmt g inputs n roots

theorem dispatchPreparedRefine_eq (fmt : FloatFormat) (g : Nat → ArithmeticGate)
    (inputs : Nat → Ball) (n : Nat) (roots : Terms)
    (hl : ∀ i, gateLower i (g i))
    (hinr : ∀ j, j < n → 0 ≤ (inputs j).r) :
    dispatchPreparedRefine fmt g inputs n roots = adaptiveRefine true fmt g inputs n roots := by
  cases hp : checkedVector (formatScalars fmt) 3 with
  | none => simp [dispatchPreparedRefine,hp]
  | some p =>
    cases hc : checkedVector (fun i => (inputs i).c) n with
    | none => simp [dispatchPreparedRefine,hp,hc]
    | some c =>
      cases hr : checkedVector (fun i => (inputs i).r) n with
      | none => simp [dispatchPreparedRefine,hp,hc,hr]
      | some r =>
        have hs := (checkedVector_sound (formatScalars fmt) 3 p hp).2
        have hu : (fun _ : Nat => (p[0]?.getD 0).toRat) = (fun _ => unitQ fmt) := by
          funext i
          exact hs 0 (by omega)
        have hη : (p[1]?.getD 0).toRat = underQ fmt := hs 1 (by omega)
        have he : (fun i => (vectorEta g p i).toRat) = etaAt fmt g := by
          funext i
          cases hg : g i <;> simp only [vectorEta,etaAt,hg,hη,Dyadic.toRat_zero]
        have hm : (fun _ : Nat => (p[2]?.getD 0).toRat) = (fun _ => maxQ fmt) := by
          funext i
          exact hs 2 (by omega)
        let d := fun (i : Nat) => (⟨c[i]?.getD 0,r[i]?.getD 0⟩ : DBall)
        have hd (i : Nat) (hi : i < n) : (d i).toBall = inputs i := by
          have h₁ := (checkedVector_sound (fun i => (inputs i).c) n c hc).2 i hi
          have h₂ := (checkedVector_sound (fun i => (inputs i).r) n r hr).2 i hi
          cases hh : inputs i
          simp only [hh] at h₁ h₂
          simp [d,DBall.toBall,h₁,h₂]
        have hR : ∀ j, 0 ≤ ((d j).toBall).r := by
          intro j
          by_cases hj : j < n
          · rw [hd j hj]
            exact hinr j hj
          · have hsize := (checkedVector_sound (fun i => (inputs i).r) n r hr).1
            have hz : r[j]? = none := Array.getElem?_eq_none (by omega)
            simp [d,DBall.toBall,hz,Dyadic.toRat_zero]
        have hO : ∀ i, 0 ≤ ulpBeta fmt g (fun j => (d j).toBall) n i :=
          fun i => ieeeBeta_nonneg fmt g _ n i (fun j _ => hR j)
        simp only [dispatchPreparedRefine,hp,hc,hr]
        change preparedTableRefine fmt g d _ _ _ n roots = _
        rw [preparedTableRefine_eq fmt g d _ _ _ n roots hl hu he hm hR hO]
        exact adaptiveRefine_inputs_congr true fmt g _ inputs n roots hd

#print axioms ieeeBeta_nonneg
#print axioms preBall_inputs_congr
#print axioms ulpBeta_inputs_congr
#print axioms adaptiveRefine_inputs_congr
#print axioms dispatchPreparedRefine_eq

#guard dispatchPreparedRefine FloatFormat.binary64 dyadicControlGate
  (fun j => (dyadicControlBox j).toBall) 3 [(2,1)] ==
  adaptiveRefine true FloatFormat.binary64 dyadicControlGate
    (fun j => (dyadicControlBox j).toBall) 3 [(2,1)]
#guard dispatchPreparedRefine FloatFormat.binary64 dyadicControlGate
  (fun _ => ⟨1/3,1/7⟩) 3 [(2,1)] ==
  adaptiveRefine true FloatFormat.binary64 dyadicControlGate
    (fun _ => ⟨1/3,1/7⟩) 3 [(2,1)]
#guard dispatchPreparedRefine FloatFormat.binary64 aliasGate
  (fun _ => ⟨1,0⟩) 2 [(1,1)] == some (0,0)
#guard (dispatchPreparedRefine FloatFormat.binary64 overflowGate
  (fun _ => ⟨maxQ FloatFormat.binary64,0⟩) 3 [(2,1)]).isNone
end Pilot241IEEE
