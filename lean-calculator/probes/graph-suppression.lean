import Init

/-! Abstract directed reachability. No claim about Lean elaborator transformations. -/
namespace GraphSuppression

variable {V : Type} (E : V → V → Prop)

inductive Reach : V → V → Prop where
  | refl (a : V) : Reach a a
  | step {a b c : V} : Reach a b → E b c → Reach a c

def suppress (v a b : V) : Prop :=
  a ≠ v ∧ b ≠ v ∧ (E a b ∨ (a ≠ b ∧ E a v ∧ E v b))

def restrict (S : V → Prop) (a b : V) : Prop :=
  ¬ S a ∧ ¬ S b ∧ E a b

theorem reach_forward (v s t : V) (hs : s ≠ v) (ht : t ≠ v)
    (h : Reach E s t) : Reach (suppress E v) s t := by
  classical
  have inv : ∀ x, Reach E s x →
      (x ≠ v ∧ Reach (suppress E v) s x) ∨
      (x = v ∧ ∃ u, u ≠ v ∧ Reach (suppress E v) s u ∧ E u v) := by
    intro x hx
    induction hx with
    | refl => exact Or.inl ⟨hs, Reach.refl s⟩
    | @step b c hab hbc ih =>
      rcases ih with ⟨hb, hr⟩ | ⟨hb, u, hu, hr, huv⟩
      · by_cases hc : c = v
        · exact Or.inr ⟨hc, b, hb, hr, hc ▸ hbc⟩
        · exact Or.inl ⟨hc, Reach.step hr ⟨hb, hc, Or.inl hbc⟩⟩
      · by_cases hc : c = v
        · exact Or.inr ⟨hc, u, hu, hr, huv⟩
        · have hv : E v c := hb ▸ hbc
          by_cases huc : u = c
          · exact Or.inl ⟨hc, huc ▸ hr⟩
          · exact Or.inl ⟨hc, Reach.step hr ⟨hu, hc, Or.inr ⟨huc, huv, hv⟩⟩⟩
  rcases inv t h with ⟨_, hr⟩ | ⟨hv, _⟩
  · exact hr
  · exact False.elim (ht hv)

theorem reach_backward (v s t : V) (h : Reach (suppress E v) s t) :
    Reach E s t := by
  induction h with
  | refl => exact Reach.refl _
  | step _ hedge ih =>
    rcases hedge with ⟨_, _, he | ⟨_, h1, h2⟩⟩
    · exact Reach.step ih he
    · exact Reach.step (Reach.step ih h1) h2

theorem reach_iff (v s t : V) (hs : s ≠ v) (ht : t ≠ v) :
    Reach E s t ↔ Reach (suppress E v) s t :=
  ⟨reach_forward E v s t hs ht, reach_backward E v s t⟩

theorem restrict_commutes (v : V) (S : V → Prop) (hv : ¬ S v) (a b : V) :
    suppress (restrict E S) v a b ↔ restrict (suppress E v) S a b := by
  constructor
  · rintro ⟨ha, hb, h | ⟨hne, huv, hvb⟩⟩
    · exact ⟨h.1, h.2.1, ha, hb, Or.inl h.2.2⟩
    · exact ⟨huv.1, hvb.2.1, ha, hb, Or.inr ⟨hne, huv.2.2, hvb.2.2⟩⟩
  · rintro ⟨haS, hbS, ha, hb, he | ⟨hne, huv, hvb⟩⟩
    · exact ⟨ha, hb, Or.inl ⟨haS, hbS, he⟩⟩
    · exact ⟨ha, hb, Or.inr ⟨hne, ⟨haS, hv, huv⟩, ⟨hv, hbS, hvb⟩⟩⟩

theorem reach_congr {F H : V → V → Prop} (h : ∀ a b, F a b → H a b)
    {s t : V} (hr : Reach F s t) : Reach H s t := by
  induction hr with
  | refl => exact Reach.refl _
  | step _ he ih => exact Reach.step ih (h _ _ he)

/-- Endpoints and the suppressed vertex must survive the deletion set. -/
theorem deletion_reach_iff (v s t : V) (S : V → Prop)
    (hv : ¬ S v) (hs : s ≠ v) (ht : t ≠ v) (_hsS : ¬ S s) (_htS : ¬ S t) :
    Reach (restrict E S) s t ↔ Reach (restrict (suppress E v) S) s t := by
  constructor
  · intro h
    exact reach_congr (fun a b => (restrict_commutes E v S hv a b).mp)
      ((reach_iff (restrict E S) v s t hs ht).mp h)
  · intro h
    exact (reach_iff (restrict E S) v s t hs ht).mpr
      (reach_congr (fun a b => (restrict_commutes E v S hv a b).mpr) h)

/-- Deletion loss includes deleted targets, but never the starting root. -/
def loss (S : V → Prop) (r y : V) : Prop :=
  r ≠ y ∧ ¬ S r ∧ Reach E r y ∧
    ¬ (¬ S y ∧ Reach (restrict E S) r y)

theorem retained_loss_iff (v r y : V) (S : V → Prop)
    (hv : ¬ S v) (hr : r ≠ v) (hy : y ≠ v) :
    loss E S r y ↔ loss (suppress E v) S r y := by
  constructor
  · rintro ⟨hne, hrS, h, hnot⟩
    refine ⟨hne, hrS, (reach_iff E v r y hr hy).mp h, ?_⟩
    intro ⟨hyS, hh⟩
    exact hnot ⟨hyS, (deletion_reach_iff E v r y S hv hr hy hrS hyS).mpr hh⟩
  · rintro ⟨hne, hrS, h, hnot⟩
    refine ⟨hne, hrS, (reach_iff E v r y hr hy).mpr h, ?_⟩
    intro ⟨hyS, hh⟩
    exact hnot ⟨hyS, (deletion_reach_iff E v r y S hv hr hy hrS hyS).mp hh⟩

def bottleneck (s t w : V) : Prop :=
  w ≠ s ∧ w ≠ t ∧ Reach E s t ∧ ¬ Reach (restrict E (fun x => x = w)) s t

theorem retained_bottleneck_iff (v s t w : V) (hs : s ≠ v) (ht : t ≠ v)
    (hw : w ≠ v) :
    bottleneck E s t w ↔ bottleneck (suppress E v) s t w := by
  constructor
  · rintro ⟨hws, hwt, h, hn⟩
    exact ⟨hws, hwt, (reach_iff E v s t hs ht).mp h, fun h' =>
      hn ((deletion_reach_iff E v s t (fun x => x = w) (Ne.symm hw) hs ht
        (Ne.symm hws) (Ne.symm hwt)).mpr h')⟩
  · rintro ⟨hws, hwt, h, hn⟩
    exact ⟨hws, hwt, (reach_iff E v s t hs ht).mpr h, fun h' =>
      hn ((deletion_reach_iff E v s t (fun x => x = w) (Ne.symm hw) hs ht
        (Ne.symm hws) (Ne.symm hwt)).mp h')⟩

/-- A direct reference is not preserved by suppression. This witnesses the
failure of fixed one-edge reachability to be invariant. -/
def chain (a b : Nat) : Prop := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)

theorem one_edge_counterexample :
    ¬ chain 0 2 ∧ suppress chain 1 0 2 := by
  constructor
  · intro h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
  · exact ⟨by decide, by decide, Or.inr ⟨by decide, Or.inl ⟨rfl, rfl⟩,
      Or.inr ⟨rfl, rfl⟩⟩⟩

#print axioms one_edge_counterexample
#print axioms reach_iff
#print axioms deletion_reach_iff
#print axioms retained_loss_iff
#print axioms retained_bottleneck_iff

end GraphSuppression
