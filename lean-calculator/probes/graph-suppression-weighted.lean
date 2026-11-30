import Init

/-! Local suppression with natural-number costs. The budget predicate avoids
assuming that a minimum exists for unreachable pairs. No global distances are
used to construct shortcuts. -/
namespace WeightedSuppression

variable {V : Type} (E : V → V → Nat → Prop)

inductive Walk : V → V → Nat → Prop where
  | refl (a : V) : Walk a a 0
  | step {a b c : V} {m n : Nat} : Walk a b m → E b c n → Walk a c (m+n)

def affordable (a b : V) (budget : Nat) : Prop :=
  ∃ k, Walk E a b k ∧ k ≤ budget

def suppress (v a b : V) (k : Nat) : Prop :=
  a ≠ v ∧ b ≠ v ∧
    (E a b k ∨ (a ≠ b ∧ ∃ i j, E a v i ∧ E v b j ∧ k = i+j))

def restrict (S : V → Prop) (a b : V) (k : Nat) : Prop :=
  ¬ S a ∧ ¬ S b ∧ E a b k

theorem forward (v s t : V) (hs : s ≠ v) (ht : t ≠ v)
    {k : Nat} (h : Walk E s t k) : affordable (suppress E v) s t k := by
  classical
  have inv : ∀ x n, Walk E s x n →
      (x ≠ v ∧ affordable (suppress E v) s x n) ∨
      (x = v ∧ ∃ u m i, u ≠ v ∧ Walk (suppress E v) s u m ∧
        E u v i ∧ m+i ≤ n) := by
    intro x n hx
    induction hx with
    | refl => exact Or.inl ⟨hs, 0, Walk.refl s, Nat.le_refl 0⟩
    | @step b c m n hab hbc ih =>
      rcases ih with ⟨hb, j, hj, hjle⟩ | ⟨hb, u, j, i, hu, hj, hui, hji⟩
      · by_cases hc : c = v
        · exact Or.inr ⟨hc, b, j, n, hb, hj, hc ▸ hbc, by omega⟩
        · exact Or.inl ⟨hc, j+n, Walk.step hj ⟨hb, hc, Or.inl hbc⟩, by omega⟩
      · by_cases hc : c = v
        · exact Or.inr ⟨hc, u, j, i, hu, hj, hui, by omega⟩
        · have hv : E v c n := hb ▸ hbc
          by_cases huc : u = c
          · exact Or.inl ⟨hc, j, huc ▸ hj, by omega⟩
          · exact Or.inl ⟨hc, j+(i+n), Walk.step hj
              ⟨hu, hc, Or.inr ⟨huc, i, n, hui, hv, rfl⟩⟩, by omega⟩
  rcases inv t k h with ⟨_, hr⟩ | ⟨hv, _⟩
  · exact hr
  · exact False.elim (ht hv)

theorem backward (v s t : V) {k : Nat} (h : Walk (suppress E v) s t k) :
    Walk E s t k := by
  induction h with
  | refl => exact Walk.refl _
  | @step b c m n _ hedge ih =>
    rcases hedge with ⟨_, _, he | ⟨_, i, j, h1, h2, hn⟩⟩
    · exact Walk.step ih he
    · subst n
      have hh := Walk.step (Walk.step ih h1) h2
      simpa only [Nat.add_assoc] using hh

theorem affordable_iff (v s t : V) (hs : s ≠ v) (ht : t ≠ v) (budget : Nat) :
    affordable E s t budget ↔ affordable (suppress E v) s t budget := by
  constructor
  · rintro ⟨k, h, hk⟩
    obtain ⟨j, hj, hjk⟩ := forward E v s t hs ht h
    exact ⟨j, hj, Nat.le_trans hjk hk⟩
  · rintro ⟨k, h, hk⟩
    exact ⟨k, backward E v s t h, hk⟩

theorem restrict_commutes (v : V) (S : V → Prop) (hv : ¬ S v) (a b : V) (k : Nat) :
    suppress (restrict E S) v a b k ↔ restrict (suppress E v) S a b k := by
  constructor
  · rintro ⟨ha, hb, h | ⟨hne, i, j, huv, hvb, hk⟩⟩
    · exact ⟨h.1, h.2.1, ha, hb, Or.inl h.2.2⟩
    · exact ⟨huv.1, hvb.2.1, ha, hb, Or.inr ⟨hne, i, j, huv.2.2, hvb.2.2, hk⟩⟩
  · rintro ⟨haS, hbS, ha, hb, he | ⟨hne, i, j, huv, hvb, hk⟩⟩
    · exact ⟨ha, hb, Or.inl ⟨haS, hbS, he⟩⟩
    · exact ⟨ha, hb, Or.inr ⟨hne, i, j, ⟨haS, hv, huv⟩, ⟨hv, hbS, hvb⟩, hk⟩⟩

theorem walk_congr {F H : V → V → Nat → Prop} (h : ∀ a b k, F a b k → H a b k)
    {s t : V} {k : Nat} (hr : Walk F s t k) : Walk H s t k := by
  induction hr with
  | refl => exact Walk.refl _
  | step _ he ih => exact Walk.step ih (h _ _ _ he)

/-- Preserve all cost thresholds even after deleting arbitrary retained vertices. -/
theorem deletion_affordable_iff (v s t : V) (S : V → Prop)
    (hv : ¬ S v) (hs : s ≠ v) (ht : t ≠ v) (_hsS : ¬ S s) (_htS : ¬ S t)
    (budget : Nat) :
    affordable (restrict E S) s t budget ↔
      affordable (restrict (suppress E v) S) s t budget := by
  constructor
  · intro h
    obtain ⟨k, hk, hle⟩ := (affordable_iff (restrict E S) v s t hs ht budget).mp h
    exact ⟨k, walk_congr (fun a b n => (restrict_commutes E v S hv a b n).mp) hk, hle⟩
  · rintro ⟨k, hk, hle⟩
    apply (affordable_iff (restrict E S) v s t hs ht budget).mpr
    exact ⟨k, walk_congr (fun a b n => (restrict_commutes E v S hv a b n).mpr) hk, hle⟩

/-- A least attainable budget, if any, is the shortest cost. -/
def shortest (s t : V) (k : Nat) : Prop :=
  affordable E s t k ∧ ∀ j, affordable E s t j → k ≤ j

theorem shortest_iff (v s t : V) (hs : s ≠ v) (ht : t ≠ v) (k : Nat) :
    shortest E s t k ↔ shortest (suppress E v) s t k := by
  constructor
  · rintro ⟨h, hm⟩
    exact ⟨(affordable_iff E v s t hs ht k).mp h, fun j hj =>
      hm j ((affordable_iff E v s t hs ht j).mpr hj)⟩
  · rintro ⟨h, hm⟩
    exact ⟨(affordable_iff E v s t hs ht k).mpr h, fun j hj =>
      hm j ((affordable_iff E v s t hs ht j).mp hj)⟩

/-- Dropping dominated parallel costs is sound if each original edge has
a retained edge of no greater cost, and every retained edge is original. -/
theorem cheaper_edges_affordable_iff (F : V → V → Nat → Prop)
    (sub : ∀ a b k, F a b k → E a b k)
    (cover : ∀ a b k, E a b k → ∃ j, F a b j ∧ j ≤ k)
    (s t : V) (budget : Nat) :
    affordable E s t budget ↔ affordable F s t budget := by
  constructor
  · rintro ⟨k, h, hk⟩
    have reduce : ∀ x n, Walk E s x n → affordable F s x n := by
      intro x n hx
      induction hx with
      | refl => exact ⟨0, Walk.refl s, Nat.le_refl 0⟩
      | @step b c m n _ he ih =>
        obtain ⟨i, hi, him⟩ := ih
        obtain ⟨j, hj, hjn⟩ := cover b c n he
        exact ⟨i+j, Walk.step hi hj, by omega⟩
    obtain ⟨j, hj, hjk⟩ := reduce t k h
    exact ⟨j, hj, Nat.le_trans hjk hk⟩
  · rintro ⟨k, hk, hle⟩
    exact ⟨k, walk_congr sub hk, hle⟩

theorem deletion_shortest_iff (v s t : V) (S : V → Prop)
    (hv : ¬ S v) (hs : s ≠ v) (ht : t ≠ v) (hsS : ¬ S s) (htS : ¬ S t)
    (k : Nat) :
    shortest (restrict E S) s t k ↔ shortest (restrict (suppress E v) S) s t k := by
  constructor
  · rintro ⟨h, hm⟩
    exact ⟨(deletion_affordable_iff E v s t S hv hs ht hsS htS k).mp h,
      fun j hj => hm j ((deletion_affordable_iff E v s t S hv hs ht hsS htS j).mpr hj)⟩
  · rintro ⟨h, hm⟩
    exact ⟨(deletion_affordable_iff E v s t S hv hs ht hsS htS k).mpr h,
      fun j hj => hm j ((deletion_affordable_iff E v s t S hv hs ht hsS htS j).mp hj)⟩

#print axioms cheaper_edges_affordable_iff
#print axioms deletion_shortest_iff
#print axioms affordable_iff
#print axioms deletion_affordable_iff
#print axioms shortest_iff

end WeightedSuppression
