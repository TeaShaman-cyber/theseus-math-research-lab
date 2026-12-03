import Init

/-! Issue #224: exact integer command units and nonnegative budgets.
This is a command model, not an EC or thermal plant model. -/
namespace RateLimited

def step (r u up down : Int) : Int :=
  max (u - down) (min r (u + up))

theorem zero (r u : Int) : step r u 0 0 = u := by
  simp only [step]
  omega

theorem bounds (r u up down : Int) (hu : 0 ≤ up) (hd : 0 ≤ down) :
    u - down ≤ step r u up down ∧ step r u up down ≤ u + up := by
  simp only [step]
  omega

theorem rising (r u up down : Int) (h : u ≤ r) (hu : 0 ≤ up) (hd : 0 ≤ down) :
    step r u up down = min r (u + up) := by
  simp only [step]
  omega

theorem falling (r u up down : Int) (h : r ≤ u) (hu : 0 ≤ up) :
    step r u up down = max r (u - down) := by
  simp only [step]
  omega

theorem noOvershoot (r u up down : Int) (hu : 0 ≤ up) (hd : 0 ≤ down) :
    min u r ≤ step r u up down ∧ step r u up down ≤ max u r := by
  simp only [step]
  omega

theorem monotone (r s u v up down : Int) (hr : r ≤ s) (hv : u ≤ v) :
    step r u up down ≤ step s v up down := by
  simp only [step]
  omega

theorem nonexpansive (r u v up down : Int) (h : u ≤ v) :
    step r v up down - step r u up down ≤ v - u := by
  simp only [step]
  omega

theorem compose (r u a b c d : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    step r (step r u a b) c d = step r u (a+c) (b+d) := by
  simp only [step]
  omega

theorem arrival (r u up down : Int)
    (hlo : u - down ≤ r) (hhi : r ≤ u + up) :
    step r u up down = r := by
  simp only [step]
  omega

-- Toy actuator model, not a reconstruction of actual EC code.
def physical (floor requested : Int) : Int := max floor requested

theorem hiddenFloorCounterexample :
    step 100 100 1 1 = 100 ∧ physical 25 100 < physical 481 100 := by decide

#print axioms zero
#print axioms bounds
#print axioms rising
#print axioms falling
#print axioms noOvershoot
#print axioms monotone
#print axioms nonexpansive
#print axioms compose
#print axioms arrival
#print axioms hiddenFloorCounterexample
-- Integer distance avoids an implicit real-to-machine conversion.
def distance (u v : Int) : Int := max (u-v) (v-u)

theorem invariant (r u up down lo hi : Int)
    (hu : 0 ≤ up) (hd : 0 ≤ down)
    (hlu : lo ≤ u) (hur : u ≤ hi) (hlr : lo ≤ r) (hrh : r ≤ hi) :
    lo ≤ step r u up down ∧ step r u up down ≤ hi := by
  have h := noOvershoot r u up down hu hd
  omega

theorem errorDecomposition (r u up down : Int) (hu : 0 ≤ up) (hd : 0 ≤ down) :
    distance u (step r u up down) + distance (step r u up down) r = distance u r := by
  have h := noOvershoot r u up down hu hd
  unfold distance
  omega

def run (r u : Int) : List (Int × Int) → Int
  | [] => u
  | (a,b) :: rest => run r (step r u a b) rest

def totalUp : List (Int × Int) → Int
  | [] => 0
  | (a,_) :: rest => a + totalUp rest

def totalDown : List (Int × Int) → Int
  | [] => 0
  | (_,b) :: rest => b + totalDown rest

def valid : List (Int × Int) → Prop
  | [] => True
  | (a,b) :: rest => 0 ≤ a ∧ 0 ≤ b ∧ valid rest

theorem totalNonneg (xs : List (Int × Int)) (h : valid xs) :
    0 ≤ totalUp xs ∧ 0 ≤ totalDown xs := by
  induction xs with
  | nil => decide
  | cons p rest ih =>
    rcases p with ⟨a,b⟩
    change 0 ≤ a ∧ 0 ≤ b ∧ valid rest at h
    obtain ⟨ha,hb,hr⟩ := h
    obtain ⟨hup,hdown⟩ := ih hr
    simp only [totalUp,totalDown]
    omega

theorem runCompose (r u : Int) (xs : List (Int × Int)) (h : valid xs) :
    run r u xs = step r u (totalUp xs) (totalDown xs) := by
  induction xs generalizing u with
  | nil => simp only [run,totalUp,totalDown]; exact (zero r u).symm
  | cons p rest ih =>
    rcases p with ⟨a,b⟩
    change 0 ≤ a ∧ 0 ≤ b ∧ valid rest at h
    obtain ⟨ha,hb,hr⟩ := h
    obtain ⟨hup,hdown⟩ := totalNonneg rest hr
    simp only [run,totalUp,totalDown]
    rw [ih (step r u a b) hr, compose r u a b (totalUp rest) (totalDown rest) ha hb hup hdown]

def variation (r u : Int) : List (Int × Int) → Int
  | [] => 0
  | (a,b) :: rest =>
    distance u (step r u a b) + variation r (step r u a b) rest

theorem variationBudget (r u : Int) (xs : List (Int × Int)) (h : valid xs) :
    variation r u xs + distance (run r u xs) r = distance u r := by
  induction xs generalizing u with
  | nil => simp [variation,run]
  | cons p rest ih =>
    rcases p with ⟨a,b⟩
    change 0 ≤ a ∧ 0 ≤ b ∧ valid rest at h
    obtain ⟨ha,hb,hr⟩ := h
    simp only [variation,run]
    have h1 := ih (step r u a b) hr
    have h2 := errorDecomposition r u a b ha hb
    omega

theorem variationExact (r u : Int) (xs : List (Int × Int)) (h : valid xs) :
    variation r u xs = distance u (run r u xs) := by
  have h1 := variationBudget r u xs h
  have h2 := totalNonneg xs h
  have h3 := errorDecomposition r u (totalUp xs) (totalDown xs) h2.1 h2.2
  rw [runCompose r u xs h] at h1 ⊢
  omega

-- Constant reference is essential for the composition/variation interpretation.
theorem changedTargetCounterexample :
    step 0 (step 10 0 5 5) 5 5 = 0 ∧ step 10 0 10 10 = 10 := by decide

-- A constant command is not needed: the output can increase while the
-- unconstrained requested actuator value decreases in a toy active model.
theorem decreasingCommandCounterexample :
    step 90 100 10 10 = 90 ∧ physical 25 100 < physical 481 (step 90 100 10 10) := by decide

#print axioms invariant
#print axioms errorDecomposition
#print axioms totalNonneg
#print axioms runCompose
#print axioms variationBudget
#print axioms variationExact
#print axioms changedTargetCounterexample
#print axioms decreasingCommandCounterexample

-- Equilibrium and exact arrival criterion, including zero directional budgets.
theorem equilibrium (r up down : Int) (hu : 0 ≤ up) (hd : 0 ≤ down) :
    step r r up down = r := by
  simp only [step]
  omega

theorem arrivalIff (r u up down : Int) (hu : 0 ≤ up) (hd : 0 ≤ down) :
    step r u up down = r ↔ u - down ≤ r ∧ r ≤ u + up := by
  simp only [step]
  omega

theorem distanceNonexpansive (r u v up down : Int) :
    distance (step r u up down) (step r v up down) ≤ distance u v := by
  unfold distance step
  omega

def timed (r u rup rdown t : Int) : Int := step r u (rup*t) (rdown*t)

theorem timedCompose (r u rup rdown t s : Int)
    (hu : 0 ≤ rup) (hd : 0 ≤ rdown) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    timed r (timed r u rup rdown t) rup rdown s = timed r u rup rdown (t+s) := by
  simp only [timed, Int.mul_add]
  exact compose r u (rup*t) (rdown*t) (rup*s) (rdown*s)
    (Int.mul_nonneg hu ht) (Int.mul_nonneg hd ht)
    (Int.mul_nonneg hu hs) (Int.mul_nonneg hd hs)

-- Independent rounding of a fractional unit per tick destroys partition invariance.
theorem quantizationCounterexample :
    step 10 (step 10 0 (1/2) 0) (1/2) 0 = 0 ∧
    step 10 0 ((1+1)/2) 0 = 1 := by decide

#print axioms equilibrium
#print axioms arrivalIff
#print axioms distanceNonexpansive
#print axioms timedCompose
#print axioms quantizationCounterexample

-- Projection is optimal among all commands inside the allowed interval.
theorem nearestFeasible (r u v up down : Int)
    (hu : 0 ≤ up) (hd : 0 ≤ down) (hl : u-down ≤ v) (hh : v ≤ u+up) :
    distance (step r u up down) r ≤ distance v r := by
  unfold distance step
  omega

theorem runArrivalIff (r u : Int) (xs : List (Int × Int)) (h : valid xs) :
    run r u xs = r ↔ u-totalDown xs ≤ r ∧ r ≤ u+totalUp xs := by
  rw [runCompose r u xs h]
  exact arrivalIff r u (totalUp xs) (totalDown xs) (totalNonneg xs h).1 (totalNonneg xs h).2

#print axioms nearestFeasible
#print axioms runArrivalIff

-- Fractional allowance accounting in exact subunits; denominator is fixed.
-- Credits are remainders only, not banked unused whole actuator steps.
def issued (d c a : Nat) : Nat := (c+a)/d
def remainder (d c a : Nat) : Nat := (c+a)%d

theorem creditConservation (d c a : Nat) :
    remainder d c a + d * issued d c a = c+a :=
  Nat.mod_add_div _ _

theorem creditRemainderBound (d c a : Nat) (hd : 0 < d) :
    remainder d c a < d := Nat.mod_lt _ hd

theorem creditIssuedCompose (d c a b : Nat) (hd : 0 < d) :
    issued d c a + issued d (remainder d c a) b = issued d c (a+b) := by
  unfold issued remainder
  have h := Nat.mod_add_div (c+a) d
  have he : c+(a+b) = ((c+a)%d+b)+d*((c+a)/d) := by omega
  rw [he, Nat.add_mul_div_left _ _ hd]
  omega

theorem creditRemainderCompose (d c a b : Nat) :
    remainder d (remainder d c a) b = remainder d c (a+b) := by
  unfold remainder
  have h := Nat.mod_add_div (c+a) d
  have he : c+(a+b) = ((c+a)%d+b)+d*((c+a)/d) := by omega
  rw [he, Nat.add_mul_mod_self_left]

-- Separate up/down credits, shared fixed denominator. Constant target only.
theorem fractionalCommandCompose (r u : Int) (d cu cd a b e f : Nat)
    (hd : 0 < d) :
    step r (step r u (issued d cu a : Int) (issued d cd b : Int))
      (issued d (remainder d cu a) e : Int)
      (issued d (remainder d cd b) f : Int) =
    step r u (issued d cu (a+e) : Int) (issued d cd (b+f) : Int) := by
  rw [compose r u _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
  have hu := creditIssuedCompose d cu a e hd
  have hl := creditIssuedCompose d cd b f hd
  have hu' : (issued d cu a : Int) + (issued d (remainder d cu a) e : Int) =
      (issued d cu (a+e) : Int) := by omega
  have hl' : (issued d cd b : Int) + (issued d (remainder d cd b) f : Int) =
      (issued d cd (b+f) : Int) := by omega
  rw [hu', hl']

theorem fractionalExample :
    issued 2 0 1 = 0 ∧ issued 2 (remainder 2 0 1) 1 = 1 ∧
    issued 2 0 2 = 1 := by decide

-- A carried allowance may exceed the current tick's fresh subunit budget.
-- This refutes interpreting cumulative allowance as an instantaneous slew bound.
theorem instantaneousBudgetCounterexample :
    2 * issued 2 1 1 > 1 := by decide

#print axioms creditConservation
#print axioms creditRemainderBound
#print axioms creditIssuedCompose
#print axioms creditRemainderCompose
#print axioms fractionalCommandCompose
#print axioms fractionalExample
#print axioms instantaneousBudgetCounterexample

end RateLimited
