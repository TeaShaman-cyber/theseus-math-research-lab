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

-- Direction-tagged credit: a neutral observation preserves prior direction
-- and remainder without adding elapsed allowance. Opposite demand resets it.
-- An explicit reset event represents invalid evidence or mode boundaries,
-- not the emergency actuator command itself.
inductive Direction where
  | up | down
  deriving DecidableEq, Repr

structure CreditState where
  direction : Option Direction
  carry : Nat
  deriving DecidableEq, Repr

inductive CreditEvent where
  | neutral
  | demand (dir : Direction) (allowance : Nat)
  | reset
  deriving DecidableEq, Repr

def eligible (s : CreditState) (dir : Direction) : Nat :=
  if s.direction = some dir then s.carry else 0

def creditTick (d : Nat) (s : CreditState) (e : CreditEvent) : CreditState × Nat :=
  match e with
  | .neutral => (s, 0)
  | .reset => (⟨none, 0⟩, 0)
  | .demand dir a =>
    let c := eligible s dir
    (⟨some dir, remainder d c a⟩, issued d c a)

theorem neutralPreserves (d : Nat) (s : CreditState) :
    creditTick d s .neutral = (s, 0) := rfl

theorem resetErases (d : Nat) (s : CreditState) :
    creditTick d s .reset = (⟨none, 0⟩, 0) := rfl

theorem oppositeCreditReset (d a : Nat) (s : CreditState) (dir : Direction)
    (h : s.direction ≠ some dir) :
    creditTick d s (.demand dir a) =
      (⟨some dir, remainder d 0 a⟩, issued d 0 a) := by
  simp [creditTick, eligible, h]

theorem sameDirectionCredit (d a : Nat) (s : CreditState) (dir : Direction)
    (h : s.direction = some dir) :
    creditTick d s (.demand dir a) =
      (⟨some dir, remainder d s.carry a⟩, issued d s.carry a) := by
  simp [creditTick, eligible, h]

def creditValid (d : Nat) (s : CreditState) : Prop :=
  s.carry < d ∧ (s.direction = none → s.carry = 0)

theorem creditTickValid (d : Nat) (s : CreditState) (e : CreditEvent)
    (hd : 0 < d) (hs : creditValid d s) :
    creditValid d (creditTick d s e).1 := by
  cases e with
  | neutral => exact hs
  | reset => simp [creditTick, creditValid, hd]
  | demand dir a =>
    simp [creditTick, creditValid, creditRemainderBound _ _ _ hd]

theorem directionalConservation (d a : Nat) (s : CreditState) (dir : Direction) :
    (creditTick d s (.demand dir a)).1.carry +
      d * (creditTick d s (.demand dir a)).2 = eligible s dir + a := by
  exact creditConservation d (eligible s dir) a

-- Credits discarded by a reset/reversal are never counted as issued steps.
def discarded (s : CreditState) (e : CreditEvent) : Nat :=
  match e with
  | .neutral => 0
  | .reset => s.carry
  | .demand dir _ => if s.direction = some dir then 0 else s.carry

def fresh (e : CreditEvent) : Nat :=
  match e with
  | .demand _ a => a
  | _ => 0

theorem creditAccounting (d : Nat) (s : CreditState) (e : CreditEvent) :
    (creditTick d s e).1.carry + d * (creditTick d s e).2 + discarded s e =
      s.carry + fresh e := by
  cases e with
  | neutral => simp [creditTick, discarded, fresh]
  | reset => simp [creditTick, discarded, fresh]
  | demand dir a =>
    have h := directionalConservation d a s dir
    by_cases hdir : s.direction = some dir
    · simp [discarded, fresh, hdir]
      simpa [eligible, hdir] using h
    · simp [discarded, fresh, hdir]
      have h' : (creditTick d s (.demand dir a)).1.carry +
          d * (creditTick d s (.demand dir a)).2 = a := by
        simpa [eligible, hdir] using h
      omega

def creditRun (d : Nat) (s : CreditState) : List CreditEvent → CreditState
  | [] => s
  | e :: es => creditRun d (creditTick d s e).1 es

def issuedTotal (d : Nat) (s : CreditState) : List CreditEvent → Nat
  | [] => 0
  | e :: es => (creditTick d s e).2 + issuedTotal d (creditTick d s e).1 es

def discardedTotal (d : Nat) (s : CreditState) : List CreditEvent → Nat
  | [] => 0
  | e :: es => discarded s e + discardedTotal d (creditTick d s e).1 es

def freshTotal : List CreditEvent → Nat
  | [] => 0
  | e :: es => fresh e + freshTotal es

theorem creditRunAccounting (d : Nat) (s : CreditState) (es : List CreditEvent) :
    (creditRun d s es).carry + d * issuedTotal d s es + discardedTotal d s es =
      s.carry + freshTotal es := by
  induction es generalizing s with
  | nil => simp [creditRun, issuedTotal, discardedTotal, freshTotal]
  | cons e es ih =>
    have h := creditAccounting d s e
    have h' := ih (creditTick d s e).1
    simp only [creditRun, issuedTotal, discardedTotal, freshTotal, Nat.mul_add]
    omega

theorem creditRunValid (d : Nat) (s : CreditState) (es : List CreditEvent)
    (hd : 0 < d) (hs : creditValid d s) :
    creditValid d (creditRun d s es) := by
  induction es generalizing s with
  | nil => exact hs
  | cons e es ih => exact ih _ (creditTickValid d s e hd hs)

-- Illustrate why neutral and opposite are different events.
theorem neutralThenResume :
    issuedTotal 2 ⟨none, 0⟩ [.demand .up 1, .neutral, .demand .up 1] = 1 := by decide

theorem reversalDoesNotBorrow :
    issuedTotal 2 ⟨none, 0⟩ [.demand .up 1, .demand .down 1] = 0 ∧
    discardedTotal 2 ⟨none, 0⟩ [.demand .up 1, .demand .down 1] = 1 := by decide

#print axioms neutralPreserves
#print axioms resetErases
#print axioms oppositeCreditReset
#print axioms sameDirectionCredit
#print axioms creditTickValid
#print axioms directionalConservation
#print axioms creditAccounting
#print axioms creditRunAccounting
#print axioms creditRunValid
#print axioms neutralThenResume
#print axioms reversalDoesNotBorrow

-- Discrete arrival envelope, inspired by Network Calculus.
-- These are bounds on issued allowances, not on observed physical RPM.
theorem issuedWindowBound (d : Nat) (s : CreditState) (es : List CreditEvent)
    (hd : 0 < d) (hs : creditValid d s) :
    issuedTotal d s es ≤ (freshTotal es + d - 1) / d := by
  apply (Nat.le_div_iff_mul_le hd).2
  have h := creditRunAccounting d s es
  have hc := hs.1
  rw [Nat.mul_comm]
  omega

theorem issuedAfterPrefixBound (d : Nat) (s : CreditState)
    (prefixEvents windowEvents : List CreditEvent)
    (hd : 0 < d) (hs : creditValid d s) :
    issuedTotal d (creditRun d s prefixEvents) windowEvents ≤
      (freshTotal windowEvents + d - 1) / d :=
  issuedWindowBound d _ windowEvents hd (creditRunValid d s prefixEvents hd hs)

-- Time/allowance bridge is an explicit assumption on the scheduler.
theorem issuedTimeEnvelope (d rate elapsed : Nat) (s : CreditState)
    (es : List CreditEvent) (hd : 0 < d) (hs : creditValid d s)
    (hbudget : freshTotal es ≤ rate * elapsed) :
    issuedTotal d s es ≤ (rate * elapsed + d - 1) / d := by
  have h := issuedWindowBound d s es hd hs
  have h' : freshTotal es + d - 1 ≤ rate * elapsed + d - 1 := by omega
  exact Nat.le_trans h (Nat.div_le_div_right h')

-- The universal bound is attained by a valid maximal remainder and one demand.
theorem issuedWindowTight (d a : Nat) (dir : Direction) (hd : 0 < d) :
    creditValid d ⟨some dir, d-1⟩ ∧
      issuedTotal d ⟨some dir, d-1⟩ [.demand dir a] = (a+d-1)/d := by
  constructor
  · simp [creditValid]
    omega
  · simp [issuedTotal, creditTick, eligible, issued]
    have h : d - 1 + a = a + d - 1 := by omega
    rw [h]

#print axioms issuedWindowBound
#print axioms issuedAfterPrefixBound
#print axioms issuedTimeEnvelope
#print axioms issuedWindowTight

-- Sampled thermal envelope inspired by the refined thermostat example in
-- Hybrid-Verification/Hybrid_Programs/Verification_Examples/Temp_Controller.thy.
-- All quantities use exact nonnegative units. The plant's growth bound is
-- an assumption; this module does not establish a bound for Lenovo hardware.
def observationGuard (sample now maxAge measured err rate delay limit : Nat) : Prop :=
  sample ≤ now ∧ now - sample ≤ maxAge ∧
    measured + err + rate * (now - sample + delay) ≤ limit

theorem observationGuardEarlier
    (sample earlier now maxAge measured err rate delay limit : Nat)
    (hs : sample ≤ earlier) (ht : earlier ≤ now)
    (h : observationGuard sample now maxAge measured err rate delay limit) :
    observationGuard sample earlier maxAge measured err rate delay limit := by
  obtain ⟨_, ha, hb⟩ := h
  have ha' : earlier - sample ≤ now - sample := by omega
  have hm := Nat.mul_le_mul_left rate (Nat.add_le_add_right ha' delay)
  exact ⟨hs, Nat.le_trans ha' ha, by omega⟩

theorem observationRejectFuture
    (sample now maxAge measured err rate delay limit : Nat) (h : now < sample) :
    ¬ observationGuard sample now maxAge measured err rate delay limit := by
  intro hg
  have hh := hg.1
  omega

theorem observationRejectStale
    (sample now maxAge measured err rate delay limit : Nat)
    (h : maxAge < now - sample) :
    ¬ observationGuard sample now maxAge measured err rate delay limit := by
  intro hg
  have hh := hg.2.1
  omega

-- Exact safe horizon for a positive worst-case heating rate. The initial
-- headroom hypothesis prevents truncated natural subtraction hiding a violation.
theorem thermalHorizonIff (measured err rate elapsed limit : Nat)
    (hr : 0 < rate) (hh : measured + err ≤ limit) :
    measured + err + rate * elapsed ≤ limit ↔
      elapsed ≤ (limit - (measured + err)) / rate := by
  rw [Nat.le_div_iff_mul_le hr, Nat.mul_comm elapsed rate]
  omega

-- A conditional bound at every point through the proposed response horizon.
-- actualAtSample may differ from measured; growth need not be monotone.
theorem observationHorizonSound
    (sample now maxAge measured err rate delay limit actualAtSample
      actualAtFuture future : Nat)
    (hg : observationGuard sample now maxAge measured err rate delay limit)
    (hf : future ≤ now + delay) (hs : sample ≤ future)
    (hm : actualAtSample ≤ measured + err)
    (hplant : actualAtFuture ≤ actualAtSample + rate * (future - sample)) :
    actualAtFuture ≤ limit := by
  have htime : future - sample ≤ now - sample + delay := by omega
  have hr := Nat.mul_le_mul_left rate htime
  have hb := hg.2.2
  omega

-- Positive fixed dwell is not itself a safe thermal waiting horizon.
-- Synthetic units, not machine thresholds.
theorem fixedDwellNotThermalGuard :
    observationGuard 0 0 10 9 0 2 0 10 ∧
      ¬ observationGuard 0 0 10 9 0 2 2 10 ∧
      (13 : Nat) ≤ 9 + 2 * 2 ∧ 10 < (13 : Nat) := by
  unfold observationGuard
  decide

#print axioms observationGuardEarlier
#print axioms observationRejectFuture
#print axioms observationRejectStale
#print axioms thermalHorizonIff
#print axioms observationHorizonSound
#print axioms fixedDwellNotThermalGuard

-- Sampled weighted dwell, independently modeled from SmartLive's
-- minimum-endpoint-rate rule. Integer subunits, not C++ floating point.
-- Neither the endpoint minimum nor the sampled demand certifies the
-- physical behavior of the plant between samples.
def weightedInterval (dt r0 r1 : Nat) : Nat := dt * min r0 r1

def dwellIncrement (qualified : Bool) (maxGap dt r0 r1 : Nat) : Nat :=
  if qualified && (decide (0 < dt ∧ dt ≤ maxGap)) then
    weightedInterval dt r0 r1
  else 0

theorem dwellUnqualified (maxGap dt r0 r1 : Nat) :
    dwellIncrement false maxGap dt r0 r1 = 0 := by
  simp [dwellIncrement]

theorem dwellLate (qualified : Bool) (maxGap dt r0 r1 : Nat)
    (h : maxGap < dt) : dwellIncrement qualified maxGap dt r0 r1 = 0 := by
  have hn : ¬ (0 < dt ∧ dt ≤ maxGap) := by omega
  simp [dwellIncrement, hn]

theorem dwellZeroGap (qualified : Bool) (maxGap r0 r1 : Nat) :
    dwellIncrement qualified maxGap 0 r0 r1 = 0 := by
  simp [dwellIncrement]

theorem dwellQualified (maxGap dt r0 r1 : Nat)
    (hp : 0 < dt) (hg : dt ≤ maxGap) :
    dwellIncrement true maxGap dt r0 r1 = weightedInterval dt r0 r1 := by
  simp [dwellIncrement, hp, hg]

theorem weightedEndpointBound (dt r0 r1 : Nat) :
    weightedInterval dt r0 r1 ≤ dt * r0 ∧
      weightedInterval dt r0 r1 ≤ dt * r1 := by
  exact ⟨Nat.mul_le_mul_left dt (Nat.min_le_left _ _),
         Nat.mul_le_mul_left dt (Nat.min_le_right _ _)⟩

-- Refinement of a valid mathematical interval increases or preserves
-- the estimate when the inserted rate does not fall below both endpoints.
-- This statement is independent of the max-gap eligibility filter.
theorem weightedRefinement (x y r0 mid r1 : Nat)
    (h : min r0 r1 ≤ mid) :
    weightedInterval (x+y) r0 r1 ≤
      weightedInterval x r0 mid + weightedInterval y mid r1 := by
  have hl : min r0 r1 ≤ min r0 mid :=
    Nat.le_min.mpr ⟨Nat.min_le_left _ _, h⟩
  have hr : min r0 r1 ≤ min mid r1 :=
    Nat.le_min.mpr ⟨h, Nat.min_le_right _ _⟩
  have hx := Nat.mul_le_mul_left x hl
  have hy := Nat.mul_le_mul_left y hr
  unfold weightedInterval
  rw [Nat.add_mul]
  omega

-- A hidden valley invalidates unconditional partition invariance.
theorem weightedHiddenValley :
    weightedInterval 2 5 5 = 10 ∧
      weightedInterval 1 5 1 + weightedInterval 1 1 5 = 2 := by decide

-- One hot endpoint does not retroactively grant the larger rate.
theorem weightedHotEndpoint :
    weightedInterval 3 2 8 = 6 ∧ weightedInterval 3 2 8 < 3*8 := by decide

-- Max-gap rejection may differ under refinement: qualification is
-- an observation-evidence policy, not an integration identity.
theorem dwellGapRefinementCounterexample :
    dwellIncrement true 1 2 5 5 = 0 ∧
      dwellIncrement true 1 1 5 5 + dwellIncrement true 1 1 5 5 = 10 := by decide

#print axioms dwellUnqualified
#print axioms dwellLate
#print axioms dwellZeroGap
#print axioms dwellQualified
#print axioms weightedEndpointBound
#print axioms weightedRefinement
#print axioms weightedHiddenValley
#print axioms weightedHotEndpoint
#print axioms dwellGapRefinementCounterexample

-- Under a separately established Lipschitz bound on the instantaneous
-- evidence rate, both endpoint observations imply an interior lower bound.
-- The two inequalities are explicit premises, not facts about Lenovo.
def robustRateFloor (dt lipschitz r0 r1 : Nat) : Nat :=
  (r0 + r1 - lipschitz * dt + 1) / 2

theorem robustRateFloorSound (dt lipschitz r0 r1 atTime actual : Nat)
    (ht : atTime ≤ dt)
    (hleft : r0 ≤ actual + lipschitz * atTime)
    (hright : r1 ≤ actual + lipschitz * (dt - atTime)) :
    robustRateFloor dt lipschitz r0 r1 ≤ actual := by
  have he : atTime + (dt - atTime) = dt := by omega
  have hp := congrArg (fun t => lipschitz * t) he
  change lipschitz * (atTime + (dt - atTime)) = lipschitz * dt at hp
  rw [Nat.mul_add] at hp
  unfold robustRateFloor
  omega

theorem robustRateValleyExample :
    robustRateFloor 2 4 5 5 = 1 ∧ weightedInterval 2 5 5 = 10 := by decide

#print axioms robustRateFloorSound
#print axioms robustRateValleyExample

-- Pairwise measurement feasibility: a finite sample can refute an
-- asserted growth budget, but cannot certify its global sufficiency.
def measurementFits (measured err actual : Nat) : Prop :=
  actual ≤ measured + err ∧ measured ≤ actual + err

def necessaryRiseBudget (m0 m1 e0 e1 : Nat) : Nat :=
  m1 - (m0 + e0 + e1)

theorem measuredRiseNecessary (m0 m1 e0 e1 actual0 actual1 budget : Nat)
    (h0 : measurementFits m0 e0 actual0)
    (h1 : measurementFits m1 e1 actual1)
    (hg : actual1 ≤ actual0 + budget) :
    necessaryRiseBudget m0 m1 e0 e1 ≤ budget := by
  unfold measurementFits at h0 h1
  unfold necessaryRiseBudget
  omega

-- Sharp for one pair alone: take the highest feasible first value
-- and the lowest feasible second value. Not global trace feasibility.
theorem measuredPairFeasibleIff (m0 m1 e0 e1 budget : Nat) :
    (∃ actual0 actual1 : Nat,
      measurementFits m0 e0 actual0 ∧ measurementFits m1 e1 actual1 ∧
        actual1 ≤ actual0 + budget) ↔
      necessaryRiseBudget m0 m1 e0 e1 ≤ budget := by
  constructor
  · rintro ⟨actual0, actual1, h0, h1, hg⟩
    exact measuredRiseNecessary m0 m1 e0 e1 actual0 actual1 budget h0 h1 hg
  · intro h
    refine ⟨m0+e0, m1-e1, ?_, ?_, ?_⟩
    · unfold measurementFits
      omega
    · unfold measurementFits
      omega
    · unfold necessaryRiseBudget at h
      omega

theorem measuredRateRejected (m0 m1 e0 e1 dt rate : Nat)
    (h : rate*dt < necessaryRiseBudget m0 m1 e0 e1) :
    ¬ (∃ actual0 actual1 : Nat,
      measurementFits m0 e0 actual0 ∧ measurementFits m1 e1 actual1 ∧
        actual1 ≤ actual0 + rate*dt) := by
  intro hx
  have hh := (measuredPairFeasibleIff m0 m1 e0 e1 (rate*dt)).mp hx
  omega

-- Without a regularity premise, equal endpoints do not bound an
-- unobserved interior value, even on a three-tick discrete trace.
theorem endpointPeakUnbounded (m cap : Nat) :
    ∃ trace : Nat → Nat,
      trace 0 = m ∧ trace 2 = m ∧ cap < trace 1 := by
  refine ⟨fun t => if t = 1 then cap+1 else m, ?_⟩
  simp

-- Historical displayed selected-temperature endpoints: 82C to 85C
-- in 14s. Millidegree units and integer seconds; exact timestamps
-- and error assumptions are illustrative, not calibrated evidence.
theorem historicalPairSensitivity :
    necessaryRiseBudget 82000 85000 0 0 = 3000 ∧
    necessaryRiseBudget 82000 85000 1000 1000 = 1000 ∧
    214*14 < necessaryRiseBudget 82000 85000 0 0 ∧
    necessaryRiseBudget 82000 85000 0 0 ≤ 215*14 ∧
    71*14 < necessaryRiseBudget 82000 85000 1000 1000 ∧
    necessaryRiseBudget 82000 85000 1000 1000 ≤ 72*14 := by decide

#print axioms measuredRiseNecessary
#print axioms measuredPairFeasibleIff
#print axioms measuredRateRejected
#print axioms endpointPeakUnbounded
#print axioms historicalPairSensitivity

-- Set-valued speed observer. Candidate predicates refer to the SAME
-- physical state/time after qualification; this file does not establish
-- any physical sensor error or acceleration bound.
def restrictSpeed (prior measured : Nat → Prop) (qualified : Bool) (x : Nat) : Prop :=
  prior x ∧ (qualified = true → measured x)

theorem speedRestrictionSound (prior measured : Nat → Prop) (q : Bool) (x : Nat)
    (hp : prior x) (hm : q = true → measured x) :
    restrictSpeed prior measured q x := ⟨hp, hm⟩

theorem speedMissingNeutral (prior measured : Nat → Prop) (x : Nat) :
    restrictSpeed prior measured false x ↔ prior x := by
  simp [restrictSpeed]

theorem speedRestrictionCommutes (prior a b : Nat → Prop) (qa qb : Bool) (x : Nat) :
    restrictSpeed (restrictSpeed prior a qa) b qb x ↔
      restrictSpeed (restrictSpeed prior b qb) a qa x := by
  unfold restrictSpeed
  constructor
  · intro ⟨⟨hp, ha⟩, hb⟩
    exact ⟨⟨hp, hb⟩, ha⟩
  · intro ⟨⟨hp, hb⟩, ha⟩
    exact ⟨⟨hp, ha⟩, hb⟩

-- Propagate a candidate through a separately justified finite motion
-- budget. Missing measurements do not impose a new constraint.
def speedReach (prior : Nat → Prop) (budget now : Nat) : Prop :=
  ∃ old : Nat, prior old ∧ measurementFits old budget now

theorem speedReachSound (prior : Nat → Prop) (budget old now : Nat)
    (hp : prior old) (hm : measurementFits old budget now) :
    speedReach prior budget now := ⟨old, hp, hm⟩

theorem speedReachComposeBound (prior : Nat → Prop) (a b x : Nat) :
    speedReach (speedReach prior a) b x → speedReach prior (a+b) x := by
  intro ⟨mid, ⟨old, hp, ha⟩, hb⟩
  refine ⟨old, hp, ?_⟩
  unfold measurementFits at *
  omega

-- One arbitrary faulty constraint among THREE channel groups:
-- pairwise intersections are UNIONED, not voted on point estimates.
-- A group may carry a universal predicate (unknown); that contributes
-- no information and is not corroboration. Two EC reads sharing a
-- failure source must not be counted as two distinct fault groups.
def pairSupport (a b c : Nat → Prop) (x : Nat) : Prop :=
  (a x ∧ b x) ∨ (a x ∧ c x) ∨ (b x ∧ c x)

def robustSpeed (prior a b c : Nat → Prop) (x : Nat) : Prop :=
  prior x ∧ pairSupport a b c x

theorem robustSpeedSound (prior a b c : Nat → Prop) (x : Nat)
    (hp : prior x)
    (h : (a x ∧ b x) ∨ (a x ∧ c x) ∨ (b x ∧ c x)) :
    robustSpeed prior a b c x := ⟨hp, h⟩

theorem robustSpeedContainsIntersection (prior a b c : Nat → Prop) (x : Nat)
    (hp : prior x) (ha : a x) (hb : b x) (_hc : c x) :
    robustSpeed prior a b c x := ⟨hp, Or.inl ⟨ha,hb⟩⟩

theorem robustSpeedUnknownChannel (prior a b : Nat → Prop) (x : Nat) :
    robustSpeed prior a b (fun _ => True) x ↔ prior x ∧ (a x ∨ b x) := by
  unfold robustSpeed pairSupport
  constructor
  · intro ⟨hp, h⟩
    rcases h with hab | hac | hbc
    · exact ⟨hp, Or.inl hab.1⟩
    · exact ⟨hp, Or.inl hac.1⟩
    · exact ⟨hp, Or.inr hbc.1⟩
  · intro ⟨hp, h⟩
    rcases h with ha | hb
    · exact ⟨hp, Or.inr (Or.inl ⟨ha, trivial⟩)⟩
    · exact ⟨hp, Or.inr (Or.inr ⟨hb, trivial⟩)⟩

-- Illustrative predicates, NOT calibrated L14 measurement intervals.
-- Two copies of the same stale EC reading would falsely select 5289;
-- grouping them as one constraint retains the alternative speed.
theorem sharedFaultCounterexample :
    pairSupport (fun x => x = 5289) (fun x => x = 5289) (fun x => x = 2500) 5289 ∧
    ¬ pairSupport (fun x => x = 5289) (fun x => x = 5289) (fun x => x = 2500) 2500 ∧
    robustSpeed (fun _ => True) (fun x => x = 5289) (fun x => x = 2500) (fun _ => True) 2500 := by
  simp [pairSupport, robustSpeed]

def harmonicMatches (line base : Nat) : Prop :=
  ∃ order : Nat, 0 < order ∧ line = order * base

-- Exact harmonic evidence cannot reject a submultiple of the base
-- when orders are unrestricted; shared measurements do not remove it.
theorem harmonicSubmultiple (line base scale lower : Nat)
    (hs : 0 < scale) (hb : base = scale * lower)
    (h : harmonicMatches line base) : harmonicMatches line lower := by
  obtain ⟨k, hk, he⟩ := h
  exact ⟨k*scale, Nat.mul_pos hk hs, by rw [he,hb,Nat.mul_assoc]⟩

theorem harmonicListSubmultiple (lines : List Nat) (base scale lower : Nat)
    (hs : 0 < scale) (hb : base = scale * lower)
    (h : ∀ line ∈ lines, harmonicMatches line base) :
    ∀ line ∈ lines, harmonicMatches line lower := by
  intro line hm
  exact harmonicSubmultiple line base scale lower hs hb (h line hm)

#print axioms speedRestrictionSound
#print axioms speedMissingNeutral
#print axioms speedRestrictionCommutes
#print axioms speedReachSound
#print axioms speedReachComposeBound
#print axioms robustSpeedSound
#print axioms robustSpeedContainsIntersection
#print axioms robustSpeedUnknownChannel
#print axioms sharedFaultCounterexample
#print axioms harmonicSubmultiple
#print axioms harmonicListSubmultiple

-- Discrete, exact energy accounting (all quantities in one common
-- nonnegative integer energy unit). This is not a calibrated RC plant.
def energyBalance (stored input removed next : Nat) : Prop :=
  next + removed = stored + input

-- Candidate speed is not itself a cooling coefficient: removed heat
-- can depend on additional hidden plant state and input history.
def heatImage (speeds : Nat → Prop) (cooling : Nat → Nat → Prop) (q : Nat) : Prop :=
  ∃ speed, speeds speed ∧ cooling speed q

theorem heatImageSound (speeds : Nat → Prop) (cooling : Nat → Nat → Prop)
    (speed q : Nat) (hs : speeds speed) (hc : cooling speed q) :
    heatImage speeds cooling q := ⟨speed, hs, hc⟩

theorem heatImageMono (a b : Nat → Prop) (cooling : Nat → Nat → Prop)
    (h : ∀ s, a s → b s) (q : Nat) :
    heatImage a cooling q → heatImage b cooling q := by
  intro ⟨s, hs, hc⟩
  exact ⟨s, h s hs, hc⟩

theorem energyEnvelope (stored input removed next lo hi inLo inHi outLo outHi : Nat)
    (hs : lo ≤ stored ∧ stored ≤ hi)
    (hi' : inLo ≤ input ∧ input ≤ inHi)
    (ho : outLo ≤ removed ∧ removed ≤ outHi)
    (hb : energyBalance stored input removed next) :
    lo + inLo - outHi ≤ next ∧ next ≤ hi + inHi - outLo := by
  unfold energyBalance at hb
  omega

theorem energyUpperSharp (hi inHi outLo : Nat)
    (h : outLo ≤ hi + inHi) :
    energyBalance hi inHi outLo (hi + inHi - outLo) := by
  unfold energyBalance
  omega

-- Sound bounds are required over every admissible cooling outcome,
-- not only the most probable speed or a chosen nominal value.
def coolingLowerBound (speeds : Nat → Prop) (cooling : Nat → Nat → Prop)
    (lower : Nat) : Prop :=
  ∀ q, heatImage speeds cooling q → lower ≤ q

theorem coolingBoundNarrow (a b : Nat → Prop) (cooling : Nat → Nat → Prop)
    (lower : Nat) (h : ∀ s, a s → b s)
    (hb : coolingLowerBound b cooling lower) :
    coolingLowerBound a cooling lower := by
  intro q hq
  exact hb q (heatImageMono a b cooling h q hq)

-- An empty candidate set must not certify a thermal limit vacuously.
def thermalCertificate (speeds : Nat → Prop) (cooling : Nat → Nat → Prop)
    (hi inHi lower limit : Nat) : Prop :=
  (∃ q, heatImage speeds cooling q) ∧
  coolingLowerBound speeds cooling lower ∧ hi + inHi ≤ limit + lower

theorem thermalCertificateSound (speeds : Nat → Prop) (cooling : Nat → Nat → Prop)
    (hi inHi lower limit stored input removed next speed : Nat)
    (cert : thermalCertificate speeds cooling hi inHi lower limit)
    (hs : speeds speed) (hc : cooling speed removed)
    (ht : stored ≤ hi) (hp : input ≤ inHi)
    (hb : energyBalance stored input removed next) :
    next ≤ limit := by
  obtain ⟨_, hl, hg⟩ := cert
  have hr := hl removed (heatImageSound speeds cooling speed removed hs hc)
  unfold energyBalance at hb
  omega

theorem emptySpeedNoCertificate (cooling : Nat → Nat → Prop)
    (hi inHi lower limit : Nat) :
    ¬ thermalCertificate (fun _ => False) cooling hi inHi lower limit := by
  intro h
  obtain ⟨⟨q, s, hs, _⟩, _⟩ := h
  exact hs

-- Without a qualified positive cooling floor, use zero guaranteed
-- removal, not a nominal heat loss inferred from stale RPM.
theorem noCoolingGuarantee (stored input removed next : Nat)
    (h : energyBalance stored input removed next) :
    next ≤ stored + input := by
  unfold energyBalance at h
  omega

-- Two possible cooling outcomes at the same reported speed. Synthetic
-- energy units: a nominal-only certificate would miss the hotter state.
theorem hiddenCoolingCounterexample :
    energyBalance 70 20 15 75 ∧ energyBalance 70 20 0 90 ∧
    75 ≤ 80 ∧ 80 < 90 := by unfold energyBalance; decide

#print axioms heatImageSound
#print axioms heatImageMono
#print axioms energyEnvelope
#print axioms energyUpperSharp
#print axioms coolingBoundNarrow
#print axioms thermalCertificateSound
#print axioms emptySpeedNoCertificate
#print axioms noCoolingGuarantee
#print axioms hiddenCoolingCounterexample

end RateLimited
