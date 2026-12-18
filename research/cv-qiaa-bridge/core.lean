import Mathlib.Tactic.Ring

inductive State | zero | one

def weight (a b : Int) : State → Int
  | .zero => a*a
  | .one => b*b

def q (a b : Int) : State → State → Int
  | .zero, .one => b*b
  | .one, .zero => a*a
  | _, _ => 0

-- Row-generator action on observables.
def L (a b : Int) (f : State → Int) : State → Int
  | .zero => b*b*f .one - b*b*f .zero
  | .one => a*a*f .zero - a*a*f .one

-- Square-root weighting map (D f), without silently assuming an inverse.
def D (a b : Int) (f : State → Int) : State → Int
  | .zero => a*f .zero
  | .one => b*f .one

-- The symmetric candidate H on the image of D.
def H (a b : Int) (f : State → Int) : State → Int
  | .zero => b*b*f .zero - a*b*f .one
  | .one => a*a*f .one - a*b*f .zero

theorem detailed_balance (a b : Int) (x y : State) :
    weight a b x * q a b x y = weight a b y * q a b y x := by
  cases x <;> cases y <;> simp [weight, q] <;> ring

theorem generator_annihilates_one (a b : Int) :
    L a b (fun _ => 1) = fun _ => 0 := by
  funext s
  cases s <;> simp [L]

theorem intertwining (a b : Int) (f : State → Int) :
    H a b (D a b f) = fun s => -(D a b (L a b f) s) := by
  funext s
  cases s <;> simp [H, D, L] <;> ring

def psi (a b : Int) : State → Int := D a b (fun _ => 1)

theorem ground_state (a b : Int) : H a b (psi a b) = fun _ => 0 := by
  rw [psi, intertwining, generator_annihilates_one]
  funext s
  cases s <;> simp [D]

def dot (f g : State → Int) : Int :=
  f .zero * g .zero + f .one * g .one

theorem H_symmetric (a b : Int) (f g : State → Int) :
    dot f (H a b g) = dot (H a b f) g := by
  simp [dot, H]; ring
