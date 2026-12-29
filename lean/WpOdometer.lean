import WpSignature

/-! A primitive one level farther down the tree. Position u with carry d
has potential sum_{i<u} f(i) + d sum_i f(i). -/
namespace Odometer.Frame
open WeakBranch
universe v t u
variable {G I : Type*} [Group G] {p : ℕ} {A : Frame.{v} G} {a : I → G}

/-- The usual two consecutive odometer levels with low digits first.
Only the displayed equations for their coordinates are needed. -/
structure Carry (A : Frame G) (p : ℕ) (x : G) (n : ℕ) where
  period : ℕ
  low : A.X (n+1) → ℕ
  digit : A.X (n+1) → ZMod p
  vertex : ℕ → A.X n
  bound : ∀ y, low y < period
  onto : ∀ u, ∃ y, vertex (low y) = u
  action : ∀ (g : G) y, vertex (low (A.act (n+1) g y)) = A.act n g (vertex (low y))
  inside : ∀ y, low y + 1 < period →
    low (A.act (n+1) x y) = low y + 1 ∧ digit (A.act (n+1) x y) = digit y
  last : ∀ y, low y + 1 = period →
    low (A.act (n+1) x y) = 0 ∧ digit (A.act (n+1) x y) = digit y + 1

namespace Carry
variable {n : ℕ} {x : G} (C : Carry A p x n)

def sumTo (f : A.X n → ZMod p) (k : ℕ) := ∑ i ∈ Finset.range k, f (C.vertex i)

def potential (f : A.X n → ZMod p) (y : A.X (n+1)) :=
  C.sumTo f (C.low y) + C.digit y * C.sumTo f C.period

theorem increment (f : A.X n → ZMod p) (y : A.X (n+1)) :
    C.potential f (A.act (n+1) x y) - C.potential f y = f (C.vertex (C.low y)) := by
  rcases (Nat.succ_le_of_lt (C.bound y)).eq_or_lt with h|h
  · obtain ⟨h₁,h₂⟩ := C.last y h
    unfold potential
    rw [h₁, h₂, add_mul, one_mul, ← h]
    simp only [sumTo, Finset.range_zero, Finset.sum_empty, Finset.sum_range_succ]
    abel
  · obtain ⟨h₁,h₂⟩ := C.inside y h
    unfold potential
    rw [h₁, h₂]
    simp only [sumTo, Finset.sum_range_succ]
    abel

end Carry

variable [DecidableEq I] {i : I}

theorem odometer_primitive (C : ∀ n, Carry A p (a i) n) :
    A.Primitives a p {i} := by
  rintro j hj n x f
  change j = i at hj
  subst j
  obtain ⟨y,hy⟩ := (C n).onto x
  refine ⟨n+1, y, (C n).potential f, ?_⟩
  rintro j hj w
  change j = i at hj
  subst j
  rw [(C n).increment, ite_eq_left rfl]
  unfold atPoint
  rw [(C n).action, hy]

theorem odometer_scans (C : ∀ n, Carry A p (a i) n)
    (hn : A.LevelNull a)
    (h : ∀ j ≠ i, Signature.Separates A a p j) (j : I) : A.Scans a p j :=
  all_scans hn (B := {i}) h (odometer_primitive C) j

variable [Fact p.Prime] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

theorem odometer_extension (h₀ : Nonempty (A.X 0)) (C : ∀ n, Carry A p (a i) n)
    (hc : ∀ n, OpenFibres (A.act n)) (hn : A.LevelNull a)
    (h : ∀ j ≠ i, Signature.Separates A a p j)
    {Q : Type u} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
    [T2Space Q] (hq : ResidualP.{t} p Q) (b : I → Q) (hb : NullAtOne b) :
    ∃! f : generated a →* Q, Continuous f ∧ ∀ j, f (generator a j) = b j :=
  extends_compact h₀ (odometer_scans C hn h) hc hq b hb


end Odometer.Frame

#print axioms Odometer.Frame.Carry.increment
#print axioms Odometer.Frame.odometer_primitive
#print axioms Odometer.Frame.odometer_scans
#print axioms Odometer.Frame.odometer_extension
