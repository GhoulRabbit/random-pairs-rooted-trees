import WpExtension

/-! Observable functions of positive words. The levels are finite actions,
and agreeing at a later level implies agreement at earlier levels. -/
namespace Odometer
open WeakBranch
universe v t u
variable {I G : Type*} [Group G] {p : ℕ}

structure Frame (G : Type*) [Group G] where
  X : ℕ → Type v
  finite : ∀ n, Finite (X n)
  act : ∀ n, G →* Equiv.Perm (X n)
  refines : ∀ {n m : ℕ}, n ≤ m → ∀ {g h : G}, act m g = act m h → act n g = act n h

namespace Frame
variable {A : Frame.{v} G} {a : I → G}
attribute [local instance] Frame.finite

def atPoint (A : Frame G) (a : I → G) {n : ℕ} (x : A.X n) (w : List I) :=
  A.act n (ev a w) x

@[simp] theorem at_nil {n : ℕ} (x : A.X n) : A.atPoint a x [] = x := by
  simp [atPoint, ev]

@[simp] theorem at_cons {n : ℕ} (x : A.X n) (i : I) (w : List I) :
    A.atPoint a x (i::w) = A.act n (a i) (A.atPoint a x w) := by
  simp [atPoint, ev]

inductive Known (A : Frame G) (a : I → G) : (List I → ZMod p) → Prop where
  | const (c : ZMod p) : Known A a (fun _ => c)
  | point {n : ℕ} (x : A.X n) (f : A.X n → ZMod p) :
      Known A a (fun w => f (A.atPoint a x w))
  | add {f g} : Known A a f → Known A a g → Known A a (f + g)
  | neg {f} : Known A a f → Known A a (-f)

theorem Known.sub {f g : List I → ZMod p} (hf : Known A a f) (hg : Known A a g) :
    Known A a (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem Known.sum {J : Type*} (s : Finset J) (f : J → List I → ZMod p)
    (h : ∀ i ∈ s, Known A a (f i)) : Known A a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .const 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

def Reads (A : Frame G) (a : I → G) (f : List I → ZMod p) (n : ℕ) :=
  ∀ u w : List I, A.act n (ev a u) = A.act n (ev a w) → f u = f w

theorem Reads.mono {n m : ℕ} {f : List I → ZMod p} (h : A.Reads a f n) (hm : n ≤ m) :
    A.Reads a f m := fun u w e => h u w (A.refines hm e)

theorem Known.level {f : List I → ZMod p} (h : A.Known a f) :
    ∃ n, A.Reads a f n := by
  induction h with
  | const c => exact ⟨0,fun _ _ _ => rfl⟩
  | @point n x f =>
    refine ⟨n,fun u w e => ?_⟩
    simp only [atPoint, e]
  | @add f g _ _ hf hg =>
    obtain ⟨n, hn⟩ := hf
    obtain ⟨m, hm⟩ := hg
    refine ⟨max n m, fun u w e => ?_⟩
    rw [Pi.add_apply, Pi.add_apply, hn.mono (le_max_left n m) u w e,
      hm.mono (le_max_right n m) u w e]
  | neg _ hf =>
    obtain ⟨n, hn⟩ := hf
    exact ⟨n, fun u w e => congrArg Neg.neg (hn u w e)⟩

variable [DecidableEq I]
def Scans (A : Frame G) (a : I → G) (p : ℕ) (i : I) : Prop :=
  ∀ {n : ℕ} (x : A.X n) (f : A.X n → ZMod p),
    A.Known a (scan i fun w => f (A.atPoint a x w))

theorem Scans.pass (h0 : Nonempty (A.X 0)) {i : I} (h : A.Scans a p i)
    {f : List I → ZMod p} (hf : A.Known a f) : A.Known a (scan i f) := by
  induction hf with
  | const c => exact h (Classical.choice h0) (fun _ => c)
  | point x f => exact h x f
  | add _ _ b d => rw [scan_add]; exact b.add d
  | neg _ b => rw [scan_neg]; exact b.neg

theorem counts (h0 : Nonempty (A.X 0)) (h : ∀ i, A.Scans a p i) (t : List I) :
    A.Known a (count p t) := by
  induction t with
  | nil => exact .const 1
  | cons i t ih => exact Scans.pass (i := i) h0 (h i) ih

variable [Fact p.Prime]
theorem finite_target (h0 : Nonempty (A.X 0)) (h : ∀ i, A.Scans a p i)
    {P : Type*} [Group P] [Finite P] (hp : IsPGroup p P) (b : I → P)
    {s : Finset I} (hs : ∀ i ∉ s, b i = 1) :
    ∃ n, ∀ u w, A.act n (ev a u) = A.act n (ev a w) → ev b u = ev b w := by
  obtain ⟨t,ht⟩ := support_separation hp b hs
  choose k hk using fun w => (counts h0 h w).level
  refine ⟨t.sup k, fun u w e => ht u w ?_⟩
  intro j hj
  exact (hk j).mono (Finset.le_sup (f := k) hj) u w e

variable [TopologicalSpace G] [IsTopologicalGroup G]
theorem extends_finite (h0 : Nonempty (A.X 0)) (h : ∀ i, A.Scans a p i)
    (hc : ∀ n, OpenFibres (A.act n)) : FiniteExtension.{t} p a := by
  rintro P _ _ hp b ⟨s,hs⟩
  obtain ⟨n,hn⟩ := finite_target h0 h hp b hs
  exact word_factor a b _ (hc n) hn

variable [CompactSpace G] [T2Space G]
theorem extends_compact (h0 : Nonempty (A.X 0)) (h : ∀ i, A.Scans a p i)
    (hc : ∀ n, OpenFibres (A.act n)) {Q : Type u} [Group Q] [TopologicalSpace Q]
    [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] (hq : ResidualP.{t} p Q)
    (b : I → Q) (hb : NullAtOne b) :
    ∃! f : generated a →* Q, Continuous f ∧ ∀ i, f (generator a i) = b i :=
  compact_extension (extends_finite h0 h hc) hq hb


end Frame
end Odometer

#print axioms Odometer.Frame.at_nil
#print axioms Odometer.Frame.at_cons
#print axioms Odometer.Frame.Known.sub
#print axioms Odometer.Frame.Known.sum
#print axioms Odometer.Frame.Reads.mono
#print axioms Odometer.Frame.Known.level
#print axioms Odometer.Frame.Scans.pass
#print axioms Odometer.Frame.counts
#print axioms Odometer.Frame.finite_target
#print axioms Odometer.Frame.extends_finite
#print axioms Odometer.Frame.extends_compact
