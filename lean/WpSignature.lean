import WpRead

/-! From the level sums of labels to all the scans except possibly those
belonging to previously fixed generators. -/
namespace Odometer.Frame
open WeakBranch
universe v
variable {G I : Type*} [Group G] {p : ℕ} {A : Frame.{v} G} {a : I → G}
attribute [local instance] Odometer.Frame.finite

/-- A level cocycle whose value on a word at any point can be read by
a finite sum of point observations. -/
structure Signature (A : Frame G) (a : I → G) (p n : ℕ) where
  value : List I → A.X n → ZMod p
  start : ∀ x, value [] x = 0
  step : ∀ i w x, value (i::w) x = value [i] (A.atPoint a x w) + value w x
  readable : ∀ x, Known A a (fun w => value w x)

namespace Signature
variable [DecidableEq I] {n : ℕ}

theorem recover {i : I} (f : A.X n → ZMod p) (s t : Signature A a p n)
    (h : ∀ j x, s.value [j] x - t.value [j] x = if i = j then f x else 0)
    (x : A.X n) :
    Known A a (scan i fun w => f (A.atPoint a x w)) := by
  have g : (fun w => s.value w x) - (fun w => t.value w x) =
      scan i (fun w => f (A.atPoint a x w)) := by
    funext w
    simp only [Pi.sub_apply]
    induction w with
    | nil => simp [s.start, t.start, scan]
    | cons j w ih =>
      rw [s.step, t.step, add_sub_add_comm, h, ih, scan]
  rw [← g]
  exact (s.readable x).sub (t.readable x)

def Separates (A : Frame G) (a : I → G) (p : ℕ) (i : I) :=
  ∀ n (f : A.X n → ZMod p), ∃ s t : Signature A a p n,
    ∀ j x, s.value [j] x - t.value [j] x = if i = j then f x else 0

theorem scans {i : I} (h : Separates A a p i) : A.Scans a p i := by
  intro n x f
  obtain ⟨s,t,hst⟩ := h n f
  exact recover f s t hst x

end Signature

variable [DecidableEq I] {B : Set I}

/-- A simultaneous primitive for the specified letters. -/
def Primitives (A : Frame G) (a : I → G) (p : ℕ) (B : Set I) : Prop :=
  ∀ i ∈ B, ∀ n (x : A.X n) (f : A.X n → ZMod p),
    ∃ (m : ℕ) (y : A.X m) (g : A.X m → ZMod p), ∀ (j : I), j ∈ B → ∀ w,
      g (A.act m (a j) (A.atPoint a y w)) - g (A.atPoint a y w) =
        if i = j then f (A.atPoint a x w) else 0

def LevelNull (A : Frame G) (a : I → G) :=
  ∀ n, ∃ s : Finset I, ∀ j ∉ s, A.act n (a j) = 1

omit [DecidableEq I] in
theorem LevelNull.finite [Finite I] : LevelNull A a := by
  letI := Fintype.ofFinite I
  exact fun _ => ⟨Finset.univ, fun j h => (h (Finset.mem_univ j)).elim⟩

theorem primitive_scans (hn : A.LevelNull a)
    (h : ∀ j ∉ B, A.Scans a p j) (hb : A.Primitives a p B)
    (i : I) (hi : i ∈ B) : A.Scans a p i := by
  classical
  intro n x f
  obtain ⟨m,y,g,e⟩ := hb i hi n x f
  obtain ⟨s,hs⟩ := hn m
  let u := s.filter (fun j => j ∉ B)
  let d (j : I) (z : A.X m) := g (A.act m (a j) z) - g z
  let r (j : I) := scan j fun w => d j (A.atPoint a y w)
  have hstep (j : I) (w : List I) :
      g (A.atPoint a y (j :: w)) - g (A.atPoint a y w) =
      (if i = j then f (A.atPoint a x w) else 0) +
      ∑ l ∈ u, if l = j then d l (A.atPoint a y w) else 0 := by
    simp only [at_cons, Finset.sum_ite_eq', Finset.mem_filter, u]
    by_cases hj : j ∈ B
    · simp [hj, e j hj w]
    have hij : i ≠ j := by rintro rfl; contradiction
    by_cases hj' : j ∈ s
    · simp [hij, hj, hj', d]
    · simp [hij, hj', hs j hj']
  have te (w : List I) :
      g (A.atPoint a y w) - g y =
      scan i (fun t => f (A.atPoint a x t)) w + ∑ j ∈ u, r j w := by
    induction w with
    | nil => simp [r, scan]
    | cons j w ih =>
      rw [← sub_add_sub_cancel (g (A.atPoint a y (j::w))) (g (A.atPoint a y w)) (g y),
        hstep, ih]
      simp only [r, scan, Finset.sum_add_distrib]
      abel
  have hsum : A.Known a (∑ j ∈ u, r j) := by
    apply Known.sum
    exact fun j hj => h j (Finset.mem_filter.mp hj).2 y (d j)
  have ht : scan i (fun w => f (A.atPoint a x w)) =
      ((fun w => g (A.atPoint a y w)) - fun _ => g y) - ∑ j ∈ u, r j := by
    funext w
    simp only [Pi.sub_apply, Finset.sum_apply, te, add_sub_cancel_right]
  rw [ht]
  exact ((Known.point y g).sub (.const _)).sub hsum

theorem all_scans (hn : A.LevelNull a)
    (h : ∀ j ∉ B, Signature.Separates A a p j) (hb : A.Primitives a p B)
    (i : I) : A.Scans a p i := by
  by_cases hi : i ∈ B
  · exact primitive_scans hn (B := B) (fun j hj => Signature.scans (h j hj)) hb i hi
  · exact Signature.scans (h i hi)

end Odometer.Frame

#print axioms Odometer.Frame.Signature.recover
#print axioms Odometer.Frame.Signature.scans
#print axioms Odometer.Frame.LevelNull.finite
#print axioms Odometer.Frame.primitive_scans
#print axioms Odometer.Frame.all_scans
