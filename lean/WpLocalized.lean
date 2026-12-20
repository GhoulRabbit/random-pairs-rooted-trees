import WpSignature

/-! Localized readings. Every observation below x still carries the endpoint
of x. This gives multiplication by a function at the original level, which
is needed when the fixed letters satisfy relations. -/
namespace Odometer.Frame
open WeakBranch
universe v
variable {I G : Type*} [Group G] {p : ℕ} {A : Frame.{v} G} {a : I → G}
variable {n m l : ℕ} {x : A.X n} {y : A.X m} {z : A.X l}

def Above (A : Frame G) {n m : ℕ} (x : A.X n) (y : A.X m) : Prop :=
  ∃ d : A.X m → A.X n, ∀ g, d (A.act m g y) = A.act n g x

theorem Above.refl (x : A.X n) : A.Above x x := ⟨id, fun _ => rfl⟩

theorem Above.trans (h : A.Above x y) (k : A.Above y z) : A.Above x z := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨e,he⟩ := k
  exact ⟨d ∘ e, fun g => by rw [Function.comp_apply, he, hd]⟩

inductive Here (A : Frame G) (a : I → G) {n : ℕ} (x : A.X n) :
    (List I → ZMod p) → Prop where
  | read {m : ℕ} (y : A.X m) (h : A.Above x y) (f : A.X m → ZMod p) :
      Here A a x (fun w => f (A.atPoint a y w))
  | add {f g} : Here A a x f → Here A a x g → Here A a x (f+g)
  | neg {f} : Here A a x f → Here A a x (-f)

namespace Here
variable {f g : List I → ZMod p}

theorem known (h : A.Here a x f) : A.Known a f := by
  induction h with
  | read y _ b => exact .point y b
  | add _ _ c d => exact c.add d
  | neg _ c => exact c.neg

theorem up (h : A.Here a y f) (k : A.Above x y) : A.Here a x f := by
  induction h with
  | read z hz b => exact .read z (k.trans hz) b
  | add _ _ c d => exact c.add d
  | neg _ c => exact c.neg

theorem const (c : ZMod p) : A.Here a x (fun _ => c) :=
  .read x (Above.refl x) (fun _ => c)

theorem sub (hf : A.Here a x f) (hg : A.Here a x g) : A.Here a x (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem sum {J : Type*} (s : Finset J) (b : J → List I → ZMod p)
    (h : ∀ j ∈ s, A.Here a x (b j)) : A.Here a x (∑ j ∈ s, b j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact const 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem times (h : A.Here a x f) (c : A.X n → ZMod p) :
    A.Here a x (fun w => c (A.atPoint a x w) * f w) := by
  induction h with
  | @read m y hy b =>
    obtain ⟨d,hd⟩ := hy
    have step := Here.read (p := p) (a := a) y (x := x) ⟨d,hd⟩
      (fun u => c (d u) * b u)
    simpa only [atPoint, hd] using step
  | @add g h _ _ b d =>
    simp only [Pi.add_apply, mul_add]
    exact b.add d
  | neg _ b =>
    simp only [Pi.neg_apply, mul_neg]
    exact b.neg

end Here

variable [DecidableEq I]

def LocalScans (A : Frame G) (a : I → G) (p : ℕ) (i : I) : Prop :=
  ∀ {n : ℕ} (x : A.X n) (f : A.X n → ZMod p),
    A.Here a x (scan i fun w => f (A.atPoint a x w))

theorem Here.scanned {i : I} {f : List I → ZMod p} (hf : A.Here a x f)
    (h : A.LocalScans a p i) : A.Here a x (scan i f) := by
  induction hf with
  | read y hy b => exact (h y b).up hy
  | add _ _ b d => rw [scan_add]; exact b.add d
  | neg _ b => rw [scan_neg]; exact b.neg

theorem local_recover {i : I} (f : A.X n → ZMod p) (s t : Signature A a p n)
    (h : ∀ j x, s.value [j] x - t.value [j] x = if i = j then f x else 0)
    (x : A.X n) (hs : A.Here a x (fun w => s.value w x))
    (ht : A.Here a x (fun w => t.value w x)) :
    A.Here a x (scan i fun w => f (A.atPoint a x w)) := by
  have g : (fun w => s.value w x) - (fun w => t.value w x) =
      scan i (fun w => f (A.atPoint a x w)) := by
    funext w
    simp only [Pi.sub_apply]
    induction w with
    | nil => simp [s.start, t.start, scan]
    | cons j w ih =>
      rw [s.step, t.step, add_sub_add_comm, h, ih, scan]
  rw [← g]
  exact hs.sub ht

end Odometer.Frame

#print axioms Odometer.Frame.Above.refl
#print axioms Odometer.Frame.Above.trans
#print axioms Odometer.Frame.Here.known
#print axioms Odometer.Frame.Here.up
#print axioms Odometer.Frame.Here.const
#print axioms Odometer.Frame.Here.sub
#print axioms Odometer.Frame.Here.sum
#print axioms Odometer.Frame.Here.times
#print axioms Odometer.Frame.Here.scanned
#print axioms Odometer.Frame.local_recover
