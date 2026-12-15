import Uniform
import ShortShifts

/-! Conditional uniformity of one prescribed return.
The exponent of the private letter is a unit modulo p. A least-power
hypothesis implies that all its labels on one component come from
disjoint paths. No joint assertion for different components is used.
-/
namespace Pair.Foreign
open Pair.Laws Pair.Sections Pair.Substitution Pair.Shifts

variable {V I D : Type*} [Group D]

def pathProduct (y : V → V) (f : V → D) : ℕ → V → D
  | 0, _ => 1
  | n+1, v => f v * pathProduct y f n (y v)

theorem path_eq {y : V → V} {f g : V → D} {n : ℕ} {v : V}
    (h : ∀ i < n, f (y^[i] v) = g (y^[i] v)) :
    pathProduct y f n v = pathProduct y g n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [pathProduct,pathProduct]
    have e : f v = g v := h 0 n.succ_pos
    rw [e,ih (v := y v) (fun i hi => by
      simpa only [Function.iterate_succ_apply] using h (i+1) (Nat.succ_lt_succ hi))]

variable [Finite D] [Finite V] {p m : ℕ} {R : V → V → Prop} {S : Set V}
    {y : V → V} (u : I → V)

theorem path_law (hp : 1 < p) (minq : clean R y S p m)
    (hy : Function.Injective y) (inj : Function.Injective u) (inside : ∀ i, u i ∈ S)
    (connected : ∀ i j, ∃ k, Walk R y (p^m) (u i) (u j) k) :
    balanced (fun (f : V → D) i => pathProduct y f (p^m) (u i)) := by
  have pos : 0 < p^m := Nat.pow_pos (by omega)
  obtain ⟨n,eq⟩ : ∃ n, p^m = n+1 := ⟨p^m-1,by omega⟩
  let rest := fun (f : V → D) i => pathProduct y f n (y (u i))
  have fr (f g : V → D) (agree : ∀ w, w ∉ Set.range u → f w = g w) :
      rest f = rest g := by
    funext i
    apply path_eq
    intro j hj
    apply agree
    rintro ⟨k,hk⟩
    obtain ⟨l,hl⟩ := connected k i
    have step : y^[0] (u k) = y^[j+1] (u i) := by
      rw [Function.iterate_succ_apply]
      exact hk
    have dd := Pair.Shifts.disjoint hp minq hy (inside k) (inside i) hl pos (by omega) step
    omega
  rw [eq]
  exact pivots u inj (fun f i => Equiv.mulRight (rest f i))
    (fun f g h => by dsimp only; rw [fr f g h])

variable [Finite I] [Fact p.Prime] {T : Type*} [Group T] [Finite T] [MulAction T I]

/-- The top permutation of the unit word is fixed. On a cycle of length
d+1 starting at j, the last d entries are different from the initial entry.
This theorem calculates the law of their ordered product with that entry.
-/
theorem uniform_return (minq : clean R y S p m)
    (hy : Function.Injective y) (inj : Function.Injective u) (inside : ∀ i, u i ∈ S)
    (connected : ∀ i j, ∃ k, Walk R y (p^m) (u i) (u j) k)
    (hd : IsPGroup p D) (ht : IsPGroup p T)
    (l : List (Wr D T I)) (c : Wr D T I) (unit : ¬p ∣ l.length) (t : T)
    (z : I → I) (j : I) (d : ℕ) (first : ∀ i < d, z^[i+1] j ≠ j) :
    let input := fun (f : V → D) i => pathProduct y f (p^m) (u i)
    let out := fun f => (word (Wr.mk (input f) t) l * c).label
    balanced (fun f => pathProduct z (out f) (d+1) j) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have h := path_law (D := D) u hp minq hy inj inside connected
  exact return_law hd ht _ h l c unit t j (fun a => pathProduct z a d (z j)) (by
    intro a b agree
    apply path_eq
    intro i hi
    apply agree
    simpa only [Function.iterate_succ_apply] using first i hi)

omit [Finite D] [Finite I] [Finite T] in
theorem power_label (w : Wr D T I) (r : ℕ) (j : I) :
    (w^r).label j = pathProduct (fun i => w.top⁻¹ • i) w.label r j := by
  induction r generalizing j with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',pathProduct]
    exact congrArg (w.label j * ·) (ih _)

omit [Finite D] [Finite I] [Finite T] in
theorem fixed_action (b : I → D) (l : List (Wr D T I)) (c : Wr D T I) (t : T) :
    (word (Wr.mk b t) l * c).top = word t (l.map topHom) * c.top := by
  change topHom (word (Wr.mk b t) l * c) = _
  rw [map_mul,project]
  rfl

/-- Section of the actual power of the wreath product element,
at a point whose first return at the top is at step d+1. -/
theorem return_section (minq : clean R y S p m)
    (hy : Function.Injective y) (inj : Function.Injective u) (inside : ∀ i, u i ∈ S)
    (connected : ∀ i j, ∃ k, Walk R y (p^m) (u i) (u j) k)
    (hd : IsPGroup p D) (ht : IsPGroup p T)
    (l : List (Wr D T I)) (c : Wr D T I) (unit : ¬p ∣ l.length) (t : T)
    (j : I) (d : ℕ)
    (first : ∀ a < d, (fun i : I => (word t (l.map topHom) * c.top)⁻¹ • i)^[a+1] j ≠ j) :
    let input := fun (f : V → D) i => pathProduct y f (p^m) (u i)
    balanced (fun f => ((word (Wr.mk (input f) t) l * c)^(d+1)).label j) := by
  dsimp only
  simp_rw [power_label,fixed_action]
  exact uniform_return u minq hy inj inside connected hd ht l c unit t _ j d first

#print axioms power_label
#print axioms fixed_action
#print axioms return_section
#print axioms path_eq
#print axioms path_law
#print axioms uniform_return
end Pair.Foreign
