import SectionLaw
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Basic

/-!
Exact uniformity for maps of finite sample spaces. The transport criterion is
closed under composition. It avoids any assertion about the joint law on
distinct orbits, which can fail already at the first level.
-/
namespace Pair.Laws

variable {A B C : Type*}

def balanced (f : A → B) : Prop :=
  ∀ e : Equiv.Perm B, ∃ d : Equiv.Perm A, ∀ x, f (d x) = e (f x)

theorem compose {f : A → B} {g : B → C} (hf : balanced f) (hg : balanced g) :
    balanced (fun x => g (f x)) := by
  intro e
  obtain ⟨d,hd⟩ := hg e
  obtain ⟨k,hk⟩ := hf d
  exact ⟨k, fun x => by dsimp only; rw [hk,hd]⟩

theorem of_bijection {f : A → B} (h : Function.Bijective f) : balanced f := by
  let k := Equiv.ofBijective f h
  intro e
  refine ⟨(k.trans e).trans k.symm,fun x => ?_⟩
  exact k.apply_symm_apply _

theorem fibers {f : A → B} (h : balanced f) (b c : B) :
    Nat.card {x // f x = b} = Nat.card {x // f x = c} := by
  classical
  obtain ⟨d,hd⟩ := h (Equiv.swap b c)
  have forwards (x : A) : f x = b ↔ f (d x) = c := by
    rw [hd]
    constructor
    · intro eq; rw [eq,Equiv.swap_apply_left]
    · intro eq
      apply (Equiv.swap b c).injective
      rw [eq,Equiv.swap_apply_left]
  let e : {x // f x = b} ≃ {x // f x = c} :=
    { toFun := fun x => ⟨d x,(forwards _).mp x.property⟩
      invFun := fun y => ⟨d.symm y, (forwards _).mpr (by rw [d.apply_symm_apply]; exact y.property)⟩
      left_inv := fun x => Subtype.ext (d.symm_apply_apply _)
      right_inv := fun y => Subtype.ext (d.apply_symm_apply _) }
  exact Nat.card_congr e

variable {V I D : Type*} [Finite V] [Finite D]

/-- At each output one distinguished input is used bijectively. The other
parameters of that bijection may depend on the entire complement. -/
theorem pivots (i : I → V) (hi : Function.Injective i)
    (k : (V → D) → I → Equiv.Perm D)
    (fresh : ∀ a b, (∀ v, v ∉ Set.range i → a v = b v) → k a = k b) :
    balanced (fun a j => k a j (a (i j))) := by
  classical
  let f := fun (a : V → D) j => k a j (a (i j))
  intro e
  let change : (V → D) → (V → D) := fun a v =>
    if h : v ∈ Set.range i then
      (k a h.choose).symm (e (f a) h.choose)
    else a v
  have outside (a : V → D) (v : V) (h : v ∉ Set.range i) :
      change a v = a v := by unfold change; rw [dif_neg h]
  have rule (a : V → D) (j : I) : change a (i j) = (k a j).symm (e (f a) j) := by
    have mem : i j ∈ Set.range i := ⟨j,rfl⟩
    unfold change
    rw [dif_pos mem,hi mem.choose_spec]
  have act (a : V → D) : f (change a) = e (f a) := by
    have h := fresh (change a) a (outside a)
    funext j
    change k (change a) j (change a (i j)) = _
    rw [h,rule,Equiv.apply_symm_apply]
  have injective : Function.Injective change := by
    intro a b eq
    have out (v : V) (h : v ∉ Set.range i) : a v = b v := by rw [← outside a v h,eq,outside b v h]
    have key : f a = f b := e.injective (by rw [← act,← act b,eq])
    funext v
    by_cases hv : v ∈ Set.range i
    · obtain ⟨j,rfl⟩ := hv
      have he : k a j (a (i j)) = k b j (b (i j)) := congrFun key j
      rw [fresh a b out] at he
      exact (k b j).injective he
    · exact out v hv
  exact ⟨Equiv.ofBijective change ⟨injective,Finite.injective_iff_surjective.mp injective⟩,act⟩

theorem first_label [Group D] (v : V) (rest : (V → D) → D)
    (fresh : ∀ a b, (∀ u, u ≠ v → a u = b u) → rest a = rest b) :
    balanced (fun a => a v * rest a) := by
  have h := pivots (fun _ : Unit => v) (fun _ _ _ => Subsingleton.elim _ _)
    (fun a _ => Equiv.mulRight (rest a)) (by
      intro a b he
      have r := fresh a b (fun u ne => he u (by
        rintro ⟨_,k⟩
        exact ne k.symm))
      dsimp only
      rw [r])
  have hb : Function.Bijective (fun f : Unit → D => f ()) :=
    ⟨fun _ _ he => funext fun _ => he,fun y => ⟨fun _ => y,rfl⟩⟩
  exact compose h (of_bijection hb)

open Pair.Sections Pair.Substitution
theorem return_law [Group D] [Finite I] {T : Type*} [Group T] [Finite T]
    [MulAction T I] {p : ℕ} [Fact p.Prime] (hd : IsPGroup p D) (ht : IsPGroup p T)
    {α : Type*} (labels : α → I → D) (law : balanced labels)
    (l : List (Wr D T I)) (c : Wr D T I) (unit : ¬p ∣ l.length) (t : T)
    (i : I) (rest : (I → D) → D)
    (fresh : ∀ a b, (∀ j, j ≠ i → a j = b j) → rest a = rest b) :
    let out := fun x => (word (Wr.mk (labels x) t) l * c).label
    balanced (fun x => out x i * rest (out x)) :=
  compose (compose law (of_bijection (section_permutation hd ht l c unit t)))
    (first_label i rest fresh)

#print axioms compose
#print axioms of_bijection
#print axioms fibers
#print axioms pivots
#print axioms first_label
#print axioms return_law
end Pair.Laws
