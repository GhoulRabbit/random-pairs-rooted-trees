import Substitution
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.GroupAction.Basic

/-! A finite wreath product in the right-action convention. The top group
acts by its inverse left action. Sections of a unit word give a genuine
permutation of the vector of independent input labels at a fixed top. -/
namespace Pair.Sections

universe u v w
structure Wr (D : Type u) (T : Type v) (I : Type w) where
  label : I → D
  top : T

variable {D T I : Type*} [Group D] [Group T] [MulAction T I]

omit [Group D] [Group T] [MulAction T I] in
@[ext]
theorem Wr.ext {a b : Wr D T I} (he : a.label = b.label) (ht : a.top = b.top) : a = b := by
  cases a; cases b; simp_all

instance : Group (Wr D T I) where
  one := ⟨fun _ => 1,1⟩
  mul a b := ⟨fun i => a.label i * b.label (a.top⁻¹ • i), a.top*b.top⟩
  inv a := ⟨fun i => (a.label (a.top • i))⁻¹,a.top⁻¹⟩
  mul_assoc a b c := by
    apply Wr.ext
    · funext i
      change a.label i * b.label (a.top⁻¹ • i) * c.label ((a.top*b.top)⁻¹ • i) = _
      simp only [mul_inv_rev,mul_smul,mul_assoc]
      rfl
    · exact mul_assoc a.top b.top c.top
  one_mul a := by
    apply Wr.ext
    · funext i
      change 1 * a.label ((1 : T)⁻¹ • i) = a.label i
      simp
    · exact one_mul a.top
  mul_one a := by
    apply Wr.ext
    · funext i
      exact mul_one (a.label i)
    · exact mul_one a.top
  inv_mul_cancel a := by
    apply Wr.ext
    · funext i
      change (a.label (a.top • i))⁻¹ * a.label (a.top⁻¹⁻¹ • i) = 1
      simp
    · exact inv_mul_cancel a.top

def topHom : Wr D T I →* T where
  toFun := Wr.top
  map_one' := rfl
  map_mul' _ _ := rfl

def store : Wr D T I ≃ (I → D) × T where
  toFun z := (z.label,z.top)
  invFun z := ⟨z.1,z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Finite T] [Finite I] [Finite D] {p : ℕ} [Fact p.Prime]
instance : Finite (Wr D T I) := Finite.of_equiv _ store.symm

theorem wreath_pgroup (hd : IsPGroup p D) (ht : IsPGroup p T) :
    IsPGroup p (Wr D T I) := by
  obtain ⟨d,dh⟩ := IsPGroup.iff_card.mp hd
  obtain ⟨t,th⟩ := IsPGroup.iff_card.mp ht
  apply IsPGroup.of_card (n := d * Nat.card I + t)
  rw [Nat.card_congr (store (D := D) (T := T) (I := I)), Nat.card_prod, Nat.card_fun,
    dh,th,pow_add,pow_mul]

open Pair.Substitution

theorem section_permutation (hd : IsPGroup p D) (ht : IsPGroup p T)
    (l : List (Wr D T I)) (c : Wr D T I) (unit : ¬p ∣ l.length) (t : T) :
    Function.Bijective (fun f : I → D => (word (Wr.mk f t) l * c).label) := by
  have injective : Function.Injective (fun f : I → D => (word (Wr.mk f t) l * c).label) := by
    intro x y eq
    have eq' : word (Wr.mk x t) l * c = word (Wr.mk y t) l * c := by
      apply Wr.ext eq
      change topHom (word (Wr.mk x t) l * c) = topHom (word (Wr.mk y t) l * c)
      rw [map_mul, map_mul, project, project]
      rfl
    exact congrArg Wr.label
      ((permutation (wreath_pgroup hd ht) l c unit).injective eq')
  exact ⟨injective,Finite.injective_iff_surjective.mp injective⟩

#print axioms Wr.ext
#print axioms wreath_pgroup
#print axioms section_permutation
end Pair.Sections
