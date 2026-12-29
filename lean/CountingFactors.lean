import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Group
import Mathlib.Algebra.Group.Pi.Basic

/-! An epimorphism to a small group cannot retain nonabelian images
of every factor of a direct product. -/
namespace Forest
open scoped commutatorElement


variable {I G H : Type*} [DecidableEq I] [Group G] [Group H]

theorem one_bracket (x : I → G) (i : I) (z : G) :
    ⁅x, (Pi.mulSingle i z : I → G)⁆ = (Pi.mulSingle i ⁅x i,z⁆ : I → G) := by
  ext j
  by_cases h : j = i
  · subst j
    simp [commutatorElement_def]
  · simp [commutatorElement_def,Pi.mulSingle_eq_of_ne h]

theorem distinct_choices (f : (I → G) →* H) (x z : I → G)
    (h : ∀ i, f (Pi.mulSingle i ⁅x i,z i⁆) ≠ 1) :
    Function.Injective (fun e : I → Bool => f (fun i => if e i then x i else 1)) := by
  intro e g he
  funext i
  have a := congrArg (fun b => ⁅b,f (Pi.mulSingle i (z i))⁆) he
  dsimp only at a
  rw [← map_commutatorElement,← map_commutatorElement,one_bracket,one_bracket] at a
  have b := h i
  cases he' : e i <;> cases hg' : g i <;> simp [he',hg',b] at a ⊢
  exact b a.symm

theorem product_lower [Finite I] [Finite H] (f : (I → G) →* H)
    (h : ∀ i : I, ∃ x z : G, f (Pi.mulSingle i ⁅x,z⁆) ≠ 1) :
    2 ^ Nat.card I ≤ Nat.card H := by
  choose x z hx using h
  have e := Nat.card_le_card_of_injective _ (distinct_choices f x z hx)
  simpa [Nat.card_fun, show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card]] using e

theorem commute_if_small [Finite I] [Finite H] (f : (I → G) →* H)
    (trans : ∀ i j : I, ∃ t : H, ∀ x : G, ∃ y : G,
      f (Pi.mulSingle i x) = t * f (Pi.mulSingle j y) * t⁻¹)
    (small : Nat.card H < 2 ^ Nat.card I) (i : I) (x z : G) :
    f (Pi.mulSingle i ⁅x,z⁆) = 1 := by
  by_contra bad
  apply (not_le.mpr small)
  apply product_lower f
  intro j
  obtain ⟨t,ht⟩ := trans i j
  obtain ⟨u,hu⟩ := ht x
  obtain ⟨v,hv⟩ := ht z
  refine ⟨u,v,fun same => bad ?_⟩
  have single (k : I) (a b : G) :
      f (Pi.mulSingle k ⁅a,b⁆) = ⁅f (Pi.mulSingle k a), f (Pi.mulSingle k b)⁆ := by
    rw [← map_commutatorElement,one_bracket,Pi.mulSingle_eq_same]
  rw [single] at same ⊢
  rw [hu,hv]
  calc
    _ = t * ⁅f (Pi.mulSingle j u),f (Pi.mulSingle j v)⁆ * t⁻¹ := by
      simp only [commutatorElement_def]
      group
    _ = 1 := by rw [same,mul_one,mul_inv_cancel]

theorem abelian_factor_image [Finite I] [Finite H] (f : (I → G) →* H)
    (trans : ∀ i j : I, ∃ t : H, ∀ x : G, ∃ y : G,
      f (Pi.mulSingle i x) = t * f (Pi.mulSingle j y) * t⁻¹)
    (small : Nat.card H < 2 ^ Nat.card I) (x z : I → G) :
    ⁅f x, f z⁆ = 1 := by
  classical
  let := Fintype.ofFinite I
  have hold : ∀ s : Finset I, ∀ b : I → G, (∀ i, i ∉ s → b i = 1) → ⁅f x, f b⁆ = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro b hb
      have e : b = 1 := funext fun i => hb i (by simp)
      rw [e,map_one];simp [commutatorElement_def]
    | @insert i s _ ih =>
      intro b hb
      let c : I → G := fun j => if j = i then 1 else b j
      have hc : ⁅f x, f c⁆ = 1 := by
        refine ih c (fun j hj => ?_)
        by_cases h : j = i
        · simp [c,h]
        · simp [c,h,hb j (by simpa [h] using hj)]
      have e : b = (Pi.mulSingle i (b i) : I → G) * c := by
        funext j
        by_cases h : j = i
        · subst j; simp [c]
        · simp [c,h]
      have t : ⁅f x, f (Pi.mulSingle i (b i))⁆ = 1 := by
        rw [← map_commutatorElement,one_bracket,commute_if_small f trans small]
      rw [e,map_mul]
      exact commutatorElement_eq_one_iff_mul_comm.mpr
        ((Commute.mul_right (commutatorElement_eq_one_iff_mul_comm.mp t)
          (commutatorElement_eq_one_iff_mul_comm.mp hc)).eq)
  exact hold Finset.univ z (by simp)
end Forest

#print axioms Forest.one_bracket
#print axioms Forest.distinct_choices
#print axioms Forest.product_lower
#print axioms Forest.commute_if_small
#print axioms Forest.abelian_factor_image
