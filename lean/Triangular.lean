import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
An ordered product estimate. The letters at two different points of
one block may be arbitrarily coupled. No normality condition is used.
-/
namespace Pair.Triangular

variable {G M : Type*} [Group G] [Group M]
abbrev central (a : G) := {x : G // x * a = a * x}

theorem count_by_commutator [Finite G] (C D : Subgroup G) (a : G)
    (into : ∀ x ∈ C, x * a * x⁻¹ * a⁻¹ ∈ D) :
    Nat.card C ≤ Nat.card D * Nat.card (central a) := by
  classical
  let f : C → D := fun x => ⟨x.val * a * x.val⁻¹ * a⁻¹, into x x.property⟩
  let r : D → C := Function.invFun f
  have e (x : C) : f (r (f x)) = f x := Function.invFun_eq ⟨x, rfl⟩
  have key (x : C) : (r (f x)).val⁻¹ * x.val * a = a * ((r (f x)).val⁻¹ * x.val) := by
    have h : (r (f x)).val * a * (r (f x)).val⁻¹ * a⁻¹ = x.val * a * x.val⁻¹ * a⁻¹ :=
      congrArg Subtype.val (e x)
    have h' := mul_right_cancel h
    calc
      _ = (r (f x)).val⁻¹ * (x.val * a * x.val⁻¹) * x.val := by group
      _ = _ := by rw [← h']; group
  let j : C → D × central a := fun x => (f x, ⟨_,key x⟩)
  have inj : Function.Injective j := by
    intro x y he
    obtain ⟨eq, eq'⟩ := Prod.mk.inj he
    have eq'' : (r (f x)).val⁻¹ * x.val = (r (f y)).val⁻¹ * y.val := congrArg Subtype.val eq'
    rw [eq] at eq''
    exact Subtype.ext (mul_left_cancel eq'')
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective j inj

theorem one_point (K : Subgroup M) (f : M →* G) :
    (f.ker ⊓ K).index = Nat.card (K.map f) * K.index := by
  rw [← Subgroup.relindex_mul_index (show f.ker ⊓ K ≤ K from inf_le_right), Subgroup.inf_relindex_right,
    Subgroup.relindex_ker]

variable {I B : Type*} [LinearOrder I] [Fintype B] [DecidableEq B]
    (f : I → M →* G) (b : I → B)

omit [LinearOrder I] in
def fix (s : Finset I) : Subgroup M where
  carrier := {x | ∀ i ∈ s, f i x = 1}
  one_mem' i _ := map_one _
  mul_mem' {x y} hx hy i hi := by rw [map_mul, hx i hi, hy i hi, one_mul]
  inv_mem' {x} hx i hi := by rw [map_inv, hx i hi, inv_one]

theorem add_point (i : I) (s : Finset I) :
    (fix f (insert i s)).index =
      Nat.card ((fix f s).map (f i)) * (fix f s).index := by
  have e : fix f (insert i s) = (f i).ker ⊓ fix f s := by
    ext g
    change (∀ j ∈ insert i s, f j g = 1) ↔ f i g = 1 ∧ (∀ j ∈ s, f j g = 1)
    simp
  rw [e, one_point]

omit [LinearOrder I] [Fintype B] in
def block (s : Finset I) (a : B) : Subgroup M := fix f (s.filter fun i => b i = a)

theorem add_block (i : I) (s : Finset I) :
    (∏ a : B, (block f b (insert i s) a).index) =
      Nat.card ((block f b s (b i)).map (f i)) * ∏ a : B, (block f b s a).index := by
  let C := Nat.card ((block f b s (b i)).map (f i))
  have e (a : B) : (block f b (insert i s) a).index =
      (if a = b i then C else 1) * (block f b s a).index := by
    by_cases h : a = b i
    · subst a
      simp only [block, Finset.filter_insert, if_true, add_point]
      rfl
    · simp [block, Finset.filter_insert, h, Ne.symm h]
  simp_rw [e]
  rw [Finset.prod_mul_distrib]
  simp [C, Finset.prod_ite_eq']

omit [Fintype B] in
theorem step [Finite G] (t : I → M)
    (quiet : ∀ i j, i < j → b j ≠ b i → f j (t i) = 1)
    (i : I) (s : Finset I) (later : ∀ j ∈ s, i < j) :
    Nat.card ((block f b s (b i)).map (f i)) ≤
      Nat.card ((fix f s).map (f i)) * Nat.card (central (f i (t i))) := by
  apply count_by_commutator
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨x * t i * x⁻¹ * (t i)⁻¹, ?_, by simp only [map_mul, map_inv]⟩
  intro j hj
  by_cases h : b j = b i
  · have he : f j x = 1 := hx j (Finset.mem_filter.mpr ⟨hj,h⟩)
    simp [he]
  · simp [quiet i j (later j hj) h]

/-- For a faithful joint image the first factor on the right is the order
of the acting group. The statement works for arbitrary common kernels. -/
theorem block_bound [Finite G] (t : I → M)
    (quiet : ∀ i j, i < j → b j ≠ b i → f j (t i) = 1)
    (s : Finset I) :
    (∏ a : B, (block f b s a).index) ≤
      (fix f s).index * ∏ i ∈ s, Nat.card (central (f i (t i))) := by
  induction s using Finset.induction_on_min with
  | h0 =>
    have e : fix f ∅ = ⊤ := by ext g; change (∀ i ∈ (∅ : Finset I), f i g = 1) ↔ True; simp
    simp [block,e]
  | @step i s later ih =>
    have ni : i ∉ s := fun h => lt_irrefl i (later i h)
    rw [add_block, add_point, Finset.prod_insert ni]
    exact (Nat.mul_le_mul (step f b t quiet i s later) ih).trans_eq (by ring)

#print axioms count_by_commutator
#print axioms one_point
#print axioms add_point
#print axioms add_block
#print axioms step
#print axioms block_bound
end Pair.Triangular
