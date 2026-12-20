import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A whole space of low rank matrices has few free entries
on a fixed diagonal submatrix. This also holds over finite fields. -/
namespace WreathRank
open Module
variable {K X Y G : Type*} [Field K] [Finite X]

def atPoint (U : Submodule K (X → K)) (x : X) : Dual K U where
  toFun v := v.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coordinate_span (U : Submodule K (X → K)) :
    ⊤ ≤ Submodule.span K (Set.range (atPoint U)) := by
  intro L _
  apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
  intro v h
  have hv : v = 0 := by
    apply Subtype.ext
    funext x
    exact (Submodule.mem_iInf _).mp h x
  simp [hv]

theorem diagonal_bound [Finite G] (U : Submodule K (X → K)) (r : ℕ)
    (rows : X → Y) (cols : X → G)
    (witness : ∀ f : U, ∃ M : Y → G → K,
      (∀ i, M (rows i) (cols i) = f.val i) ∧
      (∀ i j, i ≠ j → M (rows i) (cols j) = 0) ∧
      finrank K (Submodule.span K (Set.range M)) ≤ r) :
    finrank K U ≤ r := by
  classical
  let B := Basis.ofSpan (coordinate_span U)
  letI := FiniteDimensional.fintypeBasisIndex B
  have in_range : ∀ i, B i ∈ Set.range (atPoint U) :=
    fun i => Basis.ofSpan_subset (coordinate_span U) ⟨i,rfl⟩
  choose sel sel_eq using in_range
  have inj : Function.Injective sel := by
    intro i j h
    apply B.injective
    rw [← sel_eq i, ← sel_eq j, h]
  let φ : Dual K (Dual K U) := B.constr K (fun _ => (1 : K))
  let f : U := (Module.evalEquiv K U).symm φ
  have eq : ∀ i, f.val (sel i) = 1 := by
    intro i
    change atPoint U (sel i) ((Module.evalEquiv K U).symm φ) = 1
    rw [sel_eq,Module.apply_evalEquiv_symm_apply]
    exact B.constr_basis K _ _
  obtain ⟨M,diag,off,rank⟩ := witness f
  let L := fun i => M (rows (sel i))
  have independent : LinearIndependent K L := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrFun hg (cols (sel i))
    rw [Finset.sum_apply, Finset.sum_eq_single i] at h
    · simpa [L,diag,eq] using h
    · intro j _ ji
      simp [L,off _ _ (inj.ne ji)]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have inc : Submodule.span K (Set.range L) ≤ Submodule.span K (Set.range M) :=
    Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨rows (sel i),rfl⟩)
  have h := (Submodule.finrank_mono inc).trans rank
  rw [finrank_span_eq_card independent, ← Module.finrank_eq_card_basis B,
    Subspace.dual_finrank_eq] at h
  exact h
end WreathRank

#print axioms WreathRank.coordinate_span
#print axioms WreathRank.diagonal_bound
