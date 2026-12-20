import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The incidence rank for any transitive orbit of the positive words.
Loops and repeated edges are allowed. -/
namespace WreathRank
open Module
variable (K : Type*) [Field K] {I X : Type*} [Fintype I] [Fintype X]
variable [DecidableEq I] [DecidableEq X]
variable (g : I → Equiv.Perm X)

def boundary : (I → X → K) →ₗ[K] (X → K) where
  toFun f x := ∑ i, (f i (g i x) - f i x)
  map_add' f h := by
    ext x
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by abel
  map_smul' c f := by
    ext x
    simp [Finset.mul_sum, mul_sub]

omit [Fintype X] in
theorem unit_edge (i : I) (x : X) :
    boundary K g (Pi.single i (Pi.single x 1)) =
      Pi.single ((g i)⁻¹ x) 1 - Pi.single x 1 := by
  ext y
  simp only [boundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply]
  rw [Finset.sum_eq_single i]
  · simp [Pi.single_apply, Equiv.Perm.eq_inv_iff_eq]
  · intro j _ e
    simp [Pi.single_apply,e,Ne.symm e]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

def spike (x : X) : K →ₗ[K] (X → K) := LinearMap.id.smulRight (Pi.single x 1)

variable (x : X) (trans : ∀ y, ∃ w : List I, w.foldr (fun i u => (g i)⁻¹ u) x = y)

include trans in
theorem spanning : LinearMap.range (boundary K g) ⊔ LinearMap.range (spike K x) = ⊤ := by
  let V := LinearMap.range (boundary K g) ⊔ LinearMap.range (spike K x)
  have step (y : X) : Pi.single y (1 : K) ∈ V := by
    obtain ⟨w,rfl⟩ := trans y
    induction w with
    | nil =>
      apply (le_sup_right : LinearMap.range (spike K x) ≤ V)
      exact ⟨1, by simp [spike]⟩
    | cons i w ih =>
      let z := w.foldr (fun j u => (g j)⁻¹ u) x
      have h : Pi.single ((g i)⁻¹ z) (1 : K) - Pi.single z 1 ∈ V := by
        apply (le_sup_left : LinearMap.range (boundary K g) ≤ V)
        exact ⟨_,unit_edge K g i z⟩
      exact (V.sub_mem_iff_left ih).mp h
  apply top_unique
  intro f _
  have e : f = ∑ y, f y • (Pi.single y (1 : K) : X → K) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  exact V.sum_mem fun y _ => V.smul_mem (f y) (step y)

include trans in
theorem cycle_bound (l : ℕ) (hk : Fintype.card I = l + 1) :
    finrank K (LinearMap.ker (boundary K g)) ≤ l * Fintype.card X + 1 := by
  have h := Submodule.finrank_add_le_finrank_add_finrank
    (LinearMap.range (boundary K g)) (LinearMap.range (spike K x))
  rw [spanning K g x trans, finrank_top, finrank_pi] at h
  have q := (spike K x).finrank_range_le
  rw [Module.finrank_self] at q
  have b := (boundary K g).finrank_range_add_finrank_ker
  rw [Module.finrank_pi_fintype] at b
  simp only [Module.finrank_pi, Finset.sum_const, Finset.card_univ, smul_eq_mul, hk,
    add_mul, one_mul] at b
  omega

end WreathRank

#print axioms WreathRank.unit_edge
#print axioms WreathRank.spanning
#print axioms WreathRank.cycle_bound
