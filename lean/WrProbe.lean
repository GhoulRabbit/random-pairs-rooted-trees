import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A rank bound for mixed differences over two coefficient spaces.
No symmetry or characteristic assumption enters the estimate. -/
namespace WreathRank
open Module
variable {G Y P : Type*} {K : Type*} [Field K]

def restrictRows (K : Type*) [Field K] (i : P → G) :
    (G → K) →ₗ[K] (P → K) where
  toFun row p := row (i p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def scan {D : Submodule K (G → K)} (A : P → D) :
    Dual K D →ₗ[K] (P → K) where
  toFun d p := d (A p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sample (D : Submodule K (G → K)) (x base : G) : Dual K D where
  toFun v := v.val x - v.val base
  map_add' u v := by simp; abel
  map_smul' c v := by simp [mul_sub]

theorem probe_bound [Finite G] (i : P → G) (y : Y → G) (base : G)
    (W D : Submodule K (G → K)) (A : P → D) (F : Y → G → K)
    (rows : ∀ x, F x ∈ W)
    (cols : ∀ x p, F x (i p) = (A p).val (y x) - (A p).val base) :
    finrank K (Submodule.span K (Set.range F)) ≤
      finrank K D + finrank K ↥(W ⊓ LinearMap.ker (restrictRows K i)) := by
  let U := Submodule.span K (Set.range F)
  let L := restrictRows K i
  let f := L.comp U.subtype
  have hw : U ≤ W := by
    unfold U
    rw [Submodule.span_le]
    rintro _ ⟨x,rfl⟩
    exact rows x
  have h : U ≤ (LinearMap.range (scan A)).comap L := by
    unfold U
    rw [Submodule.span_le]
    rintro _ ⟨x,rfl⟩
    exact ⟨sample D (y x) base,funext fun p => (cols x p).symm⟩
  have inc : LinearMap.range f ≤ LinearMap.range (scan A) := by
    rintro _ ⟨x,rfl⟩
    exact h x.property
  have hr : finrank K (LinearMap.range f) ≤ finrank K D := by
    have fr := (scan A).finrank_range_le
    rw [Subspace.dual_finrank_eq] at fr
    exact (Submodule.finrank_mono inc).trans fr
  let C := W ⊓ LinearMap.ker L
  let g := (U.subtype.comp (LinearMap.ker f).subtype).codRestrict C
    (fun u => ⟨hw u.val.property, u.property⟩)
  have hg : Function.Injective g :=
    fun _ _ eq => Subtype.ext (Subtype.ext (congrArg (fun v : C => v.val) eq))
  have hk := LinearMap.finrank_le_finrank_of_injective hg
  have H := f.finrank_range_add_finrank_ker
  change finrank K U ≤ finrank K D + finrank K C
  rw [← H]
  exact Nat.add_le_add hr hk

end WreathRank

#print axioms WreathRank.probe_bound
