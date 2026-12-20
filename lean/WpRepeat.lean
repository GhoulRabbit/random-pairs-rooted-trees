import WpProduct
import Mathlib.Data.Fintype.Pigeonhole

/-! The fixed alphabet may consist of a whole compact group. A dense
finite generating tuple is enough to find a recurring array. -/
namespace Odometer.Frame.Portrait
open WeakBranch
universe v
variable {F G J : Type*} [Group F] [Group G]
variable {p : ℕ} {A : Frame.{v} G} (D : Portrait A p)
variable {ι : F →* G}

theorem determined (n m k : ℕ) (e : n + m + 1 ≤ k) {g h : G}
    (eq : A.act k g = A.act k h) : D.total n m g = D.total n m h := by
  funext x
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← D.reads, ← D.reads, A.refines e eq]

variable [TopologicalSpace F] [IsTopologicalGroup F] [TopologicalSpace G]

def agreement (ι : F →* G) (n m l : ℕ) : Subgroup F where
  carrier := {g | D.total n m (ι g) = D.total n l (ι g)}
  one_mem' := by ext x; simp only [map_one, D.unit]
  mul_mem' := by
    intro a b (ha : D.total n m (ι a) = _) (hb : D.total n m (ι b) = _)
    change D.total n m (ι (a*b)) = D.total n l (ι (a*b))
    ext x
    rw [map_mul, D.cocycle, D.cocycle, ha, hb]
  inv_mem' := by
    intro a (ha : D.total n m (ι a) = _)
    change D.total n m (ι a⁻¹) = D.total n l (ι a⁻¹)
    funext x
    have h (j : ℕ) := D.cocycle n j (ι a) (ι a⁻¹) x
    simp only [map_inv, mul_inv_cancel, D.unit] at h
    have e := h m
    rw [ha] at e
    rw [map_inv]
    exact add_left_cancel (e.symm.trans (h l))

omit [IsTopologicalGroup F] in
theorem closed_agreement (hi : Continuous ι) (hc : ∀ n, OpenFibres (A.act n))
    (n m l : ℕ) : IsClosed (D.agreement ι n m l : Set F) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro g hg
  let k := max (n+m+1) (n+l+1)
  refine ⟨_, ?_, (hc k (ι g)).preimage hi, rfl⟩
  intro f hf he
  apply hg
  change D.total n m (ι f) = D.total n l (ι f) at he
  rw [D.determined n m k (le_max_left _ _) hf, D.determined n l k (le_max_right _ _) hf] at he
  exact he

attribute [local instance] Frame.finite
variable [Finite J] [Fact p.Prime]

theorem recur (hi : Continuous ι) (hc : ∀ n, OpenFibres (A.act n))
    (r : J → F) (hr : generated r = ⊤) (n : ℕ) :
    ∃ κ : ℕ ↪ ℕ, ∀ m l g, D.total n (κ m) (ι g) = D.total n (κ l) (ι g) := by
  let b (m : ℕ) (j : J) := D.total n m (ι (r j))
  obtain ⟨c,hc'⟩ := Finite.exists_infinite_fiber b
  let e := Infinite.natEmbedding ↥(b ⁻¹' {c})
  let κ := e.trans (Function.Embedding.subtype _)
  have he (m : ℕ) : b (κ m) = c := (e m).property
  refine ⟨κ, fun m l g => ?_⟩
  have h : generated r ≤ D.agreement ι n (κ m) (κ l) :=
    generated_minimal _ (D.closed_agreement hi hc n _ _) fun j =>
      congrFun ((he m).trans (he l).symm) j
  exact h (show g ∈ generated r by rw [hr]; trivial)

end Odometer.Frame.Portrait

#print axioms Odometer.Frame.Portrait.determined
#print axioms Odometer.Frame.Portrait.closed_agreement
#print axioms Odometer.Frame.Portrait.recur
