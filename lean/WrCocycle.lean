import WrDerivative

/-! A functional annihilating the relation derivatives determines
a cocycle on the top group with values in the dual of the image algebra. -/
namespace WreathRank
open WeakBranch Module
variable {K R G I : Type*} [Field K] [Ring R] [Algebra K R] [Group G]
variable [DecidableEq I] (ρ : G →* R) (a : I → G)

def cocycles (K : Type*) [Field K] [Algebra K R] : Submodule K (G → Dual K R) where
  carrier := {z | ∀ g h r, z (g*h) r = z g r + z h (r * ρ g)}
  zero_mem' := by intro g h r; simp
  add_mem' := by
    intro u v hu hv g h r
    simp only [Pi.add_apply, LinearMap.add_apply, hu g h, hv g h]
    abel
  smul_mem' := by
    intro c u hu g h r
    simp only [Pi.smul_apply, LinearMap.smul_apply, hu g h, smul_add]

theorem same (full : Function.Surjective (ev a)) (sp : Submodule.span K (Set.range ρ) = ⊤)
    (θ : (rel ρ a K).dualAnnihilator) (u v : List I) (e : ev a u = ev a v) (r : R) :
    θ.val (translated K (derivative ρ a u) r) = θ.val (translated K (derivative ρ a v) r) := by
  have d := ((rel ρ a K).mem_dualAnnihilator θ.val).mp θ.property _
    (all_differences ρ a full sp u v e r)
  have h : translated K (derivative ρ a u - derivative ρ a v) r =
      translated K (derivative ρ a u) r - translated K (derivative ρ a v) r := by
    ext i
    simp [translated,mul_sub]
  rw [h, map_sub, sub_eq_zero] at d
  exact d

variable (s : G → List I) (hs : ∀ g, ev a (s g) = g)

def encode (K : Type*) [Field K] [Algebra K R] :
    (rel ρ a K).dualAnnihilator →ₗ[K] (G → Dual K R) where
  toFun θ g := θ.val.comp (translated K (derivative ρ a (s g)))
  map_add' f g := by ext; rfl
  map_smul' c f := by ext; rfl

include hs in
theorem encoded (sp : Submodule.span K (Set.range ρ) = ⊤)
    (θ : (rel ρ a K).dualAnnihilator) : encode ρ a s K θ ∈ cocycles ρ K := by
  intro g h r
  change θ.val (translated K (derivative ρ a (s (g*h))) r) =
    θ.val (translated K (derivative ρ a (s g)) r) +
    θ.val (translated K (derivative ρ a (s h)) (r * ρ g))
  have full : Function.Surjective (ev a) := fun x => ⟨s x, hs x⟩
  rw [same ρ a full sp θ _ (s g ++ s h) (by rw [hs,ev_append,hs,hs]), ← map_add]
  congr 1
  ext i
  simp only [translated,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,join,hs,mul_add,mul_assoc]

include hs in
theorem at_letter (sp : Submodule.span K (Set.range ρ) = ⊤)
    (θ : (rel ρ a K).dualAnnihilator) (i : I) (r : R) :
    encode ρ a s K θ (a i) r = θ.val (Pi.single i r) := by
  have full : Function.Surjective (ev a) := fun x => ⟨s x, hs x⟩
  change θ.val (translated K (derivative ρ a (s (a i))) r) = _
  rw [same ρ a full sp θ _ [i] (by simp [hs,ev])]
  congr 1
  ext j
  by_cases e : i = j
  · subst j
    simp [translated,derivative]
  · simp [translated,derivative,e,Ne.symm e]

variable [Fintype I]
include hs in
theorem faithful (sp : Submodule.span K (Set.range ρ) = ⊤) :
    Function.Injective (encode ρ a s K) := by
  intro θ ψ eq
  have h (i : I) (r : R) : θ.val (Pi.single i r) = ψ.val (Pi.single i r) := by
    rw [← at_letter ρ a s hs sp, ← at_letter ρ a s hs sp, eq]
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  have expand : v = ∑ i, Pi.single i (v i) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [expand, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => h i _

variable [Finite G] [FiniteDimensional K R]
include hs in
theorem dimension (sp : Submodule.span K (Set.range ρ) = ⊤) :
    Fintype.card I * finrank K R ≤ finrank K (rel ρ a K) + finrank K (cocycles ρ K) := by
  let f := (encode ρ a s K).codRestrict (cocycles ρ K) (encoded ρ a s hs sp)
  have inj : Function.Injective f := fun _ _ e =>
    faithful ρ a s hs sp (congrArg Subtype.val e)
  have d := Subspace.finrank_add_finrank_dualAnnihilator_eq (rel ρ a K)
  rw [Module.finrank_pi_fintype] at d
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at d
  rw [← d]
  exact Nat.add_le_add_left (LinearMap.finrank_le_finrank_of_injective inj) _

end WreathRank

#print axioms WreathRank.same
#print axioms WreathRank.encoded
#print axioms WreathRank.at_letter
#print axioms WreathRank.faithful
#print axioms WreathRank.dimension
