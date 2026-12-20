import WrCocycle

/-! The inverse to the cocycle map gives an exact dimension identity. -/
namespace WreathRank
open WeakBranch Module
variable {K R G I : Type*} [Field K] [Ring R] [Algebra K R] [Group G]
variable [DecidableEq I] [Fintype I] (ρ : G →* R) (a : I → G)

def pairing (z : cocycles ρ K) : Dual K (I → R) where
  toFun v := ∑ i, z.val (a i) (v i)
  map_add' v u := by simp [Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.mul_sum]

theorem zero_at_one (z : cocycles ρ K) (r : R) : z.val 1 r = 0 := by
  have h := z.property 1 1 r
  simpa using h.symm

theorem read_cocycle (z : cocycles ρ K) (w : List I) (r : R) :
    pairing ρ a z (translated K (derivative ρ a w) r) = z.val (ev a w) r := by
  induction w generalizing r with
  | nil => simp [derivative, translated, pairing, ev, zero_at_one]
  | cons i w ih =>
    rw [ev,z.property (a i) (ev a w) r, ← ih (r * ρ (a i))]
    simp only [pairing,translated,derivative,LinearMap.coe_mk,AddHom.coe_mk,mul_add,
      map_add,Finset.sum_add_distrib,mul_assoc]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim

theorem annihilates (z : cocycles ρ K) :
    pairing ρ a z ∈ (rel ρ a K).dualAnnihilator := by
  rw [Submodule.mem_dualAnnihilator]
  have h : rel ρ a K ≤ LinearMap.ker (pairing ρ a z) := by
    rw [rel, Submodule.span_le]
    rintro v ⟨w,hw,rfl⟩
    have t := read_cocycle ρ a z w 1
    have one : translated K (derivative ρ a w) 1 = derivative ρ a w := by
      ext i
      simp [translated]
    rw [one, hw, zero_at_one] at t
    exact t
  exact fun v hv => h hv

variable (s : G → List I) (hs : ∀ g, ev a (s g) = g)
include hs in
theorem correspondence (sp : Submodule.span K (Set.range ρ) = ⊤) :
    Nonempty ((rel ρ a K).dualAnnihilator ≃ₗ[K] cocycles ρ K) := by
  let f := (encode ρ a s K).codRestrict (cocycles ρ K) (encoded ρ a s hs sp)
  have inj : Function.Injective f := fun _ _ e =>
    faithful ρ a s hs sp (congrArg Subtype.val e)
  refine ⟨LinearEquiv.ofBijective f ⟨inj, ?_⟩⟩
  intro z
  refine ⟨⟨pairing ρ a z, annihilates ρ a z⟩, ?_⟩
  apply Subtype.ext
  funext g
  apply LinearMap.ext
  intro r
  change pairing ρ a z (translated K (derivative ρ a (s g)) r) = z.val g r
  rw [read_cocycle, hs]

variable [FiniteDimensional K R]
include hs in
theorem exact_dimension (sp : Submodule.span K (Set.range ρ) = ⊤) :
    finrank K (rel ρ a K) + finrank K (cocycles ρ K) = Fintype.card I * finrank K R := by
  obtain ⟨e⟩ := correspondence ρ a s hs sp
  rw [← e.finrank_eq, Subspace.finrank_add_finrank_dualAnnihilator_eq, finrank_pi_fintype]
  simp

end WreathRank

#print axioms WreathRank.zero_at_one
#print axioms WreathRank.read_cocycle
#print axioms WreathRank.annihilates
#print axioms WreathRank.correspondence
#print axioms WreathRank.exact_dimension
