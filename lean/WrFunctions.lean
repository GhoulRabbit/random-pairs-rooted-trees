import WrCorrespondence
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! The cocycles of the dual image algebra are exactly functions on the
group whose right differences are matrix coefficients, modulo constants. -/
namespace WreathRank
open WeakBranch Module
variable {K R G : Type*} [Field K] [Ring R] [Algebra K R] [Group G]
variable (ρ : G →* R)

def functions (K : Type*) [Field K] [Algebra K R] : Submodule K (G → K) where
  carrier := {f | ∀ x : G, ∃ d : Dual K R, ∀ g, f (g*x) - f g = d (ρ g)}
  zero_mem' := by intro x; exact ⟨0,by simp⟩
  add_mem' := by
    intro f g hf hg x
    obtain ⟨df,hf⟩ := hf x
    obtain ⟨dg,hg⟩ := hg x
    refine ⟨df+dg,fun a => ?_⟩
    simp only [Pi.add_apply,LinearMap.add_apply,← hf,← hg]
    abel
  smul_mem' := by
    intro c f hf x
    obtain ⟨d,hd⟩ := hf x
    refine ⟨c • d,fun a => ?_⟩
    simp only [Pi.smul_apply,LinearMap.smul_apply,← hd,smul_sub]

variable (sp : Submodule.span K (Set.range ρ) = ⊤)
include sp in
theorem generators_ext {d e : Dual K R} (h : ∀ g, d (ρ g) = e (ρ g)) : d = e := by
  have l : Submodule.span K (Set.range ρ) ≤ LinearMap.ker (d-e) := by
    rw [Submodule.span_le]
    rintro _ ⟨g,rfl⟩
    simp [h]
  rw [sp] at l
  ext r
  have e0 : (d-e) r = 0 := l (Submodule.mem_top : r ∈ (⊤ : Submodule K R))
  exact sub_eq_zero.mp e0

variable (K) in
def primitive : K × cocycles ρ K →ₗ[K] (G → K) where
  toFun u g := u.1 + u.2.val g 1
  map_add' a b := by
    ext
    simp
    abel
  map_smul' a b := by
    ext
    simp [mul_add]

variable (K) in
theorem difference (u : K × cocycles ρ K) (g x : G) :
    primitive K ρ u (g*x) - primitive K ρ u g = u.2.val x (ρ g) := by
  simp only [primitive,LinearMap.coe_mk,AddHom.coe_mk,u.2.property g x 1,one_mul]
  abel

variable (K) in
theorem primitive_mem (u : K × cocycles ρ K) : primitive K ρ u ∈ functions ρ K :=
  fun x => ⟨u.2.val x,fun g => difference K ρ u g x⟩

include sp in
theorem prim_injective : Function.Injective (primitive K ρ) := by
  intro u v e
  apply Prod.ext
  · have h := congrFun e 1
    simpa [primitive,zero_at_one] using h
  apply Subtype.ext
  funext x
  apply generators_ext ρ sp
  intro g
  rw [← difference K ρ u g x, ← difference K ρ v g x, e]

variable (K) in
def translatedRight (r : R) : R →ₗ[K] R where
  toFun x := x * r
  map_add' := fun _ _ => add_mul _ _ _
  map_smul' := fun _ _ => smul_mul_assoc _ _ _

include sp in
theorem integrate (f : functions ρ K) : ∃ u, primitive K ρ u = f.val := by
  choose z hz using f.property
  have hc : z ∈ cocycles ρ K := by
    intro g h
    have eq : z (g*h) = z g + (z h).comp (translatedRight K (ρ g)) := by
      apply generators_ext ρ sp
      intro a
      change z (g*h) (ρ a) = z g (ρ a) + z h (ρ a * ρ g)
      rw [← map_mul, ← hz, ← hz, ← hz, mul_assoc]
      abel
    intro r
    rw [eq]
    rfl
  refine ⟨(f.val 1, ⟨z,hc⟩), ?_⟩
  funext g
  change f.val 1 + z g 1 = f.val g
  have h := hz g 1
  rw [one_mul,map_one] at h
  rw [← h]
  abel

include sp in
theorem functions_equiv :
    Nonempty ((K × cocycles ρ K) ≃ₗ[K] functions ρ K) := by
  let F := (primitive K ρ).codRestrict (functions ρ K) (primitive_mem K ρ)
  refine ⟨LinearEquiv.ofBijective F ⟨fun _ _ e => prim_injective ρ sp
    (congrArg Subtype.val e),?_⟩⟩
  intro f
  obtain ⟨u,hu⟩ := integrate ρ sp f
  exact ⟨u,Subtype.ext hu⟩

variable [Finite G] [FiniteDimensional K R] {I : Type*} [Fintype I] [DecidableEq I]
include sp in
theorem functions_dimension (a : I → G) (s : G → List I) (hs : ∀ g, ev a (s g) = g) :
    finrank K (rel ρ a K) + finrank K (functions ρ K) = Fintype.card I * finrank K R + 1 := by
  letI : Module.Free K (cocycles ρ K) := Module.Free.of_divisionRing K ↥(cocycles ρ K)
  obtain ⟨e⟩ := functions_equiv ρ sp
  rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_self,
      ← exact_dimension ρ a s hs sp]
  omega

end WreathRank

#print axioms WreathRank.generators_ext
#print axioms WreathRank.difference
#print axioms WreathRank.primitive_mem
#print axioms WreathRank.prim_injective
#print axioms WreathRank.integrate
#print axioms WreathRank.functions_equiv
#print axioms WreathRank.functions_dimension
