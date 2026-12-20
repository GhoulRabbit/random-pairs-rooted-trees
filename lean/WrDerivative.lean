import WbFactor
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The space of relations seen in a quotient of the group algebra.
We use only positive words, which suffice in a finite group. -/
namespace WreathRank
open WeakBranch
variable {K R G I : Type*} [Field K] [Ring R] [Algebra K R] [Group G]
variable [DecidableEq I] (ρ : G →* R) (a : I → G)

def derivative : List I → I → R
  | [] => 0
  | i::w => fun j => (if i = j then 1 else 0) + ρ (a i) * derivative w j

theorem join (u v : List I) (i : I) :
    derivative ρ a (u ++ v) i =
      derivative ρ a u i + ρ (ev a u) * derivative ρ a v i := by
  induction u with
  | nil => simp [derivative, ev]
  | cons j w ih =>
    simp only [List.cons_append, derivative, ev, map_mul, ih, mul_add, mul_assoc, add_assoc]

def rel (K : Type*) [Field K] [Algebra K R] : Submodule K (I → R) :=
  Submodule.span K {d | ∃ w, ev a w = 1 ∧ d = derivative ρ a w}

variable (K) in
theorem member {w : List I} (h : ev a w = 1) : derivative ρ a w ∈ rel ρ a K :=
  Submodule.subset_span ⟨w,h,rfl⟩

variable (K) in
def translated (v : I → R) : R →ₗ[K] (I → R) where
  toFun r := fun i => r * v i
  map_add' x y := by ext; simp [add_mul]
  map_smul' c x := by ext; simp [smul_mul_assoc]

variable (K) in
theorem prefix_difference (full : Function.Surjective (ev a))
    (u v : List I) (e : ev a u = ev a v) (g : G) :
    translated K (derivative ρ a u - derivative ρ a v) (ρ g) ∈ rel ρ a K := by
  obtain ⟨s,hs⟩ := full g
  obtain ⟨t,ht⟩ := full (g * ev a v)⁻¹
  have hu : ev a ((s++u)++t) = 1 := by rw [ev_append, ev_append, hs, e, ht, mul_inv_cancel]
  have hv : ev a ((s++v)++t) = 1 := by rw [ev_append, ev_append, hs, ht, mul_inv_cancel]
  have hd : translated K (derivative ρ a u - derivative ρ a v) (ρ g) =
      derivative ρ a ((s++u)++t) - derivative ρ a ((s++v)++t) := by
    ext i
    simp only [translated, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, mul_sub, join,
      ev_append, hs, e, add_sub_add_right_eq_sub, add_sub_add_left_eq_sub]
  rw [hd]
  exact (rel ρ a K).sub_mem (member K ρ a hu) (member K ρ a hv)

theorem all_differences (full : Function.Surjective (ev a))
    (sp : Submodule.span K (Set.range ρ) = ⊤)
    (u v : List I) (e : ev a u = ev a v) (r : R) :
    translated K (derivative ρ a u - derivative ρ a v) r ∈ rel ρ a K := by
  let T := translated K (derivative ρ a u - derivative ρ a v)
  have h : Submodule.span K (Set.range ρ) ≤ (rel ρ a K).comap T := by
    rw [Submodule.span_le]
    rintro _ ⟨g,rfl⟩
    exact prefix_difference K ρ a full u v e g
  rw [sp] at h
  exact h (Submodule.mem_top : r ∈ (⊤ : Submodule K R))

variable [Fintype I]

theorem incidence (w : List I) :
    ∑ i, derivative ρ a w i * (ρ (a i) - 1) = ρ (ev a w) - 1 := by
  induction w with
  | nil => simp [derivative, ev]
  | cons j w ih =>
    simp only [derivative, ev, map_mul, add_mul, Finset.sum_add_distrib, mul_assoc,
      ← Finset.mul_sum, ih]
    rw [Finset.sum_eq_single j]
    · simp only [if_true, one_mul, mul_sub, mul_one]
      abel
    · intro i _ h
      simp [Ne.symm h]
    · intro h
      exact (h (Finset.mem_univ j)).elim

end WreathRank

#print axioms WreathRank.join
#print axioms WreathRank.member
#print axioms WreathRank.prefix_difference
#print axioms WreathRank.all_differences
#print axioms WreathRank.incidence
