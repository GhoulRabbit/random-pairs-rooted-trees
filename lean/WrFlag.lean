import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Detecting full column rank on a common flag. A one-column family
is obtained by setting the corresponding B-row to zero. -/
namespace WreathRank
open Module
variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype I]
variable (A B : I → J → K) (D : I → V → V)

theorem descend (U : Submodule K V)
    (ind : LinearIndependent K (fun i => A i + B i))
    (x : I → V) (hx : ∀ i, D i (x i) - x i ∈ U)
    (h : ∀ j, ∑ i, (A i j • x i + B i j • D i (x i)) = 0) :
    ∀ i, x i ∈ U := by
  intro i
  by_contra hi
  obtain ⟨l,hl,hlU⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hi inferInstance
  have eq (a : I) : l (D a (x a)) = l (x a) := by
    have t : l (D a (x a) - x a) ∈ U.map l := ⟨_, hx a, rfl⟩
    rw [hlU, Submodule.mem_bot, map_sub] at t
    exact sub_eq_zero.mp t
  have expr : ∑ i, (l (x i)) • (A i + B i) = 0 := by
    funext j
    have hj := congrArg l (h j)
    simp only [map_sum,map_add,map_smul,eq,smul_eq_mul,map_zero] at hj
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.zero_apply,
      smul_eq_mul,mul_add]
    simpa only [mul_comm] using hj
  exact hl (Fintype.linearIndependent_iff.mp ind _ expr i)

theorem flag_detection (flag : ℕ → Submodule K V)
    (base : flag 0 = ⊥)
    (step : ∀ n i v, v ∈ flag (n+1) → D i v - v ∈ flag n)
    (ind : LinearIndependent K (fun i => A i + B i))
    (x : I → V) (h : ∀ j, ∑ i, (A i j • x i + B i j • D i (x i)) = 0)
    (n : ℕ) (hx : ∀ i, x i ∈ flag n) :
    ∀ i, x i = 0 := by
  induction n with
  | zero => simpa only [base,Submodule.mem_bot] using hx
  | succ n ih =>
    exact ih (descend A B D (flag n) ind x (fun i => step n i _ (hx i)) h)

end WreathRank

#print axioms WreathRank.descend
#print axioms WreathRank.flag_detection
