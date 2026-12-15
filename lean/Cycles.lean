import Triangular
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
A full cycle to an arbitrary power and a common power for unequal
foreign return times. We use left actions here, equivalently the right
action by inverses.
-/
namespace Pair.Cycles

open Pair.Triangular
variable {G V : Type*} [Group G] [MulAction G V]

theorem orbit_action {x a : G} (h : x * a = a * x) (i : ℕ) (v : V) :
    x • (a^i • v) = a^i • (x • v) := by
  have c : Commute x a := h
  rw [← mul_smul,(c.pow_right i).eq,mul_smul]

theorem central_count [FaithfulSMul G V] [Finite V] (g : G) (z : V)
    (full : ∀ v : V, ∃ n : ℕ, g^n • z = v) (e : ℕ) (he : 0 < e) :
    Nat.card (central (g^e)) ≤ (Nat.card V)^e := by
  let f : central (g^e) → Fin e → V := fun x j => x.val • (g^(j.val) • z)
  have inj : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    apply FaithfulSMul.eq_of_smul_eq_smul (α := V)
    intro v
    obtain ⟨n,rfl⟩ := full v
    have same : x.val • (g^(n%e) • z) = y.val • (g^(n%e) • z) :=
      congrFun eq ⟨n%e,Nat.mod_lt _ he⟩
    have decomposition : g^n = (g^e)^(n/e) * g^(n%e) := by
      rw [← pow_mul,← pow_add,Nat.div_add_mod]
    rw [decomposition,mul_smul,orbit_action x.property,orbit_action y.property,same]
  have c : Nat.card (Fin e) = e := by simp
  simpa only [Nat.card_fun,c] using Nat.card_le_card_of_injective f inj

theorem central_conjugate (g u : G) :
    Nat.card (central (u*g*u⁻¹)) = Nat.card (central g) := by
  let e := MulAut.conj u
  have ht (a : central g) : e a.val * (u*g*u⁻¹) = (u*g*u⁻¹) * e a.val := by
    change e a.val * e g = e g * e a.val
    rw [← map_mul,← map_mul,a.property]
  have hr (a : central (u*g*u⁻¹)) : e.symm a.val * g = g * e.symm a.val := by
    apply e.injective
    rw [map_mul,map_mul,e.apply_symm_apply]
    exact a.property
  let E : central g ≃ central (u*g*u⁻¹) :=
    { toFun := fun x => ⟨_,ht x⟩
      invFun := fun x => ⟨_,hr x⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (e.apply_symm_apply x.val) }
  exact (Nat.card_congr E).symm

theorem repeat_return {D L : Type*} [Group D] [MulAction D L]
    (w : G) (d : D) (f : L → V) (r : ℕ)
    (returns : ∀ z, w^r • f z = f (d • z)) (a : ℕ) (z : L) :
    w^(r*a) • f z = f (d^a • z) := by
  rw [pow_mul]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ',pow_succ' d,mul_smul,ih,returns,mul_smul]

theorem common_power {D L : Type*} [Group D] [MulAction D L]
    (w : G) (d : D) (f : L → V) (r m a : ℕ) (divides : r ∣ m)
    (returns : ∀ z, w^r • f z = f (d • z)) (killed : d^a = 1) (z : L) :
    w^(m*a) • f z = f z := by
  obtain ⟨b,rfl⟩ := divides
  have h : d^(b*a) = 1 := by rw [mul_comm,pow_mul,killed,one_pow]
  rw [mul_assoc,repeat_return w d f r returns,h,one_smul]

#print axioms orbit_action
#print axioms central_count
#print axioms central_conjugate
#print axioms repeat_return
#print axioms common_power
end Pair.Cycles
