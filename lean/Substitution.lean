import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Data.Finite.Card

/-!
Positive substitutions with constants on a finite p-group. Inverses of
the variable may be replaced by the (p^j - 1)-st power for a common j ≥ 1.
The congruence class of the exponent is unchanged. The last theorem fixes
the entire prescribed top permutation.
-/
namespace Pair.Substitution

universe u v
variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] {D : Type v} [Group D]

def word (x : G) : List G → G
  | [] => 1
  | a :: t => a * x * word x t

theorem project (f : G →* D) (x : G) (l : List G) :
    f (word x l) = word (f x) (l.map f) := by
  induction l with
  | nil => simp [word]
  | cons a t ih => simp only [word,List.map_cons,map_mul,ih]

theorem translate (x z : G) (hz : z ∈ Subgroup.center G) (l : List G) :
    word (x*z) l = word x l * z^l.length := by
  have comm (g : G) : z * g = g * z := (Subgroup.mem_center_iff.mp hz g).symm
  induction l with
  | nil => simp [word]
  | cons a t ih =>
    rw [word,word,ih,List.length_cons,pow_succ']
    simp only [mul_assoc]
    rw [← mul_assoc z, comm (word x t), mul_assoc]

theorem quotient_smaller [Finite G] [Nontrivial G] (h : IsPGroup p G) :
    Nat.card (G ⧸ Subgroup.center G) < Nat.card G := by
  letI := h.center_nontrivial
  have strict : 1 < Nat.card (Subgroup.center G) := Finite.one_lt_card
  have pos : 0 < (Subgroup.center G).index := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_pos
  rw [← Subgroup.index_eq_card,← (Subgroup.center G).index_mul_card]
  simpa only [mul_one] using (Nat.mul_lt_mul_of_pos_left strict pos)

theorem injective_aux (n : ℕ) (G : Type u) [Group G] [Finite G] (size : Nat.card G = n)
    (h : IsPGroup p G) (l : List G) (unit : ¬p ∣ l.length) :
    Function.Injective fun x => word x l := by
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    intro x y eq
    cases subsingleton_or_nontrivial G with
    | inl ss => exact ss.elim _ _
    | inr nt =>
      let π := QuotientGroup.mk' (Subgroup.center G)
      have eq' : word (π x) (l.map π) = word (π y) (l.map π) := by
        rw [← project,← project,show word x l = word y l from eq]
      have lt := quotient_smaller h
      rw [size] at lt
      have he : π x = π y := ih _ lt _ rfl (h.to_quotient _) (l.map π)
        (by simpa only [List.length_map] using unit) eq'
      have hz : x⁻¹ * y ∈ Subgroup.center G := QuotientGroup.eq.mp he
      have hz' := translate x (x⁻¹ * y) hz l
      rw [mul_inv_cancel_left,← show word x l = word y l from eq] at hz'
      have pow : (x⁻¹ * y)^l.length = (1 : G)^l.length := by
        rw [one_pow]
        apply mul_left_cancel (a := word x l)
        rw [← hz',mul_one]
      have h1 : x⁻¹ * y = 1 := (h.powEquiv' unit).injective pow
      exact (inv_mul_eq_one.mp h1)

theorem permutation [Finite G] (h : IsPGroup p G) (l : List G) (c : G)
    (unit : ¬p ∣ l.length) : Function.Bijective fun x => word x l * c := by
  have inj : Function.Injective fun x => word x l * c :=
    fun _ _ eq => injective_aux _ _ rfl h l unit (mul_right_cancel eq)
  exact ⟨inj,Finite.injective_iff_surjective.mp inj⟩

theorem fixed_top [Finite G] [Finite D] (h : IsPGroup p G) (hd : IsPGroup p D)
    (f : G →* D) (l : List G) (c : G) (unit : ¬p ∣ l.length) (d : D) (v : G)
    (compatible : f v = word d (l.map f) * f c) :
    ∃! x : G, f x = d ∧ word x l * c = v := by
  obtain ⟨x,hx⟩ := (permutation h l c unit).surjective v
  refine ⟨x, ⟨?_,hx⟩, fun y hy => (permutation h l c unit).injective (hy.2.trans hx.symm)⟩
  apply (permutation hd (l.map f) (f c) (by simpa using unit)).injective
  change word (f x) (l.map f) * f c = word d (l.map f) * f c
  rw [← project,← map_mul,show word x l * c = v from hx,compatible]

#print axioms project
#print axioms translate
#print axioms quotient_smaller
#print axioms injective_aux
#print axioms permutation
#print axioms fixed_top
end Pair.Substitution
