import Restriction
import Mathlib.Tactic.Ring

/-! Exact finite orders of the ambient group. -/
namespace Alternating
variable {p n : ℕ}

abbrev Table (p n : ℕ) := (i : Fin n) → Word p i.val → ZMod p

def cost (p n : ℕ) := ∑ i ∈ Finset.range n, p^i

theorem table_size (p n : ℕ) [NeZero p] : Nat.card (Table p n) = p^(cost p n) := by
  unfold Table cost
  rw [Nat.card_pi]
  have fin (i : ℕ) : Nat.card (Fin i) = i := by simp
  simp only [Word,Nat.card_fun,fin,Nat.card_zmod]
  rw [Finset.prod_pow_eq_pow_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => p^i)]

def fill (d : Table p n) : Label p :=
  fun i u => if h : i < n then d ⟨i,h⟩ u else 0

def topTable (n : ℕ) (d : Label p) : Table p n := fun i u => d i.val u

@[simp] theorem table_fill (d : Table p n) : topTable n (fill d) = d := by
  funext i u
  simp [topTable,fill,i.isLt]

theorem full_read {a b : Label p} :
    level p n (ofLabels a) = level p n (ofLabels b) ↔ topTable n a = topTable n b := by
  rw [level_digits]
  simp_rw [digit_encode]
  constructor
  · intro e
    funext i u
    exact e i.val i.isLt u
  · intro h i hi u
    exact congrFun (congrFun h ⟨i,hi⟩) u

theorem full_order (p n : ℕ) [NeZero p] :
    Nat.card (imageAt n (⊤ : Subgroup (W p))) = p^(cost p n) := by
  let f : Table p n → imageAt n (⊤ : Subgroup (W p)) :=
    fun d => ⟨level p n (ofLabels (fill d)), ofLabels (fill d), Subgroup.mem_top _,rfl⟩
  rw [← table_size, ← Nat.card_eq_of_bijective f (by
    constructor
    · intro d e he
      have t := full_read.mp (congrArg Subtype.val he)
      simpa using t
    · rintro ⟨_,g,_,rfl⟩
      have ed : g = ofLabels (localDigit g) := by
        apply digits_unique
        intro i u
        rw [digit_encode]
      refine ⟨topTable n (localDigit g), Subtype.ext ?_⟩
      change level p n (ofLabels _) = level p n g
      conv => rhs; rw [ed]
      exact full_read.mpr (table_fill _))]

theorem cost_step (p m : ℕ) : cost p (m+1) = p * cost p m + 1 := by
  induction m with
  | zero => simp [cost]
  | succ m ih =>
    have aux (n : ℕ) : cost p (n+1) = cost p n + p^n := Finset.sum_range_succ _ n
    rw [aux (m+1)]
    nth_rw 1 [ih]
    rw [aux m,pow_succ]
    ring

theorem cost_le {p : ℕ} (hp : 1 < p) (m : ℕ) : m ≤ cost p m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [cost_step]
    have : cost p m ≤ p * cost p m := by
      simpa using Nat.mul_le_mul_right (cost p m) (show 1 ≤ p by omega)
    omega

end Alternating

#print axioms Alternating.table_size
#print axioms Alternating.table_fill
#print axioms Alternating.full_read
#print axioms Alternating.full_order
#print axioms Alternating.cost_step
#print axioms Alternating.cost_le
