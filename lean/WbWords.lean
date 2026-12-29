import Mathlib.GroupTheory.PGroup
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Tactic.Abel

/-! Positive words and finite p-group quotients. We prove separation by scattered
subword counts without assuming the Magnus embedding or augmentation nilpotence. -/
namespace WeakBranch

variable {I Q : Type*} [Group Q] {p : ℕ}

def ev (a : I → Q) : List I → Q
  | [] => 1
  | i :: w => a i * ev a w

variable [DecidableEq I]

/-- Sum a function of the suffix over occurrences of the letter i. -/
def scan (i : I) (f : List I → ZMod p) : List I → ZMod p
  | [] => 0
  | j :: w => (if i = j then f w else 0) + scan i f w

def count (p : ℕ) : List I → List I → ZMod p
  | [] => fun _ => 1
  | i :: u => scan i (count p u)

theorem scan_add (i : I) (f g : List I → ZMod p) :
    scan i (f + g) = scan i f + scan i g := by
  funext w
  induction w with
  | nil => simp [scan]
  | cons j w ih =>
    simp only [Pi.add_apply] at ih ⊢
    simp only [scan, ih, Pi.add_apply]
    split <;> abel

theorem scan_neg (i : I) (f : List I → ZMod p) :
    scan i (-f) = -scan i f := by
  funext w
  induction w with
  | nil => simp [scan]
  | cons j w ih =>
    simp only [Pi.neg_apply] at ih ⊢
    simp only [scan, ih, Pi.neg_apply]
    split <;> abel

theorem scan_mul (i : I) (c : ZMod p) (f : List I → ZMod p) :
    scan i (fun w => c * f w) = fun w => c * scan i f w := by
  funext w
  induction w with
  | nil => simp [scan]
  | cons j w ih => simp only [scan, ih, mul_add, mul_ite, mul_zero]

theorem scan_sum {J : Type*} (i : I) (s : Finset J) (f : J → List I → ZMod p) :
    scan i (∑ j ∈ s, f j) = ∑ j ∈ s, scan i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    funext w
    induction w <;> simp_all [scan]
  | @insert j s hj ih => rw [Finset.sum_insert hj, scan_add, ih, Finset.sum_insert hj]

/-- Additive combinations of scalar multiples. -/
inductive Traced : (List I → ZMod p) → Prop
  | basic (c : ZMod p) (u : List I) : Traced (fun w => c * count p u w)
  | add {f g} : Traced f → Traced g → Traced (f + g)
  | neg {f} : Traced f → Traced (-f)

theorem Traced.const (c : ZMod p) : Traced (I := I) (fun _ => c) := by
  simpa [count] using Traced.basic (I := I) c []

theorem Traced.scanned {f : List I → ZMod p} (h : Traced f) (i : I) :
    Traced (scan i f) := by
  induction h with
  | basic c u =>
    rw [scan_mul]
    exact Traced.basic c (i :: u)
  | add _ _ ih ik => rw [scan_add]; exact ih.add ik
  | neg _ ih => rw [scan_neg]; exact ih.neg

theorem Traced.summed {J : Type*} (s : Finset J) (f : J → List I → ZMod p)
    (hf : ∀ j, Traced (f j)) : Traced (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Traced.const 0
  | @insert j s hj ih => rw [Finset.sum_insert hj]; exact (hf j).add ih

theorem Traced.finite_test {f : List I → ZMod p} (h : Traced f) :
    ∃ s : Finset (List I), ∀ u v : List I,
      (∀ j ∈ s, count p j u = count p j v) → f u = f v := by
  induction h with
  | basic c j =>
    exact ⟨{j}, fun u v e => congrArg (c * ·) (e j (Finset.mem_singleton_self j))⟩
  | add _ _ ih ik =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := ik
    exact ⟨s ∪ t, fun u v e => congrArg₂ (· + ·)
      (hs u v (fun j hj => e j (Finset.mem_union_left _ hj)))
      (ht u v (fun j hj => e j (Finset.mem_union_right _ hj)))⟩
  | neg _ ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨s, fun u v e => congrArg Neg.neg (hs u v e)⟩

def good (p : ℕ) (a : I → Q) : AddSubgroup (Q → ZMod p) where
  carrier := {f | ∀ b, Traced (fun w => f (b * ev a w))}
  add_mem' := fun hf hg b => (hf b).add (hg b)
  zero_mem' := fun _ => Traced.const 0
  neg_mem' := fun hf b => (hf b).neg

def shift (p : ℕ) (g : Q) : (Q → ZMod p) →+ (Q → ZMod p) where
  toFun f x := f (g⁻¹ * x)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem good_shift (a : I → Q) (g : Q) :
    good p a ≤ (good p a).comap (shift p g) := by
  intro f hf b
  change Traced (fun w => f (g⁻¹ * (b * ev a w)))
  simp only [← mul_assoc]
  exact hf _

@[instance_reducible] def shiftAction (p : ℕ) (a : I → Q) :
    MulAction Q ((Q → ZMod p) ⧸ good p a) where
  smul g := QuotientAddGroup.map _ _ (shift p g) (good_shift a g)
  one_smul x := by
    refine QuotientAddGroup.induction_on x ?_
    intro f
    change (↑(shift p 1 f) : (Q → ZMod p) ⧸ good p a) = ↑f
    exact congrArg (QuotientAddGroup.mk' _) (show shift p (1 : Q) f = f from by
      funext x; change f (1⁻¹ * x) = _; simp)
  mul_smul g h x := by
    refine QuotientAddGroup.induction_on x ?_
    intro f
    change (↑(shift p (g * h) f) : (Q → ZMod p) ⧸ good p a) = ↑(shift p g (shift p h f))
    exact congrArg (QuotientAddGroup.mk' _) (show shift p (g * h) f = shift p g (shift p h f) from by
      funext x; change f ((g*h)⁻¹ * x) = f (h⁻¹ * (g⁻¹ * x)); simp [mul_assoc])

section Telescope
variable {s : Finset I}

def diff (a : I → Q) (f : Q → ZMod p) (b : Q) (i : I) (w : List I) : ZMod p :=
  f (b * a i * ev a w) - f (b * ev a w)

theorem telescope (a : I → Q) (hs : ∀ i ∉ s, a i = 1) (f : Q → ZMod p) (b : Q) (w : List I) :
    f (b * ev a w) = f b + ∑ i ∈ s, scan i (diff a f b i) w := by
  induction w with
  | nil => simp [ev, scan]
  | cons j w ih =>
    simp only [ev, scan, Finset.sum_add_distrib, Finset.sum_ite_eq', diff, ← mul_assoc]
    by_cases h : j ∈ s
    · rw [ite_eq_left h, ih]
      abel
    · rw [ite_eq_right h, hs j h, mul_one, zero_add, ih]

theorem good_of_invariant (a : I → Q) (hs : ∀ i ∉ s, a i = 1) (f : Q → ZMod p)
    (hinv : ∀ g, shift p g f - f ∈ good p a) : f ∈ good p a := by
  intro b
  have ht (i : I) : Traced (diff a f b i) := by
    have h := (good p a).sub_mem (hinv (b * a i)⁻¹) (hinv b⁻¹)
    rw [sub_sub_sub_cancel_right] at h
    have he : shift p (b * a i)⁻¹ f - shift p b⁻¹ f ∈ good p a := h
    specialize he 1
    change Traced (fun w => f (((b * a i)⁻¹)⁻¹ * (1 * ev a w)) -
      f ((b⁻¹)⁻¹ * (1 * ev a w))) at he
    simpa only [inv_inv, one_mul] using! he
  have h := (Traced.const (I := I) (f b)).add (Traced.summed s
    (fun i => scan i (diff a f b i)) (fun i => (ht i).scanned i))
  have e : (fun w => f (b * ev a w)) = (fun _ => f b) +
      ∑ i ∈ s, scan i (diff a f b i) := by
    funext w
    rw [Pi.add_apply, Finset.sum_apply]
    exact telescope a hs f b w
  rw [e]
  exact h

end Telescope
section FiniteTargets
variable [Finite Q] [Fact p.Prime] {s : Finset I}

/-- The quotient by the traced functions cannot have a second fixed point.
Every element has additive order dividing p, so a nonzero quotient would force one. -/
theorem all_good (hp : IsPGroup p Q) (a : I → Q) (hs : ∀ i ∉ s, a i = 1) (f : Q → ZMod p) : f ∈ good p a := by
  classical
  let L := (Q → ZMod p) ⧸ good p a
  let : MulAction Q L := shiftAction p a
  by_contra hf
  have hne : (↑f : L) ≠ 0 := fun e => hf ((QuotientAddGroup.eq_zero_iff _).mp e)
  have ho : p • (↑f : L) = 0 := by
    have e : p • f = 0 := by
      funext x
      simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    change p • QuotientAddGroup.mk' (good p a) f = 0
    rw [← map_nsmul, e, map_zero]
  have hd : p ∣ Nat.card L := by
    rw [← addOrderOf_eq_prime ho hne]
    exact addOrderOf_dvd_natCard _
  have hzero : (0 : L) ∈ MulAction.fixedPoints Q L := by
    rw [MulAction.mem_fixedPoints]
    intro g
    exact map_zero (QuotientAddGroup.map _ _ (shift p g) (good_shift a g))
  obtain ⟨y, hy, hn⟩ :=
    hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point L hd hzero
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective (good p a) y
  apply hn
  symm
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  apply good_of_invariant a hs
  intro g
  exact QuotientAddGroup.eq_iff_sub_mem.mp (MulAction.mem_fixedPoints.mp hy g)

/-- A fixed finite set of scattered-subword counts determines the value of
every positive word in a marked finite p-group. -/
theorem support_separation (hp : IsPGroup p Q) (a : I → Q) (hs : ∀ i ∉ s, a i = 1) :
    ∃ s : Finset (List I), ∀ u v : List I,
      (∀ j ∈ s, count p j u = count p j v) → ev a u = ev a v := by
  classical
  let : Fintype Q := Fintype.ofFinite Q
  have read (b : Q) : Traced (fun w => if ev a w = b then (1 : ZMod p) else 0) := by
    have h := all_good hp a hs (fun x => if x = b then 1 else 0)
    specialize h 1
    simpa only [one_mul] using h
  choose s hs using fun b => (read b).finite_test
  refine ⟨Finset.univ.biUnion s, ?_⟩
  intro u v huv
  have e := hs (ev a v) u v (fun j hj =>
    huv j (Finset.mem_biUnion.mpr ⟨ev a v, Finset.mem_univ _, hj⟩))
  by_contra h
  simp [h] at e

theorem finite_p_separation [Finite I] (hp : IsPGroup p Q) (a : I → Q) :
    ∃ s : Finset (List I), ∀ u v : List I,
      (∀ j ∈ s, count p j u = count p j v) → ev a u = ev a v := by
  let : Fintype I := Fintype.ofFinite I
  exact support_separation (s := Finset.univ) hp a fun i h => (h (Finset.mem_univ i)).elim

end FiniteTargets


end WeakBranch

#print axioms WeakBranch.scan_add
#print axioms WeakBranch.scan_neg
#print axioms WeakBranch.scan_mul
#print axioms WeakBranch.scan_sum
#print axioms WeakBranch.Traced.const
#print axioms WeakBranch.Traced.scanned
#print axioms WeakBranch.Traced.summed
#print axioms WeakBranch.Traced.finite_test
#print axioms WeakBranch.good_shift
#print axioms WeakBranch.telescope
#print axioms WeakBranch.good_of_invariant
#print axioms WeakBranch.all_good
#print axioms WeakBranch.support_separation
#print axioms WeakBranch.finite_p_separation
