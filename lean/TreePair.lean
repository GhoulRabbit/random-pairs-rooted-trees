import HausdorffProof
import PolynomialTail

/-! Two independent normalized Haar coordinates and their common level law. -/
namespace Alternating
open Filter Topology MeasureTheory
open scoped ENNReal
attribute [local instance] treeMetric compactTree groupTopology discreteLevel discreteLevel'

abbrev View (p n : ℕ) := ↥(imageAt n (⊤ : Subgroup (W p)))

noncomputable local instance viewFinite (p n : ℕ) [NeZero p] : Fintype (View p n) :=
  Fintype.ofFinite _

def restrictPair (p n : ℕ) (x : W p × W p) : View p n × View p n :=
  (⟨level p n x.1, x.1,Subgroup.mem_top _, rfl⟩,
   ⟨level p n x.2, x.2,Subgroup.mem_top _, rfl⟩)

noncomputable def finiteDefect (p n : ℕ) (x : View p n × View p n) : ℝ :=
  ((cost p n - Nat.log p (Nat.card (Subgroup.closure {x.1.val,x.2.val}))) : ℕ)

variable {p : ℕ}

noncomputable def pairGroup [Fact (1 < p)] (x : W p × W p) : Subgroup (W p) :=
  (Subgroup.closure {x.1,x.2}).topologicalClosure

theorem pair_defect [Fact (1 < p)] [NeZero p] (hp : Nat.Prime p) (n : ℕ) (x : W p × W p) :
    finiteDefect p n (restrictPair p n x) =
      (cost p n : ℝ) - (logOrder (pairGroup x) n : ℝ) := by
  rw [← Nat.cast_sub (order_exact hp (pairGroup x) n).2,logOrder,pairGroup,
      map_top_closure,imageAt,MonoidHom.map_closure,Set.image_pair]
  rfl

variable [Fact (1 < p)] [NeZero p] [MeasurableSpace (W p)] [BorelSpace (W p)]

noncomputable def uniformTree (p : ℕ) [Fact (1 < p)] [NeZero p]
    [MeasurableSpace (W p)] [BorelSpace (W p)] : Measure (W p) :=
  Measure.haarMeasure (whole (W p))

theorem uniform_level (n : ℕ) (y : View p n) :
    uniformTree p ((level p n) ⁻¹' {y.val}) = (Nat.card (View p n) : ℝ≥0∞)⁻¹ := by
  let f : W p →* View p n :=
    { toFun := fun x => ⟨level p n x, x,Subgroup.mem_top _, rfl⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _) }
  have onto : Function.Surjective f := by
    rintro ⟨_,x,_,rfl⟩
    exact ⟨x,rfl⟩
  have h (u : View p n) : f ⁻¹' {u} = (level p n) ⁻¹' {u.val} := by
    ext
    exact Subtype.ext_iff
  rw [← h]
  refine fiber_measure _ (whole_mass _) f onto (fun u => ?_) y
  rw [h]
  exact ((isOpen_discrete _).preimage (level_continuous p n)).measurableSet

theorem pair_level (n : ℕ) (u : View p n × View p n) :
    ((uniformTree p).prod (uniformTree p)) (restrictPair p n ⁻¹' {u}) =
      (Nat.card (View p n × View p n) : ℝ≥0∞)⁻¹ := by
  have : IsProbabilityMeasure (uniformTree p) := ⟨whole_mass _⟩
  have h : restrictPair p n ⁻¹' {u} =
      ((level p n) ⁻¹' {u.1.val}) ×ˢ ((level p n) ⁻¹' {u.2.val}) := by
    ext x
    exact Prod.ext_iff.trans (and_congr Subtype.ext_iff Subtype.ext_iff)
  rw [h,Measure.prod_prod,uniform_level,uniform_level,Nat.card_prod,Nat.cast_mul]
  exact (ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _))).symm

end Alternating

#print axioms Alternating.pair_defect
#print axioms Alternating.uniform_level
#print axioms Alternating.pair_level
