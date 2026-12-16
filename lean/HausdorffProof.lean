import TreeCover
import TreeLower

/-! A Hausdorff-dimension formula with the standard metric. -/
namespace Alternating
open Filter Topology MeasureTheory
open scoped ENNReal NNReal
attribute [local instance] treeMetric compactTree groupTopology

variable {p : ℕ}

theorem normalized_metric [Fact (1 < p)] [NeZero p] (x y : W p) (n : ℕ) :
    edist x y ≤ (Nat.card (imageAt n (⊤ : Subgroup (W p))) : ℝ≥0∞)⁻¹ ↔
      level p n x = level p n y := by
  have r := rad_power p n 1
  rw [mul_one,ENNReal.rpow_one,ENNReal.rpow_natCast] at r
  rw [full_order,Nat.cast_pow,← r,edist_dist,rad,
    ENNReal.ofReal_le_ofReal_iff (radius_pos p n).le]
  exact dist_radius x y n

theorem subgroup_dimension [Fact (1 < p)] [NeZero p] (hp : Nat.Prime p)
    (G : Subgroup (W p)) (hg : IsClosed (G : Set (W p))) :
    dimH (G : Set (W p)) = ENNReal.ofReal (dimension G) := by
  letI : CompactSpace G := isCompact_iff_compactSpace.mp hg.isCompact
  have e := (isometry_subtype_coe (s:=(G : Set (W p)))).dimH_image Set.univ
  rw [Set.image_univ,Subtype.range_coe] at e
  exact e.trans (le_antisymm (upper_dim hp G) (lower_dim hp G))

end Alternating

#print axioms Alternating.normalized_metric
#print axioms Alternating.subgroup_dimension
