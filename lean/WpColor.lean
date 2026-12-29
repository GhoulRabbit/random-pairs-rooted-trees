import WpRead

/-! A free action on a compact boundary gives a uniform level
at which each prescribed finite quotient admits an equivariant coloring. -/
namespace Odometer.Frame
open WeakBranch
universe u v
variable {F G Q X : Type*} [Group F] [Group G] [Group Q]
variable {A : Frame.{v} G} {ι : F →* G}

theorem color (ρ : F →* Equiv.Perm X) (b : F →* Q)
    (ker : ∀ g x, ρ g x = x → b g = 1) :
    ∃ P : X → Q, ∀ g x, P (ρ g x) = b g * P x := by
  classical
  let orbit (x : X) : Set X := {y | ∃ g, ρ g y = x}
  have h (g : F) (x : X) : orbit (ρ g x) = orbit x := by
    ext y
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨g⁻¹ * t, by simp [ht]⟩
    · rintro ⟨t, ht⟩
      exact ⟨g * t, by simp [ht]⟩
  have ne (x : X) : (orbit x).Nonempty := ⟨x, 1, by simp⟩
  let r (x : X) := Classical.choose (ne x)
  have hr (g : F) (x : X) : r (ρ g x) = r x := by
    unfold r
    congr 1
    exact congrArg (fun s : Set X => fun y => y ∈ s) (h g x)
  have hs (x : X) : ∃ t, ρ t (r x) = x := Classical.choose_spec (ne x)
  choose t ht using hs
  refine ⟨fun x => b (t x), fun g x => ?_⟩
  have eq := ker ((t (ρ g x))⁻¹ * (g * t x)) (r x) (by
    simp only [map_mul, map_inv, Equiv.Perm.mul_apply, ht]
    rw [← Equiv.Perm.eq_inv_iff_eq, inv_inv, ← hr g x, ht])
  rw [map_mul, map_inv, map_mul, inv_mul_eq_one] at eq
  exact eq

/-- The boundary is compact. Its level projections separate the points and
are locally constant. We only need the point maps of the given action. -/
structure Boundary (A : Frame G) (ι : F →* G) (Y : Type u) [TopologicalSpace Y] where
  proj : ∀ n, Y → A.X n
  onto : ∀ n, Function.Surjective (proj n)
  small : ∀ n x, IsOpen {y | proj n y = proj n x}
  down : ∀ n x y, proj (n+1) x = proj (n+1) y → proj n x = proj n y
  sep : ∀ x y, (∀ n, proj n x = proj n y) → x = y
  move : F → Y → Y
  eqv : ∀ n g y, A.act n (ι g) (proj n y) = proj n (move g y)
  free : ∀ g y, move g y = y → g = 1

variable {Y : Type u} [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace F]
variable (B : Boundary A ι Y)

include B in
theorem Boundary.uniform [CompactSpace F] (hc : ∀ n, OpenFibres ((A.act n).comp ι))
    (b : F →* Q) (hb : OpenFibres b) :
    ∃ n, ∀ g x, A.act n (ι g) x = x → b g = 1 := by
  classical
  let t (n : ℕ) : Set (F × Y) :=
    {z | b z.1 ≠ 1 ∧ A.act n (ι z.1) (B.proj n z.2) = B.proj n z.2}
  have cl (n : ℕ) : IsClosed (t n) := by
    change IsClosed ({z : F × Y | b z.1 ≠ 1} ∩ {z : F × Y | A.act n (ι z.1) (B.proj n z.2) = B.proj n z.2})
    refine IsClosed.inter ?_ ?_
    · have e : {z : F × Y | b z.1 ≠ 1} = {z : F × Y | b z.1 = b 1}ᶜ := by
        ext z
        simp
      rw [e]
      exact ((hb 1).preimage continuous_fst).isClosed_compl
    · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      rintro ⟨g,y⟩ h
      refine ⟨_ ×ˢ _, ?_, (hc n g).prod (B.small n y), rfl, rfl⟩
      rintro ⟨f,z⟩ ⟨hf, hz⟩ e
      apply h
      change A.act n (ι f) = A.act n (ι g) at hf
      change B.proj n z = B.proj n y at hz
      change A.act n (ι f) (B.proj n z) = B.proj n z at e
      rw [hf, hz] at e
      exact e
  have step (n : ℕ) : t (n+1) ⊆ t n := by
    rintro ⟨g,y⟩ ⟨hg, he⟩
    refine ⟨hg, ?_⟩
    simp only [B.eqv] at he ⊢
    exact B.down n _ _ he
  by_contra h
  push Not at h
  have ne (n : ℕ) : (t n).Nonempty := by
    obtain ⟨g,x,e,hg⟩ := h n
    obtain ⟨y,rfl⟩ := B.onto n x
    exact ⟨(g,y), hg, e⟩
  obtain ⟨⟨g,y⟩,he⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    t step ne (cl 0).isCompact cl
  have e : g = 1 := B.free g y (B.sep _ _ fun n =>
    (B.eqv n g y).symm.trans (Set.mem_iInter.mp he n).2)
  exact (Set.mem_iInter.mp he 0).1 ((congrArg b e).trans b.map_one)

end Odometer.Frame

#print axioms Odometer.Frame.color
#print axioms Odometer.Frame.Boundary.uniform
