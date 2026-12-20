import WbFactor

/-! Residual finite p-quotients and convergence of the marking. -/
namespace WeakBranch
universe v
variable {G I : Type*} [Group G] {p : ℕ}
variable [TopologicalSpace G]

/-- Continuous maps to discrete finite p-groups separate points. -/
def ResidualP (p : ℕ) (H : Type*) [Group H] [TopologicalSpace H] : Prop :=
  ∀ g h : H, g ≠ h → ∃ (P : Type v) (_ : Group P) (_ : Finite P), IsPGroup p P ∧
    ∃ f : H →* P, OpenFibres f ∧ f g ≠ f h

/-- Neighbourhood form of convergence to 1 along the cofinite filter. -/
def NullAtOne (a : I → G) : Prop :=
  ∀ U : Set G, IsOpen U → (1 : G) ∈ U → ∃ s : Finset I, ∀ i ∉ s, a i ∈ U

end WeakBranch


/-! A compact graph converts the finite universal property to the full
universal property for compact Hausdorff groups separated by finite p-groups. -/
namespace WeakBranch
universe t
variable {G Q I : Type*} [Group G] [Group Q] {p : ℕ}
variable [TopologicalSpace G] [IsTopologicalGroup G]
variable [TopologicalSpace Q] [IsTopologicalGroup Q]

def FiniteExtension (p : ℕ) (a : I → G) : Prop :=
  ∀ (P : Type t) [Group P] [Finite P], IsPGroup p P →
    ∀ b : I → P, (∃ s : Finset I, ∀ i ∉ s, b i = 1) →
      ∃ f : generated a →* P, OpenFibres f ∧ ∀ i, f (generator a i) = b i

def Compatible (p : ℕ) (a : I → G) (b : I → Q) : Prop :=
  ∀ (P : Type t) [Group P] [Finite P], IsPGroup p P →
    ∀ π : Q →* P, OpenFibres π →
      ∃ f : generated a →* P, OpenFibres f ∧ ∀ i, f (generator a i) = π (b i)

theorem graph_injective {a : I → G} {b : I → Q} (h : Compatible.{t} p a b)
    (hq : ResidualP.{t} p Q)
    (pr : generated (fun i => (a i, b i)) →* generated a) (hp : Continuous pr)
    (he : ∀ x, (pr x).val = x.val.1) : Function.Injective pr := by
  let c : I → G × Q := fun i => (a i, b i)
  let D := generated c
  let r := (MonoidHom.snd G Q).comp D.subtype
  have hr : Continuous r := continuous_subtype_val.snd
  intro x y e
  apply Subtype.ext
  apply Prod.ext
  · rw [← he, ← he, e]
  · by_contra hn
    obtain ⟨P, iP, _, hpP, π, hπ, ne⟩ := hq x.val.2 y.val.2 hn
    letI : TopologicalSpace P := ⊥
    letI : DiscreteTopology P := discreteTopology_bot P
    obtain ⟨f, hf, heq⟩ := h P hpP π hπ
    have eq : f.comp pr = π.comp r := by
      refine generator_ext (a := c) (f := f.comp pr) (g := π.comp r)
        (hf.continuous.comp hp) (hπ.continuous.comp hr) ?_
      intro i
      have ei : pr (generator c i) = generator a i := Subtype.ext (he _)
      rw [MonoidHom.comp_apply, ei]
      exact heq i
    apply ne
    change (π.comp r) x = (π.comp r) y
    rw [← eq, MonoidHom.comp_apply, MonoidHom.comp_apply, e]

variable [CompactSpace G] [T2Space G] [CompactSpace Q] [T2Space Q]

theorem compatible_extension {a : I → G} {b : I → Q} (h : Compatible.{t} p a b)
    (hq : ResidualP.{t} p Q) :
    ∃! f : generated a →* Q, Continuous f ∧ ∀ i, f (generator a i) = b i := by
  let c : I → G × Q := fun i => (a i, b i)
  let D := generated c
  haveI : CompactSpace D := isCompact_iff_compactSpace.mp (generated_closed c).isCompact
  let fst := (MonoidHom.fst G Q).comp D.subtype
  let snd := (MonoidHom.snd G Q).comp D.subtype
  have cf : Continuous fst := continuous_subtype_val.fst
  have cs : Continuous snd := continuous_subtype_val.snd
  have hle : D ≤ (generated a).comap (MonoidHom.fst G Q) :=
    generated_minimal _ ((generated_closed a).preimage continuous_fst)
      (fun i => (generator a i).property)
  let pr := fst.codRestrict (generated a) (fun x => hle x.property)
  have cp : Continuous pr := cf.subtype_mk _
  have onto : Function.Surjective pr := by
    have hl : generated a ≤ fst.range := generated_minimal _ (isCompact_range cf).isClosed
      (fun i => ⟨generator c i, rfl⟩)
    intro x
    obtain ⟨y, hy⟩ := hl x.property
    exact ⟨y, Subtype.ext hy⟩
  have inj : Function.Injective pr := graph_injective h hq pr cp (fun _ => rfl)
  let e := MulEquiv.ofBijective pr ⟨inj, onto⟩
  have ce : Continuous e.toEquiv := cp
  have ci : Continuous e.symm := ce.homeoOfEquivCompactToT2.symm.continuous
  let f : generated a →* Q := snd.comp e.symm.toMonoidHom
  have cf' : Continuous f := cs.comp ci
  have he (i : I) : f (generator a i) = b i := by
    have hi : generator a i = e (generator c i) := rfl
    change snd (e.symm (generator a i)) = b i
    rw [hi, e.symm_apply_apply]
    rfl
  exact ⟨f, ⟨cf', he⟩, fun g hg => generator_ext hg.1 cf' fun i =>
    (hg.2 i).trans (he i).symm⟩

theorem compact_extension {a : I → G} {b : I → Q} (h : FiniteExtension.{t} p a)
    (hq : ResidualP.{t} p Q) (hb : NullAtOne b) :
    ∃! f : generated a →* Q, Continuous f ∧ ∀ i, f (generator a i) = b i := by
  refine compatible_extension (p := p) ?_ hq
  intro P _ _ hpP π hπ
  obtain ⟨s, hs⟩ := hb _ (hπ 1) rfl
  exact h P hpP (π ∘ b) ⟨s, fun i hi =>
    (show π (b i) = π 1 from hs i hi).trans (map_one _)⟩


end WeakBranch

#print axioms WeakBranch.graph_injective
#print axioms WeakBranch.compatible_extension
#print axioms WeakBranch.compact_extension
