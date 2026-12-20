import WpLocalized

/-! Level sums of local characters. The required input is a choice of one
distinguished child whose image determines the character. The children at
any one site may have a nonregular permutation action. -/
namespace Odometer.Frame
open WeakBranch
universe v
variable {I G : Type*} [Group G] {p : ℕ} {A : Frame.{v} G} {a : I → G}

structure Portrait (A : Frame G) (p : ℕ) where
  below : ∀ n m, A.X n → Finset (A.X (n+m))
  extendsAt : ∀ n m x u, u ∈ below n m x → A.Above x u
  permutes : ∀ n m x (g : G), below n m (A.act n g x) =
    (below n m x).map (A.act (n+m) g).toEmbedding
  child : ∀ n, A.X n → A.X (n+1)
  desc : ∀ n x, A.Above x (child n x)
  last : ∀ n, A.X (n+1) → ZMod p
  label : ∀ n, G → A.X n → ZMod p
  reads : ∀ n (g : G) x, last n (A.act (n+1) g (child n x)) = label n g x
  chain : ∀ n (g h : G) x, label n (g*h) x = label n g (A.act n h x) + label n h x

namespace Portrait
variable (D : Portrait A p)

def total (n m : ℕ) (g : G) (x : A.X n) :=
  ∑ u ∈ D.below n m x, D.label (n+m) g u

theorem cocycle (n m : ℕ) (g h : G) (x : A.X n) :
    D.total n m (g*h) x = D.total n m g (A.act n h x) + D.total n m h x := by
  simp only [total, D.chain, Finset.sum_add_distrib, D.permutes, Finset.sum_map,
    Equiv.coe_toEmbedding]

theorem unit (n m : ℕ) (x : A.X n) : D.total n m 1 x = 0 := by
  have e := D.cocycle n m 1 1 x
  simp at e
  exact e

theorem localized (n m : ℕ) (x : A.X n) :
    A.Here a x (fun w => D.total n m (ev a w) x) := by
  let f (u : A.X (n+m)) (w : List I) := D.last (n+m) (A.atPoint a (D.child (n+m) u) w)
  have e : A.Here a x (∑ u ∈ D.below n m x, f u) :=
    Here.sum _ _ fun u hu => .read _ ((D.extendsAt n m x u hu).trans (D.desc _ _)) _
  have t : (∑ u ∈ D.below n m x, f u) = fun w => D.total n m (ev a w) x := by
    funext w
    simp only [f, Finset.sum_apply, total, atPoint, D.reads]
  exact t ▸ e

def signature (a : I → G) (n m : ℕ) : Signature A a p n where
  value w := D.total n m (ev a w)
  start x := D.unit n m x
  step i w x := by
    simp only [ev, mul_one, atPoint]
    exact D.cocycle n m _ _ x
  readable x := (D.localized n m x).known

variable [DecidableEq I]

def IndependentRows (a : I → G) (i : I) :=
  ∀ n (f : A.X n → ZMod p), ∃ m l, ∀ j x,
    D.total n m (a j) x - D.total n l (a j) x = if i = j then f x else 0

theorem local_scans {i : I} (h : D.IndependentRows a i) : A.LocalScans a p i := by
  intro n x f
  obtain ⟨m,l,e⟩ := h n f
  apply local_recover f (D.signature a n m) (D.signature a n l) _ x
    (D.localized n m x) (D.localized n l x)
  intro j u
  simpa only [signature, ev, mul_one] using e j u

theorem separates {i : I} (h : D.IndependentRows a i) : Signature.Separates A a p i := by
  intro n f
  obtain ⟨m,l,e⟩ := h n f
  refine ⟨D.signature a n m, D.signature a n l, ?_⟩
  intro j u
  simpa only [signature, ev, mul_one] using e j u

end Portrait
end Odometer.Frame

#print axioms Odometer.Frame.Portrait.cocycle
#print axioms Odometer.Frame.Portrait.unit
#print axioms Odometer.Frame.Portrait.localized
#print axioms Odometer.Frame.Portrait.local_scans
#print axioms Odometer.Frame.Portrait.separates
