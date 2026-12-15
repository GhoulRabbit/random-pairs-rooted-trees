import Foreign
import Characters

/-! The first-level step. The sections of A^p and of the p conjugates
of each kernel generator are jointly uniform at one fixed child. No
independence assertion is made across children. -/
namespace Pair.Root
open Pair.Sections Pair.Laws Pair.Foreign

variable {I D T J : Type*} [Group T] [Group D] [MulAction T I]

theorem conjugated_label (a : Wr D T I) (b : I → D) (i : I) :
    (a * Wr.mk b 1 * a⁻¹).label i =
      a.label i * b (a.top⁻¹ • i) * (a.label i)⁻¹ := by
  change a.label i * b (a.top⁻¹ • i) * (a.label (a.top • ((a.top*1)⁻¹ • i)))⁻¹ = _
  simp

theorem power_top (a : Wr D T I) (j : ℕ) : (a^j).top = a.top^j := map_pow topHom a j

theorem return_balanced [Finite I] [Finite D] (t : T) (i : I) (d : ℕ)
    (noearly : ∀ j < d, (fun k : I => t⁻¹ • k)^[j+1] i ≠ i) :
    balanced (fun x : I → D => ((Wr.mk x t)^(d+1)).label i) := by
  simp_rw [power_label]
  exact first_label i (fun x => pathProduct (fun k : I => t⁻¹ • k) x d (t⁻¹ • i)) (by
    intro a b agree
    apply path_eq
    intro k hk
    apply agree
    simpa only [Function.iterate_succ_apply] using noearly k hk)

def observed (p : ℕ) (a : Wr D T I) (i : I) (b : J → I → D) (l : J) (j : Fin p) :=
  (a^j.val * Wr.mk (b l) 1 * (a^j.val)⁻¹).label i

theorem entire_column {p : ℕ} (a : Wr D T I) (i : I)
    (orbit : Function.Bijective (fun j : Fin p => (a.top^j.val)⁻¹ • i)) :
    Function.Bijective (fun b : J → I → D => observed p a i b) := by
  let e := Equiv.ofBijective _ orbit
  constructor
  · intro b c eq
    funext l k
    obtain ⟨j,rfl⟩ := orbit.surjective k
    have h := congrFun (congrFun eq l) j
    simp only [observed,conjugated_label,power_top] at h
    exact mul_left_cancel (mul_right_cancel h)
  · intro c
    let val (j : Fin p) := (a^j.val).label i
    refine ⟨fun l k => (val (e.symm k))⁻¹ * c l (e.symm k) * val (e.symm k), ?_⟩
    funext l j
    simp only [observed,conjugated_label,power_top]
    have cancel : e.symm ((a.top^j.val)⁻¹ • i) = j := e.symm_apply_apply j
    rw [cancel]
    change val j * ((val j)⁻¹ * c l j * val j) * (val j)⁻¹ = _
    group

theorem exact_pair {A B C E : Type*} (f : A → C) (h : balanced f)
    (g : A → B → E) (hg : ∀ x, Function.Bijective (g x)) (c c' : C) (v v' : E) :
    Nat.card {z : A × B // (f z.1, g z.1 z.2) = (c,v)} =
      Nat.card {z : A × B // (f z.1, g z.1 z.2) = (c',v')} := by
  have one (u : C) (w : E) :
      Nat.card {z : A × B // (f z.1, g z.1 z.2) = (u,w)} = Nat.card {a // f a = u} := by
    let pr : {z : A × B // (f z.1, g z.1 z.2) = (u,w)} → {a // f a = u} :=
      fun x => ⟨x.val.1,(Prod.mk.inj x.property).1⟩
    have bij : Function.Bijective pr := by
      constructor
      · rintro ⟨⟨x,y⟩,hx⟩ ⟨⟨x',y'⟩,hy⟩ he
        have hxx : x = x' := congrArg Subtype.val he
        subst x'
        have hyy : y = y' := (hg x).injective
          ((Prod.mk.inj hx).2.trans (Prod.mk.inj hy).2.symm)
        subst y'
        rfl
      · rintro ⟨x,hx⟩
        obtain ⟨y,hy⟩ := (hg x).surjective w
        exact ⟨⟨(x,y), Prod.ext hx hy⟩,rfl⟩
    exact Nat.card_congr (Equiv.ofBijective pr bij)
  rw [one,one, fibers h c c']

variable [Finite I] [Finite D]

def tuple (t : T) (i : I) (d : ℕ) (s : (I → D) × (J → I → D)) :=
  (((Wr.mk s.1 t)^(d+1)).label i, observed (d+1) (Wr.mk s.1 t) i s.2)

theorem joint_law (t : T) (i : I) (d : ℕ)
    (noearly : ∀ j < d, (fun k : I => t⁻¹ • k)^[j+1] i ≠ i)
    (orbit : Function.Bijective (fun j : Fin (d+1) => (t^j.val)⁻¹ • i))
    (c c' : D) (v v' : J → Fin (d+1) → D) :
    Nat.card {z // tuple t i d z = (c,v)} = Nat.card {z // tuple t i d z = (c',v')} :=
  exact_pair _ (return_balanced t i d noearly)
    (fun a b => observed (d+1) (Wr.mk a t) i b)
    (fun a => entire_column (Wr.mk a t) i orbit) c c' v v'

#print axioms conjugated_label
#print axioms power_top
#print axioms return_balanced
#print axioms entire_column
#print axioms exact_pair
#print axioms joint_law
end Pair.Root
