module
public import LogRank.MixedAnd.PrivateDegree.Rank

/-!
# Independent equations on a binary affine fiber

A minimal family of defining equations can be assigned arbitrary parity
values while preserving a second, fixed list of equations. The result
uses only the additive structure and the two possible parity values.
-/

@[expose] public section
noncomputable section
namespace LogRank.MixedInput.Affine
open Finset
open scoped Classical

variable {I G : Type} [AddCommGroup G] (N : I → G →+ ZMod 2)
  {E A B : Finset I} {z y w x : G}

def Same (E : Finset I) (z x : G) := ∀ i ∈ E, N i z = N i x

variable {N}

lemma Same.refl (N : I → G →+ ZMod 2) (E : Finset I) (z : G) : Same N E z z :=
  fun _ _ => rfl

lemma Same.restrict (h : Same N A z x) (hs : B ⊆ A) : Same N B z x :=
  fun i hi => h i (hs hi)

lemma Same.trans (h : Same N A z y) (h' : Same N A y x) : Same N A z x :=
  fun i hi => (h i hi).trans (h' i hi)

lemma Same.symm (h : Same N A z x) : Same N A x z :=
  fun i hi => (h i hi).symm

variable [DecidableEq I] (N)

/-- On the current domain, the shorter list B implies the entire list A. -/
def Defines (E : Finset I) (z : G) (A : Finset I) (y : G) (B : Finset I) :=
  B ⊆ A ∧ ∀ x, Same N E z x → Same N B y x → Same N A y x

def Essential (E : Finset I) (z : G) (B : Finset I) (y : G) :=
  ∀ i ∈ B, ∃ t, Same N E z t ∧ Same N (B.erase i) y t ∧ N i t ≠ N i y

variable {N}

lemma minimal (h : Defines N E z A y B) :
    ∃ S ⊆ B, Defines N E z A y S ∧ Essential N E z S y := by
  let D := B.powerset.filter (Defines N E z A y)
  obtain ⟨S,hs,hm⟩ := exists_min_image D card ⟨B,mem_filter.mpr
    ⟨mem_powerset.mpr Subset.rfl,h⟩⟩
  obtain ⟨hs,hdef⟩ := mem_filter.mp hs
  have hsb := mem_powerset.mp hs
  refine ⟨S,hsb,hdef,fun i hi => ?_⟩
  by_contra! hn
  have h' : Defines N E z A y (S.erase i) := by
    refine ⟨(erase_subset i S).trans hdef.1,fun x hx he => hdef.2 x hx ?_⟩
    intro j hj
    by_cases hji : j = i
    · subst j
      exact (hn x hx he).symm
    exact he j (mem_erase.mpr ⟨hji,hj⟩)
  exact (card_erase_lt_of_mem hi).not_ge (hm _ (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset _ _).trans hsb),h'⟩))

private lemma toggle {a b c d : ZMod 2} (h : a ≠ b) (h' : c ≠ d) : a + c - d = b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> first | contradiction | rfl

lemma Essential.realize (h : Essential N E z B y) (he : Same N E z w) (hb : Same N B y w)
    (g : G) (v : I → ZMod 2) : ∃ t, Same N E g t ∧ ∀ i ∈ B, N i t = v i := by
  suffices ∀ S ⊆ B, ∃ t, Same N E g t ∧ ∀ i ∈ S, N i t = v i from this B Subset.rfl
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨g,Same.refl N E g,by simp⟩
  | @insert i S hi ih =>
    intro hs
    obtain ⟨hi',hs'⟩ := insert_subset_iff.mp hs
    obtain ⟨t,ht,hv⟩ := ih hs'
    by_cases hn : N i t = v i
    · exact ⟨t,ht,fun j hj => (mem_insert.mp hj).elim (fun h => h.symm ▸ hn) (hv j)⟩
    obtain ⟨r,hr,hs,hd⟩ := h i hi'
    refine ⟨t+r-w,?_,?_⟩
    · intro j hj
      rw [map_sub,map_add,← hr j hj,← he j hj,add_sub_cancel_right,ht j hj]
    intro j hj
    rw [map_sub,map_add]
    rcases mem_insert.mp hj with rfl | hj
    · rw [← hb j hi']
      exact toggle hn hd
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    rw [← hs j (mem_erase.mpr ⟨hji,hs' hj⟩),← hb j (hs' hj),add_sub_cancel_right,hv j hj]


def Short (N : I → G →+ ZMod 2) (E : Finset I) (z : G) (A : Finset I) (y : G) (k : ℕ) :=
  ∃ B, Defines N E z A y B ∧ B.card ≤ k

variable {k : ℕ}

lemma Short.loss (h : Short N E z A y k) {E' : Finset I} (hee : E ⊆ E')
    (hw : Same N E' z w) (ha : Same N A y w) (hx : Same N E z x)
    (hno : ∀ t, Same N E' x t → ¬ Same N A y t) :
    ∃ S, Defines N E' z A y S ∧ S.card < k := by
  obtain ⟨B,hb,hc⟩ := h
  have hd : Defines N E' z A y B :=
    ⟨hb.1,fun u hu => hb.2 u (hu.restrict hee)⟩
  obtain ⟨S,hs,hd,he⟩ := minimal hd
  refine ⟨S,hd,?_⟩
  by_contra! hn
  have hsb := eq_of_subset_of_card_le hs (hc.trans hn)
  subst S
  obtain ⟨t,ht,h⟩ := he.realize hw (ha.restrict hb.1) x (fun i => N i y)
  exact hno t ht (hb.2 t (hx.trans (ht.restrict hee)) (fun i hi => (h i hi).symm))

variable [Fintype G]

def fiber (N : I → G →+ ZMod 2) (A : Finset I) (y : G) :=
  univ.filter (Same N A y)

lemma initial (z : G) (h : Fintype.card G ≤ (fiber N A y).card * 2^k) :
    Short N ∅ z A y k := by
  have h₀ : Defines N ∅ z A y A := ⟨Subset.rfl,fun _ _ h => h⟩
  obtain ⟨B,hb,hd,he⟩ := minimal h₀
  refine ⟨B,hd,?_⟩
  let C := fiber N A y
  have he' : Same N ∅ z y := by simp [Same]
  have hf (v : B → ZMod 2) : ∃ t, ∀ i : B, N i t = v i := by
    obtain ⟨t,_,ht⟩ := he.realize he' (Same.refl N B y) 0
      (fun i => if hi : i ∈ B then v ⟨i,hi⟩ else 0)
    exact ⟨t,fun i => by simpa [i.property] using ht i i.property⟩
  choose t ht using hf
  let e (p : C × (B → ZMod 2)) := p.1.val + t p.2
  have hi : Function.Injective e := by
    rintro ⟨x,u⟩ ⟨x',v⟩ h
    change x.val + t u = x'.val + t v at h
    have huv : u = v := by
      funext j
      have h' := congrArg (N j) h
      rw [map_add,map_add,← (mem_filter.mp x.property).2 _ (hb j.property),
        ← (mem_filter.mp x'.property).2 _ (hb j.property),ht u j,ht v j] at h'
      exact add_left_cancel h'
    subst v
    exact Prod.ext (Subtype.ext (add_right_cancel h)) rfl
  have hsize := (Fintype.card_le_of_injective e hi).trans h
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,ZMod.card] at hsize
  have hp : 0 < C.card := card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,Same.refl N A y⟩⟩
  by_contra! hn
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hn).not_ge
    (Nat.le_of_mul_le_mul_left hsize hp)

end LogRank.MixedInput.Affine
