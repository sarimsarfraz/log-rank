module
public import LogRank.ShortMoves.Spec

/-! A witness for the central sign uses one extreme entry or three adjacent entries. -/
@[expose] public section
noncomputable section
namespace LogRank.ShortMoves
open Finset
open scoped Classical Pointwise

variable {P Q X Y : Type} {I : X → Type} {J : Y → Type}


open LogRank

theorem Balanced.antichain [∀ x, Fintype (I x)]
    {f : P → Q → Bool} {a : X → P} {m : ∀ x, I x → P}
    (h : Balanced f a m) : Antichain f a m := by
  constructor
  · intro x y
    obtain ⟨w,_,hw⟩ := h x
    by_contra! hh
    simpa [hh] using hw y
  intro x y z hyz i hi
  obtain ⟨w,hp,hw⟩ := h x
  by_contra he
  have ht : (∑ j, if f (m x j) y ≠ f (a x) y then w j else 0) <
      ∑ j, if f (m x j) z ≠ f (a x) z then w j else 0 := by
    refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _,?_⟩
    · by_cases hj : f (m x j) y ≠ f (a x) y
      · rw [ite_eq_left hj,ite_eq_left (hyz j hj)]
      rw [ite_eq_right hj]
      split <;> first | exact (hp j).le | exact le_rfl
    rw [ite_eq_right (not_not.mpr he),ite_eq_left hi]
    exact hp i
  rw [hw,hw] at ht
  exact (lt_irrefl _ ht)

theorem Antichain.swap {f : P → Q → Bool} {a : X → P} {m : ∀ x, I x → P}
    (h : Antichain f a m) {x : X} {y z : Q} (i : I x)
    (h₁ : f (m x i) y ≠ f (a x) y) (h₂ : f (m x i) z = f (a x) z) :
    ∃ j, f (m x j) z ≠ f (a x) z ∧ f (m x j) y = f (a x) y := by
  by_contra! he
  exact h.2 x z y (fun j hj h' => he j hj h') i h₁ h₂

def cell (c r s t : Bool) : ℝ := (sign c - sign r - sign s + sign t) / 2

lemma cell_range (c r s t : Bool) :
    cell c r s t ∈ ({-2,-1,0,1,2} : Finset ℝ) := by
  cases c <;> cases r <;> cases s <;> cases t <;> norm_num [cell,sign]

lemma twice {r s t : Bool} (h : r ≠ s) (h' : t ≠ r) : t = s := by
  cases r <;> cases s <;> cases t <;> simp_all

lemma cell_corners {c r s t : Bool} (hr : r ≠ c) (ht : t ≠ r) :
    (s ≠ c → cell c r s t = 2*sign c) ∧
      (s = c → cell c r s t = sign c) := by
  cases c <;> cases r <;> cases s <;> cases t <;> norm_num [cell,sign] at *

lemma cell_down {c r s t : Bool} (hr : r = c) (hs : s = c) (ht : t ≠ s) :
    cell c r s t = -sign c := by
  subst r s
  cases c <;> cases t <;> norm_num [cell,sign] at *

lemma cell_right {c r s t : Bool} (hr : r = c) (hs : s ≠ c) (ht : t = r) :
    cell c r s t = sign c := by
  subst t r
  cases c <;> cases s <;> norm_num [cell,sign] at *

lemma extreme {c r s t z : Bool} (h : cell c r s t = 2 * sign z) : c = z := by
  cases c <;> cases r <;> cases s <;> cases t <;> cases z <;> norm_num [cell,sign] at *

lemma negative {c r s t z : Bool} (hz : c ≠ z) (h : cell c r s t = sign z) :
    r = c ∧ s = c := by
  cases c <;> cases z <;> cases r <;> cases s <;> cases t <;> norm_num [cell,sign] at *

lemma excluded {c t z : Bool} (hz : c ≠ z) : cell c c c t ≠ -sign z := by
  cases c <;> cases z <;> cases t <;> norm_num [cell,sign] at *

variable (f : P → Q → Bool) (a : X → P) (b : Y → Q)
  (m : ∀ x, I x → P) (n : ∀ y, J y → Q)

theorem sound (x : X) (y : Y) (c : Bool)
    (h : Witness (fun i j => difference f a b m n ⟨x,i⟩ ⟨y,j⟩) (sign c)) :
    f (a x) (b y) = c := by
  change Witness (fun i j => cell (f (a x) (b y)) (f (m x i) (b y))
    (f (a x) (n y j)) (f (m x i) (n y j))) (sign c) at h
  rcases h with ⟨_,_,h⟩ | ⟨i,j,i',j',h₁,h₂,h₃⟩
  · exact extreme h
  by_contra hz
  dsimp only at h₁
  rw [(negative hz h₃).1,(negative hz h₂).2] at h₁
  exact excluded hz h₁

theorem complete (hr : Antichain f a m) (hc : Antichain (flip f) b n) (x : X) (y : Y) :
    Witness (fun i j => difference f a b m n ⟨x,i⟩ ⟨y,j⟩) (sign (f (a x) (b y))) := by
  obtain ⟨i',hi'⟩ := hr.1 x (b y)
  obtain ⟨j,hj⟩ := hc.1 y (m x i')
  by_cases hb : f (a x) (n y j) = f (a x) (b y)
  · have he := (cell_corners hi' hj).2 hb
    obtain ⟨i,hi,hi₀⟩ := hr.swap i' hi'
      ((twice hi' hj).trans hb.symm)
    obtain ⟨j',hj',hj₀⟩ := hc.swap (y := m x i) (z := a x) j
      (show f (m x i) (n y j) ≠ f (m x i) (b y) from by rw [hi₀,← hb]; exact hi) hb
    exact Or.inr ⟨i,j,i',j',cell_down hi₀ hb hi,he,cell_right hi₀ hj' hj₀⟩
  exact Or.inl ⟨i',j,(cell_corners hi' hj).1 hb⟩

theorem certificate : Certificate := by
  intro P Q X Y I J f a b m n hr hc x y c
  exact ⟨sound f a b m n x y c,fun h => h ▸ complete f a b m n hr hc x y⟩

end LogRank.ShortMoves
