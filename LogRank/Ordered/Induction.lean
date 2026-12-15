module
public import LogRank.Ordered.Scale
public import LogRank.Ordered.Rectangles
public import LogRank.Ordered.Pair
public import LogRank.Ordered.Bisection

/-! The vector path theorem from translation, alignment and detection. -/
@[expose] public section
noncomputable section
namespace LogRank.Ordered
open Finset
open scoped Classical

variable {X Y Z W : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n r t : ℕ} {E : Type} [AddCommGroup E] {s : ℕ → X → Y → E}

variable {w : Test E} {D i j u v : ℕ}

theorem VectorSteps.direct (hs : VectorSteps s m c) (h : l+n ≤ m) :
    BobProtocol (delta s l (l+n)) (n*c) := by
  induction n with
  | zero =>
    rw [Nat.add_zero,show delta s l l = fun _ _ => 0 from funext fun _ => funext fun _ => sub_self _]
    exact .leaf (fun _ => 0) _
  | succ n ih =>
    rw [Nat.succ_mul]
    have hd := ((hs (l+n) (by omega)).pair (ih (by omega))).map (fun p _ => p.1+p.2)
    convert hd using 1
    funext x y
    rw [Nat.add_succ,delta,delta,sub_add_sub_cancel]

theorem VectorSteps.any (hs : VectorSteps s m c) (hl : l ≤ r) (hr : r ≤ m) :
    BobProtocol (delta s l r) (m*c) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hl
  exact (hs.direct hr).mono (Nat.mul_le_mul_right _ (by omega))

lemma Lower.mono (h : Lower w s m k D) (he : D ≤ n) : Lower w s m k n :=
  fun _ _ hl hr S T hq => (h _ _ hl hr S T hq).mono he

lemma single (hw : Rules w s m d) (D : ℕ) : Lower w s m 2 D := by
  intro l r hl _ S T hq
  refine ⟨_,.leaf (fun _ => 0) _,?_⟩
  intro x hx y hy
  symm
  apply sub_eq_zero.mpr
  by_contra he
  let τ : Times l r 2 := ![⟨l,mem_Icc.mpr ⟨le_rfl,hl⟩⟩,⟨r,mem_Icc.mpr ⟨hl,le_rfl⟩⟩]
  exact hq x hx y hy ⟨τ,(hw.pair _).mpr (Ne.symm he)⟩

variable [Fintype X] [Fintype Y] [Module ℝ E]

/-- A bound satisfying the base case, one induction inequality and the
direct protocol above the cutoff suffices for every admissible test. -/
theorem recurrence {F : ℕ → ℕ}
    (pair : 102*d*((2*d+3)*(4*d+8)+d) ≤ F 2)
    (next : ∀ j, 3 ≤ j → j ≤ d →
       102*d*((2*d+3)*price j d (F (j-1))+d) ≤ F j)
    (direct : ∀ j, d < j → m*c ≤ F j)
    (hw : Rules w s m d) (hs : VectorSteps s m c) (hd : size m c ≤ d)
    (hk : 1 ≤ k) : Lower w s m (k+1) (F k) := by
  have hc : c ≤ d := by unfold size at hd; omega
  induction k, hk using Nat.le_induction with
  | base => exact single hw _
  | succ k hk ih =>
    by_cases hkd : k+1 ≤ d
    · by_cases h₁ : k = 1
      · subst k
        exact (step hw hs hd le_rfl hkd (by omega) (two hw hs hd)).mono pair
      have hh : 3 ≤ k+1 := by omega
      have h₀ := high hw hd hh hkd ih
      exact (step hw hs hd (by omega) hkd
        (hc.trans (price_lower (by omega))) h₀).mono (next _ hh hkd)
    exact fun _ _ hl hr S T _ =>
      ((hs.any hl hr).mono (direct _ (by omega))).on S T

theorem solution (hw : Rules w s m d) (hs : VectorSteps s m c) (hd : size m c ≤ d)
    (hk : 1 ≤ k) : Lower w s m (k+1) (bill d k) :=
  recurrence (bill_pair ((size_pos m c).trans hd)) (fun _ => bill_high)
    (fun _ => bill_direct hd) hw hs hd hk

theorem protocol (hw : Rules w s m (size m c)) (hs : VectorSteps s m c)
    (h₀ : ∀ x y, s 0 x y = 0) (hk : 1 ≤ k) (hq : Quiet w s (k+1) 0 m univ univ) :
    BobProtocol (s m) (bill (size m c) k) := by
  have hh := (solution hw hs le_rfl hk 0 m (Nat.zero_le _) le_rfl univ univ hq).univ
  have he : delta s 0 m = s m := by funext x y; simp [delta,h₀]
  rwa [he] at hh

end LogRank.Ordered
