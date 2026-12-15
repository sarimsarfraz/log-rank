module
public import LogRank.Heat.WeakLists

/-!
# Erasing all weak positions

The additivity error for the output and a residual changes by at most
two additivity errors when one input is removed. Telescoping this identity
combines the three comparisons in (8) into one induction proving (9).
-/

@[expose] public section
noncomputable section
namespace LogRank.Heat.Kernel
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G I Ω : Type} [Fintype G] [AddCommGroup G] [Fintype I] [DecidableEq I]
    [Fintype Ω] {η : Law G} {μ : Law Ω} {X Y : Ω → I → G} {A : Ω → G}
    {E : Ω → Prop} {K d : ℝ} {θ : Law G} (W : Kernel θ) (T : Grid)

theorem erase_error (t : ℕ) (u a x : G) :
    W.defect t (u-a) a ≤ W.defect t (u+x-a) a +
        W.defect t (u-a) x + W.defect t u x := by
  let e (v y : G) := W.D t y + W.D t v - W.D t (v+y)
  have he : e (u-a) a = e (u+x-a) a + e (u-a) x - e u x := by
    unfold e
    rw [sub_add_cancel,sub_add_cancel,show u-a+x = u+x-a by abel]
    ring
  change |e (u-a) a| ≤ |e (u+x-a) a| + |e (u-a) x| + |e u x|
  rw [he]
  exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)

theorem erase_average (n : ℕ) (u a x : G) :
    W.avgDefect T n (u-a) a ≤ W.avgDefect T n (u+x-a) a +
        W.avgDefect T n (u-a) x + W.avgDefect T n u x := by
  unfold avgDefect
  rw [← E_add,← E_add]
  exact T.law.E_mono fun _ _ => W.erase_error _ _ _ _

theorem full_error (h : WeakScale K d (Fintype.card I)) (ho : Oriented η θ)
    {m : ℕ} (hm : 1 ≤ m) (hc : Coupling η μ X Y)
    (he : K ^ (-(1/100:ℝ)) ≤ μ.prob E) (i₀ : I)
    (hy : ∀ x, 0 < μ x → E x → ∀ j, regular η K d (Y x j)) :
    (μ.condition E).E (fun x =>
      W.avgDefect T m ((∑ j, X x j) - Y x i₀) (Y x i₀)) ≤
        price T K d (Fintype.card I) := by
  have hE := (rpow_pos_of_pos h.K_pos _).trans_le he
  refine le_trans (le_of_eq ((μ.condition E).E_congr ?_))
    (W.partial_sum T h ho hm he hc.right hy (univ.erase i₀) (notMem_erase _ _))
  intro x hx
  have hm := ((μ.condition_pos_iff E hE x).mp hx).1
  rw [hc.same x hm,← sum_erase_add _ _ (mem_univ i₀),add_sub_cancel_right]

theorem erase_many (h : WeakScale K d (Fintype.card I)) (ho : Oriented η θ) {m : ℕ} (hm : 1 ≤ m)
    (he : K ^ (-(1/100:ℝ)) ≤ μ.prob E) (hX : μ.push X = η.samples I)
    (hx : ∀ x, 0 < μ x → E x → ∀ j, regular η K d (X x j))
    (ha : ∀ x, 0 < μ x → E x → regular η K d (A x))
    (hbase : (μ.condition E).E (fun x =>
      W.avgDefect T m ((∑ j, X x j) - A x) (A x)) ≤
        price T K d (Fintype.card I))
    (S : Finset I) (hw : ∀ i ∈ S, ∀ x, 0 < μ x → E x → weak μ X A K i x) :
    (μ.condition E).E (fun x =>
      W.avgDefect T m ((∑ j ∈ univ \ S, X x j) - A x) (A x)) ≤
        (1 + 2 * (S.card:ℝ)) * price T K d (Fintype.card I) := by
  induction S using Finset.induction_on with
  | empty => simpa using hbase
  | @insert i S hi ih =>
    let J := univ \ insert i S
    have hJ : i ∉ J := fun hj => (mem_sdiff.mp hj).2 (mem_insert_self _ _)
    have hu (x) : (∑ j ∈ J, X x j) + X x i = ∑ j ∈ univ \ S, X x j := by
      rw [show J = (univ \ S).erase i from sdiff_insert _ _ _]
      exact sum_erase_add _ _ (mem_sdiff.mpr ⟨mem_univ _,hi⟩)
    have h₁ := ih (fun j hj => hw j (mem_insert_of_mem hj))
    have h₂ := W.partial_sub T h ho hm he hX hx ha J hJ (hw i (mem_insert_self _ _))
    have h₃ := W.partial_sum T h ho hm he hX hx J hJ
    let f x := ∑ j ∈ J, X x j
    let g := W.avgDefect T m
    refine le_trans ((μ.condition E).E_mono
      (g := fun x => g ((∑ j ∈ univ \ S, X x j) - A x) (A x) +
        g (f x - A x) (X x i) + g (f x) (X x i)) ?_) ?_
    · intro x _
      rw [← hu x]
      exact W.erase_average T _ _ _ _
    rw [E_add,E_add,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)

theorem weak_defect (h : WeakScale K d (Fintype.card I)) (hT : T.Good K)
    (ho : Oriented η θ) {m : ℕ} (hm : 1 ≤ m) (hc : Coupling η μ X Y)
    (he : K ^ (-(1/100:ℝ)) ≤ μ.prob E) (J : Finset I) (i₀ : I)
    (hr : ∀ x, 0 < μ x → E x → ∀ j, regular η K d (X x j) ∧ regular η K d (Y x j))
    (hw : ∀ x, 0 < μ x → E x → ∀ i ∉ J, weak μ X (fun y => Y y i₀) K i x) :
    T.law.E (fun u => (μ.condition E).E (fun x =>
      W.defect (m * T.time u) ((∑ j ∈ J, X x j) - Y x i₀) (Y x i₀))) ≤ 1 := by
  have h₀ := W.full_error T h ho hm hc he i₀ (fun x hx hE j => (hr _ hx hE j).2)
  have h₁ := W.erase_many T h ho hm he hc.left
    (fun x hx hE j => (hr _ hx hE j).1) (fun x hx hE => (hr _ hx hE i₀).2)
    h₀ (univ \ J) (fun i hi x hx hE => hw x hx hE i (mem_sdiff.mp hi).2)
  rw [sdiff_sdiff_self_left,univ_inter] at h₁
  rw [E_comm]
  refine h₁.trans (le_trans ?_ (h.total_price hT))
  exact mul_le_mul_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_univ _)) zero_le_two) _) (h.price_nn T)

end LogRank.Heat.Kernel
