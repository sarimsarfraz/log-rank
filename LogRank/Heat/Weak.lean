module
public import LogRank.Heat.WeakErase
public import LogRank.Heat.ShortLower
public import LogRank.Heat.ShortSpec

/-!
# Entropy after deleting weak positions

The side information may be any observation determining the sum of
the undeleted coordinates on the retained event. The original coupling
can be arbitrary subject to the two product marginals and common sum.
-/

@[expose] public section
noncomputable section

namespace LogRank.Heat
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G I Ω B : Type} [Fintype G] [AddCommGroup G] [Fintype I] [DecidableEq I]
    [Fintype Ω] {η θ : Law G} {μ : Law Ω} {X Y : Ω → I → G} {A : Ω → G}
    {E : Ω → Prop} {K d : ℝ} {T : Grid}

omit [AddCommGroup G] in
theorem coordinate_law (h : μ.push X = η.samples I) (i : I) :
    μ.push (fun x => X x i) = η := by
  have he := push_tensor_coord (fun _ : I => η) i
  rw [tensor_const,← h,push_comp] at he
  exact he

omit [AddCommGroup G] in
theorem conditioned_coordinate (hK : 0 < K) (he : K ^ (-(1/100:ℝ)) ≤ μ.prob E)
    (h : μ.push X = η.samples I) (i : I) (a : G) :
    (μ.condition E).push (fun x => X x i) a ≤ K ^ (1/100:ℝ) * η a := by
  have hp := (rpow_pos_of_pos hK _).trans_le he
  rw [rpow_neg hK.le] at he
  have hd (x) := (μ.condition_dom E hp x).trans
    (mul_le_mul_of_nonneg_right ((inv_le_comm₀ hp (rpow_pos_of_pos hK _)).mpr he) (μ.nn x))
  have hu := push_dom hd (fun x => X x i) a
  rwa [coordinate_law h i] at hu

/-- The information estimate and a pointwise recovery inequality
suffice uniformly over all admissible conditioning events. -/
theorem Kernel.short_truncH (W : Kernel θ) (h : WeakScale K d (Fintype.card I))
    (hT : T.Good K) (ho : Oriented η θ) (hc : Coupling η μ X Y)
    (he : K ^ (-(1/100:ℝ)) ≤ μ.prob E) (J : Finset I) (i₀ : I)
    (hr : ∀ x, 0 < μ x → E x → ∀ j, regular η K d (X x j) ∧ regular η K d (Y x j))
    (hw : ∀ x, 0 < μ x → E x → ∀ i ∉ J, weak μ X (fun y => Y y i₀) K i x)
    (F : Ω → B) (hf : ∀ x y, 0 < μ x → E x → 0 < μ y → E y → F x = F y →
      (∑ j ∈ J, X x j) = ∑ j ∈ J, X y j)
    (hl : ∀ u, truncH (μ.condition E) F (fun x => Y x i₀) (log K/10) ≤
      info (μ.condition E) F (fun x => (W.p (T.time u)).shift (Y x i₀)) + 4) :
    truncH (μ.condition E) F (fun x => Y x i₀) (log K/10) ≤
      1000 * d * log (2 * (↑(max 1 J.card):ℝ)) := by
  let m := max 1 J.card
  have hm : 1 ≤ m := le_max_left _ _
  have h' := h.shrink hm (max_le h.count J.card_le_univ)
  let ν := μ.condition E
  let a (x) := Y x i₀
  let b (x) := (∑ j ∈ J, X x j) - Y x i₀
  have hab (x) : a x + b x = ∑ j ∈ J, X x j := add_sub_cancel _ _
  have he' (x) : 0 < ν x → 0 < μ x ∧ E x :=
    (μ.condition_pos_iff E ((rpow_pos_of_pos h.K_pos _).trans_le he) x).mp
  have hfix (x y) (hx : 0 < ν x) (hy : 0 < ν y) (hxy : F x = F y) : a x + b x = a y + b y := by
    rw [hab,hab]
    exact hf x y (he' _ hx).1 (he' _ hx).2 (he' _ hy).1 (he' _ hy).2 hxy
  have ha : ν.E (fun x => W.D 1 (a x)) ≤ 3 * d * log K :=
    ν.E_le_of_forall_le fun x hx => W.D_regular h ho
      (hr x (he' _ hx).1 (he' _ hx).2 i₀).2
  have hb : ν.E (fun x => W.D 1 (a x + b x)) ≤ 3 * m * d * log K := by
    refine ν.E_le_of_forall_le fun x hx => ?_
    rw [hab]
    exact W.D_regular_sum h ho (X x) (fun i => (hr x (he' _ hx).1 (he' _ hx).2 i).1) J (le_max_right _ _)
  have hu := W.asymmetric_average ν F a b T hm (h'.count_le hT) hfix
  have hd := W.weak_defect T h hT ho hm hc he J i₀ hr hw
  refine le_trans (T.law.le_E_of_forall_le (f := fun u =>
    info ν F (fun x => (W.p (T.time u)).shift (a x)) + 4) (fun u _ => hl u)) ?_
  rw [E_add,E_const]
  exact (add_le_add_left hu _).trans (h'.terms hT ha hb hd)


/-- The support-size estimate is required only on the *noise* reference.
The generators witnessing high affinity belong to S−S throughout. -/
theorem short_of_oriented (η θ : Law G) (ho : Oriented η θ) {S U : Finset G} {d' : ℝ}
    (hK : 1 ≤ K) (hl : 1000 ≤ log K) (hd : 1 ≤ d) (hd' : d' ≤ log K)
    (hs : ∀ x, 0 < η x → x ∈ S) (hu : ∀ x, 0 < θ x → x ∈ U)
    (hcard : (U.card:ℝ) ≤ K^d') (hnf : NoFold η S K) : ShortBound η K d := by
  intro Ω I _ _ _ μ X Y E J i₀ hc hn he hr hw
  let _ : Nonempty I := ⟨i₀⟩
  have h : WeakScale K d (Fintype.card I) := ⟨hK,hl,hd,Fintype.card_pos,hn⟩
  obtain ⟨T,hT⟩ := good_grid hK (by linarith)
  let W := kernel θ
  have hdom := conditioned_coordinate h.K_pos he hc.right i₀
  constructor
  · refine W.short_truncH h hT ho hc he J i₀ hr hw _ (fun _ _ _ _ _ _ h => h) ?_
    exact fun u => W.short_recovery _ _ _ hK hl hd' (hT.time_upper u) hs hu hcard hnf hdom
  refine W.short_truncH h hT ho hc he J i₀ hr hw _ ?_ ?_
  · intro x y _ _ _ _ heq
    exact sum_congr rfl fun i hi => congrFun heq ⟨i,hi⟩
  exact fun u => W.short_recovery _ _ _ hK hl hd' (hT.time_upper u) hs hu hcard hnf hdom

theorem short_cost_le (hd : 0 ≤ d) {m n : ℕ} (hn : 1 ≤ n) (hmn : m ≤ n) :
    1000 * d * log (2 * (↑(max 1 m):ℝ)) ≤ 1000 * d * log (2 * (n:ℝ)) := by
  have hm : (0:ℝ) < ↑(max 1 m) := Nat.cast_pos.mpr (le_max_left 1 m)
  exact mul_le_mul_of_nonneg_left (log_le_log (by positivity)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (max_le hn hmn)) zero_le_two)) (by positivity)

/-- The information estimate and a pointwise recovery inequality
suffice uniformly over all admissible conditioning events. -/
theorem Kernel.weak_truncH (W : Kernel η) (h : WeakScale K d (Fintype.card I))
    (hT : T.Good K) (hs : ∀ a, η (-a) = η a) (hc : Coupling η μ X Y)
    (he : K ^ (-(1/100:ℝ)) ≤ μ.prob E) (J : Finset I) (i₀ : I)
    (hr : ∀ x, 0 < μ x → E x → ∀ j, regular η K d (X x j) ∧ regular η K d (Y x j))
    (hw : ∀ x, 0 < μ x → E x → ∀ i ∉ J, weak μ X (fun y => Y y i₀) K i x)
    (F : Ω → B) (hf : ∀ x y, 0 < μ x → E x → 0 < μ y → E y → F x = F y →
      (∑ j ∈ J, X x j) = ∑ j ∈ J, X y j)
    (hl : ∀ u, truncH (μ.condition E) F (fun x => Y x i₀) (log K/10) ≤
      info (μ.condition E) F (fun x => (W.p (T.time u)).shift (Y x i₀)) + 4) :
    truncH (μ.condition E) F (fun x => Y x i₀) (log K/10) ≤
      1000 * d * log (2 * (Fintype.card I:ℝ)) := by
  have ho : Oriented η η := ⟨fun a => by linarith [η.nn a],
    fun a => by rw [hs]; linarith [η.nn a]⟩
  exact (W.short_truncH h hT ho hc he J i₀ hr hw F hf hl).trans
    (short_cost_le h.d_pos.le h.count J.card_le_univ)

theorem ShortBound.weak (hs : ShortBound η K d) (hd : 0 ≤ d) : WeakBound η K d := by
  intro Ω I _ _ _ μ X Y E J i₀ hc hn he hr hw
  let _ : Nonempty I := ⟨i₀⟩
  have h := short_cost_le hd Fintype.card_pos J.card_le_univ
  obtain ⟨h₁,h₂⟩ := hs Ω I μ X Y E J i₀ hc hn he hr hw
  exact ⟨h₁.trans h,h₂.trans h⟩

/-- The symmetric-law bound expressed in terms of the full tuple length. -/
theorem weak_bound (η : Law G) {S : Finset G} {K d : ℝ}
    (hK : 1 ≤ K) (hl : 1000 ≤ log K) (hd : 1 ≤ d) (hd' : d ≤ log K)
    (hsym : ∀ a, η (-a) = η a) (hs : ∀ x, 0 < η x → x ∈ S)
    (hcard : (S.card:ℝ) ≤ K^d) (hnf : NoFold η S K) : WeakBound η K d := by
  have ho : Oriented η η := ⟨fun a => by linarith [η.nn a],
    fun a => by rw [hsym]; linarith [η.nn a]⟩
  exact (short_of_oriented η η ho hK hl hd hd' hs hs hcard hnf).weak (zero_le_one.trans hd)

end LogRank.Heat
