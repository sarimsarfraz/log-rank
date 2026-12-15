module
public import LogRank.MonoidHeat.Moments
public import LogRank.MonoidHeat.Spec
public import LogRank.Heat.WeakScale

/-!
# Inserting one weak coordinate

The list of possible target letters and the partial sum depend only on
the remaining coordinates. Pay for all proposals using the unconditional
product law before dividing by the event probability.
-/

@[expose] public section
noncomputable section
namespace LogRank.MonoidHeat
open Entropy Finset Real
open Heat (candidates candidates_card candidates_update weak weak_iff)
open scoped Classical

def charge (K B : ℝ) : ℝ :=
  K ^ (1/100:ℝ) * (K ^ (1/50:ℝ) * (2*B / K^(1/2:ℝ)))

variable {M I Ω : Type} [Fintype M] [AddCommMonoid M] [Fintype I]
  [DecidableEq I] [Fintype Ω] {μ : Law Ω} {X : Ω → I → M} {A : Ω → M} {E : Ω → Prop}
  (η : Law M) (s : ℕ) (f : M → M → ℝ) {K B : ℝ}

def obs (a u : M) : ℝ := (p η s).E fun w => f a (u+w)

def jump (a u x : M) : ℝ := |obs η s f a (u+x) - obs η s f a u|

lemma jump_bound (hK : 0 < K) (hs : K ≤ (s:ℝ)) (hf : ∀ a u, |f a u| ≤ B) (a u : M) :
    η.E (jump η s f a u) ≤ 2*B / K^(1/2:ℝ) := by
  unfold jump obs
  simpa only [add_assoc] using
    insertion η hK hs (fun w => f a (u+w)) (fun x => hf a _)

variable {η s f}

theorem one_insertion (hK : 0 < K) (hs : K ≤ (s:ℝ)) (hf : ∀ a u, |f a u| ≤ B)
    (hX : μ.push X = η.samples I) (he : K ^ (-(1/100:ℝ)) ≤ μ.prob E)
    (i : I) (hw : ∀ x, 0 < μ x → E x → weak μ X A K i x)
    (u : (I → M) → M) (hu : ∀ z a, u (Function.update z i a) = u z) :
    (μ.condition E).E (fun x => jump η s f (A x) (u (X x)) (X x i)) ≤ charge K B := by
  let C := candidates μ X A K i
  let cost (z : I → M) := ∑ a ∈ C z, jump η s f a (u z) (z i)
  have hp := (rpow_pos_of_pos hK _).trans_le he
  have hd (x) : μ.condition E x ≤ K ^ (1/100:ℝ) * μ x := by
    rw [rpow_neg hK.le] at he
    refine (μ.condition_dom _ hp x).trans (mul_le_mul_of_nonneg_right ?_ (μ.nn _))
    exact (inv_le_comm₀ hp (rpow_pos_of_pos hK _)).mpr he
  have hB := (abs_nonneg _).trans (hf 0 0)
  calc
    _ ≤ (μ.condition E).E (fun x => cost (X x)) := by
      refine (μ.condition E).E_mono fun x hx => ?_
      obtain ⟨hx,hE⟩ := (μ.condition_pos_iff _ hp x).mp hx
      exact single_le_sum (f := fun a => jump η s f a (u (X x)) (X x i))
        (fun _ _ => abs_nonneg _) ((weak_iff μ X A).mp (hw x hx hE))
    _ ≤ K ^ (1/100:ℝ) * μ.E (fun x => cost (X x)) :=
      (μ.condition E).E_dom μ hd (fun _ => sum_nonneg fun _ _ => abs_nonneg _)
    _ ≤ _ := by
      rw [← Law.E_push μ X cost,hX,← Law.tensor_const,Law.E_tensor_update _ i]
      refine mul_le_mul_of_nonneg_left (Law.E_le_of_forall_le _ fun z _ => ?_) (by positivity)
      simp only [cost,C,candidates_update,hu,Function.update_self,Law.E_sum_finset]
      refine (sum_le_sum fun a _ => jump_bound η s f hK hs hf a (u z)).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (candidates_card μ X A hK i z) (by positivity)


lemma path_charge (hK : 0 < K) (hs : K ≤ (s:ℝ)) (hf : ∀ a u, |f a u| ≤ B)
    (hX : μ.push X = η.samples I) (he : K ^ (-(1/100:ℝ)) ≤ μ.prob E)
    (J : Finset I) (hw : ∀ x, 0 < μ x → E x → ∀ i ∉ J, weak μ X A K i x) :
    |(μ.condition E).E (fun x => obs η s f (A x) (∑ i, X x i)) -
      (μ.condition E).E (fun x => obs η s f (A x) (∑ i ∈ J, X x i))| ≤
      Fintype.card I * charge K B := by
  let F (S : Finset I) := (μ.condition E).E (fun x => obs η s f (A x) (∑ i ∈ S, X x i))
  have hstep (S : Finset I) (i : I) (hi : i ∉ S) (hj : i ∉ J) :
      |F (insert i S) - F S| ≤ charge K B := by
    let u (z : I → M) := ∑ j ∈ S, z j
    have hu (z : I → M) (a : M) : u (Function.update z i a) = u z := by
      refine sum_congr rfl fun j hj' => Function.update_of_ne ?_ _ _
      exact fun he => hi (he ▸ hj')
    have hv (x : Ω) : ∑ j ∈ insert i S, X x j = u (X x) + X x i := by
      rw [sum_insert hi,add_comm]
    unfold F
    simp only [hv]
    rw [← Law.E_sub]
    exact ((μ.condition E).abs_E_le _).trans
      (one_insertion hK hs hf hX he i (fun x hx h => hw x hx h i hj) u hu)
  have aux (T : Finset I) (ht : Disjoint T J) : |F (T ∪ J) - F J| ≤ T.card * charge K B := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      obtain ⟨hj,ht'⟩ := disjoint_insert_left.mp ht
      rw [insert_union, card_insert_of_notMem hi, Nat.cast_succ, add_mul, one_mul, add_comm]
      exact (abs_sub_le _ (F (T ∪ J)) _).trans
        (add_le_add (hstep _ i (fun h => (mem_union.mp h).elim hi hj) hj) (ih ht'))
  have hB := (abs_nonneg _).trans (hf 0 0)
  have hh := aux (univ \ J) sdiff_disjoint
  rw [sdiff_union_of_subset (subset_univ J)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _))
    (by unfold charge; positivity))

omit [AddCommMonoid M] in
lemma output_weak (hK : 1 ≤ K) (X : Ω → I → M) (i₀ : I)
    (x : Ω) (hx : 0 < μ x) (i : I) (hi : i ∉ ({i₀} : Finset I)) :
    weak μ X (fun y => X y i₀) K i x := by
  let F := Heat.view X (univ.erase i)
  have hm : i₀ ∈ univ.erase i :=
    mem_erase.mpr ⟨Ne.symm (fun h => hi (mem_singleton.mpr h)), mem_univ _⟩
  have he : (Heat.posterior μ F x).push (fun y => X y i₀) = Law.atom (X x i₀) := by
    apply Law.ext_E
    intro g
    rw [Law.E_push, Law.atom_E]
    refine (Heat.posterior μ F x).E_congr (g := fun _ => g (X x i₀)) ?_ |>.trans
      (Law.E_const _ _)
    intro y hy
    exact congrArg g (congrFun ((Heat.posterior_pos_iff μ F hx y).mp hy).2 ⟨i₀,hm⟩)
  unfold weak
  rw [he]
  simpa [Law.atom] using rpow_le_one_of_one_le_of_nonpos hK (by norm_num : -(1/50:ℝ) ≤ 0)


/-- Compare the two noisy predictions without coupling their noise.
The common total allows the two insertion paths to meet exactly. -/
theorem insert_both {Y : Ω → I → M}
    (hK : 1 ≤ K) (hs : K ≤ (s:ℝ)) (hf : ∀ a u, |f a u| ≤ B)
    (hc : Coupling η μ X Y) (he : K ^ (-(1/100:ℝ)) ≤ μ.prob E)
    (J : Finset I) (i₀ : I) (hw : ∀ x, 0 < μ x → E x → ∀ i ∉ J,
      weak μ X (fun y => Y y i₀) K i x) :
    |(μ.condition E).E (fun x => obs η s f (Y x i₀) (∑ i ∈ J, X x i)) -
      (μ.condition E).E (fun x => obs η s f (Y x i₀) (Y x i₀))| ≤
      2 * Fintype.card I * charge K B := by
  have hp := zero_lt_one.trans_le hK
  have h₁ := path_charge hp hs hf hc.left he J hw
  have h₂ := path_charge hp hs hf hc.right he {i₀}
    (fun x hx _ => output_weak hK Y i₀ x hx)
  have heq :
      (μ.condition E).E (fun x => obs η s f (Y x i₀) (∑ i, X x i)) =
      (μ.condition E).E (fun x => obs η s f (Y x i₀) (∑ i, Y x i)) := by
    refine (μ.condition E).E_congr fun x hx => ?_
    have hx' := ((μ.condition_pos_iff _ ((rpow_pos_of_pos hp _).trans_le he) x).mp hx).1
    rw [hc.same x hx']
  rw [abs_sub_comm,heq] at h₁
  simp only [sum_singleton] at h₂
  rw [mul_assoc,two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

end LogRank.MonoidHeat
