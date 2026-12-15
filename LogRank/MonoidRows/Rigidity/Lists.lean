module
public import LogRank.MonoidRows.Strong
public import LogRank.Stretched.Strong

/-!
# Short lists determined by all but one coordinate

Use the same erased-position forecast for every output index. For a
weak output an entropy bound pays for a short list, while a strong
output rarely belongs to any short list with this dependence.
-/

@[expose] public section
noncomputable section
namespace LogRank.MonoidRows.Rigidity
open Entropy Entropy.Law Heat Finset Real Stretched
open scoped Classical

variable {G I : Type} [Fintype G] [AddCommMonoid G] [Fintype I] [DecidableEq I]
  {η : Law G} {K L : ℝ} {d D : ℕ}

theorem prob_strong_list (η : Law G) (K : ℝ) (i j : I)
    (P : (I → G) → Finset G) {A : ℝ}
    (hP : ∀ x y, (∀ k, k ≠ i → x k = y k) → P x = P y) (hc : ∀ x, ((P x).card : ℝ) ≤ A)
    (hk : 1 ≤ K) :
    (draw η I).prob (fun t => i ∈ J η K t.1 (t.2 j) ∧ t.2 j ∈ P t.1) ≤
      A * K ^ (-(1/50:ℝ)) := by
  refine le_trans ?_ (rare_list (draw η I) (view Prod.fst (univ.erase i))
    (fun t => t.2 j) (fun t => P t.1) (rpow_nonneg (zero_le_one.trans hk) _) ?_ (fun t => hc t.1))
  · refine prob_mono_on _ fun t ht h => ⟨?_,h.2⟩
    rw [F_given_erase η i j ht]
    exact (mem_filter.mp h.1).2
  intro x y h
  exact hP _ _ fun k hk => congrFun h ⟨k,mem_erase.mpr ⟨hk,mem_univ _⟩⟩

def weakList (η : Law G) (L : ℝ) (i : I) (x : I → G) : Finset G :=
  univ.filter fun a => exp (-L) ≤ F η (Fintype.card I) (rest x i) a

lemma weakList_depends (i : I) (x y : I → G) (he : ∀ k, k ≠ i → x k = y k) :
    weakList η L i x = weakList η L i y := by
  have ht : rest x i = rest y i := sum_congr rfl fun k hk => he k (mem_erase.mp hk).1
  rw [weakList,weakList,ht]

lemma weakList_card (i : I) (x : I → G) : ((weakList η L i x).card:ℝ) ≤ exp L := by
  have hn : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  let f := F η (Fintype.card I) (rest x i)
  have ht : ∑ a, f a ≤ 1 := by
    unfold f F
    rw [← Law.E_sum]
    refine η.E_le_of_forall_le fun z _ => ?_
    rcases (MonoidHeat.walk η (Fintype.card I)).nn (rest x i + z) |>.eq_or_lt with h|h
    · simp [p,← h]
    exact (p_total η hn h).le
  let S := weakList η L i x
  have hs : S.card * exp (-L) ≤ ∑ a ∈ S, f a := by
    simpa using sum_le_sum (s := S) (f := fun _ => exp (-L)) (g := f)
      (fun _ ha => (mem_filter.mp ha).2)
  have hh := hs.trans ((sum_le_univ_sum_of_nonneg (F_nn η _ _)).trans ht)
  rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)] at hh
  exact hh

theorem weakList_miss (h : Scale d D (Fintype.card I) K L) (hs : small η K d)
    (hb : MonoidHeat.WeakBound η K d) (i j : I) :
    (draw η I).prob (fun t =>
      i ∉ J η K t.1 (t.2 j) ∧ t.2 j ∉ weakList η L i t.1) ≤ 2 * exp (-L/2) := by
  refine le_trans ?_ (tail_view h (coupling η I) hs hb le_rfl (by linarith only [h.Lpos])
    (univ.erase i) j)
  refine prob_mono_on _ fun t ht hbad => ⟨?_,?_⟩
  · intro k hk
    have he : k = i := by simpa using hk
    subst k
    exact (erase_weak K i j ht).mpr hbad.1
  rw [F_given_erase η i j ht]
  exact lt_of_not_ge fun hh => hbad.2 (mem_filter.mpr ⟨mem_univ _,hh⟩)

end LogRank.MonoidRows.Rigidity
