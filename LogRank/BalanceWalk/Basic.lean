module
public import LogRank.Balance.Fields

/-!
# Insertions into ordinary finite walks

A letter added to a t-step walk is compared with a (t+1)-step walk,
and a pair with a (t+2)-step walk. These reference measures dominate
the corresponding insertions on support, even in a noncancellative
monoid. No regularization of the walk is needed.
-/
@[expose] public section
noncomputable section
namespace LogRank.BalanceWalk
open Entropy Entropy.Law Balance MonoidHeat Finset Real
open scoped Classical

variable {N : ℕ} {f g : ℕ → ℝ}

lemma avg_mono (h : ∀ i < N, f i ≤ g i) : avg N f ≤ avg N g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i hi => h i (mem_range.mp hi)) (by positivity)

lemma avg_const (hn : 0 < N) (c : ℝ) : avg N (fun _ => c) = c := by
  rw [avg,sum_const,card_range,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]

lemma avg_nonneg (hf : ∀ i < N, 0 ≤ f i) : 0 ≤ avg N f :=
  div_nonneg (sum_nonneg fun i hi => hf i (mem_range.mp hi)) (by positivity)

lemma avg_le (hn : 0 < N) {c : ℝ} (h : ∀ i < N, f i ≤ c) : avg N f ≤ c :=
  (avg_mono h).trans_eq (avg_const hn c)

lemma avg_sub (N : ℕ) (f g : ℕ → ℝ) :
    avg N (fun i => f i - g i) = avg N f - avg N g := by
  rw [avg,avg,avg,sum_sub_distrib,sub_div]

variable {M : Type} [Fintype M]

lemma E_avg (θ : Law M) (N : ℕ) (f : ℕ → M → ℝ) :
    θ.E (fun a => avg N (fun i => f i a)) = avg N (fun i => θ.E (f i)) := by
  simp only [avg,div_eq_mul_inv,E_mul_right,E_sum_finset]

variable [AddCommMonoid M] (θ : Law M)

def inserted (t : ℕ) (a : M) := (MonoidHeat.walk θ t).push (a + ·)

def singleD (t : ℕ) (a : M) := (inserted θ t a).KL (MonoidHeat.walk θ (t+1))

def jointD (t : ℕ) (h : M) := (inserted θ t h).KL (MonoidHeat.walk θ (t+2))

def erased (t : ℕ) (a : M) := (MonoidHeat.walk θ t).H - (inserted θ t a).H

lemma bind_inserted (t : ℕ) : θ.bind (inserted θ t) = MonoidHeat.walk θ (t+1) := by
  apply ext_E
  intro f
  simp only [E_bind,inserted,E_push,E_walk_succ]

lemma insert_add (t : ℕ) (a b : M) :
    (inserted θ t b).push (a + ·) = inserted θ t (a+b) := by
  apply ext_E
  intro f
  simp only [inserted,E_push,add_assoc]

lemma bind_add (t : ℕ) (a : M) :
    θ.bind (fun b => inserted θ t (a+b)) = inserted θ (t+1) a := by
  apply ext_E
  intro f
  simp only [E_bind,inserted,E_push,E_walk_succ,add_assoc]

lemma insert_ac (t : ℕ) {a : M} (ha : 0 < θ a) :
    (inserted θ t a).AC (MonoidHeat.walk θ (t+1)) := by
  rw [← bind_inserted]
  exact θ.ac_bind _ ha

lemma insert_add_ac (t : ℕ) (a : M) {b : M} (hb : 0 < θ b) :
    (inserted θ t (a+b)).AC (inserted θ (t+1) a) := by
  rw [← bind_add]
  exact θ.ac_bind (fun c => inserted θ t (a+c)) hb

lemma insert_le (t : ℕ) (a x : M) :
    θ a * inserted θ t a x ≤ MonoidHeat.walk θ (t+1) x := by
  rw [← bind_inserted,bind_apply]
  exact single_le_sum (f := fun b => θ b * inserted θ t b x)
    (fun b _ => mul_nonneg (θ.nn _) ((inserted θ t b).nn _)) (mem_univ a)

lemma singleD_le (t : ℕ) {a : M} (ha : 0 < θ a) :
    singleD θ t a ≤ -log (θ a) := by
  rw [← log_inv]
  refine KL_le_log (inv_pos.mpr ha) fun x => ?_
  rw [← div_eq_inv_mul, le_div_iff₀ ha,mul_comm]
  exact insert_le θ t a x

lemma jointD_le (t : ℕ) {a b : M} (ha : 0 < θ a) (hb : 0 < θ b) :
    jointD θ t (a+b) ≤ -log (θ a * θ b) := by
  rw [← log_inv]
  have hp := mul_pos ha hb
  refine KL_le_log (inv_pos.mpr hp) fun x => ?_
  rw [← div_eq_inv_mul, le_div_iff₀ hp,mul_comm, mul_assoc]
  refine le_trans ?_ (insert_le θ (t+1) a x)
  refine mul_le_mul_of_nonneg_left ?_ ha.le
  rw [← bind_add, bind_apply]
  exact single_le_sum (f := fun c => θ c * inserted θ t (a+c) x)
    (fun c _ => mul_nonneg (θ.nn _) ((inserted θ t (a+c)).nn _)) (mem_univ b)

lemma erased_nonneg (t : ℕ) (a : M) : 0 ≤ erased θ t a :=
  sub_nonneg.mpr (H_push_le _ _)

lemma field_eq (N : ℕ) (a : M) :
    field θ N a = avg N (fun i => singleD θ i a) - avg N (fun i => erased θ i a) := by
  rw [field,← avg_sub]
  congr 1
  funext i
  rw [singleD,KL,E_sub,E_log,erased,inserted,E_push,E_neg]
  ring

end LogRank.BalanceWalk

namespace LogRank.Balance
open Entropy BalanceWalk Real

theorem field_le {M : Type} [Fintype M] [AddCommMonoid M] (θ : Law M)
    {N : ℕ} (hn : 0 < N) {a : M} (ha : 0 < θ a) : field θ N a ≤ -log (θ a) := by
  rw [field_eq]
  exact (sub_le_self _ (avg_nonneg fun i _ => erased_nonneg θ i a)).trans
    (avg_le hn fun i _ => singleD_le θ i ha)

end LogRank.Balance
