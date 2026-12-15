module
public import LogRank.BalanceWalk.Divergence

/-!
# Averaging the divergence defect

The time average starts at zero. Each discrete step shifts the reference
length along with the inserted letters, so the expected upper error over
N steps is at most twice the entropy of one letter divided by N.
-/
@[expose] public section
noncomputable section
namespace LogRank.BalanceWalk
open Entropy Entropy.Law Balance Finset Real
open scoped Classical

variable {N : ℕ}

lemma avg_add (N : ℕ) (f g : ℕ → ℝ) :
    avg N (fun i => f i + g i) = avg N f + avg N g := by
  rw [avg,avg,avg,sum_add_distrib,add_div]

lemma avg_mul (N : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    avg N (fun i => c * f i) = c * avg N f := by
  rw [avg,avg,← mul_sum,mul_div_assoc]

lemma exp_avg_le (hn : 0 < N) (f : ℕ → ℝ) :
    exp (avg N f) ≤ avg N (fun i => exp (f i)) := by
  let b := avg N f
  have ht (i : ℕ) : exp b * ((f i - b) + 1) ≤ exp (f i) := by
    refine (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le).trans_eq ?_
    rw [← exp_add, add_sub_cancel]
  have h := avg_mono (N := N) fun i _ => ht i
  rw [avg_mul,avg_add,avg_sub,avg_const hn,avg_const hn,
    show avg N f - b = 0 from sub_self _,zero_add,mul_one] at h
  exact h

def phi (z : ℝ) := exp z - 1 - z

lemma phi_nn (z : ℝ) : 0 ≤ phi z := by
  unfold phi
  linarith only [add_one_le_exp z]

lemma phi_avg_le (hn : 0 < N) (f : ℕ → ℝ) :
    phi (avg N f) ≤ avg N (fun i => phi (f i)) := by
  unfold phi
  rw [avg_sub,avg_sub,avg_const hn]
  exact sub_le_sub (sub_le_sub (exp_avg_le hn f) le_rfl) le_rfl

variable {M : Type} [Fintype M] [AddCommMonoid M] (θ : Law M)

def potential (N : ℕ) (a : M) := avg N (fun i => singleD θ i a)
def pairPotential (N : ℕ) (h : M) := avg N (fun i => jointD θ i h)
def loss (N : ℕ) (a : M) := avg N (fun i => erased θ i a)
def delta (N : ℕ) (a b : M) := pairPotential θ N (a+b) - potential θ N b - potential θ N a

lemma field_center (N : ℕ) (a : M) : field θ N a = potential θ N a - loss θ N a :=
  field_eq θ N a

lemma loss_nn (N : ℕ) (a : M) : 0 ≤ loss θ N a :=
  avg_nonneg fun i _ => erased_nonneg θ i a

lemma pairPotential_le (hn : 0 < N) {a b : M} (ha : 0 < θ a) (hb : 0 < θ b) :
    pairPotential θ N (a+b) ≤ -log (θ a * θ b) :=
  avg_le hn fun i _ => jointD_le θ i ha hb

lemma delta_eq (N : ℕ) (a b : M) :
    delta θ N a b = avg N (fun i => defect θ i a b) := by
  rw [delta,pairPotential,potential,potential,← avg_sub,← avg_sub]
  rfl

lemma E_singleD_le (t : ℕ) : θ.E (singleD θ t) ≤ θ.H :=
  (θ.E_mono fun _ ha => singleD_le θ t ha).trans_eq (E_neg _ _)

lemma E_phi_defect (t : ℕ) :
    θ.E (fun a => θ.E (fun b => phi (defect θ t a b))) ≤
      2 * (θ.E (singleD θ t) - θ.E (singleD θ (t+1))) := by
  simp only [phi,E_sub,E_const]
  linarith only [E_exp_defect θ t,E_neg_defect θ t]

theorem additivity (hn : 0 < N) :
    θ.E (fun a => θ.E (fun b => phi (delta θ N a b))) ≤ 2 * θ.H / N := by
  simp_rw [delta_eq]
  refine (θ.E_mono fun a _ => θ.E_mono fun b _ =>
    phi_avg_le hn (fun i => defect θ i a b)).trans ?_
  simp_rw [E_avg]
  refine (avg_mono fun i _ => E_phi_defect θ i).trans ?_
  rw [avg,← mul_sum,sum_range_sub' (fun i => θ.E (singleD θ i))]
  have hh : 0 ≤ θ.E (singleD θ N) :=
    θ.le_E_of_forall_le fun _ ha => KL_nonneg (insert_ac θ N ha)
  exact div_le_div_of_nonneg_right (by linarith only [hh,E_singleD_le θ 0]) (by positivity)

end LogRank.BalanceWalk
