module
public import LogRank.MonoidHeat.Spec

/-!
# Divergence along the monoid walk

Use the same reference input law at every time, then pass both laws
through the same lazy walk. A lower bound on the reference atom controls
the likelihood ratio pointwise at every observation time.
-/

@[expose] public section
noncomputable section
namespace LogRank.MonoidHeat
open Entropy Finset Real
open scoped Classical

variable {M : Type} [Fintype M] [AddCommMonoid M] (η ν : Law M)

def channel (t : ℕ) (a : M) := shift (p η t) a

def base (t : ℕ) := ν.bind (channel η t)

def D (a : M) (t : ℕ) := (channel η t a).KL (base η ν t)

lemma E_channel (t : ℕ) (a : M) (f : M → ℝ) :
    (channel η t a).E f = (p η t).E fun w => f (a+w) := by
  rw [channel,E_shift]
  exact (p η t).E_congr fun w _ => congrArg f (add_comm _ _)

lemma E_channel_add (t s : ℕ) (a : M) (f : M → ℝ) :
    (channel η t a).E (fun x => (p η s).E (fun w => f (x+w))) =
      (channel η (t+s) a).E f := by
  simp only [E_channel, p, E_walk_add,add_assoc]

lemma channel_add (t s : ℕ) (a : M) :
    (channel η t a).bind (channel η s) = channel η (t+s) a := by
  apply Law.ext_E
  intro f
  simp_rw [Law.E_bind,E_channel η s]
  exact E_channel_add η t s a f

lemma base_add (t s : ℕ) :
    (base η ν t).bind (channel η s) = base η ν (t+s) := by
  apply Law.ext_E
  intro f
  simp only [base,Law.E_bind]
  exact ν.E_congr fun a _ => by rw [← Law.E_bind,channel_add]

lemma E_base_add (t s : ℕ) (f : M → ℝ) :
    (base η ν t).E (fun x => (p η s).E (fun w => f (x+w))) =
      (base η ν (t+s)).E f := by
  rw [← base_add,Law.E_bind]
  simp_rw [E_channel]

variable {η ν} {a : M} {c : ℝ}

lemma channel_ac (η : Law M) (ha : 0 < ν a) (t : ℕ) :
    (channel η t a).AC (base η ν t) := ν.ac_bind _ ha

lemma channel_bound (η : Law M) (ha : exp (-c) ≤ ν a) (t : ℕ) (z : M) :
    channel η t a z ≤ exp c * base η ν t z := by
  rw [← inv_mul_le_iff₀ (exp_pos c), ← exp_neg]
  exact (mul_le_mul_of_nonneg_right ha ((channel η t a).nn z)).trans
    (single_le_sum (f := fun b => ν b * channel η t b z)
      (fun b _ => mul_nonneg (ν.nn b) ((channel η t b).nn z)) (mem_univ a))

lemma D_bound (η : Law M) (ha : exp (-c) ≤ ν a) (t : ℕ) : D η ν a t ≤ c :=
  (Law.KL_le_log (exp_pos c) (channel_bound η ha t)).trans_eq (log_exp _)

lemma D_nn (η : Law M) (ha : 0 < ν a) (t : ℕ) : 0 ≤ D η ν a t :=
  Law.KL_nonneg (channel_ac η ha t)

lemma D_anti (η : Law M) (ha : 0 < ν a) : Antitone (D η ν a) := by
  intro t u htu
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le htu
  unfold D
  rw [← channel_add,← base_add]
  exact Law.KL_bind_le (channel_ac η ha t) _

end LogRank.MonoidHeat
