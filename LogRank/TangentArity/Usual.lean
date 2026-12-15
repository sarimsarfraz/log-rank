module
public import LogRank.TangentArity.Room

/-! Event calculus on the common grid scale. -/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


variable {k q : ℝ} {X T : Type} [Fintype X] {μ : Law X} {s r : ℕ}
  {P Q : X → Prop}

def Usual (μ : Law X) (q : ℝ) (s : ℕ) (P : X → Prop) : Prop :=
  μ.prob (fun x => ¬ P x) ≤ exp (-(q^s))

namespace Room
variable (g : Room k q)
include g

lemma loss (h : 100 ≤ s) :
    exp (q^100) * exp (-(q^(s+1))) ≤ exp (-(q^s)) := by
  rw [← exp_add,exp_le_exp]
  linarith only [g.next s,g.mono h,one_le_pow₀ (n:=s) g.one]

lemma pair (s : ℕ) :
    exp (-(q^(s+1))) + exp (-(q^(s+1))) ≤ exp (-(q^s)) := by
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 1] :
    (2:ℝ) ≤ exp 1) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [g.next s,one_le_pow₀ (n:=s) g.one]

lemma tiny (ha : (1/8:ℝ) ≤ a) : exp (-(k^a)) ≤ exp (-(q^12000)) := by
  have hk : 1 ≤ k := (one_le_pow₀ g.one).trans g.large
  rw [exp_le_exp,neg_le_neg_iff]
  have he := Real.rpow_le_rpow (by positivity : 0 ≤ q^100000) g.large (by norm_num : (0:ℝ) ≤ 1/8)
  rw [← Real.rpow_natCast_mul (by linarith only [g.pos]),
    show (↑(100000:ℕ):ℝ)*(1/8) = ↑(12500:ℕ) by norm_num,Real.rpow_natCast] at he
  exact (g.mono (by decide : 12000 ≤ 12500)).trans
    (he.trans (rpow_le_rpow_of_exponent_le hk ha))

lemma short_power (h : s ≤ 100) : q^s ≤ exp (q^100) :=
  (g.mono h).trans (by linarith only [add_one_le_exp (q^100)])

lemma short : q ≤ exp (q^100) := by simpa using g.short_power (by decide : 1 ≤ 100)

end Room

namespace Usual

lemma mono (h : Usual μ q s P) (hq : ∀ x, 0 < μ x → P x → Q x) :
    Usual μ q s Q :=
  (Stretched.prob_mono_on μ (fun x hx h' hp => h' (hq x hx hp))).trans h

lemma weaken (h : Usual μ q s P) (g : Room k q) (hr : r ≤ s) :
    Usual μ q r P := le_trans h (exp_le_exp.mpr (neg_le_neg (g.mono hr)))

lemma and (h : Usual μ q (s+1) P) (h' : Usual μ q (s+1) Q) (g : Room k q) :
    Usual μ q s (fun x => P x ∧ Q x) :=
  (μ.prob_mono (fun _ hx => not_and_or.mp hx)).trans
    ((Stretched.prob_or μ _ _).trans ((add_le_add h h').trans (g.pair s)))

lemma all {F : T → X → Prop} (g : Room k q) (hs : 100 ≤ s) {u : Finset T}
    (hu : (u.card:ℝ) ≤ exp (q^100)) (h : ∀ t ∈ u, Usual μ q (s+1) (F t)) :
    Usual μ q s (fun x => ∀ t ∈ u, F t x) := by
  refine (μ.prob_mono ?_).trans ((Stretched.prob_union_le μ u (fun t x => ¬ F t x) h).trans
    ((mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans (g.loss hs)))
  intro x hx
  push Not at hx
  exact hx

lemma every [Fintype T] {F : T → X → Prop} (g : Room k q) (hs : 100 ≤ s)
    (hu : (Fintype.card T:ℝ) ≤ exp (q^100)) (h : ∀ t, Usual μ q (s+1) (F t)) :
    Usual μ q s (fun x => ∀ t, F t x) := by
  simpa only [mem_univ,forall_true_left] using all g hs (u:=univ) (by simpa using hu)
    (fun t _ => h t)

lemma everywhere (h : ∀ x, 0 < μ x → P x) : Usual μ q s P := by
  have hv := Stretched.prob_mono_on μ (P:=fun x => ¬ P x) (Q:=fun _ => False)
    (fun x hx hn => hn (h x hx))
  exact hv.trans (by rw [Law.prob_E]; simp [le_of_lt (exp_pos _)])

end Usual
end LogRank.TangentArity.Cut
