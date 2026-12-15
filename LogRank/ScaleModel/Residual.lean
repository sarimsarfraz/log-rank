module
public import LogRank.ScaleModel.Fit

/-! The terminal inequality gives near-positivity of the mixed covariance.
No closure of the atom class under convex combinations is needed. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix

variable {X U V : Type} [Fintype X] [Fintype V] [Fintype U] {μ ν : Law X}
  {D c L ε : ℝ} {n : ℕ} {a b f y : X → V → ℝ}

def moment (μ : Law X) (f : X → V → ℝ) (g : X → U → ℝ) : Matrix V U ℝ :=
  ∑ x, μ x • vecMulVec (f x) (g x)

lemma moment_trace (μ : Law X) (f g : X → V → ℝ) :
    (moment μ f g).trace = μ.E (fun x => f x ⬝ᵥ g x) := by
  simp only [moment, trace_sum, trace_smul, trace_vecMulVec, smul_eq_mul, Law.E]

lemma moment_test (μ : Law X) (f : X → V → ℝ) (g : X → U → ℝ) (A : Matrix U V ℝ) :
    (moment μ f g * A).trace = μ.E (fun x => f x ⬝ᵥ (Aᵀ *ᵥ g x)) := by
  simp only [moment, Matrix.sum_mul, Matrix.smul_mul, vecMulVec_mul, trace_sum,
    trace_smul, trace_vecMulVec, smul_eq_mul, Law.E, mulVec_transpose]

omit [Fintype V] [Fintype U] in
lemma moment_transpose (μ : Law X) (f : X → V → ℝ) (g : X → U → ℝ) :
    (moment μ f g)ᵀ = moment μ g f := by
  simp only [moment, transpose_sum, transpose_smul, transpose_vecMulVec]

omit [Fintype V] in
lemma moment_self (μ : Law X) (f : X → V → ℝ) : moment μ f f = second μ f := rfl

namespace Dictionary
variable {S : Dictionary X V D}

def Contractive (S : Dictionary X V D) : Prop :=
  ∀ {μ a}, S.atom μ a → ∀ A : Mat V, Small A → S.atom μ (fun x => A *ᵥ a x)

lemma Contractive.mix (hS : S.Contractive) (h : S.Mix μ L n y) {A : Mat V} (ha : Small A) :
    S.Mix μ L n (fun x => A *ᵥ y x) := by
  obtain ⟨k, hk, w, a, hw, hl, hg, hy⟩ := h
  refine ⟨k, hk, w, fun i x => A *ᵥ a i x, hw, hl, fun i => hS (hg i) _ ha, ?_⟩
  intro x
  simp only [hy, mulVec_sum, mulVec_smul]

lemma Stationary.bound (h : S.Stationary μ L c ε f y) (g : Shift μ ν c)
    (ha : S.atom ν a) :
    L * ν.E (fun x => (f x-y x) ⬝ᵥ a x) ≤ ε + ν.E (fun x => (f x-y x) ⬝ᵥ y x) := by
  have hc := h ν g a ha
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, Law.E_sub, Law.E_mul_left] at hc
  exact sub_le_iff_le_add.mp hc

lemma Stationary.mix (h : S.Stationary μ L c ε f y) (g : Shift μ ν c)
    (hL : 0 < L) (ha : S.Mix ν L n b) :
    ν.E (fun x => (f x-y x) ⬝ᵥ b x) ≤ ε + ν.E (fun x => (f x-y x) ⬝ᵥ y x) := by
  let z := ε + ν.E (fun x => (f x-y x) ⬝ᵥ y x)
  have hz : 0 ≤ z := by
    simpa [z] using h.bound g (S.zero ν)
  obtain ⟨k, _, w, a, hw, hl, hg, hb⟩ := ha
  apply le_of_mul_le_mul_left _ hL
  have he : ν.E (fun x => (f x-y x) ⬝ᵥ b x) =
      ∑ i, w i * ν.E (fun x => (f x-y x) ⬝ᵥ a i x) := by
    simpa only [hb, dotProduct_sum, dotProduct_smul, smul_eq_mul, Law.E_mul_left] using
      ν.E_sum_finset univ (fun i x => w i * ((f x-y x) ⬝ᵥ a i x))
  rw [he, mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hl hz)
  rw [Finset.sum_mul]
  exact sum_le_sum fun i _ => by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.bound g (hg i)) (hw i)

lemma Stationary.nuclear_gap (h : S.Stationary μ L c ε f y) (g : Shift μ ν c)
    (hL : 0 < L) (hS : S.Contractive) (hy : S.Mix μ L n y) :
    nuclear (moment ν (f-y) y) - (moment ν (f-y) y).trace ≤ ε := by
  obtain ⟨O, ho, hm⟩ := polar_test (moment ν (f-y) y)
  rw [sub_le_iff_le_add, nuclear, ← hm, moment_test, moment_trace]
  exact h.mix g hL (hS.mix (hy.shift g) ho.transpose)

lemma Stationary.orthogonal {S : Dictionary X V 1}
    (h : S.Stationary μ L c ε f y) (g : Shift μ ν c)
    (hL : 0 < L) (hS : S.Contractive) (hf : Bdd μ f 1) (hr : Bdd μ (f-y) 1)
    (ha : S.atom ν a) :
    |ν.E (fun x => (f x-y x) ⬝ᵥ a x)| ≤ (ε+2)/L := by
  have hy : Bdd μ y 2 := by simpa only [sub_sub_cancel, one_add_one_eq_two] using hf.sub hr
  have hzy : ν.E (fun x => (f x-y x) ⬝ᵥ y x) ≤ 2 := by
    refine ν.E_le_of_forall_le fun x hx => (le_abs_self _).trans ?_
    simpa using (hr.shift g).dot (hy.shift g) x hx
  have hn : S.atom ν (-a) := by
    have ho : Small (-1 : Mat V) := by
      intro v
      rw [neg_mulVec, one_mulVec, neg_dotProduct, dotProduct_neg, neg_neg]
    simpa only [neg_mulVec, one_mulVec, Pi.neg_def] using hS ha (-1) ho
  rw [le_div_iff₀ hL, mul_comm, ← abs_of_pos hL, ← abs_mul, abs_le]
  refine ⟨?_, (h.bound g ha).trans (by linarith only [hzy])⟩
  have hs := h.bound g hn
  simp only [Pi.neg_apply, dotProduct_neg, Law.E_neg, mul_neg] at hs
  linarith only [hs,hzy]

end Dictionary
end LogRank.ScaleModel
