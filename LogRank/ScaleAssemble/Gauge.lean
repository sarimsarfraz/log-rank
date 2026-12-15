module
public import LogRank.ScaleAssemble.Finish

/-! Combining the original gauge with all the tests on the residuals. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleAssemble
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleTransfer.Coord ScaleSlice ScaleCuts ScaleWeight ScaleProduct
open ScaleAlgebra (push push_apply push_mul_apply push_gram)

variable {X V U I J H : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype I] [Fintype J]
  [Fintype H] {W : J → Type} [∀ j, Fintype (W j)]
  {S : I → Type} [∀ i, Fintype (S i)]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → ∀ j, W j → ℝ}
  {s : X → H → ℝ} {A : Matrix ((∀ j, W j) × H) (V × U) ℝ}
  {N : Gauge U} {M : Gauge H}
  {K a b c B D P R Q T κ τ ξ ε : ℝ} {L : ℕ}

variable {F : J → Matrix ((∀ j, W j) × H) (V × U) ℝ} {G : J → Gauge U}

def bundle (N : Gauge U) (G : J → Gauge U) : Gauge U where
  J := N.J ⊕ (Σ j, (G j).J)
  E := Sum.elim N.E (fun p => (G p.1).E p.2)
  ran := by
    rintro (i|⟨j,i⟩)
    · exact N.ran i
    · exact (G j).ran i
  B := by
    rintro (i|⟨j,i⟩)
    · exact N.B i
    · exact (G j).B i

lemma bundle_iff (N : Gauge U) (G : J → Gauge U) (y : U → ℝ) :
    (bundle N G).adm y ↔ N.adm y ∧ ∀ j, (G j).adm y := by
  constructor
  · intro h
    exact ⟨⟨h.1,fun i => h.2 (.inl i)⟩,fun j => ⟨h.1,fun i => h.2 (.inr ⟨j,i⟩)⟩⟩
  · rintro ⟨hn,hg⟩
    refine ⟨hn.1,?_⟩
    rintro (i|⟨j,i⟩)
    · exact hn.2 i
    · exact (hg j).2 i

lemma raise_cost (h : N.cost R a) (hr : R ≤ Q) (ha : a ≤ b) :
    N.cost Q b :=
  ⟨h.1.trans ha,fun i x => (h.2 i x).trans (mul_le_mul_of_nonneg_right hr (vnorm_nn _))⟩

lemma bundle_cost {r : ℝ} (hk : 2 ≤ K) (ha : 0 < a) (hr : R ≤ Q)
    (hN : N.cost R (K^(10*a))) (hG : ∀ j, Cheap μ u K a b Q (G j))
    (he : log (Fintype.card J + 1:ℝ) + K^(10*a) ≤ r) :
    (bundle N G).cost Q r := by
  constructor
  · have hn := (Real.log_le_iff_le_exp (by positivity)).mp hN.1
    have hg (j : J) : (Fintype.card (G j).J : ℝ) ≤ exp (K^(10*a)) :=
      (hG j).1.trans (exp_le_exp.mpr
        (rpow_le_rpow_of_exponent_le (by linarith) (by linarith)))
    apply le_trans _ he
    rw [Real.log_le_iff_le_exp (by positivity),exp_add,exp_log (by positivity)]
    change 2+(Fintype.card (N.J ⊕ (Σ j, (G j).J)):ℝ) ≤ _
    rw [Fintype.card_sum,Fintype.card_sigma,Nat.cast_add,Nat.cast_sum]
    have hh := sum_le_sum (s := univ) fun j _ => hg j
    rw [sum_const,card_univ,nsmul_eq_mul] at hh
    linarith only [hn,hh]
  · rintro (i|⟨j,i⟩)
    · exact (raise_cost hN hr le_rfl).2 i
    · exact (hG j).2.1 i

lemma Family.cost (h : Family μ v u w s K a b P Q κ A F G)
    {r : ℝ} (hk : 2 ≤ K) (ha : 0 < a) (hr : R ≤ Q) (hN : N.cost R (K^(10*a)))
    (he : log (Fintype.card J + 1:ℝ) + K^(10*a) ≤ r) :
    (bundle N G).cost Q r :=
  bundle_cost hk ha hr hN (fun j => (h j).cheap) he

lemma Family.failure (h : Family μ v u w s K a b P Q κ A F G)
    (hN : ∀ x, 0 < μ x → N.adm (u x)) :
    μ.prob (fun x => ¬ (bundle N G).adm (u x)) ≤ Fintype.card J * exp (-(K^(b/2))) := by
  have hh := ScaleBalance.union_bound μ univ (fun j x => ¬ (G j).adm (u x))
    (fun j _ => (h j).cheap.2.2)
  rw [card_univ] at hh
  refine le_trans (prob_mono_on fun x hx hn => ?_) hh
  rw [bundle_iff,not_and] at hn
  obtain ⟨j,hj⟩ := not_forall.mp (hn (hN x hx))
  exact ⟨j,mem_univ _,hj⟩

end LogRank.ScaleAssemble
