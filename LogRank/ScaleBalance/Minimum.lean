module
public import LogRank.ScaleBalance.Factors
public import LogRank.PowersRegular.Minimum

/-! Two-sided entropic minimization on the full closed faces of both simplices. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleBalance
open ScaleNuclear Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open Entropy.Law

variable {X Y V W : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W]
  {p p₀ ρ : Law X} {q q₀ : Law Y} {M : Matrix X Y ℝ}
  {K L R b : ℝ} {s : X → V → ℝ} {t : Y → V → ℝ}

/-- The closed face of the simplex determined by the support of the law. -/
def face (p₀ : Law X) : Set (X → ℝ) :=
  (Set.Icc 0 1 ∩ {u | ∑ x, u x = 1}) ∩ ⋂ x, ⋂ _ : p₀ x = 0, {u | u x = 0}

lemma compact_face (p₀ : Law X) : IsCompact (face p₀) :=
  (isCompact_Icc.inter_right (isClosed_eq
    (continuous_finsetSum _ fun x _ => continuous_apply x) continuous_const)).inter_right
    (isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply x) continuous_const)

lemma mem_face (h : p.AC p₀) : p.mass ∈ face p₀ := by
  refine ⟨⟨⟨p.nn,p.le_one⟩,p.total⟩,Set.mem_iInter₂.mpr fun x hx => ?_⟩
  exact le_antisymm (le_of_not_gt fun hp => (h x hp).ne' hx) (p.nn x)

def distribution {u : X → ℝ} (h : u ∈ face p₀) : Law X :=
  ⟨u,h.1.1.1,h.1.2⟩

lemma distribution_ac {u : X → ℝ} (h : u ∈ face p₀) : (distribution h).AC p₀ :=
  fun x hx => lt_of_le_of_ne (p₀.nn x) (fun he => hx.ne' (Set.mem_iInter₂.mp h.2 x he.symm))

def ent (p₀ : Law X) (u : X → ℝ) := ∑ x, u x * (log (u x) - log (p₀ x))

lemma continuous_ent (p₀ : Law X) : Continuous (ent p₀) := by
  refine continuous_finsetSum _ fun x _ => ?_
  simp only [mul_sub]
  exact (Real.continuous_mul_log.comp (continuous_apply x)).sub
    ((continuous_apply x).mul continuous_const)

omit [Fintype X] [Fintype Y] in
lemma continuous_weighted (M : Matrix X Y ℝ) :
    Continuous (fun z : (X → ℝ) × (Y → ℝ) => weighted M z.1 z.2) := by
  refine continuous_matrix fun x y => ?_
  exact (((continuous_apply x).comp continuous_fst).sqrt.mul continuous_const).mul
    ((continuous_apply y).comp continuous_snd).sqrt

structure Optimal (M : Matrix X Y ℝ) (K : ℝ) (p₀ p : Law X) (q₀ q : Law Y) : Prop where
  row : p.AC p₀
  col : q.AC q₀
  minimize : ∀ (ρ : Law X) (ν : Law Y), ρ.AC p₀ → ν.AC q₀ →
    p.KL p₀ + q.KL q₀ + K * log (cost M p q) ≤
    ρ.KL p₀ + ν.KL q₀ + K * log (cost M ρ ν)

theorem exists_optimal (hm : ∀ x y, (M x y)^2 = 1) (K : ℝ) (p₀ : Law X) (q₀ : Law Y) :
    ∃ (p : Law X) (q : Law Y), Optimal M K p₀ p q₀ q := by
  let S := face p₀ ×ˢ face q₀
  let f (z : (X → ℝ) × (Y → ℝ)) :=
    ent p₀ z.1 + ent q₀ z.2 + K * log (nuclear (weighted M z.1 z.2))
  have hf : ContinuousOn f S := by
    refine (((continuous_ent _).comp continuous_fst).add
      ((continuous_ent _).comp continuous_snd)).continuousOn.add (continuousOn_const.mul ?_)
    exact (ScaleNuclear.continuous.comp (continuous_weighted M)).continuousOn.log
      fun _ hu => (lt_of_lt_of_le zero_lt_one
        (cost_bounds hm (distribution hu.1) (distribution hu.2)).1).ne'
  obtain ⟨z,hz,hl⟩ := ((compact_face p₀).prod (compact_face q₀)).exists_isMinOn
    ⟨(p₀.mass,q₀.mass),mem_face (AC.refl _),mem_face (AC.refl _)⟩ hf
  exact ⟨distribution hz.1,distribution hz.2,distribution_ac _,distribution_ac _,
    fun ρ ν hρ hν => hl (a := (ρ.mass,ν.mass)) ⟨mem_face hρ,mem_face hν⟩⟩

lemma Optimal.flip (h : Optimal M K p₀ p q₀ q) : Optimal Mᵀ K q₀ q p₀ p := by
  refine ⟨h.col,h.row,fun ν ρ hν hρ => ?_⟩
  rw [cost_flip,cost_flip,add_comm (q.KL _),add_comm (ν.KL _)]
  exact h.minimize _ _ hρ hν

lemma Optimal.row_KL (h : Optimal M K p₀ p q₀ q) (hm : ∀ x y, (M x y)^2 = 1)
    (hk : 0 ≤ K) (hr : (M.rank : ℝ) ≤ R) :
    p.KL p₀ ≤ K * log R := by
  have h₀ := h.minimize p₀ q₀ (AC.refl _) (AC.refl _)
  rw [show p₀.KL p₀ = 0 by simp only [KL,sub_self,E_const],
    show q₀.KL q₀ = 0 by simp only [KL,sub_self,E_const],zero_add,zero_add] at h₀
  have c := cost_bounds hm p₀ q₀
  have h₁ : cost M p₀ q₀ ≤ R := by nlinarith [c.1,c.2]
  have h₂ := mul_le_mul_of_nonneg_left (log_le_log (by linarith [c.1]) h₁) hk
  have h₃ := mul_nonneg hk (log_nonneg (cost_bounds hm p q).1)
  linarith only [h₀,h₂,h₃,KL_nonneg h.col]

end LogRank.ScaleBalance
