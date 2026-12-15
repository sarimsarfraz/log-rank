module

public import LogRank.Stretched.Parents.Pad
public import LogRank.Stretched.Events

/-!
# Decoding hidden positions without conditioning

If an output can be predicted from all the inputs but every prediction
omitting any one of J is unlikely on P, then hiding the J entries in a
larger product box gives many distinguishable positions. Each ambiguous
prediction discards a position at a cost controlled by a single omission.
-/
@[expose] public section
noncomputable section
namespace LogRank.Stretched.Parents
open Heat Entropy Entropy.Law Finset Real
open scoped Classical

variable {G Ω I R : Type} [Fintype G] [AddCommGroup G] [Fintype Ω]
  [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
  {η : Law G} {μ : Law Ω} {X : Ω → I → G} {A : Ω → G} {P : Ω → Prop}
  {J : Finset I} {δ q b : ℝ}

/-- Every predictor with a missing entry in J has small success on P.
All probabilities here use the original law μ. -/
def Hard (μ : Law Ω) (X : Ω → I → G) (A : Ω → G) (P : Ω → Prop) (J : Finset I)
    (δ : ℝ) : Prop :=
  ∀ i ∈ J, ∀ g : (↥(univ.erase i) → G) → G,
    μ.prob (fun x => P x ∧ A x = g (view X (univ.erase i) x)) ≤ δ

lemma collision (η : Law G) (hh : Hard μ X A P J δ) (g : (I → G) → G) (s t : I → R)
    {i : I} (hi : i ∈ J) (hne : t i ≠ s i) :
    (experiment η μ I R).prob (fun e =>
      P e.1 ∧ A e.1 = g (Parent.read t (hidden X s e))) ≤ δ := by
  rw [prob_E,experiment,E_joint,E_comm]
  refine (boxes η I R).E_le_of_forall_le fun T _ => ?_
  let fill (z : ↥(univ.erase i) → G) (j : I) : G :=
    if hj : j ∈ univ.erase i then z ⟨j,hj⟩ else 0
  let pred := fun z => g (Parent.read t (Parent.hide s (fill z) T))
  have h := hh i hi pred
  rw [prob_E] at h
  refine le_trans (le_of_eq ?_) h
  apply μ.E_congr
  intro x _
  have he := Parent.read_omits s t hne T (X x) (fill (view X (univ.erase i) x))
    (fun j hj => by simp [fill,hj,view])
  simp only [hidden,he,pred]
  split <;> rfl

/-- Lower bound on the probability of a unique listed prediction
at each fixed hidden position u. -/
lemma decoder_one (hx : μ.push X = η.samples I) (hh : Hard μ X A P J δ) (hd : 0 ≤ δ)
    (g : (I → G) → G) (hg : ∀ x, P x → A x = g (X x))
    (r₀ : R) (L : G → Finset G)
    (hs : q ≤ (experiment η μ I R).prob (fun e => P e.1 ∧
      A e.1 ∈ L (Parent.total (hidden X (fun _ => r₀) e)))) (u : J → R) :
    q - (Fintype.card (J → R):ℝ) * δ ≤
      (boxes η I R).prob (fun T =>
        Parent.keep (L (Parent.total T)) (fun v => g (Parent.read (Parent.pos r₀ J v) T)) u) := by
  let s := Parent.pos r₀ J
  let guess := fun T v => g (Parent.read (s v) T)
  let win := fun T => Parent.keep (L (Parent.total T)) (guess T) u
  let ν := experiment η μ I R
  let bad := fun v (e : Ω × (R → I → G)) =>
    v ≠ u ∧ P e.1 ∧ A e.1 = guess (hidden X (s u) e) v
  have hb : ν.prob (fun e => ∃ v ∈ univ, bad v e) ≤ (Fintype.card (J → R):ℝ) * δ := by
    rw [← card_univ]
    refine prob_union_le ν univ bad fun v _ => ?_
    by_cases h : v = u
    · simp [prob,bad,h,hd]
    obtain ⟨i,hi,hne⟩ := Parent.pos_sep r₀ J h
    exact (ν.prob_mono fun e he => he.2).trans (collision η hh g (s u) (s v) hi hne)
  rw [prob_move η μ X (fun _ => r₀) (s u) (fun x z => P x ∧ A x ∈ L z)] at hs
  apply sub_le_iff_le_add.mpr
  rw [← prob_hidden hx (s u) win]
  refine hs.trans (le_trans ?_ (add_le_add_right hb _))
  refine le_trans (ν.prob_mono ?_) (prob_or ν (fun e => win (hidden X (s u) e))
    (fun e => ∃ v ∈ univ, bad v e))
  intro e he
  have hguess : guess (hidden X (s u) e) u = A e.1 := by
    simp only [guess,hidden,Parent.read_hide,hg e.1 he.1]
  by_cases h : ∀ v, guess (hidden X (s u) e) v = guess (hidden X (s u) e) u → v = u
  · exact Or.inl ⟨hguess.symm ▸ he.2,h⟩
  obtain ⟨v,hv⟩ := not_forall.mp h
  obtain ⟨heq,hvu⟩ := Classical.not_imp.mp hv
  exact Or.inr ⟨v,mem_univ v,hvu,he.1,(heq.trans hguess).symm⟩

theorem decode (hx : μ.push X = η.samples I) (hh : Hard μ X A P J δ) (hd : 0 ≤ δ)
    (g : (I → G) → G) (hg : ∀ x, P x → A x = g (X x))
    (r₀ : R) (L : G → Finset G) (hb : ∀ z, ((L z).card : ℝ) ≤ b)
    (hs : q ≤ (experiment η μ I R).prob (fun e => P e.1 ∧
      A e.1 ∈ L (Parent.total (hidden X (fun _ => r₀) e)))) :
    (Fintype.card R:ℝ)^J.card * (q - (Fintype.card R:ℝ)^J.card * δ) ≤ b := by
  have h := sum_le_sum (s := univ) fun u _ => decoder_one hx hh hd g hg r₀ L hs u
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_coe,Nat.cast_pow] at h
  refine h.trans ?_
  simp only [prob_E]
  rw [← E_sum_finset]
  refine (boxes η I R).E_le_of_forall_le fun T _ => ?_
  exact (Parent.count_keep (L (Parent.total T))
    (fun v => g (Parent.read (Parent.pos r₀ J v) T))).trans (hb _)

end LogRank.Stretched.Parents
