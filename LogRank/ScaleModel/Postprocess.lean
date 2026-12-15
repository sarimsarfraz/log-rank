module
public import LogRank.ScaleModel.PairPreparation

/-! From a centered product witness to an atom in the lower-dimensional dictionary. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts
variable {X V U H Z : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype H] [Fintype Z]
  {μ : Law X} {P S M K J R t δ : ℝ} {p q : ℕ}
  {z : X → V → ℝ} {s : X → Word U p → ℂ} {g : X → H → ℂ}
  {A : Coeff p U H Z} {B : Matrix V (RealSpace Z) ℝ}

lemma response_bdd {A : Matrix Z (U × H) ℝ} {s : X → U → ℂ}
    (ha : Op A R) (hb : Op B M) (hs : CBdd μ s 1) (hg : CBdd μ g 1) :
    Bdd μ (fun x => response A B (s x - cmean μ s) (g x)) (M*(R*2)) := by
  intro x hx
  apply response_bound ha hb _ (hg x hx)
  exact (cnorm_sub _ _).trans (by linarith only [hs.mean,hs x hx])

theorem postprocess (hprep : PairPreparation X (Word U p) H V K t J δ)
    (ht : 0 < t) (hd : 0 < δ) (hM : 0 < M) (hR : 0 < R)
    (hj : M*(R*4) ≤ J) (hcost : log (M*(R*2)/(4*δ)) + K^(base/64) ≤ K^(base/32))
    (herr : M*(R*K^(-(base/128))) ≤ δ)
    (hP : 0 ≤ P) (hS : 1 ≤ S) (hq : p+p ≤ q)
    (ha : Op (canonical A) (P*S^p)) (hA : Op (canonical A) R) (hb : Op B M)
    (hz : Bdd μ z 1) (hs : CBdd μ s 1) (hg : CBdd μ g 1)
    (h : ∀ x, 0 < μ x → Accepted A P S (s x))
    (hst : Stable μ K s)
    (hlo : 8*δ ≤ μ.E (fun x => z x ⬝ᵥ response (canonical A) B (s x - cmean μ s) (g x))) :
    ∃ (ν : Law X) (f : X → V → ℝ), Shift μ ν (K^(base/32)) ∧
      Expressed ν q f (responseWidth p (Fintype.card U)) (2*t)
        (responseCap p q M P) (responseSlope p S) ∧ δ ≤ ν.E (fun x => z x ⬝ᵥ f x) := by
  obtain ⟨ρ,hr,hhi⟩ := keep_correlation hd (by positivity : 0 < M*(R*2))
    hz (response_bdd hA hb hs hg) hlo
  obtain ⟨ν,hn,hpair⟩ := hprep ρ s (hs.shift hr)
  have hc := hr.step hn hcost
  have hz' := hz.shift hc
  have h1 := pairing_error_of_bdd hz'
    (response_stable hA hb (hg.shift hc) hst hc le_rfl)
  obtain ⟨I,fi,D,y,hi,hD,hy,_,h2⟩ :=
    project_response hA hb (hg.shift hc) ht hj hpair
  have h3 := pairing_error hz' h2
  have hr' : 0 ≤ responseSlope p S := by
    have := slotFactor_ge p
    unfold responseSlope
    positivity
  refine ⟨ν,fun x => response (canonical A) B (s x - cmean ν s) (D *ᵥ lift (y x)),hc,
    (expressed_centered (s := s) (fun x hx => h x (hc.support hx)) ha hb hD hP hS hy hq).mono
      le_rfl (by gcongr) le_rfl hr' le_rfl,?_⟩
  have h4 : 4*δ ≤ ν.E (fun x => z x ⬝ᵥ response (canonical A) B (s x - cmean μ s) (g x)) :=
    ν.le_E_of_forall_le fun x hx => hhi x (hn.support hx)
  linarith only [h4,(le_abs_self _).trans h1,(le_abs_self _).trans h3,hd,herr]

#print axioms postprocess

end LogRank.ScaleModel
