module
public import LogRank.ScaleModel.GroupResponse

/-! Single centered terms in the residual pairing expansion. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts
variable {X V U H Z G : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype H] [Fintype Z]
  [Fintype G] {p q : ℕ} {μ ν : Law X} {P S B M e t δ R N c ε : ℝ}
  {A : Coeff p U (H × G) Z} {L : Matrix V (RealSpace Z) ℝ}
  {s : X → Word U p × G → ℂ} {h : X → H → ℂ}

def LastSize (H G : Type) [Fintype H] [Fintype G] (t e : ℝ) : Prop :=
  ((Fintype.card G:ℝ) ≤ 1 ∧ 2*t ≤ e) ∨
  ((2*Fintype.card H:ℝ) ≤ e ∧ (2*Fintype.card H:ℝ) * (2*Fintype.card G) ≤ e)

lemma small_partner (hlast : LastSize H G t e)
    (ha : Op (canonical A) (P*S^p)) (hl : Op L M) (hh : CBdd μ h 1)
    (ht : 0 < t) (hd : 0 ≤ δ) (hr : M*((P*S^p)*4) ≤ R)
    (hp : PairError μ (fun x => encode (s x)) (RealSpace H) V t R δ) :
    ∃ (I : Type) (_ : Fintype I) (D : Matrix H I ℂ) (y : X → I → ℝ),
      (Fintype.card I:ℝ) ≤ e ∧ Fintype.card I*(2*(Fintype.card G:ℝ)) ≤ e ∧
      COp D 2 ∧ Bdd μ y 1 ∧ CBdd μ (fun x => D *ᵥ lift (y x)) 1 ∧
      μ.E (fun x => vnorm (response (grouped (canonical A)) L (s x - cmean μ s) (h x) -
        response (grouped (canonical A)) L (s x - cmean μ s) (D *ᵥ lift (y x)))) ≤ δ := by
  rcases hlast with ⟨hg,he⟩ | ⟨hg,he⟩
  · obtain ⟨I,fi,D,y,hi,hD,hy,hy',herr⟩ := project_response ha.grouped hl hh ht hr hp
    have ht' : (Fintype.card I:ℝ) * (2*Fintype.card G) ≤ t*(2*1) := by gcongr
    exact ⟨I,fi,D,y,by linarith only [hi,ht,he], by linarith only [ht',he],
      hD,hy,hy',herr⟩
  · have hcard : (Fintype.card (RealSpace H):ℝ) = 2*Fintype.card H := by
      simp [RealSpace,two_mul]
    refine ⟨RealSpace H,inferInstance,decode H,fun x => encode (h x),hcard.le.trans hg,
      by rwa [hcard],decode_op H,hh.encode,?_,?_⟩
    · simpa only [decode_encode] using hh
    · simpa only [decode_encode,sub_self,vnorm_zero,Law.E_const] using hd

lemma one_group (hlast : LastSize H G t e)
    (ha : Op (canonical A) (P*S^p)) (hl : Op L M) (hh : CBdd μ h 1)
    (ht : 0 < t) (hd : 0 ≤ δ) (hr : M*((P*S^p)*4) ≤ R)
    (hp : PairError μ (fun x => encode (s x)) (RealSpace H) V t R δ)
    (hs : ∀ x, 0 < μ x → AcceptedGroup A P S B (s x))
    (hP : 0 ≤ P) (hS : 1 ≤ S) (hB : 0 ≤ B) (hq : p+p ≤ q) :
    ∃ f : X → V → ℝ, Expressed μ q f (responseWidth p (Fintype.card U)) (2*e)
      (groupCap p q M P) (responseSlope p S) ∧ Bdd μ f (M*(B+B)) ∧
      μ.E (fun x => vnorm (response (grouped (canonical A)) L (s x - cmean μ s) (h x) -
        f x)) ≤ δ := by
  obtain ⟨I,fi,D,y,hi,hg,hD,hy,hy',herr⟩ := small_partner hlast ha hl hh ht hd hr hp
  exact ⟨_,group_expr_center hs ha hl hD hP hS hy hq hi hg,
    centered_response_bdd (fun x hx => (hs x hx).value) hB hl hy',herr⟩

lemma Allowance.Orthogonal.map {a : Allowance} {z : X → V → ℝ}
    (h : a.Orthogonal μ z c ε) {A : Mat V} (ha : Op A 1) :
    a.Orthogonal μ (fun x => A *ᵥ z x) c ε := by
  intro ν hn f hf
  have hh := h ν hn _ (a.contractive hf Aᵀ ha.transpose.small)
  simpa only [mv_dot Aᵀ,transpose_transpose] using hh

lemma Allowance.Orthogonal.approx {a : Allowance} {z f g : X → V → ℝ}
    {d e P S : ℝ} (h : a.Orthogonal μ z c ε) (hn : Shift μ ν c) (hz : Bdd ν z 1)
    (hf : Expressed ν a.q f d e P S)
    (hb : Bdd ν f R) (herr : ν.E (fun x => vnorm (g x-f x)) ≤ δ)
    (hR : 0 < N) (hRN : R ≤ N)
    (hd : d ≤ a.d) (he : e ≤ a.e) (hp : P ≤ N*a.P) (hs : 0 ≤ S) (hS : S ≤ a.S) :
    |ν.E (fun x => z x ⬝ᵥ g x)| ≤ N*ε+δ := by
  have hh := h.test hn (hf.mono hd he hp hs hS) (hb.mono hRN) hR
  have hl := pairing_error hz herr
  have ht := (abs_sub_abs_le_abs_sub _ _).trans hl
  linarith only [hh,ht]

end LogRank.ScaleModel
