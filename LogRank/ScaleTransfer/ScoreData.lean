module

public import LogRank.ScaleTransfer.Linear

/-!
# Packing an unknown list and an unknown functional in a signal

The raw readouts give the signed sum defining a target for projection
and the slice of the functional at a fixed first input.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H G I : Type} [Fintype H] [Fintype G]
  {Y : Gauge G} {M R a σ : ℝ} {t n : ℕ}

abbrev ScoreSpace (H G : Type) (t : ℕ) := (Fin t × G) ⊕ (H × G)

structure ScoreData (H G : Type) [Fintype H] [Fintype G] (t : ℕ) (R : ℝ) where
  F : Directions G t
  Z : H × G → ℝ
  bound : vnorm Z ≤ R

namespace ScoreData

def vec (d : ScoreData H G t R) : ScoreSpace H G t → ℝ :=
  Sum.elim (fun i => d.F.val i.1 i.2) d.Z

def signRead (H G : Type) [Fintype H] [Fintype G] (b : Signs t) :
    Matrix G (ScoreSpace H G t) ℝ :=
  sliceM G (fun i => signR (b i)) * read ⟨Sum.inl,Sum.inl_injective⟩

def dataRead (G : Type) [Fintype G] (t : ℕ) (x : H → ℝ) :
    Matrix G (ScoreSpace H G t) ℝ :=
  sliceM G x * read ⟨Sum.inr,Sum.inr_injective⟩

lemma signRead_apply (d : ScoreData H G t R) (b : Signs t) :
    signRead H G b *ᵥ d.vec = signedSum d.F b := by
  rw [signRead,← mulVec_mulVec,read_apply,sliceM_apply]
  funext i
  simp [slice,signedSum,vec]

lemma dataRead_apply (d : ScoreData H G t R) (x : H → ℝ) :
    dataRead G t x *ᵥ d.vec = slice x d.Z := by
  rw [dataRead,← mulVec_mulVec,read_apply,sliceM_apply]
  rfl

lemma signRead_bound (H G : Type) [Fintype H] [Fintype G] (b : Signs t)
    (h : 1 ≤ M) (ht : (t:ℝ) ≤ M) : Bound (signRead H G b) M := by
  refine ((sliceM_bound _ _).post (read_small _) (vnorm_nn _)).mono ?_
  apply le_of_sq_le_sq _ (zero_le_one.trans h)
  rw [vnorm_sq,dot_sq]
  have hi : ∀ i, (signR (b i))^2 = 1 := fun i => by
    rw [← sq_abs,sign_abs,one_pow]
  simp only [hi,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact ht.trans (le_self_pow₀ h (by decide))

lemma dataRead_small (G : Type) [Fintype G] (t : ℕ) {x : H → ℝ}
    (hx : vnorm x ≤ 1) : Small (dataRead G t x) :=
  (((sliceM_bound _ _).post (read_small _) (vnorm_nn _)).mono hx).small

lemma vec_norm (d : ScoreData H G t R) (hm : 100 ≤ M)
    (ht : (t:ℝ) ≤ M) (hr : R ≤ M) : vnorm d.vec ≤ M^2 := by
  have he : vnorm d.vec^2 = ∑ i, vnorm (d.F.val i)^2 + vnorm d.Z^2 := by
    simp only [vnorm_sq,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,vec,
      Sum.elim_inl,Sum.elim_inr]
  have hh : ∑ i, vnorm (d.F.val i)^2 ≤ (t:ℝ) := by
    simpa using sum_le_sum (s := univ) (fun i _ =>
      pow_le_pow_left₀ (vnorm_nn _) (d.F.property i) 2)
  have hm' : 1 ≤ M := by linarith only [hm]
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [he]
  have hp := pow_le_pow_left₀ (vnorm_nn _) (d.bound.trans hr) 2
  have hu : M^2 * M^2 ≥ 2*M^2 :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hm]) (sq_nonneg _)
  nlinarith only [hu,hh,ht,hp,le_self_pow₀ hm' (by decide : 2 ≠ 0)]

end ScoreData

abbrev ScoreIndex (Y : Gauge G) (I : Type) (t n : ℕ) :=
  Signs t × Word Y n × (Option Y.J ⊕ I)

open ScoreData

def wordRead (H : Type) [Fintype H] (Y : Gauge G) (a : ℝ)
    (b : Signs t) (w : Word Y n) : Matrix G (ScoreSpace H G t) ℝ :=
  run Y a w * signRead H G b

def scoreOp (Y : Gauge G) (a : ℝ) (x : I → H → ℝ)
    (i : ScoreIndex Y I t n) : Mat (ScoreSpace H G t) :=
  let A := wordRead H Y a i.1 i.2.1
  match i.2.2 with
  | .inl j => (observe Y j * A)ᵀ * (observe Y j * A)
  | .inr k => Aᵀ * dataRead G t (x k)

lemma op_observe (Y : Gauge G) (a : ℝ) (x : I → H → ℝ)
    (d : ScoreData H G t R) (b : Signs t) (w : Word Y n) (j : Option Y.J) :
    quad (scoreOp Y a x (b,w,.inl j)) d.vec = over Y (run Y a w) (signedSum d.F b) j := by
  simp only [scoreOp,quad_gram,wordRead,← mulVec_mulVec,signRead_apply,over,vnorm_sq]

lemma op_pair (Y : Gauge G) (a : ℝ) (x : I → H → ℝ)
    (d : ScoreData H G t R) (b : Signs t) (w : Word Y n) (k : I) :
    quad (scoreOp Y a x (b,w,.inr k)) d.vec =
      (run Y a w *ᵥ signedSum d.F b) ⬝ᵥ slice (x k) d.Z := by
  simp only [scoreOp,quad,wordRead,← mulVec_mulVec,mv_dot,transpose_transpose,
    signRead_apply,dataRead_apply]

lemma scoreOp_bound (h : StepFit M a σ) (hY : ∀ j, Bound (Y.B j) M)
    (ht : (t:ℝ) ≤ M) {x : I → H → ℝ} (hx : ∀ i, vnorm (x i) ≤ 1)
    (i : ScoreIndex Y I t n) : Bound (scoreOp Y a x i) (M^4) := by
  rcases i with ⟨b,w,j|k⟩
  · have hh := (signRead_bound H G b h.unit ht).pre (run_small h hY w)
    have hu := (observed_bound h.unit hY j).comp hh h.pos.le
    exact ((bound_tr hu (mul_nonneg h.pos.le h.pos.le)).comp hu
      (mul_nonneg h.pos.le h.pos.le)).mono (by ring_nf; exact le_rfl)
  have hh := (signRead_bound H G b h.unit ht).pre (run_small h hY w)
  exact ((bound_tr hh h.pos.le).post (dataRead_small G t (hx k)) h.pos.le).mono
    (le_self_pow₀ h.unit (by decide))

end LogRank.ScaleTransfer.Coord
