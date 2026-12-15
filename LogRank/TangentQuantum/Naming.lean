module
public import LogRank.TangentQuantum.CoherentAction

/-! Naming single fields and adjoint bilinear evaluations with the two extra program slots. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable {s : Signal μ S} {p : Signal μ P} {b L : ℝ}

def extra (p : Signal μ P) (s : Signal μ S) : Signal μ ((P × P) × S) :=
  (p.prod p).prod s

lemma Tracks.post {t : Signal μ V} {f : X → Y → ℝ} (hf : Tracks t s f b)
    {A : Matrix Z Y ℝ} (ha : Op A L) :
    Tracks t s (fun x => A *ᵥ f x) (L*b) := by
  obtain ⟨J,hj,he⟩ := hf
  have ht : Op (A ⊗ₖ (1 : Mat S)) L := by simpa only [mul_one] using ha.kron (Op.one S)
  refine ⟨_,ht.comp hj,fun x hx => ?_⟩
  rw [← mulVec_mulVec,← he x hx,kron_prodVec,one_mulVec]

lemma named_pair {f : X → Y → ℝ} {g : X → Z → ℝ}
    (hf : Named μ p.v f b) (hg : Named μ p.v g b) (s : Signal μ S) :
    Tracks (extra p s) s (fun x => prodVec (f x) (g x)) (b^2) := by
  obtain ⟨A,ha,he⟩ := hf
  obtain ⟨B,hb,hf⟩ := hg
  have hh := (ha.kron hb).kron (Op.one S)
  rw [mul_one, ← sq] at hh
  refine ⟨_,hh,fun x hx => ?_⟩
  change _ = _ *ᵥ prodVec (prodVec (p.v x) (p.v x)) (s.v x)
  rw [kron_prodVec,kron_prodVec,one_mulVec,← he x hx,← hf x hx]

lemma named_track {f : X → Y → ℝ} (hf : Named μ p.v f b)
    (h0 : Named μ p.v (fun _ (_ : Unit) => 1) b) (s : Signal μ S) :
    Tracks (extra p s) s f (b^2) := by
  have hh := (named_pair hf h0 s).post (Op.push (Equiv.prodUnique Y Unit).injective)
  rw [one_mul] at hh
  have he (x : X) :
      push (Equiv.prodUnique Y Unit) *ᵥ prodVec (f x) (fun _ => 1) = f x := by
    ext i
    rw [push_apply]
    exact mul_one _
  simp only [he] at hh
  exact hh

lemma norm_by_trace {A : Matrix Y V ℝ} (h : 0 ≤ L) (ha : hs2 A ≤ L^2) : Op A L := by
  refine ⟨h,fun v => (vnorm_iff (mul_nonneg h (vnorm_nn v))).mpr ?_⟩
  rw [mul_pow,vnorm_sq,dot_sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (dot_nn _))
  unfold hs2
  rw [Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mulVec_apply]
  exact (dot_cs _ _).trans_eq (by rw [dot_sq]; rfl)

lemma adjoint_op {B : Matrix Y (V × Z) ℝ} (hB : Op B L) :
    Op (tilt Bᵀ) (√(Fintype.card Y : ℝ)*L) := by
  refine norm_by_trace (mul_nonneg (Real.sqrt_nonneg _) hB.nn) ?_
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),hs2_trace,← marg_tilt,marg_trace,transpose_transpose,← hs2_tr]
  exact hB.hs_bound

omit [Fintype X] [Fintype Z] in
lemma adjoint_apply (B : Matrix Y (V × Z) ℝ) (a : X → V → ℝ) (h : X → Y → ℝ) (x : X) :
    tilt Bᵀ *ᵥ prodVec (a x) (h x) = adjointField B a h x := by
  ext z
  simp [mulVec,dotProduct,tilt,prodVec,adjointField,Fintype.sum_prod_type,mul_assoc]

lemma adjoint_track {a : X → V → ℝ} {h : X → Y → ℝ}
    (ha : Named μ p.v a b) (hh : Named μ p.v h b) (s : Signal μ S)
    {B : Matrix Y (V × Z) ℝ} (hb : Op B L) :
    Tracks (extra p s) s (adjointField B a h) (√(Fintype.card Y : ℝ)*L*b^2) := by
  have h := (named_pair ha hh s).post (adjoint_op hb)
  simp only [adjoint_apply] at h
  exact h

end LogRank.TangentQuantum
