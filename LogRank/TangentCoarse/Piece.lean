module
public import LogRank.TangentCoarse.External

/-!
# Direct sums of bilinear fits with a common marginal estimate
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize

structure Piece (X U : Type) where
  L : Type
  R : Type
  [left : Fintype L]
  [right : Fintype R]
  F : Matrix U (L × R) ℝ
  f : X → L → ℝ
  g : X → R → ℝ

attribute [instance] Piece.left Piece.right

namespace Piece

variable {X U V W I J : Type} [Fintype X] [Fintype U] [Fintype V]
    [Fintype W] [Fintype I] [Fintype J] {μ ν : Law X} {u : X → U → ℝ}
    {k l d e z c : ℝ} {p q : Piece X U}

def value (p : Piece X U) (x : X) := p.F *ᵥ prodVec (p.f x) (p.g x)

def response (p : Piece X U) (u : X → U → ℝ) (w : p.L → ℝ) (x : X) :=
  (slice p.F w)ᵀ *ᵥ u x

/-- The dimension allowances d and e are charged once per summand.
The external bound holds for any law whose second moment stays nearly uniform. -/
structure Valid (p : Piece X U) (μ : Law X) (u : X → U → ℝ) (k d e z : ℝ) : Prop where
  nn : 0 ≤ k
  dimL : (Fintype.card p.L:ℝ) ≤ k*d
  dimR : (Fintype.card p.R:ℝ) ≤ k*e
  op : Op p.F k
  fbound : Bdd μ p.f k
  gbound : Bdd μ p.g k
  marginal : ∀ ρ, Flat ρ u z → ∀ w, rms ρ (p.response u w) ≤ k*√(3*z)*vnorm w

lemma Valid.shift (h : p.Valid μ u k d e z) (hν : Shift μ ν c) : p.Valid ν u k d e z :=
  ⟨h.nn,h.dimL,h.dimR,h.op,h.fbound.shift hν,h.gbound.shift hν,h.marginal⟩

abbrev blank (X U : Type) : Piece X U :=
  ⟨Empty,Empty,0,fun _ => 0,fun _ => 0⟩

omit [Fintype X] [Fintype U] in
lemma blank_value (x : X) : (blank X U).value x = 0 := by simp [value,blank]

lemma blank_valid : (blank X U).Valid μ u 0 d e z := by
  refine ⟨le_rfl,by simp [blank],by simp [blank],Op.zero _ _,
    fun x _ => by simp [blank],fun x _ => by simp [blank],?_⟩
  intro ρ _ w
  simp [rms,response,blank,slice]

abbrev block (B : Matrix U (V × W) ℝ) (f : X → V → ℝ) (g : X → W → ℝ) (c : ℝ) : Piece X U :=
  ⟨V,W,c • B,f,g⟩

lemma block_valid {B : Matrix U (V × W) ℝ} {f : X → V → ℝ} {g : X → W → ℝ}
    (hB : Small B) (hf : Bdd μ f 1) (hg : Bdd μ g 1) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hV : (Fintype.card V:ℝ) ≤ d) (hW : (Fintype.card W:ℝ) ≤ e)
    (he : ∀ ρ, Flat ρ u z → External ρ u B (3*z)) :
    (block B f g c).Valid μ u 1 d e z := by
  refine ⟨zero_le_one,by simpa [block] using hV,by simpa [block] using hW,
    ((Op.of_small hB).scale hc).mono (by rwa [mul_one]),hf,hg,?_⟩
  intro ρ hρ w
  have h := he ρ hρ w
  change rms ρ (fun x => (slice (c • B) w)ᵀ *ᵥ u x) ≤ _
  simp only [slice,Matrix.smul_mul,transpose_smul,smul_mulVec,rms_smul,abs_of_nonneg hc,one_mul]
  refine (mul_le_of_le_one_left (rms_nn _ _) hc').trans ?_
  exact (sqrt_le_sqrt h).trans_eq (by rw [sqrt_mul' _ (sq_nonneg _),sqrt_sq (vnorm_nn _)])


abbrev leftMap (V W : Type) : Matrix V (V ⊕ W) ℝ := (push Sum.inl)ᵀ
abbrev rightMap (V W : Type) : Matrix W (V ⊕ W) ℝ := (push Sum.inr)ᵀ

lemma left_op (V W : Type) [Fintype V] [Fintype W] : Op (leftMap V W) 1 :=
  (Op.push Sum.inl_injective).transpose

lemma right_op (V W : Type) [Fintype V] [Fintype W] : Op (rightMap V W) 1 :=
  (Op.push Sum.inr_injective).transpose

lemma append_norm (f : V → ℝ) (g : W → ℝ) :
    vnorm (Sum.elim f g) ≤ vnorm f + vnorm g := by
  apply le_of_sq_le_sq _ (add_nonneg (vnorm_nn _) (vnorm_nn _))
  rw [add_sq,vnorm_sq,vnorm_sq,vnorm_sq]
  simp only [dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  linarith only [mul_nonneg (vnorm_nn f) (vnorm_nn g)]

abbrev merge (p q : Piece X U) : Piece X U :=
  ⟨p.L ⊕ q.L,p.R ⊕ q.R,
    p.F * (leftMap p.L q.L ⊗ₖ leftMap p.R q.R) +
      q.F * (rightMap p.L q.L ⊗ₖ rightMap p.R q.R),
    fun x => Sum.elim (p.f x) (q.f x),fun x => Sum.elim (p.g x) (q.g x)⟩

lemma left_elim (f : V → ℝ) (g : W → ℝ) : leftMap V W *ᵥ Sum.elim f g = f :=
  funext fun i => push_tr_apply _ _ i

lemma right_elim (f : V → ℝ) (g : W → ℝ) : rightMap V W *ᵥ Sum.elim f g = g :=
  funext fun i => push_tr_apply _ _ i

omit [Fintype X] [Fintype U] in
lemma merge_value (p q : Piece X U) (x : X) :
    (merge p q).value x = p.value x + q.value x := by
  change (p.F * (leftMap p.L q.L ⊗ₖ leftMap p.R q.R) +
      q.F * (rightMap p.L q.L ⊗ₖ rightMap p.R q.R)) *ᵥ
        prodVec (Sum.elim (p.f x) (q.f x)) (Sum.elim (p.g x) (q.g x)) = _
  rw [add_mulVec,← mulVec_mulVec,← mulVec_mulVec,kron_prodVec,kron_prodVec,
    left_elim,left_elim,right_elim,right_elim]
  rfl

omit [Fintype U] in
lemma slice_pull (F : Matrix U (V × W) ℝ) (A : Matrix V I ℝ) (B : Matrix W J ℝ)
    (w : I → ℝ) : slice (F * (A ⊗ₖ B)) w = slice F (A *ᵥ w) * B := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [slice_apply,← mulVec_mulVec,kron_prodVec,← mulVec_mulVec,slice_apply]

omit [Fintype X] in
lemma merge_response (p q : Piece X U) (u : X → U → ℝ)
    (w : p.L ⊕ q.L → ℝ) (x : X) :
    (merge p q).response u w x =
      (leftMap p.R q.R)ᵀ *ᵥ p.response u (leftMap p.L q.L *ᵥ w) x +
      (rightMap p.R q.R)ᵀ *ᵥ q.response u (rightMap p.L q.L *ᵥ w) x := by
  have ha (A B : Matrix U ((p.L ⊕ q.L) × (p.R ⊕ q.R)) ℝ) :
      slice (A+B) w = slice A w + slice B w := Matrix.add_mul _ _ _
  change (slice (p.F * (leftMap p.L q.L ⊗ₖ leftMap p.R q.R) +
      q.F * (rightMap p.L q.L ⊗ₖ rightMap p.R q.R)) w)ᵀ *ᵥ u x = _
  rw [ha,slice_pull,slice_pull,transpose_add,transpose_mul,transpose_mul,add_mulVec,
    ← mulVec_mulVec,← mulVec_mulVec]
  rfl


lemma Valid.extend (h : p.Valid μ u k d e z) {A : Matrix p.L I ℝ} {B : Matrix p.R J ℝ}
    (hA : Op A 1) (hB : Op B 1) (hν : Flat ν u z) (w : I → ℝ) :
    rms ν (fun x => Bᵀ *ᵥ p.response u (A *ᵥ w) x) ≤ k*√(3*z)*vnorm w := by
  refine (rms_map hB.transpose _ _).trans ?_
  rw [one_mul]
  exact (h.marginal _ hν _).trans (mul_le_mul_of_nonneg_left (vnorm_small hA.small _)
    (mul_nonneg h.nn (sqrt_nonneg _)))

lemma Valid.merge (h : p.Valid μ u k d e z) (g : q.Valid μ u l d e z) :
    (p.merge q).Valid μ u (k+l) d e z := by
  refine ⟨add_nonneg h.nn g.nn,?_,?_,?_,?_,?_,?_⟩
  · change (Fintype.card (p.L ⊕ q.L):ℝ) ≤ _
    rw [Fintype.card_sum,Nat.cast_add,add_mul]
    exact add_le_add h.dimL g.dimL
  · change (Fintype.card (p.R ⊕ q.R):ℝ) ≤ _
    rw [Fintype.card_sum,Nat.cast_add,add_mul]
    exact add_le_add h.dimR g.dimR
  · exact (h.op.on_right (by simpa only [mul_one] using (left_op p.L q.L).kron (left_op p.R q.R))).add
      (g.op.on_right (by simpa only [mul_one] using (right_op p.L q.L).kron (right_op p.R q.R)))
  · exact fun x hx => (append_norm _ _).trans (add_le_add (h.fbound x hx) (g.fbound x hx))
  · exact fun x hx => (append_norm _ _).trans (add_le_add (h.gbound x hx) (g.gbound x hx))
  intro ρ hρ w
  have hw : (p.merge q).response u w = fun x =>
      (leftMap p.R q.R)ᵀ *ᵥ p.response u (leftMap p.L q.L *ᵥ w) x +
      (rightMap p.R q.R)ᵀ *ᵥ q.response u (rightMap p.L q.L *ᵥ w) x :=
    funext (merge_response p q u w)
  rw [hw,add_mul,add_mul]
  exact (rms_add _ _ _).trans (add_le_add
    (h.extend (left_op _ _) (left_op _ _) hρ w)
    (g.extend (right_op _ _) (right_op _ _) hρ w))

lemma Valid.external (h : p.Valid μ u k d e z) (hν : Flat ν u z)
    (hz : 0 ≤ z) (hc : 0 ≤ c) {b : ℝ} (hb : c^2*k^2*(3*z) ≤ b) :
    External ν u (c • p.F) b := by
  intro w
  have he := h.marginal ν hν w
  have hs : (fun x => (slice (c • p.F) w)ᵀ *ᵥ u x) = fun x => c • p.response u w x := by
    funext x
    rw [slice,Matrix.smul_mul,transpose_smul,smul_mulVec]
    rfl
  rw [← rms_sq,hs,rms_smul,abs_of_nonneg hc]
  refine (pow_le_pow_left₀ (mul_nonneg hc (rms_nn _ _))
    (mul_le_mul_of_nonneg_left he hc) 2).trans ?_
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity : 0 ≤ 3*z)]
  exact (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hb (sq_nonneg (vnorm w)))

end Piece
end LogRank.TangentCoarse

