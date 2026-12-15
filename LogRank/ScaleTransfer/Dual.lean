module

public import LogRank.ScaleTransfer.Slots

/-!
# Dual test vectors for a finite gauge

The real part of the pairing suffices on the adjoint images of complex
unit balls. A scalar multiple of a product can be absorbed into one
factor when there is one. The empty product is handled separately.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H G J : Type} [Fintype H] [Fintype G] [Fintype J] {W : J → Type}
  [∀ j, Fintype (W j)] {M R : ℝ}

def adj (A : Matrix G H ℝ) (x : G → ℂ) := Aᵀ.map Complex.ofReal *ᵥ x

lemma dot_adj (A : Matrix G H ℝ) (x : G → ℂ) (y : H → ℂ) :
    y ⬝ᵥ adj A x = A.map Complex.ofReal *ᵥ y ⬝ᵥ x := by
  rw [adj,transpose_map,mulVec_transpose,dotProduct_comm,← dotProduct_mulVec,
    dotProduct_comm]

lemma bound_adj {A : Matrix G H ℝ} (h : Bound A R) (hr : 0 ≤ R) (x : G → ℂ) :
    cnorm (adj A x) ≤ R * cnorm x := by
  apply cnorm_dual_bound
  intro u hu
  rw [dotProduct_comm,dot_adj]
  exact (cs _ _).trans (mul_le_mul_of_nonneg_right
    ((boundC h hr u).trans (mul_le_of_le_one_right hr hu)) (cnorm_nn _))

def atoms (N : Gauge H) : Set (H → ℂ) :=
  ⋃ j : N.J, adj (N.B j) '' {u | cnorm u ≤ 1}

omit [Fintype H] in
lemma mem_atoms (N : Gauge H) (j : N.J) {x : N.E j → ℂ} (hx : cnorm x ≤ 1) :
    adj (N.B j) x ∈ atoms N := Set.mem_iUnion.mpr ⟨j,x,hx,rfl⟩

omit [Fintype H] in
lemma compact_atoms (N : Gauge H) : IsCompact (atoms N) := by
  refine isCompact_iUnion fun j => (compact_cball _ (by norm_num)).image ?_
  unfold adj
  fun_prop

lemma atom_bound {N : Gauge H} (h : ∀ j, Bound (N.B j) R) (hr : 0 ≤ R) :
    ∀ d ∈ atoms N, cnorm d ≤ R := by
  intro d hd
  obtain ⟨j,x,hx,rfl⟩ := Set.mem_iUnion.mp hd
  exact (bound_adj (h j) hr _).trans (mul_le_of_le_one_right hr hx)

lemma atom_eval {N : Gauge H} {x : H → ℂ} (h : ∀ d ∈ atoms N, (x ⬝ᵥ d).re ≤ R)
    (j : N.J) : cnorm ((N.B j).map Complex.ofReal *ᵥ x) ≤ R := by
  have he := h _ (mem_atoms N j (dual_le ((N.B j).map Complex.ofReal *ᵥ x)))
  rwa [dot_adj,dual_pair,Complex.ofReal_re] at he

omit [∀ j, Fintype (W j)] in
lemma product_smul [Nonempty J] (r : ℂ) (w : ∀ j, W j → ℂ) :
    ∃ u : ∀ j, W j → ℂ, product u = r • product w := by
  obtain ⟨i⟩ := ‹Nonempty J›
  refine ⟨fun j a => (if i = j then r else 1) * w j a,?_⟩
  funext a
  rw [product,prod_mul_distrib,Fintype.prod_ite_eq i (fun _ => r)]
  rfl

def Tests (N : Gauge (∀ j, W j)) (z : (∀ j, W j) → ℂ) (R : ℝ) : Prop :=
  ∀ w, N.admC (product w) → ‖product w ⬝ᵥ z‖ ≤ R

lemma Tests.smul {N : Gauge (∀ j, W j)} {z : (∀ j, W j) → ℂ} (h : Tests N z R)
    (hb : ∃ w, N.admC (product w))
    {w : ∀ j, W j → ℂ} {r : ℂ} (ha : N.admC (r • product w)) :
    ‖(r • product w) ⬝ᵥ z‖ ≤ R := by
  cases isEmpty_or_nonempty J with
  | inr hJ =>
    obtain ⟨u,hu⟩ := product_smul r w
    rw [← hu] at ha ⊢
    exact h u ha
  | inl hJ =>
    obtain ⟨u,hu⟩ := hb
    have eq : product w = product u := by
      funext a
      simp [product]
    have hone : cnorm (product w) = 1 := by
      simp [product,cnorm]
    have hr := ha.1
    rw [cnorm_smul,hone,mul_one] at hr
    rw [smul_dotProduct,smul_eq_mul,norm_mul,eq]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans (h _ hu)


lemma near_bound {x y : H → ℂ} {A : Matrix G H ℝ} (hr : 0 ≤ R)
    (hb : Bound A R) (hx : cnorm (A.map Complex.ofReal *ᵥ x) ≤ M) :
    cnorm (A.map Complex.ofReal *ᵥ y) ≤ M + R * cnorm (x-y) := by
  have h := cnorm_add (A.map Complex.ofReal *ᵥ x) (A.map Complex.ofReal *ᵥ (y-x))
  rw [mulVec_sub,add_sub_cancel,← mulVec_sub] at h
  rw [cnorm_sub_comm]
  exact h.trans (add_le_add hx (boundC hb hr _))

lemma near_contra {N : Gauge (∀ j, W j)} {x z : (∀ j, W j) → ℂ}
    (hM : 2 ≤ M) (hN : ∀ j, Bound (N.B j) (M-1)) (hb : ∃ w, N.admC (product w))
    (hz : cnorm z ≤ M-1) (htest : Tests N z (1/64))
    (hx : cnorm x ≤ 1) (hlo : 1/2 ≤ (x ⬝ᵥ z).re)
    (hhi : ∀ d ∈ atoms N, (x ⬝ᵥ d).re ≤ 2)
    {w : ∀ j, W j → ℂ} {r : ℂ}
    (he : M * cnorm (x-r • product w) ≤ 1/4) : False := by
  let u := r • product w
  have hnn := cnorm_nn (x-u)
  have he' : M * cnorm (x-u) ≤ 1/4 := he
  have hu : cnorm u ≤ 4 := by
    have hh := cnorm_add (u-x) x
    rw [sub_add_cancel,cnorm_sub_comm] at hh
    linarith only [hh,he',hx,mul_le_mul_of_nonneg_right hM hnn,hnn]
  have hv : N.admC ((1/4:ℂ) • u) := by
    constructor
    · rw [cnorm_smul]
      norm_num
      linarith only [hu]
    intro j
    have hj := near_bound (y := u) (by linarith only [hM]) (hN j) (atom_eval hhi j)
    rw [mulVec_smul,cnorm_smul]
    norm_num
    linarith only [hj,hnn,he']
  have hv' : N.admC ((1/4*r:ℂ) • product w) := by rwa [← smul_smul]
  have htest' := htest.smul hb hv'
  rw [← smul_smul,smul_dotProduct,smul_eq_mul,norm_mul] at htest'
  change ‖(1/4:ℂ)‖ * ‖u ⬝ᵥ z‖ ≤ _ at htest'
  norm_num at htest'
  have hvz := (Complex.re_le_norm _).trans (cs (x-u) z)
  rw [sub_dotProduct,Complex.sub_re] at hvz
  linarith only [hvz,hlo,Complex.re_le_norm (u ⬝ᵥ z),htest',he',hnn,
    mul_le_mul_of_nonneg_left hz hnn]

variable {I : Type} [Fintype I] {v : I → ∀ j, W j → ℂ} {c : I → ℂ}
  {z : (∀ j, W j) → ℂ} {N : Gauge (∀ j, W j)} {k t L : ℕ} {ε : ℝ}

/-- Testing powers on product vectors with a finite gauge. -/
theorem gauge_power (hM : 2 ≤ M) (ht : M^(t+2) ≤ 2^k)
    (he : 0 < ε) (hsmall : 64*M^2*(Fintype.card J+1:ℝ)*ε ≤ 1)
    (hε : 64*(1+M)^2 ≤ ε^2 * (t+1:ℝ))
    (hL : 0 < (L:ℝ)) (hML : 128*M^2 ≤ L)
    (hN : ∀ j, Bound (N.B j) (M-1)) (hb : ∃ w, N.admC (product w))
    (hz : cnorm z ≤ M-1) (htest : Tests N z (1/64))
    (hbase : cnorm (copies (fun i => product (v i)) c k) ≤ 1)
    (hraw : Raw (atoms N) L k (fun i => product (v i)) c) :
    ‖copies (fun i => product (v i)) c k ⬝ᵥ pw k z‖ ≤ 16^k := by
  by_contra! htop
  obtain ⟨x,hx,hlo,hhi,d,hd⟩ := first_crossing hM ht he.le hε hL hML (compact_atoms N)
    (atom_bound hN (by linarith only [hM])) hz hbase hraw htop
  have hn := hlo.trans ((Complex.re_le_norm _).trans (cs _ _))
  have hxlo : 1/2 ≤ cnorm x * M :=
    hn.trans (mul_le_mul_of_nonneg_left (by linarith only [hz]) (cnorm_nn _))
  have hδ : 2*ε < cnorm x * (8*M*ε) := by
    linarith only [mul_le_mul_of_nonneg_right hxlo he.le,he]
  obtain ⟨w,r,hwr⟩ := product_approx hd hδ
  refine near_contra hM hN hb hz htest hx hlo hhi (w := w) (r := r) ?_
  linarith only [mul_le_mul_of_nonneg_left hwr (by linarith only [hM] : 0 ≤ M),
    hsmall,mul_nonneg (sq_nonneg M) he.le]

end LogRank.ScaleTransfer.Coord
