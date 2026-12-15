module
public import LogRank.ScaleModel.Last

/-! A product with one larger factor is an admissible polynomial expression. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleTransfer
variable {X U H Z V I : Type} [Fintype X] [Fintype U] [Fintype H] [Fintype Z]
  [Fintype V] [Fintype I] [DecidableEq I] {μ : Law X}
  {d e R N : ℝ} {m q : ℕ} {f : X → Z → ℝ}

def Reduced (μ : Law X) (f : X → Z → ℝ) (d : ℝ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (A : Matrix Z U ℝ) (u : X → U → ℝ),
    (Fintype.card U:ℝ) ≤ d ∧ Op A 1 ∧ Bdd μ u 1 ∧ ∀ x, f x = A *ᵥ u x

lemma Reduced.mono (h : Reduced μ f d) (hd : d ≤ e) : Reduced μ f e := by
  obtain ⟨U,fi,A,u,hu,ha,hb,hf⟩ := h
  exact ⟨U,fi,A,u,hu.trans hd,ha,hb,hf⟩

lemma Reduced.bdd (h : Reduced μ f d) : Bdd μ f 1 := by
  obtain ⟨U,fi,A,u,_,ha,hb,hf⟩ := h
  exact fun x hx => (hf x).symm ▸ (hb.transform ha x hx)

lemma Reduced.projection {A : Matrix Z U ℝ} (h : Bdd μ f 1)
    (hd : (Fintype.card U:ℝ) ≤ d) (ha : Op A 1) :
    Reduced μ (fun x => (A*Aᵀ) *ᵥ f x) d :=
  ⟨U,inferInstance,A,_,hd,ha,h.transform ha.transpose,fun _ => (mulVec_mulVec _ _ _).symm⟩

lemma Reduced.constant {z : Z → ℝ} (μ : Law X) (hz : vnorm z ≤ 1) (hd : 1 ≤ d) :
    Reduced μ (fun _ => z) d := by
  let w : Unit → ℝ := fun _ => 1
  have hw : vnorm w ≤ 1 := by simp [w,vnorm,dotProduct]
  refine ⟨Unit,inferInstance,_,fun _ => w,by simpa using hd,
    (Op.outer hz hw).mono (by norm_num),fun _ _ => hw,fun _ => ?_⟩
  simp [outer_apply,w,dotProduct]

lemma reduced_product {f : I → X → Z → ℝ} (h : ∀ i, Reduced μ (f i) d)
    (hd : 0 ≤ d) (hn : 1 ≤ N) (hi : (Fintype.card I:ℝ) ≤ N) :
    ∃ (U : Type) (_ : Fintype U)
      (A : Matrix (I → Z) (Word U (Fintype.card I)) ℝ) (u : X → U → ℝ),
      (Fintype.card U:ℝ) ≤ N*d ∧ Op A (N^Fintype.card I) ∧ Bdd μ u 1 ∧
      ∀ x, A *ᵥ power (Fintype.card I) (u x) = product (fun i => f i x) := by
  unfold Reduced at h
  choose T fi B w hh using h
  let U := Σ i, T i
  let u := fun x => joinVec (fun _ => N⁻¹) (fun i => w i x)
  let A : I → Matrix Z U ℝ := fun i => B i * (N • pick T i)
  have hA (i : I) : Op (A i) N :=
    (hh i).2.1.on_left (((pick_op T i).scale (zero_le_one.trans hn)).mono (by rw [mul_one]))
  have hop := Op.product (a := fun _ => N) hA
  rw [prod_const,card_univ] at hop
  refine ⟨U,inferInstance,tensorMap A * push (powerOrder I U),u,
    sum_dim hd hi (fun i => (hh i).1),hop.on_right (Op.push (powerOrder I U).injective),
    fun x hx => joinVec_unit hn hi (fun i => (hh i).2.2.1 x hx),?_⟩
  intro x
  rw [← mulVec_mulVec,power_order_apply,tensorMap_apply]
  congr 1
  funext i
  simp only [A,u,← mulVec_mulVec,pick_join_scaled _ _ (zero_lt_one.trans_le hn)]
  exact ((hh i).2.2.2 x).symm

def productCap (m q : ℕ) (N R : ℝ) := padFactor q * (2^m*(R*N^m))

lemma expressed_product {f : I → X → Z → ℝ} {h : X → H → ℝ}
    {A : Matrix V ((I → Z) × H) ℝ}
    (hf : ∀ i, Reduced μ (f i) d) (hh : Reduced μ h e) (ha : Op A R)
    (hd : 0 ≤ d) (hn : 1 ≤ N) (hi : (Fintype.card I:ℝ) ≤ N)
    (hI : Fintype.card I ≤ m) (hq : m ≤ q) :
    Expressed μ q (fun x => A *ᵥ prodVec (product (fun i => f i x)) (h x))
      (N*d+1) e (productCap m q N R) 2 := by
  obtain ⟨U,fu,B,u,hu,hb,hu',he⟩ := reduced_product hf hd hn hi
  obtain ⟨T,ft,C,v,hT,hc,hv,hg⟩ := hh
  have hbc := hb.kron hc
  rw [mul_one] at hbc
  have hop := ha.comp hbc
  have hR := ha.nn
  have ht : Expressed μ (Fintype.card I)
      (fun x => A *ᵥ prodVec (product (fun i => f i x)) (h x))
      (N*d) e (2^m*(R*N^m)) 1 := by
    refine ⟨U,T,fu,ft,A*(B ⊗ₖ C),u,v,hu,hT,hu',hv,fun x hx => ?_⟩
    refine ⟨(hop.caps (hu' x hx) le_rfl).mono ?_ zero_le_one le_rfl,?_⟩
    · gcongr; norm_num
    · rw [atPower,slice_apply,← mulVec_mulVec,kron_prodVec,he,← hg]
  simpa only [productCap,one_mul] using ht.pad le_rfl (hI.trans hq)

lemma expressed_one_large {f : I → X → Z → ℝ} {A : Matrix V (I → Z) ℝ} (j : I)
    (hf : ∀ i, i ≠ j → Reduced μ (f i) d) (hh : Reduced μ (f j) e) (ha : Op A R)
    (hd : 0 ≤ d) (hn : 1 ≤ N) (hi : (Fintype.card I:ℝ) ≤ N)
    (hI : Fintype.card I ≤ m) (hq : m ≤ q) :
    Expressed μ q (fun x => A *ᵥ product (fun i => f i x))
      (N*d+1) e (productCap m q N R) 2 := by
  let T := fun _ : I => Z
  have hcard : Fintype.card (Rest j) ≤ Fintype.card I := Fintype.card_subtype_le _
  have ht := expressed_product (f := fun i : Rest j => f i.val)
    (fun i => hf i.val i.property) hh (ha.on_right (Op.push (toLast T j).symm.injective))
    hd hn ((Nat.cast_le.mpr hcard).trans hi) (hcard.trans hI) hq
  refine ht.congr fun x _ => ?_
  rw [← mulVec_mulVec,← product_last j (fun i => f i x)]
  rfl

end LogRank.ScaleModel
