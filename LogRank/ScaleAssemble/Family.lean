module
public import LogRank.ScaleAssemble.Slots

/-! Simultaneous real subtractions for arbitrary families of high slots. -/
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

def low (t : X → ∀ i, S i → ℝ) (x : X) := product (t x)

def other (j : J) (w : ∀ j, W j → ℝ) (s : H → ℝ) := prodVec (except j w) s

def subtractor (A : Matrix ((∀ j, W j) × H) (V × U) ℝ)
    (F : J → Matrix ((∀ j, W j) × H) (V × U) ℝ) := A - ∑ j, F j

def Family (μ : Law X) (v : X → V → ℝ) (u : X → U → ℝ)
    (w : X → ∀ j, W j → ℝ) (s : X → H → ℝ) (K a b P Q κ : ℝ)
    (A : Matrix ((∀ j, W j) × H) (V × U) ℝ)
    (F : J → Matrix ((∀ j, W j) × H) (V × U) ℝ) (G : J → Gauge U) : Prop :=
  ∀ j, Correction μ v u (fun x => w x j) (fun x => other j (w x) (s x)) K a b P Q κ
    (slot j A) (slot j (F j)) (G j)

lemma unslot_op {j : J} (h : Op (slot j A) R) : Op A R := by
  have he := (Op.push (split W H j).injective).transpose.on_left h
  rwa [slot,← Matrix.mul_assoc,push_gram (split W H j).injective,Matrix.one_mul] at he

lemma output_nonempty
    {A : Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ} {t : X → ∀ i, S i → ℝ}
    (ht : 0 < τ) (h : τ ≤ |discrepancy μ A v u w t|) :
    Nonempty ((∀ j, W j) × (∀ i, S i)) := by
  by_contra hn
  have hz : A = 0 := by
    ext i j
    exact (hn ⟨i⟩).elim
  simp [ScaleCuts.discrepancy,hz] at h
  exact not_lt_of_ge h ht

lemma dim_rest (j : J) (hn : Nonempty ((∀ j, W j) × H))
    (hd : (Fintype.card ((∀ j, W j) × H) : ℝ) ≤ K^D) :
    (Fintype.card (Rest W j × H) : ℝ) ≤ K^D := by
  obtain ⟨⟨x,y⟩⟩ := hn
  apply le_trans _ hd
  conv_rhs => rw [Fintype.card_congr (split W H j),Fintype.card_prod,Nat.cast_mul]
  apply le_mul_of_one_le_left (by positivity)
  have hx : 1 ≤ Fintype.card (W j) := Fintype.card_pos_iff.mpr ⟨x j⟩
  exact_mod_cast hx

lemma other_unit {s : H → ℝ} {w : ∀ j, W j → ℝ} (j : J) (hw : ∀ j, vnorm (w j) ≤ 1)
    (hs : vnorm s ≤ 1) : vnorm (other j w s) ≤ 1 := by
  rw [other,vnorm_prod]
  exact (mul_le_of_le_one_right (vnorm_nn _) hs).trans (product_unit fun i => hw i.val)

theorem family {α : ℝ} {t : X → ∀ i, S i → ℝ}
    {A : Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ}
    (h : Budget K a base B D Q (K^α) L) (g : Regularization L)
    (hv : Bdd μ v 1) (hu : Bdd μ u 1) (hw : ∀ x, 0 < μ x → ∀ j, vnorm (w x j) ≤ 1)
    (hs : Bdd μ (low t) 1) (hr : Regular μ K α v u w t)
    (hn : Nonempty ((∀ j, W j) × (∀ i, S i)))
    (hi : (Fintype.card ((∀ j, W j) × (∀ i, S i)):ℝ) ≤ K^D)
    (hd : (Fintype.card U:ℝ) ≤ K^D)
    (hk : 0 < κ) (hk' : κ ≤ 1) (hA : Op A R) (hp : R + (R/κ)^4 ≤ κ*Q) :
    ∃ F G, Family μ v u w (low t) K a base (R/κ) Q κ A F G := by
  have hh (j : J) : ∃ (C : Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ) (N : Gauge U),
      Correction μ v u (fun x => w x j) (fun x => other j (w x) (low t x)) K a base (R/κ) Q κ
        (slot j A) (slot j C) N := by
    obtain ⟨hsv,hsu,hm,_,σ,hσ,_,hσw,hsp⟩ := hr ⟨j⟩
    obtain ⟨C,N,hc⟩ := one_cut h g hv hu (w := fun x => w x j)
      (z := fun x => other j (w x) (low t x)) (fun x hx => hw x hx j)
      (fun x hx => other_unit j (hw x hx) (hs x hx)) hsv hsu (hm j) hσ hsp (hσw j)
      (dim_rest j hn hi) hd hk hk' (slot_op j hA) hp
    obtain ⟨C',_,he⟩ := lift_slot j C hc.op
    exact ⟨C',N,he.symm ▸ hc⟩
  choose F G hfg using hh
  exact ⟨F,G,hfg⟩

end LogRank.ScaleAssemble
