module

public import LogRank.PowersSpec
public import LogRank.PowersRank.Basic

/-!
# Rank reductions on arbitrary public rectangles
-/

@[expose] public section
noncomputable section
namespace LogRank.Powers
open Entropy Entropy.Law PowersRank PowersPeel Fractional Matrix Finset Real
open scoped Classical Matrix

variable {X Y : Type} {g : Bool → ℝ} {f : X → Y → Bool}
  {M : Matrix X Y ℝ} {S : Finset X} {T : Finset Y}
  {m R s b : ℕ} {U V L A B C : ℝ}

def box (M : Matrix X Y ℝ) (S : Finset X) (T : Finset Y) : Matrix S T ℝ :=
  M.submatrix (fun x : S => x.val) (fun y : T => y.val)

def Half (M : Matrix X Y ℝ) (S : Finset X) (T : Finset Y) (A : ℝ) : Prop :=
  ∃ Z ⊆ S, exp (-A) * S.card ≤ (Z.card:ℝ) ∧ 2 * rankOn M Z T ≤ rankOn M S T

def Drop (M : Matrix X Y ℝ) (S : Finset X) (T : Finset Y) (A : ℝ) :=
  Half M S T A ∨ Half Mᵀ T S A

def Terminal (f : X → Y → Bool) (S : Finset X) (T : Finset Y) (B : ℝ) : Prop :=
  ∃ n, On f S T n ∧ (n:ℝ) ≤ B

def encoding (g : Bool → ℝ) (f : X → Y → Bool) : Matrix X Y ℝ :=
  of fun x y => g (f x y)

def Ternary (g : Bool → ℝ) := ∀ b, g b = -1 ∨ g b = 0 ∨ g b = 1

def IntegerMatrix (M : Matrix X Y ℝ) := ∀ x y, M x y = -1 ∨ M x y = 0 ∨ M x y = 1

lemma box_nonempty (hs : 0 < rankOn M S T) : Nonempty S := by
  obtain ⟨x,hx⟩ := card_pos.mp (hs.trans_le (rankOn_le_card _ _ _))
  exact ⟨⟨x,hx⟩⟩

lemma on_of_subprotocol (hs : Nonempty S) (ht : Nonempty T)
    {n : ℕ} (h : Protocol (fun x : S => fun y : T => f x y) n) : On f S T n := by
  let u (x : X) : S := if hx : x ∈ S then ⟨x,hx⟩ else Classical.choice hs
  let v (y : Y) : T := if hy : y ∈ T then ⟨y,hy⟩ else Classical.choice ht
  exact ⟨_,h.precomp u v,fun x hx y hy => by simp [u,v,hx,hy]⟩

lemma half_lift [Nonempty S] (Z : Finset S)
    (hm : exp (-A) ≤ (uniform S).prob (· ∈ Z))
    (hr : 2 * rankOn (box M S T) Z univ ≤ rankOn M S T) :
    Half M S T A := by
  let W := Z.image (fun x : S => x.val)
  refine ⟨W,?_,?_,?_⟩
  · intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact u.property
  · have hx : (uniform S).prob (· ∈ Z) = (Z.card : ℝ) / S.card := by
      rw [prob_E,uniform_E,Fintype.card_coe]
      congr 1
      erw [← sum_subset (subset_univ Z) (fun x _ hx => ite_eq_right hx)]
      refine (sum_congr (g := fun _ => (1:ℝ)) rfl (fun x hx => ite_eq_left hx)).trans ?_
      rw [sum_const,nsmul_eq_mul,mul_one]
    rw [hx] at hm
    have hs : 0 < S.card := by rw [← Fintype.card_coe]; exact Fintype.card_pos
    unfold W
    rw [card_image_of_injective _ Subtype.val_injective]
    exact (le_div_iff₀ (Nat.cast_pos.mpr hs)).mp hm
  have hw (x : W) : ∃ z : Z, z.val.val = x.val := by
    obtain ⟨z,hz,he⟩ := mem_image.mp x.property
    exact ⟨⟨z,hz⟩,he⟩
  choose w hw using hw
  let t (y : T) : ↥(univ : Finset T) := ⟨y,mem_univ y⟩
  have he : box M W T = (box (box M S T) Z univ).submatrix w t := by
    ext x y
    change M x.val y.val = M (w x).val.val y.val
    rw [hw]
  refine (Nat.mul_le_mul_left 2 ?_).trans hr
  change (box M W T).rank ≤ _
  rw [he]
  exact rank_submatrix_le _ _ _

lemma Half.mono (h : Half M S T A) (hab : A ≤ B) : Half M S T B := by
  obtain ⟨Z,hz,hm,hr⟩ := h
  exact ⟨Z,hz,(mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hab))
    (Nat.cast_nonneg _)).trans hm,hr⟩

lemma Drop.mono (h : Drop M S T A) (hab : A ≤ B) : Drop M S T B :=
  h.imp (fun h => h.mono hab) fun h => h.mono hab

def penalty (s : ℕ) (U : ℝ) := 100*exp U*log (s:ℝ)

def loss (s b m : ℕ) := m * log (s:ℝ) - log (b:ℝ)

def allowance (s m : ℕ) (U : ℝ) :=
  10^6 * m * (log (s:ℝ) / U)^2 * log (2*(m:ℝ))

lemma RankReduction.rows (red : RankReduction) (hg : IntegerMatrix M) (S : Finset X)
    (T : Finset Y) (hs : 16 ≤ rankOn M S T) (hu : 1000 ≤ U)
    (hu' : U ≤ log (rankOn M S T:ℝ)) (hm : 2 ≤ m) (hmu : log (m:ℝ) ≤ U/128) :
    Half M S T (penalty (rankOn M S T) U) ∨
    loss (rankOn M S T) (rowPower (box M S T) m).rank m ≤ allowance (rankOn M S T) m U := by
  let _ := box_nonempty (show 0 < rankOn M S T by omega)
  rcases red (box M S T) (uniform S) m U (fun x y => hg x y) hs hu hu' hm hmu with
    ⟨Z,hz,hr⟩|h
  · left
    apply half_lift Z _ hr
    unfold penalty
    rw [← neg_mul,← neg_mul]
    exact hz
  exact Or.inr h.2

theorem RankReduction.both (red : RankReduction) (hg : IntegerMatrix M) (S : Finset X)
    (T : Finset Y) (hs : 16 ≤ rankOn M S T) (hu : 1000 ≤ U)
    (hu' : U ≤ log (rankOn M S T:ℝ)) (hm : 2 ≤ m) (hmu : log (m:ℝ) ≤ U/128) :
    Drop M S T (penalty (rankOn M S T) U) ∨
    loss (rankOn M S T) (degree (box M S T) m) m ≤ allowance (rankOn M S T) m U := by
  rcases red.rows hg S T hs hu hu' hm hmu with h|hl
  · exact Or.inl (Or.inl h)
  have hs' : 16 ≤ rankOn Mᵀ T S := by rwa [rankOn_transpose]
  have hu'' : U ≤ log (rankOn Mᵀ T S:ℝ) := by rwa [rankOn_transpose]
  have hr := red.rows (M := Mᵀ) (fun y x => hg x y) T S hs' hu hu'' hm hmu
  rw [rankOn_transpose] at hr
  rcases hr with h|hr
  · exact Or.inl (Or.inr h)
  right
  unfold degree
  rcases le_total (rowPower (box M S T) m).rank (rowPower (box M S T)ᵀ m).rank with h|h
  · rw [min_eq_left h]
    exact hl
  rw [min_eq_right h]
  exact hr

end LogRank.Powers
