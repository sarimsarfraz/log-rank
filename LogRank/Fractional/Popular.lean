module
public import LogRank.Fractional.Margin.Group
public import LogRank.Fractional.Products

/-!
# Popular products and their margin factorization

N is a positive scale at least as large as either input set. It
may be the ambient cardinality, or just the larger input cardinality.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional
open Finset Margin
open scoped Classical RealInnerProductSpace

variable {G : Type} [Group G] {A B : Finset G} {N δ : ℝ}

def productSet (A B : Finset G) := (A ×ˢ B).image (fun p => p.1*p.2)

lemma mem_productSet {z : G} :
    z ∈ productSet A B ↔ ∃ a ∈ A, ∃ b ∈ B, a*b = z := by
  simp [productSet]
  aesop

lemma mul_mem_productSet {a b : G} (ha : a ∈ A) (hb : b ∈ B) : a*b ∈ productSet A B :=
  mem_productSet.mpr ⟨a,ha,b,hb,rfl⟩

lemma representation_left {z : G} : (representations A B z).card ≤ A.card := by
  refine card_le_card_of_injOn Prod.fst (fun _ hp => (mem_representations.mp hp).1.1) ?_
  intro p hp q hq he
  have ht := (mem_representations.mp hp).2.trans (mem_representations.mp hq).2.symm
  rw [he] at ht
  exact Prod.ext he (mul_left_cancel ht)

lemma representation_right {z : G} : (representations A B z).card ≤ B.card := by
  refine card_le_card_of_injOn Prod.snd (fun _ hp => (mem_representations.mp hp).1.2) ?_
  intro p hp q hq he
  have ht := (mem_representations.mp hp).2.trans (mem_representations.mp hq).2.symm
  rw [he] at ht
  exact Prod.ext (mul_right_cancel ht) he

lemma sum_representations (A B : Finset G) :
    ∑ z ∈ productSet A B, (representations A B z).card = A.card * B.card := by
  rw [← card_product]
  exact (card_eq_sum_card_fiberwise (f := fun p : G × G => p.1*p.2)
    (fun p hp => mem_image_of_mem _ hp)).symm

structure Popular (A B : Finset G) (N δ : ℝ) : Prop where
  left : A.Nonempty
  right : B.Nonempty
  left_le : (A.card:ℝ) ≤ N
  right_le : (B.card:ℝ) ≤ N
  pos : 0 < δ
  many : ∀ z ∈ productSet A B, δ*N ≤ ((representations A B z).card:ℝ)

namespace Popular
variable (h : Popular A B N δ)
include h

lemma scale : 0 < N := (Nat.cast_pos.mpr (card_pos.mpr h.left)).trans_le h.left_le

lemma both : δ*N ≤ (A.card:ℝ) ∧ δ*N ≤ (B.card:ℝ) := by
  obtain ⟨a,ha⟩ := h.left
  obtain ⟨b,hb⟩ := h.right
  have hc := h.many _ (mul_mem_productSet ha hb)
  exact ⟨hc.trans (Nat.cast_le.mpr representation_left),
    hc.trans (Nat.cast_le.mpr representation_right)⟩

lemma one : δ ≤ 1 := by
  have ht := h.both.1.trans h.left_le
  exact le_of_mul_le_mul_right (ht.trans_eq (one_mul N).symm) h.scale

lemma few : δ*(productSet A B).card ≤ N := by
  have hs := sum_le_sum h.many
  rw [sum_const,nsmul_eq_mul,← Nat.cast_sum,sum_representations,Nat.cast_mul] at hs
  have hN := h.scale
  have he := hs.trans (mul_le_mul h.left_le h.right_le (by positivity) hN.le)
  exact le_of_mul_le_mul_right (by linarith only [he] : δ*(productSet A B).card*N ≤ N*N) hN

end Popular

namespace Feature
variable [Fintype G]

def ind (P : G → Prop) [DecidablePred P] : EuclideanSpace ℝ G :=
  WithLp.toLp 2 (fun g => if P g then 1 else 0)

omit [Group G] in
lemma dot (P Q : G → Prop) [DecidablePred P] [DecidablePred Q] :
    ⟪ind P,ind Q⟫ = ((univ.filter fun g => P g ∧ Q g).card:ℝ) := by
  rw [← sum_boole,PiLp.inner_apply]
  refine sum_congr rfl fun g _ => ?_
  by_cases hp : P g <;> by_cases hq : Q g <;> simp [ind,hp,hq]

omit [Group G] in
lemma norm_ind (P : G → Prop) [DecidablePred P] : ‖ind P‖^2 = ((univ.filter fun g => P g).card:ℝ) := by
  rw [← real_inner_self_eq_norm_sq,dot]
  congr 2
  ext; simp

def row (A : Finset G) (x : G) := ind fun g => x*g⁻¹ ∈ A
def col (B : Finset G) (y : G) := ind fun g => g*y ∈ B

lemma row_norm (A : Finset G) (x : G) : ‖row A x‖^2 ≤ (A.card:ℝ) := by
  rw [row,norm_ind]
  exact Nat.cast_le.mpr (card_le_card_of_injOn (fun g => x*g⁻¹)
    (fun _ hg => (mem_filter.mp hg).2) ((mul_right_injective x).comp inv_injective).injOn)

lemma col_norm (B : Finset G) (y : G) : ‖col B y‖^2 ≤ (B.card:ℝ) := by
  rw [col,norm_ind]
  exact Nat.cast_le.mpr (card_le_card_of_injOn (fun g => g*y)
    (fun _ hg => (mem_filter.mp hg).2) (mul_left_injective y).injOn)

lemma counts (A B : Finset G) (x y : G) :
    ⟪row A x,col B y⟫ = ((representations A B (x*y)).card:ℝ) := by
  rw [row,col,dot]
  refine congrArg Nat.cast (card_bij' (fun g _ => (x*g⁻¹,g*y)) (fun p _ => p.1⁻¹*x) ?_ ?_ ?_ ?_)
  · intro g hg
    exact mem_representations.mpr ⟨(mem_filter.mp hg).2,by simp [mul_assoc]⟩
  · intro p hp
    obtain ⟨h₁,h₂⟩ := shift_of_representation hp
    exact mem_filter.mpr ⟨mem_univ _,by rw [h₁,h₂]; exact (mem_representations.mp hp).1⟩
  · intro g _
    simp
  · intro p hp
    obtain ⟨h₁,h₂⟩ := shift_of_representation hp
    exact Prod.ext h₁ h₂

lemma invariant (B : Finset G) (x y z : G) :
    ⟪col B (x*y),col B (x*z)⟫ = ⟪col B y,col B z⟫ := by
  rw [col,col,col,col,dot,dot]
  refine congrArg Nat.cast (card_bij' (fun g _ => g*x) (fun g _ => g*x⁻¹) ?_ ?_ ?_ ?_)
  · intro g hg
    simpa [mul_assoc] using hg
  · intro g hg
    simpa [mul_assoc] using hg
  · intro; intros; simp
  · intro; intros; simp

end Feature

theorem Popular.gap [Fintype G] (h : Popular A B N δ) :
    GroupGap (productSet A B) (Feature.row A) (Feature.col B) N δ where
  pos := h.scale
  dpos := h.pos
  one := h.one
  left x := (Feature.row_norm A x).trans h.left_le
  right x := (Feature.col_norm B x).trans h.right_le
  hit x y hxy := by rw [Feature.counts]; exact h.many _ hxy
  miss x y hxy := by
    rw [Feature.counts,Nat.cast_eq_zero,card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨⟨ha,hb⟩,he⟩ := mem_representations.mp hp
    exact hxy (he ▸ mul_mem_productSet ha hb)
  balance x y z := by rw [Feature.counts,Feature.counts,mul_assoc]
  invariant := Feature.invariant B

end LogRank.Fractional
