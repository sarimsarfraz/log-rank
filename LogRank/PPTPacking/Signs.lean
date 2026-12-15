module
public import LogRank.PPTPacking.Packing
public import LogRank.Fourier
public import LogRank.Fractional.Linear

/-!
# Rank-sized samples of sign rows and their projective separation
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Packing
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {I J X Y : Type} [Fintype I]
  {u : X → I → ℝ} {f : X → Y → Bool} {e : I → Y} {γ : ℝ}

lemma LocalSecants.precomp (hs : LocalSecants u γ) (a : J → X) :
    LocalSecants (u ∘ a) γ := by
  intro P R hR hb hd
  have hb' : ∀ x ∈ P.image a, ∀ y ∈ P.image a, gap (u x) (u y) ≤ R^2 := by
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact hb i hi j hj
  have hd' : ∀ x ∈ P.image a, ∀ y ∈ P.image a,
      x ≠ y → R^2/16 ≤ gap (u x) (u y) := by
    intro x hx y hy h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact hd i hi j hj (fun e => h (congrArg a e))
  obtain ⟨T,ht,hg⟩ := hs (P.image a) R hR hb' hd'
  exact ⟨T,ht,fun x y => hg ⟨a x.val,mem_image_of_mem a x.property⟩
    ⟨a y.val,mem_image_of_mem a y.property⟩⟩

/-- Sampling columns that distinguish the distinct full rows. -/
def Distinguishes (f : X → Y → Bool) (e : I → Y) : Prop :=
  ∀ x y, (∀ i, f x (e i) = f y (e i)) → f x = f y

/-- The marks in the interpolation hypothesis are unit sign rows on the sample. -/
def mark (f : X → Y → Bool) (e : I → Y) (x : X) (i : I) :=
  LogRank.sign (f x (e i)) / √(Fintype.card I)

lemma mark_unit [Nonempty I] (f : X → Y → Bool) (e : I → Y) (x : X) :
    UnitVec (mark f e x) := by
  have hp : 0 < (Fintype.card I:ℝ) := by positivity
  simp only [UnitVec,mark,div_pow,sign_sq,sq_sqrt hp.le,sum_const,card_univ,nsmul_eq_mul,
    one_div,mul_inv_cancel₀ hp.ne']

lemma mark_pair (f : X → Y → Bool) (e : I → Y) (x : X) (i j : I) :
    mark f e x i * mark f e x j =
      LogRank.sign (f x (e i)) * LogRank.sign (f x (e j)) / Fintype.card I := by
  rw [mark,mark,div_mul_div_comm,← sq,sq_sqrt (Nat.cast_nonneg _)]

lemma mark_gap (hd : Distinguishes f e) (i : I) {x y : X}
    (hi : f x (e i) = f y (e i)) (hxy : f x ≠ f y) :
    1/(Fintype.card I:ℝ)^2 ≤ gap (mark f e x) (mark f e y) := by
  have : Nonempty I := ⟨i⟩
  have hn : ¬ ∀ j, f x (e j) = f y (e j) := fun h => hxy (hd x y h)
  obtain ⟨j,hj⟩ := not_forall.mp hn
  have ht := gap_eq (mark_unit f e x) (mark_unit f e y)
  let q := fun i j => (mark f e x i * mark f e x j - mark f e y i * mark f e y j)^2
  have hq : q i j ≤ 2 * gap (mark f e x) (mark f e y) := by
    rw [ht]
    exact (single_le_sum (f:=q i) (fun _ _ => sq_nonneg _) (mem_univ j)).trans
      (single_le_sum (f:=fun a => ∑ b, q a b)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))
  have he : q i j = 4/(Fintype.card I:ℝ)^2 := by
    dsimp only [q]
    rw [mark_pair,mark_pair,hi,← sub_div,← mul_sub,div_pow,mul_pow,sign_sq]
    have hh : ∀ a b, a ≠ b → (LogRank.sign a - LogRank.sign b)^2 = 4 := by
      intro a b h
      cases a <;> cases b <;> norm_num [LogRank.sign] at *
    rw [hh _ _ hj,one_mul]
  rw [he] at hq
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [← mul_div_assoc]
  exact (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)).trans hq

/-- Every injective encoding supplies a distinguishing sample of exactly its real rank. -/
theorem sample [Fintype X] [Fintype Y] (g : Bool → ℝ) (hg : Function.Injective g)
    (f : X → Y → Bool) :
    ∃ S : Finset Y, S.card = (Matrix.of fun x y => g (f x y)).rank ∧
      Distinguishes f (fun i : ↥S => i.val) := by
  let M := Matrix.of fun x y => g (f x y)
  obtain ⟨S,_,hs,h⟩ := Fractional.basis_exists Mᵀ univ univ
  rw [Fractional.rankOn_univ,rank_transpose] at hs
  refine ⟨S,hs,fun x y he => ?_⟩
  funext i
  apply hg
  obtain ⟨c,hc⟩ := h i (mem_univ _)
  change Mᵀ i x = Mᵀ i y
  rw [hc x (mem_univ _),hc y (mem_univ _)]
  exact sum_congr rfl fun j hj => congrArg (c j * ·) (congrArg g (he ⟨j,hj⟩))

end LogRank.PPT.Packing
