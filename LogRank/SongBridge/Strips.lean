module
public import LogRank.SongBridge.Boxes
public import LogRank.PowersPeel
public import LogRank.TwoThirds.Interpolation

/-!
# Monochromatic rectangles give whole strips of reduced rank

All ranks in the descent are measured using the original injective real
encoding. Conversion to signs for the rectangle oracle costs at most one
rank. The rank addition inequality for a constant corner also costs one.
-/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Bridge
open Entropy Fractional TwoThirds PowersPeel Finset Matrix Real
open scoped Classical Matrix

variable {X Y : Type} {S U : Finset X} {T W : Finset Y} {g : Bool → ℝ}

lemma sign_rank [Fintype X] [Fintype Y] (hg : Function.Injective g) (f : X → Y → Bool) :
    (Matrix.of fun x y => LogRank.sign (f x y)).rank ≤
      (Matrix.of fun x y => g (f x y)).rank + 1 := by
  let a := 2 / (g true - g false)
  let b := -1 - a * g false
  have hne : g true - g false ≠ 0 := sub_ne_zero.mpr (hg.ne (by decide))
  have he (c : Bool) : LogRank.sign c = a * g c + b := by
    cases c
    · simp only [LogRank.sign,b,Bool.false_eq_true,ite_false]
      ring
    · have ha : a * (g true - g false) = 2 := div_mul_cancel₀ _ hne
      simp only [LogRank.sign,b,ite_true]
      linarith
  simp_rw [he]
  exact (((Factors.full (fun x y => g (f x y))).scale a).add (Factors.const b)).rank_le

lemma strip_rank (M : Matrix X Y ℝ) (hu : U ⊆ S) (hw : W ⊆ T) (a : ℝ)
    (ha : ∀ x ∈ U, ∀ y ∈ W, M x y = a) :
    rankOn M U T + rankOn M S W ≤ rankOn M S T + 1 := by
  obtain ⟨I,hI,hi,A,B,he⟩ := Factors.full (fun x : S => fun y : T => M x.val y.val)
  let u (x : U) : S := ⟨x.val,hu x.property⟩
  let w (y : W) : T := ⟨y.val,hw y.property⟩
  let L := Matrix.of (fun x : U => fun i => A i (u x))
  let R := Matrix.of (fun i => fun y : W => B i (w y))
  have h₁ : rankOn M U T ≤ L.rank := by
    have h : M.submatrix (fun x : U => x.val) (fun y : T => y.val) = L * Matrix.of B := by
      ext x y
      exact he (u x) y
    rw [rankOn,h]
    exact rank_mul_le_left _ _
  have h₂ : rankOn M S W ≤ R.rank := by
    have h : M.submatrix (fun x : S => x.val) (fun y : W => y.val) =
        (Matrix.of fun x i => A i x) * R := by
      ext x y
      exact he x (w y)
    rw [rankOn,h]
    exact rank_mul_le_right _ _
  have h₃ : L*R = vecMulVec (fun _ : U => a) (fun _ : W => 1) := by
    ext x y
    rw [vecMulVec_apply,mul_one]
    exact (he (u x) (w y)).symm.trans (ha x x.property y y.property)
  refine (Nat.add_le_add h₁ h₂).trans ((rank_mul_ge L R).trans ?_)
  rw [h₃,Nat.add_comm]
  exact Nat.add_le_add hi (rank_vecMulVec_le _ _)

private def chosen (S : Finset X) (P : S → Prop) := (univ.filter P).image (fun x : S => x.val)

private lemma from_uniform (S : Finset X) [Nonempty S] (P : S → Prop)
    {a : ℝ} (h : a ≤ (Law.uniform S).prob P) :
    chosen S P ⊆ S ∧ a * S.card ≤ ((chosen S P).card:ℝ) ∧
      ∀ x ∈ chosen S P, ∃ i : S, i.val = x ∧ P i := by
  have he (x) (hx : x ∈ chosen S P) : ∃ i : S, i.val = x ∧ P i := by
    obtain ⟨i,hi,he⟩ := mem_image.mp hx
    exact ⟨i,he,(mem_filter.mp hi).2⟩
  refine ⟨?_,?_,he⟩
  · intro x hx
    obtain ⟨i,rfl,_⟩ := he x hx
    exact i.property
  have hs : 0 < S.card := by rw [← Fintype.card_coe]; exact Fintype.card_pos
  rw [Law.prob_E,Law.uniform_E,Fintype.card_coe,← sum_filter,sum_const,
    nsmul_eq_mul,mul_one] at h
  rw [chosen,card_image_of_injective _ Subtype.val_injective]
  exact (le_div_iff₀ (Nat.cast_pos.mpr hs)).mp h

lemma strips {C : ℝ} {N R : ℕ} (hb : Boxes C N) (hR : N ≤ R) (hR' : 1 ≤ R)
    (hg : Function.Injective g) (f : X → Y → Bool) (hs : S.Nonempty) (ht : T.Nonempty)
    (hm : rk g f S T ≤ R) :
    ∃ U ⊆ S, ∃ W ⊆ T,
      exp (-(C*scale R)) * S.card ≤ (U.card:ℝ) ∧
      exp (-(C*scale R)) * T.card ≤ (W.card:ℝ) ∧
      rk g f U T + rk g f S W ≤ R+1 := by
  have : Nonempty S := by obtain ⟨i,hi⟩ := hs; exact ⟨⟨i,hi⟩⟩
  have : Nonempty T := by obtain ⟨i,hi⟩ := ht; exact ⟨⟨i,hi⟩⟩
  let F (i : S) (j : T) := f i.val j.val
  let M := Matrix.of fun i j => LogRank.sign (F i j)
  have hr : M.rank ≤ 2*R := by
    have h := sign_rank hg F
    change M.rank ≤ rk g f S T + 1 at h
    omega
  have hsign (i j) : M i j = -1 ∨ M i j = 1 := by
    simp only [M,of_apply,LogRank.sign]
    split <;> simp
  obtain ⟨P,Q,s,hmono,hp,hq⟩ := hb R hR M (Law.uniform S) (Law.uniform T) hr hsign
  obtain ⟨hu,hu',hU⟩ := from_uniform S _ hp
  obtain ⟨hw,hw',hW⟩ := from_uniform T _ hq
  refine ⟨_,hu,_,hw,hu',hw',?_⟩
  refine (strip_rank (Matrix.of fun x y => g (f x y)) hu hw
    (if s = 1 then g true else g false) ?_).trans (Nat.add_le_add_right hm 1)
  intro x hx y hy
  obtain ⟨i,rfl,hi⟩ := hU x hx
  obtain ⟨j,rfl,hj⟩ := hW y hy
  rw [← hmono i j hi hj]
  change g (F i j) = if LogRank.sign (F i j) = 1 then _ else _
  cases F i j <;> norm_num [LogRank.sign]

end LogRank.SongZhang.Bridge
