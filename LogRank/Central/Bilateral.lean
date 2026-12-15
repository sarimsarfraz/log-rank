module

public import LogRank.CentralSpec
public import LogRank.Products
import Mathlib.Tactic.Group

/-!
# An abelian simulation using left and right multiplication

A commuting family of translations defines addition on the same set.
The sign F(a,b) = f(ab) on two copies of that additive group has translation
rank at most r⁴. Indeed F((a,b)+(c,d)) evaluates f on a product of
five terms depending alternately on (a,b) and (c,d).
-/
@[expose] public section
noncomputable section
open scoped Classical
namespace LogRank
namespace Central

variable {G : Type} [Group G]

lemma add_structure (L R : G → G) (h1 : ∀ x, L x * R x = x)
    (h : ∀ x y z, L x * (L y * z * R y) * R x = L y * (L x * z * R x) * R y) :
    ∃ _ : AddCommGroup G, (0 : G) = 1 ∧ ∀ x y : G, x + y = L x * y * R x := by
  let op (x y : G) := L x * y * R x
  have hc (x y : G) : op x y = op y x := by
    simpa only [op, mul_one, h1] using h x y 1
  have ha (x y z : G) : op (op x y) z = op x (op y z) := by
    rw [hc (op x y), hc y z]
    exact h z x y
  have hr (x : G) : op x 1 = x := by simp only [op, mul_one, h1]
  let : Zero G := ⟨1⟩
  let : Add G := ⟨op⟩
  let : Neg G := ⟨fun x => (L x)⁻¹ * (R x)⁻¹⟩
  let addG : AddCommGroup G :=
    { add := op
      add_assoc := ha
      add_comm := hc
      zero := 1
      zero_add := fun x => (hc 1 x).trans (hr x)
      add_zero := hr
      neg := fun x => (L x)⁻¹ * (R x)⁻¹
      neg_add_cancel := by
        intro x
        change op ((L x)⁻¹ * (R x)⁻¹) x = 1
        rw [hc]
        unfold op
        group
      nsmul := nsmulRec
      zsmul := zsmulRec }
  exact ⟨addG, rfl, fun _ _ => rfl⟩

open Products

/-- The exact polynomial loss in real translation rank. -/
theorem bilateral_rank [AddCommGroup G] [Fintype G] (L R : G → G)
    (h : ∀ x y : G, x + y = L x * y * R x) (f : G → Bool) :
    (additionMatrix (fun x : G × G => f (x.1 * x.2))).rank ≤
      (productMatrix f).rank ^ 4 := by
  let U : List (((G × G) → G) × ((G × G) → G)) :=
    [(fun x => L x.1, Prod.fst), (fun x => R x.1 * L x.2, Prod.snd)]
  let tail (x _ : G × G) := R x.2
  have htail (b : G) : Separated (fun x y => sign (f (b * tail x y))) 1 :=
    ⟨fun x _ => sign (f (b * R x.2)), fun _ _ => 1, fun _ _ => by simp [tail]⟩
  apply Separated.rank_le
  change Separated (fun x y : G × G => sign (f ((x + y).1 * (x + y).2))) _
  simpa only [U, interleave, tail, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_assoc, mul_one, one_mul, List.length_cons, List.length_nil,
    Prod.fst_add, Prod.snd_add, h] using separated_interleave f U tail htail 1

end Central

/-- Communication on a group admitting commuting two-sided translations reduces
to communication for an abelian addition matrix, with exponent divided by four. -/
theorem bilateral_subpower (ha : AbelianSubpower) : GroupSubpower Bilateral := by
  intro ε hε
  obtain ⟨C, hC, h⟩ := ha (ε / 4) (by positivity)
  refine ⟨2 * C, by positivity, ?_⟩
  intro G _ _ hG f
  obtain ⟨L, R, h1, hLR⟩ := hG
  obtain ⟨addG, _, hop⟩ := Central.add_structure L R h1 hLR
  let F (x : G × G) := f (x.1 * x.2)
  obtain ⟨k, _, _, hp, hk⟩ := h (G × G) F
  refine ⟨2 * k, ?_, ?_⟩
  · simpa only [F, Prod.fst_add, Prod.snd_add, add_zero, zero_add] using
      hp.precomp (fun x => (x, 0)) (fun y => (0, y))
  · refine hk.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hr : (additionMatrix F).rank ≤ (productMatrix f).rank ^ 4 :=
      Central.bilateral_rank L R hop f
    calc
      _ ≤ (((productMatrix f).rank : ℝ) ^ (4 : ℕ)) ^ (ε / 4) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hr) (by positivity)
      _ = _ := by
        rw [← Real.rpow_natCast_mul (by positivity)]
        rw [show ((4 : ℕ) : ℝ) * (ε / 4) = ε by norm_num; ring]

end LogRank
