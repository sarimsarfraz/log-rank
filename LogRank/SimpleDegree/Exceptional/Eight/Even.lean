module
public import LogRank.SimpleDegree.Exceptional.Eight.Lattice

/-! The 112 roots with integral unscaled coordinates. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional.Eight
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups


namespace Root

def digit (a : Bool) : ℤ := if a then -1 else 1

lemma digit_range (a : Bool) : digit a = 1 ∨ digit a = -1 := by
  cases a <;> decide

lemma digit_injective : Function.Injective digit := by
  intro a b
  cases a <;> cases b <;> decide

lemma digit_sq (a : Bool) : digit a * digit a = 1 := by
  cases a <;> decide

lemma bound_coord (x : Root) (i : Index) : -2 ≤ x.coord i ∧ x.coord i ≤ 2 := by
  have h : x.coord i * x.coord i ≤ 8 :=
    (single_le_sum (f := fun j => x.coord j * x.coord j)
      (fun j _ => mul_self_nonneg _) (mem_univ i)).trans_eq x.norm
  constructor
  · by_contra! hl
    nlinarith [show x.coord i ≤ -3 by omega]
  by_contra! hl
  nlinarith [show 3 ≤ x.coord i by omega]

abbrev Pair := {p : Index × Index // p.1 < p.2}
abbrev EvenCode := Pair × Bool × Bool

def evenCoord (p : Pair) (a b : Bool) : Coord :=
  Pi.single p.val.1 (2 * digit a) + Pi.single p.val.2 (2 * digit b)

lemma even_div (p : Pair) (a b : Bool) (k : Index) : 2 ∣ evenCoord p a b k := by
  simp only [evenCoord,Pi.add_apply,Pi.single_apply]
  split_ifs <;> omega

lemma even_support (p : Pair) (a b : Bool) (k : Index) :
    evenCoord p a b k ≠ 0 ↔ k = p.val.1 ∨ k = p.val.2 := by
  have hn := p.property.ne
  have ha := digit_range a
  have hb := digit_range b
  simp only [evenCoord,Pi.add_apply,Pi.single_apply]
  split_ifs <;> grind

def evenRoot : EvenCode → Root
  | (p,a,b) => ⟨evenCoord p a b,by
      have hn := p.property.ne
      refine ⟨fun i => dvd_sub (even_div p a b i) (even_div p a b 0),?_,?_⟩
      · rw [evenCoord]
        simp only [Pi.add_apply,sum_add_distrib,sum_pi_single',mem_univ,ite_true]
        have ha := digit_range a
        have hb := digit_range b
        omega
      · rw [evenCoord]
        simp [dotProduct_add,hn,hn.symm]
        rcases digit_range a with ha|ha <;> rcases digit_range b with hb|hb <;>
          rw [ha,hb] <;> decide⟩

lemma evenRoot_coord (p : Pair) (a b : Bool) :
    (evenRoot (p,a,b)).coord = evenCoord p a b := rfl

lemma evenRoot_injective : Function.Injective evenRoot := by
  rintro ⟨p,a,b⟩ ⟨q,c,d⟩ h
  have he : evenCoord p a b = evenCoord q c d := congrArg Root.coord h
  have hs (i : Index) : (i = p.val.1 ∨ i = p.val.2) ↔ (i = q.val.1 ∨ i = q.val.2) := by
    rw [← even_support p a b,← even_support q c d,he]
  have heq : p = q := by
    have hp := p.property
    have hq := q.property
    have ht := (hs p.val.1).mp (Or.inl rfl)
    have hu := (hs p.val.2).mp (Or.inr rfl)
    apply Subtype.ext
    rcases ht with h|h <;> rcases hu with k|k
    · exact (hp.ne (h.trans k.symm)).elim
    · exact Prod.ext h k
    · exact (hq.not_gt (by rw [← h, ← k]; exact hp)).elim
    · exact (hp.ne (h.trans k.symm)).elim
  subst q
  have h₁ := congrFun he p.val.1
  have h₂ := congrFun he p.val.2
  simp [evenCoord,p.property.ne,p.property.ne.symm] at h₁ h₂
  exact Prod.ext rfl (Prod.ext (digit_injective (by omega)) (digit_injective (by omega)))

lemma even_cc {x : Root} (h : 2 ∣ x.coord 0) (i : Index) (hi : x.coord i ≠ 0) :
    x.coord i = -2 ∨ x.coord i = 2 := by
  have hb := x.bound_coord i
  have := x.parity i
  omega

lemma even_cases (x : Root) (h : 2 ∣ x.coord 0) : ∃ c, evenRoot c = x := by
  let s := univ.filter (fun i => x.coord i ≠ 0)
  have hm (i : Index) : i ∈ s ↔ x.coord i ≠ 0 := by simp [s]
  have hc : (s.card : ℤ) * 4 = 8 := by
    calc
      _ = ∑ _i ∈ s, (4 : ℤ) := by simp
      _ = ∑ i ∈ s, x.coord i * x.coord i := by
        apply sum_congr rfl
        intro i hi
        rcases even_cc h i ((hm i).mp hi) with he|he <;> rw [he] <;> decide
      _ = x.coord ⬝ᵥ x.coord := by
        rw [dotProduct]
        apply sum_subset (filter_subset _ _)
        intro i _ hi
        simp at hi
        rw [hi,mul_zero]
      _ = 8 := x.norm
  have hp : ∃ p : Pair, s = {p.val.1,p.val.2} := by
    obtain ⟨i,j,hij,hp⟩ := card_eq_two.mp (show s.card = 2 by omega)
    rcases lt_or_gt_of_ne hij with hh | hh
    · exact ⟨⟨(i,j),hh⟩,hp⟩
    exact ⟨⟨(j,i),hh⟩,hp.trans (pair_comm _ _)⟩
  obtain ⟨p,hp⟩ := hp
  have hv (i : Index) (hi : i ∈ s) : ∃ b, x.coord i = 2 * digit b := by
    rcases even_cc h i ((hm i).mp hi) with he|he
    · exact ⟨true,he⟩
    exact ⟨false,he⟩
  obtain ⟨a,ha⟩ := hv p.val.1 (by simp [hp])
  obtain ⟨b,hb⟩ := hv p.val.2 (by simp [hp])
  refine ⟨(p,a,b),?_⟩
  ext k
  rw [evenRoot_coord]
  by_cases hk : k = p.val.1
  · rw [hk]
    simp [evenCoord,p.property.ne,ha]
  by_cases hk' : k = p.val.2
  · rw [hk']
    simp [evenCoord,p.property.ne.symm,hb]
  have hn : x.coord k = 0 := not_ne_iff.mp (mt (hm k).mpr (by simp [hp,hk,hk']))
  simp [evenCoord,hk,hk',hn]

end Root
end LogRank.Exceptional.Eight
