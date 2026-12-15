module
public import LogRank.BinaryPencil.Spec

/-! Quadratic functions are recovered from their values at zero and the basis, and their mixed second differences. -/
@[expose] public section
noncomputable section
namespace LogRank.BinaryPencil
open Finset
open scoped Classical Pointwise

variable {I T : Type} [AddCommGroup T]


lemma bit_cases (z : F) : z = 0 ∨ z = 1 := by
  have h : z.val < 2 := ZMod.val_lt z
  rcases (show z.val = 0 ∨ z.val = 1 by omega) with hz|hz
  · exact Or.inl (ZMod.val_injective 2 hz)
  exact Or.inr (ZMod.val_injective 2 hz)

lemma Quadratic.const (a : T) : Quadratic (I := I) (fun _ => a) := by simp [Quadratic,diff]

lemma Quadratic.add {f g : (I → F) → T} (hf : Quadratic f) (hg : Quadratic g) :
    Quadratic (fun z => f z + g z) := by
  have he (d z) : diff (fun r => f r + g r) d z = diff f d z + diff g d z := by
    simp only [diff,sub_eq_add_neg,neg_add]
    abel
  intro d z w
  rw [he,he,he,hf,hg]
  abel

variable [Fintype I] [Module F T]

omit [Fintype I] [Module F T] in
lemma Quadratic.map {T' : Type} [AddCommGroup T'] {f : (I → F) → T}
    (hf : Quadratic f) (L : T →+ T') :
    Quadratic (fun z => L (f z)) := by
  intro d z w
  simpa only [diff,map_sub,map_add] using congrArg L (hf d z w)

omit [Module F T] in
lemma Quadratic.sum (f : I → (I → F) → T) (h : ∀ i, Quadratic (f i)) :
    Quadratic (fun z => ∑ i, f i z) := by
  have he (d z) : diff (fun r => ∑ i, f i r) d z = ∑ i, diff (f i) d z := by
    simp only [diff,sum_sub_distrib]
  intro d z w
  rw [he,he,he,← sum_add_distrib]
  exact sum_congr rfl fun i _ => h i d z w

omit [Fintype I] in
lemma Quadratic.term (a : T) (L : (I → F) → T) (h : ∀ z w, L (z+w) = L z + L w) (i : I) :
    Quadratic (fun z => z i • (a + L z)) := by
  have he (d z : I → F) :
      diff (fun r => r i • (a + L r)) d z = z i • L d + d i • L z := by
    simp only [diff,h,Pi.add_apply,Pi.zero_apply,zero_smul,add_smul,smul_add]
    abel
  intro d z w
  rw [he,he,he,Pi.add_apply,h,add_smul,smul_add]
  abel

theorem poly_quadratic (a : T) (b : I → T) (c : I → I → T) : Quadratic (poly a b c) :=
  (Quadratic.const a).add (Quadratic.sum _ (fun i => Quadratic.term (b i)
    (fun z => ∑ j, z j • c i j) (by intro z w;simp [add_smul,sum_add_distrib]) i))

def unit (i : I) : I → F := Pi.single i 1

lemma decompose (z : I → F) : (∑ i, z i • unit i) = z := by
  simpa only [Pi.basisFun_repr,Pi.basisFun_apply,unit] using (Pi.basisFun F I).sum_repr z

lemma additive_formula (f : (I → F) → T) (h : ∀ z w, f (z+w) = f z + f w)
    (z : I → F) : f z = ∑ i, z i • f (unit i) := by
  have hz : f 0 = 0 := by
    have he := h 0 0
    rw [zero_add] at he
    exact left_eq_add.mp he
  let L : (I → F) →+ T := ⟨⟨f,hz⟩,h⟩
  calc
    _ = L (∑ i, z i • unit i) := by rw [decompose];rfl
    _ = _ := by
      rw [map_sum]
      refine sum_congr rfl fun i _ => ?_
      rcases bit_cases (z i) with h|h
      · rw [h,zero_smul,map_zero,zero_smul]
      rw [h,one_smul,one_smul];rfl

lemma mixed_formula {f : (I → F) → T} (h : Quadratic f) (d z : I → F) :
    diff f d z = ∑ i, z i • diff f d (unit i) :=
  additive_formula _ (h d) z

def record (f : (I → F) → T) : T × (I → T) × (I → I → T) :=
  (f 0,fun i => f (unit i),fun i j => diff f (unit i) (unit j))

lemma record_unique {f g : (I → F) → T} (hf : Quadratic f) (hg : Quadratic g)
    (he : record f = record g) : f = g := by
  obtain ⟨hz,hs,hd⟩ := show f 0 = g 0 ∧ (fun i => f (unit i)) = (fun i => g (unit i)) ∧
      (fun i j => diff f (unit i) (unit j)) = (fun i j => diff g (unit i) (unit j)) by
    simpa only [record,Prod.mk.injEq] using he
  have h (z : I → F) (i : I) : diff f (unit i) z = diff g (unit i) z := by
    rw [mixed_formula hf,mixed_formula hg]
    exact sum_congr rfl fun j _ => congrArg (z j • ·) (congrFun (congrFun hd i) j)
  ext z
  have aux (S : Finset I) : f (∑ i ∈ S, z i • unit i) = g (∑ i ∈ S, z i • unit i) := by
    induction S using Finset.induction_on with
    | empty => simpa using hz
    | @insert i S hi ih =>
      rw [sum_insert hi]
      rcases bit_cases (z i) with h₀|h₁
      · rw [h₀,zero_smul,zero_add,ih]
      rw [h₁,one_smul,add_comm]
      have hk := h (∑ j ∈ S, z j • unit j) i
      unfold diff at hk
      have hh : f (unit i) = g (unit i) := congrFun hs i
      rw [hz,hh,ih] at hk
      simpa only [sub_left_inj] using hk
  simpa only [decompose] using aux univ

end LogRank.BinaryPencil
