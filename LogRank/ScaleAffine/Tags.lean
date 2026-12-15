module

public import LogRank.ScaleAffine.Pair
public import LogRank.ScaleAffine.Cross

/-!
# Formal words with two families of affine slopes
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleAffine
open MvPolynomial Finset Matrix ScaleFock Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleTransfer ScaleModel
open scoped Classical Matrix


open Function

set_option genCtorIdx false in
/-- `base` is a copy of the base field with no fresh random part. -/
inductive Tag (D V : Type) where
  | F
  | G
  | base
  | fixed (y : V → ℝ)
  | old (i : D)

/-- A proof-level constructor index for disjointness of the five cases. -/
protected noncomputable def Tag.ctorIdx {D V : Type} : Tag D V → ℕ
  | .F => 0
  | .G => 1
  | .base => 2
  | .fixed _ => 3
  | .old _ => 4

structure Slopes (U V : Type) where
  F : U → V → ℝ
  G : U → V → ℝ

variable {D V U W Z I J : Type}

def Role.tag : Role D V → Tag D V
  | .F => .F
  | .G => .G
  | .fixed y => .fixed y
  | .old d => .old d

def Tag.random : Tag D V → Prop
  | .F | .G => True
  | _ => False

def Tag.plain : Tag D V → Role D V
  | .fixed y => .fixed y
  | .old i => .old i
  | _ => .G

def Slopes.get (S : Slopes U V) : Tag D V → U → V → ℝ
  | .F => S.F
  | .G => S.G
  | _ => 0

variable [Fintype U]

def link (S T : Slopes U V) (s t : Tag D V) : Mat V := cross (S.get s) (T.get t)

lemma link_flip (S T : Slopes U V) (s t : Tag D V) :
    link T S t s = (link S T s t)ᵀ := (cross_transpose _ _).symm

omit [Fintype U] in
lemma Slopes.passive (S : Slopes U V) {s : Tag D V} (hs : ¬ s.random) :
    S.get s = 0 := by cases s <;> simp_all [Tag.random,Slopes.get]

lemma link_passive (S T : Slopes U V) {s : Tag D V} (hs : ¬ s.random) (t : Tag D V) :
    link S T s t = 0 := by rw [link,S.passive hs,cross_zero_left]

def paint (P : Formal D V W Z) (b : ℝ) (S : Slopes U V) (s : Tag D V) (z : Z) :
    MvPolynomial (W ⊕ U) ℝ :=
  rename Sum.inl (P.eval s.plain z) + fresh P (S.get s) b z

lemma fresh_zero (P : Formal D V W Z) (b : ℝ) (z : Z) :
    fresh (U := U) P 0 b z = 0 := by simp [fresh]

lemma paint_plain (P : Formal D V W Z) (b : ℝ) (S : Slopes U V)
    {s : Tag D V} (h : ¬ s.random) (z : Z) :
    paint P b S s z = rename Sum.inl (P.eval s.plain z) := by
  rw [paint,S.passive h,fresh_zero,add_zero]

@[simp] lemma paint_fixed (P : Formal D V W Z) (b : ℝ) (S : Slopes U V)
    (x : V → ℝ) : paint P b S (.fixed x) = P.renameL U x :=
  funext fun z => paint_plain P b S (s := .fixed x) (by simp [Tag.random]) z

lemma paint_sub (P : Formal D V W Z) (b : ℝ) (S : Slopes U V)
    {s t : Tag D V} (h : s.plain = t.plain) (z : Z) :
    paint P b S s z - paint P b S t z = fresh P (S.get s - S.get t) b z := by
  simp only [paint,h,add_sub_add_left_eq_sub,fresh,Pi.sub_apply,map_sub,
    mul_sub,sum_sub_distrib]

variable [Fintype W] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Fintype Z]

def pairing (P : Formal D V W Z) (b : ℝ) (S T : Slopes U V)
    (A : Matrix (J → Z) (I → Z) ℝ) (f : I → Tag D V) (g : J → Tag D V) : ℝ :=
  test A (paint P b S ∘ f) (paint P b T ∘ g)

lemma pairing_flip (P : Formal D V W Z) (b : ℝ) (S T : Slopes U V)
    (A : Matrix (J → Z) (I → Z) ℝ) (f : I → Tag D V) (g : J → Tag D V) :
    pairing P b T S Aᵀ g f = pairing P b S T A f g := test_transpose _ _ _

def kernel (P : Formal D V W Z) (b : ℝ) (S T : Slopes U V)
    (A : Matrix (J → Z) (I → Z) ℝ) (f : I → Tag D V) (g : J → Tag D V) (i : I) (j : J)
    (x y : V → ℝ) := pairing P b S T A (update f i (.fixed x)) (update g j (.fixed y))

end LogRank.ScaleAffine
