module
public import LogRank.CharacterMonoid.Tags

/-!
# A colliding pair with different inputs must merge two restriction tags

The first of the two tests enforces irreducibility for one product.
This excludes equality at the absorbing element. The second compares
the products. For equal fixed labels, global cancellation also requires
irreducibility of the first product on the intermediate subgroup.
-/
@[expose] public section
noncomputable section
namespace LogRank.CharacterMonoid
open GroupEntropy Interaction Finset
open scoped Matrix Kronecker ComplexConjugate Classical

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}
open Entropy Tensor Real
open scoped Classical
variable {r n : ℕ} {K : ℝ} {S : Finset A} {μ : Law A} {H : Subgroup G}

open Key

theorem product_equal {a b u v : A}
    (hi : (((P.rep u).restrict H).tensor ((P.rep a).restrict H)).Scalar)
    (he : (letter u : Key P) + letter a = letter v + letter b) :
    ((P.rep u).tensor (P.rep a)).chi = ((P.rep v).tensor (P.rep b)).chi := by
  have hi' : ((P.rep u).tensor (P.rep a)).Scalar := by
    intro M hM
    rw [URep.mem_inter_iff] at hM
    exact hi M fun g => hM g
  obtain ⟨c,hc⟩ := product_iff.mp hi'
  have hc' := letter_add.mp (he.symm.trans (letter_add.mpr hc))
  funext g
  rw [URep.chi_tensor,URep.chi_tensor]
  exact congrFun (hc.symm.trans hc') g

theorem conflict {a b u v : A} {J : Subgroup H} {t : ℝ}
    (hia : ((P.rep a).restrict H).Scalar) (hib : ((P.rep b).restrict H).Scalar)
    (hab : (∀ g ∈ H, P.chi a g = P.chi b g) → a = b)
    (hself : Certifies ((P.rep a).restrict H) ((P.rep a).restrict H) J t)
    (hpair : Certifies ((P.rep a).restrict H) ((P.rep b).restrict H) J t)
    (hu : Permitted ((P.rep u).restrict H) J t) (hv : Permitted ((P.rep v).restrict H) J t)
    (he : (letter u : Key P) + letter a = letter v + letter b)
    (hne : ¬ (a=b ∧ u=v)) :
    tag (J.map H.subtype) (letter u : Key P) = tag (J.map H.subtype) (letter v : Key P) ∧
      tag H (letter u : Key P) ≠ tag H (letter v : Key P) := by
  let : NeZero (P.dim a) := ⟨Nat.one_le_iff_ne_zero.mp (P.pos a)⟩
  let : NeZero (P.dim b) := ⟨Nat.one_le_iff_ne_zero.mp (P.pos b)⟩
  let : NeZero (P.dim u) := ⟨Nat.one_le_iff_ne_zero.mp (P.pos u)⟩
  let : NeZero (P.dim v) := ⟨Nat.one_le_iff_ne_zero.mp (P.pos v)⟩
  have hi := hself.tensor_scalar hia hu
  have hg := product_equal hi he
  have hr : (((P.rep u).restrict H).tensor ((P.rep a).restrict H)).chi =
      (((P.rep v).restrict H).tensor ((P.rep b).restrict H)).chi :=
    funext fun g => congrFun hg g
  have hm := one_of_same hi hr
  have hm' := ne_zero_of_eq_one hm
  constructor
  · funext g
    obtain ⟨x,hx,he'⟩ := g.property
    exact congrArg (readChar (letter u : Key P)) he'.symm |>.trans
      ((hpair.1 _ _ hu hv hm' x hx).trans (congrArg (readChar (letter v : Key P)) he'))
  intro ht
  have hc : ((P.rep u).restrict H).chi = ((P.rep v).restrict H).chi := ht
  have hxy := hpair.cancel hia hib hu hc hm'
  have heq : a = b := hab fun g hg => congrFun hxy ⟨g,hg⟩
  subst b
  exact hne ⟨rfl,P.chi_injective (global_cancel (Clifford.scalar P u)
    (Clifford.scalar P v) hu.scalar hi hg hc)⟩

def Detects (P : Table G A) (r n : ℕ) (H D : Subgroup G) (a b : A) : Prop :=
  ∀ x y : Key P, Good D r n x → Good D r n y → x + letter a = y + letter b →
    ¬ (a=b ∧ x=y) → tag D x = tag D y ∧ tag H x ≠ tag H y

namespace Data
variable (h : Data P μ S r K) [Fact (Sections.Small G (K^7))]
include h

theorem joint_test {F : Finset A} (hf : P.DegreeReps H S F)
    {a b : A} (ha : a ∈ F) (hb : b ∈ F) (hn : (n:ℝ) ≤ K^3) :
    ∃ D : Subgroup G, D ≤ H ∧ log D.index ≤ log H.index + K^121 ∧ Detects P r n H D a b := by
  have h₁ := h.single (hf.1 ha)
  have h₂ := h.single (hf.1 hb)
  have ht : ((1:ℕ):ℝ) ≤ K^3 := by simpa using h.length_one
  obtain ⟨J,hJ,hj⟩ := h.test ht h₁ h₁ (hf.2.1 a ha) (hf.2.1 a ha)
  obtain ⟨L,hL,hl⟩ := h.test ht h₁ h₂ (hf.2.1 a ha) (hf.2.1 b hb)
  let M := J ⊓ L
  refine ⟨M.map H.subtype,Subgroup.map_subtype_le _,?_,?_⟩
  · rw [log_map]
    have hi : log M.index ≤ log J.index + log L.index := by
      have hJ' : 0 < J.index := Subgroup.index_pos
      have hL' : 0 < L.index := Subgroup.index_pos
      exact (Solvable.log_mono_nat Subgroup.index_pos Subgroup.index_inf_le).trans_eq
        (by rw [Nat.cast_mul,log_mul (by positivity) (by positivity)])
    linarith only [hi,hJ,hL,scaled (a:=120) (b:=121) h.hk
      (show 2 ≤ K by linarith only [h.big]) (by decide)]
  rintro _ _ ⟨u,rfl,hu,hiu⟩ ⟨v,rfl,hv,hiv⟩ he hn'
  exact conflict (hf.2.1 a ha) (hf.2.1 b hb) (hf.2.2 a ha b hb)
    (hj.down inf_le_left) (hl.down inf_le_right)
    ((h.degree_permitted hu.1 hn hiu).restrict le_rfl)
    ((h.degree_permitted hv.1 hn hiv).restrict le_rfl)
    he (fun e => hn' ⟨e.1,congrArg Key.letter e.2⟩)

end Data
end LogRank.CharacterMonoid
