module
public import LogRank.CharacterMonoid.Scale

/-! Stable products of bounded factors after a prescribed restriction. -/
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

theorem good_zero (P : Table G A) (H : Subgroup G) (r : ℕ) :
    Good H r 0 (0 : Key P) := by
  refine ⟨P.triv,rfl,⟨by simp,by rw [pow_zero]; exact order_triv P⟩,?_⟩
  let : NeZero (P.dim P.triv) := ⟨by simp⟩
  rw [Tensor.irreducible_iff]
  have ht (g : G) : (P.rep P.triv).chi g = 1 := P.chi_triv g
  simp [ht]

theorem Good.pad {x : Key P} (hx : Good H r n x) (hr : 1 ≤ r) :
    Good H r (n+1) x := by
  obtain ⟨a,he,⟨hd,ho⟩,hs⟩ := hx
  refine ⟨a,he,⟨hd.trans (pow_le_pow_right₀ hr (Nat.le_succ n)),?_⟩,hs⟩
  intro g z v hv he
  obtain ⟨hfin,hl⟩ := ho g z v hv he
  exact ⟨hfin,hl.trans (pow_le_pow_right₀ (by have : 0 < r := hr; exact show 0 < 2*r^2 by positivity) (Nat.le_succ n))⟩

theorem good_product {a b : A} (ha : Sized P r n a) (hb : Sized P r 1 b)
    (hi : (((P.rep b).restrict H).tensor ((P.rep a).restrict H)).Scalar) :
    Good H r (n+1) ((letter b : Key P) + letter a) := by
  let : NeZero (P.dim a) := ⟨Nat.one_le_iff_ne_zero.mp (P.pos a)⟩
  let : NeZero (P.dim b) := ⟨Nat.one_le_iff_ne_zero.mp (P.pos b)⟩
  have hi' : ((P.rep b).tensor (P.rep a)).Scalar := by
    intro M hM
    rw [URep.mem_inter_iff] at hM
    exact hi M fun g => hM g
  obtain ⟨c,hc⟩ := product_iff.mp hi'
  let : NeZero (P.dim c) := ⟨Nat.one_le_iff_ne_zero.mp (P.pos c)⟩
  refine ⟨c,letter_add.mpr hc,⟨?_,?_⟩,?_⟩
  · have hd := congrFun hc 1
    simp only [Pi.mul_apply,Table.chi_one] at hd
    have hd' : P.dim c = P.dim b * P.dim a := by exact_mod_cast hd
    rw [hd',pow_succ']
    exact Nat.mul_le_mul (by simpa using hb.1) ha.1
  · have ht := order_product hb.2 ha.2 hc
    rwa [pow_one,← pow_succ'] at ht
  rw [Tensor.irreducible_iff] at hi ⊢
  simp only [URep.restrict_chi,URep.chi_tensor] at hi ⊢
  simp only [Table.chi] at hc
  rw [hc]
  exact hi

theorem log_map (H : Subgroup G) (J : Subgroup H) :
    log ((J.map H.subtype).index:ℝ) = log (J.index:ℝ) + log (H.index:ℝ) := by
  have hH : 0 < H.index := Subgroup.index_pos
  have hJ : 0 < J.index := Subgroup.index_pos
  rw [Subgroup.index_map_subtype,Nat.cast_mul,log_mul (by positivity) (by positivity)]

namespace Data
variable (h : Data P μ S r K) [Fact (Sections.Small G (K^7))]
include h

theorem test {a b : A} (hn : (n:ℝ) ≤ K^3)
    (ha : Sized P r n a) (hb : Sized P r n b)
    (hia : ((P.rep a).restrict H).Scalar) (hib : ((P.rep b).restrict H).Scalar) :
    ∃ J : Subgroup H, log J.index ≤ K^120 ∧
      Certifies ((P.rep a).restrict H) ((P.rep b).restrict H) J (K^7) := by
  let : NeZero (P.dim a) := ⟨Nat.one_le_iff_ne_zero.mp (P.pos a)⟩
  let : NeZero (P.dim b) := ⟨Nat.one_le_iff_ne_zero.mp (P.pos b)⟩
  have hr : 0 < r := h.rank
  have hd := h.pair_size ha.1 hb.1 hn
  obtain ⟨J,hJ,hc⟩ := Sections.fixed_test ((P.rep a).restrict H) ((P.rep b).restrict H)
    ((Fact.out : Sections.Small G (K^7)).subgroup H)
    (one_le_pow₀ h.hk (n:=7)) (R:=(2*r^2)^n) (by exact show 0 < (2*r^2)^n by positivity) (h.limit hn)
    (by simpa only [Fintype.card_fin] using hd) hia hib
    (fun g => ha.2 g) (fun g => hb.2 g)
  exact ⟨J,hJ.trans h.cost,hc⟩

omit [Fact (Sections.Small G (K^7))] in
theorem select (H : Subgroup G) (hH : log H.index ≤ K^500) :
    ∃ F, P.DegreeReps H S F ∧ μ.prob (fun a => a ∉ F) ≤ (K^500)⁻¹ := by
  obtain ⟨F,hF,he⟩ := h.tests H hH
  refine ⟨F,hF,le_trans (b := μ.prob (fun a => a ∈ S \ F)) ?_ ?_⟩
  · exact Stretched.prob_mono_on μ fun a ha hf => mem_sdiff.mpr ⟨h.supported a ha,hf⟩
  have he' : ∑ a ∈ univ.filter (fun a => a ∈ S \ F), μ a ≤ (K^500)⁻¹ := by
    rw [show univ.filter (fun a => a ∈ S \ F) = S \ F by ext; simp]
    exact he
  rw [sum_filter] at he'
  rw [Law.prob]
  refine le_trans (sum_le_sum ?_) he'
  intro a _
  by_cases ha : a ∈ S \ F <;> simp only [ha,ite_true,ite_false,le_refl]

theorem step (hH : log H.index ≤ K^300) (hn : (n:ℝ) ≤ K^3)
    {x : Key P} (hx : Good H r n x) :
    (letters P μ).prob (fun y => ¬ Good H r (n+1) (y+x)) ≤ (K^500)⁻¹ := by
  obtain ⟨a,rfl,ha,hi⟩ := hx
  obtain ⟨J,hJ,hc⟩ := h.test hn ha ha hi hi
  have hm : log (J.map H.subtype).index ≤ K^500 := by
    rw [log_map]
    refine (add_le_add hJ hH).trans ?_
    linarith only [pow_le_pow_right₀ h.hk (show 120 ≤ 300 by decide),
      scaled (a:=300) (b:=500) h.hk (show 2 ≤ K by linarith only [h.big]) (by decide)]
  obtain ⟨F,hF,hμ⟩ := h.select _ hm
  rw [letters,Stretched.prob_push]
  refine (μ.prob_mono ?_).trans hμ
  intro b he hb
  let : NeZero (P.dim a) := ⟨Nat.one_le_iff_ne_zero.mp (P.pos a)⟩
  let : NeZero (P.dim b) := ⟨Nat.one_le_iff_ne_zero.mp (P.pos b)⟩
  have hb' := h.single (hF.1 hb)
  have hp := h.degree_permitted hb'.1 (by simpa using h.length_one) (hF.2.1 b hb)
  exact he (good_product ha hb' (hc.tensor_scalar hi (hp.restrict le_rfl)))

end Data
end LogRank.CharacterMonoid
