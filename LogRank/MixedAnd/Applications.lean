module
public import LogRank.MixedAnd.Dictionary

/-!
# Intersection-closed column bases and dictionary characterizations

The basis theorem requires closure only on the selected columns.
The two equivalences leave the unrestricted log-rank conjecture open.
-/
@[expose] public section
noncomputable section
namespace LogRank.MixedAnd
open Finset Switching
open scoped Classical

variable {X Y A : Type} {f : X → Y → Bool} {r q : ℕ}

lemma closed_dictionary (K : Finset A) (a : A → X → Bool) (b : Y → ℝ) (c : Y → A → ℝ)
    (h : ∀ x y, bit (f x y) = b y + ∑ i ∈ K with a i x = true, c y i)
    (hc : ∀ x x', ∃ z, ∀ i ∈ K, a i z = (a i x && a i x')) :
    Dictionary f K.card 2 := by
  have hi (L : Finset X) (hl : L.Nonempty) :
      ∃ z, ∀ i ∈ K, (∀ x ∈ L, a i x = true) ↔ a i z = true := by
    induction L using Finset.induction_on with
    | empty => simp at hl
    | @insert x L hx ih =>
      rcases L.eq_empty_or_nonempty with rfl|hn
      · exact ⟨x,by simp⟩
      obtain ⟨u,hu⟩ := ih hn
      obtain ⟨z,hz⟩ := hc x u
      refine ⟨z,fun i hi => ?_⟩
      rw [hz i hi,Bool.and_eq_true,← hu i hi]
      simp
  refine ⟨A,K,a,b,c,le_rfl,fun x y => (h x y).trans (meet_singleton ..).symm,?_⟩
  intro y
  refine ⟨{0,1},by simp,fun L hL => ?_⟩
  obtain ⟨z,hz⟩ := hi L hL
  rw [meetValue,filter_congr hz,← h]
  cases f z y <;> simp [bit]

/-- A rank-sized independent family of original columns whose row
patterns are closed under pairwise intersection. -/
theorem intersection_basis [Fintype X] [Fintype Y] (f : X → Y → Bool) (K : Finset Y)
    (hk : K.card = Switching.rank f)
    (hi : LinearIndependent ℝ (fun i : K => fun x => bit (f x i.val)))
    (hc : ∀ x x', ∃ z, ∀ i ∈ K, f z i = (f x i && f x' i)) :
    Protocol f (32000 * (Nat.clog 2 (2 + Switching.rank f))^6) := by
  let V (y : Y) (x : X) := bit (f x y)
  let B (i : K) := V i.val
  have he : Submodule.span ℝ (Set.range B) = Submodule.span ℝ (Set.range V) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨i.val,rfl⟩
    have ht := linearIndependent_iff_card_eq_finrank_span.mp hi
    rw [Fintype.card_coe,hk] at ht
    exact ht.symm.trans (Matrix.rank_eq_finrank_span_cols (Matrix.of fun x y => bit (f x y)))
  have hcol (y : Y) : V y ∈ Submodule.span ℝ (Set.range B) := by
    rw [he]
    exact Submodule.subset_span (Set.mem_range_self y)
  choose c hcs using fun y => (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hcol y)
  let a (i : K) (x : X) := f x i.val
  have hm : Dictionary f (univ : Finset K).card 2 := by
    refine closed_dictionary univ a (fun _ => 0) c ?_ ?_
    · intro x y
      rw [zero_add,sum_filter]
      simpa [a,B,V,bit,Finset.sum_apply,mul_ite] using (congrFun (hcs y) x).symm
    intro x x'
    obtain ⟨z,hz⟩ := hc x x'
    exact ⟨z,fun i _ => hz i.val i.property⟩
  rw [card_univ,Fintype.card_coe,hk] at hm
  exact hm.protocol (by decide)

def BinaryClosure : Prop :=
  ∃ C p : ℕ, ∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool),
    Dictionary f (2^(C * (Nat.clog 2 (2 + Switching.rank f))^p)) 2

def BoundedClosure : Prop :=
  ∃ C p : ℕ, ∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool),
    let n := C * (Nat.clog 2 (2 + Switching.rank f))^p
    Dictionary f (2^n) (n+2)

theorem binary_of_logrank : Conjecture → BinaryClosure := by
  rintro ⟨C,p,h⟩
  exact ⟨C,p,fun f => dictionary_of_protocol (h f)⟩

theorem bounded_of_binary : BinaryClosure → BoundedClosure := by
  rintro ⟨C,p,h⟩
  refine ⟨C,p,?_⟩
  intro X Y _ _ f
  obtain ⟨A,K,a,b,c,hk,he,hr⟩ := h f
  refine ⟨A,K,a,b,c,hk,he,fun y => ?_⟩
  obtain ⟨R,hR,hv⟩ := hr y
  exact ⟨R,hR.trans (Nat.le_add_left ..),hv⟩

theorem logrank_of_bounded : BoundedClosure → Conjecture := by
  rintro ⟨C,p,h⟩
  refine ⟨2000 * (C+2)^10,p*10,?_⟩
  intro X Y _ _ f
  let d := Nat.clog 2 (2 + Switching.rank f)
  let n := C*d^p
  have hd : 1 ≤ d := Nat.clog_pos (by decide) (by omega)
  have he : n+2 ≤ (C+2)*d^p := by
    rw [add_mul]
    have := Nat.one_le_pow p d hd
    unfold n
    omega
  have hl : Nat.clog 2 (2 + 2^n) ≤ n+2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    have := Nat.one_le_pow n 2 (by decide)
    omega
  refine ((h f).protocol (by omega)).mono ?_
  change 2000 * (n+2)^4 * (Nat.clog 2 (2+2^n))^6 ≤ 2000 * (C+2)^10 * d^(p*10)
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _))
    (Nat.pow_le_pow_left (hl.trans he) _)).trans ?_
  rw [pow_mul]
  exact le_of_eq (by ring)

/-- Either a binary or a polylogarithmic bound on closure range
gives an equivalent formulation of unrestricted log-rank. -/
theorem dictionary_equivalence :
    (Conjecture ↔ BinaryClosure) ∧ (Conjecture ↔ BoundedClosure) :=
  ⟨⟨binary_of_logrank,fun h => logrank_of_bounded (bounded_of_binary h)⟩,
   ⟨fun h => bounded_of_binary (binary_of_logrank h),logrank_of_bounded⟩⟩

end LogRank.MixedAnd
