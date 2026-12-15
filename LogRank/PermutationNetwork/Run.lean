module
public import LogRank.PermutationNetwork.Spec

/-!
# Products in prescribed slots
The same relation describes a layer of disjoint local switches and
the ordered sequence of layers forming a network.
-/

@[expose] public section
noncomputable section
namespace LogRank.PermutationNetwork
open Equiv Finset
open scoped Classical

variable {X : Type}

def Runs {ι : Type} (P : ι → Perm X → Prop) (L : List ι) (σ : Perm X) : Prop :=
  ∃ p : List (Perm X), List.Forall₂ P L p ∧ p.prod = σ

namespace Runs
variable {ι : Type} {P : ι → Perm X → Prop} {a : ι} {L R : List ι} {σ τ : Perm X}

lemma nil : Runs P [] 1 := ⟨[],.nil,rfl⟩

lemma of_nil (h : Runs P [] σ) : σ = 1 := by
  obtain ⟨l,h,rfl⟩ := h
  rw [List.forall₂_nil_left_iff.mp h,List.prod_nil]

lemma cons (hs : P a σ) (ht : Runs P L τ) : Runs P (a::L) (σ*τ) := by
  obtain ⟨p,hp,rfl⟩ := ht
  exact ⟨_,.cons hs hp,List.prod_cons⟩

lemma single (hs : P a σ) : Runs P [a] σ := by
  simpa only [mul_one] using cons hs nil

lemma split (h : Runs P (a::L) σ) :
    ∃ u v : Perm X, P a u ∧ Runs P L v ∧ σ = u*v := by
  obtain ⟨l,h,rfl⟩ := h
  obtain ⟨u,t,hu,ht,rfl⟩ := List.forall₂_cons_left_iff.mp h
  exact ⟨u,t.prod,hu,⟨t,ht,rfl⟩,List.prod_cons⟩

lemma append (h : Runs P L σ) (k : Runs P R τ) : Runs P (L ++ R) (σ * τ) := by
  induction L generalizing σ with
  | nil => rwa [List.nil_append,h.of_nil,one_mul]
  | cons a l ih =>
    obtain ⟨u,v,hu,hv,rfl⟩ := h.split
    rw [List.cons_append,mul_assoc]
    exact cons hu (ih hv)

end Runs

variable [Fintype X] [DecidableEq X]

def area : List (Finset X) → Finset X
  | [] => ∅
  | b :: B => b ∪ area B

variable {a b c S T : Finset X} {x : X} {B D : List (Finset X)} {σ τ : Perm X}

omit [Fintype X] in
@[simp] lemma area_nil : area ([] : List (Finset X)) = ∅ := rfl

omit [Fintype X] in
@[simp] lemma area_cons : area (b::B) = b ∪ area B := rfl

omit [Fintype X] in
@[simp] lemma area_append (B D : List (Finset X)) : area (B ++ D) = area B ∪ area D := by
  induction B <;> simp [*,union_assoc]

omit [Fintype X] in
lemma mem_area : x ∈ area B ↔ ∃ b ∈ B, x ∈ b := by
  induction B <;> simp [*,or_and_right,exists_or]

omit [Fintype X] in
lemma sub_area (h : b ∈ B) : b ⊆ area B := fun _ hx => mem_area.mpr ⟨b,h,hx⟩

omit [Fintype X] in
lemma disjoint_area : Disjoint b (area B) ↔ ∀ c ∈ B, Disjoint b c := by
  simp only [disjoint_left,mem_area]
  constructor
  · exact fun h c hc _ hx hy => h hx ⟨c,hc,hy⟩
  intro h x hx hy
  obtain ⟨c,hc,hh⟩ := hy
  exact h c hc hx hh

structure Good (lo hi : ℕ) (B : List (Finset X)) : Prop where
  disjoint : B.Pairwise Disjoint
  size : ∀ b ∈ B, lo ≤ b.card ∧ b.card ≤ hi

namespace Good
variable {lo hi : ℕ}

omit [Fintype X] [DecidableEq X] in
lemma nil : Good lo hi ([] : List (Finset X)) := ⟨.nil, by simp⟩

omit [Fintype X] [DecidableEq X] in
lemma tail (h : Good lo hi (b::B)) : Good lo hi B :=
  ⟨(List.pairwise_cons.mp h.disjoint).2, fun c hc => h.size c (List.mem_cons_of_mem _ hc)⟩

omit [Fintype X] in
lemma separate (h : Good lo hi (b::B)) : Disjoint b (area B) :=
  disjoint_area.mpr (List.pairwise_cons.mp h.disjoint).1

omit [Fintype X] [DecidableEq X] in
lemma head (h : Good lo hi (b::B)) : lo ≤ b.card ∧ b.card ≤ hi :=
  h.size b List.mem_cons_self

omit [Fintype X] in
lemma cons (hd : Disjoint b (area B)) (hb : lo ≤ b.card ∧ b.card ≤ hi) (h : Good lo hi B) :
    Good lo hi (b::B) := by
  refine ⟨List.pairwise_cons.mpr ⟨disjoint_area.mp hd,h.disjoint⟩,fun c hc => ?_⟩
  rcases List.mem_cons.mp hc with rfl|hc
  · exact hb
  exact h.size c hc

omit [Fintype X] in
lemma append (h : Good lo hi B) (k : Good lo hi D) (hd : Disjoint (area B) (area D)) :
    Good lo hi (B ++ D) := by
  refine ⟨List.pairwise_append.mpr ⟨h.disjoint,k.disjoint,
    fun b hb c hc => hd.mono (sub_area hb) (sub_area hc)⟩,fun b hb => ?_⟩
  exact (List.mem_append.mp hb).elim (h.size b) (k.size b)

end Good

lemma commute (hσ : σ.support ⊆ S) (hτ : τ.support ⊆ T) (hd : Disjoint S T) :
    Commute σ τ := (Perm.disjoint_iff_disjoint_support.mpr (hd.mono hσ hτ)).commute

lemma supported_mul (hσ : σ.support ⊆ S) (hτ : τ.support ⊆ T) :
    (σ*τ).support ⊆ S ∪ T :=
  (show (σ*τ).support ⊆ _ from Perm.support_mul_le _ _).trans (union_subset_union hσ hτ)

lemma supported_same (hσ : σ.support ⊆ S) (hτ : τ.support ⊆ S) :
    (σ*τ).support ⊆ S := (supported_mul hσ hτ).trans (union_subset Subset.rfl Subset.rfl)

lemma supported_inv (hσ : σ.support ⊆ S) : (σ⁻¹).support ⊆ S := by
  rwa [Perm.support_inv]

lemma outside (hσ : σ.support ⊆ S) (hx : x ∉ S) : σ x = x :=
  Perm.notMem_support.mp (fun h => hx (hσ h))

def slot (P : Perm X → Prop) (b : Finset X) (w : Perm X) := P w ∧ w.support ⊆ b

abbrev free (B : List (Finset X)) (σ : Perm X) := Runs (slot fun _ => True) B σ

abbrev even (B : List (Finset X)) (σ : Perm X) :=
  Runs (slot fun w => w.sign = 1) B σ

variable {P : Perm X → Prop}

lemma Runs.support (h : Runs (slot P) B σ) : σ.support ⊆ area B := by
  induction B generalizing σ with
  | nil => simp [h.of_nil]
  | cons a B ih =>
    obtain ⟨u,v,hu,hv,rfl⟩ := h.split
    exact supported_mul hu.2 (ih hv)

lemma Runs.local_inverse (h : Runs (slot P) B σ) (hp : ∀ w, P w → P w⁻¹)
    (hd : B.Pairwise Disjoint) : Runs (slot P) B σ⁻¹ := by
  induction B generalizing σ with
  | nil => rw [h.of_nil,inv_one]; exact Runs.nil
  | cons a B ih =>
    obtain ⟨u,v,hu,hv,rfl⟩ := h.split
    obtain ⟨ha,hd'⟩ := List.pairwise_cons.mp hd
    rw [(commute hu.2 hv.support (disjoint_area.mpr ha)).eq,mul_inv_rev]
    exact Runs.cons ⟨hp u hu.1,supported_inv hu.2⟩ (ih hv hd')

lemma free_inv (h : free B σ) (hd : B.Pairwise Disjoint) : free B σ⁻¹ :=
  h.local_inverse (fun _ _ => trivial) hd

lemma even_inv (h : even B σ) (hd : B.Pairwise Disjoint) : even B σ⁻¹ :=
  h.local_inverse (fun w hw => (Perm.sign_inv w).trans hw) hd

end LogRank.PermutationNetwork
