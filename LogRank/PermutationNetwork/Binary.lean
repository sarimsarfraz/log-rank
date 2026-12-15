module
public import LogRank.PermutationNetwork.Pairs

/-!
# A binary permutation network on every finite set

Within a fixed ambient type all recursive networks act trivially
outside their designated subsets. Thus two networks on disjoint
subsets can share the same layers. The recursion below gives exactly
2k layers for each set of size at most 2^k, allowing idle layers.
-/

@[expose] public section
noncomputable section
namespace LogRank.PermutationNetwork
open Equiv Finset
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X]

variable {S T : Finset X} {L R : List (List (Finset X))} {σ τ : Perm X}

namespace Binary

def Layout (S : Finset X) (L : List (List (Finset X))) : Prop :=
  ∀ B ∈ L, Good 2 2 B ∧ area B ⊆ S

omit [Fintype X] in
lemma Layout.rest {B : List (Finset X)} (h : Layout S (B::L)) : Layout S L :=
  fun b hb => h b (List.mem_cons_of_mem _ hb)

omit [Fintype X] in
lemma Layout.head {B : List (Finset X)} (h : Layout S (B::L)) :
    Good 2 2 B ∧ area B ⊆ S := h B List.mem_cons_self

lemma Layout.support (h : Layout S L) (hs : Runs free L σ) : σ.support ⊆ S := by
  induction L generalizing σ with
  | nil => simp [hs.of_nil]
  | cons a L ih =>
    obtain ⟨u,v,hu,hv,rfl⟩ := hs.split
    exact supported_same (hu.support.trans h.head.2) (ih h.rest hv)

def parallel (L R : List (List (Finset X))) := List.zipWith (· ++ ·) L R

omit [Fintype X] [DecidableEq X] in
lemma parallel_length (h : L.length = R.length) : (parallel L R).length = L.length := by
  simp [parallel,h]

omit [Fintype X] in
lemma parallel_layout (h : Layout S L) (k : Layout T R) (hd : Disjoint S T) :
    Layout (S ∪ T) (parallel L R) := by
  induction L generalizing R with
  | nil => simp [Layout,parallel]
  | cons a L ih =>
    cases R with
    | nil => simp [Layout,parallel]
    | cons b R =>
      intro c hc
      change c ∈ (a++b) :: parallel L R at hc
      rcases List.mem_cons.mp hc with rfl|hc
      · exact ⟨h.head.1.append k.head.1 (hd.mono h.head.2 k.head.2),
          by rw [area_append]; exact union_subset_union h.head.2 k.head.2⟩
      exact ih h.rest k.rest c hc

lemma parallel_run (h : Layout S L) (k : Layout T R) (hd : Disjoint S T)
    (hl : L.length = R.length) (hs : Runs free L σ) (ht : Runs free R τ) :
    Runs free (parallel L R) (σ*τ) := by
  induction L generalizing R σ τ with
  | nil =>
    have hr : R = [] := List.length_eq_zero_iff.mp hl.symm
    subst R
    rw [hs.of_nil,ht.of_nil,mul_one]
    exact Runs.nil
  | cons a L ih =>
    cases R with
    | nil => simp at hl
    | cons b R =>
      obtain ⟨u,v,hu,hv,rfl⟩ := hs.split
      obtain ⟨w,z,hw,hz,rfl⟩ := ht.split
      have he := (commute (h.rest.support hv) (hw.support.trans k.head.2) hd).eq
      have he' : u*v*(w*z) = (u*w)*(v*z) := by
        rw [mul_assoc,← mul_assoc v,he,mul_assoc,mul_assoc]
      rw [he']
      exact Runs.cons (hu.append hw) (ih h.rest k.rest (Nat.succ.inj hl) hv hz)

lemma split_perm {U : Finset X} (hU : U ⊆ S) (h : σ.support ⊆ S)
    (hs : ∀ x, σ x ∈ U ↔ x ∈ U) :
    ∃ u v : Perm X, u.support ⊆ U ∧ v.support ⊆ S \ U ∧ σ = u*v := by
  let u : Perm X := {
    toFun x := if x ∈ U then σ x else x
    invFun x := if x ∈ U then σ.symm x else x
    left_inv := fun x => by
      by_cases hx : x ∈ U
      · simp [hx,(hs x).mpr hx]
      simp [hx]
    right_inv := fun x => by
      by_cases hx : x ∈ U
      · have hv : σ.symm x ∈ U := (hs _).mp (by simpa)
        simp [hx,hv]
      simp [hx] }
  have hu : u.support ⊆ U := by
    intro x hx
    by_contra hn
    exact Perm.mem_support.mp hx (ite_eq_right hn)
  refine ⟨u,u⁻¹*σ,hu,fun x hx => mem_sdiff.mpr ⟨?_,?_⟩,by simp⟩
  · exact supported_same ((supported_inv hu).trans hU) h hx
  intro hx'
  have he : u x = σ x := ite_eq_left hx'
  apply Perm.mem_support.mp hx
  rw [Perm.mul_apply,← he]
  simp

end Binary

open Binary

/-- The two recursive subnetworks have exactly the same depth even
when their numbers of points differ by one. -/
theorem binary (k : ℕ) (S : Finset X) (hs : S.card ≤ 2^k) :
    ∃ L : List (List (Finset X)), L.length = 2*k ∧ Layout S L ∧
      ∀ σ : Perm X, σ.support ⊆ S → Runs free L σ := by
  induction k generalizing S with
  | zero =>
    refine ⟨[],rfl,by simp [Layout],fun σ h => ?_⟩
    have he := Perm.card_support_le_one.mp ((card_le_card h).trans hs)
    rw [he]
    exact Runs.nil
  | succ k ih =>
    obtain ⟨D⟩ := Pairing.exists_pairing S
    rw [pow_succ] at hs
    obtain ⟨L,hL,hL',hl⟩ := ih D.left (by rw [D.size]; omega)
    obtain ⟨R,hR,hR',hr⟩ := ih (S \ D.left)
      (by rw [card_sdiff_of_subset D.sub,D.size]; omega)
    have hd : Disjoint D.left (S \ D.left) :=
      disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
    have hlr := hL.trans hR.symm
    have hmid : Layout S (parallel L R) := by
      simpa only [union_sdiff_of_subset D.sub] using parallel_layout hL' hR' hd
    refine ⟨D.pairs :: (parallel L R ++ [D.pairs]),?_,?_,fun σ hσ => ?_⟩
    · simp only [List.length_cons,List.length_append,List.length_nil,parallel_length hlr,hL]
      omega
    · intro b hb
      simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|hb|rfl
      · exact ⟨D.good,D.area_sub⟩
      · exact hmid _ hb
      exact ⟨D.good,D.area_sub⟩
    obtain ⟨a,w,b,ha,hb,hw,he,rfl⟩ := D.route hσ
    obtain ⟨u,v,hu,hv,rfl⟩ := split_perm D.sub hw he
    rw [mul_assoc]
    exact Runs.cons ha ((parallel_run hL' hR' hd hlr (hl u hu) (hr v hv)).append (Runs.single hb))

/-- A binary network covering all permutations of an arbitrary finite
type. Every nonempty switch block has exactly two slots. -/
theorem binary_network (X : Type) [Fintype X] [DecidableEq X] :
    ∃ L : List (List (Finset X)), L.length = 2 * Nat.clog 2 (Fintype.card X) ∧
      (∀ B ∈ L, Good 2 2 B) ∧ ∀ σ : Perm X, Runs free L σ := by
  obtain ⟨L,hL,h,h'⟩ := binary (Nat.clog 2 (Fintype.card X)) (univ : Finset X)
    (by rw [card_univ]; exact Nat.le_pow_clog (by decide) _)
  exact ⟨L,hL,fun b hb => (h b hb).1,fun σ => h' σ (subset_univ _)⟩

end LogRank.PermutationNetwork
