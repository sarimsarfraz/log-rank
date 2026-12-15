module
public import LogRank.PermutationNetwork.Binary

/-!
# Making each layer even

Fix a pair of points once for the entire network. Combine all binary
blocks touching that pair into one block of size at most four. This
allows a parity correction at the end of any layer and the inverse
correction at the start of the next.
-/

@[expose] public section
noncomputable section
namespace LogRank.PermutationNetwork
open Equiv Finset
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X]

variable {T : Finset X} {B : List (Finset X)} {σ : Perm X}

namespace Parity

lemma correction (ht : 2 ≤ T.card) (σ : Perm X) :
    ∃ p : Perm X, p.support ⊆ T ∧ (σ*p).sign = 1 := by
  rcases Int.units_eq_one_or σ.sign with h|h
  · exact ⟨1,by simp,by rwa [mul_one]⟩
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp ht
  refine ⟨swap x y,?_,?_⟩
  · rw [Perm.support_swap hxy]
    exact insert_subset hx (singleton_subset_iff.mpr hy)
  rw [Perm.sign_mul,Perm.sign_swap hxy,h,Int.units_mul_self]

theorem collect (T : Finset X) (h : Good 2 2 B) :
    ∃ (E : Finset X) (C : List (Finset X)), Good 2 2 C ∧
      T ⊆ E ∧ E ⊆ T ∪ area B ∧ area C ⊆ area B ∧ Disjoint E (area C) ∧
      E.card ≤ T.card + (T ∩ area B).card ∧
      ∀ σ, free B σ → free (E::C) σ := by
  induction B with
  | nil =>
    refine ⟨T,[],Good.nil,Subset.rfl,by simp,Subset.rfl,by simp,by simp,fun σ hσ => ?_⟩
    rw [hσ.of_nil]
    exact Runs.single ⟨trivial,by simp⟩
  | cons b B ih =>
    obtain ⟨E,C,hC,ht,he,hc,hd,hs,hf⟩ := ih h.tail
    have hb := h.separate
    have hb' := hb.mono_right hc
    have hcard : (T ∩ area (b::B)).card = (T ∩ b).card + (T ∩ area B).card := by
      rw [area_cons,inter_union_distrib_left,
        card_union_of_disjoint (hb.mono inter_subset_right inter_subset_right)]
    by_cases htb : Disjoint T b
    · have hbe : Disjoint b E := (disjoint_union_right.mpr ⟨htb.symm,hb⟩).mono_right he
      refine ⟨E,b::C,Good.cons hb' h.head hC,ht,?_,?_,?_,by omega,fun σ hσ => ?_⟩
      · exact he.trans (union_subset_union Subset.rfl subset_union_right)
      · exact union_subset_union Subset.rfl hc
      · exact disjoint_union_right.mpr ⟨hbe.symm,hd⟩
      obtain ⟨u,v,hu,hv,rfl⟩ := hσ.split
      obtain ⟨w,z,hw,hz,rfl⟩ := (hf v hv).split
      rw [← mul_assoc,(commute hu.2 hw.2 hbe).eq,mul_assoc]
      exact Runs.cons hw (Runs.cons hu hz)
    refine ⟨E ∪ b,C,hC,ht.trans subset_union_left,?_,hc.trans subset_union_right,
      disjoint_union_left.mpr ⟨hd,hb'⟩,?_,fun σ hσ => ?_⟩
    · exact union_subset (he.trans (union_subset_union Subset.rfl subset_union_right))
        (subset_union_left.trans subset_union_right)
    · have hi := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp htb)
      have hi' := card_le_card (inter_subset_inter ht (Subset.rfl : b ⊆ b))
      have he' := card_union_add_card_inter E b
      have hb'' := h.head.2
      omega
    obtain ⟨u,v,hu,hv,rfl⟩ := hσ.split
    obtain ⟨w,z,hw,hz,rfl⟩ := (hf v hv).split
    rw [← mul_assoc]
    exact Runs.cons ⟨trivial,by rw [union_comm]; exact supported_mul hu.2 hw.2⟩ hz

theorem combine (ht : T.card = 2) (h : Good 2 2 B) :
    ∃ D, Good 2 4 D ∧
      ∀ u v σ : Perm X, u.support ⊆ T → v.support ⊆ T → free B σ → free D (u*σ*v) := by
  obtain ⟨E,C,hC,hT,_,_,hd,hs,hf⟩ := collect T h
  have he : 2 ≤ E.card ∧ E.card ≤ 4 := by
    have hh : (T ∩ area B).card ≤ T.card := card_le_card inter_subset_left
    have hl := card_le_card hT
    omega
  have hC' : Good 2 4 C :=
    ⟨hC.disjoint,fun b hb => ⟨(hC.size b hb).1,(hC.size b hb).2.trans (by decide)⟩⟩
  refine ⟨E::C,Good.cons hd he hC',fun u v σ hu hv hσ => ?_⟩
  obtain ⟨w,z,hw,hz,rfl⟩ := (hf σ hσ).split
  rw [← mul_assoc u,mul_assoc _ z,(commute hz.support (hv.trans hT) hd.symm).eq,← mul_assoc]
  exact Runs.cons ⟨trivial,supported_same (supported_same (hu.trans hT) hw.2) (hv.trans hT)⟩ hz

def balanced (B : List (Finset X)) (σ : Perm X) := free B σ ∧ σ.sign = 1

theorem stages (ht : T.card = 2) (L : List (List (Finset X)))
    (h : ∀ B ∈ L, Good 2 2 B) :
    ∃ R, R.length = L.length ∧ (∀ B ∈ R, Good 2 4 B) ∧
      ∀ u σ : Perm X, u.support ⊆ T → Runs free L σ → (u*σ).sign = 1 →
        Runs balanced R (u*σ) := by
  induction L with
  | nil =>
    refine ⟨[],rfl,by simp,fun u σ hu hσ he => ?_⟩
    rw [hσ.of_nil,mul_one] at he ⊢
    have hcard := (card_le_card hu).trans_eq ht
    have h₀ : u = 1 := by
      by_contra hn
      have h₂ := le_antisymm hcard (Perm.two_le_card_support_of_ne_one hn)
      obtain ⟨x,y,hxy,rfl⟩ := Perm.card_support_eq_two.mp h₂
      rw [Perm.sign_swap hxy] at he
      exact absurd he (by decide)
    rw [h₀]
    exact Runs.nil
  | cons b L ih =>
    obtain ⟨D,hD,hf⟩ := combine ht (h _ List.mem_cons_self)
    obtain ⟨R,hR,hR',hr⟩ := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    refine ⟨D::R,by simp [hR],fun c hc => ?_,fun u σ hu hσ he => ?_⟩
    · rcases List.mem_cons.mp hc with rfl|hc
      · exact hD
      exact hR' _ hc
    obtain ⟨w,z,hw,hz,rfl⟩ := hσ.split
    obtain ⟨v,hv,hv'⟩ := correction ht.ge (u*w)
    have hmul : u*(w*z) = (u*w*v)*(v⁻¹*z) := by simp [mul_assoc]
    rw [hmul,Perm.sign_mul,hv',one_mul] at he
    rw [hmul]
    exact Runs.cons ⟨hf _ _ _ hu hv hw,hv'⟩ (hr v⁻¹ z (supported_inv hv) hz he)

end Parity
end LogRank.PermutationNetwork
