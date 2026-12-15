module

public import LogRank.GroupClosure.Model
import all LogRank.Capacity

/-!
# Capacity of a key-preserving certificate

Normalize the successful completions of a visible certificate. The
general key parent theorem and the short lists for the character table
bound the number of coordinates that resist prediction. The finite
weight calculations are shared with the additive proof.
-/

@[expose] public section
noncomputable section

namespace LogRank.GroupClosure

open Finset Parent Capacity
open scoped Classical

theorem capacity_theorem (d : ℕ) (hd : 1 ≤ d) :
    ∃ D : ℕ, ∀ n m : ℕ, 1 ≤ n → ∀ C c : ℝ, 1 ≤ C → 0 < c → c ≤ 1 →
    ∃ K₀ η : ℝ, 0 < η ∧ ∀ (i : ℕ) (s : Sample d i), K₀ ≤ s.K →
    ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = n →
    ∀ (E : (I → s.A) → Prop) (g : (I → s.A) → s.A) (J : Finset I),
    c ≤ mass s.p E → KeyCert s.P.key s.p E g m C → D < J.card →
    ∃ j ∈ J, ∃ h, Uses (univ.erase j) h ∧ η ≤ mass s.p (fun x => E x ∧ g x = h x) := by
  let D := 6400*d^2
  refine ⟨D,?_⟩
  intro n m hn C c hC hc hc'
  let L := c / C
  have hC' : 0 < C := by linarith
  have hL : 0 < L := div_pos hc hC'
  have hM : 1 ≤ C / L := (one_le_div hL).mpr
    (((div_le_one hC').mpr (hc'.trans hC)).trans hC)
  obtain ⟨N,hN,δ,hδ,hparent⟩ := group_parent_theorem D (n+m) (C/L) (by omega) hM
  refine ⟨GroupEntropy.threshold d (C/L),δ*L,mul_pos hδ hL,?_⟩
  intro i s hK I _ _ hi E g J hm hcert hJ
  let p := s.p
  let key := s.P.key
  have hp := s.law
  obtain ⟨i₀,ok,Y,hout,hok,hY⟩ := hcert
  let Z := total p ok Y
  have hZ : L ≤ Z := total_lower p ok Y hp hC' hm hok
  have hZ' := hL.trans_le hZ
  let μ := fun z y => raw p ok Y z y / Z
  have hco (z y) (h : μ z y ≠ 0) :
      E (z ∘ Sum.inl) ∧ y i₀ = g (z ∘ Sum.inl) ∧ ∑ j, key (z j) = ∑ j, key (y j) := by
    obtain ⟨ho,he⟩ := raw_ok p ok Y z y (div_ne_zero_iff.mp h).1
    obtain ⟨hE,hg,hS⟩ := hout _ _ ho
    rw [he] at hg hS
    exact ⟨hE,hg,by rw [Fintype.sum_sum_type (fun j => key (z j))]; exact hS.symm⟩
  have hsize : Fintype.card (I ⊕ Fin m) = n+m := by
    rw [Fintype.card_sum,hi,Fintype.card_fin]
  have hlists : ∀ ν : s.A → ℝ, IsLaw ν → (∀ x, ν x ≤ C/L * p x) →
      KeyLists key ν N ((2*N)^D) (1/16) := by
    intro ν hν hdom
    exact s.P.short_lists hd s.hB (zero_le_one.trans hM) hK (fun a => (s.supp a).mpr)
      s.size s.images s.flat hν hdom hN
  by_contra! hbad
  apply hJ.not_ge
  rw [← card_map (Function.Embedding.inl (β := Fin m)) (s := J)]
  refine hparent s.A (I ⊕ Fin m) _ hsize key p hp hlists μ
    (fun z y => div_nonneg (raw_nn p ok Y hp.1 z y) hZ'.le) ?_ ?_ ?_
    (fun z y h => (hco z y h).2.2) i₀ (fun z => g (z ∘ Sum.inl)) _
    (fun z y h => (hco z y h).2.1.symm) ?_
  · simp only [μ,← sum_div]
    exact div_self hZ'.ne'
  · intro z
    simp only [μ,← sum_div]
    refine normalize_le (iid_nonneg hp.1 _) hC'.le hL hZ ?_
    rw [raw_left]
    split
    · exact le_mul_of_one_le_left (iid_nonneg hp.1 _) hC
    exact mul_nonneg hC'.le (iid_nonneg hp.1 _)
  · intro y
    simp only [μ,← sum_div]
    refine normalize_le (iid_nonneg hp.1 _) hC'.le hL hZ ?_
    rw [raw_right]
    exact hY y
  · intro j' hj' h hh
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hj'
    have hfix := fix_aux p hp E g (hbad j hj) h hh
    have hpred := raw_predict p ok Y hp E g i₀
      (fun x u ho => ⟨(hout x u ho).1,(hout x u ho).2.1⟩) h
    have hle := (hpred.trans hfix).trans (mul_le_mul_of_nonneg_left hZ hδ.le)
    have hnorm := (div_le_iff₀ hZ').mpr hle
    simpa only [sum_div,ite_div,zero_div] using hnorm

end LogRank.GroupClosure
