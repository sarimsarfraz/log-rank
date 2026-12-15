module

public import LogRank.GroupFourier.Potential

/-!
# Labels under full-image restriction

A good representation determines one irreducible character of the new
group with the same degree. Every translated coefficient of the old block
is supported at this label in the new table.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Matrix Classical
open Finset
namespace LogRank.GroupEntropy.Table

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)


lemma pure_energy (b : A) {t : G → ℂ} (ht : ∀ a, a ≠ b → P.hat a t = 0) :
    ∑ g, ‖t g‖ ^ 2 = (Fintype.card G : ℝ) / P.dim b ^ 2 * P.magnitude t ^ 2 := by
  rw [P.energy_all t, sum_eq_single_of_mem b (mem_univ _), magnitude,
    sum_eq_single_of_mem b (mem_univ _)]
  · intro a _ h
    rw [weight, ht a h, norm_zero]
  intro a _ h
  simp [weight, ht a h]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma exists_label (U : URep G ι)
    (he : ∑ g, U.chi g * conj (U.chi g) = (Fintype.card G : ℂ)) :
    ∃ a, U.chi = P.chi a := by
  by_contra! hn
  have hz (a : A) : P.multiplicity U a = 0 :=
    Nat.eq_zero_of_not_pos fun hp => hn a (P.constituent U he hp)
  have h := P.energy U
  simp [hz, he, Fintype.card_ne_zero] at h

variable {A' : Type} [Fintype A'] {H : Subgroup G} (Q : Table H A')

def shadow (a : A) : A' :=
  if h : (P.rep a).Full H then
    (Q.exists_label ((P.rep a).restrict H) (P.full_energy h)).choose
  else Q.triv

lemma shadow_chi {a : A} (h : (P.rep a).Full H) :
    ((P.rep a).restrict H).chi = Q.chi (P.shadow Q a) := by
  rw [shadow, dite_eq_left h]
  exact (Q.exists_label ((P.rep a).restrict H) (P.full_energy h)).choose_spec

lemma shadow_dim {a : A} (h : (P.rep a).Full H) : P.dim a = Q.dim (P.shadow Q a) := by
  have he := congrFun (P.shadow_chi Q h) 1
  rw [URep.chi_one, Fintype.card_fin, Q.chi_one] at he
  exact_mod_cast he

lemma shadow_eq {a b : A} (ha : (P.rep a).Full H) (hb : (P.rep b).Full H)
    (he : ((P.rep a).restrict H).Equivalent ((P.rep b).restrict H)) :
    P.shadow Q a = P.shadow Q b := by
  apply Q.chi_injective
  rw [← P.shadow_chi Q ha, ← P.shadow_chi Q hb]
  exact funext he.chi_eq

lemma shadow_support {a : A} (ha : (P.rep a).Full H) {b : A'} (hb : b ≠ P.shadow Q a)
    (f : G → ℂ) (u v : G) :
    Q.hat b (cut H u v (P.component a f)) = 0 := by
  refine (P.cut_gram Q u v a).vanish b ?_ (P.hat a f)
  have hz : Q.multiplicity ((P.rep a).restrict H) b = 0 := by
    by_contra! hh
    exact hb (Q.chi_injective ((Q.constituent ((P.rep a).restrict H) (P.full_energy ha)
      (Nat.pos_of_ne_zero hh)).symm.trans (P.shadow_chi Q ha)))
  simp [mixture, hz]

end LogRank.GroupEntropy.Table
