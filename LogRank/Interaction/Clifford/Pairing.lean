module

public import LogRank.Interaction.Clifford.Inertia
public import LogRank.Interaction.Clifford.Coarse

/-!
# Character inner products over a system of imprimitivity

A diagonal pairing on a common label space descends to the stabilizer
of a single label. The formula is exact after normalization by the group
order. Irreducibility of only the first partitioned factor suffices.
-/
@[expose] public section
noncomputable section
namespace LogRank.Interaction.Clifford
open GroupEntropy Finset
open scoped Matrix ComplexConjugate Classical

variable {G ι κ μ ν X Z B : Type} [Group G] [Fintype G]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
  [Fintype X] [Fintype Z] [Fintype B]

def overlap (U : URep G ι) (V : URep G κ) : ℕ := Module.finrank ℂ (U.inter V)

def pairing (U : URep G ι) (V : URep G κ) (f k : G → ℂ) : ℂ :=
  ∑ g : G, (U.chi g * f g) * conj (V.chi g * k g)

variable (U : URep G ι) (V : URep G κ) {W : URep G μ} {Y : URep G ν}

theorem pairing_char :
    pairing U V W.chi Y.chi = (Fintype.card G:ℂ) * overlap (U.tensor W) (V.tensor Y) := by
  refine Eq.trans ?_ ((U.tensor W).char_inner (V.tensor Y))
  simp only [pairing,URep.chi_tensor]

theorem pairing_sum_left (f : X → G → ℂ) (k : G → ℂ) :
    pairing U V (fun g => ∑ x, f x g) k = ∑ x, pairing U V (f x) k := by
  simp only [pairing,mul_sum,sum_mul]
  rw [sum_comm]

theorem pairing_sum_right (f : G → ℂ) (k : Z → G → ℂ) :
    pairing U V f (fun g => ∑ z, k z g) = ∑ z, pairing U V f (k z) := by
  simp only [pairing,mul_sum,map_sum]
  rw [sum_comm]

theorem pairing_zero_left (k : G → ℂ) : pairing U V (fun _ => 0) k = 0 := by simp [pairing]

theorem pairing_zero_right (f : G → ℂ) : pairing U V f (fun _ => 0) = 0 := by simp [pairing]

def sectionPair {α : G →* Equiv.Perm X} {γ : G →* Equiv.Perm Z}
    (S : System W α) (T : System Y γ) (x : X) (z : Z) : ℂ :=
  pairing U V (S.partialChar x) (T.partialChar z)

section General
variable {α : G →* Equiv.Perm X} {γ : G →* Equiv.Perm Z}
  (S : System W α) (T : System Y γ)

theorem sectionPair_left {x : X} (hx : x ∉ S.labels) (z : Z) : sectionPair U V S T x z = 0 := by
  rw [sectionPair,show S.partialChar x = (fun _ => 0) from funext (S.partialChar_zero hx),
    pairing_zero_left]

theorem sectionPair_right (x : X) {z : Z} (hz : z ∉ T.labels) : sectionPair U V S T x z = 0 := by
  rw [sectionPair,show T.partialChar z = (fun _ => 0) from funext (T.partialChar_zero hz),
    pairing_zero_right]

theorem sectionPair_active {x : X} {z : Z} (hne : sectionPair U V S T x z ≠ 0) :
    x ∈ S.labels ∧ z ∈ T.labels :=
  ⟨by_contra fun h => hne (sectionPair_left U V S T h z),
   by_contra fun h => hne (sectionPair_right U V S T x h)⟩

theorem sectionPair_sum :
    ∑ x, ∑ z, sectionPair U V S T x z = pairing U V W.chi Y.chi := by
  have hw : W.chi = fun g => ∑ x, S.partialChar x g := funext fun g => (S.sum_partialChar g).symm
  have hy : Y.chi = fun g => ∑ z, T.partialChar z g := funext fun g => (T.sum_partialChar g).symm
  rw [hw,hy,pairing_sum_left]
  exact sum_congr rfl fun x _ => (pairing_sum_right U V _ _).symm

theorem sectionPair_move (g : G) (x : X) (z : Z) :
    sectionPair U V S T (α g x) (γ g z) = sectionPair U V S T x z := by
  symm
  refine Fintype.sum_equiv (MulAut.conj g).toEquiv _ _ fun k => ?_
  change _ = (U.chi (g*k*g⁻¹) * S.partialChar (α g x) (g*k*g⁻¹)) *
    conj (V.chi (g*k*g⁻¹) * T.partialChar (γ g z) (g*k*g⁻¹))
  rw [S.partialChar_conj,T.partialChar_conj,U.chi_conj,V.chi_conj]

theorem sectionPair_coarse (r : X → B) (s : Z → B) (β : G →* Equiv.Perm B)
    (hr : ∀ g x, r (α g x) = β g (r x)) (hs : ∀ g z, s (γ g z) = β g (s z))
    (a b : B) :
    sectionPair U V (S.coarse r β hr) (T.coarse s β hs) a b =
      ∑ x, ∑ z, if r x = a ∧ s z = b then sectionPair U V S T x z else 0 := by
  let f : X → G → ℂ := fun x g => if r x = a then S.partialChar x g else 0
  let k : Z → G → ℂ := fun z g => if s z = b then T.partialChar z g else 0
  have hw : (S.coarse r β hr).partialChar a = (fun g => ∑ x, f x g) :=
    funext (S.coarse_partialChar r β hr a)
  have hy : (T.coarse s β hs).partialChar b = (fun g => ∑ z, k z g) :=
    funext (T.coarse_partialChar s β hs b)
  rw [sectionPair,hw,hy,pairing_sum_left]
  refine sum_congr rfl fun x _ => ?_
  rw [pairing_sum_right]
  refine sum_congr rfl fun z _ => ?_
  by_cases hx : r x = a <;> by_cases hz : s z = b <;>
    simp [f,k,hx,hz,sectionPair,pairing_zero_left,pairing_zero_right]

theorem sectionPair_coarse_diagonal (r : X → B) (s : Z → B) (β : G →* Equiv.Perm B)
    (hr : ∀ g x, r (α g x) = β g (r x)) (hs : ∀ g z, s (γ g z) = β g (s z))
    (h : ∀ x ∈ S.labels, ∀ z ∈ T.labels, sectionPair U V S T x z ≠ 0 → r x = s z)
    (a b : B) (hne : a ≠ b) :
    sectionPair U V (S.coarse r β hr) (T.coarse s β hs) a b = 0 := by
  rw [sectionPair_coarse]
  refine sum_eq_zero fun x _ => sum_eq_zero fun z _ => ?_
  split
  · by_contra hn
    obtain ⟨hx,hz⟩ := sectionPair_active U V S T hn
    obtain ⟨rfl,rfl⟩ := ‹r x = a ∧ s z = b›
    exact hne (h _ hx _ hz hn)
  rfl

end General

section Diagonal
variable {β : G →* Equiv.Perm B} (S : System W β) (T : System Y β)

theorem diagonal_pair (h : ∀ a b, a ≠ b → sectionPair U V S T a b = 0) :
    pairing U V W.chi Y.chi = ∑ b ∈ S.labels, sectionPair U V S T b b := by
  rw [← sectionPair_sum U V S T]
  refine Eq.trans ?_ (sum_subset (subset_univ _) (fun b _ hb => sectionPair_left U V S T hb b)).symm
  exact sum_congr rfl fun b _ =>
    sum_eq_single_of_mem b (mem_univ _) (fun c _ hc => h _ _ (Ne.symm hc))

theorem sectionPair_stabilizer (b : B) :
    sectionPair U V S T b b =
      pairing (U.restrict (inertia β b)) (V.restrict (inertia β b))
        (S.block b).chi (T.block b).chi := by
  rw [sectionPair,pairing,sum_supported (inertia β b) _ (fun _ hg => by
    rw [S.partialChar_vanish hg,mul_zero,zero_mul])]
  simp only [pairing,S.block_char,T.block_char,URep.restrict_chi]

theorem pairing_descent (hW : W.Scalar) {b : B} (hb : b ∈ S.labels)
    (h : ∀ a c, a ≠ c → sectionPair U V S T a c = 0) :
    pairing U V W.chi Y.chi = ((inertia β b).index:ℂ) *
      pairing (U.restrict (inertia β b)) (V.restrict (inertia β b))
        (S.block b).chi (T.block b).chi := by
  rw [diagonal_pair U V S T h,S.index hW hb,← sectionPair_stabilizer]
  have he (c : B) (hc : c ∈ S.labels) :
      sectionPair U V S T c c = sectionPair U V S T b b := by
    obtain ⟨g,rfl⟩ := S.transitive hW hb hc
    exact sectionPair_move U V S T g b b
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]

theorem overlap_descent (hW : W.Scalar) {b : B} (hb : b ∈ S.labels)
    (h : ∀ a c, a ≠ c → sectionPair U V S T a c = 0) :
    overlap (U.tensor W) (V.tensor Y) =
      overlap ((U.restrict (inertia β b)).tensor (S.block b))
        ((V.restrict (inertia β b)).tensor (T.block b)) := by
  have he := pairing_descent U V S T hW hb h
  rw [pairing_char,pairing_char,← mul_assoc,← Nat.cast_mul (inertia β b).index,
    ← Nat.card_eq_fintype_card (α := ↥(inertia β b)),(inertia β b).index_mul_card,Nat.card_eq_fintype_card] at he
  exact Nat.cast_injective (R := ℂ)
    (mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) he)

theorem overlap_disjoint (hd : Disjoint S.labels T.labels)
    (h : ∀ a c, a ≠ c → sectionPair U V S T a c = 0) :
    overlap (U.tensor W) (V.tensor Y) = 0 := by
  have he := diagonal_pair U V S T h
  rw [pairing_char,sum_eq_zero (fun b hb =>
    sectionPair_right U V S T b (Finset.disjoint_left.mp hd hb))] at he
  exact Nat.cast_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

theorem overlap_positive_labels (hW : W.Scalar) (hY : Y.Scalar)
    (h : ∀ a c, a ≠ c → sectionPair U V S T a c = 0)
    (hp : 0 < overlap (U.tensor W) (V.tensor Y)) :
    S.labels = T.labels := by
  have hn : ¬ Disjoint S.labels T.labels := fun hd =>
    hp.ne' (overlap_disjoint U V S T hd h)
  obtain ⟨b,hb,hb'⟩ := Finset.not_disjoint_iff.mp hn
  ext c
  constructor
  · intro hc
    obtain ⟨g,rfl⟩ := S.transitive hW hb hc
    exact (T.mem_labels_move g b).mpr hb'
  intro hc
  obtain ⟨g,rfl⟩ := T.transitive hY hb' hc
  exact (S.mem_labels_move g b).mpr hb

end Diagonal
end LogRank.Interaction.Clifford
