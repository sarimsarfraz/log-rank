module

public import LogRank.GroupEntropy.TableRestrictions

/-!
# Independent images of several inputs

Full image in successive kernel intersections gives surjectivity to
the direct product. This supplies the explicit Cn/K estimate used for
regular pairs and for larger finite families.
-/

@[expose] public section
noncomputable section

namespace LogRank.GroupEntropy.Table

open Entropy Entropy.Law Finset Real
open scoped Matrix ComplexConjugate Classical

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)

/-- Every tuple of elements of the individual matrix images has a joint lift in H. -/
def JointFull {I : Type} (H : Subgroup G) (x : I → A) : Prop :=
  ∀ u : I → G, ∃ g ∈ H, ∀ i, (P.rep (x i)).mat g = (P.rep (x i)).mat (u i)

def PairFull (H : Subgroup G) (a b : A) : Prop :=
  ∀ u v : G, ∃ g ∈ H, (P.rep a).mat g = (P.rep a).mat u ∧ (P.rep b).mat g = (P.rep b).mat v

theorem joint_zero (H : Subgroup G) (x : Fin 0 → A) : P.JointFull H x :=
  fun _ => ⟨1,H.one_mem,fun i => Fin.elim0 i⟩

theorem joint_cons (H : Subgroup G) {n : ℕ} (a : A) (x : Fin n → A)
    (ha : (P.rep a).Full H) (hx : P.JointFull (H ⊓ (P.rep a).ker) x) :
    P.JointFull (I := Fin (n+1)) H (Fin.cons a x) := by
  intro u
  obtain ⟨g,hg,he⟩ := ha (u 0)
  obtain ⟨k,⟨hk,hka⟩,he'⟩ := hx (fun i => g⁻¹ * u i.succ)
  refine ⟨g*k,H.mul_mem hg hk,?_⟩
  intro i
  let eq := fun (b : A) (v : G) => (P.rep b).mat (g*k) = (P.rep b).mat v
  change eq ((Fin.cons a x : Fin (n+1) → A) i) (u i)
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.cons_zero]
    dsimp only [eq]
    rw [map_mul,((P.rep a).mem_ker k).mp hka,Matrix.mul_one,he]
  rw [Fin.cons_succ]
  dsimp only [eq]
  rw [map_mul,he',← map_mul,mul_inv_cancel_left]

theorem pair_iff (H : Subgroup G) (a b : A) :
    P.PairFull H a b ↔ (P.rep a).Full H ∧ (P.rep b).Full (H ⊓ (P.rep a).ker) := by
  constructor
  · intro h
    constructor
    · intro u
      obtain ⟨g,hg,he,_⟩ := h u 1
      exact ⟨g,hg,he⟩
    intro u
    obtain ⟨g,hg,he,hb⟩ := h 1 u
    rw [map_one] at he
    exact ⟨g,⟨hg,((P.rep a).mem_ker g).mpr he⟩,hb⟩
  rintro ⟨ha,hb⟩ u v
  obtain ⟨g,hg,he⟩ := ha u
  obtain ⟨k,⟨hk,hka⟩,he'⟩ := hb (g⁻¹*v)
  refine ⟨g*k,H.mul_mem hg hk,?_,?_⟩
  · rw [map_mul,((P.rep a).mem_ker k).mp hka,Matrix.mul_one,he]
  rw [map_mul,he',← map_mul,mul_inv_cancel_left]

theorem pair_comm (H : Subgroup G) (a b : A) (h : P.PairFull H a b) :
    P.PairFull H b a := by
  intro u v
  obtain ⟨g,hg,ha,hb⟩ := h v u
  exact ⟨g,hg,hb,ha⟩

theorem pair_constituent {H : Subgroup G} {a b : A} (h : P.PairFull H a b) :
    ∃ z, P.key a + P.key b = P.key z ∧ (P.rep z).Full H := by
  obtain ⟨ha,hb⟩ := (P.pair_iff H a b).mp h
  obtain ⟨z,hz⟩ := (P.transition a b).exists_pos
  refine ⟨z,?_,P.full_extend inf_le_left inf_le_right ha hb hz⟩
  apply Additive.toMul.injective
  funext g
  exact P.full_tensor inf_le_right hb hz g

variable {S : Finset A} {K B C : ℝ} {μ : A → ℝ} {H : Subgroup G}

theorem kernel_room (hi : P.SmallImages S B) {a : A} (ha : a ∈ S)
    (hH : bits H.index + B ≤ K*B) : bits (H ⊓ (P.rep a).ker).index ≤ K*B := by
  have h := hi a ha
  rw [imageSize_eq] at h
  exact (bits_index_inf _ _).trans ((add_le_add_right h _).trans hH)

theorem fail_full (hnf : P.NoFold μ S K B) (p : Law A) (hs : ∀ a, 0 < p a → a ∈ S)
    (hC : 0 ≤ C) (hdom : ∀ x, p x ≤ C * μ x) (hH : bits H.index ≤ K*B) :
    fail p (fun a => (P.rep a).Full H) ≤ C * K⁻¹ := by
  obtain ⟨F,⟨_,hg,_⟩,hm⟩ := hnf H hH
  calc
    _ ≤ fail p (· ∈ F) := by
      refine p.E_mono fun a _ => ?_
      by_cases ha : a ∈ F
      · simp [hg a ha,ha]
      simp [ha]
      split <;> simp
    _ = ∑ a ∈ S \ F, p a := fail_mem_eq _ _ _ hs
    _ ≤ ∑ a ∈ S \ F, C * μ a := sum_le_sum (fun _ _ => hdom _)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hm hC

theorem joint_fail (hi : P.SmallImages S B) (hnf : P.NoFold μ S K B)
    (p : Law A) (hs : ∀ a, 0 < p a → a ∈ S)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hK : 0 ≤ K) (hdom : ∀ x, p x ≤ C * μ x)
    (n : ℕ) (hH : bits H.index + n*B ≤ K*B) :
    fail (p.samples (Fin n)) (P.JointFull H) ≤ (n:ℝ) * (C * K⁻¹) := by
  induction n generalizing H with
  | zero =>
    simp only [fail,joint_zero,ite_true,E_const,Nat.cast_zero,zero_mul,le_refl]
  | succ n ih =>
    let q := p.samples (Fin n)
    have hHH : bits H.index ≤ K*B :=
      le_trans (le_add_of_nonneg_right (by positivity)) hH
    have h₀ := P.fail_full hnf p hs hC hdom hHH
    have hstep (a : A) (ha : 0 < p a) :
        q.E (fun y => if P.JointFull (I := Fin (n+1)) H (Fin.cons a y) then 0 else 1) ≤
        (if (P.rep a).Full H then 0 else 1) + n * (C * K⁻¹) := by
      by_cases h : (P.rep a).Full H
      · rw [ite_eq_left h,zero_add]
        have he := hi a (hs a ha)
        rw [imageSize_eq] at he
        have hD : bits (H ⊓ (P.rep a).ker).index + n*B ≤ K*B := by
          push_cast at hH
          linarith [bits_index_inf H (P.rep a).ker]
        refine le_trans ?_ (ih hD)
        refine q.E_mono fun y _ => ?_
        split
        · split <;> simp
        next hn =>
          rw [ite_eq_right (fun hy => hn (P.joint_cons H a y h hy))]
      rw [ite_eq_right h]
      exact q.E_le_of_forall_le fun _ _ => by split <;> linarith [show 0 ≤ (n:ℝ) * (C*K⁻¹) by positivity]
    rw [fail,E_samples_succ,Nat.cast_succ]
    refine (p.E_mono hstep).trans ?_
    rw [E_add,E_const,add_mul,one_mul,add_comm (_ * (C * K⁻¹))]
    exact add_le_add_left h₀ _

theorem independent_images (hi : P.SmallImages S B) (hnf : P.NoFold μ S K B)
    {ν : A → ℝ} (hν : IsLaw ν) (hs : ∀ a, μ a ≠ 0 → a ∈ S)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hK : 0 ≤ K) (hdom : ∀ x, ν x ≤ C * μ x)
    (n : ℕ) (hH : bits H.index + n*B ≤ K*B) :
    (∑ x : Fin n → A, if P.JointFull H x then 0 else iid ν x) ≤ C * n / K := by
  let p : Law A := ⟨ν,hν.1,hν.2⟩
  have hS (a : A) (ha : 0 < p a) : a ∈ S := by
    apply hs
    intro he
    have hd := hdom a
    rw [he,mul_zero] at hd
    exact ha.not_ge hd
  have h := P.joint_fail hi hnf p hS hB hC hK hdom n hH
  rw [show C * (n:ℝ) / K = n * (C * K⁻¹) by ring]
  simpa only [fail,E,samples_apply,iid,mul_ite,mul_zero,mul_one,p] using h

end LogRank.GroupEntropy.Table
