module

public import LogRank.ScaleTransfer.BlockRoot

/-!
# Regrouping repeated observations

Each readout is factored into a sequence of full blocks and a final
Euclidean part. Products respect this order because the scalar
multipliers commute. Only one incomplete block per atom is charged.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H : Type} [Fintype H] {b m n : ℕ} {L : Gauge (Fin b → H)}
  {A : ∀ k, (H → ℂ) → (Fin k → H) → ℂ} {f g : (H → ℂ) → ℂ} {r s : ℝ}

/-- A readout consuming n factors, with any number of remaining factors. -/
def Segment (A : ∀ k, (H → ℂ) → (Fin k → H) → ℂ)
    (n : ℕ) (f : (H → ℂ) → ℂ) (r : ℝ) : Prop :=
  ∀ m, Reads (A (n+m)) (A m) f r

lemma Segment.empty (A : ∀ k, (H → ℂ) → (Fin k → H) → ℂ) :
    Segment A 0 1 1 := by
  intro m
  rw [zero_add]
  exact Reads.refl _

lemma Segment.mul (h : Segment A n f r) (hr : 0 ≤ r) (h' : Segment A m g s) :
    Segment A (n+m) (fun x => f x * g x) (r*s) := by
  intro k
  rw [add_assoc]
  exact (h _).comp hr (h' _)

lemma Segment.plain (u : H → ℂ) (n : ℕ) :
    Segment pw n (fun v => (v ⬝ᵥ u)^n) (cnorm u ^ n) :=
  fun m => Reads.power id n m u

def ReadGroup (L : Gauge (Fin b → H)) (n : ℕ) (f : (H → ℂ) → ℂ) (r : ℝ) : Prop :=
  ∃ i j f₁ f₂ r₁ r₂, n = i+j ∧ (∀ x, f x = f₁ x * f₂ x) ∧
    0 ≤ r₁ ∧ 0 ≤ r₂ ∧ r₁*r₂ ≤ r ∧
    Segment (filtered L) i f₁ r₁ ∧ Segment pw j f₂ r₂

namespace ReadGroup

lemma mono (h : ReadGroup L n f r) (hr : r ≤ s) : ReadGroup L n f s := by
  obtain ⟨i,j,f₁,f₂,r₁,r₂,a,c,d,e,h',q,w⟩ := h
  exact ⟨i,j,f₁,f₂,r₁,r₂,a,c,d,e,h'.trans hr,q,w⟩

lemma congr (h : ReadGroup L n f r) (he : ∀ x, f x = g x) : ReadGroup L n g r :=
  (funext he : f = g) ▸ h

lemma read (h : ReadGroup L n f r) (m : ℕ) :
    Reads (filtered L (n+m)) (pw m) f r := by
  obtain ⟨i,j,f₁,f₂,r₁,r₂,rfl,e,h₁,_,hr,ha,hb⟩ := h
  rw [add_assoc]
  exact (((ha _).comp h₁ ((block_free L _).one_comp (hb m))).mono hr).congr
    (fun v => (e v).symm)

lemma active (L : Gauge (Fin b → H)) (hr : 0 ≤ r)
    (h : Segment (filtered L) n f r) : ReadGroup L n f r :=
  ⟨n,0,f,1,r,1,(add_zero _).symm,by simp,hr,zero_le_one,by rw [mul_one],h,Segment.empty _⟩

lemma ordinary (L : Gauge (Fin b → H)) (hr : 0 ≤ r) (h : Segment pw n f r) :
    ReadGroup L n f r :=
  ⟨0,n,1,f,1,r,(zero_add _).symm,by simp,zero_le_one,hr,by rw [one_mul],Segment.empty _,h⟩

lemma empty (L : Gauge (Fin b → H)) : ReadGroup L 0 1 1 :=
  ordinary L zero_le_one (Segment.empty _)

lemma plain (L : Gauge (Fin b → H)) (u : H → ℂ) (n : ℕ) :
    ReadGroup L n (fun v => (v ⬝ᵥ u)^n) (cnorm u ^ n) :=
  ordinary L (pow_nonneg (cnorm_nn _) _) (Segment.plain _ _)

lemma mul (h : ReadGroup L n f r) (h' : ReadGroup L m g s) :
    ReadGroup L (n+m) (fun x => f x * g x) (r*s) := by
  obtain ⟨i,j,f₁,f₂,r₁,r₂,rfl,hf,ha,hb,hc,h₁,h₂⟩ := h
  obtain ⟨k,l,g₁,g₂,s₁,s₂,rfl,hg,hd,he,hh,h₃,h₄⟩ := h'
  refine ⟨i+k,j+l,_,_,_,_,by omega,?_,mul_nonneg ha hd,mul_nonneg hb he,?_,
    h₁.mul ha h₃,h₂.mul hb h₄⟩
  · exact fun v => by dsimp only; rw [hf,hg,mul_mul_mul_comm]
  rw [mul_mul_mul_comm]
  exact mul_le_mul hc hh (mul_nonneg hd he) ((mul_nonneg ha hb).trans hc)

lemma pow (h : ReadGroup L n f r) (k : ℕ) :
    ReadGroup L (k*n) (fun x => (f x)^k) (r^k) := by
  induction k with
  | zero => simpa [show (fun _ : H → ℂ => (1:ℂ)) = 1 from rfl] using empty L
  | succ k ih =>
    rw [Nat.succ_mul,pow_succ]
    exact (ih.mul h).congr fun _ => (pow_succ _ _).symm

lemma prod {I : Type} (t : Finset I) {n : I → ℕ} {f : I → (H → ℂ) → ℂ} {r : I → ℝ}
    (h : ∀ i ∈ t, ReadGroup L (n i) (f i) (r i)) :
    ReadGroup L (∑ i ∈ t, n i) (fun x => ∏ i ∈ t, f i x) (∏ i ∈ t, r i) := by
  induction t using Finset.induction_on with
  | empty => simpa [show (fun _ : H → ℂ => (1:ℂ)) = 1 from rfl] using ReadGroup.empty L
  | @insert i t hi ih =>
    simp only [sum_insert hi,prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

end ReadGroup


lemma ReadGroup.repeat_atom {d : H → ℂ} {M a c : ℝ}
    (h : BlockAtom L d c) (hb : 0 < b) (hM : 1 ≤ M) (hd : cnorm d ≤ M)
    (ha : 1 ≤ a) (hc : 2^b*c ≤ a^b) (n : ℕ) :
    ReadGroup L n (fun v => (v ⬝ᵥ d)^n) (M^b * a^n) := by
  have hA : 0 ≤ a := zero_le_one.trans ha
  have hm : 0 ≤ M := zero_le_one.trans hM
  have hseg : Segment (filtered L) b (fun v => (v ⬝ᵥ d)^b) (a^b) :=
    fun m => (h.read hb m).mono hc
  have hgroup := ReadGroup.active L (pow_nonneg hA b) hseg
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : b ≤ n
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
      have hi := ih t (by omega)
      have hh := hgroup.mul hi
      rw [pow_add,mul_left_comm (M^b)]
      exact hh.congr fun v => (pow_add _ _ _).symm
    exact (ReadGroup.plain L d n).mono (((pow_le_pow_left₀ (cnorm_nn _) hd n).trans
      (pow_le_pow_right₀ hM (by omega))).trans (le_mul_of_one_le_right
        (pow_nonneg hm _) (one_le_pow₀ ha)))

lemma group_cost {I : Type} [Fintype I] {r : I → ℕ} {M a : ℝ}
    {f : I → (H → ℂ) → ℂ} (h : ∀ i, ReadGroup L (r i) (f i) (M^b * a^(r i))) :
    ReadGroup L (∑ i, r i) (fun x => ∏ i, f i x)
      (M^(b * Fintype.card I) * a^(∑ i, r i)) := by
  have hh := ReadGroup.prod univ (fun i _ => h i)
  rwa [prod_mul_distrib,prod_const,card_univ,← pow_mul,prod_pow_eq_pow_sum] at hh

end LogRank.ScaleTransfer.Coord
