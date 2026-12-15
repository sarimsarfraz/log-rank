module
public import LogRank.MarkedRows.Thin

/-!
# Short observations give exponentially reliable lists

The weak-coordinate tests use the unconditioned law. Pulling that law
back through a measure-preserving projection keeps every such test
unchanged. The short entropy bound can therefore be applied after
a randomized thinning of the conditioning event.
-/
@[expose] public section
noncomputable section
namespace LogRank.MarkedRows
open Entropy Entropy.Law Heat MonoidRows Finset Real
open scoped Classical

variable {Ω Ω' A B I : Type} [Fintype Ω] [Fintype Ω'] [Fintype A] [Fintype B]
  [Fintype I] [DecidableEq I]

theorem short_list (μ : Law Ω) (E : Ω → Prop) (F : Ω → B) (Z : Ω → A)
    {t M ε : ℝ} (ht : 1 ≤ t) (hM : t ≤ M) (hε : 0 < ε)
    (h : ∀ ν : Law (Ω × Bool), ν.push Prod.fst = μ → ε ≤ ν.prob (Thin.retained E) →
      truncH (ν.condition (Thin.retained E)) (F ∘ Prod.fst) (Z ∘ Prod.fst) M ≤ t/2) :
    ∃ book : B → Finset A, (∀ z, ((book z).card:ℝ) ≤ exp (2*t)) ∧
      μ.prob (fun x => E x ∧ Z x ∉ book (F x)) ≤ ε := by
  let N := ⌈exp t⌉₊
  have hn : exp t ≤ (N:ℝ) := Nat.le_ceil _
  have hn' : 0 < N := Nat.cast_pos.mp ((exp_pos _).trans_le hn)
  have hm : (N:ℝ) ≤ exp (2*t) := by
    rw [two_mul,exp_add]
    have hp : 2 ≤ exp t := by linarith only [add_one_le_exp t,ht]
    exact (Nat.ceil_lt_add_one (exp_pos _).le).le.trans (by nlinarith)
  choose book v hcard hv hu hw using
    fun z => clip (Thin.cell μ E F Z z) (fun _ => μ.prob_nn _) N hn'
  refine ⟨book,fun z => (Nat.cast_le.mpr (hcard z)).trans hm,?_⟩
  obtain ⟨ν,hν,he⟩ := Thin.realize μ E F Z v hv
  have ha : μ.prob (fun x => E x ∧ Z x ∉ book (F x)) ≤ ν.prob (Thin.retained E) := by
    rw [Thin.partition μ E F Z (fun z a => a ∉ book z)]
    have hh := Thin.partition ν (Thin.retained E) (F ∘ Prod.fst) (Z ∘ Prod.fst) (fun _ _ => True)
    simp only [and_true,ite_true,he] at hh
    rw [hh]
    refine sum_le_sum fun z _ => Eq.trans_le ?_ (hu z)
    refine sum_congr rfl fun a _ => ?_
    by_cases h : a ∉ book z <;> simp [h]
  by_contra! hf
  have hp := hf.le.trans ha
  have ht' := Thin.flat_entropy ν (Thin.retained E) (F ∘ Prod.fst) (Z ∘ Prod.fst) hM
    (hε.trans_le hp) (fun z a => by
      simp only [he]
      exact (mul_le_mul_of_nonneg_right hn (hv z a).1).trans (hw z a))
  linarith only [ht,h ν hν hp,ht']

lemma posterior_lift {ν : Law Ω'} {μ : Law Ω} {ρ : Ω' → Ω} (hρ : ν.push ρ = μ)
    (F : Ω → B) (Z : Ω → A) {x : Ω'} (hx : 0 < ν x) :
    (posterior ν (F ∘ ρ) x).push (Z ∘ ρ) = (posterior μ F (ρ x)).push Z := by
  subst μ
  have hy := (ν.push_pos_iff ρ (ρ x)).mpr ⟨x,hx,rfl⟩
  apply Law.ext
  intro a
  rw [posterior_push _ _ _ hx,posterior_push _ _ _ hy,push_comp,E_push]
  rfl

lemma weak_lift {ν : Law Ω'} {μ : Law Ω} {ρ : Ω' → Ω} (hρ : ν.push ρ = μ)
    (X : Ω → I → A) (Z : Ω → A) (K : ℝ) (i : I) {x} (hx : 0 < ν x) :
    weak ν (X ∘ ρ) (Z ∘ ρ) K i x ↔ weak μ X Z K i (ρ x) := by
  unfold weak
  change K ^ (-(1/50:ℝ)) ≤
    (posterior ν (view X (univ.erase i) ∘ ρ) x).push (Z ∘ ρ) (Z (ρ x)) ↔ _
  rw [posterior_lift hρ _ _ hx]

variable [AddCommMonoid A] {η : Law A} {μ : Law Ω} {X Y : Ω → I → A} {K d t : ℝ}

lemma lift_coupling {ν : Law Ω'} {ρ : Ω' → Ω} (hρ : ν.push ρ = μ)
    (hc : MonoidHeat.Coupling η μ X Y) : MonoidHeat.Coupling η ν (X ∘ ρ) (Y ∘ ρ) := by
  refine ⟨by rw [← push_comp,hρ,hc.left],by rw [← push_comp,hρ,hc.right],?_⟩
  intro x hx
  exact hc.same _ (by rw [← hρ]; exact (ν.push_pos_iff ρ (ρ x)).mpr ⟨x,hx,rfl⟩)

theorem short_observations (hb : MonoidHeat.ShortBound η K d)
    (hc : MonoidHeat.Coupling η μ X Y) (hk : 1 ≤ K)
    (hn : 10000 * (Fintype.card I:ℝ)^2 * d ≤ K ^ (1/20:ℝ))
    (E : Ω → Prop) (s : Finset I) (j : I)
    (hg : ∀ x, 0 < μ x → E x → ∀ i, regular η K d (X x i) ∧ regular η K d (Y x i))
    (hw : ∀ x, 0 < μ x → E x → ∀ i ∉ s, weak μ X (fun y => Y y j) K i x)
    (ht : 1 ≤ t) (ht' : t ≤ log K/10)
    (hprice : 1000 * d * log (2 * (↑(max 1 s.card):ℝ)) ≤ t/2) :
    (∃ book : A → Finset A, (∀ z, ((book z).card:ℝ) ≤ exp (2*t)) ∧
      μ.prob (fun x => E x ∧ Y x j ∉ book (∑ i ∈ s, X x i)) ≤ K ^ (-(1/100:ℝ))) ∧
    (∃ book : (↥s → A) → Finset A, (∀ z, ((book z).card:ℝ) ≤ exp (2*t)) ∧
      μ.prob (fun x => E x ∧ Y x j ∉ book (view X s x)) ≤ K ^ (-(1/100:ℝ))) := by
  have aux (ν : Law (Ω × Bool)) (hν : ν.push Prod.fst = μ)
      (he : K ^ (-(1/100:ℝ)) ≤ ν.prob (Thin.retained E)) :=
    hb _ _ ν (X ∘ Prod.fst) (Y ∘ Prod.fst) (Thin.retained E) s j
      (lift_coupling hν hc) hn he
      (fun x hx hx' => hg _ (by rw [← hν]; exact (ν.push_pos_iff _ _).mpr ⟨x,hx,rfl⟩) hx'.1)
      (fun x hx hx' i hi => (weak_lift hν X (fun y => Y y j) K i hx).mpr
        (hw _ (by rw [← hν]; exact (ν.push_pos_iff _ _).mpr ⟨x,hx,rfl⟩) hx'.1 i hi))
  have hp : 0 < K ^ (-(1/100:ℝ)) := rpow_pos_of_pos (zero_lt_one.trans_le hk) _
  exact ⟨short_list μ E (fun x => ∑ i ∈ s, X x i) (fun x => Y x j) ht ht' hp
    (fun ν hν he => (aux ν hν he).1.trans hprice),
    short_list μ E (view X s) (fun x => Y x j) ht ht' hp
    (fun ν hν he => (aux ν hν he).2.trans hprice)⟩

end LogRank.MarkedRows
