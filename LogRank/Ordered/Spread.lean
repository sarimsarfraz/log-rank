module
public import LogRank.Ordered.Locate

/-! Frequency estimates when no large marker is available. -/
@[expose] public section
noncomputable section
namespace LogRank.Ordered
open Finset
open scoped Classical

variable {X Y Z W : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n r t : ℕ} {E : Type} [AddCommGroup E] {s : ℕ → X → Y → E}

variable {w : Test E} {D i j u v : ℕ}

lemma spread {I : Finset W} {P : X → Y → Prop} (E' : W → X → Y → Prop)
    (hh : ∀ x ∈ U, ∀ y ∈ V, P x y → ∃ i ∈ I, E' i x y)
    (hi : I.card ≤ 2^b) (h : ∀ i ∈ I, 2^(a+b)*mass U V (E' i) ≤ n) :
    2^a*mass U V P ≤ n := by
  apply Nat.le_of_mul_le_mul_left (c := 2^b) _ (by positivity)
  calc
    _ = 2^(a+b)*mass U V P := by rw [pow_add]; ring
    _ ≤ 2^(a+b)*∑ i ∈ I, mass U V (E' i) :=
      Nat.mul_le_mul_left _ (mass_cover I E' hh)
    _ ≤ ∑ _i ∈ I, n := by rw [mul_sum]; exact sum_le_sum h
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hi

lemma reject {f : X → Y → Z} (hn : ¬Located w s k l r S T t)
    (hu : U ⊆ S) (hv : V ⊆ T) (hf : BobOn f U V n)
    (p : Z → Y → Prop) (ht : a+n ≤ t)
    (hout : ∀ A ⊆ U, ∀ B ⊆ V, Column f A B →
      (∀ x ∈ A, ∀ y ∈ B, p (f x y) y) → Outcome w s k l r A B) :
    2^a*mass U V (fun x y => p (f x y) y) ≤ S.card*T.card := by
  obtain ⟨A,hA,B,hB,h,hc,hp⟩ := hf.extract p
  have hh : ¬ Large S T A B t :=
    fun hl => hn ⟨A,hA.trans hu,B,hB.trans hv,hl,hout A hA B hB hc hp⟩
  calc
    _ ≤ 2^a*(2^n*(A.card*B.card)) := Nat.mul_le_mul_left _ h
    _ = 2^(a+n)*(A.card*B.card) := by rw [pow_add,Nat.mul_assoc]
    _ ≤ 2^t*(A.card*B.card) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ht)
    _ ≤ _ := le_of_not_ge hh

def buffer (k d : ℕ) := (detectorBits k d + 4)*(d+2) + 3

def price (k d D : ℕ) := 7*buffer k d + d*k + k*D

lemma clean_mass (hw : Rules w s m d) (hd : size m c ≤ d) (h : Lower w s m k D)
    (hn : ¬Located w s k l r S T (price k d D))
    (hl : l ≤ i) (hi : i ≤ u) (hu : u ≤ j) (hj : j ≤ r) (hr : r ≤ m)
    (hU : U ⊆ S) (hV : V ⊆ T) (h₁ : Quiet w s k i u U V) (h₂ : Quiet w s k u j U V) :
    2^(7*buffer k d)*mass U V (Event w s k i j) ≤ S.card*T.card := by
  let F (τ : Times i j k) (x : X) (y : Y) := w k (record s u τ x y)
  refine spread (I := univ) (b := d*k) F ?_ ?_ ?_
  · rintro x _ y _ ⟨τ,hτ⟩
    exact ⟨τ,mem_univ _,(hw.shift k (fun a => s (τ a) x y) (s u x y)).mpr hτ⟩
  · rw [card_univ]
    exact positions hd (hj.trans hr)
  intro τ _
  have hrec := h.record hu (hj.trans hr) h₁ h₂ τ
  refine reject hn hU hV hrec (fun z _ => w k z) le_rfl ?_
  intro A _ B _ hc he
  have hm : Marker w s k i j u A B := ⟨mem_Icc.mpr ⟨hi,hu⟩,τ,hc,he⟩
  exact Or.inl ⟨u,hm.extend hl hj⟩

lemma split_mass (hw : Rules w s m d) (hd : size m c ≤ d)
    (hk : 3 ≤ k) (hkd : k ≤ d) (h : Lower w s m k D)
    (hn : ¬Located w s k l r S T (price k d D))
    (hl : l ≤ i) (hi : i ≤ u) (hu : u ≤ j) (hj : j ≤ r) (hr : r ≤ m) :
    2^(buffer k d)*mass S T (Event w s k i j) ≤
      2^(buffer k d)*(4*2^(detectorBits k d)*
        (mass S T (Event w s k i u) + mass S T (Event w s k u j))) + 2*(S.card*T.card) := by
  have hp := hw.detects.union hk hkd hi hu (hj.trans hr)
  apply le_trans (localize_mass hp (by positivity) ?_)
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (mass_or _ _ S T))) _
  intro U hU V hV he
  exact clean_mass hw hd h hn hl hi hu hj hr hU hV
    (fun x hx y hy h' => he x hx y hy (Or.inl h'))
    (fun x hx y hy h' => he x hx y hy (Or.inr h'))

end LogRank.Ordered
