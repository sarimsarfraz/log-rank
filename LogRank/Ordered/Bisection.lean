module
public import LogRank.Ordered.Spread

/-! Bisection of a path and localization of at least three positions. -/
@[expose] public section
noncomputable section
namespace LogRank.Ordered
open Finset
open scoped Classical

variable {X Y Z W : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n r t : ℕ} {E : Type} [AddCommGroup E] {s : ℕ → X → Y → E}

variable {w : Test E} {D i j u v : ℕ}

private lemma grow {q n b x y z p : ℕ}
    (hx : 2^b*x ≤ 2^b*(4*2^q*(y+z)) + 2*p)
    (hy : 2^b*y ≤ 2^((q+4)*n)*p)
    (hz : 2^b*z ≤ 2^((q+4)*n)*p) :
    2^b*x ≤ 2^((q+4)*(n+1))*p := by
  have h := Nat.mul_le_mul_left (4*2^q) (Nat.add_le_add hy hz)
  have hu : p ≤ 2^q*(2^((q+4)*n)*p) :=
    (Nat.le_mul_of_pos_left p (by positivity)).trans (Nat.le_mul_of_pos_left _ (by positivity))
  rw [Nat.mul_succ,pow_add,pow_add 2 q]
  linarith only [hx,h,hu,Nat.zero_le p]

lemma short (hw : Rules w s m d) (hk : 3 ≤ k) (h : j ≤ i+1) :
    mass S T (Event w s k i j) = 0 := by
  have he (x : X) (y : Y) : ¬Event w s k i j x y := by
    rintro ⟨τ,hτ⟩
    have hτ' : Function.Injective τ := by
      intro a b he
      exact hw.distinct k _ hτ (congrArg (fun i : ↥(Icc i j) => s i x y) he)
    have hh := Fintype.card_le_of_injective τ hτ'
    rw [Fintype.card_fin,Fintype.card_coe,Nat.card_Icc] at hh
    omega
  simp [mass,he]

lemma bisect (hw : Rules w s m d) (hd : size m c ≤ d) (hk : 3 ≤ k) (hkd : k ≤ d)
    (h : Lower w s m k D) (hn : ¬Located w s k l r S T (price k d D))
    (hr : r ≤ m) (hl : l ≤ i) (hij : i ≤ j) (hj : j ≤ r) (hlen : j ≤ i+2^n) :
    2^(buffer k d)*mass S T (Event w s k i j) ≤
      2^((detectorBits k d+4)*n)*(S.card*T.card) := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero] at hlen
    rw [short hw hk hlen,mul_zero]
    exact Nat.zero_le _
  | succ n ih =>
    rw [pow_succ] at hlen
    let u := min j (i+2^n)
    have hi : i ≤ u := by unfold u; omega
    have hu : u ≤ j := min_le_left _ _
    exact grow (split_mass hw hd hk hkd h hn hl hi hu hj hr)
      (ih hl hi (hu.trans hj) (min_le_right _ _))
      (ih (hl.trans hi) hu hj (by unfold u; omega))

private lemma final_mass {q x A : ℕ}
    (h : 2^((q+4)*(d+2)+3)*x ≤ 2^((q+4)*d)*A) :
    4*2^q*x ≤ A := by
  apply Nat.le_of_mul_le_mul_left (c := 2^((q+4)*d)) _ (by positivity)
  refine le_trans ?_ h
  rw [← Nat.mul_assoc,Nat.mul_comm 4 (2^q),show (4:ℕ) = 2^2 by rfl,← pow_add]
  rw [← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by nlinarith))

theorem high (hw : Rules w s m d) (hd : size m c ≤ d)
    (hk : 3 ≤ k) (hkd : k ≤ d) (h : Lower w s m k D) :
    Locate w s m k (price k d D) := by
  intro l r hl hr S T
  by_contra hn
  have hh := bisect (n := d) hw hd hk hkd h hn hr le_rfl hl le_rfl
    (by have := time_bound hd; omega)
  have hp : 4*2^(detectorBits k d)*mass S T (Event w s k l r) ≤ S.card*T.card :=
    final_mass hh
  obtain ⟨f,hf,_,he⟩ := hw.detects k hk hkd l r hl hr
  have ht : Detected (Event w s k l r) (2^detectorBits k d) :=
    ⟨f,hf.relax (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)),he⟩
  obtain ⟨U,hu,V,hv,hlg,hq⟩ := clear ht (by positivity) hp
  obtain ⟨A,hA,B,hB,hsize,hc⟩ := (h l r hl hr U V hq).column
  have hg : Large S T U V 2 := hlg
  have hd' : D ≤ k*D := Nat.le_mul_of_pos_left D (by omega)
  exact hn ⟨A,hA.trans hu,B,hB.trans hv,(hg.trans hsize).mono
    (by unfold price buffer; omega),Or.inr hc⟩

end LogRank.Ordered
