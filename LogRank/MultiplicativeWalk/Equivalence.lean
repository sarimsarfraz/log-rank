module

public import LogRank.MultiplicativeWalk.Converse

/-!
# A reformulation of the unrestricted log-rank conjecture
-/

@[expose] public section
noncomputable section
namespace LogRank.MultiplicativeWalk
open Finset Module
open scoped Classical

variable {I X Y : Type}

open Switching

theorem paths_of_sign : SignConjecture → PathConjecture := by
  rintro ⟨C,k,h⟩
  refine ⟨C+1,k,?_⟩
  intro X Y _ _ f
  let r := (Matrix.of fun x y => sign (f x y)).rank
  let g := Nat.clog 2 (2+r)
  let t := C*g^k
  obtain ⟨I,hI,χ,W,hi,hw,hp⟩ := converse f t (h f)
  have hg : 1 ≤ g := Nat.clog_pos (by decide) (by omega)
  have ht : 2^t+1 ≤ 2^((C+1)*g^k) := by
    have he : t+1 ≤ (C+1)*g^k := by
      rw [Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.one_le_pow _ _ hg) _
    apply le_trans _ (Nat.pow_le_pow_right (by decide) he)
    rw [pow_succ]
    have : 0 < 2^t := by positivity
    omega
  exact ⟨I,hI,χ,W,2^t+1,Nat.le_add_left _ _,ht,hi.trans ht,hw,hp _⟩

lemma log_protocol_cost {N d C g k : ℕ}
    (hg : 1 ≤ g) (hd : d ≤ 2^(C*g^k)) (hn : N ≤ 2^(C*g^k)) :
    1 + 5 * Nat.clog 2 (2*d) * (2 * Nat.clog 2 (N+1) + 1) ≤
      16*(C+1)^2 * g^(k*2) := by
  let t := C*g^k
  change d ≤ 2^t at hd
  change N ≤ 2^t at hn
  have hp : 0 < 2^t := by positivity
  have hd' : Nat.clog 2 (2*d) ≤ t+1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    omega
  have hn' : Nat.clog 2 (N+1) ≤ t+1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    omega
  have ht : t+1 ≤ (C+1)*g^k := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.one_le_pow _ _ hg) _
  calc
    _ ≤ 1 + (5*(t+1))*(2*(t+1)+1) :=
      Nat.add_le_add_left (Nat.mul_le_mul (by omega) (by omega)) _
    _ ≤ 16 * (t+1)^2 := by nlinarith
    _ ≤ 16 * ((C+1)*g^k)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
    _ = _ := by rw [mul_pow,pow_mul,mul_assoc]

theorem sign_of_paths : PathConjecture → SignConjecture := by
  rintro ⟨C,k,h⟩
  refine ⟨16*(C+1)^2,k*2,?_⟩
  intro X Y _ _ f
  obtain ⟨I,hI,χ,W,d,hd,he,hi,hw,hp⟩ := h f
  exact (log_bound χ f W d hd hw hp).mono
    (log_protocol_cost (Nat.clog_pos (by decide) (by omega)) he hi)

theorem sign_iff_paths : SignConjecture ↔ PathConjecture :=
  ⟨paths_of_sign,sign_of_paths⟩

#print axioms sign_iff_paths

end LogRank.MultiplicativeWalk
