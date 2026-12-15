module
public import LogRank.LocalRecord.Adjoin
public import LogRank.MarkedPoly.Localization

/-!
# The test is unchanged on a common irreducible extension

Two completions agree on the shared graph. Extend each by the
identity character on the other hidden input. The two enlarged
coefficient functions coincide when the decoder agrees.
-/
@[expose] public section
noncomputable section
namespace LogRank.LocalRecord
open Entropy Entropy.Law Finset Real Heat
open Stretched (prob_or prob_mono_on prob_push prob_union_le absorb_exp)
open scoped Classical
open MonoidRows MonoidTest GroupEntropy CharacterMonoid CharacterMonoid.Key
open MarkedRows (graph record listed GoodBook marks_of_le)
open MarkedPoly (LocalData)
open scoped ComplexConjugate InnerProductSpace Matrix

variable {G A I : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}
  [Fintype I] [DecidableEq I] {μ : Law (Key P)} {K L : ℝ} {d D : ℕ}
  {u : Key P → G → ℂ} {book : Finset (I × Key P) → Finset (Key P)}

variable {X Y : I → Key P} {S : Finset I} {a b c : Key P} {f : G → ℂ}

theorem extend_test (ht : (∑ i, X i) + c ≠ bad)
    (hf : Supported P (row X) S f) (ω : Noise I G) :
    test P (row X) S ω f =
    ip (probes P (row X) S ω * charVal (outside S X) * charVal c) (f * charVal c) := by
  have h₀ := valid_left ht
  have hs := row_simple h₀
  have hc := charVal_simple c
  have hu : Simple P (part P (row X) univ * charVal c) := by
    rw [row_total h₀,← charVal_add ht]
    exact charVal_simple _
  have he : outside S X ≠ bad := valid_right (a := ∑ i ∈ S, X i)
    (by rwa [split_sum])
  have hx : Coeff (part P (row X) univ)
      (probes P (row X) S ω * part P (row X) Sᶜ) :=
    Supported.coeff ⟨_, probes_coeff (hs.part S) ω, rfl⟩ hs
  rw [show charVal (outside S X) = part P (row X) Sᶜ from (row_sum he).symm,
    tensor_ip hs hc hu hx (hf.coeff hs) hc.coeff hc.coeff,hc.unit,mul_one]
  rfl

theorem equal_tests (hxy : ∀ i ∈ S, X i = Y i)
    (ht : (∑ i, X i) + outside S Y ≠ bad) (ht' : (∑ i, Y i) + outside S X ≠ bad)
    (he : a+b = ∑ i, X i) (he' : a+c = ∑ i, Y i)
    (hd : b + outside S Y = c + outside S X)
    (hf : Supported P (row X) S (f * charVal b))
    (hf' : Supported P (row Y) S (f * charVal c)) (ω : Noise I G) :
    test P (row X) S ω (f * charVal b) = test P (row Y) S ω (f * charVal c) := by
  have hab : b + outside S Y ≠ bad := valid_right (a := a) (by rwa [← add_assoc,he])
  have hac : c + outside S X ≠ bad := valid_right (a := a) (by rwa [← add_assoc,he'])
  have hp : probes P (row X) S ω = probes P (row Y) S ω :=
    prod_congr rfl fun i hi => by rw [row,row,hxy i hi]
  rw [extend_test ht hf, extend_test ht' hf',hp,mul_right_comm (probes P (row Y) S ω),
    mul_assoc f,mul_assoc f,← charVal_add hab,← charVal_add hac,hd]

theorem joined (hxy : ∀ i ∈ S, X i = Y i) :
    (∑ i, X i) + outside S Y = (∑ i, Y i) + outside S X := by
  rw [← split_sum S X,← split_sum S Y,sum_congr rfl hxy,add_right_comm]

end LogRank.LocalRecord
