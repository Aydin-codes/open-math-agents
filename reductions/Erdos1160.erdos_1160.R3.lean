import FormalConjectures.ErdosProblems.«1160»
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

/-! An enumeration reduction using the maximum prime multiplicity of the source order. -/

namespace OMA.R_Erdos1160_erdos_1160_R3

open Erdos1160

/-- An absolute enumeration bound when every prime multiplicity is at most
a quarter of the target exponent. -/
def H1 : Prop :=
  ∀ n m : ℕ, 0 < n → n ≤ 2 ^ m → 364 ≤ m →
    (∀ p : ℕ, n.factorization p ≤ m / 4) →
    g n ≤ 2 ^ (m * (m / 4) ^ 2)

/-- An absolute lower bound counting binary groups, at a cubic coefficient
below the classical asymptotic binary coefficient. -/
def H2 : Prop :=
  ∀ m : ℕ, 364 ≤ m → 2 ^ (m ^ 3 / 16) ≤ g (2 ^ m)

/-- The remaining comparisons involve a small endpoint or a prime occurring
with multiplicity greater than one quarter of the endpoint exponent. -/
def H3 : Prop :=
  ∀ n m : ℕ, 0 < n → n ≤ 2 ^ m →
    (m < 364 ∨ ∃ p : ℕ, m / 4 < n.factorization p) →
    g n ≤ g (2 ^ m)

theorem main : H1 → H2 → H3 → type_of% @Erdos1160.erdos_1160 := by
  intro h1 h2 h3 n m hn hnm
  by_cases hm : m < 364
  · exact h3 n m hn hnm (Or.inl hm)
  by_cases hp : ∃ p : ℕ, m / 4 < n.factorization p
  · exact h3 n m hn hnm (Or.inr hp)
  have h364 : 364 ≤ m := Nat.le_of_not_gt hm
  have hfac : ∀ p : ℕ, n.factorization p ≤ m / 4 :=
    fun p => Nat.le_of_not_gt (fun h => hp ⟨p, h⟩)
  have hquarter : 4 * (m / 4) ≤ m := by omega
  have hsq := Nat.mul_le_mul hquarter hquarter
  have hcube := Nat.mul_le_mul_left m hsq
  have hexp : m * (m / 4) ^ 2 ≤ m ^ 3 / 16 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 16)).2
    calc
      m * (m / 4) ^ 2 * 16 = m * ((4 * (m / 4)) * (4 * (m / 4))) := by ring
      _ ≤ m * (m * m) := hcube
      _ = m ^ 3 := by ring
  exact (h1 n m hn hnm h364 hfac).trans
    ((Nat.pow_le_pow_right (by decide) hexp).trans (h2 m h364))

end OMA.R_Erdos1160_erdos_1160_R3
