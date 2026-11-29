import OMAStatements.S_oeis_a228947

/-!
# Reduction oeis-a228947.R1 of A228947
Credit: @hkvst

`a n = sigma(n) - phi(n) - n`.  The three steps split the conjecture by parity and by
whether `n` is a square.  The even case and the odd non-square case are elementary
(inequalities and parity); the open core is the odd square case.
-/

namespace OMA.R_oeis_a228947_R1

open OMA.S_oeis_a228947

/-- Even `n ≠ 2`: no zero. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → n ≠ 2 → a n ≠ 0

/-- Odd non-squares: no zero. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → ¬ IsSquare n → a n ≠ 0

/-- Odd squares greater than one: the open case. -/
def H3 : Prop := ∀ n : ℕ, 0 < n → Odd n → IsSquare n → 1 < n → a n ≠ 0

private lemma sigma_one_one : ArithmeticFunction.sigma 1 1 = 1 := by
  simp [ArithmeticFunction.sigma_one_apply]

private lemma sigma_one_two : ArithmeticFunction.sigma 1 2 = 3 := by
  rw [show (2 : ℕ) = 2 ^ 1 by norm_num,
    ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
  norm_num

private lemma a_one : a 1 = -1 := by
  simp [a, sigma_one_one, Nat.totient_one]

private lemma a_two : a 2 = 0 := by
  simp [a, sigma_one_two, Nat.totient_two]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a228947.main := by
  intro h1 h2 h3 n hn
  constructor
  · intro h0
    by_contra hne
    rcases Nat.even_or_odd n with he | ho
    · exact h1 n (by omega) he hne h0
    · by_cases hsq : IsSquare n
      · by_cases hn1 : n = 1
        · subst n
          rw [a_one] at h0
          norm_num at h0
        · exact h3 n (by omega) ho hsq (by omega) h0
      · exact h2 n (by omega) ho hsq h0
  · intro h
    subst h
    exact a_two

end OMA.R_oeis_a228947_R1
