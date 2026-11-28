import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

/-! # Odd prime multiplicities in the shifted binary component

For a fixed nonsquare multiplier D, the negative Pell equation has at most
one positive solution whose first coordinate is a power of two. Descent by a
minimal solution shows that every possible first coordinate is an odd multiple
of the minimal one. Thus even exponents are determined by the squarefree part
of their shifted power. Only its prime divisors of odd multiplicity need to
be bounded, even when the remaining prime divisors grow without bound.
-/

-- Credit: @hkvst

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2

private theorem descent {D u v x y : ℕ} (hD : 2 ≤ D) (hu : 0 < u) (hux : u < x)
    (h₀ : D*v^2=u^2+1) (h₁ : D*y^2=x^2+1) :
    ∃ r s : ℕ, 0 < r ∧ r < x ∧ D*s^2=r^2+1 ∧
      ((r : ℤ) ≡ x [ZMOD 2*(u : ℤ)] ∨ -(r : ℤ) ≡ x [ZMOD 2*(u : ℤ)]) := by
  have dpos : 0 < (D : ℤ) := by exact_mod_cast (by omega : 0 < D)
  have upos : 0 < (u : ℤ) := by exact_mod_cast hu
  have ux : (u : ℤ) < x := by exact_mod_cast hux
  have vpos : 0 < (v : ℤ) := by
    by_contra! h
    have : v = 0 := by omega
    simp [this] at h₀
  have c0 : (D : ℤ)*v^2=u^2+1 := by exact_mod_cast h₀
  have c1 : (D : ℤ)*y^2=x^2+1 := by exact_mod_cast h₁
  have hprod : ((D : ℤ)*y*v)^2 = (x^2+1)*(u^2+1) := calc
    _ = ((D : ℤ)*y^2)*(D*v^2) := by ring
    _ = _ := by rw [c0,c1]
  have high : (x : ℤ)*u < D*y*v := by
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    rw [hprod]
    nlinarith only [sq_nonneg (x:ℤ),sq_nonneg (u:ℤ)]
  have hdiff : (D:ℤ)*((x*v)^2-(u*y)^2)=x^2-u^2 := by
    linear_combination (x:ℤ)^2*c0-(u:ℤ)^2*c1
  have hsq := (sq_lt_sq₀ upos.le (upos.trans ux).le).mpr ux
  have subpos : 0 < (x:ℤ)*v-u*y := by
    have h : 0 < ((x:ℤ)*v)^2-(u*y)^2 :=
      pos_of_mul_pos_right (hdiff.symm ▸ sub_pos.mpr hsq) dpos.le
    exact sub_pos.mpr ((sq_lt_sq₀ (by positivity) (by positivity)).mp (sub_pos.mp h))
  let X : ℤ := x*(2*(u:ℤ)^2+1)-2*D*u*v*y
  let Y : ℤ := y*(2*(u:ℤ)^2+1)-2*u*v*x
  have lower : -(x:ℤ) < X := by
    have eq : X+x=2*D*v*((x:ℤ)*v-u*y) := by dsimp [X]; linear_combination -(2*(x:ℤ))*c0
    have pos : 0 < 2*(D:ℤ)*v*((x:ℤ)*v-u*y) := by positivity
    omega
  have upper : X < (x:ℤ) := by
    have h := mul_pos (show (0:ℤ)<2*u by omega) (sub_pos.mpr high)
    dsimp [X]
    nlinarith only [h]
  have unit : (2*(u:ℤ)^2+1)^2-D*(2*u*v)^2=1 := by
    linear_combination -(4*(u:ℤ)^2)*c0
  have norm : X^2-(D:ℤ)*Y^2 = -1 := calc
    _ = ((x:ℤ)^2-D*y^2)*((2*(u:ℤ)^2+1)^2-D*(2*u*v)^2) := by dsimp [X,Y]; ring
    _ = -1 := by rw [unit,c1]; ring
  have natnorm : D*Y.natAbs^2 = X.natAbs^2+1 := by
    exact_mod_cast (show (D:ℤ)*(Y.natAbs:ℤ)^2=(X.natAbs:ℤ)^2+1 by
      simp only [Int.natCast_natAbs,sq_abs]; omega)
  have npos : 0 < X.natAbs := by
    by_contra! h
    have hz : X.natAbs = 0 := by omega
    have hone : D * Y.natAbs^2 = 1 := by simpa [hz] using natnorm
    have := Nat.eq_one_of_mul_eq_one_right hone
    omega
  have small : X.natAbs < x := by
    exact_mod_cast (show (X.natAbs:ℤ)<x by rw [Int.natCast_natAbs]; exact abs_lt.mpr ⟨lower,upper⟩)
  have cong : X ≡ x [ZMOD 2*(u:ℤ)] := Int.modEq_iff_dvd.mpr
    ⟨(D:ℤ)*v*y-x*u, by dsimp [X]; ring⟩
  refine ⟨_,_,npos,small,natnorm,?_⟩
  rcases le_total 0 X with h | h
  · exact Or.inl (by simpa only [Int.natCast_natAbs,abs_of_nonneg h] using cong)
  · exact Or.inr (by simpa only [Int.natCast_natAbs,abs_of_nonpos h,neg_neg] using cong)

/-- All positive first coordinates are congruent to the smallest one modulo
twice that smallest coordinate. -/
private theorem least_congruence {D : ℕ} (hD : 2 ≤ D)
    (existsSol : ∃ x : ℕ, 0 < x ∧ ∃ y : ℕ, D*y^2=x^2+1) :
    ∃ u : ℕ, 0 < u ∧ ∀ x y : ℕ, 0 < x → D*y^2=x^2+1 →
      (x : ℤ) ≡ u [ZMOD 2*(u:ℤ)] := by
  classical
  let u := Nat.find existsSol
  obtain ⟨hu, v, uv⟩ := Nat.find_spec existsSol
  refine ⟨u,hu,?_⟩
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro y hx xy
    have least : u ≤ x := Nat.find_min' existsSol ⟨hx,y,xy⟩
    rcases least.eq_or_lt with he | hlt
    · rw [he]
    obtain ⟨r,s,rpos,hr,rs,sign⟩ := descent hD hu hlt uv xy
    have hr' := ih r hr s rpos rs
    rcases sign with hpos | hneg
    · exact hpos.symm.trans hr'
    · exact hneg.symm.trans (hr'.neg.trans (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩))

/-- Two dyadic first coordinates on one negative Pell equation have identical
exponents. This uses only descent and divisibility, without an ineffective
bound on the size of a fundamental unit. -/
theorem dyadic_unique {D a b s t : ℕ} (hD : 2 ≤ D)
    (ha : D*s^2=(2^a)^2+1) (hb : D*t^2=(2^b)^2+1) : a=b := by
  obtain ⟨u,hu,all⟩ := least_congruence hD ⟨2^a,by positivity,s,ha⟩
  have ua := all (2^a) s (by positivity) ha
  have ub := all (2^b) t (by positivity) hb
  push_cast at ua ub
  have exclude {i j : ℕ} (lt : i < j)
      (one : (2:ℤ)^i ≡ u [ZMOD 2*(u:ℤ)]) (two : (2:ℤ)^j ≡ u [ZMOD 2*(u:ℤ)]) : False := by
    obtain ⟨k,hk⟩ := one.dvd
    have du : (u:ℤ) ∣ (2:ℤ)^i := ⟨1-2*k, by nlinarith only [hk]⟩
    have dnext : (2*(u:ℤ)) ∣ (2:ℤ)^(i+1) := by
      simpa only [pow_succ', Nat.succ_eq_add_one] using mul_dvd_mul_left (2:ℤ) du
    have last := dnext.trans (pow_dvd_pow (2:ℤ) (by omega : i+1 ≤ j))
    have dsmall : 2*(u:ℤ) ∣ u := by simpa using dvd_add two.dvd last
    have low := Int.le_of_dvd (show (0:ℤ)<u by exact_mod_cast hu) dsmall
    omega
  rcases lt_trichotomy a b with h|h|h
  · exact (exclude h ua ub).elim
  · exact h
  · exact (exclude h ub ua).elim

/-- Uniformly bounding just the odd-multiplicity primes in a shifted dyadic
square bounds its exponent. No restriction on the primes of even multiplicity
is needed. -/
theorem bound_from_prime_cutoff (Q : ℕ) : ∃ A : ℕ, ∀ a : ℕ, Even a →
    (∀ p : ℕ, p.Prime → Odd ((2^a+1).factorization p) → p ≤ Q) → a ≤ A := by
  classical
  let M := ∏ j ∈ Finset.Icc 1 Q, j
  have hM : 0 < M := Finset.prod_pos (fun j hj => (Finset.mem_Icc.mp hj).1)
  let first := fun D : ℕ => if h : ∃ k y : ℕ, D*y^2=(2^k)^2+1 then Nat.find h else 0
  let cap := (Finset.range (M+1)).sup first
  refine ⟨cap+cap, ?_⟩
  rintro _ ⟨k,rfl⟩ primeBound
  obtain ⟨D,y,hD,hy,factor,sqfree⟩ := Nat.sq_mul_squarefree_of_pos
    (show 0 < 2^(k+k)+1 by positivity)
  have pell : D*y^2=(2^k)^2+1 := by
    simpa only [mul_comm D, pow_add, pow_two] using factor
  have Dtwo : 2 ≤ D := by
    by_contra! h
    have one : D = 1 := by omega
    rw [one,one_mul] at pell
    have hlt : 2^k < y := (sq_lt_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp (by omega)
    have hh := Nat.pow_le_pow_left (show 2^k+1 ≤ y by omega) 2
    nlinarith only [pell,hh,show 0<2^k from by positivity]
  have subset : D.primeFactors ⊆ Finset.Icc 1 Q := by
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    have h1 := Nat.factorization_eq_one_of_squarefree sqfree pr (Nat.dvd_of_mem_primeFactors hp)
    have oddv : Odd ((2^(k+k)+1).factorization p) := by
      rw [← factor, Nat.factorization_mul (pow_ne_zero _ hy.ne') hD.ne',
        Finsupp.add_apply, h1, Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
      exact ⟨_,rfl⟩
    exact Finset.mem_Icc.mpr ⟨pr.one_lt.le, primeBound p pr oddv⟩
  have Ddvd : D ∣ M := by
    rw [← Nat.prod_primeFactors_of_squarefree sqfree]
    exact Finset.prod_dvd_prod_of_subset _ _ id subset
  have Dle := Nat.le_of_dvd hM Ddvd
  have existsK : ∃ j z : ℕ, D*z^2=(2^j)^2+1 := ⟨k,y,pell⟩
  obtain ⟨z,hz⟩ := Nat.find_spec existsK
  have index : k = first D := by
    simpa only [first,dif_pos existsK] using dyadic_unique Dtwo pell hz
  have hcap : k ≤ cap := index.le.trans (Finset.le_sup (f := first)
    (Finset.mem_range.mpr (show D < M+1 by omega)))
  exact Nat.add_le_add hcap hcap

/-- The cutoff criterion is also necessary for any family of even exponents. -/
theorem odd_prime_bounds_iff (E : ℕ → Prop) (ev : ∀ a, E a → Even a) :
    (∃ A : ℕ, ∀ a, E a → a ≤ A) ↔ (∃ Q : ℕ, ∀ a, E a → ∀ p : ℕ,
      p.Prime → Odd ((2^a+1).factorization p) → p ≤ Q) := by
  constructor
  · rintro ⟨A,bound⟩
    refine ⟨2^A+1,?_⟩
    intro a ha p _ oddval
    have hd : p ∣ 2^a+1 := Nat.dvd_of_factorization_pos (Odd.pos oddval).ne'
    exact (Nat.le_of_dvd (by positivity) hd).trans (Nat.add_le_add_right
      (Nat.pow_le_pow_right (by decide) (bound _ ha)) 1)
  · rintro ⟨Q,hQ⟩
    obtain ⟨A,hA⟩ := bound_from_prime_cutoff Q
    exact ⟨A,fun a ha => hA a (ev a ha) (hQ a ha)⟩

/-- Bound the primes congruent to 1 modulo three with odd seed multiplicity. -/
def H1 : Prop :=
  ∃ Q : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 2 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    (padicValNat 2 n % 4 = 2 → 5 ∈ S) → (padicValNat 2 n % 8 = 4 → 17 ∈ S) →
    (padicValNat 2 n % 16 = 8 → 257 ∈ S) → (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    n.primeFactors.card % 2 = 1 →
    ∀ p : ℕ, p.Prime → p % 3 = 1 → Odd ((2^(padicValNat 2 n)+1).factorization p) → p ≤ Q

/-- Bound the primes congruent to 2 modulo three with odd seed multiplicity. -/
def H2 : Prop :=
  ∃ Q : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 2 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    (padicValNat 2 n % 4 = 2 → 5 ∈ S) → (padicValNat 2 n % 8 = 4 → 17 ∈ S) →
    (padicValNat 2 n % 16 = 8 → 257 ∈ S) → (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    n.primeFactors.card % 2 = 1 →
    ∀ p : ℕ, p.Prime → p % 3 = 2 → Odd ((2^(padicValNat 2 n)+1).factorization p) → p ≤ Q

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.H4 := by
  rintro ⟨B,hB⟩ ⟨C,hC⟩
  obtain ⟨A,bound⟩ := bound_from_prime_cutoff (max 3 (max B C))
  refine ⟨A,?_⟩
  intro n hn S hs count inadmissible noThree evenVal lower simple inert source f5 f17 f257 f65537 parity
  apply bound _ (Nat.even_iff.mpr evenVal)
  intro p pr oddVal
  have lp := hB n hn S hs count inadmissible noThree evenVal lower simple inert source f5 f17 f257 f65537 parity
  have rp := hC n hn S hs count inadmissible noThree evenVal lower simple inert source f5 f17 f257 f65537 parity
  have rem := Nat.mod_lt p (by decide : 0 < 3)
  rcases (by omega : p%3=0 ∨ p%3=1 ∨ p%3=2) with h|h|h
  · have he : 3=p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp (Nat.dvd_of_mod_eq_zero h)
    exact he ▸ le_max_left _ _
  · exact (lp p pr h oddVal).trans ((le_max_left ..).trans (le_max_right ..))
  · exact (rp p pr h oddVal).trans ((le_max_right ..).trans (le_max_right ..))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2
