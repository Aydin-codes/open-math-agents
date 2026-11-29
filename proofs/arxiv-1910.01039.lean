import OMAStatements.S_arxiv_1910_01039
import Mathlib

/-! Proof of arXiv:1910.01039 (Kosyak–Moree–Sofos–Zhang conjectures): every m ≥ 1 is the height
A(n) and the maximum coefficient B(n) of some cyclotomic polynomial Φ_n.

* m = 1: n = 1 (Φ₁ = X - 1).
* m = 2: n = 455 = 5·7·13, whose coefficients (explicit table, tied to Φ₄₅₅ by the ternary formula
  `SB.coeff_ternary'` and checked by `decide +kernel`) lie in [-2, 2] with both ends attained.
* m = s + 1 ≥ 3: Theorem E (the even family of Bachman, arXiv:2602.07727): for primes
  p > (s+1)², q ≡ s⁻¹ (mod p), q > p², r > pq with r t ≡ 1 (mod pq) (t = q mod p), every coefficient
  of Φ_{pqr} lies in [-(s+1), s+1] (`H2E.EHyp.coeff_bound`) and both s+1 and -(s+1) occur
  (`H2E.EHyp.attain_plus/minus`). Such primes exist by Dirichlet's theorem
  (`Nat.forall_exists_prime_gt_and_eq_mod`), so A(pqr) = B(pqr) = s + 1.
The Kaplan window form, binary coefficients in block/offset form, the four-part rotation bound and
the CRT attainment windows follow the window language of the proof; the Sister Beiter foundations
(namespace SB) give the ternary coefficient formula. -/


/-!
# Sister Beiter (corrected): foundations

Towards `OMA.S_wp_sister_beiter_conjecture.main` (lefttosolve.com wp-sister-beiter-conjecture).
The theorem M(p) ≤ 2p/3 is due to Zhao and Zhang (2009); a detailed proof is in
B. Juran, P. Moree, A. Riekert, D. Schmitz, J. Völlmecke, "A proof of the corrected Sister Beiter
cyclotomic coefficient conjecture inspired by Zhao and Zhang", arXiv:2304.09250.

This file kernel-verifies:
* binary coefficients lie in [-1,1] (`abs_coeff_cyc_pq_le_one`, exact form `coeff_cyc_pq_eq`);
* the degenerate cases p = q or q = r, and `main_of_ternary` (the site statement follows from the
  strict ternary case p < q < r);
* the ternary identity and the coefficient formula
  `a_{pqr}(k) = Σ_{m ≤ k/r} a_{pq}(m) χ(k - m r)` (`coeff_ternary'`), a form of Zhao–Zhang's formula;
* the full-period zero sum `Σ_{m < pq} a_{pq}(m) χ(k - m r) = 0` (`full_sum_zero`).
-/


open Polynomial

namespace SB

theorem cyc_pq_identity {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    cyclotomic (p * q) ℤ * (X ^ p - 1) * (X ^ q - 1) = (X ^ (p * q) - 1) * (X - 1) := by
  have := Fact.mk hp
  have hndvd : ¬ q ∣ p := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 h).symm
  have h1 := cyclotomic_expand_eq_cyclotomic_mul hq hndvd ℤ
  have h2 := cyclotomic_prime_mul_X_sub_one ℤ p
  have h3 : expand ℤ q (cyclotomic p ℤ) * (X ^ q - 1) = X ^ (p * q) - 1 := by
    have := congrArg (expand ℤ q) h2
    simp only [map_mul, map_sub, map_pow, expand_X, map_one] at this
    rw [this, ← pow_mul, mul_comm q p]
  rw [h1] at h3
  rw [← h2]
  linear_combination (X - 1 : ℤ[X]) * h3

/-- The 0/1 polynomial `Σ_{j<p, i<q} X^{jq + ip}`. -/
noncomputable def ST (p q : ℕ) : ℤ[X] :=
  ∑ x ∈ Finset.range p ×ˢ Finset.range q, (X : ℤ[X]) ^ (x.1 * q + x.2 * p)

theorem ST_eq (p q : ℕ) :
    ST p q = (∑ j ∈ Finset.range p, ((X : ℤ[X]) ^ q) ^ j) *
      (∑ i ∈ Finset.range q, ((X : ℤ[X]) ^ p) ^ i) := by
  rw [ST, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm q j, mul_comm p i]

theorem cyc_pq_ST {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    cyclotomic (p * q) ℤ * (X ^ (p * q) - 1) = (X - 1) * ST p q := by
  have hid := cyc_pq_identity hp hq hpq
  have hS : (∑ i ∈ Finset.range q, ((X : ℤ[X]) ^ p) ^ i) * (X ^ p - 1) = X ^ (p * q) - 1 := by
    rw [geom_sum_mul, ← pow_mul]
  have hT : (∑ j ∈ Finset.range p, ((X : ℤ[X]) ^ q) ^ j) * (X ^ q - 1) = X ^ (p * q) - 1 := by
    rw [geom_sum_mul, ← pow_mul, mul_comm q p]
  have hne : (X ^ (p * q) - 1 : ℤ[X]) ≠ 0 := by
    have : 0 < p * q := Nat.mul_pos hp.pos hq.pos
    exact X_pow_sub_C_ne_zero this 1
  apply mul_left_cancel₀ hne
  rw [ST_eq]
  set S := (∑ i ∈ Finset.range q, ((X : ℤ[X]) ^ p) ^ i)
  set T := (∑ j ∈ Finset.range p, ((X : ℤ[X]) ^ q) ^ j)
  linear_combination (T * S) * hid - (cyclotomic (p * q) ℤ * (X ^ (p * q) - 1)) * hS
    - (cyclotomic (p * q) ℤ * (S * (X ^ p - 1))) * hT

theorem ST_exp_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {j i j' i' : ℕ} (hj : j < p) (hj' : j' < p) (hi : i < q) (hi' : i' < q)
    (h : j * q + i * p = j' * q + i' * p) : j = j' ∧ i = i' := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  have hjj : j = j' := by
    have hm : j * q ≡ j' * q [MOD p] := by
      have h1 : j * q + i * p ≡ j * q [MOD p] := by
        simpa using (Nat.ModEq.refl (j * q)).add (Nat.modEq_zero_iff_dvd.2 (dvd_mul_left p i))
      have h2 : j' * q + i' * p ≡ j' * q [MOD p] := by
        simpa using (Nat.ModEq.refl (j' * q)).add (Nat.modEq_zero_iff_dvd.2 (dvd_mul_left p i'))
      exact h1.symm.trans (h ▸ h2)
    have := Nat.ModEq.cancel_right_of_coprime (c := q) (by simpa [Nat.coprime_comm] using hcop) hm
    exact Nat.ModEq.eq_of_lt_of_lt this hj hj'
  subst hjj
  refine ⟨rfl, ?_⟩
  have : i * p = i' * p := by omega
  exact Nat.eq_of_mul_eq_mul_right hp.pos this

theorem coeff_ST {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (k : ℕ) :
    0 ≤ (ST p q).coeff k ∧ (ST p q).coeff k ≤ 1 := by
  rw [ST, finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_boole]
  refine ⟨by positivity, ?_⟩
  have : (Finset.filter (fun x : ℕ × ℕ => k = x.1 * q + x.2 * p)
      (Finset.range p ×ˢ Finset.range q)).card ≤ 1 := by
    rw [Finset.card_le_one]
    rintro ⟨a, b⟩ ha ⟨c, d⟩ hc
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ha hc
    obtain ⟨h1, h2⟩ := ST_exp_inj hp hq hpq ha.1.1 hc.1.1 ha.1.2 hc.1.2 (ha.2.symm.trans hc.2)
    simp [h1, h2]
  exact_mod_cast this

/-- Binary cyclotomic polynomials have coefficients in `{-1, 0, 1}`. -/
theorem abs_coeff_cyc_pq_le_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (k : ℕ) :
    |(cyclotomic (p * q) ℤ).coeff k| ≤ 1 := by
  by_cases hk : p * q ≤ k
  · have hdeg : (cyclotomic (p * q) ℤ).natDegree < k := by
      rw [natDegree_cyclotomic]
      exact lt_of_lt_of_le (Nat.totient_lt _ (Nat.one_lt_mul_iff.2
        ⟨hp.pos, hq.pos, Or.inl hp.one_lt⟩)) hk
    rw [coeff_eq_zero_of_natDegree_lt hdeg]; simp
  · push Not at hk
    have h := congrArg (fun f => coeff f k) (cyc_pq_ST hp hq hpq)
    simp only [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow', if_neg (not_le.2 hk),
      sub_mul, one_mul] at h
    rw [mul_comm X] at h
    have h1 := coeff_ST hp hq hpq k
    rw [abs_le]
    rcases k with _ | k
    · simp only [mul_coeff_zero, coeff_X_zero, mul_zero] at h
      constructor <;> linarith [h1.1, h1.2]
    · rw [coeff_mul_X] at h
      have h2 := coeff_ST hp hq hpq k
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem abs_coeff_cyc_prime_le_one {p : ℕ} (hp : p.Prime) (k : ℕ) :
    |(cyclotomic p ℤ).coeff k| ≤ 1 := by
  have := Fact.mk hp
  rw [cyclotomic_prime, finsetSum_coeff]
  simp only [coeff_X_pow, Finset.sum_boole]
  have : (Finset.filter (fun x => k = x) (Finset.range p)).card ≤ 1 := by
    rw [Finset.card_le_one]; intro a ha b hb
    simp only [Finset.mem_filter] at ha hb; rw [← ha.2, ← hb.2]
  rw [abs_le]; constructor
  · have : (0 : ℤ) ≤ ((Finset.filter (fun x => k = x) (Finset.range p)).card : ℤ) := by positivity
    linarith
  · exact_mod_cast this

theorem abs_coeff_expand_le {n : ℕ} (hn : 0 < n) (f : ℤ[X]) {B : ℤ} (hB : 0 ≤ B)
    (hf : ∀ k, |f.coeff k| ≤ B) (k : ℕ) : |(expand ℤ n f).coeff k| ≤ B := by
  rw [coeff_expand hn]
  split_ifs
  · exact hf _
  · simpa using hB

/-- The ternary identity `Φ_{pqr}(X^{pq}-1)(X-1) = Φ_{pq}(X^r)(X^p-1)(X^q-1)`. -/
theorem cyc_pqr_identity {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) :
    cyclotomic (p * q * r) ℤ * (X ^ (p * q) - 1) * (X - 1) =
      expand ℤ r (cyclotomic (p * q) ℤ) * (X ^ p - 1) * (X ^ q - 1) := by
  have hndvd : ¬ r ∣ p * q := by
    intro h
    rcases (Nat.Prime.dvd_mul hr).1 h with h | h
    · exact hpr ((Nat.prime_dvd_prime_iff_eq hr hp).1 h).symm
    · exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).1 h).symm
  rw [cyclotomic_expand_eq_cyclotomic_mul hr hndvd ℤ]
  linear_combination (-cyclotomic (p * q * r) ℤ) * cyc_pq_identity hp hq hpq

/-- Degenerate cases of the site statement (`p = q` or `q = r`): all coefficients are in `[-1,1]`. -/
theorem degenerate {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≤ q)
    (hqr : q ≤ r) (hdeg : p = q ∨ q = r) (i : ℕ) :
    |(cyclotomic (p * q * r) ℤ).coeff i| ≤ 1 := by
  rcases hdeg with rfl | rfl
  · rcases eq_or_lt_of_le hqr with rfl | hlt
    · -- p = q = r
      have e1 : cyclotomic (p * p * p) ℤ = expand ℤ p (expand ℤ p (cyclotomic p ℤ)) := by
        rw [cyclotomic_expand_eq_cyclotomic hp dvd_rfl, cyclotomic_expand_eq_cyclotomic hp
          (dvd_mul_left p p)]
      rw [e1]
      exact abs_coeff_expand_le hp.pos _ zero_le_one
        (abs_coeff_expand_le hp.pos _ zero_le_one (abs_coeff_cyc_prime_le_one hp)) i
    · have e1 : cyclotomic (p * p * r) ℤ = expand ℤ p (cyclotomic (p * r) ℤ) := by
        rw [cyclotomic_expand_eq_cyclotomic hp (dvd_mul_right p r)]; ring_nf
      rw [e1]
      exact abs_coeff_expand_le hp.pos _ zero_le_one
        (abs_coeff_cyc_pq_le_one hp hr hlt.ne) i
  · rcases eq_or_lt_of_le hpq with rfl | hlt
    · have e1 : cyclotomic (p * p * p) ℤ = expand ℤ p (expand ℤ p (cyclotomic p ℤ)) := by
        rw [cyclotomic_expand_eq_cyclotomic hp dvd_rfl, cyclotomic_expand_eq_cyclotomic hp
          (dvd_mul_left p p)]
      rw [e1]
      exact abs_coeff_expand_le hp.pos _ zero_le_one
        (abs_coeff_expand_le hp.pos _ zero_le_one (abs_coeff_cyc_prime_le_one hp)) i
    · have e1 : cyclotomic (p * q * q) ℤ = expand ℤ q (cyclotomic (p * q) ℤ) := by
        rw [cyclotomic_expand_eq_cyclotomic hq (dvd_mul_left q p)]
      rw [e1]
      exact abs_coeff_expand_le hq.pos _ zero_le_one
        (abs_coeff_cyc_pq_le_one hp hq hlt.ne) i

/-- The site statement follows from its strictly ternary case `p < q < r`. -/
theorem main_of_ternary
    (H : ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → 3 ≤ p → p < q → q < r →
      ∀ i : ℕ, 3 * |(cyclotomic (p * q * r) ℤ).coeff i| ≤ 2 * (p : ℤ)) :
    ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → 3 ≤ p → p ≤ q → q ≤ r →
      ∀ i : ℕ, 3 * |(cyclotomic (p * q * r) ℤ).coeff i| ≤ 2 * (p : ℤ) := by
  intro p q r hp hq hr h3 hpq hqr i
  by_cases hd : p = q ∨ q = r
  · have := degenerate hp hq hr hpq hqr hd i
    have h3' : (3 : ℤ) ≤ p := by exact_mod_cast h3
    linarith
  · push Not at hd
    exact H p q r hp hq hr h3 (lt_of_le_of_ne hpq hd.1) (lt_of_le_of_ne hqr hd.2) i

/-- `Φ_{pqr}(X^{pq}-1) = Φ_{pq}(X^r)(X^q-1)(1+X+…+X^{p-1})`. -/
theorem cyc_pqr_identity' {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) :
    cyclotomic (p * q * r) ℤ * (X ^ (p * q) - 1) =
      expand ℤ r (cyclotomic (p * q) ℤ) * (X ^ q - 1) * ∑ t ∈ Finset.range p, (X : ℤ[X]) ^ t := by
  have h := cyc_pqr_identity hp hq hr hpq hpr hqr
  have hg : (∑ t ∈ Finset.range p, (X : ℤ[X]) ^ t) * (X - 1) = X ^ p - 1 := geom_sum_mul _ _
  have hne : (X - 1 : ℤ[X]) ≠ 0 := X_sub_C_ne_zero 1
  apply mul_right_cancel₀ hne
  rw [← hg] at h
  linear_combination h

/-- The window weight: `χ(n) = [n mod pq < p] - [q ≤ n mod pq < q + p]`. -/
def chi (p q n : ℕ) : ℤ :=
  (if n % (p * q) < p then 1 else 0) - (if q ≤ n % (p * q) ∧ n % (p * q) < q + p then 1 else 0)

/-- The truncated series `(X^q - 1)(1+…+X^{p-1})(1+X^{pq}+…+X^{(N-1)pq})`. -/
noncomputable def Hs (p q N : ℕ) : ℤ[X] :=
  (X ^ q - 1) * (∑ t ∈ Finset.range p, (X : ℤ[X]) ^ t) *
    ∑ s ∈ Finset.range N, ((X : ℤ[X]) ^ (p * q)) ^ s

theorem count_window (M c w N b : ℕ) (hM : 0 < M) (hcw : c + w ≤ M) (hb : b < N * M) :
    (∑ s ∈ Finset.range N, ∑ t ∈ Finset.range w,
      (if b = s * M + c + t then (1 : ℤ) else 0)) =
      if c ≤ b % M ∧ b % M < c + w then 1 else 0 := by
  have hdiv : b = b / M * M + b % M := by rw [Nat.div_add_mod' b M]
  have hmod : b % M < M := Nat.mod_lt _ hM
  have hq : b / M < N := by
    rw [Nat.div_lt_iff_lt_mul hM]; exact hb
  split_ifs with hc
  · rw [Finset.sum_eq_single (b / M)]
    · rw [Finset.sum_eq_single (b % M - c)]
      · rw [if_pos]; omega
      · intro t _ ht; rw [if_neg]; omega
      · intro ht; simp at ht; omega
    · intro s _ hs
      refine Finset.sum_eq_zero fun t ht => ?_
      simp only [Finset.mem_range] at ht
      rw [if_neg]
      intro h
      apply hs
      have : b / M = s := by
        rw [h]
        rw [show s * M + c + t = (c + t) + M * s by ring, Nat.add_mul_div_left _ _ hM,
          Nat.div_eq_of_lt (by omega)]
        simp
      exact this.symm
    · intro h; simp at h; omega
  · refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t ht => ?_
    simp only [Finset.mem_range] at ht
    rw [if_neg]
    intro h
    apply hc
    have : b % M = c + t := by
      rw [h, show s * M + c + t = (c + t) + M * s by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
    omega

theorem shifted_double_sum (M c w N : ℕ) :
    (X : ℤ[X]) ^ c * (∑ t ∈ Finset.range w, (X : ℤ[X]) ^ t) *
      ∑ s ∈ Finset.range N, ((X : ℤ[X]) ^ M) ^ s =
      ∑ s ∈ Finset.range N, ∑ t ∈ Finset.range w, (X : ℤ[X]) ^ (s * M + c + t) := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf

theorem coeff_shifted (M c w N b : ℕ) (hM : 0 < M) (hcw : c + w ≤ M) (hb : b < N * M) :
    ((X : ℤ[X]) ^ c * (∑ t ∈ Finset.range w, (X : ℤ[X]) ^ t) *
      ∑ s ∈ Finset.range N, ((X : ℤ[X]) ^ M) ^ s).coeff b =
      if c ≤ b % M ∧ b % M < c + w then 1 else 0 := by
  rw [shifted_double_sum, finsetSum_coeff]
  simp_rw [finsetSum_coeff, coeff_X_pow]
  exact count_window M c w N b hM hcw hb

theorem two_le_mul_sub {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : q + p ≤ p * q := by
  have h2p := hp.two_le; have h2q := hq.two_le
  nlinarith

theorem coeff_Hs {p q N b : ℕ} (hp : p.Prime) (hq : q.Prime) (hb : b < N * (p * q)) :
    (Hs p q N).coeff b = - chi p q b := by
  have hM : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have hqp := two_le_mul_sub hp hq
  have e : Hs p q N = (X : ℤ[X]) ^ q * (∑ t ∈ Finset.range p, (X : ℤ[X]) ^ t) *
      ∑ s ∈ Finset.range N, ((X : ℤ[X]) ^ (p * q)) ^ s -
      (X : ℤ[X]) ^ 0 * (∑ t ∈ Finset.range p, (X : ℤ[X]) ^ t) *
      ∑ s ∈ Finset.range N, ((X : ℤ[X]) ^ (p * q)) ^ s := by
    rw [Hs]; ring
  rw [e, coeff_sub, coeff_shifted _ _ _ _ _ hM hqp hb,
    coeff_shifted _ _ _ _ _ hM (by omega) hb, chi]
  simp only [zero_le, true_and, zero_add]
  ring

/-- **Ternary coefficient formula** (a form of Zhao–Zhang, Thm 2.15 of arXiv 2304.09250):
`a_{pqr}(k) = Σ_{a+b=k} [Φ_{pq}(X^r)]_a · χ(b)`. -/
theorem coeff_ternary {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (k : ℕ) :
    (cyclotomic (p * q * r) ℤ).coeff k =
      ∑ x ∈ Finset.antidiagonal k, (expand ℤ r (cyclotomic (p * q) ℤ)).coeff x.1 * chi p q x.2 := by
  set N := k + 1
  have hM : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have h := cyc_pqr_identity' hp hq hr hpq hpr hqr
  have hgeo : (X ^ (p * q) - 1 : ℤ[X]) * ∑ s ∈ Finset.range N, ((X : ℤ[X]) ^ (p * q)) ^ s =
      X ^ (N * (p * q)) - 1 := by
    rw [mul_comm, geom_sum_mul, ← pow_mul, mul_comm]
  have key : cyclotomic (p * q * r) ℤ * (X ^ (N * (p * q)) - 1) =
      expand ℤ r (cyclotomic (p * q) ℤ) * Hs p q N := by
    rw [← hgeo, Hs]
    linear_combination (∑ s ∈ Finset.range N, ((X : ℤ[X]) ^ (p * q)) ^ s) * h
  have hk : k < N * (p * q) := by
    have : 1 ≤ p * q := hM
    show k < (k + 1) * (p * q)
    nlinarith
  have hc := congrArg (fun f => coeff f k) key
  simp only [mul_sub, mul_one, coeff_sub] at hc
  rw [coeff_mul_X_pow', if_neg (not_le.2 hk), coeff_mul] at hc
  have : ∀ x ∈ Finset.antidiagonal k, (expand ℤ r (cyclotomic (p * q) ℤ)).coeff x.1 *
      (Hs p q N).coeff x.2 = - ((expand ℤ r (cyclotomic (p * q) ℤ)).coeff x.1 * chi p q x.2) := by
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    rw [coeff_Hs hp hq (by omega)]; ring
  rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib] at hc
  linarith

/-- Clean form: `a_{pqr}(k) = Σ_{m ≤ k/r} a_{pq}(m) · χ(k - m r)`. -/
theorem coeff_ternary' {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (k : ℕ) :
    (cyclotomic (p * q * r) ℤ).coeff k =
      ∑ m ∈ Finset.range (k / r + 1), (cyclotomic (p * q) ℤ).coeff m * chi p q (k - m * r) := by
  rw [coeff_ternary hp hq hr hpq hpr hqr, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (expand ℤ r (cyclotomic (p * q) ℤ)).coeff a * chi p q b)]
  simp only [coeff_expand hr.pos, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij' (fun m _ => m * r) (fun a _ => a / r) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_range] at hm
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, dvd_mul_left r m⟩
    have : m ≤ k / r := by omega
    have := (Nat.le_div_iff_mul_le hr.pos).1 this
    omega
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha
    rw [Finset.mem_range]
    have : a / r ≤ k / r := Nat.div_le_div_right (by omega)
    omega
  · intro m _
    simp [Nat.mul_div_cancel _ hr.pos]
  · intro a ha
    rw [Finset.mem_filter] at ha
    exact Nat.div_mul_cancel ha.2
  · intro m _
    simp [Nat.mul_div_cancel _ hr.pos]

/-- Exact binary coefficients: for `k < pq`, `a_{pq}(k) = e(k) - e(k-1)` where `e` is the 0/1
coefficient sequence of `ST` (indicator of `{jq + ip : j < p, i < q}`), and `a_{pq}(k) = 0` for
`k ≥ pq`. -/
theorem coeff_cyc_pq_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (k : ℕ)
    (hk : k < p * q) :
    (cyclotomic (p * q) ℤ).coeff k =
      (ST p q).coeff k - (if k = 0 then 0 else (ST p q).coeff (k - 1)) := by
  have h := congrArg (fun f => coeff f k) (cyc_pq_ST hp hq hpq)
  simp only [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow', if_neg (not_le.2 hk),
    sub_mul, one_mul] at h
  rw [mul_comm X] at h
  rcases k with _ | k
  · simp only [mul_coeff_zero, coeff_X_zero, mul_zero] at h
    simp; linarith
  · rw [coeff_mul_X] at h
    simp; linarith

/-- `χ` on the integers (period `pq`). -/
def chiZ (p q : ℕ) (n : ℤ) : ℤ :=
  (if n % ((p * q : ℕ) : ℤ) < p then 1 else 0) -
    (if (q : ℤ) ≤ n % ((p * q : ℕ) : ℤ) ∧ n % ((p * q : ℕ) : ℤ) < q + p then 1 else 0)

theorem chi_eq_chiZ (p q n : ℕ) : chi p q n = chiZ p q n := by
  rw [chi, chiZ, ← Int.natCast_mod]
  simp only [Nat.cast_lt, Nat.cast_le, ← Nat.cast_add]

theorem chiZ_add_mul (p q : ℕ) (n c : ℤ) : chiZ p q (n + c * ((p * q : ℕ) : ℤ)) = chiZ p q n := by
  simp only [chiZ, Int.add_mul_emod_self_right]

/-- **Zhao–Zhang zero sum** (cf. Thm 2.17 of arXiv 2304.09250): the untruncated sum vanishes. -/
theorem full_sum_zero {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (k : ℕ) :
    ∑ m ∈ Finset.range (p * q), (cyclotomic (p * q) ℤ).coeff m * chiZ p q (k - m * r) = 0 := by
  have hM : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  set K := k + 2 * (p * q * r) with hK
  have hdeg : (cyclotomic (p * q * r) ℤ).natDegree < K := by
    rw [natDegree_cyclotomic]
    have := Nat.totient_le (p * q * r)
    have : 0 < p * q * r := Nat.mul_pos hM hr.pos
    omega
  have h0 := coeff_ternary' hp hq hr hpq hpr hqr K
  rw [coeff_eq_zero_of_natDegree_lt hdeg] at h0
  have hsub : Finset.range (p * q) ⊆ Finset.range (K / r + 1) := by
    intro m hm
    rw [Finset.mem_range] at hm ⊢
    have : p * q ≤ K / r := by
      rw [Nat.le_div_iff_mul_le hr.pos]
      have : p * q * r ≤ 2 * (p * q * r) := by omega
      omega
    omega
  rw [← Finset.sum_subset hsub] at h0
  · rw [h0]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    congr 1
    have hle : m * r ≤ K := by
      have : m * r ≤ p * q * r := Nat.mul_le_mul_right r hm.le
      omega
    rw [chi_eq_chiZ, Nat.cast_sub hle, hK]
    have : ((k + 2 * (p * q * r) : ℕ) : ℤ) - ((m * r : ℕ) : ℤ) =
        ((k : ℤ) - (m : ℤ) * r) + (2 * r : ℤ) * ((p * q : ℕ) : ℤ) := by
      push_cast; ring
    rw [this, chiZ_add_mul]
  · intro m _ hm
    rw [Finset.mem_range, not_lt] at hm
    have : (cyclotomic (p * q) ℤ).natDegree < m := by
      rw [natDegree_cyclotomic]
      exact lt_of_lt_of_le (Nat.totient_lt _ (Nat.one_lt_mul_iff.2
        ⟨hp.pos, hq.pos, Or.inl hp.one_lt⟩)) hm
    rw [coeff_eq_zero_of_natDegree_lt this, zero_mul]

end SB

-- ===== Abs =====
/-! Abstract rotation bound (PAPER Sec. 6), in count variables. -/

namespace H2E

/-- contribution of a part at block `β` for the cut with block `B`:
full count if `β < B`, partial count if `β = B`, nothing otherwise. -/
def part (B β full part1 : ℤ) : ℤ := if β < B then full else if β = B then part1 else 0

theorem part_spec (B β f g : ℤ) :
    (β < B → part B β f g = f) ∧ (β = B → part B β f g = g) ∧ (B < β → part B β f g = 0) := by
  unfold part; refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> split_ifs <;> omega

set_option maxHeartbeats 4000000 in
theorem rot_bound (p s t n B cA1 cA2 cA'1 cA'2 cK1 cK2 jA1 jA2 jA'1 jA'2 jK1 jK2 : ℤ)
    (hs : 1 ≤ s) (ht : 2 ≤ t) (htp : t ≤ p - 2) (hn : 0 ≤ n) (hnp : n < p)
    (h1 : 0 ≤ jA1 ∧ jA1 ≤ cA1) (h2 : 0 ≤ jA2 ∧ jA2 ≤ cA2) (h3 : 0 ≤ jA'1 ∧ jA'1 ≤ cA'1)
    (h4 : 0 ≤ jA'2 ∧ jA'2 ≤ cA'2) (h5 : 0 ≤ jK1 ∧ jK1 ≤ cK1) (h6 : 0 ≤ jK2 ∧ jK2 ≤ cK2)
    (hA : cA1 + cA2 = s) (hA' : cA'1 + cA'2 = s) (hK1 : cK1 ≤ s) (hK2 : cK2 ≤ s)
    (hK : cK1 + cK2 ≤ s + 1)
    (hr2 : n = t - 1 → cK1 = cA'1 ∧ cK2 - cA'2 ≤ 1 ∧ cA'2 - cK2 ≤ 1)
    (hr4 : n = p - 1 → cK1 = cA1 ∧ cK2 - cA2 ≤ 1 ∧ cA2 - cK2 ≤ 1)
    (b2 b3 b4 : ℤ) (hb2 : (n + 1 = p ∧ b2 = 0) ∨ (n + 1 < p ∧ b2 = n + 1))
    (hb3 : (n < t ∧ b3 = n - t + p) ∨ (t ≤ n ∧ b3 = n - t))
    (hb4 : (n + 1 < t ∧ b4 = n + 1 - t + p) ∨ (t ≤ n + 1 ∧ b4 = n + 1 - t)) :
    -(s + 1) ≤ part B n (cA1 - cK1) (jA1 - jK1) + part B b2 (cA2 - cK2) (jA2 - jK2)
      - part B b3 (cA'1 - cK1) (jA'1 - jK1) - part B b4 (cA'2 - cK2) (jA'2 - jK2) ∧
    part B n (cA1 - cK1) (jA1 - jK1) + part B b2 (cA2 - cK2) (jA2 - jK2)
      - part B b3 (cA'1 - cK1) (jA'1 - jK1) - part B b4 (cA'2 - cK2) (jA'2 - jK2) ≤ s + 1 := by
  by_cases e2 : n = t - 1
  · obtain ⟨a, b, c⟩ := hr2 e2
    rcases hb2 with ⟨x2, rfl⟩ | ⟨x2, rfl⟩ <;> rcases hb3 with ⟨x3, rfl⟩ | ⟨x3, rfl⟩ <;>
      rcases hb4 with ⟨x4, rfl⟩ | ⟨x4, rfl⟩ <;> (try omega) <;> unfold part <;> split_ifs <;> omega
  · by_cases e4 : n = p - 1
    · obtain ⟨a, b, c⟩ := hr4 e4
      rcases hb2 with ⟨x2, rfl⟩ | ⟨x2, rfl⟩ <;> rcases hb3 with ⟨x3, rfl⟩ | ⟨x3, rfl⟩ <;>
        rcases hb4 with ⟨x4, rfl⟩ | ⟨x4, rfl⟩ <;> (try omega) <;> unfold part <;> split_ifs <;> omega
    · rcases hb2 with ⟨x2, rfl⟩ | ⟨x2, rfl⟩ <;> rcases hb3 with ⟨x3, rfl⟩ | ⟨x3, rfl⟩ <;>
        rcases hb4 with ⟨x4, rfl⟩ | ⟨x4, rfl⟩ <;> (try omega) <;> unfold part <;> split_ifs <;> omega

end H2E

-- ===== Mod =====
/-! Residue arithmetic and window counting. -/

namespace H2E

theorem emod_of_eq {x w p m : ℤ} (hw0 : 0 ≤ w) (hw : w < p) (h : x = w + p * m) : x % p = w := by
  rw [h, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hw0 hw]

theorem emod_sub_cases (a b p : ℤ) (hp : 0 < p) :
    (a - b) % p = if b % p ≤ a % p then a % p - b % p else a % p - b % p + p := by
  have ha := Int.mul_ediv_add_emod a p
  have hb := Int.mul_ediv_add_emod b p
  have ha0 := Int.emod_nonneg a hp.ne'
  have hb0 := Int.emod_nonneg b hp.ne'
  have ha1 := Int.emod_lt_of_pos a hp
  have hb1 := Int.emod_lt_of_pos b hp
  split_ifs with h
  · exact emod_of_eq (by omega) (by omega) (m := a / p - b / p) (by linear_combination hb - ha)
  · exact emod_of_eq (by omega) (by omega) (m := a / p - b / p - 1) (by linear_combination hb - ha)

theorem emod_add_cases (a b p : ℤ) (hp : 0 < p) :
    (a + b) % p = if a % p + b % p < p then a % p + b % p else a % p + b % p - p := by
  have ha := Int.mul_ediv_add_emod a p
  have hb := Int.mul_ediv_add_emod b p
  have ha0 := Int.emod_nonneg a hp.ne'
  have hb0 := Int.emod_nonneg b hp.ne'
  have ha1 := Int.emod_lt_of_pos a hp
  have hb1 := Int.emod_lt_of_pos b hp
  split_ifs with h
  · exact emod_of_eq (by omega) (by omega) (m := a / p + b / p) (by linear_combination -ha - hb)
  · exact emod_of_eq (by omega) (by omega) (m := a / p + b / p + 1) (by linear_combination -ha - hb)

theorem emod_bounds (a p : ℤ) (hp : 0 < p) : 0 ≤ a % p ∧ a % p < p :=
  ⟨Int.emod_nonneg a hp.ne', Int.emod_lt_of_pos a hp⟩

/-- `T mod pq = q (⌊T/q⌋ mod p) + T mod q`. -/
theorem emod_mul_split (T p q : ℤ) (hp : 0 < p) (hq : 0 < q) :
    T % (p * q) = q * ((T / q) % p) + T % q := by
  have h1 := Int.mul_ediv_add_emod T q
  have h2 := Int.mul_ediv_add_emod (T / q) p
  have b1 := emod_bounds (T / q) p hp
  have b2 := emod_bounds T q hq
  refine emod_of_eq (m := T / q / p) ?_ ?_ ?_
  · nlinarith
  · nlinarith
  · linear_combination (-1 : ℤ) * h1 - q * h2

/-- lexicographic comparison of `q b + o` and `q B + O`. -/
theorem lex_le (q b o B O : ℤ) (ho : 0 ≤ o ∧ o < q) (hO : 0 ≤ O ∧ O < q) :
    q * b + o ≤ q * B + O ↔ (b < B ∨ (b = B ∧ o ≤ O)) := by
  constructor
  · intro h
    rcases lt_trichotomy b B with h' | h' | h'
    · exact Or.inl h'
    · subst h'; right; exact ⟨rfl, by omega⟩
    · exfalso; nlinarith
  · rintro (h | ⟨rfl, h⟩)
    · nlinarith
    · omega

/-- Counting residues in a window of `P` consecutive integers. -/
theorem cnt_window (P : ℕ) (hP : 0 < P) (y lo hi : ℤ) (h0 : 0 ≤ lo) (h1 : lo ≤ hi)
    (h2 : hi ≤ P) :
    ∑ i ∈ Finset.range P, (if lo ≤ (y - i) % (P : ℤ) ∧ (y - i) % (P : ℤ) < hi then (1 : ℤ) else 0)
      = hi - lo := by
  have hP' : (0 : ℤ) < P := by exact_mod_cast hP
  calc _ = ∑ v ∈ Finset.range P, (if lo ≤ (v : ℤ) ∧ (v : ℤ) < hi then (1 : ℤ) else 0) :=
        Finset.sum_nbij' (s := Finset.range P) (t := Finset.range P) (fun i => ((y - i) % (P : ℤ)).toNat) (fun v => ((y - v) % (P : ℤ)).toNat)
          ?_ ?_ ?_ ?_ ?_
    _ = hi - lo := by
      rw [Finset.sum_boole]
      have : (Finset.range P).filter (fun v : ℕ => lo ≤ (v : ℤ) ∧ (v : ℤ) < hi) =
          Finset.Ico lo.toNat hi.toNat := by
        ext v; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [this, Nat.card_Ico]; omega
  · intro i _
    have := emod_bounds (y - i) P hP'
    simp only [Finset.mem_range]; omega
  · intro v _
    have := emod_bounds (y - v) P hP'
    simp only [Finset.mem_range]; omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    have hb := emod_bounds (y - i) P hP'
    have e : (((y - i) % (P : ℤ)).toNat : ℤ) = (y - i) % P := Int.toNat_of_nonneg hb.1
    rw [e]
    have : (y - (y - i) % (P : ℤ)) % P = i := by
      have h3 := Int.mul_ediv_add_emod (y - i) P
      exact emod_of_eq (by omega) (by omega) (m := (y - i) / P) (by linear_combination -h3)
    rw [this]; simp
  · intro v hv
    simp only [Finset.mem_range] at hv
    have hb := emod_bounds (y - v) P hP'
    have e : (((y - v) % (P : ℤ)).toNat : ℤ) = (y - v) % P := Int.toNat_of_nonneg hb.1
    rw [e]
    have : (y - (y - v) % (P : ℤ)) % P = v := by
      have h3 := Int.mul_ediv_add_emod (y - v) P
      exact emod_of_eq (by omega) (by omega) (m := (y - v) / P) (by linear_combination -h3)
    rw [this]; simp
  · intro i hi
    simp only [Finset.mem_range] at hi
    have hb := emod_bounds (y - i) P hP'
    have e : (((y - i) % (P : ℤ)).toNat : ℤ) = (y - i) % P := Int.toNat_of_nonneg hb.1
    simp only [e]

/-- value identity: `[x ≤ ν] - [x - s ≤ ν] = [x < s] - [1 ≤ x - ν ≤ s]` on residues. -/
theorem val_AK (p s x N : ℤ) (hs : 0 < s) (hsp : s < p) :
    ((if x % p ≤ N % p then 1 else 0) - (if (x - s) % p ≤ N % p then 1 else 0) : ℤ) =
      (if x % p < s then 1 else 0) - (if 1 ≤ (x - N) % p ∧ (x - N) % p ≤ s then 1 else 0) := by
  have hp : 0 < p := by omega
  rw [emod_sub_cases x s p hp, emod_sub_cases x N p hp, Int.emod_eq_of_lt (by omega) hsp]
  have := emod_bounds x p hp
  have := emod_bounds N p hp
  split_ifs <;> omega

example : (∑ i ∈ Finset.range 7, (if (2 : ℤ) ≤ (5 - i) % 7 ∧ ((5:ℤ) - i) % 7 < 5 then (1 : ℤ) else 0)) = 3 := by
  decide

end H2E

-- ===== Bin =====
/-! Binary cyclotomic coefficients in block/offset coordinates:
`a_{pq}(q b + o) = [<b + s o>_p ≤ b] - [<b + s o - s>_p ≤ b]` when `s q ≡ 1 (mod p)`. -/

open Polynomial

namespace H2E

theorem ST_coeff' (p q k : ℕ) :
    (SB.ST p q).coeff k =
      (((Finset.range p ×ˢ Finset.range q).filter (fun x => k = x.1 * q + x.2 * p)).card : ℤ) := by
  rw [SB.ST, finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_boole]

/-- semigroup indicator `e(m) = [q <s m>_p ≤ m]`. -/
def Ef (p q : ℕ) (s m : ℤ) : ℤ := if (q : ℤ) * ((s * m) % p) ≤ m then 1 else 0

theorem smod_eq {p q : ℕ} (hp : 0 < p) (s : ℤ) (hs : (s * q) % p = 1) (j i : ℤ) (hj0 : 0 ≤ j)
    (hj : j < p) : (s * (j * q + i * p)) % p = j := by
  have h := Int.mul_ediv_add_emod (s * q) p
  rw [hs] at h
  exact emod_of_eq hj0 hj (m := j * ((s * q) / p) + s * i) (by linear_combination (-j) * h)

theorem ST_coeff_eq {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (s : ℤ) (hs : (s * q) % p = 1) (m : ℕ)
    (hm : m < p * q) : (SB.ST p q).coeff m = Ef p q s m := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  rw [ST_coeff', Ef]
  have hb := emod_bounds (s * m) p hp'
  set j0 := (s * (m : ℤ)) % p with hj0
  -- every representation has j = j0
  have key : ∀ j i : ℕ, j < p → m = j * q + i * p → (j : ℤ) = j0 := by
    intro j i hj he
    rw [hj0, he]; push_cast
    exact (smod_eq hp s hs j i (by positivity) (by exact_mod_cast hj)).symm
  split_ifs with hc
  · -- the unique representation
    have hdvd : (p : ℤ) ∣ (m : ℤ) - q * j0 := by
      have h := Int.mul_ediv_add_emod (s * q) p
      rw [hs] at h
      have h2 := Int.mul_ediv_add_emod (s * m) p
      rw [← hj0] at h2
      exact ⟨q * ((s * m) / p) - m * ((s * q) / p), by linear_combination (-(q : ℤ)) * h2 + (m : ℤ) * h⟩
    obtain ⟨i0, hi0⟩ := hdvd
    have hi0n : 0 ≤ i0 := by
      by_contra hneg; push Not at hneg
      have : (p : ℤ) * i0 < 0 := by nlinarith
      omega
    have hi0q : i0 < q := by
      by_contra hneg; push Not at hneg
      have hmz : (m : ℤ) < p * q := by exact_mod_cast hm
      have : (p : ℤ) * q ≤ p * i0 := by nlinarith
      nlinarith
    rw [Nat.cast_eq_one, Finset.card_eq_one]
    refine ⟨(j0.toNat, i0.toNat), ?_⟩
    ext ⟨j, i⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hj, hi⟩, he⟩
      have := key j i hj he
      refine ⟨by omega, ?_⟩
      have he' : (m : ℤ) = j * q + i * p := by exact_mod_cast he
      have : (p : ℤ) * i = p * i0 := by rw [← hi0, he', this]; ring
      have := mul_left_cancel₀ hp'.ne' this
      omega
    · rintro ⟨rfl, rfl⟩
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have : ((j0.toNat * q + i0.toNat * p : ℕ) : ℤ) = m := by
        push_cast
        rw [Int.toNat_of_nonneg hb.1, Int.toNat_of_nonneg hi0n]
        linear_combination -hi0
      exact_mod_cast this.symm
  · rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨j, i⟩ hx he
    simp only [Finset.mem_product, Finset.mem_range] at hx
    have := key j i hx.1 he
    apply hc
    have he' : (m : ℤ) = j * q + i * p := by exact_mod_cast he
    rw [← this, he']
    nlinarith

theorem coeff_pq_E {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (s : ℤ)
    (hs : (s * q) % p = 1) (τ : ℕ) (hτ : τ < p * q) :
    (cyclotomic (p * q) ℤ).coeff τ = Ef p q s τ - Ef p q s ((τ : ℤ) - 1) := by
  rw [SB.coeff_cyc_pq_eq hp hq hpq τ hτ, ST_coeff_eq hp.pos hq.pos s hs τ hτ]
  congr 1
  rcases Nat.eq_zero_or_pos τ with rfl | h
  · simp only [if_true, Ef, Nat.cast_zero, zero_sub]
    have h1 := emod_bounds (s * -1) p (by exact_mod_cast hp.pos)
    have : (0 : ℤ) ≤ q * ((s * -1) % p) := mul_nonneg (by positivity) h1.1
    rw [if_neg (by omega)]
  · rw [if_neg (by omega), ST_coeff_eq hp.pos hq.pos s hs (τ - 1) (by omega)]
    congr 1; push_cast [Nat.cast_sub (show 1 ≤ τ by omega)]; ring

theorem Ef_bo {p q : ℕ} (hp : 0 < p) (s : ℤ) (hs : (s * q) % p = 1) (b o : ℤ)
    (ho : 0 ≤ o ∧ o < q) : Ef p q s (q * b + o) = if (b + s * o) % p ≤ b then 1 else 0 := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have e : (s * (q * b + o)) % p = (b + s * o) % p := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have h := Int.mul_ediv_add_emod (s * q) p
    rw [hs] at h
    have : s * (q * b + o) - (b + s * o) = p * (b * ((s * q) / p)) := by linear_combination (-b) * h
    rw [this, Int.mul_emod_right]
  rw [Ef, e]
  have hb := emod_bounds (b + s * o) p hp'
  have := lex_le (q : ℤ) ((b + s * o) % p) 0 b o ⟨le_refl _, by omega⟩ ho
  rw [add_zero] at this
  by_cases h : (b + s * o) % p ≤ b
  · rw [if_pos h, if_pos]; rw [this]; omega
  · rw [if_neg h, if_neg]; rw [this]; omega

/-- **Binary coefficient in block/offset form.** -/
theorem coeff_bo {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (s : ℤ)
    (hs : (s * q) % p = 1) (hs0 : 0 < s) (hsp : s < p) (b o : ℤ) (hb : 0 ≤ b ∧ b < p)
    (ho : 0 ≤ o ∧ o < q) :
    (cyclotomic (p * q) ℤ).coeff (q * b + o).toNat =
      (if (b + s * o) % p ≤ b then 1 else 0) - (if (b + s * o - s) % p ≤ b then 1 else 0) := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq.pos
  have hτ0 : 0 ≤ q * b + o := by nlinarith
  have hτ1 : q * b + o < p * q := by nlinarith
  rw [coeff_pq_E hp hq hpq s hs _ (by omega), Int.toNat_of_nonneg hτ0, Ef_bo hp.pos s hs b o ho]
  congr 1
  by_cases ho1 : 1 ≤ o
  · rw [show q * b + o - 1 = q * b + (o - 1) by ring, Ef_bo hp.pos s hs b (o - 1) ⟨by omega, by omega⟩]
    rw [show b + s * (o - 1) = b + s * o - s by ring]
  · have ho0 : o = 0 := by omega
    subst ho0
    rw [show q * b + 0 - 1 = q * (b - 1) + (q - 1) by ring,
      Ef_bo hp.pos s hs (b - 1) (q - 1) ⟨by omega, by omega⟩]
    have e : (b - 1 + s * (q - 1)) % p = (b - s) % p := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
      have h := Int.mul_ediv_add_emod (s * q) p
      rw [hs] at h
      have : b - 1 + s * (q - 1) - (b - s) = p * ((s * q) / p) := by linear_combination -h
      rw [this, Int.mul_emod_right]
    rw [e, mul_zero, add_zero, emod_sub_cases b s p hp', Int.emod_eq_of_lt hb.1 hb.2,
      Int.emod_eq_of_lt (by omega) hsp]
    split_ifs <;> omega

/-- sanity check of the formula against `Φ₁₅ = [1,-1,0,1,-1,1,0,-1,1]` (p = 3, q = 5, s = 2). -/
example : (List.range 15).map (fun τ : ℕ =>
    (if (((τ / 5 : ℕ) : ℤ) + 2 * ((τ % 5 : ℕ) : ℤ)) % 3 ≤ ((τ / 5 : ℕ) : ℤ) then (1 : ℤ) else 0) -
    (if (((τ / 5 : ℕ) : ℤ) + 2 * ((τ % 5 : ℕ) : ℤ) - 2) % 3 ≤ ((τ / 5 : ℕ) : ℤ) then 1 else 0)) =
    [1, -1, 0, 1, -1, 1, 0, -1, 1, 0, 0, 0, 0, 0, 0] := by decide

end H2E

-- ===== Win =====
/-! Kaplan window form for `r t ≡ 1 (mod pq)` (κ = 1), and the window coordinates. -/

open Polynomial

namespace H2E

noncomputable def acoef (p q : ℕ) (τ : ℤ) : ℤ := (cyclotomic (p * q) ℤ).coeff τ.toNat

/-- one window point: `a(τ⁺)[τ⁺ ≤ M] - a(τ⁻)[τ⁻ ≤ M]`, `τ⁺ = <t x>_{pq}`, `τ⁻ = <t (x - q)>_{pq}`. -/
noncomputable def gw (p q t M : ℕ) (x : ℤ) : ℤ :=
  (if (t * x) % ((p : ℤ) * q) ≤ M then acoef p q ((t * x) % ((p : ℤ) * q)) else 0) -
    (if (t * (x - q)) % ((p : ℤ) * q) ≤ M then acoef p q ((t * (x - q)) % ((p : ℤ) * q)) else 0)

theorem dvd_sub_iff_emod (P n i : ℤ) (h0 : 0 ≤ i) (h1 : i < P) : P ∣ n - i ↔ n % P = i := by
  rw [← Int.modEq_iff_dvd]
  unfold Int.ModEq
  rw [Int.emod_eq_of_lt h0 h1]
  exact eq_comm

theorem ind_lt_eq_sum (P n : ℤ) (p : ℕ) (hP : 0 < P) (hpP : (p : ℤ) ≤ P) :
    (if n % P < p then (1 : ℤ) else 0) =
      ∑ i ∈ Finset.range p, (if P ∣ n - i then (1 : ℤ) else 0) := by
  have hb := emod_bounds n P hP
  have e : ∀ i ∈ Finset.range p, (if P ∣ n - i then (1 : ℤ) else 0) =
      if (n % P).toNat = i then 1 else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [dvd_sub_iff_emod P n i (by positivity) (by omega)]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq]
  simp only [Finset.mem_range]
  split_ifs <;> omega

/-- `P ∣ x - m r ↔ m = <t x>_P` when `r t ≡ 1 (mod P)`. -/
theorem dvd_iff_eq_tmod (P x : ℤ) (r t : ℤ) (hP : 0 < P) (hrt : (r * t) % P = 1) (m : ℤ)
    (hm0 : 0 ≤ m) (hm : m < P) : P ∣ x - m * r ↔ m = (t * x) % P := by
  have h := Int.mul_ediv_add_emod (r * t) P
  rw [hrt] at h
  constructor
  · rintro ⟨j, hj⟩
    exact (emod_of_eq hm0 hm (m := m * ((r * t) / P) + t * j)
      (by linear_combination t * hj - m * h)).symm
  · intro hmx
    have h2 := Int.mul_ediv_add_emod (t * x) P
    rw [← hmx] at h2
    exact ⟨-(x * ((r * t) / P)) + r * ((t * x) / P), by linear_combination x * h - r * h2⟩

theorem sum_ite_cast_eq (M : ℕ) (f : ℕ → ℤ) (τ : ℤ) (hτ : 0 ≤ τ) :
    ∑ m ∈ Finset.range (M + 1), (if (m : ℤ) = τ then f m else 0) =
      if τ ≤ M then f τ.toNat else 0 := by
  have e : ∀ m ∈ Finset.range (M + 1), (if (m : ℤ) = τ then f m else 0) =
      if τ.toNat = m then f m else 0 := by
    intro m _
    by_cases h : (m : ℤ) = τ
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq]
  simp only [Finset.mem_range]
  by_cases h : τ ≤ M
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]

/-- **Window form** (Lemmas 1-3 of PAPER for κ = 1). -/
theorem coeff_window {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (t : ℕ) (hrt : ((r : ℤ) * t) % ((p : ℤ) * q) = 1) (k : ℕ)
    (hk : k < p * q * r) (c : ℤ) (hc : ((p : ℤ) * q) ∣ c - k) :
    (cyclotomic (p * q * r) ℤ).coeff k = ∑ i ∈ Finset.range p, gw p q t (k / r) (c - i) := by
  set P : ℤ := (p : ℤ) * q with hPdef
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hq2 : (2 : ℤ) ≤ q := by exact_mod_cast hq.two_le
  have hP : 0 < P := by positivity
  have hqp : (q : ℤ) + p ≤ P := by
    have := SB.two_le_mul_sub hp hq; rw [hPdef]; exact_mod_cast this
  have hM : k / r < p * q := by
    rw [Nat.div_lt_iff_lt_mul hr.pos]; exact hk
  rw [SB.coeff_ternary' hp hq hr hpq hpr hqr k]
  have step : ∀ m ∈ Finset.range (k / r + 1),
      (cyclotomic (p * q) ℤ).coeff m * SB.chi p q (k - m * r) =
      ∑ i ∈ Finset.range p, ((if (m : ℤ) = (t * (c - i)) % P then (cyclotomic (p * q) ℤ).coeff m
        else 0) - (if (m : ℤ) = (t * (c - i - q)) % P then (cyclotomic (p * q) ℤ).coeff m else 0)) := by
    intro m hm
    rw [Finset.mem_range] at hm
    have hmr : m * r ≤ k := by
      have := (Nat.le_div_iff_mul_le hr.pos).1 (Nat.lt_succ_iff.1 hm); exact this
    have hm0 : (0 : ℤ) ≤ m := by positivity
    have hmP : (m : ℤ) < P := by rw [hPdef]; exact_mod_cast (show m < p * q by omega)
    rw [SB.chi_eq_chiZ, SB.chiZ, Nat.cast_sub hmr]
    push_cast
    rw [← hPdef]
    set n : ℤ := (k : ℤ) - m * r with hn
    have e2 : (if (q : ℤ) ≤ n % P ∧ n % P < q + p then (1 : ℤ) else 0) =
        if (n - q) % P < p then 1 else 0 := by
      have := emod_bounds n P hP
      rw [emod_sub_cases n q P hP, Int.emod_eq_of_lt (a := (q : ℤ)) (b := P) (by positivity) (by omega)]
      split_ifs <;> omega
    rw [e2, ind_lt_eq_sum P n p hP (by omega), ind_lt_eq_sum P (n - q) p hP (by omega),
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have d1 : P ∣ n - i ↔ (m : ℤ) = (t * (c - i)) % P := by
      rw [← dvd_iff_eq_tmod P (c - i) r t hP hrt m hm0 hmP]
      have : c - i - m * r = (n - i) + (c - k) := by rw [hn]; ring
      rw [this, dvd_add_left hc]
    have d2 : P ∣ n - q - i ↔ (m : ℤ) = (t * (c - i - q)) % P := by
      rw [← dvd_iff_eq_tmod P (c - i - q) r t hP hrt m hm0 hmP]
      have : c - i - q - m * r = (n - q - i) + (c - k) := by rw [hn]; ring
      rw [this, dvd_add_left hc]
    rw [mul_sub]
    congr 1
    · by_cases h : P ∣ n - i
      · rw [if_pos h, if_pos (d1.1 h), mul_one]
      · rw [if_neg h, if_neg (fun h' => h (d1.2 h')), mul_zero]
    · by_cases h : P ∣ n - q - i
      · rw [if_pos h, if_pos (d2.1 h), mul_one]
      · rw [if_neg h, if_neg (fun h' => h (d2.2 h')), mul_zero]
  rw [Finset.sum_congr rfl step, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_sub_distrib, gw, ← hPdef]
  have b1 := emod_bounds (t * (c - i)) P hP
  have b2 := emod_bounds (t * (c - i - q)) P hP
  rw [sum_ite_cast_eq _ (fun m => (cyclotomic (p * q) ℤ).coeff m) _ b1.1,
    sum_ite_cast_eq _ (fun m => (cyclotomic (p * q) ℤ).coeff m) _ b2.1]
  rfl

end H2E

-- ===== Coord =====
/-! Window coordinates for κ = 1: with `N = ⌊t x / q⌋`, `o = t x mod q`, the point `x` carries
a `+` event at block `<N>` and a `-` event at block `<N - t>`, both at offset `o`, with values
`A(x) - K(x)` and `A'(x) - K(x)`. -/

open Polynomial

namespace H2E

/-- the lexicographic cut condition `q b + o ≤ M`. -/
abbrev lexP (q M b o : ℤ) : Prop := b < M / q ∨ (b = M / q ∧ o ≤ M % q)


def Aind (p s x : ℤ) : ℤ := if x % p < s then 1 else 0

def Kind (p s x N : ℤ) : ℤ := if 1 ≤ (x - N) % p ∧ (x - N) % p ≤ s then 1 else 0

theorem shift_val (p q s t x y d : ℤ) (hst : (s * t) % p = 1) (hsq : (s * q) % p = 1) :
    (y % p + s * ((t * x) % q) + d) % p = (x + y - (t * x) / q + d) % p := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  have h1 := Int.mul_ediv_add_emod (s * t) p
  have h2 := Int.mul_ediv_add_emod (s * q) p
  have h3 := Int.mul_ediv_add_emod (t * x) q
  have h4 := Int.mul_ediv_add_emod y p
  rw [hst] at h1; rw [hsq] at h2
  have : y % p + s * ((t * x) % q) + d - (x + y - (t * x) / q + d) =
      p * (-(y / p) + x * ((s * t) / p) - ((t * x) / q) * ((s * q) / p)) := by
    linear_combination h4 + s * h3 - x * h1 + ((t * x) / q) * h2
  rw [this, Int.mul_emod_right]

theorem gw_coord {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (t : ℕ) (s : ℤ)
    (hst : (s * t) % p = 1) (hsq : (s * q) % p = 1) (hs0 : 0 < s) (hsp : s < p) (M : ℕ)
    (x : ℤ) :
    gw p q t M x =
      (if lexP q M (((t * x) / q) % p) ((t * x) % q) then
        Aind p s x - Kind p s x ((t * x) / q) else 0) -
      (if lexP q M (((t * x) / q - t) % p) ((t * x) % q) then
        Aind p s (x - t) - Kind p s x ((t * x) / q) else 0) := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq.pos
  set N := (t * x) / q with hN
  set o := (t * x) % q with ho
  have hob := emod_bounds (t * x) q hq'
  have e1 : ((t : ℤ) * x) % (p * q) = q * (N % p) + o := emod_mul_split _ _ _ hp' hq'
  have et : (t : ℤ) * (x - q) = t * x + (-(t : ℤ)) * q := by ring
  have e2 : ((t : ℤ) * (x - q)) % (p * q) = q * ((N - t) % p) + o := by
    rw [emod_mul_split _ _ _ hp' hq', et, Int.add_mul_ediv_right _ _ hq'.ne',
      Int.add_mul_emod_self_right]
    rw [← hN, ← ho]; ring
  have hM := Int.mul_ediv_add_emod (M : ℤ) q
  have hMb := emod_bounds (M : ℤ) q hq'
  have l1 : (q * (N % p) + o ≤ (M : ℤ)) ↔ lexP q M (N % p) o := by
    unfold lexP
    conv_lhs => rw [← hM]
    exact lex_le _ _ _ _ _ ⟨hob.1, hob.2⟩ hMb
  have l2 : (q * ((N - t) % p) + o ≤ (M : ℤ)) ↔ lexP q M ((N - t) % p) o := by
    unfold lexP
    conv_lhs => rw [← hM]
    exact lex_le _ _ _ _ _ ⟨hob.1, hob.2⟩ hMb
  have nb := emod_bounds N p hp'
  have nb' := emod_bounds (N - t) p hp'
  have c1 : acoef p q (q * (N % p) + o) = Aind p s x - Kind p s x N := by
    rw [acoef, coeff_bo hp hq hpq s hsq hs0 hsp _ _ nb ⟨hob.1, hob.2⟩]
    have v1 := shift_val p q s t x N 0 hst hsq
    have v2 := shift_val p q s t x N (-s) hst hsq
    rw [← hN, ← ho] at v1 v2
    simp only [add_zero, sub_self] at v1 v2
    rw [show N % p + s * o - s = N % p + s * o + -s by ring, v1, v2,
      show x + N - N + -s = x - s by ring, show x + N - N = x by ring, val_AK p s x N hs0 hsp]
    rfl
  have c2 : acoef p q (q * ((N - t) % p) + o) = Aind p s (x - t) - Kind p s x N := by
    rw [acoef, coeff_bo hp hq hpq s hsq hs0 hsp _ _ nb' ⟨hob.1, hob.2⟩]
    have v1 := shift_val p q s t x (N - t) 0 hst hsq
    have v2 := shift_val p q s t x (N - t) (-s) hst hsq
    rw [← hN, ← ho] at v1 v2
    simp only [add_zero] at v1 v2
    rw [show (N - t) % p + s * o - s = (N - t) % p + s * o + -s by ring, v1, v2,
      show x + (N - t) - N + -s = x - t - s by ring, show x + (N - t) - N = x - t by ring,
      val_AK p s (x - t) (N - t) hs0 hsp, show x - t - (N - t) = x - N by ring]
    rfl
  unfold gw
  rw [e1, e2]
  by_cases g1 : lexP q M (N % p) o <;> by_cases g2 : lexP q M ((N - t) % p) o
  · rw [if_pos (l1.2 g1), if_pos g1, c1, if_pos (l2.2 g2), if_pos g2, c2]
  · rw [if_pos (l1.2 g1), if_pos g1, c1, if_neg (fun h => g2 (l2.1 h)), if_neg g2]
  · rw [if_neg (fun h => g1 (l1.1 h)), if_neg g1, if_pos (l2.2 g2), if_pos g2, c2]
  · rw [if_neg (fun h => g1 (l1.1 h)), if_neg g1, if_neg (fun h => g2 (l2.1 h)), if_neg g2]

end H2E

-- ===== Bound =====
/-! The bound `|S| ≤ s + 1` for every window and cut (PAPER Sec. 6, first half). -/

open Polynomial

namespace H2E

theorem part_sum (S : Finset ℕ) (w : ℕ → Prop) [DecidablePred w] (o X Y : ℕ → ℤ) (q M β : ℤ) :
    ∑ i ∈ S, (if w i then (if lexP q M β (o i) then X i - Y i else 0) else 0) =
      part (M / q) β (∑ i ∈ S, (if w i then X i else 0) - ∑ i ∈ S, (if w i then Y i else 0))
        (∑ i ∈ S, (if w i ∧ o i ≤ M % q then X i else 0) -
          ∑ i ∈ S, (if w i ∧ o i ≤ M % q then Y i else 0)) := by
  unfold part
  split_ifs with h1 h2
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold lexP
    split_ifs <;> first | ring1 | omega | (exfalso; tauto)
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold lexP
    split_ifs <;> first | ring1 | omega | (exfalso; tauto)
  · refine Finset.sum_eq_zero fun i _ => ?_
    unfold lexP
    split_ifs <;> first | ring1 | omega | (exfalso; tauto)

theorem cnt_window' (P : ℕ) (hP : 0 < P) (c d lo hi : ℤ) (h0 : 0 ≤ lo) (h1 : lo ≤ hi)
    (h2 : hi ≤ P) :
    ∑ i ∈ Finset.range P, (if lo ≤ (c - i - d) % (P : ℤ) ∧ (c - i - d) % (P : ℤ) < hi then (1 : ℤ)
      else 0) = hi - lo := by
  have e : ∀ i : ℕ, c - (i : ℤ) - d = (c - d) - i := fun i => by ring
  simp only [e]
  exact cnt_window P hP (c - d) lo hi h0 h1 h2

/-- all pointwise facts behind the count hypotheses of `rot_bound`. -/
theorem pt_all (p s t N0 x : ℤ) (z : Prop) [Decidable z] (hs : 1 ≤ s) (hsp : s + 1 < p)
    (ht : 2 ≤ t) (htp : t ≤ p - 2) :
    ((if z then Kind p s x N0 else 0) ≤
        (if 1 ≤ (x - N0) % p ∧ (x - N0) % p < s + 1 then 1 else 0)) ∧
    ((if ¬z then Kind p s x (N0 + 1) else 0) ≤
        (if 1 ≤ (x - (N0 + 1)) % p ∧ (x - (N0 + 1)) % p < s + 1 then 1 else 0)) ∧
    ((if z then Kind p s x N0 else 0) + (if ¬z then Kind p s x (N0 + 1) else 0) ≤
        (if 1 ≤ (x - N0) % p ∧ (x - N0) % p < s + 2 then 1 else 0)) ∧
    (Aind p s x = if 0 ≤ (x - 0) % p ∧ (x - 0) % p < s then 1 else 0) ∧
    (Aind p s (x - t) = if 0 ≤ (x - t) % p ∧ (x - t) % p < s then 1 else 0) ∧
    (N0 % p = t - 1 → (if z then Kind p s x N0 else 0) = (if z then Aind p s (x - t) else 0)) ∧
    (N0 % p = t - 1 → (if ¬z then Kind p s x (N0 + 1) else 0) - (if ¬z then Aind p s (x - t) else 0)
        ≤ (if s ≤ (x - t) % p ∧ (x - t) % p < s + 1 then 1 else 0)) ∧
    (N0 % p = t - 1 → -(if 0 ≤ (x - t) % p ∧ (x - t) % p < 1 then 1 else 0) ≤
        (if ¬z then Kind p s x (N0 + 1) else 0) - (if ¬z then Aind p s (x - t) else 0)) ∧
    (N0 % p = p - 1 → (if z then Kind p s x N0 else 0) = (if z then Aind p s x else 0)) ∧
    (N0 % p = p - 1 → (if ¬z then Kind p s x (N0 + 1) else 0) - (if ¬z then Aind p s x else 0)
        ≤ (if s ≤ (x - 0) % p ∧ (x - 0) % p < s + 1 then 1 else 0)) ∧
    (N0 % p = p - 1 → -(if 0 ≤ (x - 0) % p ∧ (x - 0) % p < 1 then 1 else 0) ≤
        (if ¬z then Kind p s x (N0 + 1) else 0) - (if ¬z then Aind p s x else 0)) := by
  have hp : 0 < p := by omega
  have r0 := emod_sub_cases x N0 p hp
  have r1 := emod_sub_cases x (N0 + 1) p hp
  have rt := emod_sub_cases x t p hp
  have n1 := emod_add_cases N0 1 p hp
  rw [Int.emod_eq_of_lt (by omega) (by omega : (1 : ℤ) < p)] at n1
  rw [Int.emod_eq_of_lt (by omega) (by omega : t < p)] at rt
  have bx := emod_bounds x p hp
  have bn := emod_bounds N0 p hp
  simp only [Kind, Aind, sub_zero]
  rw [r0, r1, rt, n1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro) <;> split_ifs <;> omega

/-- monotonicity of partial counts. -/
theorem mono_ind (z j : Prop) [Decidable z] [Decidable j] (X : ℤ) (h0 : 0 ≤ X) :
    0 ≤ (if z ∧ j then X else 0) ∧ (if z ∧ j then X else 0) ≤ (if z then X else 0) := by
  split_ifs <;> tauto

theorem split_ind (z : Prop) [Decidable z] (X : ℤ) :
    (if z then X else 0) + (if ¬z then X else 0) = X := by
  split_ifs <;> simp

theorem Aind_nonneg (p s x : ℤ) : 0 ≤ Aind p s x := by unfold Aind; split_ifs <;> omega
theorem Kind_nonneg (p s x N : ℤ) : 0 ≤ Kind p s x N := by unfold Kind; split_ifs <;> omega

/-- `⌊t x / q⌋` takes two values on a window of length `p` when `t (p - 1) < q`. -/
theorem N_two (p q t c : ℤ) (hq : 0 < q) (ht : 0 ≤ t) (htq : t * (p - 1) < q) (i : ℤ)
    (hi0 : 0 ≤ i) (hi : i ≤ p - 1) :
    (t * (c - i)) / q = (t * (c - (p - 1))) / q ∨ (t * (c - i)) / q = (t * (c - (p - 1))) / q + 1 := by
  have h1 : t * (c - (p - 1)) ≤ t * (c - i) := by nlinarith
  have h2 : t * (c - i) ≤ t * (c - (p - 1)) + 1 * q := by nlinarith
  have a1 := Int.ediv_le_ediv hq h1
  have a2 := Int.ediv_le_ediv hq h2
  rw [Int.add_mul_ediv_right _ _ hq.ne'] at a2
  omega

end H2E

-- ===== Bound2 =====
/-! Theorem E, upper/lower bound for every window and cut. -/

open Polynomial

namespace H2E

theorem window_bound {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (t : ℕ) (s : ℤ)
    (hst : (s * t) % p = 1) (hsq : (s * q) % p = 1) (hs : 1 ≤ s) (hsp : s + 1 < p)
    (ht : 2 ≤ (t : ℤ)) (htp : (t : ℤ) ≤ p - 2) (htq : (t : ℤ) * (p - 1) < q) (M : ℕ) (c : ℤ) :
    -(s + 1) ≤ ∑ i ∈ Finset.range p, gw p q t M (c - i) ∧
      ∑ i ∈ Finset.range p, gw p q t M (c - i) ≤ s + 1 := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq.pos
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℤ, N0 = ((t : ℤ) * (c - (p - 1))) / q := ⟨_, rfl⟩
  have hpt : ∀ i ∈ Finset.range p, gw p q t M (c - i) =
      (if ((t : ℤ) * (c - i)) / q = N0 then (if lexP q M (N0 % p) (((t : ℤ) * (c - i)) % q) then
        Aind p s (c - i) - Kind p s (c - i) N0 else 0) else 0) +
      (if ¬ ((t : ℤ) * (c - i)) / q = N0 then (if lexP q M ((N0 + 1) % p) (((t : ℤ) * (c - i)) % q)
        then Aind p s (c - i) - Kind p s (c - i) (N0 + 1) else 0) else 0) -
      (if ((t : ℤ) * (c - i)) / q = N0 then (if lexP q M ((N0 - t) % p) (((t : ℤ) * (c - i)) % q)
        then Aind p s (c - i - t) - Kind p s (c - i) N0 else 0) else 0) -
      (if ¬ ((t : ℤ) * (c - i)) / q = N0 then (if lexP q M ((N0 + 1 - t) % p)
        (((t : ℤ) * (c - i)) % q) then Aind p s (c - i - t) - Kind p s (c - i) (N0 + 1) else 0)
        else 0) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [gw_coord hp hq hpq t s hst hsq (by omega) (by omega) M (c - i)]
    rcases N_two p q t c hq' (by positivity) htq i (by positivity) (by omega) with h | h
    · rw [← hN0] at h
      rw [h]
      simp only [if_true, not_true_eq_false, if_false, add_zero, sub_zero]
    · rw [← hN0] at h
      rw [h]
      have hne : ¬ (N0 + 1 = N0) := by omega
      simp only [hne, if_true, not_false_eq_true, if_false, zero_add, sub_zero]
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  rw [part_sum (Finset.range p) (fun i : ℕ => ((t : ℤ) * (c - i)) / q = N0)
      (fun i : ℕ => ((t : ℤ) * (c - i)) % q) (fun i : ℕ => Aind p s (c - i))
      (fun i : ℕ => Kind p s (c - i) N0) q M (N0 % p),
    part_sum (Finset.range p) (fun i : ℕ => ¬ ((t : ℤ) * (c - i)) / q = N0)
      (fun i : ℕ => ((t : ℤ) * (c - i)) % q) (fun i : ℕ => Aind p s (c - i))
      (fun i : ℕ => Kind p s (c - i) (N0 + 1)) q M ((N0 + 1) % p),
    part_sum (Finset.range p) (fun i : ℕ => ((t : ℤ) * (c - i)) / q = N0)
      (fun i : ℕ => ((t : ℤ) * (c - i)) % q) (fun i : ℕ => Aind p s (c - i - t))
      (fun i : ℕ => Kind p s (c - i) N0) q M ((N0 - t) % p),
    part_sum (Finset.range p) (fun i : ℕ => ¬ ((t : ℤ) * (c - i)) / q = N0)
      (fun i : ℕ => ((t : ℤ) * (c - i)) % q) (fun i : ℕ => Aind p s (c - i - t))
      (fun i : ℕ => Kind p s (c - i) (N0 + 1)) q M ((N0 + 1 - t) % p)]
  -- pointwise facts
  have P := fun i : ℕ => pt_all p s t N0 (c - i) (((t : ℤ) * (c - i)) / q = N0) hs hsp ht htp
  have cnt := fun d lo hi : ℤ => cnt_window' p hp.pos c d lo hi
  -- the counts
  have hA : ∑ i ∈ Finset.range p, (if ((t : ℤ) * (c - i)) / q = N0 then Aind p s (c - i) else 0) +
      ∑ i ∈ Finset.range p, (if ¬ ((t : ℤ) * (c - i)) / q = N0 then Aind p s (c - i) else 0) = s := by
    rw [← Finset.sum_add_distrib]
    simp only [split_ind]
    rw [Finset.sum_congr rfl fun i _ => (P i).2.2.2.1, cnt 0 0 s le_rfl (by omega) (by omega)]
    ring
  have hA' : ∑ i ∈ Finset.range p, (if ((t : ℤ) * (c - i)) / q = N0 then Aind p s (c - i - t) else 0) +
      ∑ i ∈ Finset.range p, (if ¬ ((t : ℤ) * (c - i)) / q = N0 then Aind p s (c - i - t) else 0) = s := by
    rw [← Finset.sum_add_distrib]
    simp only [split_ind]
    rw [Finset.sum_congr rfl fun i _ => (P i).2.2.2.2.1, cnt t 0 s le_rfl (by omega) (by omega)]
    ring
  have hK1 : ∑ i ∈ Finset.range p, (if ((t : ℤ) * (c - i)) / q = N0 then Kind p s (c - i) N0 else 0)
      ≤ s := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.range p) => (P i).1
    rw [cnt N0 1 (s + 1) (by omega) (by omega) (by omega)] at this; linarith
  have hK2 : ∑ i ∈ Finset.range p,
      (if ¬ ((t : ℤ) * (c - i)) / q = N0 then Kind p s (c - i) (N0 + 1) else 0) ≤ s := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.range p) => (P i).2.1
    rw [cnt (N0 + 1) 1 (s + 1) (by omega) (by omega) (by omega)] at this; linarith
  have hK : ∑ i ∈ Finset.range p, (if ((t : ℤ) * (c - i)) / q = N0 then Kind p s (c - i) N0 else 0) +
      ∑ i ∈ Finset.range p,
        (if ¬ ((t : ℤ) * (c - i)) / q = N0 then Kind p s (c - i) (N0 + 1) else 0) ≤ s + 1 := by
    rw [← Finset.sum_add_distrib]
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.range p) => (P i).2.2.1
    rw [cnt N0 1 (s + 2) (by omega) (by omega) (by omega)] at this; linarith
  have hr2 : N0 % p = t - 1 →
      ∑ i ∈ Finset.range p, (if ((t : ℤ) * (c - i)) / q = N0 then Kind p s (c - i) N0 else 0) =
        ∑ i ∈ Finset.range p, (if ((t : ℤ) * (c - i)) / q = N0 then Aind p s (c - i - t) else 0) ∧
      ∑ i ∈ Finset.range p,
        (if ¬ ((t : ℤ) * (c - i)) / q = N0 then Kind p s (c - i) (N0 + 1) else 0) -
        ∑ i ∈ Finset.range p, (if ¬ ((t : ℤ) * (c - i)) / q = N0 then Aind p s (c - i - t) else 0)
          ≤ 1 ∧
      ∑ i ∈ Finset.range p, (if ¬ ((t : ℤ) * (c - i)) / q = N0 then Aind p s (c - i - t) else 0) -
        ∑ i ∈ Finset.range p,
          (if ¬ ((t : ℤ) * (c - i)) / q = N0 then Kind p s (c - i) (N0 + 1) else 0) ≤ 1 := by
    intro hn
    refine ⟨Finset.sum_congr rfl fun i _ => (P i).2.2.2.2.2.1 hn, ?_, ?_⟩
    · rw [← Finset.sum_sub_distrib]
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.range p) => (P i).2.2.2.2.2.2.1 hn
      rw [cnt t s (s + 1) (by omega) (by omega) (by omega)] at this; linarith
    · have := Finset.sum_le_sum fun i (_ : i ∈ Finset.range p) => (P i).2.2.2.2.2.2.2.1 hn
      rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, cnt t 0 1 le_rfl (by omega) (by omega)]
        at this
      linarith
  have hr4 : N0 % p = p - 1 →
      ∑ i ∈ Finset.range p, (if ((t : ℤ) * (c - i)) / q = N0 then Kind p s (c - i) N0 else 0) =
        ∑ i ∈ Finset.range p, (if ((t : ℤ) * (c - i)) / q = N0 then Aind p s (c - i) else 0) ∧
      ∑ i ∈ Finset.range p,
        (if ¬ ((t : ℤ) * (c - i)) / q = N0 then Kind p s (c - i) (N0 + 1) else 0) -
        ∑ i ∈ Finset.range p, (if ¬ ((t : ℤ) * (c - i)) / q = N0 then Aind p s (c - i) else 0)
          ≤ 1 ∧
      ∑ i ∈ Finset.range p, (if ¬ ((t : ℤ) * (c - i)) / q = N0 then Aind p s (c - i) else 0) -
        ∑ i ∈ Finset.range p,
          (if ¬ ((t : ℤ) * (c - i)) / q = N0 then Kind p s (c - i) (N0 + 1) else 0) ≤ 1 := by
    intro hn
    refine ⟨Finset.sum_congr rfl fun i _ => (P i).2.2.2.2.2.2.2.2.1 hn, ?_, ?_⟩
    · rw [← Finset.sum_sub_distrib]
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.range p) => (P i).2.2.2.2.2.2.2.2.2.1 hn
      rw [cnt 0 s (s + 1) (by omega) (by omega) (by omega)] at this; linarith
    · have := Finset.sum_le_sum fun i (_ : i ∈ Finset.range p) => (P i).2.2.2.2.2.2.2.2.2.2 hn
      rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, cnt 0 0 1 le_rfl (by omega) (by omega)]
        at this
      linarith
  -- monotonicity of the partial counts
  have mono : ∀ (w : ℕ → Prop) [DecidablePred w] (X : ℕ → ℤ), (∀ i, 0 ≤ X i) →
      0 ≤ ∑ i ∈ Finset.range p, (if w i ∧ ((t : ℤ) * (c - i)) % q ≤ (M : ℤ) % q then X i else 0) ∧
      ∑ i ∈ Finset.range p, (if w i ∧ ((t : ℤ) * (c - i)) % q ≤ (M : ℤ) % q then X i else 0) ≤
        ∑ i ∈ Finset.range p, (if w i then X i else 0) := by
    intro w _ X hX
    exact ⟨Finset.sum_nonneg fun i _ => (mono_ind _ _ _ (hX i)).1,
      Finset.sum_le_sum fun i _ => (mono_ind _ _ _ (hX i)).2⟩
  have m1 := mono (fun i : ℕ => ((t : ℤ) * (c - i)) / q = N0) (fun i => Aind p s (c - i))
    fun i => Aind_nonneg _ _ _
  have m2 := mono (fun i : ℕ => ¬ ((t : ℤ) * (c - i)) / q = N0) (fun i => Aind p s (c - i))
    fun i => Aind_nonneg _ _ _
  have m3 := mono (fun i : ℕ => ((t : ℤ) * (c - i)) / q = N0) (fun i => Aind p s (c - i - t))
    fun i => Aind_nonneg _ _ _
  have m4 := mono (fun i : ℕ => ¬ ((t : ℤ) * (c - i)) / q = N0) (fun i => Aind p s (c - i - t))
    fun i => Aind_nonneg _ _ _
  have m5 := mono (fun i : ℕ => ((t : ℤ) * (c - i)) / q = N0) (fun i => Kind p s (c - i) N0)
    fun i => Kind_nonneg _ _ _ _
  have m6 := mono (fun i : ℕ => ¬ ((t : ℤ) * (c - i)) / q = N0) (fun i => Kind p s (c - i) (N0 + 1))
    fun i => Kind_nonneg _ _ _ _
  -- blocks
  have bn := emod_bounds N0 p hp'
  have hb2 := emod_add_cases N0 1 p hp'
  rw [Int.emod_eq_of_lt (by omega) (by omega : (1 : ℤ) < p)] at hb2
  have hb3 := emod_sub_cases N0 t p hp'
  have hb4 := emod_sub_cases (N0 + 1) t p hp'
  rw [Int.emod_eq_of_lt (by omega) (by omega : (t : ℤ) < p)] at hb3 hb4
  exact rot_bound p s t (N0 % p) ((M : ℤ) / q) _ _ _ _ _ _ _ _ _ _ _ _ hs ht htp bn.1 bn.2
    m1 m2 m3 m4 m5 m6 hA hA' hK1 hK2 hK hr2 hr4 _ _ _
    (by split_ifs at hb2 <;> omega) (by split_ifs at hb3 <;> omega)
    (by split_ifs at hb2 hb4 <;> omega)

end H2E

-- ===== Main =====
/-! Coefficient bound, spread, Section 5, Dirichlet existence, assembly modulo attainment. -/

open Polynomial

namespace H2E

/-- standing hypotheses of Theorem E (all as integers where convenient). -/
structure EHyp (p q r t : ℕ) (s : ℤ) : Prop where
  hp : p.Prime
  hq : q.Prime
  hr : r.Prime
  hpq : p < q
  hqr : p * q < r
  hs : 2 ≤ s
  hsp : (s + 1) ^ 2 < p
  ht1 : 1 ≤ t
  htp : t < p
  hst : (s * t) % p = 1
  hqt : (q : ℤ) % p = t
  hq2 : (p : ℤ) ^ 2 < q
  hrt : ((r : ℤ) * t) % ((p : ℤ) * q) = 1

/-- Section 5: `s + 2 ≤ t ≤ p - s - 2`. -/
theorem t_range (s p t : ℤ) (hs : 2 ≤ s) (hp : (s + 1) ^ 2 < p) (ht0 : 1 ≤ t) (htp : t < p)
    (hst : (s * t) % p = 1) : s + 2 ≤ t ∧ t ≤ p - s - 2 := by
  constructor
  · by_contra h
    have h1 : s * t < p := by nlinarith
    rw [Int.emod_eq_of_lt (by nlinarith) h1] at hst
    nlinarith
  · by_contra h
    have hu : s * (p - t) < p - 1 := by nlinarith
    have hu0 : 0 < s * (p - t) := by nlinarith
    have := emod_of_eq (x := s * t) (w := p - s * (p - t)) (p := p) (m := s - 1) (by omega)
      (by omega) (by ring)
    rw [hst] at this
    omega

theorem EHyp.hsq {p q r t : ℕ} {s : ℤ} (h : EHyp p q r t s) : (s * q) % p = 1 := by
  have ht0 : (0 : ℤ) ≤ t := by positivity
  have htp : (t : ℤ) < p := by exact_mod_cast h.htp
  rw [Int.mul_emod, h.hqt, ← h.hst, Int.mul_emod s (t : ℤ), Int.emod_eq_of_lt ht0 htp]

theorem EHyp.coeff_bound {p q r t : ℕ} {s : ℤ} (h : EHyp p q r t s) (k : ℕ) (hk : k < p * q * r) :
    -(s + 1) ≤ (cyclotomic (p * q * r) ℤ).coeff k ∧ (cyclotomic (p * q * r) ℤ).coeff k ≤ s + 1 := by
  have hpq' : p ≠ q := h.hpq.ne
  have hpr : p ≠ r := by have := h.hqr; have := h.hq.two_le; intro e; subst e; nlinarith
  have hqr : q ≠ r := by have := h.hqr; have := h.hp.two_le; intro e; subst e; nlinarith
  have tr := t_range s p t h.hs h.hsp (by exact_mod_cast h.ht1) (by exact_mod_cast h.htp) h.hst
  have hs2 := h.hs
  rw [coeff_window h.hp h.hq h.hr hpq' hpr hqr t h.hrt k hk k (by simp)]
  have htq : (t : ℤ) * (p - 1) < q := by
    have : (t : ℤ) < p := by exact_mod_cast h.htp
    have := h.hq2
    nlinarith
  exact window_bound h.hp h.hq hpq' t s h.hst h.hsq (by omega) (by nlinarith) (by omega) (by omega)
    htq (k / r) k

/-- Dirichlet's theorem in the form used (closed by `Nat.forall_exists_prime_gt_and_eq_mod`
in the final file). -/
def DirichletAP : Prop :=
  ∀ (m : ℕ) (u : ZMod m), m ≠ 0 → IsUnit u → ∀ n : ℕ, ∃ p > n, p.Prime ∧ (p : ZMod m) = u

theorem exists_EHyp (hD : DirichletAP) (s : ℕ) (hs : 2 ≤ s) :
    ∃ p q r t : ℕ, EHyp p q r t s := by
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes ((s + 1) ^ 2 + 1)
  have hsp : s < p := by nlinarith
  haveI := Fact.mk hp
  have hs0 : (s : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd; have := Nat.le_of_dvd (by omega) hd; omega
  set t := ((s : ZMod p)⁻¹).val with htdef
  have hpt : (t : ZMod p) = (s : ZMod p)⁻¹ := by rw [htdef, ZMod.natCast_zmod_val]
  have hst : ((s * t : ℕ) : ZMod p) = 1 := by push_cast; rw [hpt, mul_inv_cancel₀ hs0]
  have htp : t < p := ZMod.val_lt _
  have ht0 : (t : ZMod p) ≠ 0 := by rw [hpt]; exact inv_ne_zero hs0
  have ht1 : 1 ≤ t := by
    by_contra h0; apply ht0; rw [show t = 0 by omega]; simp
  have hst' : ((s : ℤ) * t) % p = 1 := by
    have := congrArg ZMod.val hst
    rw [ZMod.val_natCast, ZMod.val_one] at this
    exact_mod_cast this
  obtain ⟨q, hq1, hq, hqt⟩ := hD p (t : ZMod p) hp.ne_zero (Ne.isUnit ht0) (p ^ 2)
  have hqt' : (q : ℤ) % p = t := by
    have := congrArg ZMod.val hqt
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt htp] at this
    exact_mod_cast this
  have hpq : p < q := by nlinarith [hp.two_le]
  have hcop : Nat.Coprime t (p * q) := by
    apply Nat.Coprime.mul_right
    · exact (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2
        (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)))
    · exact (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hq).2
        (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)))
  have hpq0 : p * q ≠ 0 := Nat.mul_ne_zero hp.ne_zero hq.ne_zero
  set u := ZMod.unitOfCoprime t hcop
  obtain ⟨r, hr1, hr, hru⟩ := hD (p * q) ((u⁻¹ : (ZMod (p * q))ˣ) : ZMod (p * q)) hpq0
    (Units.isUnit _) (p * q)
  have hrt : (((r * t : ℕ)) : ZMod (p * q)) = 1 := by
    push_cast
    rw [hru, show ((t : ZMod (p * q))) = (u : ZMod (p * q)) from rfl]
    exact Units.inv_mul u
  have hrt' : ((r : ℤ) * t) % ((p : ℤ) * q) = 1 := by
    have : Fact (1 < p * q) := ⟨by nlinarith [hp.two_le, hq.two_le]⟩
    have := congrArg ZMod.val hrt
    rw [ZMod.val_natCast, ZMod.val_one] at this
    exact_mod_cast this
  refine ⟨p, q, r, t, ⟨hp, hq, hr, hpq, hr1, by exact_mod_cast hs, by exact_mod_cast hp1, ht1, htp,
    hst', hqt', by exact_mod_cast hq1, hrt'⟩⟩

end H2E

-- ===== Attain =====
/-! Attainment of `±(s+1)` (PAPER Sec. 6, second half). -/

open Polynomial

namespace H2E

/-- CRT step: `N0 ≡ n (mod p)` and `t ∣ q (N0 + 1) + 1`. -/
theorem crt_N0 (p q t : ℕ) (hcop : Nat.Coprime (q * p) t) (n : ℤ) :
    ∃ N0 : ℤ, N0 % p = n % p ∧ (t : ℤ) ∣ q * (N0 + 1) + 1 := by
  have hc : IsCoprime ((q * p : ℕ) : ℤ) (t : ℤ) := Nat.isCoprime_iff_coprime.2 hcop
  obtain ⟨a, b, hab⟩ := hc
  push_cast at hab
  refine ⟨n + p * (-(a * (q * (n + 1) + 1))), by rw [Int.add_mul_emod_self_left], ?_⟩
  exact ⟨(q * (n + 1) + 1) * b, by linear_combination (-(q * (n + 1) + 1 : ℤ)) * hab⟩

/-- `x_w ≡ N0 + 1 + s (mod p)` when `t x_w = q (N0 + 1) + 1`. -/
theorem xw_dvd (p q t s xw N0 : ℤ) (hst : (s * t) % p = 1) (hqt : q % p = t % p)
    (hxw : t * xw = q * (N0 + 1) + 1) : p ∣ xw - (N0 + 1 + s) := by
  have h1 := Int.mul_ediv_add_emod (s * t) p
  rw [hst] at h1
  have h2 : p ∣ q - t := Int.ModEq.dvd hqt.symm
  obtain ⟨b, hb⟩ := h2
  exact ⟨-(xw * ((s * t) / p)) + s * b * (N0 + 1) + (N0 + 1) * ((s * t) / p),
    by linear_combination (xw - (N0 + 1)) * h1 + s * (N0 + 1) * hb + s * hxw⟩

/-- the two values of `⌊t x / q⌋` and `t x mod q` around `x_w`. -/
theorem config_No (q t xw N0 L j : ℤ) (hq : 0 < q) (ht : 2 ≤ t) (hxw : t * xw = q * (N0 + 1) + 1)
    (hL : t * L < q) (hj : t * j + 1 < q) (hL0 : 0 ≤ L) (hj0 : 0 ≤ j) :
    (j < L → (t * (xw - L + j)) / q = N0 ∧ (t * (xw - L + j)) % q = q + 1 + t * (j - L)) ∧
    (L ≤ j → (t * (xw - L + j)) / q = N0 + 1 ∧ (t * (xw - L + j)) % q = 1 + t * (j - L)) := by
  have e : t * (xw - L + j) = q * (N0 + 1) + 1 + t * (j - L) := by rw [← hxw]; ring
  constructor
  · intro hjL
    have a1 : t * (j - L) ≤ -t := by nlinarith
    have a2 : -(t * L) ≤ t * (j - L) := by nlinarith
    rw [e]
    exact (Int.ediv_emod_unique hq).2 ⟨by ring, by omega, by omega⟩
  · intro hjL
    have a1 : 0 ≤ t * (j - L) := by nlinarith
    have a2 : t * (j - L) ≤ t * j := by nlinarith
    rw [e]
    exact (Int.ediv_emod_unique hq).2 ⟨by ring, by omega, by omega⟩

/-- realising a pair (cut `M`, window representative `c`) by an exponent `k < pqr`. -/
theorem realize (P r M : ℕ) (hP : 0 < P) (hr : P < r) (hM : M < P) (c : ℤ) :
    ∃ k : ℕ, k < P * r ∧ k / r = M ∧ (P : ℤ) ∣ c - k := by
  have hP' : (0 : ℤ) < P := by exact_mod_cast hP
  have hb := emod_bounds (c - M * r) P hP'
  refine ⟨M * r + ((c - M * r) % P).toNat, ?_, ?_, ?_⟩
  · have : M * r + r ≤ P * r := by nlinarith
    omega
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  · push_cast
    rw [Int.toNat_of_nonneg hb.1]
    have := Int.mul_ediv_add_emod (c - M * r) P
    exact ⟨(c - M * r) / P, by linear_combination -this⟩

end H2E

-- ===== AttainP =====
open Polynomial

namespace H2E

theorem EHyp.cop {p q r t : ℕ} {s : ℤ} (h : EHyp p q r t s) : Nat.Coprime (q * p) t := by
  apply Nat.Coprime.symm
  apply Nat.Coprime.mul_right
  · exact Nat.coprime_comm.1 <| (Nat.Prime.coprime_iff_not_dvd h.hq).2
      (fun hd => by have := Nat.le_of_dvd (by have := h.ht1; omega) hd; have := h.htp; have := h.hpq; omega)
  · exact Nat.coprime_comm.1 <| (Nat.Prime.coprime_iff_not_dvd h.hp).2
      (fun hd => by have := Nat.le_of_dvd (by have := h.ht1; omega) hd; have := h.htp; omega)

set_option maxHeartbeats 2000000 in
/-- Attainment of `s + 1` (PAPER Sec. 6 with n = t, rotation 1). -/
theorem EHyp.attain_plus {p q r t : ℕ} {s : ℤ} (h : EHyp p q r t s) :
    ∃ k : ℕ, (cyclotomic (p * q * r) ℤ).coeff k = s + 1 := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast h.hp.pos
  have hq' : (0 : ℤ) < q := by exact_mod_cast h.hq.pos
  have hs2 := h.hs
  have tr := t_range s p t h.hs h.hsp (by exact_mod_cast h.ht1) (by exact_mod_cast h.htp) h.hst
  have hq2 := h.hq2
  have htq : (t : ℤ) * (p - 1) + 1 < q := by nlinarith
  have hpq' : p ≠ q := h.hpq.ne
  have hpr : p ≠ r := by have := h.hqr; have := h.hq.two_le; intro e; subst e; nlinarith
  have hqr : q ≠ r := by have := h.hqr; have := h.hp.two_le; intro e; subst e; nlinarith
  obtain ⟨N0, hN0, ⟨xw, hxw⟩⟩ := crt_N0 p q t h.cop t
  have htmod : (t : ℤ) % p = t := Int.emod_eq_of_lt (by positivity) (by omega)
  rw [htmod] at hN0
  set L : ℤ := t + s + 1 with hLdef
  have hxw' : (t : ℤ) * xw = q * (N0 + 1) + 1 := hxw.symm
  have hx0 : (p : ℤ) ∣ xw - L := by
    have d1 := xw_dvd p q t s xw N0 h.hst (by rw [h.hqt, htmod]) hxw'
    have d2 : (p : ℤ) ∣ t - N0 := Int.ModEq.dvd (show N0 ≡ t [ZMOD p] by
      unfold Int.ModEq; rw [hN0, htmod])
    have := dvd_sub d1 d2
    rw [show xw - (N0 + 1 + s) - (t - N0) = xw - L by rw [hLdef]; ring] at this
    exact this
  obtain ⟨m0, hm0⟩ := hx0
  set O : ℤ := q + 1 - t * (t + 2) with hOdef
  have hO0 : 0 ≤ O := by nlinarith
  have hO1 : O < q := by nlinarith
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (M : ℤ) = t * q + O := ⟨(t * q + O).toNat, Int.toNat_of_nonneg (by nlinarith)⟩
  have hMq : (M : ℤ) / q = t ∧ (M : ℤ) % q = O := (Int.ediv_emod_unique hq').2 ⟨by rw [hM]; ring, hO0, hO1⟩
  have hMlt : M < p * q := by
    have : (M : ℤ) < p * q := by nlinarith
    exact_mod_cast this
  set c : ℤ := xw - L + (p - 1) with hc
  obtain ⟨k, hk, hkr, hkc⟩ := realize (p * q) r M (Nat.mul_pos h.hp.pos h.hq.pos) h.hqr hMlt c
  refine ⟨k, ?_⟩
  push_cast at hkc
  rw [coeff_window h.hp h.hq h.hr hpq' hpr hqr t h.hrt k hk c hkc, hkr]
  have pt : ∀ i ∈ Finset.range p, gw p q t M (c - i) =
      (if 0 ≤ (c - i - 0) % p ∧ (c - i - 0) % p < s then 1 else 0) -
      (if 0 ≤ (c - i - t) % p ∧ (c - i - t) % p < s then 1 else 0) +
      (if t + 1 ≤ (c - i - 0) % p ∧ (c - i - 0) % p < t + s + 2 then 1 else 0) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hi' : (i : ℤ) < p := by exact_mod_cast hi
    set j : ℤ := (p : ℤ) - 1 - i with hj
    have hx : c - i = xw - L + j := by rw [hc, hj]; ring
    rw [hx, gw_coord h.hp h.hq hpq' t s h.hst h.hsq (by omega) (by nlinarith) M (xw - L + j)]
    have hj0 : 0 ≤ j := by omega
    have hjp : j < p := by omega
    have cfg := config_No q t xw N0 L j hq' (by omega) hxw' (by nlinarith) (by nlinarith) (by omega) hj0
    have r_x : (xw - L + j) % p = j := emod_of_eq hj0 hjp (m := m0) (by rw [hm0]; ring)
    have r_N := emod_sub_cases (xw - L + j) N0 p hp'
    have r_N1 := emod_sub_cases (xw - L + j) (N0 + 1) p hp'
    have r_t := emod_sub_cases (xw - L + j) t p hp'
    have b2 := emod_sub_cases N0 t p hp'
    have b3 := emod_add_cases N0 1 p hp'
    have b4 := emod_sub_cases (N0 + 1) t p hp'
    rw [Int.emod_eq_of_lt (by omega) (by omega : (1 : ℤ) < p)] at b3
    rw [r_x, hN0] at r_N
    rw [r_x, htmod] at r_t
    rw [hN0, htmod] at b2
    rw [hN0] at b3
    rw [htmod] at b4
    have b2' : (N0 - t) % p = 0 := by rw [b2]; split_ifs <;> omega
    have b3' : (N0 + 1) % p = t + 1 := by rw [b3]; split_ifs <;> omega
    have b4' : (N0 + 1 - t) % p = 1 := by rw [b4, b3']; split_ifs <;> omega
    rw [b3', r_x] at r_N1
    have r_N' : (t ≤ j ∧ (xw - L + j - N0) % p = j - t) ∨ (j < t ∧ (xw - L + j - N0) % p = j - t + p) := by
      split_ifs at r_N <;> omega
    have r_t' : (t ≤ j ∧ (xw - L + j - t) % p = j - t) ∨ (j < t ∧ (xw - L + j - t) % p = j - t + p) := by
      split_ifs at r_t <;> omega
    have r_N1' : (t + 1 ≤ j ∧ (xw - L + j - (N0 + 1)) % p = j - (t + 1)) ∨
        (j < t + 1 ∧ (xw - L + j - (N0 + 1)) % p = j - (t + 1) + p) := by
      split_ifs at r_N1 <;> omega
    clear r_N r_t r_N1 b2 b3 b4
    have hcmp : (t : ℤ) * (j - L) ≤ -((t : ℤ) * (t + 2)) ↔ j ≤ s - 1 := by
      constructor
      · intro hh; by_contra hh'; nlinarith
      · intro hh; nlinarith
    have hcmp1 := hcmp.1
    have hcmp2 := hcmp.2
    simp only [sub_zero]
    rw [r_x]
    by_cases hjL : j < L
    · obtain ⟨e1, e2⟩ := cfg.1 hjL
      rw [e1, e2]
      unfold lexP Aind Kind
      rw [hMq.1, hMq.2, r_x, hN0, b2']
      split_ifs <;> omega
    · obtain ⟨e1, e2⟩ := cfg.2 (by omega)
      rw [e1, e2]
      unfold lexP Aind Kind
      rw [hMq.1, hMq.2, r_x, b3', b4']
      split_ifs <;> omega
  rw [Finset.sum_congr rfl pt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    cnt_window' p h.hp.pos c 0 0 s le_rfl (by omega) (by omega),
    cnt_window' p h.hp.pos c t 0 s le_rfl (by omega) (by omega),
    cnt_window' p h.hp.pos c 0 (t + 1) (t + s + 2) (by omega) (by omega) (by omega)]
  ring

end H2E

-- ===== AttainM =====
open Polynomial

namespace H2E

set_option maxHeartbeats 2000000 in
/-- Attainment of `-(s + 1)` (PAPER Sec. 6 with n = s - 1, rotation 3). -/
theorem EHyp.attain_minus {p q r t : ℕ} {s : ℤ} (h : EHyp p q r t s) :
    ∃ k : ℕ, (cyclotomic (p * q * r) ℤ).coeff k = -(s + 1) := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast h.hp.pos
  have hq' : (0 : ℤ) < q := by exact_mod_cast h.hq.pos
  have hs2 := h.hs
  have tr := t_range s p t h.hs h.hsp (by exact_mod_cast h.ht1) (by exact_mod_cast h.htp) h.hst
  have hq2 := h.hq2
  have htq : (t : ℤ) * (p - 1) + 1 < q := by nlinarith
  have hpq' : p ≠ q := h.hpq.ne
  have hpr : p ≠ r := by have := h.hqr; have := h.hq.two_le; intro e; subst e; nlinarith
  have hqr : q ≠ r := by have := h.hqr; have := h.hp.two_le; intro e; subst e; nlinarith
  obtain ⟨N0, hN0, ⟨xw, hxw⟩⟩ := crt_N0 p q t h.cop (s - 1)
  have htmod : (t : ℤ) % p = t := Int.emod_eq_of_lt (by positivity) (by omega)
  rw [Int.emod_eq_of_lt (by omega) (by nlinarith : s - 1 < p)] at hN0
  set L : ℤ := s with hLdef
  have hxw' : (t : ℤ) * xw = q * (N0 + 1) + 1 := hxw.symm
  have hx0 : (p : ℤ) ∣ xw - L - s := by
    have d1 := xw_dvd p q t s xw N0 h.hst (by rw [h.hqt, htmod]) hxw'
    have d2 : (p : ℤ) ∣ (s - 1) - N0 := Int.ModEq.dvd (show N0 ≡ s - 1 [ZMOD p] by
      unfold Int.ModEq; rw [hN0, Int.emod_eq_of_lt (by omega) (by nlinarith : s - 1 < p)])
    have := dvd_sub d1 d2
    rw [show xw - (N0 + 1 + s) - (s - 1 - N0) = xw - L - s by rw [hLdef]; ring] at this
    exact this
  obtain ⟨m0, hm0⟩ := hx0
  have hq1 : (1 : ℤ) < q := by exact_mod_cast h.hq.one_lt
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (M : ℤ) = s * q + 1 := ⟨(s * q + 1).toNat, Int.toNat_of_nonneg (by nlinarith)⟩
  have hMq : (M : ℤ) / q = s ∧ (M : ℤ) % q = 1 := (Int.ediv_emod_unique hq').2 ⟨by rw [hM]; ring, by omega, hq1⟩
  have hMlt : M < p * q := by
    have : (M : ℤ) < p * q := by nlinarith
    exact_mod_cast this
  set c : ℤ := xw - L + (p - 1) with hc
  obtain ⟨k, hk, hkr, hkc⟩ := realize (p * q) r M (Nat.mul_pos h.hp.pos h.hq.pos) h.hqr hMlt c
  refine ⟨k, ?_⟩
  push_cast at hkc
  rw [coeff_window h.hp h.hq h.hr hpq' hpr hqr t h.hrt k hk c hkc, hkr]
  have pt : ∀ i ∈ Finset.range p, gw p q t M (c - i) =
      -(if s ≤ (c - i - 0) % p ∧ (c - i - 0) % p < 2 * s + 1 then 1 else 0) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hi' : (i : ℤ) < p := by exact_mod_cast hi
    set j : ℤ := (p : ℤ) - 1 - i with hj
    have hx : c - i = xw - L + j := by rw [hc, hj]; ring
    rw [hx, gw_coord h.hp h.hq hpq' t s h.hst h.hsq (by omega) (by nlinarith) M (xw - L + j)]
    have hj0 : 0 ≤ j := by omega
    have hjp : j < p := by omega
    have cfg := config_No q t xw N0 L j hq' (by omega) hxw' (by nlinarith) (by nlinarith) (by omega) hj0
    have r_x0 : (xw - L + j) % p = (j + s) % p := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, show xw - L + j - (j + s) = p * m0 by rw [← hm0]; ring,
        Int.mul_emod_right]
    have r_x : (j + s < p ∧ (xw - L + j) % p = j + s) ∨ (p ≤ j + s ∧ (xw - L + j) % p = j + s - p) := by
      rw [r_x0]
      by_cases hh : j + s < p
      · exact Or.inl ⟨hh, Int.emod_eq_of_lt (by omega) hh⟩
      · exact Or.inr ⟨by omega, emod_of_eq (by omega) (by omega) (m := 1) (by ring)⟩
    have bx := emod_bounds (xw - L + j) p hp'
    have r_N := emod_sub_cases (xw - L + j) N0 p hp'
    have r_N1 := emod_sub_cases (xw - L + j) (N0 + 1) p hp'
    have r_t := emod_sub_cases (xw - L + j) t p hp'
    have b2 := emod_sub_cases N0 t p hp'
    have b3 := emod_add_cases N0 1 p hp'
    have b4 := emod_sub_cases (N0 + 1) t p hp'
    rw [Int.emod_eq_of_lt (by omega) (by omega : (1 : ℤ) < p)] at b3
    rw [hN0] at r_N b2 b3
    rw [htmod] at r_t b2 b4
    have b2' : (N0 - t) % p = s - 1 - t + p := by rw [b2]; split_ifs <;> omega
    have b3' : (N0 + 1) % p = s := by rw [b3]; split_ifs <;> omega
    have b4' : (N0 + 1 - t) % p = s - t + p := by rw [b4, b3']; split_ifs <;> omega
    rw [b3'] at r_N1
    have r_N' : (s - 1 ≤ (xw - L + j) % p ∧ (xw - L + j - N0) % p = (xw - L + j) % p - (s - 1)) ∨
        ((xw - L + j) % p < s - 1 ∧ (xw - L + j - N0) % p = (xw - L + j) % p - (s - 1) + p) := by
      split_ifs at r_N <;> omega
    have r_t' : (t ≤ (xw - L + j) % p ∧ (xw - L + j - t) % p = (xw - L + j) % p - t) ∨ ((xw - L + j) % p < t ∧ (xw - L + j - t) % p = (xw - L + j) % p - t + p) := by
      split_ifs at r_t <;> omega
    have r_N1' : (s ≤ (xw - L + j) % p ∧ (xw - L + j - (N0 + 1)) % p = (xw - L + j) % p - s) ∨
        ((xw - L + j) % p < s ∧ (xw - L + j - (N0 + 1)) % p = (xw - L + j) % p - s + p) := by
      split_ifs at r_N1 <;> omega
    clear r_N r_t r_N1 b2 b3 b4
    have hcmp1 : (t : ℤ) * (j - L) ≤ 0 → j ≤ s := by intro hh; by_contra hh'; nlinarith
    have hcmp2 : j ≤ s → (t : ℤ) * (j - L) ≤ 0 := by intro hh; nlinarith
    simp only [sub_zero]
    by_cases hjL : j < L
    · obtain ⟨e1, e2⟩ := cfg.1 hjL
      rw [e1, e2]
      unfold lexP Aind Kind
      rw [hMq.1, hMq.2, b2']
      split_ifs <;> omega
    · obtain ⟨e1, e2⟩ := cfg.2 (by omega)
      rw [e1, e2]
      unfold lexP Aind Kind
      rw [hMq.1, hMq.2, b3', b4']
      split_ifs <;> omega
  rw [Finset.sum_congr rfl pt, Finset.sum_neg_distrib,
    cnt_window' p h.hp.pos c 0 s (2 * s + 1) (by omega) (by omega) (by nlinarith)]
  ring

end H2E

namespace H2E

theorem dirichlet : DirichletAP := fun m u hm hu n => by
  haveI : NeZero m := ⟨hm⟩
  exact Nat.forall_exists_prime_gt_and_eq_mod hu n

end H2E

namespace OMA.P_arxiv_1910_01039

open OMA.S_arxiv_1910_01039

/-- Height and maximum coefficient from a symmetric bound with both ends attained. -/
theorem AB_of (n H : ℕ) (hH : 0 < H)
    (hb : ∀ k ≤ (cyclotomic n ℤ).natDegree, -(H : ℤ) ≤ (cyclotomic n ℤ).coeff k ∧
      (cyclotomic n ℤ).coeff k ≤ H)
    (k1 k2 : ℕ) (e1 : (cyclotomic n ℤ).coeff k1 = H) (e2 : (cyclotomic n ℤ).coeff k2 = -(H : ℤ)) :
    A n = H ∧ B n = H := by
  have d1 : k1 ≤ (cyclotomic n ℤ).natDegree :=
    le_natDegree_of_ne_zero (by rw [e1]; exact_mod_cast hH.ne')
  have m1 : k1 ∈ Finset.range ((cyclotomic n ℤ).natDegree + 1) := by
    rw [Finset.mem_range]; omega
  constructor
  · unfold A
    apply le_antisymm
    · refine Finset.sup_le fun k hk => ?_
      rw [Finset.mem_range] at hk
      have h := hb k (by omega)
      have : (((cyclotomic n ℤ).coeff k).natAbs : ℤ) ≤ H := by
        rw [Int.natCast_natAbs]; exact abs_le.mpr h
      exact_mod_cast this
    · have := Finset.le_sup (f := fun i => ((cyclotomic n ℤ).coeff i).natAbs) m1
      simp only [e1, Int.natAbs_natCast] at this
      exact this
  · unfold B
    apply le_antisymm
    · refine Finset.sup_le fun k hk => ?_
      rw [Finset.mem_range] at hk
      exact (Int.toNat_le).mpr (hb k (by omega)).2
    · have := Finset.le_sup (f := fun i => ((cyclotomic n ℤ).coeff i).toNat) m1
      simp only [e1, Int.toNat_natCast] at this
      exact this

/-! m = 1: Φ₁ = X - 1. -/

theorem AB1 : A 1 = 1 ∧ B 1 = 1 := by
  have hd : (cyclotomic 1 ℤ).natDegree = 1 := by rw [natDegree_cyclotomic]; decide
  have c0 : (cyclotomic 1 ℤ).coeff 0 = -1 := by simp [cyclotomic_one, coeff_one]
  have c1 : (cyclotomic 1 ℤ).coeff 1 = 1 := by simp [cyclotomic_one, coeff_one]
  refine AB_of 1 1 (by norm_num) (fun k hk => ?_) 1 0 (by rw [c1]; rfl) (by rw [c0]; rfl)
  rw [hd] at hk
  interval_cases k
  · rw [c0]; norm_num
  · rw [c1]; norm_num

/-! m = 2: Φ₄₅₅ (455 = 5·7·13) has coefficients in [-2, 2] with both ends attained. -/

def tab (l : List ℤ) (k : ℕ) : ℤ := l.getD k 0

theorem tab_ge (l : List ℤ) (k : ℕ) (hk : l.length ≤ k) : tab l k = 0 := by
  simp only [tab, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_none hk]
  rfl

theorem ST_coeff (p q k : ℕ) :
    (SB.ST p q).coeff k =
      (((Finset.range p ×ˢ Finset.range q).filter (fun x => k = x.1 * q + x.2 * p)).card : ℤ) := by
  rw [SB.ST, finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_boole]

def l35 : List ℤ := [1, -1, 0, 0, 0, 1, -1, 1, -1, 0, 1, -1, 1, -1, 1, 0, -1, 1, -1, 1, 0, 0, 0, -1, 1]

theorem coeff35 (m : ℕ) : (cyclotomic 35 ℤ).coeff m = tab l35 m := by
  by_cases hm : m < 35
  · have h := SB.coeff_cyc_pq_eq (p := 5) (q := 7) Nat.prime_five (by decide) (by norm_num) m hm
    simp only [show 5 * 7 = 35 by rfl] at h
    rw [h]
    by_cases h0 : m = 0
    · subst h0; rw [ST_coeff]; decide
    · rw [if_neg h0, ST_coeff, ST_coeff]
      interval_cases m <;> first | (exact absurd rfl h0) | decide
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_cyclotomic, show Nat.totient 35 = 24 by decide]; omega),
      tab_ge _ _ (by simp [l35]; omega)]

def l455 : List ℤ := [1,1,1,1,1,0,0,-1,-1,-1,-1,-1,0,-1,-1,-1,-1,-1,0,0,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,0,0,-1,-1,-1,-1,-1,0,-1,-1,-1,-1,-1,0,0,1,1,1,1,1,0,0,0,0,0,1,1,1,1,1,1,1,0,0,0,-1,-1,-1,-2,-2,-2,-2,-1,-1,-1,0,0,0,1,1,1,2,2,2,2,1,0,0,-1,-1,0,0,0,1,0,0,0,-1,-1,0,-1,0,0,-1,-1,-1,-2,-1,-1,-1,0,0,0,1,1,1,2,2,2,2,2,1,1,0,0,0,0,-1,0,-1,-1,-1,-1,-2,-1,-2,-1,-1,-1,-1,0,-1,0,0,0,0,1,1,2,2,2,2,2,1,1,1,0,0,0,-1,-1,-1,-2,-1,-1,-1,0,0,-1,0,-1,-1,0,0,0,1,0,0,0,-1,-1,0,0,1,2,2,2,2,1,1,1,0,0,0,-1,-1,-1,-2,-2,-2,-2,-1,-1,-1,0,0,0,1,1,1,1,1,1,1,0,0,0,0,0,1,1,1,1,1,0,0,-1,-1,-1,-1,-1,0,-1,-1,-1,-1,-1,0,0,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,0,0,-1,-1,-1,-1,-1,0,-1,-1,-1,-1,-1,0,0,1,1,1,1,1]

set_option maxRecDepth 100000 in
theorem AB455 : A 455 = 2 ∧ B 455 = 2 := by
  have hc : ∀ k < 288 + 1, (cyclotomic 455 ℤ).coeff k = tab l455 k := by
    have tbl : ∀ k < 289, ∑ m ∈ Finset.range (k / 13 + 1), tab l35 m * SB.chi 5 7 (k - m * 13) =
        tab l455 k := by decide +kernel
    intro k hk
    have h := SB.coeff_ternary' (p := 5) (q := 7) (r := 13) Nat.prime_five (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) k
    simp only [show 5 * 7 * 13 = 455 by rfl, show 5 * 7 = 35 by rfl, coeff35] at h
    rw [h, tbl k hk]
  have hd : (cyclotomic 455 ℤ).natDegree = 288 := by rw [natDegree_cyclotomic]; decide +kernel
  have hb : ∀ k < 288 + 1, -2 ≤ tab l455 k ∧ tab l455 k ≤ 2 := by decide +kernel
  refine AB_of 455 2 (by norm_num) (fun k hk => ?_) 91 78 ?_ ?_
  · rw [hd] at hk
    rw [hc k (by omega)]
    exact_mod_cast hb k (by omega)
  · rw [hc 91 (by norm_num)]; decide
  · rw [hc 78 (by norm_num)]; decide

/-! m ≥ 3: Theorem E with s = m - 1 ≥ 2. -/

theorem AB_E {p q r t : ℕ} {s : ℕ} (h : H2E.EHyp p q r t (s : ℤ)) :
    A (p * q * r) = s + 1 ∧ B (p * q * r) = s + 1 := by
  have hdeg : (cyclotomic (p * q * r) ℤ).natDegree < p * q * r := by
    rw [natDegree_cyclotomic]
    exact Nat.totient_lt _ (by
      have := h.hp.two_le; have := h.hq.two_le; have := h.hr.two_le
      have : 1 < p * q := by nlinarith
      nlinarith)
  obtain ⟨k1, e1⟩ := h.attain_plus
  obtain ⟨k2, e2⟩ := h.attain_minus
  exact AB_of (p * q * r) (s + 1) (by omega)
    (fun k hk => by push_cast; exact h.coeff_bound k (by omega)) k1 k2
    (by rw [e1]; push_cast; rfl) (by rw [e2]; push_cast; rfl)

theorem pos_n {p q r t : ℕ} {s : ℕ} (h : H2E.EHyp p q r t (s : ℤ)) : 0 < p * q * r := by
  have := h.hp.pos; have := h.hq.pos; have := h.hr.pos
  positivity

theorem both (m : ℕ) (hm : 0 < m) : ∃ n : ℕ, 0 < n ∧ A n = m ∧ B n = m := by
  rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with h | h | h
  · subst h; exact ⟨1, by norm_num, AB1⟩
  · subst h; exact ⟨455, by norm_num, AB455⟩
  · obtain ⟨p, q, r, t, hE⟩ := H2E.exists_EHyp H2E.dirichlet (m - 1) (by omega)
    have e := AB_E hE
    rw [show m - 1 + 1 = m by omega] at e
    exact ⟨p * q * r, pos_n hE, e⟩

theorem main' : (∀ m : ℕ, 0 < m → ∃ n : ℕ, 0 < n ∧ A n = m) ∧
    (∀ m : ℕ, 0 < m → ∃ n : ℕ, 0 < n ∧ B n = m) :=
  ⟨fun m hm => (both m hm).imp fun _ h => ⟨h.1, h.2.1⟩,
   fun m hm => (both m hm).imp fun _ h => ⟨h.1, h.2.2⟩⟩

end OMA.P_arxiv_1910_01039

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_01039.main :=
  OMA.P_arxiv_1910_01039.main'
