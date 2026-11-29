import OMAStatements.S_mo_245346
import Mathlib

/-! Proof of MathOverflow 245346 (lefttosolve.com mo-245346): for every `k > 2` there is an additive
homomorphism `φ : ℤ[μ_∞] →+ ZMod k` that is nonzero on every root of unity.

* `f z` ("three phases"): write `z = exp(2πi x)`, `x ∈ ℚ/ℤ`; for each prime `p` take the first `p`-adic
  digit of the `p`-primary part of `x` (`digit`); the value is a product of signs times one of the
  phases `1, 1, -2` selected by the sum of phase shifts mod 3 (`FSq`). It is never `0` in `ZMod k`,
  and its sum over every coset `z·μ_p` vanishes (Lemma B, `lemmaB`, `F_coset`, `f_cond`).
* Coset criterion (Rédei–de Bruijn–Schoenberg direction, `SNfam`, `SN_all`): for every `N` there
  are `φ(N)` roots `b i` such that every `z ∈ μ_N` satisfies `g z = ∑ c i • g (b i)` with integer
  `c` independent of `g`, for all `g` with vanishing coset sums. Prime powers: the cyclotomic
  relation is itself a coset relation; coprime products: tensor the families.
* With `g = id` the `b i` span `ℚ(ζ_N)`, which has dimension `φ(N)` (`cyclotomic_eq_minpoly_rat`),
  so they are linearly independent (`indep`); hence every integer relation among roots of unity is
  killed by `f` (`kernel`), and `f` extends to `rootModule` (`main'`). -/

namespace OMA.MO245346

open Finset

/-! ## Part 1: p-parts of rationals, first p-adic digits, and the three-phase function `Fq` -/

/-- `y` has a denominator that is a power of `p`. -/
def PPow (p : ℕ) (y : ℚ) : Prop := ∃ a : ℕ, ∃ m : ℤ, y * (p : ℚ) ^ a = m

/-- `w` has a denominator prime to `p`. -/
def CoP (p : ℕ) (w : ℚ) : Prop := ∃ M : ℕ, ¬ p ∣ M ∧ ∃ m : ℤ, w * M = m

/-- `y ∈ [0,1)` is the `p`-primary part of `x` modulo `ℤ`. -/
def IsPP (p : ℕ) (x y : ℚ) : Prop := 0 ≤ y ∧ y < 1 ∧ PPow p y ∧ CoP p (x - y)

lemma isCoprime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) {M : ℕ} (hM : ¬ p ∣ M) :
    IsCoprime ((p : ℤ) ^ a) (M : ℤ) := by
  have h : Nat.Coprime (p ^ a) M :=
    Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).2 hM)
  have := Nat.isCoprime_iff_coprime.2 h
  push_cast at this
  exact this

lemma int_of_ppow_cop {p : ℕ} (hp : p.Prime) {w : ℚ} (h1 : PPow p w) (h2 : CoP p w) :
    ∃ n : ℤ, w = n := by
  obtain ⟨a, m, hm⟩ := h1
  obtain ⟨M, hM, n, hn⟩ := h2
  obtain ⟨u, v, huv⟩ := isCoprime_pow hp a hM
  have huv' : (u : ℚ) * (p : ℚ) ^ a + (v : ℚ) * M = 1 := by exact_mod_cast huv
  refine ⟨u * m + v * n, ?_⟩
  push_cast
  rw [← hm, ← hn]
  linear_combination (-w) * huv'

lemma ppow_sub {p : ℕ} {y y' : ℚ} (h : PPow p y) (h' : PPow p y') : PPow p (y - y') := by
  obtain ⟨a, m, hm⟩ := h
  obtain ⟨b, m', hm'⟩ := h'
  refine ⟨a + b, m * (p : ℤ) ^ b - m' * (p : ℤ) ^ a, ?_⟩
  push_cast
  rw [← hm, ← hm']
  ring

lemma cop_sub {p : ℕ} (hp : p.Prime) {w w' : ℚ} (h : CoP p w) (h' : CoP p w') :
    CoP p (w - w') := by
  obtain ⟨M, hM, m, hm⟩ := h
  obtain ⟨M', hM', m', hm'⟩ := h'
  refine ⟨M * M', fun hd => (hp.dvd_mul.1 hd).elim hM hM', m * M' - m' * M, ?_⟩
  push_cast
  rw [← hm, ← hm']
  ring

lemma isPP_unique {p : ℕ} (hp : p.Prime) {x y y' : ℚ} (h : IsPP p x y) (h' : IsPP p x y') :
    y = y' := by
  have hc := cop_sub hp h'.2.2.2 h.2.2.2
  rw [sub_sub_sub_cancel_left] at hc
  obtain ⟨n, hn⟩ := int_of_ppow_cop hp (ppow_sub h.2.2.1 h'.2.2.1) hc
  have h1 : (n : ℚ) < 1 := by linarith [h.2.1, h'.1]
  have h2 : (-1 : ℚ) < n := by linarith [h.1, h'.2.1]
  have h1' : n < 1 := by exact_mod_cast h1
  have h2' : -1 < n := by exact_mod_cast h2
  have : n = 0 := by omega
  rw [this] at hn
  push_cast at hn
  linarith

lemma isPP_exists {p : ℕ} (hp : p.Prime) (x : ℚ) : ∃ y, IsPP p x y := by
  obtain ⟨a, M, hM, hd⟩ := Nat.exists_eq_pow_mul_and_not_dvd x.den_nz p hp.ne_one
  obtain ⟨u, v, huv⟩ := isCoprime_pow hp a hM
  have huv' : (u : ℚ) * (p : ℚ) ^ a + (v : ℚ) * M = 1 := by exact_mod_cast huv
  have hx : x * ((p : ℚ) ^ a * M) = x.num := by
    have := Rat.mul_den_eq_num x
    rw [hd] at this
    push_cast at this
    exact this
  refine ⟨Int.fract (x * M * v), Int.fract_nonneg _, Int.fract_lt_one _,
    ⟨a, x.num * v - ⌊x * M * v⌋ * (p : ℤ) ^ a, ?_⟩, ⟨M, hM, x.num * u + ⌊x * M * v⌋ * M, ?_⟩⟩
  · unfold Int.fract
    push_cast
    linear_combination (v : ℚ) * hx
  · unfold Int.fract
    push_cast
    linear_combination (-(x * M)) * huv' + (u : ℚ) * hx

/-- The `p`-primary part of `x` in `[0,1)`. -/
noncomputable def pPart (p : ℕ) (x : ℚ) : ℚ :=
  if hp : p.Prime then Classical.choose (isPP_exists hp x) else 0

lemma pPart_spec {p : ℕ} (hp : p.Prime) (x : ℚ) : IsPP p x (pPart p x) := by
  rw [pPart, dif_pos hp]
  exact Classical.choose_spec (isPP_exists hp x)

lemma pPart_eq {p : ℕ} (hp : p.Prime) {x y : ℚ} (h : IsPP p x y) : pPart p x = y :=
  isPP_unique hp (pPart_spec hp x) h

lemma cop_of_not_dvd_den {p : ℕ} {x : ℚ} (h : ¬ p ∣ x.den) : CoP p x :=
  ⟨x.den, h, x.num, Rat.mul_den_eq_num x⟩

lemma pPart_of_cop {p : ℕ} (hp : p.Prime) {x : ℚ} (h : CoP p x) : pPart p x = 0 :=
  pPart_eq hp ⟨le_refl _, one_pos, ⟨0, 0, by simp⟩, by simpa using h⟩

lemma pPart_add_int {p : ℕ} (hp : p.Prime) (x : ℚ) (n : ℤ) : pPart p (x + n) = pPart p x := by
  obtain ⟨h0, h1, h2, M, hM, m, hm⟩ := pPart_spec hp x
  refine pPart_eq hp ⟨h0, h1, h2, M, hM, m + n * M, ?_⟩
  push_cast
  linear_combination hm

lemma pPart_shift_self {p : ℕ} (hp : p.Prime) (x : ℚ) (l : ℕ) :
    pPart p (x + l / p) = Int.fract (pPart p x + l / p) := by
  obtain ⟨_, _, ⟨a, m, hm⟩, M, hM, m', hm'⟩ := pPart_spec hp x
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hw : (l : ℚ) / p * p = l := div_mul_cancel₀ _ hp0
  refine pPart_eq hp ⟨Int.fract_nonneg _, Int.fract_lt_one _,
    ⟨a + 1, m * p + l * (p : ℤ) ^ a - ⌊pPart p x + l / p⌋ * (p : ℤ) ^ (a + 1), ?_⟩,
    ⟨M, hM, m' + ⌊pPart p x + l / p⌋ * M, ?_⟩⟩
  · unfold Int.fract
    push_cast
    rw [pow_succ]
    linear_combination (p : ℚ) * hm + (p : ℚ) ^ a * hw
  · unfold Int.fract
    push_cast
    linear_combination hm'

lemma pPart_shift_other {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : q ≠ p) (x : ℚ) (l : ℕ) :
    pPart q (x + l / p) = pPart q x := by
  obtain ⟨h0, h1, h2, M, hM, m, hm⟩ := pPart_spec hq x
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hw : (l : ℚ) / p * p = l := div_mul_cancel₀ _ hp0
  refine pPart_eq hq ⟨h0, h1, h2, M * p, ?_, m * p + l * M, ?_⟩
  · intro hd
    rcases hq.dvd_mul.1 hd with h | h
    · exact hM h
    · exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 h)
  · push_cast
    linear_combination (p : ℚ) * hm + (M : ℚ) * hw

/-- The first `p`-adic digit of `x`, as an element of `ZMod p`. -/
noncomputable def digit (p : ℕ) (x : ℚ) : ZMod p := ((⌊(p : ℚ) * pPart p x⌋ : ℤ) : ZMod p)

lemma dig_of_cop {p : ℕ} (hp : p.Prime) {x : ℚ} (h : CoP p x) : digit p x = 0 := by
  simp [digit, pPart_of_cop hp h]

lemma dig_of_not_dvd {p : ℕ} (hp : p.Prime) {x : ℚ} (h : ¬ p ∣ x.den) : digit p x = 0 :=
  dig_of_cop hp (cop_of_not_dvd_den h)

lemma dig_add_int {p : ℕ} (hp : p.Prime) (x : ℚ) (n : ℤ) : digit p (x + n) = digit p x := by
  simp only [digit, pPart_add_int hp]

lemma dig_shift_other {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : q ≠ p) (x : ℚ) (l : ℕ) :
    digit q (x + l / p) = digit q x := by
  simp only [digit, pPart_shift_other hp hq hpq]

lemma dig_shift_self {p : ℕ} (hp : p.Prime) (x : ℚ) (l : ℕ) :
    digit p (x + l / p) = digit p x + l := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hw : (p : ℚ) * (l / p) = l := mul_div_cancel₀ _ hp0
  unfold digit
  rw [pPart_shift_self hp]
  unfold Int.fract
  have : (p : ℚ) * (pPart p x + l / p - ⌊pPart p x + l / p⌋) =
      (p : ℚ) * pPart p x + (((l : ℤ) - p * ⌊pPart p x + l / p⌋ : ℤ) : ℚ) := by
    push_cast
    linear_combination hw
  rw [this, Int.floor_add_intCast]
  push_cast
  rw [ZMod.natCast_self]
  ring

/-! ### Three phases -/

/-- sign attached to digit `v` at prime `p` -/
def sgnB (p v : ℕ) : ℤ :=
  if p = 2 then (if v = 0 then 1 else -1) else (if v < 3 then 1 else (-1) ^ (v + 1))

/-- phase attached to digit `v` at prime `p` -/
def phB (p v : ℕ) : ZMod 3 := if p = 2 then 0 else (if v < 3 then (v : ZMod 3) else 0)

/-- the three phase values `1, 1, -2` (as integers) -/
def T3 (c : ZMod 3) : ℤ := if c = 2 then -2 else 1

/-- the three phase values in `ZMod k` -/
def ttB (k : ℕ) (c : ZMod 3) : ZMod k := (T3 c : ZMod k)

lemma sgn_zero (p : ℕ) : sgnB p 0 = 1 := by simp [sgnB]

lemma ph_zero (p : ℕ) : phB p 0 = 0 := by simp [phB]

lemma T3_three : ∀ c : ZMod 3, T3 c + T3 (1 + c) + T3 (2 + c) = 0 := by decide

lemma tt_three (k : ℕ) (c : ZMod 3) : ttB k c + ttB k (1 + c) + ttB k (2 + c) = 0 := by
  unfold ttB
  rw [← Int.cast_add, ← Int.cast_add, T3_three c, Int.cast_zero]

lemma alt_tail {M : Type*} [AddCommGroup M] (t : M) (r : ℕ) :
    ∑ x ∈ range (2 * r), (-1 : ℤ) ^ x • t = 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih]
    rw [pow_succ, pow_mul]
    simp

/-- Lemma B: line sums of the three-phase array vanish. -/
lemma lemmaB (k : ℕ) {p : ℕ} (hp : p.Prime) (c : ZMod 3) :
    ∑ v ∈ range p, sgnB p v • ttB k (phB p v + c) = 0 := by
  rcases hp.eq_two_or_odd' with h2 | hodd
  · subst h2
    simp [sum_range_succ, sgnB, phB]
  · have hp2 : p ≠ 2 := by rintro rfl; exact (by decide : ¬ Odd 2) hodd
    obtain ⟨m, hm⟩ := hodd
    have hm1 : 1 ≤ m := by have := hp.two_le; omega
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    have hp3 : p = 3 + 2 * r := by omega
    rw [hp3, sum_range_add]
    rw [← hp3]
    have e0 : sgnB p 0 • ttB k (phB p 0 + c) = ttB k c := by simp [sgnB, phB, hp2]
    have e1 : sgnB p 1 • ttB k (phB p 1 + c) = ttB k (1 + c) := by simp [sgnB, phB, hp2]
    have e2 : sgnB p 2 • ttB k (phB p 2 + c) = ttB k (2 + c) := by
      simp only [sgnB, phB, if_neg hp2, if_pos (show 2 < 3 by norm_num), one_smul]
      norm_num
    have h1 : ∑ x ∈ range 3, sgnB p x • ttB k (phB p x + c) = 0 := by
      rw [sum_range_succ, sum_range_succ, sum_range_one, e0, e1, e2, tt_three]
    have h2 : ∑ x ∈ range (2 * r), sgnB p (3 + x) • ttB k (phB p (3 + x) + c) =
        ∑ x ∈ range (2 * r), (-1 : ℤ) ^ x • ttB k c := by
      refine sum_congr rfl fun x _ => ?_
      have hs : sgnB p (3 + x) = (-1) ^ x := by
        simp only [sgnB, if_neg hp2, if_neg (show ¬ 3 + x < 3 by omega)]
        rw [show 3 + x + 1 = x + 2 * 2 by ring, pow_add, pow_mul]
        norm_num
      have hph : phB p (3 + x) = 0 := by
        simp only [phB, if_neg hp2, if_neg (show ¬ 3 + x < 3 by omega)]
      rw [hs, hph, zero_add]
    rw [h1, h2, alt_tail, add_zero]

/-! ### The function `Fq` on `ℚ` -/

/-- three-phase value of `x` computed over a finite set `S` of primes -/
noncomputable def FSq (k : ℕ) (S : Finset ℕ) (x : ℚ) : ZMod k :=
  (∏ p ∈ S, sgnB p (digit p x).val) • ttB k (∑ p ∈ S, phB p (digit p x).val)

/-- the global three-phase function on `ℚ` -/
noncomputable def Fq (k : ℕ) (x : ℚ) : ZMod k := FSq k x.den.primeFactors x

lemma FS_union (k : ℕ) (S T : Finset ℕ) (x : ℚ) (h : ∀ p ∈ T, p ∉ S → digit p x = 0) :
    FSq k (S ∪ T) x = FSq k S x := by
  classical
  unfold FSq
  rw [← union_sdiff_self_eq_union, prod_union disjoint_sdiff, sum_union disjoint_sdiff]
  have h1 : ∏ p ∈ T \ S, sgnB p (digit p x).val = 1 := by
    refine prod_eq_one fun p hp => ?_
    rw [mem_sdiff] at hp
    rw [h p hp.1 hp.2, ZMod.val_zero, sgn_zero]
  have h2 : ∑ p ∈ T \ S, phB p (digit p x).val = 0 := by
    refine sum_eq_zero fun p hp => ?_
    rw [mem_sdiff] at hp
    rw [h p hp.1 hp.2, ZMod.val_zero, ph_zero]
  rw [h1, h2, mul_one, add_zero]

lemma FS_congr (k : ℕ) (S T : Finset ℕ) (x : ℚ) (h1 : ∀ p ∈ T, p ∉ S → digit p x = 0)
    (h2 : ∀ p ∈ S, p ∉ T → digit p x = 0) : FSq k S x = FSq k T x := by
  classical
  rw [← FS_union k S T x h1, union_comm, FS_union k T S x h2]

lemma FS_digits (k : ℕ) (S : Finset ℕ) {x x' : ℚ} (h : ∀ p ∈ S, digit p x = digit p x') :
    FSq k S x = FSq k S x' := by
  unfold FSq
  rw [prod_congr rfl fun p hp => by rw [h p hp], sum_congr rfl fun p hp => by rw [h p hp]]

lemma F_eq_FS (k : ℕ) (S : Finset ℕ) (x : ℚ) (hS : ∀ p ∈ S, p.Prime)
    (h : ∀ p ∈ x.den.primeFactors, p ∉ S → digit p x = 0) : Fq k x = FSq k S x := by
  refine FS_congr k _ _ x (fun p hp hp' => ?_) h
  refine dig_of_not_dvd (hS p hp) fun hd => hp' ?_
  exact Nat.mem_primeFactors.2 ⟨hS p hp, hd, x.den_nz⟩

lemma F_add_int (k : ℕ) (x : ℚ) (n : ℤ) : Fq k (x + n) = Fq k x := by
  have hS : ∀ p ∈ (x + n).den.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have e1 : Fq k x = FSq k (x + n).den.primeFactors x := by
    refine F_eq_FS k _ x hS fun p hp hp' => ?_
    have hpr := Nat.prime_of_mem_primeFactors hp
    rw [← dig_add_int hpr x n]
    refine dig_of_not_dvd hpr fun hd => hp' ?_
    exact Nat.mem_primeFactors.2 ⟨hpr, hd, (x + n).den_nz⟩
  rw [e1]
  exact FS_digits k _ fun p hp => dig_add_int (hS p hp) x n

lemma sum_range_zmod {M : Type*} [AddCommMonoid M] (p : ℕ) [NeZero p] (H : ZMod p → M) :
    ∑ l ∈ range p, H (l : ZMod p) = ∑ u : ZMod p, H u := by
  refine sum_bij' (fun l _ => (l : ZMod p)) (fun u _ => u.val) ?_ ?_ ?_ ?_ ?_
  · intros; exact mem_univ _
  · intro u _; exact mem_range.2 (ZMod.val_lt u)
  · intro l hl; exact ZMod.val_cast_of_lt (mem_range.1 hl)
  · intro u _; exact ZMod.natCast_zmod_val u
  · intros; rfl

lemma sum_shift_zmod {M : Type*} [AddCommMonoid M] (p : ℕ) [NeZero p] (G : ℕ → M) (D : ZMod p) :
    ∑ l ∈ range p, G (D + l).val = ∑ v ∈ range p, G v := by
  rw [sum_range_zmod p (fun u => G (D + u).val),
    Fintype.sum_equiv (Equiv.addLeft D) (fun u => G (D + u).val) (fun u => G u.val)
      (fun u => rfl), ← sum_range_zmod p (fun u => G u.val)]
  exact sum_congr rfl fun l hl => by rw [ZMod.val_cast_of_lt (mem_range.1 hl)]

/-- the coset condition for `Fq` -/
lemma F_coset (k : ℕ) {p : ℕ} (hp : p.Prime) (x : ℚ) :
    ∑ l ∈ range p, Fq k (x + l / p) = 0 := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  set S0 := x.den.primeFactors.erase p with hS0
  have hS : ∀ q ∈ insert p S0, q.Prime := by
    intro q hq
    rcases mem_insert.1 hq with rfl | hq
    · exact hp
    · exact Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq)
  have key : ∀ l : ℕ, Fq k (x + l / p) =
      (sgnB p (digit p x + l).val * ∏ q ∈ S0, sgnB q (digit q x).val) •
        ttB k (phB p (digit p x + l).val + ∑ q ∈ S0, phB q (digit q x).val) := by
    intro l
    rw [F_eq_FS k (insert p S0) _ hS]
    · unfold FSq
      rw [prod_insert (notMem_erase p _), sum_insert (notMem_erase p _), dig_shift_self hp]
      have hq : ∀ q ∈ S0, digit q (x + l / p) = digit q x := fun q hq =>
        dig_shift_other hp (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq))
          (ne_of_mem_erase hq) x l
      rw [prod_congr rfl fun q h => by rw [hq q h], sum_congr rfl fun q h => by rw [hq q h]]
    · intro q hq hq'
      have hqp : q ≠ p := fun h => hq' (h ▸ mem_insert_self _ _)
      have hqr := Nat.prime_of_mem_primeFactors hq
      rw [dig_shift_other hp hqr hqp]
      refine dig_of_not_dvd hqr fun hd => hq' (mem_insert_of_mem (mem_erase.2 ⟨hqp, ?_⟩))
      exact Nat.mem_primeFactors.2 ⟨hqr, hd, x.den_nz⟩
  simp_rw [key, mul_comm (sgnB p _), mul_smul]
  rw [← smul_sum, sum_shift_zmod p (fun v => sgnB p v • ttB k (phB p v + _)), lemmaB k hp, smul_zero]

lemma sgn_pm (p v : ℕ) : sgnB p v = 1 ∨ sgnB p v = -1 := by
  unfold sgnB
  split_ifs
  · left; rfl
  · right; rfl
  · left; rfl
  · exact neg_one_pow_eq_or ℤ (v + 1)

lemma tt_ne_zero {k : ℕ} (hk : 2 < k) (c : ZMod 3) : ttB k c ≠ 0 := by
  unfold ttB T3
  split_ifs
  · intro h
    have h' : ((2 : ℕ) : ZMod k) = 0 := by
      have := congrArg Neg.neg h
      push_cast at this ⊢
      simpa using this
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  · have : Fact (1 < k) := ⟨by omega⟩
    push_cast
    exact one_ne_zero

lemma FS_ne_zero {k : ℕ} (hk : 2 < k) (S : Finset ℕ) (x : ℚ) : FSq k S x ≠ 0 := by
  unfold FSq
  have : (∏ p ∈ S, sgnB p (digit p x).val) = 1 ∨ (∏ p ∈ S, sgnB p (digit p x).val) = -1 := by
    refine prod_induction _ (fun s => s = 1 ∨ s = -1) ?_ (Or.inl rfl) fun p _ => sgn_pm _ _
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  rcases this with h | h <;> rw [h]
  · rw [one_smul]; exact tt_ne_zero hk _
  · rw [neg_smul, one_smul, neg_ne_zero]; exact tt_ne_zero hk _

/-! ### Transfer to roots of unity in `ℂ` -/

open Complex

/-- the primitive `p`-th root `exp(2πi/p)` -/
noncomputable def omg (p : ℕ) : ℂ := exp (2 * Real.pi * I / p)

/-- the global coset condition -/
def CosetCond {A : Type} [AddCommGroup A] (g : ℂ → A) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ z ∈ S_mo_245346.rootsOfUnitySet, ∑ l ∈ range p, g (z * omg p ^ l) = 0

open Classical in
/-- an angle `angQ z ∈ ℚ` with `z = exp(2πi angQ)` -/
noncomputable def angQ (z : ℂ) : ℚ :=
  if h : ∃ x : ℚ, exp (2 * Real.pi * I * x) = z then Classical.choose h else 0

lemma θ_spec {z : ℂ} (h : ∃ x : ℚ, exp (2 * Real.pi * I * x) = z) :
    exp (2 * Real.pi * I * angQ z) = z := by
  rw [angQ, dif_pos h]
  exact Classical.choose_spec h

lemma root_exp {z : ℂ} (hz : z ∈ S_mo_245346.rootsOfUnitySet) :
    ∃ x : ℚ, exp (2 * Real.pi * I * x) = z := by
  obtain ⟨n, hn, hzn⟩ := hz
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i, -, hi⟩ := (Complex.isPrimitiveRoot_exp n hn.ne').eq_pow_of_pow_eq_one hzn
  refine ⟨(i : ℚ) / n, ?_⟩
  rw [← hi, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma exp_rat_eq {a b : ℚ} (h : exp (2 * Real.pi * I * a) = exp (2 * Real.pi * I * b)) :
    ∃ n : ℤ, a = b + n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  have : ((a : ℚ) : ℂ) = ((b + n : ℚ) : ℂ) := by
    push_cast
    apply mul_left_cancel₀ h2
    linear_combination hn
  exact_mod_cast this

/-- the global three-phase function on `ℂ` -/
noncomputable def fC (k : ℕ) (z : ℂ) : ZMod k := Fq k (angQ z)

lemma f_cond (k : ℕ) : CosetCond (fC k) := by
  intro p hp z hz
  have hx := θ_spec (root_exp hz)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have e : ∀ l : ℕ, fC k (z * omg p ^ l) = Fq k (angQ z + l / p) := by
    intro l
    have h1 : z * omg p ^ l = exp (2 * Real.pi * I * ((angQ z + l / p : ℚ) : ℂ)) := by
      conv_lhs => rw [← hx]
      rw [omg, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h2 := (θ_spec ⟨_, h1.symm⟩).trans h1
    obtain ⟨n, hn⟩ := exp_rat_eq h2
    rw [fC, hn, F_add_int]
  rw [sum_congr rfl fun l _ => e l]
  exact F_coset k hp _

lemma f_ne_zero {k : ℕ} (hk : 2 < k) (z : ℂ) : fC k z ≠ 0 := FS_ne_zero hk _ _

/-! ## Part 2: coset-condition functions on `μ_N` factor through `φ(N)` roots -/

lemma root_mul {x y : ℂ} (hx : x ∈ S_mo_245346.rootsOfUnitySet)
    (hy : y ∈ S_mo_245346.rootsOfUnitySet) : x * y ∈ S_mo_245346.rootsOfUnitySet := by
  obtain ⟨n, hn, hxn⟩ := hx
  obtain ⟨m, hm, hym⟩ := hy
  refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
  rw [mul_pow, pow_mul, hxn, one_pow, one_mul, mul_comm, pow_mul, hym, one_pow]

/-- `SNfam N`: there are `φ N` roots of unity `b i` such that every root `z` with `z ^ N = 1`
has integer coefficients `c` with `g z = ∑ c i • g (b i)` for every `g` satisfying the coset
condition (a constructive form of the Rédei–de Bruijn–Schoenberg theorem). -/
def SNfam (N : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (b : ι → ℂ), Fintype.card ι = N.totient ∧
    (∀ i, b i ∈ S_mo_245346.rootsOfUnitySet) ∧
    ∀ z : ℂ, z ^ N = 1 → ∃ c : ι → ℤ, ∀ (A : Type) [AddCommGroup A] (g : ℂ → A), CosetCond g →
      g z = ∑ i, c i • g (b i)

lemma SN_one : SNfam 1 := by
  refine ⟨Unit, inferInstance, fun _ => 1, by simp, fun _ => ⟨1, one_pos, one_pow 1⟩, ?_⟩
  intro z hz
  rw [pow_one] at hz
  subst hz
  exact ⟨fun _ => 1, fun A _ g _ => by simp⟩

lemma sum_range_pred {A : Type*} [AddCommMonoid A] {p : ℕ} (hp : 0 < p) (G : ℕ → A) :
    ∑ l ∈ range p, G l = ∑ l ∈ range (p - 1), G l + G (p - 1) := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  simp [sum_range_succ]

lemma SN_prime_pow {p : ℕ} (hp : p.Prime) (n : ℕ) : SNfam (p ^ (n + 1)) := by
  classical
  set q := p ^ (n + 1) with hq
  set P := p ^ n with hP
  have hq0 : q ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hPpos : 0 < P := pow_pos hp.pos n
  have hqP : q = P * p := pow_succ p n
  set ζ := exp (2 * Real.pi * I / q) with hζdef
  have hζ : IsPrimitiveRoot ζ q := Complex.isPrimitiveRoot_exp q hq0
  have hζP : ζ ^ P = omg p := by
    rw [hζdef, omg, ← Complex.exp_nat_mul]
    congr 1
    rw [hqP]
    push_cast
    have : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have : (P : ℂ) ≠ 0 := by exact_mod_cast hPpos.ne'
    field_simp
  have hroot : ∀ j : ℕ, ζ ^ j ∈ S_mo_245346.rootsOfUnitySet := fun j =>
    ⟨q, Nat.pos_of_ne_zero hq0, by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]⟩
  refine ⟨Fin (p - 1) × Fin P, inferInstance, fun i => ζ ^ (i.2.val + i.1.val * P), ?_,
    fun i => hroot _, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hq,
      Nat.totient_prime_pow_succ hp, mul_comm]
  · intro z hz
    have : NeZero q := ⟨hq0⟩
    obtain ⟨m, hm, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    have hmd : m % P + m / P * P = m := by rw [mul_comm]; exact Nat.mod_add_div m P
    have hL : m / P < p := by
      rw [Nat.div_lt_iff_lt_mul hPpos]
      rw [hqP] at hm
      linarith [mul_comm P p]
    by_cases hL' : m / P < p - 1
    · refine ⟨fun i => if i = (⟨m / P, hL'⟩, ⟨m % P, Nat.mod_lt _ hPpos⟩) then 1 else 0, ?_⟩
      intro A _ g _
      simp only [ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, if_true]
      rw [hmd]
    · have hLe : m / P = p - 1 := by omega
      refine ⟨fun i => if i.2 = ⟨m % P, Nat.mod_lt _ hPpos⟩ then -1 else 0, ?_⟩
      intro A _ g hg
      have hc := hg p hp (ζ ^ (m % P)) (hroot _)
      rw [sum_range_pred hp.pos] at hc
      have e : ∀ l : ℕ, ζ ^ (m % P) * omg p ^ l = ζ ^ (m % P + l * P) := by
        intro l
        rw [← hζP, ← pow_mul, ← pow_add, mul_comm P l]
      simp only [e] at hc
      rw [Fintype.sum_prod_type]
      simp only [ite_smul, neg_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, if_true,
        sum_neg_distrib]
      rw [Fin.sum_univ_eq_sum_range (fun l => g (ζ ^ (m % P + l * P))) (p - 1),
        eq_neg_iff_add_eq_zero, add_comm]
      rw [show m % P + (p - 1) * P = m by rw [← hLe, hmd]] at hc
      exact hc

lemma SN_mul {a b : ℕ} (ha : SNfam a) (hb : SNfam b) (hab : Nat.Coprime a b) (ha1 : 1 < a)
    (hb1 : 1 < b) : SNfam (a * b) := by
  obtain ⟨ι1, _, b1, hc1, hr1, h1⟩ := ha
  obtain ⟨ι2, _, b2, hc2, hr2, h2⟩ := hb
  refine ⟨ι1 × ι2, inferInstance, fun i => b1 i.1 * b2 i.2, ?_, fun i => root_mul (hr1 _) (hr2 _),
    ?_⟩
  · rw [Fintype.card_prod, hc1, hc2, Nat.totient_mul hab]
  · intro z hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow (by positivity)] at hz
      exact zero_ne_one hz
    have hbez := Nat.gcd_eq_gcd_ab a b
    rw [hab.gcd_eq_one] at hbez
    set s := Nat.gcdA a b
    set t := Nat.gcdB a b
    have hzeq : z = (z ^ b) ^ t * (z ^ a) ^ s := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hz0,
        show (b : ℤ) * t + a * s = 1 by push_cast at hbez; linarith, zpow_one]
    have hza : ((z ^ b) ^ t) ^ a = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← pow_mul, mul_comm b a,
        hz, one_zpow]
    have hzb : ((z ^ a) ^ s) ^ b = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← pow_mul, hz, one_zpow]
    have hzbr : (z ^ a) ^ s ∈ S_mo_245346.rootsOfUnitySet := ⟨b, by omega, hzb⟩
    obtain ⟨c1, hc1'⟩ := h1 _ hza
    obtain ⟨c2, hc2'⟩ := h2 _ hzb
    refine ⟨fun i => c1 i.1 * c2 i.2, ?_⟩
    intro A _ g hg
    set za := (z ^ b) ^ t
    set zb := (z ^ a) ^ s
    have cond1 : CosetCond (fun x => g (x * zb)) := by
      intro p hp w hw
      refine Eq.trans (sum_congr rfl fun l _ => ?_) (hg p hp _ (root_mul hw hzbr))
      simp only
      rw [mul_right_comm]
    have cond2 : ∀ i, CosetCond (fun y => g (b1 i * y)) := by
      intro i p hp w hw
      refine Eq.trans (sum_congr rfl fun l _ => ?_) (hg p hp _ (root_mul (hr1 i) hw))
      simp only
      rw [mul_assoc]
    calc g z = g (za * zb) := congrArg g hzeq
      _ = ∑ i, c1 i • g (b1 i * zb) := hc1' A _ cond1
      _ = ∑ i, c1 i • ∑ j, c2 j • g (b1 i * b2 j) :=
          sum_congr rfl fun i _ => by rw [hc2' A _ (cond2 i)]
      _ = ∑ x : ι1 × ι2, (c1 x.1 * c2 x.2) • g (b1 x.1 * b2 x.2) := by
          rw [Fintype.sum_prod_type]
          simp_rw [smul_sum, mul_smul]

lemma SN_all : ∀ N : ℕ, 0 < N → SNfam N := by
  intro N
  induction N using Nat.recOnPrimeCoprime with
  | zero => intro h; omega
  | prime_pow p n hp =>
    intro _
    cases n with
    | zero => simpa using SN_one
    | succ n => exact SN_prime_pow hp n
  | coprime a b ha hb hab iha ihb =>
    intro _
    exact SN_mul (iha (by omega)) (ihb (by omega)) hab ha hb

/-! ## Part 3: linear independence, the kernel lemma, and the homomorphism -/

lemma cond_id : CosetCond (fun z : ℂ => z) := by
  intro p hp z _
  rw [← mul_sum]
  have := (Complex.isPrimitiveRoot_exp p hp.ne_zero).geom_sum_eq_zero hp.one_lt
  rw [omg, this, mul_zero]

lemma indep {N : ℕ} (hN : 0 < N) {ι : Type} [Fintype ι] (b : ι → ℂ)
    (hcard : Fintype.card ι = N.totient)
    (hspan : ∀ z : ℂ, z ^ N = 1 → z ∈ Submodule.span ℚ (Set.range b)) :
    LinearIndependent ℚ b := by
  rw [linearIndependent_iff_card_eq_finrank_span]
  set ζ := exp (2 * Real.pi * I / N)
  have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN.ne'
  have hmin : (minpoly ℚ ζ).natDegree = N.totient := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ hN, Polynomial.natDegree_cyclotomic]
  have hli := linearIndependent_pow (K := ℚ) ζ
  have h1 := finrank_span_eq_card hli
  rw [Fintype.card_fin] at h1
  have hle : Submodule.span ℚ (Set.range fun i : Fin (minpoly ℚ ζ).natDegree => ζ ^ (i : ℕ)) ≤
      Submodule.span ℚ (Set.range b) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact hspan _ (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
  have : Module.Finite ℚ (Submodule.span ℚ (Set.range b)) :=
    Module.Finite.span_of_finite ℚ (Set.finite_range b)
  have h2 := Submodule.finrank_mono hle
  have h3 := finrank_range_le_card (R := ℚ) b
  unfold Set.finrank at h3 ⊢
  omega

/-- the kernel lemma: every integer relation among roots of unity is killed by `fC k` -/
lemma kernel (k : ℕ) (a : S_mo_245346.rootsOfUnitySet →₀ ℤ)
    (ha : (a.sum fun z n => n • (z : ℂ)) = 0) : (a.sum fun z n => n • fC k z) = 0 := by
  classical
  have hord : ∀ z : S_mo_245346.rootsOfUnitySet, ∃ n, 0 < n ∧ (z : ℂ) ^ n = 1 := fun z => z.2
  choose ord hpos hpow using hord
  set N := ∏ z ∈ a.support, ord z
  have hN : 0 < N := prod_pos fun z _ => hpos z
  have hzN : ∀ z ∈ a.support, (z : ℂ) ^ N = 1 := by
    intro z hz
    obtain ⟨d, hd⟩ := dvd_prod_of_mem ord hz
    have hd' : N = ord z * d := hd
    rw [hd', pow_mul, hpow, one_pow]
  obtain ⟨ι, _, b, hcard, -, hS⟩ := SN_all N hN
  have hS' : ∀ z : S_mo_245346.rootsOfUnitySet, ∃ c : ι → ℤ, (z : ℂ) ^ N = 1 →
      ∀ (A : Type) [AddCommGroup A] (g : ℂ → A), CosetCond g → g z = ∑ i, c i • g (b i) := by
    intro z
    by_cases h : (z : ℂ) ^ N = 1
    · obtain ⟨c, hc⟩ := hS z h
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose C hC using hS'
  have hid : ∀ z ∈ a.support, (z : ℂ) = ∑ i, C z i • b i := fun z hz =>
    hC z (hzN z hz) ℂ (fun w => w) cond_id
  have hf : ∀ z ∈ a.support, fC k z = ∑ i, C z i • fC k (b i) := fun z hz =>
    hC z (hzN z hz) (ZMod k) (fC k) (f_cond k)
  have hli : LinearIndependent ℚ b := by
    refine indep hN b hcard fun z hz => ?_
    obtain ⟨c, hc⟩ := hS z hz
    rw [hc ℂ (fun w => w) cond_id]
    exact Submodule.sum_mem _ fun i _ => zsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _
  have hcoef : ∀ i, ∑ z ∈ a.support, a z * C z i = 0 := by
    have h0 : ∑ i, ((∑ z ∈ a.support, a z * C z i : ℤ) : ℚ) • b i = 0 := by
      simp_rw [Int.cast_smul_eq_zsmul, sum_smul, mul_smul]
      rw [sum_comm]
      simp_rw [← smul_sum]
      rw [← ha, Finsupp.sum]
      exact sum_congr rfl fun z hz => by rw [← hid z hz]
    intro i
    have := Fintype.linearIndependent_iff.1 hli _ h0 i
    exact_mod_cast this
  rw [Finsupp.sum, sum_congr rfl fun z hz => by rw [hf z hz]]
  simp_rw [smul_sum, ← mul_smul]
  rw [sum_comm]
  simp_rw [← sum_smul]
  exact sum_eq_zero fun i _ => by rw [hcoef i, zero_smul]

theorem main' : ∀ k : ℕ, 2 < k →
    ∃ φ : S_mo_245346.rootModule →+ ZMod k,
      ∀ z : ℂ, (hz : z ∈ S_mo_245346.rootsOfUnitySet) →
        φ ⟨z, AddSubgroup.subset_closure hz⟩ ≠ 0 := by
  intro k hk
  classical
  set E := Finsupp.linearCombination ℤ (fun z : S_mo_245346.rootsOfUnitySet => (z : ℂ))
  set Fh := Finsupp.linearCombination ℤ (fun z : S_mo_245346.rootsOfUnitySet => fC k z)
  have hker : ∀ a, E a = 0 → Fh a = 0 := by
    intro a ha
    rw [Finsupp.linearCombination_apply] at ha ⊢
    exact kernel k a ha
  have hrange : ∀ x ∈ S_mo_245346.rootModule, ∃ a, E a = x := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem z hz => exact ⟨Finsupp.single ⟨z, hz⟩ 1, by simp [E]⟩
    | zero => exact ⟨0, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb]⟩
    | neg x _ hx =>
      obtain ⟨a, ha⟩ := hx
      exact ⟨-a, by rw [map_neg, ha]⟩
  choose pre hpre using hrange
  let φ : S_mo_245346.rootModule →+ ZMod k :=
    AddMonoidHom.mk' (fun x => Fh (pre x.1 x.2)) (by
      intro x y
      have h := hker (pre _ (x + y).2 - pre _ x.2 - pre _ y.2)
        (by rw [map_sub, map_sub, hpre, hpre, hpre, AddSubgroup.coe_add]; abel)
      rw [map_sub, map_sub, sub_sub, sub_eq_zero] at h
      exact h)
  refine ⟨φ, fun z hz => ?_⟩
  have hz' : z ∈ S_mo_245346.rootModule := AddSubgroup.subset_closure hz
  have h := hker (pre z hz' - Finsupp.single ⟨z, hz⟩ 1)
    (by rw [map_sub, hpre]; simp [E])
  rw [map_sub, sub_eq_zero] at h
  show Fh (pre z _) ≠ 0
  rw [h]
  simpa [Fh] using f_ne_zero hk z

end OMA.MO245346

theorem OMA.solution : type_of% @OMA.S_mo_245346.main :=
  OMA.MO245346.main'
