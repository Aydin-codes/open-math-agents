import FormalConjectures.Arxiv.«1609.08688».sIncreasingrTuples
import Mathlib

-- ===== Basic =====

/-!
# Shared interface for the two-increasing-triples bound

Paper: 'Two-increasing sequences of triples in an a×b×c box have length at most √(abc)'.
Section numbers below refer to that paper.

* A *chronology* is `Fin N` with its usual order.
* A *forward order* is a transitive relation contained in `<`.
* `E R p` is the entropy minimum over durations that sum to at most one on every `R`-chain (§2).
* `CommonMinIneq` is statement (3) of the paper (Proposition 3, §3): the single interface between the
  grid/pooling pieces (M2–M4) and the entropy pieces (M1, M5, M6).
-/

open Finset
open scoped Classical

noncomputable section

namespace LohBlueprint

variable {N : ℕ}

/-- A forward order on the chronology `Fin N`: a transitive relation contained in `<`. -/
structure FwdOrder (N : ℕ) where
  rel : Fin N → Fin N → Prop
  fwd : ∀ i j, rel i j → i < j
  trans : ∀ i j k, rel i j → rel j k → rel i k

/-- The complement of a forward relation: the forward pairs outside it. -/
def compl (R : Fin N → Fin N → Prop) : Fin N → Fin N → Prop := fun i j => i < j ∧ ¬ R i j

/-- The complement of `Q` is transitive (so it is again a forward order). -/
def HasOrderCompl (Q : FwdOrder N) : Prop :=
  ∀ i j k, compl Q.rel i j → compl Q.rel j k → compl Q.rel i k

/-- The complement as a forward order. -/
def complOrder (Q : FwdOrder N) (h : HasOrderCompl Q) : FwdOrder N where
  rel := compl Q.rel
  fwd := fun _ _ hij => hij.1
  trans := h

/-- `s` is a chain of `R`: any two of its members, in chronological order, are related. -/
def IsQChain (R : Fin N → Fin N → Prop) (s : Finset (Fin N)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → R i j

/-- Masses on the chronology. -/
abbrev Mass (N : ℕ) := Fin N → ℝ

/-- Total mass `P`. -/
def total (p : Mass N) : ℝ := ∑ i, p i

/-- Unnormalised Shannon entropy `H(p) = P log P − Σ p log p` (natural log; `Real.log 0 = 0`). -/
def H (p : Mass N) : ℝ := total p * Real.log (total p) - ∑ i, p i * Real.log (p i)

/-- Feasible durations for `R` with respect to the masses `p`: nonnegative, positive on the support
of `p`, and of total at most one on every `R`-chain (§2). -/
def Feasible (R : Fin N → Fin N → Prop) (p : Mass N) (d : Fin N → ℝ) : Prop :=
  (∀ i, 0 ≤ d i) ∧ (∀ i, 0 < p i → 0 < d i) ∧ ∀ s, IsQChain R s → ∑ i ∈ s, d i ≤ 1

/-- The objective `−Σ p_i log d_i`. -/
def obj (p : Mass N) (d : Fin N → ℝ) : ℝ := ∑ i, -(p i * Real.log (d i))

/-- `E_R(p)`: the minimum of the objective over feasible durations (§2). -/
def E (R : Fin N → Fin N → Prop) (p : Mass N) : ℝ := sInf (obj p '' {d | Feasible R p d})

/-- `d` attains `E_R(p)`. -/
def IsOptimizer (R : Fin N → Fin N → Prop) (p : Mass N) (d : Fin N → ℝ) : Prop :=
  Feasible R p d ∧ obj p d = E R p

/-- `i` is in the support and minimal there in both `A` and `B`. -/
def IsCommonMin (A B : Fin N → Fin N → Prop) (p : Mass N) (i : Fin N) : Prop :=
  0 < p i ∧ ∀ j, 0 < p j → ¬ A j i ∧ ¬ B j i

/-- The two orders are disjoint. -/
def Disjoint2 (A B : FwdOrder N) : Prop := ∀ i j, ¬ (A.rel i j ∧ B.rel i j)

/-- **Statement (3)** (Proposition 3): the common-minimum inequality. This is the interface:
pieces M2–M4 prove it, pieces M1, M5, M6 use it. -/
def CommonMinIneq (N : ℕ) : Prop :=
  ∀ (A B : FwdOrder N), Disjoint2 A B → HasOrderCompl A → HasOrderCompl B →
  ∀ (p : Mass N) (u v : Fin N → ℝ), (∀ i, 0 ≤ p i) → 0 < total p →
    IsOptimizer A.rel p u → IsOptimizer B.rel p v →
    ∑ i ∈ univ.filter (fun i => IsCommonMin A.rel B.rel p i), p i / (u i * v i) ≤ total p

/-- **Named hypothesis (CKLMS 1990).** Entropy splitting for a forward order and its complement
(Lemma 2, equation (2)): `E_Q(p) + E_{Q̄}(p) = H(p)`. Csiszár–Körner–Lovász–Marton–Simonyi,
*Combinatorica* 10 (1990) 27–40, applied to comparability graphs. Piece M1 proves it; the first,
conditional version of the main theorem takes it as a hypothesis. -/
def CKLMS (N : ℕ) : Prop :=
  ∀ (Q : FwdOrder N), HasOrderCompl Q → ∀ p : Mass N, (∀ i, 0 ≤ p i) →
    E Q.rel p + E (compl Q.rel) p = H p

/-! ## Triples -/

/-- A list of triples, indexed by the chronology. -/
abbrev Seq3 (N : ℕ) := Fin N → ℕ × ℕ × ℕ

/-- Coordinates. -/
def cx (t : ℕ × ℕ × ℕ) : ℕ := t.1
def cy (t : ℕ × ℕ × ℕ) : ℕ := t.2.1
def cz (t : ℕ × ℕ × ℕ) : ℕ := t.2.2

/-- 2-increasing: every later triple is strictly larger in at least two coordinates. -/
def TwoInc (S : Seq3 N) : Prop :=
  ∀ i j, i < j →
    (cx (S i) < cx (S j) ∧ cy (S i) < cy (S j)) ∨
    (cx (S i) < cx (S j) ∧ cz (S i) < cz (S j)) ∨
    (cy (S i) < cy (S j) ∧ cz (S i) < cz (S j))

/-- The order `A`: `i ≺ j` iff `i < j` and `x_j ≤ x_i` (§6). -/
def ordA (S : Seq3 N) : FwdOrder N where
  rel i j := i < j ∧ cx (S j) ≤ cx (S i)
  fwd := fun _ _ h => h.1
  trans := fun _ _ _ h1 h2 => ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

/-- The order `B`: `i ≺ j` iff `i < j` and `y_j ≤ y_i` (§6). -/
def ordB (S : Seq3 N) : FwdOrder N where
  rel i j := i < j ∧ cy (S j) ≤ cy (S i)
  fwd := fun _ _ h => h.1
  trans := fun _ _ _ h1 h2 => ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

/-- Entropy of the pushforward of `p` along `f` (a coordinate). -/
def margH (p : Mass N) (f : Fin N → ℕ) : ℝ :=
  -∑ v ∈ univ.image f,
    (∑ i ∈ univ.filter (fun i => f i = v), p i) * Real.log (∑ i ∈ univ.filter (fun i => f i = v), p i)

/-- Number of values a coordinate takes. -/
def nvals (f : Fin N → ℕ) : ℕ := (univ.image f).card

end LohBlueprint

-- ===== Q412 =====

/-!
# Q4.12 of Tidor–Wang–Yang from the entropy inequality (paper §7, Corollary 7)

Proved here, with no `sorry`:
* `margH_le_log_nvals`: the entropy of a coordinate is at most the log of the number of values it takes.
  This is the M6 lemma `margH_le_log`. The proof uses only `log y ≥ 1 − 1/y` (Gibbs), not Jensen.
* `q412_of_entropy`: if `2H(p) ≤ H(X)+H(Y)+H(Z)` holds for every law `p` on a list `S`, then
  `Σ_z a_z² ≤ (#x-values)·(#y-values)`, where `a_z` is the number of triples in the `z`-layer.
* `q412_cube_of_entropy`: in `[1,n]³` this gives `Σ_z a_z² ≤ n²`, Question 4.12 of TWY (arXiv 1608.04153).

The hypothesis is exactly the conclusion of `entropy_ineq` (M6) for the list `S`, so this module needs
nothing else from the blueprint.
-/

open Finset
open scoped Classical

noncomputable section

namespace LohBlueprint

variable {N : ℕ}

/-- Pointwise Gibbs bound: `−q log q − q log m ≤ 1/m − q` for `q ≥ 0`, `m > 0`. -/
lemma neg_mul_log_le (q m : ℝ) (hq : 0 ≤ q) (hm : 0 < m) :
    -(q * Real.log q) - q * Real.log m ≤ 1 / m - q := by
  rcases hq.eq_or_lt with h | h
  · subst h
    have : (0 : ℝ) ≤ 1 / m := by positivity
    simpa using this
  · have h1 := Real.one_sub_inv_le_log_of_pos (mul_pos h hm)
    rw [Real.log_mul h.ne' hm.ne'] at h1
    have h2 : q * (1 - (q * m)⁻¹) ≤ q * (Real.log q + Real.log m) :=
      mul_le_mul_of_nonneg_left h1 h.le
    have h3 : q * (1 - (q * m)⁻¹) = q - 1 / m := by
      rw [mul_sub, mul_one, mul_inv, ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul, one_div]
    rw [h3, mul_add] at h2
    linarith

/-- Entropy of a probability vector on a finite set is at most the log of its size. -/
lemma ent_le_log_card (T : Finset ℕ) (q : ℕ → ℝ) (hq : ∀ v ∈ T, 0 ≤ q v)
    (h1 : ∑ v ∈ T, q v = 1) :
    -∑ v ∈ T, q v * Real.log (q v) ≤ Real.log T.card := by
  have hne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at h1
  have hT : (0 : ℝ) < T.card := by exact_mod_cast hne.card_pos
  have key : ∑ v ∈ T, (-(q v * Real.log (q v)) - q v * Real.log T.card) ≤
      ∑ v ∈ T, (1 / (T.card : ℝ) - q v) :=
    Finset.sum_le_sum fun v hv => neg_mul_log_le (q v) _ (hq v hv) hT
  have e1 : ∑ v ∈ T, (-(q v * Real.log (q v)) - q v * Real.log T.card) =
      -∑ v ∈ T, q v * Real.log (q v) - Real.log T.card := by
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, h1, one_mul]
  have e2 : ∑ v ∈ T, (1 / (T.card : ℝ) - q v) = 1 - 1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, h1, mul_one_div_cancel hT.ne']
  rw [e1, e2] at key
  linarith

/-- **M6 `margH_le_log`, proved.** `H(f) ≤ log(number of values of f)` for a probability law. -/
theorem margH_le_log_nvals (p : Mass N) (hp : ∀ i, 0 ≤ p i) (h1 : total p = 1) (f : Fin N → ℕ) :
    margH p f ≤ Real.log (nvals f) := by
  unfold margH nvals
  refine ent_le_log_card _ (fun v => ∑ i ∈ univ.filter (fun i => f i = v), p i) ?_ ?_
  · intro v _
    exact Finset.sum_nonneg fun i _ => hp i
  · rw [← h1, total]
    exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem f (Finset.mem_univ i)) p

/-- Number of triples in the `z`-layer, `a_z`. -/
def layer (S : Seq3 N) (z : ℕ) : ℕ := (univ.filter (fun i => cz (S i) = z)).card

lemma layer_pos (S : Seq3 N) {z : ℕ} (hz : z ∈ univ.image (fun i => cz (S i))) : 0 < layer S z := by
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hz
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- A sum over triples of a function of the layer is a sum over layers weighted by `a_z`. -/
lemma sum_by_layer (S : Seq3 N) (F : ℕ → ℝ) :
    ∑ i, F (cz (S i)) = ∑ z ∈ univ.image (fun i => cz (S i)), (layer S z : ℝ) * F z :=
  (Finset.sum_comp F (fun i => cz (S i))).trans
    (Finset.sum_congr rfl fun z _ => by rw [nsmul_eq_mul]; rfl)

/-- **Q4.12 in box form, from the entropy inequality** (paper §7, Corollary 7).
Informal: with `W = Σ a_z²`, the law `p_i = a_{z_i}/W` has `P(Z = z) = a_z²/W` and `2H(p) − H(Z) = log W`.
So the hypothesis gives `log W ≤ H(X) + H(Y) ≤ log(#x) + log(#y)`. -/
theorem q412_of_entropy (S : Seq3 N)
    (hent : ∀ p : Mass N, (∀ i, 0 ≤ p i) → total p = 1 →
      2 * H p ≤ margH p (fun i => cx (S i)) + margH p (fun i => cy (S i)) +
        margH p (fun i => cz (S i))) :
    ∑ z ∈ univ.image (fun i => cz (S i)), layer S z ^ 2 ≤
      nvals (fun i => cx (S i)) * nvals (fun i => cy (S i)) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp
  have i0 : Fin N := ⟨0, hN⟩
  set Z := univ.image (fun i => cz (S i)) with hZ
  set W : ℕ := ∑ z ∈ Z, layer S z ^ 2 with hW
  have hWpos : 0 < W := by
    have hz : cz (S i0) ∈ Z := Finset.mem_image_of_mem _ (Finset.mem_univ i0)
    exact lt_of_lt_of_le (pow_pos (layer_pos S hz) 2)
      (Finset.single_le_sum (f := fun z => layer S z ^ 2) (fun z _ => Nat.zero_le _) hz)
  have hWr : (0 : ℝ) < W := by exact_mod_cast hWpos
  have hWcast : (W : ℝ) = ∑ z ∈ Z, (layer S z : ℝ) ^ 2 := by
    simp only [hW, Nat.cast_sum, Nat.cast_pow]
  set p : Mass N := fun i => (layer S (cz (S i)) : ℝ) / W with hp
  have hp0 : ∀ i, 0 ≤ p i := fun i => div_nonneg (Nat.cast_nonneg _) hWr.le
  have htot : total p = 1 := by
    unfold total
    calc ∑ i, p i = ∑ i, (fun z => (layer S z : ℝ) / W) (cz (S i)) := rfl
      _ = ∑ z ∈ Z, (layer S z : ℝ) * ((layer S z : ℝ) / W) := sum_by_layer S (fun z => (layer S z : ℝ) / W)
      _ = (∑ z ∈ Z, (layer S z : ℝ) ^ 2) / W := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun z _ => by ring
      _ = 1 := by rw [← hWcast]; exact div_self hWr.ne'
  have hH : H p = -∑ z ∈ Z,
      (layer S z : ℝ) * (((layer S z : ℝ) / W) * Real.log ((layer S z : ℝ) / W)) := by
    unfold H
    rw [htot, Real.log_one, mul_zero, zero_sub]
    congr 1
    exact sum_by_layer S (fun z => ((layer S z : ℝ) / W) * Real.log ((layer S z : ℝ) / W))
  have hmass : ∀ z, ∑ i ∈ univ.filter (fun i => cz (S i) = z), p i =
      (layer S z : ℝ) * ((layer S z : ℝ) / W) := by
    intro z
    rw [Finset.sum_congr rfl (g := fun _ => (layer S z : ℝ) / W) (fun i hi => by
      show (layer S (cz (S i)) : ℝ) / W = (layer S z : ℝ) / W
      rw [(Finset.mem_filter.mp hi).2])]
    rw [Finset.sum_const, nsmul_eq_mul]
    rfl
  have hHZ : margH p (fun i => cz (S i)) = -∑ z ∈ Z,
      ((layer S z : ℝ) * ((layer S z : ℝ) / W)) *
        Real.log ((layer S z : ℝ) * ((layer S z : ℝ) / W)) := by
    simp only [margH]
    congr 1
    exact Finset.sum_congr rfl fun z _ => by rw [hmass z]
  have hterm : ∀ z ∈ Z,
      ((layer S z : ℝ) * ((layer S z : ℝ) / W)) *
          Real.log ((layer S z : ℝ) * ((layer S z : ℝ) / W)) -
        2 * ((layer S z : ℝ) * (((layer S z : ℝ) / W) * Real.log ((layer S z : ℝ) / W))) =
      (layer S z : ℝ) ^ 2 / W * Real.log W := by
    intro z hz
    have ha : (0 : ℝ) < layer S z := by exact_mod_cast layer_pos S hz
    rw [Real.log_mul ha.ne' (div_pos ha hWr).ne', Real.log_div ha.ne' hWr.ne']
    field_simp
    ring
  have hkey : 2 * H p - margH p (fun i => cz (S i)) = Real.log W := by
    rw [hH, hHZ, show ∀ x y : ℝ, 2 * -x - -y = y - 2 * x from fun x y => by ring, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.sum_div,
      ← hWcast, div_self hWr.ne', one_mul]
  have hent' := hent p hp0 htot
  have hx := margH_le_log_nvals p hp0 htot (fun i => cx (S i))
  have hy := margH_le_log_nvals p hp0 htot (fun i => cy (S i))
  have hnx : 0 < nvals (fun i => cx (S i)) := by
    unfold nvals
    exact Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i0)⟩
  have hny : 0 < nvals (fun i => cy (S i)) := by
    unfold nvals
    exact Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i0)⟩
  have hnxr : (0 : ℝ) < nvals (fun i => cx (S i)) := by exact_mod_cast hnx
  have hnyr : (0 : ℝ) < nvals (fun i => cy (S i)) := by exact_mod_cast hny
  have hlog : Real.log W ≤
      Real.log ((nvals (fun i => cx (S i)) : ℝ) * (nvals (fun i => cy (S i)) : ℝ)) := by
    rw [Real.log_mul hnxr.ne' hnyr.ne']
    linarith
  have hle := (Real.log_le_log_iff hWr (mul_pos hnxr hnyr)).mp hlog
  exact_mod_cast hle

/-- A coordinate with values in `[1, n]` takes at most `n` values. -/
lemma nvals_le (f : Fin N → ℕ) (n : ℕ) (hf : ∀ i, f i ∈ Finset.Icc 1 n) : nvals f ≤ n := by
  unfold nvals
  calc (univ.image f).card ≤ (Finset.Icc 1 n).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ => hf i)
    _ = n := by simp

/-- **TWY Question 4.12** (cube form) from the entropy inequality: `Σ_z a_z² ≤ n²` in `[1,n]³`. -/
theorem q412_cube_of_entropy (n : ℕ) (S : Seq3 N)
    (hent : ∀ p : Mass N, (∀ i, 0 ≤ p i) → total p = 1 →
      2 * H p ≤ margH p (fun i => cx (S i)) + margH p (fun i => cy (S i)) +
        margH p (fun i => cz (S i)))
    (hx : ∀ i, cx (S i) ∈ Finset.Icc 1 n) (hy : ∀ i, cy (S i) ∈ Finset.Icc 1 n) :
    ∑ z ∈ univ.image (fun i => cz (S i)), layer S z ^ 2 ≤ n ^ 2 := by
  refine le_trans (q412_of_entropy S hent) ?_
  rw [sq]
  exact Nat.mul_le_mul (nvals_le _ n hx) (nvals_le _ n hy)

end LohBlueprint

-- ===== M1Duality =====

/-!
# M1. Entropy duality for an order and its complement (paper §2, Lemma 2)

Target: `cklms : CKLMS N`. Known result (CKLMS 1990); estimated 1,500–3,000 lines in total.
The pieces below are each well under 800 lines.
-/

open Finset
open scoped Classical

noncomputable section

namespace LohBlueprint

variable {N : ℕ}

/-- A feasible vector exists (all durations `1/N` when `N > 0`).
Informal: a chain has at most `N` members, so the constant `1/N` sums to at most one on every chain. -/
theorem feasible_nonempty (R : Fin N → Fin N → Prop) (p : Mass N) : ∃ d, Feasible R p d := by
  refine ⟨fun _ => 1 / (N : ℝ), ?_⟩
  unfold Feasible
  refine ⟨fun _ => ?_, fun i _ => ?_, fun s _ => ?_⟩
  · show (0 : ℝ) ≤ 1 / N
    positivity
  · have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (fun h => by subst h; exact i.elim0)
    show (0 : ℝ) < 1 / N
    positivity
  · rw [Finset.sum_const, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simp
    · have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      have hs : (s.card : ℝ) ≤ N := by exact_mod_cast (Finset.card_le_univ s).trans_eq (Fintype.card_fin N)
      rw [mul_one_div]
      exact (div_le_one hNr).mpr hs

/-- Feasible durations are at most one (singletons are chains), so every objective term is ≥ 0. -/
theorem obj_nonneg (R : Fin N → Fin N → Prop) (p : Mass N) (hp : ∀ i, 0 ≤ p i) (d : Fin N → ℝ)
    (hd : Feasible R p d) : 0 ≤ obj p d := by
  obtain ⟨h0, -, hch⟩ := hd
  unfold obj
  refine Finset.sum_nonneg fun i _ => ?_
  have hd1 : d i ≤ 1 := by
    have h := hch {i} (by
      intro a ha b hb hab
      rw [Finset.mem_singleton] at ha hb
      subst ha
      subst hb
      exact absurd hab (lt_irrefl _))
    simpa using h
  have hlog : Real.log (d i) ≤ 0 := Real.log_nonpos (h0 i) hd1
  nlinarith [hp i, hlog, mul_nonneg (hp i) (neg_nonneg.mpr hlog)]

/-- `E` is a lower bound of every feasible objective value.
Informal: `sInf` of a set bounded below by `0` (`obj_nonneg`). -/
theorem E_le_obj (R : Fin N → Fin N → Prop) (p : Mass N) (hp : ∀ i, 0 ≤ p i) (d : Fin N → ℝ)
    (hd : Feasible R p d) : E R p ≤ obj p d := by
  unfold E
  refine csInf_le ⟨0, ?_⟩ (Set.mem_image_of_mem (obj p) hd)
  rintro _ ⟨d', hd', rfl⟩
  exact obj_nonneg R p hp d' hd'

/-- **Existence of an optimiser** (§2, Appendix A.1).
Informal: restrict to objective ≤ (value at the constant `1/N`) + 1. On the support each
`d_i ≥ exp(−M/c)` with `c = min p_i`, so the candidates lie in a compact box bounded away from 0 where the
objective is continuous; take a minimiser. Off the support set `d_i = 0`. -/
theorem exists_optimizer (R : Fin N → Fin N → Prop) (p : Mass N) (hp : ∀ i, 0 ≤ p i) :
    ∃ d, IsOptimizer R p d := by
  obtain ⟨d0, hd0⟩ := feasible_nonempty R p
  -- feasible durations are at most one (singletons are chains)
  have hle1 : ∀ d, Feasible R p d → ∀ i, d i ≤ 1 := fun d hd i => by
    have h := hd.2.2 {i} (by
      intro a ha b hb hab
      rw [Finset.mem_singleton] at ha hb
      rw [ha, hb] at hab
      exact absurd hab (lt_irrefl _))
    rwa [Finset.sum_singleton] at h
  -- it suffices to find a feasible `d` whose objective is below every feasible objective
  suffices h : ∃ d, Feasible R p d ∧ ∀ d', Feasible R p d' → obj p d ≤ obj p d' by
    obtain ⟨d, hd, hmin⟩ := h
    refine ⟨d, hd, le_antisymm ?_ (E_le_obj R p hp d hd)⟩
    unfold E
    exact le_csInf ⟨obj p d0, Set.mem_image_of_mem _ hd0⟩ (by
      rintro _ ⟨d', hd', rfl⟩
      exact hmin d' hd')
  rcases (univ.filter (fun i => 0 < p i)).eq_empty_or_nonempty with hT | hT
  · -- all masses zero: every objective is zero
    have hz : ∀ i, p i = 0 := fun i => by
      by_contra h
      have hi : i ∈ univ.filter (fun i => 0 < p i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_le_of_ne (hp i) (Ne.symm h)⟩
      rw [hT] at hi
      simp at hi
    have h0 : ∀ d, obj p d = 0 := fun d => by
      unfold obj
      simp [hz]
    exact ⟨d0, hd0, fun d' _ => by rw [h0, h0]⟩
  -- the smallest positive mass `c` and the floor `δ = exp(−M/c)`
  obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image _ p hT
  obtain ⟨c, hc⟩ : ∃ c, c = p i0 := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    exact (Finset.mem_filter.mp hi0).2
  have hcle : ∀ i, 0 < p i → c ≤ p i := fun i hi => by
    rw [hc]
    exact hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  obtain ⟨M, hM⟩ : ∃ M, M = obj p d0 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Real.exp (-(M / c)) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by
    rw [hδ]
    exact Real.exp_pos _
  -- a feasible vector with objective at most `M` is at least `δ` on the support
  have hlow : ∀ d, Feasible R p d → obj p d ≤ M → ∀ i, 0 < p i → δ ≤ d i := by
    intro d hd hobj i hi
    have hdi : 0 < d i := hd.2.1 i hi
    have hterm : ∀ j, 0 ≤ -(p j * Real.log (d j)) := fun j => by
      have hlog : Real.log (d j) ≤ 0 := Real.log_nonpos (hd.1 j) (hle1 d hd j)
      nlinarith [hp j]
    have h1 : -(p i * Real.log (d i)) ≤ obj p d :=
      Finset.single_le_sum (f := fun j => -(p j * Real.log (d j))) (fun j _ => hterm j)
        (Finset.mem_univ i)
    have h3 : 0 ≤ -Real.log (d i) := by
      have := Real.log_nonpos (hd.1 i) (hle1 d hd i)
      linarith
    have h2 : -Real.log (d i) ≤ M / c := by
      rw [le_div_iff₀ hcpos]
      linarith [h1, hobj, mul_le_mul_of_nonneg_left (hcle i hi) h3]
    rw [hδ, ← Real.exp_log hdi]
    exact Real.exp_le_exp.mpr (by linarith)
  -- the compact set of candidates
  obtain ⟨K, hK⟩ : ∃ K : Set (Fin N → ℝ), K = Set.Icc 0 1 ∩
      {d | (∀ i, 0 < p i → δ ≤ d i) ∧ ∀ s, IsQChain R s → ∑ i ∈ s, d i ≤ 1} := ⟨_, rfl⟩
  have hKc : IsCompact K := by
    rw [hK]
    refine isCompact_Icc.inter_right ?_
    have e : {d : Fin N → ℝ | (∀ i, 0 < p i → δ ≤ d i) ∧ ∀ s, IsQChain R s → ∑ i ∈ s, d i ≤ 1} =
        (⋂ (i : Fin N) (_ : 0 < p i), {d : Fin N → ℝ | δ ≤ d i}) ∩
          ⋂ (s : Finset (Fin N)) (_ : IsQChain R s), {d : Fin N → ℝ | ∑ i ∈ s, d i ≤ 1} := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [e]
    exact IsClosed.inter
      (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply i))
      (isClosed_iInter fun s => isClosed_iInter fun _ =>
        isClosed_le (continuous_finsetSum s fun i _ => continuous_apply i) continuous_const)
  have memK : ∀ d, Feasible R p d → obj p d ≤ M → d ∈ K := fun d hd hobj => by
    rw [hK]
    exact Set.mem_inter ⟨fun i => hd.1 i, fun i => hle1 d hd i⟩ ⟨hlow d hd hobj, hd.2.2⟩
  have hcont : ContinuousOn (obj p) K := by
    have e : obj p = fun d => ∑ i, -(p i * Real.log (d i)) := rfl
    rw [e]
    refine continuousOn_finsetSum _ fun i _ => ?_
    by_cases hi : 0 < p i
    · have hmaps : Set.MapsTo (fun d : Fin N → ℝ => d i) K {0}ᶜ := by
        intro d hd
        rw [hK] at hd
        have h5 := hd.2.1 i hi
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact (lt_of_lt_of_le hδpos h5).ne'
      have hlog : ContinuousOn (fun d : Fin N → ℝ => Real.log (d i)) K :=
        Real.continuousOn_log.comp (continuous_apply i).continuousOn hmaps
      exact (continuousOn_const.mul hlog).neg
    · have h0 : p i = 0 := le_antisymm (not_lt.mp hi) (hp i)
      have e2 : (fun d : Fin N → ℝ => -(p i * Real.log (d i))) = fun _ => 0 := by
        funext d
        rw [h0]
        ring
      rw [e2]
      exact continuousOn_const
  have hd0K : d0 ∈ K := memK d0 hd0 (le_of_eq hM.symm)
  obtain ⟨d, hdK, hdmin⟩ := hKc.exists_isMinOn ⟨d0, hd0K⟩ hcont
  have hdF : Feasible R p d := by
    rw [hK] at hdK
    obtain ⟨⟨h0, -⟩, hlowd, hch⟩ := hdK
    exact ⟨fun i => h0 i, fun i hi => lt_of_lt_of_le hδpos (hlowd i hi), hch⟩
  refine ⟨d, hdF, fun d' hd' => ?_⟩
  by_cases hle : obj p d' ≤ M
  · exact hdmin (memK d' hd' hle)
  · have h5 : obj p d ≤ obj p d0 := hdmin hd0K
    push Not at hle
    linarith

/-- Moving a duration `d ∈ (0,1]` towards `1`: `log((1−t)d + t) − log d ≥ t a − t² a²` with `a = 1/d − 1`. -/
lemma log_step_in {d t : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1 / 2) :
    t * (1 / d - 1) - t ^ 2 * (1 / d - 1) ^ 2 ≤ Real.log ((1 - t) * d + t) - Real.log d := by
  have ha : 0 ≤ 1 / d - 1 := by
    have h := one_le_one_div hd hd1
    linarith
  have hta : 0 ≤ t * (1 / d - 1) := mul_nonneg ht.le ha
  have hdd : d * (1 / d) = 1 := by field_simp
  have hy : (1 - t) * d + t = d * (1 + t * (1 / d - 1)) := by linear_combination (-t) * hdd
  have hpos : 0 < 1 + t * (1 / d - 1) := by linarith
  rw [hy, Real.log_mul hd.ne' hpos.ne']
  have h1 := Real.one_sub_inv_le_log_of_pos hpos
  have h2 : (1 + t * (1 / d - 1))⁻¹ ≤ 1 - t * (1 / d - 1) + (t * (1 / d - 1)) ^ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith [mul_nonneg (mul_nonneg hta hta) hta]
  nlinarith [h1, h2]

/-- Shrinking a duration by `1 − t`: `log((1−t)d) − log d ≥ −t − 2t²` for `t ≤ 1/2`. -/
lemma log_step_out {d t : ℝ} (hd : 0 < d) (ht : 0 < t) (ht1 : t ≤ 1 / 2) :
    -t - 2 * t ^ 2 ≤ Real.log ((1 - t) * d) - Real.log d := by
  have hpos : 0 < 1 - t := by linarith
  rw [Real.log_mul hpos.ne' hd.ne']
  have h1 := Real.one_sub_inv_le_log_of_pos hpos
  have h2 : (1 - t)⁻¹ ≤ 1 + t + 2 * t ^ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith [mul_nonneg (mul_nonneg ht.le ht.le) (by linarith : (0 : ℝ) ≤ 1 - 2 * t)]
  linarith

/-- **Stationarity** (§2, proof of Lemma 2, first paragraph).
Informal: for a complement chain `S`, `1_S` is `Q`-feasible (a `Q`-chain meets `S` at most once). Along
`d(t) = (1−t)d + t·1_S` the right derivative of the objective at `t = 0` is `P − Σ_{i∈S} p_i/d_i ≥ 0`.
So `q_i = p_i/(P d_i)` sums to at most one on `S`. -/
theorem stationarity (Q : FwdOrder N) (_hQ : HasOrderCompl Q) (p : Mass N) (hp : ∀ i, 0 ≤ p i)
    (hP : 0 < total p) (d : Fin N → ℝ) (hd : IsOptimizer Q.rel p d) :
    Feasible (compl Q.rel) p (fun i => if 0 < p i then p i / (total p * d i) else 0) := by
  obtain ⟨⟨hd0, hdpos, hdch⟩, hdE⟩ := hd
  have hd1 : ∀ i, d i ≤ 1 := fun i => by
    have h := hdch {i} (by
      intro a ha b hb hab
      rw [Finset.mem_singleton] at ha hb
      rw [ha, hb] at hab
      exact absurd hab (lt_irrefl _))
    rwa [Finset.sum_singleton] at h
  refine ⟨fun i => ?_, fun i hi => ?_, fun S hS => ?_⟩
  · show 0 ≤ (if 0 < p i then p i / (total p * d i) else 0)
    split_ifs with h
    · exact div_nonneg (hp i) (mul_pos hP (hdpos i h)).le
    · exact le_refl 0
  · show 0 < (if 0 < p i then p i / (total p * d i) else 0)
    rw [if_pos hi]
    exact div_pos hi (mul_pos hP (hdpos i hi))
  -- a `Q`-chain meets the complement chain `S` at most once
  have hmeet : ∀ C, IsQChain Q.rel C → (C.filter (fun i => i ∈ S)).card ≤ 1 := by
    intro C hC
    rw [Finset.card_le_one]
    intro a ha a' ha'
    have h1 := Finset.mem_filter.mp ha
    have h2 := Finset.mem_filter.mp ha'
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hS a h1.2 a' h2.2 h).2 (hC a h1.1 a' h2.1 h)
    · exact (hS a' h2.2 a h1.2 h).2 (hC a' h2.1 a h1.1 h)
  -- the perturbed durations are `Q`-feasible
  have hfeas : ∀ t : ℝ, 0 < t → t < 1 →
      Feasible Q.rel p (fun i => (1 - t) * d i + t * (if i ∈ S then 1 else 0)) := by
    intro t ht ht1
    have h1t : 0 < 1 - t := by linarith
    refine ⟨fun i => ?_, fun i hi => ?_, fun C hC => ?_⟩
    · have : (0 : ℝ) ≤ (if i ∈ S then 1 else 0) := by split_ifs <;> norm_num
      exact add_nonneg (mul_nonneg h1t.le (hd0 i)) (mul_nonneg ht.le this)
    · have : (0 : ℝ) ≤ (if i ∈ S then 1 else 0) := by split_ifs <;> norm_num
      exact add_pos_of_pos_of_nonneg (mul_pos h1t (hdpos i hi)) (mul_nonneg ht.le this)
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
      have hc : ((C.filter (fun i => i ∈ S)).card : ℝ) ≤ 1 := by exact_mod_cast hmeet C hC
      have hdC := hdch C hC
      nlinarith [mul_le_mul_of_nonneg_left hdC h1t.le, mul_le_mul_of_nonneg_left hc ht.le]
  -- optimality of `d` against the perturbation
  have hopt : ∀ t : ℝ, 0 < t → t < 1 →
      ∑ i, p i * (Real.log ((1 - t) * d i + t * (if i ∈ S then 1 else 0)) - Real.log (d i)) ≤ 0 := by
    intro t ht ht1
    have h := E_le_obj Q.rel p hp _ (hfeas t ht ht1)
    rw [← hdE] at h
    unfold obj at h
    have e : ∑ i, p i * (Real.log ((1 - t) * d i + t * (if i ∈ S then 1 else 0)) - Real.log (d i)) =
        ∑ i, -(p i * Real.log (d i)) -
          ∑ i, -(p i * Real.log ((1 - t) * d i + t * (if i ∈ S then 1 else 0))) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    linarith
  -- first and second order coefficients
  obtain ⟨α, hα⟩ : ∃ α : Fin N → ℝ, α = fun i => if i ∈ S then p i * (1 / d i - 1) else -p i := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : Fin N → ℝ, β = fun i => if i ∈ S then p i * (1 / d i - 1) ^ 2 else 2 * p i :=
    ⟨_, rfl⟩
  have hterm : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∀ i, t * α i - t ^ 2 * β i ≤
      p i * (Real.log ((1 - t) * d i + t * (if i ∈ S then 1 else 0)) - Real.log (d i)) := by
    intro t ht ht1 i
    rw [hα, hβ]
    dsimp only
    rcases (hp i).eq_or_lt with h0 | hpi
    · rw [← h0]
      split_ifs <;> simp
    · split_ifs with hiS
      · rw [mul_one]
        have h := mul_le_mul_of_nonneg_left (log_step_in (hdpos i hpi) (hd1 i) ht ht1) hpi.le
        linarith
      · rw [mul_zero, add_zero]
        have h := mul_le_mul_of_nonneg_left (log_step_out (hdpos i hpi) ht ht1) hpi.le
        linarith
  have hβ0 : 0 ≤ ∑ i, β i := Finset.sum_nonneg fun i _ => by
    rw [hβ]
    dsimp only
    split_ifs
    · exact mul_nonneg (hp i) (sq_nonneg _)
    · linarith [hp i]
  have hbound : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∑ i, α i ≤ t * ∑ i, β i := by
    intro t ht ht1
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin N))) => hterm t ht ht1 i
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have h2 := hopt t ht (by linarith)
    have h3 : t * ∑ i, α i ≤ t * (t * ∑ i, β i) := by nlinarith
    exact le_of_mul_le_mul_left h3 ht
  have hα0 : ∑ i, α i ≤ 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨u, hu⟩ : ∃ u, u = (∑ i, α i) / (2 * (∑ i, β i + 1)) := ⟨_, rfl⟩
    have hden : 0 < 2 * (∑ i, β i + 1) := by linarith
    have hupos : 0 < u := by
      rw [hu]
      exact div_pos hc hden
    have hu2 : u * (2 * (∑ i, β i + 1)) = ∑ i, α i := by
      rw [hu]
      exact div_mul_cancel₀ _ hden.ne'
    have h1 := hbound (min (1 / 2) u) (lt_min (by norm_num) hupos) (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) u) hβ0
    nlinarith
  -- `Σ α = Σ_{i∈S} p_i/d_i − P`
  have hαsum : ∑ i, α i = ∑ i ∈ S, p i / d i - total p := by
    unfold total
    rw [← Finset.univ_inter S, ← Finset.sum_ite_mem, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hα]
    dsimp only
    split_ifs <;> ring
  have hq : ∑ i ∈ S, (if 0 < p i then p i / (total p * d i) else 0) = (∑ i ∈ S, p i / d i) / total p := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [div_div, mul_comm (d i)]
    · have h0 : p i = 0 := le_antisymm (not_lt.mp h) (hp i)
      rw [h0]
      simp
  show ∑ i ∈ S, (if 0 < p i then p i / (total p * d i) else 0) ≤ 1
  rw [hq, div_le_one hP]
  linarith

/-- **Interval packing** (§2, proof of Lemma 2, second paragraph): `Σ d_i b_i ≤ 1` for feasible
`d` (for `Q`) and `b` (for `Q̄`).
Informal: put interval `[s_i, s_i + d_i)` with `s_i` the largest `d`-sum of a chain of strict
`Q`-predecessors. `Q`-comparable intervals are disjoint, so at each height the active labels form a
`Q`-antichain, which is a `Q̄`-chain, so their `b` sum to at most one. Integrate over the height; as a finite
statement, subdivide `[0,1]` at all interval endpoints and sum. -/
lemma packing_aux (Q : FwdOrder N) (b : Fin N → ℝ) (_hb0 : ∀ i, 0 ≤ b i)
    (hb : ∀ s, IsQChain (compl Q.rel) s → ∑ i ∈ s, b i ≤ 1) (n : ℕ) :
    ∀ (d : Fin N → ℝ) (c : ℝ), (univ.filter (fun i => 0 < d i)).card ≤ n → (∀ i, 0 ≤ d i) →
      (∀ s, IsQChain Q.rel s → ∑ i ∈ s, d i ≤ c) → ∑ i, d i * b i ≤ c := by
  have hempty : IsQChain Q.rel (∅ : Finset (Fin N)) := by
    intro i hi
    simp at hi
  have triv : ∀ (d : Fin N → ℝ) (c : ℝ), (∀ i, 0 ≤ d i) → (∀ s, IsQChain Q.rel s → ∑ i ∈ s, d i ≤ c) →
      univ.filter (fun i => 0 < d i) = ∅ → ∑ i, d i * b i ≤ c := by
    intro d c hd0 hd hT
    have hz : ∀ i, d i = 0 := fun i => by
      by_contra h
      have hi : i ∈ univ.filter (fun i => 0 < d i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_le_of_ne (hd0 i) (Ne.symm h)⟩
      rw [hT] at hi
      simp at hi
    have hc : 0 ≤ c := by
      have h := hd ∅ hempty
      rwa [Finset.sum_empty] at h
    simp only [hz, zero_mul, Finset.sum_const_zero]
    exact hc
  induction n with
  | zero =>
    intro d c hcard hd0 hd
    exact triv d c hd0 hd (Finset.card_eq_zero.mp (Nat.le_zero.mp hcard))
  | succ n ih =>
    intro d c hcard hd0 hd
    rcases (univ.filter (fun i => 0 < d i)).eq_empty_or_nonempty with hTe | hTne
    · exact triv d c hd0 hd hTe
    obtain ⟨T, hT⟩ : ∃ T, T = univ.filter (fun i => 0 < d i) := ⟨_, rfl⟩
    rw [← hT] at hcard hTne
    have memT : ∀ i, i ∈ T ↔ 0 < d i := fun i => by
      rw [hT, Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩
    -- the `Q`-minimal elements of the support
    obtain ⟨M, hM⟩ : ∃ M, M = T.filter (fun i => ∀ j ∈ T, ¬ Q.rel j i) := ⟨_, rfl⟩
    have memM : ∀ i, i ∈ M ↔ i ∈ T ∧ ∀ j ∈ T, ¬ Q.rel j i := fun i => by
      rw [hM, Finset.mem_filter]
    have hbelow : ∀ x ∈ T, ∃ m ∈ M, m = x ∨ Q.rel m x := by
      intro x hx
      obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (T.filter (fun j => j = x ∨ Q.rel j x)) id
        ⟨x, Finset.mem_filter.mpr ⟨hx, Or.inl rfl⟩⟩
      have hm' := Finset.mem_filter.mp hm
      refine ⟨m, (memM m).mpr ⟨hm'.1, fun j hj hjm => ?_⟩, hm'.2⟩
      have hjx : j = x ∨ Q.rel j x := by
        rcases hm'.2 with h | h
        · right
          rw [← h]
          exact hjm
        · exact Or.inr (Q.trans j m x hjm h)
      have hmj : m ≤ j := hmin j (Finset.mem_filter.mpr ⟨hj, hjx⟩)
      exact absurd hmj (not_le.mpr (Q.fwd j m hjm))
    obtain ⟨x0, hx0⟩ := hTne
    obtain ⟨m1, hm1, -⟩ := hbelow x0 hx0
    obtain ⟨m0, hm0, hmin0⟩ := Finset.exists_min_image M d ⟨m1, hm1⟩
    have hm0T := ((memM m0).mp hm0).1
    have hδ : 0 < d m0 := (memT m0).mp hm0T
    -- `M` is an antichain of `Q`, so a chain of the complement
    have hMch : IsQChain (compl Q.rel) M := by
      intro i hi j hj hij
      exact ⟨hij, ((memM j).mp hj).2 i ((memM i).mp hi).1⟩
    have hMb := hb M hMch
    -- peel `d m0` off the minimal elements
    set d' : Fin N → ℝ := fun i => if i ∈ M then d i - d m0 else d i with hd'
    have hd'0 : ∀ i, 0 ≤ d' i := fun i => by
      rw [hd']
      dsimp only
      split_ifs with h
      · linarith [hmin0 i h]
      · exact hd0 i
    have hsupp' : univ.filter (fun i => 0 < d' i) ⊆ T.erase m0 := by
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      rw [hd'] at hi'
      dsimp only at hi'
      rw [Finset.mem_erase]
      constructor
      · intro him
        rw [him, if_pos hm0, sub_self] at hi'
        exact lt_irrefl 0 hi'
      · rw [memT]
        split_ifs at hi' with h
        · linarith
        · exact hi'
    have hcard' : (univ.filter (fun i => 0 < d' i)).card ≤ n := by
      have h1 := Finset.card_le_card hsupp'
      rw [Finset.card_erase_of_mem hm0T] at h1
      omega
    have hdc' : ∀ s, IsQChain Q.rel s → ∑ i ∈ s, d' i ≤ c - d m0 := by
      intro s hs
      have hsplit : ∑ i ∈ s, d' i = ∑ i ∈ s, d i - d m0 * ((s.filter (fun i => i ∈ M)).card : ℝ) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hd']
        dsimp only
        split_ifs <;> simp
      have hcardM : (s.filter (fun i => i ∈ M)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha a' ha'
        have h1 := Finset.mem_filter.mp ha
        have h2 := Finset.mem_filter.mp ha'
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact ((memM a').mp h2.2).2 a ((memM a).mp h1.2).1 (hs a h1.1 a' h2.1 h)
        · exact ((memM a).mp h1.2).2 a' ((memM a').mp h2.2).1 (hs a' h2.1 a h1.1 h)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcardM with h0 | h1
      · rw [hsplit, h0, Nat.cast_zero, mul_zero, sub_zero]
        have hsM : ∀ i ∈ s, i ∉ M := fun i hi hiM => by
          have h5 : i ∈ s.filter (fun i => i ∈ M) := Finset.mem_filter.mpr ⟨hi, hiM⟩
          rw [Finset.card_eq_zero.mp h0] at h5
          simp at h5
        have hsT : ∑ i ∈ s, d i = ∑ i ∈ s.filter (fun i => i ∈ T), d i := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs with h
          · rfl
          · have h5 : ¬ 0 < d i := fun h' => h ((memT i).mpr h')
            linarith [hd0 i]
        rw [hsT]
        rcases (s.filter (fun i => i ∈ T)).eq_empty_or_nonempty with hE | hNE
        · rw [hE, Finset.sum_empty]
          have hsing : IsQChain Q.rel {m0} := by
            intro i hi j hj hij
            rw [Finset.mem_singleton] at hi hj
            rw [hi, hj] at hij
            exact absurd hij (lt_irrefl _)
          have h5 := hd {m0} hsing
          rw [Finset.sum_singleton] at h5
          linarith
        · obtain ⟨x, hx, hxmin⟩ := Finset.exists_min_image (s.filter (fun i => i ∈ T)) id hNE
          have hxle : ∀ j ∈ s.filter (fun i => i ∈ T), x ≤ j := fun j hj => hxmin j hj
          have hx' := Finset.mem_filter.mp hx
          obtain ⟨m, hmM, hmx⟩ := hbelow x hx'.2
          have hQmx : Q.rel m x := by
            rcases hmx with h | h
            · rw [h] at hmM
              exact absurd hmM (hsM x hx'.1)
            · exact h
          have hmnot : m ∉ s.filter (fun i => i ∈ T) := fun h => hsM m (Finset.mem_filter.mp h).1 hmM
          have hch : IsQChain Q.rel (insert m (s.filter (fun i => i ∈ T))) := by
            intro i hi j hj hij
            rw [Finset.mem_insert] at hi hj
            rcases hi with hi | hi <;> rcases hj with hj | hj
            · rw [hi, hj] at hij
              exact absurd hij (lt_irrefl _)
            · rw [hi]
              by_cases hjx : j = x
              · rw [hjx]
                exact hQmx
              · have hxj : x < j := lt_of_le_of_ne (hxle j hj) (Ne.symm hjx)
                exact Q.trans m x j hQmx (hs x hx'.1 j (Finset.mem_filter.mp hj).1 hxj)
            · rw [hj] at hij
              have h5 : m < i := lt_of_lt_of_le (Q.fwd m x hQmx) (hxle i hi)
              exact absurd (lt_trans hij h5) (lt_irrefl _)
            · exact hs i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij
          have h5 := hd _ hch
          rw [Finset.sum_insert hmnot] at h5
          have h6 := hmin0 m hmM
          linarith
      · rw [hsplit, h1, Nat.cast_one, mul_one]
        have h5 := hd s hs
        linarith
    have hIH := ih d' (c - d m0) hcard' hd'0 hdc'
    have hsum : ∑ i, d i * b i = ∑ i, d' i * b i + d m0 * ∑ i ∈ M, b i := by
      rw [Finset.mul_sum, ← Finset.univ_inter M, ← Finset.sum_ite_mem, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hd']
      dsimp only
      split_ifs <;> ring
    have hδM := mul_le_mul_of_nonneg_left hMb hδ.le
    linarith

theorem packing (Q : FwdOrder N) (_hQ : HasOrderCompl Q) (d b : Fin N → ℝ)
    (hd0 : ∀ i, 0 ≤ d i) (hb0 : ∀ i, 0 ≤ b i)
    (hd : ∀ s, IsQChain Q.rel s → ∑ i ∈ s, d i ≤ 1)
    (hb : ∀ s, IsQChain (compl Q.rel) s → ∑ i ∈ s, b i ≤ 1) :
    ∑ i, d i * b i ≤ 1 :=
  packing_aux Q b hb0 hb _ d 1 (le_refl _) hd0 hd

/-- **Jensen step**: `obj p d + obj p b ≥ H p − P log(Σ_{supp} d_i b_i)`.
Informal: with weights `p_i/P`, concavity of `log` gives `Σ (p_i/P) log(d_i b_i P/p_i) ≤ log Σ d_i b_i`. -/
theorem jensen_lower (p : Mass N) (hp : ∀ i, 0 ≤ p i) (hP : 0 < total p) (d b : Fin N → ℝ)
    (hd : ∀ i, 0 < p i → 0 < d i) (hb : ∀ i, 0 < p i → 0 < b i) :
    H p - total p * Real.log (∑ i ∈ univ.filter (fun i => 0 < p i), d i * b i) ≤ obj p d + obj p b := by
  set F := univ.filter (fun i => 0 < p i)
  set W := ∑ i ∈ F, d i * b i
  have hPne := hP.ne'
  have sumF : ∀ f : Fin N → ℝ, (∀ i, f i ≠ 0 → 0 < p i) → ∑ i ∈ F, f i = ∑ i, f i := fun f hf =>
    Finset.sum_filter_of_ne fun i _ h => hf i h
  have pos_of_ne : ∀ i, p i ≠ 0 → 0 < p i := fun i h => lt_of_le_of_ne (hp i) (Ne.symm h)
  have hSp : ∑ i ∈ F, p i = total p := sumF p pos_of_ne
  have hmulne : ∀ (f : Fin N → ℝ) i, p i * f i ≠ 0 → 0 < p i := fun f i h =>
    pos_of_ne i (fun h0 => h (by rw [h0, zero_mul]))
  -- W > 0 (the support is nonempty since P > 0)
  have hne : F.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : total p = 0 := by rw [← hSp, h, Finset.sum_empty]
    exact hPne this
  have hW : 0 < W := Finset.sum_pos (fun i hi => mul_pos (hd i (Finset.mem_filter.mp hi).2)
    (hb i (Finset.mem_filter.mp hi).2)) hne
  have hWne := hW.ne'
  -- pointwise: p log(d b P / (p W)) ≤ d b P / W - p
  have hpt : ∀ i ∈ F, p i * Real.log (d i) + p i * Real.log (b i) + p i * Real.log (total p) -
      p i * Real.log (p i) - p i * Real.log W ≤ d i * b i * total p / W - p i := by
    intro i hi
    have hpi : 0 < p i := (Finset.mem_filter.mp hi).2
    have hdi := hd i hpi
    have hbi := hb i hpi
    have hx : 0 < d i * b i * total p / (p i * W) :=
      div_pos (mul_pos (mul_pos hdi hbi) hP) (mul_pos hpi hW)
    have h1 := Real.log_le_sub_one_of_pos hx
    have e1 : Real.log (d i * b i * total p / (p i * W)) =
        Real.log (d i) + Real.log (b i) + Real.log (total p) - Real.log (p i) - Real.log W := by
      rw [Real.log_div (mul_pos (mul_pos hdi hbi) hP).ne' (mul_pos hpi hW).ne',
        Real.log_mul (mul_pos hdi hbi).ne' hPne, Real.log_mul hdi.ne' hbi.ne',
        Real.log_mul hpi.ne' hWne]
      ring
    have hpne := hpi.ne'
    have e2 : p i * (d i * b i * total p / (p i * W) - 1) = d i * b i * total p / W - p i := by
      field_simp
    rw [e1] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hpi.le
    rw [e2] at h2
    nlinarith [h2]
  have hsum := Finset.sum_le_sum hpt
  have hR : ∑ i ∈ F, (d i * b i * total p / W - p i) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, hSp]
    show W * total p / W - total p = 0
    field_simp
    ring
  -- rewrite the left side of hsum
  have hL : ∑ i ∈ F, (p i * Real.log (d i) + p i * Real.log (b i) + p i * Real.log (total p) -
      p i * Real.log (p i) - p i * Real.log W) =
      ∑ i, p i * Real.log (d i) + ∑ i, p i * Real.log (b i) + total p * Real.log (total p) -
      ∑ i, p i * Real.log (p i) - total p * Real.log W := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, hSp, sumF _ (hmulne _), sumF _ (hmulne _),
      sumF _ (hmulne _)]
  rw [hL, hR] at hsum
  unfold H obj
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib]
  linarith

/-- The optimiser and its stationarity vector together have objective exactly `H p`
(`d_i q_i = p_i/P` on the support). -/
lemma obj_stationary_sum (p : Mass N) (hp : ∀ i, 0 ≤ p i) (hP : 0 < total p) (d : Fin N → ℝ)
    (hdpos : ∀ i, 0 < p i → 0 < d i) :
    obj p d + obj p (fun i => if 0 < p i then p i / (total p * d i) else 0) = H p := by
  have hS : obj p d + obj p (fun i => if 0 < p i then p i / (total p * d i) else 0) =
      ∑ i, (p i * Real.log (total p) - p i * Real.log (p i)) := by
    unfold obj
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (hp i).eq_or_lt with h0 | hpi
    · rw [← h0]
      ring
    · simp only [if_pos hpi]
      rw [Real.log_div hpi.ne' (mul_pos hP (hdpos i hpi)).ne', Real.log_mul hP.ne' (hdpos i hpi).ne']
      ring
  rw [hS, Finset.sum_sub_distrib, ← Finset.sum_mul]
  unfold H
  rfl

/-- **Lemma 2 / equation (2)**: CKLMS entropy splitting, proved.
Informal: `≥` from `packing` and `jensen_lower`; `≤` because the optimiser `d` and the vector from
`stationarity` satisfy `d_i q_i = p_i/P`, which gives equality in Jensen. Zero total mass: both sides are
zero. -/
theorem cklms : CKLMS N := by
  intro Q hQ p hp
  rcases (Finset.sum_nonneg (fun i _ => hp i) : 0 ≤ total p).eq_or_lt with hP0 | hP
  · have hz : ∀ i, p i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hp j)).mp hP0.symm i (Finset.mem_univ i)
    have hobj0 : ∀ d, obj p d = 0 := fun d => by
      unfold obj
      simp [hz]
    have hE0 : ∀ R : Fin N → Fin N → Prop, E R p = 0 := fun R => by
      obtain ⟨d, hd⟩ := feasible_nonempty R p
      apply le_antisymm
      · have h1 := E_le_obj R p hp d hd
        rw [hobj0] at h1
        exact h1
      · unfold E
        apply le_csInf ⟨obj p d, Set.mem_image_of_mem _ hd⟩
        rintro _ ⟨d', hd', rfl⟩
        exact obj_nonneg R p hp d' hd'
    have hH0 : H p = 0 := by
      have ht : total p = 0 := hP0.symm
      unfold H
      rw [ht]
      simp [hz]
    simp [hE0, hH0]
  · replace hP : 0 < total p := hP
    obtain ⟨d, hdopt⟩ := exists_optimizer Q.rel p hp
    obtain ⟨b, hbopt⟩ := exists_optimizer (compl Q.rel) p hp
    obtain ⟨⟨hd0, hdpos, hdch⟩, hdE⟩ := id hdopt
    obtain ⟨⟨hb0, hbpos, hbch⟩, hbE⟩ := id hbopt
    apply le_antisymm
    · have hst := stationarity Q hQ p hp hP d hdopt
      have h1 := E_le_obj (compl Q.rel) p hp _ hst
      have hk := obj_stationary_sum p hp hP d hdpos
      rw [← hdE]
      linarith
    · have hpack := packing Q hQ d b hd0 hb0 hdch hbch
      have hj := jensen_lower p hp hP d b hdpos hbpos
      have hex : ∃ i, 0 < p i := by
        by_contra h
        push Not at h
        have h2 : total p ≤ 0 := Finset.sum_nonpos fun i _ => h i
        linarith
      obtain ⟨i0, hi0⟩ := hex
      have hWpos : 0 < ∑ i ∈ univ.filter (fun i => 0 < p i), d i * b i :=
        Finset.sum_pos (fun i hi => mul_pos (hdpos i (Finset.mem_filter.mp hi).2)
          (hbpos i (Finset.mem_filter.mp hi).2)) ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0⟩⟩
      have hW1 : ∑ i ∈ univ.filter (fun i => 0 < p i), d i * b i ≤ 1 :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => mul_nonneg (hd0 i) (hb0 i))) hpack
      have hlog := Real.log_nonpos hWpos.le hW1
      have hm : total p * Real.log (∑ i ∈ univ.filter (fun i => 0 < p i), d i * b i) ≤ 0 := by
        nlinarith [hP, hlog]
      rw [← hdE, ← hbE]
      linarith

/-- The complement's optimiser is `q_i = p_i/(P d_i)` (used to build the tilings in M2). -/
theorem optimizer_compl (Q : FwdOrder N) (hQ : HasOrderCompl Q) (p : Mass N) (hp : ∀ i, 0 ≤ p i)
    (hP : 0 < total p) (d : Fin N → ℝ) (hd : IsOptimizer Q.rel p d) :
    IsOptimizer (compl Q.rel) p (fun i => if 0 < p i then p i / (total p * d i) else 0) := by
  obtain ⟨⟨_, hdpos, _⟩, hdE⟩ := id hd
  have hc := cklms Q hQ p hp
  have hk := obj_stationary_sum p hp hP d hdpos
  unfold IsOptimizer
  refine ⟨stationarity Q hQ p hp hP d hd, ?_⟩
  linarith

end LohBlueprint

-- ===== Grid =====

/-!
# Weighted grids (shared by M2, M3, M4)

A grid has positive row widths `dx`, positive column widths `dy` and nonnegative cell masses `a`
(density = mass / area). It is processed cell by cell in the order of an injective `rank`. §3 and §5 of
the paper.
-/

open Finset
open scoped Classical

noncomputable section

namespace LohBlueprint

/-- A finite weighted grid. -/
structure Grid where
  R : ℕ
  C : ℕ
  dx : Fin R → ℝ
  dy : Fin C → ℝ
  a : Fin R → Fin C → ℝ
  dx_pos : ∀ i, 0 < dx i
  dy_pos : ∀ j, 0 < dy j
  a_nonneg : ∀ i j, 0 ≤ a i j

namespace Grid

variable (G : Grid)

/-- Occupied cell. -/
def Occ (c : Fin G.R × Fin G.C) : Prop := 0 < G.a c.1 c.2

/-- Both conditional margins equal one: row `i` carries mass `dx i`, column `j` mass `dy j`. -/
def Margins1 : Prop := (∀ i, ∑ j, G.a i j = G.dx i) ∧ (∀ j, ∑ i, G.a i j = G.dy j)

/-- Side length `m` (equal on both axes under `Margins1`). -/
def side : ℝ := ∑ i, G.dx i

/-- Inverse density of a cell: area / mass. -/
def invDensity (c : Fin G.R × Fin G.C) : ℝ := G.dx c.1 * G.dy c.2 / G.a c.1 c.2

/-- Cumulative mass of the cells with row index `< i` and column index `< j` (vertex function `F`). -/
def cum (i j : ℕ) : ℝ := ∑ r : Fin G.R, ∑ c : Fin G.C, if r.val < i ∧ c.val < j then G.a r c else 0

/-- Vertex coordinates. -/
def X (i : ℕ) : ℝ := ∑ r : Fin G.R, if r.val < i then G.dx r else 0
def Y (j : ℕ) : ℝ := ∑ c : Fin G.C, if c.val < j then G.dy c else 0

end Grid

/-- A processing order of a grid: an injective rank on cells. -/
structure Processing (G : Grid) where
  rank : Fin G.R × Fin G.C → ℕ
  inj : Function.Injective rank

namespace Processing

variable {G : Grid} (π : Processing G)

/-- **Coordinatewise precedence**: a cell weakly before another in both indices is processed earlier. -/
def Precedence : Prop :=
  ∀ c c', G.Occ c → G.Occ c' → c ≠ c' → c.1 ≤ c'.1 → c.2 ≤ c'.2 → π.rank c < π.rank c'

/-- Mass of row `i` processed strictly before time `t`. -/
def rowDone (t : ℕ) (i : Fin G.R) : ℝ := ∑ j, if π.rank (i, j) < t then G.a i j else 0
/-- Mass of column `j` processed strictly before time `t`. -/
def colDone (t : ℕ) (j : Fin G.C) : ℝ := ∑ i, if π.rank (i, j) < t then G.a i j else 0

/-- **Monotone conditional progress**: at every time, the processed conditional masses are
nonincreasing in the row index and in the column index. -/
def Progress : Prop :=
  ∀ t, (∀ i i' : Fin G.R, i ≤ i' → π.rowDone t i' / G.dx i' ≤ π.rowDone t i / G.dx i) ∧
       (∀ j j' : Fin G.C, j ≤ j' → π.colDone t j' / G.dy j' ≤ π.colDone t j / G.dy j)

/-- A **birth**: an occupied cell processed first in its row and first in its column. -/
def IsBirth (c : Fin G.R × Fin G.C) : Prop :=
  G.Occ c ∧ (∀ j, G.Occ (c.1, j) → π.rank c ≤ π.rank (c.1, j)) ∧
            (∀ i, G.Occ (i, c.2) → π.rank c ≤ π.rank (i, c.2))

/-- Sum of inverse densities over all births. -/
def birthSum : ℝ := ∑ c ∈ univ.filter (fun c => π.IsBirth c), G.invDensity c

end Processing

end LohBlueprint

-- ===== M2JointGrid =====

/-!
# M2. The joint grid built from two disjoint orders (paper §3, Appendix A.4)

Split into four pieces, each well under 800 lines:
* `jointGrid_exists`: construction (tilings → rectangles → subdivision → processing order);
* `JointGrid.precedence`: coordinatewise precedence (M2a);
* `JointGrid.progress`: monotone conditional progress (M2b);
* `JointGrid.birthSum_eq`: births ↔ common minima, hence the birth sum equals the left side of (3) (M2c).

Computer evidence: exact-fraction checks of all bullets on random series-parallel instances (where the
optimisers are rational), no failures.
-/

open Finset
open scoped Classical

noncomputable section

namespace LohBlueprint

variable {N : ℕ}

/-- Earliest start of `i` in the tiling of `R` with lengths `w`: the largest `w`-sum of an `R`-chain of
strict `R`-predecessors of `i` (the empty chain gives `0`). -/
def chainStart (R : Fin N → Fin N → Prop) (w : Fin N → ℝ) (i : Fin N) : ℝ :=
  sSup ((fun s => ∑ j ∈ s, w j) '' {s | IsQChain R s ∧ ∀ j ∈ s, R j i})

/-- **Specification of the joint grid** (§3, 'The joint grid'). Rectangle `i` (for `p_i > 0`) is the
product of the `Ā`-interval of tile `i` in the `A`-tiling (length `p_i/u_i`) and the `B̄`-interval in the
`B`-tiling (length `p_i/v_i`), with density `u_i v_i / p_i`. The grid is the common subdivision at all
endpoints. Processing is by label in chronological order, then by row, then by column, inside a
rectangle. -/
structure JointGrid (A B : FwdOrder N) (p : Mass N) (u v : Fin N → ℝ) where
  G : Grid
  /-- which rectangle a cell lies in (`none`: empty cell) -/
  lab : Fin G.R → Fin G.C → Option (Fin N)
  rowLo : Fin N → ℕ
  rowHi : Fin N → ℕ
  colLo : Fin N → ℕ
  colHi : Fin N → ℕ
  lab_spec : ∀ r c i, lab r c = some i ↔
    (0 < p i ∧ rowLo i ≤ r.val ∧ r.val < rowHi i ∧ colLo i ≤ c.val ∧ c.val < colHi i)
  mass_spec : ∀ r c, G.a r c =
    match lab r c with
    | some i => u i * v i / p i * G.dx r * G.dy c
    | none => 0
  row_start : ∀ i, 0 < p i → G.X (rowLo i) = chainStart (compl A.rel) (fun j => p j / u j) i
  row_len : ∀ i, 0 < p i → G.X (rowHi i) - G.X (rowLo i) = p i / u i
  col_start : ∀ i, 0 < p i → G.Y (colLo i) = chainStart (compl B.rel) (fun j => p j / v j) i
  col_len : ∀ i, 0 < p i → G.Y (colHi i) - G.Y (colLo i) = p i / v i
  side_one : G.side = 1
  side_one' : ∑ j, G.dy j = 1
  π : Processing G
  /-- label first, then row, then column -/
  rank_spec : ∀ c c' i i', lab c.1 c.2 = some i → lab c'.1 c'.2 = some i' →
    (π.rank c < π.rank c' ↔ (i < i' ∨ (i = i' ∧ (c.1 < c'.1 ∨ (c.1 = c'.1 ∧ c.2 < c'.2)))))

section hypotheses
variable (A B : FwdOrder N) (p : Mass N) (u v : Fin N → ℝ)

/-- Standing hypotheses of §3, for normalised masses. -/
structure Setting : Prop where
  disj : Disjoint2 A B
  hA : HasOrderCompl A
  hB : HasOrderCompl B
  hp : ∀ i, 0 ≤ p i
  htot : total p = 1
  hu : IsOptimizer A.rel p u
  hv : IsOptimizer B.rel p v
end hypotheses

/-- Extending an `R`-chain of predecessors of `j` by `j` gives a chain of predecessors of `i`, so the
earliest start of `i` is at least the end of `j`. -/
lemma chainStart_step (R : FwdOrder N) (w : Fin N → ℝ) {j i : Fin N} (hji : R.rel j i) :
    chainStart R.rel w j + w j ≤ chainStart R.rel w i := by
  have hfin : ∀ k, BddAbove ((fun s => ∑ l ∈ s, w l) '' {s | IsQChain R.rel s ∧ ∀ l ∈ s, R.rel l k}) :=
    fun k => (Set.toFinite _).bddAbove
  have hne : ({s | IsQChain R.rel s ∧ ∀ l ∈ s, R.rel l j} : Set (Finset (Fin N))).Nonempty :=
    ⟨∅, fun a ha => by simp at ha, fun l hl => by simp at hl⟩
  unfold chainStart
  rw [← le_sub_iff_add_le]
  apply csSup_le (hne.image _)
  rintro _ ⟨s, ⟨hs, hsj⟩, rfl⟩
  show (∑ l ∈ s, w l) ≤ _
  rw [le_sub_iff_add_le]
  have hjs : j ∉ s := fun hj => lt_irrefl _ (R.fwd _ _ (hsj j hj))
  have hmem : insert j s ∈ {s | IsQChain R.rel s ∧ ∀ l ∈ s, R.rel l i} := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      rw [Finset.mem_insert] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · subst ha hb
        exact absurd hab (lt_irrefl _)
      · subst ha
        exact absurd (R.fwd _ _ (hsj b hb)) (not_lt.mpr hab.le)
      · subst hb
        exact hsj a ha
      · exact hs a ha b hb hab
    · intro l hl
      rw [Finset.mem_insert] at hl
      rcases hl with hl | hl
      · subst hl
        exact hji
      · exact R.trans _ _ _ (hsj l hl) hji
  have h2 : (∑ l ∈ insert j s, w l) ≤
      sSup ((fun s => ∑ l ∈ s, w l) '' {s | IsQChain R.rel s ∧ ∀ l ∈ s, R.rel l i}) :=
    le_csSup (hfin i) ⟨insert j s, hmem, rfl⟩
  rw [Finset.sum_insert hjs] at h2
  linarith

/-- Crossing past row `r` raises the `x`-coordinate by at least its width. -/
lemma jg_X_gap (G : Grid) (r : Fin G.R) (i' : ℕ) (h : r.val < i') : G.dx r ≤ G.X i' - G.X r.val := by
  unfold Grid.X
  rw [← Finset.sum_sub_distrib]
  have h1 := Finset.single_le_sum
    (f := fun q : Fin G.R => (if q.val < i' then G.dx q else 0) - (if q.val < r.val then G.dx q else 0))
    (fun q _ => by
      have := G.dx_pos q
      split_ifs <;> first | (exfalso; omega) | linarith)
    (Finset.mem_univ r)
  simp only [if_pos h, lt_self_iff_false, if_false, sub_zero] at h1
  exact h1

/-- Crossing past column `c` raises the `y`-coordinate by at least its width. -/
lemma jg_Y_gap (G : Grid) (c : Fin G.C) (j' : ℕ) (h : c.val < j') : G.dy c ≤ G.Y j' - G.Y c.val := by
  unfold Grid.Y
  rw [← Finset.sum_sub_distrib]
  have h1 := Finset.single_le_sum
    (f := fun q : Fin G.C => (if q.val < j' then G.dy q else 0) - (if q.val < c.val then G.dy q else 0))
    (fun q _ => by
      have := G.dy_pos q
      split_ifs <;> first | (exfalso; omega) | linarith)
    (Finset.mem_univ c)
  simp only [if_pos h, lt_self_iff_false, if_false, sub_zero] at h1
  exact h1

/-- An occupied cell of the joint grid carries a label. -/
lemma JointGrid.lab_of_occ {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ} (J : JointGrid A B p u v)
    (c : Fin J.G.R × Fin J.G.C) (hc : J.G.Occ c) : ∃ i, J.lab c.1 c.2 = some i := by
  rcases hl : J.lab c.1 c.2 with _ | i
  · have hm := J.mass_spec c.1 c.2
    rw [hl] at hm
    exact absurd hc (by unfold Grid.Occ; rw [hm]; exact lt_irrefl 0)
  · exact ⟨i, rfl⟩

/-- An `Ā`-comparison puts the whole row interval of the earlier label before that of the later one. -/
lemma JointGrid.rowHi_le_rowLo {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) {j i : Fin N} (hji : compl A.rel j i)
    (hpj : 0 < p j) (hpi : 0 < p i) (hRi : J.rowLo i < J.G.R) : J.rowHi j ≤ J.rowLo i := by
  by_contra hlt
  push Not at hlt
  have hstep : chainStart (compl A.rel) (fun l => p l / u l) j + p j / u j ≤
      chainStart (compl A.rel) (fun l => p l / u l) i := chainStart_step (complOrder A h.hA) _ hji
  have e1 := J.row_start j hpj
  have e2 := J.row_len j hpj
  have e3 := J.row_start i hpi
  have hgap : J.G.dx ⟨J.rowLo i, hRi⟩ ≤ J.G.X (J.rowHi j) - J.G.X (J.rowLo i) :=
    jg_X_gap J.G ⟨J.rowLo i, hRi⟩ (J.rowHi j) hlt
  have hdx := J.G.dx_pos ⟨J.rowLo i, hRi⟩
  linarith

/-- A `B̄`-comparison puts the whole column interval of the earlier label before that of the later one. -/
lemma JointGrid.colHi_le_colLo {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) {j i : Fin N} (hji : compl B.rel j i)
    (hpj : 0 < p j) (hpi : 0 < p i) (hCi : J.colLo i < J.G.C) : J.colHi j ≤ J.colLo i := by
  by_contra hlt
  push Not at hlt
  have hstep : chainStart (compl B.rel) (fun l => p l / v l) j + p j / v j ≤
      chainStart (compl B.rel) (fun l => p l / v l) i := chainStart_step (complOrder B h.hB) _ hji
  have e1 := J.col_start j hpj
  have e2 := J.col_len j hpj
  have e3 := J.col_start i hpi
  have hgap : J.G.dy ⟨J.colLo i, hCi⟩ ≤ J.G.Y (J.colHi j) - J.G.Y (J.colLo i) :=
    jg_Y_gap J.G ⟨J.colLo i, hCi⟩ (J.colHi j) hlt
  have hdy := J.G.dy_pos ⟨J.colLo i, hCi⟩
  linarith

lemma jg_X_mono (G : Grid) {m n : ℕ} (h : m ≤ n) : G.X m ≤ G.X n := by
  unfold Grid.X
  refine Finset.sum_le_sum fun r _ => ?_
  have := (G.dx_pos r).le
  split_ifs <;> first | exact le_refl _ | exact this | (exfalso; omega)

lemma jg_Y_mono (G : Grid) {m n : ℕ} (h : m ≤ n) : G.Y m ≤ G.Y n := by
  unfold Grid.Y
  refine Finset.sum_le_sum fun r _ => ?_
  have := (G.dy_pos r).le
  split_ifs <;> first | exact le_refl _ | exact this | (exfalso; omega)

lemma jg_X_sat (G : Grid) {n : ℕ} (h : G.R ≤ n) : G.X n = G.X G.R := by
  unfold Grid.X
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [if_pos (lt_of_lt_of_le r.isLt h), if_pos r.isLt]

lemma jg_Y_sat (G : Grid) {n : ℕ} (h : G.C ≤ n) : G.Y n = G.Y G.C := by
  unfold Grid.Y
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [if_pos (lt_of_lt_of_le r.isLt h), if_pos r.isLt]

lemma jg_X_sub (G : Grid) {lo hi : ℕ} (h : lo ≤ hi) :
    G.X hi - G.X lo = ∑ r : Fin G.R, if lo ≤ r.val ∧ r.val < hi then G.dx r else 0 := by
  unfold Grid.X
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> first | (exfalso; omega) | ring

lemma jg_Y_sub (G : Grid) {lo hi : ℕ} (h : lo ≤ hi) :
    G.Y hi - G.Y lo = ∑ r : Fin G.C, if lo ≤ r.val ∧ r.val < hi then G.dy r else 0 := by
  unfold Grid.Y
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> first | (exfalso; omega) | ring

/-- A labelled cell has positive mass. -/
lemma JointGrid.occ_of_lab {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) {r : Fin J.G.R} {c : Fin J.G.C} {k : Fin N}
    (hl : J.lab r c = some k) : J.G.Occ (r, c) := by
  have hpk := ((J.lab_spec r c k).1 hl).1
  show 0 < J.G.a r c
  rw [J.mass_spec r c, hl]
  show 0 < u k * v k / p k * J.G.dx r * J.G.dy c
  exact mul_pos (mul_pos (div_pos (mul_pos (h.hu.1.2.1 k hpk) (h.hv.1.2.1 k hpk)) hpk) (J.G.dx_pos r))
    (J.G.dy_pos c)

/-- A rectangle with positive mass has a nonempty row range inside the grid. -/
lemma JointGrid.row_pos {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) {k : Fin N} (hk : 0 < p k) :
    J.rowLo k < J.rowHi k ∧ J.rowLo k < J.G.R := by
  have hl := J.row_len k hk
  have hq : 0 < p k / u k := div_pos hk (h.hu.1.2.1 k hk)
  have h1 : J.rowLo k < J.rowHi k := by
    by_contra hc
    push Not at hc
    have := jg_X_mono J.G hc
    linarith
  refine ⟨h1, ?_⟩
  by_contra hc
  push Not at hc
  have e1 := jg_X_sat J.G hc
  have e2 := jg_X_sat J.G (hc.trans h1.le)
  linarith

/-- A rectangle with positive mass has a nonempty column range inside the grid. -/
lemma JointGrid.col_pos {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) {k : Fin N} (hk : 0 < p k) :
    J.colLo k < J.colHi k ∧ J.colLo k < J.G.C := by
  have hl := J.col_len k hk
  have hq : 0 < p k / v k := div_pos hk (h.hv.1.2.1 k hk)
  have h1 : J.colLo k < J.colHi k := by
    by_contra hc
    push Not at hc
    have := jg_Y_mono J.G hc
    linarith
  refine ⟨h1, ?_⟩
  by_contra hc
  push Not at hc
  have e1 := jg_Y_sat J.G hc
  have e2 := jg_Y_sat J.G (hc.trans h1.le)
  linarith

/-- The labels whose rectangles meet a common row form an `A`-chain. -/
lemma JointGrid.rowCover_chain {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) (r : Fin J.G.R) :
    IsQChain A.rel (univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k)) := by
  intro a ha b hb hab
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  by_contra hA
  have := J.rowHi_le_rowLo h ⟨hab, hA⟩ ha.1 hb.1 (lt_of_le_of_lt hb.2.1 r.isLt)
  omega

/-- The labels whose rectangles meet a common column form a `B`-chain. -/
lemma JointGrid.colCover_chain {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) (c : Fin J.G.C) :
    IsQChain B.rel (univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k)) := by
  intro a ha b hb hab
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  by_contra hB
  have := J.colHi_le_colLo h ⟨hab, hB⟩ ha.1 hb.1 (lt_of_le_of_lt hb.2.1 c.isLt)
  omega

/-- **Filling, row form**: the `u`-durations of the labels over any row sum to one (the `A`-tiling fills
the unit square). Each row sum is at most one (an `A`-chain), and their `dx`-weighted total is
`Σ u_k · p_k/u_k = 1 = Σ dx`. -/
lemma JointGrid.rowSum_eq_one {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) (r : Fin J.G.R) :
    ∑ k ∈ univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k), u k = 1 := by
  obtain ⟨S, hS⟩ : ∃ S : Fin J.G.R → ℝ, ∀ r, S r =
      ∑ k ∈ univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k), u k :=
    ⟨_, fun _ => rfl⟩
  have hle : ∀ r, S r ≤ 1 := fun r => by
    rw [hS]
    exact h.hu.1.2.2 _ (J.rowCover_chain h r)
  have inner : ∀ k, (∑ r : Fin J.G.R,
      if (0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) then J.G.dx r * u k else 0) = p k := by
    intro k
    by_cases hk : 0 < p k
    · have e := jg_X_sub J.G (J.row_pos h hk).1.le
      rw [J.row_len k hk] at e
      have e2 : (∑ r : Fin J.G.R,
          if (0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) then J.G.dx r * u k else 0) =
          (∑ r : Fin J.G.R, if (J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) then J.G.dx r else 0) * u k := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hr : J.rowLo k ≤ r.val ∧ r.val < J.rowHi k
        · rw [if_pos ⟨hk, hr⟩, if_pos hr]
        · rw [if_neg (fun hh => hr hh.2), if_neg hr, zero_mul]
      rw [e2, ← e, div_mul_cancel₀ _ (h.hu.1.2.1 k hk).ne']
    · have hk0 : p k = 0 := le_antisymm (not_lt.mp hk) (h.hp k)
      rw [Finset.sum_eq_zero (fun r _ => if_neg (fun hh => hk hh.1)), hk0]
  have htot : ∑ r, J.G.dx r * S r = 1 := by
    calc ∑ r, J.G.dx r * S r = ∑ r : Fin J.G.R, ∑ k : Fin N,
          (if (0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) then J.G.dx r * u k else 0) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hS, Finset.mul_sum, Finset.sum_filter]
      _ = ∑ k : Fin N, ∑ r : Fin J.G.R,
          (if (0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) then J.G.dx r * u k else 0) :=
          Finset.sum_comm
      _ = ∑ k : Fin N, p k := Finset.sum_congr rfl fun k _ => inner k
      _ = 1 := h.htot
  have hside : ∑ r, J.G.dx r = 1 := J.side_one
  have hz : ∑ r, J.G.dx r * (1 - S r) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [htot, hside, sub_self]
  have hnn : ∀ r, 0 ≤ J.G.dx r * (1 - S r) := fun r =>
    mul_nonneg (J.G.dx_pos r).le (sub_nonneg.mpr (hle r))
  have h1 : J.G.dx r * (1 - S r) ≤ 0 := by
    rw [← hz]
    exact Finset.single_le_sum (fun r _ => hnn r) (Finset.mem_univ r)
  have h2 : 1 - S r ≤ 0 := by
    by_contra hc
    push Not at hc
    have := mul_pos (J.G.dx_pos r) hc
    linarith
  rw [← hS r]
  linarith [hle r]

/-- **Filling, column form**: the `v`-durations of the labels over any column sum to one. -/
lemma JointGrid.colSum_eq_one {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) (c : Fin J.G.C) :
    ∑ k ∈ univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k), v k = 1 := by
  obtain ⟨S, hS⟩ : ∃ S : Fin J.G.C → ℝ, ∀ c, S c =
      ∑ k ∈ univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k), v k :=
    ⟨_, fun _ => rfl⟩
  have hle : ∀ c, S c ≤ 1 := fun c => by
    rw [hS]
    exact h.hv.1.2.2 _ (J.colCover_chain h c)
  have inner : ∀ k, (∑ c : Fin J.G.C,
      if (0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k) then J.G.dy c * v k else 0) = p k := by
    intro k
    by_cases hk : 0 < p k
    · have e := jg_Y_sub J.G (J.col_pos h hk).1.le
      rw [J.col_len k hk] at e
      have e2 : (∑ c : Fin J.G.C,
          if (0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k) then J.G.dy c * v k else 0) =
          (∑ c : Fin J.G.C, if (J.colLo k ≤ c.val ∧ c.val < J.colHi k) then J.G.dy c else 0) * v k := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hc : J.colLo k ≤ c.val ∧ c.val < J.colHi k
        · rw [if_pos ⟨hk, hc⟩, if_pos hc]
        · rw [if_neg (fun hh => hc hh.2), if_neg hc, zero_mul]
      rw [e2, ← e, div_mul_cancel₀ _ (h.hv.1.2.1 k hk).ne']
    · have hk0 : p k = 0 := le_antisymm (not_lt.mp hk) (h.hp k)
      rw [Finset.sum_eq_zero (fun c _ => if_neg (fun hh => hk hh.1)), hk0]
  have htot : ∑ c, J.G.dy c * S c = 1 := by
    calc ∑ c, J.G.dy c * S c = ∑ c : Fin J.G.C, ∑ k : Fin N,
          (if (0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k) then J.G.dy c * v k else 0) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hS, Finset.mul_sum, Finset.sum_filter]
      _ = ∑ k : Fin N, ∑ c : Fin J.G.C,
          (if (0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k) then J.G.dy c * v k else 0) :=
          Finset.sum_comm
      _ = ∑ k : Fin N, p k := Finset.sum_congr rfl fun k _ => inner k
      _ = 1 := h.htot
  have hside : ∑ c, J.G.dy c = 1 := J.side_one'
  have hz : ∑ c, J.G.dy c * (1 - S c) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [htot, hside, sub_self]
  have hnn : ∀ c, 0 ≤ J.G.dy c * (1 - S c) := fun c =>
    mul_nonneg (J.G.dy_pos c).le (sub_nonneg.mpr (hle c))
  have h1 : J.G.dy c * (1 - S c) ≤ 0 := by
    rw [← hz]
    exact Finset.single_le_sum (fun c _ => hnn c) (Finset.mem_univ c)
  have h2 : 1 - S c ≤ 0 := by
    by_contra hc
    push Not at hc
    have := mul_pos (J.G.dy_pos c) hc
    linarith
  rw [← hS c]
  linarith [hle c]

lemma chainStart_nonneg (R : Fin N → Fin N → Prop) (w : Fin N → ℝ) (i : Fin N) :
    0 ≤ chainStart R w i := by
  unfold chainStart
  have h := le_csSup (Set.toFinite ((fun s => ∑ l ∈ s, w l) '' {s | IsQChain R s ∧ ∀ l ∈ s, R l i})).bddAbove
    (⟨∅, ⟨fun a ha => by simp at ha, fun l hl => by simp at hl⟩, rfl⟩ :
      (∑ l ∈ (∅ : Finset (Fin N)), w l) ∈ (fun s => ∑ l ∈ s, w l) '' {s | IsQChain R s ∧ ∀ l ∈ s, R l i})
  simpa using h

lemma chainStart_attained (R : Fin N → Fin N → Prop) (w : Fin N → ℝ) (i : Fin N) :
    ∃ s, IsQChain R s ∧ (∀ l ∈ s, R l i) ∧ ∑ l ∈ s, w l = chainStart R w i := by
  have hne : ((fun s => ∑ l ∈ s, w l) '' {s | IsQChain R s ∧ ∀ l ∈ s, R l i}).Nonempty :=
    ⟨_, ∅, ⟨fun a ha => by simp at ha, fun l hl => by simp at hl⟩, rfl⟩
  obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := hne.csSup_mem (Set.toFinite _)
  exact ⟨s, hs1, hs2, hs⟩

/-- A birth cell's label has no positive-mass `A`-predecessor: otherwise its `A`-start is positive, and
by filling an earlier label already occupies the birth's row. -/
lemma JointGrid.no_birth_of_predA {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) {c : Fin J.G.R × Fin J.G.C} (hc : J.π.IsBirth c)
    {i : Fin N} (hi : J.lab c.1 c.2 = some i) {j : Fin N} (hpj : 0 < p j) (hji : A.rel j i) : False := by
  obtain ⟨hpi, hlo, hhi, -, -⟩ := (J.lab_spec _ _ _).1 hi
  have hs_pos : 0 < chainStart A.rel u i := by
    have h1 := chainStart_step A u hji
    have h2 := chainStart_nonneg A.rel u j
    have h3 := h.hu.1.2.1 j hpj
    linarith
  obtain ⟨C, hC, hCi, hCsum⟩ := chainStart_attained A.rel u i
  by_cases hex : ∃ k, 0 < p k ∧ J.rowLo k ≤ c.1.val ∧ c.1.val < J.rowHi k ∧ k < i
  · obtain ⟨k, hpk, hk1, hk2, hki⟩ := hex
    have hcp := J.col_pos h hpk
    have hlq : J.lab c.1 ⟨J.colLo k, hcp.2⟩ = some k :=
      (J.lab_spec _ _ _).2 ⟨hpk, hk1, hk2, le_refl _, hcp.1⟩
    have h1 := hc.2.1 ⟨J.colLo k, hcp.2⟩ (J.occ_of_lab h hlq)
    have h2 := (J.rank_spec (c.1, ⟨J.colLo k, hcp.2⟩) c k i hlq hi).2 (Or.inl hki)
    omega
  · push Not at hex
    have hcov := J.rowSum_eq_one h c.1
    have hich := J.rowCover_chain h c.1
    have hiin : i ∈ univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ c.1.val ∧ c.1.val < J.rowHi k) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hpi, hlo, hhi⟩
    have hchain : IsQChain A.rel
        (C ∪ univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ c.1.val ∧ c.1.val < J.rowHi k)) := by
      intro a ha b hb hab
      rw [Finset.mem_union] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact hC a ha b hb hab
      · have hb' := hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb'
        rcases eq_or_lt_of_le (hex b hb'.1 hb'.2.1 hb'.2.2) with hib | hib
        · rw [← hib]
          exact hCi a ha
        · exact A.trans _ _ _ (hCi a ha) (hich i hiin b hb hib)
      · have ha' := ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha'
        have h1 := hex a ha'.1 ha'.2.1 ha'.2.2
        have h2 := A.fwd _ _ (hCi b hb)
        exact absurd (lt_of_le_of_lt h1 (lt_trans hab h2)) (lt_irrefl _)
      · exact hich a ha b hb hab
    have hdisj : Disjoint C (univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ c.1.val ∧ c.1.val < J.rowHi k)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      have h1 := hex a hb.1 hb.2.1 hb.2.2
      have h2 := A.fwd _ _ (hCi a ha)
      exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
    have hb := h.hu.1.2.2 _ hchain
    rw [Finset.sum_union hdisj, hCsum, hcov] at hb
    linarith

/-- The same for `B`: a birth cell's label has no positive-mass `B`-predecessor. -/
lemma JointGrid.no_birth_of_predB {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) {c : Fin J.G.R × Fin J.G.C} (hc : J.π.IsBirth c)
    {i : Fin N} (hi : J.lab c.1 c.2 = some i) {j : Fin N} (hpj : 0 < p j) (hji : B.rel j i) : False := by
  obtain ⟨hpi, -, -, hlo, hhi⟩ := (J.lab_spec _ _ _).1 hi
  have hs_pos : 0 < chainStart B.rel v i := by
    have h1 := chainStart_step B v hji
    have h2 := chainStart_nonneg B.rel v j
    have h3 := h.hv.1.2.1 j hpj
    linarith
  obtain ⟨C, hC, hCi, hCsum⟩ := chainStart_attained B.rel v i
  by_cases hex : ∃ k, 0 < p k ∧ J.colLo k ≤ c.2.val ∧ c.2.val < J.colHi k ∧ k < i
  · obtain ⟨k, hpk, hk1, hk2, hki⟩ := hex
    have hrp := J.row_pos h hpk
    have hlq : J.lab ⟨J.rowLo k, hrp.2⟩ c.2 = some k :=
      (J.lab_spec _ _ _).2 ⟨hpk, le_refl _, hrp.1, hk1, hk2⟩
    have h1 := hc.2.2 ⟨J.rowLo k, hrp.2⟩ (J.occ_of_lab h hlq)
    have h2 := (J.rank_spec (⟨J.rowLo k, hrp.2⟩, c.2) c k i hlq hi).2 (Or.inl hki)
    omega
  · push Not at hex
    have hcov := J.colSum_eq_one h c.2
    have hich := J.colCover_chain h c.2
    have hiin : i ∈ univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ c.2.val ∧ c.2.val < J.colHi k) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hpi, hlo, hhi⟩
    have hchain : IsQChain B.rel
        (C ∪ univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ c.2.val ∧ c.2.val < J.colHi k)) := by
      intro a ha b hb hab
      rw [Finset.mem_union] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact hC a ha b hb hab
      · have hb' := hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb'
        rcases eq_or_lt_of_le (hex b hb'.1 hb'.2.1 hb'.2.2) with hib | hib
        · rw [← hib]
          exact hCi a ha
        · exact B.trans _ _ _ (hCi a ha) (hich i hiin b hb hib)
      · have ha' := ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha'
        have h1 := hex a ha'.1 ha'.2.1 ha'.2.2
        have h2 := B.fwd _ _ (hCi b hb)
        exact absurd (lt_of_le_of_lt h1 (lt_trans hab h2)) (lt_irrefl _)
      · exact hich a ha b hb hab
    have hdisj : Disjoint C (univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ c.2.val ∧ c.2.val < J.colHi k)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      have h1 := hex a hb.1 hb.2.1 hb.2.2
      have h2 := B.fwd _ _ (hCi a ha)
      exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
    have hb := h.hv.1.2.2 _ hchain
    rw [Finset.sum_union hdisj, hCsum, hcov] at hb
    linarith

/-- A birth is the first cell (lowest row, then lowest column) of its rectangle. -/
lemma JointGrid.birth_is_first {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) {c : Fin J.G.R × Fin J.G.C} (hc : J.π.IsBirth c)
    {i : Fin N} (hi : J.lab c.1 c.2 = some i) : c.1.val = J.rowLo i ∧ c.2.val = J.colLo i := by
  obtain ⟨hpi, hlo, hhi, hclo, hchi⟩ := (J.lab_spec _ _ _).1 hi
  have hrp := J.row_pos h hpi
  have hcp := J.col_pos h hpi
  constructor
  · by_contra hne
    have hlt : J.rowLo i < c.1.val := lt_of_le_of_ne hlo (Ne.symm hne)
    have hl : J.lab ⟨J.rowLo i, hrp.2⟩ c.2 = some i :=
      (J.lab_spec _ _ _).2 ⟨hpi, le_refl _, hrp.1, hclo, hchi⟩
    have h1 := hc.2.2 ⟨J.rowLo i, hrp.2⟩ (J.occ_of_lab h hl)
    have h2 := (J.rank_spec (⟨J.rowLo i, hrp.2⟩, c.2) c i i hl hi).2 (Or.inr ⟨rfl, Or.inl hlt⟩)
    omega
  · by_contra hne
    have hlt : J.colLo i < c.2.val := lt_of_le_of_ne hclo (Ne.symm hne)
    have hl : J.lab c.1 ⟨J.colLo i, hcp.2⟩ = some i :=
      (J.lab_spec _ _ _).2 ⟨hpi, hlo, hhi, le_refl _, hcp.1⟩
    have h1 := hc.2.1 ⟨J.colLo i, hcp.2⟩ (J.occ_of_lab h hl)
    have h2 := (J.rank_spec (c.1, ⟨J.colLo i, hcp.2⟩) c i i hl hi).2 (Or.inr ⟨rfl, Or.inr ⟨rfl, hlt⟩⟩)
    omega

/-- The first cell of the rectangle of a common minimum is a birth. -/
lemma JointGrid.first_is_birth {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) {i : Fin N} (hcm : IsCommonMin A.rel B.rel p i)
    (c : Fin J.G.R × Fin J.G.C) (hc1 : c.1.val = J.rowLo i) (hc2 : c.2.val = J.colLo i) :
    J.π.IsBirth c := by
  have hpi := hcm.1
  have hrp := J.row_pos h hpi
  have hcp := J.col_pos h hpi
  have hl : J.lab c.1 c.2 = some i :=
    (J.lab_spec _ _ _).2 ⟨hpi, hc1.ge, by rw [hc1]; exact hrp.1, hc2.ge, by rw [hc2]; exact hcp.1⟩
  refine ⟨J.occ_of_lab h hl, ?_, ?_⟩
  · intro q hq
    obtain ⟨k, hk⟩ := J.lab_of_occ (c.1, q) hq
    replace hk : J.lab c.1 q = some k := hk
    obtain ⟨hpk, hk1, hk2, hk3, -⟩ := (J.lab_spec _ _ _).1 hk
    rcases lt_trichotomy k i with hki | hki | hki
    · exfalso
      have hA : A.rel k i := by
        by_contra hA
        have := J.rowHi_le_rowLo h ⟨hki, hA⟩ hpk hpi hrp.2
        have hk2' : c.1.val < J.rowHi k := hk2
        omega
      exact (hcm.2 k hpk).1 hA
    · rw [hki] at hk hk3
      rcases eq_or_lt_of_le hk3 with heq | hlt
      · have hq : q = c.2 := Fin.ext (by rw [← heq, hc2])
        exact le_of_eq (congrArg J.π.rank (Prod.ext rfl hq.symm))
      · exact ((J.rank_spec c (c.1, q) i i hl hk).2
          (Or.inr ⟨rfl, Or.inr ⟨rfl, by show c.2.val < q.val; omega⟩⟩)).le
    · exact ((J.rank_spec c (c.1, q) i k hl hk).2 (Or.inl hki)).le
  · intro q hq
    obtain ⟨k, hk⟩ := J.lab_of_occ (q, c.2) hq
    replace hk : J.lab q c.2 = some k := hk
    obtain ⟨hpk, hk1, -, hk3, hk4⟩ := (J.lab_spec _ _ _).1 hk
    rcases lt_trichotomy k i with hki | hki | hki
    · exfalso
      have hB : B.rel k i := by
        by_contra hB
        have := J.colHi_le_colLo h ⟨hki, hB⟩ hpk hpi hcp.2
        have hk4' : c.2.val < J.colHi k := hk4
        omega
      exact (hcm.2 k hpk).2 hB
    · rw [hki] at hk hk1
      rcases eq_or_lt_of_le hk1 with heq | hlt
      · have hq : q = c.1 := Fin.ext (by rw [← heq, hc1])
        exact le_of_eq (congrArg J.π.rank (Prod.ext hq.symm rfl))
      · exact ((J.rank_spec c (q, c.2) i i hl hk).2
          (Or.inr ⟨rfl, Or.inl (by show c.1.val < q.val; omega)⟩)).le
    · exact ((J.rank_spec c (q, c.2) i k hl hk).2 (Or.inl hki)).le

/-- Completed `A`-height over row `r` after all labels with index `< m`. -/
def JointGrid.preRow {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ} (J : JointGrid A B p u v) (m : ℕ)
    (r : Fin J.G.R) : ℝ :=
  ∑ k ∈ univ.filter (fun k => (0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) ∧ k.val < m), u k

/-- Completed `B`-height over column `c` after all labels with index `< m`. -/
def JointGrid.preCol {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ} (J : JointGrid A B p u v) (m : ℕ)
    (c : Fin J.G.C) : ℝ :=
  ∑ k ∈ univ.filter (fun k => (0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k) ∧ k.val < m), v k

lemma isQChain_mono {R : Fin N → Fin N → Prop} {s t : Finset (Fin N)} (ht : IsQChain R t) (hst : s ⊆ t) :
    IsQChain R s := fun a ha b hb hab => ht a (hst ha) b (hst hb) hab

lemma chainSum_le_start (R : Fin N → Fin N → Prop) (w : Fin N → ℝ) (k : Fin N) (s : Finset (Fin N))
    (hs : IsQChain R s) (hsk : ∀ j ∈ s, R j k) : ∑ j ∈ s, w j ≤ chainStart R w k := by
  unfold chainStart
  exact le_csSup (Set.toFinite _).bddAbove ⟨s, ⟨hs, hsk⟩, rfl⟩

/-- **Completed height across an active row** (§3 'Tilings'): over a row of rectangle `k`, the labels
before `k` fill exactly `[0, chainStart A u k)`. -/
lemma JointGrid.preRow_eq_start {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) {k : Fin N} (r : Fin J.G.R)
    (hk : 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) :
    J.preRow k.val r = chainStart A.rel u k := by
  have hch := J.rowCover_chain h r
  have hpred : ∀ j ∈ univ.filter (fun j => (0 < p j ∧ J.rowLo j ≤ r.val ∧ r.val < J.rowHi j) ∧ j.val < k.val),
      A.rel j k := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra hA
    have := J.rowHi_le_rowLo h ⟨hj.2, hA⟩ hj.1.1 hk.1 (lt_of_le_of_lt hk.2.1 r.isLt)
    omega
  apply le_antisymm
  · exact chainSum_le_start A.rel u k _ (isQChain_mono hch (fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.1)) hpred
  · obtain ⟨C, hC, hCk, hCsum⟩ := chainStart_attained A.rel u k
    have hkin : k ∈ univ.filter (fun j => 0 < p j ∧ J.rowLo j ≤ r.val ∧ r.val < J.rowHi j) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hk
    have hD : IsQChain A.rel
        (C ∪ univ.filter (fun j => (0 < p j ∧ J.rowLo j ≤ r.val ∧ r.val < J.rowHi j) ∧ ¬ j.val < k.val)) := by
      intro a ha b hb hab
      rw [Finset.mem_union] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact hC a ha b hb hab
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        have hkb : k ≤ b := Fin.le_iff_val_le_val.mpr (not_lt.mp hb.2)
        rcases eq_or_lt_of_le hkb with hkb | hkb
        · rw [← hkb]
          exact hCk a ha
        · have hbin : b ∈ univ.filter (fun j => 0 < p j ∧ J.rowLo j ≤ r.val ∧ r.val < J.rowHi j) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hb.1
          exact A.trans _ _ _ (hCk a ha) (hch k hkin b hbin hkb)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        have h1 : k ≤ a := Fin.le_iff_val_le_val.mpr (not_lt.mp ha.2)
        have h2 := A.fwd _ _ (hCk b hb)
        exact absurd (lt_of_le_of_lt h1 (lt_trans hab h2)) (lt_irrefl _)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have hain : a ∈ univ.filter (fun j => 0 < p j ∧ J.rowLo j ≤ r.val ∧ r.val < J.rowHi j) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ha.1
        have hbin : b ∈ univ.filter (fun j => 0 < p j ∧ J.rowLo j ≤ r.val ∧ r.val < J.rowHi j) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hb.1
        exact hch a hain b hbin hab
    have hdisj : Disjoint C
        (univ.filter (fun j => (0 < p j ∧ J.rowLo j ≤ r.val ∧ r.val < J.rowHi j) ∧ ¬ j.val < k.val)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      have h1 : k ≤ a := Fin.le_iff_val_le_val.mpr (not_lt.mp hb.2)
      have h2 := A.fwd _ _ (hCk a ha)
      exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
    have hle := h.hu.1.2.2 _ hD
    rw [Finset.sum_union hdisj, hCsum] at hle
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (univ.filter (fun j => 0 < p j ∧ J.rowLo j ≤ r.val ∧ r.val < J.rowHi j)) (fun j => j.val < k.val) u
    rw [Finset.filter_filter, Finset.filter_filter, J.rowSum_eq_one h r] at hsplit
    unfold JointGrid.preRow
    linarith

/-- **Completed height across an active column**: the `B` version. -/
lemma JointGrid.preCol_eq_start {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) {k : Fin N} (c : Fin J.G.C)
    (hk : 0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k) :
    J.preCol k.val c = chainStart B.rel v k := by
  have hch := J.colCover_chain h c
  have hpred : ∀ j ∈ univ.filter (fun j => (0 < p j ∧ J.colLo j ≤ c.val ∧ c.val < J.colHi j) ∧ j.val < k.val),
      B.rel j k := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra hB
    have := J.colHi_le_colLo h ⟨hj.2, hB⟩ hj.1.1 hk.1 (lt_of_le_of_lt hk.2.1 c.isLt)
    omega
  apply le_antisymm
  · exact chainSum_le_start B.rel v k _ (isQChain_mono hch (fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.1)) hpred
  · obtain ⟨C, hC, hCk, hCsum⟩ := chainStart_attained B.rel v k
    have hkin : k ∈ univ.filter (fun j => 0 < p j ∧ J.colLo j ≤ c.val ∧ c.val < J.colHi j) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hk
    have hD : IsQChain B.rel
        (C ∪ univ.filter (fun j => (0 < p j ∧ J.colLo j ≤ c.val ∧ c.val < J.colHi j) ∧ ¬ j.val < k.val)) := by
      intro a ha b hb hab
      rw [Finset.mem_union] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact hC a ha b hb hab
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        have hkb : k ≤ b := Fin.le_iff_val_le_val.mpr (not_lt.mp hb.2)
        rcases eq_or_lt_of_le hkb with hkb | hkb
        · rw [← hkb]
          exact hCk a ha
        · have hbin : b ∈ univ.filter (fun j => 0 < p j ∧ J.colLo j ≤ c.val ∧ c.val < J.colHi j) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hb.1
          exact B.trans _ _ _ (hCk a ha) (hch k hkin b hbin hkb)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        have h1 : k ≤ a := Fin.le_iff_val_le_val.mpr (not_lt.mp ha.2)
        have h2 := B.fwd _ _ (hCk b hb)
        exact absurd (lt_of_le_of_lt h1 (lt_trans hab h2)) (lt_irrefl _)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have hain : a ∈ univ.filter (fun j => 0 < p j ∧ J.colLo j ≤ c.val ∧ c.val < J.colHi j) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ha.1
        have hbin : b ∈ univ.filter (fun j => 0 < p j ∧ J.colLo j ≤ c.val ∧ c.val < J.colHi j) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hb.1
        exact hch a hain b hbin hab
    have hdisj : Disjoint C
        (univ.filter (fun j => (0 < p j ∧ J.colLo j ≤ c.val ∧ c.val < J.colHi j) ∧ ¬ j.val < k.val)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      have h1 : k ≤ a := Fin.le_iff_val_le_val.mpr (not_lt.mp hb.2)
      have h2 := B.fwd _ _ (hCk a ha)
      exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
    have hle := h.hv.1.2.2 _ hD
    rw [Finset.sum_union hdisj, hCsum] at hle
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (univ.filter (fun j => 0 < p j ∧ J.colLo j ≤ c.val ∧ c.val < J.colHi j)) (fun j => j.val < k.val) v
    rw [Finset.filter_filter, Finset.filter_filter, J.colSum_eq_one h c] at hsplit
    unfold JointGrid.preCol
    linarith

/-- Completed heights are at most one. -/
lemma JointGrid.preRow_le_one {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) (m : ℕ) (r : Fin J.G.R) : J.preRow m r ≤ 1 := by
  rw [← J.rowSum_eq_one h r]
  unfold JointGrid.preRow
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j _ _ => h.hu.1.1 j)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hj.1

lemma JointGrid.preCol_le_one {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) (m : ℕ) (c : Fin J.G.C) : J.preCol m c ≤ 1 := by
  rw [← J.colSum_eq_one h c]
  unfold JointGrid.preCol
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j _ _ => h.hv.1.1 j)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hj.1

/-- **Completed heights are nonincreasing** along rows (chronological prefixes are down-sets). -/
lemma JointGrid.preRow_anti {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) (m : ℕ) (r r' : Fin J.G.R) (hrr : r ≤ r') :
    J.preRow m r' ≤ J.preRow m r := by
  by_cases hex : (univ.filter (fun k => (0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) ∧ m ≤ k.val)).Nonempty
  · obtain ⟨k, hkmem, hkmin⟩ := Finset.exists_min_image _ id hex
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hkmem
    have hrr' : r.val ≤ r'.val := hrr
    have e : J.preRow m r = J.preRow k.val r := by
      unfold JointGrid.preRow
      refine Finset.sum_congr (Finset.filter_congr fun j _ => ?_) fun _ _ => rfl
      constructor
      · rintro ⟨hj, hjm⟩
        exact ⟨hj, lt_of_lt_of_le hjm hkmem.2⟩
      · rintro ⟨hj, hjk⟩
        refine ⟨hj, ?_⟩
        by_contra hjm
        push Not at hjm
        have := hkmin j (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hj, hjm⟩)
        have : k.val ≤ j.val := this
        omega
    rw [e, J.preRow_eq_start h r hkmem.1]
    unfold JointGrid.preRow
    refine chainSum_le_start A.rel u k _ (isQChain_mono (J.rowCover_chain h r') (fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.1)) (fun j hj => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hjk : j < k := Fin.lt_def.mpr (lt_of_lt_of_le hj.2 hkmem.2)
    by_contra hA
    have := J.rowHi_le_rowLo h ⟨hjk, hA⟩ hj.1.1 hkmem.1.1 (lt_of_le_of_lt hkmem.1.2.1 r.isLt)
    omega
  · have e : J.preRow m r = 1 := by
      rw [← J.rowSum_eq_one h r]
      unfold JointGrid.preRow
      refine Finset.sum_congr (Finset.filter_congr fun j _ => ?_) fun _ _ => rfl
      constructor
      · exact fun hj => hj.1
      · intro hj
        refine ⟨hj, ?_⟩
        by_contra hjm
        push Not at hjm
        exact hex ⟨j, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hj, hjm⟩⟩
    rw [e]
    exact J.preRow_le_one h m r'

/-- **Completed heights are nonincreasing** along columns. -/
lemma JointGrid.preCol_anti {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) (m : ℕ) (c c' : Fin J.G.C) (hcc : c ≤ c') :
    J.preCol m c' ≤ J.preCol m c := by
  by_cases hex : (univ.filter (fun k => (0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k) ∧ m ≤ k.val)).Nonempty
  · obtain ⟨k, hkmem, hkmin⟩ := Finset.exists_min_image _ id hex
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hkmem
    have hcc' : c.val ≤ c'.val := hcc
    have e : J.preCol m c = J.preCol k.val c := by
      unfold JointGrid.preCol
      refine Finset.sum_congr (Finset.filter_congr fun j _ => ?_) fun _ _ => rfl
      constructor
      · rintro ⟨hj, hjm⟩
        exact ⟨hj, lt_of_lt_of_le hjm hkmem.2⟩
      · rintro ⟨hj, hjk⟩
        refine ⟨hj, ?_⟩
        by_contra hjm
        push Not at hjm
        have := hkmin j (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hj, hjm⟩)
        have : k.val ≤ j.val := this
        omega
    rw [e, J.preCol_eq_start h c hkmem.1]
    unfold JointGrid.preCol
    refine chainSum_le_start B.rel v k _ (isQChain_mono (J.colCover_chain h c') (fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.1)) (fun j hj => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hjk : j < k := Fin.lt_def.mpr (lt_of_lt_of_le hj.2 hkmem.2)
    by_contra hB
    have := J.colHi_le_colLo h ⟨hjk, hB⟩ hj.1.1 hkmem.1.1 (lt_of_le_of_lt hkmem.1.2.1 c.isLt)
    omega
  · have e : J.preCol m c = 1 := by
      rw [← J.colSum_eq_one h c]
      unfold JointGrid.preCol
      refine Finset.sum_congr (Finset.filter_congr fun j _ => ?_) fun _ _ => rfl
      constructor
      · exact fun hj => hj.1
      · intro hj
        refine ⟨hj, ?_⟩
        by_contra hjm
        push Not at hjm
        exact hex ⟨j, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hj, hjm⟩⟩
    rw [e]
    exact J.preCol_le_one h m c'

/-- Processed fraction of row `r` inside rectangle `k` at time `t`. -/
def JointGrid.rowFrac {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ} (J : JointGrid A B p u v) (t : ℕ)
    (k : Fin N) (r : Fin J.G.R) : ℝ :=
  v k / p k * ∑ q : Fin J.G.C,
    if (J.colLo k ≤ q.val ∧ q.val < J.colHi k) ∧ J.π.rank (r, q) < t then J.G.dy q else 0

/-- Processed fraction of column `q` inside rectangle `k` at time `t`. -/
def JointGrid.colFrac {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ} (J : JointGrid A B p u v) (t : ℕ)
    (k : Fin N) (q : Fin J.G.C) : ℝ :=
  u k / p k * ∑ r : Fin J.G.R,
    if (J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) ∧ J.π.rank (r, q) < t then J.G.dx r else 0

/-- The mass of a cell as a sum over labels. -/
lemma JointGrid.mass_eq_sum {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ} (J : JointGrid A B p u v)
    (r : Fin J.G.R) (q : Fin J.G.C) :
    J.G.a r q = ∑ k : Fin N, if (0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) ∧
      (J.colLo k ≤ q.val ∧ q.val < J.colHi k) then u k * v k / p k * J.G.dx r * J.G.dy q else 0 := by
  rcases hl : J.lab r q with _ | i
  · rw [J.mass_spec, hl]
    dsimp only
    symm
    refine Finset.sum_eq_zero fun k _ => if_neg fun hk => ?_
    have := (J.lab_spec r q k).2 ⟨hk.1.1, hk.1.2.1, hk.1.2.2, hk.2.1, hk.2.2⟩
    rw [hl] at this
    simp at this
  · rw [J.mass_spec, hl]
    dsimp only
    rw [Finset.sum_eq_single i]
    · obtain ⟨a1, a2, a3, a4, a5⟩ := (J.lab_spec r q i).1 hl
      rw [if_pos ⟨⟨a1, a2, a3⟩, a4, a5⟩]
    · intro k _ hki
      refine if_neg fun hk => hki ?_
      have := (J.lab_spec r q k).2 ⟨hk.1.1, hk.1.2.1, hk.1.2.2, hk.2.1, hk.2.2⟩
      rw [hl] at this
      exact (Option.some_injective _ this).symm
    · intro hi
      exact absurd (Finset.mem_univ _) hi

lemma JointGrid.rowDone_eq {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ} (J : JointGrid A B p u v)
    (t : ℕ) (r : Fin J.G.R) :
    J.π.rowDone t r = J.G.dx r * ∑ k ∈ univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k),
      u k * J.rowFrac t k r := by
  unfold Processing.rowDone JointGrid.rowFrac
  have e1 : ∀ q : Fin J.G.C, (if J.π.rank (r, q) < t then J.G.a r q else 0) =
      ∑ k : Fin N, if (0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) then
        (if (J.colLo k ≤ q.val ∧ q.val < J.colHi k) ∧ J.π.rank (r, q) < t then
          u k * v k / p k * J.G.dx r * J.G.dy q else 0) else 0 := by
    intro q
    rw [J.mass_eq_sum]
    by_cases h3 : J.π.rank (r, q) < t
    · rw [if_pos h3]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h1 : 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k <;>
        by_cases h2 : J.colLo k ≤ q.val ∧ q.val < J.colHi k <;> simp [h1, h2, h3]
    · rw [if_neg h3]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k <;> simp [h1, h3]
  rw [Finset.sum_congr rfl fun q _ => e1 q, Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hc : 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k
  · simp only [if_pos hc]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> ring
  · simp only [if_neg hc, Finset.sum_const_zero]

lemma JointGrid.colDone_eq {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ} (J : JointGrid A B p u v)
    (t : ℕ) (q : Fin J.G.C) :
    J.π.colDone t q = J.G.dy q * ∑ k ∈ univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ q.val ∧ q.val < J.colHi k),
      v k * J.colFrac t k q := by
  unfold Processing.colDone JointGrid.colFrac
  have e1 : ∀ r : Fin J.G.R, (if J.π.rank (r, q) < t then J.G.a r q else 0) =
      ∑ k : Fin N, if (0 < p k ∧ J.colLo k ≤ q.val ∧ q.val < J.colHi k) then
        (if (J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) ∧ J.π.rank (r, q) < t then
          u k * v k / p k * J.G.dx r * J.G.dy q else 0) else 0 := by
    intro r
    rw [J.mass_eq_sum]
    by_cases h3 : J.π.rank (r, q) < t
    · rw [if_pos h3]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h1 : 0 < p k ∧ J.colLo k ≤ q.val ∧ q.val < J.colHi k <;>
        by_cases h2 : J.rowLo k ≤ r.val ∧ r.val < J.rowHi k
      · have c1 : (0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) ∧
            (J.colLo k ≤ q.val ∧ q.val < J.colHi k) := ⟨⟨h1.1, h2.1, h2.2⟩, h1.2.1, h1.2.2⟩
        have c2 : (J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) ∧ J.π.rank (r, q) < t := ⟨h2, h3⟩
        rw [if_pos c1, if_pos h1, if_pos c2]
      · have c1 : ¬ ((0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) ∧
            (J.colLo k ≤ q.val ∧ q.val < J.colHi k)) := fun hh => h2 ⟨hh.1.2.1, hh.1.2.2⟩
        have c2 : ¬ ((J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) ∧ J.π.rank (r, q) < t) := fun hh => h2 hh.1
        rw [if_neg c1, if_pos h1, if_neg c2]
      · have c1 : ¬ ((0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) ∧
            (J.colLo k ≤ q.val ∧ q.val < J.colHi k)) := fun hh => h1 ⟨hh.1.1, hh.2.1, hh.2.2⟩
        rw [if_neg c1, if_neg h1]
      · have c1 : ¬ ((0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) ∧
            (J.colLo k ≤ q.val ∧ q.val < J.colHi k)) := fun hh => h1 ⟨hh.1.1, hh.2.1, hh.2.2⟩
        rw [if_neg c1, if_neg h1]
    · rw [if_neg h3]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : 0 < p k ∧ J.colLo k ≤ q.val ∧ q.val < J.colHi k <;> simp [h1, h3]
  rw [Finset.sum_congr rfl fun r _ => e1 r, Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hc : 0 < p k ∧ J.colLo k ≤ q.val ∧ q.val < J.colHi k
  · simp only [if_pos hc]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> ring
  · simp only [if_neg hc, Finset.sum_const_zero]

lemma JointGrid.rowFrac_bounds {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) (t : ℕ) {k : Fin N} (hk : 0 < p k) (r : Fin J.G.R) :
    0 ≤ J.rowFrac t k r ∧ J.rowFrac t k r ≤ 1 ∧
    ((∀ q : Fin J.G.C, J.colLo k ≤ q.val ∧ q.val < J.colHi k → J.π.rank (r, q) < t) → J.rowFrac t k r = 1) ∧
    ((∀ q : Fin J.G.C, J.colLo k ≤ q.val ∧ q.val < J.colHi k → ¬ J.π.rank (r, q) < t) →
      J.rowFrac t k r = 0) := by
  have hv := h.hv.1.2.1 k hk
  have hcp := J.col_pos h hk
  have hY := jg_Y_sub J.G hcp.1.le
  rw [J.col_len k hk] at hY
  have hcoef : 0 ≤ v k / p k := (div_pos hv hk).le
  have hsum_nn : 0 ≤ ∑ q : Fin J.G.C,
      (if (J.colLo k ≤ q.val ∧ q.val < J.colHi k) ∧ J.π.rank (r, q) < t then J.G.dy q else 0) :=
    Finset.sum_nonneg fun q _ => by split_ifs <;> first | exact (J.G.dy_pos q).le | exact le_refl 0
  have hsum_le : (∑ q : Fin J.G.C,
      (if (J.colLo k ≤ q.val ∧ q.val < J.colHi k) ∧ J.π.rank (r, q) < t then J.G.dy q else 0)) ≤ p k / v k := by
    rw [hY]
    refine Finset.sum_le_sum fun q _ => ?_
    by_cases h1 : (J.colLo k ≤ q.val ∧ q.val < J.colHi k)
    · rw [if_pos h1]
      by_cases h2 : J.π.rank (r, q) < t
      · rw [if_pos ⟨h1, h2⟩]
      · rw [if_neg (fun hh => h2 hh.2)]
        exact (J.G.dy_pos q).le
    · rw [if_neg (fun hh => h1 hh.1), if_neg h1]
  have hone : v k / p k * (p k / v k) = 1 := by
    rw [div_mul_div_comm, mul_comm (v k), div_self (mul_pos hk hv).ne']
  unfold JointGrid.rowFrac
  refine ⟨mul_nonneg hcoef hsum_nn, ?_, fun hall => ?_, fun hnone => ?_⟩
  · calc v k / p k * _ ≤ v k / p k * (p k / v k) := mul_le_mul_of_nonneg_left hsum_le hcoef
      _ = 1 := hone
  · rw [← hone, hY]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h1 : J.colLo k ≤ q.val ∧ q.val < J.colHi k
    · rw [if_pos ⟨h1, hall q h1⟩, if_pos h1]
    · rw [if_neg (fun hh => h1 hh.1), if_neg h1]
  · rw [Finset.sum_eq_zero fun q _ => if_neg fun hh => hnone q hh.1 hh.2, mul_zero]

lemma JointGrid.colFrac_bounds {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) (t : ℕ) {k : Fin N} (hk : 0 < p k) (q : Fin J.G.C) :
    0 ≤ J.colFrac t k q ∧ J.colFrac t k q ≤ 1 ∧
    ((∀ r : Fin J.G.R, J.rowLo k ≤ r.val ∧ r.val < J.rowHi k → J.π.rank (r, q) < t) → J.colFrac t k q = 1) ∧
    ((∀ r : Fin J.G.R, J.rowLo k ≤ r.val ∧ r.val < J.rowHi k → ¬ J.π.rank (r, q) < t) →
      J.colFrac t k q = 0) := by
  have hu := h.hu.1.2.1 k hk
  have hrp := J.row_pos h hk
  have hX := jg_X_sub J.G hrp.1.le
  rw [J.row_len k hk] at hX
  have hcoef : 0 ≤ u k / p k := (div_pos hu hk).le
  have hsum_nn : 0 ≤ ∑ r : Fin J.G.R,
      (if (J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) ∧ J.π.rank (r, q) < t then J.G.dx r else 0) :=
    Finset.sum_nonneg fun r _ => by split_ifs <;> first | exact (J.G.dx_pos r).le | exact le_refl 0
  have hsum_le : (∑ r : Fin J.G.R,
      (if (J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) ∧ J.π.rank (r, q) < t then J.G.dx r else 0)) ≤ p k / u k := by
    rw [hX]
    refine Finset.sum_le_sum fun r _ => ?_
    by_cases h1 : (J.rowLo k ≤ r.val ∧ r.val < J.rowHi k)
    · rw [if_pos h1]
      by_cases h2 : J.π.rank (r, q) < t
      · rw [if_pos ⟨h1, h2⟩]
      · rw [if_neg (fun hh => h2 hh.2)]
        exact (J.G.dx_pos r).le
    · rw [if_neg (fun hh => h1 hh.1), if_neg h1]
  have hone : u k / p k * (p k / u k) = 1 := by
    rw [div_mul_div_comm, mul_comm (u k), div_self (mul_pos hk hu).ne']
  unfold JointGrid.colFrac
  refine ⟨mul_nonneg hcoef hsum_nn, ?_, fun hall => ?_, fun hnone => ?_⟩
  · calc u k / p k * _ ≤ u k / p k * (p k / u k) := mul_le_mul_of_nonneg_left hsum_le hcoef
      _ = 1 := hone
  · rw [← hone, hX]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h1 : J.rowLo k ≤ r.val ∧ r.val < J.rowHi k
    · rw [if_pos ⟨h1, hall r h1⟩, if_pos h1]
    · rw [if_neg (fun hh => h1 hh.1), if_neg h1]
  · rw [Finset.sum_eq_zero fun r _ => if_neg fun hh => hnone r hh.1 hh.2, mul_zero]

lemma JointGrid.preRow_as_sum {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ} (J : JointGrid A B p u v)
    (m : ℕ) (r : Fin J.G.R) :
    J.preRow m r = ∑ k ∈ univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k),
      (if k.val < m then u k else 0) := by
  unfold JointGrid.preRow
  rw [← Finset.sum_filter, Finset.filter_filter]

lemma JointGrid.preCol_as_sum {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ} (J : JointGrid A B p u v)
    (m : ℕ) (c : Fin J.G.C) :
    J.preCol m c = ∑ k ∈ univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k),
      (if k.val < m then v k else 0) := by
  unfold JointGrid.preCol
  rw [← Finset.sum_filter, Finset.filter_filter]

/-- Rows of the joint grid: monotone conditional progress. -/
lemma JointGrid.row_progress {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) (t : ℕ) (r r' : Fin J.G.R) (hrr : r ≤ r') :
    J.π.rowDone t r' / J.G.dx r' ≤ J.π.rowDone t r / J.G.dx r := by
  rw [J.rowDone_eq, J.rowDone_eq, mul_div_cancel_left₀ _ (J.G.dx_pos r').ne',
    mul_div_cancel_left₀ _ (J.G.dx_pos r).ne']
  by_cases hND : (univ.filter (fun k => 0 < p k ∧
      ∃ c : Fin J.G.R × Fin J.G.C, J.lab c.1 c.2 = some k ∧ t ≤ J.π.rank c)).Nonempty
  · obtain ⟨k0, hk0, hmin⟩ := Finset.exists_min_image _ id hND
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk0
    obtain ⟨hk0p, c0, hc0, hc0t⟩ := hk0
    have hdone : ∀ k, 0 < p k → k < k0 → ∀ c : Fin J.G.R × Fin J.G.C, J.lab c.1 c.2 = some k →
        J.π.rank c < t := by
      intro k hk hlt c hc
      by_contra hcon
      push Not at hcon
      have := hmin k (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hk, c, hc, hcon⟩)
      exact absurd hlt (not_lt.mpr this)
    have hnone : ∀ k, k0 < k → ∀ c : Fin J.G.R × Fin J.G.C, J.lab c.1 c.2 = some k → ¬ J.π.rank c < t := by
      intro k hlt c hc hct
      have := (J.rank_spec c0 c k0 k hc0 hc).2 (Or.inl hlt)
      omega
    have hb := fun r => J.rowFrac_bounds h t hk0p r
    have hu0 := h.hu.1.1 k0
    have hsplit : ∀ r : Fin J.G.R,
        (∑ k ∈ univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k), u k * J.rowFrac t k r) =
        J.preRow k0.val r + (if k0 ∈ univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k)
          then u k0 * J.rowFrac t k0 r else 0) := by
      intro r
      have hpt : ∀ k ∈ univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k),
          u k * J.rowFrac t k r =
          (if k.val < k0.val then u k else 0) + (if k = k0 then u k0 * J.rowFrac t k0 r else 0) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rcases lt_trichotomy k k0 with hlt | heq | hgt
        · have h1 := (J.rowFrac_bounds h t hk.1 r).2.2.1 (fun q hq => hdone k hk.1 hlt (r, q)
            ((J.lab_spec _ _ _).2 ⟨hk.1, hk.2.1, hk.2.2, hq.1, hq.2⟩))
          rw [h1, if_pos (show k.val < k0.val from hlt), if_neg (ne_of_lt hlt)]
          ring
        · rw [heq, if_neg (lt_irrefl _), if_pos rfl]
          ring
        · have h0 := (J.rowFrac_bounds h t hk.1 r).2.2.2 (fun q hq => hnone k hgt (r, q)
            ((J.lab_spec _ _ _).2 ⟨hk.1, hk.2.1, hk.2.2, hq.1, hq.2⟩))
          rw [h0, if_neg (show ¬ k.val < k0.val from fun hh => lt_asymm hgt hh), if_neg (ne_of_gt hgt)]
          ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', J.preRow_as_sum]
    have hpost : ∀ r : Fin J.G.R, J.preRow (k0.val + 1) r = J.preRow k0.val r +
        (if k0 ∈ univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k) then u k0 else 0) := by
      intro r
      rw [J.preRow_as_sum, J.preRow_as_sum, ← Finset.sum_ite_eq', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases lt_trichotomy k k0 with hlt | heq | hgt
      · rw [if_pos (show k.val < k0.val + 1 by have : k.val < k0.val := hlt; omega),
          if_pos (show k.val < k0.val from hlt), if_neg (ne_of_lt hlt)]
        ring
      · rw [heq, if_pos (Nat.lt_succ_self _), if_neg (lt_irrefl _), if_pos rfl]
        ring
      · have : k0.val < k.val := hgt
        rw [if_neg (show ¬ k.val < k0.val + 1 by omega), if_neg (show ¬ k.val < k0.val by omega),
          if_neg (ne_of_gt hgt)]
        ring
    rw [hsplit r, hsplit r']
    have hpre := J.preRow_anti h k0.val r r' hrr
    have hpost' := J.preRow_anti h (k0.val + 1) r r' hrr
    rw [hpost r, hpost r'] at hpost'
    by_cases h1 : k0 ∈ univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ r'.val ∧ r'.val < J.rowHi k)
    · by_cases h0 : k0 ∈ univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k)
      · rw [if_pos h1, if_pos h0]
        have h1' := h1
        have h0' := h0
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1' h0'
        have e0 := J.preRow_eq_start h r h0'
        have e1 := J.preRow_eq_start h r' h1'
        have hφ : J.rowFrac t k0 r' ≤ J.rowFrac t k0 r := by
          by_cases hex : ∃ q : Fin J.G.C, (J.colLo k0 ≤ q.val ∧ q.val < J.colHi k0) ∧ J.π.rank (r', q) < t
          · rcases eq_or_lt_of_le hrr with heq | hlt
            · rw [heq]
            · obtain ⟨q, hq, hqt⟩ := hex
              have hlq : J.lab r' q = some k0 :=
                (J.lab_spec _ _ _).2 ⟨hk0p, h1'.2.1, h1'.2.2, hq.1, hq.2⟩
              have hall : ∀ q'' : Fin J.G.C, J.colLo k0 ≤ q''.val ∧ q''.val < J.colHi k0 →
                  J.π.rank (r, q'') < t := by
                intro q'' hq''
                have hl'' : J.lab r q'' = some k0 :=
                  (J.lab_spec _ _ _).2 ⟨hk0p, h0'.2.1, h0'.2.2, hq''.1, hq''.2⟩
                have := (J.rank_spec (r, q'') (r', q) k0 k0 hl'' hlq).2 (Or.inr ⟨rfl, Or.inl hlt⟩)
                omega
              rw [(hb r).2.2.1 hall]
              exact (hb r').2.1
          · have hn : ∀ q : Fin J.G.C, J.colLo k0 ≤ q.val ∧ q.val < J.colHi k0 → ¬ J.π.rank (r', q) < t :=
              fun q hq hqt => hex ⟨q, hq, hqt⟩
            rw [(hb r').2.2.2 hn]
            exact (hb r).1
        have := mul_le_mul_of_nonneg_left hφ hu0
        linarith
      · rw [if_pos h1, if_neg h0]
        rw [if_pos h1, if_neg h0] at hpost'
        have := mul_le_mul_of_nonneg_left (hb r').2.1 hu0
        linarith
    · rw [if_neg h1]
      have : 0 ≤ (if k0 ∈ univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k)
          then u k0 * J.rowFrac t k0 r else 0) := by
        split_ifs
        · exact mul_nonneg hu0 (hb r).1
        · exact le_refl 0
      linarith
  · have hall : ∀ k, 0 < p k → ∀ c : Fin J.G.R × Fin J.G.C, J.lab c.1 c.2 = some k → J.π.rank c < t := by
      intro k hk c hc
      by_contra hcon
      push Not at hcon
      exact hND ⟨k, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hk, c, hc, hcon⟩⟩
    have hone : ∀ r : Fin J.G.R,
        (∑ k ∈ univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k), u k * J.rowFrac t k r) = 1 := by
      intro r
      rw [← J.rowSum_eq_one h r]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [(J.rowFrac_bounds h t hk.1 r).2.2.1 (fun q hq => hall k hk.1 (r, q)
        ((J.lab_spec _ _ _).2 ⟨hk.1, hk.2.1, hk.2.2, hq.1, hq.2⟩)), mul_one]
    rw [hone r, hone r']

/-- Columns of the joint grid: monotone conditional progress. -/
lemma JointGrid.col_progress {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) (t : ℕ) (c c' : Fin J.G.C) (hcc : c ≤ c') :
    J.π.colDone t c' / J.G.dy c' ≤ J.π.colDone t c / J.G.dy c := by
  rw [J.colDone_eq, J.colDone_eq, mul_div_cancel_left₀ _ (J.G.dy_pos c').ne',
    mul_div_cancel_left₀ _ (J.G.dy_pos c).ne']
  by_cases hND : (univ.filter (fun k => 0 < p k ∧
      ∃ x : Fin J.G.R × Fin J.G.C, J.lab x.1 x.2 = some k ∧ t ≤ J.π.rank x)).Nonempty
  · obtain ⟨k0, hk0, hmin⟩ := Finset.exists_min_image _ id hND
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk0
    obtain ⟨hk0p, c0, hc0, hc0t⟩ := hk0
    have hdone : ∀ k, 0 < p k → k < k0 → ∀ x : Fin J.G.R × Fin J.G.C, J.lab x.1 x.2 = some k →
        J.π.rank x < t := by
      intro k hk hlt x hx
      by_contra hcon
      push Not at hcon
      have := hmin k (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hk, x, hx, hcon⟩)
      exact absurd hlt (not_lt.mpr this)
    have hnone : ∀ k, k0 < k → ∀ x : Fin J.G.R × Fin J.G.C, J.lab x.1 x.2 = some k → ¬ J.π.rank x < t := by
      intro k hlt x hx hxt
      have := (J.rank_spec c0 x k0 k hc0 hx).2 (Or.inl hlt)
      omega
    have hb := fun c => J.colFrac_bounds h t hk0p c
    have hv0 := h.hv.1.1 k0
    have hsplit : ∀ c : Fin J.G.C,
        (∑ k ∈ univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k), v k * J.colFrac t k c) =
        J.preCol k0.val c + (if k0 ∈ univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k)
          then v k0 * J.colFrac t k0 c else 0) := by
      intro c
      have hpt : ∀ k ∈ univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k),
          v k * J.colFrac t k c =
          (if k.val < k0.val then v k else 0) + (if k = k0 then v k0 * J.colFrac t k0 c else 0) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rcases lt_trichotomy k k0 with hlt | heq | hgt
        · have h1 := (J.colFrac_bounds h t hk.1 c).2.2.1 (fun r hr => hdone k hk.1 hlt (r, c)
            ((J.lab_spec _ _ _).2 ⟨hk.1, hr.1, hr.2, hk.2.1, hk.2.2⟩))
          rw [h1, if_pos (show k.val < k0.val from hlt), if_neg (ne_of_lt hlt)]
          ring
        · rw [heq, if_neg (lt_irrefl _), if_pos rfl]
          ring
        · have h0 := (J.colFrac_bounds h t hk.1 c).2.2.2 (fun r hr => hnone k hgt (r, c)
            ((J.lab_spec _ _ _).2 ⟨hk.1, hr.1, hr.2, hk.2.1, hk.2.2⟩))
          rw [h0, if_neg (show ¬ k.val < k0.val from fun hh => lt_asymm hgt hh), if_neg (ne_of_gt hgt)]
          ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', J.preCol_as_sum]
    have hpost : ∀ c : Fin J.G.C, J.preCol (k0.val + 1) c = J.preCol k0.val c +
        (if k0 ∈ univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k) then v k0 else 0) := by
      intro c
      rw [J.preCol_as_sum, J.preCol_as_sum, ← Finset.sum_ite_eq', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases lt_trichotomy k k0 with hlt | heq | hgt
      · rw [if_pos (show k.val < k0.val + 1 by have : k.val < k0.val := hlt; omega),
          if_pos (show k.val < k0.val from hlt), if_neg (ne_of_lt hlt)]
        ring
      · rw [heq, if_pos (Nat.lt_succ_self _), if_neg (lt_irrefl _), if_pos rfl]
        ring
      · have : k0.val < k.val := hgt
        rw [if_neg (show ¬ k.val < k0.val + 1 by omega), if_neg (show ¬ k.val < k0.val by omega),
          if_neg (ne_of_gt hgt)]
        ring
    rw [hsplit c, hsplit c']
    have hpre := J.preCol_anti h k0.val c c' hcc
    have hpost' := J.preCol_anti h (k0.val + 1) c c' hcc
    rw [hpost c, hpost c'] at hpost'
    by_cases h1 : k0 ∈ univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ c'.val ∧ c'.val < J.colHi k)
    · by_cases h0 : k0 ∈ univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k)
      · rw [if_pos h1, if_pos h0]
        have h1' := h1
        have h0' := h0
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1' h0'
        have e0 := J.preCol_eq_start h c h0'
        have e1 := J.preCol_eq_start h c' h1'
        have hφ : J.colFrac t k0 c' ≤ J.colFrac t k0 c := by
          unfold JointGrid.colFrac
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_)
            (div_pos (h.hu.1.2.1 k0 hk0p) hk0p).le
          by_cases hr : J.rowLo k0 ≤ r.val ∧ r.val < J.rowHi k0
          · by_cases h2 : J.π.rank (r, c') < t
            · have h3 : J.π.rank (r, c) < t := by
                rcases eq_or_lt_of_le hcc with heq | hlt
                · rw [heq]
                  exact h2
                · have hl : J.lab r c = some k0 := (J.lab_spec _ _ _).2 ⟨hk0p, hr.1, hr.2, h0'.2.1, h0'.2.2⟩
                  have hl' : J.lab r c' = some k0 :=
                    (J.lab_spec _ _ _).2 ⟨hk0p, hr.1, hr.2, h1'.2.1, h1'.2.2⟩
                  have := (J.rank_spec (r, c) (r, c') k0 k0 hl hl').2 (Or.inr ⟨rfl, Or.inr ⟨rfl, hlt⟩⟩)
                  omega
              rw [if_pos ⟨hr, h2⟩, if_pos ⟨hr, h3⟩]
            · rw [if_neg (fun hh => h2 hh.2)]
              split_ifs
              · exact (J.G.dx_pos r).le
              · exact le_refl 0
          · rw [if_neg (fun hh => hr hh.1), if_neg (fun hh => hr hh.1)]
        have := mul_le_mul_of_nonneg_left hφ hv0
        linarith
      · rw [if_pos h1, if_neg h0]
        rw [if_pos h1, if_neg h0] at hpost'
        have := mul_le_mul_of_nonneg_left (hb c').2.1 hv0
        linarith
    · rw [if_neg h1]
      have : 0 ≤ (if k0 ∈ univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k)
          then v k0 * J.colFrac t k0 c else 0) := by
        split_ifs
        · exact mul_nonneg hv0 (hb c).1
        · exact le_refl 0
      linarith
  · have hall : ∀ k, 0 < p k → ∀ x : Fin J.G.R × Fin J.G.C, J.lab x.1 x.2 = some k → J.π.rank x < t := by
      intro k hk x hx
      by_contra hcon
      push Not at hcon
      exact hND ⟨k, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hk, x, hx, hcon⟩⟩
    have hone : ∀ c : Fin J.G.C,
        (∑ k ∈ univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k), v k * J.colFrac t k c) = 1 := by
      intro c
      rw [← J.colSum_eq_one h c]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [(J.colFrac_bounds h t hk.1 c).2.2.1 (fun r hr => hall k hk.1 (r, c)
        ((J.lab_spec _ _ _).2 ⟨hk.1, hr.1, hr.2, hk.2.1, hk.2.2⟩)), mul_one]
    rw [hone c, hone c']

/-- Cutting `[0,1]` at a finite set of points: positive widths summing to one, every point a vertex. -/
lemma subdivision (E : Finset ℝ) (h0 : (0 : ℝ) ∈ E) (h1 : (1 : ℝ) ∈ E) (hE : ∀ z ∈ E, 0 ≤ z ∧ z ≤ 1) :
    ∃ (n : ℕ) (d : Fin n → ℝ) (idx : ℝ → ℕ), (∀ r, 0 < d r) ∧ (∑ r, d r = 1) ∧
      ∀ z ∈ E, idx z ≤ n ∧ (∑ r : Fin n, if r.val < idx z then d r else 0) = z := by
  obtain ⟨K, hK⟩ : ∃ K, E.card = K := ⟨_, rfl⟩
  have hK2 : 2 ≤ K := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ E := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz
      · rw [hz]; exact h0
      · rw [hz]; exact h1
    have h2 : ({0, 1} : Finset ℝ).card = 2 := Finset.card_pair zero_ne_one
    have := Finset.card_le_card hsub
    omega
  obtain ⟨e, he⟩ : ∃ e : Fin K ↪o ℝ, e = E.orderEmbOfFin hK := ⟨_, rfl⟩
  have e0 : e ⟨0, by omega⟩ = 0 := by
    rw [he, Finset.orderEmbOfFin_zero hK (by omega)]
    exact le_antisymm (Finset.min'_le E 0 h0) (Finset.le_min' E _ 0 fun z hz => (hE z hz).1)
  have elast : e ⟨K - 1, by omega⟩ = 1 := by
    rw [he, Finset.orderEmbOfFin_last hK (by omega)]
    exact le_antisymm (Finset.max'_le E _ 1 fun z hz => (hE z hz).2) (Finset.le_max' E 1 h1)
  obtain ⟨d, hd⟩ : ∃ d : Fin (K - 1) → ℝ, ∀ r : Fin (K - 1),
      d r = e ⟨r.val + 1, by have := r.isLt; omega⟩ - e ⟨r.val, by have := r.isLt; omega⟩ :=
    ⟨_, fun _ => rfl⟩
  have hdpos : ∀ r, 0 < d r := fun r => by
    rw [hd]
    exact sub_pos.mpr (e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))
  have tele : ∀ k, (hk : k ≤ K - 1) →
      (∑ r : Fin (K - 1), if r.val < k then d r else 0) = e ⟨k, by omega⟩ - e ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hsplit : ∀ r : Fin (K - 1), (if r.val < k + 1 then d r else 0) =
          (if r.val < k then d r else 0) + (if r = ⟨k, by omega⟩ then d r else 0) := by
        intro r
        by_cases h1 : r.val < k
        · have : r ≠ ⟨k, by omega⟩ := fun hh => by rw [hh] at h1; exact lt_irrefl _ h1
          rw [if_pos (show r.val < k + 1 by omega), if_pos h1, if_neg this, add_zero]
        · by_cases h2 : r.val = k
          · have : r = ⟨k, by omega⟩ := Fin.ext h2
            rw [if_pos (show r.val < k + 1 by omega), if_neg h1, if_pos this, zero_add]
          · have : r ≠ ⟨k, by omega⟩ := fun hh => h2 (by rw [hh])
            rw [if_neg (show ¬ r.val < k + 1 by omega), if_neg h1, if_neg this, add_zero]
      rw [Finset.sum_congr rfl fun r _ => hsplit r, Finset.sum_add_distrib, ih (by omega),
        Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true]
      rw [hd]
      ring
  refine ⟨K - 1, d, fun z => if hz : z ∈ E then ((E.orderIsoOfFin hK).symm ⟨z, hz⟩).val else 0,
    hdpos, ?_, ?_⟩
  · have h := tele (K - 1) le_rfl
    rw [elast, e0, sub_zero] at h
    rw [← h]
    exact Finset.sum_congr rfl fun r _ => (if_pos r.isLt).symm
  · intro z hz
    have hk := ((E.orderIsoOfFin hK).symm ⟨z, hz⟩).isLt
    have hez : e ((E.orderIsoOfFin hK).symm ⟨z, hz⟩) = z := by
      rw [he, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    simp only [dif_pos hz]
    refine ⟨by omega, ?_⟩
    rw [tele _ (by omega), e0, sub_zero]
    exact hez

lemma sum_gap {n : ℕ} (d : Fin n → ℝ) (hd : ∀ r, 0 < d r) {b a : ℕ} (hba : b < a) (hb : b < n) :
    d ⟨b, hb⟩ ≤ (∑ r : Fin n, if r.val < a then d r else 0) - ∑ r : Fin n, if r.val < b then d r else 0 := by
  rw [← Finset.sum_sub_distrib]
  have h1 := Finset.single_le_sum
    (f := fun r : Fin n => (if r.val < a then d r else 0) - (if r.val < b then d r else 0))
    (fun r _ => by
      have := hd r
      split_ifs <;> first | (exfalso; omega) | linarith)
    (Finset.mem_univ ⟨b, hb⟩)
  simp only [if_pos hba, lt_self_iff_false, if_false, sub_zero] at h1
  exact h1

lemma mix_lt {M a b a' b' : ℕ} (hb : b < M) (hb' : b' < M) :
    a * M + b < a' * M + b' ↔ a < a' ∨ (a = a' ∧ b < b') := by
  have key : ∀ x y, x < y → ∀ c c', c < M → x * M + c < y * M + c' := by
    intro x y hxy c c' hc
    calc x * M + c < x * M + M := by omega
      _ = (x + 1) * M := by ring
      _ ≤ y * M := Nat.mul_le_mul_right M hxy
      _ ≤ y * M + c' := Nat.le_add_right _ _
  constructor
  · intro hlt
    rcases lt_trichotomy a a' with h1 | h1 | h1
    · exact Or.inl h1
    · subst h1
      exact Or.inr ⟨rfl, by omega⟩
    · have := key a' a h1 b' b hb'
      omega
  · rintro (h1 | ⟨h1, h2⟩)
    · exact key a a' h1 b b' hb
    · subst h1
      omega

lemma mix_eq {M a b a' b' : ℕ} (hb : b < M) (hb' : b' < M) :
    a * M + b = a' * M + b' ↔ a = a' ∧ b = b' := by
  constructor
  · intro he
    rcases lt_trichotomy a a' with h1 | h1 | h1
    · have := (mix_lt hb hb').2 (Or.inl h1)
      omega
    · subst h1
      exact ⟨rfl, by omega⟩
    · have := (mix_lt hb' hb).2 (Or.inl h1)
      omega
  · rintro ⟨rfl, rfl⟩
    rfl

lemma chainStart_add_le (R : FwdOrder N) (w : Fin N → ℝ) (hw : ∀ s, IsQChain R.rel s → ∑ j ∈ s, w j ≤ 1)
    (i : Fin N) : chainStart R.rel w i + w i ≤ 1 := by
  obtain ⟨C, hC, hCi, hCs⟩ := chainStart_attained R.rel w i
  have hiC : i ∉ C := fun hi => lt_irrefl _ (R.fwd _ _ (hCi i hi))
  have hch : IsQChain R.rel (insert i C) := by
    intro a ha b hb hab
    rw [Finset.mem_insert] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · subst ha hb
      exact absurd hab (lt_irrefl _)
    · subst ha
      exact absurd (R.fwd _ _ (hCi b hb)) (not_lt.mpr hab.le)
    · subst hb
      exact hCi a ha
    · exact hC a ha b hb hab
  have := hw _ hch
  rw [Finset.sum_insert hiC, hCs] at this
  linarith

/-- **Both conditional margins are one** for every joint grid (filling). -/
lemma JointGrid.margins {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) : J.G.Margins1 := by
  obtain ⟨T, hT⟩ : ∃ T, ∀ x : Fin J.G.R × Fin J.G.C, J.π.rank x < T :=
    ⟨Finset.univ.sup J.π.rank + 1, fun x => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ x))⟩
  constructor
  · intro r
    have e1 := J.rowDone_eq T r
    have e2 : J.π.rowDone T r = ∑ j, J.G.a r j := by
      unfold Processing.rowDone
      exact Finset.sum_congr rfl fun j _ => if_pos (hT (r, j))
    have e3 : (∑ k ∈ univ.filter (fun k => 0 < p k ∧ J.rowLo k ≤ r.val ∧ r.val < J.rowHi k),
        u k * J.rowFrac T k r) = 1 := by
      rw [← J.rowSum_eq_one h r]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [(J.rowFrac_bounds h T hk.1 r).2.2.1 (fun q _ => hT (r, q)), mul_one]
    rw [← e2, e1, e3, mul_one]
  · intro c
    have e1 := J.colDone_eq T c
    have e2 : J.π.colDone T c = ∑ i, J.G.a i c := by
      unfold Processing.colDone
      exact Finset.sum_congr rfl fun i _ => if_pos (hT (i, c))
    have e3 : (∑ k ∈ univ.filter (fun k => 0 < p k ∧ J.colLo k ≤ c.val ∧ c.val < J.colHi k),
        v k * J.colFrac T k c) = 1 := by
      rw [← J.colSum_eq_one h c]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [(J.colFrac_bounds h T hk.1 c).2.2.1 (fun r _ => hT (r, c)), mul_one]
    rw [← e2, e1, e3, mul_one]

/-- **M2-construct.** The joint grid exists.
Informal (§3 'Tilings', 'The joint grid'):
* by `optimizer_compl`, `p/u` is optimal for `Ā` and `p/v` for `B̄`;
* tile `i` of the `A`-tiling is `[chainStart A u i, +u_i) × [chainStart Ā (p/u) i, +p_i/u_i)`;
* chronological pairs are separated in one axis (they lie in `A` or `Ā`), and the areas sum to one, so the
  tiles fill the unit square;
* the joint rectangles are disjoint because every chronological pair lies in `Ā` or `B̄` (`A ∩ B = ∅`);
* row margin: the rectangles over a point `x` contribute `u_i` each, summing to the height of the
  `A`-tiling fibre over `x`, which is 1.
Subdivide at all endpoints. -/
theorem jointGrid_exists (A B : FwdOrder N) (p : Mass N) (u v : Fin N → ℝ)
    (h : Setting A B p u v) : ∃ J : JointGrid A B p u v, J.G.Margins1 := by
  have htot : 0 < total p := by rw [h.htot]; exact one_pos
  have hfA : ∀ s, IsQChain (compl A.rel) s → ∑ j ∈ s, p j / u j ≤ 1 := by
    intro s hs
    have h2 : ∑ j ∈ s, (if 0 < p j then p j / (total p * u j) else 0) ≤ 1 :=
      (optimizer_compl A h.hA p h.hp htot u h.hu).1.2.2 s hs
    calc ∑ j ∈ s, p j / u j = ∑ j ∈ s, (if 0 < p j then p j / (total p * u j) else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with hp
          · rw [h.htot, one_mul]
          · rw [le_antisymm (not_lt.mp hp) (h.hp j), zero_div]
      _ ≤ 1 := h2
  have hfB : ∀ s, IsQChain (compl B.rel) s → ∑ j ∈ s, p j / v j ≤ 1 := by
    intro s hs
    have h2 : ∑ j ∈ s, (if 0 < p j then p j / (total p * v j) else 0) ≤ 1 :=
      (optimizer_compl B h.hB p h.hp htot v h.hv).1.2.2 s hs
    calc ∑ j ∈ s, p j / v j = ∑ j ∈ s, (if 0 < p j then p j / (total p * v j) else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with hp
          · rw [h.htot, one_mul]
          · rw [le_antisymm (not_lt.mp hp) (h.hp j), zero_div]
      _ ≤ 1 := h2
  obtain ⟨x0, hx0⟩ : ∃ f : Fin N → ℝ, ∀ i, f i = chainStart (compl A.rel) (fun j => p j / u j) i :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨y0, hy0⟩ : ∃ f : Fin N → ℝ, ∀ i, f i = chainStart (compl B.rel) (fun j => p j / v j) i :=
    ⟨_, fun _ => rfl⟩
  have hx0nn : ∀ i, 0 ≤ x0 i := fun i => by rw [hx0]; exact chainStart_nonneg _ _ i
  have hy0nn : ∀ i, 0 ≤ y0 i := fun i => by rw [hy0]; exact chainStart_nonneg _ _ i
  have hx1le : ∀ i, x0 i + p i / u i ≤ 1 := fun i => by
    rw [hx0]; exact chainStart_add_le (complOrder A h.hA) (fun j => p j / u j) hfA i
  have hy1le : ∀ i, y0 i + p i / v i ≤ 1 := fun i => by
    rw [hy0]; exact chainStart_add_le (complOrder B h.hB) (fun j => p j / v j) hfB i
  have hwA : ∀ i, 0 ≤ p i / u i := fun i => div_nonneg (h.hp i) (h.hu.1.1 i)
  have hwB : ∀ i, 0 ≤ p i / v i := fun i => div_nonneg (h.hp i) (h.hv.1.1 i)
  obtain ⟨EX, hEXd⟩ : ∃ E : Finset ℝ, E = insert 0 (insert 1
      ((univ.filter (fun i => 0 < p i)).image x0 ∪
       (univ.filter (fun i => 0 < p i)).image (fun i => x0 i + p i / u i))) := ⟨_, rfl⟩
  obtain ⟨EY, hEYd⟩ : ∃ E : Finset ℝ, E = insert 0 (insert 1
      ((univ.filter (fun i => 0 < p i)).image y0 ∪
       (univ.filter (fun i => 0 < p i)).image (fun i => y0 i + p i / v i))) := ⟨_, rfl⟩
  have hEX : ∀ z ∈ EX, 0 ≤ z ∧ z ≤ 1 := by
    intro z hz
    rw [hEXd] at hz
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hz
    rcases hz with hz | hz | ⟨i, -, hz⟩ | ⟨i, -, hz⟩ <;> subst hz
    · exact ⟨le_refl _, zero_le_one⟩
    · exact ⟨zero_le_one, le_refl _⟩
    · exact ⟨hx0nn i, by linarith [hx1le i, hwA i]⟩
    · exact ⟨by linarith [hx0nn i, hwA i], hx1le i⟩
  have hEY : ∀ z ∈ EY, 0 ≤ z ∧ z ≤ 1 := by
    intro z hz
    rw [hEYd] at hz
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hz
    rcases hz with hz | hz | ⟨i, -, hz⟩ | ⟨i, -, hz⟩ <;> subst hz
    · exact ⟨le_refl _, zero_le_one⟩
    · exact ⟨zero_le_one, le_refl _⟩
    · exact ⟨hy0nn i, by linarith [hy1le i, hwB i]⟩
    · exact ⟨by linarith [hy0nn i, hwB i], hy1le i⟩
  have hmx0 : ∀ i, 0 < p i → x0 i ∈ EX := fun i hi => by
    rw [hEXd]
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))
  have hmx1 : ∀ i, 0 < p i → x0 i + p i / u i ∈ EX := fun i hi => by
    rw [hEXd]
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩))
  have hmy0 : ∀ i, 0 < p i → y0 i ∈ EY := fun i hi => by
    rw [hEYd]
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))
  have hmy1 : ∀ i, 0 < p i → y0 i + p i / v i ∈ EY := fun i hi => by
    rw [hEYd]
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩))
  have h0X : (0 : ℝ) ∈ EX := by rw [hEXd]; exact Finset.mem_insert_self _ _
  have h1X : (1 : ℝ) ∈ EX := by rw [hEXd]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have h0Y : (0 : ℝ) ∈ EY := by rw [hEYd]; exact Finset.mem_insert_self _ _
  have h1Y : (1 : ℝ) ∈ EY := by rw [hEYd]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  obtain ⟨nX, dX, idxX, hdX, hsX, hidxX⟩ := subdivision EX h0X h1X hEX
  obtain ⟨nY, dY, idxY, hdY, hsY, hidxY⟩ := subdivision EY h0Y h1Y hEY
  have monoX : ∀ z ∈ EX, ∀ z' ∈ EX, z ≤ z' → idxX z ≤ idxX z' := by
    intro z hz z' hz' hzz
    by_contra hc
    push Not at hc
    have hlt : idxX z' < nX := lt_of_lt_of_le hc (hidxX z hz).1
    have g := sum_gap dX hdX hc hlt
    rw [(hidxX z hz).2, (hidxX z' hz').2] at g
    linarith [hdX ⟨idxX z', hlt⟩]
  have monoY : ∀ z ∈ EY, ∀ z' ∈ EY, z ≤ z' → idxY z ≤ idxY z' := by
    intro z hz z' hz' hzz
    by_contra hc
    push Not at hc
    have hlt : idxY z' < nY := lt_of_lt_of_le hc (hidxY z hz).1
    have g := sum_gap dY hdY hc hlt
    rw [(hidxY z hz).2, (hidxY z' hz').2] at g
    linarith [hdY ⟨idxY z', hlt⟩]
  obtain ⟨P, hP⟩ : ∃ P : Fin N → ℕ → ℕ → Prop, ∀ i r c, P i r c ↔
      (0 < p i ∧ idxX (x0 i) ≤ r ∧ r < idxX (x0 i + p i / u i) ∧
        idxY (y0 i) ≤ c ∧ c < idxY (y0 i + p i / v i)) := ⟨_, fun _ _ _ => Iff.rfl⟩
  have no2 : ∀ i j r c, P i r c → P j r c → i < j → False := by
    intro i j r c hi hj hlt
    rw [hP] at hi hj
    by_cases hA : A.rel i j
    · have hB : ¬ B.rel i j := fun hB => h.disj i j ⟨hA, hB⟩
      have hs : chainStart (compl B.rel) (fun l => p l / v l) i + p i / v i ≤
          chainStart (compl B.rel) (fun l => p l / v l) j := chainStart_step (complOrder B h.hB) _ ⟨hlt, hB⟩
      rw [← hy0, ← hy0] at hs
      have := monoY _ (hmy1 i hi.1) _ (hmy0 j hj.1) hs
      omega
    · have hs : chainStart (compl A.rel) (fun l => p l / u l) i + p i / u i ≤
          chainStart (compl A.rel) (fun l => p l / u l) j := chainStart_step (complOrder A h.hA) _ ⟨hlt, hA⟩
      rw [← hx0, ← hx0] at hs
      have := monoX _ (hmx1 i hi.1) _ (hmx0 j hj.1) hs
      omega
  have uniq : ∀ i j r c, P i r c → P j r c → i = j := by
    intro i j r c hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact no2 i j r c hi hj hlt
    · exact no2 j i r c hj hi hlt
  obtain ⟨lab0, hlab0⟩ : ∃ lab0 : Fin nX → Fin nY → Option (Fin N),
      ∀ r c i, lab0 r c = some i ↔ P i r.val c.val := by
    refine ⟨fun r c => if hex : ∃ i, P i r.val c.val then some hex.choose else none, fun r c i => ?_⟩
    constructor
    · intro hl
      dsimp only at hl
      split_ifs at hl with hex
      have := Option.some_injective _ hl
      rw [← this]
      exact hex.choose_spec
    · intro hi
      dsimp only
      rw [dif_pos ⟨i, hi⟩]
      exact congrArg some (uniq _ _ _ _ (Exists.choose_spec (⟨i, hi⟩ : ∃ i, P i r.val c.val)) hi)
  obtain ⟨lev, hlev⟩ : ∃ lev : Fin nX × Fin nY → ℕ, ∀ x i, lab0 x.1 x.2 = some i → lev x = i.val :=
    ⟨fun x => match lab0 x.1 x.2 with
      | some i => i.val
      | none => N, fun x i hx => by simp only [hx]⟩
  have hinj : Function.Injective (fun x : Fin nX × Fin nY => (lev x * nX + x.1.val) * nY + x.2.val) := by
    intro x y hxy
    have h1 := (mix_eq x.2.isLt y.2.isLt).1 hxy
    have h2 := (mix_eq x.1.isLt y.1.isLt).1 h1.1
    exact Prod.ext (Fin.ext h2.2) (Fin.ext h1.2)
  let G : Grid :=
    { R := nX, C := nY, dx := dX, dy := dY,
      a := fun r c => match lab0 r c with
        | some i => u i * v i / p i * dX r * dY c
        | none => 0,
      dx_pos := hdX, dy_pos := hdY,
      a_nonneg := fun r c => by
        rcases lab0 r c with _ | i
        · exact le_refl 0
        · exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (h.hu.1.1 i) (h.hv.1.1 i)) (h.hp i))
            (hdX r).le) (hdY c).le }
  let J : JointGrid A B p u v :=
    { G := G, lab := lab0,
      rowLo := fun i => idxX (x0 i), rowHi := fun i => idxX (x0 i + p i / u i),
      colLo := fun i => idxY (y0 i), colHi := fun i => idxY (y0 i + p i / v i),
      lab_spec := fun r c i => (hlab0 r c i).trans (hP i r.val c.val),
      mass_spec := fun r c => rfl,
      row_start := fun i hi => by
        rw [← hx0]
        exact (hidxX (x0 i) (hmx0 i hi)).2,
      row_len := fun i hi => by
        change (∑ r : Fin nX, if r.val < idxX (x0 i + p i / u i) then dX r else 0) -
          (∑ r : Fin nX, if r.val < idxX (x0 i) then dX r else 0) = p i / u i
        rw [(hidxX _ (hmx1 i hi)).2, (hidxX _ (hmx0 i hi)).2]
        ring,
      col_start := fun i hi => by
        rw [← hy0]
        exact (hidxY (y0 i) (hmy0 i hi)).2,
      col_len := fun i hi => by
        change (∑ c : Fin nY, if c.val < idxY (y0 i + p i / v i) then dY c else 0) -
          (∑ c : Fin nY, if c.val < idxY (y0 i) then dY c else 0) = p i / v i
        rw [(hidxY _ (hmy1 i hi)).2, (hidxY _ (hmy0 i hi)).2]
        ring,
      side_one := hsX,
      side_one' := hsY,
      π := ⟨fun x => (lev x * nX + x.1.val) * nY + x.2.val, hinj⟩,
      rank_spec := fun c c' i i' hc hc' => by
        change (lev c * nX + c.1.val) * nY + c.2.val < (lev c' * nX + c'.1.val) * nY + c'.2.val ↔ _
        rw [hlev c i hc, hlev c' i' hc', mix_lt (show c.2.val < nY from c.2.isLt)
          (show c'.2.val < nY from c'.2.isLt), mix_lt (show c.1.val < nX from c.1.isLt)
          (show c'.1.val < nX from c'.1.isLt), mix_eq (show c.1.val < nX from c.1.isLt)
          (show c'.1.val < nX from c'.1.isLt)]
        simp only [Fin.lt_def, Fin.ext_iff]
        tauto }
  exact ⟨J, JointGrid.margins h J⟩

/-- **M2a. Coordinatewise precedence.**
Informal: if a cell of label `i` is weakly before a cell of a different label `i' < i` in both indices,
then neither `Ā` nor `B̄` can order `i' , i` (a complement comparison puts the whole earlier interval
strictly before the later one in that axis), so `i' < i` is in both `A` and `B`, contradicting
disjointness. Inside one rectangle it holds by the row-then-column order. -/
theorem JointGrid.precedence {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) : J.π.Precedence := by
  intro c c' hc hc' hne h1 h2
  obtain ⟨i, hi⟩ := J.lab_of_occ c hc
  obtain ⟨i', hi'⟩ := J.lab_of_occ c' hc'
  rw [J.rank_spec c c' i i' hi hi']
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact Or.inl hlt
  · subst heq
    refine Or.inr ⟨rfl, ?_⟩
    rcases h1.lt_or_eq with h1' | h1'
    · exact Or.inl h1'
    · refine Or.inr ⟨h1', lt_of_le_of_ne h2 ?_⟩
      intro h2'
      exact hne (Prod.ext h1' h2')
  · exfalso
    obtain ⟨hpi, hlo, -, hclo, -⟩ := (J.lab_spec _ _ _).1 hi
    obtain ⟨hpi', -, hhi', -, hchi'⟩ := (J.lab_spec _ _ _).1 hi'
    have h1v : c.1.val ≤ c'.1.val := h1
    have h2v : c.2.val ≤ c'.2.val := h2
    by_cases hA : A.rel i' i
    · have hB : ¬ B.rel i' i := fun hB => h.disj i' i ⟨hA, hB⟩
      have hle := J.colHi_le_colLo h ⟨hgt, hB⟩ hpi' hpi (lt_of_le_of_lt hclo c.2.isLt)
      omega
    · have hle := J.rowHi_le_rowLo h ⟨hgt, hA⟩ hpi' hpi (lt_of_le_of_lt hlo c.1.isLt)
      omega

/-- **M2b. Monotone conditional progress.**
Informal: before and after each label the processed conditional masses equal the completed-height
profiles of the two tilings, which are nonincreasing (chronological prefixes are down-sets). Before a
label its active interval has constant height; inside the label, filled rows precede the partial row,
which adds mass to a prefix of columns. At the exterior boundary the progress lies between the ordered
pre- and post-profiles. -/
theorem JointGrid.progress {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) : J.π.Progress := by
  intro t
  exact ⟨fun r r' hrr => J.row_progress h t r r' hrr, fun c c' hcc => J.col_progress h t c c' hcc⟩

/-- **M2c. Births are exactly the first cells of common minima.** Consequently the birth sum is the left
side of (3).
Informal (Appendix A.4): a common minimum has vertical start 0 in both tilings, so its first cell is a
birth. The rectangle's other cells share a visited row or column. A label with a predecessor in `A` (or
`B`) has positive start in that tiling, so every active lane on that axis already has progress. -/
theorem JointGrid.birthSum_eq {A B : FwdOrder N} {p : Mass N} {u v : Fin N → ℝ}
    (h : Setting A B p u v) (J : JointGrid A B p u v) :
    J.π.birthSum = ∑ i ∈ univ.filter (fun i => IsCommonMin A.rel B.rel p i), p i / (u i * v i) := by
  unfold Processing.birthSum
  symm
  refine Finset.sum_bij (fun i hi => ((⟨J.rowLo i, (J.row_pos h (Finset.mem_filter.1 hi).2.1).2⟩ : Fin J.G.R),
      (⟨J.colLo i, (J.col_pos h (Finset.mem_filter.1 hi).2.1).2⟩ : Fin J.G.C))) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, J.first_is_birth h (Finset.mem_filter.1 hi).2 _ rfl rfl⟩
  · intro i₁ h₁ i₂ h₂ heq
    have hp1 := (Finset.mem_filter.1 h₁).2.1
    have hp2 := (Finset.mem_filter.1 h₂).2.1
    have e1 : J.lab ⟨J.rowLo i₁, (J.row_pos h hp1).2⟩ ⟨J.colLo i₁, (J.col_pos h hp1).2⟩ = some i₁ :=
      (J.lab_spec _ _ _).2 ⟨hp1, le_refl _, (J.row_pos h hp1).1, le_refl _, (J.col_pos h hp1).1⟩
    have e2 : J.lab ⟨J.rowLo i₂, (J.row_pos h hp2).2⟩ ⟨J.colLo i₂, (J.col_pos h hp2).2⟩ = some i₂ :=
      (J.lab_spec _ _ _).2 ⟨hp2, le_refl _, (J.row_pos h hp2).1, le_refl _, (J.col_pos h hp2).1⟩
    obtain ⟨ha, hb⟩ := Prod.mk.inj heq
    rw [ha, hb, e2] at e1
    exact (Option.some_injective _ e1).symm
  · intro c hc
    have hb := (Finset.mem_filter.1 hc).2
    obtain ⟨i, hi⟩ := J.lab_of_occ c hb.1
    obtain ⟨h1, h2⟩ := J.birth_is_first h hb hi
    have hpi := ((J.lab_spec _ _ _).1 hi).1
    have hcm : IsCommonMin A.rel B.rel p i :=
      ⟨hpi, fun j hpj => ⟨fun hA => J.no_birth_of_predA h hb hi hpj hA,
        fun hB => J.no_birth_of_predB h hb hi hpj hB⟩⟩
    refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcm⟩, ?_⟩
    exact Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)
  · intro i hi
    have hpi := (Finset.mem_filter.1 hi).2.1
    have hl : J.lab ⟨J.rowLo i, (J.row_pos h hpi).2⟩ ⟨J.colLo i, (J.col_pos h hpi).2⟩ = some i :=
      (J.lab_spec _ _ _).2 ⟨hpi, le_refl _, (J.row_pos h hpi).1, le_refl _, (J.col_pos h hpi).1⟩
    have hu := (h.hu.1.2.1 i hpi).ne'
    have hv := (h.hv.1.2.1 i hpi).ne'
    have hp := hpi.ne'
    have hdx := (J.G.dx_pos ⟨J.rowLo i, (J.row_pos h hpi).2⟩).ne'
    have hdy := (J.G.dy_pos ⟨J.colLo i, (J.col_pos h hpi).2⟩).ne'
    unfold Grid.invDensity
    rw [J.mass_spec, hl]
    dsimp only
    field_simp

end LohBlueprint

-- ===== M3Comparison =====

/-!
# M3. Comparison on an unequal grid (paper §4)

* `cut_lemma`: chronology ⇒ at every adjacent cut one conditional prefix difference is ≤ 0 (Lemma 4).
* `cum_second_diff`: the second divided differences of the cumulative mass `F` at an interior vertex are
  those conditional prefix differences, so one of them is ≤ 0.
* `vertex_comparison`: discrete minimum principle (Lemma 5, vertex part). It is already kernel-checked
  in the author's earlier `GridComparison.lean` (`rectangular_comparison`), to be ported.
* `cell_comparison`: extension from vertices to whole cells by bilinear interpolation. It is also
  already kernel-checked (`ContinuousComparison.lean`).
-/

open Finset
open scoped Classical

noncomputable section

namespace LohBlueprint

namespace Grid
variable (G : Grid)

/-- Conditional prefix mass of row `i` through column `j` (inclusive): `R_i(j)`. -/
def rowPrefix (i : Fin G.R) (j : ℕ) : ℝ := (∑ c : Fin G.C, if c.val ≤ j then G.a i c else 0) / G.dx i
/-- Conditional prefix mass of column `j` through row `i` (inclusive): `S_j(i)`. -/
def colPrefix (j : Fin G.C) (i : ℕ) : ℝ := (∑ r : Fin G.R, if r.val ≤ i then G.a r j else 0) / G.dy j
end Grid

lemma rowPrefix_nonneg (G : Grid) (i : Fin G.R) (j : ℕ) : 0 ≤ G.rowPrefix i j :=
  div_nonneg (Finset.sum_nonneg fun c _ => by
    split_ifs
    · exact G.a_nonneg i c
    · exact le_refl 0) (G.dx_pos i).le

lemma colPrefix_nonneg (G : Grid) (j : Fin G.C) (i : ℕ) : 0 ≤ G.colPrefix j i :=
  div_nonneg (Finset.sum_nonneg fun r _ => by
    split_ifs
    · exact G.a_nonneg r j
    · exact le_refl 0) (G.dy_pos j).le

/-- Row half of the cut lemma: if `R_i(j) < R_{i'}(j)` with `i < i'`, the last processed occupied cell `e` of
row `i'` in columns `≤ j` comes after some occupied cell `e'` of row `i` in a column `> j`. -/
lemma row_step (G : Grid) (π : Processing G) (hM : π.Progress) (i i' : Fin G.R) (hii : i ≤ i')
    (hne : i ≠ i') (j : Fin G.C) (hlt : G.rowPrefix i j.val < G.rowPrefix i' j.val) :
    ∃ e e' : Fin G.R × Fin G.C, e.1 = i' ∧ e.2.val ≤ j.val ∧ G.Occ e ∧
      e'.1 = i ∧ j.val < e'.2.val ∧ G.Occ e' ∧ π.rank e' < π.rank e := by
  set Sx := univ.filter (fun c : Fin G.C => c.val ≤ j.val ∧ G.Occ (i', c)) with hSx
  have hSne : Sx.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : G.rowPrefix i' j.val = 0 := by
      unfold Grid.rowPrefix
      rw [Finset.sum_eq_zero, zero_div]
      intro c _
      split_ifs with hc
      · have hnot : ¬ G.Occ (i', c) := fun hocc => by
          have hmem : c ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc, hocc⟩
          rw [hemp] at hmem
          simp at hmem
        exact le_antisymm (not_lt.mp hnot) (G.a_nonneg i' c)
      · rfl
    have := rowPrefix_nonneg G i j.val
    linarith
  obtain ⟨c₀, hc₀, hmax⟩ := Finset.exists_max_image Sx (fun c => π.rank (i', c)) hSne
  have hc₀' := (Finset.mem_filter.mp hc₀).2
  set t := π.rank (i', c₀) + 1 with ht
  have hdone : ∑ c, (if c.val ≤ j.val then G.a i' c else 0) ≤ π.rowDone t i' := by
    unfold Processing.rowDone
    refine Finset.sum_le_sum fun c _ => ?_
    by_cases hc : c.val ≤ j.val
    · rw [if_pos hc]
      by_cases hocc : G.Occ (i', c)
      · have hr : π.rank (i', c) ≤ π.rank (i', c₀) :=
          hmax c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc, hocc⟩)
        simp only [if_pos (show π.rank (i', c) < t by omega), le_refl]
      · have h0 : G.a i' c = 0 := le_antisymm (not_lt.mp hocc) (G.a_nonneg i' c)
        rw [h0]
        split_ifs <;> exact le_refl 0
    · rw [if_neg hc]
      split_ifs
      · exact G.a_nonneg i' c
      · exact le_refl 0
  have hprog := (hM t).1 i i' hii
  have h1 : G.rowPrefix i' j.val ≤ π.rowDone t i' / G.dx i' :=
    div_le_div_of_nonneg_right hdone (G.dx_pos i').le
  have hgt : (∑ c, (if c.val ≤ j.val then G.a i c else 0)) / G.dx i < π.rowDone t i / G.dx i := by
    show G.rowPrefix i j.val < π.rowDone t i / G.dx i
    linarith
  have hgt' := (div_lt_div_iff_of_pos_right (G.dx_pos i)).mp hgt
  have hex : ∃ c : Fin G.C, j.val < c.val ∧ π.rank (i, c) < t ∧ 0 < G.a i c := by
    by_contra hno
    push Not at hno
    have hle : π.rowDone t i ≤ ∑ c, (if c.val ≤ j.val then G.a i c else 0) := by
      unfold Processing.rowDone
      refine Finset.sum_le_sum fun c _ => ?_
      by_cases hc : c.val ≤ j.val
      · rw [if_pos hc]
        split_ifs
        · exact le_refl _
        · exact G.a_nonneg i c
      · rw [if_neg hc]
        split_ifs with hr
        · exact hno c (by omega) hr
        · exact le_refl 0
    linarith
  obtain ⟨c₁, hc₁j, hc₁t, hc₁a⟩ := hex
  refine ⟨(i', c₀), (i, c₁), rfl, hc₀'.1, hc₀'.2, rfl, hc₁j, hc₁a, ?_⟩
  have hle : π.rank (i, c₁) ≤ π.rank (i', c₀) := by omega
  have hneq : π.rank (i, c₁) ≠ π.rank (i', c₀) := fun h => hne (congrArg Prod.fst (π.inj h))
  omega

/-- Column half of the cut lemma (the row half with the axes exchanged). -/
lemma col_step (G : Grid) (π : Processing G) (hM : π.Progress) (j j' : Fin G.C) (hjj : j ≤ j')
    (hne : j ≠ j') (i : Fin G.R) (hlt : G.colPrefix j i.val < G.colPrefix j' i.val) :
    ∃ f f' : Fin G.R × Fin G.C, f.2 = j' ∧ f.1.val ≤ i.val ∧ G.Occ f ∧
      f'.2 = j ∧ i.val < f'.1.val ∧ G.Occ f' ∧ π.rank f' < π.rank f := by
  set Sy := univ.filter (fun r : Fin G.R => r.val ≤ i.val ∧ G.Occ (r, j')) with hSy
  have hSne : Sy.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hzero : G.colPrefix j' i.val = 0 := by
      unfold Grid.colPrefix
      rw [Finset.sum_eq_zero, zero_div]
      intro r _
      split_ifs with hr
      · have hnot : ¬ G.Occ (r, j') := fun hocc => by
          have hmem : r ∈ Sy := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr, hocc⟩
          rw [hemp] at hmem
          simp at hmem
        exact le_antisymm (not_lt.mp hnot) (G.a_nonneg r j')
      · rfl
    have := colPrefix_nonneg G j i.val
    linarith
  obtain ⟨r₀, hr₀, hmax⟩ := Finset.exists_max_image Sy (fun r => π.rank (r, j')) hSne
  have hr₀' := (Finset.mem_filter.mp hr₀).2
  set t := π.rank (r₀, j') + 1 with ht
  have hdone : ∑ r, (if r.val ≤ i.val then G.a r j' else 0) ≤ π.colDone t j' := by
    unfold Processing.colDone
    refine Finset.sum_le_sum fun r _ => ?_
    by_cases hr : r.val ≤ i.val
    · rw [if_pos hr]
      by_cases hocc : G.Occ (r, j')
      · have hrk : π.rank (r, j') ≤ π.rank (r₀, j') :=
          hmax r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr, hocc⟩)
        simp only [if_pos (show π.rank (r, j') < t by omega), le_refl]
      · have h0 : G.a r j' = 0 := le_antisymm (not_lt.mp hocc) (G.a_nonneg r j')
        rw [h0]
        split_ifs <;> exact le_refl 0
    · rw [if_neg hr]
      split_ifs
      · exact G.a_nonneg r j'
      · exact le_refl 0
  have hprog := (hM t).2 j j' hjj
  have h1 : G.colPrefix j' i.val ≤ π.colDone t j' / G.dy j' :=
    div_le_div_of_nonneg_right hdone (G.dy_pos j').le
  have hgt : (∑ r, (if r.val ≤ i.val then G.a r j else 0)) / G.dy j < π.colDone t j / G.dy j := by
    show G.colPrefix j i.val < π.colDone t j / G.dy j
    linarith
  have hgt' := (div_lt_div_iff_of_pos_right (G.dy_pos j)).mp hgt
  have hex : ∃ r : Fin G.R, i.val < r.val ∧ π.rank (r, j) < t ∧ 0 < G.a r j := by
    by_contra hno
    push Not at hno
    have hle : π.colDone t j ≤ ∑ r, (if r.val ≤ i.val then G.a r j else 0) := by
      unfold Processing.colDone
      refine Finset.sum_le_sum fun r _ => ?_
      by_cases hr : r.val ≤ i.val
      · rw [if_pos hr]
        split_ifs
        · exact le_refl _
        · exact G.a_nonneg r j
      · rw [if_neg hr]
        split_ifs with hrk
        · exact hno r (by omega) hrk
        · exact le_refl 0
    linarith
  obtain ⟨r₁, hr₁i, hr₁t, hr₁a⟩ := hex
  refine ⟨(r₀, j'), (r₁, j), rfl, hr₀'.1, hr₀'.2, rfl, hr₁i, hr₁a, ?_⟩
  have hle : π.rank (r₁, j) ≤ π.rank (r₀, j') := by omega
  have hneq : π.rank (r₁, j) ≠ π.rank (r₀, j') := fun h => hne (congrArg Prod.snd (π.inj h))
  omega

/-- **Lemma 4 (cut lemma).** In a grid processed with precedence and monotone progress, at each adjacent
cut `(i, j)` one has `R_{i+1}(j) ≤ R_i(j)` or `S_{j+1}(i) ≤ S_j(i)`.
Informal (§4): otherwise let `e` be the last processed cell of row `i+1` in columns `≤ j`, and `f` the last
processed cell of column `j+1` in rows `≤ i`. Row monotonicity after `e` forces a processed `e'` in row
`i`, column `≥ j+1`; precedence gives `f ≤ e' < e`. Symmetrically `e ≤ f' < f`. Contradiction. -/
theorem cut_lemma (G : Grid) (π : Processing G) (_hm : G.Margins1) (hP : π.Precedence)
    (hM : π.Progress) (i : Fin G.R) (i' : Fin G.R) (hi : i'.val = i.val + 1)
    (j : Fin G.C) (j' : Fin G.C) (hj : j'.val = j.val + 1) :
    G.rowPrefix i' j.val ≤ G.rowPrefix i j.val ∨ G.colPrefix j' i.val ≤ G.colPrefix j i.val := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hr, hc⟩ := hcon
  have hii : i ≤ i' := Fin.le_iff_val_le_val.mpr (by omega)
  have hne : i ≠ i' := fun h => by rw [h] at hi; omega
  have hjj : j ≤ j' := Fin.le_iff_val_le_val.mpr (by omega)
  have hjne : j ≠ j' := fun h => by rw [h] at hj; omega
  obtain ⟨e, e', he1, he2, heo, he'1, he'2, he'o, hee⟩ := row_step G π hM i i' hii hne j hr
  obtain ⟨f, f', hf2, hf1, hfo, hf'2, hf'1, hf'o, hff⟩ := col_step G π hM j j' hjj hjne i hc
  have h1 : π.rank f ≤ π.rank e' := by
    by_cases hfe : f = e'
    · subst hfe
      exact le_refl _
    · exact le_of_lt (hP f e' hfo he'o hfe (by rw [he'1]; exact Fin.le_iff_val_le_val.mpr hf1)
        (by rw [hf2]; exact Fin.le_iff_val_le_val.mpr (by omega)))
  have h2 : π.rank e ≤ π.rank f' := by
    by_cases hef : e = f'
    · subst hef
      exact le_refl _
    · exact le_of_lt (hP e f' heo hf'o hef (by rw [he1]; exact Fin.le_iff_val_le_val.mpr (by omega))
        (by rw [hf'2]; exact Fin.le_iff_val_le_val.mpr he2))
  omega

/-- Second divided difference of a vertex function along the first axis, spacings `h`. -/
def d2 (f : ℕ → ℝ) (h : ℕ → ℝ) (i : ℕ) : ℝ := (f (i + 1) - f i) / h i - (f i - f (i - 1)) / h (i - 1)

/-- Crossing row `i` adds that row's mass in the columns `< j`. -/
lemma cum_row_diff (G : Grid) (i : Fin G.R) (j : ℕ) :
    G.cum (i.val + 1) j - G.cum i.val j = ∑ c : Fin G.C, if c.val < j then G.a i c else 0 := by
  unfold Grid.cum
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> first | (exfalso; omega) | ring
  · intro r _ hr
    have hr' : r.val ≠ i.val := fun h => hr (Fin.ext h)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun c _ => ?_
    split_ifs <;> first | (exfalso; omega) | ring
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- Crossing column `j` adds that column's mass in the rows `< i`. -/
lemma cum_col_diff (G : Grid) (i : ℕ) (j : Fin G.C) :
    G.cum i (j.val + 1) - G.cum i j.val = ∑ r : Fin G.R, if r.val < i then G.a r j else 0 := by
  unfold Grid.cum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · split_ifs <;> first | (exfalso; omega) | ring
  · intro c _ hc
    have hc' : c.val ≠ j.val := fun h => hc (Fin.ext h)
    split_ifs <;> first | (exfalso; omega) | ring
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- **Second differences of the cumulative mass** (§4, paragraph after Lemma 4). At an interior vertex,
`d2` of `F` in `x` is `S_j(i)−S_j(i−1)` summed appropriately; in particular, under the cut lemma one of the
two second differences of `F` (or of any translate of `F` minus a constant) is ≤ 0.
Informal: `F` is bilinear on each cell; the slope across a vertex jumps by the conditional prefix
difference. -/
theorem cum_second_diff_sign (G : Grid) (π : Processing G) (hm : G.Margins1) (hP : π.Precedence)
    (hM : π.Progress) (i j : ℕ) (hi : 0 < i) (hi' : i < G.R) (hj : 0 < j) (hj' : j < G.C) :
    d2 (fun k => G.cum k j) (fun k => if h : k < G.R then G.dx ⟨k, h⟩ else 1) i ≤ 0 ∨
    d2 (fun k => G.cum i k) (fun k => if h : k < G.C then G.dy ⟨k, h⟩ else 1) j ≤ 0 := by
  have hi1 : i - 1 < G.R := by omega
  have hj1 : j - 1 < G.C := by omega
  have hrow : ∀ r : Fin G.R, (∑ c : Fin G.C, if c.val ≤ j - 1 then G.a r c else 0) =
      ∑ c : Fin G.C, if c.val < j then G.a r c else 0 := fun r =>
    Finset.sum_congr rfl fun c _ => by
      by_cases h : c.val < j
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg h]
  have hcol : ∀ c : Fin G.C, (∑ r : Fin G.R, if r.val ≤ i - 1 then G.a r c else 0) =
      ∑ r : Fin G.R, if r.val < i then G.a r c else 0 := fun c =>
    Finset.sum_congr rfl fun r _ => by
      by_cases h : r.val < i
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg h]
  rcases cut_lemma G π hm hP hM ⟨i - 1, hi1⟩ ⟨i, hi'⟩ (by show i = i - 1 + 1; omega)
      ⟨j - 1, hj1⟩ ⟨j, hj'⟩ (by show j = j - 1 + 1; omega) with h | h
  · left
    have e1 : G.cum (i + 1) j - G.cum i j = ∑ c : Fin G.C, if c.val < j then G.a ⟨i, hi'⟩ c else 0 :=
      cum_row_diff G ⟨i, hi'⟩ j
    have e0 : G.cum i j - G.cum (i - 1) j =
        ∑ c : Fin G.C, if c.val < j then G.a ⟨i - 1, hi1⟩ c else 0 := by
      have h5 := cum_row_diff G ⟨i - 1, hi1⟩ j
      rwa [show i - 1 + 1 = i by omega] at h5
    unfold d2
    simp only [dif_pos hi', dif_pos hi1]
    rw [e1, e0]
    unfold Grid.rowPrefix at h
    rw [hrow, hrow] at h
    linarith
  · right
    have e1 : G.cum i (j + 1) - G.cum i j = ∑ r : Fin G.R, if r.val < i then G.a r ⟨j, hj'⟩ else 0 :=
      cum_col_diff G i ⟨j, hj'⟩
    have e0 : G.cum i j - G.cum i (j - 1) =
        ∑ r : Fin G.R, if r.val < i then G.a r ⟨j - 1, hj1⟩ else 0 := by
      have h5 := cum_col_diff G i ⟨j - 1, hj1⟩
      rwa [show j - 1 + 1 = j by omega] at h5
    unfold d2
    simp only [dif_pos hj', dif_pos hj1]
    rw [e1, e0]
    unfold Grid.colPrefix at h
    rw [hcol, hcol] at h
    linarith

/-- **Lemma 5, vertex part (discrete minimum principle).** If `L ≤ G` on the boundary of
`{0..m} × {0..n}`, `G` has a nonpositive second difference along at least one axis at every interior
vertex, and `L` has nonnegative second differences along both, then `L ≤ G` everywhere.
Informal: take a vertex minimising `G − L` with the largest index sum; along the axis where `G` is
'concave' both neighbours attain the minimum, contradicting maximality. (Ported from the author's
kernel-checked `rectangular_comparison`.) -/
theorem vertex_comparison (m n : ℕ) (Gf L : ℕ → ℕ → ℝ) (hx hy : ℕ → ℝ)
    (hxpos : ∀ i, 0 < hx i) (hypos : ∀ j, 0 < hy j)
    (hbd : ∀ i j, i ≤ m → j ≤ n → (i = 0 ∨ i = m ∨ j = 0 ∨ j = n) → L i j ≤ Gf i j)
    (hG : ∀ i j, 0 < i → i < m → 0 < j → j < n →
      d2 (fun k => Gf k j) hx i ≤ 0 ∨ d2 (fun k => Gf i k) hy j ≤ 0)
    (hL : ∀ i j, 0 < i → i < m → 0 < j → j < n →
      0 ≤ d2 (fun k => L k j) hx i ∧ 0 ≤ d2 (fun k => L i k) hy j) :
    ∀ i j, i ≤ m → j ≤ n → L i j ≤ Gf i j := by
  set V := (Finset.range (m + 1)) ×ˢ (Finset.range (n + 1)) with hV
  have memV : ∀ a b, a ≤ m → b ≤ n → (a, b) ∈ V := fun a b ha hb =>
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  have ofV : ∀ v ∈ V, v.1 ≤ m ∧ v.2 ≤ n := fun v hv => by
    have h := Finset.mem_product.mp hv
    have h1 := Finset.mem_range.mp h.1
    have h2 := Finset.mem_range.mp h.2
    exact ⟨by omega, by omega⟩
  obtain ⟨v0, hv0, hmin⟩ := Finset.exists_min_image V (fun v => Gf v.1 v.2 - L v.1 v.2)
    ⟨(0, 0), memV 0 0 (Nat.zero_le _) (Nat.zero_le _)⟩
  intro i j hi hj
  by_contra hcon
  push Not at hcon
  have hneg : Gf v0.1 v0.2 - L v0.1 v0.2 < 0 := by
    have h1 : Gf v0.1 v0.2 - L v0.1 v0.2 ≤ Gf i j - L i j := hmin (i, j) (memV i j hi hj)
    linarith
  set W := V.filter (fun v => Gf v.1 v.2 - L v.1 v.2 = Gf v0.1 v0.2 - L v0.1 v0.2) with hW
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image W (fun v => v.1 + v.2)
    ⟨v0, Finset.mem_filter.mpr ⟨hv0, rfl⟩⟩
  have hwV := (Finset.mem_filter.mp hw).1
  have hweq : Gf w.1 w.2 - L w.1 w.2 = Gf v0.1 v0.2 - L v0.1 v0.2 := (Finset.mem_filter.mp hw).2
  obtain ⟨hwm, hwn⟩ := ofV w hwV
  have hint : 0 < w.1 ∧ w.1 < m ∧ 0 < w.2 ∧ w.2 < n := by
    by_contra hb
    have hb' : w.1 = 0 ∨ w.1 = m ∨ w.2 = 0 ∨ w.2 = n := by omega
    have h7 := hbd w.1 w.2 hwm hwn hb'
    linarith
  obtain ⟨h1, h2, h3, h4⟩ := hint
  have hLw := hL w.1 w.2 h1 h2 h3 h4
  rcases hG w.1 w.2 h1 h2 h3 h4 with hGd | hGd
  · have hLd := hLw.1
    have hup : Gf v0.1 v0.2 - L v0.1 v0.2 ≤ Gf (w.1 + 1) w.2 - L (w.1 + 1) w.2 :=
      hmin (w.1 + 1, w.2) (memV _ _ (by omega) hwn)
    have hdn : Gf v0.1 v0.2 - L v0.1 v0.2 ≤ Gf (w.1 - 1) w.2 - L (w.1 - 1) w.2 :=
      hmin (w.1 - 1, w.2) (memV _ _ (by omega) hwn)
    simp only [d2] at hGd hLd
    have ha : 0 ≤ ((Gf (w.1 + 1) w.2 - L (w.1 + 1) w.2) - (Gf (w.1) w.2 - L (w.1) w.2)) := by linarith
    have hb : ((Gf (w.1) w.2 - L (w.1) w.2) - (Gf (w.1 - 1) w.2 - L (w.1 - 1) w.2)) ≤ 0 := by linarith
    have hkey : ((Gf (w.1 + 1) w.2 - L (w.1 + 1) w.2) - (Gf (w.1) w.2 - L (w.1) w.2)) / hx (w.1) ≤ ((Gf (w.1) w.2 - L (w.1) w.2) - (Gf (w.1 - 1) w.2 - L (w.1 - 1) w.2)) / hx (w.1 - 1) := by
      have e : ((Gf (w.1 + 1) w.2 - L (w.1 + 1) w.2) - (Gf (w.1) w.2 - L (w.1) w.2)) / hx (w.1) - ((Gf (w.1) w.2 - L (w.1) w.2) - (Gf (w.1 - 1) w.2 - L (w.1 - 1) w.2)) / hx (w.1 - 1) =
          ((Gf (w.1 + 1) w.2 - Gf (w.1) w.2) / hx (w.1) - (Gf (w.1) w.2 - Gf (w.1 - 1) w.2) / hx (w.1 - 1)) -
          ((L (w.1 + 1) w.2 - L (w.1) w.2) / hx (w.1) - (L (w.1) w.2 - L (w.1 - 1) w.2) / hx (w.1 - 1)) := by
        ring
      linarith
    have hB0 : ((Gf (w.1) w.2 - L (w.1) w.2) - (Gf (w.1 - 1) w.2 - L (w.1 - 1) w.2)) / hx (w.1 - 1) ≤ 0 := by
      by_contra hc
      push Not at hc
      have h5 := mul_pos hc (hxpos (w.1 - 1))
      rw [div_mul_cancel₀ _ (hxpos (w.1 - 1)).ne'] at h5
      linarith
    have hA0 : ((Gf (w.1 + 1) w.2 - L (w.1 + 1) w.2) - (Gf (w.1) w.2 - L (w.1) w.2)) ≤ 0 := by
      by_contra hc
      push Not at hc
      have h5 := div_pos hc (hxpos (w.1))
      linarith
    have hmem : (w.1 + 1, w.2) ∈ W := Finset.mem_filter.mpr ⟨memV _ _ (by omega) hwn, by
      show Gf (w.1 + 1) w.2 - L (w.1 + 1) w.2 = Gf v0.1 v0.2 - L v0.1 v0.2
      exact le_antisymm (by linarith) (by linarith)⟩
    have h6 : (w.1 + 1) + w.2 ≤ w.1 + w.2 := hmax (w.1 + 1, w.2) hmem
    omega
  · have hLd := hLw.2
    have hup : Gf v0.1 v0.2 - L v0.1 v0.2 ≤ Gf w.1 (w.2 + 1) - L w.1 (w.2 + 1) :=
      hmin (w.1, w.2 + 1) (memV _ _ hwm (by omega))
    have hdn : Gf v0.1 v0.2 - L v0.1 v0.2 ≤ Gf w.1 (w.2 - 1) - L w.1 (w.2 - 1) :=
      hmin (w.1, w.2 - 1) (memV _ _ hwm (by omega))
    simp only [d2] at hGd hLd
    have ha : 0 ≤ ((Gf w.1 (w.2 + 1) - L w.1 (w.2 + 1)) - (Gf w.1 (w.2) - L w.1 (w.2))) := by linarith
    have hb : ((Gf w.1 (w.2) - L w.1 (w.2)) - (Gf w.1 (w.2 - 1) - L w.1 (w.2 - 1))) ≤ 0 := by linarith
    have hkey : ((Gf w.1 (w.2 + 1) - L w.1 (w.2 + 1)) - (Gf w.1 (w.2) - L w.1 (w.2))) / hy (w.2) ≤ ((Gf w.1 (w.2) - L w.1 (w.2)) - (Gf w.1 (w.2 - 1) - L w.1 (w.2 - 1))) / hy (w.2 - 1) := by
      have e : ((Gf w.1 (w.2 + 1) - L w.1 (w.2 + 1)) - (Gf w.1 (w.2) - L w.1 (w.2))) / hy (w.2) - ((Gf w.1 (w.2) - L w.1 (w.2)) - (Gf w.1 (w.2 - 1) - L w.1 (w.2 - 1))) / hy (w.2 - 1) =
          ((Gf w.1 (w.2 + 1) - Gf w.1 (w.2)) / hy (w.2) - (Gf w.1 (w.2) - Gf w.1 (w.2 - 1)) / hy (w.2 - 1)) -
          ((L w.1 (w.2 + 1) - L w.1 (w.2)) / hy (w.2) - (L w.1 (w.2) - L w.1 (w.2 - 1)) / hy (w.2 - 1)) := by
        ring
      linarith
    have hB0 : ((Gf w.1 (w.2) - L w.1 (w.2)) - (Gf w.1 (w.2 - 1) - L w.1 (w.2 - 1))) / hy (w.2 - 1) ≤ 0 := by
      by_contra hc
      push Not at hc
      have h5 := mul_pos hc (hypos (w.2 - 1))
      rw [div_mul_cancel₀ _ (hypos (w.2 - 1)).ne'] at h5
      linarith
    have hA0 : ((Gf w.1 (w.2 + 1) - L w.1 (w.2 + 1)) - (Gf w.1 (w.2) - L w.1 (w.2))) ≤ 0 := by
      by_contra hc
      push Not at hc
      have h5 := div_pos hc (hypos (w.2))
      linarith
    have hmem : (w.1, w.2 + 1) ∈ W := Finset.mem_filter.mpr ⟨memV _ _ hwm (by omega), by
      show Gf w.1 (w.2 + 1) - L w.1 (w.2 + 1) = Gf v0.1 v0.2 - L v0.1 v0.2
      exact le_antisymm (by linarith) (by linarith)⟩
    have h6 : w.1 + (w.2 + 1) ≤ w.1 + w.2 := hmax (w.1, w.2 + 1) hmem
    omega

/-- A convex function on `[x₀, x₁]` lies below its chord. -/
lemma convex_interp {g : ℝ → ℝ} {x₀ x₁ : ℝ} (hx : x₀ < x₁) (hg : ConvexOn ℝ (Set.Icc x₀ x₁) g) {x : ℝ}
    (hxm : x ∈ Set.Icc x₀ x₁) :
    g x ≤ ((x₁ - x) * g x₀ + (x - x₀) * g x₁) / (x₁ - x₀) := by
  have hd : 0 < x₁ - x₀ := sub_pos.mpr hx
  have ha : 0 ≤ (x₁ - x) / (x₁ - x₀) := div_nonneg (by linarith [hxm.2]) hd.le
  have hb : 0 ≤ (x - x₀) / (x₁ - x₀) := div_nonneg (by linarith [hxm.1]) hd.le
  have hab : (x₁ - x) / (x₁ - x₀) + (x - x₀) / (x₁ - x₀) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hd.ne']
    ring
  have h := hg.2 (Set.left_mem_Icc.mpr hx.le) (Set.right_mem_Icc.mpr hx.le) ha hb hab
  have hpt : ((x₁ - x) / (x₁ - x₀)) • x₀ + ((x - x₀) / (x₁ - x₀)) • x₁ = x := by
    rw [smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd.ne']
    ring
  rw [hpt, smul_eq_mul, smul_eq_mul] at h
  calc g x ≤ (x₁ - x) / (x₁ - x₀) * g x₀ + (x - x₀) / (x₁ - x₀) * g x₁ := h
    _ = ((x₁ - x) * g x₀ + (x - x₀) * g x₁) / (x₁ - x₀) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]

/-- **Lemma 5, cell part.** A separately convex function lies below its bilinear interpolation on a cell.
Informal: successive convex interpolation in each axis. (Ported from the author's kernel-checked
`separately_convex_le_cornerInterpolation` and `cell_comparison`.) -/
theorem cell_comparison (f : ℝ → ℝ → ℝ) (x₀ x₁ y₀ y₁ : ℝ) (hx : x₀ < x₁) (hy : y₀ < y₁)
    (hcx : ∀ y, ConvexOn ℝ (Set.Icc x₀ x₁) (fun x => f x y))
    (hcy : ∀ x, ConvexOn ℝ (Set.Icc y₀ y₁) (fun y => f x y))
    (x y : ℝ) (hxm : x ∈ Set.Icc x₀ x₁) (hym : y ∈ Set.Icc y₀ y₁) :
    f x y ≤ ((x₁ - x) * (y₁ - y) * f x₀ y₀ + (x - x₀) * (y₁ - y) * f x₁ y₀ +
             (x₁ - x) * (y - y₀) * f x₀ y₁ + (x - x₀) * (y - y₀) * f x₁ y₁) /
            ((x₁ - x₀) * (y₁ - y₀)) := by
  have h1 := convex_interp hx (hcx y) hxm
  have h2 := convex_interp hy (hcy x₀) hym
  have h3 := convex_interp hy (hcy x₁) hym
  have hDx : 0 < x₁ - x₀ := sub_pos.mpr hx
  have hDy : 0 < y₁ - y₀ := sub_pos.mpr hy
  have ha : 0 ≤ x₁ - x := by linarith [hxm.2]
  have hb : 0 ≤ x - x₀ := by linarith [hxm.1]
  calc f x y ≤ ((x₁ - x) * f x₀ y + (x - x₀) * f x₁ y) / (x₁ - x₀) := h1
    _ ≤ ((x₁ - x) * (((y₁ - y) * f x₀ y₀ + (y - y₀) * f x₀ y₁) / (y₁ - y₀)) +
          (x - x₀) * (((y₁ - y) * f x₁ y₀ + (y - y₀) * f x₁ y₁) / (y₁ - y₀))) / (x₁ - x₀) :=
        div_le_div_of_nonneg_right
          (add_le_add (mul_le_mul_of_nonneg_left h2 ha) (mul_le_mul_of_nonneg_left h3 hb)) hDx.le
    _ = ((x₁ - x) * (y₁ - y) * f x₀ y₀ + (x - x₀) * (y₁ - y) * f x₁ y₀ +
             (x₁ - x) * (y - y₀) * f x₀ y₁ + (x - x₀) * (y - y₀) * f x₁ y₁) /
            ((x₁ - x₀) * (y₁ - y₀)) := by
        have hDx0 := hDx.ne'
        have hDy0 := hDy.ne'
        field_simp
        ring

end LohBlueprint

-- ===== M4Stack =====

/-!
# M4c. The pooling stack (paper §5.4), abstract part

The intervals between consecutive selected birth cutoffs are abstracted as `iv : ℕ → Ival` (increments
`dx, dy, df > 0` and the marked inverse density `ρ`). The geometric input is one hypothesis,
`ChainHyp`. It is proved for grids in M4b (`hinge_chain`); its singleton case is the window bound of M4a.
This file is pure finite combinatorics and algebra.

Computer evidence: exact-fraction runs of this stack (invariant after every push and merge, final means
1, Σ charges = m) on real joint grids and on synthetic grids, with no failures.
-/

open Finset
open scoped Classical

noncomputable section

namespace LohBlueprint

/-- One interval: increments and the marked inverse density of the birth at its start. -/
structure Ival where
  dx : ℝ
  dy : ℝ
  df : ℝ
  ρ : ℝ

variable (iv : ℕ → Ival)

/-- A pool is an index range `[lo, hi)`. Its sums: -/
def segDx (P : ℕ × ℕ) : ℝ := ∑ k ∈ Ico P.1 P.2, (iv k).dx
def segDy (P : ℕ × ℕ) : ℝ := ∑ k ∈ Ico P.1 P.2, (iv k).dy
def segDf (P : ℕ × ℕ) : ℝ := ∑ k ∈ Ico P.1 P.2, (iv k).df
def marks (P : ℕ × ℕ) : ℝ := ∑ k ∈ Ico P.1 P.2, (iv k).ρ

/-- Geometric charge `Δx Δy / Δf` and the two means `Δf/Δx`, `Δf/Δy`. -/
def charge (P : ℕ × ℕ) : ℝ := segDx iv P * segDy iv P / segDf iv P
def meanX (P : ℕ × ℕ) : ℝ := segDf iv P / segDx iv P
def meanY (P : ℕ × ℕ) : ℝ := segDf iv P / segDy iv P

/-- Merge the top of the stack (head) into the pool below while either mean strictly exceeds the one
below (fuel = stack length). -/
def mergeStepN : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, s => s
  | n + 1, t :: b :: rest =>
      if meanX iv b < meanX iv t ∨ meanY iv b < meanY iv t then mergeStepN n ((b.1, t.2) :: rest)
      else t :: b :: rest
  | _ + 1, s => s

def mergeStep (s : List (ℕ × ℕ)) : List (ℕ × ℕ) := mergeStepN iv s.length s

/-- Run the stack over the singletons `[k, k+1)`, `k < K`. The top of the stack is the head. -/
def runStack (K : ℕ) : List (ℕ × ℕ) :=
  (List.range K).foldl (fun st k => mergeStep iv ((k, k + 1) :: st)) []

/-- The consecutive blocks `[c₀,c₁), [c₁,c₂), …` cut out by a list of cut points. -/
def blocksOf (cuts : List ℕ) : List (ℕ × ℕ) := List.zip cuts cuts.tail

/-- **Geometric hypothesis** (proved in M4b). For an index range `[lo, b]` split by cuts
`lo = c₀ < c₁ < … < c_k = b` into old pools with nonincreasing means, such that the merged range `[lo, b+1)`
dominates every old pool on one common mean axis, the mark of interval `b` is at most the merged charge
minus the old pools' charges. With no old pools (`cuts = [b]`) this is the window bound. -/
def ChainHyp (K : ℕ) : Prop :=
  ∀ (cuts : List ℕ) (lo b : ℕ), b < K → cuts.head? = some lo → cuts.getLast? = some b →
    cuts.IsChain (· < ·) →
    (blocksOf cuts).IsChain (fun P Q => meanX iv Q ≤ meanX iv P ∧ meanY iv Q ≤ meanY iv P) →
    ((∀ P ∈ blocksOf cuts, meanX iv P ≤ meanX iv (lo, b + 1)) ∨
     (∀ P ∈ blocksOf cuts, meanY iv P ≤ meanY iv (lo, b + 1))) →
    (iv b).ρ ≤ charge iv (lo, b + 1) - ((blocksOf cuts).map (charge iv)).sum

/-- A stack (top first) of consecutive ranges `[a, c)` whose union is `[0, hi)`. -/
inductive Consec : List (ℕ × ℕ) → ℕ → Prop
  | nil : Consec [] 0
  | cons (a c : ℕ) (rest : List (ℕ × ℕ)) : a < c → Consec rest a → Consec ((a, c) :: rest) c

/-- Sums over the pools of a consecutive stack are sums over `[0, hi)`. -/
lemma sum_consec (f : ℕ → ℝ) (s : List (ℕ × ℕ)) (hi : ℕ) (h : Consec s hi) :
    (s.map (fun P => ∑ k ∈ Ico P.1 P.2, f k)).sum = ∑ k ∈ range hi, f k := by
  induction h with
  | nil => simp
  | cons a c rest hac _ ih =>
    rw [List.map_cons, List.sum_cons, ih, add_comm]
    exact Finset.sum_range_add_sum_Ico f hac.le

/-- Merging keeps a stack consecutive. -/
lemma mergeStepN_consec (n : ℕ) : ∀ (s : List (ℕ × ℕ)) (hi : ℕ), Consec s hi →
    Consec (mergeStepN iv n s) hi := by
  induction n with
  | zero => exact fun s hi h => h
  | succ n ih =>
    intro s hi h
    rcases h with _ | ⟨a, c, rest, hac, hrest⟩
    · exact Consec.nil
    · rcases hrest with _ | ⟨a', c', rest', hac', hrest'⟩
      · exact Consec.cons _ _ _ hac Consec.nil
      · simp only [mergeStepN]
        split_ifs
        · exact ih _ _ (Consec.cons _ _ _ (lt_trans hac' hac) hrest')
        · exact Consec.cons _ _ _ hac (Consec.cons _ _ _ hac' hrest')

lemma runStack_succ (K : ℕ) : runStack iv (K + 1) = mergeStep iv ((K, K + 1) :: runStack iv K) := by
  simp only [runStack, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

lemma consec_runStack (K : ℕ) : Consec (runStack iv K) K := by
  induction K with
  | zero => exact Consec.nil
  | succ K ih =>
    rw [runStack_succ]
    exact mergeStepN_consec iv _ _ _ (Consec.cons _ _ _ (Nat.lt_succ_self K) ih)

/-- **Stack structure.** The pools of `runStack K` are consecutive ranges partitioning `[0, K)`.
Informal: induction on `K`. A push adds `[K, K+1)`, and a merge joins two adjacent ranges. -/
theorem runStack_partition (K : ℕ) :
    ∑ k ∈ range K, (iv k).ρ = ((runStack iv K).map (marks iv)).sum ∧
    ∑ k ∈ range K, (iv k).dx = ((runStack iv K).map (segDx iv)).sum ∧
    ∑ k ∈ range K, (iv k).dy = ((runStack iv K).map (segDy iv)).sum ∧
    ∑ k ∈ range K, (iv k).df = ((runStack iv K).map (segDf iv)).sum := by
  have h := consec_runStack iv K
  exact ⟨(sum_consec (fun k => (iv k).ρ) _ _ h).symm, (sum_consec (fun k => (iv k).dx) _ _ h).symm,
    (sum_consec (fun k => (iv k).dy) _ _ h).symm, (sum_consec (fun k => (iv k).df) _ _ h).symm⟩

/-- Every pool of a consecutive stack is a nonempty range inside `[0, hi)`. -/
lemma consec_mem (s : List (ℕ × ℕ)) (hi : ℕ) (h : Consec s hi) : ∀ P ∈ s, P.1 < P.2 ∧ P.2 ≤ hi := by
  induction h with
  | nil => intro P hP; simp at hP
  | cons a c rest hac _ ih =>
    intro P hP
    rcases List.mem_cons.mp hP with rfl | hP'
    · exact ⟨hac, le_rfl⟩
    · have h2 := ih P hP'
      exact ⟨h2.1, h2.2.trans hac.le⟩

lemma consec_cons {P : ℕ × ℕ} {l : List (ℕ × ℕ)} {h : ℕ} (hc : Consec (P :: l) h) :
    h = P.2 ∧ P.1 < P.2 ∧ Consec l P.1 := by
  rcases hc with _ | ⟨a, c, rest, hac, hrest⟩
  exact ⟨rfl, hac, hrest⟩

lemma consec_suffix (l₁ : List (ℕ × ℕ)) : ∀ (l₂ : List (ℕ × ℕ)) (hi : ℕ), Consec (l₁ ++ l₂) hi →
    ∃ h', Consec l₂ h' := by
  induction l₁ with
  | nil => exact fun l₂ hi h => ⟨hi, h⟩
  | cons P l₁ ih =>
    intro l₂ hi h
    rw [List.cons_append] at h
    rcases h with _ | ⟨a, c, rest, _, hrest⟩
    exact ih l₂ _ hrest

/-- A pool over a nonempty range has positive sums. -/
lemma pool_pos {K : ℕ} (hpos : ∀ k < K, 0 < (iv k).dx ∧ 0 < (iv k).dy ∧ 0 < (iv k).df) {P : ℕ × ℕ}
    (hP : P.1 < P.2) (hK : P.2 ≤ K) : 0 < segDx iv P ∧ 0 < segDy iv P ∧ 0 < segDf iv P := by
  have hne : (Ico P.1 P.2).Nonempty := Finset.nonempty_Ico.mpr hP
  have hk : ∀ k ∈ Ico P.1 P.2, k < K := fun k hk => lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hK
  exact ⟨Finset.sum_pos (fun k h => (hpos k (hk k h)).1) hne,
    Finset.sum_pos (fun k h => (hpos k (hk k h)).2.1) hne,
    Finset.sum_pos (fun k h => (hpos k (hk k h)).2.2) hne⟩

/-- One merge pass leaves a chain if the part below the new top was a chain (enough fuel). -/
lemma mergeStepN_chain (n : ℕ) : ∀ (t : ℕ × ℕ) (rest : List (ℕ × ℕ)),
    rest.IsChain (fun t b => meanX iv t ≤ meanX iv b ∧ meanY iv t ≤ meanY iv b) → rest.length ≤ n → (mergeStepN iv n (t :: rest)).IsChain (fun t b => meanX iv t ≤ meanX iv b ∧ meanY iv t ≤ meanY iv b) := by
  induction n with
  | zero =>
    intro t rest _ hlen
    rcases rest with _ | ⟨b, rest'⟩
    · exact List.isChain_singleton _
    · simp at hlen
  | succ n ih =>
    intro t rest hch hlen
    rcases rest with _ | ⟨b, rest'⟩
    · exact List.isChain_singleton _
    · simp only [mergeStepN]
      split_ifs with h
      · exact ih _ _ hch.tail (by simpa using hlen)
      · rw [not_or, not_lt, not_lt] at h
        exact List.isChain_cons_cons.mpr ⟨⟨h.1, h.2⟩, hch⟩

/-- The head of a chain has the smallest means. -/
lemma chain_head_le (t : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    (t :: l).IsChain (fun t b => meanX iv t ≤ meanX iv b ∧ meanY iv t ≤ meanY iv b) → ∀ Q ∈ t :: l, meanX iv t ≤ meanX iv Q ∧ meanY iv t ≤ meanY iv Q := by
  induction l generalizing t with
  | nil =>
    intro _ Q hQ
    rw [List.mem_singleton.mp hQ]
    exact ⟨le_rfl, le_rfl⟩
  | cons b l ih =>
    intro h Q hQ
    rw [List.isChain_cons_cons] at h
    rcases List.mem_cons.mp hQ with rfl | hQ'
    · exact ⟨le_rfl, le_rfl⟩
    · have h2 := ih b h.2 Q hQ'
      exact ⟨h.1.1.trans h2.1, h.1.2.trans h2.2⟩

lemma list_sum_sub (g h : ℕ × ℕ → ℝ) (l : List (ℕ × ℕ)) :
    (l.map (fun x => g x - h x)).sum = (l.map g).sum - (l.map h).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

lemma list_sum_zero (f : ℕ × ℕ → ℝ) (l : List (ℕ × ℕ)) :
    (∀ x ∈ l, 0 ≤ f x) → (l.map f).sum = 0 → ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil => intro _ _ x hx; simp at hx
  | cons a l ih =>
    intro h0 hs x hx
    rw [List.map_cons, List.sum_cons] at hs
    have ha := h0 a (by simp)
    have hl : 0 ≤ (l.map f).sum := List.sum_nonneg (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact h0 z (List.mem_cons_of_mem _ hz))
    rcases List.mem_cons.mp hx with rfl | hx'
    · linarith
    · exact ih (fun y hy => h0 y (List.mem_cons_of_mem _ hy)) (by linarith) x hx'

/-- **Stack means are nonincreasing** from bottom to top after every append.
Informal: `mergeStep` stops only when the top's means are both ≤ the next pool's, and a merge of two
pools has means between theirs (mediant inequality). -/
theorem runStack_means (K : ℕ) :
    (runStack iv K).IsChain (fun t b => meanX iv t ≤ meanX iv b ∧ meanY iv t ≤ meanY iv b) := by
  induction K with
  | zero => exact List.isChain_nil
  | succ K ih =>
    rw [runStack_succ]
    unfold mergeStep
    exact mergeStepN_chain iv _ _ _ ih (by simp)

/-- Every final pool has both means at most one (prefix hypothesis plus the means chain). -/
lemma pool_means_le_one (K : ℕ) (hpos : ∀ k < K, 0 < (iv k).dx ∧ 0 < (iv k).dy ∧ 0 < (iv k).df)
    (hpre : ∀ k ≤ K, segDf iv (0, k) ≤ segDx iv (0, k) ∧ segDf iv (0, k) ≤ segDy iv (0, k)) :
    ∀ P ∈ runStack iv K, segDf iv P ≤ segDx iv P ∧ segDf iv P ≤ segDy iv P := by
  intro P hP
  have hmem := consec_mem _ _ (consec_runStack iv K) P hP
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hP
  have hc := consec_runStack iv K
  have hch := runStack_means iv K
  rw [hsplit] at hc hch
  obtain ⟨h', hc'⟩ := consec_suffix _ _ _ hc
  have hch' : (P :: l₂).IsChain (fun t b => meanX iv t ≤ meanX iv b ∧ meanY iv t ≤ meanY iv b) := hch.right_of_append
  obtain ⟨rfl, -, -⟩ := consec_cons hc'
  have hhead := chain_head_le iv P l₂ hch'
  have hmem' := consec_mem _ _ hc'
  have eX := sum_consec (fun k => (iv k).dx) _ _ hc'
  have eY := sum_consec (fun k => (iv k).dy) _ _ hc'
  have eF := sum_consec (fun k => (iv k).df) _ _ hc'
  have hpre' := hpre P.2 hmem.2
  have h0 : 0 < P.2 := lt_of_le_of_lt (Nat.zero_le _) hmem.1
  have hX0 : 0 < ∑ k ∈ range P.2, (iv k).dx :=
    Finset.sum_pos (fun k hk => (hpos k (lt_of_lt_of_le (Finset.mem_range.mp hk) hmem.2)).1)
      (Finset.nonempty_range_iff.mpr h0.ne')
  have hY0 : 0 < ∑ k ∈ range P.2, (iv k).dy :=
    Finset.sum_pos (fun k hk => (hpos k (lt_of_lt_of_le (Finset.mem_range.mp hk) hmem.2)).2.1)
      (Finset.nonempty_range_iff.mpr h0.ne')
  have r : ∀ f : ℕ → ℝ, ∑ k ∈ Ico (0 : ℕ) P.2, f k = ∑ k ∈ range P.2, f k := fun f => by
    rw [Finset.range_eq_Ico]
  have hpX : ∑ k ∈ range P.2, (iv k).df ≤ ∑ k ∈ range P.2, (iv k).dx := by
    have h := hpre'.1
    unfold segDf segDx at h
    simpa only [r] using h
  have hpY : ∑ k ∈ range P.2, (iv k).df ≤ ∑ k ∈ range P.2, (iv k).dy := by
    have h := hpre'.2
    unfold segDf segDy at h
    simpa only [r] using h
  have hPpos := pool_pos iv hpos hmem.1 hmem.2
  have keyX : meanX iv P * ∑ k ∈ range P.2, (iv k).dx ≤ ∑ k ∈ range P.2, (iv k).df := by
    rw [← eX, ← eF, ← List.sum_map_mul_left]
    refine List.sum_le_sum fun Q hQ => ?_
    have hQpos := pool_pos iv hpos (hmem' Q hQ).1 ((hmem' Q hQ).2.trans hmem.2)
    have h2 : meanX iv P ≤ segDf iv Q / segDx iv Q := (hhead Q hQ).1
    exact (le_div_iff₀ hQpos.1).mp h2
  have keyY : meanY iv P * ∑ k ∈ range P.2, (iv k).dy ≤ ∑ k ∈ range P.2, (iv k).df := by
    rw [← eY, ← eF, ← List.sum_map_mul_left]
    refine List.sum_le_sum fun Q hQ => ?_
    have hQpos := pool_pos iv hpos (hmem' Q hQ).1 ((hmem' Q hQ).2.trans hmem.2)
    have h2 : meanY iv P ≤ segDf iv Q / segDy iv Q := (hhead Q hQ).2
    exact (le_div_iff₀ hQpos.2.1).mp h2
  have mX : meanX iv P ≤ 1 := by nlinarith [keyX, hpX, hX0]
  have mY : meanY iv P ≤ 1 := by nlinarith [keyY, hpY, hY0]
  exact ⟨(div_le_one hPpos.1).mp mX, (div_le_one hPpos.2.1).mp mY⟩

/-- Mediant: adding a later pool with a larger mean does not lower the mean. -/
lemma mediant_le {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d) (h : a / b < c / d) :
    a / b ≤ (a + c) / (b + d) := by
  rw [div_lt_div_iff₀ hb hd] at h
  rw [div_le_div_iff₀ hb (by linarith)]
  linarith

lemma exists_cons_of_head? {l : List ℕ} {x : ℕ} (h : l.head? = some x) : ∃ tl, l = x :: tl := by
  cases l with
  | nil => simp at h
  | cons y tl =>
    simp only [List.head?_cons, Option.some.injEq] at h
    exact ⟨tl, by rw [h]⟩

/-- Invariant of one merge pass at step `b`: `t = [a, b+1)` is the current top, `L` the pools already
merged into it (oldest first), `s` the rest of the old stack (top first). -/
def MergeInv (b : ℕ) (t : ℕ × ℕ) (s L : List (ℕ × ℕ)) : Prop :=
  t.2 = b + 1 ∧ t.1 ≤ b ∧
  (L.map Prod.fst ++ [b]).head? = some t.1 ∧
  (L.map Prod.fst ++ [b]).IsChain (· < ·) ∧
  blocksOf (L.map Prod.fst ++ [b]) = L ∧
  L.IsChain (fun P Q => meanX iv Q ≤ meanX iv P ∧ meanY iv Q ≤ meanY iv P) ∧
  ((∀ P ∈ L, meanX iv P ≤ meanX iv t) ∨ (∀ P ∈ L, meanY iv P ≤ meanY iv t)) ∧
  marks iv t = (L.map (marks iv)).sum + (iv b).ρ ∧
  (∀ P ∈ L, marks iv P ≤ charge iv P) ∧
  (∀ P ∈ s, marks iv P ≤ charge iv P) ∧
  (∀ P ∈ L, ∀ Q ∈ s, meanX iv P ≤ meanX iv Q ∧ meanY iv P ≤ meanY iv Q) ∧
  s.IsChain (fun t b => meanX iv t ≤ meanX iv b ∧ meanY iv t ≤ meanY iv b) ∧
  Consec s t.1

/-- One merge keeps the invariant. -/
lemma mergeInv_step (K b : ℕ) (hbK : b < K)
    (hpos : ∀ k < K, 0 < (iv k).dx ∧ 0 < (iv k).dy ∧ 0 < (iv k).df)
    (t B : ℕ × ℕ) (s L : List (ℕ × ℕ)) (hI : MergeInv iv b t (B :: s) L)
    (hcond : meanX iv B < meanX iv t ∨ meanY iv B < meanY iv t) :
    MergeInv iv b (B.1, t.2) s (B :: L) := by
  obtain ⟨ht2, htb, hhead, hcch, hblk, hLch, _, hmarks, hL, hs, hLs, hsch, hcons⟩ := hI
  obtain ⟨hBt, hB12, hcons'⟩ := consec_cons hcons
  obtain ⟨tl, htl⟩ := exists_cons_of_head? hhead
  have hc' : (B :: L).map Prod.fst ++ [b] = B.1 :: t.1 :: tl := by
    rw [List.map_cons, List.cons_append, htl]
  have hBpos := pool_pos iv hpos hB12 (by omega)
  have htpos := pool_pos iv hpos (P := t) (by omega) (by omega)
  have hsplit : ∀ f : ℕ → ℝ, ∑ k ∈ Ico B.1 t.2, f k =
      ∑ k ∈ Ico B.1 B.2, f k + ∑ k ∈ Ico t.1 t.2, f k := fun f => by
    rw [hBt]
    exact (Finset.sum_Ico_consecutive f hB12.le (by omega)).symm
  have eX : segDx iv (B.1, t.2) = segDx iv B + segDx iv t := by
    unfold segDx
    exact hsplit (fun k => (iv k).dx)
  have eY : segDy iv (B.1, t.2) = segDy iv B + segDy iv t := by
    unfold segDy
    exact hsplit (fun k => (iv k).dy)
  have eF : segDf iv (B.1, t.2) = segDf iv B + segDf iv t := by
    unfold segDf
    exact hsplit (fun k => (iv k).df)
  have eM : marks iv (B.1, t.2) = marks iv B + marks iv t := by
    unfold marks
    exact hsplit (fun k => (iv k).ρ)
  refine ⟨ht2, by omega, by rw [hc']; rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun P hP => hs P (by simp [hP]),
    ?_, hsch.tail, hcons'⟩
  · rw [hc']
    refine List.isChain_cons_cons.mpr ⟨by omega, ?_⟩
    rw [← htl]
    exact hcch
  · have e1 : blocksOf (t.1 :: tl) = L := by
      rw [← htl]
      exact hblk
    rw [hc']
    unfold blocksOf at e1 ⊢
    simp only [List.tail_cons] at e1 ⊢
    rw [List.zip_cons_cons, e1, hBt]
  · cases L with
    | nil => exact List.isChain_singleton _
    | cons P0 L0 =>
      exact List.isChain_cons_cons.mpr ⟨hLs P0 (by simp) B (by simp), hLch⟩
  · rcases hcond with hX | hY
    · have hmed : meanX iv B ≤ meanX iv (B.1, t.2) := by
        unfold meanX at hX ⊢
        rw [eF, eX]
        exact mediant_le hBpos.1 htpos.1 hX
      left
      intro P hP
      rcases List.mem_cons.mp hP with hPB | hP'
      · rw [hPB]
        exact hmed
      · exact (hLs P hP' B (by simp)).1.trans hmed
    · have hmed : meanY iv B ≤ meanY iv (B.1, t.2) := by
        unfold meanY at hY ⊢
        rw [eF, eY]
        exact mediant_le hBpos.2.1 htpos.2.1 hY
      right
      intro P hP
      rcases List.mem_cons.mp hP with hPB | hP'
      · rw [hPB]
        exact hmed
      · exact (hLs P hP' B (by simp)).2.trans hmed
  · rw [eM, hmarks, List.map_cons, List.sum_cons]
    ring
  · intro P hP
    rcases List.mem_cons.mp hP with hPB | hP'
    · rw [hPB]
      exact hs B (by simp)
    · exact hL P hP'
  · intro P hP Q hQ
    rcases List.mem_cons.mp hP with hPB | hP'
    · rw [hPB]
      exact chain_head_le iv B s hsch Q (by simp [hQ])
    · exact hLs P hP' Q (by simp [hQ])

/-- When the pass stops, the top satisfies the invariant (this is where `ChainHyp` is used). -/
lemma mergeInv_top (K b : ℕ) (hbK : b < K) (hchain : ChainHyp iv K) (t : ℕ × ℕ)
    (s L : List (ℕ × ℕ)) (hI : MergeInv iv b t s L) : marks iv t ≤ charge iv t := by
  obtain ⟨ht2, -, hhead, hcch, hblk, hLch, hdom, hmarks, hL, -, -, -, -⟩ := hI
  have hlast : (L.map Prod.fst ++ [b]).getLast? = some b := by simp
  have ht : t = (t.1, b + 1) := Prod.ext rfl ht2
  have h := hchain (L.map Prod.fst ++ [b]) t.1 b hbK hhead hlast hcch (by rw [hblk]; exact hLch)
    (by rw [hblk, ← ht]; exact hdom)
  rw [hblk, ← ht] at h
  have hsum : (L.map (marks iv)).sum ≤ (L.map (charge iv)).sum := List.sum_le_sum hL
  linarith

/-- A whole merge pass keeps every pool's marks below its charge. -/
lemma mergeInv_run (K b : ℕ) (hbK : b < K)
    (hpos : ∀ k < K, 0 < (iv k).dx ∧ 0 < (iv k).dy ∧ 0 < (iv k).df) (hchain : ChainHyp iv K) (n : ℕ) :
    ∀ (t : ℕ × ℕ) (s L : List (ℕ × ℕ)), MergeInv iv b t s L →
      ∀ P ∈ mergeStepN iv n (t :: s), marks iv P ≤ charge iv P := by
  have stop : ∀ (t : ℕ × ℕ) (s L : List (ℕ × ℕ)), MergeInv iv b t s L →
      ∀ P ∈ t :: s, marks iv P ≤ charge iv P := by
    intro t s L hI P hP
    have htop := mergeInv_top iv K b hbK hchain t s L hI
    obtain ⟨-, -, -, -, -, -, -, -, -, hs, -, -, -⟩ := hI
    rcases List.mem_cons.mp hP with hPt | hP'
    · rw [hPt]
      exact htop
    · exact hs P hP'
  induction n with
  | zero =>
    intro t s L hI
    exact stop t s L hI
  | succ n ih =>
    intro t s L hI
    rcases s with _ | ⟨B, s'⟩
    · exact stop t [] L hI
    · simp only [mergeStepN]
      split_ifs with hc
      · exact ih _ _ _ (mergeInv_step iv K b hbK hpos t B s' L hI hc)
      · exact stop t (B :: s') L hI

/-- **Stack invariant** (§5.4): every pool's marks are at most its charge.
Informal: push: the singleton bound (`ChainHyp` with `cuts = [b]`). Merge: at the last pop the pre-merge
top's mean exceeds the left pool's mean on one axis. Averaging keeps this dominance, and the earliest
popped pool dominated all other popped pools in both means (old invariant). So the merged pool dominates
every popped pool on one common axis, and `ChainHyp` applies with the popped pools as blocks. Their marks
were ≤ their charges, so `marks(merged) ≤ Σ charges(old) + (charge(merged) − Σ charges(old))`. -/
theorem runStack_invariant (K : ℕ) (hpos : ∀ k < K, 0 < (iv k).dx ∧ 0 < (iv k).dy ∧ 0 < (iv k).df)
    (hchain : ChainHyp iv K) :
    ∀ P ∈ runStack iv K, marks iv P ≤ charge iv P := by
  have key : ∀ b, b ≤ K → ∀ P ∈ runStack iv b, marks iv P ≤ charge iv P := by
    intro b
    induction b with
    | zero =>
      intro _ P hP
      simp [runStack] at hP
    | succ b ih =>
      intro hb
      rw [runStack_succ]
      unfold mergeStep
      have hbK : b < K := by omega
      refine mergeInv_run iv K b hbK hpos hchain _ (b, b + 1) (runStack iv b) [] ?_
      refine ⟨rfl, le_refl _, rfl, List.isChain_singleton _, rfl, List.isChain_nil, Or.inl (by simp), ?_,
        by simp, ih (by omega), by simp, runStack_means iv b, consec_runStack iv b⟩
      simp [marks]
  exact key K (le_refl K)

/-- **Final pools have both means one** under uniform margins.
Informal: the first pool starts at 0 and the prefix hypothesis (`F(x, y) ≤ min(x, y)`) gives both its
means ≤ 1. By `runStack_means` every pool then has both means ≤ 1, and since the totals agree
(`Σ df = Σ dx = Σ dy`) every mean is exactly 1, so each charge equals `Δx` and the charges sum to `m`. -/
theorem runStack_charges (K : ℕ) (m : ℝ) (hpos : ∀ k < K, 0 < (iv k).dx ∧ 0 < (iv k).dy ∧ 0 < (iv k).df)
    (hpre : ∀ k ≤ K, segDf iv (0, k) ≤ segDx iv (0, k) ∧ segDf iv (0, k) ≤ segDy iv (0, k))
    (htot : segDx iv (0, K) = m ∧ segDy iv (0, K) = m ∧ segDf iv (0, K) = m) :
    ((runStack iv K).map (charge iv)).sum = m := by
  have hle := pool_means_le_one iv K hpos hpre
  have hpart := runStack_partition iv K
  have tot : ∀ f : ℕ → ℝ, ∑ k ∈ range K, f k = ∑ k ∈ Ico 0 K, f k := fun f => by
    rw [Finset.range_eq_Ico]
  have sX : ((runStack iv K).map (segDx iv)).sum = m := by
    rw [← hpart.2.1, tot]
    exact htot.1
  have sY : ((runStack iv K).map (segDy iv)).sum = m := by
    rw [← hpart.2.2.1, tot]
    exact htot.2.1
  have sF : ((runStack iv K).map (segDf iv)).sum = m := by
    rw [← hpart.2.2.2, tot]
    exact htot.2.2
  have eqX := list_sum_zero (fun P => segDx iv P - segDf iv P) (runStack iv K)
    (fun P hP => sub_nonneg.mpr (hle P hP).1) (by rw [list_sum_sub, sX, sF, sub_self])
  have eqY := list_sum_zero (fun P => segDy iv P - segDf iv P) (runStack iv K)
    (fun P hP => sub_nonneg.mpr (hle P hP).2) (by rw [list_sum_sub, sY, sF, sub_self])
  have hcharge : ∀ P ∈ runStack iv K, charge iv P = segDx iv P := by
    intro P hP
    have hPpos := pool_pos iv hpos (consec_mem _ _ (consec_runStack iv K) P hP).1
      (consec_mem _ _ (consec_runStack iv K) P hP).2
    have e : segDy iv P - segDf iv P = 0 := eqY P hP
    have hy : segDy iv P = segDf iv P := by linarith
    have hdf := hPpos.2.2.ne'
    unfold charge
    rw [hy]
    field_simp
  rw [List.map_congr_left hcharge, sX]

/-- **Proposition 6, abstract form**: the marks sum to at most `m`. -/
theorem marks_le (K : ℕ) (m : ℝ) (hpos : ∀ k < K, 0 < (iv k).dx ∧ 0 < (iv k).dy ∧ 0 < (iv k).df)
    (hchain : ChainHyp iv K)
    (hpre : ∀ k ≤ K, segDf iv (0, k) ≤ segDx iv (0, k) ∧ segDf iv (0, k) ≤ segDy iv (0, k))
    (htot : segDx iv (0, K) = m ∧ segDy iv (0, K) = m ∧ segDf iv (0, K) = m) :
    ∑ k ∈ range K, (iv k).ρ ≤ m := by
  rw [(runStack_partition iv K).1, ← runStack_charges iv K m hpos hpre htot]
  exact List.sum_le_sum fun P hP => runStack_invariant iv K hpos hchain P hP

end LohBlueprint

-- ===== M4Windows =====

/-!
# M4a. Shifted windows (paper §5.1)

Selected births `cell 0, …, cell (K−1)` (in processing order, the first processed cell first) have
cutoffs `cut k` (lower-left vertex), and `cut K = (R, C)` is the far corner. Interval `k` runs from
`cut k` to `cut (k+1)`.
* `cutoffs_increasing`: cutoffs increase strictly in both axes and every interval has positive mass.
* `window_bound`: the marked inverse density of interval `k` is at most `Δx Δy / Δf` (the singleton case
  of `ChainHyp`).
-/

open Finset
open scoped Classical

noncomputable section

namespace LohBlueprint

/-- The interval data of a grid between consecutive selected cutoffs. -/
def gridIval (G : Grid) (cut : ℕ → ℕ × ℕ) (cell : ℕ → Fin G.R × Fin G.C) (k : ℕ) : Ival :=
  ⟨G.X (cut (k + 1)).1 - G.X (cut k).1, G.Y (cut (k + 1)).2 - G.Y (cut k).2,
   G.cum (cut (k + 1)).1 (cut (k + 1)).2 - G.cum (cut k).1 (cut k).2, G.invDensity (cell k)⟩

/-- Selected births in processing order, the first processed cell first, then the far corner. -/
structure Selected (G : Grid) (π : Processing G) (K : ℕ) (cut : ℕ → ℕ × ℕ)
    (cell : ℕ → Fin G.R × Fin G.C) : Prop where
  pos : 0 < K
  birth : ∀ k < K, π.IsBirth (cell k)
  cut_eq : ∀ k < K, cut k = ((cell k).1.val, (cell k).2.val)
  ordered : ∀ k, k + 1 < K → π.rank (cell k) < π.rank (cell (k + 1))
  first : ∀ c, G.Occ c → π.rank (cell 0) ≤ π.rank c
  last : cut K = (G.R, G.C)

/-- A later birth lies in a strictly later row: just before it is processed its row has no processed
mass, while the earlier birth's row has some, and processed row masses are nonincreasing (progress). -/
lemma birth_row_lt (G : Grid) (π : Processing G) (hM : π.Progress) (c c' : Fin G.R × Fin G.C)
    (hc : π.IsBirth c) (hc' : π.IsBirth c') (hlt : π.rank c < π.rank c') : c.1.val < c'.1.val := by
  by_contra h
  push Not at h
  have hle : c'.1 ≤ c.1 := h
  rcases hle.eq_or_lt with heq | hlt'
  · have hocc : G.Occ (c'.1, c.2) := by
      rw [heq]
      exact hc.1
    have h5 := hc'.2.1 c.2 hocc
    rw [heq] at h5
    simp only [Prod.mk.eta] at h5
    omega
  · have h0 : π.rowDone (π.rank c') c'.1 = 0 := by
      unfold Processing.rowDone
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hr
      · by_contra hne
        have hocc : G.Occ (c'.1, j) := lt_of_le_of_ne (G.a_nonneg _ _) (Ne.symm hne)
        have h6 := hc'.2.1 j hocc
        omega
      · rfl
    have hpos : G.a c.1 c.2 ≤ π.rowDone (π.rank c') c.1 := by
      unfold Processing.rowDone
      have h7 := Finset.single_le_sum
        (f := fun j => if π.rank (c.1, j) < π.rank c' then G.a c.1 j else 0)
        (fun j _ => by split_ifs <;> first | exact G.a_nonneg _ _ | exact le_refl 0) (Finset.mem_univ c.2)
      simp only [Prod.mk.eta, if_pos hlt] at h7
      exact h7
    have h8 := (hM (π.rank c')).1 c'.1 c.1 hlt'.le
    rw [h0, zero_div] at h8
    have h9 : 0 < π.rowDone (π.rank c') c.1 / G.dx c.1 :=
      div_pos (lt_of_lt_of_le hc.1 hpos) (G.dx_pos _)
    linarith

/-- The same for columns. -/
lemma birth_col_lt (G : Grid) (π : Processing G) (hM : π.Progress) (c c' : Fin G.R × Fin G.C)
    (hc : π.IsBirth c) (hc' : π.IsBirth c') (hlt : π.rank c < π.rank c') : c.2.val < c'.2.val := by
  by_contra h
  push Not at h
  have hle : c'.2 ≤ c.2 := h
  rcases hle.eq_or_lt with heq | hlt'
  · have hocc : G.Occ (c.1, c'.2) := by
      rw [heq]
      exact hc.1
    have h5 := hc'.2.2 c.1 hocc
    rw [heq] at h5
    simp only [Prod.mk.eta] at h5
    omega
  · have h0 : π.colDone (π.rank c') c'.2 = 0 := by
      unfold Processing.colDone
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with hr
      · by_contra hne
        have hocc : G.Occ (i, c'.2) := lt_of_le_of_ne (G.a_nonneg _ _) (Ne.symm hne)
        have h6 := hc'.2.2 i hocc
        omega
      · rfl
    have hpos : G.a c.1 c.2 ≤ π.colDone (π.rank c') c.2 := by
      unfold Processing.colDone
      have h7 := Finset.single_le_sum
        (f := fun i => if π.rank (i, c.2) < π.rank c' then G.a i c.2 else 0)
        (fun i _ => by split_ifs <;> first | exact G.a_nonneg _ _ | exact le_refl 0) (Finset.mem_univ c.1)
      simp only [Prod.mk.eta, if_pos hlt] at h7
      exact h7
    have h8 := (hM (π.rank c')).2 c'.2 c.2 hlt'.le
    rw [h0, zero_div] at h8
    have h9 : 0 < π.colDone (π.rank c') c.2 / G.dy c.2 :=
      div_pos (lt_of_lt_of_le hc.1 hpos) (G.dy_pos _)
    linarith

/-- The first processed occupied cell is in row 0. -/
lemma first_row_zero (G : Grid) (π : Processing G) (hM : π.Progress) (c : Fin G.R × Fin G.C)
    (hc : G.Occ c) (hfirst : ∀ c', G.Occ c' → π.rank c ≤ π.rank c') : c.1.val = 0 := by
  by_contra h
  have hR : 0 < G.R := lt_of_le_of_lt (Nat.zero_le _) c.1.isLt
  have h0 : π.rowDone (π.rank c + 1) ⟨0, hR⟩ = 0 := by
    unfold Processing.rowDone
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hr
    · by_contra hne
      have hocc : G.Occ (⟨0, hR⟩, j) := lt_of_le_of_ne (G.a_nonneg _ _) (Ne.symm hne)
      have h6 := hfirst _ hocc
      have heq : π.rank (⟨0, hR⟩, j) = π.rank c := by omega
      have h7 := congrArg (fun x : Fin G.R × Fin G.C => x.1.val) (π.inj heq)
      simp only at h7
      exact h (h7.symm)
    · rfl
  have hpos : G.a c.1 c.2 ≤ π.rowDone (π.rank c + 1) c.1 := by
    unfold Processing.rowDone
    have h7 := Finset.single_le_sum
      (f := fun j => if π.rank (c.1, j) < π.rank c + 1 then G.a c.1 j else 0)
      (fun j _ => by split_ifs <;> first | exact G.a_nonneg _ _ | exact le_refl 0) (Finset.mem_univ c.2)
    simp only [Prod.mk.eta, if_pos (Nat.lt_succ_self _)] at h7
    exact h7
  have h8 := (hM (π.rank c + 1)).1 ⟨0, hR⟩ c.1 (Fin.mk_le_of_le_val (Nat.zero_le _))
  rw [h0, zero_div] at h8
  have h9 : 0 < π.rowDone (π.rank c + 1) c.1 / G.dx c.1 :=
    div_pos (lt_of_lt_of_le hc hpos) (G.dx_pos _)
  linarith

/-- The first processed occupied cell is in column 0. -/
lemma first_col_zero (G : Grid) (π : Processing G) (hM : π.Progress) (c : Fin G.R × Fin G.C)
    (hc : G.Occ c) (hfirst : ∀ c', G.Occ c' → π.rank c ≤ π.rank c') : c.2.val = 0 := by
  by_contra h
  have hC : 0 < G.C := lt_of_le_of_lt (Nat.zero_le _) c.2.isLt
  have h0 : π.colDone (π.rank c + 1) ⟨0, hC⟩ = 0 := by
    unfold Processing.colDone
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hr
    · by_contra hne
      have hocc : G.Occ (i, ⟨0, hC⟩) := lt_of_le_of_ne (G.a_nonneg _ _) (Ne.symm hne)
      have h6 := hfirst _ hocc
      have heq : π.rank (i, ⟨0, hC⟩) = π.rank c := by omega
      have h7 := congrArg (fun x : Fin G.R × Fin G.C => x.2.val) (π.inj heq)
      simp only at h7
      exact h (h7.symm)
    · rfl
  have hpos : G.a c.1 c.2 ≤ π.colDone (π.rank c + 1) c.2 := by
    unfold Processing.colDone
    have h7 := Finset.single_le_sum
      (f := fun i => if π.rank (i, c.2) < π.rank c + 1 then G.a i c.2 else 0)
      (fun i _ => by split_ifs <;> first | exact G.a_nonneg _ _ | exact le_refl 0) (Finset.mem_univ c.1)
    simp only [Prod.mk.eta, if_pos (Nat.lt_succ_self _)] at h7
    exact h7
  have h8 := (hM (π.rank c + 1)).2 ⟨0, hC⟩ c.2 (Fin.mk_le_of_le_val (Nat.zero_le _))
  rw [h0, zero_div] at h8
  have h9 : 0 < π.colDone (π.rank c + 1) c.2 / G.dy c.2 :=
    div_pos (lt_of_lt_of_le hc hpos) (G.dy_pos _)
  linarith

/-- Crossing past row `r` raises the `x`-coordinate by at least its width. -/
lemma X_gap (G : Grid) (r : Fin G.R) (i' : ℕ) (h : r.val < i') : G.dx r ≤ G.X i' - G.X r.val := by
  unfold Grid.X
  rw [← Finset.sum_sub_distrib]
  have h1 := Finset.single_le_sum
    (f := fun q : Fin G.R => (if q.val < i' then G.dx q else 0) - (if q.val < r.val then G.dx q else 0))
    (fun q _ => by
      have := G.dx_pos q
      split_ifs <;> first | (exfalso; omega) | linarith)
    (Finset.mem_univ r)
  simp only [if_pos h, lt_self_iff_false, if_false, sub_zero] at h1
  exact h1

/-- Crossing past column `c` raises the `y`-coordinate by at least its width. -/
lemma Y_gap (G : Grid) (c : Fin G.C) (j' : ℕ) (h : c.val < j') : G.dy c ≤ G.Y j' - G.Y c.val := by
  unfold Grid.Y
  rw [← Finset.sum_sub_distrib]
  have h1 := Finset.single_le_sum
    (f := fun q : Fin G.C => (if q.val < j' then G.dy q else 0) - (if q.val < c.val then G.dy q else 0))
    (fun q _ => by
      have := G.dy_pos q
      split_ifs <;> first | (exfalso; omega) | linarith)
    (Finset.mem_univ c)
  simp only [if_pos h, lt_self_iff_false, if_false, sub_zero] at h1
  exact h1

/-- The cumulative mass grows by at least the mass of a cell that the larger corner passes. -/
lemma cum_gap (G : Grid) (c : Fin G.R × Fin G.C) (i' j' : ℕ) (h1 : c.1.val < i') (h2 : c.2.val < j') :
    G.a c.1 c.2 ≤ G.cum i' j' - G.cum c.1.val c.2.val := by
  unfold Grid.cum
  rw [← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  have hg : ∀ (r : Fin G.R) (q : Fin G.C), 0 ≤ (if r.val < i' ∧ q.val < j' then G.a r q else 0) -
      (if r.val < c.1.val ∧ q.val < c.2.val then G.a r q else 0) := fun r q => by
    have := G.a_nonneg r q
    split_ifs with ha hb <;> first | linarith | (exfalso; omega)
  have hrow := Finset.single_le_sum
    (f := fun q : Fin G.C => (if c.1.val < i' ∧ q.val < j' then G.a c.1 q else 0) -
      (if c.1.val < c.1.val ∧ q.val < c.2.val then G.a c.1 q else 0))
    (fun q _ => hg c.1 q) (Finset.mem_univ c.2)
  have hall := Finset.single_le_sum
    (f := fun r : Fin G.R => ∑ q : Fin G.C, ((if r.val < i' ∧ q.val < j' then G.a r q else 0) -
      (if r.val < c.1.val ∧ q.val < c.2.val then G.a r q else 0)))
    (fun r _ => Finset.sum_nonneg fun q _ => hg r q) (Finset.mem_univ c.1)
  simp only [h1, h2, true_and, lt_self_iff_false, false_and, if_true, if_false, sub_zero] at hrow hall
  exact le_trans hrow hall

/-- **Cutoffs increase strictly** (§5.1) and the first cutoff is the origin.
Informal: by monotone progress the first processed cell is in row 0 and column 0. A birth's row and
column are fresh, and earlier occupied lanes cannot lie beyond a fresh lane (precedence and progress), so
later birth cutoffs are strictly larger in both axes. The interval mass is positive because the starting
birth cell lies inside the window. -/
theorem cutoffs_increasing (G : Grid) (π : Processing G) (_hm : G.Margins1) (_hP : π.Precedence)
    (hM : π.Progress) (K : ℕ) (cut : ℕ → ℕ × ℕ) (cell : ℕ → Fin G.R × Fin G.C)
    (hS : Selected G π K cut cell) :
    cut 0 = (0, 0) ∧ ∀ k < K, 0 < (gridIval G cut cell k).dx ∧ 0 < (gridIval G cut cell k).dy ∧
      0 < (gridIval G cut cell k).df := by
  have hnext : ∀ k < K, (cell k).1.val < (cut (k + 1)).1 ∧ (cell k).2.val < (cut (k + 1)).2 := by
    intro k hk
    by_cases hk1 : k + 1 < K
    · rw [hS.cut_eq (k + 1) hk1]
      have hr := hS.ordered k hk1
      exact ⟨birth_row_lt G π hM _ _ (hS.birth k hk) (hS.birth (k + 1) hk1) hr,
        birth_col_lt G π hM _ _ (hS.birth k hk) (hS.birth (k + 1) hk1) hr⟩
    · have e : k + 1 = K := by omega
      rw [e, hS.last]
      exact ⟨(cell k).1.isLt, (cell k).2.isLt⟩
  refine ⟨?_, fun k hk => ?_⟩
  · rw [hS.cut_eq 0 hS.pos]
    have hb := hS.birth 0 hS.pos
    rw [first_row_zero G π hM _ hb.1 hS.first, first_col_zero G π hM _ hb.1 hS.first]
  · obtain ⟨h1, h2⟩ := hnext k hk
    simp only [gridIval]
    rw [hS.cut_eq k hk]
    have hocc := (hS.birth k hk).1
    refine ⟨lt_of_lt_of_le (G.dx_pos _) (X_gap G _ _ h1), lt_of_lt_of_le (G.dy_pos _) (Y_gap G _ _ h2),
      lt_of_lt_of_le hocc (cum_gap G _ _ _ h1 h2)⟩

/-- Vertex spacing along rows, extended by `1` past the grid. -/
def Grid.hxs (G : Grid) (k : ℕ) : ℝ := if h : k < G.R then G.dx ⟨k, h⟩ else 1
/-- Vertex spacing along columns, extended by `1` past the grid. -/
def Grid.hys (G : Grid) (k : ℕ) : ℝ := if h : k < G.C then G.dy ⟨k, h⟩ else 1

lemma X_succ (G : Grid) (k : ℕ) (hk : k < G.R) : G.X (k + 1) - G.X k = G.dx ⟨k, hk⟩ := by
  unfold Grid.X
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro r _ hr
    have hr' : r.val ≠ k := fun h => hr (Fin.ext h)
    split_ifs <;> first | (exfalso; omega) | ring
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma Y_succ (G : Grid) (k : ℕ) (hk : k < G.C) : G.Y (k + 1) - G.Y k = G.dy ⟨k, hk⟩ := by
  unfold Grid.Y
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro r _ hr
    have hr' : r.val ≠ k := fun h => hr (Fin.ext h)
    split_ifs <;> first | (exfalso; omega) | ring
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma cum_mono (G : Grid) {i i' j j' : ℕ} (hi : i ≤ i') (hj : j ≤ j') : G.cum i j ≤ G.cum i' j' := by
  unfold Grid.cum
  refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun c _ => ?_
  have := G.a_nonneg r c
  split_ifs <;> first | exact le_refl _ | exact this | (exfalso; omega)

lemma birth_rowDone_zero (G : Grid) (π : Processing G) (c : Fin G.R × Fin G.C) (hc : π.IsBirth c) :
    π.rowDone (π.rank c) c.1 = 0 := by
  unfold Processing.rowDone
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs with hr
  · by_contra hne
    have hocc : G.Occ (c.1, j) := lt_of_le_of_ne (G.a_nonneg _ _) (Ne.symm hne)
    have h6 := hc.2.1 j hocc
    omega
  · rfl

lemma birth_colDone_zero (G : Grid) (π : Processing G) (c : Fin G.R × Fin G.C) (hc : π.IsBirth c) :
    π.colDone (π.rank c) c.2 = 0 := by
  unfold Processing.colDone
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs with hr
  · by_contra hne
    have hocc : G.Occ (i, c.2) := lt_of_le_of_ne (G.a_nonneg _ _) (Ne.symm hne)
    have h6 := hc.2.2 i hocc
    omega
  · rfl

/-- At the time of a birth `c'`, a column left of it has processed exactly its mass above `c'`. -/
lemma colDone_at_birth (G : Grid) (π : Processing G) (hP : π.Precedence) (hM : π.Progress)
    (c' : Fin G.R × Fin G.C) (hc' : π.IsBirth c') (j : Fin G.C) (hj : j.val < c'.2.val) :
    π.colDone (π.rank c') j = ∑ r : Fin G.R, if r.val < c'.1.val then G.a r j else 0 := by
  unfold Processing.colDone
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : r.val < c'.1.val
  · rw [if_pos hr]
    by_cases ho : G.Occ (r, j)
    · have hne : (r, j) ≠ c' := by
        intro h
        apply absurd hj
        rw [← h]
        exact lt_irrefl _
      have hlt := hP (r, j) c' ho hc'.1 hne (Fin.le_iff_val_le_val.mpr hr.le)
        (Fin.le_iff_val_le_val.mpr hj.le)
      rw [if_pos hlt]
    · have ha : G.a r j = 0 := le_antisymm (not_lt.mp ho) (G.a_nonneg _ _)
      simp [ha]
  · rw [if_neg hr]
    by_contra hne
    split_ifs at hne with hlt
    · have hpos : 0 < G.a r j := lt_of_le_of_ne (G.a_nonneg _ _) (Ne.symm hne)
      have h0 := birth_rowDone_zero G π c' hc'
      have hle : G.a r j ≤ π.rowDone (π.rank c') r := by
        unfold Processing.rowDone
        have h7 := Finset.single_le_sum
          (f := fun q => if π.rank (r, q) < π.rank c' then G.a r q else 0)
          (fun q _ => by split_ifs <;> first | exact G.a_nonneg _ _ | exact le_refl 0) (Finset.mem_univ j)
        simp only [if_pos hlt] at h7
        exact h7
      have h8 := (hM (π.rank c')).1 c'.1 r (Fin.le_iff_val_le_val.mpr (not_lt.mp hr))
      rw [h0, zero_div] at h8
      have h9 : 0 < π.rowDone (π.rank c') r / G.dx r := div_pos (lt_of_lt_of_le hpos hle) (G.dx_pos _)
      linarith
    · exact hne rfl

/-- At the time of a birth `c'`, a row above it has processed exactly its mass left of `c'`. -/
lemma rowDone_at_birth (G : Grid) (π : Processing G) (hP : π.Precedence) (hM : π.Progress)
    (c' : Fin G.R × Fin G.C) (hc' : π.IsBirth c') (i : Fin G.R) (hi : i.val < c'.1.val) :
    π.rowDone (π.rank c') i = ∑ q : Fin G.C, if q.val < c'.2.val then G.a i q else 0 := by
  unfold Processing.rowDone
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : q.val < c'.2.val
  · rw [if_pos hq]
    by_cases ho : G.Occ (i, q)
    · have hne : (i, q) ≠ c' := by
        intro h
        apply absurd hi
        rw [← h]
        exact lt_irrefl _
      have hlt := hP (i, q) c' ho hc'.1 hne (Fin.le_iff_val_le_val.mpr hi.le)
        (Fin.le_iff_val_le_val.mpr hq.le)
      rw [if_pos hlt]
    · have ha : G.a i q = 0 := le_antisymm (not_lt.mp ho) (G.a_nonneg _ _)
      simp [ha]
  · rw [if_neg hq]
    by_contra hne
    split_ifs at hne with hlt
    · have hpos : 0 < G.a i q := lt_of_le_of_ne (G.a_nonneg _ _) (Ne.symm hne)
      have h0 := birth_colDone_zero G π c' hc'
      have hle : G.a i q ≤ π.colDone (π.rank c') q := by
        unfold Processing.colDone
        have h7 := Finset.single_le_sum
          (f := fun r => if π.rank (r, q) < π.rank c' then G.a r q else 0)
          (fun r _ => by split_ifs <;> first | exact G.a_nonneg _ _ | exact le_refl 0) (Finset.mem_univ i)
        simp only [if_pos hlt] at h7
        exact h7
      have h8 := (hM (π.rank c')).2 c'.2 q (Fin.le_iff_val_le_val.mpr (not_lt.mp hq))
      rw [h0, zero_div] at h8
      have h9 : 0 < π.colDone (π.rank c') q / G.dy q := div_pos (lt_of_lt_of_le hpos hle) (G.dy_pos _)
      linarith
    · exact hne rfl

/-- The next cutoff lies strictly beyond the birth cell and inside the grid. -/
lemma next_cut_bounds (G : Grid) (π : Processing G) (hM : π.Progress) (K : ℕ) (cut : ℕ → ℕ × ℕ)
    (cell : ℕ → Fin G.R × Fin G.C) (hS : Selected G π K cut cell) (k : ℕ) (hk : k < K) :
    (cell k).1.val < (cut (k + 1)).1 ∧ (cell k).2.val < (cut (k + 1)).2 ∧
      (cut (k + 1)).1 ≤ G.R ∧ (cut (k + 1)).2 ≤ G.C := by
  have hb := hS.birth k hk
  by_cases hk1 : k + 1 < K
  · rw [hS.cut_eq (k + 1) hk1]
    have hr := hS.ordered k hk1
    exact ⟨birth_row_lt G π hM _ _ hb (hS.birth (k + 1) hk1) hr,
      birth_col_lt G π hM _ _ hb (hS.birth (k + 1) hk1) hr, (cell (k + 1)).1.isLt.le,
      (cell (k + 1)).2.isLt.le⟩
  · have e : k + 1 = K := by omega
    rw [e, hS.last]
    exact ⟨(cell k).1.isLt, (cell k).2.isLt, le_rfl, le_rfl⟩

/-- Far column edge of a window: the column slopes of `F(x_far, ·)` are nonincreasing. -/
lemma far_col_slope (G : Grid) (π : Processing G) (hm : G.Margins1) (hP : π.Precedence)
    (hM : π.Progress) (K : ℕ) (cut : ℕ → ℕ × ℕ) (cell : ℕ → Fin G.R × Fin G.C)
    (hS : Selected G π K cut cell) (k : ℕ) (hk : k < K) (j j' : Fin G.C) (hjj : j ≤ j')
    (hj' : j'.val < (cut (k + 1)).2) :
    (∑ r : Fin G.R, if r.val < (cut (k + 1)).1 then G.a r j' else 0) / G.dy j' ≤
    (∑ r : Fin G.R, if r.val < (cut (k + 1)).1 then G.a r j else 0) / G.dy j := by
  by_cases hk1 : k + 1 < K
  · have hb := hS.birth (k + 1) hk1
    have hc := hS.cut_eq (k + 1) hk1
    rw [hc] at hj' ⊢
    have hj : j.val < (cell (k + 1)).2.val := lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hjj) hj'
    rw [← colDone_at_birth G π hP hM _ hb j hj, ← colDone_at_birth G π hP hM _ hb j' hj']
    exact (hM _).2 j j' hjj
  · have e : k + 1 = K := by omega
    rw [e, hS.last]
    have h1 : ∀ c : Fin G.C, (∑ r : Fin G.R, if r.val < G.R then G.a r c else 0) / G.dy c = 1 := by
      intro c
      have e2 : (∑ r : Fin G.R, if r.val < G.R then G.a r c else 0) = ∑ r : Fin G.R, G.a r c :=
        Finset.sum_congr rfl fun r _ => if_pos r.isLt
      rw [e2, hm.2 c]
      exact div_self (G.dy_pos c).ne'
    rw [h1, h1]

/-- Far row edge of a window: the row slopes of `F(·, y_far)` are nonincreasing. -/
lemma far_row_slope (G : Grid) (π : Processing G) (hm : G.Margins1) (hP : π.Precedence)
    (hM : π.Progress) (K : ℕ) (cut : ℕ → ℕ × ℕ) (cell : ℕ → Fin G.R × Fin G.C)
    (hS : Selected G π K cut cell) (k : ℕ) (hk : k < K) (i i' : Fin G.R) (hii : i ≤ i')
    (hi' : i'.val < (cut (k + 1)).1) :
    (∑ q : Fin G.C, if q.val < (cut (k + 1)).2 then G.a i' q else 0) / G.dx i' ≤
    (∑ q : Fin G.C, if q.val < (cut (k + 1)).2 then G.a i q else 0) / G.dx i := by
  by_cases hk1 : k + 1 < K
  · have hb := hS.birth (k + 1) hk1
    have hc := hS.cut_eq (k + 1) hk1
    rw [hc] at hi' ⊢
    have hi : i.val < (cell (k + 1)).1.val := lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hii) hi'
    rw [← rowDone_at_birth G π hP hM _ hb i hi, ← rowDone_at_birth G π hP hM _ hb i' hi']
    exact (hM _).1 i i' hii
  · have e : k + 1 = K := by omega
    rw [e, hS.last]
    have h1 : ∀ r : Fin G.R, (∑ q : Fin G.C, if q.val < G.C then G.a r q else 0) / G.dx r = 1 := by
      intro r
      have e2 : (∑ q : Fin G.C, if q.val < G.C then G.a r q else 0) = ∑ q : Fin G.C, G.a r q :=
        Finset.sum_congr rfl fun q _ => if_pos q.isLt
      rw [e2, hm.1 r]
      exact div_self (G.dx_pos r).ne'
    rw [h1, h1]

/-- A sequence with nonincreasing slopes (with respect to increasing positions `Y`) lies above the chord
through its endpoints. -/
lemma chord_below (f Y : ℕ → ℝ) (n : ℕ) (hY : ∀ t < n, Y t < Y (t + 1))
    (hs : ∀ t, t + 1 < n → (f (t + 1 + 1) - f (t + 1)) / (Y (t + 1 + 1) - Y (t + 1)) ≤
      (f (t + 1) - f t) / (Y (t + 1) - Y t))
    (b : ℕ) (hb : b ≤ n) : (f n - f 0) * (Y b - Y 0) ≤ (f b - f 0) * (Y n - Y 0) := by
  have hanti : ∀ t t', t ≤ t' → t' < n →
      (f (t' + 1) - f t') / (Y (t' + 1) - Y t') ≤ (f (t + 1) - f t) / (Y (t + 1) - Y t) := by
    intro t t' htt'
    induction t', htt' using Nat.le_induction with
    | base => intro _; exact le_refl _
    | succ t' _ ih => intro h; exact le_trans (hs t' h) (ih (by omega))
  have hinc : ∀ t < n, f (t + 1) - f t =
      (f (t + 1) - f t) / (Y (t + 1) - Y t) * (Y (t + 1) - Y t) := by
    intro t ht
    rw [div_mul_cancel₀ _ (sub_pos.mpr (hY t ht)).ne']
  have hYmono : ∀ t, t ≤ n → Y 0 ≤ Y t := by
    intro t
    induction t with
    | zero => intro _; exact le_refl _
    | succ t ih => intro h; exact le_trans (ih (by omega)) (hY t (by omega)).le
  have hD : 0 ≤ Y n - Y 0 := sub_nonneg.mpr (hYmono n le_rfl)
  have hstep : ∀ t < n, ((f (t + 1) - f 0) * (Y n - Y 0) - (f n - f 0) * (Y (t + 1) - Y 0)) -
      ((f t - f 0) * (Y n - Y 0) - (f n - f 0) * (Y t - Y 0)) =
      (Y (t + 1) - Y t) * ((f (t + 1) - f t) / (Y (t + 1) - Y t) * (Y n - Y 0) - (f n - f 0)) := by
    intro t ht
    have h := hinc t ht
    linear_combination (Y n - Y 0) * h
  suffices h : 0 ≤ (f b - f 0) * (Y n - Y 0) - (f n - f 0) * (Y b - Y 0) by linarith
  rcases Nat.eq_zero_or_pos b with hb0 | hb0
  · subst hb0
    simp
  by_cases hcase : f n - f 0 ≤ (f (b - 1 + 1) - f (b - 1)) / (Y (b - 1 + 1) - Y (b - 1)) * (Y n - Y 0)
  · have key : ∀ t, t ≤ b → 0 ≤ (f t - f 0) * (Y n - Y 0) - (f n - f 0) * (Y t - Y 0) := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        have h1 := hstep t (by omega)
        have h2 := hanti t (b - 1) (by omega) (by omega)
        have h2' := mul_le_mul_of_nonneg_right h2 hD
        have h3 : 0 ≤ (Y (t + 1) - Y t) *
            ((f (t + 1) - f t) / (Y (t + 1) - Y t) * (Y n - Y 0) - (f n - f 0)) :=
          mul_nonneg (sub_pos.mpr (hY t (by omega))).le (by linarith)
        linarith [ih (by omega)]
    exact key b le_rfl
  · push Not at hcase
    have key : ∀ j, b + j ≤ n → (f (b + j) - f 0) * (Y n - Y 0) - (f n - f 0) * (Y (b + j) - Y 0) ≤
        (f b - f 0) * (Y n - Y 0) - (f n - f 0) * (Y b - Y 0) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have h1 := hstep (b + j) (by omega)
        have h2 := hanti (b - 1) (b + j) (by omega) (by omega)
        have h2' := mul_le_mul_of_nonneg_right h2 hD
        have h3 : (Y (b + j + 1) - Y (b + j)) *
            ((f (b + j + 1) - f (b + j)) / (Y (b + j + 1) - Y (b + j)) * (Y n - Y 0) - (f n - f 0)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr (hY (b + j) (by omega))).le (by linarith)
        rw [show b + (j + 1) = b + j + 1 by omega]
        linarith [ih (by omega)]
    have h := key (n - b) (by omega)
    rw [show b + (n - b) = n by omega] at h
    have e : (f n - f 0) * (Y n - Y 0) - (f n - f 0) * (Y n - Y 0) = 0 := by ring
    linarith

/-- Shifting a vertex function and subtracting a constant does not change its second difference. -/
lemma d2_shift (F h : ℕ → ℝ) (C : ℝ) (i0 s : ℕ) (hs : 0 < s) :
    d2 (fun a => F (i0 + a) - C) (fun a => h (i0 + a)) s = d2 F h (i0 + s) := by
  unfold d2
  have e1 : i0 + (s - 1) = i0 + s - 1 := by omega
  have e2 : i0 + (s + 1) = i0 + s + 1 := by omega
  simp only [e1, e2]
  ring

/-- A function linear in the vertex `x`-coordinate has zero second difference. -/
lemma d2_X_lin (G : Grid) (g : ℕ → ℝ) (c C0 : ℝ) (i0 s : ℕ) (hg : ∀ k, g k = c * (G.X (i0 + k) - C0))
    (hs : 0 < s) (hR : i0 + s < G.R) : d2 g (fun a => G.hxs (i0 + a)) s = 0 := by
  have hR1 : i0 + s - 1 < G.R := by omega
  have h1 := X_succ G (i0 + s) hR
  have h2 := X_succ G (i0 + s - 1) hR1
  rw [show i0 + s - 1 + 1 = i0 + s by omega] at h2
  have e1 : i0 + (s - 1) = i0 + s - 1 := by omega
  have e2 : i0 + (s + 1) = i0 + s + 1 := by omega
  have e3 : s - 1 + 1 = s := by omega
  unfold d2
  rw [hg (s + 1), hg s, hg (s - 1)]
  simp only [Grid.hxs, e1, e2, dif_pos hR, dif_pos hR1]
  have n1 : c * (G.X (i0 + s + 1) - C0) - c * (G.X (i0 + s) - C0) = c * G.dx ⟨i0 + s, hR⟩ := by
    rw [← h1]; ring
  have n2 : c * (G.X (i0 + s) - C0) - c * (G.X (i0 + s - 1) - C0) = c * G.dx ⟨i0 + s - 1, hR1⟩ := by
    rw [← h2]; ring
  rw [n1, n2, mul_div_assoc, div_self (G.dx_pos _).ne', mul_div_assoc, div_self (G.dx_pos _).ne']
  ring

/-- A function linear in the vertex `y`-coordinate has zero second difference. -/
lemma d2_Y_lin (G : Grid) (g : ℕ → ℝ) (c C0 : ℝ) (j0 s : ℕ) (hg : ∀ k, g k = c * (G.Y (j0 + k) - C0))
    (hs : 0 < s) (hC : j0 + s < G.C) : d2 g (fun a => G.hys (j0 + a)) s = 0 := by
  have hC1 : j0 + s - 1 < G.C := by omega
  have h1 := Y_succ G (j0 + s) hC
  have h2 := Y_succ G (j0 + s - 1) hC1
  rw [show j0 + s - 1 + 1 = j0 + s by omega] at h2
  have e1 : j0 + (s - 1) = j0 + s - 1 := by omega
  have e2 : j0 + (s + 1) = j0 + s + 1 := by omega
  unfold d2
  rw [hg (s + 1), hg s, hg (s - 1)]
  simp only [Grid.hys, e1, e2, dif_pos hC, dif_pos hC1]
  have n1 : c * (G.Y (j0 + s + 1) - C0) - c * (G.Y (j0 + s) - C0) = c * G.dy ⟨j0 + s, hC⟩ := by
    rw [← h1]; ring
  have n2 : c * (G.Y (j0 + s) - C0) - c * (G.Y (j0 + s - 1) - C0) = c * G.dy ⟨j0 + s - 1, hC1⟩ := by
    rw [← h2]; ring
  rw [n1, n2, mul_div_assoc, div_self (G.dy_pos _).ne', mul_div_assoc, div_self (G.dy_pos _).ne']
  ring

/-- **Core of the window bound** (§5.1), in vertex coordinates: for a birth cell `c` and a far corner
`(i1, j1)` whose far edges have nonincreasing slopes, `T · Δx_c Δy_c ≤ a_c · P Q`. -/
lemma window_core (G : Grid) (π : Processing G) (hm : G.Margins1) (hP : π.Precedence)
    (hM : π.Progress) (c : Fin G.R × Fin G.C) (hc : π.IsBirth c) (i1 j1 : ℕ)
    (hi : c.1.val < i1) (hj : c.2.val < j1) (hiR : i1 ≤ G.R) (hjC : j1 ≤ G.C)
    (hcol : ∀ j j' : Fin G.C, j ≤ j' → j'.val < j1 →
      (∑ r : Fin G.R, if r.val < i1 then G.a r j' else 0) / G.dy j' ≤
      (∑ r : Fin G.R, if r.val < i1 then G.a r j else 0) / G.dy j)
    (hrow : ∀ i i' : Fin G.R, i ≤ i' → i'.val < i1 →
      (∑ q : Fin G.C, if q.val < j1 then G.a i' q else 0) / G.dx i' ≤
      (∑ q : Fin G.C, if q.val < j1 then G.a i q else 0) / G.dx i) :
    (G.cum i1 j1 - G.cum c.1.val c.2.val) * (G.dx c.1 * G.dy c.2) ≤
      G.a c.1 c.2 * ((G.X i1 - G.X c.1.val) * (G.Y j1 - G.Y c.2.val)) := by
  have hPpos : 0 < G.X i1 - G.X c.1.val := lt_of_lt_of_le (G.dx_pos _) (X_gap G c.1 i1 hi)
  have hQpos : 0 < G.Y j1 - G.Y c.2.val := lt_of_lt_of_le (G.dy_pos _) (Y_gap G c.2 j1 hj)
  have hPQ : (G.X i1 - G.X c.1.val) * (G.Y j1 - G.Y c.2.val) ≠ 0 := (mul_pos hPpos hQpos).ne'
  obtain ⟨rr, hrr⟩ : ∃ rr : ℝ, rr = (G.cum i1 j1 - G.cum c.1.val c.2.val) /
      ((G.X i1 - G.X c.1.val) * (G.Y j1 - G.Y c.2.val)) := ⟨_, rfl⟩
  have hrrPQ : rr * ((G.X i1 - G.X c.1.val) * (G.Y j1 - G.Y c.2.val)) =
      G.cum i1 j1 - G.cum c.1.val c.2.val := by
    rw [hrr]
    exact div_mul_cancel₀ _ hPQ
  have hYmono : ∀ j j', j ≤ j' → G.Y j ≤ G.Y j' := by
    intro j j' hjj
    unfold Grid.Y
    refine Finset.sum_le_sum fun q _ => ?_
    have := (G.dy_pos q).le
    split_ifs <;> first | exact le_refl _ | exact this | (exfalso; omega)
  have hXmono : ∀ i i', i ≤ i' → G.X i ≤ G.X i' := by
    intro i i' hii
    unfold Grid.X
    refine Finset.sum_le_sum fun q _ => ?_
    have := (G.dx_pos q).le
    split_ifs <;> first | exact le_refl _ | exact this | (exfalso; omega)
  -- far column edge (vertex row `i1`)
  have hfarcol : ∀ t, t ≤ j1 - c.2.val →
      rr * (G.X i1 - G.X c.1.val) * (G.Y (c.2.val + t) - G.Y c.2.val) ≤
        G.cum i1 (c.2.val + t) - G.cum c.1.val c.2.val := by
    intro t ht
    have hslope : ∀ b (hb : c.2.val + b < G.C),
        (G.cum i1 (c.2.val + (b + 1)) - G.cum c.1.val c.2.val - (G.cum i1 (c.2.val + b) - G.cum c.1.val c.2.val)) /
          (G.Y (c.2.val + (b + 1)) - G.Y (c.2.val + b)) =
        (∑ r : Fin G.R, if r.val < i1 then G.a r ⟨c.2.val + b, hb⟩ else 0) / G.dy ⟨c.2.val + b, hb⟩ := by
      intro b hb
      have h1 := cum_col_diff G i1 ⟨c.2.val + b, hb⟩
      have h2 := Y_succ G (c.2.val + b) hb
      rw [show c.2.val + (b + 1) = c.2.val + b + 1 by omega, sub_sub_sub_cancel_right, h2]
      exact congrArg (· / G.dy ⟨c.2.val + b, hb⟩) h1
    have hY : ∀ b < j1 - c.2.val, G.Y (c.2.val + b) < G.Y (c.2.val + (b + 1)) := by
      intro b hb
      have h2 := Y_succ G (c.2.val + b) (by omega)
      have hd := G.dy_pos ⟨c.2.val + b, by omega⟩
      rw [show c.2.val + (b + 1) = c.2.val + b + 1 by omega]
      linarith
    have hch := chord_below (fun b => G.cum i1 (c.2.val + b) - G.cum c.1.val c.2.val)
      (fun b => G.Y (c.2.val + b)) (j1 - c.2.val) hY (fun b hb => by
        show (G.cum i1 (c.2.val + (b + 1 + 1)) - G.cum c.1.val c.2.val -
              (G.cum i1 (c.2.val + (b + 1)) - G.cum c.1.val c.2.val)) /
            (G.Y (c.2.val + (b + 1 + 1)) - G.Y (c.2.val + (b + 1))) ≤
          (G.cum i1 (c.2.val + (b + 1)) - G.cum c.1.val c.2.val -
              (G.cum i1 (c.2.val + b) - G.cum c.1.val c.2.val)) /
            (G.Y (c.2.val + (b + 1)) - G.Y (c.2.val + b))
        rw [hslope (b + 1) (by omega), hslope b (by omega)]
        exact hcol ⟨c.2.val + b, by omega⟩ ⟨c.2.val + (b + 1), by omega⟩
          (Fin.le_iff_val_le_val.mpr (show c.2.val + b ≤ c.2.val + (b + 1) by omega))
          (show c.2.val + (b + 1) < j1 by omega)) t ht
    have hch' : (G.cum i1 (c.2.val + (j1 - c.2.val)) - G.cum c.1.val c.2.val -
          (G.cum i1 (c.2.val + 0) - G.cum c.1.val c.2.val)) * (G.Y (c.2.val + t) - G.Y (c.2.val + 0)) ≤
        (G.cum i1 (c.2.val + t) - G.cum c.1.val c.2.val - (G.cum i1 (c.2.val + 0) - G.cum c.1.val c.2.val)) *
          (G.Y (c.2.val + (j1 - c.2.val)) - G.Y (c.2.val + 0)) := hch
    rw [Nat.add_zero, show c.2.val + (j1 - c.2.val) = j1 by omega] at hch'
    have hA : 0 ≤ G.cum i1 c.2.val - G.cum c.1.val c.2.val := sub_nonneg.mpr (cum_mono G hi.le le_rfl)
    have hy : 0 ≤ (G.Y j1 - G.Y c.2.val) - (G.Y (c.2.val + t) - G.Y c.2.val) := by
      have := hYmono (c.2.val + t) j1 (by omega)
      linarith
    have hAy := mul_nonneg hA hy
    have hTy : (G.cum i1 j1 - G.cum c.1.val c.2.val) * (G.Y (c.2.val + t) - G.Y c.2.val) ≤
        (G.cum i1 (c.2.val + t) - G.cum c.1.val c.2.val) * (G.Y j1 - G.Y c.2.val) := by
      nlinarith [hch', hAy]
    have hmul : rr * (G.X i1 - G.X c.1.val) * (G.Y (c.2.val + t) - G.Y c.2.val) * (G.Y j1 - G.Y c.2.val) ≤
        (G.cum i1 (c.2.val + t) - G.cum c.1.val c.2.val) * (G.Y j1 - G.Y c.2.val) := by
      have e : rr * (G.X i1 - G.X c.1.val) * (G.Y (c.2.val + t) - G.Y c.2.val) * (G.Y j1 - G.Y c.2.val) =
          (rr * ((G.X i1 - G.X c.1.val) * (G.Y j1 - G.Y c.2.val))) * (G.Y (c.2.val + t) - G.Y c.2.val) := by
        ring
      rw [e, hrrPQ]
      exact hTy
    exact le_of_mul_le_mul_right hmul hQpos
  -- far row edge (vertex column `j1`)
  have hfarrow : ∀ s, s ≤ i1 - c.1.val →
      rr * (G.X (c.1.val + s) - G.X c.1.val) * (G.Y j1 - G.Y c.2.val) ≤
        G.cum (c.1.val + s) j1 - G.cum c.1.val c.2.val := by
    intro s hs
    have hslope : ∀ b (hb : c.1.val + b < G.R),
        (G.cum (c.1.val + (b + 1)) j1 - G.cum c.1.val c.2.val - (G.cum (c.1.val + b) j1 - G.cum c.1.val c.2.val)) /
          (G.X (c.1.val + (b + 1)) - G.X (c.1.val + b)) =
        (∑ q : Fin G.C, if q.val < j1 then G.a ⟨c.1.val + b, hb⟩ q else 0) / G.dx ⟨c.1.val + b, hb⟩ := by
      intro b hb
      have h1 := cum_row_diff G ⟨c.1.val + b, hb⟩ j1
      have h2 := X_succ G (c.1.val + b) hb
      rw [show c.1.val + (b + 1) = c.1.val + b + 1 by omega, sub_sub_sub_cancel_right, h2]
      exact congrArg (· / G.dx ⟨c.1.val + b, hb⟩) h1
    have hX : ∀ b < i1 - c.1.val, G.X (c.1.val + b) < G.X (c.1.val + (b + 1)) := by
      intro b hb
      have h2 := X_succ G (c.1.val + b) (by omega)
      have hd := G.dx_pos ⟨c.1.val + b, by omega⟩
      rw [show c.1.val + (b + 1) = c.1.val + b + 1 by omega]
      linarith
    have hch := chord_below (fun b => G.cum (c.1.val + b) j1 - G.cum c.1.val c.2.val)
      (fun b => G.X (c.1.val + b)) (i1 - c.1.val) hX (fun b hb => by
        show (G.cum (c.1.val + (b + 1 + 1)) j1 - G.cum c.1.val c.2.val -
              (G.cum (c.1.val + (b + 1)) j1 - G.cum c.1.val c.2.val)) /
            (G.X (c.1.val + (b + 1 + 1)) - G.X (c.1.val + (b + 1))) ≤
          (G.cum (c.1.val + (b + 1)) j1 - G.cum c.1.val c.2.val -
              (G.cum (c.1.val + b) j1 - G.cum c.1.val c.2.val)) /
            (G.X (c.1.val + (b + 1)) - G.X (c.1.val + b))
        rw [hslope (b + 1) (by omega), hslope b (by omega)]
        exact hrow ⟨c.1.val + b, by omega⟩ ⟨c.1.val + (b + 1), by omega⟩
          (Fin.le_iff_val_le_val.mpr (show c.1.val + b ≤ c.1.val + (b + 1) by omega))
          (show c.1.val + (b + 1) < i1 by omega)) s hs
    have hch' : (G.cum (c.1.val + (i1 - c.1.val)) j1 - G.cum c.1.val c.2.val -
          (G.cum (c.1.val + 0) j1 - G.cum c.1.val c.2.val)) * (G.X (c.1.val + s) - G.X (c.1.val + 0)) ≤
        (G.cum (c.1.val + s) j1 - G.cum c.1.val c.2.val - (G.cum (c.1.val + 0) j1 - G.cum c.1.val c.2.val)) *
          (G.X (c.1.val + (i1 - c.1.val)) - G.X (c.1.val + 0)) := hch
    rw [Nat.add_zero, show c.1.val + (i1 - c.1.val) = i1 by omega] at hch'
    have hA : 0 ≤ G.cum c.1.val j1 - G.cum c.1.val c.2.val := sub_nonneg.mpr (cum_mono G le_rfl hj.le)
    have hx : 0 ≤ (G.X i1 - G.X c.1.val) - (G.X (c.1.val + s) - G.X c.1.val) := by
      have := hXmono (c.1.val + s) i1 (by omega)
      linarith
    have hAx := mul_nonneg hA hx
    have hTx : (G.cum i1 j1 - G.cum c.1.val c.2.val) * (G.X (c.1.val + s) - G.X c.1.val) ≤
        (G.cum (c.1.val + s) j1 - G.cum c.1.val c.2.val) * (G.X i1 - G.X c.1.val) := by
      nlinarith [hch', hAx]
    have hmul : rr * (G.X (c.1.val + s) - G.X c.1.val) * (G.Y j1 - G.Y c.2.val) * (G.X i1 - G.X c.1.val) ≤
        (G.cum (c.1.val + s) j1 - G.cum c.1.val c.2.val) * (G.X i1 - G.X c.1.val) := by
      have e : rr * (G.X (c.1.val + s) - G.X c.1.val) * (G.Y j1 - G.Y c.2.val) * (G.X i1 - G.X c.1.val) =
          (rr * ((G.X i1 - G.X c.1.val) * (G.Y j1 - G.Y c.2.val))) * (G.X (c.1.val + s) - G.X c.1.val) := by
        ring
      rw [e, hrrPQ]
      exact hTx
    exact le_of_mul_le_mul_right hmul hPpos
  -- boundary
  have hbd : ∀ s t, s ≤ i1 - c.1.val → t ≤ j1 - c.2.val →
      (s = 0 ∨ s = i1 - c.1.val ∨ t = 0 ∨ t = j1 - c.2.val) →
      rr * (G.X (c.1.val + s) - G.X c.1.val) * (G.Y (c.2.val + t) - G.Y c.2.val) ≤
        G.cum (c.1.val + s) (c.2.val + t) - G.cum c.1.val c.2.val := by
    intro s t hs ht hcase
    rcases hcase with h | h | h | h
    · subst h
      rw [Nat.add_zero, sub_self, mul_zero, zero_mul]
      exact sub_nonneg.mpr (cum_mono G le_rfl (by omega))
    · subst h
      rw [show c.1.val + (i1 - c.1.val) = i1 by omega]
      exact hfarcol t ht
    · subst h
      rw [Nat.add_zero, sub_self, mul_zero]
      exact sub_nonneg.mpr (cum_mono G (by omega) le_rfl)
    · subst h
      rw [show c.2.val + (j1 - c.2.val) = j1 by omega]
      exact hfarrow s hs
  -- interior: one second difference of the window function is nonpositive
  have hG : ∀ s t, 0 < s → s < i1 - c.1.val → 0 < t → t < j1 - c.2.val →
      d2 (fun k => G.cum (c.1.val + k) (c.2.val + t) - G.cum c.1.val c.2.val)
        (fun a => G.hxs (c.1.val + a)) s ≤ 0 ∨
      d2 (fun k => G.cum (c.1.val + s) (c.2.val + k) - G.cum c.1.val c.2.val)
        (fun a => G.hys (c.2.val + a)) t ≤ 0 := by
    intro s t hs hsm ht htn
    have e1 : d2 (fun k => G.cum (c.1.val + k) (c.2.val + t) - G.cum c.1.val c.2.val)
        (fun a => G.hxs (c.1.val + a)) s = d2 (fun k => G.cum k (c.2.val + t)) G.hxs (c.1.val + s) :=
      d2_shift (fun k => G.cum k (c.2.val + t)) G.hxs _ c.1.val s hs
    have e2 : d2 (fun k => G.cum (c.1.val + s) (c.2.val + k) - G.cum c.1.val c.2.val)
        (fun a => G.hys (c.2.val + a)) t = d2 (fun k => G.cum (c.1.val + s) k) G.hys (c.2.val + t) :=
      d2_shift (fun k => G.cum (c.1.val + s) k) G.hys _ c.2.val t ht
    rw [e1, e2]
    exact cum_second_diff_sign G π hm hP hM (c.1.val + s) (c.2.val + t) (by omega) (by omega) (by omega)
      (by omega)
  -- the comparison function has zero second differences
  have hL : ∀ s t, 0 < s → s < i1 - c.1.val → 0 < t → t < j1 - c.2.val →
      0 ≤ d2 (fun k => rr * (G.X (c.1.val + k) - G.X c.1.val) * (G.Y (c.2.val + t) - G.Y c.2.val))
        (fun a => G.hxs (c.1.val + a)) s ∧
      0 ≤ d2 (fun k => rr * (G.X (c.1.val + s) - G.X c.1.val) * (G.Y (c.2.val + k) - G.Y c.2.val))
        (fun a => G.hys (c.2.val + a)) t := by
    intro s t hs hsm ht htn
    refine ⟨(d2_X_lin G (fun k => rr * (G.X (c.1.val + k) - G.X c.1.val) * (G.Y (c.2.val + t) - G.Y c.2.val))
        (rr * (G.Y (c.2.val + t) - G.Y c.2.val)) (G.X c.1.val) c.1.val s
        (fun k => by ring) hs (by omega)).ge,
      (d2_Y_lin G (fun k => rr * (G.X (c.1.val + s) - G.X c.1.val) * (G.Y (c.2.val + k) - G.Y c.2.val))
        (rr * (G.X (c.1.val + s) - G.X c.1.val)) (G.Y c.2.val) c.2.val t
        (fun k => by ring) ht (by omega)).ge⟩
  have hxpos : ∀ a, 0 < G.hxs (c.1.val + a) := fun a => by
    unfold Grid.hxs
    split_ifs
    · exact G.dx_pos _
    · exact one_pos
  have hypos : ∀ a, 0 < G.hys (c.2.val + a) := fun a => by
    unfold Grid.hys
    split_ifs
    · exact G.dy_pos _
    · exact one_pos
  have key := vertex_comparison (i1 - c.1.val) (j1 - c.2.val)
    (fun s t => G.cum (c.1.val + s) (c.2.val + t) - G.cum c.1.val c.2.val)
    (fun s t => rr * (G.X (c.1.val + s) - G.X c.1.val) * (G.Y (c.2.val + t) - G.Y c.2.val))
    (fun a => G.hxs (c.1.val + a)) (fun a => G.hys (c.2.val + a)) hxpos hypos hbd hG hL 1 1
    (by omega) (by omega)
  have key' : rr * (G.X (c.1.val + 1) - G.X c.1.val) * (G.Y (c.2.val + 1) - G.Y c.2.val) ≤
      G.cum (c.1.val + 1) (c.2.val + 1) - G.cum c.1.val c.2.val := key
  rw [X_succ G c.1.val c.1.isLt, Y_succ G c.2.val c.2.isLt] at key'
  -- the birth cell's near arms are empty
  have arm_row : ∀ q : Fin G.C, q.val < c.2.val → G.a c.1 q = 0 := by
    intro q hq
    by_contra hne
    have hocc : G.Occ (c.1, q) := lt_of_le_of_ne (G.a_nonneg _ _) (Ne.symm hne)
    have hne' : (c.1, q) ≠ c := by
      intro h
      apply absurd hq
      rw [← h]
      exact lt_irrefl _
    have h1 := hP (c.1, q) c hocc hc.1 hne' le_rfl (Fin.le_iff_val_le_val.mpr hq.le)
    have h2 := hc.2.1 q hocc
    omega
  have arm_col : ∀ r : Fin G.R, r.val < c.1.val → G.a r c.2 = 0 := by
    intro r hr
    by_contra hne
    have hocc : G.Occ (r, c.2) := lt_of_le_of_ne (G.a_nonneg _ _) (Ne.symm hne)
    have hne' : (r, c.2) ≠ c := by
      intro h
      apply absurd hr
      rw [← h]
      exact lt_irrefl _
    have h1 := hP (r, c.2) c hocc hc.1 hne' (Fin.le_iff_val_le_val.mpr hr.le) le_rfl
    have h2 := hc.2.2 r hocc
    omega
  have h1 := cum_row_diff G c.1 (c.2.val + 1)
  have h2 := cum_col_diff G c.1.val c.2
  have h3 : (∑ q : Fin G.C, if q.val < c.2.val + 1 then G.a c.1 q else 0) = G.a c.1 c.2 := by
    rw [Finset.sum_eq_single c.2]
    · rw [if_pos (Nat.lt_succ_self _)]
    · intro q _ hq
      split_ifs with hlt
      · exact arm_row q (lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (fun h => hq (Fin.ext h)))
      · rfl
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h4 : (∑ r : Fin G.R, if r.val < c.1.val then G.a r c.2 else 0) = 0 :=
    Finset.sum_eq_zero fun r _ => by
      split_ifs with h
      · exact arm_col r h
      · rfl
  have hcell : G.cum (c.1.val + 1) (c.2.val + 1) - G.cum c.1.val c.2.val = G.a c.1 c.2 := by
    linear_combination h1 + h2 + h3 + h4
  rw [hcell] at key'
  have key'' : rr * G.dx c.1 * G.dy c.2 ≤ G.a c.1 c.2 := key'
  have hm2 := mul_le_mul_of_nonneg_right key'' (mul_pos hPpos hQpos).le
  rw [← hrrPQ]
  nlinarith [hm2]

/-- **Window bound** (§5.1): `w ≥ T/(PQ)` for the birth at the start of each interval.
Informal: translate the window to the origin and subtract `F(cut k)`, giving `G` on `[0,P]×[0,Q]`.
* The near edges are ≥ 0.
* The far edges are concave, since their slopes are processed conditional masses, nonincreasing by
  progress; every job in the strict north-west prefix is processed by precedence.
* So `G ≥ r x y` with `r = T/(PQ)` (M3 comparison, since `r x y` is separately convex, 0 on the near
  edges and below the far-edge chords).
* The two near arms of the birth cell are empty, so the cell's density is at least `r`. -/
theorem window_bound (G : Grid) (π : Processing G) (hm : G.Margins1) (hP : π.Precedence)
    (hM : π.Progress) (K : ℕ) (cut : ℕ → ℕ × ℕ) (cell : ℕ → Fin G.R × Fin G.C)
    (hS : Selected G π K cut cell) (k : ℕ) (hk : k < K) :
    (gridIval G cut cell k).ρ ≤ charge (gridIval G cut cell) (k, k + 1) := by
  obtain ⟨hnx, hny, hRx, hCy⟩ := next_cut_bounds G π hM K cut cell hS k hk
  have hb := hS.birth k hk
  have hcore := window_core G π hm hP hM (cell k) hb _ _ hnx hny hRx hCy
    (fun j j' hjj hj' => far_col_slope G π hm hP hM K cut cell hS k hk j j' hjj hj')
    (fun i i' hii hi' => far_row_slope G π hm hP hM K cut cell hS k hk i i' hii hi')
  obtain ⟨-, -, hTpos⟩ := (cutoffs_increasing G π hm hP hM K cut cell hS).2 k hk
  have ha : 0 < G.a (cell k).1 (cell k).2 := hb.1
  simp only [gridIval] at hTpos
  simp only [charge, segDx, segDy, segDf, Nat.Ico_succ_singleton, Finset.sum_singleton, gridIval,
    Grid.invDensity]
  rw [hS.cut_eq k hk] at hTpos ⊢
  dsimp only at hTpos ⊢
  rw [div_le_div_iff₀ ha hTpos]
  linarith [hcore]

/-- With conditional margins one, the cumulative mass is at most the `x`-coordinate. -/
lemma cum_le_X (G : Grid) (hm : G.Margins1) (i j : ℕ) : G.cum i j ≤ G.X i := by
  obtain ⟨hmr, -⟩ := hm
  unfold Grid.cum Grid.X
  refine Finset.sum_le_sum fun r _ => ?_
  by_cases hr : r.val < i
  · rw [if_pos hr, ← hmr r]
    exact Finset.sum_le_sum fun c _ => by
      split_ifs
      · exact le_refl _
      · exact G.a_nonneg r c
  · rw [if_neg hr]
    exact le_of_eq (Finset.sum_eq_zero fun c _ => by rw [if_neg (fun h => hr h.1)])

/-- With conditional margins one, the cumulative mass is at most the `y`-coordinate. -/
lemma cum_le_Y (G : Grid) (hm : G.Margins1) (i j : ℕ) : G.cum i j ≤ G.Y j := by
  obtain ⟨-, hmc⟩ := hm
  unfold Grid.cum Grid.Y
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun c _ => ?_
  by_cases hc : c.val < j
  · rw [if_pos hc, ← hmc c]
    exact Finset.sum_le_sum fun r _ => by
      split_ifs
      · exact le_refl _
      · exact G.a_nonneg r c
  · rw [if_neg hc]
    exact le_of_eq (Finset.sum_eq_zero fun r _ => by rw [if_neg (fun h => hc h.2)])

/-- **Uniform margins at the cutoffs**: `F(x, y) ≤ min(x, y)` along the selected cutoffs, and the totals
equal the side `m`. This is the `hpre`/`htot` input of `marks_le`.
Informal: with conditional margins one, the mass of `[0,x]×[0,y]` is at most the mass of `[0,x]×[0,m]`,
which is `x`, and likewise at most `y`. -/
theorem prefix_bounds (G : Grid) (π : Processing G) (hm : G.Margins1) (K : ℕ) (cut : ℕ → ℕ × ℕ)
    (cell : ℕ → Fin G.R × Fin G.C) (hS : Selected G π K cut cell) (hP : π.Precedence)
    (hM : π.Progress) :
    (∀ k ≤ K, segDf (gridIval G cut cell) (0, k) ≤ segDx (gridIval G cut cell) (0, k) ∧
              segDf (gridIval G cut cell) (0, k) ≤ segDy (gridIval G cut cell) (0, k)) ∧
    segDx (gridIval G cut cell) (0, K) = G.side ∧ segDy (gridIval G cut cell) (0, K) = G.side ∧
    segDf (gridIval G cut cell) (0, K) = G.side := by
  have h0 := (cutoffs_increasing G π hm hP hM K cut cell hS).1
  have hm' := hm
  obtain ⟨hmr, hmc⟩ := hm'
  have tX : ∀ k, segDx (gridIval G cut cell) (0, k) = G.X (cut k).1 := by
    intro k
    simp only [segDx, gridIval, ← Finset.range_eq_Ico]
    rw [Finset.sum_range_sub (fun j => G.X (cut j).1), h0]
    simp [Grid.X]
  have tY : ∀ k, segDy (gridIval G cut cell) (0, k) = G.Y (cut k).2 := by
    intro k
    simp only [segDy, gridIval, ← Finset.range_eq_Ico]
    rw [Finset.sum_range_sub (fun j => G.Y (cut j).2), h0]
    simp [Grid.Y]
  have tF : ∀ k, segDf (gridIval G cut cell) (0, k) = G.cum (cut k).1 (cut k).2 := by
    intro k
    simp only [segDf, gridIval, ← Finset.range_eq_Ico]
    rw [Finset.sum_range_sub (fun j => G.cum (cut j).1 (cut j).2), h0]
    simp [Grid.cum]
  refine ⟨fun k _ => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [tF, tX]
    exact cum_le_X G hm _ _
  · rw [tF, tY]
    exact cum_le_Y G hm _ _
  · rw [tX, hS.last]
    simp [Grid.X, Grid.side]
  · rw [tY, hS.last]
    have e1 : G.Y G.C = ∑ c, G.dy c := by simp [Grid.Y]
    rw [e1, Grid.side]
    calc ∑ c, G.dy c = ∑ c, ∑ r, G.a r c := Finset.sum_congr rfl fun c _ => (hmc c).symm
      _ = ∑ r, ∑ c, G.a r c := Finset.sum_comm
      _ = ∑ r, G.dx r := Finset.sum_congr rfl fun r _ => hmr r
  · rw [tF, hS.last]
    simp [Grid.cum, Grid.side, hmr]

end LohBlueprint

-- ===== M4Hinge =====

/-!
# M4b. The product-hinge update (paper §5.2–5.3, Appendix A.2–A.3)

* `hinge_algebra`: the coefficient identities (pure algebra).
* `hinge_slope`, `hingeL`, `hinge_diff`, `hinge_cancel_nonneg`: an earlier list-based formulation of the strict
  derivative bound (Appendix A.2). They are no longer used by the final proof, which uses the absolute-coordinate
  versions `hkS`, `hkL`, `hkS_slope_x`, `hkS_slope_y`, `hkS_lower`, `hkS_lower_y`, `hkS_exact`.
* `rect_comparison`: the comparison lemma on a sub-rectangle of a window (M3 comparison plus concavity of the far edges).
* `HState`, `hstate_init`, `hstate_step`, `hstate_final`, `hstate_run`: the invariant of the hinge construction and its
  induction over the old pools. Inside `hstate_step` the next cutoff is shown to lie inside the old thresholds
  (§5.2) before the gap `d` is shown positive.
* `hinge_chain`: `ChainHyp` for the grid intervals, which is the input of the abstract stack (M4c).
-/

open Finset
open scoped Classical

noncomputable section

namespace LohBlueprint

/-- **Coefficient identities** (§5.2). With `d = Δf − K Δx Δy > 0`, `A = K Δy`, `B = K Δx`,
`K' = K + AB/d`: `1/K' = 1/K − ΔxΔy/Δf`, `K'·(d/A) = Δf/Δy`, `K'·(d/B) = Δf/Δx`.
Informal: `K' = K Δf / d`; clear denominators (`field_simp; ring`). -/
theorem hinge_algebra (K dx dy df : ℝ) (hK : 0 < K) (hdx : 0 < dx) (hdy : 0 < dy)
    (hd : 0 < df - K * dx * dy) :
    1 / (K + (K * dy) * (K * dx) / (df - K * dx * dy)) = 1 / K - dx * dy / df ∧
    (K + (K * dy) * (K * dx) / (df - K * dx * dy)) * ((df - K * dx * dy) / (K * dy)) = df / dy ∧
    (K + (K * dy) * (K * dx) / (df - K * dx * dy)) * ((df - K * dx * dy) / (K * dx)) = df / dx := by
  have hK0 := hK.ne'
  have hdx0 := hdx.ne'
  have hdy0 := hdy.ne'
  have hd0 := hd.ne'
  have hdf : 0 < df := by nlinarith [mul_pos (mul_pos hK hdx) hdy]
  have hdf0 := hdf.ne'
  have hKp : K + (K * dy) * (K * dx) / (df - K * dx * dy) = K * df / (df - K * dx * dy) := by
    rw [eq_div_iff hd0, add_mul, div_mul_cancel₀ _ hd0]
    ring
  refine ⟨?_, ?_, ?_⟩ <;> rw [hKp] <;> field_simp

/-- The hinge comparison function `L(x,y) = r x y + Σ C_i (X_i − x)_+ (Y_i − y)_+`. -/
def hingeL (r : ℝ) (Cs Xs Ys : List ℝ) (x y : ℝ) : ℝ :=
  r * x * y + ((List.zip Cs (List.zip Xs Ys)).map
    (fun t => t.1 * max (t.2.1 - x) 0 * max (t.2.2 - y) 0)).sum

/-- The anchor-cancellation sum `Σ C_i (Y_i − q)` is nonnegative when all `C_i > 0` and `Y_i > q`. -/
lemma hinge_cancel_nonneg (q : ℝ) (Cs : List ℝ) : ∀ (Ys : List ℝ), (∀ c ∈ Cs, 0 < c) →
    (∀ Y ∈ Ys, q < Y) → 0 ≤ ((List.zip Cs Ys).map (fun t => t.1 * (t.2 - q))).sum := by
  induction Cs with
  | nil => intro Ys _ _; simp
  | cons c Cs ih =>
    intro Ys hC hY
    cases Ys with
    | nil => simp
    | cons Y Ys =>
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
      have h1 : 0 < c := hC c (by simp)
      have h2 : q < Y := hY Y (by simp)
      have h3 := ih Ys (fun c' hc' => hC c' (List.mem_cons_of_mem _ hc'))
        (fun Y' hY' => hY Y' (List.mem_cons_of_mem _ hY'))
      have h4 : 0 ≤ c * (Y - q) := mul_nonneg h1.le (by linarith)
      linarith

/-- Termwise slope bound for the hinge sum: moving `x` to `x'` lowers it by at most
`(x' − x) Σ C_i (Y_i − q)`. -/
lemma hinge_diff (q x x' y : ℝ) (hxx : x < x') (hy : q < y) (Cs : List ℝ) : ∀ (Xs Ys : List ℝ),
    (∀ c ∈ Cs, 0 < c) → (∀ Y ∈ Ys, q < Y) →
    -((x' - x) * ((List.zip Cs Ys).map (fun t => t.1 * (t.2 - q))).sum) ≤
      ((List.zip Cs (List.zip Xs Ys)).map (fun t => t.1 * max (t.2.1 - x') 0 * max (t.2.2 - y) 0)).sum -
      ((List.zip Cs (List.zip Xs Ys)).map (fun t => t.1 * max (t.2.1 - x) 0 * max (t.2.2 - y) 0)).sum := by
  induction Cs with
  | nil => intro Xs Ys _ _; simp
  | cons c Cs ih =>
    intro Xs Ys hC hY
    have hCs : ∀ c' ∈ Cs, 0 < c' := fun c' hc' => hC c' (List.mem_cons_of_mem _ hc')
    cases Xs with
    | nil =>
      have h0 := hinge_cancel_nonneg q (c :: Cs) Ys hC hY
      simp only [List.zip_nil_left, List.zip_nil_right, List.map_nil, List.sum_nil, sub_self]
      nlinarith [mul_nonneg (le_of_lt (sub_pos.mpr hxx)) h0]
    | cons X Xs =>
      cases Ys with
      | nil => simp
      | cons Y Ys =>
        have hYs : ∀ Y' ∈ Ys, q < Y' := fun Y' hY' => hY Y' (List.mem_cons_of_mem _ hY')
        have ih' := ih Xs Ys hCs hYs
        have hc : 0 < c := hC c (by simp)
        have hYq : q < Y := hY Y (by simp)
        simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
        have hA : max (X - x) 0 ≤ max (X - x') 0 + (x' - x) :=
          max_le (by linarith [le_max_left (X - x') 0]) (by linarith [le_max_right (X - x') 0])
        have hD0 : 0 ≤ max (Y - y) 0 := le_max_right _ _
        have hDY : max (Y - y) 0 ≤ Y - q := max_le (by linarith) (by linarith)
        have h1 : c * max (Y - y) 0 * max (X - x) 0 ≤ c * max (Y - y) 0 * (max (X - x') 0 + (x' - x)) :=
          mul_le_mul_of_nonneg_left hA (mul_nonneg hc.le hD0)
        have h2 : c * max (Y - y) 0 * (x' - x) ≤ c * (Y - q) * (x' - x) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDY hc.le) (by linarith)
        nlinarith [h1, h2, ih']

/-- **Strict slope bound** (Appendix A.2). If all thresholds exceed the anchor `(p,q)` and both partial
derivatives vanish there (anchor cancellation `Σ C_i (Y_i − q) = r q`), then for `x' > x ≥ p` and `y > q`
the difference quotient in `x` is at least `r (y − q)`.
Informal: each one-sided `x`-derivative is `r y − Σ_{active} C_i (Y_i − y)_+ ≥ r y − r q`. -/
theorem hinge_slope (r p q : ℝ) (Cs Xs Ys : List ℝ) (_hr : 0 < r) (hC : ∀ c ∈ Cs, 0 < c)
    (_hX : ∀ X ∈ Xs, p < X) (hY : ∀ Y ∈ Ys, q < Y)
    (hcancel : ((List.zip Cs Ys).map (fun t => t.1 * (t.2 - q))).sum = r * q)
    (x x' y : ℝ) (_hx : p ≤ x) (hxx : x < x') (hy : q < y) :
    r * (y - q) * (x' - x) ≤ hingeL r Cs Xs Ys x' y - hingeL r Cs Xs Ys x y := by
  have h := hinge_diff q x x' y hxx hy Cs Xs Ys hC hY
  rw [hcancel] at h
  unfold hingeL
  nlinarith [h]

/-! ### Hinge comparison functions in absolute coordinates (§5.2, Appendix A.2–A.3) -/

/-- The hinge part `Σ C (X−x)₊ (Y−y)₊` of a list of hinges `(C, X, Y)`. -/
def hkS (hs : List (ℝ × ℝ × ℝ)) (x y : ℝ) : ℝ :=
  (hs.map fun h => h.1 * max (h.2.1 - x) 0 * max (h.2.2 - y) 0).sum
/-- `Σ C`. -/
def hkC (hs : List (ℝ × ℝ × ℝ)) : ℝ := (hs.map fun h => h.1).sum
/-- `Σ C (Y − q)`. -/
def hkY (hs : List (ℝ × ℝ × ℝ)) (q : ℝ) : ℝ := (hs.map fun h => h.1 * (h.2.2 - q)).sum
/-- `Σ C (X − p)`. -/
def hkX (hs : List (ℝ × ℝ × ℝ)) (p : ℝ) : ℝ := (hs.map fun h => h.1 * (h.2.1 - p)).sum
/-- The comparison function `L(x,y) = r (x−x₀)(y−y₀) + Σ C (X−x)₊ (Y−y)₊`. -/
def hkL (r x0 y0 : ℝ) (hs : List (ℝ × ℝ × ℝ)) (x y : ℝ) : ℝ := r * (x - x0) * (y - y0) + hkS hs x y

lemma hkS_cons (h : ℝ × ℝ × ℝ) (hs : List (ℝ × ℝ × ℝ)) (x y : ℝ) :
    hkS (h :: hs) x y = h.1 * max (h.2.1 - x) 0 * max (h.2.2 - y) 0 + hkS hs x y := by
  simp [hkS]
lemma hkC_cons (h : ℝ × ℝ × ℝ) (hs : List (ℝ × ℝ × ℝ)) : hkC (h :: hs) = h.1 + hkC hs := by
  simp [hkC]
lemma hkY_cons (h : ℝ × ℝ × ℝ) (hs : List (ℝ × ℝ × ℝ)) (q : ℝ) :
    hkY (h :: hs) q = h.1 * (h.2.2 - q) + hkY hs q := by
  simp [hkY]
lemma hkX_cons (h : ℝ × ℝ × ℝ) (hs : List (ℝ × ℝ × ℝ)) (p : ℝ) :
    hkX (h :: hs) p = h.1 * (h.2.1 - p) + hkX hs p := by
  simp [hkX]

lemma max_sub_split (a s : ℝ) : max (a - s) 0 = a - s + max (s - a) 0 := by
  rcases le_total s a with h | h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring

/-- Bilinear formula inside the nearest thresholds. -/
lemma hkS_exact (p q s t : ℝ) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) : ∀ hs : List (ℝ × ℝ × ℝ),
    (∀ h ∈ hs, s ≤ h.2.1 - p ∧ t ≤ h.2.2 - q) →
    hkS hs (p + s) (q + t) = hkS hs p q - s * hkY hs q - t * hkX hs p + s * t * hkC hs := by
  intro hs
  induction hs with
  | nil => intro _; simp [hkS, hkY, hkX, hkC]
  | cons h hs ih =>
    intro hall
    have hh := hall h List.mem_cons_self
    rw [hkS_cons, hkS_cons, hkY_cons, hkX_cons, hkC_cons,
      ih (fun h' hh' => hall h' (List.mem_cons_of_mem _ hh'))]
    rw [max_eq_left (show (0 : ℝ) ≤ h.2.1 - (p + s) by linarith [hh.1]),
      max_eq_left (show (0 : ℝ) ≤ h.2.2 - (q + t) by linarith [hh.2]),
      max_eq_left (show (0 : ℝ) ≤ h.2.1 - p by linarith [hh.1]),
      max_eq_left (show (0 : ℝ) ≤ h.2.2 - q by linarith [hh.2])]
    ring

/-- Lower bound by the bilinear formula when only the `x`-offset is inside every threshold. -/
lemma hkS_lower (p q s t : ℝ) (hs0 : 0 ≤ s) (_ht0 : 0 ≤ t) : ∀ hs : List (ℝ × ℝ × ℝ),
    (∀ h ∈ hs, 0 ≤ h.1 ∧ s ≤ h.2.1 - p ∧ 0 ≤ h.2.2 - q) →
    hkS hs p q - s * hkY hs q - t * hkX hs p + s * t * hkC hs ≤ hkS hs (p + s) (q + t) := by
  intro hs
  induction hs with
  | nil => intro _; simp [hkS, hkY, hkX, hkC]
  | cons h hs ih =>
    intro hall
    have hh := hall h List.mem_cons_self
    have ih' := ih (fun h' hh' => hall h' (List.mem_cons_of_mem _ hh'))
    rw [hkS_cons, hkS_cons, hkY_cons, hkX_cons, hkC_cons]
    rw [max_eq_left (show (0 : ℝ) ≤ h.2.1 - (p + s) by linarith [hh.2.1]),
      max_eq_left (show (0 : ℝ) ≤ h.2.1 - p by linarith [hh.2.1]),
      max_eq_left (show (0 : ℝ) ≤ h.2.2 - q by linarith [hh.2.2])]
    have hm := le_max_left (h.2.2 - (q + t)) 0
    have hc : 0 ≤ h.1 * (h.2.1 - (p + s)) := mul_nonneg hh.1 (by linarith [hh.2.1])
    have := mul_le_mul_of_nonneg_left hm hc
    nlinarith [this, ih']

/-- Moving `x` to the right lowers the hinge part by at most `(x'−x) Σ C (Y−q)` (for `y ≥ q`). -/
lemma hkS_slope_x (x x' y q : ℝ) (hxx : x ≤ x') (hyq : q ≤ y) : ∀ hs : List (ℝ × ℝ × ℝ),
    (∀ h ∈ hs, 0 ≤ h.1 ∧ q ≤ h.2.2) → -((x' - x) * hkY hs q) ≤ hkS hs x' y - hkS hs x y := by
  intro hs
  induction hs with
  | nil => intro _; simp [hkS, hkY]
  | cons h hs ih =>
    intro hall
    have hh := hall h List.mem_cons_self
    have ih' := ih (fun h' hh' => hall h' (List.mem_cons_of_mem _ hh'))
    rw [hkS_cons, hkS_cons, hkY_cons]
    have hA : max (h.2.1 - x) 0 ≤ max (h.2.1 - x') 0 + (x' - x) :=
      max_le (by linarith [le_max_left (h.2.1 - x') 0]) (by linarith [le_max_right (h.2.1 - x') 0])
    have hD0 : 0 ≤ max (h.2.2 - y) 0 := le_max_right _ _
    have hDY : max (h.2.2 - y) 0 ≤ h.2.2 - q := max_le (by linarith) (by linarith [hh.2])
    have h1 : h.1 * max (h.2.2 - y) 0 * max (h.2.1 - x) 0 ≤
        h.1 * max (h.2.2 - y) 0 * (max (h.2.1 - x') 0 + (x' - x)) :=
      mul_le_mul_of_nonneg_left hA (mul_nonneg hh.1 hD0)
    have h2 : h.1 * max (h.2.2 - y) 0 * (x' - x) ≤ h.1 * (h.2.2 - q) * (x' - x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDY hh.1) (by linarith)
    nlinarith [h1, h2, ih']

/-- Moving `y` up lowers the hinge part by at most `(y'−y) Σ C (X−p)` (for `x ≥ p`). -/
lemma hkS_slope_y (y y' x p : ℝ) (hyy : y ≤ y') (hxp : p ≤ x) : ∀ hs : List (ℝ × ℝ × ℝ),
    (∀ h ∈ hs, 0 ≤ h.1 ∧ p ≤ h.2.1) → -((y' - y) * hkX hs p) ≤ hkS hs x y' - hkS hs x y := by
  intro hs
  induction hs with
  | nil => intro _; simp [hkS, hkX]
  | cons h hs ih =>
    intro hall
    have hh := hall h List.mem_cons_self
    have ih' := ih (fun h' hh' => hall h' (List.mem_cons_of_mem _ hh'))
    rw [hkS_cons, hkS_cons, hkX_cons]
    have hA : max (h.2.2 - y) 0 ≤ max (h.2.2 - y') 0 + (y' - y) :=
      max_le (by linarith [le_max_left (h.2.2 - y') 0]) (by linarith [le_max_right (h.2.2 - y') 0])
    have hD0 : 0 ≤ max (h.2.1 - x) 0 := le_max_right _ _
    have hDX : max (h.2.1 - x) 0 ≤ h.2.1 - p := max_le (by linarith) (by linarith [hh.2])
    have h1 : h.1 * max (h.2.1 - x) 0 * max (h.2.2 - y) 0 ≤
        h.1 * max (h.2.1 - x) 0 * (max (h.2.2 - y') 0 + (y' - y)) :=
      mul_le_mul_of_nonneg_left hA (mul_nonneg hh.1 hD0)
    have h2 : h.1 * max (h.2.1 - x) 0 * (y' - y) ≤ h.1 * (h.2.1 - p) * (y' - y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDX hh.1) (by linarith)
    nlinarith [h1, h2, ih']

/-- Along the anchor row `y = q`, the hinge part picks up `Σ C (Y−q) (s − (X−p))₊`. -/
lemma hkS_edge_x (p q s : ℝ) : ∀ hs : List (ℝ × ℝ × ℝ), (∀ h ∈ hs, p ≤ h.2.1 ∧ q ≤ h.2.2) →
    hkS hs (p + s) q = hkS hs p q - s * hkY hs q +
      (hs.map fun h => h.1 * (h.2.2 - q) * max (s - (h.2.1 - p)) 0).sum := by
  intro hs
  induction hs with
  | nil => intro _; simp [hkS, hkY]
  | cons h hs ih =>
    intro hall
    have hh := hall h List.mem_cons_self
    rw [hkS_cons, hkS_cons, hkY_cons, ih (fun h' hh' => hall h' (List.mem_cons_of_mem _ hh')),
      List.map_cons, List.sum_cons]
    rw [show h.2.1 - (p + s) = (h.2.1 - p) - s by ring, max_sub_split (h.2.1 - p) s,
      max_eq_left (show (0 : ℝ) ≤ h.2.1 - p by linarith [hh.1]),
      max_eq_left (show (0 : ℝ) ≤ h.2.2 - q by linarith [hh.2])]
    ring

/-- Along the anchor column `x = p`, the hinge part picks up `Σ C (X−p) (t − (Y−q))₊`. -/
lemma hkS_edge_y (p q t : ℝ) : ∀ hs : List (ℝ × ℝ × ℝ), (∀ h ∈ hs, p ≤ h.2.1 ∧ q ≤ h.2.2) →
    hkS hs p (q + t) = hkS hs p q - t * hkX hs p +
      (hs.map fun h => h.1 * (h.2.1 - p) * max (t - (h.2.2 - q)) 0).sum := by
  intro hs
  induction hs with
  | nil => intro _; simp [hkS, hkX]
  | cons h hs ih =>
    intro hall
    have hh := hall h List.mem_cons_self
    rw [hkS_cons, hkS_cons, hkX_cons, ih (fun h' hh' => hall h' (List.mem_cons_of_mem _ hh')),
      List.map_cons, List.sum_cons]
    rw [show h.2.2 - (q + t) = (h.2.2 - q) - t by ring, max_sub_split (h.2.2 - q) t,
      max_eq_left (show (0 : ℝ) ≤ h.2.1 - p by linarith [hh.1]),
      max_eq_left (show (0 : ℝ) ≤ h.2.2 - q by linarith [hh.2])]
    ring

/-- Every hinge vanishes at a far corner beyond one of its thresholds. -/
lemma hkS_far (P Q : ℝ) : ∀ hs : List (ℝ × ℝ × ℝ), (∀ h ∈ hs, h.2.1 ≤ P ∨ h.2.2 ≤ Q) → hkS hs P Q = 0 := by
  intro hs
  induction hs with
  | nil => intro _; simp [hkS]
  | cons h hs ih =>
    intro hall
    rw [hkS_cons, ih (fun h' hh' => hall h' (List.mem_cons_of_mem _ hh'))]
    rcases hall h List.mem_cons_self with hX | hY
    · rw [max_eq_right (by linarith)]
      ring
    · rw [max_eq_right (show h.2.2 - Q ≤ 0 by linarith)]
      ring

lemma hk_max_convex (X : ℝ) : ConvexOn ℝ Set.univ (fun x : ℝ => max (X - x) 0) := by
  refine ⟨convex_univ, fun a _ b _ μ ν hμ hν hμν => ?_⟩
  simp only [smul_eq_mul]
  have h1 := le_max_left (X - a) 0
  have h2 := le_max_right (X - a) 0
  have h3 := le_max_left (X - b) 0
  have h4 := le_max_right (X - b) 0
  refine max_le ?_ ?_
  · have e : X - (μ * a + ν * b) = μ * (X - a) + ν * (X - b) := by
      linear_combination (-X) * hμν
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h1 hμ, mul_le_mul_of_nonneg_left h3 hν]
  · nlinarith [mul_nonneg hμ h2, mul_nonneg hν h4]

lemma hk_affine_convex (c d : ℝ) : ConvexOn ℝ Set.univ (fun x : ℝ => c * x + d) := by
  refine ⟨convex_univ, fun a _ b _ μ ν hμ hν hμν => ?_⟩
  simp only [smul_eq_mul]
  apply le_of_eq
  linear_combination (-d) * hμν

lemma hkS_convex_x (y : ℝ) : ∀ hs : List (ℝ × ℝ × ℝ), (∀ h ∈ hs, 0 ≤ h.1) →
    ConvexOn ℝ Set.univ (fun x => hkS hs x y) := by
  intro hs
  induction hs with
  | nil =>
    intro _
    simpa [hkS] using convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
  | cons h hs ih =>
    intro hall
    have hc : 0 ≤ h.1 * max (h.2.2 - y) 0 := mul_nonneg (hall h List.mem_cons_self) (le_max_right _ _)
    have hterm : ConvexOn ℝ Set.univ (fun x => h.1 * max (h.2.1 - x) 0 * max (h.2.2 - y) 0) := by
      have e : (fun x => h.1 * max (h.2.1 - x) 0 * max (h.2.2 - y) 0) =
          fun x => (h.1 * max (h.2.2 - y) 0) • max (h.2.1 - x) 0 := by
        funext x
        simp only [smul_eq_mul]
        ring
      rw [e]
      exact (hk_max_convex h.2.1).smul hc
    have := hterm.add (ih (fun h' hh' => hall h' (List.mem_cons_of_mem _ hh')))
    refine this.congr fun z _ => ?_
    simp only [Pi.add_apply, hkS_cons]

lemma hkS_convex_y (x : ℝ) : ∀ hs : List (ℝ × ℝ × ℝ), (∀ h ∈ hs, 0 ≤ h.1) →
    ConvexOn ℝ Set.univ (fun y => hkS hs x y) := by
  intro hs
  induction hs with
  | nil =>
    intro _
    simpa [hkS] using convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
  | cons h hs ih =>
    intro hall
    have hc : 0 ≤ h.1 * max (h.2.1 - x) 0 := mul_nonneg (hall h List.mem_cons_self) (le_max_right _ _)
    have hterm : ConvexOn ℝ Set.univ (fun y => h.1 * max (h.2.1 - x) 0 * max (h.2.2 - y) 0) := by
      have e : (fun y => h.1 * max (h.2.1 - x) 0 * max (h.2.2 - y) 0) =
          fun y => (h.1 * max (h.2.1 - x) 0) • max (h.2.2 - y) 0 := by
        funext y
        simp only [smul_eq_mul]
      rw [e]
      exact (hk_max_convex h.2.2).smul hc
    have := hterm.add (ih (fun h' hh' => hall h' (List.mem_cons_of_mem _ hh')))
    refine this.congr fun z _ => ?_
    simp only [Pi.add_apply, hkS_cons]

lemma hkL_convex_x (r x0 y0 : ℝ) (hs : List (ℝ × ℝ × ℝ)) (hC : ∀ h ∈ hs, 0 ≤ h.1) (y : ℝ) :
    ConvexOn ℝ Set.univ (fun x => hkL r x0 y0 hs x y) := by
  have h1 := hk_affine_convex (r * (y - y0)) (-(r * x0 * (y - y0)))
  have h2 := hkS_convex_x y hs hC
  have := h1.add h2
  refine this.congr fun x _ => ?_
  simp only [hkL, Pi.add_apply]
  ring

lemma hkL_convex_y (r x0 y0 : ℝ) (hs : List (ℝ × ℝ × ℝ)) (hC : ∀ h ∈ hs, 0 ≤ h.1) (x : ℝ) :
    ConvexOn ℝ Set.univ (fun y => hkL r x0 y0 hs x y) := by
  have h1 := hk_affine_convex (r * (x - x0)) (-(r * (x - x0) * y0))
  have h2 := hkS_convex_y x hs hC
  have := h1.add h2
  refine this.congr fun y _ => ?_
  simp only [hkL, Pi.add_apply]
  ring

/-- A convex function sampled at the vertex `x`-coordinates has nonnegative second differences. -/
lemma d2_convex_X (G : Grid) (g : ℝ → ℝ) (hg : ConvexOn ℝ Set.univ g) (i0 s : ℕ) (hs : 0 < s)
    (hR : i0 + s < G.R) : 0 ≤ d2 (fun k => g (G.X (i0 + k))) (fun a => G.hxs (i0 + a)) s := by
  have hR1 : i0 + s - 1 < G.R := by omega
  have h1 := X_succ G (i0 + s) hR
  have h2 := X_succ G (i0 + s - 1) hR1
  rw [show i0 + s - 1 + 1 = i0 + s by omega] at h2
  have e1 : i0 + (s - 1) = i0 + s - 1 := by omega
  have e2 : i0 + (s + 1) = i0 + s + 1 := by omega
  unfold d2
  simp only [Grid.hxs, e1, e2, dif_pos hR, dif_pos hR1]
  rw [← h1, ← h2]
  have hlt1 : G.X (i0 + s - 1) < G.X (i0 + s) := by linarith [G.dx_pos ⟨i0 + s - 1, hR1⟩]
  have hlt2 : G.X (i0 + s) < G.X (i0 + s + 1) := by linarith [G.dx_pos ⟨i0 + s, hR⟩]
  have := hg.slope_mono_adjacent (Set.mem_univ (G.X (i0 + s - 1))) (Set.mem_univ (G.X (i0 + s + 1)))
    hlt1 hlt2
  linarith

/-- A convex function sampled at the vertex `y`-coordinates has nonnegative second differences. -/
lemma d2_convex_Y (G : Grid) (g : ℝ → ℝ) (hg : ConvexOn ℝ Set.univ g) (j0 s : ℕ) (hs : 0 < s)
    (hC : j0 + s < G.C) : 0 ≤ d2 (fun k => g (G.Y (j0 + k))) (fun a => G.hys (j0 + a)) s := by
  have hC1 : j0 + s - 1 < G.C := by omega
  have h1 := Y_succ G (j0 + s) hC
  have h2 := Y_succ G (j0 + s - 1) hC1
  rw [show j0 + s - 1 + 1 = j0 + s by omega] at h2
  have e1 : j0 + (s - 1) = j0 + s - 1 := by omega
  have e2 : j0 + (s + 1) = j0 + s + 1 := by omega
  unfold d2
  simp only [Grid.hys, e1, e2, dif_pos hC, dif_pos hC1]
  rw [← h1, ← h2]
  have hlt1 : G.Y (j0 + s - 1) < G.Y (j0 + s) := by linarith [G.dy_pos ⟨j0 + s - 1, hC1⟩]
  have hlt2 : G.Y (j0 + s) < G.Y (j0 + s + 1) := by linarith [G.dy_pos ⟨j0 + s, hC⟩]
  have := hg.slope_mono_adjacent (Set.mem_univ (G.Y (j0 + s - 1))) (Set.mem_univ (G.Y (j0 + s + 1)))
    hlt1 hlt2
  linarith

/-- Chord step: a convex `g` below `F` at both ends of `[Y ja, Y je]`, with `F` above its chord, stays below. -/
lemma convex_below_chord (g : ℝ → ℝ) (hg : ConvexOn ℝ Set.univ g) (y0 y1 y f0 f1 fy : ℝ) (hy01 : y0 < y1)
    (hy : y0 ≤ y) (hy' : y ≤ y1) (h0 : g y0 ≤ f0) (h1 : g y1 ≤ f1)
    (hch : (f1 - f0) * (y - y0) ≤ (fy - f0) * (y1 - y0)) : g y ≤ fy := by
  have hci := convex_interp hy01 (hg.subset (Set.subset_univ _) (convex_Icc y0 y1)) ⟨hy, hy'⟩
  have hD : 0 < y1 - y0 := by linarith
  have hN : (y1 - y) * g y0 + (y - y0) * g y1 ≤ fy * (y1 - y0) := by
    have a1 := mul_le_mul_of_nonneg_left h0 (show 0 ≤ y1 - y by linarith)
    have a2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ y - y0 by linarith)
    nlinarith
  calc g y ≤ ((y1 - y) * g y0 + (y - y0) * g y1) / (y1 - y0) := hci
    _ ≤ fy := by rw [div_le_iff₀ hD]; exact hN

/-- **Comparison on a sub-rectangle of a window** (M3 comparison plus far-edge concavity). Let `(ie, je)`
be the cutoff after birth `b`. A separately convex `L` below `F − C₀` on the two near edges of
`[ia, ie] × [ja, je]` and at the far corner is below `F − C₀` at every vertex of the rectangle. -/
lemma rect_comparison (G : Grid) (π : Processing G) (hm : G.Margins1) (hP : π.Precedence)
    (hM : π.Progress) (K : ℕ) (cut : ℕ → ℕ × ℕ) (cell : ℕ → Fin G.R × Fin G.C)
    (hS : Selected G π K cut cell) (b : ℕ) (hb : b < K) (ia ja : ℕ)
    (hia : ia < (cut (b + 1)).1) (hja : ja < (cut (b + 1)).2) (C0 : ℝ) (L : ℝ → ℝ → ℝ)
    (hLx : ∀ y, ConvexOn ℝ Set.univ (fun x => L x y)) (hLy : ∀ x, ConvexOn ℝ Set.univ (fun y => L x y))
    (hnear : ∀ i j, ia ≤ i → i ≤ (cut (b + 1)).1 → ja ≤ j → j ≤ (cut (b + 1)).2 → (i = ia ∨ j = ja) →
      L (G.X i) (G.Y j) ≤ G.cum i j - C0)
    (hcorner : L (G.X (cut (b + 1)).1) (G.Y (cut (b + 1)).2) ≤
      G.cum (cut (b + 1)).1 (cut (b + 1)).2 - C0) :
    ∀ i j, ia ≤ i → i ≤ (cut (b + 1)).1 → ja ≤ j → j ≤ (cut (b + 1)).2 →
      L (G.X i) (G.Y j) ≤ G.cum i j - C0 := by
  obtain ⟨-, -, hRx, hCy⟩ := next_cut_bounds G π hM K cut cell hS b hb
  have hcol := fun j j' hjj hj' => far_col_slope G π hm hP hM K cut cell hS b hb j j' hjj hj'
  have hrow := fun i i' hii hi' => far_row_slope G π hm hP hM K cut cell hS b hb i i' hii hi'
  generalize hie : (cut (b + 1)).1 = ie at hia hRx hnear hcorner hcol hrow ⊢
  generalize hje : (cut (b + 1)).2 = je at hja hCy hnear hcorner hcol hrow ⊢
  -- far column edge `i = ie`
  have hfarcol : ∀ t, t ≤ je - ja → L (G.X ie) (G.Y (ja + t)) ≤ G.cum ie (ja + t) - C0 := by
    intro t ht
    have hslope : ∀ b' (hb' : ja + b' < G.C),
        (G.cum ie (ja + (b' + 1)) - C0 - (G.cum ie (ja + b') - C0)) / (G.Y (ja + (b' + 1)) - G.Y (ja + b')) =
        (∑ r : Fin G.R, if r.val < ie then G.a r ⟨ja + b', hb'⟩ else 0) / G.dy ⟨ja + b', hb'⟩ := by
      intro b' hb'
      have h1 := cum_col_diff G ie ⟨ja + b', hb'⟩
      have h2 := Y_succ G (ja + b') hb'
      rw [show ja + (b' + 1) = ja + b' + 1 by omega, sub_sub_sub_cancel_right, h2]
      exact congrArg (· / G.dy ⟨ja + b', hb'⟩) h1
    have hY : ∀ b' < je - ja, G.Y (ja + b') < G.Y (ja + (b' + 1)) := by
      intro b' hb'
      have h2 := Y_succ G (ja + b') (by omega)
      have hd := G.dy_pos ⟨ja + b', by omega⟩
      rw [show ja + (b' + 1) = ja + b' + 1 by omega]
      linarith
    have hch := chord_below (fun b' => G.cum ie (ja + b') - C0) (fun b' => G.Y (ja + b')) (je - ja) hY
      (fun b' hb' => by
        show (G.cum ie (ja + (b' + 1 + 1)) - C0 - (G.cum ie (ja + (b' + 1)) - C0)) /
            (G.Y (ja + (b' + 1 + 1)) - G.Y (ja + (b' + 1))) ≤
          (G.cum ie (ja + (b' + 1)) - C0 - (G.cum ie (ja + b') - C0)) / (G.Y (ja + (b' + 1)) - G.Y (ja + b'))
        rw [hslope (b' + 1) (by omega), hslope b' (by omega)]
        exact hcol ⟨ja + b', by omega⟩ ⟨ja + (b' + 1), by omega⟩
          (Fin.le_iff_val_le_val.mpr (show ja + b' ≤ ja + (b' + 1) by omega))
          (show ja + (b' + 1) < je by omega)) t ht
    have hch' : (G.cum ie (ja + (je - ja)) - C0 - (G.cum ie (ja + 0) - C0)) * (G.Y (ja + t) - G.Y (ja + 0)) ≤
        (G.cum ie (ja + t) - C0 - (G.cum ie (ja + 0) - C0)) * (G.Y (ja + (je - ja)) - G.Y (ja + 0)) := hch
    rw [Nat.add_zero, show ja + (je - ja) = je by omega] at hch'
    have hmono : G.Y (ja + t) ≤ G.Y je := by
      have := hY
      rcases eq_or_lt_of_le ht with h | h
      · rw [h, show ja + (je - ja) = je by omega]
      · unfold Grid.Y
        refine Finset.sum_le_sum fun q _ => ?_
        have := (G.dy_pos q).le
        split_ifs <;> first | exact le_refl _ | exact this | (exfalso; omega)
    have hlo : G.Y ja ≤ G.Y (ja + t) := by
      unfold Grid.Y
      refine Finset.sum_le_sum fun q _ => ?_
      have := (G.dy_pos q).le
      split_ifs <;> first | exact le_refl _ | exact this | (exfalso; omega)
    have hlt : G.Y ja < G.Y je := by
      have h2 := Y_succ G ja (by omega)
      have hd := G.dy_pos ⟨ja, by omega⟩
      have : G.Y (ja + 1) ≤ G.Y je := by
        unfold Grid.Y
        refine Finset.sum_le_sum fun q _ => ?_
        have := (G.dy_pos q).le
        split_ifs <;> first | exact le_refl _ | exact this | (exfalso; omega)
      linarith
    exact convex_below_chord (fun y => L (G.X ie) y) (hLy _) (G.Y ja) (G.Y je) (G.Y (ja + t))
      (G.cum ie ja - C0) (G.cum ie je - C0) (G.cum ie (ja + t) - C0) hlt hlo hmono
      (hnear ie ja hia.le le_rfl le_rfl hja.le (Or.inr rfl)) hcorner (by linarith [hch'])
  -- far row edge `j = je`
  have hfarrow : ∀ s, s ≤ ie - ia → L (G.X (ia + s)) (G.Y je) ≤ G.cum (ia + s) je - C0 := by
    intro s hs
    have hslope : ∀ b' (hb' : ia + b' < G.R),
        (G.cum (ia + (b' + 1)) je - C0 - (G.cum (ia + b') je - C0)) / (G.X (ia + (b' + 1)) - G.X (ia + b')) =
        (∑ q : Fin G.C, if q.val < je then G.a ⟨ia + b', hb'⟩ q else 0) / G.dx ⟨ia + b', hb'⟩ := by
      intro b' hb'
      have h1 := cum_row_diff G ⟨ia + b', hb'⟩ je
      have h2 := X_succ G (ia + b') hb'
      rw [show ia + (b' + 1) = ia + b' + 1 by omega, sub_sub_sub_cancel_right, h2]
      exact congrArg (· / G.dx ⟨ia + b', hb'⟩) h1
    have hX : ∀ b' < ie - ia, G.X (ia + b') < G.X (ia + (b' + 1)) := by
      intro b' hb'
      have h2 := X_succ G (ia + b') (by omega)
      have hd := G.dx_pos ⟨ia + b', by omega⟩
      rw [show ia + (b' + 1) = ia + b' + 1 by omega]
      linarith
    have hch := chord_below (fun b' => G.cum (ia + b') je - C0) (fun b' => G.X (ia + b')) (ie - ia) hX
      (fun b' hb' => by
        show (G.cum (ia + (b' + 1 + 1)) je - C0 - (G.cum (ia + (b' + 1)) je - C0)) /
            (G.X (ia + (b' + 1 + 1)) - G.X (ia + (b' + 1))) ≤
          (G.cum (ia + (b' + 1)) je - C0 - (G.cum (ia + b') je - C0)) / (G.X (ia + (b' + 1)) - G.X (ia + b'))
        rw [hslope (b' + 1) (by omega), hslope b' (by omega)]
        exact hrow ⟨ia + b', by omega⟩ ⟨ia + (b' + 1), by omega⟩
          (Fin.le_iff_val_le_val.mpr (show ia + b' ≤ ia + (b' + 1) by omega))
          (show ia + (b' + 1) < ie by omega)) s hs
    have hch' : (G.cum (ia + (ie - ia)) je - C0 - (G.cum (ia + 0) je - C0)) * (G.X (ia + s) - G.X (ia + 0)) ≤
        (G.cum (ia + s) je - C0 - (G.cum (ia + 0) je - C0)) * (G.X (ia + (ie - ia)) - G.X (ia + 0)) := hch
    rw [Nat.add_zero, show ia + (ie - ia) = ie by omega] at hch'
    have hmono : G.X (ia + s) ≤ G.X ie := by
      unfold Grid.X
      refine Finset.sum_le_sum fun q _ => ?_
      have := (G.dx_pos q).le
      split_ifs <;> first | exact le_refl _ | exact this | (exfalso; omega)
    have hlo : G.X ia ≤ G.X (ia + s) := by
      unfold Grid.X
      refine Finset.sum_le_sum fun q _ => ?_
      have := (G.dx_pos q).le
      split_ifs <;> first | exact le_refl _ | exact this | (exfalso; omega)
    have hlt : G.X ia < G.X ie := by
      have h2 := X_succ G ia (by omega)
      have hd := G.dx_pos ⟨ia, by omega⟩
      have : G.X (ia + 1) ≤ G.X ie := by
        unfold Grid.X
        refine Finset.sum_le_sum fun q _ => ?_
        have := (G.dx_pos q).le
        split_ifs <;> first | exact le_refl _ | exact this | (exfalso; omega)
      linarith
    exact convex_below_chord (fun x => L x (G.Y je)) (hLx _) (G.X ia) (G.X ie) (G.X (ia + s))
      (G.cum ia je - C0) (G.cum ie je - C0) (G.cum (ia + s) je - C0) hlt hlo hmono
      (hnear ia je le_rfl hia.le hja.le le_rfl (Or.inl rfl)) hcorner (by linarith [hch'])
  have hxpos : ∀ a, 0 < G.hxs (ia + a) := fun a => by
    unfold Grid.hxs
    split_ifs
    · exact G.dx_pos _
    · exact one_pos
  have hypos : ∀ a, 0 < G.hys (ja + a) := fun a => by
    unfold Grid.hys
    split_ifs
    · exact G.dy_pos _
    · exact one_pos
  have hbd : ∀ s t, s ≤ ie - ia → t ≤ je - ja → (s = 0 ∨ s = ie - ia ∨ t = 0 ∨ t = je - ja) →
      L (G.X (ia + s)) (G.Y (ja + t)) ≤ G.cum (ia + s) (ja + t) - C0 := by
    intro s t hs ht hcase
    rcases hcase with h | h | h | h
    · subst h
      exact hnear _ _ (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
    · subst h
      rw [show ia + (ie - ia) = ie by omega]
      exact hfarcol t ht
    · subst h
      exact hnear _ _ (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
    · subst h
      rw [show ja + (je - ja) = je by omega]
      exact hfarrow s hs
  have hG : ∀ s t, 0 < s → s < ie - ia → 0 < t → t < je - ja →
      d2 (fun k => G.cum (ia + k) (ja + t) - C0) (fun a => G.hxs (ia + a)) s ≤ 0 ∨
      d2 (fun k => G.cum (ia + s) (ja + k) - C0) (fun a => G.hys (ja + a)) t ≤ 0 := by
    intro s t hs hsm ht htn
    have e1 : d2 (fun k => G.cum (ia + k) (ja + t) - C0) (fun a => G.hxs (ia + a)) s =
        d2 (fun k => G.cum k (ja + t)) G.hxs (ia + s) := d2_shift (fun k => G.cum k (ja + t)) G.hxs _ ia s hs
    have e2 : d2 (fun k => G.cum (ia + s) (ja + k) - C0) (fun a => G.hys (ja + a)) t =
        d2 (fun k => G.cum (ia + s) k) G.hys (ja + t) := d2_shift (fun k => G.cum (ia + s) k) G.hys _ ja t ht
    rw [e1, e2]
    exact cum_second_diff_sign G π hm hP hM (ia + s) (ja + t) (by omega) (by omega) (by omega) (by omega)
  have hL : ∀ s t, 0 < s → s < ie - ia → 0 < t → t < je - ja →
      0 ≤ d2 (fun k => L (G.X (ia + k)) (G.Y (ja + t))) (fun a => G.hxs (ia + a)) s ∧
      0 ≤ d2 (fun k => L (G.X (ia + s)) (G.Y (ja + k))) (fun a => G.hys (ja + a)) t := by
    intro s t hs hsm ht htn
    exact ⟨d2_convex_X G (fun x => L x (G.Y (ja + t))) (hLx _) ia s hs (by omega),
      d2_convex_Y G (fun y => L (G.X (ia + s)) y) (hLy _) ja t ht (by omega)⟩
  have key := vertex_comparison (ie - ia) (je - ja)
    (fun s t => G.cum (ia + s) (ja + t) - C0) (fun s t => L (G.X (ia + s)) (G.Y (ja + t)))
    (fun a => G.hxs (ia + a)) (fun a => G.hys (ja + a)) hxpos hypos hbd hG hL
  intro i j hi hi' hj hj'
  have := key (i - ia) (j - ja) (by omega) (by omega)
  rw [show ia + (i - ia) = i by omega, show ja + (j - ja) = j by omega] at this
  exact this

lemma hkC_nonneg (hs : List (ℝ × ℝ × ℝ)) (hall : ∀ h ∈ hs, 0 ≤ h.1) : 0 ≤ hkC hs := by
  unfold hkC
  exact List.sum_nonneg fun x hx => by
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hx
    exact hall h hh

lemma hkY_shift (q t : ℝ) : ∀ hs : List (ℝ × ℝ × ℝ), hkY hs (q + t) = hkY hs q - t * hkC hs := by
  intro hs
  induction hs with
  | nil => simp [hkY, hkC]
  | cons h hs ih =>
    rw [hkY_cons, hkY_cons, hkC_cons, ih]
    ring

lemma hkX_shift (p s : ℝ) : ∀ hs : List (ℝ × ℝ × ℝ), hkX hs (p + s) = hkX hs p - s * hkC hs := by
  intro hs
  induction hs with
  | nil => simp [hkX, hkC]
  | cons h hs ih =>
    rw [hkX_cons, hkX_cons, hkC_cons, ih]
    ring

/-- Lower bound by the bilinear formula when only the `y`-offset is inside every threshold. -/
lemma hkS_lower_y (p q s t : ℝ) (_hs0 : 0 ≤ s) (ht0 : 0 ≤ t) : ∀ hs : List (ℝ × ℝ × ℝ),
    (∀ h ∈ hs, 0 ≤ h.1 ∧ t ≤ h.2.2 - q ∧ 0 ≤ h.2.1 - p) →
    hkS hs p q - s * hkY hs q - t * hkX hs p + s * t * hkC hs ≤ hkS hs (p + s) (q + t) := by
  intro hs
  induction hs with
  | nil => intro _; simp [hkS, hkY, hkX, hkC]
  | cons h hs ih =>
    intro hall
    have hh := hall h List.mem_cons_self
    have ih' := ih (fun h' hh' => hall h' (List.mem_cons_of_mem _ hh'))
    rw [hkS_cons, hkS_cons, hkY_cons, hkX_cons, hkC_cons]
    rw [max_eq_left (show (0 : ℝ) ≤ h.2.2 - (q + t) by linarith [hh.2.1]),
      max_eq_left (show (0 : ℝ) ≤ h.2.1 - p by linarith [hh.2.2]),
      max_eq_left (show (0 : ℝ) ≤ h.2.2 - q by linarith [hh.2.1])]
    have hm := le_max_left (h.2.1 - (p + s)) 0
    have hc : 0 ≤ h.1 * (h.2.2 - (q + t)) := mul_nonneg hh.1 (by linarith [hh.2.1])
    have := mul_le_mul_of_nonneg_left hm hc
    nlinarith [this, ih']

lemma hk_X_mono (G : Grid) {m n : ℕ} (h : m ≤ n) : G.X m ≤ G.X n := by
  unfold Grid.X
  refine Finset.sum_le_sum fun r _ => ?_
  have := (G.dx_pos r).le
  split_ifs <;> first | exact le_refl _ | exact this | (exfalso; omega)

lemma hk_Y_mono (G : Grid) {m n : ℕ} (h : m ≤ n) : G.Y m ≤ G.Y n := by
  unfold Grid.Y
  refine Finset.sum_le_sum fun r _ => ?_
  have := (G.dy_pos r).le
  split_ifs <;> first | exact le_refl _ | exact this | (exfalso; omega)

/-- The near arms of a birth cell are empty. -/
lemma birth_arm_row_zero (G : Grid) (π : Processing G) (hP : π.Precedence) (c : Fin G.R × Fin G.C)
    (hc : π.IsBirth c) (q : Fin G.C) (hq : q.val < c.2.val) : G.a c.1 q = 0 := by
  by_contra hne
  have hocc : G.Occ (c.1, q) := lt_of_le_of_ne (G.a_nonneg _ _) (Ne.symm hne)
  have hne' : (c.1, q) ≠ c := by
    intro h
    apply absurd hq
    rw [← h]
    exact lt_irrefl _
  have h1 := hP (c.1, q) c hocc hc.1 hne' le_rfl (Fin.le_iff_val_le_val.mpr hq.le)
  have h2 := hc.2.1 q hocc
  omega

lemma birth_arm_col_zero (G : Grid) (π : Processing G) (hP : π.Precedence) (c : Fin G.R × Fin G.C)
    (hc : π.IsBirth c) (r : Fin G.R) (hr : r.val < c.1.val) : G.a r c.2 = 0 := by
  by_contra hne
  have hocc : G.Occ (r, c.2) := lt_of_le_of_ne (G.a_nonneg _ _) (Ne.symm hne)
  have hne' : (r, c.2) ≠ c := by
    intro h
    apply absurd hr
    rw [← h]
    exact lt_irrefl _
  have h1 := hP (r, c.2) c hocc hc.1 hne' (Fin.le_iff_val_le_val.mpr hr.le) le_rfl
  have h2 := hc.2.2 r hocc
  omega

lemma birth_cum_row (G : Grid) (π : Processing G) (hP : π.Precedence) (c : Fin G.R × Fin G.C)
    (hc : π.IsBirth c) : G.cum (c.1.val + 1) c.2.val = G.cum c.1.val c.2.val := by
  have h1 := cum_row_diff G c.1 c.2.val
  have h0 : (∑ q : Fin G.C, if q.val < c.2.val then G.a c.1 q else 0) = 0 :=
    Finset.sum_eq_zero fun q _ => by
      split_ifs with h
      · exact birth_arm_row_zero G π hP c hc q h
      · rfl
  linarith

lemma birth_cum_col (G : Grid) (π : Processing G) (hP : π.Precedence) (c : Fin G.R × Fin G.C)
    (hc : π.IsBirth c) : G.cum c.1.val (c.2.val + 1) = G.cum c.1.val c.2.val := by
  have h1 := cum_col_diff G c.1.val c.2
  have h0 : (∑ r : Fin G.R, if r.val < c.1.val then G.a r c.2 else 0) = 0 :=
    Finset.sum_eq_zero fun r _ => by
      split_ifs with h
      · exact birth_arm_col_zero G π hP c hc r h
      · rfl
  linarith

lemma birth_cum_cell (G : Grid) (π : Processing G) (hP : π.Precedence) (c : Fin G.R × Fin G.C)
    (hc : π.IsBirth c) : G.cum (c.1.val + 1) (c.2.val + 1) = G.cum c.1.val c.2.val + G.a c.1 c.2 := by
  have h1 := cum_row_diff G c.1 (c.2.val + 1)
  have h2 := birth_cum_col G π hP c hc
  have h3 : (∑ q : Fin G.C, if q.val < c.2.val + 1 then G.a c.1 q else 0) = G.a c.1 c.2 := by
    rw [Finset.sum_eq_single c.2]
    · rw [if_pos (Nat.lt_succ_self _)]
    · intro q _ hq
      split_ifs with hlt
      · exact birth_arm_row_zero G π hP c hc q
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (fun h => hq (Fin.ext h)))
      · rfl
    · intro h
      exact absurd (Finset.mem_univ _) h
  linarith

lemma seg_tele (f : ℕ → ℝ) (a : ℕ) : ∀ c, a ≤ c → ∑ k ∈ Finset.Ico a c, (f (k + 1) - f k) = f c - f a := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base => simp
  | succ c hac ih =>
    rw [Finset.sum_Ico_succ_top hac, ih]
    ring

lemma segs_eq (G : Grid) (cut : ℕ → ℕ × ℕ) (cell : ℕ → Fin G.R × Fin G.C) (a c : ℕ) (h : a ≤ c) :
    segDx (gridIval G cut cell) (a, c) = G.X (cut c).1 - G.X (cut a).1 ∧
    segDy (gridIval G cut cell) (a, c) = G.Y (cut c).2 - G.Y (cut a).2 ∧
    segDf (gridIval G cut cell) (a, c) = G.cum (cut c).1 (cut c).2 - G.cum (cut a).1 (cut a).2 :=
  ⟨seg_tele (fun k => G.X (cut k).1) a c h, seg_tele (fun k => G.Y (cut k).2) a c h,
    seg_tele (fun k => G.cum (cut k).1 (cut k).2) a c h⟩

lemma segs_pos (G : Grid) (π : Processing G) (hm : G.Margins1) (hP : π.Precedence) (hM : π.Progress)
    (K : ℕ) (cut : ℕ → ℕ × ℕ) (cell : ℕ → Fin G.R × Fin G.C) (hS : Selected G π K cut cell)
    (a c : ℕ) (h : a < c) (hc : c ≤ K) :
    0 < segDx (gridIval G cut cell) (a, c) ∧ 0 < segDy (gridIval G cut cell) (a, c) ∧
    0 < segDf (gridIval G cut cell) (a, c) := by
  have hpos := (cutoffs_increasing G π hm hP hM K cut cell hS).2
  have hne : (Finset.Ico a c).Nonempty := ⟨a, Finset.mem_Ico.2 ⟨le_rfl, h⟩⟩
  refine ⟨Finset.sum_pos (fun k hk => (hpos k (by rw [Finset.mem_Ico] at hk; omega)).1) hne,
    Finset.sum_pos (fun k hk => (hpos k (by rw [Finset.mem_Ico] at hk; omega)).2.1) hne,
    Finset.sum_pos (fun k hk => (hpos k (by rw [Finset.mem_Ico] at hk; omega)).2.2) hne⟩

/-- **Invariant of the hinge construction** at the processed cutoff `cut c` (§5.2): the comparison
`L = hkL r x₀ y₀ hs` (origin `cut lo`) has positive coefficients and thresholds beyond the anchor, both
partial derivatives vanish at the anchor (cancellations), it matches `G` there, it lies below `G` on the
remaining rectangle up to `cut (b+1)`, its reciprocal coefficient is `1/r − acc`, every hinge vanishes at the far
corner, and the nearest thresholds dominate the last pool's means `(mX, mY)`. -/
structure HState (G : Grid) (cut : ℕ → ℕ × ℕ) (b lo : ℕ) (r : ℝ) (c : ℕ) (hs : List (ℝ × ℝ × ℝ))
    (acc mX mY : ℝ) : Prop where
  pos : ∀ h ∈ hs, 0 < h.1 ∧ G.X (cut c).1 < h.2.1 ∧ G.Y (cut c).2 < h.2.2
  cancY : hkY hs (G.Y (cut c).2) = r * (G.Y (cut c).2 - G.Y (cut lo).2)
  cancX : hkX hs (G.X (cut c).1) = r * (G.X (cut c).1 - G.X (cut lo).1)
  anchor : hkL r (G.X (cut lo).1) (G.Y (cut lo).2) hs (G.X (cut c).1) (G.Y (cut c).2) =
    G.cum (cut c).1 (cut c).2 - G.cum (cut lo).1 (cut lo).2
  below : ∀ i j, (cut c).1 ≤ i → i ≤ (cut (b + 1)).1 → (cut c).2 ≤ j → j ≤ (cut (b + 1)).2 →
    hkL r (G.X (cut lo).1) (G.Y (cut lo).2) hs (G.X i) (G.Y j) ≤ G.cum i j - G.cum (cut lo).1 (cut lo).2
  recip : 1 / (r + hkC hs) = 1 / r - acc
  far : ∀ h ∈ hs, h.2.1 ≤ G.X (cut (b + 1)).1 ∨ h.2.2 ≤ G.Y (cut (b + 1)).2
  means : ∀ h ∈ hs, mY ≤ (r + hkC hs) * (h.2.1 - G.X (cut c).1) ∧ mX ≤ (r + hkC hs) * (h.2.2 - G.Y (cut c).2)
  start : hs = [] → c = lo

/-- The window rate `r = T/(PQ)` makes `r P Q = T`. -/
lemma rate_mul (T P Q : ℝ) (hP : 0 < P) (hQ : 0 < Q) : T / (P * Q) * P * Q = T := by
  field_simp

/-- **Initial state**: `L = r x y` with `r = T/(PQ)` lies below `G` on the whole window. -/
lemma hstate_init (G : Grid) (π : Processing G) (hm : G.Margins1) (hP : π.Precedence)
    (hM : π.Progress) (K : ℕ) (cut : ℕ → ℕ × ℕ) (cell : ℕ → Fin G.R × Fin G.C)
    (hS : Selected G π K cut cell) (b lo : ℕ) (hb : b < K) (hlo : lo ≤ b) (mX mY : ℝ) :
    HState G cut b lo ((G.cum (cut (b + 1)).1 (cut (b + 1)).2 - G.cum (cut lo).1 (cut lo).2) /
      ((G.X (cut (b + 1)).1 - G.X (cut lo).1) * (G.Y (cut (b + 1)).2 - G.Y (cut lo).2))) lo [] 0 mX mY := by
  obtain ⟨ex, ey, ef⟩ := segs_eq G cut cell lo (b + 1) (by omega)
  obtain ⟨px, py, pf⟩ := segs_pos G π hm hP hM K cut cell hS lo (b + 1) (by omega) (by omega)
  rw [ex] at px
  rw [ey] at py
  have hia : (cut lo).1 < (cut (b + 1)).1 := by
    by_contra hc
    push Not at hc
    have := hk_X_mono G hc
    linarith
  have hja : (cut lo).2 < (cut (b + 1)).2 := by
    by_contra hc
    push Not at hc
    have := hk_Y_mono G hc
    linarith
  refine ⟨fun h hh => by simp at hh, by simp [hkY], by simp [hkX], by simp [hkL, hkS], ?_,
    by simp [hkC], fun h hh => by simp at hh, fun h hh => by simp at hh, fun _ => rfl⟩
  apply rect_comparison G π hm hP hM K cut cell hS b hb _ _ hia hja
  · intro y
    exact hkL_convex_x _ _ _ [] (fun h hh => by simp at hh) y
  · intro x
    exact hkL_convex_y _ _ _ [] (fun h hh => by simp at hh) x
  · intro i j hi _ hj _ hij
    have hc := cum_mono G hi hj
    rcases hij with h | h <;> subst h <;> simp [hkL, hkS] <;> linarith
  · simp only [hkL, hkS, List.map_nil, List.sum_nil, add_zero]
    rw [rate_mul _ _ _ px py]

/-- **Final step** (§5.2, the marked cell): at the last cutoff `cut b`, the birth cell has density at least
the current coefficient `K = r + Σ C`, so its inverse density is at most `1/r − acc`. -/
lemma hstate_final (G : Grid) (π : Processing G) (_hm : G.Margins1) (hP : π.Precedence)
    (hM : π.Progress) (K : ℕ) (cut : ℕ → ℕ × ℕ) (cell : ℕ → Fin G.R × Fin G.C)
    (hS : Selected G π K cut cell) (b lo : ℕ) (hb : b < K) (r : ℝ) (hr : 0 < r)
    (hs : List (ℝ × ℝ × ℝ)) (acc mX mY : ℝ) (st : HState G cut b lo r b hs acc mX mY) :
    (gridIval G cut cell b).ρ ≤ 1 / r - acc := by
  have hc := hS.birth b hb
  have hcut := hS.cut_eq b hb
  obtain ⟨hnx, hny, -, -⟩ := next_cut_bounds G π hM K cut cell hS b hb
  have e1 : (cut b).1 = (cell b).1.val := by rw [hcut]
  have e2 : (cut b).2 = (cell b).2.val := by rw [hcut]
  obtain ⟨hpos, hcY, hcX, hanc, hbelow, hrec, -, -, -⟩ := st
  simp only [e1, e2] at hpos hcY hcX hanc hbelow
  have hK : 0 < r + hkC hs := add_pos_of_pos_of_nonneg hr (hkC_nonneg hs fun h hh => (hpos h hh).1.le)
  have hX1 : G.X ((cell b).1.val + 1) - G.X (cell b).1.val = G.dx (cell b).1 := X_succ G _ (cell b).1.isLt
  have hY1 : G.Y ((cell b).2.val + 1) - G.Y (cell b).2.val = G.dy (cell b).2 := Y_succ G _ (cell b).2.isLt
  have hdxp := G.dx_pos (cell b).1
  have hdyp := G.dy_pos (cell b).2
  have harmR := birth_cum_row G π hP (cell b) hc
  have harmC := birth_cum_col G π hP (cell b) hc
  have hcell := birth_cum_cell G π hP (cell b) hc
  have hXY : ∀ h ∈ hs, G.X (cell b).1.val ≤ h.2.1 ∧ G.Y (cell b).2.val ≤ h.2.2 :=
    fun h hh => ⟨(hpos h hh).2.1.le, (hpos h hh).2.2.le⟩
  -- the birth cell lies inside every threshold
  have hdx : ∀ h ∈ hs, G.dx (cell b).1 ≤ h.2.1 - G.X (cell b).1.val := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h0, hh0, hlt⟩ := hcon
    have hedge := hkS_edge_x (G.X (cell b).1.val) (G.Y (cell b).2.val) (G.dx (cell b).1) hs hXY
    have hsum := List.single_le_sum (l := hs.map fun h => h.1 * (h.2.2 - G.Y (cell b).2.val) *
        max (G.dx (cell b).1 - (h.2.1 - G.X (cell b).1.val)) 0)
      (fun x hx => by
        obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hx
        exact mul_nonneg (mul_nonneg (hpos h hh).1.le (by linarith [(hpos h hh).2.2])) (le_max_right _ _))
      _ (List.mem_map.2 ⟨h0, hh0, rfl⟩)
    have hpos0 : 0 < h0.1 * (h0.2.2 - G.Y (cell b).2.val) *
        max (G.dx (cell b).1 - (h0.2.1 - G.X (cell b).1.val)) 0 :=
      mul_pos (mul_pos (hpos h0 hh0).1 (by linarith [(hpos h0 hh0).2.2])) (lt_max_of_lt_left (by linarith))
    have hv := hbelow ((cell b).1.val + 1) (cell b).2.val (by omega) hnx le_rfl hny.le
    unfold hkL at hv hanc
    rw [show G.X ((cell b).1.val + 1) = G.X (cell b).1.val + G.dx (cell b).1 by linarith, hedge, hcY,
      harmR] at hv
    nlinarith
  have hdy : ∀ h ∈ hs, G.dy (cell b).2 ≤ h.2.2 - G.Y (cell b).2.val := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h0, hh0, hlt⟩ := hcon
    have hedge := hkS_edge_y (G.X (cell b).1.val) (G.Y (cell b).2.val) (G.dy (cell b).2) hs hXY
    have hsum := List.single_le_sum (l := hs.map fun h => h.1 * (h.2.1 - G.X (cell b).1.val) *
        max (G.dy (cell b).2 - (h.2.2 - G.Y (cell b).2.val)) 0)
      (fun x hx => by
        obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hx
        exact mul_nonneg (mul_nonneg (hpos h hh).1.le (by linarith [(hpos h hh).2.1])) (le_max_right _ _))
      _ (List.mem_map.2 ⟨h0, hh0, rfl⟩)
    have hpos0 : 0 < h0.1 * (h0.2.1 - G.X (cell b).1.val) *
        max (G.dy (cell b).2 - (h0.2.2 - G.Y (cell b).2.val)) 0 :=
      mul_pos (mul_pos (hpos h0 hh0).1 (by linarith [(hpos h0 hh0).2.1])) (lt_max_of_lt_left (by linarith))
    have hv := hbelow (cell b).1.val ((cell b).2.val + 1) le_rfl hnx.le (by omega) hny
    unfold hkL at hv hanc
    rw [show G.Y ((cell b).2.val + 1) = G.Y (cell b).2.val + G.dy (cell b).2 by linarith, hedge, hcX,
      harmC] at hv
    nlinarith
  -- the bilinear formula on the closed birth cell
  have hex := hkS_exact (G.X (cell b).1.val) (G.Y (cell b).2.val) (G.dx (cell b).1) (G.dy (cell b).2)
    hdxp.le hdyp.le hs (fun h hh => ⟨hdx h hh, hdy h hh⟩)
  have hv := hbelow ((cell b).1.val + 1) ((cell b).2.val + 1) (by omega) hnx (by omega) hny
  unfold hkL at hv hanc
  rw [show G.X ((cell b).1.val + 1) = G.X (cell b).1.val + G.dx (cell b).1 by linarith,
    show G.Y ((cell b).2.val + 1) = G.Y (cell b).2.val + G.dy (cell b).2 by linarith, hex, hcY, hcX,
    hcell] at hv
  have hKa : (r + hkC hs) * (G.dx (cell b).1 * G.dy (cell b).2) ≤ G.a (cell b).1 (cell b).2 := by nlinarith
  have ha : 0 < G.a (cell b).1 (cell b).2 := hc.1
  rw [← hrec]
  simp only [gridIval, Grid.invDensity]
  rw [div_le_div_iff₀ ha hK]
  linarith

/-- Arithmetic core of 'the next cutoff lies inside the old `x`-thresholds'. -/
lemma ar_inside_x (r p p' q q' x0 y0 S0 Sm Sp hC F F' C0 Xm : ℝ)
    (hlow : S0 - (Xm - p) * (r * (q - y0)) - (q' - q) * (r * (p - x0)) + (Xm - p) * (q' - q) * hC ≤ Sm)
    (hsl : -((p' - Xm) * (r * (q - y0))) ≤ Sp - Sm)
    (hbnd : F' - F ≤ (r + hC) * (Xm - p) * (q' - q))
    (hv : r * (p' - x0) * (q' - y0) + Sp ≤ F' - C0)
    (hanc : r * (p - x0) * (q - y0) + S0 = F - C0)
    (hpp : 0 < r * (p' - Xm) * (q' - q)) : False := by
  nlinarith

/-- Arithmetic core of 'the next cutoff lies inside the old `y`-thresholds'. -/
lemma ar_inside_y (r p p' q q' x0 y0 S0 Sm Sp hC F F' C0 Ym : ℝ)
    (hlow : S0 - (p' - p) * (r * (q - y0)) - (Ym - q) * (r * (p - x0)) + (p' - p) * (Ym - q) * hC ≤ Sm)
    (hsl : -((q' - Ym) * (r * (p - x0))) ≤ Sp - Sm)
    (hbnd : F' - F ≤ (r + hC) * (Ym - q) * (p' - p))
    (hv : r * (p' - x0) * (q' - y0) + Sp ≤ F' - C0)
    (hanc : r * (p - x0) * (q - y0) + S0 = F - C0)
    (hpp : 0 < r * (q' - Ym) * (p' - p)) : False := by
  nlinarith

/-- Arithmetic core of 'the gap `d` is positive'. -/
lemma ar_gap (r p p' q q' x0 y0 Sp Sn hC F F' C0 Xn : ℝ)
    (hsl : -((Xn - p') * (r * (q - y0))) ≤ Sn - Sp)
    (hvR : r * (Xn - x0) * (q' - y0) + Sn ≤ F' - C0)
    (hLz : r * (p' - x0) * (q' - y0) + Sp = F - C0 + (r + hC) * (p' - p) * (q' - q))
    (hcon : F' - F - (r + hC) * (p' - p) * (q' - q) ≤ 0)
    (hpp : 0 < r * (Xn - p') * (q' - q)) : False := by
  nlinarith

set_option maxHeartbeats 2000000 in
/-- **One update** (§5.2–5.3): from the state at `cut c`, process the old pool `[c, c')` and add the
product hinge with coefficient `AB/d`; the state moves to `cut c'` and the reciprocal drops by the pool's
charge. `hmean`: the pool's means are below the previous pool's; `hdom`: at the first update, the pool is
dominated by the merged window on one mean axis. -/
lemma hstate_step (G : Grid) (π : Processing G) (hm : G.Margins1) (hP : π.Precedence)
    (hM : π.Progress) (K : ℕ) (cut : ℕ → ℕ × ℕ) (cell : ℕ → Fin G.R × Fin G.C)
    (hS : Selected G π K cut cell) (b lo : ℕ) (hb : b < K) (r : ℝ) (hr : 0 < r)
    (hrdef : r = (G.cum (cut (b + 1)).1 (cut (b + 1)).2 - G.cum (cut lo).1 (cut lo).2) /
      ((G.X (cut (b + 1)).1 - G.X (cut lo).1) * (G.Y (cut (b + 1)).2 - G.Y (cut lo).2)))
    (hlo : lo ≤ b) (c c' : ℕ) (hcc : c < c') (hc'b : c' ≤ b) (hs : List (ℝ × ℝ × ℝ)) (acc mX mY : ℝ)
    (st : HState G cut b lo r c hs acc mX mY)
    (hmean : hs ≠ [] → meanX (gridIval G cut cell) (c, c') ≤ mX ∧ meanY (gridIval G cut cell) (c, c') ≤ mY)
    (hdom : hs = [] → meanX (gridIval G cut cell) (c, c') ≤ meanX (gridIval G cut cell) (lo, b + 1) ∨
      meanY (gridIval G cut cell) (c, c') ≤ meanY (gridIval G cut cell) (lo, b + 1)) :
    ∃ h' : ℝ × ℝ × ℝ, HState G cut b lo r c' (h' :: hs) (acc + charge (gridIval G cut cell) (c, c'))
      (meanX (gridIval G cut cell) (c, c')) (meanY (gridIval G cut cell) (c, c')) := by
  -- facts from the grid
  obtain ⟨ex, ey, ef⟩ := segs_eq G cut cell c c' hcc.le
  obtain ⟨px, py, pf⟩ := segs_pos G π hm hP hM K cut cell hS c c' hcc (by omega)
  obtain ⟨ex2, ey2, ef2⟩ := segs_eq G cut cell c' (b + 1) (by omega)
  obtain ⟨px2, py2, pf2⟩ := segs_pos G π hm hP hM K cut cell hS c' (b + 1) (by omega) (by omega)
  obtain ⟨exW, eyW, efW⟩ := segs_eq G cut cell lo (b + 1) (by omega)
  obtain ⟨pxW, pyW, pfW⟩ := segs_pos G π hm hP hM K cut cell hS lo (b + 1) (by omega) (by omega)
  have hmX : meanX (gridIval G cut cell) (c, c') = (G.cum (cut c').1 (cut c').2 - G.cum (cut c).1 (cut c).2) /
      (G.X (cut c').1 - G.X (cut c).1) := by unfold meanX; rw [ex, ef]
  have hmY : meanY (gridIval G cut cell) (c, c') = (G.cum (cut c').1 (cut c').2 - G.cum (cut c).1 (cut c).2) /
      (G.Y (cut c').2 - G.Y (cut c).2) := by unfold meanY; rw [ey, ef]
  have hch : charge (gridIval G cut cell) (c, c') = (G.X (cut c').1 - G.X (cut c).1) *
      (G.Y (cut c').2 - G.Y (cut c).2) / (G.cum (cut c').1 (cut c').2 - G.cum (cut c).1 (cut c).2) := by
    unfold charge; rw [ex, ey, ef]
  have hmXW : meanX (gridIval G cut cell) (lo, b + 1) = (G.cum (cut (b + 1)).1 (cut (b + 1)).2 -
      G.cum (cut lo).1 (cut lo).2) / (G.X (cut (b + 1)).1 - G.X (cut lo).1) := by unfold meanX; rw [exW, efW]
  have hmYW : meanY (gridIval G cut cell) (lo, b + 1) = (G.cum (cut (b + 1)).1 (cut (b + 1)).2 -
      G.cum (cut lo).1 (cut lo).2) / (G.Y (cut (b + 1)).2 - G.Y (cut lo).2) := by unfold meanY; rw [eyW, efW]
  rw [ex] at px
  rw [ey] at py
  rw [ef] at pf
  rw [ex2] at px2
  rw [ey2] at py2
  rw [ef2] at pf2
  rw [exW] at pxW
  rw [eyW] at pyW
  rw [efW] at pfW
  rw [hmX, hmY, hch]
  rw [hmX, hmY] at hmean
  rw [hmX, hmY, hmXW, hmYW] at hdom
  -- index facts
  have hi1 : (cut c).1 < (cut c').1 := by
    by_contra hcon; push Not at hcon; have := hk_X_mono G hcon; linarith
  have hj1 : (cut c).2 < (cut c').2 := by
    by_contra hcon; push Not at hcon; have := hk_Y_mono G hcon; linarith
  have hi2 : (cut c').1 < (cut (b + 1)).1 := by
    by_contra hcon; push Not at hcon; have := hk_X_mono G hcon; linarith
  have hj2 : (cut c').2 < (cut (b + 1)).2 := by
    by_contra hcon; push Not at hcon; have := hk_Y_mono G hcon; linarith
  obtain ⟨-, -, hRx, hCy⟩ := next_cut_bounds G π hM K cut cell hS b hb
  -- the birth at `cut c'`
  have hc'K : c' < K := by omega
  have hbir := hS.birth c' hc'K
  have hcut' := hS.cut_eq c' hc'K
  have e1' : (cut c').1 = (cell c').1.val := by rw [hcut']
  have e2' : (cut c').2 = (cell c').2.val := by rw [hcut']
  have harmR := birth_cum_row G π hP (cell c') hbir
  have harmC := birth_cum_col G π hP (cell c') hbir
  rw [← e1', ← e2'] at harmR harmC
  have hXs := X_succ G (cut c').1 (by omega)
  have hYs := Y_succ G (cut c').2 (by omega)
  have hdx' := G.dx_pos ⟨(cut c').1, by omega⟩
  have hdy' := G.dy_pos ⟨(cut c').2, by omega⟩
  obtain ⟨hpos, hcY, hcX, hanc, hbelow, hrec, hfar, hmeans, hstart⟩ := st
  have hv := hbelow (cut c').1 (cut c').2 hi1.le hi2.le hj1.le hj2.le
  have hvR := hbelow ((cut c').1 + 1) (cut c').2 (by omega) (by omega) hj1.le hj2.le
  have hvC := hbelow (cut c').1 ((cut c').2 + 1) hi1.le hi2.le (by omega) (by omega)
  -- abbreviations
  set x0 := G.X (cut lo).1 with hx0
  set y0 := G.Y (cut lo).2 with hy0
  set C0 := G.cum (cut lo).1 (cut lo).2 with hC0
  set p := G.X (cut c).1 with hp
  set q := G.Y (cut c).2 with hq
  set p' := G.X (cut c').1 with hp'
  set q' := G.Y (cut c').2 with hq'
  set F := G.cum (cut c).1 (cut c).2 with hF
  set F' := G.cum (cut c').1 (cut c').2 with hF'
  set PX := G.X (cut (b + 1)).1 with hPX
  set QY := G.Y (cut (b + 1)).2 with hQY
  set T := G.cum (cut (b + 1)).1 (cut (b + 1)).2 with hT
  have hCnn : ∀ h ∈ hs, 0 ≤ h.1 := fun h hh => (hpos h hh).1.le
  have hk0pos : 0 < r + hkC hs := add_pos_of_pos_of_nonneg hr (hkC_nonneg hs hCnn)
  have hXY : ∀ h ∈ hs, p ≤ h.2.1 ∧ q ≤ h.2.2 := fun h hh => ⟨(hpos h hh).2.1.le, (hpos h hh).2.2.le⟩
  -- mean bounds against the old thresholds
  have hbX : ∀ h ∈ hs, F' - F ≤ (r + hkC hs) * (h.2.1 - p) * (q' - q) := by
    intro h hh
    have h1 := (hmean (List.ne_nil_of_mem hh)).2
    have h2 := (hmeans h hh).1
    rw [div_le_iff₀ py] at h1
    calc F' - F ≤ mY * (q' - q) := h1
      _ ≤ (r + hkC hs) * (h.2.1 - p) * (q' - q) := mul_le_mul_of_nonneg_right h2 py.le
  have hbY : ∀ h ∈ hs, F' - F ≤ (r + hkC hs) * (h.2.2 - q) * (p' - p) := by
    intro h hh
    have h1 := (hmean (List.ne_nil_of_mem hh)).1
    have h2 := (hmeans h hh).2
    rw [div_le_iff₀ px] at h1
    calc F' - F ≤ mX * (p' - p) := h1
      _ ≤ (r + hkC hs) * (h.2.2 - q) * (p' - p) := mul_le_mul_of_nonneg_right h2 px.le
  -- (i) the next cutoff lies inside the old `x`-thresholds
  have hdx : ∀ h ∈ hs, p' - p ≤ h.2.1 - p := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h0, hh0, hlt⟩ := hcon
    obtain ⟨hmn, hmnmem, hmnle⟩ := hs.toFinset.exists_min_image (fun h => h.2.1)
      ⟨h0, List.mem_toFinset.2 hh0⟩
    have hmn' := List.mem_toFinset.1 hmnmem
    have hmle : ∀ h ∈ hs, hmn.2.1 ≤ h.2.1 := fun h hh => hmnle h (List.mem_toFinset.2 hh)
    have hu0 : 0 ≤ hmn.2.1 - p := by linarith [(hpos hmn hmn').2.1]
    have hult : hmn.2.1 < p' := by linarith [hmle h0 hh0]
    have hlow := hkS_lower p q (hmn.2.1 - p) (q' - q) hu0 py.le hs (fun h hh => ⟨hCnn h hh,
      by linarith [hmle h hh], by linarith [(hXY h hh).2]⟩)
    rw [show p + (hmn.2.1 - p) = hmn.2.1 by ring, show q + (q' - q) = q' by ring] at hlow
    have hsl := hkS_slope_x hmn.2.1 p' q' q hult.le (by linarith) hs (fun h hh => ⟨hCnn h hh, (hXY h hh).2⟩)
    have hbnd := hbX hmn hmn'
    have hpp := mul_pos (mul_pos hr (sub_pos.2 hult)) py
    unfold hkL at hv hanc
    rw [hcY, hcX] at hlow
    rw [hcY] at hsl
    exact ar_inside_x r p p' q q' x0 y0 _ _ _ (hkC hs) F F' C0 hmn.2.1 hlow hsl hbnd hv hanc hpp
  -- (ii) and inside the old `y`-thresholds
  have hdy : ∀ h ∈ hs, q' - q ≤ h.2.2 - q := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h0, hh0, hlt⟩ := hcon
    obtain ⟨hmn, hmnmem, hmnle⟩ := hs.toFinset.exists_min_image (fun h => h.2.2)
      ⟨h0, List.mem_toFinset.2 hh0⟩
    have hmn' := List.mem_toFinset.1 hmnmem
    have hmle : ∀ h ∈ hs, hmn.2.2 ≤ h.2.2 := fun h hh => hmnle h (List.mem_toFinset.2 hh)
    have hu0 : 0 ≤ hmn.2.2 - q := by linarith [(hpos hmn hmn').2.2]
    have hult : hmn.2.2 < q' := by linarith [hmle h0 hh0]
    have hlow := hkS_lower_y p q (p' - p) (hmn.2.2 - q) px.le hu0 hs (fun h hh => ⟨hCnn h hh,
      by linarith [hmle h hh], by linarith [(hXY h hh).1]⟩)
    rw [show p + (p' - p) = p' by ring, show q + (hmn.2.2 - q) = hmn.2.2 by ring] at hlow
    have hsl := hkS_slope_y hmn.2.2 q' p' p hult.le (by linarith) hs (fun h hh => ⟨hCnn h hh, (hXY h hh).1⟩)
    have hbnd := hbY hmn hmn'
    have hpp := mul_pos (mul_pos hr (sub_pos.2 hult)) px
    unfold hkL at hv hanc
    rw [hcY, hcX] at hlow
    rw [hcX] at hsl
    exact ar_inside_y r p p' q q' x0 y0 _ _ _ (hkC hs) F F' C0 hmn.2.2 hlow hsl hbnd hv hanc hpp
  -- (iii) the bilinear formula at the next cutoff
  have hex := hkS_exact p q (p' - p) (q' - q) px.le py.le hs (fun h hh => ⟨hdx h hh, hdy h hh⟩)
  rw [show p + (p' - p) = p' by ring, show q + (q' - q) = q' by ring] at hex
  have hLz : hkL r x0 y0 hs p' q' = F - C0 + (r + hkC hs) * (p' - p) * (q' - q) := by
    unfold hkL at hanc ⊢
    rw [hex, hcY, hcX]
    linear_combination hanc
  -- (iv) the gap `d = Δf − K Δx Δy` is positive (empty arm of the new birth)
  have hdpos : 0 < F' - F - (r + hkC hs) * (p' - p) * (q' - q) := by
    by_contra hcon
    push Not at hcon
    have hsl := hkS_slope_x p' (G.X ((cut c').1 + 1)) q' q (by linarith) (by linarith) hs
      (fun h hh => ⟨hCnn h hh, (hXY h hh).2⟩)
    rw [hcY] at hsl
    have hpp : 0 < r * (G.X ((cut c').1 + 1) - p') * (q' - q) := by
      rw [hXs]
      exact mul_pos (mul_pos hr hdx') py
    unfold hkL at hvR hLz
    rw [harmR] at hvR
    exact ar_gap r p p' q q' x0 y0 _ _ (hkC hs) F F' C0 _ hsl hvR hLz hcon hpp
  set d := F' - F - (r + hkC hs) * (p' - p) * (q' - q) with hd
  set A := (r + hkC hs) * (q' - q) with hA
  set B := (r + hkC hs) * (p' - p) with hB
  have hApos : 0 < A := mul_pos hk0pos py
  have hBpos : 0 < B := mul_pos hk0pos px
  have hdA : 0 < d / A := div_pos hdpos hApos
  have hdB : 0 < d / B := div_pos hdpos hBpos
  have hC' : 0 < A * B / d := div_pos (mul_pos hApos hBpos) hdpos
  have hga := hinge_algebra (r + hkC hs) (p' - p) (q' - q) (F' - F) hk0pos px py hdpos
  have hXid : p' + d / A = p + (F' - F) / A := by
    rw [hd, hA]
    field_simp
    ring
  have hYid : q' + d / B = q + (F' - F) / B := by
    rw [hd, hB]
    field_simp
    ring
  have hX'le : ∀ h ∈ hs, p' + d / A ≤ h.2.1 := by
    intro h hh
    rw [hXid]
    have : (F' - F) / A ≤ h.2.1 - p := by
      rw [div_le_iff₀ hApos, hA]
      calc F' - F ≤ (r + hkC hs) * (h.2.1 - p) * (q' - q) := hbX h hh
        _ = (h.2.1 - p) * ((r + hkC hs) * (q' - q)) := by ring
    linarith
  have hY'le : ∀ h ∈ hs, q' + d / B ≤ h.2.2 := by
    intro h hh
    rw [hYid]
    have : (F' - F) / B ≤ h.2.2 - q := by
      rw [div_le_iff₀ hBpos, hB]
      calc F' - F ≤ (r + hkC hs) * (h.2.2 - q) * (p' - p) := hbY h hh
        _ = (h.2.2 - q) * ((r + hkC hs) * (p' - p)) := by ring
    linarith
  have hBA : A * B / d * (d / A) = B := by field_simp
  have hAB : A * B / d * (d / B) = A := by field_simp
  have hprod : A * B / d * (d / A) * (d / B) = d := by rw [hBA]; field_simp
  have hK'pos : 0 < r + (A * B / d + hkC hs) := by linarith
  -- far corner: every hinge vanishes there
  have hfar' : ∀ h ∈ (A * B / d, p' + d / A, q' + d / B) :: hs, h.2.1 ≤ PX ∨ h.2.2 ≤ QY := by
    intro h hh
    rcases List.mem_cons.1 hh with rfl | hh
    · by_cases hne : hs = []
      · have hcl := hstart hne
        subst hne
        have hpx : p = x0 := by rw [hp, hx0, hcl]
        have hqy : q = y0 := by rw [hq, hy0, hcl]
        have hFC : F = C0 := by rw [hF, hC0, hcl]
        have hC0' : hkC ([] : List (ℝ × ℝ × ℝ)) = 0 := by simp [hkC]
        have hrr : r * (PX - x0) * (QY - y0) = T - C0 := by rw [hrdef]; exact rate_mul _ _ _ pxW pyW
        rcases hdom rfl with hdm | hdm
        · right
          show q' + d / B ≤ QY
          rw [hYid]
          rw [div_le_div_iff₀ px pxW] at hdm
          have : (F' - F) / B ≤ QY - y0 := by
            rw [div_le_iff₀ hBpos, hB, hC0']
            have h3 : (F' - F) * (PX - x0) ≤ ((QY - y0) * ((r + 0) * (p' - p))) * (PX - x0) := by
              calc (F' - F) * (PX - x0) ≤ (T - C0) * (p' - p) := hdm
                _ = _ := by rw [← hrr]; ring
            exact le_of_mul_le_mul_right h3 pxW
          linarith
        · left
          show p' + d / A ≤ PX
          rw [hXid]
          rw [div_le_div_iff₀ py pyW] at hdm
          have : (F' - F) / A ≤ PX - x0 := by
            rw [div_le_iff₀ hApos, hA, hC0']
            have h3 : (F' - F) * (QY - y0) ≤ ((PX - x0) * ((r + 0) * (q' - q))) * (QY - y0) := by
              calc (F' - F) * (QY - y0) ≤ (T - C0) * (q' - q) := hdm
                _ = _ := by rw [← hrr]; ring
            exact le_of_mul_le_mul_right h3 pyW
          linarith
      · obtain ⟨h0, hh0⟩ := List.exists_mem_of_ne_nil hs hne
        rcases hfar h0 hh0 with h1 | h1
        · left
          show p' + d / A ≤ PX
          linarith [hX'le h0 hh0]
        · right
          show q' + d / B ≤ QY
          linarith [hY'le h0 hh0]
    · exact hfar h hh
  refine ⟨(A * B / d, p' + d / A, q' + d / B), ⟨?_, ?_, ?_, ?_, ?_, ?_, hfar', ?_, ?_⟩⟩
  · -- pos
    intro h hh
    rcases List.mem_cons.1 hh with rfl | hh
    · exact ⟨hC', by linarith, by linarith⟩
    · exact ⟨(hpos h hh).1, by linarith [hX'le h hh], by linarith [hY'le h hh]⟩
  · -- cancY
    rw [hkY_cons]
    dsimp only
    have hsh := hkY_shift q (q' - q) hs
    rw [show q + (q' - q) = q' by ring] at hsh
    rw [hsh, hcY, show q' + d / B - q' = d / B by ring, hAB, hA]
    ring
  · -- cancX
    rw [hkX_cons]
    dsimp only
    have hsh := hkX_shift p (p' - p) hs
    rw [show p + (p' - p) = p' by ring] at hsh
    rw [hsh, hcX, show p' + d / A - p' = d / A by ring, hBA, hB]
    ring
  · -- anchor
    unfold hkL at hLz ⊢
    rw [hkS_cons]
    dsimp only
    rw [show p' + d / A - p' = d / A by ring, show q' + d / B - q' = d / B by ring,
      max_eq_left hdA.le, max_eq_left hdB.le, hprod]
    linear_combination hLz + hd
  · -- below
    have hCnn' : ∀ h ∈ (A * B / d, p' + d / A, q' + d / B) :: hs, 0 ≤ h.1 := by
      intro h hh
      rcases List.mem_cons.1 hh with rfl | hh
      · exact hC'.le
      · exact hCnn h hh
    apply rect_comparison G π hm hP hM K cut cell hS b hb _ _ hi2 hj2
    · exact fun y => hkL_convex_x _ _ _ _ hCnn' y
    · exact fun x => hkL_convex_y _ _ _ _ hCnn' x
    · intro i j hi hi' hj hj' hij
      rcases hij with rfl | rfl
      · -- near column edge `x = p'`
        show hkL r x0 y0 _ p' (G.Y j) ≤ G.cum (cut c').1 j - C0
        have hYj : q' ≤ G.Y j := hk_Y_mono G hj
        have hmono := cum_mono G (le_refl (cut c').1) hj
        by_cases hyY : G.Y j ≤ q' + d / B
        · have hex2 := hkS_exact p q (p' - p) (G.Y j - q) px.le (by linarith) hs
            (fun h hh => ⟨hdx h hh, by linarith [hY'le h hh]⟩)
          rw [show p + (p' - p) = p' by ring, show q + (G.Y j - q) = G.Y j by ring] at hex2
          unfold hkL at hanc ⊢
          rw [hkS_cons]
          dsimp only
          rw [show p' + d / A - p' = d / A by ring, max_eq_left hdA.le, max_eq_left (by linarith : 0 ≤ q' + d / B - G.Y j),
            hex2, hcY, hcX]
          have e : A * B / d * (d / A) * (q' + d / B - G.Y j) = B * (q' - G.Y j) + d := by
            rw [hBA]
            field_simp
            ring
          have : r * (p' - x0) * (G.Y j - y0) + (A * B / d * (d / A) * (q' + d / B - G.Y j) +
              (hkS hs p q - (p' - p) * (r * (q - y0)) - (G.Y j - q) * (r * (p - x0)) +
                (p' - p) * (G.Y j - q) * hkC hs)) = F' - C0 := by
            rw [e]
            linear_combination hanc + hd + hB
          rw [this]
          linarith
        · have hz : max (q' + d / B - G.Y j) 0 = 0 := max_eq_right (by linarith)
          have hold := hbelow (cut c').1 j hi1.le hi2.le (le_trans hj1.le hj) hj'
          unfold hkL at hold ⊢
          rw [hkS_cons]
          dsimp only
          rw [hz, mul_zero, zero_add]
          exact hold
      · -- near row edge `y = q'`
        show hkL r x0 y0 _ (G.X i) q' ≤ G.cum i (cut c').2 - C0
        have hXi : p' ≤ G.X i := hk_X_mono G hi
        have hmono := cum_mono G hi (le_refl (cut c').2)
        by_cases hxX : G.X i ≤ p' + d / A
        · have hex2 := hkS_exact p q (G.X i - p) (q' - q) (by linarith) py.le hs
            (fun h hh => ⟨by linarith [hX'le h hh], hdy h hh⟩)
          rw [show p + (G.X i - p) = G.X i by ring, show q + (q' - q) = q' by ring] at hex2
          unfold hkL at hanc ⊢
          rw [hkS_cons]
          dsimp only
          rw [show q' + d / B - q' = d / B by ring, max_eq_left hdB.le,
            max_eq_left (by linarith : 0 ≤ p' + d / A - G.X i), hex2, hcY, hcX]
          have e : A * B / d * (p' + d / A - G.X i) * (d / B) = A * (p' - G.X i) + d := by
            rw [mul_right_comm, hAB]
            field_simp
            ring
          have : r * (G.X i - x0) * (q' - y0) + (A * B / d * (p' + d / A - G.X i) * (d / B) +
              (hkS hs p q - (G.X i - p) * (r * (q - y0)) - (q' - q) * (r * (p - x0)) +
                (G.X i - p) * (q' - q) * hkC hs)) = F' - C0 := by
            rw [e]
            linear_combination hanc + hd + hA
          rw [this]
          linarith
        · have hz : max (p' + d / A - G.X i) 0 = 0 := max_eq_right (by linarith)
          have hold := hbelow i (cut c').2 (le_trans hi1.le hi) hi' hj1.le hj2.le
          unfold hkL at hold ⊢
          rw [hkS_cons]
          dsimp only
          rw [hz, mul_zero, zero_mul, zero_add]
          exact hold
    · -- far corner
      show hkL r x0 y0 _ PX QY ≤ T - C0
      unfold hkL
      rw [hkS_far PX QY _ hfar', add_zero, hrdef]
      exact le_of_eq (rate_mul _ _ _ pxW pyW)
  · -- recip
    rw [hkC_cons]
    dsimp only
    have h1 : 1 / (r + (A * B / d + hkC hs)) = 1 / (r + hkC hs) - (p' - p) * (q' - q) / (F' - F) := by
      rw [show r + (A * B / d + hkC hs) = (r + hkC hs) + A * B / d by ring]
      exact hga.1
    rw [h1, hrec]
    ring
  · -- means
    intro h hh
    rw [hkC_cons]
    dsimp only
    have hK' : r + (A * B / d + hkC hs) = (r + hkC hs) + A * B / d := by ring
    have hmY' : (r + (A * B / d + hkC hs)) * (d / A) = (F' - F) / (q' - q) := by rw [hK']; exact hga.2.1
    have hmX' : (r + (A * B / d + hkC hs)) * (d / B) = (F' - F) / (p' - p) := by rw [hK']; exact hga.2.2
    rcases List.mem_cons.1 hh with rfl | hh
    · dsimp only
      rw [show p' + d / A - p' = d / A by ring, show q' + d / B - q' = d / B by ring, hmY', hmX']
      exact ⟨le_refl _, le_refl _⟩
    · constructor
      · rw [← hmY']
        exact mul_le_mul_of_nonneg_left (by linarith [hX'le h hh]) hK'pos.le
      · rw [← hmX']
        exact mul_le_mul_of_nonneg_left (by linarith [hY'le h hh]) hK'pos.le
  · -- start
    intro hnil
    exact absurd hnil (List.cons_ne_nil _ _)

lemma chain_head_le_last : ∀ (l : List ℕ) (a b : ℕ), (a :: l).IsChain (· < ·) → (a :: l).getLast? = some b →
    a ≤ b := by
  intro l
  induction l with
  | nil =>
    intro a b _ h
    simp at h
    omega
  | cons x l ih =>
    intro a b hc h
    have hc' := List.isChain_cons_cons.1 hc
    have h' : (x :: l).getLast? = some b := h
    have := ih x b hc'.2 h'
    have : a < x := hc'.1
    omega

/-- **The pooling run** (§5.4): process the old pools left to right from any valid state. -/
lemma hstate_run (G : Grid) (π : Processing G) (hm : G.Margins1) (hP : π.Precedence)
    (hM : π.Progress) (K : ℕ) (cut : ℕ → ℕ × ℕ) (cell : ℕ → Fin G.R × Fin G.C)
    (hS : Selected G π K cut cell) (b lo : ℕ) (hb : b < K) (r : ℝ) (hr : 0 < r)
    (hrdef : r = (G.cum (cut (b + 1)).1 (cut (b + 1)).2 - G.cum (cut lo).1 (cut lo).2) /
      ((G.X (cut (b + 1)).1 - G.X (cut lo).1) * (G.Y (cut (b + 1)).2 - G.Y (cut lo).2)))
    (hlo : lo ≤ b) :
    ∀ (rest : List ℕ) (c : ℕ) (hs : List (ℝ × ℝ × ℝ)) (acc mX mY : ℝ),
      HState G cut b lo r c hs acc mX mY → lo ≤ c →
      (c :: rest).IsChain (· < ·) → (c :: rest).getLast? = some b →
      (∀ c', rest.head? = some c' → hs ≠ [] →
        meanX (gridIval G cut cell) (c, c') ≤ mX ∧ meanY (gridIval G cut cell) (c, c') ≤ mY) →
      (blocksOf (c :: rest)).IsChain (fun P Q => meanX (gridIval G cut cell) Q ≤ meanX (gridIval G cut cell) P ∧
        meanY (gridIval G cut cell) Q ≤ meanY (gridIval G cut cell) P) →
      (hs = [] → ∀ c', rest.head? = some c' →
        meanX (gridIval G cut cell) (c, c') ≤ meanX (gridIval G cut cell) (lo, b + 1) ∨
        meanY (gridIval G cut cell) (c, c') ≤ meanY (gridIval G cut cell) (lo, b + 1)) →
      (gridIval G cut cell b).ρ ≤ 1 / r - (acc + ((blocksOf (c :: rest)).map (charge (gridIval G cut cell))).sum) := by
  intro rest
  induction rest with
  | nil =>
    intro c hs acc mX mY st _ _ hlast _ _ _
    have hcb : c = b := by simpa using hlast
    subst hcb
    have := hstate_final G π hm hP hM K cut cell hS c lo hb r hr hs acc mX mY st
    simpa [blocksOf] using this
  | cons c' rest' ih =>
    intro c hs acc mX mY st hloc hchain hlast hmean hblocks hdom
    have hc2 := List.isChain_cons_cons.1 hchain
    have hlast' : (c' :: rest').getLast? = some b := hlast
    have hc'b := chain_head_le_last rest' c' b hc2.2 hlast'
    obtain ⟨h', st'⟩ := hstate_step G π hm hP hM K cut cell hS b lo hb r hr hrdef hlo c c' hc2.1 hc'b hs acc
      mX mY st (fun hne => hmean c' rfl hne) (fun hnil => hdom hnil c' rfl)
    have hbl : blocksOf (c :: c' :: rest') = (c, c') :: blocksOf (c' :: rest') := rfl
    rw [hbl] at hblocks ⊢
    have hmean' : ∀ c'', rest'.head? = some c'' → h' :: hs ≠ [] →
        meanX (gridIval G cut cell) (c', c'') ≤ meanX (gridIval G cut cell) (c, c') ∧
        meanY (gridIval G cut cell) (c', c'') ≤ meanY (gridIval G cut cell) (c, c') := by
      intro c'' hhd _
      obtain ⟨tl, rfl⟩ := exists_cons_of_head? hhd
      have hbl2 : blocksOf (c' :: c'' :: tl) = (c', c'') :: blocksOf (c'' :: tl) := rfl
      rw [hbl2] at hblocks
      exact (List.isChain_cons_cons.1 hblocks).1
    have := ih c' (h' :: hs) (acc + charge (gridIval G cut cell) (c, c')) _ _ st' (by omega) hc2.2 hlast'
      hmean' hblocks.tail (fun hnil => absurd hnil (List.cons_ne_nil _ _))
    rw [List.map_cons, List.sum_cons]
    linarith

/-- **ChainHyp for grids** (§5.2–5.4): the input of the stack lemma.
Informal: in the merged window `[lo, b+1)`, start with `L = r x y` (`r = T/(PQ)`, valid by the window
bound) and process the old pools' endpoints left to right.
* Inside the thresholds (`hkS_lower` and `hkS_slope_x` at the nearest threshold, in `hstate_step`): the next cutoff
  lies strictly before the old thresholds. The empty arm excludes equality.
* Then the bilinear formula gives `d = Δf − KΔxΔy > 0`, and the new product with coefficient `AB/d` keeps
  `L ≤ G`: the near edges are `max(L_old, G(z'))` by slope cancellation; the far edges follow from
  convexity of `L`, concavity of `G` and the endpoint bounds; then the M3 comparison.
* The thresholds nest because the old pools' means decrease. The first product fits the dominated axis.
* The reciprocals decrease by exactly the old pools' charges (`hinge_algebra`), and the marked cell of
  the last birth has density `≥ K'` (its empty arm cannot pass the nearest threshold). -/
theorem hinge_chain (G : Grid) (π : Processing G) (hm : G.Margins1) (hP : π.Precedence)
    (hM : π.Progress) (K : ℕ) (cut : ℕ → ℕ × ℕ) (cell : ℕ → Fin G.R × Fin G.C)
    (hS : Selected G π K cut cell) :
    ChainHyp (gridIval G cut cell) K := by
  intro cuts lo b hb hhead hlast hchain hmeans hdom
  obtain ⟨rest, rfl⟩ := exists_cons_of_head? hhead
  have hlo := chain_head_le_last rest lo b hchain hlast
  obtain ⟨exW, eyW, efW⟩ := segs_eq G cut cell lo (b + 1) (by omega)
  obtain ⟨pxW, pyW, pfW⟩ := segs_pos G π hm hP hM K cut cell hS lo (b + 1) (by omega) (by omega)
  have hcharge : charge (gridIval G cut cell) (lo, b + 1) =
      1 / ((G.cum (cut (b + 1)).1 (cut (b + 1)).2 - G.cum (cut lo).1 (cut lo).2) /
        ((G.X (cut (b + 1)).1 - G.X (cut lo).1) * (G.Y (cut (b + 1)).2 - G.Y (cut lo).2))) := by
    unfold charge
    rw [exW, eyW, efW, one_div_div]
  rw [exW] at pxW
  rw [eyW] at pyW
  rw [efW] at pfW
  have hr : 0 < (G.cum (cut (b + 1)).1 (cut (b + 1)).2 - G.cum (cut lo).1 (cut lo).2) /
      ((G.X (cut (b + 1)).1 - G.X (cut lo).1) * (G.Y (cut (b + 1)).2 - G.Y (cut lo).2)) :=
    div_pos pfW (mul_pos pxW pyW)
  have st0 := hstate_init G π hm hP hM K cut cell hS b lo hb hlo 0 0
  have hrun := hstate_run G π hm hP hM K cut cell hS b lo hb _ hr rfl hlo rest lo [] 0 0 0 st0 le_rfl
    hchain hlast (fun _ _ hne => absurd rfl hne) hmeans (fun _ c' hhd => by
      have hmem : (lo, c') ∈ blocksOf (lo :: rest) := by
        obtain ⟨tl, rfl⟩ := exists_cons_of_head? hhd
        show (lo, c') ∈ (lo, c') :: blocksOf (c' :: tl)
        exact List.mem_cons_self
      rcases hdom with h1 | h1
      · exact Or.inl (h1 _ hmem)
      · exact Or.inr (h1 _ hmem))
  rw [hcharge]
  linarith

end LohBlueprint

-- ===== M24Assembly =====

/-!
# Assembly of statement (3) from M2 and M4 (paper §3 and §5)

* `birth_lemma` (Proposition 6): in a grid with margins one, precedence and progress, the inverse
  densities of the births sum to at most the side `m`.
* `commonMinIneq`: statement (3) (Proposition 3).
-/

open Finset
open scoped Classical

noncomputable section

namespace LohBlueprint

/-- Scaling the masses by `c > 0` keeps optimisers (the objective and `E` scale by `c`). -/
lemma optimizer_scale {N : ℕ} (R : Fin N → Fin N → Prop) (p : Mass N) (u : Fin N → ℝ) (c : ℝ)
    (hc : 0 < c) (hp : ∀ i, 0 ≤ p i) (hu : IsOptimizer R p u) :
    IsOptimizer R (fun i => c * p i) u := by
  obtain ⟨⟨hu0, hupos, huch⟩, huE⟩ := hu
  have hpos : ∀ i, 0 < c * p i ↔ 0 < p i := fun i => mul_pos_iff_of_pos_left hc
  have hfeas : ∀ d, Feasible R (fun i => c * p i) d ↔ Feasible R p d := fun d => by
    unfold Feasible
    simp only [hpos]
  have hobj : ∀ d, obj (fun i => c * p i) d = c * obj p d := fun d => by
    unfold obj
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hcp : ∀ i, 0 ≤ c * p i := fun i => mul_nonneg hc.le (hp i)
  have hfu : Feasible R (fun i => c * p i) u := (hfeas u).mpr ⟨hu0, hupos, huch⟩
  refine ⟨hfu, le_antisymm ?_ (E_le_obj R _ hcp u hfu)⟩
  rw [hobj, huE]
  unfold E
  apply le_csInf ⟨obj (fun i => c * p i) u, Set.mem_image_of_mem _ hfu⟩
  rintro _ ⟨d, hd, rfl⟩
  rw [hobj]
  exact mul_le_mul_of_nonneg_left (E_le_obj R p hp d ((hfeas d).mp hd)) hc.le

/-- **Proposition 6.**
Informal: list all births in processing order as `cell 0, …, cell (K−1)` (the first processed cell is a
birth). Set `cut K = (R, C)` and apply `marks_le` with `hinge_chain`, `cutoffs_increasing` and
`prefix_bounds`. -/
theorem birth_lemma (G : Grid) (π : Processing G) (hm : G.Margins1) (hP : π.Precedence)
    (hM : π.Progress) : π.birthSum ≤ G.side := by
  obtain ⟨B, hB⟩ : ∃ B : Finset (Fin G.R × Fin G.C), B = univ.filter (fun c => π.IsBirth c) := ⟨_, rfl⟩
  have hside0 : 0 ≤ G.side := Finset.sum_nonneg fun i _ => (G.dx_pos i).le
  have hbs : π.birthSum = ∑ c ∈ B, G.invDensity c := by
    rw [hB]
    rfl
  rcases B.eq_empty_or_nonempty with hBe | ⟨c0, hc0⟩
  · rw [hbs, hBe, Finset.sum_empty]
    exact hside0
  obtain ⟨K, hK⟩ : ∃ K, K = B.card := ⟨_, rfl⟩
  have hKpos : 0 < K := by
    rw [hK]
    exact Finset.card_pos.mpr ⟨c0, hc0⟩
  have hRcard : (B.image π.rank).card = K := by
    rw [hK]
    exact Finset.card_image_of_injective _ π.inj
  -- births listed by increasing rank
  obtain ⟨f, hfdef⟩ : ∃ f, f = (B.image π.rank).orderEmbOfFin hRcard := ⟨_, rfl⟩
  have hfmono : StrictMono f := by
    rw [hfdef]
    exact OrderEmbedding.strictMono _
  have hfmem : ∀ k : Fin K, ∃ c ∈ B, π.rank c = f k := fun k => by
    rw [hfdef]
    exact Finset.mem_image.mp (Finset.orderEmbOfFin_mem _ hRcard k)
  have hfrange : ∀ c ∈ B, ∃ k, f k = π.rank c := fun c hc => by
    have h1 : π.rank c ∈ Set.range f := by
      rw [hfdef, Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hc)
    exact h1
  obtain ⟨pick, hpick⟩ : ∃ pick : Fin K → Fin G.R × Fin G.C, ∀ k, pick k ∈ B ∧ π.rank (pick k) = f k :=
    ⟨fun k => Classical.choose (hfmem k), fun k => Classical.choose_spec (hfmem k)⟩
  obtain ⟨cell, hcell⟩ : ∃ cell : ℕ → Fin G.R × Fin G.C,
      cell = fun n => if h : n < K then pick ⟨n, h⟩ else c0 := ⟨_, rfl⟩
  have hcellB : ∀ n (h : n < K), cell n = pick ⟨n, h⟩ := fun n h => by
    rw [hcell]
    exact dif_pos h
  obtain ⟨cut, hcut⟩ : ∃ cut : ℕ → ℕ × ℕ,
      cut = fun n => if n < K then ((cell n).1.val, (cell n).2.val) else (G.R, G.C) := ⟨_, rfl⟩
  have hbirth : ∀ k < K, π.IsBirth (cell k) := fun k hk => by
    rw [hcellB k hk]
    have h1 := (hpick ⟨k, hk⟩).1
    rw [hB] at h1
    exact (Finset.mem_filter.mp h1).2
  have hS : Selected G π K cut cell :=
    { pos := hKpos
      birth := hbirth
      cut_eq := fun k hk => by
        rw [hcut]
        exact if_pos hk
      ordered := fun k hk => by
        rw [hcellB k (by omega), hcellB (k + 1) hk, (hpick _).2, (hpick _).2]
        exact hfmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      first := fun c hc => by
        obtain ⟨cs, hcs, hmin⟩ := Finset.exists_min_image (univ.filter (fun c => G.Occ c)) π.rank
          ⟨c, by simp [hc]⟩
        have hcsOcc := (Finset.mem_filter.mp hcs).2
        have hcsB : cs ∈ B := by
          rw [hB]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcsOcc, fun j hj => hmin _ (by simp [hj]),
            fun i hi => hmin _ (by simp [hi])⟩
        obtain ⟨j, hj⟩ := hfrange cs hcsB
        rw [hcellB 0 hKpos, (hpick _).2]
        calc f ⟨0, hKpos⟩ ≤ f j := hfmono.monotone (Fin.mk_le_of_le_val (Nat.zero_le _))
          _ = π.rank cs := hj
          _ ≤ π.rank c := hmin c (by simp [hc])
      last := by
        rw [hcut]
        exact if_neg (lt_irrefl K) }
  have hpb := prefix_bounds G π hm K cut cell hS hP hM
  have hmarks := marks_le (gridIval G cut cell) K G.side
    (cutoffs_increasing G π hm hP hM K cut cell hS).2 (hinge_chain G π hm hP hM K cut cell hS) hpb.1 hpb.2
  have hbij : ∑ k ∈ range K, (gridIval G cut cell k).ρ = ∑ c ∈ B, G.invDensity c := by
    refine Finset.sum_bij (fun k _ => cell k) (fun k hk => ?_) (fun a ha b hb hab => ?_)
      (fun c hc => ?_) (fun k _ => rfl)
    · have hk' := Finset.mem_range.mp hk
      rw [hcellB k hk']
      exact (hpick _).1
    · have ha' := Finset.mem_range.mp ha
      have hb' := Finset.mem_range.mp hb
      rw [hcellB a ha', hcellB b hb'] at hab
      have h1 : f ⟨a, ha'⟩ = f ⟨b, hb'⟩ := by
        rw [← (hpick _).2, ← (hpick _).2, hab]
      have h2 := hfmono.injective h1
      exact Fin.mk.inj_iff.mp h2
    · obtain ⟨k, hk⟩ := hfrange c hc
      refine ⟨k.val, Finset.mem_range.mpr k.isLt, ?_⟩
      rw [hcellB k.val k.isLt]
      apply π.inj
      rw [(hpick _).2]
      exact hk
  rw [hbs, ← hbij]
  exact hmarks

/-- **Statement (3)**, proved from M2 and M4.
Informal: normalise to `total p = 1` (optimisers are unchanged by scaling `p`; both sides scale by `P`).
Then take the joint grid (`jointGrid_exists`). It satisfies precedence and progress (M2a, M2b), its birth sum
is the left side of (3) (M2c), and `birth_lemma` gives `≤ side = 1`. -/
theorem commonMinIneq (N : ℕ) : CommonMinIneq N := by
  intro A B hAB hA hB p u v hp hP hu hv
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (total p)⁻¹ := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    exact inv_pos.mpr hP
  have hqu := optimizer_scale A.rel p u c hcpos hp hu
  have hqv := optimizer_scale B.rel p v c hcpos hp hv
  obtain ⟨q, hq⟩ : ∃ q : Mass N, q = fun i => c * p i := ⟨_, rfl⟩
  rw [← hq] at hqu hqv
  have hq0 : ∀ i, 0 ≤ q i := fun i => by
    rw [hq]
    exact mul_nonneg hcpos.le (hp i)
  have hqtot : total q = 1 := by
    rw [hq]
    unfold total
    rw [← Finset.mul_sum, hc]
    exact inv_mul_cancel₀ hP.ne'
  have hset : Setting A B q u v := ⟨hAB, hA, hB, hq0, hqtot, hqu, hqv⟩
  obtain ⟨J, hJm⟩ := jointGrid_exists A B q u v hset
  have h1 := birth_lemma J.G J.π hJm (JointGrid.precedence hset J) (JointGrid.progress hset J)
  rw [JointGrid.birthSum_eq hset J, J.side_one] at h1
  have hqpos : ∀ i, 0 < q i ↔ 0 < p i := fun i => by
    rw [hq]
    exact mul_pos_iff_of_pos_left hcpos
  have hCM : ∀ i, IsCommonMin A.rel B.rel q i ↔ IsCommonMin A.rel B.rel p i := fun i => by
    unfold IsCommonMin
    simp only [hqpos]
  have hsum : ∑ i ∈ univ.filter (fun i => IsCommonMin A.rel B.rel q i), q i / (u i * v i) =
      c * ∑ i ∈ univ.filter (fun i => IsCommonMin A.rel B.rel p i), p i / (u i * v i) := by
    rw [Finset.filter_congr (fun i _ => hCM i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hq]
    ring
  rw [hsum, hc, inv_mul_le_iff₀ hP, mul_one] at h1
  exact h1

end LohBlueprint

-- ===== M5Layers =====

/-!
# M5. Descending coordinate layers, discrete version (paper §6; no derivatives)

The paper differentiates the optimal values. This blueprint uses a discrete replacement (checked
numerically in exact optimisers on random series-parallel instances, all slacks ≥ 0):
* `E_increment_upper`: the old optimiser is feasible for the new masses (same support), so
  `E(p') − E(p) ≤ −Σ (p'_i − p_i) log d_i(p)` (no calculus).
* `H_increment_lower` (Gibbs): `H(p') − H(p) ≥ Σ (p'_i − p_i) log(P'/p'_i)`.
* `layer_step`: on the geometric points `t_{k+1} = r t_k`, the common-minimum inequality (3) at `t_k` and
  Jensen give `D(t_{k+1}) − D(t_k) ≥ s (t_{k+1} − t_k)(H(θ) − log r)`.
* `layer_endpoint`: `E(t₀) ≤ E(old) − P' log(1 − t₀) − t₀ s log t₀` (mix the old optimiser with `t₀`).
* `layer_increment`: let `K → ∞` (`r = t₀^{−1/K} → 1`), then `t₀ → 0`. These are elementary limits of
  explicit expressions.
The interface `CommonMinIneq N` is a hypothesis here, so this piece can be done in parallel with M2–M4.
-/

open Finset
open scoped Classical

noncomputable section

namespace LohBlueprint

variable {N : ℕ}

/-- **Old optimiser upper bound.** If the support of `p'` is inside the support of `p` and `d` is optimal
for `p`, then `E(p') − E(p) ≤ −Σ (p'_i − p_i) log d_i`.
Informal: `d` is feasible for `p'`, so `E(p') ≤ obj p' d`, and `E(p) = obj p d`. -/
theorem E_increment_upper (R : Fin N → Fin N → Prop) (p p' : Mass N) (_hp : ∀ i, 0 ≤ p i)
    (hp' : ∀ i, 0 ≤ p' i) (hsupp : ∀ i, 0 < p' i → 0 < p i) (d : Fin N → ℝ)
    (hd : IsOptimizer R p d) :
    E R p' - E R p ≤ -∑ i, (p' i - p i) * Real.log (d i) := by
  obtain ⟨hdF, hdE⟩ := hd
  have hdF' : Feasible R p' d := by
    obtain ⟨h0, hpos, hch⟩ := hdF
    unfold Feasible
    exact ⟨h0, fun i hi => hpos i (hsupp i hi), hch⟩
  have h1 := E_le_obj R p' hp' d hdF'
  rw [← hdE]
  unfold obj at h1 ⊢
  have e : ∑ i, -(p' i * Real.log (d i)) - ∑ i, -(p i * Real.log (d i)) =
      -∑ i, (p' i - p i) * Real.log (d i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- **Gibbs step** for the unnormalised entropy: if `supp p ⊆ supp p'` then
`H(p') − H(p) ≥ Σ (p'_i − p_i) log(P'/p'_i)`.
Informal: `H` is concave and 1-homogeneous with gradient `log(P/p_i)`, so `H(p) ≤ ∇H(p')·p`, which is
Gibbs' inequality (relative entropy ≥ 0). -/
theorem H_increment_lower (p p' : Mass N) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, 0 ≤ p' i)
    (hsupp : ∀ i, 0 < p i → 0 < p' i) (hP : 0 < total p') :
    ∑ i ∈ univ.filter (fun i => 0 < p' i), (p' i - p i) * Real.log (total p' / p' i) ≤ H p' - H p := by
  set F := univ.filter (fun i => 0 < p' i)
  have hP0 : 0 ≤ total p := Finset.sum_nonneg fun i _ => hp i
  have hPne := hP.ne'
  have sumF : ∀ f : Fin N → ℝ, (∀ i, f i ≠ 0 → 0 < p' i) → ∑ i ∈ F, f i = ∑ i, f i := fun f hf =>
    Finset.sum_filter_of_ne fun i _ h => hf i h
  have pos_of_ne : ∀ i, p i ≠ 0 → 0 < p' i := fun i h => hsupp i (lt_of_le_of_ne (hp i) (Ne.symm h))
  have hSp : ∑ i ∈ F, p i = total p := sumF p pos_of_ne
  have hSplogp : ∑ i ∈ F, p i * Real.log (p i) = ∑ i, p i * Real.log (p i) :=
    sumF _ fun i h => pos_of_ne i (fun h0 => h (by rw [h0, zero_mul]))
  have hSp' : ∑ i ∈ F, p' i = total p' := sumF p' fun i h => lt_of_le_of_ne (hp' i) (Ne.symm h)
  have hSp'logp' : ∑ i ∈ F, p' i * Real.log (p' i) = ∑ i, p' i * Real.log (p' i) :=
    sumF _ fun i h => lt_of_le_of_ne (hp' i) (fun h0 => h (by rw [← h0, zero_mul]))
  have hH' : H p' = ∑ i ∈ F, p' i * Real.log (total p' / p' i) := by
    have e : ∑ i ∈ F, p' i * Real.log (total p' / p' i) =
        (∑ i ∈ F, p' i) * Real.log (total p') - ∑ i ∈ F, p' i * Real.log (p' i) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i hi => by
        rw [Real.log_div hPne (Finset.mem_filter.mp hi).2.ne']
        ring
    rw [e, hSp', hSp'logp']
    rfl
  have hpt : ∀ i ∈ F, p i * Real.log (total p) - p i * Real.log (p i) + p i - p' i * total p / total p' ≤
      p i * Real.log (total p' / p' i) := by
    intro i hi
    have hp'i : 0 < p' i := (Finset.mem_filter.mp hi).2
    rcases (hp i).eq_or_lt with h0 | hpi
    · have hnn : 0 ≤ p' i * total p / total p' := div_nonneg (mul_nonneg hp'i.le hP0) hP.le
      rw [← h0]
      nlinarith [hnn]
    · have hPpos : 0 < total p :=
        lt_of_lt_of_le hpi (Finset.single_le_sum (f := p) (fun j _ => hp j) (Finset.mem_univ i))
      have hpne := hpi.ne'
      have hp'ne := hp'i.ne'
      have hPpne := hPpos.ne'
      have hx : 0 < p i * total p' / (p' i * total p) := div_pos (mul_pos hpi hP) (mul_pos hp'i hPpos)
      have h1 := Real.one_sub_inv_le_log_of_pos hx
      have e1 : Real.log (p i * total p' / (p' i * total p)) =
          Real.log (total p' / p' i) - Real.log (total p) + Real.log (p i) := by
        rw [Real.log_div (mul_pos hpi hP).ne' (mul_pos hp'i hPpos).ne', Real.log_mul hpne hPne,
          Real.log_mul hp'ne hPpne, Real.log_div hPne hp'ne]
        ring
      have e2 : p i * (1 - (p i * total p' / (p' i * total p))⁻¹) = p i - p' i * total p / total p' := by
        field_simp
      rw [e1] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hpi.le
      rw [e2] at h2
      nlinarith [h2]
  have hsum := Finset.sum_le_sum hpt
  have hdiv : total p' * total p / total p' = total p := by
    field_simp
  have eL : ∑ i ∈ F, (p i * Real.log (total p) - p i * Real.log (p i) + p i - p' i * total p / total p') =
      H p := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hSp,
      hSplogp, ← Finset.sum_div, ← Finset.sum_mul, hSp', hdiv]
    unfold H
    ring
  have hHp : H p ≤ ∑ i ∈ F, p i * Real.log (total p' / p' i) := by
    rw [← eL]
    exact hsum
  have hsplit : ∑ i ∈ F, (p' i - p i) * Real.log (total p' / p' i) =
      ∑ i ∈ F, p' i * Real.log (total p' / p' i) - ∑ i ∈ F, p i * Real.log (total p' / p' i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit, ← hH']
  linarith

/-- The law with the layers above `z` at full mass and layer `z` at `t` times its mass. -/
def layerLaw (S : Seq3 N) (p : Mass N) (z : ℕ) (t : ℝ) : Mass N :=
  fun i => if z < cz (S i) then p i else if cz (S i) = z then t * p i else 0

/-- The masses of layer `z` alone. Note `H (layerMass S p z) = s H(θ)` for the unnormalised `H`. -/
def layerMass (S : Seq3 N) (p : Mass N) (z : ℕ) : Mass N :=
  fun i => if cz (S i) = z then p i else 0

/-- `D(p) = H(p) − E_A(p) − E_B(p)`. -/
def Dfun (S : Seq3 N) (p : Mass N) : ℝ := H p - E (ordA S).rel p - E (ordB S).rel p

/-- **New labels are common minima** (§6). With layers added in descending `z`, a label of the current
layer has no `A`- or `B`-predecessor in the current support.
Informal: if `j ≺_A i` then `j < i` and `x_i ≤ x_j`, so 2-increase forces `y` and `z` to increase from `j` to
`i`. But `z_j ≥ z_i` on the current support. Same for `B`. -/
theorem layer_commonMin (S : Seq3 N) (hS : TwoInc S) (p : Mass N) (_hp : ∀ i, 0 ≤ p i) (z : ℕ) (t : ℝ)
    (ht : 0 < t) (i : Fin N) (hi : cz (S i) = z) (hpi : 0 < p i) :
    IsCommonMin (ordA S).rel (ordB S).rel (layerLaw S p z t) i := by
  have hzj : ∀ j, 0 < layerLaw S p z t j → z ≤ cz (S j) := by
    intro j hj
    unfold layerLaw at hj
    split_ifs at hj with h1 h2
    · omega
    · omega
    · exact absurd hj (lt_irrefl 0)
  unfold IsCommonMin
  refine ⟨?_, fun j hj => ⟨fun hA => ?_, fun hB => ?_⟩⟩
  · unfold layerLaw
    rw [if_neg (show ¬ z < cz (S i) by omega), if_pos hi]
    exact mul_pos ht hpi
  · have hA' : j < i ∧ cx (S i) ≤ cx (S j) := hA
    have hz := hzj j hj
    rcases hS j i hA'.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · have hB' : j < i ∧ cy (S i) ≤ cy (S j) := hB
    have hz := hzj j hj
    rcases hS j i hB'.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- `A` and `B` are disjoint for a 2-increasing list (a pair in both would increase only in `z`). -/
theorem ordAB_disjoint (S : Seq3 N) (hS : TwoInc S) : Disjoint2 (ordA S) (ordB S) := by
  intro i j hAB
  have hA : i < j ∧ cx (S j) ≤ cx (S i) := hAB.1
  have hB : i < j ∧ cy (S j) ≤ cy (S i) := hAB.2
  rcases hS i j hA.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- The complement of `A` is '`i < j` and `x_i < x_j`', which is transitive. Same for `B`. -/
theorem ordA_compl (S : Seq3 N) : HasOrderCompl (ordA S) := by
  intro i j k hij hjk
  have h1 : i < j ∧ ¬ (i < j ∧ cx (S j) ≤ cx (S i)) := hij
  have h2 : j < k ∧ ¬ (j < k ∧ cx (S k) ≤ cx (S j)) := hjk
  have a1 : cx (S i) < cx (S j) := by
    by_contra hc
    exact h1.2 ⟨h1.1, by omega⟩
  have a2 : cx (S j) < cx (S k) := by
    by_contra hc
    exact h2.2 ⟨h2.1, by omega⟩
  show i < k ∧ ¬ (i < k ∧ cx (S k) ≤ cx (S i))
  exact ⟨h1.1.trans h2.1, fun h => by omega⟩
theorem ordB_compl (S : Seq3 N) : HasOrderCompl (ordB S) := by
  intro i j k hij hjk
  have h1 : i < j ∧ ¬ (i < j ∧ cy (S j) ≤ cy (S i)) := hij
  have h2 : j < k ∧ ¬ (j < k ∧ cy (S k) ≤ cy (S j)) := hjk
  have a1 : cy (S i) < cy (S j) := by
    by_contra hc
    exact h1.2 ⟨h1.1, by omega⟩
  have a2 : cy (S j) < cy (S k) := by
    by_contra hc
    exact h2.2 ⟨h2.1, by omega⟩
  show i < k ∧ ¬ (i < k ∧ cy (S k) ≤ cy (S i))
  exact ⟨h1.1.trans h2.1, fun h => by omega⟩

lemma layerLaw_nonneg (S : Seq3 N) (p : Mass N) (hp : ∀ i, 0 ≤ p i) (z : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∀ i, 0 ≤ layerLaw S p z t i := fun i => by
  unfold layerLaw
  split_ifs
  · exact hp i
  · exact mul_nonneg ht (hp i)
  · exact le_refl 0

lemma layerMass_nonneg (S : Seq3 N) (p : Mass N) (hp : ∀ i, 0 ≤ p i) (z : ℕ) :
    ∀ i, 0 ≤ layerMass S p z i := fun i => by
  unfold layerMass
  split_ifs
  · exact hp i
  · exact le_refl 0

lemma layerLaw_diff (S : Seq3 N) (p : Mass N) (z : ℕ) (t t' : ℝ) (i : Fin N) :
    layerLaw S p z t' i - layerLaw S p z t i = (t' - t) * layerMass S p z i := by
  unfold layerLaw layerMass
  by_cases h1 : z < cz (S i)
  · have h2 : ¬ cz (S i) = z := by omega
    simp only [if_pos h1, if_neg h2]
    ring
  · by_cases h2 : cz (S i) = z
    · simp only [if_neg h1, if_pos h2]
      ring
    · simp only [if_neg h1, if_neg h2]
      ring

lemma layerLaw_layer (S : Seq3 N) (p : Mass N) (z : ℕ) (t : ℝ) (i : Fin N) (hi : cz (S i) = z) :
    layerLaw S p z t i = t * layerMass S p z i := by
  unfold layerLaw layerMass
  have h1 : ¬ z < cz (S i) := by omega
  rw [if_neg h1, if_pos hi, if_pos hi]

lemma layerMass_ne (S : Seq3 N) (p : Mass N) (z : ℕ) (i : Fin N) (h : layerMass S p z i ≠ 0) :
    cz (S i) = z ∧ layerMass S p z i = p i := by
  unfold layerMass at h ⊢
  by_cases hi : cz (S i) = z
  · exact ⟨hi, if_pos hi⟩
  · rw [if_neg hi] at h
    exact absurd rfl h

lemma layerLaw_pos_of_pos (S : Seq3 N) (p : Mass N) (z : ℕ) {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 < t')
    (i : Fin N) (h : 0 < layerLaw S p z t i) : 0 < layerLaw S p z t' i := by
  unfold layerLaw at h ⊢
  by_cases h1 : z < cz (S i)
  · rw [if_pos h1] at h ⊢
    exact h
  · by_cases h2 : cz (S i) = z
    · rw [if_neg h1, if_pos h2] at h ⊢
      have hpi : 0 < p i := by
        by_contra hc
        push Not at hc
        nlinarith
      exact mul_pos ht' hpi
    · rw [if_neg h1, if_neg h2] at h
      exact absurd h (lt_irrefl 0)

lemma layerLaw_pos_of_mass (S : Seq3 N) (p : Mass N) (z : ℕ) {t : ℝ} (ht : 0 < t) (i : Fin N)
    (h : 0 < layerMass S p z i) : 0 < layerLaw S p z t i := by
  obtain ⟨hi, -⟩ := layerMass_ne S p z i h.ne'
  rw [layerLaw_layer S p z t i hi]
  exact mul_pos ht h

lemma total_layerLaw (S : Seq3 N) (p : Mass N) (z : ℕ) (t : ℝ) :
    total (layerLaw S p z t) = total (layerLaw S p z 0) + t * total (layerMass S p z) := by
  unfold total
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := layerLaw_diff S p z 0 t i
  rw [sub_zero] at h
  linarith

/-- **Discrete layer step** (replaces the derivative bound of §6).
Informal: add `E_increment_upper` for `A` and `B` at `t` to `H_increment_lower` at `t' = r t`. For layer
labels, `log(P'/(t' s θ_i)) + log(u_i v_i)` with `Σ θ_i/(u_i v_i) ≤ P_t/(t s)` (statement (3) at `t`, via
`layer_commonMin`). Jensen gives `Σ θ log(u v) ≥ log(t s/P_t)`. Use `P_{t'} ≥ P_t` and `t'/t = r`. -/
theorem layer_step (hCM : CommonMinIneq N) (S : Seq3 N) (hS : TwoInc S) (p : Mass N)
    (hp : ∀ i, 0 ≤ p i) (z : ℕ) (hs : 0 < total (layerMass S p z)) (t r : ℝ) (ht : 0 < t) (hr : 1 < r)
    (_htr : r * t ≤ 1) :
    total (layerMass S p z) * (r * t - t) *
      (H (layerMass S p z) / total (layerMass S p z) - Real.log r) ≤
    Dfun S (layerLaw S p z (r * t)) - Dfun S (layerLaw S p z t) := by
  have hrt : 0 < r * t := mul_pos (by linarith) ht
  have hδ : 0 < r * t - t := by nlinarith
  have hsne := hs.ne'
  have hq0 := layerLaw_nonneg S p hp z ht.le
  have hq0' := layerLaw_nonneg S p hp z hrt.le
  have hm0 := layerMass_nonneg S p hp z
  have hP0 : 0 ≤ total (layerLaw S p z 0) :=
    Finset.sum_nonneg fun i _ => layerLaw_nonneg S p hp z (le_refl 0) i
  have hPt := total_layerLaw S p z t
  have hPrt := total_layerLaw S p z (r * t)
  have hPtpos : 0 < total (layerLaw S p z t) := by
    rw [hPt]
    linarith [mul_pos ht hs]
  have hPrtpos : 0 < total (layerLaw S p z (r * t)) := by
    rw [hPrt]
    linarith [mul_pos hrt hs]
  have hPle : total (layerLaw S p z t) ≤ total (layerLaw S p z (r * t)) := by
    rw [hPt, hPrt]
    linarith [mul_pos hδ hs]
  obtain ⟨u, hu⟩ := exists_optimizer (ordA S).rel (layerLaw S p z t) hq0
  obtain ⟨v, hv⟩ := exists_optimizer (ordB S).rel (layerLaw S p z t) hq0
  have hsupp : ∀ i, 0 < layerLaw S p z (r * t) i → 0 < layerLaw S p z t i :=
    fun i h => layerLaw_pos_of_pos S p z hrt.le ht i h
  have hsupp' : ∀ i, 0 < layerLaw S p z t i → 0 < layerLaw S p z (r * t) i :=
    fun i h => layerLaw_pos_of_pos S p z ht.le hrt i h
  have hEA := E_increment_upper (ordA S).rel _ _ hq0 hq0' hsupp u hu
  have hEB := E_increment_upper (ordB S).rel _ _ hq0 hq0' hsupp v hv
  have hH := H_increment_lower _ _ hq0 hq0' hsupp' hPrtpos
  have hCMI := hCM (ordA S) (ordB S) (ordAB_disjoint S hS) (ordA_compl S) (ordB_compl S)
    (layerLaw S p z t) u v hq0 hPtpos hu hv
  obtain ⟨⟨hu0, hupos, -⟩, -⟩ := hu
  obtain ⟨⟨hv0, hvpos, -⟩, -⟩ := hv
  have hpos_m : ∀ i, 0 < layerMass S p z i → 0 < u i ∧ 0 < v i := fun i h =>
    ⟨hupos i (layerLaw_pos_of_mass S p z ht i h), hvpos i (layerLaw_pos_of_mass S p z ht i h)⟩
  -- the E increments
  have eEA : ∑ i, (layerLaw S p z (r * t) i - layerLaw S p z t i) * Real.log (u i) =
      (r * t - t) * ∑ i, layerMass S p z i * Real.log (u i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [layerLaw_diff]; ring
  have eEB : ∑ i, (layerLaw S p z (r * t) i - layerLaw S p z t i) * Real.log (v i) =
      (r * t - t) * ∑ i, layerMass S p z i * Real.log (v i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [layerLaw_diff]; ring
  rw [eEA] at hEA
  rw [eEB] at hEB
  -- the H increment
  have hside : ∀ i ∈ (univ : Finset (Fin N)),
      (layerLaw S p z (r * t) i - layerLaw S p z t i) *
        Real.log (total (layerLaw S p z (r * t)) / layerLaw S p z (r * t) i) ≠ 0 →
      0 < layerLaw S p z (r * t) i := by
    intro i _ hne
    have h1 : layerLaw S p z (r * t) i - layerLaw S p z t i ≠ 0 := left_ne_zero_of_mul hne
    rw [layerLaw_diff] at h1
    have h2 : layerMass S p z i ≠ 0 := right_ne_zero_of_mul h1
    exact layerLaw_pos_of_mass S p z hrt i (lt_of_le_of_ne (hm0 i) (Ne.symm h2))
  have eH : ∑ i ∈ univ.filter (fun i => 0 < layerLaw S p z (r * t) i),
      (layerLaw S p z (r * t) i - layerLaw S p z t i) *
        Real.log (total (layerLaw S p z (r * t)) / layerLaw S p z (r * t) i) =
      (r * t - t) * ∑ i, layerMass S p z i * (Real.log (total (layerLaw S p z (r * t))) - Real.log r -
        Real.log t - Real.log (layerMass S p z i)) := by
    rw [Finset.sum_filter_of_ne hside, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [layerLaw_diff]
    rcases (hm0 i).eq_or_lt with h0 | hmi
    · rw [← h0]
      ring
    · obtain ⟨hi, -⟩ := layerMass_ne S p z i hmi.ne'
      rw [layerLaw_layer S p z (r * t) i hi, Real.log_div hPrtpos.ne' (mul_pos hrt hmi).ne',
        Real.log_mul hrt.ne' hmi.ne', Real.log_mul (by linarith : r ≠ 0) ht.ne']
      ring
  have eB : ∑ i, layerMass S p z i * (Real.log (total (layerLaw S p z (r * t))) - Real.log r -
        Real.log t - Real.log (layerMass S p z i)) =
      total (layerMass S p z) * Real.log (total (layerLaw S p z (r * t))) -
        total (layerMass S p z) * Real.log r - total (layerMass S p z) * Real.log t -
        ∑ i, layerMass S p z i * Real.log (layerMass S p z i) := by
    unfold total
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [eH, eB] at hH
  -- Gibbs against the common-minimum inequality
  obtain ⟨c, hc⟩ : ∃ c, c = t * total (layerMass S p z) / total (layerLaw S p z t) := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    exact div_pos (mul_pos ht hs) hPtpos
  have hG : ∀ i, layerMass S p z i - c * (layerMass S p z i / (u i * v i)) ≤
      layerMass S p z i * Real.log (u i) + layerMass S p z i * Real.log (v i) -
        layerMass S p z i * Real.log c := by
    intro i
    rcases (hm0 i).eq_or_lt with h0 | hmi
    · rw [← h0]
      simp
    · obtain ⟨hui, hvi⟩ := hpos_m i hmi
      have hx : 0 < u i * v i / c := div_pos (mul_pos hui hvi) hcpos
      have h1 := Real.one_sub_inv_le_log_of_pos hx
      rw [inv_div, Real.log_div (mul_pos hui hvi).ne' hcpos.ne', Real.log_mul hui.ne' hvi.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hmi.le
      have e : layerMass S p z i * (1 - c / (u i * v i)) =
          layerMass S p z i - c * (layerMass S p z i / (u i * v i)) := by ring
      rw [e] at h2
      linarith
  have hGs := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin N))) => hG i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hGs
  have hsumm : ∑ i, layerMass S p z i = total (layerMass S p z) := rfl
  rw [hsumm] at hGs
  have hCM2 : t * ∑ i, layerMass S p z i / (u i * v i) ≤ total (layerLaw S p z t) := by
    refine le_trans ?_ hCMI
    rw [Finset.mul_sum]
    have hside2 : ∀ i ∈ (univ : Finset (Fin N)), t * (layerMass S p z i / (u i * v i)) ≠ 0 →
        IsCommonMin (ordA S).rel (ordB S).rel (layerLaw S p z t) i := by
      intro i _ hne
      have h2 : layerMass S p z i ≠ 0 := by
        intro h0
        apply hne
        rw [h0]
        simp
      obtain ⟨hi, hmp⟩ := layerMass_ne S p z i h2
      have hpi : 0 < p i := by
        rw [← hmp]
        exact lt_of_le_of_ne (hm0 i) (Ne.symm h2)
      exact layer_commonMin S hS p hp z t ht i hi hpi
    rw [← Finset.sum_filter_of_ne hside2]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases (hm0 i).eq_or_lt with h0 | hmi
    · rw [← h0, zero_div, mul_zero]
      exact div_nonneg (hq0 i) (mul_nonneg (hu0 i) (hv0 i))
    · obtain ⟨hi, -⟩ := layerMass_ne S p z i hmi.ne'
      rw [layerLaw_layer S p z t i hi]
      exact le_of_eq (mul_div_assoc _ _ _).symm
  have hcA : c * ∑ i, layerMass S p z i / (u i * v i) ≤ total (layerMass S p z) := by
    rw [hc, div_mul_eq_mul_div, div_le_iff₀ hPtpos]
    linarith [mul_le_mul_of_nonneg_left hCM2 hs.le]
  have hlogc : Real.log t + Real.log (total (layerMass S p z)) -
      Real.log (total (layerLaw S p z (r * t))) ≤ Real.log c := by
    rw [hc, Real.log_div (mul_pos ht hs).ne' hPtpos.ne', Real.log_mul ht.ne' hs.ne']
    have := Real.log_le_log hPtpos hPle
    linarith
  have h3 := mul_le_mul_of_nonneg_left hlogc hs.le
  have hHm : H (layerMass S p z) = total (layerMass S p z) * Real.log (total (layerMass S p z)) -
      ∑ i, layerMass S p z i * Real.log (layerMass S p z i) := rfl
  have key0 : H (layerMass S p z) - total (layerMass S p z) * Real.log r ≤
      total (layerMass S p z) * Real.log (total (layerLaw S p z (r * t))) -
        total (layerMass S p z) * Real.log r - total (layerMass S p z) * Real.log t -
        ∑ i, layerMass S p z i * Real.log (layerMass S p z i) +
      ∑ i, layerMass S p z i * Real.log (u i) + ∑ i, layerMass S p z i * Real.log (v i) := by
    rw [hHm]
    linarith [hGs, hcA, h3]
  have key := mul_le_mul_of_nonneg_left key0 hδ.le
  have hw : total (layerMass S p z) * (H (layerMass S p z) / total (layerMass S p z)) =
      H (layerMass S p z) := by
    field_simp
  have eL : total (layerMass S p z) * (r * t - t) *
      (H (layerMass S p z) / total (layerMass S p z) - Real.log r) =
      (r * t - t) * (H (layerMass S p z) - total (layerMass S p z) * Real.log r) := by
    linear_combination (r * t - t) * hw
  unfold Dfun
  rw [eL]
  linarith [key, hEA, hEB, hH]

/-- **Endpoint bound** (§6, 'continuity at t = 0', made explicit).
Informal: give the new labels duration `t₀` and scale the old optimiser by `1 − t₀`. This is feasible,
since a chain contains at most one new label and it is minimal, and its objective is the right side. -/
theorem layer_endpoint (R : FwdOrder N) (S : Seq3 N) (hS : TwoInc S)
    (hR : R = ordA S ∨ R = ordB S) (p : Mass N) (hp : ∀ i, 0 ≤ p i) (z : ℕ) (t₀ : ℝ)
    (ht : 0 < t₀) (ht1 : t₀ < 1) :
    E R.rel (layerLaw S p z t₀) ≤ E R.rel (layerLaw S p z 0)
      - total (layerLaw S p z 0) * Real.log (1 - t₀)
      - t₀ * total (layerMass S p z) * Real.log t₀ := by
  have hq0 : ∀ i, 0 ≤ layerLaw S p z 0 i := fun i => by
    unfold layerLaw
    split_ifs
    · exact hp i
    · simp
    · exact le_refl 0
  have hq : ∀ i, 0 ≤ layerLaw S p z t₀ i := fun i => by
    unfold layerLaw
    split_ifs
    · exact hp i
    · exact mul_nonneg ht.le (hp i)
    · exact le_refl 0
  obtain ⟨d0, ⟨h0, hpos0, hch0⟩, hE⟩ := exists_optimizer R.rel (layerLaw S p z 0) hq0
  have ht1' : 0 < 1 - t₀ := by linarith
  set d : Fin N → ℝ := fun i => if z < cz (S i) then (1 - t₀) * d0 i else if cz (S i) = z then t₀ else 0
    with hd_def
  -- the new labels of a chain: at most one
  have hnew1 : ∀ s, IsQChain R.rel s → (s.filter (fun i => cz (S i) = z)).card ≤ 1 := by
    intro s hs
    rw [Finset.card_le_one]
    intro a ha b hb
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hr := hs a ha'.1 b hb'.1 h
      rcases hR with rfl | rfl
      · have hr' : a < b ∧ cx (S b) ≤ cx (S a) := hr
        rcases hS a b h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      · have hr' : a < b ∧ cy (S b) ≤ cy (S a) := hr
        rcases hS a b h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · have hr := hs b hb'.1 a ha'.1 h
      rcases hR with rfl | rfl
      · have hr' : b < a ∧ cx (S a) ≤ cx (S b) := hr
        rcases hS b a h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      · have hr' : b < a ∧ cy (S a) ≤ cy (S b) := hr
        rcases hS b a h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hfeas : Feasible R.rel (layerLaw S p z t₀) d := by
    unfold Feasible
    refine ⟨fun i => ?_, fun i hi => ?_, fun s hs => ?_⟩
    · rw [hd_def]
      dsimp only
      split_ifs
      · exact mul_nonneg ht1'.le (h0 i)
      · exact ht.le
      · exact le_refl 0
    · rw [hd_def]
      dsimp only
      unfold layerLaw at hi
      split_ifs at hi ⊢ with h1 h2
      · exact mul_pos ht1' (hpos0 i (by unfold layerLaw; rw [if_pos h1]; exact hi))
      · exact ht
      · exact absurd hi (lt_irrefl 0)
    · have hdecomp : ∀ i, d i = (1 - t₀) * (if z < cz (S i) then d0 i else 0) +
          t₀ * (if cz (S i) = z then 1 else 0) := by
        intro i
        rw [hd_def]
        dsimp only
        by_cases h1 : z < cz (S i)
        · have h2 : ¬ cz (S i) = z := by omega
          rw [if_pos h1, if_pos h1, if_neg h2]
          ring
        · by_cases h2 : cz (S i) = z
          · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]
            ring
          · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
            ring
      rw [Finset.sum_congr rfl (fun i _ => hdecomp i), Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
      have hold : ∑ i ∈ s, (if z < cz (S i) then d0 i else 0) ≤ 1 := by
        rw [← Finset.sum_filter]
        exact hch0 _ (by
          intro i hi j hj hij
          exact hs i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij)
      have hnew : ∑ i ∈ s, (if cz (S i) = z then (1 : ℝ) else 0) ≤ 1 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast hnew1 s hs
      have hX0 : 0 ≤ ∑ i ∈ s, (if z < cz (S i) then d0 i else 0) :=
        Finset.sum_nonneg fun i _ => by
          split_ifs
          · exact h0 i
          · exact le_refl 0
      have hY0 : 0 ≤ ∑ i ∈ s, (if cz (S i) = z then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun i _ => by
          split_ifs
          · exact zero_le_one
          · exact le_refl 0
      nlinarith [hold, hnew, ht, ht1', hX0, hY0]
  have key : ∀ i, -(layerLaw S p z t₀ i * Real.log (d i)) =
      -(layerLaw S p z 0 i * Real.log (d0 i)) - layerLaw S p z 0 i * Real.log (1 - t₀) -
        t₀ * (layerMass S p z i * Real.log t₀) := by
    intro i
    rw [hd_def]
    dsimp only
    unfold layerLaw layerMass
    by_cases h1 : z < cz (S i)
    · have h2 : ¬ cz (S i) = z := by omega
      simp only [if_pos h1, if_neg h2]
      rcases (hp i).eq_or_lt with h0' | hpi
      · rw [← h0']
        ring
      · have hd := hpos0 i (by unfold layerLaw; rw [if_pos h1]; exact hpi)
        rw [Real.log_mul ht1'.ne' hd.ne']
        ring
    · by_cases h2 : cz (S i) = z
      · simp only [if_neg h1, if_pos h2]
        ring
      · simp only [if_neg h1, if_neg h2]
        ring
  have hobj : obj (layerLaw S p z t₀) d = obj (layerLaw S p z 0) d0 -
      (∑ i, layerLaw S p z 0 i) * Real.log (1 - t₀) - t₀ * ((∑ i, layerMass S p z i) * Real.log t₀) := by
    unfold obj
    rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  calc E R.rel (layerLaw S p z t₀) ≤ obj (layerLaw S p z t₀) d := E_le_obj _ _ hq d hfeas
    _ = obj (layerLaw S p z 0) d0 - (∑ i, layerLaw S p z 0 i) * Real.log (1 - t₀) -
        t₀ * ((∑ i, layerMass S p z i) * Real.log t₀) := hobj
    _ = E R.rel (layerLaw S p z 0) - total (layerLaw S p z 0) * Real.log (1 - t₀) -
        t₀ * total (layerMass S p z) * Real.log t₀ := by
      rw [hE]
      unfold total
      ring

/-- **Layer increment**: `D(full layer) ≥ D(old) + s H(θ)` (with unnormalised `H`, `s H(θ) = H(layerMass)`).
Informal: sum `layer_step` over `t_k = r^{k−K}` for `k < K`: `D(1) − D(t₀) ≥ s(1 − t₀)(H(θ) − log r)`.
Let `K → ∞` with `t₀` fixed (`log r = −log t₀ / K → 0`). Then use `layer_endpoint` for `A` and `B` and
continuity of `H` at `t₀ → 0`. -/
theorem layer_increment (hCM : CommonMinIneq N) (S : Seq3 N) (hS : TwoInc S) (p : Mass N)
    (hp : ∀ i, 0 ≤ p i) (z : ℕ) :
    Dfun S (layerLaw S p z 0) + H (layerMass S p z) ≤ Dfun S (layerLaw S p z 1) := by
  have hm0 := layerMass_nonneg S p hp z
  rcases (Finset.sum_nonneg fun i (_ : i ∈ (univ : Finset (Fin N))) => hm0 i).eq_or_lt with hs0 | hs
  · -- empty layer: nothing changes
    have hz : ∀ i, layerMass S p z i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hm0 j)).mp hs0.symm i (Finset.mem_univ i)
    have heq : layerLaw S p z 1 = layerLaw S p z 0 := by
      funext i
      have h := layerLaw_diff S p z 0 1 i
      rw [hz i, mul_zero] at h
      linarith
    have hH0 : H (layerMass S p z) = 0 := by
      unfold H total
      simp [hz]
    rw [heq, hH0, add_zero]
  have hs' : 0 < total (layerMass S p z) := hs
  have hsne := hs'.ne'
  have hP0 : 0 ≤ total (layerLaw S p z 0) :=
    Finset.sum_nonneg fun i _ => layerLaw_nonneg S p hp z (le_refl 0) i
  have hwm : total (layerMass S p z) * (H (layerMass S p z) / total (layerMass S p z)) =
      H (layerMass S p z) := by
    field_simp
  apply le_of_forall_pos_le_add
  intro ε hε
  -- constants
  obtain ⟨C, hC⟩ : ∃ C, C = 4 * total (layerLaw S p z 0) + 4 * total (layerMass S p z) +
      |H (layerMass S p z)| + 1 := ⟨_, rfl⟩
  have hCpos : 0 < C := by
    rw [hC]
    linarith [abs_nonneg (H (layerMass S p z))]
  -- the ratio r with s log r = ε/2
  obtain ⟨r, hr⟩ : ∃ r, r = Real.exp (ε / (2 * total (layerMass S p z))) := ⟨_, rfl⟩
  have hx : 0 < ε / (2 * total (layerMass S p z)) := div_pos hε (by linarith)
  have hr1 : 1 < r := by
    rw [hr]
    linarith [Real.add_one_lt_exp hx.ne']
  have hlogr : total (layerMass S p z) * Real.log r = ε / 2 := by
    rw [hr, Real.log_exp, mul_div_assoc', mul_comm (total (layerMass S p z)) ε,
      mul_div_mul_right _ _ hsne]
  -- the start t₀ = r^(-K), small
  obtain ⟨η, hη⟩ : ∃ η, η = min (1 / 2) ((ε / (2 * C)) ^ 2) := ⟨_, rfl⟩
  have hεC : 0 < ε / (2 * C) := div_pos hε (by linarith)
  have hηpos : 0 < η := by
    rw [hη]
    exact lt_min (by norm_num) (pow_pos hεC 2)
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt η⁻¹ hr1
  have hrK : 0 < r ^ K := pow_pos (by linarith) K
  obtain ⟨t0, ht0⟩ : ∃ t0, t0 = 1 / r ^ K := ⟨_, rfl⟩
  have ht0pos : 0 < t0 := by
    rw [ht0]
    exact div_pos one_pos hrK
  have ht0rK : t0 * r ^ K = 1 := by
    rw [ht0]
    exact one_div_mul_cancel hrK.ne'
  have ht0η : t0 < η := by
    have h1 : η * η⁻¹ < η * r ^ K := mul_lt_mul_of_pos_left hK hηpos
    rw [mul_inv_cancel₀ hηpos.ne'] at h1
    rw [ht0, div_lt_iff₀ hrK]
    linarith
  have ht0half : t0 ≤ 1 / 2 := le_of_lt (lt_of_lt_of_le ht0η (by rw [hη]; exact min_le_left _ _))
  have ht0sq : t0 ≤ (ε / (2 * C)) ^ 2 :=
    le_of_lt (lt_of_lt_of_le ht0η (by rw [hη]; exact min_le_right _ _))
  -- (A) telescoping the discrete step from t₀ to 1
  have hstep : ∀ k, k < K →
      (t0 * r ^ (k + 1) - t0 * r ^ k) * (H (layerMass S p z) - total (layerMass S p z) * Real.log r) ≤
        Dfun S (layerLaw S p z (t0 * r ^ (k + 1))) - Dfun S (layerLaw S p z (t0 * r ^ k)) := by
    intro k hk
    have htk : 0 < t0 * r ^ k := mul_pos ht0pos (pow_pos (by linarith) k)
    have hpow : r ^ (k + 1) ≤ r ^ K := pow_le_pow_right₀ hr1.le (Nat.succ_le_of_lt hk)
    have hle : r * (t0 * r ^ k) ≤ 1 :=
      calc r * (t0 * r ^ k) = t0 * r ^ (k + 1) := by ring
        _ ≤ t0 * r ^ K := mul_le_mul_of_nonneg_left hpow ht0pos.le
        _ = 1 := ht0rK
    have h := layer_step hCM S hS p hp z hs' (t0 * r ^ k) r htk hr1 hle
    have e1 : r * (t0 * r ^ k) = t0 * r ^ (k + 1) := by ring
    rw [e1] at h
    have e2 : total (layerMass S p z) * (t0 * r ^ (k + 1) - t0 * r ^ k) *
        (H (layerMass S p z) / total (layerMass S p z) - Real.log r) =
        (t0 * r ^ (k + 1) - t0 * r ^ k) *
          (H (layerMass S p z) - total (layerMass S p z) * Real.log r) := by
      linear_combination (t0 * r ^ (k + 1) - t0 * r ^ k) * hwm
    linarith
  have htel : ∀ k, k ≤ K →
      (t0 * r ^ k - t0) * (H (layerMass S p z) - total (layerMass S p z) * Real.log r) ≤
        Dfun S (layerLaw S p z (t0 * r ^ k)) - Dfun S (layerLaw S p z t0) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstep k (by omega)
      linarith
  have hA := htel K (le_refl K)
  rw [ht0rK] at hA
  -- (B) from t₀ back to 0: endpoint bounds for E, monotonicity of H
  have ht01 : t0 < 1 := by linarith
  have hEA := layer_endpoint (ordA S) S hS (Or.inl rfl) p hp z t0 ht0pos ht01
  have hEB := layer_endpoint (ordB S) S hS (Or.inr rfl) p hp z t0 ht0pos ht01
  have hq0 := layerLaw_nonneg S p hp z (le_refl (0 : ℝ))
  have hqt := layerLaw_nonneg S p hp z ht0pos.le
  have hPt := total_layerLaw S p z t0
  have hPtpos : 0 < total (layerLaw S p z t0) := by
    rw [hPt]
    linarith [mul_pos ht0pos hs']
  have hHmono : H (layerLaw S p z 0) ≤ H (layerLaw S p z t0) := by
    have h := H_increment_lower _ _ hq0 hqt
      (fun i hi => layerLaw_pos_of_pos S p z (le_refl 0) ht0pos i hi) hPtpos
    have hnn : 0 ≤ ∑ i ∈ univ.filter (fun i => 0 < layerLaw S p z t0 i),
        (layerLaw S p z t0 i - layerLaw S p z 0 i) *
          Real.log (total (layerLaw S p z t0) / layerLaw S p z t0 i) := by
      refine Finset.sum_nonneg fun i hi => ?_
      have hqi := (Finset.mem_filter.mp hi).2
      have hd : 0 ≤ layerLaw S p z t0 i - layerLaw S p z 0 i := by
        rw [layerLaw_diff, sub_zero]
        exact mul_nonneg ht0pos.le (hm0 i)
      have hle : layerLaw S p z t0 i ≤ total (layerLaw S p z t0) :=
        Finset.single_le_sum (f := layerLaw S p z t0) (fun j _ => hqt j) (Finset.mem_univ i)
      exact mul_nonneg hd (Real.log_nonneg ((one_le_div hqi).mpr hle))
    linarith
  -- (C) the two elementary limits, as explicit bounds
  have hlog1 : -2 * t0 ≤ Real.log (1 - t0) := by
    have hpos : 0 < 1 - t0 := by linarith
    have h1 := Real.one_sub_inv_le_log_of_pos hpos
    have h2 : (1 - t0)⁻¹ ≤ 1 + 2 * t0 := by
      rw [inv_eq_one_div, div_le_iff₀ hpos]
      nlinarith [mul_nonneg ht0pos.le (by linarith : (0 : ℝ) ≤ 1 - 2 * t0)]
    linarith
  have hsq : 0 < Real.sqrt t0 := Real.sqrt_pos.mpr ht0pos
  have hss : Real.sqrt t0 * Real.sqrt t0 = t0 := Real.mul_self_sqrt ht0pos.le
  have hlogt : -2 * Real.sqrt t0 ≤ t0 * Real.log t0 := by
    have h1 := Real.one_sub_inv_le_log_of_pos hsq
    rw [Real.log_sqrt ht0pos.le] at h1
    have h3 : t0 * (Real.sqrt t0)⁻¹ = Real.sqrt t0 := by
      rw [mul_inv_eq_iff_eq_mul₀ hsq.ne']
      exact hss.symm
    have h4 := mul_le_mul_of_nonneg_left h1 ht0pos.le
    linarith [h3, h4]
  have hsq1 : Real.sqrt t0 ≤ 1 := by
    have h := Real.sqrt_le_sqrt (by linarith : t0 ≤ 1)
    rwa [Real.sqrt_one] at h
  have ht0le : t0 ≤ Real.sqrt t0 := by nlinarith [hss, hsq1, hsq]
  have hsqε : Real.sqrt t0 ≤ ε / (2 * C) := by
    have h := Real.sqrt_le_sqrt ht0sq
    rwa [Real.sqrt_sq hεC.le] at h
  have hCsq : C * Real.sqrt t0 ≤ ε / 2 := by
    have h := mul_le_mul_of_nonneg_left hsqε hCpos.le
    have e : C * (ε / (2 * C)) = ε / 2 := by
      rw [mul_div_assoc', mul_comm C ε, mul_div_mul_right _ _ hCpos.ne']
    linarith
  have hCexp : C * Real.sqrt t0 = 4 * total (layerLaw S p z 0) * Real.sqrt t0 +
      4 * total (layerMass S p z) * Real.sqrt t0 + |H (layerMass S p z)| * Real.sqrt t0 +
      Real.sqrt t0 := by
    rw [hC]
    ring
  -- (D) collect
  have b1 := mul_le_mul_of_nonneg_left hlog1 hP0
  have b2 := mul_le_mul_of_nonneg_left hlogt hs'.le
  have b3 := mul_le_mul_of_nonneg_left (le_abs_self (H (layerMass S p z))) ht0pos.le
  have b4 := mul_le_mul_of_nonneg_left ht0le hP0
  have b5 := mul_le_mul_of_nonneg_left ht0le (abs_nonneg (H (layerMass S p z)))
  have b6 : 0 ≤ t0 * (total (layerMass S p z) * Real.log r) := by
    rw [hlogr]
    positivity
  unfold Dfun at hA ⊢
  linarith [hA, hEA, hEB, hHmono, b1, b2, b3, b4, b5, b6, hCsq, hCexp, hlogr]

/-- **Equation (EAEB)**: `E_A(p) + E_B(p) ≤ H(Z)`.
Informal: sum `layer_increment` over the `z`-values in descending order. `D(0) = 0`, and the
layer-mass entropies sum to `H(p) − H(Z)` (chain rule for the unnormalised `H`). So `D(p) ≥ H(p) − H(Z)`. -/
theorem layers_total (hCM : CommonMinIneq N) (S : Seq3 N) (hS : TwoInc S) (p : Mass N)
    (hp : ∀ i, 0 ≤ p i) (h1 : total p = 1) :
    E (ordA S).rel p + E (ordB S).rel p ≤ margH p (fun i => cz (S i)) := by
  -- a bound above every z-value
  obtain ⟨B, hB⟩ : ∃ B, B = (univ : Finset (Fin N)).sup (fun i => cz (S i)) + 1 := ⟨_, rfl⟩
  have hzB : ∀ i, cz (S i) < B := fun i => by
    rw [hB]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun i => cz (S i)) (Finset.mem_univ i))
  -- the zero law has D = 0
  have hE0 : ∀ R : Fin N → Fin N → Prop, E R (fun _ => 0) = 0 := fun R => by
    obtain ⟨d, hd⟩ := feasible_nonempty R (fun _ => (0 : ℝ))
    apply le_antisymm
    · have h := E_le_obj R (fun _ => (0 : ℝ)) (fun _ => le_refl 0) d hd
      have h0 : obj (fun _ => (0 : ℝ)) d = 0 := by
        unfold obj
        simp
      linarith
    · unfold E
      apply le_csInf ⟨obj (fun _ => (0 : ℝ)) d, Set.mem_image_of_mem _ hd⟩
      rintro _ ⟨d', hd', rfl⟩
      exact obj_nonneg R _ (fun _ => le_refl 0) d' hd'
  have hD0 : Dfun S (fun _ => (0 : ℝ)) = 0 := by
    unfold Dfun H total
    simp [hE0]
  -- the step between consecutive cut levels
  have hshift : ∀ z, layerLaw S p z 0 = layerLaw S p (z + 1) 1 := fun z => by
    funext i
    unfold layerLaw
    by_cases h1 : z + 1 < cz (S i)
    · have h2 : z < cz (S i) := by omega
      rw [if_pos h1, if_pos h2]
    · by_cases h2 : cz (S i) = z + 1
      · have h3 : z < cz (S i) := by omega
        rw [if_neg h1, if_pos h2, if_pos h3, one_mul]
      · rw [if_neg h1, if_neg h2]
        by_cases h3 : z < cz (S i)
        · omega
        · rw [if_neg h3]
          split_ifs <;> simp
  have htop : layerLaw S p B 1 = fun _ => 0 := by
    funext i
    unfold layerLaw
    have h1 : ¬ B < cz (S i) := by have := hzB i; omega
    have h2 : ¬ cz (S i) = B := by have := hzB i; omega
    rw [if_neg h1, if_neg h2]
  have hbot : layerLaw S p 0 1 = p := by
    funext i
    unfold layerLaw
    by_cases h1 : 0 < cz (S i)
    · rw [if_pos h1]
    · have h2 : cz (S i) = 0 := by omega
      rw [if_neg h1, if_pos h2, one_mul]
  -- downward induction over the cut level
  have hind : ∀ n z, z + n = B →
      ∑ w ∈ Finset.Ico z B, H (layerMass S p w) ≤ Dfun S (layerLaw S p z 1) := by
    intro n
    induction n with
    | zero =>
      intro z hz
      rw [Nat.add_zero] at hz
      subst hz
      rw [Finset.Ico_self, Finset.sum_empty, htop, hD0]
    | succ n ih =>
      intro z hz
      have hlt : z < B := by omega
      have h2 := ih (z + 1) (by omega)
      have h3 := layer_increment hCM S hS p hp z
      rw [hshift] at h3
      rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
      linarith
  have hall := hind B 0 (by omega)
  rw [hbot] at hall
  -- chain rule: the layer entropies add up to H(p) − H(Z)
  have hmlog : ∀ w i, layerMass S p w i * Real.log (layerMass S p w i) =
      if cz (S i) = w then p i * Real.log (p i) else 0 := fun w i => by
    unfold layerMass
    split_ifs <;> simp
  have hsumlog : ∑ w ∈ Finset.range B, ∑ i, layerMass S p w i * Real.log (layerMass S p w i) =
      ∑ i, p i * Real.log (p i) := by
    simp only [hmlog]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq]
    rw [if_pos (Finset.mem_range.mpr (hzB i))]
  have hsw : ∀ w, total (layerMass S p w) = ∑ i ∈ univ.filter (fun i => cz (S i) = w), p i := fun w => by
    unfold total layerMass
    rw [Finset.sum_filter]
  have hsumS : ∑ w ∈ Finset.range B, total (layerMass S p w) * Real.log (total (layerMass S p w)) =
      -margH p (fun i => cz (S i)) := by
    unfold margH
    rw [neg_neg]
    simp only [hsw]
    symm
    apply Finset.sum_subset
    · intro w hw
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_range.mpr (hzB i)
    · intro w _ hw
      have h0 : ∑ i ∈ univ.filter (fun i => cz (S i) = w), p i = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩) hw
      rw [h0]
      simp
  have hHsum : ∑ w ∈ Finset.range B, H (layerMass S p w) =
      -margH p (fun i => cz (S i)) - ∑ i, p i * Real.log (p i) := by
    unfold H
    rw [Finset.sum_sub_distrib, hsumS, hsumlog]
  have hHp : H p = -∑ i, p i * Real.log (p i) := by
    unfold H
    rw [h1, Real.log_one, mul_zero, zero_sub]
  rw [← Finset.range_eq_Ico, hHsum] at hall
  unfold Dfun at hall
  linarith

end LohBlueprint

-- ===== M6Main =====

/-!
# M6. Final assembly (paper §6, proof of Theorem 1)

* A conditional version takes CKLMS (equation (2)) as a named hypothesis, so the chain M2–M6 can be
  checked before M1 is finished.
* The unconditional version uses `cklms` (M1) and `commonMinIneq` (M2–M4).
The public target `Arxiv.«1609.08688».maximalLength_le_strong` (formal-conjectures) follows from
`cube_bound` with the wrapper pattern of the author's kernel-checked registry bridge (csSup_le,
Nat.le_floor, empty list). That wrapper is not included here, to keep this folder self-contained.
-/

open Finset
open scoped Classical

noncomputable section

namespace LohBlueprint

variable {N : ℕ}

-- `ordAB_disjoint`, `ordA_compl` and `ordB_compl` now live in M5Layers (used by `layer_step`).

/-- `E_{Ā}(p) ≤ H(X)`: durations `Pr(X = x_i)` are `Ā`-feasible (an `Ā`-chain has distinct `x` values). -/
theorem E_complA_le (S : Seq3 N) (p : Mass N) (hp : ∀ i, 0 ≤ p i) (h1 : total p = 1) :
    E (compl (ordA S).rel) p ≤ margH p (fun i => cx (S i)) := by
  set m : ℕ → ℝ := fun v => ∑ j ∈ univ.filter (fun j => cx (S j) = v), p j
  have hm0 : ∀ v, 0 ≤ m v := fun v => Finset.sum_nonneg fun j _ => hp j
  have hmi : ∀ i, p i ≤ m (cx (S i)) := fun i =>
    Finset.single_le_sum (f := p) (fun j _ => hp j) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)
  have hfeas : Feasible (compl (ordA S).rel) p (fun i => m (cx (S i))) := by
    unfold Feasible
    refine ⟨fun i => hm0 _, fun i hi => lt_of_lt_of_le hi (hmi i), fun s hs => ?_⟩
    have hinj : Set.InjOn (fun i => cx (S i)) s := by
      intro a ha b hb hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have h' : a < b ∧ ¬ (a < b ∧ cx (S b) ≤ cx (S a)) := hs a ha b hb h
        exact h'.2 ⟨h, le_of_eq hab.symm⟩
      · have h' : b < a ∧ ¬ (b < a ∧ cx (S a) ≤ cx (S b)) := hs b hb a ha h
        exact h'.2 ⟨h, le_of_eq hab⟩
    calc ∑ i ∈ s, m (cx (S i)) = ∑ v ∈ s.image (fun i => cx (S i)), m v := (Finset.sum_image hinj).symm
      _ ≤ ∑ v ∈ univ.image (fun i => cx (S i)), m v :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_image (Finset.subset_univ s))
            (fun v _ _ => hm0 v)
      _ = total p := Finset.sum_fiberwise_of_maps_to
            (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i)) p
      _ = 1 := h1
  have key : ∑ i, p i * Real.log (m (cx (S i))) =
      ∑ v ∈ univ.image (fun i => cx (S i)), m v * Real.log (m v) := by
    calc ∑ i, p i * Real.log (m (cx (S i)))
        = ∑ v ∈ univ.image (fun i => cx (S i)),
            ∑ i ∈ univ.filter (fun i => cx (S i) = v), p i * Real.log (m (cx (S i))) :=
          (Finset.sum_fiberwise_of_maps_to
            (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i)) _).symm
      _ = ∑ v ∈ univ.image (fun i => cx (S i)),
            ∑ i ∈ univ.filter (fun i => cx (S i) = v), p i * Real.log (m v) :=
          Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i hi => by
            rw [(Finset.mem_filter.mp hi).2]
      _ = ∑ v ∈ univ.image (fun i => cx (S i)), m v * Real.log (m v) :=
          Finset.sum_congr rfl fun v _ => (Finset.sum_mul _ _ _).symm
  have hobj : obj p (fun i => m (cx (S i))) =
      -∑ v ∈ univ.image (fun i => cx (S i)), m v * Real.log (m v) := by
    unfold obj
    rw [Finset.sum_neg_distrib, key]
  calc E _ p ≤ obj p (fun i => m (cx (S i))) := E_le_obj _ p hp _ hfeas
    _ = -∑ v ∈ univ.image (fun i => cx (S i)), m v * Real.log (m v) := hobj
    _ = margH p (fun i => cx (S i)) := rfl
/-- `E_{B̄}(p) ≤ H(Y)`. -/
theorem E_complB_le (S : Seq3 N) (p : Mass N) (hp : ∀ i, 0 ≤ p i) (h1 : total p = 1) :
    E (compl (ordB S).rel) p ≤ margH p (fun i => cy (S i)) := by
  set m : ℕ → ℝ := fun v => ∑ j ∈ univ.filter (fun j => cy (S j) = v), p j
  have hm0 : ∀ v, 0 ≤ m v := fun v => Finset.sum_nonneg fun j _ => hp j
  have hmi : ∀ i, p i ≤ m (cy (S i)) := fun i =>
    Finset.single_le_sum (f := p) (fun j _ => hp j) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)
  have hfeas : Feasible (compl (ordB S).rel) p (fun i => m (cy (S i))) := by
    unfold Feasible
    refine ⟨fun i => hm0 _, fun i hi => lt_of_lt_of_le hi (hmi i), fun s hs => ?_⟩
    have hinj : Set.InjOn (fun i => cy (S i)) s := by
      intro a ha b hb hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have h' : a < b ∧ ¬ (a < b ∧ cy (S b) ≤ cy (S a)) := hs a ha b hb h
        exact h'.2 ⟨h, le_of_eq hab.symm⟩
      · have h' : b < a ∧ ¬ (b < a ∧ cy (S a) ≤ cy (S b)) := hs b hb a ha h
        exact h'.2 ⟨h, le_of_eq hab⟩
    calc ∑ i ∈ s, m (cy (S i)) = ∑ v ∈ s.image (fun i => cy (S i)), m v := (Finset.sum_image hinj).symm
      _ ≤ ∑ v ∈ univ.image (fun i => cy (S i)), m v :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_image (Finset.subset_univ s))
            (fun v _ _ => hm0 v)
      _ = total p := Finset.sum_fiberwise_of_maps_to
            (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i)) p
      _ = 1 := h1
  have key : ∑ i, p i * Real.log (m (cy (S i))) =
      ∑ v ∈ univ.image (fun i => cy (S i)), m v * Real.log (m v) := by
    calc ∑ i, p i * Real.log (m (cy (S i)))
        = ∑ v ∈ univ.image (fun i => cy (S i)),
            ∑ i ∈ univ.filter (fun i => cy (S i) = v), p i * Real.log (m (cy (S i))) :=
          (Finset.sum_fiberwise_of_maps_to
            (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i)) _).symm
      _ = ∑ v ∈ univ.image (fun i => cy (S i)),
            ∑ i ∈ univ.filter (fun i => cy (S i) = v), p i * Real.log (m v) :=
          Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i hi => by
            rw [(Finset.mem_filter.mp hi).2]
      _ = ∑ v ∈ univ.image (fun i => cy (S i)), m v * Real.log (m v) :=
          Finset.sum_congr rfl fun v _ => (Finset.sum_mul _ _ _).symm
  have hobj : obj p (fun i => m (cy (S i))) =
      -∑ v ∈ univ.image (fun i => cy (S i)), m v * Real.log (m v) := by
    unfold obj
    rw [Finset.sum_neg_distrib, key]
  calc E _ p ≤ obj p (fun i => m (cy (S i))) := E_le_obj _ p hp _ hfeas
    _ = -∑ v ∈ univ.image (fun i => cy (S i)), m v * Real.log (m v) := hobj
    _ = margH p (fun i => cy (S i)) := rfl

/-- **Conditional main inequality** (CKLMS and (3) as hypotheses).
Informal: `2H = (E_A + E_Ā) + (E_B + E_B̄) ≤ H(Z) + H(X) + H(Y)` by CKLMS, `layers_total` and `E_compl*_le`. -/
theorem entropy_ineq_of (hC : CKLMS N) (hCM : CommonMinIneq N) (S : Seq3 N) (hS : TwoInc S)
    (p : Mass N) (hp : ∀ i, 0 ≤ p i) (h1 : total p = 1) :
    2 * H p ≤ margH p (fun i => cx (S i)) + margH p (fun i => cy (S i)) + margH p (fun i => cz (S i)) := by
  have hA := hC (ordA S) (ordA_compl S) p hp
  have hB := hC (ordB S) (ordB_compl S) p hp
  have hL := layers_total hCM S hS p hp h1
  have hX := E_complA_le S p hp h1
  have hY := E_complB_le S p hp h1
  linarith

/-- **Theorem 1, entropy form** (unconditional). -/
theorem entropy_ineq (S : Seq3 N) (hS : TwoInc S) (p : Mass N) (hp : ∀ i, 0 ≤ p i)
    (h1 : total p = 1) :
    2 * H p ≤ margH p (fun i => cx (S i)) + margH p (fun i => cy (S i)) + margH p (fun i => cz (S i)) :=
  entropy_ineq_of cklms (commonMinIneq N) S hS p hp h1

/-- `H(X) ≤ log(number of values)` for a probability law. **Proved** in `Q412.lean` (Gibbs, no Jensen). -/
theorem margH_le_log (p : Mass N) (hp : ∀ i, 0 ≤ p i) (h1 : total p = 1) (f : Fin N → ℕ) :
    margH p f ≤ Real.log (nvals f) :=
  margH_le_log_nvals p hp h1 f

/-- **Conditional box bound** (CKLMS and (3) as hypotheses).
Informal: uniform law (`N > 0`), `H = log N`, then `margH_le_log` and exponentiate. -/
theorem box_bound_of (hC : CKLMS N) (hCM : CommonMinIneq N) (S : Seq3 N) (hS : TwoInc S) :
    N ^ 2 ≤ nvals (fun i => cx (S i)) * nvals (fun i => cy (S i)) * nvals (fun i => cz (S i)) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp
  have i0 : Fin N := ⟨0, hN⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set p : Mass N := fun _ => 1 / (N : ℝ) with hp
  have hp0 : ∀ i, 0 ≤ p i := fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
  have htot : total p = 1 := by
    unfold total
    rw [show ∑ i, p i = ∑ _i : Fin N, (1 / (N : ℝ)) from rfl, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hNr.ne']
  have hH : H p = Real.log N := by
    unfold H
    rw [htot, Real.log_one, mul_zero, zero_sub,
      show ∑ i, p i * Real.log (p i) = ∑ _i : Fin N, (1 / (N : ℝ)) * Real.log (1 / N) from rfl,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      mul_one_div_cancel hNr.ne', one_mul, one_div, Real.log_inv, neg_neg]
  have he := entropy_ineq_of hC hCM S hS p hp0 htot
  rw [hH] at he
  have hx := margH_le_log p hp0 htot (fun i => cx (S i))
  have hy := margH_le_log p hp0 htot (fun i => cy (S i))
  have hz := margH_le_log p hp0 htot (fun i => cz (S i))
  have pos : ∀ f : Fin N → ℕ, (0 : ℝ) < nvals f := fun f => by
    have : 0 < nvals f := by
      unfold nvals
      exact Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i0)⟩
    exact_mod_cast this
  have hxr := pos (fun i => cx (S i))
  have hyr := pos (fun i => cy (S i))
  have hzr := pos (fun i => cz (S i))
  have hlog : Real.log ((N : ℝ) ^ 2) ≤ Real.log ((nvals (fun i => cx (S i)) : ℝ) *
      (nvals (fun i => cy (S i)) : ℝ) * (nvals (fun i => cz (S i)) : ℝ)) := by
    rw [Real.log_pow, Real.log_mul (mul_pos hxr hyr).ne' hzr.ne', Real.log_mul hxr.ne' hyr.ne']
    push_cast
    linarith
  have hle := (Real.log_le_log_iff (pow_pos hNr 2) (mul_pos (mul_pos hxr hyr) hzr)).mp hlog
  exact_mod_cast hle

/-- **Theorem 1** (box form, unconditional): `N² ≤ abc`. -/
theorem box_bound (S : Seq3 N) (hS : TwoInc S) :
    N ^ 2 ≤ nvals (fun i => cx (S i)) * nvals (fun i => cy (S i)) * nvals (fun i => cz (S i)) :=
  box_bound_of cklms (commonMinIneq N) S hS

/-- **Cube form**: a 2-increasing list in `[1, n]³` has length at most `n^{3/2}`.
Informal: each coordinate takes at most `n` values, so `N² ≤ n³`. Take square roots. -/
theorem cube_bound (n : ℕ) (S : Seq3 N) (hS : TwoInc S)
    (hbox : ∀ i, cx (S i) ∈ Set.Icc 1 n ∧ cy (S i) ∈ Set.Icc 1 n ∧ cz (S i) ∈ Set.Icc 1 n) :
    (N : ℝ) ≤ Real.sqrt n ^ 3 := by
  have hb := box_bound S hS
  have hv : ∀ f : Fin N → ℕ, (∀ i, f i ∈ Set.Icc 1 n) → nvals f ≤ n := fun f hf =>
    nvals_le f n fun i => Finset.mem_Icc.mpr (Set.mem_Icc.mp (hf i))
  have hx := hv _ fun i => (hbox i).1
  have hy := hv _ fun i => (hbox i).2.1
  have hz := hv _ fun i => (hbox i).2.2
  have hNat : N ^ 2 ≤ n ^ 3 := by
    rw [show n ^ 3 = n * n * n by ring]
    exact le_trans hb (Nat.mul_le_mul (Nat.mul_le_mul hx hy) hz)
  have hR : (N : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by exact_mod_cast hNat
  have hs : (Real.sqrt n ^ 3) ^ 2 = (n : ℝ) ^ 3 := by
    rw [← pow_mul, show (3 : ℕ) * 2 = 2 * 3 from rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hs0 : 0 ≤ Real.sqrt n ^ 3 := by positivity
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith [hR, hs, hs0, hN0]

/-- **TWY Question 4.12, box form** (paper §7, Corollary 7): `Σ_z a_z² ≤ (#x-values)(#y-values)`.
The reduction to `entropy_ineq` is fully proved in `Q412.lean`. -/
theorem q412_box (S : Seq3 N) (hS : TwoInc S) :
    ∑ z ∈ Finset.univ.image (fun i => cz (S i)), layer S z ^ 2 ≤
      nvals (fun i => cx (S i)) * nvals (fun i => cy (S i)) :=
  q412_of_entropy S (fun p hp h1 => entropy_ineq S hS p hp h1)

/-- **TWY Question 4.12** (cube form): `Σ_z a_z² ≤ n²` for a 2-increasing list in `[1,n]³`. -/
theorem q412_cube (n : ℕ) (S : Seq3 N) (hS : TwoInc S)
    (hx : ∀ i, cx (S i) ∈ Finset.Icc 1 n) (hy : ∀ i, cy (S i) ∈ Finset.Icc 1 n) :
    ∑ z ∈ Finset.univ.image (fun i => cz (S i)), layer S z ^ 2 ≤ n ^ 2 :=
  q412_cube_of_entropy n S (fun p hp h1 => entropy_ineq S hS p hp h1) hx hy

/-! ## The only remaining hypothesis: statement (3)
With `cklms` (M1) and the layer argument (M5) proved, the box bound, the cube bound and Q4.12 depend on
the grid/pooling pieces M2–M4 only through `CommonMinIneq N`. -/

/-- **Theorem 1 from statement (3)**: `N² ≤ |X||Y||Z|`, assuming only the common-minimum inequality. -/
theorem box_bound_of_cmi (hCM : CommonMinIneq N) (S : Seq3 N) (hS : TwoInc S) :
    N ^ 2 ≤ nvals (fun i => cx (S i)) * nvals (fun i => cy (S i)) * nvals (fun i => cz (S i)) :=
  box_bound_of cklms hCM S hS

/-- **TWY Question 4.12 from statement (3)** (box form). -/
theorem q412_box_of_cmi (hCM : CommonMinIneq N) (S : Seq3 N) (hS : TwoInc S) :
    ∑ z ∈ Finset.univ.image (fun i => cz (S i)), layer S z ^ 2 ≤
      nvals (fun i => cx (S i)) * nvals (fun i => cy (S i)) :=
  q412_of_entropy S (fun p hp h1 => entropy_ineq_of cklms hCM S hS p hp h1)

end LohBlueprint

/-! ## Bridge to the formal-conjectures statement of Gowers-Long Conjecture 1.8 -/

namespace LohBridge

open Arxiv.«1609.08688»

/-- A list of triples with each coordinate in `[1, n]` that is increasing for `lt₂` has length at most
`sqrt n ^ 3`: it is a 2-increasing list in the sense of the blueprint, so the cube bound applies. -/
theorem length_le_of_isIncreasing₂ (n : ℕ) (s : List (Fin 3 → ℕ))
    (hr : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) (hi : IsIncreasing₂ s) :
    (s.length : ℝ) ≤ Real.sqrt n ^ 3 := by
  let S : LohBlueprint.Seq3 s.length := fun i => ((s[i] : Fin 3 → ℕ) 0, (s[i] : Fin 3 → ℕ) 1, (s[i] : Fin 3 → ℕ) 2)
  have hS : LohBlueprint.TwoInc S := by
    intro i j hij
    have h := List.pairwise_iff_getElem.1 hi i j i.isLt j.isLt hij
    obtain ⟨a, b, hab, ha, hb⟩ := h
    simp only [S, LohBlueprint.cx, LohBlueprint.cy, LohBlueprint.cz]
    fin_cases a <;> fin_cases b <;> simp at hab ha hb ⊢ <;> tauto
  have hbox : ∀ i, LohBlueprint.cx (S i) ∈ Set.Icc 1 n ∧ LohBlueprint.cy (S i) ∈ Set.Icc 1 n ∧
      LohBlueprint.cz (S i) ∈ Set.Icc 1 n := by
    intro i
    have hm : s[i] ∈ s := List.getElem_mem i.isLt
    have h0 := hr _ hm ⟨0, rfl⟩
    have h1 := hr _ hm ⟨1, rfl⟩
    have h2 := hr _ hm ⟨2, rfl⟩
    exact ⟨h0, h1, h2⟩
  exact LohBlueprint.cube_bound n S hS hbox

/-- **Gowers-Long Conjecture 1.8** in the formal-conjectures formulation. -/
theorem maximalLength_le_strong_of_loh (n : ℕ) : maximalLength n ≤ Real.sqrt n ^ 3 := by
  have hnn : 0 ≤ Real.sqrt n ^ 3 := by positivity
  have hset : ∀ m ∈ { List.length s | (s) (_ : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) (_ : IsIncreasing₂ s) },
      m ≤ ⌊Real.sqrt n ^ 3⌋₊ := by
    rintro m ⟨s, hr, hi, rfl⟩
    exact Nat.le_floor (length_le_of_isIncreasing₂ n s hr hi)
  have hne : { List.length s | (s) (_ : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) (_ : IsIncreasing₂ s) }.Nonempty :=
    ⟨0, [], by simp, isIncreasing₂_nil, rfl⟩
  have h1 : maximalLength n ≤ ⌊Real.sqrt n ^ 3⌋₊ := csSup_le hne hset
  exact le_trans (Nat.cast_le.2 h1) (Nat.floor_le hnn)

end LohBridge

theorem OMA.solution : type_of% @Arxiv.«1609.08688».maximalLength_le_strong := by
  intro n
  exact LohBridge.maximalLength_le_strong_of_loh n
