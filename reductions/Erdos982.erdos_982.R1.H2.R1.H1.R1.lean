import OMAReductions.R_Erdos982_erdos_982_R1_H2_R1
import Mathlib

open EuclideanGeometry

/-! Erdős #982, n = 12 (step R1.H2.R1.H1): reduction to 18 Moser support-set cubes, grouped in four hypotheses.

Geometry (all kernel-checked here): Moser's cap lemma (the smallest enclosing circle passes through a set S of 2 or 3
vertices, and along each arc between consecutive points of S the distances from either end increase); a dihedral
relabelling of the polygon (rotation, or reflection of the indices together with the mirror (x, y) -> (x, -y)) moves S
to one of 18 representatives; the comparison table of the relabelled polygon then satisfies the site's `genA 12 5`
plus the Moser cap units of the representative. Each hypothesis says that the corresponding finite clause sets are
refuted (`E982M.CubeRefuted`), which the proof files certify by hint-based unit propagation.
The E982M section is a copy of the site's E982C bridge (reductions/Erdos982.erdos_982.R1.lean), with
`IsCcwConvexPolygon` replaced by its coordinate form `StrictCcwR2`. -/
/-! builder copy of the site's `reductions/Erdos982.erdos_982.R1.lean` lines 11-823 (namespace E982C -> E982M,
`private` dropped, oangle lemmas removed, `IsCcwConvexPolygon` replaced by its coordinate form `StrictCcwR2`). -/


section
/-
Erdős #982, round 2 (geometry): oriented-angle signs as coordinate determinants (from E982B.Geom), and the
algebraic cores of the two lemmas used by the finite check:
  * `side_core`: four vertices in cyclic order and an affine function (here `d2 · u - d2 · w`): the half-plane rule.
  * `acute_of_le_left/right`, `cone_pos`, `quad_not_all_acute`: no four acute angles in a convex polygon.
Stated for `ℝ²`.
-/


open EuclideanGeometry

namespace E982M

/-- The orientation determinant matching `∡ a b c` (see `sign_oangle_eq`). -/
private noncomputable def o3 (a b c : ℝ²) : ℝ := (a 0 - b 0) * (c 1 - b 1) - (a 1 - b 1) * (c 0 - b 0)

/-- builder: the coordinate form of `IsCcwConvexPolygon` (the site's `o3_of_ccw` gives it). -/
private def StrictCcwR2 {n : ℕ} (p : Fin n → ℝ²) : Prop := ∀ ⦃i j k : Fin n⦄, i < j → j < k → 0 < o3 (p i) (p j) (p k)

theorem o3_rotate (a b c : ℝ²) : o3 b c a = o3 a b c := by unfold o3; ring
theorem o3_swap (a b c : ℝ²) : o3 a c b = - o3 a b c := by unfold o3; ring

/-! Squared distances in coordinates. -/

private noncomputable def d2 (a b : ℝ²) : ℝ := (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2

theorem d2_nonneg (a b : ℝ²) : 0 ≤ d2 a b := by unfold d2; positivity

theorem d2_comm (a b : ℝ²) : d2 a b = d2 b a := by unfold d2; ring

theorem d2_self (a : ℝ²) : d2 a a = 0 := by unfold d2; ring

theorem dist_eq_sqrt_d2 (a b : ℝ²) : dist a b = Real.sqrt (d2 a b) := by
  rw [EuclideanSpace.dist_eq]
  simp [d2, Fin.sum_univ_two, Real.dist_eq, sq_abs]

theorem dist_eq_iff_d2 (a b c d : ℝ²) : dist a b = dist c d ↔ d2 a b = d2 c d := by
  rw [dist_eq_sqrt_d2, dist_eq_sqrt_d2]
  exact Real.sqrt_inj (d2_nonneg _ _) (d2_nonneg _ _)

theorem dist_lt_iff_d2 (a b c d : ℝ²) : dist a b < dist c d ↔ d2 a b < d2 c d := by
  rw [dist_eq_sqrt_d2, dist_eq_sqrt_d2]
  exact Real.sqrt_lt_sqrt_iff (d2_nonneg _ _)

theorem d2_pos {a b : ℝ²} (h : a ≠ b) : 0 < d2 a b := by
  rcases (d2_nonneg a b).lt_or_eq with h' | h'
  · exact h'
  · exfalso; apply h
    have h0 : (a 0 - b 0) ^ 2 = 0 := by unfold d2 at h'; nlinarith [sq_nonneg (a 0 - b 0), sq_nonneg (a 1 - b 1)]
    have h1 : (a 1 - b 1) ^ 2 = 0 := by unfold d2 at h'; nlinarith [sq_nonneg (a 0 - b 0), sq_nonneg (a 1 - b 1)]
    ext i
    fin_cases i
    · simpa [sub_eq_zero] using h0
    · simpa [sub_eq_zero] using h1

/-! The half-plane rule. -/

/-- Four points `u, y, z, w` in cyclic order (all four triangle orientations of one strict sign `σ`): if `z` is not
farther from `u` than from `w`, then `y` is strictly nearer to `u` than to `w`. The function
`F p = d2 p u - d2 p w` is affine, and four points satisfy
`o3 u z w * F y = o3 y z w * F u + o3 u y w * F z - o3 u y z * F w`. -/
theorem side_core {u w y z : ℝ²} (huw : u ≠ w) (σ : ℝ)
    (h1 : 0 < σ * o3 u y z) (h2 : 0 < σ * o3 u y w) (h3 : 0 < σ * o3 u z w) (h4 : 0 < σ * o3 y z w)
    (hz : d2 z u ≤ d2 z w) : d2 y u < d2 y w := by
  have hd := d2_pos huw
  have key : o3 u z w * (d2 y u - d2 y w) =
      o3 y z w * (d2 u u - d2 u w) + o3 u y w * (d2 z u - d2 z w) - o3 u y z * (d2 w u - d2 w w) := by
    unfold o3 d2; ring
  rw [d2_self, d2_self, d2_comm w u] at key
  have k2 : (σ * o3 u z w) * (d2 y u - d2 y w) =
      (σ * o3 y z w) * (0 - d2 u w) + (σ * o3 u y w) * (d2 z u - d2 z w) - (σ * o3 u y z) * (d2 u w - 0) := by
    rw [mul_assoc, key]; ring
  have t1 : (σ * o3 y z w) * (0 - d2 u w) < 0 := mul_neg_of_pos_of_neg h4 (by linarith)
  have t2 : (σ * o3 u y w) * (d2 z u - d2 z w) ≤ 0 := by nlinarith
  have t3 : 0 < (σ * o3 u y z) * (d2 u w - 0) := mul_pos h1 (by linarith)
  have t4 : (σ * o3 u z w) * (d2 y u - d2 y w) < 0 := by rw [k2]; linarith
  by_contra hc
  push_neg at hc
  have : 0 ≤ (σ * o3 u z w) * (d2 y u - d2 y w) := mul_nonneg h3.le (by linarith)
  linarith

/-! Acute angles. -/

/-- `dt a b c`: the dot product of `a - b` and `c - b` (positive iff the angle at `b` is acute). -/
private noncomputable def dt (a b c : ℝ²) : ℝ := (a 0 - b 0) * (c 0 - b 0) + (a 1 - b 1) * (c 1 - b 1)

theorem cosine (a b c : ℝ²) : d2 a c = d2 a b + d2 b c - 2 * dt a b c := by unfold d2 dt; ring

theorem acute_of_le_left {a b c : ℝ²} (hbc : b ≠ c) (h : d2 a c ≤ d2 a b) : 0 < dt a b c := by
  have := cosine a b c
  have := d2_pos hbc
  linarith

theorem acute_of_le_right {a b c : ℝ²} (hab : a ≠ b) (h : d2 a c ≤ d2 b c) : 0 < dt a b c := by
  have := cosine a b c
  have := d2_pos hab
  linarith

theorem cone_identity (a v b x : ℝ²) (k : Fin 2) :
    o3 a v b * (x k - v k) = o3 x v b * (a k - v k) + o3 a v x * (b k - v k) := by
  fin_cases k <;> simp [o3] <;> ring

theorem cone_dot_identity (a v b x y : ℝ²) :
    dt x v y * (o3 a v b) ^ 2 = o3 x v b * o3 y v b * d2 a v +
      (o3 x v b * o3 a v y + o3 a v x * o3 y v b) * dt a v b + o3 a v x * o3 a v y * d2 b v := by
  unfold dt o3 d2; ring

theorem cone_coeff_pos {a v b x : ℝ²} (hO : 0 < o3 a v b) (hx : x ≠ v)
    (h1 : 0 ≤ o3 x v b) (h2 : 0 ≤ o3 a v x) : 0 < o3 x v b + o3 a v x := by
  rcases (add_nonneg h1 h2).lt_or_eq with h | h
  · exact h
  · exfalso
    have e1 : o3 x v b = 0 := by linarith
    have e2 : o3 a v x = 0 := by linarith
    apply hx
    ext k
    have := cone_identity a v b x k
    rw [e1, e2] at this
    have h0 : o3 a v b * (x k - v k) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h | h
    · linarith
    · linarith

/-- The cone lemma: if the angle at `v` between `a` and `b` is acute (and `a, v, b` are positively oriented), then
so is the angle at `v` between any two points `x, y ≠ v` of the cone spanned by `a - v` and `b - v`. -/
theorem cone_pos {a v b x y : ℝ²} (hO : 0 < o3 a v b) (hab : 0 < dt a v b) (ha : a ≠ v) (hb : b ≠ v)
    (hx : x ≠ v) (hy : y ≠ v) (hx1 : 0 ≤ o3 x v b) (hx2 : 0 ≤ o3 a v x) (hy1 : 0 ≤ o3 y v b)
    (hy2 : 0 ≤ o3 a v y) : 0 < dt x v y := by
  have hA := d2_pos ha
  have hB := d2_pos hb
  have sx := cone_coeff_pos hO hx hx1 hx2
  have sy := cone_coeff_pos hO hy hy1 hy2
  have hid := cone_dot_identity a v b x y
  set α := o3 x v b
  set β := o3 a v x
  set γ := o3 y v b
  set δ := o3 a v y
  set m := min (min (d2 a v) (dt a v b)) (d2 b v) with hm
  have hm0 : 0 < m := lt_min (lt_min hA hab) hB
  have hmA : m ≤ d2 a v := (min_le_left _ _).trans (min_le_left _ _)
  have hmD : m ≤ dt a v b := (min_le_left _ _).trans (min_le_right _ _)
  have hmB : m ≤ d2 b v := min_le_right _ _
  have p1 : α * γ * m ≤ α * γ * d2 a v := mul_le_mul_of_nonneg_left hmA (mul_nonneg hx1 hy1)
  have p2 : (α * δ + β * γ) * m ≤ (α * δ + β * γ) * dt a v b :=
    mul_le_mul_of_nonneg_left hmD (add_nonneg (mul_nonneg hx1 hy2) (mul_nonneg hx2 hy1))
  have p3 : β * δ * m ≤ β * δ * d2 b v := mul_le_mul_of_nonneg_left hmB (mul_nonneg hx2 hy2)
  have hprod : 0 < (α + β) * (γ + δ) * m := mul_pos (mul_pos sx sy) hm0
  have hsq : 0 < (o3 a v b) ^ 2 := by positivity
  have hpos : 0 < dt x v y * (o3 a v b) ^ 2 := by
    rw [hid]; nlinarith
  by_contra hc
  push_neg at hc
  have : dt x v y * (o3 a v b) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hsq.le
  linarith

theorem quad_identity (A B C D : ℝ²) :
    o3 B C D * dt D A B + o3 A C D * dt A B C + o3 A B D * dt B C D + o3 A B C * dt C D A = 0 := by
  unfold o3 dt; ring

/-- A convex quadrilateral `A B C D` (positively oriented) has no four acute angles. -/
theorem quad_not_all_acute {A B C D : ℝ²} (h1 : 0 < o3 A B C) (h2 : 0 < o3 A B D) (h3 : 0 < o3 A C D)
    (h4 : 0 < o3 B C D) (hA : 0 < dt D A B) (hB : 0 < dt A B C) (hC : 0 < dt B C D) (hD : 0 < dt C D A) :
    False := by
  have := quad_identity A B C D
  have := mul_pos h4 hA
  have := mul_pos h3 hB
  have := mul_pos h2 hC
  have := mul_pos h1 hD
  linarith

end E982M
end

section
/-
Erdős Problem #982, round 2: the finite check for a general number `n` of vertices, as a CNF over structured
atoms, with at most `K` distinct distances at every vertex.

Vertices are `Fin n`, in the cyclic order of the polygon. Atoms:
  `E P Q`  the vertex pairs `P` and `Q` (each stored as (min, max)) have equal length
  `L P Q`  the pair `P` is strictly shorter than the pair `Q`
  `A v`    the interior angle at `v` is acute
Clause families:
  `eqvCls`    equal length is transitive
  `ordCls`    strict order: irreflexive on equal lengths, total, transitive
  `classCls`  at most `K` distinct distances at each vertex (every `K + 1` other vertices contain an equidistant pair)
  `sideCls`   half-plane rule: if `z` is not farther from `u` than from `w`, every vertex strictly inside the boundary
              arc from `u` to `z` that avoids `w` is strictly nearer to `u` than to `w`
  `acuteCls`  the angle at `v` is acute if `|v-1, v+1| <= |v-1, v|` or `<= |v, v+1|`; no four angles are acute
`gen n K` is `genA n K` relabelled to `Nat` by an injective code `enc`.
-/




open Std.Sat Std.Tactic.BVDecide

namespace E982M

private inductive Atom (n : Nat) where
  | E : Fin n × Fin n → Fin n × Fin n → Atom n
  | L : Fin n × Fin n → Fin n × Fin n → Atom n
  | A : Fin n → Atom n
  deriving DecidableEq

section Code

variable {n : Nat}

private def code (P : Fin n × Fin n) : Nat := P.1.val * n + P.2.val

private def enc : Atom n → Nat
  | .E P Q => code P * (n * n) + code Q
  | .L P Q => n * n * (n * n) + (code P * (n * n) + code Q)
  | .A v => 2 * (n * n * (n * n)) + v.val

variable [NeZero n]

theorem n_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)

private def fm (k : Nat) : Fin n := ⟨k % n, Nat.mod_lt _ n_pos⟩

private def decP (k : Nat) : Fin n × Fin n := (fm (k / n), fm k)

private def dec (x : Nat) : Atom n :=
  if x < n * n * (n * n) then .E (decP (x / (n * n))) (decP (x % (n * n)))
  else if x < 2 * (n * n * (n * n)) then
    .L (decP ((x - n * n * (n * n)) / (n * n))) (decP ((x - n * n * (n * n)) % (n * n)))
  else .A (fm (x - 2 * (n * n * (n * n))))

end Code

/-! Index combinatorics on the `n`-cycle. -/

section Comb

variable {n : Nat}

/-- `(a, b, c)` is in strict cyclic (counterclockwise index) order. -/
private def cycB (a b c : Fin n) : Bool :=
  (decide (a.val < b.val) && decide (b.val < c.val)) || (decide (b.val < c.val) && decide (c.val < a.val)) ||
    (decide (c.val < a.val) && decide (a.val < b.val))

/-- `y` lies strictly inside the boundary arc from `u` to `z` that avoids `w`. -/
private def btwB (u y z w : Fin n) : Bool := (cycB u y z && cycB u z w) || (cycB w z y && cycB w y u)

private def cp (u w : Fin n) : Fin n × Fin n := if u < w then (u, w) else (w, u)

/-- the equality atom of two pairs, in a canonical order -/
private def Eq' (P Q : Fin n × Fin n) : Atom n := if code P < code Q then .E P Q else .E Q P

private def pairsOf {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ pairsOf xs

private def subsets {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (subsets k xs).map (x :: ·) ++ subsets (k + 1) xs

private def vs (n : Nat) : List (Fin n) := List.finRange n
private def prs (n : Nat) : List (Fin n × Fin n) := pairsOf (vs n)
private def others (v : Fin n) : List (Fin n) := (vs n).filter (· != v)

end Comb

/-! Clause families. -/

section Clauses

variable (n : Nat)

private def eqvCls : List (CNF.Clause (Atom n)) :=
  (prs n).flatMap fun P => (prs n).flatMap fun Q => (prs n).flatMap fun R =>
    if P != Q && Q != R && P != R then [[(Eq' P Q, false), (Eq' Q R, false), (Eq' P R, true)]] else []

private def ordCls : List (CNF.Clause (Atom n)) :=
  ((prs n).flatMap fun P => (prs n).flatMap fun Q =>
    if P != Q then [[(Eq' P Q, false), (.L P Q, false)], [(Eq' P Q, true), (.L P Q, true), (.L Q P, true)]]
    else []) ++
  ((prs n).flatMap fun P => (prs n).flatMap fun Q => (prs n).flatMap fun R =>
    if P != Q && Q != R && P != R then [[(.L P Q, false), (.L Q R, false), (.L P R, true)]] else [])

private def classCls (K : Nat) : List (CNF.Clause (Atom n)) :=
  (vs n).flatMap fun v => (subsets (K + 1) (others v)).map fun S =>
    (pairsOf S).map fun (a, b) => (Eq' (cp v a) (cp v b), true)

private def sideCls : List (CNF.Clause (Atom n)) :=
  (vs n).flatMap fun u => (vs n).flatMap fun w => (vs n).flatMap fun z => (vs n).flatMap fun y =>
    if btwB u y z w then [[(.L (cp z w) (cp z u), true), (.L (cp y u) (cp y w), true)]] else []

variable [NeZero n]

private def nx (v : Fin n) : Fin n := fm (v.val + 1)
private def pv (v : Fin n) : Fin n := fm (v.val + n - 1)

private def acuteCls : List (CNF.Clause (Atom n)) :=
  ((vs n).flatMap fun v =>
    [cp (pv n v) v, cp v (nx n v)].flatMap fun s =>
      [[(Eq' (cp (pv n v) (nx n v)) s, false), (.A v, true)], [(.L (cp (pv n v) (nx n v)) s, false), (.A v, true)]]) ++
  ((subsets 4 (vs n)).map fun S => S.map fun v => (.A v, false))

private def genA (K : Nat) : CNF (Atom n) :=
  ⟨(eqvCls n ++ ordCls n ++ classCls n K ++ sideCls n ++ acuteCls n).toArray⟩

private def gen (K : Nat) : CNF Nat := (genA n K).relabel enc

end Clauses

end E982M
end

section
/-
Erdős #982, round 2: the code `enc` of the atoms is injective (`dec_enc`).
-/



namespace E982M

variable {n : Nat} [NeZero n]

theorem fm_val (a : Fin n) : fm (n := n) a.val = a := by
  apply Fin.ext; simp [fm, Nat.mod_eq_of_lt a.isLt]

theorem code_lt (P : Fin n × Fin n) : code P < n * n := by
  unfold code
  have h1 := P.1.isLt
  have h2 := P.2.isLt
  calc P.1.val * n + P.2.val < P.1.val * n + n := by omega
    _ = (P.1.val + 1) * n := by ring
    _ ≤ n * n := Nat.mul_le_mul_right _ h1

theorem decP_code (P : Fin n × Fin n) : decP (code P) = P := by
  have hn := n_pos (n := n)
  have h2 := P.2.isLt
  have hd : (P.1.val * n + P.2.val) / n = P.1.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt h2, Nat.zero_add]
  have hm : (P.1.val * n + P.2.val) % n = P.2.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]
  unfold decP code
  rw [hd]
  ext
  · simp [fm, Nat.mod_eq_of_lt P.1.isLt]
  · simp [fm, hm]

theorem div_nn (P Q : Fin n × Fin n) : (code P * (n * n) + code Q) / (n * n) = code P := by
  have hq := code_lt Q
  have hnn : 0 < n * n := Nat.mul_pos n_pos n_pos
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hnn, Nat.div_eq_of_lt hq, Nat.zero_add]

theorem mod_nn (P Q : Fin n × Fin n) : (code P * (n * n) + code Q) % (n * n) = code Q := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (code_lt Q)]

theorem pq_lt (P Q : Fin n × Fin n) : code P * (n * n) + code Q < n * n * (n * n) := by
  have hp := code_lt P
  have hq := code_lt Q
  calc code P * (n * n) + code Q < code P * (n * n) + n * n := by omega
    _ = (code P + 1) * (n * n) := by ring
    _ ≤ n * n * (n * n) := Nat.mul_le_mul_right _ hp

theorem dec_enc (x : Atom n) : dec (enc x) = x := by
  rcases x with ⟨P, Q⟩ | ⟨P, Q⟩ | v
  · have h := pq_lt P Q
    simp only [enc, dec, if_pos h, div_nn, mod_nn, decP_code]
  · have h := pq_lt P Q
    have h1 : ¬ (n * n * (n * n) + (code P * (n * n) + code Q) < n * n * (n * n)) := by omega
    have h2 : n * n * (n * n) + (code P * (n * n) + code Q) < 2 * (n * n * (n * n)) := by omega
    have h3 : n * n * (n * n) + (code P * (n * n) + code Q) - n * n * (n * n) = code P * (n * n) + code Q := by
      omega
    simp only [enc, dec, if_neg h1, if_pos h2, h3, div_nn, mod_nn, decP_code]
  · have h1 : ¬ (2 * (n * n * (n * n)) + v.val < n * n * (n * n)) := by omega
    have h2 : ¬ (2 * (n * n * (n * n)) + v.val < 2 * (n * n * (n * n))) := by omega
    have h3 : 2 * (n * n * (n * n)) + v.val - 2 * (n * n * (n * n)) = v.val := by omega
    simp only [enc, dec, if_neg h1, if_neg h2, h3, fm_val]

end E982M
end

section
/-
Erdős #982, round 2: index combinatorics on the `n`-cycle (all by `omega`) and the orientation of polygon triples
from formal-conjectures' `IsCcwConvexPolygon`.
-/



open EuclideanGeometry

namespace E982M

variable {n : Nat}

/-- strict cyclic order of three indices, as a proposition -/
private def cycP (a b c : Fin n) : Prop :=
  (a.val < b.val ∧ b.val < c.val) ∨ (b.val < c.val ∧ c.val < a.val) ∨ (c.val < a.val ∧ a.val < b.val)

private instance (a b c : Fin n) : Decidable (cycP a b c) := by unfold cycP; infer_instance

theorem cycB_eq (a b c : Fin n) : cycB a b c = decide (cycP a b c) := by
  unfold cycB cycP
  by_cases h1 : a.val < b.val <;> by_cases h2 : b.val < c.val <;> by_cases h3 : c.val < a.val <;> simp [h1, h2, h3]

theorem cyc_true {a b c : Fin n} : cycB a b c = true ↔ cycP a b c := by
  rw [cycB_eq]; exact decide_eq_true_iff

theorem btw_true {u y z w : Fin n} :
    btwB u y z w = true ↔ (cycP u y z ∧ cycP u z w) ∨ (cycP w z y ∧ cycP w y u) := by
  unfold btwB
  simp only [Bool.or_eq_true, Bool.and_eq_true, cyc_true]

/-- Four vertices `u, y, z, w` with `y` strictly inside the arc from `u` to `z` that avoids `w`: they are distinct and
in cyclic order, counterclockwise or clockwise. -/
theorem btw_cases {u y z w : Fin n} (h : btwB u y z w = true) :
    u ≠ y ∧ u ≠ z ∧ u ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w ∧
    ((cycP u y z ∧ cycP u y w ∧ cycP u z w ∧ cycP y z w) ∨
     (¬ cycP u y z ∧ ¬ cycP u y w ∧ ¬ cycP u z w ∧ ¬ cycP y z w)) := by
  rw [btw_true] at h
  simp only [ne_eq, Fin.ext_iff]
  unfold cycP at *
  omega

theorem o3_of_ccw {p : Fin n → ℝ²} (hp : StrictCcwR2 p) {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    0 < o3 (p i) (p j) (p k) := hp hij hjk

theorem orient {p : Fin n → ℝ²} (hp : StrictCcwR2 p) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (cycP i j k → 0 < o3 (p i) (p j) (p k)) ∧ (¬ cycP i j k → o3 (p i) (p j) (p k) < 0) := by
  have r1 := o3_rotate (p i) (p j) (p k)
  have r2 := o3_rotate (p j) (p k) (p i)
  have s1 := o3_swap (p i) (p j) (p k)
  have s2 := o3_swap (p j) (p k) (p i)
  have s3 := o3_swap (p k) (p i) (p j)
  have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hjk' : j.val ≠ k.val := fun h => hjk (Fin.ext h)
  have hik' : i.val ≠ k.val := fun h => hik (Fin.ext h)
  unfold cycP
  rcases Nat.lt_or_gt_of_ne hij' with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hjk' with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne hik' with h3 | h3
  · exact ⟨fun _ => o3_of_ccw hp h1 h2, fun hc => absurd (Or.inl ⟨h1, h2⟩) hc⟩
  · omega
  · have := o3_of_ccw hp (i := i) (j := k) (k := j) h3 h2
    exact ⟨fun hc => by omega, fun _ => by linarith⟩
  · have := o3_of_ccw hp (i := k) (j := i) (k := j) h3 h1
    exact ⟨fun _ => by linarith, fun hc => absurd (Or.inr (Or.inr ⟨h3, h1⟩)) hc⟩
  · have := o3_of_ccw hp (i := j) (j := i) (k := k) h1 h3
    exact ⟨fun hc => by omega, fun _ => by linarith⟩
  · have := o3_of_ccw hp (i := j) (j := k) (k := i) h2 h3
    exact ⟨fun _ => by linarith, fun hc => absurd (Or.inr (Or.inl ⟨h2, h3⟩)) hc⟩
  · omega
  · have := o3_of_ccw hp (i := k) (j := j) (k := i) h2 h1
    exact ⟨fun hc => by omega, fun _ => by linarith⟩

/-! Neighbours of a vertex. -/

variable [NeZero n]

theorem nx_val (v : Fin n) : (nx n v).val = if v.val + 1 < n then v.val + 1 else 0 := by
  unfold nx fm
  simp only
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : v.val + 1 = n := by have := v.isLt; omega
    rw [this, Nat.mod_self]

theorem pv_val (v : Fin n) : (pv n v).val = if 0 < v.val then v.val - 1 else n - 1 := by
  unfold pv fm
  simp only
  split_ifs with h
  · have e : v.val + n - 1 = (v.val - 1) + n := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := v.isLt; omega)]
  · have e : v.val = 0 := by omega
    have := n_pos (n := n)
    rw [e, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]

theorem nb_facts (hn : 3 ≤ n) (v : Fin n) :
    pv n v ≠ v ∧ nx n v ≠ v ∧ pv n v ≠ nx n v ∧ cycP (pv n v) v (nx n v) := by
  have h1 := nx_val v
  have h2 := pv_val v
  have := v.isLt
  simp only [ne_eq, Fin.ext_iff]
  unfold cycP
  split_ifs at h1 h2 <;> omega

theorem nb_x (v x : Fin n) (hx : x ≠ v) :
    (x = nx n v ∨ cycP x v (nx n v)) ∧ (x = pv n v ∨ cycP (pv n v) v x) := by
  have h1 := nx_val v
  have h2 := pv_val v
  have := v.isLt
  have := x.isLt
  have hx' : x.val ≠ v.val := fun h => hx (Fin.ext h)
  simp only [Fin.ext_iff]
  unfold cycP
  split_ifs at h1 h2 <;> omega

end E982M
end

section
/-
Erdős #982, round 2: the bridge. A strictly convex `n`-gon (formal-conjectures' `IsCcwConvexPolygon`, `n ≥ 3`) with at
most `K` distinct distances at every vertex gives an assignment of the atoms satisfying every clause of `genA n K`.
-/


open EuclideanGeometry Std.Sat

namespace E982M

/-! List facts. -/

theorem mem_pairsOf {α : Type} {L : List α} {x y : α} (h : (x, y) ∈ pairsOf L) :
    x ∈ L ∧ y ∈ L ∧ (L.Nodup → x ≠ y) := by
  induction L with
  | nil => simp [pairsOf] at h
  | cons z zs ih =>
    simp only [pairsOf, List.mem_append, List.mem_map, Prod.mk.injEq] at h
    rcases h with ⟨t, ht, rfl, rfl⟩ | h
    · refine ⟨List.mem_cons_self, List.mem_cons_of_mem _ ht, fun hn => ?_⟩
      rintro rfl
      exact (List.nodup_cons.mp hn).1 ht
    · obtain ⟨h1, h2, h3⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, fun hn => h3 (List.nodup_cons.mp hn).2⟩

theorem pairsOf_of_mem {α : Type} {L : List α} {x y : α} (hx : x ∈ L) (hy : y ∈ L) (hxy : x ≠ y) :
    (x, y) ∈ pairsOf L ∨ (y, x) ∈ pairsOf L := by
  induction L with
  | nil => simp at hx
  | cons z zs ih =>
    simp only [pairsOf, List.mem_append, List.mem_map, Prod.mk.injEq]
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · exact absurd rfl hxy
    · exact Or.inl (Or.inl ⟨y, hy', rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨x, hx', rfl, rfl⟩)
    · rcases ih hx' hy' with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)

theorem mem_subsets {α : Type} : ∀ {k : Nat} {L S : List α}, S ∈ subsets k L → S.Sublist L ∧ S.length = k
  | 0, L, S, h => by simp [subsets] at h; subst h; exact ⟨List.nil_sublist _, rfl⟩
  | _ + 1, [], S, h => by simp [subsets] at h
  | k + 1, x :: xs, S, h => by
    simp only [subsets, List.mem_append, List.mem_map] at h
    rcases h with ⟨T, hT, rfl⟩ | h
    · obtain ⟨h1, h2⟩ := mem_subsets hT
      exact ⟨h1.cons_cons x, by simp [h2]⟩
    · obtain ⟨h1, h2⟩ := mem_subsets h
      exact ⟨h1.cons x, h2⟩

variable {n : Nat}

theorem vs_nodup : (vs n).Nodup := List.nodup_finRange n

theorem cycP_ne {a b c : Fin n} (h : cycP a b c) : a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  unfold cycP at h
  simp only [ne_eq, Fin.ext_iff]
  omega

/-! The assignment given by a polygon. -/

variable (p : Fin n → ℝ²)

private noncomputable def len (P : Fin n × Fin n) : ℝ := dist (p P.1) (p P.2)

variable [NeZero n]

/-- the interior angle at `v` is acute -/
private def acute (v : Fin n) : Prop := 0 < dt (p (pv n v)) (p v) (p (nx n v))

private noncomputable instance (v : Fin n) : Decidable (acute p v) := by unfold acute; infer_instance

private noncomputable def asg : Atom n → Bool
  | .E P Q => decide (len p P = len p Q)
  | .L P Q => decide (len p P < len p Q)
  | .A v => decide (acute p v)

theorem len_cp (u w : Fin n) : len p (cp u w) = dist (p u) (p w) := by
  unfold cp len; split <;> simp [dist_comm]

theorem asg_Eq' (P Q : Fin n × Fin n) : asg p (Eq' P Q) = decide (len p P = len p Q) := by
  unfold Eq'; split
  · rfl
  · simp only [asg, eq_comm]

theorem asg_L (P Q : Fin n × Fin n) : asg p (.L P Q) = decide (len p P < len p Q) := rfl

theorem asg_A (v : Fin n) : asg p (.A v) = decide (acute p v) := rfl

variable {p}

theorem d2_le_of_dist_le {a b c d : ℝ²} (h : dist a b ≤ dist c d) : d2 a b ≤ d2 c d := by
  rcases h.lt_or_eq with h | h
  · exact ((dist_lt_iff_d2 _ _ _ _).mp h).le
  · exact ((dist_eq_iff_d2 _ _ _ _).mp h).le

/-! Each clause family is satisfied. -/

theorem eqv_ok : ∀ c ∈ eqvCls n, c.eval (asg p) = true := by
  intro c hc
  simp only [eqvCls, List.mem_flatMap] at hc
  obtain ⟨P, -, Q, -, R, -, hc⟩ := hc
  split_ifs at hc with h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    simp only [CNF.Clause.eval, List.any_cons, List.any_nil, asg_Eq', Bool.or_false]
    by_cases h1 : len p P = len p Q <;> by_cases h2 : len p Q = len p R <;> simp [h1, h2] <;> linarith
  · simp at hc

theorem ord_ok : ∀ c ∈ ordCls n, c.eval (asg p) = true := by
  intro c hc
  simp only [ordCls, List.mem_append, List.mem_flatMap] at hc
  rcases hc with ⟨P, -, Q, -, hc⟩ | ⟨P, -, Q, -, R, -, hc⟩
  · split_ifs at hc with h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;>
        simp only [CNF.Clause.eval, List.any_cons, List.any_nil, asg_Eq', asg_L, Bool.or_false]
      · by_cases h1 : len p P = len p Q <;> simp [h1]
      · rcases lt_trichotomy (len p P) (len p Q) with h1 | h1 | h1 <;> simp [h1]
    · simp at hc
  · split_ifs at hc with h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp only [CNF.Clause.eval, List.any_cons, List.any_nil, asg_L, Bool.or_false]
      by_cases h1 : len p P < len p Q <;> by_cases h2 : len p Q < len p R <;> simp [h1, h2] <;> linarith
    · simp at hc

theorem class_ok {K : Nat}
    (hK : ∀ v : Fin n, {d : ℝ | ∃ j : Fin n, j ≠ v ∧ d = dist (p v) (p j)}.ncard < K + 1) :
    ∀ c ∈ classCls n K, c.eval (asg p) = true := by
  intro c hc
  simp only [classCls, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨v, -, S, hS, rfl⟩ := hc
  obtain ⟨hsub, hlen⟩ := mem_subsets hS
  have hnd : S.Nodup := (vs_nodup.filter _).sublist hsub
  have hne : ∀ j ∈ S, j ≠ v := fun j hj => by
    have := hsub.subset hj
    simp only [others, List.mem_filter, bne_iff_ne] at this
    exact this.2
  set D := {d : ℝ | ∃ j : Fin n, j ≠ v ∧ d = dist (p v) (p j)} with hDdef
  have hDfin : D.Finite := by
    have : D ⊆ Set.range (fun j : Fin n => dist (p v) (p j)) := by
      rintro d ⟨j, -, rfl⟩; exact ⟨j, rfl⟩
    exact (Set.finite_range _).subset this
  obtain ⟨x, hx, y, hy, hxy, heq⟩ : ∃ x ∈ S.toFinset, ∃ y ∈ S.toFinset, x ≠ y ∧
      dist (p v) (p x) = dist (p v) (p y) := by
    apply Finset.exists_ne_map_eq_of_card_lt_of_maps_to (t := hDfin.toFinset)
    · rw [List.toFinset_card_of_nodup hnd, hlen, ← Set.ncard_eq_toFinset_card D hDfin]
      exact hK v
    · intro j hj
      simp only [Finset.mem_coe, List.mem_toFinset] at hj
      simp only [Finset.mem_coe, Set.Finite.mem_toFinset, hDdef, Set.mem_setOf_eq]
      exact ⟨j, hne j hj, rfl⟩
  simp only [CNF.Clause.eval, List.any_map, List.any_eq_true]
  rcases pairsOf_of_mem (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) hxy with h | h
  · exact ⟨(x, y), h, by simp [asg_Eq', len_cp, heq]⟩
  · exact ⟨(y, x), h, by simp [asg_Eq', len_cp, heq]⟩

theorem side_ok (hinj : Function.Injective p) (hp : StrictCcwR2 p) :
    ∀ c ∈ sideCls n, c.eval (asg p) = true := by
  intro c hc
  simp only [sideCls, List.mem_flatMap] at hc
  obtain ⟨u, -, w, -, z, -, y, -, hc⟩ := hc
  split_ifs at hc with hb
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    obtain ⟨huy, huz, huw, hyz, hyw, hzw, hcyc⟩ := btw_cases hb
    simp only [CNF.Clause.eval, List.any_cons, List.any_nil, Bool.or_false, asg_L, len_cp]
    by_cases h1 : dist (p z) (p w) < dist (p z) (p u)
    · simp [h1]
    · have hz : d2 (p z) (p u) ≤ d2 (p z) (p w) := d2_le_of_dist_le (not_lt.mp h1)
      have hpuw : p u ≠ p w := fun h => huw (hinj h)
      have o1 := orient hp huy hyz huz
      have o2 := orient hp huy hyw huw
      have o3' := orient hp huz hzw huw
      have o4 := orient hp hyz hzw hyw
      have key : d2 (p y) (p u) < d2 (p y) (p w) := by
        rcases hcyc with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
        · refine side_core hpuw 1 ?_ ?_ ?_ ?_ hz
          · rw [one_mul]; exact o1.1 c1
          · rw [one_mul]; exact o2.1 c2
          · rw [one_mul]; exact o3'.1 c3
          · rw [one_mul]; exact o4.1 c4
        · refine side_core hpuw (-1) ?_ ?_ ?_ ?_ hz
          · have := o1.2 c1; linarith
          · have := o2.2 c2; linarith
          · have := o3'.2 c3; linarith
          · have := o4.2 c4; linarith
      have : dist (p y) (p u) < dist (p y) (p w) := (dist_lt_iff_d2 _ _ _ _).mpr key
      simp [this]
  · simp at hc

/-- The cone lemma at a vertex of the polygon. -/
theorem cone_at (hn : 3 ≤ n) (hinj : Function.Injective p) (hp : StrictCcwR2 p) {v x y : Fin n}
    (hx : x ≠ v) (hy : y ≠ v) (hv : acute p v) : 0 < dt (p x) (p v) (p y) := by
  obtain ⟨hpv, hnx, hpn, hcyc⟩ := nb_facts hn v
  have hO := (orient hp hpv hnx.symm hpn).1 hcyc
  have coeff : ∀ z : Fin n, z ≠ v → 0 ≤ o3 (p z) (p v) (p (nx n v)) ∧ 0 ≤ o3 (p (pv n v)) (p v) (p z) := by
    intro z hz
    obtain ⟨h1, h2⟩ := nb_x v z hz
    constructor
    · rcases h1 with h1 | h1
      · rw [h1]; exact le_of_eq (by unfold o3; ring)
      · exact ((orient hp hz hnx.symm (cycP_ne h1).2.2).1 h1).le
    · rcases h2 with h2 | h2
      · rw [h2]; exact le_of_eq (by unfold o3; ring)
      · exact ((orient hp hpv (Ne.symm hz) (cycP_ne h2).2.2).1 h2).le
  exact cone_pos hO hv (fun h => hpv (hinj h)) (fun h => hnx (hinj h)) (fun h => hx (hinj h))
    (fun h => hy (hinj h)) (coeff x hx).1 (coeff x hx).2 (coeff y hy).1 (coeff y hy).2

theorem no_four_acute (hn : 3 ≤ n) (hinj : Function.Injective p) (hp : StrictCcwR2 p) {a b c d : Fin n}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (ha : acute p a) (hb : acute p b) (hc : acute p c)
    (hd : acute p d) : False := by
  have hac : a < c := lt_trans hab hbc
  have hbd : b < d := lt_trans hbc hcd
  have had : a < d := lt_trans hac hcd
  exact quad_not_all_acute (o3_of_ccw hp hab hbc) (o3_of_ccw hp hab hbd) (o3_of_ccw hp hac hcd)
    (o3_of_ccw hp hbc hcd)
    (cone_at hn hinj hp (ne_of_gt had) (ne_of_gt hab) ha)
    (cone_at hn hinj hp (ne_of_lt hab) (ne_of_gt hbc) hb)
    (cone_at hn hinj hp (ne_of_lt hbc) (ne_of_gt hcd) hc)
    (cone_at hn hinj hp (ne_of_lt hcd) (ne_of_lt had) hd)

theorem acute_ok (hn : 3 ≤ n) (hinj : Function.Injective p) (hp : StrictCcwR2 p) :
    ∀ c ∈ acuteCls n, c.eval (asg p) = true := by
  intro c hc
  simp only [acuteCls, List.mem_append, List.mem_flatMap, List.mem_map] at hc
  rcases hc with ⟨v, -, s, hs, hc⟩ | ⟨S, hS, rfl⟩
  · obtain ⟨hpv, hnx, -, -⟩ := nb_facts hn v
    have hA : len p (cp (pv n v) (nx n v)) ≤ len p s → asg p (.A v) = true := by
      intro hle
      rw [asg_A, decide_eq_true_eq]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rw [len_cp] at hle
      rcases hs with rfl | rfl <;> rw [len_cp] at hle
      · exact acute_of_le_left (fun h => hnx (hinj h).symm) (d2_le_of_dist_le hle)
      · exact acute_of_le_right (fun h => hpv (hinj h)) (d2_le_of_dist_le hle)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · simp only [CNF.Clause.eval, List.any_cons, List.any_nil, Bool.or_false, asg_Eq']
      by_cases h : len p (cp (pv n v) (nx n v)) = len p s
      · simp [hA h.le]
      · simp [h]
    · simp only [CNF.Clause.eval, List.any_cons, List.any_nil, Bool.or_false, asg_L]
      by_cases h : len p (cp (pv n v) (nx n v)) < len p s
      · simp [hA h.le]
      · simp [h]
  · obtain ⟨hsub, hlen⟩ := mem_subsets hS
    have hpw : S.Pairwise (· < ·) := (List.pairwise_lt_finRange n).sublist hsub
    match S, hlen, hpw with
    | [a, b, c, d], _, hpw =>
      have hab : a < b := List.rel_of_pairwise_cons hpw (by simp)
      have hbc : b < c := List.rel_of_pairwise_cons hpw.of_cons (by simp)
      have hcd : c < d := List.rel_of_pairwise_cons hpw.of_cons.of_cons (by simp)
      simp only [List.map_cons, List.map_nil, CNF.Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
        asg_A]
      by_cases ha : acute p a
      · by_cases hb : acute p b
        · by_cases hc : acute p c
          · by_cases hd : acute p d
            · exact (no_four_acute hn hinj hp hab hbc hcd ha hb hc hd).elim
            · simp [hd]
          · simp [hc]
        · simp [hb]
      · simp [ha]

theorem genA_eval {K : Nat} (hn : 3 ≤ n) (hinj : Function.Injective p) (hp : StrictCcwR2 p)
    (hK : ∀ v : Fin n, {d : ℝ | ∃ j : Fin n, j ≠ v ∧ d = dist (p v) (p j)}.ncard < K + 1) :
    (genA n K).eval (asg p) = true := by
  simp only [genA, CNF.eval, List.all_toArray, List.all_append, Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨⟨⟨eqv_ok, ord_ok⟩, class_ok hK⟩, side_ok hinj hp⟩, acute_ok hn hinj hp⟩

end E982M

namespace E982M
open Std.Sat Std.Tactic.BVDecide
private inductive Shape (n : ℕ) where
  | eqv (p q r : Fin n × Fin n)
  | ord (p q : Fin n × Fin n)
  | trans (p q r : Fin n × Fin n)
  | classes (v : Fin n) (s : List (Fin n))
  | side (u w z y : Fin n)
  | acute (v : Fin n) (s : Fin n × Fin n)
  | four (s : List (Fin n))

private def block {n : ℕ} [NeZero n] (K : ℕ) : Shape n → List (CNF.Clause (Atom n))
  | .eqv P Q R => if P ∈ prs n ∧ Q ∈ prs n ∧ R ∈ prs n then
      if P != Q && Q != R && P != R then [[(Eq' P Q, false), (Eq' Q R, false), (Eq' P R, true)]] else []
    else []
  | .ord P Q => if P ∈ prs n ∧ Q ∈ prs n then
      if P != Q then [[(Eq' P Q, false), (.L P Q, false)], [(Eq' P Q, true), (.L P Q, true), (.L Q P, true)]] else []
    else []
  | .trans P Q R => if P ∈ prs n ∧ Q ∈ prs n ∧ R ∈ prs n then
      if P != Q && Q != R && P != R then [[(.L P Q, false), (.L Q R, false), (.L P R, true)]] else []
    else []
  | .classes v S => if v ∈ vs n ∧ S ∈ subsets (K+1) (others v) then
      [(pairsOf S).map fun (a,b) => (Eq' (cp v a) (cp v b),true)] else []
  | .side u w z y => if u ∈ vs n ∧ w ∈ vs n ∧ z ∈ vs n ∧ y ∈ vs n then
      if btwB u y z w then [[(.L (cp z w) (cp z u),true),(.L (cp y u) (cp y w),true)]] else []
    else []
  | .acute v s => if v ∈ vs n ∧ s ∈ [cp (pv n v) v,cp v (nx n v)] then
      [[(Eq' (cp (pv n v) (nx n v)) s,false),(.A v,true)],[(.L (cp (pv n v) (nx n v)) s,false),(.A v,true)]] else []
  | .four S => if S ∈ subsets 4 (vs n) then [S.map fun v => (.A v,false)] else []

lemma block_sound {n : ℕ} [NeZero n] (K : ℕ) (w : Shape n) {c : CNF.Clause (Atom n)}
    (h : c ∈ block K w) : c ∈ (genA n K).clauses := by
  change c ∈ (eqvCls n ++ ordCls n ++ classCls n K ++ sideCls n ++ acuteCls n).toArray
  simp only [List.mem_toArray,List.mem_append]
  cases w with
  | eqv p q r =>
    simp only [block] at h
    split at h <;> rename_i a
    · left; left; left; left
      simp only [eqvCls,List.mem_flatMap]
      exact ⟨p,a.1,q,a.2.1,r,a.2.2,h⟩
    · contradiction
  | ord p q =>
    simp only [block] at h
    split at h <;> rename_i a
    · left; left; left; right
      simp only [ordCls,List.mem_append,List.mem_flatMap]
      exact Or.inl ⟨p,a.1,q,a.2,h⟩
    · contradiction
  | trans p q r =>
    simp only [block] at h
    split at h <;> rename_i a
    · left; left; left; right
      simp only [ordCls,List.mem_append,List.mem_flatMap]
      exact Or.inr ⟨p,a.1,q,a.2.1,r,a.2.2,h⟩
    · contradiction
  | classes v s =>
    simp only [block] at h
    split at h <;> rename_i a
    · left; left; right
      simp only [List.mem_singleton] at h
      simp only [classCls,List.mem_flatMap,List.mem_map]
      exact ⟨v,a.1,s,a.2,h.symm⟩
    · contradiction
  | side u w z y =>
    simp only [block] at h
    split at h <;> rename_i a
    · left; right
      simp only [sideCls,List.mem_flatMap]
      exact ⟨u,a.1,w,a.2.1,z,a.2.2.1,y,a.2.2.2,h⟩
    · contradiction
  | acute v s =>
    simp only [block] at h
    split at h <;> rename_i a
    · right
      simp only [acuteCls,List.mem_append,List.mem_flatMap]
      exact Or.inl ⟨v,a.1,s,a.2,h⟩
    · contradiction
  | four s =>
    simp only [block] at h
    split at h <;> rename_i a
    · right
      simp only [List.mem_singleton] at h
      simp only [acuteCls,List.mem_append,List.mem_map]
      exact Or.inr ⟨s,a,h.symm⟩
    · contradiction

private def core {n : ℕ} [NeZero n] (K : ℕ) (ws : List (Shape n × ℕ)) : CNF Nat :=
  (⟨(ws.filterMap fun (w,j) => (block K w)[j]?).toArray⟩ : CNF (Atom n)).relabel enc

lemma unsat_of_core {n : ℕ} [NeZero n] (K : ℕ) (ws : List (Shape n × ℕ))
    (hc : (core K ws).Unsat) : (gen n K).Unsat := by
  intro a
  have h := hc a
  by_contra! hn
  have hg : (gen n K).eval a = true := by cases he : (gen n K).eval a <;> simp_all
  rw [gen,CNF.eval_relabel] at hg
  rw [core,CNF.eval_relabel] at h
  have ht : (⟨(ws.filterMap fun (w,j) => (block K w)[j]?).toArray⟩ : CNF (Atom n)).eval (a ∘ enc) = true := by
    simp only [CNF.eval,List.all_toArray,List.all_eq_true,List.mem_filterMap]
    intro c ⟨⟨w,j⟩,_,hj⟩
    have hm := block_sound K w (List.mem_of_getElem? hj)
    exact (Array.all_eq_true_iff_forall_mem.mp hg) c hm
  exact Bool.noConfusion (ht.symm.trans h)
end E982M

/-!
# Moser cap lemma, algebraic half

Points are `ℝ × ℝ`. `o3`, `dt`, `d2` are the coordinate versions of the site's `E982C.o3`, `E982C.dt`, `E982C.d2`
(which read `a 0`, `a 1` of a point of `ℝ²`).
-/

namespace Moser

private abbrev Pt := ℝ × ℝ

/-- orientation determinant (positive iff `a, b, c` turn counterclockwise) -/
private def o3 (a b c : Pt) : ℝ := (a.1 - b.1) * (c.2 - b.2) - (a.2 - b.2) * (c.1 - b.1)
/-- dot product of `a - b` and `c - b` -/
private def dt (a b c : Pt) : ℝ := (a.1 - b.1) * (c.1 - b.1) + (a.2 - b.2) * (c.2 - b.2)
/-- squared distance -/
private def d2 (a b : Pt) : ℝ := (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2

theorem o3_rotate (a b c : Pt) : o3 b c a = o3 a b c := by unfold o3; ring
theorem o3_swap (a b c : Pt) : o3 a c b = - o3 a b c := by unfold o3; ring
theorem d2_comm (a b : Pt) : d2 a b = d2 b a := by unfold d2; ring
theorem d2_nonneg (a b : Pt) : 0 ≤ d2 a b := by unfold d2; positivity

theorem d2_pos {a b : Pt} (h : a ≠ b) : 0 < d2 a b := by
  rcases (d2_nonneg a b).lt_or_eq with h' | h'
  · exact h'
  · exfalso; apply h
    unfold d2 at h'
    have h0 : a.1 - b.1 = 0 := by nlinarith [sq_nonneg (a.1 - b.1), sq_nonneg (a.2 - b.2)]
    have h1 : a.2 - b.2 = 0 := by nlinarith [sq_nonneg (a.1 - b.1), sq_nonneg (a.2 - b.2)]
    exact Prod.ext (by linarith) (by linarith)

theorem cosine (a b c : Pt) : d2 a c = d2 a b + d2 b c - 2 * dt a b c := by unfold d2 dt; ring

/-- **Cap angle.** `a, b` on the circle of squared radius `r` about `c`, `q` in the closed disc, `c` weakly on one
side of the chord `ab` and `q` strictly on the other: the angle `a q b` is at least a right angle. -/
theorem cap_dt {a b q c : Pt} {r : ℝ} (ha : d2 a c = r) (hb : d2 b c = r) (hq : d2 q c ≤ r)
    (hc : o3 a c b ≤ 0) (hqo : 0 < o3 a q b) : dt a q b ≤ 0 := by
  subst ha
  have key : o3 a c b * (dt a q b - d2 q c + d2 a c) - o3 a q b * (dt a c b + d2 a c) =
      o3 a q c * (d2 b c - d2 a c) := by unfold o3 dt d2; ring
  rw [hb, sub_self, mul_zero] at key
  have hY : 2 * (dt a c b + d2 a c) =
      ((a.1 - c.1) + (b.1 - c.1)) ^ 2 + ((a.2 - c.2) + (b.2 - c.2)) ^ 2 := by
    have : d2 b c = d2 a c := hb
    unfold dt d2 at *; linear_combination (-1 : ℝ) * this
  have hY0 : 0 ≤ dt a c b + d2 a c := by
    nlinarith [sq_nonneg ((a.1 - c.1) + (b.1 - c.1)), sq_nonneg ((a.2 - c.2) + (b.2 - c.2))]
  rcases hc.lt_or_eq with hlt | heq
  · have hX : dt a q b - d2 q c + d2 a c ≤ 0 := by
      by_contra hX
      push Not at hX
      have : o3 a c b * (dt a q b - d2 q c + d2 a c) < 0 := mul_neg_of_neg_of_pos hlt hX
      nlinarith [mul_nonneg hqo.le hY0]
    linarith
  · rw [heq, zero_mul, zero_sub, neg_eq_zero] at key
    have hY1 : dt a c b + d2 a c = 0 := by
      rcases mul_eq_zero.mp key with h | h
      · linarith
      · exact h
    have s1 : a.1 + b.1 - 2 * c.1 = 0 := by
      nlinarith [sq_nonneg ((a.1 - c.1) + (b.1 - c.1)), sq_nonneg ((a.2 - c.2) + (b.2 - c.2))]
    have s2 : a.2 + b.2 - 2 * c.2 = 0 := by
      nlinarith [sq_nonneg ((a.1 - c.1) + (b.1 - c.1)), sq_nonneg ((a.2 - c.2) + (b.2 - c.2))]
    have hX : dt a q b - d2 q c + d2 a c = 0 := by
      unfold dt d2; linear_combination (a.1 - q.1) * s1 + (a.2 - q.2) * s2
    linarith

/-- From an obtuse (or right) angle `a q b`: `q` is strictly nearer to `a` than `b` is. -/
theorem lt_of_dt {a q b : Pt} (hqb : q ≠ b) (h : dt a q b ≤ 0) : d2 a q < d2 a b := by
  have := cosine a q b
  have := d2_pos hqb
  linarith

/-- **Monotone step.** Signs `σ`: if `σ·o3 a v w`, `σ·o3 b v w`, `σ·o3 a v b` are positive and the angle `a v b` is
at least right, then the angle `a v w` is obtuse, so `d2 a v < d2 a w`. -/
theorem mono_step {a v w b : Pt} (σ : ℝ) (hav : a ≠ v) (h1 : 0 < σ * o3 a v w) (h2 : 0 < σ * o3 b v w)
    (h3 : 0 < σ * o3 a v b) (hd : dt a v b ≤ 0) : d2 a v < d2 a w := by
  have key : o3 a v w * dt b v a = o3 b v w * d2 a v + o3 a v b * dt w v a := by
    unfold o3 dt d2; ring
  have hA := d2_pos hav
  have k2 : (σ * o3 a v b) * dt w v a = (σ * o3 a v w) * dt b v a - (σ * o3 b v w) * d2 a v := by
    linear_combination (-σ) * key
  have hdt' : dt b v a = dt a v b := by unfold dt; ring
  rw [hdt'] at k2
  have t1 : (σ * o3 a v w) * dt a v b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1.le hd
  have t2 : 0 < (σ * o3 b v w) * d2 a v := mul_pos h2 hA
  have hw : dt w v a < 0 := by
    by_contra hc; push Not at hc
    have : 0 ≤ (σ * o3 a v b) * dt w v a := mul_nonneg h3.le hc
    linarith
  have hc := cosine a v w
  have hwv : dt a v w = dt w v a := by unfold dt; ring
  have := d2_nonneg v w
  linarith

/-! ## Index combinatorics and orientation -/

section Comb
variable {n : ℕ}

/-- strict cyclic order of three indices (the site's `E982C.cycP`) -/
private def cycP (a b c : Fin n) : Prop :=
  (a.val < b.val ∧ b.val < c.val) ∨ (b.val < c.val ∧ c.val < a.val) ∨ (c.val < a.val ∧ a.val < b.val)

/-- strict counterclockwise convex position (the site's `o3_of_ccw` gives this from `IsCcwConvexPolygon`) -/
private def StrictCcw (P : Fin n → Pt) : Prop := ∀ i j k : Fin n, i < j → j < k → 0 < o3 (P i) (P j) (P k)

theorem orient {P : Fin n → Pt} (hp : StrictCcw P) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (cycP i j k → 0 < o3 (P i) (P j) (P k)) ∧ (¬ cycP i j k → o3 (P i) (P j) (P k) < 0) := by
  have r1 := o3_rotate (P i) (P j) (P k)
  have r2 := o3_rotate (P j) (P k) (P i)
  have s1 := o3_swap (P i) (P j) (P k)
  have s2 := o3_swap (P j) (P k) (P i)
  have s3 := o3_swap (P k) (P i) (P j)
  have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hjk' : j.val ≠ k.val := fun h => hjk (Fin.ext h)
  have hik' : i.val ≠ k.val := fun h => hik (Fin.ext h)
  unfold cycP
  rcases Nat.lt_or_gt_of_ne hij' with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hjk' with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne hik' with h3 | h3
  · exact ⟨fun _ => hp i j k h1 h2, fun hc => absurd (Or.inl ⟨h1, h2⟩) hc⟩
  · omega
  · have := hp i k j h3 h2
    exact ⟨fun hc => by omega, fun _ => by linarith⟩
  · have := hp k i j h3 h1
    exact ⟨fun _ => by linarith, fun hc => absurd (Or.inr (Or.inr ⟨h3, h1⟩)) hc⟩
  · have := hp j i k h1 h3
    exact ⟨fun hc => by omega, fun _ => by linarith⟩
  · have := hp j k i h2 h3
    exact ⟨fun _ => by linarith, fun hc => absurd (Or.inr (Or.inl ⟨h2, h3⟩)) hc⟩
  · omega
  · have := hp k j i h2 h1
    exact ⟨fun hc => by omega, fun _ => by linarith⟩

theorem cycP_ne {a b c : Fin n} (h : cycP a b c) : a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  unfold cycP at h
  simp only [ne_eq, Fin.ext_iff]
  omega

end Comb

/-! ## Caps from a good support set -/

section Caps
variable {n : ℕ} {P : Fin n → Pt}

/-- `c` is the centre of an enclosing circle of squared radius `r` through the points of `S`, and lies weakly
inside every chord between consecutive points of `S`. -/
private def Good (P : Fin n → Pt) (c : Pt) (r : ℝ) (S : Finset (Fin n)) : Prop :=
  (∀ s ∈ S, d2 c (P s) = r) ∧ (∀ i, d2 c (P i) ≤ r) ∧
  (∀ x ∈ S, ∀ y ∈ S, x ≠ y → (∀ s ∈ S, ¬ cycP x s y) → o3 (P x) c (P y) ≤ 0)

/-- The cap property of consecutive support vertices `a, b` (the clauses the SAT encoding needs). -/
private def CapProp (P : Fin n → Pt) (a b : Fin n) : Prop :=
  (∀ q, cycP a q b → d2 (P a) (P q) < d2 (P a) (P b) ∧ d2 (P b) (P q) < d2 (P b) (P a)) ∧
  (∀ q₁ q₂, cycP a q₁ q₂ → cycP a q₂ b →
    d2 (P a) (P q₁) < d2 (P a) (P q₂) ∧ d2 (P b) (P q₂) < d2 (P b) (P q₁))

theorem cap_of_good (hinj : Function.Injective P) (hp : StrictCcw P) {c : Pt} {r : ℝ}
    {S : Finset (Fin n)} (hG : Good P c r S) {a b : Fin n} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hcons : ∀ s ∈ S, ¬ cycP a s b) : CapProp P a b := by
  obtain ⟨hS, hall, hedge⟩ := hG
  have hc := hedge a ha b hb hab hcons
  have hra : d2 (P a) c = r := by rw [d2_comm]; exact hS a ha
  have hrb : d2 (P b) c = r := by rw [d2_comm]; exact hS b hb
  have hdt : ∀ q, cycP a q b → dt (P a) (P q) (P b) ≤ 0 := by
    intro q hq
    obtain ⟨h1, h2, h3⟩ := cycP_ne hq
    have ho := (orient hp h1 h2 h3).1 hq
    have hqc : d2 (P q) c ≤ r := by rw [d2_comm]; exact hall q
    exact cap_dt hra hrb hqc hc ho
  have dtsym : ∀ x y z : Pt, dt x y z = dt z y x := by intro x y z; unfold dt; ring
  refine ⟨fun q hq => ?_, fun q₁ q₂ h1 h2 => ?_⟩
  · obtain ⟨n1, n2, n3⟩ := cycP_ne hq
    have hd := hdt q hq
    refine ⟨lt_of_dt (fun h => n2 (hinj h)) hd, ?_⟩
    rw [dtsym] at hd
    exact lt_of_dt (fun h => n1 (hinj h).symm) hd
  · have hq1 : cycP a q₁ b := by unfold cycP at *; omega
    have hq2 : cycP a q₂ b := h2
    have hyq : cycP b q₁ q₂ := by unfold cycP at *; omega
    constructor
    · refine mono_step 1 (fun h => (cycP_ne h1).1 (hinj h)) ?_ ?_ ?_ (hdt q₁ hq1)
      · rw [one_mul]; exact (orient hp (by rintro rfl; unfold cycP at *; omega) (by rintro rfl; unfold cycP at *; omega) (by rintro rfl; unfold cycP at *; omega)).1 h1
      · rw [one_mul]; exact (orient hp (by rintro rfl; unfold cycP at *; omega) (by rintro rfl; unfold cycP at *; omega) (by rintro rfl; unfold cycP at *; omega)).1 hyq
      · rw [one_mul]; exact (orient hp (by rintro rfl; unfold cycP at *; omega) (by rintro rfl; unfold cycP at *; omega) (by rintro rfl; unfold cycP at *; omega)).1 hq1
    · have hd := hdt q₂ hq2
      rw [dtsym] at hd
      refine mono_step (-1) (fun h => (cycP_ne hq2).2.1 (hinj h).symm) ?_ ?_ ?_ hd
      · have := (orient hp (i := b) (j := q₂) (k := q₁) (by rintro rfl; unfold cycP at *; omega) (by rintro rfl; unfold cycP at *; omega) (by rintro rfl; unfold cycP at *; omega)).2 (by unfold cycP at *; omega)
        linarith
      · have := (orient hp (i := a) (j := q₂) (k := q₁) (by rintro rfl; unfold cycP at *; omega) (by rintro rfl; unfold cycP at *; omega) (by rintro rfl; unfold cycP at *; omega)).2 (by unfold cycP at *; omega)
        linarith
      · have := (orient hp (i := b) (j := q₂) (k := a) (by rintro rfl; unfold cycP at *; omega) (by rintro rfl; unfold cycP at *; omega) (by rintro rfl; unfold cycP at *; omega)).2 (by unfold cycP at *; omega)
        linarith

end Caps

/-! ## The smallest enclosing circle: a minimizer and its first-order condition -/

section Min
open Filter Topology
variable {n : ℕ} (P : Fin n → Pt)

/-- squared enclosing radius about `c` -/
private noncomputable def F [Nonempty (Fin n)] (c : Pt) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => d2 c (P i))

theorem le_F [Nonempty (Fin n)] (c : Pt) (i : Fin n) : d2 c (P i) ≤ F P c :=
  Finset.le_sup' (fun i => d2 c (P i)) (Finset.mem_univ i)

theorem continuous_d2 (q : Pt) : Continuous (fun c : Pt => d2 c q) := by unfold d2; fun_prop

theorem continuous_F [Nonempty (Fin n)] : Continuous (F P) :=
  Continuous.finset_sup'_apply (f := fun i c => d2 c (P i)) Finset.univ_nonempty
    (fun i _ => continuous_d2 (P i))

/-- A global minimizer of the enclosing radius exists (minimize over a large compact box). -/
theorem exists_min [Nonempty (Fin n)] : ∃ c, ∀ c', F P c ≤ F P c' := by
  classical
  set M : ℝ := 1 + ∑ i, (|(P i).1| + |(P i).2|) with hMdef
  have hsum : ∀ i, |(P i).1| + |(P i).2| ≤ ∑ j, (|(P j).1| + |(P j).2|) := fun i =>
    Finset.single_le_sum (f := fun j => |(P j).1| + |(P j).2|) (fun j _ => by positivity) (Finset.mem_univ i)
  have hb1 : ∀ i, |(P i).1| ≤ M := fun i => by have := hsum i; have := abs_nonneg (P i).2; linarith
  have hb2 : ∀ i, |(P i).2| ≤ M := fun i => by have := hsum i; have := abs_nonneg (P i).1; linarith
  have hM : 1 ≤ M := by
    have : 0 ≤ ∑ j, (|(P j).1| + |(P j).2|) := Finset.sum_nonneg (fun j _ => by positivity)
    linarith
  obtain i0 : Fin n := Classical.arbitrary _
  set K : Set Pt := Set.Icc (-(4 * M)) (4 * M) ×ˢ Set.Icc (-(4 * M)) (4 * M) with hKdef
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hP0 : P i0 ∈ K := by
    have h1 := abs_le.mp (hb1 i0)
    have h2 := abs_le.mp (hb2 i0)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]
  obtain ⟨c, -, hmin⟩ := hK.exists_isMinOn ⟨_, hP0⟩ (continuous_F P).continuousOn
  have hF0 : F P (P i0) ≤ 8 * M ^ 2 := by
    unfold F
    rw [Finset.sup'_le_iff]
    intro j _
    have h1 := abs_le.mp (hb1 i0)
    have h2 := abs_le.mp (hb2 i0)
    have h3 := abs_le.mp (hb1 j)
    have h4 := abs_le.mp (hb2 j)
    unfold d2
    nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  have hout : ∀ c' ∉ K, 8 * M ^ 2 < F P c' := by
    intro c' hc'
    have hle := le_F P c' i0
    have h1 := abs_le.mp (hb1 i0)
    have h2 := abs_le.mp (hb2 i0)
    have hsq : 8 * M ^ 2 < d2 c' (P i0) := by
      simp only [hKdef, Set.mem_prod, Set.mem_Icc, not_and_or, not_le] at hc'
      unfold d2
      rcases hc' with (h | h) | (h | h)
      · nlinarith [sq_nonneg (c'.2 - (P i0).2)]
      · nlinarith [sq_nonneg (c'.2 - (P i0).2)]
      · nlinarith [sq_nonneg (c'.1 - (P i0).1)]
      · nlinarith [sq_nonneg (c'.1 - (P i0).1)]
    linarith
  refine ⟨c, fun c' => ?_⟩
  by_cases hc' : c' ∈ K
  · exact isMinOn_iff.mp hmin c' hc'
  · have := isMinOn_iff.mp hmin _ hP0
    linarith [hout c' hc']

/-- **First-order condition.** At a minimizer `c`, every direction `u` has a farthest point `P s` with
`u · (P s - c) ≤ 0`. -/
theorem first_order [Nonempty (Fin n)] {c : Pt} (hmin : ∀ c', F P c ≤ F P c') (u : Pt) :
    ∃ s, d2 c (P s) = F P c ∧ u.1 * ((P s).1 - c.1) + u.2 * ((P s).2 - c.2) ≤ 0 := by
  by_contra hcon
  push Not at hcon
  have hev : ∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), d2 (c.1 + t * u.1, c.2 + t * u.2) (P i) < F P c := by
    intro i
    have hexp : ∀ t : ℝ, d2 (c.1 + t * u.1, c.2 + t * u.2) (P i) = d2 c (P i) -
        t * (2 * (u.1 * ((P i).1 - c.1) + u.2 * ((P i).2 - c.2)) - t * (u.1 ^ 2 + u.2 ^ 2)) := by
      intro t; unfold d2; ring
    by_cases hi : d2 c (P i) = F P c
    · have hδ := hcon i hi
      set δ := u.1 * ((P i).1 - c.1) + u.2 * ((P i).2 - c.2)
      have hc : Continuous (fun t : ℝ => 2 * δ - t * (u.1 ^ 2 + u.2 ^ 2)) := by fun_prop
      have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      have h1 := ht.eventually_const_lt (u := 0) (by simp; linarith)
      filter_upwards [h1, self_mem_nhdsWithin] with t h1 ht0
      rw [hexp, hi]
      have ht0' : (0:ℝ) < t := ht0
      nlinarith [mul_pos ht0' h1]
    · have hlt : d2 c (P i) < F P c := lt_of_le_of_ne (le_F P c i) hi
      have hc : Continuous (fun t : ℝ => d2 (c.1 + t * u.1, c.2 + t * u.2) (P i)) := by
        unfold d2; fun_prop
      have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simp only [zero_mul, add_zero] at ht
      exact ht.eventually_lt_const hlt
  obtain ⟨t, ht⟩ := (Filter.eventually_all.2 hev).exists
  have : F P (c.1 + t * u.1, c.2 + t * u.2) < F P c := by
    unfold F
    rw [Finset.sup'_lt_iff]
    intro i _
    exact ht i
  linarith [hmin (c.1 + t * u.1, c.2 + t * u.2)]

end Min

/-! ## Choosing two or three support vertices -/

section Select
variable {n : ℕ} {P : Fin n → Pt}

/-- **Edges of the support.** If `a ≠ b` are farthest points with no farthest point cyclically between them, then
the centre is weakly on the far side of the chord `ab`. -/
theorem edge [Nonempty (Fin n)] (hp : StrictCcw P) {c : Pt} (hmin : ∀ c', F P c ≤ F P c')
    {a b : Fin n} (hab : a ≠ b) (hcons : ∀ s, d2 c (P s) = F P c → ¬ cycP a s b) :
    o3 (P a) c (P b) ≤ 0 := by
  obtain ⟨s, hs, hu⟩ := first_order P hmin ((P b).2 - (P a).2, (P a).1 - (P b).1)
  have hid : ((P b).2 - (P a).2) * ((P s).1 - c.1) + ((P a).1 - (P b).1) * ((P s).2 - c.2) =
      o3 (P a) c (P b) - o3 (P a) (P s) (P b) := by unfold o3; ring
  have hs0 : o3 (P a) (P s) (P b) ≤ 0 := by
    by_cases h1 : s = a
    · rw [h1]; simp [o3]
    by_cases h2 : s = b
    · rw [h2]; simp [o3]
    exact ((orient hp (Ne.symm h1) h2 hab).2 (hcons s hs)).le
  simp only at hu
  linarith

theorem fin_lt {a b : Fin n} : a < b ↔ a.val < b.val := Iff.rfl
theorem fin_le {a b : Fin n} : a ≤ b ↔ a.val ≤ b.val := Iff.rfl

/-- **Support set.** For a strictly convex polygon, the smallest enclosing circle (centre `c`, squared radius `r`)
has two or three vertices `S` on it with the centre weakly inside every chord between consecutive points of `S`. -/
theorem exists_good (hn : 2 ≤ n) (hinj : Function.Injective P) (hp : StrictCcw P) :
    ∃ c r S, Good P c r S ∧ 2 ≤ S.card ∧ S.card ≤ 3 := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨c, hmin⟩ := exists_min P
  set r := F P c with hr
  set T := Finset.univ.filter (fun i => d2 c (P i) = r) with hT
  have memT : ∀ i, i ∈ T ↔ d2 c (P i) = r := by intro i; simp [hT]
  have edgeT : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (∀ s ∈ T, ¬ cycP x s y) → o3 (P x) c (P y) ≤ 0 :=
    fun x _ y _ hxy h => edge hp hmin hxy (fun s hs => h s ((memT s).2 hs))
  obtain ⟨a0, -, ha0⟩ :=
    Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty (fun i => d2 c (P i))
  have hTne : T.Nonempty := ⟨a0, (memT a0).2 ha0.symm⟩
  set a := T.min' hTne with ha
  have haT : a ∈ T := Finset.min'_mem _ _
  have hamin : ∀ t ∈ T, a ≤ t := fun t ht => Finset.min'_le _ _ ht
  -- a second farthest point
  have hU : (T.erase a).Nonempty := by
    obtain ⟨s, hs, hu⟩ := first_order P hmin ((P a).1 - c.1, (P a).2 - c.2)
    by_cases hsa : s = a
    · exfalso
      rw [hsa] at hu
      simp only at hu
      have h1 : d2 c (P a) ≤ 0 := by unfold d2; nlinarith
      have h2 : r ≤ 0 := by rw [← (memT a).1 haT]; exact h1
      have h0 : ∀ i, P i = c := by
        intro i
        by_contra hi
        have := d2_pos (Ne.symm hi)
        have := le_F P c i
        linarith
      have : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := hinj ((h0 _).trans (h0 _).symm)
      simp [Fin.ext_iff] at this
    · exact ⟨s, Finset.mem_erase.2 ⟨hsa, (memT s).2 hs⟩⟩
  set a1 := (T.erase a).min' hU with ha1
  have ha1U : a1 ∈ T.erase a := Finset.min'_mem _ _
  have ha1T : a1 ∈ T := (Finset.mem_erase.1 ha1U).2
  have ha1a : a1 ≠ a := (Finset.mem_erase.1 ha1U).1
  set B := T.filter (fun b => b ≠ a ∧ o3 (P a) c (P b) ≤ 0) with hB
  have ha1B : a1 ∈ B := by
    refine Finset.mem_filter.2 ⟨ha1T, ha1a, edgeT a haT a1 ha1T (Ne.symm ha1a) ?_⟩
    intro s hs hcyc
    have hsa : s ≠ a := (cycP_ne hcyc).1.symm
    have h1 : a1 ≤ s := Finset.min'_le _ _ (Finset.mem_erase.2 ⟨hsa, hs⟩)
    have h2 := hamin s hs
    have h3 := hamin a1 ha1T
    have h4 : a.val ≠ a1.val := fun h => ha1a (Fin.ext h).symm
    rw [fin_le] at h1 h2 h3
    unfold cycP at hcyc
    omega
  set b := B.max' ⟨a1, ha1B⟩ with hb
  have hbB : b ∈ B := Finset.max'_mem _ _
  have hbmax : ∀ x ∈ B, x ≤ b := fun x hx => Finset.le_max' _ _ hx
  obtain ⟨hbT, hba, hob⟩ : b ∈ T ∧ b ≠ a ∧ o3 (P a) c (P b) ≤ 0 := by
    have := Finset.mem_filter.1 hbB; exact ⟨this.1, this.2.1, this.2.2⟩
  have hab : a.val < b.val := by
    have := hamin b hbT
    have h4 : a.val ≠ b.val := fun h => hba (Fin.ext h).symm
    rw [fin_le] at this
    omega
  have hSa : ∀ x ∈ T, d2 c (P x) = r := fun x hx => (memT x).1 hx
  by_cases hV : (T.filter (fun t => b < t)).Nonempty
  · set b' := (T.filter (fun t => b < t)).min' hV with hb'
    have hb'V : b' ∈ T.filter (fun t => b < t) := Finset.min'_mem _ _
    have hb'T : b' ∈ T := (Finset.mem_filter.1 hb'V).1
    have hbb' : b.val < b'.val := (Finset.mem_filter.1 hb'V).2
    have hb'min : ∀ t ∈ T, b < t → b' ≤ t := fun t ht hbt => Finset.min'_le _ _ (Finset.mem_filter.2 ⟨ht, hbt⟩)
    have e1 : o3 (P b) c (P b') ≤ 0 := by
      refine edgeT b hbT b' hb'T (fun h => by rw [h] at hbb'; omega) ?_
      intro s hs hcyc
      unfold cycP at hcyc
      have := hamin s hs
      rw [fin_le] at this
      have hbs : b.val < s.val := by omega
      have := hb'min s hs hbs
      rw [fin_le] at this
      omega
    have e2 : 0 < o3 (P a) c (P b') := by
      by_contra h
      push Not at h
      have hb'B : b' ∈ B := Finset.mem_filter.2 ⟨hb'T, fun h' => by rw [h'] at hbb'; omega, h⟩
      have := hbmax b' hb'B
      rw [fin_le] at this
      omega
    have e3 : o3 (P b') c (P a) ≤ 0 := by
      have r1 := o3_rotate (P a) (P b') c
      have s1 := o3_swap (P a) (P b') c
      linarith
    refine ⟨c, r, {a, b, b'}, ⟨?_, fun i => le_F P c i, ?_⟩, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hSa _ haT
      · exact hSa _ hbT
      · exact hSa _ hb'T
    · intro x hx y hy hxy hcons
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      have m1 : a ∈ ({a, b, b'} : Finset (Fin n)) := by simp
      have m2 : b ∈ ({a, b, b'} : Finset (Fin n)) := by simp
      have m3 : b' ∈ ({a, b, b'} : Finset (Fin n)) := by simp
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact hob
      · exact absurd (by unfold cycP; omega) (hcons _ m2)
      · exact absurd (by unfold cycP; omega) (hcons _ m3)
      · exact absurd rfl hxy
      · exact e1
      · exact e3
      · exact absurd (by unfold cycP; omega) (hcons _ m1)
      · exact absurd rfl hxy
    · rw [Finset.card_eq_three.mpr ⟨a, b, b', fun h => by rw [h] at hab; omega,
        fun h => by rw [h] at hab; omega, fun h => by rw [h] at hbb'; omega, rfl⟩]
      omega
    · exact Finset.card_le_three
  · have e0 : o3 (P b) c (P a) ≤ 0 := by
      refine edgeT b hbT a haT hba ?_
      intro s hs hcyc
      unfold cycP at hcyc
      have := hamin s hs
      rw [fin_le] at this
      have hbs : b.val < s.val := by omega
      exact hV ⟨s, Finset.mem_filter.2 ⟨hs, hbs⟩⟩
    refine ⟨c, r, {a, b}, ⟨?_, fun i => le_F P c i, ?_⟩, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hSa _ haT
      · exact hSa _ hbT
    · intro x hx y hy hxy _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hob
      · exact e0
      · exact absurd rfl hxy
    · rw [Finset.card_pair (Ne.symm hba)]
    · rw [Finset.card_pair (Ne.symm hba)]; omega

/-- **Moser's cap lemma.** A strictly convex polygon `P` (vertices in counterclockwise index order) has a set `S` of
two or three vertices such that, for consecutive `a, b ∈ S`, the vertices strictly between `a` and `b` get strictly
farther from `a` (and strictly nearer to `b`) along the arc, and are all strictly nearer to `a` than `b` is (and to
`b` than `a` is). -/
theorem moser_cap (hn : 2 ≤ n) (hinj : Function.Injective P) (hp : StrictCcw P) :
    ∃ S : Finset (Fin n), 2 ≤ S.card ∧ S.card ≤ 3 ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (∀ s ∈ S, ¬ cycP a s b) → CapProp P a b := by
  obtain ⟨c, r, S, hG, h2, h3⟩ := exists_good hn hinj hp
  exact ⟨S, h2, h3, fun a ha b hb hab hcons => cap_of_good hinj hp hG ha hb hab hcons⟩

end Select

end Moser

/-! ## Bridge to the site's `ℝ²` (`EuclideanSpace ℝ (Fin 2)`), `dist`, and `E982C.o3`

`o3E` is verbatim the site's `E982C.o3` (orientation determinant in the coordinates `a 0`, `a 1`); the site's
`o3_of_ccw` turns `IsCcwConvexPolygon p` into the hypothesis `hccw` below. -/

namespace Moser

/-- the site's `E982C.o3` -/
private noncomputable def o3E (a b c : ℝ²) : ℝ := (a 0 - b 0) * (c 1 - b 1) - (a 1 - b 1) * (c 0 - b 0)

/-- coordinates of a point of `ℝ²` -/
private def toPt (a : ℝ²) : Pt := (a 0, a 1)

theorem o3E_eq (a b c : ℝ²) : o3E a b c = o3 (toPt a) (toPt b) (toPt c) := rfl

theorem dist_eq_sqrt_d2 (a b : ℝ²) : dist a b = Real.sqrt (d2 (toPt a) (toPt b)) := by
  rw [EuclideanSpace.dist_eq]
  simp [d2, toPt, Fin.sum_univ_two, Real.dist_eq, sq_abs]

theorem dist_lt_iff (a b c d : ℝ²) : dist a b < dist c d ↔ d2 (toPt a) (toPt b) < d2 (toPt c) (toPt d) := by
  rw [dist_eq_sqrt_d2, dist_eq_sqrt_d2]
  exact Real.sqrt_lt_sqrt_iff (d2_nonneg _ _)

theorem toPt_injective : Function.Injective toPt := by
  intro a b h
  simp only [toPt, Prod.mk.injEq] at h
  ext i
  fin_cases i
  · exact h.1
  · exact h.2

/-- **Moser's cap lemma for the site's encoding.** `p` is a strictly convex polygon in `ℝ²` with vertices in
counterclockwise index order (`hccw`, as given by the site's `o3_of_ccw`). There is a set `S` of two or three
vertices such that for consecutive `a, b ∈ S` (no `s ∈ S` strictly between `a` and `b` in cyclic order):
* every `q` strictly between `a` and `b` has `|a q| < |a b|` and `|b q| < |b a|`;
* for `a, q₁, q₂, b` in cyclic order, `|a q₁| < |a q₂|` and `|b q₂| < |b q₁|`. -/
theorem moser_cap_R2 {n : ℕ} (hn : 2 ≤ n) (p : Fin n → ℝ²) (hinj : Function.Injective p)
    (hccw : ∀ i j k : Fin n, i < j → j < k → 0 < o3E (p i) (p j) (p k)) :
    ∃ S : Finset (Fin n), 2 ≤ S.card ∧ S.card ≤ 3 ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (∀ s ∈ S, ¬ cycP a s b) →
        (∀ q, cycP a q b → dist (p a) (p q) < dist (p a) (p b) ∧ dist (p b) (p q) < dist (p b) (p a)) ∧
        (∀ q₁ q₂, cycP a q₁ q₂ → cycP a q₂ b →
          dist (p a) (p q₁) < dist (p a) (p q₂) ∧ dist (p b) (p q₂) < dist (p b) (p q₁)) := by
  obtain ⟨S, h2, h3, hS⟩ :=
    moser_cap (P := fun i => toPt (p i)) hn (toPt_injective.comp hinj) (fun i j k hij hjk => hccw i j k hij hjk)
  refine ⟨S, h2, h3, fun a ha b hb hab hcons => ?_⟩
  obtain ⟨c1, c2⟩ := hS a ha b hb hab hcons
  simp only [dist_lt_iff]
  exact ⟨c1, c2⟩

end Moser


/-!
# Erdős #982, n = 12 (m = 6): soundness of the Moser cubes (builder)

`cube T` = the site's `genA 12 5` plus the Moser cap units of a support set `T` (INTERFACE.md v2, sections 1-2).
Main result: `twelve_of_cubes`: if the 18 cube CNFs are unsatisfiable, every strictly convex 12-gon has a vertex
with at least 6 distinct distances.
-/

open Std.Sat



namespace E982M

/-! ## 1. Cap clauses and the cube CNF -/

section Caps
variable {n : ℕ}

/-- `a, b ∈ T`, `a ≠ b`, and no element of `T` lies strictly inside the ccw arc from `a` to `b`. -/
private def consec (T : List (Fin n)) (a b : Fin n) : Bool :=
  decide (a ∈ T) && decide (b ∈ T) && decide (a ≠ b) && T.all (fun t => !cycB a t b)

private def capLOk (a b x y : Fin n) : Bool := (cycB a x y && cycB a y b) || (decide (y = b) && cycB a x b)
private def capROk (a b x y : Fin n) : Bool := (cycB a x y && cycB a y b) || (decide (x = a) && cycB a y b)

private def capLCl (T : List (Fin n)) (a b x y : Fin n) : List (CNF.Clause (Atom n)) :=
  if consec T a b && capLOk a b x y then [[(.L (cp a x) (cp a y), true)]] else []
private def capRCl (T : List (Fin n)) (a b x y : Fin n) : List (CNF.Clause (Atom n)) :=
  if consec T a b && capROk a b x y then [[(.L (cp b y) (cp b x), true)]] else []

private def capCls (T : List (Fin n)) : List (CNF.Clause (Atom n)) :=
  (vs n).flatMap fun a => (vs n).flatMap fun b => (vs n).flatMap fun x => (vs n).flatMap fun y =>
    capLCl T a b x y ++ capRCl T a b x y

end Caps

/-- the cube CNF over atoms: `genA 12 5` followed by the cap units of `T` -/
private def cubeA (T : List (Fin 12)) : CNF (Atom 12) := ⟨(genA 12 5).clauses ++ (capCls T).toArray⟩

/-- the cube CNF in the site's numbering `enc` (= DIMACS numbering of `cubecnf.py`) -/
private def cube (T : List (Fin 12)) : CNF Nat := (cubeA T).relabel enc

/-! ## 2. Root shapes (cert-maker code, INTERFACE.md section 6) and their soundness -/

private inductive MShape (n : ℕ) where
  | base (w : Shape n)
  | capL (a b x y : Fin n)
  | capR (a b x y : Fin n)

private def blockM (T : List (Fin 12)) : MShape 12 → List (CNF.Clause (Atom 12))
  | .base w => block 5 w
  | .capL a b x y => capLCl T a b x y
  | .capR a b x y => capRCl T a b x y

theorem blockM_sound (T : List (Fin 12)) (w : MShape 12) {c : CNF.Clause (Atom 12)} (h : c ∈ blockM T w) :
    c ∈ (cubeA T).clauses := by
  simp only [cubeA, Array.mem_append, List.mem_toArray]
  cases w with
  | base w => exact Or.inl (block_sound 5 w h)
  | capL a b x y =>
    right; simp only [capCls, List.mem_flatMap, List.mem_append]
    exact ⟨a, List.mem_finRange _, b, List.mem_finRange _, x, List.mem_finRange _, y, List.mem_finRange _, Or.inl h⟩
  | capR a b x y =>
    right; simp only [capCls, List.mem_flatMap, List.mem_append]
    exact ⟨a, List.mem_finRange _, b, List.mem_finRange _, x, List.mem_finRange _, y, List.mem_finRange _, Or.inr h⟩

/-- argument `i` of a root code (4-bit nibble), taken mod 12 -/
private def rarg (x i : ℕ) : Fin 12 := fm ((x >>> (5 + 4 * i)) % 16)

private def decodeShape (x : ℕ) : MShape 12 :=
  let A := rarg x
  match (x % 32) / 2 with
  | 0 => .base (.eqv (A 0, A 1) (A 2, A 3) (A 4, A 5))
  | 1 => .base (.trans (A 0, A 1) (A 2, A 3) (A 4, A 5))
  | 2 => .base (.ord (A 0, A 1) (A 2, A 3))
  | 3 => .base (.classes (A 0) [A 1, A 2, A 3, A 4, A 5, A 6])
  | 4 => .base (.side (A 0) (A 1) (A 2) (A 3))
  | 5 => .base (.acute (A 0) (A 1, A 2))
  | 6 => .base (.four [A 0, A 1, A 2, A 3])
  | 7 => .capL (A 0) (A 1) (A 2) (A 3)
  | _ => .capR (A 0) (A 1) (A 2) (A 3)

/-- `cl` is literally clause number `j` (`x % 2`) of the shape coded by `x`, in `enc` numbering. -/
private def rootOk (T : List (Fin 12)) (cl : List (ℕ × Bool)) (x : ℕ) : Bool :=
  match (blockM T (decodeShape x))[x % 2]? with
  | some c => decide (cl = c.map fun l => (enc l.1, l.2))
  | none => false

theorem rootOk_sound {T : List (Fin 12)} {cl : List (ℕ × Bool)} {x : ℕ} (h : rootOk T cl x = true)
    {a : ℕ → Bool} (he : (cube T).eval a = true) : ∃ l ∈ cl, a l.1 = l.2 := by
  unfold rootOk at h
  split at h
  · rename_i c hc
    have hcl : cl = c.map fun l => (enc l.1, l.2) := of_decide_eq_true h
    have hm := blockM_sound T _ (List.mem_of_getElem? hc)
    unfold cube at he
    rw [CNF.eval_relabel] at he
    have hce := (Array.all_eq_true_iff_forall_mem.mp he) c hm
    simp only [CNF.Clause.eval, List.any_eq_true, beq_iff_eq] at hce
    obtain ⟨⟨v, b⟩, hv, hb⟩ := hce
    exact ⟨(enc v, b), hcl ▸ List.mem_map_of_mem hv, hb⟩
  · exact absurd h (by simp)

/-- What each cube certificate file proves. -/
private def CubeRefuted (T : List (Fin 12)) : Prop :=
  ∀ a : ℕ → Bool, (∀ (cl : List (ℕ × Bool)) (x : ℕ), rootOk T cl x = true → ∃ l ∈ cl, a l.1 = l.2) → False

theorem cube_unsat_of_refuted {T : List (Fin 12)} (h : CubeRefuted T) : (cube T).Unsat := by
  intro a
  cases he : (cube T).eval a with
  | false => rfl
  | true => exact (h a fun cl x hx => rootOk_sound hx he).elim

/-- A sub-cube: the cube clauses plus unit assumptions `us` (enc numbering) are contradictory. -/
private def CubeRefutedUnder (T : List (Fin 12)) (us : List (ℕ × Bool)) : Prop :=
  ∀ a : ℕ → Bool, (∀ (cl : List (ℕ × Bool)) (x : ℕ), rootOk T cl x = true → ∃ l ∈ cl, a l.1 = l.2) →
    (∀ u ∈ us, a u.1 = u.2) → False

/-- Case split on one more variable `v` of a sub-cube. -/
theorem refuted_split {T : List (Fin 12)} {us : List (ℕ × Bool)} (v : ℕ)
    (h1 : CubeRefutedUnder T (us ++ [(v, true)])) (h0 : CubeRefutedUnder T (us ++ [(v, false)])) :
    CubeRefutedUnder T us := by
  intro a ha hu
  cases hv : a v
  · exact h0 a ha (fun u hm => by
      rcases List.mem_append.mp hm with hm | hm
      · exact hu u hm
      · simp only [List.mem_singleton] at hm; subst hm; exact hv)
  · exact h1 a ha (fun u hm => by
      rcases List.mem_append.mp hm with hm | hm
      · exact hu u hm
      · simp only [List.mem_singleton] at hm; subst hm; exact hv)

theorem refuted_of_under {T : List (Fin 12)} (h : CubeRefutedUnder T []) : CubeRefuted T :=
  fun a ha => h a ha (fun u hu => by simp at hu)

/-! ## 3. Cap soundness: Moser's lemma makes the cap units true -/

/-- Moser's conclusion for a support list `T` (the body of `Moser.moser_cap_R2`). -/
private def MoserL {n : ℕ} (q : Fin n → ℝ²) (T : List (Fin n)) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (∀ s ∈ T, ¬ cycP a s b) →
    (∀ x, cycP a x b → dist (q a) (q x) < dist (q a) (q b) ∧ dist (q b) (q x) < dist (q b) (q a)) ∧
    (∀ x y, cycP a x y → cycP a y b → dist (q a) (q x) < dist (q a) (q y) ∧ dist (q b) (q y) < dist (q b) (q x))

theorem consec_true {n : ℕ} {T : List (Fin n)} {a b : Fin n} (h : consec T a b = true) :
    a ∈ T ∧ b ∈ T ∧ a ≠ b ∧ ∀ s ∈ T, ¬ cycP a s b := by
  simp only [consec, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨ha, hb⟩, hab⟩, hs⟩ := h
  refine ⟨ha, hb, hab, fun s hs' hc => ?_⟩
  have := hs s hs'
  rw [cyc_true.mpr hc] at this
  exact Bool.noConfusion this

theorem cap_ok {n : ℕ} [NeZero n] {q : Fin n → ℝ²} {T : List (Fin n)} (hM : MoserL q T) :
    ∀ c ∈ capCls T, c.eval (asg q) = true := by
  intro c hc
  simp only [capCls, List.mem_flatMap, List.mem_append] at hc
  obtain ⟨a, -, b, -, x, -, y, -, hc⟩ := hc
  rcases hc with hc | hc
  · unfold capLCl at hc
    split_ifs at hc with h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp only [Bool.and_eq_true] at h
      obtain ⟨ha, hb, hab, hs⟩ := consec_true h.1
      obtain ⟨m1, m2⟩ := hM a ha b hb hab hs
      have key : dist (q a) (q x) < dist (q a) (q y) := by
        simp only [capLOk, Bool.or_eq_true, Bool.and_eq_true, cyc_true, decide_eq_true_eq] at h
        rcases h.2 with ⟨h1, h2⟩ | ⟨rfl, h2⟩
        · exact (m2 x y h1 h2).1
        · exact (m1 x h2).1
      simp [CNF.Clause.eval, asg_L, len_cp, key]
    · simp at hc
  · unfold capRCl at hc
    split_ifs at hc with h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp only [Bool.and_eq_true] at h
      obtain ⟨ha, hb, hab, hs⟩ := consec_true h.1
      obtain ⟨m1, m2⟩ := hM a ha b hb hab hs
      have key : dist (q b) (q y) < dist (q b) (q x) := by
        simp only [capROk, Bool.or_eq_true, Bool.and_eq_true, cyc_true, decide_eq_true_eq] at h
        rcases h.2 with ⟨h1, h2⟩ | ⟨rfl, h2⟩
        · exact (m2 x y h1 h2).2
        · exact (m1 y h2).2
      simp [CNF.Clause.eval, asg_L, len_cp, key]
    · simp at hc

theorem cube_eval {q : Fin 12 → ℝ²} (hinj : Function.Injective q) (hp : StrictCcwR2 q)
    (hK : ∀ v : Fin 12, {d : ℝ | ∃ j : Fin 12, j ≠ v ∧ d = dist (q v) (q j)}.ncard < 5 + 1)
    {T : List (Fin 12)} (hM : MoserL q T) : (cubeA T).eval (asg q) = true := by
  have hg := genA_eval (K := 5) (by norm_num) hinj hp hK
  unfold CNF.eval at hg ⊢
  simp only [cubeA, Array.all_append, Bool.and_eq_true]
  refine ⟨hg, ?_⟩
  rw [Array.all_eq_true_iff_forall_mem]
  intro c hc
  exact cap_ok hM c (by simpa using hc)

/-! ## 4. Dihedral transport -/

/-- rotation `i ↦ r + i` or reflection `i ↦ r - i` of the indices mod 12 -/
private def mv (r : ℕ) (rev : Bool) (i : Fin 12) : Fin 12 :=
  ⟨if rev then (r + 12 - i.val) % 12 else (r + i.val) % 12, by split <;> omega⟩

theorem mv_val (r : ℕ) (rev : Bool) (i : Fin 12) :
    (mv r rev i).val = if rev then (r + 12 - i.val) % 12 else (r + i.val) % 12 := rfl

theorem mv_cyc_f (r : ℕ) (a b c : Fin 12) : cycP (mv r false a) (mv r false b) (mv r false c) ↔ cycP a b c := by
  unfold cycP; simp only [mv_val, Bool.false_eq_true, if_false]
  have := a.isLt; have := b.isLt; have := c.isLt
  omega

theorem mv_cyc_t (r : ℕ) (a b c : Fin 12) : cycP (mv r true a) (mv r true b) (mv r true c) ↔ cycP c b a := by
  unfold cycP; simp only [mv_val, if_true]
  have := a.isLt; have := b.isLt; have := c.isLt
  omega

theorem mv_inj (r : ℕ) (rev : Bool) {a b : Fin 12} (h : mv r rev a = mv r rev b) : a = b := by
  have h' := congrArg Fin.val h
  simp only [mv_val] at h'
  have := a.isLt; have := b.isLt
  apply Fin.ext
  cases rev <;> simp at h' <;> omega

theorem mv_surj (r : ℕ) (rev : Bool) (s : Fin 12) : ∃ t, mv r rev s = s ∨ mv r rev t = s := by
  refine ⟨⟨if rev then (r + 12 - s.val % 12) % 12 else (s.val + 12 - r % 12) % 12, by split <;> omega⟩, Or.inr ?_⟩
  apply Fin.ext
  simp only [mv_val]
  have := s.isLt
  cases rev <;> simp <;> omega

theorem mv_onto (r : ℕ) (rev : Bool) (s : Fin 12) : ∃ t, mv r rev t = s := by
  refine ⟨⟨if rev then (r + 12 - s.val % 12) % 12 else (s.val + 12 - r % 12) % 12, by split <;> omega⟩, ?_⟩
  apply Fin.ext
  simp only [mv_val]
  have := s.isLt
  cases rev <;> simp <;> omega

/-- the mirror `(x, y) ↦ (x, -y)` -/
private noncomputable def mirror (x : ℝ²) : ℝ² := WithLp.toLp 2 ![x 0, -x 1]

theorem mirror_0 (x : ℝ²) : (mirror x) 0 = x 0 := by simp [mirror]
theorem mirror_1 (x : ℝ²) : (mirror x) 1 = - x 1 := by simp [mirror]

theorem o3_mirror (a b c : ℝ²) : o3 (mirror a) (mirror b) (mirror c) = - o3 a b c := by
  unfold o3; simp only [mirror_0, mirror_1]; ring

theorem dist_mirror (a b : ℝ²) : dist (mirror a) (mirror b) = dist a b := by
  rw [dist_eq_sqrt_d2, dist_eq_sqrt_d2]
  congr 1
  unfold d2; simp only [mirror_0, mirror_1]; ring

/-- the transported polygon -/
private noncomputable def tr (p : Fin 12 → ℝ²) (r : ℕ) : Bool → Fin 12 → ℝ²
  | false => fun i => p (mv r false i)
  | true => fun i => mirror (p (mv r true i))

theorem tr_dist (p : Fin 12 → ℝ²) (r : ℕ) (rev : Bool) (i j : Fin 12) :
    dist (tr p r rev i) (tr p r rev j) = dist (p (mv r rev i)) (p (mv r rev j)) := by
  cases rev
  · rfl
  · exact dist_mirror _ _

theorem tr_inj {p : Fin 12 → ℝ²} (hinj : Function.Injective p) (r : ℕ) (rev : Bool) :
    Function.Injective (tr p r rev) := by
  intro i j h
  apply mv_inj r rev
  apply hinj
  have hd : dist (tr p r rev i) (tr p r rev j) = 0 := by rw [h, dist_self]
  rw [tr_dist] at hd
  exact dist_eq_zero.mp hd

theorem tr_ccw {p : Fin 12 → ℝ²} (hinj : Function.Injective p) (hp : StrictCcwR2 p) (r : ℕ) (rev : Bool) :
    StrictCcwR2 (tr p r rev) := by
  intro i j k hij hjk
  have hc : cycP i j k := Or.inl ⟨hij, hjk⟩
  have hne : ∀ {u v : Fin 12}, u ≠ v → mv r rev u ≠ mv r rev v := fun h e => h (mv_inj r rev e)
  have d1 : i ≠ j := ne_of_lt hij
  have d2 : j ≠ k := ne_of_lt hjk
  have d3 : i ≠ k := ne_of_lt (lt_trans hij hjk)
  have o := orient hp (hne d1) (hne d2) (hne d3)
  cases rev
  · exact o.1 ((mv_cyc_f r i j k).mpr hc)
  · have hn : ¬ cycP (mv r true i) (mv r true j) (mv r true k) := by
      rw [mv_cyc_t]; unfold cycP at hc ⊢; omega
    show 0 < o3 (mirror _) (mirror _) (mirror _)
    rw [o3_mirror]
    linarith [o.2 hn]

theorem tr_dset (p : Fin 12 → ℝ²) (r : ℕ) (rev : Bool) (v : Fin 12) :
    {d : ℝ | ∃ j : Fin 12, j ≠ v ∧ d = dist (tr p r rev v) (tr p r rev j)} =
      {d : ℝ | ∃ j : Fin 12, j ≠ mv r rev v ∧ d = dist (p (mv r rev v)) (p j)} := by
  ext d
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨mv r rev j, fun h => hj (mv_inj r rev h), tr_dist p r rev v j⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨t, rfl⟩ := mv_onto r rev j
    exact ⟨t, fun h => hj (h ▸ rfl), (tr_dist p r rev v t).symm⟩

theorem cycP_moser {n : ℕ} (a b c : Fin n) : Moser.cycP a b c ↔ cycP a b c := Iff.rfl

theorem tr_moser {p : Fin 12 → ℝ²} {S : Finset (Fin 12)}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (∀ s ∈ S, ¬ Moser.cycP a s b) →
        (∀ q, Moser.cycP a q b → dist (p a) (p q) < dist (p a) (p b) ∧ dist (p b) (p q) < dist (p b) (p a)) ∧
        (∀ q₁ q₂, Moser.cycP a q₁ q₂ → Moser.cycP a q₂ b →
          dist (p a) (p q₁) < dist (p a) (p q₂) ∧ dist (p b) (p q₂) < dist (p b) (p q₁)))
    (r : ℕ) (rev : Bool) {T : List (Fin 12)} (hT : ∀ i, mv r rev i ∈ S ↔ i ∈ T) :
    MoserL (tr p r rev) T := by
  intro a ha b hb hab hs
  simp only [tr_dist]
  have hne : mv r rev a ≠ mv r rev b := fun e => hab (mv_inj r rev e)
  cases rev
  · -- rotation: (mv a, mv b) is consecutive in S
    have hcons : ∀ s ∈ S, ¬ Moser.cycP (mv r false a) s (mv r false b) := by
      intro s hsS hc
      obtain ⟨t, rfl⟩ := mv_onto r false s
      exact hs t ((hT t).mp hsS) ((mv_cyc_f r a t b).mp hc)
    obtain ⟨m1, m2⟩ := hS _ ((hT a).mpr ha) _ ((hT b).mpr hb) hne hcons
    refine ⟨fun x hx => m1 _ ((mv_cyc_f r a x b).mpr hx), fun x y h1 h2 => m2 _ _ ?_ ?_⟩
    · exact (mv_cyc_f r a x y).mpr h1
    · exact (mv_cyc_f r a y b).mpr h2
  · -- reflection: (mv b, mv a) is consecutive in S
    have hcons : ∀ s ∈ S, ¬ Moser.cycP (mv r true b) s (mv r true a) := by
      intro s hsS hc
      obtain ⟨t, rfl⟩ := mv_onto r true s
      exact hs t ((hT t).mp hsS) ((mv_cyc_t r b t a).mp hc)
    obtain ⟨m1, m2⟩ := hS _ ((hT b).mpr hb) _ ((hT a).mpr ha) (Ne.symm hne) hcons
    refine ⟨fun x hx => ?_, fun x y h1 h2 => ?_⟩
    · have := m1 (mv r true x) ((mv_cyc_t r b x a).mpr hx)
      exact ⟨this.2, this.1⟩
    · have hq1 : Moser.cycP (mv r true b) (mv r true y) (mv r true x) := by
        rw [cycP_moser, mv_cyc_t]; unfold cycP at h1 h2 ⊢; omega
      have hq2 : Moser.cycP (mv r true b) (mv r true x) (mv r true a) := by
        rw [cycP_moser, mv_cyc_t]; unfold cycP at h1 h2 ⊢; omega
      have := m2 _ _ hq1 hq2
      exact ⟨this.2, this.1⟩

/-! ## 5. Dihedral normalisation of the support set (bitmask check by kernel reduction) -/

/-- the 18 representatives, in the order of INTERFACE.md section 3 -/
private def reps : List (List (Fin 12)) :=
  [[0,1],[0,2],[0,3],[0,4],[0,5],[0,6],[0,1,2],[0,1,3],[0,1,4],[0,1,5],[0,1,6],[0,2,4],[0,2,5],[0,2,6],
   [0,2,7],[0,3,6],[0,3,7],[0,4,8]]

private def hits (b : ℕ) (T : List (Fin 12)) (r : ℕ) (rev : Bool) : Bool :=
  (List.finRange 12).all fun i => b.testBit (mv r rev i).val == decide (i ∈ T)

private def cnt (b : ℕ) : ℕ := ((List.finRange 12).filter fun i => b.testBit i.val).length

private def ruleB (b : ℕ) : Bool :=
  !(cnt b == 2 || cnt b == 3) ||
    reps.any fun T => T.length == cnt b && (List.range 12).any fun r => hits b T r false || hits b T r true

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem rules : ∀ x : Fin 64, (List.range' (64 * x.val) 64).all ruleB = true := by
  intro x
  fin_cases x <;> decide +kernel

theorem rule_all (b : ℕ) (hb : b < 4096) : ruleB b = true := by
  have he := rules ⟨b / 64, by omega⟩
  exact List.all_eq_true.mp he b (List.mem_range'_1.mpr (by simp only; omega))

private def encode (a : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => encode a n ||| (if a n then 1 <<< n else 0)

theorem encode_bound (a : ℕ → Bool) (n : ℕ) : encode a n < 2^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    simp only [encode]
    have h : 2^n < 2^(n+1) := by simp [Nat.pow_succ]
    apply Nat.or_lt_two_pow (ih.trans h)
    cases a n <;> simp [Nat.shiftLeft_eq, h]

theorem encode_test (a : ℕ → Bool) (n i : ℕ) (hi : i < n) : (encode a n).testBit i = a i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : i = n
    · subst i
      have below := Nat.testBit_lt_two_pow (encode_bound a n)
      cases ha : a n <;> simp [encode, below, ha, Nat.shiftLeft_eq]
    · have smaller : i < n := by omega
      have inner := ih smaller
      cases ha : a n <;> simp [encode, ha, inner, Nat.shiftLeft_eq, Ne.symm he]

theorem card_eq_filter (S : Finset (Fin 12)) : S.card = ((List.finRange 12).filter fun i => decide (i ∈ S)).length := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 12).filter _)]
  congr 1
  ext x
  simp

theorem normal (S : Finset (Fin 12)) (h2 : 2 ≤ S.card) (h3 : S.card ≤ 3) :
    ∃ T ∈ reps, ∃ r : ℕ, ∃ rev : Bool, ∀ i, mv r rev i ∈ S ↔ i ∈ T := by
  let a : ℕ → Bool := fun i => if h : i < 12 then decide ((⟨i, h⟩ : Fin 12) ∈ S) else false
  let b := encode a 12
  have hb : b < 4096 := encode_bound a 12
  have bit : ∀ j : Fin 12, b.testBit j.val = decide (j ∈ S) := by
    intro j
    rw [encode_test a 12 j.val j.isLt]
    simp [a, j.isLt]
  have hc : cnt b = S.card := by
    rw [card_eq_filter]; unfold cnt
    congr 1
    exact List.filter_congr (fun j _ => bit j)
  have hr := rule_all b hb
  unfold ruleB at hr
  have hn : (cnt b == 2 || cnt b == 3) = true := by
    rw [hc]; simp only [Bool.or_eq_true, beq_iff_eq]; omega
  rw [hn] at hr
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    List.mem_range] at hr
  obtain ⟨T, hT, -, r, -, hh⟩ := hr
  have fin : ∀ rev, hits b T r rev = true → ∀ i, mv r rev i ∈ S ↔ i ∈ T := by
    intro rev h i
    have := List.all_eq_true.mp h i (List.mem_finRange i)
    rw [bit, beq_iff_eq] at this
    simpa using this
  rcases hh with h | h
  · exact ⟨T, hT, r, false, fin false h⟩
  · exact ⟨T, hT, r, true, fin true h⟩

/-! ## 6. Main: the 18 cube certificates give the n = 12 case -/

theorem twelve_of_cubes (hc : ∀ T ∈ reps, CubeRefuted T) (p : Fin 12 → ℝ²) (hinj : Function.Injective p)
    (hp : StrictCcwR2 p) : ∃ v : Fin 12, 6 ≤ {d : ℝ | ∃ j : Fin 12, j ≠ v ∧ d = dist (p v) (p j)}.ncard := by
  by_contra h
  push Not at h
  obtain ⟨S, h2, h3, hS⟩ := Moser.moser_cap_R2 (by norm_num) p hinj (fun i j k hij hjk => hp hij hjk)
  obtain ⟨T, hT, r, rev, hmv⟩ := normal S h2 h3
  set q := tr p r rev
  have hq := cube_eval (tr_inj hinj r rev) (tr_ccw hinj hp r rev) (fun v => by rw [tr_dset]; exact h _)
    (tr_moser hS r rev hmv)
  apply hc T hT (fun x => asg q (dec x))
  intro cl x hx
  refine rootOk_sound (a := fun x => asg q (dec x)) hx ?_
  unfold cube
  rw [CNF.eval_relabel]
  have e : ((fun x => asg q (dec x)) ∘ enc) = asg q := by
    funext x; simp [dec_enc]
  rw [e]; exact hq

end E982M



namespace OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1

/-- The 15 cubes whose support set leaves no room (refuted by short certificates). -/
def H1 : Prop := ∀ T ∈ ([[0,1], [0,2], [0,3], [0,4], [0,5], [0,6], [0,1,2], [0,1,3], [0,1,4], [0,1,5], [0,1,6], [0,2,4], [0,2,5], [0,2,6], [0,3,6]] : List (List (Fin 12))), E982M.CubeRefuted T

/-- Support set {0, 2, 7} (arc gaps 2, 5, 5). -/
def H2 : Prop := E982M.CubeRefuted [0, 2, 7]

/-- Support set {0, 3, 7} (arc gaps 3, 4, 5). -/
def H3 : Prop := E982M.CubeRefuted [0, 3, 7]

/-- Support set {0, 4, 8} (arc gaps 4, 4, 4). -/
def H4 : Prop := E982M.CubeRefuted [0, 4, 8]

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos982_erdos_982_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 p hinj hccw
  refine E982M.twelve_of_cubes ?_ p hinj (fun i j k hij hjk => E982C.o3_of_ccw hccw hij hjk)
  intro T hT
  simp only [E982M.reps, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact h2 | exact h3 | exact h4 | exact h1 _ (by decide)

end OMA.R_Erdos982_erdos_982_R1_H2_R1_H1_R1
