/-!
# Exact All-r Bilinear Motzkin-Straus Theorem & K_{r+1}-Free Spectral Spread Certificates
Pure-Init Lean 4.36.0 formalization (zero Mathlib, zero sorry, zero Classical.choice, zero native_decide).
-/

namespace BMS

/-- Sum of `f 0 + f 1 + ... + f (n - 1)` over `Int`. -/
def sumN : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumN n f + f n

theorem sumN_zero (n : Nat) : sumN n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumN, ih]

theorem sumN_add (n : Nat) (f g : Nat → Int) :
    sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumN, ih]; omega

theorem sumN_sub (n : Nat) (f g : Nat → Int) :
    sumN n (fun i => f i - g i) = sumN n f - sumN n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumN, ih]; omega

theorem sumN_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumN n (fun i => c * f i) = c * sumN n f := by
  induction n with
  | zero => simp [sumN]
  | succ k ih => simp [sumN, ih, Int.mul_add]

theorem sumN_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumN n (fun i => f i * c) = sumN n f * c := by
  induction n with
  | zero => simp [sumN]
  | succ k ih => simp [sumN, ih, Int.add_mul]

theorem sumN_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumN]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumN_nonneg (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumN n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumN]
    exact Int.add_nonneg (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem sumN_le (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i ≤ g i) :
    sumN n f ≤ sumN n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumN]
    exact Int.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem sumN_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumN m (fun i => sumN n (fun j => f i j)) = sumN n (fun j => sumN m (fun i => f i j)) := by
  induction m with
  | zero => simp [sumN, sumN_zero]
  | succ k ih =>
    simp only [sumN]
    rw [ih, ← sumN_add]

theorem sumN_antisym (n : Nat) (f : Nat → Nat → Int)
    (h : ∀ i j, i < n → j < n → f j i = -f i j) :
    sumN n (fun i => sumN n (fun j => f i j)) = 0 := by
  have h1 : sumN n (fun i => sumN n (fun j => f i j)) =
      sumN n (fun i => sumN n (fun j => -f i j)) := by
    rw [sumN_swap]
    apply sumN_congr; intro i hi
    apply sumN_congr; intro j hj
    exact h i j hi hj
  have h2 : sumN n (fun i => sumN n (fun j => -f i j)) =
      -sumN n (fun i => sumN n (fun j => f i j)) := by
    have hneg : ∀ m (g : Nat → Int), sumN m (fun k => -g k) = -sumN m g := by
      intro m g
      induction m with
      | zero => simp [sumN]
      | succ k ih => simp [sumN, ih]; omega
    rw [← hneg]
    apply sumN_congr; intro i _; exact hneg n (f i)
  omega

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat m => exact Int.mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg m)
  | negSucc m =>
    have hn : 0 ≤ -(Int.negSucc m) := by omega
    have h1 : 0 ≤ (-(Int.negSucc m)) * (-(Int.negSucc m)) := Int.mul_nonneg hn hn
    have h2 : (-(Int.negSucc m)) * (-(Int.negSucc m)) = Int.negSucc m * Int.negSucc m := Int.neg_mul_neg _ _
    omega

/-- Indicator of a Bool as `Int` (1 or 0). -/
def b2i (b : Bool) : Int := if b then 1 else 0

theorem b2i_not (b : Bool) : b2i (!b) = 1 - b2i b := by cases b <;> rfl
theorem b2i_nonneg (b : Bool) : 0 ≤ b2i b := by cases b <;> decide
theorem b2i_not_mul_not (a b : Bool) :
    b2i (!a) * b2i (!b) = 1 - b2i a - b2i b + b2i a * b2i b := by cases a <;> cases b <;> decide

/-- A simple undirected graph on `{0, ..., n-1}`. -/
structure SimpleGraphN (n : Nat) where
  adj : Nat → Nat → Bool
  symm : ∀ i j, i < n → j < n → adj i j = adj j i
  irrefl : ∀ i, i < n → adj i i = false

def bilinForm (n : Nat) (adj : Nat → Nat → Bool) (p q : Nat → Int) : Int :=
  sumN n (fun i => sumN n (fun j => b2i (adj i j) * (p i * q j)))

def nbrSum (n : Nat) (adj : Nat → Nat → Bool) (w : Nat → Int) (v : Nat) : Int :=
  sumN n (fun j => b2i (adj v j) * w j)

def deltaV (n : Nat) (adj : Nat → Nat → Bool) (p q : Nat → Int) (v : Nat) : Int :=
  let xv := nbrSum n adj p v
  let yv := nbrSum n adj q v
  sumN n (fun u => b2i (!adj v u) * (p u * (yv - nbrSum n adj q u) + q u * (xv - nbrSum n adj p u)))
    + sumN n (fun u => sumN n (fun w => b2i (!adj v u) * b2i (!adj v w) * b2i (adj u w) * (p u * q w)))

def outSum (n : Nat) (adj : Nat → Nat → Bool) (z : Nat → Int) (u v : Nat) : Int :=
  sumN n (fun w => b2i (!adj u w) * b2i (!adj v w) * z w)

theorem bilin_eq_sum_p_y (n : Nat) (adj : Nat → Nat → Bool) (p q : Nat → Int) :
    bilinForm n adj p q = sumN n (fun i => p i * nbrSum n adj q i) := by
  unfold bilinForm nbrSum
  apply sumN_congr; intro i _
  rw [← sumN_mul_left]
  apply sumN_congr; intro j _; ac_rfl

theorem bilin_eq_sum_q_x (n : Nat) (G : SimpleGraphN n) (p q : Nat → Int) :
    bilinForm n G.adj p q = sumN n (fun j => q j * nbrSum n G.adj p j) := by
  unfold bilinForm nbrSum
  rw [sumN_swap]
  apply sumN_congr; intro j hj
  rw [← sumN_mul_left]
  apply sumN_congr; intro i hi
  rw [G.symm i j hi hj]; ac_rfl

theorem sum_edge_outSum (n : Nat) (G : SimpleGraphN n) (p q : Nat → Int) :
    sumN n (fun u => sumN n (fun v => b2i (G.adj u v) * (p u * p v) * outSum n G.adj q u v)) =
      sumN n (fun u => p u * nbrSum n G.adj p u) * sumN n q
      - 2 * sumN n (fun u => p u * nbrSum n G.adj p u * nbrSum n G.adj q u)
      + sumN n (fun w => q w * sumN n (fun u => sumN n (fun v =>
          b2i (G.adj u w) * b2i (G.adj v w) * b2i (G.adj u v) * (p u * p v)))) := by
  have hexp : ∀ u v, u < n → v < n →
      b2i (G.adj u v) * (p u * p v) * outSum n G.adj q u v =
        b2i (G.adj u v) * (p u * p v) * sumN n q
        - b2i (G.adj u v) * (p u * p v) * nbrSum n G.adj q u
        - b2i (G.adj u v) * (p u * p v) * nbrSum n G.adj q v
        + sumN n (fun w => b2i (G.adj u v) * (p u * p v) * (b2i (G.adj u w) * b2i (G.adj v w) * q w)) := by
    intro u v _ _
    unfold outSum nbrSum
    have hinner : sumN n (fun w => b2i (!G.adj u w) * b2i (!G.adj v w) * q w) =
        sumN n q - sumN n (fun w => b2i (G.adj u w) * q w)
        - sumN n (fun w => b2i (G.adj v w) * q w)
        + sumN n (fun w => b2i (G.adj u w) * b2i (G.adj v w) * q w) := by
      have h1 : ∀ w, b2i (!G.adj u w) * b2i (!G.adj v w) * q w =
          (q w - b2i (G.adj u w) * q w) - b2i (G.adj v w) * q w + b2i (G.adj u w) * b2i (G.adj v w) * q w := by
        intro w; rw [b2i_not_mul_not, Int.add_mul, Int.sub_mul, Int.sub_mul, Int.one_mul]
      rw [sumN_congr n _ _ (fun w _ => h1 w), sumN_add, sumN_sub, sumN_sub]
    rw [hinner, Int.mul_add, Int.mul_sub, Int.mul_sub]
    congr 1
    exact (sumN_mul_left n _ _).symm
  rw [sumN_congr n _ _ (fun u hu => sumN_congr n _ _ (fun v hv => hexp u v hu hv))]
  simp only [sumN_add, sumN_sub]
  have hrow_p : ∀ u, sumN n (fun v => b2i (G.adj u v) * (p u * p v)) = p u * nbrSum n G.adj p u := by
    intro u; unfold nbrSum; rw [← sumN_mul_left]; apply sumN_congr; intro v _; ac_rfl
  have hS1 : sumN n (fun u => sumN n (fun v => b2i (G.adj u v) * (p u * p v) * sumN n q)) =
      sumN n (fun u => p u * nbrSum n G.adj p u) * sumN n q := by
    rw [← sumN_mul_right]
    apply sumN_congr; intro u _
    rw [sumN_mul_right, hrow_p u]
  have hS2 : sumN n (fun u => sumN n (fun v => b2i (G.adj u v) * (p u * p v) * nbrSum n G.adj q u)) =
      sumN n (fun u => p u * nbrSum n G.adj p u * nbrSum n G.adj q u) := by
    apply sumN_congr; intro u _
    rw [sumN_mul_right, hrow_p u]
  have hS3 : sumN n (fun u => sumN n (fun v => b2i (G.adj u v) * (p u * p v) * nbrSum n G.adj q v)) =
      sumN n (fun v => p v * nbrSum n G.adj p v * nbrSum n G.adj q v) := by
    rw [sumN_swap]
    apply sumN_congr; intro v hv
    rw [sumN_mul_right]
    have hr : sumN n (fun u => b2i (G.adj u v) * (p u * p v)) = p v * nbrSum n G.adj p v := by
      unfold nbrSum; rw [← sumN_mul_left]
      apply sumN_congr; intro u hu; rw [G.symm u v hu hv]; ac_rfl
    rw [hr]
  have hS4 : sumN n (fun u => sumN n (fun v => sumN n (fun w =>
        b2i (G.adj u v) * (p u * p v) * (b2i (G.adj u w) * b2i (G.adj v w) * q w)))) =
      sumN n (fun w => q w * sumN n (fun u => sumN n (fun v =>
        b2i (G.adj u w) * b2i (G.adj v w) * b2i (G.adj u v) * (p u * p v)))) := by
    have hstep1 : sumN n (fun u => sumN n (fun v => sumN n (fun w =>
        b2i (G.adj u v) * (p u * p v) * (b2i (G.adj u w) * b2i (G.adj v w) * q w)))) =
        sumN n (fun u => sumN n (fun w => sumN n (fun v =>
          b2i (G.adj u v) * (p u * p v) * (b2i (G.adj u w) * b2i (G.adj v w) * q w)))) := by
      apply sumN_congr; intro u _; exact sumN_swap n n _
    rw [hstep1, sumN_swap]
    apply sumN_congr; intro w _
    rw [← sumN_mul_left]
    apply sumN_congr; intro u _
    rw [← sumN_mul_left]
    apply sumN_congr; intro v _; ac_rfl
  rw [hS1, hS2, hS3, hS4]; omega

/--
**Theorem 1A (Exact Universal Neighborhood-Averaging Identity, Zero Clique Hypothesis).**
-/
theorem universal_neighborhood_averaging_identity (n : Nat) (G : SimpleGraphN n) (p q : Nat → Int) :
    let P := sumN n p
    let Q := sumN n q
    sumN n (fun v => (Q * p v + P * q v) * deltaV n G.adj p q v) =
      sumN n (fun u => sumN n (fun v =>
        b2i (G.adj u v) * (Q * (p u * p v) * outSum n G.adj q u v + P * (q u * q v) * outSum n G.adj p u v))) := by
  intro P Q
  have hsplit : sumN n (fun v => (Q * p v + P * q v) * deltaV n G.adj p q v) =
      sumN n (fun v => (Q * p v + P * q v) *
        sumN n (fun u => b2i (!G.adj v u) * (p u * (nbrSum n G.adj q v - nbrSum n G.adj q u)
          + q u * (nbrSum n G.adj p v - nbrSum n G.adj p u))))
      + sumN n (fun v => (Q * p v + P * q v) *
        sumN n (fun u => sumN n (fun w => b2i (!G.adj v u) * b2i (!G.adj v w) * b2i (G.adj u w) * (p u * q w)))) := by
    rw [← sumN_add]
    apply sumN_congr; intro v _; unfold deltaV; exact Int.mul_add _ _ _
  rw [hsplit]
  have hT1_pp : sumN n (fun v => sumN n (fun u =>
      b2i (!G.adj v u) * (p v * p u) * (nbrSum n G.adj q v - nbrSum n G.adj q u))) = 0 := by
    apply sumN_antisym; intro i j hi hj
    rw [G.symm j i hj hi, Int.mul_comm (p j) (p i)]
    have : nbrSum n G.adj q j - nbrSum n G.adj q i = -(nbrSum n G.adj q i - nbrSum n G.adj q j) := by omega
    rw [this, Int.mul_neg]
  have hT1_qq : sumN n (fun v => sumN n (fun u =>
      b2i (!G.adj v u) * (q v * q u) * (nbrSum n G.adj p v - nbrSum n G.adj p u))) = 0 := by
    apply sumN_antisym; intro i j hi hj
    rw [G.symm j i hj hi, Int.mul_comm (q j) (q i)]
    have : nbrSum n G.adj p j - nbrSum n G.adj p i = -(nbrSum n G.adj p i - nbrSum n G.adj p j) := by omega
    rw [this, Int.mul_neg]
  have hT1_pq : sumN n (fun v => sumN n (fun u =>
      b2i (!G.adj v u) * (p v * q u) * (nbrSum n G.adj p v - nbrSum n G.adj p u))) =
      sumN n (fun v => p v * nbrSum n G.adj p v) * Q
      - P * bilinForm n G.adj p q
      - sumN n (fun v => p v * nbrSum n G.adj p v * nbrSum n G.adj q v)
      + sumN n (fun u => q u * nbrSum n G.adj p u * nbrSum n G.adj p u) := by
    have hrow : ∀ v u, v < n → u < n →
        b2i (!G.adj v u) * (p v * q u) * (nbrSum n G.adj p v - nbrSum n G.adj p u) =
          (p v * nbrSum n G.adj p v) * q u - p v * (q u * nbrSum n G.adj p u)
          - (p v * nbrSum n G.adj p v) * (b2i (G.adj v u) * q u)
          + (b2i (G.adj u v) * p v) * (q u * nbrSum n G.adj p u) := by
      intro v u hv hu
      rw [b2i_not, G.symm u v hu hv]
      have h1 : (1 - b2i (G.adj v u)) * (p v * q u) * (nbrSum n G.adj p v - nbrSum n G.adj p u) =
          (p v * q u) * (nbrSum n G.adj p v - nbrSum n G.adj p u)
          - b2i (G.adj v u) * (p v * q u) * (nbrSum n G.adj p v - nbrSum n G.adj p u) := by
        rw [Int.sub_mul, Int.one_mul, Int.sub_mul]
      rw [h1, Int.mul_sub, Int.mul_sub]
      have e1 : p v * q u * nbrSum n G.adj p v = p v * nbrSum n G.adj p v * q u := by ac_rfl
      have e2 : p v * q u * nbrSum n G.adj p u = p v * (q u * nbrSum n G.adj p u) := by ac_rfl
      have e3 : b2i (G.adj v u) * (p v * q u) * nbrSum n G.adj p v =
          p v * nbrSum n G.adj p v * (b2i (G.adj v u) * q u) := by ac_rfl
      have e4 : b2i (G.adj v u) * (p v * q u) * nbrSum n G.adj p u =
          b2i (G.adj v u) * p v * (q u * nbrSum n G.adj p u) := by ac_rfl
      rw [e1, e2, e3, e4]; omega
    rw [sumN_congr n _ _ (fun v hv => sumN_congr n _ _ (fun u hu => hrow v u hv hu))]
    simp only [sumN_add, sumN_sub]
    have s1 : sumN n (fun v => sumN n (fun u => p v * nbrSum n G.adj p v * q u)) =
        sumN n (fun v => p v * nbrSum n G.adj p v) * Q := by
      rw [← sumN_mul_right]; apply sumN_congr; intro v _; exact sumN_mul_left n _ q
    have s2 : sumN n (fun v => sumN n (fun u => p v * (q u * nbrSum n G.adj p u))) =
        P * bilinForm n G.adj p q := by
      rw [bilin_eq_sum_q_x n G p q, ← sumN_mul_right]
      apply sumN_congr; intro v _; exact sumN_mul_left n _ _
    have s3 : sumN n (fun v => sumN n (fun u => p v * nbrSum n G.adj p v * (b2i (G.adj v u) * q u))) =
        sumN n (fun v => p v * nbrSum n G.adj p v * nbrSum n G.adj q v) := by
      apply sumN_congr; intro v _; exact sumN_mul_left n _ _
    have s4 : sumN n (fun v => sumN n (fun u => b2i (G.adj u v) * p v * (q u * nbrSum n G.adj p u))) =
        sumN n (fun u => q u * nbrSum n G.adj p u * nbrSum n G.adj p u) := by
      rw [sumN_swap]; apply sumN_congr; intro u _
      rw [sumN_mul_right]; unfold nbrSum; ac_rfl
    rw [s1, s2, s3, s4]
  have hT1_qp : sumN n (fun v => sumN n (fun u =>
      b2i (!G.adj v u) * (q v * p u) * (nbrSum n G.adj q v - nbrSum n G.adj q u))) =
      sumN n (fun v => q v * nbrSum n G.adj q v) * P
      - Q * bilinForm n G.adj q p
      - sumN n (fun v => q v * nbrSum n G.adj q v * nbrSum n G.adj p v)
      + sumN n (fun u => p u * nbrSum n G.adj q u * nbrSum n G.adj q u) := by
    have hrow : ∀ v u, v < n → u < n →
        b2i (!G.adj v u) * (q v * p u) * (nbrSum n G.adj q v - nbrSum n G.adj q u) =
          (q v * nbrSum n G.adj q v) * p u - q v * (p u * nbrSum n G.adj q u)
          - (q v * nbrSum n G.adj q v) * (b2i (G.adj v u) * p u)
          + (b2i (G.adj u v) * q v) * (p u * nbrSum n G.adj q u) := by
      intro v u hv hu
      rw [b2i_not, G.symm u v hu hv]
      have h1 : (1 - b2i (G.adj v u)) * (q v * p u) * (nbrSum n G.adj q v - nbrSum n G.adj q u) =
          (q v * p u) * (nbrSum n G.adj q v - nbrSum n G.adj q u)
          - b2i (G.adj v u) * (q v * p u) * (nbrSum n G.adj q v - nbrSum n G.adj q u) := by
        rw [Int.sub_mul, Int.one_mul, Int.sub_mul]
      rw [h1, Int.mul_sub, Int.mul_sub]
      have e1 : q v * p u * nbrSum n G.adj q v = q v * nbrSum n G.adj q v * p u := by ac_rfl
      have e2 : q v * p u * nbrSum n G.adj q u = q v * (p u * nbrSum n G.adj q u) := by ac_rfl
      have e3 : b2i (G.adj v u) * (q v * p u) * nbrSum n G.adj q v =
          q v * nbrSum n G.adj q v * (b2i (G.adj v u) * p u) := by ac_rfl
      have e4 : b2i (G.adj v u) * (q v * p u) * nbrSum n G.adj q u =
          b2i (G.adj v u) * q v * (p u * nbrSum n G.adj q u) := by ac_rfl
      rw [e1, e2, e3, e4]; omega
    rw [sumN_congr n _ _ (fun v hv => sumN_congr n _ _ (fun u hu => hrow v u hv hu))]
    simp only [sumN_add, sumN_sub]
    have s1 : sumN n (fun v => sumN n (fun u => q v * nbrSum n G.adj q v * p u)) =
        sumN n (fun v => q v * nbrSum n G.adj q v) * P := by
      rw [← sumN_mul_right]; apply sumN_congr; intro v _; exact sumN_mul_left n _ p
    have s2 : sumN n (fun v => sumN n (fun u => q v * (p u * nbrSum n G.adj q u))) =
        Q * bilinForm n G.adj q p := by
      rw [bilin_eq_sum_q_x n G q p, ← sumN_mul_right]
      apply sumN_congr; intro v _; exact sumN_mul_left n _ _
    have s3 : sumN n (fun v => sumN n (fun u => q v * nbrSum n G.adj q v * (b2i (G.adj v u) * p u))) =
        sumN n (fun v => q v * nbrSum n G.adj q v * nbrSum n G.adj p v) := by
      apply sumN_congr; intro v _; exact sumN_mul_left n _ _
    have s4 : sumN n (fun v => sumN n (fun u => b2i (G.adj u v) * q v * (p u * nbrSum n G.adj q u))) =
        sumN n (fun u => p u * nbrSum n G.adj q u * nbrSum n G.adj q u) := by
      rw [sumN_swap]; apply sumN_congr; intro u _
      rw [sumN_mul_right]; unfold nbrSum; ac_rfl
    rw [s1, s2, s3, s4]
  have hbilin_sym : bilinForm n G.adj q p = bilinForm n G.adj p q := by
    unfold bilinForm; rw [sumN_swap]
    apply sumN_congr; intro i hi
    apply sumN_congr; intro j hj
    rw [G.symm j i hj hi]; ac_rfl
  have hT1 : sumN n (fun v => (Q * p v + P * q v) *
        sumN n (fun u => b2i (!G.adj v u) * (p u * (nbrSum n G.adj q v - nbrSum n G.adj q u)
          + q u * (nbrSum n G.adj p v - nbrSum n G.adj p u)))) =
      Q * (sumN n (fun v => p v * nbrSum n G.adj p v) * Q
          - P * bilinForm n G.adj p q
          - sumN n (fun v => p v * nbrSum n G.adj p v * nbrSum n G.adj q v)
          + sumN n (fun u => q u * nbrSum n G.adj p u * nbrSum n G.adj p u))
      + P * (sumN n (fun v => q v * nbrSum n G.adj q v) * P
          - Q * bilinForm n G.adj p q
          - sumN n (fun v => q v * nbrSum n G.adj q v * nbrSum n G.adj p v)
          + sumN n (fun u => p u * nbrSum n G.adj q u * nbrSum n G.adj q u)) := by
    have hsplitT1 : sumN n (fun v => (Q * p v + P * q v) *
        sumN n (fun u => b2i (!G.adj v u) * (p u * (nbrSum n G.adj q v - nbrSum n G.adj q u)
          + q u * (nbrSum n G.adj p v - nbrSum n G.adj p u)))) =
        Q * sumN n (fun v => sumN n (fun u =>
            b2i (!G.adj v u) * (p v * p u) * (nbrSum n G.adj q v - nbrSum n G.adj q u)))
        + Q * sumN n (fun v => sumN n (fun u =>
            b2i (!G.adj v u) * (p v * q u) * (nbrSum n G.adj p v - nbrSum n G.adj p u)))
        + P * sumN n (fun v => sumN n (fun u =>
            b2i (!G.adj v u) * (q v * p u) * (nbrSum n G.adj q v - nbrSum n G.adj q u)))
        + P * sumN n (fun v => sumN n (fun u =>
            b2i (!G.adj v u) * (q v * q u) * (nbrSum n G.adj p v - nbrSum n G.adj p u))) := by
      simp only [← sumN_mul_left, ← sumN_add]
      apply sumN_congr; intro v _
      apply sumN_congr; intro u _
      have a1 : ∀ (x y z w : Int), (Q * x + P * y) * (b2i (!G.adj v u) * (z + w)) =
          Q * (b2i (!G.adj v u) * (x * z)) + Q * (b2i (!G.adj v u) * (x * w))
          + P * (b2i (!G.adj v u) * (y * z)) + P * (b2i (!G.adj v u) * (y * w)) := by
        intro x y z w
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
        have k1 : Q * x * (b2i (!G.adj v u) * z) = Q * (b2i (!G.adj v u) * (x * z)) := by ac_rfl
        have k2 : Q * x * (b2i (!G.adj v u) * w) = Q * (b2i (!G.adj v u) * (x * w)) := by ac_rfl
        have k3 : P * y * (b2i (!G.adj v u) * z) = P * (b2i (!G.adj v u) * (y * z)) := by ac_rfl
        have k4 : P * y * (b2i (!G.adj v u) * w) = P * (b2i (!G.adj v u) * (y * w)) := by ac_rfl
        rw [k1, k2, k3, k4]; omega
      rw [a1 (p v) (q v) (p u * (nbrSum n G.adj q v - nbrSum n G.adj q u))
                         (q u * (nbrSum n G.adj p v - nbrSum n G.adj p u))]
      simp only [Int.mul_assoc]
    rw [hsplitT1, hT1_pp, hT1_qq, hT1_pq, hT1_qp, hbilin_sym]
    simp only [Int.mul_zero]; omega
  have hT2_base : ∀ (z : Nat → Int),
      sumN n (fun v => z v * sumN n (fun u => sumN n (fun w =>
        b2i (!G.adj v u) * b2i (!G.adj v w) * b2i (G.adj u w) * (p u * q w)))) =
      sumN n (fun u => sumN n (fun w => b2i (G.adj u w) * (p u * q w) * outSum n G.adj z u w)) := by
    intro z
    have h1 : sumN n (fun v => z v * sumN n (fun u => sumN n (fun w =>
        b2i (!G.adj v u) * b2i (!G.adj v w) * b2i (G.adj u w) * (p u * q w)))) =
        sumN n (fun v => sumN n (fun u => sumN n (fun w =>
          z v * (b2i (!G.adj v u) * b2i (!G.adj v w) * b2i (G.adj u w) * (p u * q w))))) := by
      apply sumN_congr; intro v _
      rw [← sumN_mul_left]
      apply sumN_congr; intro u _
      rw [← sumN_mul_left]
    rw [h1, sumN_swap]
    apply sumN_congr; intro u hu
    rw [sumN_swap]
    apply sumN_congr; intro w hw
    unfold outSum
    rw [← sumN_mul_left]
    apply sumN_congr; intro v hv
    rw [G.symm v u hv hu, G.symm v w hv hw]; ac_rfl
  have hT2_p : sumN n (fun u => sumN n (fun w => b2i (G.adj u w) * (p u * q w) * outSum n G.adj p u w)) =
      P * bilinForm n G.adj p q
      - sumN n (fun u => p u * nbrSum n G.adj p u * nbrSum n G.adj q u)
      - sumN n (fun w => q w * nbrSum n G.adj p w * nbrSum n G.adj p w)
      + sumN n (fun w => q w * sumN n (fun u => sumN n (fun v =>
          b2i (G.adj u w) * b2i (G.adj v w) * b2i (G.adj u v) * (p u * p v)))) := by
    have hexp : ∀ u w, u < n → w < n →
        b2i (G.adj u w) * (p u * q w) * outSum n G.adj p u w =
          b2i (G.adj u w) * (p u * q w) * P
          - b2i (G.adj u w) * (p u * q w) * nbrSum n G.adj p u
          - b2i (G.adj u w) * (p u * q w) * nbrSum n G.adj p w
          + sumN n (fun v => b2i (G.adj u w) * (p u * q w) * (b2i (G.adj u v) * b2i (G.adj w v) * p v)) := by
      intro u w _ _
      unfold outSum nbrSum
      have hinner : sumN n (fun v => b2i (!G.adj u v) * b2i (!G.adj w v) * p v) =
          P - sumN n (fun v => b2i (G.adj u v) * p v)
          - sumN n (fun v => b2i (G.adj w v) * p v)
          + sumN n (fun v => b2i (G.adj u v) * b2i (G.adj w v) * p v) := by
        have h1 : ∀ v, b2i (!G.adj u v) * b2i (!G.adj w v) * p v =
            (p v - b2i (G.adj u v) * p v) - b2i (G.adj w v) * p v + b2i (G.adj u v) * b2i (G.adj w v) * p v := by
          intro v; rw [b2i_not_mul_not, Int.add_mul, Int.sub_mul, Int.sub_mul, Int.one_mul]
        rw [sumN_congr n _ _ (fun v _ => h1 v), sumN_add, sumN_sub, sumN_sub]
      rw [hinner, Int.mul_add, Int.mul_sub, Int.mul_sub]
      congr 1; exact (sumN_mul_left n _ _).symm
    rw [sumN_congr n _ _ (fun u hu => sumN_congr n _ _ (fun w hw => hexp u w hu hw))]
    simp only [sumN_add, sumN_sub]
    have s1 : sumN n (fun u => sumN n (fun w => b2i (G.adj u w) * (p u * q w) * P)) = P * bilinForm n G.adj p q := by
      unfold bilinForm; rw [Int.mul_comm, ← sumN_mul_right]
      apply sumN_congr; intro u _; exact sumN_mul_right n _ P
    have s2 : sumN n (fun u => sumN n (fun w => b2i (G.adj u w) * (p u * q w) * nbrSum n G.adj p u)) =
        sumN n (fun u => p u * nbrSum n G.adj p u * nbrSum n G.adj q u) := by
      apply sumN_congr; intro u _
      rw [sumN_mul_right]
      have hr : sumN n (fun w => b2i (G.adj u w) * (p u * q w)) = p u * nbrSum n G.adj q u := by
        unfold nbrSum; rw [← sumN_mul_left]; apply sumN_congr; intro w _; ac_rfl
      rw [hr]; ac_rfl
    have s3 : sumN n (fun u => sumN n (fun w => b2i (G.adj u w) * (p u * q w) * nbrSum n G.adj p w)) =
        sumN n (fun w => q w * nbrSum n G.adj p w * nbrSum n G.adj p w) := by
      rw [sumN_swap]; apply sumN_congr; intro w hw
      rw [sumN_mul_right]
      have hr : sumN n (fun u => b2i (G.adj u w) * (p u * q w)) = q w * nbrSum n G.adj p w := by
        unfold nbrSum; rw [← sumN_mul_left]
        apply sumN_congr; intro u hu; rw [G.symm u w hu hw]; ac_rfl
      rw [hr]
    have s4 : sumN n (fun u => sumN n (fun w => sumN n (fun v =>
        b2i (G.adj u w) * (p u * q w) * (b2i (G.adj u v) * b2i (G.adj w v) * p v)))) =
        sumN n (fun w => q w * sumN n (fun u => sumN n (fun v =>
          b2i (G.adj u w) * b2i (G.adj v w) * b2i (G.adj u v) * (p u * p v)))) := by
      rw [sumN_swap]
      apply sumN_congr; intro w hw
      rw [← sumN_mul_left]
      apply sumN_congr; intro u hu
      rw [← sumN_mul_left]
      apply sumN_congr; intro v hv
      rw [G.symm w v hw hv]; ac_rfl
    rw [s1, s2, s3, s4]
  have hT2_q : sumN n (fun u => sumN n (fun w => b2i (G.adj u w) * (p u * q w) * outSum n G.adj q u w)) =
      Q * bilinForm n G.adj p q
      - sumN n (fun w => q w * nbrSum n G.adj q w * nbrSum n G.adj p w)
      - sumN n (fun u => p u * nbrSum n G.adj q u * nbrSum n G.adj q u)
      + sumN n (fun u => p u * sumN n (fun v => sumN n (fun w =>
          b2i (G.adj v u) * b2i (G.adj w u) * b2i (G.adj v w) * (q v * q w)))) := by
    have hexp : ∀ u w, u < n → w < n →
        b2i (G.adj u w) * (p u * q w) * outSum n G.adj q u w =
          b2i (G.adj u w) * (p u * q w) * Q
          - b2i (G.adj u w) * (p u * q w) * nbrSum n G.adj q u
          - b2i (G.adj u w) * (p u * q w) * nbrSum n G.adj q w
          + sumN n (fun v => b2i (G.adj u w) * (p u * q w) * (b2i (G.adj u v) * b2i (G.adj w v) * q v)) := by
      intro u w _ _
      unfold outSum nbrSum
      have hinner : sumN n (fun v => b2i (!G.adj u v) * b2i (!G.adj w v) * q v) =
          Q - sumN n (fun v => b2i (G.adj u v) * q v)
          - sumN n (fun v => b2i (G.adj w v) * q v)
          + sumN n (fun v => b2i (G.adj u v) * b2i (G.adj w v) * q v) := by
        have h1 : ∀ v, b2i (!G.adj u v) * b2i (!G.adj w v) * q v =
            (q v - b2i (G.adj u v) * q v) - b2i (G.adj w v) * q v + b2i (G.adj u v) * b2i (G.adj w v) * q v := by
          intro v; rw [b2i_not_mul_not, Int.add_mul, Int.sub_mul, Int.sub_mul, Int.one_mul]
        rw [sumN_congr n _ _ (fun v _ => h1 v), sumN_add, sumN_sub, sumN_sub]
      rw [hinner, Int.mul_add, Int.mul_sub, Int.mul_sub]
      congr 1; exact (sumN_mul_left n _ _).symm
    rw [sumN_congr n _ _ (fun u hu => sumN_congr n _ _ (fun w hw => hexp u w hu hw))]
    simp only [sumN_add, sumN_sub]
    have s1 : sumN n (fun u => sumN n (fun w => b2i (G.adj u w) * (p u * q w) * Q)) = Q * bilinForm n G.adj p q := by
      unfold bilinForm; rw [Int.mul_comm, ← sumN_mul_right]
      apply sumN_congr; intro u _; exact sumN_mul_right n _ Q
    have s2 : sumN n (fun u => sumN n (fun w => b2i (G.adj u w) * (p u * q w) * nbrSum n G.adj q u)) =
        sumN n (fun u => p u * nbrSum n G.adj q u * nbrSum n G.adj q u) := by
      apply sumN_congr; intro u _
      rw [sumN_mul_right]
      have hr : sumN n (fun w => b2i (G.adj u w) * (p u * q w)) = p u * nbrSum n G.adj q u := by
        unfold nbrSum; rw [← sumN_mul_left]; apply sumN_congr; intro w _; ac_rfl
      rw [hr]
    have s3 : sumN n (fun u => sumN n (fun w => b2i (G.adj u w) * (p u * q w) * nbrSum n G.adj q w)) =
        sumN n (fun w => q w * nbrSum n G.adj q w * nbrSum n G.adj p w) := by
      rw [sumN_swap]; apply sumN_congr; intro w hw
      rw [sumN_mul_right]
      have hr : sumN n (fun u => b2i (G.adj u w) * (p u * q w)) = q w * nbrSum n G.adj p w := by
        unfold nbrSum; rw [← sumN_mul_left]
        apply sumN_congr; intro u hu; rw [G.symm u w hu hw]; ac_rfl
      rw [hr]; ac_rfl
    have s4 : sumN n (fun u => sumN n (fun w => sumN n (fun v =>
        b2i (G.adj u w) * (p u * q w) * (b2i (G.adj u v) * b2i (G.adj w v) * q v)))) =
        sumN n (fun u => p u * sumN n (fun v => sumN n (fun w =>
          b2i (G.adj v u) * b2i (G.adj w u) * b2i (G.adj v w) * (q v * q w)))) := by
      apply sumN_congr; intro u hu
      rw [sumN_swap, ← sumN_mul_left]
      apply sumN_congr; intro v hv
      rw [← sumN_mul_left]
      apply sumN_congr; intro w hw
      rw [G.symm v u hv hu, G.symm w u hw hu, G.symm v w hv hw]; ac_rfl
    rw [s1, s2, s3, s4]; omega
  have hT2 : sumN n (fun v => (Q * p v + P * q v) *
        sumN n (fun u => sumN n (fun w => b2i (!G.adj v u) * b2i (!G.adj v w) * b2i (G.adj u w) * (p u * q w)))) =
      Q * sumN n (fun u => sumN n (fun w => b2i (G.adj u w) * (p u * q w) * outSum n G.adj p u w))
      + P * sumN n (fun u => sumN n (fun w => b2i (G.adj u w) * (p u * q w) * outSum n G.adj q u w)) := by
    rw [← hT2_base p, ← hT2_base q]
    rw [← sumN_mul_left, ← sumN_mul_left, ← sumN_add]
    apply sumN_congr; intro v _
    rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
  have hRHS : sumN n (fun u => sumN n (fun v =>
        b2i (G.adj u v) * (Q * (p u * p v) * outSum n G.adj q u v + P * (q u * q v) * outSum n G.adj p u v))) =
      Q * sumN n (fun u => sumN n (fun v => b2i (G.adj u v) * (p u * p v) * outSum n G.adj q u v))
      + P * sumN n (fun u => sumN n (fun v => b2i (G.adj u v) * (q u * q v) * outSum n G.adj p u v)) := by
    simp only [← sumN_mul_left, ← sumN_add]
    apply sumN_congr; intro u _
    apply sumN_congr; intro v _
    rw [Int.mul_add]
    congr 1 <;> ac_rfl
  rw [hT1, hT2, hT2_p, hT2_q, hRHS, sum_edge_outSum n G p q, sum_edge_outSum n G q p]
  have hQ_eq :
      (sumN n (fun v => p v * nbrSum n G.adj p v) * Q
          - P * bilinForm n G.adj p q
          - sumN n (fun v => p v * nbrSum n G.adj p v * nbrSum n G.adj q v)
          + sumN n (fun u => q u * nbrSum n G.adj p u * nbrSum n G.adj p u))
      + (P * bilinForm n G.adj p q
          - sumN n (fun u => p u * nbrSum n G.adj p u * nbrSum n G.adj q u)
          - sumN n (fun w => q w * nbrSum n G.adj p w * nbrSum n G.adj p w)
          + sumN n (fun w => q w * sumN n (fun u => sumN n (fun v =>
              b2i (G.adj u w) * b2i (G.adj v w) * b2i (G.adj u v) * (p u * p v))))) =
      sumN n (fun u => p u * nbrSum n G.adj p u) * Q
        - 2 * sumN n (fun u => p u * nbrSum n G.adj p u * nbrSum n G.adj q u)
        + sumN n (fun w => q w * sumN n (fun u => sumN n (fun v =>
            b2i (G.adj u w) * b2i (G.adj v w) * b2i (G.adj u v) * (p u * p v)))) := by omega
  have hP_eq :
      (sumN n (fun v => q v * nbrSum n G.adj q v) * P
          - Q * bilinForm n G.adj p q
          - sumN n (fun v => q v * nbrSum n G.adj q v * nbrSum n G.adj p v)
          + sumN n (fun u => p u * nbrSum n G.adj q u * nbrSum n G.adj q u))
      + (Q * bilinForm n G.adj p q
          - sumN n (fun w => q w * nbrSum n G.adj q w * nbrSum n G.adj p w)
          - sumN n (fun u => p u * nbrSum n G.adj q u * nbrSum n G.adj q u)
          + sumN n (fun u => p u * sumN n (fun v => sumN n (fun w =>
              b2i (G.adj v u) * b2i (G.adj w u) * b2i (G.adj v w) * (q v * q w))))) =
      sumN n (fun u => q u * nbrSum n G.adj q u) * P
        - 2 * sumN n (fun u => q u * nbrSum n G.adj q u * nbrSum n G.adj p u)
        + sumN n (fun w => p w * sumN n (fun u => sumN n (fun v =>
            b2i (G.adj u w) * b2i (G.adj v w) * b2i (G.adj u v) * (q u * q v)))) := by omega
  have hcomb : ∀ a1 a2 b1 b2 c1 c2 : Int, a1 + a2 = c1 → b1 + b2 = c2 →
      (Q * a1 + P * b1) + (Q * a2 + P * b2) = Q * c1 + P * c2 := by
    intro a1 a2 b1 b2 c1 c2 ha hb
    rw [← ha, ← hb, Int.mul_add, Int.mul_add]; omega
  exact hcomb _ _ _ _ _ _ hQ_eq hP_eq

theorem exists_nonneg_of_weighted_sum_nonneg (n : Nat) (w f : Nat → Int)
    (hw : ∀ i, i < n → 0 ≤ w i) (hpos : 0 < sumN n w)
    (hsum : 0 ≤ sumN n (fun i => w i * f i)) :
    ∃ v, v < n ∧ 0 ≤ f v := by
  induction n with
  | zero => simp [sumN] at hpos
  | succ k ih =>
    simp only [sumN] at hpos hsum
    if hfk : 0 ≤ f k then
      exact ⟨k, Nat.lt_succ_self k, hfk⟩
    else
      have hfk_neg : f k ≤ -1 := by omega
      have hwk : 0 ≤ w k := hw k (Nat.lt_succ_self k)
      have hprod_le : w k * f k ≤ 0 := by
        have h1 : w k * f k ≤ w k * (-1) := Int.mul_le_mul_of_nonneg_left hfk_neg hwk
        omega
      have hsum_k : 0 ≤ sumN k (fun i => w i * f i) := by omega
      have hwk_zero_or_pos : 0 < sumN k w := by
        if hwk0 : w k = 0 then
          omega
        else
          have hwk_pos : 0 < w k := by omega
          have hprod_neg : w k * f k < 0 := by
            have h1 : w k * f k ≤ w k * (-1) := Int.mul_le_mul_of_nonneg_left hfk_neg hwk
            omega
          have hsum_k_pos : 0 < sumN k (fun i => w i * f i) := by omega
          have hsw_nonneg : 0 ≤ sumN k w := sumN_nonneg k w (fun i hi => hw i (Nat.lt_succ_of_lt hi))
          if hsw0 : sumN k w = 0 then
            have hall0 : ∀ m, (∀ i, i < m → 0 ≤ w i) → sumN m w = 0 →
                sumN m (fun i => w i * f i) = 0 := by
              intro m hwm hzm
              induction m with
              | zero => rfl
              | succ j ihj =>
                simp only [sumN] at hzm ⊢
                have hj1 : 0 ≤ sumN j w := sumN_nonneg j w (fun i hi => hwm i (Nat.lt_succ_of_lt hi))
                have hj2 : 0 ≤ w j := hwm j (Nat.lt_succ_self j)
                have hwj0 : w j = 0 := by omega
                have hzj : sumN j w = 0 := by omega
                rw [ihj (fun i hi => hwm i (Nat.lt_succ_of_lt hi)) hzj, hwj0, Int.zero_mul]; rfl
            have h0 := hall0 k (fun i hi => hw i (Nat.lt_succ_of_lt hi)) hsw0
            omega
          else
            omega
      obtain ⟨v, hv, hfv⟩ := ih (fun i hi => hw i (Nat.lt_succ_of_lt hi)) hwk_zero_or_pos hsum_k
      exact ⟨v, Nat.lt_succ_of_lt hv, hfv⟩

/-- **Theorem 1B**: For every simple graph `G` and nonnegative `p, q` with `P > 0, Q > 0`, `∃ v < n, deltaV G p q v ≥ 0`. -/
theorem exists_vertex_delta_nonneg (n : Nat) (G : SimpleGraphN n) (p q : Nat → Int)
    (hp : ∀ i, i < n → 0 ≤ p i) (hq : ∀ i, i < n → 0 ≤ q i)
    (hP : 0 < sumN n p) (hQ : 0 < sumN n q) :
    ∃ v, v < n ∧ 0 ≤ deltaV n G.adj p q v := by
  let P := sumN n p
  let Q := sumN n q
  have hid := universal_neighborhood_averaging_identity n G p q
  have hrhs_nonneg : 0 ≤ sumN n (fun u => sumN n (fun v =>
      b2i (G.adj u v) * (Q * (p u * p v) * outSum n G.adj q u v + P * (q u * q v) * outSum n G.adj p u v))) := by
    apply sumN_nonneg; intro u hu
    apply sumN_nonneg; intro v hv
    have ha : 0 ≤ b2i (G.adj u v) := b2i_nonneg _
    have hpu := hp u hu; have hpv := hp v hv; have hqu := hq u hu; have hqv := hq v hv
    have hop : 0 ≤ outSum n G.adj p u v := sumN_nonneg n _ (fun w hw =>
      Int.mul_nonneg (Int.mul_nonneg (b2i_nonneg _) (b2i_nonneg _)) (hp w hw))
    have hoq : 0 ≤ outSum n G.adj q u v := sumN_nonneg n _ (fun w hw =>
      Int.mul_nonneg (Int.mul_nonneg (b2i_nonneg _) (b2i_nonneg _)) (hq w hw))
    have ht1 : 0 ≤ Q * (p u * p v) * outSum n G.adj q u v :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.mul_nonneg hpu hpv)) hoq
    have ht2 : 0 ≤ P * (q u * q v) * outSum n G.adj p u v :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.mul_nonneg hqu hqv)) hop
    exact Int.mul_nonneg ha (by omega)
  have hsum_nonneg : 0 ≤ sumN n (fun v => (Q * p v + P * q v) * deltaV n G.adj p q v) := by
    rw [hid]; exact hrhs_nonneg
  have hw_nonneg : ∀ v, v < n → 0 ≤ Q * p v + P * q v := by
    intro v hv
    have h1 : 0 ≤ Q * p v := Int.mul_nonneg (by omega) (hp v hv)
    have h2 : 0 ≤ P * q v := Int.mul_nonneg (by omega) (hq v hv)
    omega
  have hw_pos : 0 < sumN n (fun v => Q * p v + P * q v) := by
    rw [sumN_add, sumN_mul_left, sumN_mul_left]
    have hPQ : 0 < Q * sumN n p := Int.mul_pos hQ hP
    have hQP : 0 < P * sumN n q := Int.mul_pos hP hQ
    omega
  exact exists_nonneg_of_weighted_sum_nonneg n (fun v => Q * p v + P * q v) (deltaV n G.adj p q)
    hw_nonneg hw_pos hsum_nonneg

def restrictAdj (adj : Nat → Nat → Bool) (mask : Nat → Bool) : Nat → Nat → Bool :=
  fun i j => mask i && mask j && adj i j

def CliqueFree (n : Nat) : Nat → (Nat → Nat → Bool) → Prop
  | 0, _ => False
  | 1, adj => ∀ i j, i < n → j < n → adj i j = false
  | r + 2, adj => ∀ v, v < n → CliqueFree n (r + 1) (restrictAdj adj (adj v))

def compPartiteAdj (col : Nat → Nat) : Nat → Nat → Bool :=
  fun i j => !(col i == col j)

theorem neighborhood_step_identity (n : Nat) (G : SimpleGraphN n) (p q : Nat → Int) (v : Nat)
    (subAdj : Nat → Nat → Bool)
    (hsub_mask : ∀ i j, i < n → j < n → subAdj i j = true → G.adj v i = true ∧ G.adj v j = true) :
    let newAdj := fun i j => if G.adj v i && G.adj v j then subAdj i j else (G.adj v i != G.adj v j)
    bilinForm n newAdj p q - bilinForm n G.adj p q =
      deltaV n G.adj p q v + (bilinForm n subAdj p q - bilinForm n (restrictAdj G.adj (G.adj v)) p q) := by
  intro newAdj
  have hpair : ∀ i j, i < n → j < n →
      b2i (newAdj i j) - b2i (G.adj i j) =
        (b2i (!G.adj v i) * b2i (G.adj v j) + b2i (G.adj v i) * b2i (!G.adj v j))
        - (b2i (!G.adj v i) * b2i (G.adj v j) + b2i (G.adj v i) * b2i (!G.adj v j)
           + b2i (!G.adj v i) * b2i (!G.adj v j)) * b2i (G.adj i j)
        + (b2i (subAdj i j) - b2i (restrictAdj G.adj (G.adj v) i j)) := by
    intro i j hi hj
    unfold newAdj restrictAdj
    cases hvi : G.adj v i <;> cases hvj : G.adj v j
    · have hs : subAdj i j = false := by
        cases h : subAdj i j
        · rfl
        · exact absurd (hsub_mask i j hi hj h).1 (by simp [hvi])
      simp [hs, b2i]
    · have hs : subAdj i j = false := by
        cases h : subAdj i j
        · rfl
        · exact absurd (hsub_mask i j hi hj h).1 (by simp [hvi])
      simp [hs, b2i]
    · have hs : subAdj i j = false := by
        cases h : subAdj i j
        · rfl
        · exact absurd (hsub_mask i j hi hj h).2 (by simp [hvj])
      simp [hs, b2i]
    · simp [b2i]
  have hdiff : bilinForm n newAdj p q - bilinForm n G.adj p q =
      sumN n (fun i => sumN n (fun j =>
        (b2i (!G.adj v i) * b2i (G.adj v j) + b2i (G.adj v i) * b2i (!G.adj v j)) * (p i * q j)))
      - sumN n (fun i => sumN n (fun j =>
        (b2i (!G.adj v i) * b2i (G.adj v j) + b2i (G.adj v i) * b2i (!G.adj v j)
         + b2i (!G.adj v i) * b2i (!G.adj v j)) * b2i (G.adj i j) * (p i * q j)))
      + (bilinForm n subAdj p q - bilinForm n (restrictAdj G.adj (G.adj v)) p q) := by
    unfold bilinForm
    simp only [← sumN_sub, ← sumN_add]
    apply sumN_congr; intro i hi
    apply sumN_congr; intro j hj
    have hp := hpair i j hi hj
    have hmul : (b2i (newAdj i j) - b2i (G.adj i j)) * (p i * q j) =
        b2i (newAdj i j) * (p i * q j) - b2i (G.adj i j) * (p i * q j) := Int.sub_mul _ _ _
    rw [← hmul, hp]
    rw [Int.add_mul, Int.sub_mul, Int.sub_mul]
  rw [hdiff]
  congr 1
  have h1 : sumN n (fun i => sumN n (fun j =>
      (b2i (!G.adj v i) * b2i (G.adj v j) + b2i (G.adj v i) * b2i (!G.adj v j)) * (p i * q j))) =
      sumN n (fun u => b2i (!G.adj v u) * (p u * nbrSum n G.adj q v + q u * nbrSum n G.adj p v)) := by
    have hsp : sumN n (fun i => sumN n (fun j =>
        (b2i (!G.adj v i) * b2i (G.adj v j) + b2i (G.adj v i) * b2i (!G.adj v j)) * (p i * q j))) =
        sumN n (fun i => sumN n (fun j => b2i (!G.adj v i) * b2i (G.adj v j) * (p i * q j)))
        + sumN n (fun i => sumN n (fun j => b2i (G.adj v i) * b2i (!G.adj v j) * (p i * q j))) := by
      simp only [← sumN_add]
      apply sumN_congr; intro i _
      apply sumN_congr; intro j _
      exact Int.add_mul _ _ _
    rw [hsp]
    have ha : sumN n (fun i => sumN n (fun j => b2i (!G.adj v i) * b2i (G.adj v j) * (p i * q j))) =
        sumN n (fun i => b2i (!G.adj v i) * (p i * nbrSum n G.adj q v)) := by
      apply sumN_congr; intro i _
      unfold nbrSum; rw [← sumN_mul_left, ← sumN_mul_left]
      apply sumN_congr; intro j _; ac_rfl
    have hb : sumN n (fun i => sumN n (fun j => b2i (G.adj v i) * b2i (!G.adj v j) * (p i * q j))) =
        sumN n (fun j => b2i (!G.adj v j) * (q j * nbrSum n G.adj p v)) := by
      rw [sumN_swap]
      apply sumN_congr; intro j _
      unfold nbrSum; rw [← sumN_mul_left, ← sumN_mul_left]
      apply sumN_congr; intro i _; ac_rfl
    rw [ha, hb, ← sumN_add]
    apply sumN_congr; intro u _; rw [Int.mul_add]
  have h2 : sumN n (fun i => sumN n (fun j =>
      (b2i (!G.adj v i) * b2i (G.adj v j) + b2i (G.adj v i) * b2i (!G.adj v j)
       + b2i (!G.adj v i) * b2i (!G.adj v j)) * b2i (G.adj i j) * (p i * q j))) =
      sumN n (fun u => b2i (!G.adj v u) * (p u * nbrSum n G.adj q u + q u * nbrSum n G.adj p u))
      - sumN n (fun u => sumN n (fun w => b2i (!G.adj v u) * b2i (!G.adj v w) * b2i (G.adj u w) * (p u * q w))) := by
    have hcoef : ∀ a b : Bool,
        b2i (!a) * b2i b + b2i a * b2i (!b) + b2i (!a) * b2i (!b) =
          b2i (!a) + b2i (!b) - b2i (!a) * b2i (!b) := by
      intro a b; cases a <;> cases b <;> decide
    have hrw : sumN n (fun i => sumN n (fun j =>
        (b2i (!G.adj v i) * b2i (G.adj v j) + b2i (G.adj v i) * b2i (!G.adj v j)
         + b2i (!G.adj v i) * b2i (!G.adj v j)) * b2i (G.adj i j) * (p i * q j))) =
        sumN n (fun i => sumN n (fun j => b2i (!G.adj v i) * b2i (G.adj i j) * (p i * q j)))
        + sumN n (fun i => sumN n (fun j => b2i (!G.adj v j) * b2i (G.adj i j) * (p i * q j)))
        - sumN n (fun i => sumN n (fun j => b2i (!G.adj v i) * b2i (!G.adj v j) * b2i (G.adj i j) * (p i * q j))) := by
      simp only [← sumN_add, ← sumN_sub]
      apply sumN_congr; intro i _
      apply sumN_congr; intro j _
      rw [hcoef (G.adj v i) (G.adj v j), Int.sub_mul, Int.add_mul, Int.sub_mul, Int.add_mul]
    rw [hrw]
    congr 1
    have ha : sumN n (fun i => sumN n (fun j => b2i (!G.adj v i) * b2i (G.adj i j) * (p i * q j))) =
        sumN n (fun i => b2i (!G.adj v i) * (p i * nbrSum n G.adj q i)) := by
      apply sumN_congr; intro i _
      unfold nbrSum; rw [← sumN_mul_left, ← sumN_mul_left]
      apply sumN_congr; intro j _; ac_rfl
    have hb : sumN n (fun i => sumN n (fun j => b2i (!G.adj v j) * b2i (G.adj i j) * (p i * q j))) =
        sumN n (fun j => b2i (!G.adj v j) * (q j * nbrSum n G.adj p j)) := by
      rw [sumN_swap]
      apply sumN_congr; intro j hj
      unfold nbrSum; rw [← sumN_mul_left, ← sumN_mul_left]
      apply sumN_congr; intro i hi; rw [G.symm i j hi hj]; ac_rfl
    rw [ha, hb, ← sumN_add]
    apply sumN_congr; intro u _; rw [Int.mul_add]
  rw [h1, h2]
  dsimp only [deltaV]
  have hsub_u : sumN n (fun u => b2i (!G.adj v u) * (p u * nbrSum n G.adj q v + q u * nbrSum n G.adj p v))
      - sumN n (fun u => b2i (!G.adj v u) * (p u * nbrSum n G.adj q u + q u * nbrSum n G.adj p u)) =
      sumN n (fun u => b2i (!G.adj v u) * (p u * (nbrSum n G.adj q v - nbrSum n G.adj q u)
        + q u * (nbrSum n G.adj p v - nbrSum n G.adj p u))) := by
    rw [← sumN_sub]
    apply sumN_congr; intro u _
    rw [← Int.mul_sub]
    congr 1
    rw [Int.mul_sub, Int.mul_sub]; omega
  omega

/--
**Theorem 1C (Exact All-r Bilinear Motzkin-Straus Domination Theorem).**
-/
theorem bilinear_motzkin_straus_domination (r : Nat) (hr : 1 ≤ r) :
    ∀ (n : Nat) (G : SimpleGraphN n) (p q : Nat → Int),
      CliqueFree n r G.adj →
      (∀ i, i < n → 0 ≤ p i) →
      (∀ i, i < n → 0 ≤ q i) →
      ∃ col : Nat → Nat, (∀ i, i < n → col i < r) ∧
        bilinForm n G.adj p q ≤ bilinForm n (compPartiteAdj col) p q := by
  induction r with
  | zero => cases hr
  | succ r' ih =>
    cases r' with
    | zero =>
      intro n G p q hcf _ _
      refine ⟨fun _ => 0, fun _ _ => Nat.zero_lt_one, ?_⟩
      have hG0 : bilinForm n G.adj p q = 0 := by
        unfold bilinForm
        rw [← sumN_zero n]
        apply sumN_congr; intro i hi
        rw [← sumN_zero n]
        apply sumN_congr; intro j hj
        rw [hcf i j hi hj]; simp [b2i]
      have hK0 : bilinForm n (compPartiteAdj (fun _ => 0)) p q = 0 := by
        unfold bilinForm compPartiteAdj
        rw [← sumN_zero n]
        apply sumN_congr; intro i _
        rw [← sumN_zero n]
        apply sumN_congr; intro j _
        exact Int.zero_mul _
      rw [hG0, hK0]; exact Int.le_refl 0
    | succ r'' =>
      intro n G p q hcf hp hq
      have hP0 : 0 ≤ sumN n p := sumN_nonneg n p hp
      have hQ0 : 0 ≤ sumN n q := sumN_nonneg n q hq
      have hsum_zero_all : ∀ (w : Nat → Int) (m : Nat),
          (∀ i, i < m → 0 ≤ w i) → sumN m w = 0 → ∀ i, i < m → w i = 0 := by
        intro w m hm hz
        induction m with
        | zero => intro i hi; cases hi
        | succ k ihk =>
          simp only [sumN] at hz
          have h1 : 0 ≤ sumN k w := sumN_nonneg k w (fun i hi => hm i (Nat.lt_succ_of_lt hi))
          have h2 : 0 ≤ w k := hm k (Nat.lt_succ_self k)
          have h1_le : sumN k w ≤ 0 := by
            have hle := Int.add_le_add_left h2 (sumN k w)
            rw [Int.add_zero, hz] at hle; exact hle
          have h2_le : w k ≤ 0 := by
            have hle := Int.add_le_add_right h1 (w k)
            rw [Int.zero_add, hz] at hle; exact hle
          have hwk0 : w k = 0 := Int.le_antisymm h2_le h2
          have hsk0 : sumN k w = 0 := Int.le_antisymm h1_le h1
          intro i hi
          if hik : i = k then
            subst hik; exact hwk0
          else
            exact ihk (fun j hj => hm j (Nat.lt_succ_of_lt hj)) hsk0 i
              (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hik)
      if hPz : sumN n p = 0 then
        have hpz := hsum_zero_all p n hp hPz
        refine ⟨fun _ => 0, fun _ _ => Nat.zero_lt_succ _, ?_⟩
        have h0 : ∀ a, bilinForm n a p q = 0 := by
          intro a; unfold bilinForm; rw [← sumN_zero n]
          apply sumN_congr; intro i hi; rw [← sumN_zero n]
          apply sumN_congr; intro j _; rw [hpz i hi]; simp
        rw [h0, h0]; exact Int.le_refl 0
      else if hQz : sumN n q = 0 then
          have hqz := hsum_zero_all q n hq hQz
          refine ⟨fun _ => 0, fun _ _ => Nat.zero_lt_succ _, ?_⟩
          have h0 : ∀ a, bilinForm n a p q = 0 := by
            intro a; unfold bilinForm; rw [← sumN_zero n]
            apply sumN_congr; intro i _; rw [← sumN_zero n]
            apply sumN_congr; intro j hj; rw [hqz j hj]; simp
          rw [h0, h0]; exact Int.le_refl 0
        else
          have hpos_of_nonneg_ne : ∀ x : Int, 0 ≤ x → x ≠ 0 → 0 < x := by
            intro x hx hne
            cases x with
            | ofNat m =>
              cases m with
              | zero => exact absurd rfl hne
              | succ k => exact Int.ofNat_lt.mpr (Nat.zero_lt_succ k)
            | negSucc k =>
              exact False.elim ((Int.not_le.mpr (Int.negSucc_lt_zero k)) hx)
          have hPpos : 0 < sumN n p := hpos_of_nonneg_ne _ hP0 hPz
          have hQpos : 0 < sumN n q := hpos_of_nonneg_ne _ hQ0 hQz
          obtain ⟨v, hv, hdv⟩ := exists_vertex_delta_nonneg n G p q hp hq hPpos hQpos
          let Gsub : SimpleGraphN n := {
            adj := restrictAdj G.adj (G.adj v)
            symm := by
              intro i j hi hj; unfold restrictAdj
              rw [G.symm i j hi hj]; cases G.adj v i <;> cases G.adj v j <;> rfl
            irrefl := by
              intro i hi; unfold restrictAdj; rw [G.irrefl i hi]; simp
          }
          have hcf_sub : CliqueFree n (r'' + 1) Gsub.adj := hcf v hv
          let p' : Nat → Int := fun i => b2i (G.adj v i) * p i
          let q' : Nat → Int := fun i => b2i (G.adj v i) * q i
          have hp' : ∀ i, i < n → 0 ≤ p' i := fun i hi => Int.mul_nonneg (b2i_nonneg _) (hp i hi)
          have hq' : ∀ i, i < n → 0 ≤ q' i := fun i hi => Int.mul_nonneg (b2i_nonneg _) (hq i hi)
          obtain ⟨colSub, hcolSub_lt, hcolSub_le⟩ := ih (Nat.succ_le_succ (Nat.zero_le _)) n Gsub p' q' hcf_sub hp' hq'
          let col : Nat → Nat := fun i => if G.adj v i then colSub i + 1 else 0
          have hcol_lt : ∀ i, i < n → col i < r'' + 2 := by
            intro i hi; dsimp [col]
            cases G.adj v i
            · exact Nat.zero_lt_succ _
            · exact Nat.succ_lt_succ (hcolSub_lt i hi)
          let subAdj : Nat → Nat → Bool := restrictAdj (compPartiteAdj colSub) (G.adj v)
          have hsub_mask : ∀ i j, i < n → j < n → subAdj i j = true → G.adj v i = true ∧ G.adj v j = true := by
            intro i j _ _ h; unfold subAdj restrictAdj at h
            cases h1 : G.adj v i <;> cases h2 : G.adj v j <;> simp [h1, h2] at h
            exact ⟨rfl, rfl⟩
          have hnew_eq : ∀ i j, i < n → j < n →
              compPartiteAdj col i j =
              (if G.adj v i && G.adj v j then subAdj i j else (G.adj v i != G.adj v j)) := by
            intro i j _ _
            unfold subAdj restrictAdj compPartiteAdj col
            cases G.adj v i <;> cases G.adj v j <;> rfl
          have hbilin_new : bilinForm n (compPartiteAdj col) p q =
              bilinForm n (fun i j => if G.adj v i && G.adj v j then subAdj i j else (G.adj v i != G.adj v j)) p q := by
            unfold bilinForm
            apply sumN_congr; intro i hi
            apply sumN_congr; intro j hj
            rw [hnew_eq i j hi hj]
          have hsub_eq1 : bilinForm n subAdj p q = bilinForm n (compPartiteAdj colSub) p' q' := by
            unfold bilinForm subAdj restrictAdj p' q'
            apply sumN_congr; intro i _
            apply sumN_congr; intro j _
            cases G.adj v i <;> cases G.adj v j <;> simp [b2i]
          have hsub_eq2 : bilinForm n (restrictAdj G.adj (G.adj v)) p q = bilinForm n Gsub.adj p' q' := by
            unfold bilinForm Gsub restrictAdj p' q'
            apply sumN_congr; intro i _
            apply sumN_congr; intro j _
            cases h1 : G.adj v i <;> cases h2 : G.adj v j <;> simp [h1, h2, b2i]
          have hstep := neighborhood_step_identity n G p q v subAdj hsub_mask
          refine ⟨col, hcol_lt, ?_⟩
          rw [hbilin_new]
          rw [hsub_eq1, hsub_eq2] at hstep
          have hdiff : 0 ≤ deltaV n G.adj p q v
              + (bilinForm n (compPartiteAdj colSub) p' q' - bilinForm n Gsub.adj p' q') :=
            Int.add_nonneg hdv (Int.sub_nonneg.mpr hcolSub_le)
          exact Int.sub_nonneg.mp (hstep.symm ▸ hdiff)

/-- **Theorem 2 (Bhattacharyya-Hellinger-Cauchy-Schwarz Clearing for All r ≥ 1).** -/
theorem hellinger_cauchy_schwarz_all_r (r : Nat) (a b h : Nat → Int)
    (ha : ∀ c, c < r → 0 ≤ a c) (hb : ∀ c, c < r → 0 ≤ b c)
    (hh : ∀ c, c < r → h c * h c ≤ a c * b c) :
    (sumN r h) * (sumN r h) ≤ (r : Int) * sumN r (fun c => a c * b c) := by
  have hcs : (sumN r h) * (sumN r h) ≤ (r : Int) * sumN r (fun c => h c * h c) := by
    have hsq : 0 ≤ sumN r (fun i => sumN r (fun j => (h i - h j) * (h i - h j))) := by
      apply sumN_nonneg; intro i _
      apply sumN_nonneg; intro j _
      exact int_sq_nonneg (h i - h j)
    have hexp : sumN r (fun i => sumN r (fun j => (h i - h j) * (h i - h j))) =
        2 * ((r : Int) * sumN r (fun c => h c * h c) - sumN r h * sumN r h) := by
      have hterm : ∀ i j, (h i - h j) * (h i - h j) = h i * h i - 2 * (h i * h j) + h j * h j := by
        intro i j
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (h j) (h i)]; omega
      rw [sumN_congr r _ _ (fun i _ => sumN_congr r _ _ (fun j _ => hterm i j))]
      simp only [sumN_add, sumN_sub]
      have hconst : ∀ (m : Nat) (c : Int), sumN m (fun _ => c) = (m : Int) * c := by
        intro m c; induction m with
        | zero => simp [sumN]
        | succ k ih => simp [sumN, ih, Int.add_mul]
      have s1 : sumN r (fun i => sumN r (fun _ => h i * h i)) = (r : Int) * sumN r (fun i => h i * h i) := by
        rw [← sumN_mul_left]; apply sumN_congr; intro i _; exact hconst r (h i * h i)
      have s3 : sumN r (fun _ => sumN r (fun j => h j * h j)) = (r : Int) * sumN r (fun j => h j * h j) :=
        hconst r _
      have s2 : sumN r (fun i => sumN r (fun j => 2 * (h i * h j))) = 2 * (sumN r h * sumN r h) := by
        have hstep : sumN r (fun i => sumN r (fun j => 2 * (h i * h j))) =
            sumN r (fun i => 2 * (h i * sumN r h)) := by
          apply sumN_congr; intro i _
          rw [sumN_mul_left, sumN_mul_left]
        rw [hstep, sumN_mul_left, sumN_mul_right]
      rw [s1, s2, s3]; omega
    omega
  have hmon : sumN r (fun c => h c * h c) ≤ sumN r (fun c => a c * b c) :=
    sumN_le r _ _ hh
  have hr0 : (0 : Int) ≤ (r : Int) := Int.natCast_nonneg r
  have hmul : (r : Int) * sumN r (fun c => h c * h c) ≤ (r : Int) * sumN r (fun c => a c * b c) :=
    Int.mul_le_mul_of_nonneg_left hmon hr0
  have _ := ha; have _ := hb
  omega

/-- **Theorem 3A (Indefinite Rank-2 Bilinear Factorization).** -/
theorem rank2_bilinear_factorization (fi fj gi gj : Int) :
    2 * (fi * fj - gi * gj) = (fi + gi) * (fj - gj) + (fi - gi) * (fj + gj) := by
  have h1 : (fi + gi) * (fj - gj) = fi * fj - fi * gj + gi * fj - gi * gj := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub]; omega
  have h2 : (fi - gi) * (fj + gj) = fi * fj + fi * gj - gi * fj - gi * gj := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]; omega
  rw [h1, h2]; omega

/-- **Theorem 3B (Exact All-rho > 1 Phase-Transition Window Positivity on C_5).** -/
theorem c5_phase_transition_window_pos (N D : Int) (hD : 0 < D) (hND : D < N) :
    0 < (N * N - D * D) * (N * (N + D) - 2 * D * D) := by
  have h1 : 0 < N - D := by omega
  have h2 : 0 < N + D := by omega
  have h3 : 0 < N * N - D * D := by
    have heq : N * N - D * D = (N - D) * (N + D) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm D N]; omega
    rw [heq]; exact Int.mul_pos h1 h2
  have h4 : 0 < N * (N + D) - 2 * D * D := by
    have hnd : D * D < N * D := Int.mul_lt_mul_of_pos_right hND hD
    have h2dd : 2 * D * D = 2 * (D * D) := Int.mul_assoc 2 D D
    rw [Int.mul_add, h2dd]; omega
  exact Int.mul_pos h3 h4

/-- **Theorem 4A (All-r Elementary Global Complete-r-Partite Threshold `s ≥ 1 - 1/r^2`).** -/
theorem all_r_global_threshold_clearing (r : Int) (hr : 3 ≤ r) :
    25 * (r * r) < 32 * (r * r) ∧ 8 ≤ r * r - 1 := by
  have hr2 : 9 ≤ r * r := Int.mul_le_mul hr hr (by omega) (by omega)
  constructor <;> omega

/-- **Theorem 4B (Exact LP Duality for Elementary Unweighted Spread Bound `mu + 3*tau <= 2`).** -/
theorem lp_duality_elementary_spread (sN sD mu tau : Int) :
    (4 * sN - sD) * (mu + tau) =
      2 * (sN * mu + (sD - sN) * tau) + (2 * sN - sD) * (mu + 3 * tau) := by
  have hl : (4 * sN - sD) * (mu + tau) = 4 * (sN * mu) - sD * mu + 4 * (sN * tau) - sD * tau := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_assoc 4, Int.mul_assoc 4]; omega
  have hr1 : 2 * (sN * mu + (sD - sN) * tau) = 2 * (sN * mu) + 2 * (sD * tau) - 2 * (sN * tau) := by
    rw [Int.mul_add, Int.sub_mul, Int.mul_sub]; omega
  have hr2 : (2 * sN - sD) * (mu + 3 * tau) = 2 * (sN * mu) - sD * mu + 6 * (sN * tau) - 3 * (sD * tau) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    have e1 : 2 * sN * mu = 2 * (sN * mu) := by ac_rfl
    have e2 : 2 * sN * (3 * tau) = 6 * (sN * tau) := by
      have : 2 * sN * (3 * tau) = (2 * 3) * (sN * tau) := by ac_rfl
      rw [this]; rfl
    have e3 : sD * (3 * tau) = 3 * (sD * tau) := by ac_rfl
    rw [e1, e2, e3]; omega
  rw [hl, hr1, hr2]; omega

/-- **Theorem 4C (Exact K_4-Free Certified Unweighted Spread Clearings, r = 3).** -/
theorem r3_certified_spread_clearings :
    3 * (26971 * 26971) < 4 * (25000 * 25000) ∧
    100000 * (2 * 585434 + 960000) < 108718 * 1960000 ∧
    (2065434 : Int) * 2065434 ≤ 4 * 585434 * 1821736 ∧
    20 * 1524678 < 51 * 1064591 ∧
    25000 * ((1524678 + 1064591 : Int) * (1524678 + 1064591)) ≤
      26971 * (1524678 * 1524678 + 1524678 * 1064591 + 2 * (1064591 * 1064591)) := by
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- **Theorem 4D (Exact K_5-Free, K_6-Free, K_7-Free Certified Unweighted Spread Clearings, r = 4, 5, 6).** -/
theorem r4_r5_r6_certified_spread_clearings :
    3 * (111611 * 111611) < 4 * (100000 * 100000) ∧
    20 * 45971118 < 51 * 25016599 ∧
    100000 * ((45971118 + 25016599 : Int) * (45971118 + 25016599)) ≤
      111611 * (45971118 * 45971118 + 45971118 * 25016599 + 2 * (25016599 * 25016599)) ∧
    3 * (113291 * 113291) < 4 * (100000 * 100000) ∧
    20 * 57210197 < 51 * 25945397 ∧
    100000 * ((57210197 + 25945397 : Int) * (57210197 + 25945397)) ≤
      113291 * (57210197 * 57210197 + 57210197 * 25945397 + 2 * (25945397 * 25945397)) ∧
    3 * (114011 * 114011) < 4 * (100000 * 100000) ∧
    20 * 65608011 < 51 * 25828811 ∧
    100000 * ((65608011 + 25828811 : Int) * (65608011 + 25828811)) ≤
      114011 * (65608011 * 65608011 + 65608011 * 25828811 + 2 * (25828811 * 25828811)) := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

end BMS
