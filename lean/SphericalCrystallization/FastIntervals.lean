-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Interval arithmetic that Lean's kernel computes quickly

The files in `External/Triangular` contain more than three thousand proofs by computation on intervals with
integer end points. The kernel computes with natural numbers in one step, but each operation on integers
costs it many small steps, and a table `![a, b, ...]` is searched entry by entry. The operations here look at the
signs once, compute with natural numbers, and turn each result into a numeral at once. Each operation comes with a
theorem that it has the same value as the usual formula, for all integers (the product for each scale `s > 0`). The
notation `table![...]` has no such theorem: it has the same entries, and Lean checks each proof on the tables as they
stand.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace SphericalCrystallization.FastIntervals

/-- `f x`. The kernel computes `x` to a numeral before it goes on with `f`. -/
def force {α : Type} (x : ℤ) (f : ℤ → α) : α :=
  Int.rec (fun m => Nat.rec (f (Int.ofNat 0)) (fun k _ => f (Int.ofNat (Nat.succ k))) m)
    (fun m => Nat.rec (f (Int.negSucc 0)) (fun k _ => f (Int.negSucc (Nat.succ k))) m) x

theorem force_eq {α : Type} (x : ℤ) (f : ℤ → α) : force x f = f x := by
  rcases x with m | m <;> cases m <;> rfl

/-- `a ≤ b` as a Boolean value. -/
def leb (a b : ℤ) : Bool :=
  Int.rec (fun m => Int.rec (fun n => Nat.ble m n) (fun _ => false) b)
    (fun m => Int.rec (fun _ => true) (fun n => Nat.ble n m) b) a

theorem leb_iff (a b : ℤ) : leb a b = true ↔ a ≤ b := by
  rcases a with m | m <;> rcases b with n | n <;> simp [leb] <;> omega

/-- The smaller of two integers. -/
def smaller (a b : ℤ) : ℤ := cond (leb a b) a b

/-- The larger of two integers. -/
def larger (a b : ℤ) : ℤ := cond (leb a b) b a

theorem smaller_eq (a b : ℤ) : smaller a b = min a b := by
  unfold smaller
  cases hab : leb a b
  · have : ¬ a ≤ b := fun hle => by simp [(leb_iff a b).2 hle] at hab
    simp; omega
  · have := (leb_iff a b).1 hab
    simp; omega

theorem larger_eq (a b : ℤ) : larger a b = max a b := by
  unfold larger
  cases hab : leb a b
  · have : ¬ a ≤ b := fun hle => by simp [(leb_iff a b).2 hle] at hab
    simp; omega
  · have := (leb_iff a b).1 hab
    simp; omega

/-- The sum of two integers. -/
def add (a b : ℤ) : ℤ :=
  Int.rec (fun m => Int.rec (fun n => Int.ofNat (Nat.add m n)) (fun n => Int.subNatNat m (Nat.succ n)) b)
    (fun m => Int.rec (fun n => Int.subNatNat n (Nat.succ m)) (fun n => Int.negSucc (Nat.succ (Nat.add m n))) b) a

theorem add_eq (a b : ℤ) : add a b = a + b := by
  rcases a with m | m <;> rcases b with n | n <;> rfl

/-- The difference of two integers. -/
def sub (a b : ℤ) : ℤ :=
  Int.rec (fun m => Int.rec (fun n => Int.subNatNat m n) (fun n => Int.ofNat (Nat.add m (Nat.succ n))) b)
    (fun m => Int.rec (fun n => Int.negSucc (Nat.add m n)) (fun n => Int.subNatNat n m) b) a

theorem sub_eq (a b : ℤ) : sub a b = a - b := by
  rcases a with m | m <;> rcases b with n | n <;> simp [sub, Int.subNatNat_eq_coe, Int.negSucc_eq] <;> omega

/-- `⌊k / s⌋`. -/
def lowPos (s k : ℕ) : ℤ := Int.ofNat (Nat.div k s)

/-- `⌊k / s⌋ + 1`. -/
def highPos (s k : ℕ) : ℤ := Int.ofNat (Nat.succ (Nat.div k s))

/-- `⌊-k / s⌋`. -/
def lowNeg (s k : ℕ) : ℤ := Int.negOfNat (Nat.div (Nat.add k (Nat.sub s 1)) s)

/-- `⌊-k / s⌋ + 1`. -/
def highNeg (s k : ℕ) : ℤ := Int.subNatNat 1 (Nat.div (Nat.add k (Nat.sub s 1)) s)

theorem lowPos_eq (s k : ℕ) : lowPos s k = (k : ℤ) / (s : ℤ) := rfl

theorem highPos_eq (s k : ℕ) : highPos s k = (k : ℤ) / (s : ℤ) + 1 := rfl

theorem neg_ediv_eq {s : ℕ} (hs : 0 < s) (k : ℕ) :
    (-(k : ℤ)) / (s : ℤ) = -(((k + (s - 1)) / s : ℕ) : ℤ) := by
  have hdiv := Nat.div_add_mod (k + (s - 1)) s
  have hmod := Nat.mod_lt (k + (s - 1)) hs
  generalize (k + (s - 1)) / s = quot at hdiv ⊢
  generalize (k + (s - 1)) % s = rest at hdiv hmod
  have hcast : (s : ℤ) * quot + rest = k + (s - 1) := by
    have : ((s * quot + rest : ℕ) : ℤ) = ((k + (s - 1) : ℕ) : ℤ) := by rw [hdiv]
    push_cast [Nat.cast_sub (Nat.succ_le_of_lt hs)] at this
    linarith
  have hlt : (rest : ℤ) < s := by exact_mod_cast hmod
  exact ((Int.ediv_emod_unique (a := -(k : ℤ)) (r := (s : ℤ) - 1 - rest) (by exact_mod_cast hs)).2
    ⟨by linarith, by linarith, by have := Int.natCast_nonneg rest; linarith⟩).1

theorem lowNeg_eq {s : ℕ} (hs : 0 < s) (k : ℕ) : lowNeg s k = (-(k : ℤ)) / (s : ℤ) := by
  rw [neg_ediv_eq hs]
  exact Int.negOfNat_eq

theorem highNeg_eq {s : ℕ} (hs : 0 < s) (k : ℕ) : highNeg s k = (-(k : ℤ)) / (s : ℤ) + 1 := by
  rw [neg_ediv_eq hs, highNeg, Int.subNatNat_eq_coe]
  change ((1 : ℕ) : ℤ) - (((k + (s - 1)) / s : ℕ) : ℤ) = _
  push_cast
  rw [sub_eq_add_neg, add_comm]

/-- The product of the intervals `[al, ah]` and `[bl, bh]`, divided by `s` and rounded outwards: the smallest and
the largest of the four products of end points. This is the formula for all signs. -/
def productAny {α : Type} (mk : ℤ → ℤ → α) (s : ℕ) (al ah bl bh : ℤ) : α :=
  force (Int.ediv (smaller (smaller (Int.mul al bl) (Int.mul al bh)) (smaller (Int.mul ah bl) (Int.mul ah bh)))
      (Int.ofNat s))
    (fun low => force (add (Int.ediv (larger (larger (Int.mul al bl) (Int.mul al bh))
        (larger (Int.mul ah bl) (Int.mul ah bh))) (Int.ofNat s)) (Int.ofNat 1))
      (fun high => mk low high))

/-- The usual formula for the product of two intervals. -/
def productFormula {α : Type} (mk : ℤ → ℤ → α) (s : ℕ) (al ah bl bh : ℤ) : α :=
  mk (min (min (al * bl) (al * bh)) (min (ah * bl) (ah * bh)) / (s : ℤ))
    (max (max (al * bl) (al * bh)) (max (ah * bl) (ah * bh)) / (s : ℤ) + 1)

theorem productAny_eq {α : Type} (mk : ℤ → ℤ → α) (s : ℕ) (al ah bl bh : ℤ) :
    productAny mk s al ah bl bh = productFormula mk s al ah bl bh := by
  simp only [productAny, force_eq, add_eq, smaller_eq, larger_eq]
  rfl

/-- Two integers as numerals. -/
def pair {α : Type} (mk : ℤ → ℤ → α) (low high : ℤ) : α := force low (fun lo => force high (fun hi => mk lo hi))

theorem pair_eq {α : Type} (mk : ℤ → ℤ → α) (low high : ℤ) : pair mk low high = mk low high := by
  simp only [pair, force_eq]

/-- The product of two intervals. If both have end points of one sign in the right order, two products of natural
numbers are enough. -/
def product {α : Type} (mk : ℤ → ℤ → α) (s : ℕ) (al ah bl bh : ℤ) : α :=
  Int.rec
    (fun p => Int.rec
      (fun q => Int.rec
        (fun m => Int.rec
          (fun n => cond (and (Nat.ble p q) (Nat.ble m n)) (pair mk (lowPos s (Nat.mul p m)) (highPos s (Nat.mul q n)))
            (productAny mk s al ah bl bh))
          (fun _ => productAny mk s al ah bl bh) bh)
        (fun m => Int.rec (fun _ => productAny mk s al ah bl bh)
          (fun n => cond (and (Nat.ble p q) (Nat.ble n m))
            (pair mk (lowNeg s (Nat.mul q (Nat.succ m))) (highNeg s (Nat.mul p (Nat.succ n))))
            (productAny mk s al ah bl bh)) bh) bl)
      (fun _ => productAny mk s al ah bl bh) ah)
    (fun p => Int.rec
      (fun _ => productAny mk s al ah bl bh)
      (fun q => Int.rec
        (fun m => Int.rec
          (fun n => cond (and (Nat.ble q p) (Nat.ble m n))
            (pair mk (lowNeg s (Nat.mul (Nat.succ p) n)) (highNeg s (Nat.mul (Nat.succ q) m)))
            (productAny mk s al ah bl bh))
          (fun _ => productAny mk s al ah bl bh) bh)
        (fun m => Int.rec (fun _ => productAny mk s al ah bl bh)
          (fun n => cond (and (Nat.ble q p) (Nat.ble n m))
            (pair mk (lowPos s (Nat.mul (Nat.succ q) (Nat.succ n))) (highPos s (Nat.mul (Nat.succ p) (Nat.succ m))))
            (productAny mk s al ah bl bh)) bh) bl) ah)
    al

theorem min_products {al ah bl bh low : ℤ} (h1 : low ≤ al * bl) (h2 : low ≤ al * bh) (h3 : low ≤ ah * bl)
    (h4 : low ≤ ah * bh) (heq : low = al * bl ∨ low = al * bh ∨ low = ah * bl ∨ low = ah * bh) :
    min (min (al * bl) (al * bh)) (min (ah * bl) (ah * bh)) = low := by
  omega

theorem max_products {al ah bl bh high : ℤ} (h1 : al * bl ≤ high) (h2 : al * bh ≤ high) (h3 : ah * bl ≤ high)
    (h4 : ah * bh ≤ high) (heq : high = al * bl ∨ high = al * bh ∨ high = ah * bl ∨ high = ah * bh) :
    max (max (al * bl) (al * bh)) (max (ah * bl) (ah * bh)) = high := by
  omega

/-- The quick product has the value of the usual formula, for all end points. -/
theorem product_eq {α : Type} (mk : ℤ → ℤ → α) {s : ℕ} (hs : 0 < s) (al ah bl bh : ℤ) :
    product mk s al ah bl bh = productFormula mk s al ah bl bh := by
  rcases al with p | p <;> rcases ah with q | q <;> rcases bl with m | m <;> rcases bh with n | n <;>
    try exact productAny_eq _ _ _ _ _ _
  · change cond (and (Nat.ble p q) (Nat.ble m n)) _ _ = _
    cases hpq : Nat.ble p q <;> cases hmn : Nat.ble m n <;> try exact productAny_eq _ _ _ _ _ _
    have h1 := Nat.le_of_ble_eq_true hpq
    have h2 := Nat.le_of_ble_eq_true hmn
    change pair mk (lowPos s (p * m)) (highPos s (q * n)) = _
    have hq : (p : ℤ) ≤ q := by exact_mod_cast h1
    have hn : (m : ℤ) ≤ n := by exact_mod_cast h2
    have hp0 := Int.natCast_nonneg p
    have hm0 := Int.natCast_nonneg m
    simp only [pair_eq, lowPos_eq, highPos_eq, productFormula, Int.ofNat_eq_natCast]
    rw [min_products (low := (p : ℤ) * m) le_rfl (by nlinarith) (by nlinarith) (by nlinarith) (Or.inl rfl),
      max_products (high := (q : ℤ) * n) (by nlinarith) (by nlinarith) (by nlinarith) le_rfl (by simp)]
    push_cast
    rfl
  · change cond (and (Nat.ble p q) (Nat.ble n m)) _ _ = _
    cases hpq : Nat.ble p q <;> cases hmn : Nat.ble n m <;> try exact productAny_eq _ _ _ _ _ _
    have h1 := Nat.le_of_ble_eq_true hpq
    have h2 := Nat.le_of_ble_eq_true hmn
    change pair mk (lowNeg s (q * (m + 1))) (highNeg s (p * (n + 1))) = _
    have hq : (p : ℤ) ≤ q := by exact_mod_cast h1
    have hn : (n : ℤ) ≤ m := by exact_mod_cast h2
    have hp0 := Int.natCast_nonneg p
    have hn0 := Int.natCast_nonneg n
    simp only [pair_eq, lowNeg_eq hs, highNeg_eq hs, productFormula, Int.ofNat_eq_natCast, Int.negSucc_eq]
    rw [min_products (low := (q : ℤ) * -(m + 1)) (by nlinarith) (by nlinarith) le_rfl (by nlinarith) (by simp),
      max_products (high := (p : ℤ) * -(n + 1)) (by nlinarith) le_rfl (by nlinarith) (by nlinarith) (by simp)]
    push_cast
    simp only [mul_neg]
  · change cond (and (Nat.ble q p) (Nat.ble m n)) _ _ = _
    cases hpq : Nat.ble q p <;> cases hmn : Nat.ble m n <;> try exact productAny_eq _ _ _ _ _ _
    have h1 := Nat.le_of_ble_eq_true hpq
    have h2 := Nat.le_of_ble_eq_true hmn
    change pair mk (lowNeg s ((p + 1) * n)) (highNeg s ((q + 1) * m)) = _
    have hq : (q : ℤ) ≤ p := by exact_mod_cast h1
    have hn : (m : ℤ) ≤ n := by exact_mod_cast h2
    have hq0 := Int.natCast_nonneg q
    have hm0 := Int.natCast_nonneg m
    simp only [pair_eq, lowNeg_eq hs, highNeg_eq hs, productFormula, Int.ofNat_eq_natCast, Int.negSucc_eq]
    rw [min_products (low := -((p : ℤ) + 1) * n) (by nlinarith) le_rfl (by nlinarith) (by nlinarith) (by simp),
      max_products (high := -((q : ℤ) + 1) * m) (by nlinarith) (by nlinarith) le_rfl (by nlinarith) (by simp)]
    push_cast
    simp only [neg_mul]
  · change cond (and (Nat.ble q p) (Nat.ble n m)) _ _ = _
    cases hpq : Nat.ble q p <;> cases hmn : Nat.ble n m <;> try exact productAny_eq _ _ _ _ _ _
    have h1 := Nat.le_of_ble_eq_true hpq
    have h2 := Nat.le_of_ble_eq_true hmn
    change pair mk (lowPos s ((q + 1) * (n + 1))) (highPos s ((p + 1) * (m + 1))) = _
    have hq : (q : ℤ) ≤ p := by exact_mod_cast h1
    have hn : (n : ℤ) ≤ m := by exact_mod_cast h2
    have hq0 := Int.natCast_nonneg q
    have hn0 := Int.natCast_nonneg n
    simp only [pair_eq, lowPos_eq, highPos_eq, productFormula, Int.negSucc_eq]
    rw [min_products (low := -((q : ℤ) + 1) * -((n : ℤ) + 1)) (by nlinarith) (by nlinarith) (by nlinarith) le_rfl (by simp),
      max_products (high := -((p : ℤ) + 1) * -((m : ℤ) + 1)) le_rfl (by nlinarith) (by nlinarith) (by nlinarith) (by simp)]
    push_cast
    simp only [neg_mul_neg]

/-- Adds the entries `k - 1, ..., 0` of two rows to `low` and `high`. -/
def sumLoop {α : Type} (mk : ℤ → ℤ → α) {n : ℕ} (lo hi : Fin n → ℤ) (k : ℕ) : k ≤ n → ℤ → ℤ → α :=
  Nat.rec (motive := fun k => k ≤ n → ℤ → ℤ → α) (fun _ low high => mk low high)
    (fun k next hk low high => force (add (lo ⟨k, hk⟩) low) (fun low' => force (add (hi ⟨k, hk⟩) high)
      (fun high' => next (Nat.le_of_succ_le hk) low' high'))) k

/-- The sums of two rows of integers. -/
def sum {α : Type} (mk : ℤ → ℤ → α) {n : ℕ} (lo hi : Fin n → ℤ) : α :=
  sumLoop mk lo hi n (Nat.le_refl n) (Int.ofNat 0) (Int.ofNat 0)

theorem sumLoop_eq {α : Type} (mk : ℤ → ℤ → α) {n : ℕ} (lo hi : Fin n → ℤ) (k : ℕ) :
    ∀ (hk : k ≤ n) (low high : ℤ), sumLoop mk lo hi k hk low high =
      mk ((∑ i : Fin k, lo (Fin.castLE hk i)) + low) ((∑ i : Fin k, hi (Fin.castLE hk i)) + high) := by
  induction k with
  | zero => intro hk low high; simp [sumLoop]
  | succ k ih =>
    intro hk low high
    change force _ (fun low' => force _ (fun high' => sumLoop mk lo hi k (Nat.le_of_succ_le hk) low' high')) = _
    simp only [force_eq, add_eq, ih, Fin.sum_univ_castSucc]
    congr 1 <;> · rw [add_assoc]; rfl

theorem sum_eq {α : Type} (mk : ℤ → ℤ → α) {n : ℕ} (lo hi : Fin n → ℤ) :
    sum mk lo hi = mk (∑ i, lo i) (∑ i, hi i) := by
  rw [sum, sumLoop_eq]
  simp

/-- `table![a, b, ...]` is the function `![a, b, ...]` on `Fin n`, where `n` is the number of entries. An entry is
found by a few comparisons of its index. -/
syntax "table![" term,+ "]" : term

/-- The entries of a table from the index `first` on, as a tree of comparisons with the index `j`. -/
syntax "table_tree% " term:max num "[" term,+ "]" : term

macro_rules
  | `(table![$entries,*]) => do
    let size := Lean.Syntax.mkNumLit (toString entries.getElems.size)
    `(fun j : Fin $size => table_tree% (Fin.val j) 0 [$entries,*])

macro_rules
  | `(table_tree% $index $first [$entries,*]) => do
    let all := entries.getElems
    if all.size == 1 then return all[0]!
    let half := all.size / 2
    let low := all.extract 0 half
    let high := all.extract half all.size
    let middle := Lean.Syntax.mkNumLit (toString (first.getNat + half))
    `(cond (Nat.ble (nat_lit $middle) $index) (table_tree% $index $middle [$high,*]) (table_tree% $index $first [$low,*]))

end SphericalCrystallization.FastIntervals
