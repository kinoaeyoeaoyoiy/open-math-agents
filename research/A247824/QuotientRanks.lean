import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R2
import Mathlib

/-! Bitmask sieve certificates for the two square-root endpoint ranks of A247824.
The window sieve and population count are adapted from Neal Patel's
A262995Refutation.lean at e0c9810910fd2faa896326257d0a7b95216756cc and the
A262999 adaptation in the Open Math Agents repository.
  MIT License

  Copyright (c) 2026 Neal Patel

  Permission is hereby granted, free of charge, to any person obtaining a copy
  of this software and associated documentation files (the 'Software'), to deal
  in the Software without restriction, including without limitation the rights
  to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
  copies of the Software, and to permit persons to whom the Software is
  furnished to do so, subject to the following conditions:

  The above copyright notice and this permission notice shall be included in all
  copies or substantial portions of the Software.

  THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
  IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
  FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
  AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
  LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
  OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
  SOFTWARE.

-/

namespace PrimeResidues.Windows
/- ## Bitmask of the multiples of `d` -/

/-- `m ||| (m <<< s)`. -/
def dbl (s m : ℕ) : ℕ := m ||| (m <<< s)

/-- The bitmask of the multiples of `d` below `d * 2 ^ t`, built by doubling. -/
def multMask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => dbl (d * 2 ^ t) (multMask d t)

theorem testBit_multMask {d : ℕ} (hd : 0 < d) (t i : ℕ) :
    (multMask d t).testBit i = true ↔ d ∣ i ∧ i < d * 2 ^ t := by
  induction t generalizing i with
  | zero =>
    rw [multMask, Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero, mul_one]
    constructor
    · rintro rfl
      exact ⟨dvd_zero d, hd⟩
    · rintro ⟨hdvd, hlt⟩
      exact Nat.eq_zero_of_dvd_of_lt hdvd hlt
  | succ t ih =>
    rw [multMask, dbl, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_iff, ih, ih]
    have hs : d ∣ d * 2 ^ t := dvd_mul_right d _
    have hpow : d * 2 ^ (t + 1) = d * 2 ^ t + d * 2 ^ t := by ring
    rw [hpow]
    constructor
    · rintro (⟨hdvd, hlt⟩ | ⟨hle, hdvd, hlt⟩)
      · exact ⟨hdvd, by omega⟩
      · refine ⟨?_, by omega⟩
        have h := Nat.dvd_add hdvd hs
        rwa [Nat.sub_add_cancel hle] at h
    · rintro ⟨hdvd, hlt⟩
      by_cases hle : d * 2 ^ t ≤ i
      · right
        exact ⟨hle, Nat.dvd_sub hdvd hs, by omega⟩
      · left
        exact ⟨hdvd, by omega⟩

/-- The bits of `B` not in `M`. -/
def clear (B M : ℕ) : ℕ := B ^^^ (B &&& M)

theorem testBit_clear (B M i : ℕ) :
    (clear B M).testBit i = (B.testBit i && !M.testBit i) := by
  rw [clear, Nat.testBit_xor, Nat.testBit_land]
  cases B.testBit i <;> cases M.testBit i <;> rfl

/- ## A windowed sieve of Eratosthenes on bitmasks -/

/-- The number of doublings after which `d * 2 ^ t` exceeds `S`. -/
def tB (S d : ℕ) : ℕ := Nat.log2 (S / d) + 1

theorem lt_mul_two_pow_tB {S d : ℕ} (hd : 0 < d) : S < d * 2 ^ tB S d := by
  have h1 : S / d < 2 ^ tB S d := Nat.lt_log2_self
  have h2 : S < d * (S / d + 1) := Nat.lt_mul_div_succ S hd
  calc S < d * (S / d + 1) := h2
    _ ≤ d * 2 ^ tB S d := Nat.mul_le_mul_left d h1

/-- The least multiple of `d` that is at least `max lo (2 * d)`. -/
def firstMult (lo d : ℕ) : ℕ := (max lo (2 * d) + d - 1) / d * d

theorem dvd_firstMult (lo d : ℕ) : d ∣ firstMult lo d := Dvd.intro_left _ rfl

theorem le_firstMult {lo d : ℕ} (hd : 0 < d) : max lo (2 * d) ≤ firstMult lo d := by
  set m := max lo (2 * d)
  have hdm := Nat.div_add_mod (m + d - 1) d
  have hmod := Nat.mod_lt (m + d - 1) hd
  rw [firstMult, Nat.mul_comm]
  set q := (m + d - 1) / d
  set r := (m + d - 1) % d
  omega

theorem firstMult_le {lo d x : ℕ} (hd : 0 < d) (hdx : d ∣ x) (hx : max lo (2 * d) ≤ x) :
    firstMult lo d ≤ x := by
  obtain ⟨y, rfl⟩ := hdx
  rw [firstMult, Nat.mul_comm d y]
  apply Nat.mul_le_mul_right
  · rw [Nat.div_le_iff_le_mul_add_pred hd]
    set m := max lo (2 * d)
    set z := d * y
    omega

/-- One sieve step on the window `[lo, lo + S)`: clear the multiples `x` of `d` with
`2 * d ≤ x`. -/
def stepW (lo S d B : ℕ) : ℕ := clear B (multMask d (tB S d) <<< (firstMult lo d - lo))

theorem testBit_stepW {lo S d B i : ℕ} (hd : 0 < d) (hi : i < S) :
    (stepW lo S d B).testBit i = true ↔
      B.testBit i = true ∧ ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [stepW, testBit_clear, Bool.and_eq_true, Bool.not_eq_true', Nat.testBit_shiftLeft,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.eq_false_iff, ne_eq,
    testBit_multMask hd]
  have hc := le_firstMult (lo := lo) hd
  have hcd := dvd_firstMult lo d
  have hS := lt_mul_two_pow_tB (S := S) hd
  rw [max_le_iff] at hc
  apply and_congr_right
  intro _
  constructor
  · rintro (hlt | hnot) ⟨h2d, hdvd⟩
    · have hle := firstMult_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      omega
    · apply hnot
      have hle := firstMult_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      refine ⟨?_, by omega⟩
      have h := Nat.dvd_sub hdvd hcd
      rwa [show lo + i - firstMult lo d = i - (firstMult lo d - lo) by omega] at h
  · intro hnot
    by_cases hlt : i < firstMult lo d - lo
    · left; omega
    · right
      rintro ⟨hdvd, _⟩
      apply hnot
      refine ⟨by omega, ?_⟩
      have h := Nat.dvd_add hdvd hcd
      rwa [show i - (firstMult lo d - lo) + firstMult lo d = lo + i by omega] at h

/-- The window `[lo, lo + S)` with the integers below `2` removed. -/
def initW (lo S : ℕ) : ℕ := (2 ^ S - 1) ^^^ (2 ^ (2 - lo) - 1)

theorem testBit_initW {lo S i : ℕ} (hi : i < S) :
    (initW lo S).testBit i = true ↔ 2 ≤ lo + i := by
  rw [initW, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi, Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- The sieve of the window `[lo, lo + S)` by the list `ds`: bit `i` stands for `lo + i`. -/
def sieveW (lo S : ℕ) (ds : List ℕ) : ℕ := ds.foldl (fun B d => stepW lo S d B) (initW lo S)

theorem testBit_foldl_stepW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    ∀ B : ℕ, (ds.foldl (fun B d => stepW lo S d B) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  induction ds with
  | nil => intro B; simp
  | cons d ds ih =>
    intro B
    rw [List.foldl_cons, ih (fun e he => hds e (List.mem_cons_of_mem d he)),
      testBit_stepW (hds d List.mem_cons_self) hi, List.forall_mem_cons, and_assoc]

theorem testBit_sieveW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    (sieveW lo S ds).testBit i = true ↔
      2 ≤ lo + i ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [sieveW, testBit_foldl_stepW hi ds hds, testBit_initW hi]

theorem sieve_cond_iff_prime {N x : ℕ} (hx : x < N) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < N → p ∈ ds) (hds : ∀ d ∈ ds, 2 ≤ d) :
    (2 ≤ x ∧ ∀ d ∈ ds, ¬ (2 * d ≤ x ∧ d ∣ x)) ↔ x.Prime := by
  constructor
  · rintro ⟨h2, hnone⟩
    by_contra hnp
    have hx1 : x ≠ 1 := by omega
    have hq := Nat.minFac_prime hx1
    have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hnp
    have hmem : x.minFac ∈ ds := hall _ hq (by nlinarith)
    apply hnone _ hmem
    refine ⟨?_, Nat.minFac_dvd x⟩
    obtain ⟨y, hy⟩ := Nat.minFac_dvd x
    have hy2 : 2 ≤ y := by
      by_contra hy2
      interval_cases y
      · omega
      · rw [mul_one] at hy
        exact hnp (hy ▸ hq)
    nlinarith
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro d hd ⟨h2d, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
    · have := hds d hd
      omega
    · have := hp.two_le
      omega

/- ## Population count by SWAR -/

/-- The sum of the first `L` base-`2 ^ w` digits of `x`. -/
def dsum (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L + 1, x => x % 2 ^ w + dsum w L (x / 2 ^ w)

/-- `(q ^ L - 1) / (q - 1) = 1 + q + ... + q ^ (L - 1)`. -/
theorem geo_succ {q : ℕ} (hq : 2 ≤ q) (L : ℕ) :
    (q ^ (L + 1) - 1) / (q - 1) = q * ((q ^ L - 1) / (q - 1)) + 1 := by
  obtain ⟨s, hs⟩ : q - 1 ∣ q ^ L - 1 := by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 L
  have h1 : 1 ≤ q ^ L := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ q ^ (L + 1) := Nat.one_le_pow _ _ (by omega)
  have hpos : 0 < q - 1 := by omega
  have key : q ^ (L + 1) - 1 = (q - 1) * (q * s + 1) := by
    zify [h1, h2, (by omega : 1 ≤ q)] at hs ⊢
    rw [pow_succ]
    linear_combination (q : ℤ) * hs
  rw [key, hs, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]

/-- The mask selecting the low `w` bits of each of `L` consecutive `2 * w`-bit fields,
in closed form. -/
def evenMask (w L : ℕ) : ℕ := (2 ^ w - 1) * (((2 ^ (2 * w)) ^ L - 1) / (2 ^ (2 * w) - 1))

theorem evenMask_succ (w L : ℕ) :
    evenMask w (L + 1) = 2 ^ (2 * w) * evenMask w L + (2 ^ w - 1) := by
  have hq : 2 ≤ 2 ^ (2 * w) ∨ w = 0 := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exact Or.inr h
    · left
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rcases hq with hq | rfl
  · rw [evenMask, evenMask, geo_succ hq]
    ring
  · simp [evenMask]

/-- One SWAR step: add adjacent `w`-bit fields into `2 * w`-bit fields. -/
def swar (w L x : ℕ) : ℕ := (x &&& evenMask w L) + ((x >>> w) &&& evenMask w L)

theorem land_evenMask_succ (w L x : ℕ) :
    x &&& evenMask w (L + 1) = 2 ^ (2 * w) * ((x / 2 ^ (2 * w)) &&& evenMask w L) + x % 2 ^ w := by
  have hpow : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : 2 ^ w - 1 < 2 ^ (2 * w) := by have := Nat.one_le_two_pow (n := w); omega
  have h2 : x % 2 ^ w < 2 ^ (2 * w) := lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) hpow
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_land, evenMask_succ, Nat.testBit_two_pow_mul_add _ h1,
    Nat.testBit_two_pow_mul_add _ h2]
  split_ifs with hj
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Bool.and_comm]
  · rw [Nat.testBit_land, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]

theorem swar_succ (w L x : ℕ) :
    swar w (L + 1) x =
      2 ^ (2 * w) * swar w L (x / 2 ^ (2 * w)) + (x % 2 ^ w + x / 2 ^ w % 2 ^ w) := by
  have hshift : x >>> w / 2 ^ (2 * w) = (x / 2 ^ (2 * w)) >>> w := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
      Nat.div_div_eq_div_mul, Nat.mul_comm]
  rw [swar, swar, land_evenMask_succ, land_evenMask_succ, hshift, Nat.shiftRight_eq_div_pow x w]
  ring

theorem dsum_swar {w : ℕ} (hw : 0 < w) (L : ℕ) :
    ∀ x : ℕ, dsum (2 * w) L (swar w L x) = dsum w (2 * L) x := by
  induction L with
  | zero => intro x; rfl
  | succ L ih =>
    intro x
    have hd0 : x % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
    have hd1 : x / 2 ^ w % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
    have hpow : 2 ^ w + 2 ^ w ≤ 2 ^ (2 * w) := by
      rw [← two_mul, ← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hr : x % 2 ^ w + x / 2 ^ w % 2 ^ w < 2 ^ (2 * w) := by omega
    have hdiv : x / 2 ^ w / 2 ^ w = x / 2 ^ (2 * w) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add, two_mul]
    rw [swar_succ, show 2 * (L + 1) = 2 * L + 1 + 1 by ring, dsum, dsum, dsum,
      Nat.add_comm (2 ^ (2 * w) * _), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hr, zero_add, ih, hdiv, add_assoc]

theorem dsum_swar' {w w2 L L2 : ℕ} (hw : 0 < w) (hw2 : w2 = 2 * w) (hL2 : L2 = 2 * L)
    (x : ℕ) : dsum w2 L (swar w L x) = dsum w L2 x := by
  rw [hw2, hL2, dsum_swar hw]

/-- Population count of the low `32768` bits, by fifteen SWAR steps. -/
def pc (x : ℕ) : ℕ :=
  swar 16384 1 (swar 8192 2 (swar 4096 4 (swar 2048 8 (swar 1024 16 (swar 512 32
    (swar 256 64 (swar 128 128 (swar 64 256 (swar 32 512 (swar 16 1024 (swar 8 2048
      (swar 4 4096 (swar 2 8192 (swar 1 16384 x)))))))))))))) % 2 ^ 32768

theorem pc_eq_dsum (x : ℕ) : pc x = dsum 1 32768 x := by
  have h : pc x = dsum 32768 1 (swar 16384 1 (swar 8192 2 (swar 4096 4 (swar 2048 8
      (swar 1024 16 (swar 512 32 (swar 256 64 (swar 128 128 (swar 64 256 (swar 32 512
        (swar 16 1024 (swar 8 2048 (swar 4 4096 (swar 2 8192 (swar 1 16384 x))))))))))))))) := by
    rw [pc, dsum, dsum, add_zero]
  rw [h, dsum_swar' (w := 16384) (w2 := 32768) (L := 1) (L2 := 2) (by norm_num) rfl rfl,
    dsum_swar' (w := 8192) (w2 := 16384) (L := 2) (L2 := 4) (by norm_num) rfl rfl,
    dsum_swar' (w := 4096) (w2 := 8192) (L := 4) (L2 := 8) (by norm_num) rfl rfl,
    dsum_swar' (w := 2048) (w2 := 4096) (L := 8) (L2 := 16) (by norm_num) rfl rfl,
    dsum_swar' (w := 1024) (w2 := 2048) (L := 16) (L2 := 32) (by norm_num) rfl rfl,
    dsum_swar' (w := 512) (w2 := 1024) (L := 32) (L2 := 64) (by norm_num) rfl rfl,
    dsum_swar' (w := 256) (w2 := 512) (L := 64) (L2 := 128) (by norm_num) rfl rfl,
    dsum_swar' (w := 128) (w2 := 256) (L := 128) (L2 := 256) (by norm_num) rfl rfl,
    dsum_swar' (w := 64) (w2 := 128) (L := 256) (L2 := 512) (by norm_num) rfl rfl,
    dsum_swar' (w := 32) (w2 := 64) (L := 512) (L2 := 1024) (by norm_num) rfl rfl,
    dsum_swar' (w := 16) (w2 := 32) (L := 1024) (L2 := 2048) (by norm_num) rfl rfl,
    dsum_swar' (w := 8) (w2 := 16) (L := 2048) (L2 := 4096) (by norm_num) rfl rfl,
    dsum_swar' (w := 4) (w2 := 8) (L := 4096) (L2 := 8192) (by norm_num) rfl rfl,
    dsum_swar' (w := 2) (w2 := 4) (L := 8192) (L2 := 16384) (by norm_num) rfl rfl,
    dsum_swar' (w := 1) (w2 := 2) (L := 16384) (L2 := 32768) (by norm_num) rfl rfl]

theorem dsum_one_eq_count (L : ℕ) :
    ∀ x : ℕ, dsum 1 L x = Nat.count (fun i => x.testBit i = true) L := by
  induction L with
  | zero => intro x; rfl
  | succ L ih =>
    intro x
    rw [dsum, Nat.count_succ', ih, pow_one]
    simp only [Nat.testBit_div_two]
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h, add_comm]

theorem count_lt_and {len M : ℕ} (q : ℕ → Prop) [DecidablePred q] (h : len ≤ M) :
    Nat.count (fun i => i < len ∧ q i) M = Nat.count q len := by
  induction M, h using Nat.le_induction with
  | base =>
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro i hi
    rw [Finset.mem_range] at hi
    simp [hi]
  | succ M hM ih =>
    rw [Nat.count_succ, ih]
    simp only [show ¬ M < len by omega, false_and, if_false, add_zero]

/-- The number of set bits of `B` at positions `a, ..., a + len - 1`, for `len ≤ 32768`. -/
def segCount (B a len : ℕ) : ℕ := pc ((B >>> a) % 2 ^ len)

theorem segCount_eq {len : ℕ} (B a : ℕ) (hlen : len ≤ 32768) :
    segCount B a len = Nat.count (fun i => B.testBit (a + i) = true) len := by
  rw [segCount, pc_eq_dsum, dsum_one_eq_count, ← count_lt_and _ hlen]
  congr 1
  funext i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_iff]

/- ## Certified tables of prime counts -/

theorem count_congr_lt {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] {n : ℕ}
    (h : ∀ i < n, p i ↔ q i) : Nat.count p n = Nat.count q n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro i hi
  exact h i (Finset.mem_range.mp hi)


private def baseTrial (v : ℕ) : ℕ → ℕ → ℕ
  | 0, m => Nat.minFacAux v m
  | k+1, m => if v < m*m then v else if m ∣ v then m else baseTrial v k (m+2)

private theorem baseTrial_eq (v k m : ℕ) : baseTrial v k m = Nat.minFacAux v m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [baseTrial, Nat.minFacAux]
    split <;> try rfl
    split <;> try rfl
    exact ih _

private def baseLeast (v : ℕ) : ℕ := if 2 ∣ v then 2 else baseTrial v 96 3

private theorem baseLeast_eq (v : ℕ) : baseLeast v = v.minFac := by
  simp only [baseLeast, baseTrial_eq, Nat.minFac]

/-- In odd-number indices, a multiple of the odd prime p occurs at
index congruent to minus (p+1)/2 modulo p. -/
private theorem shift_dvd {p : ℕ} (po : Odd p) (lo i : ℕ) :
    p ∣ (lo+(p+1)/2)%p+i ↔ p ∣ 2*(lo+i)+1 := by
  let k := (p+1)/2
  have twice : 2*k = p+1 := by obtain ⟨a,ha⟩ := po; dsimp [k]; omega
  have full : 2*(lo+k+i) = (2*(lo+i)+1)+p := by omega
  have modPart : p ∣ (lo+k)%p+i ↔ p ∣ lo+k+i := by
    have rem := Nat.div_add_mod (lo+k) p
    have hd : p ∣ p*((lo+k)/p) := dvd_mul_right .. 
    calc p ∣ (lo+k)%p+i ↔ p ∣ p*((lo+k)/p)+((lo+k)%p+i) := Nat.dvd_add_iff_right hd
         _ ↔ p ∣ lo+k+i := by rw [← Nat.add_assoc, rem]
  calc p ∣ (lo+k)%p+i ↔ p ∣ lo+k+i := modPart
       _ ↔ p ∣ 2*(lo+k+i) := (Nat.coprime_two_right.mpr po).dvd_mul_left.symm
       _ ↔ p ∣ 2*(lo+i)+1 := by rw [full]; exact (Nat.dvd_add_iff_left (dvd_refl p)).symm

private def pulses (w p : ℕ) := multMask p ((w/p+2).log2+1)

private theorem pulse_spec {p w lo i : ℕ} (hp : 0<p) (ho : Odd p) (hi : i<w) :
    (pulses w p >>> ((lo+(p+1)/2)%p)).testBit i = true ↔ p ∣ 2*(lo+i)+1 := by
  rw [pulses,Nat.testBit_shiftRight,testBit_multMask hp, ← shift_dvd ho]
  have cap : w/p+2 < 2^((w/p+2).log2+1) := Nat.lt_log2_self
  have sp := Nat.mod_lt (lo+(p+1)/2) hp
  have rem := Nat.div_add_mod w p
  have pw := Nat.mod_lt w hp
  have cover : (lo+(p+1)/2)%p+i < p*2^((w/p+2).log2+1) := by
    apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left p cap.le)
    rw [Nat.mul_add]; omega
  simp only [cover,and_true]

private def mark (lo w : ℕ) (ps : List ℕ) : ℕ :=
  ps.foldl (fun hits p => hits ||| (pulses w p >>> ((lo+(p+1)/2)%p))) 0

private theorem mark_spec (lo w i : ℕ) (hi : i<w) (ps : List ℕ)
    (odd : ∀ p ∈ ps, 0<p ∧ Odd p) :
    (mark lo w ps).testBit i = true ↔ ∃ p ∈ ps, p ∣ 2*(lo+i)+1 := by
  let step (hits p : ℕ) := hits ||| (pulses w p >>> ((lo+(p+1)/2)%p))
  have scan (qs : List ℕ) (good : ∀ p ∈ qs, 0<p ∧ Odd p) (seed : ℕ) :
      (qs.foldl step seed).testBit i = true ↔ seed.testBit i = true ∨ ∃ p ∈ qs, p ∣ 2*(lo+i)+1 := by
    induction qs generalizing seed with
    | nil => simp
    | cons q qs ih =>
      have hq := good q List.mem_cons_self
      rw [List.foldl_cons, ih (fun p h => good p (List.mem_cons_of_mem q h))]
      simp only [step,Nat.testBit_lor,Bool.or_eq_true,pulse_spec hq.1 hq.2 hi,List.mem_cons]
      grind
  simpa only [mark,Nat.zero_testBit,Bool.false_eq_true,false_or] using scan ps odd 0

private theorem odd_prime_iff {n m : ℕ} (odd : Odd n) (large : m<n) (two : 2≤n) (cap : n < (m+1)^2) :
    (¬ ∃ p : ℕ, 2 < p ∧ p ≤ m ∧ p.Prime ∧ p ∣ n) ↔ n.Prime := by
  constructor
  · intro none
    by_contra np
    have pf := Nat.minFac_prime (show n≠1 by omega)
    have sq := Nat.minFac_sq_le_self (show 0<n by omega) np
    have bound : n.minFac ≤ m := by
      by_contra! bad
      exact (not_lt_of_ge ((Nat.pow_le_pow_left bad 2).trans sq)) cap
    have notTwo : n.minFac≠2 := by
      intro eq
      have dv : 2 ∣ n := eq ▸ Nat.minFac_dvd n
      obtain ⟨a,ha⟩ := odd
      omega
    exact none ⟨_,by have := pf.two_le; omega,bound,pf,Nat.minFac_dvd n⟩
  · rintro prime ⟨q,_,low,qprime,dv⟩
    have e := (Nat.prime_dvd_prime_iff_eq qprime prime).mp dv
    omega

private theorem count_odds (lo len : ℕ) (hlo : 1<lo) :
    Nat.count Nat.Prime (2*(lo+len)) =
      Nat.count Nat.Prime (2*lo) + Nat.count (fun i => (2*(lo+i)+1).Prime) len := by
  induction len with
  | zero => simp
  | succ len ih =>
    have notPrime : ¬(2*(lo+len)).Prime := by
      intro hp
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (dvd_mul_right 2 _)
      omega
    rw [show 2*(lo+(len+1))=(2*(lo+len)+1)+1 by omega, Nat.count_succ,
      Nat.count_succ _ (2*(lo+len)), if_neg notPrime, Nat.add_zero, ih, Nat.count_succ]
    omega
private def groupData (lo len : ℕ) : List ℕ :=
  (List.range' lo len).filter (fun q => decide (2 < q ∧ baseLeast q=q))

private def g0 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509]
private def g1 : List ℕ := [521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021]
private def g2 : List ℕ := [1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531]
private def g3 : List ℕ := [1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039]
private def g4 : List ℕ := [2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557]
private def g5 : List ℕ := [2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067]
private def g6 : List ℕ := [3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583]
private def g7 : List ℕ := [3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093]
private def g8 : List ℕ := [4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603]
private def g9 : List ℕ := [4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119]
private def g10 : List ℕ := [5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623]
private def g11 : List ℕ := [5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143]
private def g12 : List ℕ := [6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653]
private def g13 : List ℕ := [6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159]
private def g14 : List ℕ := [7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673]
private def g15 : List ℕ := [7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191]
private def g16 : List ℕ := [8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699]
private def g17 : List ℕ := [8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209]
private def g18 : List ℕ := [9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721]
private def g19 : List ℕ := [9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223]
private def g20 : List ℕ := [10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10487, 10499, 10501, 10513, 10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657, 10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739]
private def g21 : List ℕ := [10753, 10771, 10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937, 10939, 10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093, 11113, 11117, 11119, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261]
private def g22 : List ℕ := [11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11597, 11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743]
private def g23 : List ℕ := [11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011, 12037, 12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281]
private def g24 : List ℕ := [12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12457, 12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541, 12547, 12553, 12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721, 12739, 12743, 12757, 12763, 12781, 12791, 12799]
private def g25 : List ℕ := [12809, 12821, 12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917, 12919, 12923, 12941, 12953, 12959, 12967, 12973, 12979, 12983, 13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049, 13063, 13093, 13099, 13103, 13109, 13121, 13127, 13147, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13241, 13249, 13259, 13267, 13291, 13297, 13309]
private def g26 : List ℕ := [13313, 13327, 13331, 13337, 13339, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457, 13463, 13469, 13477, 13487, 13499, 13513, 13523, 13537, 13553, 13567, 13577, 13591, 13597, 13613, 13619, 13627, 13633, 13649, 13669, 13679, 13681, 13687, 13691, 13693, 13697, 13709, 13711, 13721, 13723, 13729, 13751, 13757, 13759, 13763, 13781, 13789, 13799, 13807]
private def g27 : List ℕ := [13829, 13831, 13841, 13859, 13873, 13877, 13879, 13883, 13901, 13903, 13907, 13913, 13921, 13931, 13933, 13963, 13967, 13997, 13999, 14009, 14011, 14029, 14033, 14051, 14057, 14071, 14081, 14083, 14087, 14107, 14143, 14149, 14153, 14159, 14173, 14177, 14197, 14207, 14221, 14243, 14249, 14251, 14281, 14293, 14303, 14321, 14323, 14327]
private def g28 : List ℕ := [14341, 14347, 14369, 14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449, 14461, 14479, 14489, 14503, 14519, 14533, 14537, 14543, 14549, 14551, 14557, 14561, 14563, 14591, 14593, 14621, 14627, 14629, 14633, 14639, 14653, 14657, 14669, 14683, 14699, 14713, 14717, 14723, 14731, 14737, 14741, 14747, 14753, 14759, 14767, 14771, 14779, 14783, 14797, 14813, 14821, 14827, 14831, 14843]
private def g29 : List ℕ := [14851, 14867, 14869, 14879, 14887, 14891, 14897, 14923, 14929, 14939, 14947, 14951, 14957, 14969, 14983, 15013, 15017, 15031, 15053, 15061, 15073, 15077, 15083, 15091, 15101, 15107, 15121, 15131, 15137, 15139, 15149, 15161, 15173, 15187, 15193, 15199, 15217, 15227, 15233, 15241, 15259, 15263, 15269, 15271, 15277, 15287, 15289, 15299, 15307, 15313, 15319, 15329, 15331, 15349, 15359]
private def g30 : List ℕ := [15361, 15373, 15377, 15383, 15391, 15401, 15413, 15427, 15439, 15443, 15451, 15461, 15467, 15473, 15493, 15497, 15511, 15527, 15541, 15551, 15559, 15569, 15581, 15583, 15601, 15607, 15619, 15629, 15641, 15643, 15647, 15649, 15661, 15667, 15671, 15679, 15683, 15727, 15731, 15733, 15737, 15739, 15749, 15761, 15767, 15773, 15787, 15791, 15797, 15803, 15809, 15817, 15823, 15859]
private def g31 : List ℕ := [15877, 15881, 15887, 15889, 15901, 15907, 15913, 15919, 15923, 15937, 15959, 15971, 15973, 15991, 16001, 16007, 16033, 16057, 16061, 16063, 16067, 16069, 16073, 16087, 16091, 16097, 16103, 16111, 16127, 16139, 16141, 16183, 16187, 16189, 16193, 16217, 16223, 16229, 16231, 16249, 16253, 16267, 16273, 16301, 16319, 16333, 16339, 16349, 16361, 16363, 16369, 16381]
private def g32 : List ℕ := [16411, 16417, 16421, 16427, 16433, 16447, 16451, 16453, 16477, 16481, 16487, 16493, 16519, 16529, 16547, 16553, 16561, 16567, 16573, 16603, 16607, 16619, 16631, 16633, 16649, 16651, 16657, 16661, 16673, 16691, 16693, 16699, 16703, 16729, 16741, 16747, 16759, 16763, 16787, 16811, 16823, 16829, 16831, 16843, 16871, 16879, 16883, 16889]
private def g33 : List ℕ := [16901, 16903, 16921, 16927, 16931, 16937, 16943, 16963, 16979, 16981, 16987, 16993, 17011, 17021, 17027, 17029, 17033, 17041, 17047, 17053, 17077, 17093, 17099, 17107, 17117, 17123, 17137, 17159, 17167, 17183, 17189, 17191, 17203, 17207, 17209, 17231, 17239, 17257, 17291, 17293, 17299, 17317, 17321, 17327, 17333, 17341, 17351, 17359, 17377, 17383, 17387, 17389, 17393, 17401]
private def g34 : List ℕ := [17417, 17419, 17431, 17443, 17449, 17467, 17471, 17477, 17483, 17489, 17491, 17497, 17509, 17519, 17539, 17551, 17569, 17573, 17579, 17581, 17597, 17599, 17609, 17623, 17627, 17657, 17659, 17669, 17681, 17683, 17707, 17713, 17729, 17737, 17747, 17749, 17761, 17783, 17789, 17791, 17807, 17827, 17837, 17839, 17851, 17863, 17881, 17891, 17903, 17909, 17911]
private def g35 : List ℕ := [17921, 17923, 17929, 17939, 17957, 17959, 17971, 17977, 17981, 17987, 17989, 18013, 18041, 18043, 18047, 18049, 18059, 18061, 18077, 18089, 18097, 18119, 18121, 18127, 18131, 18133, 18143, 18149, 18169, 18181, 18191, 18199, 18211, 18217, 18223, 18229, 18233, 18251, 18253, 18257, 18269, 18287, 18289, 18301, 18307, 18311, 18313, 18329, 18341, 18353, 18367, 18371, 18379, 18397, 18401, 18413, 18427]
private def g36 : List ℕ := [18433, 18439, 18443, 18451, 18457, 18461, 18481, 18493, 18503, 18517, 18521, 18523, 18539, 18541, 18553, 18583, 18587, 18593, 18617, 18637, 18661, 18671, 18679, 18691, 18701, 18713, 18719, 18731, 18743, 18749, 18757, 18773, 18787, 18793, 18797, 18803, 18839, 18859, 18869, 18899, 18911, 18913, 18917, 18919]
private def g37 : List ℕ := [18947, 18959, 18973, 18979, 19001, 19009, 19013, 19031, 19037, 19051, 19069, 19073, 19079, 19081, 19087, 19121, 19139, 19141, 19157, 19163, 19181, 19183, 19207, 19211, 19213, 19219, 19231, 19237, 19249, 19259, 19267, 19273, 19289, 19301, 19309, 19319, 19333, 19373, 19379, 19381, 19387, 19391, 19403, 19417, 19421, 19423, 19427, 19429, 19433, 19441, 19447]
private def g38 : List ℕ := [19457, 19463, 19469, 19471, 19477, 19483, 19489, 19501, 19507, 19531, 19541, 19543, 19553, 19559, 19571, 19577, 19583, 19597, 19603, 19609, 19661, 19681, 19687, 19697, 19699, 19709, 19717, 19727, 19739, 19751, 19753, 19759, 19763, 19777, 19793, 19801, 19813, 19819, 19841, 19843, 19853, 19861, 19867, 19889, 19891, 19913, 19919, 19927, 19937, 19949, 19961, 19963]
private def g39 : List ℕ := [19973, 19979, 19991, 19993, 19997, 20011, 20021, 20023, 20029, 20047, 20051, 20063, 20071, 20089, 20101, 20107, 20113, 20117, 20123, 20129, 20143, 20147, 20149, 20161, 20173, 20177, 20183, 20201, 20219, 20231, 20233, 20249, 20261, 20269, 20287, 20297, 20323, 20327, 20333, 20341, 20347, 20353, 20357, 20359, 20369, 20389, 20393, 20399, 20407, 20411, 20431, 20441, 20443, 20477, 20479]
private def g40 : List ℕ := [20483, 20507, 20509, 20521, 20533, 20543, 20549, 20551, 20563, 20593, 20599, 20611, 20627, 20639, 20641, 20663, 20681, 20693, 20707, 20717, 20719, 20731, 20743, 20747, 20749, 20753, 20759, 20771, 20773, 20789, 20807, 20809, 20849, 20857, 20873, 20879, 20887, 20897, 20899, 20903, 20921, 20929, 20939, 20947, 20959, 20963, 20981, 20983]
private def g41 : List ℕ := [21001, 21011, 21013, 21017, 21019, 21023, 21031, 21059, 21061, 21067, 21089, 21101, 21107, 21121, 21139, 21143, 21149, 21157, 21163, 21169, 21179, 21187, 21191, 21193, 21211, 21221, 21227, 21247, 21269, 21277, 21283, 21313, 21317, 21319, 21323, 21341, 21347, 21377, 21379, 21383, 21391, 21397, 21401, 21407, 21419, 21433, 21467, 21481, 21487, 21491, 21493, 21499, 21503]
private def g42 : List ℕ := [21517, 21521, 21523, 21529, 21557, 21559, 21563, 21569, 21577, 21587, 21589, 21599, 21601, 21611, 21613, 21617, 21647, 21649, 21661, 21673, 21683, 21701, 21713, 21727, 21737, 21739, 21751, 21757, 21767, 21773, 21787, 21799, 21803, 21817, 21821, 21839, 21841, 21851, 21859, 21863, 21871, 21881, 21893, 21911, 21929, 21937, 21943, 21961, 21977, 21991, 21997, 22003, 22013]
private def g43 : List ℕ := [22027, 22031, 22037, 22039, 22051, 22063, 22067, 22073, 22079, 22091, 22093, 22109, 22111, 22123, 22129, 22133, 22147, 22153, 22157, 22159, 22171, 22189, 22193, 22229, 22247, 22259, 22271, 22273, 22277, 22279, 22283, 22291, 22303, 22307, 22343, 22349, 22367, 22369, 22381, 22391, 22397, 22409, 22433, 22441, 22447, 22453, 22469, 22481, 22483, 22501, 22511]
private def g44 : List ℕ := [22531, 22541, 22543, 22549, 22567, 22571, 22573, 22613, 22619, 22621, 22637, 22639, 22643, 22651, 22669, 22679, 22691, 22697, 22699, 22709, 22717, 22721, 22727, 22739, 22741, 22751, 22769, 22777, 22783, 22787, 22807, 22811, 22817, 22853, 22859, 22861, 22871, 22877, 22901, 22907, 22921, 22937, 22943, 22961, 22963, 22973, 22993, 23003, 23011, 23017, 23021, 23027, 23029, 23039]
private def g45 : List ℕ := [23041, 23053, 23057, 23059, 23063, 23071, 23081, 23087, 23099, 23117, 23131, 23143, 23159, 23167, 23173, 23189, 23197, 23201, 23203, 23209, 23227, 23251, 23269, 23279, 23291, 23293, 23297, 23311, 23321, 23327, 23333, 23339, 23357, 23369, 23371, 23399, 23417, 23431, 23447, 23459, 23473, 23497, 23509, 23531, 23537, 23539, 23549]
private def g46 : List ℕ := [23557, 23561, 23563, 23567, 23581, 23593, 23599, 23603, 23609, 23623, 23627, 23629, 23633, 23663, 23669, 23671, 23677, 23687, 23689, 23719, 23741, 23743, 23747, 23753, 23761, 23767, 23773, 23789, 23801, 23813, 23819, 23827, 23831, 23833, 23857, 23869, 23873, 23879, 23887, 23893, 23899, 23909, 23911, 23917, 23929, 23957, 23971, 23977, 23981, 23993, 24001, 24007, 24019, 24023, 24029, 24043, 24049, 24061]
private def g47 : List ℕ := [24071, 24077, 24083, 24091, 24097, 24103, 24107, 24109, 24113, 24121, 24133, 24137, 24151, 24169, 24179, 24181, 24197, 24203, 24223, 24229, 24239, 24247, 24251, 24281, 24317, 24329, 24337, 24359, 24371, 24373, 24379, 24391, 24407, 24413, 24419, 24421, 24439, 24443, 24469, 24473, 24481, 24499, 24509, 24517, 24527, 24533, 24547, 24551, 24571]
private def g48 : List ℕ := [24593, 24611, 24623, 24631, 24659, 24671, 24677, 24683, 24691, 24697, 24709, 24733, 24749, 24763, 24767, 24781, 24793, 24799, 24809, 24821, 24841, 24847, 24851, 24859, 24877, 24889, 24907, 24917, 24919, 24923, 24943, 24953, 24967, 24971, 24977, 24979, 24989, 25013, 25031, 25033, 25037, 25057, 25073, 25087]
private def g49 : List ℕ := [25097, 25111, 25117, 25121, 25127, 25147, 25153, 25163, 25169, 25171, 25183, 25189, 25219, 25229, 25237, 25243, 25247, 25253, 25261, 25301, 25303, 25307, 25309, 25321, 25339, 25343, 25349, 25357, 25367, 25373, 25391, 25409, 25411, 25423, 25439, 25447, 25453, 25457, 25463, 25469, 25471, 25523, 25537, 25541, 25561, 25577, 25579, 25583, 25589]
private def g50 : List ℕ := [25601, 25603, 25609, 25621, 25633, 25639, 25643, 25657, 25667, 25673, 25679, 25693, 25703, 25717, 25733, 25741, 25747, 25759, 25763, 25771, 25793, 25799, 25801, 25819, 25841, 25847, 25849, 25867, 25873, 25889, 25903, 25913, 25919, 25931, 25933, 25939, 25943, 25951, 25969, 25981, 25997, 25999, 26003, 26017, 26021, 26029, 26041, 26053, 26083, 26099, 26107, 26111]
private def g51 : List ℕ := [26113, 26119, 26141, 26153, 26161, 26171, 26177, 26183, 26189, 26203, 26209, 26227, 26237, 26249, 26251, 26261, 26263, 26267, 26293, 26297, 26309, 26317, 26321, 26339, 26347, 26357, 26371, 26387, 26393, 26399, 26407, 26417, 26423, 26431, 26437, 26449, 26459, 26479, 26489, 26497, 26501, 26513, 26539, 26557, 26561, 26573, 26591, 26597]
private def g52 : List ℕ := [26627, 26633, 26641, 26647, 26669, 26681, 26683, 26687, 26693, 26699, 26701, 26711, 26713, 26717, 26723, 26729, 26731, 26737, 26759, 26777, 26783, 26801, 26813, 26821, 26833, 26839, 26849, 26861, 26863, 26879, 26881, 26891, 26893, 26903, 26921, 26927, 26947, 26951, 26953, 26959, 26981, 26987, 26993, 27011, 27017, 27031, 27043, 27059, 27061, 27067, 27073, 27077, 27091, 27103, 27107, 27109, 27127]
private def g53 : List ℕ := [27143, 27179, 27191, 27197, 27211, 27239, 27241, 27253, 27259, 27271, 27277, 27281, 27283, 27299, 27329, 27337, 27361, 27367, 27397, 27407, 27409, 27427, 27431, 27437, 27449, 27457, 27479, 27481, 27487, 27509, 27527, 27529, 27539, 27541, 27551, 27581, 27583, 27611, 27617, 27631, 27647]
private def g54 : List ℕ := [27653, 27673, 27689, 27691, 27697, 27701, 27733, 27737, 27739, 27743, 27749, 27751, 27763, 27767, 27773, 27779, 27791, 27793, 27799, 27803, 27809, 27817, 27823, 27827, 27847, 27851, 27883, 27893, 27901, 27917, 27919, 27941, 27943, 27947, 27953, 27961, 27967, 27983, 27997, 28001, 28019, 28027, 28031, 28051, 28057, 28069, 28081, 28087, 28097, 28099, 28109, 28111, 28123, 28151]
private def g55 : List ℕ := [28163, 28181, 28183, 28201, 28211, 28219, 28229, 28277, 28279, 28283, 28289, 28297, 28307, 28309, 28319, 28349, 28351, 28387, 28393, 28403, 28409, 28411, 28429, 28433, 28439, 28447, 28463, 28477, 28493, 28499, 28513, 28517, 28537, 28541, 28547, 28549, 28559, 28571, 28573, 28579, 28591, 28597, 28603, 28607, 28619, 28621, 28627, 28631, 28643, 28649, 28657, 28661, 28663, 28669]
private def g56 : List ℕ := [28687, 28697, 28703, 28711, 28723, 28729, 28751, 28753, 28759, 28771, 28789, 28793, 28807, 28813, 28817, 28837, 28843, 28859, 28867, 28871, 28879, 28901, 28909, 28921, 28927, 28933, 28949, 28961, 28979, 29009, 29017, 29021, 29023, 29027, 29033, 29059, 29063, 29077, 29101, 29123, 29129, 29131, 29137, 29147, 29153, 29167, 29173, 29179]
private def g57 : List ℕ := [29191, 29201, 29207, 29209, 29221, 29231, 29243, 29251, 29269, 29287, 29297, 29303, 29311, 29327, 29333, 29339, 29347, 29363, 29383, 29387, 29389, 29399, 29401, 29411, 29423, 29429, 29437, 29443, 29453, 29473, 29483, 29501, 29527, 29531, 29537, 29567, 29569, 29573, 29581, 29587, 29599, 29611, 29629, 29633, 29641, 29663, 29669, 29671, 29683]
private def g58 : List ℕ := [29717, 29723, 29741, 29753, 29759, 29761, 29789, 29803, 29819, 29833, 29837, 29851, 29863, 29867, 29873, 29879, 29881, 29917, 29921, 29927, 29947, 29959, 29983, 29989, 30011, 30013, 30029, 30047, 30059, 30071, 30089, 30091, 30097, 30103, 30109, 30113, 30119, 30133, 30137, 30139, 30161, 30169, 30181, 30187, 30197, 30203]
private def g59 : List ℕ := [30211, 30223, 30241, 30253, 30259, 30269, 30271, 30293, 30307, 30313, 30319, 30323, 30341, 30347, 30367, 30389, 30391, 30403, 30427, 30431, 30449, 30467, 30469, 30491, 30493, 30497, 30509, 30517, 30529, 30539, 30553, 30557, 30559, 30577, 30593, 30631, 30637, 30643, 30649, 30661, 30671, 30677, 30689, 30697, 30703, 30707, 30713]

private def groupAt : ℕ → List ℕ
  | 0 => g0
  | 1 => g1
  | 2 => g2
  | 3 => g3
  | 4 => g4
  | 5 => g5
  | 6 => g6
  | 7 => g7
  | 8 => g8
  | 9 => g9
  | 10 => g10
  | 11 => g11
  | 12 => g12
  | 13 => g13
  | 14 => g14
  | 15 => g15
  | 16 => g16
  | 17 => g17
  | 18 => g18
  | 19 => g19
  | 20 => g20
  | 21 => g21
  | 22 => g22
  | 23 => g23
  | 24 => g24
  | 25 => g25
  | 26 => g26
  | 27 => g27
  | 28 => g28
  | 29 => g29
  | 30 => g30
  | 31 => g31
  | 32 => g32
  | 33 => g33
  | 34 => g34
  | 35 => g35
  | 36 => g36
  | 37 => g37
  | 38 => g38
  | 39 => g39
  | 40 => g40
  | 41 => g41
  | 42 => g42
  | 43 => g43
  | 44 => g44
  | 45 => g45
  | 46 => g46
  | 47 => g47
  | 48 => g48
  | 49 => g49
  | 50 => g50
  | 51 => g51
  | 52 => g52
  | 53 => g53
  | 54 => g54
  | 55 => g55
  | 56 => g56
  | 57 => g57
  | 58 => g58
  | 59 => g59
  | _ => []

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem checkedGroups : ∀ j : Fin 60, groupAt j.val = groupData (512*j.val) 512 := by
  decide +kernel

private def roster (k : ℕ) := (List.range k).map groupAt

private theorem group_spec (j : ℕ) (hj : j<60) : groupAt j = groupData (512*j) 512 :=
  checkedGroups ⟨j,hj⟩

private theorem member_iff {q k : ℕ} (hk : k≤60) :
    (∃ ps ∈ roster k, q ∈ ps) ↔ 2<q ∧ q<512*k ∧ q.Prime := by
  constructor
  · rintro ⟨ps,hm,hq⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    have jk := List.mem_range.mp hj
    rw [group_spec _ (by omega),groupData,List.mem_filter,List.mem_range'_1] at hq
    obtain ⟨⟨_,high⟩,flags⟩ := hq
    obtain ⟨low,eq⟩ := of_decide_eq_true flags
    exact ⟨low,by omega,Nat.prime_def_minFac.mpr ⟨by omega,(baseLeast_eq _).symm.trans eq⟩⟩
  · rintro ⟨low,high,pr⟩
    let j := q/512
    have jk : j<k := by dsimp [j]; omega
    refine ⟨groupAt j,List.mem_map.mpr ⟨j,List.mem_range.mpr jk,rfl⟩,?_⟩
    rw [group_spec _ (by omega),groupData,List.mem_filter,List.mem_range'_1]
    refine ⟨⟨?_,?_⟩,decide_eq_true ⟨low,(baseLeast_eq _).trans pr.minFac_eq⟩⟩ <;> dsimp [j] <;> omega

private def hits (lo w k : ℕ) : ℕ :=
  (roster k).foldl (fun a ps => a ||| mark lo w ps) 0

private theorem hits_spec {lo w k i : ℕ} (hi : i<w) (hk : k≤60) :
    (hits lo w k).testBit i = true ↔ ∃ q : ℕ, 2 < q ∧ q < 512*k ∧ q.Prime ∧ q ∣ 2*(lo+i)+1 := by
  have aux (bs : List (List ℕ))
      (sub : ∀ ps ∈ bs, ps ∈ roster k) (seed : ℕ) :
      (bs.foldl (fun a ps => a ||| mark lo w ps) seed).testBit i = true ↔
        seed.testBit i = true ∨ ∃ ps ∈ bs, ∃ q ∈ ps, q ∣ 2*(lo+i)+1 := by
    induction bs generalizing seed with
    | nil => simp
    | cons ps rest ih =>
      have props (q : ℕ) (hq : q ∈ ps) : 0<q ∧ Odd q := by
        obtain ⟨low,_,prime⟩ := (member_iff hk).mp ⟨ps,sub _ List.mem_cons_self,hq⟩
        exact ⟨prime.pos,prime.odd_of_ne_two (by omega)⟩
      rw [List.foldl_cons, ih (fun s hs => sub s (List.mem_cons_of_mem ps hs)),
        Nat.testBit_lor, Bool.or_eq_true, mark_spec lo w i hi ps props]
      simp only [List.mem_cons]
      grind
  rw [hits,aux _ (fun _ h => h),Nat.zero_testBit]
  simp only [Bool.false_eq_true,false_or]
  constructor
  · rintro ⟨ps,hm,q,hq,dv⟩
    obtain ⟨low,upper,pr⟩ := (member_iff hk).mp ⟨ps,hm,hq⟩
    exact ⟨q,low,upper,pr,dv⟩
  · rintro ⟨q,low,upper,pr,dv⟩
    obtain ⟨ps,hps,hq⟩ := (member_iff hk).mpr ⟨low,upper,pr⟩
    exact ⟨ps,hps,q,hq,dv⟩

private def mask (lo w k : ℕ) :=
  let all := (1 <<< w)-1
  all ^^^ (all &&& hits lo w k)

private theorem mask_spec {lo w k i : ℕ} (hi : i<w) (hk : k≤60) (pos : 0<k)
    (lb : 512*k≤2*lo) (cap : 2*(lo+w)≤(512*k)^2) :
    (mask lo w k).testBit i = true ↔ (2*(lo+i)+1).Prime := by
  rw [mask,Nat.one_shiftLeft,Nat.testBit_xor,Nat.testBit_land,Nat.testBit_two_pow_sub_one,
    decide_eq_true hi]
  simp only [Bool.true_and,Bool.true_xor,Bool.not_eq_true',Bool.eq_false_iff, ne_eq, hits_spec hi hk]
  have odd : Odd (2*(lo+i)+1) := ⟨_,rfl⟩
  have one : 512*k-1+1=512*k := by omega
  have enough : 2*(lo+i)+1 < (512*k-1+1)^2 := by rw [one]; omega
  have pr := odd_prime_iff (m:=512*k-1) odd (by omega) (by omega) enough
  have bound (q : ℕ) : q < 512*k ↔ q ≤ 512*k-1 := by omega
  simp_rw [bound]
  exact pr

private def fastMask (w k : ℕ) : ℕ :=
  ((1 <<< w)-1)*(((1 <<< (2*w*k))-1)/((1 <<< (2*w))-1))

private def fastSwar (w k v : ℕ) : ℕ :=
  (v &&& fastMask w k) + ((v >>> w) &&& fastMask w k)

private theorem fastSwar_eq (w k v : ℕ) : fastSwar w k v = swar w k v := by
  simp only [fastSwar,fastMask,swar,evenMask,Nat.one_shiftLeft,pow_mul]

private def popStages (w : ℕ) : ℕ → ℕ → ℕ
  | 0, v => v % (1 <<< w)
  | k+1, v => popStages (2*w) k (fastSwar w (1 <<< k) v)

private theorem popStages_eq (w k v : ℕ) (hw : 0<w) : popStages w k v = dsum w (2^k) v := by
  induction k generalizing w v with
  | zero => simp [popStages,dsum,Nat.one_shiftLeft]
  | succ k ih =>
    rw [popStages, ih _ _ (by omega), fastSwar_eq, Nat.one_shiftLeft, dsum_swar hw]
    rw [pow_succ, Nat.mul_comm 2]

private def segment (word len : ℕ) := popStages 1 19 (word % (1 <<< len))

private theorem segment_eq (word len : ℕ) (bound : len≤524288) :
    segment word len = Nat.count (fun i => word.testBit i = true) len := by
  rw [segment,Nat.one_shiftLeft,popStages_eq _ _ _ (by decide),dsum_one_eq_count,
    ←count_lt_and (M:=524288) _ bound]
  apply count_congr_lt
  intro i _
  simp only [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_iff]

private theorem advance {lo len k a b hi c : ℕ} (w : len≤524288) (hk : k≤60) (kp : 0<k)
    (pl : 512*k≤2*lo) (cap : 2*(lo+524288)≤(512*k)^2)
    (prev : Nat.count Nat.Prime (2*lo) = a)
    (delta : segment (mask lo 524288 k) len = b) (add : a+b=c) (eq : 2*(lo+len)=hi) :
    Nat.count Nat.Prime hi = c := by
  rw [←eq,count_odds _ _ (by omega),prev,←add,←delta,segment_eq _ _ w]
  congr 1
  exact count_congr_lt (fun i hi => (mask_spec (lt_of_lt_of_le hi w) hk kp pl cap).symm)

private def basePrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem base_eq :
    (List.range 2359).filter (fun p => decide (2 ≤ p ∧ baseLeast p = p)) = basePrimes := by decide +kernel

private theorem mem_base {p : ℕ} : p ∈ basePrimes ↔ p < 2359 ∧ p.Prime := by
  rw [← base_eq]
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, baseLeast_eq, Nat.prime_def_minFac]

theorem window (lo len : ℕ) (hw : len ≤ 32768) (cap : lo+32768 ≤ 2359^2) :
    Nat.count Nat.Prime (lo+len) =
      Nat.count Nat.Prime lo + segCount (sieveW lo 32768 basePrimes) 0 len := by
  rw [Nat.count_add, segCount_eq _ _ hw]
  congr 1
  apply count_congr_lt
  intro i hi
  have bit := testBit_sieveW (lt_of_lt_of_le hi hw) basePrimes
    (fun d hd => (mem_base.mp hd).2.pos) (lo:=lo)
  have spec := sieve_cond_iff_prime (show lo+i < 2359^2 by omega) basePrimes (fun p hp pp =>
    mem_base.mpr ⟨by by_contra! h; nlinarith, hp⟩) (fun _ h => (mem_base.mp h).2.two_le)
  simpa only [Nat.zero_add] using (bit.trans spec).symm

private theorem step {lo len a b hi c : ℕ}
    (length : len≤32768) (cap : lo+32768≤2359^2)
    (prev : Nat.count Nat.Prime lo = a)
    (increment : segCount (sieveW lo 32768 basePrimes) 0 len = b)
    (endpt : lo+len=hi) (total : a+b=c) : Nat.count Nat.Prime hi = c := by
  rw [← endpt, window lo len length cap, prev, increment,total]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
section
private theorem at0 : Nat.count Nat.Prime 0 = 0 := rfl

private theorem inc32768 : segCount (sieveW 0 32768 basePrimes) 0 32768 = 3512 := by decide +kernel
private theorem at32768 : Nat.count Nat.Prime 32768 = 3512 :=
  step (by decide) (by decide) at0 inc32768 (by decide) (by decide)
private theorem inc65536 : segCount (sieveW 32768 32768 basePrimes) 0 32768 = 3030 := by decide +kernel
private theorem at65536 : Nat.count Nat.Prime 65536 = 6542 :=
  step (by decide) (by decide) at32768 inc65536 (by decide) (by decide)

end

private def start (b : ℕ) := 32768+524288*b
private def prefixAtWord : ℕ → ℕ
  | 0 => 0x3e2cb40e93c40366c3c0ca18902e98e00aa99e026ae6808abaa01ea88006a5ff0167d200494cc00e19200271900054b9000198e
  | 1 => 0x7a7d881db21607313fc1bd69006ba1b019f944064269c1819bf05ca4f41638000551a4c1453ce04d8260126ca7045df1c1081e4
  | 2 => 0xb4ec282c53c50adb2c82a84e70a670d028b36a09f29f426e181097e244250ee409090d823390908938e42162d1081dccc1f8c01
  | 3 => 0xee3ab43aab0f0e71e8438e3540dffc68371b660d8d9a83551d20d1b2f43387450ca852831bbb00c358482fefeb0bc253c2e2284
  | 4 => 0x126bd1448ce5d11fb378470bd1118aaa8454988111a1644386d910a926441c2b810383ec3ffddd0fc6de03e38280f557983c7239
  | 5 => 0x15e97c056c80f157a5f8550a0e150af14534c07149b438518de9142bb804fceed13bbeec4e0fa0134bfcc4c4fc512dbe084a8fca
  | 6 => 0x195f68464a07718f11cc62e7f81882c08612e0f18146405f738b17a566c5db80d17369f45bfcfb16c7ac05a40ed16588e85883eb
  | 7 => 0x1cce254725dd01c60bc070a76b1bf32006ef0c41b854b06d39741b176986b81b91aa961469c9a01a3b7486811b319cd86c6659a4
  | 8 => 0x20371908003181fca5a47e4f771f5d5a87c9bd91ef06847ae6e41e8313479323e1e15ffc777d771da8df875c8841d3b95474132b
  | 9 => 0x239aae08d91d6232e9308be1cc22c227c8a30342255e3c887e6521e978886ccc4217cffc851a7821104e483682920a3a3081b57a
  | 10 => 0x26f9f649b10df268e8689963562622e9897b40225b70d0960417254afd89454b224df23492a490247304490f4112406d908f4309
  | 11 => 0x2a54f1ca87cf729e99b0a6d0e0297eb64a524c029136eca376a128a7e80a1c9a8283cbc4a01c0827d15289e6e542765c709cbf94
  | 12 => 0x2dac154b5db4f2d417c8b42faf2cd6a5cb285372c6bd5cb0da1c2c00e48af2e722b95fbcad823d2b2b098abd60d2ac0050aa29db
  | 13 => 0x30ffa3cc32b253095b2cc181f7302b2d4bfd8122fc0e04be2e962f565e4bc852e2eebf6cbada392e813ecb92f9e2e16b90b785c3
  | 14 => 0x3450c34d06f6233e6e3ccec756337ce00cd1fe73312b40cb770532a8d5cc9cfb9323eb8cc8267c31d4908c67d15316a0a8c4d398
  | 15 => 0x379e748dda76c3734ff8dc00a536cb974da5aeb3661c14d8b34c35f8034d70cb9358e2fcd5660f352488cd3be1134ba9e0d21709
  | 16 => 0x3ae975cead3633a804a0e92e893a16fc8e7891939adb8ce5e40d39444d0e43e4038dab34e2981f387137ce0f2ab3808198df4cf6
  | 17 => 0x3e31df0f7f56b3dc8ca0f651833d5ff54f4ad793cf7048f309983c8dee4f1650c3c24b6cefc0e13bbb934ee1c5b3b526dcec7748
  | 18 => 0x4177fd1050ef5410f6c5036c9140a6c6101c9bd403dff10027153fd5604fe83d43f6c72cfcdfe83f038a4fb3be63e9aaf0f9992d
  | 19 => 0x44bb6a9121cfb4453069107bac43eabad0eda1743828c50d38d2431a0150b96c942b180909f4c64248de90852ff41e064d06b0c8
  | 20 => 0x47fd3291f250b4794f6d1d83c0472d0011be3c046c4e7d1a42f5465c8e518a22945f45bd170062458beb1155f6c4523cb113bed5
  | 21 => 0x4b3cd3d2c235c4ad4d252a831e4a6cee128e3ad4a04f9527439a499d25125a4d4493541924055048cd471226514486532920c467
  | 22 => 0x4e7ae5d391c814e13621377e384dabba135dea94d43d81343f2e4cdbcf5329fa54c73d6930ff934c0c2152f60d04ba47212dc236
  | 23 => 0x51b67c1460b31514f08d446db950e7a1942cf9950806214132575018c5d3f94af4fb13cd3df67b4f49ec13c59054ee24e13aba4f
  | 24 => 0x54f09c952f4bf54897415157a054225214fba6153bb0314e1daf5353c094c808f52ec8ed4ae37252853c949461c521dda947a8b4
  | 25 => 0x5828f915fd5ad57c1fa15e3a5b575b3455c9eab56f42ed5b0276568d1d55966d156261ed57c96555beaad562cb755578b5549069
  | 26 => 0x5b601216cb2885af95696b175d5a92851697c135a2b91567e12a59c4f3966456d595dd9164a8e958f6c8d630d6c588fe096171a2
  | 27 => 0x5e959457988f45e2ee0977ee165dc83917653bc5d6173d74b8775cfac21731e6a5c943e97183fc5c2d96d6fe8355bc6c296e4d76
  | 28 => 0x61c96bd86590f616308184bf1a60fca298325f46096201818b61602f6157ff0465fc8d097e57065f627e97cbd9a5efc1457b22bf
  | 29 => 0x64fba459322f36495a15918a26642f7918ff1a363c93ed8e57ae6362d018cbe6562fc7598b257162960e9898b95622fce587f2ac
  | 30 => 0x682c34d9fe4df67c61f59e4b4e675fd919cb40666fa08d9b1b2b6693f3d998425662def597eb1d65c7dd19652e26561c4594ba93
  | 31 => 0x6b5c129aca4256af621dab0cbe6a90319a975546a2a4e5a7dd8769c4495a644be695e555a4acd068f8591a314846892351a17d40
  | 32 => 0x6e8acf1b95f726e24f79b7c7a56dbf115b630806d591f5b498f96cf3579b301f56c8db51b16bad6c27f15afd3d36bc21fdae3cd7
  | 33 => 0x71b8081c614f271525edc47e8370ecde9c2e85470873ddc151c2702181dbfbad86fbbff9be24696f563a5bc8dbd6ef0905baf73a
  | 34 => 0x74e3fe5d2c573747ec59d1303974191e5cf99e273b3b05ce0360734e29dcc6e0c72e89b9cad70d72832bdc94173721d735c7aab1
  | 35 => 0x780f6f9df733177aa1e1dddd357744cf5dc48a376dfa2ddab2f67679f05d91ca57614a81d7876375aefcdd5f08e7549649d45ae9
  | 36 => 0x7b39379ec1a467ad3dfdea86cc7a6f1d1e8f1777a09f49e75ccd79a470de5c7de793f4e9e4335778da281e29e0f7874fd1e1097e
  | 37 => 0x7e61e6df8bcbb7dfcbf9f728f37d97f11f595867d32e45f401a07ccdce9f26c2f7c68715f0d8177c034f1ef43077b9e4c9edaf2d
  | 38 => 0x81898ea055c728124c3a03c8c980bfb120234f9805aaa600a12a7ff5991ff0d5d7f90dddfd7a327f2bfd9fbe5d47ec7001fa5206
  | 39 => 0x84b04c611f7e2844b89a10650083e6e120ed19e83821fa0d3f0a831d5460bab0982b84b20a170182536ba08835f81ee65206f0b6
  | 40 => 0x87d5dba1e8dcc8770f561cfa24870c4c21b683786a7bee19d5d5864309a18428b85de61e16b0878579cba151e528515052138b55
  | 41 => 0x8afac362b22878a96386298fa08a31a0a27fd3c89cd2ce266c1a896892a24d8c98903d022346d7889f70a21b3de883a8e62020b0
  | 42 => 0x8e1e54a37b0ce8db9f3e361ec08d5575e348d378cf14b632fc8d8c8cc5a316a038c286fe2fd8468bc3d0a2e464b8b5f5d62cb49c
  | 43 => 0x914100a443b8290dcba642aa5a90786fe411955901420e3f88248fb017a3df7ae8f4b9963c66448ee76723ad4b98e82df6394244
  | 44 => 0x946286e50c29c93fe8224f31d8939a5ba4da11993363ca4c10de92d230e4a806e926e17648f09d9209e4e475e3891a54ba45cc78
  | 45 => 0x9783aca5d4670971f66e5bb55396bb1ee5a24b5965758e58960f95f37b25704b4958f24655742c952b16e53e49994c71525252ca
  | 46 => 0x9aa411e69c91c9a4011668384599dc0ca66a7b79977dde65175d9913d2e63877498afbb661f731984bd1a6066ea97e7f8a5ed73e
  | 47 => 0x9dc3afe7647169d6008e74b7e49cfc03e73290f9c9844671986b9c341867008319bd04326e792c9b6c5266ce9879b0836a6b57e6
  | 48 => 0xa0e2c8282c2d2a07ef2e81344ca01b2627fa4b19fb727a7e150f9f534de7c86489eefafe7af7459e8bae27967979e27f2277d75b
  | 49 => 0xa4005b28f3a2aa39cbfe8dabada3391568c1c16a2d53528a8db0a271a1688fe8aa20dd5e876fa1a1aa09e85e0f5a1465b28451a1
  | 50 => 0xa71d63a9baebba6b9dc29a20b3a65647a98920da5f2776970307a58f17a957565a52b94293e6f3a4c7cb2925801a46423a90c912
  | 51 => 0xaa397aea81fa8a9d604ea6913aa9727f2a502b2a90f036a37445a8ab536a1e633a847ceea058aca7e4a829ecb1aa7810fa9d3d2c
  | 52 => 0xad54bbeb48b79acf129ab2fe27ac8df46b1713dac2a79eafe2d3abc7462ae55f5ab63b32acc869ab00736ab3b17aa9d23aa9ace4
  | 53 => 0xb06edbec0f5b9b00ba5ebf691dafa881ebddb11af4532ebc4e1daee1e72bac139ae7eb7ab9346fae1b192b7a63dadb8082b6198d
  | 54 => 0xb326a82cbd3b0b2c35d2ca4773b26021ec8b986b1fcbdec72cc4b19964ec59ef4b135dbac410d5b0d27f2c282ea
  | _ => 0
private def prefixAt (b : ℕ) := (prefixAtWord (b/16) >>> (26*(b%16))) % (1 <<< 26)
private def levelAtWord : ℕ → ℕ
  | 0 => 0x2482081c71c71861451440c3
  | 1 => 0x30c2cb2cb2cb28a28a249249
  | 2 => 0x38e38e38e34d34d34d34c30c
  | 3 => 0x4504104104103cf3cf3cf3cf
  | 4 => 0x492492492492451451451451
  | 5 => 0x5145145144d34d34d34d34d3
  | 6 => 0x596555555555555555554514
  | 7 => 0x5d75d75d75d7596596596596
  | 8 => 0x6586186186186186185d75d7
  | 9 => 0x69a69a659659659659659659
  | 10 => 0x6db6db6db6db69a69a69a69a
  | 11 => 0x71c71c71c71c71c6db6db6db
  | 12 => 0x75d75d75d75d75d75d75c71c
  | 13 => 0x79e79e79e79e79e79e79e75d
  | 14 => 0x7df7df7df7df7df7df7df7df
  | 15 => 0x860820820820820820820820
  | 16 => 0x861861861861861861861861
  | 17 => 0x8a28a28a28a28a28a28a28a2
  | 18 => 0x8e38e38e38e38e38e38e38e3
  | 19 => 0x9249249249249249249248e3
  | 20 => 0x965965965965965965964924
  | 21 => 0x9a69a69a69a69a6965965965
  | 22 => 0x9e79e79e79e79a69a69a69a6
  | 23 => 0xa28a289e79e79e79e79e79e7
  | 24 => 0xa68a28a28a28a28a28a28a28
  | 25 => 0xa69a69a69a69a69a69a69a69
  | 26 => 0xaaaaaaaaaaaaaaaaaaa69a69
  | 27 => 0xaebaebaebaebaaaaaaaaaaaa
  | 28 => 0xb2caebaebaebaebaebaebaeb
  | 29 => 0xb2cb2cb2cb2cb2cb2cb2cb2c
  | 30 => 0xb6db6db6db6db6db6db6cb2c
  | 31 => 0xbaebaebaeb6db6db6db6db6d
  | 32 => 0xbaebaebaebaebaebaebaebae
  | 33 => 0xbefbefbefbefbefbefbefbef
  | 34 => 0xc30c30c30c30befbefbefbef
  | 35 => 0xc70c30c30c30c30c30c30c30
  | 36 => 0xc71c71c71c71c71c71c71c71
  | 37 => 0xcb2cb2cb2cb2c71c71c71c71
  | 38 => 0xcb2cb2cb2cb2cb2cb2cb2cb2
  | 39 => 0xcf3cf3cf3cf3cf3cf3cf3cf3
  | 40 => 0xd34d34d34cf3cf3cf3cf3cf3
  | 41 => 0xd34d34d34d34d34d34d34d34
  | 42 => 0xd75d75d75d75d75d75d74d34
  | 43 => 0xdb6d75d75d75d75d75d75d75
  | 44 => 0xdb6db6db6db6db6db6db6db6
  | 45 => 0xdf7df7df7df7db6db6db6db6
  | 46 => 0xdf7df7df7df7df7df7df7df7
  | 47 => 0xe38e38e38e38e38e38df7df7
  | 48 => 0xe78e38e38e38e38e38e38e38
  | 49 => 0xe79e79e79e79e79e79e79e79
  | 50 => 0xebaebae79e79e79e79e79e79
  | 51 => 0xebaebaebaebaebaebaebaeba
  | 52 => 0xefbefbefbefbebaebaebaeba
  | 53 => 0xefbefbefbefbefbefbefbefb
  | 54 => 0x3cf3cf3cf3cefbefbefb
  | _ => 0
private def levelAt (b : ℕ) := (levelAtWord (b/16) >>> (6*(b%16))) % (1 <<< 6)

private def entryOk (b : ℕ) : Bool :=
  if b ≥ 877 then true else
  let lo := start b
  let k := levelAt b
  decide (0 < k ∧ k ≤ 60 ∧ 512*k ≤ 2*lo ∧ 2*(lo+524288) ≤ (512*k)^2) &&
    (prefixAt b + segment (mask lo 524288 k) 524288 == prefixAt (b+1))

private def allOk : ℕ → ℕ → Bool
  | 0, b => entryOk b
  | k+1, b => allOk k b && allOk k (b+2^k)

private theorem both {k b : ℕ} (a : allOk k b = true) (c : allOk k (b+2^k) = true) :
    allOk (k+1) b = true := by simp only [allOk,a,c,Bool.and_self]

private theorem single {k i b : ℕ} (h : allOk k i = true) (lo : i≤b) (high : b < i+2^k) :
    entryOk b = true := by
  induction k generalizing i with
  | zero =>
    have eq : b=i := by simp only [pow_zero] at high; omega
    subst b; exact h
  | succ k ih =>
    obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp h
    rw [pow_succ] at high
    by_cases left : b < i+2^k
    · exact ih a lo left
    · exact ih c (by omega) (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
section
private theorem ok2_0 : allOk 2 0 = true := by decide +kernel
private theorem ok2_4 : allOk 2 4 = true := by decide +kernel
private theorem ok2_8 : allOk 2 8 = true := by decide +kernel
private theorem ok2_12 : allOk 2 12 = true := by decide +kernel
private theorem ok2_16 : allOk 2 16 = true := by decide +kernel
private theorem ok2_20 : allOk 2 20 = true := by decide +kernel
private theorem ok2_24 : allOk 2 24 = true := by decide +kernel
private theorem ok2_28 : allOk 2 28 = true := by decide +kernel
private theorem ok2_32 : allOk 2 32 = true := by decide +kernel
private theorem ok2_36 : allOk 2 36 = true := by decide +kernel
private theorem ok2_40 : allOk 2 40 = true := by decide +kernel
private theorem ok2_44 : allOk 2 44 = true := by decide +kernel
private theorem ok2_48 : allOk 2 48 = true := by decide +kernel
private theorem ok2_52 : allOk 2 52 = true := by decide +kernel
private theorem ok2_56 : allOk 2 56 = true := by decide +kernel
private theorem ok2_60 : allOk 2 60 = true := by decide +kernel
private theorem ok2_64 : allOk 2 64 = true := by decide +kernel
private theorem ok2_68 : allOk 2 68 = true := by decide +kernel
private theorem ok2_72 : allOk 2 72 = true := by decide +kernel
private theorem ok2_76 : allOk 2 76 = true := by decide +kernel
private theorem ok2_80 : allOk 2 80 = true := by decide +kernel
private theorem ok2_84 : allOk 2 84 = true := by decide +kernel
private theorem ok2_88 : allOk 2 88 = true := by decide +kernel
private theorem ok2_92 : allOk 2 92 = true := by decide +kernel
private theorem ok2_96 : allOk 2 96 = true := by decide +kernel
private theorem ok2_100 : allOk 2 100 = true := by decide +kernel
private theorem ok2_104 : allOk 2 104 = true := by decide +kernel
private theorem ok2_108 : allOk 2 108 = true := by decide +kernel
private theorem ok2_112 : allOk 2 112 = true := by decide +kernel
private theorem ok2_116 : allOk 2 116 = true := by decide +kernel
private theorem ok2_120 : allOk 2 120 = true := by decide +kernel
private theorem ok2_124 : allOk 2 124 = true := by decide +kernel
private theorem ok2_128 : allOk 2 128 = true := by decide +kernel
private theorem ok2_132 : allOk 2 132 = true := by decide +kernel
private theorem ok2_136 : allOk 2 136 = true := by decide +kernel
private theorem ok2_140 : allOk 2 140 = true := by decide +kernel
private theorem ok2_144 : allOk 2 144 = true := by decide +kernel
private theorem ok2_148 : allOk 2 148 = true := by decide +kernel
private theorem ok2_152 : allOk 2 152 = true := by decide +kernel
private theorem ok2_156 : allOk 2 156 = true := by decide +kernel
private theorem ok2_160 : allOk 2 160 = true := by decide +kernel
private theorem ok2_164 : allOk 2 164 = true := by decide +kernel
private theorem ok2_168 : allOk 2 168 = true := by decide +kernel
private theorem ok2_172 : allOk 2 172 = true := by decide +kernel
private theorem ok2_176 : allOk 2 176 = true := by decide +kernel
private theorem ok2_180 : allOk 2 180 = true := by decide +kernel
private theorem ok2_184 : allOk 2 184 = true := by decide +kernel
private theorem ok2_188 : allOk 2 188 = true := by decide +kernel
private theorem ok2_192 : allOk 2 192 = true := by decide +kernel
private theorem ok2_196 : allOk 2 196 = true := by decide +kernel
private theorem ok2_200 : allOk 2 200 = true := by decide +kernel
private theorem ok2_204 : allOk 2 204 = true := by decide +kernel
private theorem ok2_208 : allOk 2 208 = true := by decide +kernel
private theorem ok2_212 : allOk 2 212 = true := by decide +kernel
private theorem ok2_216 : allOk 2 216 = true := by decide +kernel
private theorem ok2_220 : allOk 2 220 = true := by decide +kernel
private theorem ok2_224 : allOk 2 224 = true := by decide +kernel
private theorem ok2_228 : allOk 2 228 = true := by decide +kernel
private theorem ok2_232 : allOk 2 232 = true := by decide +kernel
private theorem ok2_236 : allOk 2 236 = true := by decide +kernel
private theorem ok2_240 : allOk 2 240 = true := by decide +kernel
private theorem ok2_244 : allOk 2 244 = true := by decide +kernel
private theorem ok2_248 : allOk 2 248 = true := by decide +kernel
private theorem ok2_252 : allOk 2 252 = true := by decide +kernel
private theorem ok2_256 : allOk 2 256 = true := by decide +kernel
private theorem ok2_260 : allOk 2 260 = true := by decide +kernel
private theorem ok2_264 : allOk 2 264 = true := by decide +kernel
private theorem ok2_268 : allOk 2 268 = true := by decide +kernel
private theorem ok2_272 : allOk 2 272 = true := by decide +kernel
private theorem ok2_276 : allOk 2 276 = true := by decide +kernel
private theorem ok2_280 : allOk 2 280 = true := by decide +kernel
private theorem ok2_284 : allOk 2 284 = true := by decide +kernel
private theorem ok2_288 : allOk 2 288 = true := by decide +kernel
private theorem ok2_292 : allOk 2 292 = true := by decide +kernel
private theorem ok2_296 : allOk 2 296 = true := by decide +kernel
private theorem ok2_300 : allOk 2 300 = true := by decide +kernel
private theorem ok2_304 : allOk 2 304 = true := by decide +kernel
private theorem ok2_308 : allOk 2 308 = true := by decide +kernel
private theorem ok2_312 : allOk 2 312 = true := by decide +kernel
private theorem ok2_316 : allOk 2 316 = true := by decide +kernel
private theorem ok2_320 : allOk 2 320 = true := by decide +kernel
private theorem ok2_324 : allOk 2 324 = true := by decide +kernel
private theorem ok2_328 : allOk 2 328 = true := by decide +kernel
private theorem ok2_332 : allOk 2 332 = true := by decide +kernel
private theorem ok2_336 : allOk 2 336 = true := by decide +kernel
private theorem ok2_340 : allOk 2 340 = true := by decide +kernel
private theorem ok2_344 : allOk 2 344 = true := by decide +kernel
private theorem ok2_348 : allOk 2 348 = true := by decide +kernel
private theorem ok2_352 : allOk 2 352 = true := by decide +kernel
private theorem ok2_356 : allOk 2 356 = true := by decide +kernel
private theorem ok2_360 : allOk 2 360 = true := by decide +kernel
private theorem ok2_364 : allOk 2 364 = true := by decide +kernel
private theorem ok2_368 : allOk 2 368 = true := by decide +kernel
private theorem ok2_372 : allOk 2 372 = true := by decide +kernel
private theorem ok2_376 : allOk 2 376 = true := by decide +kernel
private theorem ok2_380 : allOk 2 380 = true := by decide +kernel
private theorem ok2_384 : allOk 2 384 = true := by decide +kernel
private theorem ok2_388 : allOk 2 388 = true := by decide +kernel
private theorem ok2_392 : allOk 2 392 = true := by decide +kernel
private theorem ok2_396 : allOk 2 396 = true := by decide +kernel
private theorem ok2_400 : allOk 2 400 = true := by decide +kernel
private theorem ok2_404 : allOk 2 404 = true := by decide +kernel
private theorem ok2_408 : allOk 2 408 = true := by decide +kernel
private theorem ok2_412 : allOk 2 412 = true := by decide +kernel
private theorem ok2_416 : allOk 2 416 = true := by decide +kernel
private theorem ok2_420 : allOk 2 420 = true := by decide +kernel
private theorem ok2_424 : allOk 2 424 = true := by decide +kernel
private theorem ok2_428 : allOk 2 428 = true := by decide +kernel
private theorem ok2_432 : allOk 2 432 = true := by decide +kernel
private theorem ok2_436 : allOk 2 436 = true := by decide +kernel
private theorem ok2_440 : allOk 2 440 = true := by decide +kernel
private theorem ok2_444 : allOk 2 444 = true := by decide +kernel
private theorem ok2_448 : allOk 2 448 = true := by decide +kernel
private theorem ok2_452 : allOk 2 452 = true := by decide +kernel
private theorem ok2_456 : allOk 2 456 = true := by decide +kernel
private theorem ok2_460 : allOk 2 460 = true := by decide +kernel
private theorem ok2_464 : allOk 2 464 = true := by decide +kernel
private theorem ok2_468 : allOk 2 468 = true := by decide +kernel
private theorem ok2_472 : allOk 2 472 = true := by decide +kernel
private theorem ok2_476 : allOk 2 476 = true := by decide +kernel
private theorem ok2_480 : allOk 2 480 = true := by decide +kernel
private theorem ok2_484 : allOk 2 484 = true := by decide +kernel
private theorem ok2_488 : allOk 2 488 = true := by decide +kernel
private theorem ok2_492 : allOk 2 492 = true := by decide +kernel
private theorem ok2_496 : allOk 2 496 = true := by decide +kernel
private theorem ok2_500 : allOk 2 500 = true := by decide +kernel
private theorem ok2_504 : allOk 2 504 = true := by decide +kernel
private theorem ok2_508 : allOk 2 508 = true := by decide +kernel
private theorem ok2_512 : allOk 2 512 = true := by decide +kernel
private theorem ok2_516 : allOk 2 516 = true := by decide +kernel
private theorem ok2_520 : allOk 2 520 = true := by decide +kernel
private theorem ok2_524 : allOk 2 524 = true := by decide +kernel
private theorem ok2_528 : allOk 2 528 = true := by decide +kernel
private theorem ok2_532 : allOk 2 532 = true := by decide +kernel
private theorem ok2_536 : allOk 2 536 = true := by decide +kernel
private theorem ok2_540 : allOk 2 540 = true := by decide +kernel
private theorem ok2_544 : allOk 2 544 = true := by decide +kernel
private theorem ok2_548 : allOk 2 548 = true := by decide +kernel
private theorem ok2_552 : allOk 2 552 = true := by decide +kernel
private theorem ok2_556 : allOk 2 556 = true := by decide +kernel
private theorem ok2_560 : allOk 2 560 = true := by decide +kernel
private theorem ok2_564 : allOk 2 564 = true := by decide +kernel
private theorem ok2_568 : allOk 2 568 = true := by decide +kernel
private theorem ok2_572 : allOk 2 572 = true := by decide +kernel
private theorem ok2_576 : allOk 2 576 = true := by decide +kernel
private theorem ok2_580 : allOk 2 580 = true := by decide +kernel
private theorem ok2_584 : allOk 2 584 = true := by decide +kernel
private theorem ok2_588 : allOk 2 588 = true := by decide +kernel
private theorem ok2_592 : allOk 2 592 = true := by decide +kernel
private theorem ok2_596 : allOk 2 596 = true := by decide +kernel
private theorem ok2_600 : allOk 2 600 = true := by decide +kernel
private theorem ok2_604 : allOk 2 604 = true := by decide +kernel
private theorem ok2_608 : allOk 2 608 = true := by decide +kernel
private theorem ok2_612 : allOk 2 612 = true := by decide +kernel
private theorem ok2_616 : allOk 2 616 = true := by decide +kernel
private theorem ok2_620 : allOk 2 620 = true := by decide +kernel
private theorem ok2_624 : allOk 2 624 = true := by decide +kernel
private theorem ok2_628 : allOk 2 628 = true := by decide +kernel
private theorem ok2_632 : allOk 2 632 = true := by decide +kernel
private theorem ok2_636 : allOk 2 636 = true := by decide +kernel
private theorem ok2_640 : allOk 2 640 = true := by decide +kernel
private theorem ok2_644 : allOk 2 644 = true := by decide +kernel
private theorem ok2_648 : allOk 2 648 = true := by decide +kernel
private theorem ok2_652 : allOk 2 652 = true := by decide +kernel
private theorem ok2_656 : allOk 2 656 = true := by decide +kernel
private theorem ok2_660 : allOk 2 660 = true := by decide +kernel
private theorem ok2_664 : allOk 2 664 = true := by decide +kernel
private theorem ok2_668 : allOk 2 668 = true := by decide +kernel
private theorem ok2_672 : allOk 2 672 = true := by decide +kernel
private theorem ok2_676 : allOk 2 676 = true := by decide +kernel
private theorem ok2_680 : allOk 2 680 = true := by decide +kernel
private theorem ok2_684 : allOk 2 684 = true := by decide +kernel
private theorem ok2_688 : allOk 2 688 = true := by decide +kernel
private theorem ok2_692 : allOk 2 692 = true := by decide +kernel
private theorem ok2_696 : allOk 2 696 = true := by decide +kernel
private theorem ok2_700 : allOk 2 700 = true := by decide +kernel
private theorem ok2_704 : allOk 2 704 = true := by decide +kernel
private theorem ok2_708 : allOk 2 708 = true := by decide +kernel
private theorem ok2_712 : allOk 2 712 = true := by decide +kernel
private theorem ok2_716 : allOk 2 716 = true := by decide +kernel
private theorem ok2_720 : allOk 2 720 = true := by decide +kernel
private theorem ok2_724 : allOk 2 724 = true := by decide +kernel
private theorem ok2_728 : allOk 2 728 = true := by decide +kernel
private theorem ok2_732 : allOk 2 732 = true := by decide +kernel
private theorem ok2_736 : allOk 2 736 = true := by decide +kernel
private theorem ok2_740 : allOk 2 740 = true := by decide +kernel
private theorem ok2_744 : allOk 2 744 = true := by decide +kernel
private theorem ok2_748 : allOk 2 748 = true := by decide +kernel
private theorem ok2_752 : allOk 2 752 = true := by decide +kernel
private theorem ok2_756 : allOk 2 756 = true := by decide +kernel
private theorem ok2_760 : allOk 2 760 = true := by decide +kernel
private theorem ok2_764 : allOk 2 764 = true := by decide +kernel
private theorem ok2_768 : allOk 2 768 = true := by decide +kernel
private theorem ok2_772 : allOk 2 772 = true := by decide +kernel
private theorem ok2_776 : allOk 2 776 = true := by decide +kernel
private theorem ok2_780 : allOk 2 780 = true := by decide +kernel
private theorem ok2_784 : allOk 2 784 = true := by decide +kernel
private theorem ok2_788 : allOk 2 788 = true := by decide +kernel
private theorem ok2_792 : allOk 2 792 = true := by decide +kernel
private theorem ok2_796 : allOk 2 796 = true := by decide +kernel
private theorem ok2_800 : allOk 2 800 = true := by decide +kernel
private theorem ok2_804 : allOk 2 804 = true := by decide +kernel
private theorem ok2_808 : allOk 2 808 = true := by decide +kernel
private theorem ok2_812 : allOk 2 812 = true := by decide +kernel
private theorem ok2_816 : allOk 2 816 = true := by decide +kernel
private theorem ok2_820 : allOk 2 820 = true := by decide +kernel
private theorem ok2_824 : allOk 2 824 = true := by decide +kernel
private theorem ok2_828 : allOk 2 828 = true := by decide +kernel
private theorem ok2_832 : allOk 2 832 = true := by decide +kernel
private theorem ok2_836 : allOk 2 836 = true := by decide +kernel
private theorem ok2_840 : allOk 2 840 = true := by decide +kernel
private theorem ok2_844 : allOk 2 844 = true := by decide +kernel
private theorem ok2_848 : allOk 2 848 = true := by decide +kernel
private theorem ok2_852 : allOk 2 852 = true := by decide +kernel
private theorem ok2_856 : allOk 2 856 = true := by decide +kernel
private theorem ok2_860 : allOk 2 860 = true := by decide +kernel
private theorem ok2_864 : allOk 2 864 = true := by decide +kernel
private theorem ok2_868 : allOk 2 868 = true := by decide +kernel
private theorem ok2_872 : allOk 2 872 = true := by decide +kernel
private theorem ok2_876 : allOk 2 876 = true := by decide +kernel
private theorem ok2_880 : allOk 2 880 = true := by decide +kernel
private theorem ok2_884 : allOk 2 884 = true := by decide +kernel
private theorem ok2_888 : allOk 2 888 = true := by decide +kernel
private theorem ok2_892 : allOk 2 892 = true := by decide +kernel
private theorem ok2_896 : allOk 2 896 = true := by decide +kernel
private theorem ok2_900 : allOk 2 900 = true := by decide +kernel
private theorem ok2_904 : allOk 2 904 = true := by decide +kernel
private theorem ok2_908 : allOk 2 908 = true := by decide +kernel
private theorem ok2_912 : allOk 2 912 = true := by decide +kernel
private theorem ok2_916 : allOk 2 916 = true := by decide +kernel
private theorem ok2_920 : allOk 2 920 = true := by decide +kernel
private theorem ok2_924 : allOk 2 924 = true := by decide +kernel
private theorem ok2_928 : allOk 2 928 = true := by decide +kernel
private theorem ok2_932 : allOk 2 932 = true := by decide +kernel
private theorem ok2_936 : allOk 2 936 = true := by decide +kernel
private theorem ok2_940 : allOk 2 940 = true := by decide +kernel
private theorem ok2_944 : allOk 2 944 = true := by decide +kernel
private theorem ok2_948 : allOk 2 948 = true := by decide +kernel
private theorem ok2_952 : allOk 2 952 = true := by decide +kernel
private theorem ok2_956 : allOk 2 956 = true := by decide +kernel
private theorem ok2_960 : allOk 2 960 = true := by decide +kernel
private theorem ok2_964 : allOk 2 964 = true := by decide +kernel
private theorem ok2_968 : allOk 2 968 = true := by decide +kernel
private theorem ok2_972 : allOk 2 972 = true := by decide +kernel
private theorem ok2_976 : allOk 2 976 = true := by decide +kernel
private theorem ok2_980 : allOk 2 980 = true := by decide +kernel
private theorem ok2_984 : allOk 2 984 = true := by decide +kernel
private theorem ok2_988 : allOk 2 988 = true := by decide +kernel
private theorem ok2_992 : allOk 2 992 = true := by decide +kernel
private theorem ok2_996 : allOk 2 996 = true := by decide +kernel
private theorem ok2_1000 : allOk 2 1000 = true := by decide +kernel
private theorem ok2_1004 : allOk 2 1004 = true := by decide +kernel
private theorem ok2_1008 : allOk 2 1008 = true := by decide +kernel
private theorem ok2_1012 : allOk 2 1012 = true := by decide +kernel
private theorem ok2_1016 : allOk 2 1016 = true := by decide +kernel
private theorem ok2_1020 : allOk 2 1020 = true := by decide +kernel
private theorem ok3_0 : allOk 3 0 = true := both ok2_0 ok2_4
private theorem ok3_8 : allOk 3 8 = true := both ok2_8 ok2_12
private theorem ok3_16 : allOk 3 16 = true := both ok2_16 ok2_20
private theorem ok3_24 : allOk 3 24 = true := both ok2_24 ok2_28
private theorem ok3_32 : allOk 3 32 = true := both ok2_32 ok2_36
private theorem ok3_40 : allOk 3 40 = true := both ok2_40 ok2_44
private theorem ok3_48 : allOk 3 48 = true := both ok2_48 ok2_52
private theorem ok3_56 : allOk 3 56 = true := both ok2_56 ok2_60
private theorem ok3_64 : allOk 3 64 = true := both ok2_64 ok2_68
private theorem ok3_72 : allOk 3 72 = true := both ok2_72 ok2_76
private theorem ok3_80 : allOk 3 80 = true := both ok2_80 ok2_84
private theorem ok3_88 : allOk 3 88 = true := both ok2_88 ok2_92
private theorem ok3_96 : allOk 3 96 = true := both ok2_96 ok2_100
private theorem ok3_104 : allOk 3 104 = true := both ok2_104 ok2_108
private theorem ok3_112 : allOk 3 112 = true := both ok2_112 ok2_116
private theorem ok3_120 : allOk 3 120 = true := both ok2_120 ok2_124
private theorem ok3_128 : allOk 3 128 = true := both ok2_128 ok2_132
private theorem ok3_136 : allOk 3 136 = true := both ok2_136 ok2_140
private theorem ok3_144 : allOk 3 144 = true := both ok2_144 ok2_148
private theorem ok3_152 : allOk 3 152 = true := both ok2_152 ok2_156
private theorem ok3_160 : allOk 3 160 = true := both ok2_160 ok2_164
private theorem ok3_168 : allOk 3 168 = true := both ok2_168 ok2_172
private theorem ok3_176 : allOk 3 176 = true := both ok2_176 ok2_180
private theorem ok3_184 : allOk 3 184 = true := both ok2_184 ok2_188
private theorem ok3_192 : allOk 3 192 = true := both ok2_192 ok2_196
private theorem ok3_200 : allOk 3 200 = true := both ok2_200 ok2_204
private theorem ok3_208 : allOk 3 208 = true := both ok2_208 ok2_212
private theorem ok3_216 : allOk 3 216 = true := both ok2_216 ok2_220
private theorem ok3_224 : allOk 3 224 = true := both ok2_224 ok2_228
private theorem ok3_232 : allOk 3 232 = true := both ok2_232 ok2_236
private theorem ok3_240 : allOk 3 240 = true := both ok2_240 ok2_244
private theorem ok3_248 : allOk 3 248 = true := both ok2_248 ok2_252
private theorem ok3_256 : allOk 3 256 = true := both ok2_256 ok2_260
private theorem ok3_264 : allOk 3 264 = true := both ok2_264 ok2_268
private theorem ok3_272 : allOk 3 272 = true := both ok2_272 ok2_276
private theorem ok3_280 : allOk 3 280 = true := both ok2_280 ok2_284
private theorem ok3_288 : allOk 3 288 = true := both ok2_288 ok2_292
private theorem ok3_296 : allOk 3 296 = true := both ok2_296 ok2_300
private theorem ok3_304 : allOk 3 304 = true := both ok2_304 ok2_308
private theorem ok3_312 : allOk 3 312 = true := both ok2_312 ok2_316
private theorem ok3_320 : allOk 3 320 = true := both ok2_320 ok2_324
private theorem ok3_328 : allOk 3 328 = true := both ok2_328 ok2_332
private theorem ok3_336 : allOk 3 336 = true := both ok2_336 ok2_340
private theorem ok3_344 : allOk 3 344 = true := both ok2_344 ok2_348
private theorem ok3_352 : allOk 3 352 = true := both ok2_352 ok2_356
private theorem ok3_360 : allOk 3 360 = true := both ok2_360 ok2_364
private theorem ok3_368 : allOk 3 368 = true := both ok2_368 ok2_372
private theorem ok3_376 : allOk 3 376 = true := both ok2_376 ok2_380
private theorem ok3_384 : allOk 3 384 = true := both ok2_384 ok2_388
private theorem ok3_392 : allOk 3 392 = true := both ok2_392 ok2_396
private theorem ok3_400 : allOk 3 400 = true := both ok2_400 ok2_404
private theorem ok3_408 : allOk 3 408 = true := both ok2_408 ok2_412
private theorem ok3_416 : allOk 3 416 = true := both ok2_416 ok2_420
private theorem ok3_424 : allOk 3 424 = true := both ok2_424 ok2_428
private theorem ok3_432 : allOk 3 432 = true := both ok2_432 ok2_436
private theorem ok3_440 : allOk 3 440 = true := both ok2_440 ok2_444
private theorem ok3_448 : allOk 3 448 = true := both ok2_448 ok2_452
private theorem ok3_456 : allOk 3 456 = true := both ok2_456 ok2_460
private theorem ok3_464 : allOk 3 464 = true := both ok2_464 ok2_468
private theorem ok3_472 : allOk 3 472 = true := both ok2_472 ok2_476
private theorem ok3_480 : allOk 3 480 = true := both ok2_480 ok2_484
private theorem ok3_488 : allOk 3 488 = true := both ok2_488 ok2_492
private theorem ok3_496 : allOk 3 496 = true := both ok2_496 ok2_500
private theorem ok3_504 : allOk 3 504 = true := both ok2_504 ok2_508
private theorem ok3_512 : allOk 3 512 = true := both ok2_512 ok2_516
private theorem ok3_520 : allOk 3 520 = true := both ok2_520 ok2_524
private theorem ok3_528 : allOk 3 528 = true := both ok2_528 ok2_532
private theorem ok3_536 : allOk 3 536 = true := both ok2_536 ok2_540
private theorem ok3_544 : allOk 3 544 = true := both ok2_544 ok2_548
private theorem ok3_552 : allOk 3 552 = true := both ok2_552 ok2_556
private theorem ok3_560 : allOk 3 560 = true := both ok2_560 ok2_564
private theorem ok3_568 : allOk 3 568 = true := both ok2_568 ok2_572
private theorem ok3_576 : allOk 3 576 = true := both ok2_576 ok2_580
private theorem ok3_584 : allOk 3 584 = true := both ok2_584 ok2_588
private theorem ok3_592 : allOk 3 592 = true := both ok2_592 ok2_596
private theorem ok3_600 : allOk 3 600 = true := both ok2_600 ok2_604
private theorem ok3_608 : allOk 3 608 = true := both ok2_608 ok2_612
private theorem ok3_616 : allOk 3 616 = true := both ok2_616 ok2_620
private theorem ok3_624 : allOk 3 624 = true := both ok2_624 ok2_628
private theorem ok3_632 : allOk 3 632 = true := both ok2_632 ok2_636
private theorem ok3_640 : allOk 3 640 = true := both ok2_640 ok2_644
private theorem ok3_648 : allOk 3 648 = true := both ok2_648 ok2_652
private theorem ok3_656 : allOk 3 656 = true := both ok2_656 ok2_660
private theorem ok3_664 : allOk 3 664 = true := both ok2_664 ok2_668
private theorem ok3_672 : allOk 3 672 = true := both ok2_672 ok2_676
private theorem ok3_680 : allOk 3 680 = true := both ok2_680 ok2_684
private theorem ok3_688 : allOk 3 688 = true := both ok2_688 ok2_692
private theorem ok3_696 : allOk 3 696 = true := both ok2_696 ok2_700
private theorem ok3_704 : allOk 3 704 = true := both ok2_704 ok2_708
private theorem ok3_712 : allOk 3 712 = true := both ok2_712 ok2_716
private theorem ok3_720 : allOk 3 720 = true := both ok2_720 ok2_724
private theorem ok3_728 : allOk 3 728 = true := both ok2_728 ok2_732
private theorem ok3_736 : allOk 3 736 = true := both ok2_736 ok2_740
private theorem ok3_744 : allOk 3 744 = true := both ok2_744 ok2_748
private theorem ok3_752 : allOk 3 752 = true := both ok2_752 ok2_756
private theorem ok3_760 : allOk 3 760 = true := both ok2_760 ok2_764
private theorem ok3_768 : allOk 3 768 = true := both ok2_768 ok2_772
private theorem ok3_776 : allOk 3 776 = true := both ok2_776 ok2_780
private theorem ok3_784 : allOk 3 784 = true := both ok2_784 ok2_788
private theorem ok3_792 : allOk 3 792 = true := both ok2_792 ok2_796
private theorem ok3_800 : allOk 3 800 = true := both ok2_800 ok2_804
private theorem ok3_808 : allOk 3 808 = true := both ok2_808 ok2_812
private theorem ok3_816 : allOk 3 816 = true := both ok2_816 ok2_820
private theorem ok3_824 : allOk 3 824 = true := both ok2_824 ok2_828
private theorem ok3_832 : allOk 3 832 = true := both ok2_832 ok2_836
private theorem ok3_840 : allOk 3 840 = true := both ok2_840 ok2_844
private theorem ok3_848 : allOk 3 848 = true := both ok2_848 ok2_852
private theorem ok3_856 : allOk 3 856 = true := both ok2_856 ok2_860
private theorem ok3_864 : allOk 3 864 = true := both ok2_864 ok2_868
private theorem ok3_872 : allOk 3 872 = true := both ok2_872 ok2_876
private theorem ok3_880 : allOk 3 880 = true := both ok2_880 ok2_884
private theorem ok3_888 : allOk 3 888 = true := both ok2_888 ok2_892
private theorem ok3_896 : allOk 3 896 = true := both ok2_896 ok2_900
private theorem ok3_904 : allOk 3 904 = true := both ok2_904 ok2_908
private theorem ok3_912 : allOk 3 912 = true := both ok2_912 ok2_916
private theorem ok3_920 : allOk 3 920 = true := both ok2_920 ok2_924
private theorem ok3_928 : allOk 3 928 = true := both ok2_928 ok2_932
private theorem ok3_936 : allOk 3 936 = true := both ok2_936 ok2_940
private theorem ok3_944 : allOk 3 944 = true := both ok2_944 ok2_948
private theorem ok3_952 : allOk 3 952 = true := both ok2_952 ok2_956
private theorem ok3_960 : allOk 3 960 = true := both ok2_960 ok2_964
private theorem ok3_968 : allOk 3 968 = true := both ok2_968 ok2_972
private theorem ok3_976 : allOk 3 976 = true := both ok2_976 ok2_980
private theorem ok3_984 : allOk 3 984 = true := both ok2_984 ok2_988
private theorem ok3_992 : allOk 3 992 = true := both ok2_992 ok2_996
private theorem ok3_1000 : allOk 3 1000 = true := both ok2_1000 ok2_1004
private theorem ok3_1008 : allOk 3 1008 = true := both ok2_1008 ok2_1012
private theorem ok3_1016 : allOk 3 1016 = true := both ok2_1016 ok2_1020
private theorem ok4_0 : allOk 4 0 = true := both ok3_0 ok3_8
private theorem ok4_16 : allOk 4 16 = true := both ok3_16 ok3_24
private theorem ok4_32 : allOk 4 32 = true := both ok3_32 ok3_40
private theorem ok4_48 : allOk 4 48 = true := both ok3_48 ok3_56
private theorem ok4_64 : allOk 4 64 = true := both ok3_64 ok3_72
private theorem ok4_80 : allOk 4 80 = true := both ok3_80 ok3_88
private theorem ok4_96 : allOk 4 96 = true := both ok3_96 ok3_104
private theorem ok4_112 : allOk 4 112 = true := both ok3_112 ok3_120
private theorem ok4_128 : allOk 4 128 = true := both ok3_128 ok3_136
private theorem ok4_144 : allOk 4 144 = true := both ok3_144 ok3_152
private theorem ok4_160 : allOk 4 160 = true := both ok3_160 ok3_168
private theorem ok4_176 : allOk 4 176 = true := both ok3_176 ok3_184
private theorem ok4_192 : allOk 4 192 = true := both ok3_192 ok3_200
private theorem ok4_208 : allOk 4 208 = true := both ok3_208 ok3_216
private theorem ok4_224 : allOk 4 224 = true := both ok3_224 ok3_232
private theorem ok4_240 : allOk 4 240 = true := both ok3_240 ok3_248
private theorem ok4_256 : allOk 4 256 = true := both ok3_256 ok3_264
private theorem ok4_272 : allOk 4 272 = true := both ok3_272 ok3_280
private theorem ok4_288 : allOk 4 288 = true := both ok3_288 ok3_296
private theorem ok4_304 : allOk 4 304 = true := both ok3_304 ok3_312
private theorem ok4_320 : allOk 4 320 = true := both ok3_320 ok3_328
private theorem ok4_336 : allOk 4 336 = true := both ok3_336 ok3_344
private theorem ok4_352 : allOk 4 352 = true := both ok3_352 ok3_360
private theorem ok4_368 : allOk 4 368 = true := both ok3_368 ok3_376
private theorem ok4_384 : allOk 4 384 = true := both ok3_384 ok3_392
private theorem ok4_400 : allOk 4 400 = true := both ok3_400 ok3_408
private theorem ok4_416 : allOk 4 416 = true := both ok3_416 ok3_424
private theorem ok4_432 : allOk 4 432 = true := both ok3_432 ok3_440
private theorem ok4_448 : allOk 4 448 = true := both ok3_448 ok3_456
private theorem ok4_464 : allOk 4 464 = true := both ok3_464 ok3_472
private theorem ok4_480 : allOk 4 480 = true := both ok3_480 ok3_488
private theorem ok4_496 : allOk 4 496 = true := both ok3_496 ok3_504
private theorem ok4_512 : allOk 4 512 = true := both ok3_512 ok3_520
private theorem ok4_528 : allOk 4 528 = true := both ok3_528 ok3_536
private theorem ok4_544 : allOk 4 544 = true := both ok3_544 ok3_552
private theorem ok4_560 : allOk 4 560 = true := both ok3_560 ok3_568
private theorem ok4_576 : allOk 4 576 = true := both ok3_576 ok3_584
private theorem ok4_592 : allOk 4 592 = true := both ok3_592 ok3_600
private theorem ok4_608 : allOk 4 608 = true := both ok3_608 ok3_616
private theorem ok4_624 : allOk 4 624 = true := both ok3_624 ok3_632
private theorem ok4_640 : allOk 4 640 = true := both ok3_640 ok3_648
private theorem ok4_656 : allOk 4 656 = true := both ok3_656 ok3_664
private theorem ok4_672 : allOk 4 672 = true := both ok3_672 ok3_680
private theorem ok4_688 : allOk 4 688 = true := both ok3_688 ok3_696
private theorem ok4_704 : allOk 4 704 = true := both ok3_704 ok3_712
private theorem ok4_720 : allOk 4 720 = true := both ok3_720 ok3_728
private theorem ok4_736 : allOk 4 736 = true := both ok3_736 ok3_744
private theorem ok4_752 : allOk 4 752 = true := both ok3_752 ok3_760
private theorem ok4_768 : allOk 4 768 = true := both ok3_768 ok3_776
private theorem ok4_784 : allOk 4 784 = true := both ok3_784 ok3_792
private theorem ok4_800 : allOk 4 800 = true := both ok3_800 ok3_808
private theorem ok4_816 : allOk 4 816 = true := both ok3_816 ok3_824
private theorem ok4_832 : allOk 4 832 = true := both ok3_832 ok3_840
private theorem ok4_848 : allOk 4 848 = true := both ok3_848 ok3_856
private theorem ok4_864 : allOk 4 864 = true := both ok3_864 ok3_872
private theorem ok4_880 : allOk 4 880 = true := both ok3_880 ok3_888
private theorem ok4_896 : allOk 4 896 = true := both ok3_896 ok3_904
private theorem ok4_912 : allOk 4 912 = true := both ok3_912 ok3_920
private theorem ok4_928 : allOk 4 928 = true := both ok3_928 ok3_936
private theorem ok4_944 : allOk 4 944 = true := both ok3_944 ok3_952
private theorem ok4_960 : allOk 4 960 = true := both ok3_960 ok3_968
private theorem ok4_976 : allOk 4 976 = true := both ok3_976 ok3_984
private theorem ok4_992 : allOk 4 992 = true := both ok3_992 ok3_1000
private theorem ok4_1008 : allOk 4 1008 = true := both ok3_1008 ok3_1016
private theorem ok5_0 : allOk 5 0 = true := both ok4_0 ok4_16
private theorem ok5_32 : allOk 5 32 = true := both ok4_32 ok4_48
private theorem ok5_64 : allOk 5 64 = true := both ok4_64 ok4_80
private theorem ok5_96 : allOk 5 96 = true := both ok4_96 ok4_112
private theorem ok5_128 : allOk 5 128 = true := both ok4_128 ok4_144
private theorem ok5_160 : allOk 5 160 = true := both ok4_160 ok4_176
private theorem ok5_192 : allOk 5 192 = true := both ok4_192 ok4_208
private theorem ok5_224 : allOk 5 224 = true := both ok4_224 ok4_240
private theorem ok5_256 : allOk 5 256 = true := both ok4_256 ok4_272
private theorem ok5_288 : allOk 5 288 = true := both ok4_288 ok4_304
private theorem ok5_320 : allOk 5 320 = true := both ok4_320 ok4_336
private theorem ok5_352 : allOk 5 352 = true := both ok4_352 ok4_368
private theorem ok5_384 : allOk 5 384 = true := both ok4_384 ok4_400
private theorem ok5_416 : allOk 5 416 = true := both ok4_416 ok4_432
private theorem ok5_448 : allOk 5 448 = true := both ok4_448 ok4_464
private theorem ok5_480 : allOk 5 480 = true := both ok4_480 ok4_496
private theorem ok5_512 : allOk 5 512 = true := both ok4_512 ok4_528
private theorem ok5_544 : allOk 5 544 = true := both ok4_544 ok4_560
private theorem ok5_576 : allOk 5 576 = true := both ok4_576 ok4_592
private theorem ok5_608 : allOk 5 608 = true := both ok4_608 ok4_624
private theorem ok5_640 : allOk 5 640 = true := both ok4_640 ok4_656
private theorem ok5_672 : allOk 5 672 = true := both ok4_672 ok4_688
private theorem ok5_704 : allOk 5 704 = true := both ok4_704 ok4_720
private theorem ok5_736 : allOk 5 736 = true := both ok4_736 ok4_752
private theorem ok5_768 : allOk 5 768 = true := both ok4_768 ok4_784
private theorem ok5_800 : allOk 5 800 = true := both ok4_800 ok4_816
private theorem ok5_832 : allOk 5 832 = true := both ok4_832 ok4_848
private theorem ok5_864 : allOk 5 864 = true := both ok4_864 ok4_880
private theorem ok5_896 : allOk 5 896 = true := both ok4_896 ok4_912
private theorem ok5_928 : allOk 5 928 = true := both ok4_928 ok4_944
private theorem ok5_960 : allOk 5 960 = true := both ok4_960 ok4_976
private theorem ok5_992 : allOk 5 992 = true := both ok4_992 ok4_1008
private theorem ok6_0 : allOk 6 0 = true := both ok5_0 ok5_32
private theorem ok6_64 : allOk 6 64 = true := both ok5_64 ok5_96
private theorem ok6_128 : allOk 6 128 = true := both ok5_128 ok5_160
private theorem ok6_192 : allOk 6 192 = true := both ok5_192 ok5_224
private theorem ok6_256 : allOk 6 256 = true := both ok5_256 ok5_288
private theorem ok6_320 : allOk 6 320 = true := both ok5_320 ok5_352
private theorem ok6_384 : allOk 6 384 = true := both ok5_384 ok5_416
private theorem ok6_448 : allOk 6 448 = true := both ok5_448 ok5_480
private theorem ok6_512 : allOk 6 512 = true := both ok5_512 ok5_544
private theorem ok6_576 : allOk 6 576 = true := both ok5_576 ok5_608
private theorem ok6_640 : allOk 6 640 = true := both ok5_640 ok5_672
private theorem ok6_704 : allOk 6 704 = true := both ok5_704 ok5_736
private theorem ok6_768 : allOk 6 768 = true := both ok5_768 ok5_800
private theorem ok6_832 : allOk 6 832 = true := both ok5_832 ok5_864
private theorem ok6_896 : allOk 6 896 = true := both ok5_896 ok5_928
private theorem ok6_960 : allOk 6 960 = true := both ok5_960 ok5_992
private theorem ok7_0 : allOk 7 0 = true := both ok6_0 ok6_64
private theorem ok7_128 : allOk 7 128 = true := both ok6_128 ok6_192
private theorem ok7_256 : allOk 7 256 = true := both ok6_256 ok6_320
private theorem ok7_384 : allOk 7 384 = true := both ok6_384 ok6_448
private theorem ok7_512 : allOk 7 512 = true := both ok6_512 ok6_576
private theorem ok7_640 : allOk 7 640 = true := both ok6_640 ok6_704
private theorem ok7_768 : allOk 7 768 = true := both ok6_768 ok6_832
private theorem ok7_896 : allOk 7 896 = true := both ok6_896 ok6_960
private theorem ok8_0 : allOk 8 0 = true := both ok7_0 ok7_128
private theorem ok8_256 : allOk 8 256 = true := both ok7_256 ok7_384
private theorem ok8_512 : allOk 8 512 = true := both ok7_512 ok7_640
private theorem ok8_768 : allOk 8 768 = true := both ok7_768 ok7_896
private theorem ok9_0 : allOk 9 0 = true := both ok8_0 ok8_256
private theorem ok9_512 : allOk 9 512 = true := both ok8_512 ok8_768
private theorem ok10_0 : allOk 10 0 = true := both ok9_0 ok9_512

private theorem checked {b : ℕ} (hb : b<877) :
    (0<levelAt b ∧ levelAt b≤60 ∧ 512*levelAt b≤2*start b ∧
      2*(start b+524288)≤(512*levelAt b)^2) ∧
    prefixAt b + segment (mask (start b) 524288 (levelAt b)) 524288 = prefixAt (b+1) := by
  have h := single ok10_0 (Nat.zero_le b) (show b < 0+2^10 by omega)
  simpa only [entryOk,if_neg (by omega : ¬b≥877),Bool.and_eq_true_iff,
    decide_eq_true_iff,beq_iff_eq] using h

theorem prefix_correct (b : ℕ) (hb : b≤877) :
    Nat.count Nat.Prime (2*start b) = prefixAt b := by
  induction b with
  | zero => exact at65536.trans (by decide +kernel)
  | succ b ih =>
    obtain ⟨⟨pos,cap,low,high⟩,add⟩ := checked (b:=b) (by omega)
    exact advance (by decide) cap pos low high (ih (by omega)) rfl add
      (by simp only [start]; omega)

private theorem pi_even {n : ℕ} (hn : 4≤n) :
    Nat.primeCounting n = Nat.count Nat.Prime (2*((n+1)/2)) := by
  change Nat.count Nat.Prime (n+1) = _
  rcases Nat.mod_two_eq_zero_or_one (n+1) with even | odd
  · have h : 2*((n+1)/2)=n+1 := by omega
    rw [h]
  · have h : 2*((n+1)/2)=n := by omega
    have evenN : 2 ∣ n := by omega
    have np : ¬n.Prime := fun prime => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two prime).mp evenN
      omega
    rw [h,Nat.count_succ,if_neg np,Nat.add_zero]

def rankLookup (n : ℕ) : ℕ :=
  let u := (n+1)/2
  let b := (u-32768)/524288
  prefixAt b + segment (mask (start b) 524288 (levelAt b)) (u-start b)

/-- The prime rank at every argument covered by the wide sieve table. -/
theorem rankLookup_correct (n : ℕ) (hn : 65536 ≤ n) (hn' : n < 919666687) :
    rankLookup n = Nat.primeCounting n := by
  let u := (n+1)/2
  let b := (u-32768)/524288
  have bl : b<877 := by dsimp [b,u]; omega
  have startLow : start b ≤ u := by dsimp [start,b,u]; omega
  have within : u-start b ≤ 524288 := by dsimp [start,b,u]; omega
  obtain ⟨⟨pos,cap,low,high⟩,_⟩ := checked bl
  have h := @advance (start b) (u-start b) (levelAt b) (prefixAt b)
    (segment (mask (start b) 524288 (levelAt b)) (u-start b)) (2*u) (rankLookup n)
    within cap pos low high (prefix_correct b bl.le) rfl rfl (by omega)
  exact h.symm.trans (pi_even (n:=n) (by omega)).symm

/-- The largest prime-rank argument needed for the first endpoint. -/
theorem max_quotient_a : Nat.primeCounting 338470288 = 18216730 := by
  rw [←rankLookup_correct _ (by decide) (by decide)]
  decide +kernel

/-- The largest prime-rank argument needed for the second endpoint. -/
theorem max_quotient_b : Nat.primeCounting 918804261 = 46921445 := by
  rw [←rankLookup_correct _ (by decide) (by decide)]
  decide +kernel

end
end PrimeResidues.Windows
