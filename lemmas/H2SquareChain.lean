import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Square divisors within Cunningham chains of the second kind

Write `c i = 2^i (p-1) + 1`. If every term through `c k` is prime and
`c k` divides `(c i)^2 + 1` for an index `i ≤ k`, then `p ≤ 3`.
The chain starting at 3 with last term 5 attains this bound.
-/

namespace UnitaryPerfect.SquareChain

/-- The cofactor is 2 modulo b and strictly less than b. -/
private theorem square_cofactor {b D : ℕ} (hb : 3 ≤ b) (hD : 2 ≤ D)
    (hd : D * b + 1 ∣ (b + 1)^2 + 1) : b + 2 = 2 * D := by
  obtain ⟨q, hq⟩ := hd
  have small : q < b := by
    by_contra! h
    have lo := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_right b hD) 1) h
    have growth := Nat.mul_le_mul_right (b + 1) hb
    nlinarith only [growth, lo, hq, hb]
  have congruence : 2 ≡ q [MOD b] := calc
    2 ≡ (b + 1)^2 + 1 [MOD b] := by
      rw [show (b + 1)^2 + 1 = 2 + (b + 2) * b by ring]
      simp [Nat.ModEq]
    _ = (D * b + 1) * q := hq
    _ ≡ q [MOD b] := by
      rw [show (D * b + 1) * q = q + (D * q) * b by ring]
      simp [Nat.ModEq]
  have eq := congruence.eq_of_lt_of_lt (by omega) small
  rw [← eq] at hq
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < b)
  nlinarith only [hq]

private theorem chain_shape {p k i : ℕ} (hp : 3 < p) (pp : p.Prime) (hi : i ≤ k)
    (hd : 2^k * (p-1) + 1 ∣ (2^i * (p-1) + 1)^2 + 1) :
    i = 0 ∧ p + 1 = 2 * 2^k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  let b := 2^i * (p - 1)
  have hb : p - 1 ≤ b := Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^i)
  change 2^(i+d) * (p-1) + 1 ∣ (b+1)^2 + 1 at hd
  rw [show 2^(i+d) * (p-1) = 2^d * b by dsimp [b]; rw [pow_add]; ring] at hd
  by_cases dz : d = 0
  · simp only [dz, pow_zero, one_mul] at hd
    have one := (Nat.dvd_add_right (dvd_pow_self (b + 1) (by decide : 2 ≠ 0))).mp hd
    have := Nat.le_of_dvd (by decide : 0 < 1) one
    omega
  have two : 2 ≤ 2^d := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ d)
  have shape := square_cofactor (by omega : 3 ≤ b) two hd
  have pOdd := pp.eq_two_or_odd'.resolve_left (by omega)
  rw [Nat.odd_iff] at pOdd
  have base : i = 0 := by
    by_contra ne
    have four : 4 ∣ b := Nat.mul_dvd_mul (dvd_pow_self 2 ne) (by omega : 2 ∣ p - 1)
    have four' : 4 ∣ 2 * 2^d := Nat.mul_dvd_mul_left 2 (dvd_pow_self 2 dz)
    omega
  subst i
  simp only [b, pow_zero, one_mul] at shape
  exact ⟨rfl, by simpa only [Nat.zero_add] using (show p + 1 = 2 * 2^d by omega)⟩

/-- The first ten powers of two visit every nonzero class modulo 11. -/
private theorem eleven_dvd {p k : ℕ} (hp : 11 < p) (hk : 9 ≤ k)
    (chain : ∀ i ≤ k, (2^i * (p-1) + 1).Prime) : 11 ∣ p-1 := by
  have coverage : ∀ a : Fin 11, a.val ≠ 0 →
      ∃ i : Fin 10, (2^i.val * a.val + 1) % 11 = 0 := by decide
  by_contra h
  obtain ⟨i, hi⟩ := coverage ⟨(p-1) % 11, Nat.mod_lt _ (by decide)⟩
    (fun e => h (Nat.dvd_iff_mod_eq_zero.mpr e))
  have res : p-1 ≡ (p-1) % 11 [MOD 11] := by simp [Nat.ModEq]
  have z : 11 ∣ 2^i.val * (p-1) + 1 := Nat.modEq_zero_iff_dvd.mp
    (((res.mul_left (2^i.val)).add_right 1).trans (show 2^i.val * ((p-1) % 11) + 1 ≡ 0 [MOD 11] from hi))
  have eq := (Nat.dvd_prime (chain i.val (by have := i.isLt; omega))).mp z
  have low := Nat.le_mul_of_pos_left (p-1) (by positivity : 0 < 2^i.val)
  omega

private theorem five_dvd {k : ℕ} (h : 2^k % 11 = 1) : 5 ∣ k := by
  have cycle : 2^k ≡ 2^(k % 10) [MOD 11] := by
    calc
      2^k = 2^(k % 10) * (2^10)^(k / 10) := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ _ [MOD 11] := by
        simpa using (((by decide : 2^10 ≡ 1 [MOD 11]).pow (k / 10)).mul_left (2^(k % 10)))
  have residues : ∀ i : Fin 10, 2^i.val % 11 = 1 → i.val = 0 := by decide
  change 2^k % 11 = 2^(k % 10) % 11 at cycle
  have := residues ⟨k % 10, Nat.mod_lt _ (by decide)⟩ (cycle.symm.trans h)
  change k % 10 = 0 at this
  omega

/-- The cyclotomic factor Φ₆(x) is a proper divisor of Φ₆(x⁵) whenever x ≥ 2. -/
private theorem composite_fifth {x z : ℕ} (hx : 2 ≤ x) (hz : z + x^5 = x^10 + 1) :
    ¬ z.Prime := by
  let f := x * (x-1) + 1
  have hx1 : 0 < x-1 := by omega
  have lower : 1 < f := by
    have := Nat.mul_pos (by omega : 0 < x) hx1
    dsimp [f]
    omega
  have f_le : f ≤ x^2 + 1 := by
    simpa only [f, pow_two] using Nat.add_le_add_right (Nat.mul_le_mul_left x (Nat.sub_le x 1)) 1
  have growth := Nat.pow_lt_pow_right (by omega : 1 < x) (by decide : 2 < 5)
  have big : 2 ≤ x^5 := hx.trans (Nat.le_self_pow (by decide) x)
  have twice : 2 * x^5 ≤ x^10 := by
    calc
      _ ≤ x^5 * x^5 := Nat.mul_le_mul_right _ big
      _ = x^10 := by ring
  have proper : f < z := by omega
  have hz' : (z : ℤ) + (x : ℤ)^5 = (x : ℤ)^10 + 1 := by exact_mod_cast hz
  have hf : (f : ℤ) = (x : ℤ)^2 - x + 1 := by
    dsimp [f]
    push_cast [Nat.cast_sub (by omega : 1 ≤ x)]
    ring
  have divides : f ∣ z := by
    apply Int.natCast_dvd_natCast.mp
    refine ⟨(x : ℤ)^8 + x^7 - x^5 - x^4 - x^3 + x + 1, ?_⟩
    rw [hf]
    linear_combination hz'
  exact fun prime => (Nat.prime_def_lt'.mp prime).2 f lower proper divides

private theorem no_mersenne_chain {p k : ℕ} (hp : 3 < p) (shape : p+1 = 2 * 2^k)
    (chain : ∀ i ≤ k, (2^i * (p-1) + 1).Prime) : False := by
  by_cases long : 9 ≤ k
  · have large : 2^9 ≤ 2^k := Nat.pow_le_pow_right (by decide) long
    have mod11 := eleven_dvd (by norm_num at large; omega : 11 < p) long chain
    obtain ⟨s, hs⟩ := five_dvd (by omega : 2^k % 11 = 1)
    let x := 2^s
    have xp : 2^k = x^5 := by dsimp [x]; rw [hs, Nat.mul_comm 5, pow_mul]
    have hx : 2 ≤ x := by
      dsimp [x]
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ s)
    have twice : 2^k = 2 * 2^(k-1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
    have step : (2^(k-1) * (p-1) + 1) + 2^k = (2^k)^2 + 1 := by
      rw [twice] at shape ⊢
      have e : p-1 + 2 = 2 * (2 * 2^(k-1)) := by omega
      nlinarith only [congrArg (fun a : ℕ => 2^(k-1) * a) e]
    rw [xp, show (x^5)^2 = x^10 by ring] at step
    exact composite_fifth hx step (chain (k-1) (Nat.sub_le ..))
  · have short : ∀ d : Fin 9, let b := 2 * 2^d.val - 1
        3 < b → ∃ i : Fin 3, i.val ≤ d.val ∧ ¬ (2^i.val * (b-1) + 1).Prime := by
      set_option maxRecDepth 4096 in decide
    have eq : 2 * 2^k - 1 = p := by omega
    obtain ⟨i, hi, bad⟩ := short ⟨k, by omega⟩ (by simpa only [eq] using hp)
    rw [eq] at bad
    exact bad (chain i.val hi)

/-- A prime at the end of a Cunningham chain cannot divide the square plus one
of any prime on that chain once the base exceeds three. -/
theorem square_supplier_bound {p k i : ℕ} (hi : i ≤ k)
    (chain : ∀ u ≤ k, (2^u * (p-1) + 1).Prime)
    (hd : 2^k * (p-1) + 1 ∣ (2^i * (p-1) + 1)^2 + 1) : p ≤ 3 := by
  by_contra! hp
  have pp : p.Prime := by simpa [Nat.sub_add_cancel (by omega : 1 ≤ p)] using chain 0 (Nat.zero_le k)
  exact no_mersenne_chain hp (chain_shape hp pp hi hd).2 chain

/-- The only possible terminal divisor is 5. On the chain 2, 3, 5 either
earlier term supplies it; on the chain 3, 5 the supplier is 3. -/
theorem square_supplier_iff (p k i : ℕ) :
    (i ≤ k ∧ (∀ u ≤ k, (2^u * (p-1) + 1).Prime) ∧
      2^k * (p-1) + 1 ∣ (2^i * (p-1) + 1)^2 + 1) ↔
    (p = 2 ∧ k = 2 ∧ (i = 0 ∨ i = 1)) ∨ (p = 3 ∧ k = 1 ∧ i = 0) := by
  constructor
  · rintro ⟨hi, chain, hd⟩
    have hp := square_supplier_bound hi chain hd
    have bases : p = 2 ∨ p = 3 := by
      have h := chain 0 (Nat.zero_le k)
      interval_cases p <;> first | decide | exact (Nat.not_prime_one h).elim
    rcases bases with rfl | rfl
    · have hk : k ≤ 2 := by
        by_contra! high
        exact (by decide : ¬ Nat.Prime 9) (chain 3 high)
      interval_cases k <;> interval_cases i <;> revert hd <;> decide
    · have hk : k ≤ 1 := by
        by_contra! high
        exact (by decide : ¬ Nat.Prime 9) (chain 2 high)
      interval_cases k <;> interval_cases i <;> revert hd <;> decide
  · rintro (⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl⟩)
    all_goals refine ⟨by decide, ?_, by decide⟩
    all_goals intro u hu; interval_cases u <;> decide

/-- For the square case j = 1 in H2, every supplier of the terminal prime lies
outside the entire chain, even when the original exponent is twice an odd number. -/
theorem supplier_outside_chain {n p k r : ℕ} (hp : 3 < p)
    (chain : ∀ u ≤ k, 2^u * (p-1) + 1 ∈ n.primeFactors)
    (hd : 2^k * (p-1) + 1 ∣ 1 + r^2) :
    ∀ i ≤ k, r ≠ 2^i * (p-1) + 1 := by
  rintro i hi rfl
  exact (not_le_of_gt hp) (square_supplier_bound hi
    (fun u hu => Nat.prime_of_mem_primeFactors (chain u hu))
    (by simpa only [Nat.add_comm 1 ((2^i * (p-1) + 1)^2)] using hd))

/-- Even outside the chain, a supplier congruent to 1 modulo p-1 incurs a
cofactor of at least p+1. The only smaller candidate is 2, which would put
the supplier back on the chain. -/
theorem square_cofactor_bound {p k r : ℕ} (hp : 3 < p) (hr : 1 < r)
    (chain : ∀ i ≤ k, (2^i * (p-1) + 1).Prime)
    (residue : p-1 ∣ r-1) (hd : 2^k * (p-1) + 1 ∣ r^2 + 1) :
    (p+1) * (2^k * (p-1) + 1) ≤ r^2 + 1 := by
  obtain ⟨a, ha⟩ := residue
  have rshape : r = a * (p-1) + 1 := by rw [Nat.mul_comm] at ha; omega
  obtain ⟨q, hq⟩ := hd
  have t_one : 2^k * (p-1) + 1 ≡ 1 [MOD p-1] := by
    rw [Nat.add_comm]
    simp [Nat.ModEq]
  have r_one : r ≡ 1 [MOD p-1] := by
    rw [rshape, Nat.add_comm]
    simp [Nat.ModEq]
  have congruence : 2 ≡ q [MOD p-1] := calc
    2 ≡ r^2 + 1 [MOD p-1] := by simpa using ((r_one.pow 2).add_right 1).symm
    _ = _ := hq
    _ ≡ q [MOD p-1] := by simpa using t_one.mul_right q
  have q_two : q ≠ 2 := by
    intro eq
    rw [eq] at hq
    have shape : a * (r+1) = 2^(k+1) := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < p-1)
      calc
        (p-1) * (a * (r+1)) = (r-1) * (r+1) := by rw [ha]; ring
        _ = (p-1) * 2^(k+1) := by
          rw [pow_succ]
          have e : r-1 + 1 = r := by omega
          nlinarith only [hq, congrArg (fun u : ℕ => u * (r+1)) e]
    obtain ⟨i, hi, hai⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show a ∣ 2^(k+1) from ⟨r+1, shape.symm⟩)
    have apos : 0 < a := by rw [hai]; positivity
    have alt : a < 2^(k+1) := by
      rw [← shape]
      simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < r+1) apos
    have ik : i ≤ k := by
      by_contra! more
      rw [hai] at alt
      exact (not_le_of_gt alt) (Nat.pow_le_pow_right (by decide) more)
    have ri : r = 2^i * (p-1) + 1 := by rwa [hai] at rshape
    exact (not_le_of_gt hp) (square_supplier_bound ik chain
      (by rw [← ri]; exact ⟨2, hq⟩))
  have qmin : 2 ≤ q := by
    change 2 % (p-1) = q % (p-1) at congruence
    rw [Nat.mod_eq_of_lt (by omega : 2 < p-1)] at congruence
    exact congruence ▸ Nat.mod_le q (p-1)
  have diff := (Nat.modEq_iff_dvd' qmin).mp congruence
  have gap := Nat.le_of_dvd (by omega : 0 < q-2) diff
  rw [hq, Nat.mul_comm (p+1)]
  exact Nat.mul_le_mul_left _ (by omega)

end UnitaryPerfect.SquareChain
