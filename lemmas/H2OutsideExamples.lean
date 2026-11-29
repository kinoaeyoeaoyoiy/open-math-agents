import OMAReductions.R_Erdos1052_erdos_1052_R2
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.ChineseRemainder

/-!
# Unbounded external square cofactors in the residue class r ≡ 1 (mod p−1)

At k = 0 and j = m = 1, the cofactor and p can both be arbitrarily large.
The integers constructed here meet the remaining H2 side conditions and
joint divisibility for six components. Four fixed odd primes occur simply
outside the chain and the supplier. The contribution from 5 prevents
unitary perfection.
-/

namespace UnitaryPerfect.OutsideSquareExamples

/-- The modulus is twice 2·3·5⁴·7·11·13·19. Its half fixes the local
valuations of (r²+1)/2 and of the square multiplier. -/
private theorem prime_pair (B H : ℕ) :
    ∃ p r : ℕ, B < p ∧ 142642500 < p ∧ p.Prime ∧ p % 24 = 17 ∧
      p < r ∧ r.Prime ∧ r % 142642500 = 1 ∧ (p-1) ∣ r-1 ∧ H*(p+1)*p < r ∧ (r : ZMod p)^2 = -1 := by
  obtain ⟨p, large, pp, pc⟩ := Nat.forall_exists_prime_gt_and_modEq (max B 142642500)
    (q := 24) (a := 17) (by decide) (by decide)
  have pl : 142642500 < p := (le_max_right _ _).trans_lt large
  have pm : p % 24 = 17 := pc
  let _ : Fact p.Prime := ⟨pp⟩
  obtain ⟨y, hy⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  have yn : y ≠ 0 := by
    intro h
    rw [h, zero_mul] at hy
    exact (neg_ne_zero.mpr one_ne_zero) hy
  have ycop : y.val.Coprime p := by
    apply Nat.Coprime.symm
    apply pp.coprime_iff_not_dvd.mpr
    intro h
    have hz := (ZMod.natCast_eq_zero_iff y.val p).mpr h
    rw [ZMod.natCast_zmod_val] at hz
    exact yn hz
  let L := 142642500*(p-1)
  have large_mod : 0 < L := Nat.mul_pos (by decide) (by omega)
  have co : L.Coprime p := by
    apply Nat.Coprime.symm
    apply pp.coprime_iff_not_dvd.mpr
    intro hd
    rcases pp.dvd_mul.mp hd with small | prev
    · exact (not_le_of_gt pl) (Nat.le_of_dvd (by decide) small)
    · have := Nat.le_of_dvd (by omega : 0 < p-1) prev
      omega
  let a := Nat.chineseRemainder co 1 y.val
  have csmall : a.val.Coprime L := by
    change Nat.gcd a.val L = 1
    rw [a.property.1.gcd_eq, Nat.gcd_one_left]
  have cp : a.val.Coprime p := by
    change Nat.gcd a.val p = 1
    rw [a.property.2.gcd_eq]
    exact ycop
  obtain ⟨r, larger, rp, rc⟩ := Nat.forall_exists_prime_gt_and_modEq (max p (H*(p+1)*p))
    (q := L*p) (a := a.val) (Nat.mul_pos large_mod pp.pos).ne' (csmall.mul_right cp)
  have pr : p < r := (le_max_left _ _).trans_lt larger
  have base : r ≡ 1 [MOD L] := (rc.of_dvd (dvd_mul_right _ _)).trans a.property.1
  have small : r ≡ 1 [MOD 142642500] := base.of_dvd (dvd_mul_right _ _)
  have res : r ≡ 1 [MOD p-1] := base.of_dvd (dvd_mul_left _ _)
  have root : r ≡ y.val [MOD p] := (rc.of_dvd (dvd_mul_left _ _)).trans a.property.2
  refine ⟨p,r,(le_max_left _ _).trans_lt large,pl,pp,pm,pr,rp,small,
    (Nat.modEq_iff_dvd' (by omega : 1 ≤ r)).mp res.symm,(le_max_right _ _).trans_lt larger,?_⟩
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr root, ZMod.natCast_zmod_val, pow_two]
  exact hy.symm

/-- The repeated odd prime factors used in the H2 statement. -/
def repeatedOdd (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun s => s ≠ 2 ∧ s^2 ∣ n

theorem mem_repeatedOdd {n s : ℕ} (hn : n ≠ 0) :
    s ∈ repeatedOdd n ↔ s.Prime ∧ s ≠ 2 ∧ s^2 ∣ n := by
  rw [repeatedOdd, Finset.mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨sp, _, _⟩, h2, hsq⟩
    exact ⟨sp, h2, hsq⟩
  · rintro ⟨sp, h2, hsq⟩
    exact ⟨⟨sp, (dvd_pow_self s (by decide : 2 ≠ 0)).trans hsq, hn⟩, h2, hsq⟩

/-- The side conditions of H2 specialized to k = 0, t = p and j = m = 1.
At k = 0 the chain has the single vertex p and all five lower bounds on k
in the chain sieve have false antecedents. -/
structure FirstLevel (n p r : ℕ) : Prop where
  n_pos : 0 < n
  card : 2 ≤ (repeatedOdd n).card
  support_test : ¬ ((∀ z ∈ repeatedOdd n, 128 ≤ z ∧ (repeatedOdd n).card + 3 ≤ z) ∧
    ∏ z ∈ repeatedOdd n, (((z : ℚ) + 1) / ((z : ℚ) - 2 - ((repeatedOdd n).card : ℚ))) ≤ 2101/2097)
  simple_three : n.factorization 3 = 1
  even_two : padicValNat 2 n % 2 = 0
  unique_source : ∃ q ∈ n.primeFactors, q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧
    q % 9 ≠ 8 ∧ n.factorization q % 3 ≠ 0 ∧
    (n.factorization q % 6 = 5 → ∃ s ∈ repeatedOdd n, s ≠ q ∧ s % 3 = 2 ∧ s ∣ 1+q^n.factorization q) ∧
    ∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q
  base_mem : p ∈ n.primeFactors
  large_base : 19 < p
  composite_half : ¬ ((p+1)/2).Prime
  stop : 2*(p-1)+1 ∉ n.primeFactors
  supplier : r ∈ repeatedOdd n
  exponent : n.factorization r = 2
  rank : orderOf ((r : ZMod p)^2) = 2
  terminal_dvd : p ∣ 1+r^2
  period_dvd : 4 ∣ p-1
  external : p < r
  residue : p-1 ∣ r-1
  favorable_terminal : 8 ∣ p-1
  supplier_balance : r^2+1 ∣ 2*n
  four_simple : ∀ z ∈ ({3,7,11,19} : Finset ℕ),
    z ∈ n.primeFactors ∧ z ≠ p ∧ z ≠ r ∧ n.factorization z = 1
  /-- The binary component, the four simple primes, and the external
  supplier satisfy the unitary divisibility jointly. -/
  joint_divisibility : (2^10+1)*(3+1)*(7+1)*(11+1)*(19+1)*(r^2+1) ∣ 2*n
  two_valuation : padicValNat 2 n = 10

/-- Even in the residue class of the cofactor lemma, the local hypotheses
allow arbitrary lower bounds on both p and ((r²+1)/p)/(p+1). -/
theorem unbounded_external_cofactor (B H : ℕ) :
    ∃ n p r : ℕ, B < p ∧ FirstLevel n p r ∧
      H*(p+1) ≤ (r^2+1)/p ∧ ¬ Erdos1052.IsUnitaryPerfect n := by
  obtain ⟨p, r, hB, pl, pp, pc, pr, rp, rc, residue, huge, root⟩ := prime_pair B H
  let _ : Fact p.Prime := ⟨pp⟩
  let u := (r^2+1)/2
  let M := r*(5125*u)
  -- 4494336 = 2¹⁰ · 3 · 7 · 11 · 19, and 5125 = 5³ · 41.
  let n := 4494336*M^2
  have rsmall : r ≡ 1 [MOD 142642500] := rc
  have uh : u % 71321250 = 1 := by
    have eq : (r^2+1) % 142642500 = (1^2+1) % 142642500 := (rsmall.pow 2).add_right 1
    dsimp [u]
    rw [← Nat.mod_mul_right_div_self (r^2+1) 2 71321250]
    exact congrArg (· / 2) eq
  have ur : u ≡ 1 [MOD 71321250] := uh
  have mh : M % 71321250 = 5125 :=
    (rsmall.of_dvd (by decide : 71321250 ∣ 142642500)).mul (ur.mul_left 5125)
  have upos : 0 < u := by omega
  have mpos : 0 < M := Nat.mul_pos rp.pos (Nat.mul_pos (by decide) upos)
  have npos : 0 < n := by dsimp [n]; positivity
  have rM : r ∣ M := dvd_mul_right _ _
  have fiveM : 5 ∣ M := (by decide : 5 ∣ 5125).trans ((dvd_mul_right 5125 u).trans (dvd_mul_left _ _))
  have uM : u ∣ M := (dvd_mul_left u 5125).trans (dvd_mul_left _ _)
  have Mn : M ∣ n := (dvd_pow_self M (by decide : 2 ≠ 0)).trans (dvd_mul_left _ _)
  have sqn (z : ℕ) (zd : z ∣ M) : z^2 ∣ n :=
    (pow_dvd_pow_of_dvd zd 2).trans (dvd_mul_left _ _)
  have rSq : r^2 ∣ n := sqn r rM
  have rS := (mem_repeatedOdd npos.ne').mpr ⟨rp, by omega, rSq⟩
  have fiveS : 5 ∈ repeatedOdd n :=
    (mem_repeatedOdd npos.ne').mpr ⟨by decide, by decide, sqn 5 fiveM⟩
  have rOdd : Odd r := Nat.odd_iff.mpr (by omega)
  have sqOdd : Odd (r^2) := rOdd.pow
  rw [Nat.odd_iff] at sqOdd
  have twice : r^2+1 = 2*u := by dsimp [u]; omega
  have rNotU : ¬r ∣ u := by
    intro h
    have hi : r ∣ r^2+1 := twice ▸ h.trans (dvd_mul_left u 2)
    have bad := (Nat.dvd_add_right (dvd_pow_self r (by decide : 2 ≠ 0))).mp hi
    exact rp.not_dvd_one bad
  have rNotOther : ¬r ∣ 5125*u := by
    intro h
    exact (rp.dvd_mul.mp h).elim (fun hd => (by omega : ¬r ≤ 5125) (Nat.le_of_dvd (by decide) hd)) rNotU
  have mr : M.factorization r = 1 := by
    dsimp [M]
    rw [Nat.factorization_mul rp.ne_zero (by positivity), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd rNotOther, rp.factorization]
    simp
  have vals (z : ℕ) : n.factorization z = (4494336:ℕ).factorization z + 2*M.factorization z := by
    dsimp [n]
    rw [Nat.factorization_mul (by decide) (by positivity), Nat.factorization_pow]
    simp
  have smallVal (z : ℕ) (no : ¬z ∣ M) : n.factorization z = (4494336:ℕ).factorization z := by
    rw [vals, Nat.factorization_eq_zero_of_not_dvd no]; omega
  have valBase (z e : ℕ) (zp : z.Prime) (hd : z^e ∣ 4494336) (ht : ¬z^(e+1) ∣ 4494336) :
      (4494336:ℕ).factorization z = e := by
    rw [zp.pow_dvd_iff_le_factorization (by decide)] at hd ht
    omega
  have v2 : n.factorization 2 = 10 :=
    (smallVal 2 (by omega)).trans (valBase 2 10 (by decide) (by decide) (by decide))
  have v3 : n.factorization 3 = 1 :=
    (smallVal 3 (by omega)).trans (valBase 3 1 (by decide) (by decide) (by decide))
  have v11 : n.factorization 11 = 1 :=
    (smallVal 11 (by omega)).trans (valBase 11 1 (by decide) (by decide) (by decide))
  have v7 : n.factorization 7 = 1 :=
    (smallVal 7 (by omega)).trans (valBase 7 1 (by decide) (by decide) (by decide))
  have v19 : n.factorization 19 = 1 :=
    (smallVal 19 (by omega)).trans (valBase 19 1 (by decide) (by decide) (by decide))
  have v5m : M.factorization 5 = 3 := by
    have low : 5^3 ∣ M := by change 125 ∣ M; omega
    have high : ¬5^4 ∣ M := by change ¬625 ∣ M; omega
    rw [(by decide : Nat.Prime 5).pow_dvd_iff_le_factorization mpos.ne'] at low high
    omega
  have v5 : n.factorization 5 = 6 := by
    rw [vals, v5m, valBase 5 0 (by decide) (by decide) (by decide)]
  have vr : n.factorization r = 2 := by
    rw [vals, mr, Nat.factorization_eq_zero_of_lt (by omega : 4494336 < r)]
  have eleven : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,
    (by decide : 11 ∣ 4494336).trans (dvd_mul_right 4494336 _), npos.ne'⟩
  have pd : p ∣ r^2+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [root]; simp
  have pu : p ∣ u := (pp.dvd_mul.mp (twice ▸ pd)).resolve_left
    (fun h => (by omega : ¬p ≤ 2) (Nat.le_of_dvd (by decide) h))
  have pn := Nat.mem_primeFactors.mpr ⟨pp, pu.trans (uM.trans Mn), npos.ne'⟩
  have notPrime (v : ℕ) (vl : 3 < v) (vd : 3 ∣ v) : ¬v.Prime :=
    Nat.not_prime_of_dvd_of_lt vd (by decide) vl
  have singleSource (z : ℕ) (zm : z ∈ n.primeFactors) (res : z % 3 = 2)
      (vodd : n.factorization z % 2 = 1) : z = 11 := by
    have base : z ∈ (4494336:ℕ).primeFactors := by
      by_contra h
      have nd : ¬z ∣ 4494336 := fun hd => h (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors zm, hd, by decide⟩)
      rw [vals, Nat.factorization_eq_zero_of_not_dvd nd] at vodd
      omega
    have zp := Nat.prime_of_mem_primeFactors zm
    have hd : z ∣ 2^10*3*7*11*19 := Nat.dvd_of_mem_primeFactors base
    have identify (w : ℕ) (wp : w.Prime) (dw : z ∣ w) : z = w :=
      (Nat.prime_dvd_prime_iff_eq zp wp).mp dw
    simp only [zp.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h) | h
    · rw [identify 2 (by decide) (zp.dvd_of_dvd_pow h), v2] at vodd
      contradiction
    · have := identify 3 (by decide) h
      omega
    · have := identify 7 (by decide) h
      omega
    · exact identify 11 (by decide) h
    · have := identify 19 (by decide) h
      omega
  have cof : H*(p+1) ≤ (r^2+1)/p := (Nat.le_div_iff_mul_le pp.pos).mpr
    (huge.le.trans (by nlinarith only [Nat.le_self_pow (by decide : 2 ≠ 0) r] : r ≤ r^2+1))
  refine ⟨n, p, r, hB, ?_, cof, ?_⟩
  · refine {
      n_pos := npos
      card := Finset.one_lt_card.mpr ⟨5, fiveS, r, rS, by omega⟩
      support_test := fun h => (by decide : ¬128 ≤ 5) (h.1 5 fiveS).1
      simple_three := v3
      even_two := by rw [← Nat.factorization_def n Nat.prime_two, v2]
      unique_source := ⟨11,eleven,by decide,by rw [v11],by decide,by rw [v11]; decide,
        by intro h; rw [v11] at h; omega, singleSource⟩
      base_mem := pn
      large_base := by omega
      composite_half := notPrime _ (by omega) (by omega)
      stop := fun h => notPrime _ (by omega) (by omega) (Nat.prime_of_mem_primeFactors h)
      supplier := rS
      exponent := vr
      rank := (CharP.orderOf_eq_two_iff p (by omega)).mpr root
      terminal_dvd := by simpa only [Nat.add_comm 1] using pd
      period_dvd := by omega
      external := pr
      residue := residue
      favorable_terminal := by omega
      supplier_balance := twice ▸ Nat.mul_dvd_mul_left 2 (uM.trans Mn)
      four_simple := by
        intro z hz
        have value : n.factorization z = 1 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> assumption
        have small : z ≤ 19 := (show ∀ a ∈ ({3,7,11,19} : Finset ℕ), a ≤ 19 by decide) z hz
        have mem : z ∈ n.primeFactors := by
          rw [← Nat.support_factorization, Finsupp.mem_support_iff]
          omega
        exact ⟨mem, by omega, by omega, value⟩
      joint_divisibility := by
        use 2926*r*M
        rw [twice]
        dsimp only [n, M]
        ring
      two_valuation := (Nat.factorization_def n Nat.prime_two).symm.trans v2 }
  · intro perfect
    have balance := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect perfect).2
    rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod npos.ne'] at balance
    have forced := Finset.dvd_prod_of_mem (fun z => 1+z^n.factorization z) (Finset.mem_filter.mp fiveS).1
    rw [balance, v5] at forced
    have h13 : 13 ∣ 2*n := (by decide : 13 ∣ 1+5^6).trans forced
    have p13 : Nat.Prime 13 := by decide
    have hn13 := (p13.dvd_mul.mp h13).resolve_left (by decide)
    have square := (p13.dvd_mul.mp (show 13 ∣ 4494336*M^2 from hn13)).resolve_left (by decide)
    have := p13.dvd_of_dvd_pow square
    omega

end UnitaryPerfect.OutsideSquareExamples
