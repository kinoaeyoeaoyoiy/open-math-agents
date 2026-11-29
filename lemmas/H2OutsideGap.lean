import OMAReductions.R_Erdos1052_erdos_1052_R2
import H2SquareChain

/-!
# Removing a Cunningham chain and an external square supplier

For a unitary perfect number, the abundance of the prime-power components
left after removing the chain and its supplier is strictly below two. The
amount by which it falls short is less than 4/(p+1), independently of chain
length and of the supplier. A lower bound for the square cofactor sharpens
this estimate. A bounded number of remaining components gives an effective
bound. When at most three simple odd primes remain, the H2 hypotheses
leave just three (p,k) pairs, with p at most 41.
-/

namespace UnitaryPerfect.OutsideSquare

def term (p i : ℕ) := 2^i * (p-1) + 1
def chain (p k : ℕ) := (Finset.range (k+1)).image (term p)
def remaining (n p k r : ℕ) := n.primeFactors \ insert r (chain p k)

def den (n : ℕ) (S : Finset ℕ) := ∏ z ∈ S, z ^ n.factorization z
def num (n : ℕ) (S : Finset ℕ) := ∏ z ∈ S, (z ^ n.factorization z + 1)

private theorem chain_mono {p : ℕ} (hp : 1 < p) : StrictMono (term p) := by
  intro i j hij
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_right (by decide : 1 < 2) hij) (by omega : 0 < p-1)) 1

/-- The identity c_(i+1)+1 = 2*c_i telescopes even when some prime
components have higher exponents, in which case it gives an inequality. -/
private theorem chain_weight {p : ℕ} (hp : 1 < p) (k : ℕ) (x : ℕ → ℕ)
    (hx : ∀ i ≤ k, term p i ≤ x i) :
    term p k * (∏ i ∈ Finset.range (k+1), (x i+1)) ≤
      2^k * (p+1) * (∏ i ∈ Finset.range (k+1), x i) := by
  induction k with
  | zero =>
    have h := hx 0 le_rfl
    simp only [term, pow_zero, one_mul, Nat.sub_add_cancel (by omega : 1 ≤ p)] at h ⊢
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    nlinarith only [h]
  | succ k ih =>
    have prev := ih fun i hi => hx i (by omega)
    have hrec : term p (k+1) + 1 = 2 * term p k := by unfold term; rw [pow_succ]; ring
    have step : term p (k+1) * (x (k+1)+1) ≤ (2 * term p k) * x (k+1) := by
      rw [← hrec]
      nlinarith only [hx (k+1) le_rfl]
    rw [Finset.prod_range_succ _ (k+1), Finset.prod_range_succ _ (k+1), pow_succ 2 k]
    calc
      _ = (term p (k+1) * (x (k+1)+1)) * ∏ i ∈ Finset.range (k+1), (x i+1) := by ring
      _ ≤ ((2 * term p k) * x (k+1)) * ∏ i ∈ Finset.range (k+1), (x i+1) :=
        Nat.mul_le_mul_right _ step
      _ = (2*x (k+1)) * (term p k * ∏ i ∈ Finset.range (k+1), (x i+1)) := by ring
      _ ≤ (2*x (k+1)) * (2^k * (p+1) * ∏ i ∈ Finset.range (k+1), x i) :=
        Nat.mul_le_mul_left _ prev
      _ = _ := by ring

private theorem split_product {n r : ℕ} {C : Finset ℕ} (sub : C ⊆ n.primeFactors)
    (hr : r ∈ n.primeFactors) (outside : r ∉ C) (f : ℕ → ℕ) :
    ∏ z ∈ n.primeFactors, f z =
      (∏ z ∈ C, f z) * f r * (∏ z ∈ n.primeFactors \ insert r C, f z) := by
  have inc := Finset.insert_subset hr sub
  rw [← Finset.prod_sdiff inc, Finset.prod_insert outside]
  ring

private theorem cancel_components {t w x N M Q P h : ℕ} (hc : 0 < M)
    (hq : 0 < Q) (compare : M ≤ N) (chain_est : t*N ≤ w*M)
    (balance : N*(x+1)*Q = 2*M*x*P) (supply : h*t ≤ x+1) :
    Q < 2*P ∧ 2*h*t*P ≤ h*w*Q + 2*P := by
  have smaller : M*x < N*(x+1) :=
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self x) hc).trans_le (Nat.mul_le_mul_right _ compare)
  have deficit : Q < 2*P := by
    by_contra! H
    have h₁ := Nat.mul_le_mul_left (M*x) H
    have h₂ := Nat.mul_lt_mul_of_pos_right smaller hq
    nlinarith only [balance, h₁, h₂]
  have ratio : 2*t*x*P ≤ w*(x+1)*Q :=
    (Nat.mul_le_mul_left_iff hc).mp (calc
      M * (2*t*x*P) = t * (2*M*x*P) := by ring
      _ = (t*N) * ((x+1)*Q) := by rw [← balance]; ring
      _ ≤ (w*M) * ((x+1)*Q) := Nat.mul_le_mul_right _ chain_est
      _ = _ := by ring)
  have scaled := Nat.mul_le_mul_left h ratio
  have spare := Nat.mul_le_mul_right (2*P) supply
  refine ⟨deficit, (Nat.mul_le_mul_right_iff (Nat.succ_pos x)).mp ?_⟩
  nlinarith only [scaled, spare]

/-- For any lower bound h on (r²+1)/t, the complementary numerator Q
and denominator P satisfy 2htP ≤ h 2^k (p+1) Q + 2P and Q < 2P. -/
theorem cofactor_complement {n p k r h : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hp : 1 < p) (members : ∀ i ≤ k, term p i ∈ n.primeFactors)
    (hr : r ∈ n.primeFactors) (outside : r ∉ chain p k) (he : 2 ≤ n.factorization r)
    (supply : h * term p k ≤ r^2 + 1) :
    let R := remaining n p k r
    num n R < 2 * den n R ∧
      2*h*term p k*den n R ≤ h*(2^k*(p+1))*num n R + 2*den n R := by
  let C := chain p k
  let R := remaining n p k r
  change num n R < 2*den n R ∧ _
  have sub : C ⊆ n.primeFactors := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact members i (by have := Finset.mem_range.mp hi; omega)
  have subR : R ⊆ n.primeFactors := Finset.sdiff_subset
  have positive (S : Finset ℕ) (hh : S ⊆ n.primeFactors) : 0 < den n S :=
    Finset.prod_pos fun z hz => pow_pos (Nat.prime_of_mem_primeFactors (hh hz)).pos _
  have nb (S : Finset ℕ) : den n S ≤ num n S := Finset.prod_le_prod' fun z _ => Nat.le_succ _
  have wei : term p k * num n C ≤ 2^k*(p+1)*den n C := by
    simp only [num, den, C, chain, Finset.prod_image (chain_mono hp).injective.injOn]
    apply chain_weight hp
    intro i hi
    have mem := members i hi
    exact Nat.le_self_pow ((Nat.prime_of_mem_primeFactors mem).factorization_pos_of_dvd
      hu.2.ne' (Nat.dvd_of_mem_primeFactors mem)).ne' _
  have ful := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hu).2
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hu.2.ne'] at ful
  have full : num n n.primeFactors = 2 * den n n.primeFactors := by
    simpa only [num, den, Nat.add_comm _ 1, ← Nat.prod_primeFactors_pow_factorization hu.2.ne'] using ful
  have sn := split_product sub hr outside (fun z => z^n.factorization z+1)
  have sd := split_product sub hr outside (fun z => z^n.factorization z)
  change num n n.primeFactors = num n C * (r^n.factorization r+1) * num n R at sn
  change den n n.primeFactors = den n C * (r^n.factorization r) * den n R at sd
  rw [sn, sd] at full
  have bal : num n C*(r^n.factorization r+1)*num n R =
      2*den n C*(r^n.factorization r)*den n R := by simpa only [Nat.mul_assoc] using full
  exact cancel_components (positive C sub) ((positive R subR).trans_le (nb R))
    (nb C) wei bal (supply.trans (Nat.add_le_add_right
      (Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hr).pos he) 1))

private theorem even_cofactor {p k r : ℕ} (hp : 2 < p) (tprime : (term p k).Prime)
    (hro : Odd r) (hd : term p k ∣ r^2+1) : 2*term p k ≤ r^2+1 := by
  let t := term p k
  have pt : p ≤ t := by
    have := Nat.le_mul_of_pos_left (p-1) (by positivity : 0 < 2^k)
    dsimp [t, term]; omega
  have todd := tprime.eq_two_or_odd'.resolve_left (by change t ≠ 2; omega)
  obtain ⟨q, hq⟩ := hd
  have ev : Even (r^2+1) := Odd.add_odd (hro.pow) odd_one
  have eq : r^2+1 = t*q := hq
  have high : 2 ≤ q := by
    rw [eq, Nat.even_mul] at ev
    have tn : ¬ Even t := by
      obtain ⟨v, hv⟩ := todd
      change t = 2*v+1 at hv
      rintro ⟨w, hw⟩
      omega
    have qo := ev.resolve_left tn
    have pos : q ≠ 0 := by rintro rfl; simp at eq
    obtain ⟨v,hv⟩ := qo
    omega
  rw [eq, Nat.mul_comm t]
  exact Nat.mul_le_mul_right _ high

/-- The complementary abundancy is within 4/(p+1) of two from below.
This version applies to every odd square supplier, in all residue classes. -/
theorem complementary_deficit {n p k r : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hp : 2 < p) (members : ∀ i ≤ k, term p i ∈ n.primeFactors)
    (hr : r ∈ n.primeFactors) (outside : r ∉ chain p k) (he : 2 ≤ n.factorization r)
    (hro : Odd r) (hd : term p k ∣ r^2 + 1) :
    let R := remaining n p k r
    let D := 2 * den n R - num n R
    0 < D ∧ (p+1)*D < 4*den n R := by
  let t := term p k
  have supply := even_cofactor hp (Nat.prime_of_mem_primeFactors (members k le_rfl)) hro hd
  obtain ⟨below, bound⟩ := cofactor_complement hu (by omega) members hr outside he supply
  let R := remaining n p k r
  let P := den n R
  let Q := num n R
  change Q < 2*P at below
  change 2*2*t*P ≤ 2*(2^k*(p+1))*Q+2*P at bound
  change 0 < 2*P-Q ∧ (p+1)*(2*P-Q) < 4*P
  have pp : 0 < P := by omega
  have E : 2*P-Q + Q = 2*P := by omega
  have shape : t + 2^k = 2^k*p + 1 := by
    dsimp [t, term]
    nlinarith only [congrArg (fun a : ℕ => 2^k*a) (Nat.sub_add_cancel (by omega : 1 ≤ p))]
  have final : (2 * 2^k) * ((p+1)*(2*P-Q)) < (2 * 2^k) * (4*P) := by
    nlinarith only [bound, congrArg (fun a : ℕ => (2 * 2^k) * (p+1) * a) E,
      congrArg (fun a : ℕ => (4*P)*a) shape, pp]
  exact ⟨by omega, Nat.lt_of_mul_lt_mul_left final⟩

/-- If each factor is at least m + 1, the product of the successors differs
from the product of the factors by a controlled multiplicative amount. -/
private theorem tail_product (T : Finset ℕ) (x : ℕ → ℕ) (m : ℕ)
    (least : ∀ i ∈ T, m + 1 ≤ x i) :
    (m + 1) * (∏ i ∈ T, (x i + 1)) ≤ (m + 2 ^ T.card) * (∏ i ∈ T, x i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have h := ih fun j hj => least j (Finset.mem_insert_of_mem hj)
    have hm := Nat.le_mul_of_pos_right m (by positivity : 0 < 2 ^ T.card)
    have hx := Nat.mul_le_mul_left (2 ^ T.card) (least i (Finset.mem_insert_self ..))
    have step : (m + 2 ^ T.card) * (x i + 1) ≤ (m + 2 ^ (T.card + 1)) * x i := by
      rw [pow_succ]
      nlinarith only [hm, hx]
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    calc
      _ = ((m + 1) * ∏ j ∈ T, (x j + 1)) * (x i + 1) := by ring
      _ ≤ ((m + 2 ^ T.card) * ∏ j ∈ T, x j) * (x i + 1) := Nat.mul_le_mul_right _ h
      _ = ((m + 2 ^ T.card) * (x i + 1)) * ∏ j ∈ T, x j := by ring
      _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (∏ j ∈ T, x j) step

/-- A strictly deficient product of a bounded number of integer components has
an effective gap below a prescribed rational b/a. -/
private theorem finite_gap (T : Finset ℕ) (x : ℕ → ℕ) (a b C D : ℕ)
    (ha : 0 < a) (hc : 2 * 2^T.card ≤ C) (hd : 0 < D) (pos : ∀ z ∈ T, 0 < x z)
    (balance : a * (∏ i ∈ T, (x i+1)) + D = b * (∏ i ∈ T, x i)) :
    (a*C) * (∏ i ∈ T, x i) ≤ D * (a*C)^(2^T.card) := by
  induction T using Finset.strongInductionOn generalizing a b with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | ht
    · simpa using Nat.le_mul_of_pos_left (a*C) hd
    let P := ∏ i ∈ T, x i
    let Q := ∏ i ∈ T, (x i+1)
    change a * Q + D = b * P at balance
    obtain ⟨s, hs, least⟩ := T.exists_min_image x ht
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (pos s hs).ne'
    have gap : a < b := by
      have pq : P ≤ Q := Finset.prod_le_prod' fun i _ => Nat.le_succ (x i)
      by_contra! ba
      have := (Nat.mul_le_mul_right P ba).trans (Nat.mul_le_mul_left a pq)
      omega
    have ac2 : 2 ≤ a*C := by
      have cp : 0 < 2^T.card := by positivity
      exact (show 2 ≤ C by omega).trans (Nat.le_mul_of_pos_left C ha)
    by_cases small : x s < a*C
    · have small' : x s+1 ≤ a*C := small
      have split : (a*(x s+1)) * (∏ i ∈ T.erase s, (x i+1)) + D =
          (b*x s) * (∏ i ∈ T.erase s, x i) := by
        rw [Nat.mul_assoc a, Nat.mul_assoc b, Finset.mul_prod_erase T (fun i => x i+1) hs,
          Finset.mul_prod_erase T x hs]
        exact balance
      have card := Nat.pow_le_pow_right (by decide : 0 < 2) (Finset.card_le_card (Finset.erase_subset s T))
      have rem := ih (T.erase s) (Finset.erase_ssubset hs) (a*(x s+1)) (b*x s)
        (by positivity) ((Nat.mul_le_mul_left 2 card).trans hc)
        (fun i hi => pos i (Finset.mem_of_mem_erase hi)) split
      have square : a*(x s+1)*C ≤ (a*C)^2 := by
        simpa only [pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
          Nat.mul_le_mul_left (a*C) small'
      calc
        _ = ((a*C)*x s) * ∏ i ∈ T.erase s, x i := by
          rw [Nat.mul_assoc (a*C) (x s), Finset.mul_prod_erase T x hs]
        _ ≤ (a*(x s+1)*C) * ∏ i ∈ T.erase s, x i := Nat.mul_le_mul_right _ (by
          nlinarith only [Nat.zero_le (a*C)])
        _ ≤ _ := rem
        _ ≤ D * ((a*C)^2)^(2^(T.erase s).card) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left square _)
        _ = _ := by rw [← pow_mul, ← Finset.card_erase_add_one hs, pow_succ' 2]
    · have big : a*(2*2^T.card) ≤ x s := (Nat.mul_le_mul_left _ hc).trans (by omega)
      have tail : x s * Q ≤ (x s + 2^T.card) * P := by
        rw [hm]
        exact (tail_product T x m (fun i hi => by simpa only [hm] using least i hi)).trans
          (Nat.mul_le_mul_right _ (by omega))
      have gP : P ≤ 2*D := (Nat.mul_le_mul_left_iff (pos s hs)).mp (by
        have eq := congrArg (fun w : ℕ => 2*x s*w) balance
        have gb := Nat.mul_le_mul_left (2*x s*P) (show a+1 ≤ b from gap)
        have ub := Nat.mul_le_mul_left (2*a) tail
        have gp := Nat.mul_le_mul_right P big
        nlinarith only [eq, gb, ub, gp])
      have exp2 : 2 ≤ 2^T.card := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (Finset.card_pos.mpr ht)
      calc
        _ ≤ (a*C)*(2*D) := Nat.mul_le_mul_left _ gP
        _ ≤ D*(a*C)^2 := by
          simpa only [pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
            Nat.mul_le_mul_left (D*(a*C)) ac2
        _ ≤ D*(a*C)^(2^T.card) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) exp2)

/-- An explicit uniform bound for every chain length and every supplier
when at most L other prime-power components remain. -/
theorem bounded_remaining_support {n p k r L : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hp : 2 < p) (members : ∀ i ≤ k, term p i ∈ n.primeFactors)
    (hr : r ∈ n.primeFactors) (outside : r ∉ chain p k) (he : 2 ≤ n.factorization r)
    (hro : Odd r) (hd : term p k ∣ r^2 + 1) (size : (remaining n p k r).card ≤ L) :
    let C := 2*2^L
    C*(p+1) < 4*C^(2^L) := by
  let T := remaining n p k r
  let C := 2*2^L
  let P := den n T
  let Q := num n T
  let D := 2*P-Q
  have size' : 2^T.card ≤ 2^L := Nat.pow_le_pow_right (by decide) size
  obtain ⟨dpos, deficit⟩ := complementary_deficit hu hp members hr outside he hro hd
  change 0 < D at dpos
  change (p+1)*D < 4*P at deficit
  have balance : 1 * Q + D = 2*P := by dsimp [D] at dpos ⊢; omega
  have pos (i : ℕ) (hi : i ∈ T) : 0 < i^n.factorization i :=
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hi).1).pos _
  have h := finite_gap T (fun i => i^n.factorization i) 1 2 C D (by decide)
    (Nat.mul_le_mul_left 2 size') dpos pos balance
  simp only [one_mul] at h
  change C*P ≤ D*C^(2^T.card) at h
  have cpos : 0 < C := by dsimp [C]; positivity
  have bounded := h.trans (Nat.mul_le_mul_left D (Nat.pow_le_pow_right cpos size'))
  change C*(p+1) < 4*C^(2^L)
  apply (Nat.mul_lt_mul_left dpos).mp
  nlinarith only [Nat.mul_lt_mul_of_pos_left deficit cpos, Nat.mul_le_mul_left 4 bounded]

/-- Odd primes of the complement that occur to exponent one in n. -/
def simpleOdd (n : ℕ) (T : Finset ℕ) :=
  (T.erase 2).filter fun z => n.factorization z = 1

private theorem six_le_two_exponent {n p : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hp : 19 < p) (mem : p ∈ n.primeFactors) (ev : padicValNat 2 n % 2 = 0) :
    6 ≤ n.factorization 2 := by
  rw [← Nat.factorization_def n Nat.prime_two] at ev
  by_contra! low
  have options := OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hu (by omega)
  have div := Nat.dvd_of_mem_primeFactors mem
  have size := Nat.le_of_dvd hu.2 div
  have table : ∀ z ∈ Finset.Icc 20 90, Nat.Prime z → ¬ z ∣ 6 ∧ ¬ z ∣ 60 ∧ ¬ z ∣ 90 := by
    decide +kernel
  have excluded := table p (Finset.mem_Icc.mpr ⟨hp, by omega⟩) (Nat.prime_of_mem_primeFactors mem)
  rcases options with e | e | e
  · exact excluded.1 (e ▸ div)
  · exact excluded.2.1 (e ▸ div)
  · exact excluded.2.2 (e ▸ div)

/-- With at most three simple odd primes, the odd part contributes at most
256/133. The binary component contributes at most 65/64. -/
theorem few_simple_complement {n : ℕ} (T : Finset ℕ) (sub : T ⊆ n.primeFactors)
    (h6 : 6 ≤ n.factorization 2) (few : (simpleOdd n T).card ≤ 3) :
    133*num n T ≤ 260*den n T := by
  let w (z : ℕ) := 1 + ((z : ℚ) ^ n.factorization z)⁻¹
  have valid (z : ℕ) (hz : z ∈ T.erase 2) : z.Prime ∧ z ≠ 2 ∧ 0 < n.factorization z := by
    have mem := sub (Finset.mem_of_mem_erase hz)
    have fact := Nat.mem_primeFactors.mp mem
    exact ⟨fact.1, Finset.ne_of_mem_erase hz, fact.1.factorization_pos_of_dvd fact.2.2 fact.2.1⟩
  have hodd : (∏ z ∈ T.erase 2, w z) ≤ (256:ℚ)/133 :=
    OMA.R_Erdos1052_erdos_1052_R2.few_simple_odd_product valid few
  have top : (∏ z ∈ T, w z) ≤ (260:ℚ)/133 := by
    by_cases h2 : 2 ∈ T
    · have inv := inv_anti₀ (by norm_num : (0:ℚ) < 2^6)
        (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℚ)) h6)
      have binary : w 2 ≤ 65/64 := by dsimp [w]; norm_num at inv ⊢; linarith
      rw [← Finset.mul_prod_erase T w h2]
      exact (mul_le_mul binary hodd (Finset.prod_nonneg fun i _ => by dsimp [w]; positivity)
        (by norm_num)).trans (by norm_num)
    · rw [Finset.erase_eq_of_notMem h2] at hodd
      exact hodd.trans (by norm_num)
  have ratio : (∏ z ∈ T, w z) = (num n T : ℚ)/(den n T : ℚ) := by
    simp only [num, den, Nat.cast_prod, Nat.cast_add, Nat.cast_one, Nat.cast_pow,
      ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro z hz
    have zp : (0 : ℚ) < z := by exact_mod_cast (Nat.prime_of_mem_primeFactors (sub hz)).pos
    dsimp [w]
    field_simp
  have dp : 0 < den n T := Finset.prod_pos fun z hz =>
    pow_pos (Nat.prime_of_mem_primeFactors (sub hz)).pos _
  rw [ratio, div_le_iff₀ (by exact_mod_cast dp)] at top
  exact_mod_cast (show 133*(num n T : ℚ) ≤ 260*(den n T : ℚ) by linarith only [top])

/-- The three surviving (base, chain-length) pairs in the few-simple-prime case. -/
def candidates : Finset (ℕ × ℕ) := {(29,0), (31,1), (41,0)}

private def initialCandidates : Finset (ℕ × ℕ) := insert (53,0) (insert (79,2) candidates)

private theorem small_prime_certificate :
    ∀ p ∈ Finset.Icc 20 87, p.Prime → ¬ ((p+1)/2).Prime →
      (¬ (term p 1).Prime ∨ ¬ (term p 2).Prime ∨ ¬ (term p 3).Prime) ∧
      ∀ k ∈ Finset.range 3, (∀ i ∈ Finset.range (k+1), (term p i).Prime) →
        4 ∣ term p k-1 →
        2*2*term p k*133 ≤ 2*(2^k*(p+1))*260 + 266 →
        (p,k) ∈ initialCandidates ∧
        (2*(p+1)*term p k*133 ≤ (p+1)*(2^k*(p+1))*260 + 266 → (p,k) ∈ candidates) := by
  decide +kernel

private theorem exceptional_terminal {t r : ℕ} (rp : r.Prime) (ts : t = 53 ∨ t = 313)
    (hd : t ∣ r^2+1) (small : r^2+1 ≤ 4*t) : False := by
  have rsmall : r < 36 := by
    by_contra! high
    have lower := Nat.pow_le_pow_left high 2
    norm_num1 at lower
    rcases ts with rfl | rfl <;> omega
  have table : ∀ z ∈ Finset.range 36, Nat.Prime z →
      ¬ (53 ∣ z^2+1 ∧ z^2+1 ≤ 4*53) ∧ ¬ (313 ∣ z^2+1 ∧ z^2+1 ≤ 4*313) := by
    decide +kernel
  have excludes := table r (Finset.mem_range.mpr rsmall) rp
  rcases ts with rfl | rfl
  · exact excludes.1 ⟨hd, small⟩
  · exact excludes.2 ⟨hd, small⟩

/-- For every residue class of the supplier, at most three simple odd primes
outside the chain and its supplier imply (p,k) is (29,0), (31,1) or (41,0).
The exact cofactor rules out both exceptional terminals outside r ≡ 1 mod p−1. -/
theorem few_simple_candidates {n p k r : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hp : 19 < p) (half : ¬ ((p+1)/2).Prime) (ev : padicValNat 2 n % 2 = 0)
    (members : ∀ i ≤ k, term p i ∈ n.primeFactors)
    (hr : r ∈ n.primeFactors) (outside : r ∉ chain p k) (he : 2 ≤ n.factorization r)
    (hro : Odd r) (hd : term p k ∣ r^2+1) (period : 4 ∣ term p k-1)
    (few : (simpleOdd n (remaining n p k r)).card ≤ 3) :
    (p,k) ∈ candidates := by
  let T := remaining n p k r
  let P := den n T
  let Q := num n T
  let D := 2*P-Q
  have pm : p ∈ n.primeFactors := by
    simpa only [term, pow_zero, one_mul, Nat.sub_add_cancel (by omega : 1 ≤ p)]
      using members 0 (Nat.zero_le k)
  have pp := Nat.prime_of_mem_primeFactors pm
  have primes (i : ℕ) (hi : i ≤ k) := Nat.prime_of_mem_primeFactors (members i hi)
  have cap : 133*Q ≤ 260*P :=
    few_simple_complement T Finset.sdiff_subset (six_le_two_exponent hu hp pm ev) few
  obtain ⟨dpos, deficit⟩ := complementary_deficit hu (by omega) members hr outside he hro hd
  change 0 < D at dpos
  change (p+1)*D < 4*P at deficit
  have dsum : D+Q=2*P := by dsimp [D] at dpos ⊢; omega
  have floor : 6*P ≤ 133*D := by omega
  have coarse : 6*(p+1) < 532 := (Nat.mul_lt_mul_right dpos).mp (by
    nlinarith only [Nat.mul_le_mul_left 4 floor, Nat.mul_lt_mul_of_pos_left deficit (by decide : 0 < 6)])
  have test {h : ℕ} (supply : h*term p k ≤ r^2+1) :
      2*h*term p k*133 ≤ h*(2^k*(p+1))*260 + 266 := by
    have bound := (cofactor_complement hu (by omega) members hr outside he supply).2
    change 2*h*term p k*P ≤ h*(2^k*(p+1))*Q + 2*P at bound
    apply (Nat.mul_le_mul_right_iff (show 0 < P by omega)).mp
    nlinarith only [Nat.mul_le_mul_left 133 bound, Nat.mul_le_mul_left (h*(2^k*(p+1))) cap]
  obtain ⟨cut, table⟩ := small_prime_certificate p (Finset.mem_Icc.mpr ⟨hp, by omega⟩) pp half
  have short : k < 3 := by
    by_contra! large
    rcases cut with no | no | no
    · exact no (primes 1 (by omega))
    · exact no (primes 2 (by omega))
    · exact no (primes 3 large)
  obtain ⟨general, sharp⟩ := table k (Finset.mem_range.mpr short)
    (fun i hi => primes i (by have := Finset.mem_range.mp hi; omega)) period
    (test (even_cofactor (by omega) (primes k le_rfl) hro hd))
  by_cases residue : p-1 ∣ r-1
  · apply sharp
    exact test (SquareChain.square_cofactor_bound (by omega) (Nat.prime_of_mem_primeFactors hr).one_lt
      primes residue hd)
  · by_contra no
    have exceptional : (p = 53 ∧ k = 0) ∨ (p = 79 ∧ k = 2) := by
      simpa only [initialCandidates, Finset.mem_insert, no, or_false, Prod.mk.injEq] using general
    obtain ⟨q, eq⟩ := (show term p k ∣ r^2+1 from hd)
    have bound := test (h := q) (by rw [eq, Nat.mul_comm q])
    have small : q ≤ 4 := by
      rcases exceptional with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num [term] at bound <;> omega
    have ts : term p k = 53 ∨ term p k = 313 := by
      rcases exceptional with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
    exact exceptional_terminal (Nat.prime_of_mem_primeFactors hr) ts hd (by
      rw [eq, Nat.mul_comm (term p k)]
      exact Nat.mul_le_mul_right _ small)

/-- The H2 formulation supplies membership of r in the set of repeated odd
primes. For j = 1 this gives the preceding sieve without any separate
assumption about r lying outside the chain or the exponent of r. -/
theorem h2_square_candidates {n p k r : ℕ} {S : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n) (hrs : r ∈ S)
    (hp : 19 < p) (half : ¬ ((p+1)/2).Prime) (ev : padicValNat 2 n % 2 = 0)
    (members : ∀ i ≤ k, 2^i*(p-1)+1 ∈ n.primeFactors)
    (hd : 2^k*(p-1)+1 ∣ 1+r^2) (period : 4 ∣ (2^k*(p-1)+1)-1)
    (few : (simpleOdd n (remaining n p k r)).card ≤ 3) :
    (p,k) ∈ candidates := by
  obtain ⟨rp, oddbase, square⟩ := (hS r).mp hrs
  have mem := Nat.mem_primeFactors.mpr ⟨rp, (dvd_pow_self r (by decide : 2 ≠ 0)).trans square, hu.2.ne'⟩
  have out : r ∉ chain p k := by
    rintro h
    obtain ⟨i, hi, eq⟩ := Finset.mem_image.mp h
    exact SquareChain.supplier_outside_chain (by omega) members hd i (Finset.mem_range_succ_iff.mp hi) eq.symm
  exact few_simple_candidates hu hp half ev members mem out
    ((rp.pow_dvd_iff_le_factorization hu.2.ne').mp square) (rp.odd_of_ne_two oddbase)
    (by simpa only [term, Nat.add_comm 1 (r^2)] using hd) period few

end UnitaryPerfect.OutsideSquare
