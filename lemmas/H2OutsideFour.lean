import H2OutsideGap

/-!
# Four simple odd primes outside an H2 square chain

Remove the chain and its square supplier. At base p ≥ 4096, if at most
four odd primes in the remainder have exponent one, their set is exactly
{3, 5, 7, 13}, and the exponent of 11 is two. Component divisibility and
a bound on the remaining product then exclude two classes of the binary
exponent. These conclusions also constrain chains with additional simple
primes of small combined abundancy.
-/

namespace UnitaryPerfect.OutsideFour

open UnitaryPerfect.OutsideSquare

def core : Finset ℕ := {3, 5, 7, 13}
private def firstThree : Finset ℕ := {3, 5, 7}
private def small : Finset ℕ := {3, 5, 7, 11, 13, 17}
private def window := (Finset.Ico 3 211).filter Nat.Prime
private def tail : ℚ := 1 + (419:ℚ)⁻¹
private def weight (z e : ℕ) : ℚ := 1 + ((z:ℚ)^e)⁻¹
private def target : ℚ := 2047 / 1024

private theorem one_le_weight (z e : ℕ) : 1 ≤ weight z e := by
  unfold weight
  exact le_add_of_nonneg_right (by positivity)

private theorem weight_nonneg (z e : ℕ) : 0 ≤ weight z e :=
  zero_le_one.trans (one_le_weight z e)

private theorem weight_decreases {z a b : ℕ} (hz : 1 ≤ z) (hab : a ≤ b) :
    weight z b ≤ weight z a := by
  have zp : (0 : ℚ) < z := by exact_mod_cast (show 0 < z by omega)
  exact add_le_add_right (inv_anti₀ (pow_pos zp _) (pow_le_pow_right₀ (by exact_mod_cast hz) hab)) _

private theorem window_bound_at (K : ℕ) (floor : 3 ≤ K) (U : Finset ℕ) (f : ℕ → ℕ)
    (hp : ∀ z ∈ U, z.Prime ∧ z ≠ 2) (outside : ∀ z, K ≤ z → f z = 2) :
    (∏ z ∈ U, weight z (f z)) ≤ (∏ z ∈ (Finset.Ico 3 K).filter Nat.Prime, weight z (f z))*(1+(2*(K:ℚ)-3)⁻¹) := by
  let A := U ∩ (Finset.Ico 3 K).filter Nat.Prime
  have inc : A ⊆ U := Finset.inter_subset_left
  have inwin : A ⊆ (Finset.Ico 3 K).filter Nat.Prime := Finset.inter_subset_right
  have ge (z : ℕ) (hz : z ∈ U \ A) : K ≤ z := by
    obtain ⟨mem, no⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨pr, h2⟩ := hp z mem
    by_contra! h
    exact no (Finset.mem_inter.mpr ⟨mem, Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨by have := pr.two_le; omega, h⟩, pr⟩⟩)
  have low := Finset.prod_le_prod_of_subset_of_one_le (f := fun z => weight z (f z)) inwin
    (fun z _ => weight_nonneg z _) (fun z _ _ => one_le_weight z _)
  have hi : (∏ z ∈ U \ A, weight z (f z)) ≤ 1+(2*(K:ℚ)-3)⁻¹ := by
    rw [Finset.prod_congr rfl (fun z hz => congrArg (weight z) (outside z (ge z hz)))]
    exact OMA.R_Erdos1052_erdos_1052_R2.odd_square_tail (U \ A) K floor (fun z hz =>
      ⟨ge z hz, (hp z (Finset.mem_sdiff.mp hz).1).1.odd_of_ne_two (hp z (Finset.mem_sdiff.mp hz).1).2⟩)
  rw [← Finset.prod_sdiff (f := fun z => weight z (f z)) inc, mul_comm]
  exact mul_le_mul low hi (Finset.prod_nonneg fun z _ => weight_nonneg z _)
    (Finset.prod_nonneg fun z _ => weight_nonneg z _)

private theorem window_bound (U : Finset ℕ) (f : ℕ → ℕ)
    (hp : ∀ z ∈ U, z.Prime ∧ z ≠ 2) (outside : ∀ z, 211 ≤ z → f z = 2) :
    (∏ z ∈ U, weight z (f z)) ≤ (∏ z ∈ window, weight z (f z))*tail := by
  exact (window_bound_at 211 (by decide) U f hp outside).trans_eq (by norm_num [window, tail])

private def promotion (z : ℕ) : ℚ :=
  if z ∈ small then weight z 1 / weight z 2 else 20/19

private theorem promotion_nonneg (z : ℕ) : 0 ≤ promotion z := by
  unfold promotion
  split
  · exact div_nonneg (weight_nonneg _ _) (weight_nonneg _ _)
  · norm_num

private theorem small_prime (z : ℕ) (hp : z.Prime) (h2 : z ≠ 2) (no : z ∉ small) : 19 ≤ z := by
  by_contra! below
  have table : ∀ i ∈ Finset.range 19, Nat.Prime i → i = 2 ∨ i ∈ small := by decide +kernel
  exact no ((table z (Finset.mem_range.mpr below) hp).resolve_left h2)

private theorem promote (U : Finset ℕ) (e : ℕ → ℕ)
    (hp : ∀ z ∈ U, z.Prime ∧ z ≠ 2 ∧ 0 < e z) :
    (∏ z ∈ U, weight z (e z)) ≤
      (∏ z ∈ U, weight z 2) * (∏ z ∈ U.filter (fun i => e i = 1), promotion z) := by
  let S := U.filter fun i => e i = 1
  have point (z : ℕ) (hz : z ∈ U) :
      weight z (e z) ≤ weight z 2 * (if z ∈ S then promotion z else 1) := by
    obtain ⟨pr, h2, ep⟩ := hp z hz
    by_cases sm : z ∈ S
    · rw [if_pos sm, (Finset.mem_filter.mp sm).2]
      unfold promotion
      split_ifs with low
      · have nz : weight z 2 ≠ 0 := (zero_lt_one.trans_le (one_le_weight _ _)).ne'
        exact le_of_eq (by field_simp)
      · have zlarge : (19:ℚ) ≤ z := by exact_mod_cast small_prime z pr h2 low
        have inverse := inv_anti₀ (by norm_num : (0:ℚ)<19) zlarge
        have h : weight z 1 ≤ 20/19 := by simp only [weight, pow_one]; linarith
        exact h.trans (le_mul_of_one_le_left (by norm_num) (one_le_weight _ _))
    · rw [if_neg sm, mul_one]
      have ne : e z ≠ 1 := fun h => sm (Finset.mem_filter.mpr ⟨hz,h⟩)
      exact weight_decreases pr.one_lt.le (by omega)
  have bound := Finset.prod_le_prod (fun z _ => weight_nonneg z (e z)) point
  rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset ..)] at bound
  exact bound

private theorem promotion_bound (S : Finset ℕ) (four : S.card ≤ 4) :
    let A := S ∩ small
    (∏ z ∈ S, promotion z) ≤ (∏ z ∈ A, promotion z) * (20/19:ℚ)^(4-A.card) := by
  let A := S ∩ small
  have inc : A ⊆ S := Finset.inter_subset_left
  change _ ≤ (∏ z ∈ A, promotion z) * _
  rw [← Finset.prod_sdiff (f := promotion) inc, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun z _ => promotion_nonneg z)
  have equal : (∏ z ∈ S \ A, promotion z) = (20/19:ℚ)^(S \ A).card := by
    have c (z : ℕ) (hz : z ∈ S \ A) : promotion z = 20/19 := by
      obtain ⟨yes, no⟩ := Finset.mem_sdiff.mp hz
      exact if_neg fun h => no (Finset.mem_inter.mpr ⟨yes,h⟩)
    rw [Finset.prod_congr rfl c, Finset.prod_const]
  rw [equal, Finset.card_sdiff_of_subset inc]
  exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_right four _)

private def binaryCap (A : Finset ℕ) : ℚ := if firstThree ⊆ A then 257/256 else 65/64

set_option maxRecDepth 6000 in
private theorem square_table : (∏ z ∈ window, weight z 2) * tail ≤ (1219/1000:ℚ) := by
  decide +kernel

set_option maxRecDepth 6000 in
private theorem mask_table : ∀ A ∈ small.powerset, A.card ≤ 4 →
    (A.filter (fun z => z % 3 = 2)).card ≤ 1 → ¬core ⊆ A →
    binaryCap A * (1219/1000) * ((∏ z ∈ A, promotion z)*(20/19:ℚ)^(4-A.card)) ≤ target := by
  decide +kernel

private theorem noncore_product (U : Finset ℕ) (e : ℕ → ℕ)
    (hp : ∀ z ∈ U, z.Prime ∧ z ≠ 2 ∧ 0 < e z)
    (four : (U.filter (fun z => e z = 1)).card ≤ 4)
    (source : ∃ q : ℕ, ∀ z ∈ U, z % 3 = 2 → e z = 1 → z = q)
    (missing : ¬ core ⊆ U.filter (fun z => e z = 1)) :
    let A := (U.filter (fun z => e z = 1)) ∩ small
    binaryCap A * (∏ z ∈ U, weight z (e z)) ≤ target := by
  let S := U.filter fun z => e z = 1
  let A := S ∩ small
  have aa : A ⊆ S := Finset.inter_subset_left
  have bb : A ⊆ small := Finset.inter_subset_right
  obtain ⟨q,hq⟩ := source
  have one : (A.filter (fun z => z%3=2)).card ≤ 1 := by
    have inc : A.filter (fun z => z%3=2) ⊆ {q} := by
      intro z hz
      obtain ⟨hm, res⟩ := Finset.mem_filter.mp hz
      obtain ⟨zu, simple⟩ := Finset.mem_filter.mp (aa hm)
      exact Finset.mem_singleton.mpr (hq z zu res simple)
    simpa using Finset.card_le_card inc
  have table := mask_table A (Finset.mem_powerset.mpr bb) ((Finset.card_le_card aa).trans four) one
    (fun h => missing (h.trans aa))
  have base := (window_bound U (fun _ => 2) (fun z hz => ⟨(hp z hz).1,(hp z hz).2.1⟩)
    (by simp)).trans square_table
  have promo := promote U e hp
  have split := promotion_bound S four
  have bx : 0 ≤ binaryCap A := by unfold binaryCap; split <;> norm_num
  calc
    _ ≤ binaryCap A * ((∏ z ∈ U, weight z 2) * ∏ z ∈ S, promotion z) :=
      mul_le_mul_of_nonneg_left promo bx
    _ ≤ binaryCap A * ((1219/1000) * ((∏ z ∈ A, promotion z)*(20/19:ℚ)^(4-A.card))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul base split (Finset.prod_nonneg fun z _ => promotion_nonneg z)
        (by norm_num)) bx
    _ ≤ _ := by rwa [← mul_assoc]

-- For these eight primes z, the occurrence of z² contributes a factor 5.
private def fiveDonors : Finset ℕ := {17, 23, 37, 43, 47, 53, 67, 73}

private def minExponent (x z : ℕ) :=
  if z ∈ core then 1 else if z = 11 then 4 else if z ∈ fiveDonors ∧ z ≠ x then 3 else 2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem core_table : ∀ x ∈ fiveDonors,
    (1025/1024:ℚ) * ((∏ z ∈ window, weight z (minExponent x z)) * tail) ≤ target := by
  decide +kernel

/-- Hypotheses used from H2 at j=1. The source condition only asserts
uniqueness for odd exponents in the residue class 2 modulo 3. -/
structure SquareBranch (n p k r : ℕ) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  members : ∀ i ≤ k, term p i ∈ n.primeFactors
  rPrime : r.Prime
  rOdd : r ≠ 2
  rSquare : r^2 ∣ n
  supplies : term p k ∣ r^2+1
  evenTwo : padicValNat 2 n % 2 = 0
  source : ∃ q : ℕ, ∀ z ∈ n.primeFactors, z % 3 = 2 → n.factorization z % 2 = 1 → z = q

private abbrev odds (n p k r : ℕ) := (remaining n p k r).erase 2
private abbrev simples (n p k r : ℕ) := simpleOdd n (remaining n p k r)

private theorem index_zero {p k : ℕ} (hp : 1 ≤ p) : p ∈ chain p k := by
  exact Finset.mem_image.mpr ⟨0, by simp, by simp [term, Nat.sub_add_cancel hp]⟩

private theorem initial_mem {n p k r : ℕ} (h : SquareBranch n p k r) (hp : 1 ≤ p) :
    p ∈ n.primeFactors := by
  simpa only [term, pow_zero, one_mul, Nat.sub_add_cancel hp] using h.members 0 (Nat.zero_le k)

private theorem external {n p k r : ℕ} (h : SquareBranch n p k r) (hp : 3 < p) :
    r ∉ chain p k := by
  intro mem
  obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp mem
  exact SquareChain.supplier_outside_chain hp h.members
    (by simpa only [term, Nat.add_comm 1 (r^2)] using h.supplies) i (Finset.mem_range_succ_iff.mp hi) eq.symm

private theorem supplier_mem {n p k r : ℕ} (h : SquareBranch n p k r) : r ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨h.rPrime, (dvd_pow_self r (by decide : 2 ≠ 0)).trans h.rSquare, h.perfect.2.ne'⟩

private theorem odd_mem {n p k r z : ℕ} (hz : z ∈ odds n p k r) :
    z ∈ n.primeFactors ∧ z ≠ 2 ∧ z ≠ r ∧ z ∉ chain p k := by
  obtain ⟨two,rem⟩ := Finset.mem_erase.mp hz
  obtain ⟨mem,ex⟩ := Finset.mem_sdiff.mp rem
  simpa only [Finset.mem_insert, not_or] using (show z ∈ n.primeFactors ∧ z ≠ 2 ∧ z ∉ insert r (chain p k)
    from ⟨mem,two,ex⟩)

private theorem valid {n p k r z : ℕ} (hz : z ∈ odds n p k r) :
    z.Prime ∧ z ≠ 2 ∧ 0 < n.factorization z := by
  have info := odd_mem hz
  obtain ⟨pr,div,hn⟩ := Nat.mem_primeFactors.mp info.1
  exact ⟨pr, info.2.1, pr.factorization_pos_of_dvd hn div⟩

private theorem partial_dvd {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) {V : Finset ℕ}
    (sub : V ⊆ n.primeFactors) : (∏ z ∈ V, (1+z^n.factorization z)) ∣ 2*n := by
  have bal := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hu).2
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hu.2.ne'] at bal
  rw [← bal]
  exact Finset.prod_dvd_prod_of_subset _ _ _ sub

private theorem even_shift {z : ℕ} (pr : z.Prime) (odd : z ≠ 2) (e : ℕ) : 2 ∣ 1+z^e :=
  even_iff_two_dvd.mp (Odd.add_odd odd_one ((pr.odd_of_ne_two odd).pow))

-- The excluded chain base and supplier each contribute an additional factor of 2.
private theorem binary_budget {n p k r b : ℕ} (h : SquareBranch n p k r) (hp : 3 < p)
    {V : Finset ℕ} (sub : V ⊆ odds n p k r) (div : 2^b ∣ ∏ z ∈ V, (1+z^n.factorization z)) :
    b+2 ≤ n.factorization 2+1 := by
  have pm := initial_mem h (by omega)
  have base := index_zero (k := k) (by omega : 1 ≤ p)
  have ex := external h hp
  have pv : p ∉ V := fun hv => (odd_mem (sub hv)).2.2.2 base
  have rv : r ∉ V := fun hv => (odd_mem (sub hv)).2.2.1 rfl
  have pr : p ≠ r := fun eq => ex (eq ▸ base)
  have both : insert p (insert r V) ⊆ n.primeFactors :=
    Finset.insert_subset pm (Finset.insert_subset (supplier_mem h) (fun _ hz => (odd_mem (sub hz)).1))
  have dvd := partial_dvd h.perfect both
  rw [Finset.prod_insert (by simpa using And.intro pr pv), Finset.prod_insert rv] at dvd
  have ds := Nat.mul_dvd_mul (even_shift (Nat.prime_of_mem_primeFactors pm) (by omega) (n.factorization p))
    (Nat.mul_dvd_mul (even_shift h.rPrime h.rOdd (n.factorization r)) div)
  have whole : 2^(b+2) ∣ 2*n := by simpa only [pow_succ, Nat.mul_comm _ 2] using ds.trans dvd
  have bound := (padicValNat_dvd_iff_le (by have := h.perfect.2; omega : 2*n ≠ 0)).mp whole
  rw [padicValNat.mul (by decide) h.perfect.2.ne', padicValNat.self (by decide),
    ← Nat.factorization_def n Nat.prime_two] at bound
  omega

private theorem simple_prod {n p k r : ℕ} {V : Finset ℕ} (sub : V ⊆ simples n p k r) :
    (∏ z ∈ V, (1+z^n.factorization z)) = ∏ z ∈ V, (1+z) := by
  apply Finset.prod_congr rfl
  intro z hz
  rw [(Finset.mem_filter.mp (sub hz)).2, pow_one]

private theorem binary_weight {n a : ℕ} (low : a ≤ n.factorization 2) :
    weight 2 (n.factorization 2) ≤ weight 2 a := weight_decreases (by decide) low

private theorem binary_floors {n p k r : ℕ} (h : SquareBranch n p k r) (hp : 4096 ≤ p) :
    6 ≤ n.factorization 2 ∧ (firstThree ⊆ simples n p k r → 8 ≤ n.factorization 2) := by
  have ev := h.evenTwo
  rw [← Nat.factorization_def n Nat.prime_two] at ev
  constructor
  · by_contra! low
    have choices := OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent h.perfect (by omega)
    have := Nat.le_of_dvd h.perfect.2 (Nat.dvd_of_mem_primeFactors (initial_mem h (by omega)))
    omega
  · intro tri
    have dv : 2^6 ∣ ∏ z ∈ firstThree, (1+z^n.factorization z) := by rw [simple_prod tri]; decide
    have cost := binary_budget h (by omega) (tri.trans (Finset.filter_subset ..)) dv
    omega

private theorem binary_split (n : ℕ) (T : Finset ℕ) :
    (∏ z ∈ T, weight z (n.factorization z)) ≤
      weight 2 (n.factorization 2) * ∏ z ∈ T.erase 2, weight z (n.factorization z) := by
  by_cases m : 2 ∈ T
  · exact (Finset.mul_prod_erase T _ m).symm.le
  · rw [Finset.erase_eq_of_notMem m]
    exact le_mul_of_one_le_left (Finset.prod_nonneg fun z _ => weight_nonneg z _) (one_le_weight 2 _)

private theorem near_two_scaled {n p k r c d : ℕ} (h : SquareBranch n p k r) (hp : 3 < p)
    (hd : 0 < d) (width : 4*d ≤ p+1) (ratio : c+1 = 2*d) :
    (c:ℚ)/d < ∏ z ∈ remaining n p k r, weight z (n.factorization z) := by
  let T := remaining n p k r
  let P := den n T
  let Q := num n T
  obtain ⟨dpos, deficit⟩ := complementary_deficit h.perfect (by omega) h.members (supplier_mem h)
    (external h (by omega)) ((h.rPrime.pow_dvd_iff_le_factorization h.perfect.2.ne').mp h.rSquare)
    (h.rPrime.odd_of_ne_two h.rOdd) h.supplies
  change 0 < 2*P-Q at dpos
  change (p+1)*(2*P-Q) < 4*P at deficit
  have g := (Nat.mul_le_mul_right (2*P-Q) width).trans_lt deficit
  have reduced : d*(2*P-Q) < P := (Nat.mul_lt_mul_left (by decide : 0 < 4)).mp (by
    simpa only [Nat.mul_assoc] using g)
  have exactD : 2*P-Q+Q = 2*P := by omega
  have cut : c*P < d*Q := by
    nlinarith only [reduced, congrArg (fun x : ℕ => d*x) exactD, congrArg (fun x : ℕ => x*P) ratio]
  have denpos : 0 < P := by omega
  have rat : (∏ z ∈ T, weight z (n.factorization z)) = (Q:ℚ)/(P:ℚ) := by
    simp only [Q,P,num,den,Nat.cast_prod,Nat.cast_add,Nat.cast_one,Nat.cast_pow, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro z hz
    have zp : (0:ℚ)<z := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hz).1).pos
    dsimp [weight]
    field_simp
  change (c:ℚ)/d < ∏ z ∈ T, weight z (n.factorization z)
  rw [rat, lt_div_iff₀ (by exact_mod_cast denpos), div_mul_eq_mul_div,
    div_lt_iff₀ (by exact_mod_cast hd)]
  rw [mul_comm (Q:ℚ)]
  exact_mod_cast cut

private theorem near_two {n p k r : ℕ} (h : SquareBranch n p k r) (hp : 4096 ≤ p) :
    target < weight 2 (n.factorization 2) * ∏ z ∈ odds n p k r, weight z (n.factorization z) :=
  (near_two_scaled (c := 2047) (d := 1024) h (by omega) (by decide) (by omega) (by decide)).trans_le
    (binary_split n (remaining n p k r))

private theorem retained_simple_support {n p k r : ℕ} (h : SquareBranch n p k r) (hp : 4096 ≤ p)
    {U : Finset ℕ} (sub : U ⊆ odds n p k r) (few : (U.filter (fun z => n.factorization z = 1)).card ≤ 4)
    (large : target < weight 2 (n.factorization 2) * ∏ z ∈ U, weight z (n.factorization z)) :
    U.filter (fun z => n.factorization z = 1) = core := by
  let S := U.filter fun z => n.factorization z = 1
  have inS : S ⊆ simples n p k r := Finset.filter_subset_filter _ sub
  have includes : core ⊆ S := by
    by_contra no
    obtain ⟨q,hq⟩ := h.source
    have bound := noncore_product U (n.factorization ·) (fun _ hz => valid (sub hz)) few
      ⟨q,fun z hz res one => hq z (odd_mem (sub hz)).1 res (by rw [one])⟩ no
    let A := S ∩ small
    have floors := binary_floors h hp
    have bw : weight 2 (n.factorization 2) ≤ binaryCap A := by
      unfold binaryCap
      split_ifs with tri
      · exact (binary_weight (a := 8) (floors.2 ((tri.trans Finset.inter_subset_left).trans inS))).trans_eq
          (by norm_num [weight])
      · exact (binary_weight (a := 6) floors.1).trans_eq (by norm_num [weight])
    have top := mul_le_mul_of_nonneg_right bw (Finset.prod_nonneg (s := U) fun z _ => weight_nonneg z (n.factorization z))
    exact (not_lt_of_ge (top.trans bound)) large
  exact (Finset.eq_of_subset_of_card_le includes (few.trans (show 4 ≤ core.card by decide))).symm

/-- At large p, having at most four simple odd primes outside the chain
forces their set to be exactly {3,5,7,13}. -/
theorem simple_support {n p k r : ℕ} (h : SquareBranch n p k r) (hp : 4096 ≤ p)
    (few : (simpleOdd n (remaining n p k r)).card ≤ 4) :
    simpleOdd n (remaining n p k r) = core :=
  retained_simple_support h hp Finset.Subset.rfl few (near_two h hp)

private theorem only_one_donor {n q : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (prime : q.Prime) (odd : 2 < q) (one : n.factorization q = 1) {x y : ℕ} (xm : x ∈ n.primeFactors) (ym : y ∈ n.primeFactors)
    (xd : q ∣ 1+x^n.factorization x) (yd : q ∣ 1+y^n.factorization y) : x = y := by
  by_contra neq
  have inc : ({x,y} : Finset ℕ) ⊆ n.primeFactors := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro xm ym
  have dv := partial_dvd hu inc
  rw [Finset.prod_insert (by simpa using neq), Finset.prod_singleton] at dv
  have both : q^2 ∣ 2*n := by simpa only [pow_two] using (Nat.mul_dvd_mul xd yd).trans dv
  have val := (prime.pow_dvd_iff_le_factorization
    (Nat.mul_ne_zero (by decide) hu.2.ne')).mp both
  rw [Nat.factorization_mul (by decide) hu.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_lt odd, one] at val
  contradiction

private theorem core_square_product {n p k r : ℕ} (h : SquareBranch n p k r)
    {U : Finset ℕ} (sub : U ⊆ odds n p k r) (fixed : U.filter (fun z => n.factorization z = 1) = core)
    (no : ¬ (11 ∈ U ∧ n.factorization 11 = 2)) :
    (1025/1024:ℚ) * (∏ z ∈ U, weight z (n.factorization z)) ≤ target := by
  have fs : 5 ∈ U.filter (fun z => n.factorization z = 1) := fixed.symm.subset (show 5 ∈ core by decide)
  have five := (Finset.mem_filter.mp fs).2
  have triggers (z : ℕ) (mem : z ∈ fiveDonors) (two : n.factorization z = 2) :
      5 ∣ 1+z^n.factorization z := by
    rw [two]
    exact (show ∀ q ∈ fiveDonors, 5 ∣ 1+q^2 by decide +kernel) z mem
  obtain ⟨x, hx, single⟩ : ∃ x ∈ fiveDonors,
      ∀ y ∈ fiveDonors, y ∈ U → n.factorization y = 2 → y = x := by
    by_cases active : ∃ z ∈ fiveDonors, z ∈ U ∧ n.factorization z = 2
    · obtain ⟨x,hx,xu,xe⟩ := active
      exact ⟨x,hx,fun y hy yu ye => only_one_donor h.perfect (by decide : Nat.Prime 5) (by decide) five
        (odd_mem (sub yu)).1 (odd_mem (sub xu)).1 (triggers y hy ye) (triggers x hx xe)⟩
    · exact ⟨17,by decide,fun y hy yu ye => (active ⟨y,hy,yu,ye⟩).elim⟩
  obtain ⟨q,hq⟩ := h.source
  have qfive := hq 5 (odd_mem (sub (Finset.mem_filter.mp fs).1)).1 (by decide) (by rw [five])
  have lo (z : ℕ) (hz : z ∈ U) : minExponent x z ≤ n.factorization z := by
    have pos := (valid (sub hz)).2.2
    by_cases cc : z ∈ core
    · rw [minExponent, if_pos cc]
      omega
    have notone : n.factorization z ≠ 1 := fun he =>
      cc (fixed.subset (Finset.mem_filter.mpr ⟨hz,he⟩))
    by_cases elt : z = 11
    · subst z
      have nottwo : n.factorization 11 ≠ 2 := fun he => no ⟨hz,he⟩
      have notodd : n.factorization 11 % 2 ≠ 1 := by
        intro odd
        have := hq 11 (odd_mem (sub hz)).1 (by decide) odd
        omega
      simp only [minExponent, cc, if_false, if_true]
      omega
    by_cases ad : z ∈ fiveDonors ∧ z ≠ x
    · have nottwo : n.factorization z ≠ 2 := fun he => ad.2 (single z ad.1 hz he)
      rw [minExponent, if_neg cc, if_neg elt, if_pos ad]
      omega
    · simp only [minExponent, cc, elt, ad, if_false]
      omega
  have point := Finset.prod_le_prod (s := U) (fun z _ => weight_nonneg z (n.factorization z))
    (fun z hz => weight_decreases (valid (sub hz)).1.one_lt.le (lo z hz))
  have far (z : ℕ) (large : 211 ≤ z) : minExponent x z = 2 := by
    have hc : z ∉ core := fun m => (by omega : ¬z ≤ 13) ((show ∀ i ∈ core, i ≤ 13 by decide) z m)
    have hg : z ∉ fiveDonors := fun m => (by omega : ¬z ≤ 73) ((show ∀ i ∈ fiveDonors, i ≤ 73 by decide) z m)
    simp [minExponent, hc, hg, show z ≠ 11 by omega]
  have dom := window_bound U (minExponent x) (fun z hz => ⟨(valid (sub hz)).1,(valid (sub hz)).2.1⟩) far
  exact (mul_le_mul_of_nonneg_left (point.trans dom) (by norm_num)).trans (core_table x hx)

private theorem retained_eleven_square {n p k r : ℕ} (h : SquareBranch n p k r) (hp : 4096 ≤ p)
    {U : Finset ℕ} (sub : U ⊆ odds n p k r) (fixed : U.filter (fun z => n.factorization z = 1) = core)
    (large : target < weight 2 (n.factorization 2) * ∏ z ∈ U, weight z (n.factorization z)) :
    11 ∈ U ∧ n.factorization 11 = 2 := by
  have cs := fixed.symm.subset
  have inS : (U.filter (fun z => n.factorization z = 1)) ⊆ simples n p k r := Finset.filter_subset_filter _ sub
  have cu : core ⊆ U := cs.trans (Finset.filter_subset ..)
  have floors := binary_floors h hp
  have a8 : 8 ≤ n.factorization 2 := floors.2 (((by decide : firstThree ⊆ core).trans cs).trans inS)
  by_contra no
  apply (not_lt_of_ge ?_) large
  by_cases more : ∃ z ∈ U, z ∉ core
  · obtain ⟨z,zu,zc⟩ := more
    have coreDiv : 2^7 ∣ ∏ i ∈ core, (1+i^n.factorization i) := by rw [simple_prod (cs.trans inS)]; decide
    have ins : 2^8 ∣ ∏ i ∈ insert z core, (1+i^n.factorization i) := by
      rw [Finset.prod_insert zc]
      exact (show 2*2^7 ∣ (1+z^n.factorization z) * ∏ i ∈ core, (1+i^n.factorization i) from
        Nat.mul_dvd_mul (even_shift (valid (sub zu)).1 (valid (sub zu)).2.1 _) coreDiv)
    have budget := binary_budget h (by omega) ((Finset.insert_subset zu cu).trans sub) ins
    have ev := h.evenTwo
    rw [← Nat.factorization_def n Nat.prime_two] at ev
    have bw : weight 2 (n.factorization 2) ≤ 1025/1024 :=
      (binary_weight (a := 10) (by omega)).trans_eq (by norm_num [weight])
    exact (mul_le_mul_of_nonneg_right bw (Finset.prod_nonneg fun i _ => weight_nonneg i _)).trans
      (core_square_product h sub fixed no)
  · have same : U = core := Finset.Subset.antisymm (fun z hz => by_contra fun no => more ⟨z,hz,no⟩) cu
    have odd : (∏ z ∈ U, weight z (n.factorization z)) = 128/65 := by
      rw [same]
      have equal (z : ℕ) (hz : z ∈ core) := (Finset.mem_filter.mp (cs hz)).2
      rw [Finset.prod_congr rfl (fun z hz => congrArg (weight z) (equal z hz))]
      decide +kernel
    change weight 2 (n.factorization 2) * (∏ z ∈ U, weight z (n.factorization z)) ≤ target
    rw [odd]
    exact (mul_le_mul_of_nonneg_right (binary_weight a8) (by norm_num)).trans (by norm_num [weight, target])

/-- Beyond the cutoff, 11 occurs exactly twice in the complementary part. -/
theorem eleven_square {n p k r : ℕ} (h : SquareBranch n p k r) (hp : 4096 ≤ p)
    (few : (simpleOdd n (remaining n p k r)).card ≤ 4) :
    11 ∈ (remaining n p k r).erase 2 ∧ n.factorization 11 = 2 :=
  retained_eleven_square h hp Finset.Subset.rfl (simple_support h hp few) (near_two h hp)

private theorem retained_after_small_tail {n p k r : ℕ} (h : SquareBranch n p k r) (hp : 8192 ≤ p)
    (A : Finset ℕ) (size : A.card ≤ 4)
    (extra : (∏ z ∈ simpleOdd n (remaining n p k r) \ A, (1 + (z:ℚ)⁻¹)) ≤ 4095/4094) :
    let V := odds n p k r \ (simples n p k r \ A)
    A = core ∧ V.filter (fun z => n.factorization z = 1) = core ∧
      target < weight 2 (n.factorization 2) * ∏ z ∈ V, weight z (n.factorization z) := by
  let U := odds n p k r
  let S := simples n p k r
  let E := S \ A
  let V := U \ E
  let f (z : ℕ) := weight z (n.factorization z)
  have eu : E ⊆ U := Finset.sdiff_subset.trans (Finset.filter_subset ..)
  have vu : V ⊆ U := Finset.sdiff_subset
  have kept : (V.filter (fun z => n.factorization z = 1)) ⊆ A := by
    intro z hz
    obtain ⟨zv,one⟩ := Finset.mem_filter.mp hz
    obtain ⟨zu,ne⟩ := Finset.mem_sdiff.mp zv
    by_contra notA
    exact ne (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨zu,one⟩,notA⟩)
  have extra' : (∏ z ∈ E, f z) ≤ 4095/4094 := by
    have equal (z : ℕ) (hz : z ∈ E) : f z = 1+(z:ℚ)⁻¹ := by
      simp only [f, weight, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).2, pow_one]
    rwa [Finset.prod_congr rfl equal]
  have split : (∏ z ∈ U, f z) = (∏ z ∈ V, f z) * ∏ z ∈ E, f z := (Finset.prod_sdiff eu).symm
  have near : (4095/2048:ℚ) < weight 2 (n.factorization 2) * ∏ z ∈ U, f z :=
    (near_two_scaled h (by omega) (by decide : 0 < 2048) (by omega) (by decide : 4095+1=2*2048)).trans_le
      (binary_split n (remaining n p k r))
  rw [split, ← mul_assoc] at near
  have large : target < weight 2 (n.factorization 2) * ∏ z ∈ V, f z := by
    by_contra! low
    have limit := mul_le_mul low extra' (Finset.prod_nonneg fun i _ => weight_nonneg i _) (by norm_num [target])
    exact (not_lt_of_ge (limit.trans_eq (by norm_num [target]))) near
  have fixed := retained_simple_support h (by omega) vu ((Finset.card_le_card kept).trans size) large
  have coreA := fixed.symm.subset.trans kept
  exact ⟨(Finset.eq_of_subset_of_card_le coreA (size.trans (by decide : 4 ≤ core.card))).symm,
    fixed,large⟩

/-- Allow any number of additional simple odd primes. If their combined
factor is at most 4095/4094 after retaining at most four, the retained
primes are exactly the core and 11 still occurs to exponent two. -/
theorem small_simple_tail {n p k r : ℕ} (h : SquareBranch n p k r) (hp : 8192 ≤ p)
    (A : Finset ℕ) (size : A.card ≤ 4)
    (extra : (∏ z ∈ simpleOdd n (remaining n p k r) \ A, (1 + (z:ℚ)⁻¹)) ≤ 4095/4094) :
    A = core ∧ core ⊆ simpleOdd n (remaining n p k r) ∧
      11 ∈ (remaining n p k r).erase 2 ∧ n.factorization 11 = 2 := by
  obtain ⟨a,fixed,large⟩ := retained_after_small_tail h hp A size extra
  have inc : odds n p k r \ (simples n p k r \ A) ⊆ odds n p k r := Finset.sdiff_subset
  obtain ⟨u11,e11⟩ := retained_eleven_square h (by omega) inc fixed large
  exact ⟨a,fixed.symm.subset.trans (Finset.filter_subset_filter _ inc),inc u11,e11⟩

private theorem term_ge {p : ℕ} (hp : 1 ≤ p) (i : ℕ) : p ≤ term p i := by
  have bound := Nat.le_mul_of_pos_left (p-1) (by positivity : 0 < 2^i)
  unfold term
  omega

private theorem not_on_chain {z p k : ℕ} (smallz : z < p) : z ∉ chain p k := by
  rintro mem
  obtain ⟨i,_,eq⟩ := Finset.mem_image.mp mem
  exact (not_le_of_gt smallz) (eq ▸ term_ge (by omega) i)

private theorem small_repeated {n p k r z : ℕ} (h : SquareBranch n p k r)
    (fixed : simples n p k r = core) (smallz : z < p) (zm : z ∈ n.primeFactors)
    (zt : z ≠ 2) (zc : z ∉ core) : 2 ≤ n.factorization z := by
  by_cases zr : z = r
  · subst z
    exact (h.rPrime.pow_dvd_iff_le_factorization h.perfect.2.ne').mp h.rSquare
  have inU : z ∈ odds n p k r := Finset.mem_erase.mpr ⟨zt, Finset.mem_sdiff.mpr
    ⟨zm, by simpa only [Finset.mem_insert, not_or] using And.intro zr (not_on_chain (k := k) smallz)⟩⟩
  have pos := (valid inU).2.2
  have ne : n.factorization z ≠ 1 := fun eq =>
    zc (fixed ▸ (show z ∈ simples n p k r from Finset.mem_filter.mpr ⟨inU,eq⟩))
  omega

private theorem shift_dvd {n z : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (zm : z ∈ n.primeFactors) :
    1+z^n.factorization z ∣ 2*n := by
  simpa only [Finset.prod_singleton] using partial_dvd hu (Finset.singleton_subset_iff.mpr zm)

private theorem force_prime {n z q : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (zm : z ∈ n.primeFactors)
    (qp : q.Prime) (q2 : q ≠ 2) (dv : q ∣ 1+z^n.factorization z) : q ∈ n.primeFactors := by
  have d := qp.dvd_mul.mp (dv.trans (shift_dvd hu zm))
  exact Nat.mem_primeFactors.mpr ⟨qp,d.resolve_left (fun h => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp h)),
    hu.2.ne'⟩

private theorem square_shift {z e : ℕ} (he : e % 4 = 2) : z^2+1 ∣ 1+z^e := by
  have shape : e = 2 * (2*(e/4)+1) := by omega
  have odd : Odd (2*(e/4)+1) := ⟨e/4,rfl⟩
  rw [shape, pow_mul, Nat.add_comm 1]
  simpa using odd.nat_add_dvd_pow_add_pow (z^2) 1

/-- The compulsory 11² component supplies 61. Since 61 is below the
chain and outside the four simple primes, its own component is repeated. -/
theorem sixty_one_repeated {n p k r : ℕ} (h : SquareBranch n p k r) (hp : 4096 ≤ p)
    (few : (simpleOdd n (remaining n p k r)).card ≤ 4) :
    61 ∈ (remaining n p k r).erase 2 ∧ 2 ≤ n.factorization 61 := by
  obtain ⟨eleven,e11⟩ := eleven_square h hp few
  have m61 := force_prime h.perfect (odd_mem eleven).1 (by decide : Nat.Prime 61) (by decide)
    (by rw [e11]; decide)
  have ne : 61 ≠ r := by
    rintro rfl
    have high := term_ge (by omega : 1 ≤ p) k
    have low := Nat.le_of_dvd (by decide : 0 < 61^2+1) h.supplies
    omega
  have u : 61 ∈ odds n p k r := Finset.mem_erase.mpr ⟨by decide, Finset.mem_sdiff.mpr
    ⟨m61, by simpa only [Finset.mem_insert, not_or] using And.intro ne (not_on_chain (k := k) (by omega : 61 < p))⟩⟩
  exact ⟨u, small_repeated h (simple_support h hp few) (by omega) m61 (by decide) (by decide)⟩

/-- Small bases at which repeated applications of z²+1 would send two
factors of 5 into the single 5-component of n. -/
def collisionBases : Finset ℕ := {61, 1861, 1229, 773, 977}

private theorem collision_from_sixty_one {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (five : n.factorization 5 = 1) (s61 : 61 ∈ n.primeFactors) :
    ∃ z ∈ collisionBases, z ∈ n.primeFactors ∧ n.factorization z % 4 ≠ 2 := by
  by_contra! no
  have step {x y : ℕ} (xm : x ∈ n.primeFactors) (xc : x ∈ collisionBases)
      (yp : y.Prime) (y2 : y ≠ 2) (div : y ∣ x^2+1) : y ∈ n.primeFactors :=
    force_prime hu xm yp y2 (div.trans (square_shift (no x xc xm)))
  have s1861 := step s61 (by decide) (by norm_num : Nat.Prime 1861) (by decide) (by norm_num)
  have s1229 := step s1861 (by decide) (by norm_num : Nat.Prime 1229) (by decide) (by norm_num)
  have s773 := step s1229 (by decide) (by norm_num : Nat.Prime 773) (by decide) (by norm_num)
  have s977 := step s1229 (by decide) (by norm_num : Nat.Prime 977) (by decide) (by norm_num)
  have donor {z : ℕ} (zm : z ∈ n.primeFactors) (zc : z ∈ collisionBases) (zd : 5 ∣ z^2+1) :
      5 ∣ 1+z^n.factorization z := zd.trans (square_shift (no z zc zm))
  exact (by decide : 773 ≠ 977) (only_one_donor hu (by decide : Nat.Prime 5) (by decide) five s773 s977
    (donor s773 (by decide) (by decide)) (donor s977 (by decide) (by decide)))

/-- At least one of five specified repeated primes must have an exponent
outside the class 2 modulo 4; for the three bases congruent to 2 modulo 3
the exponent must then be divisible by 4. -/
theorem exponent_alternative {n p k r : ℕ} (h : SquareBranch n p k r) (hp : 4096 ≤ p)
    (few : (simpleOdd n (remaining n p k r)).card ≤ 4) :
    ∃ z ∈ collisionBases, z ∈ n.primeFactors ∧ 2 ≤ n.factorization z ∧
      (4 ∣ n.factorization z ∨ (z ∈ ({61,1861} : Finset ℕ) ∧ Odd (n.factorization z))) := by
  have fixed := simple_support h hp few
  have fs : 5 ∈ simples n p k r := fixed.symm.subset (show 5 ∈ core by decide)
  have five := (Finset.mem_filter.mp fs).2
  have collision := collision_from_sixty_one h.perfect five (odd_mem (sixty_one_repeated h hp few).1).1
  obtain ⟨z,zc,zm,ne⟩ := collision
  have info := (show ∀ q ∈ collisionBases,
      q ≤ 1861 ∧ q ≠ 2 ∧ q ∉ core ∧ (q ∈ ({61,1861} : Finset ℕ) ∨ q%3=2) by decide +kernel) z zc
  refine ⟨z,zc,zm,small_repeated h fixed (by omega) zm info.2.1 info.2.2.1,?_⟩
  by_cases even : n.factorization z % 2 = 0
  · exact Or.inl (by omega)
  · right
    refine ⟨info.2.2.2.resolve_right (fun res => ?_), Nat.odd_iff.mpr (by omega)⟩
    obtain ⟨q,hq⟩ := h.source
    have q5 := hq 5 (odd_mem (Finset.mem_filter.mp fs).1).1 (by decide) (by rw [five])
    have qz := hq z zm res (by omega)
    have z5 : z ≠ 5 := fun eq => info.2.2.1 (eq ▸ (show 5 ∈ core by decide))
    omega

/-- A uniform bound for the four-simple-prime branch when the repeated
components among the five collision bases have exponent twice an odd integer. -/
theorem bound_of_local_exponents {n p k r : ℕ} (h : SquareBranch n p k r)
    (few : (simpleOdd n (remaining n p k r)).card ≤ 4)
    (levels : ∀ z ∈ collisionBases, z ∈ n.primeFactors → 2 ≤ n.factorization z → n.factorization z % 4 = 2) :
    p < 4096 := by
  by_contra! high
  obtain ⟨z,hz,zm,rep,dv | ⟨_,a,ha⟩⟩ := exponent_alternative h high few
  · have := levels z hz zm rep
    omega
  · have := levels z hz zm rep
    omega

/-- A repeated component with odd exponent that supplies 11. -/
def HasOddElevenDonor (n : ℕ) : Prop :=
  ∃ z ∈ n.primeFactors, z % 3 = 1 ∧ 3 ≤ n.factorization z ∧
    Odd (n.factorization z) ∧ 11 ∣ 1+z^n.factorization z

private theorem eleven_not_even {z e : ℕ} (ev : e % 2 = 0) : ¬ 11 ∣ 1+z^e := by
  rw [show e = e/2*2 by omega, pow_mul]
  intro dv
  have eq := (ZMod.natCast_eq_zero_iff _ 11).mpr dv
  push_cast at eq
  exact (show ∀ a : ZMod 11, 1+a^2 ≠ 0 by decide +kernel) _ eq

/-- Without an odd-exponent repeated donor of 11, both copies of 11 in n
come from the single simple component p+1. The prime chain must end
before index 9, where its term would be a multiple of 11. -/
theorem eleven_supply_alternative {n p k r : ℕ} (h : SquareBranch n p k r) (hp : 4096 ≤ p)
    (few : (simpleOdd n (remaining n p k r)).card ≤ 4) :
    HasOddElevenDonor n ∨
      (n.factorization p = 1 ∧ p % 3 = 1 ∧ 121 ∣ p+1 ∧ k ≤ 8) := by
  by_cases donor : HasOddElevenDonor n
  · exact Or.inl donor
  right
  have fixed := simple_support h hp few
  have ecore (z : ℕ) (zc : z ∈ core) := (Finset.mem_filter.mp (fixed.symm.subset zc)).2
  have fm := (odd_mem (Finset.mem_filter.mp (fixed.symm.subset (by decide : 5 ∈ core))).1).1
  obtain ⟨q,hq⟩ := h.source
  have q5 := hq 5 fm (by decide) (by rw [ecore 5 (by decide)])
  have p11 : Nat.Prime 11 := by decide
  have pm := initial_mem h (by omega)
  have pprime := Nat.prime_of_mem_primeFactors pm
  have residues {z : ℕ} (zm : z ∈ n.primeFactors) (odd : n.factorization z % 2 = 1) :
      z = 3 ∨ z = 5 ∨ z % 3 = 1 := by
    by_cases zero : z % 3 = 0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (Nat.prime_of_mem_primeFactors zm)).mp
        (Nat.dvd_of_mod_eq_zero zero)).symm
    by_cases two : z % 3 = 2
    · exact Or.inr (Or.inl ((hq z zm two odd).trans q5.symm))
    · exact Or.inr (Or.inr (by omega))
  have simple {z : ℕ} (zm : z ∈ n.primeFactors) (dv : 11 ∣ 1+z^n.factorization z) :
      n.factorization z = 1 := by
    have odd : n.factorization z % 2 = 1 := by
      by_contra! notodd
      exact eleven_not_even (by omega : n.factorization z % 2 = 0) dv
    rcases residues zm odd with rfl | rfl | res
    · exact ecore 3 (by decide)
    · exact ecore 5 (by decide)
    · by_contra! ne
      exact donor ⟨z,zm,res,by omega,Nat.odd_iff.mpr odd,dv⟩
  have ev := h.evenTwo
  rw [← Nat.factorization_def n Nat.prime_two] at ev
  have onlybase {z : ℕ} (zm : z ∈ n.primeFactors) (dv : 11 ∣ 1+z^n.factorization z) : z = p := by
    have one := simple zm dv
    rw [one, pow_one] at dv
    by_cases member : z ∈ chain p k
    · obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp member
      cases i with
      | zero => simpa only [term,pow_zero,one_mul,Nat.sub_add_cancel (by omega : 1 ≤ p)] using eq.symm
      | succ i =>
        have shift : 1+z = 2*term p i := by rw [← eq]; unfold term; rw [pow_succ]; ring
        have idiv := (p11.dvd_mul.mp (shift ▸ dv)).resolve_left (by decide)
        have prev := Nat.prime_of_mem_primeFactors (h.members i (by have := Finset.mem_range.mp hi; omega))
        have eq11 := (Nat.prime_dvd_prime_iff_eq p11 prev).mp idiv
        have size := term_ge (by omega : 1 ≤ p) i
        omega
    · have two : z ≠ 2 := by rintro rfl; omega
      have zr : z ≠ r := by
        rintro rfl
        have rep := (h.rPrime.pow_dvd_iff_le_factorization h.perfect.2.ne').mp h.rSquare
        omega
      have zu : z ∈ odds n p k r := Finset.mem_erase.mpr ⟨two, Finset.mem_sdiff.mpr
        ⟨zm, by simpa only [Finset.mem_insert, not_or] using And.intro zr member⟩⟩
      have corez := fixed.subset (Finset.mem_filter.mpr ⟨zu,one⟩)
      exact ((show ∀ v ∈ core, ¬ 11 ∣ 1+v by decide) z corez dv).elim
  let g (z : ℕ) := 1+z^n.factorization z
  have cop : (11^2).Coprime (∏ z ∈ n.primeFactors.erase p, g z) := by
    apply Nat.Coprime.pow_left
    apply p11.coprime_iff_not_dvd.mpr
    intro dv
    obtain ⟨z,zm,zd⟩ := (p11.prime.dvd_finsetProd_iff g).mp dv
    exact (Finset.ne_of_mem_erase zm) (onlybase (Finset.mem_of_mem_erase zm) zd)
  have e11 := (eleven_square h hp few).2
  have hd := (p11.pow_dvd_iff_le_factorization h.perfect.2.ne').mpr (show 2 ≤ n.factorization 11 by omega)
  have bal := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect h.perfect).2
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod h.perfect.2.ne'] at bal
  have all : 11^2 ∣ ∏ z ∈ n.primeFactors, g z := bal.symm ▸ hd.trans (dvd_mul_left n 2)
  rw [← Finset.mul_prod_erase n.primeFactors g pm] at all
  have pd := cop.dvd_of_dvd_mul_right all
  have pe := simple pm ((by decide : 11 ∣ 11^2).trans pd)
  have split : 121 ∣ p+1 := by
    change 11^2 ∣ p+1
    simpa only [g,pe,pow_one,Nat.add_comm 1] using pd
  refine ⟨pe,?_,split,?_⟩
  · rcases residues pm (by rw [pe]) with small | small | good
    · omega
    · omega
    · exact good
  · by_contra! long
    have div : 11 ∣ term p 9 := by unfold term; norm_num; omega
    have prime9 := Nat.prime_of_mem_primeFactors (h.members 9 long)
    have size := term_ge (by omega : 1 ≤ p) 9
    have eq11 := (Nat.prime_dvd_prime_iff_eq p11 prime9).mp div
    omega

/-- A long chain with four remaining simple odd primes needs an odd-exponent
repeated donor of 11 once its base passes the cutoff. -/
theorem bound_for_long_chain {n p k r : ℕ} (h : SquareBranch n p k r)
    (few : (simpleOdd n (remaining n p k r)).card ≤ 4) (long : 9 ≤ k)
    (no : ¬ HasOddElevenDonor n) : p < 4096 := by
  by_contra! large
  have short := ((eleven_supply_alternative h large few).resolve_left no).2.2.2
  omega

private theorem small_simple_not_extra {n p k r z : ℕ} {A : Finset ℕ}
    (extra : (∏ i ∈ simpleOdd n (remaining n p k r) \ A, (1 + (i:ℚ)⁻¹)) ≤ 4095/4094)
    (mem : z ∈ simples n p k r) (low : z < 4094) : z ∈ A := by
  by_contra outside
  let E := simples n p k r \ A
  have ze : z ∈ E := Finset.mem_sdiff.mpr ⟨mem,outside⟩
  have one := Finset.prod_le_prod_of_subset_of_one_le (f := fun i : ℕ => 1+(i:ℚ)⁻¹)
    (Finset.singleton_subset_iff.mpr ze) (fun _ _ => by positivity)
    (fun _ _ _ => le_add_of_nonneg_right (by positivity))
  rw [Finset.prod_singleton] at one
  have zp : (0:ℚ)<z := by exact_mod_cast (valid (Finset.mem_filter.mp mem).1).1.pos
  have large := (inv_lt_inv₀ (by norm_num : (0:ℚ)<4094) zp).mpr (by exact_mod_cast low)
  have lim := one.trans extra
  linarith

/-- A numerical bound allowing arbitrarily many simple odd primes. Only
their product beyond four retained primes and the exponents at the five
collision bases are restricted. -/
theorem bound_of_small_tail_and_exponents {n p k r : ℕ} (h : SquareBranch n p k r)
    (A : Finset ℕ) (size : A.card ≤ 4)
    (extra : (∏ z ∈ simpleOdd n (remaining n p k r) \ A, (1 + (z:ℚ)⁻¹)) ≤ 4095/4094)
    (levels : ∀ z ∈ collisionBases, z ∈ n.primeFactors → 2 ≤ n.factorization z → n.factorization z % 4 = 2) :
    p < 8192 := by
  by_contra! high
  obtain ⟨retained,coreIn,eleven,e11⟩ := small_simple_tail h high A size extra
  have five := (Finset.mem_filter.mp (coreIn (by decide : 5 ∈ core))).2
  have m61 := force_prime h.perfect (odd_mem eleven).1 (by decide : Nat.Prime 61) (by decide)
    (by rw [e11]; decide)
  obtain ⟨z,zc,zm,bad⟩ := collision_from_sixty_one h.perfect five m61
  have info := (show ∀ i ∈ collisionBases, i ≤ 1861 ∧ i ≠ 2 ∧ i ∉ core by decide +kernel) z zc
  apply bad (levels z zc zm ?_)
  by_cases zr : z = r
  · subst z
    exact (h.rPrime.pow_dvd_iff_le_factorization h.perfect.2.ne').mp h.rSquare
  have zu : z ∈ odds n p k r := Finset.mem_erase.mpr ⟨info.2.1, Finset.mem_sdiff.mpr
    ⟨zm, by simpa only [Finset.mem_insert, not_or] using And.intro zr (not_on_chain (k := k) (by omega : z < p))⟩⟩
  have pos := (valid zu).2.2
  have ne : n.factorization z ≠ 1 := fun one => info.2.2 (retained.subset
    (small_simple_not_extra extra (Finset.mem_filter.mpr ⟨zu,one⟩) (by omega)))
  omega

/-- The full contribution of a second chain starting at u is at most
(u+1)/(u−1), uniformly in its length. At u ≥ 8189 it fits the allowance
4095/4094 for additional simple odd primes. -/
private theorem second_chain_product {u l : ℕ} (hu : 8189 ≤ u) :
    (∏ z ∈ chain u l, (1+(z:ℚ)⁻¹)) ≤ 4095/4094 := by
  have inc : StrictMono (term u) := by
    intro i j ij
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_right (by decide : 1 < 2) ij) (by omega : 0 < u-1)) 1
  rw [chain, Finset.prod_image inc.injective.injOn]
  have uq : (8189:ℚ) ≤ u := by exact_mod_cast hu
  have pos : (0:ℚ) < u-1 := by linarith
  have positive (i : ℕ) : 0 < (2:ℚ)^i * ((u:ℚ)-1)+1 := by positivity
  have telescope : (∏ i ∈ Finset.range (l+1), (1+((term u i : ℕ):ℚ)⁻¹)) =
      (2:ℚ)^l*((u:ℚ)+1)/((2:ℚ)^l*((u:ℚ)-1)+1) := by
    simp only [term, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ u),
      Nat.cast_ofNat, Nat.cast_one]
    induction l with
    | zero => simp; field_simp
    | succ l ih =>
      rw [Finset.prod_range_succ, ih]
      field_simp [(positive l).ne', (positive (l+1)).ne']
      ring
  rw [telescope, div_le_iff₀ (positive l)]
  have bound := mul_le_mul_of_nonneg_left uq (by positivity : (0:ℚ) ≤ 2^l)
  nlinarith only [bound]

/-- If all additional simple primes lie on a second chain with base at least
8189, its length and the number of repeated primes may both be arbitrary. -/
theorem bound_with_second_chain {n p k r u l : ℕ} (h : SquareBranch n p k r)
    (A : Finset ℕ) (size : A.card ≤ 4) (hu : 8189 ≤ u)
    (cover : simpleOdd n (remaining n p k r) \ A ⊆ chain u l)
    (levels : ∀ z ∈ collisionBases, z ∈ n.primeFactors → 2 ≤ n.factorization z → n.factorization z % 4 = 2) :
    p < 8192 := by
  apply bound_of_small_tail_and_exponents h A size _ levels
  exact (Finset.prod_le_prod_of_subset_of_one_le (f := fun i : ℕ => 1+(i:ℚ)⁻¹) cover
    (fun _ _ => by positivity) (fun _ _ _ => le_add_of_nonneg_right (by positivity))).trans
    (second_chain_product hu)

-- The binary component alone supplies the simple factors 5 and 13 when
-- its exponent is 6 mod 12. Exclude every competing square component.
private def binaryMinimum (z : ℕ) : ℕ :=
  if 1001 ≤ z then 2 else if z ∈ core then 1
  else if 5 ∣ 1+z^2 ∨ 13 ∣ 1+z^2 then (if z % 3 = 2 then 4 else 3) else 2

private def binaryBlock (a b : ℕ) : ℚ :=
  ∏ z ∈ Finset.Ico a b, if z.Prime then weight z (binaryMinimum z) else 1

private theorem binary_next {a b : ℕ} {v w : ℚ} (ha : 3 ≤ a) (hb : a ≤ b)
    (prev : binaryBlock 3 a ≤ v) (block : v * binaryBlock a b ≤ w) : binaryBlock 3 b ≤ w := by
  have nonneg : 0 ≤ binaryBlock a b := Finset.prod_nonneg fun z _ => by
    split <;> first | exact weight_nonneg z _ | norm_num
  exact (Finset.prod_Ico_consecutive _ ha hb).symm.le.trans
    ((mul_le_mul_of_nonneg_right prev nonneg).trans block)

-- Each rounded upper bound is checked over a short interval independently.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem binary_table :
    (262145/262144:ℚ) * ((∏ z ∈ (Finset.Ico 3 1001).filter Nat.Prime, weight z (binaryMinimum z)) *
      (1+(2*(1001:ℚ)-3)⁻¹)) ≤ target := by
  have h101 : binaryBlock 3 101 ≤ 199681286/100000000 := by decide +kernel
  have h201 : binaryBlock 3 201 ≤ 199755303/100000000 :=
    binary_next (by decide) (by decide) h101 (by decide +kernel)
  have h301 : binaryBlock 3 301 ≤ 199771934/100000000 :=
    binary_next (by decide) (by decide) h201 (by decide +kernel)
  have h401 : binaryBlock 3 401 ≤ 199780204/100000000 :=
    binary_next (by decide) (by decide) h301 (by decide +kernel)
  have h501 : binaryBlock 3 501 ≤ 199789534/100000000 :=
    binary_next (by decide) (by decide) h401 (by decide +kernel)
  have h601 : binaryBlock 3 601 ≤ 199792833/100000000 :=
    binary_next (by decide) (by decide) h501 (by decide +kernel)
  have h701 : binaryBlock 3 701 ≤ 199795714/100000000 :=
    binary_next (by decide) (by decide) h601 (by decide +kernel)
  have h801 : binaryBlock 3 801 ≤ 199798310/100000000 :=
    binary_next (by decide) (by decide) h701 (by decide +kernel)
  have h901 : binaryBlock 3 901 ≤ 199800017/100000000 :=
    binary_next (by decide) (by decide) h801 (by decide +kernel)
  have h1001 : binaryBlock 3 1001 ≤ 199801143/100000000 :=
    binary_next (by decide) (by decide) h901 (by decide +kernel)
  rw [Finset.prod_filter]
  change (262145/262144:ℚ) * (binaryBlock 3 1001 * _) ≤ target
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1001 (by norm_num)) (by norm_num)).trans
    (by norm_num [target])

private theorem blocked_square_product {n p k r : ℕ} (h : SquareBranch n p k r)
    {U : Finset ℕ} (sub : U ⊆ odds n p k r) (fixed : U.filter (fun z => n.factorization z = 1) = core)
    (blocked : ∀ z ∈ U, (5 ∣ 1+z^2 ∨ 13 ∣ 1+z^2) → n.factorization z ≠ 2) :
    (262145/262144:ℚ) * (∏ z ∈ U, weight z (n.factorization z)) ≤ target := by
  have cs := fixed.symm.subset
  obtain ⟨q,hq⟩ := h.source
  have fs := Finset.mem_filter.mp (cs (by decide : 5 ∈ core))
  have qfive := hq 5 (odd_mem (sub fs.1)).1 (by decide) (by rw [fs.2])
  have lo (z : ℕ) (hz : z ∈ U) : binaryMinimum z ≤ n.factorization z := by
    obtain ⟨pr,h2,pos⟩ := valid (sub hz)
    by_cases cc : z ∈ core
    · have small := (show ∀ i ∈ core, i ≤ 13 by decide) z cc
      simp only [binaryMinimum, show ¬ 1001 ≤ z by omega, cc, if_false, if_true]
      omega
    have notone : n.factorization z ≠ 1 := fun he =>
      cc (fixed.subset (Finset.mem_filter.mpr ⟨hz,he⟩))
    by_cases far : 1001 ≤ z
    · rw [binaryMinimum, if_pos far]; omega
    rw [binaryMinimum, if_neg far, if_neg cc]
    by_cases bad : 5 ∣ 1+z^2 ∨ 13 ∣ 1+z^2
    · rw [if_pos bad]
      have ne := blocked z hz bad
      split_ifs with res
      · have noodd : n.factorization z % 2 ≠ 1 := by
          intro odd
          have eq := (hq z (odd_mem (sub hz)).1 res odd).trans qfive.symm
          exact cc (eq ▸ (by decide : 5 ∈ core))
        omega
      · omega
    · rw [if_neg bad]; omega
  have point := Finset.prod_le_prod (s := U) (fun z _ => weight_nonneg z (n.factorization z))
    (fun z hz => weight_decreases (valid (sub hz)).1.one_lt.le (lo z hz))
  have dom := window_bound_at 1001 (by decide) U binaryMinimum
    (fun z hz => ⟨(valid (sub hz)).1,(valid (sub hz)).2.1⟩) (fun z large => by simp [binaryMinimum,large])
  exact (mul_le_mul_of_nonneg_left (point.trans dom) (by norm_num)).trans binary_table

private theorem binary_mem_and_floor {n p k r : ℕ} (h : SquareBranch n p k r) (hp : 4096 ≤ p)
    {U : Finset ℕ} (sub : U ⊆ odds n p k r) (fixed : U.filter (fun z => n.factorization z = 1) = core) :
    2 ∈ n.primeFactors ∧ 8 ≤ n.factorization 2 := by
  have inS : U.filter (fun z => n.factorization z = 1) ⊆ simples n p k r := Finset.filter_subset_filter _ sub
  have a8 := (binary_floors h hp).2 (((by decide : firstThree ⊆ core).trans fixed.symm.subset).trans inS)
  refine ⟨?_,a8⟩
  rw [← Nat.support_factorization, Finsupp.mem_support_iff]
  omega

private theorem binary_shift {a b d : ℕ} (res : a % (2*b) = b) (div : d ∣ (2:ℕ)^b+1) :
    d ∣ 1+(2:ℕ)^a := by
  let j := a/(2*b)
  have shape : a = b*(2*j+1) := by
    calc
      a = a % (2*b) + (2*b)*j := (Nat.mod_add_div a (2*b)).symm
      _ = b*(2*j+1) := by rw [res]; ring
  rw [shape, pow_mul, Nat.add_comm 1]
  have odd : Odd (2*j+1) := ⟨j,rfl⟩
  exact Nat.dvd_trans div (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^b:ℕ) 1)

private theorem saturated_binary_bound {n p k r : ℕ} (h : SquareBranch n p k r) (hp : 4096 ≤ p)
    {U : Finset ℕ} (sub : U ⊆ odds n p k r) (fixed : U.filter (fun z => n.factorization z = 1) = core)
    (ha : padicValNat 2 n % 12 = 6) :
    weight 2 (n.factorization 2) * (∏ z ∈ U, weight z (n.factorization z)) ≤ target := by
  rw [← Nat.factorization_def n Nat.prime_two] at ha
  obtain ⟨two,a8⟩ := binary_mem_and_floor h hp sub fixed
  have both := binary_shift ha (by decide : 65 ∣ (2:ℕ)^6+1)
  have five := (Finset.mem_filter.mp (fixed.symm.subset (by decide : 5 ∈ core))).2
  have thir := (Finset.mem_filter.mp (fixed.symm.subset (by decide : 13 ∈ core))).2
  have blocked (z : ℕ) (hz : z ∈ U) (bad : 5 ∣ 1+z^2 ∨ 13 ∣ 1+z^2) (eq : n.factorization z = 2) : False := by
    rcases bad with b | b
    · exact (odd_mem (sub hz)).2.1 (only_one_donor h.perfect (by decide : Nat.Prime 5) (by decide) five
        (odd_mem (sub hz)).1 two (by rwa [eq]) ((by decide : 5 ∣ 65).trans both))
    · exact (odd_mem (sub hz)).2.1 (only_one_donor h.perfect (by decide : Nat.Prime 13) (by decide) thir
        (odd_mem (sub hz)).1 two (by rwa [eq]) ((by decide : 13 ∣ 65).trans both))
  have bw : weight 2 (n.factorization 2) ≤ 262145/262144 :=
    (binary_weight (a := 18) (by omega)).trans_eq (by norm_num [weight])
  exact (mul_le_mul_of_nonneg_right bw (Finset.prod_nonneg fun z _ => weight_nonneg z _)).trans
    (blocked_square_product h sub fixed blocked)

private theorem no_binary_twenty_five {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (two : 2 ∈ n.primeFactors) (five : n.factorization 5 = 1) : n.factorization 2 % 20 ≠ 10 := by
  intro res
  have div := binary_shift res (by decide : 25 ∣ (2:ℕ)^10+1)
  have part := partial_dvd hu (Finset.singleton_subset_iff.mpr two)
  rw [Finset.prod_singleton] at part
  have both : 5^2 ∣ 2*n := div.trans part
  have val := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization
    (Nat.mul_ne_zero (by decide) hu.2.ne')).mp both
  rw [Nat.factorization_mul (by decide) hu.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_lt (by decide : 2 < 5), five] at val
  contradiction

private theorem binary_residue_estimate {n p k r : ℕ} (h : SquareBranch n p k r) (hp : 4096 ≤ p)
    {U : Finset ℕ} (sub : U ⊆ odds n p k r) (fixed : U.filter (fun z => n.factorization z = 1) = core)
    (ha : padicValNat 2 n % 12 = 6 ∨ padicValNat 2 n % 20 = 10) :
    weight 2 (n.factorization 2) * (∏ z ∈ U, weight z (n.factorization z)) ≤ target := by
  rcases ha with six | ten
  · exact saturated_binary_bound h hp sub fixed six
  · have five := (Finset.mem_filter.mp (fixed.symm.subset (by decide : 5 ∈ core))).2
    rw [← Nat.factorization_def n Nat.prime_two] at ten
    exact (no_binary_twenty_five h.perfect (binary_mem_and_floor h hp sub fixed).1 five ten).elim

/-- At most four simple odd primes in the complement give an absolute
bound in the binary classes 6 mod 12 and 10 mod 20. -/
theorem bound_at_binary_residue {n p k r : ℕ} (h : SquareBranch n p k r)
    (few : (simpleOdd n (remaining n p k r)).card ≤ 4) (ha : padicValNat 2 n % 12 = 6 ∨ padicValNat 2 n % 20 = 10) :
    p < 4096 := by
  by_contra! high
  exact (not_lt_of_ge (binary_residue_estimate h high Finset.Subset.rfl (simple_support h high few) ha))
    (near_two h high)

/-- The same binary residues give an absolute bound with arbitrarily many
additional simple primes when their combined abundancy is small. -/
theorem bound_at_binary_residue_with_small_tail {n p k r : ℕ} (h : SquareBranch n p k r)
    (A : Finset ℕ) (size : A.card ≤ 4)
    (extra : (∏ z ∈ simpleOdd n (remaining n p k r) \ A, (1 + (z:ℚ)⁻¹)) ≤ 4095/4094)
    (ha : padicValNat 2 n % 12 = 6 ∨ padicValNat 2 n % 20 = 10) : p < 8192 := by
  by_contra! high
  obtain ⟨_,fixed,large⟩ := retained_after_small_tail h high A size extra
  exact (not_lt_of_ge (binary_residue_estimate h (by omega) Finset.sdiff_subset fixed ha)) large

/-- A second chain of any length starting at 8189 or above has sufficiently
small total contribution in both binary exponent classes. -/
theorem bound_at_binary_residue_with_second_chain {n p k r u l : ℕ} (h : SquareBranch n p k r)
    (A : Finset ℕ) (size : A.card ≤ 4) (hu : 8189 ≤ u)
    (cover : simpleOdd n (remaining n p k r) \ A ⊆ chain u l)
    (ha : padicValNat 2 n % 12 = 6 ∨ padicValNat 2 n % 20 = 10) : p < 8192 := by
  apply bound_at_binary_residue_with_small_tail h A size _ ha
  exact (Finset.prod_le_prod_of_subset_of_one_le (f := fun i : ℕ => 1+(i:ℚ)⁻¹) cover
    (fun _ _ => by positivity) (fun _ _ _ => le_add_of_nonneg_right (by positivity))).trans
    (second_chain_product hu)

/-- If the binary exponent is 2 mod 4, the binary component supplies 5.
At large base the unique 13-donor must then be 31 squared. -/
theorem thirty_one_square {n p k r : ℕ} (h : SquareBranch n p k r) (hp : 8192 ≤ p)
    (few : (simpleOdd n (remaining n p k r)).card ≤ 4) (ha : padicValNat 2 n % 4 = 2) :
    31 ∈ (remaining n p k r).erase 2 ∧ n.factorization 31 = 2 := by
  let U := odds n p k r
  have fixed := simple_support h (by omega) few
  obtain ⟨two,a8⟩ := binary_mem_and_floor h (by omega) Finset.Subset.rfl fixed
  have five := (Finset.mem_filter.mp (fixed.symm.subset (by decide : 5 ∈ core))).2
  have thir := (Finset.mem_filter.mp (fixed.symm.subset (by decide : 13 ∈ core))).2
  rw [← Nat.factorization_def n Nat.prime_two] at ha
  have binary5 := binary_shift ha (by decide : 5 ∣ (2:ℕ)^2+1)
  have a14 : 14 ≤ n.factorization 2 := by
    have nz := no_binary_twenty_five h.perfect two five
    omega
  have no5 (z : ℕ) (hz : z ∈ U) (eq : n.factorization z = 2) (dv : 5 ∣ 1+z^2) : False :=
    (odd_mem hz).2.1 (only_one_donor h.perfect (by decide : Nat.Prime 5) (by decide) five
      (odd_mem hz).1 two (by rwa [eq]) binary5)
  by_contra missing
  have big (z : ℕ) (hz : z ∈ U) (eq : n.factorization z = 2) (dv : 13 ∣ 1+z^2) : 109 ≤ z := by
    by_contra! low
    have table : ∀ i ∈ Finset.range 109, i.Prime → i ≠ 2 → 13 ∣ 1+i^2 →
        i ∈ core ∨ i = 31 ∨ 5 ∣ 1+i^2 := by decide +kernel
    rcases table z (Finset.mem_range.mpr low) (valid hz).1 (valid hz).2.1 dv with c | val | also
    · have one := (Finset.mem_filter.mp (fixed.symm.subset c)).2
      omega
    · subst z; exact missing ⟨hz,eq⟩
    · exact no5 z hz eq also
  obtain ⟨x,xlarge,only⟩ : ∃ x : ℕ, 109 ≤ x ∧
      ∀ z ∈ U, n.factorization z = 2 → 13 ∣ 1+z^2 → z = x := by
    by_cases active : ∃ z ∈ U, n.factorization z = 2 ∧ 13 ∣ 1+z^2
    · obtain ⟨x,xu,xe,xd⟩ := active
      exact ⟨x,big x xu xe xd,fun z hz eq dv => only_one_donor h.perfect
        (by decide : Nat.Prime 13) (by decide) thir (odd_mem hz).1 (odd_mem xu).1 (by rwa [eq]) (by rwa [xe])⟩
    · exact ⟨109,le_rfl,fun z hz eq dv => (active ⟨z,hz,eq,dv⟩).elim⟩
  have xout : x ∉ core := fun mem => (by omega : ¬x ≤ 13) ((show ∀ z ∈ core, z ≤ 13 by decide) x mem)
  have kept : (U.erase x).filter (fun z => n.factorization z = 1) = core := by
    apply Finset.Subset.antisymm ((Finset.filter_subset_filter _ (Finset.erase_subset x U)).trans fixed.subset)
    intro z hz
    obtain ⟨zu,one⟩ := Finset.mem_filter.mp (fixed.symm.subset hz)
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun eq => xout (eq ▸ hz),zu⟩,one⟩
  have block (z : ℕ) (hz : z ∈ U.erase x) (bad : 5 ∣ 1+z^2 ∨ 13 ∣ 1+z^2) (eq : n.factorization z = 2) : False := by
    obtain ⟨ne,zu⟩ := Finset.mem_erase.mp hz
    exact bad.elim (no5 z zu eq) (fun dv => ne (only z zu eq dv))
  let f := fun z => weight z (n.factorization z)
  have baseline : (∏ z ∈ U.erase x, f z) ≤ target := by
    have product := blocked_square_product h (Finset.erase_subset x U) kept block
    exact (le_mul_of_one_le_left (Finset.prod_nonneg fun z _ => weight_nonneg z _) (by norm_num)).trans product
  have extra : (∏ z ∈ U, f z) ≤ target * weight 109 2 := by
    by_cases xm : x ∈ U
    · have ne : n.factorization x ≠ 1 := fun eq => xout (fixed.subset (Finset.mem_filter.mpr ⟨xm,eq⟩))
      have pos := (valid xm).2.2
      have smaller : weight x 2 ≤ weight 109 2 := by
        unfold weight
        have xq : (109:ℚ) ≤ x := by exact_mod_cast xlarge
        exact add_le_add_right (inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) xq 2)) _
      have bx := (weight_decreases (valid xm).1.one_lt.le (by omega : 2 ≤ n.factorization x)).trans smaller
      calc
        _ = (∏ z ∈ U.erase x, f z) * f x := (Finset.prod_erase_mul U f xm).symm
        _ ≤ _ := mul_le_mul baseline bx (weight_nonneg x _) (by norm_num [target])
    · rw [Finset.erase_eq_of_notMem xm] at baseline
      exact baseline.trans (le_mul_of_one_le_right (by norm_num [target]) (one_le_weight _ _))
  have near : (4095/2048:ℚ) < weight 2 (n.factorization 2) * ∏ z ∈ U, f z :=
    (near_two_scaled h (by omega) (by decide : 0 < 2048) (by omega) (by decide : 4095+1=2*2048)).trans_le
      (binary_split n (remaining n p k r))
  have top := mul_le_mul (binary_weight a14) extra (Finset.prod_nonneg fun z _ => weight_nonneg z _) (weight_nonneg 2 14)
  exact (not_lt_of_ge (top.trans (by norm_num [weight,target]))) near

/-- The forced 31² component supplies 37. Its exponent is at least three
and cannot be 2 mod 4 because the binary component already supplies 5. -/
theorem thirty_seven_exponent {n p k r : ℕ} (h : SquareBranch n p k r) (hp : 8192 ≤ p)
    (few : (simpleOdd n (remaining n p k r)).card ≤ 4) (ha : padicValNat 2 n % 4 = 2) :
    37 ∈ (remaining n p k r).erase 2 ∧ 3 ≤ n.factorization 37 ∧ n.factorization 37 % 4 ≠ 2 := by
  obtain ⟨base,e31⟩ := thirty_one_square h hp few ha
  have m37 := force_prime h.perfect (odd_mem base).1 (by decide : Nat.Prime 37) (by decide)
    (by rw [e31]; decide)
  have ne : 37 ≠ r := by
    rintro rfl
    have high := term_ge (by omega : 1 ≤ p) k
    have low := Nat.le_of_dvd (by decide : 0 < 37^2+1) h.supplies
    omega
  have u : 37 ∈ odds n p k r := Finset.mem_erase.mpr ⟨by decide, Finset.mem_sdiff.mpr
    ⟨m37, by simpa only [Finset.mem_insert, not_or] using And.intro ne (not_on_chain (k := k) (by omega : 37 < p))⟩⟩
  have fixed := simple_support h (by omega) few
  have two := (binary_mem_and_floor h (by omega) Finset.Subset.rfl fixed).1
  have five := (Finset.mem_filter.mp (fixed.symm.subset (by decide : 5 ∈ core))).2
  rw [← Nat.factorization_def n Nat.prime_two] at ha
  have bin := binary_shift ha (by decide : 5 ∣ (2:ℕ)^2+1)
  have bad (res : n.factorization 37 % 4 = 2) : False :=
    (by decide : 37 ≠ 2) (only_one_donor h.perfect (by decide : Nat.Prime 5) (by decide) five m37 two
      ((by decide : 5 ∣ 37^2+1).trans (square_shift res)) bin)
  have twice : 2 ≤ n.factorization 37 := small_repeated h fixed (by omega) m37 (by decide) (by decide)
  have notTwo : n.factorization 37 ≠ 2 := fun eq => bad (eq ▸ (by decide : 2 % 4 = 2))
  exact ⟨u,Nat.succ_le_of_lt (lt_of_le_of_ne twice notTwo.symm),bad⟩

/-- Direct consequence in the variables of the H2 statement at j = 1.
The repeated prime at the exceptional exponent is distinct from the
specified square supplier r. -/
theorem h2_four_alternative {n p k r m : ℕ} {S : Finset ℕ}
    (hu : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n) (hr : r ∈ S)
    (ev : padicValNat 2 n % 2 = 0)
    (src : ∃ q : ℕ, ∀ z ∈ n.primeFactors, z % 3 = 2 → n.factorization z % 2 = 1 → z = q)
    (members : ∀ i ≤ k, 2^i*(p-1)+1 ∈ n.primeFactors)
    (div : 2^k*(p-1)+1 ∣ 1+r^2) (odd : Odd m) (er : n.factorization r = 2*m)
    (few : (simpleOdd n (remaining n p k r)).card ≤ 4) :
    p < 4096 ∨
      (simpleOdd n (remaining n p k r) = core ∧
       11 ∈ (remaining n p k r).erase 2 ∧ n.factorization 11 = 2 ∧
       61 ∈ (remaining n p k r).erase 2 ∧ 2 ≤ n.factorization 61 ∧
       (∃ z ∈ collisionBases, z ≠ r ∧ z ∈ S ∧
         (4 ∣ n.factorization z ∨ (z ∈ ({61,1861} : Finset ℕ) ∧ Odd (n.factorization z)))) ∧
       (HasOddElevenDonor n ∨ (n.factorization p = 1 ∧ p % 3 = 1 ∧ 121 ∣ p+1 ∧ k ≤ 8))) := by
  by_cases low : p < 4096
  · exact Or.inl low
  have high : 4096 ≤ p := by omega
  obtain ⟨rp,r2,rsq⟩ := (hS r).mp hr
  have h : SquareBranch n p k r :=
    ⟨hu,members,rp,r2,rsq,by simpa only [term, Nat.add_comm 1 (r^2)] using div,ev,src⟩
  obtain ⟨m11,e11⟩ := eleven_square h high few
  obtain ⟨m61,e61⟩ := sixty_one_repeated h high few
  refine Or.inr ⟨simple_support h high few,m11,e11,m61,e61,?_,eleven_supply_alternative h high few⟩
  obtain ⟨z,zc,zm,repeats,alt⟩ := exponent_alternative h high few
  have pr := Nat.prime_of_mem_primeFactors zm
  have z2 := (show ∀ i ∈ collisionBases, i ≠ 2 by decide) z zc
  have member := (hS z).mpr ⟨pr,z2,(pr.pow_dvd_iff_le_factorization hu.2.ne').mpr repeats⟩
  refine ⟨z,zc,?_,member,alt⟩
  rintro rfl
  obtain ⟨w,hw⟩ := odd
  rcases alt with d | ⟨_,y,hy⟩ <;> omega

end UnitaryPerfect.OutsideFour
