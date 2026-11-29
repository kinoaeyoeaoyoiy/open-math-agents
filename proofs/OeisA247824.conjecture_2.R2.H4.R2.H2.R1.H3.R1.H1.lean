import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R2_H2_R1_H3_R1
import Mathlib

/-! Prime ranks up to 9,041,343, including the whole range of easy A247824
queries. The certified packed table is from @Medrov's proof of
OeisA247824.conjecture_2.R1.H1.R1.H2.R1.H1, under Apache-2.0. -/
open Finset
namespace Astra247824
open Finset
def multiplesMask (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 2^p * multiplesMask p k + 1

theorem multiplesMask_fast {p : ℕ} (hp : 0 < p) (k : ℕ) :
    multiplesMask p k = (2^(p*k)-1)/(2^p-1) := by
  have gt : 1 < (2:ℕ)^p := Nat.one_lt_pow (by omega) (by decide)
  have d : 2^p-1+1 = (2:ℕ)^p := by omega
  have mul (n : ℕ) : multiplesMask p n * (2^p-1) + 1 = (2^p)^n := by
    induction n with
    | zero => simp [multiplesMask]
    | succ n ih =>
      rw [multiplesMask, pow_succ, ← ih]
      calc
        _ = 2^p * multiplesMask p n * (2^p-1) + ((2^p-1)+1) := by ring
        _ = _ := by rw [d]; ring
  have e : multiplesMask p k * (2^p-1) = 2^(p*k)-1 := by
    rw [pow_mul]; have := mul k; omega
  rw [← e, Nat.mul_div_cancel _ (by omega)]

theorem multiplesMask_spec {p : ℕ} (hp : 0 < p) (k i : ℕ) :
    (multiplesMask p k).testBit i = true ↔ ∃ j < k, i = p*j := by
  induction k generalizing i with
  | zero => simp [multiplesMask]
  | succ k ih =>
    have gt : 1 < (2:ℕ)^p := Nat.one_lt_pow (by omega) (by decide)
    rw [multiplesMask, Nat.testBit_two_pow_mul_add _ gt]
    by_cases low : i < p
    · simp only [low, if_true]
      have one : (1:ℕ).testBit i = true ↔ i = 0 := by
        cases i <;> simp [Nat.testBit_succ]
      rw [one]
      constructor
      · rintro rfl; exact ⟨0, by omega, (Nat.mul_zero p).symm⟩
      · rintro ⟨j, _, rfl⟩
        cases j with
        | zero => simp
        | succ j => rw [Nat.mul_succ] at low; omega
    · simp only [low, if_false, ih]
      constructor
      · rintro ⟨j,hj,he⟩
        refine ⟨j+1, by omega, ?_⟩
        rw [Nat.mul_succ]; omega
      · rintro ⟨j,hj,he⟩
        cases j with
        | zero => simp only [Nat.mul_zero] at he; omega
        | succ j =>
          refine ⟨j, by omega, ?_⟩
          rw [Nat.mul_succ] at he; omega

/- The bits of one segment divisible by `p`. The leading segment offset is reduced modulo `p`. -/
def packedDivisors (p lo width : ℕ) : ℕ :=
  ((2^(p*((lo%p+width)/p+1))-1)/(2^p-1)) >>> (lo%p)

theorem packedDivisors_spec {p lo width i : ℕ} (hp : 0 < p) (hi : i < width) :
    (packedDivisors p lo width).testBit i = true ↔ p ∣ lo+i := by
  unfold packedDivisors
  rw [Nat.testBit_shiftRight, ← multiplesMask_fast hp, multiplesMask_spec hp]
  have moved : p ∣ lo%p+i ↔ p ∣ lo+i := by
    have h : p ∣ p*(lo/p) := ⟨_,rfl⟩
    calc
      p ∣ lo%p+i ↔ p ∣ p*(lo/p)+(lo%p+i) := Nat.dvd_add_iff_right h
      _ ↔ p ∣ lo+i := by rw [← Nat.add_assoc, Nat.div_add_mod]
  rw [← moved]
  constructor
  · rintro ⟨j,_,he⟩; exact ⟨j,he⟩
  · rintro ⟨j,he⟩
    refine ⟨j, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hp).mpr ?_), he⟩
    rw [Nat.mul_comm, ← he]; omega

/- Clear the bits of all multiples of a prime simultaneously. -/
def clearDivisors (mask p lo width : ℕ) : ℕ :=
  mask ^^^ (mask &&& packedDivisors p lo width)

theorem clearDivisors_spec {mask p lo width i : ℕ} (hp : 0 < p) (hi : i < width) :
    (clearDivisors mask p lo width).testBit i = true ↔ mask.testBit i = true ∧ ¬ p ∣ lo+i := by
  have cutoff := packedDivisors_spec (lo:=lo) hp hi
  unfold clearDivisors
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases hm : mask.testBit i <;> cases hb : (packedDivisors p lo width).testBit i <;> simp_all

/- A block of `width` consecutive integers after all the indicated sieve stages. -/
def blockMask (lo width : ℕ) : List ℕ → ℕ
  | [] => 2^width-1
  | p::ps => clearDivisors (blockMask lo width ps) p lo width

theorem blockMask_spec {ps : List ℕ} {lo width i : ℕ} (hi : i < width)
    (positive : ∀ p ∈ ps, 0 < p) :
    (blockMask lo width ps).testBit i = true ↔ ∀ p ∈ ps, ¬ p ∣ lo+i := by
  induction ps with
  | nil => simp [blockMask, Nat.testBit_two_pow_sub_one, hi]
  | cons p ps ih =>
    rw [blockMask, clearDivisors_spec (positive p (by simp)) hi,
      ih (fun q hq => positive q (List.mem_cons_of_mem p hq))]
    simp only [List.forall_mem_cons, and_comm]

/- In each segment, counting set bits gives the exact number of survivors. -/

end Astra247824

namespace Astra247824.GlobalRank
open Astra247824 Finset

/- Trial divisors required to sieve all queried endpoints. -/
def seedPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem seed_literal : seedPrimes =
    (List.range 3008).filter (fun n => decide (2 ≤ n ∧ n.minFac = n)) := by decide +kernel

theorem mem_seed {p : ℕ} : p ∈ seedPrimes ↔ p < 3008 ∧ p.Prime := by
  rw [seed_literal]
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, Nat.prime_def_minFac]

private def bitsOfList : List ℕ → ℕ
  | [] => 0
  | p :: ps => 2^p ||| bitsOfList ps

private theorem bitsOfList_spec (ps : List ℕ) (i : ℕ) :
    (bitsOfList ps).testBit i = true ↔ i ∈ ps := by
  induction ps with
  | nil => simp [bitsOfList]
  | cons p ps ih =>
    simp only [bitsOfList, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, ih, List.mem_cons]
    rw [eq_comm (a:=p) (b:=i)]

private def lowWord : ℕ := 0x28000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac

private theorem low_eq : lowWord = bitsOfList seedPrimes := by decide +kernel

private theorem low_spec (i : ℕ) : lowWord.testBit i = true ↔ i < 3008 ∧ i.Prime := by
  rw [low_eq,bitsOfList_spec,mem_seed]

private theorem prime_above {n : ℕ} (high : 3008 ≤ n) (lim : n ≤ 9041343) :
    (∀ p ∈ seedPrimes, ¬ p ∣ n) ↔ n.Prime := by
  constructor
  · intro survive
    by_contra notprime
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) notprime
    have lt : n.minFac < 3008 := by
      by_contra! ge
      have big := Nat.pow_le_pow_left ge 2
      omega
    exact survive _ (mem_seed.mpr ⟨lt,hp⟩) (Nat.minFac_dvd n)
  · intro prime p mem divided
    obtain ⟨bound,hp⟩ := mem_seed.mp mem
    obtain h|h := prime.eq_one_or_self_of_dvd p divided
    · exact hp.ne_one h
    · omega

/- Sieve an entire 65,536-bit segment. Chunk zero restores primes in the seed list. -/
def computedChunk (c : ℕ) : ℕ :=
  let mask := blockMask (65536*c) 65536 seedPrimes
  if c=0 then ((mask >>> 3008) <<< 3008) ||| lowWord else mask

theorem computedChunk_spec {c i : ℕ} (hi : i < 65536) (lim : 65536*c+i ≤ 9041343) :
    (computedChunk c).testBit i = true ↔ (65536*c+i).Prime := by
  have positive (p : ℕ) (hp : p ∈ seedPrimes) : 0 < p := (mem_seed.mp hp).2.pos
  by_cases c0 : c=0
  · subst c
    simp only [computedChunk, if_true, Nat.mul_zero, Nat.zero_add, Nat.testBit_or,
      Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, low_spec] at *
    by_cases small : i < 3008
    · simp [small, Nat.not_le.mpr small]
    · have large : 3008 ≤ i := by omega
      have args : 3008+(i-3008)=i := by omega
      rw [args]
      simpa only [large, small, false_and, true_and, or_false] using
        (blockMask_spec (lo:=0) hi positive).trans (by simpa only [Nat.zero_add] using prime_above large lim)
  · simp only [computedChunk, if_neg c0]
    exact (blockMask_spec hi positive).trans (prime_above (by omega) lim)

def allFrom (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, first => f first
  | depth+1, first => allFrom f depth first && allFrom f depth (first + 2^depth)

theorem allFrom_at {f : ℕ → Bool} {depth first i : ℕ} (h : allFrom f depth first = true)
    (lo : first ≤ i) (hi : i < first+2^depth) : f i = true := by
  induction depth generalizing first with
  | zero =>
    have eq : i = first := by simp only [pow_zero] at hi; omega
    exact eq ▸ h
  | succ depth ih =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
    rw [pow_succ] at hi
    by_cases boundary : i < first+2^depth
    · exact ih left lo boundary
    · exact ih right (by omega) (by omega)


end Astra247824.GlobalRank

namespace Astra247824.GlobalRank
open Finset

set_option maxRecDepth 16384 in
private abbrev B : ℕ := 2^20

/- Pack n consecutive radix-2^20 digits, starting with the least significant. -/
set_option maxRecDepth 16384 in
def packDigits : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + B * packDigits n (fun i => f (i+1))

set_option maxRecDepth 16384 in
def lane (w i : ℕ) : ℕ := (w >>> (20*i)) % B

set_option maxRecDepth 16384 in
private theorem extract (n : ℕ) (f : ℕ → ℕ) (small : ∀ i<n, f i<B)
    (i : ℕ) (hi : i<n) : lane (packDigits n f) i = f i := by
  unfold lane
  rw [Nat.shiftRight_eq_div_pow, pow_mul]
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [packDigits, Nat.mod_eq_of_lt (small 0 (by omega))]
    | succ i =>
      rw [packDigits, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (small 0 (by omega)), Nat.zero_add]
      exact ih (fun k => f (k+1)) (fun k hk => small _ (by omega)) i (by omega)

set_option maxRecDepth 16384 in
private theorem pack_append (m n : ℕ) (f : ℕ → ℕ) :
    packDigits (m+n) f = packDigits m f + B^m * packDigits n (fun i => f (m+i)) := by
  induction m generalizing f with
  | zero => simp [packDigits]
  | succ m ih =>
    rw [Nat.succ_add, packDigits, packDigits, ih, pow_succ]
    simp only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    ring

/- Number of set bits strictly before position n. -/
set_option maxRecDepth 16384 in
def bitPrefix (w n : ℕ) : ℕ := Nat.count (fun i => w.testBit i = true) n

set_option maxRecDepth 16384 in
theorem packDigits_addLength (m n : ℕ) (f : ℕ → ℕ) :
    packDigits (m+n) f = packDigits m f + (2^20)^m * packDigits n (fun i => f (m+i)) :=
  pack_append m n f

set_option maxRecDepth 16384 in
theorem lane_packDigits (n : ℕ) (f : ℕ → ℕ) (small : ∀ i<n, f i<2^20)
    (i : ℕ) (hi : i<n) : lane (packDigits n f) i = f i := extract n f small i hi

set_option maxRecDepth 16384 in
theorem packDigits_congr (n : ℕ) (f g : ℕ → ℕ) (agree : ∀ i<n, f i = g i) :
    packDigits n f = packDigits n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [packDigits, packDigits, agree 0 (by omega),
      ih (fun i => f (i+1)) (fun i => g (i+1)) (fun i hi => agree _ (by omega))]


end Astra247824.GlobalRank

/- Exact packed prefix summation by a radix-2^20 multiplication. -/
namespace Astra247824.GlobalRank
open Finset
private abbrev radix : ℕ := 1048576

def repunit (n : ℕ) := packDigits n (fun _ => 1)

private theorem repunit_first (n : ℕ) : repunit (n+1) = 1 + radix*repunit n := rfl

private theorem repunit_last (n : ℕ) : repunit (n+1) = repunit n + radix^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    calc repunit (n+1+1) = 1+radix*(repunit n+radix^n) := by rw [repunit_first (n+1), ih]
         _ = repunit (n+1)+radix^(n+1) := by rw [repunit_first, pow_succ]; ring

private theorem append_mod (t k m : ℕ) (ht : t < radix) (hm : 0 < m) :
    (t+radix*k) % (radix*m) = t+radix*(k%m) := by
  have decomp := Nat.mod_add_div k m
  have small := Nat.mod_lt k hm
  have lt : t+radix*(k%m) < radix*m := calc
    t+radix*(k%m) < radix+radix*(k%m) := Nat.add_lt_add_right ht _
    _ = radix*(k%m+1) := by ring
    _ ≤ radix*m := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt small)
  calc (t+radix*k) % (radix*m) = ((t+radix*(k%m)) + (radix*m)*(k/m)) % (radix*m) := by
        congr 1
        calc t+radix*k = t+radix*((k%m) + m*(k/m)) := by rw [decomp]
             _ = _ := by ring
       _ = t+radix*(k%m) := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]

private theorem packed_step (v marks n : ℕ) (hv : v<radix) :
    ((v+radix*marks)*repunit (n+1)) % radix^(n+1) =
      v + radix*(((v+marks)*repunit n) % radix^n) := by
  have expr : (v+radix*marks)*repunit (n+1) =
      (v+radix*((v+marks)*repunit n)) + radix^(n+1)*marks := by
    calc (v+radix*marks)*repunit (n+1) =
          v*(1+radix*repunit n) + radix*marks*(repunit n+radix^n) := by
          rw [← repunit_first, ← repunit_last, Nat.add_mul]
         _ = _ := by rw [pow_succ]; ring
  rw [expr, Nat.add_mul_mod_self_left, pow_succ', append_mod _ _ _ hv (by positivity)]

private theorem sum_first (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range (n+1), f i = f 0 + ∑ i ∈ range n, f (i+1) := by
  rw [sum_range_succ', Nat.add_comm]

/- When every desired rank is less than the radix, one multiplication
produces all prefix ranks. The radix bounds exclude carries between lanes. -/
theorem pack_prefix (base n : ℕ) (f : ℕ → ℕ)
    (small : ∀ i<n, base + ∑ j ∈ range (i+1), f j < radix) :
    packDigits n (fun i => base+∑ j ∈ range (i+1), f j) =
      ((base+packDigits n f)*repunit n) % radix^n := by
  induction n generalizing base f with
  | zero => simp [packDigits, repunit]
  | succ n ih =>
    let v := base+f 0
    let g := fun j => f (j+1)
    have sh (i : ℕ) : v+∑ j ∈ range (i+1), g j = base+∑ j ∈ range ((i+1)+1), f j := by
      rw [sum_first f (i+1)]
      dsimp [v,g]
      omega
    have h := ih v g (fun i hi => (sh i) ▸ small (i+1) (by omega))
    have hv : v<radix := by simpa [v] using small 0 (by omega)
    have spin : (fun i => base+∑ j ∈ range ((i+1)+1), f j) =
        (fun i => v+∑ j ∈ range (i+1), g j) := funext (fun i => (sh i).symm)
    rw [packDigits, packDigits, spin, h]
    simp only [zero_add, sum_range_one]
    change v + radix*_ = ((base+(f 0+radix*packDigits n g))*repunit (n+1)) % radix^(n+1)
    rw [← Nat.add_assoc]
    exact (packed_step v (packDigits n g) n hv).symm

end Astra247824.GlobalRank

/- Build all inclusive prime ranks of a page by a single packed prefix sum. -/
namespace Astra247824.GlobalRank
open Finset

set_option maxRecDepth 16384 in
def pairMark (w i : ℕ) : ℕ :=
  (if w.testBit (2*i) then 1 else 0) + (if w.testBit (2*i+1) then 1 else 0)

set_option maxRecDepth 16384 in
private theorem marks_before (w n : ℕ) :
    ∑ i ∈ range n, pairMark w i = bitPrefix w (2*n) := by
  induction n with
  | zero => simp [bitPrefix]
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.mul_succ]
    simp only [bitPrefix, pairMark, Nat.count_succ]
    omega

set_option maxRecDepth 16384 in
private def markByte (w : ℕ) : ℕ := (0x2000020000200002000020000200002000010000200002000020000100002000020000200000000020000200001000020000200002000010000100002000020000100001000020000200001000000000200002000010000200002000020000100001000020000200001000010000200002000010000000002000020000000002000020000200000000010000200002000000000100002000020000000000000020000100002000020000200001000020000100002000010000200001000020000100002000000000200001000010000200002000010000100001000020000100001000010000200001000010000000002000010000100002000020000100001000010000200001000010000100002000010000100000000020000100000000020000200001000000000100002000010000000001000020000100000000000000200001000020000200002000010000200001000020000100002000010000200001000020000000002000010000100002000020000100001000010000200001000010000100002000010000100000000020000100001000020000200001000010000100002000010000100001000020000100001000000000200001000000000200002000010000000001000020000100000000010000200001000000000000002000000000200002000020000000002000010000200000000020000100002000000000200000000020000000001000020000200000000010000100002000000000100001000020000000001000000000200000000010000200002000000000100001000020000000001000010000200000000010000000002000000000000002000020000000000000010000200000000000000100002000000000000000000010000200002000020000100002000020000100001000020000200001000010000200002000000000100002000010000200001000020000100001000010000200001000010000100002000010000000001000020000100002000010000200001000010000100002000010000100001000020000100000000010000200000000020000100002000000000100001000020000000001000010000200000000000000100001000020000200001000010000200001000010000100002000010000100001000020000000001000010000100002000010000100001000010000100001000010000100001000010000100000000010000100001000020000100001000010000100001000010000100001000010000100001000000000100001000000000200001000010000000001000010000100000000010000100001000000000000001000010000200002000010000100002000010000100001000020000100001000010000200000000010000100001000020000100001000010000100001000010000100001000010000100001000000000100001000010000200001000010000100001000010000100001000010000100001000010000000001000010000000002000010000100000000010000100001000000000100001000010000000000000010000000002000020000100000000020000100001000000000200001000010000000002000000000100000000010000200001000000000100001000010000000001000010000100000000010000000001000000000100002000010000000001000010000100000000010000100001000000000100000000010000000000000020000100000000000000100001000000000000001000010000000000000000000100002000020000200001000020000200001000010000200002000010000100002000020000000001000020000100002000010000200001000010000100002000010000100001000020000100000000010000200001000020000100002000010000100001000020000100001000010000200001000000000100002000000000200001000020000000001000010000200000000010000100002000000000000001000010000200002000010000100002000010000100001000020000100001000010000200000000010000100001000020000100001000010000100001000010000100001000010000100001000000000100001000010000200001000010000100001000010000100001000010000100001000010000000001000010000000002000010000100000000010000100001000000000100001000010000000000000010000100002000020000100001000020000100001000010000200001000010000100002000000000100001000010000200001000010000100001000010000100001000010000100001000010000000001000010000100002000010000100001000010000100001000010000100001000010000100000000010000100000000020000100001000000000100001000010000000001000010000100000000000000100000000020000200001000000000200001000010000000002000010000100000000020000000001000000000100002000010000000001000010000100000000010000100001000000000100000000010000000001000020000100000000010000100001000000000100001000010000000001000000000100000000000000200001000000000000001000010000000000000010000100000000000000000000000020000200002000000000200002000010000000002000020000100000000020000200000000000000200001000020000000002000010000100000000020000100001000000000200001000000000000002000010000200000000020000100001000000000200001000010000000002000010000000000000020000000002000000000200000000010000000002000000000100000000020000000000000000000100002000020000000001000020000100000000010000200001000000000100002000000000000001000010000200000000010000100001000000000100001000010000000001000010000000000000010000100002000000000100001000010000000001000010000100000000010000100000000000000100000000020000000001000000000100000000010000000001000000000100000000000000000001000020000200000000010000200001000000000100002000010000000001000020000000000000010000100002000000000100001000010000000001000010000100000000010000100000000000000100001000020000000001000010000100000000010000100001000000000100001000000000000001000000000200000000010000000001000000000100000000010000000001000000000000000000000000200002000000000000002000010000000000000020000100000000000000200000000000000000001000020000000000000010000100000000000000100001000000000000001000000000000000000010000200000000000000100001000000000000001000010000000000000010000000000000000000000002000000000000000000010000000000000000000100000000000000000000 >>> (80*(w%256))) % (2^80)

set_option maxRecDepth 16384 in
private theorem allByteMarks : ∀ v : Fin 256, markByte v.val = packDigits 4 (pairMark v.val) := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem markByte_spec (w : ℕ) : markByte w = packDigits 4 (pairMark w) := by
  have h := allByteMarks ⟨w%256, Nat.mod_lt _ (by decide)⟩
  change markByte (w%256) = packDigits 4 (pairMark (w%256)) at h
  rw [show markByte (w%256) = markByte w by simp [markByte]] at h
  rw [h]
  apply packDigits_congr
  intro i hi
  unfold pairMark
  rw [show 256=2^8 by decide, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  have low : 2*i<8 := by omega
  have high : 2*i+1<8 := by omega
  simp [low,high]

/- Expand each pair of bits into one radix-2^20 digit. -/
set_option maxRecDepth 16384 in
def spreadMarks (w : ℕ) : ℕ → ℕ
  | 0 => markByte w
  | k+1 => let half := 4*2^k
           spreadMarks w k + (spreadMarks (w >>> (2*half)) k <<< (20*half))

set_option maxRecDepth 16384 in
private theorem marks_shift (w h j : ℕ) : pairMark (w >>> (2*h)) j = pairMark w (h+j) := by
  simp only [pairMark, Nat.testBit_shiftRight, Nat.mul_add, Nat.add_assoc]

set_option maxRecDepth 16384 in
theorem spreadMarks_spec (w k : ℕ) :
    spreadMarks w k = packDigits (4*2^k) (pairMark w) := by
  induction k generalizing w with
  | zero => exact markByte_spec w
  | succ k ih =>
    let h := 4*2^k
    have shape : 4*2^(k+1) = h+h := by dsimp [h]; rw [pow_succ]; omega
    rw [spreadMarks, shape, packDigits_addLength, ih, ih]
    change packDigits h (pairMark w) + (packDigits h (pairMark (w >>> (2*h))) <<< (20*h)) = _
    have move : pairMark (w >>> (2*h)) = (fun i => pairMark w (h+i)) :=
      funext (marks_shift w h)
    rw [move, Nat.shiftLeft_eq, pow_mul]
    exact congrArg (packDigits h (pairMark w) + ·) (Nat.mul_comm _ _)

/- Compute a full page of inclusive odd-position ranks. -/
set_option maxRecDepth 16384 in
def makePage (base w k : ℕ) : ℕ :=
  let n := 4*2^k
  let ones := ((1 <<< (20*n))-1)/1048575
  ((base + spreadMarks w k)*ones) % (1 <<< (20*n))

set_option maxRecDepth 16384 in
private theorem repunit_geo (n : ℕ) : repunit n * 1048575 + 1 = 1048576^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h : repunit (n+1) = 1 + 1048576*repunit n := rfl
    rw [h, pow_succ]
    calc (1+1048576*repunit n)*1048575+1 = (repunit n*1048575+1)*1048576 := by ring
         _ = _ := by rw [ih]

set_option maxRecDepth 16384 in
private theorem repunit_div (n : ℕ) : repunit n = ((1 <<< (20*n))-1)/1048575 := by
  have geo := repunit_geo n
  have pow : (1 <<< (20*n) : ℕ) = 1048576^n := by rw [Nat.shiftLeft_eq, Nat.one_mul, pow_mul]; rfl
  rw [pow, show 1048576^n-1=repunit n*1048575 by omega, Nat.mul_div_cancel _ (by decide)]

set_option maxRecDepth 16384 in
theorem makePage_spec (base w k : ℕ) (room : base+2*(4*2^k) < 1048576) :
    makePage base w k = packDigits (4*2^k) (fun i => base+bitPrefix w (2*(i+1))) := by
  let n := 4*2^k
  have small : ∀ i<n, base + ∑ j ∈ range (i+1), pairMark w j < 1048576 := by
    intro i hi
    rw [marks_before]
    have count := Nat.count_le (p := fun j => w.testBit j=true) (n:=2*(i+1))
    change base + Nat.count (fun j => w.testBit j=true) (2*(i+1)) < 1048576
    dsimp [n] at hi
    omega
  have conv := pack_prefix base n (pairMark w) small
  simp only [marks_before] at conv
  rw [conv, makePage, ← repunit_div, spreadMarks_spec, Nat.shiftLeft_eq, Nat.one_mul, pow_mul]
  rfl

end Astra247824.GlobalRank

/- Procedural prime masks with one closed kernel-certified numeral per segment. -/
namespace Astra247824.Compact
open Astra247824 Astra247824.GlobalRank
private def shiftedDiv (p lo width : ℕ) : ℕ :=
  (((1 <<< (p*((lo%p+width)/p+1)))-1)/((1 <<< p)-1)) >>> (lo%p)

private def shiftedMask (lo width : ℕ) : List ℕ → ℕ
  | [] => (1 <<< width)-1
  | p::ps => let mask := shiftedMask lo width ps
             mask ^^^ (mask &&& shiftedDiv p lo width)

private theorem shifted_eq (lo width : ℕ) (ps : List ℕ) :
    shiftedMask lo width ps = blockMask lo width ps := by
  induction ps with
  | nil => simp [shiftedMask, blockMask, Nat.shiftLeft_eq]
  | cons p ps ih => simp only [shiftedMask,blockMask,clearDivisors,ih,shiftedDiv,packedDivisors,
      Nat.shiftLeft_eq, Nat.one_mul]


def normChunk (c : ℕ) : ℕ :=
  let bits := shiftedMask (65536*c) 65536 seedPrimes
  if c=0 then ((bits >>> 3008) <<< 3008) ||| 0x28000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac else bits

private theorem normChunk_eq (c : ℕ) : normChunk c = computedChunk c := by
  simp only [normChunk, computedChunk, shifted_eq] <;> rfl

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm0 : {w : ℕ // normChunk 0 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm1 : {w : ℕ // normChunk 1 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm2 : {w : ℕ // normChunk 2 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm3 : {w : ℕ // normChunk 3 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm4 : {w : ℕ // normChunk 4 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm5 : {w : ℕ // normChunk 5 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm6 : {w : ℕ // normChunk 6 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm7 : {w : ℕ // normChunk 7 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm8 : {w : ℕ // normChunk 8 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm9 : {w : ℕ // normChunk 9 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm10 : {w : ℕ // normChunk 10 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm11 : {w : ℕ // normChunk 11 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm12 : {w : ℕ // normChunk 12 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm13 : {w : ℕ // normChunk 13 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm14 : {w : ℕ // normChunk 14 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm15 : {w : ℕ // normChunk 15 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm16 : {w : ℕ // normChunk 16 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm17 : {w : ℕ // normChunk 17 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm18 : {w : ℕ // normChunk 18 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm19 : {w : ℕ // normChunk 19 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm20 : {w : ℕ // normChunk 20 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm21 : {w : ℕ // normChunk 21 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm22 : {w : ℕ // normChunk 22 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm23 : {w : ℕ // normChunk 23 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm24 : {w : ℕ // normChunk 24 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm25 : {w : ℕ // normChunk 25 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm26 : {w : ℕ // normChunk 26 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm27 : {w : ℕ // normChunk 27 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm28 : {w : ℕ // normChunk 28 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm29 : {w : ℕ // normChunk 29 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm30 : {w : ℕ // normChunk 30 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm31 : {w : ℕ // normChunk 31 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm32 : {w : ℕ // normChunk 32 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm33 : {w : ℕ // normChunk 33 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm34 : {w : ℕ // normChunk 34 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm35 : {w : ℕ // normChunk 35 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm36 : {w : ℕ // normChunk 36 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm37 : {w : ℕ // normChunk 37 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm38 : {w : ℕ // normChunk 38 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm39 : {w : ℕ // normChunk 39 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm40 : {w : ℕ // normChunk 40 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm41 : {w : ℕ // normChunk 41 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm42 : {w : ℕ // normChunk 42 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm43 : {w : ℕ // normChunk 43 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm44 : {w : ℕ // normChunk 44 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm45 : {w : ℕ // normChunk 45 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm46 : {w : ℕ // normChunk 46 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm47 : {w : ℕ // normChunk 47 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm48 : {w : ℕ // normChunk 48 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm49 : {w : ℕ // normChunk 49 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm50 : {w : ℕ // normChunk 50 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm51 : {w : ℕ // normChunk 51 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm52 : {w : ℕ // normChunk 52 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm53 : {w : ℕ // normChunk 53 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm54 : {w : ℕ // normChunk 54 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm55 : {w : ℕ // normChunk 55 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm56 : {w : ℕ // normChunk 56 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm57 : {w : ℕ // normChunk 57 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm58 : {w : ℕ // normChunk 58 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm59 : {w : ℕ // normChunk 59 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm60 : {w : ℕ // normChunk 60 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm61 : {w : ℕ // normChunk 61 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm62 : {w : ℕ // normChunk 62 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm63 : {w : ℕ // normChunk 63 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm64 : {w : ℕ // normChunk 64 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm65 : {w : ℕ // normChunk 65 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm66 : {w : ℕ // normChunk 66 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm67 : {w : ℕ // normChunk 67 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm68 : {w : ℕ // normChunk 68 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm69 : {w : ℕ // normChunk 69 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm70 : {w : ℕ // normChunk 70 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm71 : {w : ℕ // normChunk 71 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm72 : {w : ℕ // normChunk 72 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm73 : {w : ℕ // normChunk 73 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm74 : {w : ℕ // normChunk 74 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm75 : {w : ℕ // normChunk 75 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm76 : {w : ℕ // normChunk 76 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm77 : {w : ℕ // normChunk 77 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm78 : {w : ℕ // normChunk 78 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm79 : {w : ℕ // normChunk 79 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm80 : {w : ℕ // normChunk 80 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm81 : {w : ℕ // normChunk 81 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm82 : {w : ℕ // normChunk 82 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm83 : {w : ℕ // normChunk 83 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm84 : {w : ℕ // normChunk 84 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm85 : {w : ℕ // normChunk 85 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm86 : {w : ℕ // normChunk 86 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm87 : {w : ℕ // normChunk 87 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm88 : {w : ℕ // normChunk 88 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm89 : {w : ℕ // normChunk 89 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm90 : {w : ℕ // normChunk 90 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm91 : {w : ℕ // normChunk 91 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm92 : {w : ℕ // normChunk 92 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm93 : {w : ℕ // normChunk 93 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm94 : {w : ℕ // normChunk 94 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm95 : {w : ℕ // normChunk 95 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm96 : {w : ℕ // normChunk 96 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm97 : {w : ℕ // normChunk 97 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm98 : {w : ℕ // normChunk 98 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm99 : {w : ℕ // normChunk 99 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm100 : {w : ℕ // normChunk 100 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm101 : {w : ℕ // normChunk 101 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm102 : {w : ℕ // normChunk 102 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm103 : {w : ℕ // normChunk 103 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm104 : {w : ℕ // normChunk 104 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm105 : {w : ℕ // normChunk 105 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm106 : {w : ℕ // normChunk 106 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm107 : {w : ℕ // normChunk 107 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm108 : {w : ℕ // normChunk 108 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm109 : {w : ℕ // normChunk 109 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm110 : {w : ℕ // normChunk 110 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm111 : {w : ℕ // normChunk 111 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm112 : {w : ℕ // normChunk 112 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm113 : {w : ℕ // normChunk 113 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm114 : {w : ℕ // normChunk 114 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm115 : {w : ℕ // normChunk 115 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm116 : {w : ℕ // normChunk 116 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm117 : {w : ℕ // normChunk 117 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm118 : {w : ℕ // normChunk 118 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm119 : {w : ℕ // normChunk 119 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm120 : {w : ℕ // normChunk 120 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm121 : {w : ℕ // normChunk 121 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm122 : {w : ℕ // normChunk 122 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm123 : {w : ℕ // normChunk 123 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm124 : {w : ℕ // normChunk 124 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm125 : {w : ℕ // normChunk 125 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm126 : {w : ℕ // normChunk 126 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm127 : {w : ℕ // normChunk 127 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm128 : {w : ℕ // normChunk 128 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm129 : {w : ℕ // normChunk 129 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm130 : {w : ℕ // normChunk 130 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm131 : {w : ℕ // normChunk 131 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm132 : {w : ℕ // normChunk 132 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm133 : {w : ℕ // normChunk 133 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm134 : {w : ℕ // normChunk 134 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm135 : {w : ℕ // normChunk 135 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm136 : {w : ℕ // normChunk 136 = w} := ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
private def cm137 : {w : ℕ // normChunk 137 = w} := ⟨_, by conv => lhs; whnf⟩

def primeChunk (a : ℕ) : ℕ :=
  (if a < 69 then (if a < 34 then (if a < 17 then (if a < 8 then (if a < 4 then (if a < 2 then (if a < 1 then cm0.val else cm1.val) else (if a < 3 then cm2.val else cm3.val)) else (if a < 6 then (if a < 5 then cm4.val else cm5.val) else (if a < 7 then cm6.val else cm7.val))) else (if a < 12 then (if a < 10 then (if a < 9 then cm8.val else cm9.val) else (if a < 11 then cm10.val else cm11.val)) else (if a < 14 then (if a < 13 then cm12.val else cm13.val) else (if a < 15 then cm14.val else (if a < 16 then cm15.val else cm16.val))))) else (if a < 25 then (if a < 21 then (if a < 19 then (if a < 18 then cm17.val else cm18.val) else (if a < 20 then cm19.val else cm20.val)) else (if a < 23 then (if a < 22 then cm21.val else cm22.val) else (if a < 24 then cm23.val else cm24.val))) else (if a < 29 then (if a < 27 then (if a < 26 then cm25.val else cm26.val) else (if a < 28 then cm27.val else cm28.val)) else (if a < 31 then (if a < 30 then cm29.val else cm30.val) else (if a < 32 then cm31.val else (if a < 33 then cm32.val else cm33.val)))))) else (if a < 51 then (if a < 42 then (if a < 38 then (if a < 36 then (if a < 35 then cm34.val else cm35.val) else (if a < 37 then cm36.val else cm37.val)) else (if a < 40 then (if a < 39 then cm38.val else cm39.val) else (if a < 41 then cm40.val else cm41.val))) else (if a < 46 then (if a < 44 then (if a < 43 then cm42.val else cm43.val) else (if a < 45 then cm44.val else cm45.val)) else (if a < 48 then (if a < 47 then cm46.val else cm47.val) else (if a < 49 then cm48.val else (if a < 50 then cm49.val else cm50.val))))) else (if a < 60 then (if a < 55 then (if a < 53 then (if a < 52 then cm51.val else cm52.val) else (if a < 54 then cm53.val else cm54.val)) else (if a < 57 then (if a < 56 then cm55.val else cm56.val) else (if a < 58 then cm57.val else (if a < 59 then cm58.val else cm59.val)))) else (if a < 64 then (if a < 62 then (if a < 61 then cm60.val else cm61.val) else (if a < 63 then cm62.val else cm63.val)) else (if a < 66 then (if a < 65 then cm64.val else cm65.val) else (if a < 67 then cm66.val else (if a < 68 then cm67.val else cm68.val))))))) else (if a < 103 then (if a < 86 then (if a < 77 then (if a < 73 then (if a < 71 then (if a < 70 then cm69.val else cm70.val) else (if a < 72 then cm71.val else cm72.val)) else (if a < 75 then (if a < 74 then cm73.val else cm74.val) else (if a < 76 then cm75.val else cm76.val))) else (if a < 81 then (if a < 79 then (if a < 78 then cm77.val else cm78.val) else (if a < 80 then cm79.val else cm80.val)) else (if a < 83 then (if a < 82 then cm81.val else cm82.val) else (if a < 84 then cm83.val else (if a < 85 then cm84.val else cm85.val))))) else (if a < 94 then (if a < 90 then (if a < 88 then (if a < 87 then cm86.val else cm87.val) else (if a < 89 then cm88.val else cm89.val)) else (if a < 92 then (if a < 91 then cm90.val else cm91.val) else (if a < 93 then cm92.val else cm93.val))) else (if a < 98 then (if a < 96 then (if a < 95 then cm94.val else cm95.val) else (if a < 97 then cm96.val else cm97.val)) else (if a < 100 then (if a < 99 then cm98.val else cm99.val) else (if a < 101 then cm100.val else (if a < 102 then cm101.val else cm102.val)))))) else (if a < 120 then (if a < 111 then (if a < 107 then (if a < 105 then (if a < 104 then cm103.val else cm104.val) else (if a < 106 then cm105.val else cm106.val)) else (if a < 109 then (if a < 108 then cm107.val else cm108.val) else (if a < 110 then cm109.val else cm110.val))) else (if a < 115 then (if a < 113 then (if a < 112 then cm111.val else cm112.val) else (if a < 114 then cm113.val else cm114.val)) else (if a < 117 then (if a < 116 then cm115.val else cm116.val) else (if a < 118 then cm117.val else (if a < 119 then cm118.val else cm119.val))))) else (if a < 129 then (if a < 124 then (if a < 122 then (if a < 121 then cm120.val else cm121.val) else (if a < 123 then cm122.val else cm123.val)) else (if a < 126 then (if a < 125 then cm124.val else cm125.val) else (if a < 127 then cm126.val else (if a < 128 then cm127.val else cm128.val)))) else (if a < 133 then (if a < 131 then (if a < 130 then cm129.val else cm130.val) else (if a < 132 then cm131.val else cm132.val)) else (if a < 135 then (if a < 134 then cm133.val else cm134.val) else (if a < 136 then cm135.val else (if a < 137 then cm136.val else cm137.val))))))))

private theorem selected (a : Fin 138) : primeChunk a.val = normChunk a.val := by
  fin_cases a
  · exact cm0.property.symm
  · exact cm1.property.symm
  · exact cm2.property.symm
  · exact cm3.property.symm
  · exact cm4.property.symm
  · exact cm5.property.symm
  · exact cm6.property.symm
  · exact cm7.property.symm
  · exact cm8.property.symm
  · exact cm9.property.symm
  · exact cm10.property.symm
  · exact cm11.property.symm
  · exact cm12.property.symm
  · exact cm13.property.symm
  · exact cm14.property.symm
  · exact cm15.property.symm
  · exact cm16.property.symm
  · exact cm17.property.symm
  · exact cm18.property.symm
  · exact cm19.property.symm
  · exact cm20.property.symm
  · exact cm21.property.symm
  · exact cm22.property.symm
  · exact cm23.property.symm
  · exact cm24.property.symm
  · exact cm25.property.symm
  · exact cm26.property.symm
  · exact cm27.property.symm
  · exact cm28.property.symm
  · exact cm29.property.symm
  · exact cm30.property.symm
  · exact cm31.property.symm
  · exact cm32.property.symm
  · exact cm33.property.symm
  · exact cm34.property.symm
  · exact cm35.property.symm
  · exact cm36.property.symm
  · exact cm37.property.symm
  · exact cm38.property.symm
  · exact cm39.property.symm
  · exact cm40.property.symm
  · exact cm41.property.symm
  · exact cm42.property.symm
  · exact cm43.property.symm
  · exact cm44.property.symm
  · exact cm45.property.symm
  · exact cm46.property.symm
  · exact cm47.property.symm
  · exact cm48.property.symm
  · exact cm49.property.symm
  · exact cm50.property.symm
  · exact cm51.property.symm
  · exact cm52.property.symm
  · exact cm53.property.symm
  · exact cm54.property.symm
  · exact cm55.property.symm
  · exact cm56.property.symm
  · exact cm57.property.symm
  · exact cm58.property.symm
  · exact cm59.property.symm
  · exact cm60.property.symm
  · exact cm61.property.symm
  · exact cm62.property.symm
  · exact cm63.property.symm
  · exact cm64.property.symm
  · exact cm65.property.symm
  · exact cm66.property.symm
  · exact cm67.property.symm
  · exact cm68.property.symm
  · exact cm69.property.symm
  · exact cm70.property.symm
  · exact cm71.property.symm
  · exact cm72.property.symm
  · exact cm73.property.symm
  · exact cm74.property.symm
  · exact cm75.property.symm
  · exact cm76.property.symm
  · exact cm77.property.symm
  · exact cm78.property.symm
  · exact cm79.property.symm
  · exact cm80.property.symm
  · exact cm81.property.symm
  · exact cm82.property.symm
  · exact cm83.property.symm
  · exact cm84.property.symm
  · exact cm85.property.symm
  · exact cm86.property.symm
  · exact cm87.property.symm
  · exact cm88.property.symm
  · exact cm89.property.symm
  · exact cm90.property.symm
  · exact cm91.property.symm
  · exact cm92.property.symm
  · exact cm93.property.symm
  · exact cm94.property.symm
  · exact cm95.property.symm
  · exact cm96.property.symm
  · exact cm97.property.symm
  · exact cm98.property.symm
  · exact cm99.property.symm
  · exact cm100.property.symm
  · exact cm101.property.symm
  · exact cm102.property.symm
  · exact cm103.property.symm
  · exact cm104.property.symm
  · exact cm105.property.symm
  · exact cm106.property.symm
  · exact cm107.property.symm
  · exact cm108.property.symm
  · exact cm109.property.symm
  · exact cm110.property.symm
  · exact cm111.property.symm
  · exact cm112.property.symm
  · exact cm113.property.symm
  · exact cm114.property.symm
  · exact cm115.property.symm
  · exact cm116.property.symm
  · exact cm117.property.symm
  · exact cm118.property.symm
  · exact cm119.property.symm
  · exact cm120.property.symm
  · exact cm121.property.symm
  · exact cm122.property.symm
  · exact cm123.property.symm
  · exact cm124.property.symm
  · exact cm125.property.symm
  · exact cm126.property.symm
  · exact cm127.property.symm
  · exact cm128.property.symm
  · exact cm129.property.symm
  · exact cm130.property.symm
  · exact cm131.property.symm
  · exact cm132.property.symm
  · exact cm133.property.symm
  · exact cm134.property.symm
  · exact cm135.property.symm
  · exact cm136.property.symm
  · exact cm137.property.symm

theorem primeChunk_bit (a i : ℕ) (ha : a<138) (hi : i<65536) (lim : 65536*a+i≤9041343) :
    (primeChunk a).testBit i=true ↔ (65536*a+i).Prime := by
  rw [selected ⟨a,ha⟩, normChunk_eq]
  exact computedChunk_spec hi lim

def pageMask (a : ℕ) := primeChunk (a/4) >>> (16384*(a%4))

theorem pageMask_bit (a i : ℕ) (hi : i<16384) (lim : 16384*a+i≤9041343) :
    (pageMask a).testBit i=true ↔ (16384*a+i).Prime := by
  rw [pageMask, Nat.testBit_shiftRight]
  have loc : 65536*(a/4)+(16384*(a%4)+i) = 16384*a+i := by omega
  rw [primeChunk_bit _ _ (by omega) (by omega) (loc ▸ lim), loc]

end Astra247824.Compact

/- A nine-stage bit distribution builds 512 packed ranks at a time. -/
namespace Astra247824.EasyReplay
open Astra247824.GlobalRank

private def stage (a b w : ℕ) := (w ||| (w <<< a)) &&& b

private def mask256 : {w : ℕ // ((((1 <<< 10240)-1)/((1 <<< 10240)-1)) * ((1 <<< 512)-1) * (1+(1 <<< 5120)) : ℕ) = w} := ⟨_, by conv => lhs; whnf⟩

private def mask128 : {w : ℕ // ((((1 <<< 10240)-1)/((1 <<< 5120)-1)) * ((1 <<< 256)-1) * (1+(1 <<< 2560)) : ℕ) = w} := ⟨_, by conv => lhs; whnf⟩

private def mask64 : {w : ℕ // ((((1 <<< 10240)-1)/((1 <<< 2560)-1)) * ((1 <<< 128)-1) * (1+(1 <<< 1280)) : ℕ) = w} := ⟨_, by conv => lhs; whnf⟩

private def mask32 : {w : ℕ // ((((1 <<< 10240)-1)/((1 <<< 1280)-1)) * ((1 <<< 64)-1) * (1+(1 <<< 640)) : ℕ) = w} := ⟨_, by conv => lhs; whnf⟩

private def mask16 : {w : ℕ // ((((1 <<< 10240)-1)/((1 <<< 640)-1)) * ((1 <<< 32)-1) * (1+(1 <<< 320)) : ℕ) = w} := ⟨_, by conv => lhs; whnf⟩

private def mask8 : {w : ℕ // ((((1 <<< 10240)-1)/((1 <<< 320)-1)) * ((1 <<< 16)-1) * (1+(1 <<< 160)) : ℕ) = w} := ⟨_, by conv => lhs; whnf⟩

private def mask4 : {w : ℕ // ((((1 <<< 10240)-1)/((1 <<< 160)-1)) * ((1 <<< 8)-1) * (1+(1 <<< 80)) : ℕ) = w} := ⟨_, by conv => lhs; whnf⟩

private def mask2 : {w : ℕ // ((((1 <<< 10240)-1)/((1 <<< 80)-1)) * ((1 <<< 4)-1) * (1+(1 <<< 40)) : ℕ) = w} := ⟨_, by conv => lhs; whnf⟩

private def mask1 : {w : ℕ // ((((1 <<< 10240)-1)/((1 <<< 40)-1)) * ((1 <<< 2)-1) * (1+(1 <<< 20)) : ℕ) = w} := ⟨_, by conv => lhs; whnf⟩

private def passes : List (ℕ × ℕ) := [(4608, mask256.val), (2304, mask128.val), (1152, mask64.val), (576, mask32.val), (288, mask16.val), (144, mask8.val), (72, mask4.val), (36, mask2.val), (18, mask1.val)]

private def run : List (ℕ × ℕ) → ℕ → ℕ
  | [], w => w
  | (a,b)::xs, w => run xs (stage a b w)

private def distribute (w : ℕ) := run passes ((w % 2^1024) &&& 0x5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555)

private theorem stage_or (a b x y : ℕ) :
    stage a b (x ||| y) = stage a b x ||| stage a b y := by
  unfold stage
  rw [Nat.shiftLeft_or_distrib, ← Nat.and_or_distrib_right]
  congr 1
  ac_rfl

private theorem run_or (xs : List (ℕ × ℕ)) (x y : ℕ) :
    run xs (x ||| y) = run xs x ||| run xs y := by
  induction xs generalizing x y with
  | nil => rfl
  | cons h xs ih => rcases h with ⟨a,b⟩; rw [run, stage_or, ih]; rfl

private theorem distr_or (x y : ℕ) :
    distribute (x ||| y) = distribute x ||| distribute y := by
  unfold distribute
  rw [Nat.or_mod_two_pow, Nat.and_or_distrib_right, run_or]

private theorem zero_d : distribute 0 = 0 := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
private theorem unit_test : ∀ i : Fin 1024, distribute (2^i.val) =
    (if i.val % 2 = 0 then 2^(20*(i.val/2)) else 0) := by decide +kernel

private theorem truncStep (w n : ℕ) : w % 2^(n+1) =
    (w % 2^n) ||| (if w.testBit n then 2^n else 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases il : i<n
  · have is : i<n+1 := by omega
    have ine : i≠n := by omega
    split <;> simp [il, is, Ne.symm ine]
  · by_cases eq : i=n
    · subst i; split <;> simp_all
    · have is : ¬i<n+1 := by omega
      split <;> simp [il, is, Ne.symm eq]

private theorem pack_bound (n : ℕ) (f : ℕ → ℕ) (small : ∀ i, f i ≤ 1) :
    packDigits n f < 2^(20*n) := by
  induction n generalizing f with
  | zero => simp [packDigits]
  | succ n ih =>
    have bound := ih (fun i => f (i+1)) (fun i => small (i+1))
    have zerop := small 0
    rw [Nat.mul_succ, pow_add, packDigits]
    simp only [show 2^20=1048576 by decide, Nat.mul_comm _ 1048576] at *
    omega

private def mark (w i : ℕ) : ℕ := if w.testBit (2*i) then 1 else 0

private theorem distrib_prefix (n : ℕ) (hn : n≤512) (w : ℕ) :
    distribute (w % 2^(2*n)) = packDigits n (mark w) := by
  induction n with
  | zero => change distribute (w % 1) = 0; rw [Nat.mod_one, zero_d]
  | succ n ih =>
    have low := ih (by omega)
    have ev := unit_test ⟨2*n,by omega⟩
    have odd := unit_test ⟨2*n+1,by omega⟩
    change distribute (2^(2*n)) = _ at ev
    change distribute (2^(2*n+1)) = _ at odd
    simp [Nat.add_mod] at ev odd
    rw [show 2*(n+1)=2*n+1+1 by omega, truncStep w (2*n+1), distr_or]
    have extra : distribute (if w.testBit (2*n+1) then 2^(2*n+1) else 0) = 0 := by
      by_cases hh : w.testBit (2*n+1) = true
      · rw [if_pos hh, odd]
      · rw [if_neg hh, zero_d]
    rw [extra, Nat.or_zero, truncStep, distr_or, low, packDigits_addLength n 1]
    have small : ∀ i, mark w i ≤ 1 := by intro i; unfold mark; split <;> decide
    by_cases h : w.testBit (2*n) = true
    · rw [if_pos h, ev, Nat.or_two_pow_eq_add_of_lt (pack_bound n (mark w) small)]
      simp [packDigits, mark, h, pow_mul]
    · simp [h, zero_d, packDigits, mark]

private theorem wide_even (w : ℕ) : distribute w = packDigits 512 (mark w) := by
  have h := distrib_prefix 512 (by decide) w
  simpa only [show 2*512=1024 by decide, distribute, Nat.mod_mod] using h

private theorem pack_plus (n : ℕ) (f g : ℕ → ℕ) :
    packDigits n (fun i => f i+g i) = packDigits n f + packDigits n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [packDigits]
    rw [ih (fun i => f (i+1)) (fun i => g (i+1))]
    simp only [Nat.mul_add, Nat.add_assoc, Nat.add_left_comm]

def wideMarks (w : ℕ) := distribute w + distribute (w >>> 1)

theorem wideMarks_spec (w : ℕ) : wideMarks w = packDigits 512 (pairMark w) := by
  rw [wideMarks, wide_even, wide_even, ←pack_plus]
  simp only [mark, Nat.testBit_shiftRight, Nat.add_comm 1]
  rfl

def wideSpread (w : ℕ) : ℕ → ℕ
  | 0 => wideMarks w
  | k+1 => let h := 512*2^k
           wideSpread w k + (wideSpread (w >>> (2*h)) k <<< (20*h))

theorem wideSpread_spec (w k : ℕ) :
    wideSpread w k = packDigits (512*2^k) (pairMark w) := by
  induction k generalizing w with
  | zero => change wideMarks w = packDigits 512 (pairMark w); exact wideMarks_spec w
  | succ k ih =>
    let h := 512*2^k
    have shape : 512*2^(k+1)=h+h := by dsimp [h]; rw [pow_succ]; omega
    rw [wideSpread, shape, packDigits_addLength, ih, ih]
    have move : pairMark (w >>> (2*h)) = (fun i => pairMark w (h+i)) := by
      funext i
      simp only [pairMark, Nat.testBit_shiftRight, Nat.mul_add, Nat.add_assoc]
    change packDigits h (pairMark w) + (packDigits h (pairMark (w >>> (2*h))) <<< (20*h)) = _
    rw [move, Nat.shiftLeft_eq, pow_mul]
    exact congrArg (packDigits h (pairMark w) + ·) (Nat.mul_comm _ _)

def widePage (base w : ℕ) : ℕ :=
  let n := 8192
  let v := base+wideSpread w 4
  (((v <<< (20*n))-v)/1048575) % (1 <<< (20*n))

theorem widePage_eq (base w : ℕ) : widePage base w = makePage base w 11 := by
  unfold widePage makePage
  rw [wideSpread_spec, spreadMarks_spec]
  let t := base+packDigits 8192 (pairMark w)
  let big : ℕ := 1 <<< (20*8192)
  change ((t <<< (20*8192))-t)/1048575 % big = t*((big-1)/1048575) % big
  have dvd : 1048575 ∣ big-1 := by decide +kernel
  have shift : t <<< (20*8192) = t*big := by simp [big, Nat.shiftLeft_eq]
  rw [shift, ←Nat.mul_div_assoc t dvd, Nat.mul_sub, Nat.mul_one]

end Astra247824.EasyReplay

/- Materialize 552 dense inclusive-rank pages from the procedural prime sieve. -/
namespace Astra247824.Compact
open Astra247824.GlobalRank

private def basePiece (a : ℕ) : ℕ :=
  (if a < 9 then (if a < 4 then (if a < 2 then (if a < 1 then 0xa49409fb309acb095e00910608c0b087130823707d37078450734006e3f069130640705efe059d8054bf04f9b04a650452803fe503a970353f02fdb02a5e024df01f490198e013bb00db80076c00000 else 0x13bcc137331327c12ddf12952124b01201311b63116bd1121910d6a108b31040a0ff440faa20f5e20f1290ec5d0e7bb0e2f00de340d9780d4a70cfec0cb1f0c6750c1a10bcd40b7f00b3220ae4e0a97e) else (if a < 3 then 0x1cd681c8ed1c4821c00c1bb781b6eb1b26d1ade81a9461a4da1a04519bbf19738192c518e41189b21852b1809c17c0b17771172f416e62169ee16549160b015bfa1576d152e414e351499b144f014069 else 0x25b8325728252bc24e58249f52457a240f923cad23849233dc22f6a22af7226822221a21d8621934214a92103b20bc520749202fc1fe6a1fa0d1f59d1f1211ecb11e82c1e3c11df3a1dace1d6461d1e4)) else (if a < 6 then (if a < 5 then 0x2e7022e2b72de462d9f22d5a62d13a2ccf02c8942c43f2bfe52bb8a2b7362b2dd2ae912aa1d2a5ca2a17a29d1c298e02947c2903228bc128748282f627ea027a45275ed2719026d1d268b82644625fdb else 0x370b836c6636834363d535f7b35b4535702352cf34e7f34a2a345dc3418e33d5133905334ba3307632c41327fb323a331f4531ace316883123d30de73099630577300fd2fca22f8522f4042efaa2eb4c) else (if a < 7 then 0x3f8bd3f4ac3f05e3ec003e7c73e3933df443db0f3d6ec3d2c23ce7b3ca6d3c6453c20a3bdaf3b9653b5213b0d13ac893a86d3a42c39fe839bb23976a3932238ede38a8d38648381e537d9237939374f5 else (if a < 8 then 0x47fbf47b91477524733846f2246ae7466ad4627245e4b459ea455a94517044d63449324450d440d143c874385a4340b42fda42bb8427744233641ee741ab8416844126840e2c409d54059e4014f3fd02 else 0x5059c501694fd284f9044f4e44f0c14ec8b4e8624e4394e0054dbc84d7b84d3a44cf7c4cb314c6fd4c2c14be764ba2f4b6164b1f14adaf4a99a4a5594a13d49d0f498f2494cc4909948c75488484840b)))) else (if a < 13 then (if a < 11 then (if a < 10 then 0x58a845865b5822357e10579fb575de571ad56d88569765654a5612855cff558ec554bd550a654c7b5483e5441253fe053bc2537975334e52f1d52af5526c05229851e6f51a55516385121550df9509c1 else 0x60e4460a2960614601ee5fdb25f99d5f5905f1895ed6c5e9505e5385e11f5dcfa5d8f25d4ce5d0b95cc9d5c8865c4655c0475bc205b7fa5b3f15afb75aba15a7845a35459f4859b1e59702592d458ea3) else (if a < 12 then 0x6916568d4a6892f6850c6811267ce1678ec674cf670ae66c9866888664536605165c39658256543364fff64bd5647c5643ba63fa363b8b637606332b62ef662ad2626ca622ae61e9c61a746166561252 else 0x713d670fd570bce707ad7039f6ff8c6fb5c6f7456f33e6ef336eb276e73c6e30a6def96daca6d6b66d2a36ce8f6ca856c6536c2536be416ba1e6b61f6b2106adf06a9fa6a5ff6a1ed69ddc699cd6958e)) else (if a < 15 then (if a < 14 then 0x79604791f678df1789e3785ca781b877dae7799f775997718c76d8a7697b7657b7618375d637594f755497513774d10748e7744e4740dc73ccc7389f7348b7308472c7e728617244c7201971c05717f1 else 0x81729812fc80f0880ae0806f4802ea7fee77faec7f6ec7f2eb7eecc7eac67e6ba7e2b37dea57da917d66d7d2777ce837ca597c6577c2507be657ba477b6597b23a7ae327aa207a62e7a21279e0d79a01) else (if a < 16 then 0x897b5893d188fae88bbb887bb883a787f9d87ba5877ad8739b86f9a86b86867748637885f6785b80857568536584f7684b758475e8436683f6483b65837698335782f6182b4f8274c8235081f3e81b34 else (if a < 17 then 0x91822914249102690c299083d9043d900488fc438f8458f42f8f03f8ec2f8e81a8e40b8e0188dc0b8d8078d4148d0058cc088c7e48c3ea8bfe68bbcd8b7c68b3c08afa38abaa8a7bc8a3c689fbf89bc3 else 0x937fb934069302b92c14928249242e9203791c18)))))
def pageBase (a : ℕ) := (basePiece (a/32) >>> (20*(a%32))) % 1048576

def computedPage (a : ℕ) := makePage (pageBase a) (pageMask a) 11

private def rapidPage (a : ℕ) := Astra247824.EasyReplay.widePage (pageBase a) (pageMask a)

private def rapidCertificate (a : ℕ) (q : {w : ℕ // rapidPage a = w}) :
    {w : ℕ // computedPage a = w} :=
  ⟨q.val, (Astra247824.EasyReplay.widePage_eq (pageBase a) (pageMask a)).symm.trans q.property⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp0 := rapidCertificate 0 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp1 := rapidCertificate 1 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp2 := rapidCertificate 2 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp3 := rapidCertificate 3 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp4 := rapidCertificate 4 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp5 := rapidCertificate 5 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp6 := rapidCertificate 6 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp7 := rapidCertificate 7 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp8 := rapidCertificate 8 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp9 := rapidCertificate 9 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp10 := rapidCertificate 10 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp11 := rapidCertificate 11 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp12 := rapidCertificate 12 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp13 := rapidCertificate 13 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp14 := rapidCertificate 14 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp15 := rapidCertificate 15 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp16 := rapidCertificate 16 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp17 := rapidCertificate 17 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp18 := rapidCertificate 18 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp19 := rapidCertificate 19 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp20 := rapidCertificate 20 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp21 := rapidCertificate 21 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp22 := rapidCertificate 22 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp23 := rapidCertificate 23 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp24 := rapidCertificate 24 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp25 := rapidCertificate 25 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp26 := rapidCertificate 26 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp27 := rapidCertificate 27 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp28 := rapidCertificate 28 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp29 := rapidCertificate 29 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp30 := rapidCertificate 30 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp31 := rapidCertificate 31 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp32 := rapidCertificate 32 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp33 := rapidCertificate 33 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp34 := rapidCertificate 34 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp35 := rapidCertificate 35 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp36 := rapidCertificate 36 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp37 := rapidCertificate 37 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp38 := rapidCertificate 38 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp39 := rapidCertificate 39 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp40 := rapidCertificate 40 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp41 := rapidCertificate 41 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp42 := rapidCertificate 42 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp43 := rapidCertificate 43 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp44 := rapidCertificate 44 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp45 := rapidCertificate 45 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp46 := rapidCertificate 46 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp47 := rapidCertificate 47 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp48 := rapidCertificate 48 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp49 := rapidCertificate 49 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp50 := rapidCertificate 50 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp51 := rapidCertificate 51 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp52 := rapidCertificate 52 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp53 := rapidCertificate 53 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp54 := rapidCertificate 54 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp55 := rapidCertificate 55 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp56 := rapidCertificate 56 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp57 := rapidCertificate 57 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp58 := rapidCertificate 58 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp59 := rapidCertificate 59 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp60 := rapidCertificate 60 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp61 := rapidCertificate 61 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp62 := rapidCertificate 62 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp63 := rapidCertificate 63 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp64 := rapidCertificate 64 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp65 := rapidCertificate 65 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp66 := rapidCertificate 66 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp67 := rapidCertificate 67 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp68 := rapidCertificate 68 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp69 := rapidCertificate 69 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp70 := rapidCertificate 70 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp71 := rapidCertificate 71 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp72 := rapidCertificate 72 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp73 := rapidCertificate 73 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp74 := rapidCertificate 74 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp75 := rapidCertificate 75 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp76 := rapidCertificate 76 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp77 := rapidCertificate 77 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp78 := rapidCertificate 78 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp79 := rapidCertificate 79 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp80 := rapidCertificate 80 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp81 := rapidCertificate 81 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp82 := rapidCertificate 82 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp83 := rapidCertificate 83 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp84 := rapidCertificate 84 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp85 := rapidCertificate 85 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp86 := rapidCertificate 86 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp87 := rapidCertificate 87 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp88 := rapidCertificate 88 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp89 := rapidCertificate 89 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp90 := rapidCertificate 90 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp91 := rapidCertificate 91 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp92 := rapidCertificate 92 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp93 := rapidCertificate 93 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp94 := rapidCertificate 94 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp95 := rapidCertificate 95 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp96 := rapidCertificate 96 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp97 := rapidCertificate 97 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp98 := rapidCertificate 98 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp99 := rapidCertificate 99 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp100 := rapidCertificate 100 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp101 := rapidCertificate 101 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp102 := rapidCertificate 102 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp103 := rapidCertificate 103 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp104 := rapidCertificate 104 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp105 := rapidCertificate 105 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp106 := rapidCertificate 106 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp107 := rapidCertificate 107 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp108 := rapidCertificate 108 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp109 := rapidCertificate 109 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp110 := rapidCertificate 110 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp111 := rapidCertificate 111 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp112 := rapidCertificate 112 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp113 := rapidCertificate 113 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp114 := rapidCertificate 114 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp115 := rapidCertificate 115 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp116 := rapidCertificate 116 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp117 := rapidCertificate 117 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp118 := rapidCertificate 118 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp119 := rapidCertificate 119 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp120 := rapidCertificate 120 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp121 := rapidCertificate 121 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp122 := rapidCertificate 122 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp123 := rapidCertificate 123 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp124 := rapidCertificate 124 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp125 := rapidCertificate 125 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp126 := rapidCertificate 126 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp127 := rapidCertificate 127 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp128 := rapidCertificate 128 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp129 := rapidCertificate 129 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp130 := rapidCertificate 130 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp131 := rapidCertificate 131 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp132 := rapidCertificate 132 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp133 := rapidCertificate 133 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp134 := rapidCertificate 134 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp135 := rapidCertificate 135 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp136 := rapidCertificate 136 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp137 := rapidCertificate 137 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp138 := rapidCertificate 138 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp139 := rapidCertificate 139 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp140 := rapidCertificate 140 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp141 := rapidCertificate 141 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp142 := rapidCertificate 142 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp143 := rapidCertificate 143 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp144 := rapidCertificate 144 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp145 := rapidCertificate 145 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp146 := rapidCertificate 146 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp147 := rapidCertificate 147 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp148 := rapidCertificate 148 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp149 := rapidCertificate 149 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp150 := rapidCertificate 150 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp151 := rapidCertificate 151 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp152 := rapidCertificate 152 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp153 := rapidCertificate 153 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp154 := rapidCertificate 154 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp155 := rapidCertificate 155 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp156 := rapidCertificate 156 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp157 := rapidCertificate 157 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp158 := rapidCertificate 158 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp159 := rapidCertificate 159 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp160 := rapidCertificate 160 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp161 := rapidCertificate 161 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp162 := rapidCertificate 162 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp163 := rapidCertificate 163 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp164 := rapidCertificate 164 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp165 := rapidCertificate 165 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp166 := rapidCertificate 166 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp167 := rapidCertificate 167 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp168 := rapidCertificate 168 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp169 := rapidCertificate 169 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp170 := rapidCertificate 170 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp171 := rapidCertificate 171 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp172 := rapidCertificate 172 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp173 := rapidCertificate 173 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp174 := rapidCertificate 174 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp175 := rapidCertificate 175 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp176 := rapidCertificate 176 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp177 := rapidCertificate 177 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp178 := rapidCertificate 178 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp179 := rapidCertificate 179 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp180 := rapidCertificate 180 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp181 := rapidCertificate 181 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp182 := rapidCertificate 182 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp183 := rapidCertificate 183 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp184 := rapidCertificate 184 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp185 := rapidCertificate 185 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp186 := rapidCertificate 186 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp187 := rapidCertificate 187 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp188 := rapidCertificate 188 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp189 := rapidCertificate 189 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp190 := rapidCertificate 190 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp191 := rapidCertificate 191 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp192 := rapidCertificate 192 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp193 := rapidCertificate 193 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp194 := rapidCertificate 194 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp195 := rapidCertificate 195 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp196 := rapidCertificate 196 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp197 := rapidCertificate 197 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp198 := rapidCertificate 198 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp199 := rapidCertificate 199 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp200 := rapidCertificate 200 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp201 := rapidCertificate 201 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp202 := rapidCertificate 202 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp203 := rapidCertificate 203 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp204 := rapidCertificate 204 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp205 := rapidCertificate 205 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp206 := rapidCertificate 206 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp207 := rapidCertificate 207 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp208 := rapidCertificate 208 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp209 := rapidCertificate 209 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp210 := rapidCertificate 210 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp211 := rapidCertificate 211 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp212 := rapidCertificate 212 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp213 := rapidCertificate 213 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp214 := rapidCertificate 214 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp215 := rapidCertificate 215 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp216 := rapidCertificate 216 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp217 := rapidCertificate 217 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp218 := rapidCertificate 218 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp219 := rapidCertificate 219 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp220 := rapidCertificate 220 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp221 := rapidCertificate 221 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp222 := rapidCertificate 222 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp223 := rapidCertificate 223 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp224 := rapidCertificate 224 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp225 := rapidCertificate 225 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp226 := rapidCertificate 226 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp227 := rapidCertificate 227 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp228 := rapidCertificate 228 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp229 := rapidCertificate 229 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp230 := rapidCertificate 230 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp231 := rapidCertificate 231 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp232 := rapidCertificate 232 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp233 := rapidCertificate 233 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp234 := rapidCertificate 234 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp235 := rapidCertificate 235 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp236 := rapidCertificate 236 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp237 := rapidCertificate 237 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp238 := rapidCertificate 238 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp239 := rapidCertificate 239 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp240 := rapidCertificate 240 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp241 := rapidCertificate 241 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp242 := rapidCertificate 242 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp243 := rapidCertificate 243 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp244 := rapidCertificate 244 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp245 := rapidCertificate 245 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp246 := rapidCertificate 246 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp247 := rapidCertificate 247 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp248 := rapidCertificate 248 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp249 := rapidCertificate 249 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp250 := rapidCertificate 250 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp251 := rapidCertificate 251 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp252 := rapidCertificate 252 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp253 := rapidCertificate 253 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp254 := rapidCertificate 254 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp255 := rapidCertificate 255 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp256 := rapidCertificate 256 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp257 := rapidCertificate 257 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp258 := rapidCertificate 258 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp259 := rapidCertificate 259 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp260 := rapidCertificate 260 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp261 := rapidCertificate 261 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp262 := rapidCertificate 262 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp263 := rapidCertificate 263 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp264 := rapidCertificate 264 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp265 := rapidCertificate 265 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp266 := rapidCertificate 266 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp267 := rapidCertificate 267 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp268 := rapidCertificate 268 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp269 := rapidCertificate 269 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp270 := rapidCertificate 270 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp271 := rapidCertificate 271 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp272 := rapidCertificate 272 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp273 := rapidCertificate 273 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp274 := rapidCertificate 274 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp275 := rapidCertificate 275 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp276 := rapidCertificate 276 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp277 := rapidCertificate 277 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp278 := rapidCertificate 278 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp279 := rapidCertificate 279 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp280 := rapidCertificate 280 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp281 := rapidCertificate 281 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp282 := rapidCertificate 282 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp283 := rapidCertificate 283 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp284 := rapidCertificate 284 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp285 := rapidCertificate 285 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp286 := rapidCertificate 286 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp287 := rapidCertificate 287 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp288 := rapidCertificate 288 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp289 := rapidCertificate 289 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp290 := rapidCertificate 290 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp291 := rapidCertificate 291 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp292 := rapidCertificate 292 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp293 := rapidCertificate 293 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp294 := rapidCertificate 294 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp295 := rapidCertificate 295 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp296 := rapidCertificate 296 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp297 := rapidCertificate 297 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp298 := rapidCertificate 298 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp299 := rapidCertificate 299 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp300 := rapidCertificate 300 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp301 := rapidCertificate 301 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp302 := rapidCertificate 302 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp303 := rapidCertificate 303 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp304 := rapidCertificate 304 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp305 := rapidCertificate 305 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp306 := rapidCertificate 306 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp307 := rapidCertificate 307 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp308 := rapidCertificate 308 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp309 := rapidCertificate 309 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp310 := rapidCertificate 310 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp311 := rapidCertificate 311 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp312 := rapidCertificate 312 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp313 := rapidCertificate 313 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp314 := rapidCertificate 314 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp315 := rapidCertificate 315 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp316 := rapidCertificate 316 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp317 := rapidCertificate 317 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp318 := rapidCertificate 318 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp319 := rapidCertificate 319 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp320 := rapidCertificate 320 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp321 := rapidCertificate 321 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp322 := rapidCertificate 322 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp323 := rapidCertificate 323 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp324 := rapidCertificate 324 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp325 := rapidCertificate 325 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp326 := rapidCertificate 326 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp327 := rapidCertificate 327 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp328 := rapidCertificate 328 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp329 := rapidCertificate 329 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp330 := rapidCertificate 330 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp331 := rapidCertificate 331 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp332 := rapidCertificate 332 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp333 := rapidCertificate 333 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp334 := rapidCertificate 334 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp335 := rapidCertificate 335 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp336 := rapidCertificate 336 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp337 := rapidCertificate 337 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp338 := rapidCertificate 338 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp339 := rapidCertificate 339 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp340 := rapidCertificate 340 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp341 := rapidCertificate 341 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp342 := rapidCertificate 342 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp343 := rapidCertificate 343 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp344 := rapidCertificate 344 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp345 := rapidCertificate 345 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp346 := rapidCertificate 346 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp347 := rapidCertificate 347 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp348 := rapidCertificate 348 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp349 := rapidCertificate 349 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp350 := rapidCertificate 350 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp351 := rapidCertificate 351 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp352 := rapidCertificate 352 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp353 := rapidCertificate 353 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp354 := rapidCertificate 354 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp355 := rapidCertificate 355 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp356 := rapidCertificate 356 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp357 := rapidCertificate 357 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp358 := rapidCertificate 358 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp359 := rapidCertificate 359 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp360 := rapidCertificate 360 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp361 := rapidCertificate 361 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp362 := rapidCertificate 362 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp363 := rapidCertificate 363 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp364 := rapidCertificate 364 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp365 := rapidCertificate 365 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp366 := rapidCertificate 366 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp367 := rapidCertificate 367 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp368 := rapidCertificate 368 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp369 := rapidCertificate 369 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp370 := rapidCertificate 370 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp371 := rapidCertificate 371 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp372 := rapidCertificate 372 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp373 := rapidCertificate 373 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp374 := rapidCertificate 374 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp375 := rapidCertificate 375 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp376 := rapidCertificate 376 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp377 := rapidCertificate 377 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp378 := rapidCertificate 378 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp379 := rapidCertificate 379 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp380 := rapidCertificate 380 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp381 := rapidCertificate 381 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp382 := rapidCertificate 382 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp383 := rapidCertificate 383 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp384 := rapidCertificate 384 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp385 := rapidCertificate 385 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp386 := rapidCertificate 386 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp387 := rapidCertificate 387 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp388 := rapidCertificate 388 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp389 := rapidCertificate 389 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp390 := rapidCertificate 390 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp391 := rapidCertificate 391 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp392 := rapidCertificate 392 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp393 := rapidCertificate 393 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp394 := rapidCertificate 394 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp395 := rapidCertificate 395 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp396 := rapidCertificate 396 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp397 := rapidCertificate 397 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp398 := rapidCertificate 398 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp399 := rapidCertificate 399 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp400 := rapidCertificate 400 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp401 := rapidCertificate 401 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp402 := rapidCertificate 402 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp403 := rapidCertificate 403 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp404 := rapidCertificate 404 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp405 := rapidCertificate 405 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp406 := rapidCertificate 406 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp407 := rapidCertificate 407 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp408 := rapidCertificate 408 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp409 := rapidCertificate 409 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp410 := rapidCertificate 410 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp411 := rapidCertificate 411 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp412 := rapidCertificate 412 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp413 := rapidCertificate 413 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp414 := rapidCertificate 414 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp415 := rapidCertificate 415 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp416 := rapidCertificate 416 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp417 := rapidCertificate 417 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp418 := rapidCertificate 418 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp419 := rapidCertificate 419 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp420 := rapidCertificate 420 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp421 := rapidCertificate 421 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp422 := rapidCertificate 422 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp423 := rapidCertificate 423 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp424 := rapidCertificate 424 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp425 := rapidCertificate 425 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp426 := rapidCertificate 426 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp427 := rapidCertificate 427 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp428 := rapidCertificate 428 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp429 := rapidCertificate 429 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp430 := rapidCertificate 430 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp431 := rapidCertificate 431 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp432 := rapidCertificate 432 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp433 := rapidCertificate 433 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp434 := rapidCertificate 434 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp435 := rapidCertificate 435 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp436 := rapidCertificate 436 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp437 := rapidCertificate 437 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp438 := rapidCertificate 438 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp439 := rapidCertificate 439 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp440 := rapidCertificate 440 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp441 := rapidCertificate 441 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp442 := rapidCertificate 442 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp443 := rapidCertificate 443 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp444 := rapidCertificate 444 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp445 := rapidCertificate 445 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp446 := rapidCertificate 446 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp447 := rapidCertificate 447 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp448 := rapidCertificate 448 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp449 := rapidCertificate 449 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp450 := rapidCertificate 450 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp451 := rapidCertificate 451 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp452 := rapidCertificate 452 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp453 := rapidCertificate 453 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp454 := rapidCertificate 454 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp455 := rapidCertificate 455 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp456 := rapidCertificate 456 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp457 := rapidCertificate 457 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp458 := rapidCertificate 458 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp459 := rapidCertificate 459 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp460 := rapidCertificate 460 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp461 := rapidCertificate 461 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp462 := rapidCertificate 462 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp463 := rapidCertificate 463 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp464 := rapidCertificate 464 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp465 := rapidCertificate 465 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp466 := rapidCertificate 466 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp467 := rapidCertificate 467 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp468 := rapidCertificate 468 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp469 := rapidCertificate 469 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp470 := rapidCertificate 470 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp471 := rapidCertificate 471 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp472 := rapidCertificate 472 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp473 := rapidCertificate 473 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp474 := rapidCertificate 474 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp475 := rapidCertificate 475 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp476 := rapidCertificate 476 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp477 := rapidCertificate 477 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp478 := rapidCertificate 478 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp479 := rapidCertificate 479 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp480 := rapidCertificate 480 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp481 := rapidCertificate 481 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp482 := rapidCertificate 482 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp483 := rapidCertificate 483 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp484 := rapidCertificate 484 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp485 := rapidCertificate 485 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp486 := rapidCertificate 486 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp487 := rapidCertificate 487 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp488 := rapidCertificate 488 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp489 := rapidCertificate 489 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp490 := rapidCertificate 490 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp491 := rapidCertificate 491 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp492 := rapidCertificate 492 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp493 := rapidCertificate 493 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp494 := rapidCertificate 494 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp495 := rapidCertificate 495 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp496 := rapidCertificate 496 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp497 := rapidCertificate 497 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp498 := rapidCertificate 498 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp499 := rapidCertificate 499 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp500 := rapidCertificate 500 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp501 := rapidCertificate 501 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp502 := rapidCertificate 502 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp503 := rapidCertificate 503 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp504 := rapidCertificate 504 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp505 := rapidCertificate 505 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp506 := rapidCertificate 506 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp507 := rapidCertificate 507 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp508 := rapidCertificate 508 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp509 := rapidCertificate 509 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp510 := rapidCertificate 510 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp511 := rapidCertificate 511 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp512 := rapidCertificate 512 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp513 := rapidCertificate 513 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp514 := rapidCertificate 514 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp515 := rapidCertificate 515 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp516 := rapidCertificate 516 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp517 := rapidCertificate 517 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp518 := rapidCertificate 518 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp519 := rapidCertificate 519 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp520 := rapidCertificate 520 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp521 := rapidCertificate 521 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp522 := rapidCertificate 522 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp523 := rapidCertificate 523 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp524 := rapidCertificate 524 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp525 := rapidCertificate 525 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp526 := rapidCertificate 526 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp527 := rapidCertificate 527 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp528 := rapidCertificate 528 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp529 := rapidCertificate 529 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp530 := rapidCertificate 530 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp531 := rapidCertificate 531 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp532 := rapidCertificate 532 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp533 := rapidCertificate 533 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp534 := rapidCertificate 534 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp535 := rapidCertificate 535 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp536 := rapidCertificate 536 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp537 := rapidCertificate 537 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp538 := rapidCertificate 538 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp539 := rapidCertificate 539 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp540 := rapidCertificate 540 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp541 := rapidCertificate 541 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp542 := rapidCertificate 542 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp543 := rapidCertificate 543 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp544 := rapidCertificate 544 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp545 := rapidCertificate 545 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp546 := rapidCertificate 546 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp547 := rapidCertificate 547 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp548 := rapidCertificate 548 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp549 := rapidCertificate 549 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp550 := rapidCertificate 550 ⟨_, by conv => lhs; whnf⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 131072 in
def cp551 := rapidCertificate 551 ⟨_, by conv => lhs; whnf⟩

def rankPage (a : ℕ) : ℕ :=
  (if a < 276 then (if a < 138 then (if a < 69 then (if a < 34 then (if a < 17 then (if a < 8 then (if a < 4 then (if a < 2 then (if a < 1 then cp0.val else cp1.val) else (if a < 3 then cp2.val else cp3.val)) else (if a < 6 then (if a < 5 then cp4.val else cp5.val) else (if a < 7 then cp6.val else cp7.val))) else (if a < 12 then (if a < 10 then (if a < 9 then cp8.val else cp9.val) else (if a < 11 then cp10.val else cp11.val)) else (if a < 14 then (if a < 13 then cp12.val else cp13.val) else (if a < 15 then cp14.val else (if a < 16 then cp15.val else cp16.val))))) else (if a < 25 then (if a < 21 then (if a < 19 then (if a < 18 then cp17.val else cp18.val) else (if a < 20 then cp19.val else cp20.val)) else (if a < 23 then (if a < 22 then cp21.val else cp22.val) else (if a < 24 then cp23.val else cp24.val))) else (if a < 29 then (if a < 27 then (if a < 26 then cp25.val else cp26.val) else (if a < 28 then cp27.val else cp28.val)) else (if a < 31 then (if a < 30 then cp29.val else cp30.val) else (if a < 32 then cp31.val else (if a < 33 then cp32.val else cp33.val)))))) else (if a < 51 then (if a < 42 then (if a < 38 then (if a < 36 then (if a < 35 then cp34.val else cp35.val) else (if a < 37 then cp36.val else cp37.val)) else (if a < 40 then (if a < 39 then cp38.val else cp39.val) else (if a < 41 then cp40.val else cp41.val))) else (if a < 46 then (if a < 44 then (if a < 43 then cp42.val else cp43.val) else (if a < 45 then cp44.val else cp45.val)) else (if a < 48 then (if a < 47 then cp46.val else cp47.val) else (if a < 49 then cp48.val else (if a < 50 then cp49.val else cp50.val))))) else (if a < 60 then (if a < 55 then (if a < 53 then (if a < 52 then cp51.val else cp52.val) else (if a < 54 then cp53.val else cp54.val)) else (if a < 57 then (if a < 56 then cp55.val else cp56.val) else (if a < 58 then cp57.val else (if a < 59 then cp58.val else cp59.val)))) else (if a < 64 then (if a < 62 then (if a < 61 then cp60.val else cp61.val) else (if a < 63 then cp62.val else cp63.val)) else (if a < 66 then (if a < 65 then cp64.val else cp65.val) else (if a < 67 then cp66.val else (if a < 68 then cp67.val else cp68.val))))))) else (if a < 103 then (if a < 86 then (if a < 77 then (if a < 73 then (if a < 71 then (if a < 70 then cp69.val else cp70.val) else (if a < 72 then cp71.val else cp72.val)) else (if a < 75 then (if a < 74 then cp73.val else cp74.val) else (if a < 76 then cp75.val else cp76.val))) else (if a < 81 then (if a < 79 then (if a < 78 then cp77.val else cp78.val) else (if a < 80 then cp79.val else cp80.val)) else (if a < 83 then (if a < 82 then cp81.val else cp82.val) else (if a < 84 then cp83.val else (if a < 85 then cp84.val else cp85.val))))) else (if a < 94 then (if a < 90 then (if a < 88 then (if a < 87 then cp86.val else cp87.val) else (if a < 89 then cp88.val else cp89.val)) else (if a < 92 then (if a < 91 then cp90.val else cp91.val) else (if a < 93 then cp92.val else cp93.val))) else (if a < 98 then (if a < 96 then (if a < 95 then cp94.val else cp95.val) else (if a < 97 then cp96.val else cp97.val)) else (if a < 100 then (if a < 99 then cp98.val else cp99.val) else (if a < 101 then cp100.val else (if a < 102 then cp101.val else cp102.val)))))) else (if a < 120 then (if a < 111 then (if a < 107 then (if a < 105 then (if a < 104 then cp103.val else cp104.val) else (if a < 106 then cp105.val else cp106.val)) else (if a < 109 then (if a < 108 then cp107.val else cp108.val) else (if a < 110 then cp109.val else cp110.val))) else (if a < 115 then (if a < 113 then (if a < 112 then cp111.val else cp112.val) else (if a < 114 then cp113.val else cp114.val)) else (if a < 117 then (if a < 116 then cp115.val else cp116.val) else (if a < 118 then cp117.val else (if a < 119 then cp118.val else cp119.val))))) else (if a < 129 then (if a < 124 then (if a < 122 then (if a < 121 then cp120.val else cp121.val) else (if a < 123 then cp122.val else cp123.val)) else (if a < 126 then (if a < 125 then cp124.val else cp125.val) else (if a < 127 then cp126.val else (if a < 128 then cp127.val else cp128.val)))) else (if a < 133 then (if a < 131 then (if a < 130 then cp129.val else cp130.val) else (if a < 132 then cp131.val else cp132.val)) else (if a < 135 then (if a < 134 then cp133.val else cp134.val) else (if a < 136 then cp135.val else (if a < 137 then cp136.val else cp137.val)))))))) else (if a < 207 then (if a < 172 then (if a < 155 then (if a < 146 then (if a < 142 then (if a < 140 then (if a < 139 then cp138.val else cp139.val) else (if a < 141 then cp140.val else cp141.val)) else (if a < 144 then (if a < 143 then cp142.val else cp143.val) else (if a < 145 then cp144.val else cp145.val))) else (if a < 150 then (if a < 148 then (if a < 147 then cp146.val else cp147.val) else (if a < 149 then cp148.val else cp149.val)) else (if a < 152 then (if a < 151 then cp150.val else cp151.val) else (if a < 153 then cp152.val else (if a < 154 then cp153.val else cp154.val))))) else (if a < 163 then (if a < 159 then (if a < 157 then (if a < 156 then cp155.val else cp156.val) else (if a < 158 then cp157.val else cp158.val)) else (if a < 161 then (if a < 160 then cp159.val else cp160.val) else (if a < 162 then cp161.val else cp162.val))) else (if a < 167 then (if a < 165 then (if a < 164 then cp163.val else cp164.val) else (if a < 166 then cp165.val else cp166.val)) else (if a < 169 then (if a < 168 then cp167.val else cp168.val) else (if a < 170 then cp169.val else (if a < 171 then cp170.val else cp171.val)))))) else (if a < 189 then (if a < 180 then (if a < 176 then (if a < 174 then (if a < 173 then cp172.val else cp173.val) else (if a < 175 then cp174.val else cp175.val)) else (if a < 178 then (if a < 177 then cp176.val else cp177.val) else (if a < 179 then cp178.val else cp179.val))) else (if a < 184 then (if a < 182 then (if a < 181 then cp180.val else cp181.val) else (if a < 183 then cp182.val else cp183.val)) else (if a < 186 then (if a < 185 then cp184.val else cp185.val) else (if a < 187 then cp186.val else (if a < 188 then cp187.val else cp188.val))))) else (if a < 198 then (if a < 193 then (if a < 191 then (if a < 190 then cp189.val else cp190.val) else (if a < 192 then cp191.val else cp192.val)) else (if a < 195 then (if a < 194 then cp193.val else cp194.val) else (if a < 196 then cp195.val else (if a < 197 then cp196.val else cp197.val)))) else (if a < 202 then (if a < 200 then (if a < 199 then cp198.val else cp199.val) else (if a < 201 then cp200.val else cp201.val)) else (if a < 204 then (if a < 203 then cp202.val else cp203.val) else (if a < 205 then cp204.val else (if a < 206 then cp205.val else cp206.val))))))) else (if a < 241 then (if a < 224 then (if a < 215 then (if a < 211 then (if a < 209 then (if a < 208 then cp207.val else cp208.val) else (if a < 210 then cp209.val else cp210.val)) else (if a < 213 then (if a < 212 then cp211.val else cp212.val) else (if a < 214 then cp213.val else cp214.val))) else (if a < 219 then (if a < 217 then (if a < 216 then cp215.val else cp216.val) else (if a < 218 then cp217.val else cp218.val)) else (if a < 221 then (if a < 220 then cp219.val else cp220.val) else (if a < 222 then cp221.val else (if a < 223 then cp222.val else cp223.val))))) else (if a < 232 then (if a < 228 then (if a < 226 then (if a < 225 then cp224.val else cp225.val) else (if a < 227 then cp226.val else cp227.val)) else (if a < 230 then (if a < 229 then cp228.val else cp229.val) else (if a < 231 then cp230.val else cp231.val))) else (if a < 236 then (if a < 234 then (if a < 233 then cp232.val else cp233.val) else (if a < 235 then cp234.val else cp235.val)) else (if a < 238 then (if a < 237 then cp236.val else cp237.val) else (if a < 239 then cp238.val else (if a < 240 then cp239.val else cp240.val)))))) else (if a < 258 then (if a < 249 then (if a < 245 then (if a < 243 then (if a < 242 then cp241.val else cp242.val) else (if a < 244 then cp243.val else cp244.val)) else (if a < 247 then (if a < 246 then cp245.val else cp246.val) else (if a < 248 then cp247.val else cp248.val))) else (if a < 253 then (if a < 251 then (if a < 250 then cp249.val else cp250.val) else (if a < 252 then cp251.val else cp252.val)) else (if a < 255 then (if a < 254 then cp253.val else cp254.val) else (if a < 256 then cp255.val else (if a < 257 then cp256.val else cp257.val))))) else (if a < 267 then (if a < 262 then (if a < 260 then (if a < 259 then cp258.val else cp259.val) else (if a < 261 then cp260.val else cp261.val)) else (if a < 264 then (if a < 263 then cp262.val else cp263.val) else (if a < 265 then cp264.val else (if a < 266 then cp265.val else cp266.val)))) else (if a < 271 then (if a < 269 then (if a < 268 then cp267.val else cp268.val) else (if a < 270 then cp269.val else cp270.val)) else (if a < 273 then (if a < 272 then cp271.val else cp272.val) else (if a < 274 then cp273.val else (if a < 275 then cp274.val else cp275.val))))))))) else (if a < 414 then (if a < 345 then (if a < 310 then (if a < 293 then (if a < 284 then (if a < 280 then (if a < 278 then (if a < 277 then cp276.val else cp277.val) else (if a < 279 then cp278.val else cp279.val)) else (if a < 282 then (if a < 281 then cp280.val else cp281.val) else (if a < 283 then cp282.val else cp283.val))) else (if a < 288 then (if a < 286 then (if a < 285 then cp284.val else cp285.val) else (if a < 287 then cp286.val else cp287.val)) else (if a < 290 then (if a < 289 then cp288.val else cp289.val) else (if a < 291 then cp290.val else (if a < 292 then cp291.val else cp292.val))))) else (if a < 301 then (if a < 297 then (if a < 295 then (if a < 294 then cp293.val else cp294.val) else (if a < 296 then cp295.val else cp296.val)) else (if a < 299 then (if a < 298 then cp297.val else cp298.val) else (if a < 300 then cp299.val else cp300.val))) else (if a < 305 then (if a < 303 then (if a < 302 then cp301.val else cp302.val) else (if a < 304 then cp303.val else cp304.val)) else (if a < 307 then (if a < 306 then cp305.val else cp306.val) else (if a < 308 then cp307.val else (if a < 309 then cp308.val else cp309.val)))))) else (if a < 327 then (if a < 318 then (if a < 314 then (if a < 312 then (if a < 311 then cp310.val else cp311.val) else (if a < 313 then cp312.val else cp313.val)) else (if a < 316 then (if a < 315 then cp314.val else cp315.val) else (if a < 317 then cp316.val else cp317.val))) else (if a < 322 then (if a < 320 then (if a < 319 then cp318.val else cp319.val) else (if a < 321 then cp320.val else cp321.val)) else (if a < 324 then (if a < 323 then cp322.val else cp323.val) else (if a < 325 then cp324.val else (if a < 326 then cp325.val else cp326.val))))) else (if a < 336 then (if a < 331 then (if a < 329 then (if a < 328 then cp327.val else cp328.val) else (if a < 330 then cp329.val else cp330.val)) else (if a < 333 then (if a < 332 then cp331.val else cp332.val) else (if a < 334 then cp333.val else (if a < 335 then cp334.val else cp335.val)))) else (if a < 340 then (if a < 338 then (if a < 337 then cp336.val else cp337.val) else (if a < 339 then cp338.val else cp339.val)) else (if a < 342 then (if a < 341 then cp340.val else cp341.val) else (if a < 343 then cp342.val else (if a < 344 then cp343.val else cp344.val))))))) else (if a < 379 then (if a < 362 then (if a < 353 then (if a < 349 then (if a < 347 then (if a < 346 then cp345.val else cp346.val) else (if a < 348 then cp347.val else cp348.val)) else (if a < 351 then (if a < 350 then cp349.val else cp350.val) else (if a < 352 then cp351.val else cp352.val))) else (if a < 357 then (if a < 355 then (if a < 354 then cp353.val else cp354.val) else (if a < 356 then cp355.val else cp356.val)) else (if a < 359 then (if a < 358 then cp357.val else cp358.val) else (if a < 360 then cp359.val else (if a < 361 then cp360.val else cp361.val))))) else (if a < 370 then (if a < 366 then (if a < 364 then (if a < 363 then cp362.val else cp363.val) else (if a < 365 then cp364.val else cp365.val)) else (if a < 368 then (if a < 367 then cp366.val else cp367.val) else (if a < 369 then cp368.val else cp369.val))) else (if a < 374 then (if a < 372 then (if a < 371 then cp370.val else cp371.val) else (if a < 373 then cp372.val else cp373.val)) else (if a < 376 then (if a < 375 then cp374.val else cp375.val) else (if a < 377 then cp376.val else (if a < 378 then cp377.val else cp378.val)))))) else (if a < 396 then (if a < 387 then (if a < 383 then (if a < 381 then (if a < 380 then cp379.val else cp380.val) else (if a < 382 then cp381.val else cp382.val)) else (if a < 385 then (if a < 384 then cp383.val else cp384.val) else (if a < 386 then cp385.val else cp386.val))) else (if a < 391 then (if a < 389 then (if a < 388 then cp387.val else cp388.val) else (if a < 390 then cp389.val else cp390.val)) else (if a < 393 then (if a < 392 then cp391.val else cp392.val) else (if a < 394 then cp393.val else (if a < 395 then cp394.val else cp395.val))))) else (if a < 405 then (if a < 400 then (if a < 398 then (if a < 397 then cp396.val else cp397.val) else (if a < 399 then cp398.val else cp399.val)) else (if a < 402 then (if a < 401 then cp400.val else cp401.val) else (if a < 403 then cp402.val else (if a < 404 then cp403.val else cp404.val)))) else (if a < 409 then (if a < 407 then (if a < 406 then cp405.val else cp406.val) else (if a < 408 then cp407.val else cp408.val)) else (if a < 411 then (if a < 410 then cp409.val else cp410.val) else (if a < 412 then cp411.val else (if a < 413 then cp412.val else cp413.val)))))))) else (if a < 483 then (if a < 448 then (if a < 431 then (if a < 422 then (if a < 418 then (if a < 416 then (if a < 415 then cp414.val else cp415.val) else (if a < 417 then cp416.val else cp417.val)) else (if a < 420 then (if a < 419 then cp418.val else cp419.val) else (if a < 421 then cp420.val else cp421.val))) else (if a < 426 then (if a < 424 then (if a < 423 then cp422.val else cp423.val) else (if a < 425 then cp424.val else cp425.val)) else (if a < 428 then (if a < 427 then cp426.val else cp427.val) else (if a < 429 then cp428.val else (if a < 430 then cp429.val else cp430.val))))) else (if a < 439 then (if a < 435 then (if a < 433 then (if a < 432 then cp431.val else cp432.val) else (if a < 434 then cp433.val else cp434.val)) else (if a < 437 then (if a < 436 then cp435.val else cp436.val) else (if a < 438 then cp437.val else cp438.val))) else (if a < 443 then (if a < 441 then (if a < 440 then cp439.val else cp440.val) else (if a < 442 then cp441.val else cp442.val)) else (if a < 445 then (if a < 444 then cp443.val else cp444.val) else (if a < 446 then cp445.val else (if a < 447 then cp446.val else cp447.val)))))) else (if a < 465 then (if a < 456 then (if a < 452 then (if a < 450 then (if a < 449 then cp448.val else cp449.val) else (if a < 451 then cp450.val else cp451.val)) else (if a < 454 then (if a < 453 then cp452.val else cp453.val) else (if a < 455 then cp454.val else cp455.val))) else (if a < 460 then (if a < 458 then (if a < 457 then cp456.val else cp457.val) else (if a < 459 then cp458.val else cp459.val)) else (if a < 462 then (if a < 461 then cp460.val else cp461.val) else (if a < 463 then cp462.val else (if a < 464 then cp463.val else cp464.val))))) else (if a < 474 then (if a < 469 then (if a < 467 then (if a < 466 then cp465.val else cp466.val) else (if a < 468 then cp467.val else cp468.val)) else (if a < 471 then (if a < 470 then cp469.val else cp470.val) else (if a < 472 then cp471.val else (if a < 473 then cp472.val else cp473.val)))) else (if a < 478 then (if a < 476 then (if a < 475 then cp474.val else cp475.val) else (if a < 477 then cp476.val else cp477.val)) else (if a < 480 then (if a < 479 then cp478.val else cp479.val) else (if a < 481 then cp480.val else (if a < 482 then cp481.val else cp482.val))))))) else (if a < 517 then (if a < 500 then (if a < 491 then (if a < 487 then (if a < 485 then (if a < 484 then cp483.val else cp484.val) else (if a < 486 then cp485.val else cp486.val)) else (if a < 489 then (if a < 488 then cp487.val else cp488.val) else (if a < 490 then cp489.val else cp490.val))) else (if a < 495 then (if a < 493 then (if a < 492 then cp491.val else cp492.val) else (if a < 494 then cp493.val else cp494.val)) else (if a < 497 then (if a < 496 then cp495.val else cp496.val) else (if a < 498 then cp497.val else (if a < 499 then cp498.val else cp499.val))))) else (if a < 508 then (if a < 504 then (if a < 502 then (if a < 501 then cp500.val else cp501.val) else (if a < 503 then cp502.val else cp503.val)) else (if a < 506 then (if a < 505 then cp504.val else cp505.val) else (if a < 507 then cp506.val else cp507.val))) else (if a < 512 then (if a < 510 then (if a < 509 then cp508.val else cp509.val) else (if a < 511 then cp510.val else cp511.val)) else (if a < 514 then (if a < 513 then cp512.val else cp513.val) else (if a < 515 then cp514.val else (if a < 516 then cp515.val else cp516.val)))))) else (if a < 534 then (if a < 525 then (if a < 521 then (if a < 519 then (if a < 518 then cp517.val else cp518.val) else (if a < 520 then cp519.val else cp520.val)) else (if a < 523 then (if a < 522 then cp521.val else cp522.val) else (if a < 524 then cp523.val else cp524.val))) else (if a < 529 then (if a < 527 then (if a < 526 then cp525.val else cp526.val) else (if a < 528 then cp527.val else cp528.val)) else (if a < 531 then (if a < 530 then cp529.val else cp530.val) else (if a < 532 then cp531.val else (if a < 533 then cp532.val else cp533.val))))) else (if a < 543 then (if a < 538 then (if a < 536 then (if a < 535 then cp534.val else cp535.val) else (if a < 537 then cp536.val else cp537.val)) else (if a < 540 then (if a < 539 then cp538.val else cp539.val) else (if a < 541 then cp540.val else (if a < 542 then cp541.val else cp542.val)))) else (if a < 547 then (if a < 545 then (if a < 544 then cp543.val else cp544.val) else (if a < 546 then cp545.val else cp546.val)) else (if a < 549 then (if a < 548 then cp547.val else cp548.val) else (if a < 550 then cp549.val else (if a < 551 then cp550.val else cp551.val))))))))))


end Astra247824.Compact

/- Select the certificate for a normalized rank page. -/
namespace Astra247824.Compact

set_option maxRecDepth 32768 in
private theorem part0 (a : ℕ) (low : 0≤a) (high : a<16) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp0.property.symm
  · exact cp1.property.symm
  · exact cp2.property.symm
  · exact cp3.property.symm
  · exact cp4.property.symm
  · exact cp5.property.symm
  · exact cp6.property.symm
  · exact cp7.property.symm
  · exact cp8.property.symm
  · exact cp9.property.symm
  · exact cp10.property.symm
  · exact cp11.property.symm
  · exact cp12.property.symm
  · exact cp13.property.symm
  · exact cp14.property.symm
  · exact cp15.property.symm

set_option maxRecDepth 32768 in
private theorem part16 (a : ℕ) (low : 16≤a) (high : a<32) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp16.property.symm
  · exact cp17.property.symm
  · exact cp18.property.symm
  · exact cp19.property.symm
  · exact cp20.property.symm
  · exact cp21.property.symm
  · exact cp22.property.symm
  · exact cp23.property.symm
  · exact cp24.property.symm
  · exact cp25.property.symm
  · exact cp26.property.symm
  · exact cp27.property.symm
  · exact cp28.property.symm
  · exact cp29.property.symm
  · exact cp30.property.symm
  · exact cp31.property.symm

set_option maxRecDepth 32768 in
private theorem part32 (a : ℕ) (low : 32≤a) (high : a<48) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp32.property.symm
  · exact cp33.property.symm
  · exact cp34.property.symm
  · exact cp35.property.symm
  · exact cp36.property.symm
  · exact cp37.property.symm
  · exact cp38.property.symm
  · exact cp39.property.symm
  · exact cp40.property.symm
  · exact cp41.property.symm
  · exact cp42.property.symm
  · exact cp43.property.symm
  · exact cp44.property.symm
  · exact cp45.property.symm
  · exact cp46.property.symm
  · exact cp47.property.symm

set_option maxRecDepth 32768 in
private theorem part48 (a : ℕ) (low : 48≤a) (high : a<64) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp48.property.symm
  · exact cp49.property.symm
  · exact cp50.property.symm
  · exact cp51.property.symm
  · exact cp52.property.symm
  · exact cp53.property.symm
  · exact cp54.property.symm
  · exact cp55.property.symm
  · exact cp56.property.symm
  · exact cp57.property.symm
  · exact cp58.property.symm
  · exact cp59.property.symm
  · exact cp60.property.symm
  · exact cp61.property.symm
  · exact cp62.property.symm
  · exact cp63.property.symm

set_option maxRecDepth 32768 in
private theorem part64 (a : ℕ) (low : 64≤a) (high : a<80) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp64.property.symm
  · exact cp65.property.symm
  · exact cp66.property.symm
  · exact cp67.property.symm
  · exact cp68.property.symm
  · exact cp69.property.symm
  · exact cp70.property.symm
  · exact cp71.property.symm
  · exact cp72.property.symm
  · exact cp73.property.symm
  · exact cp74.property.symm
  · exact cp75.property.symm
  · exact cp76.property.symm
  · exact cp77.property.symm
  · exact cp78.property.symm
  · exact cp79.property.symm

set_option maxRecDepth 32768 in
private theorem part80 (a : ℕ) (low : 80≤a) (high : a<96) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp80.property.symm
  · exact cp81.property.symm
  · exact cp82.property.symm
  · exact cp83.property.symm
  · exact cp84.property.symm
  · exact cp85.property.symm
  · exact cp86.property.symm
  · exact cp87.property.symm
  · exact cp88.property.symm
  · exact cp89.property.symm
  · exact cp90.property.symm
  · exact cp91.property.symm
  · exact cp92.property.symm
  · exact cp93.property.symm
  · exact cp94.property.symm
  · exact cp95.property.symm

set_option maxRecDepth 32768 in
private theorem part96 (a : ℕ) (low : 96≤a) (high : a<112) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp96.property.symm
  · exact cp97.property.symm
  · exact cp98.property.symm
  · exact cp99.property.symm
  · exact cp100.property.symm
  · exact cp101.property.symm
  · exact cp102.property.symm
  · exact cp103.property.symm
  · exact cp104.property.symm
  · exact cp105.property.symm
  · exact cp106.property.symm
  · exact cp107.property.symm
  · exact cp108.property.symm
  · exact cp109.property.symm
  · exact cp110.property.symm
  · exact cp111.property.symm

set_option maxRecDepth 32768 in
private theorem part112 (a : ℕ) (low : 112≤a) (high : a<128) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp112.property.symm
  · exact cp113.property.symm
  · exact cp114.property.symm
  · exact cp115.property.symm
  · exact cp116.property.symm
  · exact cp117.property.symm
  · exact cp118.property.symm
  · exact cp119.property.symm
  · exact cp120.property.symm
  · exact cp121.property.symm
  · exact cp122.property.symm
  · exact cp123.property.symm
  · exact cp124.property.symm
  · exact cp125.property.symm
  · exact cp126.property.symm
  · exact cp127.property.symm

set_option maxRecDepth 32768 in
private theorem part128 (a : ℕ) (low : 128≤a) (high : a<144) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp128.property.symm
  · exact cp129.property.symm
  · exact cp130.property.symm
  · exact cp131.property.symm
  · exact cp132.property.symm
  · exact cp133.property.symm
  · exact cp134.property.symm
  · exact cp135.property.symm
  · exact cp136.property.symm
  · exact cp137.property.symm
  · exact cp138.property.symm
  · exact cp139.property.symm
  · exact cp140.property.symm
  · exact cp141.property.symm
  · exact cp142.property.symm
  · exact cp143.property.symm

set_option maxRecDepth 32768 in
private theorem part144 (a : ℕ) (low : 144≤a) (high : a<160) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp144.property.symm
  · exact cp145.property.symm
  · exact cp146.property.symm
  · exact cp147.property.symm
  · exact cp148.property.symm
  · exact cp149.property.symm
  · exact cp150.property.symm
  · exact cp151.property.symm
  · exact cp152.property.symm
  · exact cp153.property.symm
  · exact cp154.property.symm
  · exact cp155.property.symm
  · exact cp156.property.symm
  · exact cp157.property.symm
  · exact cp158.property.symm
  · exact cp159.property.symm

set_option maxRecDepth 32768 in
private theorem part160 (a : ℕ) (low : 160≤a) (high : a<176) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp160.property.symm
  · exact cp161.property.symm
  · exact cp162.property.symm
  · exact cp163.property.symm
  · exact cp164.property.symm
  · exact cp165.property.symm
  · exact cp166.property.symm
  · exact cp167.property.symm
  · exact cp168.property.symm
  · exact cp169.property.symm
  · exact cp170.property.symm
  · exact cp171.property.symm
  · exact cp172.property.symm
  · exact cp173.property.symm
  · exact cp174.property.symm
  · exact cp175.property.symm

set_option maxRecDepth 32768 in
private theorem part176 (a : ℕ) (low : 176≤a) (high : a<192) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp176.property.symm
  · exact cp177.property.symm
  · exact cp178.property.symm
  · exact cp179.property.symm
  · exact cp180.property.symm
  · exact cp181.property.symm
  · exact cp182.property.symm
  · exact cp183.property.symm
  · exact cp184.property.symm
  · exact cp185.property.symm
  · exact cp186.property.symm
  · exact cp187.property.symm
  · exact cp188.property.symm
  · exact cp189.property.symm
  · exact cp190.property.symm
  · exact cp191.property.symm

set_option maxRecDepth 32768 in
private theorem part192 (a : ℕ) (low : 192≤a) (high : a<208) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp192.property.symm
  · exact cp193.property.symm
  · exact cp194.property.symm
  · exact cp195.property.symm
  · exact cp196.property.symm
  · exact cp197.property.symm
  · exact cp198.property.symm
  · exact cp199.property.symm
  · exact cp200.property.symm
  · exact cp201.property.symm
  · exact cp202.property.symm
  · exact cp203.property.symm
  · exact cp204.property.symm
  · exact cp205.property.symm
  · exact cp206.property.symm
  · exact cp207.property.symm

set_option maxRecDepth 32768 in
private theorem part208 (a : ℕ) (low : 208≤a) (high : a<224) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp208.property.symm
  · exact cp209.property.symm
  · exact cp210.property.symm
  · exact cp211.property.symm
  · exact cp212.property.symm
  · exact cp213.property.symm
  · exact cp214.property.symm
  · exact cp215.property.symm
  · exact cp216.property.symm
  · exact cp217.property.symm
  · exact cp218.property.symm
  · exact cp219.property.symm
  · exact cp220.property.symm
  · exact cp221.property.symm
  · exact cp222.property.symm
  · exact cp223.property.symm

set_option maxRecDepth 32768 in
private theorem part224 (a : ℕ) (low : 224≤a) (high : a<240) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp224.property.symm
  · exact cp225.property.symm
  · exact cp226.property.symm
  · exact cp227.property.symm
  · exact cp228.property.symm
  · exact cp229.property.symm
  · exact cp230.property.symm
  · exact cp231.property.symm
  · exact cp232.property.symm
  · exact cp233.property.symm
  · exact cp234.property.symm
  · exact cp235.property.symm
  · exact cp236.property.symm
  · exact cp237.property.symm
  · exact cp238.property.symm
  · exact cp239.property.symm

set_option maxRecDepth 32768 in
private theorem part240 (a : ℕ) (low : 240≤a) (high : a<256) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp240.property.symm
  · exact cp241.property.symm
  · exact cp242.property.symm
  · exact cp243.property.symm
  · exact cp244.property.symm
  · exact cp245.property.symm
  · exact cp246.property.symm
  · exact cp247.property.symm
  · exact cp248.property.symm
  · exact cp249.property.symm
  · exact cp250.property.symm
  · exact cp251.property.symm
  · exact cp252.property.symm
  · exact cp253.property.symm
  · exact cp254.property.symm
  · exact cp255.property.symm

set_option maxRecDepth 32768 in
private theorem part256 (a : ℕ) (low : 256≤a) (high : a<272) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp256.property.symm
  · exact cp257.property.symm
  · exact cp258.property.symm
  · exact cp259.property.symm
  · exact cp260.property.symm
  · exact cp261.property.symm
  · exact cp262.property.symm
  · exact cp263.property.symm
  · exact cp264.property.symm
  · exact cp265.property.symm
  · exact cp266.property.symm
  · exact cp267.property.symm
  · exact cp268.property.symm
  · exact cp269.property.symm
  · exact cp270.property.symm
  · exact cp271.property.symm

set_option maxRecDepth 32768 in
private theorem part272 (a : ℕ) (low : 272≤a) (high : a<288) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp272.property.symm
  · exact cp273.property.symm
  · exact cp274.property.symm
  · exact cp275.property.symm
  · exact cp276.property.symm
  · exact cp277.property.symm
  · exact cp278.property.symm
  · exact cp279.property.symm
  · exact cp280.property.symm
  · exact cp281.property.symm
  · exact cp282.property.symm
  · exact cp283.property.symm
  · exact cp284.property.symm
  · exact cp285.property.symm
  · exact cp286.property.symm
  · exact cp287.property.symm

set_option maxRecDepth 32768 in
private theorem part288 (a : ℕ) (low : 288≤a) (high : a<304) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp288.property.symm
  · exact cp289.property.symm
  · exact cp290.property.symm
  · exact cp291.property.symm
  · exact cp292.property.symm
  · exact cp293.property.symm
  · exact cp294.property.symm
  · exact cp295.property.symm
  · exact cp296.property.symm
  · exact cp297.property.symm
  · exact cp298.property.symm
  · exact cp299.property.symm
  · exact cp300.property.symm
  · exact cp301.property.symm
  · exact cp302.property.symm
  · exact cp303.property.symm

set_option maxRecDepth 32768 in
private theorem part304 (a : ℕ) (low : 304≤a) (high : a<320) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp304.property.symm
  · exact cp305.property.symm
  · exact cp306.property.symm
  · exact cp307.property.symm
  · exact cp308.property.symm
  · exact cp309.property.symm
  · exact cp310.property.symm
  · exact cp311.property.symm
  · exact cp312.property.symm
  · exact cp313.property.symm
  · exact cp314.property.symm
  · exact cp315.property.symm
  · exact cp316.property.symm
  · exact cp317.property.symm
  · exact cp318.property.symm
  · exact cp319.property.symm

set_option maxRecDepth 32768 in
private theorem part320 (a : ℕ) (low : 320≤a) (high : a<336) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp320.property.symm
  · exact cp321.property.symm
  · exact cp322.property.symm
  · exact cp323.property.symm
  · exact cp324.property.symm
  · exact cp325.property.symm
  · exact cp326.property.symm
  · exact cp327.property.symm
  · exact cp328.property.symm
  · exact cp329.property.symm
  · exact cp330.property.symm
  · exact cp331.property.symm
  · exact cp332.property.symm
  · exact cp333.property.symm
  · exact cp334.property.symm
  · exact cp335.property.symm

set_option maxRecDepth 32768 in
private theorem part336 (a : ℕ) (low : 336≤a) (high : a<352) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp336.property.symm
  · exact cp337.property.symm
  · exact cp338.property.symm
  · exact cp339.property.symm
  · exact cp340.property.symm
  · exact cp341.property.symm
  · exact cp342.property.symm
  · exact cp343.property.symm
  · exact cp344.property.symm
  · exact cp345.property.symm
  · exact cp346.property.symm
  · exact cp347.property.symm
  · exact cp348.property.symm
  · exact cp349.property.symm
  · exact cp350.property.symm
  · exact cp351.property.symm

set_option maxRecDepth 32768 in
private theorem part352 (a : ℕ) (low : 352≤a) (high : a<368) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp352.property.symm
  · exact cp353.property.symm
  · exact cp354.property.symm
  · exact cp355.property.symm
  · exact cp356.property.symm
  · exact cp357.property.symm
  · exact cp358.property.symm
  · exact cp359.property.symm
  · exact cp360.property.symm
  · exact cp361.property.symm
  · exact cp362.property.symm
  · exact cp363.property.symm
  · exact cp364.property.symm
  · exact cp365.property.symm
  · exact cp366.property.symm
  · exact cp367.property.symm

set_option maxRecDepth 32768 in
private theorem part368 (a : ℕ) (low : 368≤a) (high : a<384) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp368.property.symm
  · exact cp369.property.symm
  · exact cp370.property.symm
  · exact cp371.property.symm
  · exact cp372.property.symm
  · exact cp373.property.symm
  · exact cp374.property.symm
  · exact cp375.property.symm
  · exact cp376.property.symm
  · exact cp377.property.symm
  · exact cp378.property.symm
  · exact cp379.property.symm
  · exact cp380.property.symm
  · exact cp381.property.symm
  · exact cp382.property.symm
  · exact cp383.property.symm

set_option maxRecDepth 32768 in
private theorem part384 (a : ℕ) (low : 384≤a) (high : a<400) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp384.property.symm
  · exact cp385.property.symm
  · exact cp386.property.symm
  · exact cp387.property.symm
  · exact cp388.property.symm
  · exact cp389.property.symm
  · exact cp390.property.symm
  · exact cp391.property.symm
  · exact cp392.property.symm
  · exact cp393.property.symm
  · exact cp394.property.symm
  · exact cp395.property.symm
  · exact cp396.property.symm
  · exact cp397.property.symm
  · exact cp398.property.symm
  · exact cp399.property.symm

set_option maxRecDepth 32768 in
private theorem part400 (a : ℕ) (low : 400≤a) (high : a<416) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp400.property.symm
  · exact cp401.property.symm
  · exact cp402.property.symm
  · exact cp403.property.symm
  · exact cp404.property.symm
  · exact cp405.property.symm
  · exact cp406.property.symm
  · exact cp407.property.symm
  · exact cp408.property.symm
  · exact cp409.property.symm
  · exact cp410.property.symm
  · exact cp411.property.symm
  · exact cp412.property.symm
  · exact cp413.property.symm
  · exact cp414.property.symm
  · exact cp415.property.symm

set_option maxRecDepth 32768 in
private theorem part416 (a : ℕ) (low : 416≤a) (high : a<432) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp416.property.symm
  · exact cp417.property.symm
  · exact cp418.property.symm
  · exact cp419.property.symm
  · exact cp420.property.symm
  · exact cp421.property.symm
  · exact cp422.property.symm
  · exact cp423.property.symm
  · exact cp424.property.symm
  · exact cp425.property.symm
  · exact cp426.property.symm
  · exact cp427.property.symm
  · exact cp428.property.symm
  · exact cp429.property.symm
  · exact cp430.property.symm
  · exact cp431.property.symm

set_option maxRecDepth 32768 in
private theorem part432 (a : ℕ) (low : 432≤a) (high : a<448) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp432.property.symm
  · exact cp433.property.symm
  · exact cp434.property.symm
  · exact cp435.property.symm
  · exact cp436.property.symm
  · exact cp437.property.symm
  · exact cp438.property.symm
  · exact cp439.property.symm
  · exact cp440.property.symm
  · exact cp441.property.symm
  · exact cp442.property.symm
  · exact cp443.property.symm
  · exact cp444.property.symm
  · exact cp445.property.symm
  · exact cp446.property.symm
  · exact cp447.property.symm

set_option maxRecDepth 32768 in
private theorem part448 (a : ℕ) (low : 448≤a) (high : a<464) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp448.property.symm
  · exact cp449.property.symm
  · exact cp450.property.symm
  · exact cp451.property.symm
  · exact cp452.property.symm
  · exact cp453.property.symm
  · exact cp454.property.symm
  · exact cp455.property.symm
  · exact cp456.property.symm
  · exact cp457.property.symm
  · exact cp458.property.symm
  · exact cp459.property.symm
  · exact cp460.property.symm
  · exact cp461.property.symm
  · exact cp462.property.symm
  · exact cp463.property.symm

set_option maxRecDepth 32768 in
private theorem part464 (a : ℕ) (low : 464≤a) (high : a<480) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp464.property.symm
  · exact cp465.property.symm
  · exact cp466.property.symm
  · exact cp467.property.symm
  · exact cp468.property.symm
  · exact cp469.property.symm
  · exact cp470.property.symm
  · exact cp471.property.symm
  · exact cp472.property.symm
  · exact cp473.property.symm
  · exact cp474.property.symm
  · exact cp475.property.symm
  · exact cp476.property.symm
  · exact cp477.property.symm
  · exact cp478.property.symm
  · exact cp479.property.symm

set_option maxRecDepth 32768 in
private theorem part480 (a : ℕ) (low : 480≤a) (high : a<496) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp480.property.symm
  · exact cp481.property.symm
  · exact cp482.property.symm
  · exact cp483.property.symm
  · exact cp484.property.symm
  · exact cp485.property.symm
  · exact cp486.property.symm
  · exact cp487.property.symm
  · exact cp488.property.symm
  · exact cp489.property.symm
  · exact cp490.property.symm
  · exact cp491.property.symm
  · exact cp492.property.symm
  · exact cp493.property.symm
  · exact cp494.property.symm
  · exact cp495.property.symm

set_option maxRecDepth 32768 in
private theorem part496 (a : ℕ) (low : 496≤a) (high : a<512) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp496.property.symm
  · exact cp497.property.symm
  · exact cp498.property.symm
  · exact cp499.property.symm
  · exact cp500.property.symm
  · exact cp501.property.symm
  · exact cp502.property.symm
  · exact cp503.property.symm
  · exact cp504.property.symm
  · exact cp505.property.symm
  · exact cp506.property.symm
  · exact cp507.property.symm
  · exact cp508.property.symm
  · exact cp509.property.symm
  · exact cp510.property.symm
  · exact cp511.property.symm

set_option maxRecDepth 32768 in
private theorem part512 (a : ℕ) (low : 512≤a) (high : a<528) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp512.property.symm
  · exact cp513.property.symm
  · exact cp514.property.symm
  · exact cp515.property.symm
  · exact cp516.property.symm
  · exact cp517.property.symm
  · exact cp518.property.symm
  · exact cp519.property.symm
  · exact cp520.property.symm
  · exact cp521.property.symm
  · exact cp522.property.symm
  · exact cp523.property.symm
  · exact cp524.property.symm
  · exact cp525.property.symm
  · exact cp526.property.symm
  · exact cp527.property.symm

set_option maxRecDepth 32768 in
private theorem part528 (a : ℕ) (low : 528≤a) (high : a<544) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp528.property.symm
  · exact cp529.property.symm
  · exact cp530.property.symm
  · exact cp531.property.symm
  · exact cp532.property.symm
  · exact cp533.property.symm
  · exact cp534.property.symm
  · exact cp535.property.symm
  · exact cp536.property.symm
  · exact cp537.property.symm
  · exact cp538.property.symm
  · exact cp539.property.symm
  · exact cp540.property.symm
  · exact cp541.property.symm
  · exact cp542.property.symm
  · exact cp543.property.symm

set_option maxRecDepth 32768 in
private theorem part544 (a : ℕ) (low : 544≤a) (high : a<552) :
    rankPage a = computedPage a := by
  interval_cases a
  · exact cp544.property.symm
  · exact cp545.property.symm
  · exact cp546.property.symm
  · exact cp547.property.symm
  · exact cp548.property.symm
  · exact cp549.property.symm
  · exact cp550.property.symm
  · exact cp551.property.symm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem rankPage_eq (a : ℕ) (ha : a<552) : rankPage a = computedPage a := by
  by_cases h272 : a<272
  · by_cases h128 : a<128
    · by_cases h64 : a<64
      · by_cases h32 : a<32
        · by_cases h16 : a<16
          · exact part0 a (by omega) (by omega)
          · exact part16 a (by omega) (by omega)
        · by_cases h48 : a<48
          · exact part32 a (by omega) (by omega)
          · exact part48 a (by omega) (by omega)
      · by_cases h96 : a<96
        · by_cases h80 : a<80
          · exact part64 a (by omega) (by omega)
          · exact part80 a (by omega) (by omega)
        · by_cases h112 : a<112
          · exact part96 a (by omega) (by omega)
          · exact part112 a (by omega) (by omega)
    · by_cases h192 : a<192
      · by_cases h160 : a<160
        · by_cases h144 : a<144
          · exact part128 a (by omega) (by omega)
          · exact part144 a (by omega) (by omega)
        · by_cases h176 : a<176
          · exact part160 a (by omega) (by omega)
          · exact part176 a (by omega) (by omega)
      · by_cases h224 : a<224
        · by_cases h208 : a<208
          · exact part192 a (by omega) (by omega)
          · exact part208 a (by omega) (by omega)
        · by_cases h240 : a<240
          · exact part224 a (by omega) (by omega)
          · by_cases h256 : a<256
            · exact part240 a (by omega) (by omega)
            · exact part256 a (by omega) (by omega)
  · by_cases h416 : a<416
    · by_cases h336 : a<336
      · by_cases h304 : a<304
        · by_cases h288 : a<288
          · exact part272 a (by omega) (by omega)
          · exact part288 a (by omega) (by omega)
        · by_cases h320 : a<320
          · exact part304 a (by omega) (by omega)
          · exact part320 a (by omega) (by omega)
      · by_cases h368 : a<368
        · by_cases h352 : a<352
          · exact part336 a (by omega) (by omega)
          · exact part352 a (by omega) (by omega)
        · by_cases h384 : a<384
          · exact part368 a (by omega) (by omega)
          · by_cases h400 : a<400
            · exact part384 a (by omega) (by omega)
            · exact part400 a (by omega) (by omega)
    · by_cases h480 : a<480
      · by_cases h448 : a<448
        · by_cases h432 : a<432
          · exact part416 a (by omega) (by omega)
          · exact part432 a (by omega) (by omega)
        · by_cases h464 : a<464
          · exact part448 a (by omega) (by omega)
          · exact part464 a (by omega) (by omega)
      · by_cases h512 : a<512
        · by_cases h496 : a<496
          · exact part480 a (by omega) (by omega)
          · exact part496 a (by omega) (by omega)
        · by_cases h528 : a<528
          · exact part512 a (by omega) (by omega)
          · by_cases h544 : a<544
            · exact part528 a (by omega) (by omega)
            · exact part544 a (by omega) (by omega)

end Astra247824.Compact

/- A full prime-count oracle from the segmented prime masks and page boundary counts. -/
namespace Astra247824.Compact
open Astra247824.GlobalRank Finset

private def okBase (a : ℕ) : Bool := a≥552 ||
  (decide (pageBase a < 700000) &&
   (a≥551 || pageBase (a+1) == lane (rankPage a) 8191))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
private theorem baseChecks : allFrom okBase 10 0 = true := by decide +kernel

private theorem baseEntry (a : ℕ) (ha : a<552) : pageBase a < 700000 ∧
    (a≥551 ∨ pageBase (a+1) = lane (rankPage a) 8191) := by
  have h := allFrom_at baseChecks (Nat.zero_le a) (show a<0+2^10 by omega)
  simpa only [okBase, show ¬a≥552 by omega, decide_false, Bool.false_or,
    Bool.and_eq_true_iff, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] using h

private theorem page_prefix (a j : ℕ) (ha : a<552) (hj : j<8192) :
    lane (rankPage a) j = pageBase a + bitPrefix (pageMask a) (2*(j+1)) := by
  have small := (baseEntry a ha).1
  rw [rankPage_eq a ha, computedPage, makePage_spec _ _ _ (by norm_num <;> omega),
    lane_packDigits _ _ _ j (by norm_num <;> omega)]
  intro i hi
  have c := Nat.count_le (p:=fun p => (pageMask a).testBit p=true) (n:=2*(i+1))
  change pageBase a + Nat.count (fun p => (pageMask a).testBit p=true) (2*(i+1)) < 1048576
  norm_num at hi
  omega

private theorem prefix_primes (a len : ℕ) (hsmall : len≤16384) (endpt : 16384*a+len≤9041344) :
    bitPrefix (pageMask a) len = Nat.count (fun i => (16384*a+i).Prime) len := by
  simp only [bitPrefix, Nat.count_eq_card_filter_range]
  apply congrArg Finset.card
  apply filter_congr
  intro i hi
  have inside := mem_range.mp hi
  exact pageMask_bit a i (by omega) (by omega)

private theorem base_count (a : ℕ) (ha : a<552) :
    pageBase a = Nat.count Nat.Prime (16384*a) := by
  induction a with
  | zero => decide +kernel
  | succ a ih =>
    have next := (baseEntry a (by omega)).2.resolve_left (by omega)
    rw [next, page_prefix a 8191 (by omega) (by decide), ih (by omega),
      Nat.mul_succ 16384 a, Nat.count_add]
    apply congrArg (Nat.count Nat.Prime (16384*a) + ·)
    exact prefix_primes a 16384 (by decide) (by omega)

def rankOdd (k : ℕ) := lane (rankPage (k/8192)) (k%8192)

theorem rankOdd_correct (k : ℕ) (hk : 2*k+1≤9041343) :
    rankOdd k = Nat.primeCounting (2*k+1) := by
  let a := k/8192
  let j := k%8192
  have ha : a<552 := by dsimp [a]; omega
  have hj : j<8192 := by dsimp [j]; omega
  have split : 2*k+1+1 = 16384*a + 2*(j+1) := by dsimp [a,j]; omega
  change lane (rankPage a) j = Nat.count Nat.Prime (2*k+1+1)
  rw [page_prefix _ _ ha hj, base_count _ ha, split, Nat.count_add]
  apply congrArg (Nat.count Nat.Prime (16384*a) + ·)
  exact prefix_primes a _ (by omega) (by omega)

end Astra247824.Compact

/- Dense page selector backed by the procedural sieve. -/
namespace Astra247824.DenseRank
abbrev rankPage := Astra247824.Compact.rankPage
end Astra247824.DenseRank

/- Look up a prime-count rank at either an even or an odd endpoint. -/
namespace Astra247824.DenseRank
/- Each packed digit is an inclusive rank at the odd argument 2*k+1. -/
def oddRank (k : ℕ) : ℕ :=
  (rankPage (k/8192) >>> (20*(k%8192))) % 2^20

/- Inclusive rank at an arbitrary argument. Only the exceptional even prime
2 needs special handling. -/
def denseRank (n : ℕ) := if n<3 then n/2 else oddRank ((n-1)/2)

theorem primeCounting_odd (n : ℕ) (hn : 3≤n) :
    Nat.primeCounting n = Nat.primeCounting (2*((n-1)/2)+1) := by
  let k := (n-1)/2
  change Nat.primeCounting n = Nat.primeCounting (2*k+1)
  have either : n=2*k+1 ∨ n=2*k+2 := by dsimp [k]; omega
  rcases either with single | even
  · rw [single]
  · rw [even]
    change Nat.count Nat.Prime ((2*k+2)+1) = Nat.count Nat.Prime (2*k+2)
    apply Nat.count_succ_eq_count_iff.mpr
    rw [show 2*k+2 = 2*(k+1) by omega, Nat.prime_mul_iff]
    omega

end Astra247824.DenseRank

/- The page-based rank oracle agrees with Mathlib throughout the required range. -/
namespace Astra247824.DenseRank
theorem denseRank_correct {n : ℕ} (hn : n≤9041343) : denseRank n=Nat.primeCounting n := by
  by_cases tiny : n<3
  · interval_cases n <;> decide +kernel
  · rw [denseRank, if_neg tiny, primeCounting_odd n (by omega)]
    exact Astra247824.Compact.rankOdd_correct ((n-1)/2) (by omega)
end Astra247824.DenseRank

/- Certified indexed lookup for every prime at the cutoff. Each prime occupies sixteen bits. -/

namespace Astra247824.Table

private def row : ℕ → ℕ
  | 0 => 0x2cf02c502bd02b302ab02a502a102950293028d0287028302810277026b02690265025f025902570251024b0241023b02390233022d0223021d020b020901fd01f701f301eb01e701df01d301cf01cd01c901c101bb01b701b101af01a501a301990191018d0185017f017b0175016f01670161015d015b0151014b013d0139013701330125011b01190115010f010d0107010100fb00f100ef00e900e500e300df00d300c700c500c100bf00b500b300ad00a700a3009d00970095008b00890083007f0071006d006b00670065006100590053004f004900470043003d003b0035002f002b00290025001f001d001700130011000d000b0007000500030002
  | 1 => 0x653064d064906470641063d062f062b0623061f06170611060d060705fb05f305e705db05d505d105cf05cb05c905bf05b305ad05ab05a7059f059905950593058f058105770565055d05570551052f05290527051b051705150511050b0509050304ff04fd04eb04e104d504cf04cd04c704c104bd04b104a904a3049d0493048b0481047f04690463045d0455044f044904450443043f042d04270425041b0419040f0409040703fd03fb03f503f103e503df03d703d103cb03c703b903b303ad03a903a10397038f038b037703730371036d035f035b035903550347033d033b03370335032b0329031d03130305030102f902f502ef02e702e302dd02d7
  | 2 => 0xa610a570a490a3d0a390a310a210a1f0a1309fd09f709f509ef09eb09e309d909c709ad09a909a3099b098f0989098509770971096b095f09590955094f094d094909430935092f092b09250923091d0907090508f908f508ef08e908e108dd08db08cb08c308bf08bd08ad08a5089f089b088308710869085f085d0859085308510841083f083308290827082308210815080f080507f707ed07eb07e107db07d307cf07cd07c907c307bb07b5079f079d078d078b07790773076d0761075707550751074f074b074507370727071f0713070906fd06fb06f706f106df06d906d306cd06c506bb06b906ad06a306a1069d06850683067f06790665065b0655
  | 3 => 0xe570e4b0e3b0e350e2f0e270e210e1d0e170e090dff0dfd0df30de70de50ddb0dd50dd30dcd0dc90dc70dbd0db70dab0da30d8d0d8b0d870d850d810d790d690d550d4f0d3f0d3d0d2d0d2b0d210d1f0d130d0f0d030d010cfb0cf70cf10ceb0ce50ce30cc70cbb0cb90cb50cb30c9d0c950c910c890c830c770c730c6d0c610c5f0c5b0c410c310c2f0c250c110c0b0c070bfb0bf50be90be10bdd0bcf0bcb0bc30bb90bb70b9b0b990b930b8d0b890b7b0b6f0b650b5d0b570b510b470b3f0b2d0b290b230b1b0b150b110b030af30af10aed0ae70ae50ad90acf0ac10abd0ab50aab0aa90a9f0a990a970a930a8b0a850a810a7f0a7b0a750a6f0a670a63
  | 4 => 0x128f127d127912731271125f12531247124112371231122b12291223121f121d120d11fb11f511ef11e711d711d111c511c311ab11a711a511a1119b118d11831181116f11691163115f1159114711451139112d11271115110b110510fd10f310f110e710c910c110bb10b110af10a510a3109d1093109110871085107b1079107310691051103f103d1039102b10251021101f100f10030ffd0ffb0fef0fe90fd90fd30fd10fbb0fb50fb30fad0fa70fa30fa10f950f7f0f6b0f670f5b0f590f530f4f0f4d0f470f430f310f290f250f170f0d0f0b0f070ef90eef0eed0edb0ed50ed10ec30eb90eb70eb10e9b0e950e8f0e870e7d0e750e710e6b0e5d0e59
  | 5 => 0x16d916d316cf16c316bd16b516af16a9169f169716931675166f166d16691655164f1645163d163916331625161b161916151613160f1609160715f715d715cd15c515c115bb15b5159b15971591158f1583157f157d156b15671565155f154915431541153d1537152b15291525151f15171511150b150514e714e314d514cb14bd14b714b114a1149f1499148d14751471146f146b1459144d1445143b1433142f1421141b13ff13f913f313ed13eb13df13d913d513c313bb13af139f139d13931391138b13871381137b136d13691367135d1357134f1349134513431337132d13271319130d130712fd12df12d112cd12c112bf12b912b512b312af1297
  | 6 => 0x1b3b1b371b311b2f1b251b231b051aff1afb1af31ae31ad71ad51acf1ac91ab91ab11aad1aab1aa71a931a891a871a7d1a7b1a6b1a691a511a4d1a3f1a351a2f1a2d1a231a211a171a111a051a0319fd19ed19db19cf19c719b519b119ab19a919a319991997199319811979195b19511949194519331931191b191518fd18f518eb18e518df18d918d718d118c718c118b918b318ad18a7189d189b188f1885187f187d1877187118671855184d18491843183b18371835181d1813180717ff17f517f317e917e117d517cb17c917bf17b917b317a5179f179b1795178d177b17771763175d1741173317271723170f170916f916f716ed16eb16e516e116db
  | 7 => 0x1fe11fd31fbb1fb51faf1fa51f9d1f991f971f911f851f7b1f751f671f511f4b1f491f391f1b1f0f1f0d1f011efd1ef71eef1ee31edd1ecb1ec71ec51ec11ebb1ead1ea11e951e8f1e891e711e6d1e4f1e4d1e491e3d1e2f1e2b1e251e171e131e0b1e071e011df91df51de11ddb1dd71dc51db71db31da71da51d9f1d991d951d891d871d7d1d7b1d751d711d691d631d5d1d531d4b1d411d3f1d391d351d231d211d1b1d091cf91cf31ce11cc91cb71cb51ca51ca31c991c8d1c8b1c811c731c551c4f1c4b1c451c3d1c331c2d1c2b1c271c191c131c091bf71bef1bd91bd71bd11bc51bbf1ba71b9d1b911b831b7f1b731b6b1b651b591b551b4f1b471b41
  | 8 => 0x245f244d24432441243d242924192417240b240523f923f323ef23e323dd23d523c923c523bf23b123ad23a72395238f2383236b2363235923532351234523352333232f23292327230b2309230322f722ed22e522e122db22bd22b722a3229f229d229122872285227f2275227322672263224f224b22392231222b22252221221b220f2209220321fb21f521f121e921e521dd21d721c721c121b521b321af21a1219721952185217d2173215f215b2159214f2149214121352113210d20ff20fb20ef20ed20e720e320c520c320b920b120ab20a12089207d2077206920652063205f2051204d20472033202d20292027201d201b20111fff1ff31feb1fe7
  | 9 => 0x28db28d928d528c128bd28bb289f28972881287528672861285d285b28512849283f283d28312821281f281b2813280d2807280327ef27e327d127c527c127b927b327af27a7279d279b2795277f27772773276d276b275f27552753274d273727352719271726f526ef26dd26d526cb26c926c326b326ad269f269b268f26832681267b266f2669266526592653264b263f263b2635262926272615260f260b260525f925f725e125d925cf25cd25bd25b125ab259f259d25972593258d25812573254f254b2543253d25312527251925132507250124fb24f724f524df24dd24d924d724cd24cb24c524bb24b524af24a1249b2485247f247d2479246b2467
  | 10 => 0x2dd32dc72dc52db52db32da92da12d9d2d892d712d652d612d4d2d492d432d3b2d1f2d1d2d072cff2cef2ce92ce32ce12cdb2ccf2ccb2cb72cb32cad2c9f2c932c872c812c772c692c592c572c412c392c352c2f2c232c172c0f2c092bfd2bf92bf32beb2be72bcd2bbd2ba92ba52ba32b992b972b8d2b7b2b6f2b6d2b692b552b4f2b4b2b3f2b3d2b332b312b272b132afb2af12aeb2ae32add2acd2ac52abb2ab92a9d2a972a8b2a892a832a732a6d2a6b2a652a5f2a552a4f2a2f2a252a1d2a132a0129f329ed29e929e329d729d529c329bf29ab29a729a1299b298f298729832975296f29692965295d2947293f2923292129112905290328f728ed28df
  | 11 => 0x326b3263325d325932353229321d32173215320931ff31f731ed31db31d531c731c331b131a9319f31993191317f3173316d31673161315d314b314531433139312d3127312131193109310330fd30fb30ef30e530df30d730d130cb30c730bf30b930a930a3309530913085307d307930713067305b30593055303b303730293023300d30012ff92ff52fed2fe72fdd2fdb2fd12fcf2fc32fb32fab2fa52f832f812f7d2f752f6f2f572f512f4d2f4b2f452f412f292f272f112f0b2f092f052eeb2ee72ed32ecd2ec32ec12eb72eb12ea52ea32e9d2e972e932e852e7f2e792e6f2e5b2e572e3f2e392e372e332e2d2e252e1f2e192e0d2e072e032e012ddf
  | 12 => 0x373f371b37073703370136f736e936e336d136cd36bb36b936af36ad368f368b366d366b366136593653364f364d363b363736353631362336113607360535ef35e735dd35d535c335bf35bd35b735a1359b3599358f358d3581357d357b35773571356f356535513541353b3533352d351d3517350934ff34f134e134d334c934bb34af34a5349d34973491348b3481346d346934633457345534453437341b34193413340f340133fd33f133eb33d333cb33c133b933ad33a333a13383337f33793373336b3367335f335b334733413335332f332b3325330732f932f332ed32e932d132cf32cb32c932b732b332ad32a7329f3299328d327b32773275326f
  | 13 => 0x3be33be13bd73bd13bcb3bc33bb93bb73bad3ba73ba53b9f3b9b3b893b813b7b3b713b5f3b593b533b453b393b2d3b233b213b1b3b113b033afd3af33aeb3ae53ae13ad53acd3ab73aa93aa53a873a793a6d3a673a633a5b3a513a4b3a313a2b3a273a1f3a153a133a0339fb39ef39eb39e539dd39cd39bf39bb39b339af39a739a1399b39953991398b3983397d3979396b395b394d3941393d392f392939253923391d390138ff38e338e138dd38d738d538cf38c938c538b738a73899388f387d3871386f3865385f38573853384b38473841383538333821380b380537f737f337f137df37d537c937ab37a937a3378d377f37753761375d374f37493745
  | 14 => 0x40db40bd40b740b140a940a340914087406d40674061405d40454043403f4031402b40254021401b3ffd3ff13feb3fe93fdd3fd33fcd3fbf3fad3f913f8b3f7d3f793f673f653f5f3f593f413f3d3f3b3f373f0d3f0b3eff3eef3ee73ee13edb3ed73ec93ec53ec33ebf3ebd3eb93ea13e873e813e773e653e633e573e413e333e2f3e293e233e1d3e113e0f3e093e053df33dcf3dc93dc13dbb3db53daf3dab3d9d3d973d913d853d7b3d793d753d733d6f3d433d3f3d373d333d2d3d213d1f3d1b3d193d0d3d033cf73cf13cdf3cdd3cd13cc73cbf3cb53ca73c973c893c853c713c6b3c653c5b3c533c4f3c433c353c293c1f3c173c113c0d3c013bff3bf5
  | 15 => 0x45c745bb45af45ad45a3458f457f457d4577456145554553454945414531452b45134511450544fb44f944db44d744c944bf44bd44ad44ab44a544a1448f4483446f4465445944534451444b4445443f443b442944234417440b440943f943f143ed43eb43e743e143cf43c743bd43b543af43a943a54393438d438b43694357434f43394337433343274325431f430f430742f142e342dd42d342cb42c542b5429d42974291428942854283427d42734261425b425542534243422f42294223421f42194207420541f941f341ef41e741cb41bf41bd41b741ab4193417b4177416b41654159413f413b41354133412141154111410b410940f940f740eb40df
  | 16 => 0x4aef4aed4adb4ad54ac54ac34ab14a8f4a894a874a814a7d4a6b4a5d4a574a454a414a394a234a1d4a0f4a0349e749e549e149df49d349b549ab49974973496d4969496349554945493d4937492b491f4919490d490348f748ef48e548cd48b948a1489b48974879486d486b485b485948554847483d4831481d48194813480b4807480147fb47ed47e147dd47cb47c347bf47b147a54799478947874783477d4771476f475d4751474d474b47394735472f472947234717470f470546f946e546df46d546d346cf46c946c746b146a9469d468d468b4681467f467b4679465d46454643463d4639463346274625461346094603460145f745f545ef45e345d9
  | 17 => 0x4fa94fa54f914f874f854f814f7b4f754f6d4f674f634f494f3f4f2d4f254f194f094f074efb4ee94ed74ed14ecd4ec14eb54eb34eaf4ea14e9b4e954e914e8b4e854e794e674e5f4e534e4f4e3d4e374e354e2b4e1d4e194e174e0b4e054dfb4df94ded4de14dd74dcf4dc94db34db14d9b4d954d8d4d834d814d6b4d654d594d514d414d334d2f4d294d274d1b4d0f4d054cfd4cf34cf14ce74ce14ccd4c994c934c8d4c7f4c794c734c674c614c574c554c4b4c334c2d4c214c1b4c154c0f4c0d4c074c014bf74bf14be94be54be34bdf4bdd4bd94bcb4bbf4bbb4bb54bb34bad4b854b774b6d4b654b594b494b434b3b4b314b254b1f4b134b0d4b0b4b07
  | 18 => 0x549d5491548f5471546d546b5461545f5455545354495441543b54375435541954135411540d53ff53fb53f553f353ef53e953db53b953ab539f53995395538f5387538353815363535d534b5347534553415323531d531552ff52eb52e552db52c952c752c352bb52b152ab52a5529d5297529352815273526d5261524b524552435227521f521b521952155213520951f751f551e351df51d351cb51c151b951a751a351a15197518f5189517951715149514751355125512351175111510d510b510750fb50ef50ed50e350d550c950b750a1509f5093508350775071505350475045503f50355029501d501b50034fff4ffd4fdb4fd94fcf4fbb4fb74faf
  | 19 => 0x599f59995989597b5975595d5957594d594b59455921591b5917590358ff58f958f158df58d558d358c758c158bd58b558ab58a958a35897588d587b5873586f586d585d585b5855582d582b58275815580f580d580357ef57e557d357d157c557b557af57a957a15789577d5777576d5761575f574d57475723571f5713570b57075705570156ff56f356e756d556b156ad569b568f568d5689568356755671566b565f565d564d564b563f56395633562f562356175615560f560b55fd55f355ed55e755d955c955b755b155a9559755855579556f55675563555b5551554f553d5539552b5527551b550d550754fd54f754eb54e954df54d154c554b354a9
  | 20 => 0x5e495e455e395e315e2d5e2b5e275e215e1b5e135e0d5e075dfd5df15deb5ddd5dd75dd35dc75dc15db95dad5da95da35d955d795d6d5d675d655d5b5d555d4f5d475d415d3d5d315d195d175d135d0b5d055cf95ced5cdd5cd75cd15cc95cc35cbf5cbd5ca75c895c875c7d5c775c755c6f5c515c4d5c4b5c475c395c335c2f5c295c1d5c0f5c0b5c095c055bfd5bf35bf15beb5bd55bc95bb15ba35b975b875b795b675b4b5b495b3d5b2b5b255b1f5b195b0f5b015afd5afb5aef5ae55ad35abb5aa95aa35aa15a9d5a955a855a7f5a775a675a5b5a4d5a3b5a2f5a295a1f5a175a135a115a0d5a0159ff59f559f359ed59e959e359db59d159bd59b359b1
  | 21 => 0x63eb63e963d963c563c163b3637f637d63776371636d6367635f634f63436341632f631d6317630d630562ff62fb62e962dd62db62d762d562ad62a5629f629b6295628d62836265625f62536251624b6241623b62276221621d6217620961ff61f161e161cd61c961c761b5619d61936191618b61876179616f615b61576155614b6139612d611b6113610f610960f560e960df60d960cd60bf60bb60ad609d608560796073606b6065605f60536037602f602360115ffb5fe75fe35fd55fcf5fc55fbd5fb35fa15f995f955f7b5f775f655f635f5d5f575f475f3b5f355f335f275f115f095efd5ed95ebb5eb75eaf5ea55e9f5e8b5e855e755e735e695e57
  | 22 => 0x68d768d168c568bd68b1689f689968876871686b68696863685d68596857684d684b6845683f683b6839682d681768116809680367e567df67cd67c167bd67ab6791678567816779676f675b67516745673f673767316727671f67196713670366f566eb66e366d166cd66c566b966b5669b66976695668b6689667d66736661665b664d66476641663b66316629661d6607660165ff65fb65f365e365c565b965ad65a565a16593658f658d657d6571655f65576553654d654b653f6539652f65216511650b64f964f764f164db64c964c764c164ab64a3649f6493648d648564756467645d644f644964436439642b64276421641564096403640163f563ef
  | 23 => 0x6e156e036df76ddb6dcf6dcd6dc36dc16db76db16da56d996d936d7f6d7b6d736d616d5d6d4f6d3f6d396d316d2b6d276d256d0f6d0d6cfd6cf56ceb6ccb6cc76cb36caf6ca96ca16c9b6c976c916c8f6c836c7d6c776c736c676c656c5f6c5b6c596c556c356c316c2b6c296c196c056bff6bef6be16bdb6bbf6bbd6b9f6b956b936b896b876b756b5f6b596b576b416b396b2d6b276b236b116b0f6b056ae76ae16ac96ac16aa36a936a916a8d6a876a7b6a756a696a676a4b6a3d6a376a2b6a0769f769e569e369df69d369c569c169bb69b569b369a36997698969836971696b6965694f694969476943692f69296917690d690b690168ff68ef68ed68e1
  | 24 => 0x730372fd72f572ef72e372d972d772cd72cb72c772b372a3729b7295728f727f72777271726772557243723b722f7225721972177211720771fb71f571ef71e171db71d171cb71c971c371ad71957187718371697163715f715d71597151713371217115710570ff70f970ed70e570cf70c770c370bb70ab70a57091708d708770797075706370577051704f703970337027701f7019700f6ffd6ff76ff56ff16fe96fe36fd76fd36fcd6fcb6fbf6fbb6fb56faf6fa36f9d6f9b6f8f6f856f836f7d6f796f656f616f536f4d6f3d6f2f6f1f6f176f116f0d6efb6ef96ef36ee96ee36ebf6ebd6e9f6e956e936e896e816e7b6e776e756e456e3b6e336e296e17
  | 25 => 0x788b7885788378797877786d786178597853783d7835782b7825780777f977f377ef77e977e177d577cf77c577b977b377ad77a777817771775f775d7759774b77417735772d7721771d771b7705770376f176df76db76c376b776b5769f768b76857673766f766976637655763f763d7633762d7621760f760375fb75f575eb75e575d975d175bb75b975b575a775a1759d75977591758b75897577756b755f754d753d753b7525751f750774fb74e774e174dd74b974b774b174ab74a7749b748d7489747b746b745d7441743f7439742d741b741573f373e773e573df73c973c173bd73ab739f7393738d73857381737f7361735b7357733d732b7321730d
  | 26 => 0x7dd57dcb7dbf7dbd7db77dad7d9f7d8f7d8d7d777d757d637d597d537d4d7d457d3f7d3b7d397d337d1d7d1b7d097d037cf77ced7ce57cdb7cd57ca37c937c8b7c817c737c697c677c497c377c317c1b7c197c077bfd7bf17bef7beb7be97bd37bc77bb37baf7ba97ba17b9b7b8b7b777b717b5f7b557b4f7b3b7b377b357b2b7b1d7b197b177b017af97af57aed7aa57aa17a9f7a9b7a937a7d7a697a657a5f7a597a577a4b7a2d7a277a237a1b7a157a117a0f7a0579ff79f779f379d979d579cf79cd79c979b779b179af79ab79a379937991797379697967795d7957794b793f7939792b79257907790178fb78e578dd78d978d378bf78ad78a178977895
  | 27 => 0x82c782bd82b582b1829382858281827b826f8261824f824982458243823f823382318225821f82158209820781df81c781bb81b381af81a7819d819b8189817f817d815f815981538143813b8131812f811d8119810d810580ff80f580e780e180db80d780cb80c980bd80ad80ab80a58095808f808d80778065804b80478041803f80238021801d8015800f800b80037fed7fcf7fcd7fc97fc37fb57faf7f8d7f877f797f6d7f637f617f5b7f4b7f437f3d7f397f337f317f197f157f137efb7ef77ef17eeb7edf7ed37ebb7eb97ead7ea77e9d7e9b7e917e7d7e797e737e717e6b7e677e617e557e477e437e417e357e2f7e2b7e297e057e017dfb7ded7de9
  | 28 => 0x87c587bb87b387a987a1878f8785877f87778771876b875b875987478735872f872b871f871d871786f586ef86e986d786d186cf86c586c386b786b386a786a586998687867d86758663864d8641863f8639862f86218617860f860985ff85fd85f985eb85e185db85d585d385cd85b785a985a585a38587857b856f856d8563855d8551854f854b850d850984f784f184ef84e384cd84af84a984958491848b8483847784658461844f84478441843b8425842384138411840583ff83ed83e983e783dd83d783d583cb83b983b183a7838f836f83698365835d835783538351834d8341833f83358333832d83298321831b830b82fd82f982f182df82d582cf
  | 29 => 0x8d418d378d298d238d0d8d0b8d018cf38ce98ce38cdd8cc58cb18cad8cab8ca78c9f8c998c8f8c898c818c7b8c6f8c5d8c538c478c3b8c398c278c1d8c178c0b8bff8bfd8bf78be18bdb8bd98bd58bbb8baf8ba98ba38b938b918b5d8b578b218b138b0d8b098b078af58af18ad78ad18acd8acb8ac78ac18ab58ab38aa38a858a798a778a6d8a5f8a5b8a4f8a498a418a358a238a198a0b89ff89fb89f589ef89db89d189cf89c389b989b3899b89958981896389578951894d89458939892d89278923891b8911890b890988fd88f388ed88eb88d388cf88a5889388918885887b8867886188518843883d88378821881f881b8819880387f787dd87cb87c7
  | 30 => 0x92759271926b925792479241922f92219215920391f991f391f191ed91db91d991c991c191bd91bb919d91999185917b916791619151914f9145913d913391279113910390fd90e990df90c590c190b990af909d909b9095908b90859073906d9053904f90439041903b90379031902590239017900d90078ff98fef8fe18fd58fc98fb98fb78fb38fad8fab8f9f8f998f8d8f838f718f698f658f598f538f4b8f458f3f8f2d8f238f1d8f158eff8ef78eeb8ee78edb8ed38ecf8ec78ebd8eb18eaf8eab8e918e8d8e7f8e798e758e738e698e638e518e258e1f8e158e018df78df58ddf8dd98dd38dcb8dc58db58dad8da78d9b8d918d858d798d718d5f8d5b
  | 31 => 0x97d997d397cd97c397b797b197a597939787977f976f975d975b975197499743973997379733972b97259715970f970d96fd96fb96ef96e596d396d196cb96c196a996a796a1969d968f9665963d963b96359631962f961f95f995e995e395cf95bd95b995b795b195ad959f959b958f958995819575955f955d9557954b95399535952d9527952195179509950594e794e194c394b594a5949f9497947b946d946994679463944f944b9445943f94139409940193f793ef93e593dd93d793c793b593b393a793979395937393559343933d933b931f93199311930b930192f392e792d792d592cb92c592c392bf92b992ad92ab92a19299928d92879283927d
  | 32 => 0x9d159d019cfd9cf19ce99ce39cd99cd79cc19cbf9cbb9caf9ca39c9d9c979c7f9c679c659c5f9c4d9c499c359c2f9c2b9c239c119c019bf99bdd9bcf9bcb9bc59bbd9bb79bb19ba79ba19b9f9b959b939b8d9b779b6f9b639b599b519b459b359b2f9b279b1d9b179aff9af79af39aeb9acf9ac79ac39ab79a9d9a919a8b9a7f9a759a619a579a559a4f9a4b9a259a1b9a139a0f99fb99f199e599d799cd99cb99c799bf99af99ad999b999599919985997d9953994999479941993d993b99319929991f9917990d98fb98f998f598e398dd98cf98c998c398bf98b998b198a7988798839881986f986b98519841983b982f98299815980b9809980597f797eb
  | 33 => 0xa28ba289a283a27da279a26ba24da247a243a231a22fa229a223a213a207a1fba1eda1e3a1c5a1c3a1b7a1ada1aba1a5a18da187a17da175a153a141a135a12fa129a11ba111a10fa10ba105a0fda0f3a0f1a0e5a0dfa0dba0d9a0c9a0bda0b7a0b5a0aba09da099a079a075a061a05ba057a04fa03fa039a033a021a00da0019ff59feb9fe59fdf9fc79fc19fb39faf9fa39f959f919f8f9f899f7d9f779f739f6d9f619f539f439f3b9f379f2f9f239f059efb9ef99ef59ebf9ebd9eb39ea19e959e8f9e879e819e6f9e5f9e539e519e479e3b9e339e2d9e279e239e179e0b9df19ded9deb9de79dc39da99da59d9f9d979d619d5b9d559d3d9d319d2d9d27
  | 34 => 0xa759a757a74da745a72da729a723a715a70fa6ffa6f7a6f1a6e7a6dfa6d5a6cfa6cda6c9a6c1a6bba6b5a6aba699a693a691a673a65da651a64ba649a63da625a60da603a5fba5f7a5e9a5e3a5dfa5dda5d9a5d3a5cba5c5a5c1a5a9a5a7a5a3a59da597a58ba585a577a56da561a55ba553a543a53ba535a52ba529a511a4ffa4f3a4efa4eda4e1a4d5a4d1a4cba4c5a4c3a4b9a4ada49ba493a475a469a463a459a457a44da43ba427a423a421a41da40fa3ffa3fda3f1a3e7a3e5a3e1a3dba3d5a3c7a3b7a3afa3a9a3a5a39fa397a387a37ba379a373a355a351a349a331a32ba321a31fa309a301a2f7a2d7a2d1a2c5a2bba2b3a2afa2a9a29ba295a291
  | 35 => 0xa987a985a97fa943a939a937a931a91ba913a907a8fda8e5a8d7a8c7a8c1a8b5a8a9a897a88fa87da86da85fa855a83ba837a82ba829a81da80ba805a7fba7eda7e3a7d7a7d1a7c9a7bfa7b9a7b1a7aba795a793a76fa76ba765
  | _ => 0


private def quickPrime (p : ℕ) :=
  (Astra247824.Compact.pageMask (p/16384)).testBit (p%16384)

private theorem quickPrime_correct (p : ℕ) (hp : p≤43399) : quickPrime p = true ↔ p.Prime := by
  have index : 16384*(p/16384)+p%16384=p := by omega
  have h := Astra247824.Compact.pageMask_bit (p/16384) (p%16384)
    (Nat.mod_lt _ (by decide)) (by omega)
  simpa only [quickPrime, index] using h

/- Zero-based lookup; only indices less than 4525 are used. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
def primeAt (i : ℕ) : ℕ := ((row (i/128)) >>> (16*(i%128))) % 65536

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private def entryOK (i : ℕ) : Bool :=
  if 4525 ≤ i then true else
    let p := primeAt i
    (2 ≤ p && p ≤ 43399 && quickPrime p) &&
      (4525 ≤ i+1 || p < primeAt (i+1))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private def block : ℕ → ℕ → Bool
  | 0, i => entryOK i
  | k+1, i => block k i && block k (i+2^k)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem blockAt {k i j : ℕ} (h : block k i = true) (lo : i ≤ j) (hi : j < i+2^k) :
    entryOK j = true := by
  induction k generalizing i with
  | zero =>
    simp only [pow_zero] at hi
    have e : j=i := by omega
    subst j
    exact h
  | succ k ih =>
    have ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
    rw [pow_succ] at hi
    by_cases h' : j < i+2^k
    · exact ih left lo h'
    · exact ih right (by omega) (by omega)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check0 : block 7 0 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check1 : block 7 128 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check2 : block 7 256 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check3 : block 7 384 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check4 : block 7 512 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check5 : block 7 640 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check6 : block 7 768 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check7 : block 7 896 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check8 : block 7 1024 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check9 : block 7 1152 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check10 : block 7 1280 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check11 : block 7 1408 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check12 : block 7 1536 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check13 : block 7 1664 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check14 : block 7 1792 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check15 : block 7 1920 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check16 : block 7 2048 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check17 : block 7 2176 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check18 : block 7 2304 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check19 : block 7 2432 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check20 : block 7 2560 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check21 : block 7 2688 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check22 : block 7 2816 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check23 : block 7 2944 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check24 : block 7 3072 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check25 : block 7 3200 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check26 : block 7 3328 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check27 : block 7 3456 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check28 : block 7 3584 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check29 : block 7 3712 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check30 : block 7 3840 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check31 : block 7 3968 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check32 : block 7 4096 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check33 : block 7 4224 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check34 : block 7 4352 = true := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem check35 : block 7 4480 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem checked (j : Fin 36) : block 7 (128*j.val) = true := by
  fin_cases j
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29
  · exact check30
  · exact check31
  · exact check32
  · exact check33
  · exact check34
  · exact check35

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
private theorem spec (i : Fin 4525) :
    (primeAt i.val).Prime ∧ primeAt i.val ≤ 43399 ∧
      (i.val+1 < 4525 → primeAt i.val < primeAt (i.val+1)) := by
  let j : Fin 36 := ⟨i.val/128, by omega⟩
  have h := blockAt (checked j) (j:=i.val) (by dsimp [j]; omega) (by dsimp [j]; omega)
  have hi := i.isLt
  simp only [entryOK, if_neg (by omega : ¬4525 ≤ i.val), Bool.and_eq_true_iff,
    Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hp,hy⟩,hm⟩,hs⟩ := h
  exact ⟨(quickPrime_correct _ hy).mp hm,hy,fun hlt => hs.resolve_left (by omega)⟩

/- With the separately verified prime count, the table enumerates exactly the official list. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem agrees (hc : (Nat.primesLE 43399).card = 4525) :
    List.ofFn (fun i : Fin 4525 => primeAt i.val) =
      (List.range 43400).filter (fun p => decide p.Prime) := by
  let l := List.ofFn (fun i : Fin 4525 => primeAt i.val)
  let r := (List.range 43400).filter (fun p => decide p.Prime)
  change l = r
  have asc : StrictMono (fun i : Fin 4525 => primeAt i.val) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact (spec i.castSucc).2.2 (by simp; omega)
  have hl : l.Pairwise (· < ·) := List.pairwise_ofFn.mpr asc
  have hr : r.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have incl : l.toFinset ⊆ Nat.primesLE 43399 := by
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hp)
    exact Nat.mem_primesLE.mpr ⟨(spec i).2.1,(spec i).1⟩
  have eq : l.toFinset = Nat.primesLE 43399 := Finset.eq_of_subset_of_card_le incl (by
    have len : l.length = 4525 := List.length_ofFn
    rw [List.toFinset_card_of_nodup hl.nodup, hc, len])
  apply List.Perm.eq_of_pairwise (le := (· < ·)) (fun _ _ _ _ h₁ h₂ => by omega) hl hr
  apply (List.perm_ext_iff_of_nodup hl.nodup hr.nodup).mpr
  intro x
  rw [← List.mem_toFinset, eq]
  simp [r, Nat.mem_primesLE]
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
def rawPrimeWord (i : ℕ) := row i

end Astra247824.Table

namespace PrimeResidues.EasyTable
open Astra247824.Table Astra247824.DenseRank
/-- The count needed to select the prime list through the larger table cutoff. -/
theorem at43399 : (Nat.primesLE 43399).card = 4525 := by
  rw [Nat.primesLE_card_eq_primeCounting,←denseRank_correct (by decide : 43399≤9041343)]
  decide +kernel
end PrimeResidues.EasyTable


/-! General packed prime-rank row evaluation from @Medrov’s Apache-2.0 A247824 proof. -/
open Finset

namespace Astra247824.DenseRank
open Finset

def primeDigit (w i : ℕ) := (w >>> (16*i)) % 65536
def afterDigits (w n : ℕ) := w >>> (16*n)

private theorem afterDigit (w n i : ℕ) :
    primeDigit (afterDigits w n) i = primeDigit w (n+i) := by
  simp only [primeDigit, afterDigits, Nat.shiftRight_add, Nat.mul_add]

private def foldWord (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, w => f (w % 65536) + foldWord f n (w >>> 16)

private theorem foldWord_spec (f : ℕ → ℕ) (n w : ℕ) :
    foldWord f n w = ∑ i ∈ range n, f (primeDigit w i) := by
  induction n generalizing w with
  | zero => simp [foldWord]
  | succ n ih =>
    rw [foldWord, ih, sum_range_succ']
    have eq : ∀ i, primeDigit (w >>> 16) i = primeDigit w (i+1) := by
      intro i
      change primeDigit (afterDigits w 1) i = _
      rw [afterDigit, Nat.add_comm]
    have summed : (∑ i ∈ range n, f (primeDigit (w >>> 16) i)) =
        ∑ i ∈ range n, f (primeDigit w (i+1)) :=
      sum_congr rfl (fun i _ => congrArg f (eq i))
    rw [summed, show primeDigit w 0 = w%65536 by simp [primeDigit]]
    exact Nat.add_comm _ _

def rankPageIndex (v : ℕ) := ((v-1)/2)/8192

def pageLocal (data v : ℕ) :=
  if v<3 then v/2 else (data >>> (20*(((v-1)/2)%8192))) % 2^20

private theorem pageLocal_eq (q v : ℕ) (hp : rankPageIndex v=q) :
    pageLocal (rankPage q) v = denseRank v := by
  subst q
  rfl

/- Carry the most recent rank page while scanning packed divisors. On a
page change the new page is loaded once and reused by subsequent queries. -/
def cached (z : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | n+1, w, a, data =>
    let q := z/(w%65536)
    let b := rankPageIndex q
    if b=a then pageLocal data q + cached z n (w >>> 16) a data
    else let next := rankPage b
         pageLocal next q + cached z n (w >>> 16) b next

theorem cached_spec (z w n a : ℕ) :
    cached z n w a (rankPage a) = ∑ i ∈ range n, denseRank (z/(primeDigit w i)) := by
  rw [← foldWord_spec (fun d => denseRank (z/d)) n w]
  induction n generalizing w a with
  | zero => rfl
  | succ n ih =>
    rw [cached, foldWord]
    dsimp only
    split
    · rename_i same
      rw [ih, pageLocal_eq _ _ same]
    · rw [ih, pageLocal_eq _ _ rfl]

end Astra247824.DenseRank

/- Enumerate the easy-leaf prime divisor intervals in fixed-width blocks. -/

namespace Astra247824.DenseRank
open Finset
open Astra247824.Table (primeAt)


-- The sixteen-bit cutoff-prime entries are those of the certified PrimeTable.
set_option maxRecDepth 16384 in
def primeWord (i : ℕ) := Astra247824.Table.rawPrimeWord i

set_option maxRecDepth 16384 in
private theorem primeWord_lookup (i : ℕ) :
    primeDigit (primeWord (i/128)) (i%128) = primeAt i := by rfl

set_option maxRecDepth 16384 in
def segmentLo (start c : ℕ) := max start (128*c)
set_option maxRecDepth 16384 in
def segmentHi (c : ℕ) := min 4525 (128*(c+1))

set_option maxRecDepth 16384 in
def cellValue (z start c : ℕ) :=
  let lo := segmentLo start c
  cached z (segmentHi c - lo) (afterDigits (primeWord c) (lo-128*c)) 552 (rankPage 552)

set_option maxRecDepth 16384 in
private theorem shiftedPrimeDigit (w n i : ℕ) :
    primeDigit (afterDigits w n) i = primeDigit w (n+i) := by
  simp only [primeDigit, afterDigits, Nat.shiftRight_add, Nat.mul_add]

set_option maxRecDepth 16384 in
private theorem digitInRange {c lo n i : ℕ} (low : 128*c≤lo) (bound : lo+n≤128*(c+1)) (hi : i<n) :
    primeDigit (afterDigits (primeWord c) (lo-128*c)) i = primeAt (lo+i) := by
  rw [shiftedPrimeDigit, ← primeWord_lookup (lo+i)]
  rw [show (lo+i)/128=c by omega, show (lo+i)%128=lo-128*c+i by omega]

set_option maxRecDepth 16384 in
private theorem cellValue_eq (z start c : ℕ) :
    cellValue z start c = ∑ j ∈ Ico (segmentLo start c) (segmentHi c), denseRank (z/primeAt j) := by
  let lo := segmentLo start c
  let hi := segmentHi c
  by_cases empty : hi≤lo
  · have none : Ico lo hi = ∅ := Ico_eq_empty_of_le empty
    change cached z (hi-lo) _ 552 (rankPage 552) = ∑ j ∈ Ico lo hi, _
    rw [Nat.sub_eq_zero_of_le empty, none, Finset.sum_empty] <;> rfl
  · have A : 128*c≤lo := le_max_right _ _
    have B' : hi≤128*(c+1) := min_le_right _ _
    have C : hi≤4525 := min_le_left _ _
    have dw := fun i (ii : i<hi-lo) => digitInRange (c:=c) (lo:=lo) (n:=hi-lo) A (by omega) ii
    change cached z (hi-lo) _ 552 (rankPage 552) = ∑ j ∈ Ico lo hi, _
    rw [cached_spec, Finset.sum_Ico_eq_sum_range]
    apply sum_congr rfl
    intro i ii
    change denseRank (z / primeDigit (afterDigits (primeWord c) (lo-128*c)) i) =
      denseRank (z / primeAt (lo+i))
    rw [dw i (mem_range.mp ii)]

set_option maxRecDepth 16384 in
private def balance (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, i => f i
  | k+1, i => balance f k i + balance f k (i+2^k)

set_option maxRecDepth 16384 in
private theorem balance_eq (f : ℕ → ℕ) (k i : ℕ) :
    balance f k i = ∑ j ∈ range (2^k), f (i+j) := by
  induction k generalizing i with
  | zero => simp [balance]
  | succ k ih =>
    rw [balance, ih, ih, pow_succ, Nat.mul_two, Finset.sum_range_add]
    simp only [Nat.add_assoc]

set_option maxRecDepth 16384 in
def rowValue (z start : ℕ) : ℕ := balance (fun c => cellValue z start c) 5 0 +
  balance (fun c => cellValue z start c) 2 32

set_option maxRecDepth 16384 in
theorem rowValue_eq (z start : ℕ) :
    rowValue z start = ∑ j ∈ Ico start 4525, denseRank (z/primeAt j) := by
  rw [rowValue, balance_eq, balance_eq]
  change (∑ j ∈ range 32, cellValue z start (0+j)) + (∑ j ∈ range 4, cellValue z start (32+j)) = _
  simp only [Nat.zero_add]
  rw [← Finset.sum_range_add]
  change (∑ c ∈ range 36, cellValue z start c) = _
  have split := Finset.sum_fiberwise_of_maps_to (s:=Ico start 4525) (t:=range 36) (g:=fun j => j/128)
    (fun j hj => mem_range.mpr (by have := (mem_Ico.mp hj).2; omega)) (fun j => denseRank (z/primeAt j))
  rw [← split]
  apply sum_congr rfl
  intro c hc
  rw [cellValue_eq]
  apply sum_congr _ (fun _ _ => rfl)
  ext j
  simp only [mem_Ico, mem_filter, segmentLo, segmentHi, max_le_iff, lt_min_iff]
  omega


end Astra247824.DenseRank

namespace Astra247824.EasyReplay.PackedRanks

/- Exact reciprocal division below z*d<C. No approximation is made at an integral quotient. -/
theorem quotient (z d C : ℕ) (hd : 0 < d) (hC : 0 < C) (room : z*d < C) :
    z*((C+d-1)/d)/C = z/d := by
  let r := (C+d-1)/d
  have division := Nat.mod_add_div (C+d-1) d
  have rem := Nat.mod_lt (C+d-1) hd
  have rmin : C ≤ d*r := by dsimp [r]; omega
  have rmax : d*r ≤ C+d-1 := by dsimp [r]; exact Nat.mul_div_le (C+d-1) d
  have below : z*r*d ≤ z*(C+d-1) := by
    rw [Nat.mul_assoc, Nat.mul_comm r d]
    exact Nat.mul_le_mul_left z rmax
  have main : z*r*d < (z+1)*C := by
    have step : z*(C+d-1) ≤ z*C+z*d := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left z (Nat.sub_le _ _)
    rw [Nat.succ_mul]
    omega
  have high : z+1 ≤ (z/d+1)*d := by
    have := Nat.mod_add_div z d
    have := Nat.mod_lt z hd
    rw [Nat.succ_mul, Nat.mul_comm _ d]
    omega
  have hlt : z*r < (z/d+1)*C := by
    apply Nat.lt_of_mul_lt_mul_right (show z*r*d < ((z/d+1)*C)*d from ?_)
    calc z*r*d < (z+1)*C := main
         _ ≤ ((z/d+1)*d)*C := Nat.mul_le_mul_right C high
         _ = (z/d+1)*C*d := by rw [Nat.mul_assoc, Nat.mul_comm d C, ← Nat.mul_assoc]
  have low : (z/d)*C ≤ z*r := by
    refine Nat.le_of_mul_le_mul_right (show ((z/d)*C)*d ≤ z*r*d from ?_) hd
    calc (z/d)*C*d = (z/d*d)*C := by rw [Nat.mul_assoc, Nat.mul_comm C d, ← Nat.mul_assoc]
         _ ≤ z*C := Nat.mul_le_mul_right C (Nat.div_mul_le_self z d)
         _ ≤ z*(d*r) := Nat.mul_le_mul_left z rmin
         _ = z*r*d := by rw [Nat.mul_comm d r, Nat.mul_assoc]
  exact Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hC).mpr hlt))
    ((Nat.le_div_iff_mul_le hC).mpr low)

private abbrev B : ℕ := 2^112

def pack : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + B*pack n (fun i => f (i+1))

def lane (u i : ℕ) := (u/B^i)%B

theorem pack_agree (n : ℕ) (f g : ℕ → ℕ) (h : ∀ i<n, f i=g i) : pack n f=pack n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [pack, pack, h 0 (by omega), ih (fun i => f (i+1)) (fun i => g (i+1)) (fun i hi => h _ (by omega))]

theorem pack_times (n z : ℕ) (f : ℕ → ℕ) :
    z*pack n f = pack n (fun i => z*f i) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, pack, Nat.mul_add, Nat.mul_left_comm, ih]

theorem pack_plus (n : ℕ) (f g : ℕ → ℕ) :
    pack n f + pack n g = pack n (fun i => f i+g i) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [pack]
    rw [← ih (fun i => f (i+1)) (fun i => g (i+1)), Nat.mul_add]
    omega

theorem pack_digit (n : ℕ) (f : ℕ → ℕ) (h : ∀ i<n, f i<B) (i : ℕ) (hi : i<n) :
    lane (pack n f) i=f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [lane, pack, Nat.mod_eq_of_lt (h 0 (by omega))]
    | succ i =>
      unfold lane
      rw [pack, pow_succ', ←Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (h 0 (by omega)), Nat.zero_add]
      exact ih _ (fun i hi => h _ (by omega)) i (by omega)

theorem pack_mask (w m n : ℕ) (hm : m<B) :
    w &&& pack n (fun _ => m) = pack n (fun i => lane w i &&& m) := by
  induction n generalizing w with
  | zero => simp [pack]
  | succ n ih =>
    let rest := pack n (fun _ => m)
    have modv : (m+B*rest)%B=m := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm]
    have divv : (m+B*rest)/B=rest := by rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hm,Nat.zero_add]
    rw [pack, pack, ← Nat.mod_add_div (w &&& (m+B*rest)) B, Nat.and_mod_two_pow, Nat.and_div_two_pow, modv, divv]
    rw [show (w/B &&& rest) = _ from ih (w/B)]
    simp only [show lane w 0 = w%B by simp [lane]]
    change (w%B &&& m) + B*pack n (fun i => lane (w/B) i &&& m) =
      (w%B &&& m) + B*pack n (fun i => lane w (i+1) &&& m)
    congr 2
    apply pack_agree
    intro i hi
    rw [lane, lane, Nat.div_div_eq_div_mul, pow_succ']

private theorem bit_window (w i skip len : ℕ) (size : skip+len≤112) :
    (lane (w >>> skip) i) % 2^len = ((lane w i) >>> skip) % 2^len := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [lane, ←Nat.pow_mul, ←Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight]
  by_cases small : j<len
  · have h : j<112 := by omega
    have hs : skip+j<112 := by omega
    simp [small,h,hs,Nat.add_comm,Nat.add_assoc]
  · simp [small]

theorem window_pack (n : ℕ) (f : ℕ → ℕ) (h : ∀ i<n, f i<B) (skip len : ℕ) (size : skip+len ≤112) :
    (pack n f >>> skip) &&& pack n (fun _ => 2^len-1) =
      pack n (fun i => (f i >>> skip) % 2^len) := by
  have bound : 2^len-1<B := by
    have hpower := Nat.pow_le_pow_right (show 0<2 by decide) (show len≤112 by omega)
    change 2^len-1 < 2^112
    omega
  rw [pack_mask _ _ _ bound]
  apply pack_agree
  intro i hi
  rw [Nat.and_two_pow_sub_one_eq_mod, bit_window _ _ _ _ size, pack_digit _ _ h _ hi]

abbrev reciprocalBase : ℕ := 2^64
def reciprocal (d : ℕ) := (reciprocalBase+d-1)/d

def quotients (n z encoded : ℕ) :=
  ((z*encoded) >>> 64) &&& pack n (fun _ => 2^45-1)

theorem quotients_eq (n z : ℕ) (d : ℕ → ℕ) (hz : z<2^40)
    (hd : ∀ i<n, 0<d i ∧ d i<65536) :
    quotients n z (pack n (fun i => reciprocal (d i))) = pack n (fun i => z/d i) := by
  have product {i} (hi : i<n) : z*d i < reciprocalBase :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt hz) (Nat.le_of_lt (hd i hi).2)) (by decide)
  have fits {i} (hi : i<n) : z*reciprocal (d i) < 2^112 := by
    have denom := (hd i hi).2
    have recBound : reciprocal (d i) ≤ 2^65 := by
      apply Nat.le_trans (Nat.div_le_self _ _)
      change 2^64 + d i - 1 ≤ 2^65
      omega
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt hz) recBound) (by decide)
  unfold quotients
  rw [pack_times, window_pack _ _ (fun _ hi => fits hi) _ _ (by decide)]
  apply pack_agree
  intro i hi
  rw [Nat.shiftRight_eq_div_pow]
  change (z*((reciprocalBase+d i-1)/d i)/reciprocalBase) % 2^45 = z/d i
  rw [quotient _ _ _ (hd i hi).1 (by decide) (product hi), Nat.mod_eq_of_lt]
  have := Nat.div_le_self z (d i)
  omega

def item (q : ℕ) := 20*(((q-1)/2)%8192) + 2^18*((q-1)/16384)

def items (n qs : ℕ) :=
  let bits := (qs - pack n (fun _ => 1)) >>> 1
  20*(bits &&& pack n (fun _ => 8191)) +
    2^18*((bits >>> 13) &&& pack n (fun _ => 2^27-1))

theorem items_eq (n : ℕ) (q : ℕ → ℕ) (hq : ∀ i<n, 0<q i ∧ q i<2^40) :
    items n (pack n q) = pack n (fun i => item (q i)) := by
  have restore : pack n (fun i => q i-1) + pack n (fun _ => 1) = pack n q := by
    rw [pack_plus]
    apply pack_agree
    intro i hi
    have := (hq i hi).1
    omega
  have sub : pack n q - pack n (fun _ => 1) = pack n (fun i => q i-1) := by omega
  have fits : ∀ i<n, q i-1 < 2^112 := by
    intro i hi
    have := (hq i hi).2
    omega
  simp only [items]
  rw [sub, ← Nat.shiftRight_add]
  rw [show 8191=2^13-1 by decide, window_pack _ _ fits 1 13 (by decide),
    window_pack _ _ fits 14 27 (by decide), pack_times, pack_times, pack_plus]
  apply pack_agree
  intro i hi
  simp only [Nat.shiftRight_eq_div_pow, item]
  have hsmall : (q i-1)/2^14 < 2^27 := by
    apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
    have := (hq i hi).2
    omega
  rw [Nat.mod_eq_of_lt hsmall]
  rfl

/- Each 112-bit lane contains the shift and page of its exact prime-count query. -/
theorem packedAddresses (n z : ℕ) (d : ℕ → ℕ) (lo : 196608 ≤ z) (hi : z<2^40)
    (hd : ∀ i<n, 0<d i ∧ d i<65536) :
    items n (quotients n z (pack n (fun i => reciprocal (d i)))) =
      pack n (fun i => item (z/d i)) := by
  rw [quotients_eq _ _ _ hi hd]
  apply items_eq
  intro i h
  have denom := hd i h
  exact ⟨Nat.div_pos (by omega) denom.1, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hi⟩

def tally : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + tally n (fun i => f (i+1))

theorem tally_congr (n : ℕ) (f g : ℕ → ℕ) (h : ∀ i<n, f i=g i) :
    tally n f=tally n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [tally,tally,h 0 (by omega),ih (fun i => f (i+1)) (fun i => g (i+1)) (fun i hi => h _ (by omega))]

theorem tally_add (m n : ℕ) (f : ℕ → ℕ) :
    tally (m+n) f=tally m f+tally n (fun i => f (m+i)) := by
  induction m generalizing f with
  | zero => simp [tally]
  | succ m ih =>
    rw [Nat.succ_add,tally,tally,ih,Nat.add_assoc]
    congr 3
    funext i
    rw [Nat.succ_add,Nat.add_one]

def pageAt (w i : ℕ) := (w >>> (112*i+18)) &&& (2^27-1)
def offsetAt (w i : ℕ) := (w >>> (112*i)) &&& (2^18-1)
def readAt (pages : ℕ → ℕ) (w i : ℕ) :=
  (pages (pageAt w i) >>> offsetAt w i) &&& (2^20-1)

private theorem page_drop (w m i : ℕ) :
    pageAt (w >>> (112*m)) i=pageAt w (m+i) := by
  simp only [pageAt, ← Nat.shiftRight_add, Nat.mul_add, Nat.add_assoc]

private theorem offset_drop (w m i : ℕ) :
    offsetAt (w >>> (112*m)) i=offsetAt w (m+i) := by
  simp only [offsetAt, ← Nat.shiftRight_add, Nat.mul_add]

private theorem read_drop (pages : ℕ → ℕ) (w m i : ℕ) :
    readAt pages (w >>> (112*m)) i=readAt pages w (m+i) := by
  simp only [readAt,page_drop,offset_drop]

def plain (page : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, w => ((page >>> (w &&& (2^18-1))) &&& (2^20-1)) + plain page n (w >>> 112)

private theorem plain_spec (n page w : ℕ) :
    plain page n w=tally n (fun i => (page >>> offsetAt w i) &&& (2^20-1)) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [plain,tally,ih]
    simp only [show offsetAt w 0 = w &&& (2^18-1) by simp [offsetAt]]
    congr 1
    apply tally_congr
    intro i _
    rw [show 112=112*1 by decide,offset_drop,Nat.add_comm 1]

def cover (pages : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, w => readAt pages w 0
  | k+1, w =>
    let h := 1 <<< k
    let p := pageAt w 0
    if p=pageAt w (2*h-1) then plain (pages p) (2*h) w
    else cover pages k w + cover pages k (w >>> (112*h))

theorem cover_spec (pages : ℕ → ℕ) (k w : ℕ)
    (desc : ∀ i j, i≤j → j<2^k → pageAt w j≤pageAt w i) :
    cover pages k w=tally (2^k) (readAt pages w) := by
  induction k generalizing w with
  | zero => simp [cover,tally]
  | succ k ih =>
    let h := 2^k
    have hp : 0<h := Nat.two_pow_pos _
    have hk : 2^(k+1)=2*h := by rw [pow_succ']
    rw [hk] at desc ⊢
    simp only [cover, Nat.shiftLeft_eq, Nat.one_mul]
    change (if pageAt w 0=pageAt w (2*h-1) then _ else _) = _
    split
    · rename_i same
      rw [plain_spec]
      apply tally_congr
      intro i hi
      have upper := desc 0 i (by omega) hi
      have lower := desc i (2*h-1) (by omega) (by omega)
      rw [show pageAt w 0=pageAt w i by omega]
      rfl
    · have first : ∀ i j, i≤j → j<h → pageAt w j≤pageAt w i :=
        fun i j hij hj => desc i j hij (by omega)
      have last : ∀ i j, i≤j → j<h → pageAt (w >>> (112*h)) j≤pageAt (w >>> (112*h)) i := by
        intro i j hij hj
        rw [page_drop,page_drop]
        exact desc _ _ (by omega) (by omega)
      rw [ih _ first, ih _ last]
      rw [show 2*h=h+h by omega, tally_add]
      congr 1
      apply tally_congr
      intro i _
      exact read_drop _ _ _ _

private theorem lane_window (w i skip len : ℕ) (size : skip+len≤112) :
    (w >>> (112*i+skip))%2^len = ((lane w i) >>> skip)%2^len := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [lane, ←Nat.pow_mul, ←Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight]
  by_cases small : j<len
  · have hs : skip+j<112 := by omega
    simp [small,hs,Nat.add_assoc]
  · simp [small]

private theorem payload_page (n : ℕ) (f : ℕ → ℕ) (bound : ∀ i<n, f i<2^45) (i : ℕ) (hi : i<n) :
    pageAt (pack n f) i=f i/2^18 := by
  have small : f i/2^18 < 2^27 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0<2^18)).mpr (bound i hi)
  rw [pageAt,Nat.and_two_pow_sub_one_eq_mod,lane_window _ _ _ _ (by decide),
    pack_digit _ _ (fun j hj => Nat.lt_trans (bound j hj) (by decide)) _ hi,Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt small]

private theorem payload_offset (n : ℕ) (f : ℕ → ℕ) (bound : ∀ i<n, f i<2^45) (i : ℕ) (hi : i<n) :
    offsetAt (pack n f) i=f i%2^18 := by
  rw [offsetAt,Nat.and_two_pow_sub_one_eq_mod]
  rw [show 112*i=112*i+0 by omega,lane_window _ _ _ _ (by decide),
    pack_digit _ _ (fun j hj => Nat.lt_trans (bound j hj) (by decide)) _ hi,Nat.shiftRight_zero]

theorem packedLookup (pages : ℕ → ℕ) (k : ℕ) (f : ℕ → ℕ)
    (bound : ∀ i<2^k, f i<2^45)
    (desc : ∀ i j, i≤j → j<2^k → f j/2^18≤f i/2^18) :
    cover pages k (pack (2^k) f)=
      tally (2^k) (fun i => (pages (f i/2^18) >>> (f i%2^18)) &&& (2^20-1)) := by
  rw [cover_spec]
  · apply tally_congr
    intro i hi
    rw [readAt,payload_page _ _ bound i hi,payload_offset _ _ bound i hi]
  · intro i j hij hj
    rw [payload_page _ _ bound j hj,payload_page _ _ bound i (by omega)]
    exact desc _ _ hij hj

def groupRank (pages : ℕ → ℕ) (k z encoded : ℕ) :=
  cover pages k (items (2^k) (quotients (2^k) z encoded))

def pairRank (pages : ℕ → ℕ) (q : ℕ) :=
  (pages ((q-1)/16384) >>> (20*(((q-1)/2)%8192))) % 2^20

private theorem lowBound (q : ℕ) : 20*(((q-1)/2)%8192) < 2^18 := by
  have := Nat.mod_lt ((q-1)/2) (by decide : 0 < 8192)
  omega

private theorem itemBound (q : ℕ) (h : q<2^40) : item q<2^45 := by
  have := lowBound q
  unfold item
  omega

private theorem itemPage (q : ℕ) : item q/2^18=(q-1)/16384 := by
  rw [item, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (lowBound q), Nat.zero_add]

private theorem itemOffset (q : ℕ) : item q%2^18=20*(((q-1)/2)%8192) := by
  rw [item,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (lowBound q)]

/- For any increasing block of divisors, one packed reciprocal multiplication and a page split
    give the sum of the same individual rank queries. -/
theorem groupRank_eq (pages : ℕ → ℕ) (k z : ℕ) (d : ℕ → ℕ) (lo : 196608 ≤ z)
    (hi : z<2^40) (hd : ∀ i<2^k, 0<d i ∧ d i<65536)
    (increasing : ∀ i j, i≤j → j<2^k → d i≤d j) :
    groupRank pages k z (pack (2^k) (fun i => reciprocal (d i))) =
      tally (2^k) (fun i => pairRank pages (z/d i)) := by
  rw [groupRank,packedAddresses _ _ _ lo hi hd,packedLookup]
  · apply tally_congr
    intro i _
    rw [itemPage,itemOffset,Nat.and_two_pow_sub_one_eq_mod,pairRank]
  · intro i _
    exact itemBound _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hi)
  · intro i j hij hj
    rw [itemPage,itemPage]
    exact Nat.div_le_div_right (Nat.sub_le_sub_right
      (Nat.div_le_div_left (increasing i j hij hj) (hd i (by omega)).1) 1)

end Astra247824.EasyReplay.PackedRanks

/- Specialize the packed rank calculation to the certified 128-prime words of A247824. -/
namespace Astra247824.DenseRank

open Finset
open Astra247824.Table (primeAt)
open Astra247824.EasyReplay.PackedRanks

set_option maxRecDepth 16384 in
private theorem allIncreasing : StrictMono (fun i : Fin 4525 => primeAt i.val) := by
  have sorted : (List.ofFn (fun i : Fin 4525 => primeAt i.val)).Pairwise (· < ·) := by
    rw [Astra247824.Table.agrees PrimeResidues.EasyTable.at43399]
    exact List.pairwise_lt_range.filter _
  exact List.pairwise_ofFn.mp sorted

set_option maxRecDepth 16384 in
private theorem tableBound (i : Fin 4525) : 0<primeAt i.val ∧ primeAt i.val<65536 := by
  have member : primeAt i.val ∈ List.ofFn (fun j : Fin 4525 => primeAt j.val) :=
    List.mem_ofFn.mpr ⟨i,rfl⟩
  rw [Astra247824.Table.agrees PrimeResidues.EasyTable.at43399] at member
  have h := List.mem_filter.mp member
  have hp : (primeAt i.val).Prime := of_decide_eq_true h.2
  have := List.mem_range.mp h.1
  exact ⟨hp.pos,by omega⟩

set_option maxRecDepth 16384 in
private theorem wordAt (c i : ℕ) (hi : i<128) :
    primeDigit (primeWord c) i=primeAt (128*c+i) := by
  have h : primeDigit (primeWord ((128*c+i)/128)) ((128*c+i)%128)=primeAt (128*c+i) := rfl
  rw [show (128*c+i)/128=c by omega,show (128*c+i)%128=i by omega] at h
  exact h

set_option maxRecDepth 16384 in
def reciprocalWord (w : ℕ) := pack 128 (fun i => reciprocal (primeDigit w i))

set_option maxRecDepth 16384 in
private def mask45 : {x : ℕ // pack 128 (fun _ => 2^45-1)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 16384 in
private def rankMask13 : {x : ℕ // pack 128 (fun _ => 8191)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 16384 in
private def mask27 : {x : ℕ // pack 128 (fun _ => 2^27-1)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 16384 in
private def ones112 : {x : ℕ // pack 128 (fun _ => 1)=x} := ⟨_,by conv => lhs; whnf⟩

set_option maxRecDepth 16384 in
private def ranks128 (z r : ℕ) :=
  let qs := ((z*r) >>> 64) &&& mask45.val
  let bits := (qs-ones112.val) >>> 1
  cover rankPage 7 (20*(bits &&& rankMask13.val) + 2^18*((bits >>> 13) &&& mask27.val))

set_option maxRecDepth 16384 in
private theorem ranks128_eq (z r : ℕ) : ranks128 z r=groupRank rankPage 7 z r := by
  unfold ranks128 groupRank items quotients
  rw [←mask45.property,←ones112.property,←rankMask13.property,←mask27.property]
  rfl

set_option maxRecDepth 16384 in
private theorem tally_range (n : ℕ) (f : ℕ → ℕ) : tally n f=∑ i ∈ range n, f i := by
  induction n generalizing f with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally, ih, sum_range_succ']
    exact Nat.add_comm _ _

set_option maxRecDepth 16384 in
def packedCell (z enc fallback : ℕ) :=
  if 196608≤z ∧ z<2^40 then ranks128 z enc else fallback

set_option maxRecDepth 16384 in
theorem packedCell_eq (z c enc fallback : ℕ) (hc : c<35)
    (encode : reciprocalWord (primeWord c)=enc)
    (old : fallback = ∑ i ∈ range 128, denseRank (z/primeAt (128*c+i))) :
    packedCell z enc fallback=fallback := by
  by_cases zone : 196608≤z ∧ z<2^40
  · rw [packedCell, if_pos zone, ranks128_eq, ← encode, reciprocalWord]
    have bound (i : ℕ) (hi : i<128) :
        0<primeDigit (primeWord c) i ∧ primeDigit (primeWord c) i<65536 := by
      rw [wordAt _ _ hi]
      exact tableBound ⟨_,by omega⟩
    have asc (i j : ℕ) (hij : i≤j) (hj : j<128) :
        primeDigit (primeWord c) i≤primeDigit (primeWord c) j := by
      rw [wordAt _ _ (by omega),wordAt _ _ hj]
      exact allIncreasing.monotone (show (⟨128*c+i,by omega⟩ : Fin 4525)≤⟨128*c+j,by omega⟩ by
        change 128*c+i≤128*c+j
        omega)
    rw [show 128=2^7 by decide,groupRank_eq rankPage 7 _ _ zone.1 zone.2 bound asc,tally_range,old,
      show 2^7=128 by decide]
    apply sum_congr rfl
    intro i hi
    have i128 : i<128 := mem_range.mp hi
    have d := bound i i128
    have qlarge : 3≤z/primeDigit (primeWord c) i :=
      (Nat.le_div_iff_mul_le d.1).mpr (by omega)
    rw [←wordAt c i i128,denseRank,if_neg (by omega)]
    simp only [pairRank, oddRank, Nat.div_div_eq_div_mul]
  · rw [packedCell,if_neg zone]

end Astra247824.DenseRank

/- Unrolled full prime blocks for individual easy-leaf rows. -/
namespace Astra247824.DenseRank
open Finset
open Astra247824.Table (primeAt)
/- Start a fresh block at the page of its first quotient. -/
def fresh (z : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, w =>
    let q := z/(w%65536)
    let b := rankPageIndex q
    let data := rankPage b
    pageLocal data q + cached z n (w >>> 16) b data

private theorem fresh_eq_at (z n w a : ℕ) :
    fresh z n w = cached z n w a (rankPage a) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [fresh,cached]
    dsimp only
    split
    · rename_i same
      rw [same]
    · rfl



private theorem halfQuot (z d : ℕ) : (z-d)/(2*d)=((z/d)-1)/2 := by
  by_cases zero : d=0
  · subst d; simp
  have pos : 0<d := by omega
  rw [Nat.mul_comm 2 d, ← Nat.div_div_eq_div_mul]
  by_cases fits : d≤z
  · have parts : (z-d)+d=z := Nat.sub_add_cancel fits
    have quot := Nat.add_div_right (z-d) pos
    rw [parts] at quot
    rw [quot]; simp
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.div_eq_of_lt (by omega : z<d)]
    simp

private theorem mask16 (v : ℕ) : v &&& 65535 = v % 65536 :=
  Nat.and_two_pow_sub_one_eq_mod v 16
private theorem mask13 (v : ℕ) : v &&& 8191 = v % 8192 :=
  Nat.and_two_pow_sub_one_eq_mod v 13
private theorem mask20 (v : ℕ) : v &&& 1048575 = v % 2^20 :=
  Nat.and_two_pow_sub_one_eq_mod v 20

def thin (z : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | n+1, w, a, data =>
    let d := w &&& 65535
    let k := (z-d)/(2*d)
    let b := k >>> 13
    let sh := 20*(k &&& 8191)
    if b=a then ((data >>> sh) &&& 1048575) + thin z n (w >>> 16) a data
    else let next := rankPage b
         ((next >>> sh) &&& 1048575) + thin z n (w >>> 16) b next

private theorem div13 (k : ℕ) : k >>> 13 = k/8192 := by rw [Nat.shiftRight_eq_div_pow]

private theorem thin_eq (z n w a : ℕ) (hz : 196608 ≤ z) :
    thin z n w a (rankPage a) = cached z n w a (rankPage a) := by
  induction n generalizing w a with
  | zero => rfl
  | succ n ih =>
    rw [thin, cached]
    simp only [mask16, halfQuot, mask13, mask20, div13]
    let q := z/(w%65536)
    let b := rankPageIndex q
    let sh := 20*(((q-1)/2)%8192)
    change (if b=a then ((rankPage a >>> sh) % 2^20) + thin z n (w >>> 16) a (rankPage a) else
      ((rankPage b >>> sh) % 2^20) + thin z n (w >>> 16) b (rankPage b)) =
      (if b=a then pageLocal (rankPage a) q + cached z n (w >>> 16) a (rankPage a) else
       pageLocal (rankPage b) q + cached z n (w >>> 16) b (rankPage b))
    have atRank : ((rankPage b >>> sh) % 2^20) = pageLocal (rankPage b) q := by
      by_cases zero : w%65536 = 0
      · have q0 : q=0 := by simp [q,zero]
        dsimp only [b,sh]
        rw [q0]
        decide +kernel
      · have hd := Nat.mod_lt w (by decide : 0<65536)
        have high : 3≤q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        simp [pageLocal,Nat.not_lt.mpr high,sh]
    by_cases same : b=a
    · subst a
      simp only [atRank,ih]
    · simp only [if_neg same,atRank,ih]
private theorem thin_seed (z n w : ℕ) :
    thin z n w (z+1) 0 = thin z n w (z+1) (rankPage (z+1)) := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [thin]
    have div := Nat.div_le_self (z-(w &&& 65535)) (2*(w &&& 65535))
    have shrink := Nat.div_le_self ((z-(w &&& 65535))/(2*(w &&& 65535))) 8192
    have bound := Nat.sub_le z (w &&& 65535)
    have diff : (z-(w &&& 65535))/(2*(w &&& 65535))/8192 ≠ z+1 := by omega
    simp only [div13, if_neg diff]

def speedFresh (z n w : ℕ) :=
  if 196608 ≤ z then thin z n w (z+1) 0 else fresh z n w

private theorem speedFresh_eq (z n w : ℕ) : speedFresh z n w = fresh z n w := by
  by_cases hz : 196608 ≤ z
  · rw [speedFresh,if_pos hz,thin_seed,thin_eq _ _ _ _ hz,←fresh_eq_at]
  · rw [speedFresh,if_neg hz]

private theorem cellEq (z lo c : ℕ) (low : 128*c ≤ lo) (high : lo ≤ segmentHi c) :
    speedFresh z (segmentHi c - lo) (primeWord c >>> (16*(lo-128*c))) =
      ∑ j ∈ Ico lo (segmentHi c), denseRank (z/primeAt j) := by
  rw [speedFresh_eq, fresh_eq_at _ _ _ 552, cached_spec, sum_Ico_eq_sum_range]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  have stop := min_le_right 4525 (128*(c+1))
  have endp : lo+i < 128*(c+1) := by unfold segmentHi at *; omega
  change denseRank (z / (((primeWord c >>> (16*(lo-128*c))) >>> (16*i)) % 65536)) = _
  have rep : primeDigit (primeWord ((lo+i)/128)) ((lo+i)%128) = primeAt (lo+i) := rfl
  rw [show (lo+i)/128=c by omega, show (lo+i)%128=lo-128*c+i by omega] at rep
  simp only [primeDigit, Nat.mul_add, Nat.shiftRight_add] at rep ⊢
  rw [rep]

def upperSlice (z lo : ℕ) := ∑ j ∈ Ico lo 4525, denseRank (z/primeAt j)
set_option maxRecDepth 32768 in
private def rec0 : {x : ℕ // reciprocalWord (primeWord 0)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec1 : {x : ℕ // reciprocalWord (primeWord 1)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec2 : {x : ℕ // reciprocalWord (primeWord 2)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec3 : {x : ℕ // reciprocalWord (primeWord 3)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec4 : {x : ℕ // reciprocalWord (primeWord 4)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec5 : {x : ℕ // reciprocalWord (primeWord 5)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec6 : {x : ℕ // reciprocalWord (primeWord 6)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec7 : {x : ℕ // reciprocalWord (primeWord 7)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec8 : {x : ℕ // reciprocalWord (primeWord 8)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec9 : {x : ℕ // reciprocalWord (primeWord 9)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec10 : {x : ℕ // reciprocalWord (primeWord 10)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec11 : {x : ℕ // reciprocalWord (primeWord 11)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec12 : {x : ℕ // reciprocalWord (primeWord 12)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec13 : {x : ℕ // reciprocalWord (primeWord 13)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec14 : {x : ℕ // reciprocalWord (primeWord 14)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec15 : {x : ℕ // reciprocalWord (primeWord 15)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec16 : {x : ℕ // reciprocalWord (primeWord 16)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec17 : {x : ℕ // reciprocalWord (primeWord 17)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec18 : {x : ℕ // reciprocalWord (primeWord 18)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec19 : {x : ℕ // reciprocalWord (primeWord 19)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec20 : {x : ℕ // reciprocalWord (primeWord 20)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec21 : {x : ℕ // reciprocalWord (primeWord 21)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec22 : {x : ℕ // reciprocalWord (primeWord 22)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec23 : {x : ℕ // reciprocalWord (primeWord 23)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec24 : {x : ℕ // reciprocalWord (primeWord 24)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec25 : {x : ℕ // reciprocalWord (primeWord 25)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec26 : {x : ℕ // reciprocalWord (primeWord 26)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec27 : {x : ℕ // reciprocalWord (primeWord 27)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec28 : {x : ℕ // reciprocalWord (primeWord 28)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec29 : {x : ℕ // reciprocalWord (primeWord 29)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec30 : {x : ℕ // reciprocalWord (primeWord 30)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec31 : {x : ℕ // reciprocalWord (primeWord 31)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec32 : {x : ℕ // reciprocalWord (primeWord 32)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec33 : {x : ℕ // reciprocalWord (primeWord 33)=x} := ⟨_,by conv => lhs; whnf⟩
set_option maxRecDepth 32768 in
private def rec34 : {x : ℕ // reciprocalWord (primeWord 34)=x} := ⟨_,by conv => lhs; whnf⟩

private def s36 (_z : ℕ) := 0
private theorem t36 (z : ℕ) : s36 z = upperSlice z 4525 := by simp [s36, upperSlice]

private def s35 (z : ℕ) := speedFresh z 45 (primeWord 35) + s36 z
private theorem t35 (z : ℕ) : s35 z = upperSlice z 4480 := by
  have one := cellEq z 4480 35 (by decide) (by decide)
  change speedFresh z 45 (primeWord 35) = ∑ j ∈ Ico 4480 4525, denseRank (z/primeAt j) at one
  rw [s35,one,t36]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s34 (z : ℕ) := packedCell z rec34.val (speedFresh z 128 (primeWord 34)) + s35 z
private theorem t34 (z : ℕ) : s34 z = upperSlice z 4352 := by
  have one := cellEq z 4352 34 (by decide) (by decide)
  change speedFresh z 128 (primeWord 34) = ∑ j ∈ Ico 4352 4480, denseRank (z/primeAt j) at one
  rw [s34,packedCell_eq z 34 _ _ (by decide) rec34.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t35]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s33 (z : ℕ) := packedCell z rec33.val (speedFresh z 128 (primeWord 33)) + s34 z
private theorem t33 (z : ℕ) : s33 z = upperSlice z 4224 := by
  have one := cellEq z 4224 33 (by decide) (by decide)
  change speedFresh z 128 (primeWord 33) = ∑ j ∈ Ico 4224 4352, denseRank (z/primeAt j) at one
  rw [s33,packedCell_eq z 33 _ _ (by decide) rec33.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t34]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s32 (z : ℕ) := packedCell z rec32.val (speedFresh z 128 (primeWord 32)) + s33 z
private theorem t32 (z : ℕ) : s32 z = upperSlice z 4096 := by
  have one := cellEq z 4096 32 (by decide) (by decide)
  change speedFresh z 128 (primeWord 32) = ∑ j ∈ Ico 4096 4224, denseRank (z/primeAt j) at one
  rw [s32,packedCell_eq z 32 _ _ (by decide) rec32.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t33]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s31 (z : ℕ) := packedCell z rec31.val (speedFresh z 128 (primeWord 31)) + s32 z
private theorem t31 (z : ℕ) : s31 z = upperSlice z 3968 := by
  have one := cellEq z 3968 31 (by decide) (by decide)
  change speedFresh z 128 (primeWord 31) = ∑ j ∈ Ico 3968 4096, denseRank (z/primeAt j) at one
  rw [s31,packedCell_eq z 31 _ _ (by decide) rec31.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t32]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s30 (z : ℕ) := packedCell z rec30.val (speedFresh z 128 (primeWord 30)) + s31 z
private theorem t30 (z : ℕ) : s30 z = upperSlice z 3840 := by
  have one := cellEq z 3840 30 (by decide) (by decide)
  change speedFresh z 128 (primeWord 30) = ∑ j ∈ Ico 3840 3968, denseRank (z/primeAt j) at one
  rw [s30,packedCell_eq z 30 _ _ (by decide) rec30.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t31]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s29 (z : ℕ) := packedCell z rec29.val (speedFresh z 128 (primeWord 29)) + s30 z
private theorem t29 (z : ℕ) : s29 z = upperSlice z 3712 := by
  have one := cellEq z 3712 29 (by decide) (by decide)
  change speedFresh z 128 (primeWord 29) = ∑ j ∈ Ico 3712 3840, denseRank (z/primeAt j) at one
  rw [s29,packedCell_eq z 29 _ _ (by decide) rec29.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t30]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s28 (z : ℕ) := packedCell z rec28.val (speedFresh z 128 (primeWord 28)) + s29 z
private theorem t28 (z : ℕ) : s28 z = upperSlice z 3584 := by
  have one := cellEq z 3584 28 (by decide) (by decide)
  change speedFresh z 128 (primeWord 28) = ∑ j ∈ Ico 3584 3712, denseRank (z/primeAt j) at one
  rw [s28,packedCell_eq z 28 _ _ (by decide) rec28.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t29]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s27 (z : ℕ) := packedCell z rec27.val (speedFresh z 128 (primeWord 27)) + s28 z
private theorem t27 (z : ℕ) : s27 z = upperSlice z 3456 := by
  have one := cellEq z 3456 27 (by decide) (by decide)
  change speedFresh z 128 (primeWord 27) = ∑ j ∈ Ico 3456 3584, denseRank (z/primeAt j) at one
  rw [s27,packedCell_eq z 27 _ _ (by decide) rec27.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t28]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s26 (z : ℕ) := packedCell z rec26.val (speedFresh z 128 (primeWord 26)) + s27 z
private theorem t26 (z : ℕ) : s26 z = upperSlice z 3328 := by
  have one := cellEq z 3328 26 (by decide) (by decide)
  change speedFresh z 128 (primeWord 26) = ∑ j ∈ Ico 3328 3456, denseRank (z/primeAt j) at one
  rw [s26,packedCell_eq z 26 _ _ (by decide) rec26.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t27]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s25 (z : ℕ) := packedCell z rec25.val (speedFresh z 128 (primeWord 25)) + s26 z
private theorem t25 (z : ℕ) : s25 z = upperSlice z 3200 := by
  have one := cellEq z 3200 25 (by decide) (by decide)
  change speedFresh z 128 (primeWord 25) = ∑ j ∈ Ico 3200 3328, denseRank (z/primeAt j) at one
  rw [s25,packedCell_eq z 25 _ _ (by decide) rec25.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t26]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s24 (z : ℕ) := packedCell z rec24.val (speedFresh z 128 (primeWord 24)) + s25 z
private theorem t24 (z : ℕ) : s24 z = upperSlice z 3072 := by
  have one := cellEq z 3072 24 (by decide) (by decide)
  change speedFresh z 128 (primeWord 24) = ∑ j ∈ Ico 3072 3200, denseRank (z/primeAt j) at one
  rw [s24,packedCell_eq z 24 _ _ (by decide) rec24.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t25]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s23 (z : ℕ) := packedCell z rec23.val (speedFresh z 128 (primeWord 23)) + s24 z
private theorem t23 (z : ℕ) : s23 z = upperSlice z 2944 := by
  have one := cellEq z 2944 23 (by decide) (by decide)
  change speedFresh z 128 (primeWord 23) = ∑ j ∈ Ico 2944 3072, denseRank (z/primeAt j) at one
  rw [s23,packedCell_eq z 23 _ _ (by decide) rec23.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t24]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s22 (z : ℕ) := packedCell z rec22.val (speedFresh z 128 (primeWord 22)) + s23 z
private theorem t22 (z : ℕ) : s22 z = upperSlice z 2816 := by
  have one := cellEq z 2816 22 (by decide) (by decide)
  change speedFresh z 128 (primeWord 22) = ∑ j ∈ Ico 2816 2944, denseRank (z/primeAt j) at one
  rw [s22,packedCell_eq z 22 _ _ (by decide) rec22.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t23]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s21 (z : ℕ) := packedCell z rec21.val (speedFresh z 128 (primeWord 21)) + s22 z
private theorem t21 (z : ℕ) : s21 z = upperSlice z 2688 := by
  have one := cellEq z 2688 21 (by decide) (by decide)
  change speedFresh z 128 (primeWord 21) = ∑ j ∈ Ico 2688 2816, denseRank (z/primeAt j) at one
  rw [s21,packedCell_eq z 21 _ _ (by decide) rec21.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t22]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s20 (z : ℕ) := packedCell z rec20.val (speedFresh z 128 (primeWord 20)) + s21 z
private theorem t20 (z : ℕ) : s20 z = upperSlice z 2560 := by
  have one := cellEq z 2560 20 (by decide) (by decide)
  change speedFresh z 128 (primeWord 20) = ∑ j ∈ Ico 2560 2688, denseRank (z/primeAt j) at one
  rw [s20,packedCell_eq z 20 _ _ (by decide) rec20.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t21]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s19 (z : ℕ) := packedCell z rec19.val (speedFresh z 128 (primeWord 19)) + s20 z
private theorem t19 (z : ℕ) : s19 z = upperSlice z 2432 := by
  have one := cellEq z 2432 19 (by decide) (by decide)
  change speedFresh z 128 (primeWord 19) = ∑ j ∈ Ico 2432 2560, denseRank (z/primeAt j) at one
  rw [s19,packedCell_eq z 19 _ _ (by decide) rec19.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t20]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s18 (z : ℕ) := packedCell z rec18.val (speedFresh z 128 (primeWord 18)) + s19 z
private theorem t18 (z : ℕ) : s18 z = upperSlice z 2304 := by
  have one := cellEq z 2304 18 (by decide) (by decide)
  change speedFresh z 128 (primeWord 18) = ∑ j ∈ Ico 2304 2432, denseRank (z/primeAt j) at one
  rw [s18,packedCell_eq z 18 _ _ (by decide) rec18.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t19]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s17 (z : ℕ) := packedCell z rec17.val (speedFresh z 128 (primeWord 17)) + s18 z
private theorem t17 (z : ℕ) : s17 z = upperSlice z 2176 := by
  have one := cellEq z 2176 17 (by decide) (by decide)
  change speedFresh z 128 (primeWord 17) = ∑ j ∈ Ico 2176 2304, denseRank (z/primeAt j) at one
  rw [s17,packedCell_eq z 17 _ _ (by decide) rec17.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t18]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s16 (z : ℕ) := packedCell z rec16.val (speedFresh z 128 (primeWord 16)) + s17 z
private theorem t16 (z : ℕ) : s16 z = upperSlice z 2048 := by
  have one := cellEq z 2048 16 (by decide) (by decide)
  change speedFresh z 128 (primeWord 16) = ∑ j ∈ Ico 2048 2176, denseRank (z/primeAt j) at one
  rw [s16,packedCell_eq z 16 _ _ (by decide) rec16.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t17]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s15 (z : ℕ) := packedCell z rec15.val (speedFresh z 128 (primeWord 15)) + s16 z
private theorem t15 (z : ℕ) : s15 z = upperSlice z 1920 := by
  have one := cellEq z 1920 15 (by decide) (by decide)
  change speedFresh z 128 (primeWord 15) = ∑ j ∈ Ico 1920 2048, denseRank (z/primeAt j) at one
  rw [s15,packedCell_eq z 15 _ _ (by decide) rec15.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t16]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s14 (z : ℕ) := packedCell z rec14.val (speedFresh z 128 (primeWord 14)) + s15 z
private theorem t14 (z : ℕ) : s14 z = upperSlice z 1792 := by
  have one := cellEq z 1792 14 (by decide) (by decide)
  change speedFresh z 128 (primeWord 14) = ∑ j ∈ Ico 1792 1920, denseRank (z/primeAt j) at one
  rw [s14,packedCell_eq z 14 _ _ (by decide) rec14.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t15]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s13 (z : ℕ) := packedCell z rec13.val (speedFresh z 128 (primeWord 13)) + s14 z
private theorem t13 (z : ℕ) : s13 z = upperSlice z 1664 := by
  have one := cellEq z 1664 13 (by decide) (by decide)
  change speedFresh z 128 (primeWord 13) = ∑ j ∈ Ico 1664 1792, denseRank (z/primeAt j) at one
  rw [s13,packedCell_eq z 13 _ _ (by decide) rec13.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t14]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s12 (z : ℕ) := packedCell z rec12.val (speedFresh z 128 (primeWord 12)) + s13 z
private theorem t12 (z : ℕ) : s12 z = upperSlice z 1536 := by
  have one := cellEq z 1536 12 (by decide) (by decide)
  change speedFresh z 128 (primeWord 12) = ∑ j ∈ Ico 1536 1664, denseRank (z/primeAt j) at one
  rw [s12,packedCell_eq z 12 _ _ (by decide) rec12.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t13]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s11 (z : ℕ) := packedCell z rec11.val (speedFresh z 128 (primeWord 11)) + s12 z
private theorem t11 (z : ℕ) : s11 z = upperSlice z 1408 := by
  have one := cellEq z 1408 11 (by decide) (by decide)
  change speedFresh z 128 (primeWord 11) = ∑ j ∈ Ico 1408 1536, denseRank (z/primeAt j) at one
  rw [s11,packedCell_eq z 11 _ _ (by decide) rec11.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t12]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s10 (z : ℕ) := packedCell z rec10.val (speedFresh z 128 (primeWord 10)) + s11 z
private theorem t10 (z : ℕ) : s10 z = upperSlice z 1280 := by
  have one := cellEq z 1280 10 (by decide) (by decide)
  change speedFresh z 128 (primeWord 10) = ∑ j ∈ Ico 1280 1408, denseRank (z/primeAt j) at one
  rw [s10,packedCell_eq z 10 _ _ (by decide) rec10.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t11]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s9 (z : ℕ) := packedCell z rec9.val (speedFresh z 128 (primeWord 9)) + s10 z
private theorem t9 (z : ℕ) : s9 z = upperSlice z 1152 := by
  have one := cellEq z 1152 9 (by decide) (by decide)
  change speedFresh z 128 (primeWord 9) = ∑ j ∈ Ico 1152 1280, denseRank (z/primeAt j) at one
  rw [s9,packedCell_eq z 9 _ _ (by decide) rec9.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t10]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s8 (z : ℕ) := packedCell z rec8.val (speedFresh z 128 (primeWord 8)) + s9 z
private theorem t8 (z : ℕ) : s8 z = upperSlice z 1024 := by
  have one := cellEq z 1024 8 (by decide) (by decide)
  change speedFresh z 128 (primeWord 8) = ∑ j ∈ Ico 1024 1152, denseRank (z/primeAt j) at one
  rw [s8,packedCell_eq z 8 _ _ (by decide) rec8.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t9]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s7 (z : ℕ) := packedCell z rec7.val (speedFresh z 128 (primeWord 7)) + s8 z
private theorem t7 (z : ℕ) : s7 z = upperSlice z 896 := by
  have one := cellEq z 896 7 (by decide) (by decide)
  change speedFresh z 128 (primeWord 7) = ∑ j ∈ Ico 896 1024, denseRank (z/primeAt j) at one
  rw [s7,packedCell_eq z 7 _ _ (by decide) rec7.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t8]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s6 (z : ℕ) := packedCell z rec6.val (speedFresh z 128 (primeWord 6)) + s7 z
private theorem t6 (z : ℕ) : s6 z = upperSlice z 768 := by
  have one := cellEq z 768 6 (by decide) (by decide)
  change speedFresh z 128 (primeWord 6) = ∑ j ∈ Ico 768 896, denseRank (z/primeAt j) at one
  rw [s6,packedCell_eq z 6 _ _ (by decide) rec6.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t7]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s5 (z : ℕ) := packedCell z rec5.val (speedFresh z 128 (primeWord 5)) + s6 z
private theorem t5 (z : ℕ) : s5 z = upperSlice z 640 := by
  have one := cellEq z 640 5 (by decide) (by decide)
  change speedFresh z 128 (primeWord 5) = ∑ j ∈ Ico 640 768, denseRank (z/primeAt j) at one
  rw [s5,packedCell_eq z 5 _ _ (by decide) rec5.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t6]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s4 (z : ℕ) := packedCell z rec4.val (speedFresh z 128 (primeWord 4)) + s5 z
private theorem t4 (z : ℕ) : s4 z = upperSlice z 512 := by
  have one := cellEq z 512 4 (by decide) (by decide)
  change speedFresh z 128 (primeWord 4) = ∑ j ∈ Ico 512 640, denseRank (z/primeAt j) at one
  rw [s4,packedCell_eq z 4 _ _ (by decide) rec4.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t5]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s3 (z : ℕ) := packedCell z rec3.val (speedFresh z 128 (primeWord 3)) + s4 z
private theorem t3 (z : ℕ) : s3 z = upperSlice z 384 := by
  have one := cellEq z 384 3 (by decide) (by decide)
  change speedFresh z 128 (primeWord 3) = ∑ j ∈ Ico 384 512, denseRank (z/primeAt j) at one
  rw [s3,packedCell_eq z 3 _ _ (by decide) rec3.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t4]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s2 (z : ℕ) := packedCell z rec2.val (speedFresh z 128 (primeWord 2)) + s3 z
private theorem t2 (z : ℕ) : s2 z = upperSlice z 256 := by
  have one := cellEq z 256 2 (by decide) (by decide)
  change speedFresh z 128 (primeWord 2) = ∑ j ∈ Ico 256 384, denseRank (z/primeAt j) at one
  rw [s2,packedCell_eq z 2 _ _ (by decide) rec2.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t3]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s1 (z : ℕ) := packedCell z rec1.val (speedFresh z 128 (primeWord 1)) + s2 z
private theorem t1 (z : ℕ) : s1 z = upperSlice z 128 := by
  have one := cellEq z 128 1 (by decide) (by decide)
  change speedFresh z 128 (primeWord 1) = ∑ j ∈ Ico 128 256, denseRank (z/primeAt j) at one
  rw [s1,packedCell_eq z 1 _ _ (by decide) rec1.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t2]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def s0 (z : ℕ) := packedCell z rec0.val (speedFresh z 128 (primeWord 0)) + s1 z
private theorem t0 (z : ℕ) : s0 z = upperSlice z 0 := by
  have one := cellEq z 0 0 (by decide) (by decide)
  change speedFresh z 128 (primeWord 0) = ∑ j ∈ Ico 0 128, denseRank (z/primeAt j) at one
  rw [s0,packedCell_eq z 0 _ _ (by decide) rec0.property (by simpa only [sum_Ico_eq_sum_range] using one),one,t1]
  exact sum_Ico_consecutive _ (by decide) (by decide)

private def suffix (z : ℕ) : ℕ → ℕ
  | 0 => s0 z
  | 1 => s1 z
  | 2 => s2 z
  | 3 => s3 z
  | 4 => s4 z
  | 5 => s5 z
  | 6 => s6 z
  | 7 => s7 z
  | 8 => s8 z
  | 9 => s9 z
  | 10 => s10 z
  | 11 => s11 z
  | 12 => s12 z
  | 13 => s13 z
  | 14 => s14 z
  | 15 => s15 z
  | 16 => s16 z
  | 17 => s17 z
  | 18 => s18 z
  | 19 => s19 z
  | 20 => s20 z
  | 21 => s21 z
  | 22 => s22 z
  | 23 => s23 z
  | 24 => s24 z
  | 25 => s25 z
  | 26 => s26 z
  | 27 => s27 z
  | 28 => s28 z
  | 29 => s29 z
  | 30 => s30 z
  | 31 => s31 z
  | 32 => s32 z
  | 33 => s33 z
  | 34 => s34 z
  | 35 => s35 z
  | _ => 0

private theorem suffix_spec (z c : ℕ) (hc : c ≤ 35) :
    suffix z c = upperSlice z (128*c) := by
  interval_cases c
  · exact t0 z
  · exact t1 z
  · exact t2 z
  · exact t3 z
  · exact t4 z
  · exact t5 z
  · exact t6 z
  · exact t7 z
  · exact t8 z
  · exact t9 z
  · exact t10 z
  · exact t11 z
  · exact t12 z
  · exact t13 z
  · exact t14 z
  · exact t15 z
  · exact t16 z
  · exact t17 z
  · exact t18 z
  · exact t19 z
  · exact t20 z
  · exact t21 z
  · exact t22 z
  · exact t23 z
  · exact t24 z
  · exact t25 z
  · exact t26 z
  · exact t27 z
  · exact t28 z
  · exact t29 z
  · exact t30 z
  · exact t31 z
  · exact t32 z
  · exact t33 z
  · exact t34 z
  · exact t35 z

def quickRow (z start : ℕ) :=
  let c := start/128
  let n := min 4525 (128*(c+1))-start
  speedFresh z n ((primeWord c) >>> (16*(start%128))) + suffix z (c+1)

theorem quickRow_spec (z start : ℕ) (hs : start ≤ 4525) :
    quickRow z start = upperSlice z start := by
  let c := start/128
  have low : 128*c ≤ start := by dsimp [c]; omega
  have stop : start ≤ segmentHi c := by dsimp [c,segmentHi]; omega
  have hc : c ≤ 35 := by dsimp [c]; omega
  have eq := cellEq z start c low stop
  have mod : start%128=start-128*c := by dsimp [c]; omega
  change speedFresh z (segmentHi c-start) ((primeWord c) >>> (16*(start%128))) + suffix z (c+1) = _
  rw [mod,eq]
  by_cases last : c=35
  · rw [last]
    change (∑ j ∈ Ico start 4525, _) + 0 = _
    rfl
  · rw [suffix_spec z (c+1) (by omega)]
    have hi : segmentHi c = 128*(c+1) := by dsimp [segmentHi]; omega
    rw [hi]
    exact sum_Ico_consecutive _ (by omega) (by omega)
theorem quickRow_eq (z start : ℕ) (hs : start ≤ 4525) : quickRow z start = rowValue z start :=
  (quickRow_spec z start hs).trans (rowValue_eq z start).symm

end Astra247824.DenseRank


/-! The easy and hard terms remaining in the A247824 prime-count sums. The common
cutoff lies above both cube roots, so a survivor count can finish below its
sieving prime. The natural subtraction in `easyWeight` covers that range.
The ordered-prime reindexing follows @Medrov's A247824 easy-leaf proof. -/

namespace PrimeResidues.Residual
open Finset ArithmeticFunction OMA.R_OeisA247824_conjecture_2_R2_H4_R2_H2_R1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2800000 in
section
open scoped Classical

abbrev Edge := Sigma (fun _ : ℕ => ℕ)

noncomputable def sift (t p : ℕ) := ((Icc 1 t).filter fun n => ∀ q ∈ Nat.primesLE (p-1), ¬q ∣ n).card

def edges (y : ℕ) : Finset Edge :=
  (((Icc 1 y).filter Squarefree).sigma fun d => Nat.primesLE (if d=1 then y else d.minFac-1)).filter
    (fun e => y < e.1*e.2)

def arg (x : ℕ) (e : Edge) := x/(e.1*e.2)

noncomputable def value (x : ℕ) (e : Edge) : ℤ := -moebius e.1 * (sift (arg x e) e.2 : ℤ)

def easyWeight (x p d : ℕ) : ℤ := (1+(Nat.primeCounting (x/(p*d))-Nat.primeCounting (p-1)) : ℕ)

def pairs (x y : ℕ) : Finset Edge := (Nat.primesLE y).sigma fun p =>
  (Nat.primesLE y).filter (max p (x/p^3)<·)

private theorem edge_info {y d p : ℕ} (h : (⟨d,p⟩:Edge)∈edges y) :
    d≤y ∧ Squarefree d ∧ p.Prime ∧ p<d.minFac ∧ p<d := by
  obtain ⟨ed,cross⟩ := mem_filter.mp h
  obtain ⟨den,fac⟩ := mem_sigma.mp ed
  obtain ⟨ds,sf⟩ := mem_filter.mp den
  obtain ⟨dp,dy⟩ := mem_Icc.mp ds
  obtain ⟨pf,pr⟩ := Nat.mem_primesLE.mp fac
  change p.Prime at pr
  change d≤y at dy
  change 1≤d at dp
  change p≤(if d=1 then y else d.minFac-1) at pf
  change y<d*p at cross
  have nd : d≠1 := by rintro rfl; simp at pf cross; omega
  rw [if_neg nd] at pf
  have pd : p<d.minFac := by have pp : 0<p := pr.pos;omega
  exact ⟨dy,sf,pr,pd,pd.trans_le (Nat.minFac_le dp)⟩

private theorem big_easy {x d p : ℕ} (hx : 11092009835083≤x) (dy : d≤32768)
    (dp : 0<d) (pp : 0<p) (easy : x/(d*p)<p^2) : 181<p := by
  by_contra! le
  have h : p^2*(d*p) ≤ 181^2*(32768*181) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left le _) (Nat.mul_le_mul dy le)
  have cap : 181^2*(32768*181) ≤ 11092009835083 := by decide
  exact easy.not_ge ((Nat.le_div_iff_mul_le (Nat.mul_pos dp pp)).mpr (h.trans (cap.trans hx)))

private theorem easy_denom {x y d p : ℕ} (cutoff : y≤32768) (hx : 11092009835083≤x) (edge : (⟨d,p⟩:Edge)∈edges y)
    (easy : x/(d*p)<p^2) : d.Prime := by
  obtain ⟨dy,_,pr,before,pd⟩ := edge_info edge
  have pos := pr.pos.trans pd
  have big := big_easy hx (dy.trans cutoff) pos pr.pos easy
  by_contra np
  have small := Nat.minFac_sq_le_self pos np
  have larg : 183^2 ≤ d.minFac^2 := Nat.pow_le_pow_left (by omega) _
  omega

private theorem card_ext {S : Finset ℕ} {P : ℕ → Prop} {a b : DecidablePred P} :
    (@Finset.filter _ P a S).card = (@Finset.filter _ P b S).card := by
  cases Subsingleton.elim a b
  rfl

private theorem sift_easy {t p : ℕ} (positive : 0<t) (hp : p.Prime) (easy : t<p^2) :
    sift t p = 1+(Nat.primeCounting t - Nat.primeCounting (p-1)) := by
  by_cases high : p≤t
  · have suc : p-1+1=p := Nat.sub_add_cancel hp.pos
    have cube : t<(p-1+1)^3 := by rw [suc]; exact easy.trans_le (Nat.pow_le_pow_right hp.pos (by decide : 2≤3))
    have count := meissel (x:=t) (y:=p-1) (z:=p-1) positive ((Nat.sub_le p 1).trans high) cube (by simpa only [suc] using easy)
    have none : (Nat.primesLE (p-1)).filter (p-1 < ·) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hm
      exact (mem_filter.mp hm).2.not_ge (Nat.le_of_mem_primesLE (mem_filter.mp hm).1)
    simp only [none,sum_empty,Nat.add_zero,Nat.primesLE_card_eq_primeCounting] at count
    have same : sift t p + Nat.primeCounting (p-1) = 1 + Nat.primeCounting t :=
      (congrArg (fun m : ℕ => m + Nat.primeCounting (p-1)) card_ext).trans count
    have order := Nat.monotone_primeCounting ((Nat.sub_le p 1).trans high)
    omega
  · have eq : (Icc 1 t).filter (fun n => ∀ q ∈ Nat.primesLE (p-1), ¬q ∣ n) = {1} := by
      ext n
      simp only [mem_filter,mem_Icc,mem_singleton]
      constructor
      · rintro ⟨⟨np,nt⟩,none⟩
        by_contra ne
        have pr := Nat.minFac_prime ne
        have le := Nat.minFac_le np
        exact none n.minFac (Nat.mem_primesLE.mpr ⟨by omega,pr⟩) (Nat.minFac_dvd n)
      · rintro rfl
        exact ⟨⟨le_rfl,positive⟩,fun q mem => (Nat.prime_of_mem_primesLE mem).not_dvd_one⟩
    have ord := Nat.monotone_primeCounting (show t≤p-1 by omega)
    rw [sift,eq,card_singleton,Nat.sub_eq_zero_of_le ord,Nat.add_zero]

private theorem arg_cut {x d p : ℕ} (dp : 0<d) (pp : 0<p) : x/(d*p)<p^2 ↔ x/p^3<d := by
  rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos dp pp),Nat.div_lt_iff_lt_mul (pow_pos pp 3)]
  ring_nf

def swap (e : Edge) : Edge := ⟨e.2,e.1⟩

private theorem pair_iff {x y : ℕ} (cutoff : y≤32768) (hx : 11092009835083≤x) (e : Edge) :
    e∈(edges y).filter (fun a => arg x a<a.2^2) ↔ swap e∈pairs x y := by
  rcases e with ⟨d,p⟩
  constructor
  · rintro hm
    obtain ⟨edge,sm⟩ := mem_filter.mp hm
    change x/(d*p)<p^2 at sm
    obtain ⟨dy,_,pr,_,before⟩ := edge_info edge
    have dp := easy_denom cutoff hx edge sm
    refine mem_sigma.mpr ⟨Nat.mem_primesLE.mpr ⟨before.le.trans dy,pr⟩,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨dy,dp⟩,?_⟩⟩
    exact max_lt before ((arg_cut dp.pos pr.pos).mp sm)
  · intro hm
    obtain ⟨pf,df⟩ := mem_sigma.mp hm
    obtain ⟨_,pr⟩ := Nat.mem_primesLE.mp pf
    obtain ⟨dm,gap⟩ := mem_filter.mp df
    obtain ⟨dy,dp⟩ := Nat.mem_primesLE.mp dm
    change p.Prime at pr; change d.Prime at dp; change d≤y at dy
    change max p (x/p^3)<d at gap
    obtain ⟨before,cube⟩ := max_lt_iff.mp gap
    have sm := (arg_cut dp.pos pr.pos).mpr cube
    have pb := big_easy hx (dy.trans cutoff) dp.pos pr.pos sm
    have cross : y<d*p := lt_of_lt_of_le (cutoff.trans_lt (by decide : 32768<183*182))
      (Nat.mul_le_mul (by omega) (by omega))
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨dp.pos,dy⟩,dp.squarefree⟩,?_⟩,cross⟩,sm⟩
    apply Nat.mem_primesLE.mpr
    refine ⟨?_,pr⟩
    simp only [if_neg dp.ne_one,dp.minFac_eq]
    omega

/-- All the easy terms reduce to ranks for ordered pairs of primes. -/
theorem easy_sum (x y : ℕ) (cutoff : y≤32768) (hx : 11092009835083≤x) :
    (∑ e ∈ (edges y).filter (fun a => arg x a<a.2^2), value x e) = ∑ e ∈ pairs x y, easyWeight x e.1 e.2 := by
  apply sum_bij (fun e _ => swap e)
  · exact fun e he => (pair_iff cutoff hx e).mp he
  · intro e _ g _ eq; exact congrArg swap eq
  · intro e he; exact ⟨swap e,(pair_iff cutoff hx (swap e)).mpr he,rfl⟩
  · rintro ⟨d,p⟩ he
    obtain ⟨edge,sm⟩ := mem_filter.mp he
    change x/(d*p)<p^2 at sm
    obtain ⟨dy,_,pr,_,before⟩ := edge_info edge
    have dp := easy_denom cutoff hx edge sm
    have cap : d*p≤x := (Nat.mul_le_mul (dy.trans cutoff) (before.le.trans (dy.trans cutoff))).trans (by omega : 32768*32768≤x)
    have pos : 0<x/(d*p) := Nat.div_pos cap (Nat.mul_pos dp.pos pr.pos)
    simpa only [value,arg,swap,easyWeight,moebius_apply_prime dp,neg_neg,one_mul,Nat.mul_comm d p]
      using congrArg (fun n : ℕ => (n : ℤ)) (sift_easy pos pr sm)

/-- Each hard term has its sieving prime bounded by the fourth root. -/
theorem hard_prime_bound {x y : ℕ} {e : Edge} (he : e∈edges y) (hard : e.2^2≤arg x e) : e.2^4≤x := by
  rcases e with ⟨d,p⟩
  obtain ⟨_,_,pr,_,before⟩ := edge_info he
  have h := (Nat.le_div_iff_mul_le (Nat.mul_pos (pr.pos.trans before) pr.pos)).mp hard
  change p^2*(d*p)≤x at h
  calc p^4 = p^2*(p*p) := by ring
       _ ≤ p^2*(d*p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ before.le)
       _ ≤ x := h

theorem easy_prime_gt {x y : ℕ} (cutoff : y≤32768) (hx : 11092009835083≤x)
    {e : Edge} (mem : e∈edges y) (easy : arg x e<e.2^2) : 181<e.2 := by
  rcases e with ⟨d,p⟩
  obtain ⟨dy,_,pr,_,pd⟩ := edge_info mem
  exact big_easy hx (dy.trans cutoff) (pr.pos.trans pd) pr.pos easy

end
end PrimeResidues.Residual


/-! Numerical bounds on the ranks and sieve stages still needed by A247824. -/
namespace PrimeResidues.Residual
open Finset

/-- The largest hard sieving prime at the first endpoint is at most 1,824. -/
theorem hard_stage_a {e : Edge} (he : e∈edges 32768) (h : e.2^2≤arg 11092009835083 e) : e.2≤1824 := by
  have large := hard_prime_bound he h
  by_contra! too
  have jump : 1825^4 ≤ e.2^4 := Nat.pow_le_pow_left too 4
  omega

/-- The larger endpoint only requires hard stages through 2,342. -/
theorem hard_stage_b {e : Edge} (he : e∈edges 32768) (h : e.2^2≤arg 30110134441897 e) : e.2≤2342 := by
  have large := hard_prime_bound he h
  by_contra! too
  have jump : 2343^4 ≤ e.2^4 := Nat.pow_le_pow_left too 4
  omega

/-- Every rank argument in an ordered easy pair is at most the square root. -/
theorem pair_arg_le_sqrt {x y p d : ℕ} (h : (⟨p,d⟩:Edge)∈pairs x y) : x/(p*d) ≤ Nat.sqrt x := by
  obtain ⟨pm,dm⟩ := mem_sigma.mp h
  obtain ⟨dm,gap⟩ := mem_filter.mp dm
  obtain ⟨_,pp⟩ := Nat.mem_primesLE.mp pm
  obtain ⟨_,dp⟩ := Nat.mem_primesLE.mp dm
  change max p (x/p^3)<d at gap
  change p.Prime at pp
  change d.Prime at dp
  obtain ⟨lt,cut⟩ := max_lt_iff.mp gap
  have qlt : x/(p*d)<p*p := by
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos pp.pos dp.pos)]
    have bound := (Nat.div_lt_iff_lt_mul (pow_pos pp.pos 3)).mp cut
    convert bound using 1; ring
  let q := x/(p*d)
  apply Nat.le_sqrt.mpr
  calc q*q ≤ q*(p*p) := Nat.mul_le_mul_left q qlt.le
       _ ≤ q*(p*d) := Nat.mul_le_mul_left q (Nat.mul_le_mul_left p lt.le)
       _ ≤ x := Nat.div_mul_le_self x (p*d)
end PrimeResidues.Residual


/-! Identify the mathematical easy-leaf sum with the first subgoal of each endpoint. -/
namespace PrimeResidues.EasyStatement
open Finset ArithmeticFunction PrimeResidues.Residual

def rawSum (x y : ℕ) : ℤ :=
  let E := ((Icc 1 y).filter Squarefree).sigma (fun d => Nat.primesLE (if d=1 then y else d.minFac-1))
  let cut := E.filter (fun e => ¬ e.1*e.2 ≤ y)
  let R := cut.filter (fun e => 23<e.2)
  let good := fun p n : ℕ => ((List.range (p-1+1)).filter (fun q : ℕ => decide q.Prime)).reverse.all (fun q => decide (¬q ∣ n))
  ∑ e ∈ R.filter (fun e => x/(e.1*e.2)<e.2^2), -moebius e.1 *
    (((Icc 1 (x/(e.1*e.2))).filter (fun n => good e.2 n)).card : ℤ)

private theorem same_count (p t : ℕ) :
    ((Icc 1 t).filter (fun n => ((List.range (p-1+1)).filter (fun q : ℕ => decide q.Prime)).reverse.all
      (fun q => decide (¬q ∣ n)))).card = sift t p := by
  unfold sift
  congr 1
  ext n
  simp only [mem_filter,Nat.mem_primesLE,List.all_eq_true,List.mem_reverse,List.mem_filter,List.mem_range,
    decide_eq_true_eq,Nat.lt_succ_iff]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4200000 in
theorem to_pairs (x y : ℕ) (cutoff : y≤32768) (hx : 11092009835083≤x) :
    rawSum x y = ∑ e ∈ pairs x y, easyWeight x e.1 e.2 := by
  rw [←easy_sum x y cutoff hx]
  let E := ((Icc 1 y).filter Squarefree).sigma (fun d => Nat.primesLE (if d=1 then y else d.minFac-1))
  let cut := E.filter (fun e => ¬ e.1*e.2 ≤ y)
  have sets : ((cut.filter (fun e => 23<e.2)).filter (fun e => x/(e.1*e.2)<e.2^2)) =
      (edges y).filter (fun e => arg x e<e.2^2) := by
    have c : cut=edges y := by
      ext e
      simp only [cut,E,edges,mem_filter,not_le]
    rw [c]
    ext e
    constructor
    · intro h
      obtain ⟨sub,sm⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp sub).1,sm⟩
    · intro h
      obtain ⟨inSet,sm⟩ := mem_filter.mp h
      have big := easy_prime_gt cutoff hx inSet sm
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨inSet,by omega⟩,sm⟩
  unfold rawSum
  apply sum_congr sets
  intro e _
  exact congrArg (fun n : ℕ => -moebius e.1*(n:ℤ)) (same_count e.2 (arg x e))
end PrimeResidues.EasyStatement


/-! Rank and inverse lookup on a finite, strictly increasing table of primes. -/

namespace PrimeResidues.TableIndex
open Finset

theorem filter_image {n y : ℕ} {f : ℕ → ℕ} (complete : (range n).image f=Nat.primesLE y) (z : ℕ) :
    ((range n).filter (fun j => f j ≤ z)).image f = Nat.primesLE (min y z) := by
  ext p
  constructor
  · intro h
    obtain ⟨i,hm,rfl⟩ := mem_image.mp h
    obtain ⟨inside,low⟩ := mem_filter.mp hm
    obtain ⟨fy,pr⟩ := Nat.mem_primesLE.mp (complete ▸ mem_image_of_mem f inside)
    exact Nat.mem_primesLE.mpr ⟨le_min fy low,pr⟩
  · intro h
    obtain ⟨low,pr⟩ := Nat.mem_primesLE.mp h
    obtain ⟨py,pz⟩ := le_min_iff.mp low
    have hm : p∈(range n).image f := complete ▸ Nat.mem_primesLE.mpr ⟨py,pr⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,pz⟩,rfl⟩

theorem cut {n y : ℕ} {f : ℕ → ℕ} (sorted : ∀ i<n, ∀ j<n, i<j → f i<f j)
    (complete : (range n).image f=Nat.primesLE y) (z : ℕ) {j : ℕ} (hj : j<n) :
    f j≤z ↔ j<Nat.primeCounting (min y z) := by
  let good := (range n).filter (fun i => f i≤z)
  have card : Nat.primeCounting (min y z)=good.card := by
    rw [←Nat.primesLE_card_eq_primeCounting,←filter_image complete,card_image_of_injOn]
    intro a ha b hb eq
    have an := mem_range.mp (mem_filter.mp ha).1
    have bn := mem_range.mp (mem_filter.mp hb).1
    rcases lt_trichotomy a b with ab|ab|ba
    · exact ((sorted a an b bn ab).ne eq).elim
    · exact ab
    · exact ((sorted b bn a an ba).ne eq.symm).elim
  rw [card]
  constructor
  · intro low
    have sub : range (j+1) ⊆ good := by
      intro i hi
      have ij := mem_range.mp hi
      have inn : i<n := by omega
      refine mem_filter.mpr ⟨mem_range.mpr inn,?_⟩
      rcases (show i≤j by omega).eq_or_lt with same|lt
      · simpa only [same] using low
      · exact (sorted _ inn _ hj lt).le.trans low
    have bound := card_le_card sub
    simpa only [card_range,Nat.succ_le_iff] using bound
  · intro inRank
    by_contra! high
    have sub : good ⊆ range j := by
      intro i hi
      have ⟨inn,low⟩ := mem_filter.mp hi
      rw [mem_range]
      rcases lt_trichotomy i j with ij|eq|ji
      · exact ij
      · subst i; omega
      · exact ((sorted _ hj _ (mem_range.mp inn) ji).not_ge (low.trans high.le)).elim
    have bound := card_le_card sub
    rw [card_range] at bound
    omega

theorem prime_rank {n y : ℕ} {f : ℕ → ℕ} (sorted : ∀ i<n, ∀ j<n, i<j → f i<f j)
    (complete : (range n).image f=Nat.primesLE y) {i : ℕ} (hi : i<n) :
    Nat.primeCounting (f i-1) = i := by
  have fp := Nat.mem_primesLE.mp (complete ▸ mem_image_of_mem f (mem_range.mpr hi))
  have ltY : f i-1 ≤ y := (Nat.sub_le _ _).trans fp.1
  have rankle : Nat.primeCounting (f i-1) ≤ i := by
    by_contra! too
    have l := (cut sorted complete (f i-1) hi).mpr (by simpa only [min_eq_right ltY] using too)
    have pos := fp.2.pos
    omega
  apply le_antisymm rankle
  rcases Nat.eq_zero_or_pos i with small|pos
  · omega
  · have below : i-1 < i := by omega
    have less := sorted _ (below.trans hi) _ hi below
    have r := (cut sorted complete (f i-1) (below.trans hi)).mp (by omega)
    rw [min_eq_right ltY] at r
    omega

end PrimeResidues.TableIndex


/-! Indexed prime rows for the A247824 easy leaves, with an independently clipped
upper divisor for rows whose quotient dips below the sieving prime. -/
namespace PrimeResidues.EasyIndex
open Finset Astra247824.Table Astra247824.DenseRank PrimeResidues.Residual

private theorem full_list :
    (∀ i<4525, ∀ j<4525, i<j → primeAt i<primeAt j) ∧ (range 4525).image primeAt=Nat.primesLE 43399 := by
  have tab := agrees PrimeResidues.EasyTable.at43399
  have sort : (List.ofFn (fun i : Fin 4525 => primeAt i.val)).Pairwise (· < ·) := by
    rw [tab]
    exact List.pairwise_lt_range.filter _
  constructor
  · intro i hi j hj lt
    exact (List.pairwise_ofFn.mp sort) (i:=⟨i,hi⟩) (j:=⟨j,hj⟩) lt
  · ext q
    have cover := congrArg (fun l : List ℕ => q∈l) tab
    simpa only [mem_image,mem_range,List.mem_ofFn,List.mem_filter,List.mem_range,
      decide_eq_true_eq, Nat.mem_primesLE,Fin.exists_iff, Nat.lt_succ_iff, exists_prop] using (Iff.of_eq cover)

private theorem at32768 : Nat.primeCounting 32768=3512 := by
  rw [←denseRank_correct (by decide : 32768≤9041343)]
  decide +kernel

theorem table :
    (∀ i<3512, ∀ j<3512, i<j → primeAt i<primeAt j) ∧ (range 3512).image primeAt=Nat.primesLE 32768 := by
  constructor
  · intro i hi j hj; exact full_list.1 i (by omega) j (by omega)
  · have same : (range 4525).filter (fun j => primeAt j≤32768) = range 3512 := by
      ext j
      simp only [mem_filter,mem_range]
      by_cases high : j<4525
      · have cut := TableIndex.cut full_list.1 full_list.2 32768 high
        rw [show min 43399 32768=32768 by decide,at32768] at cut
        simp only [high,true_and,cut]
      · exact iff_of_false (fun h => high h.1)
          (fun h => high (h.trans (by decide : 3512<4525)))
    have image := TableIndex.filter_image full_list.2 32768
    simpa only [same,show min 43399 32768=32768 by decide] using image

private theorem injective : Set.InjOn primeAt ↑(range 3512) := by
  intro a ha b hb eq
  have an := mem_range.mp ha
  have bn := mem_range.mp hb
  rcases lt_trichotomy a b with lt|same|gt
  · exact ((table.1 a an b bn lt).ne eq).elim
  · exact same
  · exact ((table.1 b bn a an gt).ne eq.symm).elim

theorem clipped (v : ℕ) : denseRank (min 32768 v)=Nat.primeCounting (min 32768 v) :=
  denseRank_correct ((min_le_left _ _).trans (by decide : 32768≤9041343))

theorem above (v : ℕ) : (Ico (denseRank (min 32768 v)) 3512).image primeAt =
    (Nat.primesLE 32768).filter (v<·) := by
  ext d
  rw [mem_image,mem_filter,←table.2,mem_image]
  constructor
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨lo,hi⟩ := mem_Ico.mp hj
    refine ⟨⟨j,mem_range.mpr hi,rfl⟩,?_⟩
    have cut := TableIndex.cut table.1 table.2 v hi
    rw [clipped] at lo
    omega
  · rintro ⟨⟨j,hj,rfl⟩,low⟩
    have hi := mem_range.mp hj
    have cut := TableIndex.cut table.1 table.2 v hi
    refine ⟨j,mem_Ico.mpr ⟨?_,hi⟩,rfl⟩
    rw [clipped]
    omega

/-- Sum the easy terms by consecutive indices in the two prime lists. -/
theorem indexed (x : ℕ) : (∑ e ∈ pairs x 32768, easyWeight x e.1 e.2) =
    ∑ i ∈ range 3512, ∑ j ∈ Ico (denseRank (min 32768 (max (primeAt i) (x/(primeAt i)^3)))) 3512,
      easyWeight x (primeAt i) (primeAt j) := by
  rw [pairs,sum_sigma]
  rw [←table.2,Finset.sum_image injective]
  apply sum_congr rfl
  intro i _
  rw [table.2,←above,Finset.sum_image]
  exact injective.mono (fun j hj => mem_range.mpr (mem_Ico.mp hj).2)

end PrimeResidues.EasyIndex


/-! Finite weighted sums over clipped prime-index intervals. -/
namespace PrimeResidues.RowAlgebra
open Finset Astra247824.DenseRank Astra247824.Table
theorem cell_sum (n lo hi : ℕ) (_ordered : lo≤hi) (within : hi≤n)
    (c : ℕ) (r : ℕ → ℕ) (w : ℕ → ℤ)
    (piece : ∀ j ∈ Ico lo n, w j = 1 + if j<hi then (r j:ℤ)-c else 0) :
    (∑ j ∈ Ico lo n, w j) = (n-lo : ℕ) + (∑ j ∈ Ico lo hi, (r j:ℤ)) - (c*(hi-lo) : ℕ) := by
  rw [sum_congr rfl piece,sum_add_distrib,←Finset.sum_filter]
  have cut : (Ico lo n).filter (·<hi) = Ico lo hi := by
    ext a; simp only [mem_filter,mem_Ico]; omega
  rw [cut,sum_sub_distrib]
  simp only [Finset.sum_const,Nat.card_Ico, nsmul_eq_mul, Nat.cast_mul]
  ring

theorem rank_suffix (z lo hi : ℕ) (cut : lo≤hi) (cap : hi≤4525) :
    (∑ j ∈ Ico lo hi, (denseRank (z/primeAt j):ℤ)) = (quickRow z lo : ℤ) - (quickRow z hi : ℤ) := by
  rw [quickRow_spec _ _ (cut.trans cap),quickRow_spec _ _ cap,upperSlice,upperSlice]
  have eq := Finset.sum_Ico_consecutive (f:=fun j => denseRank (z/primeAt j)) cut cap
  have eqInt := congrArg (fun n : ℕ => (n : ℤ)) eq
  push_cast at eqInt ⊢
  omega

end PrimeResidues.RowAlgebra


/-! Rank evaluation of one clipped row of the A247824 easy-leaf sum. -/
namespace PrimeResidues.EasyEval
open Finset Astra247824.DenseRank Astra247824.Table PrimeResidues.Residual PrimeResidues.EasyIndex

def first (x p : ℕ) := denseRank (min 32768 (max p (x/p^3)))
def last (x p : ℕ) := max (first x p) (denseRank (min 32768 (x/(p*p))))
def row (x i : ℕ) : ℤ :=
  let p := primeAt i
  let lo := first x p
  if 3512≤lo then 0 else
  let hi := last x p
  let total : ℤ := 3512-lo
  if hi=lo then total else total + (quickRow (x/p) lo : ℤ) - (quickRow (x/p) hi : ℤ) - (i*(hi-lo) : ℕ)

private theorem ranked (p d z : ℕ) (pp : 0<p) (dp : 0<d) : p≤z/d ↔ d≤z/p := by
  rw [Nat.le_div_iff_mul_le dp,Nat.le_div_iff_mul_le pp,Nat.mul_comm]

private theorem finite_rank (v : ℕ) : denseRank (min 32768 v) ≤ 3512 := by
  rw [clipped]
  have h := Nat.monotone_primeCounting (min_le_left 32768 v)
  have val : Nat.primeCounting 32768=3512 := by
    rw [←denseRank_correct (by decide : 32768≤9041343)]
    decide +kernel
  exact h.trans val.le

private theorem quotient_bound {x p d : ℕ} (pp : 0<p) (dp : 0<d)
    (pd : p<d) (cut : x/p^3<d) : x/(p*d) ≤ Nat.sqrt x := by
  have small : x/(p*d)<p*p := by
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos pp dp)]
    have bound := (Nat.div_lt_iff_lt_mul (pow_pos pp 3)).mp cut
    convert bound using 1; ring
  let q := x/(p*d)
  apply Nat.le_sqrt.mpr
  calc q*q ≤ q*(p*p) := Nat.mul_le_mul_left q small.le
       _ ≤ q*(p*d) := Nat.mul_le_mul_left q (Nat.mul_le_mul_left p pd.le)
       _ ≤ x := Nat.div_mul_le_self x (p*d)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
theorem eval (x i : ℕ) (ix : i<3512) (hroot : Nat.sqrt x≤9041343) :
    (∑ j ∈ Ico (first x (primeAt i)) 3512, easyWeight x (primeAt i) (primeAt j)) = row x i := by
  let p := primeAt i
  let z := x/p
  let lo := first x p
  let mid := denseRank (min 32768 (x/(p*p)))
  let hi := max lo mid
  have prin := Nat.mem_primesLE.mp (table.2 ▸ mem_image_of_mem primeAt (mem_range.mpr ix))
  have ppos : 0<p := prin.2.pos
  have indexrank : Nat.primeCounting (p-1)=i := TableIndex.prime_rank table.1 table.2 ix
  have loCap : lo≤3512 := finite_rank _
  have cap : hi≤3512 := max_le loCap (finite_rank _)
  have lh : lo≤hi := le_max_left ..
  have cell (j : ℕ) (jm : j∈Ico lo 3512) : easyWeight x p (primeAt j) =
      1 + if j<hi then (denseRank (z/primeAt j) : ℤ)-i else 0 := by
    obtain ⟨low,jn⟩ := mem_Ico.mp jm
    let d := primeAt j
    have din := Nat.mem_primesLE.mp (table.2 ▸ mem_image_of_mem primeAt (mem_range.mpr jn))
    have dpos : 0<d := din.2.pos
    have bracket := TableIndex.cut table.1 table.2 (x/(p*p)) jn
    change d≤x/(p*p) ↔ j<Nat.primeCounting (min 32768 (x/(p*p))) at bracket
    rw [←clipped] at bracket
    change d≤x/(p*p) ↔ j < mid at bracket
    have qbound : p≤z/d ↔ j<hi := by
      rw [ranked _ _ _ ppos dpos]
      have zeq : z/p = x/(p*p) := Nat.div_div_eq_div_mul _ _ _
      rw [zeq,bracket]
      dsimp only [hi]
      omega
    have lowerRank : Nat.primeCounting (min 32768 (max p (x/p^3))) ≤ j := by
      rw [←clipped]
      exact low
    have larger : max p (x/p^3) < d := by
      apply lt_of_not_ge
      intro small
      exact (Nat.not_lt_of_ge lowerRank) ((TableIndex.cut table.1 table.2 _ jn).mp small)
    have cover := (quotient_bound ppos dpos (max_lt_iff.mp larger).1 (max_lt_iff.mp larger).2).trans hroot
    have split : z/d=x/(p*d) := Nat.div_div_eq_div_mul _ _ _
    have lead := denseRank_correct (n:=z/d) (split.le.trans cover)
    change (↑(1+(Nat.primeCounting (x/(p*d))-Nat.primeCounting (p-1))) : ℤ) = _
    rw [←split,indexrank]
    by_cases inside : j<hi
    · have ord := Nat.monotone_primeCounting ((Nat.sub_le p 1).trans (qbound.mpr inside))
      rw [indexrank] at ord
      rw [if_pos inside]
      change _ = 1+((denseRank (z/d):ℤ)-i)
      rw [lead,Nat.cast_add,Nat.cast_one, Nat.cast_sub ord]
    · have short : z/d≤p-1 := by have := not_imp_not.mpr qbound.mp inside; omega
      have ord := Nat.monotone_primeCounting short
      rw [indexrank] at ord
      rw [if_neg inside,Nat.sub_eq_zero_of_le ord]
      norm_num
  have formula := RowAlgebra.cell_sum 3512 lo hi lh cap i (fun j => denseRank (z/primeAt j))
    (fun j => easyWeight x p (primeAt j)) cell
  rw [RowAlgebra.rank_suffix z lo hi lh (cap.trans (by decide))] at formula
  change (∑ j ∈ Ico lo 3512, easyWeight x p (primeAt j)) = _
  rw [formula]
  change _ = if 3512≤lo then 0 else if hi=lo then (3512:ℤ)-lo else
    3512-lo+(quickRow z lo:ℤ)-(quickRow z hi:ℤ)-(i*(hi-lo):ℕ)
  rw [Nat.cast_sub loCap]
  by_cases h : 3512≤lo
  · have same : hi=lo := by omega
    rw [if_pos h,same,Nat.sub_self,Nat.mul_zero]
    simp only [Nat.cast_zero,sub_zero,sub_self,add_zero]
    omega
  · rw [if_neg h]
    split_ifs with same
    · rw [same,Nat.sub_self,Nat.mul_zero]
      ring_nf
    · ring_nf

end PrimeResidues.EasyEval


namespace PrimeResidues.EasyTotals
open Finset

theorem total (row : ℕ → ℤ) (block : ℕ → ℕ → ℤ)
    (base : ∀ i, block 0 i = if i<3512 then row i else 0)
    (next : ∀ k i, block (k+1) i = block k i + block k (i+2^k)) :
    block 12 0 = ∑ i ∈ range 3512, row i := by
  have run (k i : ℕ) : block k i =
      ∑ j ∈ range (2^k), if i+j<3512 then row (i+j) else 0 := by
    induction k generalizing i with
    | zero => simp [base]
    | succ k ih =>
      rw [next,ih,ih,pow_succ,show 2^k*2=2^k+2^k by omega,Finset.sum_range_add]
      simp only [Nat.add_assoc]
  rw [run]
  simp only [Nat.zero_add]
  change (∑ d ∈ range (3512+584), if d<3512 then row d else 0) = _
  rw [Finset.sum_range_add]
  have extra : (∑ d ∈ range 584, if 3512+d<3512 then row (3512+d) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro d _
    exact if_neg (by omega)
  rw [extra,add_zero]
  apply sum_congr rfl
  intro d hd
  exact if_pos (mem_range.mp hd)

end PrimeResidues.EasyTotals


/-! Signed sums of aliquots in the easy-leaf part of the A247824 sieve. -/
namespace PrimeResidues.EasyNumbers
open Astra247824.DenseRank Astra247824.Table

def first (x p : ℕ) := denseRank (min 32768 (max p (x/p^3)))
def last (x p : ℕ) := max (first x p) (denseRank (min 32768 (x/(p*p))))
def row (x i : ℕ) : ℤ :=
  let p := primeAt i
  let lo := first x p
  if 3512≤lo then 0 else
  let hi := last x p
  let total : ℤ := 3512-lo
  if hi=lo then total else total + (quickRow (x/p) lo : ℤ) - (quickRow (x/p) hi : ℤ) - (i*(hi-lo) : ℕ)

def block : ℕ → ℕ → ℕ → ℤ
  | 0,x,i => if i<3512 then row x i else 0
  | k+1,x,i => block k x i + block k x (i+2^k)

private theorem combine {k x i : ℕ} {l r : ℤ} (left : block k x i = l) (right : block k x (i+2^k)=r) :
    block (k+1) x i = l+r := congrArg₂ (·+·) left right

set_option maxRecDepth 150000 in
set_option maxHeartbeats 180000000 in
section
private theorem b4_0 : block 4 30110134441897 0 = 0 := by decide +kernel
private theorem b4_16 : block 4 30110134441897 16 = 0 := by decide +kernel
private theorem b4_32 : block 4 30110134441897 32 = 0 := by decide +kernel
private theorem b4_48 : block 4 30110134441897 48 = 0 := by decide +kernel
private theorem b4_64 : block 4 30110134441897 64 = 0 := by decide +kernel
private theorem b4_80 : block 4 30110134441897 80 = 0 := by decide +kernel
private theorem b4_96 : block 4 30110134441897 96 = 0 := by decide +kernel
private theorem b4_112 : block 4 30110134441897 112 = 0 := by decide +kernel
private theorem b4_128 : block 4 30110134441897 128 = 0 := by decide +kernel
private theorem b4_144 : block 4 30110134441897 144 = 0 := by decide +kernel
private theorem b4_160 : block 4 30110134441897 160 = 330512748 := by decide +kernel
private theorem b4_176 : block 4 30110134441897 176 = 1255832235 := by decide +kernel
private theorem b4_192 : block 4 30110134441897 192 = 2105942995 := by decide +kernel
private theorem b4_208 : block 4 30110134441897 208 = 2697799423 := by decide +kernel
private theorem b4_224 : block 4 30110134441897 224 = 3183978573 := by decide +kernel
private theorem b4_240 : block 4 30110134441897 240 = 3517359653 := by decide +kernel
private theorem b4_256 : block 4 30110134441897 256 = 3779312161 := by decide +kernel
private theorem b4_272 : block 4 30110134441897 272 = 4025711676 := by decide +kernel
private theorem b4_288 : block 4 30110134441897 288 = 4198886160 := by decide +kernel
private theorem b4_304 : block 4 30110134441897 304 = 4339228250 := by decide +kernel
private theorem b4_320 : block 4 30110134441897 320 = 4437333594 := by decide +kernel
private theorem b4_336 : block 4 30110134441897 336 = 4500897775 := by decide +kernel
private theorem b4_352 : block 4 30110134441897 352 = 4301803995 := by decide +kernel
private theorem b4_368 : block 4 30110134441897 368 = 3982289871 := by decide +kernel
private theorem b4_384 : block 4 30110134441897 384 = 3747698088 := by decide +kernel
private theorem b4_400 : block 4 30110134441897 400 = 3540632455 := by decide +kernel
private theorem b4_416 : block 4 30110134441897 416 = 3324619260 := by decide +kernel
private theorem b4_432 : block 4 30110134441897 432 = 3121687138 := by decide +kernel
private theorem b4_448 : block 4 30110134441897 448 = 2935293632 := by decide +kernel
private theorem b4_464 : block 4 30110134441897 464 = 2783284197 := by decide +kernel
private theorem b4_480 : block 4 30110134441897 480 = 2633242176 := by decide +kernel
private theorem b4_496 : block 4 30110134441897 496 = 2511728691 := by decide +kernel
private theorem b4_512 : block 4 30110134441897 512 = 2389800549 := by decide +kernel
private theorem b4_528 : block 4 30110134441897 528 = 2271743865 := by decide +kernel
private theorem b4_544 : block 4 30110134441897 544 = 2167261529 := by decide +kernel
private theorem b4_560 : block 4 30110134441897 560 = 2065789709 := by decide +kernel
private theorem b4_576 : block 4 30110134441897 576 = 1973534449 := by decide +kernel
private theorem b4_592 : block 4 30110134441897 592 = 1881693951 := by decide +kernel
private theorem b4_608 : block 4 30110134441897 608 = 1798946584 := by decide +kernel
private theorem b4_624 : block 4 30110134441897 624 = 1722530485 := by decide +kernel
private theorem b4_640 : block 4 30110134441897 640 = 1647533690 := by decide +kernel
private theorem b4_656 : block 4 30110134441897 656 = 1579846814 := by decide +kernel
private theorem b4_672 : block 4 30110134441897 672 = 1520419825 := by decide +kernel
private theorem b4_688 : block 4 30110134441897 688 = 1456457226 := by decide +kernel
private theorem b4_704 : block 4 30110134441897 704 = 1396243949 := by decide +kernel
private theorem b4_720 : block 4 30110134441897 720 = 1347290656 := by decide +kernel
private theorem b4_736 : block 4 30110134441897 736 = 1295994757 := by decide +kernel
private theorem b4_752 : block 4 30110134441897 752 = 1248818622 := by decide +kernel
private theorem b4_768 : block 4 30110134441897 768 = 1206547877 := by decide +kernel
private theorem b4_784 : block 4 30110134441897 784 = 1158372274 := by decide +kernel
private theorem b4_800 : block 4 30110134441897 800 = 1117626776 := by decide +kernel
private theorem b4_816 : block 4 30110134441897 816 = 1081766149 := by decide +kernel
private theorem b4_832 : block 4 30110134441897 832 = 1042798488 := by decide +kernel
private theorem b4_848 : block 4 30110134441897 848 = 1005203788 := by decide +kernel
private theorem b4_864 : block 4 30110134441897 864 = 971504830 := by decide +kernel
private theorem b4_880 : block 4 30110134441897 880 = 939555808 := by decide +kernel
private theorem b4_896 : block 4 30110134441897 896 = 910009852 := by decide +kernel
private theorem b4_912 : block 4 30110134441897 912 = 878049513 := by decide +kernel
private theorem b4_928 : block 4 30110134441897 928 = 847148090 := by decide +kernel
private theorem b4_944 : block 4 30110134441897 944 = 818852087 := by decide +kernel
private theorem b4_960 : block 4 30110134441897 960 = 795776480 := by decide +kernel
private theorem b4_976 : block 4 30110134441897 976 = 770906836 := by decide +kernel
private theorem b4_992 : block 4 30110134441897 992 = 745922133 := by decide +kernel
private theorem b4_1008 : block 4 30110134441897 1008 = 721234573 := by decide +kernel
private theorem b4_1024 : block 4 30110134441897 1024 = 698970361 := by decide +kernel
private theorem b4_1040 : block 4 30110134441897 1040 = 677978063 := by decide +kernel
private theorem b4_1056 : block 4 30110134441897 1056 = 655909309 := by decide +kernel
private theorem b4_1072 : block 4 30110134441897 1072 = 636619775 := by decide +kernel
private theorem b4_1088 : block 4 30110134441897 1088 = 619178059 := by decide +kernel
private theorem b4_1104 : block 4 30110134441897 1104 = 600748443 := by decide +kernel
private theorem b4_1120 : block 4 30110134441897 1120 = 582900165 := by decide +kernel
private theorem b4_1136 : block 4 30110134441897 1136 = 565877685 := by decide +kernel
private theorem b4_1152 : block 4 30110134441897 1152 = 549550422 := by decide +kernel
private theorem b4_1168 : block 4 30110134441897 1168 = 535021012 := by decide +kernel
private theorem b4_1184 : block 4 30110134441897 1184 = 518739579 := by decide +kernel
private theorem b4_1200 : block 4 30110134441897 1200 = 504350431 := by decide +kernel
private theorem b4_1216 : block 4 30110134441897 1216 = 490352268 := by decide +kernel
private theorem b4_1232 : block 4 30110134441897 1232 = 475284187 := by decide +kernel
private theorem b4_1248 : block 4 30110134441897 1248 = 462353901 := by decide +kernel
private theorem b4_1264 : block 4 30110134441897 1264 = 449455667 := by decide +kernel
private theorem b4_1280 : block 4 30110134441897 1280 = 436150975 := by decide +kernel
private theorem b4_1296 : block 4 30110134441897 1296 = 423840566 := by decide +kernel
private theorem b4_1312 : block 4 30110134441897 1312 = 411485435 := by decide +kernel
private theorem b4_1328 : block 4 30110134441897 1328 = 399631063 := by decide +kernel
private theorem b4_1344 : block 4 30110134441897 1344 = 388426748 := by decide +kernel
private theorem b4_1360 : block 4 30110134441897 1360 = 377471972 := by decide +kernel
private theorem b4_1376 : block 4 30110134441897 1376 = 366746633 := by decide +kernel
private theorem b4_1392 : block 4 30110134441897 1392 = 355853971 := by decide +kernel
private theorem b4_1408 : block 4 30110134441897 1408 = 345757830 := by decide +kernel
private theorem b4_1424 : block 4 30110134441897 1424 = 336722857 := by decide +kernel
private theorem b4_1440 : block 4 30110134441897 1440 = 327561852 := by decide +kernel
private theorem b4_1456 : block 4 30110134441897 1456 = 318570386 := by decide +kernel
private theorem b4_1472 : block 4 30110134441897 1472 = 309791607 := by decide +kernel
private theorem b4_1488 : block 4 30110134441897 1488 = 301840729 := by decide +kernel
private theorem b4_1504 : block 4 30110134441897 1504 = 294052400 := by decide +kernel
private theorem b4_1520 : block 4 30110134441897 1520 = 285754710 := by decide +kernel
private theorem b4_1536 : block 4 30110134441897 1536 = 278128735 := by decide +kernel
private theorem b4_1552 : block 4 30110134441897 1552 = 270635784 := by decide +kernel
private theorem b4_1568 : block 4 30110134441897 1568 = 263197342 := by decide +kernel
private theorem b4_1584 : block 4 30110134441897 1584 = 255742160 := by decide +kernel
private theorem b4_1600 : block 4 30110134441897 1600 = 248339781 := by decide +kernel
private theorem b4_1616 : block 4 30110134441897 1616 = 241887121 := by decide +kernel
private theorem b4_1632 : block 4 30110134441897 1632 = 235362350 := by decide +kernel
private theorem b4_1648 : block 4 30110134441897 1648 = 228704243 := by decide +kernel
private theorem b4_1664 : block 4 30110134441897 1664 = 221791517 := by decide +kernel
private theorem b4_1680 : block 4 30110134441897 1680 = 215374701 := by decide +kernel
private theorem b4_1696 : block 4 30110134441897 1696 = 209514349 := by decide +kernel
private theorem b4_1712 : block 4 30110134441897 1712 = 203859910 := by decide +kernel
private theorem b4_1728 : block 4 30110134441897 1728 = 198615607 := by decide +kernel
private theorem b4_1744 : block 4 30110134441897 1744 = 193065699 := by decide +kernel
private theorem b4_1760 : block 4 30110134441897 1760 = 187535462 := by decide +kernel
private theorem b4_1776 : block 4 30110134441897 1776 = 182478300 := by decide +kernel
private theorem b4_1792 : block 4 30110134441897 1792 = 177705075 := by decide +kernel
private theorem b4_1808 : block 4 30110134441897 1808 = 172612489 := by decide +kernel
private theorem b4_1824 : block 4 30110134441897 1824 = 167927505 := by decide +kernel
private theorem b4_1840 : block 4 30110134441897 1840 = 163308966 := by decide +kernel
private theorem b4_1856 : block 4 30110134441897 1856 = 158563599 := by decide +kernel
private theorem b4_1872 : block 4 30110134441897 1872 = 154060100 := by decide +kernel
private theorem b4_1888 : block 4 30110134441897 1888 = 149368066 := by decide +kernel
private theorem b4_1904 : block 4 30110134441897 1904 = 144991965 := by decide +kernel
private theorem b4_1920 : block 4 30110134441897 1920 = 140710956 := by decide +kernel
private theorem b4_1936 : block 4 30110134441897 1936 = 136405893 := by decide +kernel
private theorem b4_1952 : block 4 30110134441897 1952 = 132500277 := by decide +kernel
private theorem b4_1968 : block 4 30110134441897 1968 = 128592731 := by decide +kernel
private theorem b4_1984 : block 4 30110134441897 1984 = 124639869 := by decide +kernel
private theorem b4_2000 : block 4 30110134441897 2000 = 121159832 := by decide +kernel
private theorem b4_2016 : block 4 30110134441897 2016 = 117569521 := by decide +kernel
private theorem b4_2032 : block 4 30110134441897 2032 = 113911606 := by decide +kernel
private theorem b4_2048 : block 4 30110134441897 2048 = 110467363 := by decide +kernel
private theorem b4_2064 : block 4 30110134441897 2064 = 107192500 := by decide +kernel
private theorem b4_2080 : block 4 30110134441897 2080 = 104024037 := by decide +kernel
private theorem b4_2096 : block 4 30110134441897 2096 = 100921486 := by decide +kernel
private theorem b4_2112 : block 4 30110134441897 2112 = 97849821 := by decide +kernel
private theorem b4_2128 : block 4 30110134441897 2128 = 94502076 := by decide +kernel
private theorem b4_2144 : block 4 30110134441897 2144 = 91250644 := by decide +kernel
private theorem b4_2160 : block 4 30110134441897 2160 = 88154454 := by decide +kernel
private theorem b4_2176 : block 4 30110134441897 2176 = 85270762 := by decide +kernel
private theorem b4_2192 : block 4 30110134441897 2192 = 82536187 := by decide +kernel
private theorem b4_2208 : block 4 30110134441897 2208 = 80108191 := by decide +kernel
private theorem b4_2224 : block 4 30110134441897 2224 = 77335374 := by decide +kernel
private theorem b4_2240 : block 4 30110134441897 2240 = 74764313 := by decide +kernel
private theorem b4_2256 : block 4 30110134441897 2256 = 72334782 := by decide +kernel
private theorem b4_2272 : block 4 30110134441897 2272 = 70000104 := by decide +kernel
private theorem b4_2288 : block 4 30110134441897 2288 = 67581965 := by decide +kernel
private theorem b4_2304 : block 4 30110134441897 2304 = 65289484 := by decide +kernel
private theorem b4_2320 : block 4 30110134441897 2320 = 62894659 := by decide +kernel
private theorem b4_2336 : block 4 30110134441897 2336 = 60682248 := by decide +kernel
private theorem b4_2352 : block 4 30110134441897 2352 = 58531701 := by decide +kernel
private theorem b4_2368 : block 4 30110134441897 2368 = 56464505 := by decide +kernel
private theorem b4_2384 : block 4 30110134441897 2384 = 54402231 := by decide +kernel
private theorem b4_2400 : block 4 30110134441897 2400 = 52399234 := by decide +kernel
private theorem b4_2416 : block 4 30110134441897 2416 = 50564776 := by decide +kernel
private theorem b4_2432 : block 4 30110134441897 2432 = 48671653 := by decide +kernel
private theorem b4_2448 : block 4 30110134441897 2448 = 46830707 := by decide +kernel
private theorem b4_2464 : block 4 30110134441897 2464 = 45040484 := by decide +kernel
private theorem b4_2480 : block 4 30110134441897 2480 = 43338375 := by decide +kernel
private theorem b4_2496 : block 4 30110134441897 2496 = 41586180 := by decide +kernel
private theorem b4_2512 : block 4 30110134441897 2512 = 39849651 := by decide +kernel
private theorem b4_2528 : block 4 30110134441897 2528 = 38242434 := by decide +kernel
private theorem b4_2544 : block 4 30110134441897 2544 = 36672012 := by decide +kernel
private theorem b4_2560 : block 4 30110134441897 2560 = 35120953 := by decide +kernel
private theorem b4_2576 : block 4 30110134441897 2576 = 33695961 := by decide +kernel
private theorem b4_2592 : block 4 30110134441897 2592 = 32200814 := by decide +kernel
private theorem b4_2608 : block 4 30110134441897 2608 = 30684424 := by decide +kernel
private theorem b4_2624 : block 4 30110134441897 2624 = 29368904 := by decide +kernel
private theorem b4_2640 : block 4 30110134441897 2640 = 28053994 := by decide +kernel
private theorem b4_2656 : block 4 30110134441897 2656 = 26794024 := by decide +kernel
private theorem b4_2672 : block 4 30110134441897 2672 = 25586392 := by decide +kernel
private theorem b4_2688 : block 4 30110134441897 2688 = 24368403 := by decide +kernel
private theorem b4_2704 : block 4 30110134441897 2704 = 23104009 := by decide +kernel
private theorem b4_2720 : block 4 30110134441897 2720 = 21897828 := by decide +kernel
private theorem b4_2736 : block 4 30110134441897 2736 = 20715922 := by decide +kernel
private theorem b4_2752 : block 4 30110134441897 2752 = 19623971 := by decide +kernel
private theorem b4_2768 : block 4 30110134441897 2768 = 18561703 := by decide +kernel
private theorem b4_2784 : block 4 30110134441897 2784 = 17555421 := by decide +kernel
private theorem b4_2800 : block 4 30110134441897 2800 = 16565271 := by decide +kernel
private theorem b4_2816 : block 4 30110134441897 2816 = 15622646 := by decide +kernel
private theorem b4_2832 : block 4 30110134441897 2832 = 14707385 := by decide +kernel
private theorem b4_2848 : block 4 30110134441897 2848 = 13826774 := by decide +kernel
private theorem b4_2864 : block 4 30110134441897 2864 = 12967966 := by decide +kernel
private theorem b4_2880 : block 4 30110134441897 2880 = 12158602 := by decide +kernel
private theorem b4_2896 : block 4 30110134441897 2896 = 11369795 := by decide +kernel
private theorem b4_2912 : block 4 30110134441897 2912 = 10568087 := by decide +kernel
private theorem b4_2928 : block 4 30110134441897 2928 = 9871564 := by decide +kernel
private theorem b4_2944 : block 4 30110134441897 2944 = 9175861 := by decide +kernel
private theorem b4_2960 : block 4 30110134441897 2960 = 8508028 := by decide +kernel
private theorem b4_2976 : block 4 30110134441897 2976 = 7827293 := by decide +kernel
private theorem b4_2992 : block 4 30110134441897 2992 = 7174514 := by decide +kernel
private theorem b4_3008 : block 4 30110134441897 3008 = 6558540 := by decide +kernel
private theorem b4_3024 : block 4 30110134441897 3024 = 6018839 := by decide +kernel
private theorem b4_3040 : block 4 30110134441897 3040 = 5493242 := by decide +kernel
private theorem b4_3056 : block 4 30110134441897 3056 = 4981669 := by decide +kernel
private theorem b4_3072 : block 4 30110134441897 3072 = 4469555 := by decide +kernel
private theorem b4_3088 : block 4 30110134441897 3088 = 3991277 := by decide +kernel
private theorem b4_3104 : block 4 30110134441897 3104 = 3572942 := by decide +kernel
private theorem b4_3120 : block 4 30110134441897 3120 = 3187226 := by decide +kernel
private theorem b4_3136 : block 4 30110134441897 3136 = 2795957 := by decide +kernel
private theorem b4_3152 : block 4 30110134441897 3152 = 2414477 := by decide +kernel
private theorem b4_3168 : block 4 30110134441897 3168 = 2075343 := by decide +kernel
private theorem b4_3184 : block 4 30110134441897 3184 = 1758292 := by decide +kernel
private theorem b4_3200 : block 4 30110134441897 3200 = 1457210 := by decide +kernel
private theorem b4_3216 : block 4 30110134441897 3216 = 1170901 := by decide +kernel
private theorem b4_3232 : block 4 30110134441897 3232 = 907859 := by decide +kernel
private theorem b4_3248 : block 4 30110134441897 3248 = 675349 := by decide +kernel
private theorem b4_3264 : block 4 30110134441897 3264 = 480318 := by decide +kernel
private theorem b4_3280 : block 4 30110134441897 3280 = 300236 := by decide +kernel
private theorem b4_3296 : block 4 30110134441897 3296 = 166980 := by decide +kernel
private theorem b4_3312 : block 4 30110134441897 3312 = 77683 := by decide +kernel
private theorem b4_3328 : block 4 30110134441897 3328 = 23298 := by decide +kernel
private theorem b4_3344 : block 4 30110134441897 3344 = 3015 := by decide +kernel
private theorem b4_3360 : block 4 30110134441897 3360 = 2296 := by decide +kernel
private theorem b4_3376 : block 4 30110134441897 3376 = 2040 := by decide +kernel
private theorem b4_3392 : block 4 30110134441897 3392 = 1784 := by decide +kernel
private theorem b4_3408 : block 4 30110134441897 3408 = 1528 := by decide +kernel
private theorem b4_3424 : block 4 30110134441897 3424 = 1272 := by decide +kernel
private theorem b4_3440 : block 4 30110134441897 3440 = 1016 := by decide +kernel
private theorem b4_3456 : block 4 30110134441897 3456 = 760 := by decide +kernel
private theorem b4_3472 : block 4 30110134441897 3472 = 504 := by decide +kernel
private theorem b4_3488 : block 4 30110134441897 3488 = 248 := by decide +kernel
private theorem b4_3504 : block 4 30110134441897 3504 = 28 := by decide +kernel
private theorem b4_3520 : block 4 30110134441897 3520 = 0 := by decide +kernel
private theorem b4_3536 : block 4 30110134441897 3536 = 0 := by decide +kernel
private theorem b4_3552 : block 4 30110134441897 3552 = 0 := by decide +kernel
private theorem b4_3568 : block 4 30110134441897 3568 = 0 := by decide +kernel
private theorem b4_3584 : block 4 30110134441897 3584 = 0 := by decide +kernel
private theorem b4_3600 : block 4 30110134441897 3600 = 0 := by decide +kernel
private theorem b4_3616 : block 4 30110134441897 3616 = 0 := by decide +kernel
private theorem b4_3632 : block 4 30110134441897 3632 = 0 := by decide +kernel
private theorem b4_3648 : block 4 30110134441897 3648 = 0 := by decide +kernel
private theorem b4_3664 : block 4 30110134441897 3664 = 0 := by decide +kernel
private theorem b4_3680 : block 4 30110134441897 3680 = 0 := by decide +kernel
private theorem b4_3696 : block 4 30110134441897 3696 = 0 := by decide +kernel
private theorem b4_3712 : block 4 30110134441897 3712 = 0 := by decide +kernel
private theorem b4_3728 : block 4 30110134441897 3728 = 0 := by decide +kernel
private theorem b4_3744 : block 4 30110134441897 3744 = 0 := by decide +kernel
private theorem b4_3760 : block 4 30110134441897 3760 = 0 := by decide +kernel
private theorem b4_3776 : block 4 30110134441897 3776 = 0 := by decide +kernel
private theorem b4_3792 : block 4 30110134441897 3792 = 0 := by decide +kernel
private theorem b4_3808 : block 4 30110134441897 3808 = 0 := by decide +kernel
private theorem b4_3824 : block 4 30110134441897 3824 = 0 := by decide +kernel
private theorem b4_3840 : block 4 30110134441897 3840 = 0 := by decide +kernel
private theorem b4_3856 : block 4 30110134441897 3856 = 0 := by decide +kernel
private theorem b4_3872 : block 4 30110134441897 3872 = 0 := by decide +kernel
private theorem b4_3888 : block 4 30110134441897 3888 = 0 := by decide +kernel
private theorem b4_3904 : block 4 30110134441897 3904 = 0 := by decide +kernel
private theorem b4_3920 : block 4 30110134441897 3920 = 0 := by decide +kernel
private theorem b4_3936 : block 4 30110134441897 3936 = 0 := by decide +kernel
private theorem b4_3952 : block 4 30110134441897 3952 = 0 := by decide +kernel
private theorem b4_3968 : block 4 30110134441897 3968 = 0 := by decide +kernel
private theorem b4_3984 : block 4 30110134441897 3984 = 0 := by decide +kernel
private theorem b4_4000 : block 4 30110134441897 4000 = 0 := by decide +kernel
private theorem b4_4016 : block 4 30110134441897 4016 = 0 := by decide +kernel
private theorem b4_4032 : block 4 30110134441897 4032 = 0 := by decide +kernel
private theorem b4_4048 : block 4 30110134441897 4048 = 0 := by decide +kernel
private theorem b4_4064 : block 4 30110134441897 4064 = 0 := by decide +kernel
private theorem b4_4080 : block 4 30110134441897 4080 = 0 := by decide +kernel
private theorem b5_0 : block 5 30110134441897 0 = 0 := combine b4_0 b4_16
private theorem b5_32 : block 5 30110134441897 32 = 0 := combine b4_32 b4_48
private theorem b5_64 : block 5 30110134441897 64 = 0 := combine b4_64 b4_80
private theorem b5_96 : block 5 30110134441897 96 = 0 := combine b4_96 b4_112
private theorem b5_128 : block 5 30110134441897 128 = 0 := combine b4_128 b4_144
private theorem b5_160 : block 5 30110134441897 160 = 1586344983 := combine b4_160 b4_176
private theorem b5_192 : block 5 30110134441897 192 = 4803742418 := combine b4_192 b4_208
private theorem b5_224 : block 5 30110134441897 224 = 6701338226 := combine b4_224 b4_240
private theorem b5_256 : block 5 30110134441897 256 = 7805023837 := combine b4_256 b4_272
private theorem b5_288 : block 5 30110134441897 288 = 8538114410 := combine b4_288 b4_304
private theorem b5_320 : block 5 30110134441897 320 = 8938231369 := combine b4_320 b4_336
private theorem b5_352 : block 5 30110134441897 352 = 8284093866 := combine b4_352 b4_368
private theorem b5_384 : block 5 30110134441897 384 = 7288330543 := combine b4_384 b4_400
private theorem b5_416 : block 5 30110134441897 416 = 6446306398 := combine b4_416 b4_432
private theorem b5_448 : block 5 30110134441897 448 = 5718577829 := combine b4_448 b4_464
private theorem b5_480 : block 5 30110134441897 480 = 5144970867 := combine b4_480 b4_496
private theorem b5_512 : block 5 30110134441897 512 = 4661544414 := combine b4_512 b4_528
private theorem b5_544 : block 5 30110134441897 544 = 4233051238 := combine b4_544 b4_560
private theorem b5_576 : block 5 30110134441897 576 = 3855228400 := combine b4_576 b4_592
private theorem b5_608 : block 5 30110134441897 608 = 3521477069 := combine b4_608 b4_624
private theorem b5_640 : block 5 30110134441897 640 = 3227380504 := combine b4_640 b4_656
private theorem b5_672 : block 5 30110134441897 672 = 2976877051 := combine b4_672 b4_688
private theorem b5_704 : block 5 30110134441897 704 = 2743534605 := combine b4_704 b4_720
private theorem b5_736 : block 5 30110134441897 736 = 2544813379 := combine b4_736 b4_752
private theorem b5_768 : block 5 30110134441897 768 = 2364920151 := combine b4_768 b4_784
private theorem b5_800 : block 5 30110134441897 800 = 2199392925 := combine b4_800 b4_816
private theorem b5_832 : block 5 30110134441897 832 = 2048002276 := combine b4_832 b4_848
private theorem b5_864 : block 5 30110134441897 864 = 1911060638 := combine b4_864 b4_880
private theorem b5_896 : block 5 30110134441897 896 = 1788059365 := combine b4_896 b4_912
private theorem b5_928 : block 5 30110134441897 928 = 1666000177 := combine b4_928 b4_944
private theorem b5_960 : block 5 30110134441897 960 = 1566683316 := combine b4_960 b4_976
private theorem b5_992 : block 5 30110134441897 992 = 1467156706 := combine b4_992 b4_1008
private theorem b5_1024 : block 5 30110134441897 1024 = 1376948424 := combine b4_1024 b4_1040
private theorem b5_1056 : block 5 30110134441897 1056 = 1292529084 := combine b4_1056 b4_1072
private theorem b5_1088 : block 5 30110134441897 1088 = 1219926502 := combine b4_1088 b4_1104
private theorem b5_1120 : block 5 30110134441897 1120 = 1148777850 := combine b4_1120 b4_1136
private theorem b5_1152 : block 5 30110134441897 1152 = 1084571434 := combine b4_1152 b4_1168
private theorem b5_1184 : block 5 30110134441897 1184 = 1023090010 := combine b4_1184 b4_1200
private theorem b5_1216 : block 5 30110134441897 1216 = 965636455 := combine b4_1216 b4_1232
private theorem b5_1248 : block 5 30110134441897 1248 = 911809568 := combine b4_1248 b4_1264
private theorem b5_1280 : block 5 30110134441897 1280 = 859991541 := combine b4_1280 b4_1296
private theorem b5_1312 : block 5 30110134441897 1312 = 811116498 := combine b4_1312 b4_1328
private theorem b5_1344 : block 5 30110134441897 1344 = 765898720 := combine b4_1344 b4_1360
private theorem b5_1376 : block 5 30110134441897 1376 = 722600604 := combine b4_1376 b4_1392
private theorem b5_1408 : block 5 30110134441897 1408 = 682480687 := combine b4_1408 b4_1424
private theorem b5_1440 : block 5 30110134441897 1440 = 646132238 := combine b4_1440 b4_1456
private theorem b5_1472 : block 5 30110134441897 1472 = 611632336 := combine b4_1472 b4_1488
private theorem b5_1504 : block 5 30110134441897 1504 = 579807110 := combine b4_1504 b4_1520
private theorem b5_1536 : block 5 30110134441897 1536 = 548764519 := combine b4_1536 b4_1552
private theorem b5_1568 : block 5 30110134441897 1568 = 518939502 := combine b4_1568 b4_1584
private theorem b5_1600 : block 5 30110134441897 1600 = 490226902 := combine b4_1600 b4_1616
private theorem b5_1632 : block 5 30110134441897 1632 = 464066593 := combine b4_1632 b4_1648
private theorem b5_1664 : block 5 30110134441897 1664 = 437166218 := combine b4_1664 b4_1680
private theorem b5_1696 : block 5 30110134441897 1696 = 413374259 := combine b4_1696 b4_1712
private theorem b5_1728 : block 5 30110134441897 1728 = 391681306 := combine b4_1728 b4_1744
private theorem b5_1760 : block 5 30110134441897 1760 = 370013762 := combine b4_1760 b4_1776
private theorem b5_1792 : block 5 30110134441897 1792 = 350317564 := combine b4_1792 b4_1808
private theorem b5_1824 : block 5 30110134441897 1824 = 331236471 := combine b4_1824 b4_1840
private theorem b5_1856 : block 5 30110134441897 1856 = 312623699 := combine b4_1856 b4_1872
private theorem b5_1888 : block 5 30110134441897 1888 = 294360031 := combine b4_1888 b4_1904
private theorem b5_1920 : block 5 30110134441897 1920 = 277116849 := combine b4_1920 b4_1936
private theorem b5_1952 : block 5 30110134441897 1952 = 261093008 := combine b4_1952 b4_1968
private theorem b5_1984 : block 5 30110134441897 1984 = 245799701 := combine b4_1984 b4_2000
private theorem b5_2016 : block 5 30110134441897 2016 = 231481127 := combine b4_2016 b4_2032
private theorem b5_2048 : block 5 30110134441897 2048 = 217659863 := combine b4_2048 b4_2064
private theorem b5_2080 : block 5 30110134441897 2080 = 204945523 := combine b4_2080 b4_2096
private theorem b5_2112 : block 5 30110134441897 2112 = 192351897 := combine b4_2112 b4_2128
private theorem b5_2144 : block 5 30110134441897 2144 = 179405098 := combine b4_2144 b4_2160
private theorem b5_2176 : block 5 30110134441897 2176 = 167806949 := combine b4_2176 b4_2192
private theorem b5_2208 : block 5 30110134441897 2208 = 157443565 := combine b4_2208 b4_2224
private theorem b5_2240 : block 5 30110134441897 2240 = 147099095 := combine b4_2240 b4_2256
private theorem b5_2272 : block 5 30110134441897 2272 = 137582069 := combine b4_2272 b4_2288
private theorem b5_2304 : block 5 30110134441897 2304 = 128184143 := combine b4_2304 b4_2320
private theorem b5_2336 : block 5 30110134441897 2336 = 119213949 := combine b4_2336 b4_2352
private theorem b5_2368 : block 5 30110134441897 2368 = 110866736 := combine b4_2368 b4_2384
private theorem b5_2400 : block 5 30110134441897 2400 = 102964010 := combine b4_2400 b4_2416
private theorem b5_2432 : block 5 30110134441897 2432 = 95502360 := combine b4_2432 b4_2448
private theorem b5_2464 : block 5 30110134441897 2464 = 88378859 := combine b4_2464 b4_2480
private theorem b5_2496 : block 5 30110134441897 2496 = 81435831 := combine b4_2496 b4_2512
private theorem b5_2528 : block 5 30110134441897 2528 = 74914446 := combine b4_2528 b4_2544
private theorem b5_2560 : block 5 30110134441897 2560 = 68816914 := combine b4_2560 b4_2576
private theorem b5_2592 : block 5 30110134441897 2592 = 62885238 := combine b4_2592 b4_2608
private theorem b5_2624 : block 5 30110134441897 2624 = 57422898 := combine b4_2624 b4_2640
private theorem b5_2656 : block 5 30110134441897 2656 = 52380416 := combine b4_2656 b4_2672
private theorem b5_2688 : block 5 30110134441897 2688 = 47472412 := combine b4_2688 b4_2704
private theorem b5_2720 : block 5 30110134441897 2720 = 42613750 := combine b4_2720 b4_2736
private theorem b5_2752 : block 5 30110134441897 2752 = 38185674 := combine b4_2752 b4_2768
private theorem b5_2784 : block 5 30110134441897 2784 = 34120692 := combine b4_2784 b4_2800
private theorem b5_2816 : block 5 30110134441897 2816 = 30330031 := combine b4_2816 b4_2832
private theorem b5_2848 : block 5 30110134441897 2848 = 26794740 := combine b4_2848 b4_2864
private theorem b5_2880 : block 5 30110134441897 2880 = 23528397 := combine b4_2880 b4_2896
private theorem b5_2912 : block 5 30110134441897 2912 = 20439651 := combine b4_2912 b4_2928
private theorem b5_2944 : block 5 30110134441897 2944 = 17683889 := combine b4_2944 b4_2960
private theorem b5_2976 : block 5 30110134441897 2976 = 15001807 := combine b4_2976 b4_2992
private theorem b5_3008 : block 5 30110134441897 3008 = 12577379 := combine b4_3008 b4_3024
private theorem b5_3040 : block 5 30110134441897 3040 = 10474911 := combine b4_3040 b4_3056
private theorem b5_3072 : block 5 30110134441897 3072 = 8460832 := combine b4_3072 b4_3088
private theorem b5_3104 : block 5 30110134441897 3104 = 6760168 := combine b4_3104 b4_3120
private theorem b5_3136 : block 5 30110134441897 3136 = 5210434 := combine b4_3136 b4_3152
private theorem b5_3168 : block 5 30110134441897 3168 = 3833635 := combine b4_3168 b4_3184
private theorem b5_3200 : block 5 30110134441897 3200 = 2628111 := combine b4_3200 b4_3216
private theorem b5_3232 : block 5 30110134441897 3232 = 1583208 := combine b4_3232 b4_3248
private theorem b5_3264 : block 5 30110134441897 3264 = 780554 := combine b4_3264 b4_3280
private theorem b5_3296 : block 5 30110134441897 3296 = 244663 := combine b4_3296 b4_3312
private theorem b5_3328 : block 5 30110134441897 3328 = 26313 := combine b4_3328 b4_3344
private theorem b5_3360 : block 5 30110134441897 3360 = 4336 := combine b4_3360 b4_3376
private theorem b5_3392 : block 5 30110134441897 3392 = 3312 := combine b4_3392 b4_3408
private theorem b5_3424 : block 5 30110134441897 3424 = 2288 := combine b4_3424 b4_3440
private theorem b5_3456 : block 5 30110134441897 3456 = 1264 := combine b4_3456 b4_3472
private theorem b5_3488 : block 5 30110134441897 3488 = 276 := combine b4_3488 b4_3504
private theorem b5_3520 : block 5 30110134441897 3520 = 0 := combine b4_3520 b4_3536
private theorem b5_3552 : block 5 30110134441897 3552 = 0 := combine b4_3552 b4_3568
private theorem b5_3584 : block 5 30110134441897 3584 = 0 := combine b4_3584 b4_3600
private theorem b5_3616 : block 5 30110134441897 3616 = 0 := combine b4_3616 b4_3632
private theorem b5_3648 : block 5 30110134441897 3648 = 0 := combine b4_3648 b4_3664
private theorem b5_3680 : block 5 30110134441897 3680 = 0 := combine b4_3680 b4_3696
private theorem b5_3712 : block 5 30110134441897 3712 = 0 := combine b4_3712 b4_3728
private theorem b5_3744 : block 5 30110134441897 3744 = 0 := combine b4_3744 b4_3760
private theorem b5_3776 : block 5 30110134441897 3776 = 0 := combine b4_3776 b4_3792
private theorem b5_3808 : block 5 30110134441897 3808 = 0 := combine b4_3808 b4_3824
private theorem b5_3840 : block 5 30110134441897 3840 = 0 := combine b4_3840 b4_3856
private theorem b5_3872 : block 5 30110134441897 3872 = 0 := combine b4_3872 b4_3888
private theorem b5_3904 : block 5 30110134441897 3904 = 0 := combine b4_3904 b4_3920
private theorem b5_3936 : block 5 30110134441897 3936 = 0 := combine b4_3936 b4_3952
private theorem b5_3968 : block 5 30110134441897 3968 = 0 := combine b4_3968 b4_3984
private theorem b5_4000 : block 5 30110134441897 4000 = 0 := combine b4_4000 b4_4016
private theorem b5_4032 : block 5 30110134441897 4032 = 0 := combine b4_4032 b4_4048
private theorem b5_4064 : block 5 30110134441897 4064 = 0 := combine b4_4064 b4_4080
private theorem b6_0 : block 6 30110134441897 0 = 0 := combine b5_0 b5_32
private theorem b6_64 : block 6 30110134441897 64 = 0 := combine b5_64 b5_96
private theorem b6_128 : block 6 30110134441897 128 = 1586344983 := combine b5_128 b5_160
private theorem b6_192 : block 6 30110134441897 192 = 11505080644 := combine b5_192 b5_224
private theorem b6_256 : block 6 30110134441897 256 = 16343138247 := combine b5_256 b5_288
private theorem b6_320 : block 6 30110134441897 320 = 17222325235 := combine b5_320 b5_352
private theorem b6_384 : block 6 30110134441897 384 = 13734636941 := combine b5_384 b5_416
private theorem b6_448 : block 6 30110134441897 448 = 10863548696 := combine b5_448 b5_480
private theorem b6_512 : block 6 30110134441897 512 = 8894595652 := combine b5_512 b5_544
private theorem b6_576 : block 6 30110134441897 576 = 7376705469 := combine b5_576 b5_608
private theorem b6_640 : block 6 30110134441897 640 = 6204257555 := combine b5_640 b5_672
private theorem b6_704 : block 6 30110134441897 704 = 5288347984 := combine b5_704 b5_736
private theorem b6_768 : block 6 30110134441897 768 = 4564313076 := combine b5_768 b5_800
private theorem b6_832 : block 6 30110134441897 832 = 3959062914 := combine b5_832 b5_864
private theorem b6_896 : block 6 30110134441897 896 = 3454059542 := combine b5_896 b5_928
private theorem b6_960 : block 6 30110134441897 960 = 3033840022 := combine b5_960 b5_992
private theorem b6_1024 : block 6 30110134441897 1024 = 2669477508 := combine b5_1024 b5_1056
private theorem b6_1088 : block 6 30110134441897 1088 = 2368704352 := combine b5_1088 b5_1120
private theorem b6_1152 : block 6 30110134441897 1152 = 2107661444 := combine b5_1152 b5_1184
private theorem b6_1216 : block 6 30110134441897 1216 = 1877446023 := combine b5_1216 b5_1248
private theorem b6_1280 : block 6 30110134441897 1280 = 1671108039 := combine b5_1280 b5_1312
private theorem b6_1344 : block 6 30110134441897 1344 = 1488499324 := combine b5_1344 b5_1376
private theorem b6_1408 : block 6 30110134441897 1408 = 1328612925 := combine b5_1408 b5_1440
private theorem b6_1472 : block 6 30110134441897 1472 = 1191439446 := combine b5_1472 b5_1504
private theorem b6_1536 : block 6 30110134441897 1536 = 1067704021 := combine b5_1536 b5_1568
private theorem b6_1600 : block 6 30110134441897 1600 = 954293495 := combine b5_1600 b5_1632
private theorem b6_1664 : block 6 30110134441897 1664 = 850540477 := combine b5_1664 b5_1696
private theorem b6_1728 : block 6 30110134441897 1728 = 761695068 := combine b5_1728 b5_1760
private theorem b6_1792 : block 6 30110134441897 1792 = 681554035 := combine b5_1792 b5_1824
private theorem b6_1856 : block 6 30110134441897 1856 = 606983730 := combine b5_1856 b5_1888
private theorem b6_1920 : block 6 30110134441897 1920 = 538209857 := combine b5_1920 b5_1952
private theorem b6_1984 : block 6 30110134441897 1984 = 477280828 := combine b5_1984 b5_2016
private theorem b6_2048 : block 6 30110134441897 2048 = 422605386 := combine b5_2048 b5_2080
private theorem b6_2112 : block 6 30110134441897 2112 = 371756995 := combine b5_2112 b5_2144
private theorem b6_2176 : block 6 30110134441897 2176 = 325250514 := combine b5_2176 b5_2208
private theorem b6_2240 : block 6 30110134441897 2240 = 284681164 := combine b5_2240 b5_2272
private theorem b6_2304 : block 6 30110134441897 2304 = 247398092 := combine b5_2304 b5_2336
private theorem b6_2368 : block 6 30110134441897 2368 = 213830746 := combine b5_2368 b5_2400
private theorem b6_2432 : block 6 30110134441897 2432 = 183881219 := combine b5_2432 b5_2464
private theorem b6_2496 : block 6 30110134441897 2496 = 156350277 := combine b5_2496 b5_2528
private theorem b6_2560 : block 6 30110134441897 2560 = 131702152 := combine b5_2560 b5_2592
private theorem b6_2624 : block 6 30110134441897 2624 = 109803314 := combine b5_2624 b5_2656
private theorem b6_2688 : block 6 30110134441897 2688 = 90086162 := combine b5_2688 b5_2720
private theorem b6_2752 : block 6 30110134441897 2752 = 72306366 := combine b5_2752 b5_2784
private theorem b6_2816 : block 6 30110134441897 2816 = 57124771 := combine b5_2816 b5_2848
private theorem b6_2880 : block 6 30110134441897 2880 = 43968048 := combine b5_2880 b5_2912
private theorem b6_2944 : block 6 30110134441897 2944 = 32685696 := combine b5_2944 b5_2976
private theorem b6_3008 : block 6 30110134441897 3008 = 23052290 := combine b5_3008 b5_3040
private theorem b6_3072 : block 6 30110134441897 3072 = 15221000 := combine b5_3072 b5_3104
private theorem b6_3136 : block 6 30110134441897 3136 = 9044069 := combine b5_3136 b5_3168
private theorem b6_3200 : block 6 30110134441897 3200 = 4211319 := combine b5_3200 b5_3232
private theorem b6_3264 : block 6 30110134441897 3264 = 1025217 := combine b5_3264 b5_3296
private theorem b6_3328 : block 6 30110134441897 3328 = 30649 := combine b5_3328 b5_3360
private theorem b6_3392 : block 6 30110134441897 3392 = 5600 := combine b5_3392 b5_3424
private theorem b6_3456 : block 6 30110134441897 3456 = 1540 := combine b5_3456 b5_3488
private theorem b6_3520 : block 6 30110134441897 3520 = 0 := combine b5_3520 b5_3552
private theorem b6_3584 : block 6 30110134441897 3584 = 0 := combine b5_3584 b5_3616
private theorem b6_3648 : block 6 30110134441897 3648 = 0 := combine b5_3648 b5_3680
private theorem b6_3712 : block 6 30110134441897 3712 = 0 := combine b5_3712 b5_3744
private theorem b6_3776 : block 6 30110134441897 3776 = 0 := combine b5_3776 b5_3808
private theorem b6_3840 : block 6 30110134441897 3840 = 0 := combine b5_3840 b5_3872
private theorem b6_3904 : block 6 30110134441897 3904 = 0 := combine b5_3904 b5_3936
private theorem b6_3968 : block 6 30110134441897 3968 = 0 := combine b5_3968 b5_4000
private theorem b6_4032 : block 6 30110134441897 4032 = 0 := combine b5_4032 b5_4064
private theorem b7_0 : block 7 30110134441897 0 = 0 := combine b6_0 b6_64
private theorem b7_128 : block 7 30110134441897 128 = 13091425627 := combine b6_128 b6_192
private theorem b7_256 : block 7 30110134441897 256 = 33565463482 := combine b6_256 b6_320
private theorem b7_384 : block 7 30110134441897 384 = 24598185637 := combine b6_384 b6_448
private theorem b7_512 : block 7 30110134441897 512 = 16271301121 := combine b6_512 b6_576
private theorem b7_640 : block 7 30110134441897 640 = 11492605539 := combine b6_640 b6_704
private theorem b7_768 : block 7 30110134441897 768 = 8523375990 := combine b6_768 b6_832
private theorem b7_896 : block 7 30110134441897 896 = 6487899564 := combine b6_896 b6_960
private theorem b7_1024 : block 7 30110134441897 1024 = 5038181860 := combine b6_1024 b6_1088
private theorem b7_1152 : block 7 30110134441897 1152 = 3985107467 := combine b6_1152 b6_1216
private theorem b7_1280 : block 7 30110134441897 1280 = 3159607363 := combine b6_1280 b6_1344
private theorem b7_1408 : block 7 30110134441897 1408 = 2520052371 := combine b6_1408 b6_1472
private theorem b7_1536 : block 7 30110134441897 1536 = 2021997516 := combine b6_1536 b6_1600
private theorem b7_1664 : block 7 30110134441897 1664 = 1612235545 := combine b6_1664 b6_1728
private theorem b7_1792 : block 7 30110134441897 1792 = 1288537765 := combine b6_1792 b6_1856
private theorem b7_1920 : block 7 30110134441897 1920 = 1015490685 := combine b6_1920 b6_1984
private theorem b7_2048 : block 7 30110134441897 2048 = 794362381 := combine b6_2048 b6_2112
private theorem b7_2176 : block 7 30110134441897 2176 = 609931678 := combine b6_2176 b6_2240
private theorem b7_2304 : block 7 30110134441897 2304 = 461228838 := combine b6_2304 b6_2368
private theorem b7_2432 : block 7 30110134441897 2432 = 340231496 := combine b6_2432 b6_2496
private theorem b7_2560 : block 7 30110134441897 2560 = 241505466 := combine b6_2560 b6_2624
private theorem b7_2688 : block 7 30110134441897 2688 = 162392528 := combine b6_2688 b6_2752
private theorem b7_2816 : block 7 30110134441897 2816 = 101092819 := combine b6_2816 b6_2880
private theorem b7_2944 : block 7 30110134441897 2944 = 55737986 := combine b6_2944 b6_3008
private theorem b7_3072 : block 7 30110134441897 3072 = 24265069 := combine b6_3072 b6_3136
private theorem b7_3200 : block 7 30110134441897 3200 = 5236536 := combine b6_3200 b6_3264
private theorem b7_3328 : block 7 30110134441897 3328 = 36249 := combine b6_3328 b6_3392
private theorem b7_3456 : block 7 30110134441897 3456 = 1540 := combine b6_3456 b6_3520
private theorem b7_3584 : block 7 30110134441897 3584 = 0 := combine b6_3584 b6_3648
private theorem b7_3712 : block 7 30110134441897 3712 = 0 := combine b6_3712 b6_3776
private theorem b7_3840 : block 7 30110134441897 3840 = 0 := combine b6_3840 b6_3904
private theorem b7_3968 : block 7 30110134441897 3968 = 0 := combine b6_3968 b6_4032
private theorem b8_0 : block 8 30110134441897 0 = 13091425627 := combine b7_0 b7_128
private theorem b8_256 : block 8 30110134441897 256 = 58163649119 := combine b7_256 b7_384
private theorem b8_512 : block 8 30110134441897 512 = 27763906660 := combine b7_512 b7_640
private theorem b8_768 : block 8 30110134441897 768 = 15011275554 := combine b7_768 b7_896
private theorem b8_1024 : block 8 30110134441897 1024 = 9023289327 := combine b7_1024 b7_1152
private theorem b8_1280 : block 8 30110134441897 1280 = 5679659734 := combine b7_1280 b7_1408
private theorem b8_1536 : block 8 30110134441897 1536 = 3634233061 := combine b7_1536 b7_1664
private theorem b8_1792 : block 8 30110134441897 1792 = 2304028450 := combine b7_1792 b7_1920
private theorem b8_2048 : block 8 30110134441897 2048 = 1404294059 := combine b7_2048 b7_2176
private theorem b8_2304 : block 8 30110134441897 2304 = 801460334 := combine b7_2304 b7_2432
private theorem b8_2560 : block 8 30110134441897 2560 = 403897994 := combine b7_2560 b7_2688
private theorem b8_2816 : block 8 30110134441897 2816 = 156830805 := combine b7_2816 b7_2944
private theorem b8_3072 : block 8 30110134441897 3072 = 29501605 := combine b7_3072 b7_3200
private theorem b8_3328 : block 8 30110134441897 3328 = 37789 := combine b7_3328 b7_3456
private theorem b8_3584 : block 8 30110134441897 3584 = 0 := combine b7_3584 b7_3712
private theorem b8_3840 : block 8 30110134441897 3840 = 0 := combine b7_3840 b7_3968
private theorem b9_0 : block 9 30110134441897 0 = 71255074746 := combine b8_0 b8_256
private theorem b9_512 : block 9 30110134441897 512 = 42775182214 := combine b8_512 b8_768
private theorem b9_1024 : block 9 30110134441897 1024 = 14702949061 := combine b8_1024 b8_1280
private theorem b9_1536 : block 9 30110134441897 1536 = 5938261511 := combine b8_1536 b8_1792
private theorem b9_2048 : block 9 30110134441897 2048 = 2205754393 := combine b8_2048 b8_2304
private theorem b9_2560 : block 9 30110134441897 2560 = 560728799 := combine b8_2560 b8_2816
private theorem b9_3072 : block 9 30110134441897 3072 = 29539394 := combine b8_3072 b8_3328
private theorem b9_3584 : block 9 30110134441897 3584 = 0 := combine b8_3584 b8_3840
private theorem b10_0 : block 10 30110134441897 0 = 114030256960 := combine b9_0 b9_512
private theorem b10_1024 : block 10 30110134441897 1024 = 20641210572 := combine b9_1024 b9_1536
private theorem b10_2048 : block 10 30110134441897 2048 = 2766483192 := combine b9_2048 b9_2560
private theorem b10_3072 : block 10 30110134441897 3072 = 29539394 := combine b9_3072 b9_3584
private theorem b11_0 : block 11 30110134441897 0 = 134671467532 := combine b10_0 b10_1024
private theorem b11_2048 : block 11 30110134441897 2048 = 2796022586 := combine b10_2048 b10_3072
theorem b12_0 : block 12 30110134441897 0 = 137467490118 := combine b11_0 b11_2048
end
end PrimeResidues.EasyNumbers

/-! Certified easy special-leaf contributions at both endpoints. -/
namespace PrimeResidues.EasyClosure
open Finset

theorem raw_eq_block (x : ℕ) (hx : 11092009835083≤x) (cap : Nat.sqrt x≤9041343) :
    EasyStatement.rawSum x 32768 = EasyNumbers.block 12 x 0 := by
  rw [EasyStatement.to_pairs x 32768 le_rfl hx,EasyIndex.indexed]
  rw [EasyTotals.total (EasyNumbers.row x) (fun k i => EasyNumbers.block k x i)
        (fun _ => rfl) (fun _ _ => rfl)]
  apply sum_congr rfl
  intro i hi
  exact EasyEval.eval x i (mem_range.mp hi) cap

theorem b : EasyStatement.rawSum 30110134441897 32768 = 137467490118 :=
  (raw_eq_block _ (by decide) (Nat.sqrt_lt.mpr (by decide : 30110134441897 < 9041343*9041343)).le).trans EasyNumbers.b12_0
end PrimeResidues.EasyClosure

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H4_R2_H2_R1_H3_R1.H1 := PrimeResidues.EasyClosure.b
