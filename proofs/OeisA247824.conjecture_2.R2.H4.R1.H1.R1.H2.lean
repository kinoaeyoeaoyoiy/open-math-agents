import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1
import Mathlib

/-!
# A certified value of the prime-counting function at 590237761

Twelve bit-sieve chunks certify primality over the rank lookup range. Each page stores
the inclusive prime counts at its odd positions. The packed sieve and rank calculation
adapt @Medrov's Apache-2.0 proof of OeisA247824.conjecture_2.R1.H1.R1.H2.R1.H1.

The finite tables follow by induction. A single proof covers all
Legendre rows, and complete periods of 30,030 count integers surviving
the first six sieve primes. A square-cutoff form of Legendre's recurrence and a Meissel
semiprime correction reduce the numerical calculation to checked rows.
The Meissel identity comes from Physbuzz's published reduction for A247824.
The Legendre recursion adapts Daniel Veljjanoski's Palomar proof as formalized
by rleshner in OeisA100475.conjecture (Apache-2.0).
Palomar source: https://github.com/veljjanoski/oeis100475-palomar/tree/0968200356e449a24a023264821d4ea966091cf0
Reference: https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/9315
-/

/- Count the marked positions in the table of residues coprime to 30,030. -/
namespace RankCheckpoint590

/-- Count marked positions in a 512-bit block, summing 16-bit lanes. -/
private def pop (x : ℕ) : ℕ :=
  let a := x - ((x >>> 1) &&& 0x55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555)
  let pairs := 0x33333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333
  let b := (a &&& pairs) + ((a >>> 2) &&& pairs)
  let c := (b + (b >>> 4)) &&& 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  let bytes := 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
  let d := (c &&& bytes) + ((c >>> 8) &&& bytes)
  ((d * 0x00010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001) >>> 496) % 65536

/-- Each block stores its starting rank followed in significance by 512 flag bits. -/
def lookup (packet index len : ℕ) : ℕ :=
  let cell := (packet >>> (528*((index%2048)/512))) % (2^528)
  (cell >>> 512) + pop (cell % (2^len))

end RankCheckpoint590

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
def seedPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem seed_literal : seedPrimes =
    (List.range 888).filter (fun n => decide (2 ≤ n ∧ n.minFac = n)) := by decide +kernel

theorem mem_seed {p : ℕ} : p ∈ seedPrimes ↔ p < 888 ∧ p.Prime := by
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

private def lowWord : ℕ := 0x8a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac

private theorem low_eq : lowWord = bitsOfList seedPrimes := by decide +kernel

private theorem low_spec (i : ℕ) : lowWord.testBit i = true ↔ i < 888 ∧ i.Prime := by
  rw [low_eq,bitsOfList_spec,mem_seed]

private theorem prime_above {n : ℕ} (high : 888 ≤ n) (lim : n ≤ 786431) :
    (∀ p ∈ seedPrimes, ¬ p ∣ n) ↔ n.Prime := by
  constructor
  · intro survive
    by_contra notprime
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) notprime
    have lt : n.minFac < 888 := by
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
  if c=0 then ((mask >>> 888) <<< 888) ||| lowWord else mask

theorem computedChunk_spec {c i : ℕ} (hi : i < 65536) (lim : 65536*c+i ≤ 786431) :
    (computedChunk c).testBit i = true ↔ (65536*c+i).Prime := by
  have positive (p : ℕ) (hp : p ∈ seedPrimes) : 0 < p := (mem_seed.mp hp).2.pos
  by_cases c0 : c=0
  · subst c
    simp only [computedChunk, if_true, Nat.mul_zero, Nat.zero_add, Nat.testBit_or,
      Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, low_spec] at *
    by_cases small : i < 888
    · simp [small, Nat.not_le.mpr small]
    · have large : 888 ≤ i := by omega
      have args : 888+(i-888)=i := by omega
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
  if c=0 then ((bits >>> 888) <<< 888) ||| 0x8a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac else bits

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

def primeChunk (a : ℕ) : ℕ :=
  (if a < 6 then (if a < 3 then (if a < 1 then cm0.val else (if a < 2 then cm1.val else cm2.val)) else (if a < 4 then cm3.val else (if a < 5 then cm4.val else cm5.val))) else (if a < 9 then (if a < 7 then cm6.val else (if a < 8 then cm7.val else cm8.val)) else (if a < 10 then cm9.val else (if a < 11 then cm10.val else cm11.val))))

private theorem selected (a : Fin 12) : primeChunk a.val = normChunk a.val := by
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

theorem primeChunk_bit (a i : ℕ) (ha : a<12) (hi : i<65536) (lim : 65536*a+i≤786431) :
    (primeChunk a).testBit i=true ↔ (65536*a+i).Prime := by
  rw [selected ⟨a,ha⟩, normChunk_eq]
  exact computedChunk_spec hi lim

def pageMask (a : ℕ) := primeChunk (a/4) >>> (16384*(a%4))

theorem pageMask_bit (a i : ℕ) (hi : i<16384) (lim : 16384*a+i≤786431) :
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

/- Certify a packed inclusive rank for each odd position in the 48 pages. -/
namespace Astra247824.Compact
open Astra247824.GlobalRank

private def basePiece (a : ℕ) : ℕ :=
  (if a < 1 then 0xa49409fb309acb095e00910608c0b087130823707d37078450734006e3f069130640705efe059d8054bf04f9b04a650452803fe503a970353f02fdb02a5e024df01f490198e013bb00db80076c00000 else 0xf1290ec5d0e7bb0e2f00de340d9780d4a70cfec0cb1f0c6750c1a10bcd40b7f00b3220ae4e0a97e)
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

def rankPage (a : ℕ) : ℕ :=
  (if a < 24 then (if a < 12 then (if a < 6 then (if a < 3 then (if a < 1 then cp0.val else (if a < 2 then cp1.val else cp2.val)) else (if a < 4 then cp3.val else (if a < 5 then cp4.val else cp5.val))) else (if a < 9 then (if a < 7 then cp6.val else (if a < 8 then cp7.val else cp8.val)) else (if a < 10 then cp9.val else (if a < 11 then cp10.val else cp11.val)))) else (if a < 18 then (if a < 15 then (if a < 13 then cp12.val else (if a < 14 then cp13.val else cp14.val)) else (if a < 16 then cp15.val else (if a < 17 then cp16.val else cp17.val))) else (if a < 21 then (if a < 19 then cp18.val else (if a < 20 then cp19.val else cp20.val)) else (if a < 22 then cp21.val else (if a < 23 then cp22.val else cp23.val))))) else (if a < 36 then (if a < 30 then (if a < 27 then (if a < 25 then cp24.val else (if a < 26 then cp25.val else cp26.val)) else (if a < 28 then cp27.val else (if a < 29 then cp28.val else cp29.val))) else (if a < 33 then (if a < 31 then cp30.val else (if a < 32 then cp31.val else cp32.val)) else (if a < 34 then cp33.val else (if a < 35 then cp34.val else cp35.val)))) else (if a < 42 then (if a < 39 then (if a < 37 then cp36.val else (if a < 38 then cp37.val else cp38.val)) else (if a < 40 then cp39.val else (if a < 41 then cp40.val else cp41.val))) else (if a < 45 then (if a < 43 then cp42.val else (if a < 44 then cp43.val else cp44.val)) else (if a < 46 then cp45.val else (if a < 47 then cp46.val else cp47.val))))))

set_option maxRecDepth 32768 in
private theorem part0 (a : ℕ) (low : 0≤a) (high : a<16) : rankPage a = computedPage a := by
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
private theorem part16 (a : ℕ) (low : 16≤a) (high : a<32) : rankPage a = computedPage a := by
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
private theorem part32 (a : ℕ) (low : 32≤a) (high : a<48) : rankPage a = computedPage a := by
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

theorem rankPage_eq (a : ℕ) (ha : a<48) : rankPage a = computedPage a := by
  by_cases h : a<16
  · exact part0 a (by omega) h
  by_cases k : a<32
  · exact part16 a (by omega) k
  exact part32 a (by omega) ha

end Astra247824.Compact

/- A full prime-count oracle from the segmented prime masks and page boundary counts. -/
namespace Astra247824.Compact
open Astra247824.GlobalRank Finset

private def okBase (a : ℕ) : Bool := a≥48 ||
  (decide (pageBase a < 700000) &&
   (a≥47 || pageBase (a+1) == lane (rankPage a) 8191))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
private theorem baseChecks : allFrom okBase 6 0 = true := by decide +kernel

private theorem baseEntry (a : ℕ) (ha : a<48) : pageBase a < 700000 ∧
    (a≥47 ∨ pageBase (a+1) = lane (rankPage a) 8191) := by
  have h := allFrom_at baseChecks (Nat.zero_le a) (show a<0+2^6 by omega)
  simpa only [okBase, show ¬a≥48 by omega, decide_false, Bool.false_or,
    Bool.and_eq_true_iff, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] using h

private theorem page_prefix (a j : ℕ) (ha : a<48) (hj : j<8192) :
    lane (rankPage a) j = pageBase a + bitPrefix (pageMask a) (2*(j+1)) := by
  have small := (baseEntry a ha).1
  rw [rankPage_eq a ha, computedPage, makePage_spec _ _ _ (by norm_num <;> omega),
    lane_packDigits _ _ _ j (by norm_num <;> omega)]
  intro i hi
  have c := Nat.count_le (p:=fun p => (pageMask a).testBit p=true) (n:=2*(i+1))
  change pageBase a + Nat.count (fun p => (pageMask a).testBit p=true) (2*(i+1)) < 1048576
  norm_num at hi
  omega

private theorem prefix_primes (a len : ℕ) (hsmall : len≤16384) (endpt : 16384*a+len≤786432) :
    bitPrefix (pageMask a) len = Nat.count (fun i => (16384*a+i).Prime) len := by
  simp only [bitPrefix, Nat.count_eq_card_filter_range]
  apply congrArg Finset.card
  apply filter_congr
  intro i hi
  have inside := mem_range.mp hi
  exact pageMask_bit a i (by omega) (by omega)

private theorem base_count (a : ℕ) (ha : a<48) :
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

theorem rankOdd_correct (k : ℕ) (hk : 2*k+1≤786431) :
    rankOdd k = Nat.primeCounting (2*k+1) := by
  let a := k/8192
  let j := k%8192
  have ha : a<48 := by dsimp [a]; omega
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
theorem denseRank_correct {n : ℕ} (hn : n≤786431) : denseRank n=Nat.primeCounting n := by
  by_cases tiny : n<3
  · interval_cases n <;> decide +kernel
  · rw [denseRank, if_neg tiny, primeCounting_odd n (by omega)]
    exact Astra247824.Compact.rankOdd_correct ((n-1)/2) (by omega)
end Astra247824.DenseRank


namespace WheelTableA590

abbrev fast := Astra247824.DenseRank.denseRank

theorem fast_correct (n : ℕ) (bound : n ≤ 745089) : fast n = Nat.primeCounting n :=
  Astra247824.DenseRank.denseRank_correct (by omega)

def prime (n : ℕ) : Bool := (Astra247824.Compact.primeChunk (n/65536)).testBit (n%65536)

theorem prime_ok (n : ℕ) (bound : n≤745089) : prime n = true ↔ n.Prime := by
  have split : 65536*(n/65536)+n%65536=n := by omega
  unfold prime
  simpa only [split] using Astra247824.Compact.primeChunk_bit (n/65536) (n%65536)
    (by omega) (by omega) (by omega)

end WheelTableA590

namespace ShortPeriod30030

open Finset

def cop (n : ℕ) : Bool := decide (n%2≠0 ∧ n%3≠0 ∧ n%5≠0 ∧ n%7≠0 ∧ n%11≠0 ∧ n%13≠0)


private def packet (i : ℕ) : ℕ := (if i < 7 then (if i < 3 then (if i < 1 then 0x125808228220808a20808200220a08028828228200a00a28820228800a08a08020028820208828828200a20a00a28028028820208220828228220808a08808220a200c40808228028228a00800a28808228800a08800820228a20208020828008a20a08a28008028220a08a20820228200808828808020a20208228820220a00a00a280006228228820a08208820208a20200808828208a20008a28028028a20a00a00808220220808828808220a20808220828208a00a00a20828228020a08208820028a000000208828808008a20208a28028020220a08820828228020808228800220a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a0002 else (if i < 2 then 0x2af28808200a20a00028828228a00200a20828208820a08a08820220220208828820208a00808a28028028a00208a20828220220808228808020820a08228808228024da00a00a08828228020808808020228a20200828800208a20a08828028028820a08a20828208220800a28808220220208228820228a00a00a08828020820208a001eb8820220a20008828828208800a08220028028a20a08200828028220808a28008220a20a00228808228200a00828828228820a08a00820208a202088280282080018920a08a28020008a00a00a20828028220008a28808220a20a08208828220800a00228828228820808a08820228a00008820028208a20a00228008028a20a08820 else 0x4388228028228a00a00a20808228820a08008820028a20208820808208a20a08a28028028220a08820820228200808a28800020a20208228028220800a00a28828203d608820a00208820228a20208808828208a20808a08028020a20a00a20808228220808828808220a00a08220828208a00a00228828028020a08a08800228a002080376828828008220208828028020a20a08a20820228020808228008220820a08208828208a00800a28028228820200a08800228a20208808828200a20a08a200280003128a20808a20828228200808a20800220a00a08228828028a00200a28808220820a08a08820228020208028828208a20a08a08020028a20808a20028228020800a)) else (if i < 5 then (if i < 4 then 0x5c1a00808828228820808a08020228a20200828008208820a08828028008a20a00a20828208220008a28808220220a08208820220a00a00a28828028820008a0882055f0220a00208820828208820a08228028028a20a08a00808228220808a28008220220a00028808228a00a00828820228820a08a00020208820208828828208220a04fd00a28020028a00208a20828028220008a08808220a20a08228828228800800228828228800a08a00820228a20008028028008a20a00a28008028a20a08820828049c228220808820808200a20a08228820228200a00a28020228800a08a08820008a20200828828200a20208a28028028820a08200828220220808a08808220a2080 else 0x74a20208208820228a20208808828200a20808a28028028a20800a20808228200808820808220a20a08220828008a00a00a28808228020a08a0882022820020882806e8828008a20208a28020020a20a08a20028228020808228808200a20a00208828228a00000a28028228820a00a08800220a20208828828208a20808a20028008a006860a08a20828228220808228800020a00a08228808028a00200a28828220020a08808820228820208028820208a20a08a08028028820808a20028208220800a288062308220a20208028828228a00a00a00828200820a08a08820228220008828820208a00a08a20028028a20208220828020220808a28808220820a08228828228200) else (if i < 6 then 0x8d20a20208028828008820a08228008028a20a08a00828228220808828008220a20a00228800228a00a00828028228820a08a00820208a20200828828208220208a087028020028a00a08a00828020220008a28808220a20808228828228800a00220828228820a08208820028a20008828008208a20a00a28008028220a08820828228080f220808a20800200a20a08228028228000a00a28820208800a00a08820028a20208828828200a20a08a08028020820a08220828228220808a08808220a008082207ac0028228a00a00228808028820a08808800228a20208820828208220a08828028028220a08a20820228200808a28008020820208228828200a00a00a288282288 else 0xa5b008a20208a28028020820a08a20828208020800228808220a20208208828228a00800a08028220820a00a08800228a20008828828208a00a08a20028008a20a009fa8220828028220808a28800220a00a08228828028200200828828220820a08a08820228820208028028208820a08a08028008a20800a20028228220000a288082099820a20a08008828220a00a00a20828208820808a08820228200208820820208a00a08228028028a20208a20808220220808a28808220020a08028828228a00a000935a08820228820808a08020228820200828808208a20a00828028028a20208a20828208220808a08808220220a08228820228a00800a28828028800208a0082022))) else (if i < 11 then (if i < 9 then (if i < 8 then 0xbe520020a00a08a20828028220008a28808220a00a08220828228800a00228828028820a08a08800228a20008828028208220a00828008028a20a088208202282200b84808a20008200820a08228828208200a00a28820228800208a08820028a20208808828200a20a08a28028028820808220828228200808a00808220a20808228020b1f8028a00a00a28808228820a08808820228220208820828208a20a08a28020028220a08a20020228000808a28808000a20200228828220a00200a28828228820a0abc08208820220a20208808828208a20808a28028028a00a00a20808228220808028808020a20a08220808208a00a00a28828228020a08808820228a00208828820 else 0xd6d0808228220808a28800220200a08028828028a00200a28820220820a08a08020228820208028828208a20a00a08028028a20008a20028228220800a08808220a0d0a20a08028828228a00800a20828208800a08a00820228220208028820008a00a08a28008028a20208a20828220220808828808220820a08228820228a00a00a080ca8028228820808a08020208a20200828808208a20208828028028a20a08a00828200220808a28808220220808228820228a00a00a20828028820208208820020a20c470208828808208820a08228028028220a08800828228220808a28000220a20a00228008228800a00828828208820a00a00820208a20208828828208220a08a080) else (if i < 10 then 0xef7a20808200a20a00228828228200200a28820228800a08a08820020a20208828828200a20808a28028028800a08220828228220808208808020a20808228008220e928a00a00a28808228020a08808820228a20208820820208a20a08a28028028020a08a20820208200800a28808020a20208228828220a00a00a08828220820a0820e3108820228a20008808828208a00808a20028028a20a00220808028220808828808220a20a08220828208200a00828828228020a08a08820228a002088280280080dce820208a28028000a20a00a20828228020008228808220a20a08208828220a00800a28028228820800a08800228a00208820828208a20a08220028008a20a08a2 else 0x107e08028828228a00a00a20828208820a08208820028220208828800208a00a08a28028028220208820828220220808a28800220820a08228028228800a00a08828101d208820800a08020228a20200828808208a20a08808028020a20a08a20828208220808a28808220200a08220820228a00a00228828028820208a08800220a20200fbb8828828208020a08028028028a20a08a00820228220808a28008220820a00228808208a00a00828828228820208a00820208a20208808828200220a08a2802000f5928a00808a20828028200008a20808220a20a08228828028800a00228808228820a08a08820228220008828028208a20a00a28000028a20a08820028228020808)) else (if i < 13 then (if i < 12 then 0x12070a00828808228820a08808820228a20208820028208820a08a28028008220a00a20820228200008a28808020a20208208828220a00a00a28828228820808208811a520228a00208800828208a20808228028028a20a00a20808228220808828808220220a08020828208a00a00a28820228020a08a08020228800208828828008a201142200a28028020a20208a20828228020808208808220a20a08208828228a00800a28028228800a00a00800228a20208028828008a20a08a20008008a20a08a208210e18228220808828800220a00a08228820028a00200a28028220820a08a08820208820200028828208a20208a08028028a20808a00028220220800a28808220a208 else 0x1391820008a08020228a20200808808200a20a08828028028a20808a20828208200808a20808220220a08228820028a00a00a28808028820208a0882022022020882132d8828208820a08228020028a20a08a00028228020808a28008200a20a00228808228a00200828828228820a08a00820200a20208828828208220808a28020028a12cc00a08a20828028220008228808020a20a08228808228800a00228828228020a08808820228a20008828020208a20a00a28008028820a08820828208220800a20126a808200a20208228828228200a00a08820220800a08a08820028a20008828828200a00a08a20028028820a08220828028220808a08808220a2080822802822820) else (if i < 14 then 0x151a28a20208008828008a20808a28008028a20a00a20808228220808828808220a20a08220820208a00a00a28028228020a08a08820208a00200828828008a2020814b7a28028020a20a08a00828220020808228808220a20808208828228a00800a20028228820a00208800028a20208828808208a20a08a20028008220a088208282214558220808a28800220a00a08228028028800200a28828200820a00a08820228820208028828208a20a08a08028020a20808a20028228220800a28808220a00a08013f120828228a00a00220828008820a08a08800228220208828820208200a08828028028a20208a20820220220808a28008220820a08228828208a00a00a08828228 else 0x164000000000000000000000000000000000000000000000200028828228820a08a08820228a20008828028208820a00a28008008a20a00820828228220008a2080815df200a20a08208828220200a00a28820228800808a08820028a00208820828200a20a08228028028820a08220808228220808a08808220220808028028228a00a0157d0a28800228820a08808020228820208820828208a20a00a28028028220208a20820228200808a08808020a20208228828220a00800a28828228800a082008202))))
private def withinPeriod (n : ℕ) : ℕ :=
  RankCheckpoint590.lookup (packet (n/2048)) n (n%512+1)

def wheel (n : ℕ) : ℕ := (n/30030)*5760+withinPeriod (n%30030)
private def check (r : ℕ) : Bool :=
  wheel (r+1) == wheel r + (if cop (r+1) then 1 else 0)

private def valid (lo len : ℕ) : Prop := (List.range' lo len).all check=true
private theorem glue {lo a b : ℕ} (u : valid lo a) (v : valid (lo+a) b) : valid lo (a+b) := by
  unfold valid at *
  rw [← List.range'_append_1,List.all_append,u,v]
  rfl

private theorem halve (lo n : ℕ) (h : valid lo (n/2))
    (k : valid (lo+n/2) (n-n/2)) : valid lo n := by
  simpa only [show n/2+(n-n/2)=n by omega] using glue h k
private def covered (lo hi : ℕ) : Prop := ∀ j, lo≤j → j < hi → check j=true
private theorem checked {lo hi : ℕ} (h : valid lo (hi-lo)) : covered lo hi := by
  intro j lower upper
  exact List.all_eq_true.mp h j (List.mem_range'_1.mpr ⟨lower,by omega⟩)
private theorem joinCoverage {lo mid hi : ℕ} (l : covered lo mid) (r : covered mid hi) :
    covered lo hi := by
  intro j lower upper
  by_cases h : j < mid
  · exact l j lower h
  · exact r j (by omega) upper

private theorem c0 : covered 0 938 := checked (by
  iterate 4 all_goals apply halve
  all_goals
    unfold valid
    decide +kernel)

private theorem c938 : covered 938 1876 := checked (by
  iterate 4 all_goals apply halve
  all_goals
    unfold valid
    decide +kernel)

private theorem c1876 : covered 1876 2814 := checked (by
  iterate 4 all_goals apply halve
  all_goals
    unfold valid
    decide +kernel)

private theorem c2814 : covered 2814 3753 := checked (by
  iterate 4 all_goals apply halve
  all_goals
    unfold valid
    decide +kernel)

private theorem c3753 : covered 3753 4691 := checked (by
  iterate 4 all_goals apply halve
  all_goals
    unfold valid
    decide +kernel)

private theorem c4691 : covered 4691 5630 := checked (by
  iterate 4 all_goals apply halve
  all_goals
    unfold valid
    decide +kernel)

private theorem c5630 : covered 5630 6568 := checked (by
  iterate 4 all_goals apply halve
  all_goals
    unfold valid
    decide +kernel)

private theorem c6568 : covered 6568 7507 := checked (by
  iterate 4 all_goals apply halve
  all_goals
    unfold valid
    decide +kernel)

private theorem c7507 : covered 7507 8445 := checked (by
  iterate 4 all_goals apply halve
  all_goals
    unfold valid
    decide +kernel)

private theorem c8445 : covered 8445 9384 := checked (by
  iterate 4 all_goals apply halve
  all_goals
    unfold valid
    decide +kernel)

private theorem c9384 : covered 9384 10322 := checked (by
  iterate 4 all_goals apply halve
  all_goals
    unfold valid
    decide +kernel)

private theorem c10322 : covered 10322 11261 := checked (by
  iterate 4 all_goals apply halve
  all_goals
    unfold valid
    decide +kernel)

private theorem c11261 : covered 11261 12199 := checked (by
  iterate 4 all_goals apply halve
  all_goals
    unfold valid
    decide +kernel)

private theorem c12199 : covered 12199 13138 := checked (by
  iterate 4 all_goals apply halve
  all_goals
    unfold valid
    decide +kernel)

private theorem c13138 : covered 13138 14076 := checked (by
  iterate 4 all_goals apply halve
  all_goals
    unfold valid
    decide +kernel)

private theorem c14076 : covered 14076 15015 := checked (by
  iterate 4 all_goals apply halve
  all_goals
    unfold valid
    decide +kernel)

private theorem c15015 : covered 15015 15953 := checked (by
  iterate 4 all_goals apply halve
  all_goals
    unfold valid
    decide +kernel)

private theorem c15953 : covered 15953 16891 := checked (by
  iterate 4 all_goals apply halve
  all_goals
    unfold valid
    decide +kernel)

private theorem c16891 : covered 16891 17829 := checked (by
  iterate 4 all_goals apply halve
  all_goals
    unfold valid
    decide +kernel)

private theorem c17829 : covered 17829 18768 := checked (by
  iterate 4 all_goals apply halve
  all_goals
    unfold valid
    decide +kernel)

private theorem c18768 : covered 18768 19706 := checked (by
  iterate 4 all_goals apply halve
  all_goals
    unfold valid
    decide +kernel)

private theorem c19706 : covered 19706 20645 := checked (by
  iterate 4 all_goals apply halve
  all_goals
    unfold valid
    decide +kernel)

private theorem c20645 : covered 20645 21583 := checked (by
  iterate 4 all_goals apply halve
  all_goals
    unfold valid
    decide +kernel)

private theorem c21583 : covered 21583 22522 := checked (by
  iterate 4 all_goals apply halve
  all_goals
    unfold valid
    decide +kernel)

private theorem c22522 : covered 22522 23460 := checked (by
  iterate 4 all_goals apply halve
  all_goals
    unfold valid
    decide +kernel)

private theorem c23460 : covered 23460 24399 := checked (by
  iterate 4 all_goals apply halve
  all_goals
    unfold valid
    decide +kernel)

private theorem c24399 : covered 24399 25337 := checked (by
  iterate 4 all_goals apply halve
  all_goals
    unfold valid
    decide +kernel)

private theorem c25337 : covered 25337 26276 := checked (by
  iterate 4 all_goals apply halve
  all_goals
    unfold valid
    decide +kernel)

private theorem c26276 : covered 26276 27214 := checked (by
  iterate 4 all_goals apply halve
  all_goals
    unfold valid
    decide +kernel)

private theorem c27214 : covered 27214 28153 := checked (by
  iterate 4 all_goals apply halve
  all_goals
    unfold valid
    decide +kernel)

private theorem c28153 : covered 28153 29091 := checked (by
  iterate 4 all_goals apply halve
  all_goals
    unfold valid
    decide +kernel)

private theorem c29091 : covered 29091 30030 := checked (by
  iterate 4 all_goals apply halve
  all_goals
    unfold valid
    decide +kernel)

set_option maxRecDepth 16000 in
private theorem allrows : covered 0 30030 := (joinCoverage (joinCoverage (joinCoverage (joinCoverage (joinCoverage c0 c938) (joinCoverage c1876 c2814)) (joinCoverage (joinCoverage c3753 c4691) (joinCoverage c5630 c6568))) (joinCoverage (joinCoverage (joinCoverage c7507 c8445) (joinCoverage c9384 c10322)) (joinCoverage (joinCoverage c11261 c12199) (joinCoverage c13138 c14076)))) (joinCoverage (joinCoverage (joinCoverage (joinCoverage c15015 c15953) (joinCoverage c16891 c17829)) (joinCoverage (joinCoverage c18768 c19706) (joinCoverage c20645 c21583))) (joinCoverage (joinCoverage (joinCoverage c22522 c23460) (joinCoverage c24399 c25337)) (joinCoverage (joinCoverage c26276 c27214) (joinCoverage c28153 c29091)))))

private theorem wheel_shift (q r : ℕ) : wheel (30030*q+r)=q*5760+wheel r := by
  simp [wheel,Nat.mul_add_div (by decide : 0<30030),Nat.add_mul,Nat.add_assoc]

private theorem cop_shift (q r : ℕ) : cop (30030*q+r)=cop r := by
  have m2 : (30030*q+r)%2 = r%2 := by rw [show 30030*q=2*(15015*q) by ring,Nat.mul_add_mod]
  have m3 : (30030*q+r)%3 = r%3 := by rw [show 30030*q=3*(10010*q) by ring,Nat.mul_add_mod]
  have m5 : (30030*q+r)%5 = r%5 := by rw [show 30030*q=5*(6006*q) by ring,Nat.mul_add_mod]
  have m7 : (30030*q+r)%7 = r%7 := by rw [show 30030*q=7*(4290*q) by ring,Nat.mul_add_mod]
  have m11 : (30030*q+r)%11 = r%11 := by rw [show 30030*q=11*(2730*q) by ring,Nat.mul_add_mod]
  have m13 : (30030*q+r)%13 = r%13 := by rw [show 30030*q=13*(2310*q) by ring,Nat.mul_add_mod]
  simp only [cop,m2,m3,m5,m7,m11,m13]

theorem wheel_succ (t : ℕ) :
    wheel (t+1)=wheel t+(if cop (t+1) then 1 else 0) := by
  let r := t%30030
  let q := t/30030
  have split : t=30030*q+r := (Nat.div_add_mod t 30030).symm
  have item := allrows r (Nat.zero_le _) (Nat.mod_lt t (by decide))
  have step : wheel (r+1)=wheel r+(if cop (r+1) then 1 else 0) := beq_iff_eq.mp item
  rw [split,Nat.add_assoc,wheel_shift,wheel_shift,cop_shift,step,Nat.add_assoc]

private theorem cop_iff (n : ℕ) : cop n=true ↔ ∀ p ∈ Nat.primesLE 13, ¬ p ∣ n := by
  have ps : Nat.primesLE 13 = ({2,3,5,7,11,13} : Finset ℕ) := by decide +kernel
  rw [ps]
  simp [cop,Nat.dvd_iff_mod_eq_zero]

theorem count_rough (t : ℕ) :
    ((Icc 1 t).filter (fun n => ∀ p ∈ Nat.primesLE 13, ¬ p ∣ n)).card = wheel t := by
  induction t with
  | zero => decide +kernel
  | succ n ih =>
    have interval : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext k
      simp only [mem_Icc,mem_insert]
      omega
    have fresh : n+1 ∉ Icc 1 n := by simp
    rw [interval,Finset.filter_insert,wheel_succ,←ih]
    by_cases hp : ∀ p ∈ Nat.primesLE 13, ¬p ∣ n+1
    · rw [if_pos hp,(cop_iff _).mpr hp]
      exact Finset.card_insert_of_notMem (fun mem => fresh (Finset.mem_filter.mp mem).1)
    · have no : cop (n+1)=false := Bool.eq_false_iff.mpr (mt (cop_iff _).mp hp)
      rw [if_neg hp,no]
      simp

end ShortPeriod30030


/-! The Legendre and Meissel identities below are the public Physbuzz reduction
for OEIS A247824, itself crediting Daniel Veljjanoski and rleshner. The numerical proof below certifies one of the residual ranks. -/
open Finset
namespace CompactRank590Wheel

lemma legendre {ps : List ℕ} (hsort : ps.Pairwise (· > ·)) (hprime : ∀ p ∈ ps, Nat.Prime p)
    (hcomp : ∀ p ∈ ps, ∀ q, Nat.Prime q → q < p → q ∈ ps) (x : ℕ) :
    ps.foldr (fun (p : ℕ) (f : ℕ → ℕ) (t : ℕ) => if t < p then (if t = 0 then 0 else 1) else f t - f (t / p)) id x =
      ((Icc 1 x).filter (fun n => ∀ p ∈ ps, ¬ p ∣ n)).card := by
  let sieveSet (ps : List ℕ) (x : ℕ) := (Icc 1 x).filter (fun n => ∀ p ∈ ps, ¬ p ∣ n)
  have mem_sieveSet {ps : List ℕ} {x n : ℕ} :
      n ∈ sieveSet ps x ↔ (1 ≤ n ∧ n ≤ x) ∧ ∀ p ∈ ps, ¬ p ∣ n := by
    simp [sieveSet]

  have sieveSet_nil (x : ℕ) : sieveSet [] x = Finset.Icc 1 x := by
    ext n; simp [sieveSet]

  /- Legendre's recursion step. -/
  have card_sieveSet_cons {p : ℕ} {ps : List ℕ} (hp : p.Prime) (hps : ∀ q ∈ ps, q.Prime ∧ q ≠ p)
      (x : ℕ) :
      (sieveSet (p :: ps) x).card = (sieveSet ps x).card - (sieveSet ps (x / p)).card := by
    have hsplit : sieveSet (p :: ps) x = (sieveSet ps x).filter (fun n => ¬ p ∣ n) := by
      ext n; simp [sieveSet, List.mem_cons]; tauto
    have himage : (sieveSet ps x).filter (fun n => p ∣ n) = (sieveSet ps (x / p)).image (p * ·) := by
      ext n
      simp only [Finset.mem_filter, mem_sieveSet, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨h1, hx⟩, hq⟩, ⟨m, rfl⟩⟩
        refine ⟨m, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
        · rcases Nat.eq_zero_or_pos m with rfl | hm
          · simp at h1
          · exact hm
        · exact (Nat.le_div_iff_mul_le hp.pos).2 (by rw [mul_comm]; exact hx)
        · intro q hq' hdvd
          exact hq q hq' (dvd_mul_of_dvd_right hdvd p)
      · rintro ⟨m, ⟨⟨h1, hm⟩, hq⟩, rfl⟩
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, dvd_mul_right p m⟩
        · exact Nat.one_le_iff_ne_zero.2 (mul_ne_zero hp.ne_zero (by omega))
        · rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).1 hm
        · intro q hq' hdvd
          obtain ⟨hqp, hqne⟩ := hps q hq'
          rcases (Nat.Prime.dvd_mul hqp).1 hdvd with h | h
          · exact hqne ((Nat.prime_dvd_prime_iff_eq hqp hp).1 h)
          · exact hq q hq' h
    have hcard := Finset.card_filter_add_card_filter_not (s := sieveSet ps x) (fun n => p ∣ n)
    rw [himage, Finset.card_image_of_injective _ (mul_right_injective₀ hp.ne_zero)] at hcard
    rw [hsplit]
    omega

  /- Pruning: below `p`, only `1` survives the sieve by all primes less than `p`. -/
  have card_sieveSet_of_lt {p : ℕ} {ps : List ℕ} (hps : ∀ q ∈ ps, q.Prime)
      (hcomplete : ∀ q, q.Prime → q < p → q ∈ ps) {x : ℕ} (hx : x < p) :
      (sieveSet (p :: ps) x).card = if x = 0 then 0 else 1 := by
    split_ifs with h0
    · subst h0; simp [sieveSet]
    · have : sieveSet (p :: ps) x = {1} := by
        ext n
        simp only [mem_sieveSet, Finset.mem_singleton, List.mem_cons, forall_eq_or_imp]
        constructor
        · rintro ⟨⟨h1, hnx⟩, -, hq⟩
          by_contra hne
          have hn1 : n ≠ 1 := hne
          have hmf := Nat.minFac_prime hn1
          have hlt : Nat.minFac n < p := lt_of_le_of_lt (Nat.minFac_le (by omega)) (by omega)
          exact hq _ (hcomplete _ hmf hlt) (Nat.minFac_dvd n)
        · rintro rfl
          refine ⟨⟨le_rfl, by omega⟩, ?_, ?_⟩
          · intro h
            have := Nat.le_of_dvd one_pos h
            omega
          · intro q hq; exact Nat.Prime.not_dvd_one (hps q hq)
      rw [this, Finset.card_singleton]

  change _ = (sieveSet ps x).card
  induction ps generalizing x with
  | nil => simp [sieveSet_nil]
  | cons p ps ih =>
    obtain ⟨hgt,hs⟩ := List.pairwise_cons.mp hsort
    have hp := hprime p List.mem_cons_self
    have hq (q) (hq : q ∈ ps) := hprime q (List.mem_cons_of_mem p hq)
    have hc (q) (h : q.Prime) (lt : q < p) : q ∈ ps := by
      rcases List.mem_cons.mp (hcomp p List.mem_cons_self q h lt) with eq | hm
      · omega
      · exact hm
    have closed (r) (hr : r ∈ ps) (q) (h : q.Prime) (lt : q < r) := hc q h (lt.trans (hgt r hr))
    simp only [List.foldr_cons]
    split_ifs with lt zero
    · rw [card_sieveSet_of_lt hq hc lt, if_pos zero]
    · rw [card_sieveSet_of_lt hq hc lt, if_neg zero]
    · rw [card_sieveSet_cons hp (fun q h => ⟨hq q h, (hgt q h).ne⟩), ih hs hq closed, ih hs hq closed]

lemma legendre_range (y x : ℕ) :
    (((List.range (y+1)).filter (fun p => decide p.Prime)).reverse.foldr
      (fun (p : ℕ) (f : ℕ → ℕ) (t : ℕ) => if t < p then (if t = 0 then 0 else 1) else f t - f (t / p)) id x) =
    ((Icc 1 x).filter (fun n => ∀ p ∈ Nat.primesLE y, ¬ p ∣ n)).card := by
  let ps := ((List.range (y+1)).filter (fun p => decide p.Prime)).reverse
  have mem (p : ℕ) : p ∈ ps ↔ p ∈ Nat.primesLE y := by simp [ps, Nat.mem_primesLE]
  have hsort : ps.Pairwise (· > ·) := by
    apply List.pairwise_reverse.mpr
    exact List.pairwise_lt_range.filter _
  have e := legendre hsort (fun p hp => Nat.prime_of_mem_primesLE ((mem p).mp hp))
    (fun p hp q hq hlt => (mem q).mpr (Nat.mem_primesLE.mpr ⟨hlt.le.trans (Nat.le_of_mem_primesLE ((mem p).mp hp)), hq⟩)) x
  convert e using 1
  congr 1
  ext n
  simp only [mem_filter, mem_Icc, mem]

/-- At a cube-root cutoff, every surviving composite has exactly two prime factors,
with multiplicity. Sorting the factors makes this parametrization injective. -/
lemma meissel {x y z : ℕ} (hx : 1 ≤ x) (hy : y ≤ x) (cube : x < (y+1)^3)
    (sq : x < (z+1)^2) :
    ((Icc 1 x).filter (fun n => ∀ p ∈ Nat.primesLE y, ¬ p ∣ n)).card +
      (Nat.primesLE y).card = 1 + (Nat.primesLE x).card +
      ∑ p ∈ (Nat.primesLE z).filter (y < ·), ((Nat.primesLE (x/p)).filter (p ≤ ·)).card := by
  classical
  let R := (Icc 1 x).filter (fun n => ∀ p ∈ Nat.primesLE y, ¬ p ∣ n)
  let T := R.filter (fun n => n ≠ 1 ∧ ¬n.Prime)
  let B := (Nat.primesLE z).filter (y < ·)
  let Q (p : ℕ) := (Nat.primesLE (x/p)).filter (p ≤ ·)
  have memR (n) : n ∈ R ↔ (1 ≤ n ∧ n ≤ x) ∧ ∀ p ∈ Nat.primesLE y, ¬ p ∣ n := by simp [R]
  have memT (n) : n ∈ T ↔ n ∈ R ∧ n ≠ 1 ∧ ¬n.Prime := by simp [T]
  have memB (p) : p ∈ B ↔ (p ≤ z ∧ p.Prime) ∧ y < p := by simp [B, Nat.mem_primesLE]
  have memQ (p q) : q ∈ Q p ↔ (q ≤ x/p ∧ q.Prime) ∧ p ≤ q := by simp [Q, Nat.mem_primesLE]
  have least {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p ≤ q) : (p*q).minFac = p := by
    have hn : p*q ≠ 1 := by have := hp.two_le; have := hq.two_le; nlinarith
    have hm := Nat.minFac_prime hn
    apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q))
    rcases hm.dvd_mul.mp (Nat.minFac_dvd (p*q)) with a | b
    · exact ((Nat.prime_dvd_prime_iff_eq hm hp).mp a).symm.le
    · exact pq.trans_eq ((Nat.prime_dvd_prime_iff_eq hm hq).mp b).symm
  have pair : (B.sigma Q).card = T.card := by
    apply card_bij (fun a _ => a.1 * a.2)
    · intro ⟨p,q⟩ h
      obtain ⟨hb,hq⟩ := mem_sigma.mp h
      obtain ⟨⟨_,pp⟩,yp⟩ := (memB p).mp hb
      obtain ⟨⟨ub,qp⟩,ord⟩ := (memQ p q).mp hq
      have pos := Nat.mul_pos pp.pos qp.pos
      have bound : p*q ≤ x := by simpa [mul_comm] using (Nat.le_div_iff_mul_le pp.pos).mp ub
      apply (memT _).mpr
      refine ⟨(memR _).mpr ⟨⟨pos,bound⟩, ?_⟩, ?_, ?_⟩
      · intro r hr hd
        obtain ⟨ry,rp⟩ := Nat.mem_primesLE.mp hr
        rcases rp.dvd_mul.mp hd with a | b
        · have := (Nat.prime_dvd_prime_iff_eq rp pp).mp a; omega
        · have := (Nat.prime_dvd_prime_iff_eq rp qp).mp b; omega
      · have := pp.two_le; have := qp.two_le; dsimp; nlinarith
      · intro prime
        have := (Nat.prime_dvd_prime_iff_eq pp prime).mp (dvd_mul_right p q)
        have := pp.two_le; have := qp.two_le; dsimp at *; nlinarith
    · intro ⟨p,q⟩ ha ⟨r,s⟩ hb eq
      obtain ⟨ha,hq⟩ := mem_sigma.mp ha
      obtain ⟨hb,hs⟩ := mem_sigma.mp hb
      obtain ⟨⟨_,pp⟩,_⟩ := (memB p).mp ha
      obtain ⟨⟨_,rp⟩,_⟩ := (memB r).mp hb
      obtain ⟨⟨_,qp⟩,a⟩ := (memQ p q).mp hq
      obtain ⟨⟨_,sp⟩,b⟩ := (memQ r s).mp hs
      change p*q=r*s at eq
      have same := (least pp qp a).symm.trans ((congrArg Nat.minFac eq).trans (least rp sp b))
      subst r
      obtain rfl := Nat.eq_of_mul_eq_mul_left pp.pos eq
      rfl
    · intro n hn
      obtain ⟨hr,ne,np⟩ := (memT n).mp hn
      obtain ⟨⟨pos,bound⟩,rough⟩ := (memR n).mp hr
      let p := n.minFac
      let q := n / p
      have pp : p.Prime := Nat.minFac_prime ne
      have product : p*q = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have ord : p ≤ q := Nat.minFac_le_div pos np
      have yp : y < p := by
        by_contra! h
        exact rough _ (Nat.mem_primesLE.mpr ⟨h,pp⟩) (Nat.minFac_dvd n)
      have qp : q.Prime := by
        by_contra hq
        have qpos : 0 < q := pp.pos.trans_le ord
        have qq := Nat.minFac_sq_le_self qpos hq
        have qne : q ≠ 1 := by have := pp.two_le; omega
        have rprime := Nat.minFac_prime qne
        have yr : y < q.minFac := by
          by_contra! h
          apply rough _ (Nat.mem_primesLE.mpr ⟨h,rprime⟩)
          rw [← product]
          exact dvd_mul_of_dvd_right (Nat.minFac_dvd q) _
        have b := Nat.mul_le_mul (show y+1 ≤ p by omega)
          (le_trans (Nat.pow_le_pow_left (show y+1 ≤ q.minFac by omega) 2) qq)
        nlinarith only [product,b,bound,cube]
      have pz : p ≤ z := by
        by_contra! h
        have a := Nat.mul_le_mul (show z+1≤p by omega) (show z+1≤q by omega)
        nlinarith only [product,a,sq,bound]
      refine ⟨⟨p,q⟩, mem_sigma.mpr ⟨(memB _).mpr ⟨⟨pz,pp⟩,yp⟩,
        (memQ _ _).mpr ⟨⟨(Nat.le_div_iff_mul_le pp.pos).mpr ?_,qp⟩,ord⟩⟩, product⟩
      simpa [mul_comm,product] using (product.le.trans bound)
  have primepart : R.filter Nat.Prime = (Nat.primesLE x).filter (fun n => ¬ n ≤ y) := by
    ext n
    simp only [mem_filter,memR,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨⟨_,ub⟩,r⟩,np⟩
      exact ⟨⟨ub,np⟩,fun h => r n ⟨h,np⟩ (dvd_refl n)⟩
    · rintro ⟨⟨ub,np⟩,gt⟩
      refine ⟨⟨⟨np.one_le,ub⟩,fun p hp hd => ?_⟩, np⟩
      exact gt (((Nat.prime_dvd_prime_iff_eq hp.2 np).mp hd) ▸ hp.1)
  have low : (Nat.primesLE x).filter (· ≤ y) = Nat.primesLE y := by
    ext n
    simp only [mem_filter,Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans hy,h.2⟩,h.1⟩⟩
  have other : R.filter (fun n => ¬n.Prime) = insert 1 T := by
    ext n
    simp only [mem_filter,mem_insert,memT]
    constructor
    · rintro ⟨hr,hp⟩; by_cases h : n=1
      · exact Or.inl h
      · exact Or.inr ⟨hr,h,hp⟩
    · rintro (rfl | ⟨hr,_,hp⟩)
      · exact ⟨(memR _).mpr ⟨⟨le_rfl,hx⟩,fun p hp => (Nat.prime_of_mem_primesLE hp).not_dvd_one⟩,Nat.not_prime_one⟩
      · exact ⟨hr,hp⟩
  have one : 1 ∉ T := fun h => ((memT 1).mp h).2.1 rfl
  have v := card_filter_add_card_filter_not (s:=R) Nat.Prime
  have w := card_filter_add_card_filter_not (s:=Nat.primesLE x) (· ≤ y)
  rw [primepart,other,card_insert_of_notMem one] at v
  rw [low] at w
  rw [card_sigma] at pair
  change R.card + _ = 1 + _ + ∑ p ∈ B, (Q p).card
  omega

/-- Interval subtraction evaluates each row of the semiprime count using only ordinary prime counts. -/
lemma prime_row {p t : ℕ} (pos : 0 < p) (le : p ≤ t) :
    ((Nat.primesLE t).filter (p ≤ ·)).card = Nat.primeCounting t - Nat.primeCounting (p-1) := by
  have eq : (Nat.primesLE t).filter (fun n => ¬p ≤ n) = Nat.primesLE (p-1) := by
    ext n
    simp only [mem_filter,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_,pr⟩,lt⟩; exact ⟨by omega,pr⟩
    · rintro ⟨ub,pr⟩; exact ⟨⟨by omega,pr⟩,by omega⟩
  have h := card_filter_add_card_filter_not (s:=Nat.primesLE t) (p ≤ ·)
  rw [eq, Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at h
  omega

lemma rank_of_parts {x y z a b r : ℕ} (hx : 1 ≤ x) (hy : y ≤ x) (cube : x < (y+1)^3)
    (sq : x < (z+1)^2) (zs : z*z ≤ x)
    (sieved : (((List.range (y+1)).filter (fun p => decide p.Prime)).reverse.foldr
      (fun (p : ℕ) (f : ℕ → ℕ) (t : ℕ) => if t < p then (if t = 0 then 0 else 1) else f t - f (t / p)) id x) +
      (Nat.primesLE y).card = a)
    (pairs : (∑ p ∈ (Nat.primesLE z).filter (y < ·), (Nat.primeCounting (x/p) - Nat.primeCounting (p-1))) = b)
    (result : 1+r+b = a) : Nat.primeCounting x = r := by
  have e := meissel hx hy cube sq
  have row (p : ℕ) (hp : p ∈ (Nat.primesLE z).filter (y < ·)) := by
    have bound := Nat.le_of_mem_primesLE (mem_filter.mp hp).1
    have pos := (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).pos
    exact prime_row pos ((Nat.le_div_iff_mul_le pos).mpr ((Nat.mul_le_mul bound bound).trans zs))
  rw [legendre_range] at sieved
  rw [sum_congr rfl row, pairs, Nat.primesLE_card_eq_primeCounting x] at e
  omega

def advance (p : ℕ) (f : ℕ → ℕ) (x : ℕ) :=
  if x < p then (if x=0 then 0 else 1) else f x - f (x/p)

private def evalPhi (table : ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [], t => t
  | p :: ps, t => if p=13 then ShortPeriod30030.wheel t else if t < p then (if t=0 then 0 else 1) else
      if t < (p+1)^2 then 1 + table t - table p else
        evalPhi table ps t - evalPhi table ps (t/p)

private theorem square_cut {p t : ℕ} (hp : 0 < p) (pt : p ≤ t) (square : t < (p+1)^2) :
    (((List.range (p+1)).filter (fun n => decide n.Prime)).reverse.foldr advance id) t +
      Nat.primeCounting p = 1 + Nat.primeCounting t := by
  have cube : t < (p+1)^3 :=
    lt_of_lt_of_le square (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))
  have empty : (Nat.primesLE p).filter (p < ·) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    exact (not_lt_of_ge (Nat.le_of_mem_primesLE (Finset.mem_filter.mp hn).1))
      (Finset.mem_filter.mp hn).2
  have h := meissel (x:=t) (y:=p) (z:=p) (by omega) pt cube square
  simp only [empty,Finset.sum_empty,Nat.add_zero,Nat.primesLE_card_eq_primeCounting] at h
  rw [←legendre_range] at h
  exact h

private theorem refine_row {bound p : ℕ} (tab : ℕ → ℕ) (ok : ∀ t, t ≤ bound → tab t = Nat.primeCounting t)
    (ps : List ℕ) (lst : ((List.range (p+1)).filter (fun n => decide n.Prime)).reverse = p::ps)
    (prev : ∀ t, ps.foldr advance id t = evalPhi tab ps t)
    (pos : 0 < p) (cap : (p+1)^2 ≤ bound+1) : ∀ t,
    (p::ps).foldr advance id t = evalPhi tab (p::ps) t := by
  intro t
  by_cases hbase : p=13
  · subst p
    have val : (13::ps).foldr advance id t = ShortPeriod30030.wheel t := by
      rw [←lst]
      exact (legendre_range 13 t).trans (ShortPeriod30030.count_rough t)
    simpa [evalPhi] using val
  by_cases sm : t < p
  · simp [List.foldr_cons,advance,evalPhi,hbase,sm]
  · by_cases short : t < (p+1)^2
    · have h := square_cut pos (by omega : p ≤ t) short
      rw [lst] at h
      rw [evalPhi,if_neg hbase,if_neg sm,if_pos short,ok t (by omega),ok p (by omega)]
      omega
    · simp only [List.foldr_cons,advance,evalPhi,if_neg hbase,if_neg sm,if_neg short,prev]

private theorem merge_filter (f : ℕ → Bool) (lo a b : ℕ) (l r : List ℕ)
    (hl : (List.range' lo a).filter f = l) (hr : (List.range' (lo+a) b).filter f = r) :
    (List.range' lo (a+b)).filter f = l++r := by
  rw [←List.range'_append_1,List.filter_append,hl,hr]

private theorem eval_delta (tab : ℕ → ℕ) (ps : List ℕ) (p n q old dec ans : ℕ)
    (notWheel : p≠13) (le : p ≤ n) (sq : (p+1)^2 ≤ n) (div : n/p = q)
    (base : evalPhi tab ps n = old) (cut : evalPhi tab ps q = dec) (sub : old-dec=ans) :
    evalPhi tab (p::ps) n = ans := by
  rw [evalPhi,if_neg notWheel,if_neg (not_lt.mpr le),if_neg (not_lt.mpr sq),div,base,cut,sub]

private theorem assemble {x y z a b r : ℕ} (hx : 1 ≤ x) (hy : y ≤ x) (cube : x < (y+1)^3)
    (sq : x < (z+1)^2) (zs : z*z ≤ x)
    (sieved : (((List.range (y+1)).filter (fun p => decide p.Prime)).reverse.foldr advance id x) +
      (Nat.primesLE y).card = a)
    (rows : (∑ p ∈ (Nat.primesLE z).filter (y < ·), (Nat.primeCounting (x/p) - Nat.primeCounting (p-1))) = b)
    (total : 1+r+b=a) : Nat.primeCounting x=r := by
  exact rank_of_parts hx hy cube sq zs sieved rows total

private theorem agree_range {bound : ℕ} (table : ℕ → ℕ)
    (ok : ∀ t, t ≤ bound → table t = Nat.primeCounting t)
    (y : ℕ) (cap : (y+1)^2 ≤ bound+1) :
    ∀ t, (((List.range (y+1)).filter (fun p => decide p.Prime)).reverse.foldr advance id) t =
      evalPhi table ((List.range (y+1)).filter (fun p => decide p.Prime)).reverse t := by
  induction y with
  | zero => simp [List.range_succ,evalPhi]
  | succ n ih =>
    have c : (n+1)^2 ≤ bound+1 :=
      le_trans (Nat.pow_le_pow_left (by omega : n+1 ≤ n+1+1) 2) cap
    by_cases hp : (n+1).Prime
    · have row : ((List.range (n+1+1)).filter (fun p => decide p.Prime)).reverse =
          (n+1) :: ((List.range (n+1)).filter (fun p => decide p.Prime)).reverse := by
        rw [List.range_succ (n:=n+1),List.filter_append,List.reverse_append]
        simp [hp]
      rw [row]
      exact refine_row table ok _ row (ih c) (by omega) cap
    · have row : ((List.range (n+1+1)).filter (fun p => decide p.Prime)).reverse =
          ((List.range (n+1)).filter (fun p => decide p.Prime)).reverse := by
        rw [List.range_succ (n:=n+1),List.filter_append,List.reverse_append]
        simp [hp]
      rw [row]
      exact ih c

private def contribution (x y : ℕ) (tab : ℕ → ℕ) (prime : ℕ → Bool) (p : ℕ) : ℕ :=
  if y < p then if prime p then tab (x/p) - tab (p-1) else 0 else 0

private def blockSum (f : ℕ → ℕ) (lo len val : ℕ) : Prop :=
  ((List.range' lo len).map f).sum = val

private theorem join_sums (f : ℕ → ℕ) {lo a b u v : ℕ}
    (h : blockSum f lo a u) (k : blockSum f (lo+a) b v) :
    blockSum f lo (a+b) (u+v) := by
  unfold blockSum at *
  rw [← List.range'_append_1,List.map_append,List.sum_append,h,k]

private theorem right_from_blocks {x y z b value : ℕ} (tab : ℕ → ℕ) (prime : ℕ → Bool)
    (ok : ∀ n, n≤b → tab n = Nat.primeCounting n)
    (prime_ok : ∀ n, n≤b → (prime n=true ↔ n.Prime))
    (hz : z≤b) (hq : x/(y+1)≤b)
    (result : blockSum (contribution x y tab prime) 0 (z+1) value) :
    (∑ p ∈ (Nat.primesLE z).filter (y < ·),
      (Nat.primeCounting (x/p) - Nat.primeCounting (p-1))) = value := by
  have same : (Nat.primesLE z).filter (y<·) =
      (Finset.range (z+1)).filter (fun p => y<p ∧ p.Prime) := by
    ext p
    simp only [Finset.mem_filter,Nat.mem_primesLE,Finset.mem_range,Nat.lt_succ_iff]
    tauto
  rw [same,Finset.sum_filter]
  calc
    _ = ∑ p ∈ Finset.range (z+1), contribution x y tab prime p := by
      apply Finset.sum_congr rfl
      intro p member
      have pb : p≤b := by have := Finset.mem_range.mp member; omega
      by_cases large : y<p
      · by_cases hp : p.Prime
        · have ub : x/p ≤ x/(y+1) := Nat.div_le_div_left (show y+1≤p by omega) (by omega)
          simp [contribution,large,hp,(prime_ok p pb).mpr hp,ok _ (le_trans ub hq),ok _ (by omega : p-1≤b)]
        · have no : prime p=false := Bool.eq_false_iff.mpr (mt (prime_ok p pb).mp hp)
          simp [contribution,large,hp,no]
      · simp [contribution,large]
    _ = ((List.range (z+1)).map (contribution x y tab prime)).sum := by
      have rng : Finset.range (z+1) = (List.range (z+1)).toFinset := by ext p; simp
      rw [rng]
      exact List.sum_toFinset (contribution x y tab prime) (List.nodup_range (n:=z+1))
    _ = value := by
      rw [List.range_eq_range']
      exact result


private abbrev tab := WheelTableA590.fast
private abbrev F := evalPhi tab

private abbrev prime := WheelTableA590.prime
private theorem prime_ok (n : ℕ) (hn : n≤745089) : prime n=true ↔ n.Prime := WheelTableA590.prime_ok n hn


private theorem takeStep {ps : List ℕ} {p q prev cut ans : ℕ}
    (notWheel : p≠13) (base : F ps 590237761=prev) (part : F ps q=cut) (div : 590237761/p=q)
    (le : p≤590237761) (sq : (p+1)^2≤590237761) (sub : prev-cut=ans) :
    F (p::ps) 590237761=ans := eval_delta tab ps p 590237761 q prev cut ans notWheel le sq div base part sub


private def ps0 : List ℕ := []
private theorem v0 : F ps0 590237761=590237761 := rfl

private def ps1 : List ℕ := 2::ps0
private theorem c1 : F ps0 295118880=295118880 := by decide +kernel
private theorem v1 : F ps1 590237761=295118881 :=
  takeStep (p:=2) (by decide) v0 c1 rfl (by decide) (by decide) rfl

private def ps2 : List ℕ := 3::ps1
private theorem c2 : F ps1 196745920=98372960 := by decide +kernel
private theorem v2 : F ps2 590237761=196745921 :=
  takeStep (p:=3) (by decide) v1 c2 rfl (by decide) (by decide) rfl

private def ps3 : List ℕ := 5::ps2
private theorem c3 : F ps2 118047552=39349184 := by decide +kernel
private theorem v3 : F ps3 590237761=157396737 :=
  takeStep (p:=5) (by decide) v2 c3 rfl (by decide) (by decide) rfl

private def ps4 : List ℕ := 7::ps3
private theorem c4 : F ps3 84319680=22485248 := by decide +kernel
private theorem v4 : F ps4 590237761=134911489 :=
  takeStep (p:=7) (by decide) v3 c4 rfl (by decide) (by decide) rfl

private def ps5 : List ℕ := 11::ps4
private theorem c5 : F ps4 53657978=12264681 := by decide +kernel
private theorem v5 : F ps5 590237761=122646808 := by decide +kernel

private def ps6 : List ℕ := 13::ps5
private theorem v6 : F ps6 590237761=113212438 := by decide +kernel

private def ps7 : List ℕ := 17::ps6
private theorem c7 : F ps6 34719868=6659554 := by decide +kernel
private theorem v7 : F ps7 590237761=106552884 :=
  takeStep (p:=17) (by decide) v6 c7 rfl (by decide) (by decide) rfl

private def ps8 : List ℕ := 19::ps7
private theorem c8 : F ps7 31065145=5608047 := by decide +kernel
private theorem v8 : F ps8 590237761=100944837 :=
  takeStep (p:=19) (by decide) v7 c8 rfl (by decide) (by decide) rfl

private def ps9 : List ℕ := 23::ps8
private theorem c9 : F ps8 25662511=4388904 := by decide +kernel
private theorem v9 : F ps9 590237761=96555933 :=
  takeStep (p:=23) (by decide) v8 c9 rfl (by decide) (by decide) rfl

private def ps10 : List ℕ := 29::ps9
private theorem c10 : F ps9 20353026=3329515 := by decide +kernel
private theorem v10 : F ps10 590237761=93226418 :=
  takeStep (p:=29) (by decide) v9 c10 rfl (by decide) (by decide) rfl

private def ps11 : List ℕ := 31::ps10
private theorem c11 : F ps10 19039927=3007306 := by decide +kernel
private theorem v11 : F ps11 590237761=90219112 :=
  takeStep (p:=31) (by decide) v10 c11 rfl (by decide) (by decide) rfl

private def ps12 : List ℕ := 37::ps11
private theorem c12 : F ps11 15952371=2438362 := by decide +kernel
private theorem v12 : F ps12 590237761=87780750 :=
  takeStep (p:=37) (by decide) v11 c12 rfl (by decide) (by decide) rfl

private def ps13 : List ℕ := 41::ps12
private theorem c13 : F ps12 14396042=2141003 := by decide +kernel
private theorem v13 : F ps13 590237761=85639747 :=
  takeStep (p:=41) (by decide) v12 c13 rfl (by decide) (by decide) rfl

private def ps14 : List ℕ := 43::ps13
private theorem c14 : F ps13 13726459=1991607 := by decide +kernel
private theorem v14 : F ps14 590237761=83648140 :=
  takeStep (p:=43) (by decide) v13 c14 rfl (by decide) (by decide) rfl

private def ps15 : List ℕ := 47::ps14
private theorem c15 : F ps14 12558250=1779707 := by decide +kernel
private theorem v15 : F ps15 590237761=81868433 :=
  takeStep (p:=47) (by decide) v14 c15 rfl (by decide) (by decide) rfl

private def ps16 : List ℕ := 53::ps15
private theorem c16 : F ps15 11136561=1544589 := by decide +kernel
private theorem v16 : F ps16 590237761=80323844 :=
  takeStep (p:=53) (by decide) v15 c16 rfl (by decide) (by decide) rfl

private def ps17 : List ℕ := 59::ps16
private theorem c17 : F ps16 10004029=1361244 := by decide +kernel
private theorem v17 : F ps17 590237761=78962600 :=
  takeStep (p:=59) (by decide) v16 c17 rfl (by decide) (by decide) rfl

private def ps18 : List ℕ := 61::ps17
private theorem c18 : F ps17 9676028=1294241 := by decide +kernel
private theorem v18 : F ps18 590237761=77668359 :=
  takeStep (p:=61) (by decide) v17 c18 rfl (by decide) (by decide) rfl

private def ps19 : List ℕ := 67::ps18
private theorem c19 : F ps18 8809518=1158977 := by decide +kernel
private theorem v19 : F ps19 590237761=76509382 :=
  takeStep (p:=67) (by decide) v18 c19 rfl (by decide) (by decide) rfl

private def ps20 : List ℕ := 71::ps19
private theorem c20 : F ps19 8313207=1077343 := by decide +kernel
private theorem v20 : F ps20 590237761=75432039 :=
  takeStep (p:=71) (by decide) v19 c20 rfl (by decide) (by decide) rfl

private def ps21 : List ℕ := 73::ps20
private theorem c21 : F ps20 8085448=1033122 := by decide +kernel
private theorem v21 : F ps21 590237761=74398917 :=
  takeStep (p:=73) (by decide) v20 c21 rfl (by decide) (by decide) rfl

private def ps22 : List ℕ := 79::ps21
private theorem c22 : F ps21 7471364=941670 := by decide +kernel
private theorem v22 : F ps22 590237761=73457247 :=
  takeStep (p:=79) (by decide) v21 c22 rfl (by decide) (by decide) rfl

private def ps23 : List ℕ := 83::ps22
private theorem c23 : F ps22 7111298=885085 := by decide +kernel
private theorem v23 : F ps23 590237761=72572162 :=
  takeStep (p:=83) (by decide) v22 c23 rfl (by decide) (by decide) rfl

private def ps24 : List ℕ := 89::ps23
private theorem c24 : F ps23 6631884=815635 := by decide +kernel
private theorem v24 : F ps24 590237761=71756527 :=
  takeStep (p:=89) (by decide) v23 c24 rfl (by decide) (by decide) rfl

private def ps25 : List ℕ := 97::ps24
private theorem c25 : F ps24 6084925=740181 := by decide +kernel
private theorem v25 : F ps25 590237761=71016346 :=
  takeStep (p:=97) (by decide) v24 c25 rfl (by decide) (by decide) rfl

private def ps26 : List ℕ := 101::ps25
private theorem c26 : F ps25 5843938=703756 := by decide +kernel
private theorem v26 : F ps26 590237761=70312590 :=
  takeStep (p:=101) (by decide) v25 c26 rfl (by decide) (by decide) rfl

private def ps27 : List ℕ := 103::ps26
private theorem c27 : F ps26 5730463=683459 := by decide +kernel
private theorem v27 : F ps27 590237761=69629131 :=
  takeStep (p:=103) (by decide) v26 c27 rfl (by decide) (by decide) rfl

private def ps28 : List ℕ := 107::ps27
private theorem c28 : F ps27 5516240=651777 := by decide +kernel
private theorem v28 : F ps28 590237761=68977354 :=
  takeStep (p:=107) (by decide) v27 c28 rfl (by decide) (by decide) rfl

private def ps29 : List ℕ := 109::ps28
private theorem c29 : F ps28 5415025=634058 := by decide +kernel
private theorem v29 : F ps29 590237761=68343296 :=
  takeStep (p:=109) (by decide) v28 c29 rfl (by decide) (by decide) rfl

private def ps30 : List ℕ := 113::ps29
private theorem c30 : F ps29 5223343=606263 := by decide +kernel
private theorem v30 : F ps30 590237761=67737033 :=
  takeStep (p:=113) (by decide) v29 c30 rfl (by decide) (by decide) rfl

private def ps31 : List ℕ := 127::ps30
private theorem c31 : F ps30 4647541=534957 := by decide +kernel
private theorem v31 : F ps31 590237761=67202076 :=
  takeStep (p:=127) (by decide) v30 c31 rfl (by decide) (by decide) rfl

private def ps32 : List ℕ := 131::ps31
private theorem c32 : F ps31 4505631=514737 := by decide +kernel
private theorem v32 : F ps32 590237761=66687339 :=
  takeStep (p:=131) (by decide) v31 c32 rfl (by decide) (by decide) rfl

private def ps33 : List ℕ := 137::ps32
private theorem c33 : F ps32 4308304=488615 := by decide +kernel
private theorem v33 : F ps33 590237761=66198724 :=
  takeStep (p:=137) (by decide) v32 c33 rfl (by decide) (by decide) rfl

private def ps34 : List ℕ := 139::ps33
private theorem c34 : F ps33 4246314=478222 := by decide +kernel
private theorem v34 : F ps34 590237761=65720502 :=
  takeStep (p:=139) (by decide) v33 c34 rfl (by decide) (by decide) rfl

private def ps35 : List ℕ := 149::ps34
private theorem c35 : F ps34 3961327=443063 := by decide +kernel
private theorem v35 : F ps35 590237761=65277439 :=
  takeStep (p:=149) (by decide) v34 c35 rfl (by decide) (by decide) rfl

private def ps36 : List ℕ := 151::ps35
private theorem c36 : F ps35 3908859=434355 := by decide +kernel
private theorem v36 : F ps36 590237761=64843084 :=
  takeStep (p:=151) (by decide) v35 c36 rfl (by decide) (by decide) rfl

private def ps37 : List ℕ := 157::ps36
private theorem c37 : F ps36 3759476=415019 := by decide +kernel
private theorem v37 : F ps37 590237761=64428065 :=
  takeStep (p:=157) (by decide) v36 c37 rfl (by decide) (by decide) rfl

private def ps38 : List ℕ := 163::ps37
private theorem c38 : F ps37 3621090=397209 := by decide +kernel
private theorem v38 : F ps38 590237761=64030856 :=
  takeStep (p:=163) (by decide) v37 c38 rfl (by decide) (by decide) rfl

private def ps39 : List ℕ := 167::ps38
private theorem c39 : F ps38 3534357=385294 := by decide +kernel
private theorem v39 : F ps39 590237761=63645562 :=
  takeStep (p:=167) (by decide) v38 c39 rfl (by decide) (by decide) rfl

private def ps40 : List ℕ := 173::ps39
private theorem c40 : F ps39 3411778=369653 := by decide +kernel
private theorem v40 : F ps40 590237761=63275909 :=
  takeStep (p:=173) (by decide) v39 c40 rfl (by decide) (by decide) rfl

private def ps41 : List ℕ := 179::ps40
private theorem c41 : F ps40 3297417=355121 := by decide +kernel
private theorem v41 : F ps41 590237761=62920788 :=
  takeStep (p:=179) (by decide) v40 c41 rfl (by decide) (by decide) rfl

private def ps42 : List ℕ := 181::ps41
private theorem c42 : F ps41 3260982=349139 := by decide +kernel
private theorem v42 : F ps42 590237761=62571649 :=
  takeStep (p:=181) (by decide) v41 c42 rfl (by decide) (by decide) rfl

private def ps43 : List ℕ := 191::ps42
private theorem c43 : F ps42 3090250=328845 := by decide +kernel
private theorem v43 : F ps43 590237761=62242804 :=
  takeStep (p:=191) (by decide) v42 c43 rfl (by decide) (by decide) rfl

private def ps44 : List ℕ := 193::ps43
private theorem c44 : F ps43 3058226=323578 := by decide +kernel
private theorem v44 : F ps44 590237761=61919226 :=
  takeStep (p:=193) (by decide) v43 c44 rfl (by decide) (by decide) rfl

private def ps45 : List ℕ := 197::ps44
private theorem c45 : F ps44 2996130=315207 := by decide +kernel
private theorem v45 : F ps45 590237761=61604019 :=
  takeStep (p:=197) (by decide) v44 c45 rfl (by decide) (by decide) rfl

private def ps46 : List ℕ := 199::ps45
private theorem c46 : F ps45 2966018=310323 := by decide +kernel
private theorem v46 : F ps46 590237761=61293696 :=
  takeStep (p:=199) (by decide) v45 c46 rfl (by decide) (by decide) rfl

private def ps47 : List ℕ := 211::ps46
private theorem c47 : F ps46 2797335=290929 := by decide +kernel
private theorem v47 : F ps47 590237761=61002767 :=
  takeStep (p:=211) (by decide) v46 c47 rfl (by decide) (by decide) rfl

private def ps48 : List ℕ := 223::ps47
private theorem c48 : F ps47 2646806=273711 := by decide +kernel
private theorem v48 : F ps48 590237761=60729056 :=
  takeStep (p:=223) (by decide) v47 c48 rfl (by decide) (by decide) rfl

private def ps49 : List ℕ := 227::ps48
private theorem c49 : F ps48 2600166=267496 := by decide +kernel
private theorem v49 : F ps49 590237761=60461560 :=
  takeStep (p:=227) (by decide) v48 c49 rfl (by decide) (by decide) rfl

private def ps50 : List ℕ := 229::ps49
private theorem c50 : F ps49 2577457=263806 := by decide +kernel
private theorem v50 : F ps50 590237761=60197754 :=
  takeStep (p:=229) (by decide) v49 c50 rfl (by decide) (by decide) rfl

private def ps51 : List ℕ := 233::ps50
private theorem c51 : F ps50 2533209=257932 := by decide +kernel
private theorem v51 : F ps51 590237761=59939822 :=
  takeStep (p:=233) (by decide) v50 c51 rfl (by decide) (by decide) rfl

private def ps52 : List ℕ := 239::ps51
private theorem c52 : F ps51 2469614=250142 := by decide +kernel
private theorem v52 : F ps52 590237761=59689680 :=
  takeStep (p:=239) (by decide) v51 c52 rfl (by decide) (by decide) rfl

private def ps53 : List ℕ := 241::ps52
private theorem c53 : F ps52 2449119=246839 := by decide +kernel
private theorem v53 : F ps53 590237761=59442841 :=
  takeStep (p:=241) (by decide) v52 c53 rfl (by decide) (by decide) rfl

private def ps54 : List ℕ := 251::ps53
private theorem c54 : F ps53 2351544=235731 := by decide +kernel
private theorem v54 : F ps54 590237761=59207110 :=
  takeStep (p:=251) (by decide) v53 c54 rfl (by decide) (by decide) rfl

private def ps55 : List ℕ := 257::ps54
private theorem c55 : F ps54 2296644=229090 := by decide +kernel
private theorem v55 : F ps55 590237761=58978020 :=
  takeStep (p:=257) (by decide) v54 c55 rfl (by decide) (by decide) rfl

private def ps56 : List ℕ := 263::ps55
private theorem c56 : F ps55 2244250=222773 := by decide +kernel
private theorem v56 : F ps56 590237761=58755247 :=
  takeStep (p:=263) (by decide) v55 c56 rfl (by decide) (by decide) rfl

private def ps57 : List ℕ := 269::ps56
private theorem c57 : F ps56 2194192=216760 := by decide +kernel
private theorem v57 : F ps57 590237761=58538487 :=
  takeStep (p:=269) (by decide) v56 c57 rfl (by decide) (by decide) rfl

private def ps58 : List ℕ := 271::ps57
private theorem c58 : F ps57 2177999=214180 := by decide +kernel
private theorem v58 : F ps58 590237761=58324307 :=
  takeStep (p:=271) (by decide) v57 c58 rfl (by decide) (by decide) rfl

private def ps59 : List ℕ := 277::ps58
private theorem c59 : F ps58 2130822=208532 := by decide +kernel
private theorem v59 : F ps59 590237761=58115775 :=
  takeStep (p:=277) (by decide) v58 c59 rfl (by decide) (by decide) rfl

private def ps60 : List ℕ := 281::ps59
private theorem c60 : F ps59 2100490=204594 := by decide +kernel
private theorem v60 : F ps60 590237761=57911181 :=
  takeStep (p:=281) (by decide) v59 c60 rfl (by decide) (by decide) rfl

private def ps61 : List ℕ := 283::ps60
private theorem c61 : F ps60 2085645=202250 := by decide +kernel
private theorem v61 : F ps61 590237761=57708931 :=
  takeStep (p:=283) (by decide) v60 c61 rfl (by decide) (by decide) rfl

private def ps62 : List ℕ := 293::ps61
private theorem c62 : F ps61 2014463=194391 := by decide +kernel
private theorem v62 : F ps62 590237761=57514540 :=
  takeStep (p:=293) (by decide) v61 c62 rfl (by decide) (by decide) rfl

private def ps63 : List ℕ := 307::ps62
private theorem c63 : F ps62 1922598=184589 := by decide +kernel
private theorem v63 : F ps63 590237761=57329951 :=
  takeStep (p:=307) (by decide) v62 c63 rfl (by decide) (by decide) rfl

private def ps64 : List ℕ := 311::ps63
private theorem c64 : F ps63 1897870=181425 := by decide +kernel
private theorem v64 : F ps64 590237761=57148526 :=
  takeStep (p:=311) (by decide) v63 c64 rfl (by decide) (by decide) rfl

private def ps65 : List ℕ := 313::ps64
private theorem c65 : F ps64 1885743=179513 := by decide +kernel
private theorem v65 : F ps65 590237761=56969013 :=
  takeStep (p:=313) (by decide) v64 c65 rfl (by decide) (by decide) rfl

private def ps66 : List ℕ := 317::ps65
private theorem c66 : F ps65 1861948=176486 := by decide +kernel
private theorem v66 : F ps66 590237761=56792527 :=
  takeStep (p:=317) (by decide) v65 c66 rfl (by decide) (by decide) rfl

private def ps67 : List ℕ := 331::ps66
private theorem c67 : F ps66 1783195=168203 := by decide +kernel
private theorem v67 : F ps67 590237761=56624324 :=
  takeStep (p:=331) (by decide) v66 c67 rfl (by decide) (by decide) rfl

private def ps68 : List ℕ := 337::ps67
private theorem c68 : F ps67 1751447=164519 := by decide +kernel
private theorem v68 : F ps68 590237761=56459805 :=
  takeStep (p:=337) (by decide) v67 c68 rfl (by decide) (by decide) rfl

private def ps69 : List ℕ := 347::ps68
private theorem c69 : F ps68 1700973=159089 := by decide +kernel
private theorem v69 : F ps69 590237761=56300716 :=
  takeStep (p:=347) (by decide) v68 c69 rfl (by decide) (by decide) rfl

private def ps70 : List ℕ := 349::ps69
private theorem c70 : F ps69 1691225=157562 := by decide +kernel
private theorem v70 : F ps70 590237761=56143154 :=
  takeStep (p:=349) (by decide) v69 c70 rfl (by decide) (by decide) rfl

private def ps71 : List ℕ := 353::ps70
private theorem c71 : F ps70 1672061=155181 := by decide +kernel
private theorem v71 : F ps71 590237761=55987973 :=
  takeStep (p:=353) (by decide) v70 c71 rfl (by decide) (by decide) rfl

private def ps72 : List ℕ := 359::ps71
private theorem c72 : F ps71 1644116=151962 := by decide +kernel
private theorem v72 : F ps72 590237761=55836011 :=
  takeStep (p:=359) (by decide) v71 c72 rfl (by decide) (by decide) rfl

private def ps73 : List ℕ := 367::ps72
private theorem c73 : F ps72 1608277=148044 := by decide +kernel
private theorem v73 : F ps73 590237761=55687967 :=
  takeStep (p:=367) (by decide) v72 c73 rfl (by decide) (by decide) rfl

private def ps74 : List ℕ := 373::ps73
private theorem c74 : F ps73 1582406=145097 := by decide +kernel
private theorem v74 : F ps74 590237761=55542870 :=
  takeStep (p:=373) (by decide) v73 c74 rfl (by decide) (by decide) rfl

private def ps75 : List ℕ := 379::ps74
private theorem c75 : F ps74 1557355=142270 := by decide +kernel
private theorem v75 : F ps75 590237761=55400600 :=
  takeStep (p:=379) (by decide) v74 c75 rfl (by decide) (by decide) rfl

private def ps76 : List ℕ := 383::ps75
private theorem c76 : F ps75 1541090=140264 := by decide +kernel
private theorem v76 : F ps76 590237761=55260336 :=
  takeStep (p:=383) (by decide) v75 c76 rfl (by decide) (by decide) rfl

private def ps77 : List ℕ := 389::ps76
private theorem c77 : F ps76 1517320=137595 := by decide +kernel
private theorem v77 : F ps77 590237761=55122741 :=
  takeStep (p:=389) (by decide) v76 c77 rfl (by decide) (by decide) rfl

private def ps78 : List ℕ := 397::ps77
private theorem c78 : F ps77 1486744=134290 := by decide +kernel
private theorem v78 : F ps78 590237761=54988451 :=
  takeStep (p:=397) (by decide) v77 c78 rfl (by decide) (by decide) rfl

private def ps79 : List ℕ := 401::ps78
private theorem c79 : F ps78 1471914=132475 := by decide +kernel
private theorem v79 : F ps79 590237761=54855976 :=
  takeStep (p:=401) (by decide) v78 c79 rfl (by decide) (by decide) rfl

private def ps80 : List ℕ := 409::ps79
private theorem c80 : F ps79 1443124=129401 := by decide +kernel
private theorem v80 : F ps80 590237761=54726575 :=
  takeStep (p:=409) (by decide) v79 c80 rfl (by decide) (by decide) rfl

private def ps81 : List ℕ := 419::ps80
private theorem c81 : F ps80 1408682=125853 := by decide +kernel
private theorem v81 : F ps81 590237761=54600722 :=
  takeStep (p:=419) (by decide) v80 c81 rfl (by decide) (by decide) rfl

private def ps82 : List ℕ := 421::ps81
private theorem c82 : F ps81 1401989=124865 := by decide +kernel
private theorem v82 : F ps82 590237761=54475857 :=
  takeStep (p:=421) (by decide) v81 c82 rfl (by decide) (by decide) rfl

private def ps83 : List ℕ := 431::ps82
private theorem c83 : F ps82 1369461=121508 := by decide +kernel
private theorem v83 : F ps83 590237761=54354349 :=
  takeStep (p:=431) (by decide) v82 c83 rfl (by decide) (by decide) rfl

private def ps84 : List ℕ := 433::ps83
private theorem c84 : F ps83 1363135=120565 := by decide +kernel
private theorem v84 : F ps84 590237761=54233784 :=
  takeStep (p:=433) (by decide) v83 c84 rfl (by decide) (by decide) rfl

private def ps85 : List ℕ := 439::ps84
private theorem c85 : F ps84 1344505=118544 := by decide +kernel
private theorem v85 : F ps85 590237761=54115240 :=
  takeStep (p:=439) (by decide) v84 c85 rfl (by decide) (by decide) rfl

private def ps86 : List ℕ := 443::ps85
private theorem c86 : F ps85 1332365=117089 := by decide +kernel
private theorem v86 : F ps86 590237761=53998151 :=
  takeStep (p:=443) (by decide) v85 c86 rfl (by decide) (by decide) rfl

private def ps87 : List ℕ := 449::ps86
private theorem c87 : F ps86 1314560=115154 := by decide +kernel
private theorem v87 : F ps87 590237761=53882997 :=
  takeStep (p:=449) (by decide) v86 c87 rfl (by decide) (by decide) rfl

private def ps88 : List ℕ := 457::ps87
private theorem c88 : F ps87 1291548=112783 := by decide +kernel
private theorem v88 : F ps88 590237761=53770214 :=
  takeStep (p:=457) (by decide) v87 c88 rfl (by decide) (by decide) rfl

private def ps89 : List ℕ := 461::ps88
private theorem c89 : F ps88 1280342=111454 := by decide +kernel
private theorem v89 : F ps89 590237761=53658760 :=
  takeStep (p:=461) (by decide) v88 c89 rfl (by decide) (by decide) rfl

private def ps90 : List ℕ := 463::ps89
private theorem c90 : F ps89 1274811=110645 := by decide +kernel
private theorem v90 : F ps90 590237761=53548115 :=
  takeStep (p:=463) (by decide) v89 c90 rfl (by decide) (by decide) rfl

private def ps91 : List ℕ := 467::ps90
private theorem c91 : F ps90 1263892=109369 := by decide +kernel
private theorem v91 : F ps91 590237761=53438746 :=
  takeStep (p:=467) (by decide) v90 c91 rfl (by decide) (by decide) rfl

private def ps92 : List ℕ := 479::ps91
private theorem c92 : F ps91 1232229=106300 := by decide +kernel
private theorem v92 : F ps92 590237761=53332446 :=
  takeStep (p:=479) (by decide) v91 c92 rfl (by decide) (by decide) rfl

private def ps93 : List ℕ := 487::ps92
private theorem c93 : F ps92 1211987=104241 := by decide +kernel
private theorem v93 : F ps93 590237761=53228205 :=
  takeStep (p:=487) (by decide) v92 c93 rfl (by decide) (by decide) rfl

private def ps94 : List ℕ := 491::ps93
private theorem c94 : F ps93 1202113=103119 := by decide +kernel
private theorem v94 : F ps94 590237761=53125086 :=
  takeStep (p:=491) (by decide) v93 c94 rfl (by decide) (by decide) rfl

private def ps95 : List ℕ := 499::ps94
private theorem c95 : F ps94 1182841=101166 := by decide +kernel
private theorem v95 : F ps95 590237761=53023920 :=
  takeStep (p:=499) (by decide) v94 c95 rfl (by decide) (by decide) rfl

private def ps96 : List ℕ := 503::ps95
private theorem c96 : F ps95 1173434=100074 := by decide +kernel
private theorem v96 : F ps96 590237761=52923846 :=
  takeStep (p:=503) (by decide) v95 c96 rfl (by decide) (by decide) rfl

private def ps97 : List ℕ := 509::ps96
private theorem c97 : F ps96 1159602=98624 := by decide +kernel
private theorem v97 : F ps97 590237761=52825222 :=
  takeStep (p:=509) (by decide) v96 c97 rfl (by decide) (by decide) rfl

private def ps98 : List ℕ := 521::ps97
private theorem c98 : F ps97 1132893=96085 := by decide +kernel
private theorem v98 : F ps98 590237761=52729137 :=
  takeStep (p:=521) (by decide) v97 c98 rfl (by decide) (by decide) rfl

private def ps99 : List ℕ := 523::ps98
private theorem c99 : F ps98 1128561=95472 := by decide +kernel
private theorem v99 : F ps99 590237761=52633665 :=
  takeStep (p:=523) (by decide) v98 c99 rfl (by decide) (by decide) rfl

private def ps100 : List ℕ := 541::ps99
private theorem c100 : F ps99 1091012=92014 := by decide +kernel
private theorem v100 : F ps100 590237761=52541651 :=
  takeStep (p:=541) (by decide) v99 c100 rfl (by decide) (by decide) rfl

private def ps101 : List ℕ := 547::ps100
private theorem c101 : F ps100 1079045=90792 := by decide +kernel
private theorem v101 : F ps101 590237761=52450859 :=
  takeStep (p:=547) (by decide) v100 c101 rfl (by decide) (by decide) rfl

private def ps102 : List ℕ := 557::ps101
private theorem c102 : F ps101 1059672=88954 := by decide +kernel
private theorem v102 : F ps102 590237761=52361905 :=
  takeStep (p:=557) (by decide) v101 c102 rfl (by decide) (by decide) rfl

private def ps103 : List ℕ := 563::ps102
private theorem c103 : F ps102 1048379=87816 := by decide +kernel
private theorem v103 : F ps103 590237761=52274089 :=
  takeStep (p:=563) (by decide) v102 c103 rfl (by decide) (by decide) rfl

private def ps104 : List ℕ := 569::ps103
private theorem c104 : F ps103 1037324=86705 := by decide +kernel
private theorem v104 : F ps104 590237761=52187384 :=
  takeStep (p:=569) (by decide) v103 c104 rfl (by decide) (by decide) rfl

private def ps105 : List ℕ := 571::ps104
private theorem c105 : F ps104 1033691=86231 := by decide +kernel
private theorem v105 : F ps105 590237761=52101153 :=
  takeStep (p:=571) (by decide) v104 c105 rfl (by decide) (by decide) rfl

private def ps106 : List ℕ := 577::ps105
private theorem c106 : F ps105 1022942=85154 := by decide +kernel
private theorem v106 : F ps106 590237761=52015999 :=
  takeStep (p:=577) (by decide) v105 c106 rfl (by decide) (by decide) rfl

private def ps107 : List ℕ := 587::ps106
private theorem c107 : F ps106 1005515=83511 := by decide +kernel
private theorem v107 : F ps107 590237761=51932488 :=
  takeStep (p:=587) (by decide) v106 c107 rfl (by decide) (by decide) rfl

private def ps108 : List ℕ := 593::ps107
private theorem c108 : F ps107 995341=82479 := by decide +kernel
private theorem v108 : F ps108 590237761=51850009 :=
  takeStep (p:=593) (by decide) v107 c108 rfl (by decide) (by decide) rfl

private def ps109 : List ℕ := 599::ps108
private theorem c109 : F ps108 985371=81503 := by decide +kernel
private theorem v109 : F ps109 590237761=51768506 :=
  takeStep (p:=599) (by decide) v108 c109 rfl (by decide) (by decide) rfl

private def ps110 : List ℕ := 601::ps109
private theorem c110 : F ps109 982092=81088 := by decide +kernel
private theorem v110 : F ps110 590237761=51687418 :=
  takeStep (p:=601) (by decide) v109 c110 rfl (by decide) (by decide) rfl

private def ps111 : List ℕ := 607::ps110
private theorem c111 : F ps110 972385=80163 := by decide +kernel
private theorem v111 : F ps111 590237761=51607255 :=
  takeStep (p:=607) (by decide) v110 c111 rfl (by decide) (by decide) rfl

private def ps112 : List ℕ := 613::ps111
private theorem c112 : F ps111 962867=79219 := by decide +kernel
private theorem v112 : F ps112 590237761=51528036 :=
  takeStep (p:=613) (by decide) v111 c112 rfl (by decide) (by decide) rfl

private def ps113 : List ℕ := 617::ps112
private theorem c113 : F ps112 956625=78560 := by decide +kernel
private theorem v113 : F ps113 590237761=51449476 :=
  takeStep (p:=617) (by decide) v112 c113 rfl (by decide) (by decide) rfl

private def ps114 : List ℕ := 619::ps113
private theorem c114 : F ps113 953534=78185 := by decide +kernel
private theorem v114 : F ps114 590237761=51371291 :=
  takeStep (p:=619) (by decide) v113 c114 rfl (by decide) (by decide) rfl

private def ps115 : List ℕ := 631::ps114
private theorem c115 : F ps114 935400=76591 := by decide +kernel
private theorem v115 : F ps115 590237761=51294700 :=
  takeStep (p:=631) (by decide) v114 c115 rfl (by decide) (by decide) rfl

private def ps116 : List ℕ := 641::ps115
private theorem c116 : F ps115 920807=75278 := by decide +kernel
private theorem v116 : F ps116 590237761=51219422 :=
  takeStep (p:=641) (by decide) v115 c116 rfl (by decide) (by decide) rfl

private def ps117 : List ℕ := 643::ps116
private theorem c117 : F ps116 917943=74936 := by decide +kernel
private theorem v117 : F ps117 590237761=51144486 :=
  takeStep (p:=643) (by decide) v116 c117 rfl (by decide) (by decide) rfl

private def ps118 : List ℕ := 647::ps117
private theorem c118 : F ps117 912268=74384 := by decide +kernel
private theorem v118 : F ps118 590237761=51070102 :=
  takeStep (p:=647) (by decide) v117 c118 rfl (by decide) (by decide) rfl

private def ps119 : List ℕ := 653::ps118
private theorem c119 : F ps118 903886=73576 := by decide +kernel
private theorem v119 : F ps119 590237761=50996526 :=
  takeStep (p:=653) (by decide) v118 c119 rfl (by decide) (by decide) rfl

private def ps120 : List ℕ := 659::ps119
private theorem c120 : F ps119 895656=72827 := by decide +kernel
private theorem v120 : F ps120 590237761=50923699 :=
  takeStep (p:=659) (by decide) v119 c120 rfl (by decide) (by decide) rfl

private def ps121 : List ℕ := 661::ps120
private theorem c121 : F ps120 892946=72509 := by decide +kernel
private theorem v121 : F ps121 590237761=50851190 :=
  takeStep (p:=661) (by decide) v120 c121 rfl (by decide) (by decide) rfl

private def ps122 : List ℕ := 673::ps121
private theorem c122 : F ps121 877024=71129 := by decide +kernel
private theorem v122 : F ps122 590237761=50780061 :=
  takeStep (p:=673) (by decide) v121 c122 rfl (by decide) (by decide) rfl

private def ps123 : List ℕ := 677::ps122
private theorem c123 : F ps122 871843=70623 := by decide +kernel
private theorem v123 : F ps123 590237761=50709438 :=
  takeStep (p:=677) (by decide) v122 c123 rfl (by decide) (by decide) rfl

private def ps124 : List ℕ := 683::ps123
private theorem c124 : F ps123 864184=69925 := by decide +kernel
private theorem v124 : F ps124 590237761=50639513 :=
  takeStep (p:=683) (by decide) v123 c124 rfl (by decide) (by decide) rfl

private def ps125 : List ℕ := 691::ps124
private theorem c125 : F ps124 854179=69046 := by decide +kernel
private theorem v125 : F ps125 590237761=50570467 :=
  takeStep (p:=691) (by decide) v124 c125 rfl (by decide) (by decide) rfl

private def ps126 : List ℕ := 701::ps125
private theorem c126 : F ps125 841993=68009 := by decide +kernel
private theorem v126 : F ps126 590237761=50502458 :=
  takeStep (p:=701) (by decide) v125 c126 rfl (by decide) (by decide) rfl

private def ps127 : List ℕ := 709::ps126
private theorem c127 : F ps126 832493=67206 := by decide +kernel
private theorem v127 : F ps127 590237761=50435252 :=
  takeStep (p:=709) (by decide) v126 c127 rfl (by decide) (by decide) rfl

private def ps128 : List ℕ := 719::ps127
private theorem c128 : F ps127 820914=66213 := by decide +kernel
private theorem v128 : F ps128 590237761=50369039 :=
  takeStep (p:=719) (by decide) v127 c128 rfl (by decide) (by decide) rfl

private def ps129 : List ℕ := 727::ps128
private theorem c129 : F ps128 811881=65445 := by decide +kernel
private theorem v129 : F ps129 590237761=50303594 :=
  takeStep (p:=727) (by decide) v128 c129 rfl (by decide) (by decide) rfl

private def ps130 : List ℕ := 733::ps129
private theorem c130 : F ps129 805235=64872 := by decide +kernel
private theorem v130 : F ps130 590237761=50238722 :=
  takeStep (p:=733) (by decide) v129 c130 rfl (by decide) (by decide) rfl

private def ps131 : List ℕ := 739::ps130
private theorem c131 : F ps130 798697=64307 := by decide +kernel
private theorem v131 : F ps131 590237761=50174415 :=
  takeStep (p:=739) (by decide) v130 c131 rfl (by decide) (by decide) rfl

private def ps132 : List ℕ := 743::ps131
private theorem c132 : F ps131 794398=63919 := by decide +kernel
private theorem v132 : F ps132 590237761=50110496 :=
  takeStep (p:=743) (by decide) v131 c132 rfl (by decide) (by decide) rfl

private def ps133 : List ℕ := 751::ps132
private theorem c133 : F ps132 785935=63214 := by decide +kernel
private theorem v133 : F ps133 590237761=50047282 :=
  takeStep (p:=751) (by decide) v132 c133 rfl (by decide) (by decide) rfl

private def ps134 : List ℕ := 757::ps133
private theorem c134 : F ps133 779706=62680 := by decide +kernel
private theorem v134 : F ps134 590237761=49984602 :=
  takeStep (p:=757) (by decide) v133 c134 rfl (by decide) (by decide) rfl

private def ps135 : List ℕ := 761::ps134
private theorem c135 : F ps134 775608=62321 := by decide +kernel
private theorem v135 : F ps135 590237761=49922281 :=
  takeStep (p:=761) (by decide) v134 c135 rfl (by decide) (by decide) rfl

private def ps136 : List ℕ := 769::ps135
private theorem c136 : F ps135 767539=61671 := by decide +kernel
private theorem v136 : F ps136 590237761=49860610 :=
  takeStep (p:=769) (by decide) v135 c136 rfl (by decide) (by decide) rfl

private def ps137 : List ℕ := 773::ps136
private theorem c137 : F ps136 763567=61325 := by decide +kernel
private theorem v137 : F ps137 590237761=49799285 :=
  takeStep (p:=773) (by decide) v136 c137 rfl (by decide) (by decide) rfl

private def ps138 : List ℕ := 787::ps137
private theorem c138 : F ps137 749984=60252 := by decide +kernel
private theorem v138 : F ps138 590237761=49739033 :=
  takeStep (p:=787) (by decide) v137 c138 rfl (by decide) (by decide) rfl

private def ps139 : List ℕ := 797::ps138
private theorem c139 : F ps138 740574=59548 := by decide +kernel
private theorem v139 : F ps139 590237761=49679485 :=
  takeStep (p:=797) (by decide) v138 c139 rfl (by decide) (by decide) rfl

private def ps140 : List ℕ := 809::ps139
private theorem c140 : F ps139 729589=58694 := by decide +kernel
private theorem v140 : F ps140 590237761=49620791 :=
  takeStep (p:=809) (by decide) v139 c140 rfl (by decide) (by decide) rfl

private def ps141 : List ℕ := 811::ps140
private theorem c141 : F ps140 727790=58543 := by decide +kernel
private theorem v141 : F ps141 590237761=49562248 :=
  takeStep (p:=811) (by decide) v140 c141 rfl (by decide) (by decide) rfl

private def ps142 : List ℕ := 821::ps141
private theorem c142 : F ps141 718925=57842 := by decide +kernel
private theorem v142 : F ps142 590237761=49504406 :=
  takeStep (p:=821) (by decide) v141 c142 rfl (by decide) (by decide) rfl

private def ps143 : List ℕ := 823::ps142
private theorem c143 : F ps142 717178=57719 := by decide +kernel
private theorem v143 : F ps143 590237761=49446687 :=
  takeStep (p:=823) (by decide) v142 c143 rfl (by decide) (by decide) rfl

private def ps144 : List ℕ := 827::ps143
private theorem c144 : F ps143 713709=57455 := by decide +kernel
private theorem v144 : F ps144 590237761=49389232 :=
  takeStep (p:=827) (by decide) v143 c144 rfl (by decide) (by decide) rfl

private def ps145 : List ℕ := 829::ps144
private theorem c145 : F ps144 711987=57322 := by decide +kernel
private theorem v145 : F ps145 590237761=49331910 :=
  takeStep (p:=829) (by decide) v144 c145 rfl (by decide) (by decide) rfl

private theorem filter_from_test {bound : ℕ} (test : ℕ → Bool)
    (ok : ∀ n, n≤bound → (test n=true ↔ n.Prime)) (y : ℕ) (hy : y≤bound) :
    (List.range (y+1)).filter (fun n => decide n.Prime) =
      (List.range (y+1)).filter test := by
  apply List.filter_congr
  intro n member
  have nbound : n≤bound := by have := List.mem_range.mp member; omega
  by_cases hp : n.Prime
  · simp [hp,(ok n nbound).mpr hp]
  · have miss : test n=false := Bool.eq_false_iff.mpr (mt (ok n nbound).mp hp)
    simp [hp,miss]

private def l0_52 : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]
private theorem l0_52ok : (List.range' 0 52).filter prime = l0_52 :=
  by decide +kernel

private def l52_104 : List ℕ := [53,59,61,67,71,73,79,83,89,97,101,103]
private theorem l52_104ok : (List.range' 52 52).filter prime = l52_104 :=
  by decide +kernel

private def l0_104 : List ℕ := l0_52 ++ l52_104
private theorem l0_104ok : (List.range' 0 104).filter prime = l0_104 :=
  merge_filter _ 0 52 52 _ _ l0_52ok l52_104ok

private def l104_156 : List ℕ := [107,109,113,127,131,137,139,149,151]
private theorem l104_156ok : (List.range' 104 52).filter prime = l104_156 :=
  by decide +kernel

private def l156_209 : List ℕ := [157,163,167,173,179,181,191,193,197,199]
private theorem l156_209ok : (List.range' 156 53).filter prime = l156_209 :=
  by decide +kernel

private def l104_209 : List ℕ := l104_156 ++ l156_209
private theorem l104_209ok : (List.range' 104 105).filter prime = l104_209 :=
  merge_filter _ 104 52 53 _ _ l104_156ok l156_209ok

private def l0_209 : List ℕ := l0_104 ++ l104_209
private theorem l0_209ok : (List.range' 0 209).filter prime = l0_209 :=
  merge_filter _ 0 104 105 _ _ l0_104ok l104_209ok

private def l209_261 : List ℕ := [211,223,227,229,233,239,241,251,257]
private theorem l209_261ok : (List.range' 209 52).filter prime = l209_261 :=
  by decide +kernel

private def l261_314 : List ℕ := [263,269,271,277,281,283,293,307,311,313]
private theorem l261_314ok : (List.range' 261 53).filter prime = l261_314 :=
  by decide +kernel

private def l209_314 : List ℕ := l209_261 ++ l261_314
private theorem l209_314ok : (List.range' 209 105).filter prime = l209_314 :=
  merge_filter _ 209 52 53 _ _ l209_261ok l261_314ok

private def l314_366 : List ℕ := [317,331,337,347,349,353,359]
private theorem l314_366ok : (List.range' 314 52).filter prime = l314_366 :=
  by decide +kernel

private def l366_419 : List ℕ := [367,373,379,383,389,397,401,409]
private theorem l366_419ok : (List.range' 366 53).filter prime = l366_419 :=
  by decide +kernel

private def l314_419 : List ℕ := l314_366 ++ l366_419
private theorem l314_419ok : (List.range' 314 105).filter prime = l314_419 :=
  merge_filter _ 314 52 53 _ _ l314_366ok l366_419ok

private def l209_419 : List ℕ := l209_314 ++ l314_419
private theorem l209_419ok : (List.range' 209 210).filter prime = l209_419 :=
  merge_filter _ 209 105 105 _ _ l209_314ok l314_419ok

private def l0_419 : List ℕ := l0_209 ++ l209_419
private theorem l0_419ok : (List.range' 0 419).filter prime = l0_419 :=
  merge_filter _ 0 209 210 _ _ l0_209ok l209_419ok

private def l419_471 : List ℕ := [419,421,431,433,439,443,449,457,461,463,467]
private theorem l419_471ok : (List.range' 419 52).filter prime = l419_471 :=
  by decide +kernel

private def l471_524 : List ℕ := [479,487,491,499,503,509,521,523]
private theorem l471_524ok : (List.range' 471 53).filter prime = l471_524 :=
  by decide +kernel

private def l419_524 : List ℕ := l419_471 ++ l471_524
private theorem l419_524ok : (List.range' 419 105).filter prime = l419_524 :=
  merge_filter _ 419 52 53 _ _ l419_471ok l471_524ok

private def l524_576 : List ℕ := [541,547,557,563,569,571]
private theorem l524_576ok : (List.range' 524 52).filter prime = l524_576 :=
  by decide +kernel

private def l576_629 : List ℕ := [577,587,593,599,601,607,613,617,619]
private theorem l576_629ok : (List.range' 576 53).filter prime = l576_629 :=
  by decide +kernel

private def l524_629 : List ℕ := l524_576 ++ l576_629
private theorem l524_629ok : (List.range' 524 105).filter prime = l524_629 :=
  merge_filter _ 524 52 53 _ _ l524_576ok l576_629ok

private def l419_629 : List ℕ := l419_524 ++ l524_629
private theorem l419_629ok : (List.range' 419 210).filter prime = l419_629 :=
  merge_filter _ 419 105 105 _ _ l419_524ok l524_629ok

private def l629_681 : List ℕ := [631,641,643,647,653,659,661,673,677]
private theorem l629_681ok : (List.range' 629 52).filter prime = l629_681 :=
  by decide +kernel

private def l681_734 : List ℕ := [683,691,701,709,719,727,733]
private theorem l681_734ok : (List.range' 681 53).filter prime = l681_734 :=
  by decide +kernel

private def l629_734 : List ℕ := l629_681 ++ l681_734
private theorem l629_734ok : (List.range' 629 105).filter prime = l629_734 :=
  merge_filter _ 629 52 53 _ _ l629_681ok l681_734ok

private def l734_786 : List ℕ := [739,743,751,757,761,769,773]
private theorem l734_786ok : (List.range' 734 52).filter prime = l734_786 :=
  by decide +kernel

private def l786_839 : List ℕ := [787,797,809,811,821,823,827,829]
private theorem l786_839ok : (List.range' 786 53).filter prime = l786_839 :=
  by decide +kernel

private def l734_839 : List ℕ := l734_786 ++ l786_839
private theorem l734_839ok : (List.range' 734 105).filter prime = l734_839 :=
  merge_filter _ 734 52 53 _ _ l734_786ok l786_839ok

private def l629_839 : List ℕ := l629_734 ++ l734_839
private theorem l629_839ok : (List.range' 629 210).filter prime = l629_839 :=
  merge_filter _ 629 105 105 _ _ l629_734ok l734_839ok

private def l419_839 : List ℕ := l419_629 ++ l629_839
private theorem l419_839ok : (List.range' 419 420).filter prime = l419_839 :=
  merge_filter _ 419 210 210 _ _ l419_629ok l629_839ok

private def l0_839 : List ℕ := l0_419 ++ l419_839
private theorem l0_839ok : (List.range' 0 839).filter prime = l0_839 :=
  merge_filter _ 0 419 420 _ _ l0_419ok l419_839ok

set_option maxRecDepth 8000 in
private theorem last_row :
    ((List.range (838+1)).filter (fun p => decide p.Prime)).reverse = ps145 := by
  rw [filter_from_test prime prime_ok 838 (by decide),List.range_eq_range',l0_839ok]
  rfl

private theorem left_from_rows {bound x y val total : ℕ} (tab : ℕ → ℕ)
    (ok : ∀ t, t ≤ bound → tab t = Nat.primeCounting t) (ps : List ℕ)
    (cap : (y+1)^2 ≤ bound+1) (yb : y ≤ bound)
    (row : ((List.range (y+1)).filter (fun p => decide p.Prime)).reverse = ps)
    (value : evalPhi tab ps x = val) (sum : val+tab y=total) :
    (((List.range (y+1)).filter (fun p => decide p.Prime)).reverse.foldr advance id x) +
      (Nat.primesLE y).card = total := by
  rw [agree_range tab ok y cap,row,value,Nat.primesLE_card_eq_primeCounting,←ok y yb,sum]

set_option maxRecDepth 8000 in
private theorem left_part :
    (((List.range (838+1)).filter (fun p => decide p.Prime)).reverse.foldr advance id 590237761) +
    (Nat.primesLE 838).card = 49332055 := by
  exact left_from_rows tab WheelTableA590.fast_correct ps145 (by decide) (by decide) last_row (show evalPhi tab ps145 590237761 = 49331910 from v145) (by decide +kernel)

private abbrev term := contribution 590237761 838 tab prime

private theorem s0 : blockSum term 0 379 0 := by unfold blockSum; decide +kernel

private theorem s379 : blockSum term 379 380 0 := by unfold blockSum; decide +kernel

private theorem s759 : blockSum term 759 379 2155832 := by unfold blockSum; decide +kernel

private theorem s1138 : blockSum term 1138 380 1894343 := by unfold blockSum; decide +kernel

private theorem s1518 : blockSum term 1518 379 1478196 := by unfold blockSum; decide +kernel

private theorem s1897 : blockSum term 1897 380 1171089 := by unfold blockSum; decide +kernel

private theorem s2277 : blockSum term 2277 379 944771 := by unfold blockSum; decide +kernel

private theorem s2656 : blockSum term 2656 380 936003 := by unfold blockSum; decide +kernel

private theorem s3036 : blockSum term 3036 379 740974 := by unfold blockSum; decide +kernel

private theorem s3415 : blockSum term 3415 380 681031 := by unfold blockSum; decide +kernel

private theorem s3795 : blockSum term 3795 379 605229 := by unfold blockSum; decide +kernel

private theorem s4174 : blockSum term 4174 380 528747 := by unfold blockSum; decide +kernel

private theorem s4554 : blockSum term 4554 379 453774 := by unfold blockSum; decide +kernel

private theorem s4933 : blockSum term 4933 380 471315 := by unfold blockSum; decide +kernel

private theorem s5313 : blockSum term 5313 380 426620 := by unfold blockSum; decide +kernel

private theorem s5693 : blockSum term 5693 380 372512 := by unfold blockSum; decide +kernel

private theorem s6073 : blockSum term 6073 379 389385 := by unfold blockSum; decide +kernel

private theorem s6452 : blockSum term 6452 380 317397 := by unfold blockSum; decide +kernel

private theorem s6832 : blockSum term 6832 379 299843 := by unfold blockSum; decide +kernel

private theorem s7211 : blockSum term 7211 380 301934 := by unfold blockSum; decide +kernel

private theorem s7591 : blockSum term 7591 379 272355 := by unfold blockSum; decide +kernel

private theorem s7970 : blockSum term 7970 380 238810 := by unfold blockSum; decide +kernel

private theorem s8350 : blockSum term 8350 380 243341 := by unfold blockSum; decide +kernel

private theorem s8730 : blockSum term 8730 380 236521 := by unfold blockSum; decide +kernel

private theorem s9110 : blockSum term 9110 379 234216 := by unfold blockSum; decide +kernel

private theorem s9489 : blockSum term 9489 380 207553 := by unfold blockSum; decide +kernel

private theorem s9869 : blockSum term 9869 379 183290 := by unfold blockSum; decide +kernel

private theorem s10248 : blockSum term 10248 380 178603 := by unfold blockSum; decide +kernel

private theorem s10628 : blockSum term 10628 379 169421 := by unfold blockSum; decide +kernel

private theorem s11007 : blockSum term 11007 380 153014 := by unfold blockSum; decide +kernel

private theorem s11387 : blockSum term 11387 380 134282 := by unfold blockSum; decide +kernel

private theorem s11767 : blockSum term 11767 380 160416 := by unfold blockSum; decide +kernel

private theorem s12147 : blockSum term 12147 379 145054 := by unfold blockSum; decide +kernel

private theorem s12526 : blockSum term 12526 380 131615 := by unfold blockSum; decide +kernel

private theorem s12906 : blockSum term 12906 379 131434 := by unfold blockSum; decide +kernel

private theorem s13285 : blockSum term 13285 380 106966 := by unfold blockSum; decide +kernel

private theorem s13665 : blockSum term 13665 379 121504 := by unfold blockSum; decide +kernel

private theorem s14044 : blockSum term 14044 380 93159 := by unfold blockSum; decide +kernel

private theorem s14424 : blockSum term 14424 380 108477 := by unfold blockSum; decide +kernel

private theorem s14804 : blockSum term 14804 380 90848 := by unfold blockSum; decide +kernel

private theorem s15184 : blockSum term 15184 379 97148 := by unfold blockSum; decide +kernel

private theorem s15563 : blockSum term 15563 380 91647 := by unfold blockSum; decide +kernel

private theorem s15943 : blockSum term 15943 379 70193 := by unfold blockSum; decide +kernel

private theorem s16322 : blockSum term 16322 380 73615 := by unfold blockSum; decide +kernel

private theorem s16702 : blockSum term 16702 379 65663 := by unfold blockSum; decide +kernel

private theorem s17081 : blockSum term 17081 380 63264 := by unfold blockSum; decide +kernel

private theorem s17461 : blockSum term 17461 380 60727 := by unfold blockSum; decide +kernel

private theorem s17841 : blockSum term 17841 380 59199 := by unfold blockSum; decide +kernel

private theorem s18221 : blockSum term 18221 379 54753 := by unfold blockSum; decide +kernel

private theorem s18600 : blockSum term 18600 380 37141 := by unfold blockSum; decide +kernel

private theorem s18980 : blockSum term 18980 379 37823 := by unfold blockSum; decide +kernel

private theorem s19359 : blockSum term 19359 380 44399 := by unfold blockSum; decide +kernel

private theorem s19739 : blockSum term 19739 379 40288 := by unfold blockSum; decide +kernel

private theorem s20118 : blockSum term 20118 380 32985 := by unfold blockSum; decide +kernel

private theorem s20498 : blockSum term 20498 380 26409 := by unfold blockSum; decide +kernel

private theorem s20878 : blockSum term 20878 380 28308 := by unfold blockSum; decide +kernel

private theorem s21258 : blockSum term 21258 379 24434 := by unfold blockSum; decide +kernel

private theorem s21637 : blockSum term 21637 380 19146 := by unfold blockSum; decide +kernel

private theorem s22017 : blockSum term 22017 379 17332 := by unfold blockSum; decide +kernel

private theorem s22396 : blockSum term 22396 380 13190 := by unfold blockSum; decide +kernel

private theorem s22776 : blockSum term 22776 379 10377 := by unfold blockSum; decide +kernel

private theorem s23155 : blockSum term 23155 380 6166 := by unfold blockSum; decide +kernel

private theorem s23535 : blockSum term 23535 380 5203 := by unfold blockSum; decide +kernel

private theorem s23915 : blockSum term 23915 380 1444 := by unfold blockSum; decide +kernel

private theorem rows : blockSum term 0 24295 18490728 := (join_sums term (lo:=0) (a:=12147) (b:=12148) (join_sums term (lo:=0) (a:=6073) (b:=6074) (join_sums term (lo:=0) (a:=3036) (b:=3037) (join_sums term (lo:=0) (a:=1518) (b:=1518) (join_sums term (lo:=0) (a:=759) (b:=759) (join_sums term (lo:=0) (a:=379) (b:=380) s0 s379) (join_sums term (lo:=759) (a:=379) (b:=380) s759 s1138)) (join_sums term (lo:=1518) (a:=759) (b:=759) (join_sums term (lo:=1518) (a:=379) (b:=380) s1518 s1897) (join_sums term (lo:=2277) (a:=379) (b:=380) s2277 s2656))) (join_sums term (lo:=3036) (a:=1518) (b:=1519) (join_sums term (lo:=3036) (a:=759) (b:=759) (join_sums term (lo:=3036) (a:=379) (b:=380) s3036 s3415) (join_sums term (lo:=3795) (a:=379) (b:=380) s3795 s4174)) (join_sums term (lo:=4554) (a:=759) (b:=760) (join_sums term (lo:=4554) (a:=379) (b:=380) s4554 s4933) (join_sums term (lo:=5313) (a:=380) (b:=380) s5313 s5693)))) (join_sums term (lo:=6073) (a:=3037) (b:=3037) (join_sums term (lo:=6073) (a:=1518) (b:=1519) (join_sums term (lo:=6073) (a:=759) (b:=759) (join_sums term (lo:=6073) (a:=379) (b:=380) s6073 s6452) (join_sums term (lo:=6832) (a:=379) (b:=380) s6832 s7211)) (join_sums term (lo:=7591) (a:=759) (b:=760) (join_sums term (lo:=7591) (a:=379) (b:=380) s7591 s7970) (join_sums term (lo:=8350) (a:=380) (b:=380) s8350 s8730))) (join_sums term (lo:=9110) (a:=1518) (b:=1519) (join_sums term (lo:=9110) (a:=759) (b:=759) (join_sums term (lo:=9110) (a:=379) (b:=380) s9110 s9489) (join_sums term (lo:=9869) (a:=379) (b:=380) s9869 s10248)) (join_sums term (lo:=10628) (a:=759) (b:=760) (join_sums term (lo:=10628) (a:=379) (b:=380) s10628 s11007) (join_sums term (lo:=11387) (a:=380) (b:=380) s11387 s11767))))) (join_sums term (lo:=12147) (a:=6074) (b:=6074) (join_sums term (lo:=12147) (a:=3037) (b:=3037) (join_sums term (lo:=12147) (a:=1518) (b:=1519) (join_sums term (lo:=12147) (a:=759) (b:=759) (join_sums term (lo:=12147) (a:=379) (b:=380) s12147 s12526) (join_sums term (lo:=12906) (a:=379) (b:=380) s12906 s13285)) (join_sums term (lo:=13665) (a:=759) (b:=760) (join_sums term (lo:=13665) (a:=379) (b:=380) s13665 s14044) (join_sums term (lo:=14424) (a:=380) (b:=380) s14424 s14804))) (join_sums term (lo:=15184) (a:=1518) (b:=1519) (join_sums term (lo:=15184) (a:=759) (b:=759) (join_sums term (lo:=15184) (a:=379) (b:=380) s15184 s15563) (join_sums term (lo:=15943) (a:=379) (b:=380) s15943 s16322)) (join_sums term (lo:=16702) (a:=759) (b:=760) (join_sums term (lo:=16702) (a:=379) (b:=380) s16702 s17081) (join_sums term (lo:=17461) (a:=380) (b:=380) s17461 s17841)))) (join_sums term (lo:=18221) (a:=3037) (b:=3037) (join_sums term (lo:=18221) (a:=1518) (b:=1519) (join_sums term (lo:=18221) (a:=759) (b:=759) (join_sums term (lo:=18221) (a:=379) (b:=380) s18221 s18600) (join_sums term (lo:=18980) (a:=379) (b:=380) s18980 s19359)) (join_sums term (lo:=19739) (a:=759) (b:=760) (join_sums term (lo:=19739) (a:=379) (b:=380) s19739 s20118) (join_sums term (lo:=20498) (a:=380) (b:=380) s20498 s20878))) (join_sums term (lo:=21258) (a:=1518) (b:=1519) (join_sums term (lo:=21258) (a:=759) (b:=759) (join_sums term (lo:=21258) (a:=379) (b:=380) s21258 s21637) (join_sums term (lo:=22017) (a:=379) (b:=380) s22017 s22396)) (join_sums term (lo:=22776) (a:=759) (b:=760) (join_sums term (lo:=22776) (a:=379) (b:=380) s22776 s23155) (join_sums term (lo:=23535) (a:=380) (b:=380) s23535 s23915))))))

set_option maxRecDepth 8000 in
private theorem right_part :
    (∑ p ∈ (Nat.primesLE 24294).filter (838 < ·),
      (Nat.primeCounting (590237761/p) - Nat.primeCounting (p-1))) = 18490728 :=
  right_from_blocks tab prime WheelTableA590.fast_correct prime_ok (by decide) (by decide) rows

set_option maxRecDepth 12000 in
theorem exact_count : Nat.primeCounting 590237761 = 30841326 :=
  assemble (x:=590237761) (y:=838) (z:=24294) (a:=49332055) (b:=18490728) (r:=30841326)
    (by decide) (by decide) (by decide) (by decide) (by decide) left_part right_part (by decide)
end CompactRank590Wheel

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1.H2 := by
  change 30841324 ≤ Nat.primeCounting 590237761
  rw [CompactRank590Wheel.exact_count]
  decide
