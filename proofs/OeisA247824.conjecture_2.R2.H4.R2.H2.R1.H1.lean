import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R2_H2_R1
import Mathlib

/-! Ordinary leaves for both prime ranks at the common cutoff 32768.
The structural Möbius evaluator and balanced sums follow @Medrov's
A247824.conjecture_2.R1.H1.R1.H2.R1.H3 proof, under Apache-2.0. -/
open ArithmeticFunction Finset

namespace PrimeResidues
/-- The same trial divisors as Mathlib's minFacAux, with structural fuel so
the kernel can reduce the finite computation without unfolding accessibility. -/
private def trialAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, k => Nat.minFacAux n k
  | fuel+1, k => if n < k*k then n else if k ∣ n then k else trialAux n fuel (k+2)

private theorem trialAux_eq (n fuel k : ℕ) : trialAux n fuel k = Nat.minFacAux n k := by
  induction fuel generalizing k with
  | zero => rfl
  | succ fuel ih =>
    rw [trialAux, Nat.minFacAux]
    split <;> try rfl
    split <;> try rfl
    exact ih _

private def least (n : ℕ) : ℕ := if 2 ∣ n then 2 else trialAux n 105 3

private theorem least_eq (n : ℕ) : least n = n.minFac := by
  simp only [least, trialAux_eq, Nat.minFac]

/-- Strip a prime factor and detect repeated factors. Sixteen steps suffice
for the concrete range. The fallback makes the equivalence true for every input. -/
noncomputable def mu : ℕ → ℕ → ℤ
  | 0, d => moebius d
  | fuel+1, d =>
      if d = 0 then 0 else if d = 1 then 1 else
      let p := least d
      let q := d/p
      if p ∣ q then 0 else -mu fuel q

theorem mu_eq (fuel d : ℕ) : mu fuel d = moebius d := by
  induction fuel generalizing d with
  | zero => rfl
  | succ fuel ih =>
    by_cases hz : d=0
    · subst d; simp [mu]
    by_cases ho : d=1
    · subst d; simp [mu]
    rw [mu, if_neg hz, if_neg ho, least_eq]
    let p := d.minFac
    let q := d / p
    have hp : p.Prime := Nat.minFac_prime ho
    have prod : q*p = d := Nat.div_mul_cancel (Nat.minFac_dvd d)
    change (if p ∣ q then 0 else -mu fuel q) = moebius d
    split
    next hd =>
      apply Eq.symm
      apply moebius_eq_zero_of_not_squarefree
      intro sf
      apply Nat.squarefree_iff_prime_squarefree.mp sf p hp
      exact prod ▸ Nat.mul_dvd_mul hd (dvd_refl p)
    next hd =>
      rw [ih, ← prod, isMultiplicative_moebius.map_mul_of_coprime
        (hp.coprime_iff_not_dvd.mpr hd).symm, moebius_apply_prime hp, mul_neg_one]

private def treeSum (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, lo => f lo
  | k+1, lo => treeSum f k lo + treeSum f k (lo+2^k)

private theorem treeSum_eq (f : ℕ → ℤ) (k lo : ℕ) :
    treeSum f k lo = ∑ d ∈ Ico lo (lo+2^k), f d := by
  induction k generalizing lo with
  | zero => simp [treeSum]
  | succ k ih =>
    rw [treeSum, ih, ih, Finset.sum_Ico_consecutive f (Nat.le_add_right lo _) (Nat.le_add_right (lo+2^k) _)]
    congr 2
    rw [pow_succ]
    omega

noncomputable def ordinary (x y : ℕ) : ℤ :=
  ∑ d ∈ (Icc 1 y).filter Squarefree, moebius d * ((x/d : ℕ) : ℤ)

noncomputable def term (x d : ℕ) : ℤ := mu 16 d * ((x/d : ℕ) : ℤ)

private theorem sum_eq (x : ℕ) : treeSum (term x) 15 1 = ordinary x 32768 := by
  rw [treeSum_eq, ordinary]
  have hi : Ico 1 (1+2^15) = Icc 1 32768 := by
    ext d
    simp only [mem_Ico,mem_Icc]
    omega
  rw [hi, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : Squarefree d
  · simp [term, mu_eq, h]
  · simp [term, mu_eq, h, moebius_eq_zero_of_not_squarefree h]

private theorem join {f : ℕ → ℤ} {k lo : ℕ} {a b : ℤ}
    (left : treeSum f k lo = a) (right : treeSum f k (lo+2^k) = b) :
    treeSum f (k+1) lo = a+b := congrArg₂ (·+·) left right


set_option maxRecDepth 10000 in
section
set_option maxHeartbeats 1800000 in
section

private theorem a9_0 : treeSum (term 11092009835083) 9 1 = (-50622600724 : ℤ) := by decide +kernel
private theorem a9_1 : treeSum (term 11092009835083) 9 513 = (34040341043 : ℤ) := by decide +kernel
private theorem a9_2 : treeSum (term 11092009835083) 9 1025 = (28039132587 : ℤ) := by decide +kernel
private theorem a9_3 : treeSum (term 11092009835083) 9 1537 = (35954747822 : ℤ) := by decide +kernel
private theorem a9_4 : treeSum (term 11092009835083) 9 2049 = (-59685749862 : ℤ) := by decide +kernel
private theorem a9_5 : treeSum (term 11092009835083) 9 2561 = (4766867980 : ℤ) := by decide +kernel
private theorem a9_6 : treeSum (term 11092009835083) 9 3073 = (25878656350 : ℤ) := by decide +kernel
private theorem a9_7 : treeSum (term 11092009835083) 9 3585 = (-64037273921 : ℤ) := by decide +kernel
private theorem a9_8 : treeSum (term 11092009835083) 9 4097 = (48586642135 : ℤ) := by decide +kernel
private theorem a9_9 : treeSum (term 11092009835083) 9 4609 = (-994204693 : ℤ) := by decide +kernel
private theorem a9_10 : treeSum (term 11092009835083) 9 5121 = (30579094308 : ℤ) := by decide +kernel
private theorem a9_11 : treeSum (term 11092009835083) 9 5633 = (-38091732695 : ℤ) := by decide +kernel
private theorem a9_12 : treeSum (term 11092009835083) 9 6145 = (-14479871896 : ℤ) := by decide +kernel
private theorem a9_13 : treeSum (term 11092009835083) 9 6657 = (18170424084 : ℤ) := by decide +kernel
private theorem a9_14 : treeSum (term 11092009835083) 9 7169 = (8085691357 : ℤ) := by decide +kernel
private theorem a9_15 : treeSum (term 11092009835083) 9 7681 = (25693800992 : ℤ) := by decide +kernel
private theorem a9_16 : treeSum (term 11092009835083) 9 8193 = (-7577865544 : ℤ) := by decide +kernel
private theorem a9_17 : treeSum (term 11092009835083) 9 8705 = (-22365663154 : ℤ) := by decide +kernel
private theorem a9_18 : treeSum (term 11092009835083) 9 9217 = (-36057585551 : ℤ) := by decide +kernel
private theorem a9_19 : treeSum (term 11092009835083) 9 9729 = (18722648005 : ℤ) := by decide +kernel
private theorem a9_20 : treeSum (term 11092009835083) 9 10241 = (-3493499509 : ℤ) := by decide +kernel
private theorem a9_21 : treeSum (term 11092009835083) 9 10753 = (17327623934 : ℤ) := by decide +kernel
private theorem a9_22 : treeSum (term 11092009835083) 9 11265 = (42088282105 : ℤ) := by decide +kernel
private theorem a9_23 : treeSum (term 11092009835083) 9 11777 = (-19729870243 : ℤ) := by decide +kernel
private theorem a9_24 : treeSum (term 11092009835083) 9 12289 = (-6466919009 : ℤ) := by decide +kernel
private theorem a9_25 : treeSum (term 11092009835083) 9 12801 = (-24852388903 : ℤ) := by decide +kernel
private theorem a9_26 : treeSum (term 11092009835083) 9 13313 = (13276826764 : ℤ) := by decide +kernel
private theorem a9_27 : treeSum (term 11092009835083) 9 13825 = (8041060451 : ℤ) := by decide +kernel
private theorem a9_28 : treeSum (term 11092009835083) 9 14337 = (-19565196047 : ℤ) := by decide +kernel
private theorem a9_29 : treeSum (term 11092009835083) 9 14849 = (4590926063 : ℤ) := by decide +kernel
private theorem a9_30 : treeSum (term 11092009835083) 9 15361 = (-9287271341 : ℤ) := by decide +kernel
private theorem a9_31 : treeSum (term 11092009835083) 9 15873 = (-6950799245 : ℤ) := by decide +kernel
private theorem a9_32 : treeSum (term 11092009835083) 9 16385 = (11338193989 : ℤ) := by decide +kernel
private theorem a9_33 : treeSum (term 11092009835083) 9 16897 = (1183114933 : ℤ) := by decide +kernel
private theorem a9_34 : treeSum (term 11092009835083) 9 17409 = (6240847953 : ℤ) := by decide +kernel
private theorem a9_35 : treeSum (term 11092009835083) 9 17921 = (-9839749715 : ℤ) := by decide +kernel
private theorem a9_36 : treeSum (term 11092009835083) 9 18433 = (28930652380 : ℤ) := by decide +kernel
private theorem a9_37 : treeSum (term 11092009835083) 9 18945 = (7028720779 : ℤ) := by decide +kernel
private theorem a9_38 : treeSum (term 11092009835083) 9 19457 = (-3383277470 : ℤ) := by decide +kernel
private theorem a9_39 : treeSum (term 11092009835083) 9 19969 = (-7204944905 : ℤ) := by decide +kernel
private theorem a9_40 : treeSum (term 11092009835083) 9 20481 = (7064073357 : ℤ) := by decide +kernel
private theorem a9_41 : treeSum (term 11092009835083) 9 20993 = (-8306072112 : ℤ) := by decide +kernel
private theorem a9_42 : treeSum (term 11092009835083) 9 21505 = (-10279240134 : ℤ) := by decide +kernel
private theorem a9_43 : treeSum (term 11092009835083) 9 22017 = (-11050350702 : ℤ) := by decide +kernel
private theorem a9_44 : treeSum (term 11092009835083) 9 22529 = (-2402909064 : ℤ) := by decide +kernel
private theorem a9_45 : treeSum (term 11092009835083) 9 23041 = (-2404338059 : ℤ) := by decide +kernel
private theorem a9_46 : treeSum (term 11092009835083) 9 23553 = (-9288549568 : ℤ) := by decide +kernel
private theorem a9_47 : treeSum (term 11092009835083) 9 24065 = (-516131157 : ℤ) := by decide +kernel
private theorem a9_48 : treeSum (term 11092009835083) 9 24577 = (17011685714 : ℤ) := by decide +kernel
private theorem a9_49 : treeSum (term 11092009835083) 9 25089 = (2256436565 : ℤ) := by decide +kernel
private theorem a9_50 : treeSum (term 11092009835083) 9 25601 = (6389963575 : ℤ) := by decide +kernel
private theorem a9_51 : treeSum (term 11092009835083) 9 26113 = (2915186638 : ℤ) := by decide +kernel
private theorem a9_52 : treeSum (term 11092009835083) 9 26625 = (-12014556163 : ℤ) := by decide +kernel
private theorem a9_53 : treeSum (term 11092009835083) 9 27137 = (14572294830 : ℤ) := by decide +kernel
private theorem a9_54 : treeSum (term 11092009835083) 9 27649 = (-6787528146 : ℤ) := by decide +kernel
private theorem a9_55 : treeSum (term 11092009835083) 9 28161 = (-4639059272 : ℤ) := by decide +kernel
private theorem a9_56 : treeSum (term 11092009835083) 9 28673 = (710423403 : ℤ) := by decide +kernel
private theorem a9_57 : treeSum (term 11092009835083) 9 29185 = (10516050460 : ℤ) := by decide +kernel
private theorem a9_58 : treeSum (term 11092009835083) 9 29697 = (-5508179590 : ℤ) := by decide +kernel
private theorem a9_59 : treeSum (term 11092009835083) 9 30209 = (8394485544 : ℤ) := by decide +kernel
private theorem a9_60 : treeSum (term 11092009835083) 9 30721 = (2574509647 : ℤ) := by decide +kernel
private theorem a9_61 : treeSum (term 11092009835083) 9 31233 = (2844952901 : ℤ) := by decide +kernel
private theorem a9_62 : treeSum (term 11092009835083) 9 31745 = (3520269773 : ℤ) := by decide +kernel
private theorem a9_63 : treeSum (term 11092009835083) 9 32257 = (-9232970964 : ℤ) := by decide +kernel
private theorem a10_0 : treeSum (term 11092009835083) 10 1 = (-16582259681 : ℤ) := join a9_0 a9_1
private theorem a10_1 : treeSum (term 11092009835083) 10 1025 = (63993880409 : ℤ) := join a9_2 a9_3
private theorem a10_2 : treeSum (term 11092009835083) 10 2049 = (-54918881882 : ℤ) := join a9_4 a9_5
private theorem a10_3 : treeSum (term 11092009835083) 10 3073 = (-38158617571 : ℤ) := join a9_6 a9_7
private theorem a10_4 : treeSum (term 11092009835083) 10 4097 = (47592437442 : ℤ) := join a9_8 a9_9
private theorem a10_5 : treeSum (term 11092009835083) 10 5121 = (-7512638387 : ℤ) := join a9_10 a9_11
private theorem a10_6 : treeSum (term 11092009835083) 10 6145 = (3690552188 : ℤ) := join a9_12 a9_13
private theorem a10_7 : treeSum (term 11092009835083) 10 7169 = (33779492349 : ℤ) := join a9_14 a9_15
private theorem a10_8 : treeSum (term 11092009835083) 10 8193 = (-29943528698 : ℤ) := join a9_16 a9_17
private theorem a10_9 : treeSum (term 11092009835083) 10 9217 = (-17334937546 : ℤ) := join a9_18 a9_19
private theorem a10_10 : treeSum (term 11092009835083) 10 10241 = (13834124425 : ℤ) := join a9_20 a9_21
private theorem a10_11 : treeSum (term 11092009835083) 10 11265 = (22358411862 : ℤ) := join a9_22 a9_23
private theorem a10_12 : treeSum (term 11092009835083) 10 12289 = (-31319307912 : ℤ) := join a9_24 a9_25
private theorem a10_13 : treeSum (term 11092009835083) 10 13313 = (21317887215 : ℤ) := join a9_26 a9_27
private theorem a10_14 : treeSum (term 11092009835083) 10 14337 = (-14974269984 : ℤ) := join a9_28 a9_29
private theorem a10_15 : treeSum (term 11092009835083) 10 15361 = (-16238070586 : ℤ) := join a9_30 a9_31
private theorem a10_16 : treeSum (term 11092009835083) 10 16385 = (12521308922 : ℤ) := join a9_32 a9_33
private theorem a10_17 : treeSum (term 11092009835083) 10 17409 = (-3598901762 : ℤ) := join a9_34 a9_35
private theorem a10_18 : treeSum (term 11092009835083) 10 18433 = (35959373159 : ℤ) := join a9_36 a9_37
private theorem a10_19 : treeSum (term 11092009835083) 10 19457 = (-10588222375 : ℤ) := join a9_38 a9_39
private theorem a10_20 : treeSum (term 11092009835083) 10 20481 = (-1241998755 : ℤ) := join a9_40 a9_41
private theorem a10_21 : treeSum (term 11092009835083) 10 21505 = (-21329590836 : ℤ) := join a9_42 a9_43
private theorem a10_22 : treeSum (term 11092009835083) 10 22529 = (-4807247123 : ℤ) := join a9_44 a9_45
private theorem a10_23 : treeSum (term 11092009835083) 10 23553 = (-9804680725 : ℤ) := join a9_46 a9_47
private theorem a10_24 : treeSum (term 11092009835083) 10 24577 = (19268122279 : ℤ) := join a9_48 a9_49
private theorem a10_25 : treeSum (term 11092009835083) 10 25601 = (9305150213 : ℤ) := join a9_50 a9_51
private theorem a10_26 : treeSum (term 11092009835083) 10 26625 = (2557738667 : ℤ) := join a9_52 a9_53
private theorem a10_27 : treeSum (term 11092009835083) 10 27649 = (-11426587418 : ℤ) := join a9_54 a9_55
private theorem a10_28 : treeSum (term 11092009835083) 10 28673 = (11226473863 : ℤ) := join a9_56 a9_57
private theorem a10_29 : treeSum (term 11092009835083) 10 29697 = (2886305954 : ℤ) := join a9_58 a9_59
private theorem a10_30 : treeSum (term 11092009835083) 10 30721 = (5419462548 : ℤ) := join a9_60 a9_61
private theorem a10_31 : treeSum (term 11092009835083) 10 31745 = (-5712701191 : ℤ) := join a9_62 a9_63
private theorem a11_0 : treeSum (term 11092009835083) 11 1 = (47411620728 : ℤ) := join a10_0 a10_1
private theorem a11_1 : treeSum (term 11092009835083) 11 2049 = (-93077499453 : ℤ) := join a10_2 a10_3
private theorem a11_2 : treeSum (term 11092009835083) 11 4097 = (40079799055 : ℤ) := join a10_4 a10_5
private theorem a11_3 : treeSum (term 11092009835083) 11 6145 = (37470044537 : ℤ) := join a10_6 a10_7
private theorem a11_4 : treeSum (term 11092009835083) 11 8193 = (-47278466244 : ℤ) := join a10_8 a10_9
private theorem a11_5 : treeSum (term 11092009835083) 11 10241 = (36192536287 : ℤ) := join a10_10 a10_11
private theorem a11_6 : treeSum (term 11092009835083) 11 12289 = (-10001420697 : ℤ) := join a10_12 a10_13
private theorem a11_7 : treeSum (term 11092009835083) 11 14337 = (-31212340570 : ℤ) := join a10_14 a10_15
private theorem a11_8 : treeSum (term 11092009835083) 11 16385 = (8922407160 : ℤ) := join a10_16 a10_17
private theorem a11_9 : treeSum (term 11092009835083) 11 18433 = (25371150784 : ℤ) := join a10_18 a10_19
private theorem a11_10 : treeSum (term 11092009835083) 11 20481 = (-22571589591 : ℤ) := join a10_20 a10_21
private theorem a11_11 : treeSum (term 11092009835083) 11 22529 = (-14611927848 : ℤ) := join a10_22 a10_23
private theorem a11_12 : treeSum (term 11092009835083) 11 24577 = (28573272492 : ℤ) := join a10_24 a10_25
private theorem a11_13 : treeSum (term 11092009835083) 11 26625 = (-8868848751 : ℤ) := join a10_26 a10_27
private theorem a11_14 : treeSum (term 11092009835083) 11 28673 = (14112779817 : ℤ) := join a10_28 a10_29
private theorem a11_15 : treeSum (term 11092009835083) 11 30721 = (-293238643 : ℤ) := join a10_30 a10_31
private theorem a12_0 : treeSum (term 11092009835083) 12 1 = (-45665878725 : ℤ) := join a11_0 a11_1
private theorem a12_1 : treeSum (term 11092009835083) 12 4097 = (77549843592 : ℤ) := join a11_2 a11_3
private theorem a12_2 : treeSum (term 11092009835083) 12 8193 = (-11085929957 : ℤ) := join a11_4 a11_5
private theorem a12_3 : treeSum (term 11092009835083) 12 12289 = (-41213761267 : ℤ) := join a11_6 a11_7
private theorem a12_4 : treeSum (term 11092009835083) 12 16385 = (34293557944 : ℤ) := join a11_8 a11_9
private theorem a12_5 : treeSum (term 11092009835083) 12 20481 = (-37183517439 : ℤ) := join a11_10 a11_11
private theorem a12_6 : treeSum (term 11092009835083) 12 24577 = (19704423741 : ℤ) := join a11_12 a11_13
private theorem a12_7 : treeSum (term 11092009835083) 12 28673 = (13819541174 : ℤ) := join a11_14 a11_15
private theorem a13_0 : treeSum (term 11092009835083) 13 1 = (31883964867 : ℤ) := join a12_0 a12_1
private theorem a13_1 : treeSum (term 11092009835083) 13 8193 = (-52299691224 : ℤ) := join a12_2 a12_3
private theorem a13_2 : treeSum (term 11092009835083) 13 16385 = (-2889959495 : ℤ) := join a12_4 a12_5
private theorem a13_3 : treeSum (term 11092009835083) 13 24577 = (33523964915 : ℤ) := join a12_6 a12_7
private theorem a14_0 : treeSum (term 11092009835083) 14 1 = (-20415726357 : ℤ) := join a13_0 a13_1
private theorem a14_1 : treeSum (term 11092009835083) 14 16385 = (30634005420 : ℤ) := join a13_2 a13_3
private theorem a15_0 : treeSum (term 11092009835083) 15 1 = (10218279063 : ℤ) := join a14_0 a14_1

theorem ordinary_a : ordinary 11092009835083 32768 = 10218279063 := (sum_eq 11092009835083).symm.trans a15_0

private theorem b9_0 : treeSum (term 30110134441897) 9 1 = (-137419037335 : ℤ) := by decide +kernel
private theorem b9_1 : treeSum (term 30110134441897) 9 513 = (92405187217 : ℤ) := by decide +kernel
private theorem b9_2 : treeSum (term 30110134441897) 9 1025 = (76114434108 : ℤ) := by decide +kernel
private theorem b9_3 : treeSum (term 30110134441897) 9 1537 = (97601995210 : ℤ) := by decide +kernel
private theorem b9_4 : treeSum (term 30110134441897) 9 2049 = (-162021669600 : ℤ) := by decide +kernel
private theorem b9_5 : treeSum (term 30110134441897) 9 2561 = (12940038632 : ℤ) := by decide +kernel
private theorem b9_6 : treeSum (term 30110134441897) 9 3073 = (70249651216 : ℤ) := by decide +kernel
private theorem b9_7 : treeSum (term 30110134441897) 9 3585 = (-173834224443 : ℤ) := by decide +kernel
private theorem b9_8 : treeSum (term 30110134441897) 9 4097 = (131892267368 : ℤ) := by decide +kernel
private theorem b9_9 : treeSum (term 30110134441897) 9 4609 = (-2698846975 : ℤ) := by decide +kernel
private theorem b9_10 : treeSum (term 30110134441897) 9 5121 = (83009360316 : ℤ) := by decide +kernel
private theorem b9_11 : treeSum (term 30110134441897) 9 5633 = (-103403009009 : ℤ) := by decide +kernel
private theorem b9_12 : treeSum (term 30110134441897) 9 6145 = (-39306752906 : ℤ) := by decide +kernel
private theorem b9_13 : treeSum (term 30110134441897) 9 6657 = (49325047483 : ℤ) := by decide +kernel
private theorem b9_14 : treeSum (term 30110134441897) 9 7169 = (21949246126 : ℤ) := by decide +kernel
private theorem b9_15 : treeSum (term 30110134441897) 9 7681 = (69747846782 : ℤ) := by decide +kernel
private theorem b9_16 : treeSum (term 30110134441897) 9 8193 = (-20570712923 : ℤ) := by decide +kernel
private theorem b9_17 : treeSum (term 30110134441897) 9 8705 = (-60713354425 : ℤ) := by decide +kernel
private theorem b9_18 : treeSum (term 30110134441897) 9 9217 = (-97881156363 : ℤ) := by decide +kernel
private theorem b9_19 : treeSum (term 30110134441897) 9 9729 = (50824102864 : ℤ) := by decide +kernel
private theorem b9_20 : treeSum (term 30110134441897) 9 10241 = (-9483379627 : ℤ) := by decide +kernel
private theorem b9_21 : treeSum (term 30110134441897) 9 10753 = (47037200125 : ℤ) := by decide +kernel
private theorem b9_22 : treeSum (term 30110134441897) 9 11265 = (114251957204 : ℤ) := by decide +kernel
private theorem b9_23 : treeSum (term 30110134441897) 9 11777 = (-53558286951 : ℤ) := by decide +kernel
private theorem b9_24 : treeSum (term 30110134441897) 9 12289 = (-17554961078 : ℤ) := by decide +kernel
private theorem b9_25 : treeSum (term 30110134441897) 9 12801 = (-67463767362 : ℤ) := by decide +kernel
private theorem b9_26 : treeSum (term 30110134441897) 9 13313 = (36040992106 : ℤ) := by decide +kernel
private theorem b9_27 : treeSum (term 30110134441897) 9 13825 = (21828091998 : ℤ) := by decide +kernel
private theorem b9_28 : treeSum (term 30110134441897) 9 14337 = (-53111265868 : ℤ) := by decide +kernel
private theorem b9_29 : treeSum (term 30110134441897) 9 14849 = (12462430428 : ℤ) := by decide +kernel
private theorem b9_30 : treeSum (term 30110134441897) 9 15361 = (-25211029654 : ℤ) := by decide +kernel
private theorem b9_31 : treeSum (term 30110134441897) 9 15873 = (-18868492091 : ℤ) := by decide +kernel
private theorem b9_32 : treeSum (term 30110134441897) 9 16385 = (30778420723 : ℤ) := by decide +kernel
private theorem b9_33 : treeSum (term 30110134441897) 9 16897 = (3211658677 : ℤ) := by decide +kernel
private theorem b9_34 : treeSum (term 30110134441897) 9 17409 = (16941273370 : ℤ) := by decide +kernel
private theorem b9_35 : treeSum (term 30110134441897) 9 17921 = (-26710775714 : ℤ) := by decide +kernel
private theorem b9_36 : treeSum (term 30110134441897) 9 18433 = (78534534860 : ℤ) := by decide +kernel
private theorem b9_37 : treeSum (term 30110134441897) 9 18945 = (19080016224 : ℤ) := by decide +kernel
private theorem b9_38 : treeSum (term 30110134441897) 9 19457 = (-9184173221 : ℤ) := by decide +kernel
private theorem b9_39 : treeSum (term 30110134441897) 9 19969 = (-19558390521 : ℤ) := by decide +kernel
private theorem b9_40 : treeSum (term 30110134441897) 9 20481 = (19175983616 : ℤ) := by decide +kernel
private theorem b9_41 : treeSum (term 30110134441897) 9 20993 = (-22547487041 : ℤ) := by decide +kernel
private theorem b9_42 : treeSum (term 30110134441897) 9 21505 = (-27903807071 : ℤ) := by decide +kernel
private theorem b9_43 : treeSum (term 30110134441897) 9 22017 = (-29997047470 : ℤ) := by decide +kernel
private theorem b9_44 : treeSum (term 30110134441897) 9 22529 = (-6522885911 : ℤ) := by decide +kernel
private theorem b9_45 : treeSum (term 30110134441897) 9 23041 = (-6526765054 : ℤ) := by decide +kernel
private theorem b9_46 : treeSum (term 30110134441897) 9 23553 = (-25214499525 : ℤ) := by decide +kernel
private theorem b9_47 : treeSum (term 30110134441897) 9 24065 = (-1401078675 : ℤ) := by decide +kernel
private theorem b9_48 : treeSum (term 30110134441897) 9 24577 = (46179560972 : ℤ) := by decide +kernel
private theorem b9_49 : treeSum (term 30110134441897) 9 25089 = (6125274807 : ℤ) := by decide +kernel
private theorem b9_50 : treeSum (term 30110134441897) 9 25601 = (17346059509 : ℤ) := by decide +kernel
private theorem b9_51 : treeSum (term 30110134441897) 9 26113 = (7913503753 : ℤ) := by decide +kernel
private theorem b9_52 : treeSum (term 30110134441897) 9 26625 = (-32614459139 : ℤ) := by decide +kernel
private theorem b9_53 : treeSum (term 30110134441897) 9 27137 = (39557642248 : ℤ) := by decide +kernel
private theorem b9_54 : treeSum (term 30110134441897) 9 27649 = (-18425279829 : ℤ) := by decide +kernel
private theorem b9_55 : treeSum (term 30110134441897) 9 28161 = (-12593091809 : ℤ) := by decide +kernel
private theorem b9_56 : treeSum (term 30110134441897) 9 28673 = (1928500311 : ℤ) := by decide +kernel
private theorem b9_57 : treeSum (term 30110134441897) 9 29185 = (28546647370 : ℤ) := by decide +kernel
private theorem b9_58 : treeSum (term 30110134441897) 9 29697 = (-14952387423 : ℤ) := by decide +kernel
private theorem b9_59 : treeSum (term 30110134441897) 9 30209 = (22787492299 : ℤ) := by decide +kernel
private theorem b9_60 : treeSum (term 30110134441897) 9 30721 = (6988709256 : ℤ) := by decide +kernel
private theorem b9_61 : treeSum (term 30110134441897) 9 31233 = (7722848762 : ℤ) := by decide +kernel
private theorem b9_62 : treeSum (term 30110134441897) 9 31745 = (9556049607 : ℤ) := by decide +kernel
private theorem b9_63 : treeSum (term 30110134441897) 9 32257 = (-25063626997 : ℤ) := by decide +kernel
private theorem b10_0 : treeSum (term 30110134441897) 10 1 = (-45013850118 : ℤ) := join b9_0 b9_1
private theorem b10_1 : treeSum (term 30110134441897) 10 1025 = (173716429318 : ℤ) := join b9_2 b9_3
private theorem b10_2 : treeSum (term 30110134441897) 10 2049 = (-149081630968 : ℤ) := join b9_4 b9_5
private theorem b10_3 : treeSum (term 30110134441897) 10 3073 = (-103584573227 : ℤ) := join b9_6 b9_7
private theorem b10_4 : treeSum (term 30110134441897) 10 4097 = (129193420393 : ℤ) := join b9_8 b9_9
private theorem b10_5 : treeSum (term 30110134441897) 10 5121 = (-20393648693 : ℤ) := join b9_10 b9_11
private theorem b10_6 : treeSum (term 30110134441897) 10 6145 = (10018294577 : ℤ) := join b9_12 b9_13
private theorem b10_7 : treeSum (term 30110134441897) 10 7169 = (91697092908 : ℤ) := join b9_14 b9_15
private theorem b10_8 : treeSum (term 30110134441897) 10 8193 = (-81284067348 : ℤ) := join b9_16 b9_17
private theorem b10_9 : treeSum (term 30110134441897) 10 9217 = (-47057053499 : ℤ) := join b9_18 b9_19
private theorem b10_10 : treeSum (term 30110134441897) 10 10241 = (37553820498 : ℤ) := join b9_20 b9_21
private theorem b10_11 : treeSum (term 30110134441897) 10 11265 = (60693670253 : ℤ) := join b9_22 b9_23
private theorem b10_12 : treeSum (term 30110134441897) 10 12289 = (-85018728440 : ℤ) := join b9_24 b9_25
private theorem b10_13 : treeSum (term 30110134441897) 10 13313 = (57869084104 : ℤ) := join b9_26 b9_27
private theorem b10_14 : treeSum (term 30110134441897) 10 14337 = (-40648835440 : ℤ) := join b9_28 b9_29
private theorem b10_15 : treeSum (term 30110134441897) 10 15361 = (-44079521745 : ℤ) := join b9_30 b9_31
private theorem b10_16 : treeSum (term 30110134441897) 10 16385 = (33990079400 : ℤ) := join b9_32 b9_33
private theorem b10_17 : treeSum (term 30110134441897) 10 17409 = (-9769502344 : ℤ) := join b9_34 b9_35
private theorem b10_18 : treeSum (term 30110134441897) 10 18433 = (97614551084 : ℤ) := join b9_36 b9_37
private theorem b10_19 : treeSum (term 30110134441897) 10 19457 = (-28742563742 : ℤ) := join b9_38 b9_39
private theorem b10_20 : treeSum (term 30110134441897) 10 20481 = (-3371503425 : ℤ) := join b9_40 b9_41
private theorem b10_21 : treeSum (term 30110134441897) 10 21505 = (-57900854541 : ℤ) := join b9_42 b9_43
private theorem b10_22 : treeSum (term 30110134441897) 10 22529 = (-13049650965 : ℤ) := join b9_44 b9_45
private theorem b10_23 : treeSum (term 30110134441897) 10 23553 = (-26615578200 : ℤ) := join b9_46 b9_47
private theorem b10_24 : treeSum (term 30110134441897) 10 24577 = (52304835779 : ℤ) := join b9_48 b9_49
private theorem b10_25 : treeSum (term 30110134441897) 10 25601 = (25259563262 : ℤ) := join b9_50 b9_51
private theorem b10_26 : treeSum (term 30110134441897) 10 26625 = (6943183109 : ℤ) := join b9_52 b9_53
private theorem b10_27 : treeSum (term 30110134441897) 10 27649 = (-31018371638 : ℤ) := join b9_54 b9_55
private theorem b10_28 : treeSum (term 30110134441897) 10 28673 = (30475147681 : ℤ) := join b9_56 b9_57
private theorem b10_29 : treeSum (term 30110134441897) 10 29697 = (7835104876 : ℤ) := join b9_58 b9_59
private theorem b10_30 : treeSum (term 30110134441897) 10 30721 = (14711558018 : ℤ) := join b9_60 b9_61
private theorem b10_31 : treeSum (term 30110134441897) 10 31745 = (-15507577390 : ℤ) := join b9_62 b9_63
private theorem b11_0 : treeSum (term 30110134441897) 11 1 = (128702579200 : ℤ) := join b10_0 b10_1
private theorem b11_1 : treeSum (term 30110134441897) 11 2049 = (-252666204195 : ℤ) := join b10_2 b10_3
private theorem b11_2 : treeSum (term 30110134441897) 11 4097 = (108799771700 : ℤ) := join b10_4 b10_5
private theorem b11_3 : treeSum (term 30110134441897) 11 6145 = (101715387485 : ℤ) := join b10_6 b10_7
private theorem b11_4 : treeSum (term 30110134441897) 11 8193 = (-128341120847 : ℤ) := join b10_8 b10_9
private theorem b11_5 : treeSum (term 30110134441897) 11 10241 = (98247490751 : ℤ) := join b10_10 b10_11
private theorem b11_6 : treeSum (term 30110134441897) 11 12289 = (-27149644336 : ℤ) := join b10_12 b10_13
private theorem b11_7 : treeSum (term 30110134441897) 11 14337 = (-84728357185 : ℤ) := join b10_14 b10_15
private theorem b11_8 : treeSum (term 30110134441897) 11 16385 = (24220577056 : ℤ) := join b10_16 b10_17
private theorem b11_9 : treeSum (term 30110134441897) 11 18433 = (68871987342 : ℤ) := join b10_18 b10_19
private theorem b11_10 : treeSum (term 30110134441897) 11 20481 = (-61272357966 : ℤ) := join b10_20 b10_21
private theorem b11_11 : treeSum (term 30110134441897) 11 22529 = (-39665229165 : ℤ) := join b10_22 b10_23
private theorem b11_12 : treeSum (term 30110134441897) 11 24577 = (77564399041 : ℤ) := join b10_24 b10_25
private theorem b11_13 : treeSum (term 30110134441897) 11 26625 = (-24075188529 : ℤ) := join b10_26 b10_27
private theorem b11_14 : treeSum (term 30110134441897) 11 28673 = (38310252557 : ℤ) := join b10_28 b10_29
private theorem b11_15 : treeSum (term 30110134441897) 11 30721 = (-796019372 : ℤ) := join b10_30 b10_31
private theorem b12_0 : treeSum (term 30110134441897) 12 1 = (-123963624995 : ℤ) := join b11_0 b11_1
private theorem b12_1 : treeSum (term 30110134441897) 12 4097 = (210515159185 : ℤ) := join b11_2 b11_3
private theorem b12_2 : treeSum (term 30110134441897) 12 8193 = (-30093630096 : ℤ) := join b11_4 b11_5
private theorem b12_3 : treeSum (term 30110134441897) 12 12289 = (-111878001521 : ℤ) := join b11_6 b11_7
private theorem b12_4 : treeSum (term 30110134441897) 12 16385 = (93092564398 : ℤ) := join b11_8 b11_9
private theorem b12_5 : treeSum (term 30110134441897) 12 20481 = (-100937587131 : ℤ) := join b11_10 b11_11
private theorem b12_6 : treeSum (term 30110134441897) 12 24577 = (53489210512 : ℤ) := join b11_12 b11_13
private theorem b12_7 : treeSum (term 30110134441897) 12 28673 = (37514233185 : ℤ) := join b11_14 b11_15
private theorem b13_0 : treeSum (term 30110134441897) 13 1 = (86551534190 : ℤ) := join b12_0 b12_1
private theorem b13_1 : treeSum (term 30110134441897) 13 8193 = (-141971631617 : ℤ) := join b12_2 b12_3
private theorem b13_2 : treeSum (term 30110134441897) 13 16385 = (-7845022733 : ℤ) := join b12_4 b12_5
private theorem b13_3 : treeSum (term 30110134441897) 13 24577 = (91003443697 : ℤ) := join b12_6 b12_7
private theorem b14_0 : treeSum (term 30110134441897) 14 1 = (-55420097427 : ℤ) := join b13_0 b13_1
private theorem b14_1 : treeSum (term 30110134441897) 14 16385 = (83158420964 : ℤ) := join b13_2 b13_3
private theorem b15_0 : treeSum (term 30110134441897) 15 1 = (27738323537 : ℤ) := join b14_0 b14_1

theorem ordinary_b : ordinary 30110134441897 32768 = 27738323537 := (sum_eq 30110134441897).symm.trans b15_0

end
end

end PrimeResidues

/- Bitmask sieve certificates for the two square-root endpoint ranks of A247824.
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

private def baseLeast (v : ℕ) : ℕ := if 2 ∣ v then 2 else baseTrial v 32 3

private theorem baseLeast_eq (v : ℕ) : baseLeast v = v.minFac := by
  simp only [baseLeast, baseTrial_eq, Nat.minFac]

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
private theorem inc98304 : segCount (sieveW 65536 32768 basePrimes) 0 32768 = 2897 := by decide +kernel
private theorem at98304 : Nat.count Nat.Prime 98304 = 9439 :=
  step (by decide) (by decide) at65536 inc98304 (by decide) (by decide)
private theorem inc131072 : segCount (sieveW 98304 32768 basePrimes) 0 32768 = 2812 := by decide +kernel
private theorem at131072 : Nat.count Nat.Prime 131072 = 12251 :=
  step (by decide) (by decide) at98304 inc131072 (by decide) (by decide)
private theorem inc163840 : segCount (sieveW 131072 32768 basePrimes) 0 32768 = 2748 := by decide +kernel
private theorem at163840 : Nat.count Nat.Prime 163840 = 14999 :=
  step (by decide) (by decide) at131072 inc163840 (by decide) (by decide)
private theorem inc196608 : segCount (sieveW 163840 32768 basePrimes) 0 32768 = 2705 := by decide +kernel
private theorem at196608 : Nat.count Nat.Prime 196608 = 17704 :=
  step (by decide) (by decide) at163840 inc196608 (by decide) (by decide)
private theorem inc229376 : segCount (sieveW 196608 32768 basePrimes) 0 32768 = 2675 := by decide +kernel
private theorem at229376 : Nat.count Nat.Prime 229376 = 20379 :=
  step (by decide) (by decide) at196608 inc229376 (by decide) (by decide)
private theorem inc262144 : segCount (sieveW 229376 32768 basePrimes) 0 32768 = 2621 := by decide +kernel
private theorem at262144 : Nat.count Nat.Prime 262144 = 23000 :=
  step (by decide) (by decide) at229376 inc262144 (by decide) (by decide)
private theorem inc294912 : segCount (sieveW 262144 32768 basePrimes) 0 32768 = 2607 := by decide +kernel
private theorem at294912 : Nat.count Nat.Prime 294912 = 25607 :=
  step (by decide) (by decide) at262144 inc294912 (by decide) (by decide)
private theorem inc327680 : segCount (sieveW 294912 32768 basePrimes) 0 32768 = 2616 := by decide +kernel
private theorem at327680 : Nat.count Nat.Prime 327680 = 28223 :=
  step (by decide) (by decide) at294912 inc327680 (by decide) (by decide)
private theorem inc360448 : segCount (sieveW 327680 32768 basePrimes) 0 32768 = 2566 := by decide +kernel
private theorem at360448 : Nat.count Nat.Prime 360448 = 30789 :=
  step (by decide) (by decide) at327680 inc360448 (by decide) (by decide)
private theorem inc393216 : segCount (sieveW 360448 32768 basePrimes) 0 32768 = 2546 := by decide +kernel
private theorem at393216 : Nat.count Nat.Prime 393216 = 33335 :=
  step (by decide) (by decide) at360448 inc393216 (by decide) (by decide)
private theorem inc425984 : segCount (sieveW 393216 32768 basePrimes) 0 32768 = 2516 := by decide +kernel
private theorem at425984 : Nat.count Nat.Prime 425984 = 35851 :=
  step (by decide) (by decide) at393216 inc425984 (by decide) (by decide)
private theorem inc458752 : segCount (sieveW 425984 32768 basePrimes) 0 32768 = 2517 := by decide +kernel
private theorem at458752 : Nat.count Nat.Prime 458752 = 38368 :=
  step (by decide) (by decide) at425984 inc458752 (by decide) (by decide)
private theorem inc491520 : segCount (sieveW 458752 32768 basePrimes) 0 32768 = 2515 := by decide +kernel
private theorem at491520 : Nat.count Nat.Prime 491520 = 40883 :=
  step (by decide) (by decide) at458752 inc491520 (by decide) (by decide)
private theorem inc524288 : segCount (sieveW 491520 32768 basePrimes) 0 32768 = 2507 := by decide +kernel
private theorem at524288 : Nat.count Nat.Prime 524288 = 43390 :=
  step (by decide) (by decide) at491520 inc524288 (by decide) (by decide)
private theorem inc557056 : segCount (sieveW 524288 32768 basePrimes) 0 32768 = 2468 := by decide +kernel
private theorem at557056 : Nat.count Nat.Prime 557056 = 45858 :=
  step (by decide) (by decide) at524288 inc557056 (by decide) (by decide)
private theorem inc589824 : segCount (sieveW 557056 32768 basePrimes) 0 32768 = 2482 := by decide +kernel
private theorem at589824 : Nat.count Nat.Prime 589824 = 48340 :=
  step (by decide) (by decide) at557056 inc589824 (by decide) (by decide)
private theorem inc622592 : segCount (sieveW 589824 32768 basePrimes) 0 32768 = 2465 := by decide +kernel
private theorem at622592 : Nat.count Nat.Prime 622592 = 50805 :=
  step (by decide) (by decide) at589824 inc622592 (by decide) (by decide)
private theorem inc655360 : segCount (sieveW 622592 32768 basePrimes) 0 32768 = 2423 := by decide +kernel
private theorem at655360 : Nat.count Nat.Prime 655360 = 53228 :=
  step (by decide) (by decide) at622592 inc655360 (by decide) (by decide)
private theorem inc688128 : segCount (sieveW 655360 32768 basePrimes) 0 32768 = 2444 := by decide +kernel
private theorem at688128 : Nat.count Nat.Prime 688128 = 55672 :=
  step (by decide) (by decide) at655360 inc688128 (by decide) (by decide)
private theorem inc720896 : segCount (sieveW 688128 32768 basePrimes) 0 32768 = 2424 := by decide +kernel
private theorem at720896 : Nat.count Nat.Prime 720896 = 58096 :=
  step (by decide) (by decide) at688128 inc720896 (by decide) (by decide)
private theorem inc753664 : segCount (sieveW 720896 32768 basePrimes) 0 32768 = 2413 := by decide +kernel
private theorem at753664 : Nat.count Nat.Prime 753664 = 60509 :=
  step (by decide) (by decide) at720896 inc753664 (by decide) (by decide)
private theorem inc786432 : segCount (sieveW 753664 32768 basePrimes) 0 32768 = 2437 := by decide +kernel
private theorem at786432 : Nat.count Nat.Prime 786432 = 62946 :=
  step (by decide) (by decide) at753664 inc786432 (by decide) (by decide)
private theorem inc819200 : segCount (sieveW 786432 32768 basePrimes) 0 32768 = 2402 := by decide +kernel
private theorem at819200 : Nat.count Nat.Prime 819200 = 65348 :=
  step (by decide) (by decide) at786432 inc819200 (by decide) (by decide)
private theorem inc851968 : segCount (sieveW 819200 32768 basePrimes) 0 32768 = 2415 := by decide +kernel
private theorem at851968 : Nat.count Nat.Prime 851968 = 67763 :=
  step (by decide) (by decide) at819200 inc851968 (by decide) (by decide)
private theorem inc884736 : segCount (sieveW 851968 32768 basePrimes) 0 32768 = 2406 := by decide +kernel
private theorem at884736 : Nat.count Nat.Prime 884736 = 70169 :=
  step (by decide) (by decide) at851968 inc884736 (by decide) (by decide)
private theorem inc917504 : segCount (sieveW 884736 32768 basePrimes) 0 32768 = 2378 := by decide +kernel
private theorem at917504 : Nat.count Nat.Prime 917504 = 72547 :=
  step (by decide) (by decide) at884736 inc917504 (by decide) (by decide)
private theorem inc950272 : segCount (sieveW 917504 32768 basePrimes) 0 32768 = 2381 := by decide +kernel
private theorem at950272 : Nat.count Nat.Prime 950272 = 74928 :=
  step (by decide) (by decide) at917504 inc950272 (by decide) (by decide)
private theorem inc983040 : segCount (sieveW 950272 32768 basePrimes) 0 32768 = 2351 := by decide +kernel
private theorem at983040 : Nat.count Nat.Prime 983040 = 77279 :=
  step (by decide) (by decide) at950272 inc983040 (by decide) (by decide)
private theorem inc1015808 : segCount (sieveW 983040 32768 basePrimes) 0 32768 = 2388 := by decide +kernel
private theorem at1015808 : Nat.count Nat.Prime 1015808 = 79667 :=
  step (by decide) (by decide) at983040 inc1015808 (by decide) (by decide)
private theorem inc1048576 : segCount (sieveW 1015808 32768 basePrimes) 0 32768 = 2358 := by decide +kernel
private theorem at1048576 : Nat.count Nat.Prime 1048576 = 82025 :=
  step (by decide) (by decide) at1015808 inc1048576 (by decide) (by decide)
private theorem inc1081344 : segCount (sieveW 1048576 32768 basePrimes) 0 32768 = 2354 := by decide +kernel
private theorem at1081344 : Nat.count Nat.Prime 1081344 = 84379 :=
  step (by decide) (by decide) at1048576 inc1081344 (by decide) (by decide)
private theorem inc1114112 : segCount (sieveW 1081344 32768 basePrimes) 0 32768 = 2377 := by decide +kernel
private theorem at1114112 : Nat.count Nat.Prime 1114112 = 86756 :=
  step (by decide) (by decide) at1081344 inc1114112 (by decide) (by decide)
private theorem inc1146880 : segCount (sieveW 1114112 32768 basePrimes) 0 32768 = 2326 := by decide +kernel
private theorem at1146880 : Nat.count Nat.Prime 1146880 = 89082 :=
  step (by decide) (by decide) at1114112 inc1146880 (by decide) (by decide)
private theorem inc1179648 : segCount (sieveW 1146880 32768 basePrimes) 0 32768 = 2383 := by decide +kernel
private theorem at1179648 : Nat.count Nat.Prime 1179648 = 91465 :=
  step (by decide) (by decide) at1146880 inc1179648 (by decide) (by decide)
private theorem inc1212416 : segCount (sieveW 1179648 32768 basePrimes) 0 32768 = 2329 := by decide +kernel
private theorem at1212416 : Nat.count Nat.Prime 1212416 = 93794 :=
  step (by decide) (by decide) at1179648 inc1212416 (by decide) (by decide)
private theorem inc1245184 : segCount (sieveW 1212416 32768 basePrimes) 0 32768 = 2319 := by decide +kernel
private theorem at1245184 : Nat.count Nat.Prime 1245184 = 96113 :=
  step (by decide) (by decide) at1212416 inc1245184 (by decide) (by decide)
private theorem inc1277952 : segCount (sieveW 1245184 32768 basePrimes) 0 32768 = 2347 := by decide +kernel
private theorem at1277952 : Nat.count Nat.Prime 1277952 = 98460 :=
  step (by decide) (by decide) at1245184 inc1277952 (by decide) (by decide)
private theorem inc1310720 : segCount (sieveW 1277952 32768 basePrimes) 0 32768 = 2326 := by decide +kernel
private theorem at1310720 : Nat.count Nat.Prime 1310720 = 100786 :=
  step (by decide) (by decide) at1277952 inc1310720 (by decide) (by decide)
private theorem inc1343488 : segCount (sieveW 1310720 32768 basePrimes) 0 32768 = 2323 := by decide +kernel
private theorem at1343488 : Nat.count Nat.Prime 1343488 = 103109 :=
  step (by decide) (by decide) at1310720 inc1343488 (by decide) (by decide)
private theorem inc1376256 : segCount (sieveW 1343488 32768 basePrimes) 0 32768 = 2298 := by decide +kernel
private theorem at1376256 : Nat.count Nat.Prime 1376256 = 105407 :=
  step (by decide) (by decide) at1343488 inc1376256 (by decide) (by decide)
private theorem inc1409024 : segCount (sieveW 1376256 32768 basePrimes) 0 32768 = 2331 := by decide +kernel
private theorem at1409024 : Nat.count Nat.Prime 1409024 = 107738 :=
  step (by decide) (by decide) at1376256 inc1409024 (by decide) (by decide)
private theorem inc1441792 : segCount (sieveW 1409024 32768 basePrimes) 0 32768 = 2318 := by decide +kernel
private theorem at1441792 : Nat.count Nat.Prime 1441792 = 110056 :=
  step (by decide) (by decide) at1409024 inc1441792 (by decide) (by decide)
private theorem inc1474560 : segCount (sieveW 1441792 32768 basePrimes) 0 32768 = 2307 := by decide +kernel
private theorem at1474560 : Nat.count Nat.Prime 1474560 = 112363 :=
  step (by decide) (by decide) at1441792 inc1474560 (by decide) (by decide)
private theorem inc1507328 : segCount (sieveW 1474560 32768 basePrimes) 0 32768 = 2337 := by decide +kernel
private theorem at1507328 : Nat.count Nat.Prime 1507328 = 114700 :=
  step (by decide) (by decide) at1474560 inc1507328 (by decide) (by decide)
private theorem inc1540096 : segCount (sieveW 1507328 32768 basePrimes) 0 32768 = 2273 := by decide +kernel
private theorem at1540096 : Nat.count Nat.Prime 1540096 = 116973 :=
  step (by decide) (by decide) at1507328 inc1540096 (by decide) (by decide)
private theorem inc1572864 : segCount (sieveW 1540096 32768 basePrimes) 0 32768 = 2295 := by decide +kernel
private theorem at1572864 : Nat.count Nat.Prime 1572864 = 119268 :=
  step (by decide) (by decide) at1540096 inc1572864 (by decide) (by decide)
private theorem inc1605632 : segCount (sieveW 1572864 32768 basePrimes) 0 32768 = 2282 := by decide +kernel
private theorem at1605632 : Nat.count Nat.Prime 1605632 = 121550 :=
  step (by decide) (by decide) at1572864 inc1605632 (by decide) (by decide)
private theorem inc1638400 : segCount (sieveW 1605632 32768 basePrimes) 0 32768 = 2291 := by decide +kernel
private theorem at1638400 : Nat.count Nat.Prime 1638400 = 123841 :=
  step (by decide) (by decide) at1605632 inc1638400 (by decide) (by decide)
private theorem inc1671168 : segCount (sieveW 1638400 32768 basePrimes) 0 32768 = 2288 := by decide +kernel
private theorem at1671168 : Nat.count Nat.Prime 1671168 = 126129 :=
  step (by decide) (by decide) at1638400 inc1671168 (by decide) (by decide)
private theorem inc1703936 : segCount (sieveW 1671168 32768 basePrimes) 0 32768 = 2284 := by decide +kernel
private theorem at1703936 : Nat.count Nat.Prime 1703936 = 128413 :=
  step (by decide) (by decide) at1671168 inc1703936 (by decide) (by decide)
private theorem inc1736704 : segCount (sieveW 1703936 32768 basePrimes) 0 32768 = 2253 := by decide +kernel
private theorem at1736704 : Nat.count Nat.Prime 1736704 = 130666 :=
  step (by decide) (by decide) at1703936 inc1736704 (by decide) (by decide)
private theorem inc1769472 : segCount (sieveW 1736704 32768 basePrimes) 0 32768 = 2271 := by decide +kernel
private theorem at1769472 : Nat.count Nat.Prime 1769472 = 132937 :=
  step (by decide) (by decide) at1736704 inc1769472 (by decide) (by decide)
private theorem inc1802240 : segCount (sieveW 1769472 32768 basePrimes) 0 32768 = 2290 := by decide +kernel
private theorem at1802240 : Nat.count Nat.Prime 1802240 = 135227 :=
  step (by decide) (by decide) at1769472 inc1802240 (by decide) (by decide)
private theorem inc1835008 : segCount (sieveW 1802240 32768 basePrimes) 0 32768 = 2297 := by decide +kernel
private theorem at1835008 : Nat.count Nat.Prime 1835008 = 137524 :=
  step (by decide) (by decide) at1802240 inc1835008 (by decide) (by decide)
private theorem inc1867776 : segCount (sieveW 1835008 32768 basePrimes) 0 32768 = 2278 := by decide +kernel
private theorem at1867776 : Nat.count Nat.Prime 1867776 = 139802 :=
  step (by decide) (by decide) at1835008 inc1867776 (by decide) (by decide)
private theorem inc1900544 : segCount (sieveW 1867776 32768 basePrimes) 0 32768 = 2269 := by decide +kernel
private theorem at1900544 : Nat.count Nat.Prime 1900544 = 142071 :=
  step (by decide) (by decide) at1867776 inc1900544 (by decide) (by decide)
private theorem inc1933312 : segCount (sieveW 1900544 32768 basePrimes) 0 32768 = 2277 := by decide +kernel
private theorem at1933312 : Nat.count Nat.Prime 1933312 = 144348 :=
  step (by decide) (by decide) at1900544 inc1933312 (by decide) (by decide)
private theorem inc1966080 : segCount (sieveW 1933312 32768 basePrimes) 0 32768 = 2257 := by decide +kernel
private theorem at1966080 : Nat.count Nat.Prime 1966080 = 146605 :=
  step (by decide) (by decide) at1933312 inc1966080 (by decide) (by decide)
private theorem inc1998848 : segCount (sieveW 1966080 32768 basePrimes) 0 32768 = 2253 := by decide +kernel
private theorem at1998848 : Nat.count Nat.Prime 1998848 = 148858 :=
  step (by decide) (by decide) at1966080 inc1998848 (by decide) (by decide)
private theorem inc2031616 : segCount (sieveW 1998848 32768 basePrimes) 0 32768 = 2270 := by decide +kernel
private theorem at2031616 : Nat.count Nat.Prime 2031616 = 151128 :=
  step (by decide) (by decide) at1998848 inc2031616 (by decide) (by decide)
private theorem inc2064384 : segCount (sieveW 2031616 32768 basePrimes) 0 32768 = 2256 := by decide +kernel
private theorem at2064384 : Nat.count Nat.Prime 2064384 = 153384 :=
  step (by decide) (by decide) at2031616 inc2064384 (by decide) (by decide)
private theorem inc2097152 : segCount (sieveW 2064384 32768 basePrimes) 0 32768 = 2227 := by decide +kernel
private theorem at2097152 : Nat.count Nat.Prime 2097152 = 155611 :=
  step (by decide) (by decide) at2064384 inc2097152 (by decide) (by decide)
private theorem inc2129920 : segCount (sieveW 2097152 32768 basePrimes) 0 32768 = 2269 := by decide +kernel
private theorem at2129920 : Nat.count Nat.Prime 2129920 = 157880 :=
  step (by decide) (by decide) at2097152 inc2129920 (by decide) (by decide)
private theorem inc2162688 : segCount (sieveW 2129920 32768 basePrimes) 0 32768 = 2264 := by decide +kernel
private theorem at2162688 : Nat.count Nat.Prime 2162688 = 160144 :=
  step (by decide) (by decide) at2129920 inc2162688 (by decide) (by decide)
private theorem inc2195456 : segCount (sieveW 2162688 32768 basePrimes) 0 32768 = 2229 := by decide +kernel
private theorem at2195456 : Nat.count Nat.Prime 2195456 = 162373 :=
  step (by decide) (by decide) at2162688 inc2195456 (by decide) (by decide)
private theorem inc2228224 : segCount (sieveW 2195456 32768 basePrimes) 0 32768 = 2225 := by decide +kernel
private theorem at2228224 : Nat.count Nat.Prime 2228224 = 164598 :=
  step (by decide) (by decide) at2195456 inc2228224 (by decide) (by decide)
private theorem inc2260992 : segCount (sieveW 2228224 32768 basePrimes) 0 32768 = 2251 := by decide +kernel
private theorem at2260992 : Nat.count Nat.Prime 2260992 = 166849 :=
  step (by decide) (by decide) at2228224 inc2260992 (by decide) (by decide)
private theorem inc2293760 : segCount (sieveW 2260992 32768 basePrimes) 0 32768 = 2235 := by decide +kernel
private theorem at2293760 : Nat.count Nat.Prime 2293760 = 169084 :=
  step (by decide) (by decide) at2260992 inc2293760 (by decide) (by decide)
private theorem inc2326528 : segCount (sieveW 2293760 32768 basePrimes) 0 32768 = 2208 := by decide +kernel
private theorem at2326528 : Nat.count Nat.Prime 2326528 = 171292 :=
  step (by decide) (by decide) at2293760 inc2326528 (by decide) (by decide)
private theorem inc2359296 : segCount (sieveW 2326528 32768 basePrimes) 0 32768 = 2222 := by decide +kernel
private theorem at2359296 : Nat.count Nat.Prime 2359296 = 173514 :=
  step (by decide) (by decide) at2326528 inc2359296 (by decide) (by decide)
private theorem inc2392064 : segCount (sieveW 2359296 32768 basePrimes) 0 32768 = 2247 := by decide +kernel
private theorem at2392064 : Nat.count Nat.Prime 2392064 = 175761 :=
  step (by decide) (by decide) at2359296 inc2392064 (by decide) (by decide)
private theorem inc2424832 : segCount (sieveW 2392064 32768 basePrimes) 0 32768 = 2213 := by decide +kernel
private theorem at2424832 : Nat.count Nat.Prime 2424832 = 177974 :=
  step (by decide) (by decide) at2392064 inc2424832 (by decide) (by decide)
private theorem inc2457600 : segCount (sieveW 2424832 32768 basePrimes) 0 32768 = 2223 := by decide +kernel
private theorem at2457600 : Nat.count Nat.Prime 2457600 = 180197 :=
  step (by decide) (by decide) at2424832 inc2457600 (by decide) (by decide)
private theorem inc2490368 : segCount (sieveW 2457600 32768 basePrimes) 0 32768 = 2223 := by decide +kernel
private theorem at2490368 : Nat.count Nat.Prime 2490368 = 182420 :=
  step (by decide) (by decide) at2457600 inc2490368 (by decide) (by decide)
private theorem inc2523136 : segCount (sieveW 2490368 32768 basePrimes) 0 32768 = 2214 := by decide +kernel
private theorem at2523136 : Nat.count Nat.Prime 2523136 = 184634 :=
  step (by decide) (by decide) at2490368 inc2523136 (by decide) (by decide)
private theorem inc2555904 : segCount (sieveW 2523136 32768 basePrimes) 0 32768 = 2232 := by decide +kernel
private theorem at2555904 : Nat.count Nat.Prime 2555904 = 186866 :=
  step (by decide) (by decide) at2523136 inc2555904 (by decide) (by decide)
private theorem inc2588672 : segCount (sieveW 2555904 32768 basePrimes) 0 32768 = 2245 := by decide +kernel
private theorem at2588672 : Nat.count Nat.Prime 2588672 = 189111 :=
  step (by decide) (by decide) at2555904 inc2588672 (by decide) (by decide)
private theorem inc2621440 : segCount (sieveW 2588672 32768 basePrimes) 0 32768 = 2197 := by decide +kernel
private theorem at2621440 : Nat.count Nat.Prime 2621440 = 191308 :=
  step (by decide) (by decide) at2588672 inc2621440 (by decide) (by decide)
private theorem inc2654208 : segCount (sieveW 2621440 32768 basePrimes) 0 32768 = 2232 := by decide +kernel
private theorem at2654208 : Nat.count Nat.Prime 2654208 = 193540 :=
  step (by decide) (by decide) at2621440 inc2654208 (by decide) (by decide)
private theorem inc2686976 : segCount (sieveW 2654208 32768 basePrimes) 0 32768 = 2206 := by decide +kernel
private theorem at2686976 : Nat.count Nat.Prime 2686976 = 195746 :=
  step (by decide) (by decide) at2654208 inc2686976 (by decide) (by decide)
private theorem inc2719744 : segCount (sieveW 2686976 32768 basePrimes) 0 32768 = 2261 := by decide +kernel
private theorem at2719744 : Nat.count Nat.Prime 2719744 = 198007 :=
  step (by decide) (by decide) at2686976 inc2719744 (by decide) (by decide)
private theorem inc2752512 : segCount (sieveW 2719744 32768 basePrimes) 0 32768 = 2160 := by decide +kernel
private theorem at2752512 : Nat.count Nat.Prime 2752512 = 200167 :=
  step (by decide) (by decide) at2719744 inc2752512 (by decide) (by decide)
private theorem inc2785280 : segCount (sieveW 2752512 32768 basePrimes) 0 32768 = 2209 := by decide +kernel
private theorem at2785280 : Nat.count Nat.Prime 2785280 = 202376 :=
  step (by decide) (by decide) at2752512 inc2785280 (by decide) (by decide)
private theorem inc2818048 : segCount (sieveW 2785280 32768 basePrimes) 0 32768 = 2237 := by decide +kernel
private theorem at2818048 : Nat.count Nat.Prime 2818048 = 204613 :=
  step (by decide) (by decide) at2785280 inc2818048 (by decide) (by decide)
private theorem inc2850816 : segCount (sieveW 2818048 32768 basePrimes) 0 32768 = 2230 := by decide +kernel
private theorem at2850816 : Nat.count Nat.Prime 2850816 = 206843 :=
  step (by decide) (by decide) at2818048 inc2850816 (by decide) (by decide)
private theorem inc2883584 : segCount (sieveW 2850816 32768 basePrimes) 0 32768 = 2171 := by decide +kernel
private theorem at2883584 : Nat.count Nat.Prime 2883584 = 209014 :=
  step (by decide) (by decide) at2850816 inc2883584 (by decide) (by decide)
private theorem inc2916352 : segCount (sieveW 2883584 32768 basePrimes) 0 32768 = 2191 := by decide +kernel
private theorem at2916352 : Nat.count Nat.Prime 2916352 = 211205 :=
  step (by decide) (by decide) at2883584 inc2916352 (by decide) (by decide)
private theorem inc2949120 : segCount (sieveW 2916352 32768 basePrimes) 0 32768 = 2185 := by decide +kernel
private theorem at2949120 : Nat.count Nat.Prime 2949120 = 213390 :=
  step (by decide) (by decide) at2916352 inc2949120 (by decide) (by decide)
private theorem inc2981888 : segCount (sieveW 2949120 32768 basePrimes) 0 32768 = 2204 := by decide +kernel
private theorem at2981888 : Nat.count Nat.Prime 2981888 = 215594 :=
  step (by decide) (by decide) at2949120 inc2981888 (by decide) (by decide)
private theorem inc3014656 : segCount (sieveW 2981888 32768 basePrimes) 0 32768 = 2213 := by decide +kernel
private theorem at3014656 : Nat.count Nat.Prime 3014656 = 217807 :=
  step (by decide) (by decide) at2981888 inc3014656 (by decide) (by decide)
private theorem inc3047424 : segCount (sieveW 3014656 32768 basePrimes) 0 32768 = 2166 := by decide +kernel
private theorem at3047424 : Nat.count Nat.Prime 3047424 = 219973 :=
  step (by decide) (by decide) at3014656 inc3047424 (by decide) (by decide)
private theorem inc3080192 : segCount (sieveW 3047424 32768 basePrimes) 0 32768 = 2192 := by decide +kernel
private theorem at3080192 : Nat.count Nat.Prime 3080192 = 222165 :=
  step (by decide) (by decide) at3047424 inc3080192 (by decide) (by decide)
private theorem inc3112960 : segCount (sieveW 3080192 32768 basePrimes) 0 32768 = 2193 := by decide +kernel
private theorem at3112960 : Nat.count Nat.Prime 3112960 = 224358 :=
  step (by decide) (by decide) at3080192 inc3112960 (by decide) (by decide)
private theorem inc3145728 : segCount (sieveW 3112960 32768 basePrimes) 0 32768 = 2191 := by decide +kernel
private theorem at3145728 : Nat.count Nat.Prime 3145728 = 226549 :=
  step (by decide) (by decide) at3112960 inc3145728 (by decide) (by decide)
private theorem inc3178496 : segCount (sieveW 3145728 32768 basePrimes) 0 32768 = 2205 := by decide +kernel
private theorem at3178496 : Nat.count Nat.Prime 3178496 = 228754 :=
  step (by decide) (by decide) at3145728 inc3178496 (by decide) (by decide)
private theorem inc3211264 : segCount (sieveW 3178496 32768 basePrimes) 0 32768 = 2230 := by decide +kernel
private theorem at3211264 : Nat.count Nat.Prime 3211264 = 230984 :=
  step (by decide) (by decide) at3178496 inc3211264 (by decide) (by decide)
private theorem inc3244032 : segCount (sieveW 3211264 32768 basePrimes) 0 32768 = 2198 := by decide +kernel
private theorem at3244032 : Nat.count Nat.Prime 3244032 = 233182 :=
  step (by decide) (by decide) at3211264 inc3244032 (by decide) (by decide)
private theorem inc3276800 : segCount (sieveW 3244032 32768 basePrimes) 0 32768 = 2188 := by decide +kernel
private theorem at3276800 : Nat.count Nat.Prime 3276800 = 235370 :=
  step (by decide) (by decide) at3244032 inc3276800 (by decide) (by decide)
private theorem inc3309568 : segCount (sieveW 3276800 32768 basePrimes) 0 32768 = 2174 := by decide +kernel
private theorem at3309568 : Nat.count Nat.Prime 3309568 = 237544 :=
  step (by decide) (by decide) at3276800 inc3309568 (by decide) (by decide)
private theorem inc3330467 : segCount (sieveW 3309568 32768 basePrimes) 0 20899 = 1391 := by decide +kernel
private theorem at3330467 : Nat.count Nat.Prime 3330467 = 238935 :=
  step (by decide) (by decide) at3309568 inc3330467 (by decide) (by decide)
private theorem inc3342336 : segCount (sieveW 3309568 32768 basePrimes) 0 32768 = 2181 := by decide +kernel
private theorem at3342336 : Nat.count Nat.Prime 3342336 = 239725 :=
  step (by decide) (by decide) at3309568 inc3342336 (by decide) (by decide)
private theorem inc3375104 : segCount (sieveW 3342336 32768 basePrimes) 0 32768 = 2148 := by decide +kernel
private theorem at3375104 : Nat.count Nat.Prime 3375104 = 241873 :=
  step (by decide) (by decide) at3342336 inc3375104 (by decide) (by decide)
private theorem inc3407872 : segCount (sieveW 3375104 32768 basePrimes) 0 32768 = 2196 := by decide +kernel
private theorem at3407872 : Nat.count Nat.Prime 3407872 = 244069 :=
  step (by decide) (by decide) at3375104 inc3407872 (by decide) (by decide)
private theorem inc3440640 : segCount (sieveW 3407872 32768 basePrimes) 0 32768 = 2213 := by decide +kernel
private theorem at3440640 : Nat.count Nat.Prime 3440640 = 246282 :=
  step (by decide) (by decide) at3407872 inc3440640 (by decide) (by decide)
private theorem inc3473408 : segCount (sieveW 3440640 32768 basePrimes) 0 32768 = 2147 := by decide +kernel
private theorem at3473408 : Nat.count Nat.Prime 3473408 = 248429 :=
  step (by decide) (by decide) at3440640 inc3473408 (by decide) (by decide)
private theorem inc3506176 : segCount (sieveW 3473408 32768 basePrimes) 0 32768 = 2133 := by decide +kernel
private theorem at3506176 : Nat.count Nat.Prime 3506176 = 250562 :=
  step (by decide) (by decide) at3473408 inc3506176 (by decide) (by decide)
private theorem inc3538944 : segCount (sieveW 3506176 32768 basePrimes) 0 32768 = 2125 := by decide +kernel
private theorem at3538944 : Nat.count Nat.Prime 3538944 = 252687 :=
  step (by decide) (by decide) at3506176 inc3538944 (by decide) (by decide)
private theorem inc3571712 : segCount (sieveW 3538944 32768 basePrimes) 0 32768 = 2180 := by decide +kernel
private theorem at3571712 : Nat.count Nat.Prime 3571712 = 254867 :=
  step (by decide) (by decide) at3538944 inc3571712 (by decide) (by decide)
private theorem inc3604480 : segCount (sieveW 3571712 32768 basePrimes) 0 32768 = 2157 := by decide +kernel
private theorem at3604480 : Nat.count Nat.Prime 3604480 = 257024 :=
  step (by decide) (by decide) at3571712 inc3604480 (by decide) (by decide)
private theorem inc3637248 : segCount (sieveW 3604480 32768 basePrimes) 0 32768 = 2220 := by decide +kernel
private theorem at3637248 : Nat.count Nat.Prime 3637248 = 259244 :=
  step (by decide) (by decide) at3604480 inc3637248 (by decide) (by decide)
private theorem inc3670016 : segCount (sieveW 3637248 32768 basePrimes) 0 32768 = 2134 := by decide +kernel
private theorem at3670016 : Nat.count Nat.Prime 3670016 = 261378 :=
  step (by decide) (by decide) at3637248 inc3670016 (by decide) (by decide)
private theorem inc3702784 : segCount (sieveW 3670016 32768 basePrimes) 0 32768 = 2204 := by decide +kernel
private theorem at3702784 : Nat.count Nat.Prime 3702784 = 263582 :=
  step (by decide) (by decide) at3670016 inc3702784 (by decide) (by decide)
private theorem inc3735552 : segCount (sieveW 3702784 32768 basePrimes) 0 32768 = 2190 := by decide +kernel
private theorem at3735552 : Nat.count Nat.Prime 3735552 = 265772 :=
  step (by decide) (by decide) at3702784 inc3735552 (by decide) (by decide)
private theorem inc3768320 : segCount (sieveW 3735552 32768 basePrimes) 0 32768 = 2136 := by decide +kernel
private theorem at3768320 : Nat.count Nat.Prime 3768320 = 267908 :=
  step (by decide) (by decide) at3735552 inc3768320 (by decide) (by decide)
private theorem inc3801088 : segCount (sieveW 3768320 32768 basePrimes) 0 32768 = 2147 := by decide +kernel
private theorem at3801088 : Nat.count Nat.Prime 3801088 = 270055 :=
  step (by decide) (by decide) at3768320 inc3801088 (by decide) (by decide)
private theorem inc3833856 : segCount (sieveW 3801088 32768 basePrimes) 0 32768 = 2189 := by decide +kernel
private theorem at3833856 : Nat.count Nat.Prime 3833856 = 272244 :=
  step (by decide) (by decide) at3801088 inc3833856 (by decide) (by decide)
private theorem inc3866624 : segCount (sieveW 3833856 32768 basePrimes) 0 32768 = 2150 := by decide +kernel
private theorem at3866624 : Nat.count Nat.Prime 3866624 = 274394 :=
  step (by decide) (by decide) at3833856 inc3866624 (by decide) (by decide)
private theorem inc3899392 : segCount (sieveW 3866624 32768 basePrimes) 0 32768 = 2176 := by decide +kernel
private theorem at3899392 : Nat.count Nat.Prime 3899392 = 276570 :=
  step (by decide) (by decide) at3866624 inc3899392 (by decide) (by decide)
private theorem inc3932160 : segCount (sieveW 3899392 32768 basePrimes) 0 32768 = 2167 := by decide +kernel
private theorem at3932160 : Nat.count Nat.Prime 3932160 = 278737 :=
  step (by decide) (by decide) at3899392 inc3932160 (by decide) (by decide)
private theorem inc3964928 : segCount (sieveW 3932160 32768 basePrimes) 0 32768 = 2145 := by decide +kernel
private theorem at3964928 : Nat.count Nat.Prime 3964928 = 280882 :=
  step (by decide) (by decide) at3932160 inc3964928 (by decide) (by decide)
private theorem inc3997696 : segCount (sieveW 3964928 32768 basePrimes) 0 32768 = 2110 := by decide +kernel
private theorem at3997696 : Nat.count Nat.Prime 3997696 = 282992 :=
  step (by decide) (by decide) at3964928 inc3997696 (by decide) (by decide)
private theorem inc4030464 : segCount (sieveW 3997696 32768 basePrimes) 0 32768 = 2170 := by decide +kernel
private theorem at4030464 : Nat.count Nat.Prime 4030464 = 285162 :=
  step (by decide) (by decide) at3997696 inc4030464 (by decide) (by decide)
private theorem inc4063232 : segCount (sieveW 4030464 32768 basePrimes) 0 32768 = 2184 := by decide +kernel
private theorem at4063232 : Nat.count Nat.Prime 4063232 = 287346 :=
  step (by decide) (by decide) at4030464 inc4063232 (by decide) (by decide)
private theorem inc4096000 : segCount (sieveW 4063232 32768 basePrimes) 0 32768 = 2165 := by decide +kernel
private theorem at4096000 : Nat.count Nat.Prime 4096000 = 289511 :=
  step (by decide) (by decide) at4063232 inc4096000 (by decide) (by decide)
private theorem inc4128768 : segCount (sieveW 4096000 32768 basePrimes) 0 32768 = 2129 := by decide +kernel
private theorem at4128768 : Nat.count Nat.Prime 4128768 = 291640 :=
  step (by decide) (by decide) at4096000 inc4128768 (by decide) (by decide)
private theorem inc4161536 : segCount (sieveW 4128768 32768 basePrimes) 0 32768 = 2137 := by decide +kernel
private theorem at4161536 : Nat.count Nat.Prime 4161536 = 293777 :=
  step (by decide) (by decide) at4128768 inc4161536 (by decide) (by decide)
private theorem inc4194304 : segCount (sieveW 4161536 32768 basePrimes) 0 32768 = 2170 := by decide +kernel
private theorem at4194304 : Nat.count Nat.Prime 4194304 = 295947 :=
  step (by decide) (by decide) at4161536 inc4194304 (by decide) (by decide)
private theorem inc4227072 : segCount (sieveW 4194304 32768 basePrimes) 0 32768 = 2154 := by decide +kernel
private theorem at4227072 : Nat.count Nat.Prime 4227072 = 298101 :=
  step (by decide) (by decide) at4194304 inc4227072 (by decide) (by decide)
private theorem inc4259840 : segCount (sieveW 4227072 32768 basePrimes) 0 32768 = 2135 := by decide +kernel
private theorem at4259840 : Nat.count Nat.Prime 4259840 = 300236 :=
  step (by decide) (by decide) at4227072 inc4259840 (by decide) (by decide)
private theorem inc4292608 : segCount (sieveW 4259840 32768 basePrimes) 0 32768 = 2115 := by decide +kernel
private theorem at4292608 : Nat.count Nat.Prime 4292608 = 302351 :=
  step (by decide) (by decide) at4259840 inc4292608 (by decide) (by decide)
private theorem inc4325376 : segCount (sieveW 4292608 32768 basePrimes) 0 32768 = 2122 := by decide +kernel
private theorem at4325376 : Nat.count Nat.Prime 4325376 = 304473 :=
  step (by decide) (by decide) at4292608 inc4325376 (by decide) (by decide)
private theorem inc4358144 : segCount (sieveW 4325376 32768 basePrimes) 0 32768 = 2134 := by decide +kernel
private theorem at4358144 : Nat.count Nat.Prime 4358144 = 306607 :=
  step (by decide) (by decide) at4325376 inc4358144 (by decide) (by decide)
private theorem inc4390912 : segCount (sieveW 4358144 32768 basePrimes) 0 32768 = 2151 := by decide +kernel
private theorem at4390912 : Nat.count Nat.Prime 4390912 = 308758 :=
  step (by decide) (by decide) at4358144 inc4390912 (by decide) (by decide)
private theorem inc4423680 : segCount (sieveW 4390912 32768 basePrimes) 0 32768 = 2144 := by decide +kernel
private theorem at4423680 : Nat.count Nat.Prime 4423680 = 310902 :=
  step (by decide) (by decide) at4390912 inc4423680 (by decide) (by decide)
private theorem inc4456448 : segCount (sieveW 4423680 32768 basePrimes) 0 32768 = 2183 := by decide +kernel
private theorem at4456448 : Nat.count Nat.Prime 4456448 = 313085 :=
  step (by decide) (by decide) at4423680 inc4456448 (by decide) (by decide)
private theorem inc4489216 : segCount (sieveW 4456448 32768 basePrimes) 0 32768 = 2175 := by decide +kernel
private theorem at4489216 : Nat.count Nat.Prime 4489216 = 315260 :=
  step (by decide) (by decide) at4456448 inc4489216 (by decide) (by decide)
private theorem inc4521984 : segCount (sieveW 4489216 32768 basePrimes) 0 32768 = 2108 := by decide +kernel
private theorem at4521984 : Nat.count Nat.Prime 4521984 = 317368 :=
  step (by decide) (by decide) at4489216 inc4521984 (by decide) (by decide)
private theorem inc4554752 : segCount (sieveW 4521984 32768 basePrimes) 0 32768 = 2125 := by decide +kernel
private theorem at4554752 : Nat.count Nat.Prime 4554752 = 319493 :=
  step (by decide) (by decide) at4521984 inc4554752 (by decide) (by decide)
private theorem inc4587520 : segCount (sieveW 4554752 32768 basePrimes) 0 32768 = 2141 := by decide +kernel
private theorem at4587520 : Nat.count Nat.Prime 4587520 = 321634 :=
  step (by decide) (by decide) at4554752 inc4587520 (by decide) (by decide)
private theorem inc4620288 : segCount (sieveW 4587520 32768 basePrimes) 0 32768 = 2143 := by decide +kernel
private theorem at4620288 : Nat.count Nat.Prime 4620288 = 323777 :=
  step (by decide) (by decide) at4587520 inc4620288 (by decide) (by decide)
private theorem inc4653056 : segCount (sieveW 4620288 32768 basePrimes) 0 32768 = 2115 := by decide +kernel
private theorem at4653056 : Nat.count Nat.Prime 4653056 = 325892 :=
  step (by decide) (by decide) at4620288 inc4653056 (by decide) (by decide)
private theorem inc4685824 : segCount (sieveW 4653056 32768 basePrimes) 0 32768 = 2149 := by decide +kernel
private theorem at4685824 : Nat.count Nat.Prime 4685824 = 328041 :=
  step (by decide) (by decide) at4653056 inc4685824 (by decide) (by decide)
private theorem inc4718592 : segCount (sieveW 4685824 32768 basePrimes) 0 32768 = 2136 := by decide +kernel
private theorem at4718592 : Nat.count Nat.Prime 4718592 = 330177 :=
  step (by decide) (by decide) at4685824 inc4718592 (by decide) (by decide)
private theorem inc4751360 : segCount (sieveW 4718592 32768 basePrimes) 0 32768 = 2132 := by decide +kernel
private theorem at4751360 : Nat.count Nat.Prime 4751360 = 332309 :=
  step (by decide) (by decide) at4718592 inc4751360 (by decide) (by decide)
private theorem inc4784128 : segCount (sieveW 4751360 32768 basePrimes) 0 32768 = 2112 := by decide +kernel
private theorem at4784128 : Nat.count Nat.Prime 4784128 = 334421 :=
  step (by decide) (by decide) at4751360 inc4784128 (by decide) (by decide)
private theorem inc4816896 : segCount (sieveW 4784128 32768 basePrimes) 0 32768 = 2115 := by decide +kernel
private theorem at4816896 : Nat.count Nat.Prime 4816896 = 336536 :=
  step (by decide) (by decide) at4784128 inc4816896 (by decide) (by decide)
private theorem inc4849664 : segCount (sieveW 4816896 32768 basePrimes) 0 32768 = 2141 := by decide +kernel
private theorem at4849664 : Nat.count Nat.Prime 4849664 = 338677 :=
  step (by decide) (by decide) at4816896 inc4849664 (by decide) (by decide)
private theorem inc4882432 : segCount (sieveW 4849664 32768 basePrimes) 0 32768 = 2137 := by decide +kernel
private theorem at4882432 : Nat.count Nat.Prime 4882432 = 340814 :=
  step (by decide) (by decide) at4849664 inc4882432 (by decide) (by decide)
private theorem inc4915200 : segCount (sieveW 4882432 32768 basePrimes) 0 32768 = 2164 := by decide +kernel
private theorem at4915200 : Nat.count Nat.Prime 4915200 = 342978 :=
  step (by decide) (by decide) at4882432 inc4915200 (by decide) (by decide)
private theorem inc4947968 : segCount (sieveW 4915200 32768 basePrimes) 0 32768 = 2128 := by decide +kernel
private theorem at4947968 : Nat.count Nat.Prime 4947968 = 345106 :=
  step (by decide) (by decide) at4915200 inc4947968 (by decide) (by decide)
private theorem inc4980736 : segCount (sieveW 4947968 32768 basePrimes) 0 32768 = 2153 := by decide +kernel
private theorem at4980736 : Nat.count Nat.Prime 4980736 = 347259 :=
  step (by decide) (by decide) at4947968 inc4980736 (by decide) (by decide)
private theorem inc5013504 : segCount (sieveW 4980736 32768 basePrimes) 0 32768 = 2114 := by decide +kernel
private theorem at5013504 : Nat.count Nat.Prime 5013504 = 349373 :=
  step (by decide) (by decide) at4980736 inc5013504 (by decide) (by decide)
private theorem inc5046272 : segCount (sieveW 5013504 32768 basePrimes) 0 32768 = 2114 := by decide +kernel
private theorem at5046272 : Nat.count Nat.Prime 5046272 = 351487 :=
  step (by decide) (by decide) at5013504 inc5046272 (by decide) (by decide)
private theorem inc5079040 : segCount (sieveW 5046272 32768 basePrimes) 0 32768 = 2123 := by decide +kernel
private theorem at5079040 : Nat.count Nat.Prime 5079040 = 353610 :=
  step (by decide) (by decide) at5046272 inc5079040 (by decide) (by decide)
private theorem inc5111808 : segCount (sieveW 5079040 32768 basePrimes) 0 32768 = 2110 := by decide +kernel
private theorem at5111808 : Nat.count Nat.Prime 5111808 = 355720 :=
  step (by decide) (by decide) at5079040 inc5111808 (by decide) (by decide)
private theorem inc5144576 : segCount (sieveW 5111808 32768 basePrimes) 0 32768 = 2134 := by decide +kernel
private theorem at5144576 : Nat.count Nat.Prime 5144576 = 357854 :=
  step (by decide) (by decide) at5111808 inc5144576 (by decide) (by decide)
private theorem inc5177344 : segCount (sieveW 5144576 32768 basePrimes) 0 32768 = 2098 := by decide +kernel
private theorem at5177344 : Nat.count Nat.Prime 5177344 = 359952 :=
  step (by decide) (by decide) at5144576 inc5177344 (by decide) (by decide)
private theorem inc5210112 : segCount (sieveW 5177344 32768 basePrimes) 0 32768 = 2123 := by decide +kernel
private theorem at5210112 : Nat.count Nat.Prime 5210112 = 362075 :=
  step (by decide) (by decide) at5177344 inc5210112 (by decide) (by decide)
private theorem inc5242880 : segCount (sieveW 5210112 32768 basePrimes) 0 32768 = 2120 := by decide +kernel
private theorem at5242880 : Nat.count Nat.Prime 5242880 = 364195 :=
  step (by decide) (by decide) at5210112 inc5242880 (by decide) (by decide)
private theorem inc5275648 : segCount (sieveW 5242880 32768 basePrimes) 0 32768 = 2143 := by decide +kernel
private theorem at5275648 : Nat.count Nat.Prime 5275648 = 366338 :=
  step (by decide) (by decide) at5242880 inc5275648 (by decide) (by decide)
private theorem inc5308416 : segCount (sieveW 5275648 32768 basePrimes) 0 32768 = 2118 := by decide +kernel
private theorem at5308416 : Nat.count Nat.Prime 5308416 = 368456 :=
  step (by decide) (by decide) at5275648 inc5308416 (by decide) (by decide)
private theorem inc5341184 : segCount (sieveW 5308416 32768 basePrimes) 0 32768 = 2108 := by decide +kernel
private theorem at5341184 : Nat.count Nat.Prime 5341184 = 370564 :=
  step (by decide) (by decide) at5308416 inc5341184 (by decide) (by decide)
private theorem inc5373952 : segCount (sieveW 5341184 32768 basePrimes) 0 32768 = 2099 := by decide +kernel
private theorem at5373952 : Nat.count Nat.Prime 5373952 = 372663 :=
  step (by decide) (by decide) at5341184 inc5373952 (by decide) (by decide)
private theorem inc5406720 : segCount (sieveW 5373952 32768 basePrimes) 0 32768 = 2115 := by decide +kernel
private theorem at5406720 : Nat.count Nat.Prime 5406720 = 374778 :=
  step (by decide) (by decide) at5373952 inc5406720 (by decide) (by decide)
private theorem inc5439488 : segCount (sieveW 5406720 32768 basePrimes) 0 32768 = 2125 := by decide +kernel
private theorem at5439488 : Nat.count Nat.Prime 5439488 = 376903 :=
  step (by decide) (by decide) at5406720 inc5439488 (by decide) (by decide)
private theorem inc5472256 : segCount (sieveW 5439488 32768 basePrimes) 0 32768 = 2111 := by decide +kernel
private theorem at5472256 : Nat.count Nat.Prime 5472256 = 379014 :=
  step (by decide) (by decide) at5439488 inc5472256 (by decide) (by decide)
private theorem inc5487271 : segCount (sieveW 5472256 32768 basePrimes) 0 15015 = 960 := by decide +kernel
private theorem at5487271 : Nat.count Nat.Prime 5487271 = 379974 :=
  step (by decide) (by decide) at5472256 inc5487271 (by decide) (by decide)

theorem sqrt_a : Nat.primeCounting 3330466 = 238935 := at3330467

theorem sqrt_b : Nat.primeCounting 5487270 = 379974 := at5487271

theorem pi32768 : Nat.primeCounting 32768 = 3512 := by
  change Nat.count Nat.Prime (32768+1) = _
  rw [Nat.count_succ, at32768, if_neg (by norm_num : ¬Nat.Prime 32768), Nat.add_zero]

end
end PrimeResidues.Windows


namespace PrimeResidues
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

def sifted (t b : ℕ) : ℕ :=
  ((Icc 1 t).filter (fun n => ∀ p ∈ Nat.primesLE b, ¬p ∣ n)).card

noncomputable def leaves (x y : ℕ) : ℤ :=
  let ds := (Icc 1 y).filter Squarefree
  let pairs := ds.sigma (fun d => Nat.primesLE (if d=1 then y else d.minFac-1))
  ∑ e ∈ pairs.filter (fun e => ¬e.1*e.2 ≤ y),
    -moebius e.1 * (sifted (x/(e.1*e.2)) (e.2-1) : ℤ)


end PrimeResidues

namespace PrimeResidues
open Finset ArithmeticFunction

def partialSift (ps : List ℕ) (t : ℕ) : ℕ :=
  ps.foldr (fun (p : ℕ) (f : ℕ → ℕ) (u : ℕ) =>
    if u < p then (if u=0 then 0 else 1) else f u - f (u/p)) id t

def preceding (p : ℕ) : List ℕ := ((List.range (p-1+1)).filter (fun q => decide q.Prime)).reverse

theorem partialSift_correct (p t : ℕ) : partialSift (preceding p) t = sifted t (p-1) :=
  legendre_range _ _

noncomputable def leafRow (x y p : ℕ) : ℤ :=
  ∑ d ∈ (Icc 1 y).filter Squarefree,
    if p ∈ Nat.primesLE (if d=1 then y else d.minFac-1) ∧ ¬d*p ≤ y then
      -moebius d * (sifted (x/(d*p)) (p-1) : ℤ) else 0

/-- The contribution of any chosen finite set of sieving primes. -/
noncomputable def remainingLeaves (x y : ℕ) (small : Finset ℕ) : ℤ :=
  let ds := (Icc 1 y).filter Squarefree
  let pairs := ds.sigma (fun d => Nat.primesLE (if d=1 then y else d.minFac-1))
  ∑ e ∈ pairs.filter (fun e => ¬ e.1*e.2 ≤ y ∧ e.2 ∉ small),
    -moebius e.1 * (sifted (x/(e.1*e.2)) (e.2-1) : ℤ)

theorem leaves_rows (x y : ℕ) (small : Finset ℕ) :
    leaves x y = (∑ p ∈ small, leafRow x y p) + remainingLeaves x y small := by
  classical
  let ds := (Icc 1 y).filter Squarefree
  let factors (d : ℕ) := Nat.primesLE (if d=1 then y else d.minFac-1)
  let piece (d p : ℕ) : ℤ := -moebius d * (sifted (x/(d*p)) (p-1) : ℤ)
  have one (d : ℕ) :
      (∑ p ∈ factors d, (if ¬d*p≤y then piece d p else 0)) =
      (∑ p ∈ small, if p ∈ factors d ∧ ¬d*p≤y then piece d p else 0) +
      ∑ p ∈ factors d, if ¬d*p≤y ∧ p ∉ small then piece d p else 0 := by
    have sd : small.filter (fun p => p ∈ factors d ∧ ¬d*p≤y) =
        ((factors d).filter (fun p => ¬d*p≤y)).filter (fun p => p ∈ small) := by
      ext p; simp only [mem_filter]; tauto
    have rd : (factors d).filter (fun p => ¬d*p≤y ∧ p ∉ small) =
        ((factors d).filter (fun p => ¬d*p≤y)).filter (fun p => p ∉ small) := by
      ext p; simp only [mem_filter]; tauto
    simp only [← Finset.sum_filter, sd, rd, Finset.sum_filter_add_sum_filter_not]
  unfold leaves remainingLeaves leafRow
  simp only [Finset.sum_filter, Finset.sum_sigma]
  rw [Finset.sum_comm (s:=small), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : Squarefree d
  · simpa only [if_pos hd] using one d
  · simp only [hd, if_false, sum_const_zero, add_zero]

noncomputable def rowTerm (x p : ℕ) (ps : List ℕ) (d : ℕ) : ℤ :=
  if (if d=1 then 32768 else least d-1) < p ∨ d*p ≤ 32768 then 0
  else -mu 16 d * (partialSift ps (x/(d*p)) : ℤ)

set_option maxRecDepth 6000 in
private theorem rowTree (x p : ℕ) (ps : List ℕ) (pp : p.Prime) (valid : preceding p = ps) :
    treeSum (rowTerm x p ps) 15 1 = leafRow x 32768 p := by
  rw [treeSum_eq, leafRow]
  have hi : Ico 1 (1+2^15) = Icc 1 32768 := by
    ext d; simp only [mem_Ico,mem_Icc]; omega
  rw [hi, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  simp only [rowTerm, least_eq, mu_eq, ← valid, partialSift_correct, Nat.mem_primesLE, pp, and_true]
  by_cases sq : Squarefree d
  · rw [if_pos sq]
    by_cases hi : p ≤ (if d=1 then 32768 else d.minFac-1)
    · by_cases cross : d*p ≤ 32768
      · simp only [cross, not_true_eq_false, and_false, or_true, if_true, if_false]
      · simp only [not_lt.mpr hi, cross, not_false_eq_true, hi, and_self,
          or_self, if_true, if_false]
    · have lt := Nat.lt_of_not_ge hi
      simp only [lt, hi, false_and, true_or, if_true, if_false]
  · rw [if_neg sq, moebius_eq_zero_of_not_squarefree sq]
    split <;> simp

end PrimeResidues

namespace PrimeResidues
open Finset ArithmeticFunction

private theorem treeSum_add (f g : ℕ → ℤ) (k lo : ℕ) :
    treeSum (fun d => f d + g d) k lo = treeSum f k lo + treeSum g k lo := by
  rw [treeSum_eq, sum_add_distrib, ← treeSum_eq, ← treeSum_eq]

def smallPrimes : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23}

noncomputable def smallTerm (x d : ℕ) : ℤ :=
  (rowTerm x 2 [] d) +
  (rowTerm x 3 [2] d) +
  (rowTerm x 5 [3, 2] d) +
  (rowTerm x 7 [5, 3, 2] d) +
  (rowTerm x 11 [7, 5, 3, 2] d) +
  (rowTerm x 13 [11, 7, 5, 3, 2] d) +
  (rowTerm x 17 [13, 11, 7, 5, 3, 2] d) +
  (rowTerm x 19 [17, 13, 11, 7, 5, 3, 2] d) +
  (rowTerm x 23 [19, 17, 13, 11, 7, 5, 3, 2] d)

private theorem smallTree (x : ℕ) : treeSum (smallTerm x) 15 1 =
    ∑ p ∈ smallPrimes, leafRow x 32768 p := by
  have r2 := rowTree x 2 [] (by decide) (by decide +kernel)
  have r3 := rowTree x 3 [2] (by decide) (by decide +kernel)
  have r5 := rowTree x 5 [3, 2] (by decide) (by decide +kernel)
  have r7 := rowTree x 7 [5, 3, 2] (by decide) (by decide +kernel)
  have r11 := rowTree x 11 [7, 5, 3, 2] (by decide) (by decide +kernel)
  have r13 := rowTree x 13 [11, 7, 5, 3, 2] (by decide) (by decide +kernel)
  have r17 := rowTree x 17 [13, 11, 7, 5, 3, 2] (by decide) (by decide +kernel)
  have r19 := rowTree x 19 [17, 13, 11, 7, 5, 3, 2] (by decide) (by decide +kernel)
  have r23 := rowTree x 23 [19, 17, 13, 11, 7, 5, 3, 2] (by decide) (by decide +kernel)
  unfold smallTerm
  simp only [treeSum_add, r2, r3, r5, r7, r11, r13, r17, r19, r23]
  simp [smallPrimes, add_assoc]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
section
private theorem sa9_0 : treeSum (smallTerm 11092009835083) 9 1 = (0 : ℤ) := by decide +kernel
private theorem sa9_1 : treeSum (smallTerm 11092009835083) 9 513 = (0 : ℤ) := by decide +kernel
private theorem sa9_2 : treeSum (smallTerm 11092009835083) 9 1025 = (897659869 : ℤ) := by decide +kernel
private theorem sa9_3 : treeSum (smallTerm 11092009835083) 9 1537 = (4709929534 : ℤ) := by decide +kernel
private theorem sa9_4 : treeSum (smallTerm 11092009835083) 9 2049 = (6334709152 : ℤ) := by decide +kernel
private theorem sa9_5 : treeSum (smallTerm 11092009835083) 9 2561 = (6601127811 : ℤ) := by decide +kernel
private theorem sa9_6 : treeSum (smallTerm 11092009835083) 9 3073 = (6525043669 : ℤ) := by decide +kernel
private theorem sa9_7 : treeSum (smallTerm 11092009835083) 9 3585 = (5276080003 : ℤ) := by decide +kernel
private theorem sa9_8 : treeSum (smallTerm 11092009835083) 9 4097 = (3702032550 : ℤ) := by decide +kernel
private theorem sa9_9 : treeSum (smallTerm 11092009835083) 9 4609 = (5687702860 : ℤ) := by decide +kernel
private theorem sa9_10 : treeSum (smallTerm 11092009835083) 9 5121 = (1845713649 : ℤ) := by decide +kernel
private theorem sa9_11 : treeSum (smallTerm 11092009835083) 9 5633 = (4540887806 : ℤ) := by decide +kernel
private theorem sa9_12 : treeSum (smallTerm 11092009835083) 9 6145 = (2377381825 : ℤ) := by decide +kernel
private theorem sa9_13 : treeSum (smallTerm 11092009835083) 9 6657 = (4262237992 : ℤ) := by decide +kernel
private theorem sa9_14 : treeSum (smallTerm 11092009835083) 9 7169 = (2671050766 : ℤ) := by decide +kernel
private theorem sa9_15 : treeSum (smallTerm 11092009835083) 9 7681 = (1691647477 : ℤ) := by decide +kernel
private theorem sa9_16 : treeSum (smallTerm 11092009835083) 9 8193 = (1750830444 : ℤ) := by decide +kernel
private theorem sa9_17 : treeSum (smallTerm 11092009835083) 9 8705 = (2970456674 : ℤ) := by decide +kernel
private theorem sa9_18 : treeSum (smallTerm 11092009835083) 9 9217 = (2743544975 : ℤ) := by decide +kernel
private theorem sa9_19 : treeSum (smallTerm 11092009835083) 9 9729 = (2132579616 : ℤ) := by decide +kernel
private theorem sa9_20 : treeSum (smallTerm 11092009835083) 9 10241 = (1776944715 : ℤ) := by decide +kernel
private theorem sa9_21 : treeSum (smallTerm 11092009835083) 9 10753 = (-1136923245 : ℤ) := by decide +kernel
private theorem sa9_22 : treeSum (smallTerm 11092009835083) 9 11265 = (-3171538131 : ℤ) := by decide +kernel
private theorem sa9_23 : treeSum (smallTerm 11092009835083) 9 11777 = (4901111090 : ℤ) := by decide +kernel
private theorem sa9_24 : treeSum (smallTerm 11092009835083) 9 12289 = (4392059517 : ℤ) := by decide +kernel
private theorem sa9_25 : treeSum (smallTerm 11092009835083) 9 12801 = (1890648170 : ℤ) := by decide +kernel
private theorem sa9_26 : treeSum (smallTerm 11092009835083) 9 13313 = (668404327 : ℤ) := by decide +kernel
private theorem sa9_27 : treeSum (smallTerm 11092009835083) 9 13825 = (-3125094862 : ℤ) := by decide +kernel
private theorem sa9_28 : treeSum (smallTerm 11092009835083) 9 14337 = (4163956654 : ℤ) := by decide +kernel
private theorem sa9_29 : treeSum (smallTerm 11092009835083) 9 14849 = (3355520887 : ℤ) := by decide +kernel
private theorem sa9_30 : treeSum (smallTerm 11092009835083) 9 15361 = (2080112794 : ℤ) := by decide +kernel
private theorem sa9_31 : treeSum (smallTerm 11092009835083) 9 15873 = (143934314 : ℤ) := by decide +kernel
private theorem sa9_32 : treeSum (smallTerm 11092009835083) 9 16385 = (-7309112704 : ℤ) := by decide +kernel
private theorem sa9_33 : treeSum (smallTerm 11092009835083) 9 16897 = (356618712 : ℤ) := by decide +kernel
private theorem sa9_34 : treeSum (smallTerm 11092009835083) 9 17409 = (-2491815028 : ℤ) := by decide +kernel
private theorem sa9_35 : treeSum (smallTerm 11092009835083) 9 17921 = (12766017820 : ℤ) := by decide +kernel
private theorem sa9_36 : treeSum (smallTerm 11092009835083) 9 18433 = (-14250405318 : ℤ) := by decide +kernel
private theorem sa9_37 : treeSum (smallTerm 11092009835083) 9 18945 = (-3117005327 : ℤ) := by decide +kernel
private theorem sa9_38 : treeSum (smallTerm 11092009835083) 9 19457 = (4357784265 : ℤ) := by decide +kernel
private theorem sa9_39 : treeSum (smallTerm 11092009835083) 9 19969 = (2756251411 : ℤ) := by decide +kernel
private theorem sa9_40 : treeSum (smallTerm 11092009835083) 9 20481 = (-4307140927 : ℤ) := by decide +kernel
private theorem sa9_41 : treeSum (smallTerm 11092009835083) 9 20993 = (2836742869 : ℤ) := by decide +kernel
private theorem sa9_42 : treeSum (smallTerm 11092009835083) 9 21505 = (8728667470 : ℤ) := by decide +kernel
private theorem sa9_43 : treeSum (smallTerm 11092009835083) 9 22017 = (2042300526 : ℤ) := by decide +kernel
private theorem sa9_44 : treeSum (smallTerm 11092009835083) 9 22529 = (3566105460 : ℤ) := by decide +kernel
private theorem sa9_45 : treeSum (smallTerm 11092009835083) 9 23041 = (-5300753754 : ℤ) := by decide +kernel
private theorem sa9_46 : treeSum (smallTerm 11092009835083) 9 23553 = (11534875860 : ℤ) := by decide +kernel
private theorem sa9_47 : treeSum (smallTerm 11092009835083) 9 24065 = (6705599 : ℤ) := by decide +kernel
private theorem sa9_48 : treeSum (smallTerm 11092009835083) 9 24577 = (-8204230034 : ℤ) := by decide +kernel
private theorem sa9_49 : treeSum (smallTerm 11092009835083) 9 25089 = (-298137906 : ℤ) := by decide +kernel
private theorem sa9_50 : treeSum (smallTerm 11092009835083) 9 25601 = (1363270072 : ℤ) := by decide +kernel
private theorem sa9_51 : treeSum (smallTerm 11092009835083) 9 26113 = (-1999550300 : ℤ) := by decide +kernel
private theorem sa9_52 : treeSum (smallTerm 11092009835083) 9 26625 = (5285702377 : ℤ) := by decide +kernel
private theorem sa9_53 : treeSum (smallTerm 11092009835083) 9 27137 = (-9084128958 : ℤ) := by decide +kernel
private theorem sa9_54 : treeSum (smallTerm 11092009835083) 9 27649 = (4991069740 : ℤ) := by decide +kernel
private theorem sa9_55 : treeSum (smallTerm 11092009835083) 9 28161 = (1681888613 : ℤ) := by decide +kernel
private theorem sa9_56 : treeSum (smallTerm 11092009835083) 9 28673 = (-352852138 : ℤ) := by decide +kernel
private theorem sa9_57 : treeSum (smallTerm 11092009835083) 9 29185 = (-3840294195 : ℤ) := by decide +kernel
private theorem sa9_58 : treeSum (smallTerm 11092009835083) 9 29697 = (1580952338 : ℤ) := by decide +kernel
private theorem sa9_59 : treeSum (smallTerm 11092009835083) 9 30209 = (-2389448538 : ℤ) := by decide +kernel
private theorem sa9_60 : treeSum (smallTerm 11092009835083) 9 30721 = (1103422895 : ℤ) := by decide +kernel
private theorem sa9_61 : treeSum (smallTerm 11092009835083) 9 31233 = (-610758041 : ℤ) := by decide +kernel
private theorem sa9_62 : treeSum (smallTerm 11092009835083) 9 31745 = (-1511052165 : ℤ) := by decide +kernel
private theorem sa9_63 : treeSum (smallTerm 11092009835083) 9 32257 = (5246121691 : ℤ) := by decide +kernel
private theorem sa10_0 : treeSum (smallTerm 11092009835083) 10 1 = (0 : ℤ) := join sa9_0 sa9_1
private theorem sa10_1 : treeSum (smallTerm 11092009835083) 10 1025 = (5607589403 : ℤ) := join sa9_2 sa9_3
private theorem sa10_2 : treeSum (smallTerm 11092009835083) 10 2049 = (12935836963 : ℤ) := join sa9_4 sa9_5
private theorem sa10_3 : treeSum (smallTerm 11092009835083) 10 3073 = (11801123672 : ℤ) := join sa9_6 sa9_7
private theorem sa10_4 : treeSum (smallTerm 11092009835083) 10 4097 = (9389735410 : ℤ) := join sa9_8 sa9_9
private theorem sa10_5 : treeSum (smallTerm 11092009835083) 10 5121 = (6386601455 : ℤ) := join sa9_10 sa9_11
private theorem sa10_6 : treeSum (smallTerm 11092009835083) 10 6145 = (6639619817 : ℤ) := join sa9_12 sa9_13
private theorem sa10_7 : treeSum (smallTerm 11092009835083) 10 7169 = (4362698243 : ℤ) := join sa9_14 sa9_15
private theorem sa10_8 : treeSum (smallTerm 11092009835083) 10 8193 = (4721287118 : ℤ) := join sa9_16 sa9_17
private theorem sa10_9 : treeSum (smallTerm 11092009835083) 10 9217 = (4876124591 : ℤ) := join sa9_18 sa9_19
private theorem sa10_10 : treeSum (smallTerm 11092009835083) 10 10241 = (640021470 : ℤ) := join sa9_20 sa9_21
private theorem sa10_11 : treeSum (smallTerm 11092009835083) 10 11265 = (1729572959 : ℤ) := join sa9_22 sa9_23
private theorem sa10_12 : treeSum (smallTerm 11092009835083) 10 12289 = (6282707687 : ℤ) := join sa9_24 sa9_25
private theorem sa10_13 : treeSum (smallTerm 11092009835083) 10 13313 = (-2456690535 : ℤ) := join sa9_26 sa9_27
private theorem sa10_14 : treeSum (smallTerm 11092009835083) 10 14337 = (7519477541 : ℤ) := join sa9_28 sa9_29
private theorem sa10_15 : treeSum (smallTerm 11092009835083) 10 15361 = (2224047108 : ℤ) := join sa9_30 sa9_31
private theorem sa10_16 : treeSum (smallTerm 11092009835083) 10 16385 = (-6952493992 : ℤ) := join sa9_32 sa9_33
private theorem sa10_17 : treeSum (smallTerm 11092009835083) 10 17409 = (10274202792 : ℤ) := join sa9_34 sa9_35
private theorem sa10_18 : treeSum (smallTerm 11092009835083) 10 18433 = (-17367410645 : ℤ) := join sa9_36 sa9_37
private theorem sa10_19 : treeSum (smallTerm 11092009835083) 10 19457 = (7114035676 : ℤ) := join sa9_38 sa9_39
private theorem sa10_20 : treeSum (smallTerm 11092009835083) 10 20481 = (-1470398058 : ℤ) := join sa9_40 sa9_41
private theorem sa10_21 : treeSum (smallTerm 11092009835083) 10 21505 = (10770967996 : ℤ) := join sa9_42 sa9_43
private theorem sa10_22 : treeSum (smallTerm 11092009835083) 10 22529 = (-1734648294 : ℤ) := join sa9_44 sa9_45
private theorem sa10_23 : treeSum (smallTerm 11092009835083) 10 23553 = (11541581459 : ℤ) := join sa9_46 sa9_47
private theorem sa10_24 : treeSum (smallTerm 11092009835083) 10 24577 = (-8502367940 : ℤ) := join sa9_48 sa9_49
private theorem sa10_25 : treeSum (smallTerm 11092009835083) 10 25601 = (-636280228 : ℤ) := join sa9_50 sa9_51
private theorem sa10_26 : treeSum (smallTerm 11092009835083) 10 26625 = (-3798426581 : ℤ) := join sa9_52 sa9_53
private theorem sa10_27 : treeSum (smallTerm 11092009835083) 10 27649 = (6672958353 : ℤ) := join sa9_54 sa9_55
private theorem sa10_28 : treeSum (smallTerm 11092009835083) 10 28673 = (-4193146333 : ℤ) := join sa9_56 sa9_57
private theorem sa10_29 : treeSum (smallTerm 11092009835083) 10 29697 = (-808496200 : ℤ) := join sa9_58 sa9_59
private theorem sa10_30 : treeSum (smallTerm 11092009835083) 10 30721 = (492664854 : ℤ) := join sa9_60 sa9_61
private theorem sa10_31 : treeSum (smallTerm 11092009835083) 10 31745 = (3735069526 : ℤ) := join sa9_62 sa9_63
private theorem sa11_0 : treeSum (smallTerm 11092009835083) 11 1 = (5607589403 : ℤ) := join sa10_0 sa10_1
private theorem sa11_1 : treeSum (smallTerm 11092009835083) 11 2049 = (24736960635 : ℤ) := join sa10_2 sa10_3
private theorem sa11_2 : treeSum (smallTerm 11092009835083) 11 4097 = (15776336865 : ℤ) := join sa10_4 sa10_5
private theorem sa11_3 : treeSum (smallTerm 11092009835083) 11 6145 = (11002318060 : ℤ) := join sa10_6 sa10_7
private theorem sa11_4 : treeSum (smallTerm 11092009835083) 11 8193 = (9597411709 : ℤ) := join sa10_8 sa10_9
private theorem sa11_5 : treeSum (smallTerm 11092009835083) 11 10241 = (2369594429 : ℤ) := join sa10_10 sa10_11
private theorem sa11_6 : treeSum (smallTerm 11092009835083) 11 12289 = (3826017152 : ℤ) := join sa10_12 sa10_13
private theorem sa11_7 : treeSum (smallTerm 11092009835083) 11 14337 = (9743524649 : ℤ) := join sa10_14 sa10_15
private theorem sa11_8 : treeSum (smallTerm 11092009835083) 11 16385 = (3321708800 : ℤ) := join sa10_16 sa10_17
private theorem sa11_9 : treeSum (smallTerm 11092009835083) 11 18433 = (-10253374969 : ℤ) := join sa10_18 sa10_19
private theorem sa11_10 : treeSum (smallTerm 11092009835083) 11 20481 = (9300569938 : ℤ) := join sa10_20 sa10_21
private theorem sa11_11 : treeSum (smallTerm 11092009835083) 11 22529 = (9806933165 : ℤ) := join sa10_22 sa10_23
private theorem sa11_12 : treeSum (smallTerm 11092009835083) 11 24577 = (-9138648168 : ℤ) := join sa10_24 sa10_25
private theorem sa11_13 : treeSum (smallTerm 11092009835083) 11 26625 = (2874531772 : ℤ) := join sa10_26 sa10_27
private theorem sa11_14 : treeSum (smallTerm 11092009835083) 11 28673 = (-5001642533 : ℤ) := join sa10_28 sa10_29
private theorem sa11_15 : treeSum (smallTerm 11092009835083) 11 30721 = (4227734380 : ℤ) := join sa10_30 sa10_31
private theorem sa12_0 : treeSum (smallTerm 11092009835083) 12 1 = (30344550038 : ℤ) := join sa11_0 sa11_1
private theorem sa12_1 : treeSum (smallTerm 11092009835083) 12 4097 = (26778654925 : ℤ) := join sa11_2 sa11_3
private theorem sa12_2 : treeSum (smallTerm 11092009835083) 12 8193 = (11967006138 : ℤ) := join sa11_4 sa11_5
private theorem sa12_3 : treeSum (smallTerm 11092009835083) 12 12289 = (13569541801 : ℤ) := join sa11_6 sa11_7
private theorem sa12_4 : treeSum (smallTerm 11092009835083) 12 16385 = (-6931666169 : ℤ) := join sa11_8 sa11_9
private theorem sa12_5 : treeSum (smallTerm 11092009835083) 12 20481 = (19107503103 : ℤ) := join sa11_10 sa11_11
private theorem sa12_6 : treeSum (smallTerm 11092009835083) 12 24577 = (-6264116396 : ℤ) := join sa11_12 sa11_13
private theorem sa12_7 : treeSum (smallTerm 11092009835083) 12 28673 = (-773908153 : ℤ) := join sa11_14 sa11_15
private theorem sa13_0 : treeSum (smallTerm 11092009835083) 13 1 = (57123204963 : ℤ) := join sa12_0 sa12_1
private theorem sa13_1 : treeSum (smallTerm 11092009835083) 13 8193 = (25536547939 : ℤ) := join sa12_2 sa12_3
private theorem sa13_2 : treeSum (smallTerm 11092009835083) 13 16385 = (12175836934 : ℤ) := join sa12_4 sa12_5
private theorem sa13_3 : treeSum (smallTerm 11092009835083) 13 24577 = (-7038024549 : ℤ) := join sa12_6 sa12_7
private theorem sa14_0 : treeSum (smallTerm 11092009835083) 14 1 = (82659752902 : ℤ) := join sa13_0 sa13_1
private theorem sa14_1 : treeSum (smallTerm 11092009835083) 14 16385 = (5137812385 : ℤ) := join sa13_2 sa13_3
private theorem sa15_0 : treeSum (smallTerm 11092009835083) 15 1 = (87797565287 : ℤ) := join sa14_0 sa14_1

theorem smallLeaves_a : (∑ p ∈ smallPrimes, leafRow 11092009835083 32768 p) = 87797565287 :=
  (smallTree _).symm.trans sa15_0

private theorem sb9_0 : treeSum (smallTerm 30110134441897) 9 1 = (0 : ℤ) := by decide +kernel
private theorem sb9_1 : treeSum (smallTerm 30110134441897) 9 513 = (0 : ℤ) := by decide +kernel
private theorem sb9_2 : treeSum (smallTerm 30110134441897) 9 1025 = (2436768366 : ℤ) := by decide +kernel
private theorem sb9_3 : treeSum (smallTerm 30110134441897) 9 1537 = (12785474684 : ℤ) := by decide +kernel
private theorem sb9_4 : treeSum (smallTerm 30110134441897) 9 2049 = (17196066792 : ℤ) := by decide +kernel
private theorem sb9_5 : treeSum (smallTerm 30110134441897) 9 2561 = (17919281381 : ℤ) := by decide +kernel
private theorem sb9_6 : treeSum (smallTerm 30110134441897) 9 3073 = (17712745057 : ℤ) := by decide +kernel
private theorem sb9_7 : treeSum (smallTerm 30110134441897) 9 3585 = (14322334826 : ℤ) := by decide +kernel
private theorem sb9_8 : treeSum (smallTerm 30110134441897) 9 4097 = (10049459043 : ℤ) := by decide +kernel
private theorem sb9_9 : treeSum (smallTerm 30110134441897) 9 4609 = (15439717376 : ℤ) := by decide +kernel
private theorem sb9_10 : treeSum (smallTerm 30110134441897) 9 5121 = (5010334976 : ℤ) := by decide +kernel
private theorem sb9_11 : treeSum (smallTerm 30110134441897) 9 5633 = (12326597836 : ℤ) := by decide +kernel
private theorem sb9_12 : treeSum (smallTerm 30110134441897) 9 6145 = (6453590215 : ℤ) := by decide +kernel
private theorem sb9_13 : treeSum (smallTerm 30110134441897) 9 6657 = (11570180774 : ℤ) := by decide +kernel
private theorem sb9_14 : treeSum (smallTerm 30110134441897) 9 7169 = (7250777623 : ℤ) := by decide +kernel
private theorem sb9_15 : treeSum (smallTerm 30110134441897) 9 7681 = (4592110363 : ℤ) := by decide +kernel
private theorem sb9_16 : treeSum (smallTerm 30110134441897) 9 8193 = (4752767250 : ℤ) := by decide +kernel
private theorem sb9_17 : treeSum (smallTerm 30110134441897) 9 8705 = (8063538600 : ℤ) := by decide +kernel
private theorem sb9_18 : treeSum (smallTerm 30110134441897) 9 9217 = (7447568851 : ℤ) := by decide +kernel
private theorem sb9_19 : treeSum (smallTerm 30110134441897) 9 9729 = (5789055244 : ℤ) := by decide +kernel
private theorem sb9_20 : treeSum (smallTerm 30110134441897) 9 10241 = (4823656443 : ℤ) := by decide +kernel
private theorem sb9_21 : treeSum (smallTerm 30110134441897) 9 10753 = (-3086267669 : ℤ) := by decide +kernel
private theorem sb9_22 : treeSum (smallTerm 30110134441897) 9 11265 = (-8609390218 : ℤ) := by decide +kernel
private theorem sb9_23 : treeSum (smallTerm 30110134441897) 9 11777 = (13304452049 : ℤ) := by decide +kernel
private theorem sb9_24 : treeSum (smallTerm 30110134441897) 9 12289 = (11922591553 : ℤ) := by decide +kernel
private theorem sb9_25 : treeSum (smallTerm 30110134441897) 9 12801 = (5132313514 : ℤ) := by decide +kernel
private theorem sb9_26 : treeSum (smallTerm 30110134441897) 9 13313 = (1814436184 : ℤ) := by decide +kernel
private theorem sb9_27 : treeSum (smallTerm 30110134441897) 9 13825 = (-8483316124 : ℤ) := by decide +kernel
private theorem sb9_28 : treeSum (smallTerm 30110134441897) 9 14337 = (11303388409 : ℤ) := by decide +kernel
private theorem sb9_29 : treeSum (smallTerm 30110134441897) 9 14849 = (9108825671 : ℤ) := by decide +kernel
private theorem sb9_30 : treeSum (smallTerm 30110134441897) 9 15361 = (5646629814 : ℤ) := by decide +kernel
private theorem sb9_31 : treeSum (smallTerm 30110134441897) 9 15873 = (390720927 : ℤ) := by decide +kernel
private theorem sb9_32 : treeSum (smallTerm 30110134441897) 9 16385 = (-19841162292 : ℤ) := by decide +kernel
private theorem sb9_33 : treeSum (smallTerm 30110134441897) 9 16897 = (968069555 : ℤ) := by decide +kernel
private theorem sb9_34 : treeSum (smallTerm 30110134441897) 9 17409 = (-6764228229 : ℤ) := by decide +kernel
private theorem sb9_35 : treeSum (smallTerm 30110134441897) 9 17921 = (34654361005 : ℤ) := by decide +kernel
private theorem sb9_36 : treeSum (smallTerm 30110134441897) 9 18433 = (-38683847750 : ℤ) := by decide +kernel
private theorem sb9_37 : treeSum (smallTerm 30110134441897) 9 18945 = (-8461356250 : ℤ) := by decide +kernel
private theorem sb9_38 : treeSum (smallTerm 30110134441897) 9 19457 = (11829548610 : ℤ) := by decide +kernel
private theorem sb9_39 : treeSum (smallTerm 30110134441897) 9 19969 = (7482061697 : ℤ) := by decide +kernel
private theorem sb9_40 : treeSum (smallTerm 30110134441897) 9 20481 = (-11692073356 : ℤ) := by decide +kernel
private theorem sb9_41 : treeSum (smallTerm 30110134441897) 9 20993 = (7700562013 : ℤ) := by decide +kernel
private theorem sb9_42 : treeSum (smallTerm 30110134441897) 9 21505 = (23694655492 : ℤ) := by decide +kernel
private theorem sb9_43 : treeSum (smallTerm 30110134441897) 9 22017 = (5543985645 : ℤ) := by decide +kernel
private theorem sb9_44 : treeSum (smallTerm 30110134441897) 9 22529 = (9680474172 : ℤ) := by decide +kernel
private theorem sb9_45 : treeSum (smallTerm 30110134441897) 9 23041 = (-14389313603 : ℤ) := by decide +kernel
private theorem sb9_46 : treeSum (smallTerm 30110134441897) 9 23553 = (31312329216 : ℤ) := by decide +kernel
private theorem sb9_47 : treeSum (smallTerm 30110134441897) 9 24065 = (18202851 : ℤ) := by decide +kernel
private theorem sb9_48 : treeSum (smallTerm 30110134441897) 9 24577 = (-22271028797 : ℤ) := by decide +kernel
private theorem sb9_49 : treeSum (smallTerm 30110134441897) 9 25089 = (-809318879 : ℤ) := by decide +kernel
private theorem sb9_50 : treeSum (smallTerm 30110134441897) 9 25601 = (3700703926 : ℤ) := by decide +kernel
private theorem sb9_51 : treeSum (smallTerm 30110134441897) 9 26113 = (-5427936727 : ℤ) := by decide +kernel
private theorem sb9_52 : treeSum (smallTerm 30110134441897) 9 26625 = (14348455413 : ℤ) := by decide +kernel
private theorem sb9_53 : treeSum (smallTerm 30110134441897) 9 27137 = (-24659583551 : ℤ) := by decide +kernel
private theorem sb9_54 : treeSum (smallTerm 30110134441897) 9 27649 = (13548652036 : ℤ) := by decide +kernel
private theorem sb9_55 : treeSum (smallTerm 30110134441897) 9 28161 = (4565619273 : ℤ) := by decide +kernel
private theorem sb9_56 : treeSum (smallTerm 30110134441897) 9 28673 = (-957845013 : ℤ) := by decide +kernel
private theorem sb9_57 : treeSum (smallTerm 30110134441897) 9 29185 = (-10424781178 : ℤ) := by decide +kernel
private theorem sb9_58 : treeSum (smallTerm 30110134441897) 9 29697 = (4291619809 : ℤ) := by decide +kernel
private theorem sb9_59 : treeSum (smallTerm 30110134441897) 9 30209 = (-6486346319 : ℤ) := by decide +kernel
private theorem sb9_60 : treeSum (smallTerm 30110134441897) 9 30721 = (2995328372 : ℤ) := by decide +kernel
private theorem sb9_61 : treeSum (smallTerm 30110134441897) 9 31233 = (-1657950803 : ℤ) := by decide +kernel
private theorem sb9_62 : treeSum (smallTerm 30110134441897) 9 31745 = (-4101870243 : ℤ) := by decide +kernel
private theorem sb9_63 : treeSum (smallTerm 30110134441897) 9 32257 = (14241010566 : ℤ) := by decide +kernel
private theorem sb10_0 : treeSum (smallTerm 30110134441897) 10 1 = (0 : ℤ) := join sb9_0 sb9_1
private theorem sb10_1 : treeSum (smallTerm 30110134441897) 10 1025 = (15222243050 : ℤ) := join sb9_2 sb9_3
private theorem sb10_2 : treeSum (smallTerm 30110134441897) 10 2049 = (35115348173 : ℤ) := join sb9_4 sb9_5
private theorem sb10_3 : treeSum (smallTerm 30110134441897) 10 3073 = (32035079883 : ℤ) := join sb9_6 sb9_7
private theorem sb10_4 : treeSum (smallTerm 30110134441897) 10 4097 = (25489176419 : ℤ) := join sb9_8 sb9_9
private theorem sb10_5 : treeSum (smallTerm 30110134441897) 10 5121 = (17336932812 : ℤ) := join sb9_10 sb9_11
private theorem sb10_6 : treeSum (smallTerm 30110134441897) 10 6145 = (18023770989 : ℤ) := join sb9_12 sb9_13
private theorem sb10_7 : treeSum (smallTerm 30110134441897) 10 7169 = (11842887986 : ℤ) := join sb9_14 sb9_15
private theorem sb10_8 : treeSum (smallTerm 30110134441897) 10 8193 = (12816305850 : ℤ) := join sb9_16 sb9_17
private theorem sb10_9 : treeSum (smallTerm 30110134441897) 10 9217 = (13236624095 : ℤ) := join sb9_18 sb9_19
private theorem sb10_10 : treeSum (smallTerm 30110134441897) 10 10241 = (1737388774 : ℤ) := join sb9_20 sb9_21
private theorem sb10_11 : treeSum (smallTerm 30110134441897) 10 11265 = (4695061831 : ℤ) := join sb9_22 sb9_23
private theorem sb10_12 : treeSum (smallTerm 30110134441897) 10 12289 = (17054905067 : ℤ) := join sb9_24 sb9_25
private theorem sb10_13 : treeSum (smallTerm 30110134441897) 10 13313 = (-6668879940 : ℤ) := join sb9_26 sb9_27
private theorem sb10_14 : treeSum (smallTerm 30110134441897) 10 14337 = (20412214080 : ℤ) := join sb9_28 sb9_29
private theorem sb10_15 : treeSum (smallTerm 30110134441897) 10 15361 = (6037350741 : ℤ) := join sb9_30 sb9_31
private theorem sb10_16 : treeSum (smallTerm 30110134441897) 10 16385 = (-18873092737 : ℤ) := join sb9_32 sb9_33
private theorem sb10_17 : treeSum (smallTerm 30110134441897) 10 17409 = (27890132776 : ℤ) := join sb9_34 sb9_35
private theorem sb10_18 : treeSum (smallTerm 30110134441897) 10 18433 = (-47145204000 : ℤ) := join sb9_36 sb9_37
private theorem sb10_19 : treeSum (smallTerm 30110134441897) 10 19457 = (19311610307 : ℤ) := join sb9_38 sb9_39
private theorem sb10_20 : treeSum (smallTerm 30110134441897) 10 20481 = (-3991511343 : ℤ) := join sb9_40 sb9_41
private theorem sb10_21 : treeSum (smallTerm 30110134441897) 10 21505 = (29238641137 : ℤ) := join sb9_42 sb9_43
private theorem sb10_22 : treeSum (smallTerm 30110134441897) 10 22529 = (-4708839431 : ℤ) := join sb9_44 sb9_45
private theorem sb10_23 : treeSum (smallTerm 30110134441897) 10 23553 = (31330532067 : ℤ) := join sb9_46 sb9_47
private theorem sb10_24 : treeSum (smallTerm 30110134441897) 10 24577 = (-23080347676 : ℤ) := join sb9_48 sb9_49
private theorem sb10_25 : treeSum (smallTerm 30110134441897) 10 25601 = (-1727232801 : ℤ) := join sb9_50 sb9_51
private theorem sb10_26 : treeSum (smallTerm 30110134441897) 10 26625 = (-10311128138 : ℤ) := join sb9_52 sb9_53
private theorem sb10_27 : treeSum (smallTerm 30110134441897) 10 27649 = (18114271309 : ℤ) := join sb9_54 sb9_55
private theorem sb10_28 : treeSum (smallTerm 30110134441897) 10 28673 = (-11382626191 : ℤ) := join sb9_56 sb9_57
private theorem sb10_29 : treeSum (smallTerm 30110134441897) 10 29697 = (-2194726510 : ℤ) := join sb9_58 sb9_59
private theorem sb10_30 : treeSum (smallTerm 30110134441897) 10 30721 = (1337377569 : ℤ) := join sb9_60 sb9_61
private theorem sb10_31 : treeSum (smallTerm 30110134441897) 10 31745 = (10139140323 : ℤ) := join sb9_62 sb9_63
private theorem sb11_0 : treeSum (smallTerm 30110134441897) 11 1 = (15222243050 : ℤ) := join sb10_0 sb10_1
private theorem sb11_1 : treeSum (smallTerm 30110134441897) 11 2049 = (67150428056 : ℤ) := join sb10_2 sb10_3
private theorem sb11_2 : treeSum (smallTerm 30110134441897) 11 4097 = (42826109231 : ℤ) := join sb10_4 sb10_5
private theorem sb11_3 : treeSum (smallTerm 30110134441897) 11 6145 = (29866658975 : ℤ) := join sb10_6 sb10_7
private theorem sb11_4 : treeSum (smallTerm 30110134441897) 11 8193 = (26052929945 : ℤ) := join sb10_8 sb10_9
private theorem sb11_5 : treeSum (smallTerm 30110134441897) 11 10241 = (6432450605 : ℤ) := join sb10_10 sb10_11
private theorem sb11_6 : treeSum (smallTerm 30110134441897) 11 12289 = (10386025127 : ℤ) := join sb10_12 sb10_13
private theorem sb11_7 : treeSum (smallTerm 30110134441897) 11 14337 = (26449564821 : ℤ) := join sb10_14 sb10_15
private theorem sb11_8 : treeSum (smallTerm 30110134441897) 11 16385 = (9017040039 : ℤ) := join sb10_16 sb10_17
private theorem sb11_9 : treeSum (smallTerm 30110134441897) 11 18433 = (-27833593693 : ℤ) := join sb10_18 sb10_19
private theorem sb11_10 : treeSum (smallTerm 30110134441897) 11 20481 = (25247129794 : ℤ) := join sb10_20 sb10_21
private theorem sb11_11 : treeSum (smallTerm 30110134441897) 11 22529 = (26621692636 : ℤ) := join sb10_22 sb10_23
private theorem sb11_12 : treeSum (smallTerm 30110134441897) 11 24577 = (-24807580477 : ℤ) := join sb10_24 sb10_25
private theorem sb11_13 : treeSum (smallTerm 30110134441897) 11 26625 = (7803143171 : ℤ) := join sb10_26 sb10_27
private theorem sb11_14 : treeSum (smallTerm 30110134441897) 11 28673 = (-13577352701 : ℤ) := join sb10_28 sb10_29
private theorem sb11_15 : treeSum (smallTerm 30110134441897) 11 30721 = (11476517892 : ℤ) := join sb10_30 sb10_31
private theorem sb12_0 : treeSum (smallTerm 30110134441897) 12 1 = (82372671106 : ℤ) := join sb11_0 sb11_1
private theorem sb12_1 : treeSum (smallTerm 30110134441897) 12 4097 = (72692768206 : ℤ) := join sb11_2 sb11_3
private theorem sb12_2 : treeSum (smallTerm 30110134441897) 12 8193 = (32485380550 : ℤ) := join sb11_4 sb11_5
private theorem sb12_3 : treeSum (smallTerm 30110134441897) 12 12289 = (36835589948 : ℤ) := join sb11_6 sb11_7
private theorem sb12_4 : treeSum (smallTerm 30110134441897) 12 16385 = (-18816553654 : ℤ) := join sb11_8 sb11_9
private theorem sb12_5 : treeSum (smallTerm 30110134441897) 12 20481 = (51868822430 : ℤ) := join sb11_10 sb11_11
private theorem sb12_6 : treeSum (smallTerm 30110134441897) 12 24577 = (-17004437306 : ℤ) := join sb11_12 sb11_13
private theorem sb12_7 : treeSum (smallTerm 30110134441897) 12 28673 = (-2100834809 : ℤ) := join sb11_14 sb11_15
private theorem sb13_0 : treeSum (smallTerm 30110134441897) 13 1 = (155065439312 : ℤ) := join sb12_0 sb12_1
private theorem sb13_1 : treeSum (smallTerm 30110134441897) 13 8193 = (69320970498 : ℤ) := join sb12_2 sb12_3
private theorem sb13_2 : treeSum (smallTerm 30110134441897) 13 16385 = (33052268776 : ℤ) := join sb12_4 sb12_5
private theorem sb13_3 : treeSum (smallTerm 30110134441897) 13 24577 = (-19105272115 : ℤ) := join sb12_6 sb12_7
private theorem sb14_0 : treeSum (smallTerm 30110134441897) 14 1 = (224386409810 : ℤ) := join sb13_0 sb13_1
private theorem sb14_1 : treeSum (smallTerm 30110134441897) 14 16385 = (13946996661 : ℤ) := join sb13_2 sb13_3
private theorem sb15_0 : treeSum (smallTerm 30110134441897) 15 1 = (238333406471 : ℤ) := join sb14_0 sb14_1

theorem smallLeaves_b : (∑ p ∈ smallPrimes, leafRow 30110134441897 32768 p) = 238333406471 :=
  (smallTree _).symm.trans sb15_0

end
end PrimeResidues

namespace PrimeResidues
open Finset ArithmeticFunction

noncomputable def lowLeaves (x y : ℕ) (small : Finset ℕ) : ℤ :=
  let ds := (Icc 1 y).filter Squarefree
  let es := ds.sigma (fun d => Nat.primesLE (if d=1 then y else d.minFac-1))
  let cut := es.filter (fun e => ¬ e.1*e.2 ≤ y)
  ∑ e ∈ cut.filter (fun e => e.2 ∈ small),
    -moebius e.1 * (sifted (x/(e.1*e.2)) (e.2-1) : ℤ)

theorem low_eq_rows (x y : ℕ) (small : Finset ℕ) :
    lowLeaves x y small = ∑ p ∈ small, leafRow x y p := by
  have cut := leaves_rows x y small
  let ds := (Icc 1 y).filter Squarefree
  let es := ds.sigma (fun d => Nat.primesLE (if d=1 then y else d.minFac-1))
  let crossed := es.filter (fun e => ¬ e.1*e.2 ≤ y)
  let w (e : Sigma (fun _ : ℕ => ℕ)) : ℤ :=
    -moebius e.1 * (sifted (x/(e.1*e.2)) (e.2-1) : ℤ)
  have part := Finset.sum_filter_add_sum_filter_not crossed (fun e => e.2 ∈ small) w
  have h : lowLeaves x y small + remainingLeaves x y small = leaves x y := by
    simpa only [lowLeaves,remainingLeaves,leaves,crossed,es,ds,w,Finset.filter_filter] using part
  omega

end PrimeResidues

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H4_R2_H2_R1.H1 := by
  refine ⟨?_,?_, PrimeResidues.Windows.pi32768, PrimeResidues.Windows.sqrt_a, PrimeResidues.Windows.sqrt_b⟩
  · change PrimeResidues.ordinary 11092009835083 32768 + PrimeResidues.lowLeaves 11092009835083 32768
        PrimeResidues.smallPrimes = 98015844350
    exact (congrArg₂ (·+·) PrimeResidues.ordinary_a
      ((PrimeResidues.low_eq_rows _ _ _).trans PrimeResidues.smallLeaves_a)).trans (by decide)
  · change PrimeResidues.ordinary 30110134441897 32768 + PrimeResidues.lowLeaves 30110134441897 32768
        PrimeResidues.smallPrimes = 266071730008
    exact (congrArg₂ (·+·) PrimeResidues.ordinary_b
      ((PrimeResidues.low_eq_rows _ _ _).trans PrimeResidues.smallLeaves_b)).trans (by decide)
