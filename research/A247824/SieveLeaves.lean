import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R2_H2_R1
import Mathlib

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
