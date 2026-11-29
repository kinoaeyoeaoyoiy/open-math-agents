import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R2_H2_R1
import Mathlib.Algebra.BigOperators.Intervals

/-! The remaining A247824 sieve sum splits into prime-rank terms, prefixes in a
65,536-integer block, and the preceding complete blocks. The weighted block
identity follows @Medrov's A247824 decomposition. -/
namespace OMA.R_OeisA247824_conjecture_2_R2_H4_R2_H2_R1_H3_R1
open Finset ArithmeticFunction

/-- Contributions below the square of the sieving prime. -/
def H1 : Prop :=
  let x := 30110134441897
  let y := 32768
  let E := ((Icc 1 y).filter Squarefree).sigma (fun d => Nat.primesLE (if d=1 then y else d.minFac-1))
  let cut := E.filter (fun e => ¬ e.1*e.2 ≤ y)
  let R := cut.filter (fun e => 23<e.2)
  let good := fun p n : ℕ => ((List.range (p-1+1)).filter (fun q : ℕ => decide q.Prime)).reverse.all (fun q => decide (¬q ∣ n))
  ∑ e ∈ R.filter (fun e => x/(e.1*e.2)<e.2^2), -moebius e.1 *
    (((Icc 1 (x/(e.1*e.2))).filter (fun n => good e.2 n)).card : ℤ) = 137467490118

/-- Within-block contributions of the larger sieving primes. -/
def H2 : Prop :=
  let x := 30110134441897
  let y := 32768
  let E := ((Icc 1 y).filter Squarefree).sigma (fun d => Nat.primesLE (if d=1 then y else d.minFac-1))
  let leaves := (E.filter (fun e => ¬ e.1*e.2 ≤ y)).filter (fun e => e.2^2 ≤ x/(e.1*e.2))
  let S := leaves.filter (fun e => 23<e.2)
  let t := fun e : Sigma (fun _ : ℕ => ℕ) => x/(e.1*e.2)
  let good := fun p n : ℕ => ((List.range (p-1+1)).filter (fun q : ℕ => decide q.Prime)).reverse.all (fun q => decide (¬q ∣ n))
  let count := fun p lo n : ℕ => ((range n).filter (fun i => 0<lo+i ∧ good p (lo+i))).card
  ∑ e ∈ S, -moebius e.1 * (count e.2 ((t e/65536)*65536) (t e%65536+1) : ℤ) = 2008941839

/-- Complete-block contributions of the larger sieving primes. -/
def H3 : Prop :=
  let x := 30110134441897
  let y := 32768
  let E := ((Icc 1 y).filter Squarefree).sigma (fun d => Nat.primesLE (if d=1 then y else d.minFac-1))
  let leaves := (E.filter (fun e => ¬ e.1*e.2 ≤ y)).filter (fun e => e.2^2 ≤ x/(e.1*e.2))
  let S := leaves.filter (fun e => 23<e.2)
  let t := fun e : Sigma (fun _ : ℕ => ℕ) => x/(e.1*e.2)
  let good := fun p n : ℕ => ((List.range (p-1+1)).filter (fun q : ℕ => decide q.Prime)).reverse.all (fun q => decide (¬q ∣ n))
  let count := fun p lo n : ℕ => ((range n).filter (fun i => 0<lo+i ∧ good p (lo+i))).card
  ∑ b ∈ range 14020, ∑ p ∈ S.image (fun e => e.2),
    (count p (b*65536) 65536 : ℤ) *
      (∑ e ∈ S.filter (fun e => e.2=p ∧ b<(t e)/65536), -moebius e.1) = 1232403130729

section

private theorem cutoff_interval (P : ℕ → Prop) [DecidablePred P] (t w : ℕ) :
    ((range (t+1)).filter P).card =
      (∑ a ∈ range (t/w), ((range w).filter (fun i => P (a*w+i))).card) +
        ((range (t%w+1)).filter (fun i => P ((t/w)*w+i))).card := by
  let count (lo n : ℕ) := ((range n).filter (fun i => P (lo+i))).card
  have add (lo u v : ℕ) : count lo (u+v) = count lo u + count (lo+u) v := by
    have e := sum_range_add (fun i => if P (lo+i) then (1:ℕ) else 0) u v
    simpa only [Nat.add_assoc,sum_boole,Nat.cast_id,count] using e
  have full (k : ℕ) : count 0 (k*w) = ∑ a ∈ range k, count (a*w) w := by
    induction k with
    | zero => simp [count]
    | succ k ih => rw [Nat.succ_mul,add,ih,Nat.zero_add,sum_range_succ]
  have cover : (t/w)*w+(t%w+1) = t+1 := by
    rw [Nat.mul_comm,← Nat.add_assoc,Nat.div_add_mod]
  have e := add 0 ((t/w)*w) (t%w+1)
  rw [cover,full,Nat.zero_add] at e
  simpa only [count,Nat.zero_add] using e

private theorem prefix_positive (P : ℕ → Bool) (t : ℕ) :
    ((Icc 1 t).filter (fun n => P n)).card = ((range (t+1)).filter (fun n => 0<n ∧ P n)).card := by
  congr 1
  ext n
  simp only [mem_filter,mem_Icc,mem_range,Nat.lt_succ_iff]
  tauto

private theorem weighted_prior_blocks {E : Type*} [DecidableEq E] (queries : Finset E)
    (widthCount : ℕ) (stage block : E → ℕ) (weight : E → ℤ) (size : ℕ → ℕ → ℤ)
    (inside : ∀ e ∈ queries, block e ≤ widthCount) :
    ∑ e ∈ queries, weight e * (∑ a ∈ range (block e), size (stage e) a) =
      ∑ a ∈ range widthCount, ∑ p ∈ queries.image stage, size p a *
        (∑ e ∈ queries.filter (fun e => stage e=p ∧ a<block e), weight e) := by
  classical
  have inner (e : E) (he : e ∈ queries) :
      weight e * (∑ a ∈ range (block e), size (stage e) a) =
      ∑ a ∈ range widthCount, if a < block e then weight e * size (stage e) a else 0 := by
    rw [mul_sum, ← sum_filter]
    congr 1
    ext a
    simp only [mem_range,mem_filter]
    have loc := inside e he
    omega
  calc
    _ = ∑ e ∈ queries, ∑ a ∈ range widthCount,
        if a < block e then weight e * size (stage e) a else 0 :=
      sum_congr rfl inner
    _ = ∑ a ∈ range widthCount, ∑ e ∈ queries,
        if a < block e then weight e * size (stage e) a else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro a _
      rw [← sum_fiberwise_of_maps_to (fun e (he : e ∈ queries) => mem_image_of_mem stage he)]
      apply sum_congr rfl
      intro p _
      rw [mul_sum]
      have combine : queries.filter (fun e => stage e=p ∧ a<block e) =
          (queries.filter (fun e => stage e=p)).filter (fun e => a<block e) := by
        ext e; simp only [mem_filter]; tauto
      rw [combine]
      conv_rhs => rw [sum_filter]
      apply sum_congr rfl
      intro e he
      have loc := (mem_filter.mp he).2
      simp only [loc, mul_comm (weight e) (size p a)]

end

private theorem outside_iff {p : ℕ} (pr : p.Prime) :
    p ∉ ({2,3,5,7,11,13,17,19,23} : Finset ℕ) ↔ 23<p := by
  constructor
  · intro outside
    by_contra! small
    interval_cases p <;> norm_num at *
  · intro large mem
    simp only [mem_insert,mem_singleton] at mem
    omega

private theorem sift_bool (b t : ℕ) :
    ((Icc 1 t).filter (fun n => ∀ q ∈ Nat.primesLE b, ¬q ∣ n)).card =
    ((Icc 1 t).filter (fun n => ((List.range (b+1)).filter (fun q : ℕ => decide q.Prime)).reverse.all
      (fun q => decide (¬q ∣ n)))).card := by
  apply congrArg Finset.card
  ext n
  simp only [mem_filter,Nat.mem_primesLE,List.all_eq_true,List.mem_reverse,List.mem_filter,List.mem_range,
    decide_eq_true_eq,Nat.lt_succ_iff]

theorem main : H1 → H2 → H3 → OMA.R_OeisA247824_conjecture_2_R2_H4_R2_H2_R1.H3 := by
  intro cheap inners totals
  let x := 30110134441897
  let y := 32768
  let w := 65536
  let E := ((Icc 1 y).filter Squarefree).sigma (fun d => Nat.primesLE (if d=1 then y else d.minFac-1))
  let Eall := (E.filter (fun e => ¬ e.1*e.2 ≤ y)).filter (fun e => e.2^2 ≤ x/(e.1*e.2))
  let S := Eall.filter (fun e => 23<e.2)
  let t := fun e : Sigma (fun _ : ℕ => ℕ) => x/(e.1*e.2)
  let b := fun e => (t e)/w
  let p := fun e : Sigma (fun _ : ℕ => ℕ) => e.2
  let wt := fun e : Sigma (fun _ : ℕ => ℕ) => -moebius e.1
  let good := fun p n : ℕ => ((List.range (p-1+1)).filter (fun q : ℕ => decide q.Prime)).reverse.all (fun q => decide (¬q ∣ n))
  let count := fun p lo n : ℕ => ((range n).filter (fun i => 0<lo+i ∧ good p (lo+i))).card
  let f := fun e => wt e * (((Icc 1 (t e)).filter (fun n => good (p e) n)).card : ℤ)
  let size := fun p a => (count p (a*w) w : ℤ)
  let inner := fun e => wt e * (count (p e) (b e*w) (t e%w+1) : ℤ)
  let before := fun e => wt e * (∑ a ∈ range (b e), size (p e) a)
  have each (e) : f e = before e + inner e := by
    have h := (prefix_positive (good (p e)) (t e)).trans
      (cutoff_interval (fun n => 0<n ∧ good (p e) n) (t e) w)
    have c := congrArg Int.ofNat h
    simpa only [f,before,inner,size,count,b,Nat.cast_add,Nat.cast_sum,mul_add,Int.ofNat_eq_natCast]
      using congrArg (fun z : ℤ => wt e * z) c
  have bounded (e) (mem : e ∈ S) : b e ≤ 14020 := by
    have cross := (mem_filter.mp (mem_filter.mp (mem_filter.mp mem).1).1).2
    change ¬ e.1*e.2 ≤ 32768 at cross
    have lim : 32769 ≤ e.1*e.2 := by omega
    exact (Nat.div_le_div_right (c:=65536) (Nat.div_le_div_left (a:=30110134441897) lim (by decide))).trans (by decide)
  have rearr := weighted_prior_blocks S 14020 p b wt size bounded
  have main_sum : ∑ e ∈ S, f e = (∑ e ∈ S, before e) + (∑ e ∈ S, inner e) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun e _ => each e)
  have full : (∑ e ∈ S, before e) = 1232403130729 := rearr.trans totals
  have part : (∑ e ∈ S, inner e) = 2008941839 := inners
  let cross := E.filter (fun e => ¬e.1*e.2≤y)
  let R := cross.filter (fun e => 23<e.2)
  let small : Finset ℕ := {2,3,5,7,11,13,17,19,23}
  have outside : cross.filter (fun e => e.2 ∉ small)=R := by
    ext e
    simp only [R,mem_filter]
    apply and_congr_right
    intro he
    exact outside_iff (Nat.prime_of_mem_primesLE (mem_sigma.mp (mem_filter.mp he).1).2)
  have matched : R.filter (fun e => ¬ t e<e.2^2)=S := by
    ext e
    simp only [R,S,Eall,cross,mem_filter,not_lt]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  have partition := sum_filter_add_sum_filter_not R (fun e => t e<e.2^2) f
  rw [matched] at partition
  have early : (∑ e ∈ R.filter (fun e => t e<e.2^2), f e) = 137467490118 := cheap
  have latter : (∑ e ∈ S, f e) = 1234412072568 :=
    main_sum.trans ((congrArg₂ (·+·) full part).trans (by decide))
  have amount : (∑ e ∈ R, f e) = 1371879562686 :=
    partition.symm.trans ((congrArg₂ (·+·) early latter).trans (by decide))
  let sift (u b : ℕ) := ((Icc 1 u).filter (fun n => ∀ q ∈ Nat.primesLE b, ¬ q ∣ n)).card
  change (∑ e ∈ cross.filter (fun e => e.2 ∉ small), -moebius e.1 *
    (sift (t e) (e.2-1) : ℤ)) % 5 = 1
  rw [outside]
  have same := sum_congr (s₁:=R) rfl (fun e _ => congrArg (fun k : ℕ => -moebius e.1 * (k:ℤ)) (sift_bool (e.2-1) (t e)))
  change (∑ e ∈ R, _) = ∑ e ∈ R, f e at same
  exact (congrArg (· % 5) (same.trans amount)).trans (by decide)
end OMA.R_OeisA247824_conjecture_2_R2_H4_R2_H2_R1_H3_R1
