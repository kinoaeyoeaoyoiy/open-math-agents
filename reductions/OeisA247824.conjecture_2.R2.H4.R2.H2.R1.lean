import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R2
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals

/-! A common cutoff of 32768 reduces both large prime-count residues in A247824
to finite sums over small arguments. The first step evaluates both ordinary
Möbius sums, the special leaves for sieving primes through 23, and the three boundary ranks. The next two are the signed special
leaves for each endpoint. The final step sums prime ranks over the two sets of
semiprime quotients. The Meissel and special-leaf identities adapt work by
@physbuzz and @Medrov, crediting Daniel Veljjanoski and @rleshner. -/

open Finset ArithmeticFunction

namespace OMA.R_OeisA247824_conjecture_2_R2_H4_R2_H2_R1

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

/-- The rank just before the next prime runs through all indices below the final count. -/
theorem sum_prime_indices (z : ℕ) :
    (∑ p ∈ Nat.primesLE z, Nat.primeCounting (p-1)) =
      (Nat.primeCounting z).choose 2 := by
  induction z with
  | zero => simp
  | succ z ih =>
    have outside : z+1 ∉ Nat.primesLE z :=
      fun mem => (Nat.lt_succ_self z).not_ge (Nat.le_of_mem_primesLE mem)
    have card := Nat.primesLE_card_eq_primeCounting (z+1)
    rw [Nat.primesLE_succ] at card ⊢
    by_cases hp : (z+1).Prime
    · simp only [if_pos hp, Finset.card_insert_of_notMem outside,
        Nat.primesLE_card_eq_primeCounting] at card
      rw [if_pos hp, sum_insert outside, Nat.add_sub_cancel, ih, ← card, Nat.choose_succ_succ']
      simp
    · simp only [if_neg hp, Nat.primesLE_card_eq_primeCounting] at card
      rw [if_neg hp, ih, ← card]

theorem interval_indices {y z : ℕ} (hyz : y ≤ z) :
    (∑ p ∈ (Nat.primesLE z).filter (y < ·), Nat.primeCounting (p-1)) +
      (Nat.primeCounting y).choose 2 = (Nat.primeCounting z).choose 2 := by
  have low : (Nat.primesLE z).filter (fun p => ¬y<p) = Nat.primesLE y := by
    ext p
    simp only [mem_filter, Nat.mem_primesLE, not_lt]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans hyz,h.2⟩,h.1⟩⟩
  have part := Finset.sum_filter_add_sum_filter_not (Nat.primesLE z) (y < ·)
    (fun p => Nat.primeCounting (p-1))
  rwa [low, sum_prime_indices, sum_prime_indices] at part

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem sieve_split (X Y : ℕ) (hY : 0<Y) :
  let sift (t b : ℕ) := ((Icc 1 t).filter (fun n => ∀ q ∈ Nat.primesLE b, ¬q ∣ n)).card
  let ds (y : ℕ) := (Icc 1 y).filter Squarefree
  let es (y : ℕ) := (ds y).sigma (fun d => Nat.primesLE (if d=1 then y else d.minFac-1))
  let ordinary (x y : ℕ) : ℤ := ∑ d ∈ ds y, moebius d * ((x/d : ℕ) : ℤ)
  let special (x y : ℕ) : ℤ := ∑ e ∈ (es y).filter (fun e => ¬e.1*e.2 ≤ y),
    -moebius e.1 * (sift (x/(e.1*e.2)) (e.2-1) : ℤ)
  (sift X Y : ℤ) = ordinary X Y + special X Y := by
  let survivors (ps : List ℕ) (x : ℕ) : Finset ℕ :=
    (Icc 1 x).filter (fun n => ∀ p ∈ ps, ¬ p ∣ n)

  let signedSieve (ps : List ℕ) (x : ℕ) : ℤ := (survivors ps x).card

  have mem_survivors {ps : List ℕ} {x n : ℕ} :
      n ∈ survivors ps x ↔ (1 ≤ n ∧ n ≤ x) ∧ ∀ p ∈ ps, ¬ p ∣ n := by simp [survivors]

  have signedSieve_nil (x : ℕ) : signedSieve [] x = x := by
    simp [signedSieve, survivors, Nat.card_Icc]

  have signedSieve_cons {p : ℕ} {ps : List ℕ} (hp : p.Prime)
      (distinct : ∀ q ∈ ps, q.Prime ∧ q ≠ p) (x : ℕ) :
      signedSieve (p :: ps) x = signedSieve ps x - signedSieve ps (x/p) := by
    have split : survivors (p :: ps) x = (survivors ps x).filter (fun n => ¬ p ∣ n) := by
      clear * -
      ext n; simp [survivors, List.mem_cons]; tauto
    have mult : (survivors ps x).filter (fun n => p ∣ n) = (survivors ps (x/p)).image (p * ·) := by
      ext n
      simp only [Finset.mem_filter, mem_survivors, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨h1, hx⟩, hq⟩, ⟨m, rfl⟩⟩
        refine ⟨m, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
        · rcases Nat.eq_zero_or_pos m with rfl | hm
          · simp at h1
          · exact hm
        · exact (Nat.le_div_iff_mul_le hp.pos).2 (by rwa [mul_comm])
        · intro q hm hdvd
          exact hq q hm (dvd_mul_of_dvd_right hdvd p)
      · rintro ⟨m, ⟨⟨h1, hm⟩, hq⟩, rfl⟩
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, dvd_mul_right p m⟩
        · exact Nat.one_le_iff_ne_zero.2 (mul_ne_zero hp.ne_zero (by omega))
        · rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).1 hm
        · intro q hmem hdvd
          obtain ⟨prime, neq⟩ := distinct q hmem
          rcases prime.dvd_mul.mp hdvd with h | h
          · exact neq ((Nat.prime_dvd_prime_iff_eq prime hp).mp h)
          · exact hq q hmem h
    have card := Finset.card_filter_add_card_filter_not (s := survivors ps x) (fun n => p ∣ n)
    rw [mult, Finset.card_image_of_injective _ (mul_right_injective₀ hp.ne_zero)] at card
    dsimp only [signedSieve]
    rw [split]
    omega

  let descendingPrimes (y : ℕ) : List ℕ :=
    ((List.range (y+1)).filter (fun p => decide p.Prime)).reverse

  have mem_descending {p y : ℕ} : p ∈ descendingPrimes y ↔ p ∈ Nat.primesLE y := by
    simp [descendingPrimes, Nat.mem_primesLE]

  have descending_sorted (y : ℕ) : (descendingPrimes y).Pairwise (· > ·) :=
    List.pairwise_reverse.mpr (List.pairwise_lt_range.filter _)

  have descending_succ (b : ℕ) : descendingPrimes (b+1) =
      if (b+1).Prime then (b+1) :: descendingPrimes b else descendingPrimes b := by
    by_cases hp : (b+1).Prime <;>
      simp [descendingPrimes, List.range_succ (n := b+1), List.filter_append, hp]


  have signedSieve_telescope (z b : ℕ) :
      signedSieve (descendingPrimes b) z = z -
        ∑ p ∈ Nat.primesLE b, signedSieve (descendingPrimes (p-1)) (z/p) := by
    induction b with
    | zero =>
      rw [show descendingPrimes 0 = [] by rfl, Nat.primesLE_zero]
      simp [signedSieve_nil]
    | succ b ih =>
      rw [descending_succ, Nat.primesLE_succ]
      by_cases hp : (b+1).Prime
      · have fresh : b+1 ∉ Nat.primesLE b := fun h => by have := Nat.le_of_mem_primesLE h; omega
        simp only [if_pos hp, Finset.sum_insert fresh, Nat.add_sub_cancel]
        rw [signedSieve_cons hp (fun q h => ⟨Nat.prime_of_mem_primesLE (mem_descending.mp h),
          by have := Nat.le_of_mem_primesLE (mem_descending.mp h); omega⟩), ih]
        ring
      · simpa only [if_neg hp] using ih


  let remainingBound (y d : ℕ) := if d = 1 then y else d.minFac-1

  let denominators (y : ℕ) := (Icc 1 y).filter Squarefree

  let Edge := Sigma (fun _ : ℕ => ℕ)

  let edges (y : ℕ) : Finset Edge :=
    (denominators y).sigma (fun d => Nat.primesLE (remainingBound y d))

  let internal (y : ℕ) := (edges y).filter (fun e => e.1*e.2 ≤ y)

  let special (y : ℕ) := (edges y).filter (fun e => ¬e.1*e.2 ≤ y)

  let nodeValue (x y d : ℕ) : ℤ :=
    moebius d * signedSieve (descendingPrimes (remainingBound y d)) (x/d)

  let edgeValue (x : ℕ) (e : Edge) : ℤ :=
    -moebius e.1 * signedSieve (descendingPrimes (e.2-1)) (x/(e.1*e.2))

  have node_step (x y d : ℕ) : nodeValue x y d =
      moebius d * (x/d : ℕ) + ∑ p ∈ Nat.primesLE (remainingBound y d), edgeValue x ⟨d,p⟩ := by
    dsimp only [nodeValue]
    rw [signedSieve_telescope, mul_sub, Finset.mul_sum]
    simp only [edgeValue, Nat.div_div_eq_div_mul, neg_mul, Finset.sum_neg_distrib]
    ring

  have edge_facts {d p y : ℕ} (hm : (⟨d,p⟩ : Edge) ∈ edges y) :
      0 < d ∧ Squarefree d ∧ p.Prime ∧ p ≤ y ∧ (d = 1 ∨ p < d.minFac) := by
    obtain ⟨hd, hp⟩ := Finset.mem_sigma.mp hm
    obtain ⟨hd, hs⟩ := Finset.mem_filter.mp hd
    obtain ⟨pos, bound⟩ := Finset.mem_Icc.mp hd
    obtain ⟨pp, prime⟩ := Nat.mem_primesLE.mp hp
    change 1 ≤ d at pos
    change d ≤ y at bound
    change p ≤ remainingBound y d at pp
    by_cases one : d = 1
    · simp only [remainingBound, if_pos one] at pp
      exact ⟨pos, hs, prime, pp, Or.inl one⟩
    · simp only [remainingBound, if_neg one] at pp
      have := Nat.minFac_le pos
      have := Nat.minFac_pos d
      exact ⟨pos, hs, prime, by omega, Or.inr (by omega)⟩

  have child_facts {d p y : ℕ} (hm : (⟨d,p⟩ : Edge) ∈ edges y) :
      d*p ≠ 1 ∧ Squarefree (d*p) ∧ (d*p).minFac = p ∧ moebius (d*p) = -moebius d := by
    obtain ⟨hd, sf, prime, _, before⟩ := edge_facts hm
    have nd : ¬p ∣ d := by
      rintro dv
      rcases before with rfl | lt
      · exact prime.not_dvd_one dv
      · exact lt.not_ge (Nat.minFac_le_of_dvd prime.two_le dv)
    have cop : d.Coprime p := (prime.coprime_iff_not_dvd.mpr nd).symm
    have one : d*p ≠ 1 := fun h => prime.not_dvd_one (h ▸ dvd_mul_left p d)
    have upper : (d*p).minFac ≤ p := Nat.minFac_le_of_dvd prime.two_le (dvd_mul_left p d)
    have lower : p ≤ (d*p).minFac := by
      apply Or.resolve_left (Nat.le_minFac.mpr ?_) one
      intro q hq hdiv
      rcases hq.dvd_mul.mp hdiv with dq | pq
      · rcases before with rfl | lt
        · exact (hq.not_dvd_one dq).elim
        · exact lt.le.trans (Nat.minFac_le_of_dvd hq.two_le dq)
      · rw [(Nat.prime_dvd_prime_iff_eq hq prime).mp pq]
    refine ⟨one, (Nat.squarefree_mul cop).mpr ⟨sf, prime.squarefree⟩, le_antisymm upper lower, ?_⟩
    rw [isMultiplicative_moebius.map_mul_of_coprime cop, moebius_apply_prime prime, mul_neg_one]

  have internal_target {y : ℕ} {e : Edge} (he : e ∈ internal y) :
      e.1*e.2 ∈ (denominators y).erase 1 := by
    obtain ⟨edge, limit⟩ := Finset.mem_filter.mp he
    obtain ⟨one, sf, _, _⟩ := child_facts edge
    refine Finset.mem_erase.mpr ⟨one, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_,limit⟩, sf⟩⟩
    obtain ⟨pos, _, pp, _, _⟩ := edge_facts edge
    exact Nat.mul_pos pos pp.pos

  have internal_parent {y n : ℕ} (hn : n ∈ (denominators y).erase 1) :
      ∃ e ∈ internal y, e.1*e.2 = n := by
    obtain ⟨hne, hnode⟩ := Finset.mem_erase.mp hn
    obtain ⟨ni, sf⟩ := Finset.mem_filter.mp hnode
    obtain ⟨np, ny⟩ := Finset.mem_Icc.mp ni
    let p := n.minFac
    let d := n / p
    have prime : p.Prime := Nat.minFac_prime hne
    have prod : d*p = n := Nat.div_mul_cancel (Nat.minFac_dvd n)
    have ds : Squarefree (d*p) := prod.symm ▸ sf
    obtain ⟨cop, dsq, _⟩ := Nat.squarefree_mul_iff.mp ds
    have dpos : 0 < d := Nat.pos_of_ne_zero (by intro z; simp [z] at prod; omega)
    have dBound : d ≤ n := Nat.le_of_dvd np (prod ▸ dvd_mul_right d p)
    have pBound : p ≤ n := Nat.minFac_le np
    have pp : p ≤ remainingBound y d := by
      by_cases one : d = 1
      · simpa [remainingBound, one] using pBound.trans ny
      · dsimp only [remainingBound]
        rw [if_neg one]
        have dq := Nat.minFac_prime one
        have dv : d.minFac ∣ n := prod ▸ dvd_mul_of_dvd_left (Nat.minFac_dvd d) p
        have low : p ≤ d.minFac := Nat.minFac_le_of_dvd dq.two_le dv
        have neq : p ≠ d.minFac := fun h => (prime.coprime_iff_not_dvd.mp cop.symm) (h ▸ Nat.minFac_dvd d)
        omega
    refine ⟨⟨d,p⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨?_, Nat.mem_primesLE.mpr ⟨pp,prime⟩⟩, prod ▸ ny⟩, prod⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨dpos, dBound.trans ny⟩, dsq⟩

  have sum_internal (x y : ℕ) :
      ∑ e ∈ internal y, edgeValue x e = ∑ n ∈ (denominators y).erase 1, nodeValue x y n := by
    apply Finset.sum_bij (fun e _ => e.1*e.2) (fun _ he => internal_target he)
    · intro ⟨d,p⟩ hm ⟨d',p'⟩ hm' eq
      change d*p = d'*p' at eq
      obtain ⟨_, _, hp, _⟩ := child_facts (Finset.mem_filter.mp hm).1
      obtain ⟨_, _, hp', _⟩ := child_facts (Finset.mem_filter.mp hm').1
      have pe : p = p' := hp.symm.trans ((congrArg Nat.minFac eq).trans hp')
      subst p'
      have prime := (edge_facts (Finset.mem_filter.mp hm).1).2.2.1
      have de : d = d' := Nat.eq_of_mul_eq_mul_right prime.pos eq
      subst d'
      rfl
    · intro n hn
      obtain ⟨e, he, val⟩ := internal_parent hn
      exact ⟨e, he, val⟩
    · intro ⟨d,p⟩ he
      obtain ⟨one, _, minFac, mu⟩ := child_facts (Finset.mem_filter.mp he).1
      simp only [edgeValue, nodeValue, remainingBound, if_neg one, minFac, mu]


  have flat_decomposition (x y : ℕ) (hy : 0 < y) :
      signedSieve (descendingPrimes y) x =
        (∑ d ∈ denominators y, moebius d * (x/d : ℕ)) + ∑ e ∈ special y, edgeValue x e := by
    have roots := Finset.sum_congr (s₁ := denominators y) rfl (fun d _ => node_step x y d)
    rw [Finset.sum_add_distrib] at roots
    have unroll := Finset.sum_sigma (denominators y)
      (fun d => Nat.primesLE (remainingBound y d)) (edgeValue x)
    change ∑ e ∈ edges y, edgeValue x e = _ at unroll
    rw [← unroll] at roots
    have split := Finset.sum_filter_add_sum_filter_not (edges y) (fun e => e.1*e.2 ≤ y) (edgeValue x)
    change (∑ e ∈ internal y, edgeValue x e) + (∑ e ∈ special y, edgeValue x e) = _ at split
    rw [sum_internal x y] at split
    have one : 1 ∈ denominators y := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hy⟩, squarefree_one⟩
    have erased := Finset.add_sum_erase (denominators y) (nodeValue x y) one
    have root : nodeValue x y 1 = signedSieve (descendingPrimes y) x := by
      simp [nodeValue, remainingBound]
    rw [← root]
    rw [← split, ← erased] at roots
    omega

  simpa only [signedSieve, survivors, mem_descending, denominators, special,
    edges, remainingBound, edgeValue] using flat_decomposition X Y hY

private theorem rank_identity {x y z : ℕ} (hy : 0<y) (hyx : y≤x) (hyz : y≤z)
    (hc : x<(y+1)^3) (hs : x<(z+1)^2) (hz : z*z≤x) :
  let sift (t b : ℕ) := ((Icc 1 t).filter (fun n => ∀ q ∈ Nat.primesLE b, ¬q ∣ n)).card
  let ds (y : ℕ) := (Icc 1 y).filter Squarefree
  let es (y : ℕ) := (ds y).sigma (fun d => Nat.primesLE (if d=1 then y else d.minFac-1))
  let ordinary (x y : ℕ) : ℤ := ∑ d ∈ ds y, moebius d * ((x/d : ℕ) : ℤ)
  let special (x y : ℕ) : ℤ := ∑ e ∈ (es y).filter (fun e => ¬e.1*e.2 ≤ y),
    -moebius e.1 * (sift (x/(e.1*e.2)) (e.2-1) : ℤ)
  let ranks (x y z : ℕ) := ∑ q ∈ (Nat.primesLE z).filter (y < ·), Nat.primeCounting (x/q)
  (Nat.primeCounting x : ℤ) = ordinary x y + special x y + (Nat.primeCounting y : ℤ)
    - 1 - (ranks x y z : ℤ) + ((Nat.primeCounting z).choose 2 : ℕ)
    - ((Nat.primeCounting y).choose 2 : ℕ) := by
  intro sift ds es ordinary special ranks
  have count := meissel (hy.trans_le hyx) hyx hc hs
  let pp := (Nat.primesLE z).filter (y < ·)
  have row (p : ℕ) (hp : p ∈ pp) : p ≤ x/p := by
    have ub := Nat.le_of_mem_primesLE (mem_filter.mp hp).1
    have pos := (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).pos
    exact (Nat.le_div_iff_mul_le pos).mpr ((Nat.mul_le_mul ub ub).trans hz)
  have rows := Finset.sum_congr (s₁:=pp) rfl (fun p hp =>
    prime_row (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).pos (row p hp))
  change sift x y + (Nat.primesLE y).card = 1 + (Nat.primesLE x).card +
    ∑ p ∈ pp, ((Nat.primesLE (x/p)).filter (p≤·)).card at count
  rw [rows, Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at count
  have add : (∑ p ∈ pp, (Nat.primeCounting (x/p) - Nat.primeCounting (p-1))) +
      (∑ p ∈ pp, Nat.primeCounting (p-1)) = ranks x y z := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun p hp => Nat.sub_add_cancel
      (Nat.monotone_primeCounting ((Nat.sub_le p 1).trans (row p hp))))
  have inds : (∑ p ∈ pp, Nat.primeCounting (p-1)) + (Nat.primeCounting y).choose 2 =
      (Nat.primeCounting z).choose 2 := interval_indices hyz
  have sifted : (sift x y : ℤ) = ordinary x y + special x y := sieve_split x y hy
  omega

private theorem finish_a (c r : ℕ) (w : ℤ)
    (h : (c : ℤ) = 98015844350 + w + (3512 : ℕ) - 1 - (r : ℤ) +
      ((238935 : ℕ).choose 2 : ℕ) - ((3512 : ℕ).choose 2 : ℕ))
    (hw : w % 9 = 4) (hr : r % 9 = 2) : c % 9 = 7 := by
  norm_num [Nat.choose_two_right] at h
  omega

private theorem finish_b (c r : ℕ) (w : ℤ)
    (h : (c : ℤ) = 266071730008 + w + (3512 : ℕ) - 1 - (r : ℤ) +
      ((379974 : ℕ).choose 2 : ℕ) - ((3512 : ℕ).choose 2 : ℕ))
    (hw : w % 5 = 1) (hr : r % 5 = 2) : c % 5 = 3 := by
  norm_num [Nat.choose_two_right] at h
  omega

/-- The nine sieving primes through 23, the ordinary leaves, and the cutoff and square-root ranks. -/
def H1 : Prop :=
  let small : Finset ℕ := {2,3,5,7,11,13,17,19,23}
  let sift (t b : ℕ) := ((Icc 1 t).filter (fun n => ∀ q ∈ Nat.primesLE b, ¬q ∣ n)).card
  let ds := (Icc 1 32768).filter Squarefree
  let es := ds.sigma (fun d => Nat.primesLE (if d=1 then 32768 else d.minFac-1))
  let cut := es.filter (fun e => ¬ e.1*e.2 ≤ 32768)
  let w (x : ℕ) (e : Sigma (fun _ : ℕ => ℕ)) : ℤ :=
    -moebius e.1 * (sift (x/(e.1*e.2)) (e.2-1) : ℤ)
  let base (x : ℕ) : ℤ := (∑ d ∈ ds, moebius d * ((x/d : ℕ) : ℤ)) +
    ∑ e ∈ cut.filter (fun e => e.2 ∈ small), w x e
  base 11092009835083 = 98015844350 ∧ base 30110134441897 = 266071730008 ∧
    Nat.primeCounting 32768 = 3512 ∧ Nat.primeCounting 3330466 = 238935 ∧
    Nat.primeCounting 5487270 = 379974

/-- Special leaves with sieving prime above 23 at the smaller endpoint. -/
def H2 : Prop :=
  let small : Finset ℕ := {2,3,5,7,11,13,17,19,23}
  let sift (t b : ℕ) := ((Icc 1 t).filter (fun n => ∀ q ∈ Nat.primesLE b, ¬q ∣ n)).card
  let ds := (Icc 1 32768).filter Squarefree
  let es := ds.sigma (fun d => Nat.primesLE (if d=1 then 32768 else d.minFac-1))
  let cut := es.filter (fun e => ¬ e.1*e.2 ≤ 32768)
  let w (x : ℕ) (e : Sigma (fun _ : ℕ => ℕ)) : ℤ :=
    -moebius e.1 * (sift (x/(e.1*e.2)) (e.2-1) : ℤ)
  (∑ e ∈ cut.filter (fun e => e.2 ∉ small), w 11092009835083 e) % 9 = 4

/-- Special leaves with sieving prime above 23 at the larger endpoint. -/
def H3 : Prop :=
  let small : Finset ℕ := {2,3,5,7,11,13,17,19,23}
  let sift (t b : ℕ) := ((Icc 1 t).filter (fun n => ∀ q ∈ Nat.primesLE b, ¬q ∣ n)).card
  let ds := (Icc 1 32768).filter Squarefree
  let es := ds.sigma (fun d => Nat.primesLE (if d=1 then 32768 else d.minFac-1))
  let cut := es.filter (fun e => ¬ e.1*e.2 ≤ 32768)
  let w (x : ℕ) (e : Sigma (fun _ : ℕ => ℕ)) : ℤ :=
    -moebius e.1 * (sift (x/(e.1*e.2)) (e.2-1) : ℤ)
  (∑ e ∈ cut.filter (fun e => e.2 ∉ small), w 30110134441897 e) % 5 = 1

/-- The upper endpoint of each prime-pair interval, summed over the smaller factor. -/
def H4 : Prop :=
  let ranks (x z : ℕ) := ∑ p ∈ (Nat.primesLE z).filter (32768 < ·), Nat.primeCounting (x/p)
  ranks 11092009835083 3330466 % 9 = 2 ∧ ranks 30110134441897 5487270 % 5 = 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA247824_conjecture_2_R2_H4_R2.H2 := by
  rintro ⟨baseA,baseB,cutCount,sqrtA,sqrtB⟩ specialA specialB ⟨rankA,rankB⟩
  let sift (t b : ℕ) := ((Icc 1 t).filter (fun n => ∀ q ∈ Nat.primesLE b, ¬q ∣ n)).card
  let ds (y : ℕ) := (Icc 1 y).filter Squarefree
  let es (y : ℕ) := (ds y).sigma (fun d => Nat.primesLE (if d=1 then y else d.minFac-1))
  let ordinary (x y : ℕ) : ℤ := ∑ d ∈ ds y, moebius d * ((x/d : ℕ) : ℤ)
  let special (x y : ℕ) : ℤ := ∑ e ∈ (es y).filter (fun e => ¬e.1*e.2 ≤ y),
    -moebius e.1 * (sift (x/(e.1*e.2)) (e.2-1) : ℤ)
  let ranks (x y z : ℕ) := ∑ q ∈ (Nat.primesLE z).filter (y < ·), Nat.primeCounting (x/q)
  let small : Finset ℕ := {2,3,5,7,11,13,17,19,23}
  let cut := (es 32768).filter (fun e => ¬ e.1*e.2 ≤ 32768)
  let w (x : ℕ) (e : Sigma (fun _ : ℕ => ℕ)) : ℤ :=
    -moebius e.1 * (sift (x/(e.1*e.2)) (e.2-1) : ℤ)
  let low (x : ℕ) := ∑ e ∈ cut.filter (fun e => e.2 ∈ small), w x e
  let tail (x : ℕ) := ∑ e ∈ cut.filter (fun e => e.2 ∉ small), w x e
  have part (x : ℕ) : special x 32768 = low x + tail x :=
    (Finset.sum_filter_add_sum_filter_not cut (fun e => e.2 ∈ small) (w x)).symm
  change ordinary 11092009835083 32768 + low 11092009835083 = 98015844350 at baseA
  change ordinary 30110134441897 32768 + low 30110134441897 = 266071730008 at baseB
  constructor
  · have h : (Nat.primeCounting 11092009835083 : ℤ) =
        ordinary 11092009835083 32768 + special 11092009835083 32768 + (Nat.primeCounting 32768 : ℤ)
          - 1 - (ranks 11092009835083 32768 3330466 : ℤ) + ((Nat.primeCounting 3330466).choose 2 : ℕ)
          - ((Nat.primeCounting 32768).choose 2 : ℕ) :=
        rank_identity (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [part, ← add_assoc (ordinary 11092009835083 32768), baseA,cutCount,sqrtA] at h
    exact finish_a _ _ _ h specialA rankA
  · have h : (Nat.primeCounting 30110134441897 : ℤ) =
        ordinary 30110134441897 32768 + special 30110134441897 32768 + (Nat.primeCounting 32768 : ℤ)
          - 1 - (ranks 30110134441897 32768 5487270 : ℤ) + ((Nat.primeCounting 5487270).choose 2 : ℕ)
          - ((Nat.primeCounting 32768).choose 2 : ℕ) :=
        rank_identity (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [part, ← add_assoc (ordinary 30110134441897 32768), baseB,cutCount,sqrtB] at h
    exact finish_b _ _ _ h specialB rankB

end OMA.R_OeisA247824_conjecture_2_R2_H4_R2_H2_R1
