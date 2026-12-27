import OMAReductions.R_oeis_a318988_R2_H3_R1_H3_R1_H1_R1

/-!
Three primes on the right in @AvPrince26's reduction of A318988.

Visit the primes in P other than 3 in increasing order. If t is the
product of the predecessors of the primes visited and r primes remain,
then 4 t 2^r divides V v. Every prime of v divides B. Thus for a divisor
d ≤ 2^64 we may replace the unknown v by B^64. Larger divisors simply
bypass this filter. At the last prime, use the two exact quotients from
the reduction instead of scanning a potentially very long interval.
-/

namespace ThreeRight
open Finset

private def scan : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, l, h, f => if h < l then true else if l = h then f l else false
  | k+1, l, h, f =>
    if h < l then true else if l = h then f l else
      let mid := (l+h)/2
      scan k l mid f && scan k (mid+1) h f

private def possible (B V d : ℕ) : Bool :=
  decide (2^64 < d) || (V * B^64 % d == 0)

private def finish (B V x t u z : ℕ) : Bool :=
  let v := 4 * (t * (z-1)) * u / V
  let a := 3 * (x*z) * u
  let b := B*v
  if V*v = 4 * (t * (z-1)) * u ∧ v % 2 = 1 ∧ possible B 1 v = true ∧
     (b = 2*a+1 ∨ b+1 = 2*a) then
    decide ((a = 14577 ∧ b = 29155) ∨ (a = 14787 ∧ b = 29575))
  else true

private def search (s B V : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | r+1, lo, x, t =>
    let A := 4*B*t
    let C := 6*V*x
    if C < A then
      if r = 0 then
        scan 10 1 (3*(s-1)) fun u =>
          if V % u = 0 ∧ u % 2 = 1 then
            finish B V x t u ((u*A+V)/(u*A-u*C)) &&
            finish B V x t u ((u*A-V)/(u*A-u*C))
          else true
      else
        scan 16 ((lo+1)/2) (((r+1)*A+V)/(A-C)/2) fun j =>
          let z := 2*j+1
          if possible B V (4 * (t*(z-1)) * 2^r) = true ∧ z ≠ s ∧ z.Prime then
            search s B V r z (x*z) (t*(z-1))
          else true
    else true

private def test (s r : ℕ) : Bool :=
  if s.Prime ∧ 7 < s ∧ 2 ≤ r ∧ 2^(r+2) ∣ 24*(s-1) ∧
      (4 ≤ r → s = 17) ∧ (3 ≤ r → s = 13 ∨ s = 17 ∨ s = 29) then
    search s (35*s) (24*(s-1)) r 7 1 1
  else true


private theorem scan_ok {k l h z : ℕ} {f : ℕ → Bool}
    (pass : scan k l h f = true) (lo : l ≤ z) (hi : z ≤ h) : f z = true := by
  induction k generalizing l h with
  | zero =>
    rw [scan, if_neg (by omega)] at pass
    split at pass
    · convert pass using 2; omega
    · contradiction
  | succ k ih =>
    rw [scan, if_neg (by omega)] at pass
    split at pass
    · convert pass using 2; omega
    · obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp pass
      by_cases e : z ≤ (l+h)/2
      · exact ih hl lo e
      · exact ih hr (by omega) hi

private theorem compress {v B V : ℕ}
    (supp : ∀ p : ℕ, p.Prime → p ∣ v → p ∣ B) (k d : ℕ)
    (pos : 0 < d) (hd : d ∣ V*v) (small : d ≤ 2^k) : d ∣ V*B^k := by
  induction k generalizing d with
  | zero =>
    have : d = 1 := by simp at small; omega
    simp [this]
  | succ k ih =>
    by_cases h : d.Coprime v
    · exact dvd_mul_of_dvd_left (h.dvd_of_dvd_mul_right hd) _
    obtain ⟨p,hp,pd,pv⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    obtain ⟨e,rfl⟩ := pd
    have pe := Nat.pos_of_mul_pos_left pos
    have he : e ≤ 2^k := by
      rw [pow_succ'] at small
      have := Nat.mul_le_mul_right e hp.two_le
      omega
    rw [pow_succ', mul_left_comm]
    exact mul_dvd_mul (supp p hp pv) (ih e pe ((dvd_mul_left e p).trans hd) he)

private theorem possible_ok {v B V d : ℕ}
    (supp : ∀ p : ℕ, p.Prime → p ∣ v → p ∣ B)
    (pos : 0 < d) (hd : d ∣ V*v) : possible B V d = true := by
  by_cases h : 2^64 < d
  · simp only [possible, decide_eq_true h, Bool.true_or]
  · have := Nat.mod_eq_zero_of_dvd (compress supp 64 d pos hd (by omega))
    simp [possible, this]

private def result (a b : ℕ) : Prop :=
  (a = 14577 ∧ b = 29155) ∨ (a = 14787 ∧ b = 29575)

private theorem finish_ok {v B V x t u z : ℕ}
    (supp : ∀ p : ℕ, p.Prime → p ∣ v → p ∣ B)
    (hV : 0 < V) (pv : 0 < v) (ov : ¬ 2 ∣ v)
    (eq : V*v = 4*(t*(z-1))*u)
    (gap : B*v = 2*(3*(x*z)*u)+1 ∨ B*v+1 = 2*(3*(x*z)*u))
    (pass : finish B V x t u z = true) : result (3*(x*z)*u) (B*v) := by
  have good : possible B 1 v = true := possible_ok supp pv (by simp)
  have parity : v % 2 = 1 := by omega
  have div : 4*(t*(z-1))*u / V = v := by rw [← eq, Nat.mul_div_cancel_left _ hV]
  simp only [finish, div] at pass
  rw [if_pos ⟨eq, parity, good, gap⟩, decide_eq_true_eq] at pass
  exact pass

private def bounds (S : Finset ℕ) (u B V : ℕ) : Prop :=
  ∀ z ∈ S,
    let L := S.filter (· < z)
    let m := (S.filter (z ≤ ·)).card
    let A := 4*u*B*(∏ p ∈ L, (p-1))
    let C := 6*u*V*(∏ p ∈ L, p)
    C < A ∧ (A-C)*z ≤ m*A + V ∧
      (m = 1 → z = (A+V)/(A-C) ∨ z = (A-V)/(A-C))

private theorem even_prod (R : Finset ℕ)
    (pr : ∀ p ∈ R, p.Prime ∧ 7 < p) :
    2^R.card ∣ ∏ p ∈ R, (p-1) := by
  rw [← Finset.prod_const]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  obtain ⟨prime, big⟩ := pr p hp
  rcases prime.eq_two_or_odd with h | h <;> omega

private theorem sound {s B V u v : ℕ} {S : Finset ℕ}
    (pr : ∀ p ∈ S, p.Prime ∧ 7 < p ∧ p ≠ s)
    (supp : ∀ p : ℕ, p.Prime → p ∣ v → p ∣ B)
    (hV : 0 < V) (pu : 0 < u) (du : u ∣ V) (ou : ¬ 2 ∣ u)
    (cap : u ≤ 3*(s-1)) (pv : 0 < v) (ov : ¬ 2 ∣ v)
    (eq : V*v = 4*(∏ p ∈ S, (p-1))*u)
    (gap : B*v = 2*(3*(∏ p ∈ S, p)*u)+1 ∨ B*v+1 = 2*(3*(∏ p ∈ S, p)*u))
    (bd : bounds S u B V)
    (m lo : ℕ) (L R : Finset ℕ) (hS : S = L ∪ R)
    (left : ∀ y ∈ L, y ≤ lo) (right : ∀ y ∈ R, lo < y)
    (hm : R.card = m)
    (pass : search s B V m lo (∏ p ∈ L, p) (∏ p ∈ L, (p-1)) = true) :
    result (3*(∏ p ∈ S, p)*u) (B*v) := by
  induction m generalizing lo L R with
  | zero => simp [search] at pass
  | succ r ih =>
    have ne : R.Nonempty := card_pos.mp (by omega)
    let z := R.min' ne
    have hz : z ∈ R := R.min'_mem ne
    have zlo := right z hz
    have zm : ∀ y ∈ R, z ≤ y := fun y hy => R.min'_le y hy
    have zs : z ∈ S := hS.symm ▸ mem_union_right L hz
    obtain ⟨zp, big, zn⟩ := pr z zs
    have fl : S.filter (· < z) = L := by
      ext y
      simp only [mem_filter, hS, mem_union]
      exact ⟨fun h => h.1.resolve_right (fun hy => (not_lt.mpr (zm y hy)) h.2),
        fun hy => ⟨Or.inl hy, lt_of_le_of_lt (left y hy) zlo⟩⟩
    have fr : S.filter (z ≤ ·) = R := by
      ext y
      simp only [mem_filter, hS, mem_union]
      exact ⟨fun h => h.1.resolve_left (fun hy =>
        (not_lt.mpr h.2) (lt_of_le_of_lt (left y hy) zlo)),
        fun hy => ⟨Or.inr hy, zm y hy⟩⟩
    let x := ∏ p ∈ L, p
    let t := ∏ p ∈ L, (p-1)
    let A := 4*B*t
    let C := 6*V*x
    have h := bd z zs
    dsimp only at h
    rw [fl, fr, hm, show 4*u*B*t = u*A by unfold A; ring,
        show 6*u*V*x = u*C by unfold C; ring] at h
    obtain ⟨lt, le, last⟩ := h
    have ca : C < A := Nat.lt_of_mul_lt_mul_left lt
    rw [search] at pass
    dsimp only at pass
    rw [if_pos ca] at pass
    have dis : Disjoint L R := disjoint_left.mpr fun y yl yr =>
      (not_lt.mpr (left y yl)) (right y yr)
    have splitProd (f : ℕ → ℕ) :
        (∏ p ∈ S, f p) = (∏ p ∈ L, f p) * f z * ∏ p ∈ R.erase z, f p := by
      rw [hS, prod_union dis, ← prod_erase_mul R f hz]
      ac_rfl
    have hc : (R.erase z).card = r := by rw [card_erase_of_mem hz, hm]; omega
    by_cases hr : r = 0
    · have empty := card_eq_zero.mp (hc.trans hr)
      rw [if_pos hr] at pass
      have pair := scan_ok pass pu cap
      rw [if_pos (show V % u = 0 ∧ u % 2 = 1 from ⟨Nat.mod_eq_zero_of_dvd du, by omega⟩)] at pair
      have ok : finish B V x t u z = true := by
        rcases last (by omega) with q | q
        · rw [q]; exact (Bool.and_eq_true_iff.mp pair).1
        · rw [q]; exact (Bool.and_eq_true_iff.mp pair).2
      rw [splitProd (fun p => p-1), empty, prod_empty, mul_one] at eq
      rw [splitProd (fun p => p), empty, prod_empty, mul_one] at gap ⊢
      exact finish_ok supp hV pv ov eq gap ok
    · rw [if_neg hr] at pass
      have bound : z ≤ ((r+1)*A+V)/(A-C) := by
        apply (Nat.le_div_iff_mul_le (by omega : 0 < A-C)).mpr
        apply Nat.le_of_mul_le_mul_left _ pu
        rw [mul_comm z, ← mul_assoc, Nat.mul_sub, Nat.mul_add,
          mul_left_comm u (r+1)]
        exact le.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left V pu) _)
      have ev := even_prod (R.erase z) (by
        intro p hp
        obtain ⟨hp',b,_⟩ := pr p (by rw [hS]; exact mem_union_right _ (mem_of_mem_erase hp))
        exact ⟨hp',b⟩)
      rw [hc] at ev
      have dv : 4*(t*(z-1))*2^r ∣ V*v := by
        rw [eq, splitProd (fun p => p-1)]
        apply dvd_mul_of_dvd_left
        rw [← mul_assoc 4 (t*(z-1))]
        exact mul_dvd_mul_left _ ev
      have tp : 0 < t := Finset.prod_pos fun p hp => by
        have := (pr p (by rw [hS]; exact mem_union_left _ hp)).2.1
        omega
      have z1 : 0 < z-1 := by omega
      have ok := possible_ok supp (by positivity) dv
      obtain ⟨j,hj⟩ := zp.odd_of_ne_two (by omega)
      have hi : j ≤ ((r+1)*A+V)/(A-C)/2 := by omega
      have child := scan_ok (z := j) pass (by omega) hi
      rw [← hj, if_pos (show possible B V (4*(t*(z-1))*2^r) = true ∧ z ≠ s ∧ z.Prime
        from ⟨ok,zn,zp⟩)] at child
      refine ih z (insert z L) (R.erase z) ?_ ?_ ?_ hc ?_
      rotate_left 3
      · rw [prod_insert (show z ∉ L from disjoint_right.mp dis hz),
            prod_insert (show z ∉ L from disjoint_right.mp dis hz), mul_comm z,
            mul_comm (z-1)]
        exact child
      · ext y
        simp only [hS, mem_union, mem_insert, mem_erase]
        by_cases e : y = z
        · simp [e,hz]
        · tauto
      · intro y hy
        rcases mem_insert.mp hy with rfl | yl
        · exact le_rfl
        · exact (left y yl).trans zlo.le
      · intro y hy
        obtain ⟨e, yr⟩ := mem_erase.mp hy
        exact lt_of_le_of_ne (zm y yr) (Ne.symm e)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem checked : ∀ s : Fin 36, ∀ r : Fin 6, test s.val r.val = true := by
  decide +kernel

end ThreeRight

open Finset ThreeRight OMA.R_oeis_a318988_R2_H3_R1_H3_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a318988_R2_H3_R1_H3_R1_H1_R1.H1 := by
  intro P Q hp hq dis h3 pc top s ps lo hi qs five four B V T S _ cnt
    u v pu du ou pv ov eq bd a b _ hb gap
  obtain ⟨_, hc, ha, ht⟩ := anchored h3 (by omega)
  change P.card = S.card+1 at hc
  change T = 2*(∏ p ∈ S, (p-1)) at ht
  have vb : V = 24*(s-1) := by unfold V; rw [qs]; exact (q_products lo).2
  have bb : B = 35*s := by unfold B; rw [qs]; exact (q_products lo).1
  have hV : 0 < V := by omega
  have bp : 0 < B := by omega
  have supp (p : ℕ) (pr : p.Prime) (pd : p ∣ v) : p ∣ B := by
    have pq : p ∈ Q := by
      rw [← hb]
      exact Nat.mem_primeFactors.mpr ⟨pr, dvd_mul_of_dvd_right pd B, (Nat.mul_pos bp pv).ne'⟩
    exact dvd_prod_of_mem (fun q => q) pq
  have pr (p : ℕ) (h : p ∈ S) : p.Prime ∧ 7 < p ∧ p ≠ s := by
    obtain ⟨ne, mem⟩ := mem_erase.mp h
    obtain ⟨prime, big⟩ := hp p mem
    have nq := disjoint_left.mp dis mem
    rw [qs] at nq
    simp only [mem_insert, mem_singleton, not_or] at nq
    exact ⟨prime, by rcases prime.eq_two_or_odd with h | h <;> omega, nq.2.2⟩
  have cap : u ≤ 3*(s-1) := by
    have co : u.Coprime (2^3) :=
      (Nat.coprime_comm.mp (Nat.prime_two.coprime_iff_not_dvd.mpr ou)).pow_right _
    apply Nat.le_of_dvd (by omega : 0 < 3*(s-1))
    apply co.dvd_of_dvd_mul_right
    rwa [show 3*(s-1)*2^3 = V by omega]
  have e : V*v = 4*(∏ p ∈ S, (p-1))*u := by rw [eq,ht]; ring
  have run := checked ⟨s,hi⟩ ⟨S.card, by omega⟩
  have div : 2^(S.card+2) ∣ 24*(s-1) := by rw [hc, vb] at cnt; exact cnt
  change test s S.card = true at run
  unfold test at run
  rw [if_pos ⟨ps, lo, by omega, div, fun h => five (by omega),
    fun h => four (by omega)⟩, ← bb, ← vb] at run
  unfold a b at gap ⊢
  rw [ha] at gap ⊢
  exact sound pr supp hV pu du ou cap pv ov e gap bd S.card 7 ∅ S
    (by simp [S]) (by simp) (fun p h => (pr p h).2.1) rfl (by simpa using run)
