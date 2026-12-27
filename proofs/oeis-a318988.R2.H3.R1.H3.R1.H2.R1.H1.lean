import OMAReductions.R_oeis_a318988_R2_H3_R1_H3_R1_H2_R1

/-!
Three primes on the left in @AvPrince26's A318988 reduction.
The divisibility filter adapts my certificate for the opposite orientation.
Here a naive interval search would visit over a million candidates. Instead
enumerate possible predecessors by extending divisors of T by powers of
5, 7 and s. At the final prime, the gap of one determines two quotients
for each of the four possible values of v.
-/

namespace ThreeLeft
open Finset

private def stretch (c p : ℕ) : ℕ → ℕ → List ℕ
  | 0, d => [d]
  | k+1, d => bif Nat.ble d c then d :: stretch c p k (d*p) else []

private def extend (c : ℕ) (l : List ℕ) (p : ℕ) : List ℕ := l.flatMap (stretch c p 19)

private def pool (s c : ℕ) : List ℕ :=
  let T := 24*(s-1)
  let core := (List.range (T+1)).filter fun i => T % i == 0
  (((extend c (extend c (extend c core 5) 7) s).map (·+1)).filter fun z =>
    Nat.ble z c && Nat.ble (s+1) z && z%2 == 1 && z%3 != 0 && z%5 != 0 && z%7 != 0 &&
    (Nat.ble z 31 || (z%11 != 0 && z%13 != 0 && z%17 != 0 && z%19 != 0 && z%23 != 0 && z%29 != 0 && z%31 != 0)))

private def bucket (n : ℕ) : ℕ :=
  if n ≤ 256 then 256 else if n ≤ 2048 then 2048 else if n ≤ 16384 then 16384 else 2^19

-- Use a fixed cap in each branch so the kernel shares a list across prefixes.
private def candidates (s h : ℕ) : List ℕ :=
  if h ≤ 256 then pool s 256 else if h ≤ 2048 then pool s 2048 else
  if h ≤ 16384 then pool s 16384 else pool s (2^19)

private def possible (B T d : ℕ) : Bool :=
  Nat.ble (2^64+1) d || (T * B^64 % d == 0)

private def finish (B T x t v z : ℕ) : Bool :=
  let u := t * (z-1) * v / T
  let a := B*u
  let b := 3 * (x*z) * v
  bif T*u == t * (z-1) * v && u % 2 == 1 && possible B 1 u &&
      (b == 2*a+1 || b+1 == 2*a) then
    decide (a = 2275 ∧ b = 4551)
  else true

private def search (s B T : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | r+1, lo, x, t =>
    let M := 2*B*t
    let L := 3*T*x
    if L < M then
      if r = 0 then
        [1,3,9,27].all fun v =>
          finish B T x t v ((M*v+T)/((M-L)*v)) &&
          finish B T x t v ((M*v-T)/((M-L)*v))
      else
        let hi := ((r+1)*M+L)/(M-L)
        decide (hi ≤ 2^19) && (candidates s hi).all fun z =>
          bif Nat.ble (lo+1) z && Nat.ble z hi && possible B T (t*(z-1)*2^r) then
            search s B T r z (x*z) (t*(z-1))
          else true
    else true

private def test (s r : ℕ) : Bool :=
  if s.Prime ∧ 7 < s ∧ 2 ≤ r ∧ 2^r ∣ 24*(s-1) ∧
      (6 ≤ r → s = 17) ∧ (5 ≤ r → s = 13 ∨ s = 17 ∨ s = 29) then
    search s (35*s) (24*(s-1)) r s 1 1
  else true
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
  · simp only [possible, Nat.ble_eq_true_of_le h, Bool.true_or]
  · have := Nat.mod_eq_zero_of_dvd (compress supp 64 d pos hd (by omega))
    simp [possible, this]

private theorem stretch_mem {c p d i k : ℕ} (hp : 0 < p) (ik : i ≤ k)
    (bound : d*p^i ≤ c) : d*p^i ∈ stretch c p k d := by
  induction k generalizing i d with
  | zero =>
    have : i = 0 := by omega
    simp [stretch, this]
  | succ k ih =>
    have le : d ≤ c := (Nat.le_mul_of_pos_right d (pow_pos hp i)).trans bound
    rw [stretch, Nat.ble_eq_true_of_le le]
    cases i with
    | zero => simp
    | succ i =>
      rw [pow_succ', ← mul_assoc] at bound ⊢
      exact List.mem_cons_of_mem _ (ih (by omega) bound)

private theorem extend_mem {c p N : ℕ} {l : List ℕ}
    (hp : p.Prime) (prev : ∀ a : ℕ, a ∣ N → a ≤ c → a ∈ l)
    (d : ℕ) (hd : d ∣ N*p^19) (le : d ≤ c) : d ∈ extend c l p := by
  obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp hd
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp hb
  exact List.mem_flatMap.mpr ⟨a, prev a ha
    ((Nat.le_mul_of_pos_right a (pow_pos hp.pos i)).trans le), stretch_mem hp.pos hi le⟩

private theorem pool_mem {s B T u z h : ℕ} (ps : s.Prime) (large : 7 < s)
    (bb : B = 35*s) (tt : T = 24*(s-1))
    (supp : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ B)
    (zp : z.Prime) (big : s < z) (zd : z-1 ∣ T*u)
    (le : z ≤ h) (cap : h ≤ 2^19) : z ∈ candidates s h := by
  rw [show candidates s h = pool s (bucket h) by unfold candidates bucket; split_ifs <;> rfl]
  have hc : z ≤ bucket h := by unfold bucket; split_ifs <;> omega
  have dv := compress supp 19 (z-1) (by omega) zd (by omega)
  rw [bb, show 35*s = 5*7*s by ring, mul_pow, mul_pow, ← mul_assoc, ← mul_assoc] at dv
  have core (d : ℕ) (hd : d ∣ T) (_ : d ≤ bucket h) :
      d ∈ (List.range (T+1)).filter (fun i => T % i == 0) := by
    exact List.mem_filter.mpr ⟨List.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hd)), beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd)⟩
  have mem := extend_mem ps (extend_mem (by decide : Nat.Prime 7)
    (extend_mem (by decide : Nat.Prime 5) core)) (z-1) dv (by omega)
  have rem (n : ℕ) (hn : 1 < n) (nz : n < z) : z%n ≠ 0 := by
    intro e
    have := zp.eq_one_or_self_of_dvd n (Nat.dvd_of_mod_eq_zero e)
    omega
  have parity : z%2 = 1 := by rcases zp.eq_two_or_odd with h|h <;> omega
  unfold pool
  rw [← tt]
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨z-1,mem,by omega⟩, ?_⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, bne_iff_ne, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨hc, big⟩, parity⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact rem 3 (by decide) (by omega)
  · exact rem 5 (by decide) (by omega)
  · exact rem 7 (by decide) (by omega)
  · by_cases h : z ≤ 31
    · exact Or.inl h
    · right
      repeat' first | constructor | exact rem _ (by decide) (by omega)

private def result (a b : ℕ) : Prop := a = 2275 ∧ b = 4551

private theorem finish_ok {u B T x t v z : ℕ}
    (supp : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ B)
    (hT : 0 < T) (pu : 0 < u) (ou : ¬ 2 ∣ u)
    (eq : T*u = t*(z-1)*v)
    (gap : 3*(x*z)*v = 2*(B*u)+1 ∨ 3*(x*z)*v+1 = 2*(B*u))
    (pass : finish B T x t v z = true) : result (B*u) (3*(x*z)*v) := by
  have good : possible B 1 u = true := possible_ok supp pu (by simp)
  have parity : u % 2 = 1 := by omega
  have div : t*(z-1)*v / T = u := by rw [← eq, Nat.mul_div_cancel_left _ hT]
  simp only [finish, div] at pass
  have ok : (T*u == t*(z-1)*v && u % 2 == 1 && possible B 1 u &&
      (3*(x*z)*v == 2*(B*u)+1 || 3*(x*z)*v+1 == 2*(B*u))) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    exact ⟨⟨⟨eq,parity⟩,good⟩,gap⟩
  rw [ok] at pass
  unfold result
  exact of_decide_eq_true pass

private theorem even_prod (R : Finset ℕ)
    (pr : ∀ p ∈ R, p.Prime ∧ 7 < p) :
    2^R.card ∣ ∏ p ∈ R, (p-1) := by
  rw [← Finset.prod_const]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  obtain ⟨prime, big⟩ := pr p hp
  rcases prime.eq_two_or_odd with h | h <;> omega


private def bounds (S : Finset ℕ) (B T : ℕ) : Prop :=
  ∀ L R : Finset ℕ, S = L ∪ R → Disjoint L R → R.Nonempty →
    let M := 2*B*(∏ p ∈ L, (p-1))
    let N := 3*T*(∏ p ∈ L, p)
    N < M ∧ ∃ z ∈ R, (∀ y ∈ R, z ≤ y) ∧ (M-N)*z ≤ R.card*M + N

private theorem lastPrime {M N z t x T B u v : ℕ}
    (m : M = 2*B*t) (n : N = 3*T*x) (lt : N < M)
    (pv : 0 < v) (big : 7 < z)
    (eq : T*u = t*(z-1)*v)
    (gap : 3*(x*z)*v = 2*(B*u)+1 ∨ 3*(x*z)*v+1 = 2*(B*u)) :
    z = (M*v+T)/((M-N)*v) ∨ z = (M*v-T)/((M-N)*v) := by
  have m1 : M*v*z = 2*(B*u)*T + M*v := by
    calc
      M*v*z = M*v*(z-1)+M*v := by
        rw [Nat.mul_sub, mul_one, Nat.sub_add_cancel
          (Nat.le_mul_of_pos_right (M*v) (by omega))]
      _ = 2*B*(t*(z-1)*v)+M*v := by rw [m]; ring
      _ = _ := by rw [← eq]; ring
  have n1 : N*v*z = (3*(x*z)*v)*T := by rw [n]; ring
  have pos := Nat.mul_pos (Nat.sub_pos_of_lt lt) pv
  rcases gap with e | e
  · right
    symm
    apply Nat.div_eq_of_eq_mul_right pos
    rw [Nat.sub_mul, Nat.sub_mul, m1, n1, e, Nat.add_mul, one_mul]
    omega
  · left
    symm
    apply Nat.div_eq_of_eq_mul_right pos
    rw [Nat.sub_mul, Nat.sub_mul, m1, n1, ← e, Nat.add_mul, one_mul]
    omega

private theorem sound {s B T u v : ℕ} {S : Finset ℕ}
    (ps : s.Prime) (large : 7 < s) (bb : B = 35*s) (tt : T = 24*(s-1))
    (pr : ∀ p ∈ S, p.Prime ∧ s < p)
    (supp : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ B)
    (pu : 0 < u) (ou : ¬ 2 ∣ u) (pv : 0 < v)
    (vs : v = 1 ∨ v = 3 ∨ v = 9 ∨ v = 27)
    (eq : T*u = (∏ p ∈ S, (p-1))*v)
    (gap : 3*(∏ p ∈ S, p)*v = 2*(B*u)+1 ∨ 3*(∏ p ∈ S, p)*v+1 = 2*(B*u))
    (bd : bounds S B T)
    (m lo : ℕ) (L R : Finset ℕ) (hS : S = L ∪ R)
    (left : ∀ y ∈ L, y ≤ lo) (right : ∀ y ∈ R, lo < y)
    (hm : R.card = m)
    (pass : search s B T m lo (∏ p ∈ L, p) (∏ p ∈ L, (p-1)) = true) :
    result (B*u) (3*(∏ p ∈ S, p)*v) := by
  induction m generalizing lo L R with
  | zero => simp [search] at pass
  | succ r ih =>
    have ne : R.Nonempty := card_pos.mp (by omega)
    have dis : Disjoint L R := disjoint_left.mpr fun y yl yr =>
      (not_lt.mpr (left y yl)) (right y yr)
    obtain ⟨lt, z, hz, zm, le⟩ := bd L R hS dis ne
    rw [hm] at le
    have zlo := right z hz
    obtain ⟨zp, big⟩ := pr z (by rw [hS]; exact mem_union_right L hz)
    let x := ∏ p ∈ L, p
    let t := ∏ p ∈ L, (p-1)
    let M := 2*B*t
    let N := 3*T*x
    rw [search] at pass
    dsimp only at pass
    rw [if_pos lt] at pass
    have splitProd (f : ℕ → ℕ) :
        (∏ p ∈ S, f p) = (∏ p ∈ L, f p) * f z * ∏ p ∈ R.erase z, f p := by
      rw [hS, prod_union dis, ← prod_erase_mul R f hz]
      ac_rfl
    have hc : (R.erase z).card = r := by rw [card_erase_of_mem hz, hm]; omega
    by_cases hr : r = 0
    · have empty := card_eq_zero.mp (hc.trans hr)
      rw [if_pos hr] at pass
      have pair := List.all_eq_true.mp pass v (by simpa using vs)
      rw [splitProd (fun p => p-1), empty, prod_empty, mul_one] at eq
      rw [splitProd (fun p => p), empty, prod_empty, mul_one] at gap ⊢
      have ok : finish B T x t v z = true := by
        rcases lastPrime rfl rfl lt pv (by omega) eq gap with q | q
        · rw [q]; exact (Bool.and_eq_true_iff.mp pair).1
        · rw [q]; exact (Bool.and_eq_true_iff.mp pair).2
      exact finish_ok supp (by omega) pu ou eq gap ok
    · rw [if_neg hr] at pass
      obtain ⟨cap, all⟩ := Bool.and_eq_true_iff.mp pass
      have bound : z ≤ ((r+1)*M+N)/(M-N) := by
        apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt lt)).mpr
        rw [mul_comm]
        exact le
      have ev := even_prod (R.erase z) (by
        intro p hp
        obtain ⟨hp',b⟩ := pr p (by rw [hS]; exact mem_union_right _ (mem_of_mem_erase hp))
        exact ⟨hp',by omega⟩)
      rw [hc] at ev
      have dv : t*(z-1)*2^r ∣ T*u := by
        rw [eq, splitProd (fun p => p-1)]
        exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ ev) _
      have tp : 0 < t := Finset.prod_pos fun p hp => by
        have := (pr p (by rw [hS]; exact mem_union_left _ hp)).2
        omega
      have z1 : 0 < z-1 := by omega
      have ok := possible_ok supp (by positivity) dv
      have zd : z-1 ∣ T*u :=
        (dvd_mul_of_dvd_left (dvd_mul_left (z-1) t) _).trans dv
      have mem := pool_mem ps large bb tt supp zp big zd bound (of_decide_eq_true cap)
      have child := List.all_eq_true.mp all z mem
      rw [Nat.ble_eq_true_of_le zlo, Nat.ble_eq_true_of_le bound, ok] at child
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

-- Separate checks let the kernel reclaim its working space between cases.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem checked : ∀ s : Fin 36, ∀ r : Fin 8, test s.val r.val = true := by
  have cases : ∀ j : Fin 36, j.val.Prime → 7 < j.val →
      j.val = 11 ∨ j.val = 13 ∨ j.val = 17 ∨ j.val = 19 ∨
      j.val = 23 ∨ j.val = 29 ∨ j.val = 31 := by decide +kernel
  intro s r
  by_cases h : s.val.Prime ∧ 7 < s.val
  · rcases cases s h.1 h.2 with q|q|q|q|q|q|q <;> rw [q] <;> fin_cases r <;> decide +kernel
  · rw [test, if_neg (fun e => h ⟨e.1,e.2.1⟩)]

end ThreeLeft

open Finset ThreeLeft OMA.R_oeis_a318988_R2_H3_R1_H3_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a318988_R2_H3_R1_H3_R1_H2_R1.H1 := by
  intro P Q hp hq dis h3 pc bot top s ps lo hi pp qs seven six T V _ cnt _ step
    u v pu pv ou ov du dv eq _ _ vs a b ha _ gap
  let S := Q.erase 3
  let B := ∏ p ∈ P, p
  obtain ⟨_, hc, hb, hv⟩ := anchored h3 (by omega)
  change Q.card = S.card+1 at hc
  change V = 2*(∏ p ∈ S, (p-1)) at hv
  have tt : T = 24*(s-1) := by unfold T; rw [pp]; exact (q_products lo).2
  have bb : B = 35*s := by unfold B; rw [pp]; exact (q_products lo).1
  have bp : 0 < B := by omega
  have supp (p : ℕ) (pr : p.Prime) (pd : p ∣ u) : p ∣ B := by
    have pq : p ∈ P := by
      rw [← ha]
      exact Nat.mem_primeFactors.mpr ⟨pr, dvd_mul_of_dvd_right pd B, (Nat.mul_pos bp pu).ne'⟩
    exact dvd_prod_of_mem (fun q => q) pq
  have pr (p : ℕ) (h : p ∈ S) : p.Prime ∧ s < p := by
    obtain ⟨ne, mem⟩ := mem_erase.mp h
    exact ⟨(hq p mem).1, (qs p mem).resolve_left ne⟩
  have bd : bounds S B T := by
    intro L R hS dl nr
    have sub : insert 3 L ⊆ Q := by
      intro q hq
      rcases mem_insert.mp hq with rfl | mem
      · exact h3
      · have : q ∈ S := by rw [hS]; exact mem_union_left _ mem
        exact mem_of_mem_erase this
    have diff : Q \ insert 3 L = R := by
      ext q
      have hh : q ∈ Q.erase 3 ↔ q ∈ L ∨ q ∈ R := by rw [show Q.erase 3 = L ∪ R from hS, mem_union]
      simp only [mem_erase] at hh
      simp only [mem_sdiff,mem_insert]
      have no : q ∈ L → q ∉ R := fun hl => disjoint_left.mp dl hl
      constructor
      · rintro ⟨mem, h⟩
        exact (hh.mp ⟨fun e => h (Or.inl e),mem⟩).resolve_left (fun hl => h (Or.inr hl))
      · intro hr
        obtain ⟨ne, mem⟩ := hh.mpr (Or.inr hr)
        exact ⟨mem, fun h => h.elim ne (fun hl => no hl hr)⟩
    have ne : insert 3 L ≠ Q := by
      intro e
      rw [e, sdiff_self] at diff
      exact nr.ne_empty diff.symm
    have nl : 3 ∉ L := by
      intro mem
      have : 3 ∈ S := by rw [hS]; exact mem_union_left _ mem
      exact notMem_erase 3 Q this
    have rule := step P (Subset.refl _) _ sub (mem_insert_self _ _) (Or.inr ne)
    dsimp only at rule ⊢
    rw [sdiff_self, diff, prod_insert nl, prod_insert nl] at rule
    rcases rule with ⟨_, z, hz, _⟩ | h
    · exact (notMem_empty _ hz).elim
    · rw [show 3*(∏ q ∈ L, q)*T = 3*T*(∏ q ∈ L, q) by ring,
          show B*((3-1)*(∏ q ∈ L, (q-1))) = 2*B*(∏ q ∈ L, (q-1)) by ring] at h
      exact h
  have e : T*u = (∏ p ∈ S, (p-1))*v := by
    rw [hv, mul_assoc] at eq
    exact (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) eq).symm
  have run := checked ⟨s,hi⟩ ⟨S.card, by omega⟩
  have div : 2^S.card ∣ 24*(s-1) := by
    rw [hc, pow_succ', tt] at cnt
    exact Nat.dvd_of_mul_dvd_mul_left (by decide) cnt
  change test s S.card = true at run
  rw [test, if_pos ⟨ps, lo, by omega, div, fun h => seven (by omega),
    fun h => six (by omega)⟩, ← bb, ← tt] at run
  unfold a b at gap ⊢
  rw [hb] at gap ⊢
  exact sound ps lo bb tt pr supp pu ou pv vs e gap bd S.card s ∅ S
    (by simp [S]) (by simp) (fun p h => (pr p h).2) rfl (by simpa using run)
