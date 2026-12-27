import OMAReductions.R_oeis_a222603_R2

/-!
# A bounded factor sieve for the displacement budget in OEIS A222603

Source: https://oeis.org/A222603 and the first hypothesis of reduction R2.
The sieve argument uses the practical-component idea of the Stewart–Sierpiński
criterion (see A. Weingartner, "Integers with large practical component",
Section 2, https://doi.org/10.5486/PMD.2015.7259).

H1 is proved below. For an even nonpractical integer n below 6k², take the
largest practical divisor 2a and write n = 2a u. Every prime factor of u
exceeds σ(2a)+1, hence exceeds 4a. In particular a < k. The obstruction
comes from a prime cofactor unless 32a³ < n. Conversely even a divisor
which is not assumed practical certifies failure through this gap.
Requiring a practical prefix makes this decomposition unique (component).

H2 is the remaining covering problem, using only elementary arithmetic.
In each row p, a position j is covered when at least one of p+2j and
p+2-2j has the indicated factor obstruction. The first uncovered position,
multiplied by two, is precisely the displacement of the least valid pair.
The threshold lemma eliminates the common allowance and the individual
extras without losing anything at ties or on sets with fewer than k rows.
Theorem equivalence proves both directions for the eventual bound.
-/

namespace OMA.R_oeis_a222603_R2_H1_R1

open OMA.S_oeis_a222603 (IsPractical h)
open OMA.R_oeis_a222603_R2 (twice two step)
open Finset

def H1 : Prop := ∀ k n : ℕ, 2 ≤ n → n < 6*k^2 →
    (¬ IsPractical n ↔ ¬ 2 ∣ n ∨ ∃ a u : ℕ, a < k ∧ n = 2*a*u ∧ 1 < u ∧
      (2*a).divisors.sum id + 1 < u.minFac ∧ 8*a^2 < n ∧
      (Nat.Prime u ∨ 32*a^3 < n))

def H2 : Prop := ∃ K, ∀ k : ℕ, K ≤ k →
    let B := fun n : ℕ => ∃ a u : ℕ, a < k ∧ n = 2*a*u ∧ 1 < u ∧
      (2*a).divisors.sum id + 1 < u.minFac ∧ 8*a^2 < n ∧
      (Nat.Prime u ∨ 32*a^3 < n)
    ∀ S ⊆ Ico (k^2) (3*k^2), S.card ≤ k → (∀ p ∈ S, 2 ∣ p ∧ ¬ B p) →
      ∀ r : ℕ → ℕ, (∀ p ∈ S, 2*r p ≤ p ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ r p → B (p+2*j) ∨ B (p+2-2*j)) →
        (∑ p ∈ S, 2*(r p+1)) < k^2

lemma part_le {s : Finset ℕ} {a : ℕ} (ha : a ∈ s) : a ≤ s.sum id :=
  single_le_sum (f := id) (fun _ _ => Nat.zero_le _) ha

/-- Coverage through the largest coin already gives coverage through the total. -/
lemma extend (s : Finset ℕ)
    (cover : ∀ x ∈ s, ∀ m ≤ x, ∃ t : Finset ℕ, t ⊆ s ∧ t.sum id = m) :
    ∀ m ≤ s.sum id, ∃ t : Finset ℕ, t ⊆ s ∧ t.sum id = m := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert x s h ih =>
    have hx : x ∉ s := fun a => lt_irrefl x (h x a)
    intro m hm
    by_cases l : m ≤ x
    · exact cover x (mem_insert_self _ _) m l
    have prev : ∀ y ∈ s, ∀ b ≤ y, ∃ t : Finset ℕ, t ⊆ s ∧ t.sum id = b := by
      intro y hy b hb
      obtain ⟨t,st,eq⟩ := cover y (mem_insert_of_mem hy) b hb
      refine ⟨t,fun z hz => ?_,eq⟩
      rcases mem_insert.mp (st hz) with rfl|a
      · have := part_le hz
        have := h y hy
        omega
      exact a
    rw [sum_insert hx, id_eq] at hm
    obtain ⟨t,st,eq⟩ := ih prev (m-x) (Nat.sub_le_iff_le_add.mpr (by rw [add_comm]; exact hm))
    refine ⟨insert x t,insert_subset (mem_insert_self _ _) (st.trans (subset_insert _ _)),?_⟩
    rw [sum_insert (fun a => hx (st a)),id_eq,eq]
    omega

lemma grow {d b : ℕ} (hd : IsPractical d) (hb : 0 < b)
    (lim : b ≤ d.divisors.sum id + 1) : IsPractical (d*b) := by
  have pd := hd.1
  have pos : 0 < d*b := by positivity
  refine ⟨pos,fun m hm => ?_⟩
  have q : m/b ≤ d := by
    apply Nat.le_of_mul_le_mul_right _ hb
    exact (Nat.div_mul_le_self m b).trans hm
  have r := Nat.mod_lt m hb
  obtain ⟨s,hs,es⟩ := hd.2 _ q
  obtain ⟨t,ht,et⟩ := extend d.divisors
    (fun x hx m h => hd.2 _ (h.trans (Nat.le_of_dvd pd (Nat.mem_divisors.mp hx).1)))
    (m%b) (by omega)
  let v := s.image (fun i => b*i)
  have sub : v ⊆ (d*b).divisors := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    rw [mul_comm b i]
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.mem_divisors.mp (hs hi)).1 (dvd_refl b),pos.ne'⟩
  have sub' : t ⊆ (d*b).divisors := by
    intro a ha
    exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.mem_divisors.mp (ht ha)).1 _,pos.ne'⟩
  have dis : Disjoint t v := by
    refine disjoint_left.mpr ?_
    intro a ha hv
    have bound := part_le ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    have pi := Nat.pos_of_mem_divisors (hs hi)
    have := Nat.mul_le_mul_left b pi
    omega
  have es' : v.sum id = b*(m/b) := by
    unfold v
    rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hb h),← es, mul_sum]
    rfl
  exact ⟨t ∪ v,union_subset sub' sub,by rw [sum_union dis,es',et,Nat.mod_add_div]⟩

lemma abundance {d : ℕ} (hd : IsPractical d) : 2*d ≤ d.divisors.sum id + 1 := by
  have pos := hd.1
  obtain ⟨s,hs,es⟩ := hd.2 (d-1) (by omega)
  have out : d ∉ s := fun h => by have := part_le h; omega
  have sub := insert_subset (Nat.mem_divisors_self d pos.ne') hs
  have bound : (insert d s).sum id ≤ d.divisors.sum id := sum_le_sum_of_subset sub
  rw [sum_insert out,id_eq] at bound
  change d + s.sum id ≤ d.divisors.sum id at bound
  omega

lemma obstruct {d u : ℕ} (hu : 1 < u) (gap : d.divisors.sum id + 1 < u.minFac) :
    ¬ IsPractical (d*u) := by
  intro hp
  have pd : 0 < d := Nat.pos_of_mul_pos_right hp.1
  have lim := (Nat.minFac_le (by omega : 0 < u)).trans (Nat.le_mul_of_pos_left u pd)
  obtain ⟨s,hs,es⟩ := hp.2 _ (gap.le.trans lim)
  have sub : s ⊆ d.divisors := by
    intro a ha
    have pos := Nat.pos_of_mem_divisors (hs ha)
    have cop : a.Coprime u := by
      apply Nat.coprime_of_dvd
      intro p prime pa pu
      have := Nat.minFac_le_of_dvd prime.two_le pu
      have := Nat.le_of_dvd pos pa
      have := part_le ha
      omega
    exact Nat.mem_divisors.mpr ⟨cop.dvd_of_dvd_mul_right (Nat.mem_divisors.mp (hs ha)).1,pd.ne'⟩
  have bad : s.sum id ≤ d.divisors.sum id := sum_le_sum_of_subset sub
  omega

lemma even_practical {n : ℕ} (hn : 2 ≤ n) (hp : IsPractical n) : 2 ∣ n := by
  by_contra odd
  have h : 2 < n.minFac := by
    have := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
    have dv := Nat.minFac_dvd n
    by_contra! le
    exact odd ((show n.minFac = 2 by omega) ▸ dv)
  have gap : (1:ℕ).divisors.sum id + 1 < n.minFac := by simpa using h
  exact obstruct hn gap (by simpa using hp)

/-- Every practical divisor divides the prefix in any obstructing factorization. -/
lemma dvd_prefix {d u m : ℕ} (hd : 0 < d) (gap : d.divisors.sum id + 1 < u.minFac)
    (hm : IsPractical m) (div : m ∣ d*u) : m ∣ d := by
  obtain ⟨x,y,hx,hy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul div
  have py : 0 < y := Nat.pos_of_mul_pos_left hm.1
  by_cases one : y = 1
  · simpa [one] using hx
  have two : 2 ≤ y := by omega
  have sub : x.divisors ⊆ d.divisors := fun i hi =>
    Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hi).1 hx,hd.ne'⟩
  have le : x.divisors.sum id ≤ d.divisors.sum id := sum_le_sum_of_subset sub
  have rough := Nat.minFac_le_of_dvd (Nat.minFac_prime one).two_le
    (dvd_trans (Nat.minFac_dvd y) hy)
  exact False.elim (obstruct two (by omega : x.divisors.sum id + 1 < y.minFac) hm)

/-- Restricting to practical prefixes makes the obstruction classes disjoint. -/
theorem component {n : ℕ} (hn : 0 < n) (bad : ¬ IsPractical n) :
    ∃! d : ℕ, IsPractical d ∧ ∃ u, n = d*u ∧ 1 < u ∧ d.divisors.sum id + 1 < u.minFac := by
  classical
  have one : IsPractical 1 := by
    refine ⟨by decide,fun m hm => ?_⟩
    interval_cases m
    · exact ⟨∅,empty_subset _,rfl⟩
    exact ⟨{1},by simp,by simp⟩
  let D := n.divisors.filter IsPractical
  have init : 1 ∈ D := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩,one⟩
  obtain ⟨d,hd,maxi⟩ := exists_max_image D id ⟨1,init⟩
  obtain ⟨dvd,pr⟩ := mem_filter.mp hd
  have pd := pr.1
  obtain ⟨u,eq⟩ := (Nat.mem_divisors.mp dvd).1
  have hu : 1 < u := by
    by_contra! le
    interval_cases u
    · simp [eq] at hn
    · exact bad (by simpa [eq] using pr)
  have gap : d.divisors.sum id + 1 < u.minFac := by
    by_contra! le
    have p := Nat.minFac_prime (show u ≠ 1 by omega)
    have better : d*u.minFac ∈ D := by
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_,hn.ne'⟩,grow pr p.pos le⟩
      rw [eq]
      exact mul_dvd_mul (dvd_refl d) (Nat.minFac_dvd u)
    have h : d*u.minFac ≤ d := maxi _ better
    have := Nat.mul_le_mul_left d p.two_le
    omega
  refine ⟨d,⟨pr,u,eq,hu,gap⟩,?_⟩
  rintro m ⟨pm,v,ev,_,gv⟩
  apply Nat.dvd_antisymm
  · exact dvd_prefix pd gap pm (by rw [← eq,ev]; exact dvd_mul_right _ _)
  · exact dvd_prefix pm.1 gv pr (by rw [← ev,eq]; exact dvd_mul_right _ _)

theorem sieve : H1 := by
  classical
  intro k n hn2 top
  have hn : 0 < n := by omega
  refine ⟨fun bad => ?_, ?_⟩
  · by_cases odd : 2 ∣ n
    swap
    · exact Or.inl odd
    right
    obtain ⟨d,⟨pr,u,eq,hu,gap⟩,_⟩ := component hn bad
    have pd := pr.1
    have gap' := lt_of_le_of_lt (abundance pr) gap
    have ed : 2 ∣ d := by
      rcases Nat.prime_two.dvd_mul.mp (eq ▸ odd : 2 ∣ d*u) with h|h
      · exact h
      have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) h
      omega
    obtain ⟨a,rfl⟩ := ed
    have pa : 0 < a := by omega
    have small : 4*a < u.minFac := by omega
    have sq : 8*a^2 < n := by
      rw [eq]
      nlinarith only [Nat.mul_lt_mul_of_pos_left (small.trans_le (Nat.minFac_le (by omega))) pa]
    have ak : a < k := by
      by_contra! le
      nlinarith only [sq,top,Nat.mul_le_mul le le]
    refine ⟨a,u,ak,eq,hu,gap,sq,?_⟩
    by_cases prime : u.Prime
    · exact Or.inl prime
    right
    have sqle := Nat.minFac_sq_le_self (show 0 < u by omega) prime
    have large : 16*a^2 < u := by
      nlinarith only [sqle, Nat.mul_lt_mul_of_pos_left small (by omega : 0 < u.minFac),
        Nat.mul_lt_mul_of_pos_left small pa]
    rw [eq]
    nlinarith only [Nat.mul_lt_mul_of_pos_left large pa]
  · rintro (odd|⟨a,u,_,rfl,hu,gap,_⟩)
    · exact fun hp => odd (even_practical hn2 hp)
    · exact obstruct hu gap

/-- The least threshold with at most k strict exceedances is optimal.
Fill out the strict exceedances using ties when the threshold is positive. -/
lemma threshold (V : Finset ℕ) (w : ℕ → ℕ) (k : ℕ) :
    ∃ t : ℕ, ∃ S ⊆ V, S.card ≤ k ∧
      k*t + (∑ p ∈ V, (w p - t)) = ∑ p ∈ S, w p := by
  classical
  let A := fun t => V.filter (fun p => t < w p)
  have ex : ∃ t, (A t).card ≤ k := by
    refine ⟨V.sum w,?_⟩
    have emp : A (V.sum w) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨h,lt⟩ := mem_filter.mp hp
      exact lt.not_ge (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) h)
    simp [emp]
  let t := Nat.find ex
  have size : (A t).card ≤ k := Nat.find_spec ex
  have aux : ∃ S, A t ⊆ S ∧ S ⊆ V ∧ S.card ≤ k ∧
      k*t = S.card*t ∧ ∀ p ∈ S, t ≤ w p := by
    by_cases z : t = 0
    · refine ⟨A t,Subset.rfl,filter_subset _ _,size,by simp [z],?_⟩
      exact fun p hp => (mem_filter.mp hp).2.le
    have gt : k < (A (t-1)).card :=
      lt_of_not_ge (Nat.find_min ex (show t-1 < t by omega))
    have sub : A t ⊆ A (t-1) := by
      intro p hp
      obtain ⟨i,j⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨i,lt_of_le_of_lt (Nat.sub_le _ _) j⟩
    obtain ⟨S,lo,hi,c⟩ := exists_subsuperset_card_eq sub size gt.le
    refine ⟨S,lo,hi.trans (filter_subset _ _),c.le,by rw [c],?_⟩
    intro p hp
    have h : t-1 < w p := (mem_filter.mp (hi hp)).2
    omega
  obtain ⟨S,lo,hi,c,eq,b⟩ := aux
  refine ⟨t,S,hi,c,?_⟩
  have restrict : (∑ p ∈ V, (w p - t)) = ∑ p ∈ S, (w p - t) := by
    symm
    apply sum_subset hi
    intro p hp out
    exact Nat.sub_eq_zero_of_le (le_of_not_gt (fun h => out (lo (mem_filter.mpr ⟨hp,h⟩))))
  have total : S.card*t = ∑ _p ∈ S, t := by simp
  rw [eq,restrict,total,← sum_add_distrib]
  exact sum_congr rfl fun p hp => Nat.add_sub_of_le (b p hp)

lemma budget {V S : Finset ℕ} {k t : ℕ} {e w : ℕ → ℕ}
    (sub : S ⊆ V) (c : S.card ≤ k) (lim : ∀ p ∈ S, w p ≤ t + e p) :
    (∑ p ∈ S, w p) ≤ k*t + ∑ p ∈ V, e p := by
  apply (sum_le_sum lim).trans
  rw [sum_add_distrib,sum_const,smul_eq_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right t c) (sum_le_sum_of_subset sub)

lemma partner {p : ℕ} (hp : IsPractical p) :
    ∃ y, IsPractical y ∧ h p + y = 2*(p+1) := by
  have pos := hp.1
  let C := {u | p < u ∧ IsPractical u ∧ ∃ v, IsPractical v ∧ u+v = 2*(p+1)}
  have witness : 2*p ∈ C := ⟨by omega,twice hp,2,two,by omega⟩
  have found : h p ∈ C := Nat.sInf_mem ⟨_,witness⟩
  exact found.2.2

lemma displacement {p : ℕ} (hp : IsPractical p) (low : 2 ≤ p) :
    2 ≤ h p - p ∧ h p - p ≤ p ∧ 2 ∣ h p - p := by
  obtain ⟨lt,pr,le⟩ := step hp
  have := even_practical low hp
  have := even_practical (by omega : 2 ≤ h p) pr
  omega

lemma blocked {k p r : ℕ} {B : ℕ → Prop}
    (test : ∀ n, 2 ≤ n → n < 6*k^2 → (¬ IsPractical n ↔ ¬ 2 ∣ n ∨ B n))
    (hp : IsPractical p) (low : 2 ≤ p) (high : p < 3*k^2) (hr : 2*r ≤ p) :
    2*(r+1) ≤ h p - p ↔
      ∀ j : ℕ, 1 ≤ j → j ≤ r → B (p+2*j) ∨ B (p+2-2*j) := by
  have ep := even_practical low hp
  constructor
  · intro big j hj jr
    by_contra! clear
    have x : IsPractical (p+2*j) := by
      by_contra bad
      exact ((test _ (by omega) (by omega)).mp bad).elim
        (fun odd => odd (by omega)) clear.1
    have y : IsPractical (p+2-2*j) := by
      by_contra bad
      exact ((test _ (by omega) (by omega)).mp bad).elim
        (fun odd => odd (by omega)) clear.2
    have := (OMA.R_oeis_a222603_R2.compare (p := p) x y (by omega)).2.2
    omega
  · intro cover
    obtain ⟨a,_,j,eq⟩ := displacement hp low
    obtain ⟨l,pr,b⟩ := step hp
    obtain ⟨y,py,sum⟩ := partner hp
    by_contra! small
    rcases cover j (by omega) (by omega) with left|right
    · rw [show p+2*j = h p by omega] at left
      exact (test _ (by omega) (by omega)).mpr (Or.inr left) pr
    · rw [show p+2-2*j = y by omega] at right
      exact (test _ (by omega) (by omega)).mpr (Or.inr right) py

lemma interval {k p : ℕ} (hk : 2 ≤ k) (hp : p ∈ Ico (k^2) (3*k^2)) :
    2 ≤ p ∧ p < 3*k^2 := by
  have := Nat.mul_le_mul hk hk
  rw [mem_Ico, pow_two] at hp
  rw [pow_two]
  omega

theorem sufficient : H1 → H2 → OMA.R_oeis_a222603_R2.H1 := by
  classical
  rintro test ⟨K,ok⟩
  refine ⟨max K 2,fun k hk => ?_⟩
  let V := (Ico (k^2) (3*k^2)).filter IsPractical
  let w := fun p => h p - p
  let r := fun p => w p / 2 - 1
  obtain ⟨t,S,sub,card,eq⟩ := threshold V w k
  have sub' : S ⊆ Ico (k^2) (3*k^2) := sub.trans (filter_subset _ _)
  have size (p) (hp : p ∈ S) : 2 ≤ p ∧ p < 3*k^2 := interval (by omega) (sub' hp)
  have good (p) (hp : p ∈ S) : IsPractical p := (mem_filter.mp (sub hp)).2
  have width (p) (hp : p ∈ S) : 2*r p ≤ p ∧ 2*(r p+1) = w p := by
    have := displacement (good p hp) (size p hp).1
    unfold r w
    omega
  refine ⟨t,fun p => w p - t,?_,?_⟩
  · change k*t + (∑ p ∈ V, (w p - t)) < k^2
    rw [eq, sum_congr rfl (fun p hp => (width p hp).2.symm)]
    apply ok k (by omega) S sub' card _ r
    · intro p hp
      obtain ⟨lo,hi⟩ := size p hp
      refine ⟨(width p hp).1,?_⟩
      rw [← blocked (test k) (good p hp) lo hi (width p hp).1]
      exact (width p hp).2.le
    · intro p hp
      obtain ⟨lo,hi⟩ := size p hp
      refine ⟨even_practical lo (good p hp),fun bad => ?_⟩
      exact (test k p lo (by omega)).mpr (Or.inr bad) (good p hp)
  · intro p hp
    have pr : IsPractical p := (mem_filter.mp hp).2
    obtain ⟨lt,hp',_⟩ := step pr
    obtain ⟨y,hy,sum⟩ := partner pr
    refine ⟨h p,y,hp',hy,sum,?_,?_⟩ <;> dsimp only [w] <;> omega

theorem necessary : OMA.R_oeis_a222603_R2.H1 → H2 := by
  classical
  rintro ⟨K,lim⟩
  refine ⟨max K 2,?_⟩
  intro k hk B S sub c clear r cover
  let V := (Ico (k^2) (3*k^2)).filter IsPractical
  have size (p) (hp : p ∈ S) : 2 ≤ p ∧ p < 3*k^2 := interval (by omega) (sub hp)
  have good (p) (hp : p ∈ S) : IsPractical p := by
    obtain ⟨lo,hi⟩ := size p hp
    by_contra bad
    exact ((sieve k p lo (by omega)).mp bad).elim
      (fun odd => odd (clear p hp).1) (clear p hp).2
  have inside : S ⊆ V := fun p hp => mem_filter.mpr ⟨sub hp,good p hp⟩
  obtain ⟨t,e,cost,pairs⟩ := lim k (by omega)
  apply lt_of_le_of_lt (budget (w := fun p => 2*(r p+1)) inside c ?_) cost
  intro p hp
  obtain ⟨lo,hi⟩ := size p hp
  obtain ⟨rad,all⟩ := cover p hp
  have low := (blocked (sieve k) (good p hp) lo hi rad).mpr all
  obtain ⟨x,y,px,py,eq,xl,yl⟩ := pairs p (inside hp)
  have := (OMA.R_oeis_a222603_R2.compare (p := p) px py eq).2.2
  omega

theorem equivalence : OMA.R_oeis_a222603_R2.H1 ↔ H2 :=
  ⟨necessary,sufficient sieve⟩

theorem main : H1 → H2 → OMA.R_oeis_a222603_R2.H1 := sufficient


end OMA.R_oeis_a222603_R2_H1_R1
