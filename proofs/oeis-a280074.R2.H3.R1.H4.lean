import OMAReductions.R_oeis_a280074_R2_H3_R1

-- Step oeis-a280074.R2.H3.R1.H4: hypothesis H4 of reduction oeis-a280074.R2.H3.R1
-- Credit: @Cameron-Lyons
-- H4 := ∀ e : ℕ, 6 ≤ e → e ≤ 7 →   ∀ (p : Fin 3 → ℕ) (f : Fin 3 → Fin 8),     StrictMono p → Function.Injective f →     (∀ i, (p i).Prime ∧ ![13,17,19] i ≤ p i ∧ 4 * p i ^ e ≤ 15629706728408103441375) →     ∀ co : (List.finRange 3).Pairwise (Function.onFun Nat.Coprime (fun i => p i ^ e)),     ∀ l : ℕ, l < (if e = 6 then 3 else 1) →     let z := (Nat.chineseRemainderOfList (fun i => p i ^ e - (f i).val)       (fun i => p i ^ e) (List.finRange 3) co).val     let x := z + (∏ i, p i ^ e) * l     1 ≤ x → x < 15629706728408103441368 →     (∀ i, (x + (f i).val).factorization (p i) = e) →     (∀ j : Fin 8, 2 ∈ sig (x + j.val) ∧ e ∈ sig (x + j.val)) →     ∃ j : ℕ, j < 8 ∧ sig (x+j) ≠ sig x

/-!
# Excluding runs of eight for every order at least six

Sources and credits
* OEIS A280074 and A034173. Statement by Sudharsan Rajendiran.
* @wzwzwz9394 found the mixed run. @ddanila's R2 supplies member and near.
* @William7743's refinement of R2 supplies sorted, lower and cap.
  See https://github.com/lefttosolve2/open-math-agents/blob/b883b14e1b67d361e282ea1603be67cb9847f55c/reductions/oeis-a280074.R2.H3.R1.lean

Only sixth powers are needed here. Two large bases are impossible by a gap
test. In the complementary case the seven smallest prime bases lie below
107. The largest three of these seven give short progressions. Check that
two additional bases at least 5 can never be present on those progressions.
-/
namespace RunEight
open OMA.S_oeis_a280074
open OMA.R_oeis_a280074_R2 OMA.R_oeis_a280074_R2_H3_R1

def capN : ℕ := 15629706728408103441375

-- The returned value is only a hint. The test checks the inverse equation itself.
def hint (p q : ℕ) : ℕ :=
  let M := q^6
  let lift := fun t : ℕ => (t * (2 + M - (t*p)%M)) % M
  let x := p^(q-2)%q
  let y := lift (lift (lift x))
  y^6 % M

def firstSeven : List ℕ := [1,2,3,4,5,6,7]

def apart (p q : ℕ) : Bool :=
  let A := p^6
  let B := q^6
  let u := hint p q
  decide (A*u%B = 1) && firstSeven.all fun d =>
    let r := u*d%B
    decide (capN < A*r ∧ capN < A*(B-r))

def divisors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
def sieve (p : ℕ) : Bool := divisors.all fun d => decide (p%d ≠ 0)
def large : List ℕ := (List.range' 107 (4000-107)).filter sieve
def band (l h : ℕ) : Bool :=
  ((List.range' l (h-l)).filter sieve).all fun q =>
    large.all fun p => decide (q ≤ p) || apart p q

def minor : List ℕ :=
  [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103]

def close (z p : ℕ) : Bool :=
  decide (¬ (7 < z%(p^6) ∧ z%(p^6) + 7 < p^6))

def offsets (m : ℕ) : List ℕ :=
  firstSeven ++ firstSeven.map (fun d => m-d)

end RunEight

namespace RunEight

def few (a z : ℕ) : Bool :=
  decide (((minor.filter (fun r => decide (r < a))).filter (close z)).length ≤ 1)

def pathOk (a D z : ℕ) : Bool :=
  decide (capN < z) || (List.range (capN/D+1)).all fun l =>
    decide (capN < z+D*l) || few a (z+D*l)

def trio (a b c : ℕ) : Bool :=
  let A := a^6
  let B := b^6
  let C := c^6
  let D := A*B*C
  let U := A*C*(hint a b * hint c b % B)
  let V := A*B*(hint a c * hint b c % C)
  decide (U%A=0 ∧ U%B=1 ∧ U%C=0 ∧ V%A=0 ∧ V%B=0 ∧ V%C=1) &&
    (offsets B).all fun r => (offsets C).all fun s =>
      pathOk a D ((U*r+V*s)%D)

def smallRange (lo hi : ℕ) : Bool :=
  minor.all fun a => decide (a < 11) ||
    minor.all fun b => decide (b ≤ a ∨ 128*a+b < lo ∨ hi ≤ 128*a+b) ||
      minor.all fun c => decide (c ≤ b) || trio a b c

end RunEight

namespace RunEight
open OMA.S_oeis_a280074
open OMA.R_oeis_a280074_R2 OMA.R_oeis_a280074_R2_H3_R1

lemma first_mem {d : ℕ} (a : 0<d) (b : d≤7) : d ∈ firstSeven := by
  interval_cases d <;> decide

lemma not_multiple {x y m : ℕ} (hm : 7 < m)
    (h1 : x ≤ y+7) (h2 : y ≤ x+7) (ne : x ≠ y) (hy : m ∣ y) :
    ¬ m ∣ x := by
  intro hx
  rcases lt_or_gt_of_ne ne with h|h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hy hx)
    omega
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hx hy)
    omega

lemma gap_test {A B u x y : ℕ} (hb : 7 < B)
    (inv : A*u%B = 1)
    (test : ∀ d ∈ firstSeven, capN < A*(u*d%B) ∧ capN < A*(B-u*d%B))
    (hi : x ≤ capN) (hx : A ∣ x) (hy : B ∣ y)
    (h1 : x ≤ y+7) (h2 : y ≤ x+7) (ne : x ≠ y) : False := by
  obtain ⟨k,rfl⟩ := hx
  have inv' : A*u ≡ 1 [MOD B] := by
    change A*u%B = 1%B
    rw [inv,Nat.mod_eq_of_lt (show 1<B by omega)]
  have atK : u*(A*k) ≡ k [MOD B] := by
    rw [← Nat.mul_assoc, Nat.mul_comm u A]
    simpa only [one_mul] using inv'.mul_right k
  have z : u*y ≡ 0 [MOD B] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hy _)
  rcases lt_or_gt_of_ne ne with h|h
  · let d := y-A*k
    have bd := test d (first_mem (by unfold d; omega) (by unfold d; omega))
    have zero : k+u*d ≡ 0 [MOD B] := by
      apply (atK.symm.add_right (u*d)).trans
      rw [← Nat.mul_add, Nat.add_sub_of_le h.le]
      exact z
    have eq : (k%B + (u*d)%B)%B = 0 := by
      rw [← Nat.add_mod]
      exact Nat.mod_eq_zero_of_dvd (Nat.modEq_zero_iff_dvd.mp zero)
    have nz : u*d%B ≠ 0 := by
      intro ht
      have := bd.1
      rw [ht,Nat.mul_zero] at this
      omega
    have lo : B-u*d%B ≤ k := by
      have lk := Nat.mod_le k B
      by_contra! bad
      rw [Nat.mod_eq_of_lt (show k%B+u*d%B<B by omega)] at eq
      omega
    exact (not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _ lo) hi)) bd.2
  · let d := A*k-y
    have bd := test d (first_mem (by unfold d; omega) (by unfold d; omega))
    have r : u*d ≡ k [MOD B] := by
      have e := z.symm.add_right (u*d)
      rw [Nat.zero_add, ← Nat.mul_add, Nat.add_sub_of_le h.le] at e
      exact e.trans atK
    have le : u*d%B ≤ k := Nat.le_trans (le_of_eq r) (Nat.mod_le k B)
    exact (not_lt_of_ge ((Nat.mul_le_mul_left A le).trans hi)) bd.1

lemma apart_sound {p q x y : ℕ} (hq : 107 ≤ q) (ht : apart p q = true)
    (hi : x ≤ capN) (hx : p^6 ∣ x) (hy : q^6 ∣ y)
    (h1 : x ≤ y+7) (h2 : y ≤ x+7) (ne : x ≠ y) : False := by
  obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp ht
  apply gap_test (lt_of_lt_of_le (by decide : 7 < 107^6) (Nat.pow_le_pow_left hq 6))
    (of_decide_eq_true h) _ hi hx hy h1 h2 ne
  exact fun d hd => of_decide_eq_true (List.all_eq_true.mp t d hd)

lemma passes {p : ℕ} (hp : p.Prime) (lo : 107 ≤ p) : sieve p = true := by
  apply List.all_eq_true.mpr
  intro d hd
  have bound : ∀ v ∈ divisors, 2 ≤ v ∧ v ≤ 61 := by decide +kernel
  obtain ⟨l,h⟩ := bound d hd
  apply decide_eq_true
  intro bad
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero bad) with h|h <;> omega

def Holds (l h : ℕ) : Prop :=
  ∀ p q, Nat.Prime p → Nat.Prime q → 107 ≤ p → p < q →
    l ≤ q → q < h → q < 4000 → apart p q = true

lemma band_ok {l h : ℕ} (ok : band l h = true) : Holds l h := by
  intro p q hp hq lp pq low high limit
  have mq : q ∈ (List.range' l (h-l)).filter sieve := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_range'_1.mpr ⟨low,by omega⟩,passes hq (by omega)⟩
  have mp : p ∈ large := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_range'_1.mpr ⟨lp,by omega⟩,passes hp lp⟩
  have get := List.all_eq_true.mp (List.all_eq_true.mp ok q mq) p mp
  exact (Bool.or_eq_true_iff.mp get).resolve_left
    (fun g => (Nat.not_le_of_gt pq) (of_decide_eq_true g))

lemma glue {l m h : ℕ} (a : Holds l m) (b : Holds m h) : Holds l h := by
  intro p q hp hq lp pq lq qh lim
  rcases lt_or_ge q m with h|h
  · exact a p q hp hq lp pq lq h lim
  · exact b p q hp hq lp pq h qh lim

end RunEight

namespace RunEight
open OMA.S_oeis_a280074
open OMA.R_oeis_a280074_R2 OMA.R_oeis_a280074_R2_H3_R1

lemma in_minor {p : ℕ} (hp : p.Prime) (h : 5 ≤ p) (l : p < 107) : p ∈ minor := by
  have tab : ∀ k : Fin 107, 5 ≤ k.val → k.val.Prime → k.val ∈ minor := by decide +kernel
  exact tab ⟨p,l⟩ h hp

lemma at_most_one {xs : List ℕ} (h : xs.length ≤ 1) {r s : ℕ}
    (hr : r ∈ xs) (hs : s ∈ xs) : r=s := by
  rcases xs with _ | ⟨x,xs⟩
  · simp at hr
  rcases xs with _ | ⟨y,ys⟩
  · exact (List.mem_singleton.mp hr).trans (List.mem_singleton.mp hs).symm
  · simp at h

lemma extra {a z p q : ℕ} (h : few a z = true)
    (r : p ∈ minor) (s : q ∈ minor) (lt : p < q) (upper : q < a)
    (lp : close z p = true) (lq : close z q = true) : False := by
  have get := at_most_one (of_decide_eq_true h)
    (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨r,decide_eq_true (lt.trans upper)⟩,lp⟩)
    (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨s,decide_eq_true upper⟩,lq⟩)
  exact lt.ne get

lemma near_offsets {x y m : ℕ} (hm : 7 < m) (hy : m ∣ y)
    (h1 : x ≤ y+7) (h2 : y ≤ x+7) (ne : x≠y) : x%m ∈ offsets m := by
  have hn : x%m ≠ 0 := fun r => not_multiple hm h1 h2 ne hy (Nat.dvd_of_mod_eq_zero r)
  have hu := Nat.mod_lt x (by omega : 0 < m)
  have hl := near h1 h2 hy
  apply List.mem_append.mpr
  by_cases h : x%m ≤ 7
  · exact Or.inl (first_mem (by omega) h)
  · exact Or.inr (List.mem_map.mpr ⟨m-x%m,first_mem (by omega) (by omega),by omega⟩)

lemma along {a D z v : ℕ} (h : pathOk a D v = true) (hz : z ≤ capN)
    (hzv : z%D = v) : few a z = true := by
  subst v
  have hi : z%D ≤ capN := (Nat.mod_le z D).trans hz
  obtain h|h' := Bool.or_eq_true_iff.mp h
  · exact (not_lt_of_ge hi (of_decide_eq_true h)).elim
  have hin : z/D ∈ List.range (capN/D+1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hz))
  have v := Bool.or_eq_true_iff.mp (List.all_eq_true.mp h' _ hin)
  rw [Nat.mod_add_div] at v
  exact v.resolve_left (fun bad => not_lt_of_ge hz (of_decide_eq_true bad))

lemma combine {A B C U V z : ℕ}
    (hab : A.Coprime B) (hac : A.Coprime C) (hbc : B.Coprime C) (ha : A ∣ z)
    (h : U%A=0 ∧ U%B=1 ∧ U%C=0 ∧ V%A=0 ∧ V%B=0 ∧ V%C=1) :
    z%(A*B*C) = (U*(z%B)+V*(z%C))%(A*B*C) := by
  obtain ⟨ua,ub,uc,va,vb,vc⟩ := h
  apply (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.mul_left hac hbc)).mp
  refine ⟨(Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨?_,?_⟩,?_⟩
  · change z%A = (U*(z%B)+V*(z%C))%A
    rw [Nat.add_mod, Nat.mul_mod U, Nat.mul_mod V, ua, va, Nat.mod_eq_zero_of_dvd ha]
    simp
  · change z%B = (U*(z%B)+V*(z%C))%B
    rw [Nat.add_mod, Nat.mul_mod U, Nat.mul_mod V, ub, vb]
    simp
  · change z%C = (U*(z%B)+V*(z%C))%C
    rw [Nat.add_mod, Nat.mul_mod U, Nat.mul_mod V, uc, vc]
    simp

lemma triple_sound {a b c z : ℕ} (ht : trio a b c = true)
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (ab : a<b) (bc : b<c) (hz : z ≤ capN) (da : a^6 ∣ z)
    (xb : z%(b^6) ∈ offsets (b^6)) (xc : z%(c^6) ∈ offsets (c^6)) :
    few a z = true := by
  obtain ⟨k,test⟩ := Bool.and_eq_true_iff.mp ht
  have step := List.all_eq_true.mp (List.all_eq_true.mp test _ xb) _ xc
  exact along step hz (combine (((Nat.coprime_primes ha hb).mpr ab.ne).pow 6 6)
    (((Nat.coprime_primes ha hc).mpr (ab.trans bc).ne).pow 6 6)
    (((Nat.coprime_primes hb hc).mpr bc.ne).pow 6 6) da (of_decide_eq_true k))

def Short (lo hi : ℕ) : Prop :=
  ∀ a b c, a ∈ minor → b ∈ minor → c ∈ minor → a < b → b < c →
    11 ≤ a → lo ≤ 128*a+b → 128*a+b < hi → trio a b c = true

lemma small_ok {lo hi : ℕ} (ok : smallRange lo hi = true) : Short lo hi := by
  intro a b c ha hb hc ab bc a11 al ah
  have t1 := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok _ ha)).resolve_left
    (fun h => not_lt_of_ge a11 (of_decide_eq_true h))
  have t2 := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp t1 _ hb)).resolve_left
    (fun h => (not_or.mpr ⟨not_le_of_gt ab, not_or.mpr ⟨not_lt_of_ge al,not_le_of_gt ah⟩⟩) (of_decide_eq_true h))
  exact (Bool.or_eq_true_iff.mp (List.all_eq_true.mp t2 _ hc)).resolve_left
    (fun h => not_le_of_gt bc (of_decide_eq_true h))

lemma glue_short {lo m hi : ℕ} (a : Short lo m) (b : Short m hi) : Short lo hi := by
  intro x y z hx hy hz xy yz xl lx xh
  rcases lt_or_ge (128*x+y) m with h|h
  · exact a x y z hx hy hz xy yz xl lx h
  · exact b x y z hx hy hz xy yz xl h xh

end RunEight

namespace RunEight
open OMA.S_oeis_a280074
open OMA.R_oeis_a280074_R2 OMA.R_oeis_a280074_R2_H3_R1

lemma gt7 {p : ℕ} (hp : p.Prime) : 7 < p^6 :=
  (by decide : 7 < 2^6).trans_le (Nat.pow_le_pow_left hp.two_le 6)

set_option maxHeartbeats 1800000 in
theorem exclude_six (big : Holds 107 4000) (small : Short 1408 13696)
    {k : ℕ} (hi : k+7 ≤ capN)
    (data : ∀ i : Fin 8, ∃ p : ℕ, p.Prime ∧ p^6 ∣ k+i.val ∧ 4*p^6 ≤ capN) : False := by
  choose p hp hd hc using data
  have inj : Function.Injective p := by
    intro i j eq
    by_contra ne
    have h := hd i
    rw [eq] at h
    apply not_multiple (gt7 (hp j)) (x:=k+i.val) (y:=k+j.val)
      (by omega) (by omega) _ (hd j) h
    intro hne
    exact ne (Fin.ext (by omega))
  obtain ⟨u,inc⟩ := sorted p inj
  let v := fun i => p (u i)
  let x := fun i => k+(u i).val
  have strict : StrictMono v := inc
  have prime (i) : Nat.Prime (v i) := hp (u i)
  have div (i) : v i ^ 6 ∣ x i := hd (u i)
  have capx (i) : x i ≤ capN := by unfold x; omega
  have neighbor (i j) : x i ≤ x j + 7 := by unfold x; omega
  have diff (i j) (h : i < j) : x i ≠ x j := by
    intro eq
    have he : u i = u j := Fin.ext (Nat.add_left_cancel eq)
    exact h.ne (strict.injective (congrArg p he))
  have last : v 7 < 4000 := by
    by_contra! bad
    have lo := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left bad 6)
    exact (by decide : ¬ (4*4000^6 ≤ capN)) (lo.trans (hc (u 7)))
  have tiny : v 6 < 107 := by
    by_contra! high
    have h67 := strict (show (6 : Fin 8) < 7 by decide)
    exact apart_sound (high.trans h67.le)
      (big _ _ (prime 6) (prime 7) high h67 (high.trans h67.le) last last)
      (capx 6) (div 6) (div 7) (neighbor 6 7) (neighbor 7 6) (diff 6 7 (by decide))
  have l2 : 5 ≤ v 2 := lower v strict prime 2
  have l4 : 11 ≤ v 4 := lower v strict prime 4
  have mem (i : Fin 8) (a : 2 ≤ i) (b : i ≤ 6) : v i ∈ minor :=
    in_minor (prime i) (l2.trans (strict.monotone a)) ((strict.monotone b).trans_lt tiny)
  have u4 : v 4 < 107 := (strict.monotone (show (4 : Fin 8) ≤ 6 by decide)).trans_lt tiny
  have h45 := strict (show (4 : Fin 8) < 5 by decide)
  have h56 := strict (show (5 : Fin 8) < 6 by decide)
  have test := small _ _ _ (mem 4 (by decide) (by decide))
    (mem 5 (by decide) (by decide)) (mem 6 (by decide) (by decide)) h45 h56 l4 (by omega) (by omega)
  have offset (i : Fin 8) (a : 4 < i) : x 4%(v i^6) ∈ offsets (v i^6) :=
    near_offsets (gt7 (prime i)) (div i) (neighbor 4 i) (neighbor i 4) (diff 4 i a)
  have limited := triple_sound test (prime 4) (prime 5) (prime 6) h45 h56 (capx 4)
    (div 4) (offset 5 (by decide)) (offset 6 (by decide))
  have hit (i : Fin 8) : close (x 4) (v i) = true :=
    decide_eq_true (near (neighbor 4 i) (neighbor i 4) (div i))
  exact extra limited (mem 2 (by decide) (by decide)) (mem 3 (by decide) (by decide))
    (strict (by decide)) (strict (by decide)) (hit 2) (hit 3)

theorem no_orders (big : Holds 107 4000) (small : Short 1408 13696)
    {k e : ℕ} (pos : 1 ≤ k) (hi : k < 15629706728408103441368) (he : 6 ≤ e)
    (orders : ∀ i : Fin 8, 2 ∈ sig (k+i.val) ∧ e ∈ sig (k+i.val)) : False := by
  have h : k+7 ≤ capN := by unfold capN; omega
  apply exclude_six big small h
  intro i
  obtain ⟨p,hp,eq⟩ := member (orders i).2
  have b := cap (by omega : 0 < k+i.val) (by omega : 3 ≤ e) hp eq (member (orders i).1)
  have le := Nat.pow_le_pow_right hp.pos he
  exact ⟨p,hp,(hp.pow_dvd_iff_le_factorization (by omega)).mpr (eq.symm ▸ he),
    (Nat.mul_le_mul_left 4 le).trans (b.trans (by omega))⟩

theorem done (big : Holds 107 4000) (small : Short 1408 13696) :
    OMA.R_oeis_a280074_R2_H3_R1.H4 := by
  intro e he _ p f _ _ _ co l _
  dsimp only
  intro positive upper _ allOrders
  exact (no_orders big small positive upper he allOrders).elim

end RunEight

namespace RunEight

/- Each subinterval is closed at the left and open at the right.
For the small primes 128*a+b records the two smallest bases of the triple.
The glue lemmas ensure that the tests cover the entire domain. -/

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide107 : Holds 107 401 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide401 : Holds 401 601 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide601 : Holds 601 757 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide757 : Holds 757 887 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide887 : Holds 887 1021 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide1021 : Holds 1021 1123 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide1123 : Holds 1123 1237 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide1237 : Holds 1237 1327 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide1327 : Holds 1327 1451 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide1451 : Holds 1451 1543 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide1543 : Holds 1543 1613 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide1613 : Holds 1613 1699 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide1699 : Holds 1699 1787 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide1787 : Holds 1787 1873 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide1873 : Holds 1873 1951 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide1951 : Holds 1951 2027 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide2027 : Holds 2027 2089 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide2089 : Holds 2089 2153 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide2153 : Holds 2153 2243 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide2243 : Holds 2243 2309 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide2309 : Holds 2309 2371 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide2371 : Holds 2371 2417 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide2417 : Holds 2417 2477 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide2477 : Holds 2477 2557 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide2557 : Holds 2557 2647 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide2647 : Holds 2647 2689 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide2689 : Holds 2689 2729 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide2729 : Holds 2729 2789 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide2789 : Holds 2789 2837 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide2837 : Holds 2837 2897 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide2897 : Holds 2897 2957 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide2957 : Holds 2957 3019 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide3019 : Holds 3019 3079 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide3079 : Holds 3079 3163 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide3163 : Holds 3163 3203 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide3203 : Holds 3203 3253 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide3253 : Holds 3253 3307 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide3307 : Holds 3307 3343 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide3343 : Holds 3343 3389 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide3389 : Holds 3389 3457 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide3457 : Holds 3457 3499 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide3499 : Holds 3499 3539 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide3539 : Holds 3539 3581 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide3581 : Holds 3581 3623 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide3623 : Holds 3623 3673 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide3673 : Holds 3673 3719 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide3719 : Holds 3719 3769 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide3769 : Holds 3769 3821 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide3821 : Holds 3821 3853 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide3853 : Holds 3853 3907 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide3907 : Holds 3907 3929 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide3929 : Holds 3929 3989 :=
  band_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma wide3989 : Holds 3989 4000 :=
  band_ok (by decide +kernel)

theorem big_complete : Holds 107 4000 :=
  (glue (glue (glue (glue (glue wide107 (glue wide401 wide601)) (glue wide757 (glue wide887 wide1021))) (glue (glue wide1123 (glue wide1237 wide1327)) (glue (glue wide1451 wide1543) (glue wide1613 wide1699)))) (glue (glue (glue wide1787 (glue wide1873 wide1951)) (glue wide2027 (glue wide2089 wide2153))) (glue (glue wide2243 (glue wide2309 wide2371)) (glue (glue wide2417 wide2477) (glue wide2557 wide2647))))) (glue (glue (glue (glue wide2689 (glue wide2729 wide2789)) (glue wide2837 (glue wide2897 wide2957))) (glue (glue wide3019 (glue wide3079 wide3163)) (glue (glue wide3203 wide3253) (glue wide3307 wide3343)))) (glue (glue (glue wide3389 (glue wide3457 wide3499)) (glue (glue wide3539 wide3581) (glue wide3623 wide3673))) (glue (glue wide3719 (glue wide3769 wide3821)) (glue (glue wide3853 wide3907) (glue wide3929 wide3989))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight1408 : Short 1408 1422 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight1422 : Short 1422 1439 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight1439 : Short 1439 1461 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight1461 : Short 1461 1681 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight1681 : Short 1681 1695 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight1695 : Short 1695 1717 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight1717 : Short 1717 2195 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight2195 : Short 2195 2213 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight2213 : Short 2213 2237 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight2237 : Short 2237 2461 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight2461 : Short 2461 2479 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight2479 : Short 2479 2529 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight2529 : Short 2529 2987 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight2987 : Short 2987 3023 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight3023 : Short 3023 3759 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight3759 : Short 3759 3809 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight3809 : Short 3809 4027 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight4027 : Short 4027 4779 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight4779 : Short 4779 4815 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight4815 : Short 4815 5315 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight5315 : Short 5315 5565 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight5565 : Short 5565 6083 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight6083 : Short 6083 6863 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight6863 : Short 6863 7881 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight7881 : Short 7881 9427 :=
  small_ok (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
lemma tight9427 : Short 9427 13696 :=
  small_ok (by decide +kernel)

theorem small_complete : Short 1408 13696 :=
  (glue_short (glue_short (glue_short (glue_short tight1408 (glue_short tight1422 tight1439)) (glue_short tight1461 (glue_short tight1681 tight1695))) (glue_short (glue_short tight1717 (glue_short tight2195 tight2213)) (glue_short (glue_short tight2237 tight2461) (glue_short tight2479 tight2529)))) (glue_short (glue_short (glue_short tight2987 (glue_short tight3023 tight3759)) (glue_short tight3809 (glue_short tight4027 tight4779))) (glue_short (glue_short tight4815 (glue_short tight5315 tight5565)) (glue_short (glue_short tight6083 tight6863) (glue_short tight7881 tight9427)))))

end RunEight

theorem OMA.solution : OMA.R_oeis_a280074_R2_H3_R1.H4 := by
  exact RunEight.done RunEight.big_complete RunEight.small_complete
