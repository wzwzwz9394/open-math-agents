import OMAReductions.R_oeis_a190786_R1_H2_R1
import Mathlib

/-!
# A bounded two-index test in the branch divisible by three

Write n = 3^e N and K = 3^(e+1). The new equation (K−1)σ(N) = KN + 3
admits a balanced grouping after removal of the power of three: each
whole block P=p^f of N satisfies σ(P) ∣ K(N/P) + 3p. The supplied lower
bound p ≥ K controls this expression uniformly even as e grows.

A solution n ≤ X gives indices e,u with 3^e u³ ≤ X and K ≤ u.
The complement of u² in N is recovered by a single modular calculation.
This adapts the grouping method of the coprime-to-three case.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/381568
-- Credit: @kumagi

namespace OMA.R_oeis_a190786_R1_H2_R1_H1_R2

open Finset ArithmeticFunction

/-- The larger side contributes a factor of three. -/
def H1 : Prop :=
  ∀ e u : ℕ, 2 ≤ e → Even e →
    let K := 3^(e+1)
    let A := u^2
    K ≤ u → Odd A → ¬ 3 ∣ A → 3 ∣ sigma 1 A →
    let C := (K-1) * sigma 1 A
    C.Coprime A →
    let y := 2 * (((↑(2*C : ℕ) : ZMod A)⁻¹ * (3 - ↑C)).val) + 1
    let B := (C*y-3) / (K*A)
    K*A ∣ C*y-3 → 1 < B → B ≤ A → A ≤ B^2 →
    Odd B → IsSquare B → A.Coprime B →
    (∀ p : ℕ, p.Prime → p ∣ A*B → K ≤ p) →
    sigma 1 B ≠ y

/-- The smaller side must contribute a factor of three. -/
def H2 : Prop :=
  ∀ e u : ℕ, 2 ≤ e → Even e →
    let K := 3^(e+1)
    let A := u^2
    K ≤ u → Odd A → ¬ 3 ∣ A → ¬ 3 ∣ sigma 1 A →
    let C := (K-1) * sigma 1 A
    C.Coprime A →
    let y := 2 * (((↑(2*C : ℕ) : ZMod A)⁻¹ * (3 - ↑C)).val) + 1
    let B := (C*y-3) / (K*A)
    K*A ∣ C*y-3 → 1 < B → B ≤ A → A ≤ B^2 →
    Odd B → IsSquare B → A.Coprime B →
    (∀ p : ℕ, p.Prime → p ∣ A*B → K ≤ p) →
    3 ∣ y → sigma 1 B ≠ y

theorem sigma_lower {n : ℕ} (hn : 0 < n) : n ≤ sigma 1 n := by
  rw [sigma_one_apply]
  exact single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self n hn.ne')

theorem block_bound {p e t K : ℕ} (hp : p.Prime) (hk : 27 ≤ K) (hpk : K ≤ p)
    (he : 2 ≤ e) (ht : K^2 ≤ t) (hc : t.Coprime (p^e))
    (hs : (K-1) * sigma 1 (t*p^e) = K*(t*p^e)+3) :
    (p^e)^3 ≤ (t*p^e)^2 := by
  have hgeom : sigma 1 (p^e) * (p-1) + 1 = p^e*p := by
    rw [sigma_one_apply_prime_pow hp, geom_sum_mul_of_one_le hp.one_lt.le, pow_succ]
    exact Nat.sub_add_cancel (by have := hp.pos; exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  rw [isMultiplicative_sigma.2 hc] at hs
  have dvd : sigma 1 (p^e) ∣ K*t+3*p := by
    have hx : sigma 1 (p^e) ∣ K*t+3*p + sigma 1 (p^e)*(K*t*(p-1)) := by
      refine ⟨(K-1)*sigma 1 t*p, ?_⟩
      nlinarith only [congrArg (fun u => u*p) hs, congrArg (fun u => K*t*u) hgeom]
    simpa using Nat.dvd_sub hx (dvd_mul_right (sigma 1 (p^e)) (K*t*(p-1)))
  have pp := hp.pos
  have bound := (sigma_lower (n := p^e) (by positivity)).trans (Nat.le_of_dvd (by positivity) dvd)
  have lo : 6*p ≤ p^e :=
    (Nat.mul_le_mul_right p (by omega : 6 ≤ p)).trans (by rw [← sq]; exact Nat.pow_le_pow_right hp.pos he)
  have ht2 : p^e ≤ t^2 := by
    have hkt : 2*K ≤ t := by nlinarith
    nlinarith [Nat.mul_le_mul_right t hkt]
  rw [mul_pow, show (p^e)^3 = p^e * (p^e)^2 by ring]
  exact Nat.mul_le_mul_right _ ht2

/-- A maximal subproduct below the cube-root threshold can be extended
by one small block, unless a single block already suffices. -/
theorem grouped {n : ℕ} (hn : 1 < n) (s : Finset ℕ) (w : ℕ → ℕ)
    (hw : ∏ p ∈ s, w p = n) (cap : ∀ p ∈ s, (w p)^3 ≤ n^2) :
    ∃ U ⊆ s, n ≤ (∏ p ∈ U, w p)^3 ∧ (∏ p ∈ U, w p)^3 ≤ n^2 := by
  by_cases h : ∃ p ∈ s, n ≤ (w p)^3
  · obtain ⟨p,hp,hl⟩ := h
    exact ⟨{p}, singleton_subset_iff.mpr hp, by simpa using hl, by simpa using cap p hp⟩
  push Not at h
  let T := s.powerset.filter fun U => (∏ p ∈ U, w p)^3 < n
  have nt : T.Nonempty := ⟨∅, by simp [T, hn]⟩
  obtain ⟨U,hU,hmax⟩ := T.exists_max_image Finset.card nt
  obtain ⟨su,hu⟩ := mem_filter.mp hU
  have us := mem_powerset.mp su
  have ne : s ≠ U := by
    rintro rfl
    rw [hw] at hu
    exact (Nat.le_self_pow (by decide : 3 ≠ 0) n).not_gt hu
  obtain ⟨p,hp,hnp⟩ := Set.not_subset.mp (show ¬ (s : Set ℕ) ⊆ U from
    fun hsub => ne (Subset.antisymm (show s ⊆ U from hsub) us))
  have ins := insert_subset hp us
  refine ⟨insert p U, ins, ?_, ?_⟩
  · by_contra! hlt
    have hle := hmax _ (mem_filter.mpr ⟨mem_powerset.mpr ins,hlt⟩)
    rw [card_insert_of_notMem hnp] at hle
    omega
  · rw [prod_insert hnp, mul_pow, sq]
    exact Nat.mul_le_mul (h p hp).le hu.le

private theorem balanced {n K : ℕ} (hn : 0 < n) (hk : 27 ≤ K)
    (s : Finset ℕ) (f : ℕ → ℕ) (hc : 2 ≤ s.card) (he : ∀ p, Even (f p))
    (hb : ∀ p ∈ s, Nat.Prime p ∧ K ≤ p ∧ 2 ≤ f p)
    (hw : ∏ p ∈ s, p ^ f p = n) (hs : (K-1)*sigma 1 n = K*n+3) :
    ∃ A B : ℕ, A*B = n ∧ 1 < B ∧ B ≤ A ∧ A ≤ B^2 ∧
      IsSquare A ∧ IsSquare B ∧ A.Coprime B := by
  let w := fun p => p ^ f p
  have props (p : ℕ) (hp : p ∈ s) : p.Prime ∧ K ≤ p ∧ 2 ≤ f p ∧ K^2 ≤ w p := by
    obtain ⟨pr,pk,ep⟩ := hb p hp
    exact ⟨pr,pk,ep,(Nat.pow_le_pow_left pk 2).trans (Nat.pow_le_pow_right pr.pos ep)⟩
  have hn1 : 1 < n := by
    obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < s.card)
    have h : w p ∣ n := hw ▸ dvd_prod_of_mem (fun q => q^f q) hp
    have hle := (props p hp).2.2.2.trans (Nat.le_of_dvd hn h)
    nlinarith
  have split (U : Finset ℕ) (hu : U ⊆ s) :
      (∏ p ∈ s \ U, w p).Coprime (∏ p ∈ U, w p) := by
    refine Nat.coprime_prod_left_iff.mpr fun p hp => Nat.coprime_prod_right_iff.mpr fun q hq => ?_
    obtain ⟨hps,hpu⟩ := mem_sdiff.mp hp
    exact Nat.coprime_pow_primes _ _ (props p hps).1 (props q (hu hq)).1
      (fun e => hpu (e.symm ▸ hq))
  have cap : ∀ p ∈ s, (w p)^3 ≤ n^2 := by
    intro p hp
    let t := ∏ q ∈ s \ {p}, w q
    have sub := singleton_subset_iff.mpr hp
    have eq : t * w p = n := by simpa [t] using (prod_sdiff (f := w) sub).trans hw
    have cop : t.Coprime (w p) := by simpa [t] using split {p} sub
    have tp : 0 < t := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at eq; omega
    have ne : (s \ {p}).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset sub, card_singleton]
      omega
    obtain ⟨q,hq⟩ := ne
    have ht : K^2 ≤ t :=
      ((props q (mem_sdiff.mp hq).1).2.2.2.trans (Nat.le_of_dvd tp (dvd_prod_of_mem w hq)))
    obtain ⟨pr,pk,ep,_⟩ := props p hp
    have hst : (K-1) * sigma 1 (t*w p) = K*(t*w p)+3 := by rw [eq]; exact hs
    exact (block_bound pr hk pk ep ht cop hst).trans (by rw [show t*p^f p = n from eq])
  obtain ⟨U,hu,lo,hi⟩ := grouped hn1 s w hw cap
  let a := ∏ p ∈ s \ U, w p
  let b := ∏ p ∈ U, w p
  have eq : a*b = n := (prod_sdiff hu).trans hw
  have bp : 0 < b := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at eq; omega
  have ap : 0 < a := Nat.pos_of_ne_zero fun h => by rw [h,zero_mul] at eq; omega
  have ab : a ≤ b^2 := by
    apply Nat.le_of_mul_le_mul_right _ bp
    rw [eq, ← pow_succ]
    exact lo
  have ba : b ≤ a^2 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos bp 2)
    rw [← pow_succ', ← mul_pow, eq]
    exact hi
  have sqr (V : Finset ℕ) : IsSquare (∏ p ∈ V, w p) := by
    choose g hg using he
    refine ⟨∏ p ∈ V, p ^ g p, ?_⟩
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun p _ => by dsimp [w]; rw [hg, pow_add]
  rcases le_total a b with hab | hba
  · have a1 : 1 < a := by
      by_contra! h
      have h' : a = 1 := by omega
      rw [h'] at ba eq
      simp at ba eq
      omega
    exact ⟨b,a,(mul_comm _ _).trans eq,a1,hab,ba,sqr _,sqr _,(split U hu).symm⟩
  · have b1 : 1 < b := by
      by_contra! h
      have h' : b = 1 := by omega
      rw [h'] at ab eq
      simp at ab eq
      omega
    exact ⟨a,b,eq,b1,hba,ab,sqr _,sqr _,split U hu⟩

theorem recover {A B C K : ℕ} (ha : 1 < A) (hle : B ≤ A)
    (hk : 27 ≤ K) (hc : C = (K-1)*sigma 1 A)
    (hco : C.Coprime A) (hao : Odd A) (ho : Odd (sigma 1 B))
    (hs : C * sigma 1 B = K*(A*B)+3) :
    2 * (((↑(2*C : ℕ) : ZMod A)⁻¹ * (3 - ↑C)).val) + 1 = sigma 1 B := by
  have ub : sigma 1 B < 2*A := by
    by_contra! h
    have hl : (K-1)*A ≤ C := by rw [hc]; exact Nat.mul_le_mul_left _ (sigma_lower (by omega))
    have p := Nat.mul_le_mul hl h
    have hs1 : K*(A*B) ≤ K*(A*A) := Nat.mul_le_mul_left K (Nat.mul_le_mul_left A hle)
    have h₀ : K = (K-1)+1 := by omega
    have hbig := Nat.mul_le_mul_right (A*A) (by omega : 25 ≤ K-1)
    nlinarith only [p,hs,hs1,congrArg (fun z => z*(A*A)) h₀,hbig,
      show 4 ≤ A*A from Nat.mul_le_mul ha ha]
  have c2 : (2*C).Coprime A := (Nat.coprime_two_left.mpr hao).mul_left hco
  obtain ⟨j,hj⟩ := ho
  have hjl : j < A := by omega
  have eq : 2*C*j+C = K*(A*B)+3 := by rw [hj] at hs; nlinarith
  have em := congrArg (fun t : ℕ => (t : ZMod A)) eq
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, mul_zero, zero_add] at em
  have res : (↑(2*C : ℕ) : ZMod A) * (j : ZMod A) = 3 - ↑C := by
    apply eq_sub_iff_add_eq.mpr
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using em
  have inv := ZMod.coe_mul_inv_eq_one _ c2
  rw [← res, ← mul_assoc, mul_comm _ (↑(2*C : ℕ) : ZMod A), inv, one_mul,
    ZMod.val_natCast_of_lt hjl]
  exact hj.symm

/-- Strip exactly the power of three before using a modular inverse.
All remaining prime divisors, even those of a composite complement, are large. -/
theorem strip_and_balance (n : ℕ) (hn : 0 < n) (he : ∀ p, Even (n.factorization p))
    (hcard : 3 ≤ n.primeFactors.card) (h3 : 3 ∣ n)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 3 → q ∣ n → 3^(n.factorization 3+1) ≤ q)
    (hs : 2*sigma 1 n = 3*(n+1)) :
    let e := n.factorization 3
    let K := 3^(e+1)
    2 ≤ e ∧ 27 ≤ K ∧
    ∃ A B : ℕ, 3^e*(A*B) = n ∧ 1 < B ∧ B ≤ A ∧ A ≤ B^2 ∧
      IsSquare A ∧ IsSquare B ∧ A.Coprime B ∧ ¬ 3 ∣ A*B ∧
      (∀ p : ℕ, p.Prime → p ∣ A*B → K ≤ p) ∧
      (K-1)*sigma 1 A*sigma 1 B = K*(A*B)+3 ∧
      sigma 1 n = sigma 1 (3^e) * (sigma 1 A * sigma 1 B) := by
  intro e K
  have he2 : 2 ≤ e := by
    have h := Nat.prime_three.factorization_pos_of_dvd hn.ne' h3
    obtain ⟨j,hj⟩ := he 3
    dsimp only [e]
    omega
  have hk : 27 ≤ K := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 3 ≤ e+1)
  let s := n.primeFactors.erase 3
  let f := fun p => n.factorization p
  let N := ∏ p ∈ s, p ^ f p
  have m3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3,hn.ne'⟩
  have hnN : 3^e * N = n :=
    (mul_prod_erase n.primeFactors (fun p => p^f p) m3).trans
      (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have np : 0 < N := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at hnN; omega
  have nd : N ∣ n := ⟨3^e, hnN.symm.trans (mul_comm _ _)⟩
  have card : 2 ≤ s.card := by
    rw [show s = n.primeFactors.erase 3 by rfl, card_erase_of_mem m3]
    omega
  have hb (p : ℕ) (hp : p ∈ s) : p.Prime ∧ K ≤ p ∧ 2 ≤ f p := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hp
    obtain ⟨pr,dv,nz⟩ := Nat.mem_primeFactors.mp mem
    refine ⟨pr,hmin p pr ne dv,?_⟩
    have h := pr.factorization_pos_of_dvd nz dv
    obtain ⟨j,hj⟩ := he p
    dsimp only [f]
    omega
  have cop3 : Nat.Coprime 3 N := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    simpa using Nat.coprime_pow_primes 1 (f p) Nat.prime_three (hb p hp).1
      (mem_erase.mp hp).1.symm
  have hN3 := Nat.prime_three.coprime_iff_not_dvd.mp cop3
  have sig : sigma 1 n = sigma 1 (3^e) * sigma 1 N := by
    rw [← isMultiplicative_sigma.2 (cop3.pow_left e), hnN]
  have hgeom : 2*sigma 1 (3^e) = K-1 := by
    rw [sigma_one_apply_prime_pow Nat.prime_three, mul_comm]
    exact geom_sum_mul_of_one_le (by decide : 1 ≤ 3) (e+1)
  have hN : (K-1)*sigma 1 N = K*N+3 := by
    rw [← hgeom, mul_assoc, ← sig, hs, ← hnN]
    dsimp only [K]
    rw [pow_succ]
    ring
  obtain ⟨A,B,eq,b1,ble,ale,asq,bsq,co⟩ :=
    balanced np hk s f card he hb rfl hN
  have hlarge (p : ℕ) (pr : p.Prime) (dv : p ∣ N) : K ≤ p :=
    hmin p pr (fun h => hN3 (h ▸ dv)) (dv.trans nd)
  refine ⟨he2,hk,A,B,by rw [eq,hnN],b1,ble,ale,asq,bsq,co,?_,?_,?_,?_⟩
  · rwa [eq]
  · rw [eq]; exact hlarge
  · rw [mul_assoc, ← isMultiplicative_sigma.2 co, eq, hN]
  · rw [← isMultiplicative_sigma.2 co, eq, sig]

/-- The two indices suffice for exhaustive bounded verification.
There is no separate search over the number or sizes of factors of B. -/
theorem necessary_index (m : ℕ) (hm : 0 < m) (ho : Odd m) :
    let n := 2*m-1
    (∀ p, Even (n.factorization p)) → 3 ≤ n.primeFactors.card → 3 ∣ n →
    (∀ q : ℕ, q.Prime → q ≠ 3 → q ∣ n → 3^(n.factorization 3+1) ≤ q) →
    sigma 1 n = 3*m →
    ∃ e u : ℕ, 2 ≤ e ∧ Even e ∧ 3^e*u^3 ≤ n ∧
      let K := 3^(e+1)
      let A := u^2
      let C := (K-1) * sigma 1 A
      let y := 2 * (((↑(2*C : ℕ) : ZMod A)⁻¹ * (3 - ↑C)).val) + 1
      let B := (C*y-3) / (K*A)
      K ≤ u ∧ Odd A ∧ ¬ 3 ∣ A ∧ C.Coprime A ∧ K*A ∣ C*y-3 ∧
      1 < B ∧ B ≤ A ∧ A ≤ B^2 ∧ Odd B ∧ IsSquare B ∧ A.Coprime B ∧
      (∀ p : ℕ, p.Prime → p ∣ A*B → K ≤ p) ∧
      3^e*(A*B) = n ∧ (3 ∣ sigma 1 A ∨ 3 ∣ y) ∧ sigma 1 B = y := by
  intro n he hcard h3 hmin hs
  have hn : 0 < n := by dsimp only [n]; omega
  have oddn : Odd n := ⟨m-1, by dsimp only [n]; omega⟩
  have hEq : 2*sigma 1 n = 3*(n+1) := by dsimp only [n] at *; omega
  let e := n.factorization 3
  let K := 3^(e+1)
  obtain ⟨he2,hk,A,B,eq,b1,ble,ale,asq,bsq,co,n3,large,step,sig⟩ :=
    strip_and_balance n hn he hcard h3 hmin hEq
  let C := (K-1)*sigma 1 A
  change C*sigma 1 B = K*(A*B)+3 at step
  have ha : 1 < A := b1.trans_le ble
  have dn : A*B ∣ n := ⟨3^e,eq.symm.trans (mul_comm _ _)⟩
  have oa := Odd.of_dvd_nat oddn ((dvd_mul_right A B).trans dn)
  have ob := Odd.of_dvd_nat oddn ((dvd_mul_left B A).trans dn)
  have na : ¬ 3 ∣ A := fun h => n3 (h.trans (dvd_mul_right A B))
  have cop : C.Coprime A := by
    have tot : (C*sigma 1 B).Coprime A := by
      rw [step, show K*(A*B) = A*(K*B) by ring, Nat.coprime_mul_left_add_left]
      exact Nat.prime_three.coprime_iff_not_dvd.mpr na
    exact tot.of_dvd_left (dvd_mul_right _ _)
  have os : Odd (sigma 1 B) := by
    apply Odd.of_dvd_nat (show Odd (3*m) from (by decide : Odd 3).mul ho)
    rw [← hs, sig]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have recov := recover ha ble hk rfl cop oa os step
  have num : C*sigma 1 B - 3 = B*(K*A) := by
    rw [step, Nat.add_sub_cancel]
    ring
  have ka : 0 < K*A := Nat.mul_pos (by change 0 < 3^(e+1); positivity) (by omega)
  have div := Nat.div_eq_of_eq_mul_left ka num
  have dvd : K*A ∣ C*sigma 1 B-3 := ⟨B, num.trans (mul_comm _ _)⟩
  have car : 3 ∣ sigma 1 A ∨ 3 ∣ sigma 1 B := by
    have k3 : 3 ∣ K := dvd_pow_self _ (by omega : e+1 ≠ 0)
    have nk3 : ¬ 3 ∣ K-1 := by change 27 ≤ K at hk; omega
    have h : 3 ∣ (K-1)*(sigma 1 A*sigma 1 B) := by
      rw [← mul_assoc, show (K-1)*sigma 1 A = C from rfl, step]
      exact dvd_add (dvd_mul_of_dvd_left k3 _) (dvd_refl _)
    exact Nat.prime_three.dvd_mul.mp ((Nat.prime_three.dvd_mul.mp h).resolve_left nk3)
  obtain ⟨u,hu⟩ := asq
  have usq : u^2 = A := by rw [sq, ← hu]
  have le : u ≤ B := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (usq.le.trans ale)
  have ub : 3^e*u^3 ≤ n := by
    rw [← eq, pow_succ u, usq]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le)
  have ku : K ≤ u := by
    have u1 : 1 < u := by
      by_contra! h
      have := Nat.pow_le_pow_left h 2
      omega
    obtain ⟨p,hp,hpu⟩ := Nat.exists_prime_and_dvd u1.ne'
    have hpa : p ∣ A := by rw [hu]; exact dvd_mul_of_dvd_left hpu _
    exact (large p hp (dvd_mul_of_dvd_left hpa _)).trans (Nat.le_of_dvd (by omega) hpu)
  refine ⟨e,u,he2,he 3,ub,?_⟩
  dsimp only
  rw [usq]
  change 2 * ((↑(2*C : ℕ) : ZMod A)⁻¹ * (3 - ↑C)).val + 1 = sigma 1 B at recov
  dsimp only [C,K] at recov div
  rw [recov, div]
  exact ⟨ku,oa,na,cop,dvd,b1,ble,ale,ob,bsq,co,large,eq,car,rfl⟩

theorem main : H1 → H2 → OMA.R_oeis_a190786_R1_H2_R1.H1 := by
  intro h₁ h₂ m hm ho n he hcard h3 hmin hs
  obtain ⟨e,u,he2,hee,_,ku,oa,na,cop,dvd,b1,ble,ale,ob,bsq,co,large,_,car,hy⟩ :=
    necessary_index m hm ho he hcard h3 hmin hs
  by_cases h : 3 ∣ sigma 1 (u^2)
  · exact h₁ e u he2 hee ku oa na h cop dvd b1 ble ale ob bsq co large hy
  · exact h₂ e u he2 hee ku oa na h cop dvd b1 ble ale ob bsq co large (car.resolve_left h) hy

end OMA.R_oeis_a190786_R1_H2_R1_H1_R2
