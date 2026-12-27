import OMAReductions.R_oeis_a190786_R1_H2_R1
import Mathlib

/-!
# Balanced unitary divisors in A190786

For a putative solution n, group whole prime powers into coprime squares
A and B with B ≤ A ≤ B². Thus A³ ≤ n². From A alone recover the odd value
σ(B) by a single modular inverse, and then B by a division. The complement
need not be a prime power. In a bounded search n ≤ X this only requires
square indices A ≤ X^(2/3).
-/

-- Credit: @kumagi

namespace OMA.R_oeis_a190786_R1_H2_R1_H2_R2

open Finset ArithmeticFunction

/-- Three divides the sum of divisors on the larger side. -/
def H1 : Prop :=
  ∀ A : ℕ, 1 < A → Odd A → IsSquare A → ¬ 3 ∣ A →
    (2 * sigma 1 A).Coprime A → 3 ∣ sigma 1 A →
    let j := (((↑(4 * sigma 1 A : ℕ) : ZMod A)⁻¹ * (3 - ↑(2 * sigma 1 A : ℕ))).val)
    let y := 2*j + 1
    let B := (2 * sigma 1 A * y - 3) / (3*A)
    3*A ∣ 2 * sigma 1 A * y - 3 → 1 < B → B ≤ A → A ≤ B^2 →
    Odd B → IsSquare B → ¬ 3 ∣ B → A.Coprime B → 4 ≤ (A*B).primeFactors.card →
    sigma 1 B ≠ y

/-- Three divides the reconstructed sum on the smaller side. -/
def H2 : Prop :=
  ∀ A : ℕ, 1 < A → Odd A → IsSquare A → ¬ 3 ∣ A →
    (2 * sigma 1 A).Coprime A → ¬ 3 ∣ sigma 1 A →
    let j := (((↑(4 * sigma 1 A : ℕ) : ZMod A)⁻¹ * (3 - ↑(2 * sigma 1 A : ℕ))).val)
    let y := 2*j + 1
    let B := (2 * sigma 1 A * y - 3) / (3*A)
    3*A ∣ 2 * sigma 1 A * y - 3 → 1 < B → B ≤ A → A ≤ B^2 →
    Odd B → IsSquare B → ¬ 3 ∣ B → A.Coprime B → 4 ≤ (A*B).primeFactors.card →
    3 ∣ y → sigma 1 B ≠ y

theorem sigma_lower {n : ℕ} (hn : 0 < n) : n ≤ sigma 1 n := by
  rw [sigma_one_apply]
  exact single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self n hn.ne')

/-- An individual full block P=p^e cannot dominate: σ(P) divides 3(t+p)
because pP−1 is a multiple of σ(P), where t=n/P. -/
theorem block_bound {p e t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 2 ≤ e)
    (ht : 8 ≤ t) (hc : t.Coprime (p^e))
    (hs : 2 * sigma 1 (t*p^e) = 3 * (t*p^e+1)) :
    (p^e)^3 ≤ (t*p^e)^2 := by
  have hgeom : sigma 1 (p^e) * (p-1) + 1 = p^e*p := by
    rw [sigma_one_apply_prime_pow hp, geom_sum_mul_of_one_le hp.one_lt.le, pow_succ]
    exact Nat.sub_add_cancel (by have := hp.pos; exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  rw [isMultiplicative_sigma.2 hc] at hs
  have dvd : sigma 1 (p^e) ∣ 3*(t+p) := by
    have hx : sigma 1 (p^e) ∣ 3*(t+p) + sigma 1 (p^e)*(3*t*(p-1)) := by
      refine ⟨2*sigma 1 t*p, ?_⟩
      nlinarith only [congrArg (fun u => u*p) hs, congrArg (fun u => 3*t*u) hgeom]
    simpa using Nat.dvd_sub hx (dvd_mul_right (sigma 1 (p^e)) (3*t*(p-1)))
  have bound := (sigma_lower (n := p^e) (by positivity)).trans (Nat.le_of_dvd (by omega) dvd)
  have lo : 5*p ≤ p^e := by
    exact (Nat.mul_le_mul_right p hp5).trans (by rw [← sq]; exact Nat.pow_le_pow_right hp.pos he)
  have ht2 : p^e ≤ t^2 := by nlinarith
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

private theorem balanced {n : ℕ} (hn : 0 < n) (ho : Odd n)
    (he : ∀ p, Even (n.factorization p)) (hc : 4 ≤ n.primeFactors.card)
    (h3 : ¬ 3 ∣ n) (hs : 2 * sigma 1 n = 3*(n+1)) :
    ∃ A B : ℕ, A*B = n ∧ 1 < B ∧ B ≤ A ∧ A ≤ B^2 ∧
      IsSquare A ∧ IsSquare B ∧ A.Coprime B := by
  let s := n.primeFactors
  let w := fun p => p ^ n.factorization p
  have hw : ∏ p ∈ s, w p = n := (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hn1 : 1 < n := by
    by_contra! h
    have : n = 1 := by omega
    simp [this] at hc
  have props (p : ℕ) (hp : p ∈ s) : p.Prime ∧ 5 ≤ p ∧ 2 ≤ n.factorization p ∧ 25 ≤ w p := by
    obtain ⟨pr, dv, nz⟩ := Nat.mem_primeFactors.mp hp
    have ep := pr.factorization_pos_of_dvd nz dv
    have ep2 : 2 ≤ n.factorization p := by obtain ⟨a,ha⟩ := he p; omega
    have p5 : 5 ≤ p := by
      have op := Odd.of_dvd_nat ho dv
      have p2 := pr.two_le
      obtain ⟨j,hj⟩ := op
      by_contra! h
      have : p = 3 := by omega
      exact h3 (this ▸ dv)
    exact ⟨pr,p5,ep2,(Nat.pow_le_pow_left p5 2).trans (Nat.pow_le_pow_right pr.pos ep2)⟩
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
      dsimp only [s]
      omega
    obtain ⟨q,hq⟩ := ne
    have ht : 8 ≤ t := le_trans (show 8 ≤ 25 by decide)
      ((props q (mem_sdiff.mp hq).1).2.2.2.trans (Nat.le_of_dvd tp (dvd_prod_of_mem w hq)))
    obtain ⟨pr,p5,ep,_⟩ := props p hp
    have hst : 2 * sigma 1 (t*w p) = 3*(t*w p+1) := by rw [eq]; exact hs
    exact (block_bound pr p5 ep ht cop hst).trans (by rw [show t*p^n.factorization p = n from eq])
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

/-- Recovery uses only the larger factor A, via the least residue of
(3−2σ(A))/(4σ(A)) modulo A. The odd representative is forced by the size bound. -/
theorem recover {A B : ℕ} (ha : 1 < A) (hle : B ≤ A)
    (hco : (2 * sigma 1 A).Coprime A) (hao : Odd A) (ho : Odd (sigma 1 B))
    (hs : 2 * sigma 1 A * sigma 1 B = 3*(A*B+1)) :
    let j := (((↑(4 * sigma 1 A : ℕ) : ZMod A)⁻¹ * (3 - ↑(2 * sigma 1 A : ℕ))).val)
    2*j + 1 = sigma 1 B := by
  have ub : sigma 1 B < 2*A := by
    by_contra! h
    have p := Nat.mul_le_mul (sigma_lower (n := A) (by omega)) h
    nlinarith [Nat.mul_le_mul_left A hle]
  have c4 : (4 * sigma 1 A).Coprime A := by
    rw [show 4 * sigma 1 A = 2 * (2 * sigma 1 A) by ring]
    exact (Nat.coprime_two_left.mpr hao).mul_left hco
  obtain ⟨j,hj⟩ := ho
  have hjl : j < A := by omega
  have eq : 4 * sigma 1 A * j + 2 * sigma 1 A = 3*(A*B+1) := by
    rw [hj] at hs
    nlinarith
  have em := congrArg (fun t : ℕ => (t : ZMod A)) eq
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
    Nat.cast_one, mul_one] at em
  have res : (↑(4 * sigma 1 A : ℕ) : ZMod A) * (j : ZMod A) =
      3 - ↑(2 * sigma 1 A : ℕ) := by
    apply eq_sub_iff_add_eq.mpr
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using em
  have inv := ZMod.coe_mul_inv_eq_one _ c4
  dsimp only
  rw [← res, ← mul_assoc, mul_comm _ (↑(4 * sigma 1 A : ℕ) : ZMod A), inv, one_mul,
    ZMod.val_natCast_of_lt hjl]
  exact hj.symm

/-- Necessary certificate for a bounded search. For n ≤ M³ the single free
index u is at most M, and both B and its required divisor sum are computed. -/
theorem necessary_index (m M : ℕ) (hm : 0 < m) (ho : Odd m) :
    let n := 2*m-1
    (∀ p, Even (n.factorization p)) → 4 ≤ n.primeFactors.card → ¬ 3 ∣ n →
    sigma 1 n = 3*m → n ≤ M^3 →
    ∃ u : ℕ, u ≤ M ∧
      let A := u^2
      let j := (((↑(4 * sigma 1 A : ℕ) : ZMod A)⁻¹ * (3 - ↑(2 * sigma 1 A : ℕ))).val)
      let y := 2*j+1
      let B := (2 * sigma 1 A * y - 3) / (3*A)
      1 < A ∧ Odd A ∧ ¬ 3 ∣ A ∧ (2 * sigma 1 A).Coprime A ∧
      3*A ∣ 2 * sigma 1 A * y - 3 ∧ 1 < B ∧ B ≤ A ∧ A ≤ B^2 ∧
      Odd B ∧ IsSquare B ∧ ¬ 3 ∣ B ∧ A.Coprime B ∧ 4 ≤ (A*B).primeFactors.card ∧
      A*B = n ∧ (3 ∣ sigma 1 A ∨ 3 ∣ y) ∧ sigma 1 B = y := by
  intro n he hcard h3 hs hM
  have hn : 0 < n := by dsimp only [n]; omega
  have oddn : Odd n := ⟨m-1, by dsimp only [n]; omega⟩
  have hEq : 2*sigma 1 n = 3*(n+1) := by dsimp only [n] at *; omega
  obtain ⟨A,B,eq,b1,ble,ale,asq,bsq,co⟩ := balanced hn oddn he hcard h3 hEq
  have ha : 1 < A := b1.trans_le ble
  have da : A ∣ n := ⟨B,eq.symm⟩
  have db : B ∣ n := ⟨A,eq.symm.trans (mul_comm _ _)⟩
  have a3 : ¬ 3 ∣ A := fun h => h3 (h.trans da)
  have b3 : ¬ 3 ∣ B := fun h => h3 (h.trans db)
  have oa := Odd.of_dvd_nat oddn da
  have ob := Odd.of_dvd_nat oddn db
  have sig : sigma 1 A * sigma 1 B = 3*m := by
    rw [← isMultiplicative_sigma.2 co, eq, hs]
  have step : 2*sigma 1 A*sigma 1 B = 3*(A*B+1) := by
    rw [mul_assoc, ← isMultiplicative_sigma.2 co, eq, hEq]
  have cop : (2*sigma 1 A).Coprime A := by
    have tot : (2*sigma 1 A*sigma 1 B).Coprime n := by
      rw [step, eq]
      exact (Nat.prime_three.coprime_iff_not_dvd.mpr h3).mul_left
        (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _))
    exact (tot.of_dvd_left (dvd_mul_right _ _)).of_dvd_right da
  have os : Odd (sigma 1 B) := by
    apply Odd.of_dvd_nat (show Odd (3*m) from (by decide : Odd 3).mul ho)
    rw [← sig]
    exact dvd_mul_left _ _
  have recov := recover ha ble cop oa os step
  have num : 2*sigma 1 A*sigma 1 B - 3 = B*(3*A) := by
    rw [step, show 3*(A*B+1) = B*(3*A)+3 by ring]
    omega
  have div := Nat.div_eq_of_eq_mul_left (by omega : 0 < 3*A) num
  have dvd : 3*A ∣ 2*sigma 1 A*sigma 1 B-3 := ⟨B, num.trans (mul_comm _ _)⟩
  have card : 4 ≤ (A*B).primeFactors.card := by rw [eq]; exact hcard
  obtain ⟨u,hu⟩ := asq
  have usq : u^2 = A := by rw [sq, ← hu]
  have le : u ≤ B := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (usq.le.trans ale)
  have bound : u ≤ M := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    calc
      u^3 = A*u := by rw [pow_succ, usq]
      _ ≤ A*B := Nat.mul_le_mul_left A le
      _ ≤ M^3 := eq.le.trans hM
  refine ⟨u,bound,?_⟩
  dsimp only at recov ⊢
  rw [usq, recov, div]
  exact ⟨ha,oa,a3,cop,dvd,b1,ble,ale,ob,bsq,b3,co,card,eq,
    Nat.prime_three.dvd_mul.mp ⟨m,sig⟩, rfl⟩

theorem main : H1 → H2 → OMA.R_oeis_a190786_R1_H2_R1.H2 := by
  intro h₁ h₂ m hm ho n he hcard h3 hs
  obtain ⟨u, _, ha, oa, a3, cop, dvd, b1, ble, ale, ob, bsq, b3, co, card, _, h3s, hy⟩ :=
    necessary_index m n hm ho he hcard h3 hs (Nat.le_self_pow (by decide) n)
  have asq : IsSquare (u^2) := ⟨u, sq u⟩
  by_cases h : 3 ∣ sigma 1 (u^2)
  · exact h₁ _ ha oa asq a3 cop h dvd b1 ble ale ob bsq b3 co card hy
  · exact h₂ _ ha oa asq a3 cop h dvd b1 ble ale ob bsq b3 co card (h3s.resolve_left h) hy

end OMA.R_oeis_a190786_R1_H2_R1_H2_R2
