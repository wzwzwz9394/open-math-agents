import OMAReductions.R_oeis_a309358_R1
import Mathlib

/-!
# A small prime base criterion for base-ten Fermat numbers

For N = 10^n + 1 with n = 2^t, put E = (N−1)/5.
The criterion below is exact: N is prime iff Φ₅(a^E) vanishes modulo N
for some prime a with a² < N, a ≠ 5. For the forward implication we use
Euclidean division by the least nonresidue. Conversely the cyclotomic
identity forces the entire factor 5^n into the order at every prime
divisor, as in Pocklington's criterion. The initial range 10 ≤ t ≤ 20
is discharged separately by checking published divisors.
-/

namespace OMA.R_oeis_a309358_R1_H1_R2

/-- The two fixed small bases. -/
def H1 : Prop :=
  ∀ t : ℕ, 21 ≤ t →
    let n := 2^t
    let N := 10^n+1
    let E := 2*10^(n-1)
    ∀ a : ℕ, a = 2 ∨ a = 3 →
      let y := (a : ZMod N)^E
      y^4 + y^3 + y^2 + y + 1 ≠ 0

/-- For a least nonresidue above 5, all smaller positive integers
have E-th power equal to one. -/
def H2 : Prop :=
  ∀ t : ℕ, 21 ≤ t →
    let n := 2^t
    let N := 10^n+1
    let E := 2*10^(n-1)
    ∀ a : ℕ, a.Prime → 7 ≤ a → a^2 < N →
      (∀ b : ℕ, 0 < b → b < a → (b : ZMod N)^E = 1) →
      let y := (a : ZMod N)^E
      y^4 + y^3 + y^2 + y + 1 ≠ 0

theorem least_base {N E : ℕ} (hp : N.Prime) (hE : Even E) (ep : 0 < E) (hlt : E < N-1) :
    ∃ a : ℕ, a.Prime ∧ a^2 < N ∧ (a : ZMod N)^E ≠ 1 ∧
      ∀ b : ℕ, 0 < b → b < a → (b : ZMod N)^E = 1 := by
  classical
  let : Fact N.Prime := ⟨hp⟩
  have ex : ∃ a : ℕ, 0 < a ∧ a < N ∧ (a : ZMod N)^E ≠ 1 := by
    obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod N)ˣ)
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp] at hg
    refine ⟨(g : ZMod N).val, Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr g.ne_zero),
      ZMod.val_lt _, ?_⟩
    rw [ZMod.natCast_zmod_val]
    intro h
    have h' : g^E = 1 := Units.ext (by simpa using h)
    have hd := orderOf_dvd_of_pow_eq_one h'
    rw [hg] at hd
    exact (not_le.mpr hlt) (Nat.le_of_dvd ep hd)
  let a := Nat.find ex
  obtain ⟨ha,an,hn⟩ := Nat.find_spec ex
  change 0 < a at ha
  change a < N at an
  change (a : ZMod N)^E ≠ 1 at hn
  have least : ∀ b : ℕ, 0 < b → b < a → (b : ZMod N)^E = 1 := by
    intro b hb hba
    by_contra h
    exact Nat.find_min ex hba ⟨hb, hba.trans an, h⟩
  have a1 : 1 < a := by
    by_contra! he
    simp [show a = 1 by omega] at hn
  have pr : a.Prime := by
    refine Nat.prime_def_lt.mpr ⟨a1, ?_⟩
    intro b hb hba
    by_contra ne
    have bp := Nat.pos_of_dvd_of_pos hba ha
    have cc := least (a/b) (Nat.div_pos hb.le bp) (Nat.div_lt_self ha (by omega))
    apply hn
    rw [← Nat.div_mul_cancel hba, Nat.cast_mul, mul_pow, cc, least b bp hb, one_mul]
  refine ⟨a,pr,?_,hn,least⟩
  have nd : ¬a ∣ N := fun hd => (hp.eq_one_or_self_of_dvd a hd).elim
    (by omega) (by omega)
  have rp : 0 < N%a := Nat.pos_of_ne_zero (fun h => nd (Nat.dvd_of_mod_eq_zero h))
  have eq : a*(N/a) + N%a = N := by rw [add_comm, Nat.mod_add_div]
  by_contra! h
  have lt : N < a*a := by
    rw [sq] at h
    exact lt_of_le_of_ne h (fun e => nd ⟨a,e⟩)
  have qm := least (N/a) (Nat.div_pos an.le ha) ((Nat.div_lt_iff_lt_mul ha).mpr lt)
  have rm := least (N%a) rp (Nat.mod_lt N ha)
  have id : (a : ZMod N) * ↑(N/a) = - ↑(N%a) := by
    rw [eq_neg_iff_add_eq_zero, ← Nat.cast_mul, ← Nat.cast_add, eq, ZMod.natCast_self]
  have hh := congrArg (fun z : ZMod N => z^E) id
  rw [mul_pow, qm, mul_one, hE.neg_pow, rm] at hh
  exact hn hh

theorem witness {t : ℕ} (hp : (10^(2^t)+1).Prime) :
    let n := 2^t
    let N := 10^n+1
    let E := 2*10^(n-1)
    ∃ a : ℕ, a.Prime ∧ a^2 < N ∧ a ≠ 5 ∧
      (∀ b : ℕ, 0 < b → b < a → (b : ZMod N)^E = 1) ∧
      let y := (a : ZMod N)^E
      y^4 + y^3 + y^2 + y + 1 = 0 := by
  intro n N E
  change N.Prime at hp
  let : Fact N.Prime := ⟨hp⟩
  have hn : 0 < n := by unfold n; positivity
  have ep : 0 < E := by unfold E; positivity
  have e5 : E*5 = 10^n := by
    unfold E
    rw [show 2*10^(n-1)*5 = 10^(n-1)*10 by ring, ← pow_succ, Nat.sub_add_cancel hn]
  have eq : E*5 = N-1 := by simpa [N] using e5
  obtain ⟨a,pr,small,ne,least⟩ := least_base hp (even_two.mul_right _) ep (by omega)
  have aN : a < N := by nlinarith [pr.two_le]
  have a0 : (a : ZMod N) ≠ 0 := fun h =>
    (not_le.mpr aN) (Nat.le_of_dvd pr.pos ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have nt : (10 : ZMod N)^n = -1 := by
    rw [eq_neg_iff_add_eq_zero, ← Nat.cast_ofNat (n := 10), ← Nat.cast_pow,
      ← Nat.cast_succ]
    exact ZMod.natCast_self N
  have dt : n ∣ 10^(n-1) := by
    have ht : t ≤ n-1 := Nat.le_sub_one_of_lt (Nat.lt_two_pow_self (n := t))
    exact (Nat.pow_dvd_pow 2 ht).trans (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) _)
  have ten : (10 : ZMod N)^E = 1 := by
    obtain ⟨b,hb⟩ := dt
    unfold E
    rw [hb, show 2*(n*b) = n*2*b by ring, pow_mul, pow_mul, nt]
    simp
  have not5 : a ≠ 5 := by
    intro h
    have h2 := least 2 (by decide) (by omega)
    rw [show (10 : ZMod N) = (↑(2:ℕ))*(↑(5:ℕ)) by norm_num, mul_pow, h2, one_mul] at ten
    exact ne (h.symm ▸ ten)
  refine ⟨a,pr,small,not5,least,?_⟩
  intro y
  have fy : y^5 = 1 := by
    unfold y
    rw [← pow_mul, eq, ZMod.pow_card_sub_one_eq_one a0]
  apply (mul_eq_zero.mp (show (y-1)*(y^4 + y^3 + y^2 + y + 1) = 0 by
    linear_combination fy)).resolve_left
  exact sub_ne_zero.mpr ne

/-- No false positives, even without the restrictions on the base.
This direction holds for all positive exponents n. -/
theorem of_witness {n a : ℕ} (hn : 0 < n)
    (h : let y := (a : ZMod (10^n+1))^(2*10^(n-1))
         y^4 + y^3 + y^2 + y + 1 = 0) :
    (10^n+1).Prime := by
  let N := 10^n+1
  let E := 2*10^(n-1)
  have e5 : E*5 = 10^n := by
    unfold E
    rw [show 2*10^(n-1)*5 = 10^(n-1)*10 by ring, ← pow_succ, Nat.sub_add_cancel hn]
  have n1 : 1 < N := by unfold N; exact Nat.lt_add_of_pos_left (by positivity)
  by_contra hc
  let q := N.minFac
  have hq : q.Prime := Nat.minFac_prime n1.ne'
  let : Fact q.Prime := ⟨hq⟩
  have qN : q ∣ N := Nat.minFac_dvd _
  have nq : ¬q ∣ 5 := by
    intro h5
    have d : q ∣ 10^n := e5 ▸ dvd_mul_of_dvd_right h5 E
    have := Nat.dvd_sub qN d
    simp [N] at this
    exact hq.ne_one this
  let x := (a : ZMod q)
  let y := x^E
  have hy : y^4 + y^3 + y^2 + y + 1 = 0 := by
    simpa only [map_add,map_one,map_zero,map_pow,map_natCast] using congrArg (ZMod.castHom qN (ZMod q)) h
  have ne : y ≠ 1 := by
    intro he
    rw [he] at hy
    apply nq
    apply (ZMod.natCast_eq_zero_iff 5 q).mp
    norm_num at hy ⊢
    exact hy
  have xp : x^(10^n) = 1 := by
    rw [← e5, pow_mul]
    change y^5 = 1
    linear_combination (y-1)*hy
  have x0 : x ≠ 0 := by
    intro hz
    simp [hz] at xp
  obtain ⟨r,hr⟩ := orderOf_dvd_of_pow_eq_one xp
  have r5 : ¬ 5 ∣ r := by
    rintro ⟨b,rfl⟩
    have ed : E = orderOf x * b := by
      apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 5)
      rw [e5, hr]
      ring
    exact ne (by unfold y; rw [ed, pow_mul, pow_orderOf_eq_one, one_pow])
  have dg : 5^n ∣ orderOf x := by
    have co := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr r5
    apply (co.pow_left n).dvd_of_dvd_mul_right
    rw [← hr]
    exact pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _
  have q1 : 5^n ≤ q-1 := Nat.le_of_dvd (by have := hq.two_le; omega)
    (dg.trans (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one x0)))
  have sqle : q^2 ≤ N := Nat.minFac_sq_le_self n1.le hc
  have sqgt : 10^n < (5^n)^2 := by
    rw [← pow_mul, mul_comm n, pow_mul]
    exact Nat.pow_lt_pow_left (by norm_num) hn.ne'
  have qq : (5^n)^2 < q^2 := Nat.pow_lt_pow_left (by omega) (by decide)
  unfold N at sqle
  omega

theorem criterion (t : ℕ) :
    let n := 2^t
    let N := 10^n+1
    let E := 2*10^(n-1)
    N.Prime ↔ ∃ a : ℕ, a.Prime ∧ a^2 < N ∧ a ≠ 5 ∧
      (∀ b : ℕ, 0 < b → b < a → (b : ZMod N)^E = 1) ∧
      let y := (a : ZMod N)^E
      y^4 + y^3 + y^2 + y + 1 = 0 := by
  intro n N E
  refine ⟨witness, ?_⟩
  rintro ⟨a,_,_,_,_,hy⟩
  exact of_witness (n := 2^t) (a := a) (by positivity) hy

-- Source: https://oeis.org/A102050 (data and comments for indices 10–20).
-- Credit: OEIS A102050, Jeppe Stig Nielsen, Chai Wah Wu and Max Alekseyev.
-- See also @pRizz's note 2265285 on this step. Only divisibility is needed.
theorem initial {t : ℕ} (ht : 10 ≤ t) (hi : t ≤ 20) :
    ¬ (10^(2^t)+1).Prime := by
  have cert : ∃ d : ℕ, 2 ≤ d ∧ d ≤ 10^40 ∧
      ((fun x : ℕ => x^2 % d)^[t] (10 % d) + 1) % d = 0 := by
    interval_cases t
    · exact ⟨1856104284667693057, by decide, by decide, by decide +kernel⟩
    · exact ⟨106907803649, by decide, by decide, by decide +kernel⟩
    · exact ⟨458924033, by decide, by decide, by decide +kernel⟩
    · exact ⟨3635898263938497962802538435084289, by decide, by decide, by decide +kernel⟩
    · exact ⟨1702047085242613845984907230501142529, by decide, by decide, by decide +kernel⟩
    · exact ⟨65537, by decide, by decide, by decide +kernel⟩
    · exact ⟨8257537, by decide, by decide, by decide +kernel⟩
    · exact ⟨175636481, by decide, by decide, by decide +kernel⟩
    · exact ⟨639631361, by decide, by decide, by decide +kernel⟩
    · exact ⟨70254593, by decide, by decide, by decide +kernel⟩
    · exact ⟨167772161, by decide, by decide, by decide +kernel⟩
  obtain ⟨d,hd,ds,h⟩ := cert
  have aux (k : ℕ) : 10^(2^k) % d = (fun x : ℕ => x^2 % d)^[k] (10 % d) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ 2, pow_mul, Nat.pow_mod _ 2 d, ih, Function.iterate_succ_apply']
  have dd : d ∣ 10^(2^t)+1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, aux, Nat.mod_eq_of_lt (show 1 < d by omega)]
    exact h
  have lo : 40 ≤ 2^t := (by decide : 40 ≤ 2^10).trans (Nat.pow_le_pow_right (by decide) ht)
  exact Nat.not_prime_of_dvd_of_lt dd hd
    (Nat.lt_succ_of_le (ds.trans (Nat.pow_le_pow_right (by decide) lo)))

theorem main : H1 → H2 → OMA.R_oeis_a309358_R1.H1 := by
  intro h₁ h₂ t ht hp
  by_cases hi : t ≤ 20
  · exact initial ht hi hp
  have ht' : 21 ≤ t := by omega
  obtain ⟨a,ha,lt,ne,minimal,hy⟩ := (criterion t).mp hp
  by_cases small : a = 2 ∨ a = 3
  · exact h₁ t ht' a small hy
  · have a7 : 7 ≤ a := by
      by_contra! hn
      have := ha.two_le
      interval_cases a <;> first | omega | norm_num at ha
    exact h₂ t ht' a ha a7 lt minimal hy

end OMA.R_oeis_a309358_R1_H1_R2
