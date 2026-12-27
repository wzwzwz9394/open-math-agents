import OMAStatements.S_mo_343067

-- Credit: @micmor624
-- Related single-edge test: https://github.com/lefttosolve2/open-math-agents/pull/287667
-- Local parity observation also in the notes by SirMacke and para1lel.

/-!
# A simultaneous radical obstruction for two four-full edges

Write D(n) = n / rad(n)^4. Both odd ends of each edge from the
even vertex have the same residue modulo 16 as their D-values.
The two edges give complementary residues. Within each edge the
D-values are coprime, hence distinct unless they are both one.
This last possibility forces a four-full difference of fourth powers.
Writing the roots as v-u and v+u gives a difference 8uv(u²+v²).
Hence the coprime square triple u²+v² = w has rad(8uvw)² < 2w.
As u,v have opposite parity this radical equals rad(uvw).

Otherwise the least product of the four D-values permitted by
these spacing conditions is 1 * 17 * 15 * 31 = 7905. The four
possible residue pairs are checked below. Two strict AM-GM
inequalities contribute another factor of 16. The new test does
not require four-fullness of the sum of the two odd vertices.
-/

namespace OMA.R_mo_343067_R2

open OMA.S_mo_343067

/-- A near-quality-two ABC test on primitive sums of squares. -/
def H1 : Prop :=
  let R := fun n : ℕ => ∏ p ∈ n.primeFactors, p
  ∀ u v : ℕ, 0 < u → u+1 < v → u.Coprime v → (u+v)%2 = 1 →
    2*(u^2+v^2) ≤ R (8*u*v*(u^2+v^2))^2

/-- Two four-full edges sharing an even summand, with a joint radical bound.
Here R is just the product of the distinct primes. -/
def H2 : Prop :=
  let R := fun n : ℕ => ∏ p ∈ n.primeFactors, p
  ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
    x.Coprime y → x.Coprime z → y.Coprime z →
    x % 16 = 0 → y % 2 = 1 → z % 2 = 1 → (y + z) % 16 = 0 →
    3 < h x → 3 < h y → 3 < h z → 3 < h (x+y) → 3 < h (x+z) →
    126480 * (R x * R y * R (x+y) * (R x * R z * R (x+z)))^4 <
      ((x+y)*(x+z))^3 → False

lemma divide {n : ℕ} (hn : 0 < n) (h4 : 3 < h n) :
    (∏ p ∈ n.primeFactors, p)^4 ∣ n := by
  rw [← Finset.prod_pow]
  have prod := Nat.prod_factorization_pow_eq_self hn.ne'
  rw [Finsupp.prod, Nat.support_factorization] at prod
  conv_rhs => rw [← prod]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  rw [h, dif_pos (show n.primeFactors.Nonempty from ⟨p,hp⟩)] at h4
  exact Nat.pow_dvd_pow p (Nat.le_trans h4 (Finset.inf'_le n.factorization hp))

lemma parity {n : ℕ} (hn : 0 < n) (h4 : 3 < h n) :
    n % 16 = 0 ∨ n % 2 = 1 := by
  by_cases h2 : 2 ∣ n
  · have hd : 2 ∣ (∏ p ∈ n.primeFactors, p) :=
      Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn.ne'⟩)
    exact .inl (Nat.mod_eq_zero_of_dvd ((pow_dvd_pow_of_dvd hd 4).trans (divide hn h4)))
  · omega

lemma coeff {n r u : ℕ} (hn : n % 2 = 1) (eq : n = r^4*u) :
    r % 2 = 1 ∧ u % 16 = n % 16 := by
  have hr : r % 2 = 1 := by
    rw [eq, Nat.mul_mod, Nat.pow_mod] at hn
    by_contra hne
    rw [show r % 2 = 0 by omega] at hn
    simp at hn
  refine ⟨hr, ?_⟩
  have small : ∀ i : Fin 16, i.val % 2 = 1 → i.val^4 % 16 = 1 := by decide
  have : r^4 % 16 = 1 := by
    rw [Nat.pow_mod]
    exact small ⟨r%16, Nat.mod_lt _ (by decide)⟩ (by change r%16%2=1; omega)
  rw [eq, Nat.mul_mod, this, one_mul, Nat.mod_mod]

lemma spacing {u v : ℕ} (hne : u ≠ v) (hmod : u % 16 = v % 16) :
    u%16 * (u%16+16) ≤ u*v := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Nat.mul_le_mul (by omega) (by omega)
  · rw [Nat.mul_comm u v]
    exact Nat.mul_le_mul (by omega) (by omega)

lemma pair_gap {a b c d : ℕ} (hab : a ≠ b) (hcd : c ≠ d)
    (ma : a%16 = b%16) (mc : c%16 = d%16)
    (odd : a%2 = 1) (sum : a%16 + c%16 = 16) :
    7905 ≤ a*b*(c*d) := by
  apply Nat.le_trans _ (Nat.mul_le_mul (spacing hab ma) (spacing hcd mc))
  have tbl : ∀ i : Fin 16, i.val % 2 = 1 →
      7905 ≤ i.val*(i.val+16)*((16-i.val)*(16-i.val+16)) := by decide
  rw [show c%16 = 16-a%16 by omega]
  exact tbl ⟨a%16,Nat.mod_lt _ (by decide)⟩ (by change a%16%2=1; omega)

lemma square_test (exc : H1) {m n x : ℕ} (hm : 1 < m) (hx : 0 < x)
    (cop : m.Coprime n) (om : m%2 = 1) (on' : n%2 = 1) (eq : x + m^4 = n^4)
    (fx : 3 < h x) : False := by
  have mn : m < n := by
    by_contra hle
    have := Nat.pow_le_pow_left (show n ≤ m by omega) 4
    omega
  let u := (n-m)/2
  let v := u+m
  have un : n = u+v := by dsimp [v,u]; omega
  have up : 0 < u := by dsimp [u]; omega
  have vp : u+1 < v := by dsimp [v]; omega
  have cv : u.Coprime v := by
    have dv : u.gcd v ∣ m := by
      rw [show m = v-u by dsimp [v]; omega]
      exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have dn : u.gcd v ∣ n := by
      rw [un]
      exact dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    exact (Nat.Coprime.of_dvd_left dv cop).eq_one_of_dvd dn
  have dif : x = 8*u*v*(u^2+v^2) := by
    have he : x+m^4 = 8*u*v*(u^2+v^2)+m^4 := by
      rw [eq,un]
      dsimp [v]
      ring
    exact Nat.add_right_cancel he
  have lb := exc u v up vp cv (by omega)
  rw [← dif] at lb
  have fourth := Nat.pow_le_pow_left lb 2
  rw [← pow_mul] at fourth
  have ub := Nat.le_of_dvd hx (divide hx fx)
  have am : 2*u*v < u^2+v^2 := by
    dsimp [v]
    nlinarith
  have strict : x < (2*(u^2+v^2))^2 := by
    rw [dif]
    nlinarith only [Nat.mul_lt_mul_of_pos_right am (show 0 < u^2+v^2 by positivity)]
  exact (not_lt.mpr (fourth.trans ub)) strict

lemma separated (exc : H1) {x y r s a b : ℕ}
    (hx : 0 < x) (xy : x.Coprime y) (ox : x%16 = 0) (oy : y%2 = 1)
    (fx : 3 < h x) (fy : 3 < h y)
    (ua : y = r^4*a) (ub : x+y = s^4*b) : a ≠ b := by
  have yz : y.Coprime (x+y) := by
    rw [Nat.Coprime, Nat.gcd_add_self_right]
    exact xy.symm
  rintro rfl
  have da : a ∣ y := ⟨r^4, ua.trans (Nat.mul_comm _ _)⟩
  have db : a ∣ x+y := ⟨s^4, ub.trans (Nat.mul_comm _ _)⟩
  have ha := (Nat.Coprime.of_dvd_left da yz).eq_one_of_dvd db
  have orr := (coeff oy ua).1
  have oss := (coeff (show (x+y)%2=1 by omega) ub).1
  rw [ha, mul_one] at ua ub
  have dr : r ∣ y := by rw [ua]; exact dvd_pow_self _ (by decide)
  have ds : s ∣ x+y := by rw [ub]; exact dvd_pow_self _ (by decide)
  have cop := Nat.Coprime.of_dvd_right ds (Nat.Coprime.of_dvd_left dr yz)
  have rr : 1 < r := by
    by_contra hle
    rw [show r = 1 by omega, one_pow] at ua
    rw [ua] at fy
    simp [h] at fy
  exact square_test exc rr hx cop orr oss (by omega) fx

lemma radical_ratio {x y p q r a b : ℕ}
    (hx : 0 < x) (hne : x ≠ y) (px : p^4 ∣ x)
    (ay : y = q^4*a) (bz : x+y = r^4*b) :
    4*(a*b)*(p*q*r)^4 < (x+y)^3 := by
  have lo : p^4 ≤ x := Nat.le_of_dvd hx px
  have am : 4*x*y < (x+y)^2 := by
    rcases lt_or_gt_of_ne hne with hl | hl
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hl
      rw [hk]
      nlinarith
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hl
      rw [hk]
      nlinarith
  calc
    4*(a*b)*(p*q*r)^4 = 4*p^4*(q^4*a)*(r^4*b) := by ring
    _ = 4*p^4*y*(x+y) := by rw [← ay, ← bz]
    _ ≤ 4*x*y*(x+y) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lo))
    _ < (x+y)^2*(x+y) := Nat.mul_lt_mul_of_pos_right am (by omega)
    _ = (x+y)^3 := by ring

lemma combine {a b r s z w : ℕ} (large : 7905 ≤ a*b)
    (first : 4*a*r^4 < z^3) (second : 4*b*s^4 < w^3) :
    126480 * (r*s)^4 < (z*w)^3 := by
  calc
    126480 * (r*s)^4 ≤ 16*(a*b)*(r*s)^4 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 large)
    _ = 4*a*r^4*(4*b*s^4) := by ring
    _ ≤ z^3*(4*b*s^4) := Nat.mul_le_mul_right _ first.le
    _ < z^3*w^3 := Nat.mul_lt_mul_of_pos_left second (by omega)
    _ = (z*w)^3 := by ring

lemma high_even (exc : H1) (gap : H2) {x y z : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (xy : x.Coprime y) (yz : y.Coprime z) (zx : z.Coprime x)
    (fx : 3 < h x) (fy : 3 < h y) (fz : 3 < h z)
    (fxy : 3 < h (x+y)) (fyz : 3 < h (y+z)) (fzx : 3 < h (z+x))
    (ox : x%16 = 0) : False := by
  have two : 2 ∣ x := by omega
  have oy := Nat.odd_iff.mp (Nat.coprime_two_left.mp (Nat.Coprime.of_dvd_left two xy))
  have oz := Nat.odd_iff.mp (Nat.coprime_two_left.mp (Nat.Coprime.of_dvd_left two zx.symm))
  have osum := (parity (by omega) fyz).resolve_right (by omega)
  rw [Nat.add_comm z x] at fzx
  obtain ⟨a,ea⟩ := divide hy fy
  obtain ⟨b,eb⟩ := divide (by omega) fxy
  obtain ⟨c,ec⟩ := divide hz fz
  obtain ⟨d,ed⟩ := divide (by omega) fzx
  have ab := separated exc hx xy ox oy fx fy ea eb
  have cd := separated exc hx zx.symm ox oz fx fz ec ed
  have ma := (coeff oy ea).2
  have mb := (coeff (show (x+y)%2=1 by omega) eb).2
  have mc := (coeff oz ec).2
  have md := (coeff (show (x+z)%2=1 by omega) ed).2
  have prod := pair_gap ab cd (by omega) (by omega) (by omega) (by omega)
  have low := divide hx fx
  have first := radical_ratio hx (show x ≠ y by omega) low ea eb
  have second := radical_ratio hx (show x ≠ z by omega) low ec ed
  exact gap x y z hx hy hz xy zx.symm yz ox oy oz osum fx fy fz fxy fzx
    (combine prod first second)

theorem main : H1 → H2 → type_of% @OMA.S_mo_343067.main := by
  intro exc gap a b c ha hb hc ab bc ca
  by_contra! bad
  obtain ⟨aa,bb,cc,da,db,dc⟩ := bad
  have ev : a%16 = 0 ∨ b%16 = 0 ∨ c%16 = 0 := by
    have pa := parity ha aa
    have pb := parity hb bb
    have pc := parity hc cc
    have qa := parity (by omega) da
    have qb := parity (by omega) db
    have qc := parity (by omega) dc
    omega
  rcases ev with e | e | e
  · exact high_even exc gap ha hb hc ab bc ca aa bb cc da db dc e
  · exact high_even exc gap hb hc ha bc ca ab bb cc aa db dc da e
  · exact high_even exc gap hc ha hb ca ab bc cc aa bb dc da db e

end OMA.R_mo_343067_R2
