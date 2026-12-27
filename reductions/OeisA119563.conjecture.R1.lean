import FormalConjectures.OEIS.«119563»

-- Reduction OeisA119563.conjecture.R1 of Sum of Fermat number and Mersenne number minus 1: $2^{2^n} + 2^n - 1$
-- Credit: @evowizz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_OeisA119563_conjecture_R1

-- Write n = m+3 and t = 2^(2^(m+2)), so a(n) = t^2 + 2^n - 1.
-- The midpoint of a factor pair is a multiple of four, strictly above t.
-- If it equals t+4r and the half difference is y, the square y^2 is
-- prescribed. For each of the 180 phases and 28 small offsets, find a
-- modulus that rules out every residue of y. Only kernel reduction is used.
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem wheel :
    (List.range 180).all (fun i => (List.range 28).all (fun j =>
      let r := j+1
      let t := 2 ^ (2 ^ (i+2) % 180)
      [3,5,7,11,13,19,31,37,41,61,73,109,151,181,331,631].any (fun p : Nat =>
        (2^180 % p == 1) && (0 < p) &&
        (List.range p).all (fun b =>
          (b^2 + 2^(i+3)) % p != (8*r*t + 16*r^2 + 1) % p)))) = true := by
  decide +kernel

private theorem pow_period {p : Nat} (h : Nat.ModEq p (2^180) 1) (k : Nat) :
    Nat.ModEq p (2^k) (2^(k%180)) := by
  have hh := (h.pow (k / 180)).mul_left (2^(k % 180))
  rw [one_pow, mul_one, <- pow_mul, <- pow_add, Nat.mod_add_div] at hh
  exact hh

-- The inner exponent has already absorbed the factor 4 of 180.
private theorem inner_period (m : Nat) :
    Nat.ModEq 180 (2^(m+2)) (2^(m%180+2)) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m < 180
    next => rw [Nat.mod_eq_of_lt h]
    have hx : Nat.ModEq 180 (2^(180+2)) (2^2) := by decide
    have hh := hx.mul_left (2^(m-180))
    rw [<- pow_add, <- pow_add, show m-180+(180+2) = m+2 by omega] at hh
    exact hh.trans (by simpa only [show (m-180)%180 = m%180 by omega] using ih (m-180) (by omega))

theorem offset_bound (m r y : Nat) (hr : 0 < r)
    (he : y^2 + 2^(m+3) = 8*r*2^(2^(m+2)) + 16*r^2 + 1) :
    29 <= r := by
  by_contra! h
  obtain _ | j := r
  next => omega
  have hw := List.all_eq_true.mp wheel (m%180) (List.mem_range.mpr (by omega))
  have hj := List.all_eq_true.mp hw j (List.mem_range.mpr (by omega))
  have hex := List.any_eq_true.mp hj
  have hp := hex.choose_spec.2
  generalize hex.choose = p at hp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  have hbad := hp.2
  have hpos : 0 < p := hp.1.2
  have hp : 2^180 % p = 1 := hp.1.1
  have h1 : Nat.ModEq p (2^180) 1 := by
    change 2^180 % p = 1 % p
    rw [hp]
    have hgt : 1 < p := by have := Nat.mod_lt (2^180) hpos; omega
    rw [Nat.mod_eq_of_lt hgt]
  have hu := (pow_period h1 m).mul_right (2^3)
  rw [<- pow_add, <- pow_add] at hu
  have ht := pow_period h1 (2^(m+2))
  rw [show 2^(m+2) % 180 = 2^(m%180+2) % 180 from inner_period m] at ht
  have hh := ((Nat.mod_modEq y p).pow 2).add hu.symm
  rw [he] at hh
  have hm := hh.trans (((ht.mul_left (8*(j+1))).add_right (16*(j+1)^2)).add_right 1)
  have hc := List.all_eq_true.mp hbad (y%p) (List.mem_range.mpr (Nat.mod_lt _ hpos))
  exact (bne_iff_ne.mp hc) hm

open OeisA119563

private theorem factor_sum (u v : Nat) (hu : u*v % 8 = 7) : (u+v) % 8 = 0 := by
  have ht : forall b c : Fin 8, b.val * c.val % 8 = 7 -> (b.val+c.val) % 8 = 0 := by
    decide
  rw [Nat.add_mod]
  rw [Nat.mul_mod] at hu
  exact ht (Fin.ofNat 8 u) (Fin.ofNat 8 v) hu

private theorem scale (m : Nat) :
    2^(2^(m+2)) % 4 = 0 /\
    a (m+3) + 1 = (2^(2^(m+2)))^2 + 2^(m+3) := by
  have ht : 4 <= 2^(m+2) := by
    rw [pow_add]
    have : 0 < 2^m := by positivity
    omega
  constructor
  next =>
    exact Nat.mod_eq_zero_of_dvd (show Dvd.dvd (2^2) (2^(2^(m+2))) from
      pow_dvd_pow 2 (by omega))
  next =>
    unfold a
    rw [<- pow_mul, <- pow_succ, show m+2+1 = m+3 by omega]
    exact Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))

private theorem midpoint_mod (m u v : Nat) (hu : u*v = a (m+3)) :
    (u+v) % 8 = 0 := by
  have eq := (scale m).2
  rw [<- hu] at eq
  have h8 : 2^(m+3) % 8 = 0 :=
    Nat.mod_eq_zero_of_dvd (show Dvd.dvd (2^3) (2^(m+3)) from pow_dvd_pow 2 (by omega))
  have h4 := (scale m).1
  have ht : (2^(2^(m+2)))^2 % 8 = 0 := by
    have hh := Nat.dvd_of_mod_eq_zero h4
    have hk := hh.choose_spec
    rw [hk, mul_pow]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (by decide : Dvd.dvd 8 (4^2)) _)
  have he := congrArg (fun z : Nat => z % 8) eq
  simp only [Nat.add_mod _ (2^(m+3)) 8, ht, h8] at he
  apply factor_sum
  omega

theorem separation (m u v : Nat) (hu : u*v = a (m+3)) (ho : u <= v) :
    let t := 2^(2^(m+2))
    let r := ((u+v)/2-t)/4
    let y := (v-u)/2
    29 <= r /\ u+y = t+4*r /\ v = t+4*r+y /\
      y^2 + 2^(m+3) = 8*r*t + 16*r^2 + 1 := by
  let t := 2^(2^(m+2))
  let x := (u+v)/2
  let y := (v-u)/2
  let r := (x-t)/4
  have hm := midpoint_mod m u v hu
  have ht : t % 4 = 0 := (scale m).1
  have hx : u+y = x := by unfold x y; omega
  have hv : v = x+y := by unfold x y; omega
  have hs : u*v + y^2 = x^2 := by rw [hv, <- hx]; ring
  have he : u*v+1 = t^2 + 2^(m+3) := by rw [hu]; exact (scale m).2
  have h8 : 8 <= 2^(m+3) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 <= m+3)
  have htx : t < x := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hr : x = t + 4*r := by
    have : x % 4 = 0 := by unfold x; omega
    unfold r
    omega
  have hpos : 0 < r := by omega
  have hy : y^2 + 2^(m+3) = 8*r*t + 16*r^2 + 1 := by
    rw [hr] at hs
    nlinarith only [he, hs]
  exact And.intro (offset_bound m r y hpos hy)
    (And.intro (hx.trans hr) (And.intro (by change v = t+4*r+y; omega) hy))

-- Quantitative gap for every factorization, without either hypothesis.
theorem gap (m u v : Nat) (hu : u*v = a (m+3)) (ho : u <= v) :
    2^(2^(m+2)) + 116 <= (u+v)/2 := by
  have hh := (separation m u v hu ho).1
  omega

-- The first question is a sieve up to the cube root. A survivor
-- has at most two prime factors counted with multiplicity.
def H1 : Prop :=
  forall k : Nat, exists m : Nat, k < m /\
    a (m+3) < (a (m+3)).minFac ^ 3

-- The second question only concerns balanced pairs of primes.
-- Their midpoint is at least t+116. The half difference y must
-- hit a square in the indicated quadratic progression.
def H2 : Prop :=
  exists k : Nat, forall m r y : Nat, k < m -> 29 <= r ->
    let t := 2^(2^(m+2))
    let u := t+4*r-y
    let v := t+4*r+y
    u.Prime -> v.Prime -> v < u^2 ->
      y^2 + 2^(m+3) = 8*r*t + 16*r^2 + 1 -> False

private theorem cofactor {N : Nat} (hn : 2 <= N) (hc : Not N.Prime)
    (hs : N < N.minFac^3) :
    (N/N.minFac).Prime /\ N/N.minFac < N.minFac^2 := by
  let u := N.minFac
  let v := N/u
  have hp : u.Prime := Nat.minFac_prime (by omega)
  have he : u*v = N := Nat.mul_div_cancel' (Nat.minFac_dvd N)
  have hlt : v < u^2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le u)
    rw [he, <- pow_succ']
    exact hs
  refine And.intro ?_ hlt
  change v.Prime
  have hge : u <= v := Nat.minFac_le_div (by omega) hc
  have hv : 2 <= v := hp.two_le.trans hge
  by_contra hvp
  have hd : Dvd.dvd v N := by rw [<- he]; exact dvd_mul_left _ _
  have hx : u <= v.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (by omega : Not (v = 1))).two_le ((Nat.minFac_dvd v).trans hd)
  exact (not_le_of_gt hlt) ((Nat.pow_le_pow_left hx 2).trans
    (Nat.minFac_sq_le_self (by omega) hvp))

theorem main : H1 → H2 → type_of% @OeisA119563.conjecture := by
  intro h1 h2
  apply Set.infinite_iff_exists_gt.mpr
  intro b
  let k := h2.choose
  have hk := h2.choose_spec
  have hs := h1 (max b k)
  let m := hs.choose
  have hkm : max b k < m := hs.choose_spec.1
  let N := a (m+3)
  have hrough : N < N.minFac^3 := hs.choose_spec.2
  refine Exists.intro (m+3) (And.intro ?_ (by omega))
  change N.Prime
  by_contra hc
  have hn : 2 <= N := by
    have hh := (scale m).2
    have h8 : 8 <= 2^(m+3) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 <= m+3)
    unfold N
    omega
  let u := N.minFac
  let v := N/u
  have he : u*v = N := Nat.mul_div_cancel' (Nat.minFac_dvd N)
  have hu : u.Prime := Nat.minFac_prime (by omega)
  have hv := cofactor hn hc hrough
  have sep := separation m u v he (Nat.minFac_le_div (by omega) hc)
  let t := 2^(2^(m+2))
  let r := ((u+v)/2-t)/4
  let y := (v-u)/2
  have hx : u+y = t+4*r := sep.2.1
  have hy : v = t+4*r+y := sep.2.2.1
  have ht := hk m r y (show k < m by omega) sep.1
  change (t+4*r-y).Prime -> (t+4*r+y).Prime -> t+4*r+y < (t+4*r-y)^2 ->
    y^2 + 2^(m+3) = 8*r*t + 16*r^2 + 1 -> False at ht
  rw [show t+4*r-y = u by omega, <- hy] at ht
  exact ht hu hv.1 hv.2 sep.2.2.2

end OMA.R_OeisA119563_conjecture_R1
