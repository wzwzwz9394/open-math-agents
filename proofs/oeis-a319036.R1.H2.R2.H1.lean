import OMAReductions.R_oeis_a319036_R1_H2_R2
namespace TwinPower
def tr {R : Type*} [CommRing R] (k : ℕ) (x : R) : R :=
  match k with
  | 0 => x
  | n+1 => (tr n x)^3-3*(tr n x)

theorem map_tr {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ) (x : R) :
    f (tr k x) = tr k (f x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h3 : f (3:R) = (3:S) := map_natCast f 3
    simp [tr,map_sub,map_mul,map_pow,ih,h3]
end TwinPower
namespace TwinPower

private theorem cubic {F : Type*} [Field F] {v : F} (hv : v ≠ 0) :
    (v+v⁻¹)^3-3*(v+v⁻¹) = v^3+(v^3)⁻¹ := by
  field_simp; ring

theorem trace_formula {F : Type*} [Field F] {u : F} (hu : u ≠ 0) (k : ℕ) :
    tr k (u+u⁻¹) = u^(3^k)+(u^(3^k))⁻¹ := by
  induction k with
  | zero => simp [tr]
  | succ k ih => rw [tr,ih,cubic (pow_ne_zero _ hu),pow_succ (3:ℕ) k,pow_mul]

theorem trace_order {F : Type*} [Field F] (h3 : (3:F) ≠ 0) {u : F} (hu : u ≠ 0) (k : ℕ) :
    tr k (u+u⁻¹) = -1 ↔ orderOf u = 3^(k+1) := by
  let v := u^(3^k)
  have hv : v ≠ 0 := pow_ne_zero _ hu
  have eq : tr k (u+u⁻¹) = -1 ↔ v^2+v+1=0 := by
    rw [trace_formula hu]; change v+v⁻¹ = -1 ↔ _
    field_simp; constructor <;> intro h <;> linear_combination h
  rw [eq]
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hv₃ : v^3=u^(3^(k+1)) := by rw [pow_succ (3:ℕ) k,pow_mul]
  have fac : (v-1)*(v^2+v+1)=v^3-1 := by ring
  constructor
  · intro h
    apply orderOf_eq_prime_pow
    · intro he; change v=1 at he; rw [he] at h; norm_num at h; exact h3 (by linear_combination h)
    · rw [← hv₃]; rw [h,mul_zero] at fac; linear_combination -fac
  · intro ho
    have full := pow_orderOf_eq_one u
    rw [ho,← hv₃] at full
    have hn : v ≠ 1 := by
      intro he
      have hd := orderOf_dvd_of_pow_eq_one he
      change orderOf u ∣ 3^k at hd
      rw [ho] at hd
      have hle := Nat.le_of_dvd (by positivity) hd
      rw [pow_succ] at hle
      have hpos : 0 < 3^k := by positivity
      omega
    exact (mul_eq_zero.mp (fac.trans (sub_eq_zero.mpr full))).resolve_left (sub_ne_zero.mpr hn)
end TwinPower

namespace TwinPower

open Polynomial

private theorem quadratic_lift (q : ℕ) [Fact q.Prime] (x : ZMod q) :
    ∃ u : AlgebraicClosure (ZMod q),
      u ≠ 0 ∧ u + u⁻¹ = algebraMap (ZMod q) (AlgebraicClosure (ZMod q)) x ∧
        (u ^ (q - 1) = 1 ∨ u ^ (q + 1) = 1) := by
  let K := AlgebraicClosure (ZMod q)
  let f := algebraMap (ZMod q) K
  let a := f x
  let p : K[X] := C 1 * X ^ 2 + C (-a) * X + C 1
  have hp : p.degree ≠ 0 := by
    change degree (C (1 : K) * X ^ 2 + C (-a) * X + C 1) ≠ 0
    rw [degree_quadratic one_ne_zero]
    norm_num
  obtain ⟨u, huRoot⟩ := IsAlgClosed.exists_root p hp
  have he : u ^ 2 - a * u + 1 = 0 := by
    simpa [p, IsRoot.def, sub_eq_add_neg] using huRoot
  have hu : u ≠ 0 := by
    intro hzero
    simp [hzero] at he
  have huinv : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
  have ht : u + u⁻¹ = a := by
    apply mul_left_cancel₀ hu
    linear_combination he + huinv
  have ha : a ^ q = a := by
    change (f x) ^ q = f x
    rw [← map_pow, ZMod.pow_card]
  have heq : (u ^ q) ^ 2 - a * u ^ q + 1 = 0 := by
    have h := congrArg (frobenius K q) he
    simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_zero, frobenius_def, ha] using h
  have hfactor : (u ^ q - u) * (u ^ q - u⁻¹) = 0 := by
    rw [← ht] at heq
    linear_combination heq + huinv
  refine ⟨u, hu, ht, ?_⟩
  rcases mul_eq_zero.mp hfactor with hfixed | hinv
  · left
    apply mul_right_cancel₀ hu
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel (Fact.out : q.Prime).one_le]
    exact sub_eq_zero.mp hfixed
  · right
    rw [pow_succ, sub_eq_zero.mp hinv, inv_mul_cancel₀ hu]

theorem local_order (q k : ℕ) [Fact q.Prime] (hq : q ≠ 3) (x : ZMod q)
    (h : tr k x = -1) : 3 ^ (k + 1) ∣ q - 1 ∨ 3 ^ (k + 1) ∣ q + 1 := by
  let K := AlgebraicClosure (ZMod q)
  have h3 : (3 : K) ≠ 0 := by
    intro hz
    have hd := (CharP.cast_eq_zero_iff K q 3).mp hz
    exact hq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) Nat.prime_three).mp hd)
  obtain ⟨u, hu, ht, hp⟩ := quadratic_lift q x
  have htrace : tr k (u + u⁻¹) = -1 := by
    rw [ht, ← map_tr, h, map_neg, map_one]
  rw [← (trace_order h3 hu k).mp htrace]
  exact hp.imp orderOf_dvd_of_pow_eq_one orderOf_dvd_of_pow_eq_one

end TwinPower

namespace TwinPower

theorem exists_seed (q k : ℕ) [Fact q.Prime] (hq : q ≠ 3)
    (hd : 3 ^ (k + 1) ∣ q - 1 ∨ 3 ^ (k + 1) ∣ q + 1) :
    ∃ x : ZMod q, tr k x = -1 := by
  let F := GaloisField q 2
  have hp : q.Prime := Fact.out
  let m := 3 ^ (k + 1)
  have hfactor : q ^ 2 - 1 = (q + 1) * (q - 1) := by
    simpa only [one_pow] using Nat.sq_sub_sq q 1
  have hcard : Nat.card Fˣ = q ^ 2 - 1 := by
    rw [Nat.card_units, GaloisField.card q 2 (by decide)]
  have hm : m ∣ Nat.card Fˣ := by
    rw [hcard, hfactor]
    rcases hd with hd | hd
    · exact hd.trans (Nat.dvd_mul_left (q - 1) (q + 1))
    · exact hd.trans (Nat.dvd_mul_right (q + 1) (q - 1))
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic Fˣ)
  let v : Fˣ := g ^ (orderOf g / m)
  have hv : orderOf v = m := orderOf_pow_orderOf_div (orderOf_pos g).ne' (hg ▸ hm)
  let u : F := ↑v
  have hu : u ≠ 0 := v.ne_zero
  have huord : orderOf u = m := orderOf_units.trans hv
  have hpow : u ^ q = u ∨ u ^ q = u⁻¹ := by
    rcases hd with hd | hd
    · left
      have h : u ^ (q - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp (huord.symm ▸ hd)
      calc
        u ^ q = u ^ (q - 1 + 1) := by rw [Nat.sub_add_cancel hp.one_lt.le]
        _ = u := by rw [pow_succ, h, one_mul]
    · right
      have h : u ^ (q + 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp (huord.symm ▸ hd)
      rw [pow_succ] at h
      exact eq_inv_of_mul_eq_one_left h
  let t := u + u⁻¹
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod q) F
  have hσ (y : F) : σ y = y ^ q := by
    change FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod q) F y = _
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card]
  have ht : σ t = t := by
    change σ (u + u⁻¹) = u + u⁻¹
    rw [map_add, map_inv₀, hσ]
    rcases hpow with h | h
    · rw [h]
    · rw [h, inv_inv, add_comm]
  have hfixed : t ∈ Set.range (algebraMap (ZMod q) F) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed t).2
    intro f
    obtain ⟨n, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod q) F).2 f
    change (σ ^ (n : ℕ)) t = t
    generalize (n : ℕ) = r
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ, AlgEquiv.mul_apply, ht, ih]
  obtain ⟨x, hx⟩ := hfixed
  have h3 : (3 : F) ≠ 0 := by
    intro h
    have hdiv : q ∣ 3 := (CharP.cast_eq_zero_iff F q 3).mp h
    exact hq (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdiv).resolve_left hp.ne_one)
  refine ⟨x, (algebraMap (ZMod q) F).injective ?_⟩
  rw [map_tr, hx, map_neg, map_one]
  exact (trace_order h3 hu k).2 huord

end TwinPower
namespace TwinPower

private theorem single {n k : ℕ} (hn : 2 ≤ n) (h3 : ¬3 ∣ n)
    (hsize : n < (3^(k+1)-1)^2) (hd : 3^(k+1) ∣ n-1 ∨ 3^(k+1) ∣ n+1)
    (necessity : ∀ q : ℕ, ∀ [Fact q.Prime], q≠3 → ∀ x : ZMod q, tr k x = -1 → 3^(k+1) ∣ q-1 ∨ 3^(k+1) ∣ q+1)
    (existence : ∀ q : ℕ, ∀ [Fact q.Prime], q≠3 → (3^(k+1) ∣ q-1 ∨ 3^(k+1) ∣ q+1) → ∃ x : ZMod q, tr k x = -1) :
    n.Prime ↔ ∃ x : ZMod n, tr k x = -1 := by
  constructor
  · intro hp; letI : Fact n.Prime := ⟨hp⟩
    exact existence n (fun he => h3 (he ▸ dvd_rfl)) hd
  · rintro ⟨x,hx⟩; by_contra hn'
    let q := n.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    letI : Fact q.Prime := ⟨hq⟩
    have hdq : q ∣ n := Nat.minFac_dvd _
    let f := ZMod.castHom hdq (ZMod q)
    have he : tr k (f x) = -1 := by rw [←map_tr,hx,f.map_neg,f.map_one]
    have hbound : 3^(k+1) ≤ q+1 := by
      rcases necessity q (fun h => h3 (h ▸ hdq)) (f x) he with h|h
      · have hle := Nat.le_of_dvd (show 0 < q-1 by have := hq.two_le; omega) h; omega
      · exact Nat.le_of_dvd (by omega) h
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hn'
    have hl := Nat.pow_le_pow_left (show 3^(k+1)-1 ≤ q by omega) 2
    change q^2 ≤ n at hs
    omega

private theorem crt_hit {a b k : ℕ} (hab : a.Coprime b) :
    ((∃ x : ZMod a, tr k x = -1) ∧ ∃ y : ZMod b, tr k y = -1) ↔
      ∃ z : ZMod (a*b), tr k z = -1 := by
  let e := ZMod.chineseRemainder hab
  let f := (RingHom.fst (ZMod a) (ZMod b)).comp e.toRingHom
  let g := (RingHom.snd (ZMod a) (ZMod b)).comp e.toRingHom
  constructor
  · rintro ⟨⟨x,hx⟩,y,hy⟩
    let z := e.symm (x,y)
    refine ⟨z,e.injective (Prod.ext ?_ ?_)⟩
    · change f (tr k z) = f (-1); rw [map_tr f,f.map_neg,f.map_one]
      change tr k (e (e.symm (x,y))).1 = -1; simpa using hx
    · change g (tr k z) = g (-1); rw [map_tr g,g.map_neg,g.map_one]
      change tr k (e (e.symm (x,y))).2 = -1; simpa using hy
  · rintro ⟨z,hz⟩
    exact ⟨⟨f z,by rw [←map_tr,hz,f.map_neg,f.map_one]⟩,⟨g z,by rw [←map_tr,hz,g.map_neg,g.map_one]⟩⟩

theorem certificate (k : ℕ) (hk : 1≤k)
    (necessity : ∀ q : ℕ, ∀ [Fact q.Prime], q≠3 → ∀ x : ZMod q, tr k x = -1 → 3^(k+1) ∣ q-1 ∨ 3^(k+1) ∣ q+1)
    (existence : ∀ q : ℕ, ∀ [Fact q.Prime], q≠3 → (3^(k+1) ∣ q-1 ∨ 3^(k+1) ∣ q+1) → ∃ x : ZMod q, tr k x = -1) :
    let d := 3^(k+1)
    ((2*d-1).Prime ∧ (2*d+1).Prime) ↔ ∃ z : ZMod ((2*d-1)*(2*d+1)), tr k z = -1 := by
  intro d
  have hd : 9 ≤ d := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 2≤k+1)
  have hmul : 3 ∣ d := ⟨3^k,by dsimp [d]; ring⟩
  have hcop : (2*d-1).Coprime (2*d+1) := by
    rw [show 2*d+1=(2*d-1)+2 by omega,Nat.coprime_self_add_right,Nat.coprime_two_right]
    exact ⟨d-1,by omega⟩
  have hsz : 2*d+1 < (d-1)^2 := by
    have hd' : d-1+1=d := by omega
    nlinarith [Nat.zero_le ((d-1)*(d-1-7)),Nat.sub_add_cancel (by omega : 7≤d-1)]
  rw [←crt_hit hcop]
  have hl : d ∣ 2*d-1+1 := by rw [show 2*d-1+1=2*d by omega]; exact dvd_mul_left _ _
  have hr : d ∣ 2*d+1-1 := by simp
  exact and_congr (single (n := 2*d-1) (by omega) (by omega)
    (by change 2*d-1 < (d-1)^2; omega) (.inr hl) necessity existence)
    (single (n := 2*d+1) (by omega) (by omega) hsz (.inl hr) necessity existence)
end TwinPower

private theorem tr_iterate {R : Type*} [CommRing R] (k : ℕ) (z : R) :
    TwinPower.tr k z = (fun x => x^3-3*x)^[k] z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [TwinPower.tr,ih,Function.iterate_succ_apply']

theorem OMA.solution : OMA.R_oeis_a319036_R1_H2_R2.H1 := by
  intro k hk
  simpa only [tr_iterate] using TwinPower.certificate k hk
    (fun q _ => TwinPower.local_order q k) (fun q _ => TwinPower.exists_seed q k)
