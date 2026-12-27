import OMAReductions.R_oeis_a271381_R1

-- Reduction oeis-a271381.R1.H3.R1 of step oeis-a271381.R1.H3
-- Credit: @dchaplinsky

namespace OMA.R_oeis_a271381_R1_H3_R1

/-!
For the five-term part of A271381 the remaining questions are separate
signed estimates on disjoint sets of frequencies. Put T = floor(n^(1/4))+1.
The box has volume T^7. Orthogonality at modulus 8 T^4 counts exact sums
because all five terms are strictly below T^4. Denominators d ≤ T are
combined in D = lcm(1,...,T). Normalize by the actual density at D.

H1 and H2 are proposed analytic estimates, not conclusions of this file.
They imply at least T^3/8192 ordered representations above the cutoff.
The local bound is unconditional at every modulus. The explicit box
below 2^28 is unconditional as well.
-/
open Finset

namespace Density
namespace OddLocal

open Finset

theorem nonzero_coords {K : Type*} [Field K] {x y d : K} (hd : d ≠ 0) (eq : x^2+y^2=d) : x ≠ 0 ∨ y ≠ 0 := by
  by_contra! h
  exact hd (by rw [← eq, h.1, h.2]; simp)

/-- A root of minus one factors the circle equation into two linear factors.
Prescribe a nonzero first factor, even when the target is zero. -/
theorem split_circle {K : Type*} [Field K] [Fintype K] (two : (2 : K) ≠ 0) {i : K} (hi : i^2 = -1) (d : K) :
    Fintype.card K - 1 ≤ Nat.card ({z : K × K // z.1^2 + z.2^2 = d ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)}) := by
  classical
  have ni : i ≠ 0 := by
    rintro rfl
    simp at hi
  let x (s : Kˣ) := ((s : K) + d / s) / 2
  let y (s : Kˣ) := ((s : K) - d / s) / (2*i)
  have plus (s : Kˣ) : x s + i*y s = s := by
    unfold x y
    field_simp
    ring
  have minus (s : Kˣ) : x s - i*y s = d / s := by
    unfold x y
    field_simp
    ring
  have eq (s : Kˣ) : (x s)^2 + (y s)^2 = d := by
    calc
      _ = (x s + i*y s)*(x s - i*y s) := by linear_combination (y s)^2 * hi
      _ = d := by rw [plus, minus, mul_div_cancel₀ _ (Units.ne_zero s)]
  have nonzero (s : Kˣ) : x s ≠ 0 ∨ y s ≠ 0 := by
    by_contra! h
    exact s.ne_zero (by rw [← plus s, h.1, h.2]; simp)
  let f : Kˣ → {z : K × K // z.1^2 + z.2^2 = d ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)} := fun s => ⟨(x s, y s), eq s, nonzero s⟩
  have inj : Function.Injective f := by
    intro s t e
    have h := congrArg (fun z : {z : K × K // z.1^2 + z.2^2 = d ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)} => z.1.1 + i*z.1.2) e
    change x s + i*y s = x t + i*y t at h
    rw [plus, plus] at h
    exact Units.ext h
  simpa only [Nat.card_eq_fintype_card, Fintype.card_units] using
    Nat.card_le_card_of_injective f inj

/-- Rational parametrization with the missing point at infinity. -/
theorem unit_circle {K : Type*} [Field K] [Fintype K] (two : (2 : K) ≠ 0) (ns : ¬ ∃ i : K, i^2 = -1) :
    Fintype.card K + 1 ≤ Nat.card ({z : K × K // z.1^2 + z.2^2 = (1 : K) ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)}) := by
  classical
  have den (t : K) : 1 + t^2 ≠ 0 := by
    intro h
    apply ns
    exact ⟨t, by linear_combination h⟩
  let x (t : K) := 2/(1+t^2)-1
  let y (t : K) := 2*t/(1+t^2)
  have eq (t : K) : (x t)^2 + (y t)^2 = 1 := by
    have := den t
    unfold x y
    field_simp
    ring
  have nz (t : K) : x t + 1 ≠ 0 := by
    unfold x
    rw [sub_add_cancel]
    exact div_ne_zero two (den t)
  have back (t : K) : y t / (x t + 1) = t := by
    apply (div_eq_iff (nz t)).mpr
    unfold x y
    rw [sub_add_cancel]
    ring
  let f : Option K → {z : K × K // z.1^2 + z.2^2 = (1 : K) ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)}
    | none => ⟨(-1, 0), by simp⟩
    | some t => ⟨(x t, y t), eq t, nonzero_coords one_ne_zero (eq t)⟩
  have inj : Function.Injective f := by
    rintro (_|s) (_|t) h
    · rfl
    · have e := congrArg (fun z : {z : K × K // z.1^2 + z.2^2 = (1 : K) ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)} => z.1.1) h
      change -1 = x t at e
      exact (nz t (by rw [← e, neg_add_cancel])).elim
    · have e := congrArg (fun z : {z : K × K // z.1^2 + z.2^2 = (1 : K) ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)} => z.1.1) h
      change x s = -1 at e
      exact (nz s (by rw [e, neg_add_cancel])).elim
    · have e := congrArg (fun z : {z : K × K // z.1^2 + z.2^2 = (1 : K) ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)} => z.1.2 / (z.1.1+1)) h
      change y s / (x s + 1) = y t / (x t + 1) at e
      rw [back, back] at e
      exact congrArg some e
  simpa only [Nat.card_eq_fintype_card, Fintype.card_option] using
    Nat.card_le_card_of_injective f inj

/-- Multiplication by a point of nonzero norm embeds the unit circle in that fiber. -/
theorem scale_circle {K : Type*} [Field K] [Fintype K] {a b d : K} (hab : a^2+b^2=d) (hd : d ≠ 0) :
    Nat.card ({z : K × K // z.1^2 + z.2^2 = (1 : K) ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)}) ≤ Nat.card ({z : K × K // z.1^2 + z.2^2 = d ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)}) := by
  let X (z : {z : K × K // z.1^2 + z.2^2 = (1 : K) ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)}) := a*z.1.1 - b*z.1.2
  let Y (z : {z : K × K // z.1^2 + z.2^2 = (1 : K) ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)}) := b*z.1.1 + a*z.1.2
  have eq (z : {z : K × K // z.1^2 + z.2^2 = (1 : K) ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)}) : (X z)^2 + (Y z)^2 = d := by
    calc
      _ = (a^2+b^2)*(z.1.1^2+z.1.2^2) := by unfold X Y; ring
      _ = d := by rw [hab, z.2.1, mul_one]
  let f : {z : K × K // z.1^2 + z.2^2 = (1 : K) ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)} → {z : K × K // z.1^2 + z.2^2 = d ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)} := fun z =>
    ⟨(X z, Y z), eq z, nonzero_coords hd (eq z)⟩
  have backX (z : {z : K × K // z.1^2 + z.2^2 = (1 : K) ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)}) : a*X z + b*Y z = d*z.1.1 := by
    unfold X Y
    rw [← hab]
    ring
  have backY (z : {z : K × K // z.1^2 + z.2^2 = (1 : K) ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)}) : a*Y z - b*X z = d*z.1.2 := by
    unfold X Y
    rw [← hab]
    ring
  apply Nat.card_le_card_of_injective f
  intro z w e
  have ex : X z = X w := congrArg (fun u : {z : K × K // z.1^2 + z.2^2 = d ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)} => u.1.1) e
  have ey : Y z = Y w := congrArg (fun u : {z : K × K // z.1^2 + z.2^2 = d ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)} => u.1.2) e
  apply Subtype.ext
  apply Prod.ext
  · apply mul_left_cancel₀ hd
    rw [← backX, ← backX, ex, ey]
  · apply mul_left_cancel₀ hd
    rw [← backY, ← backY, ex, ey]

theorem fourth {K : Type*} [Field K] {x y : K} (ns : ¬ ∃ i : K, i^2 = -1) (eq : x^4=y^4) :
    x = y ∨ x = -y := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  have h : (x^2)^2 = (y^2)^2 := by rw [← pow_mul, ← pow_mul]; exact eq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with same | opp
  · exact same
  by_cases hy : y = 0
  · simpa [hy] using opp
  apply (ns _).elim
  exact ⟨x/y, by rw [div_pow, opp, neg_div, div_self (pow_ne_zero _ hy)]⟩

theorem many {K : Type*} [Field K] [Fintype K] [DecidableEq K] (ns : ¬ ∃ i : K, i^2 = -1) (n : K) :
    Fintype.card K - 2 ≤ (univ.filter fun c : K => n - c^4 ≠ 0).card := by
  let bad := univ.filter (fun c : K => n - c^4 = 0)
  have size : bad.card ≤ 2 := by
    rcases bad.eq_empty_or_nonempty with emp | ⟨y, hy⟩
    · simp [emp]
    have eqy := sub_eq_zero.mp (mem_filter.mp hy).2
    have incl : bad ⊆ {y, -y} := by
      intro x hx
      have eqx := sub_eq_zero.mp (mem_filter.mp hx).2
      rw [mem_insert, mem_singleton]
      exact fourth ns (eqx.symm.trans eqy)
    exact (card_le_card incl).trans (by simpa using card_insert_le y ({-y} : Finset K))
  have total : bad.card + (univ.filter fun c : K => n - c^4 ≠ 0).card = Fintype.card K := by
    rw [← card_univ]
    exact card_filter_add_card_filter_not (s := univ) (fun c : K => n - c^4 = 0)
  omega

theorem fibers {K : Type*} [Field K] [Fintype K] (n : K) (C : Finset K) (m : ℕ)
    (bound : ∀ c ∈ C, m ≤ Nat.card ({z : K × K // z.1^2 + z.2^2 = (n-c^4) ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)})) :
    C.card * m ≤ Nat.card ({v : K × K × K // v.1^2 + v.2.1^2 + v.2.2^4 = n ∧ (v.1 ≠ 0 ∨ v.2.1 ≠ 0)}) := by
  let f : (Σ c : C, {z : K × K // z.1^2 + z.2^2 = (n-(c : K)^4) ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)}) →
      {v : K × K × K // v.1^2 + v.2.1^2 + v.2.2^4 = n ∧ (v.1 ≠ 0 ∨ v.2.1 ≠ 0)} :=
    fun z => ⟨(z.2.1.1, z.2.1.2, z.1.1), eq_sub_iff_add_eq.mp z.2.2.1, z.2.2.2⟩
  have inj : Function.Injective f := by
    rintro ⟨⟨c, hc⟩, ⟨⟨a,b⟩, h⟩⟩ ⟨⟨r, hr⟩, ⟨⟨x,y⟩, g⟩⟩ eq
    have same : (a,b,c) = (x,y,r) := congrArg Subtype.val eq
    simp only [Prod.mk.injEq] at same
    rcases same with ⟨rfl, rfl, rfl⟩
    rfl
  refine le_trans ?_ (Nat.card_le_card_of_injective f inj)
  rw [Nat.card_sigma]
  calc
    _ = ∑ _c : C, m := by simp
    _ ≤ _ := sum_le_sum fun c _ => bound c c.2

theorem base (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (n : ZMod p) :
    (p-1)^2 ≤ Nat.card {v : ZMod p × ZMod p × ZMod p //
      v.1^2 + v.2.1^2 + v.2.2^4 = n ∧ (v.1 ≠ 0 ∨ v.2.1 ≠ 0)} := by
  have prime : p.Prime := Fact.out
  have two : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq prime Nat.prime_two]
    exact hp
  by_cases root : ∃ i : ZMod p, i^2 = -1
  · obtain ⟨i, hi⟩ := root
    refine le_trans ?_ (fibers n univ (p-1) ?_)
    · rw [card_univ, ZMod.card, sq]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    · intro c _
      simpa only [ZMod.card] using split_circle two hi (n-c^4)
  · let C := univ.filter (fun c : ZMod p => n - c^4 ≠ 0)
    have count : p-2 ≤ C.card := by simpa only [ZMod.card] using many root n
    refine le_trans ?_ (fibers n C (p+1) ?_)
    · refine le_trans ?_ (Nat.mul_le_mul_right (p+1) count)
      have := prime.two_le
      rw [show p-1 = p-3+2 by omega, show p-2 = p-3+1 by omega, show p+1 = p-3+4 by omega]
      nlinarith
    · intro c hc
      obtain ⟨a, b, eq⟩ := ZMod.sq_add_sq p (n-c^4)
      have h := (unit_circle two root).trans (scale_circle eq (mem_filter.mp hc).2)
      simpa only [ZMod.card] using h

end OddLocal

namespace OddLift

/-- An error divisible by p^(e+1) has square zero modulo p^(e+2). -/
theorem nil {p e : ℕ} [Fact p.Prime]
    (π : ZMod (p^(e+1+1)) →+* ZMod (p^(e+1)))
    (d : ZMod (p^(e+1+1))) (hd : π d = 0) : d^2 = 0 := by
  have div : p^(e+1) ∣ d.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [← map_natCast π, ZMod.natCast_zmod_val, hd]
  have div2 : p^(e+1+1) ∣ d.val^2 := by
    apply dvd_trans (show p^(e+1+1) ∣ p^((e+1)*2) from pow_dvd_pow p (by omega))
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd div 2
  simpa only [Nat.cast_pow, ZMod.natCast_zmod_val] using
    (ZMod.natCast_eq_zero_iff _ _).mpr div2

theorem unit {p e : ℕ} [Fact p.Prime]
    (ρ : ZMod (p^(e+1)) →+* ZMod p) {x : ZMod (p^(e+1))}
    (h : ρ x ≠ 0) : IsUnit x := by
  have nd : ¬ p ∣ x.val := by
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast ρ, ZMod.natCast_zmod_val]
    exact h
  have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime)
    (show 0 < e+1 by omega)).mpr nd
  rwa [ZMod.natCast_zmod_val] at hu

/-- Lift a specified nonzero square root by one linear correction per level. -/
theorem square {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a : ZMod p}
    (ha : a ≠ 0) (e : ℕ) (ρ : ZMod (p^(e+1)) →+* ZMod p)
    (w : ZMod (p^(e+1))) (hw : ρ w = a^2) :
    ∃ x, ρ x = a ∧ x^2 = w := by
  induction e with
  | zero =>
    have initial (q : ℕ) (eq : q = p) (φ : ZMod q →+* ZMod p)
        (v : ZMod q) (hv : φ v = a^2) : ∃ x, φ x = a ∧ x^2 = v := by
      subst q
      have hr : φ = RingHom.id _ := Subsingleton.elim _ _
      subst φ
      exact ⟨a, rfl, hv.symm⟩
    exact initial _ (pow_one p) ρ w hw
  | succ e ih =>
    let ρ' := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero e)) (ZMod p)
    have dvd : p^(e+1) ∣ p^(e+1+1) := pow_dvd_pow p (Nat.le_succ _)
    let π := ZMod.castHom dvd (ZMod (p^(e+1)))
    have comp (y) : ρ' (π y) = ρ y := RingHom.congr_fun (Subsingleton.elim (ρ'.comp π) ρ) y
    obtain ⟨y, hy, hys⟩ := ih ρ' (π w) ((comp w).trans hw)
    obtain ⟨x, hx⟩ := ZMod.castHom_surjective dvd y
    change π x = y at hx
    have hxa : ρ x = a := by rw [← comp, hx, hy]
    let d := w - x^2
    have hd : π d = 0 := by
      dsimp only [d]
      rw [map_sub, map_pow, hx, hys, sub_self]
    have h2 : (2 : ZMod p) ≠ 0 := by
      rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h)
    have hu : IsUnit (2*x) := by
      apply unit ρ
      rw [map_mul, map_ofNat, hxa]
      exact mul_ne_zero h2 ha
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hu
    refine ⟨x+d*u, ?_, ?_⟩
    · rw [map_add, map_mul, ← comp d, hd, map_zero, zero_mul, add_zero, hxa]
    · calc
        (x+d*u)^2 = x^2+(2*x*u)*d+d^2*u^2 := by ring
        _ = w := by
          rw [hu, nil π d hd, zero_mul, one_mul, add_zero]
          dsimp only [d]
          ring

/-- The free coordinates can record any index below p^e in their high digits. -/
theorem free {p e : ℕ} [Fact p.Prime] (ρ : ZMod (p^(e+1)) →+* ZMod p)
    (a : ZMod p) (i : Fin (p^e)) :
    ∃ x, ρ x = a ∧ x.val / p = i.val := by
  have hp := (Fact.out : p.Prime).pos
  have hlt : a.val + p*i.val < p^(e+1) := by
    calc
      _ < p + p*i.val := Nat.add_lt_add_right a.val_lt _
      _ = (i.val+1)*p := by ring
      _ ≤ p^e*p := Nat.mul_le_mul_right _ i.isLt
      _ = _ := (pow_succ p e).symm
  refine ⟨↑(a.val + p*i.val), ?_, ?_⟩
  · rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_self,
      zero_mul, add_zero]
  · rw [ZMod.val_natCast_of_lt hlt, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt a.val_lt,
      zero_add]

theorem lift (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (base : ∀ n : ZMod p, (p-1)^2 ≤ Nat.card {v : ZMod p × ZMod p × ZMod p //
      v.1^2 + v.2.1^2 + v.2.2^4 = n ∧ (v.1 ≠ 0 ∨ v.2.1 ≠ 0)})
    (e : ℕ) (n : ZMod (p^(e+1))) :
    p^(2*e)*(p-1)^2 ≤ Nat.card {v : ZMod (p^(e+1)) × ZMod (p^(e+1)) × ZMod (p^(e+1)) //
      v.1^2 + v.2.1^2 + v.2.2^4 = n} := by
  let ρ := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero e)) (ZMod p)
  let B := {v : ZMod p × ZMod p × ZMod p //
    v.1^2 + v.2.1^2 + v.2.2^4 = ρ n ∧ (v.1 ≠ 0 ∨ v.2.1 ≠ 0)}
  let S := {v : ZMod (p^(e+1)) × ZMod (p^(e+1)) × ZMod (p^(e+1)) //
    v.1^2 + v.2.1^2 + v.2.2^4 = n}
  -- The residue of the first coordinate specifies which square was free.
  let read (v : S) :=
    (((if ρ v.val.1 = 0 then v.val.1 else v.val.2.1).val / p, v.val.2.2.val / p),
      (ρ v.val.1, ρ v.val.2.1, ρ v.val.2.2))
  have fill : ∀ u : (Fin (p^e) × Fin (p^e)) × B, ∃ v : S,
      read v = ((u.1.1.val, u.1.2.val), u.2.val) := by
    rintro ⟨⟨i,j⟩, ⟨⟨a,b,c⟩, h, hne⟩⟩
    change a^2 + b^2 + c^4 = ρ n at h
    change a ≠ 0 ∨ b ≠ 0 at hne
    obtain ⟨z,hz,hj⟩ := free ρ c j
    by_cases ha : a = 0
    · obtain ⟨x,hx,hi⟩ := free ρ a i
      have hw : ρ (n-x^2-z^4) = b^2 := by
        rw [map_sub, map_sub, map_pow, map_pow, hx, hz, ← h]
        ring
      obtain ⟨y,hy,hs⟩ := square hp (hne.resolve_left (not_not.mpr ha)) e ρ _ hw
      have H : x^2+y^2+z^4 = n := by rw [hs]; ring
      refine ⟨⟨(x,y,z), H⟩, ?_⟩
      simp only [read, hx, hy, hz, ha, if_true, hi, hj]
    · obtain ⟨y,hy,hi⟩ := free ρ b i
      have hw : ρ (n-y^2-z^4) = a^2 := by
        rw [map_sub, map_sub, map_pow, map_pow, hy, hz, ← h]
        ring
      obtain ⟨x,hx,hs⟩ := square hp ha e ρ _ hw
      have H : x^2+y^2+z^4 = n := by rw [hs]; ring
      refine ⟨⟨(x,y,z), H⟩, ?_⟩
      simp only [read, hx, hy, hz, ha, if_false, hi, hj]
  choose f hf using fill
  have inj : Function.Injective f := by
    intro u v h
    have he := (hf u).symm.trans ((congrArg read h).trans (hf v))
    have h1 := congrArg Prod.fst he
    exact Prod.ext (Prod.ext (Fin.ext (congrArg Prod.fst h1)) (Fin.ext (congrArg Prod.snd h1)))
      (Subtype.ext (congrArg Prod.snd he))
  calc
    _ ≤ p^(2*e)*Nat.card B := Nat.mul_le_mul_left _ (base (ρ n))
    _ = Nat.card ((Fin (p^e) × Fin (p^e)) × B) := by
      rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, two_mul, pow_add]
    _ ≤ Nat.card S := Nat.card_le_card_of_injective f inj

/-- Lift every residue solution whose first two coordinates are not both zero.
    The freely chosen digits distinguish all four-parameter families of lifts. -/
theorem liftFive (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (e : ℕ)
    (n : ZMod (p^(e+1))) :
    let m := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero e)) (ZMod p) n
    p^(4*e)*Nat.card {v : ZMod p × ZMod p × ZMod p × ZMod p × ZMod p //
      v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = m ∧ (v.1 ≠ 0 ∨ v.2.1 ≠ 0)}
      ≤ Nat.card {v : ZMod (p^(e+1)) × ZMod (p^(e+1)) × ZMod (p^(e+1)) × ZMod (p^(e+1)) × ZMod (p^(e+1)) //
        v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = n} := by
  let ρ := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero e)) (ZMod p)
  let B := {v : ZMod p × ZMod p × ZMod p × ZMod p × ZMod p //
    v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = ρ n ∧ (v.1 ≠ 0 ∨ v.2.1 ≠ 0)}
  let S := {v : ZMod (p^(e+1)) × ZMod (p^(e+1)) × ZMod (p^(e+1)) × ZMod (p^(e+1)) × ZMod (p^(e+1)) //
    v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = n}
  let I := Fin (p^e) × Fin (p^e)
  let digit (x : ZMod (p^(e+1))) : Fin (p^e) :=
    ⟨x.val / p, (Nat.div_lt_iff_lt_mul (Fact.out : p.Prime).pos).mpr
      (by rw [← pow_succ]; exact x.val_lt)⟩
  let read (v : S) :=
    (((digit (if ρ v.val.1 = 0 then v.val.1 else v.val.2.1), digit v.val.2.2.1),
      (digit v.val.2.2.2.1, digit v.val.2.2.2.2)),
      (ρ v.val.1, ρ v.val.2.1, ρ v.val.2.2.1, ρ v.val.2.2.2.1, ρ v.val.2.2.2.2))
  have fill : ∀ w : (I × I) × B, ∃ v : S, read v = (w.1, w.2.val) := by
    rintro ⟨⟨⟨i,j⟩,⟨k,l⟩⟩, ⟨⟨a,b,c,d,r⟩, h, hne⟩⟩
    change a^2 + b^2 + c^4 + d^4 + r^4 = ρ n at h
    change a ≠ 0 ∨ b ≠ 0 at hne
    obtain ⟨z,hz,hj⟩ := free ρ c j
    obtain ⟨t,ht,hk⟩ := free ρ d k
    obtain ⟨u,hu,hl⟩ := free ρ r l
    have dj : digit z = j := Fin.ext hj
    have dk : digit t = k := Fin.ext hk
    have dl : digit u = l := Fin.ext hl
    by_cases ha : a = 0
    · obtain ⟨x,hx,hi⟩ := free ρ a i
      have di : digit x = i := Fin.ext hi
      have hw : ρ (n-x^2-z^4-t^4-u^4) = b^2 := by
        simp only [map_sub, map_pow, hx, hz, ht, hu, ← h]
        ring
      obtain ⟨y,hy,hs⟩ := square hp (hne.resolve_left (not_not.mpr ha)) e ρ _ hw
      have H : x^2+y^2+z^4+t^4+u^4 = n := by rw [hs]; ring
      refine ⟨⟨(x,y,z,t,u), H⟩, ?_⟩
      simp only [read, hx, hy, hz, ht, hu, ha, if_true, di, dj, dk, dl]
    · obtain ⟨y,hy,hi⟩ := free ρ b i
      have di : digit y = i := Fin.ext hi
      have hw : ρ (n-y^2-z^4-t^4-u^4) = a^2 := by
        simp only [map_sub, map_pow, hy, hz, ht, hu, ← h]
        ring
      obtain ⟨x,hx,hs⟩ := square hp ha e ρ _ hw
      have H : x^2+y^2+z^4+t^4+u^4 = n := by rw [hs]; ring
      refine ⟨⟨(x,y,z,t,u), H⟩, ?_⟩
      simp only [read, hx, hy, hz, ht, hu, ha, if_false, di, dj, dk, dl]
  choose f hf using fill
  have inj : Function.Injective f := by
    intro w v h
    have he := (hf w).symm.trans ((congrArg read h).trans (hf v))
    have h1 := congrArg Prod.fst he
    exact Prod.ext h1 (Subtype.ext (congrArg Prod.snd he))
  change p^(4*e)*Nat.card B ≤ Nat.card S
  calc
    _ = Nat.card ((I × I) × B) := by
      dsimp only [I]
      rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_fin,
        show 4*e = (e+e)+(e+e) by omega, pow_add, pow_add]
    _ ≤ Nat.card S := Nat.card_le_card_of_injective f inj

end OddLift

namespace TwoLocal
open Finset

theorem lift_root (A n a : ℕ) (ha : a < 2) (hn : A+1 ≡ n [MOD 8]) (k : ℕ) :
    ∃ u : ℕ, u % 4 = 2*a+1 ∧ A+u^2 ≡ n [MOD 2^(k+3)] := by
  induction k with
  | zero =>
    refine ⟨2*a+1, Nat.mod_eq_of_lt (by omega), ?_⟩
    have e : (2*a+1)^2 ≡ 1 [MOD 8] := by interval_cases a <;> decide
    exact (e.add_left A).trans hn
  | succ k ih =>
    obtain ⟨u, hu, eq⟩ := ih
    obtain ⟨j, hj⟩ := eq.dvd
    push_cast at hj
    rw [pow_add] at hj
    rcases Int.even_or_odd j with ⟨i, hi⟩ | ⟨i, hi⟩
    · refine ⟨u, hu, Nat.modEq_of_dvd ⟨i, ?_⟩⟩
      rw [hi] at hj
      push_cast
      rw [show k+1+3 = k+4 by omega, pow_add]
      linear_combination hj
    · obtain ⟨w, hw⟩ : Odd u := Nat.odd_iff.mpr (by omega)
      refine ⟨u+4*2^k, ?_, Nat.modEq_of_dvd ⟨i-w-(2:ℤ)^k, ?_⟩⟩
      · simp [Nat.add_mod, hu, Nat.mod_eq_of_lt (by omega : 2*a+1 < 4)]
      · rw [hi, hw] at hj
        rw [hw]
        push_cast at hj ⊢
        rw [show k+1+3 = k+4 by omega, pow_add]
        linear_combination hj

theorem keep_square {r x y : ℕ} (h : x ≡ y [MOD 4*r]) :
    x^2 ≡ y^2 [MOD 8*r] := by
  obtain ⟨i, hi⟩ := h.dvd
  push_cast at hi
  refine Nat.modEq_of_dvd ⟨i*(x+2*r*i), ?_⟩
  push_cast
  linear_combination ((y:ℤ)+x+4*r*i)*hi

/-- The two low residues and the top bit give four distinct choices of square root. -/
theorem four_roots (k A n a b : ℕ) (ha : a < 2) (hb : b < 2)
    (hn : A+1 ≡ n [MOD 8]) :
    ∃ x : ℕ, x < 2^(k+3) ∧ x%4/2 = a ∧ (if x < 4*2^k then 0 else 1) = b ∧
      A+x^2 ≡ n [MOD 2^(k+3)] := by
  obtain ⟨u, hu, eq⟩ := lift_root A n a ha hn k
  let v := u % (4*2^k)
  let x := if b=0 then v else v+4*2^k
  have bound : v < 4*2^k := Nat.mod_lt _ (by positivity)
  have size : 2^(k+3) = 8*2^k := by rw [pow_add, mul_comm]; rfl
  have cong : x ≡ u [MOD 4*2^k] := by
    refine Nat.ModEq.trans (b := v) ?_ (Nat.mod_modEq _ _)
    unfold x
    split
    · exact Nat.ModEq.rfl
    · exact Nat.add_modEq_right
  have rem : x%4 = u%4 := cong.of_dvd (dvd_mul_right _ _)
  have same := keep_square cong
  rw [← size] at same
  refine ⟨x, ?_, by omega, ?_, (same.add_left A).trans eq⟩
  · unfold x
    split <;> omega
  · unfold x
    split_ifs <;> omega

theorem initial (n c d e f : ℕ) :
    ∃ y z t w : ℕ, y < 4 ∧ z < 2 ∧ t < 2 ∧ w < 2 ∧
      (4*c+y)^2 + (2*d+z)^4 + (2*e+t)^4 + (2*f+w)^4 + 1 ≡ n [MOD 8] := by
  have tab : ∀ i ∈ range 8, ∃ y ∈ range 4, ∃ z ∈ range 2, ∃ t ∈ range 2, ∃ w ∈ range 2,
      (y^2 + z^4 + t^4 + w^4 + 1)%8 = i%8 := by decide +kernel
  obtain ⟨y, hy, z, hz, t, ht, w, hw, eq⟩ := tab (n%8) (mem_range.mpr (Nat.mod_lt _ (by decide)))
  have sq : (4*c+y)^2 ≡ y^2 [MOD 8] := by
    refine Nat.modEq_of_dvd ⟨-(c:ℤ)*(2*c+y), ?_⟩
    push_cast
    ring
  have fourth (i j : ℕ) : (2*i+j)^4 ≡ j^4 [MOD 8] := by
    refine Nat.modEq_of_dvd ⟨-(i:ℤ)*(2*(i:ℤ)^3+4*(i:ℤ)^2*j+3*i*(j:ℤ)^2+(j:ℤ)^3), ?_⟩
    push_cast
    ring
  refine ⟨y,z,t,w,mem_range.mp hy,mem_range.mp hz,mem_range.mp ht,mem_range.mp hw,?_⟩
  apply ((((sq.add (fourth d z)).add (fourth e t)).add (fourth f w)).add_right 1).trans
  exact Nat.ModEq.trans (b := n%8) eq (Nat.mod_modEq n 8)

theorem small (k : ℕ) (hk : k < 3) (n : ZMod (2^k)) :
    (2^k)^4 ≤ 8 * Nat.card {v : ZMod (2^k) × ZMod (2^k) × ZMod (2^k) × ZMod (2^k) × ZMod (2^k) //
      v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = n} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  interval_cases k <;> revert n <;> decide +kernel

/-- For q ≥ 8, the high bits of four inputs can be chosen freely.
The missing square has four lifts with distinguishable low and high bits. -/
theorem large (k : ℕ) (n : ZMod (2^(k+3))) :
    (2^(k+3))^4 ≤ 8 * Nat.card {v : ZMod (2^(k+3)) × ZMod (2^(k+3)) × ZMod (2^(k+3)) × ZMod (2^(k+3)) × ZMod (2^(k+3)) //
      v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = n} := by
  let box := range 2 ×ˢ range 2 ×ˢ range (2*2^k) ×ˢ range (4*2^k) ×ˢ
    range (4*2^k) ×ˢ range (4*2^k)
  let coord (v : ZMod (2^(k+3)) × ZMod (2^(k+3)) × ZMod (2^(k+3)) × ZMod (2^(k+3)) × ZMod (2^(k+3))) :=
    (v.1.val%4/2, if v.1.val < 4*2^k then (0 : ℕ) else 1, v.2.1.val/4,
      v.2.2.1.val/2, v.2.2.2.1.val/2, v.2.2.2.2.val/2)
  have size : (2^(k+3))^4 = 8*box.card := by
    simp only [box, card_product, card_range, pow_add]
    ring
  rw [size, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Nat.mul_le_mul_left 8 (card_le_card_of_surjOn coord ?_)
  rintro ⟨a,b,c,d,e,f⟩ h
  simp only [box, mem_coe, mem_product, mem_range] at h
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := h
  obtain ⟨y,z,t,w,hy,hz,ht,hw,init⟩ := initial n.val c d e f
  obtain ⟨x,hx,low,top,eq⟩ := four_roots k _ _ a b ha hb init
  have scale : 2^(k+3) = 8*2^k := by rw [pow_add, mul_comm]; rfl
  have by' : 4*c+y < 2^(k+3) := by omega
  have bz : 2*d+z < 2^(k+3) := by omega
  have bt : 2*e+t < 2^(k+3) := by omega
  have bw : 2*f+w < 2^(k+3) := by omega
  refine ⟨(↑x, ↑(4*c+y), ↑(2*d+z), ↑(2*e+t), ↑(2*f+w)), ?_, ?_⟩
  · apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    have old := ((ZMod.natCast_eq_natCast_iff _ _ _).mpr eq).trans (ZMod.natCast_zmod_val n)
    dsimp only
    rw [← old]
    push_cast
    ring
  · dsimp only [coord]
    rw [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt by', ZMod.val_natCast_of_lt bz,
      ZMod.val_natCast_of_lt bt, ZMod.val_natCast_of_lt bw, low, top]
    simp only [Prod.mk.injEq]
    repeat' first | constructor | omega

theorem two (k : ℕ) (n : ZMod (2^k)) :
    (2^k)^4 ≤ 8 * Nat.card {v : ZMod (2^k) × ZMod (2^k) × ZMod (2^k) × ZMod (2^k) × ZMod (2^k) //
      v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = n} := by
  by_cases hk : k < 3
  · exact small k hk n
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, k = j+3 := ⟨k-3, by omega⟩
  exact large j n

end TwoLocal

namespace LocalCount
open Finset

/-- Two arbitrary fourth powers can be added to the three-variable bound. -/
theorem extra (q : ℕ) [NeZero q] (B : ℕ) (n : ZMod q)
    (bound : ∀ a : ZMod q, B ≤ Nat.card {v : ZMod q × ZMod q × ZMod q //
      v.1^2 + v.2.1^2 + v.2.2^4 = a}) :
    q^2 * B ≤ Nat.card {v : ZMod q × ZMod q × ZMod q × ZMod q × ZMod q //
      v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = n} := by
  let F (a : ZMod q × ZMod q) := {v : ZMod q × ZMod q × ZMod q //
    v.1^2 + v.2.1^2 + v.2.2^4 = n - a.1^4 - a.2^4}
  let T := {v : ZMod q × ZMod q × ZMod q × ZMod q × ZMod q //
    v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = n}
  let embed : (Σ a, F a) → T := fun ⟨⟨x,y⟩,⟨⟨a,b,c⟩,h⟩⟩ =>
    ⟨(a,b,c,x,y), by
      change a^2+b^2+c^4+x^4+y^4=n
      change a^2+b^2+c^4=n-x^4-y^4 at h
      rw [h];ring⟩
  have inj : Function.Injective embed := by
    rintro ⟨⟨x,y⟩,⟨⟨a,b,c⟩,h⟩⟩ ⟨⟨u,v⟩,⟨⟨d,e,f⟩,g⟩⟩ eq
    simp only [embed] at eq
    rcases eq with ⟨rfl,rfl,rfl,rfl,rfl⟩
    rfl
  refine le_trans ?_ (Nat.card_le_card_of_injective embed inj)
  rw [Nat.card_sigma]
  calc
    _ = ∑ _a : ZMod q × ZMod q, B := by simp [ZMod.card, sq]
    _ ≤ _ := sum_le_sum fun _ _ => bound _

theorem crt {a b : ℕ} [NeZero a] [NeZero b] (cop : a.Coprime b) (n : ZMod (a*b)) :
    let e := ZMod.chineseRemainder cop
    Nat.card {v : ZMod a × ZMod a × ZMod a × ZMod a × ZMod a //
      v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = (e n).1} *
      Nat.card {v : ZMod b × ZMod b × ZMod b × ZMod b × ZMod b //
        v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = (e n).2} ≤
      Nat.card {v : ZMod (a*b) × ZMod (a*b) × ZMod (a*b) × ZMod (a*b) × ZMod (a*b) //
        v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = n} := by
  intro e
  let A := {v : ZMod a × ZMod a × ZMod a × ZMod a × ZMod a //
    v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = (e n).1}
  let B := {v : ZMod b × ZMod b × ZMod b × ZMod b × ZMod b //
    v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = (e n).2}
  let C := {v : ZMod (a*b) × ZMod (a*b) × ZMod (a*b) × ZMod (a*b) × ZMod (a*b) //
    v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = n}
  let glue : A × B → C := fun ⟨⟨⟨x,y,z,t,u⟩,h⟩,⟨⟨x',y',z',t',u'⟩,h'⟩⟩ =>
    ⟨(e.symm (x,x'),e.symm (y,y'),e.symm (z,z'),e.symm (t,t'),e.symm (u,u')),by
      apply e.injective
      simp only [map_add,map_pow,RingEquiv.apply_symm_apply]
      exact Prod.ext h h'⟩
  have inj : Function.Injective glue := by
    rintro ⟨⟨⟨x,y,z,t,u⟩,h⟩,⟨⟨x',y',z',t',u'⟩,h'⟩⟩
      ⟨⟨⟨j,k,l,m,o⟩,g⟩,⟨⟨j',k',l',m',o'⟩,g'⟩⟩ eq
    have eq' := congrArg Subtype.val eq
    change (e.symm (x,x'),e.symm (y,y'),e.symm (z,z'),e.symm (t,t'),e.symm (u,u')) =
      (e.symm (j,j'),e.symm (k,k'),e.symm (l,l'),e.symm (m,m'),e.symm (o,o')) at eq'
    simp only [Prod.mk.injEq,e.symm.injective.eq_iff] at eq'
    clear eq
    rcases eq' with ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩
    rfl
  have h := Nat.card_le_card_of_injective glue inj
  rw [Nat.card_prod] at h
  exact h

theorem all_local
    (two : ∀ k : ℕ, ∀ n : ZMod (2^k), (2^k)^4 ≤ 8 * Nat.card {v : ZMod (2^k) × ZMod (2^k) × ZMod (2^k) × ZMod (2^k) × ZMod (2^k) //
      v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = n})
    (odd : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ e : ℕ, ∀ n : ZMod (p^(e+1)),
      p^(2*e)*(p-1)^2 ≤ Nat.card {v : ZMod (p^(e+1)) × ZMod (p^(e+1)) × ZMod (p^(e+1)) //
       v.1^2+v.2.1^2+v.2.2^4 = n})
    (q : ℕ) (hq : 0 < q) (n : ZMod q) :
    q^2 * q.totient^2 ≤ (if 2 ∣ q then 2 else 1) * Nat.card {v : ZMod q × ZMod q × ZMod q × ZMod q × ZMod q //
      v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = n} := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    have ex : Nonempty {v : ZMod 1 × ZMod 1 × ZMod 1 × ZMod 1 × ZMod 1 //
      v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = n} := ⟨⟨0, Subsingleton.elim _ _⟩⟩
    rw [Nat.card_unique]
    decide
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ k =>
      let : NeZero p := ⟨hp.ne_zero⟩
      by_cases h : p = 2
      · subst p
        rw [if_pos (dvd_pow_self _ (by omega)), Nat.totient_prime_pow_succ Nat.prime_two]
        have t := two (k+1) n
        have eq : 4*((2^(k+1))^2*(2^k*(2-1))^2) = (2^(k+1))^4 := by
          norm_num; ring
        omega
      · have row := extra _ _ n (odd p hp h k)
        rw [Nat.totient_prime_pow_succ hp,mul_pow,← pow_mul p k 2, mul_comm k 2]
        exact row.trans (Nat.le_mul_of_pos_left _ (by split <;> decide))
  | coprime a b ha hb cop iha ihb =>
    let : NeZero a := ⟨by omega⟩
    let : NeZero b := ⟨by omega⟩
    let e := ZMod.chineseRemainder cop
    have eq : (if 2 ∣ a then 2 else 1) * (if 2 ∣ b then 2 else 1) =
        (if 2 ∣ a*b then 2 else (1:ℕ)) := by
      simp only [Nat.prime_two.dvd_mul]
      have h : ¬ (2 ∣ a ∧ 2 ∣ b) := fun ⟨da,db⟩ => by
        have he := Nat.dvd_gcd da db
        rw [cop.gcd_eq_one] at he
        omega
      split_ifs <;> first | decide | tauto
    rw [Nat.totient_mul cop, mul_pow, mul_pow, mul_mul_mul_comm]
    have h := Nat.mul_le_mul (iha (by omega) (e n).1) (ihb (by omega) (e n).2)
    rw [mul_mul_mul_comm (if 2 ∣ a then (2:ℕ) else 1), eq] at h
    exact h.trans (Nat.mul_le_mul_left _ (crt cop n))
end LocalCount
namespace LocalCount
theorem initial (q : ℕ) (hq : 0 < q) (n : ZMod q) :
    q^2 * q.totient^2 ≤ (if 2 ∣ q then 2 else 1) * Nat.card {v : ZMod q × ZMod q × ZMod q × ZMod q × ZMod q //
      v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = n} := by
  apply all_local TwoLocal.two _ q hq n
  intro p h hp
  let : Fact p.Prime := ⟨h⟩
  exact OddLift.lift p hp (OddLocal.base p hp)
end LocalCount

namespace Weight
open Finset

theorem low_ok {p : ℕ} (hp : p.Prime) :
    0 ≤ ((((p-1 : ℕ) : ℝ) / p)^2 / (if p = 2 then 2 else 1)) ∧ ((((p-1 : ℕ) : ℝ) / p)^2 / (if p = 2 then 2 else 1)) ≤ 1 := by
  have pos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have le : (((p-1 : ℕ) : ℝ) / p) ≤ 1 :=
    (div_le_one pos).mpr (by exact_mod_cast Nat.sub_le p 1)
  have le2 : (((p-1 : ℕ) : ℝ) / p)^2 ≤ 1 := pow_le_one₀ (by positivity) le
  split <;> constructor <;> first | positivity | linarith

theorem sqr {p : ℕ} (hp : 2304 ≤ p) : 48 ≤ p.sqrt :=
  Nat.le_sqrt.mpr (by omega)

theorem pos {p : ℕ} (hp : p.Prime) : 0 ≤ (if p < 2304 then ((((p-1 : ℕ) : ℝ) / p)^2 / (if p = 2 then 2 else 1)) else 1-11 / (p.sqrt : ℝ)^3) := by
  split
  · exact (low_ok hp).1
  next h =>
    have hh : (48:ℝ) ≤ p.sqrt := by exact_mod_cast sqr (by omega)
    rw [sub_nonneg,div_le_one (by positivity)]
    linarith [pow_le_pow_left₀ (show (0:ℝ) ≤ 48 by norm_num) hh 3]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem finite_certificate :
    let l := (List.range 2304).filter (fun p => decide (2 ≤ p) && p.minFac == p)
    (l.map (fun p => p)).prod ≤ 16 * (l.map (fun p => p-1)).prod := by decide +kernel

theorem small_aux (S : Finset ℕ) (ps : ∀ p ∈ S, Nat.Prime p) (two : 2 ∈ S)
    (cert : (∏ p ∈ S, p) ≤ 16 * ∏ p ∈ S, (p-1)) :
    1 / 512 ≤ ∏ p ∈ S, ((((p-1 : ℕ) : ℝ) / p)^2 / (if p = 2 then 2 else 1)) := by
  have cp : (∏ p ∈ S, (p:ℝ)) ≤ 16 * ∏ p ∈ S, ((p-1:ℕ):ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr cert
    simpa only [Nat.cast_prod,Nat.cast_mul,Nat.cast_ofNat] using h
  have ep : (0:ℝ) < ∏ p ∈ S, (p:ℝ) := by
    exact prod_pos fun p hp => by exact_mod_cast (ps p hp).pos
  have q : (1:ℝ)/16 ≤ (∏ p ∈ S, ((p-1:ℕ):ℝ)) / (∏ p ∈ S, (p:ℝ)) := by
    rw [le_div_iff₀ ep];linarith
  rw [prod_div_distrib,prod_pow,prod_div_distrib,prod_ite_eq']
  rw [if_pos two]
  linarith [pow_le_pow_left₀ (by norm_num) q 2]

set_option maxRecDepth 8192 in
theorem small :
    1 / 512 ≤ ∏ p ∈ (range 2304).filter Nat.Prime, ((((p-1 : ℕ) : ℝ) / p)^2 / (if p = 2 then 2 else 1)) := by
  let S := (range 2304).filter Nat.Prime
  let l := (List.range 2304).filter (fun p => decide (2 ≤ p) && p.minFac == p)
  have nodup : l.Nodup := List.nodup_range.filter _
  have eq : S = l.toFinset := by
    ext p
    simp [S,l,Nat.prime_def_minFac]
  have cert : (∏ p ∈ S, p) ≤ 16 * ∏ p ∈ S, (p-1) := by
    rw [eq, List.prod_toFinset _ nodup, List.prod_toFinset _ nodup]
    exact finite_certificate
  exact small_aux S (fun p hp => (mem_filter.mp hp).2)
    (mem_filter.mpr ⟨mem_range.mpr (by decide), Nat.prime_two⟩) cert

theorem layer (S : Finset ℕ) (k : ℕ) (hk : 48 ≤ k) :
    (∑ p ∈ S with p.sqrt=k, (11:ℝ)/(p.sqrt:ℝ)^3) ≤
      23/((k:ℝ)-1)-23/((k:ℝ)+1-1) := by
  have lim : (S.filter (fun p => p.sqrt=k)).card ≤ 2*k+1 := by
    have sub : S.filter (fun p => p.sqrt=k) ⊆ Ico (k*k) ((k+1)^2) := by
      intro p hp
      have eq := (mem_filter.mp hp).2
      exact mem_Ico.mpr ⟨Nat.le_sqrt.mp eq.ge, Nat.sqrt_lt'.mp (by omega)⟩
    have h := card_le_card sub
    rw [Nat.card_Ico,show (k+1)^2=k*k+(2*k+1) by ring] at h
    omega
  calc
    _ = ∑ _p ∈ S with _p.sqrt=k, (11:ℝ)/(k:ℝ)^3 :=
      sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
    _ ≤ (2*(k:ℝ)+1)*(11/(k:ℝ)^3) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast lim) (by positivity)
    _ ≤ _ := by
      have hh : (48:ℝ) ≤ k := by exact_mod_cast hk
      rw [add_sub_cancel_right]
      have h : (0:ℝ) < k-1 := by linarith
      field_simp
      nlinarith

theorem tail (S : Finset ℕ) (hs : ∀ p ∈ S, 2304 ≤ p) :
    1/2 ≤ ∏ p ∈ S, (if p < 2304 then ((((p-1 : ℕ) : ℝ) / p)^2 / (if p = 2 then 2 else 1)) else 1-11 / (p.sqrt : ℝ)^3) := by
  let weight (p : ℕ) : ℝ :=
    (if p < 2304 then ((((p-1 : ℕ) : ℝ) / p)^2 / (if p = 2 then 2 else 1)) else 1-11 / (p.sqrt : ℝ)^3)
  let U := S.sup Nat.sqrt + 49
  have map : ∀ p ∈ S, p.sqrt ∈ Ico 48 U :=
    fun p hp => mem_Ico.mpr ⟨sqr (hs p hp), by
      have := le_sup (f := Nat.sqrt) hp
      unfold U; omega⟩
  have total : (∑ p ∈ S, (11:ℝ)/(p.sqrt:ℝ)^3) ≤ 1/2 := by
    let f (k : ℕ) := -(23:ℝ)/((k:ℝ)-1)
    rw [← sum_fiberwise_of_maps_to map]
    calc
      _ ≤ ∑ k ∈ Ico 48 U, (f (k+1)-f k) := by
        refine sum_le_sum fun k hk => ?_
        simp only [f,Nat.cast_add,Nat.cast_one,neg_div]
        linarith [layer S k (mem_Ico.mp hk).1]
      _ ≤ 1/2 := by
        have big : 48 ≤ U := by unfold U; omega
        have hh : (48:ℝ) ≤ U := by exact_mod_cast big
        have h : (0:ℝ) < U-1 := by linarith
        rw [sum_Ico_sub f big]
        unfold f
        norm_num
        rw [neg_div]
        linarith [show (0:ℝ) ≤ 23 / ((U:ℝ)-1) by positivity]
  have prod_le (T : Finset ℕ) (ht : T ⊆ S) :
      1 - (∑ p ∈ T, (11:ℝ)/(p.sqrt:ℝ)^3) ≤ ∏ p ∈ T, weight p := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T h ih =>
      have hyp := ih (fun a ha => ht (mem_insert_of_mem ha))
      have hp := hs p (ht (mem_insert_self _ _))
      have hh : (48:ℝ) ≤ p.sqrt := by exact_mod_cast sqr hp
      have e : weight p = 1 - (11:ℝ)/(p.sqrt:ℝ)^3 := if_neg (by omega)
      have lo : (0:ℝ) ≤ weight p := by
        rw [e,sub_nonneg,div_le_one (by positivity)]
        linarith [pow_le_pow_left₀ (show (0:ℝ) ≤ 48 by norm_num) hh 3]
      rw [sum_insert h,prod_insert h]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hyp lo)
      rw [e]
      have nn : (0:ℝ) ≤ ∑ q ∈ T, (11:ℝ)/(q.sqrt:ℝ)^3 :=
        sum_nonneg fun _ _ => by positivity
      nlinarith [mul_nonneg (show (0:ℝ) ≤ 11/(p.sqrt:ℝ)^3 by positivity) nn]
  linarith [prod_le S (Subset.refl _)]

theorem full (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p) :
    1/1024 ≤ ∏ p ∈ S, (if p < 2304 then ((((p-1 : ℕ) : ℝ) / p)^2 / (if p = 2 then 2 else 1)) else 1-11 / (p.sqrt : ℝ)^3) := by
  let weight (p : ℕ) : ℝ :=
    (if p < 2304 then ((((p-1 : ℕ) : ℝ) / p)^2 / (if p = 2 then 2 else 1)) else 1-11 / (p.sqrt : ℝ)^3)
  let A := S.filter (fun p => p < 2304)
  have sub : A ⊆ (range 2304).filter Nat.Prime := by
    intro p h
    obtain ⟨mem,lt⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_range.mpr lt,hp _ mem⟩
  have left : 1/512 ≤ ∏ p ∈ A, weight p := by
    have eq : ∏ p ∈ A, weight p =
        ∏ p ∈ A, ((((p-1 : ℕ) : ℝ) / p)^2 / (if p = 2 then 2 else 1)) := prod_congr rfl fun p h =>
      if_pos (mem_filter.mp h).2
    rw [eq]
    exact small.trans (prod_le_prod_of_subset_of_le_one sub
      (fun p h => (low_ok (mem_filter.mp h).2).1)
      (fun p h _ => (low_ok (mem_filter.mp h).2).2))
  have right := tail (S.filter (fun p => ¬ p<2304)) fun p h =>
    Nat.le_of_not_gt (mem_filter.mp h).2
  have a := mul_le_mul left right (by norm_num) (by linarith)
  rw [prod_filter_mul_prod_filter_not] at a
  exact le_trans (by norm_num) a
end Weight

namespace Ortho
open Finset

/-- Additive orthogonality for a finite set of inputs and any nonzero modulus. -/
theorem character_filter {q : ℕ} [NeZero q] {α : Type*} (s : Finset α)
    (f : α → ZMod q) (n : ZMod q) :
    (q:ℂ) * ((s.filter (fun x => f x = n)).card : ℂ) =
    ∑ a : ZMod q, ZMod.stdAddChar (-(a*n)) * ∑ x ∈ s, ZMod.stdAddChar (a*f x) := by
  have move (a : ZMod q) (x : α) : -(a*n) + a*f x = a*(f x-n) := by ring
  simp_rw [mul_sum, ← AddChar.map_add_eq_mul, move]
  rw [sum_comm]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), sub_eq_zero, ZMod.card]
  simp only [apply_ite Nat.cast, Nat.cast_zero]
  rw [← sum_filter]
  simp [mul_comm]

/-- The box may consist of integers reduced modulo q or residue classes themselves. -/
theorem box {q : ℕ} [NeZero q] {α β : Type*} (S : Finset α) (T : Finset β)
    (g : α → ZMod q) (h : β → ZMod q) (n : ZMod q) :
    let f := fun v : α × α × β × β × β =>
      (g v.1)^2 + (g v.2.1)^2 + (h v.2.2.1)^4 + (h v.2.2.2.1)^4 + (h v.2.2.2.2)^4
    (q:ℂ) * (((S ×ˢ S ×ˢ T ×ˢ T ×ˢ T).filter (fun v => f v = n)).card : ℂ) =
    ∑ a : ZMod q, ZMod.stdAddChar (-(a*n)) *
      (∑ x ∈ S, ZMod.stdAddChar (a*(g x)^2))^2 *
      (∑ z ∈ T, ZMod.stdAddChar (a*(h z)^4))^3 := by
  intro f
  rw [character_filter]
  refine sum_congr rfl fun a _ => ?_
  simp only [f, sum_product, mul_add, AddChar.map_add_eq_mul, ← mul_sum, ← sum_mul]
  ring

theorem formula (p : ℕ) [NeZero p] (n : ZMod p) :
    let φ := ZMod.stdAddChar (N := p)
    let A (d : ℕ) (a : ZMod p) := ∑ x : ZMod p, φ (a*x^d)
    (p:ℂ)*(Nat.card {v : ZMod p × ZMod p × ZMod p × ZMod p × ZMod p //
      v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = n}:ℂ) = (p:ℂ)^5 +
      ∑ a ∈ univ.erase (0:ZMod p), φ (-(a*n)) * (A 2 a)^2 * (A 4 a)^3 := by
  intro φ A
  have h := box univ univ (id : ZMod p → ZMod p) id n
  dsimp only [id] at h
  rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p))] at h
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simpa only [univ_product_univ, zero_mul, neg_zero, AddChar.map_zero_eq_one, one_mul, sum_const,
    card_univ, ZMod.card, Nat.smul_one_eq_cast, ← pow_add] using! h

/-- Fixing two fourth-power variables leaves at most four choices for the last. -/
theorem nonprimitive (p : ℕ) [Fact p.Prime] (n : ZMod p) :
    Nat.card {v : ZMod p × ZMod p × ZMod p × ZMod p × ZMod p //
      v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = n} ≤ 4*p^2 +
      Nat.card {v : ZMod p × ZMod p × ZMod p × ZMod p × ZMod p //
      v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = n ∧ (v.1 ≠ 0 ∨ v.2.1 ≠ 0)} := by
  let sol := univ.filter (fun v : ZMod p × ZMod p × ZMod p × ZMod p × ZMod p => v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = n)
  let good := fun v : ZMod p × ZMod p × ZMod p × ZMod p × ZMod p => v.1 ≠ 0 ∨ v.2.1 ≠ 0
  let bad := sol.filter (fun v => ¬good v)
  let f := fun v : ZMod p × ZMod p × ZMod p × ZMod p × ZMod p => (v.2.2.1, v.2.2.2.1)
  have clear {v : ZMod p × ZMod p × ZMod p × ZMod p × ZMod p} (h : v ∈ bad) :
      v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = n ∧ v.1 = 0 ∧ v.2.1 = 0 := by
    simpa [bad, sol, good, not_or] using h
  have bound (z t : ZMod p) : (bad.filter (fun v => f v = (z,t))).card ≤ 4 := by
    let roots := Polynomial.nthRoots 4 (n - (z^4 + t^4))
    refine le_trans (b := roots.toFinset.card) ?_
      (roots.toFinset_card_le.trans (Polynomial.card_nthRoots _ _))
    apply card_le_card_of_injOn (fun v => v.2.2.2.2)
    · intro v hv
      obtain ⟨mem, eq⟩ := mem_filter.mp hv
      obtain ⟨hs, x, y⟩ := clear mem
      obtain ⟨e1,e2⟩ := Prod.mk.inj eq
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_nthRoots (by decide : 0 < 4)).mpr
      simp [x, y, e1, e2] at hs
      exact eq_sub_of_add_eq' hs
    · rintro ⟨x,y,z,t,w⟩ hv ⟨x',y',z',t',w'⟩ hv' hw
      obtain ⟨mem, eq⟩ := mem_filter.mp hv
      obtain ⟨mem', eq'⟩ := mem_filter.mp hv'
      obtain ⟨_, hx, hy⟩ := clear mem
      obtain ⟨_, hx', hy'⟩ := clear mem'
      have ee := eq.trans eq'.symm
      simp only [f, Prod.mk.injEq] at ee hx hy hx' hy' hw ⊢
      exact ⟨hx.trans hx'.symm, hy.trans hy'.symm, ee.1, ee.2, hw⟩
  have total : bad.card ≤ 4*p^2 := by
    rw [card_eq_sum_card_fiberwise (s := bad) (t := univ) (f := f) (fun _ _ => mem_univ _)]
    calc
      _ ≤ ∑ _ : ZMod p × ZMod p, 4 := sum_le_sum (fun ⟨z,t⟩ _ => bound z t)
      _ = 4*p^2 := by simp [ZMod.card, pow_two, mul_comm]
  have split : (sol.filter good).card + bad.card = sol.card :=
    card_filter_add_card_filter_not good
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype, ← filter_filter]
  change sol.card ≤ 4*p^2 + (sol.filter good).card
  omega

end Ortho

namespace Weyl

open Finset
open scoped ComplexConjugate

theorem size {q : ℕ} [Fact q.Prime] : ((univ.erase (0 : ZMod q)).card : ℝ) = (q : ℝ)-1 := by
  rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  exact_mod_cast Nat.cast_sub (Fact.out : q.Prime).one_le (R := ℝ)

theorem mult_bound {q : ℕ} [Fact q.Prime] (d : ℕ) (hd : 0 < d) (a : ZMod q) : (univ.filter fun u : ZMod q => u^d = a).card ≤ d := by
  have eq : (univ.filter fun x : ZMod q => x^d = a) = Polynomial.nthRootsFinset d a := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Polynomial.mem_nthRootsFinset hd]
  rw [eq, Polynomial.nthRootsFinset_def]
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots d a)

theorem mult_zero {q : ℕ} [Fact q.Prime] (d : ℕ) (hd : 0 < d) : (univ.filter fun u : ZMod q => u^d = (0 : ZMod q)).card = 1 := by
  have eq : (univ.filter fun x : ZMod q => x^d = 0) = {0} := by
    ext x
    simp [pow_eq_zero_iff hd.ne']
  rw [eq, card_singleton]

theorem fibers {q : ℕ} [Fact q.Prime] {R : Type*} [Semiring R] (d : ℕ) (f : ZMod q → R) :
    (∑ x : ZMod q, ((univ.filter fun u : ZMod q => u^d = x).card : R) * f x) = ∑ y : ZMod q, f (y^d) := by
  calc
    _ = ∑ x : ZMod q, ∑ y : ZMod q, if y^d = x then f x else 0 := by
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ = _ := by rw [sum_comm]; simp

theorem fibers_nonzero {q : ℕ} [Fact q.Prime] {R : Type*} [Ring R] (d : ℕ) (hd : 0 < d) (f : ZMod q → R) :
    (∑ x ∈ univ.erase (0 : ZMod q), ((univ.filter fun u : ZMod q => u^d = x).card : R) * f x) =
      ∑ y ∈ univ.erase (0 : ZMod q), f (y^d) := by
  rw [sum_erase_eq_sub (mem_univ _), sum_erase_eq_sub (mem_univ _), fibers,
    mult_zero d hd, Nat.cast_one, one_mul, zero_pow hd.ne']

theorem variance {q : ℕ} [Fact q.Prime] (d : ℕ) (hd : 0 < d) :
    (∑ x ∈ univ.erase (0 : ZMod q), (((univ.filter fun u : ZMod q => u^d = x).card : ℝ) - 1)^2) ≤ ((d : ℝ)-1)*(q-1) := by
  have mass : (∑ x ∈ univ.erase (0 : ZMod q), ((univ.filter fun u : ZMod q => u^d = x).card : ℝ)) = (q : ℝ)-1 := by
    simpa only [mul_one, sum_const, nsmul_eq_mul, size] using
      fibers_nonzero d hd (fun _ : ZMod q => (1 : ℝ))
  calc
    _ ≤ ∑ x ∈ univ.erase (0 : ZMod q), (((d : ℝ)-2)*(univ.filter fun u : ZMod q => u^d = x).card + 1) := by
      refine sum_le_sum fun x _ => ?_
      have hx : ((univ.filter fun u : ZMod q => u^d = x).card : ℝ) ≤ d := by exact_mod_cast mult_bound d hd x
      nlinarith [mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) ((univ.filter fun u : ZMod q => u^d = x).card))]
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, mass, sum_const, nsmul_eq_mul, size]
      ring

theorem mean {q : ℕ} [Fact q.Prime] (d : ℕ) (hd : 0 < d) : (∑ a : ZMod q, (∑ j : ZMod q, ZMod.stdAddChar (a*j^d))) = (q : ℂ) := by
  rw [sum_comm]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), pow_eq_zero_iff hd.ne']
  simp [ZMod.card]

theorem zero {q : ℕ} [Fact q.Prime] (d : ℕ) : (∑ j : ZMod q, ZMod.stdAddChar ((0 : ZMod q)*j^d)) = (q : ℂ) := by
  simp [AddChar.map_zero_eq_one, ZMod.card]

theorem energy_id {q : ℕ} [Fact q.Prime] (d : ℕ) :
    (∑ a : ZMod q, ‖(∑ j : ZMod q, ZMod.stdAddChar (a*j^d))‖^2) = (q : ℝ) * ∑ x : ZMod q, ((univ.filter fun u : ZMod q => u^d = (x^d)).card : ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, sum_mul, mul_sum,
    ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), sub_eq_zero,
    eq_comm (a := x^d), ZMod.card]
  simp only [apply_ite, Nat.cast_zero]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

theorem energy {q : ℕ} [Fact q.Prime] (d : ℕ) (hd : 0 < d) :
    (∑ a ∈ univ.erase (0 : ZMod q), ‖(∑ j : ZMod q, ZMod.stdAddChar (a*j^d))‖^2) ≤ ((d : ℝ)-1)*q*(q-1) := by
  have total : (∑ x : ZMod q, ((univ.filter fun u : ZMod q => u^d = (x^d)).card : ℝ)) ≤ (q-1:ℝ)*d + 1 := by
    calc
      _ = (∑ x ∈ univ.erase (0 : ZMod q), ((univ.filter fun u : ZMod q => u^d = (x^d)).card : ℝ)) + 1 := by
        rw [sum_erase_eq_sub (mem_univ _), zero_pow hd.ne', mult_zero d hd, Nat.cast_one,
          sub_add_cancel]
      _ ≤ (∑ _x ∈ univ.erase (0 : ZMod q), (d : ℝ)) + 1 := by
        exact add_le_add_left (sum_le_sum fun x _ => by exact_mod_cast mult_bound d hd (x^d)) _
      _ = _ := by rw [sum_const, nsmul_eq_mul, size]
  rw [sum_erase_eq_sub (mem_univ _), energy_id, zero, Complex.norm_natCast]
  calc
    _ ≤ (q : ℝ)*((q-1:ℝ)*d + 1) - q^2 :=
      sub_le_sub (mul_le_mul_of_nonneg_left total (Nat.cast_nonneg _)) le_rfl
    _ = _ := by ring

theorem invariant {q : ℕ} [Fact q.Prime] (d : ℕ) (a u : ZMod q) (hu : u ≠ 0) :
    (∑ j : ZMod q, ZMod.stdAddChar ((a*u^d)*j^d)) = (∑ j : ZMod q, ZMod.stdAddChar (a*j^d)) := by
  refine Fintype.sum_bijective _ (mulLeft_bijective₀ u hu) _ _ fun x => ?_
  rw [mul_pow, mul_assoc]

theorem permute {q : ℕ} [Fact q.Prime] {R : Type*} [AddCommGroup R] (f : ZMod q → R) (a : ZMod q) (ha : a ≠ 0) :
    (∑ x ∈ univ.erase (0 : ZMod q), f (a*x)) = ∑ x ∈ univ.erase (0 : ZMod q), f x := by
  rw [sum_erase_eq_sub (mem_univ _), sum_erase_eq_sub (mem_univ _), mul_zero]
  congr 1
  exact Fintype.sum_bijective _ (mulLeft_bijective₀ a ha) _ _ fun _ => rfl

theorem centered {q : ℕ} [Fact q.Prime] (d : ℕ) (hd : 0 < d) (a : ZMod q) (ha : a ≠ 0) :
    (∑ x ∈ univ.erase (0 : ZMod q), (((univ.filter fun u : ZMod q => u^d = x).card : ℝ)-1) • (∑ j : ZMod q, ZMod.stdAddChar ((a*x)*j^d))) =
      ((q : ℝ)-1) • (∑ j : ZMod q, ZMod.stdAddChar (a*j^d)) := by
  simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_natCast,
    Complex.ofReal_one, sub_mul, one_mul, sum_sub_distrib]
  rw [fibers_nonzero d hd (fun x => (∑ j : ZMod q, ZMod.stdAddChar ((a*x)*j^d))),
    permute (fun u : ZMod q => (∑ j : ZMod q, ZMod.stdAddChar (u*j^d))) a ha,
    sum_erase_eq_sub (f := fun u : ZMod q => (∑ j : ZMod q, ZMod.stdAddChar (u*j^d))) (mem_univ _), mean d hd, zero, sub_self, sub_zero]
  calc
    _ = ∑ _u ∈ univ.erase (0 : ZMod q), (∑ j : ZMod q, ZMod.stdAddChar (a*j^d)) :=
      sum_congr rfl fun u hu => invariant _ _ _ (mem_erase.mp hu).1
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ,
        ZMod.card, Nat.cast_sub (Fact.out : q.Prime).one_le, Nat.cast_one, sub_mul, one_mul]

theorem point {q : ℕ} [Fact q.Prime] (d : ℕ) (hd : 0 < d) (a : ZMod q) (ha : a ≠ 0) :
    ‖(∑ j : ZMod q, ZMod.stdAddChar (a*j^d))‖^2 ≤ ((d : ℝ)-1)^2*q := by
  have hq : 0 < (q : ℝ)-1 := sub_pos.mpr (by exact_mod_cast (Fact.out : q.Prime).one_lt)
  have hd1 : 0 ≤ (d : ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hd)
  have triangle := norm_sum_le (univ.erase (0 : ZMod q))
    (fun x => (((univ.filter fun u : ZMod q => u^d = x).card : ℝ)-1) • (∑ j : ZMod q, ZMod.stdAddChar ((a*x)*j^d)))
  rw [centered d hd a ha, norm_smul, Real.norm_of_nonneg hq.le] at triangle
  simp only [norm_smul, Real.norm_eq_abs] at triangle
  have cs := sum_mul_sq_le_sq_mul_sq (univ.erase (0 : ZMod q))
    (fun x => |((univ.filter fun u : ZMod q => u^d = x).card : ℝ)-1|) (fun x => ‖(∑ j : ZMod q, ZMod.stdAddChar ((a*x)*j^d))‖)
  simp only [sq_abs] at cs
  have en : (∑ x ∈ univ.erase (0 : ZMod q), ‖(∑ j : ZMod q, ZMod.stdAddChar ((a*x)*j^d))‖^2) ≤ ((d : ℝ)-1)*q*(q-1) :=
    (permute (fun x => ‖(∑ j : ZMod q, ZMod.stdAddChar (x*j^d))‖^2) a ha).le.trans (energy d hd)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hq)
  calc
    _ = (((q : ℝ)-1)*‖(∑ j : ZMod q, ZMod.stdAddChar (a*j^d))‖)^2 := (mul_pow ..).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity) triangle 2
    _ ≤ _ := cs
    _ ≤ (((d : ℝ)-1)*(q-1))*(((d : ℝ)-1)*q*(q-1)) :=
      mul_le_mul (variance d hd) en (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hd1 hq.le)
    _ = _ := by ring

end Weyl

namespace Large

open Finset Weyl

/-- Multiply by the integer square root to avoid any rounding loss in the fourth-power estimate. -/
theorem quartic (p : ℕ) [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) :
    (p.sqrt:ℝ) * ‖(∑ j : ZMod p, ZMod.stdAddChar (a*j^4))‖ ≤ 3*(p:ℝ) := by
  have sq : (p.sqrt:ℝ)^2 ≤ p := by exact_mod_cast Nat.sqrt_le' p
  have pt : ‖(∑ j : ZMod p, ZMod.stdAddChar (a*j^4))‖^2 ≤ 9*(p:ℝ) := by
    have h := point 4 (by decide) a ha
    norm_num only at h
    exact h
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow]
  calc
    _ ≤ (p:ℝ)*(9*p) := mul_le_mul sq pt (sq_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- The nonzero frequencies are controlled by two pointwise estimates
and the second moment of the fourth-power sum. -/
theorem error (p : ℕ) [Fact p.Prime] (n : ZMod p) :
    (p.sqrt:ℝ) * ‖(p:ℂ)*(Nat.card {v : ZMod p × ZMod p × ZMod p × ZMod p × ZMod p //
      v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = n}:ℂ) - (p:ℂ)^5‖ ≤ 9*(p:ℝ)^4 := by
  have form : (p:ℂ)*(Nat.card {v : ZMod p × ZMod p × ZMod p × ZMod p × ZMod p //
    v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = n}:ℂ) = (p:ℂ)^5 +
      ∑ a ∈ univ.erase (0:ZMod p), ZMod.stdAddChar (-(a*n)) *
        ((∑ j : ZMod p, ZMod.stdAddChar (a*j^2)))^2 * ((∑ j : ZMod p, ZMod.stdAddChar (a*j^4)))^3 :=
    Ortho.formula p n
  have en : (∑ a ∈ univ.erase (0:ZMod p), ‖(∑ j : ZMod p, ZMod.stdAddChar (a*j^4))‖^2) ≤ 3*(p:ℝ)^2 := by
    have e := energy (q := p) 4 (by decide)
    norm_num only at e
    nlinarith [Nat.cast_nonneg (α := ℝ) p]
  rw [form, add_sub_cancel_left]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ a ∈ univ.erase (0:ZMod p), 3*(p:ℝ)^2 * ‖(∑ j : ZMod p, ZMod.stdAddChar (a*j^4))‖^2 := by
      refine sum_le_sum fun a ha => ?_
      have ne := (mem_erase.mp ha).1
      have pt : ‖(∑ j : ZMod p, ZMod.stdAddChar (a*j^2))‖^2 ≤ (p:ℝ) := by
        have h := point 2 (by decide) a ne
        norm_num only [one_mul] at h
        exact h
      rw [norm_mul, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul, norm_pow, norm_pow]
      calc
        _ = (‖(∑ j : ZMod p, ZMod.stdAddChar (a*j^2))‖^2 * ((p.sqrt:ℝ)*‖(∑ j : ZMod p, ZMod.stdAddChar (a*j^4))‖)) *
          ‖(∑ j : ZMod p, ZMod.stdAddChar (a*j^4))‖^2 := by ring
        _ ≤ ((p:ℝ)*(3*p)) * ‖(∑ j : ZMod p, ZMod.stdAddChar (a*j^4))‖^2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul pt (quartic p a ne) (by positivity) (by positivity)) (sq_nonneg _)
        _ = _ := by ring
    _ ≤ 3*(p:ℝ)^2 * (3*(p:ℝ)^2) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left en (by positivity)
    _ = _ := by ring

theorem primitive_sharp (p : ℕ) [Fact p.Prime] (hp : 16 ≤ p) (n : ZMod p) :
    (1 - 10 / (p.sqrt : ℝ)^3)*(p:ℝ)^4 ≤
      (Nat.card {v : ZMod p × ZMod p × ZMod p × ZMod p × ZMod p //
        v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = n ∧ (v.1 ≠ 0 ∨ v.2.1 ≠ 0)} : ℝ) := by
  let N := Nat.card {v : ZMod p × ZMod p × ZMod p × ZMod p × ZMod p //
    v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = n}
  let M := Nat.card {v : ZMod p × ZMod p × ZMod p × ZMod p × ZMod p //
    v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = n ∧ (v.1 ≠ 0 ∨ v.2.1 ≠ 0)}
  have pos : 0 < (p:ℝ) := by positivity
  have big : 4 ≤ (p.sqrt:ℝ) := by
    exact_mod_cast (Nat.le_sqrt'.mpr hp : 4 ≤ p.sqrt)
  have sq : (p.sqrt:ℝ)^2 ≤ p := by exact_mod_cast Nat.sqrt_le' p
  have corr : 4*(p.sqrt:ℝ) ≤ p := by nlinarith
  have drop : (N:ℝ) ≤ 4*(p:ℝ)^2 + (M:ℝ) := by
    exact_mod_cast Ortho.nonprimitive p n
  have tri : (p:ℝ)^5 - (p:ℝ)*N ≤ ‖(p:ℂ)*(N:ℂ) - (p:ℂ)^5‖ := by
    refine (le_abs_self _).trans ?_
    rw [abs_sub_comm]
    have h := abs_norm_sub_norm_le ((p:ℂ)*(N:ℂ)) ((p:ℂ)^5)
    rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast] at h
    exact h
  have lower : (p.sqrt:ℝ)*p^4 ≤ (p.sqrt:ℝ)*N + 9*(p:ℝ)^3 := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [error p n, mul_le_mul_of_nonneg_left tri (Nat.cast_nonneg p.sqrt)]
  have cut : (p.sqrt:ℝ)*p^4 ≤ (p.sqrt:ℝ)*M + 10*(p:ℝ)^3 := by
    linarith only [lower, mul_le_mul_of_nonneg_left drop (Nat.cast_nonneg p.sqrt),
      mul_le_mul_of_nonneg_right corr (sq_nonneg (p:ℝ))]
  have spos : 0 < (p.sqrt:ℝ)^3 := by positivity
  apply le_of_mul_le_mul_left _ spos
  rw [← mul_assoc, mul_sub, mul_one, mul_div_cancel₀ _ spos.ne']
  change ((p.sqrt:ℝ)^3-10) * (p:ℝ)^4 ≤ (p.sqrt:ℝ)^3 * (M:ℝ)
  linarith only [mul_le_mul_of_nonneg_left cut (sq_nonneg (p.sqrt:ℝ)),
    mul_le_mul_of_nonneg_right sq (pow_nonneg pos.le 3)]

theorem primitive (p : ℕ) [Fact p.Prime] (hp : 2304 ≤ p) (n : ZMod p) :
    (1 - 11 / (p.sqrt : ℝ)^3)*(p:ℝ)^4 ≤
      (Nat.card {v : ZMod p × ZMod p × ZMod p × ZMod p × ZMod p //
        v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = n ∧ (v.1 ≠ 0 ∨ v.2.1 ≠ 0)} : ℝ) := by
  refine le_trans ?_ (primitive_sharp p (by omega) n)
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num) (by positivity)) _) (by positivity)

end Large

namespace LocalCount
open Finset

theorem weighted (p k : ℕ) (hp : p.Prime) (n : ZMod (p^(k+1))) :
    (if p < 2304 then ((((p-1 : ℕ) : ℝ) / p)^2 / (if p = 2 then 2 else 1)) else 1-11 / (p.sqrt : ℝ)^3) * ((p:ℝ)^(k+1))^4 ≤
      Nat.card {v : ZMod (p^(k+1)) × ZMod (p^(k+1)) × ZMod (p^(k+1)) × ZMod (p^(k+1)) × ZMod (p^(k+1)) //
        v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = n} := by
  let : Fact p.Prime := ⟨hp⟩
  have pn : (0:ℝ) < p := by exact_mod_cast hp.pos
  by_cases low : p < 2304
  · have h := initial _ (pow_pos hp.pos _) n
    rw [Nat.totient_prime_pow_succ hp] at h
    have div : 2 ∣ p^(k+1) ↔ p = 2 := by
      exact ⟨fun d => (by have := hp.eq_two_or_odd; have hd : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow d; omega),
        by rintro rfl; exact dvd_pow_self _ (by omega)⟩
    simp only [div] at h
    rw [if_pos low]
    have eq : (((p-1:ℕ):ℝ)/p)^2 * ((p:ℝ)^(k+1))^4 =
        ((p:ℝ)^(k+1))^2 * ((p:ℝ)^k * ((p-1:ℕ):ℝ))^2 := by
      field_simp
      ring
    rw [div_mul_eq_mul_div,eq,div_le_iff₀ (by split <;> norm_num),mul_comm (Nat.card _ : ℝ)]
    by_cases two : p=2
    · rw [if_pos two] at h ⊢
      exact_mod_cast h
    · rw [if_neg two] at h ⊢
      exact_mod_cast h
  · let r := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p) n
    have h := Large.primitive p (le_of_not_gt low) r
    have lift := OddLift.liftFive p (by omega) k n
    let B := Nat.card {v : ZMod p × ZMod p × ZMod p × ZMod p × ZMod p //
      v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = r ∧ (v.1 ≠ 0 ∨ v.2.1 ≠ 0)}
    change p^(4*k)*B ≤ Nat.card {v : ZMod (p^(k+1)) × ZMod (p^(k+1)) × ZMod (p^(k+1)) × ZMod (p^(k+1)) × ZMod (p^(k+1)) //
      v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = n} at lift
    calc
      _ = (p:ℝ)^(4*k) * ((1-11/(p.sqrt:ℝ)^3)*(p:ℝ)^4) := by
        rw [if_neg low,mul_comm 4 k,pow_mul]
        ring
      _ ≤ (p:ℝ)^(4*k) * (B:ℝ) := mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ _ := by exact_mod_cast lift

theorem assemble (q : ℕ) (hq : 0 < q) (n : ZMod q) :
    (∏ p ∈ q.primeFactors, (if p < 2304 then ((((p-1 : ℕ) : ℝ) / p)^2 / (if p = 2 then 2 else 1)) else 1-11 / (p.sqrt : ℝ)^3)) * (q:ℝ)^4 ≤
      Nat.card {v : ZMod q × ZMod q × ZMod q × ZMod q × ZMod q //
        v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = n} := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    have ex : Nonempty {v : ZMod 1 × ZMod 1 × ZMod 1 × ZMod 1 × ZMod 1 //
      v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = n} := ⟨⟨0, Subsingleton.elim _ _⟩⟩
    rw [Nat.card_unique]
    simp
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hp,prod_singleton,Nat.cast_pow]
      exact weighted p k hp n
  | coprime a b ha hb cop iha ihb =>
    let : NeZero a := ⟨by omega⟩
    let : NeZero b := ⟨by omega⟩
    let e := ZMod.chineseRemainder cop
    have pos : 0 ≤ (∏ p ∈ b.primeFactors,
        (if p < 2304 then ((((p-1 : ℕ) : ℝ) / p)^2 / (if p = 2 then 2 else 1)) else 1-11 / (p.sqrt : ℝ)^3)) * (b:ℝ)^4 :=
      mul_nonneg (prod_nonneg fun p h => Weight.pos (Nat.prime_of_mem_primeFactors h)) (by positivity)
    have h := mul_le_mul (iha (by omega) (e n).1) (ihb (by omega) (e n).2) pos (by positivity)
    rw [Nat.primeFactors_mul (by omega) (by omega),prod_union cop.disjoint_primeFactors,
      Nat.cast_mul,mul_pow,mul_mul_mul_comm]
    exact h.trans (by exact_mod_cast (show
      Nat.card {v : ZMod a × ZMod a × ZMod a × ZMod a × ZMod a //
        v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = (e n).1} *
      Nat.card {v : ZMod b × ZMod b × ZMod b × ZMod b × ZMod b //
        v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = (e n).2} ≤
      Nat.card {v : ZMod (a*b) × ZMod (a*b) × ZMod (a*b) × ZMod (a*b) × ZMod (a*b) //
        v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = n} from crt cop n))

end LocalCount

/-- Uniform in the residue and in the modulus, including all prime powers. -/
theorem uniform (q : ℕ) (hq : 0 < q) (n : ZMod q) :
    q^4 ≤ 1024 * Nat.card {v : ZMod q × ZMod q × ZMod q × ZMod q × ZMod q //
      v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = n} := by
  have h := Weight.full q.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  have hh := (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (q:ℝ)^4)).trans (LocalCount.assemble q hq n)
  have hh' : (q:ℝ)^4 ≤ 1024 * (Nat.card {v : ZMod q × ZMod q × ZMod q × ZMod q × ZMod q //
    v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = n}:ℝ) := by linarith
  exact_mod_cast hh'

end Density

namespace Cover

-- The shift argument adapts @ashikul's proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/mo-446469.R1.H1.lean#L20-L31 (via LTS Wiki)
-- Balanced blocks extend our method for two squares and two fourth powers.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382747
private theorem addPowers_sound (bits e k c : ℕ)
    (h : (Nat.rec (motive := fun _ => ℕ) 0
      (fun j acc => acc ||| (bits <<< j ^ e)) c).testBit k = true) :
    ∃ j r : ℕ, j < c ∧ bits.testBit r = true ∧ k = r + j ^ e := by
  induction c with
  | zero => change (0 : ℕ).testBit k = true at h; simp at h
  | succ c ih =>
    change ((Nat.rec (motive := fun _ => ℕ) 0
      (fun j acc => acc ||| (bits <<< j ^ e)) c) ||| (bits <<< c ^ e)).testBit k = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨j,r,hj,hr,e⟩ := ih h
      exact ⟨j,r,Nat.lt_succ_of_lt hj,hr,e⟩
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at h
      have hle : c ^ e ≤ k := of_decide_eq_true h.1
      exact ⟨c, _, Nat.lt_succ_self _, h.2, (Nat.sub_add_cancel hle).symm⟩

/-- A block with start i stores the shifts j^e - i^e for i ≤ j < i + 2^h.
    Splitting each block in half keeps the intermediate shifts small. -/
private theorem block (b e h i k : ℕ)
    (hk : (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => b)
      (fun d row l => let j := l + 2^d; row l ||| (row j <<< (j^e-l^e))) h i).testBit k = true) :
    ∃ j r : ℕ, j < i + 2^h ∧ b.testBit r = true ∧ i^e + k = j^e + r := by
  induction h generalizing i k with
  | zero => exact ⟨i, k, by simp, hk, rfl⟩
  | succ h ih =>
    let row := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => b)
      (fun d row l => let j := l + 2^d; row l ||| (row j <<< (j^e-l^e))) h
    change (row i ||| (row (i+2^h) <<< ((i+2^h)^e-i^e))).testBit k = true at hk
    rw [Nat.testBit_or, Bool.or_eq_true] at hk
    rw [pow_succ]
    rcases hk with h₁ | h₂
    · obtain ⟨j,r,hj,hr,he⟩ := ih i k h₁
      exact ⟨j,r,by omega,hr,he⟩
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at h₂
      obtain ⟨j,r,hj,hr,he⟩ := ih _ _ h₂.2
      have hle : (i+2^h)^e-i^e ≤ k := of_decide_eq_true h₂.1
      have ht : i^e ≤ (i+2^h)^e := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
      exact ⟨j,r,by omega,hr,by omega⟩

private theorem unpack (a d f g h N : ℕ)
    (cert :
      let tree (b e : ℕ) := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => b)
        (fun s row l => let j := l + 2^s; row l ||| (row j <<< (j^e-l^e)))
      let shift (b e : ℕ) := Nat.rec (motive := fun _ => ℕ) 0
        (fun j acc => acc ||| (b <<< j ^ e))
      let squares := shift (tree 1 2 d 0) 2 a
      let partials := shift (shift squares 4 f) 4 g
      let mask := (1 <<< N)-1
      (tree partials 4 h 0 &&& mask) = mask)
    (n : ℕ) (hn : n < N) : ∃ u v x y z : ℕ,
    u < a ∧ v < 2^d ∧ x < f ∧ y < g ∧ z < 2^h ∧ n = u^2+v^2+x^4+y^4+z^4 := by
  let tree (b e : ℕ) := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => b)
    (fun s row l => let j := l + 2^s; row l ||| (row j <<< (j^e-l^e)))
  let shift (b e : ℕ) := Nat.rec (motive := fun _ => ℕ) 0
    (fun j acc => acc ||| (b <<< j ^ e))
  let squares := shift (tree 1 2 d 0) 2 a
  let partials := shift (shift squares 4 f) 4 g
  let mask : ℕ := (1 <<< N)-1
  have hm : mask.testBit n = true := by
    dsimp only [mask]
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hn
  have hb : (tree partials 4 h 0 &&& mask).testBit n = true := by rw [cert]; exact hm
  rw [Nat.testBit_and, Bool.and_eq_true] at hb
  obtain ⟨z, _, hz, hr, h₁⟩ := block partials 4 h 0 n hb.1
  obtain ⟨y, _, hy, hs, h₂⟩ := addPowers_sound (shift squares 4 f) 4 _ g hr
  obtain ⟨x, _, hx, ht, h₃⟩ := addPowers_sound squares 4 _ f hs
  obtain ⟨u, _, hu, hw, h₄⟩ := addPowers_sound (tree 1 2 d 0) 2 _ a ht
  obtain ⟨v, r, hv, hbit, h₅⟩ := block 1 2 d 0 _ hw
  have hr0 : r = 0 := by
    by_contra he
    have := Nat.testBit_lt_two_pow (x := 1) (Nat.one_lt_two_pow he)
    simp_all only [Bool.false_eq_true]
  exact ⟨u,v,x,y,z,hu,by omega,hx,hy,by omega,by omega⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem box {n : ℕ} (hn : n < 268435456) : ∃ u v x y z : ℕ,
    u < 256 ∧ v < 2048 ∧ x < 48 ∧ y < 64 ∧ z < 128 ∧ n = u^2+v^2+x^4+y^4+z^4 := by
  exact unpack 256 11 48 64 7 268435456 (by decide +kernel) n hn

end Cover

/-- Additive orthogonality for a finite set of inputs and any nonzero modulus. -/
private theorem character_filter {q : ℕ} [NeZero q] {α : Type*} (s : Finset α)
    (f : α → ZMod q) (n : ZMod q) :
    (q:ℂ) * ((s.filter (fun x => f x = n)).card : ℂ) =
    ∑ a : ZMod q, ZMod.stdAddChar (-(a*n)) * ∑ x ∈ s, ZMod.stdAddChar (a*f x) := by
  have move (a : ZMod q) (x : α) : -(a*n) + a*f x = a*(f x-n) := by ring
  simp_rw [mul_sum, ← AddChar.map_add_eq_mul, move]
  rw [sum_comm]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), sub_eq_zero, ZMod.card]
  simp only [apply_ite Nat.cast, Nat.cast_zero]
  rw [← sum_filter]
  simp [mul_comm]

/-- The box may consist of integers reduced modulo q or residue classes themselves. -/
private theorem box {q : ℕ} [NeZero q] {α β : Type*} (S : Finset α) (T : Finset β)
    (g : α → ZMod q) (h : β → ZMod q) (n : ZMod q) :
    let f := fun v : α × α × β × β × β =>
      (g v.1)^2+(g v.2.1)^2+(h v.2.2.1)^4+(h v.2.2.2.1)^4+(h v.2.2.2.2)^4
    (q:ℂ) * (((S ×ˢ S ×ˢ T ×ˢ T ×ˢ T).filter (fun v => f v = n)).card : ℂ) =
    ∑ a : ZMod q, ZMod.stdAddChar (-(a*n)) *
      (∑ x ∈ S, ZMod.stdAddChar (a*(g x)^2))^2 *
      (∑ z ∈ T, ZMod.stdAddChar (a*(h z)^4))^3 := by
  intro f
  rw [character_filter]
  refine sum_congr rfl fun a _ => ?_
  simp only [f, sum_product, mul_add, AddChar.map_add_eq_mul, ← mul_sum, ← sum_mul]
  ring

def H1 : Prop :=
  ∀ n : ℕ, 268435456 ≤ n →
    let T := n.sqrt.sqrt + 1
    let M := 8 * T^4
    let : NeZero M := ⟨by unfold M T; positivity⟩
    let D := (Icc 1 T).lcm id
    let L : ℝ := (T:ℝ)^7 * (Nat.card {v : ZMod D × ZMod D × ZMod D × ZMod D × ZMod D //
      v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = (n : ZMod D)} : ℝ) / (D:ℝ)^4
    let arc := (univ : Finset (ZMod M)).filter (fun a =>
      ∃ d ∈ Icc 1 T, min (a.val*d%M) (M-a.val*d%M) ≤ 8*T)
    let φ := ZMod.stdAddChar (N := M)
    let W (a : ZMod M) := (φ (-(a*(n:ZMod M))) *
      (∑ x ∈ range (T^2), φ (a*(x:ZMod M)^2))^2 *
      (∑ z ∈ range T, φ (a*(z:ZMod M)^4))^3).re
    3*L ≤ ∑ a ∈ arc, W a

def H2 : Prop :=
  ∀ n : ℕ, 268435456 ≤ n →
    let T := n.sqrt.sqrt + 1
    let M := 8 * T^4
    let : NeZero M := ⟨by unfold M T; positivity⟩
    let D := (Icc 1 T).lcm id
    let L : ℝ := (T:ℝ)^7 * (Nat.card {v : ZMod D × ZMod D × ZMod D × ZMod D × ZMod D //
      v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = (n : ZMod D)} : ℝ) / (D:ℝ)^4
    let arc := (univ : Finset (ZMod M)).filter (fun a =>
      ∃ d ∈ Icc 1 T, min (a.val*d%M) (M-a.val*d%M) ≤ 8*T)
    let φ := ZMod.stdAddChar (N := M)
    let W (a : ZMod M) := (φ (-(a*(n:ZMod M))) *
      (∑ x ∈ range (T^2), φ (a*(x:ZMod M)^2))^2 *
      (∑ z ∈ range T, φ (a*(z:ZMod M)^4))^3).re
    (-(2*L)) ≤ ∑ a ∈ univ \ arc, W a


theorem transfer (h₁ : H1) (h₂ : H2) {n : ℕ} (hn : 268435456 ≤ n) :
    let T := n.sqrt.sqrt+1
    T^3 ≤ 8192 * (((range (T^2) ×ˢ range (T^2) ×ˢ range T ×ˢ range T ×ˢ range T).filter
      (fun v => v.1^2+v.2.1^2+v.2.2.1^4+v.2.2.2.1^4+v.2.2.2.2^4=n)).card) := by
  let T := n.sqrt.sqrt + 1
  let M := 8 * T^4
  let : NeZero M := ⟨by unfold M T; positivity⟩
  let D := (Icc 1 T).lcm id
  let L : ℝ := (T:ℝ)^7 * (Nat.card {v : ZMod D × ZMod D × ZMod D × ZMod D × ZMod D //
      v.1^2 + v.2.1^2 + v.2.2.1^4 + v.2.2.2.1^4 + v.2.2.2.2^4 = (n : ZMod D)} : ℝ) / (D:ℝ)^4
  let arc := (univ : Finset (ZMod M)).filter (fun a =>
      ∃ d ∈ Icc 1 T, min (a.val*d%M) (M-a.val*d%M) ≤ 8*T)
  let φ := ZMod.stdAddChar (N := M)
  let W (a : ZMod M) := (φ (-(a*(n:ZMod M))) *
      (∑ x ∈ range (T^2), φ (a*(x:ZMod M)^2))^2 *
      (∑ z ∈ range T, φ (a*(z:ZMod M)^4))^3).re

  let B := range (T^2) ×ˢ range (T^2) ×ˢ range T ×ˢ range T ×ˢ range T
  let f (v : ℕ × ℕ × ℕ × ℕ × ℕ) := v.1^2+v.2.1^2+v.2.2.1^4+v.2.2.2.1^4+v.2.2.2.2^4
  let R := (B.filter (fun v => f v = n)).card
  change T^3 ≤ 8192 * R
  have ht : 0 < T := by unfold T; omega
  have hd : 0 < D := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun d hd =>
    (by have := (mem_Icc.mp hd).1; exact (show 0 < d by omega).ne'))
  have lower : (T:ℝ)^7 ≤ 1024*L := by
    have hu := Density.uniform D hd (n:ZMod D)
    unfold L
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hu) (by positivity)
  have he : (M:ℝ)*R = ∑ a, W a := by
    have e := box (q := M) (range (T^2)) (range T)
      (fun x => (x:ZMod M)) (fun z => (z:ZMod M)) (n:ZMod M)
    let g (v : ℕ × ℕ × ℕ × ℕ × ℕ) : ZMod M :=
      (v.1:ZMod M)^2+(v.2.1:ZMod M)^2+(v.2.2.1:ZMod M)^4+
      (v.2.2.2.1:ZMod M)^4+(v.2.2.2.2:ZMod M)^4
    have same : B.filter (fun v => g v = (n:ZMod M)) = B.filter (fun v => f v = n) := by
      refine filter_congr fun v hv => ?_
      have cast : g v = (f v:ZMod M) := by simp [g,f]
      have hN : n < M := by
        have h : n.sqrt < T^2 := Nat.sqrt_lt'.mp (by unfold T; omega)
        have h' := Nat.sqrt_lt'.mp h
        rw [← pow_mul] at h'
        change n < T^4 at h'
        unfold M
        omega
      have hf : f v < M := by
        simp only [B,mem_product,mem_range] at hv
        obtain ⟨u,w,x,y,z⟩ := hv
        have a := Nat.pow_lt_pow_left u (by decide : 2 ≠ 0)
        have b := Nat.pow_lt_pow_left w (by decide : 2 ≠ 0)
        rw [← pow_mul,show 2*2=(4:ℕ) by decide] at a b
        have c := Nat.pow_lt_pow_left x (by decide : 4 ≠ 0)
        have d := Nat.pow_lt_pow_left y (by decide : 4 ≠ 0)
        have e' := Nat.pow_lt_pow_left z (by decide : 4 ≠ 0)
        unfold f M
        omega
      rw [cast, ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt hN]
    have complex : (M:ℂ)*(R:ℂ) = ∑ a : ZMod M, φ (-(a*(n:ZMod M))) *
        (∑ x ∈ range (T^2), φ (a*(x:ZMod M)^2))^2 *
        (∑ z ∈ range T, φ (a*(z:ZMod M)^4))^3 := by
      unfold R
      rw [←same]
      exact e
    simpa only [W,Complex.re_sum,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
      zero_mul,sub_zero] using congrArg Complex.re complex
  have total : L ≤ (M:ℝ)*R := by
    have a : 3*L ≤ ∑ a ∈ arc, W a := h₁ n hn
    have b : -(2*L) ≤ ∑ a ∈ univ \ arc, W a := h₂ n hn
    rw [he,← sum_sdiff (subset_univ arc)]
    linarith
  have big := lower.trans (mul_le_mul_of_nonneg_left total (by norm_num))
  have claim : (T:ℝ)^3 ≤ 8192 * (R:ℝ) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (T:ℝ)^4 by positivity)
    unfold M at big
    push_cast at big
    linarith
  exact_mod_cast claim

theorem main : H1 → H2 → OMA.R_oeis_a271381_R1.H3 := by
  intro h₁ h₂ n _
  have repr : ∃ a b x y z : ℕ, n=a^2+b^2+x^4+y^4+z^4 := by
    by_cases small : n < 268435456
    · obtain ⟨a,b,x,y,z,_,_,_,_,_,eq⟩ := Cover.box small
      exact ⟨a,b,x,y,z,eq⟩
    · have h := transfer h₁ h₂ (le_of_not_gt small)
      let T := n.sqrt.sqrt+1
      have ht : 0 < T^3 := by unfold T; positivity
      have hits := lt_of_lt_of_le ht h
      rw [Nat.mul_pos_iff_of_pos_left (by decide : 0 < 8192),card_pos] at hits
      obtain ⟨⟨a,b,x,y,z⟩,mem⟩ := hits
      exact ⟨a,b,x,y,z,(mem_filter.mp mem).2.symm⟩
  obtain ⟨a,b,x,y,z,eq⟩ := repr
  refine ⟨x,y,z,by omega,Nat.eq_sq_add_sq_iff.mp ⟨a,b,by omega⟩⟩

end OMA.R_oeis_a271381_R1_H3_R1
