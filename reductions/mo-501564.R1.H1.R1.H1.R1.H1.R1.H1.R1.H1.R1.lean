import OMAReductions.R_mo_501564_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_501564_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

private def base (D : ℕ) : ℕ := 2 * D + 2

/- The form stores the signed norms and cross term of successive convergents. -/
private structure Forms where
  prev : ℤ
  cross : ℤ
  curr : ℤ

private def coeff (D : ℕ) (u : Forms) : ℕ :=
  max 1 (min (base D - 1) ((D.sqrt + u.cross.natAbs) / u.curr.natAbs))

private def forms (D : ℕ) : ℕ → Forms
  | 0 => ⟨1, D.sqrt, (D.sqrt : ℤ)^2 - D⟩
  | n + 1 =>
    let u := forms D n
    let a : ℤ := coeff D u
    ⟨u.curr, u.cross + a*u.curr, u.prev + 2*a*u.cross + a^2*u.curr⟩

private structure Convergents (R : Type) where
  pPrev : R
  p : R
  qPrev : R
  q : R

private def conv (D : ℕ) (R : Type) [Semiring R] : ℕ → Convergents R
  | 0 => ⟨1, D.sqrt, 0, 1⟩
  | n + 1 =>
    let u := conv D R n
    let a : R := coeff D (forms D n)
    ⟨u.p, u.pPrev + a*u.p, u.q, u.qPrev + a*u.q⟩

private def visible {k : ℕ} (x y : ZMod k) : Prop :=
  ¬ (y = 0 ∧ (x = 1 ∨ x = -1))

/- A negative norm witness is squared before its residues are tested. -/
private def accepts (D k n : ℕ) : Prop :=
  let r := (forms D n).curr
  let u := conv D (ZMod k) n
  (r = 1 ∧ visible u.p u.q) ∨
    (r = -1 ∧ visible (u.p^2 + (D : ZMod k)*u.q^2) (2*u.p*u.q))

private theorem formInv (D n : ℕ) :
    let u := conv D ℕ n
    let v := forms D n
    v.prev = (u.pPrev : ℤ)^2 - D*(u.qPrev : ℤ)^2 ∧
      v.cross = (u.pPrev : ℤ)*u.p - D*(u.qPrev : ℤ)*u.q ∧
      v.curr = (u.p : ℤ)^2 - D*(u.q : ℤ)^2 := by
  induction n with
  | zero => simp [conv, forms]
  | succ n ih =>
    dsimp only at ih
    simp only [conv, forms, Nat.cast_id, Nat.cast_add, Nat.cast_mul]
    obtain ⟨hp, hc, hq⟩ := ih
    rw [hp, hc, hq]
    exact ⟨rfl, by ring, by ring⟩

private theorem convCast (D k n : ℕ) :
    let u := conv D ℕ n
    let v := conv D (ZMod k) n
    (u.pPrev : ZMod k) = v.pPrev ∧ (u.p : ZMod k) = v.p ∧
      (u.qPrev : ZMod k) = v.qPrev ∧ (u.q : ZMod k) = v.q := by
  induction n with
  | zero => simp [conv]
  | succ n ih =>
    obtain ⟨hp, hP, hq, hQ⟩ := ih
    simp [conv, hp, hP, hq, hQ]

private theorem convBounds (D n : ℕ) :
    let u := conv D ℕ n
    let N := (base D)^(n+1)
    u.pPrev ≤ N ∧ u.p ≤ N ∧ u.qPrev ≤ N ∧ u.q ≤ N ∧ 0 < u.q := by
  have hM : 1 ≤ base D := by unfold base; omega
  induction n with
  | zero =>
    have hr := Nat.sqrt_le_self D
    simp only [conv, Nat.cast_id, zero_add, pow_one]
    unfold base
    omega
  | succ n ih =>
    dsimp only at ih
    obtain ⟨hp, hP, hq, hQ, hpos⟩ := ih
    let a := coeff D (forms D n)
    have ha : a + 1 ≤ base D := by
      have hb : 2 ≤ base D := by unfold base; omega
      have hc := min_le_left (base D - 1) ((D.sqrt + (forms D n).cross.natAbs) /
        (forms D n).curr.natAbs)
      change max 1 (min (base D - 1) _) + 1 ≤ base D
      omega
    have ha0 : 0 < a := by
      change 0 < max 1 _
      exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
    have hstep {z w : ℕ} (hz : z ≤ base D^(n+1)) (hw : w ≤ base D^(n+1)) :
        z+a*w ≤ base D^(n+1+1) := by
      rw [pow_succ]
      calc
        z+a*w ≤ base D^(n+1)+a*base D^(n+1) := Nat.add_le_add hz (Nat.mul_le_mul_left _ hw)
        _ = base D^(n+1)*(a+1) := by ring
        _ ≤ base D^(n+1)*base D := Nat.mul_le_mul_left _ ha
    have hle : base D^(n+1) ≤ base D^(n+1+1) :=
      pow_le_pow_right₀ hM (by omega)
    exact ⟨hP.trans hle, hstep hp hP, hQ.trans hle, hstep hq hQ,
      lt_of_lt_of_le (Nat.mul_pos ha0 hpos) (Nat.le_add_left _ _)⟩

def H1 : Prop :=
  ∃ B : ℕ, 4 ≤ B ∧ ∀ t : ℕ, B ≤ t →
    ∃ i ≤ B, ∃ a : Fin B,
      let D := (a.val + 1)*(t+i)
      ∃ n ≤ (base D)^2, accepts D B.factorial n

def H2 : Prop :=
  ∀ D k n : ℕ, 2 ≤ D → n ≤ (base D)^2 → accepts D k n →
    ∃ x y : ℕ, 0 < y ∧ y ≤ (base D)^(4*(base D)^3+3) ∧
      x^2 = 1+D*y^2 ∧ visible (k := k) (x : ZMod k) (y : ZMod k)

theorem convergent_sound : H2 := by
  intro D k n hD hn hacc
  let u := conv D ℕ n
  let v := conv D (ZMod k) n
  let M := base D
  have hM : 2 ≤ M := by dsimp [M, base]; omega
  have hM23 : M^2 ≤ M^3 := pow_le_pow_right₀ (by omega) (by decide)
  have hn' : n ≤ M^2 := hn
  have hpow : M^(2*n+3) ≤ M^(4*M^3+3) :=
    pow_le_pow_right₀ (by omega) (by omega)
  obtain ⟨_, _, hnorm⟩ := formInv D n
  obtain ⟨_, hp, _, hq, hqpos⟩ := convBounds D n
  obtain ⟨_, hcp, _, hcq⟩ := convCast D k n
  change u.p ≤ M^(n+1) at hp
  change u.q ≤ M^(n+1) at hq
  change 0 < u.q at hqpos
  change (u.p : ZMod k) = v.p at hcp
  change (u.q : ZMod k) = v.q at hcq
  change (forms D n).curr = (u.p : ℤ)^2 - D*(u.q : ℤ)^2 at hnorm
  rcases hacc with ⟨hr, hv⟩ | ⟨hr, hv⟩
  · refine ⟨u.p, u.q, hqpos, hq.trans ?_, ?_, ?_⟩
    · exact (pow_le_pow_right₀ (by omega : 1 ≤ M) (by omega : n+1 ≤ 2*n+3)).trans hpow
    · have he : (u.p : ℤ)^2 = 1 + (D : ℤ)*(u.q : ℤ)^2 := by linarith
      exact_mod_cast he
    · simpa only [hcp, hcq] using hv
  · have hneg : (u.p : ℤ)^2 - D*(u.q : ℤ)^2 = -1 := hnorm.symm.trans hr
    have hppos : 0 < u.p := by
      by_contra! hz
      have hz' : u.p = 0 := by omega
      have hpos : 1 ≤ u.q^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hqpos.ne')
      have hm := Nat.mul_le_mul hD hpos
      have hm' : (2 : ℤ) ≤ (D : ℤ)*(u.q : ℤ)^2 := by exact_mod_cast hm
      simp only [hz', Nat.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hneg
      linarith
    refine ⟨u.p^2+D*u.q^2, 2*u.p*u.q, by positivity, ?_, ?_, ?_⟩
    · calc
        2*u.p*u.q ≤ M*M^(n+1)*M^(n+1) := Nat.mul_le_mul (Nat.mul_le_mul hM hp) hq
        _ = M^(2*n+3) := by
          simp only [show 2*n+3 = 1+(n+1)+(n+1) by omega, pow_add, pow_one]
        _ ≤ M^(4*M^3+3) := hpow
    · have he : ((u.p : ℤ)^2+D*(u.q : ℤ)^2)^2 =
          1+(D : ℤ)*(2*(u.p : ℤ)*(u.q : ℤ))^2 := by
        linear_combination ((u.p : ℤ)^2-D*(u.q : ℤ)^2-1)*hneg
      exact_mod_cast he
    · simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hcp, hcq] using hv

theorem toSquareTest (D k n : ℕ) (hD : 2 ≤ D) (hn : n ≤ base D^2)
    (ha : accepts D k n) (hsound : H2) :
    let M := 2*D+2
    ∃ y : Fin (M^(4*M^3+3)+1), 0 < y.val ∧
      let z := 1+D*y.val^2
      let x := Nat.sqrt z
      x^2 = z ∧ ¬ (k ∣ y.val ∧
        (Int.ModEq k (x : ℤ) 1 ∨ Int.ModEq k (x : ℤ) (-1))) := by
  obtain ⟨x, y, hy, hbound, heq, hv⟩ := hsound D k n hD hn ha
  refine ⟨⟨y, Nat.lt_succ_of_le hbound⟩, hy, ?_⟩
  have hroot : (1+D*y^2).sqrt = x := by rw [← heq, Nat.sqrt_eq']
  dsimp only
  rw [hroot]
  refine ⟨heq, ?_⟩
  rintro ⟨hdiv, hx | hx⟩
  · apply hv
    refine ⟨(ZMod.natCast_eq_zero_iff y k).2 hdiv, Or.inl ?_⟩
    simpa using (ZMod.intCast_eq_intCast_iff (x : ℤ) 1 k).2 hx
  · apply hv
    refine ⟨(ZMod.natCast_eq_zero_iff y k).2 hdiv, Or.inr ?_⟩
    simpa using (ZMod.intCast_eq_intCast_iff (x : ℤ) (-1) k).2 hx


theorem main : H1 → H2 → OMA.R_mo_501564_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨B, hB, hcover⟩ hsound
  refine ⟨B, by omega, ?_⟩
  intro t ht
  obtain ⟨i, hi, a, n, hn, ha⟩ := hcover t ht
  have hD : 2 ≤ (a.val+1)*(t+i) := by
    simpa using Nat.mul_le_mul (show 1 ≤ a.val+1 by omega) (show 2 ≤ t+i by omega)
  exact ⟨i, hi, a, toSquareTest _ _ _ hD hn ha hsound⟩

end OMA.R_mo_501564_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

namespace OMA.R_mo_501564_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.Period

private structure Reduced (D : ℕ) where
  m : ℕ
  q : ℕ
  m_le : m ≤ D.sqrt
  q_lo : D.sqrt < m+q
  q_hi : q ≤ D.sqrt+m
  q_dvd : q ∣ D-m^2

namespace Reduced

variable {D : ℕ}

theorem q_pos (s : Reduced D) : 0 < s.q := by
  have := s.q_lo
  have := s.m_le
  omega

private def digit (s : Reduced D) : ℕ := (D.sqrt+s.m)/s.q

theorem digit_pos (s : Reduced D) : 0 < s.digit :=
  Nat.div_pos s.q_hi s.q_pos

private def nextM (s : Reduced D) : ℕ := s.digit*s.q-s.m

theorem nextM_add (s : Reduced D) : s.nextM+s.m = s.digit*s.q := by
  have hd := Nat.mul_div_le (D.sqrt+s.m) s.q
  have hr := Nat.mod_lt (D.sqrt+s.m) s.q_pos
  have he := Nat.mod_add_div (D.sqrt+s.m) s.q
  rw [mul_comm s.q] at he
  change (D.sqrt+s.m)%s.q+s.digit*s.q = _ at he
  have hm : s.m ≤ s.digit*s.q := by
    by_cases h : s.q ≤ D.sqrt
    · omega
    · have hq := Nat.mul_le_mul_right s.q s.digit_pos
      have := s.m_le
      omega
  exact Nat.sub_add_cancel hm

theorem nextM_le (s : Reduced D) : s.nextM ≤ D.sqrt := by
  have hd : s.digit*s.q ≤ D.sqrt+s.m := by
    simpa [digit, mul_comm] using Nat.mul_div_le (D.sqrt+s.m) s.q
  have := s.nextM_add
  omega

theorem nextM_lo (s : Reduced D) : D.sqrt < s.nextM+s.q := by
  have hr := Nat.mod_lt (D.sqrt+s.m) s.q_pos
  have he := Nat.mod_add_div (D.sqrt+s.m) s.q
  rw [mul_comm s.q] at he
  change (D.sqrt+s.m)%s.q+s.digit*s.q = _ at he
  have := s.nextM_add
  omega

theorem nextM_hi (s : Reduced D) : s.q ≤ D.sqrt+s.nextM := by
  have hq := Nat.mul_le_mul_right s.q s.digit_pos
  have := s.nextM_add
  have := s.m_le
  omega

theorem next_dvd (s : Reduced D) : s.q ∣ D - s.nextM^2 := by
  have hle : s.m^2 ≤ D :=
    (Nat.pow_le_pow_left s.m_le 2).trans (Nat.sqrt_le' D)
  have hle' : s.nextM^2 ≤ D :=
    (Nat.pow_le_pow_left s.nextM_le 2).trans (Nat.sqrt_le' D)
  obtain ⟨w, hw⟩ := s.q_dvd
  have hw' : (D : ℤ) - (s.m : ℤ)^2 = (s.q : ℤ)*(w : ℤ) := by
    exact_mod_cast (show ((D-s.m^2 : ℕ) : ℤ) = ((s.q*w : ℕ) : ℤ) from congrArg Nat.cast hw)
  have he : (s.nextM : ℤ)+(s.m : ℤ) = (s.digit : ℤ)*(s.q : ℤ) := by
    exact_mod_cast s.nextM_add
  apply Int.natCast_dvd_natCast.mp
  rw [Int.natCast_sub hle']
  push_cast
  refine ⟨(w : ℤ)+(s.digit : ℤ)*((s.m : ℤ)-s.nextM), ?_⟩
  linear_combination hw' + ((s.m : ℤ)-s.nextM)*he

private def nextQ (s : Reduced D) : ℕ := (D-s.nextM^2)/s.q

theorem nextQ_mul (s : Reduced D) : s.q*s.nextQ = D-s.nextM^2 :=
  Nat.mul_div_cancel' s.next_dvd

theorem nextQ_lo (s : Reduced D) (hn : D.sqrt^2 < D) :
    D.sqrt < s.nextM+s.nextQ := by
  have h := s.nextQ_mul
  have hm := s.nextM_le
  have hhi := s.nextM_hi
  by_contra! hc
  have hmul := Nat.mul_le_mul hhi (show s.nextQ ≤ D.sqrt-s.nextM by omega)
  have he : D.sqrt-s.nextM+s.nextM = D.sqrt := Nat.sub_add_cancel hm
  have hD : s.nextM^2 ≤ D := (Nat.pow_le_pow_left hm 2).trans (Nat.sqrt_le' D)
  have heD := Nat.sub_add_cancel hD
  rw [← h] at heD
  nlinarith only [hmul, he, heD, hn]

theorem nextQ_hi (s : Reduced D) : s.nextQ ≤ D.sqrt+s.nextM := by
  have h := s.nextQ_mul
  have hm := s.nextM_le
  have hlo := s.nextM_lo
  by_contra! hc
  have hmul := Nat.mul_le_mul (show D.sqrt+1-s.nextM ≤ s.q by omega)
    (show D.sqrt+1+s.nextM ≤ s.nextQ by omega)
  have he : D.sqrt+1-s.nextM+s.nextM = D.sqrt+1 := Nat.sub_add_cancel (by omega)
  have hD : s.nextM^2 ≤ D := (Nat.pow_le_pow_left hm 2).trans (Nat.sqrt_le' D)
  have heD := Nat.sub_add_cancel hD
  rw [← h] at heD
  nlinarith only [hmul, he, heD, Nat.lt_succ_sqrt' D]

private def next (s : Reduced D) (hn : D.sqrt^2 < D) : Reduced D :=
  ⟨s.nextM, s.nextQ, s.nextM_le, s.nextQ_lo hn, s.nextQ_hi,
    ⟨s.q, by rw [mul_comm, nextQ_mul]⟩⟩

theorem ext_mq {s t : Reduced D} (hm : s.m = t.m) (hq : s.q = t.q) : s = t := by
  cases s
  cases t
  simp_all

theorem next_injective (hn : D.sqrt^2 < D) : Function.Injective (fun s : Reduced D => s.next hn) := by
  intro s t h
  have hm := congrArg Reduced.m h
  have hq := congrArg Reduced.q h
  change s.nextM = t.nextM at hm
  change s.nextQ = t.nextQ at hq
  have hmul : s.q*s.nextQ = t.q*s.nextQ := by
    rw [s.nextQ_mul, hq, t.nextQ_mul, hm]
  have hpos : 0 < s.nextQ := (s.next hn).q_pos
  have hqs : s.q = t.q := Nat.eq_of_mul_eq_mul_right hpos hmul
  have hs := s.nextM_add
  have ht := t.nextM_add
  rw [← hm, ← hqs] at ht
  have hsd : D.sqrt < s.m+s.q := s.q_lo
  have htd : D.sqrt < t.m+s.q := by simpa only [hqs] using t.q_lo
  have hsm := s.m_le
  have htm := t.m_le
  apply ext_mq _ hqs
  rcases lt_trichotomy s.digit t.digit with hlt | heq | hgt
  · have hl := Nat.mul_le_mul_right s.q (show s.digit+1 ≤ t.digit by omega)
    rw [Nat.add_mul, one_mul, ← hs, ← ht] at hl
    omega
  · rw [heq] at hs
    omega
  · have hl := Nat.mul_le_mul_right s.q (show t.digit+1 ≤ s.digit by omega)
    rw [Nat.add_mul, one_mul, ← hs, ← ht] at hl
    omega

end Reduced

open Function

private def prior (D : ℕ) (hD : 0 < D) : Reduced D where
  m := D.sqrt
  q := 1
  m_le := le_rfl
  q_lo := by omega
  q_hi := by have := Nat.sqrt_pos.mpr hD; omega
  q_dvd := one_dvd _

private def code {D : ℕ} (s : Reduced D) :
    Fin (D.sqrt+1) × Fin (2*D.sqrt+1) :=
  (⟨s.m, by have := s.m_le; omega⟩, ⟨s.q, by have := s.q_hi; have := s.m_le; omega⟩)

theorem code_injective (D : ℕ) : Function.Injective (@code D) := by
  intro s t h
  exact Reduced.ext_mq (congrArg (fun u => u.1.val) h) (congrArg (fun u => u.2.val) h)

theorem period_to_prior (D : ℕ) (hD : 0 < D) (hn : D.sqrt^2 < D) :
    ∃ l, 0 < l ∧ l ≤ (2*D+2)^2 ∧
      (fun s : Reduced D => s.next hn)^[l] (prior D hD) = prior D hD := by
  let M := 2*D+2
  let f (s : Reduced D) := s.next hn
  let v := prior D hD
  let g (i : Fin (M^2+1)) := code (f^[i.val] v)
  have hc : Fintype.card (Fin (D.sqrt+1) × Fin (2*D.sqrt+1)) <
      Fintype.card (Fin (M^2+1)) := by
    have hr := Nat.sqrt_le_self D
    simp only [Fintype.card_prod, Fintype.card_fin]
    have hle := Nat.mul_le_mul (show D.sqrt+1 ≤ M by dsimp [M]; omega)
      (show 2*D.sqrt+1 ≤ M by dsimp [M]; omega)
    rw [← pow_two] at hle
    omega
  obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt g hc
  obtain ⟨i, j, hij, he⟩ : ∃ i j : Fin (M^2+1), i < j ∧ g i = g j := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i, j, h, he⟩
    · exact ⟨j, i, h, he.symm⟩
  have hab : i.val < j.val := hij
  have hji := j.isLt
  refine ⟨j.val-i.val, by omega, by change j.val-i.val ≤ M^2; omega, ?_⟩
  apply ((Reduced.next_injective hn).iterate i.val)
  rw [← iterate_add_apply, show i.val+(j.val-i.val) = j.val by omega]
  exact (code_injective D he).symm


open OMA.R_mo_501564_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

private theorem forms_det (D n : ℕ) :
    let u := forms D n
    u.cross^2-u.prev*u.curr = D := by
  induction n with
  | zero => simp [forms]
  | succ n ih =>
    dsimp only at ih
    simp only [forms]
    linear_combination ih

private def orbit (D : ℕ) (hD : 0 < D) (hn : D.sqrt^2 < D) (n : ℕ) : Reduced D :=
  (fun s : Reduced D => s.next hn)^[n+1] (prior D hD)

theorem orbit_succ (D : ℕ) (hD : 0 < D) (hn : D.sqrt^2 < D) (n : ℕ) :
    orbit D hD hn (n+1) = (orbit D hD hn n).next hn := by
  simp only [orbit, Function.iterate_succ_apply']

private theorem prior_m (D : ℕ) (hD : 0 < D) :
    (prior D hD).nextM = D.sqrt := by
  change (D.sqrt + D.sqrt) / 1 * 1 - D.sqrt = _
  simp

private theorem signed_forms (D : ℕ) (hD : 0 < D) (hn : D.sqrt^2 < D) (n : ℕ) :
    let s := orbit D hD hn n
    let sig := (-1 : ℤ)^n
    (forms D n).cross = sig*(s.m : ℤ) ∧
      (forms D n).curr = -sig*(s.q : ℤ) := by
  induction n with
  | zero =>
    have hm := prior_m D hD
    have hq : (prior D hD).nextQ = D-D.sqrt^2 := by
      rw [Reduced.nextQ, hm]
      change (D-D.sqrt^2)/1 = _
      simp
    simp [orbit, Reduced.next, hm, hq, forms, Int.natCast_sub hn.le]
  | succ n ih =>
    dsimp only at ih
    obtain ⟨hc, he⟩ := ih
    let s := orbit D hD hn n
    let sig := (-1 : ℤ)^n
    have hsig : sig^2 = 1 := by
      dsimp [sig]
      rw [← pow_mul, mul_comm n 2, pow_mul]
      norm_num
    have hsiga : sig.natAbs = 1 := by simp [sig, Int.natAbs_pow]
    change (forms D n).cross = sig*(s.m : ℤ) at hc
    change (forms D n).curr = -sig*(s.q : ℤ) at he
    have habsM : (forms D n).cross.natAbs = s.m := by
      simp [hc, Int.natAbs_mul, hsiga]
    have habsQ : (forms D n).curr.natAbs = s.q := by
      simp [he, Int.natAbs_mul, hsiga]
    have hd_le : s.digit ≤ base D-1 := by
      have hb := s.m_le.trans (Nat.sqrt_le_self D)
      have hr := Nat.sqrt_le_self D
      have hdiv := Nat.div_le_self (D.sqrt+s.m) s.q
      unfold base
      dsimp only [Reduced.digit] at *
      omega
    have ha : coeff D (forms D n) = s.digit := by
      rw [coeff, habsM, habsQ, ← Reduced.digit, min_eq_right hd_le,
        max_eq_right s.digit_pos]
    have hm : (s.nextM : ℤ)+(s.m : ℤ) = (s.digit : ℤ)*(s.q : ℤ) := by
      exact_mod_cast s.nextM_add
    have hc' : (forms D (n+1)).cross = -sig*(s.nextM : ℤ) := by
      simp only [forms, hc, he, ha]
      linear_combination sig*hm
    have he' : (forms D (n+1)).prev = -sig*(s.q : ℤ) := by simpa only [forms] using he
    have hqle : s.nextM^2 ≤ D := (Nat.pow_le_pow_left s.nextM_le 2).trans hn.le
    have hq : (s.q : ℤ)*s.nextQ = (D : ℤ)-(s.nextM : ℤ)^2 := by
      have hqc := congrArg (fun z : ℕ => (z : ℤ)) s.nextQ_mul
      simpa only [Nat.cast_mul, Int.natCast_sub hqle, Nat.cast_pow] using hqc
    have hdet := forms_det D (n+1)
    dsimp only at hdet
    rw [hc', he'] at hdet
    have hx : (-sig*(s.q : ℤ))*(forms D (n+1)).curr =
        (-sig*(s.q : ℤ))*(sig*(s.nextQ : ℤ)) := by
      linear_combination -hdet + sig^2*hq + (D : ℤ)*hsig
    have hsn : sig ≠ 0 := by
      intro hz
      simp [hz] at hsig
    have hqpos := s.q_pos
    have hneq : -sig*(s.q : ℤ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hsn) (by omega)
    have he'' := mul_left_cancel₀ hneq hx
    simp only [orbit_succ, Reduced.next, pow_succ, mul_neg, mul_one, neg_neg]
    exact ⟨hc', he''⟩

/- For a nonsquare discriminant the search reaches norm one or minus one. -/
theorem return_to_unit_norm (D : ℕ) (hD : 0 < D) (hn : D.sqrt^2 < D) :
    ∃ n ≤ (base D)^2, (forms D n).curr.natAbs = 1 := by
  obtain ⟨l, hlo, hhi, he⟩ := period_to_prior D hD hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hlo.ne'
  refine ⟨n, by change n ≤ (2*D+2)^2; omega, ?_⟩
  have hs : orbit D hD hn n = prior D hD := he
  have hx := (signed_forms D hD hn n).2
  simp [hx, hs, Int.natAbs_pow, prior]

end OMA.R_mo_501564_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.Period
