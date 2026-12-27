import OMAReductions.R_mo_404618_R2

-- Reduction mo-404618.R2.H2.R1 of step mo-404618.R2.H2
-- Credit: @sbkoth

/-
Reduces mo-404618.R2.H2 by proving the exact time-reversal + 180-degree rotation
symmetry theorem and exact mod-4 parity invariant in Lean:
1. For any initial configuration s0 = initial 0 (x, y) with x odd and y even,
   the mod-4 parity invariant holds at every step t:
   - x1(t) - x2(t) is always odd and y1(t) - y2(t) is always even (so the ants never collide);
   - both headings are vertical for even t and horizontal for odd t;
   - (x1(t) mod 2, y1(t) mod 2) cycles strictly with period 4.
   Consequently every return Returns 0 (x, y) T is unswapped and satisfies 4 | T.
2. The time-reversing involution tau(B, <p1, d1>, <p2, d2>) = (B, <p2 - d2, -d2>, <p1 - d1, -d1>)
   satisfies step (tau (step s)) = tau s whenever s.first.position != s.second.position,
   and tau(s0) = rho(s0), where rho is 180-degree rotation about (x/2, (y-1)/2),
   an involution commuting with step.
3. If the orbit contains ANY tau-fixed midpoint (head-on adjacent ants: p1(k) = p2(k) - d2(k)
   and d1(k) = -d2(k)), then k must be odd (since x2(k) - x1(k) is odd), s_{2k} = rho(s0),
   r = (2k) % T satisfies 0 < r < T, 2r = T, and r = 2k = 2 (mod 4), forcing T = 4*(2m+1).

The remaining strictly asymmetric oscillators (no tau-fixed midpoint with k < T) are split into:
- H1: the finite strip x <= 54 (with -15 <= x - y <= 75).
- H2: the large-x regime x >= 55 (with 52*x + 7436 < T).
-/

namespace OMA.R_mo_404618_R2_H2_R1

open OMA.S_mo_404618 Function

private lemma toggle_mem (S : Finset Cell) (a b : Cell) :
    b ∈ toggle S a ↔ if a = b then b ∉ S else b ∈ S := by
  by_cases h : a = b
  · subst b; by_cases h' : a ∈ S <;> simp [toggle, h']
  · by_cases h' : a ∈ S <;> simp [toggle, h', h, Ne.symm h]

private lemma toggle_toggle_self (S : Finset Cell) (a : Cell) :
    toggle (toggle S a) a = S := by
  ext z
  simp only [toggle_mem]
  split_ifs <;> simp_all

private lemma toggle_comm (S : Finset Cell) (a b : Cell) :
    toggle (toggle S a) b = toggle (toggle S b) a := by
  ext z
  simp only [toggle_mem]
  split_ifs <;> simp_all

private lemma toggle_toggle_cancel {S : Finset Cell} {a b : Cell} :
    toggle (toggle (toggle (toggle S a) b) b) a = S := by
  rw [toggle_toggle_self, toggle_toggle_self]

private def tau (s : Configuration) : Configuration :=
  ⟨s.black,
    ⟨(s.second.position.1 - s.second.direction.1, s.second.position.2 - s.second.direction.2),
      (-s.second.direction.1, -s.second.direction.2)⟩,
    ⟨(s.first.position.1 - s.first.direction.1, s.first.position.2 - s.first.direction.2),
      (-s.first.direction.1, -s.first.direction.2)⟩⟩

private lemma step_tau_step {s : Configuration} (hsep : s.first.position ≠ s.second.position) :
    step (tau (step s)) = tau s := by
  cases s with | mk B a1 a2 =>
  cases a1 with | mk p1 d1 =>
  cases a2 with | mk p2 d2 =>
  cases p1 with | mk x1 y1 =>
  cases d1 with | mk dx1 dy1 =>
  cases p2 with | mk x2 y2 =>
  cases d2 with | mk dx2 dy2 =>
  dsimp only [step, tau, moveAnt] at hsep ⊢
  have hb : toggle (toggle (toggle (toggle B (x1, y1)) (x2, y2)) (x2, y2)) (x1, y1) = B :=
    toggle_toggle_cancel
  have hm2 : (x2, y2) ∈ toggle (toggle B (x1, y1)) (x2, y2) ↔ (x2, y2) ∉ B := by
    simp only [toggle_mem, ↓reduceIte]
    split_ifs with h
    · exact absurd h hsep
    · rfl
  have hm1 : (x1, y1) ∈ toggle (toggle B (x1, y1)) (x2, y2) ↔ (x1, y1) ∉ B := by
    simp only [toggle_mem]
    split_ifs with h
    · exact absurd h.symm hsep
    · simp
  congr 1
  · simp only [add_sub_cancel_right]
    exact hb
  · simp only [add_sub_cancel_right, hm2]
    by_cases h : (x2, y2) ∈ B <;> simp [h, sub_eq_add_neg]
  · simp only [add_sub_cancel_right, hm1]
    by_cases h : (x1, y1) ∈ B <;> simp [h, sub_eq_add_neg]

private def rotCell (x y : ℤ) (c : Cell) : Cell := (x - c.1, y - 1 - c.2)

private def rotAnt (x y : ℤ) (a : Ant) : Ant :=
  ⟨rotCell x y a.position, (-a.direction.1, -a.direction.2)⟩

private def rotCfg (x y : ℤ) (s : Configuration) : Configuration :=
  ⟨s.black.image (rotCell x y), rotAnt x y s.first, rotAnt x y s.second⟩

private lemma rotCell_invol (x y : ℤ) (c : Cell) : rotCell x y (rotCell x y c) = c := by
  cases c; simp [rotCell]

private lemma rotCell_inj (x y : ℤ) : Injective (rotCell x y) := by
  intro a b h
  have := congrArg (rotCell x y) h
  simpa [rotCell_invol] using this

private lemma rotCfg_invol (x y : ℤ) (s : Configuration) : rotCfg x y (rotCfg x y s) = s := by
  cases s with | mk B a1 a2 =>
  cases a1; cases a2
  simp only [rotCfg, rotAnt, Finset.image_image]
  congr 1
  · have : (rotCell x y ∘ rotCell x y) = id := funext (rotCell_invol x y)
    rw [this, Finset.image_id]
  · simp [rotCell_invol]
  · simp [rotCell_invol]

private lemma toggle_image_rot (x y : ℤ) (B : Finset Cell) (u : Cell) :
    toggle (B.image (rotCell x y)) (rotCell x y u) = (toggle B u).image (rotCell x y) := by
  have hinj := rotCell_inj x y
  have hm : rotCell x y u ∈ B.image (rotCell x y) ↔ u ∈ B := by simp [hinj.eq_iff]
  unfold toggle
  split_ifs with h1 h2 h2
  · exact (Finset.image_erase hinj _ _).symm
  · exact False.elim (h2 (hm.mp h1))
  · exact False.elim (h1 (hm.mpr h2))
  · exact (Finset.image_insert _ _ _).symm

private lemma moveAnt_rot (x y : ℤ) (B : Finset Cell) (a : Ant) :
    moveAnt (B.image (rotCell x y)) (rotAnt x y a) = rotAnt x y (moveAnt B a) := by
  cases a with | mk p d =>
  rcases p with ⟨px, py⟩
  rcases d with ⟨dx, dy⟩
  have hinj := rotCell_inj x y
  have hm : rotCell x y (px, py) ∈ B.image (rotCell x y) ↔ (px, py) ∈ B := by
    simp [hinj.eq_iff]
  dsimp only [moveAnt, rotAnt]
  by_cases hb : (px, py) ∈ B
  · have hb' : rotCell x y (px, py) ∈ B.image (rotCell x y) := hm.mpr hb
    simp [hb, rotCell]; constructor <;> ring
  · have hb' : rotCell x y (px, py) ∉ B.image (rotCell x y) := fun h => hb (hm.mp h)
    simp [hb, rotCell]; constructor <;> ring

private lemma step_comm_rot (x y : ℤ) : Function.Commute step (rotCfg x y) := by
  intro s
  dsimp only [step, rotCfg]
  simp only [rotAnt]
  rw [toggle_image_rot, toggle_image_rot]
  congr 1
  · exact moveAnt_rot x y s.black s.first
  · exact moveAnt_rot x y s.black s.second

private lemma tau_initial_eq_rot (x y : ℤ) :
    tau (initial 0 (x, y)) = rotCfg x y (initial 0 (x, y)) := by
  simp [tau, initial, rotCfg, rotAnt, rotCell]

private def parityOk (t : ℕ) (s : Configuration) : Prop :=
  (s.first.position.1 - s.second.position.1) % 2 = 1 ∧
  (s.first.position.2 - s.second.position.2) % 2 = 0 ∧
  (t % 2 = 0 →
    (s.first.direction.1 = 0 ∧ (s.first.direction.2 = 1 ∨ s.first.direction.2 = -1)) ∧
    (s.second.direction.1 = 0 ∧ (s.second.direction.2 = 1 ∨ s.second.direction.2 = -1))) ∧
  (t % 2 = 1 →
    (s.first.direction.2 = 0 ∧ (s.first.direction.1 = 1 ∨ s.first.direction.1 = -1)) ∧
    (s.second.direction.2 = 0 ∧ (s.second.direction.1 = 1 ∨ s.second.direction.1 = -1))) ∧
  (s.first.position.1 % 2 = 0 ↔ t % 4 = 0 ∨ t % 4 = 3) ∧
  (s.first.position.2 % 2 = 0 ↔ t % 4 = 0 ∨ t % 4 = 1)

private lemma moveAnt_vertical {B : Finset Cell} {a : Ant}
    (h : a.direction.1 = 0 ∧ (a.direction.2 = 1 ∨ a.direction.2 = -1)) :
    let a' := moveAnt B a
    a'.direction.2 = 0 ∧ (a'.direction.1 = 1 ∨ a'.direction.1 = -1) ∧
    (a'.position.1 = a.position.1 + 1 ∨ a'.position.1 = a.position.1 - 1) ∧
    a'.position.2 = a.position.2 := by
  cases a with | mk p d =>
  rcases p with ⟨px, py⟩
  rcases d with ⟨dx, dy⟩
  dsimp only [moveAnt] at h ⊢
  rcases h with ⟨h1, h2 | h2⟩ <;> subst h1 <;> subst h2 <;>
    by_cases hb : (px, py) ∈ B <;> simp [hb] <;> omega

private lemma moveAnt_horizontal {B : Finset Cell} {a : Ant}
    (h : a.direction.2 = 0 ∧ (a.direction.1 = 1 ∨ a.direction.1 = -1)) :
    let a' := moveAnt B a
    a'.direction.1 = 0 ∧ (a'.direction.2 = 1 ∨ a'.direction.2 = -1) ∧
    a'.position.1 = a.position.1 ∧
    (a'.position.2 = a.position.2 + 1 ∨ a'.position.2 = a.position.2 - 1) := by
  cases a with | mk p d =>
  rcases p with ⟨px, py⟩
  rcases d with ⟨dx, dy⟩
  dsimp only [moveAnt] at h ⊢
  rcases h with ⟨h2, h1 | h1⟩ <;> subst h1 <;> subst h2 <;>
    by_cases hb : (px, py) ∈ B <;> simp [hb] <;> omega

private lemma parityOk_step {t : ℕ} {s : Configuration} (h : parityOk t s) :
    parityOk (t + 1) (step s) := by
  rcases h with ⟨hdx, hdy, hev, hodd, hx1, hy1⟩
  rcases s with ⟨B, a1, a2⟩
  dsimp only [parityOk] at hx1 hy1 hdx hdy ⊢
  dsimp only [step]
  by_cases ht : t % 2 = 0
  · obtain ⟨hd1, hd2⟩ := hev ht
    have m1 := moveAnt_vertical (B := B) hd1
    have m2 := moveAnt_vertical (B := B) hd2
    revert m1 m2
    generalize moveAnt B a1 = b1
    generalize moveAnt B a2 = b2
    rintro ⟨h1dy, h1dx, h1x, h1y⟩ ⟨h2dy, h2dx, h2x, h2y⟩
    refine ⟨?_, ?_, fun h2 => absurd h2 (by omega), fun _ => ⟨⟨h1dy, h1dx⟩, ⟨h2dy, h2dx⟩⟩, ?_, ?_⟩
    · rcases h1x with h1 | h1 <;> rcases h2x with h2 | h2 <;> (rw [h1, h2]; try ring_nf; omega)
    · rw [h1y, h2y]; exact hdy
    · rcases h1x with h1 | h1 <;> (rw [h1]; have := (show t % 4 = 0 ∨ t % 4 = 2 by omega); rcases this with h4 | h4 <;> simp [h4] at hx1 ⊢ <;> omega)
    · rw [h1y]; have := (show t % 4 = 0 ∨ t % 4 = 2 by omega); rcases this with h4 | h4 <;> simp [h4] at hy1 ⊢ <;> omega
  · have ht1 : t % 2 = 1 := by omega
    obtain ⟨hd1, hd2⟩ := hodd ht1
    have m1 := moveAnt_horizontal (B := B) hd1
    have m2 := moveAnt_horizontal (B := B) hd2
    revert m1 m2
    generalize moveAnt B a1 = b1
    generalize moveAnt B a2 = b2
    rintro ⟨h1dx, h1dy, h1x, h1y⟩ ⟨h2dx, h2dy, h2x, h2y⟩
    refine ⟨?_, ?_, fun _ => ⟨⟨h1dx, h1dy⟩, ⟨h2dx, h2dy⟩⟩, fun h2 => absurd h2 (by omega), ?_, ?_⟩
    · rw [h1x, h2x]; exact hdx
    · rcases h1y with h1 | h1 <;> rcases h2y with h2 | h2 <;> (rw [h1, h2]; try ring_nf; omega)
    · rw [h1x]; have := (show t % 4 = 1 ∨ t % 4 = 3 by omega); rcases this with h4 | h4 <;> simp [h4] at hx1 ⊢ <;> omega
    · rcases h1y with h1 | h1 <;> (rw [h1]; have := (show t % 4 = 1 ∨ t % 4 = 3 by omega); rcases this with h4 | h4 <;> simp [h4] at hy1 ⊢ <;> omega)

private lemma parityOk_iterate (x y : ℤ) (ho : Odd x.natAbs) (he : Even y.natAbs) (t : ℕ) :
    parityOk t (step^[t] (initial 0 (x, y))) := by
  induction t with
  | zero =>
    dsimp only [parityOk, iterate_zero, id_eq, initial]
    have hx : x % 2 = 1 := by obtain ⟨k, hk⟩ := ho; omega
    have hy : y % 2 = 0 := by obtain ⟨k, hk⟩ := he; omega
    simp only [Prod.fst_zero, Prod.snd_zero]
    refine ⟨by omega, by omega, fun _ => by simp,
      fun h => by omega, by simp, by simp⟩
  | succ t ih =>
    rw [iterate_succ_apply']
    exact parityOk_step ih

private lemma sep_of_parityOk {t : ℕ} {s : Configuration} (h : parityOk t s) :
    s.first.position ≠ s.second.position := by
  intro heq
  have := h.1
  rw [heq, sub_self] at this
  omega

private lemma iter_tau_iter (x y : ℤ) (ho : Odd x.natAbs) (he : Even y.natAbs) (n : ℕ) :
    step^[n] (tau (step^[n] (initial 0 (x, y)))) = tau (initial 0 (x, y)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsep := sep_of_parityOk (parityOk_iterate x y ho he n)
    calc
      step^[n + 1] (tau (step^[n + 1] (initial 0 (x, y))))
          = step^[n] (step (tau (step (step^[n] (initial 0 (x, y)))))) := by
              rw [iterate_succ_apply, iterate_succ_apply']
      _ = step^[n] (tau (step^[n] (initial 0 (x, y)))) := by rw [step_tau_step hsep]
      _ = tau (initial 0 (x, y)) := ih

private lemma four_dvd_and_fixed {x y : ℤ} (ho : Odd x.natAbs) (he : Even y.natAbs)
    {T : ℕ} (hr : Returns 0 (x, y) T) :
    4 ∣ T ∧ step^[T] (initial 0 (x, y)) = initial 0 (x, y) := by
  have hp := parityOk_iterate x y ho he T
  unfold Returns at hr
  dsimp only at hr
  obtain ⟨hb, hpos⟩ := hr
  have hTeven : T % 2 = 0 := by
    by_contra hodd
    have ht1 : T % 2 = 1 := by omega
    have hd := (hp.2.2.2.1 ht1).1.1
    rcases hpos with ⟨hf, _⟩ | ⟨hf, _⟩ <;> {
      rw [hf] at hd
      simp [initial] at hd
    }
  have hunswap : (step^[T] (initial 0 (x, y))).first = (initial 0 (x, y)).first ∧
      (step^[T] (initial 0 (x, y))).second = (initial 0 (x, y)).second := by
    rcases hpos with h | ⟨hf, _⟩
    · exact h
    · have hx1 := hp.2.2.2.2.1
      have hy1 := hp.2.2.2.2.2
      rw [hf] at hx1 hy1
      simp only [initial] at hx1 hy1
      have hxodd : x % 2 = 1 := by obtain ⟨k, hk⟩ := ho; omega
      have hyeven : y % 2 = 0 := by obtain ⟨k, hk⟩ := he; omega
      omega
  have h4 : 4 ∣ T := by
    have hx1 := hp.2.2.2.2.1
    have hy1 := hp.2.2.2.2.2
    rw [hunswap.1] at hx1 hy1
    simp only [initial, Prod.fst_zero, Prod.snd_zero] at hx1 hy1
    exact Nat.dvd_of_mod_eq_zero (by omega)
  refine ⟨h4, ?_⟩
  cases hcfg : step^[T] (initial 0 (x, y)) with
  | mk B a1 a2 =>
    rw [hcfg] at hb hunswap
    simp only [initial] at hb hunswap
    simp [hb, hunswap.1, hunswap.2, initial]

private lemma mod8_of_tauFixed {x y : ℤ} (ho : Odd x.natAbs) (he : Even y.natAbs)
    {T : ℕ} (hT : IsLeast {t | 0 < t ∧ Returns 0 (x, y) t} T)
    {k : ℕ}
    (hp1 : (step^[k] (initial 0 (x, y))).first.position =
      ((step^[k] (initial 0 (x, y))).second.position.1 - (step^[k] (initial 0 (x, y))).second.direction.1,
       (step^[k] (initial 0 (x, y))).second.position.2 - (step^[k] (initial 0 (x, y))).second.direction.2))
    (hd1 : (step^[k] (initial 0 (x, y))).first.direction =
      (-(step^[k] (initial 0 (x, y))).second.direction.1,
       -(step^[k] (initial 0 (x, y))).second.direction.2)) :
    ∃ m : ℕ, T = 4 * (2 * m + 1) := by
  set s0 := initial 0 (x, y)
  set sk := step^[k] s0
  -- First, tau sk = sk.
  have htau : tau sk = sk := by
    cases hsk : sk with
    | mk B a1 a2 =>
      cases a1 with | mk p1 d1 =>
      cases a2 with | mk p2 d2 =>
      rw [hsk] at hp1 hd1
      dsimp only [tau] at hp1 hd1 ⊢
      have hp2 : p2 = (p1.1 - d1.1, p1.2 - d1.2) := by
        cases p1; cases d1; cases p2; cases d2
        simp only [Prod.mk.injEq] at hp1 hd1 ⊢
        omega
      have hd2 : d2 = (-d1.1, -d1.2) := by
        cases d1; cases d2
        simp only [Prod.mk.injEq] at hd1 ⊢
        omega
      rw [hp1, hd1, hp2, hd2]
      cases p1; cases d1; cases p2; cases d2
      simp
  -- Next, k must be odd (because x1(k) - x2(k) is odd while d2.1 = 0 for even k).
  have hpk := parityOk_iterate x y ho he k
  have hkodd : k % 2 = 1 := by
    by_contra hev
    have hke : k % 2 = 0 := by omega
    have hdx2 := (hpk.2.2.1 hke).2.1
    have hdx_diff := hpk.1
    have hp1x : sk.first.position.1 = sk.second.position.1 - sk.second.direction.1 :=
      congrArg Prod.fst hp1
    change (sk.first.position.1 - sk.second.position.1) % 2 = 1 at hdx_diff
    change sk.second.direction.1 = 0 at hdx2
    omega
  -- Therefore step^[2 * k] s0 = rotCfg x y s0.
  have h2k : step^[2 * k] s0 = rotCfg x y s0 := by
    calc
      step^[2 * k] s0 = step^[k] (step^[k] s0) := by rw [two_mul, iterate_add_apply]
      _ = step^[k] (tau (step^[k] s0)) := by rw [show step^[k] s0 = sk from rfl, htau]
      _ = tau s0 := iter_tau_iter x y ho he k
      _ = rotCfg x y s0 := tau_initial_eq_rot x y
  -- Get 4 | T and step^[T] s0 = s0.
  obtain ⟨h4T, hfix⟩ := four_dvd_and_fixed ho he hT.1.2
  have hTpos : 0 < T := hT.1.1
  -- Reduce 2*k modulo T.
  let r : ℕ := (2 * k) % T
  have hmod_step : ∀ n : ℕ, step^[n] s0 = step^[n % T] s0 := by
    intro n
    have aux : ∀ q : ℕ, step^[n % T + T * q] s0 = step^[n % T] s0 := by
      intro q
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, ← add_assoc, iterate_add_apply, hfix, ih]
    simpa [Nat.mod_add_div] using aux (n / T)
  have hr_eq : step^[r] s0 = rotCfg x y s0 := by
    rw [← hmod_step (2 * k), h2k]
  have hr_pos : 0 < r := by
    by_contra h0
    have hz : r = 0 := by omega
    rw [hz, iterate_zero, id_eq] at hr_eq
    have : (0 : ℤ) = -1 := by
      have := congrArg (fun c => c.first.direction.2) hr_eq
      simp [s0, initial, rotCfg, rotAnt] at this
    omega
  have hr_lt : r < T := Nat.mod_lt _ hTpos
  -- Then step^[2 * r] s0 = s0, so T ≤ 2 * r and in fact T = 2 * r.
  have h2r_fix : step^[2 * r] s0 = s0 := by
    calc
      step^[2 * r] s0 = step^[r] (step^[r] s0) := by rw [two_mul, iterate_add_apply]
      _ = step^[r] (rotCfg x y s0) := by rw [hr_eq]
      _ = rotCfg x y (step^[r] s0) := (step_comm_rot x y).iterate_left r s0
      _ = rotCfg x y (rotCfg x y s0) := by rw [hr_eq]
      _ = s0 := rotCfg_invol x y s0
  have h2r_ret : Returns 0 (x, y) (2 * r) := by
    unfold Returns
    change (step^[2 * r] s0).black = s0.black ∧ _
    rw [h2r_fix]
    exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  have hT_le : T ≤ 2 * r := hT.2 ⟨by omega, h2r_ret⟩
  have h2r_eq_T : 2 * r = T := by
    by_contra hne
    have hlt : T < 2 * r := by omega
    have hsub_pos : 0 < 2 * r - T := by omega
    have hsub_lt : 2 * r - T < T := by omega
    have hsub_fix : step^[2 * r - T] s0 = s0 := by
      have := hmod_step (2 * r)
      rw [h2r_fix] at this
      have hmod_val : (2 * r) % T = 2 * r - T := by
        rw [Nat.mod_eq_sub_mod hlt.le, Nat.mod_eq_of_lt hsub_lt]
      rw [hmod_val] at this
      exact this.symm
    have hsub_ret : Returns 0 (x, y) (2 * r - T) := by
      unfold Returns
      change (step^[2 * r - T] s0).black = s0.black ∧ _
      rw [hsub_fix]
      exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    exact absurd (hT.2 ⟨hsub_pos, hsub_ret⟩) (by omega)
  -- Since 4 | T, r = (2*k) % T ≡ 2*k ≡ 2 (mod 4), so T = 2*r ≡ 4 (mod 8).
  have hr_mod4 : r % 4 = 2 := by
    have h4eq : ((2 * k) % T) % 4 = (2 * k) % 4 := Nat.mod_mod_of_dvd (2 * k) h4T
    dsimp [r]
    rw [h4eq]
    omega
  refine ⟨r / 4, ?_⟩
  omega

/-- Finite strip x ≤ 54: strictly asymmetric oscillators (no tau-fixed midpoint). -/
def H1 : Prop :=
  ∀ x y : ℤ, 0 < x → x ≤ 54 → (49 ≤ x ∨ y < -44 ∨ 44 < y) →
    -15 ≤ x - y → x - y ≤ 75 → Odd x.natAbs → Even y.natAbs →
    ∀ T : ℕ, IsLeast {t | 0 < t ∧ Returns 0 (x, y) t} T →
      (∀ k : ℕ, k < T →
        ¬ ((step^[k] (initial 0 (x, y))).first.position =
            ((step^[k] (initial 0 (x, y))).second.position.1 - (step^[k] (initial 0 (x, y))).second.direction.1,
             (step^[k] (initial 0 (x, y))).second.position.2 - (step^[k] (initial 0 (x, y))).second.direction.2) ∧
           (step^[k] (initial 0 (x, y))).first.direction =
            (-(step^[k] (initial 0 (x, y))).second.direction.1,
             -(step^[k] (initial 0 (x, y))).second.direction.2))) →
      ∃ k : ℕ, T = 4 * (2 * k + 1)

/-- Large-x regime x ≥ 55: strictly asymmetric oscillators with 52*x + 7436 < T. -/
def H2 : Prop :=
  ∀ x y : ℤ, 55 ≤ x →
    -15 ≤ x - y → x - y ≤ 75 → Odd x.natAbs → Even y.natAbs →
    ∀ T : ℕ, IsLeast {t | 0 < t ∧ Returns 0 (x, y) t} T →
      52 * x + 7436 < (T : ℤ) →
      (∀ k : ℕ, k < T →
        ¬ ((step^[k] (initial 0 (x, y))).first.position =
            ((step^[k] (initial 0 (x, y))).second.position.1 - (step^[k] (initial 0 (x, y))).second.direction.1,
             (step^[k] (initial 0 (x, y))).second.position.2 - (step^[k] (initial 0 (x, y))).second.direction.2) ∧
           (step^[k] (initial 0 (x, y))).first.direction =
            (-(step^[k] (initial 0 (x, y))).second.direction.1,
             -(step^[k] (initial 0 (x, y))).second.direction.2))) →
      ∃ k : ℕ, T = 4 * (2 * k + 1)

theorem main : H1 → H2 → OMA.R_mo_404618_R2.H2 := by
  intro h1 h2 x y hx hreg hlo hhi ho he T hT hlb
  by_cases hmid : ∃ k : ℕ, k < T ∧
      (step^[k] (initial 0 (x, y))).first.position =
        ((step^[k] (initial 0 (x, y))).second.position.1 - (step^[k] (initial 0 (x, y))).second.direction.1,
         (step^[k] (initial 0 (x, y))).second.position.2 - (step^[k] (initial 0 (x, y))).second.direction.2) ∧
      (step^[k] (initial 0 (x, y))).first.direction =
        (-(step^[k] (initial 0 (x, y))).second.direction.1,
         -(step^[k] (initial 0 (x, y))).second.direction.2)
  · obtain ⟨k, _, hp1, hd1⟩ := hmid
    exact mod8_of_tauFixed ho he hT hp1 hd1
  · have hnomid : ∀ k : ℕ, k < T →
        ¬ ((step^[k] (initial 0 (x, y))).first.position =
            ((step^[k] (initial 0 (x, y))).second.position.1 - (step^[k] (initial 0 (x, y))).second.direction.1,
             (step^[k] (initial 0 (x, y))).second.position.2 - (step^[k] (initial 0 (x, y))).second.direction.2) ∧
           (step^[k] (initial 0 (x, y))).first.direction =
            (-(step^[k] (initial 0 (x, y))).second.direction.1,
             -(step^[k] (initial 0 (x, y))).second.direction.2)) := fun k hk h => hmid ⟨k, hk, h⟩
    by_cases hx54 : x ≤ 54
    · exact h1 x y hx hx54 hreg hlo hhi ho he T hT hnomid
    · have hx55 : 55 ≤ x := by omega
      exact h2 x y hx55 hlo hhi ho he T hT (hlb hx55) hnomid

end OMA.R_mo_404618_R2_H2_R1
