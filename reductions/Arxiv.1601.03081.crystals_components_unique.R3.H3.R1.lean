import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R3

/-! Vieta descent embeds all ordered decompositions except (5,7) in a grid of
pairs. Its products increase strictly along either axis, so different pairs of
equal product must have oppositely ordered indices. The bounded case has a
separate kernel certificate in workbench notes 1194586–1194591. The remaining
hypotheses concern only crossings above the finite cutoff. The row recurrence
is from Abrate, Barbero, Cerruti and Murru, arXiv:1601.03081, Section 3. -/
namespace OMA.R_Arxiv_1601_03081_crystals_components_unique_R3_H3_R1
open Arxiv.«1601.03081»

/-- Finite sparse uniqueness through the certified enumeration cutoff. -/
def H1 : Prop := ∀ n a b c e q : ℕ, n ≤ 10^18 →
  IsCrystalWithComponents n a b → a ≤ b → IsCrystalWithComponents n c e → c ≤ e →
  5 ≤ q → 2*q < a → (a+b)^2=q*((a+1)*(b+1)) → a=c

/-- A quartic row member cannot meet a shorter sparse row member in the tail. -/
def H2 : Prop :=
  let v := fun q j : ℕ =>
    let z := (fun z : ℕ × ℕ => (z.2, (q-2)*z.2+q-z.1))^[j] (1,2*q-1)
    z.1*z.2
  ∀ q j J : ℕ, 5≤q → 2≤j → j<J → 10^18<v q j → v q j ≠ v 4 J

/-- At two distinct hyperbolic quotients only reversed positive indices remain. -/
def H3 : Prop :=
  let v := fun q j : ℕ =>
    let z := (fun z : ℕ × ℕ => (z.2, (q-2)*z.2+q-z.1))^[j] (1,2*q-1)
    z.1*z.2
  ∀ q Q j J : ℕ, 5≤q → q<Q → 1≤J → J<j → 10^18<v q j → v q j ≠ v Q J

-- Classification is the merged proof in PR #50920, reproduced because proof files are not importable.
theorem classify : OMA.R_Arxiv_1601_03081_crystals_components_unique_R3.H1 := by
  intro n a b h hab
  obtain ⟨-, ha, -, -, q, hq⟩ := (Arxiv.«1601.03081».isCrystalWithComponents_iff_sum_sq_dvd ..).1 h
  rcases lt_trichotomy q 4 with _ | rfl | h5
  · interval_cases q <;> (have : b ≤ 12 := by nlinarith) <;> interval_cases b <;> interval_cases a <;> simp_all
  · obtain ⟨_ | j, rfl | rfl | rfl | rfl⟩ : ∃ k, b = a + 4 * k ∨ b = a + 4 * k + 1 ∨ b = a + 4 * k + 2 ∨ b = a + 4 * k + 3 := ⟨(b - a) / 4, by omega⟩
    all_goals first | exact .inr (.inr (.inl ⟨j, by nlinarith, by nlinarith⟩)) | ring_nf at hq; omega
  by_cases h : 2 * q < a
  · exact .inr (.inr (.inr ⟨q, h5, h, by linarith⟩))
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h5.le
  zify at *
  generalize hc : (d + 4 : ℤ) * (a + 1) - 2 * a - b = c
  have : (a + c) ^ 2 = (d + 4) * ((a + 1) * (c + 1)) := by linear_combination hq - (c - b) * hc
  have : 0 ≤ (a + 1) * (c + 1) := by nlinarith
  have : -1 ≤ c := by nlinarith
  have : c ≤ 6 := by nlinarith
  rcases le_or_gt a (d + 4) <;> interval_cases c <;> first | nlinarith | exact .inr (.inl ⟨d, by nlinarith, by nlinarith⟩)

private theorem descend (row : ℕ → ℕ → ℕ × ℕ) (rz : ∀ q, row q 0 = (1,2*q-1))
    (rs : ∀ q j, row q (j+1) = ((row q j).2,(q-2)*(row q j).2+q-(row q j).1)) {q a b : ℕ} (hq : 5 ≤ q) (ha : 0 < a) (hab : a ≤ b)
    (hao : Odd a) (hbo : Odd b) (heq : (a + b)^2 = q * ((a + 1) * (b + 1))) :
    ∃ j : ℕ, row q j = (a, b) := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    have heqZ : ((a : ℤ) + b)^2 = q * (((a : ℤ) + 1) * ((b : ℤ) + 1)) := by
      exact_mod_cast heq
    by_cases ha1 : a = 1
    · subst a
      have hfactor : ((b : ℤ) + 1) * ((b : ℤ) + 1 - 2 * q) = 0 := by
        linear_combination heqZ
      have hzero := (mul_eq_zero.mp hfactor).resolve_left (by omega)
      exact ⟨0, by rw [rz]; congr 1; omega⟩
    · let x : ℤ := ((q : ℤ) - 2) * a + q - b
      have hfactor : (x + 1) * ((b : ℤ) + 1) = ((a : ℤ) - 1)^2 := by
        dsimp [x]
        linear_combination -heqZ
      have hx_nonneg : 0 ≤ x := by
        by_contra! hx_neg
        have hleft := mul_nonpos_of_nonpos_of_nonneg (show x + 1 ≤ 0 by omega)
          (show (0 : ℤ) ≤ (b : ℤ) + 1 by omega)
        have hright : (0 : ℤ) < ((a : ℤ) - 1)^2 := pow_pos (by omega) _
        omega
      have hx_lt : x < (a : ℤ) := by
        by_contra! hx_ge
        have hleft := mul_le_mul (show (a : ℤ) + 1 ≤ x + 1 by omega)
          (show (a : ℤ) + 1 ≤ (b : ℤ) + 1 by omega)
          (show (0 : ℤ) ≤ (a : ℤ) + 1 by omega) (show 0 ≤ x + 1 by omega)
        nlinarith only [hleft, hfactor, (show (0 : ℤ) < a by omega)]
      have hx_odd : ∃ k : ℤ, x = 2 * k + 1 := by
        obtain ⟨u, hu⟩ := hao
        obtain ⟨v, hv⟩ := hbo
        have huZ : (a : ℤ) = 2 * (u : ℤ) + 1 := by exact_mod_cast hu
        have hvZ : (b : ℤ) = 2 * (v : ℤ) + 1 := by exact_mod_cast hv
        refine ⟨(q : ℤ) * ((u : ℤ) + 1) - a - v - 1, ?_⟩
        dsimp [x]
        rw [huZ, hvZ]
        ring
      obtain ⟨k, hk⟩ := hx_odd
      have hpre_eqZ : (x + a)^2 = q * ((x + 1) * ((a : ℤ) + 1)) := by
        dsimp [x]
        linear_combination heqZ
      have hcast : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx_nonneg
      rw [← hcast] at hpre_eqZ
      have hpre_eq : (x.toNat + a)^2 = q * ((x.toNat + 1) * (a + 1)) := by
        exact_mod_cast hpre_eqZ
      obtain ⟨j, hj⟩ := ih x.toNat (by omega) (by omega) (by omega)
        ⟨k.toNat, by omega⟩ hao hpre_eq
      refine ⟨j + 1, ?_⟩
      rw [rs, hj]
      simp only [Prod.mk.injEq, true_and]
      have hx_def : x = ((q - 2 : ℕ) : ℤ) * a + q - b := by
        rw [Nat.cast_sub (show 2 ≤ q by omega)]
        rfl
      have hmul : (((q - 2) * a : ℕ) : ℤ) = ((q - 2 : ℕ) : ℤ) * a := by push_cast; rfl
      omega

private theorem grid_spec (row : ℕ → ℕ → ℕ × ℕ) (rz : ∀ q, row q 0 = (1,2*q-1))
    (rs : ∀ q j, row q (j+1) = ((row q j).2,(q-2)*(row q j).2+q-(row q j).1)) :
    let v := fun q j => (row q j).1*(row q j).2
    (∀ {q Q}, 4≤q → q<Q → ∀ j, v q j < v Q j) ∧ (∀ {q}, 4≤q → StrictMono (v q)) ∧
    (∀ j : ℕ, row 4 j=(2*j^2+4*j+1,2*j^2+8*j+7)) ∧
    (∀ d : ℕ, row (d+4) 1=(2*d+7,2*d^2+12*d+17)) := by
  let value := fun q j => (row q j).1*(row q j).2
  let gaps (q j : ℕ) := (fun z : ℕ × ℕ => (z.1+z.2,(q-4)*(z.1+z.2)+q+z.2))^[j] (1,2*q-2)
  have gz (q : ℕ) : gaps q 0 = (1,2*q-2) := rfl
  have gs (q j : ℕ) : gaps q (j+1) = ((gaps q j).1+(gaps q j).2,
      (q-4)*((gaps q j).1+(gaps q j).2)+q+(gaps q j).2) := Function.iterate_succ_apply' ..

  have coordinates (q j : ℕ) (hq : 4 ≤ q) :
      row q j = ((gaps q j).1, (gaps q j).1+(gaps q j).2) := by
    induction j with
    | zero => simp [rz, gz]; omega
    | succ j ih =>
      have h : q-2 = q-4+2 := by omega
      rw [rs, ih]
      simp only [gs, h, Nat.add_mul, Nat.two_mul, Prod.mk.injEq, true_and]
      omega

  have positive (q j : ℕ) (hq : 4 ≤ q) : 0 < (gaps q j).1 ∧ 0 < (gaps q j).2 := by
    induction j with
    | zero => simp [gz]; omega
    | succ j ih => simp only [gs]; omega

  have compare {q Q : ℕ} (h : q < Q) (hq : 4 ≤ q) (j : ℕ) :
      (gaps q j).1 ≤ (gaps Q j).1 ∧ (gaps q j).2 < (gaps Q j).2 := by
    induction j with
    | zero => simp [gz]; omega
    | succ j ih =>
      rcases ih with ⟨h₁,h₂⟩
      have hs := Nat.add_le_add h₁ h₂.le
      have hm := Nat.mul_le_mul (Nat.sub_le_sub_right h.le 4) hs
      simp only [gs]; omega

  have value_strict_q {q Q : ℕ} (hq : 4 ≤ q) (h : q < Q) (j : ℕ) : value q j < value Q j := by
    rcases compare h hq j with ⟨ha,hb⟩
    have hp := (positive q j hq).1
    dsimp only [value]; rw [coordinates q j hq, coordinates Q j (by omega)]
    exact (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_of_le_of_lt ha hb) hp).trans_le (Nat.mul_le_mul_right _ ha)

  have value_strict_j {q : ℕ} (hq : 4 ≤ q) : StrictMono (value q) := by
    apply strictMono_nat_of_lt_succ
    intro j
    rcases positive q j hq with ⟨ha,hb⟩
    dsimp only [value]; rw [coordinates q j hq, coordinates q (j+1) hq]
    simp only [gs]
    calc
      _ < ((gaps q j).1+(gaps q j).2)*((gaps q j).1+(gaps q j).2) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

  have quartic_row (j : ℕ) : row 4 j = (2*j^2+4*j+1,2*j^2+8*j+7) := by
    induction j with
    | zero => exact rz 4
    | succ j ih =>
      rw [rs, ih]
      simp only [Prod.mk.injEq]; constructor <;> ring_nf
      omega

  have cubic_row (d : ℕ) : row (d+4) 1 = (2*d+7,2*d^2+12*d+17) := by
    rw [rs,rz]; simp only [Prod.mk.injEq]
    have h : 2*(d+4)-1 = 2*d+7 := by omega
    rw [h]; constructor; · rfl
    have h' : d+4-2=d+2 := by omega
    rw [h']; ring_nf; omega

  exact ⟨value_strict_q,value_strict_j,quartic_row,cubic_row⟩

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_1601_03081_crystals_components_unique_R3.H3 := by
  intro finite para hyper n a b c e q hab ord hce ord' hq hs he
  by_cases small : n ≤ 10^18
  · exact finite n a b c e q small hab ord hce ord' hq hs he
  let row := fun q j : ℕ => (fun z : ℕ × ℕ => (z.2,(q-2)*z.2+q-z.1))^[j] (1,2*q-1)
  let v := fun q j => (row q j).1*(row q j).2
  change ∀ q j J : ℕ, 5≤q → 2≤j → j<J → 10^18<v q j → v q j ≠ v 4 J at para
  change ∀ q Q j J : ℕ, 5≤q → q<Q → 1≤J → J<j → 10^18<v q j → v q j ≠ v Q J at hyper
  have rz (q : ℕ) : row q 0 = (1,2*q-1) := rfl
  have rs (q j : ℕ) : row q (j+1) = ((row q j).2,(q-2)*(row q j).2+q-(row q j).1) :=
    Function.iterate_succ_apply' ..
  obtain ⟨sq,sj,four,one⟩ := grid_spec row rz rs
  have locate {N A B Q : ℕ} (cr : IsCrystalWithComponents N A B) (ord : A≤B)
      (hq : 5≤Q) (hs : 2*Q<A) (eq : (A+B)^2=Q*((A+1)*(B+1))) :
      ∃ j, 2≤j ∧ row Q j=(A,B) := by
    obtain ⟨odd,ha,_,rfl,_⟩ := cr
    obtain ⟨oa,ob⟩ := Nat.odd_mul.mp odd
    obtain ⟨j,h⟩ := descend row rz rs hq (by omega) ord oa ob eq
    refine ⟨j,?_,h⟩
    by_contra! hj
    have hh := congrArg Prod.fst h
    interval_cases j <;> simp only [rs,rz] at hh <;> omega
  obtain ⟨j,hj,hrow⟩ := locate hab ord hq hs he
  have hv : v q j=n := by simpa [v,hrow] using hab.2.2.2.1.symm
  have hyper_pair {Q J : ℕ} (hQ : 5≤Q) (hJ : 1≤J) (hrow' : row Q J=(c,e)) : a=c := by
    have hv' : v Q J=n := by simpa [v,hrow'] using hce.2.2.2.1.symm
    have rev {s t u w : ℕ} (hh : 4 ≤ s) (ht : s < t) (eq : v s u=v t w) : w<u := by
      by_contra! le
      exact ((sq hh ht u).trans_le ((sj (by omega : 4≤t)).monotone le)).ne eq
    rcases lt_trichotomy q Q with h|rfl|h
    · exact (hyper q Q j J hq h hJ (rev (by omega) h (hv.trans hv'.symm)) (by omega) (hv.trans hv'.symm)).elim
    · have eq := (sj (by omega : 4≤q)).injective (hv.trans hv'.symm)
      subst J
      exact congrArg Prod.fst (hrow.symm.trans hrow')
    · exact (hyper Q q J j hQ h (by omega) (rev (by omega) h (hv'.trans hv.symm)) (by omega) (hv'.trans hv.symm)).elim
  have par_pair {J : ℕ} (hr : row 4 J=(c,e)) : a=c := by
    have hp : v 4 J=n := by simpa [v,hr] using hce.2.2.2.1.symm
    have lt : j<J := by
      by_contra! le
      exact ((sq (by decide : 4≤4) (by omega : 4<q) J).trans_le ((sj (by omega : 4≤q)).monotone le)).ne (hp.trans hv.symm)
    exact (para q j J hq hj lt (by omega) (hv.trans hp.symm)).elim
  rcases classify n c e hce ord' with ⟨rfl,rfl⟩|⟨d,rfl,rfl⟩|⟨J,rfl,rfl⟩|⟨Q,hQ,hS,hE⟩
  · have := hce.2.2.2.1; omega
  · cases d with
    | zero => exact par_pair (J:=1) (four 1)
    | succ d => exact hyper_pair (Q:=d+1+4) (J:=1) (by omega) (by decide) (one (d+1))
  · exact par_pair (four J)
  · obtain ⟨J,hJ,hr⟩ := locate hce ord' hQ hS hE
    exact hyper_pair hQ (by omega) hr

end OMA.R_Arxiv_1601_03081_crystals_components_unique_R3_H3_R1
