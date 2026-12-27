import OMAReductions.R_mo_404618_R3

-- PROVENANCE by Jay Trotter
-- Reduction mo-404618.R3.H1.R1 of step mo-404618.R3.H1
-- Adapts the single-ant 104-step highway tape certificate from @Aranduil's
-- reductions/mo-404618.R2.lean to eliminate the entire infinite complement of
-- the finite interaction window {(x, y) : x > 0 odd, y < 0, 4 ∣ y, x - y ≥ 11}
-- outside (x ≤ 47 ∧ -44 ≤ y ∧ x - y ≤ 81) ∨ (x - y ≤ 75), leaving four
-- completely finite sub-ranges H1..H4 (128, 100, 79, and 42 pairs; 349 total).

namespace OMA.R_mo_404618_R3_H1_R1

open OMA.S_mo_404618 Function

private lemma toggle_mem (S : Finset Cell) (x y : Cell) :
    y ∈ toggle S x ↔ if x = y then y ∉ S else y ∈ S := by
  by_cases h : x = y
  · subst y
    by_cases h' : x ∈ S <;> simp [toggle, h']
  · by_cases h' : x ∈ S <;> simp [toggle, h', h, Ne.symm h]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
private theorem escape_no_exchange (x y : ℤ) (hy : y < 0) (N : ℕ)
    (sep : ∀ i j u v : ℕ,
      i ≤ 54 + 2 * N → u ≤ 54 + 2 * N →
      j < 83 → (i ≤ 48 ∧ i ≤ j + 3 ∧ j ≤ i + 41 ∨ 49 ≤ i ∧ 66 ≤ j ∧ j ≤ 76) →
      v < 83 → (u ≤ 48 ∧ u ≤ v + 3 ∧ v ≤ u + 41 ∨ 49 ≤ u ∧ 66 ≤ v ∧ v ≤ 76) →
      x = (u : ℤ) - i → x - y ≠ (v : ℤ) - j)
    (t : ℕ) (ht : t < 10296 + 104 * N) :
    step^[t] (initial (0, 0) (x, y)) ≠ initial (0, y) (x, 0) := by
  let p : Cell := (0, 0)
  let q : Cell := (x, y)
  let good := fun (i j : ℕ) => j < 83 ∧ (i ≤ 48 ∧ i ≤ j + 3 ∧ j ≤ i + 41 ∨ 49 ≤ i ∧ 66 ≤ j ∧ j ≤ 76)
  let turn := fun (B i j d : ℕ) =>
    (d + (if B.testBit (83 * i + j) then 3 else 1)) % 4
  let nextI := fun (i e : ℕ) => if e = 1 then i - 1 else if e = 3 then i + 1 else i
  let nextJ := fun (j e : ℕ) => if e = 1 ∨ e = 2 then j - 1 else j + 1
  let safe := fun (i j e : ℕ) => (e ≠ 1 ∨ 0 < i) ∧ ((e ≠ 1 ∧ e ≠ 2) ∨ 0 < j)
  let change := fun (B i j : ℕ) => B ^^^ (1 <<< (83 * i + j))
  let cap := fun (w : ℕ) => if w = 0 then 52 else 5
  let run := fun (w n : ℕ) (f : ℕ → ℕ → ℕ → ℕ → Bool) =>
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool) f
      (fun _ g B i j d =>
        let e := turn B i j d
        decide (i ≤ cap w) && decide (good (w + i) j) && decide (safe i j e) &&
          g (change B i j) (nextI i e) (nextJ j e) e) n
  let tape := 0x330000000000000000000728000000000000000000afc00000000000000000197c0000000000000000
  let ready := fun (cut B i j d : ℕ) =>
    decide (B >>> (83 * cut) = tape) && decide (i = cut + 2) && decide (j = 72) && decide (d = 0)

  let cell := fun (z : Cell) (i j : ℕ) =>
    ((z.1 + 29 - i, z.2 - 19 - i + j) : Cell)
  let face := fun (d : ℕ) => if d = 0 then ((0, 1) : Cell) else if d = 1 then (1, 0)
    else if d = 2 then (0, -1) else (-1, 0)
  let agree := fun (s : Configuration) (B w : ℕ) =>
    ∀ i j : ℕ, w + i ≤ 54 + 2 * N → good (w + i) j →
      (cell p (w + i) j ∈ s.black ↔ B.testBit (83 * i + j) = true) ∧
      (cell q (w + i) j ∈ s.black ↔ B.testBit (83 * i + j) = true)
  let matchAt := fun (s : Configuration) (w B i j d : ℕ) =>
    agree s B w ∧ s.first = ⟨cell p (w + i) j, face d⟩ ∧
    s.second = ⟨cell q (w + i) j, face d⟩ ∧ d < 4
  have apart (i j u v : ℕ) (hli : i ≤ 54 + 2 * N) (hlv : u ≤ 54 + 2 * N) (hi : good i j) (hu : good u v) :
      cell p i j ≠ cell q u v := by
    intro h
    simp only [cell, p, q, Prod.mk.injEq] at h
    exact sep i j u v hli hlv hi.1 hi.2 hu.1 hu.2 (by omega) (by omega)
  have inj (z : Cell) (w i j u v : ℕ) (hi : good (w + i) j) (hu : good (w + u) v) :
      cell z (w + i) j = cell z (w + u) v ↔ 83 * i + j = 83 * u + v := by
    simp only [cell, Prod.mk.injEq]
    have := hi.1
    have := hu.1
    omega
  have changeBit (B i j u v : ℕ) :
      (change B i j).testBit (83 * u + v) = true ↔
      if 83 * i + j = 83 * u + v then ¬ B.testBit (83 * u + v) = true else B.testBit (83 * u + v) = true := by
    simp only [change, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    split <;> rename_i hh <;> simp [hh]
  have update (s : Configuration) (w B i j d : ℕ)
      (hs : matchAt s w B i j d) (hi : w + i ≤ 54 + 2 * N) (hg : good (w + i) j) :
      agree (step s) (change B i j) w := by
    intro u v hv hu
    have ha := apart _ _ _ _ hi hv hg hu
    have hb := (apart _ _ _ _ hv hi hu hg).symm
    obtain ⟨hp, hq⟩ := hs.1 u v hv hu
    simp only [step, hs.2.1, hs.2.2.1, toggle_mem, if_neg ha, if_neg hb,
      inj _ w i j u v hg hu, hp, hq, changeBit]
    exact ⟨trivial, trivial⟩

  have move (s : Configuration) (w B i j d : ℕ) (z : Cell)
      (hs : cell z (w + i) j ∈ s.black ↔ B.testBit (83 * i + j) = true)
      (hd : d < 4) (he : safe i j (turn B i j d)) :
      moveAnt s.black ⟨cell z (w + i) j, face d⟩ =
        ⟨cell z (w + nextI i (turn B i j d)) (nextJ j (turn B i j d)), face (turn B i j d)⟩ := by
    have aux (e : ℕ) (h : e < 4) (he : safe i j e) :
        cell z (w + i) j + face e = cell z (w + nextI i e) (nextJ j e) := by
      interval_cases e <;> norm_num [cell, face, safe, nextI, nextJ] at he ⊢ <;>
        omega
    let e := turn B i j d
    have hdir : (if cell z (w + i) j ∈ s.black then (- (face d).2, (face d).1)
        else ((face d).2, - (face d).1)) = face e := by
      simp only [hs]
      unfold e turn
      interval_cases d <;> split <;> norm_num [face]
    have haux := aux e (Nat.mod_lt _ (by decide)) he
    let v := if cell z (w + i) j ∈ s.black then (- (face d).2, (face d).1)
        else ((face d).2, - (face d).1)
    change (⟨cell z (w + i) j + v, v⟩ : Ant) = _
    have hv : v = face e := hdir
    rw [hv, haux]

  have advance (s : Configuration) (w B i j d : ℕ)
      (hs : matchAt s w B i j d) (hi : w + i ≤ 54 + 2 * N) (hg : good (w + i) j) (he : safe i j (turn B i j d)) :
      matchAt (step s) w (change B i j) (nextI i (turn B i j d))
        (nextJ j (turn B i j d)) (turn B i j d) := by
    obtain ⟨hp, hq⟩ := hs.1 i j hi hg
    refine ⟨update _ _ _ _ _ _ hs hi hg, ?_, ?_, Nat.mod_lt _ (by decide)⟩
    · change moveAnt s.black s.first = _
      rw [hs.2.1]
      exact move _ _ _ _ _ _ _ hp hs.2.2.2 he
    · change moveAnt s.black s.second = _
      rw [hs.2.2.1]
      exact move _ _ _ _ _ _ _ hq hs.2.2.2 he

  have cut (s : Configuration) (w B i j d m : ℕ) (hm : m ≤ i)
      (hs : matchAt s w B i j d) :
      matchAt s (w + m) (B >>> (83 * m)) (i - m) j d := by
    refine ⟨?_, ?_, ?_, hs.2.2.2⟩
    · intro u v hv hu
      rw [add_assoc] at hu
      rw [Nat.testBit_shiftRight, add_assoc,
        show 83 * m + (83 * u + v) = 83 * (m + u) + v by omega]
      exact hs.1 _ _ (by omega) hu
    · rw [show w + m + (i - m) = w + i by omega]
      exact hs.2.1
    · rw [show w + m + (i - m) = w + i by omega]
      exact hs.2.2.1

  let ydiff := fun s : Configuration => s.second.position.2 - s.first.position.2
  have check (n w m B i j d : ℕ) (s : Configuration) (hs : matchAt s w B i j d)
      (hw : w + cap w ≤ 54 + 2 * N) (h : run w n (ready m) B i j d = true) :
      matchAt (step^[n] s) (w + m) tape 2 72 0 ∧
        ∀ k < n, ydiff (step^[k] s) = y := by
    induction n generalizing s B i j d with
    | zero =>
      change ready m B i j d = true at h
      simp only [ready, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hB, hi⟩, hj⟩, hd⟩ := h
      have hh := cut s w B i j d m (by omega) hs
      rw [hB, show i - m = 2 by omega, hj, hd] at hh
      exact ⟨hh, by simp⟩
    | succ n ih =>
      change (decide (i ≤ cap w) && decide (good (w + i) j) && decide (safe i j (turn B i j d)) &&
        run w n (ready m) (change B i j) (nextI i (turn B i j d))
          (nextJ j (turn B i j d)) (turn B i j d)) = true at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [iterate_succ_apply]
      have hcap := h.1.1.1
      have hh := ih _ _ _ _ _ (advance _ _ _ _ _ _ hs (by omega) h.1.1.2 h.1.2) h.2
      refine ⟨hh.1, ?_⟩
      intro k hk
      cases k with
      | zero =>
        simp only [iterate_zero_apply, ydiff, hs.2.1, hs.2.2.1, cell, p, q]
        omega
      | succ k =>
        rw [iterate_succ_apply]
        exact hh.2 _ (by omega)

  have start : matchAt (initial p q) 0 0 29 48 0 := by
    refine ⟨?_, ?_, ?_, by decide⟩
    · intro i j _ _
      simp [initial]
    · change (⟨p, (0, 1)⟩ : Ant) = ⟨cell p (0 + 29) 48, face 0⟩
      have hh : cell p (0 + 29) 48 = p := by ext <;> simp [cell]; omega
      rw [hh]; rfl
    · change (⟨q, (0, 1)⟩ : Ant) = ⟨cell q (0 + 29) 48, face 0⟩
      have hh : cell q (0 + 29) 48 = q := by ext <;> simp [cell]; omega
      rw [hh]; rfl

  have initial_certificate : run 0 10296 (ready 49) 0 29 48 0 = true := by decide +kernel
  have block (w : ℕ) (hw : 49 ≤ w) :
      run w 104 (ready 2) tape 2 72 0 = true := by
    have hrun (n : ℕ) : run w n (ready 2) = run 49 n (ready 2) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        funext B i j d
        have hgood : good (w + i) j ↔ good (49 + i) j := by simp only [good]; omega
        have hdec : decide (good (w + i) j) = decide (good (49 + i) j) := by simp [hgood]
        have hcap : cap w = cap 49 := by simp [cap, show w ≠ 0 by omega]
        change (decide (i ≤ cap w) && decide (good (w + i) j) && _ && run w n (ready 2) _ _ _ _) =
          (decide (i ≤ cap 49) && decide (good (49 + i) j) && _ && run 49 n (ready 2) _ _ _ _)
        rw [ih, hdec, hcap]
    rw [hrun]
    decide +kernel

  have travels (n : ℕ) (hn : n ≤ N) :
      matchAt (step^[10296 + 104 * n] (initial p q)) (49 + 2 * n) tape 2 72 0 ∧
      ∀ k < 10296 + 104 * n, ydiff (step^[k] (initial p q)) = y := by
    induction n with
    | zero =>
      simpa only [cap, if_true, zero_add, mul_zero, add_zero] using
        check 10296 0 49 0 29 48 0 _ start (by simp [cap]; omega) initial_certificate
    | succ n ih =>
      have hw : cap (49 + 2 * n) = 5 := by simp [cap]
      have h := ih (by omega)
      have hh := check 104 (49 + 2 * n) 2 _ _ _ _ _ h.1 (by omega) (block _ (by omega))
      constructor
      · rw [show 10296 + 104 * (n + 1) = 104 + (10296 + 104 * n) by omega, iterate_add_apply,
          show 49 + 2 * (n + 1) = 49 + 2 * n + 2 by omega]
        exact hh.1
      · intro k hlt
        by_cases he : k < 10296 + 104 * n
        · exact h.2 k he
        · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (le_of_not_gt he)
          rw [hr, add_comm (10296 + 104 * n) r, iterate_add_apply]
          exact hh.2 r (by omega)

  intro h
  have hdiff := (travels N (le_refl N)).2 t ht
  change ydiff (step^[t] (initial (0, 0) (x, y))) = y at hdiff
  rw [h] at hdiff
  simp only [ydiff, initial] at hdiff
  omega

/-- Finite band 1: `0 < x ≤ 15` and `x - y ≤ 75` (128 pairs). -/
def H1 : Prop :=
  ∀ x y : ℤ, 0 < x → x ≤ 15 → Odd x.natAbs → y < 0 → y % 4 = 0 →
    11 ≤ x.natAbs + y.natAbs → x - y ≤ 75 →
    ∀ n : ℕ, 0 < n → step^[4 * n] (initial (0, 0) (x, y)) ≠ initial (0, y) (x, 0)

/-- Finite band 2: `17 ≤ x ≤ 31` and `x - y ≤ 75` (100 pairs). -/
def H2 : Prop :=
  ∀ x y : ℤ, 17 ≤ x → x ≤ 31 → Odd x.natAbs → y < 0 → y % 4 = 0 →
    11 ≤ x.natAbs + y.natAbs → x - y ≤ 75 →
    ∀ n : ℕ, 0 < n → step^[4 * n] (initial (0, 0) (x, y)) ≠ initial (0, y) (x, 0)

/-- Finite band 3: `33 ≤ x ≤ 47`, `-44 ≤ y`, and `x - y ≤ 81` (79 pairs). -/
def H3 : Prop :=
  ∀ x y : ℤ, 33 ≤ x → x ≤ 47 → Odd x.natAbs → -44 ≤ y → y < 0 → y % 4 = 0 →
    11 ≤ x.natAbs + y.natAbs → x - y ≤ 81 →
    ∀ n : ℕ, 0 < n → step^[4 * n] (initial (0, 0) (x, y)) ≠ initial (0, y) (x, 0)

/-- Finite band 4: `49 ≤ x` and `x - y ≤ 75` (42 pairs). -/
def H4 : Prop :=
  ∀ x y : ℤ, 49 ≤ x → Odd x.natAbs → y < 0 → y % 4 = 0 →
    11 ≤ x.natAbs + y.natAbs → x - y ≤ 75 →
    ∀ n : ℕ, 0 < n → step^[4 * n] (initial (0, 0) (x, y)) ≠ initial (0, y) (x, 0)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_404618_R3.H1 := by
  intro h1 h2 h3 h4 x y hx ho hy hym hfar n hn
  obtain ⟨ox, hox⟩ := ho
  by_cases hreg : (x ≤ 47 ∧ -44 ≤ y ∧ x - y ≤ 81) ∨ (x - y ≤ 75)
  ·
    by_cases h15 : x ≤ 15
    · exact h1 x y hx h15 ⟨ox, hox⟩ hy hym hfar (by omega) n hn
    · by_cases h31 : x ≤ 31
      · exact h2 x y (by omega) h31 ⟨ox, hox⟩ hy hym hfar (by omega) n hn
      · by_cases h47 : x ≤ 47
        · exact h3 x y (by omega) h47 ⟨ox, hox⟩ (by omega) hy hym hfar (by omega) n hn
        · exact h4 x y (by omega) ⟨ox, hox⟩ hy hym hfar (by omega) n hn
  · refine escape_no_exchange x y hy (4 * n) ?_ (4 * n) (by omega)
    intro i j u v _ _ hj hi hv hu h₀ h₃
    omega

end OMA.R_mo_404618_R3_H1_R1
