import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
import Mathlib.Tactic

/- Binary long-division shared-orbit parity certificates for column 22.
   Uses 2^22-bit folded block division along shared <2>-orbits and
   compact data-driven arc verification for all rows. -/
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.lean

namespace A249609OrbitCert

open OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1

private def wt (n : ℕ) : ℕ := (Nat.digits 2 n).count 1

private lemma half (n : ℕ) : wt n = wt (n / 2) + n % 2 := by
  have h := count_ones_append (n / 2) 1 (n % 2) (by simpa using Nat.mod_lt n (by decide : 0 < 2))
  rw [pow_one, Nat.div_add_mod'] at h
  change wt n = wt (n / 2) + wt (n % 2) at h
  rw [h]
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with e | e <;> rw [e] <;> rfl

private lemma xorParity (a b : ℕ) : wt (a ^^^ b) % 2 = (wt a + wt b) % 2 := by
  induction h : a + b using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases hn : n = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst_vars; rfl
    have hh := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
    have ha := half a
    have hb := half b
    have hab := half (a ^^^ b)
    rw [Nat.xor_div_two] at hab
    have hm := Nat.xor_mod_two_eq (m := a) (n := b)
    omega

private def state (d n : ℕ) : ℕ × ℕ := (n % d, wt (n / d) % 2)
private def run (d a w : ℕ) : ℕ × ℕ := state d (a * 2 ^ w)

private theorem appendState {d n r p w c : ℕ} (hd : 0 < d) (hc : c < 2 ^ w)
    (hs : state d n = (r, p)) :
    state d (n * 2 ^ w + c) = ((r * 2 ^ w + c) % d, (p + wt ((r * 2 ^ w + c) / d)) % 2) := by
  have hr : n % d = r := congrArg Prod.fst hs
  have hp : wt (n / d) % 2 = p := congrArg Prod.snd hs
  subst r p
  have he : n * 2 ^ w + c = (n % d * 2 ^ w + c) + (n / d * 2 ^ w) * d := by
    calc
      _ = (n % d + d * (n / d)) * 2 ^ w + c := by rw [Nat.mod_add_div]
      _ = _ := by ring
  have hv : (n % d * 2 ^ w + c) / d < 2 ^ w := by
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    have h := Nat.mul_le_mul_right (2 ^ w) (Nat.succ_le_of_lt (Nat.mod_lt n hd))
    rw [Nat.succ_mul] at h
    nlinarith only [h, hc]
  unfold state
  rw [he, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hd, Nat.add_comm _ (n / d * 2 ^ w)]
  have h := count_ones_append (n / d) w _ hv
  change wt _ = wt _ + wt _ at h
  rw [h, Nat.mod_add_mod]

private theorem chain {d a w b p u c q : ℕ} (hd : 0 < d)
    (h : run d a w = (b, p)) (k : run d b u = (c, q)) :
    run d a (w + u) = (c, (p + q) % 2) := by
  have hr : (b * 2 ^ u) % d = c := congrArg Prod.fst k
  have hp : wt ((b * 2 ^ u) / d) % 2 = q := congrArg Prod.snd k
  have hh := appendState (w := u) (c := 0) hd (by positivity) h
  simpa only [run, pow_add, ← Nat.mul_assoc, Nat.add_zero, hr, ← hp, Nat.add_mod_mod] using hh

private theorem interval {d a l pc u b p v c q e k out : ℕ} (hd : 0 < d)
    (cycle : run d a l = (a, pc)) (start : run d a u = (b, p)) (stop : run d a v = (c, q))
    (he : u + e = k * l + v) (ho : (k * pc + q + p) % 2 = out) :
    run d b e = (c, out) := by
  have rep (j : ℕ) : run d a (j * l + v) = (c, (j * pc + q) % 2) := by
    induction j with
    | zero =>
      have hq : wt ((a * 2 ^ v) / d) % 2 = q := congrArg Prod.snd stop
      simpa [← hq] using stop
    | succ j ih =>
      rw [Nat.succ_mul, show j * l + l + v = l + (j * l + v) by omega]
      rw [chain hd cycle ih, Nat.succ_mul]
      congr 1
      omega
  obtain ⟨⟨x, y⟩, hxy⟩ := Exists.intro (run d b e) rfl
  have hj := chain hd start hxy
  rw [he, rep] at hj
  have hx := congrArg Prod.fst hj
  have hy := congrArg Prod.snd hj
  have hym : wt ((b * 2 ^ e) / d) % 2 = y := congrArg Prod.snd hxy
  dsimp only at hx hy
  rw [hxy, ← hx]
  congr 1
  omega

private theorem scaleRun {d a w r p : ℕ} (g : ℕ) (hg : 0 < g)
    (h : run d a w = (r, p)) : run (g * d) (g * a) w = (g * r, p) := by
  simpa only [run, state, Nat.mul_assoc, Nat.mul_mod_mul_left, Nat.mul_div_mul_left _ _ hg]
    using congrArg (fun s : ℕ × ℕ => (g * s.1, s.2)) h

private theorem zeroRun (d w : ℕ) : run d 0 w = (0, 0) := by
  simp [run, state, wt]

private def folded : ℕ → ℕ → ℕ
  | 0, n => wt n % 2
  | j + 1, n =>
    let k := 1 <<< j
    folded j ((n >>> k) ^^^ (n &&& ((1 <<< k) - 1)))

private theorem folded_spec (j n : ℕ) : folded j n = wt n % 2 := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    simp only [folded, ih, Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow,
      Nat.and_two_pow_sub_one_eq_mod, xorParity]
    have h := count_ones_append (n / 2 ^ (2 ^ j)) (2 ^ j) (n % 2 ^ (2 ^ j)) (Nat.mod_lt _ (by positivity))
    rw [Nat.div_add_mod'] at h
    exact congrArg (· % 2) h.symm

private def blocks22 (d q m : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, x => (a, folded 22 x)
  | j + 1, a, x =>
    let v := a * m
    blocks22 d q m j (v % d) (x ^^^ (a * q + v / d))

private theorem blocks22_spec (d w : ℕ) (hd : 0 < d) (j a x : ℕ) (ha : a < d) :
    blocks22 d (2 ^ w / d) (2 ^ w % d) j a x =
      ((a * 2 ^ (j * w)) % d, (wt x + wt ((a * 2 ^ (j * w)) / d)) % 2) := by
  induction j generalizing a x with
  | zero => simp [blocks22, folded_spec, ha, Nat.mod_eq_of_lt, Nat.div_eq_of_lt, wt]
  | succ j ih =>
    let v := a * (2 ^ w % d)
    have hv : a * 2 ^ w = v + a * (2 ^ w / d) * d := by
      dsimp [v]
      conv_lhs => rw [← Nat.mod_add_div (2 ^ w) d]
      ring
    have hr : (a * 2 ^ w) % d = v % d := by rw [hv, Nat.add_mul_mod_self_right]
    have hq : (a * 2 ^ w) / d = a * (2 ^ w / d) + v / d := by
      rw [hv, Nat.add_mul_div_right _ _ hd, Nat.add_comm]
    have h1 : run d a w = (v % d, wt (a * (2 ^ w / d) + v / d) % 2) := by
      simp only [run, state, hr, hq]
    have hj := chain (c := (v % d * 2 ^ (j * w)) % d) (q := wt ((v % d * 2 ^ (j * w)) / d) % 2) hd h1 rfl
    rw [show w + j * w = (j + 1) * w by rw [Nat.succ_mul, Nat.add_comm]] at hj
    have he1 := congrArg Prod.fst hj
    have he2 := congrArg Prod.snd hj
    change (a * 2 ^ ((j + 1) * w)) % d = _ at he1
    change wt ((a * 2 ^ ((j + 1) * w)) / d) % 2 = _ at he2
    simp only [blocks22, ih _ _ (Nat.mod_lt _ hd)]
    rw [he1]
    congr 1
    have hxor := xorParity x (a * (2 ^ w / d) + v / d)
    change (wt (x ^^^ (a * (2 ^ w / d) + v / d)) + wt ((v % d * 2 ^ (j * w)) / d)) % 2 = _
    omega

private def checkSegQM (d q m a e : ℕ) : ℕ × ℕ :=
  if e < 4194304 then
    let n := a <<< e
    (n % d, folded 22 (n / d))
  else
    let s := blocks22 d q m (e / 4194304) a 0
    let n := s.1 <<< (e % 4194304)
    (n % d, (s.2 + folded 22 (n / d)) % 2)

private theorem segmentQM {d a e r p : ℕ} (hd : 0 < d) (ha : a < d)
    (h : checkSegQM d (2 ^ 4194304 / d) (2 ^ 4194304 % d) a e = (r, p)) : run d a e = (r, p) := by
  rw [← h]
  unfold checkSegQM
  by_cases hlt : e < 4194304
  · rw [if_pos hlt]
    simp only [run, state, Nat.shiftLeft_eq, folded_spec]
  · rw [if_neg hlt]
    simp only [Nat.shiftLeft_eq, blocks22_spec d 4194304 hd _ _ _ ha,
      folded_spec, show wt 0 = 0 by rfl, Nat.zero_add]
    conv_lhs => rw [← Nat.div_add_mod' e 4194304]
    simpa only [Nat.add_mod_mod] using
      (chain (d := d) (a := a) (w := e / 4194304 * 4194304) (u := e % 4194304) hd rfl rfl)

private abbrev Point := ℕ × ℕ × ℕ

private abbrev edge (d : ℕ) (s t : Point) : Prop :=
  s.1 ≤ t.1 ∧ s.2.1 < d ∧ t.2.2 < 2 ∧
    checkSegQM d (2 ^ 4194304 / d) (2 ^ 4194304 % d) s.2.1 (t.1 - s.1) = (t.2.1, (s.2.2 + t.2.2) % 2)

private inductive Path (d : ℕ) : Point → List Point → Prop where
  | nil (s) : Path d s []
  | cons {s t ts} : edge d s t → Path d t ts → Path d s (t :: ts)

private def checkPathQM (d q m : ℕ) : Point → List Point → Bool
  | _, [] => true
  | s, t :: ts =>
    decide (s.1 ≤ t.1) && decide (s.2.1 < d) && decide (t.2.2 < 2) &&
    (checkSegQM d q m s.2.1 (t.1 - s.1) == (t.2.1, (s.2.2 + t.2.2) % 2)) &&
    checkPathQM d q m t ts

private theorem checkPathQM_sound {d : ℕ} : ∀ {s : Point} {ts : List Point},
    checkPathQM d (2 ^ 4194304 / d) (2 ^ 4194304 % d) s ts = true → Path d s ts
  | s, [], _ => Path.nil s
  | s, t :: ts, h => by
    simp only [checkPathQM, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact Path.cons ⟨h1, h2, h3, h4⟩ (checkPathQM_sound h5)

private theorem locate {d a : ℕ} (hd : 0 < d) {s : Point} {ts : List Point} (h : Path d s ts)
    (hs : run d a s.1 = s.2) (z : Point) (hz : z ∈ s :: ts) : run d a z.1 = z.2 := by
  induction h with
  | nil s =>
    obtain rfl := List.mem_singleton.mp hz
    exact hs
  | @cons s t ts hh _ ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hs
    rcases hh with ⟨hle, hlt, hpar, he⟩
    apply ih _ hz
    obtain ⟨u, b, p⟩ := s
    obtain ⟨v, c, q⟩ := t
    dsimp only at hs hle hlt hpar he ⊢
    have hj := chain hd hs (segmentQM hd hlt he)
    rw [Nat.add_sub_of_le hle] at hj
    rw [hj]
    congr 1
    omega

private def pick (a : ℕ) (xs : List Point) (i : ℕ) : Point :=
  ((0, a, 0) :: xs).getD i (0, a, 0)

private theorem pick_mem (a : ℕ) (xs : List Point) (i : ℕ) :
    pick a xs i ∈ (0, a, 0) :: xs := by
  unfold pick
  by_cases hi : i < ((0, a, 0) :: xs : List Point).length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : ((0, a, 0) :: xs : List Point).length ≤ i)]

private theorem arc {d a : ℕ} {xs : List Point} (h : Path d (0, a, 0) xs) (i j k e p : ℕ)
    (hd : 0 < d) (ha : a < d) (endOk : (pick a xs xs.length).2.1 = a)
    (width : (pick a xs i).1 + e = k * (pick a xs xs.length).1 + (pick a xs j).1)
    (par : (k * (pick a xs xs.length).2.2 + (pick a xs j).2.2 + (pick a xs i).2.2) % 2 = p) :
    run d (pick a xs i).2.1 e = ((pick a xs j).2.1, p) := by
  have initial : run d a 0 = (a, 0) := by simp [run, state, Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt ha, wt]
  have atIndex (v : ℕ) := locate hd h initial _ (pick_mem a xs v)
  have cyc := atIndex xs.length
  rw [show (pick a xs xs.length).2 = (a, (pick a xs xs.length).2.2) from
    congrArg (fun n => (n, (pick a xs xs.length).2.2)) endOk] at cyc
  exact interval hd cyc (atIndex i) (atIndex j) width par

private def word (w : ℕ) (xs : List (Bool × ℕ)) : ℕ :=
  xs.foldr (fun s n => (n * 2 ^ w + (if s.1 then 2 ^ w - 1 else 0)) * 2 ^ 90 + s.2) 0

private theorem readWord {d w c r p z v s t : ℕ} {xs : List (Bool × ℕ)} {b : Bool}
    (hd : 0 < d) (hc : c < 2 ^ 90) (prev : state d (word w xs) = (r, p))
    (bits : run d (r + b.toNat) w = (z, v)) (hz : b.toNat ≤ z)
    (last : state d ((z - b.toNat) * 2 ^ 90 + c) = (s, t)) :
    state d (word w ((b, c) :: xs)) = (s, (p + v + t) % 2) := by
  let B := 2 ^ w
  let pad := if b then B - 1 else 0
  have hB : 0 < B := Nat.two_pow_pos _
  have hpad : pad < 2 ^ w := by cases b <;> simp [pad, B]
  have he : r * B + pad = (r + b.toNat) * B - b.toNat := by
    cases b <;> simp [pad, Nat.add_mul]
    omega
  let N := (r + b.toNat) * B
  have hr : N % d = z := congrArg Prod.fst bits
  have hp : wt (N / d) % 2 = v := congrArg Prod.snd bits
  have hh : N - b.toNat = (z - b.toNat) + (N / d) * d := by
    have h := Nat.div_add_mod' N d
    rw [hr] at h
    omega
  have hlt : z - b.toNat < d := by have := Nat.mod_lt N hd; omega
  have h1 := appendState hd hpad prev
  change state d (word w xs * B + pad) = ((r * B + pad) % d, (p + wt ((r * B + pad) / d)) % 2) at h1
  rw [he, hh, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_right _ _ hd,
    Nat.div_eq_of_lt hlt, Nat.zero_add] at h1
  have h2 := appendState hd hc h1
  have hs : ((z - b.toNat) * 2 ^ 90 + c) % d = s := congrArg Prod.fst last
  have ht : wt (((z - b.toNat) * 2 ^ 90 + c) / d) % 2 = t := congrArg Prod.snd last
  change state d ((word w xs * B + pad) * 2 ^ 90 + c) = _
  rw [h2, hs]
  congr 1
  omega

private abbrev Orbit := ℕ × ℕ × List Point

private def OrbitValid (o : Orbit) : Prop :=
  0 < o.1 ∧ o.2.1 < o.1 ∧ Path o.1 (0, o.2.1, 0) o.2.2 ∧
    (pick o.2.1 o.2.2 o.2.2.length).2.1 = o.2.1

private def checkOrbit (o : Orbit) : Bool :=
  let base := (1 : ℕ) <<< 4194304
  decide (0 < o.1) && decide (o.2.1 < o.1) &&
    ((pick o.2.1 o.2.2 o.2.2.length).2.1 == o.2.1) &&
    checkPathQM o.1 (base / o.1) (base % o.1) (0, o.2.1, 0) o.2.2

private theorem checkOrbit_sound {o : Orbit} (h : checkOrbit o = true) : OrbitValid o := by
  unfold checkOrbit at h
  dsimp only at h
  rw [Nat.shiftLeft_eq, Nat.one_mul] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  exact ⟨h1, h2, checkPathQM_sound h4, h3⟩

private abbrev StepRef := ℕ × ℕ × ℕ

private def checkArc (orbs : List Orbit) (d w a : ℕ) (ref : StepRef) : Option (ℕ × ℕ) :=
  if a = 0 then some (0, 0)
  else
    let (oid, i, j) := ref
    if oid < orbs.length then
      let o := orbs.getD oid (0, 0, [])
      let d' := o.1
      let a0 := o.2.1
      let pts := o.2.2
      let g := d / d'
      let pi := pick a0 pts i
      let pj := pick a0 pts j
      let pend := pick a0 pts pts.length
      if 0 < pend.1 then
        let k := (pi.1 + w) / pend.1
        if decide (0 < g) && (g * d' == d) && (g * pi.2.1 == a) &&
           (pi.1 + w == k * pend.1 + pj.1) then
          some (g * pj.2.1, (k * pend.2.2 + pj.2.2 + pi.2.2) % 2)
        else none
      else none
    else none

private theorem checkArc_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o)
    {d w a z v : ℕ} {ref : StepRef} (h : checkArc orbs d w a ref = some (z, v)) :
    run d a w = (z, v) := by
  unfold checkArc at h
  by_cases ha0 : a = 0
  · subst ha0
    rw [if_pos rfl] at h
    injection h with hEq
    rw [← hEq]
    exact zeroRun d w
  · rw [if_neg ha0] at h
    rcases ref with ⟨oid, i, j⟩
    dsimp only at h
    by_cases hoid : oid < orbs.length
    · rw [if_pos hoid] at h
      have hmem : orbs.getD oid (0, 0, []) ∈ orbs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hoid]
        exact List.getElem_mem hoid
      obtain ⟨hd', ha', hpath, hcyc⟩ := horbs _ hmem
      set o := orbs.getD oid (0, 0, [])
      set pend := pick o.2.1 o.2.2 o.2.2.length
      by_cases hpend : 0 < pend.1
      · rw [if_pos hpend] at h
        set pi := pick o.2.1 o.2.2 i
        set pj := pick o.2.1 o.2.2 j
        set g := d / o.1
        set k := (pi.1 + w) / pend.1
        by_cases hcond : (decide (0 < g) && (g * o.1 == d) && (g * pi.2.1 == a) &&
            (pi.1 + w == k * pend.1 + pj.1)) = true
        · rw [if_pos hcond] at h
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
          rcases hcond with ⟨⟨⟨hg, hgd⟩, hga⟩, hwidth⟩
          injection h with hEq
          have hz : g * pj.2.1 = z := congrArg Prod.fst hEq
          have hv : (k * pend.2.2 + pj.2.2 + pi.2.2) % 2 = v := congrArg Prod.snd hEq
          have harc := arc hpath i j k w v hd' ha' hcyc hwidth hv
          have hsc := scaleRun g hg harc
          rw [hgd, hga, hz] at hsc
          exact hsc
        · rw [if_neg hcond] at h; cases h
      · rw [if_neg hpend] at h; cases h
    · rw [if_neg hoid] at h; cases h

private def checkStep (orbs : List Orbit) (d w r : ℕ) (b : Bool) (c : ℕ) (ref : StepRef) :
    Option (ℕ × ℕ) :=
  match checkArc orbs d w (r + b.toNat) ref with
  | none => none
  | some (z, v) =>
    if decide (b.toNat ≤ z) && decide (c < 2 ^ 90) then
      let n := (z - b.toNat) * 2 ^ 90 + c
      some (n % d, (v + folded 7 (n / d)) % 2)
    else none

private theorem checkStep_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o)
    {d w r c s vt : ℕ} {b : Bool} {ref : StepRef}
    (h : checkStep orbs d w r b c ref = some (s, vt)) :
    ∃ z v t, run d (r + b.toNat) w = (z, v) ∧ b.toNat ≤ z ∧ c < 2 ^ 90 ∧
      state d ((z - b.toNat) * 2 ^ 90 + c) = (s, t) ∧ (v + t) % 2 = vt := by
  unfold checkStep at h
  cases harc : checkArc orbs d w (r + b.toNat) ref with
  | none => rw [harc] at h; cases h
  | some zv =>
    rcases zv with ⟨z, v⟩
    rw [harc] at h
    dsimp only at h
    by_cases hcond : (decide (b.toNat ≤ z) && decide (c < 2 ^ 90)) = true
    · rw [if_pos hcond] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      injection h with hEq
      have hs1 : ((z - b.toNat) * 2 ^ 90 + c) % d = s := congrArg Prod.fst hEq
      have hs2 : (v + folded 7 (((z - b.toNat) * 2 ^ 90 + c) / d)) % 2 = vt := congrArg Prod.snd hEq
      refine ⟨z, v, wt (((z - b.toNat) * 2 ^ 90 + c) / d) % 2,
        checkArc_sound horbs harc, hcond.1, hcond.2, Prod.ext hs1 rfl, ?_⟩
      rw [← folded_spec 7]
      exact hs2
    · rw [if_neg hcond] at h; cases h

private def checkSteps (orbs : List Orbit) (d w : ℕ) :
    List (Bool × ℕ) → List StepRef → Option (ℕ × ℕ)
  | [], [] => some (0, 0)
  | (b, c) :: xs, ref :: ws =>
    match checkSteps orbs d w xs ws with
    | none => none
    | some (r, p) =>
      match checkStep orbs d w r b c ref with
      | none => none
      | some (s, vt) => some (s, (p + vt) % 2)
  | _, _ => none

private theorem checkSteps_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o)
    {d w : ℕ} (hd : 0 < d) :
    ∀ {xs : List (Bool × ℕ)} {ws : List StepRef} {s p : ℕ},
      checkSteps orbs d w xs ws = some (s, p) → state d (word w xs) = (s, p)
  | [], [], s, p, h => by
    simp only [checkSteps, Option.some.injEq] at h
    rw [← h]
    simp [word, state, wt]
  | (b, c) :: xs, ref :: ws, s, p, h => by
    unfold checkSteps at h
    cases hrec : checkSteps orbs d w xs ws with
    | none => rw [hrec] at h; cases h
    | some rp =>
      rcases rp with ⟨r, p0⟩
      rw [hrec] at h
      dsimp only at h
      cases hst : checkStep orbs d w r b c ref with
      | none => rw [hst] at h; cases h
      | some svt =>
        rcases svt with ⟨s1, vt⟩
        rw [hst] at h
        dsimp only at h
        injection h with hEq
        have hs : s1 = s := congrArg Prod.fst hEq
        have hp : (p0 + vt) % 2 = p := congrArg Prod.snd hEq
        subst hs
        have hprev := checkSteps_sound horbs hd hrec
        obtain ⟨z, v, t, hbits, hbz, hc, hlast, hvt⟩ := checkStep_sound horbs hst
        have hrw := readWord hd hc hprev hbits hbz hlast
        rw [hrw, ← hp, ← hvt]
        congr 1
        omega
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h

private def columnSpec : List (Bool × ℕ) := [(false, 0), (true, 1237939988194438103189684224), (false, 186244810780170239999), (true, 1237939740653477411682740224), (false, 284093315901811468799), (true, 1237939857620400754202048128), (false, 83637381699544802975), (true, 1237940010345796877563676464), (false, 7744654310169576799), (true, 1237940037650399577652540768), (false, 276019109275035345), (true, 1237940039247779739812264479), (false, 4154823851430524), (true, 1237940039285007173899321693), (false, 27188611869880), (true, 1237940039285378675180735494), (false, 75289668849), (true, 1237940039285380272106956538), (false, 79721795), (true, 1237940039285380274897434459), (false, 25024), (true, 1237940039285380274899123993), (false, 0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma falling22 (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
    (columnSpec : List (Bool × ℕ)).foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 =
      (x * B).descFactorial 22 := by
  let low (n c : ℕ) := (n * x + 0) * B + c
  let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low 0 0) 1237940039285380274899123993) 25024) 1237940039285380274897434459) 79721795) 1237940039285380272106956538) 75289668849) 1237940039285378675180735494) 27188611869880) 1237940039285007173899321693) 4154823851430524) 1237940039247779739812264479) 276019109275035345) 1237940037650399577652540768) 7744654310169576799) 1237940010345796877563676464) 83637381699544802975) 1237939857620400754202048128) 284093315901811468799) 1237939740653477411682740224) 186244810780170239999) 1237939988194438103189684224) 0) := rfl
    _ = _ := by
      dsimp only [low, high]
      cases x with
      | zero => omega
      | succ y =>
        subst B
        have shift (j : ℕ) (hj : j ≤ 1237940039285380274899124224) :
            y.succ * 1237940039285380274899124224 - j = y * 1237940039285380274899124224 + (1237940039285380274899124224 - j) := by
          rw [Nat.succ_mul, Nat.add_sub_assoc hj]
        have lift (j r : ℕ) (h : (y.succ * 1237940039285380274899124224).descFactorial j = r)
            (hj : j ≤ 1237940039285380274899124224) :
            (y.succ * 1237940039285380274899124224).descFactorial (j+1) = (y * 1237940039285380274899124224 + (1237940039285380274899124224 - j)) * r :=
          congrArg₂ Nat.mul (shift j hj) h
        have f0 : (y.succ * 1237940039285380274899124224).descFactorial 0 = 1 := rfl
        have f1 := lift 0 _ f0 (by decide)
        have f2 := lift 1 _ f1 (by decide)
        have f3 := lift 2 _ f2 (by decide)
        have f4 := lift 3 _ f3 (by decide)
        have f5 := lift 4 _ f4 (by decide)
        have f6 := lift 5 _ f5 (by decide)
        have f7 := lift 6 _ f6 (by decide)
        have f8 := lift 7 _ f7 (by decide)
        have f9 := lift 8 _ f8 (by decide)
        have f10 := lift 9 _ f9 (by decide)
        have f11 := lift 10 _ f10 (by decide)
        have f12 := lift 11 _ f11 (by decide)
        have f13 := lift 12 _ f12 (by decide)
        have f14 := lift 13 _ f13 (by decide)
        have f15 := lift 14 _ f14 (by decide)
        have f16 := lift 15 _ f15 (by decide)
        have f17 := lift 16 _ f16 (by decide)
        have f18 := lift 17 _ f17 (by decide)
        have f19 := lift 18 _ f18 (by decide)
        have f20 := lift 19 _ f19 (by decide)
        have f21 := lift 20 _ f20 (by decide)
        have f22 := lift 21 _ f21 (by decide)
        rw [f22]
        simp only [Nat.succ_sub_one]
        ring

private theorem expandCol (w : ℕ) : word w columnSpec = (2 ^ (w + 90)).descFactorial 22 := by
  rw [pow_add]
  exact falling22 (2 ^ w) (2 ^ 90) (by positivity) (by decide)

private def checkRow (orbs : List Orbit) (w : ℕ) (ws : List StepRef) : Bool :=
  match checkSteps orbs 2143861251406875 w columnSpec ws with
  | some (_, 0) => true
  | _ => false

private theorem checkRow_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o)
    {w : ℕ} {ws : List StepRef} (h : checkRow orbs w ws = true) :
    (Nat.digits 2 ((2 ^ (w + 90)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0 := by
  unfold checkRow at h
  cases hcs : checkSteps orbs 2143861251406875 w columnSpec ws with
  | none => rw [hcs] at h; cases h
  | some sp =>
    rcases sp with ⟨s, p⟩
    rw [hcs] at h
    cases p with
    | zero =>
      have hst := checkSteps_sound horbs (by decide : 0 < 2143861251406875) hcs
      have hpar : wt (word w columnSpec / 2143861251406875) % 2 = 0 := congrArg Prod.snd hst
      rw [expandCol] at hpar
      exact hpar
    | succ _ => cases h

private def checkRows (orbs : List Orbit) : List ℕ → List (List StepRef) → Bool
  | [], [] => true
  | j :: js, ws :: wss => checkRow orbs (5918945 + 6123600 * j - 90) ws && checkRows orbs js wss
  | _, _ => false

private theorem checkRows_sound {orbs : List Orbit} (horbs : ∀ o ∈ orbs, OrbitValid o) :
    ∀ {js : List ℕ} {wss : List (List StepRef)},
      checkRows orbs js wss = true →
        ∀ j ∈ js, (Nat.digits 2 ((2 ^ (5918945 + 6123600 * j)).descFactorial 22 / 2143861251406875)).count 1 % 2 = 0
  | [], [], _, _, hj => by cases hj
  | j0 :: js, ws :: wss, h, j, hj => by
    simp only [checkRows, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hj with rfl | hj'
    · have hr := checkRow_sound horbs h.1
      rwa [show 5918945 + 6123600 * j - 90 + 90 = 5918945 + 6123600 * j by omega] at hr
    · exact checkRows_sound horbs h.2 j hj'
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h

private lemma valid_cons {o : Orbit} {os : List Orbit}
    (ho : OrbitValid o) (hos : ∀ x ∈ os, OrbitValid x) : ∀ x ∈ o :: os, OrbitValid x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact ho
  · exact hos x hx'

private lemma forall_append {xs ys : List ℕ} {P : ℕ → Prop}
    (hx : ∀ j ∈ xs, P j) (hy : ∀ j ∈ ys, P j) : ∀ j ∈ xs ++ ys, P j := by
  intro j h
  rcases List.mem_append.mp h with h | h
  · exact hx j h
  · exact hy j h

set_option maxRecDepth 4096 in
private def orb0 : Orbit := (2143861251406875, 1, [
  (2857055,53990265467093,0), (12042455,844713116635343,0), (39598655,1073020418733218,0), (42660455,1336594702455968,1), (70216655,1564902004553843,1), (73278455,1828476288276593,0), (79402055,211763604315218,0), (122267255,1757942325026843,1),
  (137576255,931952492233718,0), (152885255,105962659440593,0), (155947055,369536943163343,0), (162070655,896685510608843,0), (177379655,70695677815718,0), (192688655,1388567096429468,0), (195750455,1652141380152218,1), (204935855,299002979913593,1),
  (256986455,492043300386593,1), (269233655,1546340435277593,0), (272295455,1809914719000343,0), (312098855,948657904582343,1), (394767455,1633579810875968,1), (422323655,1861887112973843,1), (425385455,2125461396696593,0), (443756255,1563045847626218,0),
  (452941655,209907447387593,0), (465188855,1264204582278593,1), (477436055,174640465762718,0), (483559655,701789033208218,0), (492745055,1492511884376468,0), (498868655,2019660451821968,1), (514177655,1193670619028843,0), (526424855,104106502512968,1),
  (553981055,332413804610843,1), (557042855,595988088333593,0), (578475455,297146822985968,1), (590722655,1351443957876968,1), (627464255,226612859736218,0), (633587855,753761427181718,0), (636649655,1017335710904468,0), (645835055,1808058562072718,0),
  (655020455,454920161834093,0), (658082255,718494445556843,1), (661144055,982068729279593,1), (676453055,156078896486468,1), (682576655,683227463931968,1), (691762055,1473950315100218,1), (713194655,1175109049752593,0), (716256455,1438683333475343,1),
  (719318255,1702257617198093,0), (722380055,1965831900920843,0), (746874455,1930564919295968,1), (780554255,542159537432468,1), (798925055,2123605239768968,1), (805048655,506892555807593,1), (811172255,1034041123253093,0), (835666655,998774141628218,1),
  (847913855,2053071276519218,1), (854037455,436358592557843,0), (890779055,1455388745823968,0), (936706055,1121280498851468,0), (948953255,31716382335593,0), (955076855,558864949781093,1), (958138655,822439233503843,1), (967324055,1613162084672093,0),
  (982633055,787172251878968,0), (1007127455,751905270254093,0), (1013251055,1279053837699593,1), (1040807255,1507361139797468,0), (1056116255,681371307004343,1), (1065301655,1472094158172593,1), (1083672455,909678609102218,0), (1102043255,347263060031843,0),
  (1105105055,610837343754593,0), (1108166855,874411627477343,0), (1120414055,1928708762368343,1), (1126537655,311996078406968,0), (1132661255,839144645852468,0), (1135723055,1102718929575218,1), (1160217455,1067451947950343,1), (1163279255,1331026231673093,0),
  (1212268055,1260492268423343,0), (1233700655,961651003075718,0), (1276565855,363968472380468,0), (1304122055,592275774478343,1), (1325554655,293434509130718,1), (1328616455,557008792853468,1), (1334740055,1084157360298968,0), (1359234455,1048890378674093,0),
  (1362296255,1312464662396843,0), (1365358055,1576038946119593,0), (1377605255,486474829603718,0), (1405161455,714782131701593,1), (1408223255,978356415424343,1), (1417408655,1769079266592593,0), (1423532255,152366582631218,0), (1426594055,415940866353968,1),
  (1429655855,679515150076718,1), (1438841255,1470238001244968,0), (1441903055,1733812284967718,0), (1454150255,644248168451843,1), (1478644655,608981186826968,1), (1481706455,872555470549718,0), (1497015455,46565637756593,1), (1518448055,1891585623815843,0),
  (1521509855,11298656131718,0), (1542942455,1856318642190968,0), (1552127855,503180241952343,1), (1555189655,766754525675093,1), (1579684055,731487544050218,0), (1591931255,1785784678941218,0), (1594993055,2049358962663968,0), (1601116655,432646278702593,0),
  (1610302055,1223369129870843,0), (1619487455,2014091981039093,0), (1625611055,397379297077718,1), (1647043655,98538031730093,0), (1650105455,362112315452843,1), (1677661655,590419617550718,0), (1680723455,853993901273468,0), (1683785255,1117568184996218,0),
  (1686847055,1381142468718968,1), (1699094255,291578352203093,0), (1708279655,1082301203371343,0), (1711341455,1345875487094093,0), (1714403255,1609449770816843,0), (1726650455,519885654300968,0), (1748083055,221044388953343,1), (1751144855,484618672676093,1),
  (1760330255,1275341523844343,1), (1763392055,1538915807567093,0), (1769515655,2066064375012593,0), (1803195455,677658993149093,0), (1806257255,941233276871843,1), (1812380855,1468381844317343,1), (1821566255,115243444078718,0), (1830751655,905966295246968,1),
  (1839937055,1696689146415218,1), (1842998855,1960263430137968,1), (1876678655,571858048274468,0), (1882802255,1099006615719968,0), (1913420255,1590888201540593,0), (1916482055,1854462485263343,0), (1922605655,237749801301968,0), (1940976455,1819195503638468,0),
  (1947100055,202482819677093,1), (1962409055,1520354238290843,1), (1971594455,167215838052218,1), (1977718055,694364405497718,1), (1999150655,395523140150093,0), (2002212455,659097423872843,0), (2005274255,922671707595593,1), (2020583255,96681874802468,0),
  (2029768655,887404725970718,0), (2032830455,1150979009693468,0), (2051201255,588563460623093,1), (2066510255,1906434879236843,1), (2069572055,26147911552718,0), (2072633855,289722195275468,1), (2081819255,1080445046443718,1), (2084881055,1344019330166468,0),
  (2091004655,1871167897611968,0), (2100190055,518029497373343,1), (2124684455,482762515748468,1), (2127746255,746336799471218,1), (2133869855,1273485366916718,1), (2139993455,1800633934362218,0), (2143055255,2064208218084968,1), (2161426055,1501792669014593,0),
  (2182858655,1202951403666968,0), (2185920455,1466525687389718,1), (2201229455,640535854596593,1), (2204291255,904110138319343,0), (2234909255,1395991724139968,0), (2241032855,1923140291585468,0), (2262465455,1624299026237843,0), (2265527255,1887873309960593,0),
  (2354319455,956082532292843,0), (2357381255,1219656816015593,1), (2369628455,130092699499718,0), (2372690255,393666983222468,0), (2387999255,1711538401836218,0), (2406370055,1149122852765843,1), (2427802655,850281587418218,1), (2446173455,287866038347843,0),
  (2461482455,1605737456961593,0), (2464544255,1869311740684343,0), (2473729655,516173340445718,0), (2485976855,1570470475336718,0), (2516594855,2062352061157343,0), (2519656655,182065093473218,1), (2522718455,445639377195968,1), (2525780255,709213660918718,0),
  (2544151055,146798111848343,0), (2550274655,673946679293843,0), (2556398255,1201095246739343,0), (2559460055,1464669530462093,1), (2565583655,1991818097907593,1), (2580892655,1165828265114468,0), (2587016255,1692976832559968,1), (2590078055,1956551116282718,0),
  (2611510655,1657709850935093,0), (2620696055,304571450696468,1), (2642128655,5730185348843,1), (2691117455,2079057473505968,1), (2697241055,462344789544593,0), (2709488255,1516641924435593,0), (2727859055,954226375365218,1), (2733982655,1481374942810718,1),
  (2740106255,2008523510256218,0), (2743168055,128236542572093,0), (2749291655,655385110017593,0), (2764600655,1973256528631343,1), (2770724255,356543844669968,0), (2776847855,883692412115468,0), (2807465855,1375573997936093,0), (2819713055,286009881420218,1),
  (2825836655,813158448865718,0), (2838083855,1867455583756718,1), (2841145655,2131029867479468,1), (2877887255,1006198769338718,1), (2880949055,1269773053061468,1), (2884010855,1533347336784218,1), (2887072655,1796921620506968,0), (2902381655,970931787713843,1),
  (2908505255,1498080355159343,0), (2936061455,1726387657257218,0), (2942185055,109674973295843,1), (2969741255,337982275393718,1), (2997297455,566289577491593,1), (3000359255,829863861214343,0), (3015668255,3874028421218,0), (3018730055,267448312143968,0),
  (3030977255,1321745447034968,1), (3034039055,1585319730757718,0), (3049348055,759329897964593,0), (3061595255,1813627032855593,1), (3070780655,460488632616968,0), (3086089655,1778360051230718,1), (3098336855,688795934714843,1), (3116707655,126380385644468,1),
  (3128954855,1180677520535468,1), (3147325655,618261971465093,0), (3150387455,881836255187843,0), (3162634655,1936133390078843,0), (3165696455,55846422394718,0), (3199376255,811302291938093,0), (3202438055,1074876575660843,0), (3205499855,1338450859383593,1),
  (3208561655,1602025143106343,1), (3223870655,776035310313218,0), (3229994255,1303183877758718,0), (3233056055,1566758161481468,0), (3248365055,740768328688343,0), (3254488655,1267916896133843,1), (3291230255,143085797993093,1), (3315724655,107818816368218,0),
  (3334095455,1689264518704718,1), (3346342655,599700402188843,1), (3367775255,300859136841218,0), (3376960655,1091581988009468,1), (3386146055,1882304839177718,1), (3438196655,2075345159650718,1), (3447382055,722206759412093,1), (3450443855,985781043134843,1),
  (3468814655,423365494064468,1), (3481061855,1477662628955468,0), (3484123655,1741236912678218,0), (3487185455,2004811196400968,1), (3508618055,1705969931053343,1), (3520865255,616405814537468,0), (3523927055,879980098260218,1), (3530050655,1407128665705718,1),
  (3536379000,1,1)])
private lemma orb0_ok : OrbitValid orb0 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb1 : Orbit := (2143861251406875, 1862560486086101, [
  (3061800,839818018964726,1), (5918855,1305803651224018,0), (8980655,307191224161768,0), (12042455,1452440048506393,1), (21227855,600464018726518,1), (27556200,1233323287621226,1), (30618000,210580820499851,0), (36536855,2038985637635893,0),
  (36741600,308957137663976,0), (57969455,1480282402420768,0), (61236000,702462406320476,0), (67154855,628306372640893,1), (67359600,800838723484601,0), (70216655,1773555196985518,1), (73278455,774942769923268,0), (76340255,1920191594267893,1),
  (82463855,2066827991550268,0), (85730400,1095967674976976,1), (91649255,1214851961770393,0), (94915800,171601525019726,0), (106958255,509512329272893,1), (110020055,1654761153617518,1), (116348400,1587849260797601,1), (125329055,949421521120018,1),
  (125533800,663483110840351,0), (128595600,1784601895125851,1), (134514455,97445491340143,0), (137576255,1242694315684768,1), (159213600,132622229539601,1), (174522600,1450493648153351,0), (183708000,526127498196101,0), (186565055,271924242536893,0),
  (189831600,624503815360226,0), (204935855,711833434384018,0), (214121255,2003718656011018,1), (220449600,1116385401180851,0), (238820400,1411514352673226,1), (244944000,1509890669837351,0), (247801055,1738288215360643,0), (260253000,683900837044226,1),
  (269233655,1179584980145518,1), (272500200,880653471372476,0), (278419055,327608950365643,0), (290666255,620881744930393,0), (309037055,1060790936777518,1), (324550800,644921541564101,0), (333531455,1647336525907018,1), (342716855,795360496127143,1),
  (345983400,2061169277341976,1), (358025855,90020863629643,0), (358230600,114060660263351,0), (367211255,1381906085256643,0), (379458455,1675178879821393,0), (382725000,507565928919851,1), (385786800,1628684713205351,1), (388848600,605942246083976,1),
  (394767455,969839247323893,0), (397829255,2115088071668518,0), (407219400,901071197576351,1), (410281200,2022189981861851,0), (413343000,999447514740476,1), (416404800,2120566299025976,1), (425590200,1196200149068726,1), (428447255,704408806673518,1),
  (450084600,1589705417725226,0), (456003455,292341968740768,0), (456208200,1688081734889351,1), (462127055,438978366023143,0), (474374255,732251160587893,1), (483559655,2024136382214893,0), (486826200,36102069303101,1), (501930455,320184322655143,0),
  (514382400,1550726122245101,1), (517239455,1758705941564518,1), (526424855,906729911784643,1), (526629600,1747478756573351,1), (532548455,1053366309067018,0), (535610255,54753882004768,1), (553981055,494663073851893,1), (557042855,1639911898196518,0),
  (563371200,193875408151226,1), (566433000,1314994192436726,1), (587660855,229232633201518,1), (590722655,1374481457546143,1), (593989200,685756993971851,0), (596846255,1521117854828518,0), (599908055,522505427766268,1), (606236400,882509628300101,1),
  (609298200,2003628412585601,0), (642978000,1472767531284851,1), (645835055,550347781680643,0), (646039800,450025064163476,1), (651958655,696984178963018,0), (664205855,990256973527768,1), (679514855,284917341030268,0), (679719600,2063025434269601,1),
  (685843200,17540500026851,0), (691762055,578190135595018,1), (698090400,214293134355101,1), (700947455,1870075357222018,1), (704214000,312669451519226,0), (707071055,2016711754504393,0), (707275800,1433788235804726,1), (713194655,19486900379893,0),
  (719318255,166123297662268,1), (731565455,459396092227018,0), (734627255,1604644916571643,0), (734832000,804551037339851,1), (747079200,1001303671668101,1), (749936255,899305284074143,1), (759326400,1198056305996351,0), (771368855,340602048859018,0),
  (777492455,487238446141393,0), (783616055,633874843423768,0), (789739655,780511240706143,0), (795863255,927147637988518,0), (801986855,1073784035270893,0), (805048655,75171608208643,1), (808315200,1985066843309351,0), (814438800,2083443160473476,0),
  (817500600,1060700693352101,1), (823419455,515080800055768,1), (826481255,1660329624400393,0), (832809600,234710860558976,0), (835871400,1355829644844476,0), (838728455,1953602418965143,0), (841995000,1454205962008601,0), (844852055,2100238816247518,0),
  (848118600,1552582279172726,0), (854037455,1248262786467643,0), (875470055,689559551252518,0), (881798400,1021721397871976,0), (884860200,2142840182157476,1), (890779055,2128081170161893,1), (900169200,1316850349364351,0), (903026255,277492713319768,0),
  (906088055,1422741537664393,1), (915478200,490860516571226,1), (924458855,1862650729511518,1), (927725400,687613150899476,1), (939767855,1157311097014018,1), (952015055,1450583891578768,1), (958343400,1179494736720101,1), (967324055,745244259081268,1),
  (970385855,1890493083425893,1), (976509455,2037129480708268,1), (985694855,1185153450928393,0), (988961400,1671376322540726,1), (995085000,1769752639704851,0), (1001003855,479813818430893,1), (1025498255,1066359407560393,1), (1028560055,67746980498143,1),
  (1050197400,511278242775101,1), (1056116255,1799541393972268,0), (1059382800,1730773344224726,1), (1068568200,806407194267476,1), (1071630000,1927525978552976,1), (1086734255,388862128977268,0), (1090000800,78793678638476,1), (1099186200,1298288780088101,0),
  (1102043255,1827383747886643,1), (1111433400,1495041414416351,0), (1114495200,472298947294976,1), (1117352255,1122044115389143,1), (1126537655,270068085609268,0), (1138989600,865804215951476,0), (1144908455,709977277456393,0), (1148175000,2085299317401101,1),
  (1157360400,1160933167443851,0), (1160217455,4637644958893,0), (1169402855,1296522866585893,1), (1190835455,737819631370768,1), (1196959055,884456028653143,0), (1200020855,2029704852997768,1), (1203287400,826824920471351,1), (1212268055,179116396155643,1),
  (1224515255,472389190720393,0), (1233700655,1764274412347393,1), (1239824255,1910910809629768,0), (1242886055,912298382567518,1), (1252276200,1613835457784351,1), (1261256855,1352207574414643,1), (1273504055,1645480368979393,1), (1279832400,984598259319476,0),
  (1291874855,2085389560826518,1), (1294936655,1086777133764268,1), (1297998455,88164706702018,0), (1310450400,1476479845140101,1), (1313512200,453737378018726,0), (1316574000,1574856162304226,1), (1322492855,674710295831518,1), (1322697600,1673232479468351,1),
  (1343925455,116007060616393,1), (1346987255,1261255884961018,1), (1347192000,2066737748124851,1), (1350253800,1043995281003476,0), (1353315600,21252813882101,0), (1362296255,555916252463518,0), (1371686400,316381765374476,1), (1374543455,849189047028268,1),
  (1374748200,1437500549659976,1), (1377605255,1994437871372893,0), (1380871800,1535876866824101,1), (1390057200,611510716866851,1), (1392914255,1289098238875393,0), (1393119000,1732629501152351,0), (1395976055,290485811813143,0), (1405366200,1929382135480601,0),
  (1408223255,583758606377893,1), (1411285055,1729007430722518,0), (1411489800,2027758452644726,0), (1414346855,730395003660268,1), (1414551600,1005015985523351,1), (1420470455,877031400942643,1), (1426594055,1023667798225018,0), (1432717655,1170304195507393,0),
  (1444964855,1463576990072143,1), (1448026655,464964563009893,0), (1457416800,1693650205672226,1), (1463540400,1792026522836351,1), (1469664000,1890402840000476,0), (1475787600,1988779157164601,0), (1481706455,199534122359518,1), (1481911200,2087155474328726,0),
  (1484973000,1064413007207351,0), (1497015455,1638055741268893,0), (1506405600,336799491578351,0), (1518448055,1079352506053768,0), (1530900000,730304760234851,0), (1533757055,374012873556268,0), (1546004255,667285668121018,1), (1549066055,1812534492465643,1),
  (1558456200,101067561769976,1), (1561313255,2105807287030393,0), (1567436855,108582432905893,0), (1582745855,1547104051815268,0), (1607445000,888078099082976,1), (1616425655,1281673611164893,1), (1628672855,1574946405729643,0), (1638063000,1379959684903601,1),
  (1644186600,1478336002067726,1), (1668681000,1871841270724226,0), (1671742800,849098803602851,1), (1677661655,604176332581768,0), (1689908855,897449127146518,1), (1696032455,1044085524428893,0), (1699094255,45473097366643,0), (1699299000,219861605137976,0),
  (1702360800,1340980389423476,0), (1708484400,1439356706587601,0), (1714403255,1483994716276018,1), (1714608000,1537733023751726,1), (1736040600,810119508122726,0), (1748083055,1218564275625643,0), (1751349600,2127990926736476,0), (1754411400,1105248459615101,1),
  (1760330255,1511837070190393,0), (1778905800,1498753728271601,1), (1790948255,101157805195393,1), (1791153000,1695506362599851,1), (1797276600,1793882679763976,0), (1800338400,771140212642601,1), (1821566255,834339791607268,1), (1827894600,141903014177726,0),
  (1830956400,1263021798463226,1), (1833813455,1127612586172018,0), (1846265400,437031965670101,0), (1858512600,633784599998351,0), (1861574400,1754903384283851,0), (1873616855,1008818542804018,1), (1879945200,2050032335776226,0), (1885864055,1302091337368768,0),
  (1892192400,102923718697601,0), (1895254200,1224042502983101,1), (1904234855,1742000529215893,0), (1916482055,2035273323780643,1), (1922810400,594805304518226,1), (1928934000,693181621682351,0), (1931791055,1329933691283143,0), (1934852855,331321264220893,0),
  (1937914655,1476570088565518,1), (1950161855,1769842883130268,0), (1956490200,63944423217476,1), (1959552000,1185063207502976,0), (1977718055,1357776045197518,0), (1990170000,1676944793323601,0), (1999150655,799072809982393,0), (2002212455,1944321634327018,1),
  (2005274255,945709207264768,1), (2011397855,1092345604547143,1), (2014664400,2070450061980101,1), (2020788000,24965127737351,0), (2023849800,1146083912022851,0), (2029973400,1244460229186976,1), (2035892255,1678891193676643,1), (2038954055,680278766614393,1),
  (2045282400,418470396393851,0), (2048344200,1539589180679351,0), (2054467800,1637965497843476,0), (2057529600,615223030722101,0), (2063653200,713599347886226,0), (2066510255,268211928681643,1), (2069572055,1413460753026268,1), (2072838600,1933094449335851,0),
  (2075695655,1560097150308643,1), (2078962200,2031470766499976,0), (2087942855,1853369944873393,0), (2094271200,1205480933706851,0), (2103456600,281114783749601,1), (2106518400,1402233568035101,0), (2112642000,1500609885199226,1), (2115499055,1441303106940643,0),
  (2118765600,1598986202363351,0), (2121827400,576243735241976,0), (2124889200,1697362519527476,1), (2127951000,674620052406101,0), (2133869855,1881212298787768,1), (2134074600,772996369570226,1), (2149383600,2090867788183976,0), (2155302455,1322509063572643,1),
  (2161426055,1469145460855018,0), (2167754400,242135488269476,1), (2173878000,340511805433601,1), (2183063400,1560006906883226,1), (2188982255,1057078622922268,1), (2189187000,1658383224047351,0), (2192044055,58466195860018,1), (2198167655,205102593142393,0),
  (2201434200,1855135858375601,0), (2210414855,498375387707143,0), (2237971055,86308549774393,1), (2250423000,498285144281726,1), (2253280055,1524830168683768,1), (2256341855,526217741621518,0), (2259403655,1671466565966143,0), (2271650855,1964739360530893,0),
  (2287164600,1088543047266476,0), (2293288200,1186919364430601,1), (2308392455,700696492818268,0), (2314720800,459305848801601,1), (2317577855,1992581714445268,0), (2323701455,2139218111727643,0), (2332886855,1287242081947768,0), (2339215200,852811117458101,1),
  (2342277000,1973929901743601,0), (2351462400,1049563751786351,1), (2357381255,1873787671077268,1), (2357586000,1147940068950476,1), (2366771400,223573918993226,0), (2369833200,1344692703278726,1), (2375752055,169835611517518,1), (2379018600,420326553321476,0),
  (2385142200,518702870485601,0), (2387999255,463108406082268,1), (2391061055,1608357230426893,0), (2394327600,1738197971935226,0), (2397389400,715455504813851,1), (2409636600,912208139142101,0), (2415760200,1010584456306226,1), (2421883800,1108960773470351,1),
  (2428007400,1207337090634476,1), (2434131000,1305713407798601,1), (2436988055,1636199584341268,1), (2443316400,381347257841351,0), (2446173455,784223554561393,1), (2449440000,479723575005476,1), (2455563600,578099892169601,1), (2482915055,1664041938255643,1),
  (2489243400,47239010868851,1), (2498224055,958702305758143,0), (2501490600,243991645197101,1), (2504552400,1365110429482601,1), (2507614200,342367962361226,1), (2510471255,1251975100322893,1), (2510676000,1463486746646726,1), (2516799600,1561863063810851,1),
  (2519656655,399999070543018,1), (2522923200,1660239380974976,1), (2535170400,1856992015303226,0), (2538232200,834249548181851,0), (2574769055,1719726646084393,1), (2574973800,1424507451166601,1), (2577830855,721114219022143,0), (2578035600,401764984045226,0),
  (2593139855,15774586524643,0), (2596406400,696893935537601,1), (2608653600,893646569865851,1), (2614777200,992022887029976,1), (2620696055,1747568999998768,1), (2627024400,1188775521358226,1), (2636005055,1042229367501268,0), (2636209800,264409371400976,1),
  (2639066855,43616940439018,0), (2645190455,190253337721393,0), (2657642400,1680657107178851,0), (2666827800,756290957221601,0), (2678870255,2068684148477893,0), (2679075000,953043591549851,0), (2681932055,1070071721415643,0), (2694179255,1363344515980393,0),
  (2697241055,364732088918143,0), (2700302855,1509980913262768,0), (2700507600,225430075920851,1), (2706426455,1656617310545143,0), (2706631200,323806393084976,0), (2712550055,1803253707827518,1), (2715816600,1543301494534601,1), (2718673655,1949890105109893,1),
  (2718878400,520559027413226,1), (2724797255,2096526502392268,0), (2733982655,1244550472612393,1), (2737249200,815687978905601,0), (2743372800,914064296069726,1), (2746434600,2035183080355226,1), (2749496400,1012440613233851,0), (2752353455,1684459664459518,1),
  (2755415255,685847237397268,0), (2761743600,1209193247562101,1), (2764805400,186450780440726,0), (2767867200,1307569564726226,0), (2776847855,127144002182143,0), (2777052600,383203414768976,1), (2782971455,273780399464518,0), (2786033255,1419029223809143,0),
  (2798280455,1712302018373893,1), (2804404055,1858938415656268,0), (2807465855,860325988594018,1), (2810732400,1996203784875101,1), (2819713055,1153598783158768,1), (2822979600,49095167796476,1), (2829103200,147471484960601,1), (2838288600,1366966586410226,1),
  (2841145655,594895547943643,1), (2844412200,1465342903574351,0), (2847269255,741531945226018,0), (2856659400,1662095537902601,1), (2887277400,10115872316351,1), (2896258055,1914623123485018,1), (2899319855,916010696422768,1), (2899524600,206868506644601,1),
  (2914628855,210671063925268,0), (2920957200,1623116242422476,1), (2924019000,600373775301101,0), (2930142600,698750092465226,1), (2942185055,1942465477399393,1), (2951370455,1090489447619518,0), (2954432255,91877020557268,0), (2957494055,1237125844901893,1),
  (2957698800,69512894000351,1), (2960555855,238513417839643,1), (2960760600,1190631678285851,0), (2975864855,1677035036749018,0), (2979131400,1485760629778226,1), (2981988455,1823671434031393,1), (2982193200,463018162656851,1), (2985050255,825059006969143,0),
  (2985255000,1584136946942351,1), (2994440400,659770796985101,1), (2997502200,1780889581270601,1), (3000359255,119719374471643,1), (3009749400,1977642215598851,0), (3012811200,954899748477476,1), (3021791855,1704877390663393,1), (3028120200,128909915684351,0),
  (3034039055,1998150185228143,1), (3040162655,925331103643,0), (3046286255,147561728386018,1), (3052614600,522415184340851,1), (3055471655,1439446950013018,1), (3064861800,719167818669101,0), (3067923600,1840286602954601,0), (3073842455,1879356141860143,1),
  (3083232600,1014296770161476,1), (3086294400,2135415554446976,1), (3089356200,1112673087325601,1), (3098336855,322040479582768,0), (3107522255,1613925701209768,0), (3119769455,1907198495774518,0), (3125893055,2053834893056893,1), (3138345000,1899683624638601,0),
  (3141202055,1348495260559393,0), (3150592200,2096436258966851,1), (3153654000,1073693791845476,1), (3159572855,1788404452406518,0), (3159777600,1172070109009601,0), (3162634655,789792025344268,1), (3165901200,1270446426173726,0), (3171820055,2081677246971268,1),
  (3184067255,231088790129143,1), (3190190855,377725187411518,1), (3202438055,670997981976268,0), (3217951800,1034714496365351,0), (3220808855,1110907173823393,1), (3221013600,11972029243976,0), (3223870655,112294746761143,1), (3226932455,1257543571105768,0),
  (3239384400,307100980736351,0), (3242446200,1428219765021851,0), (3251631600,503853615064601,0), (3260612255,992113130455393,0), (3270002400,798982566556976,1), (3275921255,286773497957893,0), (3278983055,1432022322302518,1), (3282044855,433409895240268,0),
  (3282249600,995735200885226,1), (3288168455,580046292522643,0), (3300620400,1290864152377601,0), (3315929400,464874319584476,1), (3318991200,1585993103869976,1), (3321848255,314615851872268,0), (3322053000,563250636748601,0), (3331238400,1782745738198226,1),
  (3337157255,1753137470781643,1), (3340219055,754525043719393,0), (3349404455,2046410265346393,0), (3349609200,2077874689690601,0), (3352466255,1047797838284143,1), (3355528055,49185411221893,1), (3364918200,1251884856897476,1), (3367775255,342458205786643,0),
  (3376960655,1634343427413643,0), (3380227200,425895024104351,1), (3386350800,524271341268476,0), (3404721600,819400292760851,1), (3407783400,1940519077046351,0), (3410640455,1368912986763268,0), (3419825855,516936956983393,1), (3425949455,663573354265768,0),
  (3429011255,1808822178610393,1), (3435339600,1311281878581476,1), (3441258455,2102094973175143,0), (3450443855,1250118943395268,0), (3453710400,1606410830073851,0), (3462691055,1543391737960018,1), (3465957600,1803163464402101,0), (3472081200,1901539781566226,1),
  (3475143000,878797314444851,0), (3487390200,1075549948773101,0), (3499637400,1272302583101351,0), (3502699200,249560115979976,0), (3505556255,425985267529768,1), (3511679855,572621664812143,1), (3530255400,1764184168921976,1), (3536379000,1862560486086101,1)])
private lemma orb1_ok : OrbitValid orb1 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb2 : Orbit := (79402268570625, 26632130725891, [
  (248855,14546927446988,0), (567000,33506786013391,1), (793800,4495740700141,1), (815855,75731359505738,0), (1020600,54886963957516,1), (1134000,40381441300891,0), (1269455,61157090296238,1), (1587600,61761619245016,0),
  (1814400,32750573931766,1), (1836455,42939253784363,0), (2154600,68636274532516,0), (2176655,32008551877238,0), (2381400,39625229219266,1), (2516855,21077849970113,0), (2721600,75510929820016,1), (2743655,13790715365363,1),
  (3175200,17488839193516,1), (3197255,78618714726488,1), (3288600,2983316536891,1), (4082400,60249195081766,0), (4422600,16732627111891,1), (4671455,31252339795613,0), (4898255,23965205190863,0), (5011655,20321637888488,0),
  (5329800,59492983000141,1), (5578655,2103801376613,1), (5896800,66367638287641,1), (6123600,37356592974391,0), (6577200,58736770918516,1), (6599255,48713964225863,0), (6690600,44231248261891,1), (7144200,65611426206016,1),
  (7279655,26852560411613,0), (7484400,22094858236141,0), (7597800,7589335579516,1), (7824600,57980558836891,1), (7938000,43475036180266,1), (8051400,28969513523641,1), (8186855,77106290563238,0), (8300255,73462723260863,0),
  (8527055,66175588656113,0), (8753855,58888454051363,0), (8958600,71729869411891,0), (9185400,42718824098641,1), (9298800,28213301442016,1), (9434255,37027050237113,1), (9525600,78604524699391,0), (9639000,64099002042766,0),
  (9661055,29739915632363,0), (9865800,35087956729516,0), (10001255,18809213725238,0), (10568255,591377213363,1), (10795055,72706511179238,0), (10886400,63342789961141,1), (11340000,5320699334641,1), (11566800,55711922592016,1),
  (11702255,43557972760238,0), (12042455,32627270853113,1), (12133800,62586577879516,0), (12155855,28983703550738,0), (12474000,19070009909641,1), (13289855,71950299097613,1), (13494600,47324843141266,0), (13516655,64663164492863,0),
  (13721400,18313797828016,0), (14288400,25188453115516,0), (14423855,35514626073863,0), (14628600,61074153716266,1), (14990855,17296789561988,0), (15082200,3052063089766,0), (15422400,38937763690516,0), (15444455,2722520352488,1),
  (16124855,60263385108863,0), (16329600,2295851008141,1), (16805255,38401981294613,0), (17236800,45056206896391,1), (17258855,23827712085113,0), (17485655,16540577480363,0), (17577000,1539638926516,0), (18030600,22919816870641,1),
  (18052655,77725009539113,1), (18506255,63150740329613,1), (18597600,29794472158141,1), (19051200,51174650102266,1), (19186655,41289336515363,1), (19504800,72554828046391,0), (19640255,26715067305863,0), (19753655,23071500003488,0),
  (20298600,50418438020641,1), (20320655,4853663491613,0), (20434055,1210096189238,0), (20774255,69681662852738,0), (20865600,57293093308141,1), (20887655,66038095550363,1), (21092400,28282047994891,0), (21341255,51463826340863,0),
  (21432600,64167748595641,1), (21681455,40533124433738,0), (21908255,33245989828988,0), (22113000,56536881226516,0), (22339800,27525835913266,1), (22475255,15028153317113,0), (23247000,70286191801516,1), (23473800,41275146488266,0),
  (23495855,61638316166363,0), (23609255,57994748863988,1), (24040800,48149801775766,1), (24062855,43420479654488,1), (24629855,25202643142613,1), (24721200,40518934406641,0), (24834600,26013411750016,1), (24948000,11507889093391,1),
  (25061400,76404635007391,0), (25083455,10628373933113,1), (25968600,39762722325016,0), (25990655,60882104084738,1), (26195400,10751677011766,1), (26557655,42664267572863,1), (26762400,17626332299266,1), (26875800,3120809642641,0),
  (27329400,24500987586766,0), (28463400,38250298161766,0), (28485455,60125892003113,0), (28576800,23744775505141,1), (28712255,52838757398363,0), (28917000,59630476105891,1), (29165855,38264488188863,1), (29506055,27333786281738,0),
  (29846255,16403084374613,1), (30299855,1828815165113,1), (30413255,77587516433363,1), (30504600,15357696054391,0), (31093655,55726112619113,0), (31411800,58118051942641,1), (31547255,41151843409613,0), (31752000,14601483972766,1),
  (32227655,19290439595363,1), (32545800,71867362517641,1), (32567855,8359737688238,1), (32999400,13845271891141,1), (33112800,78742017805141,0), (33339600,49730972491891,1), (33361655,62257035142238,0), (33453000,35225449835266,0),
  (33679800,6214404522016,0), (34020000,42100105122766,0), (34700400,34469237753641,1), (34722455,18534227513738,1), (35154000,55849415697766,0), (35402855,76075092270113,0), (35516255,72431524967738,1), (35856455,61500823060613,1),
  (35947800,33713025672016,0), (35969855,57857255758238,0), (36423455,43282986548738,1), (36990455,25065150036863,0), (37308600,18451290933766,0), (37535400,68842514191141,1), (37897655,75318880188488,0), (38237855,64388178281363,0),
  (38442600,32200601508766,1), (38669400,3189556195516,0), (38804855,46170341769488,0), (38896200,53580779452891,0), (39236400,10064211483016,1), (39258455,31596072559988,1), (39598655,20665370652863,1), (39938855,9734668745738,1),
  (40143600,52824567371266,1), (40370400,23813522058016,1), (40392455,74562668106863,1), (40483800,9307999401391,1), (40824000,45193700002141,1), (41050800,16182654688891,1), (41072855,52701264292613,1), (41391000,52068355289641,1),
  (41617800,23057309976391,1), (41844600,73448533233766,1), (42320255,12622023966488,1), (42865200,22301097894766,1), (42978600,7795575238141,1), (43318800,43681275838891,0), (43432200,29175753182266,0), (43545600,14670230525641,0),
  (43659000,164707869016,1), (43794455,44657917606238,1), (44248055,30083648396738,0), (44474855,22796513791988,1), (44701655,15509379187238,0), (44906400,78810764358016,1), (45268655,76693811245988,1), (45722255,62119542036488,1),
  (45927000,27663329019016,0), (45949055,54832407431738,1), (46153800,78054552276391,0), (46175855,47545272826988,0), (46516055,36614570919863,0), (46629455,32971003617488,1), (47423255,7466032500863,1), (47628000,48287294881516,0),
  (47854800,19276249568266,1), (48535200,11645382199141,1), (48648600,76542128113141,1), (48875400,47531082799891,0), (49215600,4014514830016,1), (49442400,54405738087391,0), (49464455,21284089628738,0), (49555800,39900215430766,1),
  (49782600,10889170117516,1), (49804655,10353387721613,1), (50371655,71537819780363,0), (50576400,68155048662391,0), (50689800,53649526005766,0), (50711855,60607117873238,0), (50803200,39144003349141,1), (50825255,56963550570863,1),
  (51165455,46032848663738,1), (51845855,24171444849488,0), (52050600,38387791267516,0), (52299455,9597175639988,0), (52390800,74273491868266,1), (52526255,2310041035238,1), (52639655,78068742303488,1), (52844400,16251401241766,0),
  (52979855,67138040396363,0), (53206655,59850905791613,0), (53320055,56207338489238,1), (53546855,48920203884488,1), (53751600,59011757130016,0), (54318600,65886412417516,1), (54772200,7864321791016,1), (54794255,8840963558363,0),
  (54907655,5197396255988,0), (55112400,43750022391766,0), (55339200,14738977078516,1), (55361255,70025395617113,0), (55701455,59094693709988,0), (55814855,55451126407613,0), (56019600,7108109709391,1), (56041655,48163991802863,1),
  (56155055,44520424500488,0), (56381855,37233289895738,1), (56495255,33589722593363,1), (56813400,64373988254266,1), (57062255,15371886081488,0), (57153600,20857420284391,0), (57289055,8084751476738,0), (57402455,4441184174363,1),
  (57834000,13226552915266,1), (57856055,69269183535488,0), (58514400,5595685546141,0), (59330255,21902808604613,1), (59535000,33850518777766,0), (59783855,7328539395113,0), (60237455,72156538756238,0), (60328800,11714128752016,0),
  (60350855,68512971453863,0), (60442200,76610874666016,0), (60782400,33094306696141,1), (61122600,68980007296891,1), (61144655,43008000337238,1), (61349400,39968961983641,1), (61371455,35720865732488,1), (61462800,25463439327016,0),
  (61711655,24790163825363,0), (61916400,46843617271141,1), (62483400,53718272558641,1), (62596800,39212749902016,0), (62732255,71400326674613,1), (63072455,60469624767488,1), (63957600,23951015163766,0), (64206455,24033951743738,1),
  (64297800,59836715764516,1), (64433255,16746817138988,1), (64751400,1814625138016,1), (64864800,66711371052016,0), (65000255,77931249197738,1), (65113655,74287681895363,1), (65227055,70644114592988,1), (65431800,73586026339516,1),
  (65453855,63356979988238,1), (65658600,44574981026266,1), (65680655,56069845383488,0), (66112200,65955158970391,1), (66701255,23277739662113,1), (66792600,58324291601266,0), (67019400,29313246288016,1), (67132800,14807723631391,0),
  (67246200,302200974766,0), (67359600,65198946888766,0), (67473000,50693424232141,0), (67608455,73531469813738,1), (68288855,51670065999488,0), (68402255,48026498697113,1), (68515655,44382931394738,1), (68720400,49937212150516,1),
  (68833800,35431689493891,1), (68969255,29808662185238,1), (69060600,6420644180641,0), (69082655,26165094882863,0), (69174000,71317390094641,1), (69196055,22521527580488,1), (69309455,18877960278113,0), (69741000,78192045382141,0),
  (69763055,4303691068613,0), (69989855,76418825034488,0), (70103255,72775257732113,1), (70421400,70561178013016,0), (71101800,62930310643891,0), (71237255,36339584708363,0), (71442000,19413742674016,0), (71668800,69804965931391,0),
  (71690855,21765315498863,0), (72144455,7191046289363,0), (72235800,76679621218891,0), (72349200,62174098562266,0), (72711455,68375478348113,1), (72824855,64731911045738,1), (73029600,54543231193141,0), (73278455,50157641836238,1),
  (73618655,39226939929113,1), (73823400,32406841167391,0), (74163600,68292541768141,1), (74185655,21009103417238,1), (74525855,10078401510113,1), (74617200,10270451141641,0), (75659855,53044997056988,0), (76340255,31183593242738,0),
  (76545000,1883371690891,0), (76658400,66780117604891,1), (77020655,9322189428488,0), (77112000,8758026978391,1), (77134055,5678622126113,1), (77474255,74150188789613,1), (77565600,30138204922516,1), (78586200,58393038154141,1),
  (78608255,37714515765863,1), (78699600,43887515497516,0), (78721655,34070948463488,1), (78926400,14876470184266,0), (79039800,370947527641,0), (79153200,65267693441641,0), (79288655,15853111951613,1), (79380000,36256648128391,1),
  (79833600,57636826072516,1), (79855655,77037544010363,1), (80173800,14120258102641,0), (80195855,66106842103238,0), (80309255,62463274800863,1), (80876255,44245438288988,0), (80967600,71386136647516,0), (80989655,40601870986613,0),
  (81103055,36958303684238,0), (81307800,27869568677641,1), (81670055,18740467172363,0), (81874800,34744223965141,1), (83008800,48493534540141,0), (83030855,54419928114488,0), (83484455,39845658904988,0), (83575800,55368189827641,0),
  (83916000,11851621857766,1), (84051455,21627822393113,0), (84164855,17984255090738,1), (84256200,47737322458516,0), (84596400,4220754488641,0), (84618455,3409985881238,0), (84936600,40106455089391,0), (85163400,11095409776141,0),
  (85865855,42733014125738,1), (86070600,53855765664391,0), (86410800,10339197694516,1), (87226655,78412475067863,1), (87998400,45468686213641,0), (88247255,45620369346488,0), (88360655,41976802044113,1), (88565400,52343341501141,1),
  (88927655,23758965532238,1), (89019000,73723519445266,0), (89041055,20115398229863,0), (89245800,44712474132016,1), (89267855,12828263625113,0), (89834855,74012695683863,1), (89926200,37081606762891,0), (90493200,43956262050391,1),
  (90515255,52151291869613,1), (90606600,29450739393766,1), (90628655,48507724567238,0), (90946800,65336439994516,1), (91082255,33933455357738,1), (91287000,21819872024641,0), (91400400,7314349368016,1), (91422455,23002753450613,0),
  (91740600,43200049968766,0), (91762655,12072051543488,0), (92102855,1141349636363,0), (92216255,76900050904613,0), (92534400,21063659943016,0), (92874600,56949360543766,1), (92988000,42443837887141,0), (93010055,51395079787988,0),
  (93123455,47751512485613,1), (93214800,13432792573891,1), (93577055,33177243276113,0), (93803855,25890108671363,0), (94235400,41687625805516,0), (94257455,11315839461863,1), (94689000,63067803749641,1), (95823000,76817114324641,1),
  (95958455,36064598496863,1), (96390000,4289501041516,0), (96865655,6916060077863,0), (97092455,79031194043738,0), (97410600,32544334273141,1), (98453255,35308386415238,0), (98793455,24377684508113,0), (99473855,2516280693863,1),
  (99905400,31031910109891,0), (100359000,52412088054016,1), (100834655,38195741635988,0), (100926000,59286743341516,0), (100948055,34552174333613,1), (101152800,30275698028266,1), (101174855,27265039728863,1), (101379600,1264652715016,0),
  (101401655,19977905124113,0), (101741855,9047203216988,1), (101833200,22644830659141,1), (101855255,5403635914613,0), (102535655,62944500670988,0), (102853800,50899663890766,1), (102967200,36394141234141,1), (103329455,37439529554363,1),
  (103556255,30152394949613,1), (103669655,26508827647238,1), (103783055,22865260344863,0), (104009855,15578125740113,0), (104123255,11934558437738,1), (104236655,8290991135363,1), (104441400,6626883839266,1), (104554800,71523629753266,0),
  (104781600,42512584440016,1), (105121800,78398285040766,0), (105257255,54901153984613,1), (105462000,34881717070891,1), (105688800,5870671757641,1), (105824255,36683317472738,0), (106596000,48631027645891,0), (106822800,19619982332641,1),
  (106844855,3891211751363,0), (107163000,55505682933391,0), (107298455,68719211112488,1), (107411855,65075643810113,0), (107730000,62380338220891,1), (107978855,46857807298238,1), (108070200,18863770251016,0), (108297000,69254993508391,1),
  (108432455,32283538088738,0), (108545855,28639970786363,1), (108750600,11232902881891,0), (108772655,21352836181613,0), (108977400,61624126139266,0), (109317600,18107558169391,0), (109544400,68498781426766,0), (109884600,24982213456891,0),
  (109906655,64319431728488,0), (110246855,53388729821363,1), (110338200,46362391401016,1), (110360255,49745162518988,0), (110700455,38814460611863,1), (111245400,9720478718641,1), (111812400,16595134006141,1), (112061255,74493921553988,1),
  (112266000,37975311950266,1), (112741655,52632517739738,0), (112833000,44849967237766,0), (112855055,48988950437363,1), (113059800,15838921924516,1), (113195255,38058248530238,0), (113286600,66230145181891,1), (113308655,34414681227863,1),
  (114329255,1622575506488,1), (114420600,577187186266,1), (114760800,36462887787016,1), (114896255,62807007565238,1), (115009655,59163440262863,1), (115214400,57843065731141,0), (115463255,44589171053363,1), (115576655,40945603750988,0),
  (115894800,50212198362016,1), (115916855,30014901843863,1), (116030255,26371334541488,0), (116597255,8153498029613,1), (116688600,28075808336266,0), (116824055,866363424863,1), (117391055,62050795483613,0), (117958055,43832958971738,0),
  (118071455,40189391669363,0), (118503000,34194251542141,0), (118751855,18327987855113,0), (118865255,14684420552738,0), (119205455,3753718645613,1), (119772455,64938150704363,0), (119885855,61294583401988,1), (119977200,4426994147266,0),
  (120090600,69323740061266,1), (120452855,43076746890113,1), (120884400,47187350035516,0), (120906455,28502477680613,1), (121451400,54062005323016,0), (121586855,6641073866363,1), (122018400,60936660610516,0), (122245200,31925615297266,0),
  (122947655,42320534808488,1), (123152400,74685971185516,1), (123832800,67055103816391,1), (123968255,9528429087113,0), (124173000,23538535846516,1), (124648655,67069293843488,0), (124966800,1402145820766,0), (125215655,48851457331613,0),
  (125669255,34277188122113,1), (126214200,645933739141,0), (126327600,65542679653141,1), (126554400,36531634339891,1), (126667800,22026111683266,0), (127143455,66313081761863,1), (127461600,79291990228141,0), (127483655,55382379854738,0),
  (127823855,44451677947613,0), (127937255,40808110645238,1), (128028600,6764376945016,0), (128050655,37164543342863,0), (128255400,57155600202391,1), (128709000,78535778146516,0), (128731055,15303139528613,1), (129298055,76487571587363,0),
  (129502800,56399388120766,1), (129865055,58269735075488,0), (129956400,77779566064891,1), (129978455,54626167773113,1), (130636800,70148698695766,1), (130658855,32764763958863,0), (130772255,29121196656488,1), (130977000,26632130725891,1)])
private lemma orb2_ok : OrbitValid orb2 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb3 : Orbit := (54970801318125, 52409540649706, [
  (1836455,17042558056658,0), (6939455,49406319871658,1), (12042455,26799280368533,0), (14288400,38750129413081,1), (17145455,4192240865408,1), (18370800,50553383722081,1), (19391400,53504197299331,1), (27556200,22139904599206,1),
  (28576800,25090718176456,0), (32659200,36893972485456,1), (33679800,39844786062706,0), (35721000,45746413217206,0), (37557455,23705685489158,0), (39803400,2578866208081,0), (42660455,1098645986033,1), (42865200,11431306939831,1),
  (47763455,33462407801033,1), (47968200,26185374826081,1), (52866455,10855368297908,1), (57153600,52742697021331,0), (57969455,43219130112908,1), (60215400,6624336434956,0), (61236000,9575150012206,1), (63072455,20612090609783,1),
  (64297800,18427590743956,1), (73278455,30368812921658,0), (75524400,50886540093706,1), (77565600,1817365930081,0), (78381455,7761773418533,1), (84709800,22473060970831,1), (88587455,17518495730408,0), (88792200,34276315279831,1),
  (93690455,49882257545408,1), (96957000,2912022579706,0), (98793455,27275218042283,1), (103896455,4668178539158,1), (107163000,32420158352206,1), (108999455,37031940354158,1), (112266000,47174226238456,1), (119205455,46788662666033,1),
  (121451400,18760747115581,0), (125533800,30564001424581,0), (127575000,36465628579081,0), (128595600,39416442156331,1), (129411455,1574583659783,0), (130636800,45318069310831,0), (135739800,5101335878956,1), (140842800,19855403765206,0),
  (141863400,22806217342456,1), (142884000,25757030919706,0), (144720455,43695067786658,0), (144925200,31658658074206,0), (150028200,46412725960456,0), (155131200,6195992528581,1), (160029455,30844750595408,0), (164316600,32753314723831,0),
  (165132455,8237711092283,1), (167378400,41605755455581,1), (168399000,44556569032831,0), (171460800,53409009764581,1), (180441455,50358195219158,1), (180646200,24995530641706,1), (182687400,30897157796206,0), (190647455,5144116212908,1),
  (191872800,2483678673331,0), (195750455,37507878027908,1), (195955200,14286932982331,1), (200853455,14900838524783,1), (205956455,47264600339783,1), (208202400,49696695909331,0), (209223000,52647509486581,1), (211059455,24657560836658,0),
  (216162455,2050521333533,1), (217387800,21283216786456,0), (218408400,24234030363706,1), (221265455,34414283148533,0), (226368455,11807243645408,1), (227593800,50791352558956,1), (229635000,1722178395331,1), (231471455,44171005460408,0),
  (234738000,16476246281581,1), (235758600,19427059858831,0), (236779200,22377873436081,0), (237799800,25328687013331,1), (238820400,28279500590581,1), (241882200,37131941322331,1), (242902800,40082754899581,1), (250047000,5767648622206,1),
  (257191200,26423343662956,0), (259232400,32324970817456,1), (262089455,18470371077908,1), (262294200,41177411549206,1), (264335400,47079038703706,1), (267192455,50834132892908,1), (271479600,12763932426331,1), (272295455,28227093389783,0),
  (274541400,21616373158081,0), (278623800,33419627467081,0), (283726800,48173695353331,0), (287604455,15376776198533,1), (287809200,5006148344206,1), (291891600,16809402653206,0), (292707455,47740538013533,0), (297810455,25133498510408,0),
  (302913455,2526459007283,0), (303118200,49268352002956,0), (304138800,52219165580206,1), (308016455,34890220822283,1), (309241800,12002432148331,1), (313119455,12283181319158,1), (313324200,23805686457331,0), (315365400,29707313611831,1),
  (318222455,44646943134158,0), (318427200,38559754343581,0), (328428455,54403665446033,0), (333531455,31796625942908,0), (337818600,39654410993206,0), (338634455,9189586439783,0), (341901000,51457665302206,0), (342921600,54408478879456,1),
  (343737455,41553348254783,1), (343942200,2388491138581,0), (348024600,14191745447581,1), (350065800,20093372602081,0), (355168800,34847440488331,0), (359046455,28703031063533,1), (359251200,46650694797331,0), (366395400,12335588519956,0),
  (369252455,38459753375408,0), (369457200,21188029251706,1), (374560200,35942097137956,1), (377622000,44794537869706,0), (379458455,48216475687283,0), (381704400,1626990860581,0), (382725000,4577804437831,0), (384561455,25609436184158,1),
  (385786800,13430245169581,0), (389664455,3002396681033,0), (394767455,35366158496033,1), (397013400,45889194519331,0), (399870455,12759118992908,1), (402116400,5672461087456,0), (404973455,45122880807908,0), (406198800,17475715396456,0),
  (410076455,22515841304783,0), (415179455,54879603119783,1), (416404800,46983851168956,0), (420282455,32272563616658,0), (423549000,12668744891581,1), (425385455,9665524113533,1), (425590200,18570372046081,1), (430488455,42029285928533,0),
  (431713800,36275253509581,1), (432734400,39226067086831,1), (435591455,19422246425408,0), (440694455,51786008240408,1), (443961000,16714215118456,0), (444981600,19665028695706,1), (446002200,22615842272956,1), (448043400,28517469427456,1),
  (450084600,34419096581956,1), (450900455,6571929234158,0), (451105200,37369910159206,1), (452125800,40320723736456,1), (455187600,49173164468206,1), (463352400,17808871768081,1), (464373000,20759685345331,1), (466209455,48692413361033,0),
  (471517200,41415380386081,1), (476415455,3478334354783,0), (484785000,24805155572206,0), (486621455,13235056666658,1), (491724455,45598818481658,1), (492949800,48411664190206,1), (496827455,22991778978533,0), (498052800,8194930758331,1),
  (501930455,384739475408,0), (503155800,22948998644581,0), (504176400,25899812221831,0), (506217600,31801439376331,0), (507033455,32748501290408,0), (512136455,10141461787283,0), (514382400,437146676206,1), (517444200,9289587407956,0),
  (522342455,19898184099158,0), (523567800,26994468871456,1), (525609000,32896096025956,0), (527445455,52261945914158,0), (532548455,29654906411033,1), (532753200,53551791066706,1), (537651455,7047866907908,1), (540918000,22187498366581,1),
  (542754455,39411628722908,0), (547857455,16804589219783,1), (551124000,51695634139081,0), (552960455,49168351034783,0), (554185800,5577273552706,1), (555206400,8528087129956,1), (558063455,26561311531658,1), (558268200,17380527861706,0),
  (559288800,20331341438956,0), (570515400,52790290788706,1), (571536000,770303047831,1), (573372455,13710994340408,1), (573577200,6671930202331,1), (583578455,23467716652283,0), (583783200,36180065974831,0), (585824400,42081693129331,1),
  (588886200,50934133861081,1), (591948000,4815773274706,1), (593784455,33224438964158,1), (596030400,16619027583706,0), (598887455,10617399461033,0), (600112800,28422281892706,0), (609093455,20374121772908,1), (610318800,2959616347081,1),
  (611339400,5910429924331,1), (613380600,11812057078831,0), (614196455,52737883587908,0), (615421800,17713684233331,1), (619299455,30130844084783,1), (620524800,32467752119581,1), (624402455,7523804581658,0), (624607200,44271006428581,1),
  (625627800,47221820005831,1), (629505455,39887566396658,0), (630730800,7005086573956,0), (634608455,17280526893533,1), (634813200,18808340882956,1), (639916200,33562408769206,1), (644814455,27037249205408,1), (646039800,51267290232706,0),
  (655020455,36793971517283,1), (658287000,31706251841581,1), (659307600,34657065418831,1), (660328200,37607878996081,0), (661348800,40558692573331,0), (662369400,43509506150581,1), (663390000,46460319727831,1), (665431200,52361946882331,1),
  (667472400,3292772718706,0), (671554800,15096027027706,0), (680740200,41653349222956,0), (682781400,47554976377456,0), (685638455,11093337134783,0), (690741455,43457098949783,0), (690946200,16190683677331,0), (695844455,20850059446658,0),
  (700131600,42748005872581,0), (703193400,51600446604331,1), (704214000,54551260181581,0), (706050455,30606781758533,1), (707275800,8432899595206,1), (712378800,23186967481456,1), (716256455,40363504070408,0), (716461200,34990221790456,1),
  (728708400,15429183399331,0), (731565455,27513186879158,0), (731770200,24281624131081,1), (736668455,4906147376033,0), (741771455,37269909191033,0), (744017400,4720585739956,1), (746874455,14662869687908,0), (747079200,13573026471706,1),
  (750141000,22425467203456,0), (751977455,47026631502908,0), (753202800,31277907935206,1), (755244000,37179535089706,1), (762183455,1812552496658,1), (767286455,34176314311658,0), (768511800,20569310275831,1), (769532400,23520123853081,1),
  (770553000,26470937430331,0), (771573600,29421751007581,1), (772389455,11569274808533,0), (774635400,38274191739331,1), (776676600,44175818893831,1), (778717800,50077446048331,0), (782800200,6909899039206,0), (783820800,9860712616456,0),
  (785862000,15762339770956,1), (787698455,53689758935408,1), (787903200,21663966925456,1), (789944400,27565594079956,0), (793006200,36418034811706,1), (797904455,8475679929158,0), (803007455,40839441744158,1), (806274000,19807809997831,1),
  (807294600,22758623575081,1), (808110455,18232402241033,1), (810356400,31611064306831,0), (813213455,50596164056033,1), (823419455,5382085049783,0), (823624200,15000839492956,0), (828522455,37745846864783,0), (830768400,35656534533706,1),
  (833625455,15138807361658,0), (838933200,4292241833581,1), (839953800,7243055410831,0), (843831455,24895529673533,0), (845056800,21997123297081,0), (848934455,2288490170408,0), (852201000,42652818337831,0), (854037455,34652251985408,0),
  (857304000,2436084905956,1), (859140455,12045212482283,0), (862407000,17190152792206,0), (869346455,21801934794158,1), (872613000,46698288564706,0), (873633600,49649102141956,1), (874449455,54165696609158,0), (874654200,52599915719206,1),
  (875674800,579927978331,0), (879552455,31558657106033,1), (880777800,15333995864581,1), (881798400,18284809441831,0), (884655455,8951617602908,0), (885880800,30088063750831,1), (892004400,47792945214331,1), (899964455,51072101729783,1),
  (902210400,22330279668706,0), (905067455,28465062226658,0), (907313400,37084347554956,0), (910170455,5858022723533,0), (913437000,54789229018456,1), (914457600,2769241277581,1), (915273455,38221784538533,0), (917519400,11621682009331,1),
  (920376455,15614745035408,0), (921601800,23424936318331,1), (925479455,47978506850408,1), (930582455,25371467347283,1), (930787200,49982258513581,0), (931807800,52933072090831,0), (932828400,913084349956,0), (934869600,6814711504456,1),
  (935685455,2764427844158,1), (937931400,15667152236206,1), (940788455,35128189659158,1), (942013800,27470406545206,1), (943034400,30421220122456,1), (945891455,12521150156033,1), (950994455,44884911971033,0), (952219800,2007740999581,1),
  (954261000,7909368154081,0), (956097455,22277872467908,0), (958343400,19712622463081,0), (966303455,32034594779783,1), (967528800,46269944658331,1), (969570000,52171571812831,1), (981612455,19184277588533,0), (983858400,38512160576206,0),
  (985899600,44413787730706,0), (988961400,53266228462456,1), (991002600,4197054298831,0), (991818455,28940999900408,1), (992023200,7147867876081,1), (997126200,21901935762331,1), (999167400,27803562916831,1), (1002024455,38697722212283,1),
  (1004270400,42557630803081,0), (1007332200,51410071534831,0), (1009373400,2340897371206,1), (1012230455,48454444524158,1), (1012435200,11193338102956,0), (1017333455,25847405021033,0), (1017538200,25947405989206,1), (1020600000,34799846720956,1),
  (1021620600,37750660298206,1), (1022436455,3240365517908,1), (1024682400,46603101029956,0), (1025703000,49553914607206,0), (1027539455,35604127332908,1), (1028764800,3435554020831,0), (1032642455,12997087829783,0), (1037745455,45360849644783,0),
  (1037950200,29992876216081,0), (1038970800,32943689793331,0), (1042032600,41796130525081,0), (1042848455,22753810141658,1), (1044073800,47697757679581,0), (1049176800,7481024247706,1), (1050197400,10431837824956,1), (1053054455,32510532453533,0),
  (1053259200,19284278556706,0), (1054279800,22235092133956,0), (1058157455,9903492950408,0), (1059382800,36989160020206,0), (1061424000,42890787174706,0), (1063260455,42267254765408,1), (1063465200,48792414329206,0), (1066527000,2674053742831,1),
  (1068363455,19660215262283,0), (1071630000,17428121629081,0), (1073466455,52023977077283,1), (1076733000,32182189515331,0), (1078569455,29416937574158,0), (1083672455,6809898071033,0), (1085918400,3768710392456,1), (1086939000,6719523969706,1),
  (1087959600,9670337546956,1), (1088775455,39173659886033,0), (1088980200,12621151124206,0), (1093062600,24424405433206,0), (1096124400,33276846164956,0), (1098981455,48930382197908,0), (1100206800,45080100473956,1), (1109187455,3716303191658,0),
  (1111433400,22568248505581,1), (1114290455,36080065006658,1), (1114495200,31420689237331,0), (1119393455,13473025503533,1), (1119598200,46174757123581,1), (1124496455,45836787318533,1), (1124701200,5958023691706,1), (1129599455,23229747815408,0),
  (1131845400,26613718732456,0), (1132866000,29564532309706,1), (1139805455,32986470127283,0), (1144908455,10379430624158,0), (1146133800,12954307495831,0), (1147154400,15905121073081,1), (1149195600,21806748227581,0), (1150011455,42743192439158,0),
  (1151236800,27708375382081,0), (1152257400,30659188959331,1), (1155114455,20136152936033,0), (1157360400,45413256845581,0), (1160217455,52499914751033,0), (1160422200,54265697577331,0), (1165320455,29892875247908,0), (1166545800,16999777722706,0),
  (1170423455,7285835744783,1), (1173690000,37655472763456,0), (1175526455,39649597559783,0), (1178793000,52409540649706,1)])
private lemma orb3_ok : OrbitValid orb3 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb4 : Orbit := (14012165041875, 12153751718503, [
  (645755,10621612037279,0), (1156055,9930102593654,1), (1326155,5028877765154,1), (1701000,7119077699128,1), (1836455,4337368321529,1), (2516855,12756799091279,0), (2551500,11607823210378,1), (3197255,7164064819154,0),
  (3402000,2084403679753,1), (4252500,6573149191003,1), (4898255,188311659779,1), (5103000,11061894702253,1), (5408555,13508967258029,1), (5578655,8607742429529,0), (6088955,7916232985904,1), (6769355,2323498713779,0),
  (6804000,6027220682878,1), (6939455,11434438927154,1), (7109555,6533214098654,1), (7279655,1631989270154,0), (7654500,10515966194128,0), (8300255,248970382904,0), (8640455,4458685767779,1), (9661055,3075666880529,1),
  (10001255,7285382265404,1), (10206000,9970037686003,0), (10341455,11495097650279,0), (10511555,6593872821779,0), (11872355,9420569319404,0), (12042455,4519344490904,1), (12382655,8729059875779,1), (13913555,6654531544904,0),
  (14083655,1753306716404,0), (15104255,370287829154,0), (15614555,13690943427404,0), (16159500,13366926181003,1), (16635155,12307924540154,1), (17010000,3843506650378,0), (17655755,10924905652904,1), (17860500,8332252161628,1),
  (18711000,12820997672878,0), (19561500,3297578142253,1), (20037155,12368583263279,0), (20207255,7467358434779,0), (20412000,7786323653503,0), (21262500,12275069164753,0), (21738155,5392830103904,1), (21908255,491605275404,1),
  (22113000,2751649634128,0), (22418555,13812260873654,1), (22758755,4009811216654,1), (22928855,13120751430029,0), (22963500,7240395145378,0), (23439155,12429241986404,1), (23814000,11729140656628,1), (24119555,6836507714279,1),
  (24289655,1935282885779,1), (24629855,6144998270654,1), (24664500,2205721126003,1), (24970055,10354713655529,0), (25140155,5453488827029,1), (25515000,6694466637253,1), (26330855,13181410153154,0), (26365500,11183212148503,1),
  (26500955,8280185324654,1), (27521555,6897166437404,1), (28066500,6148538129128,0), (28201955,1304432165279,0), (28542155,5514147550154,1), (28917000,10637283640378,0), (29767500,1113864109753,1), (29902955,8340844047779,1),
  (30618000,5602609621003,1), (31774055,10476031101779,1), (31944155,5574806273279,1), (32624555,13994237043029,1), (33304955,8401502770904,1), (33475055,3500277942404,0), (33645155,12611218155779,1), (33815255,7709993327279,0),
  (34870500,22007093503,0), (35516255,734240167904,0), (35721000,4510752604753,1), (36706955,8462161494029,0), (37047155,12671876878904,1), (37217255,7770652050404,1), (37422000,13488243627253,0), (38067755,11288857991654,0),
  (38237855,6387633163154,0), (39123000,8453569607878,0), (39973500,12942315119128,0), (40279055,3621595388654,1), (40619255,7831310773529,0), (41674500,7907641099753,0), (41980055,10658007271154,1), (43375500,2872967080378,1),
  (44021255,7891969496654,0), (44191355,2990744668154,1), (44701655,2299235224529,0), (45076500,11850458102878,0), (45722255,916216337279,1), (45927000,2327038572253,1), (46062455,5125931722154,0), (46402655,9335647107029,0),
  (46777500,6815784083503,1), (47628000,11304529594753,1), (49329000,6269855575378,1), (50485055,3803571558029,1), (51335555,7321777499279,0), (51880500,5723927067253,0), (52015955,1729043227154,0), (52186055,10839983440529,0),
  (52731000,10212672578503,1), (53376755,4555739724779,0), (53581500,689253047878,1), (54432000,5177998559128,1), (54907655,2481211393904,1), (55077755,11592151607279,1), (55282500,9666744070378,1), (55417955,1789701950279,1),
  (56098355,10209132720029,1), (56133000,143324539753,0), (56438555,406683063029,1), (56983500,4632070051003,0), (57289055,3924889004279,0), (57834000,9120815562253,1), (58139555,7443094945529,1), (58684500,13609561073503,0),
  (59840555,467341786154,1), (60010655,9578281999529,0), (60385500,8574887054128,0), (60520955,8886772555904,1), (60861155,13096487940779,1), (61236000,13063632565378,0), (62086500,3540213034753,1), (62221955,1911019396529,0),
  (62562155,6120734781404,1), (62937000,8028958546003,0), (63582755,4737715894154,0), (63787500,12517704057253,0), (64638000,2994284526628,1), (65488500,7483030037878,0), (65623955,1971678119654,1), (67189500,2448356018503,1),
  (68345555,7625071114904,0), (69025955,2032336842779,0), (69366155,6242052227654,1), (69741000,1902427510378,1), (69876455,5550542784029,0), (70216655,9760258168904,1), (70591500,6391173021628,0), (71237255,8377239281654,1),
  (71442000,10879918532878,0), (72292500,1356499002253,1), (72598055,11203935779279,0), (73143000,5845244513503,1), (73618655,9820916892029,1), (73958855,18467235029,0), (73993500,10333990024753,0), (74639255,8437898004779,1),
  (74844000,810570494128,1), (75694500,5299316005378,1), (76340255,1462144845404,0), (76510355,10573085058779,1), (76545000,9788061516628,0), (76850555,770635401779,0), (77020655,9881575615154,0), (77395500,264641986003,1),
  (77530955,9190066171529,0), (77701055,4288841343029,0), (78211355,3597331899404,0), (78246000,4753387497253,1), (78721655,2905822455779,0), (79096500,9242133008503,1), (79912355,10633743781904,1), (79947000,13730878519753,0),
  (80797500,4207458989128,0), (81443255,8559215451029,0), (81648000,8696204500378,0), (81783455,12768930835904,0), (82498500,13184950011628,0), (83314355,10694402505029,0), (83349000,3661530481003,0), (83484455,5793177676529,1),
  (84199500,8150275992253,0), (85050000,12639021503503,0), (85355555,7928364730529,1), (86206055,11446570671779,1), (86751000,7604347484128,1), (86886455,5853836399654,0), (87056555,952611571154,0), (87601500,12093092995378,0),
  (87907055,4470817512404,0), (88077155,13581757725779,1), (88452000,2569673464753,1), (89302500,7058418976003,1), (90628655,10124210507654,0), (90798755,5222985679154,0), (91003500,2023744956628,1), (91138955,9432701064029,0),
  (91649255,8741191620404,0), (91819355,3839966791904,0), (91854000,6512490467878,1), (92704500,11001235979128,0), (93180155,6666663289529,1), (93555000,1477816448503,0), (93860555,1073929017404,0), (94370855,382419573779,1),
  (94405500,5966561959753,1), (95256000,10455307471003,0), (96071855,7418831456279,1), (96106500,931887940378,1), (96241955,2517606627779,1), (96412055,11628546841154,1), (96582155,6727322012654,0), (96957000,5420633451628,0),
  (98658000,385959432253,0), (99303755,12380715007904,0), (99643955,2578265350904,0), (101209500,13852195966003,0), (101685155,13824392618279,1), (102060000,4328776435378,0), (102910500,8817521946628,1), (103216055,11749864287404,1),
  (103386155,6848639458904,0), (104066555,1255905186779,1), (104611500,3782847927253,1), (105087155,13885051341404,1), (105257255,8983826512904,1), (105462000,8271593438503,1), (105937655,3391092240779,1), (107163000,3236919419128,1),
  (108148955,9735994679654,1), (108319055,4834769851154,1), (108489155,13945710064529,1), (108659255,9044485236029,0), (108864000,12214410441628,0), (109509755,12562691177279,1), (109714500,2690990911003,0), (110020055,11871181733654,1),
  (110565000,7179736422253,0), (110870555,1377222633029,1), (111210755,5586938017904,1), (111415500,11668481933503,0), (111721055,4895428574279,1), (112571555,8413634515529,1), (112741655,3512409687029,1), (113116500,6633807914128,1),
  (113251955,2820900243404,1), (113967000,11122553425378,0), (114102455,6339106184654,0), (114272555,1437881356154,1), (114817500,1599133894753,1), (115668000,6087879406003,0), (116518500,10576624917253,0), (117164255,2190049522904,1),
  (117369000,1053205386628,1), (117504455,6399764907779,0), (117674555,1498540079279,1), (117844655,10609480292654,0), (118865255,9226461405404,1), (119035355,4325236576904,1), (119070000,10030696409128,0), (119545655,3633727133279,1),
  (119920500,507276878503,1), (120771000,4996022389753,1), (121246655,10670139015779,0), (121927055,5077404743654,0), (122607455,13496835513404,0), (122777555,8595610684904,0), (123117755,12805326069779,0), (123457955,3002876412779,0),
  (123798155,7212591797654,0), (125023500,13427584904128,1), (125669255,9347778851654,1), (125874000,3904165373503,0), (126179555,8656269408029,0), (126349655,3755044579529,0), (126519755,12865984792904,0), (126724500,8392910884753,1),
  (126859955,3063535135904,1), (127370255,2372025692279,0), (127575000,12881656396003,0), (127880555,1680516248654,0), (128220755,5890231633529,1), (128425500,3358236865378,1), (128901155,297497361404,0), (129276000,7846982376628,1),
  (129581555,8716928131154,0), (129921755,12926643516029,0), (130126500,12335727887878,1), (130977000,2812308357253,0), (131112455,6642399800279,1), (131452655,10852115185154,0), (131792855,1049665528154,1), (131827500,7301053868503,0),
  (131962955,10160605741529,0), (132678000,11789799379753,1), (133323755,12987302239154,1), (133493855,8086077410654,0), (133663955,3184852582154,1), (134004155,7394567967029,0), (135229500,11243870871628,0), (135535055,5320039636154,0),
  (136080000,1720451341003,0), (136930500,6209196852253,0), (137406155,7455226690154,1), (138631500,1174522832878,1), (139787555,8898904300529,0), (140127755,13108619685404,0), (141318455,6824375969654,1), (142033500,5117339836003,1),
  (142509155,540132253904,1), (142884000,9606085347253,0), (143529755,13169278408529,1), (143734500,82665816628,0), (143869955,3366828751529,1), (144210155,7576544136404,0), (144380255,2675319307904,0), (144585000,4571411327878,1),
  (144720455,6885034692779,1), (145060655,11094750077654,0), (145230755,6193525249154,0), (145435500,9060156839128,1), (145741055,5502015805529,0), (146286000,13548902350378,1), (146761655,4118996918279,1), (146931755,13229937131654,0),
  (147136500,4025482819753,0), (147987000,8514228331003,1), (148462655,11155408800779,0), (148837500,13002973842253,1), (149143055,5562674528654,0), (149688000,3479554311628,1), (149823455,13982105298404,0), (150163655,4179655641404,0),
  (150538500,7968299822878,1), (151184255,2796636754154,0), (151354355,11907576967529,1), (152239500,2933625803503,0), (152885255,9833048636654,1), (153090000,7422371314753,1), (153395555,9141539193029,0), (153940500,11911116826003,0),
  (154586255,2857295477279,1), (154756355,11968235690654,0), (154791000,2387697295378,1), (156492000,11365188317878,0), (156797555,9202197916154,0), (157648055,12720403857404,1), (159178955,10645875526529,0), (159519155,843425869529,0),
  (159894000,1295840279128,0), (160744500,5784585790378,1), (161390255,2978612923529,0), (161595000,10273331301628,0), (161730455,7188328308404,0), (162070655,11398043693279,1), (162240755,6496818864779,0), (162445500,749911771003,0),
  (162580955,10706534249654,0), (163261355,5113799977529,0), (163601555,9323515362404,1), (164146500,9727402793503,0), (164452055,12841721303654,1), (164997000,203983262878,1), (165302555,2347762203029,0), (165642755,6557477587904,0),
  (165847500,4692728774128,0), (166323155,964743315779,1), (166698000,9181474285378,0), (166833455,273233872154,1), (167173655,4482949257029,0), (167513855,8692664641904,0), (167548500,13670219796628,0), (168024155,8001155198279,1),
  (168399000,4146800266003,0), (169044755,6618136311029,0), (169214855,1716911482529,1), (169249500,8635545777253,1), (169384955,10827851695904,1), (170100000,13124291288503,0), (170745755,13654548193529,0), (170950500,3600871757878,0),
  (171426155,8061813921404,0), (171801000,8089617269128,1), (172651500,12578362780378,1), (174828155,8122472644529,0), (175508555,2529738372404,0), (175848755,6739453757279,1), (176904000,6997760252878,0), (177379655,4664925426404,1),
  (179250755,6800112480404,1), (179931155,1207378208279,1), (180101255,10318318421654,0), (180781655,4725584149529,1), (181121855,8935299534404,1), (181156500,1417157725378,1), (181462055,13145014919279,1), (182007000,5905903236628,1),
  (182652755,6860771203529,1), (182857500,10394648747878,0), (183503255,10378977144779,0), (183673355,5477752316279,1), (183708000,871229217253,0), (184013555,9687467701154,1), (184693955,4094733429029,0), (184864055,13205673642404,0),
  (185034155,8304448813904,0), (185374355,12514164198779,0), (185884655,11822654755154,1), (186259500,325300709128,0), (187075355,5538411039404,0), (187245455,637186210904,1), (187960500,9302791731628,1), (188266055,13266332365529,1),
  (188606255,3463882708529,0), (188811000,13791537242878,1), (189116555,2772373264904,0), (189286655,11883313478279,0), (189661500,4268117712253,1), (190307255,10500294591029,1), (190477355,5599069762529,0), (190512000,8756863223503,0),
  (190647455,697844934029,1), (190987655,4907560318904,0), (192213000,3722189204128,0), (192688655,11943972201404,0), (193369055,6351237929279,0), (193914000,12699680226628,0), (194049455,758503657154,1), (194559755,66994213529,0),
  (195240155,8486424983279,0), (195615000,7665006207253,0), (196260755,7103406096029,0), (196465500,12153751718503,0)])
private lemma orb4_ok : OrbitValid orb4 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb5 : Orbit := (14012165041875, 1387014140909, [
  (135455,6642272020537,1), (1836455,7612811590537,0), (1871100,3522201194909,0), (2041200,12633141408284,0), (2211300,7731916579784,0), (2686955,8098081375537,0), (3231900,6348897692534,0), (3537455,8583351160537,0),
  (3572100,10558613077409,0), (3742200,5657388248909,1), (5238455,9553890730537,0), (5613300,7792575302909,0), (5783400,2891350474409,1), (6088955,10039160515537,1), (6939455,10524430300537,1), (7789955,11009700085537,0),
  (8164800,4335028084784,0), (8640455,11494969870537,1), (9490955,11980239655537,1), (10716300,877480866659,1), (11191955,12950779225537,0), (11566800,4395686807909,0), (12042455,13436049010537,0), (12247200,12815117577659,0),
  (12587400,3012667920659,1), (13437900,6530873861909,0), (13743455,394423538662,1), (14458500,5147854974659,0), (14593955,879693323662,1), (15444455,1364963108662,1), (15819300,7974551472284,1), (16159500,12184266857159,1),
  (16294955,1850232893662,0), (16669800,11492757413534,1), (17690400,10109738526284,0), (17860500,5208513697784,1), (17995955,2820772463662,1), (19391400,3133985366909,1), (19696955,3791312033662,1), (19901700,2442475923284,1),
  (20071800,11553416136659,1), (20241900,6652191308159,0), (20547455,4276581818662,1), (21092400,10170397249409,0), (21262500,5269172420909,1), (21397955,4761851603662,1), (21432600,367947592409,1), (21772800,4577662977284,0),
  (21942900,13688603190659,1), (23098955,5732391173662,1), (23303700,2503134646409,0), (23473800,11614074859784,1), (23643900,6712850031284,1), (23949455,6217660958662,1), (24664500,5329831144034,0), (24799955,6702930743662,0),
  (24834600,428606315534,0), (25004700,9539546528909,1), (26025300,8156527641659,0), (26500955,7673470313662,0), (27045900,6773508754409,1), (27351455,8158740098662,1), (28201955,8644009883662,1), (28576800,4698980423534,0),
  (29052455,9129279668662,1), (29902955,9614549453662,0), (30107700,2624452092659,0), (31298400,10352373418784,1), (31603955,10585089023662,0), (32148900,13870579360034,1), (32454455,11070358808662,0), (32829300,8277845087909,0),
  (33339600,7586335644284,0), (34020000,1993601372159,1), (34155455,12040898378662,0), (34530300,1302091928534,0), (35550900,13931238083159,1), (37251900,6955484923784,0), (37557455,13981977518662,1), (37592100,11165200308659,1),
  (38407955,455082261787,1), (38952900,13991896806284,1), (39258455,940352046787,1), (39293100,4189447149284,1), (39463200,13300387362659,1), (39633300,8399162534159,1), (39973500,12608877919034,1), (40108955,1425621831787,1),
  (40313700,2806428262034,1), (40959455,1910891616787,1), (41334300,1423409374784,1), (41809955,2396161401787,1), (42660455,2881431186787,1), (43375500,12669536642159,0), (43510955,3366700971787,0), (43885800,11978027198534,1),
  (44361455,3851970756787,0), (44906400,10595008311284,0), (45211955,4337240541787,0), (46912955,5307780111787,1), (47287800,12038685921659,0), (47763455,5793049896787,0), (47968200,6445951649534,1), (48478500,5754442205909,0),
  (48988800,5062932762284,1), (49158900,161707933784,0), (50179500,12790854088409,0), (50314955,7248859251787,1), (50689800,12099344644784,1), (51165455,7734129036787,0), (51200100,11407835201159,0), (51540300,1605385544159,0),
  (52015955,8219398821787,1), (52390800,5123591485409,1), (53581500,12851512811534,0), (53751600,7950287983034,0), (53921700,3049063154534,1), (55112400,10776984480659,1), (55417955,10160477961787,0), (55452600,974534823659,0),
  (55792800,5184250208534,0), (56268455,10645747746787,1), (56983500,12912171534659,1), (57118955,11131017531787,1), (57153600,8010946706159,0), (57323700,3109721877659,1), (57834000,2418212434034,1), (57969455,11616287316787,0),
  (58174200,6627927818909,1), (58514400,10837643203784,0), (58819955,12101557101787,0), (59194800,5244908931659,1), (59670455,12586826886787,1), (59875200,13664339701409,1), (60555600,8071605429284,1), (60895800,12281320814159,0),
  (62221955,30471199912,1), (62766900,404342826284,0), (63922955,1001010769912,0), (64297800,12341979537284,1), (64773455,1486280554912,1), (65488500,6057735821534,1), (65623955,1971550339912,0), (65828700,10267451206409,0),
  (66168900,465001549409,1), (66474455,2456820124912,1), (67019400,3983207490659,0), (67529700,3291698047034,0), (68175455,3427359694912,0), (69025955,3912629479912,1), (69060600,1217169716159,1), (69741000,9636600485909,1),
  (69876455,4397899264912,0), (70726955,4883169049912,1), (71442000,2660847326534,1), (71577455,5368438834912,1), (71782200,6870562711409,0), (71952300,1969337882909,1), (72972900,586318995659,1), (73313100,4796034380534,1),
  (73653300,9005749765409,0), (73823400,4104524936909,1), (74128955,6824248189912,0), (74333700,3413015493284,1), (74673900,7622730878159,0), (74844000,2721506049659,0), (74979455,7309517974912,0), (75184200,6931221434534,0),
  (76034700,10449427375784,0), (76680455,8280057544912,0), (76885200,13967633317034,0), (77530955,8765327329912,1), (78381455,9250597114912,0), (78416100,11893104986159,1), (78586200,6991880157659,0), (79096500,6300370714034,1),
  (79231955,9735866899912,0), (80082455,10221136684912,1), (80932955,10706406469912,0), (81988200,7052538880784,0), (82158300,2151314052284,0), (84199500,13397441319659,1), (84334955,12647485609912,0), (84879900,7804707047534,1),
  (85185455,13132755394912,0), (86035955,13618025179912,1), (87261300,9248384657909,0), (87601500,13458100042784,1), (87736955,576399708037,0), (88111800,12766590599159,0), (88792200,7173856327034,1), (89437955,1546939278037,0),
  (89472600,1581122054909,0), (89812800,5790837439784,0), (90833400,4407818552534,1), (91138955,2517478848037,1), (91173600,8617533937409,0), (92194200,7234515050159,0), (92839955,3488018418037,1), (92874600,1641780778034,1),
  (93044700,10752720991409,1), (93384900,950271334409,1), (93690455,3973288203037,1), (93895200,258761890784,0), (94235400,4468477275659,1), (94540955,4458557988037,1), (95596200,7295173773284,0), (96106500,6603664329659,1),
  (96241955,5429097558037,1), (96616800,5912154886034,0), (97467300,9430360827284,0), (97637400,4529135998784,1), (97942955,6399637128037,0), (98487900,8047341940034,0), (98793455,6884906913037,0), (99848700,10874038437659,0),
  (100494455,7855446483037,0), (100869300,9491019550409,1), (101209500,13700734935284,1), (101344955,8340716268037,1), (101549700,3898285278284,1), (102060000,3206775834659,0), (102195455,8825986053037,0), (102740400,11626206604409,1),
  (103045955,9311255838037,0), (103250700,10934697160784,1), (103896455,9796525623037,0), (104271300,9551678273534,0), (104746955,10281795408037,0), (104781600,8860168829909,0), (105462000,3267434557784,1), (105597455,10767065193037,1),
  (105972300,2575925114159,1), (106447955,11252334978037,0), (106992900,1192906226909,0), (107298455,11737604763037,1), (108999455,12708144333037,0), (110054700,11056014607034,0), (110565000,10364505163409,1), (110700455,13678683903037,1),
  (110735100,5463280334909,1), (110905200,562055506409,1), (111245400,4771770891284,0), (111415500,13882711104659,1), (112401455,637058431162,0), (112946400,11808182773784,0), (113251955,1122328216162,0), (114102455,1607598001162,0),
  (114307200,622714229534,1), (114817500,13943369827784,0), (114952955,2092867786162,1), (115327800,13251860384159,1), (115497900,8350635555659,1), (115803455,2578137571162,1), (116348400,11868841496909,1), (116653955,3063407356162,1),
  (117709200,683372952659,1), (117879300,9794313166034,0), (119070000,3510069450284,0), (119205455,4519216711162,1), (119410200,7719784835159,1), (119750400,11929500220034,1), (119920500,7028275391534,0), (120055955,5004486496162,0),
  (120430800,6336765947909,1), (120906455,5489756281162,1), (121451400,4953747060659,1), (121621500,52522232159,0), (121756955,5975026066162,0), (122607455,6460295851162,1), (122642100,12681668386784,1), (123457955,6945565636162,1),
  (123832800,6397424671034,1), (124513200,804690398909,0), (126859955,8886644776162,0), (127710455,9371914561162,1), (127915200,865349122034,1), (128255400,5075064506909,0), (128560955,9857184346162,1), (128765700,4383555063284,0),
  (128935800,13494495276659,0), (129276000,3692045619659,0), (129956400,12111476389409,0), (130261955,10827723916162,1), (130636800,6518742117284,1), (130806900,1617517288784,1), (131112455,11312993701162,0), (131317200,926007845159,1),
  (131827500,234498401534,0), (131962955,11798263486162,0), (132167700,4444213786409,1), (132337800,13555153999784,1), (132678000,3752704342784,1), (132813455,12283533271162,1), (133188300,3061194899159,0), (133358400,12172135112534,1),
  (133663955,12768803056162,1), (134514455,13254072841162,0), (135364955,13739342626162,0), (135739800,13615812722909,0), (136215455,212447369287,0), (137065955,697717154287,0), (137270700,11541284392034,1), (137610900,1738834735034,1),
  (137781000,10849774948409,0), (137916455,1182986939287,0), (138461400,5257040676284,1), (138971700,4565531232659,0), (139311900,8775246617534,1), (139617455,2153526509287,1), (139992300,3182512345409,1), (140502600,2491002901784,1),
  (142168955,3609335864287,0), (143019455,4094605649287,0), (143054100,13045620725534,0), (143224200,8144395897034,1), (144720455,5065145219287,0), (144755100,6069867566159,1), (144925200,1168642737659,1), (145095300,10279582951034,1),
  (145570955,5550415004287,0), (145775700,4686848678909,1), (146115900,8896564063784,0), (146421455,6035684789287,0), (146456100,13106279448659,0), (146796300,3303829791659,1), (147136500,7513545176534,1), (147816900,1920810904409,1),
  (148122455,7006224359287,1), (148327200,1229301460784,1), (148497300,10340241674159,1), (148972955,7491494144287,1), (149688000,4055997958409,1), (149823455,7976763929287,0), (149858100,13166938171784,1), (150028200,8265713343284,0),
  (150538500,7574203899659,1), (150673955,8462033714287,0), (151048800,6882694456034,0), (152374955,9432573284287,0), (153225455,9917843069287,1), (153430200,8326372066409,1), (153600300,3425147237909,1), (154075955,10403112854287,0),
  (154791000,11153068564034,0), (154926455,10888382639287,1), (155131200,1350618907034,0), (156151800,13979765061659,0), (156321900,9078540233159,0), (156627455,11858922209287,0), (157172400,12596746174409,0), (157342500,7695521345909,1),
  (157477955,12344191994287,0), (158022900,2102787073784,0), (158363100,6312502458659,1), (158703300,10522217843534,1), (160234200,8447689512659,1), (160879955,273106092412,1), (160914600,2854955240534,1), (161254800,7064670625409,1),
  (162275400,5681651738159,1), (162580955,1243645662412,0), (162615600,9891367123034,1), (162785700,4990142294534,1), (163125900,9199857679409,0), (163976400,12718063620659,0), (164281955,2214185232412,0), (164656800,7125329348534,0),
  (165132455,2699455017412,1), (165337200,1532595076409,1), (165677400,5742310461284,0), (165982955,3184724802412,1), (166833455,3669994587412,1), (167038200,8569006958909,0), (167888700,12087212900159,1), (168534455,4640534157412,1),
  (169384955,5125803942412,0), (169759800,210234912284,0), (170235455,5611073727412,0), (171085955,6096343512412,0), (171460800,7246646794784,1), (171936455,6581613297412,0), (172311300,10764852736034,1), (172651500,962403079034,1),
  (172786955,7066883082412,1), (174012300,3789099576659,0), (174182400,12900039790034,0), (174487955,8037422652412,1), (175203000,11517020902784,0), (175338455,8522692437412,0), (175713300,10825511459159,1), (176188955,9007962222412,0),
  (177039455,9493232007412,0), (177414300,3849758299784,1), (178434900,2466739412534,1), (178605000,11577679625909,1), (178740455,10463771577412,0), (178945200,1775229968909,1), (180646200,8811641851409,0), (181291955,11919580932412,1),
  (182007000,11638338349034,1), (182142455,12404850717412,1), (182347200,1835888692034,1), (182687400,6045604076909,1), (183197700,5354094633284,0), (183537900,9563810018159,0), (183843455,13375390287412,1), (184693955,13860660072412,0),
  (185544455,333764815537,0), (185579100,6797772243659,0), (185749200,1896547415159,0), (186259500,1205037971534,0), (186394955,819034600537,1), (186769800,513528527909,1), (187245455,1304304385537,0), (188095955,1789574170537,0),
  (188946455,2274843955537,0), (189151200,1957206138284,1), (189321300,11068146351659,1), (190512000,4783902635909,0), (190647455,3245383525537,0), (190852200,8993618020784,1), (191192400,13203333405659,1), (191362500,8302108577159,0),
  (192042900,2709374305034,1), (192348455,4215923095537,0), (192893400,6227580246284,1), (193063500,1326355417784,0), (193198955,4701192880537,0), (193573800,634845974159,1), (193743900,9745786187534,1), (194424300,4153051915409,0),
  (194764500,8362767300284,0), (194899955,5671732450537,0), (195274800,7671257856659,0), (196465500,1387014140909,0)])
private lemma orb5_ok : OrbitValid orb5 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb6 : Orbit := (126109485376875, 51668873506142, [
  (2857055,4481082832081,1), (7449755,56562662507206,0), (7654500,102986153269892,0), (12042455,108644242182331,1), (15309000,28193947656767,0), (16635155,34616336480581,0), (22963500,79511227420517,0), (25820555,12670010453956,1),
  (30413255,64751590129081,0), (30618000,4719021807392,1), (44191355,94886843777581,1), (45927000,107353581334892,1), (48784055,20858938075831,0), (53376755,72940517750956,0), (53581500,32561375721767,0), (57969455,125022097426081,1),
  (62562155,50994191724331,1), (71747555,29047865697706,0), (76545000,60403729636142,1), (84199500,111721009399892,1), (85525655,59183119346206,1), (90118355,111264699021331,1), (91854000,36928803786767,1), (99508500,88246083550517,1),
  (103896455,15290467292956,1), (108489155,67372046968081,1), (114817500,64771157701142,1), (117674555,45425720941456,0), (122472000,116088437464892,0), (126859955,23479394914831,1), (130126500,41296231851767,1), (137781000,92613511615517,0),
  (140638055,53614648563331,1), (149823455,31668322536706,1), (153090000,69138585766142,0), (160744500,120455865529892,1), (163601555,61803576185206,1), (168194255,113885155860331,0), (168399000,45663659916767,1), (176053500,96980939680517,1),
  (177379655,91938829833706,0), (183708000,22188734067392,0), (191362500,73506013831142,0), (200343155,100127757455581,0), (204935855,26099851753831,0), (206671500,50031087981767,1), (214121255,4153525727206,0), (218713955,56235105402331,0),
  (221980500,26556162132392,0), (237289500,3081236283017,1), (241677455,64424033024206,0), (244944000,54398516046767,1), (246270155,116505612699331,1), (252598500,105715795810517,1), (255455555,94559286672706,0), (260048255,20531380970956,0),
  (260253000,30923590197392,0), (264640955,72612960646081,0), (267907500,82240869961142,0), (269233655,124694540321206,0), (273826355,50666634619456,0), (275562000,7448664348017,0), (278419055,102748214294581,1), (283216500,58765944111767,0),
  (287604455,80801888267956,1), (298525500,35291018262392,1), (301382555,110937141916456,0), (305975255,36909236214706,0), (313834500,11816092413017,0), (321489000,63133372176767,0), (324346055,119126069538331,0), (329143500,114450651940517,1),
  (333531455,97179743511706,1), (336798000,39658446327392,0), (338124155,23151837809956,1), (344452500,90975726091142,1), (352107000,16183520478017,0), (359761500,67500800241767,0), (365680355,83422345106956,0), (367416000,118818080005517,0),
  (370273055,9394439405206,0), (375070500,44025874392392,0), (379458455,113557598755456,0), (382725000,95343154156142,1), (393236555,17583367027081,1), (397829255,69664946702206,0), (402421955,121746526377331,1), (407014655,47718620675581,1),
  (420792755,77853874324081,0), (420997500,99710582221142,1), (428652000,24918376608017,1), (429978155,55907548297456,0), (436306500,76235656371767,1), (439163555,33961222270831,1), (443756255,86042801945956,0), (443961000,1443450758642,0),
  (448348955,12014896244206,1), (452941655,64096475919331,1), (462127055,42150149892706,0), (466719755,94231729567831,1), (471312455,20203823866081,0), (482233500,5810878823642,1), (485090555,50339077514581,1), (489888000,57128158587392,1),
  (494275955,28392751487956,0), (497542500,108445438351142,1), (512646755,110609584811581,1), (520506000,10178306888642,1), (521832155,88663258784956,0), (526424855,14635353083206,1), (535815000,112812866416142,0), (540202955,44770606731706,0),
  (543469500,38020660803017,0), (551124000,89337940566767,0), (553981055,74905860380206,1), (558573755,877954678456,0), (558778500,14545734953642,0), (566433000,65863014717392,1), (567759155,105041114028706,0), (572351855,31013208326956,0),
  (574087500,117180294481142,1), (581537255,9066882300331,0), (581742000,42388088868017,1), (586129955,61148461975456,1), (589396500,93705368631767,0), (590722655,113230041650581,1), (595315355,39202135948831,0), (597051000,18913163018642,0),
  (599908055,91283715623956,0), (604500755,17255809922206,0), (604705500,70230442782392,0), (613686155,121418969272456,1), (618278855,47391063570706,0), (622871555,99472643245831,1), (627464255,25444737544081,1), (632056955,77526317219206,0),
  (635323500,23280591083642,1), (636649655,3498411517456,1), (642978000,74597870847392,0), (645835055,107661570867706,0), (650427755,33633665165956,1), (650632500,125915150611142,0), (655020455,85715244841081,1), (658287000,51122944998017,0),
  (659613155,11687339139331,0), (665941500,102440224761767,0), (668798555,115850498489581,1), (673596000,27648019148642,0), (681250500,78965298912392,0), (682576655,19876266761206,0), (688905000,4173093299267,1), (691762055,124039426111456,1),
  (696354755,50011520409706,0), (696559500,55490373063017,1), (700947455,102093100084831,0), (704214000,106807652826767,1), (705540155,28065194383081,1), (711868500,32015447213642,0), (719318255,58200448031581,1), (727177500,8540521364267,1),
  (728503655,36254122004956,0), (734832000,59857801128017,1), (737689055,14307795978331,0), (742281755,66389375653456,1), (742486500,111175080891767,0), (746874455,118470955328581,0), (750141000,36382875278642,0), (751467155,44443049626831,0),
  (757795500,87700155042392,1), (760652555,22496723600206,1), (765450000,12907949429267,0), (773104500,64225229193017,0), (774430655,52631977248706,0), (792801455,8739325195456,0), (796068000,92067583107392,0), (797394155,60820904870581,1),
  (803722500,17275377494267,1), (806579555,38874578843956,1), (811172255,90956158519081,1), (811377000,68592657258017,1), (815764955,16928252817331,1), (819031500,119909937021767,0), (826686000,45117731408642,1), (829543055,47063506465831,1),
  (834340500,96435011172392,0), (847913855,3170854412581,0), (849649500,72960085323017,0), (857099255,107334013762831,0), (857304000,124277365086767,0), (861691955,33306108061081,0), (872613000,100802439237392,0), (880062755,115522941384706,0),
  (880267500,26010233624267,0), (887922000,77327513388017,1), (893840855,19548709656331,1), (895576500,2535307774892,1), (903026255,123711869006581,0), (903231000,53852587538642,1), (910885500,105169867302392,0), (912211655,101765542979956,1),
  (918540000,30377661689267,0), (921397055,79819216953331,1), (930582455,57872890926706,1), (933849000,6902735839892,0), (935175155,109954470601831,0), (939767855,35926564900081,1), (944360555,88008144575206,1), (948953255,13980238873456,0),
  (953545955,66061818548581,1), (958138655,118143398223706,0), (964467000,86062369518017,0), (967324055,96197072197081,1), (971916755,22169166495331,0), (976509455,74250746170456,1), (979776000,62587443668642,0), (981102155,222840468706,1),
  (990287555,104385999818956,0), (994880255,30358094117206,0), (995085000,39112517819267,1), (1008658355,60493347765706,0), (1010394000,15637591969892,0), (1013251055,112574927440831,1), (1018048500,66954871733642,1), (1025703000,118272151497392,1),
  (1027029155,16600695712456,0), (1036214555,120763855062706,0), (1040807255,46735949360956,0), (1041012000,94797225648017,0), (1048666500,20005020034892,1), (1049992655,24789623334331,0), (1056321000,71322299798642,1), (1059178055,2843297307706,0),
  (1063770755,54924876982831,1), (1063975500,122639579562392,0), (1068363455,107006456657956,0), (1072956155,32978550956206,1), (1077548855,85060130631331,1), (1079284500,99164653713017,1), (1086734255,63113804604706,0), (1086939000,24372448099892,0),
  (1094593500,75689727863642,0), (1095919655,41167478578081,0), (1105105055,19221152551456,1), (1114290455,123384311901706,1), (1118883155,49356406199956,1), (1125211500,28739876164892,1), (1128068555,27410080173331,1), (1132866000,80057155928642,1),
  (1137253955,5463754146706,1), (1140520500,5264950315517,1), (1141846655,57545333821831,0), (1148175000,56582230079267,0), (1155624755,87680587470331,1), (1155829500,107899509843017,0), (1164810155,65734261443706,0), (1169402855,117815841118831,1),
  (1171138500,84424583993642,1), (1173995555,43787935417081,0), (1178588255,95869515092206,1), (1178793000,9632378380517,1), (1183180955,21841609390456,1), (1186447500,60949658144267,0), (1201551755,104058442714081,0), (1201756500,37474732294892,0),
  (1206144455,30030537012331,0), (1215329855,8084210985706,0), (1217065500,13999806445517,0), (1224515255,112247370335956,0), (1224720000,65317086209267,1), (1229107955,38219464634206,1), (1232374500,116634365973017,1), (1233700655,90301044309331,1),
  (1240029000,41842160359892,0), (1242886055,68354718282706,1), (1255338000,18367234510517,0), (1261256855,24462066229456,0), (1262992500,69684514274267,0), (1270442255,2515740202831,1), (1275034955,54597319877956,0), (1285956000,97526868188642,0),
  (1288813055,84732573526456,0), (1293405755,10704667824706,1), (1293610500,22734662575517,1), (1301265000,74051942339267,0), (1302591155,114867827174956,0), (1308919500,125369222103017,0), (1324228500,101894296253642,1), (1325554655,123056754796831,0),
  (1330147355,49028849095081,0), (1331883000,27102090640517,0), (1334740055,101110428770206,0), (1339332755,27082523068456,1), (1339537500,78419370404267,1), (1347192000,3627164791142,1), (1357703555,109299356392081,0), (1362501000,106261724318642,1),
  (1371481655,13325124663706,1), (1376074355,65406704338831,0), (1377810000,82786798469267,1), (1385259755,43460378312206,1), (1385464500,7994592856142,1), (1393119000,59311872619892,0), (1394445155,21514052285581,1), (1399037855,73595631960706,1),
  (1400773500,110629152383642,1), (1403630555,125677211635831,0), (1408223255,51649305934081,0), (1412815955,103730885609206,1), (1416082500,87154226534267,1), (1417408655,29702979907456,0), (1422001355,81784559582581,1), (1426594055,7756653880831,0),
  (1431186755,59838233555956,0), (1435779455,111919813231081,1), (1439046000,114996580448642,0), (1440372155,37891907529331,1), (1449557555,15945581502706,0), (1454150255,68027161177831,1), (1454355000,91521654599267,1), (1458742955,120108740852956,1),
  (1462009500,16729448986142,1), (1463335655,46080835151206,1), (1469664000,68046728749892,0), (1477318500,119364008513642,1), (1484973000,44571802900517,0), (1486299155,54269762773081,1), (1490891855,106351342448206,1), (1492627500,95889082664267,1),
  (1500282000,21096877051142,0), (1504669955,10377110719831,1), (1523245500,48939230965517,1), (1527633455,18566038341706,0), (1532226155,70647618016831,1), (1536818855,122729197691956,1), (1538554500,25464305116142,1), (1546209000,76781584879892,1),
  (1555189655,78836545638706,1), (1559782355,4808639936956,0), (1561518000,53306659030517,1), (1564375055,56890219612081,0), (1568967755,108971799287206,1), (1569172500,104623938794267,1), (1576827000,29831733181142,0), (1578153155,87025473260581,0),
  (1584481500,81149012944892,1), (1591931255,117160726909081,1), (1601116655,95214400882456,1), (1607445000,108991366859267,0), (1610302055,73268074855831,0), (1614894755,125349654530956,1), (1615099500,34199161246142,1), (1619487455,51321748829206,0),
  (1622754000,85516441009892,1), (1624080155,103403328504331,1), (1630408500,10724235396767,0), (1633265555,81457002477706,1), (1637858255,7429096775956,1), (1638063000,62041515160517,1), (1647043655,111592256126206,1), (1651636355,37564350424456,0),
  (1653372000,38566589311142,0), (1656229055,89645930099581,0), (1660821755,15618024397831,0), (1661026500,89883869074892,0), (1668681000,15091663461767,1), (1679192555,97834857721456,1), (1683785255,23806952019706,1), (1688377955,75888531694831,1),
  (1692970655,1860625993081,0), (1697563355,53942205668206,1), (1702156055,106023785343331,1), (1706748755,31995879641581,0), (1706953500,19459091526767,0), (1714608000,70776371290517,0), (1715934155,10049553614956,0), (1722262500,122093651054267,0),
  (1725119555,114212712965206,0), (1729917000,47301445441142,1), (1734304955,92266386938581,0), (1737571500,98618725204892,1), (1748083055,122401640587081,0), (1752675755,48373734885331,1), (1757268455,100455314560456,1), (1760535000,351593742392,0),
  (1768189500,51668873506142,1)])
private lemma orb6_ok : OrbitValid orb6 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb7 : Orbit := (126109485376875, 85537241186329, [
  (4387955,58613243603972,1), (4592700,36731232559954,1), (10511555,52826401417847,1), (12042455,19852319527097,1), (13778100,65228700684079,0), (18370800,16422692057704,0), (27351455,68439956750222,1), (28882355,35465874859472,1),
  (32148900,122223636932329,1), (36741600,73417628305954,1), (39598655,56866272377972,1), (41334300,24611619679579,0), (44191355,84053512082597,0), (45927000,101915096430079,1), (50519700,53109087803704,1), (56438555,72479827710347,0),
  (59705100,81606555927829,0), (71747555,121067464933472,1), (73483200,61298015425579,0), (78075900,12492006799204,0), (80932955,49332458965847,1), (83994755,109493780561222,0), (88587455,10571534888972,0), (90118355,103706938375097,1),
  (91854000,118292951673829,1), (94711055,4784692702847,0), (96446700,69486943047454,1), (97772855,64946014298222,0), (105427355,26185090221347,1), (105632100,97984411171579,1), (108489155,86346411816722,1), (113081855,113533651521347,1),
  (114817500,372393918829,1), (128595600,106173338793454,1), (132983555,63199043072222,1), (136045355,123360364667597,1), (137781000,8561321540704,1), (142168955,117573522481472,1), (146761655,18651276809222,1), (149823455,78812598404597,1),
  (151559100,114362266415329,1), (156151800,65556257788954,1), (159008855,7077592436972,1), (165132455,1290750250847,1), (165337200,94053725913079,0), (166663355,94426153736972,1), (174317855,55665229660097,1), (180441455,49878387473972,1),
  (188095955,11117463397097,0), (188300700,102242653534954,0), (192893400,53436644908579,1), (202078800,81934113032704,0), (204935855,26731018729472,0), (206671500,33128104406329,0), (207997655,86892340324847,1), (209528555,53918258434097,1),
  (217183055,15157334357222,1), (229635000,41317032028204,1), (232492055,63744971580347,0), (234227700,118620508778704,0), (237084755,90932211284972,0), (243413100,21008491525954,0), (248005800,98311968276454,1), (249331955,79358526912722,1),
  (252598500,49505959650079,1), (255455555,73571684726597,0), (257191200,699951023704,1), (258517355,7623520945097,1), (261783900,78003427774204,1), (266376600,29197419147829,1), (269233655,29023918463597,1), (273826355,56211158168222,1),
  (275562000,57694887271954,1), (284542655,77611555686722,0), (289340100,37386346769704,1), (293728055,5876549719097,1), (293932800,114689823520204,1), (301382555,93225111019097,0), (302913455,60251029128347,0), (307506155,87438268832972,1),
  (312303600,45575274391579,1), (313629755,81651426646847,0), (319753355,75864584460722,1), (321489000,74072742515704,0), (322815155,9916420679222,1), (326081700,25266733889329,1), (327407855,37103660383847,1), (330469655,97264981979222,0),
  (333531455,31316818197722,1), (338124155,58504057902347,0), (339655055,25529976011597,0), (342716855,85691297606972,1), (344247755,52717215716222,0), (345778655,19743133825472,1), (348840455,79904455420847,0), (350371355,46930373530097,1),
  (353637900,110759138261704,1), (358230600,61953129635329,1), (365680355,95518010753222,0), (367416000,90450597759454,1), (368742155,29569846971722,0), (377927555,83944326380972,0), (381194100,70142057257204,1), (385786800,21336048630829,1),
  (390379500,98639525381329,1), (394972200,49833516754954,0), (402421955,60796957636472,1), (408750300,29524976252704,0), (417935700,58022444376829,0), (427121100,86519912500954,0), (431713800,37713903874579,0), (434570855,124998150191972,1),
  (436306500,115017380625079,0), (440899200,66211371998704,1), (445287155,20289062333597,1), (450084600,94708840122829,1), (454677300,45902831496454,1), (459270000,123206308246954,0), (462127055,35902617665972,1), (468250655,30115775479847,1),
  (471312455,90277097075222,1), (473048100,102897767744704,0), (474374255,24328933293722,0), (480497855,18542091107597,1), (482233500,5285750491954,1), (485090555,45729330812222,0), (488152355,105890652407597,0), (492745055,6968406735347,1),
  (494275955,100103810221472,0), (495806855,67129728330722,0), (500399555,94316968035347,0), (500604300,62280686740204,1), (504992255,121504207739972,1), (506523155,88530125849222,0), (509789700,90778154864329,0), (511115855,115717365553847,1),
  (514382400,41972146237954,1), (518770355,76956441476972,0), (521832155,11008277695472,0), (528160500,21663605735704,0), (529486655,98356838995472,0), (537141155,59595914918597,1), (541938600,1355065233454,1), (546531300,78658541983954,0),
  (550919255,15048148655597,0), (553981055,75209470250972,1), (555716700,107156010108079,1), (558573755,102396709955597,1), (560309400,58350001481704,0), (563166455,3474464283347,1), (566228255,63635785878722,1), (569494800,86847469605829,1),
  (570820955,90823025583347,1), (574087500,38041460979454,1), (578680200,115344937729954,0), (580006355,19088019615722,1), (583272900,66538929103579,0), (587865600,17732920477204,1), (592458300,95036397227704,1), (601438955,61888814652722,1),
  (601643700,123533865351829,1), (606031655,89076054357347,1), (606236400,74727856725454,0), (607562555,56101972466597,1), (610829100,25921848099079,0), (615217055,17341048389722,0), (615421800,103225324849579,1), (620014500,54419316223204,1),
  (624402455,71715527798972,1), (624607200,5613307596829,0), (630526055,65928685612847,1), (633792600,34110775720954,0), (635118755,93115925317472,1), (638180555,27167761535972,1), (638385300,111414252471454,0), (642978000,62608243845079,0),
  (644304155,21380919349847,0), (645835055,114516322835972,1), (647365955,81542240945222,1), (647570700,13802235218704,0), (656551355,9807234977597,1), (656756100,42299703342829,1), (659613155,69968556572972,0), (662674955,4020392791472,1),
  (667267655,31207632496097,0), (670534200,21991162840579,0), (679719600,50488630964704,1), (682576655,79795269719222,0), (684312300,1682622338329,1), (687169355,106982509423847,1), (688905000,78986099088829,0), (691762055,8060263751597,0),
  (693497700,30180090462454,0), (707275800,9871549960204,0), (711663755,83835140679347,0), (713194655,50861058788597,1), (714725555,17886976897847,1), (716461200,38369018084329,0), (719318255,45074216602472,0), (723910955,72261456307097,1),
  (725646600,66866486208454,0), (726972755,6313292525597,0), (730239300,18060477582079,0), (731565455,33500532230222,0), (734832000,95363954332579,1), (737689055,27713690044097,0), (739424700,46557945706204,0), (740750855,87875011639472,1),
  (748610100,75055413830329,0), (762183455,4566321299597,1), (762388200,54746873328079,0), (766776155,31753561004222,1), (768307055,124888964490347,1), (779023355,20179876631972,0), (780759000,111741809576329,0), (783616055,47367116336597,1),
  (785146955,14393034445847,0), (785351700,62935800949954,1), (789739655,41580274150472,0), (791270555,8606192259722,1), (792801455,101741595745847,1), (794537100,91433269074079,0), (798925055,95954753559722,1), (799129800,42627260447704,1),
  (801986855,30006589778222,0), (803722500,119930737198204,0), (817295855,78594227001347,0), (817500600,99622196695954,0), (820357655,12646063219847,1), (823419455,72807384815222,1), (826481255,6859221033722,1), (828012155,99994624519847,0),
  (831073955,34046460738347,1), (835871400,30507647567329,1), (843321155,22472776366097,1), (845056800,59005115691454,0), (849649500,10199107065079,1), (868020300,67194043313329,0), (875470055,86673968921597,1), (881798400,46885502811079,1),
  (889248155,42126202658597,0), (890983800,75382970935204,0), (900169200,103880439059329,1), (909354600,6268421806579,1), (912211655,51952915804847,0), (916804355,79140155509472,0), (918540000,34765889930704,0), (919866155,13191991727972,0),
  (922927955,73353313323347,1), (923132700,112069366681204,0), (927520655,100540553027972,1), (927725400,63263358054829,0), (932318100,14457349428454,1), (936910800,91760826178954,1), (939767855,88966868655722,0), (941503500,42954817552579,0),
  (946096200,120258294303079,0), (950484155,110367266174222,0), (953545955,44419102392722,1), (955281600,22646277050329,1), (956607755,104580423988097,0), (959874300,99949753800829,1), (962731355,98793581801972,0), (964467000,51143745174454,1),
  (965793155,32845418020472,0), (968854955,93006739615847,0), (969059700,2337736548079,0), (973447655,120193979320472,0), (974978555,87219897429722,0), (978040355,21271733648222,0), (978245100,30835204672204,1), (982837800,108138681422704,1),
  (984163955,15484891462097,1), (987225755,75646213057472,0), (988756655,42672131166722,0), (993349355,69859370871347,1), (996615900,87830140920454,0), (1001208600,39024132294079,1), (1004065655,91259768389847,0), (1008658355,118447008094472,1),
  (1011720155,52498844312972,1), (1014986700,18715591791829,1), (1019374655,13737920236097,0), (1024172100,47213059915954,1), (1028764800,124516536666454,1), (1033152755,95299639349972,0), (1037950200,26904519413704,0), (1040807255,56538715273097,1),
  (1045399955,83725954977722,1), (1047135600,55401987537829,0), (1049992655,110913194682347,1), (1051728300,6595978911454,0), (1054585355,11990949010097,1), (1056321000,83899455661954,0), (1060913700,35093447035579,0), (1065506400,112396923786079,0),
  (1069894355,60578586233222,1), (1072956155,120739907828597,1), (1074691800,14784906533329,1), (1080610655,81978983751722,1), (1083877200,43282374657454,0), (1093062600,71779842781579,0), (1097450555,97592539084097,0), (1100512355,31644375302597,1),
  (1102248000,100277310905704,1), (1105105055,58831615007222,0), (1106840700,51471302279329,1), (1111228655,53044772821097,1), (1114290455,113206094416472,1), (1116026100,79968770403454,1), (1125211500,108466238527579,1), (1129804200,59660229901204,1),
  (1131130355,2710164371972,0), (1141846655,24110561890472,0), (1143377555,117245965376597,1), (1143582300,39351689398954,0), (1152767700,67849157523079,0), (1157360400,19043148896704,0), (1161953100,96346625647204,1), (1166545800,47540617020829,1),
  (1169402855,61124514741347,1), (1171138500,124844093771329,1), (1172464655,121285836336722,1), (1173995555,88311754445972,1), (1189509300,55729544642704,1), (1194102000,6923536016329,1), (1196959055,98138467592222,0), (1201551755,125325707296847,0),
  (1203287400,35421004140454,0), (1212472800,63918472264579,1), (1215329855,80777941033847,1), (1217065500,15112463638204,0), (1219922555,107965180738472,1), (1221658200,92415940388704,0), (1222984355,42017016956972,1), (1230638855,3256092880097,1),
  (1230843600,120913408512829,0), (1241355155,24656490398597,0), (1244416955,84817811993972,1), (1249214400,51798859384204,0), (1250540555,79030969807847,0), (1258195055,40270045730972,0), (1258399800,80296327508329,0), (1262992500,31490318881954,0),
  (1265849555,1509121654097,1), (1271973155,121831764844847,1), (1273504055,88857682954097,0), (1276770600,11181778379704,1), (1281363300,88485255130204,1), (1284220355,110258080472597,1), (1290548700,116982723254329,1), (1296467555,98684396100347,1),
  (1297998455,65710314209597,0), (1302591155,92897553914222,0), (1304122055,59923472023472,0), (1308714755,87110711728097,1), (1313512200,125171650876204,1), (1318104900,76365642249829,1), (1322492855,42562945465097,0), (1322697600,27559633623454,1),
  (1325554655,102724267060472,0), (1327290300,104863110373954,1), (1330147355,3802021388222,1), (1345661100,35748561245329,0), (1357703555,40815974239097,0), (1359439200,15440020743079,1), (1362296255,68003213943722,1), (1364031900,92743497493579,0),
  (1373217300,121240965617704,1), (1374543455,56429529571472,0), (1376074355,23455447680722,1), (1380667055,50642687385347,1), (1382402700,23628948364954,1), (1383728855,110804008980722,1), (1386995400,100932425115454,0), (1391383355,72043084903847,0),
  (1391588100,52126416489079,0), (1396180800,3320407862704,0), (1399037855,33282160826972,0), (1400773500,80623884613204,0), (1405161455,27495318640847,0), (1405366200,31817875986829,0), (1406692355,120630722126972,1), (1409958900,109121352737329,1),
  (1411285055,21708476454722,1), (1414551600,60315344110954,0), (1418939555,109057037754722,1), (1419144300,11509335484579,1), (1423737000,88812812235079,0), (1426594055,70296113677847,0), (1428124955,37322031787097,0), (1428329700,40006803608704,0),
  (1432717655,64509271491722,1), (1437515100,68504271732829,0), (1438841255,58722429305597,0), (1442107800,19698263106454,1), (1444964855,52935587119472,1), (1446700500,97001739856954,0), (1449557555,80122826824097,1), (1451088455,47148744933347,1),
  (1451293200,48195731230579,1), (1455681155,74335984637972,1), (1457212055,41361902747222,0), (1467928355,62762300265722,0), (1469459255,29788218374972,1), (1474256700,56384658852454,1), (1478849400,7578650226079,1), (1483237355,111349937488847,1),
  (1490891855,72589013411972,1), (1492627500,113379595100704,0), (1493953655,6640849630472,1), (1495484555,99776253116597,0), (1501608155,93989410930472,0), (1515591000,121568522722579,0), (1516917155,16467562776722,0), (1518448055,109602966262847,0),
  (1520183700,72762514096204,0), (1524776400,23956505469829,1), (1527633455,37867960295222,0), (1530695255,98029281890597,1), (1532226155,65055199999847,0), (1535287955,125216521595222,0), (1543147200,80951441718079,1), (1544473355,53481515627597,1),
  (1547739900,32145433091704,0), (1552127855,14720591550722,1), (1552332600,109448909842204,0), (1555189655,74881913146097,1), (1556925300,60642901215829,1), (1559782355,102069152850722,0), (1566110700,89140369339954,0), (1570498655,123469550369222,1),
  (1579684055,51734544401597,0), (1579888800,68831828837704,1), (1582745855,111895865996972,0), (1589074200,97329296961829,0), (1593462155,7186778138597,0), (1594993055,100322181624722,1), (1598259600,125826765085954,0), (1599585755,1399935952472,1),
  (1602647555,61561257547847,1), (1602852300,77020756459579,1), (1605709355,121722579143222,1), (1607445000,28214747833204,0), (1611832955,115935736957097,0), (1612037700,105518224583704,0), (1616425655,17013491284847,1), (1619487455,77174812880222,0),
  (1621018355,44200730989472,0), (1621223100,7906207330954,0), (1625815800,85209684081454,1), (1627141955,38413888803347,1), (1628672855,5439806912597,0), (1630203755,98575210398722,0), (1635001200,113707152205579,0), (1636327355,92788368212597,1),
  (1639593900,64901143579204,0), (1644186600,16095134952829,1), (1648779300,93398611703329,0), (1651636355,15266520058847,1), (1656229055,42453759763472,1), (1667150100,24284062574704,0), (1671742800,101587539325204,1), (1676130755,118228636691222,1),
  (1676335500,52781530698829,0), (1679192555,52280472909722,1), (1680928200,3975522072454,1), (1683785255,79467712614347,1), (1685520900,81278998822954,0), (1690113600,32472990196579,1), (1691439755,40706788537472,1), (1692970655,7732706646722,0),
  (1694706300,109776466947079,1), (1702156055,62107186055972,0), (1703891700,12164449694329,0), (1705217855,122268507651347,0), (1713077100,40661917818454,0), (1722262500,69159385942579,1), (1723588655,104907981092972,0), (1726650455,38959817311472,0),
  (1731243155,66147057016097,1), (1736040600,48850845440329,0), (1740428555,120521536425347,1), (1740633300,44836813954,1), (1745226000,77348313564454,0), (1748083055,81760612348472,0), (1754206655,75973770162347,0), (1755737555,42999688271597,1),
  (1757268455,10025606380847,0), (1759004100,57039773062204,1), (1760330255,70186927976222,0), (1763596800,8233764435829,1), (1768189500,85537241186329,0)])
private lemma orb7_ok : OrbitValid orb7 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb8 : Orbit := (3233576548125, 2411227380214, [
  (1020600,482279984839,1), (3572100,510276318589,1), (6123600,538272652339,0), (11226600,594265319839,0), (12042455,338192699027,0), (13267800,3203523625339,0), (14798700,1926890806339,0), (15614555,1592428451027,1),
  (17860500,2607201716464,0), (18370800,25939744714,1), (21432600,706250654839,0), (22758755,867323406902,1), (23984100,734246988589,0), (26330855,2121559158902,1), (26535600,762243322339,1), (27556200,2066872475089,1),
  (29902955,142218362777,1), (33169500,2775179718964,1), (33475055,1396454114777,1), (37047155,2650689866777,1), (40313700,2206854143839,1), (40619255,671349070652,0), (40824000,2859168720214,1), (43375500,2887165053964,1),
  (44191355,1925584822652,0), (47763455,3179820574652,1), (48988800,361895749714,0), (51335555,1200479778527,0), (52050600,1042206659839,1), (53071200,2346835812589,0), (54091800,417888417214,1), (54907655,2454715530527,0),
  (62051855,1729610486402,1), (63277200,2458821147589,0), (63787500,3111135723964,1), (64297800,529873752214,0), (65623955,2983846238402,1), (68890500,3167128391464,1), (69196055,1004505442277,1), (71952300,613862753464,0),
  (72462600,1266177329839,1), (72768155,2258741194277,1), (74503800,641859087214,0), (75014100,1294173663589,0), (77055300,669855420964,0), (77565600,1322169997339,1), (78586200,2626799150089,1), (79606800,697851754714,1),
  (79912355,1533636150152,0), (83484455,2787871902152,1), (83689200,2682791817589,0), (84709800,753844422214,1), (85730400,2058473574964,0), (87056555,808531106027,1), (90323100,1462151666089,0), (90628655,2062766858027,1),
  (90833400,2114466242464,0), (92874600,1490147999839,1), (94200755,83426061902,1), (94405500,213515180839,1), (96446700,2822773486339,1), (97467300,893826090964,0), (97772855,1337661813902,1), (101344955,2591897565902,1),
  (102570300,949818758464,0), (105632100,1630129668589,1), (107163000,353496849589,1), (107673300,1005811425964,0), (108183600,1658126002339,0), (108489155,1866792521777,0), (112061255,3121028273777,0), (115633355,1141687477652,1),
  (116858700,3046744156339,0), (117879300,1117796760964,0), (121961700,3102736823839,1), (122472000,521474852089,1), (122777555,416582433527,1), (122982300,1173789428464,1), (125023500,549471185839,0), (125533800,1201785762214,1),
  (126349655,1670818185527,0), (128595600,1882096672339,0), (129921755,2925053937527,1), (131147100,1910093006089,0), (133493855,945713141402,1), (137065955,2199948893402,0), (137270700,37138278214,0), (137781000,689452854589,1),
  (138291300,1341767430964,1), (139311900,2646396583714,1), (140332500,717449188339,1), (140638055,220608097277,1), (140842800,1369763764714,1), (142373700,93130945714,0), (144414900,2702389251214,1), (147782255,2729079601277,0),
  (149517900,2758381918714,0), (150028200,177119946964,1), (151354355,749738805152,1), (154926455,2003974557152,1), (156151800,1537741767214,1), (156662100,2190056343589,0), (157172400,2842370919964,1), (158498555,24633761027,0),
  (161254800,1593734434714,1), (161765100,2246049011089,1), (162070655,1278869513027,1), (165642755,2533105265027,1), (165847500,997412525839,1), (166868100,2302041678589,1), (170440200,401090616964,1), (170950500,1053405193339,1),
  (171460800,1705719769714,0), (174012300,1733716103464,1), (176359055,3062235972902,1), (179931155,1082895176777,1), (181666800,1817705104714,1), (182687400,3122334257464,0), (183503255,2337130928777,0), (184218300,1845701438464,1),
  (186769800,1873697772214,1), (187075355,357790132652,0), (187280100,2526012348589,0), (190647455,1612025884652,1), (191362500,1277375863339,0), (192893400,743044339,0), (194219555,2866261636652,1), (195955200,681053954464,0),
  (197791655,886920840527,0), (197996400,56735711839,0), (201058200,737046621964,1), (201363755,2141156592527,1), (203609700,765042955714,0), (204935855,161815796402,1), (208507955,1416051548402,1), (209733300,2125664775964,1),
  (211264200,849031956964,1), (212080055,2670287300402,1), (212795100,2805975686089,1), (213815700,877028290714,0), (215652155,690946504277,1), (218918700,933020958214,1), (219224255,1945182256277,1), (222796355,3199418008277,0),
  (224021700,989013625714,0), (224532000,1641328202089,0), (226368455,1220077212152,1), (227593800,2321639112214,0), (229940555,2474312964152,1), (233512655,494972168027,1), (235248300,2405628113464,0), (235758600,3057942689839,0),
  (238310100,3085939023589,0), (239330700,1156991628214,1), (241882200,1184987961964,1), (244228955,1024102875902,1), (245454300,2517613448464,0), (246474900,588666053089,0), (247801055,2278338627902,1), (251373155,298997831777,0),
  (251577900,644658720589,1), (254639700,1324969630714,0), (254945255,1553233583777,0), (257191200,1352965964464,0), (257701500,2005280540839,0), (258517355,2807469335777,1), (263825100,132325812964,0), (264335400,784640389339,1),
  (264845700,1436954965714,1), (265661555,2082364291652,1), (266376600,160322146714,1), (268417800,2769580452214,0), (269233655,103023495527,1), (271479600,216314814214,0), (272805755,1357259247527,1), (273010500,2173258543339,0),
  (274031100,244311147964,1), (276377855,2611494999527,0), (279134100,300303815464,0), (279949955,632154203402,1), (282706200,1632929301964,1), (283522055,1886389955402,0), (283726800,2937558454714,1), (286788600,384292816714,0),
  (287094155,3140625707402,1), (288829800,2993551122214,1), (291891600,440285484214,0), (292912200,1744914636964,0), (294238355,2415520663277,0), (294443100,468281817964,0), (295463700,1772910970714,1), (297810455,436179867152,1),
  (298015200,1800907304464,0), (299035800,3105536457214,0), (301382555,1690415619152,0), (303118200,1856899971964,0), (304649100,580267152964,1), (305159400,1232581729339,0), (308526755,965310575027,0), (310772700,1940888973214,1),
  (311793300,11941577839,0), (312098855,2219546327027,1), (315670955,240205530902,0), (317406600,720248821714,1), (317916900,1372563398089,0), (318427200,2024877974464,0), (321489000,2705188884589,1), (322509600,776241489214,1),
  (325061100,804237822964,0), (326081700,2108866975714,1), (326387255,769336238777,0), (326592000,2761181552089,0), (329959355,2023571990777,0), (331184700,2164859643214,1), (332205300,235912247839,0), (333531455,44231194652,1),
  (336798000,2873166887089,0), (339349500,2901163220839,0), (340675655,2552702698652,0), (342411300,347897582839,1), (343431900,1652526735589,1), (344247755,573361902527,1), (344962800,375893916589,0), (345473100,1028208492964,1),
  (346493700,2332837645714,0), (347514300,403890250339,0), (347819855,1827597654527,0), (348024600,1056204826714,0), (351391955,3081833406527,0), (351596700,2388830313214,1), (352107000,3041144889589,1), (353637900,1764512070589,0),
  (354964055,1102492610402,0), (355168800,487879251589,0), (358536155,2356728362402,1), (364864500,3181126558339,1), (365680355,1631623318277,1), (370477800,655857254089,0), (370988100,1308171830464,0), (371498400,1960486406839,1),
  (372008700,2612800983214,1), (372824555,906518274152,1), (376396655,2160754026152,1), (379663200,2696789984464,1), (379968755,181413230027,1), (380173500,115528012714,1), (381194100,1420157165464,0), (383540855,1435648982027,0),
  (385276500,171520680214,1), (385786800,823835256589,0), (387112955,2689884734027,0), (388338300,851831590339,1), (389869200,2808775319464,0), (390379500,227513347714,0), (390685055,710543937902,1), (392931000,255509681464,1),
  (393441300,907824257839,1), (394257155,1964779689902,1), (394972200,2864767986964,0), (395992800,935820591589,1), (397013400,2240449744339,0), (397829255,3219015441902,1), (399054600,1616131501714,0), (400075200,2920760654464,0),
  (401401355,1239674645777,1), (404973455,2493910397777,0), (405178200,2976753321964,1), (407219400,2352435079339,0), (408240000,423487683964,1), (408545555,514569601652,1), (411812100,1756113170464,0), (412117655,1768805353652,1),
  (412322400,2408427746839,0), (415894500,507476685214,1), (417935700,3116734990714,0), (418446000,535473018964,0), (419261855,1043700309527,0), (422018100,1868098505464,0), (422833955,2297936061527,0), (424059300,1243780262839,0),
  (425079900,2548409415589,0), (425590200,3200723991964,1), (428141700,3228720325714,1), (428652000,647458353964,1), (429672600,1952087506714,0), (429978155,1572831017402,1), (433244700,51136445089,1), (433755000,703451021464,1),
  (434775600,2008080174214,1), (437122355,847725973277,1), (438858000,759443688964,0), (439368300,1411758265339,0), (439878600,2064072841714,1), (440694455,2101961725277,0), (443961000,815436356464,1), (444266555,122620929152,1),
  (444471300,1467750932839,1), (446512500,843432690214,1), (447838655,1376856681152,1), (448553700,219114447589,1), (450084600,2176058176714,0), (451410755,2631092433152,0), (452125800,1551739934089,0), (452636100,2204054510464,0),
  (453656700,275107115089,1), (454677300,1579736267839,1), (454982855,651751637027,1), (455187600,2232050844214,0), (456208200,303103448839,0), (458554955,1905987389027,0), (459270000,983414358964,1), (460800900,2940358088089,0),
  (462127055,3160223141027,1), (465393600,2344036179214,0), (465699155,1180882344902,0), (465903900,2996350755589,0), (467945100,2372032512964,1), (468965700,443085117589,1), (469271255,2435118096902,0), (471006900,3052343423089,0),
  (471517200,471081451339,0), (472537800,1775710604089,0), (472843355,455777300777,1), (475599600,2456021514214,1), (477640800,1831703271589,0), (478151100,2484017847964,1), (478661400,3136332424339,0), (479171700,555070452589,1),
  (479987555,2964248804777,0), (482233500,1235381362714,0), (482743800,1887695939089,0), (483254100,2540010515464,0), (483559655,984908008652,1), (486826200,639059453839,1), (487131755,2239143760652,0), (488357100,2596003182964,0),
  (490703855,259802964527,0), (493460100,2651995850464,1), (494275955,1514038716527,0), (497848055,2768274468527,1), (500604300,2083670275339,1), (501420155,788933672402,0), (503155800,2111666609089,0), (504176400,182719213714,0),
  (506217600,2791977519214,0), (507238200,863030123839,1), (508564355,63828628277,0), (509789700,891026457589,1), (512136455,1318064380277,0), (512851500,1571337367714,1), (515708555,2572300132277,1), (515913300,2251648277839,0),
  (519280655,592959336152,1), (522852755,1847195088152,1), (523057500,1683322702714,1), (524588400,406689883714,1), (525098700,1059004460089,0), (526424855,3101430840152,0), (529181100,3043944522964,1), (529996955,1122090044027,1),
  (530201700,1114997127589,0), (531222300,2419626280339,0), (531732600,3071940856714,0), (532242900,490678884964,1), (532753200,1142993461339,1), (533569055,2376325796027,0), (536835600,3127933524214,1), (537141155,396984999902,1),
  (540407700,1226982462589,1), (540713255,1651220751902,1), (540918000,1879297038964,0), (544285355,2905456503902,0), (546021000,1935289706464,0), (546531300,2587604282839,1), (547857455,926115707777,1), (550613700,1338967797589,0),
  (551124000,1991282373964,0), (551429555,2180351459777,1), (553675500,2019278707714,0), (554185800,2671593284089,0), (555001655,201010663652,0), (555716700,1394960465089,0), (556737300,2699589617839,1), (557757900,770642222464,1),
  (558573755,1455246415652,0), (559288800,2727585951589,1), (559799100,146323979839,1), (560819700,1450953132589,1), (561840300,2755582285339,1), (562145855,2709482167652,0), (565717955,730141371527,0), (565922700,1506945800089,1),
  (566433000,2159260376464,1), (568984500,2187256710214,1), (569290055,1984377123527,1), (571025700,1562938467589,0), (572556600,286305648589,1), (572862155,5036327402,0), (575108100,314301982339,0), (576434255,1259272079402,0),
  (576639000,2271245711464,1), (578169900,994612892464,1), (578680200,1646927468839,0), (579190500,2299242045214,1), (580006355,2513507831402,1), (582762600,398290983589,0), (583578455,534167035277,1), (584803800,3007549289089,1),
  (586334700,1730916470089,0), (587150555,1788402787277,0), (589396500,2411227380214,1)])
private lemma orb8_ok : OrbitValid orb8 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb9 : Orbit := (3233576548125, 209276530261, [
  (3572100,3188086441261,1), (4898255,1519380651023,1), (6939455,2034513192023,0), (7144200,2933319804136,1), (10716300,2678553167011,1), (11532155,3193561409273,1), (12042455,88767996398,0), (14288400,2423786529886,1),
  (16635155,1247816213648,0), (17655755,1505382484148,0), (17860500,2169019892761,1), (18166055,1634165619398,0), (20717555,2278081295648,0), (21432600,1914253255636,1), (21738155,2535647566148,0), (23269055,2921996971898,0),
  (23779355,3050780107148,0), (24799955,74769829523,1), (25004700,1659486618511,1), (25820555,332336100023,1), (26841155,589902370523,0), (28576800,1404719981386,0), (28882355,1105034911523,1), (29392655,1233818046773,1),
  (32148900,1149953344261,1), (32454455,2006516858273,1), (32964755,2135299993523,1), (33475055,2264083128773,0), (35721000,895186707136,0), (37047155,3165565075523,1), (39088355,447121068398,1), (39293100,640420070011,0),
  (42865200,385653432886,1), (44191355,1734952420898,1), (46437300,130886795761,0), (46742855,2378868097148,0), (48784055,2894000638148,0), (50009400,3109696706761,0), (52356155,561906036773,0), (53581500,2854930069636,1),
  (53887055,948255442523,0), (54907655,1205821713023,1), (55417955,1334604848273,1), (57153600,2600163432511,0), (58479755,2107303659773,0), (60725700,2345396795386,1), (62051855,3008785606523,0), (64297800,2090630158261,0),
  (65113655,547907869898,1), (66134255,805474140398,0), (67869900,1835863521136,1), (70216655,1835739222398,1), (71747555,2222088628148,0), (75319655,3123570574898,0), (76340255,147560297273,1), (76850555,276343432523,0),
  (77360855,405126567773,1), (80422655,1177825379273,1), (82158300,816796972636,1), (82463855,1692957920273,1), (85730400,562030335511,1), (86546255,2723223002273,1), (88587455,4778995148,0), (89302500,307263698386,1),
  (90118355,391128400898,0), (93180155,1163827212398,0), (96446700,3031306972261,0), (97772855,2322875429648,0), (100324355,2966791105898,1), (102365555,248347098773,0), (103590900,2521773698011,1), (103896455,634696504523,0),
  (105427355,1021045910273,1), (105937655,1149829045523,0), (110530355,2308877262773,0), (110735100,2012240423761,0), (111040655,2437660398023,0), (114102455,3210359209523,0), (114307200,1757473786636,0), (115633355,363132067148,1),
  (117879300,1502707149511,0), (118695155,1135830878648,0), (119205455,1264614013898,1), (121451400,1247940512386,1), (123798155,2423662231148,1), (124818755,2681228501648,0), (125023500,993173875261,1), (128595600,738407238136,1),
  (128901155,477917035523,0), (129411455,606700170773,0), (129921755,735483306023,1), (130432055,864266441273,1), (131452655,1121832711773,0), (131962955,1250615847023,0), (132167700,483640601011,0), (134004155,1765748388023,1),
  (135739800,228873963886,0), (136045355,2280880929023,0), (138086555,2796013470023,0), (140638055,206352598148,0), (142168955,592702003898,0), (142884000,2952917237761,1), (143699855,979051409648,1), (146456100,2698150600636,0),
  (146761655,1751750221148,0), (150028200,2443383963511,0), (150844055,2782015303148,0), (151354355,2910798438398,0), (153600300,2188617326386,1), (153905855,321137566523,0), (156967655,1093836378023,1), (157172400,1933850689261,0),
  (159519155,1737752054273,1), (162070655,2381667730523,1), (162580955,2510450865773,0), (165642755,49573129148,1), (166663355,307139399648,1), (167683955,564705670148,1), (167888700,1169550777886,1), (169214855,951055075898,0),
  (171256055,1466187616898,0), (171460800,914784140761,1), (172786955,1852537022648,0), (175032900,660017503636,0), (178605000,405250866511,1), (178910555,164358097523,0), (179420855,293141232773,1), (181462055,808273773773,1),
  (182177100,150484229386,0), (182482655,1065840044273,0), (184013555,1452189450023,0), (185034155,1709755720523,0), (185544455,1838538855773,0), (185749200,3129294140386,1), (186565055,2096105126273,1), (189321300,2874527503261,1),
  (190137155,2997587073023,0), (191668055,150359930648,0), (192893400,2619760866136,0), (194219555,794275606898,1), (196465500,2364994229011,1), (200037600,2110227591886,1), (203609700,1855460954761,0), (204425555,136361763773,1),
  (204935855,265144899023,0), (207181800,1600694317636,0), (208507955,1166626845773,1), (209528555,1424193116273,0), (210549155,1681759386773,1), (210753900,1345927680511,1), (213100655,2325675063023,0), (214326000,1091161043386,1),
  (215652155,2969590739273,1), (217693355,251146732148,0), (217898100,836394406261,0), (219224255,637496137898,0), (220244855,895062408398,0), (221470200,581627769136,0), (222796355,1538978084648,0), (225042300,326861132011,0),
  (227389055,2698026301898,1), (227899355,2826809437148,0), (228614400,72094494886,0), (230961155,365931700523,0), (232186500,3050904405886,0), (233002355,881064241523,1), (233512655,1009847376773,1), (235758600,2796137768761,0),
  (236574455,1782546188273,0), (237084755,1911329323523,1), (237595055,2040112458773,0), (238105355,2168895594023,0), (239330700,2541371131636,1), (242902800,2286604494511,0), (243718655,351933533648,0), (246474900,2031837857386,0),
  (247290755,1253415480398,0), (247801055,1382198615648,0), (248311355,1510981750898,1), (249331955,1768548021398,1), (250047000,1777071220261,0), (250862855,2154897427148,1), (253924655,2927596238648,1), (257191200,1267537946011,1),
  (258517355,853067907773,0), (260763300,1012771308886,0), (262089455,1754549854523,1), (263110055,2012116125023,0), (264130655,2269682395523,1), (264640955,2398465530773,0), (266682155,2913598071773,1), (267907500,503238034636,0),
  (271479600,248471397511,0), (273826355,1482985417148,0), (275051700,3227281308511,0), (276377855,2126901093398,1), (278623800,2972514671386,0), (279439655,2899599904898,1), (280460255,3157166175398,1), (280970555,52372762523,0),
  (281480855,181155897773,1), (282195900,2717748034261,1), (285563255,1211420979773,0), (285768000,2462981397136,1), (286583855,1468987250273,0), (288625055,1984119791273,1), (289340100,2208214760011,0), (290666255,2499252332273,0),
  (291176555,2628035467523,1), (292912200,1953448122886,0), (294748655,295940866148,1), (296279555,682290271898,0), (296484300,1698681485761,1), (296789855,811073407148,0), (300872255,1841338489148,0), (303628500,1189148211511,0),
  (304444355,2742820435898,1), (304954655,2871603571148,1), (307200600,934381574386,0), (307506155,281942699273,0), (310772700,679614937261,0), (312098855,1440990916523,0), (314344800,424848300136,0), (315670955,2342472863273,0),
  (316691555,2600039133773,0), (317712155,2857605404273,0), (317916900,170081663011,0), (320263655,267944532398,0), (321489000,3148891574011,0), (321794555,654293938148,1), (323325455,1040643343898,0), (324856355,1426992749648,0),
  (325061100,2894124936886,0), (326387255,1813342155398,1), (328633200,2639358299761,0), (329959355,2714824102148,1), (332205300,2384591662636,1), (335777400,2129825025511,1), (339144755,1799343988523,0), (339349500,1875058388386,1),
  (339655055,1928127123773,1), (340165355,2056910259023,0), (340675655,2185693394273,1), (342206555,2572042800023,0), (344247755,3087175341023,1), (346493700,1365525114136,1), (347309555,626297604398,1), (348330155,883863874898,1),
  (349861055,1270213280648,1), (350065800,1110758477011,0), (353637900,855991839886,0), (353943455,2300478362648,0), (354964055,2558044633148,1), (356494955,2944394038898,0), (357210000,601225202761,0), (358025855,97166896523,1),
  (360782100,346458565636,1), (364354200,91691928511,0), (365170055,1900130790023,0), (365680355,2028913925273,0), (368231855,2672829601523,0), (371293655,211951864898,0), (371498400,2815735202386,0), (371803955,340735000148,1),
  (373845155,855867541148,0), (375070500,2560968565261,1), (375376055,1242216946898,0), (376906955,1628566352648,0), (378437855,2014915758398,0), (378642600,2306201928136,1), (378948155,2143698893648,0), (379968755,2401265164148,0),
  (382009955,2916397705148,1), (382214700,2051435291011,0), (385786800,1796668653886,1), (391705655,2129700726773,1), (392726255,2387266997273,0), (392931000,1287135379636,0), (396503100,1032368742511,1), (396808655,183955531148,1),
  (397318955,312738666398,1), (398339555,570304936898,0), (399870455,956654342648,0), (400075200,777602105386,1), (400891055,1214220613148,0), (403442555,1858136289398,1), (404463155,2115702559898,0), (405994055,2502051965648,1),
  (407219400,268068831136,1), (407524955,2888401371398,0), (410076455,298740499523,0), (410791500,13302194011,0), (414363600,2992112105011,1), (417935700,2737345467886,1), (421507800,2482578830761,1), (422833955,284742332648,1),
  (423854555,542308603148,1), (426916355,1315007414648,0), (427426655,1443790549898,1), (428652000,1973045556511,0), (429978155,2087706226148,0), (430488455,2216489361398,1), (432019355,2602838767148,1), (432224100,1718278919386,0),
  (433550255,2989188172898,0), (434570855,13177895273,1), (435591455,270744165773,0), (435796200,1463512282261,1), (437122355,657093571523,0), (439163555,1172226112523,1), (439368300,1208745645136,1), (440694455,1558575518273,1),
  (441715055,1816141788773,0), (442225355,1944924924023,0), (447328355,3232756276523,0), (447838655,127962863648,1), (449369555,514312269398,1), (450084600,444445733761,1), (450390155,771878539898,0), (450900455,900661675148,1),
  (451410755,1029444810398,0), (452431355,1287011080898,1), (453656700,189679096636,0), (455493155,2059709892398,1), (457228800,3168489007636,1), (457534355,2574842433398,0), (459575555,3089974974398,0), (461106455,242747832023,1),
  (462127055,500314102523,1), (463657955,886663508273,1), (464373000,2658955733386,1), (465188855,1273012914023,0), (465699155,1401796049273,0), (467945100,2404189096261,1), (471517200,2149422459136,0), (472333055,3075976807523,1),
  (472843355,3204759942773,0), (475089300,1894655822011,1), (476415455,872665341398,0), (477436055,1130231611898,0), (478966955,1516581017648,0), (480497855,1902930423398,1), (481008155,2031713558648,0), (482233500,1385122547761,1),
  (483559655,2675629234898,0), (484069955,2804412370148,0), (485600855,3190761775898,1), (485805600,1130355910636,0), (489377700,875589273511,1), (490703855,1245016580273,0), (492745055,1760149121273,0), (492949800,620822636386,1),
  (494786255,2275281662273,0), (495296555,2404064797523,1), (496521900,366055999261,0), (499889255,329536466648,0), (500094000,111289362136,1), (500399555,458319601898,0), (503666100,3090099273136,0), (504481955,1488584683898,1),
  (506012855,1874934089648,1), (506523155,2003717224898,1), (508054055,2390066630648,0), (510810300,2580565998886,0), (511115855,3162765442148,0), (515708555,1088237111273,1), (516218855,1217020246523,1), (517954500,2071032724636,1),
  (518770355,1860935922773,0), (521526600,1816266087511,0), (525098700,1561499450386,1), (525914555,430323268148,0), (528670800,1306732813261,1), (531017555,1718154620648,0), (532242900,1051966176136,0), (532548455,2104504026398,0),
  (534079355,2490853432148,0), (534589655,2619636567398,1), (535815000,797199539011,0), (539387100,542432901886,0), (541733855,1189023912773,0), (542754455,1446590183273,1), (546531300,32899627636,1), (547857455,2734421535773,0),
  (548367755,2863204671023,0), (550103400,3011709538636,1), (552450155,659893204898,1), (553470755,917459475398,0), (557247600,2502176264386,1), (557553155,1947724557398,1), (558573755,2205290827898,0), (559084055,2334073963148,0),
  (560104655,2591640233648,0), (560614955,2720423368898,1), (560819700,2247409627261,1), (561635555,2977989639398,0), (564391800,1992642990136,1), (567963900,1737876353011,0), (568779755,1547376984773,1), (569800355,1804943255273,0),
  (571536000,1483109715886,0), (572351855,2448858931523,0), (575108100,1228343078761,1), (575413655,3221557743023,0), (578680200,973576441636,0), (580006355,1147029412148,1), (583578455,2048511358898,0), (584599055,2306077629398,0),
  (585824400,464043167386,0), (586129955,2692427035148,0), (589396500,209276530261,0)])
private lemma orb9_ok : OrbitValid orb9 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb10 : Orbit := (1077858849375, 347110713109, [
  (135455,64007253887,0), (305555,543677772137,0), (1190700,7421863609,0), (1326155,188124333512,1), (2721600,802517742109,0), (3367355,554876305637,0), (4252500,519754771234,1), (4387955,199322867012,1),
  (4558055,678993385262,0), (4728155,80805054137,1), (4898255,560475572387,0), (5748755,803110464887,0), (5783400,236991800359,0), (6599255,1045745357387,1), (6633900,918235921609,0), (6804000,407769436234,0),
  (7144200,464695314859,0), (7279655,808709731637,1), (7824600,578547072109,0), (8470355,932826811262,0), (8640455,334638480137,1), (9661055,1056943890887,0), (10511555,221719934012,0), (10546200,1033954101109,1),
  (10716300,523487615734,0), (10886400,13021130359,0), (11021855,582872639387,0), (11362055,464354826512,1), (11396700,637339372984,1), (11872355,825507531887,1), (12042455,227319200762,0), (12077100,751191130234,1),
  (12247200,240724644859,0), (12722855,1068142424387,0), (12927600,354576402109,1), (13063055,949624611512,1), (13573355,232918467512,0), (13743455,712588985762,0), (14253755,1073741691137,1), (14288400,582279916609,1),
  (15138900,185665188484,0), (15274355,718188252512,0), (15614555,599670439637,1), (15649200,809983431109,1), (15954755,481152626762,1), (16124855,960823145012,0), (16329600,923835188359,1), (16669800,980761066984,1),
  (16839900,470294581609,1), (17655755,966422411762,1), (18166055,249716267762,0), (19186655,972021678512,1), (20412000,529086882484,1), (20717555,977620945262,1), (21227855,260914801262,0), (21432600,699864518359,0),
  (22113000,813716275609,1), (22453200,870642154234,0), (22963500,417101547484,1), (23643900,530953304734,1), (23814000,20486819359,1), (23984100,587879183359,1), (24324300,644805061984,0), (24494400,134338576609,0),
  (25140155,514748227262,1), (26195400,418967969734,1), (26330855,638865306887,0), (26365500,986360333734,0), (26705700,1043286212359,1), (27521555,762982386512,1), (27556200,646671484234,0), (27861755,644464573637,1),
  (27896400,703597362859,1), (28236600,760523241484,1), (28372055,1005617279012,0), (28406700,250056756109,0), (28712255,887099466137,1), (29222555,170393322137,0), (29257200,931300877359,0), (29732855,531546027512,0),
  (30107700,534686149234,0), (30447900,591612027859,1), (30583355,774180920012,1), (30958200,138071421109,1), (31468500,762389663734,0), (31603955,418627481387,1), (31638600,251923178359,0), (31808700,819315542359,1),
  (32148900,876241420984,0), (32964755,1022415079262,1), (33475055,305708935262,1), (33509700,26086086109,0), (33645155,785379453512,0), (33815255,187191122387,0), (35040600,821181964609,0), (35516255,672460907387,1),
  (35721000,935033721859,0), (35856455,553943094512,0), (36741600,27952508359,1), (37047155,678060174137,1), (38272500,823048386859,0), (38442600,312581901484,1), (38748155,85471109762,0), (39088355,1044812146262,0),
  (39293100,993826022734,0), (39463200,483359537359,1), (39768755,807776520512,1), (39803400,540285415984,1), (40313700,86744809234,0), (40449155,570740894762,0), (40619255,1050411413012,0), (40789355,452223081887,0),
  (41469755,215187456137,1), (41504400,824914809109,0), (42184800,938766566359,0), (42354900,428300080984,0), (42525000,995692444984,1), (42695100,485225959609,0), (43000655,220786722887,1), (43510955,581939428262,0),
  (43545600,88611231484,0), (44226000,202462988734,0), (44566200,259388867359,1), (45041855,587538695012,1), (45722255,350503069262,1), (46267200,544018260484,0), (46742855,1072808480012,1), (47083055,954290667137,0),
  (47457900,204329410984,0), (47593355,237584523137,1), (49329000,1056351168109,1), (49669200,35418197359,1), (50009400,92344075984,0), (50859900,773588197234,1), (50995355,130265243762,0), (51335555,11747430887,1),
  (51370200,320047590484,0), (52390800,490825226359,0), (52866455,17346697637,0), (53376755,378499403012,0), (53581500,151136376859,1), (53887055,739652108387,1), (54602100,321914012734,0), (54737555,982287000887,1),
  (54907655,384098669762,0), (55077755,863769188012,1), (56133000,39151041859,1), (56438555,389697936512,0), (56948855,750850641887,0), (57153600,209928677734,1), (57969455,395297203262,1), (58174200,380706313609,1),
  (58309655,276779390387,0), (58819955,637932095762,1), (59330255,999084801137,0), (59364900,41017464109,1), (59535000,608409828109,1), (59705100,97943342734,1), (59840555,282378657137,0), (60045300,154869221359,0),
  (60215400,722261585359,0), (60385500,211795099984,0), (61371455,287977923887,0), (61406100,382572735859,1), (61916400,1006890978484,0), (63242555,175059377762,0), (63752855,536212083137,0), (64093055,417694270262,1),
  (64127700,837979764859,0), (64467900,894905643484,1), (65318400,498290915359,1), (65828700,44750308609,0), (66168900,101676187234,1), (66644555,67740098387,0), (66679200,725994429859,1), (66984755,1027081134887,0),
  (67154855,428892803762,1), (67324955,908563322012,1), (67835255,191857178012,1), (67869900,386305580359,0), (68550300,500157337609,1), (69025955,315974257637,0), (69196055,795644775887,1), (69366155,197456444762,0),
  (69536255,677126963012,0), (69706355,78938631887,0), (70386755,919761855512,0), (70726955,801244042637,0), (70761600,331246123984,1), (71101800,388172002609,0), (72462600,615875517109,0), (72768155,90137165387,0),
  (72938255,569807683637,0), (72972900,162334910359,0), (73108355,1049478201887,0), (74469155,575406950387,1), (74809355,456889137512,1), (75694500,617741939359,0), (76000055,581006217137,1), (76340255,462488404262,1),
  (76545000,221127211234,0), (76680455,343970591387,0), (77190755,705123296762,0), (77395500,902371332484,1), (77701055,1066276002137,0), (78041255,947758189262,1), (78075900,1016223089734,1), (78246000,505756604359,1),
  (78586200,562682482984,1), (78721655,710722563512,1), (79266600,676534240234,0), (79402055,473686937762,1), (79776900,222993633484,1), (79912355,834839643137,0), (80287200,847311876109,1), (81477900,507623026609,1),
  (81613355,242250578762,0), (81953555,123732765887,0), (81988200,54082419859,1), (82158300,621474783859,0), (82463855,484885471262,0), (82804055,366367658387,1), (82838700,735326541109,1), (83314355,727520363762,1),
  (83484455,129332032637,0), (83519100,849178298359,1), (83689200,338711812984,0), (84029400,395637691609,1), (84164855,970155256262,1), (85015355,134931299387,1), (85390200,623341206109,0), (85730400,680267084734,1),
  (86206055,259048379012,1), (86410800,794118841984,0), (86886455,22012753262,1), (87056555,501683271512,1), (87091200,907970599234,1), (87771600,1021822356484,1), (88247255,625800351137,1), (88587455,507282538262,1),
  (88622100,625207628359,1), (88962300,682133506984,0), (89097755,868435243637,1), (89302500,739059385609,1), (89608055,151729099637,0), (90153000,342444657484,1), (90323100,909837021484,0), (90493200,399370536109,1),
  (90628655,874034510387,1), (92024100,116607565234,0), (92159555,879633777137,0), (92874600,797851686484,1), (93555000,911703443734,1), (93895200,968629322359,1), (94370855,648197418137,0), (94405500,515088715609,1),
  (95051255,411161792387,0), (95426100,685866351484,0), (95901755,653796684887,1), (95936400,232325744734,1), (96106500,799718108734,1), (96276600,289251623359,1), (97092455,777913764512,0), (97637400,516955137859,0),
  (97807500,6488652484,1), (97942955,1020548657012,1), (98147700,63414531109,1), (98623355,783513031262,1), (98963555,664995218387,1), (98998200,744658652359,0), (99848700,348043924234,1), (100018800,915436288234,0),
  (100154255,789112298012,0), (100664555,72406154012,1), (101174855,433558859387,1), (102025355,676193751887,0), (102365555,557675939012,1), (102705755,439158126137,0), (102910500,860376831859,0), (103045955,320640313262,0),
  (103556255,681793018637,1), (104406755,924427911137,0), (104441400,577613860984,1), (104576855,326239580012,1), (104917055,207721767137,0), (105257255,89203954262,0), (106107755,331838846762,0), (106142400,862243254109,0),
  (106447955,213321033887,0), (107298455,455955926387,0), (108013500,636406161859,1), (108183600,125939676484,1), (108319055,100402487762,0), (108693900,750257919109,1), (110190155,1065342791012,1), (110530355,946824978137,1),
  (111550955,591271539512,1), (111721055,1070942057762,1), (112231355,354235913762,1), (112606200,865976098609,1), (112911755,117200288012,0), (113116500,412435491859,1), (113796900,526287249109,1), (114137100,583213127734,0),
  (114307200,72746642359,0), (114442655,122799554762,0), (115497900,810916642234,1), (116008200,357376035484,0), (116824055,371033714012,1), (117164255,252515901137,0), (117539100,74613064609,0), (117674555,613668606512,1),
  (117709200,642005428609,0), (117879300,131538943234,0), (119035355,139597355012,1), (119205455,619267873262,0), (120771000,76479486859,1), (120941100,643871850859,0), (121451400,190331244109,0), (122131800,304183001359,1),
  (122301900,871575365359,1), (122607455,511948593887,0), (122947655,393430781012,0), (123117755,873101299262,0), (123287855,274912968137,0), (123832800,588812394484,0), (124002900,78345909109,1), (124308455,997218378887,0),
  (124343100,135271787734,1), (124478555,399030047762,0), (124683300,192197666359,0), (125158955,161994422012,0), (125329055,641664940262,1), (125874000,930367666234,1), (126044100,419901180859,1), (126519755,765782019887,0),
  (126554400,1044219423484,1), (126689855,167593688762,1), (127575000,137138209984,0), (127745100,704530573984,1), (128050655,771381286637,1), (128255400,250989967234,1), (128595600,307915845859,0), (129105900,932234088484,1),
  (129276000,421767603109,0), (129616200,478693481734,0), (129921755,658462740512,1), (130261955,539944927637,1), (130466700,82078753609,1), (130772255,901097633012,0), (130977000,706396996234,1), (131147100,195930510859,0),
  (131282555,184391489012,1), (131657400,820248753484,0), (131827500,309782268109,1), (132167700,366708146734,1), (132813455,189990755762,1), (132848100,480559903984,1), (133358400,27019297234,1), (133493855,1030813979387,0),
  (133663955,432625648262,1), (134684555,77072209637,0), (134719200,254722811734,0), (135569700,935966932984,1), (135909900,992892811609,0), (136045355,680859807512,0), (136760400,596278083484,0), (136895855,923494700012,1),
  (137065955,325306368887,0), (137610900,199663355359,1), (137951100,256589233984,1), (138426755,929093966762,0), (138596855,330905635637,0), (138766955,810576153887,0), (138801600,937833355234,1), (138971700,427366869859,0),
  (139277255,93870009887,0), (139311900,484292748484,1), (139787555,455022715262,1), (139992300,598144505734,1), (140127755,336504902387,1), (140162400,87678020359,0), (140297855,816175420637,1), (140467955,217987089512,1),
  (140672700,711996262984,0), (140978255,579139794887,0), (141693300,882773898859,1), (141863400,372307413484,0), (142203600,429233292109,0), (142543800,486159170734,1), (142679255,1064409579887,1), (143019455,945891767012,0),
  (143189555,347703435887,1), (143734500,146470321234,1), (143904600,713862685234,0), (145435500,431099714359,0), (145741055,1075608113387,0), (145911155,477419782262,0), (146251355,358901969387,1), (146456100,601877350234,1),
  (147271955,3348530762,0), (147442055,483019049012,0), (147952355,844171754387,0), (147987000,319114379359,0), (148327200,376040257984,1), (148632755,607136128637,0), (148837500,1000358500609,1), (149143055,968288834012,1),
  (150028200,660669651109,0), (150163655,612735395387,1), (150844055,375699769637,1), (151218900,320980801609,1), (151354355,736852475012,1), (151524455,138664143887,1), (151729200,945299044234,1), (152204855,979487367512,1),
  (152885255,742451741762,0), (152919900,605610194734,1), (153430200,152069587984,0), (153600300,719461951984,1), (153770400,208995466609,1), (153905855,386898303137,0), (154756355,629533195637,0), (154961100,947165466484,0),
  (155606855,872168088137,1), (155811600,550550738359,1), (156457355,36944131262,0), (156492000,664402495609,1), (156627455,516614649512,1), (156662100,153936010234,0), (157137755,877767354887,1), (157172400,778254252859,0),
  (158498555,403696103387,1), (158533200,1005957767359,0), (158668655,883366621637,1), (158838755,285178290512,1), (159213600,41950675234,1), (159553800,98876553859,0), (159723900,666268917859,0), (160064100,723194796484,1),
  (160404300,780120675109,1), (160539755,770448075512,1), (160744500,837046553734,0), (161050055,53741931512,0), (161765100,1007824189609,0), (161900555,296376824012,0), (162070655,776047342262,1), (162240755,177859011137,1),
  (163466100,214594733359,0), (163601555,781646609012,1), (163771655,183458277887,1), (164111855,64940465012,0), (164316600,895838854609,1), (164486700,385372369234,0), (164826900,442298247859,0), (165132455,787245875762,1),
  (165472655,668728062887,0), (165847500,613075883734,0), (165982955,1029880768262,1), (166187700,670001762359,1), (166493255,313174624262,1), (166527900,726927640984,0), (167003555,674327329637,1), (167208300,840779398234,0),
  (167343755,555809516762,0), (167718600,387238791484,0), (168024155,318773891012,1), (168534455,679926596387,1), (169079400,614942305984,0), (169214855,442890970637,1), (170405555,567008050262,0), (170440200,842645820484,0),
  (170745755,448490237387,1), (170915855,928160755637,1), (171120600,956497577734,0), (171290700,446031092359,1), (171460800,1013423456359,1), (171596255,691125129887,1), (171766355,92936798762,1), (172141200,49416364234,1),
  (172481400,106342242859,0), (173331900,787586364109,0), (174147755,341170958012,0), (174522600,447897514609,1), (175032900,1072215757234,1), (175508555,944958555887,1), (176188955,707922930137,0), (176359055,109734599012,0),
  (176529155,589405117262,1), (177414300,392838058234,1), (177584400,960230422234,1), (177889955,115333865762,0), (177924600,1017156300859,0), (178264800,1074082179484,0), (178740455,357968758262,0), (178910555,837639276512,1),
  (179455500,734393329984,1), (179625600,223926844609,0), (179795700,791319208609,0), (180271355,363568025012,1), (181156500,1019022723109,0), (181462055,487685104637,1), (181632155,967355622887,0), (181972355,848837810012,1),
  (182652755,611802184262,0), (182687400,736259752234,0), (182992955,493284371387,0), (183163055,972954889637,1), (183197700,282719145484,0), (183503255,854437076762,1), (183673355,256248745637,0), (183708000,907037388109,1),
  (184353755,19213119887,0), (184728600,1077815023984,0), (185204255,261848012387,1), (186565055,865635610262,0), (187075355,148929466262,0), (187110000,398437324984,0), (187245455,628599984512,1), (187925855,391564358762,0),
  (188266055,273046545887,0), (188300700,58748475484,1), (189321300,229526111359,1), (189967055,758316330887,1), (190341900,400303747234,1), (190647455,521280705137,0), (191532600,60614897734,0), (191668055,165727266512,1),
  (191702700,628007261734,1), (192213000,174466654984,0), (192383100,741859018984,0), (192553200,231392533609,1), (192858755,289844346137,0), (193369055,650997051512,0), (193573800,402170169484,1), (193709255,532479238637,0),
  (193743900,969562533484,0), (194049455,413961425762,0), (194219555,893631944012,1), (194254200,516021926734,1), (195274800,686799562609,1), (195785100,233258955859,0), (196125300,290184834484,0), (196465500,347110713109,1)])
private lemma orb10_ok : OrbitValid orb10 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb11 : Orbit := (1077858849375, 486827555483, [
  (135455,782166108169,1), (680400,896507239358,0), (815855,742038029794,0), (1020600,562417656608,1), (1530900,61283282483,0), (1701000,972097340483,1), (1836455,142916487544,0), (2211300,470962966358,1),
  (2516855,102788409169,0), (3231900,546553067483,0), (3572100,212463484733,0), (3707555,840958409044,0), (3912300,956232751358,0), (4082400,789187959983,1), (4898255,501269559544,1), (5613300,363643686983,0),
  (5748755,720574173919,0), (6123600,940368162233,0), (6769355,121452631669,0), (7144200,1015958263358,1), (8640455,819494553169,1), (8675100,590413990358,0), (8810555,1068396544,0), (9185400,89279616233,1),
  (9320855,779366474794,1), (10001255,739238396419,1), (11532155,918414932419,0), (12042455,618854161294,0), (12382655,59860697419,1), (13097700,558684812108,1), (13403255,538598004544,1), (14288400,467230121858,0),
  (15479100,375775431608,0), (15614555,677646462169,0), (15819300,41685848858,0), (16124855,378085691044,1), (16329600,618410324108,1), (16669800,284320741358,0), (16805255,337957612669,0), (17180100,861045216608,0),
  (17485655,297829534294,0), (17690400,359910842483,0), (17995955,1076127612544,0), (18540900,602545734983,0), (18676355,1035999534169,0), (19186655,736438763044,1), (19561500,678135836108,0), (20547455,656182606294,0),
  (20922300,419636354483,1), (21432600,996360829733,1), (21568055,57061064044,0), (21602700,829316038358,1), (21738155,316493756794,0), (21772800,662271246983,0), (22078355,835359142294,0), (22418555,276365678419,0),
  (22758755,795231063919,1), (22928855,1054663756669,0), (23098955,236237600044,0), (23439155,755102985544,1), (23473800,69682182608,0), (23779355,196109521669,0), (23814000,813451449233,1), (24629855,415414136044,1),
  (25004700,721996758983,0), (25650455,894151443169,0), (25990655,335157979294,1), (26705700,129407694608,0), (27011255,813895286419,0), (27045900,873176961233,1), (27726300,204997795733,1), (28406700,614677479608,0),
  (28542155,993071822419,1), (28576800,447632688233,0), (28746900,280587896858,0), (29427300,690267580733,0), (30073055,94389509044,1), (30413255,613254894544,1), (30958200,264723307733,1), (31263755,832559508919,1),
  (31468500,841447782983,1), (32964755,193309888294,0), (32999400,415903509983,0), (33134855,452742581044,1), (33679800,825583193858,0), (33815255,412614502669,0), (33985355,672047195419,1), (34665755,631919117044,0),
  (34700400,901173294983,0), (35040600,567083712233,0), (35346155,591791038669,0), (35516255,851223731419,1), (35550900,65949338108,1), (37047155,1030400267419,0), (38067755,431278725169,0), (38952900,1036488908108,1),
  (39293100,702399325358,0), (39598655,610455261169,1), (40824000,276855052358,0), (40959455,530199104419,0), (41334300,853579527608,0), (41469755,230638333294,1), (41844600,352445153483,1), (42695100,595080045983,1),
  (42865200,428035254608,0), (43035300,260990463233,0), (43340855,928680254794,1), (43510955,110254098169,1), (43851155,629119483669,0), (44396100,2490981608,1), (44701655,848424098044,0), (44871755,29997941419,0),
  (44906400,579215456858,0), (45211955,548863326919,0), (45722255,249302555794,0), (45927000,654805557983,0), (46267200,320715975233,0), (46402655,209174477419,1), (46777500,897440450483,1), (47253155,428479091794,0),
  (47287800,396306076358,1), (47798100,973030551608,1), (47933555,388351013419,1), (48103655,647783706169,1), (49329000,547486278608,0), (49804655,8534085544,1), (50144855,527399471044,1), (50825255,487271392669,0),
  (50995355,746704085419,0), (51200100,865711272233,0), (51335555,187710621544,0), (51675755,706576007044,0), (51710400,364576898108,1), (51845855,966008699794,1), (52050600,30487315358,1), (53206655,885752543044,1),
  (53376755,67326386419,1), (54397355,546063693544,1), (54602100,758391992858,0), (54907655,246502922419,0), (54942300,424302410108,1), (55112400,257257618733,1), (55282500,90212827358,0), (55417955,1024801000669,1),
  (55792800,666937302608,0), (56983500,575482612358,0), (57153600,408437820983,1), (57289055,644984072794,0), (57323700,241393029608,0), (57459155,904416765544,1), (57493800,74348238233,1), (57663900,985162296233,0),
  (57799355,345423301669,0), (58344300,316983130733,0), (58479755,305295223294,0), (58649855,564727916044,0), (58684500,1060752397358,1), (58819955,824160608794,0), (59160155,265167144919,1), (60350855,1003337144794,0),
  (60725700,134073750233,0), (60895800,1044887808233,0), (61065900,877843016858,0), (61201355,144782909794,1), (61711655,923080988044,0), (62221955,623520216919,1), (62426700,619343535233,1), (62562155,64526753044,0),
  (62766900,285253952483,1), (62902355,583392138544,1), (63072455,842824831294,1), (63957600,193799262233,0), (64297800,937568528858,0), (64638000,603478946108,1), (65113655,722440596169,0), (65148300,102344571983,0),
  (65658600,679069047233,1), (65998800,344979464483,0), (66679200,754659148358,0), (67359600,86479982858,1), (67665155,302495589919,1), (67869900,663204458108,0), (68005355,821360975419,1), (68685755,781232897044,1),
  (69196055,481672125919,1), (69536255,1000537511419,0), (69570900,70615393733,1), (69911100,814384660358,1), (70386755,141983276419,1), (70421400,313250286233,0), (70761600,1057019552858,0), (71237255,361287890794,1),
  (71271900,555885178733,1), (71442000,388840387358,0), (72122400,798520071233,1), (72427955,21599041294,0), (72768155,540464426794,1), (72972900,1041154963733,0), (73278455,240903655669,1), (73788755,1019201733919,1),
  (73958855,200775577294,1), (74128955,460208270044,0), (74163600,949700273483,0), (74844000,281521107983,1), (75014100,114476316608,0), (75149555,938945577169,1), (76204800,23021626358,1), (76340255,599256727669,0),
  (76545000,766790892983,1), (77020655,559128649294,0), (77055300,265656518858,1), (77190755,818561342044,0), (77565600,842380994108,0), (78211355,219439799794,0), (78586200,917971095233,0), (79061855,438744414169,1),
  (79231955,698177106919,1), (79572155,139183643044,1), (79912355,658049028544,1), (80082455,917481721294,0), (80117100,492426822233,0), (80932955,58927486294,1), (82328400,476562233108,0), (82974155,1016402100544,0),
  (83008800,886241916983,0), (83484455,716841329419,1), (83824655,157847865544,0), (83859300,51017960108,0), (83994755,417280558294,0), (85050000,1037422119233,0), (85900500,202198162358,0), (86580900,611877846233,1),
  (86716355,256768244794,0), (86921100,277788263483,1), (88111800,186333573233,0), (88622100,763058048483,0), (89097755,655249395169,0), (89132400,261923674358,0), (89437955,96255931294,1), (89982900,504558566858,1),
  (90118355,56127852919,1), (90288455,315560545669,0), (90323100,170468984108,1), (90628655,834425931169,1), (90663300,914238250733,1), (91003500,580148667983,1), (91513800,79014293858,1), (91989455,754169774419,1),
  (92364300,321649186358,1), (92534400,154604394983,0), (92874600,898373661608,1), (93214800,564284078858,0), (93520355,933346310419,1), (94065300,806918971358,0), (94200755,893218232044,1), (94370855,74792075419,0),
  (94405500,472829388608,0), (94540955,334224768169,0), (95256000,715464281108,1), (96071855,513401304169,0), (96276600,791054382233,1), (96922355,732705918544,0), (97942955,133584376294,1), (98113055,393017069044,0),
  (98147700,31420526483,1), (98453255,911882454544,1), (98487900,775189793108,0), (98793455,352888990669,1), (99473855,312760912294,1), (99508500,850779894233,0), (99678600,683735102858,1), (100188900,182600728733,0),
  (100834655,232504755544,1), (100869300,592280412608,0), (101344955,1010802833794,1), (101515055,192376677169,1), (101685155,451809369919,1), (101855255,711242062669,0), (102400200,166736139608,1), (102705755,930546677044,0),
  (103386155,890418598669,1), (104781600,1061685608483,1), (105121800,727596025733,1), (105427355,770034363544,1), (105632100,226461651608,1), (106107755,729906285169,1), (106992900,1045821019358,0), (107163000,878776227983,1),
  (107978855,350089357294,0), (108148955,609522050044,0), (108659255,309961278919,1), (110565000,771456948608,0), (110870555,449009736544,1), (110905200,437367365858,1), (111075300,270322574483,1), (111245400,103277783108,1),
  (111380855,149448965419,1), (112061255,109320887044,1), (112266000,178867884233,0), (112401455,628186272544,0), (112436100,11823092858,0), (112741655,69192808669,0), (112911755,328625501419,1), (113116500,421502776733,1),
  (113286600,254457985358,1), (113762255,547930115794,0), (113932355,807362808544,0), (114477300,163003295108,1), (114647400,1073817353108,0), (114952955,208241266294,1), (115803455,427545880669,1), (116008200,815317871483,1),
  (116483855,387417802294,1), (116653955,646850495044,1), (117334355,606722416669,1), (117844655,307161645544,0), (117879300,55684015733,1), (118219500,799453282358,1), (118695155,526466259919,1), (118729800,298318908233,1),
  (119205455,226905488794,1), (119240100,875043383483,0), (119545655,745770874294,0), (120771000,449499110483,0), (121451400,859178794358,1), (121621500,692134002983,1), (122437355,844691253544,1), (122642100,767724104108,1),
  (122777555,285697789669,1), (122947655,545130482419,0), (123968255,1023867789544,0), (124002900,509224622483,1), (124818755,165313554544,0), (124853400,751859514983,0), (125023500,584814723608,0), (125158955,684178940044,0),
  (125839355,644050861669,0), (126384300,326315241983,1), (126554400,159270450608,0), (126724500,1070084508608,1), (126859955,44929319419,1), (127234800,568950134483,0), (127710455,264233933794,0), (127745100,67815760358,0),
  (128085300,811585026983,0), (128255400,644540235608,1), (128425500,477495444233,0), (128935800,1054219919483,1), (129241355,443410469794,0), (129581555,962275855294,1), (129921755,403282391419,1), (130261955,922147776919,1),
  (130636800,461630855108,1), (130942355,882019698544,1), (130977000,127541272358,0), (131147100,1038355330358,1), (131622755,841891620169,0), (131792855,23465463544,1), (132643355,242770077919,1), (133493855,462074692294,1),
  (133698600,688401158483,0), (133834055,980940077794,0), (133868700,521356367108,0), (134004155,162513921169,1), (134174255,421946613919,1), (134208900,187266784358,1), (135229500,262856885483,0), (135399600,95812094108,0),
  (135705155,601123149919,0), (135909900,672536569358,1), (136555655,820427764294,0), (136590300,4357403858,1), (137100600,581081879108,0), (137236055,780299685919,0), (137406155,1039732378669,0), (137576255,221306222044,1),
  (138121200,656671980233,0), (138426755,440610836419,1), (138801600,1066351664108,0), (139107155,400482758044,1), (139311900,565217289983,1), (139482000,398172498608,1), (139957655,619787372419,0), (140162400,807852182483,0),
  (140638055,579659294044,0), (140842800,139673016983,1), (141148355,280098522919,0), (141863400,215263118108,0), (142679255,459275058919,0), (142713900,457898010608,1), (143019455,978140444419,0), (143564400,700532903108,1),
  (143869955,119586209419,0), (144210155,638451594919,1), (144414900,943167795608,0), (144585000,776123004233,0), (145095300,274988630108,0), (145400855,298762745419,1), (146456100,16489148483,0), (146626200,927303206483,1),
  (146796300,760258415108,0), (147101855,737371974169,1), (147442055,178378510294,0), (147782255,697243895794,0), (147952355,956676588544,0), (148497300,167669350733,1), (149007600,744393825983,1), (149483255,57994275169,1),
  (149653355,317426967919,0), (149858100,987028718483,0), (150028200,819983927108,0), (150198300,652939135733,1), (150503855,536731582294,1), (151354355,756036196669,0), (151559100,394439654108,0), (151694555,197042732794,0),
  (151729200,227394862733,1), (151864655,456475425544,1), (152069400,971164129358,0), (152885255,935212732669,0), (153090000,1046754230483,0), (153430200,712664647733,1), (153565655,895084654294,1), (153940500,211530273608,1),
  (154416155,36530419294,1), (154450800,788254748858,1), (154961100,287120374733,1), (155096555,1074261190294,1), (155301300,1030889641358,0), (155981700,362710475858,0), (156287255,734572340794,0), (156492000,939434951108,1),
  (156967655,694444262419,1), (157172400,271255785608,1), (157307855,135450798544,0), (157818155,913748876794,0), (158363100,179801095358,0), (158498555,873620798419,0), (158668655,55194641794,0), (158703300,923570361983,0),
  (158873400,756525570608,1), (159553800,88346405108,0), (159689255,533931948919,1), (159723900,999160463108,1), (161730455,413547713794,0), (162070655,932413099294,0), (162105300,816251082608,1), (162580955,632852328169,1),
  (163466100,557751600983,0), (164146500,967431284858,1), (164316600,800386493483,0), (164452055,253035400294,1), (164486700,633341702108,1), (164962355,1031333478544,1), (165302555,472340014669,0), (165847500,374842220483,1),
  (166663355,392083857919,0), (166698000,617477112983,1), (166868100,450432321608,1), (167513855,611388472294,0), (168228900,191932839983,0), (168874655,531132315544,1), (169214855,1049997701044,1), (169384955,231571544419,1),
  (169419600,100478149733,0), (169589700,1011292207733,0), (169725155,750436929919,1), (169929900,677202624983,1), (170065355,191443466044,1), (170235455,450876158794,1), (170610300,9023459483,0), (170745755,151315387669,1),
  (170950500,752792726108,1), (171120600,585747934733,1), (171460800,251658351983,0), (171630900,84613560608,0), (172311300,494293244483,0), (172786955,30931152544,1), (172957055,290363845294,1), (173127155,549796538044,1),
  (173161800,736928136983,1), (173297255,809229230794,0), (174147755,1028533845169,1), (174522600,478428655358,1), (175032900,1055153130608,1), (175203000,888108339233,0), (175678655,129851531794,1), (175848755,389284224544,0),
  (175883400,219929173733,1), (176223600,963698440358,1), (177549755,827893453294,1), (177924600,371109375983,0), (178400255,1047198067669,1), (178605000,780789059858,1), (178740455,488204603794,0), (179625600,856379160983,1),
  (180441455,926813832544,0), (180816300,764924470733,0), (180951755,627253061419,1), (181291955,68259597544,0), (181326600,263790096608,0), (181666800,1007559363233,1), (182007000,673469780483,1), (182177100,506424989108,0),
  (182312555,546996904669,0), (183163055,766301519044,0), (183503255,207308055169,1), (183673355,466740747919,1), (184353755,426612669544,1), (184523855,686045362294,0), (184558500,323515608608,0), (184728600,156470817233,0),
  (185204255,645917283919,1), (185374355,905349976669,1), (185749200,232060918358,1), (187075355,266100356044,0), (187755755,225972277669,0), (187790400,383241120608,1), (188811000,458831221733,0), (188981100,291786430358,1),
  (189151200,124741638983,1), (189321300,1035555696983,1), (190137155,624453428044,1), (190171800,200331740108,1), (190817555,584325349669,1), (190987655,843758042419,0), (191022300,442966632608,0), (191157755,25331885794,1),
  (191702700,852646316483,1), (192688655,204508421794,1), (192893400,761191626233,0), (193063500,594146834858,1), (193709255,683245728919,0), (194084100,669736935983,0), (194219555,383684957794,0), (194389655,643117650544,1),
  (194934600,912371828483,0), (195410255,43996108294,1), (195444900,411237454358,1), (195785100,77147871608,0), (196090655,3868029919,1), (196260755,263300722669,1), (196295400,653872346858,1), (196465500,486827555483,0)])
private lemma orb11_ok : OrbitValid orb11 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb12 : Orbit := (25221897075375, 3286191694108, [
  (713795,11392988521394,0), (918540,469200592183,1), (1224720,24752100633583,1), (1326155,21918490158044,0), (1938515,7222094719319,1), (3367980,18179121395758,1), (4081775,18839453372219,1), (4898880,13484136225883,0),
  (5612675,19931310388469,1), (6123600,9728148089983,0), (7755935,6326771965994,1), (8368295,16852273602644,0), (8573040,2216171818183,0), (8879220,1277174784208,1), (9797760,23682080757658,1), (9899195,17944130618894,1),
  (10103940,22743083723683,0), (11123915,13773236816819,1), (11328660,18987095587783,1), (11634840,18048098553808,0), (12042455,4339592196419,1), (12348635,9602343014744,0), (14696640,8658128214058,1), (15410435,11786057047244,1),
  (15716615,17048807865569,0), (16533720,3024146010208,1), (17247515,18140664881819,1), (17452260,207154908283,1), (17859875,3444269443094,0), (18064620,23551057915708,0), (18166055,8707020261419,0), (18472235,13969771079744,0),
  (18778415,19232521898069,0), (19084595,24495272716394,1), (19289340,19795069779808,1), (19390775,4536126459344,0), (19696955,9798877277669,0), (22044960,11344096474033,1), (22146395,1457089673519,1), (22963500,8527105372108,0),
  (24188220,4771117236208,1), (24289655,13074448326419,1), (24902015,23599949963069,1), (25106760,1954126134283,1), (25208195,3640803706019,0), (25719120,76132066333,1), (25820555,14166305342669,1), (26739095,4732660722269,0),
  (27045275,9995411540594,0), (27556200,19664046937858,1), (28168560,17786052869908,1), (28576175,11087268556844,1), (30311820,11213073632083,1), (30618000,10274076598108,1), (31331795,8008231771019,0), (32148900,5579091428233,1),
  (32862695,9100088787269,1), (33067440,2762100326308,0), (33475055,19625590423919,0), (35005955,20717447440169,0), (35210700,21411018163858,1), (35924495,11283802819769,1), (36129240,18594027061933,1), (36230675,16546553638094,1),
  (37047780,15777035960008,0), (37149215,7112909017694,0), (37761575,17638410654344,1), (38067755,22901161472669,1), (38884860,10143053756158,0), (39191040,9204056722183,0), (39292475,18730267670594,1), (39904835,4033872231869,1),
  (40415760,5448068586283,0), (41028120,3570074518333,1), (41129555,25084875505169,0), (41640480,1692080450383,1), (44803715,12572194098944,0), (45008460,16585010152033,1), (47559335,9493157313119,0), (48070260,7195039812283,0),
  (49294980,3439051676383,0), (49601160,2500054642408,1), (50621135,11676871345619,0), (50927315,16939622163944,1), (51233495,22202372982269,0), (51539675,2243226725219,1), (51845855,7505977543544,0), (52050600,20209975445983,0),
  (53275320,16453987310083,1), (53989115,19123336196444,1), (56030940,8003014004308,1), (56337120,7064016970333,1), (56744735,16044299410619,0), (57969455,11873405608544,0), (58786560,24773937773908,0), (63174515,452581218569,1),
  (63480695,5715332036894,0), (65216340,5055000060433,0), (65522520,4116003026458,1), (66848675,13161796887719,0), (67359600,23703917897983,1), (68073395,8990903085644,1), (68379575,14253653903969,1), (69196680,18069935694133,0),
  (69809040,16191941626183,1), (69910475,15345510920219,1), (70727580,13374950524258,1), (71135195,11174617118144,1), (71339940,11496956456308,1), (72053735,1740972497744,0), (72564660,7740968320408,1), (72870840,6801971286433,1),
  (73177020,5862974252458,0), (74095560,3045983150533,1), (74707920,1167989082583,1), (75014100,228992048608,0), (76034075,19712938985219,0), (76340255,24975689803544,0), (76952615,10279294364819,0), (77157360,18877909886158,0),
  (77463540,17938912852183,0), (78994440,13243927682308,1), (79095875,21896653017719,0), (80320595,17725759215644,1), (80525340,8548942512433,0), (80626775,22988510033969,1), (81443880,5731951410508,1), (81750060,4792954376533,0),
  (82157675,24080367050219,0), (82362420,2914960308583,1), (82770035,9383971611494,0), (83076215,14646722429819,0), (83280960,97969206658,1), (83382395,19909473248144,0), (86750375,2134041023594,0), (87668915,17922293478569,0),
  (88179840,10295913738433,1), (88893635,13751399676494,0), (90016920,4661931534583,1), (90118355,9580505874419,1), (91343075,5409612072344,0), (92873975,6501469088594,0), (93384900,19554861236233,0), (95629595,3422432302769,0),
  (96140520,11103887930458,0), (97365240,7347899794558,0), (97671420,6408902760583,0), (97772855,15039790955669,1), (98385215,343395516944,0), (99303755,16131647971919,1), (100528475,11960754169844,0), (100733220,22240829496208,1),
  (102365555,18315362004419,0), (102570300,16606847292358,1), (102876480,15667850258383,1), (103284095,8881717384019,1), (104202635,24669969838994,0), (105325920,8155873986583,0), (105427355,20499076036919,0), (105938280,6277879918633,0),
  (106244460,5338882884658,1), (106345895,11065431416519,0), (108489155,22682790069419,0), (109306260,21170809620283,1), (109612440,20231812586308,1), (111143340,15536827416433,0), (111857135,4907357844869,0), (112163315,10170108663194,0),
  (112368060,11780839280533,1), (112980420,9902845212583,1), (113694215,11261965679444,0), (114205140,6146857076683,1), (114306575,21787467316094,0), (114612755,1828321059044,1), (115225115,12353822695694,0), (115531295,17616573514019,0),
  (115736040,1451871906808,0), (116143655,2920178075294,1), (116348400,24795774914233,1), (117368375,23971181348594,0), (118491660,18222795676408,0), (118899275,25063038364844,0), (119410200,15405804574483,1), (119817815,15629393744444,1),
  (120736355,6195749124044,1), (121348715,16721250760694,0), (121553460,8832825336658,0), (121654895,21984001579019,0), (123084360,4137840166783,1), (124615260,24664752072283,1), (125533800,21847760970358,1), (126758520,18091772834458,1),
  (127064700,17152775800483,0), (127472315,21088678825694,0), (128289420,13396787664583,1), (128595600,12457790630608,1), (129309395,2221389584894,0), (129514140,9640799528683,1), (129921755,12746891221544,0), (130534115,23272392858194,1),
  (131452655,13838748237794,1), (131657400,3067820290858,1), (132575940,250829188933,0), (132677375,9667854435719,1), (133494480,22655735162383,1), (134106840,20777741094433,1), (134514455,16022462270294,0), (134719200,18899747026483,1),
  (135025380,17960749992508,0), (135331560,17021752958533,0), (135637740,16082755924558,1), (136351535,22377070104869,1), (136963895,7680674666144,0), (137168640,11387770754683,1), (137576255,18206176302794,0), (138393360,7631782618783,1),
  (139311900,4814791516858,1), (139719515,4601637880319,1), (140331875,15127139516969,1), (141250415,5693494896569,1), (141455160,23463709354408,1), (143292240,17829727150558,0), (143393675,17310853549469,1), (144006035,2614458110744,0),
  (144618395,13139959747394,0), (145741680,10317750878758,0), (146047860,9378753844783,0), (146455475,19494567581969,1), (146660220,7500759776833,1), (146761655,24757318400294,1), (147067835,4798172143244,0), (147884940,3744771640933,1),
  (148904915,11152779977819,0), (149517275,21678281614469,1), (150435815,12244636994069,1), (151048175,22770138630719,0), (152477640,14881713206683,1), (153497615,14428351026569,1), (153702360,11125725070783,0), (154314720,9247731002833,0),
  (154416155,4994706406169,0), (155334695,20782958861144,1), (155640875,823812604094,1), (156151800,3613748798983,0), (157171775,1915669620344,1), (157376520,25079657738458,0), (158907420,20384672568583,0), (159213600,19445675534608,1),
  (159621215,18795779091569,1), (159927395,24058529909894,0), (160438320,15689687398708,0), (160744500,14750690364733,1), (161969220,10994702228833,0), (162070655,10453991487419,0), (162683015,20979493124069,0), (163295375,6283097685344,0),
  (163601555,11545848503669,0), (164520095,2112203883269,1), (164826275,7374954701594,1), (165744815,23163207156569,1), (166357175,8466811717844,0), (167174280,20253649726633,1), (167581895,4295917915769,1), (167786640,18375655658683,1),
  (169011360,14619667522783,0), (169317540,13680670488808,0), (169623720,12741673454833,1), (169725155,15913276568669,0), (170643695,6479631948269,0), (170848440,8985685318933,1), (171154620,8046688284958,1), (171460800,7107691250983,1),
  (172073160,5229697183033,1), (172379340,4290700149058,0), (172480775,12834239782844,1), (172786955,18096990601169,1), (173399315,3400595162444,0), (173604060,534712013158,0), (173705495,8663345980769,0), (173910240,24817612054558,1),
  (175542575,15017953815344,0), (176154935,321558376619,1), (176461115,5584309194944,0), (176665860,16366638748783,1), (176767295,10847060013269,1), (176972040,15427641714808,0), (177278220,14488644680833,0), (177992015,6676166211194,1),
  (178604375,17201667847844,0), (179216735,2505272409119,0), (179522915,7768023227444,1), (179727660,6976668409033,1), (180033840,6037671375058,0), (180646200,4159677307108,0), (181053815,8859880243694,1), (181870920,403689171208,1),
  (182890895,15214488078269,1), (183197075,20477238896594,1), (184626540,17174612940808,0), (184932720,16235615906833,1), (185340335,6872700474119,1), (185646515,12135451292444,1), (186463620,11540630736958,0), (187382160,8723639635033,1),
  (187483595,18490059127019,1), (188913060,4028654465158,0), (189014495,19581916143269,0), (189320675,24844666961594,1), (189831600,1211663363233,0), (191770115,16502879357444,0), (192076295,21765630175769,0), (192587220,17982587132833,0),
  (193811940,14226598996933,1), (194831915,18686593389944,1), (196261380,6714622725133,0), (196975175,5082054967469,1), (197792280,2019637555258,0), (199323180,22546549460758,1), (199629360,21607552426783,0), (199935540,20668555392808,0),
  (200649335,17791270636619,1), (201261695,3094875197894,0), (201466440,15973570222933,1), (201772620,15034573188958,0), (201874055,13620376834544,1), (202384980,13156579121008,0), (202792595,4186732214144,0), (204528240,6583599883183,0),
  (205242035,21066841685369,0), (205752960,2827611747283,1), (207691475,12725054081219,0), (207896220,21476529584833,0), (208303835,23250555717869,1), (208814760,18659538482908,1), (210039480,14903550347008,0), (210345660,13964553313033,1),
  (210958020,12086559245083,1), (211059455,20171518932044,0), (211365635,212372674994,0), (212182740,8330571109183,1), (212795100,6452577041233,0), (213202715,6566980509569,1), (213815075,17092482146219,1), (214019820,2696588905333,1),
  (214938360,25101494878783,1), (215039795,12921588344144,1), (215856900,22284503776858,1), (216264515,8750694542069,0), (217081620,18528515640958,1), (219531060,11016539369158,0), (219632495,16197159392894,0), (221674320,4443560131333,1),
  (221980500,3504563097358,1), (223511400,24031475002858,0), (224225195,19472730441644,0), (225042300,19336489832983,0), (225756095,20564587457894,1), (226267020,15580501697083,0), (226980815,16393693655819,0), (227593175,1697298217094,0),
  (228410280,9007522459258,0), (229124075,2789155233344,0), (229328820,6190531357333,0), (230553540,2434543221433,0), (230961155,9143763067919,0), (231472080,24839449194883,0), (232084440,22961455126933,0), (233410595,801975463769,0),
  (233615340,18266469957058,1), (233921520,17327472923083,0), (234533880,15449478855133,0), (234840060,14510481821158,1), (234941495,1893832480019,1), (235146240,13571484787183,0), (235758600,11693490719233,0), (236677140,8876499617308,1),
  (238003295,4077546512519,1), (238208040,4181514447433,0), (239738940,24708426352933,0), (240045120,23769429318958,0), (240452735,20957655983744,1), (240758915,998509726694,0), (241371275,11524011363344,0), (242289815,2090366742944,0),
  (242494560,16257453047158,1), (242902175,12615868379594,1), (243514535,23141370016244,0), (243820715,3182223759194,0), (244331640,10623470843308,0), (245351615,4274080775444,0), (245963975,14799582412094,1), (247188695,10628688610019,0),
  (248005800,24577403510983,0), (249230520,20821415375083,1), (249944315,7549651824194,0), (250149060,18004424273158,0), (250250495,12812402642519,1), (250862855,23337904279169,1), (251679960,13309439103283,1), (251781395,13904259658769,0),
  (252598500,10492448001358,0), (253618475,20258867493344,1), (255354120,2041474695583,1), (256374095,17179830707519,1), (256885020,22568386601083,1), (258109740,18812398465183,1), (259129715,14100793921694,0), (259742075,24626295558344,1),
  (261272975,496255499219,0), (262702440,4727442955558,0), (263110055,6850863333794,0), (264028595,22639115788769,1), (264334775,2679969531719,1), (265458060,21498366725158,1), (266070420,19620372657208,0), (266171855,9034577366294,0),
  (266988960,16803381555283,1), (267090395,24822829821269,0), (267907500,13986390453358,0), (268315115,20651936019194,0), (268927475,5955540580469,0), (270152195,1784646778394,0), (271989275,8139254612969,0), (272194020,840431977708,0),
  (273213995,3968360810894,0), (273418740,22306340917183,1), (273520175,9231111629219,0), (274337280,19489349815258,1), (274643460,18550352781283,0), (275969615,889324025069,0), (276480540,12916370577433,0), (276581975,11414825661719,1),
  (277500515,1981181041319,1), (278112875,12506682677969,0), (279337595,8335788875894,1), (280154700,1648406169733,1), (281480855,19953147528794,1), (282910320,18419329939333,0), (283011755,21045004545044,1), (283930295,11611359924644,0),
  (284747400,12785347735483,0), (285359760,10907353667533,0), (286278300,8090362565608,1), (287809200,3395377395733,1), (288216815,9624180155069,0), (290666255,1282392550919,0), (291278615,11807894187569,1), (292197155,2374249567169,0),
  (292401900,14532318961483,1), (292708080,13593321927508,0), (293320440,11715327859558,1), (293421875,23425252840469,1), (294238980,8898336757633,0), (294340415,13991608220069,1), (294952775,24517109856719,0), (295463700,5142348621733,0),
  (295769880,4203351587758,1), (296177495,20346216054644,1), (297606960,23791266459283,1), (297913140,22852269425308,0), (298219320,21913272391333,0), (298831680,20035278323383,0), (299137860,19096281289408,0), (299239295,22529930087144,1),
  (300056400,16279290187483,1), (301382555,8925391664669,1), (301688735,14188142482994,1), (302199660,9706310949658,1), (302505840,8767313915683,1), (304036740,4072328745808,1), (305056715,21634607333819,0), (305261460,316340609908,0),
  (305873820,23660243617333,0), (306486180,21782249549383,0), (306587615,22726464350069,0), (306792360,20843252515408,1), (308424695,3859175109269,1), (308629440,15209270311558,0), (308730875,9121925927594,1), (309037055,14384676745919,1),
  (310466520,9575288107708,1), (311180315,780138323444,0), (311486495,6042889141769,1), (312303600,3941305903858,0), (313935935,22922998612994,1), (314242115,2963852355944,1), (316079195,9318460190519,0), (316896300,15078247469608,1),
  (318121020,11322259333708,0), (318427200,10383262299733,1), (319651920,6627274163833,0), (320671895,12594031239269,1), (321182820,1932288993958,0), (322407540,23398197933433,0), (322713720,22459200899458,1), (323427515,9514994453444,0),
  (324039875,20040496090094,1), (324346055,81349833044,1), (324550800,16825218695608,1), (325264595,15869602288019,0), (325469340,14008227593683,1), (325775520,13069230559708,1), (326387880,11191236491758,1), (327407855,2265063865544,1),
  (328224960,5557254287908,1), (328326395,18053316320519,1), (329244935,8619671700119,0), (329857295,19145173336769,1), (330062040,25145169159433,0), (330368220,24206172125458,1), (331286760,21389181023533,1), (331388195,20237030353019,0),
  (332817660,16694195853658,1), (333123840,15755198819683,1), (333837635,11895242748869,0), (336287075,3553455144719,1), (337511795,24604458418019,1), (338635080,24075149283508,0), (338941260,23136152249533,0), (339348875,5737169177219,0),
  (339655055,10999919995544,0), (340267415,21525421632194,1), (340472160,18441167079658,0), (340778340,17502170045683,0), (341185955,12091777011794,0), (341390700,15624175977733,0), (341798315,22617278648444,0), (342410675,7920883209719,0),
  (342615420,11868187841833,0), (344860115,24800992680944,1), (345371040,3417214536058,0), (345778655,15367348060544,1), (346084835,20630098878869,0), (346391015,670952621819,0), (346595760,24883123475533,1), (348126660,20188138305658,1),
  (348228095,7025560456394,0), (349045200,17371147203733,0), (350269920,13615159067833,1), (351800820,8920173897958,1), (352107000,7981176863983,0), (352820795,10301131505144,0), (353331720,4225188728083,0), (353637900,3286191694108,0)])
private lemma orb12_ok : OrbitValid orb12 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb13 : Orbit := (126109485376875, 69530488653562, [
  (7449755,31206794007266,0), (7654500,96826914059812,1), (9185400,51842404990312,0), (12042455,101304014450516,1), (13778100,42998363158687,1), (21227855,115388969960141,1), (22963500,25310279495437,0), (24494400,106435255802812,0),
  (30413255,3364440092891,0), (32148900,7622195832187,0), (41334300,116043597545812,1), (44191355,87546616045766,1), (45927000,107199555714187,1), (53376755,101631571555391,0), (59705100,80667430219312,0), (62562155,115716527065016,1),
  (62766900,116807897457187,1), (64297800,71823388387687,1), (67154855,59704262131391,0), (71747555,3691997197766,0), (75014100,9150795654937,0), (76340255,73789217641016,1), (87261300,27603179229562,0), (90118355,31861908217016,1),
  (94915800,54899604635812,0), (96446700,9915095566312,1), (99303755,45946863726641,1), (103896455,116044084169891,0), (105632100,118336497279937,0), (110224800,109492455448312,1), (113286600,19523437309312,1), (122267255,18104509812266,1),
  (122472000,1835353646062,0), (124002900,82960329953437,1), (125533800,37975820883937,1), (126859955,88201730255516,0), (128595600,74116288121812,1), (131452655,32189465321891,1), (140842800,92568671696437,1), (145230755,116371641274766,0),
  (151559100,29896078963687,0), (154416155,4347111407516,1), (157682700,102177013439437,0), (159008855,74444331850766,1), (160744500,12207995300437,0), (163601555,18432066917141,0), (168194255,88529287360391,0), (169929900,120629397014062,0),
  (177379655,102614242870016,0), (192893400,76409187855937,1), (195750455,4674668512391,0), (197486100,67565146024312,1), (199017000,22580636954812,0), (200343155,74771888955641,1), (202078800,58721104192687,0), (204935855,18759624022016,0),
  (209733300,86017529598937,0), (212795100,122157996836812,1), (215856900,32188978697812,0), (218918700,68329445935687,0), (225042300,14500895034562,0), (227899355,117026755484516,1), (235758600,77937787678687,1), (237084755,5002225617266,1),
  (246270155,19087181126891,1), (248005800,96390171253312,0), (250862855,89184401570141,1), (251067600,6421153114312,1), (254129400,42561620352187,0), (255660300,123686596659562,1), (258722100,33717578520562,0), (260048255,103269357079766,1),
  (266376600,61014003926812,0), (273826355,61342047655766,1), (274031100,88310429333062,1), (277092900,124450896570937,1), (278419055,5329782722141,0), (283011755,75427003165391,1), (286278300,106762812907687,1), (287604455,19414738231766,1),
  (289340100,16793794768687,0), (292197155,89511958675016,1), (296789855,33499693741391,1), (296994600,44090220174937,1), (301382555,103596914184641,0), (301587300,35246178343312,0), (310772700,17558094680062,0), (312303600,98683070987437,0),
  (315160655,61669604760641,0), (315365400,8714052848437,1), (318427200,44854520086312,0), (319753355,5657339827016,1), (329143500,108291412730437,0), (330674400,63306903660937,0), (332205300,18322394591437,1), (333531455,89839515779891,0),
  (338124155,33827250846266,0), (351902255,118009426799141,1), (353637900,19086694502812,1), (356494955,61997161865516,0), (359761500,91367628978562,1), (361087655,5984896931891,1), (365680355,76082117375141,1), (367416000,118664054384812,1),
  (374865755,90167072884766,0), (375070500,19850994414187,0), (376601400,100975970721562,1), (381194100,92131928889937,0), (382725000,47147419820437,0), (388643855,48239763460766,1), (391910400,29459336157187,1), (393236555,118336983904016,1),
  (396503100,20615294325562,1), (397829255,62324718970391,1), (401095800,11771252493937,0), (407014655,76409674480016,1), (411607355,20397409546391,1), (416404800,66364103306437,1), (417935700,21379594236937,0), (420792755,34482365056016,0),
  (425385455,104579585499266,0), (429978155,48567320565641,0), (431713800,120956954118937,0), (439163555,62652276075266,1), (439368300,22143894148312,1), (443961000,13299852316687,0), (445491900,94424828624062,0), (448348955,76737231584891,0),
  (450084600,85580786792437,0), (452941655,20724966651266,1), (456208200,31752235891312,0), (457739100,112877212198687,1), (462127055,34809922160891,0), (466719755,104907142604141,1), (468455400,50204619465937,1), (471312455,48894877670516,0),
  (471517200,86345086703812,1), (475905155,118992098113766,1), (476109900,77501044872187,0), (479171700,113641512110062,0), (485090555,6967568246516,1), (491418900,5984410307812,0), (492949800,87109386615187,1), (494275955,21052523756141,0),
  (503461355,35137479265766,0), (505197000,105561770189812,1), (506727900,60577261120312,0), (512646755,49222434775391,0), (514382400,87873686526562,1), (517239455,119319655218641,1), (518975100,79029644694937,0), (521832155,63307390285016,1),
  (526424855,7295125351391,1), (531222300,97482028269562,1), (534284100,7513010130562,1), (535610255,21380080861016,1), (543469500,115934411844187,0), (545000400,70949902774687,1), (553981055,49549991880266,1), (558573755,119647212323516,0),
  (561840300,80558244517687,0), (563166455,63634947389891,0), (567759155,7622682456266,1), (569494800,107854669923937,1), (572351855,77719902899516,0), (577149300,9041609953312,0), (581537255,91804858409141,0), (584803800,36338035359562,1),
  (586129955,35792593475516,1), (590722655,105889813918766,1), (590927400,108618969835312,1), (595315355,49877548985141,1), (598581900,9805909864687,0), (599908055,119974769428391,1), (604500755,63962504494766,1), (604705500,82086844340437,0),
  (609093455,7950239561141,0), (616952700,100539227915062,0), (618278855,22035195070766,1), (622871555,92132415514016,1), (632056955,106217371023641,1), (632261700,29022593350687,1), (636649655,50205106090016,0), (636854400,20178551519062,1),
  (639916200,56319018756937,0), (641242355,120302326533266,0), (642978000,92459485994812,1), (645835055,64290061599641,1), (650632500,119755911401062,0), (652163400,74771402331562,0), (653694300,29786893262062,0), (655020455,78375017109266,1),
  (656756100,65927360499937,1), (665941500,48239276836687,1), (667472400,3254767767187,1), (672065100,120520211312437,1), (675126900,30551193173437,0), (676657800,111676169480812,1), (681250500,102832127649187,0), (684312300,12863109510187,1),
  (687169355,64617618704516,0), (696354755,78702574214141,0), (696559500,31315493084812,0), (702683100,103596427560562,0), (705540155,92787529723766,1), (707275800,94752385728937,1), (710132855,36775264790141,0), (713399400,40923834827812,0),
  (717992100,32079792996187,1), (719318255,50860220299766,1), (719523000,113204769303562,1), (723910955,120957440743016,1), (728503655,64945175809391,0), (733096355,8932910875766,0), (733301100,86672643808687,1), (751467155,37102821895016,1),
  (756059855,107200042338266,0), (756264600,42452434650562,1), (760652555,51187777404641,0), (765245255,121284997847891,1), (766980900,105889327294687,0), (769837955,65272732914266,1), (774430655,9260467980641,1), (779228100,124341710869312,0),
  (783616055,23345423490266,1), (783820800,115497669037687,1), (792801455,37430378999891,0), (794537100,52825076304937,1), (797598900,88965543542812,1), (800660700,125106010780687,0), (801986855,51515334509516,0), (803722500,35136992641687,0),
  (811172255,65600290019141,1), (811377000,62433418047937,1), (812907900,17448908978437,0), (815764955,9588025085516,1), (824950355,23672980595141,1), (826686000,117026268860437,0), (834135755,37757936104766,0), (838728455,107855156548016,1),
  (841995000,45509634296062,0), (843321155,51842891614391,0), (845056800,81650101533937,1), (847913855,121940112057641,1), (849649500,72806059702312,1), (852711300,108946526940187,0), (855773100,18977508801187,1), (857099255,9915582190391,1),
  (857304000,100102485108562,1), (858834900,55117976039062,1), (863427600,46273934207437,0), (864958500,1289425137937,0), (866284655,24000537700016,1), (870877355,94097758143266,1), (880062755,108182713652891,1), (883329300,92022743188312,0),
  (884655455,52170448719266,1), (889248155,122267669162516,1), (893840855,66255404228891,0), (898638300,20506108623937,0), (903026255,80340359738516,1), (906292800,47802534030187,1), (907618955,24328094804891,0), (912211655,94425315248141,1),
  (917009100,111239426674312,1), (921601800,102395384842687,1), (925989755,52498005824141,1), (926194500,93551343011062,1), (929256300,3582324872062,0), (930582455,122595226267391,0), (932318100,39722792109937,0), (938441700,112003726585687,0),
  (939972600,67019217516187,0), (944360555,80667916843391,0), (944565300,58175175684562,1), (953750700,40487092021312,0), (958138655,38740607419391,0), (958343400,31643050189687,0), (962731355,108837827862641,0), (976509455,66910518438641,0),
  (981102155,10898253505016,1), (985694855,80995473948266,1), (987430500,59703775507312,1), (994880255,95080429457891,1), (999472955,39068164524266,1), (1001208600,33171650012437,0), (1017843755,67238075543516,0), (1019579400,123904968062812,1),
  (1024172100,115060926231187,0), (1027029155,81323031053141,0), (1027233900,25091908092187,0), (1034888400,52388333498437,1), (1036214555,95407986562766,0), (1039481100,43544291666812,0), (1040807255,39395721629141,0), (1041012000,124669267974187,1),
  (1044073800,34700249835187,0), (1045399955,109492942072391,1), (1054585355,123577897582016,0), (1057851900,8168124340312,0), (1059382800,89293100647687,0), (1060913700,44308591578187,1), (1062444600,125433567885562,0), (1068363455,81650588158016,1),
  (1070099100,26620507914937,1), (1072956155,25638323224391,0), (1073160900,62760975152812,1), (1074691800,17776466083312,1), (1077548855,95735543667641,1), (1080815400,90057400559062,0), (1082141555,39723278734016,0), (1086939000,36228849657937,0),
  (1088469900,117353825965312,1), (1090000800,72369316895812,1), (1093062600,108509784133687,0), (1095919655,123905454686891,0), (1100512355,67893189753266,1), (1100717100,9696724163062,0), (1105105055,11880924819641,1), (1105309800,852682331437,0),
  (1114290455,25965880329266,1), (1114495200,109274084045062,0), (1116026100,64289574975562,0), (1118883155,96063100772516,0), (1122149700,10461024074437,0), (1123475855,40050835838891,1), (1125211500,46601491312312,0), (1128068555,110148056282141,0),
  (1132661255,54135791348516,0), (1134396900,28913407649062,0), (1141846655,68220746858141,1), (1148175000,2381282154187,0), (1149705900,83506258461562,0), (1155624755,26293437434141,1), (1157360400,110802683867812,1), (1158891300,65818174798312,1),
  (1160217455,96390657877391,0), (1161953100,101958642036187,0), (1163484000,56974132966687,1), (1164810155,40378392943766,1), (1178588255,124560568896641,1), (1178793000,111566983779187,0), (1183385700,102722941947562,0), (1184916600,57738432878062,1),
  (1186447500,12753923808562,1), (1189509300,48894391046437,1), (1195632900,121175325522187,1), (1200225600,112331283690562,0), (1201551755,96718214982266,1), (1206144455,40705950048641,1), (1210737155,110803170491891,1), (1212472800,4674181888312,0),
  (1215329855,54790905558266,1), (1215534600,40814649126187,1), (1218596400,76955116364062,0), (1220127300,31970607294562,0), (1221658200,113095583601937,0), (1223189100,68111074532437,1), (1224515255,68875861067891,1), (1249214400,60031332612187,1),
  (1253807100,51187290780562,1), (1256664155,55118462663141,0), (1261461600,78483716186812,1), (1265849555,69203418172766,1), (1266054300,69639674355187,1), (1272177900,15811123454062,1), (1275034955,83288373682391,0), (1279832400,43107548860312,1),
  (1284220355,97373329192016,0), (1293405755,111458284701641,1), (1297998455,55446019768016,0), (1302591155,125543240211266,1), (1307183855,69530975277641,0), (1316369255,83615930787266,1), (1327290300,35792106851437,1), (1330147355,41688621363266,0),
  (1331883000,26948065019812,0), (1339332755,55773576872891,0), (1339537500,54244490426062,0), (1344130200,45400448594437,1), (1345661100,415939524937,1), (1348518155,69858532382516,1), (1348722900,36556406762812,1), (1357703555,83943487892141,0),
  (1360970100,55008790337437,0), (1362296255,27931222958516,0), (1365562800,46164748505812,0), (1371481655,42016178468141,1), (1373217300,73461173912062,0), (1376074355,112113398911391,1), (1380871800,100757599318312,1), (1382402700,55773090248812,1),
  (1388526300,1944539347687,1), (1389852455,70186089487391,1), (1391588100,38085006585562,0), (1396180800,29240964753937,0), (1402304400,101521899229687,1), (1408223255,98356000506641,1), (1409958900,2708839259062,0), (1412815955,42343735573016,1),
  (1414551600,119974282804312,0), (1417408655,112440956016266,1), (1420675200,66145731903187,0), (1422001355,56428691082641,0), (1426594055,416426149016,0), (1431186755,70513646592266,1), (1435984200,120738582715687,1), (1437515100,75754073646187,1),
  (1440372155,84598602101891,0), (1440576900,111894540884062,1), (1443638700,21925522745062,1), (1444964855,28586337168266,1), (1454150255,42671292677891,0), (1454355000,85362415389187,0), (1455885900,40377906319687,0), (1458742955,112768513121141,0),
  (1460478600,31533864488062,0), (1467928355,743983253891,0), (1477113755,14828938763516,1), (1492627500,95735057043562,0), (1498751100,41906506142437,0), (1500282000,123031482449812,0), (1501812900,78046973380312,1), (1506405600,69202931548687,0),
  (1507936500,24218422479187,0), (1509262655,1071540358766,1), (1510998300,60358889717062,0), (1518448055,15156495868391,0), (1521714600,123795782361187,0), (1523040755,85253716311641,0), (1523245500,78811273291687,0), (1536818855,43326406887641,1),
  (1541616300,43435105965187,0), (1543147200,124560082272562,1), (1544678100,79575573203062,0), (1549270800,70731531371437,0), (1550596955,1399097463641,0), (1552332600,106871998609312,0), (1555189655,71496317906891,1), (1555394400,16902980470312,0),
  (1564579800,125324382183937,1), (1573560455,99666228926141,1), (1575296100,62651789451187,0), (1578153155,43653963992516,0), (1587338555,57738919502141,0), (1587543300,81104173025812,0), (1601116655,15811610078141,1), (1601321400,54572047530937,1),
  (1605709355,85908830521391,0), (1616630400,109164898343437,1), (1619487455,43981521097391,0), (1628672855,58066476607016,1), (1631939400,37648263779062,0), (1637858255,72151432116641,0), (1639593900,64944689185312,0), (1648779300,47256605522062,1),
  (1651636355,30224122692641,0), (1653372000,38412563690437,0), (1656433800,74553030928312,1), (1659495600,110693498166187,1), (1660821755,44309078202266,1), (1665619200,56864947265062,1), (1668681000,93005414502937,1), (1670007155,58394033711891,1),
  (1674599855,2381768778266,0), (1677866400,75317330839687,1), (1679192555,72478989221516,1), (1683785255,16466724287891,1), (1683990000,21488779938562,1), (1687051800,57629247176437,1), (1688377955,86563944731141,1), (1692970655,30551679797516,1),
  (1697563355,100648900240766,1), (1702360800,112222097988937,1), (1703891700,67237588919437,0), (1706748755,114733855750391,1), (1711341455,58721590816766,1), (1715934155,2709325883141,1), (1720731600,76845930662437,0), (1729712255,86891501836016,0),
  (1729917000,59157846999187,1), (1732978800,95298314237062,1), (1734304955,30879236902391,0), (1736040600,5329296098062,0), (1742164200,77610230573812,1), (1743490355,44964192412016,1), (1748083055,115061412855266,1), (1754411400,96062614148437,0),
  (1757473200,6093596009437,0), (1759004100,87218572316812,1), (1761861155,73134103431266,1), (1766453855,17121838497641,0), (1768189500,69530488653562,1)])
private lemma orb13_ok : OrbitValid orb13 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb14 : Orbit := (42036495125625, 1743078013328, [
  (3061800,22925104128578,0), (4387955,2918589363379,0), (7654500,12661648175828,1), (9185400,23252661233453,0), (10716300,33843674291078,0), (12042455,16020873558379,1), (15309000,23580218338328,1), (16839900,34171231395953,1),
  (18370800,2725749327953,1), (19696955,29123157753379,1), (19901700,13316762385578,1), (21432600,23907775443203,1), (24494400,3053306432828,1), (27351455,188946822754,0), (30618000,3380863537703,0), (32148900,13971876595328,1),
  (33679800,24562889652953,1), (35005955,13291231017754,1), (35210700,35153902710578,1), (39803400,24890446757828,1), (41334300,35481459815453,1), (42660455,26393515212754,0), (44396100,14626990805078,1), (50314955,39495799407754,0),
  (50519700,14954547909953,0), (53581500,36136574025203,0), (55112400,4691091957203,1), (57969455,10561588477129,0), (59705100,36464131130078,1), (64297800,26200675177328,1), (65623955,23663872672129,0), (65828700,36791688234953,1),
  (73278455,36766156867129,1), (75014100,16264776329453,0), (78075900,37446802444703,0), (80932955,7831945936504,0), (84199500,37774359549578,1), (85730400,6328877481578,0), (87261300,16919890539203,0), (88587455,20934230131504,1),
  (91854000,6656434586453,1), (93384900,17247447644078,0), (94915800,27838460701703,1), (96241955,34036514326504,1), (102570300,38757030864203,1), (103896455,5102303395879,1), (104101200,7311548796203,1), (107163000,28493574911453,0),
  (108693900,39084587969078,1), (110224800,7639105901078,0), (111550955,18204587590879,0), (111755700,18230118958703,1), (114817500,39412145073953,1), (116348400,7966663005953,0), (117879300,18557676063578,1), (119205455,31306871785879,0),
  (119410200,29148689121203,1), (122472000,8294220110828,1), (125533800,29476246226078,0), (126859955,2372660855254,0), (127064700,40067259283703,1), (131657400,29803803330953,0), (133188300,40394816388578,0), (134514455,15474945050254,0),
  (139311900,40722373493453,1), (142168955,28577229245254,1), (142373700,19867904483078,0), (146966400,9604448530328,0), (148497300,20195461587953,0), (149823455,41679513440254,0), (150028200,30786474645578,0), (151559100,41377487703203,1),
  (154620900,20523018692828,1), (156151800,31114031750453,1), (157477955,12745302509629,1), (157682700,41705044808078,0), (159213600,10259562740078,0), (163806300,42032601912953,1), (165132455,25847586704629,1), (165337200,10587119844953,1),
  (166868100,21178132902578,0), (168399000,31769145960203,0), (171460800,10914676949828,1), (172786955,38949870899629,1), (172991700,21505690007453,0), (180441455,10015659969004,1), (180646200,32424260169953,0), (182177100,978778101953,0),
  (183708000,11569791159578,1), (185238900,22160804217203,1), (188095955,23117944164004,0), (188300700,1306335206828,1), (191362500,22488361322078,1), (192893400,33079374379703,0), (195750455,36220228359004,0), (199017000,33406931484578,0),
  (200547900,1961449416578,1), (203404955,7286017428379,1), (209733300,23471032636703,0), (211059455,20388301623379,1), (214326000,13207576683953,0), (215856900,23798589741578,0), (217387800,34389602799203,1), (218713955,33490585818379,0),
  (221980500,24126146846453,0), (223511400,34717159904078,0), (225042300,3271677836078,1), (226368455,4556374887754,1), (226573200,13862690893703,1), (231165900,3599234940953,0), (232696800,14190247998578,0), (234022955,17658659082754,0),
  (234227700,24781261056203,0), (235758600,35372274113828,0), (237289500,3926792045828,0), (238820400,14517805103453,1), (240351300,25108818161078,0), (241677455,30760943277754,0), (241882200,35699831218703,1), (246474900,25436375265953,1),
  (248005800,36027388323578,1), (249331955,1826732347129,1), (249536700,4581906255578,1), (254129400,36354945428453,1), (255660300,4909463360453,1), (256986455,14929016542129,0), (261783900,5237020465328,0), (263314800,15828033522953,1),
  (264640955,28031300737129,1), (264845700,26419046580578,0), (266376600,37010059638203,0), (267907500,5564577570203,1), (269438400,16155590627828,0), (270969300,26746603685453,1), (272295455,41133584932129,1), (275562000,16483147732703,0),
  (277092900,27074160790328,0), (278623800,37665173847953,1), (279949955,12199374001504,1), (280154700,6219691779953,0), (283216500,27401717895203,0), (284747400,37992730952828,0), (286278300,6547248884828,0), (287604455,25301658196504,1),
  (287809200,17138261942453,1), (289340100,27729275000078,0), (292401900,6874805989703,1), (295258955,38403942391504,1), (301587300,28384389209828,1), (302913455,9469731460879,1), (303118200,38975402267453,1), (306180000,18120933257078,1),
  (307710900,28711946314703,1), (310567955,22572015655879,0), (310772700,7857477304328,0), (318222455,35674299850879,0), (318427200,18776047466828,1), (321489000,39958073582078,1), (324550800,19103604571703,1), (325876955,6740088920254,1),
  (326081700,29694617629328,0), (327612600,40285630686953,0), (329143500,8840148618953,0), (332205300,30022174734203,0), (333531455,19842373115254,1), (339859800,40940744896703,1), (341185955,32944657310254,0), (342921600,20086275886328,0),
  (344452500,30677288943953,1), (345983400,41268302001578,0), (348840455,4010446379629,0), (349045200,20413832991203,0), (353637900,10150377038453,0), (356494955,17112730574629,0), (356699700,31332403153703,1), (359761500,10477934143328,0),
  (361292400,21068947200953,0), (362823300,31659960258578,0), (364149455,30215014769629,1), (364354200,214478190578,0), (371803955,1280803839004,1), (375070500,32315074468328,0), (376601400,869592400328,1), (379458455,14383088034004,0),
  (379663200,22051618515578,0), (381194100,32642631573203,1), (382725000,1197149505203,1), (384255900,11788162562828,1), (385786800,22379175620453,0), (387112955,27485372229004,1), (387317700,32970188678078,1), (393441300,33297745782953,0),
  (394767455,40587656424004,0), (394972200,1852263714953,1), (396503100,12443276772578,1), (398034000,23034289830203,1), (399564900,33625302887828,0), (402421955,11653445493379,0), (408750300,13098390982328,1), (410076455,24755729688379,1),
  (410281200,23689404039953,1), (413343000,2834935029578,0), (414873900,13425948087203,1), (416404800,24016961144828,0), (417730955,37858013883379,1), (417935700,34607974202453,0), (425590200,3490049239328,0), (427121100,14081062296953,0),
  (428652000,24672075354578,1), (433039955,22026087147754,0), (434775600,24999632459453,0), (436306500,35590645517078,0), (437837400,4145163449078,0), (439368300,14736176506703,1), (440694455,35128371342754,0), (440899200,25327189564328,0),
  (443961000,4472720553953,1), (447022800,25654746669203,0), (448348955,6194160412129,0), (450084600,4800277658828,1), (453146400,25982303774078,1), (454677300,36573316831703,0), (456003455,19296444607129,0), (459270000,26309860878953,0),
  (460800900,36900873936578,1), (463657955,32398728802129,1), (463862700,16046404926203,0), (466924500,37228431041453,0), (469986300,16373962031078,0), (471312455,3464517871504,0), (471517200,26964975088703,1), (473048100,37555988146328,0),
  (476109900,16701519135953,0), (478966955,16566802066504,1), (479171700,37883545251203,1), (480702600,6438063183203,1), (482233500,17029076240828,1), (483764400,27620089298453,0), (486621455,29669086261504,1), (488357100,17356633345703,1),
  (491418900,38538659460953,1), (492949800,7093177392953,1), (494275955,734875330879,0), (494480700,17684190450578,1), (497542500,38866216565828,1), (499073400,7420734497828,0), (500604300,18011747555453,1), (501930455,13837159525879,1),
  (502135200,28602760613078,0), (503666100,39193773670703,1), (505197000,7748291602703,0), (506727900,18339304660328,0), (509584955,26939443720879,0), (509789700,39521330775578,1), (512851500,18666861765203,0), (514382400,29257874822828,0),
  (515913300,39848887880453,0), (517239455,40041727915879,1), (517444200,8403405812453,0), (520506000,29585431927703,1), (522036900,40176444985328,1), (523567800,8730962917328,0), (525098700,19321975974953,1), (526629600,29912989032578,1),
  (531222300,19649533079828,0), (532548455,24209801180254,0), (538876800,30568103242328,0), (540202955,37312085375254,0), (540407700,41159116299953,1), (541938600,9713634231953,0), (543469500,20304647289578,0), (546531300,41486673404828,1),
  (547857455,8377874444629,1), (551124000,31223217452078,0), (552654900,41814230509703,0), (554185800,10368748441703,1), (555511955,21480158639629,0), (555716700,20959761499328,0), (557247600,31550774556953,0), (558778500,105292488953,0),
  (560309400,10696305546578,0), (563166455,34582442834629,0), (563371200,31878331661828,1), (569494800,32205888766703,0), (570820955,5648231904004,1), (571025700,760406698703,0), (574087500,21942432813953,0), (575618400,32533445871578,1),
  (577149300,1087963803578,0), (578475455,18750516099004,1), (578680200,11678976861203,0), (583272900,1415520908453,1), (584803800,12006533966078,0), (586129955,31852800294004,0), (587865600,33188560081328,1), (589396500,1743078013328,1)])
private lemma orb14_ok : OrbitValid orb14 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb15 : Orbit := (1077858849375, 641940792949, [
  (305555,865072849757,0), (815855,288348374507,0), (1326155,789482748632,1), (2551500,753926127949,0), (2857055,137168172257,1), (3877655,61578071132,0), (4387955,562712445257,1), (4898255,1063846819382,1),
  (5103000,865911462949,0), (5918855,988256718257,1), (6429155,411532243007,1), (6939455,912666617132,0), (7449755,335942141882,1), (7654500,977896797949,1), (7960055,837076516007,0), (8470355,260352040757,0),
  (9490955,184761939632,1), (10001255,685896313757,1), (10206000,12023283574,0), (10511555,109171838507,1), (11532155,33581737382,0), (12042455,534716111507,0), (12552755,1035850485632,0), (12757500,124008618574,1),
  (14083655,383535909257,0), (15104255,307945808132,1), (15309000,235993953574,0), (16635155,733490081132,1), (17655755,657899980007,0), (17860500,347979288574,1), (19186655,5585403632,0), (20207255,1007854151882,1),
  (20717555,431129676632,1), (22248455,856673949632,1), (22758755,279949474382,0), (22963500,571949958574,1), (23779355,204359373257,0), (24289655,705493747382,1), (25310255,629903646257,0), (25515000,683935293574,1),
  (25820555,53179171007,0), (26330855,554313545132,0), (27351455,478723444007,0), (27861755,979857818132,0), (28066500,795920628574,1), (28372055,403133342882,1), (28882355,904267717007,1), (29392655,327543241757,1),
  (29902955,828677615882,0), (30413255,251953140632,0), (30618000,907905963574,1), (30923555,753087514757,0), (32964755,601907312507,1), (33169500,1019891298574,0), (33475055,25182837257,1), (35721000,54017784199,0),
  (36536855,876271383257,0), (37047155,299546908007,0), (37557455,800681282132,0), (38067755,223956806882,0), (38272500,166003119199,0), (38578055,725091181007,0), (40824000,277988454199,0), (42150155,999455251757,0),
  (42660455,422730776507,0), (43170755,923865150632,0), (43375500,389973789199,0), (43681055,347140675382,1), (44191355,848275049507,1), (44701655,271550574257,1), (45211955,772684948382,1), (45722255,195960473132,1),
  (45927000,501959124199,0), (46232555,697094847257,0), (46742855,120370372007,1), (47253155,621504746132,0), (47763455,44780270882,0), (48478500,613944459199,1), (48784055,1047049019132,1), (49804655,971458918007,1),
  (50314955,394734442757,0), (50825255,895868816882,1), (51030000,725929794199,0), (51335555,319144341632,1), (52356155,243554240507,0), (53376755,167964139382,1), (53581500,837915129199,1), (53887055,669098513507,0),
  (54907655,593508412382,1), (55417955,16783937132,0), (55928255,517918311257,1), (56133000,949900464199,0), (56438555,1019052685382,1), (57969455,366738109007,0), (58479755,867872483132,0), (58684500,1061885799199,1),
  (58990055,291148007882,1), (60010655,215557906757,0), (60520955,716692280882,0), (61031255,139967805632,1), (61236000,96012284824,1), (61541555,641102179757,0), (62051855,64377704507,1), (62562155,565512078632,1),
  (63582755,489921977507,1), (63787500,207997619824,1), (64093055,991056351632,1), (65113655,915466250507,1), (65623955,338741775257,1), (66134255,839876149382,0), (66339000,319982954824,1), (67665155,187561573007,1),
  (68175455,688695947132,0), (68890500,431968289824,1), (69196055,613105846007,0), (70216655,537515744882,1), (71237255,461925643757,0), (71442000,543953624824,1), (71747555,963060017882,1), (72768155,887469916757,1),
  (73788755,811879815632,1), (73993500,655938959824,0), (74299055,235155340382,0), (75319655,159565239257,0), (75829955,660699613382,0), (76545000,767924294824,1), (76850555,585109512257,1), (77360855,8385037007,1),
  (78381455,1010653785257,0), (78891755,433929310007,1), (79096500,879909629824,1), (79402055,935063684132,0), (79912355,358339208882,1), (81443255,783883481882,0), (81648000,991894964824,1), (81953555,207159006632,1),
  (82463855,708293380757,1), (83484455,632703279632,1), (84199500,26021450449,0), (84505055,557113178507,0), (85525655,481523077382,0), (86035955,982657451507,0), (86751000,138006785449,0), (88077155,831477249257,1),
  (89097755,755887148132,1), (89302500,249992120449,1), (90118355,680297047007,0), (90628655,103572571757,0), (91138955,604706945882,0), (91649255,27982470632,0), (91854000,361977455449,1), (92159555,529116844757,0),
  (93180155,453526743632,1), (94200755,377936642507,0), (94405500,473962790449,0), (95221355,302346541382,0), (96241955,226756440257,1), (96957000,585948125449,1), (99508500,697933460449,0), (101344955,926664784007,1),
  (102060000,809918795449,1), (102365555,851074682882,1), (103896455,198760106507,1), (104406755,699894480632,1), (104611500,921904130449,1), (104917055,123170005382,1), (106958255,1049848652507,0), (107163000,1033889465449,0),
  (107468555,473124177257,1), (107978855,974258551382,1), (108489155,397534076132,0), (109509755,321943975007,1), (109714500,68015951074,0), (110020055,823078349132,1), (111040655,747488248007,0), (111550955,170763772757,0),
  (112061255,671898146882,0), (112266000,180001286074,1), (113592155,19583570507,1), (114612755,1021852318757,0), (114817500,291986621074,1), (115633355,946262217632,0), (116143655,369537742382,1), (116653955,870672116507,1),
  (117164255,293947641257,0), (117369000,403971956074,0), (117674555,795082015382,1), (119715755,643901813132,0), (121246655,1069446086132,0), (122472000,627942626074,0), (122777555,417131509757,1), (123798155,341541408632,0),
  (125023500,739927961074,0), (125839355,190361206382,0), (126349655,691495580507,1), (126859955,114771105257,0), (127575000,851913296074,0), (127880555,39181004132,0), (128901155,1041449752382,1), (129411455,464725277132,1),
  (129921755,965859651257,1), (130126500,963898631074,0), (130432055,389135176007,1), (131962955,814679449007,1), (132678000,1075883966074,1), (133493855,162364872632,1), (135024755,587909145632,0), (135229500,110010451699,0),
  (135535055,11184670382,0), (136555655,1013453418632,1), (137065955,436728943382,0), (137781000,221995786699,1), (139107155,285548741132,1), (140332500,333981121699,0), (140638055,711093014132,0), (141658655,635502913007,0),
  (142884000,445966456699,0), (144210155,985457084882,0), (144720455,408732609632,0), (145435500,557951791699,0), (145741055,333142508507,1), (146761655,257552407382,0), (147271955,758686781507,1), (147987000,669937126699,0),
  (148292555,683096680382,1), (149313155,607506579257,1), (149823455,30782104007,1), (150538500,781922461699,1), (151354355,456326377007,0), (152374955,380736275882,0), (152885255,881870650007,0), (153090000,893907796699,0),
  (153395555,305146174757,0), (153905855,806280548882,1), (154926455,730690447757,1), (155641500,1005893131699,1), (155947055,655100346632,1), (156967655,579510245507,0), (157477955,2785770257,1), (158193000,40019617324,1),
  (158498555,1005054518507,0), (159519155,929464417382,0), (160539755,853874316257,0), (160744500,152004952324,1), (161050055,277149841007,0), (161560355,778284215132,1), (162070655,201559739882,1), (162580955,702694114007,1),
  (163091255,125969638757,1), (163296000,263990287324,1), (163601555,627104012882,0), (165642755,475923810632,1), (165847500,375975622324,0), (167683955,324743608382,1), (168194255,825877982507,0), (168399000,487960957324,0),
  (169214855,750287881382,1), (170950500,599946292324,0), (171256055,599107679132,1), (172276655,523517578007,0), (173297255,447927476882,0), (173502000,711931627324,0), (173807555,949061851007,0), (174828155,873471749882,1),
  (176053500,823916962324,1), (176359055,221157173507,0), (177379655,145567072382,0), (178605000,935902297324,1), (178910555,571111345382,0), (179420855,1072245719507,1), (179931155,495521244257,0), (180951755,419931143132,1),
  (181156500,1047887632324,0), (181462055,921065517257,1), (182482655,845475416132,1), (182992955,268750940882,0), (183708000,82014117949,0), (184523855,694295213882,0), (185034155,117570738632,0), (185544455,618705112757,0),
  (186054755,41980637507,0), (186259500,193999452949,0), (187075355,1044249385757,0), (188606255,391934809382,0), (188811000,305984787949,1), (189116555,893069183507,1), (190647455,240754607132,1), (191362500,417970122949,1),
  (191668055,165164506007,1), (192688655,89574404882,0), (193198955,590708779007,0), (193709255,13984303757,0), (193914000,529955457949,1), (195240155,439528576757,0), (196260755,363938475632,0), (196465500,641940792949,1)])
private lemma orb15_ok : OrbitValid orb15 := checkOrbit_sound (by decide +kernel)

set_option maxRecDepth 4096 in
private def orb16 : Orbit := (79402268570625, 78133291208689, [
  (135455,11724410757827,0), (340200,76277134281064,0), (680400,74420977353439,0), (1701000,68852506570564,1), (1836455,32348376620327,1), (2041200,66996349642939,1), (2381400,65140192715314,1), (3061800,61427878860064,0),
  (3537455,52972342482827,1), (3742200,57715565004814,0), (4762800,52147094221939,1), (5238455,73596308345327,1), (5783400,46578623439064,1), (6463800,42866309583814,1), (6804000,41010152656189,0), (6939455,14818005637202,1),
  (7144200,39153995728564,0), (7484400,37297838800939,1), (8164800,33585524945689,1), (8505000,31729368018064,0), (8640455,35441971499702,1), (9525600,26160897235189,1), (9865800,24304740307564,0), (10206000,22448583379939,1),
  (10341455,56065937362202,1), (11566800,15023955669439,1), (11907000,13167798741814,0), (12042455,76689903224702,0), (12247200,11311641814189,1), (12927600,7599327958939,0), (13267800,5743171031314,1), (13608000,3887014103689,0),
  (13743455,17911600516577,1), (13948200,2030857176064,1), (14288400,174700248439,1), (15309000,74008498036189,1), (15444455,38535566379077,1), (16669800,66583870325689,1), (17145455,59159532241577,1), (17690400,61015399542814,1),
  (18030600,59159242615189,0), (18711000,55446928759939,0), (18846455,381229533452,0), (19051200,53590771832314,1), (19391400,51734614904689,1), (20071800,48022301049439,1), (20547455,21005195395952,0), (21092400,42453830266564,0),
  (21432600,40597673338939,1), (21772800,38741516411314,1), (22453200,35029202556064,0), (22793400,33173045628439,1), (23473800,29460731773189,1), (23814000,27604574845564,0), (23949455,62253127120952,0), (24154200,25748417917939,0),
  (24834600,22036104062689,1), (25174800,20179947135064,0), (25515000,18323790207439,1), (25650455,3474824412827,0), (26195400,14611476352189,1), (26875800,10899162496939,1), (27351455,24098790275327,1), (27556200,7186848641689,0),
  (28576800,1618377858814,0), (29052455,44722756137827,1), (29257200,77308332574189,0), (29937600,73596018718939,1), (30618000,69883704863689,1), (30753455,65346722000327,0), (31298400,66171391008439,0), (31638600,64315234080814,0),
  (31978800,62459077153189,0), (32454455,6568419292202,1), (32999400,56890606370314,1), (33679800,53178292515064,1), (34020000,51322135587439,1), (34155455,27192385154702,1), (34360200,49465978659814,0), (35380800,43897507876939,0),
  (35721000,42041350949314,0), (35856455,47816351017202,0), (36061200,40185194021689,0), (36401400,38329037094064,0), (37081800,34616723238814,0), (37557455,68440316879702,1), (37762200,30904409383564,1), (38782800,25335938600689,0),
  (39123000,23479781673064,1), (39258455,9662014171577,1), (39463200,21623624745439,1), (39803400,19767467817814,0), (40483800,16055153962564,0), (40959455,30285980034077,0), (42525000,4918212396814,0), (42660455,50909945896577,0),
  (42865200,3062055469189,0), (43205400,1205898541564,1), (43545600,78752010184564,0), (43885800,76895853256939,0), (44361455,71533911759077,0), (44566200,73183539401689,0), (44906400,71327382474064,0), (45246600,69471225546439,0),
  (45586800,67615068618814,0), (45927000,65758911691189,1), (46062455,12755609050952,0), (46267200,63902754763564,1), (46607400,62046597835939,1), (47287800,58334283980689,1), (47628000,56478127053064,0), (47763455,33379574913452,0),
  (48308400,52765813197814,1), (49329000,47197342414939,1), (49464455,54003540775952,1), (50009400,43485028559689,0), (51165455,74627506638452,0), (51370200,36060400849189,1), (51710400,34204243921564,1), (52390800,30491930066314,1),
  (52866455,15849203930327,1), (53071200,26779616211064,0), (54432000,19354988500564,1), (54567455,36473169792827,1), (55112400,15642674645314,1), (55792800,11930360790064,0), (56133000,10074203862439,0), (56268455,57097135655327,0),
  (56473200,8218046934814,1), (56813400,6361890007189,0), (57153600,4505733079564,1), (57834000,793419224314,1), (57969455,77721101517827,1), (58174200,78339530867314,1), (59535000,70914903156814,1), (59670455,18942798809702,1),
  (59875200,69058746229189,0), (61371455,39566764672202,0), (62937000,52353333880564,0), (63072455,60190730534702,1), (63277200,50497176952939,0), (64297800,44928706170064,1), (64773455,1412427826577,0), (64978200,41216392314814,0),
  (65318400,39360235387189,0), (66339000,33791764604314,1), (66474455,22036393689077,1), (67019400,30079450749064,0), (67359600,28223293821439,0), (68175455,42660359551577,0), (68380200,22654823038564,1), (68720400,20798666110939,1),
  (69060600,18942509183314,0), (69400800,17086352255689,0), (69741000,15230195328064,1), (69876455,63284325414077,0), (70081200,13374038400439,0), (70421400,11517881472814,0), (71101800,7805567617564,0), (71442000,5949410689939,0),
  (71577455,4506022705952,1), (71782200,4093253762314,0), (72462600,380939907064,0), (72802800,77927051550064,0), (73278455,25129988568452,1), (73823400,72358580767189,0), (74503800,68646266911939,1), (74844000,66790109984314,0),
  (74979455,45753954430952,1), (75184200,64933953056689,1), (76204800,59365482273814,1), (76680455,66377920293452,0), (76885200,55653168418564,1), (77225400,53797011490939,1), (77905800,50084697635689,1), (78381455,7599617585327,1),
  (78586200,46372383780439,0), (78926400,44516226852814,1), (79606800,40803912997564,0), (79947000,38947756069939,1), (80082455,28223583447827,0), (80287200,37091599142314,1), (80627400,35235442214689,0), (80967600,33379285287064,1),
  (81307800,31523128359439,1), (81783455,48847549310327,1), (82328400,25954657576564,1), (83008800,22242343721314,0), (83349000,20386186793689,1), (83484455,69471515172827,0), (83689200,18530029866064,0), (84029400,16673872938439,1),
  (85050000,11105402155564,1), (85185455,10693212464702,1), (85390200,9249245227939,0), (85730400,7393088300314,1), (86886455,31317178327202,1), (87091200,79370729160439,0), (88111800,73802258377564,0), (88587455,51941144189702,1),
  (89132400,68233787594689,1), (89472600,66377630667064,0), (89812800,64521473739439,0), (90153000,62665316811814,1), (90288455,72565110052202,1), (90833400,58953002956564,0), (91173600,57096846028939,0), (91513800,55240689101314,0),
  (91854000,53384532173689,1), (91989455,13786807344077,0), (92194200,51528375246064,0), (92534400,49672218318439,0), (92874600,47816061390814,1), (93690455,34410773206577,1), (94235400,40391433680314,0), (94915800,36679119825064,0),
  (95391455,55034739069077,1), (95596200,32966805969814,0), (96276600,29254492114564,1), (96616800,27398335186939,1), (97092455,75658704931577,0), (97297200,23686021331689,0), (97637400,21829864404064,0), (98317800,18117550548814,1),
  (98658000,16261393621189,0), (98793455,16880402223452,0), (99338400,12549079765939,1), (100018800,8836765910689,1), (100494455,37504368085952,1), (101039400,3268295127814,0), (102195455,58128333948452,1), (102400200,75245935987939,0),
  (102740400,73389779060314,0), (103080600,71533622132689,0), (103420800,69677465205064,0), (103761000,67821308277439,0), (103896455,78752299810952,1), (104441400,64108994422189,0), (104781600,62252837494564,0), (105462000,58540523639314,1),
  (105597455,19973997102827,1), (105802200,56684366711689,0), (106142400,54828209784064,1), (106822800,51115895928814,1), (107298455,40597962965327,1), (107503200,47403582073564,1), (108523800,41835111290689,1), (108864000,39978954363064,1),
  (108999455,61221928827827,0), (109204200,38122797435439,0), (109544400,36266640507814,1), (110700455,2443626119702,1), (111925800,23273542014439,1), (112401455,23067591982202,0), (112606200,19561228159189,0), (113286600,15848914303939,0),
  (113967000,12136600448689,0), (114307200,10280443521064,1), (114647400,8424286593439,1), (114987600,6568129665814,0), (115327800,4711972738189,1), (115668000,2855815810564,0), (115803455,64315523707202,1), (116348400,78545770525939,0),
  (116688600,76689613598314,1), (117028800,74833456670689,1), (117369000,72977299743064,1), (117504455,5537220999077,1), (117709200,71121142815439,0), (118729800,65552672032564,0), (119070000,63696515104939,0), (119205455,26161186861577,0),
  (119750400,59984201249689,0), (120090600,58128044322064,0), (120430800,56271887394439,0), (120906455,46785152724077,0), (121111200,52559573539189,1), (122131800,46991102756314,1), (122607455,67409118586577,0), (122812200,43278788901064,0),
  (123152400,41422631973439,1), (123832800,37710318118189,1), (124308455,8630815878452,1), (124853400,32141847335314,0), (125874000,26573376552439,1), (126009455,29254781740952,1), (126214200,24717219624814,0), (126554400,22861062697189,1),
  (126894600,21004905769564,0), (127710455,49878747603452,1), (128255400,13580278059064,0), (128595600,11724121131439,0), (129276000,8011807276189,0), (129411455,70502713465952,1), (129616200,6155650348564,0), (130977000,78133291208689,1)])
private lemma orb16_ok : OrbitValid orb16 := checkOrbit_sound (by decide +kernel)

private def orb17 : Orbit := (1058696914275, 172288609109, [
  (22680,34795503359,1), (45360,955999311884,0), (68040,818506206134,1), (90720,681013100384,0), (113400,543519994634,0), (135455,598415366812,1), (136080,406026888884,1), (158760,268533783134,0),
  (181440,131040677384,0), (204120,1052244485909,1), (226800,914751380159,1), (249480,777258274409,1), (272160,639765168659,0), (294215,502170192787,0), (294840,502272062909,1), (317520,364778957159,0),
  (340200,227285851409,1), (362880,89792745659,1), (385560,1010996554184,0), (408240,873503448434,1), (430920,736010342684,1), (452975,405925018762,0), (453600,598517236934,0), (476280,461024131184,0),
  (498960,323531025434,1), (521640,186037919684,1), (544320,48544813934,1), (567000,969748622459,1), (589680,832255516709,1), (611735,309679844737,1), (612360,694762410959,0), (635040,557269305209,0),
  (657720,419776199459,0), (680400,282283093709,1), (703080,144789987959,1), (725760,7296882209,0), (748440,928500690734,0), (770495,213434670712,0), (793800,653514479234,0), (816480,516021373484,0),
  (839160,378528267734,0), (861840,241035161984,0), (884520,103542056234,0), (907200,1024745864759,1), (929255,117189496687,1), (929880,887252759009,0), (952560,749759653259,0), (975240,612266547509,1),
  (997920,474773441759,1), (1020600,337280336009,0), (1043280,199787230259,1), (1065960,62294124509,0), (1088015,20944322662,1), (1088640,983497933034,1), (1111320,846004827284,0), (1134000,708511721534,1),
  (1156680,571018615784,0), (1179360,433525510034,0), (1202040,296032404284,1), (1224720,158539298534,1), (1246775,983396062912,0), (1247400,21046192784,0), (1270080,942250001309,0), (1292760,804756895559,0),
  (1315440,667263789809,1), (1338120,529770684059,0), (1360800,392277578309,0), (1383480,254784472559,1), (1405535,887150888887,0), (1406160,117291366809,0), (1428840,1038495175334,0), (1451520,901002069584,1),
  (1496880,626015858084,1), (1519560,488522752334,0), (1542240,351029646584,0), (1564295,790905714862,0), (1564920,213536540834,0), (1587600,76043435084,0), (1610280,997247243609,0), (1632960,859754137859,0),
  (1655640,722261032109,1), (1678320,584767926359,1), (1701000,447274820609,1), (1723055,694660540837,0), (1723680,309781714859,0), (1746360,172288609109,1)])
private lemma orb17_ok : OrbitValid orb17 := checkOrbit_sound (by decide +kernel)

private def orb18 : Orbit := (10082827755, 3792460736, [
  (6935,6974157313,0), (7560,4709081441,0), (14495,6057536608,1), (15120,5625702146,0), (22055,5140915903,1), (22680,6542322851,1), (29615,4224295198,0), (30240,7458943556,0),
  (37175,3307674493,1), (37800,8375564261,1), (44735,2391053788,1), (45360,9292184966,1), (52295,1474433083,0), (52920,125977916,0), (59855,557812378,0), (60480,1042598621,1),
  (67415,9724019428,1), (68040,1959219326,0), (74975,8807398723,1), (75600,2875840031,0), (82535,7890778018,1), (83160,3792460736,0)])
private lemma orb18_ok : OrbitValid orb18 := checkOrbit_sound (by decide +kernel)

private def orb19 : Orbit := (3556553, 2258798, [
  (95,35670,0), (360,2582121,0), (720,2905444,1), (1080,3228767,0), (1440,3552090,0), (1800,318860,0), (2160,642183,0), (2520,965506,0),
  (2880,1288829,0), (3240,1612152,1), (3600,1935475,0), (3960,2258798,0)])
private lemma orb19_ok : OrbitValid orb19 := checkOrbit_sound (by decide +kernel)

private def orb20 : Orbit := (11, 8, [
  (5,3,0), (10,8,1)])
private lemma orb20_ok : OrbitValid orb20 := checkOrbit_sound (by decide +kernel)

private def orbitTable : List Orbit := [orb0, orb1, orb2, orb3, orb4, orb5, orb6, orb7, orb8, orb9, orb10, orb11, orb12, orb13, orb14, orb15, orb16, orb17, orb18, orb19, orb20]

private theorem orbitTable_ok : ∀ o ∈ orbitTable, OrbitValid o := by
  unfold orbitTable
  refine valid_cons orb0_ok ?_
  refine valid_cons orb1_ok ?_
  refine valid_cons orb2_ok ?_
  refine valid_cons orb3_ok ?_
  refine valid_cons orb4_ok ?_
  refine valid_cons orb5_ok ?_
  refine valid_cons orb6_ok ?_
  refine valid_cons orb7_ok ?_
  refine valid_cons orb8_ok ?_
  refine valid_cons orb9_ok ?_
  refine valid_cons orb10_ok ?_
  refine valid_cons orb11_ok ?_
  refine valid_cons orb12_ok ?_
  refine valid_cons orb13_ok ?_
  refine valid_cons orb14_ok ?_
  refine valid_cons orb15_ok ?_
  refine valid_cons orb16_ok ?_
  refine valid_cons orb17_ok ?_
  refine valid_cons orb18_ok ?_
  refine valid_cons orb19_ok ?_
  refine valid_cons orb20_ok ?_
  intro x hx; cases hx

private lemma rowChunk_0 : checkRows orbitTable [1, 6, 11, 12, 19, 24, 28, 31, 41, 43, 50, 68, 73, 75, 77, 78, 83, 85, 90, 103, 106, 107, 112, 116, 117, 121, 152, 154, 155, 157, 169, 173] [
  [(0,0,0),(20,0,1),(19,0,1),(18,0,17),(17,0,76),(16,0,28),(15,0,22),(14,0,6),(13,0,4),(12,0,21),(11,0,28),(10,0,31),(9,0,7),(8,0,5),(7,0,4),(6,0,4),(5,0,23),(4,0,30),(3,0,3),(2,0,58),(1,0,4),(0,0,2),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,1),(18,14,13),(17,72,22),(16,106,200),(15,27,94),(14,287,14),(13,157,169),(12,248,325),(11,340,464),(10,261,374),(9,357,382),(8,176,203),(7,14,23),(6,5,16),(5,188,284),(4,124,219),(3,171,188),(2,79,255),(1,7,15),(0,0,4),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,1),(18,6,9),(17,57,53),(16,209,78),(15,51,163),(14,280,22),(13,312,337),(12,490,68),(11,146,352),(10,530,182),(9,292,346),(8,373,17),(7,25,44),(6,10,25),(5,389,113),(4,250,414),(3,350,380),(2,149,457),(1,11,27),(0,0,6),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,1),(18,0,17),(17,37,76),(16,230,115),(15,178,289),(14,213,258),(13,436,452),(12,539,117),(11,106,327),(10,480,146),(9,32,82),(8,4,56),(7,319,338),(6,241,258),(5,77,251),(4,105,277),(3,296,324),(2,276,62),(1,224,234),(0,0,7),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,1),(18,2,7),(17,68,69),(16,79,60),(15,155,32),(14,87,150),(13,360,388),(12,350,527),(11,388,181),(10,87,422),(9,275,363),(8,257,351),(7,434,474),(6,323,346),(5,89,362),(4,369,201),(3,377,429),(2,54,12),(1,121,141),(0,0,8),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,1),(18,16,3),(17,54,14),(16,182,231),(15,173,110),(14,80,156),(13,8,49),(12,44,288),(11,195,73),(10,340,229),(9,213,317),(8,45,149),(7,451,3),(6,325,357),(5,277,183),(4,64,393),(3,122,175),(2,122,211),(1,129,150),(0,0,10),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,1),(18,14,13),(17,59,22),(16,266,74),(15,67,38),(14,134,219),(13,29,78),(12,237,508),(11,37,533),(10,129,75),(9,405,117),(8,191,323),(7,161,214),(6,93,132),(5,356,310),(4,337,294),(3,349,420),(2,74,269),(1,458,488),(0,0,13),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,1),(18,18,15),(17,85,6),(16,32,176),(15,151,149),(14,245,46),(13,420,471),(12,393,140),(11,473,470),(10,512,507),(9,40,180),(8,311,37),(7,73,121),(6,23,65),(5,293,290),(4,324,321),(3,195,263),(2,444,166),(1,31,53),(0,0,15),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,1),(18,2,7),(17,56,69),(16,240,229),(15,190,276),(14,228,64),(13,234,304),(12,341,178),(11,81,248),(10,497,120),(9,331,94),(8,274,50),(7,100,169),(6,29,83),(5,244,382),(4,138,272),(3,119,213),(2,48,22),(1,38,72),(0,0,17),(0,0,0)],
  [(0,0,0),(20,0,1),(19,9,1),(18,12,1),(17,16,30),(16,282,1),(15,146,247),(14,107,243),(13,484,64),(12,431,311),(11,11,208),(10,378,43),(9,221,406),(8,357,134),(7,207,280),(6,102,168),(5,64,220),(4,274,3),(3,25,116),(2,299,328),(1,474,518),(0,0,18),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,1),(18,14,13),(17,47,22),(16,131,245),(15,118,283),(14,279,139),(13,407,487),(12,226,157),(11,279,51),(10,541,306),(9,51,272),(8,205,22),(7,318,405),(6,189,256),(5,73,332),(4,106,362),(3,95,206),(2,70,279),(1,360,411),(0,0,20),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,1),(18,16,3),(17,29,14),(16,208,276),(15,253,294),(14,69,285),(13,265,378),(12,20,124),(11,122,212),(10,82,159),(9,323,205),(8,75,372),(7,267,376),(6,117,216),(5,161,225),(4,38,104),(3,46,196),(2,115,236),(1,497,24),(0,0,22),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,1),(18,8,21),(17,15,45),(16,14,147),(15,273,70),(14,63,294),(13,417,40),(12,270,422),(11,484,95),(10,337,516),(9,258,162),(8,259,166),(7,282,404),(6,121,225),(5,360,56),(4,159,302),(3,220,393),(2,184,433),(1,501,32),(0,0,25),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,1),(18,18,15),(17,60,6),(16,57,221),(15,224,37),(14,236,174),(13,178,311),(12,371,533),(11,400,56),(10,234,435),(9,150,62),(8,344,245),(7,375,22),(6,204,304),(5,174,338),(4,305,29),(3,117,287),(2,431,187),(1,382,466),(0,0,26),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,1),(18,6,9),(17,20,53),(16,98,290),(15,181,5),(14,116,60),(13,433,67),(12,461,103),(11,320,19),(10,126,350),(9,44,378),(8,13,342),(7,490,120),(6,283,1),(5,425,178),(4,4,188),(3,22,191),(2,134,490),(1,271,347),(0,0,27),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,1),(18,0,17),(17,0,76),(16,120,28),(15,0,148),(14,55,6),(13,63,210),(12,509,162),(11,282,538),(10,66,309),(9,195,120),(8,47,390),(7,295,424),(6,125,236),(5,114,314),(4,292,61),(3,407,143),(2,260,92),(1,507,39),(0,0,28),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,1),(18,14,13),(17,72,22),(16,224,200),(15,27,210),(14,45,14),(13,224,370),(12,211,458),(11,90,431),(10,321,128),(9,134,75),(8,230,178),(7,307,449),(6,131,245),(5,311,141),(4,415,247),(3,144,329),(2,338,298),(1,512,45),(0,0,31),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,1),(18,2,7),(17,32,69),(16,265,272),(15,268,182),(14,220,190),(13,475,133),(12,318,32),(11,20,385),(10,220,52),(9,25,391),(8,312,262),(7,407,61),(6,211,327),(5,125,421),(4,115,413),(3,44,233),(2,32,49),(1,392,486),(0,0,32),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,1),(18,16,3),(17,17,14),(16,72,143),(15,293,246),(14,211,198),(13,140,293),(12,8,333),(11,363,276),(10,494,398),(9,375,356),(8,95,71),(7,418,82),(6,215,334),(5,318,245),(4,241,171),(3,218,433),(2,110,250),(1,396,495),(0,0,34),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,1),(18,4,19),(17,13,61),(16,46,5),(15,126,192),(14,21,40),(13,344,14),(12,98,537),(11,407,542),(10,303,444),(9,294,332),(8,169,202),(7,351,43),(6,146,285),(5,211,317),(4,53,150),(3,432,223),(2,80,543),(1,533,79),(0,0,39),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,1),(18,8,21),(17,39,45),(16,111,112),(15,193,287),(14,132,165),(13,232,416),(12,252,163),(11,288,478),(10,141,316),(9,344,384),(8,284,339),(7,264,448),(6,70,214),(5,155,302),(4,40,184),(3,265,77),(2,450,451),(1,90,187),(0,0,41),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,1),(18,2,7),(17,19,69),(16,130,140),(15,19,136),(14,68,104),(13,365,44),(12,312,228),(11,252,454),(10,92,286),(9,76,130),(8,332,381),(7,70,251),(6,301,63),(5,278,8),(4,329,50),(3,217,33),(2,27,60),(1,301,410),(0,0,43),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,1),(18,16,3),(17,4,14),(16,233,21),(15,40,198),(14,62,112),(13,11,214),(12,540,516),(11,61,337),(10,346,96),(9,14,85),(8,110,173),(7,81,279),(6,305,71),(5,38,269),(4,21,240),(3,405,215),(2,104,257),(1,308,424),(0,0,46),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,1),(18,14,13),(17,10,22),(16,20,156),(15,236,142),(14,115,179),(13,33,240),(12,191,207),(11,450,258),(10,131,487),(9,216,302),(8,249,349),(7,294,1),(6,77,235),(5,107,393),(4,296,136),(3,192,29),(2,55,317),(1,101,214),(0,0,48),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,1),(18,8,21),(17,75,45),(16,40,194),(15,63,263),(14,54,122),(13,168,373),(12,246,275),(11,412,233),(10,79,448),(9,370,49),(8,293,398),(7,98,300),(6,309,81),(5,235,95),(4,141,2),(3,142,414),(2,174,458),(1,315,435),(0,0,50),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,1),(18,6,9),(17,81,53),(16,123,37),(15,258,204),(14,105,184),(13,194,400),(12,441,498),(11,257,144),(10,396,289),(9,152,264),(8,38,147),(7,305,21),(6,80,244),(5,305,215),(4,418,335),(3,372,211),(2,126,508),(1,108,223),(0,0,51),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,1),(18,18,15),(17,60,6),(16,174,221),(15,224,162),(14,4,174),(13,246,6),(12,337,135),(11,141,25),(10,300,176),(9,348,175),(8,406,219),(7,187,447),(6,331,152),(5,286,185),(4,151,60),(3,90,5),(2,141,225),(1,344,502),(0,0,60),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,1),(18,6,9),(17,20,53),(16,218,290),(15,181,134),(14,175,60),(13,3,277),(12,429,255),(11,70,523),(10,191,104),(9,237,70),(8,65,313),(7,292,59),(6,27,233),(5,103,29),(4,298,218),(3,430,332),(2,397,518),(1,241,385),(0,0,61),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,1),(18,0,17),(17,0,76),(16,239,28),(15,0,257),(14,114,6),(13,137,405),(12,474,321),(11,30,505),(10,138,65),(9,386,234),(8,103,354),(7,97,356),(6,260,79),(5,230,172),(4,142,89),(3,369,286),(2,512,128),(1,470,70),(0,0,62),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,1),(18,10,11),(17,46,38),(16,281,96),(15,250,225),(14,292,181),(13,396,172),(12,26,432),(11,502,457),(10,33,536),(9,279,132),(8,171,32),(7,201,472),(6,335,163),(5,49,15),(4,283,246),(3,262,189),(2,213,423),(1,350,513),(0,0,64),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,1),(18,4,19),(17,63,61),(16,232,217),(15,244,35),(14,155,84),(13,455,264),(12,78,43),(11,32,197),(10,453,67),(9,48,366),(8,215,127),(7,325,119),(6,36,263),(5,249,385),(4,232,368),(3,89,40),(2,66,33),(1,253,421),(0,0,68),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,1),(18,2,7),(17,68,69),(16,19,60),(15,155,267),(14,204,150),(13,479,287),(12,274,285),(11,427,102),(10,228,463),(9,246,166),(8,376,290),(7,45,336),(6,193,41),(5,320,69),(4,81,260),(3,315,270),(2,11,87),(1,49,210),(0,0,70),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_1 : checkRows orbitTable [176, 179, 180, 182, 183, 184, 189, 197, 212, 216, 217, 221, 222, 224, 229, 232, 234, 241, 247, 251, 253, 257, 259, 262, 268, 273, 274, 278, 279, 281, 285, 287] [
  [(0,0,0),(20,0,1),(19,5,1),(18,6,9),(17,8,53),(16,81,161),(15,217,77),(14,26,273),(13,379,192),(12,419,446),(11,304,43),(10,61,332),(9,292,224),(8,79,17),(7,444,249),(6,111,352),(5,259,54),(4,71,293),(3,167,129),(2,390,526),(1,157,320),(0,0,71),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,1),(18,10,11),(17,34,38),(16,141,268),(15,288,180),(14,140,98),(13,278,82),(12,15,84),(11,193,526),(10,440,224),(9,338,282),(8,186,138),(7,349,166),(6,43,282),(5,201,33),(4,59,319),(3,18,424),(2,206,434),(1,261,439),(0,0,72),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,1),(18,4,19),(17,13,61),(16,163,5),(15,126,10),(14,77,40),(13,403,219),(12,76,138),(11,149,506),(10,380,184),(9,71,27),(8,221,175),(7,157,471),(6,275,127),(5,335,177),(4,344,182),(3,401,366),(2,342,41),(1,492,115),(0,0,74),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,1),(18,14,13),(17,59,22),(16,206,74),(15,67,274),(14,252,219),(13,166,473),(12,158,259),(11,76,460),(10,271,113),(9,380,343),(8,304,258),(7,260,80),(6,351,212),(5,147,18),(4,42,350),(3,291,266),(2,35,348),(1,378,21),(0,0,75),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,1),(18,8,21),(17,39,45),(16,228,112),(15,193,120),(14,189,165),(13,294,114),(12,214,327),(11,33,443),(10,213,70),(9,119,80),(8,346,307),(7,67,374),(6,199,60),(5,273,156),(4,332,215),(3,242,221),(2,157,491),(1,59,230),(0,0,76),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,1),(18,2,7),(17,19,69),(16,250,140),(15,19,243),(14,130,104),(13,423,253),(12,265,382),(11,5,418),(10,158,37),(9,275,241),(8,389,351),(7,362,192),(6,46,292),(5,399,298),(4,179,82),(3,190,172),(2,287,94),(1,264,450),(0,0,77),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,1),(18,16,3),(17,4,14),(16,56,21),(15,40,18),(14,123,112),(13,76,409),(12,505,119),(11,346,302),(10,426,383),(9,213,200),(8,157,149),(7,369,213),(6,49,300),(5,157,122),(4,308,271),(3,367,360),(2,365,300),(1,268,463),(0,0,80),(0,0,0)],
  [(0,0,0),(20,0,1),(19,9,1),(18,12,1),(17,16,30),(16,223,1),(15,146,191),(14,225,243),(13,125,457),(12,363,49),(11,38,127),(10,529,77),(9,193,218),(8,58,81),(7,302,142),(6,364,243),(5,296,373),(4,424,66),(3,399,412),(2,256,404),(1,388,44),(0,0,81),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,1),(18,10,11),(17,58,38),(16,238,226),(15,208,107),(14,203,268),(13,86,449),(12,543,386),(11,13,349),(10,237,45),(9,1,89),(8,208,299),(7,337,212),(6,373,274),(5,7,279),(4,366,207),(3,63,108),(2,477,452),(1,405,69),(0,0,84),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,1),(18,8,21),(17,64,45),(16,24,66),(15,114,34),(14,260,36),(13,109,477),(12,193,75),(11,396,263),(10,16,429),(9,204,307),(8,371,64),(7,54,422),(6,144,48),(5,74,407),(4,204,103),(3,288,346),(2,420,502),(1,190,394),(0,0,86),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,1),(18,2,7),(17,43,69),(16,45,101),(15,228,174),(14,197,277),(13,243,117),(12,247,123),(11,353,241),(10,509,391),(9,359,52),(8,3,107),(7,348,235),(6,376,281),(5,195,108),(4,62,399),(3,241,293),(2,541,109),(1,412,78),(0,0,87),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,1),(18,0,17),(17,49,76),(16,127,241),(15,139,113),(14,251,44),(13,268,150),(12,443,365),(11,204,158),(10,279,235),(9,141,268),(8,146,266),(7,65,445),(6,148,58),(5,268,232),(4,334,301),(3,39,103),(2,498,156),(1,195,404),(0,0,88),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,1),(18,16,3),(17,29,14),(16,145,276),(15,253,237),(14,188,285),(13,393,282),(12,489,421),(11,162,129),(10,223,193),(9,293,6),(8,179,315),(7,360,248),(6,380,291),(5,395,376),(4,181,155),(3,426,55),(2,76,318),(1,420,86),(0,0,90),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,1),(18,4,19),(17,74,61),(16,191,47),(15,205,207),(14,67,167),(13,158,42),(12,51,530),(11,83,91),(10,118,124),(9,186,327),(8,252,410),(7,473,355),(6,72,372),(5,207,213),(4,320,328),(3,312,395),(2,330,64),(1,304,532),(0,0,91),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,1),(18,18,15),(17,60,6),(16,295,221),(15,224,272),(14,61,174),(13,313,213),(12,304,295),(11,444,530),(10,375,479),(9,122,285),(8,40,195),(7,484,372),(6,76,382),(5,405,39),(4,12,88),(3,62,145),(2,405,265),(1,309,542),(0,0,93),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,1),(18,0,17),(17,0,76),(16,61,28),(15,0,84),(14,173,6),(13,206,103),(12,438,455),(11,317,463),(10,209,347),(9,168,345),(8,152,333),(7,386,298),(6,0,312),(5,351,23),(4,0,109),(3,341,3),(2,221,160),(1,431,105),(0,0,96),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,1),(18,10,11),(17,46,38),(16,102,96),(15,250,50),(14,52,181),(13,453,372),(12,535,27),(11,240,423),(10,102,276),(9,59,244),(8,223,8),(7,6,403),(6,78,9),(5,164,306),(4,135,275),(3,240,331),(2,471,465),(1,318,8),(0,0,98),(0,0,0)],
  [(0,0,0),(20,0,1),(19,9,1),(18,12,1),(17,77,30),(16,248,43),(15,220,90),(14,217,75),(13,377,298),(12,347,439),(11,519,268),(10,256,8),(9,300,101),(8,88,294),(7,113,40),(6,162,97),(5,176,409),(4,398,200),(3,309,435),(2,249,415),(1,221,446),(0,0,102),(0,0,0)],
  [(0,0,0),(20,0,1),(19,7,1),(18,20,5),(17,42,84),(16,75,252),(15,73,286),(14,153,28),(13,164,92),(12,89,245),(11,283,134),(10,472,310),(9,389,220),(8,314,141),(7,427,354),(6,12,340),(5,61,379),(4,384,259),(3,14,133),(2,442,218),(1,442,136),(0,0,104),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,1),(18,18,15),(17,48,6),(16,155,94),(15,265,223),(14,202,91),(13,189,121),(12,294,480),(11,125,48),(10,246,163),(9,181,18),(8,60,310),(7,140,79),(6,171,112),(5,127,65),(4,217,149),(3,239,373),(2,399,272),(1,229,472),(0,0,106),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,1),(18,6,9),(17,8,53),(16,199,161),(15,217,195),(14,83,273),(13,443,386),(12,389,55),(11,50,15),(10,133,91),(9,67,337),(8,133,405),(7,243,190),(6,246,200),(5,381,346),(4,354,318),(3,137,269),(2,97,23),(1,125,355),(0,0,108),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,1),(18,4,19),(17,13,61),(16,284,5),(15,126,140),(14,137,40),(13,459,418),(12,30,298),(11,447,469),(10,460,483),(9,270,137),(8,278,150),(7,458,402),(6,19,362),(5,13,27),(4,195,214),(3,363,80),(2,45,77),(1,455,151),(0,0,109),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,1),(18,14,13),(17,59,22),(16,29,74),(15,67,105),(14,19,219),(13,235,183),(12,128,407),(11,366,425),(10,335,399),(9,160,37),(8,362,233),(7,63,18),(6,93,56),(5,261,310),(4,337,383),(3,259,420),(2,296,377),(1,337,48),(0,0,110),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,1),(18,18,15),(17,85,6),(16,92,176),(15,151,203),(14,127,46),(13,123,74),(12,287,36),(11,249,354),(10,172,282),(9,207,93),(8,66,368),(7,470,421),(6,23,371),(5,202,290),(4,324,406),(3,112,263),(2,120,281),(1,462,158),(0,0,113),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,1),(18,4,19),(17,50,61),(16,216,90),(15,285,112),(14,59,2),(13,408,374),(12,23,392),(11,22,229),(10,388,54),(9,294,214),(8,287,202),(7,287,246),(6,257,230),(5,91,256),(4,303,33),(3,237,416),(2,323,82),(1,140,381),(0,0,116),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,1),(18,18,15),(17,36,6),(16,23,263),(15,14,179),(14,50,10),(13,58,32),(12,280,134),(11,368,112),(10,114,402),(9,235,172),(8,73,14),(7,301,276),(6,262,242),(5,281,81),(4,427,221),(3,421,168),(2,393,285),(1,143,391),(0,0,118),(0,0,0)],
  [(0,0,0),(20,0,1),(19,9,1),(18,12,1),(17,16,30),(16,44,1),(15,146,8),(14,291,243),(13,197,170),(12,330,186),(11,325,94),(10,56,360),(9,383,329),(8,113,54),(7,104,78),(6,102,86),(5,411,220),(4,274,93),(3,362,116),(2,509,429),(1,352,75),(0,0,120),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,1),(18,10,11),(17,21,38),(16,126,138),(15,36,242),(14,43,18),(13,218,202),(12,514,425),(11,177,17),(10,370,205),(9,173,127),(8,253,213),(7,312,297),(6,264,251),(5,41,350),(4,113,420),(3,164,351),(2,462,484),(1,148,401),(0,0,123),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,1),(18,4,19),(17,1,61),(16,144,172),(15,165,82),(14,283,253),(13,355,340),(12,19,482),(11,133,536),(10,311,167),(9,325,286),(8,297,255),(7,111,102),(6,106,95),(5,171,50),(4,400,285),(3,111,302),(2,38,88),(1,358,83),(0,0,125),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,1),(18,14,13),(17,47,22),(16,189,245),(15,118,49),(14,158,139),(13,106,96),(12,116,59),(11,63,495),(10,204,98),(9,216,187),(8,379,349),(7,226,210),(6,189,181),(5,420,332),(4,106,15),(3,12,206),(2,291,392),(1,252,531),(0,0,126),(0,0,0)],
  [(0,0,0),(20,0,1),(19,9,1),(18,12,1),(17,52,30),(16,274,86),(15,9,278),(14,208,200),(13,131,124),(12,326,301),(11,453,403),(10,535,489),(9,409,399),(8,118,108),(7,425,420),(6,343,338),(5,57,16),(4,386,346),(3,235,19),(2,235,435),(1,46,305),(0,0,128),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,1),(18,0,17),(17,12,76),(16,18,150),(15,256,251),(14,90,86),(13,391,390),(12,415,409),(11,372,358),(10,419,406),(9,304,299),(8,187,185),(7,41,39),(6,39,37),(5,307,297),(4,87,76),(3,134,348),(2,483,188),(1,487,205),(0,0,130),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_2 : checkRows orbitTable [288, 294, 295, 298, 300, 312, 313, 316, 317, 321, 322, 326, 329, 331, 334, 337, 339, 342, 346, 349, 352, 356, 359, 364, 365, 369, 384, 386, 389, 392, 401, 403] [
  [(0,0,0),(20,0,1),(19,8,1),(18,16,3),(17,78,14),(16,38,190),(15,87,89),(14,30,31),(13,21,22),(12,460,464),(11,328,331),(10,359,362),(9,46,47),(8,225,227),(7,334,335),(6,271,272),(5,435,1),(4,371,376),(3,87,297),(2,63,349),(1,153,429),(0,0,131),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,1),(18,2,7),(17,43,69),(16,162,101),(15,228,284),(14,259,277),(13,310,324),(12,210,277),(11,96,210),(10,35,135),(9,136,161),(8,52,77),(7,152,164),(6,113,122),(5,316,400),(4,348,432),(3,209,13),(2,259,143),(1,371,112),(0,0,133),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,1),(18,18,15),(17,24,6),(16,184,136),(15,56,133),(14,195,215),(13,434,445),(12,262,339),(11,65,185),(10,523,100),(9,289,321),(8,90,119),(7,457,468),(6,348,360),(5,9,102),(4,196,300),(3,161,398),(2,384,302),(1,55,328),(0,0,134),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,1),(18,0,17),(17,49,76),(16,247,241),(15,139,222),(14,17,44),(13,338,359),(12,410,500),(11,496,115),(10,344,528),(9,335,377),(8,196,237),(7,357,371),(6,277,288),(5,386,88),(4,185,327),(3,11,245),(2,203,192),(1,162,445),(0,0,136),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,1),(18,10,11),(17,9,38),(16,289,12),(15,83,194),(14,186,223),(13,91,112),(12,503,79),(11,417,77),(10,242,451),(9,227,277),(8,273,335),(7,469,491),(6,353,370),(5,197,372),(4,326,58),(3,336,148),(2,455,495),(1,62,335),(0,0,138),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,1),(18,4,19),(17,26,61),(16,243,133),(15,78,1),(14,49,126),(13,161,207),(12,3,234),(11,498,359),(10,123,533),(9,403,96),(8,326,20),(7,103,141),(6,52,85),(5,406,299),(4,276,170),(3,160,2),(2,312,105),(1,509,247),(0,0,142),(0,0,0)],
  [(0,0,0),(20,0,1),(19,7,1),(18,20,5),(17,5,84),(16,261,165),(15,202,144),(14,289,66),(13,289,341),(12,58,305),(11,459,333),(10,64,496),(9,143,256),(8,365,63),(7,401,443),(6,286,322),(5,96,2),(4,128,37),(3,109,384),(2,424,252),(1,175,479),(0,0,143),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,1),(18,2,7),(17,32,69),(16,27,272),(15,268,235),(14,101,190),(13,187,236),(12,196,466),(11,335,275),(10,443,369),(9,192,312),(8,67,180),(7,311,353),(6,211,249),(5,36,421),(4,115,72),(3,394,233),(2,253,152),(1,278,47),(0,0,144),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,1),(18,18,15),(17,11,6),(16,48,9),(15,106,74),(14,42,135),(13,320,369),(12,251,520),(11,295,253),(10,385,324),(9,348,54),(8,106,219),(7,110,162),(6,57,94),(5,165,124),(4,402,367),(3,335,185),(2,380,313),(1,516,257),(0,0,145),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,1),(18,16,3),(17,17,14),(16,132,143),(15,293,7),(14,96,198),(13,345,394),(12,444,215),(11,143,166),(10,162,178),(9,125,273),(8,246,407),(7,322,370),(6,215,261),(5,231,245),(4,241,258),(3,132,433),(2,332,362),(1,284,57),(0,0,147),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,1),(18,10,11),(17,82,38),(16,148,181),(15,131,152),(14,35,144),(13,456,24),(12,491,281),(11,101,138),(10,109,140),(9,279,9),(8,289,32),(7,122,188),(6,62,103),(5,361,390),(4,96,123),(3,85,376),(2,448,503),(1,522,263),(0,0,148),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,1),(18,8,21),(17,2,45),(16,236,25),(15,24,81),(14,89,205),(13,481,51),(12,143,504),(11,503,59),(10,428,538),(9,64,231),(8,35,192),(7,332,400),(6,219,270),(5,428,75),(4,375,23),(3,307,181),(2,407,7),(1,286,66),(0,0,150),(0,0,0)],
  [(0,0,0),(20,0,1),(19,9,1),(18,12,1),(17,28,30),(16,2,128),(15,101,185),(14,201,33),(13,383,447),(12,306,136),(11,384,541),(10,262,416),(9,109,288),(8,148,329),(7,242,315),(6,142,197),(5,374,60),(4,360,48),(3,159,38),(2,224,460),(1,407,174),(0,0,152),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,1),(18,0,17),(17,73,76),(16,42,197),(15,45,157),(14,82,210),(13,146,222),(12,401,257),(11,299,497),(10,147,328),(9,0,190),(8,217,5),(7,344,419),(6,221,279),(5,182,340),(4,67,213),(3,59,370),(2,473,207),(1,292,74),(0,0,154),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,1),(18,4,19),(17,13,61),(16,108,5),(15,126,249),(14,194,40),(13,34,116),(12,536,433),(11,190,433),(10,531,221),(9,48,247),(8,341,127),(7,254,333),(6,146,208),(5,129,317),(4,53,238),(3,333,223),(2,308,116),(1,414,182),(0,0,155),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,1),(18,8,21),(17,39,45),(16,166,112),(15,193,55),(14,16,165),(13,427,12),(12,139,67),(11,74,360),(10,356,111),(9,88,301),(8,44,243),(7,165,245),(6,70,134),(5,70,302),(4,40,270),(3,183,77),(2,124,14),(1,536,289),(0,0,157),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,1),(18,18,15),(17,85,6),(16,211,176),(15,151,23),(14,185,46),(13,195,281),(12,239,171),(11,2,316),(10,250,34),(9,397,206),(8,120,340),(7,272,352),(6,149,218),(5,322,146),(4,176,1),(3,83,419),(2,373,324),(1,422,191),(0,0,159),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,1),(18,0,17),(17,25,76),(16,273,283),(15,214,132),(14,8,171),(13,79,179),(12,394,360),(11,429,256),(10,88,465),(9,32,262),(8,228,56),(7,182,275),(6,74,147),(5,262,131),(4,161,32),(3,359,261),(2,195,214),(1,540,302),(0,0,162),(0,0,0)],
  [(0,0,0),(20,0,1),(19,7,1),(18,20,5),(17,31,84),(16,59,124),(15,122,59),(14,58,234),(13,104,212),(12,40,47),(11,270,171),(10,404,297),(9,229,63),(8,393,216),(7,380,489),(6,231,308),(5,337,248),(4,7,361),(3,157,72),(2,146,270),(1,311,100),(0,0,163),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,1),(18,2,7),(17,56,69),(16,122,229),(15,190,164),(14,172,64),(13,488,102),(12,181,218),(11,152,98),(10,238,186),(9,275,121),(8,93,351),(7,299,399),(6,158,239),(5,274,234),(4,430,390),(3,8,356),(2,514,167),(1,432,217),(0,0,167),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,1),(18,6,9),(17,81,53),(16,183,37),(15,258,259),(14,288,184),(13,389,492),(12,344,402),(11,35,36),(10,71,72),(9,318,183),(8,197,70),(7,209,314),(6,80,170),(5,214,215),(4,418,419),(3,284,211),(2,354,73),(1,6,325),(0,0,168),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,1),(18,4,19),(17,1,61),(16,267,172),(15,165,200),(14,41,253),(13,414,28),(12,526,87),(11,432,500),(10,394,468),(9,102,394),(8,355,229),(7,410,38),(6,240,330),(5,282,344),(4,255,311),(3,81,24),(2,301,123),(1,323,122),(0,0,170),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,1),(18,8,21),(17,27,45),(16,34,279),(15,232,295),(14,157,79),(13,307,426),(12,133,260),(11,309,436),(10,226,338),(9,146,41),(8,62,366),(7,320,441),(6,165,259),(5,226,324),(4,244,345),(3,358,300),(2,121,24),(1,440,235),(0,0,172),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,1),(18,0,17),(17,12,76),(16,137,150),(15,256,72),(14,151,86),(13,450,89),(12,385,5),(11,113,319),(10,498,149),(9,81,408),(8,238,159),(7,330,466),(6,169,268),(5,422,149),(4,377,101),(3,106,61),(2,190,226),(1,444,239),(0,0,173),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,1),(18,16,3),(17,78,14),(16,153,190),(15,87,206),(14,88,31),(13,87,225),(12,428,72),(11,79,293),(10,438,119),(9,238,156),(8,281,199),(7,137,274),(6,15,110),(5,111,287),(4,220,397),(3,56,17),(2,326,379),(1,120,469),(0,0,174),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,1),(18,14,13),(17,83,22),(16,242,33),(15,277,150),(14,145,95),(13,111,258),(12,80,310),(11,476,218),(10,211,511),(9,22,372),(8,31,378),(7,343,488),(6,172,278),(5,180,413),(4,70,299),(3,283,248),(2,267,425),(1,451,245),(0,0,176),(0,0,0)],
  [(0,0,0),(20,0,1),(19,9,1),(18,12,1),(17,40,30),(16,255,254),(15,54,53),(14,119,118),(13,69,242),(12,273,90),(11,441,439),(10,475,474),(9,250,249),(8,183,182),(7,378,57),(6,182,307),(5,330,329),(4,9,8),(3,391,390),(2,486,485),(1,468,270),(0,0,178),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,1),(18,0,17),(17,0,76),(16,0,28),(15,0,22),(14,0,6),(13,342,4),(12,375,199),(11,355,391),(10,351,392),(9,141,147),(8,256,266),(7,0,160),(6,260,4),(5,142,172),(4,142,169),(3,281,286),(2,185,237),(1,348,172),(0,0,179),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,1),(18,4,19),(17,26,61),(16,64,133),(15,78,130),(14,109,126),(13,229,402),(12,511,388),(11,238,323),(10,189,275),(9,186,209),(8,383,410),(7,396,76),(6,185,318),(5,85,153),(4,131,198),(3,130,141),(2,9,137),(1,473,280),(0,0,181),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,1),(18,8,21),(17,51,45),(16,125,237),(15,158,221),(14,221,248),(13,118,299),(12,113,7),(11,121,260),(10,24,155),(9,233,265),(8,84,116),(7,310,487),(6,104,247),(5,26,137),(4,119,226),(3,417,1),(2,388,42),(1,42,397),(0,0,182),(0,0,0)],
  [(0,0,0),(20,0,1),(19,7,1),(18,20,5),(17,42,84),(16,15,252),(15,73,227),(14,271,28),(13,296,483),(12,10,532),(11,318,66),(10,68,348),(9,368,26),(8,18,86),(7,37,233),(6,269,34),(5,289,83),(4,91,317),(3,389,431),(2,410,303),(1,366,200),(0,0,185),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,1),(18,8,21),(17,2,45),(16,58,25),(15,24,199),(14,149,205),(13,52,261),(12,105,102),(11,243,26),(10,506,277),(9,258,342),(8,94,166),(7,135,331),(6,345,109),(5,105,369),(4,222,47),(3,280,320),(2,111,51),(1,256,98),(0,0,187),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_3 : checkRows orbitTable [405, 410, 411, 417, 418, 422, 427, 447, 448, 463, 469, 470, 473, 474, 484, 489, 492, 494, 497, 499, 503, 505, 508, 510, 513, 516, 522, 523, 527, 549, 552, 562] [
  [(0,0,0),(20,0,1),(19,2,1),(18,18,15),(17,48,6),(16,99,94),(15,265,170),(14,29,91),(13,325,20),(12,205,224),(11,167,525),(10,390,196),(9,150,239),(8,161,245),(7,240,440),(6,40,195),(5,363,206),(4,364,211),(3,180,228),(2,364,355),(1,155,3),(0,0,188),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,1),(18,10,11),(17,34,38),(16,202,268),(15,288,234),(14,23,98),(13,462,188),(12,450,515),(11,521,416),(10,115,10),(9,84,199),(8,356,59),(7,252,464),(6,43,206),(5,116,33),(4,59,404),(3,355,424),(2,427,538),(1,159,14),(0,0,189),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,1),(18,4,19),(17,13,61),(16,225,5),(15,126,71),(14,255,40),(13,101,321),(12,499,31),(11,486,393),(10,57,519),(9,240,360),(8,404,100),(7,58,273),(6,275,51),(5,239,177),(4,344,269),(3,303,366),(2,2,148),(1,375,226),(0,0,191),(0,0,0)],
  [(0,0,0),(20,0,1),(19,9,1),(18,12,1),(17,65,30),(16,52,214),(15,262,269),(14,183,290),(13,387,110),(12,253,391),(11,247,262),(10,267,281),(9,334,58),(8,204,353),(7,364,101),(6,118,295),(5,130,139),(4,316,333),(3,7,76),(2,201,499),(1,63,456),(0,0,196),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,1),(18,6,9),(17,44,53),(16,73,249),(15,96,116),(14,125,226),(13,15,248),(12,313,440),(11,213,237),(10,207,245),(9,67,217),(8,241,405),(7,180,397),(6,355,145),(5,252,275),(4,165,194),(3,388,31),(2,335,106),(1,267,131),(0,0,197),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,1),(18,4,19),(17,50,61),(16,152,90),(15,285,46),(14,177,2),(13,39,279),(12,493,129),(11,54,153),(10,540,94),(9,270,15),(8,1,150),(7,377,115),(6,123,306),(5,323,402),(4,10,92),(3,179,260),(2,280,154),(1,67,467),(0,0,200),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,1),(18,18,15),(17,36,6),(16,259,263),(15,14,123),(14,170,10),(13,200,432),(12,192,423),(11,406,45),(10,254,442),(9,207,387),(8,177,368),(7,394,139),(6,128,317),(5,78,227),(4,134,284),(3,354,26),(2,357,363),(1,71,477),(0,0,202),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,1),(18,8,21),(17,64,45),(16,84,66),(15,114,102),(14,142,36),(13,314,83),(12,92,497),(11,178,156),(10,231,206),(9,370,226),(8,123,398),(7,450,232),(6,144,356),(5,423,407),(4,204,187),(3,202,346),(2,101,69),(1,89,517),(0,0,210),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,1),(18,2,7),(17,43,69),(16,105,101),(15,228,226),(14,78,277),(13,438,220),(12,137,12),(11,135,128),(10,171,168),(9,106,381),(8,155,25),(7,250,36),(6,376,205),(5,112,108),(4,62,57),(3,153,293),(2,219,216),(1,294,180),(0,0,211),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,1),(18,0,17),(17,0,76),(16,120,28),(15,0,148),(14,55,6),(13,401,210),(12,340,355),(11,97,351),(10,432,136),(9,335,260),(8,321,237),(7,295,99),(6,0,236),(5,258,23),(4,0,197),(3,253,3),(2,441,274),(1,314,215),(0,0,219),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,1),(18,8,21),(17,51,45),(16,246,237),(15,158,44),(14,286,248),(13,190,491),(12,82,149),(11,419,224),(10,99,452),(9,5,374),(8,136,92),(7,108,416),(6,238,89),(5,144,429),(4,412,256),(3,385,139),(2,95,78),(1,9,441),(0,0,220),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,1),(18,2,7),(17,32,69),(16,265,272),(15,268,182),(14,220,190),(13,322,133),(12,127,212),(11,377,206),(10,48,410),(9,163,116),(8,168,132),(7,407,231),(6,82,327),(5,271,133),(4,263,121),(3,326,91),(2,215,227),(1,219,118),(0,0,222),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,1),(18,6,9),(17,57,53),(16,31,78),(15,51,275),(14,39,22),(13,215,27),(12,286,397),(11,261,132),(10,418,293),(9,210,179),(8,283,248),(7,317,138),(6,10,255),(5,210,113),(4,250,147),(3,176,380),(2,43,129),(1,324,232),(0,0,224),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,1),(18,0,17),(17,37,76),(16,51,115),(15,178,121),(14,278,258),(13,347,163),(12,334,445),(11,223,109),(10,358,255),(9,364,336),(8,331,296),(7,117,438),(6,241,100),(5,342,251),(4,105,22),(3,127,324),(2,162,283),(1,13,452),(0,0,225),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,1),(18,6,9),(17,8,53),(16,258,161),(15,217,252),(14,263,273),(13,149,478),(12,278,486),(11,381,446),(10,343,413),(9,237,253),(8,292,313),(7,144,486),(6,246,116),(5,291,346),(4,354,403),(3,53,269),(2,322,133),(1,26,476),(0,0,228),(0,0,0)],
  [(0,0,0),(20,0,1),(19,7,1),(18,20,5),(17,79,84),(16,67,39),(15,240,26),(14,254,282),(13,300,152),(12,513,235),(11,187,330),(10,74,217),(9,174,212),(8,78,115),(7,159,16),(6,250,130),(5,51,170),(4,46,160),(3,229,35),(2,391,343),(1,29,484),(0,0,230),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,1),(18,2,7),(17,19,69),(16,130,140),(15,19,136),(14,68,104),(13,198,44),(12,115,413),(11,71,269),(10,454,107),(9,219,271),(8,184,235),(7,70,415),(6,175,63),(5,431,150),(4,36,193),(3,75,314),(2,208,238),(1,133,52),(0,0,232),(0,0,0)],
  [(0,0,0),(20,0,1),(19,9,1),(18,12,1),(17,65,30),(16,170,214),(15,262,100),(14,244,290),(13,448,316),(12,216,522),(11,543,227),(10,329,30),(9,109,171),(8,260,329),(7,175,35),(6,254,141),(5,242,434),(4,172,359),(3,413,219),(2,461,528),(1,33,493),(0,0,233),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,1),(18,16,3),(17,4,14),(16,233,21),(15,40,198),(14,62,112),(13,356,214),(12,370,151),(11,426,160),(10,169,461),(9,155,228),(8,387,42),(7,81,437),(6,180,71),(5,184,415),(4,156,389),(3,250,73),(2,288,436),(1,138,64),(0,0,235),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,1),(18,4,19),(17,50,61),(16,277,90),(15,285,167),(14,235,2),(13,107,464),(12,459,283),(11,339,111),(10,62,373),(9,48,126),(8,48,127),(7,189,56),(6,257,153),(5,4,256),(4,303,114),(3,151,416),(2,524,189),(1,36,504),(0,0,236),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,1),(18,2,7),(17,56,69),(16,62,229),(15,190,108),(14,293,64),(13,132,1),(12,109,506),(11,191,31),(10,382,222),(9,246,347),(8,193,290),(7,392,270),(6,29,316),(5,72,382),(4,138,14),(3,382,213),(2,482,245),(1,349,276),(0,0,238),(0,0,0)],
  [(0,0,0),(20,0,1),(19,9,1),(18,12,1),(17,16,30),(16,104,1),(15,146,69),(14,168,243),(13,392,274),(12,209,83),(11,105,535),(10,272,145),(9,139,245),(8,268,385),(7,9,367),(6,102,11),(5,325,220),(4,274,175),(3,274,116),(2,180,535),(1,243,178),(0,0,239),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,1),(18,16,3),(17,41,14),(16,164,107),(15,212,175),(14,284,70),(13,286,167),(12,364,258),(11,4,472),(10,108,36),(9,184,298),(8,396,99),(7,406,293),(6,32,326),(5,265,203),(4,265,205),(3,125,410),(2,5,443),(1,357,285),(0,0,240),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,1),(18,4,19),(17,1,61),(16,207,172),(15,165,147),(14,162,253),(13,43,428),(12,453,381),(11,466,428),(10,543,503),(9,71,203),(8,57,175),(7,20,395),(6,106,22),(5,80,50),(4,400,374),(3,28,302),(2,258,194),(1,249,186),(0,0,241),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,1),(18,8,21),(17,27,45),(16,270,279),(15,232,238),(14,276,79),(13,435,334),(12,63,1),(11,344,357),(10,365,379),(9,119,261),(8,162,307),(7,417,313),(6,35,333),(5,22,30),(4,391,396),(3,299,162),(2,83,102),(1,361,296),(0,0,242),(0,0,0)],
  [(0,0,0),(20,0,1),(19,9,1),(18,12,1),(17,52,30),(16,36,86),(15,9,43),(14,93,200),(13,339,227),(12,202,174),(11,231,290),(10,198,266),(9,165,320),(8,276,26),(7,326,230),(6,343,265),(5,401,16),(4,386,431),(3,149,19),(2,453,540),(1,483,423),(0,0,245),(0,0,0)],
  [(0,0,0),(20,0,1),(19,7,1),(18,20,5),(17,18,84),(16,158,294),(15,161,245),(14,27,154),(13,115,19),(12,495,528),(11,8,164),(10,415,39),(9,257,21),(8,102,272),(7,143,55),(6,194,115),(5,283,417),(4,356,56),(3,272,155),(2,107,358),(1,156,107),(0,0,247),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,1),(18,14,13),(17,83,22),(16,179,33),(15,277,85),(14,262,95),(13,251,156),(12,2,48),(11,512,137),(10,354,2),(9,405,182),(8,137,323),(7,446,350),(6,42,354),(5,414,119),(4,209,352),(3,227,105),(2,229,500),(1,369,321),(0,0,249),(0,0,0)],
  [(0,0,0),(20,0,1),(19,9,1),(18,12,1),(17,3,30),(16,264,169),(15,186,20),(14,20,160),(13,275,186),(12,195,289),(11,348,55),(10,137,386),(9,193,390),(8,285,81),(7,158,74),(6,198,129),(5,44,240),(4,49,245),(3,27,343),(2,177,1),(1,160,116),(0,0,252),(0,0,0)],
  [(0,0,0),(20,0,1),(19,9,1),(18,12,1),(17,77,30),(16,129,43),(15,220,261),(14,161,75),(13,147,97),(12,187,475),(11,44,118),(10,5,83),(9,250,128),(8,303,182),(7,316,269),(6,287,253),(5,198,264),(4,254,315),(3,200,138),(2,170,16),(1,76,50),(0,0,259),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,1),(18,16,3),(17,17,14),(16,192,143),(15,293,68),(14,275,198),(13,35,486),(12,349,100),(11,481,58),(10,376,515),(9,293,189),(8,15,315),(7,228,185),(6,215,184),(5,145,245),(4,241,349),(3,49,433),(2,537,466),(1,181,161),(0,0,261),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,1),(18,0,17),(17,73,76),(16,103,197),(15,45,209),(14,261,210),(13,352,326),(12,296,142),(11,85,387),(10,363,125),(9,168,105),(8,397,333),(7,244,229),(6,221,202),(5,98,340),(4,67,304),(3,409,370),(2,145,327),(1,189,177),(0,0,263),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_4 : checkRows orbitTable [568, 572, 574, 577, 583, 588, 599, 602, 603, 608, 610, 621, 641, 646, 649, 657, 658, 667, 671, 673, 679, 680, 682, 684, 687, 688, 693, 694, 704, 707, 708, 709] [
  [(0,0,0),(20,0,1),(19,10,1),(18,8,21),(17,39,45),(16,228,112),(15,193,120),(14,189,165),(13,129,114),(12,35,492),(11,399,255),(10,40,433),(9,258,222),(8,200,166),(7,67,53),(6,70,60),(5,419,302),(4,40,358),(3,98,77),(2,351,125),(1,419,406),(0,0,267),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,1),(18,6,9),(17,44,53),(16,13,249),(15,96,52),(14,241,226),(13,154,145),(12,229,182),(11,245,170),(10,349,278),(9,44,24),(8,359,342),(7,278,268),(6,228,222),(5,53,426),(4,312,252),(3,321,311),(2,297,175),(1,201,194),(0,0,269),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,1),(18,16,3),(17,4,14),(16,56,21),(15,40,18),(14,123,112),(13,415,409),(12,336,314),(11,169,120),(10,247,197),(9,352,340),(8,27,19),(7,369,365),(6,305,300),(5,303,269),(4,21,417),(3,224,215),(2,533,474),(1,96,94),(0,0,270),(0,0,0)],
  [(0,0,0),(20,0,1),(19,7,1),(18,20,5),(17,31,84),(16,119,124),(15,122,127),(14,233,234),(13,308,309),(12,473,479),(11,49,62),(10,81,90),(9,389,393),(8,139,141),(7,290,291),(6,231,232),(5,243,248),(4,7,13),(3,70,72),(2,371,381),(1,208,209),(0,0,1),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,1),(18,6,9),(17,81,53),(16,244,37),(15,258,25),(14,166,184),(13,88,98),(12,222,297),(11,361,482),(10,288,397),(9,67,98),(8,369,405),(7,106,112),(6,80,88),(5,132,215),(4,418,75),(3,197,211),(2,15,179),(1,436,438),(0,0,3),(0,0,0)],
  [(0,0,0),(20,0,1),(19,7,1),(18,20,5),(17,67,84),(16,50,210),(15,282,98),(14,159,193),(13,247,267),(12,469,34),(11,172,365),(10,13,199),(9,4,57),(8,145,189),(7,114,136),(6,84,98),(5,326,43),(4,107,264),(3,378,408),(2,89,385),(1,437,448),(0,0,5),(0,0,0)],
  [(0,0,0),(20,0,1),(19,7,1),(18,20,5),(17,18,84),(16,280,294),(15,161,66),(14,85,154),(13,184,223),(12,463,132),(11,287,124),(10,493,315),(9,35,131),(8,151,242),(7,442,483),(6,324,350),(5,403,272),(4,212,86),(3,247,295),(2,368,394),(1,124,145),(0,0,9),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,1),(18,2,7),(17,43,69),(16,45,101),(15,228,174),(14,197,277),(13,70,117),(12,74,316),(11,176,64),(10,313,203),(9,76,191),(8,263,381),(7,348,393),(6,248,281),(5,349,254),(4,199,108),(3,97,152),(2,182,293),(1,233,251),(0,0,11),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,1),(18,18,15),(17,24,6),(16,65,136),(15,56,3),(14,138,215),(13,209,255),(12,112,373),(11,130,39),(10,264,166),(9,235,350),(8,305,14),(7,155,208),(6,91,126),(5,34,397),(4,55,411),(3,47,104),(2,319,437),(1,453,481),(0,0,12),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,1),(18,10,11),(17,9,38),(16,167,12),(15,83,76),(14,128,223),(13,363,413),(12,367,108),(11,492,483),(10,537,524),(9,173,303),(8,87,213),(7,170,227),(6,96,138),(5,228,217),(4,177,167),(3,222,292),(2,386,96),(1,461,491),(0,0,14),(0,0,0)],
  [(0,0,0),(20,0,1),(19,7,1),(18,20,5),(17,55,84),(16,213,82),(15,30,42),(14,12,108),(13,119,180),(12,457,231),(11,411,438),(10,420,447),(9,61,208),(8,158,302),(7,277,328),(6,177,220),(5,47,66),(4,314,339),(3,120,194),(2,84,400),(1,340,377),(0,0,16),(0,0,0)],
  [(0,0,0),(20,0,1),(19,7,1),(18,20,5),(17,5,84),(16,139,165),(15,202,17),(14,224,66),(13,53,136),(12,449,338),(11,532,196),(10,345,21),(9,87,281),(8,165,360),(7,105,184),(6,31,87),(5,123,294),(4,421,146),(3,434,94),(2,361,406),(1,40,77),(0,0,19),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,1),(18,10,11),(17,34,38),(16,262,268),(15,288,291),(14,196,98),(13,176,285),(12,353,411),(11,292,300),(10,317,322),(9,255,115),(8,112,391),(7,154,266),(6,43,124),(5,28,33),(4,59,65),(3,268,424),(2,103,114),(1,54,113),(0,0,21),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,1),(18,2,7),(17,19,69),(16,69,140),(15,19,65),(14,187,104),(13,332,442),(12,50,150),(11,99,199),(10,53,139),(9,192,72),(8,295,180),(7,168,289),(6,46,136),(5,222,298),(4,179,251),(3,23,172),(2,173,320),(1,61,126),(0,0,23),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,1),(18,6,9),(17,44,53),(16,134,249),(15,96,172),(14,11,226),(13,221,351),(12,189,342),(11,539,126),(10,430,27),(9,237,135),(8,10,313),(7,77,206),(6,355,68),(5,169,275),(4,165,282),(3,294,31),(2,539,210),(1,166,236),(0,0,24),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,1),(18,2,7),(17,56,69),(16,3,229),(15,190,41),(14,110,64),(13,269,404),(12,41,256),(11,228,508),(10,532,259),(9,219,149),(8,308,235),(7,5,134),(6,284,8),(5,304,90),(4,286,74),(3,319,69),(2,445,325),(1,274,354),(0,0,29),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,1),(18,18,15),(17,36,6),(16,23,263),(15,14,179),(14,50,10),(13,395,32),(12,91,322),(11,188,488),(10,481,218),(9,371,306),(8,348,277),(7,301,435),(6,128,242),(5,432,227),(4,134,373),(3,267,26),(2,21,468),(1,508,43),(0,0,30),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,1),(18,8,21),(17,27,45),(16,212,279),(15,232,187),(14,97,79),(13,66,231),(12,529,308),(11,386,284),(10,522,417),(9,88,66),(8,271,243),(7,30,183),(6,290,28),(5,255,179),(4,102,28),(3,244,21),(2,50,168),(1,283,374),(0,0,33),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,1),(18,6,9),(17,33,53),(16,293,121),(15,143,125),(14,152,148),(13,93,263),(12,179,525),(11,230,202),(10,291,263),(9,292,283),(8,23,17),(7,237,391),(6,64,190),(5,327,301),(4,382,351),(3,43,252),(2,534,220),(1,82,167),(0,0,35),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,1),(18,16,3),(17,78,14),(16,38,190),(15,87,89),(14,30,31),(13,361,22),(12,293,97),(11,147,155),(10,180,183),(9,184,185),(8,98,99),(7,334,13),(6,139,272),(5,140,143),(4,83,85),(3,374,156),(2,246,516),(1,525,68),(0,0,36),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,1),(18,2,7),(17,43,69),(16,162,101),(15,228,284),(14,259,277),(13,142,324),(12,28,447),(11,468,27),(10,395,504),(9,275,297),(8,325,351),(7,152,327),(6,376,122),(5,24,108),(4,62,139),(3,67,293),(2,439,331),(1,192,282),(0,0,37),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,1),(18,18,15),(17,24,6),(16,184,136),(15,56,133),(14,195,215),(13,276,445),(12,81,507),(11,430,12),(10,326,467),(9,8,45),(8,364,400),(7,457,133),(6,223,360),(5,151,247),(4,347,6),(3,20,246),(2,17,476),(1,413,521),(0,0,38),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,1),(18,6,9),(17,70,53),(16,227,205),(15,4,97),(14,73,100),(13,30,217),(12,170,86),(11,345,510),(10,227,381),(9,318,362),(8,29,70),(7,62,241),(6,299,55),(5,404,93),(4,45,166),(3,347,150),(2,268,228),(1,298,400),(0,0,40),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,1),(18,16,3),(17,29,14),(16,269,276),(15,253,60),(14,249,285),(13,292,472),(12,284,194),(11,272,462),(10,121,299),(9,213,259),(8,105,149),(7,167,347),(6,380,135),(5,216,376),(4,181,338),(3,243,55),(2,511,520),(1,197,290),(0,0,42),(0,0,0)],
  [(0,0,0),(20,0,1),(19,7,1),(18,20,5),(17,55,84),(16,35,82),(15,30,166),(14,65,108),(13,191,376),(12,424,383),(11,154,398),(10,499,187),(9,257,316),(8,209,272),(7,75,265),(6,302,67),(5,162,358),(4,168,365),(3,93,339),(2,347,426),(1,306,417),(0,0,44),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,1),(18,14,13),(17,35,22),(16,53,117),(15,159,290),(14,9,51),(13,323,9),(12,470,435),(11,110,376),(10,439,148),(9,405,60),(8,244,323),(7,366,72),(6,151,297),(5,285,62),(4,26,225),(3,42,290),(2,464,30),(1,539,91),(0,0,45),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,1),(18,6,9),(17,20,53),(16,154,290),(15,181,64),(14,1,60),(13,460,175),(12,165,176),(11,474,266),(10,156,508),(9,349,17),(8,34,122),(7,382,96),(6,156,310),(5,48,321),(4,144,426),(3,216,51),(2,527,232),(1,543,102),(0,0,47),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,1),(18,0,17),(17,0,76),(16,177,28),(15,0,201),(14,231,6),(13,99,306),(12,221,238),(11,434,244),(10,105,470),(9,81,178),(8,74,159),(7,194,390),(6,0,159),(5,175,23),(4,0,290),(3,169,3),(2,117,387),(1,213,317),(0,0,49),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,1),(18,6,9),(17,57,53),(16,91,78),(15,51,39),(14,216,22),(13,410,130),(12,161,291),(11,42,29),(10,95,80),(9,373,92),(8,43,170),(7,224,433),(6,10,179),(5,126,113),(4,250,236),(3,92,380),(2,262,240),(1,222,334),(0,0,52),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,1),(18,10,11),(17,82,38),(16,148,181),(15,131,152),(14,35,144),(13,301,24),(12,324,452),(11,477,514),(10,476,513),(9,1,151),(8,153,299),(7,122,346),(6,319,103),(5,68,97),(4,237,268),(3,371,231),(2,86,139),(1,329,460),(0,0,53),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,1),(18,4,19),(17,63,61),(16,171,217),(15,244,271),(14,272,84),(13,429,160),(12,369,512),(11,437,491),(10,412,471),(9,158,309),(8,188,347),(7,423,156),(6,167,337),(5,190,236),(4,94,133),(3,318,182),(2,205,294),(1,18,134),(0,0,54),(0,0,0)],
  [(0,0,0),(20,0,1),(19,7,1),(18,20,5),(17,42,84),(16,195,252),(15,73,117),(14,207,28),(13,59,290),(12,414,25),(11,395,467),(10,352,427),(9,311,53),(8,226,395),(7,236,461),(6,12,188),(5,319,379),(4,384,435),(3,264,133),(2,340,438),(1,227,341),(0,0,55),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_5 : checkRows orbitTable [713, 715, 716, 722, 733, 737, 741, 742, 749, 757, 762, 766, 778, 785, 793, 799, 806, 808, 809, 810, 812, 814, 818, 821, 825, 830, 837, 838, 841, 842, 846, 851] [
  [(0,0,0),(20,0,1),(19,2,1),(18,18,15),(17,48,6),(16,278,94),(15,265,48),(14,265,91),(13,84,329),(12,70,263),(11,236,378),(10,134,274),(9,95,269),(8,392,144),(7,436,181),(6,171,347),(5,391,65),(4,217,331),(3,65,373),(2,286,492),(1,23,142),(0,0,56),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,1),(18,6,9),(17,8,53),(16,22,161),(15,217,16),(14,146,273),(13,357,85),(12,155,387),(11,161,329),(10,25,192),(9,398,170),(8,53,222),(7,51,288),(6,246,45),(5,200,346),(4,354,63),(3,404,269),(2,522,247),(1,449,41),(0,0,57),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,1),(18,0,17),(17,73,76),(16,42,197),(15,45,157),(14,82,210),(13,469,222),(12,208,437),(11,119,310),(10,518,154),(9,141,328),(8,91,266),(7,344,95),(6,90,279),(5,333,46),(4,206,357),(3,345,226),(2,112,401),(1,127,246),(0,0,58),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,1),(18,8,21),(17,39,45),(16,166,112),(15,193,55),(14,16,165),(13,266,12),(12,502,243),(11,442,183),(10,175,478),(9,233,30),(8,317,116),(7,165,413),(6,329,134),(5,212,14),(4,183,416),(3,41,364),(2,315,196),(1,338,489),(0,0,59),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,1),(18,8,21),(17,75,45),(16,100,194),(15,63,28),(14,229,122),(13,204,461),(12,494,351),(11,18,493),(10,116,51),(9,258,103),(8,328,166),(7,2,263),(6,183,6),(5,295,237),(4,291,231),(3,344,258),(2,28,199),(1,37,173),(0,0,63),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,1),(18,6,9),(17,81,53),(16,183,37),(15,258,259),(14,288,184),(13,226,492),(12,145,29),(11,401,402),(10,434,436),(9,44,319),(8,69,342),(7,209,481),(6,336,170),(5,366,367),(4,126,127),(3,140,68),(2,519,254),(1,353,520),(0,0,65),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,1),(18,4,19),(17,1,61),(16,267,172),(15,165,200),(14,41,253),(13,252,28),(12,354,268),(11,246,311),(10,208,280),(9,240,118),(8,212,100),(7,410,204),(6,106,330),(5,433,50),(4,400,27),(3,368,302),(2,475,314),(1,149,288),(0,0,66),(0,0,0)],
  [(0,0,0),(20,0,1),(19,7,1),(18,20,5),(17,67,84),(16,288,210),(15,282,33),(14,281,193),(13,375,165),(12,403,331),(11,211,289),(10,152,243),(9,389,276),(8,247,141),(7,222,11),(6,339,178),(5,118,186),(4,253,325),(3,316,255),(2,56,454),(1,359,529),(0,0,67),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,1),(18,0,17),(17,12,76),(16,137,150),(15,256,72),(14,151,86),(13,291,89),(12,190,184),(11,489,136),(10,304,520),(9,223,138),(8,114,28),(7,330,131),(6,39,268),(5,134,297),(4,87,243),(3,403,348),(2,376,411),(1,255,427),(0,0,69),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,1),(18,18,15),(17,24,6),(16,7,136),(15,56,241),(14,256,215),(13,346,153),(12,46,106),(11,173,516),(10,409,200),(9,207,153),(8,11,368),(7,253,71),(6,348,207),(5,267,102),(4,196,35),(3,428,398),(2,273,510),(1,373,16),(0,0,73),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,1),(18,10,11),(17,9,38),(16,113,12),(15,83,15),(14,246,223),(13,482,317),(12,300,408),(11,527,405),(10,132,14),(9,142,111),(8,190,160),(7,271,94),(6,353,217),(5,25,372),(4,326,224),(3,166,148),(2,356,163),(1,380,28),(0,0,78),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,1),(18,8,21),(17,15,45),(16,193,147),(15,273,248),(14,7,294),(13,13,350),(12,484,94),(11,367,314),(10,458,401),(9,344,330),(8,350,339),(7,478,309),(6,121,379),(5,94,56),(4,159,120),(3,400,393),(2,304,217),(1,168,339),(0,0,79),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,1),(18,2,7),(17,32,69),(16,142,272),(15,268,58),(14,164,190),(13,81,430),(12,524,250),(11,451,57),(10,319,488),(9,106,145),(8,403,25),(7,109,460),(6,211,92),(5,300,421),(4,115,235),(3,214,233),(2,142,374),(1,73,254),(0,0,82),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,1),(18,4,19),(17,63,61),(16,292,217),(15,244,103),(14,34,84),(13,489,364),(12,335,110),(11,179,452),(10,490,210),(9,355,2),(8,240,319),(7,234,93),(6,293,186),(5,312,92),(4,387,158),(3,289,322),(2,467,333),(1,523,165),(0,0,83),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,1),(18,0,17),(17,73,76),(16,159,197),(15,45,264),(14,143,210),(13,41,419),(12,166,39),(11,415,278),(10,49,450),(9,335,23),(8,142,237),(7,147,32),(6,221,119),(5,12,340),(4,67,388),(3,313,370),(2,370,428),(1,88,279),(0,0,85),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,1),(18,8,21),(17,39,45),(16,287,112),(15,193,177),(14,71,165),(13,335,216),(12,468,395),(11,182,140),(10,252,214),(9,5,140),(8,374,92),(7,463,345),(6,70,367),(5,336,302),(4,40,11),(3,16,77),(2,13,233),(1,300,527),(0,0,89),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,1),(18,10,11),(17,71,38),(16,135,55),(15,168,211),(14,237,56),(13,249,144),(12,272,254),(11,458,1),(10,407,495),(9,255,407),(8,218,391),(7,84,480),(6,154,73),(5,345,408),(4,306,372),(3,88,170),(2,344,186),(1,206,425),(0,0,92),(0,0,0)],
  [(0,0,0),(20,0,1),(19,7,1),(18,20,5),(17,31,84),(16,175,124),(15,122,183),(14,117,234),(13,5,406),(12,374,377),(11,379,499),(10,294,411),(9,143,314),(8,300,63),(7,193,92),(6,231,157),(5,158,248),(4,7,99),(3,425,72),(2,36,487),(1,99,312),(0,0,94),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,1),(18,14,13),(17,10,22),(16,198,156),(15,236,13),(14,57,179),(13,139,38),(12,417,430),(11,334,480),(10,241,368),(9,295,56),(8,343,104),(7,492,387),(6,77,2),(5,280,393),(4,296,395),(3,365,29),(2,158,90),(1,313,2),(0,0,95),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,1),(18,8,21),(17,75,45),(16,219,194),(15,63,156),(14,295,122),(13,272,174),(12,462,485),(11,294,455),(10,181,323),(9,38,215),(8,384,143),(7,296,202),(6,309,237),(5,410,95),(4,141,262),(3,310,414),(2,289,241),(1,1,216),(0,0,97),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,1),(18,18,15),(17,36,6),(16,259,263),(15,14,123),(14,170,10),(13,25,432),(12,14,64),(11,225,409),(10,76,257),(9,348,113),(8,46,219),(7,394,308),(6,3,317),(5,224,377),(4,280,429),(3,212,306),(2,525,529),(1,434,110),(0,0,99),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,1),(18,6,9),(17,81,53),(16,6,37),(15,258,86),(14,47,184),(13,288,205),(12,111,168),(11,142,364),(10,514,177),(9,237,12),(8,121,313),(7,12,412),(6,80,14),(5,40,215),(4,418,152),(3,114,211),(2,234,295),(1,319,12),(0,0,100),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,1),(18,4,19),(17,1,61),(16,88,172),(15,165,21),(14,99,253),(13,318,233),(12,320,412),(11,540,280),(10,283,28),(9,19,232),(8,267,72),(7,218,130),(6,240,176),(5,109,344),(4,255,54),(3,340,24),(2,181,350),(1,111,331),(0,0,101),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,1),(18,8,21),(17,27,45),(16,146,279),(15,232,129),(14,212,79),(13,211,128),(12,456,42),(11,424,217),(10,122,459),(9,64,290),(8,394,192),(7,118,49),(6,165,101),(5,55,324),(4,244,84),(3,187,300),(2,6,248),(1,225,454),(0,0,103),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,1),(18,6,9),(17,33,53),(16,234,121),(15,143,57),(14,270,148),(13,230,159),(12,104,282),(11,265,123),(10,441,295),(9,263,86),(8,130,370),(7,329,261),(6,321,266),(5,120,11),(4,90,410),(3,423,110),(2,504,305),(1,20,238),(0,0,105),(0,0,0)],
  [(0,0,0),(20,0,1),(19,7,1),(18,20,5),(17,18,84),(16,41,294),(15,161,137),(14,264,154),(13,380,328),(12,361,22),(11,72,23),(10,160,110),(9,202,50),(8,320,163),(7,340,286),(6,324,276),(5,315,272),(4,212,164),(3,165,295),(2,29,496),(1,25,244),(0,0,107),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,1),(18,0,17),(17,49,76),(16,187,241),(15,139,169),(14,133,44),(13,297,254),(12,147,434),(11,342,413),(10,308,377),(9,32,324),(8,167,56),(7,462,411),(6,20,366),(5,328,380),(4,41,95),(3,238,397),(2,360,449),(1,459,154),(0,0,111),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,1),(18,16,3),(17,29,14),(16,208,276),(15,253,294),(14,69,285),(13,424,378),(12,198,487),(11,305,389),(10,260,333),(9,184,65),(8,206,99),(7,267,225),(6,252,216),(5,17,79),(4,330,392),(3,186,342),(2,479,57),(1,132,368),(0,0,112),(0,0,0)],
  [(0,0,0),(20,0,1),(19,7,1),(18,20,5),(17,55,84),(16,271,82),(15,30,109),(14,182,108),(13,327,280),(12,356,118),(11,194,321),(10,97,225),(9,229,123),(8,330,216),(7,176,129),(6,177,143),(5,396,66),(4,314,425),(3,37,194),(2,311,501),(1,237,496),(0,0,114),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,1),(18,14,13),(17,35,22),(16,291,117),(15,159,233),(14,124,51),(13,446,412),(12,405,173),(11,151,297),(10,44,185),(9,380,280),(8,367,258),(7,477,432),(6,24,377),(5,82,199),(4,162,289),(3,422,146),(2,422,108),(1,464,164),(0,0,115),(0,0,0)],
  [(0,0,0),(20,0,1),(19,9,1),(18,12,1),(17,40,30),(16,77,254),(15,54,176),(14,176,118),(13,463,437),(12,54,416),(11,6,220),(10,355,38),(9,165,78),(8,109,26),(7,191,153),(6,182,155),(5,152,329),(4,9,180),(3,210,390),(2,378,155),(1,240,506),(0,0,117),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,1),(18,4,19),(17,26,61),(16,180,133),(15,78,239),(14,169,126),(13,126,100),(12,309,153),(11,347,100),(10,85,384),(9,102,43),(8,291,229),(7,205,179),(6,185,166),(5,352,153),(4,131,381),(3,396,141),(2,447,366),(1,242,515),(0,0,119),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_6 : checkRows orbitTable [852, 854, 856, 862, 864, 871, 874, 877, 883, 884, 889, 897, 903, 904, 908, 914, 915, 917, 918, 924, 925, 926, 933, 936, 946, 961, 964, 973, 976, 979, 988, 989] [
  [(0,0,0),(20,0,1),(19,7,1),(18,20,5),(17,5,84),(16,201,165),(15,202,79),(14,106,66),(13,262,237),(12,352,219),(11,308,84),(10,29,336),(9,257,198),(8,338,272),(7,10,479),(6,31,13),(5,35,294),(4,421,234),(3,338,94),(2,25,506),(1,475,179),(0,0,121),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,1),(18,8,21),(17,51,45),(16,246,237),(15,158,44),(14,286,248),(13,17,491),(12,442,348),(11,232,41),(10,466,268),(9,146,99),(8,6,366),(7,108,91),(6,104,89),(5,288,137),(4,119,401),(3,236,1),(2,275,261),(1,356,80),(0,0,122),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,1),(18,18,15),(17,11,6),(16,285,9),(15,106,12),(14,163,135),(13,283,270),(12,538,448),(11,157,7),(10,339,188),(9,40,410),(8,76,37),(7,215,200),(6,187,174),(5,104,416),(4,257,132),(3,135,327),(2,517,10),(1,248,526),(0,0,124),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,1),(18,4,19),(17,63,61),(16,116,217),(15,244,215),(14,94,84),(13,61,56),(12,303,261),(11,475,414),(10,17,510),(9,129,114),(8,301,286),(7,34,31),(6,36,33),(5,427,385),(4,232,191),(3,257,40),(2,172,369),(1,482,198),(0,0,127),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,1),(18,14,13),(17,23,22),(16,151,286),(15,197,188),(14,269,266),(13,333,331),(12,396,384),(11,392,369),(10,449,425),(9,22,13),(8,386,378),(7,132,128),(6,108,107),(5,238,223),(4,380,355),(3,163,375),(2,417,118),(1,367,95),(0,0,129),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,1),(18,16,3),(17,54,14),(16,4,231),(15,173,219),(14,141,156),(13,245,257),(12,183,241),(11,116,222),(10,59,151),(9,266,291),(8,231,251),(7,247,259),(6,196,203),(5,250,334),(4,203,281),(3,234,36),(2,193,72),(1,260,10),(0,0,132),(0,0,0)],
  [(0,0,0),(20,0,1),(19,7,1),(18,20,5),(17,79,84),(16,67,39),(15,240,26),(14,254,282),(13,135,152),(12,345,420),(11,14,150),(10,437,46),(9,311,351),(8,352,395),(7,159,178),(6,114,130),(5,191,313),(4,189,310),(3,86,317),(2,20,513),(1,376,117),(0,0,135),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,1),(18,2,7),(17,19,69),(16,130,140),(15,19,136),(14,68,104),(13,23,44),(12,481,52),(11,440,87),(10,270,473),(9,359,404),(8,55,107),(7,70,90),(6,46,63),(5,138,298),(4,179,343),(3,361,172),(2,402,416),(1,498,231),(0,0,137),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,1),(18,10,11),(17,71,38),(16,253,55),(15,168,31),(14,5,56),(13,315,349),(12,232,404),(11,205,507),(10,485,236),(9,33,108),(8,275,358),(7,373,409),(6,280,303),(5,20,260),(4,153,394),(3,60,308),(2,47,222),(1,169,465),(0,0,139),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,1),(18,4,19),(17,50,61),(16,277,90),(15,285,167),(14,235,2),(13,440,464),(12,292,454),(11,163,487),(10,424,195),(9,186,267),(8,322,410),(7,189,223),(6,123,153),(5,148,402),(4,10,261),(3,10,260),(2,165,375),(1,384,139),(0,0,140),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,1),(18,18,15),(17,36,6),(16,83,263),(15,14,231),(14,227,10),(13,94,138),(12,519,200),(11,518,371),(10,143,6),(9,122,225),(8,101,195),(7,203,239),(6,128,164),(5,347,227),(4,134,25),(3,184,26),(2,244,26),(1,387,147),(0,0,141),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,1),(18,14,13),(17,47,22),(16,251,245),(15,118,115),(14,38,139),(13,143,201),(12,380,126),(11,207,201),(10,248,239),(9,104,243),(8,2,129),(7,116,177),(6,59,99),(5,42,37),(4,248,242),(3,208,64),(2,138,130),(1,519,259),(0,0,146),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,1),(18,0,17),(17,12,76),(16,76,150),(15,256,11),(14,267,86),(13,421,480),(12,121,477),(11,520,69),(10,462,9),(9,195,361),(8,214,390),(7,431,8),(6,294,344),(5,368,6),(4,223,307),(3,334,204),(2,345,481),(1,184,503),(0,0,149),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,1),(18,16,3),(17,78,14),(16,97,190),(15,87,154),(14,206,31),(13,50,122),(12,164,534),(11,485,46),(10,400,517),(9,352,100),(8,250,19),(7,238,306),(6,139,192),(5,58,143),(4,83,163),(3,285,156),(2,463,85),(1,403,171),(0,0,151),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,1),(18,14,13),(17,83,22),(16,179,33),(15,277,85),(14,262,95),(13,75,156),(12,376,225),(11,322,509),(10,173,353),(9,134,315),(8,7,178),(7,446,29),(6,296,354),(5,121,266),(4,353,69),(3,84,402),(2,413,135),(1,188,514),(0,0,153),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,1),(18,0,17),(17,49,76),(16,10,241),(15,139,281),(14,191,44),(13,368,444),(12,114,33),(11,93,375),(10,389,130),(9,223,16),(8,220,28),(7,262,342),(6,148,213),(5,10,232),(4,334,118),(3,207,103),(2,65,488),(1,418,185),(0,0,156),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,1),(18,16,3),(17,29,14),(16,30,276),(15,253,128),(14,131,285),(13,485,77),(12,160,93),(11,52,350),(10,320,93),(9,375,177),(8,261,71),(7,69,151),(6,380,61),(5,135,376),(4,181,423),(3,158,55),(2,183,91),(1,92,408),(0,0,158),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,1),(18,4,19),(17,74,61),(16,71,47),(15,205,93),(14,13,167),(13,260,353),(12,267,204),(11,524,307),(10,219,12),(9,270,74),(8,345,150),(7,172,258),(6,72,140),(5,387,213),(4,320,145),(3,58,395),(2,430,395),(1,538,295),(0,0,160),(0,0,0)],
  [(0,0,0),(20,0,1),(19,7,1),(18,20,5),(17,55,84),(16,93,82),(15,30,218),(14,242,108),(13,385,468),(12,323,269),(11,490,286),(10,165,521),(9,4,236),(8,388,189),(7,475,68),(6,302,375),(5,76,358),(4,168,20),(3,9,339),(2,8,530),(1,199,534),(0,0,161),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,1),(18,6,9),(17,20,53),(16,218,290),(15,181,134),(14,175,60),(13,173,277),(12,69,77),(11,250,159),(10,371,284),(9,97,354),(8,194,39),(7,292,385),(6,156,233),(5,398,321),(4,144,80),(3,131,51),(2,204,352),(1,430,212),(0,0,164),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,1),(18,0,17),(17,0,76),(16,239,28),(15,0,257),(14,114,6),(13,302,405),(12,107,131),(11,215,131),(10,314,249),(9,251,91),(8,232,83),(7,97,199),(6,0,79),(5,84,23),(4,0,379),(3,82,3),(2,336,494),(1,103,433),(0,0,165),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,1),(18,16,3),(17,66,14),(16,257,63),(15,135,99),(14,53,239),(13,431,36),(12,154,185),(11,174,108),(10,265,202),(9,401,252),(8,269,124),(7,389,7),(6,234,314),(5,208,167),(4,288,233),(3,34,387),(2,456,98),(1,316,106),(0,0,166),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,1),(18,18,15),(17,11,6),(16,110,9),(15,106,141),(14,218,135),(13,358,454),(12,501,57),(11,449,513),(10,421,486),(9,235,110),(8,131,14),(7,19,127),(6,315,21),(5,218,270),(4,110,157),(3,107,45),(2,230,52),(1,220,22),(0,0,169),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,1),(18,0,17),(17,37,76),(16,168,115),(15,178,230),(14,37,258),(13,241,367),(12,101,230),(11,326,445),(10,253,361),(9,278,169),(8,236,135),(7,414,48),(6,241,332),(5,166,251),(4,105,190),(3,392,324),(2,61,497),(1,326,130),(0,0,171),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,1),(18,6,9),(17,8,53),(16,81,161),(15,217,77),(14,26,273),(13,45,192),(12,56,276),(11,494,226),(10,244,526),(9,152,83),(8,207,147),(7,444,89),(6,246,352),(5,115,346),(4,354,143),(3,305,269),(2,200,359),(1,332,146),(0,0,175),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,1),(18,4,19),(17,50,61),(16,95,90),(15,285,280),(14,3,2),(13,7,177),(12,244,60),(11,456,448),(10,501,492),(9,379,376),(8,377,375),(7,485,150),(6,257,383),(5,263,256),(4,303,297),(3,418,416),(2,418,412),(1,345,170),(0,0,177),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,1),(18,8,21),(17,75,45),(16,157,194),(15,63,91),(14,113,122),(13,399,65),(12,399,233),(11,332,380),(10,318,366),(9,5,20),(8,80,92),(7,388,66),(6,183,313),(5,204,237),(4,291,323),(3,256,258),(2,251,321),(1,471,275),(0,0,180),(0,0,0)],
  [(0,0,0),(20,0,1),(19,7,1),(18,20,5),(17,67,84),(16,50,210),(15,282,98),(14,159,193),(13,73,267),(12,299,213),(11,537,184),(10,367,23),(9,143,194),(8,16,63),(7,114,304),(6,339,98),(5,31,186),(4,253,409),(3,232,255),(2,271,18),(1,250,87),(0,0,183),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,1),(18,2,7),(17,7,69),(16,114,16),(15,61,196),(14,274,24),(13,458,162),(12,436,398),(11,421,114),(10,201,456),(9,192,254),(8,125,180),(7,33,221),(6,267,30),(5,412,173),(4,239,5),(3,79,113),(2,100,469),(1,362,193),(0,0,184),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,1),(18,6,9),(17,33,53),(16,173,121),(15,143,292),(14,92,148),(13,366,54),(12,38,18),(11,296,53),(10,47,325),(9,237,310),(8,234,313),(7,429,126),(6,191,341),(5,357,154),(4,227,34),(3,357,406),(2,470,372),(1,485,307),(0,0,186),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,1),(18,18,15),(17,24,6),(16,65,136),(15,56,3),(14,138,215),(13,37,255),(12,478,542),(11,504,404),(10,89,539),(9,371,68),(8,164,277),(7,155,363),(6,348,126),(5,181,102),(4,196,117),(3,330,398),(2,493,75),(1,262,114),(0,0,190),(0,0,0)],
  [(0,0,0),(20,0,1),(19,9,1),(18,12,1),(17,3,30),(16,87,169),(15,186,145),(14,76,160),(13,171,382),(12,523,66),(11,461,383),(10,32,500),(9,109,230),(8,201,329),(7,459,174),(6,198,363),(5,308,240),(4,49,422),(3,279,343),(2,71,223),(1,494,330),(0,0,192),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_7 : checkRows orbitTable [992, 993, 994, 998, 999, 1003, 1008, 1016, 1017, 1019, 1022, 1023, 1024, 1028, 1029, 1030, 1035, 1037, 1038, 1040, 1047, 1048, 1056, 1057, 1066, 1069, 1072, 1078, 1091, 1093, 1099, 1100] [
  [(0,0,0),(20,0,1),(19,8,1),(18,16,3),(17,29,14),(16,145,276),(15,253,237),(14,188,285),(13,57,282),(12,130,236),(11,338,313),(10,405,372),(9,155,287),(8,324,42),(7,360,88),(6,117,291),(5,246,225),(4,38,19),(3,128,196),(2,440,127),(1,60,447),(0,0,193),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,1),(18,10,11),(17,9,38),(16,167,12),(15,83,76),(14,128,223),(13,196,413),(12,172,307),(11,301,291),(10,342,330),(9,308,31),(8,361,85),(7,170,383),(6,353,138),(5,378,372),(4,326,313),(3,78,148),(2,19,277),(1,265,128),(0,0,194),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,1),(18,4,19),(17,74,61),(16,191,47),(15,205,207),(14,67,167),(13,330,42),(12,227,359),(11,267,273),(10,292,296),(9,48,188),(8,408,127),(7,473,197),(6,201,372),(5,67,71),(4,174,178),(3,32,100),(2,140,419),(1,499,336),(0,0,195),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,1),(18,2,7),(17,80,69),(16,275,186),(15,111,153),(14,121,230),(13,354,72),(12,426,45),(11,104,186),(10,73,144),(9,246,400),(8,140,290),(7,186,408),(6,358,150),(5,136,189),(4,17,79),(3,254,337),(2,93,478),(1,269,137),(0,0,198),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,1),(18,18,15),(17,60,6),(16,295,221),(15,224,272),(14,61,174),(13,466,213),(12,472,96),(11,75,165),(10,19,112),(9,397,144),(8,172,340),(7,484,220),(6,204,382),(5,257,338),(4,305,378),(3,205,287),(2,212,81),(1,505,343),(0,0,199),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,1),(18,16,3),(17,66,14),(16,80,63),(15,135,213),(14,111,239),(13,490,239),(12,122,346),(11,465,78),(10,327,502),(9,184,365),(8,334,99),(7,198,430),(6,361,161),(5,331,19),(4,140,267),(3,6,96),(2,161,131),(1,273,144),(0,0,201),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,1),(18,8,21),(17,51,45),(16,185,237),(15,158,279),(14,103,248),(13,155,398),(12,378,85),(11,271,517),(10,60,298),(9,119,322),(8,111,307),(7,211,456),(6,365,173),(5,86,276),(4,266,31),(3,178,282),(2,239,337),(1,277,152),(0,0,203),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,1),(18,4,19),(17,63,61),(16,54,217),(15,244,160),(14,209,84),(13,203,451),(12,217,4),(11,511,336),(10,157,1),(9,102,339),(8,9,229),(7,125,381),(6,293,105),(5,219,92),(4,387,249),(3,203,322),(2,136,432),(1,398,266),(0,0,204),(0,0,0)],
  [(0,0,0),(20,0,1),(19,7,1),(18,20,5),(17,42,84),(16,75,252),(15,73,286),(14,153,28),(13,336,92),(12,271,71),(11,471,315),(10,106,505),(9,257,77),(8,41,272),(7,427,196),(6,137,340),(5,354,229),(4,230,112),(3,154,275),(2,264,39),(1,81,500),(0,0,205),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,1),(18,8,21),(17,2,45),(16,118,25),(15,24,255),(14,32,205),(13,90,362),(12,372,175),(11,390,277),(10,542,423),(9,146,392),(8,117,366),(7,42,303),(6,219,38),(5,168,75),(4,375,279),(3,54,181),(2,507,346),(1,524,383),(0,0,206),(0,0,0)],
  [(0,0,0),(20,0,1),(19,9,1),(18,12,1),(17,28,30),(16,178,128),(15,101,62),(14,147,33),(13,474,259),(12,510,362),(11,274,214),(10,364,301),(9,193,39),(8,224,81),(7,439,219),(6,142,349),(5,106,60),(4,360,309),(3,328,38),(2,341,242),(1,85,510),(0,0,207),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,1),(18,6,9),(17,8,53),(16,199,161),(15,217,195),(14,83,273),(13,113,386),(12,13,418),(11,234,189),(10,307,269),(9,349,196),(8,264,122),(7,243,28),(6,374,200),(5,233,192),(4,210,173),(3,278,427),(2,459,396),(1,291,176),(0,0,208),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,1),(18,0,17),(17,73,76),(16,222,197),(15,45,29),(14,25,210),(13,250,16),(12,73,471),(11,198,168),(10,258,230),(9,81,358),(8,306,159),(7,52,324),(6,221,47),(5,364,340),(4,67,39),(3,230,370),(2,34,532),(1,530,393),(0,0,209),(0,0,0)],
  [(0,0,0),(20,0,1),(19,7,1),(18,20,5),(17,79,84),(16,8,39),(15,240,260),(14,74,282),(13,273,47),(12,264,156),(11,40,80),(10,41,78),(9,284,154),(8,51,337),(7,257,47),(6,378,210),(5,430,21),(4,340,370),(3,30,173),(2,523,46),(1,297,183),(0,0,212),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,1),(18,14,13),(17,59,22),(16,29,74),(15,67,105),(14,19,219),(13,397,183),(12,319,220),(11,10,60),(10,527,42),(9,22,313),(8,89,378),(7,63,341),(6,224,56),(5,117,163),(4,186,229),(3,415,126),(2,113,191),(1,535,402),(0,0,213),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,1),(18,8,21),(17,39,45),(16,49,112),(15,193,229),(14,250,165),(13,26,319),(12,366,290),(11,515,34),(10,477,4),(9,176,55),(8,126,12),(7,358,148),(6,70,289),(5,241,302),(4,40,98),(3,353,77),(2,231,353),(1,196,84),(0,0,214),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,1),(18,0,17),(17,25,76),(16,149,283),(15,214,2),(14,240,171),(13,185,467),(12,65,24),(11,312,479),(10,190,341),(9,112,10),(8,316,211),(7,368,173),(6,74,298),(5,3,131),(4,161,295),(3,102,261),(2,316,536),(1,203,93),(0,0,215),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,1),(18,10,11),(17,71,38),(16,196,55),(15,168,266),(14,120,56),(13,441,244),(12,152,141),(11,235,435),(10,84,273),(9,1,333),(8,399,299),(7,482,283),(6,154,381),(5,253,408),(4,306,24),(3,4,170),(2,3,306),(1,97,541),(0,0,216),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,1),(18,4,19),(17,50,61),(16,216,90),(15,285,112),(14,59,2),(13,71,374),(12,203,197),(11,203,408),(10,26,233),(9,158,69),(8,21,347),(7,287,87),(6,384,230),(5,383,110),(4,148,322),(3,386,121),(2,132,446),(1,310,207),(0,0,217),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,1),(18,14,13),(17,10,22),(16,256,156),(15,236,75),(14,232,179),(13,343,141),(12,315,329),(11,117,362),(10,464,153),(9,51,385),(8,97,22),(7,384,195),(6,77,311),(5,193,393),(4,296,52),(3,277,29),(2,383,197),(1,211,104),(0,0,218),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,1),(18,16,3),(17,41,14),(16,109,107),(15,212,119),(14,102,70),(13,256,62),(12,99,180),(11,397,216),(10,69,431),(9,293,248),(8,363,315),(7,17,323),(6,160,18),(5,205,63),(4,116,408),(3,352,115),(2,153,150),(1,109,19),(0,0,221),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,1),(18,10,11),(17,21,38),(16,126,138),(15,36,242),(14,43,18),(13,381,202),(12,146,242),(11,356,192),(10,15,393),(9,33,402),(8,409,358),(7,312,124),(6,7,251),(5,339,196),(4,405,273),(3,301,66),(2,282,310),(1,322,228),(0,0,223),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,1),(18,6,9),(17,33,53),(16,293,121),(15,143,125),(14,152,148),(13,425,263),(12,541,159),(11,47,21),(10,117,86),(9,11,3),(8,288,279),(7,237,64),(6,321,190),(5,32,11),(4,90,68),(3,325,110),(2,176,409),(1,443,342),(0,0,226),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,1),(18,0,17),(17,12,76),(16,18,150),(15,256,251),(14,90,86),(13,55,390),(12,53,223),(11,16,3),(10,58,50),(9,168,164),(8,336,333),(7,41,361),(6,169,37),(5,159,149),(4,377,363),(3,276,61),(2,309,4),(1,119,35),(0,0,227),(0,0,0)],
  [(0,0,0),(20,0,1),(19,9,1),(18,12,1),(17,3,30),(16,204,169),(15,186,254),(14,136,160),(13,238,80),(12,488,201),(11,209,341),(10,101,240),(9,300,341),(8,254,294),(7,256,107),(6,328,209),(5,424,99),(4,342,18),(3,251,57),(2,329,263),(1,457,365),(0,0,229),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,1),(18,16,3),(17,29,14),(16,269,276),(15,253,60),(14,249,285),(13,127,472),(12,95,390),(11,89,281),(10,484,127),(9,352,396),(8,380,19),(7,167,26),(6,252,135),(5,370,79),(4,330,44),(3,101,342),(2,147,159),(1,30,490),(0,0,231),(0,0,0)],
  [(0,0,0),(20,0,1),(19,7,1),(18,20,5),(17,55,84),(16,35,82),(15,30,166),(14,65,108),(13,18,376),(12,240,9),(11,522,219),(10,305,11),(9,389,42),(8,82,141),(7,75,428),(6,177,67),(5,309,66),(4,314,78),(3,383,194),(2,515,67),(1,135,58),(0,0,234),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,1),(18,6,9),(17,20,53),(16,154,290),(15,181,64),(14,1,60),(13,305,175),(12,531,368),(11,285,82),(10,525,312),(9,67,157),(8,309,405),(7,382,255),(6,27,310),(5,187,29),(4,298,130),(3,74,332),(2,169,414),(1,346,272),(0,0,237),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,1),(18,16,3),(17,17,14),(16,132,143),(15,293,7),(14,96,198),(13,2,394),(12,88,37),(11,324,343),(10,334,357),(9,401,133),(8,401,124),(7,322,217),(6,342,261),(5,87,100),(4,100,111),(3,273,136),(2,144,171),(1,480,416),(0,0,243),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,1),(18,4,19),(17,63,61),(16,171,217),(15,244,271),(14,272,84),(13,271,160),(12,177,144),(11,251,298),(10,232,285),(9,294,34),(8,61,202),(7,423,321),(6,36,337),(5,343,385),(4,232,278),(3,174,40),(2,398,472),(1,364,303),(0,0,244),(0,0,0)],
  [(0,0,0),(20,0,1),(19,9,1),(18,12,1),(17,28,30),(16,2,128),(15,101,185),(14,201,33),(13,48,447),(12,476,496),(11,24,175),(10,445,55),(9,383,148),(8,280,54),(7,242,146),(6,273,197),(5,221,353),(4,216,341),(3,298,177),(2,44,278),(1,51,5),(0,0,246),(0,0,0)],
  [(0,0,0),(20,0,1),(19,5,1),(18,6,9),(17,8,53),(16,22,161),(15,217,16),(14,146,273),(13,182,85),(12,518,11),(11,529,148),(10,387,18),(9,124,305),(8,327,96),(7,51,454),(6,111,45),(5,355,54),(4,71,202),(3,249,129),(2,164,421),(1,258,218),(0,0,248),(0,0,0)]
] = true := by decide +kernel

private lemma rowChunk_8 : checkRows orbitTable [1103, 1104, 1107, 1108, 1114, 1118, 1121, 1123, 1128, 1138, 1140, 1143, 1145, 1146, 1152, 1153] [
  [(0,0,0),(20,0,1),(19,4,1),(18,10,11),(17,34,38),(16,85,268),(15,288,124),(14,257,98),(13,68,476),(12,125,188),(11,410,86),(10,216,446),(9,173,367),(8,30,213),(7,455,359),(6,43,359),(5,292,33),(4,59,228),(3,99,424),(2,531,334),(1,372,327),(0,0,250),(0,0,0)],
  [(0,0,0),(20,0,1),(19,11,1),(18,4,19),(17,13,61),(16,108,5),(15,126,249),(14,194,40),(13,208,116),(12,169,249),(11,370,67),(10,164,403),(9,325,107),(8,68,255),(7,254,171),(6,275,208),(5,418,177),(4,344,97),(3,52,366),(2,119,480),(1,56,17),(0,0,251),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,1),(18,8,21),(17,39,45),(16,166,112),(15,193,55),(14,16,165),(13,95,12),(12,332,427),(11,254,9),(10,3,287),(9,370,167),(8,174,398),(7,165,85),(6,199,134),(5,365,156),(4,332,125),(3,323,221),(2,489,382),(1,163,123),(0,0,253),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,1),(18,2,7),(17,19,69),(16,188,140),(15,19,189),(14,247,104),(13,228,148),(12,379,483),(11,221,528),(10,491,251),(9,106,326),(8,210,25),(7,467,379),(6,46,369),(5,52,298),(4,179,428),(3,271,172),(2,68,521),(1,379,333),(0,0,254),(0,0,0)],
  [(0,0,0),(20,0,1),(19,4,1),(18,10,11),(17,71,38),(16,17,55),(15,168,95),(14,180,56),(13,10,439),(12,120,302),(11,531,394),(10,150,20),(9,197,28),(8,36,270),(7,285,216),(6,280,227),(5,375,260),(4,153,51),(3,411,308),(2,266,339),(1,65,34),(0,0,255),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,1),(18,8,21),(17,75,45),(16,100,194),(15,63,28),(14,229,122),(13,31,461),(12,328,517),(11,373,303),(10,482,408),(9,395,242),(8,181,33),(7,2,426),(6,50,6),(5,5,388),(4,434,385),(3,201,118),(2,209,389),(1,386,351),(0,0,256),(0,0,0)],
  [(0,0,0),(20,0,1),(19,9,1),(18,12,1),(17,16,30),(16,160,1),(15,146,138),(14,48,243),(13,422,371),(12,465,148),(11,259,239),(10,302,290),(9,29,296),(8,298,156),(7,398,339),(6,364,320),(5,384,373),(4,424,407),(3,50,412),(2,37,292),(1,511,478),(0,0,257),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,1),(18,0,17),(17,62,76),(16,203,70),(15,92,104),(14,222,129),(13,193,134),(12,17,279),(11,180,200),(10,194,212),(9,335,201),(8,382,237),(7,15,453),(6,54,17),(5,194,209),(4,122,137),(3,381,304),(2,290,40),(1,390,363),(0,0,258),(0,0,0)],
  [(0,0,0),(20,0,1),(19,3,1),(18,14,13),(17,47,22),(16,11,245),(15,118,171),(14,214,139),(13,348,295),(12,266,16),(11,534,88),(10,469,22),(9,274,159),(8,154,49),(7,27,476),(6,59,26),(5,394,37),(4,248,336),(3,124,64),(2,367,243),(1,395,370),(0,0,260),(0,0,0)],
  [(0,0,0),(20,0,1),(19,7,1),(18,20,5),(17,18,84),(16,220,294),(15,161,6),(14,199,154),(13,151,120),(12,206,62),(11,139,420),(10,455,174),(9,143,73),(8,128,63),(7,50,24),(6,66,44),(5,348,128),(4,73,287),(3,48,15),(2,505,99),(1,409,389),(0,0,262),(0,0,0)],
  [(0,0,0),(20,0,1),(19,10,1),(18,8,21),(17,64,45),(16,260,66),(15,114,270),(14,81,36),(13,411,384),(12,317,167),(11,68,374),(10,331,103),(9,38,388),(8,198,143),(7,149,123),(6,144,120),(5,160,407),(4,204,16),(3,379,346),(2,202,403),(1,293,281),(0,0,264),(0,0,0)],
  [(0,0,0),(20,0,1),(19,9,1),(18,12,1),(17,3,30),(16,26,169),(15,186,80),(14,192,160),(13,303,284),(12,451,357),(11,501,306),(10,170,534),(9,79,36),(8,318,265),(7,60,46),(6,69,53),(5,101,392),(4,192,43),(3,225,199),(2,31,307),(1,415,399),(0,0,265),(0,0,0)],
  [(0,0,0),(20,0,1),(19,0,1),(18,0,17),(17,49,76),(16,68,241),(15,139,47),(14,72,44),(13,60,46),(12,6,467),(11,422,264),(10,63,457),(9,386,353),(8,402,354),(7,163,145),(6,148,133),(5,359,232),(4,334,208),(3,123,103),(2,284,53),(1,299,287),(0,0,266),(0,0,0)],
  [(0,0,0),(20,0,1),(19,8,1),(18,16,3),(17,29,14),(16,89,276),(15,253,184),(14,15,285),(13,199,181),(12,61,521),(11,382,242),(10,7,414),(9,125,90),(8,24,407),(7,465,452),(6,380,368),(5,45,376),(4,181,77),(3,71,55),(2,408,198),(1,537,528),(0,0,268),(0,0,0)],
  [(0,0,0),(20,0,1),(19,6,1),(18,2,7),(17,80,69),(16,215,186),(15,111,88),(14,238,230),(13,470,465),(12,358,343),(11,145,107),(10,215,179),(9,219,211),(8,239,235),(7,284,281),(6,229,226),(5,371,341),(4,154,129),(3,198,193),(2,59,542),(1,204,202),(0,0,271),(0,0,0)],
  [(0,0,0),(20,0,1),(19,2,1),(18,18,15),(17,60,6),(16,235,221),(15,224,216),(14,178,174),(13,108,105),(12,406,400),(11,103,92),(10,161,142),(9,371,369),(8,282,277),(7,86,83),(6,76,75),(5,59,39),(4,12,433),(3,147,145),(2,178,151),(1,428,426),(0,0,272),(0,0,0)]
] = true := by decide +kernel

private theorem all_rows : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 :=
  forall_append (checkRows_sound orbitTable_ok rowChunk_0) (forall_append (checkRows_sound orbitTable_ok rowChunk_1) (forall_append (checkRows_sound orbitTable_ok rowChunk_2) (forall_append (checkRows_sound orbitTable_ok rowChunk_3) (forall_append (checkRows_sound orbitTable_ok rowChunk_4) (forall_append (checkRows_sound orbitTable_ok rowChunk_5) (forall_append (checkRows_sound orbitTable_ok rowChunk_6) (forall_append (checkRows_sound orbitTable_ok rowChunk_7) (checkRows_sound orbitTable_ok rowChunk_8))))))))

end A249609OrbitCert

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 :=
  A249609OrbitCert.all_rows
