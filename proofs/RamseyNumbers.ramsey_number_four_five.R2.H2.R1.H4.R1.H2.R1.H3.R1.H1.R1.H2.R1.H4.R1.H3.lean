import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1

-- Credit: @ordinarybob

/-!
Linear resolution refutation certificate for `RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H4.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4.R1.H3`.
Each cube in `bin3` is decomposed via `R45Leaf.split_var` into compact sub-cubes,
each verified independently in the Lean kernel using an 8-ary `OTree` resolution checker.
-/

namespace R45Leaf

private def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)

private def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2

private lemma land_comm_local (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]

private lemma lor_comm_local (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]

private lemma testBit_eq_false_of_land_zero {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0

private lemma exists_pow_two_of_land_pred_zero :
    ∀ d : Nat, d ≠ 0 → d &&& (d - 1) = 0 → ∃ v : Nat, d = 2 ^ v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hland
    by_cases h1 : d = 1
    · exact ⟨0, h1⟩
    have hmod : d % 2 = 0 := by
      by_contra hodd
      let k := d / 2
      have hdk : d = 2 * k + 1 := by omega
      have hpred : d - 1 = 2 * k := by omega
      have heq : d &&& (d - 1) = 2 * k := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero =>
          rw [Nat.testBit_and, hpred]
          simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_and, hpred, hdk, Nat.testBit_succ, Nat.testBit_succ]
          have h1' : (2 * k + 1) / 2 = k := by omega
          have h2' : (2 * k) / 2 = k := by omega
          rw [h1', h2', Bool.and_self]
      rw [hland] at heq
      omega
    let k := d / 2
    have hdk : d = 2 * k := by omega
    have hknz : k ≠ 0 := by omega
    have hkland : k &&& (k - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hi : (d &&& (d - 1)).testBit (i + 1) = false := by rw [hland]; simp
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at hi
      have hd1 : d / 2 = k := by omega
      have hd2 : (d - 1) / 2 = k - 1 := by omega
      rw [hd1, hd2] at hi
      rw [Nat.testBit_and, Nat.zero_testBit]
      exact hi
    obtain ⟨v, hv⟩ := ih k (by omega) hknz hkland
    refine ⟨v + 1, ?_⟩
    rw [hdk, hv, pow_succ']

private lemma resDir_sound {a : Nat → Bool} {c1 c2 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2)
    (hd2 : c1.2 &&& c2.1 = 0) (hd1ne : c1.1 &&& c2.2 ≠ 0)
    (hpow : (c1.1 &&& c2.2) &&& ((c1.1 &&& c2.2) - 1) = 0) :
    validCl a ((c1.1 ||| c2.1) ^^^ (c1.1 &&& c2.2), (c1.2 ||| c2.2) ^^^ (c1.1 &&& c2.2)) := by
  set d1 := c1.1 &&& c2.2 with hd1def
  obtain ⟨v, hv⟩ := exists_pow_two_of_land_pred_zero d1 hd1ne hpow
  have hdv : ∀ w, d1.testBit w = decide (v = w) := by
    intro w; rw [hv, Nat.testBit_two_pow]
  have hp1v : c1.1.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.1
  have hn2v : c2.2.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.2
  have hn1v : c1.2.testBit v = false := testBit_eq_false_of_land_zero h1.1 hp1v
  have hp2v : c2.1.testBit v = false := by
    have h0 : (c2.1 &&& c2.2).testBit v = false := by rw [h2.1]; simp
    rw [Nat.testBit_and, hn2v, Bool.and_true] at h0; exact h0
  constructor
  · apply Nat.eq_of_testBit_eq
    intro w
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_or, Nat.testBit_or, hdv]
    by_cases hvw : v = w
    · subst hvw
      simp [hp1v, hn2v, hn1v, hp2v]
    · simp only [decide_eq_false hvw, Bool.xor_false]
      have h12 : (c1.1 &&& c1.2).testBit w = false := by rw [h1.1]; simp
      have h22 : (c2.1 &&& c2.2).testBit w = false := by rw [h2.1]; simp
      have h12' : (c1.1 &&& c2.2).testBit w = false := by rw [← hd1def, hdv]; simp [hvw]
      have h21' : (c1.2 &&& c2.1).testBit w = false := by rw [hd2]; simp
      rw [Nat.testBit_and] at h12 h22 h12' h21'
      revert h12 h22 h12' h21'
      cases c1.1.testBit w <;> cases c2.1.testBit w <;>
        cases c1.2.testBit w <;> cases c2.2.testBit w <;> simp
  · cases hav : a v
    · obtain ⟨w, hw⟩ := h1.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨_, ha⟩ | ⟨hn, _⟩
        · rw [hav] at ha; cases ha
        · rw [hn1v] at hn; cases hn
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
    · obtain ⟨w, hw⟩ := h2.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨hp, _⟩ | ⟨_, ha⟩
        · rw [hp2v] at hp; cases hp
        · rw [hav] at ha; cases ha
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp

private def resStep (p1 n1 p2 n2 : Nat) : Nat × Nat :=
  let d1 := Nat.land p1 n2
  let d2 := Nat.land n1 p2
  match Nat.beq d2 0 with
  | true =>
    match Nat.beq d1 0 with
    | false =>
      match Nat.beq (Nat.land d1 (Nat.sub d1 1)) 0 with
      | true => (Nat.xor (Nat.lor p1 p2) d1, Nat.xor (Nat.lor n1 n2) d1)
      | false => (p1, n1)
    | true => (p1, n1)
  | false =>
    match Nat.beq d1 0 with
    | true =>
      match Nat.beq (Nat.land d2 (Nat.sub d2 1)) 0 with
      | true => (Nat.xor (Nat.lor p1 p2) d2, Nat.xor (Nat.lor n1 n2) d2)
      | false => (p1, n1)
    | false => (p1, n1)

private theorem resStep_sound {a : Nat → Bool} {p1 n1 p2 n2 : Nat}
    (h1 : validCl a (p1, n1)) (h2 : validCl a (p2, n2)) :
    validCl a (resStep p1 n1 p2 n2) := by
  unfold resStep
  dsimp only
  cases he1 : Nat.beq (Nat.land n1 p2) 0 with
  | true =>
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | true => exact h1
    | false =>
      cases he3 : Nat.beq (Nat.land (Nat.land p1 n2) (Nat.sub (Nat.land p1 n2) 1)) 0 with
      | false => exact h1
      | true =>
        exact resDir_sound h1 h2 (Nat.eq_of_beq_eq_true he1)
          (Nat.ne_of_beq_eq_false he2) (Nat.eq_of_beq_eq_true he3)
  | false =>
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | false => exact h1
    | true =>
      cases he3 : Nat.beq (Nat.land (Nat.land n1 p2) (Nat.sub (Nat.land n1 p2) 1)) 0 with
      | false => exact h1
      | true =>
        have hcomm : p2 &&& n1 = n1 &&& p2 := land_comm_local _ _
        have hsym := resDir_sound h2 h1
          (by rw [land_comm_local]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [lor_comm_local p2 p1, lor_comm_local n2 n1, hcomm] at hsym
        exact hsym

private inductive OTree (α : Type) where
  | leaf (v : α)
  | node (c0 c1 c2 c3 c4 c5 c6 c7 : OTree α)

private def OTree.mkD {α : Type} (a : α) : Nat → OTree α
  | 0 => .leaf a
  | d + 1 => let s := OTree.mkD a d; .node s s s s s s s s

private def OTree.get {α : Type} : OTree α → Nat → α
  | .leaf v, _ => v
  | .node c0 c1 c2 c3 c4 c5 c6 c7, k =>
    let k' := Nat.div k 8
    match Nat.mod k 8 with
    | 0 => c0.get k'
    | 1 => c1.get k'
    | 2 => c2.get k'
    | 3 => c3.get k'
    | 4 => c4.get k'
    | 5 => c5.get k'
    | 6 => c6.get k'
    | _ => c7.get k'

private def OTree.set {α : Type} : OTree α → Nat → α → OTree α
  | .leaf _, _, x => .leaf x
  | .node c0 c1 c2 c3 c4 c5 c6 c7, k, x =>
    let k' := Nat.div k 8
    match Nat.mod k 8 with
    | 0 => .node (c0.set k' x) c1 c2 c3 c4 c5 c6 c7
    | 1 => .node c0 (c1.set k' x) c2 c3 c4 c5 c6 c7
    | 2 => .node c0 c1 (c2.set k' x) c3 c4 c5 c6 c7
    | 3 => .node c0 c1 c2 (c3.set k' x) c4 c5 c6 c7
    | 4 => .node c0 c1 c2 c3 (c4.set k' x) c5 c6 c7
    | 5 => .node c0 c1 c2 c3 c4 (c5.set k' x) c6 c7
    | 6 => .node c0 c1 c2 c3 c4 c5 (c6.set k' x) c7
    | _ => .node c0 c1 c2 c3 c4 c5 c6 (c7.set k' x)

private def OTree.All {α : Type} (P : α → Prop) : OTree α → Prop
  | .leaf v => P v
  | .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    c0.All P ∧ c1.All P ∧ c2.All P ∧ c3.All P ∧ c4.All P ∧ c5.All P ∧ c6.All P ∧ c7.All P

private lemma OTree.all_mkD {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ∀ d, (OTree.mkD a d).All P
  | 0 => ha
  | d + 1 =>
    let h := OTree.all_mkD ha d
    ⟨h, h, h, h, h, h, h, h⟩

private lemma OTree.get_all {α : Type} {P : α → Prop} :
    ∀ (t : OTree α), t.All P → ∀ k, P (t.get k)
  | .leaf v, hv, _ => hv
  | .node c0 c1 c2 c3 c4 c5 c6 c7, ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩, k => by
    unfold OTree.get
    dsimp only
    match Nat.mod k 8 with
    | 0 => exact c0.get_all h0 _
    | 1 => exact c1.get_all h1 _
    | 2 => exact c2.get_all h2 _
    | 3 => exact c3.get_all h3 _
    | 4 => exact c4.get_all h4 _
    | 5 => exact c5.get_all h5 _
    | 6 => exact c6.get_all h6 _
    | _ + 7 => exact c7.get_all h7 _

private lemma OTree.set_all {α : Type} {P : α → Prop} :
    ∀ (t : OTree α), t.All P → ∀ k x, P x → (t.set k x).All P
  | .leaf _, _, _, _, hx => hx
  | .node c0 c1 c2 c3 c4 c5 c6 c7, ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩, k, x, hx => by
    unfold OTree.set
    dsimp only
    match Nat.mod k 8 with
    | 0 => exact ⟨c0.set_all h0 _ _ hx, h1, h2, h3, h4, h5, h6, h7⟩
    | 1 => exact ⟨h0, c1.set_all h1 _ _ hx, h2, h3, h4, h5, h6, h7⟩
    | 2 => exact ⟨h0, h1, c2.set_all h2 _ _ hx, h3, h4, h5, h6, h7⟩
    | 3 => exact ⟨h0, h1, h2, c3.set_all h3 _ _ hx, h4, h5, h6, h7⟩
    | 4 => exact ⟨h0, h1, h2, h3, c4.set_all h4 _ _ hx, h5, h6, h7⟩
    | 5 => exact ⟨h0, h1, h2, h3, h4, c5.set_all h5 _ _ hx, h6, h7⟩
    | 6 => exact ⟨h0, h1, h2, h3, h4, h5, c6.set_all h6 _ _ hx, h7⟩
    | _ + 7 => exact ⟨h0, h1, h2, h3, h4, h5, h6, c7.set_all h7 _ _ hx⟩

private def filterMaskAux {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.mod m 2) 0 with
    | true => filterMaskAux (Nat.div m 2) cs acc
    | false => filterMaskAux (Nat.div m 2) cs (c :: acc)

private def filterMask {α : Type} (m : Nat) (cs : List α) : List α :=
  filterMaskAux m cs []

private lemma mem_filterMaskAux {α : Type} :
    ∀ (cs acc : List α) (m : Nat) (x : α),
      x ∈ filterMaskAux m cs acc → x ∈ cs ∨ x ∈ acc
  | [], acc, _, x, hx => by
    simp [filterMaskAux] at hx
    exact Or.inr hx
  | c :: cs, acc, m, x, hx => by
    unfold filterMaskAux at hx
    cases h : Nat.beq (Nat.mod m 2) 0
    · rw [h] at hx
      rcases mem_filterMaskAux cs (c :: acc) _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3
    · rw [h] at hx
      rcases mem_filterMaskAux cs acc _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2

private lemma mem_filterMask {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ filterMask m cs) : x ∈ cs := by
  rcases mem_filterMaskAux cs [] m x hx with h | h
  · exact h
  · cases h

private def loadTreeAux {α : Type} : OTree α → Nat → List α → OTree α
  | t, _, [] => t
  | t, idx, c :: cs => loadTreeAux (t.set idx c) (idx + 1) cs

private lemma loadTreeAux_all {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : OTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (loadTreeAux t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    loadTreeAux_all cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))

private def loadTree (depth : Nat) (cs : List (Nat × Nat)) : Option (OTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (loadTreeAux (OTree.mkD c0 depth) 0 cs)

private lemma loadTree_all {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : OTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : loadTree depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [loadTree] at hload
  | cons c0 rest =>
    simp only [loadTree, Option.some.injEq] at hload
    subst hload
    exact loadTreeAux_all (c0 :: rest) (OTree.mkD c0 depth) 0
      (OTree.all_mkD (hcs c0 List.mem_cons_self) depth) hcs

private def runChain (radix perChunkM1 : Nat) (t : OTree (Nat × Nat))
    (cur rem : Nat) (chunks : List Nat) (p n : Nat) : Nat → ((Nat × Nat) × Nat × Nat × List Nat)
  | 0 => ((p, n), cur, rem, chunks)
  | f + 1 =>
    match rem with
    | 0 =>
      match chunks with
      | [] => ((p, n), 0, 0, [])
      | w :: ws =>
        match Nat.mod w radix with
        | 0 => ((p, n), Nat.div w radix, perChunkM1, ws)
        | sl + 1 =>
          let q := t.get sl
          let r := resStep p n q.1 q.2
          runChain radix perChunkM1 t (Nat.div w radix) perChunkM1 ws r.1 r.2 f
    | r' + 1 =>
      match Nat.mod cur radix with
      | 0 => ((p, n), Nat.div cur radix, r', chunks)
      | sl + 1 =>
        let q := t.get sl
        let r := resStep p n q.1 q.2
        runChain radix perChunkM1 t (Nat.div cur radix) r' chunks r.1 r.2 f

private lemma runChain_sound {a : Nat → Bool} {radix perChunkM1 : Nat}
    {t : OTree (Nat × Nat)} (ht : t.All (validCl a)) :
    ∀ fuel cur rem chunks p n, validCl a (p, n) →
      validCl a (runChain radix perChunkM1 t cur rem chunks p n fuel).1
  | 0, _, _, _, _, _, hacc => hacc
  | f + 1, cur, rem, chunks, p, n, hacc => by
    unfold runChain
    cases rem with
    | zero =>
      cases chunks with
      | nil => exact hacc
      | cons w ws =>
        dsimp only
        cases htok : Nat.mod w radix with
        | zero => exact hacc
        | succ sl =>
          exact runChain_sound ht f _ _ _ _ _ (resStep_sound hacc (t.get_all ht sl))
    | succ r' =>
      dsimp only
      cases htok : Nat.mod cur radix with
      | zero => exact hacc
      | succ sl =>
        exact runChain_sound ht f _ _ _ _ _ (resStep_sound hacc (t.get_all ht sl))

private def runSteps (radix perChunkM1 : Nat) (t : OTree (Nat × Nat))
    (cur rem : Nat) (chunks : List Nat) (steps chainFuel : Nat) : Bool :=
  match steps with
  | 0 => false
  | s + 1 =>
    let (dstTok, cur1, rem1, ch1) :=
      match rem with
      | 0 => match chunks with | [] => (0, 0, 0, []) | w :: ws => (Nat.mod w radix, Nat.div w radix, perChunkM1, ws)
      | r' + 1 => (Nat.mod cur radix, Nat.div cur radix, r', chunks)
    match dstTok with
    | 0 => false
    | dst + 1 =>
      let (firstTok, cur2, rem2, ch2) :=
        match rem1 with
        | 0 => match ch1 with | [] => (0, 0, 0, []) | w :: ws => (Nat.mod w radix, Nat.div w radix, perChunkM1, ws)
        | r' + 1 => (Nat.mod cur1 radix, Nat.div cur1 radix, r', ch1)
      match firstTok with
      | 0 => false
      | h0 + 1 =>
        let q0 := t.get h0
        let res := runChain radix perChunkM1 t cur2 rem2 ch2 q0.1 q0.2 chainFuel
        let (p, n) := res.1
        match Nat.beq p 0, Nat.beq n 0 with
        | true, true => true
        | _, _ =>
          let (cur3, rem3, ch3) := res.2
          runSteps radix perChunkM1 (t.set dst (p, n)) cur3 rem3 ch3 s chainFuel

private theorem runSteps_sound {a : Nat → Bool} {radix perChunkM1 : Nat} :
    ∀ steps t cur rem chunks cf, t.All (validCl a) →
      runSteps radix perChunkM1 t cur rem chunks steps cf = true → False
  | 0, _, _, _, _, _, _, h => by simp [runSteps] at h
  | s + 1, t, cur, rem, chunks, cf, ht, h => by
    unfold runSteps at h
    dsimp only at h
    generalize hst1 : (match rem with
      | 0 => match chunks with | [] => (0, 0, 0, []) | w :: ws => (Nat.mod w radix, Nat.div w radix, perChunkM1, ws)
      | r' + 1 => (Nat.mod cur radix, Nat.div cur radix, r', chunks)) = p1 at h
    rcases p1 with ⟨dstTok, cur1, rem1, ch1⟩
    cases dstTok with
    | zero => cases h
    | succ dst =>
      dsimp only at h
      generalize hst2 : (match rem1 with
        | 0 => match ch1 with | [] => (0, 0, 0, []) | w :: ws => (Nat.mod w radix, Nat.div w radix, perChunkM1, ws)
        | r' + 1 => (Nat.mod cur1 radix, Nat.div cur1 radix, r', ch1)) = p2 at h
      rcases p2 with ⟨firstTok, cur2, rem2, ch2⟩
      cases firstTok with
      | zero => cases h
      | succ h0 =>
        dsimp only at h
        have hcl : validCl a (runChain radix perChunkM1 t cur2 rem2 ch2 (t.get h0).1 (t.get h0).2 cf).1 :=
          runChain_sound ht cf cur2 rem2 ch2 (t.get h0).1 (t.get h0).2 (t.get_all ht h0)
        generalize hres : runChain radix perChunkM1 t cur2 rem2 ch2 (t.get h0).1 (t.get h0).2 cf = res at h hcl
        rcases res with ⟨⟨p, n⟩, cur3, rem3, ch3⟩
        dsimp only at h hcl
        cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
        · rw [hb1, hb2] at h; exact runSteps_sound s _ cur3 rem3 ch3 cf (t.set_all ht dst (p, n) hcl) h
        · rw [hb1, hb2] at h; exact runSteps_sound s _ cur3 rem3 ch3 cf (t.set_all ht dst (p, n) hcl) h
        · rw [hb1, hb2] at h; exact runSteps_sound s _ cur3 rem3 ch3 cf (t.set_all ht dst (p, n) hcl) h
        · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
          have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
          obtain ⟨v, hv⟩ := hcl.2
          rw [hc1, hc2] at hv
          simp at hv

private def checkRef (depth _tokBits tokMask perChunkM1 steps chainFuel fMask : Nat)
    (F : List (Nat × Nat)) (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask fMask F) with
  | none => false
  | some t => runSteps (Nat.add tokMask 1) perChunkM1 t 0 0 chunks steps chainFuel

private theorem checkRef_sound {depth _tokBits tokMask perChunkM1 steps chainFuel fMask : Nat}
    {F : List (Nat × Nat)} {chunks : List Nat}
    (h : checkRef depth _tokBits tokMask perChunkM1 steps chainFuel fMask F chunks = true)
    (a : Nat → Bool) (hF : ∀ cl ∈ F, validCl a cl) : False := by
  unfold checkRef at h
  cases hload : loadTree depth (filterMask fMask F) with
  | none => rw [hload] at h; cases h
  | some t =>
    rw [hload] at h
    exact runSteps_sound steps t 0 0 chunks chainFuel
      (loadTree_all (fun cl hcl => hF cl (mem_filterMask hcl)) hload) h

private lemma testBit_bit_local (v : Nat) : (Nat.shiftLeft 1 v).testBit v = true := by
  change (1 <<< v).testBit v = true
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  simp

private lemma validCl_pos_unit (a : Nat → Bool) (v : Nat) (hv : a v = true) :
    validCl a (Nat.shiftLeft 1 v, 0) :=
  ⟨Nat.and_zero _, v, Or.inl ⟨testBit_bit_local v, hv⟩⟩

private lemma validCl_neg_unit (a : Nat → Bool) (v : Nat) (hv : a v = false) :
    validCl a (0, Nat.shiftLeft 1 v) :=
  ⟨Nat.zero_and _, v, Or.inr ⟨testBit_bit_local v, hv⟩⟩

private lemma split_var {F : List (Nat × Nat)} {a : Nat → Bool} (v : Nat)
    (hT : (∀ cl ∈ (Nat.shiftLeft 1 v, 0) :: F, validCl a cl) → False)
    (hF : (∀ cl ∈ (0, Nat.shiftLeft 1 v) :: F, validCl a cl) → False)
    (h : ∀ cl ∈ F, validCl a cl) : False := by
  cases hav : a v with
  | true =>
    exact hT (fun cl hcl => by
      rcases List.mem_cons.mp hcl with rfl | hmem
      · exact validCl_pos_unit a v hav
      · exact h cl hmem)
  | false =>
    exact hF (fun cl hcl => by
      rcases List.mem_cons.mp hcl with rfl | hmem
      · exact validCl_neg_unit a v hav
      · exact h cl hmem)

private theorem refute_via_eq {F1 F2 : List (Nat × Nat)} {a : Nat → Bool}
    (heq : F1 = F2) (href : (∀ cl ∈ F2, validCl a cl) → False)
    (h1 : ∀ cl ∈ F1, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) : False :=
  href (heq ▸ h1)

private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v

private def wAdjB7 (w i j : Nat) : Bool :=
  if i == j then false else let a := min i j; let b := max i j; w.testBit (b * (b - 1) / 2 + a)

private def xEdges (w : Nat) : List (Nat × Nat) :=
  (List.range 7).flatMap fun a => (List.range 7).filterMap fun b =>
    if a < b && wAdjB7 w a b then some (a, b) else none

private def xNonEdges (w : Nat) : List (Nat × Nat) :=
  (List.range 7).flatMap fun a => (List.range 7).filterMap fun b =>
    if a < b && !wAdjB7 w a b then some (a, b) else none

private def xInd3 (w : Nat) : List (Nat × Nat × Nat) :=
  (List.range 7).flatMap fun a => (List.range 7).flatMap fun b =>
    if a < b && !wAdjB7 w a b then (List.range 7).filterMap fun c =>
      if b < c && !wAdjB7 w a c && !wAdjB7 w b c then some (a, b, c) else none
    else []

private def yEdges : List (Nat × Nat) :=
  [(0,1),(0,4),(1,7),(2,3),(2,5),(3,6),(4,5),(4,6),(5,7),(6,7)]
private def yNonEdges : List (Nat × Nat) :=
  [(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(2,4),(2,6),(2,7),(3,4),(3,5),(3,7),(4,7),(5,6)]
private def yInd3 : List (Nat × Nat × Nat) :=
  [(0,2,6),(0,2,7),(0,3,5),(0,3,7),(0,5,6),(1,2,4),(1,2,6),(1,3,4),(1,3,5),(1,5,6),(2,4,7),(3,4,7)]
private def rPairs : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
private def rTris : List (Nat × Nat × Nat) := [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]
private def pPairs : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
private def pTris : List (Nat × Nat × Nat) := [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]

private def bMask : Nat → Nat
  | 0 => 22
  | 1 => 42
  | 2 => 137
  | _ => 69

private def aMask (a0 a1 a2 a3 : Nat) : Nat → Nat
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | _ => a3

private def vXY (x y : Nat) : Nat := x * 8 + y
private def vXR (x r : Nat) : Nat := 56 + x * 4 + r
private def vYR (y r : Nat) : Nat := 84 + y * 4 + r
private def vRR (r1 r2 : Nat) : Nat := 116 + r2 * (r2 - 1) / 2 + r1
private def vRP (r k : Nat) : Nat := 122 + r * 4 + k

private def mkMask : List Nat → Nat
  | [] => 0
  | v :: vs => bit v ||| mkMask vs

private def mkPos (vs : List Nat) : Nat × Nat := (mkMask vs, 0)
private def mkNeg (vs : List Nat) : Nat × Nat := (0, mkMask vs)

private def lexGeR (r base : Nat) : List (Nat × Nat) :=
  let us := (List.range 7).map (fun x => vXR x r) ++ (List.range 8).map (fun y => vYR y r) ++ (List.range 4).map (fun k => vRP r k)
  let vs := (List.range 7).map (fun x => vXR x (r + 1)) ++ (List.range 8).map (fun y => vYR y (r + 1)) ++ (List.range 4).map (fun k => vRP (r + 1) k)
  (List.range 19).flatMap fun i =>
    let u := us[i]!
    let v := vs[i]!
    let eq := base + i
    if i == 0 then
      [(bit u, bit v), (bit eq, bit u ||| bit v), (bit u ||| bit v ||| bit eq, 0)]
    else
      let eqp := base + (i - 1)
      let c1 := [(bit u, bit eqp ||| bit v)]
      if i + 1 < 19 then
        c1 ++ [(bit eq, bit eqp ||| bit u ||| bit v), (bit u ||| bit v ||| bit eq, bit eqp)]
      else c1

private def clausesOf (w a0 a1 a2 a3 : Nat) : List (Nat × Nat) :=
  let xe := xEdges w
  let xne := xNonEdges w
  let xi3 := xInd3 w
  let xIn := fun x k => (aMask a0 a1 a2 a3 k).testBit x
  let yIn := fun y k => (bMask k).testBit y
  let c1 := (List.range 4).map fun r => mkPos [vRP r 0, vRP r 1, vRP r 2, vRP r 3]
  let k4_1 := xe.flatMap fun (x1, x2) => yEdges.map fun (y1, y2) =>
    mkNeg [vXY x1 y1, vXY x1 y2, vXY x2 y1, vXY x2 y2]
  let k4_2 := xe.flatMap fun (x1, x2) => (List.range 8).flatMap fun y => (List.range 4).map fun r =>
    mkNeg [vXY x1 y, vXY x2 y, vXR x1 r, vXR x2 r, vYR y r]
  let k4_3 := (List.range 7).flatMap fun x => yEdges.flatMap fun (y1, y2) => (List.range 4).map fun r =>
    mkNeg [vXY x y1, vXY x y2, vXR x r, vYR y1 r, vYR y2 r]
  let k4_4 := xe.flatMap fun (x1, x2) => rPairs.map fun (r1, r2) =>
    mkNeg [vXR x1 r1, vXR x1 r2, vXR x2 r1, vXR x2 r2, vRR r1 r2]
  let k4_5 := yEdges.flatMap fun (y1, y2) => rPairs.map fun (r1, r2) =>
    mkNeg [vYR y1 r1, vYR y1 r2, vYR y2 r1, vYR y2 r2, vRR r1 r2]
  let k4_6 := (List.range 7).flatMap fun x => (List.range 8).flatMap fun y => rPairs.map fun (r1, r2) =>
    mkNeg [vXY x y, vXR x r1, vXR x r2, vYR y r1, vYR y r2, vRR r1 r2]
  let k4_7 := (List.range 7).flatMap fun x => rTris.map fun (r1, r2, r3) =>
    mkNeg [vXR x r1, vXR x r2, vXR x r3, vRR r1 r2, vRR r1 r3, vRR r2 r3]
  let k4_8 := (List.range 8).flatMap fun y => rTris.map fun (r1, r2, r3) =>
    mkNeg [vYR y r1, vYR y r2, vYR y r3, vRR r1 r2, vRR r1 r3, vRR r2 r3]
  let k4_9 := [mkNeg (rPairs.map fun (r1, r2) => vRR r1 r2)]
  let cx_1 := yInd3.flatMap fun (y1, y2, y3) => (List.range 4).map fun r =>
    mkPos [vYR y1 r, vYR y2 r, vYR y3 r]
  let cx_2 := yNonEdges.flatMap fun (y1, y2) => rPairs.map fun (r1, r2) =>
    mkPos [vYR y1 r1, vYR y1 r2, vYR y2 r1, vYR y2 r2, vRR r1 r2]
  let cx_3 := (List.range 8).flatMap fun y => rTris.map fun (r1, r2, r3) =>
    mkPos [vYR y r1, vYR y r2, vYR y r3, vRR r1 r2, vRR r1 r3, vRR r2 r3]
  let cx_4 := [mkPos (rPairs.map fun (r1, r2) => vRR r1 r2)]
  let cy_1 := xi3.flatMap fun (x1, x2, x3) => (List.range 4).map fun r =>
    mkPos [vXR x1 r, vXR x2 r, vXR x3 r]
  let cy_2 := xne.flatMap fun (x1, x2) => rPairs.map fun (r1, r2) =>
    mkPos [vXR x1 r1, vXR x1 r2, vXR x2 r1, vXR x2 r2, vRR r1 r2]
  let cy_3 := (List.range 7).flatMap fun x => rTris.map fun (r1, r2, r3) =>
    mkPos [vXR x r1, vXR x r2, vXR x r3, vRR r1 r2, vRR r1 r3, vRR r2 r3]
  let hn := (List.range 4).flatMap fun k =>
    let xsk := (List.range 7).filter (fun x => xIn x k)
    let ysk := (List.range 8).filter (fun y => yIn y k)
    (xsk.flatMap fun x => ysk.flatMap fun y => (List.range 4).map fun r =>
      mkNeg [vXY x y, vXR x r, vYR y r, vRP r k]) ++
    (xsk.flatMap fun x => rPairs.map fun (r1, r2) =>
      mkNeg [vXR x r1, vXR x r2, vRR r1 r2, vRP r1 k, vRP r2 k]) ++
    (ysk.flatMap fun y => rPairs.map fun (r1, r2) =>
      mkNeg [vYR y r1, vYR y r2, vRR r1 r2, vRP r1 k, vRP r2 k]) ++
    (rTris.map fun (r1, r2, r3) =>
      mkNeg [vRR r1 r2, vRR r1 r3, vRR r2 r3, vRP r1 k, vRP r2 k, vRP r3 k])
  let hc2 := pTris.flatMap fun (k1, k2, k3) =>
    ((List.range 7).flatMap fun x =>
      if xIn x k1 || xIn x k2 || xIn x k3 then []
      else
        ((List.range 8).filterMap fun y =>
          if yIn y k1 || yIn y k2 || yIn y k3 then none else some (mkPos [vXY x y])) ++
        ((List.range 4).map fun r => mkPos [vXR x r, vRP r k1, vRP r k2, vRP r k3])) ++
    ((List.range 8).flatMap fun y =>
      if yIn y k1 || yIn y k2 || yIn y k3 then []
      else (List.range 4).map fun r => mkPos [vYR y r, vRP r k1, vRP r k2, vRP r k3]) ++
    (rPairs.map fun (r1, r2) =>
      mkPos [vRR r1 r2, vRP r1 k1, vRP r1 k2, vRP r1 k3, vRP r2 k1, vRP r2 k2, vRP r2 k3])
  let hc3 := pPairs.flatMap fun (k1, k2) =>
    (xne.flatMap fun (x1, x2) =>
      if xIn x1 k1 || xIn x1 k2 || xIn x2 k1 || xIn x2 k2 then []
      else
        ((List.range 8).filterMap fun y =>
          if yIn y k1 || yIn y k2 then none else some (mkPos [vXY x1 y, vXY x2 y])) ++
        ((List.range 4).map fun r => mkPos [vXR x1 r, vXR x2 r, vRP r k1, vRP r k2])) ++
    (yNonEdges.flatMap fun (y1, y2) =>
      if yIn y1 k1 || yIn y1 k2 || yIn y2 k1 || yIn y2 k2 then []
      else
        ((List.range 7).filterMap fun x =>
          if xIn x k1 || xIn x k2 then none else some (mkPos [vXY x y1, vXY x y2])) ++
        ((List.range 4).map fun r => mkPos [vYR y1 r, vYR y2 r, vRP r k1, vRP r k2])) ++
    ((List.range 7).flatMap fun x =>
      if xIn x k1 || xIn x k2 then []
      else (List.range 8).flatMap fun y =>
        if yIn y k1 || yIn y k2 then []
        else (List.range 4).map fun r => mkPos [vXY x y, vXR x r, vYR y r, vRP r k1, vRP r k2]) ++
    ((List.range 7).flatMap fun x =>
      if xIn x k1 || xIn x k2 then []
      else rPairs.map fun (r1, r2) =>
        mkPos [vXR x r1, vXR x r2, vRR r1 r2, vRP r1 k1, vRP r1 k2, vRP r2 k1, vRP r2 k2]) ++
    ((List.range 8).flatMap fun y =>
      if yIn y k1 || yIn y k2 then []
      else rPairs.map fun (r1, r2) =>
        mkPos [vYR y r1, vYR y r2, vRR r1 r2, vRP r1 k1, vRP r1 k2, vRP r2 k1, vRP r2 k2]) ++
    (rTris.map fun (r1, r2, r3) =>
      mkPos [vRR r1 r2, vRR r1 r3, vRR r2 r3, vRP r1 k1, vRP r1 k2, vRP r2 k1, vRP r2 k2, vRP r3 k1, vRP r3 k2])
  let hc4 := (List.range 4).flatMap fun k =>
    let xsOut := (List.range 7).filter (fun x => !xIn x k)
    let ysOut := (List.range 8).filter (fun y => !yIn y k)
    (xi3.flatMap fun (x1, x2, x3) =>
      if xIn x1 k || xIn x2 k || xIn x3 k then []
      else ysOut.map fun y => mkPos [vXY x1 y, vXY x2 y, vXY x3 y]) ++
    (xne.flatMap fun (x1, x2) =>
      if xIn x1 k || xIn x2 k then []
      else yNonEdges.flatMap fun (y1, y2) =>
        if yIn y1 k || yIn y2 k then []
        else [mkPos [vXY x1 y1, vXY x1 y2, vXY x2 y1, vXY x2 y2]]) ++
    (xsOut.flatMap fun x => yInd3.filterMap fun (y1, y2, y3) =>
      if yIn y1 k || yIn y2 k || yIn y3 k then none
      else some (mkPos [vXY x y1, vXY x y2, vXY x y3])) ++
    (xne.flatMap fun (x1, x2) =>
      if xIn x1 k || xIn x2 k then []
      else ysOut.flatMap fun y => (List.range 4).map fun r =>
        mkPos [vXY x1 y, vXY x2 y, vXR x1 r, vXR x2 r, vYR y r, vRP r k]) ++
    (xsOut.flatMap fun x => yNonEdges.flatMap fun (y1, y2) =>
      if yIn y1 k || yIn y2 k then []
      else (List.range 4).map fun r =>
        mkPos [vXY x y1, vXY x y2, vXR x r, vYR y1 r, vYR y2 r, vRP r k]) ++
    (xsOut.flatMap fun x => ysOut.flatMap fun y => rPairs.map fun (r1, r2) =>
      mkPos [vXY x y, vXR x r1, vXR x r2, vYR y r1, vYR y r2, vRR r1 r2, vRP r1 k, vRP r2 k])
  let lex := lexGeR 0 138 ++ lexGeR 1 156 ++ lexGeR 2 174
  c1 ++ k4_1 ++ k4_2 ++ k4_3 ++ k4_4 ++ k4_5 ++ k4_6 ++ k4_7 ++ k4_8 ++ k4_9 ++
  cx_1 ++ cx_2 ++ cx_3 ++ cx_4 ++ cy_1 ++ cy_2 ++ cy_3 ++ hn ++ hc2 ++ hc3 ++ hc4 ++ lex

private def unitCl (u : Nat × Bool) : Nat × Nat :=
  if u.2 then (bit u.1, 0) else (0, bit u.1)

private def clausesOfCube (c : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool)) : List (Nat × Nat) :=
  clausesOf c.1.1 c.1.2.1 c.1.2.2.1 c.1.2.2.2.1 c.1.2.2.2.2 ++ c.2.map unitCl

private def cube_0 : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool) := ((944196, 11, 37, 66, 28), [(126, true)])
private def F_0 : List (Nat × Nat) := clausesOfCube cube_0

private def ch_0_0 : List Nat := [
0x3ce6a81a85a8de2d2800112e1bb8733060010f1ed28003f5267c8bca3844b86ee1ccc180043c7b49,
0x7a0ec0aeaf678f3c7c430c6d4d2400d2a8e0505c2f27650d26041d2318c1bf93c922c612dee3b19e,
0x899b8080258d4ca10a2855e77699af6df31cc349d29e9499e3a168f8185c50dd2318c14f248b19ee,
0x1727650c10748ecbf99e3cd41c7dc810e5eb52110c63eaede8aec006ee3d902c30f43e120e18c231,
0xb618a0018a6610d4340050d40808c9999e879655bf9c7d2c008c6c50b74a002c6b26ca0ec2009414,
0x641bb6d95b8a8008f6c3021a9b555b696210017c60c8619e3d94048218008862c8aa10660000d436,
0x6a1a4b55a669d64d3000824d19569c00258a7211960008a27210a410183a012cd8b000ca1bdca72b,
0x9534f00264b5408d380010c418a0410028ea3c23b581f02f03d3400b0da84d22169a21003286a5bd,
0xcc7510001b6cf0756dad62c000e804b3579001795ef4362d125f1120012a4b9f33e182d400006c1d,
0x80f56000120328fd5400ce90fd50009530605f53003434497a4480099a48809d250f520032e65b30,
0xd60009124a6de4a003578d81a0f28f9e5e42792a89dded5c00d41e4a3e9007b57001f5442635fede,
0xac07b118c0017fce98c601105fc004a9323c63622840076860b82ab63590012a4b9de7ce1e89e0b,
0x63e866d82e25ed85214c0d901a3b5c0022598dd5d6c000fc8ca1b5a001c46d1765d800b1ac20ee41,
0x7a3600003d0ee41d7c005f58dd535e0008582149d74001ab594c92a5f46d3c6348db547c01d1018d,
0x9043201ec4d8c006d01c8c6370a0107fe76d8800ca1a9989a671f60802c6b275f8c025d840099a55,
0x3f526da0000781a8db67001f34ba297c23476b660035ecf7650014d6d237a060fd90001f2301163c,
0x8822e12a289ea0fda80090244a1c3489830da400cdb38ceb3bd53656ee3d90048899b87b53963cbc,
0x6966872b6d00244a28d3db0007a81d8db6bdac00ca329ca4002e14d525da8820b82244dac00515d6,
0x6a6fedc0002448f5248f0021e8b84a8a22b83f6f0021185241a3143929ca71ecc02808c176e00328,
0x5318f7cb720012e49d15454008f240912c20b60b0d231b663a0ee3008e8e175444e4c2dc400cd1c9,
0x63f77001c46d1b15977600235c11011ca8eb5812dd4001ec274c6767fb740024bbb1d3dcc00799f5,
0xde98163f666c68f1746c8c77b001087b226de800953067a9e74bb790001b06665bd9d5de0007d5f2,
0x4417d98f71212c6b7601dc400422263f5565406e98e03856318c83e8f5d36ee3fdf0007d5e9499e3,
0xbd03e8f6416ec2c0b4058c373dc400dc58fdf139511063ce3a98ef48043e8f6c26ef5dd7b5d00354,
0x4e75d6c35d0011060663dcd3980e1b466328e9411ef730021a45a3a50506dcc0063f7c511063cefc,
0xdce3c902c26ee0130a3098cdd7763fdf0006e5b8d7b73003668a5de76a364c81dd4e65dcd8fdf371,
0x9377d0037c4e508898fd558bc2ea8ebf2da6ee3db0c42384078c27774c449377c0035eb69b9b6800,
0xdc77100139422263f5562f0baa3afcdf5bbd79b98f2470163074f7d0023db0c42384078c27774c44,
0xb4c0b0b6d905c159d37e0013257d068d77cdf773902446ec3489b5e3f5bc82d5695cba76a36d4e65,
0x6e4888f2dcb9405dfc0041b7d8d77d0037390244da5bb0d226d78fd6f15695c8082d532f28e1d2d6,
0x6ee3d1ba36b0c0810a28b343c3c277504498d77cb7400df66a80e15dfdbb82a3db0ec50237d0035e,
0x2dab19bb8f44811e268c04208e77a383c8c45ddc40063c77dc5de3bb7e4e508898fd55b7db6add,
0x507800013257cf18c5dd3ccca176d3df63d6ef5e91db9dfc00120478c28e08f7d0007741b7d57f7c,
0x8d2353af7c6077fe03826ee3d900478c1b91f17ddf000d7a476e782001419a8f08c603e0400775d9,
0xdc4479343a9df7f0037c60980639f08d235cef80bef656ee3d120e111e269344201277df000b75f0,
0xda1b95f6da003794b9ae79f7cb69bb8f4483862610b7fb75f08d2353af71b68006098e7c2348d780,
0x6c6da6b779c19e4a3f69d9e316e45d05010d7a459d9bb6da3d7384889acf082da00139b69e4a3f69,
0x7b4fd63f7f001bb6da3db3c48898777b58fdf000d9cbc8c5235985e5f5bc8f448899ed3f58fdc400,
0x98e038c6321023603c3cc127711f84001dde0929e0c001b8648db8200123915cedf35e6f23d12226,
0x22c598f824a5061a704dc40080e0ab16c50035e6f23d120e189a3f7b4428a1ce63c773f4ffb5b83,
0x22c598e6a4186921efcc10071042fb537f001adc1b71a3f7fe11bbdf23d122267b58f1dcfd1cac3,
0x63c773f6c3e0e6380e318c83e102360603cb4e7703c4901efcb68006ee3d122267b44263e851dec3,
0xd9c6d0fa65c193a18771002da49d495a1e4dc5584e5ae2f306a3f7fd79bc8f448386268fded10a28,
0x74f84001e4a3f69da3736e1805f5496f23d122267b58f1dcfd29ac38fc08dc63117531b79dde0c00,
0x6f33b602dd7c2348d5da3ac3395e1382d62e12b3126300977e607813ccc2b4eb30004738630b963f,
0xd7a766f23d122267b42063ec33f4a6021318fede776b300383de52e49dae79f738f240911bbd7b3d,
0x6c28fda7678c5b805010d7b3da033bb6800712da6c2b36b779c19e479e8fda54dd9e316e05d05010,
0xd7b3d81f3ba1580b768882f7e8f44810a26e0400244859976f779d650b7e003678c41404280b7400,
0x7b442a16075f7547ff7c63dce1dcfd916c3498082f080b168f9da63038581ba364a4183ced391400,
0xa3e639a86e8d8f39946156062b4c565f6078de2076958001adde706791e753637b6b816ee3d12226,
0x78519dbde1001bb8f448899ed10982a15584418198c77b16c3021580018fdfc773f6c3498082f2c5,
0x228a16078de2076a361b8408c66380ec300110606634222680e158c9ed3f63f499d32012974280,
0x498bc202c310a3d0c28822a3180e639a86e8d9dd8fce49ea0f8de207688a0002d22a658bb6a7788a,
0x74280560004e558d7b3dced807848a7b6261223d244349114d525f08d20876a202280063d08898fd,
0xeed3b182c016c4784002f05d8c46cd9c1e1b63660663c187742226856017b4fd8fed6dbd2d035da,
0x84a3d8fdd38c03b0f6d3270009068b1222610a8b000ed774f38fed3272303089c002128063f74e30,
0x384060f24d5e48a001e4229b0a3f69da1b8601585128b2707731e30604dd7763f2280027263805e1,
0x15ad620800ace452292e49de7d7582601f08d235cef54bef65639bb8f640e004811e266e0424e677,
0x899ec10a286058fa15ed20b794bb66a09ad79df08d580d4c400fe658c6304e4f31747c0955fa3c55,
0xa3c5d1b231208001223d6ec349135ecf6086e73b8de20601da7c2345600079de65b89c001bb8f448,
0x4b5ef9140049d56dcde3da568001bb6e24056000499684e5e3de98163d58899edded80cef65209b1,
0x278007b58f418fd8d52d7be4d001ae5a1e4a3f69dcd494e9bc8f46d8c4488985d7b54463d063f635,
0x5343e8f77e2780093626a344a1223d23d8f1dd061d235b59ef1180d5ba729e8248c49e07a36dbdda,
0xda75307884b6482001e4a3f69279445045d8c6321b01e1b636605087be268d5ed09f6f779dadaa65,
0x6b5ae5748a001b3942547a88a7d5e9273066b4826c158d7b3dced809149e4b92755a2978dda8da8f,
0xdde54da43489a8a605f08d2356d1e30d6fb22b07c0c69104314c529b52c73c231124213122c27800,
0x8d707c0c6a5405b8c047124a78f6b2a183374031b427562a2607c9e0012e49d6879f73902447a5f2,
0x174c4a38458c02509f4d9d96e001021ee32a385d5a000279f37aa5460b7763f72a41b4531e3229ef,
0x3e30789e1e85a459345d5ba41108478c2780974d934008c6321b42509f4d9d24d0001505a6591400,
0x776c6b62010c4cfc6703199ad5747e0024d128481f8aa8c632ac83c09dd09c87e002265a1501a9de,
0x34c004c5534087b8cb6ca397d178d30035ecf73b1f93154c7b8c2c411c4929f5a90405a1ab20ecd3,
0x8d23534e3d900478c1b81ef5e1f9502207e000331f9b88f2440d22634d688296e8c5503c02d3e319,
0xa45e93488b95131a0869917071f800d99da8d37763def530d3001f37aa5460b7763f72a414c78def,
0x83e80881da278007b49189a3d120910009e1f92e8a5e734d8063b3bd95b890244da434899e30c156,
0x8cab20f0277427234c004c5447b1ada3706c1f031d0458c0111cad634c001ee308c8a7052b29e9d0,
0x5b9311ee3011c498a09e34c008c6321b4278b9de76b6a9977e8f43e5a000128488a09e34c5d2aa31,
0x5c4471263d8a0149e8859949e8da0f074178df0779c9e001e95309c5c49163def8d23534e267b168,
0x21665935e18482093dd38ca75048101db064f5ad2780099f5b934008823a7796e001091ee308c94c,
0x9e05d8c46d8ba837788500131510706b5ceb5ad7050129db06042780009e8d56e81e08a154910a3d,
0x5cc9e003671b7075cc6aacc00174bc8c57107a365a1680016e81e08a154910a3d216659360184a4f,
0x144bb1ad0ce35ace3111824052725a000899ed278855a131510706b6b38c4149d810c1f061ab6b,
0x279ed63c9e0004a1223d0d2c392d68775d38ca63099e15a000174bc8c5710786d8d891dfb6f76ac3,
0x2e94c74101a028d7c0d334c000cc478f568002fc8e8ba81d4ca15d010a3d9d5e1080d3000d35a226,
0x8f48f23c008d485245f0534850016e865314a504898852140074e308c83b052c6016c4221688d6fc,
0x34c8523d6e51278899ceb5ed6098850005d2f1208c6325336f07a3609dd076a805b8007b626a3448,
0x279e851e556de11cc99ccccd30022493a428449e00334cdb38d7b65ced80279f54418198e0184a3f,
0x6966872e4e0020184ac68fc3b8c1d389000511ad69664d39a834f6d5c85c2ee3152f6771efd5b800,
0xd340095ab284ada00307c186a2e06699545dbdd6b14006b5ac582c30004a118249ca780022499e25,
0x95aca8077b0035d34d6f748bb50da46b2fdda0006a1b2bfb5d0004a122da721d09c85f5bda86cafe,
0x899ad6b2c38483b56c4f9dd9c10a3d6eb4d0005d2f2318c94cd9f7bd7768d39a56915bda000720b0,
0x7a49c5334d172c3c1f060745b1a63006e62633198049c002318c81e8d85b74cc20f30795ac6b2b4d,
0x93a35d35e97bd4cd3400926db77408b7b4d000471ee3093800ca32969dbdcaf2ccbb2fda16e939f5,
0x6e09ccd3362173871373d794923dbc8f5b463d8212226dc63117414d3531510706b676c181021400,
0x4889842a1430b6c08b9ae7016772701e0f23627000b79d51ba36b643a270006c290a3f69a2dea,
0x8f5bcb770723c1404e3223c0079eddb7400c1b0706f6b997781ab6ada48f23c006f1496e5b1da5bc,
0xea7212a267b4706098f4408f00306c1c1b9941d7564d605fe818809d2850dc9c0035ed973b6009c,
0x536ded59d5e0a655b0f4b74008188d98d8f4409c0008f6dac7273678c414042767fa63d6c6e8dad9,
0xcbf4e907695b88f00334cdb3823e41a2c48899ed10982a1430272db022ddc1b07de08f001e7d9e31,
0x306c1f78b7400ca329696646f5a8cad646bd6e0008fca329696646f5a8caf2cb0564cb9b6699af,
0x2709c0035e24582b99c46f23d63edb12008898801c2e710a289d8072b458b956c222db003818dee6,
0x200ff322767f87089b5b994340b2d83200003858b596c1a8c88c304b416832000122267b44260a85,
0x3417dd50c863c8f000d0df8d000034b62d10ce350a278d3400711bc5f4c8605d5e0a655b0f45a000,
0x3200098f5b99782440f45b09c0012323e8f5bb34cdb38b75e7536db6d89c8f74d899ed0c182a2168,
0x89b54634488f5b6d348f002038c4c8d7ae66f23d1203e89a6510a28754408daf6060d0001b682ad1,
0x7388f774ba27181695cb9a08f000ff427042700023cbca3d6eb7734cd9e7ce14d3409c609807b491,
0x6dac71e066995d5606f625c188da860e47800182601ed1e226b3f4d1e0007749c604d0001ea7a643,
0x3a1425a0008dd4d1e35ed949181f3b60a85a24669960f75581bd880062369e82e0a83f0e6d41e000,
0x9347800030a2688232360b6317660398c8c000707fa2698c4a192349c8465b000995d5bd8188d8f8,
0xb75ce79c787cd825a0664f91463d6a59480740629d96c48cb742a26082d61597d2323d0fa31b6603,
0xcd336ce0787d7777cded8984a8a286231e77c235c0d8a0c4780014dd909111a356358a6d88c00243,
0x8ca7509a260808c0006ad9950dd9e3a4085001b01f87e001e41e078000854d5486b48f95290dd96e,
0x1a41b98a65754856008ca41e348d29540f08c7631f230338c4ad0498b07e001b1064568a6d374411,
0x5f67fb49b90e628a460e25c2eb948c001f51f935521ad7a5f2dde54605f34b92779df08d235c1efb,
0xb75ce75581bd8803ff037c1823ac6ad72368c5329e20389923b79fe0223d906760c03b8c0c574c11,
0x606de0440c09a30898800223d9058c9d830014c5b117d9fdb9911b4a460b0ba3695dda23c0052243,
0x23c007f8916e373d7b652133bb4e7d044be0023ca2a128fdb625ece604be39c609d091001ce756d6,
0x8c53280c8f531165c5566d0b87fa29d99da8d18f40476a3a760a08f0008f2f9311a6de0224193e12,
0x231b08069023d82601f08d73bd5303d958e6d9b88f240911d5848330d22693c4111ed423c001ab5c,
0x60980639f08d235cef803aafbd96c66e23c90244848040d22693c4211e77634006b70706e629964d,
0x6e097a29bc0024193e126e4005c5566d066995fe8a766769d677a3463d5f1da739d64516f076c400,
0xcc8aa2981c0c9742431baeb4001b91222610a286f18f7c3668d6fbdce3c11ec2012778b0002b63f,
0x8b1d0ad18f20276031feb580bc1c1b1aad3540eb8d9d38c03f0ee8c23c007c3668d2356d373901d9,
0x6e20a912cf0018163d10ad0008c03b8f2410ac07b122c0012e49de723d354f6676c20145a90635b1,
0x784008f641785e10014480e152de31b3f5ed9488ceee5baf57711b4574cfa184a12635a3901b6c00,
0x98ad38b2db001e74aadb74e308ca75d55e16e23c902c20ec05b4ec40b1e10035e222c4784070f662,
0xb9b0702e7609e3540504a386d072659f861711b4575e10001b1ab59996e6002329d755b580bc1c1b,
0x1003c8db570015d588b85880001c3d98b4d00215b3e3fbac00741e1b6dd351203b3e31b5f5ed973b,
0xd340a02277c140619000b6c5bc1efcd36772963f6e23cb0804c000ad5e31b7b563b562b6461d5800,
0xdd756001354f6676c201a41e16e448898428a2eb5124e8d4764068ed59e74ab508d86a1901abf2de,
0x1d9010235c8c68eb7812182d39ccead640093a351d901a3b56b6f0716f56001e74ab508d86a06a31,
0x6e6eb80448898428a1bc533564c5fe3ef5979c584aa769d6711a827d5e31dd75600307c0c1b98a65,
0x9d5d0da00098f5b99510764665ab6a00201b5ed680c2604a264c68e3ef040963011c459076800225,
0x630c5016689f576caf2a6a1a66913470800709b270d765d8004ab508d86adaa01da2d6271d30314c,
0x211365951470c006c290d59ceda1e7c1c1b1aa62995329375c7563180603b5ade0440c8c00890675,
0xb484a8a0379340006c6a98a654c92ad71d58c5e7bda03c0e2c48e78045feb5a76088c5a397d2e36c,
0x93400935234a6032dd0a8ca8e08e4d001fe9da741801698a65bda2c094239341006a3193400df68e,
0xa424d93400d6e6506f0779f50daa36d580070f073430479f508da4db5ed60981209630a384790445,
0xd5a4dddadd79d2ad41688d9de19a2d89e1e4fa164516a595d09d9fe08123b5a038c4560f27919000,
0x7746d76a36bd35370800b5ed680c2689944081d39d48f0025423df360ab4191ad7094890c803fdce,
0xb5ed6050209da4d0000d9d9fe02d56da4ad6e23f934007408f036767f80b55a8fda4bcdcd4454e29,
0x4598d709b9bac488994410a289358163ced7c3668d6c6bef738f047012770100093a3540476a3a4d,
0x6e6eb12226510428a047c1c6a2e9325c5b12e28f11c009358fd988a6d047003796b5354f6676c201,
0x3c707036767f80b55a8f2f16251153185dd1b6f411c0006c6a076364c8eb3c631b4f55046753c400,
0x1a769b3931180bd0867411c00d706a3c5da8c532316295f7736d24482e5723c004f516634477408f,
0x6c04711c0099f5b995ad06f073c400804476b70706c1d9963623d82601f0cef54c0f65639b8b3db6,
0x609807cf544b98e79dd59970706c47000781f8647a92e49de7010f111d356b70706e629948c01000,
0x7f8089067889a76b483b3157d191c349ceb21236a28390ba2825ca1b9478001ea0763649ceb19000,
0x210007110f8797d82e18222ec1f80006c6a98a654c92a7575c8c581bda033fc808b123b7b0874c11,
0x42a318c81a08e8e2300048dfe9da7408816bd8ee4907e595b42e22da384a8a28ca18a10ec970d6e5,
0xb5ed680f5548e7418016bd8ee4907e595b41657dd6088bb2d86d8600008c48c847f8609d08400203,
0x3678c414042761f800b5ed604878000471e307341e74b92ad42367cdea77ab4a40ff20308c1084,
0xa3dea2f1237f8781fb0706c1d9963675581bd8ff203089d822a35ed60884535493ac60001b4b1484,
0x19a6575581bd8801888c039d0b5ed61e12980c598657d59a0b81e883b8009da807fc8c0006079290,
0x7a968ad0663fc804fb044516a742767f92380e158c4c80fa3dd782d0b2d1b94cf12686320008dd4d,
0x7f92380e31b5c3c15a7918000790c8609807cded89b5412a2863b64754468d0180f2d9320003b9f3,
0x47d58c800060ddaddde1e7340c811d2e4ab50d9a365a1dead066976272013e859145956a74276,
0xd884a8a28fd90468d0180f2d918000da91019a365956a5346e741f3a42b418880b66763e56c48c6e,
0x1e7d9e3153414041b4232371b8004d54890dad7386098f5b3c66579cc87906e609807cded8994d,
0x8a1d68ae0f23000034612313a7421abad62230006033bd5365639b8b3e87819311a7076b455588cf,
0x8c4eb7403c526722104a899ed3b8008ca2c04ad334000535b4198b899637233072106a7b6265084a,
0x1b41e98a658d9d3185454e8883aee5b72c6014079041e0030706c1d98a363405b04c11512d380eeb,
0xb64ed42800079d3510f9002303403dd7e3d906c60b005b10d000262340d000203856cf8c632d781c,
0x88173864eb0013d230ee3e5b9bad4442a62994081856244116b793a1b48c0001c1994945962186f4,
0x33cd0231ad73b07bac1b0746a16c11996364c6d33ad4d509b42e1d6881738648c001da3ad496d0b8,
0x89ad70a007000916f2286e20e8fc91000783401a8c47217410c13743ac0079290a3dea1b8f180478,
0xc1101dd232a3a780a09c002d7b580c9d6761ec28dd4ee00131b9dfe01e302454c163749db043ec21,
0x3ed01c20ee001b901c3d0f8168c2319d08009c285337501c0098a650200701c002714c160ee1cb08,
0xa38f12223ca31b80c8adb940700212112770dec76db5eb94882200012445a30f1000800a2265328e,
0x409018d488001adc1ceb01e03baed7738070009c4c5fe01dceb5cee9da74740169954c3ff08c1024,
0x1d8f1c10f95893e710b889c07000556b97dd60f90002107e763c40012836a18eb0024492db827000,
0x589c445a274d8b83e4004b92ad42367cdea1a9dead29001d3d786eb51088270eb89a8e1e0d01ee35,
0x185623e40002e453e4f900181ad110d99626b9020007b8d5f01da73768f9155ae5f62787a0b3e400,
0x426351d8469c88000181ad110d99b42290a001d3742db408001e0d074c9c408f9a41ea49d0a99516,
0x2281e0028f2014480eeb8cad77400b9d8278d5014128e4040022102a3aeb2704a3adea49d166c480,
0xd01b63116c5d510f90010a40478079443e41e00203baecf07a31d96907846dcec0b49e7e459b4,
0x755f3d99f08d1276d08f2f971200004f41ec1c6a4c8f9a3c8051203b3e31d7ae6078002006960480,
0x190911d8008c27d63176caf2a6a1a66913423c00740766e70802072b9ed6d36300447600181ad110,
0x16c698c2db8b18cb78c5b4c089040c0166823c05001317f8803ba7631476530ffbe88f046d6b4dce,
0x6c6a98a654cb5c8c60301478340127385bb4db927131191fea40eb898803ec91d654c01400a3c76,
0x6db0711c1b1a6626e53102206b9e91d34360d626b50410780099e256b4c801c008040779c1e6b707,
0x79441a7071da8f91455b58595c48a3de82014000845502d5d9d9b474629154001e16215476001ad,
0x1da8f78c5555ace7a431a2807000606c08c01e0101582601f3cef544bb65639e77c2356e2cf91308,
0xa39e30a1569c9ea0f006a31790780060980639f3ced2ed95f08d1b8c21d901e56971f201c00806cf,
0xb5ad7d54590005d8c6320703c09f199c84015400510881ee308c84907962186650735fb641e0028f,
0x3e05500256741d907855a3de3559ea1662612a8662831078003c441b1c31a184a12630a38271d276,
0x185de576276d0070028f915e3559ea15603510881ee30a3849a198a0c45500232b5c7b09c0b54274,
0x7b6267be3512a2809c7c9ea0f0780001d0a7c9ef8d235c22fb07a01154d01ed4480e310706d99532,
0xd95b89105551076221dd8065c01c00174898c455000669946105e3658945176318c9de3c220dbd81,
0x8c1817c9ef2223555b08a38497aa86628310780001de4a428f7a9e95c5b42e01e60980639edcee8d,
0x1b18e1a86d4c8590028f791e3079445406a60980639f3ced2e55b657c2347cacf7665c154001a45b,
0x8822b83c070006916f19342011b400165445886916d81638d07c86a80532c64b83a1711800017631,
0x4d53d6c1e601f0706e6515460792907a9e9075716d0b81b544176311b18e1a884515ed899d612a28,
0x8c460001b0a41ea7a46e5330706c1d8d8553a9d995a01342d30445500181c65ef807081e07215400,
0x1e4155487a7777cded8984a8a2861d9f011b64154008d708628311d80006c19046d31b4001746c,
0xc1f081f0691c950971e333c7c001487a5f2ddd817cc604b92748de778f07a406921580158d01b47b,
0x79f724b9f3200004c5e32f6907a9e91fab38c52e5c7070486419ad31900060980639f34b9e77c235,
0x8c532178b85f5712105e00181971d5214007cdeaddeb4a414c959ef8d1e376550c645b8c35a21000,
0x1e1a54c605f2078001547b6c080c1c1b1666517a011e0d07387c16c6415400215f2958471ab5c,
0xa3de30794848df2604851a4e78da038c5293c01e0001e4c5501a982600477cf3b55b657cacf9701e,
0xc1c1b98a65079b0dd9487cb77604857cf661a5d54b9278a580ad9f08d5d115b631b5509d5fe07800,
0x44b37ce17f20804940057d4076b455079e4a3db0521e9dddf37b62612a28a18767c046d900400080,
0x580470020184a24b1b5f0aee5078008966e75407001b04d56e01400004028721d88b48cd340cdb42,
0xd7e3031943d2d40b28af1a8008903b84ae51900069c5517800511412c059000c730ac9154001705d,
0x8c18c37601302569d5e9a41e314d5113cafaf1287285b00254c19e96b15b6a35d989c895a01b1ac9,
0x9882c0f63d1b40094a567c86a0032bcb00579b2e1a9b256da46b2649a34eb5641bf707164b07205b,
0x2501d8db0e764800032ecbc7c0012e49d714587b001f34b9e77c2fb1e00072dd39a230b11a456da8,
0x617316e1b5b2c82002626a15b6934cd3a3d141856e244b2db5cc47ccb5acc4afa0c6910be263ac34,
0x1a86d5108006f122095b579b2cb72e1f0846ea3d8843d8c0c621400cc59021000691acb572d1407c,
0x581ba6a0e0622c93248900085806c26e185856129074e6915b581a86ca62b272d0fa31cb8c921400,
0x2c6b26cad7e30094268d6267bc20c367604c8a00201b09b86161584a415134e0fa311b5a4a595b,
0x4648f0004810a2610800d3c13168b98da769c9d9128e489b26082216e98885138846410f4429dc8c,
0xc90172f40083611494b8002fcb30274142d0d2269cacd1449a679ec5520dc9b2405c91001324a95f,
0x7a0916223e74891000c5620912e0b132000808c14e0c5001d926a348dacd7bc40c367209cbe00326,
0x14e8802400230be108918f452d2a72338c8002289dc49026fc2f80010a3d9042c6eb4a2f8c82f4b1,
0x8f6210f63031809000c88c2329d43dd7e3db342c6e82dd9ec4728b1134096223e9c9e50a2264b030,
0x3140000c51b48b83c7272e000304c574a467a1e52f5d98db1605c8a00185140df22809cb590cb9ba,
0x416769c99e0e9efb34b44e1af36b69c680b0c441b1c8a002363141731400852114e0c80026bc59e5,
0x3488a8c275b135f728b1136d96223e05e36795d94b0bd7f4090008a620c8315d92f4b12e451bf027,
0x891ab10721d01b5442095b579a83cb05bf8096e23c90244b082c6e82d0d23189b310c07ca472d,
0x6a262924896e9b2640090008594254026626a15b6934e9048080612b09856e0090006a1b48051080,
0x942589d834899d80c070a459e0c5eec046d0013d02667806c6b082b6e06490585d3a156914456c6d,
0x9c88500360999d8795e8bed6f7b99e284ad8a0820020282588200008ab2d6df2e800c199b2206c13,
0x2fa72284d5c36d209f559d4d00032dcba0099b2272a51955f133c00998828d9e505efd2080012828,
0xa38123b8008d70d7b868678ee002543ae2606f14721d036f00340d00009e9c1ca84543200e80000a,
0x1af794d07a16f3bb6071efb20a260904621446002112014372ab1128ad366d23b8498c02309650,
0x142ec4c42d8c4e811a2acb4cf6df2e06f4f942548d8bf96034899c70c06da46750c470c05937b846,
0xc95f276193955f11b400942580d22671c307b29164c317bb011b4008940772dce7542cb22c16d985,
0x91131b2c6d01c1b9403489830a4431347015bdee64ca12b6281b400956517c4700006a7546d06f19,
0xcd47b608661ec00791ed5ef35ce73acf33d6199743082002661c1ca71d43c884f0763664584141b7,
0x531c81eded60866185365c54d458e8000cfcd739ceb3ccf58665d0c34000d0342448cf003371e1ea,
0x1baa63e0000c42fa44e8000e88984a0d0288a278c20ff531c836c7bbef6479c7b000a13ee28be8ad,
0xc51e74b9e41baa61ec00894077541b0b63166cecbdc7b64df17bab112a267ace8c05c8c51e74b9e4,
0x1ec6d000e87b1937b9ebc05c8c2de74b9e41baa61b80006c2d8c47b64df17bab112a267ace8c05c8,
0x141b791131b0acb826006d943cb9ca27a58343377ab353e06a7559b1ba2612ab17c4f664df252319,
0xae5cb3e400612ef6ddb5b2cf9001a784a41d38f8001b86dd901ec00912d86de2a1b8001b61164584,
0x8a1a6128ad36626d3ad5905933e5f152dee8d4499dc0636b01611b7b2ce83e400279ca3e44f28972,
0xa547004a024050100143a5dd240400854f94e6123e23c6907b4d0f9001a5992686a4f8521235920e,
0x32b51d4901749c773d5e50f0513cde852cd9dc858982b10accc08b27b92664f1c7b0413c6e040800,
0xb56416dc4f847511c1cddb54342800695a44d13c56da66a5586ee628f6404e6210f43e8c2316de0a,
0x369cf7ba359ca7509d0f000e87ad937c9ef8d56fb6b081263036025b490f00135591b669ac1b2f4e,
0x84547489f18362864c4a222b843c00729cd4c10f8984a0da28aca91351f281ad264e9e7c40c52d47,
0x12630128d889ad23a025c20d80010a69ecf6e23c9134eb56cb13db65813d511b572f51a75b943c70,
0x81a6db4a9e0b631030289e276c21cf3f94b360002806f8a0ac52d47369cf9c46f001f27be355beda,
0x8f2409134eb56cb2784f6d9ca5813d511306d5d472f51a75b9734d864c6f8984a0d0368a291834d4,
0x918f9000f96159140a61992686a50f36135591b669ac1b2f4e905b727a11d4666734d8001a7b3db8,
0xc0876049c8a6249ac0937c9934080084985646cf6e240910c8582c26e82d9a44fd46cd0ee30305d2,
0x480a1029e215c0a671a9c840800902c26e984d44e050d383051000296a841243c00120289e250,
0x815252d2cdb302b4e800030829d3504a8008d70209527002671a9ef8d5c8c0825450007c5eb49512,
0x3c94049def296f49dc420e25006c12bf2ff09de74a93a9471176236d41ed608661853e5240082688,
0x7bdec4b5500013d40a26449934521551149925f27be35ac0250d70810431b5114001c872dddc159b
]

private def ch_0_1 : List Nat := [
0x42705542f405e990d42ab50038a0a14b5537c1f760866185754d9160d400d41ed608661853e54c00,
0xd400c16ff4e9e70592a4a800761c78db05bfde7d4153793114e9160029882651c3311761c78d236,
0xd40082493944d60011264ca69401b0483572d49bf0274252d7b0d6bd27745a518252a01acdb302b,
0x4e1ba884c9cb8d0cdf354509b3859b510f250035898480a2789423449c12760afb342b35a98b31cb,
0x45800128340a2788d702722da45193948a9829604500042494511140003d0fa308c5106e07b61590,
0x4b9c07b59457c007cdfb6515d001f77e1a0524007a9e4555154e8003a041b5136001434e0c137230,
0x2d3a9531106d2400259a493a4900033f35ce73a5255f7cd5d651547d9c09e63984ce5490e500280,
0xda40b3940064df17b9eb8d235c20270c2769c924394e5002e399e1252400491c7c16fb00c18b4b69,
0x62d2da40b0d400305402fcda9dce57c9ec7be348d70809e769c8e3550a09470971f05bec03062d2,
0xb082d8c5148991613cc9b343b8c136524e544993947097be348d708c683a09dcf71e769cb05bec03,
0x613516e23c902443204f9182d9a6cd74a300ece5000358f6416e82c21190613511f1586e2443213d,
0x3c9cb502fc09d2a2becdb302b490007c9ec542354b527095c8c2041bc6ed3c8f966c6a26d1400190,
0x8a0429401252514001dd26e4957c008249c72efc4a8275240099e6f9a89b384a69420966c1b0489c,
0xaf71ecd9302b3e6cc949cb721413e4004512484a15932ed5115f66ef43c9409a5c776236d3c39,
0x766365134f85450c36cd0949ac76ed1050f0025243e1543c003e559131c89de5210a5085412a6124,
0x6c12bf12a09d2a000e1854504f6cd37e7710b1d106f1bb4f22699b52400565403c99b26d0243ddd,
0xb36693b4f266cf90030549d034aa52a861204a50bb4428a0034a80072ddd66cf29a6f100e2810a50,
0x64d2424d0f00138395ba8f6408843d0f8e08c2316e1913272e34337cd51464d0f525444a8f92be09,
0xcb591611106e9b8884c904b2e43caa510d656540408f226d9b358002bdc7b34d60ae98b31cb35800,
0x5053d564ed179c766e4c3ca120ea36bc7170e45e000a62953d29400cb4f93e40012028942786cb02,
0x6e82c6223eb91d240800324258d4a517b0500c0abc6edb34f28489a36e5266d4174c5e00006132cd,
0x6e240911b2942540d042899e80c125a15e23580035a263e5b2940428a27740a40885b81798517800,
0x814f90184cb35410aced678f2c78410bed429400c175d029e5b3559500df3c944678ed3e40061591,
0xf8e08c231178d62972d0d45e001b2942541204289a287a2774492578a850c240884c909635620a5,
0x36c8589912c9c413c6d21880072141564c22bcd0b37377a9f4cd56715862600560032d0d4350003d,
0x500db3c8be216260c0a1a4c91308d07a9f479d6d2f8005126ac48507c8912440094856d75e503959,
0xc68560035f376cd510501880003c622f85635a262a834a605600030a1693284d600305d75e503959,
0x72c27bf0be00231808c9172c9a3c628c056561b89113d99c348986a448304d9c8a4727d7497541e5,
0x8d74a7bcaf5650f001c872d59b30af3e4007976756540a3e8836cc61683089ac9128aa03944a6272,
0x67a720c5dd09f1f44000720f95050f000bebf90f2a85089b4a0c05ca20be001443e49ca606a17106,
0x728308984a41caaa97270c510000be9490fd75e5d9d595028fa20db3c8c67483089ac91290703aa5,
0xa2030898850980eb252400230b10dd1355e45000620560b644b61b8442308cac4376021714457a88,
0x12abf9c843d410b5d3159964a80079559500db3c92415acd6589a7419e216264492a0002dd9e8f,
0x7c8d6230bdc4856001586e13d99c6ada5c87be34d7418524009492a6e2440b4348986244936c9d2a,
0x6e0be6580915544504aa898db35924722fe1580015acd2694965809155445055e9a8aa3122636cf2,
0x22a0a511cb776fc66c2580ae35431a104f1b48be00267c408a22800849103204fd29144a8560b644,
0x8d94422ecfc408a8c017d7ed91580025cbe8c2c49d44d72c2020144b8ecf54234c43802f4be0000f,
0x951e8495e215985561b89113d0269db0b690b4348c626721120c305d76917940e500f22f99e77780,
0x89830a448ab11109a4f22fa6be02360a912000c820110000f27499b2f80072dca5788a000356ca50,
0x52400678a9416263f1252e6fcc35cb2a400561b8026462f92a00185561b891009a7646ba82d0d231,
0x72c8c001ec542348d52d0e82572277b2705d7418525442aa8e040912308c001cb74ecc658341728e,
0x9c8e32f8000c42ac6b2638e72310c36595f000282aa788d54441891000a97c8a3232260d0aab3144,
0x246260c1ec542348d6ae4b43a4142709506b254457ed41071a2f8c09c83938f2623000658be30e60,
0x3c9f2b30307b0f04142772aae8f8c89ad5f2f8008c462408c813e699becd3c89a9ad2a232521a9f2,
0x72d02b304f4a800948be375023226f1a9f22450689a35540be001445055e9a8aa1422636def8d235,
0x57a6a140f2b31ca2c63e320f02a7803d4c5c40a9000a32a9ef7ca34a39273c2c92f40fc48f0000dd,
0x23230b11143763e579ca230002302d912d86e0a92fb4a13c50409443748c0010fc175dd9d2a51141,
0xb3c8c0005037544178004d1386a262991a555da717a3d905ba0b0562332d39456001b29425444a12,
0x218002557c60c8620c654fc83000952393b51963460950014da01aa2f8007a9e479d2e2a40051312,
0x8e27b76c83001775294e45c7f000835e97e1510e674861fca84cc540018368c671953f4add7462b7,
0xd1d871fd957051e219fc7e4834be102540088e3385c86000ab2a1464cd00840836fdab1fc7f00198,
0x9b676bec1b231cbb686a7ca0a8199ea78f72a4cf57735ce73acf0be7e192cff3e15341d0f44d1746,
0x61591665b8911ac808cdb2efa6d4e80c4fe89a91128349e0eb8a2508d23596f207a1d8115cf2bef9,
0xd073557743d1339ceb3c2fb457e34664b3fcfb4761c7f655c1478867f1f920d2f840a8002308c85e,
0xbeb07829b5808cd3a0313fa26a444a9e0eb8a2348d606b6b207a0237c857b919ea7a76153403dca9,
0xd0ebb69e87c99e3b487bd4a806c87002671a8ab001856459993ebc6e2446b06a729d4b0acb0b631,
0xbeb123a22606c343ac94c381d8db8021c0072cab849b961591af29d6e2446b1d4b2efa3a0fe8984a,
0x31d64cfe2a000beb123a2263ac9407636c3b802540013c9521d4414185645b8b3e446b2cbc40ab,
0xbeb016b1ef61193280ac8a0ac000950d2260c2913482a8db19e0095000956b0a8251ef89b083a095,
0x83cd2001a16490b2b00051059141856e2cf912cb99cab6d4952b2260d094940a806dac230a8000e8,
0x3a0313fa26a46be128eb0a2280a606752daa799e2a4cf3dd5dcd674ce453ce9882b1f87012e9ea37,
0xb2db5361acbe8e83fa26128343aeda7a1f2909d4678edbd42d06e31348870032d360d8001acbeb07,
0x73a90341e2791e77d14f3c0008946a394006e1b6b2cd20013d02487488a872cab849b96169d6e244,
0x3428d2a4f00002d8c4289e0802172073dd066d000019ec35d439a3627ab518de81163008ec6b2018,
0x341d03c0000b01bc1cf03ecff28e26532b5128dbdb5d45c84f402d86d4316228617dcd9cac87400e,
0x400006b2fa3f8f001f0e7b1f2898a353319128db721ef8d23539afd1da867a2f50622ca34272a672,
0x1180a2b4d05333772335c01e7449821e1ed45c00198614f9120009e99b6d82543438003ae86b6031,
0x4a80034985141174c51700266bbcc846000cb5901ec6d912cb3ae263a2fac210e7b993285ec8a007,
0x9d2d202d33001b6b2db76121142a664ac00c382c1b9174a9906121142a661b8006dd0eb2dee3a308,
0xb480b1b8005212b615906de44b2e91438e82582a7b9eb8d6fac05c7956a732245ac4493663009c25,
0x1b8304ccd21ee4461590b2e91438e82582a7b9eb8d6fa5bf0171e55a9cc8916b1124d98c02709674,
0x2917119c8c003034285cdde479d12cd47860846001931b86e000a12b6284ac001edb74ad9025800,
0x8c7080a2781b400cb4d8395cb7546d95096912cb3ae266d8e8616fa141311b8a17b12b8a0075214c,
0xbdf5f4480005c0d9d096000502b6284c6f73543bb506e00185140ad8a13128626838070b2ec0d02d,
0x899330002c0aef64ec000c020258150de854cc0045ef60b2d882912448000ec2bb51170002c0b6d4,
0xc61d858c000549602d620003b0ea7757c005754655515538007b5f6651460004408a714fc004cc34,
0x48cd536400bdef60b56a0020578a855a00005c1dc1d67001c7762fb679ee59800322006216500255,
0x839b757d6db196d002cba51b65b8005976058f6d0723150c4f171885b400bef0b7216c0005036628,
0x539f47a9557b5f66894e0036058f6d71c2c50efdb604f5882d8c588a3c5c5c4001421248ea95baa8,
0x6164f6d8d2b2ec16dd7132165622bcb19cf71c3a57c2b45efbbf6d80ddee0360a9d27248dfd12a26,
0xa3f69175b765965d8635aedee17400696619934eb563d59dd58d9a95bd4e7a643895b9538009496d,
0xd245971ecd9543b8c0c85b49b26a3dac42c12a261745d0019c625b7cbac28016d002153926a499e3,
0xb25656de05a1d55001737d1ea5c1785551344c0033d465c4ae2cc8f5cc00555155c400cb1b3942fe,
0x508549bb36529a96c0ec9a8c1d972236c16fe076ffc35ca09e559e226322b13912644de2a3c12,
0x9420a04b55b628f0c5e24e8cfc22ab7ba0649abd22e74036e8575717b594701f85363735e1861838,
0x9ab0d7202709650c16ff9e22604913a3de20e00082a06aade2a3e8504a50108d7001d957e5210838,
0x6dcca44e55596c60ac380e000729c7bfaff06d13000c85958816a0274b07abc388d23622d2635e52,
0x622c6809433b19e7b87a8d45d0014e56da998a643cd44579413d63117555615586ee3d902210f630,
0xbf943579ee0756767affb6499228b26225273c5ca3de24e81655273031fe885bb614d05380032165,
0x17631ac4ef8d8403bc0071d668daff075730021584939554000f43e8c2311776071d6644e348db05,
0x6ed85556525b1ee678ef1434a17760229733bc005945d8c2c60ec5d00139511603763072d73954c8,
0x5b72eb0d4366c503b2cd53800615559496c7b99e53a558256050c503b2cd53800229735380053a3d,
0xbfb618d5c77ba5567965176c6b28ec2bd430e0006de40912c26ec2d53b2c6cf06bf9c7954c880209,
0x8d8e952400b1ac90ee3031b4b538005945d8cac9b28c62bd433bc0056c386a662538efcb1b394351,
0x17107a39760013d99dc87a6605cc000ee30305435785c5265e41c73a39490014972c231cefc6781d,
0x526310fa3dd28af142c35dc005397667a5e3c943d2caf8842c6ed0f5242db3549001ee1ce3541543,
0x9102d0d226b368e0ee3008d36c78ef00099276cd274008c6320fa3dd28af50cc131ac95e80055573,
0x4d53d7225255585a76cf122a15dc00cb3513bd775e94e5d99e3c943d2caf172210b09d671bb4d5b8,
0x18565955949c8505d372ec45f4000f4429dd7b00176678f250f4b1709d885776ed496715552400,
0x67949000062bd7b8f560140b06153d6ed7f00149620da5ee3d0b17d6ed35025b89119b0b499b3549,
0x50c35001af795b29435d71d7f6005d5254900231d2a3d0f98000149b1ac95383b8c0258d5887b899,
0x1725258116556cf67116000f35115e3d4c18c2cd0ed810032d641840d7514d5bb8f6210f4e08c0c6,
0x9014900035795b252650d757f60116620da5ee3d0b17d6ed3d72252a755545800539814d53d5ddc8,
0x5e9c73bd4e59577164af3cd604f4b03bc00605355ce01555896e2cf902445102d3b6cd5dc006e9b7,
0x6ee3d846210f6309552771d16001af795e80e038001a898a6452516caf2c6bde57a1b294351d7706,
0x9c80b00ed262800141395116017a30824af24e264d82730a55c171b7600a36d9b9c8bf24c0064184,
0x24ecd0ec183a55f0ea3009c23629c7720705060074d9b0e000c1527c0834da44289a8e4d8101fb0a,
0x8d81d05f1224c003bd5b6a66299038cad93361ee7c6348d6525b380459b790244b082c6ec2d8c585,
0xb083b0ae30b91d23bc006de40912c26ec2d8263180185581435545038652b36e23b0cabcd9b3cf80,
0x6ce506ec2d82600cb834899895814355450386cd462e20ecec8c0410959bc7cf324c00595888fac6,
0x319029a6116340059669306300f4dc8f63e0b1cab118a0015b999a9988c83bdb724e40912c2caf2c,
0x1bb6e1356380062ac6b0ac90ec2b8c0c69a6e43218a0032bcb1b2d458ab1ac953a318c83b0fa3d,
0x3cdbb511965f603d7652e02363141dc4997001354f409659b89102db34ea3b6365101d05ecfc498f,
0x317802e4006019766d9e41413615bb4d40904c005565274d445070d3101d2e413c9a72390130018f,
0x62988d461136b2d9a5b2940f2372305ee3d9ac2c04c4f5fd60d7450615bb63a444d69d82809c419b,
0x3ccc72759b5f4009565b7c58d0002c6ed855f555c16ff9488a72e55578b15f4000e0936a1499898d,
0x660002fcc19ce7650d663365565c006235136b2d6c95b999a97957d8f6210f57b8c18d44d435784f,
0xf43e8c231674126740064dee7c516458006bde5a435505998635cf59a73674005ec48096351128e,
0xb4a788984165c00b1ac93b0e9031439ccc3684005ec421222636aa30c1a0001c722aff228008f621,
0x9558d681aa601a165cbf9d40c02ed0b483110e8665c005fc50c15602d1aa001a13059750c0c02ccd,
0x615bb8f6210f6300499865c0055450c3581b36c90ee300959d0019d0b1bb615559496c7b99ec9c8a,
0x6891965c005f5976a1b262a640d57d0015b999a9459af79690c1c16789973cd44578f58c5136359d,
0x5b26ac3780722367b827c16ff9e2262c6af22d2665ccf519712b8b323d9d003377d1e4cd47854b50,
0x67d5c3d0b300145509192cc002b8b3471452b8005c4ae2cc8f23c007d1e41e15268971471aa00252,
0x470b38b9c63d0005c5ed2cdc68836f86cf4003056a8cf23ded651c02b8b371a20dbe1b2b8002cd1d,
0x9d3080a027899eebf0f4515947cded5c4f4001f479174514003d0cf7d1e45c552470f4001c03d1f3,
0x46400465e433cb3701c68829a860b3001155492e4651900145651ab001f37b5f04b9aa002af22c31,
0x38598615586760a35ed8aad263d1f132e7422e8612a260bf086a9ab464b3bfecc2c119001fa4859f,
0x580f972eff3d4003cd44579413d63144cec80812329196ed85554d09496ce01c88d9ee65cf50023d,
0x9c8523e4005f516595af796c6b0ac9a403b0ae3003016788f5176316003e8f5bb0b5855545094944,
0xc9dee7c6348d56c0e82779672c8ce43d4004e54418a3072d36bf32709dee7c56cc6de5720dbc8f05,
0x94b806ec2d66d853a450b34f9000f56de40912c20b1bb0b4eb89a002fd85556523e450b343b8c136,
0x67b273cc9ae0236321419a9c8c16ff65ccf2c48fac5463912639000cb593458d8cb9ee8d1b790244,
0x796905b08a789ee390e40017d620c8458006de409128a0b1bb0b4eb89a9c61543140e1b343b3b136,
0x902440b1bb0b4eb8c62661555948e44e544580628c0f374d104d99bc9dee7c634955d8390003e5af,
0xa80bb04f9000c8596b1b21cf5980b9ccf5000b99501b391a8525b2990353900056da9990f5459b7,
0xc51c8c000aa18b43d5888444f95543db4f5000f93d4f5000b42c5432d0003d6553d40073d668da73,
0x8a51500337cd5821846657116002525b1d572dee678f559e363a5d8b1b60594f500254a401b05b07,
0x614d26d948b06d802ceb89abf7559e264f65aa7409e356a915651a27d119001f67ed15458cf701e0,
0x216260300b0c2d0b4aa36d8d5614d5002113684f50dca37230d825595277a41f106c1678b075460e,
0x1000071cf9c0286028f9001e87c4b49529067b0006de271c062bf07545433b2c6594c12fe3263675,
0x679ee8d6fb1e8af50c4000254a401b05b073e655ac565176318cac6b20408d80b3a674678278d5ee,
0xaa45c0723148400aa29d3e0d500360af16584ac648d5f8385d000d5101678d966d816517632b18e9,
0x8494848e9faa4e78da0e8a01c8c55f1285cb1abf1cd7d0036d71d43c000a2d2285bcb24c60e614d2,
0xc1d7ddb5c748543bede84fe8f0705c8c440001e24e962b22c16d985848d048e9f7fa0e4fd3f002bc,
0x8396857d6a4653a7d1eada6505c5167b5210014657571464003956e848d5000f546588101d53541b,
0x2d2b195611484007a1678d96f59b60322b112a263a2fa4856c3b9aa589ceda650341f4458ee00212,
0x9528a3ae2606c2a8db0759921c00067214cc521283a2857e775a8498d5ee6a915651a27d0400000a,
0x8f5a96a02c119af79440141856dacbb61b7828f510000101b7912c2b2c2d8c5b6614d5755cb4c4ee,
0x91521db4f950d8813cf5001e859e3658ce9596c63b8002bdc850f141a0e4000e46966199268d3ad5,
0x678e4bf4f56de44b2f690d2266d9e20c185a44500aa364c71959921c01e84e919390003ba54a4300,
0x791a25c5fb454007a1678d96357d685a9194e9f47ab695c52a7b5f6688f5002525b007755cb7bb0e,
0x126355a9ee6a92a33d4657594701e08a4d5003377d1e4cd5a2609fb1852e571da6d2294a800465f4,
0xc2a33d4006de44b2db661450356127554848e0e8a04a02a263a2fa3d654a4300a28060aa369dd5f,
0x2ceb89a74afd3f620dc8c0278d5aa4a8cf5195d651c0782293d8002fcc19d53f002289dc4a898dc,
0x3d9d5afabf3d4eb83aab616063d800678683d8ec8db07b1a455958d3d60e614d26da06522f6b06ab,
0x596c64a8007c4b4c01c7018af50cf6140b0615b682a44b62ab0ae06b1929595cb636bd0c0f600151,
0x32165018af622c650d510ee2c3b27783abc7559e7b87a8d521000502d585c01b682a4471ed89542b,
0x7ba45028b28a188a1931838f9615d522e36349b693d635b965b182bb60eb899aa454f60012195700,
0x21283923454006164f34923465f47a9a25c5f63e40095290788f65bd2a4876d71d43beefdc004f,
0x17585259b60dd170dc007ba35bec7a2bd433e40071d6673efbbf5d57b80d25a727f44a898f96a896,
0x794e4354f67a1673ba365bf1832165622c6b0ac80ae2c0e95f3e59e75437141856da0ab603700115,
0x104cabcd9bc28d0e0236cdde754f35174006950ed38400004098a656a5a856da59a34eb563d119af,
0x320ef6de40912c28260050c402e55b582543ae266a5bb989850b6315545038652b349e462e23b113,
0x6de44100b956e546cc40001a85266262b51174000dc5d6a14998a6462b516972d2e6546c83700266,
0xd445a8c232630bf4fc858980c104f1b48d500244b2ceb898e82e4002e55b951b32580017666320ef,
0xb56fac1efdc19c7018af50cd57a360322b112a26391b7b2ce825800d456516a30630e4002902e5b7,
0x8c03d0ee3db358e1b1892f555100000df2bcb1af101e5259a86ca64951a50e03800096695ad9934e,
0x1714e11c2c6396059589b10bc2dd55141cad77062f57711c00318c1b246c000b02f18053847594c1,
0x3723d1718e5819c5545037e52b35247235d25800caf2c6bdb27a250d452c78a8fda46c8c2320f63d,
0x2e020258001084889a8508030884c60025255585639b88f621a7d7b09635110bc0006c8c2320f43b,
0x9412c78a8fda496620dc8c0bc7235dc17671fa310501031a3d63996615d35554437e7721672898a0,
0x2f000949c8c140a146cd4b15f8d8fc3141d67b10c48f32e00025a546cb2b0d4a0000470d5af6c9e8,
0xf8e05ec42122318a226580df614bc948b87235d2e00080e0a9119b928bc63b808d9ca8841dbf025,
0x91135a74898299b511dd04c00949c8d74bc6ed96615d3510df1401304c004d710024c566f802f000,
0x1604e44f3823d5600963d9b224002805d62b2d621af6ca50844dc8c26b2e23d0b01355585639bb,
0x300e13c6d228000555852260ab3e444d58e8f50889a210f97b1dc206619b1f8f3d77538d8595e489,
0x8c26b2266f7c9ef8d42541621b271a1a906281442e0001a8bc7235d1a8006ed08dea266598549841,
0x28000d75c82c0c58f43e5ed798db1659cdf0018e614d6314004e5446e196024552f00062988844dc,
0xc598e8f43e5eed90e83a000a01aa6728000422267acdf1f8c60823db258e3159674e6a7c9ef2831a,
0xa3f690e86c8c2320f43b8f45c5398e58165614aa14226b34dfd9c3a00188844dc8c0bc2815522585,
0x4210689b1e104f1b48b8003132adc828000501590e8f20e800cb43517489001af6ca502e1e84b1e2,
0xb342c0b644b118e61555138a09a9817c8bd2800050d5ed2c5c8868f789a02e13d281c85569d31800,
0x57b4b3185c88539a3de24e8df639bb9113d0d088a38a000185340dd8c0c237c003c86c8c03d0ee3d,
0x6599b63a443b42db34e4000f36ed9b614558c0dd31800629e87975dc19c75fd7a539652fd7628143,
0xcec6a0005100f26b502a0a8004d53d02596b3cab99dc87bc6a8d35d18c63001604e54413c9d31809,
0xcec2a001f37b5563b80094ea03b6136f986b020b3b40094e2ea821382d863b4007e1c0431869e73d,
0x719c95d5be42d869e73dcecc500244da6912a4cfcd7390ab0571c6a3b8ed719c95d5be42d869e73d,
0x4150608e6b30272a38b6d9ecd3a82a31705147262f41dc482a001c77224a314a933f35ce46a3b8ed,
0x1a80033f35ce46a3b8ed719c95d5be42d869e73dcec6a001e59be697c9508d2353c8dc8c1264b427,
0xa80035aba788bd000c4720d6ae9e23f26f9a5f254235372309802708e7238e4a1a9e47a9564b9f8,
0x622113697b8f42c390636ed0889985658303f55514077602c90ab5d71c6a5052d7ca6f2f5d372ec4,
0xa800998c83bc3a001f23fc6d0a8006a14998a64694896bdb2942540a838501593c81304c000e8a0,
0x1f1406c6d001851402a5bd48531e82d0f8c025a7206a0003a6dd0e91063001f22b42a8a1cb45625,
0xba43900254a42863ae26915e202c0ac01c72bdc850d29236ad1b60a4496a0e4ec8b27466ccb02c00,
0x1bae304a500d13389917082c69d9652ff6066dd802c00829125a8d98b0e9b8d9b4ce503e71c04965,
0x6a4466bc637946a6d8d2b2ec1521b77c8ff25e43be9cb755ce4eed802d675880d8da8f0e4070b631,
0xe400d81c744efbbf95e7bdee41226048113ce6ca3d98c1d62c72e01040d001a5986649a34eb563d,
0x321656220250d1316aafc1c9749846098fd8980d0025004a8f0e5ec7be261d8460026aba0f358a6c,
0x399b16559d629d2e009e35105eec7026001980997b89814368203f6766212673c97abc140000d,
0x54026001af795e8035413cc149401204755a3f0705826898289e3021d9c7abc0d000267c9ec49826,
0x13c9d118007c9ec498390032d61351844da1c17b941c7749cf0452757885899eec730c3c441426e0,
0x11800d804644cf357846000c8809881b40050eab44c6a0036071d1349d437bb1c106e03c5cf6219b,
0xa1876050007a00d0525082812a3de211a260a278c087671eaf034000e4461b5431a913236af49897,
0x7de535d20f1b8007006e87846724460021886d86a0e0f475521b8008ea1e469c64f8460004a0a278,
0x141426fc2cb0511b37791f45173567d521991c86f0f1180033c466486e569c694ea285846001c9,
0x2c446000b0b30775159233c6e225c694ea28586e001755091d224002cdfa472c054961790cf71877,
0xc16ff57aaa2c86a000c85946d622c650c6a6842b44c8db61260bc97c22af7b9aa112771186ec16ff,
0xcdd92235c6724892740094ea28588d002aac55c81dc00c16ff2c9cbaa86e0020a11846001c744c8a,
0xce8b494ea2234b347186aae7f81c0d001c67253e5091a2d00094ea22360b618b3001f4458a000335,
0x5998c1c1489a8e0e46a634c81b58850c469a8f39b06e1dc9742635abefc6a8cb280cfcd49dce5c0,
0xb25b7596ba63430044006ed588f640885390f43e386308c5b73283a099af7940d9529004811d55e2,
0xbf1aa72c4e8c011640706de40912c291c2d82600319603b050b3411001af28290341e2154c791e21,
0x90244b082d826005832e142cd3b19b3cc9a9a83909800c1c1196b1572026001f24ae6a3cd098d66c,
0x1dc6d634a6418fd8f6fc0c1cb2f426001b79128aa7077001901c1b78264411800099e5cb5901c1b7,
0x3b19b3cc9a9a83923400c1efbbfc7757a6a44c1154011000b272e5a1dc0071c2650d5e2bd80119af,
0x7c71c04400235ca772c43072e66c8d000f35126a504500e5ef8d2cd3a89d0007011a005832e142cd,
0x386cdb88ec3299b0440009b05045e5cb5906de40912c20b02d2748d50d5e82477bf109418a7c8d36,
0x6dc7b0e9e5098af600910501100305bfc7709800046660e8c86de40912c20b6098c6002754358050,
0x340141ec469024471c2d0d231c08289e014001af7a28d7893a050009501b046263acaa911604e544,
0x99e74b94d7b58219a5041a35c79ee09800beefe7b81bc730c41826002262a9604e54428cdd8c055,
0x2354357846825c7c84264e4391426cb34178d83b57d362852642635c79ee09800374df4db377ab35,
0x2c9cb13a305426c05ca08d8d0154c749a94b24fd6dd6563726760460032d641b790244b082c0b49d,
0x4184600244b082d802cd0ecec8c19b319d3a506d000af6006d442446dc6600305beefe6a81bc1eff,
0xd80c81994358050384aa8f580ac4ad1b5b7596c9328d07a9f45c17846dc546932791eda3e8304a50,
0x57a6a50450384aa8f5137c9ec0e55060360550a3bede2a39c835a939420504965b2414000f3119c7,
0x9983a321b790244b082d826318014358050384aa89acdb889d3b0ca66c0b00014099af795e811944,
0x912c26ec2d8243489a005b543cb9552989d2799b7700d000134f03702d5b6a6629900d6155504414,
0x253a820884d86050002d10c94ea061a0804c007a9f45e19f48061584110005d24e660e8c86de40,
0x2b526550a3789eba3b696dd65622c6d86350ec9a3b2306a95016a6a9b2fc044cf04c1471b7022411,
0xd2cc389841b48f1050008c2c4138130013c0e1e5bfb0671f603206650d60d25088996d3f55529ab1,
0x1175dc182d9128e1001400038501593c89609800299068f6350b0131b143501e57bb5d1997ac7891,
0x8f59c6ec3a0014457b491b230670dc0dc00554a60523d5115e9a941422261b0f28c1e60e5ef8d462,
0xe943501e57bb5d71c665e94ed2cc317221a3dbb7899c625a0368b821539a3874034001b2300f4dc,
0x71c665e97353b4b172018868e624349118e044006a5b399250951a5035e804549d44260503741a35,
0x44000446c3c8478c1e50f4dc8f75d671c863a4493f690d2267c9ec789540440050d40579e52235d,
0x4f15b695add38637958bc180d001a8525b21766494254d45e8694264d53d0455599df279a56d75c8,
0x2f2b6bf2c036626a5a84f15b0e1a56b74eb56fa18cff7956fc1afdc1de8018af3554302c0003411,
0x1b1439a60209800045af6ca509528b5ede87892c796fe1304b670140032b0d411001a96a15b03400,
0x942548869b3282566cf3e023607417bf31272a0a9281d0015b4d53d6e01409b5165809caf2c05000,
0x796fe71c4b622a31b030d2e210440009988d44e050d603c8e1bcc1dcaf2c074006172d6ed586bdb2,
0x6ce5095351bf9e871e5580202b2560328e1d258907400074116bdb294254a2c425ec48899e87892c,
0xd5412bf307a3c27916769d017b64ec66cc11eae167839898241d8240017b0944bbf188168260032c,
0x35d542d6cd0acecb619b3d035000c1809a1b85ef67b806763635c8b55026001c8505cb3cc269401b,
0x780380dc4809626c35aa8ba5386c24000977bd269a8d70e0000d66a675f6679543b0b5b34370020a,
0x6c3700113d82af09305beefe7b81bd5412c1effa3e4572de25053a33c8fcd739ce826622142b1c0,
0x170553428f4e9e209000615bb562214e69b3282450c3762202d2f6006c8a09000850ded817b9408a,
0x9558d38ccd10a76a8f550c2210dc0071c8ac16fb1e2a1148a0542f40dc007a024385392f160511b8,
0xdd856ed588869b1a86e049cb2be8ebf0250c98db321420038000e14e4bc6e055808c3170d020837,
0x1b80302851506f2b35ef3b30d2b8d75503b0003a6221438e550e800808c3956763343a00143578f3
]

private def ch_0_2 : List Nat := [
0x3cdcb66efc3b023b180a0014172305bec0302851bbacd7bcec0d59b6740a0017b096352904bbf305,
0xd5412a383a028c1b85a10e435505c8c16fbbfcb17ba55abc26028003cdcb67afc1e835001880ec0a,
0x74006bde5074249528ca401b12a2678816c1c3844c0a3849b581440dc0a001856ed5888539a6cca,
0x64dee1ea35028000e4948982400214378c31c17b21650899c77481b49d5e7bb0c64f1c42550106ee,
0x8b91f05c00cad90cb5bbd47520740002b2b641842107bcb5bb4e7511f2213841d50dd230501b8424,
0xa39aaa3c230cae17bc17db8247933779f50cd417000cf650b378024000172a4cfc4994829c0782cc,
0x143580e1615bb56221d4a48a6cca621c744dca77127bcd9b3cf808d941d3efc09c259427889812,
0x9883d0fa308c4140453c02a66075af0916005ce1cb1b394254d474980189b24ca028008520262024,
0x34006718937a01216269be8e0c1e978c744b5e644efe7225eae8fc02c006980b8f2416df4e6940d,
0x72ac402c0002c0d02c003803d8c102044005566f7a5e34b5e636d13bf885899c8a3830ae8a33f25e,
0x50008c6326003e8f64113c2d911026e05e6700d000243245c30e69886c9a3c2c0464102d8e919d2,
0x804c09bc5b78de6bfb53c1a3672162b481421626a383010474c9d053f31fae85572ac4050000f179,
0x7a5e379afed4f06720159581774a603367414eba0c2262447d97814002c4451ca8f8170019c6244f,
0x8db17d4c0d00351034243245c02e69886c9a3d593c82c046419ac1463a46749cab100b000145566f,
0xf8425ec488c2318a226080c9cb999036ed93003c144c71d5900c006615536c7e4f559bf89b2bd79,
0x3cc0d678fc41e2600c00419ef8d40d0023d884e00f43e8c231294c96272e02c0002dba8f6213803d,
0x69db000de8495e2a3f69a2db802c2c6eb51172316002d1af6713efe6710f2bc5955450271597a656,
0x3940b00306c1c1b02800004028721d88b4801328ca5bd028564d138caf2c6a1b298a649425469557,
0x7a254a42fa3ae868981607c2110e74b503f03400611acbe80a7954b7a0b96e19c5545099d44799cb,
0x99de8554b96e01e624140014721d22cac05789e8a40110004f02db5b2ec1b61b751c873472b015ac,
0x899f27ad9302c006b1afbe80a7954b7a0b9a41b878989341e479df453c150032b6b2fa029e57994b,
0xc9593e02347b80d0002c0341105009054d81ee4499ce5b2dcb6d40b8447072930c88a806e505bc34,
0x52de5bf5678d9c871d63af2110440036267395cb510506458513d8e91011b2e112547052d6f751f2,
0x2e5b57a35152e0079655bf5c704400035acbe8140454721c0d00155140e5511cb050006158e2e5e8,
0x1a5f2a41e278d512bd4b4a1f11a19e02c002e4117a14705c006e18916e67806c60ac6405400b0acb,
0x799cbbf707959c71a5f252d9e3f80d0000b0372bcb0056b2fa05c155545099d44799cbbf707958ba,
0xbe6f03500d0020005d4717c17001304a04f2bef9bf5e607400835fdbe6747996705c005545099d44,
0x4ba0f05c0051c8705400caf2c6b2fa03415912c2b2cb93a2260d9b512a28a47510a41d05e6d029e6,
0x1173f67854cf8f7d0743d1345d1b4761c7f655c1478867f1f920d2f84017001882b0da701f8a0637,
0x819f2a78a933d5dcd739ceb3c05d4b4a0fec82008358805c0005dcf9da722f853369f84c2e46687d,
0x2e4e80c626a444a0d2289401705c00802116201d0002c0b41b02a31230289e2348d5cb2ae4fb6a0a,
0x63a44b0acb6d4150766d05cd8cb59199ce5d444f72d302a3225bc1b941f20d22664c6f024006b2fa,
0x4028721d88b4801328ca5bd00da4986649a1a96a34c0223d905354f5a702c9e729d40340905185,
0x3969f828a2aa4103c6260d2782172036815001d57399b0500069cd2034003632d3972e7559b02c00,
0x331fe072319d81004c006dac17340b6b2fa0840d59148699af3fecb6dd888466d0b00ab602d8c414,
0x52c572da8e1287d40e318ca348d43c09e7205c00aa2a904a3107017001966204f5c9cb04ea8396a9,
0xa81c04e6d8441d622c8734130002c0281305c13001b56decb07000736c8b481772dd55c99e1ccfe,
0x36dc87be348d6fd09c189ca8d740d07933779f50cd4170001c07588b21cd05c005914836523699af,
0x620146d6c1090007345fb22723000e3428d2a41e0026d01c1751ef53fa2c679f228dec8994cc644a,
0x6bc572d82a67873a384a1f5038c6328d2350f0279c813000fe678a33fcfb8994c128db4001e07800,
0x5585140136400b6d5cdb0413001acbe81369e12395cb755724c44f05c2c02824736c80794752d6f,
0x9000641b5072c151dcd7c47064ca30aab553015b602c0ce3501def05c000d209ae0150009e729d4,
0x64000b01bb630d0d2263ec1b00033b603489841b504911686ae0d10980067b2528def8d4150ced8,
0x40027002fdc1dc85a54c2bc2a5c99e1a024001e55a4247bf0d1a12878a90066c60380f8c8f189a78,
0x3a8e1706b8c42800289a19e212630096d2738d0209f479d4f0a40048ab878845a26d40c4280004a,
0x4a1e2a4018b180e03e329d4cd9e2260801f106d2038000cc2789830104280a431b0517b50f1b1845,
0x7c5e8950b93c0247940f6780e7500e0002a3ee2612827a182c0bb1903c00678e68d8288d70d1a172,
0xb18c1076308c98d124450ce8609e260c68eb04103c41e001d4736c8077250b00a079e552c1800147,
0xc342505c0005dacbe80e6bc1c0601e090fe1c655b201d038007954b7c5e803e90679e24a0683b30d,
0x73972b484d1a2300970d06000071886584f845ce5cac1db44d8c031636557c5e803e86678431a2d2,
0xc66d80b00b001acbe81751df17a2540900f3c19e750186d4268d6c106c2101c1903c006219613c98,
0x400f0032d641844280e001a703612395cb755310380f6400b6d41c751471c1f13999328c2aad415,
0x13d30304e28c015000e572c0fbf707720685a5722bc0f001e54a068306308cb0d1143309e26a38f1,
0x8a0f512a26d5c06112313c6fda381001800395cb0530d1a015000153940f7559e03c00456068a2a3,
0x7406729d473414620e513d1581930a15e2018009558d7c5e8a41e203d8813d30136d40ce3505515,
0x12b578c6bf73ad2094128d68e11018001305c9e272c4ea40e57a11552e773680f001b6b06cb45ec6,
0x7afd0916c721ee5a417001886584f8440fdb44d8c255635f17a25406115395cb7541703c008a277,
0x75424679e552de839a36a415f78ac64a01d30630634dc0c2a3064003f871956c807418000e572dd5,
0x5dca0654b4a1e878a900180071de5bf419000174562812a2606019afebe13c30a8e8578817001cb,
0xc1c22a381006a3103c007281952d287a1e2a400b0005002d64520d948da60700e6b1afbe8ff0180f,
0xe5054140cc98b50150012303c3409eab0ce060540f00226afc413c41445ed4398688dac60ce35,
0xaf44a8a1cb75414739294ec68c1de505ccf57735ce73a2b1c07e27a4ba3783c0f001f4791e753c17,
0xbf41500278898f10c022aae8e170150018813e119558d7c5e8a41e24c04d03c1582ad8aac3081a26,
0x306308c8dcaf1c8bf410a38221163504000b602bb181d9558d7a0338d690788158c8c14c128794af,
0x39ac6befa3fc2102c0f05410128343ad8d7a211ac40200226104f145ec6074bf955697a29078928,
0xa1c87622d2004ca3296f40369261992686a5a8d30088f64102413019856d80db0564521a6072cb,
0x16ac8c1cf1794585a406002c1040210543403800076115b6c6b21b645c2b0404309eb17a00600001,
0x849158a2433d6a37575767af72640e000069558d7a2907880e6d8316259ca184f12a264c04d8c0c1,
0x4c1e52befd03c0048d31035cbae8130004a0d28605431040000c01f038078941675674678e603c00,
0x52d6f955e53fc1d846fdc1ec6ac4af8b04aafc5a72d72040007a254a41e2042260c01378cfb03d28,
0x2103c0f0018d07611b1ac80ac2109e261041f45c2f04ea378cfb456be01dd50599e9d0e605400,
0xc6861284389ad20c00c04de33ec17038c14fe3001e259d5691382c742df018004a130794afbf417,
0x4de33ec078942c059cb756df678cb39a74038006981c0441801850041e8952907881503ec8b05b6,
0x3e2578c13af4300400072dd54c59e78ce601c2c0582789a7407c0f002c10c6861284389ad20c00c,
0x8c8238d44332c22b4a760300e0002103c10af810000ff53256721cbbf531798fb8980709c2c04400,
0x84a5f8960978ebdab030040007380f62612040006705084b33cc87c04410b22c103831636b5a1a02,
0x51da7035f17a254a41e205d2213c0e6d6c10841314189af1ce0180004072045898481300010af2be,
0x29e9acaae12a260bc0a00254a184a8982fabaa439e0d9b40a059e69d12933a323300a0009e01964,
0x845e99b64f0b1cbbe00e000fe17d9e3fd48531a72c2c8bf4c02de76a3c53038007546093e8f78c53,
0x4822a380e000506259c13d300280ea184a8986f678ff5214c69cb0b22fd1d0b7a380a0000e51d6f,
0x4c002488e24137054005f183194674456b04c006259c13d7272e4f78d2369ec830a308ca7512635,
0x64004c6f878c180023b87dcc05c006fdc168c1600015434791d48152815000130557e1e4752054a,
0x4a8e04c150581706e2f9f28477c12002048310d06c009b6f50741a000ff04548848110024348de3,
0x2da8e03000679d5065a78489ab22569722527e3678d31ab04e1a630c1c25309e65a5cf9d81a0b631,
0x9b6700b212be24372c0e00254a2a90a184a10e26b482f0300e044123f8fa51d4b4c1a671ec8bf473,
0x4c572678bb3fe8f5201878e120b00701c0004a12522437a41300256895e90480051d6f699e9b201d,
0xbe806729d47340bb05b66d4310280c01d896704f5c9cb04a4f7a54869e01b20060000e3f81372dd5,
0x1b516981c01c000061c87622d2004ca3296f40369261992686a5a8d30088f64102402caf2c015ad,
0xb02b0300b7895113c100280027af57500c00027b52261040a00001d2004ca3296f40369002caf2c,
0x2402caf2c015adbe806d472e6d6c1084075914769c0d3facb624508481289654a401178d311380a,
0x1421202814750d3952900440f004000061c87622d2004ca3296f40369261992686a5a8d30088f641,
0x69261992686a5a8d30088f64102402caf2c015adbe806d472e6d730b042101d6451da7034feb2d89,
0x61c87622d2004ca3296f403
]

private def chunks_0 : List Nat := List.flatten [ch_0_0, ch_0_1, ch_0_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_0_ok :
    checkRef 4 10 1023 31 1229 81 0x400000000001b7800000000017ff000000000037fe000000082002002082000080000000000266660000060444640800000000400060460000000000000004380028900e40b0000000000010000010000000000000000000008cc0000000ccc8000804080000888000000c0000000000c880800080080088800000108d0420087a082c422f801820020000800020000020000000001d801380000018001980111088080018303100190319918098022853c4000000000000000000000000000003000000000100001000000101110020002000010011002c00942000208000198001a7930041040073175d0000000000ccccc93cd8000000001880018840400000000000000821020000000006260062900604040cc80010208200200f7ff47b37069a20029dddddc0020000023ffcdcedd00800000b7ddcdddfcccc0004403141259649048208220bfe6ccc08018008925944325104b649649259640407ffbffffffbb8000000000000000000000000000800000000000000000000000000000000000000000000000020000000000021200000000800820841a20800002000060c6888ccc8accc9c9ddddc01c4c0cccd8dc100001000ccddccc808cd00c00000dc00c01000ee88cc0c94880c40ec30320999b0120aadf8accc9df2d1085cd0d124ccc0c003fffffd7757fffffffff03
      ((Nat.shiftLeft 1 122, 0) :: (Nat.shiftLeft 1 132, 0) :: F_0) chunks_0 = true := by
  decide +kernel

private def ch_1_0 : List Nat := [
0x2008099d808001283683836001da745c956ec6001ad6e1aa516c50018b6a289b10001002e83ac3,
0x2064d18b6a18fa2ac90019d63a046b9b44258b6a28ab2000852c46ae08b100080ac67b1ed676c7,
0xb29957ee600fe0e0b6cb002b45baca0019b67919b2400b101cb259db21ee81090130296d06e8aac8,
0x9281589a35716cd001515a987689f984ddc74d5ab30006c1b66e92b6e8006758e811b4821b180ec9,
0xae2b6a5957b361407063a892345c6034e754201969e4bb3800079ada890b48c1869ccf9d51a0657c,
0x23c8a8fad10022589828b40007387c912cf001b46c6038168da199a0d8df7baca829ae649bab31aa,
0x5f0c869e75b3d53715cb7e5a3b40abb4dfbb48282f6d168c000fc3d842d3002278e1d6b48005962a,
0x7588a7c5a30004c0a44809622094007bacf6b5a368c0042d236c06355ecf001b655c6334d17a5d08,
0x1fb9803f8382db4400aed6fa5c006aab8adacf68db67095718cd345e974217c32275b4ed22f63e,
0x6cd0bb54005a551ad9a1aea13a5d877e5dc74d5ab50006d969545bfad894ae91746abb34cf95bc94,
0x66a0381cdf8481ca8a8a095ee68ed165894b5569546d46fda148e1333d1a5ddf9771d356894001b0,
0x83a69026d60017662534b50006758eb2ad1656ce002c6b22b1acecb8193462d9e63e90b3a0483168,
0x8ee2e6bad7002d446d18658bdaf5658fabe3ed834c513302d700217869995ea137e5dc569d31d874,
0xb59765dd8a626097e5dc569d31da118383f101fb7f6d272ed7676ce6559e7fab447119b2cbe5adda,
0x869995ea097d9d6b6000546b6aead7131f1b6217869995ea137d9d6b5c005dd8a825f675ad8001ee,
0x1da309e9b6c00795ef6bada001f1b62d8001b07b84c7c6d8afd4fb02c154152578ebb6400b6217,
0x546b5abaafaced8131eeb597762a097e5dcb69a0b5ed7001f8b6de4599e279de96d2da001f8b69f8,
0xb68006b9b46c5092380080e05b26ca655fb9808e201582000063acb87576b640042d2333cc646ad9,
0x53c00afd4fb02c154152578eb3ac005dadab68006b9b46e9ba0019571a60b46185e5105e25e9882c,
0x5f5c792a739c8135480047e821c81a3264b92920078a58911d31552001b57012c54000681766312f,
0x948e8ba020012247d9371e720480d896c00017d0691fa09b5afc005f5c792a739c8135780069d52,
0x472de00219aa1b5b7400078429042b0bc309d2dc001ad92da743ac036a8e808cd35a07b04007f602,
0x336df7fc120526f888c9131207e580b7c007281504d1c88a6f659fb130c912e05968dbb7c00298a8,
0x47db5298a85490d1a9520011045993b7aa871edf7f5ca04d1c9bd967ec3d836100b008982df0003e,
0x9c80d54400544eb3ac00ad555584e95840057ac0b00006c1a792e4a07adf64552882a86d6df0015e,
0x36a85b9000b01c71c95189ac0001a96ca86b8c000f449842e20010c801a5b84004152c3cee00015e,
0x50cedb940057ac05441204dfb69e4942d05438ac54e316120d8465e11c0674e98b94004411f5ed76,
0x2dc003218281e2498ccd0e5f19e00bb98007e2c16759746ec1002d555c65b9614a44a66a90d42d1a,
0xb04b761111322e681e8b33678b9eb0ac6b2ad0e72b8ab4f8ab0009b261214553e3c2e700211914b7,
0x9e251261004447924ab00025b95b66b61455e4b072c0544128621b195a766108439aa2b1538c580,
0x89a25050ab0017f1b2122dc00489b51c8daa1576ad4eb2adee09427a4cab000ab8168ea4c267ec21,
0x9918f35c091ad0d28a49130de1bdf1815ff10c269b631001c79ce72728b72ad93b0212850277b821,
0x3ac1e585b992c6569d28659fb12df1904430ae63ac00084a14a441e81da966e195d97886a1da1671,
0x86d07072141aa91079ad891aa42d236c0c655eb0002310721b662206a5b56bdb2b8e05aa28e632b5,
0x6d4da392855da196799886c1c8483612a11839830b67fb0000ac1226d47236a855dab53ae1967998,
0x9d2b000212852910d84a8460e07a076a58366e208642d5da1d63e7f1bcde7f5ff8143e0a222b0400,
0x6a90b69e488c4d84290729a31001795da1ab0000ac1ee132c048993b041c86d98aa01e9042b0bc38,
0x69e48928d8b05a928a194359eb9400429076d59e866c1000abac17f2de12852919c86bb02b53adad,
0x6d8d355ee6001ad42da79224a2881f7f50d0546a89ae60017f2dec084a14ad4eb9c9ad6a86b71d0b,
0x1ae939c826ba4008524b05da714d0842e246d8d355ee8001936a6196799b80e0736ee692da74210b,
0x2b53adaab9ac1489b51c8da8668f6621bba1ad1a60742da79281b7f675046d37ee261a9ee92025,
0x4367f35c537bac37f6d081425ba80028a491306f379fd7fe038143e0a222bac0092a48288d7436ea,
0x546ed001765e264bb000ba5765e21786a1d976859c6646618f604da0260e1ad2264da98802dbaaeb,
0x340de45bbc0012c4791eed002ed7baee4359689421546125440035dc4a3ed0bb8000a42784a26,
0xa3d0b389ad436f0bcdee926f1bc8ab0002509e93bcc00bb6ef9f2f20009222df1bc40060c84916f0,
0xee07a0a240e6270f83c8427802551001c72ae739caecad4eba49ca2dd516a99304522929b5369a7,
0x9c998049fba083d836100b00898151000e2bb5fbbc824211819ce729066372812a49aaba21886d98,
0xbc00054501729ff9cd9609107a3c1c86d98584654a108438f754400712f1899518168f08c1c8621b,
0xbc849f278002078903c0e627bd400b70cd81ef400101391ca7f5ff9259619d07584a21a29243865,
0xe44a9b4390001c8621b66161a08654210e6aa8ebd1fd728259e2490261004e6d0f5fb65af50ee41,
0x4210bba21b6d99855e8234ccb891020e5fd1a2491324191c372103d9f039000119244c096f37c693,
0x7c641405d5210387122654605a3c259e27308c39000e20de7f54400546f0712f189a78a4a8f6a8e2,
0x89a227104c7b901b54a855e4a195a74210e335510021492d7f47ee4ad4eb6d472369a70e5ee130e4,
0x94237ba72b55571967869e4a04413a46780010b4150e324cd9ba8366278001fd7fe730f82481423,
0xa49aa42da7928a8405c4898117f41f06e075440007a07545ca405c489a78a39aa0450b929a754400,
0x84ab53ae91361ee6b5aa0d84a8460e42d23614ef5813d619d082678001b51c8daa1576ad4eb6b551,
0x6c10155dc489ae8a46925fc1c86c1e1960766224548c5468c5000117f41f06e07ba00047d045fec0,
0x6d47236951a1576ad4eb6b4c542d056aa91a4a8e5fc1c86c1e81db366157a08c90e40069e4a920a8,
0x9f02a00101712268900f9ce6e04598a0a8305ec31020e90c2a0a8000681c86e82660c5000ab0e678,
0x86c63b3d171f0f15807c002070642a391ca76dee7f6730f80fbba2241c4b66e82b0c4083a6c0b581,
0x758840de2b9f04b9b80034cc84695200063b3d17500f154400391ca7b9fd108d590561210309b02b,
0x6a8e20a87c405c48999303e739caf37baf19b9b655d5154a1b1f00042d2369d801620954dce90244,
0x7142a0000fba2739c8257b858b555373a4374d147e599544008517f47ee4ad4eb6d472368c5a4a8f,
0xb88498428298ad1018c50017f31692a3daa3890b48c2a69d801a6095846386e820646180d5189a35,
0x1b000109f11120e0ca430c1519440067d99469ce001517e65a5f951000891ee51544009c8b7099fb,
0x866b79cab803d7b899c4404e4729db2a1ee7f5ff6c1960428f0925181c3e8884b89c44838356167c,
0x9446c002070668233cc646a24182855da19addc4ae101391ca2a1ee7f6c31020e90c3231800b006c,
0x182074681933e821b0001c86c3181e0628fa1576866b7ae0c503e2671101391ca2a1ee7f5ff6c024,
0x2209fc2d9b8006d6f17ba200d82d9fe510010750ced3180006ec390cc5000da1b1545dac0a1418,
0x66918bdc0080636239a55a2f600282a0ec31020e9fc2dbc000559b5249f1865d5bb8006b1a692e8e,
0xa48d02661b17d18be8008680883a100c83d01a629c5c608c9b966f9001a07e2db791f46eef800197,
0x2af9beadb002b53aeb7ae2fb00176b25195c58c198cca424a0220e840320f406989c608c0f04259,
0x71d5c74983846fa0029ba741cbe4007c6db791f4239e75a1a5901cc56dc3725fd7fc4281c3e89e21,
0x9a19160d6b4e5c6bfc00146fa5653974a11719cf56efe000986a28bbf4007f5ff1981092afc001db,
0xc08007461173d0f478c717c736ae8597674bf4220807741a2431301001f2419abbf700001596065d,
0xad9271945a557070002208226c18000601ea4b050005f1d61bc10007195b745cf847030009925d39,
0x3e10a07c240002006843080019164e6d89821af4003aeb6aeabbaf6be5915d39964002b86e1a7,
0x20679da8bde07c170c001b6b56d5001d27350d7a40079de96d1e7001a573243c2c0075444a770a,
0x6955b9a70b731812901584a4056444838c32e875435d5882a4632bda1964b55b86b5756f5c042f0d,
0xc40007255b8b5cf05503c2f0f0008e6d1ae7c90962da8a1b0e001a8c1607332f77f5f57c9c9b19ae,
0x1b54898c6ca86c4c0040d1ec2ca4c48008621aa241cb528a63f110000ba417926d1051d8324959,
0xc60005b97171f1387317001ab2820143f14c0f160002b0be74c54000183d98b140018c45922b9ee7,
0x8411c435d835deeaa04c907150e31b001b26be057b82813222c6800852410704ba6f190002812e22,
0xb511c791db244be7b9e7aa1f8c7241108417f637725a8b2ab3c7400c56c60c1fdc70009c68c02451,
0x7e1af49b1e6a1a58de4bb4c3f83a6b9882e03e618a1c9c7c00562b3746ca985c9c78008621bc6d76,
0x9d0d70031dc7e1a9c68c024518391c4342d35dee132410cc389d31d00176b511c79051244be7b9e7,
0x8dda83326b0664f9348cc8000905f50dcb29d31f0021a9c68c024518391c4342d35dee132410cc38,
0x7f720b1b1b000d75dad4471e4144912f9ee79df86bd266bb20b1ac37f72100211985c956dcfc7c4b,
0x9a0339064c131ee0c71d0031dc861886f1b65d767911c79c5176c912f9eeaa1f86bcc7499f56b842,
0x31b5656560e0f8465ec7576b511c792fa20dee79da87e2c67f43e0ba1b8dea8c704b9071b0028c,
0x48978631b280e0566f1bc82d49c71d14183525591471b003207690c751f1131ee7e320001ed79f20,
0xb27220010c8031d752046d1ae7ba0a132410e315c84007c44c7b9ae8f22e12f0989f1d003136d51f,
0x60d59145d89bb240018c62d41c8c007b60679d8bb521765e046c603a1a8c6a2b35607d97590b2998,
0x56451761498826e0bac67f42e0018360668c9c004411c87178be9db9795960f26001906456ec9400,
0x1626c1ee0d84a8460e60c7f5815f00154aed5f554ea5500047e788517f9e0005e2710260e84327,
0x6e5a951b2a002c3b19fdca4000b02d83a75103280017f84a14a45ad6aae542d235595f3a8e9556e5,
0x18e1257c003a8e9554ea00157588eacb0000d82580eab66eab002cf11212cac00170677f467001ac,
0x7f72e072926a90bb3dee69eab5795e00212a44367b9aa6c10bcb80007063a49236ab2d001054815f,
0x5f6e557a312aee9a495e001566621bcb1b63a95e84583582beaf15557f2d74184a46096a95e002c3,
0x354d652cd50010b48ecfcb5ee601575544c7c609759c58ead012193a4d433823100292a441c57c00,
0x50ccf55d556c0e07ba05a3c257fc5a354005fc1ca3e316d9ad55c634e94066e0734d0869e4b18675,
0x468c664e267110d289ca391fd7b840b0e0e0ca4335800660ea86d5f6a8d584a146b46981d0b48d9b,
0x83b281fe74581811b0009e1b53687235561864391f1ad0aa12a45aa42d2369cd686dce1b02a000cf,
0x6d95f6a90b48db07b84c7c46ccb5805560975a3a122038159b0f9439d46d7eed30a80084b2e8444a,
0x92e4a170a27fe92052268d5c53540055d61b246780e4a6cda742c6c0017b6455e0a956cb1983aa1b,
0x171ca92a1c698d6001a792e4ac160719c5c7f5ff0f99c5581488adf7b84c3580042d23739a7601ea,
0x816f260dd2844e0001aaa486543af43ddfd4a1ca69a1c380001b0d56aa92194d64150e3cef47f528,
0x3551c659ff8941571635354005fd105f4d66d9ad55e4b69ce05490881c6566e92559a9b9aeb76cdb,
0x488a64e8005d98f8754000225715538d4740a5ee975b05d9f9558a5afe4a4e800441165f59392a4b,
0x1957f601ce46a09355916613a319435d98ca20c6002b5adc2aae543001967fd40ad5564eabf64e4b,
0x5fc6386d10458605f5786311a92a4b194a5c1607a291466d8f32d1c988a8beaa835400a4a9157e1b,
0xf662bea1c6e4e854d8ab604c7b9f96c0e8001c53a2265394d2c0e80011a450cf32ea8989c74e800,
0x11c46593632895e5105f57892867170a87f5ff07c6881c3e4e8605f21786e0933c4083a10b4876,
0x1538d47861a0e980083a000abaafac6b2ad0e7356143a19663ed18621b5e4604591a63065a28d5,
0x3a0df3e605a1d30095b27b80884219363147290171cf90011045add5f59372a4a054e83a45d4e0e8,
0x8391a1d86054e753a6c38456061583440e80021886c60468653e57f4417d92f053a0e80021285305,
0x7b93a002268d5c54c0005f64a171fd102c383a111d98354d603a4f90019e659fb7fd563a0cf0fed3,
0x2094c14e000605f21b8246384a143e5104c05e410ef4e95658ac9346037f5b07b82552c00384d8,
0x2dce14e9ee6c12e5f64a171fd7fc687e51432e6f2a9536198483d2e001042a05e9294e5f9884b92e,
0x19c5c2a1fdc1607aa03e1a1c74527332c0e9be2653a2260212131ee084c60017f84a14c160766d56,
0x85ee3a000b883d81610918257b844354003197b356b53a11c4659352d1a33d9f86d2e4417d92a4b,
0x7ed7d55a19354b771e6f35400441165f5936a64a92e1c289c7471967edff8941553980848d59bc27,
0x1268712400b24ea81c421a5f14113d7117e88df621469000d57294b0021e8659e4b8004711367996,
0x9297d1a5562dce14e9ee4105e539883aa0e111f110b0981e27064499bc101240061586580ea00008,
0x4711934561558c6385ee2883290c5e0021886dce3a1795feb584a14ca92e52dfd7fd964711964ca2,
0xc532a71d2e178007285c4ba4a6b1b9ca97d5193d319935f957539b07b8291a4007f5ff102c383996,
0x48d0b1784955d556c1ee3a44a839851fd601240031849124001786947113679967ed61b443f840c6,
0x5f5041fc007f5ff3359647514470cb385ee9bdb02a9f954d883aa0f6106900157585b380ec917800,
0x580e93540086f0518207b259c558b71a47f470d537e056b1b2095ee428d81a4004e9ca1712e929ac,
0x6591c4647f3dd5658ac980db33a0001a4d5838400fc4a7f5fb7b9966c11c1fd56cb069001851d953,
0x86f0581ec9671567cd885f8ea83a0f9284a7b984361604b1832a1131a40033cd58390e1003f7f5fb,
0x7407f0021bc1607b259c32556854b79bdc854dd083e110d9d37b8329097e7e5f36c0e800069414e8,
0x1240055ac9cb2036cce1000e11fd3a7b9fd7fc40b0e0e8459661432466432a01f81d04670f385560,
0x4bac16c869000496aa9117869480e83847f47113658df7edff816d10fe10095eec50d871d2eb05b2,
0x855d9741c85753d001a467d283a0004bac15407f0011c44d9637dfb7fe05b443f840257bb14361c7,
0x729c77fdb565a779f27601806000694e87f76dca7f5ff102c383a10845966142d465509de7cc50e8,
0x72a611e0004f61bc146081d9c326157ce6f7218854dd08360f845850d9d37b90e4e0d81e07f4b1db,
0x18781a4d58393a101fd1fdca018008621bc1607671f3620ea83a0f128097b984361601fd8344dd2,
0x14c00125fd3346880cdb37a491a4007286f7ba1c1fdaf124005fe128504969d0b415aa178e1a44b7,
0x843141d86b54e483a4325824260c530010e1a51c659fb7fed18943f83a10c507671d531fc5d14e4a,
0x6d6264b9c71e196471ca9cc0c92a4b2a0b7001fbb443f843141e00033c5369cf9471967eed10fe0e,
0x888cb131ee9bc2119c00600d603a22131ee7e5b02dc0057cb73546314e1214c00481483ccd500072,
0x81626379ee08449001a792a4b170677f5ff2a30581c6865aa86703e71e732de12a44600391d45226,
0x1e6b1a40009c217b86700067414491a5ff4399f194cb7ce92602128530581ec9b75c79ce6f03826,
0x671a5ee1a92c1fd2938a0571cdb9be493260729614c14690004c0944a0a60384286888c90f805,
0x71c7f9bc1319e12124000f60d8402c022601fc00414f31a612601f36719967e03474db094a592469,
0x4b86071e91a4869470d612400658a67ec7f92e6f03469000494719e659fb7fe251a5a792a4bc16dd,
0x81e92b2465b750e71ccd7f5ca471967ee251fc0d9bc7200133444f31a40012520354f31c9b54ce26,
0x1be20925b2814dc2dc004719e659fb8947f0366f71c6b882dd6e4414e241297159243829400180c8,
0x600a52dce0058d671dca7f67303223670cd7c0490021c6e5b280d36b24d3b74d60019e659ff7285c,
0x7c00d030cd7f6721706f1ae491c80071dca7f67303223670cd7c0720021886c496b61492da71c869,
0x8524b18c1769c691817c1c9967ec78b4dc79d61c6ca03670cd7c0490011c1ca1c6c9a680e053a2d0,
0x92dad520c61780042d086d9ad33e4b45da61817c4a67582c8972c3e8a453001aa178e11255f14dad,
0xa4add0340c9c86b14c6f7f5ff0743e0a2498884c14c001706f9246f0011c659fb7fed314c53001a7,
0x21c6e5a914d565899e6d91c48d0b1b1a731853001b56ca03816c9b41611790b421ad8506534e4b,
0x7c0681540033ec38451760c5557da9bacdbbca05154001540c5f22f1540069e4a92ca26b5233185e,
0x17800729db7f5ff9cd961790b421ad8519f34e0792ec9558558621b3800c182d08151736cde60249,
0x851ad01800441165f5931245371c5e6591c155571b1b6124007edff894788607f9bc67848130364a,
0x15400288a8488530021e71ddb98a67979830b27c0f6d38421802449002b5becebadeb9550495fc06,
0x4659663ed11b00087849728490019e6598f17ad1a29c72981eaa06b0003e1220319c00ad6b757ab9,
0x55db97018768a137e5cb772291c8001bc4691c6f0005c16d377e18916c00c240b9ac6f00218a258c,
0x81d9c940cd9aca51409b279f54c5892dc00b85f8192022940073a5084dcb772295e97745c7800173,
0x1c87869c654210ebd26b2940b1409b279f54c58916c003ac782dc4102e079ad9cbd2501e0009042f,
0x10040018eb506f0019e6598f7edff8745eb46608621b71c7f871a9c4e8ba1a8a095eeb545b9246f,
0x1e1c97fda57c92627059a28c6001ef795a52dc001409e7d4a500004791da1e000239b85d472001e7,
0x125a969a8b318d6b8534b5126642716949f99050279ed47b0316c0063a1da298928d3135800010b7,
0x8768ab501e81d957fec9b45caaa0a00018e1be1a4d2889c4a026d47280008524b5fd1664d8c16d1c,
0xb501e81d957fec9b45caaa0d8001795fe181b0d647119125a91b0006598fb44d60011c125a96b0a0,
0xa03618e1be17b853443200c1607929976aec9171fdc760a5c43e751b1239ee8e44c280008768a,
0x7d5f2130427ba076948eb264a5c466124002ddef7964a70dab171fd07e070fa21751f5131ee7e05c,
0x170005f57816c6c45993630496586b179a971e1c12400470496a7136b2862800417078769c97f5ab,
0x9858514559280006a4a2879ca76dfdb0c4083a61c2d8502df15c1d41ac001e1da727296adf59840b,
0x36078769a88a06b001e56ada88d0297b9f836000171ef795c38986b280297b9f81ac007f6c31020e,
0x8169b6c86b000d87bde56a228751f1131ee7e0d800078769a88a0d80006bad2b2280af97d85564be,
0xa1e5f73c37615709a851380007b9f83780064c6b8517f070a02bdca97e1e615592f8d8725ef70ed0,
0x4249c38400381c9172142817f380007bde56a0de131f1751f524dab85134449159041c270570e211,
0x131f17515b7d5cc24dab911120e21173c6b0007876b296a16b56cbe30051838d89842d0466ac2d06,
0x24ce00006ba1a895fc1c2828a094de1e1daca5c98455b73f1224c9c4d06b0006b380e12ddef794de,
0x794de131f1751f524dab8511b9057f0709c0e0a0a1c250de8d9a84a83851615591ac003e8f645521,
0x131f1751f56ae4b9057d0e21160d592f851984250a603a1a220640f988e1001798621aa406b381ef,
0x7d5a570c4281ec906ea8929b50400fa6ed03a80090622c72070f8e90004c0e2413a0002ddef794de,
0x80e746c831aa8440ca0e3e400725fd7fe6199ec386cea6acfd3cc42c72413e40081ea8b24f3001f2,
0x784fe871a93e55b7461198583564be3619304564c2db86a9097d1256d1ab69df792e4303e620642c,
0x419f47dd2569e4b90c0f988190b20381e746c8d20c571aa886840444a400ac9a9ad21e5addb4a400,
0x2daa84cc008466160c515652e0015b7461160dcfc49b44a726565db2f8513626164c115930b6e1aa,
0xa6d71696fc4e800108c3aa138001934cd59590516e1aa99c0f92da569d254cc0060c7a9780f9171c,
0x41a542c0323a69d109b5aa0ea001a570e4bb4205041b2a6d3d00051222673a9383a4282c134c6d06,
0x879dbbe95c979833a800c992eb0dd13a21b7bb0e3a9db749593a8004cd3a565831ea0f979c63a93d,
0xadc06ae5540a9ca7fd964cc0086a1dc200884271c509bbe9c64e529002144a5c97f5ff3a9a95f45b,
0x4e9ef794de6ac4c7c5f57505300195b851b43200929976417dc765db91d4605715c07d4e800ad4eb,
0x6a14114c002dcde92c4c3a17d90661c543381c0983a6c9d01b065910b64357282735a941d4800053,
0xdd3a001fd7fc5357e92a468804859b8600c8cdec804c7d5ab92c1006a6f14c0014d486553a800a2,
0xb42ca0853001ca571d2606119a674975830260e0b42c47e826b13a3798e6411b520001302581641,
0x6325e385836815c124530017b5d94085e1a876856614814da039de5571b774981846619d1830260e,
0x876699d1980260e0b42ca09487bde5379b7131f15add414c006818e5b91b65d4800053441165e2fa,
0x846619d1830249bb9e0e0b42ca22826a1a94f950002b45ad4b00053ad15c74a1160d105d98185e1a,
0x14c00440495e2fa5725e60d5d0017b5da17869985415c5c191746119ce6573efa26d395400074981,
0xbc4290529001218ddabc243e81e410bd3300133abaafac853769e152dc9575765421d4a4788058e,
0x11246dc6c0a62540002a4c4890a9001da26ee75aefe725297f662c0a014cda8a19b15c4cc81f05,
0x7044c7c5f575053001295416b5232075c994e52900150641ef794de70c4c7c5d47d5b45c4a931d50,
0x14efbab95974a1160d1047d766061786a1d9a674975980260e8402d0b191a09b54a5a0785ef794de,
0xa800680b77bde53784c7c5d47d55b6ace892e1173d12c7e05095295f52e520004411f3c129001db,
0x8451246dc625e649c662644510b15c9d18152000ad6fb3aeb70197bae5540a9911559e47e19559b5,
0x73d81c4a14564a82a0007f661c26c3881bb41dbe486372655d001487bde53784c7c5d47d5ab4a4e8,
0x660510260e9b9480011047d765021786a1d66148768fd3f8787c9f59c4c3c215d726c68455b9a70b,
0x851f7a2d22bf4bb8a193591b8ae1aa4feb6495806c1fa55dce57800ac9b7ad21c571765021786a71,
0x18d620010ba7dd65840055dfa73960001765021786a71435980249bb9e0e8426e479bb6d1ab7049e,
0x21bca1770000926e10478bc2edfb6d1ab27a1489d96a2d646e2b86a93fad9808f5616d9575821b,
0x2940b628009aa610b26b611887c9f5c4a14c2c4219b0f620006adc1aa02f10a41620001002d83984,
0x47b1284a14695ccc2e89a8415900991120e46237c10418b5a40015e45a1c4718c6f99e63d8858a90,
0x3f92e9c57645a1c631be2f9a49a9880b0889ad480018f3e686095ee691aba2c9c24d18690007c9f5,
0x4184462a59290a39268a03d880003408e0562800695ccc2e40910a4110378165908d88001485658a,
0x55d0fc2c6528df48c13549c44664747e953601c5859a4001888a188003090fa079042f0bc00621f4,
0x249ea41a4002619a93a7b82c5de629adc7101646e2b8ad82f621a86fa86a2a8b9fa7bb549304813,
0x4717686a71025a40021d5d9164718c679a4690007c9f5c4a12695cc131ee11240710006d1ab851a4,
0x631e79a82c98a6b103099ed8804c0d6a249a1a8a08c12895480000927a9079c00565d8841c46918f,
0xb4065a1d880014814da4ac9b75f6b49e55c76210711b46ae1492e476944c7b9f47550d6794063d16,
0x220822408800c184398c310ce447e0005e57fbedf0001785d9107a8006d9b042da4001a703508,
0xa4c407f4258c400130e8906740ce2f000439c0330c64488c0004024a1e150004308a630cc319120b,
0x37e770018c2ee8a8880f9d800441139b1f03f851726905ad8c659199c800441132826c0004a02618,
0x6ca76a2a99a726206607063159067c00203a4c4a0da0e0b66a1451c9dd8c9da8a988199dc0045aa9,
0x45537262bf0006316155af80081ea7c5418906bc001aa06607a9f15905ad06123cb458556ab0018c,
0xb61ada99b5b069caac0048d206ccc955ed8001b5afec10018962d4f53c00791f56d1c15c5681885f,
0x388df42aa66bdad6adf7561cc6edcf90e5969c754156e5f85670e32b740098a66aae8a57ebcaf94f,
0x3e8a57d4faf004791f56d2dda72c142aa66b5ab5a1bb7bdf727acfb555718d9c482a0961d97c000,
0x9dc00876d1a1c289dc25121fd889841001db0e0e8466a4b9834719e659649e6b8ada7c459f0aac24,
0x7c15960e11b0c367f6930967c001d87c18f471192f98c9ddfd4bac37c0000a42580e22a180f06662,
0x84d6472d938a6290008821a6bb7c00ae1aaad95718c6045edd000e222d0ab040060d8583eab0004c,
0x10deca6e60004c888290a1ffb94007e5fa78ae2001a01bee1000ebb316a8452e70187688e660df9,
0x11c879dbbac00b017685e1ac9e71660510260e841d88826eb0ee67f5a063ac7525a8ca606ba400,
0x6559d5baf200004bcaf2002c322218a7579bd0000a4259dec688a867bce1045d456252731cf932f2,
0x2028ba86c39a9acc80bf800130910d8387c6f47f4290960388a8db25935e5ea4429db46f2682d4,
0x2c644ada7fafeb0c888616e5e5934c622c3d5b8a1cf83cb398028815b16c971c800075c4f8430f,
0x7f9934e2220a205239b25c6fe002c6c8112b69febfac3222184e179bf8007b204c388eac480acf2a,
0x7d5ab9043081cf36d4fd5c4cc3aa8aa2c5924d34bc80068189b519dcaafe7f5ffb0c88861955b979,
0x6d506bfab15a2fe0030b19afe002f27bafe012e637a181e2c6745da7f5ff5e55b560887a9104e30e,
0xbf9c1520f3ac71cb7241a8c18bf800c80774d2febf8005baca5c71764ee3362b3c800031e073cccc,
0x9605a74358384a0d400769c9c0d5bbfb2c00179302188382dc80007a91098a6b60c88611387d5b4,
0x7f32c002dac3dcf56f2f001da7255b5baca2ce0e64c448a29db8f13acda8cb80037878cb32c00091,
0xb177c81ea98a6b22184861387c4357bb2c011a0b519dca9770032c68189b51316772f449da7272e,
0xcb000ac71ecb8007d5b42c971906e36aeb3cb0000b2febf80086a715e578442f20021dbca119866a,
0xac5f55a1b4cb000769c956dcfcb2fe9d32c001344c499cc0001cd6eb2993cb04c7bb2ec38d85c713,
0xa431f2650fcc800379ef3844c9dc29095f17515888a8673c1194b3100330cb0de7bce1130917c5d4,
0x5adca00286a255fb555718c601a517ccc0013277096057d64da19b4045aa93e4a11da78dd0b271ad,
0x80e8db24448396e1d73600312c2e14a26e8363350009c24d34cd0005655cac6b4ac9e1001e176dca,
0xc6db2c4e03815ad6aac912ecf8496e89c4483875c6c00a43347c9f5479ae02a27cd6b1acd68ad1b2,
0xcddadb480089f376b61407063a8d175f2e267d08b4ad2002cfcae0e93875cdc007c9f5479ae26568,
0x936ae8b3a9a8c6c00ac6b3ad164ae2b6c6db42c9686cb1380e056aac96916e55e96b484b7c641,
0x2442580df5a1ac96d1a9a71688bdabcd8007bb36cc2d2c3b1b479c483a101d6df5b97164f13362d2,
0x69e43929cc0c40f7d262066036ca9caa88684044ce00042d08708cf67c6545dfaa8d7ccdc00b484c
]

private def ch_1_1 : List Nat := [
0x93a8933c99509066f14200088b7e109ae4d0fc6189e371121227063a2d206b739000116a9a455f37,
0x69d0bb80760028bc649c8dcac00142700d518ccf849361120e5f07654cac651f91d800cdf2bb3d23,
0xb80d56f06333e894d8995f2378fc4b2b0006d1c1ce286c4d5fb5557ce69c0cc312b1ad1d9f1902f8,
0x33a2d34c8a8e08a001c02b1ad8528b07063029fba6c698dc285f0ce8b4d3229286f1fa5b1942b000,
0x34e0794c1903e621d800a1b1357ed555cac2290b515bc228006b614a2c1c18c0a7ee9b45e370a17c,
0x9d26a63f366f9488a2b164d64ae3327bab61d9f27d51e731ae6ecc3228116aa43691a755d0b421ad,
0x42d2369d2855da47b84c9dc2988a4a044ac0006333ea1468604a0006d9ad8501cb76a32b00086f28,
0x3e490d4008a0d86f968cb9b280ccc520002b18f9a82c6126b2b00064eb4362b350800ae1aaad8ac,
0x4e00090e4a7300f7d1f798831066036caaa11032839380019e63e6a0b03598a6b4e1f56d1480458a,
0x4e1f27d5cc130c37ba433cda469d5742d524e0006d13869d0b421b66b5c28515758065602a345c60,
0x5a2df8431b710ac001a950964ae1aaad8ac860355defe9d1388a0d86fb2cb26036c9b15a03500011,
0xb56f255d6024d8048d175497c3ce923f4594d138002114b983cc559724515dd5b8a2f273dbecb330,
0x73cf347b0510614267128dd686f96c001b4239ee7d44c5200056d58385b86ae14b19ff3a28b7b89e,
0x2288a0021886d6cb19fd10a073cec930e9d565832da0f930325b0008452e60dc95655b144be5dcc3,
0x7c9f5131ee37ad55b2e68452e60dc95655b144be8a57730dcfbcab81d91ebfab69d333b48ac6f9bb,
0x2114b983095ee564deb54512fa29726f2ae15bad9cf55c76180ac700694d8cf1a4004a1172b000,
0x99c7224f036f90f4609c28e8a4d8000d8e8a770581ec94a000096c6378ac0015f1a6e6b0dfd09469,
0xa2dabc15683cdc11a40024c9ccd1186f938000ac4a1ee37ad5746cc562b86ae14ada8b4e09e702f2,
0x22800011e4520695e46b8621aa4168280e0094de1a400441782286986d3684583564512faf25dd38,
0x95ee2396cca60467534c896c0022e676d446e1717d6c000512faf25dee14d8008621aa241cb868a,
0xb52019c43d26e811a4008011263a1d6263f001718107a7f6c680a380019d65d348a40057ec37f6c7,
0x7b1ed6756c000696808a5e5105e1365656560e0d8465e5b21b4a1ee8a638239fc7b1c68fec67fd95,
0x6d1b18208e0019d8a617b51ed001da75d00449d47c58985c4c7ba2923a38238005b1da75e3f7b000,
0x238004721e4658ca19b21a48e011da379ef131f175069001a0229365e55944183836117b08e7b604,
0x8a52eb1c008be6a146318395961583442aa00168594919b0004426c861798a400768de7bc4c7c5d4,
0x7fe6119c09840bc8dcd219207a1c190a2629da760013a9de2f9a8bb84231b48009b1ab3a211aa93a,
0x5624a2ddf0001685c4b76ae1492e419d9165e618072870de2f9aa317c2109d8006328ba41a8b49fd,
0x65a796d5f0631b280e05a2f1fb95582de4b0640f989f00011642979860b98401c6101da1e2fc7df0,
0xa18dc93c199dcbb0fa109ac09bf800851f00953a8162fc7e93560df2dd1692d8cb49f0001fd7fc67,
0x7ce32651940018ca4179bf9fd7fe6119d96026109e48cc4db280e0593ee50640f98b1b0002580e05,
0x5f8568ca32000671020e8408c93d94a1c1006a62650000a2e537e129641d1d6435b9a770d0b4157e,
0x4f0001585d4f05d002629d705892326f0853bd20a817e159d68ac85001465d063670859608500105,
0x42a4f964b9838755b9c3174634f123215aa1740055d551b470439a76f24304c5d9985d0006118d20,
0x480850021160d599d9f06ad58731cfc6d165e61835ad1592b86b6b6651fd0942980e05388dc37e12,
0x83a101d56e70e26216629983c4f2be2b557555238dc6d1c1bf528850000f8c8856f13c5d1553bc56,
0x9ec12528000640f988ad002c335ad1071fda1c250a603388dc23e592158cbfa90214004590a5e4b9,
0x174007edff23e0509574002b86b6b6216185e516632fe7f5ff19d96529aa48d616023a21400c4e8a,
0xe1ab9315873085002c744d375e093174363a038849ab56168595cc9318373d74659642164d93c8c,
0x4c0115d00087919630bea41365dc04239e47d5387c0003591964cbeb9574000b76ae4b2dc00844e8,
0x44e295e618869dbc80513020e09429815855d1647c18f9a8363a28d6b58ca69aa42d2369d8092a09,
0x93e5209013999e4001dbc80a0144c08402580e6aa68363a2f46a9ad9ad0b0f1a788a4a0462b00110,
0x561f573db49364f760240d29aaa6666aa2faf9ad48e3200036a354f0108eb19e4561f57bdb4215cf,
0x25792119d6761e1e579000682ce5b200769c97f27600232681895a1376d0901ba2a9d4000108e,
0x419573e10fc7dadb632daf1e4001a0625684dd2f38c9064a2a7b0001e1a0b39ec805e50007879478,
0x1021184222986792f1d8795ec0123223948561f55a1cf7065293d0a294246ee9098a667dc98afad5,
0x6aa6a2969026d0fc7dadba10b929a77940045979aae18070d6b468759028ae2b68ade47f467b0c1d,
0xb95ec001d18458373e4d93cbc760bb7ed96591e50721886d79871c13cc1ec724179400a1e8a0d2e5,
0x215cf93652449d82ec93a4179871c17b01c075fda1e8a046e57940086e9d3cc36c564107b05a1ee8,
0x984291ba2a8ac00072d1b3a874611b0a09038e2a6486e7f6e519dec0000423878561f56d168795ef,
0x681895a1ec861794c63213c908411b2f1fb67595b284f001588ad3776e9d1287e83a32000e326c82,
0x5a1be7902988993795d18458373d64cc84f001efcc485794007f52e0daf4790006798f875e4631e5,
0x79690270a59aa320009926e6a79400ac6b35d17813d1c466eb76c512f98c5dd360108e1e1f5561b4,
0xaa69c5fed5a6564afedda9a32000257253a8155b8bf1f73d0f8c98c45aa95fdd85d174002866a106,
0x7f5ff984512951c44efd67996761839e6325e6e745a8b6a56469db86a9255d000862906118c8bd16,
0x701eaa299000e8745ab562760005126d1c4c58f875898c800010787d5ab6d0e892e47845a57dd74,
0xa41e78417926dd82f1169390fc6d686f9c18de99904b52ca742d4006b699a29aa48d616023aa6400,
0x6ec1c075f7a1ec1b3c4f6aa7ca6a920c6d5af24355ccd69c636725540aa0741020010f4bcf8afc00,
0xad8b5630984597986184102109d1d82f237afcb2905ad409686d50a22df7651cc40800704f842a4e,
0x5b91c44ce237cdca3659630758390a2e594001fd7fe618a52e19c9e5e183471596798f65a79592b8,
0x83a100b4bc9aabcafc001003faf26a9ac2cafc0001c988debc001aa2b50b48d4e60255001685966c,
0x9d4005e183592b8adabf3e0fc429d52e60e9382d9a85101e229d4df372599d400a6a752b675002bf,
0x4658fb46bf56675a428d2944a83a6a0b675001836160e44c4a3f8fa9666a0d2bf0027544c51c826a,
0x76cbe0d4760d4000b0349ae4f19e779d4005e618869949d58ca428d294e012a0e4702d63e6a65000,
0xad2c9651164418c5e183a1959592b8ad8351449e79e10471d82ed8f870b50d400bca759a98f472eb,
0x88993570519e5a9592b86a9b8ad93f6023d585b655d6086c631d800ac6b3561cf408250a5c980e05,
0x7611c8718f2f1a91da058dd62a1db2285741d8005655c7857d39c5b16c000df1f9815b0a1c97f467,
0x7253a8168656e6a6a1cfc7d0f461e5272901d800279e7842fda428b5e49b459104557860c5b144bb,
0x1d98c459195e57f8618fb441ca1c379aa2f27a319ca105e1839f05b92d74696c17dc350007698425,
0x46cf0588007d5211309b37902002a4a941c2d4004fda418d571d800131f17d4e39da110d5ab85241,
0x260e1466e65000beeaeb01765017886a1d48a7102610145d82d5a8409624f9153c1740009b26549,
0x5d0006acb78524bca6115fda560d227d1066519e500fcbb9246500041e8e7542a5d97885e1a9c598,
0xad4ebadd43552b950c00ab9768689b650005d17d5ed5f6a1947c9a592ec53aeb5ab9765e21a9c502,
0x1430a99e76eee4042a001f57c9218f59e501569e092afc0041d43ab97686a1d26518504ec8f400,
0x4f8004853e454f04f8005ed5f6a2bf6ae145fd220aaae5d94086a1d8f53e454f00a8002663d41a3d,
0x41d984f9a82d5d57c5f4130927b9a577cdeb6e03c3a405c4cc7f5cc7255b0a8004f89941918504ec,
0x505ee37ae622d94291269870b7255b504003a0252466158941001740aafbabac05d94085e1a87522,
0xb9a11652719a578606f09fc2c58800505f513092149ee37971a2d94c3541001ab8528b188527c571,
0x2c32b1fd2b0002654147d789c4516510d7bd4946cec50400505be589f56acffa2d410004c30cde,
0x108d47d63d002719857809539379cf7255b5d00047d789c4510260e843246f9476ae8b2709e52562,
0x1ab3fe8b3fc005d0510260e0b6746067fc4d7117d0f73d5b71a3d5249732a62afc00725fd33207,
0xbeeaeb01766321786a1da19986c5412b21158abf6f8ff7d51e130c373cf23795bc0dc99ce7d64541,
0x90c190ca62c0c24966bf0001789022036859b40c5880056d5e73d5e000228926d03422001a857d7b,
0x8410d0b5d83b1ef7d1f7ca49e844b822e7fa2da9a6d5e725fd7fc1d0a2bf10b159055e0020758a4b,
0x6ac1564e34b6c0057899419183b10d145db2a2715e15e00121455b46ae144a41c5e3279c4510260e,
0x18c6044517a55d06fd534d4aa32e7a2a8007d5f2130927b9686baee0002a505064630b1cca48516e,
0xac6b3c7ab41cc7583964462b8adaee6d1686d492369f1a14aaa4c4a111ee2a800095ee112d584957,
0x2a8de5244c245f56d1719b0626ae142a800ac66c9b000ca594846619a671725815e3087ed5b47edb,
0xbd2dbac5652a800ca5949866972581786f4000de5244c7d5b46ae14189713912247d8c5e0e1b6c00,
0x9664f0da519fd22c4db280e052ecadb9651000992a91647110bc98c5e05126ce1ac5652a800660aa,
0x7ddc36ca03816d02b651000de7bc4c7c5f56d0859b16873d1c43539661d55e1839c40983a100b48c,
0x5616594729845cf4e51e43d7860db49c5681440983a104710d0b48c662749fe4f1cf136d5afb2922,
0xa2c2dc91d89d0d75c69b31c5f1ce8556c338bdee725fd7fe4107428116bf114006c8d735c00ac6b3,
0x4e5cfc0d5b725fd986736109e151919d28ba15818bdee592b86e1aaad876114005e2710249e83a10,
0x6d1ab8501c1157b57e856a6bf5e2e99c62f0260e0b4450013973f0356dc998673145919f6bf00045,
0x976734790f3647371d71ac2eaac000441837855957049b6c001151cbc851114006602a6314148515,
0xb6b00032984445b6d98ac13973d5b5c1c97f581612741140060de15655c5c1c95ed7d645cf57e85,
0xbc8515d000661810a94163115a305f095747f571145846ca7f5d000b6d815ed59ba4009a6740260e,
0x6915e0002a5058c579410011cbc851944002aa51114de7bc4c7d5b4215ab3a241ac033a16e95d11c,
0xde7bd12130ec7d50d4a4515e271ba800846e6ca4387be4c732e6002b86a9adadacfb7400b75aa,
0x5192342cef3bc001dacf70b2c000a502ca50026a0b1849ad8400051c826ac34003f5c19fef00b2f4,
0x7f66b09603064b75604f73efebf80076cbe24731791e400214939ab518000fcb989cb90032c851ad,
0x83a100b4bb2f1d8871c16fa373d11224e993a22fc7e7c560b79f0001004abf9fda3425bf80010009,
0x1235863a5f186469531685a001aa48d0b585a78ea435f186ba11a54ee516a87a640007287a2afe,
0x76158872a173dcc6edc144893c6e99a2a8607a07095fd169c0b80d56cd736f0cf3359c475fa5f05a,
0x471134dcf45f000459106317860de44719e63cd6876d117564ae2b69f2128503612a0e841ab6b4bb,
0x2dce89068bb49fd7ff1581c67064ad98ae504287b4800ac57d2de7c000934491b73c9c561ab3a30d,
0xa20512130001fb7fe602f210096059d4099d40085241c7e0513f1581e87095ff064109884f001ab,
0x4c0482ee03934ad13c00c6c4f6b52342d61a7da790ee84c1808484a83a102edd8a66a113c004c23a,
0x592b8ad84fa2a8bc1530935d8872a87044f0001a042624c0006a84f0d8e8849ad48d0b5869f6023a,
0x4f5e61aa417c13c004585a8621b7911c6798f8745d13c934491b3d04f002d2561cf731129d596,
0xc56076a2a8064ad4fa622ed3d8a17c001585a1cf6d48cc4d2293cbb6cb1a80cad3d00046d493b05a,
0x1748817c7edff09605a3047791ab5616873db593d229dcbb5f0004ea2f790003d1ab2dce89068b,
0x7bc4c7c67c13ec05017685e1a876716605102610435d81689c2657c3b2ea6ed1573e203c9580a97c,
0x9d53663e1d6251246d9d812da73d5b5f0004651cbad3676d36001405da1d9c58e145499d400010de,
0x9080fa64005f20d9f004379ef2157c001a09d5366798f2f21d7ed896591b675955ba7c001835f1a0,
0x248525c69da2e3d0ca37950b070da589a4203e9900241c70f36d571a763d0ca37950b0165a53a68a,
0x70dfd8984281cada84008360f8465e760bc7ef29746c68621b7f70356d585e5ab45a1c2ee99108f3,
0xcb40022c92435db4baa8ca71b001d11de6abf8006a5a8591aa6e1a7496e0001607397e972d2001c9,
0x23605b410d1ab31001c92c1fda844281df466c195c662c0d395f71b5658384729746547a6a8881b5,
0xcb55b7461173d395f5835673166e038b2d564d64ae1aa6e2b64ff2c86d805832d001715b94264cbe,
0x1ac005f5a9b92ebb0334002cacc6b2cc40046522b0333002b5becebadc0650eb965954cc800abd8f,
0xcc4003a91cc6c00131eec397124b3363331725fd10b0981cadcd06b47f1b7d22170e21002c01ad1c,
0x27171907344642a41f33862c04f82a0018c1ae90cc57685e715d31c1450d756a8881b5cd0004431b,
0x6ae219071c81c1998b03bfd395f6210004ccb5ee8840046507ccec04f9768693e002217c5f56d1ab,
0x6306b8851ccc5ab7c92126618a43298445cb6d5b2f9cfcd6210017685e1a9c598264094082a519b4,
0x4f98c1af2d5da17869982642a4e5e160c2a0011047331b6dab0a85171210b7f2d00332abaaf63d3e,
0x7261156c2a73c2a002b5becebadc0650d7d5eeb95519e645569e1b5388da8668f1f0a61f000abd8f,
0x5d288660992957b5c68bc4dab881f54794714c92c0d5997a64c9dcf6455b9f5c9884006a2217fec6,
0xabaaf63c2aa3d19b017686a71b9e86885480a8006306ba1948885104717d14c69a3c005da1786a71,
0x81c9c7d4427f6c67261156d4b73dc484051b7e21001ab2728b270005da1a9c6e7a1a21522210007c,
0x92a90ca6e81712e8d01517000b01196306b1ac008843544116471ee63053c3a86878696cab25c59b,
0x73c5456c5c003275655c6a57b644ab880ab0005122d0da3c0047110cc4536ae1e7c9216a5a526618,
0x1ae216a13e6305c5da1786a715d19826502455b46ad7192da57d1f7a3cabb911f4e6ff36a5e99285,
0x644550e678865b5018000a85cad6fb3aeb7019435eeb96795455991154399e2196d42a002aeabd8f,
0x154008524b5fda5591b86a9a749439000010080378de67aec2ad6fb3aeb70187c50d7bae59e55156,
0x145c95ac390015c0e5ab7d5215109230571af0ce0e4003f91360d5c0e5ab7d5f2484f83babc428c1,
0x1ee52b607a9f15154000e4de2dc4c7d43900035ca5ee84584c38a5a418c15439616ab83913101fd,
0x6ac760003f2f2101f000379ef131f17d5b46ac85850e89057f61037aaa2f44e318418316dd813d8c,
0x57185aae5f09a125fe720e4001451360d7d591b86aab8ad87c89ebcb04763e0ce5c4ab001211da14,
0x6aab8ad957b48550003110f0698c5500179862d1358394c28715435ca5ee84584c38a5a418c01cab,
0x83e1197b29746c686dffc0c0f0421556d96a1ed070df47ca546ae140ca5915e7b15693b55b2b31b8,
0x6aab8692b655d602ad80851abb14ab001234fd173220726c192b6629af030fad28a2157fdc92ac00,
0x296b6a407626c550021886cab591967edff9807f2f210b19c99880956d42c0e6b7102f6acab001b8,
0x2dc4c7d4760017d154de7bc4c7d5b45f08556583154000d5eec385560d592acd6ca564611b86aab8,
0xb16e8292122acb760d59591967ec5e104c171ea81780083e420c8b7000d6ca61160d59590ab000de,
0x7f4303f2a81fc006e1aa69d2530400659fb7fc7f2f21072647025429af091fc007d5f2485a592e4a,
0x304ab8607f565838465e915d1b19fd7fc3081d5b06c59926870905e0007f591838361191699762c6,
0xb19fd7fdc79ec7f6ae14914120c207a1c1b092490c0007d5f210a076941b9287f0005e6ae4b69506,
0x6ae1404c2f924d86282f003296113f000a5026904940084430ca43000183b6d5c784e7304008465e,
0x4fc2fb19fd7fe671fd966ae149ee470484281e8706c249242f002619a9c90b15bad2629adcf7127b,
0xc000706a807adca2c9e9aa6b0b030001a80e5104598c154760d5eec385eac9a987030305d884125,
0xe400875760d510459ee60d8c56686a29d82ed4887069c4d9e2f168a76276f84483a370c1212cde5,
0x4790fc16076d05e156c966030001294e45e00183c9159c4dd85a2a87045500271985767251c1a5ca,
0x3b01c7de9bb54477ec2498a6464564ae1adad957b6063154008621b5e43063c392940926ee783a8b,
0x630bb6f8a579e8a83a37a401c0b5e593855000392d469294516317665217a2d0da19e743e4ec1607,
0x63143001b493c554411f5017685e1a87574ac198606f43600060d597608c5a0555018f2f11687184,
0x44e293f8517256b5800060d59230bc5a2bc3e156000d850d1e360004fc3963d54000a56509b45a90,
0x6d24f231565a29a3f2d5a990a55dad2e64e07063a1c2498ad881ea7c14d8001f2479ae93d5686400,
0x8a560726b4580000c154294d85e6c0a40357b98c01d196798f35ad1581832ad59ae1d82f2b6af219,
0x7caee30d016eef09fc2c2a8006d2f44e4aa5a1b5249f1881db755012a800582c06511e43c5e65000,
0x839650fcfa4790f6d09393e900d005a1e2707212110d8001ea4411f85e1a8766950198605592a9f5,
0xb43483a05a1c3f1181c84a271103f000d85e194985c92a979b02188683544dee7286963e6ac342d,
0x1180044dca119f2479ae3ea4f5ad68bb83f4118f6be1e884006d24f0fd8f4661e63138a40460026a,
0x89eb86a9b4ada4f55b2c84a4e1104600261726b48857860d3f5658f7611c11adf3020e478753eb1e,
0x6932c86d57aa1ce54923a7d80b895600179b0218868357b84629560a41836309801d59464bc2ae19,
0xad9a455dce54923a7d61602e27d84c58000679402f1fb0d516871ee6598c6f9c1591e7ae1aa93ab6,
0x9b8b86f9065841ca6c477ec24bb191592b86aab6cb047002a8a7560592b4af5c97fcb058400ae1aa,
0x2a8aa000a56514360d1e43d596d1d81464f231685591c435763c217868ec48998026e7839f47de4e,
0x93c8c5a1be706280464a69d0842cd33cc3fcdd8f0fc007ca536b9ad93d0b231bc5a1456f94500178,
0xacd587461173e4d3604611e61726b42aa715d835441167b98356564760bbae1aa872b669157515b4,
0x8c065035274d6432c59954c587161611c00470396a31b3e447003294fd5463da8473313e446002b1,
0xa1a8ba2a629aed524edc81d0f28ca44630b331f4c5dbe3da1c9f9d871e105927b112b86e012ad972,
0x1611c76c696a31b3e4460019e63d960bd64a28594c24b6970716000985c956dcf11d9e63e6a0bc2c,
0x474580011c76cbe30c696a0f9cc6c559142725fd4b84222329aa047001ab8504686c47746c67fd5b,
0x7266a56c2c73f0b9af128506607c158b446001fd7fe6765930c0efc5924a479b829172a44651a060,
0x529a5b3307160007c91e6964a2de122904700183564467d5f2694476798f4fc2f86e86a2ad5162c6,
0xc98531a5a83e7316adf57c84710aa14c0f30a29b6d4460019e63d960be86a2ad54c05911dab8524b,
0x6ac58002715d8357bb0e119791ae1863f298453f118004598c11a1197b29746c67f5ffc0d5b1611c,
0x105fb508b019800c055b725fd7fc6690da5b81f4418b82c2bd19800471193f85363069a41a83a902,
0x66772b5ff98a284f4a3001af1986600045504880029d0c8665c5c16eea87d106c71602e241592bd,
0x1980017cc781e852ddf4418b82c2bdb824b7e0ad2c000694c49020b2dc007b9f7131a59064bc7207,
0x6ed718f70156c58001a84f915484bb6d1ab518a36bc66a75d1b19fd7fc3256cb05c5c1aa31c10a41,
0x198001ad431617685e1a8772766009b9e0e84159760514348888066a1b13a2d486adf57c921131ee,
0x7d4665e6ab862905647c63098af1213e0ce5117124866001434591e4858c3cb0397b1073d7156e3d,
0x75524695cc910170004388da505d24088b905c00724547f67310210c0c2476259a702610e6d22000,
0x86159ca55f1f2d1072118de27a1ec10a0173f10aa99d505c004bd7117cd218b289d08856cb205e9c,
0xb555718d3c482a0989d01595308800118a51619e5018f0d5ee0bf0e199ab8528bbf58c01d165e6ab,
0x2adfb612b84c0a5ada87a4007af227b04227c8666b822001b45a0f83f10a754ef2e5aa93aa6a69ad,
0x1d4460002263290296614fdc963d1cbadca301f02f8e08413802a37b7d21cb8ce088004659e63c7c,
0x9accc118005e618868221191963d8429498a40220018ca40a54fd8f472eb300e083a104e2df47b2e,
0x11cbac513d9545a1b280d9b0672e9accc160007c91e6b9435513f63d1cbacf65a1b280d9b0672e,
0x4960e842b6a1e8a43e4e0b5d86aaddb3e74559a4708b25a157370639654c0ca4469d0867cf597046,
0x110660018f1f0ab7ed84ae13050d25ada8a4864ecb1aa16000119b41618f1f0ab7ed84ae13029543,
0x5900f2b41180e07ae1aa98ad5ad82cb4d5789e37199f27324369d0842cd3160004e2907972c84946,
0x381f04e00a7c91e8ddae339685b9b280d9b028004417860c58472eb944514b9db2f977551c950a28,
0x7a983118580030d44d7808822000585e61aa40a5985c9ad00a63d84c357844c0a0011cbaddb2f977,
0x944513da61726b4119793020ea41387c91e6b8755a16e6ca0366c0a001107a983118460021d08910,
0xe730119b45a1b56ca033cd9b31f2e118007d5f2bb9ae3cd68109b280e6b064460000a1618f472eb,
0x23dfb8882828c00330d481c88001be5a32e6ca03330660011cbaddb2f9771600063d1cbac5176cf6,
0x205a18346a9a455cab2c000b49ce7092342dbc7d04484980b89e82ac0080e0723442b728aa1c0f,
0xab46908a78231d22554dc51d00003c1b6a8ab8543489687086121958846908a7a432c5c554cb1,
0x55c7481edca2a876a8342ac74000b1a2930194746fd9c335fa4391d5f982969530d023a622571474,
0x2c28a1951a4206069e9190c132c00003c1b90da76221442dad2c0006d0668727b76dd88427e2c2d5,
0x19a1c9edd82c1a46cdaaa1866001572c1aa6fd9c3368a7e930195fb5f90e12e5b69e9875a402c000,
0x6d15689d964c1685928738960aa066002619a9c90b2b498a6b592b8ad858678747d5f210a076b9cc,
0xa1ed29382870a552c000ad1c97fd2e6591c1d000118662945150d258411c47a4e760bb0c0bc7ed9e,
0x1dc00024ab9866a855c98ce2c1dc77000192b6622c1c98a0bb0fa109ac092c0007fe614c21550d25,
0x81d5248c779882c9a8a550d25a7e4eb89801dc0003c77841d82ee1c8a1b2725684ba61470a550d56,
0x670cdb8a5a5f8b000108b49bc2c0006a9a455dce1ddf540a619a9c90b2629ac0fc26281dc002c203,
0x8401a4c1fb7fed5026629ae6072557b72071943e8a18a2c0ab670cd7e65a5f877001f57c84ba60b0,
0x2dc00c34fa5716b6160e725fd100b1002614fdc95e113c34fa5acb0001b46b9f22ac001dc30a2a86,
0x77cc4000c32490d5c5d5574b9000aa69712852406b5d5881bb5c473461a8a918ca1ad51c9c06f50b,
0x8dccc2e55c604d25c55d31053434c4001b5210daa0a7b95a850b05784a149c0448400ebd4d20015d,
0xc4dbb5c4ef000512490d9f5716ecea001785f41736000745cf844d2001766627199578c219147e27,
0x5c4c72a607418adc0820001f57c9024784281ccc6a3039cd913a95c3bcfe74971881b53a8004367d,
0x14c540011541a374cc54697097c68588c54000a526ee73a9abbf68b4552917b039cc54a14dac1820,
0x7d5f247921c0da88f4ef14e20577135c495001ab1510f178540030325c546a23d254ff5c5b58827d,
0x705718f4d481e370f820001f57c842c260770e3789ccc311a82e703570ef74a20577135c49700054,
0x644952540050c999c665c219125c970004c9d9f52a4002ac209c665c21912549925dab850579edb5,
0x2e5d821a20aa1ac218003055c644b9000517610d882a8a38970011047d405d998874973aa7199708,
0x11d43292129c576b25163058c312a8762109184411c006b2debae8a63cc40027399e5e9880984183,
0xaa1b7351711fc0063d96a1e7b165b7419718f47f001f57c84281da525578360171fe4a92c86c0d1e,
0x14063c2f0bc009c6675db031fd0f24e8b6a61c14d1c63c2f1fc002905792424814db1fd1c14e20,
0x6a5a6a2cc631000662c925400c7042904860007f294098428b6a62014dd80bd1c5db275717039c7f,
0x454973c17025c00441165e0d86301792da51fcc463d960be8a528ff1657141a3d31000470533f620,
0xc0a3d418c6002712949bb9efdc028b4f9156a45e3c2823285c178005e0d8c9c179c4a526c09bf610,
0x1527b15c54001c13c0fd881dd9f67bc0c5743cea002e4178c6704e73c0fd9f67bc0c5743c5e00171,
0x69420000970824b695f4178ea152712949bc01391730332a6208000c2302319266d48b5658197591,
0xca5d1b1a1886dfd7fd5b561792a5ee2ac476ae1421a07254c450176874204891f63178360171fe4b,
0x570e7150005e32705e715ec9bb9c0983a10a21a84f9a911e209b8453f845001d8570b971eec11c00,
0x2a05e002f4705de8807f001c99849b024fe4345c7c9463a85e001bb77e20170005d2b05058178559,
0x50c99986719a415605e130c922e90d5c5d51ce20461ac6a0b7a9164af47f0005e56c7f7c85c43453,
0x7c84c7b9ae6947f7266126d0247a3dc0d719cdb5646209f4531fc0056dcf711ccc2d39c4a1285240,
0xa026a2e6d1480c90624c700c001fd9848681ca526c098403ebf539c0f148df020aa6232897001f5,
0xc21fb605f4419f7499e16a1d52e08b8829dc2a0e0ca436980c04b079b5646440c002a5a4a9b63016,
0x7568b880526d6415c71c81ef7178001e020844541787f6d1ab850977255b73d3950c99292719a70b,
0x975919ee7d15f034e45e002110b2749fd811fc0056dd13493926ca49c669c2f086063641926785a8,
0xa22260380e002739f59125c006d1ab8505e725fd21a07bdd716d6e4a0a2014d0d1fe767baf156581,
0x64265038006a288a19b15c6f781c18218970022014c97c0d3940c9b70e65641914627b6a19215e14,
0x56698a84c7bb0e5c6f71ce07463056a097001fd9849726d2125c00746c67f55b039b525d214609b,
0x7b95b8aaf134926c4a14c2c15178001780e25db5a0a201fc530380025dc956cd24e503c4a1426f0b,
0x38006d4dab928c566bf26ca4985c9095ee56ef1c2d261fc0025db536ae4a315924abf26e6172425,
0x3a01c200884271c509bc0d390300003b29ac2116045e6d1ab8507f5c6f718a074e4d47f4d27255b,
0xb90e47ba8c5670e9d4c3bc63cc21fb41c28236228dd9264d6e178001e2006380e001da031a063b23,
0x46f2343197c971d975d46045e5c5b46b9ee1307f6c4488e45e00286a31a81f53e8e5702f87f000da,
0x2670227139065cf9895b7187f0011b524e45c45fa1688790330666197451541915ac7f001a063949,
0x524e45c45fa1692791ff0481a0426f1fc00267024e5cf2855ba49c65ee62a942c75674ba4970007f,
0x1788e379ef1d84c7c5f56d1ab21614904e8c56071507f171c14362014c0c0007f6313e41da825d1b,
0x188a492682091c09bea515ddb749e11fc007a1f974dcb54c5e00211c56411480bba669150000300e,
0x180a12a0004d53233ca1001db7495925c00b31b8ae072ad95718135194d367c5e60117481325f8cb
]

private def ch_1_2 : List Nat := [
0x5e94d8f9a284df9770b70014c689873c5f948cf72a40028599322d648d4c3dd877e4a1000eb55db8,
0x6d497880622d4a8adab82a5c26fda142d2384dbc269268d91abc5d63b5671fc002dd322a4a90009a,
0x212410ee700b20f9302d7a6202dc006e1c26fcebb310b48da1bc5bc26a138d91a758ed59c9a0007f,
0x67c5e6013245d11188a45f8cb92e49a0af6091c09bea515dd55ad59645819747f001b5bc68356581,
0x2e40032e826d4726f52b7cda55fa4b268002209e7f671c21fb1fd0d268b7b3072ae2b655c604d465,
0x34d9f2e4ba6017e4ca4b189a52692626800179f97a1fd770427d8ba0012045180179e87f5dc109f6,
0xae2cc6d4c425e20188b52a70812e71904512d9592a400436f15648490442104b7310003ad5718135,
0x685b5312ba84c97880b51a97a7e5dc74d5a1a80048d17275523c508a5dbc64d26b406a1a80026ab6,
0xbc6d5b30726e2b8ad9572a060881354c9bd34d9f601f31a80047c543a1eeb547f2a5b86fcebb32b6,
0xc8da8a22865edb1c8a048330cbde1481e8b1a978c9e715649b0240b27a101464151dd8437150e1ee,
0x107f5d86a8758e81b2346da8c8a885ec6a001167b58c811b4821a86c6861fc005da178759863a06,
0x56dc30e0004411f5da1a8740c030005e46b86ad42a4000baff6d4d7762a82a000c72fd9040b27400,
0x320000119a8120a6d0c6000e105cb60001bba1fd05634899c3054005c70e7b8380da12932f9732d0,
0x144be190cc8f458a4a6b56c9c17cca7cb30cd45f0019a62d8e8748aa19765e5b14651c14d71879b2,
0x882a86d42a002925ed5905dd837aa51318c7d49c270004651c630b614e863861e6c420846e3b6d71,
0x564171454917c003208e1ac0c5e05f5db2786a1d9c57402610270640a8de1d84c5f5f5565b476171,
0x2b2b8da952e861255c271ee095287f6c312400c3a38270005db2786a7117d7d5ec76a22e717c00,
0x1ea037f49c7b825054006c8837ba8c0c43393033001b4c39ee130e820e3912203254150e24a2b415,
0x6964a0cc004651c4d9ed44053b6e115e21e9a0157690cc75d405400125591a5a8419a5054335c59b,
0x5c6ec6c9af2a1eea30867f5e41e8005f57ba21a841921695ab92c49000515657d5ee886a13e418a2,
0x3178c9e71026100cd49435da26c490b87a6a286c4db15c6f781f05274150013e4612165f256d1ab,
0x4f90746d0c6a0ec17c2e000334342e05d0c1682e0017d1247626c2e001a0b532385e1a874a905598,
0x7255b3484947b127120e84291b7f045c415001ab4e28b124005da1786a1d6600c5e3279c42e632e7,
0x51f352642e000152386b0b91947110630535e21e384b6b8c200d6117b9b76a4c1c39341465116261,
0x14c00b19d17fd5b654490008e1ace12d85308211878c16dda9146512f85898449725f57c95b30cd2,
0x5aeb2aad931a5316a0b38a22c982c90f8386d2c78b838001098d0380a2056c83800183b6d5c5646c,
0x808257b82e001780b9a04d9ed63a1d624538360f8465ebea1e0e1da75d120b80012512b694b7855b,
0x1194718c0b9105e46b8621a681367b58eb45894b5957858583a0f97c407f5cf2bd5b5b9da66e03,
0xa97d564515050d1700c00020844450e0001d8de5f44c565f56d1ab5f0e89058cc56074f82a6a02a,
0x612870de2f8c610762a6704e29e6a909415000150bac05da1786a1d6618e0308e5e3279c4381d9ef,
0x611abaf0983e1210a8001d8de7bd7d131f17d5b46ac858505d3a24160c5b13d8c45979c3618070d6,
0xa1a8a4953f9866a7242c56eb4989c49edab8501392c129240d08e2508c005e46c5fe188515ca247c,
0x1ab92e8b694a541a619a9c90b2ca9ac880b800192ca724597fc2a001b70a9163061c631d878210,
0xaf0987d5444849233971054004598ca282a0b9f26964b9281eb794750ca48493faa1d8842461102a,
0xc3823002d1359955b8170002f05417080d80d6117bab260f0e08c530a9795fe18852891f1846ad8c,
0xb720708c00674498445305e185e63245a619a9c90b16e98a6b64c236a2288b03e0a800a1b17095ee,
0x7f5ff56edc81d966499a5c71352a128527b0d9ee050218982300211985849aa1b7242c98a6b08ccc,
0x44d2d5e61834ad135b2956cb165515c45a808c005e02a461a8c4686a29796c53126c23ca6c67461b,
0x31da6794063e1d08c200a978054230011044d79c36183595c5ad85839c97f4400a80053d8908d10,
0x940fb0bc00688e684e50569d3124006fdc05d445000726e438002ccc1c2f001188219d6d2040b800,
0x7f49b2926b095ee06ad59264a36eefbb5fb6966a658120927b978530bc383ac45125735d55273923,
0xbd8fb861a1fd790bc008754f6242e6a286a29b18119d7b59a81f118319e07a145e41c86d164c6dc,
0x182414d4370acd367e70178b910d805fa954ca472fdd996038001780bd40b01768686a9c4500bc00,
0x646bb1256f5b4a139438001a261e137e5dc74d5a12400906222119356564114006e2b8ad89a55cc2,
0x8319766b0c21e07851fd0a28b095ee152d50e0ebb32b6c4cc4ae897880b51890f1360d11452ba65d,
0x86ac46257fb222908c00502c05da1786a1d1a91f6618e14206c8e716a0bdc21fba1a8889db15ee04,
0x11044d79860fe3ead19866a7242d56e5f3491e6ae14072870d0269642f000230102f0e1105e618,
0x3a015441135feaa8a53a054005e0150540008da00108e082110319e5018f874357bb0e0bd7805423,
0x625a80b8380019e5018f87510625798611b05d9d0bc000108e379ef0304c6794063e1d7d5ab21614,
0xc9e1d9c58ec8d490cc330002f030385da178758e8191bc8da865e86811b10e000441195e61a6308a,
0xcbeda83d5b5b8b365a60030000ba046a1b1a18450000c465ed1fd8c811796d08a821a80300050176,
0x92c9f05c008023f676da7f81500023055a00e1780cc0c6798f8754f6251b4499d05e185e5311170f,
0x33438000eb125730ce507399c0cc002247b56833002ccae1a7ad95719508438cd08c0070e2605214,
0x8983884a14084a79ee4ac4c230cda6299a76e5ad4b017000572914a9ee4a08c3369db95cc654210e,
0x92423002dc4c20706c23928230005784a1409821a1e260503300286a28dd7badc4c207b541740c71,
0xfb180e000b55b2b30236a823001ee0ce7b6a6b8ad95773823a1c28c604b0903e81ce9c701f54951,
0x8600908c00ca61886d79459317a83326e7b99db2c0c1708da905c00a2817b72075c59a05c0080e05,
0x53d89b51186798f659920e02305c4c3a067b9622a1c1405c007b81705c00846610a983570bc1f210,
0x540e001da7f1c97f5ff6560105e1a876f25e58fc20088423226d107b43dc505384703ca6810cc00,
0xa16d50620755c3e18318a6c654691d33423001b26d52205c0087576b501765823561d10540003a1d,
0xc64e31f4717ba85b541855e241801690e4007468848b84766d19426a6c160003805d68c64e31f5ee,
0x7e566788160019264d3e08c00ae2b608d92419c37301680e05a184b6a8c5905a76b50b0580005d68,
0xc5a143a41c12e9b11400ac5585952e2c9367627f434163ad6408c3805d6838deeb556a6898739a13,
0x365eea157bc5a145928b578450003811438000477615911c00114179ba84144450017136471a157b,
0xb0e1160c160cd9811c38648234f95c1467f1157105cd7c4ee380ca72b564929aa6b5a742c08000e3,
0x769fc725fd7fd958041563ee185e1ac8d79c200883a109c43dc509bc0d394790f27997642819742d,
0x54005a0f405daf80e057bb25638160fae58dd92038000040200de3799ebb0806abaaf1e16c6800e,
0x6be9b0a01505a2210a0758819316620c8249640e001932b607591600580015688a2e590603258a43,
0x24e3d0303c0ecccdf77d1be6bcb841961054000b6b01cc0e680f03b1f49383fccdf72e01c074bb,
0x4b9b427959435d8038156816805c8c6bf136d603815eeccea80fae5219932b564921aa6b5a742c0e,
0x65ef780e074610f219b126c185a271a15783691f05400725ff986e70249b6520e8411e43d78c9f24,
0x7ddf42edbe8a0160c286a2f2cb55ad55cd518c0e001745b968351b5aa023002712a81d001a06396e,
0x540003ab40543f076e70249b650a583a104790f93978c9f246d1e159051762b8436b608cf03b333,
0x145d8ae10dad8155d16e5a0c76d6a8054003c0ecccdf77d0bb6fa2805830a1a8bcb2d56b55735463,
0xc709b6c6715a17847c9236a41a1418038000fc1db9c0926d942960e8411e43e4e5e327c91b478564,
0x83a10c90090009236a41a14180540076958349d18440e7f5c9ad0156818e5956e65ef780e0743d18,
0x5c091e5fd095ee0548b43497ab22007a1407009001f11049289f332341500211c541547d789c409,
0xc6b655e96549ce42d232e9a77158084a4054c44839860580047d475e09b9c415002045a2f780e07,
0x9b4440240076dd543430001f1130417ba366b823002acab41e8501c07400209ee6eb06b325dae1aa,
0x25b46c60381686a319a31aca64ad0054da05b1508c30ab01db701e7f614905e42b9ee0703bc1a9d,
0x1b1242037ba8c66b06b299205800ab01e8501c881b55a29d6d0907b844841ae135030540056165,
0x9c578c211f89c1581cc60240005430565819a65d25d0d05a045a087bddfd80cda095eea14b706015,
0x5a17905e037a8ad11a2805400bca511416503800502c05da1786a1d6600e011a063b2381809140bd,
0x7b589b506f8102e201b103800561654daeb76c512f8040803f0d6117b869160d2984ab02a1886dc9,
0x7390b48cba7158654c15000e22052a981afc6028872227343b932700ac15001194718c0381576804,
0x4a8310021ca009707400565632f07e2d227a4e61c18432ba6d0580060e11056ccae1aaad957a5952,
0x2fe0e8401660c158461bb0ed17f66b0641d0c6ccae1aaad957a5acd8524bb3da734d080540038b1a,
0x80e057ba863199aca9ae6eaca64ad0055798628db44210a25f8882d109fd9a89405400441164c5ea,
0x728aa895e0b4003ad69124e559c210017937e1884b11358940726aa888168d5959016001b46c490,
0x9a125281303e490c800b42220ee700ae4c0ca120b67b52812034136aaa29295273860184b90c400,
0x5cdc2fe0e8426b8703d7edd80a19656583206119781d086b8ad9570c4320b6140601ea88150027b,
0x5e27074448482d05800768500118953c2e2f4155a20421d9a675fd80e07830257bad5059104c5ea,
0x80e05668e2811b46b8234a88b07400b2cd61f2c35901680e053199a38a046d1ae08d2a22c160008d,
0x36ed505e04830797f48f7ee6b89d96112125927b5281204eb86aaa2926b655d5273860184b908400,
0x48cba60021000168621b8c821058006772a0c8000841d374257f6041e42100207318310001d6c48d,
0x60c310c8165a1b16e82320a86b3044849aaae293ad9570861bca07ccaedd88cd369d0805800549ce,
0x6c42381421a36326126a86c2c0de6b10adc906a2060210007e1120e08400744046242e4c4b483a0f,
0x5e2765a1c591d876e109f8448481286e80100120002d0ae189ee3204a6aa882c0626b9044204800,
0x8168d6682811210b28bb64a2205c0087280762101002100004624320b9310c4215a20c0748f7ec8d,
0x5f0de7d44c0ac000fc0a08c0086d3fb4451084170fc0a08400626324629002c9e7c5036b96805e03,
0x6c4252196807ca336e4907c00238ab5602b038200fc3534a1163c231d21860c66592b81deb60cc00,
0x26e18a4311b440b7c5aa05da48727955dd8841c9caeca54a0766817002619ab2e0b19a80e079ae62,
0x6798f46ddaca611561cf08421000334d99e63e1d625314611b76958349d18447460d64ae2b607c51,
0x5c044d99e63e1d6251b0555805a1160c120480005e1786c21238ab0ac208455873c2305c004d989,
0x6ba715a178c21fb2451f37a3c30cdabc5f1c8d970a28c41e04b288d752378899204800441165e18c,
0x5e03305c006758e87576625360c99eb2995b69ff449c905800049405d80985e1a8754946d0c66051,
0x63af12ad680480005804238ab5616805cde130917c48b405780ac16000090803f34a114411602a1b,
0x7d48573d124a5780ac1700116501760261741eea7bd9873c5cb9816000120598c459225017687507,
0x1dd8f470fe76cbe4b839725aa8a1a42b40f81d57989527381a48ea306214601e8b8812001ef3784c,
0x82114418305800049a00108e2ad580598c05c090803f0d4d28451002a1886c745e18359066ae2b6,
0xc742000176606178765d6618e46d97c941a0000423958594167bcde131f5215cf60d124a41600009,
0x54120001a44183834200861d0c98946c210018f639ed432046b821001d74490062617875d465d8e,
0xb29d864a9c10f069b41d0002d8501807aa208400b0dfd25016000125641668165084090399e63e1d,
0x6c8210019a34203a01b2084000c421075b15a20cb04282362a889920740080e050768d6682611210,
0xb40042ac16d6879e41c851c90522a08c000850a6d61fa01d88404008400086ca649c970e79b4205,
0x7c6b86aab669157074d243d036b96822c2108c2d5b99a1d60783952cac0b00192725c39e6d0815b2,
0x2d3746d9db3ac9346038080b0000e6798f35815b3ad156165c451805a11c35135e2ab611642780b,
0x5a9bc709a261df308400705bb4101d000e420d0490dbb3b80d96624857059e819034006814f62690,
0x1003a848250a603816f304de49481d87c0da6add064eb9e80fb94079ac216d9a46c0964141d00169,
0x76f0d094363a212a6add0c8008a5130972076f0daa69a8bc3684add08c00aad8577a0e8a51397c44,
0xb0cac0d8e87f605849adb769a7624d0cc634f2a0482627405654c3700157555b01b47043833000a0,
0x942980e0588b1f0cdad0e212110278426676024a6a4f2b42400063b3ea0481d032553989c80e000,
0xb445d07559592b8ad82708c91b06052b0259e41d000230c9780dd849e40709023001c16ed0a09c00,
0x3f50a04287098349641000010072129e8447c6f804000449ef379cc131f17d493a418c4659e63cd6,
0x744350fc106329002959596ab38113028004659e63cd6b442256565aad85839136525f2c66a4782c,
0xd4934480b000010080378de67aec201aaeabc08032b1acc125e6c08621a02c04238ab562e673c1d,
0xb99f773c0b041405d80985e1a875744492905d78c9d5902c000d5105e18313d59040005e6c086a90,
0x501760261786a1d069986395946d0c524be9d59775308b2a6c8dd926c605b941200004239f5561b4,
0xb398946d184c4d27461160d3f1449ba409e40c175a02d5ba2a341fd0a41d001ec8484a1fa0e05c00,
0xc851c9441e566ac60e1125c220001244178075da750208350060dcf58c1d00158595366798f35a1d,
0x561654d99e63e1d6251b4c4178119a342037f42505c000880e6798f874150880046d8985e1d65d8f,
0x6684a842ca2ed92b941d0001db66060c417501760241a85d4946d5976f2265eacc841e05c0044022,
0x7f42907400b66064d11b6798f3581605565c3513aac1d5a20466a036c8259e423001b17b20381612,
0x46c400e99d8ec1700158595366798f35ace46d18058d20aa110770d43eab5a0b0279030b56e8a8d0,
0x5ba2a341fd0a4140019270ed089a8707014850140018c02da005d79b021aa418908c1d769d408210,
0x70db1816d005000459195e61a6798f3598953eceb452fa411b768160aa115617873d8443c9e40c14,
0x6a1741d1b565d565f22ab3210781c00014501760241a85e1d4f9596618e46d4943197246ca5a192,
0x5970d44d786109e0759a80db11220c0a2e58a99205000812ca6c46e815fd64ae519c1d001405d809,
0x465798699e63c5d07000024350580068014b66060c58b07116465798699e63e90626d146c1605611,
0x3400b5e35a5d8709000ae1aa6b6b648ebe08c00500f0ccc1d0001c502c05da1786a1d5d01c00116,
0x1283a848250a603816f304de49480da68199e80fb94079ac0508cebad821ae9b6aec246349613a57,
0x840250a6030d8e884a9a6b5aa42d2360209539d60463a9480595405002ab615de839138a65f87c40,
0x640087e8076210100130030d76ca0244ac0d8e880e120a69a6b6550465203c0044e29c35db30091,
0x8424d1004a0e9fd848ada4d5f790186b62406557556941c1c51b50e060004f06398aa04805674153,
0x62050442803c00094ac9e418002038141876021a68ad9481106dfd04400370e237e59428ee08400,
0x81428b96d001c3e7f5849ac363a2120f2106b64d300199541355d55c14701b694439c501c0003c13,
0x73dcc059120702707516465798699e63cd624ed103559592b8ad8055e00f01c252b0184b80500203,
0x418c01c000040200de3799ebb0806abaaf0200cac6b3029ee131f105c140108e7d40b561b4b99f7,
0x215cf44807501766600d60c0b5658cba83048968881b5010004a66c4ec0d0017860c2b5640b00116,
0xa7407000010080378de67aec201aaeabc08032b1acc0a7b84c7c4058621b5e404239f5059586d1ef,
0x7471ebfa114601f02c000ba0466a03095fd9847902c009d5166327c4da106798f8744a6253776c91,
0x8758e5251b4326cc899704aca4f99270db1816d002c005e0070240e8c9166798f8758c625318ac0b,
0x40200de3799ebb0806abaaf0200cac6b3029ee131f10161886d79011a05616502d105017602598,
0x14006d2086c43180c226698e2000f001100bd7606a1d5658e0c11b4319775321ab2060c41e03400,
0xabaaf0200cac6b3029ee131f10161886d79011a002c0d5e0075658306a0d8442003d688108365d37,
0xde3799ebb0806abaaf0200cac6b3011a002c050240e6798f87415004000040200de3799ebb0806,
0x402
]

private def chunks_1 : List Nat := List.flatten [ch_1_0, ch_1_1, ch_1_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_1_ok :
    checkRef 4 10 1023 31 1383 77 0x8000000000000d000000000007fe000000000001fc000000000004000004000000000000000808880000080888c81110000000808080881111100000000008700051201c81600000000000200000000000000000000000000119000000000010010000100000000000001000001100000010000100000101000000211a08441084125c845f00000200000008000000000000000000410004400000010004101100004000004010001100000001300450a788000400000000000000410000000000800000000008002a8008028a02a0080008008280280058012840000000002200024b26000000008008a200000000000000021830000000000504015184800000000200200246140000008005150155600001180ab00460182080082eeeeaeeee01965845bbbbbb8004001005bbb9b99ba8000000104333333313088000016092580596490410440eecc998101100002c92cb2c80c924b2c924b20b0c077777777777700000000000000000000000000000000000000000000000000000000000000000000000000000000000000002080000000002086492492492480040000416519131911913a9aaaa2a2991819111130888000820098aa008019289080880a8a88aa801198110123800102119a800823aa80281ba1010113aa822813aa82291180a0807fffffafeb7ffffffffc0f
      ((Nat.shiftLeft 1 127, 0) :: (0, Nat.shiftLeft 1 122) :: (Nat.shiftLeft 1 132, 0) :: F_0) chunks_1 = true := by
  decide +kernel

private def ch_2_0 : List Nat := [
0xaec0046628632ba0019841d806499ba26b9001bd6d553ae0000fc2d8002d001eb8a05c719bd54eb7,
0x671f3a24e142d33279829d82b0b2009dc3faf4000b5ebaec35772baae6bc000490d6000d40071ab8,
0x824c5146009d82cafc00659a14febd64d68a30d4468d527a779d82baf40060192a32be0019942193,
0x145875529fb00005b978afd966853f64e8caf5dc12c4977e007002c8c27601ebd002b9af6bd00201,
0x7dd8f63182af205af511b02009b03e0fc49315e97addc2cd8710d54a863aa89b8af0000b17a9da6d,
0x2bd54b080080609afdc760a1a4644f719efb04007aebd719b57aabd001197c18caf400656be41d16,
0x599bbb04005bac2b0800441196edc3609539b587b0c00719ea6d5ed61d167bd800f28c9bd9345cc1,
0x17eaf1d9af42d816c1af000765da631d9002bd0fe0080c2c5eac1b0dc67a9b59bac2444513f12c,
0x2791a964d436d684fc006d41589ac2001114b1bb54db57ae6e0fe001457a59ac100004745d2719d1,
0x6d69f589636e1bb8e90d10e0080c7a594d422d1a9dc51b10000fc411ae007d83106e8cb0a6e2753f,
0x1735e24480609145c7316009ba1a6d45d351536ed0d3d87a596c500196686c15cd6e5e2444fdeb,
0x2b0f64e93a001df78dc0b1400771e6661e6001c678c4b77198b12c5446c13d8fc4726e6edb554ec4,
0xb1b5174d4a015386dbb1dd1c594f6b18004453a54db57ae6e0fe00144fc5e9664e8006e1bb8f51c,
0x8007a2b0002b2c66853f7adb51755358dbb144c580203472771e88b594ac00201145c7316009ba1a,
0x661c62b02daedeb2b000816c44e9735b978910ac46a09351966853f7adb5a7d53595b86ee3a47043,
0x51948ad547525563aceb001785ea024e800a696f85617a6d6ca729daf1d1655d67818fb144b771e6,
0x5d1e15240052a09805c7316008588e7ac5d8f4b552d583a1470019668d93501460021a858694fc00,
0x7e1d762ebc000e8ac158acab00014b5357962de1ad4006d9ce58d560003b9dc05a259d1154f9418b,
0x90fe15b2000645904aec7002c4862811ec7947ac60001818df6af10343d912d63db10005e5bc,
0x4910ddcb300078a3a6e2cb0001f1b5f64dabc18e184783f8007bb280006063b11f61b6bc44ac9,
0x21259568e136df37704b09447876c600150b2ecf0017a52ab05605d536c6b38001e6bc7da81062cd,
0xb280052ab08254b5359668ec751a945c6ca446445ceca0019451946001ebb3acdb191a40d1e054b5,
0x5ced10017a4ea0040849b31dc77cdb105f65395a0f4d288540121f3676d0002ca4ea06445465c694,
0x5614db4600b26181ecd54794eaf1f1670e27710836cd5002cc0fec877e189b8417d863176bc9112e,
0x568db35400532af3a957530004fdb6530d21a5175280071c8e858e20019668d46b1e945c6d052ab0,
0x8057a80049b303fb21dc77e159b8417d83d884480228a52971a51944259a53d4c6da16348693a905,
0xa519442521645475e93a5de00a00497719a53d4c6da161f4ea568db409051b9f61994a002ca354e2,
0xb24003a95718c187d92e0eecd9ed4b15a43114247cd5700294651096459a8e95a0c0e1a495700171,
0xabd4c5354c000b36d85d9b2164fe1a024d41f618a0276021e98855753d9a42594675f1a243b01677,
0x52a16868d4862c9ac20152d4d31600b1294651094859151d470017a4ea00126cc315dc82ac9b2400,
0x659a351ac7a5244b3a005cc49b31dc4ed025d0db5699a4259d7c5f3ad4487a6211d22d430c351c00,
0x4e9470019668d46a51714451a4eab05614db36c680103125dc6695a36ce17cd086714a001b617547,
0x4690b5c4dba515a6519a426c40014e8589480dc4b1000340d4231e92c4af9ed4a0020551d4a82606,
0xac2c65395a35218668187d903426b580a3c0c6c4000db385f34219cb18008193aac201536c43a94a,
0x669097859d7c5f362d4dac17a802cc121e9884748b50c30d3b002c4659a351ac7a51714451a5cd3a,
0xa48634bacd1594b55c00669096519d7c5f3a24488843b01677b2400659a3b1e445cd3b4097436d5a,
0x4086e7d9575c4dca506641469386921b8004fe1a3507d386187ce8a021e9885570ec459f27b90c44,
0x8612e18c6e001094859a2e57b1ee1879d8963518370005e93a8026cb3009315df82ac953cea568db,
0x1ba025eab081e0152d4d528dc869945c6941b8001bab08054b534c5800ea37194a5171b361a3514a,
0x6f83d85a21348480228a1a53f4157136e94651094859a3b55a388007ad470d5dcb10b36d85d4ee16,
0x5614e5648036c63409125cebc80a3c0c46c00205354d5002c438a015ea0080acc0fddf854d5105f6,
0x1b8005d60c83cacaa6b3aaeb43ad97ab54c1b8d50d42d77218b10e2659a35193bb1ed0a506c07df6,
0xc6001207b001c76da6eb22009747b5ee1812de76247b000350b61818d89a51e75d8ac002028f031,
0x7c7b7d87b0004b12603975c42b0001b978ac158536bc1b5034499a56999671f32b07b42e591cde9,
0x40d9a5699c7cc481cde91e40004c682a576856189ec091e6c9449e76247900031212595699935400,
0x910ac7706e5e2b05614d1edeb6d879800845ecd5568b93719c7c5e762c79002cc90079a5171b351a,
0x806098214b535c480c3537031b31948e99140eb57dacd07a951ec00659a351a10b1d1d481426cd73,
0x120058852e000dd379f33b400a0686340e20017b5c932354000786a7d90c62dbf2e6112b0005e2b0,
0x8060b91903426cc6512e6754f054ea3c14e4808905400568894812b1c8dd1be4388015054007ce89,
0x6754f1a8d34313b00205825781ec007adb6054150020382dc41bc001edff80a059ac6e710310d591,
0x7976e046cd731bc49b31dc77c150fc41855f60f621120087ce8a4ed911ba405e1c48041500109,
0x2253f002b08054b711ffad5797d9e11018d8862d430c330c000fc41855f60f621120087ce8a4ec79,
0x9ad2e4b80030d787fe6b8fd2e6753f5688948142375761a21890de1624a96351b518003a8f053920,
0x51a340581786147001725d9325180076e046cd731be45126cc77d9140d096514653d4d676b05e1ff,
0x815bf4306aa5571354d5001788163f2f52834dbf7ad4b6dd4a0014dac1788163f2f48242c69a5571,
0x7c69562c6a8450c6fd470017391591642c740d0967d945395a675f151d8b785768454aac158ad602,
0x51c0051d57669dc126002111e486bc7c59d2100040d09af1f16755700202814840d5dc4859a6519d,
0x42594675f1a558b1a869785275d190914840019a7704b1243577e00a00347cd9d11d215da317e1c2,
0xb304877e7c111750002b0d0360ce008ec49b3079121eb7a6611742690e7b15879000845617751d03,
0x6519d7ce95a441c2f4341e60205400a00357717580d7b77e3b108bd9f261118bd0004a1127c5ec00,
0x7c5f337ccd49d9032e455d1e18d18b1e4000560f4b9a33550e4757167d4e56884536b05dd4740d09,
0x30c407a58d705fd42c735395a3a840001a3354840010e476045c59f659a3a554e56a5f070698619d,
0x1000022520509761a2187858962d8d7c51b374a990cbd00178ac20152eb57d9c471d575e5bc905e1,
0x9148476db3101ff8163f71037772014fcbd5395a675f1a598b0c9e19e1760882084542528821861e,
0x5f4ac0001ea5571062184682d388c30018b78576844bda54ac1a94b430d36ddeb2b0005c5462f400,
0x50a445d8a97850c63440001db2b2b08054b711c77fc7b30df6af0ac0017880a056f8c37d98b2b1e1,
0x618614a12b6dc609fe20874207704b184006e4618f06100196842c74adb98f0ac000402b1a365ac7,
0x9b4bd04a95100002b1db6cdbe9acc3014615d8bd50a951801c2aa184690b32db087861001e18d1fa,
0xac289a59595e1ff814612123f76c6f0dc360c9dc6cd7b77e780826b108228827c6183e0f0067867b,
0x6258d460790014dac17720a800d9f367447485767ea317086100103425941e5731014f5359d7cce8,
0x915734391d811a367d4e5699a7704b77e3b0dc611e59d7ce960d832a0061001215d868861f8709e4,
0x2028f0b52b0005e1ff80a058f1be2d5b952d0b1667b0f0d07a54e670737cc840011d8119620800,
0x3a2037c0068d9684120509b35d8682a61821158355896351b2100075dba8e9c27904b771e7668d5,
0x6e94b6c4df180aa87a950a6185c4634c9362a42900120508681667b9f83c341e95385b1cdf3a5472,
0x7ccaa451361c8638829208829001711c2922a800650c37d98b181ba0a54b3a029001d78457618000,
0x770dc2a8005e1ff80a058f1be6e50b0a5215d8682a4ac861f852ce86c4599ee7e0f0d07a54e16c73,
0x70a5421000211db6cc29ac2018214b711c77fe401ecaa650c37d98baf060479bf5d8d50a4001e44b,
0x165f870a3111df3a58467a4241d27e46071054006519d619f3a24467a42409e6b874052a800181ba,
0x811ae67d5a0a4000560c10191184825ce440a54f5359a772b09084b77d787fe058f037210aa48576,
0x860161851a6d9ed9fc270321e1c4001cde99b44a2580897461001bf52d586dded6f87342c400011d,
0x671f3a55712f5d5779c8102055e1581f8711a07442c737a43e25a661c4006d9c77ae660fc7400215,
0x8843e022152a800755de6fc840004a7a4271cd1a42d716c295880571d00068d905699f841206cd93,
0x1f8842f6920ca7c1104277cac00201561c471dff9047b12c9a771201d1f3a28dd24c845d97998043,
0x9e1e8741615e95100007ce8a3747201a432b14b356922f5de1b45e7acac000329e0220822035400,
0x8802735400100bda5457356963764306deb179286c21f8802710000755de101b77aded6c02d0f618,
0x5e1ff8163f9adbe0dc89771202b0740d9dfb304052c845d8bda5457355b042d28185bfa5c400021f,
0x2051ed7871e0115c00634d71a9f61c5db1bdb31017d3a1d57794b6fe051ed7871e0110000568aa,
0x201eb62df67f5b61c6015e2028fcb94fd0f33a18a181c5c6952a80071241128ca7a62d1cdc142c71,
0x1c40067d9c480ce0006f8048948072355b042c73185e98543e2b0005f5a33a0ea76d4b53857211bf,
0x6d9eb56080370001c58b34deb754846dd4b1c4007c5f6339db1c5be71e011c4001c6015e23f0b8ac,
0x1c49049a129e9480271cc124690b9f9b01c220a44723a0006419f42c73185e90d84a8ecdf001be,
0x4801c1cde91d03e25a5d1d00076e1067cac001b3370df3a2015e23f0d8ac22461a451a1c0329e070,
0x9ec086c02b49e6d16c430007015cce1d1f16d9eb34c70000712f6951c215070700019067cdf8550b,
0x63072001d1751d66787100158804807adc47fe415e44b269dc43d2062472374939824310c138861c,
0x7aebb37cdc745dd79843001f08a19b6619e41cdf0018c62119370001c5d91c99b679f71d0007f1f2,
0x15c7410dfd6fd4b561b77ad7834df68fc2f054005d8bda541c8561810d788fc37225dc480dd90c6d,
0x775e60a400aa6b3aaeb43aead530156819783d4f0a573915911010c419942a95a2b1b31c1f33386f,
0x798430006f805c49044b77029b20097ae17aed6c37d1a388dc745dd79840002739f6bb5b1355f9d1,
0x7b90a66127000506f5663a0007ac70aecdf0004b0de3b2a800770df10cdc632144657e1c000745dd,
0x770df0b61849db671e7f9cce8b220310ec361127000400a590b220342dc40f1e9340e810cdc61d68,
0x1dc4b829b22037103c7a4e810d877ba36ae5953a0006d9c79fe733a2c880c43b0d844b800914aa,
0x9c93f001273a1eb37c280944b11e1d49c003a04b0dc474ba73b22031bdc465a533a0000a0258752e,
0x1d17758f5300014147994a1162725280061d84459ef60192a39470010b16e925c4544d53028458,
0x7b67f61d844654e0004b11d2e7aded9fe73b22037103c9759683e458ed900c93f2914a53184b0d3f,
0x6d67f9cec880dc40f166529bb28d01470a65640010d877b90a63d58001e99b43c80c3f0221555c00,
0x83d146599597501105f6660cf5a17900187611ef43516286be9c8585d4007ac706d55a00157561c6,
0x5e44356187915ee8d995ae527001c66d67f9cec8802037103c599bb5d5d1994a1856179c87a5b058,
0x3fd5700182465ee4298463e6a0ca3b8f84b770304fc005cd6e6ce6b9bd780ad2715e804fddc56957,
0x12c472a9df816458ed2e7aded700329e66ea00adb22000b02b87557994589ec1003e955e40071dc1,
0x10e4748283d715b217866885e5c66d5666f6059b9bb285375f400a8aa459aa5598004fc43531dd,
0x7447177595b1527001f31d17d5cd6e6cd279ae6f339780ac57805c7100e87acdf0a02512c47874e8,
0x53a44465849f81309a0c5600049d4e6d935626031bdc465a5d6dc005b17e4d535002179f40962400,
0x5b219a213f294005cdb39154e6d9358653f60a884650a294a5000825cd6e6cdb712c4a7a44356187,
0x1620c6dc00439375b21728558001582954c10e4512caa5ce3b438365c56ca02880c8a5000a543971,
0x61050459ef6019261689874476e8001c5c66d5eb7b5666f6059b9bbb22035616e6cdc4994a19c826,
0x7a42761df46019261689874457500012e410f1e909d876e9b51d5f47c985629f1874476e8009fe73,
0x5d6891e19b7c9ba001b66d45c766437504a7a42761df464985881b00350b9f85b03295758009043c,
0x7103c659757be5d1e1bb654417e5d60020f915ba759eb7b67f9cd5961ec814203765f45983c60192,
0x171d99119563df760185648d5a25b066d297c996629f615cc36e8007aded9fe7361ec8142031bd66,
0x35592081dc7684b5f5f18743d5f4006d9b53fdf46c185355b0001735b9b39ae6f5e02b6e9d66d9b5,
0x47604209715b21967e88609b07aded09d7d9aa7f9c432092c88ee5f110269e84400184459806168b,
0x64e8e5f400439715b219608a5719b5599bd8166e6ed583a000765f464980a2ca5000e8295b76e90e,
0x765f46498f60125a385b28a8d5d400719666f6059b9bbb22035f4af9fe6f5d43c5d40042d052909e,
0x1243390c5b0007567ab9771b00005b61d829b45b001f44958064a8e28a6da345b16c007aded61d75,
0x63d7d780af678a39be7f7943c0c54a9645116c003a1735ba45641756d45c7658f16db01c83480202,
0xa001d0ac2e7da7b06c10a545d0005b74471719b57aded599bd8166e6eec880203561735b97891590,
0x866884fce800071531dd10e4512caa77e055ce3b7010e599715b1b86ee888f5384dc32175eb7b458,
0x2b19683e1316c5d3a10e5ce4552987609e98666d5f93029e8a0d04880044001ee4298f528005c56c,
0x3a10e451739154a61d827a6199b57e4405ba28a74c1133bc5d0003612a3b16c00a7ce7a804476e10,
0x5f8dc000e85b17e45119440ef631cc7ddd97c99e3a000865896086f7b9a13a00076e10658e70020f,
0x9118980c6f711965525d5e20512ddcae5f2ade366bc1f7d84a3543d616218b9c05d4003718c85119,
0x80d821bdc47b90a5297565954656a150578a8a3c2d0b4001c7551786fa056dc007b9194294a6557e,
0x381f25d5786ed625d4007fe0570c3558e2823975001e99b45b16c00208e75cd6e3a1b74d61962600,
0x5d400599636ec514e166001735ba45529828656c5f9105d4e8685db3a000595354c1b729caca2a13,
0x8999e758368d8aa816755985d002800d5dc8a04223a7c50c8c75800a89626e80077e3a12d7b77030,
0x83c5d7b2a13a10e476045c56c8521967da1a21825950a528a5335ba6e23a8f9c00c9639a95708a13,
0x3a0004391d810825c56c86688608a5719bd815636ed589d4328ec4b325dc3fc306423e2d000370b4,
0x1a36894475c00108309c1d600276a342b1a6775a0417d98a59800288529da8d8ec2e7d86962968,
0x7da150f5de5adaa6b4f9485de001ab3997c3ee2f7780075dda6ad09419a03ed48768004ad446b5da,
0x15e03905905980a769916694877a773416819e157916b3997c3ee38778006a9ad3e521790001043f,
0x58dea6ed8f411016019267a89a38a39f66e5b17e451304cca87784b11d2e7980077243374e8841c4,
0x4c0b880a085e1f000125289204a4a32067d8ee3f5b17e12cc85e13058e5b2a0b8779ec001c66f605,
0xa268e66df26287f7d9ec8668d5b17e072154c0a12e2771e1012063b96c521fc0076c6f15d895b17e,
0x28615b3200964170c62716c000cc249da6f144d042dfa000aa6f5dc1fd8c7c99eae47f0010460192,
0x8ec5b0018c60a195956c5f9144c1932a0a7a2a8d16d8041d9e7ea4312ddf8ee410d9c49d8ac84c51,
0x4c05b001785507f16de64950460192a268e1d19b339f2629f67b219a356c5f81c855302867659836,
0x6405b001ea765c61fc0063c5b80a058fcaa6f4b8770bc47eb9601927ca89a398c629f67b2195b17e,
0x7c05b39d956594159978551c480de6912402a20cb305b0019063d297980080a052e1660020f9145b,
0x8fdc42f154a89ba000b45e2a2729667dd1c3bcb400154820e554dbd2e1f7470ef2d0006e8b45cd6e,
0x3bcb4002a11fc5b685db8106f15d735b9895b17e450b4655ba5e154820e554cb844d0d3bc5b001ff,
0x4a0b052d4d201ec001baaceb43ada264523498f26e800790e65f0fb8e1ba000e919e833a40044d0d,
0x8e5fa001835559166a0e949c86fd527e80048d284acb0329a05556920155002b3ad0eb6899148d26,
0xae1cc7aded1043fb21f685587a0e730f466410692302488580a3547704a26e9ec791fa499346696d,
0x669488e56d804006858f76c6f6ddc4626415b17e4511a2d0a816243a10e97e907404ef7e800679f2,
0x4196a6346a839cf001916694863a0e949cf52000805556459a5a58d83a52721bf54955001264d191,
0x7d5b40024c4b57f81c0073da33acfe39a013ca4c4b57f73c00aceb43aceb00155521284acf473da0,
0x16a6360e949c86fd5281c00499346696d5aa377f4d323db188db1001a36aceb3997c88e072c1b4,
0x521b468cfe3ac760016a4a06a34d066d0006d16a1a9266c4eb645b1002071a86a001a06699d42611,
0x90d049f6736156c5f9b2091f345101374f34688c3044fa0e41a2990104c77d98a0f5cf1da20845b1,
0x766b87aded0b615861877bc7631db29be730f203024760010d5f98862603a1c3c31c002a058298a1,
0x6d148000580860c87c006c5a33acfe85800912402a20cb31fa001cc3c4ef7d1cf0020f914aa771fa,
0x520004059517cab766bd7be2090eb87b42db208c13ced9cc247ce8a8441e7d83d87e83641b185948,
0x1dc52148001e97b43e231b52c9d9a0da16c400459855218f29a0c765ef122b86bded13e8a88014,
0x1d8e76ddc480d895b17e4511a2d1cf7e9b161d166154812c35830a64059517dd9af61d11c3d7c476,
0x626033f1c48261039da16417d7bc4f6c4005b17e451163ce09469a1766bd7bdb5306039bac852000,
0x5c590294ff6d4519b9b10016e5e1b16c4005b10e5e14852000631877b5b5765f26c1b0001488667d,
0x9d5c66102b2840980def434061566f858006c5545e10e8116c5dd909d4ff3f1b1000e5521b143a04,
0x5c5a1295ef6d40880e6e0f0062866f6c90d470ee8b4005e10e810825c56c5de17865a1914a59aa80,
0x6417d13ca27bd8f4118064a8e5f4006c616550e5522178662d5cd6e9158980ce7711480010e47604,
0x83e41a38a812c0b779b10021039e0fa38a23a28d28615070e8002199f58980c51141c48261039e45,
0x6d5ef9b8c180ec88580063d9b6c5b1001db15dde00190338e871203311b14a5969068e149b100195,
0xf26f3a0005cd6e5e1545f56c5f9144cd164c18077993a24ce8599b6c4e8712037e8e8001d9af5c6,
0x183c9f66f561b252000815483a10e5c56c85e19295c66d66e0255880db29fd8445980a2d927bc06,
0x4391d209715b2172a9dca20a56d57d9c67f285b243558470ee6c4006102208116881855f40002203,
0x6aceb5f0fb8ddf5721bf54a2f0021485e7d624502860b685d97bdb56c9eb31c2d8b400394761d800,
0x94c0068ec765e4c000eb8dd835fd8e4d2420020e949c86fd528dc004d16d8ddfd721bf549fd001a3,
0x930eb94e8d8bdbf5fd8e60d346fc0083a69721bf549bf00069052206bd012ae375fd8e4d12d81cf2,
0x2982f7da11404fd9740aa346981da3645b46d0003ae375fd8e4d12d81cf281c0065a5d12c4a77211,
0x3ae0794e0f2a24c001a36456a4a06d1a88f2010659cf49300082d9364289339bf83caa8fe8e770a8,
0x1dc932538320f1228a1a414a0e2008654000a816243a0c241a68a94c0064d90a268d33a111a64c,
0x855b46d00063d9540666002442a20c0d46e77260001b40225412c492aa0c2990117e1d11c3d7c5b4,
0x3a5f26d55a7b42d86253092839086968991a56015a52318cea2c1365908f23c00766bd7bdb57b42d,
0x3ccef5991a980b0686662a9dc23c76001d96d1c62c00082cc46d18f64a6683d01a24a81619e84643,
0xb42f855f694c247ce8362808845ef9099e6896b5a4ea23c001d9545e26b8b56c5f914458b460185,
0x999d9af5ef6d5ed0b6159500823c0083e3f2a05829a43404ed23db57659e1c846091e923c007aded,
0x100006d55a101ed0b61594c086ea425ada210000766bd7bdb57b42db221502273950b0001ff9ac8f,
0x7c06f6dcc423d78551c42c18f64a6683d01a26412a05867a1190ced100747c84a7a467092839bcd0,
0x628d87d8ea000a2909da644e9001d963e6666e0f4068e7c8a828d8a7d8d89dcd081d9175c8f001db,
0x404ea3a5ef1aa8d2880813c0a9740a0006981d9168d445a86a4190c3d06a0019b3a568a34693a400,
0x284400004064d90a26113388f719b56f55a7b42d8540a39e666ddef930b013dbf0280083e8e2a0a6,
0x4490f548b93a4001042f8ecb000196655e623c006d5b256a730b6152846a001d9af5b56c82d85673,
0x86243284b09ddd41283a7a4249ad780ad549f0520a9e696ce9645d73a4003ae377917f5ad343c8e6,
0x64a898459b1a8747c8d5629f687ce976e846dc0c30e0fa54671a68302800640ce23e0fa38a819e15,
0x2800a10c3649d9af4400b501a0c5f199f18744719800a24478752e7b40e0529530c007700a1018f,
0x4cd164c1806140a9166039d78551c480dfa028000284b2a835830582986664d9065a894a44717e1d,
0x6d5eb0f26b0b5b2a1cf400245910e72ac6f505963a4004c10d5c6882957d6d5b29fc660016c5f914,
0x8ee335682f6d000470a35a98f4118064a8e68c00765ef31db57ac2d5a80039c6f7108f551d97bd78,
0x2a8e71bdc465a5d02800621843d0aa68db4765b56ca7f3d00063d0460192a268ea2d9b28c0b059f2,
0x174004c10d5c68b2709d9f45b0005d16db03a1b15cd6e1d80a852179f58980c50284e93d0667704b,
0x2b09d0025899178270009f56e43a045c5906868b4889c1d800274a3a3866001b29fc54a2c9c2767d,
0x10d26e8e3e0e8641db6dc6f46acc99e5e3b4e8001252709db3267978ed3a000802039943171267,
0x1683491a1a695a28f4a105468ceb8dde460e013d000645a24996b48cf268c006422f5adec790f4,
0x7ce11374f43cda13e11a94e83a386926e956c5916892648d693c98d2f5e81d8003ae3779183805b1,
0x71178550bd0018f411e0789926799583de52a8b07d8d1198765b10e451735ba736c8e82a05890c24,
0x5203d8b992a541006a7b3d0005ce45980e75e154712037e8e8001a176e047306f5ce456551c7ea60,
0x65673471b216c00438824dd6c864b07d9480f62e6485b1745b000e84388283d715b219914b07d858,
0x640f40010e81171a559264d3c3a4005cd6e3a645b21959cd1c6c876000762f4f416d735b8e9916c8,
0x6c89c626cc5b26797914375f309076002039949d7109c76d90270009ce6b9bc095e02b27559991db,
0x63db77306f5b9e078989b22cc6796c9ce5e468243ea8a1d8003a56e1d98f781e26799583de52a8f4,
0x7aded54c2d8545b16876284a08668a5b10e5cd6e3a2736c82499a0f2a8a890c5b00076684bd76e04,
0x325688ec7c2da802f40054e646d5eb2766eb209c00195659411d80016c4312caa49c5b001c66f6b8,
0x3a00080c9d2f5c496610144c99de3b0acb6a00bd0025e99cac3b5b7468dd00203275c4966102b08e,
0x434e880c9d2f5c496504840ac144c99f63b5b0b6452800ac2e7da77344d25a07600189b316c450dd,
0x7aded9b812b227b9941a146453fd90270005cd6e77978685541da455318f641c6781e2679e5271bb,
0x2714c774439144b77c1ab163b7019e0c95399e806c849800347ce7b11d2e7b4121d800719536d5b2,
0x4e05158c589ec1003e95274006ed536c8589ec9c000764391d8108283d715b19f686883a537071bb,
0x325dc3fc306423e20800531dd10e4512ddf8edc00ca809d66a0ac367cc098002211d2e7b42c8749c,
0x68d6b3ade43600023968360d17d8bd0010e4760420a0f5c56c85e88275c62866e9d5b50c9638ec4b,
0x2f4ba9d8a0854675a08b23a7722c0041125304bd9dc2b22e765a067855ba361a066909511aa2f400,
0x942390c25002770ae762821519d65340cf7c51a671c784c8e0020080dc4840ac84c31964513263b,
0xb203f854a0a2a760d8338ee4312c25001eb238a1144a319a159668e05c67136258880d0327275a96,
0xa59ba844d8094000fc41855f63456534069231e99bc247ce8a845ba36069000ac84c8e000a7a5425,
0x1a40054c8b626cc5b11464c25411251988e6ddc49664112e433b4699dc2b342809d9680c04f19e15,
0x10c250020f9154c63d90718a8781e2679e51a5b554c256ec25001eb9b851b220080e59710312b213,
0xa6e9ca7444029d11c45b81476095a1811de02800209735b9de5e154094e76548f71203782c57e84b,
0x95ac56b05b000ac83444001f27dd9b64980a24250004349c4b054000040200dd074dd8ad86c0569a,
0x764040005b1b06c0000aaa4ebaaeac1d8005b9895b17e4511a441cf1b00074471531dd10c1572c4b,
0x9346c0020577978545c771203925895b114469cf1b0a88320f92049b31dc2ac314063a9658f72c04,
0x6510923c0080c6f209c42380012e1d11c3d7c48b000ce67df39744a20800299af880d50528a13c08,
0x3b6430408e0228aa344a25a1d0f5f18448f3ae37aa97f63aae4d12dabcf2591364c8c629c0065d91,
0x29c007647f732bb719ce7aded725877bc2d854a19f6735b17e4511a459806146c4045f2ac8b77251,
0x665e94825d42dcf404c854d87411ef6a4ac000a79998f655cc41c253bd92629f64501e5b214a5418,
0xab191688d5aa92380569159746354b21084000ea19e77a0cd02f400802031bcb8711516fa5167c8e,
0x1786fa6b59a51469b354dcf3b5b01624341180649a961466a2684844bd7cabb7b410a36959080c,
0x64866a2611325f21c8bd259e91cc72002bb37dc97b6730b61504283a348c909ba8b2ac246aa7b0c9,
0x10141cef2100067884545c79451a73ced90c726a5ac4124a6c0bc54c72002082e1536c05841180,
0x2b1893116c5f914210727647faf6bb739ed6c02db22159ce51469ef3b40890c10a28e32584a93872,
0xaf6bb739c97b5b01602db22159ce5146a55041ef66408a0e8a230e312a4e2980029e0f2a9dc2a0a6,
0x64a9619a112f5f2aecdf7b42d86010a3695909a25a4634d12d634563c974755e7591c829c007647f,
0x6c0588b03e1288c7f283724a6001515e1be9ad669451a955b354c8373d996c0588ea84412cc5f580,
0x7da460bca60020f2aa45770a82b1893116c5f9142999e29dc7711ff9451a955786649177e082e153,
0x7b5b017e550b615411ef285859f67322e207716c042512b21f4699902283a288c129518757820c3d,
0x68aaa53c631952d29800739cb954ac001952add9739cb954a7000a6654ab7647f912bb719ce725eb,
0x298a783caa915dc2a0ac7659e7c98c19e15861f428588600ea6498a7c67d9de1106864a369590aac,
0x765f7095806498a7c5f66306785618844b0285889de7d06864a369590aac68aaa53c631952d29c00,
0x2b1eb7b5532a20c0b41f855f661daf2843d9f56c5f914459a96146f872cc3240083caa915dc2a0ac,
0x3561c0528ab304f934a7000c97dc256498a7d81ea5418852185b02d450f36a51a388c9001bdaedc6,
0x9f4a13240029cc97647faedc6739cb2b1eb7b5b06bd0b2a20c0b41f855f67bca10f67d5f91661620,
0x9357880acc0c63a29c00781e26799583de52a8a895651245515e083960a600072298a72107200217,
0xa14086ea110580c26dec87aaa09eac6c4cf000a672cac2a20c0d5dc29dc47fd7891e480c4ac00151
]

private def ch_2_1 : List Nat := [
0xabeb1ac952570e639800689916512439c000580c8780c000f864a8d36000410f8649a9a3689a568e,
0x318ea000305ece9001c4245ff80d7833cfa360e6ab1a2646aa48d24158f05352834ccf000ebaaaae,
0x21a4e3a696844ce1be850329539ceb8dd7f3a8fe3d12343cc02d5522d4003c0f2460f40015e4d932,
0xc4b53e1926a4d136295a268ea14a0152112880c938276c5a264601555233c872001043ea8a09ce3,
0x7aded54d1a0b615861c9286732b26663e0f2a8b0771f6781e22a19e944ed90c1033d515e202961b9,
0x440847319e7c8b50014c5298c60a195f910731d9095f2678ac000c95b1141c9d11c5cc6f6bb719ce,
0x701df8844a360008ba30128cf0019e655f2731cb442565f9ac6246f300007750a631828656c5f914,
0xdc3577e46700308c29611ce700236adc1f7d83d33dc077e21128e7000aa772b98dab72c1f60f4cf,
0x95cc72d105fa178658980ca01bdc4545786fa7495577451a9360e77724f12d9f974c0002b939c4b,
0x730ef7c9f767872000041c8ac361202d4c0010007b9d960a197317e441200001510caa36000370c0,
0x626032806f711515e2745dd146a5f472950701df12ddc662288d8417d84a0f6211c8005b17e45110,
0x9dc284b9f106819a54180580c879af0369fa101a00047135f1a42890f40906677134003707285e19,
0x7ace2a552e7c41862e341c800856180241a2005661a7322c283000052d4d200800029f724ac001eb,
0x7120342e5992d89b320c2a8375b25a451ac134ac39aac23d9165eaa425033c1744a1e13002d07017,
0x6d5ed5411a61dbd72a165453200072749201c8002d4721c443731cb12ddfb15c0541ca6e15191dc7,
0x889c1b312b681ad53d23490682ba9752dbc4f0004252b6ad2b001cb6e2594dc00745d95f87f719ce,
0xa128e15a4c3e01e21530009de760ad410020f928ba9b67661ca1b20a3855eba4c3e04c079ca21,
0xa02762854c855c1b30398325989c30a5a1153c68551979593c6453c00142485ab550002e8b796d52,
0x459f76319e7c94c001cc2b1c6739506f5ca599de92551399a971203ab116aa9826313741d9e6b152,
0x88868a5d5465dad9599148d242b9bc52c040017e4f14c4f0003cda91ec6f311502e1668217855400,
0x39907411e271203ab19e6b0fa706cc832aa795529646904e809d8306d4a128e15a5a72a4e1101d4f,
0x8e221a4002e8b6a007200004a78723256c451325553c1c5cc2b1c673950469bd599ca77a494dd51,
0x39904789e5ab0fa706cc832aa1a65e6d472929974ad546694f1a215026765042b0cdf307df69bc3d,
0x6256c4511a2d1a973d7e47c71679ac1a595928ba6d5534dc7241069001eb9bac82e800a79502b137,
0x9141b6b0ee1be85b20549ce95041240019219a7d5b09b4528e3e0720020577978545c7710e580e49,
0x626c8b316c9ce5e468243ea8a1680080203711515e26b961b90c50b978fa0928a42c0072d8f95656,
0x1c9c961d244110b00071731c6739bdaedeb7b51c4355054d9e655c92a8b0771f61c924411e21690b,
0x545785de7442c006799542df2631f464872198b49f5145b072001cc719ce6f6bb7aded435532c1f6,
0x7198980d825aa05711785445a000691697e8667d625821406f6a51f7d0726f550168005b18980dc4,
0x1bdc46a51f7d19e6b25d12e368a04a105f60f62e885c01c800745201a400169d17647f5fa14865cc,
0x23d976b24b136aa425033c1744a1e13002d0e41c7ace2a552e7c41862e34300005f8dc8658980d82,
0x700c0815de5e05b5455071d3701000360aa0dc358329e540ac729b86dd5139a479691a71203ab191,
0xa54e25d0187d9e18d18b1680015d3716d50168001100442d142d05a1a4b51c87110dcc72c4b77d1c,
0x168001c5dd10dcc72c4b125df832c50e41c168d82a837a795092cac6e0e691e5a6448f65dac42503,
0x5421d1e847772990c069001ccaedb54345754cf54dd164062c6a5ac7050816c001a45a5f919440f1,
0x6a46977c0b149414218269a2c1a400706cc832594229007013148a266c749b28d7c8270b19204680,
0x1d28d7c82738d92629f689150a61851e21da0447770189463b04c2a0da6c9f0b810a991c80015e49,
0x629f68b1c1b320c4201c2d1a919ce254298060bc9287200101210f18b1c1b320c42290070522899b,
0x6318a7d8846558faf8679150d19084001501e0bc4364a3b01e422986a4183888400072678fd7c98c,
0x2ddc9dd981e1f22b0000958faf8676481c434b4a34a2420bf77e4002c649dc640019e28cfd7ca77,
0x7cc741d000434f12b1dfb320ca401c66c74a61f2a658a1e1f6a04182aa3b770360a8429f02a0004b,
0x2c8e6ab2aa1d02709a0c892900701312c0b149dca62519dd08844ed6714f90ce21a0631950f0a800,
0x4cf89c9043d4fa97a8a0902a0017e0a9d9af42a0005b53180a4c691c884191500a8f53b0b89b0b1,
0x71dc47fe034683f0f9eb7a45a0a9d11c5ccaedb516c57925534dde07899e26dac706cc832934201c,
0x9683119000966090c43067e964219c16c00314942ea0c966099241367e6c4202c67280a583016800,
0x54dbb4719e1925e36c640002daedeb194008145a802030b092a005b3dcf6849082d195541bb2da5e,
0x7adb554dbb9787216e59795b8190003b19979472000e1b19f37959c699081a400144993d9dc9b9b5,
0x314ba825b5691531a5e2794bf16864001b869a591a400802030b092a006446a099259f690698301d,
0xd4d80ddeb541b8919bb211f3378e397a5a3b0640012e11c840020967c6984950054720006581464,
0x3c51a144c5802760b0940002d194dc465103c51a86899692281c800191dd10c4b266c54699e1c82d,
0x54153655b57ad07076be2d000698694215054da96c1161a400144f69b90d6d5bb54cac0011944182,
0x1ca05250ac46a099259f692121a4b46ed0d404f5411806a693420a3665dc9ba3512c843869019000,
0x2459b86df2a658a7d9750608fa54690011a8264938ce1831a9a401d7ad08665dc12c841a4001917e,
0xedf65d41823e950ec0025069264c53d8f37720080d170b0c17a4d438ce18307384908a401c39999,
0x6487200051264c53d8f37720080e7745c2c305e9340e33860c1ce1242290070e66649166e1b88699,
0x465103c4ef45c3b0011a38ce183212a401c66df26318a7d872060e26a508665dc12c842d000a5698,
0x5b0e50aa0d0edd1765ea5fabd0b605250ac6d5ed4698785804000641c4745f94c600690b5eb2d03b,
0x2b02a0016c85e195bd82475ee7187f7bc0880c060f0c99bdb24351c3b82a0016e0113a5be1585d51,
0x85617196055fa6e435b56ed530ec00745d90a90e4456f856175fabd0fc2d802038157a0b151b0ce5,
0x52c7f000060f26f1a4000b2805dd51925c177c1d8320f12c417703103a3a03064000fc738445bcf6,
0x844218800ea380b8ec2e7d98a8cc168f47f3ad613f9ae6a12a05800ab1a2aa9691b4634c51b1647e,
0x5de800ae7b05a5f0ce3584494ab1a2aa94f18d314d0591f94b058003ad613f9ae6a12a250000d235,
0x4b2a8c319000815bb54153649b5615b2175eba268b2ea6e802039fd9b284641a62c55d51935b9,
0x40416aedbd7ad5054d92615b217689a2e7f66c64772518446b251a25a4631b534636696b9a84a816,
0x6f951174003fd118196c865a66090a0ec007183b3fd118196c85217865a65bd8241044475806b19f,
0x54c880005d834445be1585c2d5b069770df8a1f3679a46610786980386901f8002648854469001c7,
0x2d000699b98c83977e3a12c17830707cc2605c0067da4972ba12cac002bf5ea003143e7a60a61dc3,
0x3143f0f8ba7a4b361d53a85c3a78ac83417409ac2d10763dc077e4f12eb98a0170018064abea341c,
0x12ddc662360cc3497c160011944182865bb5b10e5be1522017544c5146009d82c05c005eaa28026c,
0x5c00058dc0ec7e814175fa178656f608444391d8110a71d9f545ca5de6aa02756100980153701df,
0x5550729bb6e20d86a578f4e43500d40a1b878ec0625ea542406682220000d832a007e001a66b102,
0x5e045be1585d6c2215171c99834170017a8026c0f8ba124397a60c2cc1204c28211f17ce961fa3b,
0xafce63149980ddc13eac65cdb246aa97acf8859123c457c50940c3d52488001dd10c4b77ec57019e,
0x6b540014006e23d036200a1dc844ac581a76a9ad424b5002ac65d91aa90953daa1a18b9a0ac00151,
0xfa0aa9c77331f6a007c2182b7ce77a08058862eb320c3e25e04c232d63520e118f4ac3ad603f9aa,
0x5b1bb4351c26d9e3de93aa10284995a7a9fa840569999794050021a3521b2217aa8e009b2a5a983f,
0x6996f7811d6b005000051760d110695be1510c650140081417718fc73a6e834446d56f3da1585d53,
0x4550f6a9314d067634d7540604a9666f1a852e6917817000225f4208a41600016014ff446065b217,
0x770170585030a7d132030f84e88699b30170004b21020001dc94611252acaa94f05a880606383c68,
0x178000b4177ac17000e555ddf8b04a08c0005d9ba3e89059dc648872615005c007c98a621f17d820,
0x802030d046115e99f0270ea248758511400022cc8b07c001a22a1314d1762a58d79c600015054c5c,
0x118007725198416a228f66df2629887d81883cb07ac1317845a64b859a001e0087a67b090450007c,
0x7ca9962017000987c98a235f17ac20210001144b119eb7b4278908b6144500028081f18918a1d5f2,
0x85e196996f60844475046b19f6010108d515de6a05c45140c29f44c80c0813a21b308477016a3d9b,
0x6003b45e1a6a417000d438ce18310284a900719966e1b7c98a631f61c8180ec003fd118183b5b214,
0x9701822a8122000059d68f40d356296144e000e3665021140005c5d834441a5dc5be1585d6c5f94c,
0x530f65ea00600c2211dc4366c0fc3e7a69309a0c88427a401c04d9b7ca996298c7d872138fd2424e,
0xaa94f18c68455316a89400044439c75b1519d57724000395512216f4396c5de752200085d6c5f90e,
0x9e900701366e111c9f2a644e3f5026e63d034d5615531e281250eb585a83f960498b43ec98002ac,
0x1e281a08943ac24586433f97c03dfea34fb49a387089b00045835c75457a8026c0fc3e7a4268322c,
0x20d71db65457a8026c0fc3e7a4268322c09e900701366e111c9f2a644e3f5026e63d034d561553,
0x3f9aa6b54020c002b1262b00060cfb83a52579c82d4002b1833ee0e579c22b0004d16d7fa38708ac,
0xa401c5459b844725e88620e007ca999b2760fc3e7a4138b0278f44e034d5615531e281250eb2d4ac,
0x220002204620d82630b49d9f25408520c0012c207c4466299e7c846001dc2609b38c3b3860c409c7,
0x3ad602d5aa69d0626000835c75457a6e6009b03e7a4268301c04c728f58f54078a04943ad60584fe,
0xae81250eb581613f888000e30ece18310271c1c544725e9b921a009b2760fc138f58f54078a0494,
0x581613f89800046771987c98a631f184498835c75457a8026c0fc3e7a48809a0c4081c288722d276,
0x9b03f0f9e96298c7c42683211070721320a6984540898288830004c22a77130002d2760ae81250eb,
0x255e99b026220003f26e2416f3da1585d6c5f94c435803ce9345cd420c8839484771516617a801f2,
0x661dc08a2412c22000e5544885bd0e476042417767c09802800cc3497c8800217a416c5f90e4657a,
0x66e9e221500896f85617a417e46582b00859b66c0982200044439c75b2195468f609774650a9a984,
0x88ff446066996c85e195bd821111d08d9f545779d680026000cc3497c0400083371f2679f709580,
0x11155ddf5b21912c4a771828b198014000040200dd074dd8ad80a1da9aa6c040a8051c47405e05,
0x66df1a2592574055b9c45e203924ba6240906d359dd41119dc0ad8202198a022c1f1c1a5a590c017,
0x5e1de54649339c480d5f2e9890246b1185e7717e9dd301e0a88320f99a48b323a0c4220019e7dd80,
0x629f17d822446064756c850ce57d9229418a3823545779d68002c368ec1700157149df08c005b90b,
0x70132a046179dc1ca72436112bc7839a812502a001303395faf867088005bc4405df23718c7d180,
0x8b14160817001f26318a7c4220a8e33859c83108075eb665dc118300020d57dc480ebe1adeb0f9e9,
0x5316e5e07b60151926930c19b7c689a401b7ac11119dc355980866c0c6596660d711c180ddf0f80b,
0x2e1c44c20d384210003eb322c0c000608e02166d4c1873529f594210020505e1585d6c4d57e4451a,
0xab194aa83064575705d691c5200109419a035d4f0c00085617a416c4d57e0d5dc469980843080203,
0x61e9f594210007c14a961480038d994a4830001b7ae7704c2b1485200048b322c1f00005a7e6cce6,
0x84005b8215bc447110b7fe0346978624094d57e21df077130660b8920839441b9dc2b3405260a6d,
0x1283a9f03a002468ec331283a9f0520019e7dd8066df1a258a649f9a795057421444055b2171116f,
0x446065b21485d6f1111d3395f648a5060aa2c28e7ae61944231785c545635ddb99a8ad148bc0da24,
0x955b99182f0dddc944853386f389884c21f19e15a0c093427721c001ac5c7ac5c0020c29c85000ff,
0x19d7e1550d1540012c2011ded8742722000338de1bd891f0098317e03530a10bd1910190c551f000,
0x7fdf05e15baf867088005455d4e978648449ad0b6cd1a58d853545c21d8f222513787c8561790ebe,
0xa5c7c3899c665080a8000609418e4a19d1543d506a9cd20534514d71f0009442a0a800110224c1c4,
0xaa0d38ce18321207072060e26719942022001c47fe030f9e90a8e338473830e6072ac1caaa53c68,
0x1182a57e5119c5e920b80a800338937c22156ecc830670a800856170b5eb5b17e119dc46a110893a,
0x7ae773402b204e3184ce7c28354cb205c0057e512a0810001e060721f00083e94060460002d0f9eb,
0x85f23718c7d180629f17d83a5b8550896f111c442dff80d1a45178624095f9300aa181f20f2a8b0,
0x80d926257e086158616f4c0812a0207ae492c01e0629508400194670fdeb9250d179bb084001d017,
0x9259c67c1d7ad08081dc66421002158616f3387b7c2bb7ad5b2c19207818a54220020d57dc442dff,
0x8e9076e0610019e6610715400aedbd7b55361c3a00217626035bdc41102a0018a66df6084221947b,
0x999bb54c5e1a8ba19c00459134bc3a8147b9259c835c480cba0805e771bb1555f2060c83e66b3195,
0x19c001ee493399f5bec67728c081eb07c1b7d8870020d57dc47fe03af849b31dc5be514c2480c63a,
0x41c1a365563d017b1ba088008320f19c87195bd0d6157715b54d6f11130921c480c6a0c6cc99a3a,
0xea157aded089f656d535bc3d64985110ce451303b4a12a0589cdb36c8e6a1683ab064232aa90e21,
0x999c195421002492e8a81790d6ec6a000221ee49670ce67d085be15665dc075eb0802200065aedbd,
0x2ca389022000616019b19c2108a0d57d68711ff80cd09bc6a195bd855535bdb24c0a82044b2a9df,
0x155dc2e84b1d428890280018062a8964a9e541bd816496ec1b7ad0d6d69f594d0231e99dc2728693,
0x2159b0d40b044a01c480c6112ddc6645b1840077e247043967a5916e276e0610020d57dc480d9e,
0x58965184099d861000a85402867c967a42761c735946785461075eb04c280016f286760d8b796c67,
0x924288320f380618355f712036c195b315341db863e3a08400258e17a4449202761c73099c480c34,
0x87a3b0e0329ea96098220002a5b1355f91a0853a5e1ff111c408400085f17cc22459136098c0e87b,
0x7da510403d06e958b822844283ad613edab4193e69c22001a25a56b1b4633d1120a0007cc27129df,
0x99a46955b90e0009f4c94719519832001164117e61188865af63d893266aa151f679952a8b0915dc,
0x4d12d63574159e72003200022601920ca895f99b4c038088008320f0d5dc99885184002a0812a837,
0x626852099c7c62e0f42200180649850ca895f8ce4c2852a0647724384410a568d90aac68aaa53c63,
0x425036acae590974308027c3a000283ad613edab6a1060c800196bb0ea187aded088ed0c9165f984,
0x19e6553f2a9dca3e88a5a28944070c62e8e84a9743a0a0eb5857c6adae7ee31425c20e8006819a,
0x12caa11d958c08700255945b90de461d4007ad5a08067001f17ccd50e8cf01c3d7ae890440f9103a,
0x3edab6ba39425a70a00021ddc156112213fa20320a0eb959613edab6b93e425a70c800654e722000,
0x8a03d084001d4287cc3a355850a00019c32601926159ba2cd58d84b0de5d919b993e110a0eb5857c,
0x6cd1a451636c861088dc4d6148667d626746086f5290a6bc282099c67df17ce5d3544b771851562e,
0x8a005001b95de6a611536edff91a740dddc018558ba280f4060016e085515753a5e202814449ad0b,
0x8844b0f47001800014877707015568335f60183d5462e13c05001f17cc065444f7040577e2e12c3d,
0x288055755f705df661dc12c050000560192a268ea2d95061f6019515de6a6100e898050004f705df,
0x62de75f0eb18063014005856b688280019503a33879af0880077e21105f60f406000dc50d384650a,
0x5200655d515de6a611166019261689a2c647719b946111716832ccd7d82283c286b9a8425aa5a4d3,
0xab0591e6aa5340b000eb57970709f80e8000a07f3adae6a17c425e18d18b0c800016bb6f5eb54153,
0x611b27a4069ec0b345f6104180ba3b02c005a0cb335f6089471980b8cd8f8f4326819d485096a03a,
0x654187da5162ac27ae6e01958521bb54c22001516e5779d6809a958024a18002b0b1bb9355352067,
0x5de759a958611bb54c22001df8e84b6e25154c5e7ad48018230018064a89a2d9b02dc108ddfa384b,
0x925c177c138323a12ddc92031014005415d57dbb705df6790112ddc66032000224590463c2355d51,
0x5c0005c213fd118196c852178656f608444759f016050c8224e119529bb54d846ca6a53a7e5dd51,
0x60984464210019eae63047d0763daf93cd56e63d0468901c905bd7a8026cb320c16007001dc8a055,
0xfc22001eb6d96319df305c4b77c075a0214396f5ea1585e000f8d47a57e4cd8701c005b1778666a,
0x891d4396c5dc21866809a963608ad0c96867ab97722412c07000d91f5f64f4d20c8005bd7a85600,
0x678070018064a8966d68105eb8a020104000891d2410e364a45b1770868ea2e6a6540e8984100007,
0x7ae6e0890e5616c5de176ee6a2855344d84164006d556154007d14c60a195f841000dc104077c825,
0x82d1d439582916c5de1485e196ee8ea2e809a98254c18039f602d8562a205a1af1f52502c0010455,
0x5b17e6d81309d3358ca261502881b90363d01c0047490438a45b214a3a8b06060000557acba9b822,
0x175c7815515757801c5960192a259b02c747c98c629f61816f5e82285617801eba4cb4afa6c0f9e9,
0x8a1585e007ae932d2be9b03e7a56c5f8c504c20770b309d330ed632898540a206e40d8f40b0020d,
0x3161585e005b17e0b03b9d9336080b0000b575c71117a3160002c0064a8966df26318a7d8605bd7a,
0xb12be720ec0002c3b4760467c0b0016f856175b17eb043b000741058002d5171c99145dc1116f,
0x13de96029328a120ec591d0e1832900719b1c9f2629f60621b671994200b001b554d656ec7a43459,
0x8487c86d9c66508180008140b5b978545c72642a145dc1116c5fa6e5bcc5856000b27660933458d4,
0x85c655b17e1d041600647c98c181333500b0019e6619ba40db385298699f190006318a7c5f64cce3,
0xb56c37e287cc6419c001d0417c98067825575c7265dc1116f85c645b0660000b17469770445be15,
0x60067814705bc4471d515e11d8119f19c00856175f919441826ecb4540700005d1a5dc1116f85617,
0x5be150b405000705be1585d7e46510609bb54d877a66d0fa000b0790004471d515e11d8119f1c000,
0x856175fabd0882d815511e4516d66e02c00110708145d01c000140702cdc198671e6051746911017,
0x83d91079977d93b048004760467c670016f856175b1355f911469b5195ed4e987546161980001d6f,
0x2ad011a40038c89a28109823f1b0144048b2ae4307800544e67108c259f3ab28a33aaa042837e812,
0x2a03d7c5f68442f919b99548f3ae376397f4d12d3a8f2048002a88b09c14a28140026090ca883c6c,
0xb20ba0fe155fa736f408459306c9b354180614125e1ff7101e051dc1a410a2a8d128271220c93a1d,
0x865ed5b135439b76d8120000b1984419d6e42d1a450ed049ee4d6196080b001b57aded61def23989,
0x83d682acda40414002052ea035e1c4544690005d71e0554578120004396c85e195201e001ee60987,
0x8305f2a1011d46c04800772512a20f214ab1b1011000013c8c0a97e4593061440051dc944a81ae0c,
0x126d5eb7b5877bc1e5b90b1211a1a4656f61586150051515e26b6c8c73257e45985100aa22c35,
0x545875eaa29b0b3a869e2d01712ddf700398c80b00005765ea02e0d0496f19a1771d7e546bd08805,
0x66c957a4b4a429e09a6cb005d0d5dc8346404800718dc465354418270dff80dbb0fc3e315eb7a6bd,
0xf8c47a4268322109e9004d9b57df2a64b46304c4cca240a5c6e4c88f44e63c14000dc465357c982,
0x71c485452c5e8228026c0f9e909a9066df26304c4ce0a114170020d175c71226e5452c5e8228026c,
0xa42210703b66e11244e67c908630602359c1c9c480ce23109405c0005017191f2630604ccd405000,
0x4e8d45441783651711ff80c3f0f8c47a6778850d0eecca419b7c95f170785880b000e338496831e9,
0x669a54a814002ac65191aa830048005be1585d6c5f80b7647410580a4c12140c2211dc051114696e,
0x9dd9e66d987c5b30f1e9a269062827064111b9f9874123aeaaabaaf051616ad7c8ae2314c17001a0,
0x88cca70900098001ba3ca58e90780085617a4d6c5f90e451305b8c480c6f7115193578074817ae6b,
0x6deba84117e6770f0197a62109d878742604a450787c8602c048003ad61aa9ab5f2ae7eeaf7362b,
0xa3c16050005b90b9f5145f9303120080c6f71151935782a08159a6ba799e66d987c6a26cc14a258a,
0x1776e66a051f257d8a6208d7d99229446060522a0364344c80c088867cb3042a64140019e66d98,
0x80c6f710ce7c65d628c87c883660120025105c12444ff985575b21486551608140480077e2112816,
0x6e5856124f3567a0340d0006738d6e0a98997414000503088477016048675b90b9f51a5f8e34c0c4,
0x661dca784b77cbe0500d4451d55ccd544215969f034005b82a625519365d5e20535a6b0ddb391965,
0x71c5d1209001e055450e5dd6c85e80026000cc3497c0d0001237135852197c9826791942943095f9,
0x718dc05219609ee048050016c4d50e120140010a701df12ddc662288d80612812001d91d0416000d,
0x6058b53c0d0017c5d0eb034005b82a5e15102c000040200dd074dd8ad80a1da9aa6c040140b1100d,
0xa209d5e40b0009e415b98f40d6819d4252169da80e9762a5f88c5397140d000286a1ae42503035e1,
0x5de75a0009802030ac2c0d82e2edf37da6511c207ac9c28138440a40368e6481b0ca3d5a1b818953,
0x57cd849d8f8160f8ee4502d6c439781a551081f3712031f849a580b0021485e1902d1d43a0455d51,
0x18f036511ac5c7ad53aedb8b2e597040d0004b125df83267704a89540d000437744b77ec57019e,
0x77de355d9583dc480caa1264999ca805800009d074c0574471679e0b15987704b050008326720412,
0x480d03400439575b217865e263c2305c005b90b7120346acc7898f036cb5a05e7ac8c0180d0004b,
0x5c005b90b5e202815149adbd6cd536c8610e265374e8125dc7883163e3a0580005dc47fd7805a51,
0x544164396c5de178641212de3654aa9d4a1026650340004817936652041200009022cc9d4067aebb,
0x78e966547e8ec12001c7155eb544220340002dc6035c717448240557ad0eb216c85e652840b0000d,
0x63c0d0020c04ca81aa729b11c9782c654247ce80844b60a14f929ae1a297479cd0580012c20125f3,
0x80dc405800718658140d4451a5b9781a45754649179c480dbb0f9e90ece6ab2aa049dc05acc78acb,
0x744710520d57c0b5be1585d6c03443774d88144b77dc0059575457a08a007ac1202c005e06954412,
0x6e25996837060003601605c005455d5e822801eb36012034000040200dd074dd8ad80a1da9a01005,
0x4e4a908400425032bab5078000fcbf7ae59081f30dce396819001c4705ff80c3f7ac207cce305d50,
0xd4aa0ddeb83197918207c5f3070136ee7297a501e9656bcd504695079a70845652d4db34230011e,
0x1b54053d9d04c00081f17cce18325e0701d04c7a9c9656bcd50441ea55a70845652d4db34110002d,
0x741f831f6385f306d9ca5013071a76a1406754f7a18b04400425e16758b53c1c001745c903449a8,
0x44d80547b8499f03400542636e01980203304927a43b39aacaa8238147b965bb67e5084997045eb,
0x1365a67ce37cc1a081ed07df69cc1b6cc10a16950300e030005be1585d6c034994451a5b93a35018,
0x450ed0315157578814d803000711c17fe035e0171260c062158629e54263025b86ee5991e502a837,
0x2a80d0000100803741d3762b602876a6a9b01005744710500b10ddd12ddf7000d1106701d6e42d1a,
0xa79506f47b1a65967cce7cdb56e2961fa9f98a4a3999165d2b03400654162a80e001515757881595,
0x5e19f339997cdb59669f6e0e678a62646cc4ae9665c7e9280e0004b77de3035c4705ff80d781240e,
0x54001ec69924ce665f317a59259e96edb81cc837899583ce82a0110029e5415d6f605712031ec69,
0x9004a02010a2809001c1b30e8832552a016001e07899583dc13a0a829a436452351174734f23c1f5,
0x223aa28310425e98006001c47fe035e011195bdaee157aded54c090a5b36c8e66881563c1677c06,
0x20a08b99234695150113ae372d57f461fd6a808001a25a4634b5345d18d7a011001df7880663c4a,
0x509463ad7002000046ac68aaa53c634b4563d0804d811000eb8dd7f3a8f44b50f3e411001f3a2a11,
0x43cb9318f959c0f0018f6be556e59991a842242f7d83d020273540fa5454045a06690940cae3c22a,
0x3a0a8162430400829a586e40f68991511233c0f241806000eb03d6d5fe376819a7840f000ea3d112,
0x9ac656f6bb856187aded6cd536c86101a651bca867cce665f3976552198f960313a6960180062406,
0x741d3762b602876a6a9b01005744710500b031c61106701d6e42d1a450ed035dc038095457880a05,
0x86a3b350c17a4b60ec5901c0063db8b2e47244080007b67e12655e0b144b7705b664070000100803,
0x1c005b93a01cc52e87b049dc6645a01c00802030b1c4a0007264517726e6d553021e06561267c9a,
0x6d680a7c0867d99408090021a3521b594770200001d1126451315dc8026e5e9b554dbb021e248891,
0x45d9f6661265d2b6466291db802000351651647a0225e67ec602000446c171c99144c5772009b82c,
0x81f3594e11ea5e038006645a8002c16e800340071c99144c57720080e6e0b0926d680a7ce60221a,
0x305e984a500ece6ab197aa80e7ac1d07e0c7d8e17cc1b6729404c1c6a1a75019d53de862c01001b5,
0x196f85617196055b007a79506ec095b93a0211a9247b3519f035dc7944b77db8066598020370492,
0x5514e97a089eb4466c6d4b358c010000100803741d3762b602876a6a9b01005744710500b031c6,
0x2741d3ad80a1d80401471031c60196f85d6c
]

private def chunks_2 : List Nat := List.flatten [ch_2_0, ch_2_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_2_ok :
    checkRef 4 10 1023 31 963 82 0x8000000000000d000000000007fe00000000197fec000000000000000000000000000000000004000000000000400000000000000000000100000000000008700051201c81600000000000000000000000000000000000000009000000000000000000001010000000000000001100000000000000000000000000211a08401094125c045f0080c000000900000000004004000100270002200000200022100102206000006012202502220201300450a788000400000000000000400000000002800008000288002a80280202800008008800088028005801084000000000020002432600000000440cb200000000011111125930000002001514015584800000000200200246140000008005150155600801180ab00460192080082eeeeaeeee05965865bbbbbb80000000012aa8a8aaa8000000104331333313080000016182482592490410440eeccd98100000010492430490c12432c12cb20b08377777777777600000000000000080000000000000000000000000000000000000000000000000000000000000000000000002092102000002002086492092000040000492491118311181b11391381393829003099a88000a8001903210019288000089908b8088011b911010b900180119a00011aba828808b0103113b292a91b9a9288319090807fffffafeb6ffffffffc0f
      ((0, Nat.shiftLeft 1 127) :: (0, Nat.shiftLeft 1 122) :: (Nat.shiftLeft 1 132, 0) :: F_0) chunks_2 = true := by
  decide +kernel

private def ch_3_0 : List Nat := [
0xa07860022a8b2228d0005354a4bd920018f649224880000e347c8030022f8ea018e0498e63c86b85,
0xb35bb76e1270552559be83ecfb2c29e2000785ea8facd8cb870003c0aa518c8008c80300c00705d9,
0xdd11fddb8900219962ce859342e153585db791269f6e45495e140d17319d49800785eae1e7d90e76,
0x674d188c00e2926026559c16088e258799d498009da790f6556ec3a5495e6f9cc3aecf674d1e2800,
0x91e234999bdcf894980086658b393449926001c19da790f651955bb0adce0eace4d155579be3aecf,
0xe0d9367d904892200240916224d000dc371748038d1f549a42901f288a4549800e224588a1290643,
0x72a7ab94290aa51b983d7d400721cfaa9d20026c9c20667c00906ce1c853aad93002344d1f264000,
0x80946e2c00761bec3b8300152761bec430e0265587a3567e4000258859f554e25001d974a23001ed,
0x9aee1a48248e040e2f4de340088e258655f7b5d79ea4070783556219b0ab8e38b9fa8440b8c00206,
0x705d99da79ba783895bb55619884533c6519555fbaf110ac2a7b5ca711e0b9a8456f560ea3e3b811,
0xd2b4d813900004010a38a343503a9ca907419c0ca3f8f00383d1dc873e6b9440a8e4478e041e3800,
0xba31014d5e782eae3809946552142a878e83ae255927bd5292b842b9041a38f41cfb030942304b8f,
0x721cf9ae51570478e1f97c24c10639561630f8e6c99f70015f541ed75dca7127a56152775f9761be,
0x75ce69f7260238d001be87ae26ed58d50e871292570eb4b15ee34007cb8c7df8de422286658895f5,
0x8b8007411b7ce3b8a607e48006f8e8b89586ef91002769e43c6ee92561523a39000009e3560549bb,
0x7b80077e96805b27b9eb569eb00229919dfe5000701bd5ddbd0004e12d77e4c006b23b8063d8ba10,
0x548f32b9bb7b143c7ae2e4b936f7947b9df7ae4ca5874805476a2147ee9be34008ee2e805a86c920,
0xc3409e340088a199621695e62721cf9ae6e944478e0418e7900278db388740e7ab5de002292e4560,
0x719d8aa6a9001c17667995f836ee169415587cf1993950038d96a16762509515287dcf6edd79e664,
0x265195dcfe5c00022550e806c32cf83f96001d5726ece340065995641d57519a7df95e362395e16,
0xc98e68e4e250e214b1497825667f8d0039796b0d026519561f94e6473f980022284a5386658b3a16,
0x8e43f931f00eef4a4829022f1e68006edd7c339900160549bb75e799f78d66b968fb987a95c57e22,
0x29bc70b0203a9579c00153571c89af9a9c61ee6800755ccbbb9b00250955cc0f4479da3874841,
0x9d83c0aa3ec2dea64c0088a12906437ab9a64ef40a79c9db0b0f6550e993001ed64e7a0f42b94593,
0x84a1990dea571e472adc89c0064e2354e40791ca84a19b7193002ee64e40c41c89c6aa89e1e95409,
0x22e9c12442a8f4d29b9a00198bd0942090ea9a91d3429810a6926e5cf74a06033a8c190424106400,
0x3ae3e58754a48197b6259e81a0ae41d273eb9825a4410e68189260408a38d344089c00a9067a3c74,
0x29bd1ed9eae60f42a9478e0022755944c41c4791ca8321414f8e02651956d0bdd5e73e1e3a1e0,
0x5595c84a437a993001c4e39fa57a2114f54d5b1006a769ea2284a437b5eabd39c7e800781fabc5fa,
0x25f6001d4e35d86fb995639b6699395e5a88a12e5e419da530f65173d93001937d9f977627bb9fa,
0x7a85391f8a026553ac3a57af46ee757b5f900156c322284a1990643961bbb39ea14e4757b8a3ae55,
0x1e47b6ca6608d234006f9f67e645c41f27aa3ebd2480ea550243d9d9f60022284a1990643962ce,
0x1f9549be7d99d7325096219915f27aa3ebd03a7e4006edc39d6799f73c23556e5a3e88a477a9f9,
0x9548fb370e01a27002549602b86648915f27e8007e60f85a50962cb865be915527aa3e6ee7d019f9,
0x9da799adbb7ea1689e4588a128664191ece0f651955ce674535555e3adf9001f27aa3e662320f251,
0xe35be554536759a7e76adaf6c4751e6dd8912f990030ebd085e34006599089c00e251fdc9f9705c7,
0x6edbee6552e64000243d9db9e002759e67de59ed026550183abd39d001c19da790f651955bb7383a,
0x581c9b71e43395c79e9132e0c59b9f002768cb8db9799dcb73dd376ddf79731c973952e3400da369,
0x7d9cc6759a3460e7e76adad5e9ef6c2cdfe4751e6dd8c13c5fd044f00373e2774ddb77de5cc73952,
0xc42f4e7a550e9f60022284a1990643962ce7aa47e779e946550eb8de7f72da3696ef9970552562cf,
0x1c40054978724c19ac7e23eda23c006f9ccdcb7963994dd377e3400942547e83a01b2ab34de7e400,
0x956cd0188f00372dcf89dd1a25eb76ddc71de488a78bf23dce71cd99466bd22e311c469280e082a3,
0x4f91556511f27aa3e90de48321466248a41f67e78d1c48f9d9c1549bb9f4060225513c000f632,
0x79c4f001c173b72de58e65374ddcbf00152581bbdcb73e277468b76dddecde6562220050ea57f071,
0x7aa3e6624801a7db349037b3e310bf1c5bedcb73e277468b76ddc6ede48853d5e726d9790cb56690,
0xa941f09413d18c1002cda408632d4f1f8001787e9ac710004f83e1694254962cb7ea769ea19915f2,
0x916475c57384a430e806182e0bc73e17a6b0c85e0002b222e01c55979c7e7aaf12194fcbccb7f291,
0x24184a45921f2378000ae7a1799868888578fe21ae01c571792e484a457aa3eb3406178007c9ed,
0x7e4007ca4588a1291ee47915c7c24c0fa39179ce71e519ac47106380f800549cc94254962cb1785e,
0x7fa4c8d7300fd0687b9eb05fa000de0f9a27e5ce5485e7325087c5e002519539e73155222f3b3a12,
0x7e9f27b55c5c5f0931c89ac2d0ce38a982f7e800661a22215e7c46e3fae01c571791c4b93498486a,
0x7cb99001fa739c79466b7e43d11e7a8e1a2106397c9ed0fe4c571f0920005495873250952580ae7a,
0x208dc613a10030bbc406e80007c95f7b67ab982a0eb0be7c0073a51951cc554d9b32e3025e4bd95f,
0xa85e001e4712e31c7a17aa3e01acd2195e18e1134ea49ee907f80cd23a100150833a02198734e91,
0x8e35d42b990020f179c69224184b995495873250952cb87f9f661a2e855f5c5ea8f8710e806b82cd,
0x87239b983aa4839930a1585c83e348a385be6400661a2cb03a3f8fb8fa4957a1134e7ba460409426,
0xae7ae85a22215e344868facd019fa001f27b5565ce1290cd1e840090612559447120ce679f7b67a,
0x561cc94254962ee7e8de0ae7ae643ee843e0019868888578fe21b2a1c6e03463eb3406e6400e65fa,
0xb334883009bd9f27b67ab983ce7292275611d0669328f0e41819ea10f8007e43d9e9a27b5f900152,
0x73155846887fb8b56d974085e0005e0f9ce71e519526b9b8478e1cc105555b5f9904de848d971144,
0xae58549cc7e800906e617952561fea221157b273f85e00349d201a7e400739c7946549af4811e38,
0x8fa0e346887f94958dfc802a5e84000f6510a82bb97990003e00e787ca7f711ed9e9f91783d945ce,
0x3150b8c64086a3e90000e899c2fa30020019656a21e98454f82e9179c5b607a2001c573250b643a,
0xe8560e93a40002a0a654e9400b6fa29b9c806a815e1c6a97a3942a2e7049108e7d1964095e7a4458,
0xe037cdff7de9800685c9b42dbe91ce71e519aeda0f0248e0d63670b1063961c9da48e73bd64e9000,
0xde6dbdeba6e8560e8a6e72178719cda809365da322a4c251f0593a1001ce71e519aeda1f59768c9c,
0xa44d416d81e88007ca7f791c47b6759e9bb7e772dcf74ddb77e8799729c9687a100241b9ba5e91ca,
0x9fe830aba27325c266e625ee1b400678ecf83a889c200e88005820019656a21e3846db50de982d87,
0xb41e3e920eb82cb0787101a3e68c2324c7858f4616c13a47a4002889c200e900040c9de665195641,
0x190210ce3850ea31d40ea4465001cc942549625c0ce382642fa9ba427a3e35cd2b83a40027fa0c97,
0xe8a7ae91608006595a8878decb4197ca4974367f1bc9e3fe3ed1b19968d70a4a03ca41946e3b9611,
0xe2d4c5f19732d07198f5a3c75001a194dc9195ce946543c8aa11e387326068d0be2d43a221819400,
0xe24c36a410ec75001e399dfe8038b5317c65ccb1d0663d68fe880021ee52264136ada78e677fa00,
0x10639968f298875e643c9069236ada78fa299ee6800399317c1d065002769e875a0c08a4ba2b42da,
0xb7ba40025097099e880040c9d947350a87500372dcf7470f76ddf481977973e51951c911e38731cd,
0x1d68683ba7001fe80163e980058200959e3781ecb29ca7265325c75ca7a20a7353fc9e8fa5a35cf2,
0xcac2a862e5ea000e8829b843a02255e9c00e91beb8809945cf94fa7725ccb57a40026578de07b2d1,
0x19d9961e781eca1875c1c00959e07b3a81d729c1fa20a6fbcd4d7bec00727a7ca503277999468b,
0x6f88990692a44423ca56352e1781ec21c29ce581caceebec0094c97bedbeb880995707725ccb56fb,
0x8a62b8822b003936dda66ad1ec1c00e9ba4bedcf20e51952ca11c09022387341fb8ad61041d8e65a,
0xa40552b4b3d843a3ea3b18743e40e781e3d4f0560455c1dd07cd358be2b82385589828f52e60800,
0x73c8394654b2847024088e1cd1e41fb8ad61041d8e65a6f88990692a44423c864580d4b866243487,
0xb3e9103810a8c201124aea00027799946559042ab96e10ce380181db3e9103810a8c201124ae9000,
0xb80da96a6071aba78187d9e18ea8001244508a8d088008e01da440e082a3ea400b96e10ce380181d,
0x906432825a9815071833330f6aea8f7801c61ea38636708c21b83ab003a80ca4a08a3807691043a9,
0xa46baa3de00fe4161c10862a3d9c31ea800eafaa95409020f2b5ae19683271aba78187d9e18ea800,
0x35ee034a5a3c8a0946410ca4a19022ea7a4003aa9465411c09020f28e2d6b865a5401d10639718f6,
0xeaa499286b0874bb19dd78149d961ba480501ee2b180008ba9ea800726cae9c7907fa4ea89e8fae1,
0x432ba781873cc5388639b8b673965501a3e08edeeac0027a3e35ee034a5a3c8a095641b78641e41f,
0x8861b50fae00239a48f41575301c05b8bad002491ac39d2e9277549d961beb00096a60541c60ce38,
0x4e585ec000815ff6a362001d07cd3546e3c4d4006e5896d88e21215d8989001c074d77665cbebc00,
0x294a5003afe5362ec9df77297ecc008eb854d9a8ec800741f346e2981e098ebb100394d8a3ca4ddf,
0x143ec58929538ebfb02940048d3e6b9854e138000f415547d4dddd6439062a4a8fb348d3e6c979,
0x3cc53b8979741f346e298f20929400625bd4e5234f84b6c9422897900394d8a3ca4ddf4e53757539,
0x8fba2295e0aea740624988422acca5000a508a49eb018ae8a50023807691173adeba717b1e3a18a5,
0xa445c60753776c6001c0ebd776d9cba64004e7946336277e3c6240048d3e4f2995e40040c9eb18ff,
0x1266f001b96d98c239df45d779be1d45c006269962400962a60ce380bbad000493d0553ce38acc1d,
0x2491ad81d2ddd4f800b85890c3ad4dc0045d234f9b26b9375515d3aa3e1fcea00274887ae8e6b3,
0x668a59bde07b1e3b1a39ebb670c93e08baa8e01da445c529813d9dda3c74d4d353a9370e806b3ca5,
0x2222824100c64295f27b67f294008d9c2720f236a6b9ba519568071097d233cb790dbec7907fa4,
0x4dc00db11d474006f535139772c58c48d1e4da944d800e51fb8ee9677d35002367226b9bb48becea,
0x7f1890024557d5061ded3da5a718ea83e1f8321c95639a8409020f3b8936477007f149b01fe7773f,
0x1377c86f27a3e8b25ad25c63fcd2b3dbf626567b305ca5e340e3687f98b74974dc00801fea9549,
0xb25fc3cec04dc007c86f27a3e8b25ad25c8718d27fa365fe1f1706b932a20e0498e2dd0741fa4694,
0xabc491e4f3b2694001c3dab6bcf137782568026ea524557d50721ed3aa1c8e65787c498e1c642aa5,
0x87f98abdc425e21eba39cf2dd12479b26940024557d50711ed25f3c969c6ae9c88da0f87e1c8e6dd,
0xae80013a99a6400274d7b82af0016462ca15012389a4ea64009b2947c89e8fa2c969c634aba72236,
0x6a1b248120002ba10437b1a6bb81a66adfd17562ae800a86baae800107ae0df52b18004d5eb6a385,
0x50123939200017e9a2089a000e52098222fe15628f4b585e976703b90610a64006f699e52ba815b9,
0x741f35022b8263a8f21a9a00000a2f82540000498e01da445c5fd642864ca3d20741f3a644e9a226,
0x9a1bd1df94d8a3ca4ddf7895d569fdd559985c770004e5dd8b2c62648e4b8c5b26b9fd1df551dc00,
0x27a3e8b25a981c63fcd2b3c778d90335ee01dc0087f98955c425f3cd26dd1e41f78f05abd208e6a2,
0x6c945882058c4e500394d8a3ca4e98795e2000089561f01a36b89c89ae6e14f4866ba4480007c86f,
0x2367226b9bb48e919a14cf388639b88e5946556f7ab1e41f33367a445c604ee789174f5234f142,
0x8ae208263de14b1000e587e0c872558e6a1a48093cee24d9a8698ad13977588b13b58c5754e490ad,
0x9bb48e919a3ce218e68b9a0e50011b669c9b2ba778cb18d9c89ae6ed23a42c40083e1c8e70512540,
0x25cf6cf25a981c6480ad741f32c7943961f87239a85358ec493ce38666016693a8f477002367226b,
0x780a5000a51dd0dcf1c31a77355b71c36800265587c7700137dcf71a51e07b0779155f54187711ed,
0xd8408e28e1160ca354707e0fb90ad00373dc6ece59c90a3266c69c0d8e2eb817a3b3c8310d5a26c,
0x294001de537c9ed9fd5c57de77c24993212905080fe39295c3cf0adc9808e5a55c90062e2e21dc00,
0x1dd9b63cb100dc28da7c7b4e500222295f28b25a83dbf3fecf2c4009155f709ed95e1f6fe55b8809,
0x45e22481f27b55f45c008b25a7361f94120000033b5ed8d9cf946543c9cd969170027ca01c23b400,
0xf683214a3ea60d42c8e2e10e0408e537001238ab984d8007c84f57e1286625b39cf9440948c00,
0xb55cf01a644dd5021cffb84428e4408e0350ce9cb21e07b1e3c1668c1dbde4ce250d493ba8d7893d,
0x8ab97969cd6fed550000e07824892200373dc5367b4831a62ae5ecacf25a4347907dcd83e5095258,
0x962ce858b85e1420013d69d22dc775ddb77de5c9b29e333a5667e2150ccba45407c9ed79d5c4f400,
0xb84428e4408e0350ce9cb22007b1e3c153600142515ed20d405000057d563fe0f2cacf5140084a19,
0xd22fb608e50013d70f3c43540489367b4838ab9796aca736509525883c1f1e6d573c064dd5021cff,
0x7b1e37b9ad77deb930553cd8c3e985d4d2e4ad624dc00395174d8033b5ed8d9c2488697226b9bb3c,
0x80256781eca2f39cae214dc004f5ec78dad3cd43cafb16f793e53624dd37001d2ace6c8613d001e0,
0x20dcf94654cf34811e38b2809021cd4341f074418e6e2b5a5a98a91a484222641016e1040870a537,
0xd6380768f0b2e1108408e54000258b59cd026515e1cf4f40000ced7b63670922654697226b9b917,
0x8a6b9269c1ad645fcfa43a8fb21e078dad389433ba8d042a403332626686f79378869000f6852a6,
0x4f61996a1694254b55cf6fc0648a641a5c60273cbad0d07d40540871bee1d24428e436102380d433,
0xe49bde4f947b9df7ae4ca5907805476a2144d69b4d40057d56c35f285a54025cf99145001ed20eca,
0x39b214d40070e00cf3489581f075e3a4731be810eaa4a08d850019a748ae398f3781ecc994321f1e,
0x8640957e647c93d002e7516199613d735c95e30c73dc89466b9b8090223e11e38b38418e58566935,
0xb88094d400395376406945d95709786fe1f956e2024690019e1a53d489351a40070978859bf962e2,
0x4ddc25e21f6fe55b88094f4008d245785370015f55a1f95409b8b0d2c8b200196909c25e1bf87e55,
0x37a457aa3e0225587c067d8b2001c4cf079291455e144720719ad0c8e2de11d850021f83edd51400,
0x8f80801a5563c0063e1290ed27ab9d91d8f002457aa3e021f69540663c00889352c93d4899861634,
0xeb0b785eb00234794089543a01ae2b3e0f5e39d4dcb84dc008fa477a9e50018f83ed1b9212915ea,
0x93c70003947da052e5a86ca9a1c0700023ca61df7e18c7d8007097883dbfb2ee2b3dcd026550a653,
0x50c329285343d128e2e2a8c4031b3c70d9f782685a1496f60c3b9dda440dd087012d77594b5868a2,
0x106381c000947340f606d4847106384480085a19960a20030bbb02a725b1398968e73aeb8e281b52,
0xda0e625a39eb8e21c1c89ad168e0411010c9473c5a02a70de0a199f1c0004482a1c255a1a06d4847,
0x90643b91ea7915ce5aec79f26c2d12704706facfb2c291c000dc9a1dcdc99211200152581c9685b1,
0x449ea8f808e5a5579006b45120015f541e47120cb8ee4cf0714390a8e164099e7a451200397848a2,
0xda3696f9525806920c00dc9a3dcf74e9b76cc37724779594006607044b9894dc472b3cb28791c000,
0xe6253e5dc420e16942549633cb2ad573cbf1e41f01a64500095406f21f49b84428e4408e035a8165,
0xdda5678d23002751c0837c9ede595f57123c9a12905e77c2499330b4202c0fe392b69ccf01720c00,
0x61cdca45e734d7f6f40070772dcf74dd8d6365875dc00022550e806b3d6500152581bbdcb73dd200,
0x898007d9be85800b3ecb0a5f80037268773dd1ccddad90f9c97d800549606ef72685a2dcf7421b76,
0x7fb309ee18a4c0022d8424c8a65e4f000cf3398492000c2df8859526eda1726d9e72df7b5986f471,
0x5657170dc9d26d91ae4c78e4f9a6a0e9a98001c472b49b669378e69e99fea817f93e4c1ae9400158,
0x24d8765c6ea50006edbe54a9800372dcf74ddb77de69871294d2409cbba67faa05fe4f9306ba5000,
0x25164610e022a4c61c6ed246a17158a4648a6800a506f57d5072a0c852d9a9a9d93c67a3ccf610e0,
0x8f83c01a769eacd02486bd888cc15e53e487f0cb3d6a4a968f0701c0006120746ae8005420c852a6,
0x9a69a800cea96a07f0e05a94f8306ea47491701c00163611fe25349a80c9a6800711cab6479a6aba,
0x73e64073686fa989d6799f552581361c01c00372dcf74ddb77de694661a20715f5657170dc9b65e3,
0x156cd1dba768b08ea2f7ee2b12c00e5e1228a76906570f65173d360025a4820f735c694254962cb,
0xf04bdc99463b74ddc1c00368da5be6ed553c59a6776adadc718e6b4776ca90338e11e105b7a484b,
0x729e4b68d91f641b71972204b002344da5a4801c83dcd71a5095258b2cbf739cf9da790ae41de664,
0x711ca7921419ad0a6c4201346d1c1b01e8fbd8677ec00dcb73dd1c79af76ddf7973a54735cc5597a,
0x736d9a68001987493291a3c1804067a929400251952cc11c3d0f2388f9cd078418e4235594458692,
0xe66db905ea5420ca6961c38666fa915545cb1af614d9d4776c34d1e1698a628007b694b9ac60020f,
0x94232b2ecd019fb001c7dab6b9ae6e7edce0a98a57d567aa3e83dcd942cdb2c0662800711ca79348,
0xcb10e20853e969166ae5b6c1073a18b334d364918e38bc480ea8c210824ab200057d567aa3e83dcd,
0x7b6c69b81ab4a38102d6886186698a00356d3502e2e84b5800108408e440000490d69cb4800662f6,
0xa69448318a721cf9ae6e946cc11e380f23e08c7110198d18f804c1ba3c4b0018a5870e6f955b2225,
0x4b848a286641b3b9e944bf73e7654f997284b0004bda369706769e5bb7edc4729e47e799906d0,
0xacec80028ad3604a50001d24c1ac1852aa41629462800848a28644f906cee7a5173d53729e4b70bf,
0x78327ace04b200066ac8b8c23d2a948855e3f9e0c9eb3812c800021a8c18926948860e57af778204,
0x8422a8edf0026eb4a3806aa310021d1ad6000e162a6eb4a9c06842d1ac8732a006249a5218578fe,
0x7f9c5a92a0b59ccb8ef70305ba46c800161591cd719f09264cb2ed606edfd18408e02608ae700025,
0xb43997e641b9864e96e5b6c5eb21cf36adab2000dcb73dd376ddc5ede45e001beb9cdd3858ab226e,
0x9ef1a879ca6767fcda0e40e7ab3c389303a0e692c00002fc039e3a17c9525627fa0dc4729e47b67a,
0xe6d86080002048cfafb00348c01bb9d6799f73ca02fb6098200152561cce37007f99ad521ec0000,
0x734418e66260b7219773dd152dd9ccddf7960800da1827127fa01031be769ea9802417932fba483b,
0x8da7c729e476ecac1400709cf9da51b303d904dac0000b201c8d8039e1c873e6b9ba51950478e0f2,
0xe230c001cf70a549e5cd6f156c1c0060b70dc773dd376ddf79c1619961cc549429e5bb6080000f00,
0x11e3855944105c4729e44320c852d0b6998a6c407b67a19c3c8f823d181306e8fc3000dc3078d245,
0x3b0d0021e2639a9ef510624981312001c57f85bb5af7b65ccc3400c301c13dcf722519526b9b9cd,
0x87a7b67c1977419001ed8967ae65f90aa41b9adbb1a6eb4a3806840d1825a4410c3712669ccb2ed6,
0x250820ea3ea9a9173019c49f9d23499e811b8cd0674e8a4836a3c3806e9c064007f85bbdf120019a,
0x7108dcf08d0015fe5a3e7ab0d00152561716f9c4729e4a6ad051161c430e83214026519570d662f4,
0x81090001e4a69445e161851ccb66a683894661a37b64f9ea4c24df958dfe1aa7724c009d6799f70d,
0xddb77de5c924d5f559597ee767c9ea8fa43a6a0f79d98689e3596901facd32e112408692a35d3149,
0x23400e215f729e476eca234000704f234905c419711cadcb73dd376ddc93de419001bbdcb73dd1c3,
0xbde4f0015ec9cfe24c00c1e369f1ca791dbb28900030c06770236349178806400236577360f6fecb,
0x52c001284e5c30d002c6b9c1005291b9c009bad2b5aa58e01a0405810291d1825c30009ec9384618,
0x8260a6ddab6991e91000129745c2202d4c8d560a001d04c54be52339122082400826089354ba560a,
0x882088ce4400394a5e0893400829b76ada647a0a00184592063f2499334d08a3806e188782f9ad5e,
0x10238a3422924399100091074931f00e68d126381d82f9af5e06a948621e57a0a741319344a5755a,
0x49c007c039934b555d625f9255880012852575542d52755d27001c62670cb9c58a76a40401491042,
0xa529c878e76ddab6991e22c0074127e520858a49930228e08b1d040a9aa5a500e8621352d5eae5e0,
0x1d24c041f006039a7692a34e3124428e0760be6bd781aa521887a0a52c00b4aa58e0189264c1008b,
0x3460ed594b00026198258e26e1001ad19270012752ed2a948b8e0189244a14840a51748608b0018a,
0x736940035467c1a7835682800024539555e879e067db70020e52f540697e000129ac2407a3858800,
0xb96db93dfe82a94669cc94254b643a5fa445871049c8bb1a91c300e22c001608b22c006de1e94310,
0xf6519542b9621e7319a910000aba5946e60f57e000e339e3949c0072ac8e66415405eb9b68a63a5,
0x926e7acc6405150a44e3162a13f00009822b9c0049d8a54064b20008108092ab90031faac64a5400,
0xacd4a812497c240000fcb21d8584fc00250bbba3c300087a219415ee71e0b21616116471a0679cfc,
0xd1825902c858584591c6819e7a96b3a4458191503f00049ce75414a79cefa36c8001d89016119127,
0x9ee44b9b0c24dcc8859a9000082a44906e6c31cce719a87a219555e0f23e782953f26eb4a3806840,
0xb2000dcf72a62407288be66e5905d8e6ee693d6166a0a8869457864385e062aacb4a06ace40000fc,
0xdc9a1dd1fadd88b00298b22cfb9a0e0f6519542b9621e7319db2000c31cccd5e094a1e8865524c3d,
0x94e5c578068fa1f7a6369aa633ca40000038da7c791bc9e2817c9ed9ea837e57e901d47f88b9eec8,
0xb2ecfe73320009757e7f88b31002759e9035fac8c4800dc372e277468776732509620e7ea1e862cb,
0x7302996a653ca557821ec2b340033194ded57d5c9fe12905e77c24c416764203f8e436a3a0c51e0f,
0x94e3695c979ea1f954ffb983dc4800c4b327ca5327a3e35f34b3cd283a5a3ca55c0a1ec0800e88ff,
0xe0400888f29465500e1e7226b674327a70ad5400972cb34b3a0027a5fb34002759e97eb22c8001f2,
0xe4a550eaf4b3e0fe4c000203c9db92001f883eee55b8ee0800ce9cc9978196a57d5755000d23fecf,
0xd1fab001fc7f958531c79ba00e9000d2345720a85939d00265cd5e0e6800b34612073ee5c00e0acd,
0xebc009e2229695083e1f9425587239731a16f9f8bc792a4bab026f60fc3b933ad002760f6f602807,
0xeb634889d896bb4003706fbaf9e6e2150099562c969c287e36ecc00ebe2200e7f6f3af0022c57dbc,
0xeafb60019aed5c13c676579760f641781c4b9e389b2ba8090a5abb50015867e047834fed400ece78,
0x5c5fe71349ee800995e0c295e9fa21ee4009e6e2027b8001c82aa6bedc00705c79ac478e0418e692,
0x87e0f94255731a16f9f8e5f928f8811864aedfb86efb9ee99aed6215d9c4ae8a41e54529000ed958,
0xdec008b25a34bb78da1f957b86f1715d8f1ee8002d8d7b4fb700373697b5001229e1988d222969d8,
0x18776ddd1ddb37b47b7ceea22150038dae2723b79b9bc34588a155b579fed246805e4c6e1003eed8,
0xc2913419de469228d47ad8f405a9ca3c17eec009ae6e4302f80147ad8bb7f347b114c7777c00374,
0x6f0d20aa85df1c7561fe811f9eefbc83a1e6777c0035cd750c0bde0adac47f3bc00040b7ae10741f,
0x97a1f957b86f1765c5c19dad30ae413677b00222150038da6db88b635cf2ede7694655204ac92a38,
0x23697a1f83e550ae41b4cf13659ddf0001463ece9cced5c5dab6bdef7c8b25a983ba3499dede36,
0xb3632ef000348d7b4fbb001c171e769af7cede553b23e348d7b4fba000f10f4472aa41676b418fb7,
0xcf81a9ae6e4302f802b67f3a4b114cd01ddad8008b25a981bc5dbbc9797173bbaee80070a76eee3e,
0xb359d35e0eb4eb6002509733a8f8ecce800717ba888038da6d70bbc3ca76944ac8e25c0a9ccb3481,
0x86a318400144b68fa769e4d76eeccdec2aee4b60027d6eeb6eea223ca51954036f1c29da890aa1e,
0x9db7c184002dab61862c96bbc18400888543ca5100dc2722769ac2ab36d735c610ac33906d3cf864,
0xe1f88a1ca400253ed0a4dc368dc526da5bece9cced5c51863695e3488a1f95660ee1bb6f1765c5c1,
0x73b97cd2329d9eccaa0f87e16b81e4564c1c25e7bd896a407e0266358a11a92700326e8007e00370,
0x9c2006266ed24c725800291229e19884b936fb72dcf7471789dd9a16883e732509525870dc90e806,
0x1229e19884871e4dbedcb73dd1c5e2776685a20f9cc9425470c3a019cee5f348c8867b2e083a82,
0x88a129064366f73dd376346cb7e2d47330be7a556c4eb258007aa3e90c7e25b70e1e76e21c200c7e,
0x3040054245e09c89af1f4323811c33944b600370dc5266f8969e6e2708b8914a4001bb76d7357e7f,
0x85a82bc70b8b0b6001f80a60fbba82003920ea558b000b3ef483e16001589edfe803489c1c478173,
0x802b600150915c89ac3343238bd00088a12907a07942b9e8867226e7b348e9a35ce61ead8002da22,
0x71789dd9a16883e732509525870dcebd22284ab6907a00ea3201a7a22086b832f7b14f839fc9c2a5,
0x2202b9e88653decdee35cbe1e01b39dec007f2a5a760084e70dec00291229e1981c4b66fb72dcf74,
0xdcf7471789dd9a16883e732509525873b7b57d507920c7da0f58482a45e73417f0f80088a12907a0,
0x2d4b7619f6001229e1980fa16a0af18b23ec2e225420c87239a48af591e72a24aa44250f8006fb72,
0xe649930430fe41a8c129b8170533fa4410dec00cab2c0a82bc7e8200373dd36adaf764776c4798b,
0x6842429e7d42de0940ca47b40028acd61e78263e5c004f61f8321c8e5c55844949edea0a2ca4807,
0x9c3be000d1578632cf3db7e04d9fbd0021e8399dee80070dc9cf1f90c397e99fe9bad2a969c8e17f,
0xa498728e38782d29c200efc0058682ef90e2bc828e4a38e03308b4aef800ef59d260536cd87819e0,
0x3a053a498738de0b7a7081a009ba7306823d40220007befd9d3455e18cb3a8f3d09822088003a053,
0x593be00366d9c2f08ea6b78e049d84ef40078270800ba9bb42069ded607b003977fbbaef822ef59d,
0x96dfa4a9138d62b7b58000a828e922a000d635706b570007b578b3cf6e781238ef4a38e6922bca8,
0x8fbb456022733589ee1e8626361de0088007fbbe86187d5de777b3db9e048e0a86ccfe1bb2cd40e9
]

private def ch_3_1 : List Nat := [
0x8e397ed0a31da8ce5c006cf501bbb4000481128db06a3050bad0b970028ae5e1e8626361de0d6000,
0xefbbdd9b67a40488e41e38edeef40028c76a33be0021eeea1872587561e07fb5779dde3a73db9e04,
0x18714d9d18ea47f1497f8b3cf6e7812a3d9c44efc00731c9561fed5c7b79dde3a55ecf6e781238,
0x3a73defa38b9c22001fee9958b4a3870d0acf3b4003bf7807b9c1fee9a06563b470c48cf29c0c07b,
0x5fc1a1082e79f50b7a9f1223e03025a442200256cd5e01ec00714220eb2cd6397ef47bed35779dde,
0x6a60408800a1f60d841a1ec00dee870ab1f0ae4108952581c37273c7e4301ee007fbb49bad2a7238,
0x8dbb34f422001ed792cab4422697757277656152838d09ed9f7807b87e0c8723958682a30af0e649,
0x25a792d58c345f85970b69400549bb9e5377ad3d0015f542456f2759e67db8bb894655705f666c22,
0xdd36adaf76db11d479a5706769e43d945bb259ce0ad556c6ce14c960018b6967d6eddb5c5a50013d,
0xa1d9b0ab73dd1c4c2f6adaf767e76c4751e62cb5630506c738725fe560220022284a4190e5366f73,
0x15f915bc9e5c26940000e7f70a796f09600022258039fe3676de49d6799f6e2ee251b29ed70454,
0x768b08f19b000966962284a4194ca44f5c19da790f6516ec2b73955b39b114ca40013d54a7d6ed3d,
0x9e5bb66e22ebd5f76d9b0025366ddbdcf7457d5cdab6bdda12905dedb11d0f74747b2401188129ba,
0x234a400003c149024000290226f8b100e7f6fdbc9e578704220019b706984f6759f4b12c8b100276,
0x6970028a2284a4190e3491c3d9465576c3a739735b5be3aecf674d166c00290a295d5376cb100245,
0x88a128664190e588d2474f6ce6f9cce78b895679e283a6eddb14ecf5cd9d344b8001c19da796ecb1,
0x578532cda7675fe341f9d0b3d80017932049c03b7bdb343882d768d12082000eb3459d4f40069700,
0x72a478b32a8c93d209eb7db75ddb7708800715c376df97d800c7b3814deb001fe6256376c005627b,
0x2419b2e0a42c6759e67d608a288a128664190e5850a5754d61b39be731ed790bde7a55b4779b2bba,
0xf2519542be7c820001c2fc1906400549605e1bb9d6799f4e583d371c1c61c000dc368dc526da422,
0x7960f718831c0005c5e47b67ab917e0f6519570b0ae58b39cc4f5b1578532900057f827b67ac2f1f,
0xc40b10015ecd5fe66a0a884a400250bba1f20c001c2536f83e20a1290643291bb9d6799f5ede5953,
0xbc5bb7e558291e02c5fe8d6c82c40066850a48e8130ee9543db98932c747c3804514b1000fc02545,
0x8124a610252868f3f000b26b32bc105928e1accf000ba01184b74a133e8f2e0000f9e47b7829d67a,
0x17d8c2c400780b8509fed2460674eeb24af42b9d2e0006684c3bb47b24092bd0ae76d433d4200206,
0x730b195fad83dc687e557e2a1ee2f119dbbe6b928f958a48fc2e15e3b99a6776adadfe4776cd251e,
0x2c4005496048c692c4001c22257d509160c87239710498e0b1549606ee759e67d394b21c0006f883,
0xcc711b77928fa922c5be732e2b3df8e69bbe9fa65619a3b987782aab242f81a0480a4aaf4250a28f,
0x94655bc71f5495820c2b732e62903a782923a19a98dfe20c0096a0f71a1f94255a849d9da7a19c09,
0xbccb1001bead8822c4008895f542458321c8e5c47226b9b8498e348431982c5ed9d67a5f9bba609d,
0x51cb80015f54245791c47226b2c552581bb9d6799f4e5cf2ca661c94490a8e1b183c479457abd053,
0x39537661c89ad168e10c2e396bb326724406c73c39a3970fae38a715a1e02e000791c4b933c83d0e,
0x6ed73022f1cf9f80960fa454783070000085965583d3dbb9cc020009f79639400549606ee759e67d,
0xb3d3d20c000647020e532c612906432e1bead9059da7a7b73257309c99e74064c4203f0a29c06ce5,
0x6699d47c08002759e67d395e47b58f2c4006fab6416769e9edcc95c395bb5612c4a15ec86ee0e9cc,
0x90e472c5bba6152560830f808571534a008001e47b67ab917e0f65183ef10ae58c3808b39cc57853,
0xc46f65878cb1a6e7801ad5883002ef0aaf1c2f928b25501b0eb3e0f1c0001c1938d24513cde88a12,
0x660b62c4001c0838ab95751d5668b10004f2fdd4e0dd57edca5419a555e4713999060c88453a69f9,
0xbc71f3c4539542bbda1f95f0e585ed018a1932e6a4839284002c5d98d24591cde13d058c83c957a0,
0xa6d6419de71ae8e2e0004804b2c4002c62257d509161c8e5d476783554a14808320c00bbdce0a99a,
0x584a187e550f3b63940071c1a28555579be7830e83dc6516e310812d1ab3a8d10394009ae6e0bec6,
0xf3a4a48a166bab5555e19dbe780cfb4e062a6029ac12532a38124a440a1001e4394b86603e2bd55,
0x704f12c1c0022257d50915c48321c8e5f9126382c6ef7382abc71f0ae4139657e6a0f71a1f956a1,
0x5fb0be82550f0cf0007143238b30330ab1f2c40084a410f505946556602ae80b6284002847012c00,
0xa3843042a303ae3397106f9555f0d93cd9d0200002807d1ce5002532855f542457226b2c598209ed,
0x915c48321c8e5c89ae6e7e4492c5983e09d946557382a87ef1c7e5a0ae41791edb1ae68b2920e649,
0xe66db10ae68b2920e6499328e06de71f3466048012c00da369021c19da796ec830704b33e2257d50,
0xe4a3e86277222411e1772a6e0c83a77244b00123a4f3c1e078001e47b5fa9e97e724f827655bc6d0,
0x542457120c872397226b9b8498e3484319868c4b9825a83e1f942557309d9da7ae2c0925f11cc145,
0x906439d83f9303ba4848bef921832fe2e00d314684dfca6c780015f541e4432da68c7d1e0008895f,
0x580887b143965fc81a00b4aa58e2c303c40087461f00071dce9ae6e9465411e38730418e478848a1,
0x20c00222d28e143101fc3d6a520cce096e4d180f03c00a368f1220bd3083001e47b6d0b92dcad9a2,
0x688b61c5607b0f921a4c9583b81a009b9c891c8303f9201a5503c00962dce70ceb829183e0c32d66,
0xc25e703c727c249931080fc2c8e4ada703606e8ed27468302551e8d30c45a8c3110e5003c00662b6,
0x57e457226ed23a60c67a5fb99bc70bb9a2c03c007b6b668a567b031002122864190e769e87c5731d,
0x61e220700084977c463ee483100241b903d9ea0fca9ed070000641c064006844b94dfa725c31e00f,
0x79ee4a429136cdc61c31001c773a6b9465497aef025fa7271b792da1f5970c64190edc070d62239c,
0x7b4829e97ee82550f30b12c000f97883ee4b8dbd89af1594450022257d507920cb4127585845920f,
0x6883e2196033a91830cb5a03e001e47b6e40fa0f5e04b0015f5404b7920c116ca114009d8701c000,
0x9e84b5731dc255379e0fb903e40649931080fc2c8e5842b69c0d8f906e8e65f46830cb461680c400,
0x9e97e7e43cb85275905c1ae8e0d80025d4578e489a68f818f965c36001fa725c30c4701161290799,
0x7195f541cc7120c8723954960a85c90d83e026763943ca480800311bdb920fe4ca483b0f80019c36,
0x70009db2e0a83c8fa00b86baa884203c0002372dcf74e2776065a103c1c0c6538d25788a1f94255,
0x5496078dc99a6e1819db65c860c4006606161552581bbdc9a168b737240f026f622143cc1fc802a5,
0x9e7980c4007101c1bcffc489ed26cf51431da369a61be9d6799f5525807707000dc9a1dcf7473376,
0xbd88850f307f200a940f0006f3ff491ae4c0db99b98f965e06cae77860360027a3e597ca6060d800,
0x930590e1f9c83a40c400187b65559a3c41c0001c565710c5bbdc9a1dcdcc725c358036661a203c09,
0x6f9553c59a675c7dab6b9acd918d1ddb0338e2e3a911e10639a4831713127e720e900f001596209b,
0xb34060700094e3495e5e88a1f9425571a0f9800f739a1da369706769e43c0f63e905bb070ffe06e6,
0x9bb760f3920267a1184792a387eacdbcef6cf9ec0a48832659ca964e2d0fb0c3100276bbc2a0f255,
0xdd08695b76802060d33ed30c4846a550dfc03c0012034a7034001c1dc9a168b73dd1ce9465471e6b,
0xd800dcf890c4000640f7a9f28fa436607e84b9307031549605e20f5967db3698cd372685a27b373,
0x75383669553c41c001ea7ca3eb341c8b2160700064e3413dea7ca3e90c7e84952e4dbb9f79201a55,
0x9da796ec1c0f9ea13cbf7ee3e791ca8cadb03c008d395751d56683e002ef7382a072538d25787e55,
0x70000f232956cd018360003176772379c19d88f0700006431dc8360f9d913c190000f0c7720d9c1,
0x3fc3e001ea7ca3e90d9884871e4c1c0da76707726877373a51951c79af9211e38b350c0a544b820f,
0x7b2568026e0d0c702000e480695406002cdcf8340d0008d2537226b88a5a83e1f954f02aa3e662af,
0x37268773dd1fadd80f0000803c190f9ea7c81c8fa431f95258212e4c369e8069f5bbdcb730c5a2,
0x819139294c8103400152a601cd524487ae666b0c7301c003a6306c807000e4a2c946e60ad05c7c19,
0x8e2e6e8c34556210db8ba2e84408340026cd35e010367b78230d8006fa1e26310a1053579e09b10b,
0x193a3b8ede6294738e39a484910a380e6499302f10c1ba6ea3d185803825a443e00150c7cb10ac33,
0xe9200a6d7c38ec6b78cd114001d5027828494a211140014d9d366de38e39a48e51080028241b98da,
0xe6e1e668340001c705ce1099a0d034000456f9c5c404224fa4a6ea438c14042dea441e1080055445,
0x8215a11400635b662cdf10800720199b81c9570b2741c003720c7a103c0f001bb0d1d975152a6354,
0x5c18b6e84b170001084f6e84b108005c174138df3219913c00769254923a12c007411b4c699919da,
0xacc10a3a911ac2592964d18af0c2ac1145c2d5c013a461c174568c880da81140012db66e48c1c000,
0xa864686f62a9eb20b8761074a1c1da12f856e47100174568c880da81c0009bad2a96a206816160fc,
0xacca81c9702d5c0138709184e001ba7687200a2b1c800d8b858e9b949072002c66285c160b57004e,
0x91a0856a4b5212461a1085d9c1c40081206afd840d4308e2c6d2858106a11c0001c5647c249b9e38,
0x71899b74d1c120a884451c47213a061c18462842108009aeaa11e380bc41a6cb816072001d046d31,
0x9b221a56b3b484500080463049c2049261e062a21380058564719e77c2a416067a384500150c7f10,
0x6de1e9544219045529f0926e78104e07000a2ac819c009b2b38844e0007206845628f4a7030d184e,
0xac3390638b982f0d3a30640054958a601ca048bb40677fa0a91241b9a2cc323ec2dcc2919a3f9e0,
0x263ee70fe783103d06437445529e73be8d03c0082a7b0d000720199ae6e8fb0b276519543e5431f,
0x5495822c190000fda1bb0668170552562980708b751d8b439bbb961668349121e88641956e65783c,
0x549580664f73dc8946549adfeb6b547378d730248e0da6399a10639c4294a48e506400e85d707000,
0x906e68b01c0643ea05c1dc85e0c40f001cf7226b9bada0923808cda1001e543463e01b04e8f0f800,
0xdfc1968f8007000e2c7da22cc84618026ce064007ca7fa0dc4791ed9d67a5f9f903dcae66d0b6ee5,
0x3303e001cf9465411e387365a3c81c70676b303d904da07000dcb73dd376ddf79de9cc554f1df77e,
0xf8003e03ec7cb1968338e1c60bd0ba929b9d2c918e1b6743e0006436aa4715c65f1271d066b7a8f,
0xb8406142d857853114007fba48015b531e00f83e001050af1f108000f950528641ae4ca907471947,
0xdb4d780cc07f56a3c1b1780001a2c142d857853138005286b9264cb9e381d02f51ebe266e6cc428,
0x198009d34d0d9e007facea47000116456e79d1e04f8670005e8e116456e79bde04f8660010ce2e6f,
0x879e09b29581913928338e20442d4c19c0088453199beb4ed819e384307042e062994ca8e0492418,
0x3e04e8f8678845319b1f2c65a0ce38266d86f85ee2c100534d0da91074360006436866198005555e,
0xdd1ce94654dd8472aa38731a355419064007067640c9d946559fe830a9ce7139ad20429043e66845,
0x108000fc3b9303e0015e9a9e00d800886188459d0700076419195bb7067906400072530db7268773,
0x8e409e06929fc3e712d8d23a273029ee7a666b548844c579e0b26049274b1ac45001cf60a54969cd,
0x78866d88028ac020023a8be1a198008799aac5cc961e08615e1780011c9d2a8f2e4a389da3e96841,
0xa027f579031bc9ecea769ea3e730179319a7bce8d6a92818f39a34f0968d009725c0b5008006e9da,
0x19d9d8467be9a00d267005e4cd69ef19c00884539eed8e9a0026349d681719c0017a7bd5271711e0,
0x9c2a405c15eeae30340ba3c020027f305c487b487fb23c0870001031bc9ecea7a8f9cce065a28241,
0xd251e710596204500045954027147040c6f27b3a19e7a8f9cc57b8135de096a6528241e9a0019349,
0xb9e38102deea41db828f06015a90020036adac459efa6803419c1dd1140087bbad559db8fa64776c,
0xcea7a8fb3e7338135c810965a3c8a0956411904566a1e9ef549c5c405e4c775efd075a1ae06d2f64,
0xdc9a1dcdcc973a21167fa0dc4d21fea22400080040c9e8f8d734ae011400da3696f802a0d031bc9e,
0x1c8007411b935f38f0b91c400731c9b54700006958067001beee2558799a731c9b54450015256002,
0x350f6605dd3a353a480a1c4726d9b96308e2307f545ae3f47100072701d674d51691cb1c80078979,
0x72c84856311c800a2d8728241190dab79e31e41f4fbaab9e38596cfb2e3e4241d267a762b67a4547,
0x701d674d57c89a880c7500139e500ad8b5377407d6418a93b277ddca5c75001b66e48e2315754603,
0x701d674d57c89a880c720034bd95dd1d8003d8cca3e9141cd41d6cfeab4bd95dd1d400eb0724e075,
0x1c832b8432001d046fb17cf9458e073a24d8e8b57feb01d4001d5471d0f49306b1dbaab3c724e3b0,
0x53c7140c6f27b3a8fa86e04d796ade2824178c7907c641d43281a028e163b9e497774b1ac020034f,
0xd50320004294c02195bbda2759e67dda68025dc4d233c3a8676f845ee2e2946559c5e07b07066853,
0x1c40075c3254a1e955d8988f2968650004275d526f9d8e6c42002809fdbba6152e079b10800711d7,
0x23e1099a196809fdbba61525638196871878e89c6927815e4fe5373e5111c418e04200255988f2,
0x90692578251912f64b5325455a3e8d162a40600eb3c5500042e4a51955cf94c9e9fdd70c95217842,
0xcf9d896b9b1c59a878e89c75477417933417bc6bd685594dcf9444711a38a484100800278a04fe3e,
0x95e3483cff6fecf020004880800e7803e367226b9b819008317537210a7da0dbba61031be7a54958,
0x94c6188952969bb6fe1f957b80c4004db072341900003e223403c007c80840e76708038d00800236,
0x8002423694c615b5bfeefbc8f851154000c490109bb548611f831002799f5c27863610800e2019,
0xb70498220200f0c5c19da79e1dbb6f05506653186225b555981bf83e1f956d30f23e35e5edf1ce,
0x7e4fb9301703c00979597399a675c79ac338e0410be92a6c4dd03a49fa527a408000018a22d8c384,
0x80146064007319a675c718dc59ae6e366a411caa8e2ccb4ea3106390a8d11ea9256f0a6cce5e92d8,
0x518407f2e1a6c2e06400677b73646371ad3a8ea40864a08019cfbb9801fc518190001318291c2857,
0x472aa386a78b0880071e6b9b8478e0418e692396d80a41973acc36423929af4095b9fa048035d,
0x2000621725b12918400741f3154575757555129160004b52a55c57000b012a3c15400e2c918e031,
0xed5ceb30d96bd0256e7e08a6b06b560c74f9b1a9775ef93119d1c17ab4280b2e101058185ba76855,
0xf0f18fb78578d619000482220640067a2296a605d9bf87e509543c0f4f18fa41ca01c0200f06773,
0xb6039930380a2e11c800dcf7569c72288645b46400176c1cf1990720021928a5895dcc73e51de6cc,
0xb60756bd9d26008000d93595e1d4006fdcd28a5095258c1c2b0a8338e264ca02f0f0418e6a6a48e5,
0x706769e5bb6f0080646471e6b1ca5a95d6d98a19961cf945be732cc0f03d11e3e9063810639a48e5,
0xd1347d06e7812382ede0d72bb5784014effb600d262916bcd31d8009c27381872000471063810400,
0xa8e9210c780015e7a4d199b137f9f9165745c0d81dc0087b909edfe7e4419adc806812a900c1c9dd,
0x36adadc51d9ad4776c1de1118cd39eea41e26b1c85d031dd5c291d1cb0371831d80011c231064a,
0x6f03c0f63e90476dcf7569f7887b909ec419ad9f069dd7a5e6d12e781238d734f10025bfe9107476,
0xd1f41b9cbba8eb45350f1dc0094c76c1d71991bcee0760021928a5895e62731c273e769e651de6cc,
0x776701d8009ac72069dd7a747d0479621724c879001ba768b02fa3a1e4001061c9ac727201a77744,
0xee3b56a9bcdab6b7151d5c576708f09da3e0f641070639eea47f9f91de39124792aab47226ed0200,
0x3702fa46cc07876000081d9bb9e5c295dbfee2559921f02000549586f8768881996a6087e50955cc,
0xf63e907b56aa1118cd3dab6b7151d9eea47f9fc7e47911c418e2923b87677740d041a1d8009c2b5,
0xb0004776c3405b177137e5701647e00239a48e51f000b62d70a4770022255976c1e1f942557303c,
0xcf8250b37569f7814d5eaade91d800dab6b716a403291a3c7e6bd9d14d5e3f9067c6e6afc2c0a2e5,
0x2707e00298549585c5c29d87667b0773e519521928acc0f03d8fa41733791dc7c0dc419adc806812,
0xb6303260756bc80001ad668d171d5b9fb407f8800015654e19961cf945ccb303c0f63e904756bd9d,
0x9f881dcf752080071dfed0081001be1f9cd28a5095258b2d76c1c2b0a9ce9041c566cd7788014cf1,
0xc1c2b73a4107159de5ded1c82367033c59a71e6bd0047106388e42f0129bcdba4200006bf784095b,
0x9ac47106388e6920be9b2084d5bddd94ac07f04d00347d0004e932020800678805b555734a295258,
0x775ef933470e058185ba76855160009ae6e11c4108e38cf81e06c139328f7bcf7b0082001ceed5c7,
0xb9cb08be2be163d84220671ab4e9331dc840006115d5d5d5544a457001ba768b019a3c20c00c9661,
0x71c1acf823160576e9da210832cc77070319b05800347d12049b2181dc7c0288320c00775ef92747,
0x3c63e907281600f73159ed5aa779c7714d984463d02a4b4fa43467e02000136cc1d5aa6bd0256c82,
0x706769e5bb6f15f8899e2896d1f858000087867d6edbc1d9c19d880889565d9bf87e50955cd0f03d,
0x85080000d17a7019761ee40721047e001ad668d17a76adad1dc4e52db1fe7e4595c0d83555d1d800,
0x571718899e864a273e58946cc7303c0f63e904761f9af3f9f1b625d1f0532d041d1c722f61b51ebc,
0x8719ec0dca85011b56cad25ccaf219218986bd1ddb05d1657022000cb32ae6486002769e5bc5cd5f,
0x3a15e9ede01423e6de70a4b6adadc57fa002ea6ea9742221fc2200087d9e729cdb548b002577794a,
0x5748d0015e2332a0e8298fae53446086717d24595c1743608d001f9e6641165705d0d82300014e1e,
0xcff3d05e4c811b33ed00cb08e0019ec0dadce1cab56ca7319adab6b7f91ddb08d2cf3f165702dcb5,
0x2395e23e82219ca200000e8fe8f9af6ceb923c002cc8e7fb73669a973204b57430b830a988e00342,
0x463e0e81100152561be201c25c5bc9d67dee2e29465522d612208d88950871278e7231240a2be38,
0xaafc72886b9619044007fb3898e22781ec78d5061db3b461c8e4c51e849a8c88003487e749c232a,
0x7281100222679ca86658b942a0a72a220006759a715c3cf10e0448858d0d6cdec98d893fb06ca8d1,
0x1c3b8b8a519541187c8b6795f28811001535841114e1e22187782359c19f819c3cf10e6cc98a0886,
0xcf02e0c29f21800735cab548000008160806ee759e67d708115e1356fd9eee2552888b57c11001be,
0x5350d877805095a0621a39a48493a6c35fca710e496cc9a1400038faeb859f1c9c3801fc0ce38,
0x2400000e2723800719cd95258a74338e02f23400705bb9e48b00187782c2b0c332200070dfe7e486,
0x189a0014361d0b7c59725c008d9f27b67aa0d7e01a3ec29e925400264979eae60ac91002007f146,
0x8dadbd18f128823cc2e9024a00009b7c8871be64b6f46119e9c28460009a7a739cbc0626c008faea,
0x2809a7a72f018a150c97388e1a49643186b926a310c46000f1887039dcd99049f284007c8871be64,
0x961cf738338e02fa989096eed78c46567149f06b9307d2882d65d5f7b0ffb982d001cab404024446,
0x3b23e6aa52c29e924400735cf950460008bdc122dc9a065596dcdc371e6b9bb48239c67348d94254,
0x9fe211199e244f20f03d9041c84658981af785021dd5bc94b315f476e9da1540415400946557382a,
0x6b666c29e92440087c9e066556565e3c7716f04d1340065a42dc368dc5bfda5c1046769e5bc9f289,
0x738a194aed25de9c2af0018060023eb340625c00706769e5038d9901359e991cd21e543c43c8f9ce,
0x288910037068195239cd951cec625bbb5ca269737a48e001f22477068195239cd11887942548da1f,
0x550188e706769e4972459e655bc9fd5f88806000034d097001cd952587382b90718071caa255f,
0xba5c67129da98d97e7a40d6386778b14f4dc444013ae113800a067c6f08e0019e655bc9fd5f88855,
0x48b726577371e6b9b88d2404e001c19da79155cd11a54961ce0a82b9041c238a257d506f1ca48a14,
0x99064b603c71e6b1f0412680065ae97c8d99919d3c497003704898e71e6b9b88d240910009713b70,
0x204a00008e0444d7c84d001cd11a509525873891da369706769e42b9048e87c97dc5bf6f0117c8ff,
0x7190cae0b00004710638a6c2f2b40056c617f9bad205905c6830b159397b3660db4ca4001e956ddd,
0x6cdc6432a82c40044d146ccb0000a4408602c1e1cf913451b3290009802b0ce418e21118f8ba9274,
0x9397b8760d6c2cb854a000102180b092b3e784b1b3863b9e38a782f2c0000ac339063818c2fe2ea4,
0x9397bdbe0ddbacb8546100251b303d904d9290002b6553b23e280a4150b056c617f9bad20171a0c2,
0x6abb571f6adae6b9b91ddb36d24200290ad2825514cec8f8b056c617f8ee6e9dad229205c6830866,
0xc66c0c40071dfe2066b9bb482cddd11c412aa382420005e4cb629ba4b8b51a130e674209e119800,
0x4095b15dba76866dcc22205dd7bc8493347784bb9827286017d7c2200031981e120c772cc8100218,
0x19e65770da371499bfda5c122e769e5556f04d40c08a146173a51952cc290f23c43c0f63e905af,
0x7659695df213400006288c00200e42640030002273446951ce247687048b9e5552688e49aa948822,
0x1996d70f461002eb8422001c443b4619800dc1c29e48b6f16d1840054e577c9966f1e19f45700126,
0x134000884d15c61489956586f7226b9b9cf9448740e7611c418e239706fbe2da3645144309051e9b,
0x944478e38b135c122e76b31552743c0f63e904753c5ad2040068d914314a51c749306bd21c470d6d,
0xe2c40d3484001c77fa6b56c248e102e2c40d44830003c3c6e16b5272080018522655967226b9b9cf,
0x208007048bba681556193641c51082946557383a676e114f1120c848e0332ae6b9b01a7835620800,
0x6f279704810012265596711ca7b67a7e7999057eb9ae520b726837371e6e1d09093018a90633297a,
0x1264899575491da386aa48200081499d94899565a57751d56698e7df86204002055395d6120b70,
0x944331a8004086a6042d0002d554060180049922655d47558eda386aa44e00022204820b55513822,
0xf277ce5022040054e57585c4729ed9e874931f9e66415f9f0b942d65e771f41cba543bd50b8e009,
0x3d0b6419de1120c0070c81d215c1ac810003f1ce419de112080072ada78e5299ded7d67a8609d,
0x71e6b9b86a73e5195047106388e44d1f4a942d4351882930815b5c4d206b20e7a7b65a99cf226c6a,
0x1a9c122e765556d72b999048195e817b625072849f9021a80073e51290f1275ad20400dc9a0cb773,
0x10639682fb8f9e9a483e9048284555bd5ec018009fa777b08200370185c19e5536f0610012265596,
0x18400bd6f28668887b0a949f1088000880618522655961a8571bdf240e769e9c873e6b9466770409,
0x9dc7d83ae31a80015c6f7c88740e7673e519525a1c40910639732fba483e904223c611c2a529ddf1,
0x2120e84641c5ece2249000277209f1210000f09d8fb397a483001e31a9f17b27a5f83cc286a00197,
0xc587d0009054e57585c4729ed9e87493348e66411ae110b6772400073e51950f17325220e769e809,
0xba30187a5226c6100091270a965c910025220c910015395d61711ed9e874933481ac2d65e771f60e,
0x7b66402730bae113c484948900027f8d9ed1f400184901f5cf94654730919d809cc2f23ca19a220e,
0x26e1f9fc9524000a22772890261c9100211366889de1f408a1c0e7e9486a1a8009da7a1f4a287d5f,
0x990411aa769e809cc2eb844f121252184000ac3c9046acc0091f06a000900ae411a89183a1eb2e52,
0x9f8d18fa430f09e367031a800dc122dc9a065596dcdc79ae6e184467365095258738907ca3628a1f,
0x487cb7ce4d296a50095000a28899e244001a8d15786a0003c27a642400065808dc408000ffb3e0e,
0x1a8006b6643c49a000365db336f122656e91bdc6065cd72a549633e6b664e65ce094239aee6b62f7,
0xb84751009a0db111f0419af4a06812d1adf0d80015c087c8ffb3c908f86a2449526a1f066506a9cc,
0x245cd942549615f542cb87dce0a82b905bc72922853ba65ae9c71c6712a6408358e2847b6640f23e,
0x8786a0025f1dde025400dc4966961997de01dc7c1066b71c6ddd46a0008e1a8550d953c39bc0d800,
0x952cc0f43c9063e73075de59dde0f12715ec9daf2746a489c89ac411f310256199fe837b5e098a37,
0xd800739cc9509a0020e2921173ed46785425400409af83acfb4df835a3eb362c1d400155cf11a51,
0x25641bf82b1840018768da5c122dbe9da790d86a40d96021bca247557a21674a484495905cfbf82b,
0xd8cf4a34260964aa8e0429db31d4004103bd8cf4a34260964aa8e0429db31d400906ce0ac6a00211,
0xac33b62a33eca71e9b325400b5e6078495000541a8d918ed3a90d1e915bd20d305e4c1d6d83ec39,
0x942550f43c3c6418f80f03c003b23e1d495906fe0ac75000d918ed3a90d1e915bd234005e4c2cc95,
0x3468d098250363892ade81040d740f000fb0e8398fb63344f4a34260940d8e24ab7a041035d25400,
0x7166b9ba001840f1d5563c8541a8d918ed3a93a47f34853017930d3256d80ad040eed7d8c518f8f4,
0x1d63eb345118400344d6b4c7500251b303c8f8d61840003d9d6a8f1945cf0ec00291cf0a99eed5c7,
0x7f14f53102ae597270007048b6f95e1d47500196dc368dc7697048b6fa790455e23896185cf0a99e,
0x93399905f91adfe0b5815319742d138e24ab9c2d001037c8572423e1d7704898e685c79ae6e23600,
0x7f08da902d2165111e3842d9768d024318751cca2800053d4c4099744e04928a000153585ca71074,
0x3ac8e669c79aca16f1535d8a21840048b0e234a2e915fd21c428400dc122639a171dc59ae6e800a0,
0x81a022994ca8e04928129ac232700054d762887500061270a07048b6f8759e63e578550f251955cf,
0x8e1d5bc72922ba70ee6641719c4734a294254961f9540eb87a3e0aa14b86a6a74358e3a41034d,
0x32a1451c4a002b332947852bc284a06e9da129ee8a44a001d046d31a5b9481ca10016e5d1884aca0,
0x729c4b85f91034606c139328f1acf85281300219b96d7729e057326013471304a71600531fca929b,
0x1f040012d8d1dde98a1e0e64cd443806c00489c89ae6e2a42408c418e239a487c07b10b602912a7f,
0xd18130009c2144694654b303d0f09d9063e04f716f15cc981b9adc71b77504c002a424106388e692,
0x2387506664734a2962cf6f1ca4883d906e9b846f719c4b607c104e49ad6a04a14a98358e2a310021,
0xb63716f07c190419adc706c0018594675aada1c122dbe9e77957b78409af04d037c88715c903fe3e,
0x710358e0d9a75f9677a414ed80ea3eb8440d3606808a6532a38124a04a6b08c29001f2240ff25e64,
0x106d81f02900046736509525823acb87fba0a82b866410a40806c1b0015057e146f1ca48aa6ba5c6
]

private def ch_3_2 : List Nat := [
0x40d96023716f2850ec080001b679956a855dc5bced5c79ac2923903a140f03c0087c08954ff2783d,
0x7fb487117340ab965c0f00368da5c122dbe9e40f0205506c8154f0e6f008001961608e2581b00057,
0xb60430173d0140003e51955cf0b5cd9602b904d9c0c9987ee61f40f0003d0f2418f863a91fc53086,
0x659c77166b9ba0003df240e578d8907348d3fe509525887dfc0ac33906645306325c41025fea8e92,
0xce3887c915302f991fe3c44102748ad6eb05e4c364637bee0a8d971e8080001302370489a0639a1,
0x969cf1c65111c418e6fb8fa920fa4136463a8c439264a0e421b8008000467348d3fe50952588d9fc,
0xa40036463a91fce914cd21c405e4c5cc0f06c008faeae4813000d1ae6e065cfb03c007c86f02257,
0x73c7d0b49187d5f991ed0200095d537b42d0000904c2918c1ba91c37f348531fe06c00906cebac89,
0x931fe05f480ec00a929b8515051cca0e000119cd236581f5fc8654c57dfe7134806c000201b94655,
0xedfc80aa468cca4314710c0006c2d73e5111c138e03b7f202a91a34315051cca06c0053d4c3580f,
0x9ba000201b7c8871bc43119cd236508d9fc87c3b8fa64b3792014000b65a73e5111c418e239bee3e,
0xe9963d20867107501800006288b630e100200c4e0189a0d8059da7a70770489a0639a1659c77166b,
0x80206a96a065da37f0162514f590d136d069306ba3df90300bb8c1b0018458c94ae6c9020009ba00,
0x180080206b4aa068ea3251119296443c1b000060d9638001ba95437f006001fe219f91d5c40d800,
0x719780ec007f8867e57171036001f240c908f8578d9cd71a549602b9040618c1b58dfe219f95c5c4,
0x58df9715cc219c49fd730e1e9ae5fcafda32510c5ac0600036561635fdc3819f965c6b9310676df6,
0x431470340004e7f03cd10e01ec4c150368f034000183b73dc811a519526b9b81311c418e200e9960,
0x8e600e982958163d21c5711c305e4c5580d57a119c35a7bc0d0000d7c86f1c6fb8f80fae47868cca,
0x7bf5a078007ca3606664024298446306d636127041e4c7bf5a03c0073dc811a519ae6e0244710638,
0x87d5f541c47b614992a6024358e02984463a8c1e819a32510a5910f927451ac0f00163612703ea4c,
0x7d8661f57d87541c47b614992a6a74130d5e918008d26067fba465d7f3e64c1ac080000f1f619,
0x3fe3606664024290ec1b58dfed25c470d71020008001b9baa5049fcb814353cd106c008facde483b,
0x346cb06c00581636f9feee3496edc45c40f0037048b7265596683730b5cd71a509600f021f221c6f,
0x1f61987d5f61d507b6149929d04dfc50dbe346cb06c007c8871be36066640ec0f802a57f14353dbe,
0x6efa45c7497101b0007d8661f57d87541ad7b6149929d025fcc4543e49e087b911ca92104430001b,
0x10c803b7b845e199915f7c84a001bb6f17110c00489c606c437c86f8d8199900f802a57f1436fbb8,
0x19000549bb19e7d184006facbee0d16eddb5c74971058000f38e441d487227decb61526f84e001bf,
0x57d507b48007a14991bba740904d587f0293445834cdc17e9159c56160007c8871be36066640ec58,
0x26068844e03c001f61987d5f6b5ed884539901e818f38e44e10498d485f0011ddb20e1907d8661f,
0x6b409ee391879bb67d717101ed5a067c4ebd4a921041b0036adac1b1605f7c8ff1be360666403dad,
0xc44d11039257ad0371400780006c7d17e1987d8757dad7b61e9919f025e0c441b001f21be3606664,
0x66640efb8345bbd59717100f0007d8661f57d50729c47b48007a14991bb81aa602413d34358e029,
0x10fb89561f1f4420200065a87dc41106c000b5cd9425812922718616facb03c1b8381e7c8871be36,
0x1dfba78270078007c86f1c6fba483ee46d866839931fe05f4903c0002368da41b0b46103dbe67995,
0x8640f001c47b7541c7ba0fc0057173780770fd019303b001fe80348710179327f571737c21940471,
0x9ae6e73c4694654106390240fdc9a0dcc0d02000da369185be732e8c43b86ed5803c1e7483f9fc3b,
0x3b84c98b407c24c024740ed47af21403400dc122dc9a065596dcc06018009da7a021c248995659c8,
0x9ac72069dd7834103c00721c49ae6e9fd5c57d73106390e219a49fc0359d1d8d1b32e87080d000e8,
0x3522709bcb315c5cf261d80f98b01779f092740d1ee7048048e6a4a8c3703020a380d0021ee4041,
0x1df108643800122dc5c26f3755cf781f82000152581bb9d6799f469078006f9cc717b86ed587f9f9,
0x11a519503d0f09dee2418f9cc6ec0dde558668207237374a6bdc441a48ee579e0a0c380247c03400,
0x4502ed703f000fe3ee499315e812e78e028072a60bc2ed703800103079be03595156797080d001cf,
0x86910fc180e692a34493d0048e2a351c1228ede6cc0b81aa5d8c170fc009264c812e78e0286a6a6,
0xe1af3460e3415e67f5f777470fe6b9b8338e0179302fa98303809508e4ad76040fc0006b41cf825,
0xe1af3460e4755e18ea41e4338e2a30bc7a086a6d743013000ed77373258972f9c642b786d8b343a,
0x7774717c00786cdd073e1e5de45023d3ad3b7c580026ed020077670138009625cbe7190ade1b62cd,
0x578d1c4c59621705d12e184008446313aa4069fc1e45f17c008facd14451001144302fcf947b10bb,
0x3c854946550a86a0ff6adadc57f9f9131cc6a91ddb0511861118c4ea91c8068589b45f8e0ac0fc00,
0xa8c1258a6b9b90c0bc17052a8a3c150500084463a92a31e6e79291417c009046a0ac549804c00156,
0x6858160005797634460152cfb4f3e1a88f4526b29cac04aa3130009b4a71305f57976344ac8e2d3,
0x3ee4c8008aa80600015e5d8fe152d813000474147845813014002411a82b152fe17c008446313aa4,
0x9542a3b23e17c146a9af732580ac4c8604e06860d1f412ede19c8178024c9c1ef050002cdddb6270,
0xa9079104aa1f26db6058e9414001aa6bdcc9601c1386006b47d04bb7867205e00932707bc6000251,
0x6a9af732581302b130002cc586a9cc86258160008460eb5058000140f43c3ca418f9761811d84463,
0x77458579763ca519545f87ac11244c4776c83acf3f88f29ea3189746e9da1a0c28f5b860d4105000,
0xc04fe1bb74786d8d073e1f0b40942108e6b0dc12a8edf0b092d380f0019e0fc147226b9bb4013a00,
0x8c78cfa627840f001af676213b853a4ad8104983ee49c8604b9e38d70400b0001d87e03dafde262,
0x74140036adadc57f9f9051cf11b0794654b303d0f0f29063e7337903d5e0b11d8446313aa406879,
0x11b07946540f43c3ca418f9cc69c7e57a1134cee67e92774419af4406a04b9e38d3f5c09440a46ff,
0x3a44e000412aa921f1a9b6204924390e400d1204b9e38d7040b84300baa60dc00d07400682c001cf,
0xb35b060e9b628d028140024ad76041800010030b84580002508d14a45a902e04be2de0c004d6e8d,
0x95258b2cec8f82a17c2b3460e3435f67dddd1c370ce380bea60e458180254504e9b5a9a75e181249,
0x73250952583b02a17c4c0735f67ddd7c5ef9264c0de0405e6e6a41a4534f0b0000519eed43f73250,
0x1085787c140000d70a79046986edbc259525628503f73dd4146bf780b1cfde6547300f0019e6a83f,
0x4c24d521804f04e0003f6adb54703f00062165740fc00811a928ca88e5642bc390019f1edf10b000,
0x8124ab04480e4000e64ad0c2508dde01e915929249ca3b79a902e02adc4e0fdb46991c01c0074131,
0x4853b938640014e6195d490610004e181b563462180007451c7d2c58ecc0180006d1a64704e00206,
0x612c1d0c07084af77b4e03810a8c07002b36a4a38e69b2bc60611d04c461148646659c1886200224,
0xacda912426b48358e417a98e328c2784eb2a3c0c02ede0cc000ce380bea60a030cf06281a040e64a,
0x8e2de09ad20d417a982784e8fac80b1880049ce3592923a43900206812c1d28498e0300baa60b800,
0xb145600033048621829baba130cc007413118452192108ce4b820610019c8fe248224b1900038ca3,
0xcdf9cf10e0c10a8e184592a612426418e909e13a368fac8561491c63407001ab168565a5482dde8,
0x96054b2ed50ae4172814ecefc541ed044073460e1ec07001af0e32c0b05e0715e7c4070b9a91844e,
0x9c18478027d99b3d9def1123ea382108c0bb8c0b000a32be3909c002f200d0826003736dd9a69dcc,
0x5c000555e14c2602e706bd9d7be4c73017b56a00a00b001e09c2002eb420540034c63a8ea405426,
0x980a000a309e396100a8034202800b7c3f09ade38c398e44809800048239ac260001c84658675cc,
0x77b3d8100a9045fe65ca02800b9e3802e1e05d5e029b323c6eb3f50eea0e73061962d50adcacb2fc,
0x90411d5dde02c15578536b51ddb0595c1722d4070021e071ad4776c2300b00054053b3541ed04757,
0xde77867de3b29ca54ced736580444a01c005c407dab6b715fe0d9f90299ec0e64729e17b799b96ca,
0x946559f0420a88067bb517c5429f1f22031071e01ec07001beee2e2946550a80721870dcf75ed445,
0xa8a7c7c880700a0019f1ede002c00079176f870ed40a00007549605e01e21a066fc11dcda9ee2e2,
0x78d87b29ca54ced2440a00178079bf044809f00b0000a0467c1080b115786ffb8b8880946551505f,
0x248e040c91cab2ae107c3aea01500373dd5a90299e69c0b6f870117b8b8b7967e6414f78781e1,
0xee251956a5783030a80c092410547287bba676d14776c3385da457d168150002be6658729cd54c24,
0xa95c606350b3c21084006f8707dbbaecee2b3ded150fe541b3ed2e5c7dca098006780b6f870715f6,
0x17c0b084006f9bf5e027002519542a050265e01e02cb26fefcb88545431f073b450c886cdfc3e64c,
0x9423b781da468f04016a901803acf0380050c887f2a5a7dc616350110280024117c240980008426,
0xbf31fb4bb4142386cf66100f99302f0a00ed41c6a94160328f3701f676ca7240c0000c076de03000,
0x57c210980c1c1f6ecded0382420161cb10e3f9b301c00bf31f6abb4345b3b3cfe038005e01e02cb2,
0x8640a0037103c439d6799f407561638180adab6b70e009b9f9cf01a05427ee2e2946551502a05150,
0xa480cd374a8100c000408e2e70d649a99f073564ba38f030009d67945fb80b66473480961f23b55f,
0xb96e60ea3eb840c0721e5799a6b5cc346cb0300067f540d01a04a83cfb568642508de9541ad850e8,
0x701dae504b6e7858141500047b9e49d79f003c00668176b5cc578d1b2c0e00251957039902a7c9ed,
0xc344f700b576b9412dee600417f74a6a2030540003e38acc40040ca9baac06b46096918245cc344f,
0xbc150011a03c0f000155286b31a49acee7054000550e24a38accc6040ca9baac06866096918245c,
0xd18c60402552a918245cc35c02d794059b26a06c03800806965204180f4a058000560681202d2abd,
0xe87a219415e731cd2702d95d61e3809b99f5b87103f8e1866837800f8e040056bfaaa0606ab3,
0x52c096b47c8784167c377740c0000e67f540d01aa0f567a5ad056d8c47a5866e5038000245327015,
0xc412739ce152a9c1ae4c1d018001cd266500540006636038000303c8f80e15c871bcff73650b3ed8,
0x729f9e66410300e7c9ed5fae6b94155870e062550eae149ce75414a3846b9329c1d0060003c026e1,
0xa28548781798d87780080037048b72dcc070000801b68da407489956581e035be029bb561710d9c4,
0xda41e6f80a6ed719edca7b67a87b99906e605c930300065b70da37110c1409e7dda41b0440bb8826,
0xe657e03408001539f21f06400729ed712e5b99f90e815b856149ce75414a3846b9329c1d00d00368,
0x9eb995fae67e43c03415b85615e12739dc552aa21ae4c1d01500251954087c80cdc122065ca7b67a,
0x1f27b6759e97e6f1220f40db9650055c401dcd7e6985870e06015001530665073419001ca7b5c4,
0x38a51f4080001b0442a09a8ac7c1c0af3b61df198e598780e0000e020197281565b7009dbcee008,
0x28000321e95dad7360eb2c0c002559900c0380002195dc368dc427da4439d679ee2e29465515014,
0x1d24c7bdf05fc0c00368da41e6f80a10dbb5c67b7280e032507342d95f0e9e9f5027999041cb6093,
0x8d67726c9803800941cd0b45795d5358578c067a5f8137d5ca711c58383ca2a359dee18673018ed6,
0x38219a9950850140000e549609589b7a4e68e4e25254f16cee3728d0380003a1187af5ce4fe03800,
0x213308440e0017eb9ae5b840e0501583ae8b2dcd038008d6777a498ce415001605e30f7341cbb68a,
0x213308440e001f9e643c8f80e15df23fdcd962369a6e686484cc21103800039ed0b47d9a5cd96219,
0xa40c039539f1cd952588655fcc1f23fc1c9a4849eae60900c001ca7100e9e9ed0b6369a5cd96219,
0x8d6770561978de95817861cf38e5cd7186338ad9b59491ce4c7bc14001539f15f736588640e00009,
0x6832e6580c95738991f2039ca711ed9eb999057eb9ae50ea3eb841487bae8e552580e6030009ee8a,
0xba0839d9c20300065b712581102c0003368da40a65b7109c43047b802e55a2b388780a0037001d22,
0x9edcc878171d95e03000079039d9be731c2ee2e86efba9ec0e0000b079be733b8975bb9ee1eee9ad,
0x19670a796ed529edcc83a5d6b5af885f15780e0000c0399670a769e6cc0f03d8fa416edbc54958,
0x865f0925e0bf404708094883b8e5c89ac41010009db470f23e012391066b069c804b3e082df71404,
0xcdcae03000da369033019880e079f26f9ccee379975bb5627bc69dd839ca6b6fa55a7fc855c5ce21,
0x9ee88cbc829e9e3e497e20e92039ca7d6d0864e661d633b80c00156c861939b1e58cee038005804d,
0x4c0c0396013656cb4ae26c0c001cc975e9cbf92ce6928783e05484b980e003019880c7320e3465d,
0x8e00c7c88740c6f9da7a96a62bec09a48290f80e7325d08884884170100054a567b084bd61103800,
0x2c006559673c46944f22767a969567b40a0019e029cf11a5195004dc122681967226b9b84111e39,
0x100003a5198c2a17c5105c4c579e9038003c83d9057605c0e001cfc1e513c80c0005502dcf9449d,
0x6288b630e100200c05018040200adc36870a769e7696ee986f1529ec0b40c0c03a1e886555d8f2,
0x499226559675007da2a902a7c8da81729c475df27b6759eb997e5525fa987600db96555841801800,
0x3294aa46ac8270d13dba7684be51ac022c76c9a81b00a0007f05808000018a22d8c3840080301404,
0x28009baac06a06d1ab3094c60414aa4609c344f6e9da12f948b80b0026bd281a81346acc2531810,
0x5d0b5320166a00d001c06e97003000e51ee77dda574165c0c86a00b0000a1042f02ccaace0680abd,
0x780fe02aaaafc1a81b46acc253181052a918270d0339402c41035da12dac022c76c9a81b00800170,
0xa05ca711d77c9ed9d67a02799905f954958a0c135fae6a603c76034b96e158710884e103e3857840,
0x720469ac418e40a40c6f7ca76bee6219409a48ede45bb5480a0027fa0dd70c9e08855e028009f236,
0x112648995659d401f68756a96680602a7c8da81021d77b6759e8099ed52a6244886d824c0600223,
0x659d401f68756a9668069465573e7c8d9c475df27b67a54a838783400400006288b630e100200c05,
0x6288b630e100200c050112648995
]

private def chunks_3 : List Nat := List.flatten [ch_3_0, ch_3_1, ch_3_2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem leaf_3_ok :
    checkRef 4 10 1023 31 1293 65 0x200000000000034000000002efff800000000018db0082082080010000082002000000000004224200200000443200400000002020604202040000000000021c00144807205900100000104104004100004004100104104000ccc0000000cecc000ccc088808c8c880080c00800cc400cc8cc48cc0080cc8c8888888468211063d04972117c0209200000040000000008000000000088000800000880018801008990000081800800c898889804c010429e20000000000000000000000000000002000000000020002200200200000000000000220000016004a102082002019991196d9800010001211ac8105104100ccccccb6cc00000000010100146020000000020028029495000000000040404508860156008c05580000051243bbbab3bb8020820006666660414010416ceeeeeeea0410510516cecccceee222222049249641249241041103bb2377004444440b24228b24924b24924920924025d9dddddddddc0000000000000000000040000000000000000001140000040040820000000000041000001000000000000040921800800000101805844940040050020045868ecc8c8ccc8cccceccccc0c8eeccccc028000000c4eecc4c8c8828c882aaceaaca0200ec0c8e8a8c8cccc8cc8a00a0ccc8028080ec4ceccecac0a8ceeae02e4ee2c221fffffebfadffedfffdf8b
      ((0, Nat.shiftLeft 1 132) :: F_0) chunks_3 = true := by
  decide +kernel

private theorem refute_cube_0 (a : Nat → Bool)
    (hF : ∀ cl ∈ F_0, validCl a cl) : False :=
  (split_var 132 (fun hT_132_0 => (split_var 122 (fun hT_122_0 => checkRef_sound leaf_0_ok a hT_122_0) (fun hF_122_1 => (split_var 127 (fun hT_127_1 => checkRef_sound leaf_1_ok a hT_127_1) (fun hF_127_2 => checkRef_sound leaf_2_ok a hF_127_2) hF_122_1)) hT_132_0)) (fun hF_132_3 => checkRef_sound leaf_3_ok a hF_132_3) hF)

end R45Leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro c hc a hF
  rcases List.mem_cons.mp hc with rfl | hc
  · exact R45Leaf.refute_via_eq rfl (R45Leaf.refute_cube_0 a) hF
  cases hc
