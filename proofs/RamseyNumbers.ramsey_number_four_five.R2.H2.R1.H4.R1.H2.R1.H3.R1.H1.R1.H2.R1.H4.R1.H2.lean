import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1

-- Credit: @ordinarybob

/-!
Multi-block linear resolution refutation certificate for `RamseyNumbers.ramsey_number_four_five.R2.H2.R1.H4.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4.R1.H2`.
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

private def resStep : Nat × Nat → Nat × Nat → Option (Nat × Nat)
  | (p1, n1), (p2, n2) =>
    let d1 := Nat.land p1 n2
    let d2 := Nat.land n1 p2
    match Nat.beq d2 0 with
    | true =>
      match Nat.beq d1 0 with
      | false =>
        match Nat.beq (Nat.land d1 (Nat.sub d1 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d1, Nat.xor (Nat.lor n1 n2) d1)
        | false => none
      | true => none
    | false =>
      match Nat.beq d1 0 with
      | true =>
        match Nat.beq (Nat.land d2 (Nat.sub d2 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d2, Nat.xor (Nat.lor n1 n2) d2)
        | false => none
      | false => none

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

private theorem resStep_sound {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2) (hres : resStep c1 c2 = some c3) :
    validCl a c3 := by
  rcases c1 with ⟨p1, n1⟩
  rcases c2 with ⟨p2, n2⟩
  unfold resStep at hres
  dsimp only at hres
  cases he1 : Nat.beq (Nat.land n1 p2) 0 with
  | true =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | true => rw [he2] at hres; cases hres
    | false =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land p1 n2) (Nat.sub (Nat.land p1 n2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        exact resDir_sound h1 h2 (Nat.eq_of_beq_eq_true he1)
          (Nat.ne_of_beq_eq_false he2) (Nat.eq_of_beq_eq_true he3)
  | false =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | false => rw [he2] at hres; cases hres
    | true =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land n1 p2) (Nat.sub (Nat.land n1 p2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        have hcomm : p2 &&& n1 = n1 &&& p2 := land_comm_local _ _
        have hsym := resDir_sound h2 h1
          (by rw [land_comm_local]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [lor_comm_local p2 p1, lor_comm_local n2 n1, hcomm] at hsym
        exact hsym

private inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)

private def BTree.mkD {α : Type} (a : α) : Nat → BTree α
  | 0 => .leaf a
  | d + 1 => let sub := BTree.mkD a d; .node sub sub

private def BTree.get {α : Type} : BTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, k =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => l.get (Nat.shiftRight k 1)
    | false => r.get (Nat.shiftRight k 1)

private def BTree.set {α : Type} : BTree α → Nat → α → BTree α
  | .leaf _, _, x => .leaf x
  | .node l r, k, x =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => .node (l.set (Nat.shiftRight k 1) x) r
    | false => .node l (r.set (Nat.shiftRight k 1) x)

private def BTree.All {α : Type} (P : α → Prop) : BTree α → Prop
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P

private lemma BTree.all_mkD {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ∀ d, (BTree.mkD a d).All P
  | 0 => ha
  | d + 1 => ⟨BTree.all_mkD ha d, BTree.all_mkD ha d⟩

private lemma BTree.get_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k, P (t.get k)
  | .leaf v, hv, _ => hv
  | .node l r, ⟨hl, hr⟩, k => by
    unfold BTree.get
    cases Nat.beq (Nat.land k 1) 0
    · exact r.get_all hr _
    · exact l.get_all hl _

private lemma BTree.set_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k x, P x → (t.set k x).All P
  | .leaf _, _, _, _, hx => hx
  | .node l r, ⟨hl, hr⟩, k, x, hx => by
    unfold BTree.set
    cases Nat.beq (Nat.land k 1) 0
    · exact ⟨hl, r.set_all hr _ _ hx⟩
    · exact ⟨l.set_all hl _ _ hx, hr⟩

private def filterMaskAux {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.land m 1) 0 with
    | true => filterMaskAux (Nat.shiftRight m 1) cs acc
    | false => filterMaskAux (Nat.shiftRight m 1) cs (c :: acc)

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
    cases h : Nat.beq (Nat.land m 1) 0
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

private def loadTreeAux {α : Type} : BTree α → Nat → List α → BTree α
  | t, _, [] => t
  | t, idx, c :: cs => loadTreeAux (t.set idx c) (idx + 1) cs

private lemma loadTreeAux_all {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : BTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (loadTreeAux t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    loadTreeAux_all cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))

private def loadTree (depth : Nat) (cs : List (Nat × Nat)) : Option (BTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (loadTreeAux (BTree.mkD c0 depth) 0 cs)

private lemma loadTree_all {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : BTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : loadTree depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [loadTree] at hload
  | cons c0 rest =>
    simp only [loadTree, Option.some.injEq] at hload
    subst hload
    exact loadTreeAux_all (c0 :: rest) (BTree.mkD c0 depth) 0
      (BTree.all_mkD (hcs c0 List.mem_cons_self) depth) hcs

private inductive BitStream where
  | mk (cur rem : Nat) (chunks : List Nat)

private def BitStream.next (bits mask perChunkM1 : Nat) : BitStream → Option (Nat × BitStream)
  | .mk cur rem chunks =>
    match rem with
    | 0 =>
      match chunks with
      | [] => none
      | w :: ws => some (Nat.land w mask, .mk (Nat.shiftRight w bits) perChunkM1 ws)
    | r + 1 =>
      some (Nat.land cur mask, .mk (Nat.shiftRight cur bits) r chunks)

private def runChain (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (acc : Nat × Nat) (fuel : Nat) : Option ((Nat × Nat) × BitStream) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match st.next bits mask perChunkM1 with
    | none => none
    | some (tok, st1) =>
      match tok with
      | 0 => some (acc, st1)
      | sl + 1 =>
        match resStep acc (t.get sl) with
        | none => none
        | some acc' => runChain bits mask perChunkM1 t st1 acc' f

private lemma runChain_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat}
    {t : BTree (Nat × Nat)} (ht : t.All (validCl a)) :
    ∀ fuel st acc res st', validCl a acc →
      runChain bits mask perChunkM1 t st acc fuel = some (res, st') → validCl a res
  | 0, _, _, _, _, _, h => by simp [runChain] at h
  | f + 1, st, acc, res, st', hacc, h => by
    unfold runChain at h
    cases hnext : st.next bits mask perChunkM1 with
    | none => rw [hnext] at h; cases h
    | some p =>
      rcases p with ⟨tok, st1⟩
      rw [hnext] at h
      cases tok with
      | zero =>
        simp only at h
        injection h with hEq
        have : acc = res := congrArg Prod.fst hEq
        exact this ▸ hacc
      | succ sl =>
        dsimp only at h
        cases hres : resStep acc (t.get sl) with
        | none => rw [hres] at h; cases h
        | some acc' =>
          rw [hres] at h
          have hacc' : validCl a acc' := resStep_sound hacc (t.get_all ht sl) hres
          exact runChain_sound ht f st1 acc' res st' hacc' h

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

private def localClausesOfCube (c : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool)) : List (Nat × Nat) :=
  clausesOf c.1.1 c.1.2.1 c.1.2.2.1 c.1.2.2.2.1 c.1.2.2.2.2 ++ c.2.map unitCl

private def replay (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (steps : Nat) (chainFuel : Nat) : Option (BTree (Nat × Nat)) :=
  match steps with
  | 0 => some t
  | s + 1 =>
    match st.next bits mask perChunkM1 with
    | none => none
    | some (dstTok, st1) =>
      match dstTok with
      | 0 => none
      | dst + 1 =>
        match st1.next bits mask perChunkM1 with
        | none => none
        | some (firstTok, st2) =>
          match firstTok with
          | 0 => none
          | h0 + 1 =>
            match runChain bits mask perChunkM1 t st2 (t.get h0) chainFuel with
            | none => none
            | some (cl, st3) =>
              replay bits mask perChunkM1 (t.set dst cl) st3 s chainFuel

private theorem replay_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps t st cf t', t.All (validCl a) →
      replay bits mask perChunkM1 t st steps cf = some t' → t'.All (validCl a)
  | 0, t, _, _, t', ht, h => by
    simp only [replay, Option.some.injEq] at h
    exact h ▸ ht
  | s + 1, t, st, cf, t', ht, h => by
    unfold replay at h
    cases h1 : st.next bits mask perChunkM1 with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨dstTok, st1⟩
      rw [h1] at h
      cases dstTok with
      | zero => cases h
      | succ dst =>
        dsimp only at h
        cases h2 : st1.next bits mask perChunkM1 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨firstTok, st2⟩
          rw [h2] at h
          cases firstTok with
          | zero => cases h
          | succ h0 =>
            dsimp only at h
            cases h3 : runChain bits mask perChunkM1 t st2 (t.get h0) cf with
            | none => rw [h3] at h; cases h
            | some p3 =>
              rcases p3 with ⟨cl, st3⟩
              rw [h3] at h
              dsimp only at h
              have hcl : validCl a cl := runChain_sound ht cf st2 (t.get h0) cl st3 (t.get_all ht h0) h3
              exact replay_sound s (t.set dst cl) st3 cf t' (t.set_all ht dst cl hcl) h

private def checkExport (t : BTree (Nat × Nat)) (e : Nat × (Nat × Nat)) : Bool :=
  let c := t.get e.1
  Nat.beq c.1 e.2.1 && Nat.beq c.2 e.2.2

private def blockCheck (depth tokBits tokMask perChunkM1 steps chainFuel fMask impMask : Nat)
    (F known : List (Nat × Nat)) (chunks : List Nat) (exports : List (Nat × (Nat × Nat))) : Bool :=
  match loadTree depth (filterMask fMask F ++ filterMask impMask known) with
  | none => false
  | some t =>
    match replay tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel with
    | none => false
    | some t' => exports.all (checkExport t')

private theorem blockCheck_sound {depth tokBits tokMask perChunkM1 steps chainFuel fMask impMask : Nat}
    {F known : List (Nat × Nat)} {chunks : List Nat} {exports : List (Nat × (Nat × Nat))}
    (h : blockCheck depth tokBits tokMask perChunkM1 steps chainFuel fMask impMask F known chunks exports = true)
    {a : Nat → Bool} (hF : ∀ cl ∈ F, validCl a cl) (hK : ∀ cl ∈ known, validCl a cl) :
    ∀ cl ∈ exports.map Prod.snd, validCl a cl := by
  unfold blockCheck at h
  cases hload : loadTree depth (filterMask fMask F ++ filterMask impMask known) with
  | none => rw [hload] at h; cases h
  | some t =>
    rw [hload] at h
    dsimp only at h
    have hInit : ∀ cl ∈ filterMask fMask F ++ filterMask impMask known, validCl a cl := by
      intro cl hcl
      rcases List.mem_append.mp hcl with h1 | h2
      · exact hF cl (mem_filterMask h1)
      · exact hK cl (mem_filterMask h2)
    have ht : t.All (validCl a) := loadTree_all hInit hload
    cases hrep : replay tokBits tokMask perChunkM1 t (.mk 0 0 chunks) steps chainFuel with
    | none => rw [hrep] at h; cases h
    | some t' =>
      rw [hrep] at h
      dsimp only at h
      have ht' : t'.All (validCl a) := replay_sound steps t _ chainFuel t' ht hrep
      intro cl hcl
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hcl
      have hchk := List.all_eq_true.mp h e he
      unfold checkExport at hchk
      rw [Bool.and_eq_true] at hchk
      have hp : (t'.get e.1).1 = e.2.1 := Nat.eq_of_beq_eq_true hchk.1
      have hn : (t'.get e.1).2 = e.2.2 := Nat.eq_of_beq_eq_true hchk.2
      have hv : validCl a (t'.get e.1) := t'.get_all ht' e.1
      rcases e with ⟨sl, p, n⟩
      have heq : t'.get sl = (p, n) := Prod.ext hp hn
      exact heq ▸ hv

private theorem append_valid {a : Nat → Bool} {A B : List (Nat × Nat)}
    (hA : ∀ cl ∈ A, validCl a cl) (hB : ∀ cl ∈ B, validCl a cl) :
    ∀ cl ∈ A ++ B, validCl a cl := by
  intro cl h
  exact (List.mem_append.mp h).elim (hA cl) (hB cl)

private theorem empty_not_valid {a : Nat → Bool} (h : validCl a (0, 0)) : False := by
  obtain ⟨_, ⟨v, hv⟩⟩ := h
  simp at hv

private def eqCl : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], [] => true
  | (p1, n1) :: r1, (p2, n2) :: r2 =>
    match Nat.beq p1 p2 with
    | false => false
    | true =>
      match Nat.beq n1 n2 with
      | false => false
      | true => eqCl r1 r2
  | _, _ => false

private theorem eqCl_sound : ∀ (l1 l2 : List (Nat × Nat)), eqCl l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [eqCl] at h
  | _ :: _, [], h => by simp [eqCl] at h
  | (p1, n1) :: r1, (p2, n2) :: r2, h => by
    unfold eqCl at h
    cases hp : Nat.beq p1 p2 with
    | false => rw [hp] at h; cases h
    | true =>
      rw [hp] at h; dsimp only at h
      cases hn : Nat.beq n1 n2 with
      | false => rw [hn] at h; cases h
      | true =>
        rw [hn] at h; dsimp only at h
        rw [Nat.eq_of_beq_eq_true hp, Nat.eq_of_beq_eq_true hn, eqCl_sound r1 r2 h]

private theorem refute_bin_local
    {cubes : List ((Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool))}
    {cf : ((Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool)) → List (Nat × Nat)}
    (localCubes : List ((Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool)))
    (hCubes : cubes = localCubes)
    (hEq : localCubes.all (fun c => eqCl (cf c) (localClausesOfCube c)) = true)
    (hRef : ∀ c ∈ localCubes, ∀ a : Nat → Bool, (∀ cl ∈ localClausesOfCube c, validCl a cl) → False) :
    ∀ c ∈ cubes, ∀ asg : Nat → Bool,
      (∀ cl ∈ cf c,
        cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ asg v = true) ∨ (cl.2.testBit v = true ∧ asg v = false)) → False := by
  subst hCubes
  intro c hc asg hF
  have heq : cf c = localClausesOfCube c := eqCl_sound _ _ (List.all_eq_true.mp hEq c hc)
  rw [heq] at hF
  exact hRef c hc asg hF


private def cube_0 : (Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool) :=
  ((483585, 5, 38, 81, 26), [(126, true)])
private def F_0 : List (Nat × Nat) := localClausesOfCube cube_0

private def known_0_0 : List (Nat × Nat) := []
private def c_0_0_0 : List Nat := [
0x68e2f9dd3bc4e200136834028d180a0004da0a8162be52a97d2e1404dc000f91f33809a00026d4c46c1322695209680026d4f66d11f8fc4c4b58d59f24900014aa9b4b890c0027b5966d111a3f000f0dd81f63ec00136a744f60d815a8c56c0a01caf64740013a0014749d53c24800200136a744b4a211d2685180d943a9947e8e80026d4e8a491d28b52c90d1fa9c5320d91d0004da9d1302924b4a194aa3a06ca3548a434b4001368014dc9c530001,
0x8490e9af788000fda282389dd658004da0b01ea8707a000d61b1236a700014e2a44c94d8004f6a7d7f82968c0280233153200136a7406c2380b05d60aa480026d0640497c28d000add3ea46510000ad15e1f49e00026d4e89ece31b23688fd6589a102b88ac980440a30e123d560ad81b03211e9d5439522f60f17f0db1c0af93a8004da9ec7f02c1342056b2875186ace103c0647c97f2bc11a9d40027b3566b8e007f1f83dddea9f5ac9a0a71ef,
0x538a500026d07aad8140395eca3c003ba2324640026d4e8a5139a5c50ca553283651ea4522a730003092c8a55c48d4528004e87b10927a4ee9cd25bcc000e0dc104a152a9d7f94b09e2959884007c0fccc8a50009b531a5c294f2c0023549ce09420033d0840002103d2004f480009412cd1bca000a254d26f482f24003c33d4eb4cd1e9420005e4000760ec5d43a976445dd51170009a52c9bc78e0012324428af18001522bc4ade2800518a793529e,
0x7b139a8a66c1914500075a765e9000704e051a84c28aa9d1884f662f440026d556aa13fa605560001181b51808c00109214ac99d000022425592e5000b95cb23878c07c0bb3a02e0011c23127ef40003c54007b16213d5b6994f9a962c2909e780054e13c613315fe8c41f83e332f38002744be4f4b0a5c50ca55328913666100014a27a864952e0308848950004007b9b4bcd0009d13d8802bc529e5a8652a9941a9b35644112339f73e000de1b6,
0x226910b7bdc0009edeca20562a215cab20562354abcb7b60013a3c33c401deca20562928b03d8088f680027b560ad92302b578a55ebbcb36a235ec800562a21593d739e6d48fbd80009b5e1a9f60201dc19de2987996503405ca44038004e89ec1a88052af2deb8004da0d019a916020b9eb0004da38d1c32a7aa00136a7427ab112e28652a9941b1b3522915ea0004f68910e95e7a6001dd3bd36e6e88f1ba0009d13b2794949d8003ba778725debbd,
0x2f25e4003c33bc7a9c1bb5768ea88b04a7947d5262ab094000b7946250f7c003c32c06191c1e659af780026d4e8988de269518a401b23b50e4fd20bdb0009d15a2767b288158a4a48cf6d591b57aef640026d0680b94882e0009a53329027e8edee80076445dd511822c10c2180046291197044000f0cf1044086670218004da9d070a625689d91a8dc7b4c99eaa67366f6d80a5c796f71102b06ee918352bc28c44ded0004da9d158a8811c47d59291,
0x9d0489062c2f94003b222eecdd53ab22cf21dabe4000ee9ddbbb0007e08caa27c60013683405ca314326a4ca4f5f100064e4556db363e47b8b028a0009b53a28a4d4a31480364caa1ca024222a6d53814e0c82616b115000848f62704e00009e95251499545a8a000b6da982366c0010928a66cb588309836aa28002564ced15a3b2837af840003004cac0de80036e6f4e591b236000a91e01449ccb0bd30fab70510003d6128bcbe0000f0cf31e7,
0x59823c89a91280219433011b8c60d823b36e001592bc48c720003b27c8460b90007867a0fbaca3365c8111266f8550ac04b3e2720930005b6b98f9a810008610a37c4fc0013da7e50200d120030009b53a1597ce0d94629148834108a8e53a9a4680004dab6d70022648989e3a691a0a24de34940c3400028752a0b92db277928456dae00d80880d063620f9c002db5c0339f30004f6b6974a2419cbb174800476910ea9d50009ec8ca4e554a99122aa,
0x1fc79c7e2a3594b880a262518f1c7f0004da5356f1e34c472cde26664cca0443e9000311f23e80007bc5fb4a7c800136aa354e0a862346722001e19e82f26d4ef06a722d880027459479d672d2494d2400214440ddd730007867a8fc9fa3367e40026d4e885110384560079231b273c8f470af657c0483ba8c6a01943b8004f6974f9ada358890402cc53e1716d0004f6b587e9b50b8a7d5382918ed192e80057cd892e9f70009b53a27b5b46dd12080,
0x5dabb4001eb422009768004f6b896f2ed1f8b78001c67461b8e30004e8f0dd81e346a798f1305298058ef2a7706024e20000e0d6db4a923dc1c0003b03ac710e091d38200134a9065a990540b028a2a000013062a7d1b0004648d8a1a32000c45848136220003ea1d5b8fb80026d4c497964b294728d9191467da0012fb264ce998e63ec0009dd39beb0009d1802ff01e02c0ab817d400136bbf4c4614a88e24bcaf9f480057cb192f2c60009b53dbe9,
0x3e4e78a69043dc501a80f829a0013a24a488f195910f226e14b79047e00013d8ee2c04fcf9244476b6cda2112b28f51030256c0f0770005b8d51b4bef0009d13da765687201aa8752a218b6a445626c91023d476ad98103c7460013a23f494f19222b20dcbb125a452de1b80027b05209d5f3690009d1422cf496b88002e25ea8450e2455b6b80da1432da40d23b8556408940000786ec0f19f63ce798f11864fa0013da800049f511802000b556e2de,
0x4e8524aea5b0d09d9702140486fdfb0000f42557f341000519cda5c37e0012223b5166b40027b3e63f56b1aa0002292faf668a0188e8004da9d0f61ef4ead41518655180d80b28d0ca0013dbc37e8fd9a083a5ac069703f33e26b4df9aa23a0680027b1fab59fabf35c00680c3307ec001e19f14046fdfa8007867fcf69bf7e8001e194c2be7a8799ad7e6001e19e63c4778a63f20009b5433014763718c3f10009b53a27b06c0c943afe078e780027b,
0xb29c28090aad342a8000f21e8e28790009b52e086516a451e08f798b7ca910f1ac394852be660364738e85fc39c0026d28c59487aca70a1a5fc25c10c3595c2913e623da31850121a1de85b292e212d868000a1980a650f2ae0e29aa7f000136a744f66bce0099682518b290f1fae156b3f7736851fc27652e9112da9152a0d8e00004da9d0f916059c7b92f2be1c43594a83605ea45a7bf03d6615fc00037ee6d432657360013a02403cb81fb800,
0x206e154c00015e2b4cb997000f0ca617a3fe758003c3402758ff9fa2986f8fe1be000f0ceb17a3f8758003c33e2804df201000f0cf31e229857c799ea46ed912f8004f68914c33e354700001eb4229d8740004f6574a88fc4e2b58f90e70009ec4c8955fc2640026d4e89ec46a9f02a70037ae00d01e5808e72805bd2225b5220d847a871d07144cb410d00013da200e6b393b0d557c97de61851a67adde85b7101540990f69ab7c59a3e5fabf81e0e8,
0x794e0c2284708c678238004f61fd118fc53eb0c618f717cd385f0004da9ec012625529c911ac70007ad08a723f8001e19e67e4788eb15f7027f0cb88900016044af70b0001513034783540026d4e896c42ace5223541b2c750e908428004da9d13d83606aa3148a9f1329a8298150504f57e8f81e0d50298004da9d01b035518a7c0d811660fe40026d4e896d2f2955860d9222917f00013a05f1e8bf5c40004f61fc2da9f6c80012f25568acf800105,
0x840013a0024ec929072bc7fa000e11ab3f6ff00015531c7f9fd8004e800958a4a7f40013da0f432a7d701ec29cb7cf7a5668ad1c13a560009ecdaa24598b04f78f84acd1d608004f66d5122cc53cccc0026d4e89ed25a4247c6d543a962ac8901b23c3d8b31462db4d44f5339ef666d4c0da6a0009b46e0c25f0308000405ee100003c33c4790f199d606001e19e73cc688d100007e0f8ccaf7000b81759eb59c001d83b122e7d8efba8752ec9d5116,
0x1f2000d61b1238254e2bfe0009d0b295679244d2590852a308a1b8502a218172ff6bc039af0004428bce2a2f0009d0b2956496244841ac4e0e156dae0044f240027423470ce28952ca44c301436001507c8004da9d04e2621c600943a4a4826c84e0004da9d13d9b07fca8c4d25a4d2a301b11450e6d1e489c446ad8a10f913800136a747f40084d241518a1c1b09a0009ed2c8ca7f40093b241446ad10523d5f6ff80004c794130003c30847782099a,
0x54c7bc648004da9d13d8024ecadd1ea234408297b1c85600c8452912ca44c4894352a21a010004da9d0da4000049d95ba887fe8f5052b0564595e4af6226a54141435462194929180200136a744b296934aa354ea5ca2a8c4140d885ab05640a00aaf88000000127656ea20d6a0a47aac09faf645eb8931bff0007094e35e0009b531bd40f44a0e2a630009b5310024ecadd050dc5ec8f4d908e48ca3148ab0564a3d102a335c3e5af3fe23e70ce2895,
0x8066b51ebff292f25072875f40f1ff80036047ce19c5806f243d0955ed00c0028752a274b286845ef2d714030009b53a27b80288d5495d438b55089ab4b6a194aa6406c6c948a4480400136a744e4a98d81b24b69114aa9106d0040026d4e88ecd6a8653a96c1b29a54c0013d94952688c7c8004da9d13d89c1f26acd835e8030092ca5a4d300153a9728a4fd4620e4408292a83611eac14a8325ecbe11e815558c8c4313d294f7c6d880496325a29af,
0x474a31489652c2ad95920a072424b21454c8415813301d46580026d4e90194629002d015322b028a0a1052f880c00136a8f07a8295b31c0510180027402ca36028004da9d13d91f1b47155f0821000a86f95e5b8659e20915c4a55e599600100cd84042925144624656500c0026d4e89112da9152a0da0200041c2314f88c0009b53a1ad292515072184149191ea9f5c0ac1592f606a234142957def2d7122f78855a018004f60095bab9510829582b2,
0x564470461c21b400200c0335c658d611c38501d0708c54eaca02c01000524ae8d340c845a24070003e6012b7440919584030006d0d90f98048ed5ba9041488147ab0547016008004f6a31488da1f3008012b7488880d92b647a8ed4b302078368001b435c658d611c385005572a951e8390c20a53eb80b20df3f8af8a88da1b4001e3244564524464010009c93b297802ffc0026d4e8ffe01aae5528390c29f54eb80fe15132c6c13340606c24416035,
0x28c4689811c48ed646d00019236a00a72384324002744946d0d90f94828ed4b4010009d13d80255288d071b435cab94faa70be4490c2b25c0844a8c0138a240d81c21da7080027412097946abe51837d479554142400026d4e89ece10822dd0201b23a056a45052b610c0a18b9c2000a5546886523020002742344ec8e1652c291c95b59802000e296e2d23e8cb0004c894d4b2f91da3b40026d4e89edff8da06ca5600aa9446838da1ae54e65a029ac,
0x4da9d0d6a44360a4602036510a55594071184680026d4e85247c94541c6d0d720a53ea9d0c2e0120ac15908c06a6c14ab5e11af2c6d23d5ec0a1908ed1ba23ca1a9110c3e80014a2bc1d1e61af1da000012ae80c3680024655ca3d1d28c80a240002744f70040127255288d071b435cab94faa70be4490c2b25c0844a88903603b5af0da51b0214628f07a8295b15532c4c08e14a2866bc7d05f0009b53a27b06c8e8158915228295b155050c5c43196,
0x28aadd2d0fa0009b53a1b21b45150523d5ec370191ab518a45af269114af06fa9510c518a19131d40013a035122c60a30861be0013da5a476add4b22047aad98103c1b40013d85f7fe3e86d223804aa55bc034406c95b23d476a598103c0be000da1ae23400954aae4a68390c29f54ebfd7020a422554a8996024a314883d20aad81c8da1be9795f0da0009d0d80da6bc9993209150cc08430ea28c501981091b400136a74560ac81408c06ac70cb000,
0x35c9190a2b0564708d823d6bcbd8142a3524a448e07a38a2194a8351bea7d071ae0009d0a3143226714001af38a4708e0004da9d13108e1183715ca915ec8f4e103553ec040ab0062e47c433dc2da70800274358ff94694628644d8b80048a4182a2a270a7cdfbb8451a0013a27b50ebe01e01563ca7ce11ac362ff88e1c513a5198ea3c4ca7ccd52e35b69c0e100023e235d19c20009b52d00232c6d0d6a44360a44471b20008806d2b0364918cb000,
0x9d1e19ac3621a8b29c52ac92c4e8ef4e0e3157adb5c099411302594064f335329857cf792430e0640026d4e80ca02af854e0547d0004da9d13da594a6a8d53b0051e0b00aa9050e8ec1e3101d400136a744f29894d28906c9a5460c9000ee1dc8c90be2707d0ea4f2a5d2d05f0009b53a20a3643a8012624b26acd82a7800d7934a0e368a315622006c23d58295064be00ab2310c5289e8db1c0af8750004f66b911a205603a9230ea0009b53a1b4,
0x54ec014784c41c0554629006c99143b1007814166b783cc0717001e702778213f2298d49990bd13c5f8490000a2140d40500009d13da23440ac15b0ea004b1d562594a60ad51aa7600bf143a8f02a0f1483101242480026d4f6f0d1aa311d47209202c056a8d4f84f098cc5c18433c4314750004e89ede1a871f40f14628f54613d988433c4315c1b827947997d14c2be8f46335140aafd24a403a8490000c6090680630007867782114c2a0d44628c5,
0x98055c1b00080cc4219e218a9000026d4e8a8d5382851e055462f806c7080027b5643a8d72bc56288cd80004da9d12ca55546a9da902851e1302128c7020d807af835c00136a7456e9892caa3050c701b02c518ad93483961e0e40026d050ac15b03207aa30140004e8c698e03535600136a74414248752b05646a0012445220d82eaa354e0a00aaf81240013a2594a6a9d8001535000085a4651800947a595463a80026d4e89ede189256296529aa3,
0x33c3180020e0b69c95328e0b60013a1c214a248631454a6bfd80015124000630b152e9c929a355fe900630005525251aa53480bfc630007868397f8404a6cc49f8433c4290530c57062c4003c30049d95ba35480bfc2033108678862b83704798490aa14c58049000292574492066a22480004e09a6985280016c120d0092000f0c648394142489f9b03849642780246a9017fbce08678862b83704298f30c6298d45030b23322c4be8a50720013a3c3,
0x4da9d151aa7050839549492ba94d18a066a410d99050600041050446480d94ab1c4b6248002741245f42daa354e0a0cca0a41c514d5a5b52ac041a85b000a5d392a6512a3a021990002942d85b0000093b2b74145f40005b414a5d392a6512a3a0205b0009d13dbc328a5906305b53e0d54aa5b534c7014160446ab918b3108678862b837042a82d800786aa4aea3140ccc4219e26a231424b822c0001e184c0b6e0cae89e66210cf10c50b600022846,
0x3065d4609b0000f0dc138333c798d01e515227c00941410580003c33c4315c138333c79853186162001e1aa92925751c23140cb35989e6086d44248483402480027b004fe91c2231f2b34aeab44628711aa20662df9f905b0009ec1c85b5642480127656e721232235620e400199124294b01b0292514588920009d129aff6008380b2a9648a45221b0000f0d051452c8318b019e3bc3159889e3065d460960000f0c219e218a314003837042a8cf000,
0x7862c1669e6158680f28ab002830a395b13e81199352086290000920b6a9d072a92925751c23140ccc9a90430b60005285b0b600136a744e49294ea8e06c905438920009ede185b12483911a9f3604f12aa495fe101989e2162290b42cd470ab91d2700b6001e19e6092531a88b240a5a15fa342d00013a02851ebe1460164e0001e1a0a18c2c5989603bc109a884959a284c1975182924003c33cc124241a0092001e1a535fe828630b1662580ef09e,
0x5ba5ad1801c000f0d1aaac0fce04ef14c2a89511a2dd0fc00136a7405ad11a681e054de16b2dc2041f908bd23d22b05e9a34182f00094b3e01f8003c329857cf50f33a62b00027b7905c8e89d37a41f8f49a32e02f03f0004e810807b81142001e18433c4d48a615f1702780001c414318acb8340c27850b5266410c0e0004da9d13dbc3384a3dfea8c52094c1b1144c8c0143b100a40f166b783cc0717001e702778213f2298d49988bd13c5f80e000,
0x28aadd311bc4d2991480ac0009b53a262378a8534a41518a1c1b0a40009b53a07e4c46f137a69482a314383613c00136a740beec1d8917750ea5d9118754eac8b0390b60703f2624dea2534a41518a1c1b05f0000093b07e0009d13d81c4b213c650027f492911ab45788291aa20480c01582b653e1001592403800136a74786a8d538280988385201c284828e128f564ff4d728c1d49881b32352abe0292cd3cc1244f331142d483f3833bc5312a0bd,
0x1920013a2956020d4b40004da9d0e42624b6c914a8362960013da3b248a581e12d0009d143b0b06a0554f9280008f51db022480014b30b4764500027b44657508a1c5aa42c0022925094096ac4204001591c848c8fc7980045e4a12812d5883280027406a2458c0867be5005e8004da9d01b30502c055538bc0009b53a27b4c46f0db11b4d28f5dfa8c77c0d8479af52ac140b2a702aac8859b444688191ab610ce78a508017000152aa158e2c40026d,
0x3604533b304ce000d89c34e400136aa33840f4bea8c11c525851b44a00016dae0044930003b0498ea1248004da9892d93c48c00136a624b69789e2400001f9103fa46a000d99c323e70c001b52388c0002b65728811000068c050072913a60013a27b53ebe81a83c50e744000bc0ba828e105d0006d03093f0c2000d692d562ad9101b4000e0dc9a3536000136a7406c0597c1a30009b53125b292664002b73905f80026d2845246e16b0003243f199,
0x9d143a9606aa7c0aa92708fddc282e026d194900052417d052f612a518b2a653e6aed490007744a14e16f64a994f996559e8bd490004e89ec4e90150ea581aa9f02a9e517895194bd8b697d4ca8f18aacc508a353c800636568f60f55aa9e40027401e0358ab004149d80026d4e89eca495d2346d122211774ef0942915b69301e03602ce15903084e4275e0a67780ef9fb22f682f60402cc11e47ccc2670006b1831f32c2594f7a2f1ecd4da3acf,
0x4981b1089ec2f647c0008623e5b46e0004da9eddc3b94ce370471b25224fd4b8932de4044228713a6cc4311f2da24c0016f28c595050864b87cd5d96f0008bc6516f10c9716616f0009d13d94637e2192e024598e611220a000f05e10950009ecd61b14f2a481e20a7748f517895194c08b7a651268f166284618a34498004e8518b29f363aa881aa45636ccd1e8000be8297b23d12ac78a31654ca7cd5da0a000e11fbb8505cd18e9813626bfd05297,
0xc6000b2acf4427a0001ec3e65ecbd8005709e9109800009b5311bc1789a54615d0007d8fc19b29200108a14336601be1382700013da21448874ad11f0009b53a084796a1c4e91f488a444715d422b55700f504856971b7d44292d1cacc11c0013694952e239488dc36647c9fa214ee5b4f42845a68e52724c0d8df50897b7ee781c011f000b2966822472bb0b68002b4ad5cc1e0044e09d11e827e0008fa212b4ad47a9ec5aa47c002773e6a1169a4e,
0x44e853b800594c9c110985d8e90d9a5b48e5a15807a4ce00136a7b162ad20225b4c4a18b423b51c8716e0fd3246606ea650009ec58ab44b6a194aa3b1064a18f83c4b8001e1a11450564aaa4e3bc7591e9ff2a04b0ba95825e540003927282a9270003365fceb12f47a001e19de3c05e8f00003726e8db1ba0008450c1593c8001e19e23c861cc38004e89ec4010153ec380aa390009ed6696d47289142214000518ca9223f0000b43d64b6c9cde063,
0x4f679c7e2ca59ab70112ec7122b93c9684b6a3523a4b560b5110a8e0006cd6623e416bd9468004da1e86eab07a691d66279000509329df4ce8713ca670009ec4022453eb302e2840009b4c92793ceb28113a44b6988b41981ba9e4001641e8ad83d1684b6e9141b490449e4002744f6b71bc8fd0fa649339e74fa59083a774628e1992670009b53da77560ad841a8752a0f12daf248e6cd6623e416c097b23c1ba5293b8004421e9661684b6bc9d2247,
0x580a0d630540001515f0e352a9006a0745a4bf4098b469a1500026d4e80d871a912784192f2d21c600136a740fa3596e2951e20d97ea910a8150002ca59a0885738953a0013a27b52450cad2973ce3f1652cd5b80890eaec712b31258ae32aa5c0026d4e89ecb2100224a5d4a8361c6a454d2c3506b18713ee592b3122a970008c51c2cd6649f54d0004b61cc698d65a4bf4098b469aa5c0027b51c590802b60f45a12da834628e166b324faa4800274,
0x496d594b8004e8514a111253aa4d08a185c0a4c002741a87c8f59df4fab557024c70c1d90e8245a499cde293580b18f72660e8d4da7b2852a5a0debf968ea4c00238482de168a87108a4c0026d4c44f12f1ee69e99c0009e526350002744f66e4db11e392a1133a230fea7c0a854192278490540009d13d9df52e5148011256ca74f38544421e9661680e8af9202835a48e0112d15d892c2a0004da3587114a0e8000a195a0a8b31f711f6f2fddbc238,
0x4da9d12dc0452a5a01b028624ab0002ac13c7c8f59df534b557024c70cb0141aca0ec874f19ee598a5da7a5e52e0004f09213c0013a2115aab8126024430b29560b14708c5bc38a6643d5f9386558001369f23bea693eb8643ab3153192552a5d3125b3305a06eaac0006f14ba6452e001512a5552000929fe4f4a98001925ea91d528004e8e85c2907544001bc2d11eaa840026d4e8a194587410caf9ae94a11e2095180a18ecbc18820110a7ca0011,
0x1627c8f59df4fa591703860eca9957aae28499d0c0ae378b01633834cc7b8710a8650c98b70111acd1cb41bd0a800178283438abc002ae438b00f734f4bc6f13226650ca2d94086214501570004da9d1b0aae37896d4a96806c0a15180a65e08008b4f68e6f5570004f69914328b10c5007c10a6e0ca1332ae0009b51c1452c87c864ab71588715630e3782f18282c35ac494b800526a5cb21f21623255b8ac42242df32ac3786ac5e1ad050c4949800,
0x47088d669b9430845c4955154338002744f6150ac9552dc2c549145470339122cc5a244c2a0004da9d13da315242011229f59805489ad14703255b8ac446ab1871bc60a2f0161ad624a48000ce56e299490004f6a744f0aa446e24dc8ce19c0013d8c915888d561513726f10c2664c8e25958a614c0013a27b3e479cdc9b65943f08f223044b70e4a8453abb0a2a922b47e10ea4b5985b80026d4e89ec2a2931008907ea9f598b700a90f226b2968a97,
0x10c80ce294a3983ac9e1e365e020cf1de2ea60c960c13b0a5c0027b2aa7acdc9b65d088d2f2c04ca0013a27b14c5b8a2942470b34f39553d66e4db1000fede14f824012e24530004f6a68b21e7594c9c09898074a9cd99d30b4be584a3b406730b70004f6339188a62aa5904f2113726d88f2234ca2980016e192add4995914c2980027b4226e4db0fc23c99549800470279668d42b2844dc9b623c994b70004f63f0551b97128606a0004f6514a10d4,
0x4408c632ce6d66a0d40004e8f0cf304931a681a8b4d3ca0bc00a9505aa452aba4044335511571f48212a8004e894d2a986176709800164aa00136b635d06648f2622d0648cc0dd14c00136a7b0a8b596d8fd0faaf9a30a61627d94baae2aa994f59b936cba08f1994c4648cc1681ba1500027b3ceb29938131300e9539b33a61697cb091c880ce62ae0009d13dbc3284994f38fc594c9cdc81346c2601d1eb53ea9cd983502874c2d295518a457fb09,
0x14c94d6ca83446954000c6706e08b00ae4facc9328004e87ad6aae070c0910c21d542a0c290ae4a6c01c18c64aa0003d0c05b2a0cf5aed40cd11c30760f4001e1a5314c11c632a7706e092c9e631a680608a934c640600c00009d1802ff02a2980007a3508716a9eb7a42983d000580a0d631a80009b43e8e20e8b70af3d32d03d1532b63241e83d0004da9d10e2065aab71bc9e90fa298d40494aad3514aa605eb30af29511e0b5488a6000b2993b82,
0x86cc4278a516a001e19727a47a4cd1743bc67863233384298202535e695cc114f09e28d9894f000f0ca28b52cc5c9e92d93d2668ef2653842992c84054c2d4001df3d69956c9c214c964202a62cc0013d9001f8ad96b2dc23ea756610f16a001e19552c877c3d1424ca7085304054c13d989e23c610def2c030c599030b56a21e8000a5278cc4f1aa60009ec400fd53eb71072af580964f18a5662a5c0027b5349546007a1fab715787a0009ed2aa65,
0x667795f38272409c6321d6a89c01c8004da9d01c85b0381f9312894de90534a875180d80e0004da9d02a117764ea88c3ab22c1e81c85b0381f9312894de90534a875180d83d0007861e8f3aca59a9305aa3828a8c45b1727a47a4cd1743bce08631c229e13d989e23c628cce07a000294a8b313c653c001df704318e10a616c2cda884366213c528b60002d4a11593bee08630a64a62d9670225acd183e8b50002d4a79df33c318e10a60802d859b51,
0x754461d59160380e4c11e7594e1d680b54987c9123897a4130f4a9f54e0d52a9de3be6681c800704e486321d4e0fbd2a800786554b21df0b6954602ce16a7993e9a03ca004b30c6410e0cc80a9304000e10a6080cc4278a52cc001653870442d40027b284994e10a6080a9827a59662a0d3ea235945992605b0000e4aa9643bea691c14259a9953e8a66641001c8004e89ede19e7594b35c3ad04988e0111f2448515c4bd24622d8261e953ea9ccd035,
0x2d0374c70004f688cdca11430b813b8004f69dcefa6f4aa7acdc9b623ca24b218e534884a12b62009bc0026d4f679d668b57248e10e9455b83f0c93a44c496ccc1681baa240027b2b2554f3b8753a7c8a29b936c88c7e11e5b87250ea8e2ac9dc0026d4f677d2a9eb3726d88f1c94de79d6538716ae490eadc1f81f1673274c408db5a6f0009d13d96431c8855b1001e820ca137952a41ccca775d09bc002d570c8752a800598b88c10004e89ede1bb2,
0x1800016aa4c438aa56ca284de001e18d42ace4910a153cc79d3eb7731a5982318e0008490ead51a8001e19553ceb29262122e4e49e91de3d26683d0004f66bcd607a3048915d8d422e0e41c8004de2c54718e19ca253ba925ace1c6a0d40005655a289422a24003c35aab812aa1d16a778ab14e3cc5e8a615424eaec0009e192a380026d3726d88f2624b6648cc1681baa240026d2aa5911c09e59a9dca12b4462291993f24aa844dc9b645296cc7198,
0x4cc6f12f07569e7380032864c0c408a9f37000136a6278e6f14826431c0013d9b936c3d03a87f56cde1a229f15ce51c1a07468b210f92b2f8ea88b12b0006e0e72272f8000d01e50024adb99d70904ac003aa40a8350220c2f84ac002744247acab2df29ce2cdca4b1e8e3857238728e0d6012b4686896422e1800008bbb2754461d59160381e8ef98e36aa48f3a7d2c8300b32650f400165392498849490002843014d2ce5061bd37a123d6e2d6ca1c,
0x26c48d2ba3866427ca094426695c002c86e6894243ac4ae000a996224648c001c776a89c0022575a894003c341a7d09b00131859c95ac86e6ed51284875aeb0b3800470a699916713e59c002744f6680eb9e5090005b9a38534cc84f967466820e114719a8311129f5ae0d52ba7055a834001474fe95ca380056a569fda040009edd5116340994f284838429800b61052a7d062ab2d4cc5990b014a5a80009f07e504b5233096e0cb50004f63dda39b8,
0x49809037ad2408855bd2342ceea82311614c32cfa929002300000cb470a69992f7196001601a82565a8659ce1960013d9f527cb016422e3424cd199294a29fd3e222252000d20cd266511cca51266001599414a2690003b42ce7d400a274ae4f96437345c85cd0848758eb50b22634859c001233428b4d0800470a6924b324c04f09483e13e2989184527c001501332524f8948007b64f09e00028251d041c254000136a7b540a911127f55098130000,
0x506b00d403e07c001da2271bc820e10a6240dcc0500466237800234240b81bd06f42a81090000786848f51565be5e92792000027c903312b62ac55800246121b9a347062a4a0957240378003ab07c2982320870648c549412ae4801f0004e8379091eb2acb7dc59b936c92d238f41e09792dab071cca49c83e6445110f03e000b6d7006f408855bd2345908b8d08cb3488cd5027f4a2378000cd418eb54fbae1bcebce80cb0009d089277180b556dae0,
0x4b632c0011626cdccc60481bc001d53ac3aeed113a25240eb564226256b557021c0de858dc9a54502ac003c33ea0041f3aa758981da22775a2ad091ea2ac538a617a24e0f8002e00de859022156f48cc919411562ac000de22c0f9151290904ad6aae04381bcdca04450854d11cf6f48b91a2bf50449d2a14e6a281c1f0004247adc59b94384ac001232ee4a5091562f08b4948004e8f0d7006f408855169a16f45e1172343faafc0192749658494800,
0x8c830532ab3488cc1f000768735dabb60f6729db87b0009d14faa706a0cdb481450ea555f3275180752003b78ed40a89ee03a000a617a24e2ac003c33e87d4ee99a0de001e19552c877d491e64fa634601425340f86586f0027d0f29a007c0005586f0de0013a3c34247ac959565be539c59b958092c7a2ba4006891724f3feafc658005b6b8037a0442ade91a0de41a681d58463ca120530cb3208cd5027f4a21bc0027441832d4fb5d3500d537a95,
0x90000240093a2820c612309000136a744f68e14d1424ee400dc9eb498b489e1ee6a61994603650ea55952414806f06f000786564aaa4e3bc5d4558cb000f0cf32923bc77cba9592aa1bd1a00112cea8230c012c00136a7b786ed1139f15ac3f0dc87b39ac9c7d8962b8b84dda6112c000531d141869119aa04fe944600004f6f0cda83e3ceb29c6a92498778efa122ea564ab2df29c4387e21548e6e4f93846f6fddce86f0022ac0e81368c0cc3dbaa,
0x4e89ecac9554466e5143e64245596f94e196890da9cf0b882d4faa706a23543a703628f9839d1482ae4a295d61c6b40b31202c001561bc1786acd6b12050120003c34247a8ab14e1560f8002744f67d81f2241a8578ab2df29c85510ab056cddd239b347c258659df524e51c79e74fa590c69074682ac6f031754458240013ea794d00310009d1e1bb46e689c049ea53ea9ce8ae006a0280929565ea441882005ad3c18800090dcc8b0461807d4f29a0,
0x376cfd47a091b20013dbc302c799652cd5249311c1de424514b22b72ba5596f94e0749dd119753066e51419b30a4b00b0004f65646804836c8712dadc50c5a03e26457cc9c6c83a362c7d1f03a000f0c0b277284ad1188963bc550a61e26648e0ae848438b550915629c2ac0b00012c2911c0fb216ab0de241476a584b0003726d90e25b6f2a55fb8836f03ec001642ba1210e10b5aab70db2120f896cab2df29ce2d5f1684423655b1b14b88f84b000,
0x622c54701649a234a1159568259189de1b2799652cd4988e1091642ba5596f94e074058003c3298b74f126c664f6d1c048438b550915629c2ac6c8004e89ede1a77446554dca287cc848ab2df29c3649023859a2a8559de728890da9cf49617105b8e53e74446a3e362234001541562ac0014556e575561bc1786b54631251e0f505ab639e884900004daf0cf312f594b354910e470779589452ba560ae2e1558484a8a613782f13623b4cc9ad46312,
0x9c135a89810820e8002744f6de5c582f4488a549b6d3246c51f0960002911c07a66442df90fb11a0013a27b7869dd119553722a9143e6430848bb215240df1fd0a4494544c285c728778aa14c468b75361833364b02e0004e89ed121b539e17105a9f54e0d42f270624170002ac3788ed20a960f40013daca59a9311c21228a5915b95d0629dd119b9450480bb03a0009d0ac8481a0870db2dc4b61f14ab2706aa7c09b460da190d9831000f0cc107a,
0x5586f05e1ad518c481403d638c381a81553e0c4002744f6f0d1190b2b26d90e25b808b556e28652a5a03e26406a0a15f29f6a8054131bd62cac15b25c062798209de6f21a5c593a5263f4d89925c68f8188005940c418800786550a61e21b0ca0731bb41215d629d449a104002747860e8f305c2845655a23111a590ae84843842d6aadc36c8483e25b57ca54b4035050a7d51b5402a098deb1656c9704b1de7e4550a63316503986c00a376ea88b0bb,
0x21eb8c2680003a04da334a05c6e194a664bc6f0270004e8f0d6610f0827ecf61855c67e488a4b76aa3148bb420cea88b14009a808cd9a93bc8dc57b827282b5751484a42986304608a4dcc784d000f0c269de29866cff84d000e09ca04d2c68dc578ad5ceda1b51f70cc22cd884d0008d0232e76d02992a00e694134002740069e9258410008e14d2cd28479d3b9550740013a28e074b3018a385a292c898035c67ccf62db0620013a1452c8adcae831,
0x74c3f4c715e5463fc268004da43d7195e48e445cea8c4c49a4de0d90009d1e1acc08243d019ec3f2b8caf3b5496445da291754458831403de258cd9de704e50348d8000f0d011ff2beda11b8960006a51b8ad5d45b1290a618c1182293731e1a40015942277cdc9b6438b71bc87c64e1716610f0da1a5a338b2dc1700027b4244ad148fd130b8cc91b348e8855805c0009ed3ba2321c544dc9e33dc7c90c3315ac135092282ec855c23f709ce75d3247,
0x3dee10660f639e169a302e1c4cd02e0001fe3d9a80f60009ec732e32b41710a9513c6cc49186d48eb59c20fc7ee6e5ce9ee09c170003c33666d510b77242779c7bf7708190f932736ce681725e65248c0017530629c908004f6890879b51cc000af15a2648542e06d1b2e11fb85c0009b4d99b50b8190f932736c3842e0005ace107fbf7546e98c705c0009ec1d1452c88c4f3aca59a9302e277446438269b93e48616b0d84248a0bb215708fdc6c9b5,
0x4e89ed1c29a28449d6d9eb3724015b3787ee1c9bcb8e23e49c002743e61b401b494964f15c247560601c5aba1e86e4f59ee5c0d4d0c8d12bc49c0026d4e8360018414968486a2d55b6b81262ba432b29a49e74fa5911c29a1e84f0dc9ee6a6344a52455220d943a95654905201bc246000f99ec5b6360001592aa79d652cd4984391c145462171091ec598104660004da9d13d85c5981048786d406b8caf15a5ac92c88a471f8a45581b920c360a0024,
0x7688f0231403a22740aafb0300013d9b936c3d041adc50e3fc4e83c7ded51812fe4785004a32864c0c04a0004dab299382e066389433194781340026d4f60c4fb04d19877c899b35986d5120d45c6568af38f42a885fbab67087cc320de2c879d6532705c0cc712866328f0188004e88e1252cd3ce9f46f0de0009d0919292c88e093ad149644d7191300079d6524c21e1b4f595e5ac6e4db1110f8a3148b4664e4180980e0b425c7631439880c94800,
0x9b53d862448975c592b1e86a15b029054a7d51809014e0d98a34008b205320943e5f0310004e89ecad39442a025c229f0481fdac0620009d1e19f30da00c20aca4967995c18d42a91d58221716ae87a1b93d6b81bd21946857868b533dcb00c32283da73ddaa0b76870863b664a8a09722d8436080002744f6f0cd9acc36ae3d123f75c6568af23e42a885c22b056cddcf98d10c8134f31e74fa634b20943d6b81a99ee040619941ed0c4061dab02,
0x10e6a1a22280ac73c020004e8345a99ee5808a0e7a0b40e709a205e05ea454a82d02a001660410140013a018252590102d65b67acdc9b66aeba0022ca59a43c09b9453e2b81a99952a0100026d4e89ede19e64fa6343115e2a43f48538b1e8870d4029054a7d51815014cc59780406cbf54a8250080013a062198b8dca24b012b454f8ae06a6654a8620009b53a27b1fae2c7a21c5806a12f0291c40a94fb355460548500a65ecc41b00452abf4128cc,
0x7861b525a47222b59c237b5223f0123f748a6e46cb9d2805440e9e33dc04da53460220b81988b65ec6490a033f2779da896728ed0573aa22c1a4088004e89ede1acc01443c36a035c65796b24b2223f1489b948a7e4a03b53deed04b3aa22c66cef19e7282b8a285c3522b4b603f14c1186304526e63c0c0001b0848050150009b53a1df0083600180a4243516aadb5c0930daa1959492d5a9e757491cb20f470a6e40a94a48aa2d48a3c06c6c54a8d6,
0x18c7ac2d8a64a6a0d6cae8446089758220009d1e19e7594b35c124c18c7ac531667a4100f11e33d22d8ce14528428c890ae2a655dca10d25c43c981dc030001e19592aa79d6524c2e4f20ec9e92e8668ef19e18c598f18a32e004c0026d0622c4fb0042b2554f3aca59a930870150303997195a2bc854089b336a0816b3840263fc4c3f7264a8d93ba6028385463c7022000f986409a080003c35ace104c3f709ae3d019de2ea60ccd92c0260013a27b,
0x116cd0120000a4140228004e89ed800395220388334605c0a445a9553e13107b8103c03417b846b81a92594607e00136a7406c0c97c039000b8cad24706a0013a27b5986d5c7a2403c569c22150660013d9f30da028daabd448094002db5c07cc368cf57a090000d802a0296d8d40da6d40c00007205808917764ea88c3ab22c070099df04479c0c2ca02a93009800786590111e64fa634d01663ca11932801706820549900440013daca59ae0926238,
0x3be3895b179056c9e028ec518188003c30c4875f72dc7de261939e63ce680aa9e51527ac00bd23d255d042704741880026d4e89edd02e32b45780f23e4423886eab65ec0ac0928752aa314889d05a3b1c53273ce124aa96469a8e1031a80c40013d80a0b66d55ea240bc0016d83f3d6095e91e90b80013a00349691d5c05b0009ed6b3460520fc0029f098831c1aab2ae8cc12800594b35c10c603009012ad60660d422b000720fc2029101c419a302e,
0x1a200136a7b2b2554f92033727247e2dc43af4d7195a1baa34678004f62c5470ce154564aa869446b29669b915c1b0560b643afb96e3271303300026d2b45791088261aa8d8901216c00136a744ee8455a1b6808988ccb2452a0d8550004daf0d6aa5543af4cef3a05c6568710dd1048f951af6024a31488ec64e191470694ee870a12b42066398906d000564aa8aa0d2000ef9790c800136a7b78645dd93aa7564580e04c53ea9c312d54aaf4c8f9de,
0x52240c368000dab596d8981986b03107d64e1a45b8b151c2a8670620009d0f63a02b40790ab84198000ef9eb3726d85b833358478689c916e0013d8d83fc6b0e487d68cc9c04a7d53ea9d4c87f4166485b8004e89ecf99ac0c41b4660cf3be7acdc9b623c72468a1d7dc81d6e379130079939e72c8364a50f216e648571006f01b40027b44282d5b2fc20020c5b94252ad34698b70009b53a08254631da682f52b01416a911b200136ae32b4579468dd,
0x43ab71f78290241a4f39df7f68855b37e056319380e1000b3593845076a300903902400036117764ea9d59160382dc0027b162a38369592aa1a511aca59a6e4573e656e2b0a88b73d8875c3ae95b81b069a213d050d2123c52c1b00026d56cc34678280540b15f31c4bc34c002a3624048678002b4578a7150358e1c5b06c16e00136a744ee5095a0aa5aa875e991f438e80ad30d37282c369ac45072d2dc044c4a55920360da00136882546638090b6,
0x2c8634838cb3d6954fd9a245c4b0ffa4f58412c0027b3726d880083284a554d25b506e9d148cb000f0cac9550d232d271de2ea38425adb70e330258004f6f0cf91f138e6e4db04b0fea7c258002b85fc960e1000e1c6609b0009ede1917764ea88b04c53ea9c70ba05c6568af23e442ad815a8752b0141e28c522be84d82d18cfbc791de3be108378642b2554cd344002dfc7e21a3d25c8e903c000f0dc91e63ce680b21e5152994009904103c80027b,
0xc45911c083200bd14a9990960013d8fc0f8af815aa574a8e0310004f6564aa9e71f8e1cdc9f20960013d9b35986d5123900c42dc1e04b43a3516aadc3583844d8842b2554f90fc3720f0002744f677cff1eb6f26e4db01e1961f07e2be3248855b02b74e41dd289d108a1c420004da9ed2026252a660158dd6020ac002742c8fec83a21196ad8658004e81a4f39df3d6591fdb7920e88465ab61c20013a3c3740b8cad15e29c8855b04b3bee48f31e7,
0x59a798d118d3fa7e91a14c5bad54ffa54310d20f70830009b53a23815c6a1c082a05ea8d4ac0505aa44420004e83d1bc23815cbd1603813c6420b0909650998de07510620c002743726d87a21c0ead1103862106de1c70720c40013a23815cbd1603814bc421a79613de20c0026d4e85094d0f05e8dd1603753329794ab4f06c7bd489612101c9c0b7801202d652fd01c188002744f68746a2d55b86b0259df3fc7adbc9b936c0788438a2ca7a123ab6,
0x4bc6608628c6863a4182f6602041b4b6003600136af54c4979618620009b53a27b2aa591fd9df3fc91c352f16f418841942534bd065b531ae81ce7b746ea871601a83c60a4152a331c66038a8c52206c331b139822933301650cb193086110024a038121006c0034416eb299b32705ca194aa641ae6f06b8003dc7bcc40cb000f0cf31a231a7f4fd234298b75aa9ff4a8621a41ee16e0013a02f52a664169bc5169904e8007869dc6908339e81da2084,
0x9b57a8624c49010e198602209f78830009b438a62480978cc301316430413ef212a450e1056861c4002745a8e950e01e6f21c4002741221817c0660009d16aadb4aa1d8f93443726d8e4a1c0b2189f52381685288629178c12d6a091174be0258004da9d1312404bcd0d4a888122500258004da9d13d9820966bcf62d55b6b800d9e73e4b2966b8d3726d87e07c2845655f3273fc8703ab3612e649a21ef48e1a9039613981c83123873498920404,
0x4cc8c5958d70002e90eaed7388e1109452863908328b17400136a747862e91c0ae50a91ca1b9548aa441b11180aa8c1db39160484fe99f34e29c5d0004e85156a0e4496a2d42906462cdc5d0003be9dc3f9eb7cc1fc0027b3726d8e48fc0fe1696e29f43a1d9a68567022b8059451e01c56a0f55fa2d0a188a0b21983f8004da9d1312404bcfe14ab0106c0c1a1871000508ac9923be91c4504b3d66e4db1c90b2168330834701c50ea076f2d344384b,
0x4e89ed25a475a850c571001e22d1c0afd00a0140026d4c4978a88210009ecf92d668c3f04c05a3982e80fa1d042544f1a66650ce04401f0009a5462902223919c9451600840026d4e835ca2a3815cd7dc48d270838546036223014108dd29491c833951d24405434203ed2c0803900a03dc081f00078d330a81500013a3c32a278cf7266696ca1968102420e4ef00f7023a40003b1d6db8708004da9d01b11180a085ad8dd0003914803b1d6545b71e3,
0x9b471074330a193126437820c002d55b87ac3e9b936caf84187d0001fca12a55341fc002744f69dd41a3869222c0f9b93924002d3780e6b55bc81e0fe0013a21d0ecb45a686009650c450590cc1cc000f1168bf4258003d6b55702551a4a840f8004e89ecf3a03594b3445abe64e12c3f8054466e50c3895d82b925a4728a7e0028004e89ec0f9b936c7247e05a5b88743b34d0ac08402a854705156a0911ea1814a8735fa2d0a188a0b219802800,
0x4e8b35689e74fa244b229565407d201b600c0001a81b1b06bcd60052aa590ef9fe0fe0193b86757c6a11c29a27807d2f1b600a00136a741c4fb83a14a52a0d848a915a2410573810ce00136a742846494d2471141f50e88357c6a10e1b916866086082518a4551827378d75320c750ca59ba8860cea845d14021024477b8168002c04a665f0e09b901000c021978060004243c3713c6999940ba0009ed2025e602dc4138270009b5311bc4c89a5480b4,
0x6020d84888a52251882245702b2404a1c6c21f40026d4e86e4db21c3326a14ab011c40d84888a592a44a32450e2000f39f25946e4db08b438af838830000554f39f25946d84582157c06c0027478677cff27700c06d1c0ae702e0c84056350b00459e3594798c6a345901f4f59ee69e978de26665022018140602358030004f66e4e48f41ee3115b34e6e687db7aef4a81f4001e73e4b28e488b0b4159a6856000514b21e73e4b28db08b0e2af80d800,
0x69a12cb488a0b2198180004f6890d79ec432b80130004da9d13d8d835e6b1120fd100b596e29f0ec06cef9fe00c5085a0302c8a68389eb106af8d421c6c2310131bc3986652f295602dc01b0911141e14629128c6247610464ee04048060009914328b520a58430263c69983fb382804f4778260009edb8078280624808ef56cd0013037070bf8130004da9ec458e25949f43ea5b1ac6f09e8f80feb01b821c106000f726669eca04407f0009b53a295,
0x2b2730efb8b438a1525a4728c41872a8b10600136a744f63f4d50805e47254fa4b1880dca015220c23d488300009b53a27b04c6086c00635e6b07e8805acb714f87606079d019f2594b34e488b188c9c118370701c57924b48e500ca9065220d888c0567ad68580060009d11c145462cec83291222b1125a473f01c4003c33c478ccea023fa5301c0004f63e05fb4e06e0013a27b2aa591579df3fc0e91c29a692b35689421164048401f70272404860,
0x3f42fc000a715e6505780080a74d48906678020063001600013688f1d8a30418004f6f0d120fd3542016e1c953e1681b9520e2788f198a33a5ccc5a374044d4ef875584531c334d3d4814e38710009d12025e52a244fc18b11436d808300009b53d8831fa0c16b2dc0369892f21c58606c0026d4f66bcf9ad61f8564efb8b43820d3125e58620c000835d6864418004f67c96b2db68c3f4f585a2b273c7e0ae0009d13d9b90606bcf9ad668c3f04b85a,
0x4f66bce48fd100a7c620370e20013d83b1fa6a8402dc55e7254fa1c6921681b8510006bdc59f31e8ba11c0306f00ec0027435ee38390300009d13dbc33ce80d652cd116af9938ae3726d80da3828a8c41807135e7cd6b3461f825c2d15939877dc138b43820ca90883de2fcec03b432e5c3519533e92c230813c478cc50516000e40729103600198b2e01cfa9803650182040026d4e8b5048872160e695186a1020eccf9a752029c72b3c076001e1896,
0x7068d00f376590e11098090009d1b624b2809151e28b0a20013681b2aa590ef8603d66e4db05123ce2c1d8814383d1310e20605491c20058606c002db70c7cc300004da9d13d9b936c144710814483f4d50825b872551a1c3508e14d2d1122182041691141657c051000e2d0e0f43500c11c0810009b5e19520a2988389aa3e67bdc5ad65b68707a0304702fcd435734e22c150e0594a8d4f9e6012310c6b833b08d12c3765ba7a828800060de018000,
0x7f0a54c5836212d0c1d8004e8f0c393840d403cfd1c708c650c893408c000ec19f08c03c002747d474c072a75220e40580f70202c002d43f08643539707600004a855d6864150004e892d2394648a8f1458100009b53125e5860240026d4f6554b21df3d6e2cdc9b60768707a075102988180290548e14faa3586d5cf1a5e188144f7b45012b29c10345220388300c6000400432f0100013a00c016cbdc0b3a01e519ae24b0180013a3c33cc024c6b81,
0x92680f28010b80ec002744f66bcd62241fa2016e29f098e05c181e18c0d1bc2d12020ec000524700e5802af51810129a8f284a8d4b8340000216d8603e477caa81b0005c8f58080005596fa4700c000028060105596fa4700a00136a744f606cd61b13547cd6b2db01079d01aca59a0417703b3d62b8ac9760520d07e06a53ea44e7b8420cfa03914001000136a744f66e4db0fc0f8508acabe68c77c3aa1c0b4e09ae02a47002c231f8076988cca5e,
0xe58028c52210147aa3048a7df782d506b650e02400094d2caa605a0013684c702410a51431c491cd42f241c94ca10240009d13d81b04c6086c1af3583f4402dc53e1d8260242aa590efb81706420632d106806c001e7594b344584504877c2115969a30c120007860180dbd207679d01aca59a114121de3be5d8cd2473d2a040d8004e89ec1238235e6b0630801160e58029f5221300738101ad341682f52a090003c32aa590ef8600767cc121e6,
0x546d18a182d3e491c452f25f08e0489452801e1aa07669a03459b812b253de89e23c6628b88ad3fa2c8b600e000f0caa9643be7f8122cd3cc9f4d03323ca1004f80105e31932a08706640548240009d1802ff19013106192702504d290845ab44178004daf0c22a38048ed4043ad5aab6d700763e2d10d02063e0334d42c0506004338e2320661041ae048001e1bd204831932b8254a11cc91e6092a7d53a473406341fa595d83346099834c69498824,
0x2865960409108c0013a1592aa79ccf3e659a31822b000721014628f5460b5cb06a2865960409103c00136a7435e6b10ead5010f48f48246f24204381e3d0594b0b8a56cdf84504518cc001caf8080a441600d546d503c34c086cc4278a501a001e19de3be66812000786360d79ac04879d01aca59a22c22abe01c778ef8423340ecb91e97a4038002d56881d81d8006000e42028c51ea8c6294f66213c1a0004e8f0dc10c66000e42028c522a3c07106,
0x518a3d5182d0a47c9e904f662788f199c3c228c009a442c0780004f14a13c001552c87f91c2f40a4001c137a3ce1a9fd82f000f0d669e63ce9f4d01552c8fed991e53fc1a82009f002de8178c6052001e181e3fc0a422acd3cc79d3e849344680c69646647f4f28b908027ca60016a20bc5d81e0009d1e18293cc79cd13fb3fa2283514c6f47fc631615f0244148004e89ed6538d7043181ca8c51ea8c2308a5f0244b09ef66cc9c170296020a400274,
0x9d13d959446038dc9e419ce257606949691d669f84700a4002744f66080da77446554dc80e4307b17624b48e5940f0002845655a22c168648cc10c522c912201b0009edf32233720380027b7cc3f0dc80d0009d13dbc300a45dd93b3754eac8b01b06a038c100d1a87b16aadb5c0078ef1df0de090ba8642b255400a2b434b2966b8d7cc3f0e91da08a2801a05741064cb12380d676c9d9613de801b3805000f0c0f1b10200a42282f18cc001c840,
0x608208d68cf0b400136a74494fe8521852182098905a0009d13d9af1b07cd6d85c0b49dd11a4a2aafe8980a42ec614e790c0b2a318928f0b2000a11591541700027b28a590560aa2b288c981cf30a5d82c90c518a4547bc66241680026d4e851456195122a542b9bc6386b4140326240c80014556e96c2b800378c71208360009b53a1425682d029036064a558d25b05e00014a77284ad05a02f0a4430a51982440a400291648910290002866489102f,
0x4945095a01b5a22d092b2433023c0d8004da9d01e0050be2c54702c06a0786c1ac052554b2277470928a12b4036b445a125648660478050000b0c100604c0b0002744f6164d522435820017a774465549805a0580c91c3fa59ab4434891210a1d4ab81482fc8de32a4800b000274114c04162387f4b356886912242143836702901f932a0580013694556e2b02ba31378c718226435a33d4582c10cad99b89905800136976114c042d14515815cc29bc,
0x4d5905e00a7d80dbb223004c0027b162a380d9b35986d5123900d81b4ac869446b351c14556e2b0a881e2b4884148b61a66b16b1f3036002021ad3780a4000d843a6b16e3ee130c9c0f0004da9d01603503c360d60292aa5913ba38
]
private def chunks_0_0 : List Nat := c_0_0_0
private def exp_0_0 : List (Nat × (Nat × Nat)) := [
(0,0xc000000000000000000000000000000,0x0),
(569,0x800,0x4000a0000000),
(501,0x0,0x400400000000000000400000000000000),
(574,0x2000000000000400000400000000000000,0x400000000000000000000000000),
(578,0xc000080000000000000000000080000000,0x20000000000008000000000000000000000),
(583,0x400000400000000000000,0x400004440000000000000000000000000),
(601,0x400000000000000,0x2000004000004000000000000000000000),
(615,0x2000000000000000c00000000000000,0x44000000c0000000000000000000100000),
(621,0x80000000000000000000000000000,0x20000000000000000800000d00000000000),
(19,0x100000,0x50000000004000),
(624,0x2000000080000040c00000000000000,0x40000000004400000440400000000000000000000000),
(628,0x20020000000c0400000c00000000000000,0x4000000000000000400000000000),
(631,0x800080000000000000000000000,0x80000000480000000000),
(647,0x2400040000000040000000000000000000,0x400000008000000000000),
(664,0x102804,0x100000004010),
(666,0x880000000000000000000000,0x2004040000000000000000000000000),
(667,0x800800000000000000,0x2000000000004040000000000000000),
(60,0x0,0xc04000000000),
(714,0x20000000000000000000000000000000000,0xc020000000004000c0000000000000000),
(963,0x800000000000000,0x8000000000080000000000020000020000),
(669,0xc000000000000800000040000000000000,0x20000000000000008000000000000000000),
(964,0x8000080000000000000000000000,0x2000400400000000000000000000000),
(965,0x40000000000000000000000000000,0x1000000000000400000009000000000000),
(966,0x400000000000000000,0x2000004000000000000000004000004000),
(278,0x0,0x200000000000004400000000000000),
(967,0x700000040000000000000000000000,0x80000000000000000020000000000020000),
(969,0x700400000000000000000000000000,0x3300000000002020),
(488,0x0,0x10000010000000000020000),
(527,0x28000000000000000000000000000000002,0x1002000004000000000c00000000000000),
(970,0x800000000000000000000000000,0x20000000000000000800000000001000000),
(971,0x20000008000000000000000000000000000,0x80000080000000000020000),
(626,0xc000008000000000000000000000000000,0x20000000000000000800000000000000000),
(280,0x0,0x40000000000002000000000000008c00000000000000),
(654,0x800,0x404000000000),
(659,0xc04800000000000000,0x2000000000000000000000000000000),
(926,0x2000008400040000000800000000000000,0x21000000004000080800001000020000000),
(972,0x10000008000000000080000000000400000,0x4402000000400000040000000000000000),
(297,0xa000028000000000000000000000,0x8000000200200000080000000000000000),
(387,0x8080000000000800000000000000,0x20000000000000000800000000004000000),
(973,0x700000000000000000000000002004,0x1000004004000000007700000000000000),
(974,0x8000008000000000000000000000000000,0x24402000400400008080000000000000000),
(975,0x400000000000000000000000,0x1000000000000000000400000000000081),
(22,0x2800000004440004040000000000020000,0x409000800040080),
(740,0x0,0x8800800000004000000002400),
(825,0x0,0x808800800000004000000000000),
(34,0x0,0x10001000500000),
(682,0x14000100000000000000000020000000,0x0),
(977,0x700000000000050000000000000000,0x80000000000000000000000000000000000),
(956,0x2000000000000044000000000000000,0x40000000000000000000000000000000000000000000),
(978,0x8000000000000000000000000000,0x8000000000000080000000020000000000),
(979,0x8000008000800000000800000000000000,0x20000000000000000800000000000000000),
(980,0x4000004,0x1000044000000000400400000000000000),
(981,0x8000000,0x30000010000000),
(982,0x0,0x20000000000000080800020000020000000),
(6,0x200000000000000028000008,0x200000010000404),
(987,0x2400040000008040000000000000000000,0x1000004800000800c00000000000000000),
(985,0x400000400000000008800000004000000,0x21000004000800000c80600000010000400),
(67,0x4000000000004,0x1000000000004400000400000000000000),
(66,0x0,0x1000040000000000000000004700000000000404),
(988,0x40000000000000000000000000000,0x3000004000000004000000000400000000),
(45,0x0,0x10000011000000),
(984,0x2400000400000000000800000000000000,0x21000000000000000800000000020000000),
(986,0x400000004000000000000000,0x3000004000000000000000000000000000),
(989,0x400040600000000000000000000000,0x1000000000000000000600000000000000),
(990,0xc000000c000000000000000000000,0x4c00000000000000000000000),
(73,0x400400000000004000000020000008,0x1000041400000000020000040700000000022000),
(376,0x400000060000000000000000000000,0x400000000000000000600000000000010),
(991,0x400400000000004000000020000008,0x1000041400000000000000040700000000022010),
(161,0x8000800000000000000000000000,0x20000000000000080800800000010000082),
(282,0xc0c000000000000000,0x4040000000000000000),
(444,0x0,0x404000c000000),
(992,0x40004,0x20000000000800008008000000008000000),
(821,0x60000,0x10001000000000),
(276,0x800000800800000010000010,0x20000000000000008080010001000020000),
(649,0x40000800000800800000010000010,0x204000000000000080c0010000000000000),
(993,0x800000000000000000000000,0x20000000000000008000010000010000000),
(994,0x10000000000000000800000000000000000,0x40000000000402000000000000000c00000000000000),
(954,0x80000000000000000000000000000000000000000000,0x40000000000000000000000000008000000000000000),
(996,0x800000000000000000000000,0x8800800011000080000000),
(681,0x4000008000000000000000000000000000,0x40000000009002000000000000000c00000000000000),
(468,0x2000000000808000000000000000000,0x1000000000004000000001000100000000),
(744,0x30000000080000000080000000000000000,0x8000000440000000040000000000000000),
(997,0x20000,0x440000000040000000000000000),
(998,0x400000400000000000000000080000010,0x2000000040044000040010000000000000),
(207,0x400000404000000000000000000000010,0x3000000040004000040010000000000000),
(2,0x34000000000000000000000000000000000,0x0),
(637,0x28,0x800000404000000040000000000000000),
(640,0x30000000000080000000000000000020000,0x4000000080000000000000000000000000),
(293,0x20000008e0000088000000000080008,0x4000000084400000000a20000000102000),
(455,0x2400000400000000000020000000000000,0x1000000004000000000000000000000000),
(438,0x30400000400800000088c00000000000000,0x100000c804000000000020000000000000),
(502,0x100000020000000020000000010100000,0x200000000200000000000000000000000),
(604,0x800000000100000,0x8880000000008020000000000000),
(729,0x30000000000000000000800000000000000,0x4000008880000000008020000000000000),
(118,0x2000000000040000000410400008140000,0x1800004004400040440000000000024000),
(504,0x20000000c0000000000000000000000,0x44000000000000000e0000000000020000),
(741,0x8,0x800000004000040040000000000000000),
(840,0x2800000000000000000010000000000000,0x1400000000000000000400000000000000),
(865,0x200004000000c0080000000000000000008,0x4400000080000000080608000000080010),
(912,0x104000,0x880000000008000100000000000),
(995,0x101000,0x4000000800800000088000000000002000),
(999,0x100000,0x4000000880800000088000000000002000),
(253,0x100200000004000000c000000000100000,0x400004000800840000400100000000000),
(709,0x1800000040000000000000000010000000,0x2000000000400000000000000000000000),
(1000,0x20000000c0000000000000000000000,0x100000000002000000080000000800000000000000000),
(1001,0x902,0x280),
(1002,0xc000008000000800000000000000000000,0x800000000000000000),
(1003,0x200000000000000c000000000000004,0x22000000000c00000800000000000000000),
(1004,0x9802008000000000000000000001000004,0x2000000000400000400800000000000088),
(1005,0x0,0x8000000080080080800000000010000000),
(784,0x4000000800000808008000002000000000,0x10000000001000),
(561,0x800000000000000000000000000,0x10000000000000000000800000000000009),
(565,0x0,0x34000004001000),
(448,0x2400000000040400a00000000000000,0x80800000000000000000),
(111,0x10000048000800000088000000000000000,0x4000400400040040000000000000),
(451,0x40000000000404000000080000000,0x1000000004400000000440000000001014),
(453,0x22002000800000800000c00000000000020,0x40020000000200000),
(733,0x3000000000040000000000020000000000,0x100000000000),
(748,0x3000000000000000000000020000000000,0x40000000000000000),
(1,0x3400000000000000000000000000000000,0x0),
(636,0x0,0x400000000000000000400000000000014),
(639,0x23002000c00000000000400000000000000,0x800000000000800040001020000000000),
(737,0x28000000080000000000000000000000000,0x800000000000000000000),
(872,0x0,0x140020000000),
(109,0x22002000800000000080400000000000000,0x1000000400000800040001000000000000),
(1006,0x420000000000,0x20000000),
(237,0x400400000000400000000000000,0x1c0000400000000404000100c000000000),
(1007,0x2000000000000000000000000000000,0x1000000880080c00000001000000000000),
(332,0x2000080000040400000010400000400000,0x400000800080880040001000000100000),
(925,0x820000000,0x48800000000000),
(1008,0x400000400000000000000000021000000,0x1000004004000004000000000000000000),
(1009,0x0,0x200000000000016),
(1010,0x20200000000200000000000000,0x820000020000),
(1011,0x80a00000000000000,0x4000000000a00000000000000000040000),
(1012,0x80a00000000000000,0x40000000a0000000000000000000100000),
(25,0x8000080000000008080a14008000000000,0x4000000800800080800000822000040000),
(100,0x2002000000040400000c00040000000000,0x40000040008000040c0008000000020000),
(284,0x800040000,0x2000000000880080080000800000000000c),
(425,0x0,0x4000000880000080080000000000000000),
(428,0x0,0x1000000000004404000000000000000000),
(446,0x80008000000080000000000880000,0x800000000001000000),
(832,0x2020000000,0x8000088800000080000000000),
(1014,0x0,0x22000000800000),
(922,0x80008000000080000000000880000,0x8008800000000000000000),
(120,0x2000000000000000c00000000000000,0xc000000c00000080008000000),
(84,0x18000012000000,0x40400004000000000002020),
(103,0x20c4000000000000c08000000000000,0x40000000001000000804000c08c00020080000000000),
(152,0x28000000,0x808000088000000080000000000),
(230,0x20040000c0000000c00000000000000,0x40000000004400000040000040000000000000000000),
(231,0x2000000000000000000000000000000000,0x1000000000040000040000000000020000),
(447,0x80000008000800000000090000000,0x800000080080000000000000000),
(606,0x40000040000,0x200820000020094),
(512,0x40600000000000000,0x400000060000000000000000000100000),
(445,0x2000080080000040e00000000000000,0x4400000040840000080000000000100000),
(469,0xa00a0000000000000000000000,0x4000000000800000000000000000000000),
(406,0x404400000000000000000000000000,0x200000000000002000000000000e0),
(663,0x8000000000000,0x40044400000001000000000000),
(829,0x40000,0x2000000000400000404000000000000000),
(867,0x0,0x400000440404020000000000000),
(903,0x10000000100,0x40000040440004000020000000000),
(1016,0x10000400000000,0x20000080500400),
(82,0x8000000000800000000000,0x200000008080444c8004020080080000000),
(132,0x8800040080000000800000000000000000,0x80000004408400000000001000000),
(212,0x4000000000000000808000000001000100,0x8000000000100000000),
(87,0x1000100,0x4000400404008000000000000),
(136,0x4480080000000022000000000000,0x44000000008400000002000000000000d4),
(507,0x1000004000000000000000000000000000,0x40000040000000000020000),
(710,0x1400000000000000000000000000000000,0x40400000000000000000),
(189,0x1000004000000000000000000000000000,0x440000040404000000000000000),
(70,0x400000000000000000000000000,0x400000000040000004400000000002800),
(717,0x3000000400000000000000000000200000,0x400000000040000000000000000000000),
(758,0x700000004000000000000000000000,0x3300000000000101),
(417,0x3400080000000000000000000000000,0x400000000000000000600000000000010),
(770,0x3400000000000000000000000000000,0x4400000000000000000e00000000000004),
(63,0x700000000000000000000000000000,0x7700000000000101),
(193,0x80008000,0x4004000000404000000000004000),
(617,0x80000000000800000000000000,0x14000080800000008080000000800000000),
(818,0x4000000000000800000840000000000000,0x800000008000000000000000000),
(704,0x10000000080000800000800000000000000,0x4000000800000000088000000000000000),
(597,0x10000000080000000000000000000000000,0xc000000800000000088000000000000000),
(1017,0x2400000000000040000000000000000000,0x40000000000000000000000000000),
(1018,0xcc000000000000000000000000,0x4400000000080000000000000000000000),
(1019,0xc00c00000000000000,0x4400000000000000080000000000000000),
(65,0x700000000000000000000000000000,0x5700000000000202),
(75,0x700000000000000000000000000000,0x7700000000002020),
(153,0x2400000000000000000000000000000000,0x44000000004000000400000000000),
(155,0x400000000000000000400000000000000,0x44000000000004000000000000000),
(968,0x88000000000808000000000000,0x800000020000080000000),
(558,0x40000c00000000000000,0x880000000c000000000000080000000000),
(610,0x8000000000000040000c00000000000000,0x2000000000c400000800000080008000000),
(861,0xc00c00000000000000,0x4040000000000000000),
(1023,0x400040000000000000400000000000000,0x2000004000000404004000000000000000),
(248,0x400004000004000000000000000000000,0x40000000000000000000),
(1025,0x400044000000000000400000000000000,0x2000000000004040000000000000000000),
(139,0x0,0x800000400000400404020000000000000),
(1027,0x0,0x3000000000004400400000000000000000),
(1028,0x80000000,0x48000000004000),
(1031,0x80008000,0x8800800008000000004000),
(1024,0x400004000000000000400000000000000,0x1000040000000000000000000000000000),
(143,0x400004000000040000000000000000800,0x4000400000008000020004000),
(236,0x20000008800000000000800000000000000,0x800000010001020000),
(281,0x400044000000040000400000000000000,0x1800000000004400044000000000000000),
(217,0x400040000000000000400000000000000,0x1800004000004044000000000000000000),
(222,0x400000408004000400000000000000000,0x800800021000080000000),
(405,0x400040000000000000400000000000000,0x1800004004004040000000000000000000),
(433,0x400040000000000000400000000000000,0x800004004004000000000000000000000),
(283,0xc0000c00000000000000,0xc00040000000000000000),
(452,0x8008000000000000000000000,0x800000020000000000000),
(249,0x80000800,0x68000000000000),
(24,0x80200000800800482000000008,0x80000022880c000080000),
(79,0x740000000000000000000000000000,0x3300000000008080),
(233,0x400000000000000000000000000000800,0x4004000400004008000000000000),
(39,0x0,0x400008000000),
(429,0x700000000000000020000000000800,0x2000004000400000007700000000000000),
(449,0x4800,0x20000000000000),
(164,0x704000000000000000000000000000,0x3300000000004040),
(197,0x700004000000000000000000000000,0x3300000000000808),
(380,0x2400040000000000000000000000000000,0x4000000000000800),
(413,0xa,0x440000000000400000000000000),
(196,0x700000000000000000000000000000,0x1000040000000000000000007700000000004006),
(351,0x70000000000000000000000000000a,0x400000000001700000000000801),
(72,0x700000000000000000000000000000,0x5700000000001010),
(623,0x80000800,0x400000004000),
(145,0xc00004000000000000000000000000000,0x40000000000000000000000000000),
(160,0x700000000000000020000000000020,0x5700000000008200),
(125,0x2c00000000000000000000000000000000,0x0),
(94,0x400000000000000000000000000000000,0x800004000000000000000),
(163,0x400000000000000004000000000000000,0x2000044000000000000000000000000000),
(171,0x400040004000000004000000000000000,0x4000000000000000000000000000),
(176,0x1400000000000000004000000000000000,0x0),
(183,0x40004000000400000cc00000000000000,0x80000000003800004004000800000000000000000000),
(187,0x400040000000000404000000000000000,0x60000000000000),
(188,0x400040400004000400000000000000000,0x4400800800021000080000000),
(201,0x40000c00000000000000,0x180200400c400000000000080000000000),
(242,0x2400000000000000000420000000000000,0x1000000004000000000000000000000000),
(257,0x0,0x180200400c4000c0000000000000000000),
(266,0x4000000000000000000000000000,0x800000000000040040000000000000000),
(275,0x400040000000000004000008000008000,0x1000000000004000000000000000000000),
(291,0x2000000000,0x1000000004004004000000000000000000),
(295,0x400040000000004004000008000000000,0x20000000000000),
(300,0x0,0x1000000004004004000000800000000000),
(330,0x400000400000400000020000000000000,0x1000000004004000400000000000000000),
(359,0x9000000,0x20000000000000),
(200,0xc00040000000000000000000000000000,0x0),
(362,0x400004000000000000000000000,0x400000000008000000),
(381,0x2400040400000000000020000000000000,0x1000000000000000000000000000000000),
(408,0x400000000000000000000000000,0x2000000000000000400000000001000000),
(418,0x8000800,0x40000000004000),
(431,0x2000000400040000000000000000000022,0x1000000004000000000000000000000000),
(435,0x2400000000000000000000000000000000,0x1800000004004004000000000000000000),
(96,0x2400040000000000000000000000000000,0x1800000004000004040000000400040000),
(92,0x400040000000000400000000000000000,0x800004004000400000060000000000000),
(464,0x800002800,0x20800000000000),
(466,0x10100000,0x10000000004100),
(543,0x2400040000000000000000800000000000,0x800000004000000000000000000000000),
(559,0xc0000c00000000000000,0x400040000000000000000),
(450,0xc000c00000000000000,0x400c00000000000000000),
(564,0x2400000000000040000000800000000000,0x4000000000000000000000000),
(575,0x0,0x2000000000000000400000000005000000),
(581,0x400000000000000000000000,0x2000000000000000400000000001000000),
(584,0x0,0x1010200000000000000400000000000000),
(587,0x20000,0x30000000000000),
(591,0x2400040400000000000000000000004000,0x1800000004000400400020800000000000),
(625,0xc000c00000000000000,0x400400000000000000000),
(629,0x400040000004000000000000000000000,0x800000004000000000003000000000200),
(148,0x400000000000000000000000000000000000000000000,0x200000000000000000000000008000000000000000000),
(521,0x80008000000080800000000080000,0x80800021000001000000),
(366,0xc0000004040000c08000000080000,0x1800004004400080800021080001100000),
(146,0x2400040400000040000408000000080000,0x1800000004000480440020880001004000),
(219,0xc00004000000000000000000000,0xc00c00001000001000000),
(318,0x20000000808000800080008000000080008,0x820000000100000),
(364,0x20000000800000000080000000000000010,0x80000000000000820000000100000),
(141,0x400000c00000000000008000000080008,0x1800080004000480c40420880001004000),
(286,0x0,0x80000000000000800000000a0000000000),
(311,0x30008000a0000000000000000200008,0x800000204000000040600000000020000),
(328,0x10000000e0000000000000000000000,0x4400000000000000000c00000000000000),
(348,0x400040000000000004000000000000000,0x2000004000000000000020000000000000),
(383,0x24000080000000000000000000000000000,0x80000000080000000000),
(378,0x2000040040000000000000000000000,0x4000000000000000080000000000120000),
(487,0x20000080080000000000000000000000000,0x80000000080000000000),
(98,0x4000000008000010,0x2000000040004000040030000000100000),
(503,0xc000c000000000000000000000000,0xc0004000000000000000000000),
(531,0x20000000080000000080000000000000010,0x80000000080000820000000100000),
(568,0x400040000000040004000000000000000,0x80800000080800020000000000000),
(390,0x10000a0000000000000000000000000,0x4000000000000000000a00000000000004),
(483,0x4000000000000000000000000,0x800000000000000040000000000220000),
(441,0xc4000000000000000,0x40000000000000000000000000000000000000000000),
(479,0x10000a0000000000000000000000000,0x4000000000000000000a00000000000002),
(572,0x30008800e0000000000000000000000,0x4000000440800000000000000000000000),
(643,0x20000000000000000000800000000000000,0x800000080808020000000000000),
(632,0x20000000000000000000800000000000000,0x10000000008000080800000020008000000),
(652,0x20000000000000800000800000008000000,0x10000000008000000008000000000000000),
(665,0x0,0x1400040000004000000400000000000000),
(668,0x20000000800000000080800000000000010,0x40400000000000420000000100000),
(226,0x800000040004400000000000000000000,0x40080008800400000000084000000),
(115,0x800000000000000000000000000,0x80000000800000000011000000),
(614,0x4000000000000002020000,0x2400000000000000440000000000000000),
(672,0x28000000000000000000800000000800080,0x80080000000020000000000),
(673,0x2000000044000000000018000000000000,0x40000040000000000000000000000),
(157,0xc00000000000000004000000000000000,0x40000000000000000000000000000),
(683,0x400004000000040000000000000000000,0x3000000000004000400020000000000000),
(686,0x3000000040000000000000100000000000,0x40000000000020000000000),
(658,0x400000004000000004000000000000000,0x8000000c0044080800020100000020000),
(685,0x800000000004800000010100000,0x4000000c0004080000420100000001000),
(83,0x20000000004000000084800000000000000,0x80000080800620000000000000),
(423,0x1800000040000000000000000010000000,0x0),
(165,0x900,0x20000000000000),
(612,0x700004000000000000000000000002,0x400040400000000003700000000000800),
(334,0x704000040000000000000000000001,0x400000000000000003700000000004000),
(27,0x400700000000000000000000000000000,0x10000c0000000000000000007700000000000000),
(180,0x20000000080000000080800000000000010,0x20000000200000),
(357,0x700000000000000000000000000804,0x7720000000000000),
(385,0x28000000080000000000800000000000000,0x0),
(596,0x20000000000000000080800000000020002,0x8000000000000080000000000000000000),
(630,0x4000000000000000,0x800000400040000000000000000000000),
(653,0xc00000000000000004000000000000000,0x0),
(648,0x400000c04000000004000000000000000,0x800000000004080800020000000020000),
(211,0x0,0x8000000000080080080000000000000000),
(657,0x20000000080000000000800000000000012,0x8000000000000000080020000000000000),
(439,0x400000004,0x20000000000400),
(326,0x14000100001000000000000000000000,0x1000000000004000),
(550,0x400000000000026000000000000000,0x2000000000000000000000000000000000000000),
(315,0x404000004000000000000000,0x3000000000000000000000000000000000),
(419,0x4000101000000000000000000000000,0x1000000000000100),
(298,0x20000000000000080004800000000000002,0x8c00000000040000080000000000020000),
(110,0x400000060000000000000000000000,0x404000000000000000700000000000002),
(28,0x40000000000000000102010,0x2400000000000000040030100000800000),
(122,0x400000000040006000000000000000,0x1000000000000020000000040000100010000000),
(191,0x4000000000000000000000800000800,0x8000000000000001120800000000008),
(61,0xa0000000000000000000000000,0x80000000020000000a0000000000020000),
(71,0x400044404000040004000000000000000,0x3000000000004000000020000000000000),
(250,0x44000000000000082,0x2800040000044000000020000000000000),
(287,0x402040004000040004000000000000000,0x9000000008000000000020000000000000),
(170,0xa00a0000000000000000000000,0x8800000000000000000000000),
(21,0x20000000084000000000800000000000000,0x1000040000000000000000080720000000000000),
(121,0x400004000000040004000000000000000,0x3000040000004000000020000000000000),
(140,0x400000000000000004000000000000001,0x3800040000044000000620000000000010),
(57,0x4000000004000000000000000,0x1c00040000000000000400000000000000),
(64,0x2c000000000000000000000000000000000,0x800000000000000000000),
(77,0x40000004000000000140015,0x2400000000400000040030100000800000),
(149,0x20000000000140000,0x4001000080800000000200000000000080),
(229,0x800000000000000,0x8000000880000000000030000000000000),
(288,0x404004060000000000000000000000,0x200000000000048),
(245,0x440000,0x8088800080000000180000000000),
(215,0x0,0x4000000080080000080000000000000000),
(296,0x80000004000000000000000,0x4000000c0040800080420000000000000),
(221,0x4000000004000000000000000,0x1400048000040008080420800000000000),
(48,0x20000000004000000004800000000000000,0x1000041000000080000000080720000000000000),
(76,0x4000000800000000000000001000000010,0x10000008080000008000020000000000000),
(147,0x44000000800000004,0x10000048080040088000008800000000000),
(9,0x2c000000000000000000800000000000000,0x0),
(3,0x21000400004000000004800000000000000,0x1000000400000080040000080620000000000000),
(20,0x20000000000000000000800000000000000,0x80080000080000000000020000),
(31,0x800000000000000000000000010,0x10000008080000008080020000000100000),
(16,0x20000000004000000004800000000000000,0x1000040000000080000000080720000000000000),
(33,0x700044000000000000000000000002,0x400000000040000007720000000000000),
(23,0x20000000000000000000800000000000000,0x80080000080010000000000000),
(50,0x20000000000080800000800000000100002,0x80000000000020000),
(52,0x20000000800080000000000000000000000,0x800000008000000000000),
(56,0x8800,0x48000000000000),
(68,0x700000000000000000000000000000,0x7700000000008080),
(36,0x4700000010000000000000020000002,0x8000000000000007700000000000000),
(62,0x101000,0x20000000),
(90,0x24000000000000000000000000000000000,0x800000008000000000000),
(93,0x24000000000000000000820000000000000,0x8000000000000),
(99,0x400000020000000000000000000000,0x400000000000000000600000000000012),
(104,0x4040000000000000000000000,0x400000000000030),
(169,0x400000004000000004020000000000000,0x1800000000044000000000000000020000),
(208,0x20000000800080800000800000000000000,0x808000000000000000),
(216,0x10000200,0x808000008080800a000000000000),
(203,0x20000000800000800000020000000100000,0xc000000000000000080000000000020000),
(206,0x400004000000440000000400000000000,0x8000000000800),
(17,0x700000000000000000000010000010,0x7708500000004000),
(154,0x20000000880000800000820000000100010,0xc000000000000000000000000000020000),
(42,0x2000c00000000000000000000000000,0x2000000008000000c00000800004000000),
(131,0x800000040000000000020000000000002,0x40400000000000408100002000080),
(156,0x400000000004000000000000000,0x2000000000004000000002000002000000),
(182,0x24000c4000000000000000000020200,0x44000000000800000c0600000000000018),
(202,0x20000c0000000000000000000000000,0x44000000000000000c0000000000040000),
(97,0x31802000c00000000000000000000000000,0x400000000004000000),
(101,0x8000800,0x80000000800808000000000000000),
(214,0x40040000000020000000000,0x2400000040004004000400101000000000),
(220,0x10000000000000000088000000000000000,0x80000800000058000000080000),
(224,0x1000000000040040000000020000000000,0x40000004000000105000000000),
(167,0x0,0x2400004000400004000400000000000088),
(32,0x40000000000000000000000,0x2000000000000000400000000004000000),
(30,0x20000000000000000080800000000000082,0x4000404000c0080040000000000000000),
(74,0x800000008000,0x88080008000020000000200),
(114,0x20000000800000000000800800010001080,0x80880808008020000000000),
(179,0x4000000000000000,0x2000004000004000000000000000000000),
(38,0x1000004000000040000000400008000000,0x2000000000000000400000000004000000),
(185,0x1000004000000040000000400000000000,0x2400000008800884800408000004000000),
(85,0x2000000000000084000000002000000,0x4000000c0080800800402000000100000),
(124,0x900200c040000000004020100021000002,0xc0800800008020000002010),
(126,0x2020004,0x2400000000c00804840000000000000000),
(37,0x800000000000000,0xc000000800080000000000000000000000),
(54,0x100000001000,0x800800080008000000000002000),
(55,0x2400000800000000000000000000000,0x4400000080080000000600000000000004),
(173,0x2000004000000004000000010000000,0x4000008c0000800040010000000000000),
(130,0x0,0x8080000808800000001000000000),
(174,0x440004000000000000000000000000,0x20000000000002000000000000c8),
(190,0x140000,0x4001000080800000080200000000000080),
(112,0x20000000000000c4800000000000000,0x880800000800000000000000000),
(47,0x20000000000000080000800800000000080,0x800000000000000000000),
(128,0x20000000040080080000800000010000002,0x40000040840000400000000000000),
(95,0x20000000000080000000800000000020002,0x4000000080000000000000000000000000),
(80,0x880000800000000006000000,0x808000000000000000000),
(11,0x88000808060000002000006,0x80080080000000000000000e080),
(8,0x1800000000000000000000000000000000,0x2000000000000000400000000004000000),
(15,0x0,0x10000000000000808000008000000000000),
(41,0x31802000400000000040000000000000000,0x800000000480000000004000000),
(10,0x20000010100802,0x18000000001280),
(14,0x340000c00000000c000000000000000,0x200000000000808),
(5,0x20000000080080000000000000000000000,0x800000008000000000000),
(7,0x0,0x1000040400000000000000044700000000020000),
(44,0x700000000000000000000000000001,0x2400000000000000007700000000004100),
(51,0x700000040000000000000000008800,0x1000040400000000000000007708000000000002),
(58,0x20200,0x80080800000000000000000),
(35,0x700000010000000000000000000000,0x400000000000000000600000000000002),
(69,0x888000000000000000000008000,0x800800008000000004000),
(78,0x700000000000000000000000000000,0x7700000000004040),
(12,0x4000000000020000,0x440000000000000100000000000),
(13,0x4000000000020000,0x800000440000000000000000000000000),
(81,0x400004400000000000060000000000000,0x1000000000004000000000000000000000),
(46,0x400000404000000004020000020000000,0x1000000000000000000008000000000000),
(53,0x400000004000000404000000088000000,0x1000000000000000000000008000000000),
(86,0x400040004000000000000000000000000,0x400000000001000000),
(49,0x40204000c000040004000000000000000,0x1000000000000800800008000000000000),
(91,0x400000404000000004020000000000000,0x1800000000000000000000000000020000),
(4,0x20000400004000000000820000000000000,0x1000044000000000000000000708000000000000),
(29,0x800000000000010,0xc000000080080088000000000000000000),
(40,0x4000000000000000,0x3000000000004400000000000000000000),
(18,0x20000000004000000000800000000000000,0x1000040000000000000000000700000000000000)
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem chk_0_0 : blockCheck 11 11 2047 127 967 57 0x100000000006dfa00000000000bec00000000001bd8100004000000004100000004000000006622000000206e0002004064400000000000400440444464041118000144b90c80000000000000000008000020a200011900000002021a0800100120000000800180001210030233120904d001200dc88e000000000000000000000000000000008000900000150000000010011000080000000000010110011102062001132844600000000000000000000000000000080000001000010000050010100100330031010103001000003000001010011113103001200258000404b24220820080803b3bbb9efd84000000644638840400007073a0000000006460063b210000000034014034eda800000000006800068063ddaf6c1c06ec0dd81bb0008008000dccfed7e7003000002afcdfcdefe00349a0d40dfffedfff0e30e38effbfffd50006600a00289e20a38828828e3bb3333b932f73323441557551071df7ed5d41073511fdffffffbbb800000000000000080000000000000002000000000000000000000000000000000000000000000000000000008028004000041292cc32e32a02020c20820af3337223331333b323a3313122283010337329330133610000133b1fcbbbd9955957453323a20333323223333bb3332333603013030300333238331ddd5d55ff8ffffa7f3f8ffffed 0x0 F_0 known_0_0 chunks_0_0 exp_0_0 = true := by decide +kernel
private def known_0_1 : List (Nat × Nat) := exp_0_0.map Prod.snd

private def c_0_1_0 : List Nat := [
0x4ec9e5a045e13b218ec13813524859a505d80a5cbab8134001bc9fb7266bdf39b089322231b7a7169d93cc193ff1784ea5f90c7609c26313524859af642c2bcb216400050a1c8af5ed248004913ce6061e4527ee0019ab36784fa1c9a527eeb08fbbe1278a7dfd393000f9e444877172440023547479e20a7e302e2e4433665ecc9f401c1f27a52933c26f1787abef48e0cdcc800908e2dccb8b000de64433566c6dcdc3c22f30ecdb0a56f451cec490,
0x368e90bb2f536427c05c476682844d000474de4dbbc27beb08e63e127ca7ce7be82a0cd07cb400008e91e9da0808599ab366609bcdc3fb7d078c57a3f76ebd5271543ae0a106b0a6140004d2896801010b336298fa1fd2528722680026343850a1ca187c2a7d503e88bcff93caf57f6d000028950870944800474941293f5720fa14ba456691747cc5e7fc550a82795ce3f1e108757261c6d26300010059b364a4fa10b00046ade4d7be789322231b7a,
0x3840019a3fe016a81f38004a0949c83e848affa2ebbf0008ea423b7508941293907d09159a45d1f20722f33c76e001a039948ee4d499d339aa1142000474a7d503e88bccd07c81c678edc003e190ae640023a41a82d0413a7260011a83081cd00002354750f23b9e78830f5cca8265e6064201c0803e4aa42467882c45a628bca655002b7c294242bbf526735318006f2612291bc878a044d1b039ac2931c8a6809d93cb358bca822ebe148eb08061b3,
0x6f2294ed040920e2e0ca7636e6e1fd9794da6d857b7a5ea750808004748f5bcc37876fd8d9bc2368fe53b27966a5da0c9b213ee2dbd44728917cf5101064971fe2134344e12c1fd14a0011ea5f8c42693c18b8ee79da12827d0939293c605122a341b87850d9611da7c2a7c4d000134296443f77169f84d0006f298e291813847682021666acd9379b7370fec579795ea6d852b7a3a8760a38a5000edd40c8777ed0123be77d0a7dcca84512708eb23f,
0x5349881d02a4840400023d6f317241c7e716284db9b87f65e4db37a8bf180e19843021f4578006f29d93cb358bca822ebe148a91dc800c4a1229611b3368e90bb2f513ef9ca38a1142001bc9af36118e432798bc2740023a6f2768200108b920c579af361126444636f4e2d3c9d876027506a0b270544b593a2340400033566c6e1fdbe886c93868c6030270c5780047a9e0c59ed684529f41e949c94996c8a166041379b415eb000eae85d409c08000,
0x2684e87e0500008e9bc9b37846d059a764f25d9bd09f07a7097ab10018a7d501dc7e811ca39351f05387985035c0f40000b7707080019060a6ecdb0004f2b0de11b2000de9cc1dc2d60011aa7f5d20a4a88002771110d2094ce510003793666d05997688e27c9c00053ea800491a000de4d99b43645d85980073111cfc8af000941293900129162e89a0008f5c4b676c2431b110a87459080a5f8c42680809d15e6253c18b3dad094414a7d0810f4a4e,
0x1a657cea00047a6a1db0ec2985d40023d4d6ae174a23070044c3a4e4088a813a9a572ba8020110008d4188295809402315c0008f5bc94d2ba3b0d419c3b6d91b2bf635eda4ba92539e504928002b84fce813f0008d49f9421a66e0003796dc7f0e3b6466a6bce317535c0011aa3a066fb810aec2ec000c4a7891a51c0019031abec3c8790008e81602d4920b00037936e6e02097926a0011e99031a3907841750e3cc0023a0160355009f0008e87c8f5,
0x50a790980046a8e91e94d412678430f85e653cb7953444220788cc868b05310197a0914140334e6909032130008d51d3960d6b052f8194169153a0337dc7999418a1208240023530862d05a5f6701ac1614d48e244ab0006c24281f83c07c0ecab03b0008d51d0291a6940af94c4589152303340490924bee40c31d2f95920a7f40023a47b0f1a99ed0385359b9e3302d38f51f90008d5030d74847a80026b58e88cec00046a0c5cf2450f061cd1a2c,
0x6bed80dbc4b2f473ce496029c38cd383f6c2599a183e2143ed182332caae56f0410087557a83e0008d51eb79396721e99b73045fc3f07b2961ec002356f2c9803a1a052a460bc0d830adc35334790960e59ce390f4ca097f1a4970003793366b0f811725c73d6f2580010d98f43e18a4f10d00046a8e9099e9736989162450661b52119e1323e0b7a130008d51d23d4268b1228330da908cf0861f0bcca796f2a68884409940c3321a2c14c49cc1c095,
0x4123a82f99e5d41ed9316548a0cc363ee6500f800019582039c8250680021689650008d51d20454489c3da4548e065622c140c038b7a971249244240b2b07911223f0f60011aa3a066fb836242492940ac20643eb6e1a0290f60011aa3a4582f9228337dc0c1212494a03ad3132d1325bd6d8e4052a460bc0d56eba0f20044e8a5d020410008d51d23d6f27a5cd9e34c4cb5162450661b5f7030484924cf2504a40e84c86c2de3912e20452ea783da58,
0x65e0a50d20478ea5c139db01cba97b1bf01aa942f80046a8e8dda7e1c81050205f65268c14a193b6c257b45d7e601c06b340be0011ac178688fc14c3e63c55c6285f0008f5e3a9704e0397530737c104002354748f5b81986e2e68dda7e502a181f24f4081051624548c0cd13a4249281925aa53d27b4f18144b698996a524160c1e381333ca5d588901084f0988cd37cadd7400407c000a6b9b0be921512020820011aa3a47a6fd7ba136700f82094d,
0x6d2d022eb1215a2b40018d3466ed0ca865d42f03d80046a8e9bca2c48a9195f03344e9092485f0f66ed3f0f3346875280eb4c4264b7a4b5b6b20721cf052538ff0e365617c0037982e8fe1a43e1e6818b7a4b5902ace79c9278539b50c53fcda573a6c3aa3cc002354e60a52800843ac98798003206360ba3f3cca083d8994c43a075af80f60011ab79496b6ce78292c0be03a07b0008d51d23d3d27b52da62060fb84ca504a45bc2f99031a3cc3fa82,
0x48a91c6ead25be0307b8e05384e807067580cb40305f0001b430a450da0011aa3a4588a9228334849247985f3870f94640d0be0011ba4c40c3cc0036e6de2b40023547f0da0b83156e9d8dabc26e017c0023d6f2518a022a07cd91b2bc2360dedef9b7572ade2585f29a7b47509772c2b4c80bc408a8913a4837ebaa21a5f05c0394b83e0008d539a743cca097c029178001bc9bb502a185e2f75d486621a5f05c0394ba0446ec98e79c92ca539b5245,
0x49482079b8506684c0023547417c70a2a4128dd24202488929040f370a0cc2f80037e70d463184446d15ba090008d51d23d4f123e2b45237e70ca6a7f518c617dbca448888da33d4d6ba15b9e60520a06da754a093906c8276a9f12da5f8f41ddcf00f35a5f14f0b7436119022c068b0382a03f6aa384002354748f42fa7891f15a291bf3869fd463185f6891111b44d6ba15b8290508a52806d5e8250738e967a96d3140d278798722495423841988a,
0x386174612375ee165620f340c0cd1e2454588f0001873282b5b8a630008d51d25815adc4c71c346e97019a421e69700024548e8b12623b4b8000c0a1a3869600019031ae685698130edc1b2365360dedafb600be84d0d452386a3119a7849691d262884e2f2a40b3d3cc17c0023a41a8209a24c0008d51d0332129256cc174960011aa3a4589152303344e9092493482e81938a330008d51d45645891419a421e68680023547450c992708a480a2b244,
0x712d7db01c66ce431b090a2165f93780046a8f526981387148dfa7f502535e518b8006ed46318430f55742ea5dac38cc027052d91b2b896f66d12835f6c0d9db090a7f72293b103062e952fac05420b9338006f2db9b2365712d7db01c66ce431b0b622150e8bf1b038a42dbd18e3866fd3fa81376e2d463188be861e2aea49a0020105f376a0531a3c46e70cc098e15adc42f80046a8e91ba48404911252081e693419a370008d51d25c4b02b5b898e,
0x50891523a2c4f1001261bb5109c5463ca520040cc183902799420006c8d95afb6091e0400800046a8e91e833509001e098b4963bd1b2504389652a1ec5080011a9bb51892d87198052d91b2b896f66c12835f6c0d9df73614bed88851018b4a10002334969e12580046a8e91eb796dc6e5b2365712d7db01c66ce431b0b622150e8bf1b038a42dbd18e3869fd40c84716a322f8284d6ae1870dd82e9152483338a001bca374ce50e2918131cdb9b2365,
0x795205481e64de000df9d063090c00235474db8873646cae24ca35f6c0d9c863616c442a1d1c746e3cc19a454591391d90e000de42fa6f30e65121b6e6c8d95c4b5f6c0719b390c6c24288597e0be0011aa3a4dea107983348a8b22723b4de001210f31e60011e9c53029622927f502a10dfa914588a922a9a800f04c58ef4a08712ca384a87b14200046a6ed46318430f557699861c6d01483157c9413b0085340013c010800660dda8c630f5548800,
0x560cc0918a900017d1a4024c69bdb70ad38edc51b98e6e4dccdda8147817c001817229bd0d2374de000e1c52394a312199042692d19a474f093144271795205481e64de0008718130e8d11ba13387148a6bca317000e52434680011aa3a47a8692c4524fe9bc19a84800f053c18b4683bd1c2544b27b11a00046a72946243496601873646cae25bd9b0052d7db03674a0d85f736221497c80c5a50800122a474589e0084007cc7294618348693144271,
0x21a42cbf10b0008f527923904915162684bc7b5378002031691a00046a8e819a4240ca940a2504a4fd5f42b066c7f0918006f3211b52f73826f4df160232002012636e26c0c73726e66ed3f28150c70c2e8c049e2a4d1910184bdcdf26d3cc6a220c212947f0f1b2d152001cd93d350808f30714828fe17a1f2200011aa3a3de4411fa6d86c64d121be444bdd798c229a4f5011f82329052224a3644f1d282c410819693380d4cd1598a90660c00f953,
0x4499c0023d498a20f6a903cc1c640c7f49a0011aa3a47a0cd24c1881b05dea8e94d66fc14a505f0fb838a5b8ff084c59c50008d51d3646ca041c4b7b360d7db0367458d8522b622140cd1a2494befb9280294d6c3a0b99400050d3397e000db856b646cad7db00a9712d9c863616c442a1d1b046897c8599431c436291c749a714a18a9000e3c8590b0008f4c724f2469be412455667b4f2aaa50ce0c86a008bcaa0868004749e5970a6038cd086800,
0x306eb51224f3280cd2124940d05d52a6b0280a5281940008e91ea4548e1851619449a836412084c896d2f9e33d2cdd3301c044ce18d1033d81f0782ae4da54dd3a1f3280011d3e4316529341183c66219bbd6044c68ca00046a8e91e9c38a49fd409bb5185f921943328f98c1a2438a91523861458934c59ed23052a331883c6f599bb1a0445f8002352fc651f318344871522a470c28b133a4d37ec61ea97e0008e91e98b33c7b4a54663c6f599bb1a,
0xda1a02ebd5508a71b9a7175a91d27a4c328000c01867d4a44001940ba30942373306eb527a7148a91d162914992083425b538ac51f9e82a70c4ca00046a891eab195620002c865582a70002865ee0782cac1534000c5be4130460f8a684a06211fa1c7ad0349e2417b08514880046a8e819a424e29c4001bb3debdd369be5080011d373306eb527a0654a0512825202697e414623168b0779f148ca0a1a26d44e8c89a2710008d51d27f5026edb9a8c,
0x3d8650003d529f060412496200011aa3a066bb57680021eeb4c4373704c140023a49e836412a54be05009a525da001b2365020e25bd9b06bed81b3b616c44291a25f90493d171ee47eb640023d3db104a6ac70008d51d1946c8d94083896f66c1afb606ce8b1b0a4548cd888503344e8d12125f7dc0c1282524e24d09d1003163bd4143445c8c927aa529e8105ca977b86500023a47a424c59ed882265bfa624e2001b8291329104f09f2316a051fa6d,
0x8d51d23d48a91d6ca2c0da375d7c6141a9310425b4be992119e3338c14ddb10448ac54e1030d0cdc1131a3d81f21b2ae74a40c0023f5187a034153862c4000419534c14002c7338b6527a5575a795b9a86376b640023a47a8364124c41097c9ebf23cb13c7f1e350cce00e3370baa7160a2a4ccc411fbdd3d8b640023a47a6516398b5b2dc148b0549e8364125f5da91d2620827afc8f2c4f1fc78d43338376070c1b370baa7160a2a4ccc411fbdd,
0x582b001b00653d0de058485ea0010e40d278905ec2144b400081b646ca041c4b7b360d7db03676c2d88852344bf20927b4058e9552d1e53bea19272523c2b64a1a45454865c8343784cd4203f82060011eab956e19413aea686000f31d6504bc5e2af10008f51fa807ba7b1a100046a8e9162450660c084900560d000041882e6d15bb2b0008d51d0337dcb640037052240d76bad6e66ed431e5656b649ea55488808818000da1557baec37c75936b2b,
0x58e528f19e94b698996af50660c16ca424929404c8981de919414346de661b2365020e25bd9b06bed81b3a276c24d1b110a4681014bbbf408bd927a19206000203f808000206c187aa6f9b9b6f020cad13a2a268dbc0023d6e060dd687c49ef1d0236f0008e922a47458e0c308dd1b8041d7c624a1151b829133cbd4dda865ef0654d1be03c53d6089202c909510e04044d17a80047adccc1bad7ac9691fa8c7bad64f31d6040f197c24e00ebd407805,
0x6de0012a9945ea0016393d316820ca0006e0a45b8b726e66ed3f28150c70c2e9e549e5f92291047e9b6409be5eebcc6107158e62a0a17e0008e8f31ef338628884418423091614a4b6bde3120437c07982c1929eb0449016484a8903202268440002354740cd76a4249262d032c754a3080a2f74a06f877c188685f800235206f0486291448f6d1c254306791ed286206001b2365712d7db0367218d85b110a874430002354748f4bf19420662cf6c41,
0x5fa1f1420004748f64120d4b697d882843c2534a1c4f1fc9d9e12b945436d3248f4081dd4f4090f9035420004fca05434190e2174f2b385cee60a684b5daa10002354746ed3f28150c174f2b980669242aa5527abd5012440aa0011d0c2508bdcdf26d83079a1a39e3166a02a9094a0fd5581003b697dfb05500108477a5b4a0b65cf00048a91d7a8c2458bddd7a613c6cc1b798b4d11044c45803cd05283c2058b017380613ee60004614981a12fa9a,
0x4da3910fba75be0011d18b4d07a44c4544b698996a50785154a7adf47ed08f33c65f09383a01356ef61f229b00cb000781e5d0b7c0023a444add14bd87c8909252df06480a1f2ae81ab7c0023d40c0e89a2a2404f90000940b2bd1ec00046a8e819a4240cedd76aa53160512807f1debf93f8c27a60011a9db52efd4182504b68743bc8f76e0011aa3a75e93d1621d48a9192825244e1fcef9375fc78c6102366eed80023d58e62d4224f4aa77cf2a4e,
0x46a8e91ea8406692606b2b82f06074a6b052be038b9e3161b63faf40b2a100023548a91d1606191f16e4124c4b68242c9e86330d8738295e8a10002354748f42a990508ed96f9ed3ca62d433420db209069e1448c692f9ec0f913d36c8149cce0749df026a9576aa80560b522af48fe3754e055000b7e209e13169f940a869041c42e8685cee619c04b5dab7c0023a29478d023d348a91c6ea2c0c323d6fc8241a9310425b4bf08c3b9e8620cf533409,
0xb21b57a0540008d51ea4548e8b030a888b67b4f2a4d890c69048594db0d8748295e89340023547ab1ca694331690d04a2a0b323d9ec486301c61b4813680a014ae849c941dab000a891d6fa5f6329d93c8f70191ea402a035a5f00715c0a800004007580cd00709f6320007f44f5809d8042df0008d51d3790660c56cabb4ec96e3d1b700e1dcd697c66d0381fa1b0a8d542a000508b1ca198b4868251548291e96d2f87781287cac20840491142000,
0x4041540023547417c5498130e40e0117e6c8d95bd9b06bed802a18d7226ecd1a7e502a18e185d3cae6019a420aa9557a93d4888082a000184bdcdf26d3cc1550324d268809222464108b0c5a644d07a4edbf34b61540023547ac152fc828c40c0c5a195607a580b0740898813bc749a0011ebaf4ae8b10ea464a089d38934432c05838270aa0011aa3a47a154e1c524fea04dd990518bed122840a893419a4981acae0bc181d29ac14af80e2e798e18b,
0x6e4dc1b23656f6f095ca2a1b69922ba040eea788180046a8946a1ea4d70d9322041a0a5ced90312262cf48804b69416c9030009146eab8206dc1b93733769f940a8622079481800360f0881a861527948180046a6ee241903d2200f325b4c4be22a87429e40c0028150ce605480046a635ba9bb6e8a054305d3ca17d23af544a309d7a616de34215b726e06c1cc05f0008d51d033484925c63af4c28102a8c212262d341e960a989f205f000bd49ea44,
0x11e8946a1ea0209921b2041a07594b9da2a65f8dda865ce790649364923144780046a8f4c19ec3cc5f8f48804c4f184129e4840e8bf00031699a410824b69258840d2fc0011aa3a58e154c59e59048354325f3c26ec47b4249c890ef813220905012ad4284f09895870c23c0040d82e87e0c3864d6560641100008d5d7a2558e955289e53bea19271e11a250d358ce19c0011d10358e154c59e59048354325b4be784ddc4f11e50db99904ec9387f1df,
0x86d205121b456e8a5801e150c7957ac2e48e92419b000008d51d14d28644068a49542938199df48e699c9a324b723c3bb000008d4f343e4fc7862414d3cad097ea2481a8bcef93c482699132840008d51d1bb4fca18f294d5ea4f5238334930b9c60c686c041739ef3cc75cd424d0008d5128d412299230a6b86c91c6825b4be7a604c172fcd91b2b7b360042244578327a0fa3383500b0edae713e5f800103306c40bf0003def00ce1e62060011a903,
0x58ec00901bb50c7957aa470669261726b86d05c8188f0008d4c199a8c29992da5f6208918e26d86cdbe170c881ac049a12024000124c091041dca9b6f0008f4f61e881a54d248826380011aa3d638798f627e3c2534f2b424488be0693c3349051319a0008d51d23f86c8911799a60290524a2606656123a086380006421f2b0c0400235474d91b2b7b360d7db024d600041c4b676c2d88852344bee4d05a472740cd102496000011aa3a320a111fa6d,
0x900011a8ce11edd481a251a90d82f8103ac600dd9ef4fca05432e73cc308f299c5d8984f4a5b4c482e312d904a62522a4240837582be40be0011aa3a31a17cdd9ef3129f940a0d123184f30684c891d2db380587a5739a813e76c2f80046a8e96398b41a40db23656f66c126b5f6c0634083896ced85b110a46897dc9a0b48e4e819a2049240c00235474dc0c01bb6e8a19d69e56e45357a93d48e0cd24c2e18d0d9739d62060011aa3a11e6250697e,
0x360041afb606cee31b0a41492d88852020668d0c4a474bee4c2400046a8946a0804c29ae1b2501a07a52da624171896c98985691523a041ba7a94bab80906c00843d31a6ec2400047a600c31bb4fca1a1ec193cc790c504860802090242494b101520211e9394f13400e0d9ac92a256c8c2400047ade41d3e453c1d417ac1580f20819c877c4a895b23240000c117f32a448818007108989e08f0008e91e9d63b4b9ca993604a1582424255a0e9012a2,
0x5803e1af00f03cbe42f80046a8e91e85f3087b4bf048334e6ca693d4fcef0dda6b86c7c8cb3646cad7db019540462506a0848e0cd24b8c8c308d2d8480008d520a4471905d0426102123ccac3e8565cc679950008d51ea251a820130a6b86c940681e94b698905c625b262615c0948e8120b995376f014343d3cc790d818a1084f0949574049295103a334001401f132c684081950008d5d7a5544a5f800235474121cd93d4fc6ecc6980712d91b2b7b,
0x3346ed3f28687a798f3c213c86c0c514a4b6989058d05b262523a0449aab4421574049295103a32a0011ea495420a95680046a8e8949f427854c420924929340019a306658f899a000d91b29b0020d7db019091e798f41f165e96cd0c653af1922e19a0008d51d39b29a4f53f1cd7786eccb26b86cd91b2b7b360d7db032f0bee3120a494040ccc4a474106540023547404247c3e3205ccf407f44896d992505f0f19a10a35b21d43a24e48f1e4a7a08,
0x474e6ca693d4fc734dd99631a041c62414928081998948e8217c80046a8e91ea251a82013599a4a06ed3f28150d0f4f31e7842790d818a29496d311864163416c98948a91c6e9ea408ae14baf9608021761f425654c7c3540404812124a5880a90129e2680d8953235d80011e9d63b4b9c160256a89081003a240a880308f67cbe40023d010bb015242074a89011571e8d50101205d80011ea4e53c01c1d35949423d7600046a8f4caa251a82021b250,
0x1eac00002355260411243e2e6be40023547a8946a4365f2610f6a8833479cdda7e3340011e9c38a4a05441bb3daa40f31903060417c80046a8e8ca9c38a49fd409bb518bb1122f91a89ae0ba224829258c0331ae6fd23934498808c49950008d51d2c729a50c8818b4866fd24b18066889eaa474d6e697db93052dc12fa50368b7d7c80046a8f58718d3003501401029a50d271e54466fd87ae86182c57600046a8f4c21ed32abe46a2ec86c65400235,
0x306f6ccd00047a121e0c02219000c59ed32ab1dcd94d4fcef21b1f23c06582400046a8f46a08086c9410e2544b27b0ca80046a8e91e84832a669861c38a4b1d3fa8129a50cc59bb4866fd462ec630890882227aa90524a6b320e697d8331260a01488d6e093950a50642d91b2b7b4126d0efadf3ccd7db022977497e461a61162289d2d21b21200023d3087b5cd94d27a9f8e6bbc3770d8cb1b065ec00082f931ac3000235474e3120a4944e0ccc4a47,
0x3d688434a7d0d20011aa3a71888d24a6b0661e922c344563540019a0be634c01d6712041b23656f66c1c738c600e7111b5f6c0d9ce6b2f6c279839362214a0177a34430e919a14f574fa1f0a5253e870ed4382e617c00235412d91b2b7b360d7db005f4729c0e6af9718c0111a4965e79839280320890eb1735de7790c24e29e3542f8004b30b9c626b8ac040e69903cccbc2f85f0008d51d2414928081998948e8212c80030665889a0900100886180,
0x7387352097344e354d30d500064c3498a34ee39ce1cd1aa5cc348004f1158e69731b291523a2b78669c0023a0d84217b94f37c36400235474d91b2b7b360d7db00694b2e313c45691e820e69e248891cb9b304040cc51a4259637c3014f5ee6f83480046a8e9bca394e0734b98d54f123d4b1e2456cc122a461460cd65a491b30b95c26b608f08db8758ec581839cf2f61a425b2735a2c0348000d29496c8126701a40023d00e2c19a36934e68810445,
0x11a3540023d73888d178ea6446f9dd2f33680b06498a2a62292fb380401a40023529a4f42f9e04fca05434873cc1c8711e43ad008348d56c8d94d835f6c069dc738c73888ce6a495e65cc6b1be29e17c002354749e22b48f39a788b9b3044828d4b25941a8213e24448e80819acb48469cd30601bebdca79be34e0011d04b158ee004820044ce1e604f34e0012fb345b294129383012a740480046adc0c53711aa9e08b173448365e1a471aa001c738c,
0x8d4905233a50329d960bc801ecd16900045636522adf0008e93c456672ec0e820d4fab489d34a4107892213644cb4800396416ae52fbc80409d9690006f240ddf1c84fa00150a5934e4e8f580047a75a439431d4c88df2185d4354002354748920693c492a8419a4716c759738c929e6f9ea8b60008e9848b60d29e22b0931aa629b2365360d7db048f672788e69a7274d307b8f50449d99c47516c0003c08b4b669c0023a1243d0a795344422935b38,
0x430bbd7b02c5b291c5180047a781431e416c355849935a41ca43aec4f1158e6a7d1466c0c52df27889920a4448c214990ea6446fa3b2f77900653b2b811a28c0023d5f68989e136456b7cf118a660dec51b0c6443aa3cad6146001149b457cc300023d4829112324a10a4c87532237c8a63b2f75d4bcc028190362259b430582011dc00c5f60011eb9c4463a979b2237cbb00023d2863a9911be452bdd752d24468c935af356e9f4029b4314b7c9e226,
0x2e80f01e0004e04c8642591aa001ce2235d88c974072430865dd005368628349864fa8a56fa7505a355e427674a9052ca262b01a4000b66681a86a8004740b016a444928991015805a0009e2268d49052333474a06407ac116c0011aa3a44844124aa10661a5238690008d51b23844828c0023547a17c7687d4fea0a1a24e3cc28e011de4ac9511205f0008f451990306758ef3dc712d91b2b7b360041afb606cee7111b611d4d88850a5644e292fb34,
0x32e8991395807800120a46494a880d81740c811e61970008e846a0d6707ad058c82740f00023547489239993452b7d15a4506608411a494ec321241d007888ddd2f300a6d03919e22af219b00432e050099744bec480fa0d416f300a0008baa652f9a77e465c0023a0260359a1740009e01e1b022af215bab91120f000379206720cb9ac33a4548a8006f31f8394878611d8029b466cb8c023b807840ce41973586748a83c000de4db9b327c72ce61ad,
0x4b20cd3aa454488acc99864300417422346c0011e9966c8d95bd9b0368d7db019d430041c4b67446d855bb622148a91a18911a9d9fdaf21d45349ec2e6009659a2757d08712919d0008d63d98d27b0b9122594ea674002323a11585900032d1edb23656f6861c4b676bed8179361214fec348004746f8ddaf75d4a190c0b20280f13c45611a7413aa0d3d6c04641932b04e914a2672c919608190780011ea234641a5dd2f34ea6d03898605a0f0c4897,
0x396730ff1ad4d8754ce800438759919be430bac708008050002f80007817e291c329a50d3fa817946fcc58e18050001e000376a318c2431c29ad872221c20011a8d1052939da8b233a640c68e1448c051b2593ccc8470800020f54c019d0008d4c818d73489180b702b0905b23656f66c11335f6c0384d30e100088d74218734ee9b81b41640022b38e0be0011e9840be8fd36c360f49fd410a31aa2c8ce9be46c4f43e8ea49c0f01e00046a8e864249,
0x674e81cd1c290d1c19031a6c0f311367a384002353767293f47e308798d80800ea6292832322ce212180046a0411c1bb3949f8c21e61001d5280e11c20011aa3d306600f622482e4589e2413108991c00033a7540819630070cdfa226306740019031ae69114176e053d24b646ca209afb604c523cf41d50008d4dda7e502798e19841001d5280e133ac8d1238833a001bc9be444bdcc9a7d608065148b8570ae5623c836e6cc0dc7e27c53a18487,
0x82e24924a430008f4ea810306658f3452504a41440ed470000e6bb03c08e00819031a79889a903840011e92139aec1441e0518a00e19e6308a087699d000485462933864840023d376f01431e68687914a2961da484002354748f4448e133a6ede028150c79a1a1c33c8610400751da94090a96786835c9b643600413e25f8fd0d4104873c49d99c1c2660f08032c01c2000e81cd29ec8e2e14a24297e188202420011aa8c50070cf31841001d57c19d,
0x8ac9ae1b09148a91c2f8e1498674e12383769f940a86760798e19e430820243a503ac90db23656f66c23cb5f6c123cf13304ac891114178e8c8d248d075209c49ac049c9f09a34c1ee3d4112766686dc043d42c0548659fa144c0cb90430780011eb8832623d20a4a10a4d0700e55ba98914b2304e0d81303553c9580018a486888c308f45290525085268b74702430008f4a7a437106199188f04e9052508526838072add4c40d81303553c90c0023a,
0x903b5121730900011aa3d0ea3a935ab729a5cc1889490e914eb22b6e26985100047ac883d0ed29a4f4b997b90e2aceb2c26e26b583b043f0c9c5a8b02c01200023544a3504026b570941d52d937c9152394f1ba1103ab23448e202200047ade4bb9bd090b9e4382c760cd1261fc6a8d283e9e203a938bc2c0088288559a02e410c220003acdc4d322b27889920a4a81a18d8200c7700196001d01cc94fe200798120002354748f5bc8480788946a278,
0x6c2465b536221442ce0b633225e4608c21802fc9317116a001b89a8160001bc9c7372719f02764f2cd4243717346ec2227e35079822000712d9db0b622151782023454097dccc5d4a0915c80480006ed3f28150d064f31c33c897c2239b09050c992700e521cfc1d6584288a7963156110001be754bcd5ea2245264c5100046a8f45104837cea9752b857a861d2a296e2ee924993448888b9af30fa1c8128c9542988a98783c4d282400046a8f4a7b22,
0x89c8ecce80046a8f5c4b676c2d88852344be5dcbc2258c29a11d9ed2f60011e9723da4f4bf1f82f0000d904866acd9e13e858494a45177000e39dcc4e2e40011aa3a16ae68eb3896ced85b110a2168d1289914be58d128cb1c250ca6a2324c9ad123011a2925508337ea91d553932e200230a5e2c6001c72233ca9ac68a4e61e7789300071a785c70e10009f940a865ce300a693d18c7e1249b204a32a2f2a8196001bc9bb4fca05431e6160e25b3b68,
0x47a7b5de14d24c0011aa3d0885c5c792644a351d799d4d65ee1f37238509cc89bb3da2013f2614a1084681fc4b698956b3566d1856cc0d78429d3430458001c17a4e088000f7b73384001c4b672f6d84b1b6221497d1a17b0008f4b91f229a50cf69913dedcdb93896ced85b110a46897cb1a2f24c498001712f70f9cd1bb4fc708b939b2e20011aa3d44a350403af4d6940ce9ed8429852da624167f16cc694d0cd59b30478429c03ac049c0bce1000,
0x2fc5ddc624906691d59b932f600230a682ee001bc9c7372719f027966b1782045d540915f0b9058494245171001008860f40008d5bd9b00889b61b1b41a83d0e39b94ec9e59aba5090dc5cd1bb37c9f940baa386af4c8a2973664ddd8440005c893171712d9cbda186c2d888510b4685dd289914be7e1f093227aab1192231a2872452d956eba12715858091d14a2a7d0194d53341e83d0003716e4944c8b736e86edbaa869027961713d5747e0b8800,
0x4748f5bc9aa87c778e39b938cf81cd2764f2cd4ddbc05030661a1c34be1e876a6b570ea8df14f156894401214a0800fe2d92d491cf1393698d78370ab000e6cb993d156b08fc27024288c5580014e5c9cdac778109cef00046a8f5128d4100ebccea6b4a07b5308d03f87a59ab2d4b6989e10a73c6b64bbac084e9140e82f376bdd2728103205c07a9e5d40e81b2c414e0011aa3d712d9db0b622148d12f9712f6894ce9773da6a8002354748f4b91ed,
0x6c4428859648b4944a9a5f41c7fe161633644d9129f87c30e0ac2ac5402e82a00046adc5b91914a2dcdba20e376dd45a9a84fca054307118011112b8c27a904fc202364698ffa014f50bc2a00033a984fe1e3660110002350a80f1b70ad6c8d95afb601e8decd804447e2ac908cb6e2dc8c8b7316a708b919d44a0f000235712d9ceb3616c442885a343229452f96344ae38659e13c0535a11e5196000e38b5734a31c4b67386d84c890a21648400235,
0x16a0011aa3a7689e8469ff8589ae184714f84f10689317a9c1212f711218c0d2b932605467a9e0340011d13d0b6ed13d0f78327fd23a5f4f91b90685b00016e2314f85816c001be5eebcc5ea222e664c2f05b4531d9512ca4e08082d800736b1d3f42737629c0036e15ad91b2b7b360d7db00543729e59a9ff3f654c2a0000a82ac5a8a72e4e6dd727e7346ec2a000712d9db0b622145922d0b50008d51ea5f2f6894ce9773da2ac002350a8e25b3b61,
0x48a91d981e20c653d3d1be16a8897ba4c32605d7d22957310d2f82e01ca5c2d8004747fe1827c126908318e034c18c003793686cdd316a0008e82db9c4469ad5b87a45462446921768799a220c2a67ecf13300b600065bba3a04840044629f0b0658004f123c2d9fb0b6001b9c271740011aa3a47a6ed3f28150d1f9981c30e4734f105b0fa0685a9324e03552ca0d4989ae0ba7c48e7fc19ada0b60005ac2c29e6fa3b2f33268885a80088d0be3b193,
0x474f551241829e4c520a0c44c6211d800413149e514d4700011d23d354830a9a7a414790f31d64beb9e43c1929ace07682c10cd452398680e3649e1de0006293b9e63540011aa3d7367b6109e744a2012dc5c4a06256ca4716a628c419e2305ec0023a418e1c5a8006c8d94d835f6c05a831b896ced85b110a2c854cffc2c3644d9f0c3853ea805c8630008d5b8b721746ed3f2813866102db9b87a8943180046a16d128d44f123e3f26b1227ec391cd,
0x1009e135a5012287122a474bc53d1121837c619752f75d68a413875032759262da760be86b84b2683dc42b38582a841721c0008e91ea0c31462102a4a44c4c49e21837c3a57525e0008d51d1833008e06a26b4ac8920ba2248253c98a264186211c00048653ca9a7a1987a0ed2974b680d051884ac0011d23830862db99c38a4eb4a19bf47690ca9b4d4f47a0379e63ac96d8320b274d3d2ca204700011aa3a418621be2054849286b20127890c00235,
0x832ce10e2757964f06c86048a8700018682a219798cc8129d53c2237389d40023a22c9a0b9bcf20c9d40023547424123a0783b07c832680008d51d2254f024522a4740e4f0301868170260fc1d20c870002354748e0dda7e502a18e19842f6870ef1aa44a8313c1534f4245051d648e97d73c19058ce0ef00046a8e90e268418978c422b40a915210334380011aa3a29e860df2e8476ba9758753ace706a9324e0b693c20806691d3400046a8f5128d4,
0x474740ac28049296419bb048a91c390191eebcd608895260011aa3a1902156d247066a000023d27901d00c054c4905220181cee4c42aea4e04f4e807d22a939400b676121c392f38ec22402ac111ab19e433466c27c020b600088ddd26b5e6014468b64ecf205b0008323f960a8000096d2f8e7832ba9eba495b43546442e1a27412700f028b04ac01880a9dc0023591c8292f86a278b7d121864ea0011d1aa41853ca9a7a37c82a1f1e63c4bdd2da5f,
0x5823d444b385f40b8072970c6001bc9342747404487574e69c8aab95d50154b9b7008f202f16d66cf513b80046a8e90618840a9092503344c916231be452bdd6201905a000a795337cbdd3a98a310799148b60281c5112f30280011aa3a47a9dd4a02d45691419ad9492b692942e0283a9750140006253c19e4622d80023d16c17874c055d4a50e829322a56111bba4409ad79a4911a1c816bd74ec535e407d6689380282d0004c9382804b2a5000235,
0x2aa2e0000cb4446f8c9af74ee8a40ca055889dc002357370f512a940008d53ba18020ba112a237389dc002350b6a4d111934ee9e112a237389dc002354d6bcd740d40e43563f2195260011aa3a47a8a501ab956e2251129444a3523f2da90e12c49b332680b94029754203813aea4ee0011aa3a0c6779b8b721746ed3f28150c70cc217b4380b4a79530286f93aa251a8bdcc518816c9acf3229406245112c648a91d6d22b03224d6827c4ee8207bbb0,
0x6c4429b19791822705f93b0340002da777690652f81a37cbdd4982148eaa93c47e1ee736181581880680039c446aa800131035231ce2234d6e756c3a5034000fdb3017abdc0d01d3129e15cace4540680044d3f678998277000ed046c194d697c0d48c446e700d00047a7ed9801d17ab807bb932644f58b2230fa0680d00046a8f5128d41000413c47e91e9ad2805b122734fd8b848a91d981e24ee9e9da1ff8583de389572783b43e8bd49cbde3c1be,
0x27a5cc198e21583a43e24e54216ca99fb0eecd59b3304b6988db80703a20cb6af25808653e0a815452cbe1cc1380011d20c3fe3917327953a24cba27c00e8657905b0006ed3f28150c70cc22941700684e05b1966f949aaa4449e23f48f32721c3904b3f68a63b3335949c24101a000de5c4b676d0d85b51196c4428e0b632f2590609c017e54d2993b3fe7d4d909c000068a9a7a3f67899801a0008e9bca0c3ff0b13c9b236e069c4b676d0d85b5119,
0x1d21f03d0d56020cd2727f54270c3b8783421a64794a42a864712ef0b616c0023a170aa93c48f4f8234fda0d0deccd381a18f6144a6c721700011aa6b73a23418ae61700013f2813866104e09c000e25b3b616c4428b21533ff0b0d91367bd0e14faa01722b000235474640c69e60e244d739a1138ed13d4194187fc7225f158aa935b9d11a0c57309c0008e93c47e4f823428a0d8e49c23d8ac0008d51d23d6f232d122224d6a4c3d0d56031ed2494d,
0x432ed09085b0008e91eb2f67a0715526b5d02350c921768d34f642c73a4f02680046a8e91e91309aa09978ed0f45349ea6b8a4c00d0a7891e12c7a8873f691d78332066144f424976905c2580046a8e91eb793cc1c42d94f2a69e8fda24444cd59b26b36e1e86ab012da9fd24aba3860ccfb9a18f64f0a68e90f8939508070eebc9312191069e13e04d150b005514b2f87302680046a8e91ea0c3ff0b0722794c4cb80e0b876832d1222227856135abb,
0x48ecd59b1b709a44c40250084be1993c60ea39c132a129e216161550840011d23d3cc16cffc2c1c89f13132e1261dc37a424926850281b10b1b45a137674fca3d87d4be555270745e8075600626c210c2310a084114b8042000de4d219f0c46f4a706200053d3d2220b6000c245267b1f4f314f4f48882680046a8f44e04b30862ce1c524fe50cdf84d3cc16e479fb68a1a4a7a7a4488888826b050a843b88b4b612c001ff1c91f0348005549ad7408d,
0x432485da1e63d8cbc0e34d858e749e01a0008d51ec8f67b120fd86968a16d3d1e34d68908832d0501dd5084d0008d51d23d226e6cf69264fccbca693d4d60718048f3f6cd59b3323d016cffc2c65c1147807f2781140023544a35247a6b3f6cd59b04d10012ca785b0e87997c04b0010b02584b00062c2684d0008d48988008a39210a620960017c33278c1d4738263d29395095568a01c634525e0684eb8450008d5bc84b44a3513c48f4d6244fda45,
0x6c8d94d835f6c1165981fb0960011aa2575e109b2365360d7db048f3f6cc02298487a108000c03c69842280046a8e9b817b6e2dc8c218b6e83006120d6ea9857ba661a06f95694f83090c2100046a5ca2b2250340011ab79034dece5b703bcdc5b90ba3767213f28150c70cc21032f68701694f2a6050e72751a84f8c526b36e799112c60280011d23d0c6dc1b2365360d7db016a0342b0c818d08412c2298431670e2927f50250cdf84d4469ad7408d,
0x46a9ac46bb44488bd80aba4b27dcac0630008d51d3af91e7ec258d44d6188c218b2c68352da5f666990f43ce3c616d989ff0960011aa3d3da44d309e91a096d96c613c70acd08620008f4259ed736985991e90960011aa3a30862cb1a0d4b697d99a644ccdbcf43ce3c6cc4259ff1c29e912110096001b8b72174134001bb4fca0543042736610c58c019cbd4a693d48e9646338c190b9c229634d675d2f84b6e0dc9ba37582e6a8351161b25cc21000,
0x2c68352da5f4c89985a1833150505a00046adbc541534227a13d05b4489ad808b40008d51d23d44a18cf6984316338f2a0d138a189a13a37688d05983300dcd35a5b4beeb468a4e026aa1b78a829e54dd39e843e9e85600047a90c7840d150000bf13d13818c003646cadecd835f6c02b02580046a8f42119031a135b83646cadecd835f6c05a825a250c67b4bf13d1381080023a30862c6720d1384d09d22341618d2d9e82a7134318004b28804e000,
0x8009912da5f87e342119e087d024c228150d05c601ef4d41080023531262cf50ab2f69913f0d07a30260b8540008d4269834ac891113f0262fb02100046a1500a01a08412db80ac75e2e06a26b17460cc025644905d11131482899f69880280011d1bb4fca04bd98431630906af74cc6f8a7a0c1c86285d00046a8e85c18030c6ed3f28150c5ecc218b2c61a06033829a4f4ca0874b291d738333ac909402051700005a2c77368253f1bb1700011d18b,
0x3ac035538ba81b07a0d0420008d51d2498120ce05a4740e2e8001867964f208a4705906d738b80008d51e8b8084894319ed30862cf2c0050c134f0042000150561e02f69f85c00087f029f4bfd168000c218b38700140c3f3c02b00004d4701500023d75e150210b458ee6cf69264129f89ea6b7a29660b8420008d46a0424d61080023a6ea600c3054800624c5a0f2f66793f20c3c10282a00087edc5b91e06e89f8c217b0a80011aa3a08415106c61,
0x746c749e0c885ce846080047a9ad5baf385d0400b4290fa699e68c10008d512b9c55414c2980046a8e9063e58030349e43356492419854000de4a79533c47ed981af17f065cf8544ec939e42b745462429b8c812aea0589b0a60011aa5f818829124082782fc0023a6f3064112766626dde413e28aadc8e9cf4545b4c49fe5068a0d2a175d0160d322f22c9742a000474dc05a042034150561e04fca18f31e4314830a9a0a3c496d2fc196702e0432e7,
0x18323cf41fb4b6cfd968670ea0011aa3a44aaa9ce26b37e0a5743214328344e3a22744f1059f74b6b54f41ff2a63040023547a304c81133cca083d0ed4d6311282f878c1d43a24e29e7fd3c8c844ae703a8004749e0eac8f4f8ec4f41fb12604d2db327def20aaad33ee320002351001fcb98c40008e9bc9e04fca05431e6386150a795317e788fdc19044cc196a766626bde41b727c5148e96d3fca0c29a786741e204c0d4ba8288b33810c30444221,
0x2b01d4002290b0ec607af78064f1228601a8001f2a058029289e2011a20011d3794f123cfda033c4cc19d32d35e1e14b8c13fe8153e2421263040023d29e3052fc0c41482d14bb090e321380fc572f213b27911a00d5c2a75480601529e1820011a88012294233a4571032000235474de601c1904502523a76662214db93e28a474b69fe5063046a26b442689391d91820011e93227a47c3ec252b2f40fba015923040007530862c561c38a46413f9e6,
0x44650c880002a69809b1ff0a87dd3c9e68989fa458e20008e91e9ed11a640c69e63e29f9410c40f49417c3c64d69383a14f4187fd3c89b9164da200c10008e91e9fb3d0cb59925b4c4f216c88258691d212491360e902b8c2af02d548850266254c89969278ced9a11360011a9e04fce6e10a2591e7ecf132d11a0011a81a0ea64cc68ac3c09f940a863cc70c60a255549ac6894f2a67ecf13301a8adde427611ae960c8313129060624544e8c500a2b,
0x4466d55b9100008d4710543f67885fb2d8330853b1b933a5c9128c1000644581c341c9443a800474109b2365218d7db043f87c1d460984316440c998d158780f78ce4fca19069e63ca3443195356c58d34c074bf0889e0420008d4711fb2202fc8c990158780f7a860d618d34a242790cc8800046a894318630008d51d1e63d09f94125b4c4cb4f086769e529f922520c271beb212320011a9ff0a89e4f31e84fc96d3132d66478433882790d3d5da25,
0x2944ec001903c09f940a8618030620c2129478d969fb2a6388689932320011e2371820011d36e15ad91b884d31cdc8f03744fca05431e6386301bc24f838839bbab41c41505f9fb3c408809b3156a8002100046a0502136e15ad908637109b0fe1f3723c09f940a863cc1d460b75326dd06894f2a6350fd9e2406cc196c21220674dc9b14ecd2a0c8784bf0314ba0a232201284675b28ad228140008f4a69430fa6d54f2bd0304640023544a5c8d8943,
0x3c47eca78bf660088d7bc86624f8a291d2da7f94184708e0002aa550b00011ab79184bdc0f1bd572da98a8586d286c5540608e941fb2c054efd53882b3b6ac0238006dcdc0c084d3c02b13f281182798f799c23200021181232dc14884d3c09f9409e6386150c50c12a682a10a5b084001b2119386f2a2927f502534a51e01de640c6a501c47ecf432d4b64ec33ad94f0915161190008f48c9e64fca08f00ed31a388fd9e865a4ed1ba1a232002209e3,
0x3d0cc8238002a71348c8003c09dca99fb3c4cc02380087f0f8211196c8d94238ad6e2134f027e5027983a842000604c595508e8dd0d0470011485619031a798711e84b698a4129015494190ad9458914aa80046ae0c3fa45278b6603aa6154000239e64fc780f098d1c47ecf425b4c4cb4b1c823c6d0190a51294e0cefa454a4b64238006f2640f01ef502a18d405d0d03013b1b70b03097b847326344a79531a8b040f25f2eed0023800474de471054,
0xb04dd1622748c11400235376784c818d0a216d3d22481a4f15d1f70a20011ac2c2788903f8d67689412486874adfa3eae98249152380800e145160f7580aad279431fd2092f8510008dd0d1a20008f4f6c41276529969e92f200140a86182cc06013b2e0000a99368585540036e6e0a44c0b7109a6ed40a86386301278c10aa3097b9be29e90c168550008e823b6e6e0604269e04fca04f31c3314305064142a70850525b232000d80473207988c9fb,
0x15adc42698e49e6ed0727e502a18d18c01821d4b84413f85287b8000e2298a785b176bcc608003fe39061b2e14c000aa9fb66acd8228ad372299b884d31c93cdda0e502305981a33c61449b9ff3f0b0c2280046a604229c34fea04dd99031a146161ff278e751207f1aced128242492df9d2a475d30480400753eb012702f78cf152f8e401ccb97506437eb209a1791ee62c2280046a16d3d22481a4f15d1f70a2000d117931614540a86660300f1845,
0x1e667419a2c48a2a40023a47a3dcc08a93206343e24e18462cb81530b69e95b9a54af20906a5b0eeabd50a1143e565012084882a4001df49ebb6412474b697d0424c0eefc86d0db53c6940023a47a7fc7832e8f81bcb81e1038694a69df49eaa2410134be5c000340458ce12290434a0011d28150c300110584bed00b800047a5e4f6c413f6528a99e91e0988610003769f940a860ba30054858184bdcdf14f196299da0683165c210b9e3f6d4054800,
0x5f01c63f9bf454bd1a286d3c6368a6b2d1b61dd4f0da000604c70ad6e26380023d3871493fa81376134c68ad0f85c07694d2943bd281a50b63dd62ab74f08a8b80004748f4ff8f04c4cb80e1a54f08b122b7e5b2ce0d28004741b437ad737f144d280046a8e91e98b1ee832161ff1e0cba3e06f590b5c198d645491498ab7458742169582e00011aa3d29e54c2d8e93f69ad62ab70526fd152f468a1b46d14d1b6a783ba5b65a19c7b80046a8e854a37,
0x9653ca985b4f48611d9c537e915239436048b12618b1da52a332110a46782580046a8e9062433108911d9c540a6fd22a4a28637500ac42628a42580021812c2280046a8e91ea630844642ab646f66c0b5045152638e1c524fea04dd84d320634569700f83092718b1b50b0ff8f04f2cba3e01c0de36d1624506641124abb76905c2100047a534a19bf454ae55fb961fc8149d33444e01d232dc2a206c74af41b60011aa3d29e54c2d8e93f69ad5b829,
0x50c36c000522a62a53d0554fc798d518382882a10a5b1b40011aa2481a4f120bed4026205480046a70e2927f50212c291530aa9e91240d278905f6a0131012c001e03b460cf425b4c4828c420380ea5e058550008d51d20c4866211240d278905008520008f4259e03d860c2580046a8e91e8b437660db987c75a9382585241890cc40b64488ed029bf48492864a018fe4c51104b0008d51e94f0b69e874a6b4760a4dfaf82861c519c7f4f01480023d,
0x46a8e91e83c02810822b6e6e0a44c09870966886d0db1683f83e05d41890cc42244bc815b9a42494eb419a0149e91498a0f4048a4ac2c41ba0500023d29e54c2da7a4766f9b9bad49e174f08683167b4a52113d26792da0a0ba0011d4825da8352da470ee931042a174e87c340004fca05430710ba30082441316bb43429c48e9302e8002948448218b33d0850525b2080023f8685384100023a306628dda0c50c53d3d0bb4763f80023d3d860cf01e4,
0x46a8f43e24e0ba108a785b4f42c51223b37cdcdd68c034412c210004746fca01506047350320d49462ccf202882fb4ac2334f030000235474831218424488ed2f1bf6e6500a83ad39a678b0a0d4442c581042000134dda7e502a183885d4860b42e80029e16c5daf30ba0002114f2a69e91d9be6e6eb527868317104a32113d26792da0a0960011aa3a47a831218b91e06211225e4c4815b9a42494eb419a0149e91507a0233c56106a2c55108c21000,
0x30261c210db0a42a4a79530022fe098184fc798d51837010520d0ba3c496e0f001000155e884d030000009e64fc154dd84d0020011d1833146ecf11be8288293f28150cbdd2da5f843064d143c6707284316f5cebcc068cc1100047c86d0d65340080046a8e91eae2454ae5608180329152303312089d21299278265032076a29cd66828068a794e8950024dd980ea008ba800800168108290a94f41080023a08460cc50fe376831431534f49d421000,
0x50cf542ea753141740023a47a134c1b7347686074bad162374c58fe37e945069542de8446e8004745418420d1fc0011a97b58ebe0400dd0008e91ea0c3146203e05d1e08152725e4762e531242494804988e912adcdd68b11805ee209ed6febe06d00047462c499505506fc6000046a06a1e1bf44ae70588003088244a8004f490c2580046a1485494f2a69e80c27e3cc6a8c1c14414788bda5b4bf0f20c8ba44ae7111b3810cbccdf41383507821000,
0x1ce629f885d00096d313c780e9149e0601b40011ac3c5548945b00046a8f5bc9842f70f112b9c464aa935ab75e6ba03921828c5353a87d16c454d39b3740a5c0205d0008d51e8db1686ed3f28150c1782137105adc8a79536e82ed01a753085ec5b43c44aaa97987228c534d387d53c108002354741092f205456909228330840011e94f2a62ed0c2035d4ba0138e953c6281320a4b6108002350021086d8b40968906d14f2a61744a8dd002000dd9be,
0x156718e397a2740011d0b62085e4f198b2a824c8c800308a50820004d6b61d28e7000f95ff9e60ba000a9a7a3cc11d2ec0f762e0201c1948ece01641b5ce1080023a6dcdc000a91300619ba8427a29f8d520c79653ca9a7a41436d2f93c832ce05c1be1b2bdd228600020011aa3a08417502a424940cd00a452788ac2100029e54d14a030bb028f027e3cc629053cb4be4f2113eb0ba0011e9bb37c9f9432f70badd1d6b72430ba97402716c5ecc58da,
0x2dee31068f951014c0008d0350f029853000de45684d7a29f8b81534f47ecf11e608ecb598416762975c041a35f0645d27636e6189114628112c910002de2c21042530c000e120e2449b8a344b3000011ab793fe1753cb7b858f08239b7278ed06b39d8329252f94315658d12a234404c8b80006f2718e397a2860011aa3a6f264cc6b757a29f8212053fe90925279066804dba4526c4f0301fb5ee174df37b36011d983b483239c8c8ad6e2dc9ba191,
0x104784a047d44614c0027e50c1a4f2b8c104000a04834461740023d2267b4bc957718d6dad0204bed796c88548e14c0023a47a981ffbb13f613d061ff0ba1513cbb33d096d3132d6642a8413c84a0f195da4e16c04c831133da26c278004748f4a7c130a6640f31e84b6cb5050aa4a0be1e307449c9ac099062265bc418f1492e31d2c3c6ba4ee449a734213e3684f0008e8c218b0cf224aa10620c0011d3d1766a1a0ca5d700ce05d05330862c8b06b,
0x17a4f0fba015783c40023a87e780f13b366020c5b08d30862cf796f35024c2baa41e20011aa6b56ef213b41906297d22a0a456ac84180046a8e91240d278925f69f706614ca79534447ed5d1b4565026198327ea1dd272504b69899681320c44c4196f104000ffc2c4f30c95944c0a60011aa3a27448827b7b36011caa96a4f4ed0fda0c8584f06b39d4922d9d28537a29f943330208794f18bd718518aa2615ee4723604f0008d4c807f4a014cc218b,
0xe4518a011f7745bcd33af33a7a85388200087cfbaba0a60011aa3a09e20856b7109adc89122481a4f124c8e3ee0cc2994f2a6888fdaba3690fc5fbb386613c00379326dd5ba1911e2814a79534527ec8343f3c07893f32d66108488240848675001c64f30a0db9220006c0da1be376cc17b8bd2787dd00abc20c0011aa3a48492819a0148a4f1158f10008d51d08232663478a0548492819a0148a4f11588200053ca9a293f63c4d81b437c6ed982f7,
0x28c5009d1e32084640001a8784850c93a0008d4c218b194069e21ca44a6a1ce219232000f19e528c5509b8ca18c9246500047464cc6a293766f95ba7e50ccc17b8b6208464f19e52f29256d1462a84dcc5ba51f22159c24703e2080037915adc426b723766f93f28610464dbaa290bcdd15bab9322488a99fb406cd4db94315710c17aea53cea4178003fe8155f922000305112b75e68a4411ff192aec410006f254cfdb3536e50c4125116083841000,
0x4750f112a2f7385617313a44024d752a12a82c4d39842320011aa3d6f254cfdb3536e209122224d6adc299193203a43e1910e26980d43c44a8bdce3df39e8a89f18939869441000474684c218b34a785433305e6794f181502c5509ba9e1261dd24b3f44069800235474518a011f2de24d06a4950a8811295834a0011e8c22267b4d09863420011aa825f00a4c880046b084f3b9b4b689641c6430c0013f1042e0000dd9be4fca19982f35d03048c872,
0x576e751283174ae7122aa13a08a9fa8775cc5a0499a75986100d8b15e80c400235474684c218b0d21bd129502a8e4935abb74aa843b88b2cc97e0c81379ce122533329ae18fd1df7be3009391e6164640023a4fccbc0e0820008e91e8cb05e209061ff8584e8c9a224d6aec649a53204647499105e000ddc2f34a001149222740011aa3a47a634c82244443a43e0f057693997033232684c218b0d21bd12a2f2a0561dd09c43277cbf2ea37e46400235,
0x662bdc5e8e70008d51d19331a39d029bb16c9093f286832410198c314c97cf29a648ecb8d28255ce328002354740c4c998d40a6ecdf2424fca1a0c8331862992fa4765c09573af316c410f29a634a0c4000313766f93f28150d0657b8c14be0852391916c410f29a6316695c985d5ce5f8e68ca6607ee358310008d4bcb9b3f6896479a600062dc985d2fc734eb9a834a0015daf3192464002354748f4c80e90f83c12726265c2088c81a16d0f135ab7,
0x49e838d1bdf2de3042d92441a2c15d9b20620ccceb850620011aa3a6f27fc532793646dca1a4f41c7e05803133a92079a2c066914278002f2795de8310008e9bc84f87d0fdbd9b02d40bd3d3b44187fe1627936e684188ad286dc4269bb50d064530ab3509450702f0008d4188ca262359cea4916c410738310008f53f0827a2cb8c80f03420011e8e73206847818b8f839c0023544ae4882000376a1a0c97018697cf29a671862e47c5c2c67ece6c6c,
0x76890924ba509eb2139a0609e000bc98b09e9f8411e1662518f184f0006ed980bd5ee6f865bb483297c0eab90b2500a81612383280014f4f4144c998d452418348004747fe1613c09e6407206965c1bca815445478d5cb301f80719984f0008e8dda86660794f18bd28c5517b91c1f2836363334aaebda004f0008d5bc8ad6e2134dda7e50c0c4aa9fb66a6dca1a4f41c68c289ff8586c89e1f81ac55c799e50620011aa3a6f213ca99fb66a6dca196d,
0x23c3e8b71ab1c638c00379394f7ce49f36d49b11f36939e8b4a01a888239c001462a85a08e0cb000161a00c2000de4e53df2c273c3a00046a8e91eb7931a6403e0f049ccb84106918462e3e06f2a0551152b75723f032b954beba81101379c1d1d4a866664c5c21fb1ad12cb32993740fccf8690008d51d23d3450f0658331ac4c4348e90de540aa22a37eae5753950d2001212c80c832c00245458e51730690008d4aa9fb0d27fe1613c194635120d6,
0x1322980006d1c697c35c1929a4f59c0f544e910738009049b9150fc57238c0023a6f2518aa1cc1ca4f8c59cf41a9b865000474de4f28e391e7ec651796604c4c59e3176518aa1374c2bdc8e0f97be6a1999c939875c2b81f6d44f8a2aeb48eda4570495402ec0023d1c67ec6533026278c5d9375ee89d2324a02e0e9510e30008d51d16619678d989fa1ce1611645348a97c19ad920090924abb4a062d02a713ce64ca844b82e8a9da2b9042bdcdf3a6,
0x3521783d80047a634c805b1d29ad5b9914541c4a01e150ccc1799e502a78c0b13754489c3d8003450f02e18d0b6add62a2a0b8001bc9bb37c729433305eef7cb78bd392da9b485c28c7309f1cf4dcb150905b50668d1685c0008f42e0be1ce62c5da2727a4c8ac0ea0f614c2d85c000905252a240c17937193454cac5d80046a8e9bca0c3ff0b13c9b70d26ed3f28150c30c5332e17668a1e1ca8d8f7d7b8ca1ce62d7282148a8b173060326359212c8,
0x8e5a81884f14c53ca9a7a3f6cd4db96d0b85e4c587b03e634c805b0f83a535ab73221c40a9e3660e10a028523e834b78150005199f9e10eea19982f302a0594f0150008e9bc9bb37c9f9433305ee794f186d29a4dcaa33f4c28347c9cd524ccdefa0a03e73097a4727c514e78bb32668d148490ae75d5caa05d60380f80046a16c60a6b3560a4733241760011d07b3766f9433305ee794f186d29a4dcaa05844e3e4e6a46494ccdef81725882897aa2,
0x8e9bc8ad6e2135b91e04fca18f30312a67ecf133035e11c5fc190449d9989b73005bd0009e4dc51a2584900064dd40470003442a193062001bc81f8786753da4015a7190020e6e21353c9a33c06dc714283f67899801f00007c56b7109a780f7a7e346798710b03f65e40f80091e7ecbc98b02c7a0c81e03de9f8d401f1a2150c981f0008e8b7a0d0aea15539d71f2b9c12a495490345fa5d7010659c01f00096d96b3f0ce0580023a47ade5bd9b0,
0x3d09f92db2d3c219ca30490008f4249a204c634c80e23cc7a0fda7e4b6989969bc154518a02505f019d6c98b48a3a91614d04c0011eb793c09f8f303129e54cfd9e2660cb4d784f3261086a04772280c788832de8183226e6626fd0caea5d609c1300353ca9c1d026000de45fc194ec6dde413e28a474279540a85e8e78ca58a9951104f000e0a032064dc8a9192b75729744405400013c8fa114dc13c0023a2de5e88f14058a9b91120d82662c7284f,
0x475085cda6245826522a4206607c000ad09a780f7a7e3cc2c0bc9e7736518a022c148281152be02a00000b646ca115afb6005e98cc701587f0f80f826092640189ef2a6108fd8ad2f22c0008003cc9f8f01e131a518711e33f67a1968490008d51d37929e54cfd979316124c81e03c47bd3f3302de6a0d786f0aecc55384f326109524070660ac9e2454a0e20210006f22fe0ca7636e4f8a291d2da5e8ff28345a8c1b49a4324db622b6b6d813c001e6,
0x4d6c790229e52e10413ab93680118384900062cd40422a05510c9db08a75ca6a2c43a915fb1004be108002eb5ec6fd0e85808a0011d05708476d5021527a8b084a45084001bc94626e75d13a1548ca81160588d8bdd758194320bcdbbdf398724a2b6a07eda4210004ecae1d602f0008e9bc94f2a65bcdf1e25eecc00f98b3501b42b9730b04f4a6a2742a75d20a46494a8175b8c0c0864131b74eceadd6026000de4bd16d3984b0a29a407e09800235,
0x45896d22ad94a01fd7f0214ec0f81380046a8e91e9e03de9f940a863cc79413370315051b8b722f3084f3b9b6f007dba25b4c4518a022c44b070b7b77454914840925b20c09e2424929410f83a18b0d014a6b63c8114f29708209d5c804628ba8df026000d91b2b7b360098213303c478c658260008d51d23d085084f3b9b4b6988a31404588951524548c0cd6c83044e90924a502ae0e82499308e898edc3452e0a5023290840011aa3d18b0361a029,
0x134c69906e0a10d80260000541304d31a641b81e66c8decd827e504cbc4135f6c0784a31403c68a99b84107a7c41381500062c1e83e66a535e13965720f40023a1f053cda2b75722202080046ab1c13a2504e0011aa3a47ade4c583e29a795cb3425faae51240d368f08d9b1a4929d8b0162066e5ce0a4757067c140296c29419090a16f20989a5f0090dc1e9c46f42bcee03d0008d51d22c48a0cc802494b697e069e87bad581003e0008d5639e9,
0x1f80d4002354740cc48a4927a3182480048ae40300194a023d208357849d95c3a506a001bcab95808a5918354c40954c80a4f26dc3a16006a0012fb38832108000c94922146295707c0011a94650a536419db12297d23c1986e5599c00b5ce02c001e784320d2d83d0002b5b884d3c07bd3f1e63505e4f394650a7f01380046a05531a2558e0985684d3c07bd3f0b03cc0980023a312098f01ef4fca18f31e5350535c60633ae926360935d65410c826,
0x560011d2424922660696f1f0d79ae8200a80011d23d09a634c83703cc6c13f32f10478624146280d19639ed3e27a4f1bc24b69899bc8309e250c8af84d63c8ea96f7ba3e1af35d04013c002b7082755af3dd6ba080278004c66240584d320dc0f31b04fc786241469067a52d8350008e8f01ef4fca05431e63ca0f4d419c6c8dec059d75ce21c211638d8bdc24a4548ee4d4b03507d034b7a4912602c001930c04f11324118c4dced88b52f1b41a950,
0x4a05bd6c8f848a6280f1b0784d180580046a8f41598b3386c02caf70da5cc9e85c52ccb1123296540a0158003288092205c0006fa361618c21942ca5f573109e10590008d51d1793ceb1c1ec2128ca152da62056628cc0571f0150a783337c9157b861056001aa35304015c00061130f617bab937e07a3101e0008d4d834668ed05e102b0a811e159db06091c1609f5ce0ac002354748f4198250540ad22a475ce9392806113e01c032f75806f807313,
0x6501b0002356f24f4b9b2744e8906ca4148891a1a084032180149365829407d8080de6ccdb93e2c072c3a00046ade5b3035396721b517f6d24509414b59e774378004ecb04158fc28c19c0013204e89d250650008d51d2425880cc0ca450c80011ab793666bca093e08c7046918c09e000d619933645c1a8006f2d91bdbdf36e730e793e056000a826e40c09c002354740981383509e780f7a7e502a18f31e505602cc59e758f0844014050a15cf525b,
0x56eba0ac22748ca88b285e6120a127005668f201a9cb390738bf93e2823482f00046b0361a0294a0b6522a475a206442008014b049b40b5323ec073130140011ab260d8b44042506500a5124340a00011aa3a47ade6412744e6c9a1f06c48a91c0c81b5823f0a31542d01404c8fb65c53c4924981a2121a13c0500a41206049c940038080de6dc35ab75840094e8136686bc0193e28abace78fa2f4d48e422142e6300d8000e8f2035b340d6000362d9,
0x6f206c10ba548e90524a271244f4a79532de3a83308a1f6819752a15729d19302887c0321a2984480109e33044cf201a9cb390738bf93e2823480d8000a12091c86c48a065608fc28c178c701b036001550725e6178002354748f42805e40caa84e1542debcc9ea0412425c3ea4953c314ac40b4490f91f85000079838a3f902bcc358004746280d85e4e6818b7adb12406c002354748f5bc85040c550b7a041f024924ac80150f83523f4db2051221f,
0x46af54264345820a40ca5048ab640c80010c1297381b0008d51d37101897c210201f02193b14f2a65bd73af31982650300d11088a04b265830d00c8290489192829d44e020012d40180011aa3a47ade40da765c8085cbba587c91d5ea4149289c4913d29e54cb78ea0cc229032ea542c981400c868a6112004278ca1982260e86ccd793e282704690b7318030002356f20d4e59c839c5fc9f1411a41d00023a4d641139a062deb6c490500008d51d23d,
0x6fc589a20940011aa3a47a6ed3f2860186f8a7a6d1b6798c50f8124109212490a0e9606a768680a014a4e4a0b6522a4710902c9e1361be1981237109481a4115470a8123629e30225dc60240008f51cb268d801c041815a21bd5508583eadd6a0ea79000983b306680121b84a0008e82b3e20480017b8640d66282800c0361080ca3f4daf540600047a36ceb2e75d6084a79537aa0644543474a0a1508190008e8490564923160593653213810800,
0xe80011a8410328b141245052b65280410008d47a3c114636d1225409c0011a86f3ac1046d8194fca08c89e005260c330743166124104e6421040023d1d444ca69a23026f03a0003cc60cdda815ce084a79be5ee0640c8004748f5b23656f66c020b896bed81b3b2f6c2d8885234668fa1272520510d195b99492f64491530820011fa6d098888df04a56e6044a9b40de0011eb7032cdcdd684e29a3a8c5b06904198001bc1c26882700047e9b5ea84c,
0x448860df37375a944df9406111dc749730cc0011aa7e5046ec1499658e7859086f0008c48c23f354758f91ee60c1980023587809d150410de628c41d63cc9f9411e00ee1ee412390f86441486639a461908410009ad399040f8000c599e2301ec002354748b112a45066b65280290e89cc3b80046a8e8138654848b019a4504e0011aa3a4541bceb0db0829ac821a23029cc3a033124914a7953458740451da2de1414bbe34944f5138410009096da06,
0x4a11b0df9e65b2dcca8161902915d6a186043806ba421160003307f31658e41c8239a1bc3300058ee6cc0a7e12a6ec3f80047a1983fc823167b56393d302270330000de1f43fa7e37660c439d63e27c8f73060fe0011fa6d46421c0039b316610879114a260cdf9e60981fc001403e48fd36c814308bd173020fa0011aa3d0dee6cce1843cc8fd3684c448860df37375a944df9406111dc749730de0011aa3d3146203dc820cc1bdcd9e63546113684c,
0x3db1049b9e94b69888008b13267a1b31e2de36c1088b0008d542baf52a89038c413ce6593f3da0e20011aa3d308670f0a7e3cc1c435a6d902b9cdfa183ae541813081ae3a524c0d0e20003ea8575e7343e80046a8943e98110e758f91ee3de60cf31f160c1f40023547422d1622548a60419ad9484925282524e20a4a81542dea0a1a40d8302e5eac5d37e76d2788b0008d54aa8575e89045c413ce6593f3da1160011a98b3086714906d3c20a57ba7e,
0x13c0011d18b308671069502a85bd05a5b4be22c4c9e61c8131331bf1160011ea7e3762611fa6d86c130c89bf1d299a06b6f1320011d0db3d04d81040d482925130923102600028c6850c4100200008d51d22530e8b12283349222c6d9e63d1035e028c6850c41008b0009b4261be37edcd76bad1160011aa3a0fa1c5129873028b122a4606689d2108b316670849501307993684c37c6fdb9a4f75a1f40027e376785b9bad49ec18df9d60982600023d,
0x3ac36cf91f128c628c19e93e87812d9535ce0844580046a8e91e88b3da279129873028b22097948a518a00333d2811152424b6819058305b25bccf2970ac76d529bf0987597b00401cae42b00013c7586d8a688279ccb27e3c02780023a28c7a52da0b312679020a42a60847c0925ce924ddc0d518d082b8a6000228ed2971480011aa2481a4f12caa3428280002354748fd3684c37c60ccb44128c500f49bf4b71890599e7ad03524c094b20c8682ae,
0x4a0011ab792f22785328564c894c3a4f0c28a922ab75b294129007668f205b9cb3907389f1412fe3484f0006f26b0cd9cf22e4b8f82de16e0011aa0b31215d020614549155b830008a5c5300039421e3109e00062cc207d4da6f83598a7e222c000db0161f40023a0fa1584598b308834a815441696d2f89e3e87bca99831301580026d09821ce811f37c998a99831c82644f0001169b61b04c37c60c89981882518a01e923e4b53115332239045800,
0x4746283eb9b708894a32852ba0f4c49ea3f2d388101c6a8218002353e26288b1890fae6dc242144a50142a5b0d41a80023551f1c11226b6400a43e80046a8e8401293d4940a13202a9091a72d923f0a93106e48eab49c8840d40011aa3a47a159b884d3769f940a861167b6109e74b6988a314004a36cf307d314605128805140f5281890aeb64f50f848e5bd268250008d51fa6d86d204df2f75d01ad7998a04a21924c0d74a1a93b09e3028942b83d,
0x2a80a00022018e5603c00046a8e91e89c27a560750c75e890524aa1066915238a64b697d9c0787e404c0e154312cdd0322a02eb115ba9b1b00140208666cf200b80047ade445393312b451509756e0142315440cb106c0867906dcd9b3627c730dd16762e7e8530006f240c1a9c810c001bcbcd4c4394433d236e6cd6a93e3986e8d031708c7d898046000de4819c83746b0ad9cf24e8418d8860008f4f686a10c1a80023547b0107622450e27800235,
0x1d63a17a02317ccdc028004748f4f6b9b7090849d9792ba518a025b4c4cdc0e00307ad4daa1020060011aa3a6f28a9162450662416c8232849412931137c0a57726b19a221e3ab94080140231e49efce2ebb266800d3cbc82fe6085b87e0e0738a08030008d5bb41c3121a9cd83d44a1c8002358780685b2253789acaf8d30d40011aa3a47a6043543c0342d912a6b73834c460280526e13b24e4a06f8e82e82be1c80bafc0101e124aa1066b44499a7,
0x6fc89d249424bece07e905038b059ba2a3c44d09c909108b841180003461cd101a0000a1ba0033de7288881a3126880780046a8e91e87230e00e1e1a204e8a8de3b237e5180294d2be3a84b8d34482417526b4e6ba4ec28748a91c3a204124a891380f904b44042507eae401ca9e01c335609331ec00c00235474de52da5f8864084724e53c04c07bf519eb0528139068360042d40050dd4e804690f48bf98206a2043b1d12a403c0023a0ee8b12da45,
0x12291d0439326e97c68105812564420120008d51eb7929a4f50424712050866a4e00e9d95c1020240e12fa5013482c18039696a79659e26b00fce41ba8a056caf19b0b41f8c2812000de48187607e10cb49483980fc001a031863c890760010704b376570dd0380700008d512aaa0e40014727867720803a5f49c2383800047461cc08968a4528ae94d1de94011a884f120836a0d4b60a2289bf0680009a24c4049101400046a8e91624548c0cc482d9,
0xc001359b837c3f57a2e8582251f229b00c01160004000de4173d82b4f90df088536bd0032c07905fcc1073792744e91ac0700011eac45820e81729e05c0011aa3d0f48946826b5d317156c7031221143c1c12c370f2376570a5dba00867601d2702a11cf1466a4215650899b073a637c0735710cb01e40300008d51d01a3a60d03d26b5d31c1439e40e49e0380128a4528a6a888b834048a0d4bf0252390510a210ac8120008d51d28e6768353e012,
0x260003d0965d2ae00780801e00147b20710048002354748f4a52888b8574682043d27a8f22974c4cec03a4e054f15e3242074a890100f6a80719bb3c01cb01e43d26ae6f9c414201e0000e80e5d40380023a204414901596ae898078004748f44f18a6f01f4078ed024e6dc242173c3bca525b4c491523a5006061cc08961b88b09d9793841854445c66e5762d81c0dcd508108e4ec9380980405cf60ad3e437c9297a20206ca7845139108ab9d9038,
0x40ce0d3142484674c110004fa03dcd93d51e08922c6f456508a6320452791c1ac451c989012063d20dda5aa23c4378b600f0008d51d0334840896ca504a40a4a882a48c808362ff04400237a2b570530039e46760a80023a4b697cf481d51cd2d031e22925b0828220008ea130223c4cdc0e80046a8e84025001e96cf4c212944dde301248a91819a02492a38631e463e03c002d948a049c214a511170ae9ea0261e807a6b01e0011d34e3f207081354,
0x84c7900e94c50e97c7fa2b48a0cc00235474de64120d4be9f01401d112cec03a4e4a40c8042490606cd6009127a80904244064001bc93e29c6e8ff076516c350da1e2600c00023d3da03c0780047b010760ee50e5252822b3d09152dad90520011a98a01e0a814a4548c8089e9371007a52825b5b203c0028d75e74c1500046a8e8110803d44aca114c640e121094a4b682cfa01312c74e3110220a3f49cac12364a89a029000e6c9ea8f4048ad25320,
0x23a6f20c8811054ecce0db8070380352725278a020181b3702b096b00239ea75c18375d4bd03014239c6b4be97c15c85c83b55004001bc9be37ac1c3b2176b8a2cff0370008d5bca4548e9310408927a4dc400d04a1024191024ec6dc040305806cc1b000298a1d158320008f5bc80f0349e21e0ed0f4258e9a8e4d6ba55c27d0646dc07800
]
private def chunks_0_1 : List Nat := c_0_1_0
private def exp_0_1 : List (Nat × (Nat × Nat)) := [
(1167,0x700000010000000000000000000008,0x400000000000000007720000000000000),
(906,0x700000000000000000000000000000,0x10000c0400000000010000004700000000020000),
(1168,0x700000000000000000000000000000,0x10000c0400000000080080805700000000000002),
(355,0x700000000000000000000000000000,0x10000c1400000004000000007700000000000000),
(533,0x700000000000000000000000000002,0x4004000000007700000000000800),
(648,0x3000000000040000000000000000020000,0x400000000000000000000000000100000),
(777,0x1000700080000080000000000000020002,0x8400000004080800087700000000000800),
(914,0x0,0x10000000000000800000009000000000000),
(920,0x700000000000000000000000000000,0x2400000000000000007700000000004100),
(958,0x700000000000000020000000004800,0x7708000000000200),
(998,0x700000000000000020000000000822,0x5701000000000200),
(164,0x700000000000000000000000000800,0x10000c0400000000000000007720000000000000),
(256,0x1000700000000000000000000000000000,0x10000c0400000004000000007720000000000000),
(156,0x700000000000000000000000000800,0x1000040400000000000000007708000000000002),
(160,0x700000010000000020000000000812,0x1000040400000000000000007708000000000000),
(153,0x4800,0x80000000000a0),
(174,0x4000100000000000000000020000000,0x1100000000000108),
(178,0x700000000000000000000000000000,0x404000000000000000700000000000004),
(281,0x900,0xa0),
(311,0x700100000000000000000000000000,0x40000000000000000170000000000010c),
(323,0x4000100001000000020000000000000,0x1000000001008000000004000),
(336,0x101000,0x400000000000),
(362,0x14000000000000000000000020000000,0x1000000000002000),
(433,0x81,0x400000000000000000400000000000000),
(437,0x1000000000000040004000020000000200,0x400000000000000000000000000020000),
(158,0x800,0x3000000000200),
(308,0x700000000000000000000000000000,0x400000000000000001700000000001010),
(43,0x0,0x3000002000000),
(120,0x1000000000000000044000000000101000,0x100010000000),
(326,0x20000000000000800000800000000000010,0x4000000080080080000000000000000000),
(373,0x20200,0x58000000100000),
(429,0x4000000c0000000000000000000010,0x14400000008000000000800000000000000),
(439,0x440000000000000000000000,0x400000000010000000),
(318,0xc00c0000000000000000000000,0x4400000000800000000000000000000000),
(292,0x20000000024008000c0080004800000000000000,0xc000000048800000000020100000000002),
(347,0x4000000000004,0x2000000000002210100010000000),
(16,0x804000010140010,0x30000000008800000000030100000000008),
(372,0x100200000004008000c000000000100000,0x400000040800800000400100000000000),
(467,0x20000000c000000c800000000000000,0x20000000048000080000030080010000000),
(471,0x8000000080000000000800000010000010,0x20000000000800000000000000000000000),
(489,0x0,0x10000088000000008800000000000000000),
(504,0x20000000080080800000810000000100000,0x10000000008000088000000000000020000),
(508,0x20000000c0000000000000000000000,0x30000000040000408400000100010000000),
(58,0x0,0x40000000000000000002300000000000909),
(341,0x80080000810000000000000,0x10000000008000000800000000002200000),
(356,0x8000008000000800000810000400000000,0x8004000501410),
(187,0x190020000c0000000800000040000000000,0x40040000000000000000000),
(172,0x40000000000000000000000000000000000000000000,0x800000000000000),
(108,0x0,0x8000000808080000000000400000),
(530,0x8000008000800000800800000000000000,0x80000008080000000000000000),
(562,0x8000000000800000800000000000000000,0x22000008000000008400000000000000000),
(587,0x800000000000000000000000,0x10000000000000800000001000000000000),
(599,0x8000000000000000800800000000000000,0x8080000008000000000000100000),
(603,0x8000000000800000804000000000000000,0x8080000008000000000000100000),
(610,0x8804000000000000000,0x0),
(566,0xc000008000000000800000000000000000,0x8000000000000000000),
(586,0x8000000000800000800800000000000000,0x2000008000000008400040000000000000),
(15,0x20000000000000000000800000000000000,0x4400000000000000),
(242,0xc000000000000000800000000080000000,0x8000000000000000000),
(269,0x8000000000000000800000000000000000,0x2000000000000004800000000000000),
(290,0x4000700000000000808000000000000002,0x10000000000000008007f40000000000000),
(563,0x1000700040000000000000000000000002,0x10000c0400000000040000007720000000000000),
(622,0x4000700000000000808020000000000002,0x8000008000000008007f08000000000000),
(268,0x4000700000000000808020000000000002,0x8000000080000008007f08000000000000),
(266,0x700000000000000000000000000000,0x4000000000000000000000000000bf00000000000000),
(452,0x80000800800000000000000,0xe000000000040048484040100000000000),
(614,0x21002004000080800040c00000000500000,0xc000000000000040484000000000020000),
(665,0x10001000420000,0x800008080020000000000000),
(667,0x10001000000000,0x800808080000000000040000),
(688,0x1000000000000000040000000000440000,0x2000000000000000404000000000000000),
(656,0xc00c00000000000000,0x0),
(624,0x800000000000000,0x8000088000000008080040408000000000),
(710,0x8000000000000000000000000000,0x8000000000000080080000000000000000),
(748,0x4000000000000000808000000000000000,0x808000040000000000000),
(772,0x1000420000,0x800008080020000000000000),
(728,0x0,0x48000000004000),
(810,0x400000000,0x2400000000000000400400000001000000),
(831,0x4000000000000000800000000000000000,0x20000008000000808000008000000000000),
(833,0x3000000040000000040000000000200000,0x400000000040000000000000000000000),
(752,0x400,0x800000000040040004000000020000000),
(834,0x400000404,0x800800080000000020000000),
(601,0x4000000400000000808000000000000000,0x2000000000000008404000000000004000),
(63,0x700000000000000000000000000000,0x7700000000000808),
(267,0x400000000000000000000000000000000,0x4400000000000000),
(403,0x8800000000000800000000000000,0x18000000000000000080001000000000000),
(756,0x4000008800000000000800000000000000,0x8000000000000000080001000000000000),
(919,0x4000000800000000000840001000020002,0x8400000080000008080400000000300000),
(925,0x0,0x8000008080000080000040120000000000),
(949,0x15000000000000000844000000000000000,0x8000008080000048480000000000000000),
(950,0x800000800000000,0x1000048000008008000040408740000000000000),
(978,0x5000000000000000844800000800000000,0x1000058000008088000048480740000000000000),
(983,0x400000400000,0x800088080000000400000000),
(995,0x800000000000000800000000,0x10000000000000008000000808000000000),
(792,0x60000000000006,0x9000000007610),
(205,0x14000000000000000000000000000000000,0x8000000080000000880000000000000000),
(768,0x200c000000000000000000000000000,0x2000000080000000c00000000011000000),
(878,0x40000000000000000001000000,0x40400020880000000000),
(142,0x400000000400000000000000000,0x2000000000000004000000004100004000),
(258,0xa0a00000000000000,0x80800000000000000000),
(381,0x14000000800000000000000000000000000,0x800000000000000000),
(684,0x9000000,0x800000000000),
(760,0x310020088000000000c0800000000000000,0x800000000040000400400000000000000),
(767,0x800000000000800000000000000,0x20000000000088000800002000000000000),
(404,0x1400000040000000000000000000000000,0x2000008080000080804000000000000000),
(409,0x1400000000000000040000000000000000,0x0),
(600,0x800000001000000,0x10000000000008000000000000000000000),
(216,0x40000000000000000000020000,0x400004000000400040040000000000000),
(8,0x22010000000102,0x40004000000080),
(422,0x0,0x8000880800000000008000000),
(490,0x80000000000000800000021000000,0x10000000000000880800000000000000000),
(636,0x2000000000040480a00000000000000,0x400000000000080840000000000000000),
(734,0x40000000000000000000020000,0x2400004000000404040000000000000000),
(162,0x1c00000000000000000000000000000000,0x2000000000000000000000000000000000),
(212,0x8000008000800000000800000000000000,0x80000000800000000010000000),
(276,0x2000000000400480e00000000000000,0x400000000000880840000000000000000),
(371,0x22,0xa200),
(406,0x80000002100000000,0x10000000000000008800000000000400000),
(565,0x9802008000000000000800000000040000,0x2000000080c08000800000000010000000),
(177,0x2000000000000048800000000040000,0x22400000000c00000800000000000000000),
(94,0x1400000000000000000000000000000000,0x800000000000000000000),
(468,0x20002000040000000044800000000000000,0x2800000000000000000000000004000000),
(161,0x4000000002020014,0x2400000000400000040010000000000000),
(71,0x1000400040000000000000000000000002,0x1000042400000000040000004700000000000088),
(175,0x20000000000c0004000000000000000,0x40000000000000000000000000000000000000000000),
(224,0x4000008000000000000000000000000000,0x80000880000000000020000),
(354,0x24000000000000080000000000000000000,0x8000000000000),
(369,0xc000008000000000000000000000000000,0x800000000000000000),
(375,0x4000008000000000000000000000000000,0x80800800000000000001),
(412,0x2c000000000000000000000000000000000,0x0),
(293,0x8000000000000000000000000000,0x8000000080000080800000000010000000),
(243,0x1400000000000000000000000000000000,0x400000000000000),
(368,0x700000000000000000000000000002,0x4400000080000000007f08000000000000),
(374,0x24000000800000000000020000000000000,0x8000000000000),
(59,0x1000000040000000000000000000000000,0x80040000000000000000000000),
(67,0x24000000800000000000000000000020002,0x10000000000000000080800000000000000),
(170,0x4000000000000000000020000000000000,0x80800000000000000000),
(166,0x8000000000004000000000000000,0x40000000008400000000040080000000000000000000),
(288,0x4000000000c000000000000004,0x27400000000800000800400000000000000),
(361,0x400040000000000000000000000000,0x1400000000000000000600000000000004),
(180,0x0,0x1000000000000400000009000000000000),
(378,0xc00000000000000,0x9000000000000080800000020000000000),
(425,0x2000000000000400000400000000000000,0x40000000000020000000000),
(578,0x2000000000000000000400000000000000,0x1000040000000000400000000000000000),
(615,0x40400000040000c08000000080000,0x1800004004400c80c00020080001100000),
(628,0x40000000004400000000020000,0x3400000004000400040000000000200000),
(639,0x800040040000000400000000000000000,0x80008800800000000001000000),
(44,0x4400000000020000,0x3400040000000000040000000000100000),
(681,0x8000008000000000000800000000000000,0x20000000000000000800000000004000000),
(90,0x800040040000000000000000000000000,0x400000000004000000),
(76,0x44000000000000000,0x40000000000000000000000000000000000000000000),
(97,0x24000000000000000044800000000000008,0x180000080000000c0c00000000000000000),
(155,0x800000000000000,0x30000000000008000800000000000000000),
(167,0x400000000000000,0x1000040000000040400000800001000000),
(171,0x400000000000080000800000000000000,0x4000000080040000040000000000000000),
(179,0xc00000000000000000400000000000000,0x0),
(183,0x400040400000000400400000000020000,0x1800000004000400000022000000000000),
(185,0x400000000000000000001000000,0x1000000000000400400020000000000000),
(190,0x400040400000000000020000000000000,0x1000000004000000400000000000000000),
(195,0x2000c00000000000000000000000000,0xc0c00000400000000000),
(199,0x400000000000440400000000000000000,0x2000008000000880800008000000000800),
(211,0x400040400000000404000000000020000,0x1800000004400004040000000400000000),
(140,0x800000000000000,0x1000049800000000040080840700000000000000),
(154,0x402000c00000400044800020000000080,0x98000400040400c0c00600000000006010),
(98,0x4000000800000000000800000000000000,0x20000000000000000800000000000000000),
(116,0xc000c000000000000000,0x40000000001000000080000000000c00000000100000),
(271,0x8000000000000000000000000400000000,0x20000000000000000800800000000000002),
(314,0x800000000000000000000000000,0x8000000000000080080000000000080000),
(87,0x4000008800000000000800000000000000,0x8000000000000008080000000000000000),
(169,0x400000400000000004000000000000000,0x1000000004000040400008c00000000000),
(376,0x8,0x8000000000000080080000000000000000),
(80,0x800040440000000000000000000000004,0x1000000000000000400400000000000000),
(246,0x8800040040080000800800000020000006,0x5000000400000848480400100000000000),
(397,0x884000000000000000,0x0),
(81,0x400000000000400000000000000,0x1000040000000000400000000000000000),
(84,0x400000000000400000000000000,0x1800000004040000404000000000020000),
(168,0x400000000000400000000000000,0x3000000000000000400000000000000000),
(218,0x400000000000000,0x800000400040000000000000000000000),
(103,0x4000040000000000808000000020000000,0x12000000004400848400000000000000000),
(19,0x40000000000000000000000000,0x80040000000000000000000000),
(23,0x2000000400000000000400000000000000,0x40000000001800000004040000400000000000020000),
(74,0x2800000040000000000400000000000000,0x1000000000000000400000000000000000),
(148,0xc0c00000000000000,0xc00000000000000000),
(176,0x8000000080000000000800000000000000,0x880000000000040000),
(191,0x80000080008800800000008000,0x880000000080040000),
(253,0x80800080008000040000000400,0x800000000000000000000),
(220,0x400c0000000040c00000000000000,0x40000000003000000404400000c80000000000000000),
(181,0x8000000080000000000800000000000000,0x800000000004000000),
(217,0x400000000000000080820000000,0x1000000004000004040000000000400000),
(322,0x4000e0000000000000000000000000,0x4400000000000000000e00000000000000),
(92,0x80080000000000000000000000,0x800800008000004000000),
(130,0x400000400000000000000000404020000,0x3000000004000004000200000000000002),
(240,0x400000000000000008000000000,0x3000000000000004000000000000000000),
(82,0x4000004,0x3000000000004000400400000000000000),
(289,0x400000004,0x1000040000000004000400000000000000),
(367,0x80800000000020002,0x8000000000000000800000000000000000),
(389,0x880000000000800000000000000,0x8000000000000080808000020000000000),
(400,0x60000000000,0x10000000),
(313,0x4,0x3000040000400004000400000000000000),
(129,0x20000000002,0x800000),
(280,0x4060084,0x40000040000400000000000000000),
(421,0x800000000000000,0x1000049000000000000080880700020000000000),
(259,0x80000000000800000000000000,0x20000000000000000800000000004000000),
(104,0x8004000e0004400844800000000000086,0x1400040400000008080600000000000000),
(193,0x4000000800000000800800000000000000,0x28000000000000808080008000000000000),
(202,0xcc000000000000000000000000,0x40000040000000000000000000000),
(226,0x8000000080000000000000000000000004,0x20000000008000808000008000000000000),
(21,0x20000000000000080000800080000000008,0x800080000000000000000),
(48,0x400000400000040004000000000000000,0x1000040000000000000000000000000000),
(70,0xc0c000000000000000,0x40000000000000000),
(0,0xc0000000000000000000000000,0x1000000000040000000000000000000000),
(30,0x0,0x28000080000000088000000020000000000),
(46,0x800000000000001000000010,0x20000000000000008000000000000000000),
(68,0x800000000000800000000020600,0x28000000000800008088000000000000000),
(20,0x10000004c0000000004000000000000000,0x28c00000000040008080000000000000000),
(37,0x10000004c0000000004000000000000000,0x28c00000000040000080000000000000000),
(60,0x20000000080000000000000000000000000,0x8000000000000880000000020000000000),
(61,0x2000c00000000000000000000000000,0x40000040800c00001000002000000),
(65,0xa000000020000,0x0),
(72,0x800000000000000000000000000,0x80800800040000002000000),
(83,0x20002000cc0000800000000000080000000,0x40088400002800000300000),
(29,0x20000000000000000000800000000020004,0x8000800088080008004000200000),
(86,0x20000000880080800000002000000000000,0x300000),
(88,0x200020000c0000000000800000000000002,0x84000000000008080c0400000000040000),
(91,0x8800000000000800000000000000,0x18000000000008008080000000000000000),
(10,0x10000004c0000000004000000000000000,0x8c00000000040000080000000000000000),
(42,0x2000080000000000000000000000000,0x4400000000880000000400000000000010),
(52,0x2400000000044000e00000000000000,0x88000000000000000000),
(78,0x0,0x200000010104046),
(99,0x8400000000,0x500000),
(100,0x8000008080800000000000000000000000,0x20000000000000008000000000000000000),
(102,0x2000080000000000010001400000000,0x4400000000800800000408000000000000),
(107,0x1100200800000000000c000000000000000,0x400040048000000400000),
(9,0x9000008440000800004810000480000000,0x40400400008020011500090),
(106,0x1000000040000000000000000000060000,0x40040400000020000000000),
(93,0x8000008000000000000800000000060000,0x20000000000080080800000020000000000),
(79,0x80020000c0000000000800000010000000,0x20000000000000408400000008000000000),
(26,0x20000,0x40400404002000000000000),
(32,0x400000000000000000000000000,0x40000040400404008000002000000),
(11,0x90020080c0000000000c00000400060000,0x40000000020400000000840088440000020000300000),
(35,0x90020080c0000000000c00000400000000,0x40000000020400000000840088440000000000100000),
(73,0x8000000080000000000800000000000000,0x800008080000000000040000),
(75,0x1800000040000000000000000000040000,0x404000000000000000),
(24,0x1000000440000000000400000400000200,0xc00000000040400404008020010000000),
(77,0x1400000000000000000000000000000000,0x40000400000000000000000),
(115,0x8000000080000000800000000090000000,0x10000000000000008000000000000000000),
(38,0x8000000080800000000000000000000000,0x20000000000000008000000000000000000),
(118,0x8000000080000000000000000000000000,0x20000008000000008000008100000000000),
(122,0xc00000c00000000000000,0x4c000000000000000000),
(123,0x18000000080000000000800000010000000,0x20000000000000000000000000000000000),
(64,0x90000000c0000000000c00000000000000,0x400000000040008404008000000000000),
(110,0x110020080c0000000000c00000000000000,0x40000000008400000000040000404000000010000000),
(134,0x1800000040000000000000000000000000,0x20002000000800000000000000000000000),
(126,0x8000000000000c00000000000000,0x8400000000040080400000000000000000),
(101,0x10000080c0000000000c00000000000000,0x40000000008400000000040008404008000010000000),
(112,0x310020000c0000000000c00000000000000,0x8000008000040000404000000000000000),
(31,0x3000000044000000040008000000000000,0x400040000040000000020000000000000),
(151,0x1000000040000000040408000000000000,0xc00040000040040400020080000000000),
(152,0x21000080040000080000408020000000000,0x400040000840040484020080000000000),
(159,0x4000000400000000808800000000000000,0x12000000000000000404000000000000000),
(163,0x800000000,0x800000004000400404008000000000000),
(85,0x10000000c0000000000c00000000000000,0x40000000008400008000040000404000000000000000),
(138,0x10000000c0000080004c00000000020000,0x8400000000040000440000020000000000),
(182,0x2400000000040000e00004400000000,0xc000008000800088000000400000000000),
(36,0x10000000c0000000000c00000000000000,0x40000000008400008000040000400000000000000000),
(124,0x1000000000040040000000020000000000,0x400000100000000000),
(69,0x8002000004048000088c00042026140000,0x14400000008880088840000020008024054),
(133,0x2000000000044080e00000000000000,0x400000000000088840000000000000000),
(22,0x800200c080040040088c10400026140000,0x34400000040880480c40000020010026410),
(119,0x200c000000000000000000000000000,0x20000000040000000c00000000011000000),
(105,0x8002000080040000000800000000000000,0x40000000c80000000000020000),
(4,0x8000000080000000000000000000140000,0x20000008008800088080000100000000000),
(2,0x40000000000100200008004004000cc00000000100000,0x1000000000004000000400004804c0000120000020000),
(25,0xc000000000000000000800000000000000,0x0),
(34,0x8000000000040000000000001000100000,0x20800008400000408440000000000024000),
(39,0x80000800000000000000000000000,0x10000000000000808000000000000000000),
(51,0x8002000800040000800800000000100000,0x4800000080000480440000100000020000),
(113,0x8000000000000000000800000000000000,0x20000000000000000800000000004000000),
(117,0xaa000000000000000,0x80800000000000000000),
(62,0x8080000000a8800000000000000,0x4000000000080080800000000000002828),
(45,0x10001c20000000,0x8800004000000),
(55,0x20000000c0000020c50401820408000,0x144000000c00004884c000882000402401a),
(3,0x40000000050401804408000,0x10400000400000488440020800000004008),
(5,0x100000000004000000cc00000000100000,0x80000000000c00000040000080440000100000020000),
(13,0x40000000000,0xc000000080800),
(17,0x1000000000040040400000420000000000,0x4000004000),
(18,0x20000080880080800080800000000100000,0x10000000448000488000000000000020000),
(28,0x100000,0x800000000000000040020000000220000),
(33,0x21000008800040040000000000000000000,0x1840200004000008c000000004000000000),
(41,0x30000000000000000080000000000100000,0x402000040000000000000000000000000),
(40,0x1000000000040000000000000000000000,0x800000040000044040000100000000000),
(47,0x20200000088000000010100000,0x80800200000001024080),
(50,0x1000000000040000000000000000100000,0x800000000000404040000000000220000),
(14,0x2100000000004004048cc00000000300000,0xc0000004000008c840000100000020000),
(49,0x1000000400040000000000000000000000,0x4000000004000000000),
(53,0x1000000800040000088040000010100000,0x10000000040000c84800220000004021080),
(1,0x2900208800004004008c808010010100000,0x44000000400004848402601040010212a0)
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem chk_0_1 : blockCheck 11 11 2047 127 1073 78 0x100000000011dde000000000053fc000000000002d810400000000000210400000400410000345020020046440004060044400200000100400400464440441118000140a10c8002800002080000000000082082000313000000012a911a8000113001000000119800333001b231330104d001220dc88e041000000000000000000000040040001001880400199000008110111000800000001c11110111019002062001072844600000002000000000000000000000080080003000020000000000000000220020000222002000001000000030000010003000200258000404b04220820020803323b31ed180000000140638841000005463a004000100486004b9690000000034030034c508000000000040000400438c0e281c000408881990c20030830cecceeffd0430000820cdccccfff0030830820fcccccfff0e38e38dbfbbff840002208a00000a38a38a28a28c3bbb33bbb111313116f1261c854514410110410400c1fddf7ddbbb9c000000000000000400000000000010000020000420000020000028000400000000004000000010000000000400000800800000000820e20920c38c20820f7b23733b336333233b833120222030313a331b331126730000112ab3988219a278664562222200333333333bbb3bb8333a32003b323b0032b2b33308ec5c40dfaef7deff3f8fffff0 0x1f01fe3fe3e76d75f3feef5e7223fffbf3fdee8b33b6feeffd0aff9d5c07ac5d3fed96cac7c1a2fe2bee382a0ad6197fff9c7edfb730d F_0 known_0_1 chunks_0_1 exp_0_1 = true := by decide +kernel
private def known_0_2 : List (Nat × Nat) := known_0_1 ++ exp_0_1.map Prod.snd

private def c_0_2_0 : List Nat := [
0x4029454d475b30002c2260441208b49edb2e0022cc573db610002478ea981312036e27e8af18a2331d40024744139db8a574b27e80ecbe00e6293e11c97255ced23d60c03802ac68ea00122a47490e7abfc661fa1e0f6a996ac9b580d00444a06cac7e96a88128b719ce2300e9fa4ae9665c98a00e471629570707696e30601c0156323d703610f11d68eae040024548e98aca032118948b115284c3298bd955b96593c91522e586ca80000e0212cd96,
0x29d660a787580d108d29119a29416e23b00cdadb19cc2b254e3992b0e263596a143b47a146b0238a8ad46800490e7acc95763ccb4732400b931038ace6151cc099cc3acaadb1d83072011552cc9a3344001da8eac2955815b320012391a438696cc00048e93d28d9322a465a901a988d45969fa3b4440a730a02b1d5572ab1be1d56742b47c696c90001c43956747500091d2459234ae05032996ac88acbd984c080e2a94d53487a3aa517020023f4b5,
0x476954b00009668001692b61c5969da600c280285c8851080023c468932bc00048e5b084279010fe16fc2b218d3a2100048a922911522903f5030f70f48dabfa554da0a2a0a5751b39d27a5196a6956fa3e12cb11b596943894d680df1cc5b14680043500955aae4ccdacabb1e65a39802824988949e427959cfe007b4e6d6000ed30a0b85ecb607121037d3caceaf0439b580048a91dcf2604c4046c9032060935292796a408ce981a6a27e8af119,
0xf0ab4b4886b3800122a47490548a40fd40c3dc3d236ae0c4ea0a5505095e73a4f4a2c66cd9692b710a1588f0e2b21293177909e4044f35c8b340180101cab22100073d3fddf2ad7909e4040075c8b34011cf7f0f1802464558d3a82cc462f66c003196007698c80048a922bc1522903f5030f70f42591b23eae0c4ea0a555880a12bce749e946214024cc40ecd2df0109e48416c2dc398752d0b3400087cff55af2011a7959c021fc0071ccb91a8157,
0x48f39c8e2604c45243ac9480ca48d294488400122a47490e7a8038a716a36212604c4f152a811b34548a40fd40c3dd1b313ae0c6408028a8203d3cb524af648e98080340c97235149a948011fa046aaa3215e2060e4a78758053456e28d00091523a484695e12943e34a0c847cff4a25a47e9092c53eda959a00091523a48b34696212344a40c847a4f4a367136a36b04561ea20678241d3cb2c534d182e3f82aecd0ed23d770c496300e88400124027,
0xb1138cd639a73363cd3d917028e546d9d4da09c140784af345278324a4ed91a2062915fc7b9eaa8255d96c420e256d46800490e7ac53c1afef08f515765a170389622b63dd8559e9a33ddfd1e23ac5be688004695e1569a59ff67800248b05519031eda5367400245490548a40fd40c3dc3d236afe95536b193d40a2a095765a95c3895b88493d288e6989346c91a547cb11680051d45248427959cfe007b4e9a20025ad9b627648002604c564a68800,
0x46c3debfa554dac6539d41050768f5257614e05b58329ce0c0090214c09893cb510ea03d52b630d4301d115e6c60012439e2c25b17c0fc8851d4035004a0aace9a3b0acd8ce61532b27a0958af38ad8c0024849e946c985c1f85b17c27834f40084442b246944b23e6d6b11b580048e981313520ea03c0d5996a3108002474905a4ad8716623f0d3b8149e170b62784446944b23e439419680df70200122a4706539c3524d4c49e2cc38100091523a48,
0xeaadab05a8840004207358cc0802b6a0091fc01d0570200127a514808793c36300091524239534d8d368d904e0a03b8789929552bb3434e769e08876015fde12793d45eebe2780e35e94d000945609f6bc16c600122a474906b1cd3996c74891a5784a46941908f49e946c98fc6d65a47e8782134a4b14fb4da9e4f6b5246d60a803c1534d19203f82aecd0ed23d770c496300e5340012459e04e0a536a66b0480db580048a91d241522903f50307a,
0x9a339d2ba59af43fcd391c22453a2100048e55d3c1da47a86111302502e0576ad87700140236aaf400123a484c40b6689614f03f10c22234f40140868b2ad5a68800481344d3af11263fd1ea5759ce966880048e1a88e1172929e5a91da47a0358130a58cb3a1689454ab70025966d534400247490955988fc34f4022111c22e5393c91200e989ab068884001239574f07691ea18444a0621262b2a1a1ab4420009167382e4aee0576bad07099962836,
0x38ab8c002472943c88608f69c935fc0eb4f29f162aeb01800c19aaa1de00122b9e1de42440a79498949569d30108ec6f3f15c6a045700215c00122a4873c534af8ef8841f44625749e946c9a4043c424409071f855d3ca4c4a4d4a803343b48f4e980847637838ae3502c5c010ae04c1cd2aaad62401de70256d4b195480479c001810ae554ab20480e58c2b80039e006f98072c639e54cb19d615d60c5700048a91db1832aac9498b88149c8ee213f1,
0xd0471989497e20b4ed30258c011fc3505d600123b9e74a9e5a91d3010068862f86ae902c82cb39e3bc0024749093d28d934803f0ab9a7a007691eb8a7162b93106853288aca28115c00122a488fc8813c2990fa1a02d2576681c58b8ae5d609839a55556c48722d81de0145700048ec29812eb21e038a52a311e05526b51032bac0039e58c73d719d6b06e30f791e07abacb1b292f88502027c5d6001cf1d31769e57a04d5d6001cf1532ac7acf60bb,
0x9ce95c3ebc19cafb8925001f83fcb09a600092101c5529a57df746a194492800fc2c2cc47fbf334c002515770ee9b492000244490d30ef00091523a4873d5fe3327b1fa1e0f6a6d602a16489ac734e65e74ff15c0c8462522c45486508149c8ed788efa013dc7e1e23accc4e21773607b06895315c00273a204ae9e18b0ff0d469d7880048e98877a3d2ae5248e3a25e2cc4168ef00092077a574b30b80827900ed59759611f81a0d38ef00091c7f9a7,
0x8fe00e82d7a000fe0025058ff6200006421cd45635437f15e8002471fe69c8e11229d3440024734a6da21494238448a74420005859f2184a0eb41c26658a0d803aae6ac16a21000b1cf38d29275e2bc400247b2e889e7000431635282f1000699789a6000915e0c550fa9812bce75e800123b9e734e667bd8e3c4758d82f14c16111121c34abc40024548f39d2b87d782fb978c941fe69c8911c29cbc400245490584bd0fc0f66cd7880048a920d3260,
0x2200a16a2c6b2073e6880048ee79204942385256a1da47ab2ce79532c67590a32988400122a574b30b8144be4da0413c8076ad108b0b319283fd75bf147accd758004903f0341a788400122a4749139d2ba590fa0a25f1622a43298baf18842052723b9a255cb0b3e3b48f47e22044469ebd2794f8456c7d9158d64983005008da97880048e07410b51b240008700e29cc182f01d6a36440047f94a00ec780000edaabd14e0bcd45ab81d60d6216300e,
0x1c065633578135e80024573cfba47a402aecd0ed23d85a0a25f3ad770b15331d306cbc5f8b0201cb18e7bf82a658ea19d668aca50a4d1000955558070b4d597880022a441672eb00091d302624071548a86829afba60b525329000580d9facd037bad5541bc0024548ee781924d4a4bd1f7124358e69cc9a65e29813120329a57c652eb74a9e4e9d7a9a20218087852c5a5bfa2234c001240fc2c2cc47fbf3af400122a4773c69e211572c2cd11e919,
0x8fc57d2b9a51aa86a672a39f3654d2597525106cb8004903f2c58781289b580ac59220216b9ed9061a044b564aa01ecb800700fe16688301cb5cb8b1e122b5c00248b263f0d3d8b1001e04a26d602b15788d205255ca4a4d1d5654002454906b1cd5937323f0d386f9a2f062aa010fa99949c7e2be95cd28d543533951d8b0f025180ac5010bc5f882949b5eac89da2aec789980e700b35fc06f000c098500e032b35abc09b22001201573b48f58130a,
0x73ca685720634c93d2886f24c6b1cd5937323f27bd003c475ac73ce3606ccd2922b1a1f49ecce6685eac220146e998bc0fb2028113e86f000915cf12478315500a604cca4e3f15f34a3550d4ce9f3144d239c736e667b9e23ac6c493292882498002454903f2c5d793661e09d9264da5e8bc49147e81142126000922c9d951f8e65ceb9b8a3144002480de4922aa014c11facb9a5732e6e28b9c73b64c7e06f000fb892124000915e0c554021f533293,
0x3d0fe49e80048a920459573b41ad302667ec09c6926d0d6002351d8afe4ec002932be868930008ab5fe3327b3c8761429622bf3723b06b0d6001d60ae15c001229615248e08080048a9207e1a773b5f87ec7a1285894995f2008692b8ae9cf3c045a6250a55d1eaeb15c00123a4f4a21745747e44535d304768ae76c5700048e9ee3ed2aa5b155a8a604cc0683637d22a2253ca5502361ec2cf12e33c8712535568604294e100ae9ef58615c00122a48,
0x100b00d880048f5fcf257e1284012bce7024e95312796a44417580847cc04a50239a02688eb3b554bc8059a60009207ea06ada56ebe93d000920b13c11fb5febf1e4266001240ae2663f50346615c000931622bea4c35a4f4a21744c2572669813145522b1993d8949af3863b13300091d2447e4f74aa96c556a29980d06c6fa45444a7999e9544a011b0f246c2cf19e494d5421800c4f4f213357455c401da29cc28428355564cc0039e5ae5c6af1eb,
0x4da09c142554ae4ccb0a92460698001f64e676859b00266001240fc2c2a487fa304ae4900024872d481cb9dd512a2ceb86f350685cc8ae1f840671b9a0de000d3c2a15c00122a47490a34379a39c6678923992023f0d3b9d2762b899a4149e9401908b478935291573b44f4af9b1afe698f22dbafc250802579cee95302626a4248449105d606a3aa3e6a2aaca50c1438c293a0250de00123d2a8ab53a783514c052abf06c9ce44cf212c4b2ac0a7011,
0x8fc068d2b7d0ba1412ac817e22f1851573b481000247aff4e13d8788fd35d808733b613985352182069a8a7d0009207ea068cc8fc00245490588afa930fa3552ba048aa9813347e34a392672a3b161e04a30158a2f0272f101055df88293b4935814f2b2212a802ce27881000247aff4e13d8783db1f911301a00989408bdb2881000245490bd29c27b1fa230b11b30009151cd827826c4002472c2a4ac9a3074693c3511c2927691630623800122a48,
0x91523b9e3628fc250325e86cd26a52aff4e13d93b3da1e046500603098a90b909c2052aa594f2939f88bc02539c041d32ae989a92f83b44643401a218c094cb516ae860fd2dc29c62856aac555025738b1b207a0f499a33046c749bc15e8bdbf04a00091dcf24f4a2811d793baff4e13d9ed0f1401808b909c9552ca797e22f0041d32ae7698122c094a15669fd39ea64a996344475940b294281280024548e588afa934081f52ba7d8ab4a930351,
0x490a54921b13466792093b782588ac57f7fe2587b9413b68f93a95bad8c29d321a11c05d559490584216712400091d244832486789d9de94f19903455a54df53301a988409b930716d30892000a6e48c9d9deaf94ecaabc134a1cced85d614490002483baa25459d724869e2504a2024645c8b14aa9b41384a00120580a5599276859b052320005ca554b23485e157162001244e33446988e04a7dc2c4132551732f92bb34460128003333b48b1810b1,
0x50a819e0c555e857d49d281aa9813325144095e7c8f134a2009314e2a2a8c5b1a6000915240fc40a1e60aa895189551c0d90f8e885c8504da95c45a6249e9449207060e120d3537247454d8ba450b54d0346a6fa49000248346678d34833bd19aa9a068d4df4d300048e906b957f3bc9d6b656111c76d1f1a6276c340bd604385a50d1b355aa8c4004b29c6980008505853967108366001241622b62587b941434c29d32ab02e5241610859c69800247,
0x15fe331de40800123a895161dd1fb012c457d4984e2815fe3327b44088a6ad804c076e3b14000091d01d2a4c0d463f01a99edf4a010004095e0b0bc9cf3b27024f0ba50000245a6e48d3ea04512a2c3ba3f276c04b115fa50698270d57e69e52aaad00f105c19a60009151cd82ae49f4001bc8d55fe331de408001229a65188fcb115f5274a06aa577e6c39568720e6554ef510406981334e78fc944d288024d3c8a495149a374de00048a921004a2,
0x36600122a4706422d291511969d6b628d000914a91914783652624e4ea2010e14c2d212d0d2840005009dc6a516810a000048e920a020440d3969515f52649901a604cd1f82594c508a354d288518b5d28cdf5315648581a6e45000010820cded6b80048e80078ca26e4a62acd67034a6800247ae720d4c020ab2dc885a8d00091c2c9deae720d4c01e040a11b90f15080002588554612c002485184012bbf361d39ec2a5106aaad5743f4302015d284,
0x572044d9800008039632e700091d2457fad4a3527a514825887bb025092d50d2df0965304010820c9493c88e366a31873b8070039671b300091500070944a01738d90f895d850bc02ec1cd99b30009c4419ea59cb1a05817828c2a1f42d5ce00122d701b3505002784e27a94200048a9209dc6a51159ebfa000e04faaa9de5ff5b6b523e61b58146a4f4a29040ba841eec08d9a9a4f15c06c93e0008710d1695340002594c1d82b08441059c6cc072a3,
0x2c457d2090049e95c1908b9ce04926a522a2981a906e1922b5018920341215557f6a2c6060cf28ec76cd980048a91d2413e36677abfa069ca57d20a0349e9413026606422c89ce705c8f27ca4d2a29644d080560b000893e000915239552b68f8d9a604c480c7ad7f51a93d28a4181a5894215187f0186c831ad86cc0024548e920d9a069cb4b501a414cc93d2803211644e7382e478935291514b226864880196cc10d3f654609973b0261876c562c0,
0x35e001241a6afe8190195f6f600123bff3bc588afa8948335527a5023a8f0a51db8ec6980024122693ca000048a91d241a6346679cc3d32804f944a8b0ee4ed8084e4f26ccaa95b47cdedbf2069cb4aa96a03482d4527a500420c845ce72268f195a522a20803708015ab01549db5cec189f000490a36b5275afa93d28cb52c4b7c7b80860495ddc03801cb39bf00048e9213026240624946d6a4eb5f528d6c2c50341889687eaadbd80048a91d240fd,
0x40d440f352216dc90107487ca8e132511169c47a0b06050a80008043c525e5426000914460d54a30fa2a08082000123b9d350e92331f9510a41000703fcbfdd7848aab208f3bce440888b4ba4000a76458774daf38002453494691c4412a29311dbaf0009163bc7aa1aa22aaa00ace9e8d22388825452623b7480009dc6a516811ce80033d4ddbf00048a588afa9335e68cd287d118c39288739ae6bc00247ade49e3f22235e982c04d58b315cedc76,
0x91523cd518268da88d50410fa0b4418f400123b9e9c49e94c38340408003d96298d79a8a554b23b8569fb062fcc16cea1790c940a4d008ca9668125542663d4cf916794f59538a200122a4773d040d19269ab60228a5106539845a523b6caa20c2a3d47edc1a048cca05429184009e5a93592171ea45ccf3ca7aca9c10000e78e21ae3c733c0039e3d07a4e248b000e78e99cc93a5e0a98a73d066a3d00043d034a894c2d64c22880048a91e71298,
0x5271f9112604c5040d23af510a31ac8771269b562cd08a35fd349fb36acac338c56a4068314e24f4809b90990fc9343100048a920314e159c68c460d549eeb5873f306a0d15586200091523c7a6a20820b32b470cac0024773d37dc839135d1ce051eb602d44da84d034d48da80073c758f29ae35c001cf1db8a3198fdcdc9bf02a399d63ca6ba2880073c74ce64739be00123c7a6a3388102989b8000ef1ed6031ea28c51000916c04d7346944464d0,
0x5ae32d28a52064148001a4adf034002454904f825a6d2981dc658da51294a7e9de052aea0500048e1893026236a588afa9340688abfa048cd34144c7a3b71d9bc0008fd29e413ff0c400122a47350188daca7904778f6a890ee9b580c0a44088a5aca329e944d94fd06539c49c4149a95d2cac55303fc039fe0d254542b601dc2b5003784046284c8525541480029b9488020500048a91d3106982c8e2209514989491d832348946069b500091cb115f,
0x6f000122a844b076dbc200748a60ff5701b29c53c1ea6f000122a3881c9c5d2000518c743b9f04db5c2511fe530de0002450d30591c44181d0f938c2d400cd56b8004908187bd7f508a100024548e920d29a881a4f9368d90ee21ca8a895189e465a000e0931292714780c84724f4a2904835722a4b7ca457f1ee8f8ef1db3d4b1184c0e276a020595b8290260926627c00122a47490e90293784f669672a0624c57d49a034c099a0693e0970293694c,
0x3d654d4c00073c74ce79532c67590a32965200123b2b854078d227a1be7c1012ce60edc8168ad132955550116560020741281c000a894c2d64c20a00019632598412000460f6b522d63258c1f00909ea070004906d5bc1402b1042072067ff5fdbc00048e881114a329e68e91410000960ef1ed3b6a243bb01815039001f063b038003a44f0a60ff40e0009143e0bc4af0280024548e8e4d194048293d2811d47853ca000048a554ada206f08e4a01a3,
0x81e945314b54b0c84ef1240001489f2986546d595c168eede029000afe96235416000914f39d892ea22b82001b29e1bc00048a96cf3c773223660526d639519958008206d4a952243c68d2721836a00122a4747268d20cd549e9427311d478760a530d3b6ca80024548ee79bc1622be8e4a01a34c098920cd549e940194e623a8f126a522951051f1db530c34104141963243726d81c869959fb5aaba88c1de3da9e580c0a6541c98146c6526ba67c8b,
0x2927cd0fa1954e988710e55d614800245490129f7c359f940a841a535014a719a20de4909da5a87497a999f63fa1f4aba554588f43d1622a55e13da994028614624e4a094df883875aee1812663e61841b2ce55c4207414e0940020f421276000d3c0d2480008f9b60de96a0f4210de00122a4840a7d9ec2554b24ec3d2302c49783e86f0015ac80c913ec9b52a8d60a40003784a340675bf3987a64908085209400122a481f905492289745028d408b,
0x3e6d455181a85a95d180bc6032043c2551c469dbe20212604530266a72aa04cc3d2927698530512003d673c84a41fece1a52483a00024548e92110c0043e144a4a604c493ced0750b8c29b7a39b34520a68f71c400123d24866694922210a4184d119d800544a64213f47cd0fbdb4331253044654711d28875022aa04d4524a4fdc1886f0014de99264881126279fa43f499304534041840024840b4ccfb2550a468a110d64c49b5d4c910a40020014e,
0x290549e511a1c400123a3f2c46d43c30109c2f13cb524b201c86383b087d8002478b2a59111b500091523a390fa95c5e3010f11654b22227c001229a51c48e43ea7b47e95d018bc2be9958093e0f133a2c8e2000920da89640c3f43d23f784aac7bc2d4aec28710c01c4000a9162af09ed01a6527c86112a53706870b487898cc04038bc4b26d40058e52ca65f607898cc04038bc4b24f8002304808b18324f0d44ec001a74f43fd18257210001239fa,
0x91d2406f1c4775ec2893ae3f0d3a211d055ced0b1345000a721f432988881150a11d52aaa77e22c1810500004645c8b14aa9b46b0b10004f8740e8000675bf1f6000a25808e81d00005c8bc4b24f800245490364139a24ab0002814e4c487c7400048a91c71537a60775459d72c25786cb018142f0d3a1f116139312516a50b90e81a292d44ed0b0180c187100048e688ce9dd512a2ceb9612bc864741084430010f9494c0988ed13b1c44f8fb59a,
0x58c244b2cce43854929a1823200122a474735e0a415246c4b536d7b2d89490e8324a23e00024548e68a0014e43e865302620d04408aa798ead495701a6a27e94006f34a3a11cd9a290548b612d0de0011fa7b53280d0c14d1d000122a39b348d8a40e20002d58086f0de00122a480f009cdaaab4736683ac2b16a00122a6d0de8e6cd59d2d81bc0024773c8fdab29900e889132554b2a9e8016e50afc4e9cfda33641ac30e3d0730bd1591f02d4df06f,
0x8eab195713e473668a416c4861bc0023f5324f8d28e827c00123a2244cd5e8032927c00248a6d0f0464dac666fe80c8c80048a8e52159a2d8464002450de4649293e4723e0d940029c5b10fd9a4c41bc0024547efc9272511185489f2604c46d4341151121e1ab2794aac040393e00087e73d9229cc5a002188a04f80024534a3e11fa7ba324653121f764ddd2725140739ec914d4ae8603eb162320003411022a225ab2994f295403b0160a1e2a0805,
0x490774eba891f869d1086f16a22c6ca514dac068c2620d0454448e24f29551f8076ac1bc00247345000a714943e864ed2604c41a0881154f2d4a3a81a55cd44fd0c04b48fc9f356532b19e3a8016a53501a2750a2d40039e4313f4d288116a89966301a00a14010073a7466322554b2d61f8d90398c08f415915e714df1b92442d4002454908e5e2d9a556520a942d1eec292d00048a91cab9da0df2c0a721f4c09883411022a9e5a901a2326891ea19,
0x4bc00122a4711295408ab54b4a322aa7b8cc4952f2389229b46d4f52f6ab4790756e6968002454bd0ac3aa987e45492888c4bc0022dc062dc6ca22298000978a491053116db987580c6c90cc75556978002996e2fc83aa4e4306c90cc75556a60002488771101cc5013500a0225e00091523a4847ea65b887540689d3dc660f09b648bf249c9441908c49a5481ca185566c90ca5a00099ca74b037c0010fba929d2c09f0004c06d501b7f16a00122a47,
0x4c09888ab520346f8fd3511d08e5e2a55022ad4152eb34b14092aa78009691c16c054001245782a516c4b14f804bac001254b50aca9075530a9c0024548e8d12943e0643512897b20e9680024549068a1baaf8008642c2510fe0a8a4aeb2211d42a2ab0ea53ecd5785186962a907784ec4b10f72f6c286202a0009212d1a286f0010c8584a2525759108ea8f5574494bc3a040c2b0eaaac3d2997e48987400034a9ec745195183a00025287c1fc3ab73,
0x6a2069be58c658818818fdafef0ab81696263dc085416149e47426b001490fd06f4c0999a221f34e6921d21987a492082a74d70d21b06f000921e2a557ed4e5fba4f62ced91a3ad1cc901031032910aebfd821ef3fd36d41614f11002791d0a9c001a5248490002482233fd672a35568f80303959aff1783f80083f5b330800e3a00024740469ea5a1f0c2988d143778abae002514aa694a4c38022abc3780048a91d243d80df49102d333fa69d1093e,
0x2bc53135d244c8e8e5843a34ecac001dd3aea2d3580048a91d2406f3baa25459d72c29acd2924af08850f9482a4988710f74da364141a2800524ed30a0d41712786f00091535b2b4c487cd3a021fe9e92ba3876739d27a6b00091523bc54aaa9d10a1f1c5669369482a43648d1a2800525e532b000914d39a44043fc49a7a4ae8e1d9bc949e7687a23d74ac096700f54e00123a484c09990fc1034e6907fa1912695e73a4f4a29002e3ba4f4954fd3df,
0x47eef97830e614b348b0044f2ff1840077f110c4c80048e920a4b7f870949578810230ae0a2550f4dfc0024787e48e1f0812d65b88d37f00091db337e87f4b091c3e4af39d288812a45b88d36600091523a4813307526a570640c43fa514aafde9cc520222067faa8290549558061eeef90323f12cb358730a8cc0108b3084f2ff1fc0076ccd98002474910dca4a51870949578810225492a87a6fc0021a4366de000fc200510d58002454721bc37800,
0x43a45d28bba00091d3121f34e6907fa579ce93d2027a6f87e80d3516fc002921fa132989eda1f34e4921d36f7462640024749026510a1f0c2980d143780093d2895129290224bad5e06953da06a3280df9b7129a954104040221fd5789900091d2437e870949578810230ae0a2550f4bc00024548e920d39a42490e9013df4329813348287ad59b7b660fa2312ba4f4a23982e37f13346d26ad00621fe142557ef3fc98081546aacb594a00c2581aa06,
0x480f251ea5749f39dd2a6059c6d5538784aa9b416bc700091523a2143efb0a4a60344768da8787de9b580a510642308b86a4a4b50b12796a4432c21b978ed62800ff1e8c29e380073c74d94c428d802183358000e79c1a8500f4652aa597e6fc47fc32605401ac1d3399640ac9e815e5dcdc8d137200215c142a4fc80010943cd49499077de00122d2611715128bec0009164a3ba4f50010e9ac4a222ddd00048e7eac6351532dc40d2206a4981011a7,
0x6896a24f1ccf1dfb9b94aa04180878790a5a7e9b900091c1882f90294936ac53726e40058e44afdc0027916a1e0f6a6d602e0e80007b2cca52aacd05af1c000ff1e8c39ac00048a91c191174a49e45a8783da9b5809b95a800122a47a646892023d49e940191170d48616a27916b6383c0e04dac056702d6b09568000f1e8c08350003f5631b8bba00091ddd3f278e7eac6351532dc40d21e440d4928a6074a45d53a5954e001e39a73489e87f893,
0x48a91e995301a83653d43e4da87c459204a2200a496e3b41c90f30a51e3008b3516a40684c8002f2588af9300de000ec1f9afe1a8001792beeac960500009152399e3427d82839672e0a99586f13277535a895165851fb7e54e6949227b44287e8ca604065353535f7741a8a4c0043a6b12888b05400122a473b41a94035837236445a6d60294441ad44f22d4f6b8300f6592aa5959a0c5f9bf18640118106a000040062554b3191f8806604b34022d4,
0xd4e5d013df7329805aa1f90529e995301a83643e1a43bc45a2226d4ae864a48729cea8deea510a876e5aae763e6e40024847e81944a04178001239dd4d6a254595e2c21a837a3f3502b88d0ff4ae266719a216a2290c893732955e981172e2f1180b6602aa10d9b94044220005129293ced0f40b8c284c80048a9813321f90529e1e9e422c368a4958222ff56709037200122d32a603504ca024c09990fca734845a1e9493b4f744c8009c6e685a800,
0x48a91dd726a29d0010e9a28a0e71288891624981925572c93408b97438e65cdab054e981333f654e00101c59b02a9c002473f487da8b520349a800247491491029a7442454291be27c7e93035283e0690235146000299a6ba486e400247133490dca303f0d594428b34e81110c4aa3315671a60a64ea44c8002bc58437b9d0d46a145a9089c2ba198c4404e5986a6072e0710fb993482d42c532a60b3a22a300009145e1a815c1a619c3a6aca41cb32b,
0x1a84c8601786a2539de5122c535d230c0000af1616fc2c40047e248df50f8602bc180002471322f0311244f68850fc873bb490291be132001241a815d29c7e1de51226400248132f60351b90d62f0d40ae40a3f2922893ba1ac00247490588afa93460775448fc34e8862511554e1ad0fa606a480c0d57f4f7199a8a22183340edc760d600122a4729d0010e9a28a0e7128c231122c4930324aae592681172e871ccb9b5601acf237750a80c35800,
0x72e561ccb6f16b4c06a0d92930f936bca4681c9d62567fa1500028b520776920993f41ae27207874808622604ccc350f81c3484921e858866b39cb05472ef24a4b99a362d40e00048e69d10a1f894981a9525a6549a24c4f8a681c002620d61ac0015e6565313235674669e12c271320010fbdb2494ca198b572ce65cb86b0001ad314830c0a2145bd83ba81292207132800af21f7b64929943316ae59ccb970c0001239a73688850fd194cf38e99099,
0x72e044f9aa3550219fa42b2b676884b0a59c2413380048b4c06a0d9292c04ed2d47baa9c0024548e92110a1f4d49808ba024a31290ea061fa524ada6734738c490961a836555d700635b1338008414e1e226d4ce00123a48a48264fc1fa2c21bc2a22143f0a4a4a604051290357f7fe554ad8f53b6c091685849e8c2719a216b0810ca40732a8dcbc300a80029952689313e29a300009162308b0b000122a4734e690922028664693026672c5020843d,
0x38000eea6b5122c45880048a91c2a1dd4d6a24af1610de99c8422143e980288d41b222e9326d49e9450e9493b4388d444a2344807f8f42dcc291a0c0346d451e0194a6150002474908187e8e22b75c0d1d6c80c0c47100048a922719a216a8e6003992b0525e9b9746c769368284ae1452785c6143d07bc4a0a20008427a72ce5e9939916a420002474ce69cd2124404f7c7fa19126981332572810f67395849e94488a400b8a9e718b5114e652abd3,
0x1f480c0d257afed44041e4182b6d855811ea5547100085964a73b064aeea08035a2aab9d1f0e2000921030fdad95c05880048a91d2426243eec8a724e4a3000194e7345141292574b222d19a3c95e32cab8f83ba9b4ed0835136498309940c3f6b657013200123b9e2a457dd414048240133377580556be9e447d4a9630996a2014e781a69c73239c5c2ac7ac97972132001cf5759167adfc899000921028fca48a24ee854000070350541634904c86b,
0x40c40ebf9de2aa56c7b9db6043884909647d00a032ae85a3511e30a2af045e525281032c71000346696be1201c400122a47490775448e243e981a901a6a23e1030fdafe554ad9e417e3fcd1a39af85ec288510009149e97b0a22246a4061fe00122a472c457dd452a472304d1ce348222527a5006422d1e24d2ae7688830a1ea554a537b438bc9994c41f000122a4729d0010e9a28a09392888b8468f0191571f0948ed0cb6022c4a915f48238930352,
0x196a2580ba53661480024749081abfbff2aa56c7a9db27ec082a1a334b141e2d9e235000b7054000920494065461e85828d2929450e854000915241610de3660507c40c9b580a57aff6085b1de346a8cad8920a400124524866814925324c887d012600a200122a470c0071ec1b90d4150d3c4a4422648aa790a34902939637ce5c9f26a7329805a8894aa0455a8e22c457d1ca033473612095549e9401905847893529157134f29750cb03800122a48,
0x921030b1afea35449de16200123a483484913d51a42e7c14624c4a01dc64a6d4fa68d8c24124e888b118a12c869570990009207e40f744a30d2124742254302062835fdd344c28e9310b892000914b115f472500d1a6012449e2aaaeafe85dd31470c0001240521f903c3cba2348e852a8951730f0a3a2c1ecc202900048b4ca980523489e90c9f3a6aa8cb08d40a40010fd264c01d0290542c457dd43b640695cd1d7f12490551a4f16ca34a89de,
0xa4001242068115fe09bff162001241a4248e85d10950c0818a0d7f74d130a3a4c42e180002454914ca98099248502081622b13947bd7f7ff5c06cd412c2ebc4c80048a91d0fbb22bc531272518000c8174e78a09352925747832c370c94da9f4710b19cb4b6954e42beea0a0372294b0010a3e3b6c1973aa35528685631813200122a470a424a995302bc5304cd2680087465c504a29b41927d16238a953706e408029000afea34ef2896026cc270e2,
0x2c48e4d1a4149e9401908b478935291612a232c372000e159e0021d4dabfeaa8ac28139d2ba597509995489a2948f976072132b015c811132000ef1db5d4c0a96ae713200122a474908143c8924aa9885ca1f764539272518000ca73c504a495d1e0cb4da6c4589622beea0a0266580fd8ef21a6382480024548e920292621328147e079512a312a8b90c08850fbb229c93928c0006539e282524ae8f065a6d3622c4b115f750501332c07ec7790d31c,
0xd51a94428bafe7782a22112498aaac0face578b087c11695d288b69893097f85200091523a1f76453928c00065141290cb4db5c0d8d6c124001241a40a83f03cba17449545c8601ec2cd84054001130a3a4c42e18000245a64ebd3d15e2c2864f98d4546150002450a4a2145a900a8690303afa64578b0a7a4327cc6a2a30a400122a474908844909940c3082a25106422d2915119700136d708a06c6b60540014610ea604c45321f8540a800122a47,
0x42e3b8f824c49c94c64a1e60e2b6322b4124d55c18203dadca331fb16200123a4800f6592aa5954c0b675039008aa9668121240002939d178a4cb115f1246902a28c0ee6bd3685200091d242211243f03cc0f512a313148340877a2ad53764998d2a517ec8684900048a91e9909229c57a0021d8a093928a180649350e14a1334a901b706e4980102206fa06ab38920015fd0227b8cc76d448629ab1d93009900087d13a604068094289200091523852,
0x230c053cb5215a122320ee5b6bb2cb008106da5862c600820c0039e4002487102d9d4b1994b9035d33dc89eb2a6564578ee00091d242555560441caaa1c400123a484aefcc092ab5540e45880085a09587092000920d2054510a30350fc0ee24e995304dab153d0e229c5790b8ee3e0931272504a6c7464cb560e989af0ad8c8249aa8692c42c5db24134615000245a62864f99615463507100029cdc0fd95b8b42cc002472bf1f930262404539af15e,
0x343b80028d3bc7b48b3014f2b3acb2db5f039c5f80048a91ca715e8008762824e4a28f01908b49a9486586e1929b4418bf4c528e739404b8c952c9583b67c05604847c8d9403303bcc06c904e60c9e403b6969cb9c01aac1060012391a8561a4a53be520d5459b7047c8dabfad551a2fc2b8653bc7b48b2606029e5670adb2d190772db5f039c5f80048e588afbb623a44d20cd59cd038a52604c476d1321a47cc34418b33f6081b9083000b55469de,
0x81c32d1f1db4349b5760b05462fc002472341a54835517e9611358084c93928a3c9cc5b91b0cb4da2fc0024517e5446cc0a1169b580a513bc556a331c84c2fc0024548e9210e8cb0dc325272514da8f01908b85652926bbe47c8d8edac617e7ec77330434a8c7a8b05d83e1838ac090389a902603ec098500575a9655501217e00123a4815a1387140559c0992c817614049d6aaa1f0000390b06042c000247602d442701a6a43d4002473bc459a8b52,
0x7206ba67b913d6564a98af1f000123a1f8fd29ca711a0d3169b806517e00122a484c520d0fbb28fd29ca72513bc7b60042311739d44c5080e95d2c8fc9472f94d84e4009e5428073fcd545b00049020c7e07981ea252aa621730412c3213bc20c00245a6420d0fa604c48083a52617f0010c9515461f05b25710600122a478a02fcb08d981422c37a6d60293d2891a482562132364acc70ef0bf000915238bf2c457ddb24149e94045ce623a8f0a894a,
0x15a1387127980a09acb259614b6c093ad5541ec0024548e538af40043a32c370c98a0945368321169342b9622bea4e6a88c23a89ac04e6708e0cedb0d0f6810599fb040dc82b80073c3d5809fb15a13a332858c89e602a004aad66750f893a74ce61782b254c688af3741ec0024548ee788d069520d5459b70afe812332816027b48b45a15aa153cc050af191002551242c5aca9b1153aac01db1f1274e99cc2b254c579ba37e3443d92131e15c0039e,
0x114954090008cc56cfd86e00091523a48408778aa95b51e76d1122684d02d28832116934a8c001961b864c504daa69518b00f61a548355158c1c5684e1c49e6028269bf6592cb595cc04a04aaa0240012439e1581207135204c07d8130a162b15adc6b0707316dc733d7030cd1833d22b00024873c589c1cd50f6c1c560481c40998130a162b15adc6b0707316dc733d7030cd1833d21ec0039e9be74da6c730087957340c2ce58cc692b16200123a48,
0x6422e73c504a4966518cb4b09b4ef0571f82e590812000578f38573fca369c057000644c41130ae00122a62aab03c34d672c222d28a1d20efc82700048a91d2408316d03e9353217e9802ba020e8a00092584449a1348484a20c845a4d2a20e6004504353995588c114588090009af0982400048a91c091610de3660508b234c05289de2aaa3e1301200004944a8b0ee3d580c0a09c545a940043a3242445049c1b8f6a853f657e15869430d558c405,
0x13a72e63b9f3f87c9319660ccb05170c36081980044e96d2ce76cb20d2002544b869f3b42b80051e9fd0b05400091520a3935a1480024548e0c8182525609b51ca3446c5202880048a91e414a34412d4d694f4a28d01925209c0012c256a2a128004dd0d55fd442904027f8d4529a9068c150008feab25ba4f832d3ddc257954b3e5dcbd73e7f00e00048a91d2439472a1281501ca40680ceb987a6144291a80a88840906a516a402721f76453928c00,
0x920e00522c4560bd8f73b6171850ac000921189622b0f905a1db2b6c08260f73502740026d58ac043d88b3b68da6d23e13a93d28a41a30588561a899904027c1bae01ec000949cb334560009ce45ec93062ae038e82c613a0023faac4a203045800376e68450002bc5850f917202a49279ac48020c002452b05011c9a57a21ec001db46c68d1f2e7622c0839069000ed2773913a8e81c62794f8e348f4800d29882bcb3516a40eebc00393b5a7c1c,
0x92044027a98955f18ba17400122a39281368d424147c93e738308ff33696ae760c07ec90b90009154428b520f41869dd58a07cd51a9790365278b04981c100309a8d36920a3c47c589651fe3a0b48a3a7141a2d800245490e7a55cac66e3d8abcc90f88e136ac54af2d2a33d002d39dde4da49e9451e0e655cef508b4f6987301a16f59273c5880048a91d241db7a0b15e40d9992948b09d00f2b2956a3e34b3684308f2d22c00056d4e0696080ad,
0x5c9492ba590f80268281169cc300d2e76a2a8ddfa1a62b0490aa1129c3e0002473510419807068cc74068ff000915240870603643ba4f518149001621f0694d423e40c3dd6fb02014b9d2bbb81f000087c105ea7416680a4b2c9404d051f000122bff12858a6d2391ea001228301b293cbd8521a2001240270ee954e03e418600122a39281368d424120093d2bce717e001229a91745891c940a986a1189004ae2e8003ff3502e936b0146c13ea60ba,
0xa251a6340ff3526b2a63563f08e6a5a8b520c34b113e3fc31130951476835262345ac47c2d9c08781ea394ae0b600122a471fe364a88cb4a40ca568110629547f8004da8da6d10849e944295182c4440d4410ae07f9481f83548007fb1d9be00d3e0ff00091d244e512d336b8410434b7d570a52a2b090b8115624400024548e0ca73a524b312c08a647b64200024548e751359cd4f29f05b1aa352d3c7c26d58b3351b1fb9b48f87fce548293c194e7,
0x21f041290605c0cc015a0068c1800024548f44a34c681883e136a369b48f8669404826a1278329ce9492bc4b1f49913321fa589846200048a588529a8820cc2b81fe5207e0d520066b0b43e15182494a1f0cd90949c6680048a91d244e51ee25a66d7060537e0856c4340c9572515bf4605295158485e362bd56284402b5014a00122a471b254465a5206494656d1887d0b55b2000eea307c000353531ab1f846d52d4430956aabc120c4000915240f8,
0x4d67353ca7c3546a5a78b92c41808426d99a8d834a061166a18e4100b6001228d90ee0c043a8c4009c4e81ea2106a17f4e521000087c1059aa1190b3e00c22c840004909b666a3640ccc0d441019600124215422539068cb4db3343023640c3f0d428c8201c1980600009146c8cb0ee0c043a4c51885d0010837a694f510f5ea32c0023e4783fddf1a89cab497f123210001632e03a03fc0024548e92136ccd46c7ed031fe9b4dc0d423e4712c225a35,
0x4789056516c1cc32c00245490180d49aca98774f22365129b41802849e2b2c98fc0c000122a474904046226d58b334302363f658a6d1404822e51f1a849f4b67382e4ae964088091966a87e07c512c55df86000091cee9e46a36480d30669cb9c01aa3676868658001a3324f50c4000921cf26d99a32d1b2069b46a11f10f820b198e1cf3a05bcab9cc0c06a8e01e40c000122a481f81e43e2894aa95cee8109cec4528805988d383000049016c621d4,
0x48ae78091d43bae39d02794f8a2545a15211351cb397a988e51b39a4dae65e41ab49885ca7149422741a7ac739943cf51e039c648840002109b562b0146c67a6d54c0d48f88b92b99a7eda421129c37d06a50592398e81572100004a04f3504ac002482be56c7e84f35045c0024548e921e403005009d2625255a93d0b94e292740841100d4678d0a360f0b10b4a3e11e6948400049057cad8fd17e6a0d0c1017497c8800025832e6d1a510c4200023e,
0x9fea310daad7893e68c87a4cc54a7da024789e96ebe748073dfc2f82c654da70a7152798c819d00091d3cbc84a423cb4d9c9fea327cd194ccbdd0118f000e39d05172f0b10d2a3e31a001243b7a52818c400048e7aaaea794f8f210aa5231c23cbc00048ae526a38e74145d08b9672f5311ca367349b5cc9ab22e4f4b31ea27e5c80024876f43d032c776c598001ceabad3c9f800a23438e71d569e4f40024873c5890350e3c132a2b1d5398d3c8b800,
0x6008b4ce9a8343041ccc1672e635ca99d00091d2439e3107a8c6b9534e6d9cbb99a0863ce999d3405a44790c4a4de91a3b67cf0ac3d3f84aad380299d0009227f9a22a567abc027340a31e09a000091d240f70f4aac4a961344f9d3d37a4044313353931cc28821a2000e78e7bfe78c6880024548ee78a93b69f694a1f4f96f40c847a667ce93cc720239efe12021b2c654da72f85ba29c549e63206800024548e921cf3c80609312924f11e5a6ce18e,
0x2180693343d35b3fe7ca3476c5b83d104a72c288200048a91ca7c0120e9492883235a001c73a0a2e8456223e47a694443e06f4f7c413626121e0351a1346001244e333d36aa638e74145d1f22d79eb11812a304c954d14770d55fd819f1344000d057f3bca25f20bf2c4688001f43ee57cd000033a5d4ad92c33a0012419d9c667a6d54c772e39d05170d48f916bcf516c356253eac0c098198e04c7c50e2adae0919e455d4f2674002454728d9cd26d,
0x34e491cbb993566207b9eaa085ecd7aa3556254d9be74f4e9d0130aa726d80039e39ef18021b30009161682e61493c2e1af00091523a4873c68dca9a7248e5c443994f26acc40787d07a946504acce29c59d320873dfc1632a675ac1b8c23c0f4be1d273e6b83d25597e014fab5097401107aa38c8ab0a582e69c1144e251218b94839ae0009152395276d3ed262526f485c1924f4810e97c2d1148270a29ae00091d242c47ce241d0a7a6f4584fd202,
0x478520a00c53502b6969b60009415705c0b4584d700048a91d1cb9a784560a45784686952903249e9468c1077a89e4ce8123a8688002482b4551bd2193b48f5201612e4fc1ca9a772ce5c7b3996046ae8ca8c61c0e1dc2ce01c67400248588b18162a355a038133022e400122b9e210568aa21f432768b919d3448e51b39a4dac01169ae2c435d2a9b671ce3dd0517422e29c5ac447c8f4d28884f2f81e5bdf3f4731b13470f0f30e03b121000124395,
0x4686ad2625242e0c9289a23a87753ca7c512f510a94e422279a796539cf347eac56020ddf4908000e78ad154a2e865089da2e48f4d11650fe9984f1d3a7459a875154030f8491a20009f1a789e13c0009ea6d344edce71d569e68800248402819461a24f8d3d62a1539c0dd3f51557c7ea1f0756886880039e3aaf2e8a9cc87cd2c491a200068a7199e9b46d8351552b02fca0241512a30d42509b28f2a714a33c00145a903ba568aa219422769869ae,
0x31c6e4d5a58a1813945a9061b1386101f58630800248a2a599033c519eed9569b9000920ea1dd4f29f144a8b42a688d599e36d43a8ad0f40cf15db4f84aa858081656028da64ac73a06d80024573c780e71e169f0610894e41ab3e4e1981b29b51b148af08d0dea4c42e6d80050c3b06880024548e9203c0fd58ac04a93b61280dd2625206494484be939c785a7bd6422538cf00048a91d241a9358420cf3949a8e39d039672f5311cb9a2b0521ccd78,
0x2b45d53f08843e8446ba796f4955e59cc6a001cdb3ff1fb279b13df36c001239a13bcf8d459c0034f7dba1b6000915cf3949a8e39d0396a40308ac2364db324e81b63c0784c917b398364ad175422755a78c2000916873d52cc5ee85be71b2f0cad27e422f7cdb00073c6d8ad154a2e844ed0c279674ce61bb37f438dc8c20007569d1bf0006acd129061ad1c0ea513751de9d1bb0014392c1fe96aed961ab787d0b4dd0004f29f04f34f42a73a873d5,
0x48e568aa51743e844e91a83431dea326d2f0520b2a3411e948e900048a91d2439e3968d8f526d31ab103c47747ca30d28711109e5e59cc3ccd40d19aa93c71cdc15276d3eceb22d4a4de9a3b090648e00d96159a3dacb3083a4000ed1a334600122a4773c520ddd78468730d2a527960c93ca517a872c00236346c01169a3000920a43c240cf067db463760011b1ea4dab10d1a3e37a68c00245490e78ac16246c9b6649d03d4b10bda3e470365e19a5,
0xf27cc0039e3e13ddfd9d62e87c00024873c74cba1e638a7c151804366f7c3ca7aa647c00024585a3512bc3a5f0660221f0000915241582c53291b1ea4dac00bd8d71108e06a07c506e8551aab7be80a9cae706ac286b80071ce80db1b60015fe94988350686081fe9e897d2c2903ee6892c95b9ce13127bb83a400122a4736c748ea2793d68d936cc91b2f20e81614a4b106b23e55a6944308811e5a4db00048a91ca41cb4686a1293d4064944f5800,
0x2d81f02e25749f39c6100048a91d1c8c23a46d9ca81272d480ad1543b487cd39a42488646b843290f091a4974a53ec1908f4a2595ea4776f468648be84da10c0024548e9211b1ea4dac00219214714c83c895878aacb60864685a52908f08600123d1b31c23c862526f4f209080033867c90904000915cf4771106853cbe80f0a25465662087c0f41e29ef60dc538b7f0e308f03d3e601151c2d1a895e1d2f808810cc0043000921efb504f401699255,
0x3fd4b4d44102805491e24c49c941299073f859436a1e796731a3a2161a055570394ccd147a20242ace99bd1f0509b4db000036b180a01355c884002484f29f1e444e42a9b68fc9140adf10f00073cf2e0b9e643a000f50d73b67f0000adad47a86b9f8000769869b636c002bf9fea5b520d41f3000e78f21de1ae2b6969a82805211e25002f53de5c173cc6d80023eabab293cbd01ae00122b95025480ad1543b487d869a73484910cbac35c5010ba3c,
0xf8b14d50383baa24f98004af39d27a514833be72a5f835040db00048a9045fa4f5120c02cac5184001241552b68f96310f35139696a0640690508a6649e5783ca5d7ec8685880048aa2d481f33fc844b115f2b4904fd9d43ba93db6a79061245368b00001a945a90184e39d01b63a87753ca7c35513841d7f3fd1aaa41a8106001239de1602b4b2bd23fd1a9369a8923040a010c2a42c441b7c10600122a47490e78ad154a2e87d089f33bc6d8d51f8,
0x9d0b2965bd0173270088091626a9b907c0345e9a71cc16200123b9e3ba791ef351726069c934e08a730cd1563d22c40024548e922bf8b036c7cca024135093d2852d40c0ca73a3c42257e953a849a964ad266134750a52794f88f86103042ab1513011012b01160b158c6a8eea8997cd441980c034aa5a700e006c305800073c740e796f30675822b928da8b00047f5607d11300048b4acac4e547c6a2082563ee8b52aa599d739df81d0a2e93cabcc9,
0x2c5394d4410836c7045ae7604c401338c07e9548f03e32677e26cbf0f6001241de3da3094487b2c53947e1c39346a83d800162560b14e547c76cff1a858cb114802c21f244ad9de3e6568aa21f3d45ed171c03ee8b52aceb16200122a470e41f18130a01d64951a4f4a2055a881a0dade8a790945c001cf1d43da9f0b9c9d422649a79cc3e600122a47490e78a024135093d2852d40c0ca73a3c4234a926a524ae964ad4e43a85293ca7c47c76c61215,
0x1a88f945d36546ff5efae70e4c003d80071ce3dd038a7162c03d8c32b45528ba1f327328aa87b00077944a8b17e560b123e3b67a9ffac65885ecd402c922ef9171c045af9275a55326001241d44f22c4ef1ed184a24ac1621fa76cf98c3350b1580865256d20e02111f85786180048a55666cc9060364f524f2f69045880073c2c5f81d0a2e73d3ca7c9925bd0aa6d58a730c1b4f428844af07b516f402c9db2aa1ec0024873cf44eb22c47c76c3d8b9,
0x48229927a505960c91e23e49a5290e0a30009e53e19342b47cf980048a91dd84de06470c0026d588f491f193000920ea1dd4f29f1448d142cb141b8c32b653c4a2184a09041c25756f39cb9800424869a42ae3f68f12a0c3000921cf1e43c1060c91cc106750eea794f8d3d448d142a8456295e29c5cc7e20d99142d678941429d6728b0000568baa113aad3c4180048a20c3db95024e5a9015a2a87690f9a73484910cbac820500ba97b4ac560ef238,
0x4984380bbc859c8f99bb3a05028c00245490e39d01d03f864cfc2798d4874d41e4820500d50f666ece81407b000e50f0b8e7407410e9934f210c001080874be6d07b729351c73a072d4805181d3c91dcec1ce43aa2da79dd4225680e80073c95a51a243867e63528b52142cee9fe2b45528ba1f422769efb0d3e6f2ce63473f6074a6a4f4309040b81535cb0d70c4e03a00122a4773c2c12b4a34485ccad5172ea844e1d2da16f7cf9bcb398d4051962,
0x91cfd9f76a258920a3149ec18109080011dcec28b5212d03d9a9358790eec8a2a88f4583941461ec0038e7407410eaca4f2f405800072a2d5cb39773228c002452032451c26d2ae10c3db95024e5a9015a3c87f4ed30d6002c2354971466a13c9407905492623c0f600123d6d4ee8fa51d602486a10e29a0c82148716931ca8c472e74a4d11e423359c05d27a509ce8f12b96c1f42c0002454911aa4b9a815d040a00f667acf8a90089ce8f16f24f,
0x35353116be49d69545b00048a750f6a792f73305d0d909ec045b000490e7a6a1e13c1060eab96a40e5d3cb9932622880c9151c3447e2c5a163d445000490e78ad95547d328ed8123a8e39c7ba04f29f04ecd43c2780e8cc88ace5a90397588730eeb9946cd3d4488a2023447e275a17395208a15962740024816c18116b026000992a89d3546a5888f6202274002453c877544b0521133458d6e7900c0141ac2f6ab527a5779e3984ead01163a91609d,
0x6539c1823c4cc9352cac51340e513011012b00fc1aa0f2aad2ea1a3f0001239dd7b0a265f3510660300d2a969cb9c01b0c3f0000ad1542ea4b0f980048ae51ca812afe6da9015a2a8a38519019228e136828512a305b09d0b256caa9752582e8003b12f62d800245280904d412449e942a710e0608f0a52ce47c274002450f6274ef28916ce51ca81217f481471e41465ed1c07b000915c73a01142fcb11587fe8f8d40b62a8a38f51d02f6b111c236,
0x3a5396a61a83ee8b675a5545800122a392809045fd4c35094144a8c4635391e0c5294c1916a2c0009e4611d29ca6a2080674ad2f827a0b000914ad9553f68f8f99d44f29f09005f3ba6a8d49013f01f0bd92000091523a895172f9a8b4805006936ac546c0e1278329ce9352c85f02089804b4e006c3116ae74aca8d0d05f000480d49ac23e480002452027e0b14e576282cd415721e1f0d511f240b809000048a91d24239280904d424f4a14b503203,
0x47a9e40ba1c5c2f2c320850d073161b470648495d864000914fda399d270d170009b6edcfd8004584c4ac4e52b67cd2c2123f6750eeb48262002a639a2e60012290145858a72a589464c4aa28e16c8e0988002e64c49880048a91d1ca414ac93d280329ce0b91e24d4a495d0e14a5768f8fdce851c750eea794f817d1600048b5fcdb42d24082cea3f02a8a39161019228e136ac416c0a11f140482a30d4250a9c8f0a51200006a4d61da47a8b0b1158,
0x2d88c40016c4f08eded2505ceee11600049095d854e749e9000ba7859c814871a726200122a4885a0b8d7b0a49e9e00ba0559c69c8712000091480cc93a04b40915a51c8e0b6233498ab51d8853482e80024845c749034d4356e583d8000f68b85d4d472d481cbb992e6404320640002e8fcc6a5206a0ff140a562e8000ba2402e80024548ee79ca4d471ce81cb22c263394fca58516a41ec4a39687f8fe95a2a9244a91d03b55e11e2c4326c3528253,
0x6328b402a460e2950e83f02a89e4eebc85129481402422099a01064000e780915a2a8a38ed2434625ed3ca4035e93c89124a09040e7bc6b10ced2a00048a91d2432d662c5ce81da25a048ad28e4629e498a2c85aaad0d14f2068713324d06c0c927a4600095d854e7a0c93d1da402d88b0002454904c5448280f095d3bb3d9ce02102bda4a2b7e802e798566dfc42b69c4c40039e2404c51624049e4489250439ef1ac4131000914183c849e9312023b,
0x2905491b26d6328b4d58f70f55052aa46728744f0b8e740440f02794f8714183c8462945292ad58ea39491dd5121e12e32d62e95006001626d3d0b21229e9180007104856d330754b8000ed1af16c660389ce996c5c073e64a8000d2c100f6f213c910024568aa28e3b490d1ebe700a95038b3162e4c5230003a8fc0aa28e7ce90c8800048e9495688f9fe53c3d80048a9203252f4735e0a415247c8d96226d0f6744d0a0612c3dc3d5414aa2e8d49ac,
0x9a8785c73a072c780d59c58309513c9d43a66fd2a0004909518ca364e4f51072f6980b3c1621655a099811da2ae610552540009212a1542ae750eea401cc9f144bee58a974138784e4ab52e23665a9500025447af9d202c64e46600720e770b3d2b8444a800122a4851cfb8ea1dd4f8a252ea7246c9b4140270f095d56a5c626c5c062541ee588e713f7cc038032cd4a80025aa1641cb1d1b1585ec594389ce0580383c31787cc0652a5d0009152439e,
0x9a8695e151e3b69b58ca2d2209e53e03079022128a525b495047bd029e8c4ec28e0c01800039672e97c0024734af0a8f08f3b6c65169104f29f0849695b4f40ec4ca0c0950003941469180024548e921232344a40c927a51b26950d09a5a44f0a8f08f4dac66ce22d512a30ee95a2a8a38ed24347af9d203633a02d9029fd3f469c76b2021c9748480c2d26384359e0d93e55207a68aaa802314012d2436000490b380bb2c1ee1e8902ad4ba001cf394,
0x47a814fe9b434ea42ce10e11c76144a5d31c220d900048a920a415246c9b6649ea4a8e51ca81234ae59474107ce8e13c0ba40a1e8da0ba0009152439e71ce80e806c4a87698022d220f9cd5a794f8a383d3c818821c6c9dd0f6a24d28783c04fce29ca33132c070494c0c4d0b2122d29500004d11658c22a6000091524520355351029a593d0413c2771b2950001db6008b4883e74f2a38621a27b0a543600048a91cd49ac7341b0f239948ce39d025f,
0x41c596602164ba001cf25d9a8784f0396a41060e29ab37a359394d75ec83a602c742c0b1568d21b66106b00048a8d88826d588b1d3ca7c9928f5071da4a8a39802891ac21c6c8d10f09559f19839cc4c084cb1760300708b978115a71632ce41c869ca1ac00122a47490695e151ea4468447a6db39325449ea3a0950d52054f08e06ca8e4ba000ed1dd600a3916be74a800122a47490e51ca81234af0a8f522a40568aa28e11e9b4ed1ea4706c93c0b6,
0x92eed92908f1ac68500d9c5181b0002489cb1dc571690f2219568d600091523b8e7401b0ac1484689486b1d88eea2cb2cb419c23d1c49134a55d84cd43b548036000490e785d4d43c2781cb5208306f4d5a01518fbabb8fc9225516223d1ac000e59a1174001242364db324f51d00d82ea901aa9a83d8d0d417821b0001da6008b5f39ab7dcf045d00048a91ddb8602022e91a25206493d289b271ce806b25d46c9b6649ea3a01b0300002b0f0939477,
0x6328b4e02054e67412a3e7512a3a660d6000560f5c774f2874d900048a91d2439e1ace39d01b29a8784f03968306ad033c12c4ed9f71ce4a4d181902b49e9458ba4098455ced23d588b180702c604ab4130d600091d241a5342819e096276ca305d25246c23d36d9c36400122a47490e50091a5342568aa28e40cf051e95276ca312903211edad27a51b385a520463212814d3b3421c0e1670d6000915239010d8e51ca81234b480aa28e4712445b26d,
0x472180361d2729351cb52072e138d5a06783455db28c7dd0fa1682e4aec39279102c2405d981d0009206b3b3b1455c7b110000915245774703d8ab8d6001395cca582e6404271582907e51a20e516f625a1549227416384e0009151b1104da9e53e4c9060f210b1d009cb1d5ba0e0505494492d4a81380024548e920361a9358e686b59349e0ca73a524b28d1db14840c7dd1b1ab4da918181104f21b0002481ad394f239948c97dc73a09a8694d9236,
0x922081f9468ed8f58f73cece59405c3d600123a52b3823cfc8004905483d8f7790ce53c85cabaca0f580048a921cca463c92292fb0d9a8f0aa326d632c251686c0e2588ad87a1ef678d926f400cd81425767339c2e24f0d8001229d07ceb123123e0506952bc1021e1ee73b3d59af2004279364000d41c0820d593b86c000f04304d472a686a355c4e6924e823d5881900039672e6adcc86000074a874d4782e59cb9ab73213800245490074324da,
0x2e69d27d63360001241a524825a012ab4cc869d6d6349e8b00024873c95e73a4f4a21700bcc44bb3de801e23b8d58ca9b04929e0779a512c8b0d80009be9711f1a582021887b3d01001d66ae469c6cc014644ba001622ce00a03da725c00094956a5c4a8001241eb3b4740f53e7acd188ad827365678d900048a91d241644de800f5a9c66c3dcb13b63ce948c883248093cf580048a920138284af39d279eb34ab7ebc23e2a4b107bbf06729f0551eb,
0x61a934011e72b6ca2081a55be8f84b402434b1133005048bfd1655f9eefe8f11dc2fa00800350a0a0195422c001400010020015e11a1a54987e631501476544f280048a921cf1520f43dd2ab3605095d9cce749e3a92680234ab7d1f2c400a73eafb4e89c9e4e997d2a67940100048f040fc88f67af20b4a7910c43c0400759ab91fc1b3004d3a32002000915241da3d4c36b33092c456c3d0f74ab6792a3c84f26c2168288c48f51641021e9dd67200,
0x5161383206c004e526a1e171ce80e6b960c0e29c5d3a3c074e0c1c54f29f1c644e23c0e8b2a7242c0080024546c9b58c83079093d28a4c58e0e90733d09a2ee314f6480cf81d00048a920138283f29552a257170bfc5d9605fa7bc5d80048a920a92310f43dd24c624aa95100028612bfced1646722a96680e984f99a703b0741082096a07400122a47490e79e11a1a8c9b58ca2d3646c0b226f40069c859e52a41e87ba5566c0a12bb399ce93c2e0ea,
0x67243c6eacd5902a8b500073d05cde9e945a5f5801da2d400122a480d85483d0bb8c40a12bce749e5a986b090b8950a88c90d8000ed9da3d65a8002458828e1261514762ec0024548f5e11a1a5498948fc8328c493c2706c0009152439e729350f09d171ce81cb5205894e8eba3e3a6a20dea79060f2127a4c4a413924c6240009c14254612768b20dd322ce47b8640008ed2015109c000a416515a9c9ca21641d3001d00073c6a4d639a4d675e9a288,
0x544a643f0b838d86aab3b40580a1645a03a87180048a91d2416a72aebdcb450af08f84b569588790f39ea4855c4919252b65923131e804238140054cc9492b90379008e73a794a2b7c4014c87e7e955b4443401987b2854aaa6b25055ca0040080071ce80b516a000914b13b63cf599291913b4374b217d0009152407a1ee5a9292ad4a90b5849da2c89bc6ea006725a80024573cf2220a79493189f81d34000a16225747d39cd296a3ce7a8ad964,
0x510a30d102866a2380026f4935c68388000091c091d44d6e393c9aa7901dd2928c11e1c0b4b090b668832000490005e0a06a2c588a94d472b3ece6b4600200122bb70748d9368010247506ca6b39a9e6901aa06021e6a1230d8645002845fd040008000c8006901aa72a48ce686c4009bd3b9d0820b10d2a3e00200124346a823dcb11529f61b00024548e920eba88516a40be87a1ee954008bb0d918a8d0284af39d27a511c6201292ad11c214b4001,
0x4d69e4d50fc512a30011237826c5368d906021d3c2fe82000800064342778010000040068a0124d6736901aa9a8748f68ce2b06ee3b9a100200122a364da3643b991513278ef0ce000004323949a8e5a901ab4d675d440ce1d543aa926f4935c4e83e7002000f0c8aa17594750002b0520b283a4695492926f492338ed235612338002473a4686a31a84db040470642905951a08f4a4190001db6008b4320e33ae792b29c00c8000d508040038c00245,
0x7826a0479692ca43c3200048e0e96f88f21e5a432000a69534010000031a0013949a8e5a9026b3af4d137a49510768e8064485595f39c0074f0400800358e691e860588f051b03a0c8000e90023526b1cd26b3af4d231a6f492a2145d4647ac65621d072a919cb060782f08d800200091524002a6918d37a49a8c191212382a275ced288612f0438a772c54883d16c4a88cc01000491480d53951ec742a0ac4782f093ba3e820694a880048a920091d4,
0x7161911f0679cb36e3bbff2c4190001a882019d44a8b0ee1a936ac56031e09584a3b67b64e9c5718478b54a50d254508867000c758c0702d400173c2f60477e26bf197e954a88002b135a3ba0b36c19000245472004010123a89adc73a039a9e53e34fa406a8d4a15423350a71d241a190f68ce2b06ee3b9a100200122a4846c33936c681f80c0438d9110a30d42fe7823380024548ee7aa326d0ee0c1e40871b2a31292c7400740e7af530660454864,
0xb61aa4bbd02a4b151e3c849816c0015b2c416e0d85b0015fcdb52b4b07f8fba904b21aa7395b49e131dc06700091523a480ce90527a5006539c17030478935292574b33367407c8d481a954e42b61a42fa263f007c08809828c55a75058bc32508aff6e40682f8003b62e42d80945b41586069000915244e599b5a83b83079036544a8c49e9310023c2a4b487bb025ceee1853bf594741de2710ce0029a0123a89adc73a039a9e53e0c269e6a8d4b8a,
0x8c6926208f666ece81405f00091c091d44d6e38e6a794f8d3cd51a90b6556b6d4f7a45943546a4daa2145a9089cf40d42000e07f80b41028043036aff2a496da71f147879d8e24c49c9415700c896f995305f0d2eb41b2660b60012bb3a9ce0183933c00a0396686900085508d1829cdc87622102606e7f1d01febd47305f0009151f05f351040a00673b616e66877060f20438d95189310023c2a4b483495b21f5257a9d00b6001bc1e741a5b034800,
0x3c8a2d869c06848b581b0060409843a7505095da1ce749e05eb13c84a4ab46e8d42d021c0041b3e25884380048a920d49aca98ee5a01d745aa2186b1960409834b4205095da1ce70b893c3480049080137a771ed06da086900091caad6d2ca5203546a92e79eada3c510a2cd417f498940e806940017d249a9359530ed23d3e214d152c6606ab00705f00091dcf1aa380768f8853454c3581aac02f53e0b9d33cc78ca99597262bdc906900091524200,
0x4915746ba7999a741e42529fa374a90f766cce4140c20009152427510e6a8eb9e4516c346155d1ae9e4e83c82c89312923c1ba5487bb366720a04380048a920ad9621eec0916b3d184741632c4a920b11aa9c04e0a156a5779139d3ca4f9a4308002452c8cd81425767339c6ea4f4a405de4279ac5348610004902e4351621ef50669a00ae221c00245351040348871721a8ad90f58c74137c68401545463354ea0a0348005115945c80048a920d51d7,
0x61a5a5518c11f4011a206900019c2fb959c7480eb9e4914a2145a901726d27283aad08f82f80071ce3dd005f0be002bfce535019e080670009202fa3e3b61a672887353531dca2d6043dcb1152aba8f13cccd498f202f80049021e080c21721a8ad9624343dd810d93a0fc137ccd401504438004906a8eb9e4516c36b021c5346386116212c3dd810d93a0fc064ccd184001632c401c0b1518d90009152433604e0a155b3905c3756fad515432400245,
0x5889e51f23d3a6554b29bf8d495a85a1c2549357783202e93c2d00048a91d240640b75342fa4128093d281a806539c1723c49a9492ba590b51a9034e42aa56dd423e4cc02434a499d0e56bb0090011a2a9069000914d4d4c9c6ee4eba2d340734c7288aa0a8d528f1435415a00090509f190007012001240adad55b91f28c8c41a4d49aca98ee4eba3b45aa41803021ee098b5c680b49d955a9a0b40027444c46b105caa43588c02345204ee75d0e29a,
0x4ab39d27a510c817586d5a3541c17f9f167ac68348089e6b34078870009e53e34f018f980700659a1a400248322d0d9d0f60c8001229dbabac345ca799aaf41a1ac505017c003949a8e5a9054c3aea200e8eaa1a16c0046aa5a56d47a1203a001cf5108cc9fd2539442ce39d027ca7474c0480073c07400d2f9b4025ca4d471ce81cb520a989acebd34a9aa2c2d22eada76cf09d13c08fa0ba79594f400080048a91dcf0694de924e81da46a64d868b9,
0xbe0012439d9ca81a539552b6a3d01a66184e39c79cd3a0305c538b6ced75621aa9622442a9d725950545a906135601225049a94aabac8430871198a879424400395aec3080039e71ce3dd01cd3a0e29c5b6558830a589d30aac0aa092c8e62e478c173ae758c718c36e509140c15148ac608008d1570648001221c9620c20003c1000f1493288c72c44504149a89167030400245491434d44a394ea74354973cea21512380be5fce82354da0a013a57,
0x9622108716511e8892929d7900a13ca573a705e739e64a254cac88121a5357da0910e0002f9a935875d231da47a47d442903a0c35631fe5880b02d88773b396a995b51e1762ea4fa98bd02f80048a922869a894729e6aa9d05009d2baad9cef2127a790b9574320870013500e85b0c0e682d80048b2891c05f7293500ed20a1a75c752880be00122891a1a6a251ca753a1aa4b9e705095e73a4f0bed0c320b93b617c002451847342f8872ca3ac6f24d,
0x612190001daa14c34124d54ccd0c3a087000921ca4d43c2e39d0396a40182859753b45ccec21d2028d5442790f29b584bc84a4ab4120744cc17c000c98c69bd2485f9b421e6a01da41434eb9da3c816c5cd0b0b6000d2c8294e1aa354973cea2043ca2122e56ba52010e001229cd3a0b111e9bd3e2bfc38556354944ed4b553a0a12b8532ca63aaed44aa91ae4489100091c29ca910c7d24605300091523b9e3526b051a3d71ce3dd01d058ce29c5ac4,
0x37a3043cd561048f52aa515892d402a9d67a0a12b8684f3139e434e55b57c42ade0d000122a48946a74140274ae95673a4f4a221c32395368e5a9020567a76986b0061205e6209100a3043427989cf21a72adabe2156f064000021fc2de69c1a03400073c304f110418200122b9e38878cf319c2f45d06c0c1000b111e9a45b2438042cd122001c73a03a019032000490790f51aa64e3da6ab3a10e0010ea7979094956887354c9c3a4d54cc190121db,
0xc8a24d49dd0be001241aa7b077544c881f64548a1c20d0001240791ecfd92785d130c28320003d44c1052710be0000485b2b45514705f8d4554ad9f30b60028685f35129cec497510a2d480643526b0519da3c88f45805f00091523a482028e11aa6d0c93683438e7407416223d104790f5125354c9cb2a051ec23d113374a40a1e42575c339c0ba4f0c8001241bd43a7c53cb5b648f201385355a5a4430820009152439572d480ed1e43fa2b980309,
0x39899a39c6e73e21cbc9150d06a4eea896a2069c3c6f02120580bc87893f46aaba0be00123a480d077544b511f8068413870d0000961304149c44380048a8e248c6f2ae5e9369d03b51c265b0001e2080024873c6a83c8fc4aafd94481049e7702e89836f3c5c64bf8e27d507ae72b8c2cf706800017cec28b3bb480d4cd4202e7655b5b0be0012439e94e554ada8f3b7322331a8962d94d2a039ca818e61264cd1cc2f9793247a4b795625e574340fc,
0x9e4bbc48800024750410008f31ec4a2890e00028a26b024752901aa3527353ccd48f817c5e062526588d286890713a3dc7d0be000ef4a08fa1a000248a1a6a1ac9ed3bd1f9002891f81dd36ac56032904984f9466f42f8000b6048ea38e71ee813cb8a71617ce6a6ba406a8d4cd48cd1adb2c833b11a8f3c975106a1ada000e12ac3baff79cb14f8ca31266f42d80048a91d2439e0bf20a86bd9a2139696a06a54076355134cb2c4d29556cb13901926,
0x49120a86bd9a214b672a06a5457d36203424998d29260e0208ad15451c03dca924a407685190192221444b00556a8dfb2e749e0d42e89861403c0024573ce39c7ba07e0f2dc538b3a6731aeb67806d4462859122769869d6726e49c611e1bac8cf784701e6b18da3d1b4b11630d805b6140780048a92080c910c89b5803201b409c6c25550403d15af301e0000384098711c9b83f30a374003c805f3f55d0d8000920d51a9203245029020c8b102aa3d,
0x9e6b0e00930e0002663e409e9564086800091651cb59b49467388c7c45626605900091d2439e0c4ffcafa932c44012bce749e190341a54f64984a52d90e80d33059024208f6b8e71ee813cac52f2730178fc324954d51e33d8045c99532b2e48f483f9e4aa0178002b4551470590b2001ca1d57413203200073c1a0d2a7b24c2502ec874069982cb8e740740e60912e8790f61920b200124395249480871da146c2a488857e29b555bc406ab382c800,
0x60ac8c73a551b2039681f71c83ad4094f7cc1184480048a9206d08c4dac0631a4f9226a4d61e4b26814e03e217a1c0002484f2461278559b422136b018c7244279a9358792c99c040a1540024549135473ac5594368140277908f52aa5255a6b080c910d0154d51c03c8154002481ec1d1852660aa09250855000f90fba740d000122a48024208f6a790b2a80341712b07408c24f0e036813cda4aa39d6523d3592443ba743807dc2c8004dab1580c91,
0x4df18d47028060f951c09149f368bd85d01e00122a483511f82c95a2a8a3820395a40180f21da1462b9f29019228e07b4da4da5ee6a8286141000038e740741c538b0aa1c26d4a35361002000048a560f517b4706a4d623d480b116324f10939ea63e20aa00122a4873c155e59d3398758384da9aa22480c914da0a013a550d0246629b767e01dc635023c101084c330a4dc20000490790ed1c06143d8488003526b2a61da47af89634e717a93d28c81,
0x7da2501bc9157e6b24789308000122a481b41f562a579ce93c739a59a8849cb5206987741bb017d20bc00245490568aa28e05e5886d07d1aa9b631a5792282a739a9358cbcbca4f3f4814feb44b14a410902434b40126a1a99c39e792a358a1cebd024000805f428c4db18e489a9358768fd23d688848d2a1a128b42790d00e6a8d812e705e0002d85f01f1de86d108d403c0024549003cef2895160bc203949a8784eab96a4018285a792e6405028fc,
0xba3683ea6d58a95e73a4f4a239cd2cd43c0e5a9041837a77473593512c04ab8fc91e7682f88969e7383215f0ba001f52cf00c02845889000a4d4c9ce0e2804fea4b922c5c34b126041cc2f80073c588a94c639d350f034f72d4820c1dd5121e16289437a24c2da990ba39927ce7b24c582e8002c2cf8fece74f093de0c8f0ba0010921641cb3c2c9981402a8c505b00027c549890b200124482a1af66882064ca80d330241049e417d117829b562a8c,
0x4db4441200048a91c6ea7ba229b631c913fa6b197d9319493d290321ba00122b943aa784e727c69e31648238358374001613fb18d3c3e818a001228da0fa9b631a5792339cd49ac49e7f6c98980009144c0da0489b4d4c91048001cf1622a4261ca1d53c2739c73a03a09f1a79e00b62600027b9fb4446526d65f2444c00048a9206d07d4db18d2bc913f539cd632f49f64cfea056e3628388644f71553302404800122a4873c048411ed71ce813ca7c,
0x740e5a902794f8e29c59e03ba7160c15a2a8a39c61da23c1246d07d4da95e48ce765ec6d2887198804006456398d3da74bc0841041f83e30e090002450928582ea354709b4bd93d0b6848a78490006b11eac458c0b156bc865e1c4bd95892045c2e8004909c87bb020926b11eaca58cefc0731661539ddc24f09200122a482028d51c26d67c6613c3c806011102aad59ac804280e39412530049000174ad15451c09149a991305486ed203533511aa7b,
0x3b48f6c9cc417b0e944a8c4aa1c4208493a069c0612d288c4802b4e0453ddfd9e23ac5d00600073c73ce61562a65c099022000921cf50067673c2ea794f8b1484916018efc3db0a0443dd8914a00a40da72aa0060300024773c01dfc1d369c58ca991a3aca06c1a143de9b82e80058c210163125b0ab46c8e71c82056814f1d61240039e728754f0b8e7407419d9e0324b18e60840d2c482080048a921cf0241fa8183d2895189ed2ab949a8754f0b8e,
0x9e54884a519cf6498b041000921cb5203baa247e95221294673d9262c088002454903683e88c4da95d27a5196a030090823dae39c7a7958ae29c590993608ac98e61ca55ce80419a8e5a901dd3b4a25808fd12617d9a00c00092258841352775ec2891fa24e3f29929b344fea014968f64aad8082002488cf1a4a7df72a0556774ed2011c2c04248bd082000d61bd9222f54fb013ba0880024873c551470988c7245482993526b197b1b7663f50307a,
0xd200122a483a00142f9014713d53c2ad40a214d385f0006b11e85f0e2cc58b9312403315685f000e799d97b4806bd27912a0873ec43c60be0012426d8c7244d49ac65e7691e85d3a0e51cab960be3f50307a512a31392550e27a87bb3b2f6c092000549f39c8931634f4100fbdfb109e42e8008fca66ab1fd49f64c2f800490b184202c2b052139071194819569729f3559f9a6649e0d82e8001047b53c8884da104ee9a953f24424800490a25808fd,
0x490e78ad15451d18e489a9358cbced1fa47a329b99622b0db80d02140c7a8423062f6b19201123a074402d045b8d4d409cf5cf0b9a71cc2ac54c2c9ec0ba00122a47490124ad15451c176888781109c944a8c4f27a8ea85f8fca662fa5206493c3496118a9e1029aa09200122a384806b0348004901ea4f0f74aa769810b40be1a4d623d588b184205f0009152439e2028e27a97b67c9e03daad9ce81442a5164069c83807010e39d02cd796444e634e,
0x24208f6b8e71ee813ca7c58ae29c58593546a4dc07c09ec558081f0180012439e3baa2545b01b243f41b83809e0423f1bd19424c6f85b96217900adc0bea484289850e2a1b50593305e8f3059000e782c89f1527b0b38590007e8feb71130000500aa6a6a1cfd0850012442fb170be001f6cc1b1e178e80850bc000a4b330bcfc5a8aab0ac178001da47ac196300e10a001cf1e039d0602db4f0b60016e05f3b48f576b810be000ab94915417c00247,
0x9449c4c8a6d1ed5042480049086129a1c5351655726607217400514a22250412c509200122c82092734185141049e4278886029b562bbf0b2a7e5aa519ce95d8a87c06000122ca246a8e2341823232782c80048a91d2446694e819e095268c430839692ca9451055d53f3e93cca20609b41800049003080c6694e87502bc14f2a307e4633f2f20248003426ae6a39604800122a4704803024a2044528e5a94f49c944194e705c935292574b23313685d,
0x40cf05463ee0bc9b4200400009fd2500942c2093e05f000588a905f0ba83a602162d25962ca7f4241cd333c161cd2dd69ce49eaca738400000302000c00091d2446640cf04b1152518fb82f05f0ba695102222d2214002965327742485f000914145414af39d278692205842f00048a91d36c639227f4d632fb2632927a5206412400248a406a8d4cd472a48dc73a03700c13d9a540cf04a928c092405f6c911ac9b6a0830000915240490baa7e7d238,
0x9842dc2f394424e39d01cd688d3ce9bf037f45627040493189ab1fd3f4530833880469b439d8959a0209c31b6724e80680048a920118270281cec4acd58c4e19c9da274c34d601527838926ab31bc08c0030958804c0a2ab02800034840080001239a58ce176671cd24842c831642d0f282f000728848e6b4469efc0203093b4886261473588ec200000e712ec49ac58c8f537b396ac100000300809acebd34012a21e083000092006085729351cb05f,
0x24209c738f6a8e29c59dd9626e0438a8000915290de2d31646aa669f208c0024501b480d51a99a8e54919cd37008d4f8408cca3d00b0e7e6281292ad1bc354b480d00092220c4c1ec2800050994427c0026d8c74244280048b4506d0824da9e562ca289639d001a57e61ec848400009225a9a54f7339034854027c5a30232d2fa2430230009146ac5d04600122a47490e79359d7a680254428b52081900d538aaa4caf955ab29986acc49f2bfc0680b,
0x609f04f2152d2594c712c1500000695a42203d008304f82790a96931c9f90500d000e78e9bcb37e73132b4b4060c00015f2aa7cc0780048e208eea794f8a2d4b3c842d2d51226d2cadd43981a61ce1d0080d0009152400fa5e0901807d4af39d27a5101a030118aa150e526a05f740e5a9020640354e2aa932be554f9a12104775a6279990f228aac5603120080377d2ae02e80c000922330a840c2a00028c61cfb4880692c22a800201a8057caa9f3,
0x5567e82b51f3580bc002652be7380a80048e921cf0823ba9e53e2c5512a2d80a1506e39c0abf34aa042899e03c27160c1bd126398ab96105ed840d351a542d0af94d39c426189ca1128442699494c84031a6053cf700800048a80c6ab775568645a00047b2356314e0588655582f0008062aa938fc57e6402f02a001240230be8180e80d0d255cb09d03b42a0413d74f29f10b3c82d25962ca6d424d1039c4b604c28d601547a364068002b403d08a01,
0x9ce93d28d1801a3693680ba20780f09d58309f10a81069e844a720d59e2845598a016001cf1cc39d1580800048a91d2439e40c040ad154a2e8469682f40315549c7e2be999a22240c8354fd179a2a0a53f3877c0854814c489c9f2601d3796299071d659b60c16beb4aac1c0880b08e7bd5c9c2394378781225d002c0024548e922489aca850f50ca3d5d23781496e4aaaad07011072b2559a1805200122a48518fcc1827c58ad3d0a83702a80c6ab44,
0x3ba9e53e21502aa582ea2442c8382d9bd2d25968a82258ac041b82902a001e43c44983410bac72927401100049144562b011280dc0aa03052784e702237ad3c49a1191a5380a800904fa4148003c2738deb4f126845bb822000e79328153c0785a7c1837a844a720d1beb3d2849c1cc6600a800490e7a8805f3c0784eac180209e53e34f42a844ad15e29c77506a8959e3f43c49c2c4549629988ee16c4a494532088de9fd800a180680048ae783ea57,
0x2126e12884f9cec1d2b803a51249028f250e0a400245490a214623f1f8588a9161a506891c0d44aefcdc2aad9ce94440cc671319411000491209ecd1034a819e09525181743b89458a05400002024209c738f39ae29c5b4f96284406800729351c73a072d48005a6b00402c0024873c02c06a06783394b1152518054ad154a2e2a108d11060b153ca7c69e2784a03742a730e709b8ae0a55f97459ed11808383f47712ba7eb061103497a01600124082,
0x92014c6640d516a01b805200122a481b49b562c911ce6965a9090531f8a6b9d0e28067f9b853213c5bb019192580f2876f881414800490e785e2060f48fe4f11637095544b4c29413ddf874918131a98292e2648391ec614c20ac95315e764db82900091d2439e9324317137c7783d985589610b34111602ac764591b7052001cf0441526dcee1d92c60880024702a089e0c664f622136c910522f11fc9e6989c90122250e054002482c4549ce871,
0x96a881114fd4a2da8654e7b2495e5cb0601cb3017a1414e5814891b46e709970fe02a001cf16d3348309c9ec65c0bc002450fa4612ba4f4a20a4148008ccd529682d0009152439e1b47b562b018900dc738bd34ab8cde9098fc73d0cc3c29aab8b70d5066aad51bf37e23cac4aaa59a0281480048a6a8d492302a1f52bce749e944168297b3442908150009152428c61c8fc7e0772c25e5368d473a1cc391b83083785f24d54a3ac5b9a529ada08482d,
0x2c4e76630882129b562a4e4a2380194e705d5592ba590600cc1c00309e0b4018004906a8d4a05a500e0000333546a4918330007e9a435377e881dd83300147d748300006f4e2a197182e15191e3ea7c8cb1762964a01680073cc05839dc006e4e3fb927187d4f903c2b800c001bd38a865c62a33ea7c95e2632968e81480048a91d2439e1049e53e34f42a7300a9dd512d211f82d0f0b15808371286964147e09e7b5ce9bd87824ca49d03b40a420952,
0x77e0b4c91c70e2e4dc938c23d2fd09a233172a0cd9ee286c1ce484d006001240163b4e4de839271847a5fa1344662e541ff76a718a19c12823d0b0b0a1f20b4001aa35248c0b00048a9200187d1b495d36ac59ce93d288e734b1f884cb573a5354c8d502c7a89814a2c2378182053fa6a80180073c058dc1c709e771808160007680b1bd09e13180c8c77e5298507302c001228164fc0c11e8de58c528878160007f4fd16b6910f00b01600091523952,
0x40d4b407d3f402759a5d4368ce4e2ca03218e4932b5329a694f51e63f4174bf186066d150a98c4fc4290a02d542c011582d0001fc4d24d0660004951f35886493a3d546709630f3b120b40039e4f29f1a7a153991b8ba39f007199b452d406999a202d258828b287f4a4f2136830006000c707f49a9484d3c834a9b4184ff3f46e02648c05a00124003905440d2a064ca80da6078128b1401800490e78f60031788183d23f4f695544a8c698220ee2c5,
0x48a3681cd10a067a82380048a0ae411ea3c811c6d039a060ac002454909b4209fa7bed11a9a0344e1d53903c118a652887a47f01956ad810252881b799228f4d604700091523a7ea3e0c0d603211e8651ea512945c8408410007e8feb446a6585019304e40f0002484f66950352d0729b415a0a3f4d4c1580048a91d3f51f0606b0192254328f527bd9526b186c8693d480416312604585463463e2fc415b075e20ac002451b54441c80048e921cf466,
0xf48fc81a554ccd14038344e5260399bd80c259a9aab3f4f824724f0320d98501900091523a480fa475278560326f5854985b00d01aaab06800123c7e532431a346118e081be04d000e745e52d8fc9ec1680002c7681682b42a136969e4a200ac0024809a9ecd2a060c68a419a9368a806a184d000db1aba27a86a4d00863000914758de49a15800247491208f504d40d1f900d4368cd5c8604d00091d40a224e44d8b09348fca64860c768d18426800,
0xfe9b5620da1108f4d61bd5c28e29ecf52dc9307004d0000d4422c60fe001228731b540c3a8004da1043980048ae78fd34468ed4ceb3cc0ea7f556b2252e8dd191500c600122a47490888479034a4998318da23a9b41824f06c7e82b2d86a61343ac8c098134002454e52601b26d5881353f23d3588e27a8630007e9efb536f21d51ec0637a1340008458c0d5efb799228f4d60360009fa8fa3d3580d40024749085540a2211e9356421b3592446784d,
0xa846b04a00031803c2683909a001a23534062340027e09a1340000f31d05c9480f00091523a484da0c01ad1f064b18d624f058864348d92c2c08132f16167bd7c8dc11abf02680048ee7a884664f6064c604d8fc798449fa68ed4ceb220726a65c91fd2c265c210a74b2a05a54e721808127b7c0d20640024548e9f83a87f4dab106d0888be8f4a924c4a46b1708e006423d1c2fa39093ccc0e911200122a480f48fd2a80709aa050a0a70c69f83ac98,
0x404815331612061f0a525710339d2884d0009146d50306800123a4873c85426d108cc9ed40a2211e9356421b12833c3948c098d4db25893cc431631c768cde8eb0f28c222027a904cd24c0c07a47f2792aaab4e404c1a0180009210353f12c26c8107e1351052904d00091d2439e3b40650353f3ace4dc908d3f41350a89613669419b57a8606900b5d03200123c7e40350da335721826c0024734a0cdabd43034805c389a000999a2c55a8625800491,
0x2800123b9e3cc710cb9c539826da310c20e669288a708b1fdfb4437e28f5812e701e0012439e71ce3dd038a7172c508a1f02a5528b8033a6f2ce63500560b40c9aa3526e00c18c028818078394db47d012056965e50080300091523a4873d4423327b09b1f8f31c73aca2145a9068e1c43f51f4fd4b844a6d4701e40d8da8be050cc25285a0ba7f88f4aeb35b602202800122a484048153316132e3c91c0c670c1f8002454901ea4f0344da33e8faad,
0x39950da33516e641d104ff4a2a8e7388c7ec0fc1f3167e207d812791b2038e9a3d598615c18a213852c07800490558a992e2ba3edbb24445ee0d2c84203000122a4773c8884790c4a4d18409cc4a254e7388c3a6c593cd9203e054002474fc8f5620d90fe105890394446380a00048a91d2439e7be80902a6687a5ac079742ee050c722211ea59291dc1033dd289d39ce2313cb1603e03c0039e3d8710e29d34f242528ce77ec965f8842604e0c6ca3d,
0x3d8798ba021000e308f0140280013f07547a1fd6201b00091d241fa4050e9028144cd0f4b5818032df0102996e28800a00048e06883b0d4a20840c80048a8f434d3c588b186ca4f108231892ed9e4060000730fe05400245490e78fd3df404815a8b734cc8827fc3d5473e4b583f07c20528ce7118c593901f21e9e5632cc3a68f4c2b83144270a58140009152439e40d4663f28c0287e9efa0287481407a663d078a1ecf7b065adc538b7184780a818,
0x8e364b2b1244403c002474907e90143a40a821334395b0060481af9f20500d81e6e2535b9819040df00a0004901e881bf62949444081b0009152447e2b01e83ed396140500024801f1980da028748153343d0300523f3a70f54e5fb30a4a23dc484b5624364078004900840a07a47e40e9cbf65125b927a5175a425fa814000914b581e0294106a07c9f295c40ce74a20500038a7160500a00048e8887910c532a21be37ab180780f00073d60cf11c5,
0x586991afa08ba5519b303200122a47030586994940d25b927d1c0649480c00048a9207b095878aacb742d05c6bd8524f4a25ec0b9091b4b393682c030001241ea246e68042060311f80400048a91d2446608e9b574ad306423d27a512941a484cb52c2b79892721ec1f585257010c040bace0580395180800091523d1951805174ad306423d27a512ca528849071026740c00048a922a08281ec95cb0ce70d293c0a00048e03cf51270289f839a3d,
0x14e2a4c80190009541580505600122a474901e87ba55604014158952c20643483249e0640024573d0f155bca85a0b86630a49e9452901720f0456734e058fe184d049ee7c0f102b00091d2408f218948100224023ca332668be3d03d30203206c4a81b000a300a0220009b41802000091523a480f48fc8191a4aaaad44a6600b0b4171af0e8d392badea08ba6af81b00091523a488fc5d43d23f512060479034cc3d18101912aaacd78742f6ba46d018,
0x49006c478f22069494601e2d62040a2514da0600a00048a91cc716e0320c80c2524da3300d80049e9443490920ede80c80048a920173f65460980230203000122a47490e793f23d0100600d98e04206536820a3e0ca822d349ee29c59cf3a61a5c61615bc4787b0956050f01e96e2f9470522d128a2700400048a91d2439e0440e43c0da06822038a815129e40cc5f2a49312903249e9443484e20ebe07b0956040ac3c831a0873dfc1d369c54cb19e6,
0x61402a16aaa55a36e822d139e1101d946014001cf26d92341169b8a71673ce9b8c2c64781e8a92f8600520110007a8919272ca529cd1091029e407c7e20ede8cea3d5dc03c0024840c1e8a0aee55a584481af01e00123a4801e020fd3df4050e902a6687a050f520887319823a6d03093d288690b825e5ab0d4aec29890264aa015b042b0224261237a11e069b9808000915240148fc5d43d1037ec5b927a510d242440b804f33e5fc0d4a0805000247,
0xc400c0024548e0210da4d4a60c847a1749e9465a80f0140513d3a18741704bb0a120044b90810100012423da783647b30202800122a480151f8ba87a47ea240a23d0d34f2b017b1ec1f58500a0009e9d0d1b70080a1d5047f14e44ba79614424088140000283485c12e9e9d0b0a404998088810333e4b4cff0140012414a2d63dc088004905861d2de1ece848130247a99a2c821014a05aba0618ea640500048ae78088220f03694496cac020476b16,
0x1e00253a1d01c0010ca3d1b202c000f90d295d27ce70140012421593e408b08f96143206034a01000122b95368918d20604320180427a7bf0e86a2a3008c018107200800122a474914c91c49112a1e536c3c5560b8430744a2998810081029484798e8eef940400048a5b0a68da8cd29e4b8080000193d23d922b100300048af7e1d07c1a895d51ce700c93d6685c01cc298007200c0000580d006e5409396a40568aa1da43e490d39a49048640439d,
0x4529d0ea7c6d08544304c31d2300200048e77a3ba895171f9f101b42a9f8fd351034de84404f6020880024773c9f1e5be1398d45b206d098a05d51f7036001228154701a4d624f47a02e7388c588b1983084b24560ef458160054002482c206136c911286b00a80b3f4f68feb0252009a2c255690c040381500091c0a4772f0874b2a7911ef2129018000914ba97b1b405000245490f7c7a3020109f8051610166b03a51f0f2ab536bc84f20386d4f5,
0x6a00980024548e5606d08c4da94648d1f7c085484a7c294f8436b51044001cf0824f2d3ce60153da03c0780048e92253b5b0d41dc7e44e4dab1648bd06f876c8616502a001cf1de8ee22144992602b14f604f12654cde9e99365600780073c79002012104775c73a04f29f144a8b3b0f7a3f4a7110c0562c9a09e844e034f126730de992936560edc74008001cf15a2a887ced004728e39d02113c0041a79d501c0100000471ce828ba11a9403ce0015,
0x1a9ae6a52001a0012439e0086a1ca4d43c2e39d0520a167800800f104775a7a894223f0af00400056841a118ee875a780f00091523a4873c012901aa353351cab8e71ee81c538b96287d08d4a40403caa0183d408a334a72ca1aa4b90c44423d4ea5243cf2ce63470ca53440a519ce95c7c8282c20808121593e010001de8ee088110000309f90aa7c01c77a3b8228fc0980c00048a8e2488184da0600039e7c09f8442154dac053e0d3796954e6007,
0x4560940039e024209c738f7409e5c538b0560100c4da9460b258a1f422d3ea51cc04aa3cec28b3ba6a8d481502a00122a4873c77a3b9ed51264a3f1ec2a67a4b8958231355278e758af20140274aaab412b0a3b46a8d487404a0007a0253801a012800490e7a6a1e13c1482858103bad3d44a111f85781600073c098f00220211ddffb4f2bea4d0902b0012c416a1104c0000e85f0440012439e351350f09e0a4142c081dd69ea25088fc2bc06000002,
0x97894403be308c528038004908087a0086049f80580a3585843a0300f20c4040004906a8d4a020e80c08b03104e1e536b7c9220c80025555a01de43010620014185592244d6224f47a39d70830000921cf2794f8d3d0a9cc8dc5d1cf8258ee7b22b192a94ee4f21aa4041d28fd2e4da1e5e42ad04a0012439e51ea74ec1ce517528ee0253546a501074a3f4b936879790ab412800490e4ced3927a0e316291e04e9565fa134472a0cc9ee428c0d4a326,
0xad3805000490e78e21e33cc67cce1741f61d8bba6d7432440500073c73ce995332a7980400073ce39c7ba0a2e845c538b00e6a0f09e001e0400380048a91d2439e946095e59d33986fda854a00e03947a9d772790f51d8354595a3a021e81d08600850602a489614dab103c82847ace970cd506ec295581300e0012444e0109b413bc855a0200051f9228562f37ca8e020002473bd1dd44a8b8fcf85b23510da068191e43b4020e03e209806e73baa,
0x2086b90b81a7f00169853231cd708600400091523a487423d83c8959228f68eb024aaaacc700505c43127b4e02f1392e00500091524279705139e801f9228e29946058a9458043a0f3310142de4aa95eaf80569c0680024548e77a3ba895171f80727a7427ea1d3510f83500d2577badf08b01300091648a38a649b4bd8289aa2440700048a92147a9d3b0a2d4830d35c85c050084f2e0a273d003f2451c5328c0b1528b008741e6620285bc9552bd5f,
0x9200080c01a00c0250d7b34410352d4ca8480315a024e39c7b8a7160980080043e844028060014bc120030060000a95a2a887c0200571ce3d08b8a7160b4158223aa01000394248e743100500091dcf0049b401dca39534e690924e372d4810cca33c87680301351ea74051d83c4a2d4830d
]
private def chunks_0_2 : List Nat := c_0_2_0
private def exp_0_2 : List (Nat × (Nat × Nat)) := [
(1429,0x0,0x1070),
(1399,0x0,0x20000000000008008800000000000000000),
(792,0x1000000000000000404000000004000400,0x400000000000000040000000000000000),
(1433,0x8000000000000808000000000000,0x20000000000008080800020100000000000),
(1437,0x800000020000000,0x20000000008008080800000000000000000),
(874,0x800000000000000,0x20000000008008080800000100080000000),
(738,0x200000022000000c000000000000000,0x44000000c0000000000000000000005000),
(238,0x200000000000000,0x1000000000880a00000000000000000),
(755,0x0,0x8000000000000080800040020000000000),
(1425,0x100000,0x48000000400000),
(752,0x20000000800000000080800000828000000,0x400000004040000000000001010),
(256,0x1000000400040000000000000000000000,0x400000000000000000),
(293,0x20000000800080000000000000000000000,0x8000000000800000000),
(173,0xc0000c00000000000000,0x800040000000000000000),
(306,0x1000000000000000400000000004000000,0x400000400000000044000000000002000),
(283,0x1000000400040000000400000000000000,0x400000000000404044000000000000000),
(574,0x20000000000000000000800000000000000,0x800000080000000100000000000),
(443,0x21002000400080000000c00000000000000,0x404c0c84000000004100000),
(515,0x28000000000000000000800000000000000,0x80000000000100000),
(74,0x800000000,0x4000400404008000000000000),
(652,0x8000000480000000800000000000000000,0x40000408400040000000000000),
(742,0x400000000,0x8000000000c08),
(421,0x80000000000000000000000,0x24000000080000888080000080000000000),
(890,0x80000000800000000000000,0x20000000080000888080000080000000000),
(924,0x20000000000000000000800000000000000,0x80080080000000000000000),
(1061,0xc0000000000000000000000000000,0x10000000004800c00400001000001000000),
(1162,0x2000000000000000e00000000000000,0x4400000000e00000000000000000000000),
(1231,0x80000800000000800000000000000,0x10000008000000800000000000000000000),
(1246,0x80080000000000000000000000,0x8800000000200000000000012),
(97,0x20000000000080000000000000000000000,0x880080008000000000000),
(726,0x11000008400080080000000000000040000,0x400000800040840484020000000000000),
(931,0x1800000000000000000000000000040000,0x2000000000000000404000000000000000),
(319,0x800000000000000,0x20000008000000800000008000000000000),
(1039,0x800000000000000,0x30000000000000800000008000000000000),
(1041,0x10000000080080000800000000000000000,0x40044000400000000001000000),
(809,0x8800000000000000,0x20000008000080800080000000000000000),
(1045,0x14000000000000000008800000000000000,0x80000080000000000000000),
(96,0x400040400000000080c00000000000000,0x1800000000000480c00000000000000000),
(314,0x40000,0x2000004000400404044000000000000000),
(436,0x20000000080000000080000000000100000,0x880000000080000000000),
(501,0xc0c00000000000000,0x0),
(280,0x4000044000080818000000100000,0x2000000000000080c00020180000000000),
(317,0x400040000000040004000000000000000,0x1000000000000400000008000000000000),
(445,0x400040004000000004000000000000000,0x1000000000000400000000000000000000),
(663,0x2402040000008040004c00000028000000,0x180000080c000080800020080000000000),
(605,0x20000000000000000080000000001880000,0x80800020880000000000),
(601,0x2008000040000000000000000000000,0x20000000004008800c00022000000000000),
(746,0x400048000000040004000000020000000,0x20000000000000088800020080000000000),
(231,0xa000080400040000080c50041820000000,0x24000000808800880800020820000046018),
(291,0xc00000c00000000000000,0x0),
(618,0x0,0x400000040040000040000000000000000),
(853,0x0,0x800000000040040040000000000000000),
(869,0x22400008400044000084c00080800080000,0x50000040040008c4840028800000000008),
(894,0x400040400004000004000000000000000,0x80040008c0800021000000000000),
(751,0x400040400004000404000000000000000,0x4400880800021000000000000),
(1003,0xc00004000000000000000000000,0x1000004000000c00c00020000000000000),
(1006,0x20000000800000000000008000000000000,0x80008800000001000000000000),
(1009,0xc0000c000000000000000000000,0x800000020000000000000),
(953,0x20000000808000000080000000000100000,0x800000004000000040020000000020000),
(723,0x44000000040000,0x31100000001008),
(79,0xc000c0000000000000000000000,0x4044400000000000000000000000),
(105,0x800000000000000,0x80000080000000000020000),
(110,0xc000c0000000000000000000000,0x4004000000000000000000000000),
(180,0x400c00000000000000,0x100000000000000000000000000000000000000000000),
(187,0x20000000000000000000800000000000000,0x800000080080000000000000000),
(617,0x10000000100000,0x1800000004000400040000000000020000),
(106,0x400000400000000000c20000000000000,0x400000000010000000040000000c0000000000000000),
(518,0x400000400000040000c100000000a0000,0x1800000004000000040020000000000000),
(87,0x400040000000000000000000000000000,0x800004004000400000060000000000000),
(559,0x400040400000040000408000000080000,0x1800000004000480440020080000000000),
(152,0x28000000000080000000800000000000000,0x8008800088080000000000000000),
(178,0x20000c0404080000040000000000200000,0x8000000040000000080000000000000000),
(145,0x20000000000,0x8000c000000),
(225,0x10828000100,0x20008000000000),
(237,0x8000000080000,0x4000000880000800080020000000020000),
(109,0x20000000080080000000800000000000000,0x80000000000080000),
(71,0xc0000000000000000000000000000,0x10000000004000c00400001000001000000),
(17,0x400000000000000,0x40000000000000000000000000),
(27,0x700000000000000000000000008810,0x1000040400000000000000017708000000200000),
(41,0x4000000000000000000800000000000000,0x80000084408000000000000),
(73,0x14000000000000000008020000000000000,0x0),
(80,0x4000080000000000008000000000008000,0x20000000000000000000050000000000000),
(81,0x8000000000000000,0x20000008000000000000000004000000000),
(83,0x28000000080080000000000000000000000,0x800000000000080),
(86,0x700000010000000020000000000010,0x1000040400000000000000007708000000000000),
(101,0x0,0x1000040000000040000000004700000000000000),
(138,0x8800,0x18000000001000),
(171,0x20000000c004000c000400000000000,0x240000000000000040c0000004000000000),
(172,0x8000000080800000000800000000000000,0x20000000000000000000008000000000000),
(190,0x4800000000000000,0x20000008080000000000008100000000000),
(208,0x20000000c0000008000000000000000,0x20000000040000000400010000010000000),
(244,0x80000004000000000000000,0x24000000080000080080000101000000000),
(247,0x400000400000000000000000000000000,0x1800000040040000400008000010000000),
(164,0x400008480080000804800000410040000,0x21000000848800088080608000000000000),
(204,0x400008480080000804800000410040000,0x21800000048840008480608000000000000),
(254,0x800000000000404000004000400000000,0x400000000000000000400000000000000),
(195,0xc0000008000000000000000,0x24400000040800000400010000010000000),
(202,0x2000000004000000000000000000014,0x2000000004080000c000000004100000000),
(278,0x80400c0000000000000000000008,0x400000000800080800e00000000000000),
(316,0x8000000000000000000000000008,0x80080080800800000010000000),
(318,0x2000080000000000000000000000008,0x4400000000880000000c00000000000000),
(357,0x4000008000000000000000000004000004,0x20000000000000080800800000000000000),
(391,0x4000008000000000000800000000000000,0x20000000000000080800000000000000000),
(396,0xc0000000000800000004000000,0x25400000000c80000800400000010000000),
(398,0x20000c0000000000c00000000000010,0x10000000040008c0800008000010000000),
(415,0x80000000000000000000000,0x8000000000000000008000000000002800),
(428,0x80008000000080000000000880000,0x80800800002000000000000),
(430,0x40000040000,0x4000000004040008000008000000),
(434,0x28000000,0x200000010000c04),
(429,0x40000000000000900000000,0x4040000000000600000),
(157,0x18,0x80000080000000800000000000000),
(413,0x48000000000008000000000100010,0x21400000080080080800c10100000000000),
(417,0x8000000000000000000000000000,0x80000880000000000020000),
(440,0x4000008000000000000000000000000004,0x28000000004400080c00800000000000000),
(441,0x4000008000000080008040000000000000,0x20000000000000000880009000000200000),
(446,0x400060000000000000000000000000,0x4400000000000000000e00000000000010),
(442,0x8000800000000800000000000002,0x20000000000080080800000000000000000),
(458,0x408000840000000800000000000000,0x20400000000080080800600000000000000),
(418,0x40040400004800000000000004,0x25400000084c80000840400000000000000),
(465,0x4000008000000000000800000000000000,0x20000000000000000800008000000000000),
(259,0x20200000000000000,0x400000000040400000000000000000),
(288,0x20020000c0040400000400000000000000,0x1000000000080800c00000000010000000),
(214,0x2000080000000000000000000060004,0x24400000000880008000400000000000000),
(507,0x80000000000000000000020004,0x24400000000c80008080400000000000000),
(540,0x2400080040000000000000000000000,0x4400000000080000000600000000000010),
(544,0x100000004,0x80000002c0000),
(437,0x4000000000000000000800400000000000,0x28000000000000008080008000000000000),
(176,0x80000000800c0000000800000000000010,0x24400000040000008400010000000000000),
(194,0x4000080000000000000000002000100010,0x30000000008000008080800000000000000),
(402,0x4000004,0x20000000000000008000010000000000000),
(450,0xc000000000000800800000000000000000,0x20000000000000008000000000000000000),
(66,0x80040000000000000004000000,0x24400000000480008000800000000000000),
(162,0x404c00000000000000,0xc0000000000000000),
(175,0x2000080040000000000000400060000,0x4400000000480000000400000000000000),
(263,0x80000000000000000140400,0x28000000008000008088000000000002000),
(137,0x10004000000c0000004000000000000000,0x24400000080000008080e00100000000000),
(156,0xc00001000000000,0x28000008004400008000008020010000000),
(181,0xc0000c0000000000000000000000,0x400400000000000000000000000),
(498,0xc00c0000000000000000000000,0x8800000000000000000000000),
(370,0x40c000000000000000,0x100000000000000000000000000040000000000000000),
(506,0xc000008000000000000000000000000000,0x20000000000000008000000000000000000),
(557,0xc000000000000000000000000000000000,0x20000000000000008000008000000000000),
(560,0x2008000008000000000000000000000,0x2000000000000004000010000010000000),
(122,0x8000000000000021000000,0x880800000000000000000),
(581,0x404400000000000000,0xc0000000000000000),
(185,0x408000840000080800000000000000,0x20400000000080000800600000000000000),
(95,0x100000000000000000000000080004000000000000000,0x40000000000000000000000000040000000000000000),
(504,0x1000000,0x880800008100010000000),
(595,0x80000000000000000021000000,0x80800000020002000000),
(57,0x8000008080800000000000000000000000,0x20400000000000000000008000000000000),
(77,0x400000000000000000000000000,0x2000000000000004000000004100000000),
(186,0x400000000000000000000000000,0x2000000000000004400000000000000000),
(107,0x8000000000000800020000000002,0x20000000000800080800000000010000000),
(127,0x1800000040000000048800000000040000,0x20400000000800000800000000000000000),
(141,0x10000008000000080000000020000000000,0x880000000010000000),
(226,0x100000004000000004c800000000040000,0x20400000000840000800000020000000000),
(233,0x10000000c0000080004000000000020000,0x400000000044000000000400004c0c00020000000000),
(1,0x40000000000000000000000000,0x1000000000040000000000000000000000),
(205,0x2008000000000044800000000000000,0x240000000c0840040c00010000000000000),
(184,0x1000000040000000000000000000060000,0x40040400000000000000000),
(216,0xc00000004,0x8000000000400),
(102,0x4000008080000000000800000000000000,0x20000000000000008080008000000000000),
(89,0x10004000c000000080c000000000020000,0x400000000284000000000400084c0e00000000100000),
(8,0x280000000c0000000000000000000000000,0x400000000000000000000000000000000),
(28,0x20000000080000000000000000000000000,0x8000000000000080080800000000000000),
(200,0x10000000c0000000004000000000000000,0x8c00000000040000080000000000000000),
(193,0x10000000c0000000000c00000000000000,0x8400008000040000400000000000000000),
(82,0x880000000000000000000000000,0x8000080000000800808008000000004000),
(192,0x2004040040000000e00000000000000,0x44000000000800404c0000000010000000),
(134,0x1000000000000000000000000000000000,0x800200800c800000000000000000000000),
(129,0x0,0x400000040000000000000000000000010),
(215,0x4000000800000000800800000000000000,0x10000000000000000000030000010000000),
(99,0xc0000000000000000000000,0x14400000088000000000800000000000000),
(111,0x1000000040040080004000000000100000,0x6400008880000800880000100000000000),
(144,0x8000c000400000400000,0x44000004004000000c0000000000000000),
(104,0x4000000000000000,0x2000004000000000000000004000000000),
(90,0x2408000000000000000000000000010,0x14400000000088000000e00000000000080),
(151,0x20000000808000000080000000000000000,0x800000404000000040000000000000000),
(35,0x80084000000000000000,0x0),
(88,0x10020080000000000c4800000000000000,0x2000000080040000c00000000004000000),
(92,0x20000000080000000000000000000000000,0x10000000000008088000000000000000000),
(72,0x1000000040040000004000000010000000,0x2000000000088000840000000000200000),
(94,0x28000000080000000000000000000000000,0x400000000000000000800000000000000),
(93,0x200000000c0000800080800000000020000,0x18400008000840080800003000000000000),
(63,0x1000000000000000000800400000000000,0x24000080800400c0c00001004000000000),
(132,0x21002000040000000044800000010000000,0x2000000000000000000000000000000000),
(158,0x21002000040000000044800000000000000,0x2000000000000000400000000004000000),
(159,0x0,0x2000000000000040400000040001000000),
(34,0x20000000080000000000000000001000000,0x8000000080800000000000000000),
(169,0x1000000000040000004000420000000000,0x4000004000),
(15,0x1000000040000000000000000000000,0x4400000000000000000e00000000000002),
(46,0x24e0000024000000000000012000000,0x4000000080008000800200000001000001),
(40,0x740000000000800c000002008000000,0x41008000004000000000000000100002000),
(55,0x2000800000000044000000000000000,0x800000000000080800000400000000000),
(21,0x44000000000000000,0x2000000000080800000000000000000),
(50,0x0,0x80000000088800000800000000000),
(56,0x0,0x8000000080000080800000000010000000),
(59,0x30000000000840000080800000000000008,0x802000004000080040000000000200000),
(70,0x20000000000000000000800000000000000,0x402000080400080800000000010000000),
(85,0x0,0x88000000008800000004000000000),
(52,0x800040040000000004000000000000000,0x400000000000000404000000),
(53,0x4004004000000400090000000000c,0x4c00800840000000004000000),
(98,0x2010040020000000008480000002000000a,0x1000041c00000004020080840700000000002010),
(126,0x800040040000000004000000000000004,0xc00800800000000004000000),
(140,0x20000000000000000080800000000080008,0x8000000000000080000000000000000000),
(147,0x40000004000000000000004,0x3000040000400000000400000004000000),
(149,0x800000000082,0x8000000000000080000000000000000000),
(51,0x8000000000800000000800000000000000,0x80000000800000000010000000),
(32,0x200004004000008e000000000000000,0x4400000080080080840000000000000000),
(29,0x22000000c40040400080000000000000000,0x800080000080880040000800000000000),
(31,0x800040040000000000000000090000000,0x0),
(24,0x40040400004040000000000000,0x4080088800000000000000000000),
(16,0x208040000c000000000000000000000,0x80000000040000000000),
(10,0x4,0x3000000004400004000008000000000400),
(19,0x20040400c0000000000000000000000,0x800000000010000000),
(14,0x2400040040000000000000000000002,0x5400000000000000080e00000000000000),
(12,0x20000000000000000004000000000000000,0x1400000000040000000000000000000000),
(23,0x40880004000000000000010,0x5400000040000000000600000000000000),
(33,0x20000000080000000000000000000000000,0x400000000000080080800000000000000),
(37,0x20000000000000000000800000000000000,0x1000041000000000000080080708000000000000),
(43,0x40080004000000000000010,0x5400000040000000000e00000000000000),
(7,0x24000c0000000000000000000000000,0x4000000000080000000200000000000014),
(13,0x20000000c008000c400000000000000,0x74000000004008084c0000100000000000),
(4,0x20000000000000400000400000000000000,0x80080008000000000000),
(0,0x4000000000000000,0x400000000000000000008000000000000)
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem chk_0_2 : blockCheck 11 11 2047 127 1341 71 0x100000000012dda000000000001bc000000000000d810400400000000410000010410410000566020000076664006066464600202000000206600426464401118000144b90ca0020000020800000008000800820803b30010000339310b0008003010000000080000332003333223a104d0012009c88e07040004000000000040000104000001c40199180011c000000018119000880000001800119991808182022001132844600000000000000000000000000000000000003400020000000020340000200020000202003000000000000010002221003000000250000404b24220030800c0333a1b9ec984004140360738841001004663a0000000006440063b210000000030022030c508000000000000000000430c0c2c18000400080110220000800ecdecefe80c20020822ccccccffe0830020800ecddccddf0e38e38cbbbbfbe4202a22a000000e30e28a28a08a3313b33bb31512101c758428d14f3473451c51042001fddfdddd9b9e000000000000000000804000000400820800800020000020000020000020010000000000000000000000000020000080000c20c20e20c30004c30e2080007b33b33bb333bbbb3bb33931311030393b33b33311b6302000203bbbb89139b6780246333323003b33332333b3b33333327b10333333003113b19a08cc4c44dfaff3dfff3f8d7fff0 0x1fffffbffc833f3afffffffdfff787bef90fdfcfb6ff7bfb6fdf15f77ec0ff7df57ffdfd14785fc3f6ff9bbfca79df313d025e2ef4623990aea36fcfff579ec4751eb6cb68a7527fbdaffff79f1eb3fca67ebdd587eb61ea9fffeed F_0 known_0_2 chunks_0_2 exp_0_2 = true := by decide +kernel
private def known_0_3 : List (Nat × Nat) := known_0_2 ++ exp_0_2.map Prod.snd

private def c_0_3_0 : List Nat := [
0x1fe000fd9fe6750bce41de5ecbc0c4061330064ad3012465b8b62f17fc37cde19725c50ca09760e67bc4b8ff38883d1e9243ca3fc001fb3fcce8c95cdba10bce42f631175d2330161648e9f9de32abc0ad1983485b8b613d1be1bc6c12e5021cda92b5bb0000feb3a34e3bcad24a25e698ed121a1e692eb800baa64aeb5ce71e92895c42bac000feb3aa690bd2512b25e778e41bd5ecfcd1ad063107697815aa1e2a8cf402bac000ff48737e6f50f5d5,
0x648f54e58ff95769aea9c485e7217b18847a69d2c5d746ac0cde8ff0007f4ff4411de20114a814b06600c96e2d8940de4183b4c791f0df7ba9112c0003fc901553ef0642242600e6f6458be20d422630e7b417a0a2130a0541002417033a58971c293b1ae960003f36166f51e800675130ce19b66325ed91985ec900e411c388f81271cc388000ff070502aa81908901c5f1088c47a0960e20003fb75aec36a43721ced1b34426d47fc4c39325d78198,
0x46cbd9ea9cbbac62255bf927ececa0a3d3376c8a08003f67f4ff33a34d6c8e20ef1008a52c30b7debf1281da2be7284ba482824b4f709a5147189dc731ce2cd022085b6738168830420a05cdc65045b0b8178b4a320ca1cf3ca1b8deaab4ac8454f5b414450400019554131bd9775053cade3ef0016d8d2b034a16e40cdbc554a09bdb0b0007ecfe9de89ebed041b405b719818002b4928959de4b00011ab0337a7100033aa836799432967a8cd1b323,
0x7d24810552c05a8216d8003f6ce877be610371106dbe6ea8f514a80552ad0609f43205c1299ef3c4579659ee2bc002de5bf7f0af51e800674be9831900dc6f5e4a3d45a929f308172c5f106b6139f6f92e8c8500a4edfa2d0007ecb631f8307bd14dca47a000ca32e65a8b5f308172c5f106b6139f6f92e8c8500a4edfa2d0007edf492f68450d14883a1e83d0406b0f96fe202ab5106d84d00749eac4f11a945a8b4001fd3b43a87924a2f00019d233,
0x60645d14a2d4114b1f308147a836df15e0007ecfe82d107719179b4b808b40033a45a6843d15e2d85dd8fc187cc8a56d95e0007ecca15e63b06840a0d8ed6f91bafa1831e85adbf276a025e1f42e0578002295f4be8001fb6745756da295f46dad2a4737a6419731d65ac2c35aab3c48a9669a9370ac55c8060e8844ac1e563a00287a9e2b0269858003f67f6e35bf05b13d042fa0007ecfe95e4a0574db2db45371adf82d22e8229615e0007ecfe8c1,
0x72e1016a0807200184afc36c5400015d36d6957e06e4ae0e81c9522a024c1c800674bbd7b99012e574db24f3c48a9669b863a0020c1f42e0c0c001fb2564bca186e10743c763c9411435413842e07d1168003f67f69a405b0867d9a12f4944aca1b7810676a87b9567d249043c9a1a5780033a650ca59ec8e390c8d9214131cd8ab3988388bdd7a3932f0f80af53480a66497b064949017c50f1582aa021410012ad7e9cb2a87284b95eb6c696dd194,
0x7ecff5041de6fc40af98ece4d84a375f56e860c7a16b6fc9da8085c7d0b3b090007ecfe9fe3786d0b4b113ba1b9cb17339ee412e93b16a75514a0805a80c1a3123e8a094987c6120019d2db452be8de1b42d277516dc42ba4fcc71a63045740033a342608afb23648638c43251ea0e675973082574a9097472bf5eecbf2ba000feb095f87d00da936226f4a900036d6957e1bd472c2c4b8410007ecfe86b0f8aad41303638bf8209ca63a5404b95d,
0x64a8207a8830c88bd608393466749093134272975a533ca0e40033a27e550d09880720e4002fa47a8f4001692ce6f06c2345567d1fc15d0007ecff3095b657514afa4668d9409bc368f54b49dd45afbee22fc61e6f4373c961645e87ceb89ea4c59973410c0ce7b90600c1c1925d050a1cac4771042e4971580007ed9d07c504c0d803071125cdc813b3aa2cd04287106560c150e34269890b0b000ce8c413fb66698e5097490560f289a41ea5419958,
0xb8868ccec6e1bd43e759731c2684c414c29c104a912e20254d1cafd7bb2fc1c80013425d4f15337a54c0033a242490c71a64668d8a73d57de26987a9e37a384001fe6741ac3e282606c712998e466a05803077aafbc449885f85cc9239027675543a4822a715668de1c293d079e51bc000e509759a920709e541e9200033a2424c4c41ca5fc8a9669b84a6000fd9fd6749292801b0c4be17eb1125c064de86e7828cde4dc49265c23bb90646c90c73da,
0x40a821f025d76a1b95a91d0294b1205041c2000fe95d0727641c800a1867caf140082000fd9fd3fc0e6820f237e205f00ef612be5c9841b743046f11d6222d4da20a46e0b502a08b46398a38390001b9e4b9616a5cc9db901bc00114a3d3786d18886e792e5820bc12224b8208003f67f4ff17339ee412e93b0f0820168834068bc1a07c624a08fa0410007f41c9da1085e12820a98ebe5ae8194528f679039000ce9f02db4528f4de1b4072774ac22d,
0x20254cc598e2424c4741ca4546e1703041b645ee1a29040f243c0674088201688340695c9322fb88738d79ac2e6464e79dfa7a4040033a8dce34ce93f304640d0cfb48eae1b61720c51daa012e410190a98003f65a4b39bc1b08d1559f4008034808c12a51ecf786d8d8f24808003face8c598e2424c4741ca546b80dc1520007ecfea29b8d25816b998f68155ab8a69abdc019010007ecfe9fe3b25a4b39bc1b073ce92344072ecfa02d1080b04528c,
0xdc8cc1c0c54ace28c714852a00d7b9311262544d0972ae2540052c3a84ecac0003fa8dc875c685c2109d9530007f4b4967378360e7aab2a66f43710db2e9596d80345371a4b02c8f6a3d06b8a008bdc8680076243acbba67bb71a5e9530007ecfeadba597190402d21c000fd9fd3fd410791bf102901223e047283477810466be5c990134b6e8a99693784391a5c625d68c16a05202000fd9dd2228bc9708320481588da33688dca98003f67f4ff33a,
0x84aac4c80064a6834108330007f99d233502c1dea8c5064620b992139e698478385560841025d11e0009e08f692450983273083f0478003fcc0e0c17039e254e703c466a0419033542a5435aab13400d2cbf176e011e82fc0320cc0033a5e0bd80c9885f849002040422268001feb140ced2a0f0dcd052eb52042ad4198003fcce8c7121262729151a95620f0a40385560841006b9fca86c503c0007f59d25045e06c314949e41ac3e311b1406555a89,
0x241712640670666f407c6e33a608d09a627e03c0033a646c90c5b2564c3d40780f0007f588b0f0360cc0033a4720cd2024411ec0e0c17039e254e703c466a040cb525f8c3c37256134aac1c0040068457b00f310ac49e03701e000ff0210d68369eaa101c0101ed8a562abc7609a2484a45209a0007f59d1a11386a4a614e5443cc4d0003fcce980312714638a81212627286aa2a5c06a410ab141a018478003fcce81988f714638a8121262729151a9,
0x3204fc1e00067462dc518e262bf8909ca606684c828c51274c142e941a1ac06aab078000fd9fd6748dee349605a0b0b820541a73ed1a564ba4b82ccfe5f8aaa7799d32e6409f8390007f407cab8a34d28612b25e928de9da9d74e8078003fa1041c8e120243407be0a36768bc2505f2064078003f6b6d1480f34a7747ca502e0189c812ea5b4b1040836fa03c001fd2a66f0da00f3b45e1284c75f33c80c80f0007ecfeb3a2b08110402d10680d0512f,
0x3781b658bc98307a4f7a296babe5c99780731441e5972ac4d4a01b5a62be24a839001014ccdd24800f0005caa621e9f50390007f4ff33abaa50597b3066325d9919401e5a11a9c4a4a6f4dfbdd3b246c95a3f4894325584185ade844a29a780f01c9bc3694b81985931c23cc42fe606fe1462ab3a61ad5e80f000ce89f92134623c0033a8dce34ce99027e164005a863694127019082000feb3a85a2241c9bc3694b819b0fb6e06c0caed0791b9c699d,
0x3d62900033a33772ed909a0007f4ff16a079014cc92b25e928a1d0048090e269da9d6dcd9732d0608a555095134764e5dc183e8ec7104c2fc0c0005bc92cfe2622af150268001bc368dacbf2f000c2a1088950007ecfe9fe04408d06a0f56b688080d8150144532ae4109592d3f17f003696020060a2020095276719e2c3e2e100a5e25830e57d90b201aa0c0001fb396f9ce928b2e00d85d93912a000a0531ae0f551983c0007ed97b302e9610b5331,
0x4ac6b8bf4c43792587980076a0815a8a4000b6d7d2293785f8d73b705e4bc904833571cc59aa805e000fdd0f17820c5407c4ac8155528205e0c458ab505e0019d2365e4d89c99885e80e4001fd3fc67c1cb28652cf6471c81345a81e40533290121b7365ccb45212f49450ced50f060b6d14aaa0f8255415bf606764e5a3b83e1307117e06000228830060000fe9fe6743ca9f0ef0c68cdb118e310bdd831b547272caa1ca12eb51263703c408954acc,
0x95a5591493b0e22d628caf05e000ff328652cf6471c807272cab02f898cc6c3482afe6f254c968da8dc38a295012f0fa13b2f82d65782f0007ecfeb3a05e3bc31a335f291d78b6231ce4e989883205517c2ff3943a04b8d549e3ce2888141ab30d89ee2f8479e39e82771cc178003a13ac2c0ed512325309ce276d69e2a9b3026f0798003f6ce817c513a129a26ab8a623cd14aa9b3e8cdb118e310640aa2ff65c7286ab2d4827896b2cb3dc0bc000a4,
0x1d54c66382f0003fc9392201f69817c972dc5b2263303781b4b532867b238e43c90603cc1e1a526648cbc53198e03c001fb80a665200fc2032591ba293df5f460c511e63cc001fe39638a0f9010004b9e65326ea3bc7e0003fccea4b4a94521c5aba335f2d89c99885f0c1a551b51e6000feb6a90e769109de36a0e4e595692c8dd149e92767545aa048a2738180003fa7f8ca0306d486e439da442890ef1b505ecbd98174b08cc4de46d9632660c1e9,
0x930779d88ff0000c07f1f5256a08768ff0003f0a01232503f87e0003face8d9bd598e8cc7536226a620daaef1f8000fd9fd898cc64bd86420652bf9da3b9208de0d80daaade4bf81e7144be1f06987a8fa3b146e6d4e58391e6000faceb1e60001e19c1340f0001fb2d40be02999079144f812f24c3bc409a541a138bf379378dd41e0000607d4d29957f0a0955aae1da3609797e89a2a15783c0007f4931f740a81c7a1f222e0c0001fd07869499923,
0x48ef54dba336ead2db13cc3101c577a7636a0f0001fb1f86cc80c513e0de09314746e7b5ab0fc0007ecfe9f524c7dd02a0705a7c9019173a6404001fb40d602bb1f01fe00121a477aa2b9bab4b7987d2288625361607e0006743ce748fc1fe6cd21a477aa18d19ca36c5144c405894d19e26d170a26ad568f30003fc80c510607d5fc28250118c7685e42c4ad559d01b00812b17e35c3fc001fb3e128c930818068342717e6f26f1ba9010003fe28c6b,
0x3e480d19af96c4638c7b933106417c2f71583fd47117530234142ed41a72c068062a8ab8e50970309315f2d83ca060001958083fc001fb3fa3fe74c4c662434ed20c3aacfd0402d1e6000fe8f31353a62633121a770ed20c2ac71ce5c3e134000fda0e3f87c0868002464a2bf0fc0000bcce09a1340007f8f324711079800674649eaa3331d5c2b39a52d1364798003fcce81e0f32d513198c97b0c840ca57f3b9208de0d80daaade4bf81fe3f0a01b3,
0xa62fd92396a36f45e51ca68a2268001fd33e0f07e19248691deacc757025c751569252541e000a4a5a8b40627ec4ba6cc743ea81504014880a255a07b12e0020299948090c4b96a078e3cde92b0780004bc51a1574a414b137825c001fb3e0de097cb1a7c6d04b8003f67f69296a2d0765c7d4f25ed08a19f0a8c83c764ec40a8dda0c4e5127d41e0003f67f59d32867b238e403c95026879b8f80a66497b42256901219f041f146851f740a81c16b41,
0x3fc37c6d07141a03959bf83c87d486c51afa7b460229278000cc194480be1783933904a88e0ee38cc520093900100c97ca31e1145029f7260000fd9fd3fd13198c97b0c840cc57f39877120482a9c37d5528125c4a8070321102ed0697c0595d19ba7866c4a4001fe37a6fc9591400100cb512b37a0f0001fe24e4880c32f660cc64bb323296119a03c9d22688a16a37a6fc958180007ec86c5ca026f2589ef95b5f48a0003f67c2a34518ba81486800,
0xa961b8445d05282200012522cd41af83726110dae9704047341b800453128f6c424604c00011436b740a01982d910d14cc006f144fa8370003ccd99142525a8981232506d49e1256a0d7ca01982d910d14cc006f144fa929000be178393390c50950ee280000fd96e0e683c1b9c8254c40773936280dc0033a5ecbc0c43fe27a65cc5976514a09fc325080ded5b0f507e5101b8370007ecc61392dc5b09e12e2554c0600ed452a0a601f58a24f0001fb,
0x5de764c83122a93b86a9ca482b34f103900167919b570dc4a0d3870278900b619806e000fd9fe031506cf32867a8cd1b323648f54e59293240dccc9a7480222e68e068553c9794341ea04f80df3ce5baa74c4030000fd8ef25e7c07845140a7dc440002464a0ca837318694441b52725b8b613c8a27d6babf80d4aac1b8003f67c0f69474523009e0003f64c1abb5d0560a9daa0240a8350780e110302aa1473ce2200016c2e0660e6a4055d554f2451,
0x39a7c89013a1b64a4a08003f67f88a12f24c3cc6d9ed4532f41b9272443f0d2870b949001cb2fa386515580d280d5dae8bb2525c01c8003f67f8a01ef1772c6493c93782d582b121c64746f1400007f8b81cf2522d49c968a4a7d445a894baed55a864028814a00003fa3c9d886e4ac378aec7bac04e4001fd3b23786f0003f67f5053c905aed502ab50b64a4001fd674ca19ec8e390a02ab1f583c5a0ca0ef09caad19b7931cd89ba9883786d182839,
0x3284e4a0355226f767ba44272000fd9ed34a8a554b7a0e0035202449a0164a01416ae0acbe1671768227a9d4274500001fe466be5c994c1b6500971442d07d67a88b500e48a911d5da38ca00003fa3ca9158323b1b06f33e288000fd9fd3fc5c0e79445f2520f69a5452aa43800d4805306d94029c4e4731ea410828169390005a292cf57204e8a70002411c0a60003fcd54899bf8e0520003d5282d5489b459ee910a20003fc7b4d2a296ba20101168,
0x4668d9aec436ae0ace5a024146303706d4115d5d311c6cc50000139650ca59eb236485024bdb68995a4f6c1e452482384f55f25a04013900050226331283678cc23346c902b19cb280000fd9fd24e488e4194aae8a4f69133d4829e482da78081043dd5568bc069d554a504001fdab55a4f6a296f41c12024433049c9148e390652b51a5500aa6681d93ea790b417c91a200e7a37466be4da3637263a86455e4ba1b8a000065ecc2a0d1cab4cc493922,
0x27ef26589973de7a52051d2a0000a71cf4baed55a8640b6814a70003f6d5c15b5d41160e929d42742ec94970290000f54f59f0828b43a62880019433d28313198944b3c66119a3601caa95fb573981b89a941000ce893c8e39051099913ac47a8c73c9ace3ceacbdda78510001edab3560ce14400156a605854525049155b282002cf1984668d9203576ba72e7b86e404ec4b457531845a219cd2e0504001fb92e5b8b65b6898cc2ad4c0650cf6b8229,
0x5066e4c62a4072002db358ab4062c9126ad0060001fb3fc512601132408a4df8c00ff3a015d8cb066e5538180007ecfe9fe01e06255da63e0d6106839272500a0b2f661506ad4c066249c91229328aa406944226480d29bf1b72f668148466be5c99507623c83715672c764be16939e748de25d47622a5d80f0007f4ff33a2d1494fa88b3b2a01c91561c6bb4a71702a068ccec6e31c23c989a11d0728a8aa359a6eca80003f6ceae8c6e998640369bc,
0x8c1458dab103a006e5fc69a766e4868df1dc1c4caa40aa68345200d6f69595b2ab55e0146d28a316534e514032e5d96b03a3ca13d9103a000ff9152d1352500001fd3fc4bc318ed1e4a08c607f453129409b52720b038a0a61cf309c8003fa8340800e09caa962b523a04e5dad3c148344caa7aa8a755041390007f9e4a5d8c14ec771be11554c9c8003f63003f86f056a91221b90fe000fd9f0031698b556480c4bc934c01da8a46007f0de2d015a44,
0x1ff139a7179074000fdd41b3c8cc1cd2633067d2003a71e22497a813ee0ad0283900048c942909a836624aab3c80e8001fb2dc5b01c923250a42b99f59a8364604bd5566e5fc22e3180e4001994801bc44a8107200007d91a4d732a0d9e92e5b8b6328652cf4c4a3346cbda26323648f54e59c82387181ccab8a34c41d1141e613daea9050266444a4001e0010128d3e413c001fb3fa7f99d16a80c0c0941f52727de26a0540e0b47a02b39a8294fa29,
0x46459c9a9203a1584f902e0007ecfe9a2996cc22db3192f33e69969a2e7dc748790c4815039322acad15402d8e87c83d9d311a7b00620a23ea25733120ee0b94ba5c0020b8001fd3fc4507983907448c940fc9a87d46caab7f03d19845b92e644cfa3f48691ec9bd598eae0b4b9999c3a43c862415344991342acad1e61d316efb4112dd72c0e4003813188cd4822b7ab2f4c89b92dc3d00019971f2292012f256d09229f741e814f3b415f2e4d7c0ac,
0x3d8632baa80466404c7a1016e000ff59ea4c6627fa4048637cbf19c6c83ccd98392504ac818970006d4e4af00720001732f898ca19eb3192f3101d0f33380e6cf5263308cd2024332553abdcd92504c01700007322a02999af69001c800228fd81d000072450919281e67d4ca8d931aaadfc039000fd879cd9324634ce416adc0e4001fd072fda988f347e90d23bd598f01519cd99a9678faab899c0b9229223f532d9845b92f3fc4b9b60c513475063,
0x578aac351300003f2cc9913fe8ae4b96c6607b0c62801fe00123ab80c7134978f40007f698a4798e18c7509a80a4cccaab889a480f90e64082dc000f3135298d59e789aab44d00065f1319433d66325e6209716e3d2454059fe914910f33d8630d9a80aea90d239f40b06d83129b12e000fe8f436690deacc7b2c8cd229227027b0ca577568a01070263ea80c999d31e800079cd9338648ca98dadc3d0000b71f86451fa43b21658798b700122922922,
0x9efc4bb2e806c7288a9300007eea0d9e650cf519a365204e41582a33067cc8a0541a900fb80e8904bdbb9480007f87fd41b3cca19ea3346c4e4cc19f322902241e4af4aa555a0d042504001fb3fa7f99d16e2d84c0c618b5787909ccff24b10c9e8711be8a540988320835203525ecba0080a40067292b94d1864e4001895ec00df8bb7280f409c8192720001507f41a034a00003f67f914a816a4b5c521ef79a959ce2083a037c05ac9272002babf8,
0x55403906a11042f4163bf1006178001fe2dc5b09c9410bc5214145d31881469c439fe495408ee37c336a98d30007f40d8195f0534001fb3fa040a410d8ba839041da3aa991368250ea9e88b0d31a29106980035c139db92f3ce520001fe41ab00389410003f07fd9948ef547a22b0c68ccca05e25e5b14159a7023fc001951e8504a40fc32325cb716c660ca19e9892608cdc0a807f0aad5e06a2600019d130702630c5a36520bd95e2d5292d7401997,
0x3331a110a243a0d12352050bc000170972d42dc181f50bc22119d9e914489229273f434e4b96e2d8cc036c607920b8001fb32834e7fc183de8a554d7d3c913486999b44900118d300116cbcb813c8a087692f89a79d578d30004a0980f336a3fea0d9e650cf519a367aa534699983229017805e69c5e4d71487e2edd06bd0054178001fb3fd3fc6f85e2720ae218c040b5f4fb85e0007f914aaa6f603a23a0d420084f22ab272000ff1940bd10d41229,
0x68234c001fb1fd120ad1ae7e2edd2b3d0176feabe945210420001fb6743bc9792b4951347820519d0214099533f75daeb578862f411c486e66205218c41a83c5332e614aa541bf165a0f40683688c478698003fd25cb716c660ca194b236490bc369bc79217acf23312f3fc6fa406021842f00080c625840970007ecfe9fe7e07fd15b5d3def32305af5f21c4fa05597a5e02f4b02503f8639564ba3a46b29b6260c82f0003f63f2bec4d56a08d20506,
0x65c29106a0f56b689548a61b0035f8d01650ca4c6323648cb541a8888cc941b03f1ea0d49c06c0007f99d541b3c6619432967a8cd1b240486c8d9242f1a6d38bc9081de1309792b2869295540c87a3c06fb57b3e83507a059e2656ebb7314d074c432e7e261cc330a65a1a03603d5844644e0680004a1f9a466106b9f8bb77a00a90684eb3edce22b2e210000ff33a9fe37c699287e691a9fb083a0bc0c43fe2104962193d1248a55518b6f603944211,
0x2f02927f9ec3de8a554a80afb13451221256665b8a40b4408c4e0003f63f86390876a08d2b2401446651245d6888145100041ead46c17e1442a028bf159c820051080005c1a71793e8a01fc2825563b41012f2574012b44d14cabc520001de1849792b494c292044d1fc50c4e4186065e5fc04c55c270001fb452aa415023b3e83507da201c0f4068a659d119f889c23c270001fb4663bc3092f2569292044d1e03f90294319d02140b736bad5c15023,
0x3188a554a80afa2710d98f3388ce413570da270001fd89a270958ef1e48cd1098f1380007f4820dad5d7c978144270005269601b0005d571e66495a4a487680c88680001781d5d5a68fcd1ad0632a4bc95a4089b0102f0002d4178345263232c07a3f31fe1542f0003f67f8342452443f0939941e81b04e45ba033fcf61ef0da1c46c2295535f5e4a0d6bb13406af956a5e011a400b066544a211441a0001fb674ca194b3d318d88c419065ccb44e2f9,
0x50000fdcff8308a44e2f92f13adb524a332dc5205a2046420002331383c140a0519c31c001fd3fccbe260686633127f8a23309006fc82338d910dceb3b42880024524449cf622914486cc799c467209ab86d1440004e2335f263cbc20e9d6288001fb0563bd0424a89e2700005e65f13198c97988270945aa48c724da8391f8644c4aef0bc002cf1980720e4001fe0d01b27f89cb3c661200df904671b210390e4ac1c89c0007ed2292224e7b0f7994,
0x1d48cd1e59e7ba5a997b2867a63ab385e0007f6eab6a4373aced0280007ecfeb3a0bc48c9302892e5b8b644c660ca194b3d646c921786d378f245116a89a31ecf38131d229229227e023e7fc183df1804e4205a47d17c9902f1100131179d6811420c56d4a6ccc8f15d4550e50260007f41d5d571e8d5254eb3b4288001fd0d82881403abaae3d1aa4a9d6768140002d513463d9e48a488ca1082e116e621f4702a09403f8050abd0685109c8212544f,
0x6c4620130003fa272865317e65a91fa4348ef56638ea0c68cc9ad9e211664ffa2b21a6515c44d94c67e65ce68b6420004972dc5b1984cf3d8e042aa8021a000fe9fe868488938fe2ac4224b96e2d8ae9984ff356032658e24da420001fb3fc6515c44d94c482654cb1cccc22dd01410cc67fc183de1b5738710c48a554bcd2bb672b0108000ce997c4cb54ca19ec9736690d23bd53306dd1998eacedaa4598881e270001fd6740a2029922668fdeacc7,
0x9fe324001fe1f83fecc8553fe8ac7a1f43225c24b96e660ca194989646c917fc2f1fc1b4ab3c91acf320f871130975850c90d000197c4c66325d99334afecd99b8f705c1a2d512848c6d41c9c91f8644c4aef05c000ff06c0d13fdbc48248a6606fa400d0000fd9fd3fc2720286cbaada90dc879ff208ed1b337cd9d12243868fc2369ef8d8304170006752ae2882e04c17884405baada90dc8736690d23bd50b06dd19c5eb3d136454a665f22d9433d,
0x10142c4a68bd1349c8003f61a01e59e914914911272104e4b716c3793fcf7bf0afa304340003fa4c0cf8fe6d4884ed1390007edbc586660e048cb033e88a4b85ca3de4c0002825001f08c800075755c792f2574e88400046a5a81d0d30008cc69a350780f0000ef1004bd40c1c1a6000fd9fd250919f99d00745a8ed068a836799432967a8cc4bb01646c91eac2f192660699701ef120d73f176e959e80b81780aa7b12f41a28c340003fc5b8b60df,
0x3f4cc0984970d0002a0d9e3188cdaed830fe644cc4434805c2240f717e000b716c8861fc3f8003f6ce87f8fc9a8646c6c972dc5b23158f7e8cc0de1ef48847d9433d3186249a0237f862d6a94b41e5245f9975965ace504022aa74e28680007f4170d30d14c51fa4348ef5663d0636e8cc7507ab3c4e49a855b327fd1590d328ae15a44d3d929abc19f9961540024524449c7f055328ae15a44d3d8c0e53578af2154004972d96b9982b47021548c855,
0x452b68348b3a78f245b8003f630441874452815079ecb62b683485e0007ec919269143044192248a8a502a083d96ed6d11788039d7c8550007ec2a8680bc0b8698282464986399914420ecf24041122a27a45495684170003f67c27a9130d0000fd8553ea7c27a9ed2408a54006865f131c098c66325d99233668f56bf991886154001fe0d05a81d08bab4d606db9232ae3e5e9289a14c43400016e18c7688148e834270bf0d142c4448a46648922b81,
0x1db68cf7b9240e5c08e9f418aa247f8004663bc40281838480738c54082f8001fd3fd2289124524e6942f0ff5b62005f48883c3c845af9328e49c991d7291f8da05e0008a4f60b7240ec45d3960dc3fc001fe46a450de9bf236106dc42d45367a4512248a2dcf60550007f42ad9e4663fc1e08085aa060e22f3b53ac1e0003fa4cdf91da1e49407f8003fa15463933a363a8ed0f25f29400c855001228912450bc44c5fa2916e7b063800b872205f800,
0x8004f793a3d2809053c93e20b5da86d53483e73b2364862c1c4ee33a5f4c197a1f4004003250803d41c03f2940e0001fb3fa5c16e2c2b048cd7c8013a680d0582d3e28149d5a3002001192e66d600df8c3f002a5c008003fa7faea855078179f9d1b7c0450df8ea3b4be528019078000fd8beb3d2282f12248a49cd28ff18220e0e2297e16b50407c0d67b1819bc328b69622825131dd55c40016e29f8af4006178001fb3fa7f8979471e42047788b,
0x1c044a81070000fd9fe0787c27a8686b07d4f6d5a24083514a801166fc6db9297aec48edb70021c12003833069e0f00100122893838244914d298c3294955580d0bc8cd7cb935da5482ccd0568ae0a3c400c88201c00001d609abac82e01b42f0003fa4a034801030e881c1917ab31e68233328e04995251d20040016ea386f0c622b070002a0d9ea4c6251996e2d80600c000003504c64435b2004001fb3face9d112248a694c6330a38cc4ca2ab,
0x6ae8343680e590004003030d6fe1558ce0007ec3402831e6711b038488f746711322e3044ddbb452a198189b000314935a445e338001fb182a04628ce40e3140033a0781a0141232676a8ce19b3156ddcedc27c61781e0003fc0f27ada8bab6a9f024649c670dfccb7b80f0001fb3fc0f0f85aa37a6fc8d83c0007f99d1200786fd19a0931d59c1e0003f7678cc23346c9001c05e3e13d43403c17c001273e0398178001fe2406fd04daa31a7b6ba83c,
0x318650105d51e67c08a5b8aca44c5b82e00063cce2332f87d1402827f07b1bdaab588081ab8200007f99d59e3308cd200701c08a540aaa064dec07266422670cdbd0682e7ad93f1510bd80283c000ce81759e3308cd20070452aa8f6b7b01d7550899b31af41a0db2510fc57b00505c000fd92248a630ca0ce452a0060c883e9214be19c05c000fd82eb4c00597c4c650cf64b8be0781b09392248a630ca09b19c8a5400c19101c0fa4852e063d1982a,
0x28f68c7f8003fcb6cbc2fd1b63b4a90fa0007f59d46ea1ce342c99d11e4c4c10e83425d4a3c7817c000fe9fe452fc0f63033da1ac3e1bc2d8464c65848ee26cdf8e01e43bd22239466be4a90b70004bc900b7136000fd9f00e830441dad452fc102a083286d0671ec0d66f0c62da588aad5ad848811dd7c80b7e200d7a38a502bc00a00b0007ec6391424d70cf8083452820f644f5b492a200ef5f20f0001fb65f1319433d66325c3602e07849c91245,
0x318465443034921c0b70c9378901009997d07691f070000ce8ca19856a9015552f150ee1781881573e8a29a408060c3800024e48922803006000fddd5ab47c0058003f67f4d280b16f2203808048091119af9332e4c0198c232c0cfa1702f87bca3c6c0d211d052ce5a0ac016807092a20018003fa7fa8e1733287d08c8be7143e9ac1ed41aaa4080045ee00ddb8ff240ec46d86e79a95d2b2057320c55a8030007ecfecf816b1f9051b405a212af205,
0x7aa3bc402293da1ae179bc0db085e48700e8ae5eea013b48f84c53180c00c00177098aa80cbe863c260001fd25e482860b32ee950261da554ac40c9ab5f8c791f0980e000001d41b3c69d9432967a8cd91b241de20114a813da1ac3e42f0e04bc9050ca5882053198554d0407211006000fe96e2d8324de4219fe901222547d0f74ed23e14c000fd87410683d5ca05410f7473bb10dc1c092da319a924be04c14caaa0b999330fa0b723e3781c0001fd,
0xb3cca194b3d466c8d920701007c03a0834530bd07a054116c627bdd13000c0012248a0f01e0004663bd2550c18e940d394d836298da2934028c58189800044c9356917f43063c2f453678d3a331de39c53208330aa9a080e4221c0004b00d9506cf1a72dc5b1943294668d991b241de2011489825e4800c50c85f69d2a1bc8e61c00c0003f67c03a08385e815041bc1cf6b227bb14026f44c0003f67f401cb00d9506cf1a72dc5b1943294668d991b24,
0xac095c4c000264558d28700007f49392248a3f0d2ccb6605ce4b9f43284641e3e0a1946c791da2f09417c819078000fd9fd3fcce8f83583da512c1a29552481d8b5d37e3c86d86e2ad2f6685310795823719d3206089fcfb32e5c9201ef3d34741e0003faedd2b3cd10c814b4cf31e20f00023305cd60f6944b068a5ae82e0007f5f03f31e47681d2507e40b8001fd2464cc790843b43a90522c5f2d2c1d51b4a00640c0003f60b8b400b0060601e541,
0xb543ceb398e0780019d1680160601759e0782619433d702624c711914cf81f99787babb8170003f67f4ff33a3e0d60f694441b60d149206bb630790db09c3b57c8701d229adb4dd34a68a93ac7292e5cd21551d0604dc23a3c47ccbd8a60007f59d39d996691cb949262de47431a3fea8cde1b8302298001fb3facc198c973228fd21a477ab31deebf39da7c1ac144452834903b10203c83186e0e03a4b3c912d349d15cdd328de4fa593570aa63db99,
0x486f5663a0a792661198ea05aed4c72719700b8001fb0060b997c4c650cf598c9706e48c9985e078644912453286304c5d514c7c21f486006000ce192ae05f11b1f4398fe15e898001678cc23346c90c531cc3249395fb5801c8342f000131678cc5264668d9218a606f7382f037000d60f6a0d4520381bb573241b95f9353980dc001fb3fd754799f037a6fc9aa133982980003c32248922994318339401f42e05f0d29f8baa2600033a47ef55eea33,
0x76a040a420f4309b64c27a06e644b716c0de1d436a442383441b800b6207c1b96c0fe4f27f90006e000cc2405f1121c98f806ec50850fe5b20dc001f83f4b641b8003fccbe2632867acc64bd86afe0b81bd9e3314991b2409fe37cbf19c4207309a839b543cc1700006e8401e4871383f094189322724daaef06e0007983cb327fd15cdd318de41e000244914c61fa6f20f00033a33866dcea337aa644c90fc06e000fd9fd67448c9989c3e044eb21ea,
0x56afc40a2940bc640bb3250800d87a83f06a4e01a800674ff8cb976080491a792d0bc0001c9ed452aa4f25542d8660cfa408900e40033a602fcdfb8c9310660cfc482b4dccd71a465cedc9e92488acb5a098c0803b5440390007ed9d4e936a0ddb530185efdc4b988192661780398906b9f8bb77a0d05ab82a4102f106c6609c0dc001fb6743face92527a4bc4918b1023b54420d056039550390007ecfe9f03db28d148f21023b5ae82b6ae83505205,
0x4483f8ab0392dc3606b4bd06c000c899448ef5663ab40f512c1c800674654d2aa92f932dce849250918d219e06e64523bd556912c1b8002dc5d8369c01ecd5d518370007ecf80369464bc9047032531c1b00010218d06a4709c6441e16c8c4654fc58d2f8fd2c58360007ed9d541b3cca194b3d466c8d923d5a624a01b995072624c88975ec5b8b61f03da4bd14aa91023b5ae82b6ae500379e441a815da98c34a9000720f232a214197c59221402c98,
0xa621ea74c6b48e6de4c2db452b68f60370007ec60883452820f64405b40d8001fd7aa3be98926110928ed50f06a00258541b3d01919d317aa0bc001fd05c5a0179232674c4754c705c0001a82f66125e80d7806c6451fd939cd2c8178002449147e1943d94c55a4c70f40d800328652cf591b2406c49c912451f863017d312333a523cc73e86dc3d4a343caa07f1ab2f80bc001fd6746241b3f385efdeccb8131c7fd15bf02327d0b81ec06eda8ed135,
0x65f13198c97b0c1b2bfcff06c4892298c32906010229500304fa03c2f9590fc4c756886c3d0010007facf1984669006f97e33842c81a815540c80726606c000ff16805e0dc1b541b3c8cc400ef0c2a05202aa0643242600e890998cf82f00049c9124506c0f08c98c66125ec35786f13fccf8fe2007e10f0360007ed819f44525c060cff3df5f41e00080b4c674a4798e6dc1b1208e08796d8fe452fc2d4c8006c0001aa335f36789124506c44c93405,
0x3f67fa1792a3e06f89797e206098001fe65f13198c97664cd2bfb36006080131272546f8bf10b20a8a51b4183968801000036549d21ca404c0001059136549dfa24367287484bd9b165f0100003f67f89392a37cce5ecb3804003d114184536e060c850400001d00f01e000fd98f80ae3d1b12f3963048e42b50231101020000721ba1b45d800c1d00f31e665780030017547980f001290bf2f03b863d080030007eeea21943803c130010076981702f,
0x390dd0da02f2fc0d8a19b11028341300043903a8a8370008cd7806105e00217826947454d8a1c41a204130003f7014cca4305c5c017c2f04c7c0931953c87b55482e0007ecfe9c86e86d1782f805e7590d0369864b9ae35fb4625902a8605b17dbf20f87a0bc0036b1280d8001fd4394f80daf11284ba9902f0007f4179c83680b9782f84394f80daf11284ba9902e0007ee1792a3e04bc931032780bc001fb390dd0da1d65e0868f792e6d625017000,
0x4144983c3600fe002792f10bc4ba61d327be3bd0d5350bc000fd84c102834270062fcaa9a30c10bc000fd92f2567c060a4a5547784a84c0007f6749c28d65f8ed03707e50e5192f6d6246422db44f43d14b03232124001b11028341f80080b4c674a4348e70a358ae36c0de5192e98689def83c0007ecff16e2d86f89512e3906f0f78bb4333097636e79217cf53b105c000174e93851ac1b826a6290d23c2715c4a8974a3390dd113cc37be09800026,
0x5c000fd9b2a4f26921a479873a48486115d1acbf4a306e8a24221e7bebe4d715923f055f88835500290400a0007ecfe9fe04ccc2a0c9724e48a80d7837cf10de0731772b29b21941eec1e4c5f4101e2968f222ed80130003faca194b236480b813127244721ba1b45d80bc1e04933290121af80cc1790e1d64341fdb5891098204bf3768be816d1947b94255550260007ece1346200305149ec6065c1498f7102000fd9fd25d30ed1c1940a9f016883,
0x41a53ce58755faa2d86ca202e718d7414630f292b81005c000fd9f09ea48010000b808d40b0000400281301680afda7480a0007ec9792b3e03043a24a41e05869a198be82247dd3650ca591b24b9e058001fb3fa20ceb9da40a8650e50f01e364ca99956a90d550ac5f005c0b2f94060381620d02c000ff38f37f3a4130003f65a8135917e950594329646c900516e2d86e51fa44a621bd1482e85e7c0f6926014000fd9c83788650fcc294e7c28aadf,
0x770bd40baed3969b004c7c41eadddad094c098a3604c000e2a66a3341ed75daa60098000fd9c8368bb1c911db6ef4c1c03c25d30def9efb46870b820539e0a52e849000dac4883c000495af8380007f6a0d2596049ceb1d9432870de52305e000fe82046a6eadc23f4888a41c02ea834968e4b024e758ec9b4432870de9bcb4a0cc975b77be88c170003fa7f994329646c92179c802c6d0b716cb6c6f8de49e2ee8650faf341eae5c29d6b6ee283586a,
0xb6c5647007f0007ecff16805c380df8721169011aced41a7c0344f53ea8a54002f6501a83f88137d49c9502e000131fa4c3234875df3fb4390a4408003906d1ba2ec092e49fa1b223b30e12aefb6e9b1c500246c1fc0041eb6c1a80016e09249c954272061310ca1c72548c9b3a177b000260000bce488e936098f91d0bbd8001300021f4449a82f3bd77c178001fb2750ba09bb504b1bd01c2a8d8178001fd23a4dadb9c653aa5e47a1a0710644884c,
0x79287c4a2f571424914ced831704dea757c4178000bf17a464b81f4124000fe9fe674380df87220691276b5541a8a46d8800bc8cd0e2f931c3b4270176f262ca9121262bb46a8e85c0604ed85e0007f68f9d910a000fd9fd0bc2d67c20a4c10b016bb53b29c02f0000bd60c4285e000ef9de8880007f89d46c38c5c0e6a0b52474845b92858214001fb3fb645fa4a123487661ced832fed14a1c851540168294ee204001fe37c4a88d21d37349e0ca44,
0x96e816e3b4b68844dd88e037e36c718ef1da1f9222b56c08cd8b25d0a82304591952ce38a9097001036940940007ecfe9fe125066d19ef77a814b83df05a20c14cbb39e9f1050344ba1e039120124000febc425c5b2db591372f32a84a75728291486b1081d4f614f124000fd9fe10a178df07f2544690e883b226e60cc2847e911f705e0007ecfe96e2d286994329110c8d9242f1027c09392a07109c2f14c6964810502d108821380e776a09519a60,
0x41a564081f0150c795501b0328cdc528b396c7c4220a7562c94e2b135625c001fb3fc25cf807410703507a054110d84c330a83470b3b31960489ba3cf39e16ee3d297634b4463c30fc380df8726de38c77b51b909592ea444728cd8b2b500a22dc72882a425c001fb3fa721ba16cb6c5dc5db728dec783c01b76212e0bafd63e72c4c0003f625ce43742d82ee53c6f41f17d0407824044c350970007faa0d1c2cf2c0911b46e8f3ce78946b1569c4389,
0x13e942962db8e6775042290cef005ca6913c278001fb3fa7a8a620a5f20b473a0813e000fd9fd3fc942962fb5b71cd022080dc2cce702d4060d12e8c62f82784fab113c000ff0721c63bc88a0d5f2139c9d5e0dce58be1cf190974530003f67f4ff12e23e6c9e39d447e91e12cc778c8206b81babc11c880341065f0acb920e4270001fb3fa7f8df1bc43287ceb0926dc25de23a925c5b28e5b62ee71ac89b9aa129d941c8488ae579b8545283c7006b,
0x93a5c0e7bc771047d02da3150001ef91f78efb0b80a6000f4d0d3a13ac8650e09ca70820ea11613d4a87cd2b70c278001fb3fa6d8530ec13c7c12852c3ba7689d89e0007ecfe89c7e86d8928ec13c7c041a083a82992852c3ba7689d89c000445c30a60007ecfe9fe13c298390e31de445c32f9410e4eaf02d7801b9cb2037ae0d0e7a5d13c000fd9fd3fc4804fa50a596956da044101b9149ce05af005cbd740673c1a25d14c000e403c6b4a0853120,
0x4c6758559695d8720558003fa87d360ab438f7c971b284b31c060b30007f4eb1693902adef92e36491e12aef036009790ab0007ecfec9d2e073c55920159066d1a7c40a1e016a0a1560008f92e2b23ec560003fa7f8701bf0e4901068a843e9b00821c93a758b816939eca0e40ab03447ce69c678a8090208b0f0a480d0003fb065afda3712d713e27b40a19e1b011226465b00535820680e2335e4e28042f7034000fd9f093ebed2b06e1560005321c,
0x4068281a0b517c2dc3c26f16a0008bb6017c001e29e92e02d4001fd432871ef8ef1e40417ca6c7275784e06e04b1bd31bec3d88a6e18b56c0270000b9432871ef8be4d827012a0a4c6fa4f6229172000fd9fd02083508b58023695282083b4778ea9582409c03a0be0007ecfe9d62d27201e0b33e0d2c902024140b502da304a2dd3d9cd38c5c1419ec172000690d44882dc005a54a075c598003f67f4168254e0094001fe986068598a61500910e49d,
0x4d819dc9d210ce000fd9fd25e4acf807410694059a05410768ef5a32b09c04b8003f67f6619d977afd0b49253900f2e0d7d4523042f0003f67f41705e12e5b8da09e156fd0db038138765de9693900f2e0cbe3968a542170b70306e182d1083091c9fa4e11b1daa6005c000fd9fe172380df8724888344e1d62d27201e2ec6d62dc5ada33de814b838839e270001fd4d80211b28b06c7193d8d217c211423039db6f5412fb52609dcb0b70007f871825,
0x31c62c90931320354744ee608a8cf29df35e4784f000718e2dc689c00025e9c2083a84585f52a0f12704b8003f64b88fd911caf3d041701072705a0f924ce451497c170e584b8003f67f49792b3e020d252083b4778ac0670007ecfe85e0ce0689792b3e01d041a4a812815041da3bd68cac270034000fd9fe7e86d81c0970e483433da33def7d0297043820cfa1d624c5a48c9c807819c001fb3fb5f4f80741069c0eb42e4328713c8f21de0405f2f9,
0xa3859db7b166e873c4605b1b63b52d2b500a27144152130000fd92f8127c04b8003fc380df8721c6912749b925c25c9306a368dd0e454175e59c910be39ee244a1ea128000fd9f01068221b529130ec04b8003f67f4ff16e368069e9a1a7427590ca1c016450338e00e43bc71a4048883519af9020139c98977e86d888a4713c51cf8083a428203c1d4276068001fb3fa7f99d53840a821a21d441e4593993b1d81e2909f0a46d54be0db2521508c89c,
0x9348dfa1b293adb9779709740bc001fd3fc766929c8128ef40b1bf46a1a0353c40bc1780012b0409280b4123bc6d0bb8160007f90d1be378dd11321f2d96d83a977414251a5c12128000353e60d0250001fd3fc068df1bc43287ceb09244c25c701bf0e43bc7189448091274a0d4663580804e25c39107c5f40a8221b09824c1a86d8ed368dd0e45412cec58e7b8911816dc9b914b4ad569c7500a2712ea881165494b01a0007ecff1f047226125d41,
0x340bc9792b12e3043a08317887112a29792221ea2702d8f100b0003fc3812202f0926f8dc92a05e000fd96943530d94329110fd191b240710bebe9f0092000fdbbe4404d2a0b28652c8d9242f3e04983f86a1024a81c57d05e000fd9fe2d149594329646c92179f09ea0803407f1c06fc3908b0d47d4f6881480835402290980680001a2d01781782002c8d4e4114a4a864eb0160007ecff1bf0e422d1a9f09db3d43402f0d47d5941c8368dd1402ec,
0xfe9402f1dc0bc000fd9f0040d2c902021fa734be07f000fee4618f466da4350004a017a43c8c43cff42f00031e6291b2f6398725f105e0007ecff0e037e1c92002f31e8cd1b1cb2384d1b4bf4098d7415a604e0ed42b800452a060c0572e0130001fb3fc0b8701bf4800bcc7a3346c72c8e1346d2fd08193e28e2f03a3e141e9c10e45f05c00079c8705e000fd9fd25e4ac608741788a53802d40682a153d405c000ff1bea4e4a80d0003f60b80b085,
0xafa3b01e1061821d14135a6da8a5408be0d6d4862ab52f81504a0003f6ce83512f684450f80c141e0bd2522931e66cee2335ecbc0c41420fe7590e0197aaf78350004341fd02a70b461fc001fb3fa0b408a0a4c6f503f8000bd23017dd56b16e0dd34b4c08a69e06a00063cc52f60bc000fd9cb986e851b3f46d663c1c091bab704f85590ae0004281a434220170570bc72e61a367e863c1c02fb708a60c5c12e0e28e95c2406094170002384d0351b6,
0x5d815c350e037e1c92002f41a63ccd85e4668d97b18801c868098400a9645fa1b223ef561436805a0280003825d5f42a0003f63043a22941e1fc200003f67f5efda33de871029700520b4159cf4ba98d40813010bc4098003fa7f99d1d60c0872581221de065f201001cbc536094a70815043443a883c5f05424c518c68db566035441070804fe7719701c000fd9f018231540b520a840988b15726150001fe6da5f0c68db566ad5fc0540a8000fd92e,
0x5d84503702f31a04c0720a79298016a1c0e4759a127002600009bf436530d21aefa208cd1b0607ab51d0d49d94ad7cb81f402600009a1a742f44eb46f43805a9934b1dce091e0130013147e02e0007f90d3d13ac38d0e3e0a707a9041d422c2f80b0003f60e2d19ef1fc5c1bc9f4a8ea191b096026000fd80e24a4b87e57d06c7c11b54701c001fa1b223ebbce35105168cea3b5d3da8a4070003f67f4ff33a0156980b32f898ca198c9705c720da374,
0x652c8d920130927202b96e368bb08a06e7e72d8f822925e1c9cb2606ba8ce880365df30cd912e12c0594ada3026000ff1be6e86f0b65b643287e5385727850df99bf0ae000dcd505728a4358570007ecff08585e7c0f692f45236e5e84937c6e4950490005b824a1a102ef82a0490007ee2633192e04c4281a434220203f40a87c03a24641e9c0e4c5f7708668811446d51c098003f67f66191a7f70a10e02d0528293bbcc080000fd9fd3fc720da374,
0x6b05109007f000fced29bd0d400030038434f44eb21943805a9c049410fcdf01bd0ed6dc8da0a2d01e01c0003f67f4ff5a3070f7d02a1c05b17ceb20a41e5a43a328390bb02bcc00927a9148722261786d838000e85de8600007ecfeb3a02c7bed1bdf2e08150e1f405b17c1582950083d1998b6fcd6411ab30bc000ff3d102d1bc7186e26a058003f3a197002b8003f67f41034b2d08281688440a4d6d186e742f46378490007ecff1232500baa0b28,
0x2402b0350003f67f41c12e24a6d923d310d4765d61cb7427201e28b0af2fae09c63e05c1421f805a3089d2703d4ed5300380001fc4a0810ae1a8e42192d2758350003f67f4f84c06960809020a2d0210999353f53e4ab244a82204408003f67f8dfbf396c7c114b551b64025e881a825a4ab1d67c88704a0003900f1403793e85c25e13a1a4785348810007f90d3d13ac8650e0ec0fe6fc390e37e64cc9a9442001ba900be3900f1ad07f0007ec351f0,
0x3f67f41c0854345a44432865210191b247e90bc929273e1301148576968090504905a2f53817076a7353a8380007f8df8726aa7e8249ea9d04e8b81c639a81d05a923a422d3085743287d3534482615c0052306287107a708be15c001fb3fa8293002d76a9c0248003f67f8da038b22fd0d95419868fe12b283906e9760575df2d8f82296aa2042487202c36daf85e070000ff11f38c1a83907f0049b0543c7434f2cb849c16820400236516e283f800,
0x1020004a11c38c262b21204a16a0ee17c3e873542a0240f0ac08b4443f755f0031314634e6261b84a80660940007ecfea0f4e00b408a63022000fd9fd0e96c107a708560b408a63130000fd9fd67472d1b18e1281d107a7005b17d01a193a5754b819b830f9542094000ceab21204a071d4587f7707250f19b7ca250001fb3fa7c02f34b0ae8282491c05a3093827576a204001fe37e1c8178493d444cfd18d6f21780034b040481011f939a5f02b800,
0x3d46fc71a09226629779b225c494803b82ac2500020a7921d8371350ec000feb3abaaf80cd98aac4bbd7b98e364649f292e24a6d8089d63b28717a3e402e941791cc022000fd9fd434045281cc5e4a2c0b9c75e84803a20f4e117c088003f67f8df8721324190038247812545b5d38e7191493a8317043a011022000fe9fe6742150d0407e86d89292748e2044a1bf0e40bd002387048f02499b31473071b5d46cbb51498e82005e0c3e55ea5c25f3e4,
0x5a264c040006744b56c1900bc000fea1c5e8f900b9785f0bc9ed9cc37a8002b8003f67c018a1a7a2058eb34b4381d8188003f67f59d5a37bed7d02c8c05a66cc520a5ec7a8c71137cade4fd0310007ecfe881368721760113e02510d05e0d4d2c900577e88282491205a095ac03c40a8213821c9180c4c509897c308b80110007f93d8d2488bb8113837b08a559303b28260001fe37e178179253146c97785e0007f4ff1d63b2871ac20d0209b03b34b,
0x2d005400167a4af3dc4878a5a070003be3788650f9d60228980ad276e8722a0d25b8a5580a8003fac78bbdb503683d8fdb7b365a00a8003f67bc4916ca4add0e4011000cbe26497034721ba00c0007ecfe9fe6745b81c32f898ca1988110c0ef8da1c85d80c6eabe033662ab12ef5ee638c93e50ae7590d1efb46d7cb82053e873ee482d8be0a5432b740698d07a119e825806074010bb97928b3740710034a55e71cae1203b641c3925d02a1781ecee,
0x92e488e78cf71216da887eb08dd1e1a564bad755a805ab822d8b38e5114914b0322a4070001fb674ca0e41cb6e88d8b65b631cd586018bba24c4ed90f208b8c0e0007884b8b65913721bd2201b0007f9f9d0c37e6e8e1a4402af108f92e0d45b28e177b6a71ac8db06506ad07ab90df6bc592b143ac78de1c86dcfc979b8a00ea280a8003f67f40a9d977a8990e9bc43287c7220f70b17d0401c650720e5b745e61fcb631e38c2ec0d937792bf43c5b7,
0x3fc6f809d312500baa0815110874098003787210caec0be054001fb47e91cdc92a378864eb0113de2ec39b6e79283c31c5f696822610783914b4b3cac75c04c0016caf0dd0e40110007ecff0130106f8060153e156a60229036070441bc43287ceb011010000fda1d6bc6f1b720d43287ceb01c6971bdc48bb2e0070001fb3fc6fc71b5526a36e7c4bd372070189c86e85b2db0c02ac07000541760489b00310007f87220f8be8140e330a8259e92cac,
0x39a3dd490310007ece11b72fc56441a054109c13ebb569af24d70782360e0001fb434f2c7c1d40c6820ac8830620000996ea02181943be3906d018d3148ebbcdb0387e6708db97e356aa03d4c898e814eb5a343404c001fb3e13001c21a79675831cc72980e0001fb3ded7cb84a09740e0001fb2464a018a1a3df68dafbdf2e08147f21c39e0a4bf04b4ac0c4001fd3ac3e10e17ea70820ea01c48c768ea93b062000fd9f098079097aa907f2c80e000,
0x85f4c4f8054026000ff1be034ea40d92e43a5b1149b995b3011fb2865304591b247fe068001fe0386f8de01b25c865149b996d2e51f9b3038000fd9fd2dd404da3283900c49192805c0e0eb1d91f0870bf01c7e69181f9da25e20d041d43aa4ec0e0003f68681c3f406c15119af03e02f0264236ae8701c0003f647c971b248ebbc1c5107e68ce253d50570a01c0003f74c5239b698647c971c60630b81c3f396d2c8f82a90d4d54f20632fcf207d970,
0x26000fd9fd65f1300633192e182623be1767bce41b47a28697634310487102a086887508b00a2fd2a00780e2464a0170d932a3015aa309b01701612f72c02800192314bbc0700038477017a004587d4c6a805041ec050003f6028045a6026cbe2600c650cc64bd869055fce11dc05e801161f03da7e0c6a29434e85118853906d00d02e01c30004000ac86297781a0004a00710a8de038001fb2d404c0e0850345ba80a1a080ca194bf436cc8d92247,
0x74004c0051e0c931d041d4880f615402c0005a80d21a686db87c4c7a705f823a085511000e0003f67f4f7bdfb465c26221c40a73c168294c69582984b26a068001fb2464a017541650721760132d40690d1ef7bf68cb84c4438814e784b052958098003fb4787c21c2fd4e102a083a84580d2463b4755b001a0007f4fa9f725ed447904e504d801e0444e4068001fb3fd2a06cbf39a8aacfa9e49887bc6021a446a426d4d86874401221c5ee835fc004,
0xbe6d44b1f7534068001fb03525d98328390bb00a9232500ba9f8aa3ea17c601f72d44bea88150014c51fa4348ef54dca330246ea860d7a987dc9acd43ea17c2b2b85349580a096512488ab4f0218054001fe6745aa610157627c9058344c2ecc0918b5715c4090003fb49dba1c8a8259e928fc1ef4c4ab3d51d4c580d0003f65b8303be36804e98a3f48691cdb01c37543017cd93ea6555c0b099d3149102c435064f7da30347ea622072ac7c8e9937,
0x2a000fd9fd10a048b721a2d2101943297e86d991b2424a91e17d312464a02a1fa3ee8150382d406828099d24cf17cf3a194dc5f843812000472159cd2e004c001fb3fa7f8df3c475206c9721d2d88a6c89b995a7a51fb2865282a98c11646c9016923250f25ffa053eb4f0fba19b2b548ca8120007f80501337c0490e888014000fd9bc0228650f8bb3df29ceb36e41f17d0281595872c61b283908d97601aa628fd2381237435d488120004a01753f,
0x714a2804a6c78e298b821a7ad2703b8071682c9042b1a100e8e11ab2fc008001fd012041088090007ecfea1c93b0a0b802d8bef14e6a630b481c0106a0b8ab4010003f67f49192805d505941c85d80690e1d64340708f92e8506c816aefa208cdb401c0007ecff3f406c496bea335e0131ae82b092815380223ee3758081c000070d912e06c06919af0434131ae82a092068003d55de8ce8801c0000d87723303400261bac36c720e5a4746d4c41b02e,
0x27c726540070000280132f8980319433192f31003885434101fa1b683049d23a2917a125aea3382002491928a20bdce489048ca00fa802000648d982f012000e41b45d801c0700f05f208e100700048c9402e034870eb21a00efd01b36b24b06119a361223fabac82a8f66003800987274038003fc048011be78806cde12e92e6e59823f65072298aec5e648c9451036aa40010002dc6d00a81ca6291cdb11f25d646a0b28390719762ef0fe009eaa33,
0x6448498a6132073d6a1d83a276cbf80a0007f84280777c2203021d37c01c001fb3fa7f8039be018f11d481b25c874b62293732b4f4a3f650ca4e320a82202591b2405b01de4a0509eed69e1f7433170b52dfa2a01c001fb3fa5b8b4a1a650ca420323648fd0db12524e91c04d7d00f0bcfba0540e0b501a0a026748b826783117cf3a294389b815af97260289f12b20601c000563a0be10719901400226331989061148bd092d751998f20a0bd07482,
0xaba0bccca40486dda1e9b225ed08a18950220020280905e8fd21a473747082c0ae2e85aa531c813418626aec0511695c00e0007ecff1be0186f008a193de1cceb36e41f17d0280e80a02417a3fae46ea4200c0007f405330a8259e92b3192f6447bc2241c6d0a19991de90d7c31602e03800328390bb00712b01490d238ae014000da85f2d48d4131f725e038001fd3fcce8958262d530877d14a2a0c1d8a334307d4769f231c664caa8251282d2018b,
0xa6a83da0a054100540700065f13198c9700600c0000c2dc180da00e65f13001b31018000fd80e022722a0c5b2d3644f7d1e7a4f090cd3922803c131b63324bc95a4748040a7600e000bb008a1aa3c8729c2054107508b01398f101ec2a80220000a96a0263e0091990b018513a893ee0c0978ed0260025400f04c664978123ee8d40a8002d43e00919944e0c0fa8130007f57c5350cc39c5f0120007ecf7bdfb465c26234e438814e78298be95907a11,
0x8b49fd108a404a7420c4bc4062f81a1ce4c204c00514908048001fd480be00b8113845f84ac3d41e9c0288110000bc08d4d812dc66217e83040147011000be69f0f006a4ad380fe87a254088003fa45013450684be107a7002f17da0af901e0028f2194383b00745b7a4450078268a0d092020f1133b2750f846a038001c8078a09ad00e2d43e0bf01140a820fb8130247d0ccbc66d40a0681d56c0038000511e0845dbd35abb1400880022809a28342,
0x1d25cb716c6606f8de3a943287ceb4a779083c0545f40a028001fb3faf10da011364038971253b2e85d657d39072d7603c01f704b528405a09502c1f3ee0380024348e6642c1b615c0bc9712fb222c6a09c85d92a0b50120c28722c828060044001b225c496be80e2d2868e42ec07803cb544d0228728a0128126652001369c7088041851c0380017e12adda1e8514e004c0001133216030c503845f8092f90260c0f21e78b4abc088003fcda814178,
0x432798eb45fa4a8143f05b5714c4958264d66657c01762cc60778020005a4ba1d604c8641050c144420040003f601c970bb4ac73cb39d64326f0b1bd204c0ea994e980a01c001fe0026f8b49d675487003800002ca194b4767ac8d9232b64ac987ac32006000fe8018caef0b552504c764eb2194386f0699630406d22dbaaa72008001fd002efdfa8089571440100701800c054050120bd21a477ec1605716a94d1344d061570daa2d1da9d6004001fe,
0x48a48a819e33286c154aab41a084048003f6005943298a4c8d924243e090d2392f15c0200000180b4c674a4348efd8574a38a458e808070007f4008022cc5a1de003661506c892200e586999653686519a1cf6ca959daa0f0105a6809d93ac09a3a8674cb014010003fa7f8009be378f110c9e63ad17c3f2054ca16cccc05570be09581762cc60778080007f4ff00100400d98541b22488039618b74ccb29b4328cd0e78f76ca959daa0f0106f8de3c4,
0x9fa850cc80a0007f80496337c028001fe002598b43bc0146f8de21901950404cb048af10041e680aede748378d602000001650ca5a3b3d646c9195d4964b2c12292264c3d61d12e76c030005412c32c27f8090007ec0086c010025e24ff492cc2a09673cc7da9992240acd0f1994106d9557a689fa6640400000e028040092d2028001fb00258d21328653149a3b3d646c91959f0a92c94934b0244c987ac3a3f4ed8a380a0007f80086c1f0022a0973,
0x14a29ca280a00000644c57b0321c040000026b40132f650ca5a3c6567a00c06323648cacd854964a8452f4b048a3d61b802000004010080151963fb80a825aa92cb004c03e2db9b01c008000010411c68612f01e000fd8013df3fdd51b043883508bad01c0000080a650ca5a3b3d018c8d9232b36152592a114bd2c1228f586e028001fb3fc00598541960914911e3014651cc2a955716e99965042cd106b653604ba81cf33cd49502bb755e20d0e422,
0x8c35f0b505811290007800002ca194b4767b14991b2465752592cb048a489f83261eb0e8f1a1c0140309700e2cc03ebe9f740b17d08ab7870e92322f701c00000c05a8603c001fb1835aebec0501c000fd9fd002cbe26328652d1d9eb23648caea4b25960914913f064c3d61d4583c66310e00a913510041711832324200c25d5f6b224348e2b9f4a0a05a822b300800000619bb60180000442291886c341ed3eaa00040006740061d98874623d5bab6,
0x26498978262d42000aa190355f5a31ef2e85846d19455604c000010133fc971942ca79954aaf3e87d83e28940a1627e81a00005404994a02aac6c015000006beb463cc5d1078dc02a00202d319d3299239b7026000fd9fe00259a2dd133df3fe0c19466658db28da0e32f50681101e8650e06d09a59c450864ba0480000101f08826d2501e001072c332a0440000f80b462748377ec5a8078000035f40799558708a9296aa0e098e812b01e002074e9,
0x5568a4ca4962c201c001fd46e8d0ec8120007ecfe80125c024b4a342cf496569e33cc7d8e7cbb2c283d029d232837016883552abe5bdc6036498978ba01c000fe8013b28de569612ca6528d009000021ddc79010000fd80101003998541960914913f03c6048608132d006c9781a04c0267f92e02a6519a9653cc86557b343ecd9502a689fa6640400080b4c674a4348f1ac571207d31cc0d8003f67f897d7d68c098f79742c2368ca2ab034000fd9fe,
0x3fa7f800cb296afd8ec8e215259e599d2406020001fe25d2b4b09653291e0e7aa9556ae0b48211b12dc038000040200732f00e008000018ca00c07000002cc2a0c9b960488091e300e03a56c5b00e000fd9fe00204d14aa9328cccb19616ca368f787197a8340396602203d0ca1c0da134b39cf114974038003f601c6081a00e000ff001830584ca2ab042369069693ac1350e0130007f4ff405a633a521a477ed1ac5716a3b528c03c0d448368712db,
0x118688ab0843b48292902303c83cf345f23e2752d84a00aa64028003fc0047e12248a4ba7fd313c65862d96548e6523c4f3552aae92a0596c084dbadc99003c001fb00331417122a6291c0381235a0209700f176958e79673ac20a63a088810fd540070007ecb096532873d5c2560b681414c744325a4de00f0007f8db1be2c6020001fe00278c03813552651999632c2d9438a0d0105980880f3ac1350e0070007f8b3d2539e22a1125d4321b407800,
0x2a0000096349a6f0dca1943e8fd225312464a07f0112cd36cdbce525e044001fe0234965cc2312e75d14d14b1d2f46d8110007ec00ce40fb1bc08a2904683e2fa054101dc8f8ca7af36c65cde02200000cc0a0b2e4b50110007ec009e300a7bde6398b1647cca1673c058dcd2194381b5e4805000004b0c5b2ca644ca1f448691d5c2a9556ab2674b69806a8dbbf000a4bc91928b3a1acba16a1b12e50c8050007ecfe8017ec5aa808d843287e61484,
0x406230b38520fa95c028003fa004b19693223a4292a898f0292fcd240a820b284322432867a5a022000008053fee70d69aa0225862d96532265293b7f486aa15c2ac2d2f49288690904a00d21943931c373b7880f35040050007ec0d1b78b825cf80bc2d14012b01a0007ecff0017e72d91482304483ec445f03ad7502a080b60508fa890863192da5674e0680000102264693b7f5505a5e907998f3900abf39b6599ebced18c8a66b01100000672c5c,
0xa2ab957102300e000ff00165ecc2a080700a0687e12248a78c0d8da556651999616ca1c50680f7ed43274cb232a59a6c805000004b19697a4651fb39855316e5b01b0007f800cae4567fcf181a2c65a5e91913288fd23b98558aa43145b08d2da6021c37e6ea88b19034000ff0da556651999616ca1c50680f02b3a5f9cb232a59a6c81a0007f4ff16a968655080373b40409aa6d1fc388ab00f0007f40080f00a8ac991ad354044de52743287cb0875,
0xd67c2c481a000ce800994848cb95624348eae0cbb272b6658578ad6764b0d401d000ce9a981a0396aa4219b338580cd1c1676070001fb3fa7c2b224759406cdbb4b4140b45b208acc4ccca81c001216c4995036000fd9fe002aa55582141ae917baf5076068c905dac886cf801a000b29564408f88220501a00000629543a628fc07995adeaa4b34c001e000fe801267530dd16a86a3a97a83e42297a1b80f0007ecff0da37caadf8195a986e8b5514,
0x4a03c003276a6cb80d00000365e2981cb03364c918dadc03c000011f84892298c3c60280612e01f1322c01d6a6068b8825b2f6066c992ade0300033a7ec6cd239b704a66cce1603347059d825000005084568a90893f02500165ec0cd932a0700033a0340940e1ec5007d0135aa90866cce1603347059d81a0007ecfe8013e07e2b201b48e6dda582024082941b9f38ee690998032a210998260007eee73f63e006c128003f6005cc2a955606ae73f6,
0xa2a1f80e0220e4911f6ac9902ee51b026000ce800a0d4c0e91aeaf5466ee4c72cf7fc118d51a908aa980e00089916007928392072a200f000ce800af75ece91c0bb931c8350895b819098cb0935142388c43c04a0019d001336670b039d3348cd1b2f6a90cee0583b3926a2a52cf038000fd80101e072cb9f0ac9216c4a473395626583b46d50a0580f0007ecfebf636691cdb81c9087c1a5a0a05a822b301c000ce8cd99c2c0668e0b3b038000b880f,
0x6a400c0000169653141af573ee912f02a000004133f68345aa8a1203e4811038e669abd507ba484c9794539f04c002a64d4adc098000012464a0131663eaa08120eb3c85a81445f84c79d4d45c04800000c3856e0a000001318d6dc0a2b4668d8d540b56d52813800002a01410eb04e5a92b1d010e87c1245c196815e6c0a87102d67a36772090001fe0033680e022048911f6a03902235488240007ecff0019807c11492fad6655549e46b6a00fa968,
0x328c97c5b9ca03c001fb3fa020c8a4798e3a4b4d25b2618e2d92f3e0030000012c658670cd501000000c9b74b2b909003000004010038caef197d41937494d6805432870de3b72c66d0045313643f00100000291dea808a6ee01091e601000000bb43ad1c9093c436085d06a11774cf0028003f600402b28652d1d9e803646c9195d4964acb1930f5874870061890340941d80f8a409c12543a6268921a4704c59a601f00546dea64b2996ae119a94,
0xb458541399512e48cf81443e8146b029764df2b000d0007ec0ac5c8b67c00a8003fafce1196aa4a0547496162e645ea80c0007f50c80c7e69186983a3b403d1219501064680d2733e90d23bd51e8ae1159ff36e598b983925e7d03e0655128140a00800003cc8d0147e3580780000258cb08d69c403c001fd002030cace90745a8078f236e91cc8b332c6586703659c28426e82b23562e719e02e659e7aa740a4030001fd3fc1c47120d4da04015800,
0x8b766a6e0100007f80087e7921e00f1204b9394f01612350586d2ab05a0000082d7ec6dcb5514a2a84cd11743728acff9e300e4683534000e000fdce9059530ca9a23e1340b5174a2a6e51902d00000491808018034b5514a2a4bc31a47322cccb19616ca840cacd5a252b8068003f67f80ace932a0b2601f0452aa4979e41b72f4069912c7634dc80d00090d23bd55700340680000259a2dcdb058000fd8019807c1ac2295524bd0686301a5a26d9f5,
0xc0000082b95c6aa692cf6f801a882f500c000b51d70566e4b1d0105e0026ea32056000db81525e5aa8a0100007f40080da628fd21a477aa04263beb1d25a4b3d25372358318ea456fc0999e33e8050169953293a5999617ecd96c582b01a002c9aa98b7300168003f67f800d0c448c4cca82357164d54aab41f16c3e0da3cca24350140ca8140a0003f67f4ff00100efce8648436e5a8d11d72e8955291b91ac8adf81e304608907a0d8be0410402d,
0x4483e2fa0803c59a2dcdf9bc018001fe0021f93001e0f04827296182cab1558a01b49708d1e003c000fe9fe8465aa929bf1d2c641880000201a98991246cccb19616ca0c00a96a3ae840cacd53546e5630060007ecff0019d20b25b4db32a7c2c6a292d04bcdc9d797b6386d8300007ecff00147e91c039230213a4164b632a7c114ab45524bcf202f0e562106b5d466018dca2b3fe78c030003fa004b196933e3a4031d72d04066da806f8012882f5,
0x47e91c038070007f59d00143802298a3f48731dea8e9466facb49b945678cd182d242650cb98e2c35b0040003fa0040621943834c1d008a628fd21a4798ef54db8e92f0facb496726603cdca2b7e078cfa014018000918080100000680c062030001fb3fc00698bf647e91cb548436e75cd12554a45d0dc8d6456fc0f182304483e2fa0803c59a2dcdf9bc034001fb3fc00406a1c00cfce07031a62fd8d141a47e5a8ba1b91ac75d159ff7e0948f1823,
0x8ab3050e0258c809c03c4c8b0726a219b338e751b5480850c2a1247004000fd8018a409298d43486688131663e13001541aa9806e65ab8466a51a90070007ecff33a002cbd9854124e4d2c8cb098200c031a001965c04007059531ff1f098006c97a29552790068db0e52f40799133acb95a5886ba8ccc732a656cb0030002c65841800f0005a8179d7b1c03400001018054b50083ae01c9181048e645999632c3189b2a1032b44cd51b958c03000531,
0x108828030003fc0040412325e7d4df8722d08367c5150fd60c1581c6ba6a851a3356cee4040003fc68ab402a9967d4392332d13e1aed83010000008fc244916b4c313187ea65a3346cbd9aec0b8c8a0d2fb9f00e0019d0010051322c16f2da0189124524e78e1d01d91866cce4b830a65da424300c0019d0013131550e48c04a66cce46473a8daa440b86150923806000ce80080200cca194b478cacf591b2465752592b2665849c9a0f503564658189,
0x3fa004015150566a8d81b9576468b484b0a4030078000048acff82b3287c63eab801a00000a5f81410d0400c0007f4ff0010105a292cdb116128b2d0272487c718700a497e0520541010c8f8ca19e9680400000200a8a87e0566a8d69b0372aee0b8a30e0aa40899401000000c259a06a8ca22b00e000fd9fd0020099432968ecf591b24656c959332c1ea068034522c4592601f0453568039898aa87012c6404ea000412826a68ab44cb3ea8ccb435d,
0x1b4b79f8023010000fe8023b4af4d5d9b56e030001fd0046f50fdb72d01f8ed2bd35d05c040003fc008c8a3f48691c03bf398cd50dfcfc3753250412348d6ac038003f67f4ff0013e1302ad354452d540392825e36c3920d0108650e4c70dce58b40f20e03a4b4c913728acca1e355201c001fb3fa7f80080826803cb45259b67d4458522cb4094039223487c0680c1ac6a95401f4060417082341eb922f8cf40a02000001328aa6849e3008c3008000,
0x6964811496804561d0e14401a00154aab0d603000001a82ca194b23649524030003fc004010068caef24dc72700cbcb5168a4a58804072040fcc038fc9ae00e57165750848018003f6005069b0424854f78080007f80080237e6e81023f36449cd6805432870de91b08201c001fe0020080332fa38588b20071f8489229943c6e6154aab2cb3025b06b37e6e899a440108650e1bd03046c2096800c000fd9fe0020080411b0185a292da8a07469281b6,
0x432870de35876e5a5069443b2120269200e04b86d8f20a12f4b429a411340fa88b3a8a08a70049ce595e73ca99ad5e9a8040007f59d00200c758b4967a4b5b6ae1cf8f6958c707e11e4d4c40ea60403c001fe00200a481bf488034079d62cf494e78103ae1f92b0a135caf40600d0007ecfe80100c4d48d884406828e90784100a62fa5641e6b411dc6020000012194386f5f011b01e5a02080f0007f4010ea3b546d7ca5003203c001fb3fc7c260020,
0x2ca04e8d12e01a0019d00100401801cb024449cd69bca5d695db85925c798c72fe11e620068003fc00403003960488938209ea1a1ac08b1c07b506b9209a474970e300865004aa937878d890070000080300396049e4dd19a70f44b2a053ec010001fd0020080300398a0b89112701ccbe8e1622c8011de49b2d1494d68073b2759f9a19438080de35876e834d812e02c798018003f67f4ff001004018ca00d9d2fce5b1f0452aa5aa9e31426940900f,
0x13e03c001fd3fc004010060072c09112737e380790ef9dad55222f9452aa4d2cd002e78c091b4379578b48de01e000ff00100c00e5812224e914f1b98552aacb28211b0834b484da060340000100c00e581222d1494022453c6034343580186524d808008000ff00100401801cb046a154dfdb88e28a44dc1801a000fe9fe00401801cb024e76403a35883240df9bdb708fd1480d9366d2d283325c012db804000004030039604889399401a04a4b1e3,
0x40300396049cd69b078895a5b9f60fce1c8e8e7016000fe9fe0020080300396048893a1943802c023bc328034078e10221c8790ef41abe5c98142d21349700935a6d008311008000008060072c091127378360092ab3c6050000060072c093adb0286f008969022000fe80100c00e5812202443ae31e31080308b814000004010060072c0939ad76e041d8da5a584b9040500220000300396049e3aa5639e21cb2bd7020000fd8033e0d6007920,
0x960488ca398552aac0616504204681a0d7e06c0088003fc00403003960489de194730aa55580c2ca085068117e0b68d806901e9107000f00000ee1db802200003003960b7279cc840a03c001fb00201801cb024449ceb1692cf494e7bbc3280510f80b01a048d6a560fc0a48da081cc39d8b00b0007f8008060072c0911273c6aa5558130424ba5b9e655e034001fe00201801cb024449c390e01c6835c424040a821a220f016048f19e655204c9700b,
0xa4a6b4029d94328708a00746a014001fe002008030039604880532f008588b22453c602e4dc710104bc390080007ecff00200c00e58122014cbe8e0042c4590089942d259e92aab018368934f31068140580000201801cb024449d9432968f1959e80e646c9195a45658c94f18f564d0e80d21c0140963202886f17d2fa5e41102dd243946cad9dc80a000004010060072c09112765f470b116400802d229e301f49425011936014020003fc00403003,
0x8588b200800a650038092d259c0a1cf43287c06897024cf8390e335a6d1e24b77109595c2080fd57c8e8db1ce4998b51402ec44008003f67f4ff00100401801cb024449c0532fa38010b1164010014ca0073ac7650ca1c0ce3c8390ef41abe426b9325c024d69b4020c45c89f0938498b28db252024001fd00401801cb024e02997d1c008588b20082d1494eb1d94328708a00746a01c001fd0020080300396049c0532fa38010b1164010ef24d968,
0x3fa7f80080200c00e5812224e02997d1c
]
private def chunks_0_3 : List Nat := c_0_3_0
private def exp_0_3 : List (Nat × (Nat × Nat)) := [
(0,0x0,0x0)
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
private theorem chk_0_3 : blockCheck 11 11 2047 127 1052 74 0x10000000001adda000000000001fc000000000002d800004010000010418000010000000000666660000000660000042466400300000000004200606440441118000140b90c80000000000000010008600800800003bb0000000391099b000000903000008008090031200321212b3104d001220dc88e040400000000000000000000000000018400401100010000000010011000800000001811111111019102062001122844600000002000000000000000000000000000003000010000130000000000320001000301003001000100000030031032203001000258000404b24020020000c0302ba39cd985000000740638801040004073a00400010022602639610000000030032030c508000000000000000000438d0c2c18000400081010020800800ceceeeeee0020020028ecceccece0400020910ceeccceef0c38e38d3fbabb82022a208a00000a38a282208080333b33333111201018f00228f0c93cf14404c14c10019ffd9ddd9ff8000000000000000000800000800200800820000000000000000000020800000000020000000010000000000008820000000200020a3080092042002081006b230323a3130bb333b33031333030113b333233003670200001283a3123ab95512044303331002323333333333b2a233322200333230033b2333b18d85c44dfaff3dff53e0f5ffe0 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffe40b0fe287fde7f5c3d4d07a4e3ffaf7f7fef6bfdd7fb7fefab8ebafeb3f4bb21ff55606ffdcfd2634ea8221549fdc01bb8fca0ed46f5b21f96cbe6e3f7debe647bb4e5adb474912409fcffbdcf291bbffd300f7e7eb226bb2a325f F_0 known_0_3 chunks_0_3 exp_0_3 = true := by decide +kernel

private theorem refute_cube_0 (a : Nat → Bool) (hF : ∀ cl ∈ F_0, validCl a cl) : False := by
  have hk0 : ∀ cl ∈ known_0_0, validCl a cl := by simp [known_0_0]
  have he0 : ∀ cl ∈ exp_0_0.map Prod.snd, validCl a cl := blockCheck_sound chk_0_0 hF hk0
  have hk1 : ∀ cl ∈ known_0_1, validCl a cl := he0
  have he1 : ∀ cl ∈ exp_0_1.map Prod.snd, validCl a cl := blockCheck_sound chk_0_1 hF hk1
  have hk2 : ∀ cl ∈ known_0_2, validCl a cl := append_valid hk1 he1
  have he2 : ∀ cl ∈ exp_0_2.map Prod.snd, validCl a cl := blockCheck_sound chk_0_2 hF hk2
  have hk3 : ∀ cl ∈ known_0_3, validCl a cl := append_valid hk2 he2
  have he3 : ∀ cl ∈ exp_0_3.map Prod.snd, validCl a cl := blockCheck_sound chk_0_3 hF hk3
  exact empty_not_valid (he3 (0, 0) (by simp [exp_0_3]))

private def localBin : List ((Nat × Nat × Nat × Nat × Nat) × List (Nat × Bool)) := [cube_0]

private theorem refute_localBin : ∀ c ∈ localBin, ∀ a : Nat → Bool, (∀ cl ∈ localClausesOfCube c, validCl a cl) → False := by
  intro c hc a hF
  simp only [localBin, List.mem_singleton] at hc
  subst hc
  exact refute_cube_0 a hF

end R45Leaf

set_option maxHeartbeats 0 in
set_option maxRecDepth 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 :=
  R45Leaf.refute_bin_local R45Leaf.localBin rfl (by decide +kernel) R45Leaf.refute_localBin
