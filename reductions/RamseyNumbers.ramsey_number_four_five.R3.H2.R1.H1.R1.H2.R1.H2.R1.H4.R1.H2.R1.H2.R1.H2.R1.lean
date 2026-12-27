import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1

open private ReplayGoal checkReplay replay_sound pairPermsOK refutation_sound makeCNF permOK FixedA column coverFixed cubeLeaf cubeSplit replayStream replayStream_sound compressedTrace rawTrace makeRecipeCore recipeReplayStream recipeReplayStream_sound recipe_sound from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1


local instance (a : Nat) : DecidableRel (FixedA a).Adj := by
  intro i j
  change Decidable (i ≠ j ∧ a.testBit (column (max i.val j.val) + min i.val j.val) = true)
  infer_instance

private def ps143 : List (Array (Fin 8)) := [#[0, 1, 2, 3, 4, 5, 6, 7], #[1, 0, 3, 2, 5, 4, 7, 6]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem permsOK143 : ps143.all (permOK (FixedA 179651744)) = true := by decide +kernel
namespace CheckpointKernel
private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v
private def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
private def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2
private def allBitsBelow (nv : Nat) (c : Nat × Nat) : Prop :=
  ∀ v, (c.1.testBit v = true ∨ c.2.testBit v = true) → v < nv
private lemma testBit_bit (v w : Nat) : (bit v).testBit w = decide (v = w) := by
  change (1 <<< v).testBit w = decide (v = w)
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
private lemma testBit_lor (x y w : Nat) :
    (Nat.lor x y).testBit w = (x.testBit w || y.testBit w) :=
  Nat.testBit_or x y w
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
      have hkp : 1 ≤ k := by omega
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
theorem resStep_sound {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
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
private structure PackedBits where
  value : Nat
  available : Nat
  blocks : List Nat

private def PackedBits.read (s : PackedBits) (n : Nat) : Option (Nat × PackedBits) :=
  let mask := (1 <<< n) - 1
  if n ≤ s.available then
    some (s.value &&& mask, ⟨s.value >>> n, s.available - n, s.blocks⟩)
  else
    match s.blocks with
    | [] => none
    | h :: t =>
      let needed := n-s.available
      let value := s.value ||| ((h &&& ((1 <<< needed)-1)) <<< s.available)
      some (value, ⟨h >>> needed, 1024-needed, t⟩)

private structure ReplayEncoding where
  scheme : Nat
  small : Nat
  large : Nat
  distanceBits : Nat
  countBits : Nat
  windowMask : Nat
  dictionary : Nat

private def ReplayEncoding.header (e : ReplayEncoding) (code : Nat) : Nat × Nat :=
  if e.scheme = 0 then
    if code &&& 1 = 0 then (0,1)
    else if code &&& 3 = 1 then (1,2)
    else if code = 3 then (2,3) else (3,3)
  else if e.scheme = 1 then
    if code &&& 1 = 0 then (3,1)
    else if code &&& 3 = 1 then (0,2)
    else if code = 3 then (1,3) else (2,3)
  else (code &&& 3,2)

private inductive BitStream where
  | mk (cur rem : Nat) (chunks : List Nat)
  | compressed (encoding : ReplayEncoding) (input : PackedBits) (history back pending : Nat)

private def BitStream.next (bits mask perChunkM1 : Nat) : BitStream → Option (Nat × BitStream)
  | .mk cur rem chunks =>
    match rem with
    | 0 =>
      match chunks with
      | [] => none
      | w :: ws => some (Nat.land w mask, .mk (Nat.shiftRight w bits) perChunkM1 ws)
    | r + 1 =>
      some (Nat.land cur mask, .mk (Nat.shiftRight cur bits) r chunks)
  | .compressed e input history back pending => do
    let put := fun (k : Nat) => ((history <<< bits) ||| k) &&& e.windowMask
    if pending = 0 then
      let (peek,_) ← input.read 3
      let (tag,hsize) := e.header peek
      let (_,input) ← input.read hsize
      if tag = 3 then
        let (copy,input) ← input.read (e.distanceBits+e.countBits)
        let back := copy &&& ((1 <<< e.distanceBits)-1)
        let pending := (copy >>> e.distanceBits)+2
        let k := (history >>> (back*bits)) &&& mask
        some (k,.compressed e input (put k) back pending)
      else
        let (data,input) ← input.read (if tag = 0 then e.small else if tag = 1 then e.large else bits)
        let k :=
          if tag = 2 then data
          else ((e.dictionary >>> ((data + if tag = 1 then 1 <<< e.small else 0)*bits)) &&& mask)
        some (k,.compressed e input (put k) 0 0)
    else
      let k := (history >>> (back*bits)) &&& mask
      some (k,.compressed e input (put k) back (pending-1))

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
private def runSteps (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (steps : Nat) (chainFuel : Nat) : Bool :=
  match steps with
  | 0 => false
  | s + 1 =>
    match st.next bits mask perChunkM1 with
    | none => false
    | some (dstTok, st1) =>
      match dstTok with
      | 0 => false
      | dst + 1 =>
        match st1.next bits mask perChunkM1 with
        | none => false
        | some (firstTok, st2) =>
          match firstTok with
          | 0 => false
          | h0 + 1 =>
            match runChain bits mask perChunkM1 t st2 (t.get h0) chainFuel with
            | none => false
            | some ((p, n), st3) =>
              match Nat.beq p 0, Nat.beq n 0 with
              | true, true => true
              | _, _ => runSteps bits mask perChunkM1 (t.set dst (p, n)) st3 s chainFuel
theorem runSteps_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps t st cf, t.All (validCl a) →
      runSteps bits mask perChunkM1 t st steps cf = true → False
  | 0, _, _, _, _, h => by simp [runSteps] at h
  | s + 1, t, st, cf, ht, h => by
    unfold runSteps at h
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
              rcases p3 with ⟨⟨p, n⟩, st3⟩
              rw [h3] at h
              dsimp only at h
              have hcl : validCl a (p, n) := runChain_sound ht cf st2 (t.get h0) (p, n) st3 (t.get_all ht h0) h3
              cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
                have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
                obtain ⟨v, hv⟩ := hcl.2
                rw [hc1, hc2] at hv
                simp at hv



end CheckpointKernel
namespace CheckpointReplay

private def evenOdd {α : Type} : List α → List α × List α
  | [] => ([],[])
  | [a] => ([a],[])
  | a::b::cs =>
    let (left,right) := evenOdd cs
    (a::left,b::right)

private theorem evenOdd_left {α : Type} :
    ∀ (cs : List α) x, x ∈ (evenOdd cs).1 → x ∈ cs
  | [],x,h => by simp [evenOdd] at h
  | [a],x,h => by simpa [evenOdd] using h
  | a::b::cs,x,h => by
    simp only [evenOdd,List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (evenOdd_left cs x h))

private theorem evenOdd_right {α : Type} :
    ∀ (cs : List α) x, x ∈ (evenOdd cs).2 → x ∈ cs
  | [],x,h => by simp [evenOdd] at h
  | [a],x,h => by simp [evenOdd] at h
  | a::b::cs,x,h => by
    simp only [evenOdd,List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (evenOdd_right cs x h))

private def loadBalancedAux {α : Type} (base : α) : Nat → List α → CheckpointKernel.BTree α
  | 0, cs => .leaf (cs.headD base)
  | d+1, cs =>
    let (left,right) := evenOdd cs
    .node (loadBalancedAux base d left) (loadBalancedAux base d right)

private theorem loadBalancedAux_all {α : Type} {P : α → Prop} {base : α} (hb : P base) :
    ∀ d cs, (∀ c ∈ cs, P c) → (loadBalancedAux base d cs).All P
  | 0, [], _ => hb
  | 0, c::cs, h => h c List.mem_cons_self
  | d+1, cs, h =>
    ⟨loadBalancedAux_all hb d _ (fun r hr => h r (evenOdd_left cs r hr)),
      loadBalancedAux_all hb d _ (fun r hr => h r (evenOdd_right cs r hr))⟩

private def loadBalanced (depth : Nat) : List (Nat × Nat) → Option (CheckpointKernel.BTree (Nat × Nat))
  | [] => none
  | c::cs => some (loadBalancedAux c depth (c::cs))

private theorem loadBalanced_all {P : (Nat × Nat) → Prop} {depth : Nat}
    {cs : List (Nat × Nat)} {t : CheckpointKernel.BTree (Nat × Nat)} (h : ∀ c ∈ cs, P c)
    (ht : loadBalanced depth cs = some t) : t.All P := by
  cases cs with
  | nil => simp [loadBalanced] at ht
  | cons c cs =>
    simp only [loadBalanced,Option.some.injEq] at ht
    subst t
    exact loadBalancedAux_all (h c List.mem_cons_self) depth _ h


private abbrev Clauses := CheckpointKernel.BTree (Nat × Nat)
private abbrev Patch := List (Nat × Nat × Nat)

private def replayChunk (bits mask fuel : Nat) :
    Nat → Clauses → CheckpointKernel.BitStream → Option Clauses
  | 0, t, _ => some t
  | steps+1, t, stream => do
    let (dest, stream) ← stream.next bits mask 63
    let (first, stream) ← stream.next bits mask 63
    let (clause, stream) ← CheckpointKernel.runChain bits mask 63 t stream (t.get (first-1)) fuel
    replayChunk bits mask fuel steps (t.set (dest-1) clause) stream

private theorem replayChunk_all {v bits mask fuel} :
    ∀ steps t stream out, t.All (CheckpointKernel.validCl v) →
      replayChunk bits mask fuel steps t stream = some out → out.All (CheckpointKernel.validCl v)
  | 0, t, _, out, ht, h => by
    have he : t = out := Option.some.inj h
    exact he ▸ ht
  | steps+1, t, stream, out, ht, h => by
    unfold replayChunk at h
    cases hdest : stream.next bits mask 63 with
    | none => simp [hdest] at h
    | some d =>
      rcases d with ⟨dest, stream⟩
      simp only [hdest, bind, Option.bind] at h
      cases hfirst : stream.next bits mask 63 with
      | none => simp [hfirst] at h
      | some f =>
        rcases f with ⟨first, stream⟩
        simp only [hfirst, bind, Option.bind] at h
        cases hr : CheckpointKernel.runChain bits mask 63 t stream (t.get (first-1)) fuel with
        | none => simp [hr] at h
        | some r =>
          rcases r with ⟨clause, stream⟩
          simp only [hr, bind, Option.bind] at h
          exact replayChunk_all steps _ stream out
            (t.set_all ht (dest-1) clause
              (CheckpointKernel.runChain_sound ht fuel _ _ _ _ (t.get_all ht _) hr)) h

private def applyPatch (t : Clauses) : Patch → Clauses
  | [] => t
  | (slot, clause) :: rest => applyPatch (t.set slot clause) rest

private theorem applyPatch_all {v} :
    ∀ (patch : Patch) (t : Clauses), t.All (CheckpointKernel.validCl v) →
      (∀ e ∈ patch, CheckpointKernel.validCl v e.2) →
      (applyPatch t patch).All (CheckpointKernel.validCl v)
  | [], _, ht, _ => ht
  | (slot, clause) :: rest, t, ht, hp =>
    applyPatch_all rest (t.set slot clause)
      (t.set_all ht slot clause (hp _ List.mem_cons_self))
      (fun e he => hp e (List.mem_cons_of_mem _ he))

private def checkChunk (bits mask fuel steps : Nat) (t : Clauses)
    (stream : CheckpointKernel.BitStream) (patch : Patch) : Bool :=
  match replayChunk bits mask fuel steps t stream with
  | none => false
  | some out => patch.all fun e => out.get e.1 == e.2

private theorem checkChunk_all {bits mask fuel steps t stream patch v}
    (checked : checkChunk bits mask fuel steps t stream patch = true)
    (ht : t.All (CheckpointKernel.validCl v)) :
    ∀ e ∈ patch, CheckpointKernel.validCl v e.2 := by
  unfold checkChunk at checked
  split at checked
  · contradiction
  · rename_i out he
    intro e hm
    have eq := beq_iff_eq.mp (List.all_eq_true.mp checked e hm)
    exact eq ▸ out.get_all (replayChunk_all steps t stream out ht he) e.1

private theorem empty_clause {v} (h : CheckpointKernel.validCl v (0,0)) : False := by
  obtain ⟨k,hk⟩ := h.2
  simp at hk

private def unpackLits (width mask : Nat) : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, p, n => (p,n)
  | k+1, word, p, n =>
    let lit := word &&& mask
    let bit := 1 <<< (lit >>> 1)
    if lit &&& 1 = 0 then unpackLits width mask k (word >>> width) (p ||| bit) n
    else unpackLits width mask k (word >>> width) p (n ||| bit)

private def unpackEntry (slotBits litBits : Nat) (word : Nat) : Nat × Nat × Nat :=
  let slot := word &&& ((1 <<< slotBits)-1)
  let body := word >>> slotBits
  (slot, unpackLits litBits ((1 <<< litBits)-1) (body &&& 63) (body >>> 6) 0 0)

end CheckpointReplay

open CheckpointReplay

private def c143_12input : List Nat := [0x2041020208204200840820108100821020540002062000405400080580010448002028400404180082808010111002020a0040a0200821040100a080208110040822008801401002280201030042801008104201004840220048044005008280101030020220104040410808, 0x888020091004200a008041401004280202808040841008028201080440204088040411008400a010011402100180408030080206010500202021040400a08084021010104202004840420048082009010021202100140400228083000810500102050020406004084020810, 0x212041001408002281030008205001040500208060041040208202041040208208200841020108200821040a800040a800083080010450002046000406200080a400100a800200b000400e000811200104420020142004104400801880108030020806004020c0081404010, 0x4420040142008104401001880208030040806008020c01014040200888040091008200a010041402004280402808080841010028202080440404088080411010400a020011404100180808030100206020500204021040800a08104021020104204004840820048102009020, 0x500208021041000a082040210401042080048410200482020090400212081001410002282030008405001080500210060042040208402041080208210200842020108400821080a800080a800103080020450004046000806200100a400200a800400b000800e00101120020, 0x450008046001006200200a400400a800800b001000e002011200404420080142010104402001880408030080806010020c02014040400888080091010200a020041404004280802808100841020028204080440804088100411020400a040011408100181008030200206040, 0x80441004088200411040400a080011410100182008030400206080500210021042000a084040210801042100048420200484020090800212101001420002284030008805001100500220060044040208802041100208220200844020108800821100a800100a800203080040, 0x2041200208240200848020109000821200a800200a800403080080450010046002006200400a400800a801000b002000e004011200804420100142020104404001880808030100806020020c04014040800888100091020200a0400414080042810028082008410400282080, 0x888200091040200a080041410004282002808400841080028210080442004088400411080400a100011420100184008030800206100500220021044000a08804021100104220004844020048802009100021220100144000228803000900500120050024006004804020900, 0x21240100148000229003000a00500140050028006005004020a00204140020828020085002010a000821400a800400a800803080100450020046004006200800a401000a802000b004000e008011201004420200142040104408001881008030200806040020c0801404100, 0x4420400142080104410001882008030400806080020c10014042000888400091080200a100041420004284002808800841100028220080444004088800411100400a200011440100188008031000206200500240021048000a09004021200104240004848020049002009200, 0x500280021050000a0a00402140010428000485002004a00200940002128010015000022a003000c00500180050030006006004020c00204180020830020086002010c000821800a800800a801003080200450040046008006201000a402000a804000b008000e01001120200, 0x450080046010006202000a404000a808000b010000e020011204004420800142100104420001884008030800806100020c20014044000888800091100200a200041440004288002809000841200028240080448004089000411200400a400011480100190008032000206400, 0x1400210140042084008402801080300210110042012008400c010820402100480420208084040810801102101010420102084080210804042100208420011084000a108000c210200442008088400411080042210002442000288404009080041210a801000a802003080400, 0x21008100a010200c0204044040804808100301020810204012040808208100841020204204008840808088100811022001204080240804048100209020011204000a408000c8110005020400a04010140800828100085020004a04000540808018100083020a000840c00108, 0x11012000602420020481004090080812008102400220480014090800412040082404010480202090010412000282400030484001090100212004042400208480021090001212000142420004482000890200112020022402004480020890002112050010206002040500408, 0x20014202002840008508300009050001205000240600048220009014001204400240280048208009021001200a002400c00480840090088012009002400a004800c0090804012040802404100480120090802012080402402080480210090801012080202402040480108090, 0x4020420104084010810840082104010420102084008410800882100030421001084080210804042100408420011084000a1084002210200442020088401011080082210004442000288400031084001210400242020048400809080041210001242000148420005082000a10, 0xc0c10004181000830080106002020c10002181000430100086010010c0100218001043000108606000420a000840a001080c00210440042028008408801080500210410042042008401401080180210108042005008400601084020210204042020808400901084010210, 0x41000c04200180140030018006010800c01100180120030014006001800c10080180810030082006002400c10040181008030041006004200c10020181004030040806002100c00220182002030100406008080c00810180022030400206020040c020081801010300022060, 0x20084800050902001120100224010044800028902000920080124002024802002900a002102200420088084100810820082102010420082084010210820012101002420010484100050808006100010c2060000c0a000180a000300c0006044000c028001808800300500060, 0x44006010020c020009802001300440090009012010006403000180440030028006001400c00240180804030020806010080c00044180004430000286020008c020009802001300c0009014001200c00240140048082009000c01200840240028048020809020081204004240, 0x3010032482006482400c822801900d0032841006448200c88840194048032029006440600c802c0194204032810806408900c80520192402032404406404880c80130190601032082206402440c81048190109032003206408140c804281904030320206064001c0cb000300, 0x22405201480a490081490110290122052004c0a41804148208829009105204120a4042414800c8290205052010a0a4100c1480818290007053600006690000ce10001992000330c0006644000ce040019a0800328180064c0800c89100191120032414006405800c8070019, 0x4030920206124001c24d800029a40005384000a6480014c300029910005381000a6820014a060029302005224400a44480149050029016005201c00a4c040149208029209005208a00a4034014a104029120805222100a501201480a4029101805200b00a5081014a042029, 0x11200924140124058024807004930100924820124824024822804900d00928410124482024888404940480920290124406024802c049420409281081240890248052049240209240441240488248013049060109208221240244248104849010909200321240814248042849, 0x40481120290224406044802c0894204112810822408904480520892402112404422404884483008890411112012222408244480848890019112040a224021444820188901031136000126900024e10004992000930c00126440024e040049a0800928180124c080248910049, 0x60141208228240245048104a09010941200328240815048201a0901034136000226900044e10008992001130c00226440044e040089a0801128180224c08044891008911201124140224058044807008930101124820224824044822808900d011284102244820448884089, 0xa4004138400826480104c30020991004138100826820104a060209302041224408244481049050209016041201c0824c041049208209209041208a0824034104a1042091208412221082501210480a4209101841200b0825081104811220900a441248048240489048013209, 0x209006208a00c40340188884031404806202900c4406018802c031480406284080c5021018811203100a406248040c43008188481031202206202440c42018188013031060106208220c40244188104831010906200320c40814188042831040306202060c4001c18d800209, 0x20220a20244144201828801305106010a20822144024428810485101090a20032144081428804285104030a20206144001c28d2000318c000630c000c6440018c480031a08006290800c431001884a003140c006260400c44480189050031016006201c00c4c040189208031, 0x89000a38100145210028862005109400a28180144c08028891005111200a24140144058028807005130100a24820144824028822805100d00a28410144482028888405140480a20290144406028802c05148040a28408145021028811205100a40a248041443008288481051, 0x101822200b0445201088a1021114084222044844402908892011110c02222120444480888880911110806222004c444180488820891100912220412444042488800c9110205222010a444100c88808191100072236000147200028c600051c2000a32400146180028c880051, 0x205822010b044100e088081c1100078239000446900088c60011192002230c00446440088c480111a080222908044431008884a011140c022260404444480889050111016022201c0444c040889208111209022208a0444034088a1041111208222221044501208880a4111, 0x16082201c1044c042089208411209082208a1044034208a1044111208822221104501220880a4411101882200b1045201208a1024114084822044904402920892014110c028221205044808a0880914110806822004d0441806088208c1100918220413044042608800cc11, 0x122142100c28400985083008a10411142012228408245080848a10019142040a28402145082018a10103142000e286c00208e400411a4008231801047080208c90041186008232201046240208e040411a080822908104431020884a041140c082224410444482089050411, 0x89001438100286820050a4200a10c40142128028503005098100a11220142224028482805080b00a100e0142602028490405090480a1045014201a0284442050a0240a101481422030284016050a4020a14204142810828408905080520a12402142180428424085090110a1, 0x4034420206884001d10e4001218c002431200486820090a4201210c402421280484038090904812100d0242221048501209080a412148042421804484240890840312104112420122484042490800c9210103242000e486c00050e4000a1a4001431800286180050c8800a1, 0x16044201c0884c041109208221209044208a0884034110890422140484420290884406110802c22148044428408885021110811222100a444248048843009108481221202244202448842019108013221060144208228840245108104a21010944200328840815108042a21, 0x2402182180430424086084030c100261820c0230410446081048c10109182003230408146080428c104031820206304001c60e400221a4004431800886480110c30022191004431200887020110d04022148404421880884250110a060221302044224408844481109050221, 0x806282004c5041804a08208941009128204125040424a0800c9410205282010a504100ca0808194100072831200306820060a4200c10c40182128030503006080b00c100e0182602030482406082280c100d01828090304052060880c0c100581829008305081060a0420c1, 0xc08028290805043100a084a0141302028224405044480a09050141016028201c0504c040a09208141209028208a05040340a0a104141120828222105050120a080a4141101828200b05052010a0a102141408428204485040290a092011410c0228212045048088a08091141, 0x588829009105081220a04244102248820149104900a20860144109028824045104048a20840344100268820c031041046208048c41020988202131040066208102c4100858820807104040e208003c41b00028390005063000a0e10014192002830c005064400a0c480141, 0x855020806a04040d408003a81b0008839001106900220c600441c2008832401106180220c880441890088341011052102208620441094088224411044482209050441016088260211049042209048441045088201a1105082220890444111088828091104052220880c441, 0x91005031200a06820140a4202810c405021280a050301409810281016050201c0a04c041409208281209050201a0a04442140880c28148045028108a0408914092012810c025021204a0480894080912810806502004ca041805408208a8100915020412a04042540800ca81, 0x3020a02224140405828098085012410a024121404034280a1045011208a022211404052280880c5010058a029009405081280a0425010224a020149404240a8084035010026a0208234040246808104d010109a0200334040816808042d010103a02000f406900140c600281, 0x5007280100e440201c8104039010807200900e400601ca002039002407240040e410081c8081039002207208020e408041c8080839008107200220e400241c800283900030736001407200280c6005019200a032201406240280e040501a080a02908140431028084a0501, 0x1010b2010216400442c800485900050b2000616700001cd000039900007260000e610001c9200039820007284000e418001cc080039808007281000e482001ca020039044007202800e480801c8810039022007202400e402801c8030039201007220200e410401c8048039, 0x40400b2088016405002c806005920200b2204016408802c809005900a00b200c016480402c880805904100b2012016401402ca00405910080b2041016404202c802405900180b2800816408102c804205900240b2400416410082c808105900220b2000c16410042c8100859, 0x20815202102a4012054800c0a9400415200482a480085482010a90102152000c2a410045481008a9010115201022a400445480048a90003153800016680002cc80005930000b3080016490002cc10005942000b2240016418002cc08005911000b3010016502002c9040059, 0x345380002a6800054c8000a9300015308002a4900054c1000a9420015224002a4180054c0800a9110015301002a502005490400a9404015208802a405005490100a9102015204402a404805480500a9006015240202a440405482080a9009015200a02a500205488040a9, 0x408045241008a501011480a0229202045220408a4088114809022900a045240208a44041148208229009045200a08a50021148804229020845202108a4006114a002229020445201088a40091149001229040245202048a41005148100a29010145201028a40045148004a29, 0x220192024032402806480300c92010192202032402406480280c940081922010324012064800c0c94004192004832408046480808c900811920022324000c64e000229a00045320008a4c00114c200229240045304008a50801148900229060045302008a4440114c040229, 0x9051200a0a25002144880428902085120210a24006144a00228902045120802a240805448080a8900815120022a27000064d0000c99000192600032610006492000c942001922400324180064c0800c911001928100324820064a0200c90440192028032480806488100c9, 0x8426240044c42008988081131040126202024c4020498e000289a0005132000a24c00144c20028924005130400a25080144890028906005130200a24440144c04028940805124100a2501014480a028920205122040a24088144809028900a051200c0a248041448808289, 0x8042a204085448008a8840115104022a202045440088a8800315102012a202025440204a8800895100092a2000a544000ca8a400131240026218004c60400988480131408026241004c50100988220131014026201804c40480988030131201026201204c40060988402131, 0x58a200071462000a8a4001510c002a304005450800a8830015181002a222005442400a8a04015140402a210805441100a880a015110202a204405440480a8803015120102a220205441040a8804815100502a280105444020a8810415101082a200905440060a8a002151, 0x4408a20281144088228805045100608a24021144404228820845100908a200a1145002228880445102088a20211144012228800c45140048a21009144081228804245100248a24005144200a28820145101028a20045144001a288100c5101018a201031440046288004c51, 0x1010a22082144402428880285114008a22041144404228880245110018a22100944408128880425110024a224005444200a8880815110022a22000d4440806888040d110009a22000b444000e88980045148008a24801144300228a10045106008a212011450202288420451, 0x9054200a0a8404215080242a108045420108a8480095084012a104025420204a8400895080032a104015420202a840205508004aa100055420006a87000288d0005118800a229001444300288c1005111200a222201444240288a0405112080a2210814440282889008511, 0x108a8200915040062a084025410204a8201095040092a090015410802a820805504001aa08100d410011a8200135040016a08001d4188005424800a8430015084802a180805424100a8421015082202a101405420180a8408815080902a100a054200c0a8480415082082a1, 0x80005528000aa480015488002a904005520400aa404015480402a900405520040aa400415480042a900045520004aa4000554c4005414800a8218015041802a084805410840a8202815040882a080905410060a8240215044042a082085410090a8280115044022a08104541, 0x408038040807008000e000001c00100180818030083006000600c04080180410030002006010200c00040180800030080006000000c8000aa280015448002a888005510800aa208015440802a880805510080aa200815440082a880085510008aa20009544000aa88000d51, 0x208048040809000101202000240200048000009001500e012801c0050038049807009200e012201c0240038047807008e00e001c01c0234038046007000c00e021601c022c038085007010900e011201c0024038084007008700e010c01c0214038042007000400e020601c, 0x450048049809011201201220240440048008009008f012011c0240038048046809000d01202180240230048006009010b0120116024022804804480901080120110024041c0480438090106012010c024001804808280900850120208024021004808180900830120006024, 0x25405800a80b0094016012602c004c05804900b0012016022202c004405808800b0090016002002c023c05808700b010d016011802c042c05804500b0089016011002c021c05804300b0085016020802c040c05808100b0081016010002c006004808b8090096012012a024, 0x22006800400d010701a010e034001c06804300d010501a010a034001406808200d000401a0106034000c06804100d008101a0200034020006800000d0021016024002c047c05804f00b011d016023802c046c05800d80b009a016023202c046005800c00b0097016022c02c, 0x21c07808300f008601e020a03c021407800280f010401e010803c001007808180f008301e000603c040807800100f010101e010203c000407808000f008001e000003c004006808780d008f01a021c034023406808600d000c01a0216034022806808480d008901a0012034, 0x45c07804b80f009601e022a03c025407804a00f011301e012603c044807808880f009101e022003c024007800800f008f01e001e03c023807800700f010d01e011a03c003407808600f008c01e001803c042c07804580f010a01e021203c022407808400f008801e020e03c, 0x430088046011000c0220216044022c088085011008a022011204402200880040110107022020c044041408800281101040220008044020c088001811010202201040440008088040811000102202000440200088000011001b01e013403c046407804c80f001901e013003c, 0x88130090026002004c023c098047013010d026011804c022c0980850130109026011004c021c0980830130105026020804c020c0980410130002026010204c02000980000130010022021e044023c088007811010e022011c0440038088086811008d022001a044]


namespace CheckpointCase_c143_12
private def coreWords_0 : List Nat := [0x160042, 0x1f01a0043, 0x320042, 0x360042, 0x1f00e00c3, 0x1f01200c3, 0x1301a00c3, 0x1901a00c3, 0x1d03200c3, 0x1500e0143, 0x110120143, 0x1f0120143, 0x1901a0143, 0x1b01a0143, 0x150220143, 0x1b0220143, 0x1902a0143, 0x1601c2, 0x1e01c2, 0x3601c2, 0x160242, 0x260242, 0x1b0260343, 0x1502203c3, 0x2603c2, 0x3203c2, 0x3604c2, 0x370560843, 0x3d0560843, 0x3f0560843, 0x3905a0843, 0x3b05a0843, 0x3f05a0843, 0x3906e0843, 0x3b06e0843, 0x3d0720843, 0x3d0760843, 0x2f04e08c3, 0x3f04e08c3, 0x3305208c3, 0x3d05208c3, 0x3f05208c3, 0x3305a08c3, 0x3905a08c3, 0x3f05a08c3, 0x3305e08c3, 0x3905e08c3, 0x3d07208c3, 0x3504e0943, 0x3b04e0943, 0x3f04e0943, 0x310520943, 0x3f0520943, 0x3905a0943, 0x3b05a0943, 0x3f05a0943, 0x350620943, 0x3b0620943, 0x3906a0943, 0x3505609c3, 0x3705609c3, 0x3f05609c3, 0x3505e09c3, 0x3705e09c3, 0x3b06e09c3, 0x370560a43, 0x3d0560a43, 0x3f0560a43, 0x330620a43, 0x3d0620a43, 0x370660a43, 0x3d06a0ac3, 0x3b0660b43, 0x330620bc3, 0x350620bc3, 0x370660bc3, 0x3906a0bc3, 0x3906e0bc3, 0x3b0660c43, 0x3d06a0c43, 0x3d0760c43, 0x3b06e0cc3, 0x3d0720d43, 0x570961043, 0x5d0961043, 0x5f0961043, 0x5909a1043, 0x5b09a1043, 0x5f09a1043, 0x590ae1043, 0x5b0ae1043, 0x5d0b21043, 0x5d0b61043, 0x4f08e10c3, 0x5f08e10c3, 0x5309210c3, 0x5d09210c3, 0x5f09210c3, 0x5309a10c3, 0x5909a10c3, 0x5f09a10c3, 0x5309e10c3, 0x5909e10c3, 0x5d0b210c3, 0x5508e1143, 0x5b08e1143, 0x5f08e1143, 0x510921143, 0x5f0921143, 0x5909a1143, 0x5b09a1143, 0x5f09a1143, 0x550a21143, 0x5b0a21143, 0x590aa1143, 0x5509611c3, 0x5709611c3, 0x5f09611c3, 0x5509e11c3, 0x5709e11c3]
private def coreWords_1 : List Nat := [0x5b0ae11c3, 0x570961243, 0x5d0961243, 0x5f0961243, 0x530a21243, 0x5d0a21243, 0x570a61243, 0x5d0aa12c3, 0x5b0a61343, 0x530a213c3, 0x550a213c3, 0x570a613c3, 0x590aa13c3, 0x590ae13c3, 0x5b0a61443, 0x5d0aa1443, 0x5d0b61443, 0x5b0ae14c3, 0x5d0b21543, 0x770d61843, 0x7d0d61843, 0x7f0d61843, 0x790da1843, 0x7b0da1843, 0x7f0da1843, 0x790ee1843, 0x7b0ee1843, 0x7d0f21843, 0x7d0f61843, 0x6f0ce18c3, 0x7f0ce18c3, 0x730d218c3, 0x7d0d218c3, 0x7f0d218c3, 0x730da18c3, 0x790da18c3, 0x7f0da18c3, 0x730de18c3, 0x790de18c3, 0x7d0f218c3, 0x750ce1943, 0x7b0ce1943, 0x7f0ce1943, 0x710d21943, 0x7f0d21943, 0x790da1943, 0x7b0da1943, 0x7f0da1943, 0x750e21943, 0x7b0e21943, 0x790ea1943, 0x750d619c3, 0x770d619c3, 0x7f0d619c3, 0x750de19c3, 0x770de19c3, 0x7b0ee19c3, 0x770d61a43, 0x7d0d61a43, 0x7f0d61a43, 0x730e21a43, 0x7d0e21a43, 0x770e61a43, 0x7d0ea1ac3, 0x7b0e61b43, 0x730e21bc3, 0x750e21bc3, 0x770e61bc3, 0x790ea1bc3, 0x790ee1bc3, 0x7b0e61c43, 0x7d0ea1c43, 0x7d0f61c43, 0x7b0ee1cc3, 0x7d0f21d43, 0x971162043, 0x9d1162043, 0x9f1162043, 0x9911a2043, 0x9b11a2043, 0x9f11a2043, 0x9912e2043, 0x9b12e2043, 0x9d1322043, 0x9d1362043, 0x8f10e20c3, 0x9f10e20c3, 0x9311220c3, 0x9d11220c3, 0x9f11220c3, 0x9311a20c3, 0x9911a20c3, 0x9f11a20c3, 0x9311e20c3, 0x9911e20c3, 0x9d13220c3, 0x9510e2143, 0x9b10e2143, 0x9f10e2143, 0x911122143, 0x9f1122143, 0x9911a2143, 0x9b11a2143, 0x9f11a2143, 0x951222143, 0x9b1222143, 0x9912a2143, 0x9511621c3, 0x9711621c3, 0x9f11621c3, 0x9511e21c3, 0x9711e21c3, 0x9b12e21c3, 0x971162243, 0x9d1162243, 0x9f1162243, 0x931222243, 0x9d1222243, 0x971262243, 0x9d12a22c3]
private def coreWords_2 : List Nat := [0x9b1262343, 0x9312223c3, 0x9512223c3, 0x9712623c3, 0x9912a23c3, 0x9912e23c3, 0x9b1262443, 0x9d12a2443, 0x9d1362443, 0x9b12e24c3, 0x9d1322543, 0xb71562843, 0xbd1562843, 0xbf1562843, 0xb915a2843, 0xbb15a2843, 0xbf15a2843, 0xb916e2843, 0xbb16e2843, 0xbd1722843, 0xbd1762843, 0xaf14e28c3, 0xbf14e28c3, 0xb315228c3, 0xbd15228c3, 0xbf15228c3, 0xb315a28c3, 0xb915a28c3, 0xbf15a28c3, 0xb315e28c3, 0xb915e28c3, 0xbd17228c3, 0xb514e2943, 0xbb14e2943, 0xbf14e2943, 0xb11522943, 0xbf1522943, 0xb915a2943, 0xbb15a2943, 0xbf15a2943, 0xb51622943, 0xbb1622943, 0xb916a2943, 0xb515629c3, 0xb715629c3, 0xbf15629c3, 0xb515e29c3, 0xb715e29c3, 0xbb16e29c3, 0xb71562a43, 0xbd1562a43, 0xbf1562a43, 0xb31622a43, 0xbd1622a43, 0xb71662a43, 0xbd16a2ac3, 0xbb1662b43, 0xb31622bc3, 0xb51622bc3, 0xb71662bc3, 0xb916a2bc3, 0xb916e2bc3, 0xbb1662c43, 0xbd16a2c43, 0xbd1762c43, 0xbb16e2cc3, 0xbd1722d43, 0xd71963043, 0xdd1963043, 0xdf1963043, 0xd919a3043, 0xdb19a3043, 0xdf19a3043, 0xd91ae3043, 0xdb1ae3043, 0xdd1b23043, 0xdd1b63043, 0xcf18e30c3, 0xdf18e30c3, 0xd319230c3, 0xdd19230c3, 0xdf19230c3, 0xd319a30c3, 0xd919a30c3, 0xdf19a30c3, 0xd319e30c3, 0xd919e30c3, 0xdd1b230c3, 0xd518e3143, 0xdb18e3143, 0xdf18e3143, 0xd11923143, 0xdf1923143, 0xd919a3143, 0xdb19a3143, 0xdf19a3143, 0xd51a23143, 0xdb1a23143, 0xd91aa3143, 0xd519631c3, 0xd719631c3, 0xdf19631c3, 0xd519e31c3, 0xd719e31c3, 0xdb1ae31c3, 0xd71963243, 0xdd1963243, 0xdf1963243, 0xd31a23243, 0xdd1a23243, 0xd71a63243, 0xdd1aa32c3, 0xdb1a63343, 0xd31a233c3, 0xd51a233c3, 0xd71a633c3, 0xd91aa33c3, 0xd91ae33c3, 0xdb1a63443, 0xdd1aa3443]
private def coreWords_3 : List Nat := [0xdd1b63443, 0xdb1ae34c3, 0xdd1b23543, 0xf71d63843, 0xfd1d63843, 0xff1d63843, 0xf91da3843, 0xfb1da3843, 0xff1da3843, 0xf91ee3843, 0xfb1ee3843, 0xfd1f23843, 0xfd1f63843, 0xef1ce38c3, 0xff1ce38c3, 0xf31d238c3, 0xfd1d238c3, 0xff1d238c3, 0xf31da38c3, 0xf91da38c3, 0xff1da38c3, 0xf31de38c3, 0xf91de38c3, 0xfd1f238c3, 0xf51ce3943, 0xfb1ce3943, 0xff1ce3943, 0xf11d23943, 0xff1d23943, 0xf91da3943, 0xfb1da3943, 0xff1da3943, 0xf51e23943, 0xfb1e23943, 0xf91ea3943, 0xf51d639c3, 0xf71d639c3, 0xff1d639c3, 0xf51de39c3, 0xf71de39c3, 0xfb1ee39c3, 0xf71d63a43, 0xfd1d63a43, 0xff1d63a43, 0xf31e23a43, 0xfd1e23a43, 0xf71e63a43, 0xfd1ea3ac3, 0xfb1e63b43, 0xf31e23bc3, 0xf51e23bc3, 0xf71e63bc3, 0xf91ea3bc3, 0xf91ee3bc3, 0xfb1e63c43, 0xfd1ea3c43, 0xfd1f63c43, 0xfb1ee3cc3, 0xfd1f23d43, 0x568a101a0044, 0xb71420043, 0x538a300e00c4, 0x548a301200c4, 0x568a301a00c4, 0x578a301e00c4, 0x598a302600c4, 0x5c8a303200c4, 0x538a500e0144, 0x548a50120144, 0x568a501a0144, 0x588a50220144, 0x5a8a502a0144, 0x5c8a50320144, 0x5a8a702a01c4, 0xb714e01c3, 0x588a90220244, 0xb71520243, 0xb715602c3, 0x598ad0260344, 0x5d8ad0360344, 0x588af02203c4, 0x5a8af02a03c4, 0xb715e03c3, 0x598b10260444, 0x5a8b102a0444, 0x5d8b10360444, 0xb716604c3, 0x5c8b50320544, 0xb916e0643, 0xbb16e06c3, 0x768e101a0044, 0xf71c20043, 0x738e300e00c4, 0x748e301200c4, 0x768e301a00c4, 0x778e301e00c4, 0x798e302600c4, 0x7c8e303200c4, 0x7f8e303e00c4, 0x738e500e0144, 0x748e50120144, 0x768e501a0144, 0x788e50220144, 0x7a8e502a0144, 0x7c8e50320144, 0x7f8e503e0144, 0x7a8e702a01c4, 0xf71ce01c3, 0x788e90220244, 0xf71d20243, 0x7a8eb02a02c4, 0xf71d602c3, 0x798ed0260344, 0x7d8ed0360344, 0x788ef02203c4, 0x7a8ef02a03c4, 0xf71de03c3, 0x798f10260444, 0x7a8f102a0444, 0x7d8f10360444]
private def coreWords_4 : List Nat := [0xf71e604c3, 0xf91ee0643, 0xfb1ee06c3, 0x458810560844, 0x4688105a0844, 0x4b88106e0844, 0x4c8810720844, 0x4d8810760844, 0x4e88107a0844, 0x4f88107e0844, 0x4388304e08c4, 0x4488305208c4, 0x4688305a08c4, 0x4788305e08c4, 0x4988306608c4, 0x4c88307208c4, 0x4f88307e08c4, 0x4388504e0944, 0x448850520944, 0x488850620944, 0x4a88506a0944, 0x4c8850720944, 0x4d8850760944, 0x4f88507e0944, 0x4588705609c4, 0x4788705e09c4, 0x4a88706a09c4, 0x4b88706e09c4, 0x4d88707609c4, 0x4f88707e09c4, 0x458890560a44, 0x488890620a44, 0x498890660a44, 0x4b88906e0a44, 0x4e88907a0a44, 0x4f88907e0a44, 0x4a88b06a0ac4, 0x4b88b06e0ac4, 0x4e88b07a0ac4, 0x4f88b07e0ac4, 0x4988d0660b44, 0x4c88d0720b44, 0x4d88d0760b44, 0x4f88d07e0b44, 0x4888f0620bc4, 0x4988f0660bc4, 0x4a88f06a0bc4, 0x4b88f06e0bc4, 0x4c88f0720bc4, 0x498910660c44, 0x4a89106a0c44, 0x4d8910760c44, 0x4e89107a0c44, 0x4b89306e0cc4, 0x4d8930760cc4, 0x4c8950720d44, 0x4e89507a0d44, 0x4c8970720dc4, 0x4d8970760dc4, 0x4e89907a0e44, 0x4e89b07a0ec4, 0x658c10560844, 0x6c8c10720844, 0x6d8c10760844, 0x6e8c107a0844, 0x6f8c107e0844, 0x638c304e08c4, 0x648c305208c4, 0x678c305e08c4, 0x698c306608c4, 0x6c8c307208c4, 0x6e8c307a08c4, 0x6f8c307e08c4, 0x638c504e0944, 0x648c50520944, 0x668c505a0944, 0x688c50620944, 0x6a8c506a0944, 0x6c8c50720944, 0x6d8c50760944, 0x6f8c507e0944, 0x658c705609c4, 0x678c705e09c4, 0x6a8c706a09c4, 0x6b8c706e09c4, 0x6d8c707609c4, 0x6f8c707e09c4, 0x658c90560a44, 0x688c90620a44, 0x698c90660a44, 0x6b8c906e0a44, 0x6e8c907a0a44, 0x6f8c907e0a44, 0x6a8cb06a0ac4, 0x6b8cb06e0ac4, 0x6e8cb07a0ac4, 0x6f8cb07e0ac4, 0x698cd0660b44, 0x6c8cd0720b44, 0x6d8cd0760b44, 0x6f8cd07e0b44, 0x688cf0620bc4, 0x698cf0660bc4, 0x6c8cf0720bc4, 0x698d10660c44, 0x6a8d106a0c44, 0x6d8d10760c44, 0x6e8d107a0c44, 0x6b8d306e0cc4, 0x6d8d30760cc4, 0x6c8d50720d44, 0x6e8d507a0d44, 0x6c8d70720dc4, 0x6d8d70760dc4, 0x6e8d907a0e44, 0x6e8db07a0ec4, 0x358610961044, 0x3686109a1044, 0x3b8610ae1044, 0x3c8610b21044]
private def coreWords_5 : List Nat := [0x3d8610b61044, 0x3e8610ba1044, 0x3f8610be1044, 0x398630a610c4, 0x3c8630b210c4, 0x3e8630ba10c4, 0x3f8630be10c4, 0x3386508e1144, 0x3686509a1144, 0x3a8650aa1144, 0x3c8650b21144, 0x3d8650b61144, 0x3f8650be1144, 0x3786709e11c4, 0x3a8670aa11c4, 0x3b8670ae11c4, 0x3d8670b611c4, 0x3f8670be11c4, 0x388690a21244, 0x398690a61244, 0x3b8690ae1244, 0x3e8690ba1244, 0x3f8690be1244, 0x3a86b0aa12c4, 0x3b86b0ae12c4, 0x3e86b0ba12c4, 0x3f86b0be12c4, 0x3986d0a61344, 0x3c86d0b21344, 0x3d86d0b61344, 0x3f86d0be1344, 0x3886f0a213c4, 0x3986f0a613c4, 0x3a86f0aa13c4, 0x3b86f0ae13c4, 0x3c86f0b213c4, 0x398710a61444, 0x3a8710aa1444, 0x3d8710b61444, 0x3e8710ba1444, 0x3b8730ae14c4, 0x3d8730b614c4, 0x3c8750b21544, 0x3e8750ba1544, 0x3c8770b215c4, 0x3d8770b615c4, 0x3e8790ba1644, 0x3e87b0ba16c4, 0x758e10961044, 0x7d8e10b61044, 0x7f8e30be10c4, 0x788e50a21144, 0x7d8e50b61144, 0x7f8e50be1144, 0x7b8e90ae1244, 0x7b8eb0ae12c4, 0x7e8eb0ba12c4, 0x7f8eb0be12c4, 0x7f8ed0be1344, 0x7b8ef0ae13c4, 0x7e8f50ba1544, 0x7d8f70b615c4, 0x6c8c10f21844, 0x698c30e618c4, 0x6c8c30f218c4, 0x6f8c30fe18c4, 0x648c50d21944, 0x6c8c50f21944, 0x6d8c50f61944, 0x6f8c50fe1944, 0x658c70d619c4, 0x6d8c70f619c4, 0x6f8c70fe19c4, 0x6f8cb0fe1ac4, 0x6c8cd0f21b44, 0x698cf0e61bc4, 0x6c8cf0f21bc4, 0x698d10e61c44, 0x6e8d10fa1c44, 0x6c8d50f21d44, 0x6c8d70f21dc4, 0x6e8d90fa1e44, 0x6e8db0fa1ec4, 0x5d8a11362044, 0x5e8a113a2044, 0x5f8a313e20c4, 0x548a51122144, 0x568a511a2144, 0x578a711e21c4, 0x5e8ab13a22c4, 0x5c8ad1322344, 0x5f8ad13e2344, 0x5a8af12a23c4, 0x5a8b112a2444, 0x5c8b51322544, 0x5e8b513a2544, 0x5e8bb13a26c4, 0x7e8e113a2044, 0x7a8ef12a23c4, 0x7e8f513a2544, 0x6e8c317a28c4, 0x6f8c317e28c4, 0x6f8c917e2a44, 0x6e8d517a2d44, 0x6e8db17a2ec4, 0x48088100040040006, 0x60088100100040006, 0x68088100140040006, 0x5c0901000e0080006, 0x64090100120080006, 0x500981000800c0006, 0x600981001000c0006, 0x640981001200c0006, 0x5c0a01000e0100006, 0x680a0100140100006, 0x680c8100140240006, 0x540901100a0080086, 0x600a8110100140086, 0x740a81101a0140086, 0x740d01101a0280086]
private def coreWords_6 : List Nat := [0x5c0a81200e0140106, 0x640a8120120140106, 0x780b81201c01c0106, 0x780c81201c0240106, 0x580a01300c0100186, 0x700a0130180100186, 0x600b0130100180186, 0x780b01301c0180186, 0x700c0130180200186, 0x700c8130180240186, 0x780c81301c0240186, 0x5c0b01400e0180206, 0x680b0140140180206, 0x740b81401a01c0206, 0x740d01401a0280206, 0x740e01401a0300206, 0x5c0b01500e0180286, 0x600b0150100180286, 0x740b81501a01c0286, 0x700c0150180200286, 0x700c8150180240286, 0x740e01501a0300286, 0x780b81601c01c0306, 0x7c0e81701e0340386, 0x7c0f01701e0380386, 0x7c0e01801e0300406, 0x7c0d01901e0280486, 0x7c0e01901e0300486, 0x7c0f01901e0380486, 0x7c0e81a01e0340506, 0x7c0e81c01e0340606, 0x88108200040040006, 0xa0108200100040006, 0xa8108200140040006, 0x9c1102000e0080006, 0xa4110200120080006, 0x901182000800c0006, 0xa01182001000c0006, 0xa41182001200c0006, 0x9c1202000e0100006, 0xa8120200140100006, 0xa8148200140240006, 0x941102100a0080086, 0xa0128210100140086, 0xb41282101a0140086, 0xb41502101a0280086, 0x9c1282200e0140106, 0xa4128220120140106, 0xb81382201c01c0106, 0xb81482201c0240106, 0x981202300c0100186, 0xb0120230180100186, 0xa0130230100180186, 0xb81302301c0180186, 0xb0140230180200186, 0xb0148230180240186, 0xb81482301c0240186, 0x9c1302400e0180206, 0xa8130240140180206, 0xb41382401a01c0206, 0xb41502401a0280206, 0xb41602401a0300206, 0x9c1302500e0180286, 0xa0130250100180286, 0xb41382501a01c0286, 0xb0140250180200286, 0xb0148250180240286, 0xb41602501a0300286, 0xb81382601c01c0306, 0xbc1682701e0340386, 0xbc1702701e0380386, 0xbc1602801e0300406, 0xbc1502901e0280486, 0xbc1602901e0300486, 0xbc1702901e0380486, 0xbc1682a01e0340506, 0xbc1682c01e0340606, 0xc8188300040040006, 0xe0188300100040006, 0xe8188300140040006, 0xdc1903000e0080006, 0xe4190300120080006, 0xd01983000800c0006, 0xe01983001000c0006, 0xe41983001200c0006, 0xdc1a03000e0100006, 0xe81a0300140100006, 0xe81c8300140240006, 0xd41903100a0080086, 0xe01a8310100140086, 0xf41a83101a0140086, 0xf41d03101a0280086, 0xdc1a83200e0140106, 0xe41a8320120140106, 0xf81b83201c01c0106, 0xf81c83201c0240106, 0xd81a03300c0100186, 0xf01a0330180100186, 0xe01b0330100180186, 0xf81b03301c0180186, 0xf01c0330180200186, 0xf01c8330180240186, 0xf81c83301c0240186, 0xdc1b03400e0180206, 0xe81b0340140180206, 0xf41b83401a01c0206, 0xf41d03401a0280206, 0xf41e03401a0300206, 0xdc1b03500e0180286, 0xe01b0350100180286, 0xf41b83501a01c0286, 0xf01c0350180200286, 0xf01c8350180240286, 0xf41e03501a0300286, 0xf81b83601c01c0306, 0xfc1e83701e0340386, 0xfc1f03701e0380386, 0xfc1e03801e0300406, 0xfc1d03901e0280486, 0xfc1e03901e0300486]
private def coreWords_7 : List Nat := [0xfc1f03901e0380486, 0xfc1e83a01e0340506, 0xfc1e83c01e0340606, 0x120208400100040006, 0x128208400140040006, 0x11c2104000e0080006, 0x124210400120080006, 0x1102184000800c0006, 0x1202184001000c0006, 0x1242184001200c0006, 0x11c2204000e0100006, 0x128220400140100006, 0x128248400140240006, 0x120228410100140086, 0x1342284101a0140086, 0x1342504101a0280086, 0x11c2284200e0140106, 0x124228420120140106, 0x1382384201c01c0106, 0x1382484201c0240106, 0x1182204300c0100186, 0x130220430180100186, 0x120230430100180186, 0x1382304301c0180186, 0x130240430180200186, 0x130248430180240186, 0x1382484301c0240186, 0x11c2304400e0180206, 0x128230440140180206, 0x1342384401a01c0206, 0x1342504401a0280206, 0x1342604401a0300206, 0x11c2304500e0180286, 0x120230450100180286, 0x1342384501a01c0286, 0x130240450180200286, 0x130248450180240286, 0x1342604501a0300286, 0x1382384601c01c0306, 0x13c2684701e0340386, 0x13c2704701e0380386, 0x13c2604801e0300406, 0x13c2504901e0280486, 0x13c2604901e0300486, 0x13c2704901e0380486, 0x13c2684a01e0340506, 0x13c2684c01e0340606, 0x1a0308600100040006, 0x1a8308600140040006, 0x1a4310600120080006, 0x1903186000800c0006, 0x1a03186001000c0006, 0x1a43186001200c0006, 0x19c3206000e0100006, 0x1a8320600140100006, 0x1a8348600140240006, 0x1943106100a0080086, 0x1a0328610100140086, 0x1b43506101a0280086, 0x19c3286200e0140106, 0x1a4328620120140106, 0x1b83486201c0240106, 0x1983206300c0100186, 0x1b0320630180100186, 0x1a0330630100180186, 0x1b83306301c0180186, 0x1b0340630180200186, 0x1b0348630180240186, 0x1b83486301c0240186, 0x19c3306400e0180206, 0x1a8330640140180206, 0x1b43386401a01c0206, 0x1b43506401a0280206, 0x1b43606401a0300206, 0x19c3306500e0180286, 0x1a0330650100180286, 0x1b43386501a01c0286, 0x1b0340650180200286, 0x1b0348650180240286, 0x1b43606501a0300286, 0x1b83386601c01c0306, 0x1bc3686701e0340386, 0x1bc3706701e0380386, 0x1bc3606801e0300406, 0x1bc3506901e0280486, 0x1bc3606901e0300486, 0x1bc3706901e0380486, 0x1bc3686a01e0340506, 0x1bc3686c01e0340606, 0x88108200240440806, 0xa0108200300440806, 0xa8108200340440806, 0x9c1102002e0480806, 0xa4110200320480806, 0x901182002804c0806, 0xa01182003004c0806, 0xa41182003204c0806, 0x9c1202002e0500806, 0xa8120200340500806, 0xa8148200340640806, 0x941102102a0480886, 0xac110210360480886, 0xa0128210300540886, 0xb41282103a0540886, 0xac140210360600886, 0xac150210360680886, 0xb41502103a0680886, 0x9c1282202e0540906, 0xa4128220320540906, 0xb81382203c05c0906, 0xb81482203c0640906, 0xb81582203c06c0906, 0x981202302c0500986, 0xb0120230380500986, 0xa0130230300580986, 0xb81302303c0580986, 0xb0140230380600986, 0x9c1302402e0580a06, 0xa8130240340580a06, 0xb41382403a05c0a06]
private def coreWords_8 : List Nat := [0xb41502403a0680a06, 0xb41602403a0700a06, 0x9c1302502e0580a86, 0xa0130250300580a86, 0xb41382503a05c0a86, 0xb0140250380600a86, 0xb41602503a0700a86, 0xb81382603c05c0b06, 0xac140260360600b06, 0xac150260360680b06, 0xb81582603c06c0b06, 0xbc1682703e0740b86, 0xbc1582803e06c0c06, 0xbc1602803e0700c06, 0xbc1502903e0680c86, 0xbc1582a03e06c0d06, 0xbc1682a03e0740d06, 0xc8188300240440806, 0xe0188300300440806, 0xe8188300340440806, 0xdc1903002e0480806, 0xe4190300320480806, 0xd01983002804c0806, 0xe01983003004c0806, 0xe41983003204c0806, 0xdc1a03002e0500806, 0xe81a0300340500806, 0xe81c8300340640806, 0xd41903102a0480886, 0xec190310360480886, 0xe01a8310300540886, 0xf41a83103a0540886, 0xec1c0310360600886, 0xec1d0310360680886, 0xf41d03103a0680886, 0xdc1a83202e0540906, 0xe41a8320320540906, 0xf81b83203c05c0906, 0xf81c83203c0640906, 0xf81d83203c06c0906, 0xd81a03302c0500986, 0xf01a0330380500986, 0xe01b0330300580986, 0xf81b03303c0580986, 0xf01c0330380600986, 0xf01c8330380640986, 0xf81c83303c0640986, 0xdc1b03402e0580a06, 0xe81b0340340580a06, 0xf41b83403a05c0a06, 0xf41d03403a0680a06, 0xf41e03403a0700a06, 0xdc1b03502e0580a86, 0xe01b0350300580a86, 0xf41b83503a05c0a86, 0xf01c0350380600a86, 0xf01c8350380640a86, 0xf41e03503a0700a86, 0xf81b83603c05c0b06, 0xec1c0360360600b06, 0xec1d0360360680b06, 0xf81d83603c06c0b06, 0xfc1f03703e0780b86, 0xfc1d83803e06c0c06, 0xfc1e03803e0700c06, 0xfc1d03903e0680c86, 0xfc1e03903e0700c86, 0xfc1f03903e0780c86, 0xfc1d83a03e06c0d06, 0xfc1f03b03e0780d86, 0xfc1e83c03e0740e06, 0x148288500240440806, 0x160288500300440806, 0x168288500340440806, 0x15c2905002e0480806, 0x164290500320480806, 0x1502985002804c0806, 0x1602985003004c0806, 0x1642985003204c0806, 0x15c2a05002e0500806, 0x1682a0500340500806, 0x1682c8500340640806, 0x1542905102a0480886, 0x16c290510360480886, 0x1602a8510300540886, 0x1742a85103a0540886, 0x16c2c0510360600886, 0x16c2d0510360680886, 0x1742d05103a0680886, 0x15c2a85202e0540906, 0x1642a8520320540906, 0x1782b85203c05c0906, 0x1782c85203c0640906, 0x1782d85203c06c0906, 0x1582a05302c0500986, 0x1702a0530380500986, 0x1602b0530300580986, 0x1782b05303c0580986, 0x1702c0530380600986, 0x1702c8530380640986, 0x1782c85303c0640986, 0x15c2b05402e0580a06, 0x1682b0540340580a06, 0x1742b85403a05c0a06, 0x1742d05403a0680a06, 0x1742e05403a0700a06, 0x15c2b05502e0580a86, 0x1602b0550300580a86, 0x1742b85503a05c0a86, 0x1702c0550380600a86, 0x1742e05503a0700a86, 0x1782b85603c05c0b06, 0x16c2c0560360600b06, 0x16c2d0560360680b06, 0x1782d85603c06c0b06, 0x17c2e85703e0740b86, 0x17c2d85803e06c0c06, 0x17c2e05803e0700c06, 0x17c2d05903e0680c86, 0x17c2e05903e0700c86]
private def coreWords_9 : List Nat := [0x17c2d85a03e06c0d06, 0x17c2e85a03e0740d06, 0x17c2f05b03e0780d86, 0x1c8388700240440806, 0x1e0388700300440806, 0x1e8388700340440806, 0x1dc3907002e0480806, 0x1e4390700320480806, 0x1d03987002804c0806, 0x1e03987003004c0806, 0x1e43987003204c0806, 0x1dc3a07002e0500806, 0x1e83a0700340500806, 0x1e83c8700340640806, 0x1d43907102a0480886, 0x1ec390710360480886, 0x1e03a8710300540886, 0x1f43a87103a0540886, 0x1ec3c0710360600886, 0x1ec3d0710360680886, 0x1f43d07103a0680886, 0x1dc3a87202e0540906, 0x1e43a8720320540906, 0x1f83b87203c05c0906, 0x1f83c87203c0640906, 0x1f83d87203c06c0906, 0x1d83a07302c0500986, 0x1f03a0730380500986, 0x1e03b0730300580986, 0x1f83b07303c0580986, 0x1f03c0730380600986, 0x1f03c8730380640986, 0x1f83c87303c0640986, 0x1dc3b07402e0580a06, 0x1e83b0740340580a06, 0x1f43b87403a05c0a06, 0x1f43d07403a0680a06, 0x1f43e07403a0700a06, 0x1dc3b07502e0580a86, 0x1e03b0750300580a86, 0x1f43b87503a05c0a86, 0x1f03c0750380600a86, 0x1f03c8750380640a86, 0x1f83b87603c05c0b06, 0x1ec3c0760360600b06, 0x1ec3d0760360680b06, 0x1f83d87603c06c0b06, 0x1fc3e87703e0740b86, 0x1fc3f07703e0780b86, 0x1fc3d87803e06c0c06, 0x1fc3e07803e0700c06, 0x1fc3d07903e0680c86, 0x1fc3e07903e0700c86, 0x1fc3f07903e0780c86, 0x1fc3d87a03e06c0d06, 0x1fc3e87a03e0740d06, 0x1fc3f07b03e0780d86, 0x1fc3e87c03e0740e06, 0x108208400440841006, 0x120208400500841006, 0x128208400540841006, 0x11c2104004e0881006, 0x124210400520881006, 0x1102184004808c1006, 0x1202184005008c1006, 0x1242184005208c1006, 0x11c2204004e0901006, 0x128220400540901006, 0x128248400540a41006, 0x1142104104a0881086, 0x12c210410560881086, 0x120228410500941086, 0x1342284105a0941086, 0x12c240410560a01086, 0x12c250410560a81086, 0x1342504105a0a81086, 0x11c2284204e0941106, 0x124228420520941106, 0x1382384205c09c1106, 0x1382484205c0a41106, 0x1382584205c0ac1106, 0x1182204304c0901186, 0x130220430580901186, 0x120230430500981186, 0x1382304305c0981186, 0x130240430580a01186, 0x11c2304404e0981206, 0x128230440540981206, 0x1342384405a09c1206, 0x1342504405a0a81206, 0x1342604405a0b01206, 0x11c2304504e0981286, 0x120230450500981286, 0x1342384505a09c1286, 0x130240450580a01286, 0x130248450580a41286, 0x1342604505a0b01286, 0x1382384605c09c1306, 0x12c240460560a01306, 0x12c250460560a81306, 0x1382584605c0ac1306, 0x13c2684705e0b41386, 0x13c2704705e0b81386, 0x13c2584805e0ac1406, 0x13c2604805e0b01406, 0x13c2504905e0a81486, 0x13c2584a05e0ac1506, 0x13c2684a05e0b41506, 0x13c2704b05e0b81586, 0x13c2684c05e0b41606, 0x148288500440841006, 0x160288500500841006, 0x1502985004808c1006, 0x1602985005008c1006, 0x15c2a05004e0901006, 0x1682a0500540901006, 0x16c290510560881086, 0x16c2c0510560a01086, 0x16c2d0510560a81086, 0x1782d85205c0ac1106]
private def coreWords_10 : List Nat := [0x1602b0530500981186, 0x1782b05305c0981186, 0x1702c0530580a01186, 0x15c2b05404e0981206, 0x1742b85405a09c1206, 0x15c2b05504e0981286, 0x16c2c0560560a01306, 0x16c2d0560560a81306, 0x1782d85605c0ac1306, 0x17c2e85705e0b41386, 0x17c2d85805e0ac1406, 0x17c2d85a05e0ac1506, 0x17c2f05b05e0b81586, 0x188308600440841006, 0x1a0308600500841006, 0x1a8308600540841006, 0x19c3106004e0881006, 0x1a4310600520881006, 0x1903186004808c1006, 0x1a03186005008c1006, 0x1a43186005208c1006, 0x19c3206004e0901006, 0x1a8320600540901006, 0x1a8348600540a41006, 0x1943106104a0881086, 0x1ac310610560881086, 0x1a0328610500941086, 0x1b43286105a0941086, 0x1ac340610560a01086, 0x1ac350610560a81086, 0x1b43506105a0a81086, 0x19c3286204e0941106, 0x1a4328620520941106, 0x1b83386205c09c1106, 0x1b83486205c0a41106, 0x1b83586205c0ac1106, 0x1983206304c0901186, 0x1b0320630580901186, 0x1a0330630500981186, 0x1b83306305c0981186, 0x1b0348630580a41186, 0x19c3306404e0981206, 0x1a8330640540981206, 0x1b43386405a09c1206, 0x1b43506405a0a81206, 0x1b43606405a0b01206, 0x19c3306504e0981286, 0x1a0330650500981286, 0x1b43386505a09c1286, 0x1b0340650580a01286, 0x1b0348650580a41286, 0x1b43606505a0b01286, 0x1b83386605c09c1306, 0x1ac340660560a01306, 0x1ac350660560a81306, 0x1b83586605c0ac1306, 0x1bc3686705e0b41386, 0x1bc3706705e0b81386, 0x1bc3586805e0ac1406, 0x1bc3606805e0b01406, 0x1bc3506905e0a81486, 0x1bc3606905e0b01486, 0x1bc3586a05e0ac1506, 0x1bc3686a05e0b41506, 0x1bc3706b05e0b81586, 0x108208400640c41806, 0x120208400700c41806, 0x128208400740c41806, 0x11c2104006e0c81806, 0x124210400720c81806, 0x110218400680cc1806, 0x120218400700cc1806, 0x124218400720cc1806, 0x128220400740d01806, 0x128248400740e41806, 0x1142104106a0c81886, 0x12c210410760c81886, 0x12c240410760e01886, 0x12c250410760e81886, 0x1342504107a0e81886, 0x1382384207c0dc1906, 0x1382484207c0e41906, 0x1382584207c0ec1906, 0x1182204306c0d01986, 0x130220430780d01986, 0x120230430700d81986, 0x1382304307c0d81986, 0x11c2304406e0d81a06, 0x128230440740d81a06, 0x1342384407a0dc1a06, 0x1342604407a0f01a06, 0x11c2304506e0d81a86, 0x120230450700d81a86, 0x1382384607c0dc1b06, 0x12c240460760e01b06, 0x12c250460760e81b06, 0x1382584607c0ec1b06, 0x13c2684707e0f41b86, 0x13c2584807e0ec1c06, 0x148288500640c41806, 0x160288500700c41806, 0x168288500740c41806, 0x15c2905006e0c81806, 0x164290500720c81806, 0x150298500680cc1806, 0x160298500700cc1806, 0x164298500720cc1806, 0x15c2a05006e0d01806, 0x1682a0500740d01806, 0x1682c8500740e41806, 0x1542905106a0c81886, 0x16c290510760c81886, 0x1602a8510700d41886, 0x1742a85107a0d41886, 0x16c2c0510760e01886, 0x16c2d0510760e81886, 0x1742d05107a0e81886, 0x15c2a85206e0d41906, 0x1642a8520720d41906, 0x1782b85207c0dc1906]
private def coreWords_11 : List Nat := [0x1782c85207c0e41906, 0x1782d85207c0ec1906, 0x1582a05306c0d01986, 0x1702a0530780d01986, 0x1602b0530700d81986, 0x1782b05307c0d81986, 0x1702c0530780e01986, 0x1702c8530780e41986, 0x1782c85307c0e41986, 0x15c2b05406e0d81a06, 0x1682b0540740d81a06, 0x1742b85407a0dc1a06, 0x1742d05407a0e81a06, 0x1742e05407a0f01a06, 0x15c2b05506e0d81a86, 0x1602b0550700d81a86, 0x1742b85507a0dc1a86, 0x1702c0550780e01a86, 0x1702c8550780e41a86, 0x1742e05507a0f01a86, 0x16c2c0560760e01b06, 0x16c2d0560760e81b06, 0x1782d85607c0ec1b06, 0x17c2f05707e0f81b86, 0x17c2d85807e0ec1c06, 0x17c2e05807e0f01c06, 0x17c2d05907e0e81c86, 0x17c2e05907e0f01c86, 0x17c2f05907e0f81c86, 0x17c2d85a07e0ec1d06, 0x17c2f05b07e0f81d86, 0x17c2e85c07e0f41e06, 0x1c8388700640c41806, 0x1e0388700700c41806, 0x1e8388700740c41806, 0x1dc3907006e0c81806, 0x1e4390700720c81806, 0x1d0398700680cc1806, 0x1e0398700700cc1806, 0x1e4398700720cc1806, 0x1dc3a07006e0d01806, 0x1e83a0700740d01806, 0x1e83c8700740e41806, 0x1d43907106a0c81886, 0x1ec390710760c81886, 0x1e03a8710700d41886, 0x1f43a87107a0d41886, 0x1ec3c0710760e01886, 0x1ec3d0710760e81886, 0x1f43d07107a0e81886, 0x1dc3a87206e0d41906, 0x1e43a8720720d41906, 0x1f83b87207c0dc1906, 0x1f83c87207c0e41906, 0x1f83d87207c0ec1906, 0x1d83a07306c0d01986, 0x1f03a0730780d01986, 0x1e03b0730700d81986, 0x1f83b07307c0d81986, 0x1f03c0730780e01986, 0x1f03c8730780e41986, 0x1f83c87307c0e41986, 0x1dc3b07406e0d81a06, 0x1e83b0740740d81a06, 0x1f43b87407a0dc1a06, 0x1f43d07407a0e81a06, 0x1f43e07407a0f01a06, 0x1e03b0750700d81a86, 0x1f43b87507a0dc1a86, 0x1f03c0750780e01a86, 0x1f03c8750780e41a86, 0x1ec3c0760760e01b06, 0x1ec3d0760760e81b06, 0x1f83d87607c0ec1b06, 0x1fc3e87707e0f41b86, 0x1fc3d87807e0ec1c06, 0x1fc3e07807e0f01c06, 0x1fc3d07907e0e81c86, 0x1fc3e07907e0f01c86, 0x1fc3f07907e0f81c86, 0x1fc3d87a07e0ec1d06, 0x1fc3e87a07e0f41d06, 0x1fc3f07b07e0f81d86, 0x1fc3e87c07e0f41e06, 0x188308600841042006, 0x1a0308600901042006, 0x1a8308600941042006, 0x19c3106008e1082006, 0x1903186008810c2006, 0x1a03186009010c2006, 0x1a43186009210c2006, 0x19c3206008e1102006, 0x1a8320600941102006, 0x1a8348600941242006, 0x1943106108a1082086, 0x1ac310610961082086, 0x1a0328610901142086, 0x1b43286109a1142086, 0x1ac340610961202086, 0x1ac350610961282086, 0x1b43506109a1282086, 0x1a4328620921142106, 0x1b83386209c11c2106, 0x1b83586209c12c2106, 0x1b0320630981102186, 0x1b0340630981202186, 0x19c3306408e1182206, 0x1b43386409a11c2206, 0x1b43506409a1282206, 0x1b43606409a1302206, 0x19c3306508e1182286, 0x1a0330650901182286, 0x1b43606509a1302286, 0x1b83386609c11c2306, 0x1ac340660961202306, 0x1ac350660961282306, 0x1b83586609c12c2306, 0x1bc3686709e1342386, 0x1bc3586809e12c2406, 0x1bc3606809e1302406]
private def coreWords_12 : List Nat := [0x1bc3586a09e12c2506, 0x1bc3686a09e1342506, 0x1c8388700a41442806, 0x1e0388700b01442806, 0x1dc390700ae1482806, 0x1e4390700b21482806, 0x1d0398700a814c2806, 0x1e0398700b014c2806, 0x1e4398700b214c2806, 0x1dc3a0700ae1502806, 0x1e83a0700b41502806, 0x1d4390710aa1482886, 0x1ec390710b61482886, 0x1ec3c0710b61602886, 0x1dc3a8720ae1542906, 0x1e43a8720b21542906, 0x1f83b8720bc15c2906, 0x1f83c8720bc1642906, 0x1f83d8720bc16c2906, 0x1d83a0730ac1502986, 0x1f03a0730b81502986, 0x1e03b0730b01582986, 0x1f03c0730b81602986, 0x1f03c8730b81642986, 0x1f83c8730bc1642986, 0x1dc3b0740ae1582a06, 0x1f43b8740ba15c2a06, 0x1f43d0740ba1682a06, 0x1f43e0740ba1702a06, 0x1e03b0750b01582a86, 0x1f03c0750b81602a86, 0x1f43e0750ba1702a86, 0x1ec3c0760b61602b06, 0x1ec3d0760b61682b06, 0x1f83d8760bc16c2b06, 0x1fc3e8770be1742b86, 0x1fc3f0770be1782b86, 0x1fc3d8780be16c2c06, 0x1fc3e0780be1702c06, 0x1fc3e0790be1702c86, 0x1fc3d87a0be16c2d06, 0x1fc3f07b0be1782d86, 0x1fc3e87c0be1742e06, 0x84100110200040006, 0x88100120200080006, 0x8c1001302000c0006, 0x90100140200100006, 0x9c1001702001c0006, 0xa0100180200200006, 0xa4100190200240006, 0xa81001a0200280006, 0x94108150220140086, 0xa0108180220200086, 0xa81081a0220280086, 0xb41081d0220340086, 0x94110150240140106, 0xb81101e0240380106, 0x90118140260100186, 0x98118160260180186, 0xa0118180260200186, 0xa4118190260240186, 0xb01181c0260300186, 0xb81181e0260380186, 0x98120160280180206, 0x9c1201702801c0206, 0xa81201a0280280206, 0xb01201c0280300206, 0xb41201d0280340206, 0x981281602a0180286, 0x9c1281702a01c0286, 0xa01281802a0200286, 0xa41281902a0240286, 0xb01281c02a0300286, 0xb41281d02a0340286, 0xa01301802c0200306, 0xa81301a02c0280306, 0xb81301e02c0380306, 0xb41381d02e0340386, 0xb81381e02e0380386, 0xbc1381f02e03c0386, 0xbc1401f03003c0406, 0xa81481a0320280486, 0xb81481e0320380486, 0xbc1481f03203c0486, 0xb41501d0340340506, 0xbc1501f03403c0506, 0xb41601d0380340606, 0xbc1601f03803c0606, 0xbc1681f03a03c0686, 0xbc1701f03c03c0706, 0xc4180110200040006, 0xc8180120200080006, 0xcc1801302000c0006, 0xd0180140200100006, 0xdc1801702001c0006, 0xe0180180200200006, 0xe4180190200240006, 0xe81801a0200280006, 0xc8188120220080086, 0xd4188150220140086, 0xe0188180220200086, 0xe81881a0220280086, 0xf41881d0220340086, 0xd4190150240140106, 0xdc1901702401c0106, 0xe4190190240240106, 0xf81901e0240380106, 0xd0198140260100186, 0xd8198160260180186, 0xe0198180260200186, 0xe4198190260240186, 0xf01981c0260300186, 0xf81981e0260380186, 0xd81a0160280180206, 0xdc1a01702801c0206, 0xe81a01a0280280206, 0xf01a01c0280300206, 0xf41a01d0280340206, 0xd81a81602a0180286, 0xdc1a81702a01c0286]
private def coreWords_13 : List Nat := [0xe01a81802a0200286, 0xe41a81902a0240286, 0xf01a81c02a0300286, 0xf41a81d02a0340286, 0xdc1b01702c01c0306, 0xe01b01802c0200306, 0xe81b01a02c0280306, 0xf81b01e02c0380306, 0xf41b81d02e0340386, 0xf81b81e02e0380386, 0xfc1b81f02e03c0386, 0xf01c01c0300300406, 0xfc1c01f03003c0406, 0xe81c81a0320280486, 0xf01c81c0320300486, 0xf81c81e0320380486, 0xfc1c81f03203c0486, 0xf41d01d0340340506, 0xfc1d01f03403c0506, 0xf41e01d0380340606, 0xfc1e01f03803c0606, 0xfc1e81f03a03c0686, 0xfc1f01f03c03c0706, 0x104200210400040006, 0x10c2002304000c0006, 0x110200240400100006, 0x11c2002704001c0006, 0x120200280400200006, 0x124200290400240006, 0x1282002a0400280006, 0x108208220420080086, 0x120208280420200086, 0x1282082a0420280086, 0x1342082d0420340086, 0x114210250440140106, 0x1382102e0440380106, 0x110218240460100186, 0x118218260460180186, 0x120218280460200186, 0x124218290460240186, 0x1302182c0460300186, 0x1382182e0460380186, 0x118220260480180206, 0x11c2202704801c0206, 0x1282202a0480280206, 0x1302202c0480300206, 0x1342202d0480340206, 0x1182282604a0180286, 0x11c2282704a01c0286, 0x1202282804a0200286, 0x1242282904a0240286, 0x1302282c04a0300286, 0x1342282d04a0340286, 0x1202302804c0200306, 0x1282302a04c0280306, 0x1382302e04c0380306, 0x1342382d04e0340386, 0x1382382e04e0380386, 0x13c2382f04e03c0386, 0x1302402c0500300406, 0x13c2402f05003c0406, 0x1282482a0520280486, 0x1302482c0520300486, 0x1382482e0520380486, 0x13c2482f05203c0486, 0x1342502d0540340506, 0x13c2502f05403c0506, 0x1342602d0580340606, 0x13c2602f05803c0606, 0x13c2682f05a03c0686, 0x13c2702f05c03c0706, 0x184300210400040006, 0x18c3002304000c0006, 0x190300240400100006, 0x19c3002704001c0006, 0x1a0300280400200006, 0x1a4300290400240006, 0x1a83002a0400280006, 0x1a0308280420200086, 0x1a83082a0420280086, 0x1b43082d0420340086, 0x194310250440140106, 0x19c3102704401c0106, 0x1a4310290440240106, 0x1b83102e0440380106, 0x190318240460100186, 0x1a0318280460200186, 0x1a4318290460240186, 0x1b03182c0460300186, 0x1b83182e0460380186, 0x198320260480180206, 0x19c3202704801c0206, 0x1a83202a0480280206, 0x1b03202c0480300206, 0x1b43202d0480340206, 0x19c3282704a01c0286, 0x1a03282804a0200286, 0x1a43282904a0240286, 0x1b03282c04a0300286, 0x1b43282d04a0340286, 0x1a03302804c0200306, 0x1b83302e04c0380306, 0x1b43382d04e0340386, 0x1b83382e04e0380386, 0x1bc3382f04e03c0386, 0x1b03402c0500300406, 0x1bc3402f05003c0406, 0x1a83482a0520280486, 0x1b03482c0520300486, 0x1b83482e0520380486, 0x1bc3482f05203c0486, 0x1b43502d0540340506, 0x1bc3502f05403c0506, 0x1b43602d0580340606, 0x1bc3602f05803c0606, 0x1bc3682f05a03c0686, 0x1bc3702f05c03c0706, 0x104200310600040006, 0x110200340600100006, 0x11c2003706001c0006]
private def coreWords_14 : List Nat := [0x120200380600200006, 0x124200390600240006, 0x114210350640140106, 0x1382103e0640380106, 0x110218340660100186, 0x118218360660180186, 0x1302183c0660300186, 0x1382183e0660380186, 0x118220360680180206, 0x11c2203706801c0206, 0x1302203c0680300206, 0x1342203d0680340206, 0x1182283606a0180286, 0x11c2283706a01c0286, 0x1202283806a0200286, 0x1242283906a0240286, 0x1302283c06a0300286, 0x1342283d06a0340286, 0x1202303806c0200306, 0x1282303a06c0280306, 0x1382303e06c0380306, 0x1342383d06e0340386, 0x1382383e06e0380386, 0x1302403c0700300406, 0x13c2403f07003c0406, 0x1282483a0720280486, 0x1302483c0720300486, 0x1382483e0720380486, 0x1342503d0740340506, 0x13c2503f07403c0506, 0x1342603d0780340606, 0x13c2603f07803c0606, 0x13c2683f07a03c0686, 0x13c2703f07c03c0706, 0x190300440800100006, 0x19c3004708001c0006, 0x1a0300480800200006, 0x1a4300490800240006, 0x1a83004a0800280006, 0x1a4310490840240106, 0x1b83104e0840380106, 0x190318440860100186, 0x1a0318480860200186, 0x1a4318490860240186, 0x1b03184c0860300186, 0x1b83184e0860380186, 0x198320460880180206, 0x19c3204708801c0206, 0x1b03204c0880300206, 0x1b43204d0880340206, 0x1983284608a0180286, 0x19c3284708a01c0286, 0x1a03284808a0200286, 0x1a43284908a0240286, 0x1b03284c08a0300286, 0x1b43284d08a0340286, 0x1a03304808c0200306, 0x1b83304e08c0380306, 0x1b43384d08e0340386, 0x1b83384e08e0380386, 0x1bc3384f08e03c0386, 0x1b03404c0900300406, 0x1bc3404f09003c0406, 0x1a83484a0920280486, 0x1b03484c0920300486, 0x1b83484e0920380486, 0x1bc3484f09203c0486, 0x1b43504d0940340506, 0x1bc3504f09403c0506, 0x1b43604d0980340606, 0x1bc3604f09803c0606, 0x1bc3684f09a03c0686, 0x1bc3704f09c03c0706, 0x15c2802704005c0806, 0x160280280400600806, 0x1682802a0400680806, 0x160288280420600886, 0x16c2882b04206c0886, 0x1742882d0420740886, 0x15c2902704405c0906, 0x16c2902b04406c0906, 0x150298240460500986, 0x15c2a02704805c0a06, 0x1742a02d0480740a06, 0x1582a82604a0580a86, 0x1602a82804a0600a86, 0x15c2b02704c05c0b06, 0x1602b02804c0600b06, 0x1682b02a04c0680b06, 0x1782b02e04c0780b06, 0x1742b82d04e0740b86, 0x1782b82e04e0780b86, 0x16c2c02b05006c0c06, 0x17c2c02f05007c0c06, 0x16c2d02b05406c0d06, 0x1742d02d0540740d06, 0x1782d82e0560780d86, 0x144280310600440806, 0x148280320600480806, 0x14c2803306004c0806, 0x150280340600500806, 0x15c2803706005c0806, 0x160280380600600806, 0x164280390600640806, 0x148288320620480886, 0x154288350620540886, 0x160288380620600886, 0x1682883a0620680886, 0x16c2883b06206c0886, 0x1742883d0620740886, 0x164290390640640906, 0x16c2903b06406c0906, 0x1782903e0640780906, 0x150298340660500986, 0x158298360660580986, 0x160298380660600986, 0x164298390660640986, 0x1702983c0660700986, 0x1782983e0660780986, 0x1582a0360680580a06]
private def coreWords_15 : List Nat := [0x15c2a03706805c0a06, 0x1682a03a0680680a06, 0x1702a03c0680700a06, 0x1742a03d0680740a06, 0x1582a83606a0580a86, 0x1602a83806a0600a86, 0x1642a83906a0640a86, 0x1702a83c06a0700a86, 0x1602b03806c0600b06, 0x1682b03a06c0680b06, 0x16c2b03b06c06c0b06, 0x1782b03e06c0780b06, 0x1782b83e06e0780b86, 0x16c2c03b07006c0c06, 0x1702c03c0700700c06, 0x17c2c03f07007c0c06, 0x1682c83a0720680c86, 0x1782c83e0720780c86, 0x17c2c83f07207c0c86, 0x16c2d03b07406c0d06, 0x1782d83e0760780d86, 0x17c2d83f07607c0d86, 0x1c4380310600440806, 0x1c8380320600480806, 0x1cc3803306004c0806, 0x1d0380340600500806, 0x1dc3803706005c0806, 0x1e0380380600600806, 0x1e4380390600640806, 0x1c8388320620480886, 0x1d4388350620540886, 0x1e0388380620600886, 0x1e83883a0620680886, 0x1ec3883b06206c0886, 0x1f43883d0620740886, 0x1d4390350640540906, 0x1dc3903706405c0906, 0x1e4390390640640906, 0x1ec3903b06406c0906, 0x1f83903e0640780906, 0x1d0398340660500986, 0x1d8398360660580986, 0x1e0398380660600986, 0x1e4398390660640986, 0x1f03983c0660700986, 0x1f83983e0660780986, 0x1d83a0360680580a06, 0x1dc3a03706805c0a06, 0x1e83a03a0680680a06, 0x1f03a03c0680700a06, 0x1f43a03d0680740a06, 0x1d83a83606a0580a86, 0x1dc3a83706a05c0a86, 0x1e43a83906a0640a86, 0x1e03b03806c0600b06, 0x1e83b03a06c0680b06, 0x1ec3b03b06c06c0b06, 0x1f83b83e06e0780b86, 0x1ec3c03b07006c0c06, 0x1e83c83a0720680c86, 0x1f83c83e0720780c86, 0x1ec3d03b07406c0d06, 0x1f43d03d0740740d06, 0x1f83d83e0760780d86, 0x1f43e03d0780740e06, 0x1c4380510a00440806, 0x1c8380520a00480806, 0x1cc380530a004c0806, 0x1dc380570a005c0806, 0x1e4380590a00640806, 0x1c8388520a20480886, 0x1d4388550a20540886, 0x1e0388580a20600886, 0x1ec3885b0a206c0886, 0x1f43885d0a20740886, 0x1d4390550a40540906, 0x1dc390570a405c0906, 0x1e4390590a40640906, 0x1ec3905b0a406c0906, 0x1d0398540a60500986, 0x1d8398560a60580986, 0x1e0398580a60600986, 0x1e4398590a60640986, 0x1f83985e0a60780986, 0x1d83a0560a80580a06, 0x1dc3a0570a805c0a06, 0x1e83a05a0a80680a06, 0x1f03a05c0a80700a06, 0x1f43a05d0a80740a06, 0x1dc3a8570aa05c0a86, 0x1ec3b05b0ac06c0b06, 0x1f43b85d0ae0740b86, 0x1f83b85e0ae0780b86, 0x1ec3c05b0b006c0c06, 0x1f03c05c0b00700c06, 0x1f03c85c0b20700c86, 0x1fc3c85f0b207c0c86, 0x1ec3d05b0b406c0d06, 0x1f83d85e0b60780d86, 0x1fc3d85f0b607c0d86, 0x1fc3e85f0ba07c0e86, 0x1fc3f05f0bc07c0f06, 0x184300410800841006, 0x188300420800881006, 0x18c3004308008c1006, 0x19c3004708009c1006, 0x1a0300480800a01006, 0x1a83004a0800a81006, 0x188308420820881086, 0x194308450820941086, 0x1a0308480820a01086, 0x1a83084a0820a81086, 0x1ac3084b0820ac1086, 0x1b43084d0820b41086, 0x19c3104708409c1106, 0x1ac3104b0840ac1106, 0x198318460860981186, 0x1a0318480860a01186, 0x198320460880981206, 0x19c3204708809c1206]
private def coreWords_16 : List Nat := [0x1a83204a0880a81206, 0x1b43204d0880b41206, 0x1983284608a0981286, 0x19c3284708a09c1286, 0x1a03284808a0a01286, 0x1a43284908a0a41286, 0x19c3304708c09c1306, 0x1a03304808c0a01306, 0x1a83304a08c0a81306, 0x1ac3304b08c0ac1306, 0x1b43384d08e0b41386, 0x1bc3384f08e0bc1386, 0x1ac3404b0900ac1406, 0x1ac3504b0940ac1506, 0x1b43504d0940b41506, 0x1bc3584f0960bc1586, 0x1c4380510a00c41806, 0x1c8380520a00c81806, 0x1cc380530a00cc1806, 0x1d0380540a00d01806, 0x1e4380590a00e41806, 0x1c8388520a20c81886, 0x1e83885a0a20e81886, 0x1ec3885b0a20ec1886, 0x1f43885d0a20f41886, 0x1d4390550a40d41906, 0x1dc390570a40dc1906, 0x1e4390590a40e41906, 0x1ec3905b0a40ec1906, 0x1d0398540a60d01986, 0x1d8398560a60d81986, 0x1e0398580a60e01986, 0x1e4398590a60e41986, 0x1f03985c0a60f01986, 0x1f83985e0a60f81986, 0x1dc3a0570a80dc1a06, 0x1e83a05a0a80e81a06, 0x1f03a05c0a80f01a06, 0x1f43a05d0a80f41a06, 0x1d83a8560aa0d81a86, 0x1e03a8580aa0e01a86, 0x1e43a8590aa0e41a86, 0x1e03b0580ac0e01b06, 0x1ec3b05b0ac0ec1b06, 0x1ec3c05b0b00ec1c06, 0x1e83c85a0b20e81c86, 0x1ec3d05b0b40ec1d06, 0x1f83d85e0b60f81d86, 0x1fc3d85f0b60fc1d86, 0x600800800004, 0x610820840084, 0x620840880104, 0x6308608c0184, 0x640880900204, 0x6508a0940284, 0x6608c0980304, 0x6708e09c0384, 0x680900a00404, 0x690920a40484, 0x6a0940a80504, 0x6c0980b00604, 0x6d09a0b40684, 0x6e09c0b80704, 0x6f09e0bc0784, 0x700a00c00804, 0x710a20c40884, 0x720a40c80904, 0x730a60cc0984, 0x740a80d00a04, 0x750aa0d40a84, 0x760ac0d80b04, 0x770ae0dc0b84, 0x780b00e00c04, 0x790b20e40c84, 0x7a0b40e80d04, 0x7b0b60ec0d84, 0x7c0b80f00e04, 0x7d0ba0f40e84, 0x7e0bc0f80f04, 0x7f0be0fc0f84, 0x3e0f82, 0x10007c0783, 0x3f03e4003, 0x10103a0f03, 0x809020780704, 0x1030360e83, 0x819040740684, 0x8183b0364104, 0x1050320e03, 0x829060700604, 0x828390324184, 0x20e0d82, 0x3a0682, 0x1fe0380683, 0xffa000380684, 0x2010328083, 0x2030328103, 0x20502a0483, 0x102a060280484, 0x103a080280484, 0x104a0a0180284, 0x105a0c0180284, 0x10680900a8384, 0x20f00e0083, 0x107a1000c0084, 0x1078070068404, 0x10880900a8484, 0x109a1400c0084, 0x1098070068504, 0x21507a0e83, 0x10aa160780e84, 0x10ba180780e84, 0x2190720d83, 0x10ca1a0700d84, 0x10da1c0700d84, 0x10ea1e0680c84, 0x10fa200680c84, 0x110a220580a84, 0x111a240580a84, 0x2250520903]
private def coreWords_17 : List Nat := [0x112a260500904, 0x22704e0883, 0x3e0402, 0x2bc03c0403, 0x1f022af03, 0x2bd03a0083, 0x15eabe0380084, 0x15fac00340184, 0x2c102a0303, 0x160ac20280304, 0x16081501ab084, 0x161ac40240284, 0x161813016b104, 0x162ac603c0404, 0x16281f022b184, 0x2c701e0003, 0x163ac801c0004, 0x16380f002b204, 0x164aca0280304, 0x16481501ab284, 0x165acc0240284, 0x165813016b304, 0x166ace0340184, 0x167ad00380084, 0x168ad201c0004, 0x16880f002b484, 0x2d307e0c03, 0x169ad407c0c04, 0x16983f062b504, 0x2d507a0883, 0x16aad60780884, 0x2d70760983, 0x16bad80740984, 0x16cada0680b04, 0x2db0660a83, 0x16d833056b704, 0x16eade07c0c04, 0x16f82f042b804, 0x170ae20680b04, 0x171833056b904, 0x172ae60740984, 0x173ae80780884, 0x17482f042ba84, 0x2eb0be1403, 0x37a03c0403, 0x1bdb7c0380184, 0x1be81b006df84, 0x37f032e003, 0x381032e083, 0x1c1b840280284, 0x1c2b860240304, 0x1c3b8803c0404, 0x1c4b8a01c0004, 0x1c5b8c0240304, 0x1c6b8e0280284, 0x1c780900ae404, 0x1c8b920380184, 0x1c980900ae504, 0x1ca81b006e584, 0x1cbb9801c0004, 0x39907e0c03, 0x1ccb9a07c0c04, 0x1cc83f062e684, 0x39b07a0983, 0x1cd83d04ee704, 0x39d0760883, 0x1ceb9e0740884, 0x39f0720d83, 0x1cfba00700d84, 0x1d0ba20700d84, 0x3a306a0a83, 0x1d1ba40680a84, 0x1d283305ae984, 0x1d3ba807c0c04, 0x3a905e0803, 0x1d482f042ea84, 0x1d583305aeb04, 0x1d6bae0680a84, 0x3af0520903, 0x1d782904aec04, 0x1d883d04eec84, 0x1d982904aed04, 0x1dabb60740884, 0x1db82f042ee04, 0x1dc85f0a2ee84, 0x3bb0ba1183, 0x3e0382, 0x47803c0383, 0x1f01f1e03, 0x23cc7a0380684, 0x23dc7c0380684, 0x47d0320103, 0x23ec7e0300104, 0x8fe0202, 0x47f0132003, 0x48102a0303, 0x240c820280304, 0x24081501b2084, 0x241c840240284, 0x4850220003, 0x242c860200004, 0x2428110032184, 0x48701e0783, 0x243c8803c0384, 0x48901a0503, 0x244c8a0280304, 0x24481501b2284, 0x245c8c0240284, 0x48d0132383, 0x48f00e0083, 0x2478070072404, 0x248c920300104, 0x2498070072504, 0x24ac960200004, 0x24a8110032584, 0x49707e0b83, 0x3e0382, 0x57603c0383, 0x1f01f5d83, 0x5770320203]
private def coreWords_18 : List Nat := [0x2bbd780300204, 0x2bb8190135e04, 0xaf20102, 0x57900b5e83, 0x57b02a0283, 0x2bdd7c0280284, 0x2bd8150175f04, 0x57d0260303, 0x2bed7e0240304, 0x2be81301b5f84, 0x57f0220003, 0x2bfd800200004, 0x2bf8110036004, 0x2c0d8203c0384, 0x2c081f01f6084, 0x2c1d840240304, 0x2c181301b6104, 0x2c2d860280284, 0x2c28150176184, 0x2c3d880300204, 0x2c38190136204, 0x58900b6283, 0x2c5d8c0200004, 0x2c58110036304, 0x58d07e0b83, 0x2c6d8e07c0b84, 0x2c683f05f6384, 0x58f0720a03, 0x2c7d900700a04, 0x2c78390536404, 0x59106e0903, 0x2c8d9206c0904, 0x59306a0a83, 0x2c9d940680a84, 0x5950660b03, 0x2cad960640b04, 0x2ca83305b6584, 0x2cbd980600804, 0x2cb8310436604, 0x2cc83f05f6684, 0x2cdd9c0640b04, 0x2cd83305b6704, 0x2ced9e0680a84, 0x2cfda00700a04, 0x2cf8390536804, 0x2d0da206c0904, 0x2d1da40600804, 0x2d18310436904, 0x2d2da60bc1384, 0x5a70b21203, 0x2d3da80b01204, 0x2d38590936a04, 0x2d4daa0ac1104, 0x5ab0aa1283, 0x3e0002, 0x63403c0003, 0x1f0038d03, 0x63503a0183, 0x31ae360380184, 0x6370360083, 0x31be380340084, 0x31b81b0078e04, 0x6390320103, 0x31ce3a0300104, 0xc760202, 0x63b0138f03, 0x63d0220383, 0x31e81101f8f84, 0x31f81101f9004, 0x6410139083, 0x64300e0703, 0x321e440380184, 0x322e460300104, 0x323e480340084, 0x32381b0079204, 0x324e4a03c0004, 0x32481f0039284, 0x64b07e0803, 0x325e4c07c0804, 0x32583f0439304, 0x64d07a0983, 0x326e4e0780984, 0x32683d04f9384, 0x64f0760883, 0x327e500740884, 0x32783b0479404, 0x6510720903, 0x328e520700904, 0x32883904b9484, 0x65306e0a03, 0x3e0002, 0x6f203c0003, 0x379ef40380084, 0x6f50360183, 0x37aef60340184, 0x37bef80300204, 0x6f900bbe83, 0x37d815027bf04, 0x37e815027bf84, 0x37ff000200384, 0x380f020200384, 0x38180d017c104, 0x38280d017c184, 0x383f080300204, 0x384f0a0340184, 0x70b00bc303, 0x386f0e0380084, 0x387f1003c0004, 0x71107e0803, 0x388f1207c0804, 0x71307a0883]
private def coreWords : List Nat := coreWords_0 ++ coreWords_1 ++ coreWords_2 ++ coreWords_3 ++ coreWords_4 ++ coreWords_5 ++ coreWords_6 ++ coreWords_7 ++ coreWords_8 ++ coreWords_9 ++ coreWords_10 ++ coreWords_11 ++ coreWords_12 ++ coreWords_13 ++ coreWords_14 ++ coreWords_15 ++ coreWords_16 ++ coreWords_17 ++ coreWords_18
private def coreClauses := coreWords.map fun w => (unpackEntry 0 11 w).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem coreEq : makeRecipeCore 179651744 0 ps143 [(11, true)] 2271 c143_12input = coreClauses := by decide +kernel

private def tree0 : Clauses := loadBalancedAux (coreClauses.headD (0,0)) 12 coreClauses

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tree0Valid {v} (hv : ∀ c ∈ makeRecipeCore 179651744 0 ps143 [(11, true)] 2271 c143_12input, CheckpointKernel.validCl v c) :
    tree0.All (CheckpointKernel.validCl v) := by
  rw [coreEq] at hv
  unfold tree0
  exact loadBalancedAux_all (hv _ (by decide +kernel)) _ _ hv

private def patchWords0_0 : List Nat := [0x3b86f0d20484008, 0x3b86f0d20fc41a9, 0x3b86f0d22a841af, 0x3886f0d20ac3902c03c0700a012018000c1c8, 0xee1bc3483f04204c61cf, 0xf51ec3881b03004808871d6, 0x2f80109c0780a012020038825c, 0x210020780a012020038727a, 0x37c6a8cf0023602404608004092a4, 0x17c258390020780a01202003892a6, 0x4e0941181e0340386332, 0x420041d02e03c0386402, 0xd218c3903e0780c86403, 0x44c04808c1000f0120200389406, 0x2b1682b0540a60580a07426, 0x9e10c2080103c048645f, 0x1302404005008c1082001e030040a46d, 0x3f0e4198320600640807471, 0x17c1c8011301182002e0540780a012020038d4d5, 0x21782c01e0240406504, 0xe41983206007c0c81001e034050a53a, 0xb3026044068360600b0753b, 0xab1702c03f0780e01987541, 0xf4188130220d05543, 0x1a43181e0380485544, 0x5e08c3c0720cc0c8656b, 0x630be1340083405c0b01402603c048b575, 0xf3026044068360600b07577, 0x1da3847a07e0f41d06579, 0x23c4582f0022204005c0a41382502a024038d584, 0x260e81502202802865c1, 0x4c08801b1802855c2, 0xf01c03506603004065c4, 0x2e45682404408055c9, 0x840083a07007856cc, 0x130600b015022020028770e, 0x1e60cc118210260b0670f, 0x2c140260400205718, 0x3685f0b214c2681e030048872b, 0x7981301a0f01b0340600b0873d, 0x788130221f03906a0c81808743, 0x690d81981e030058098775c, 0xe61a4360360600b06763, 0x1c43486c0780d81802e058098976c, 0x520041c01e024040677c, 0x1e8210260a04799, 0x2b07c0c80f01c02804877a7, 0xf01c83506603004867a8, 0xf61c40d81a03004808877a9, 0xad0260345e07c0e419077aa, 0x5a0941d01e03406067ca, 0xe21b01e0360680c01702c050098a7cc, 0xf01c83506606404867cf, 0x7c00ad002400857fc, 0xdea06c27fd, 0x6a0f81d01a0300386800, 0x1f43a8010e40485801, 0x7e0a4320620c00806806, 0x1fc3280c0100185809, 0x7d0021e834060028020780a, 0x2f0e81c031060044080780c, 0x7c0e41a8320600640907815, 0x57b02b5f03876, 0x637c7000838ac, 0xc860f01602603803068b6, 0x64fca008838c4, 0x1d43886d0c61c858cd, 0x21507a08438df, 0xd11bc3500f01a02804878e0, 0x3441c8351bc0780d01802804898e1, 0x1a63446c01a03002068e2, 0x2f4558f41d038058e3, 0x1dc3983a05c0a058e4, 0xf61dc3901200c00068e5, 0x1562a45b03e0780d868e6, 0x7e8eb17a2ac48e7, 0xd61a47f0fc1ec1f868e8, 0xe61a45b0b01441c068e9, 0x7a0e4520a214009068ea, 0x19c3281e03405058eb, 0xc21c83303e0780b868ec, 0x7a0ac5a0a81400a068ed, 0xfa1e4378b414428068ee, 0x1f4358b415028058ef, 0x3786301e1e048f0, 0x3dc758a814c28058f1, 0xf21843203c06c09068f2, 0xd61845f0bc16c1f868f3, 0x7d0d21943b03606008878f4, 0x16a2bc530780e019868f5, 0x16a2c45002e04808068f6, 0x1d8010d80f01b03405c0b01502804c0780a01202003908f7, 0x7d1f03c0740e60f019878f8, 0xfc1e83c06e03c06868f9, 0x1bc3383606808858fa, 0x3cc7783606008858fb, 0xea07c3e0780e407068fc, 0xfe1ac3c01801001868fd, 0x2c45487c0e419058fe, 0x7080d0020f01b0340600b088ff, 0xfe1a4300240440806900, 0x1622a47e0ee1c82b86901, 0xf41b83406001c0206902, 0x7a0ac3a0680c00806903, 0x600a8110200200086904, 0xdc1a0330600100006905, 0xa71602b01b0300580a87906, 0x1a82f01e0404907, 0xf41d0340600280206908, 0xa9148280190240440807909, 0xe91ec3881b030048088790a, 0x7e0a41100a008008690b, 0x44c08a024040590c, 0x4a0f01901c024018690d, 0x780c80e01200c010690e, 0x6c18026040040590f, 0x520e0180180200286910, 0x7181900e00c3c0660700988911, 0x2bb81902a0244912, 0x678390660bc138180240188913]
private def patchWords0_1 : List Nat := [0x6c0d21a0060090100140188914, 0x17a2a4500300440806915, 0xe901200c5b0a206c0887916, 0xd83204c0804917, 0x620941c01a0300206918, 0x57b1c22cc098010ec1b07919, 0x7838064098491a, 0x2bbc7d032044491b, 0xa70e61a4328b61601c0791c, 0x18825026050491d, 0x150f01a03301e030020791e, 0x1b4328010d0020591f, 0xc6e07c04e480340606920, 0x7e0bc118180100186921, 0x21f83c01e0240406922, 0x7b0ee0bc3806004c0807923, 0xe61ac348360600886924, 0xfe1b4300240440806925, 0xfe19c300240440806926, 0x670f41b80f01a01c0287927, 0x3c3e0720cc0705928, 0x3e8750021e84929, 0x220141d034050068692a, 0x5609c5f0b60fc1d8692b, 0x17a2a4550700d4188692c, 0x790da1f83e03c05c0780d014024038b92d, 0x4c3f07a0f0068592e, 0x9e0042c04a024040692f, 0x690661f83d0780e41c03506603c048b930, 0x3c3c0720cc0485931, 0x2f0420041c01e0240407932, 0x7e0bc1d0220340600a00a010008a933, 0x6d0be1340083c05c0780a012020038b934, 0x1e44e08e06c0d0110200380389935, 0x7a0e41a0140040006936, 0x4f002148260360680c01602804c048b937, 0x5e08c1080103c0486938, 0x7e084560aa0d81a86939, 0x7a0843c0720d40c8693a, 0x3306204c393b, 0x790f81b01e03605c0b0793c, 0x43f06c0780d81a02e0580a00f014024040d93d, 0x3706604c393e, 0x3f0d419031060048088793f, 0x8107e0ec1c8210020787940, 0x7e0ac1000800c0006941, 0x3305a0841f01e0340607942, 0x6c83906a08c108540841008943, 0x9e0042f05a03c0506944, 0x2060cc168210320686945, 0x8182f0320f81d01e0340508946, 0x1dc368610261e05947, 0x17c2704c05c0b01502801c0289948, 0xf21c81f03906a0c81807949, 0x1b4348650261e0594a, 0x1f43c834044080594b, 0x42704c0780b81602a050038994c, 0x4f0bc1480f018028048794d, 0xbe1142602c050098694e, 0x4c83906a08c40054084100894f, 0x1ea394790780e41986950, 0x1fc3706c05c0b01502801c0289951, 0xbe10c2602c0500986952, 0xfe1ac3602c0500986953, 0xbe12c2602c0500986954, 0x3d85d0b614c1e0320380488955, 0x3f046260480800a01082001e030040b956, 0x5f0960043c01e0240407957, 0xec188011302003d0780a01182104003c040d958, 0x1c835042004400580a81202104003c038c959, 0x3c85d0b21b01e03605c0b0895a, 0x41c02a024040595b, 0x990720d4400540901082001e038038b95c, 0xd90720d4108540901082001e038038b95d, 0x5f0720042e0440780d81702c0540780a012020038f95e, 0x2641c8351001d0310600a81202001e038038d95f, 0x13225c1f83b0022382804808c1082002003c038e960, 0x1e43e03c06c0b8160240380389961, 0xf21742c83c06c0b816024038038a962, 0x13617c2580113c2703e03005c0a80f012020038e963, 0xa613c2a0360680886964, 0x1ba364600540841006965, 0x13a264400540841006966, 0x42c04a0240405967, 0x8c1101502704c0901187968, 0x991102002a04e0901007969, 0x17c2984f0761701e036058088996a, 0x678c010c20840046084100896b, 0x1920046c0d203c048696c, 0x1b22641c82f04215021040038038a96d, 0x12223c008981001502404003c048a96e, 0x79138258460840f81d8796f, 0x44d08e1001202304003c0389970, 0x164278360680885971, 0x790e81881b0340440807972, 0xbe1742c8530960ec178210020880f012020038e973, 0x9f13621c400440841007974, 0x9b13217c2684b11c2002a01e038038b975, 0x1362642f84b07e2384005c0a81481e0340580780e0140240392976, 0x9d136264400500841007977, 0xb614c2a0360680b06978, 0x44c0921001202304003c0489979, 0x107c0e01701e020038797a, 0xcf1360ec1982f0a4048797b, 0xc107e0ec108011b0078797c, 0x23786c01e024040697d, 0x2c8520780d01901c028048897e, 0x5b0b214c1e0360680b0797f, 0x3f0560044c01e0240407980, 0x13223c400540841006981, 0x22784c01e0240406982, 0xe41982f0022604705209c1280f012020038d983, 0x37c008d81a41602404603c0489984, 0x4c83f0560042b05409c1282104003c038c985, 0x1ba0f41d83905200424046080078a986, 0x1e43a83c05c0905987, 0x4c8550722404708210013821040044080c988, 0x13223c4b0560a81086989, 0x8f07a0bc0085c0a01382502a020038b98a, 0xfc158011382382704a03c038998b]
private def patchWords0_2 : List Nat := [0xd504a0044805009c128230440800981001e020038f98c, 0x7e0ac24046080080698d, 0x107c0e00f014024040798e, 0xb614c24896120230698f, 0x2f83f0720bc0085c0ac1382604a0900a80f0120200390990, 0x11e0bc15801138258460820b81582704a024038e991, 0x6588f07e0f4158010b81380f012020038c992, 0x1920046c01e0240406993, 0x3d0720ac008980b80b80f012020038b994, 0x9d132004470500901182104003c038b995, 0xe40085c0ac1382604a0880b80f012020038d996, 0x4c83d0720bc2e04e0380388997]
private def patchWords0 : List Nat := patchWords0_0 ++ patchWords0_1 ++ patchWords0_2
private def patch0 : Patch := patchWords0.map (unpackEntry 12 11)
private def chunkGoal0 : Prop :=
  ∀ (v : Nat → Bool), tree0.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch0, CheckpointKernel.validCl v e.2

private def chunkCheck0 (trace : List Nat) : Bool :=
  checkChunk 12 4095 81 768 tree0
    (CheckpointKernel.BitStream.mk 0 0 trace) patch0

theorem chunkSound0 {trace} (h : chunkCheck0 trace = true) : chunkGoal0 :=
  fun _ => checkChunk_all h

private def tree1 : Clauses := applyPatch tree0 patch0
private def patchWords1_0 : List Nat := [0x38050060044004, 0x20780a01201c020622d, 0x20780a012020038625c, 0x17c0085a0b0020527a, 0x1321041f8390021782a04e0840a80f012020018e297, 0xdd0a61441e8011b03202a042068088b299, 0xcc1282404708c10c1502704c020018b29d, 0x7208c2e04e0980b862a1, 0x10540780901001c01872a3, 0xdf19e0046c0c80a813024046080040b2a4, 0x107c0c81501e02804872a6, 0x140180103c03853bb, 0x11302400f01202001873bc, 0x10840780901001c0187406, 0x4f08203c0081e020018745f, 0xba1040081e024040646d, 0x23686401401c0206479, 0x2d8530760cc448d, 0x17c2582804c08054d5, 0x27c2f85d092004490840a404894d7, 0x1ba36c6c890104200657d, 0x450820fc1c8370022602f05409c1080f012020018f57f, 0x1be3546588810c2006580, 0x4d8930b614c4582, 0x4c8920b81502901c0280488584, 0x4f0020780901001c0187590, 0x9d0820fc1c82b0021782d0540a01080f012020018f5dc, 0x13624c2f83b00217029044054048a6bf, 0x13c2180102401856ca, 0x410021782901e0240407770, 0x4c8880a81382604808c1008772, 0x4d89e0bc1702801e038040877d, 0x2180111c0780901001c018878d, 0x22684701e01c02068e1, 0x4d8990be1442483b0021502902a028048c8f7, 0x3f06a0c4168011b02504708c0ac1502804e0981080f0120200193914, 0xb21542f01e038038692f, 0x42b0500881081c0360440209934, 0x3644f88b07e0e44705c0ac1502704c0840d8d937, 0x264478560a8108593d, 0x15c2981a01c0205943, 0x86004290460240186948, 0x4d8991261702b054098108894c, 0x4c83906a08c2b054084100894f, 0x3404a08810c2002f0540a01282001e020028d956, 0x3485f0ba14c2481e0380488959, 0x218010bc1380f012020038895c, 0x1a8258480820a814824014024020a95d, 0x1a627c1f8540a41201a014024020a95e, 0x620f81701e034038695f, 0x4c8390b81582a04c0881088960, 0xac270480800f81701e0380389962, 0x11302480f0120200187963, 0x3746c8540841005965, 0x2744c8540841005966, 0x1be27c2f83f056028696c, 0xe4178560a8108596d, 0xdb0023706b09c12c250420820b013024046024018f96e, 0x26c4b89c0ac1402601c0240189970, 0x9b12e2302e0500981187973, 0x154278180200185975, 0x3f0a0118210400600807976, 0x3907c0c80f01c0280487979, 0x3c85909e1142082e048080897b, 0x278470720046e0980bc1702b0500980880f012020019097c, 0x9b0022600f012020018797f, 0xbe15c2380109c0386983, 0x15c208010240405984, 0x8f0022600f0120200187988, 0x1b635c6e01c024018698a, 0xdd07a0e4188010a01180f012020018b98b, 0x590a610c2f01e038038798e, 0x8d81342600f0120200188990, 0x13a26c4c8500841006991, 0x4c8960b81582a04c0881088992, 0x4c88f10a0e4270440800808994, 0x1742a8010a40485995, 0x1b20e42e0560a8130250440840a8a996, 0x4784f0021580f0120200188997, 0x3f0720942a0480800807998, 0x720c4128540981206999, 0x7a0e42a042080080699a, 0x3f07208c2e04c08c0f0799b, 0x760dc1e01c024018699c, 0x4107e0f41983105608c0085e0a81402101e024040f99d, 0xfc198310560046c01e024040999e, 0xdd1ae0f4198310562282b0540a010811012020028f99f, 0x9912c2502b05409810879a0, 0x390ac1502204206c08879a1, 0x2b0b81582a04c06c0b079a2, 0x7e0ac2e0560a81302204206c088a9a3, 0x1742a80102404059a4, 0xdd1b20e41b8560a810879a5, 0x13a2641f83d0660c41585e0b81582a0500981081101202002929a7, 0x46309c1302182a04208001899a8, 0x3646a8390b81582a04c08810899a9, 0x34c678560a010859aa, 0x1ba3646b0560a810869ab, 0x1c85e0b81501f01e03805089ac, 0x2782f0520a01380f01202003899ad, 0x6c8d60b81582a04c08810889ae, 0x120140081e02803869af, 0x20f81d01e02803869b0, 0xaa0042d01e01c02069b1, 0x26c4985b0a612459b2, 0x390a81102104004408079b3, 0x3646a8010a81481902a02804899b4, 0xe41085c0ac13059b5, 0x6d8dc18c258480820981202301c024018c9b6, 0x3641c8230b81582a04408410099b7, 0x1ae25c1b82b09402869b8, 0x13624c2a83b0022602902a03c048a9b9, 0x3b0a01282204205408879ba, 0x498890022602c0540a412015014024020c9bd, 0x164278680700b81401801c02099be, 0x85c0a81481902a02804889bf, 0x26c498560a013059c1, 0x9913c2480f01c02804879c3, 0xfc1584808c10059c5, 0x390ac1502204208008879c8]
private def patchWords1_1 : List Nat := [0x951042002804408410079ca, 0xec198560a013059cb, 0x9b1182182e05009811879cc, 0x1c85c0ac1502604206c0b089cd, 0x2240089a13007859ce, 0x16c2983b06615859d4, 0x26c4985b0a615859d5, 0x5f12c250460820ac15079d6, 0x20e81401401c02069d7, 0x13e2244805009410869da, 0x9912c2402b05009810879df]
private def patchWords1 : List Nat := patchWords1_0 ++ patchWords1_1
private def patch1 : Patch := patchWords1.map (unpackEntry 12 11)
private def chunkGoal1 : Prop :=
  ∀ (v : Nat → Bool), tree1.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch1, CheckpointKernel.validCl v e.2

private def chunkCheck1 (trace : List Nat) : Bool :=
  checkChunk 12 4095 81 768 tree1
    (CheckpointKernel.BitStream.mk 0 0 trace) patch1

theorem chunkSound1 {trace} (h : chunkCheck1 trace = true) : chunkGoal1 :=
  fun _ => checkChunk_all h

private def tree2 : Clauses := applyPatch tree1 patch1
private def patchWords2_0 : List Nat := [0x28030020784004, 0xb1e0fc1c82f0020500900c010018a14b, 0xbc1c02c0500600a00c0100189243, 0x7b0de1843e03a0680b8140260400780d00e008000f265, 0xfa1843d01a030028627b, 0x3c0081e0200185296, 0x208390021380f0120200188297, 0x24c448560a01085298, 0x1e0140084003c0186299, 0x4983b0660a42d048034020829a, 0x13421801094048529c, 0xe41a85c09c110529d, 0x1ba36460094104200629e, 0x2a8410220140081e02401882a0, 0x3646688410420052a1, 0x6c0d00d01702c05009872a2, 0x23606901e02401862a4, 0x264498370660c42b05009810892a7, 0x821001502804408410072a8, 0x17c2383f05211052aa, 0x5f08a0600a00c01001873bb, 0x24c2d8530922502801a02802093bc, 0x1041c8010a80780a01201001893f4, 0x730de0e41a8230421f03d078048078b405, 0xf41c854084100545f, 0xf41c854084100546d, 0x42f0540700780a012010018947c, 0x1b22641c8350a8050648c, 0xb01580d81802c054098749e, 0x4107e0a42204206c08874a1, 0x3087a07c0e81501e03402884a4, 0x1a624c1d8330b406864c7, 0xdf1903182604808c10074d4, 0xd913216c298390b81502704c0780d0b4d7, 0x10e40f01a03202804874e9, 0xaa0042f05203c04864f1, 0x5a09c0f81d02e0540a074f4, 0x8560a01301f03803c04884fa, 0xba1442a01a0280206500, 0x9210c2f01e0380486504, 0xf21d43603c05c0b06508, 0x3087207c0c81501e024028850c, 0x1c1f03a05c0785511, 0xbe10c008520240186575, 0x390b815827044078090757f, 0xaa114230180200186581, 0x4483f07a0a44b05e0b81588584, 0x7e0041c0320240186585, 0x17c2e841002020558a, 0x12e23c4c018024018658b, 0x26c498d61a0330559a, 0x13af0078359f, 0x24081501201e4b01e00800085dc, 0x1841e83b0661d8380660c4098964b, 0x5b0a41100e0120080007698, 0x8981241702a05202804886a8, 0xd21f03901e03801066be, 0x264478760e818856bf, 0xbe10c2300c01001866c2, 0xcc178760e018856c6, 0x64048050740b80f01a02400096c7, 0x983a05c0a046cf, 0x1ec3783f0460840980d00e0143e0780e41981e036058091170f, 0x1f0120041001a030018776e, 0xcc148760e0188576f, 0x1b8210020784770, 0xde19c3806406c0886771, 0xbe11c290120140106773, 0xae13c23018024018677d, 0x398230021f01e03605c0b01402403c010c78b, 0x460840087c0e40f01702c048078a78f, 0x21f03903c06c0b81602403c048a869, 0x398130f80f01b02e0580908894, 0x1f83d0780780b81602403c0689895, 0x92100050090060080007899, 0x13624c410760e0188689c, 0x5881b02203c0483a05c0a0889e, 0xb703603c0483a05c0a078a1, 0x264498940ac150260480841009913, 0x15c278180240185914, 0xd91321702a0420800707922, 0x13a264420440841006937, 0xfc1484a0881085940, 0x4e83d0620ac2804a020028894c, 0x1322046b0d01982406956, 0x3f09c1302504405c0a87958, 0x1322542e04e098110695e, 0x9912c2082b054088108796e, 0x990721582a044084100796f, 0xbe15422818010018697e, 0x1b22641e8390b80706985, 0x3f0b8138260440780b8798b, 0x991382582e056098110798c, 0xb615c2e01c0240186997, 0x44d09803c020599a, 0x4e89906209428044084100899d, 0x991382382e04e098110799f, 0x3f0b8158260440780d879a6, 0x1be31c4208208810869a7, 0x4c8941041582a04c08410089b6, 0x374008da1b002059b9, 0x5c09c1302504805c0b079bb, 0x20f81c01e02404069bc, 0x2641c85c0ac138260440840d899c4, 0xa61442703a05c0a069c6, 0x37c6688410420059c7, 0x390b8138260440780b879d1, 0x3644c83905a2502b05409c13099d2, 0x1b634c6809612023069d3, 0x13a2644485f1181582a04e098128a9d8, 0x390ac1402104006008879db, 0x5208c1e01e03804869dc, 0x1a624c198310a004069de, 0xd91ac3102e05608810879e4, 0x11220c4e01e03804869e5, 0x991101502704c09010079e8, 0x3644c8390b81502704c08007099ef, 0x3c86305c0b01401e03804889f0, 0x8911c2302e04e09812879f1, 0x46d0d803c02059f2]
private def patchWords2_1 : List Nat := [0x22604901e02401869f6, 0xb614c1c85607c0d00f01a028048a9f9, 0xfc0083a07002059fb, 0x6d8d307e0041c01201001889fc, 0x5b0a60041f03803c04879ff, 0x3646a85c09c1105a00, 0x9912a170270440841007a02]
private def patchWords2 : List Nat := patchWords2_0 ++ patchWords2_1
private def patch2 : Patch := patchWords2.map (unpackEntry 12 11)
private def chunkGoal2 : Prop :=
  ∀ (v : Nat → Bool), tree2.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch2, CheckpointKernel.validCl v e.2

private def chunkCheck2 (trace : List Nat) : Bool :=
  checkChunk 12 4095 81 768 tree2
    (CheckpointKernel.BitStream.mk 0 0 trace) patch2

theorem chunkSound2 {trace} (h : chunkCheck2 trace = true) : chunkGoal2 :=
  fun _ => checkChunk_all h

private def tree3 : Clauses := applyPatch tree2 patch2
private def patchWords3_0 : List Nat := [0x2e45480714c0f05016, 0x7a0dc178070e81a030032030048a10e, 0x350461f01d02804c0607128, 0x3d01201c3a0680c00c812020030050b12c, 0x7d8f10f23d8740e41c41b83406007c0f01b02c04c079019e, 0x1722a41280714c0f061bf, 0xd4118210f809051cf, 0x7b8350461f01e02804c06081d9, 0x3f8790ee18c038bc16c2c8570a61482885006607c0f01d034058011425e, 0x1722a43280714c0606293, 0x3b86100e0604294, 0x6a09c370640c008062b2, 0x368670c201c42b6, 0x1a8230421f043f6, 0x7f0f81c81e03204c09073f7, 0x1d83505a08c038f60f81d81e03204c060c3fe, 0x1181f0780b04405, 0x2f45a8380600a8542d, 0x194281f01f03a0700c81802a0500980d01201c018f42e, 0xf61cc3e03c06c0b0642f, 0x1722a4038a60c80f06436, 0x3f47a8380600a85461, 0x5482f0120f81e024044078846c, 0x1d40386e0c8010546f, 0x790f80f01b02e05809074ff, 0x78780e4198450a, 0xfe19c550a4144190651e, 0x5e094118210f80f01c03004c060a520, 0x2f45887a0e81a05521, 0x741524, 0xb916c2881b0340480887530, 0x38050fc1e81c03004c0788535, 0x3886507a01c300320480608536, 0x1083c0700c81301e0300488538, 0xb701201c34066050098753f, 0x3886f0ca1f01e0320340508542, 0x24038050d01983202804c0909547, 0x1b82100e060456b, 0x7a0c43a0680c00806576, 0x7b82d0460f014026040060857b, 0x3e4768a414428055a2, 0x3dc1d83705e3981f03c04c07895a4, 0x1722845303c05809865a5, 0x3e86100e06045af, 0x1e47e0f21c83885e0a61481981e02c04c088d5b1, 0x1b4308070f006055b8, 0x2a4048a20780d81202202403895bd, 0xa914a01c1e03a05c09075c8, 0x1fc3986f0261e80c014014008970f, 0xf702601c1c03204c0807739, 0x2c1c02804c0605741, 0x3b87c0c80f01902e048038876d, 0x1fc3287c0780b01301e034050978f, 0x5881101e0243706805c0a08796, 0x3c07303c0700c01602804c08097d2, 0x6f0c20340480700a3d83e0760e01903103c0600b01402603c06137d3, 0x3997340c037d9, 0x5e08c1c02a03004867dc, 0x41e02402a1400c00867e8, 0xe9012014018b614828877eb, 0x36065cb01201c0006824, 0x900a2903d0680cc1901d02804c090b825, 0x528190120141d0380500988826, 0x981101a1c81b0320600b08827, 0x3997340c03828, 0x7e08c1083c05c0306829, 0x3e0780e00f018024040782a, 0x1d23940487e0ec1c0682b, 0xde18c1c02804c048682c, 0x38c7403a0700b81602804c080982d, 0x3a4048050f81d832062078090982e, 0xef01e00c780760e0188782f, 0x7180f01a00c7402e0580a08830, 0x3c40880f1d00f01d02e0500909831, 0xb41183c03c0485832, 0x1c01f0300540980f0100140189835, 0x591b24090388f, 0x740b81502803403868a3, 0x740e01502803406068a8, 0xa901200c520760c818878a9, 0xe61c43602e0580a068bc, 0x7c0f01d03803c06068c1, 0x1e1f03901e02401068c5, 0x630c201c1e03605806078cd, 0xe61c43d03a05c0a068e0, 0x2ac5483e0780d858e6, 0xb915a0f41680707406078ea, 0x1cc3880900a2903e0760740a01301a01c030d8f7, 0x1ec3883c0640905902, 0xef02203c5b0b00ec1c07906, 0x7b0e61bc3b0360600b0791e, 0x3281500e3d87107c0ec1d0380620780c81602804c0810920, 0xf71e43981c03204c080792d, 0x2203c048e80ec1c01b03005c0a0a934, 0xb701e024770e805c0a0793a, 0xee1bc3e03c0640986947, 0xfe1f03d03c06c0c8160260480780d01401c020e94a, 0x57702201c02d7c030028794d, 0x1ec32830058098594f, 0x1ec3781100e1f01e03806c0c01602603c048d955, 0x7f0de19c3e0720780d816014024000b957, 0x1fc0387a0dc020595d, 0xb701e0243706805c0a07963, 0x6d0ce390710e00f41d03101e034050b96b, 0x150220340380392c0780c012014010b970, 0xec1cc0f01802c050098797c, 0x1d437838060098597d, 0x3e0720640a80f012014018897f, 0x3a4338110121f03b0700c40289984, 0xee1bc1f8380500986986, 0xf701e3a01d02e0500807988, 0x1ee2dc048070500986990, 0x146064048031481f0370680c81801d038050098e991, 0xe91ec3b03e0760e01b07993, 0xe501a0147b0e80ec1d03602c050098b998, 0x7f0de1b47b0e20ec1d031014024000b99b, 0x3687e0f81d00f01a02804889a3, 0xf71d03981c02804c08079a4, 0x7b8090740e01702804c08089a8, 0x7681301a0140083204808089a9]
private def patchWords3_1 : List Nat := [0x748090061f83b0700c818889ac, 0x38c068070060f01802c05009899b3, 0xfe1943e03c05809869b4, 0xef1ec3883b0740e018879bd, 0x1d238c7b07e0f81d869bf, 0x3a07303c0700c01602804c08099c0, 0x740760e81c03103a0700b81602804c080c9c2, 0x5180d01201c0182c05009889c9, 0xb701201c0082804c08079cd, 0x1d202403c961c41f03b0740e01881e0380600b01402604006129cf, 0x740e01402603002069d0, 0x7480900a3d83e0760c818889d4, 0x34048051ec1f03b0740d81903103a0700b81602804c08119d9, 0x6f1ec3a03f07c0ec1c0320620580a01301e030040f9dd, 0x230f81c81e02602401079e0, 0xf701201c1c02804c08079e1, 0xfe1ec1f83e0760e81c079e2, 0x7180d00e00c7402c05009889e3, 0xf61c41d83a0700c818879e6, 0x7f0e618c3e03c05809879e7, 0x6f01a024028f60f81d8380640c40f01d02e0580a01302003c06139e9, 0xee1d00e81702c05008079ea, 0x3fc7182c05009859eb, 0x194038050f80f01602603c06099ec, 0xf01702c04c03059ed, 0x3d8710760e81c03103c05c09099ee, 0xf71cc3801902804c08079f3, 0x7e87f0d23d8790ea1c81d837038064098c9f4, 0xf61cc0981101a01c008f60ec0c818026048080e9f5, 0x5d8a70e61a4328f21d43903f07c0ec1c0c9f7, 0xef0fe0340480700a3d8740760e81c8320620580a01302403c04939f8, 0x3bc7b0e81c81f03b0720d41903102804c080d9fa, 0xfe1ec0981100e3d83e0760780c818026048080e9fd, 0x2c683c05c03849fe, 0xbd1642981c03204c0807a01, 0x2601c7b07c0ec1c81e0380640c01602804c080ea03, 0x3940680700a0f01802c0500989a04, 0xa500a2b05303c0700c016026030028ba05, 0x2941281300e0141e0380600989a06, 0xb4128070780505a07, 0x1281900e014540a607c0f08a08, 0x7181901200c730b81502988a09, 0x15219c048071440f81e036060088aa0a, 0xa504a0640380507c0f07a0b, 0x1ee064038b81502986a0c, 0x770ce01c3a0d, 0x3c43f8790d63d8740e41c42a05307a0dc1a0330640c00f01b02c04c0315a0e, 0xfb1e23847b03c06c0b07a0f, 0x770de2e0540a60cc0487a10, 0xf11d23d8720720c81801f03c06c0b0ba11, 0xe70ee0940c8071ec390710b81502985203e0780d8180260440513a12, 0xf51e239c3a8e40dc1907a13, 0x1762845303c0580986a14, 0x3b87300e0204a15, 0xb903200c7b0e206c0887a16, 0x548a50e62d83f07c0ec0388a17, 0x620bc1283e03c0506a18, 0x15228c5b03e0780d86a19, 0x7201c1d02a0500086a1a, 0x1c1f03a0300505a1b, 0x39c5c81900e2885a1c, 0xfd1fc3d81f0360680c07a1d, 0xf61782d85103e0780d81a030058088ba1e, 0x70fc0f81e03a0600407a1f, 0x1186c0d01981e0280240388a20, 0x548b607c0f01b0300480888a21, 0x6d0ce18c3c01e0300487a22, 0x348670c60384a23, 0x7b0ec1b01e0360600b07a24, 0x308070d80f81e0360580608a25, 0x1b43386307e01c3c0680500609a26, 0xb41083c03c0605a27, 0xa916c2901e0360480887a28, 0x19c328070f00605a29, 0x2c45483c0640905a2a, 0xee1843401a0300206a2b, 0x3c8690c60384a2c, 0x548b60f81d83806406c0c08a2d, 0x3704e01c3a2e, 0xdc108280340605a2f, 0x630d81981e02c0500987a30, 0x1a43183e0780785a31, 0x3886502601c4a32, 0x1c43281a0280205a33, 0x5480900e0f01b02a0480888a34, 0x1522945b07e0ec1c06a35, 0x3f06e0cc0386e0d01807a36, 0x7b0da18c300320480807a37, 0x1983100e1d83806205c0208a38, 0x1520cc5b07c0ec0f01201801c010aa39, 0x328070e01981802c04c0608a3a, 0x3f04e01c3b0640c40907a3b, 0x6e0cc0382e0300206a3c, 0x1e82100e0604a3d, 0xf21cc0f01c03204c0807a3e, 0xcc168640c41801e02403c0609a3f, 0x3f87300e1b81b0300580208a40, 0x760943806c0cc0c06a41, 0xf01902403c0105a42, 0x3686500e0604a43, 0xf71c2024038780d01987a44, 0x3d0660ac3d0740d81a07a45, 0x5483300e2c0150240300108a46, 0x6f0ce0f40383a0540607a47, 0x38c708e61782983e0780d01989a48, 0x7a0e43a0620c00806a49, 0x15e29c5b0360680886a4a, 0xe901200c1b0300480887a4b, 0x1c4328070300205a4c, 0x152024038a405409010012020010aa4d, 0x38030dc1a0330600300208a4e, 0xe700e00c5b0a206c0887a4f, 0xf71da3847103a0540887a50, 0x7d0ea194380660300407a51, 0x7e0ec1c03606206c0c07a52, 0x3b04e08c3f0760e00c07a53, 0x1a43282700e1c0370300400609a54, 0xee1a41f80705c0a86a55, 0x1622a43283d04e08c3c070060060aa56, 0xfa01c3c0720d01800c014024020aa57]
private def patchWords3_2 : List Nat := [0xe700e0145b0a406c0907a58, 0x3d8740e20f41d0340600780d81802c048088da59, 0x70ec1c0360660600b07a5a, 0x588a902201c1d0340500608a5b, 0xa700e014018360480887a5c, 0x7a09c118070740606a5d, 0xe700e014018360480887a5e, 0x1c0287e0f01c01802c0540409a5f, 0x19c038780e40105a60, 0x7d0f61cc3b0360600b07a61, 0x3e86700e1e01b0300580108a62, 0x3c47287a0e81a05a63, 0xa90220243b07006c0c07a64]
private def patchWords3 : List Nat := patchWords3_0 ++ patchWords3_1 ++ patchWords3_2
private def patch3 : Patch := patchWords3.map (unpackEntry 12 11)
private def chunkGoal3 : Prop :=
  ∀ (v : Nat → Bool), tree3.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch3, CheckpointKernel.validCl v e.2

private def chunkCheck3 (trace : List Nat) : Bool :=
  checkChunk 12 4095 81 768 tree3
    (CheckpointKernel.BitStream.mk 0 0 trace) patch3

theorem chunkSound3 {trace} (h : chunkCheck3 trace = true) : chunkGoal3 :=
  fun _ => checkChunk_all h

private def tree4 : Clauses := applyPatch tree3 patch3
private def patchWords4_0 : List Nat := [0x19c3e07203c01050a2, 0xce01c2126, 0x16e01c1e0380640c014026048080a12d, 0x1b41882f00e0505131, 0x148070ec1d0380620c0010818a, 0x1b83300e0204196, 0xe014018740e418061a1, 0x1900e83831b0, 0x15f4098050e41b03203205809091bf, 0x3686100e06041c0, 0x710de1a4158720580780a012018000b1c8, 0xf61ac338050fc1e03706c0700c00a01001c000e1d9, 0x3d02601c0087606c0c814026028008b1dd, 0x3d04201c31e1, 0x3a4048050c81881e03604808892b2, 0x1f83706a01c02d900780600900c010000c2b4, 0x480700a00c7306805009882b6, 0x7b8e306e3981e03806409810018024028c2ba, 0x140081402403852bb, 0xf01702401c01052d2, 0xf01902402401052d3, 0xf01602601801852d7, 0xf01902602401852da, 0xf01702c01c03052e6, 0xf81e02e03c03852e8, 0xf81e03203c04852ec, 0x1702704401c0105300, 0x170290440240105301, 0x170260460180185305, 0x170290460240185308, 0x1702704c01c0305314, 0x1782e04e03c0385316, 0x1782e05203c048531a, 0x1f03706401c010532e, 0x1f039064024010532f, 0x1f0360660180185333, 0x1f0390660240185336, 0x1f03706c01c0305342, 0x1f83e06e03c0385344, 0x1f83e07203c0485348, 0x1f03b0740d80d8160180200289355, 0x2704708401c010535a, 0x27049084024010535b, 0x27046086018018535f, 0x270490860240185362, 0x2704708c01c030536e, 0x2784e08e03c0385370, 0x2784e09203c0485374, 0x370690c40240105385, 0x370660c60180185389, 0x370690c6024018538c, 0x370670cc01c0305398, 0x3786e0ce03c038539a, 0x3786e0d203c048539e, 0xa301201c0186805009873f8, 0x2100e1c81a0320280487400, 0x5280d00e0141802c050098841e, 0x387a0d40e81a0320280488426, 0xe901201401836048088742b, 0x1201c018760e81c032062050098a436, 0x1d40387a0d00205441, 0x290ec1c03206206c0887452, 0x16e04c038010e41806453, 0x3dc1e81300e0c8140260280089458, 0xe2983e0760d80f01c0320600a013024044080e4fe, 0x1242185e03c0485504, 0x2f01201c028031cc1a01e036054090b50f, 0x84038720d81801a032048050951e, 0x1a43e07203c0105524, 0x73056024038f616c0d81a032030050b525, 0x7e0845b0ac0d81a81e0360680b0a526, 0x34028f60ec1b0320360580909528, 0x7d00e1c0350180200087530, 0x1cc368070d40085537, 0xa516c2b03b0740e01b0753d, 0x3486303c0484544, 0x1e82900e014350620640608553, 0xa90120143e0760c81887556, 0x1982f1381f03906e024038855a, 0xc4178070e4050555b, 0x7a0c41401a028020655c, 0xb700e2a01c02804c080755d, 0x5287700e014560780e01b01e032048060c56e, 0x7283d066094038051ec1d83a06c0d4060c579, 0x260445b0ac0ec1c83806c06c0c8a5a7, 0x2300e1f03b0740d80e01b030030040b5b3, 0x5681301a0140083204808085b5, 0x4c088070022b03b0720e01b01b032048080d5b8, 0xc201c3c07003004065bb, 0xf41881a02802055c8, 0x1702203c04801055d8, 0x1702303c04c01855de, 0x1702603c05803055ec, 0x1702703c05c03855ee, 0x1702903c06404855f2, 0x1782e03e07807855f9, 0x1f03203c048010560a, 0x1f03303c04c0185610, 0x1f03603c058030561f, 0x1f03703c05c0385621, 0x1f03903c0640485627, 0x1f83e03e078078562e, 0x2704205c088010563b, 0x2704305c08c0185641, 0x2704605c098030564f, 0x2704705c09c0385651, 0x2704905c0a40485657, 0x2784e05e0b8078565e, 0x3706205c088010566c, 0x3706305c08c0185671, 0x3706605c098030567d, 0x3706705c09c038567f, 0x3706905c0a40485685, 0x3786e05e0b8078568c, 0x2704207c0c80105693, 0x2704307c0cc0185697, 0xb6148220120080006698, 0x1ee04c038010e418066a2, 0x2704607c0d803056a4, 0x2704707c0dc03856a6]
private def patchWords4_1 : List Nat := [0x2704907c0e404856ab, 0x3dc780e61c40e01802604408096ad, 0x2784e07e0f807856b1, 0x3706209c10801056b8, 0x3706309c10c01856bd, 0x94098070e01b03503c05405096be, 0x3706609c11803056c9, 0x3706709c11c03856cb, 0x3706909c12404856d1, 0x3786e09e13807856d8, 0x1ec3886402401056f2, 0x5681301a014008720c8180872d, 0x54088ec0e81c0360340600b0973e, 0x7280d00e0141802c0500988743, 0x5b87f02601c028f21c8290370640600b0c744, 0xa41e03203c0105746, 0x660bc038050f81c83706a0c0048a757, 0x1e8740e41a8190140240288759, 0x34038050c80c01602804c090975b, 0x12047b83d01201c14026024008975f, 0x7b0e60840387c0780607791, 0x4850232183798, 0x560f81901e02804867a7, 0x2304201c0082403001077aa, 0xdc13817037be, 0xb41281e03406057ca, 0xe90120143e0760c818877d2, 0x59307a0d437d3, 0x1012040f037d4, 0x3fc06827dd, 0x1ff40006837de, 0x2bd57c00837fe, 0x2cf5a0008380f, 0x1300e00c382e, 0x4798f40683851, 0x47b8f80683852, 0xa9012014018760c818878a9, 0x635c6c01838aa, 0x190c1e02c04c03058b6, 0x643c8801838b7, 0x6f3de800838cc, 0x70de1c00838da, 0x7180d01200c730740d81a01e030058098c8e8, 0x1d40f87c0f01c858fc, 0x3d83f07c0ec1d03806c0c81889901, 0x941e032024018590d, 0xf01901200c010590e, 0x3d8250ec1d03603c06c0b08919, 0x720bc3b0700c40c0691e, 0x1382500e0504920, 0x1b22642e0540841006922, 0x787c0e41984928, 0x6608c1000e010000692d, 0x1642a85e03c038592f, 0x3c89c11c0d81a0220400388935, 0xf41c8140040005936, 0x690be1742984903c048793f, 0x3940680700a0e01802c04c0609955, 0x3706601c740e61502987957, 0x3c87c0780d81702c0480388959, 0x720f81901e0280486961, 0x1584e0901001f02e03c0388962, 0x3305a04c3b0640c4090796b, 0x1322784901e0280486979, 0xb214c2185e03c038697c, 0xec1b83c0240185980, 0x3644c83d0721705985, 0x36c6b8dc024018598a, 0x790c60b81602803c048798e, 0x16c2b85c0240185997, 0x5681301a014390640640908998, 0xa4720e20c81881e03203c048999b, 0xa41183c03c048599c, 0x2244189c03c04859a4, 0x6c8990721702a04e09810089c3, 0x7681301a0143906406409089d4, 0x3d00e0c80c01402400079dd, 0x718f60fc1f03b0740e01b089e0, 0x1e8740d81a81601401802889f7, 0xb61581f03b0740e01b07a29, 0x548090f81d83806406c0c08a2d, 0x1ca0dc038051d81d83806c0c40f014012010008ea53, 0xe90220243b07006c0c07a65, 0xa700e2883b0740c81887a66, 0xf701201c0082804c0807a67, 0xa700e00c3b0740c81887a68, 0x1d0380380640c00d018028048080aa69, 0x3b05609c038e80ec1d0380640c00d81802e050010fa6a, 0x738070061d83a0700c81888a6b, 0x2a4048030ec1c03206206c0c09a6c, 0x3201c028700d81a86a6e, 0x1181501201c008a80fc1f03b0740e0190310360500990a70, 0x2be8700d81a80900c0140008a71, 0xfc168070c81883003a0400609a72, 0xb706e04c038050100087a73, 0xa901200c3b0700c81887a74, 0x5680d006004310600440808a75, 0xe61c00c81802804c0807a77, 0x7a0d4190180240286a79, 0xed1e43981c03204c0807a7a, 0x6f0ce09c3f07606c0d07a7b, 0xd4128e60780c81401e0300489a7c, 0x1e8320400600a0120140008a7d, 0x57d02600c3a80, 0x16e0dc1a8070780a012020010000aa81, 0x1187c0ec1b01e03603c0488a82, 0x3883d0760e81c0350640c41809a83, 0x2a4038a60780e01903004c0909a84, 0x2e45b07c0ec1d0360240440809a87, 0x7d0f61ac3a0140100007a88, 0x7e0e41a87e0f81d03806c0780780c014020030ea89]
private def patchWords4 : List Nat := patchWords4_0 ++ patchWords4_1
private def patch4 : Patch := patchWords4.map (unpackEntry 12 11)
private def chunkGoal4 : Prop :=
  ∀ (v : Nat → Bool), tree4.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch4, CheckpointKernel.validCl v e.2

private def chunkCheck4 (trace : List Nat) : Bool :=
  checkChunk 12 4095 81 768 tree4
    (CheckpointKernel.BitStream.mk 0 0 trace) patch4

theorem chunkSound4 {trace} (h : chunkCheck4 trace = true) : chunkGoal4 :=
  fun _ => checkChunk_all h

private def tree5 : Clauses := applyPatch tree4 patch4
private def patchWords5_0 : List Nat := [0x3100e0503016, 0x7300e050310d, 0x198070e8050411e, 0x1d2044068070063983e0760e01b03506806c0c0150240440812122, 0x38051ec1d83203604c0908129, 0x1900e050312c, 0x4e8920e81c835014024028812d, 0x1d43986d0d201c1802e04c0609131, 0x4c068070021c83206006c0b09170, 0x3860028000417d, 0x1682100e060417f, 0x1ac3087203c0485194, 0xa700e0140187c0dc1901b034060088b195, 0x660b403814010008619c, 0x1cc34836060088519e, 0x44068051ec2d81b03005809091a1, 0xa90120141e03604808871ac, 0xa90220240183606008871b0, 0x348630f01d01f01e03005081c8, 0x308070f41b841d0, 0x1d43883c05c03851d6, 0x900e2d85107e0f81d83806c0c40e01802804c080f1dd, 0xf61cc1e0360600b06265, 0x1a40387a0f006052b2, 0xda18c3901e03004862b4, 0x1ee024038a814c1a062b6, 0xca0f4138230f01c0360680c00c016028040060e2b9, 0x1cc3783606008852ba, 0x1100e1c030020028048731e, 0x16e01c008a80d0180633d, 0x3f83305a0ac0386c0280488368, 0x48070061a03102804c08883f8, 0xb61580f01b0340600b073fe, 0x7f04e0440386c0d01801a022028048b400, 0xe1f0190140240006403, 0xb702601c0083204c080740e, 0x26044068070023d85b0700d81a01b032048080e41a, 0xbe16c0f81e0360680c0741c, 0xb61600f81b0300580887423, 0x1201c018a80d00d81a030048088a424, 0x1ec2d85103e0780d81a030058088a426, 0xed1c8380390640c41807441, 0x90600a8120220140087448, 0x738070060d81a030048088844c, 0x38780e40a013020030048844e, 0x1682100e0504450, 0xdc0980d00e004360320480809452, 0x1520a40880906c0c016022014010a455, 0x880d00e00c740760e01b0340360680c0150240440810456, 0x1ea3c47b03c06c0906457, 0x389e1340504461, 0x4c03d8c028000546b, 0x57d0275f834f8, 0x34008e60d81983002c04c08094fe, 0x1cc3486516c1f03a06c0cc0c017026048080d508, 0x3887e0e40f817014024038850f, 0x3f06a0a4048070022a03a0680c8188300360600b0150260240113517, 0x3082b00e1d036036058060851a, 0xf11d238c7b03c06c090751b, 0x34018f60ec1b031036058088951c, 0x3f8660c00a0130240440808520, 0x788b11ec3a05b0a80f41d0340380600a8c521, 0x38051ec3b0730b61581c03606806c090c525, 0xfc1080d0062d83b06c0d41881e036068088d526, 0x680700a00c5406c0d00d815024044080c527, 0x2601c170280280006532, 0x58db1c0b83535, 0x2a4048030f81c8320360600889537, 0x14e28c0680116c2c03c0760e01b035034064080e539, 0x3f8690ec0d81202203c048853b, 0x340380680b81401401c0208542, 0x1ee01c008e80d01806547, 0x548110120f81b0300580888554, 0x1d4388070dc0105559, 0x3986901201c7b0b60f81d03603005c0a013024040011055b, 0xfe1a439012014010655e, 0x3c87500e0104565, 0x1f81301a01c008720e01b03003c06c0c81702c054091056e, 0x880d0120047b0b614c1f83e0760e01b0330620680c01702804c0814579, 0x88090ec1c0340360600a085a4, 0x1c018f61d02d8540740d01903106007c0f01c0360600b01302202401155a5, 0x1101a024038010e81b03406006c0c016026044010f5ae, 0x7281101a0147b0360600b085b0, 0x3b87300e1a01702804006085b1, 0xe61c40382e04000065b4, 0x3f4788e80f41d0340380600a895bc, 0x274490800e41a80a01201400095bf, 0x3d87607c0ec1c03603a0680a095c0, 0xd201c3c07003004065c4, 0xa501a01c028a80d81a075fa, 0xb1a0fc1c82f0536486601, 0x390500800a00e0100007603, 0xf11d03801a02e050080761c, 0x1840386e0d40305620, 0x3f47883a0680a05626, 0x13e01c4d09803002066a7, 0xf701201c740780d018076be, 0xe71ec3c03f0760e018876f7, 0xfc390600780c80a01201400096f8, 0x788b1022034048011ec2d83e0760d80d01702804808106f9, 0xf61e00f81b03005808876fa, 0xfe1a4150220140086705, 0x1d4358690dc038570d, 0x1cc348651f83d8720e216c1d8360660c40e81c0340500991713, 0x34038051cc1b03202c04c090971c, 0x3603c0680b015014018028871f, 0x1ce3947403a0680a06724, 0x38031e01c03103004c0888726, 0xed14e034038030c4088772f, 0x2f0e81b0340660580a07735, 0x1300e0043b0720c00d8773b, 0x15f41680700a1d83603405009812020028020d753, 0x1840980d00e0043b06c0780c817024040040d755, 0x3a873022034048070060047b07c0ec1c03603a0680a0120220400114758, 0x29c0880d01201c018011ec2d83e0760e01b0310340600b814024044081575a, 0xed1dc3a03d06e0d0180775e, 0xf61e01f83b0700d81881c03204c080b766, 0xe61a40880900e3d85b06c0740e01a032050098100180240112767, 0x790e6024038030f81d83202804c010b7ad, 0x1cc378330521c057ae]
private def patchWords5_1 : List Nat := [0x1762845b03c06c0b067b0, 0x5a024038030ec1a03102804c080a7d6, 0xd01201c018f616c1d83102c050098b7ef, 0x6100e1b01e03605806077f2, 0x1ee0240386805009867f6, 0xf21d43b03c06c09067f7, 0x2d83f0760d81881f03605808897f9, 0x4c068070022d8560760d80d81a032048080d80c, 0x1482303c048482b, 0xfe1a43100a0080086861, 0x788e70ea01c028031ec1b832036068088c867, 0x1e83706a01c1201802401088bc, 0x6e0d4038760e018812018024010a8e3, 0x7b0ec0f81d83a0700d81a088e7, 0x748110120f81b03005808888fb, 0x7681101a024018011ec1d8380620740d0140240440810911, 0xa814c1e0360680cc1807959, 0xae1480f01702a04808079c0, 0x3e8720640a81001201400089e5, 0xee1c80f01702a04808079e9, 0x1ac348f60ec1c0360620780b81201e030040da05, 0xb117c2d83f07c0ec1d07a0a, 0x588b60fc1f03b0740e01b03102e048080ca0d, 0x1c028700d81a80c0120180009a14, 0x3c8750fc0384a22]
private def patchWords5 : List Nat := patchWords5_0 ++ patchWords5_1
private def patch5 : Patch := patchWords5.map (unpackEntry 12 11)
private def chunkGoal5 : Prop :=
  ∀ (v : Nat → Bool), tree5.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch5, CheckpointKernel.validCl v e.2

private def chunkCheck5 (trace : List Nat) : Bool :=
  checkChunk 12 4095 81 768 tree5
    (CheckpointKernel.BitStream.mk 0 0 trace) patch5

theorem chunkSound5 {trace} (h : chunkCheck5 trace = true) : chunkGoal5 :=
  fun _ => checkChunk_all h

private def tree6 : Clauses := applyPatch tree5 patch5
private def patchWords6_0 : List Nat := [0x1e0041e03a06c0b815024044078a008, 0x83c048054280085009, 0x178380640a01302203c0488011, 0xe21941d0340340506012, 0xdc178280440785013, 0x3d8770240004016, 0x770d603c3902e050080708b, 0x1b43081e034060508f, 0x760dc1402203c0386090, 0x1380f0020e81a02e0540788091, 0x7d05a0041901e0280487095, 0xdc098280440785097, 0x1c83303204c0485098, 0x13221c4189c03c0386099, 0xdc1380105c078509b, 0x5d0b615c3a03e0780d81a02c0440780d014010008f09c, 0x3180f0021a01702c050078809d, 0xc81302002400050a0, 0xd203c0087203c01060a1, 0x3d85d0b60c4008400780d81602603c050c0a2, 0x5f0ba09c0084004402070a5, 0x3504e0440780107408070ac, 0xbe1740f80108002060b1, 0xb215c0087e0f40f01b02403c050a0b2, 0x1983002604000050b7, 0x1cc3781101e0241b03005c07890b9, 0x1d43887c01c01050ba, 0x7781101e0f81b03005808880bd, 0x7a0e80780d01401000870fb, 0x2701e0041d02e05407870fc, 0x1222784e01e02403860fe, 0x4e83d0760e41581a0300288101, 0x730f81b01e03605c0b07103, 0x1e835002140210400440788105, 0x770e61843101a0140087107, 0x880f0ec1c0370360600b88108, 0x1b8290020e81501e0280488109, 0x1c833060024000510a, 0x1f43081a030028510d, 0x3f865018020410e, 0x9c1281e0340505112, 0x10e2704701e01c0106115, 0x2801024038411a, 0x6c08e3a03c060511c, 0xee03c008680740b81402003c010a11d, 0x3387c0dc0780d00e014010811e, 0xf8090400604121, 0xe81c00d01702804c0807122, 0x1620d40880f0740b815028048080a123, 0x3e0720cc0484124, 0xbd1620440783a05c0a07125, 0x1cc3883a05c0a05126, 0xf61d81f03b0740e01b07129, 0x43c07203c048512a, 0xe407805002078512b, 0xbe17400858080020612c, 0x3c048031ec3a03b0680c40e81702c050080d12e, 0x1042703e0780e81702c0540a09131, 0x1dc0f81e03a05c0b015028048080a132, 0x163c1f83905e0040a012018020914b, 0x21602901e024010616b, 0x9d1342280d018014008716c, 0x88090061a01b030050088816d, 0x3e066078098416f, 0x5180f01a0240182e0580a08170, 0xb701e0240082e0500807171, 0x21c4281e0340505172, 0x2d85709607c028ee1c41f83d06e06c0d01802a0480890173, 0xa0130200100005174, 0x1220fc158011382684701e024038a175, 0x41c03203c0485176, 0xee1d40e81702c0540907177, 0x7180f01a00c1e02e0580a08178, 0x720140081e0280486179, 0xb014026018020517a, 0xf701e0241d02e050080717b, 0x6f0c603c317c, 0xe9022024018760e0188717d, 0x1e032024010417e, 0x22024018f616c1d8380680c40a0a17f, 0xc879102180, 0xfc158200100005181, 0x1e02c04c0304182, 0x2cd59c0683183, 0x709e140683184, 0x1e0340660300205187, 0x2bf5800683188, 0x1ec2d81f03a06c0d01802c050088a189, 0xc6b8d8218a, 0x6f5dec068318b, 0x6e0d218c048418c, 0x348630c0024000518d, 0xfe1a415024014010618e, 0x340630c00200005190, 0x330640c60180205191, 0x320630c00100005192, 0x340660c60200305193, 0x6e0cc18c0304195, 0x1a03302804c0205196, 0x1a0330600100005197, 0x1fc358780300205198, 0xc0130200200005199, 0xe018026030040519a, 0xc016026020030519b, 0xfc17823030020519c, 0x1283c064048419d, 0x1e03204c048419f, 0x1c03303004c04051a0, 0x1e03303804c06051a1, 0xe01902603004851a2, 0xe01402603002051a5, 0x360690c603004851ab, 0x360640c603002051af, 0x360680c603004051b1, 0x6e0c613821841b2, 0xf61d80f01b0340600b071bb, 0x4e0860f819841bc, 0x3606309810c06051bf, 0x2604908603004851c0, 0x4e09210c04841c2]
private def patchWords6_1 : List Nat := [0x3486309210c04851c4, 0x3406309010c04051c8, 0x2604808603004051c9, 0x4e08c10c03041cb, 0x2404608602003051cc, 0x2304408601802051cf, 0x3206308810c02051d0, 0x2f85d00a0042002e04402081d1, 0x2604408603002051d2, 0x220430680cc02051d3, 0xc610c11831d6, 0x2484308002400051d8, 0x2204308001000051d9, 0x2404308002000051dd, 0x4e0860b811841de, 0x6e0c60b811841e1, 0x2e04607809841f2, 0x178380580a00c0140180208243, 0x2604305808c060525e, 0x540084203c020527a, 0x3606305808c060527b, 0x1602303804c0605293, 0x160290460300485294, 0x780103c0404296, 0x410720042701e0240407297, 0x3c028010800785299, 0x550820440280103c04872a0, 0x20a80f01202003862a3, 0x46c0d203c04852a4, 0x2e05208c04842ac, 0x2484305208c04852af, 0x3486305208c04852b2, 0x2404305008c04052b4, 0x3406305008c04052b6, 0x1602804603004052b7, 0x1402303004c04052b9, 0x2e04c08c03042bb, 0x2304304c08c03052c6, 0x1402604602003052c7, 0x1302302c04c03052c8, 0x1302404601802052d3, 0x2204304808c02052d4, 0x3206304808c02052d5, 0x1602404603002052d6, 0x1202302804c02052d7, 0x2184004608000052d8, 0x3186004608000052d9, 0x1482304002400052da, 0x1202304001000052f4, 0x1402304002000052f5, 0x1182002604000052f6, 0x1d8370780484302, 0xfc008380640485303, 0x2d8570b80484304, 0x2b84f0300484305, 0x15c278460300485306, 0x278430020484307, 0x430022380f0120200387308, 0x9e0040f012020038631d, 0xb61680f81b034058088731e, 0x21080f0120200386320, 0xdb1a60fc008380240207321, 0x6d8d71b80484322, 0x44c09203c0485323, 0x25c478980300485324, 0xbe1140c0140180206328, 0x17c218010a40485329, 0x17c21846018020532b, 0xcc18821002038532c, 0x17c2a845030020532d, 0x2a84f030040432f, 0x10c0085208c0485330, 0x208390021500f0140240208331, 0x154228460300405332, 0x85e0a80e00f0140240208333, 0x1242000a0120080006334, 0x3803e0600a81301e0200288335, 0xfa0043d06e0d00206336, 0x7f0ce1701f03c04c078733d, 0x43d03c05c0900f014010008933f, 0x10b40780a00e0100087342, 0x5e09c3b0740c40d8634f, 0x2c682f03e004190140240208350, 0x3c028010640785351, 0x1f02203c0280105c0207355, 0x1e8210020784356, 0x860042901e024010635c, 0x1ac3483e078078535d, 0x3583e0780a01001e010000835e, 0x640a812020024010635f, 0x770e01881802a0440807360, 0x790c608c0782c03c0207361, 0x2f8490f41d00f01a0280208362, 0x17c228580300205368, 0x10c0084005c0a01001e024010937a, 0x1f03901e024010537b, 0x1540085201c010537c, 0x1ba0f41d8390020206381, 0x8f05e0ac0081e0240407386, 0x17c218580300205387, 0x17c2e8430300205388, 0xea1f81f0380300386389, 0xf61742d847078098638a, 0x2f04603c338b, 0x4603c1c026030020638c, 0x5d0b209c008420540a01101e020020b3bb, 0x3f04e044028010a81082002203c050b3da, 0x16c2985006c0c01601a01c02093df, 0x5b0a01301b03005809873e5, 0xf616c2b8130f80f01b030058090a3e8, 0xf61742d80f0780d81802c03c010a3e9, 0x7b0b60c41387c0881081f03c06c0d016022034050f3ea, 0xa81103002043eb, 0x5f0b60c4158010b01282103e0780d816022028048f3ec, 0xcc1882701e0041701e02802093f0]
private def patchWords6 : List Nat := patchWords6_0 ++ patchWords6_1
private def patch6 : Patch := patchWords6.map (unpackEntry 12 11)
private def chunkGoal6 : Prop :=
  ∀ (v : Nat → Bool), tree6.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch6, CheckpointKernel.validCl v e.2

private def chunkCheck6 (trace : List Nat) : Bool :=
  checkChunk 12 4095 81 768 tree6
    (CheckpointKernel.BitStream.mk 0 0 trace) patch6

theorem chunkSound6 {trace} (h : chunkCheck6 trace = true) : chunkGoal6 :=
  fun _ => checkChunk_all h

private def tree7 : Clauses := applyPatch tree6 patch6
private def patchWords7_0 : List Nat := [0x8b0a20cc0d89e1240e817028024000b010, 0x660c4201e, 0x17c2e8010800205027, 0x1642f05007c0d81701e034038902b, 0x3103c0103038, 0x88980ac1402601e0340600900a010000c044, 0x7a0e40089203c0106049, 0xa80f002078404e, 0x7e0ac0089a130078608b, 0x7c088050020b85091, 0x5f0aa1140089a1300787095, 0x3180f0020b81602803c048809d, 0x13217c1c89c12c1702b04c050098a0a2, 0xba154178270020c00f01401c020a0a3, 0x174138010800b81401e02802090a5, 0x2e8530220043a0680780d81a0320480800f01401c02100a6, 0x16c2983907c0d00f01a02804890ac, 0x5b0a01081b03004408070b1, 0xfe1e43587a05c0a01001a028020a0b3, 0x3f04e3702f05c08c07870b8, 0x17c2b84100216850d8, 0x43d07803c0205105, 0x3504e03c0083a05c078710f, 0x690ba16c2a8530020f81e0340640901101e028008f110, 0x1362440900a0080006115, 0x1dc078010740b81402003c010911d, 0x18e0fc1d82f04e04c6129, 0x750021e83401e01c020712c, 0x6e05c08c1100f01a028010812e, 0xc50720c413825030040712f, 0x1e82b0022684c05c08c0788142, 0x498510662402604a0680500800e018028c17a, 0x2641e83905e1702301e01c010917f, 0x570a60e81702803004871a7, 0x1634138130021782e04607805091a9, 0x3486301802400051ab, 0x2c683f07a0ec138130bc1702c046028008c1ae, 0x4c640c002800051c3, 0x8920a81082001e02401081c8, 0x5d0b203c0087203c01071d1, 0x1ba04c6401802800061e0, 0x850720c41281e03004071f3, 0x14c288010940385211, 0x9907a0e41285c0880107226, 0x6f8c71a414825044024000822b, 0x5f08a0d016028030040722c, 0x2f84508c0d016028030040823e, 0x1f84808c100190280400780d014014010c248, 0xd50720d4188270300407249, 0x26c4985e0b8158280460841009250, 0x3a86f0d00d81a0220300208261, 0x1ec3387c0780d81201e0340509284, 0x104290460300485294, 0x11b01782c04a08c078729e, 0x2e8550020f81e0360680c8140240440780a00e01000902a6, 0xd506a0c41385c0a01302504808c1080c012010000f2a7, 0x2a0440f01802400062b3, 0x1be0fc158ce09c13025044014010a2b5, 0xdd07e0cc1380f0123402f0560a01182103a060078f2bd, 0xe4178271301602704603003892c8, 0x700c80f01802402862e4, 0xbe114260460800f01402603c060a2ef, 0x2f8411a41480c0140240008306, 0x7e0f41385e0b81181d01e01c000a32a, 0x2f843018020432b, 0x1542985101c010532c, 0x13e044048920240006334, 0xbe11c088090a40486336, 0x1f8251b81782e04403c010834d, 0x17c228390620440785c0780789355, 0x24c1f82d04e2602b0500981180f01a030020d35a, 0x2704901e024010535b, 0x1302400f018020028636b, 0x981240780c012014000736c, 0x1903000a00e010000637e, 0x42f01e024040537f, 0x3406605e0ac1500800c0140009393, 0x1e034048030021d81d03805c0b01402003c048e39c, 0x2d307eb5033a8, 0x2641e8390b81582604408401093b9, 0x1b83480f01802801063bb, 0x4507203c4c05c0981202303c0640780d010014000f3d5, 0xb61040780d01200c1e03a05c0b014022040078e3d9, 0x1f8271a01782804603c04083da, 0x577af002033db, 0x13603c4901e00800063df, 0x5309a1042f01e03406073ec, 0x1cc1e0360600b01101a01c02093ed, 0x21e81c03004c0780a00e010008a3ee, 0x1a63446709a11c22063f0, 0x5f0ae1242201201401073f3, 0x440283a0680a053f4, 0x1ba3241b82701e15828042014000a3f5, 0x1542784b07e09c6f05e03c06093f8, 0xfc1380900a1782e0460740c00f01001c000d3fa, 0x18e13c1f82701e17828042060078a3fc, 0x1e0242f0560a01081d0380600b81602a048088e400, 0x1f82701e220430560a010820030010000c401, 0x9e0fc1380f10c178280420800c0a403, 0x5d0820043405, 0x789210c0004406, 0x3f04e084078860bc1702b0500840c0b407, 0x2f84b0100004408, 0x27c4389203c0680a012014010940a, 0x330ac1502604206c0d0740b, 0x510941081d02a048088740c, 0xd31a03282804c094108740e, 0x24c480560a0130250460841009410, 0x37c658d20240005411, 0x3641c8370b81582a04c0881089412, 0x14c2883a05c0a05414, 0x17c258520240005415, 0x27c45892024000541a, 0x1903c020341d, 0x2642789610411021018024040941e, 0x6370be1040d80d0a4048741f, 0x232104f09203c0486420, 0x1be32c440800100006421, 0xb6144208dc1ac3106422, 0x9b0b614c0781e0080007424]
private def patchWords7_1 : List Nat := [0x7a0c40881e0300206426, 0xc4088d20bc170230180240009428, 0x4e8991160f41d0280340608429, 0x19022078342a, 0x4e8990b213425850020000842c, 0x2f85108a0e81a028030020842e, 0x901181582804c094118742f, 0x4e899096140210400200008431, 0x37c6388a1082085432, 0x1242100900a0080006436, 0x1b635c490800240006437, 0x3f04e0440789203c0007438, 0x17c2388a1082085439, 0x1902a078343a, 0x37c258d018c14026018020000943b, 0xdf13a2642c8531a0248450820ac1400c012020000f43c, 0xb215c2983a05c0a0643d, 0xb8138260440780b80f018024040a43e, 0x6f8d319a22842082010000843f, 0x37c658d00200005440, 0x17c258500200005441, 0xc701a3786809e128248400560a013025012020000f442, 0x1062604801e0300406443, 0x12a240460100180286444, 0x6805e0b81402303c03c0408445, 0x2f847194310610500200008446, 0xbe134450841041286447, 0x1be34c6488a1082086449, 0x27c490860780b814012020000944c, 0xd21382384205e0ac1480c012014000b44e, 0xbc148230180240006450, 0x1c8351bc3680f01a0300508451, 0x21782901e0280486452, 0x57db080480800e0180007453, 0x1bc3480f0180280486456, 0x24c480820ac140250420100009457, 0x230400740b8140120200008458, 0x10e17c2c8391182284105c0ac1382604a0780b8e459, 0x9112c2302e0560a8130745a, 0x19a0cc168de1082084001e030048a45b, 0x19631c660560a8130645c, 0xde1a424840018024000745e, 0x25c458900200005461, 0x264498901081702b04e0881082001e030040d462, 0x24c4b0901081582804c0881089464, 0x158212040784465, 0x690520941100c0140240008466, 0x7e0ac128921141782b0500840780900e014010e46a, 0x638d20300500900a008000846b, 0x4808c0ac1402604a020000846e, 0x5f08204404852030048746f, 0x6904a0881080c0140240008471, 0x1ae34c6709a11c2206473, 0x1942484708a0ac1402101201c028a47c, 0x4885f08a0e41880f0b81581e02e03c028c48a, 0x4d0bc1500f01a0280487497, 0x2202469018024000649e, 0x11c2185e0b40e81702803c04894b0, 0xc960b48103c03c06064b2, 0x410722402e0540a4130250440840780c012020028f4b7, 0x6c0d00941102101802000084e9, 0x10a2604801e03004064ec, 0x5d09a0042f01e02804874f2, 0x1322044605c0ac13064f5, 0x2e0460880f00f01a02801084f6, 0x1262402b05009812821010010000a4f7, 0x1d0380640a00f01a03004884f9, 0x6905c0a41282001201400084fb, 0x230400740e01401a03000084fc, 0x991202282804c09410874fe, 0x2e8550021684502, 0x210021702b04c0740787503, 0x18dc0d80dc740605505, 0xd90a21702b04c0941102103a05c0b01501a030028f506, 0x942604808c0a00f01a0300509508, 0x5c09c1282204005c090750b, 0x901041582804a084100750c, 0x69052094110200180240008510, 0x1b234c668440841006511, 0x821782901e0300486512, 0x5f08e2604801e0300407513, 0x1381101e004240460800e81a02e040078c515, 0xb61601782b0500981087516, 0x720d4188270a80780c014020028a517, 0x17c2283906203c2e03c03c0509518, 0x5f086004260400740b81401e024010b519, 0xe41a83102a03c2e0540981202303c03c040d51a, 0x27445854090100551b, 0x2c40880f0120f01d02e050090951c, 0x9907e0e41680f1a82502a04c03c068b51e, 0x13214c1f83906a03c6a05c0a81301e02e03c068e51f, 0x9506a0c4138980300407520, 0x1262444c01a0300206521, 0x3f04e03c4c09203c0007522]
private def patchWords7 : List Nat := patchWords7_0 ++ patchWords7_1
private def patch7 : Patch := patchWords7.map (unpackEntry 12 11)
private def chunkGoal7 : Prop :=
  ∀ (v : Nat → Bool), tree7.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch7, CheckpointKernel.validCl v e.2

private def chunkCheck7 (trace : List Nat) : Bool :=
  checkChunk 12 4095 81 768 tree7
    (CheckpointKernel.BitStream.mk 0 0 trace) patch7

theorem chunkSound7 {trace} (h : chunkCheck7 trace = true) : chunkGoal7 :=
  fun _ => checkChunk_all h

private def tree8 : Clauses := applyPatch tree7 patch7
private def patchWords8_0 : List Nat := [0x7e0cc1480f0020f01d02e03c048a008, 0xc4100b, 0x2e04c0780d81702c0300488011, 0x2701e0042e03e0780b80f014024010b01e, 0x2f85d0020204027, 0x1d8330021682a0420800780c014024010c033, 0x3c05c07c0f01c02603c0608038, 0x5309a1142f01e0340607039, 0x1f43c8011a40780c0140240109045, 0x1e0240083c03c050604a, 0x98010bc1701e03205c0900f01401c008c04f, 0x2d8450661302304007c0d81301e034060c050, 0x6983b0660940085a0881082001e024010c08e, 0x2644388303c0385099, 0xf81701f03c04c078609c, 0xd30a60cc6b05c0ac1402604a0900a8b09d, 0x6901e0041b02203c01070a5, 0x1c82f0120046904e0901000f018028010c0a6, 0x5f06e044078090b81582803e0780e81401e028010f0a7, 0xbe1401501001400060b2, 0x17c2283b05e0240085c0780d00f018028010d0b6, 0x1783e0780e80f01a03005080b9, 0x1141f8270bc1702a05005c0780d014020038d0d3, 0xfc1384a08810850d4, 0x13a0bc2d04e0901001901e0300480800e014000e0de, 0x270260142f05c0780c81701e01c000b0e9, 0x3f04e03c0083a05c07870fc, 0x1222244f01e02403860fe, 0x2f8450800f01402603c0608108, 0xe4178c80b01382401801c0209110, 0x37c648091a40105121, 0x17c288130b80f0190240280389127, 0x2f8410021702d03c06c0b0812c, 0x228270261782e0500780b80f01401c000c12f, 0x6c8c10b81582a04c0881088139, 0x354678d80300405162, 0x5f08a0d41980f0021701e02e03c048b184, 0xf01a024018010740e01702c050078b18b, 0x6f83f05a09c260480300480800c010000c193, 0x3903c0640780a0120140008194, 0x7e0e41782d0520046904e0981200f018028048e1a1, 0x6e8de0bc1602a01e03005081a9, 0xbe16c078090b80f81e03a03c050a1d1, 0x5309e0fc0283c0740c81701201c028b1eb, 0x9c2f03c05c0780700c01000091ec, 0x5d0bc1600f01a03004071ed, 0x370500980d01801000071f0, 0x1742283f04e1782801e0340480800e010000d1f3, 0x174088050bc1200f00e01000091ff, 0x15026016c601e01c000720c, 0xfa17c2e8550920780d014010000a20f, 0x1f82904e1780f00c0100008212, 0x3f04e2604901e0300487213, 0x1ba0fc148130bc1602a01e028000a214, 0x1e0340500780a00c0100008223, 0x1f8271101702b0540981080f01a0300480800e0100010224, 0x3782f0580a81380f0180280389238, 0xba09c0985e0780b80f01401c000a245, 0x5d00a1782203c0640b80f01201c020b249, 0x5d07e1782a0340440780a00e010008b24a, 0x1742083a0700a8524b, 0x4d07e09c0880f00a1782e0560a01001e03203c020f250, 0x5f0b60fc1b80f0121701e03a03c000b25d, 0xbe11c280100140086279, 0xba0042f05a03c0506283, 0x2d84507e0e41982f0520042e04c0900f00f0180280490284, 0x148230180240005294, 0x390660bc148090021682704c0901000f018028010f2a6, 0x8c8413c1582804c03c0680c014024038c2a7, 0x7e1402604608009862a9, 0x1a8271101502404602802082b1, 0x1f82f022024008680b80f01d01e030050c2b5, 0x3182804808c0600901001000092b6, 0x278470880d81202203004882dc, 0x6603c048010bc1582804c0800e817028040078e2ef, 0x5b08a0fc1c83305e0a40085e0b80f00f018028048f2fb, 0xaf01e00c2b04206c0887303, 0x4985307e09c4c05c0ac140260460780b80f01a0300210355, 0x2f8510261701e0360680c812022030038c357, 0xa61442000e0100006363, 0x1362444205c0a41106364, 0x3f05209c0885c0ac1402601e0340500900e010000f370, 0x2f85b07e09c0485c0200008380, 0x16c29836058098539c, 0x7d0ba16c2a84902605073a8, 0x1f8270220142f05c0740b80f01201c020c3b4, 0x4983901e1782303c0640780d014010000c3bc, 0x1de0440780306c08863ce, 0x5d0a21042f02e0540780c01201c028b3d1, 0x17c1d02a0480880800c01000093d5, 0x37c1f82904e1702b05409811021018010000d3d8, 0xba1642a03404408063da, 0x16c2885c02401053e6, 0xbe16c2681200800063e9, 0xba0fc1782700a1781a0320400780901001c020e3ea, 0x34c6889a11c22053f0, 0x1ba0dc148130ac14021018028000a3f8, 0x210b4150270480841001901e0300480800e014000f410, 0x2684107e09c078050bc0e00f010010000c421, 0x3e85d0b212c3d01a0300288426, 0x8e0fc138440840d86428, 0x3f86d0480881001e034060842c, 0x4383b05e09c0081e01c020842e, 0x17c2d83f06e0242e0180200009433, 0xbe174228180100006437, 0x2f04e04c0285e0b80f01a03203c038b43c, 0x17c2d83f01e0242e03c0740d817028008000d43d, 0x5b08e0e42a042080088743f, 0x4985307203c2e0560a01302303c0640780d0140100010446, 0xbe1241e03203c0486461, 0x4c8390422202a04e0901008478, 0x6c83906a08464054090100847b, 0x9307e2602e0560a01301e0380540780d018024020f48a, 0x6383b05e09c2d04e034038848b, 0x570a61042f01e0340607492, 0x4983901e1782e03c0640780d014010000c494, 0x24c1c80f0bc1402403c0640780d014010000d4a0, 0x2644085c0ac13054f5, 0x9e1300780d01802404074f7, 0x17c0285c0981201e03203c0600901001c028d4f9]
private def patchWords8_1 : List Nat := [0x990a60e42e0560981101e024030040b518, 0x3f04e03c4c05e0b41382401e020000b51a, 0x24c1f83906a09c0785e0b81582804c0780780d014010001151d, 0xfc1380f1300780d010010000951e, 0x2e84d07e09c078050bc1202003203c020c520, 0xba140230180200006523, 0x1322544605c09c1306524, 0xae140230180200006525, 0x5f0ae1042d01a0300287526, 0x13217c2983904e0142e04c08c1101e02403c060090100140012527, 0x154228480300205528, 0x991b02504708c0b81502704c0800780d018020000f52a, 0x17c280400780c80f012020000952b, 0x2642e84107e0e41380f00a1682a04e0981202301e020029152d, 0x911120fc1380f03c000752e, 0xd41901682a04c0901007530, 0x7e0a4108880bc1202001e010000a532, 0xd91aa3046404e0981207534, 0x354608c80b4138260480300409536, 0xc80b41502704c09011820018020000b538, 0x24c2983f1301582804c0900b80f01a030020d539, 0x1301682704803c06009010014000a53a, 0xba12023018010000653b, 0x5f0ba1041c80f00a1181e03203c040b53c, 0x2e85907a0e4453e, 0xba1042f01e034060653f, 0x8e1142f01e0340506540, 0x4a0881081e03203c0487543, 0x13e21c2f84705609c6545, 0x1e260430100100006546, 0x2f84705609c078980b41600f010010000c547, 0x1320fc1c82d0bc1602601e030030a549, 0x1f8211101782e05a0901000f01a010000c54a, 0x7e0844f05e0b81682001e034000a54b, 0x2e8490bc1101e03203c048854c, 0x3b05a2202d05409c13024046034020b54d, 0x991342202d05409c120754e, 0xdd13224c1c8da1902682b0540a01081a02203c0680c012014001354f, 0x6c0c6134238440560a01080c012020000c550, 0x3f04e03c4c05e0b41380f010010000b551, 0x2d0560a81081e0340440488552, 0x2644988c0b81582a04e0981209553, 0x13224c1c85c0ac1502704c0900f0a555, 0x990820fc1c82701e2782f05c0a00f01201e020000f556, 0x13624c1f8271281782b054020030a557, 0x4c89307e0e41385e0b41582a04e0901081e0120200310558, 0x13624c1d8270200306559, 0x438510722784a05e0b81682b04e078090c55a, 0x9b07609c07810018000755b, 0x2641f83900a1782e05a0b01301e01e030030d55d, 0x991261441f83904e03c0285e0b81581e02403c040f55f, 0x4c8510820e4078050bc1701e03203c040c560, 0x4c8891020fc1c85e0b815024040068078c561, 0x10e09c4f05e0b41281501e034028a562, 0x2642c8410722702e0440680889563, 0x1321442684507e09c2f05c0800780c012020000e564, 0x2644d08e0bc1682a04e0941209565, 0x820fc1380f00a2602f05c0a00f00f010010000e566, 0x4107e0e41380f00a1782e0500780900f010010000f567, 0x1f82701e0144c05e0a01000f010010000c568, 0x789c1302102e05609c1108569, 0x4c83f07209c0785e0b41602a04e0981282401e018001056d, 0x1321742884107e0e41380f00a1781201e020000e56e, 0x990a209c0789c0bc1682a04e0941202102a0480880f010018001356f, 0x3f04e03c4e09203c0007570, 0xc60b0118200180180007571, 0x990a21341f83904e03c0285e0b41602a0480800f01201e0200013573, 0x5f0ba1401e03203c06009010014000b574, 0xbe1642a84107e09c2503c030020a575, 0xa20142d04c0940c81501201c028a576, 0x648c303c0484578, 0x13216c2983f04e2202e0560a81402704c0941202301e034060090100100016579, 0x36c688de03c048557a, 0x2d85307e0b41380f0b81582a05009c1302504808c0780d010010001457b, 0x4c89e0ac1502104003c038857c, 0x2641f8271342204005e0b80780d014010000d57e, 0x26c4c8930b81582a04e0981209580, 0xdb1bc2784801e0240407581, 0x6d89911a0fc168271201702404603c060090100100010585, 0x24c2983f04e03c2f05c0ac1302403c0700780d0140100011587, 0x9907e09c078880bc1702704c0901102001e010000f588, 0x2083f04e044078050bc0f01c01e010000c589, 0x5d0261200c01401c000758a, 0x880f00a1782e04c0901001e038064078c58d, 0xfc138901001782801e020000958f, 0x4c89307e0b42f05c0b41582a04e098120c590, 0x270b81582704c0780b07591, 0x4c83f05a09c0785e0b81682b05409c130240420780010592, 0x4483f04e03c2f0500901000f010010000c596, 0x1320fc1389e1201782e05a0a8138260480800780c0120200012597, 0x3f04e03c2f05c0b41502704c0901000f010010000f59b, 0x4c88905e09c4f0900bc1702704c0941102001e020001059d, 0x1f82702203c0285e0b81582804c0840f01c01e01000105a1, 0x5f09e0e4178360680880c012020020b5a2, 0x14c1f82701e0144c05e0b41000f010010000d5a3, 0xdf07e09c1084608000075a4, 0xdf1920fc1384808006009010010000b5a5, 0xfc1380f1302400f01001000095a6, 0xdf0a20fc1385a0a81302404006406009010010000f5a7, 0xba1542f01e03004065a8, 0x985c0880f01b03204803885ab, 0x5f0b01400c01001400075ac, 0x5f05e09c0985c0981201e0340640900f01401c000f5b3, 0x2f04e2702e04e08c03875b4, 0xb61442e03c06409065b8, 0x5d0a81080d01400400075bb, 0x6e8130a01282101802800085bc, 0x760e41782704204c4401801c000a5c3, 0x3b0720bc138210262402c0500941182101e01c000f5c4, 0x1102180c00c01000065c7, 0x1785a0b01081d01a03000885c8, 0x1e82111c1702704001c00085dd, 0x104200230440841000f01a028000a5de]
private def patchWords8 : List Nat := patchWords8_0 ++ patchWords8_1
private def patch8 : Patch := patchWords8.map (unpackEntry 12 11)
private def chunkGoal8 : Prop :=
  ∀ (v : Nat → Bool), tree8.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch8, CheckpointKernel.validCl v e.2

private def chunkCheck8 (trace : List Nat) : Bool :=
  checkChunk 12 4095 81 768 tree8
    (CheckpointKernel.BitStream.mk 0 0 trace) patch8

theorem chunkSound8 {trace} (h : chunkCheck8 trace = true) : chunkGoal8 :=
  fun _ => checkChunk_all h

private def tree9 : Clauses := applyPatch tree8 patch8
private def patchWords9_0 : List Nat := [0x1e03a03c0504008, 0x3f04e03c440860ac14021040010000b00b, 0x2f83c03c050401d, 0x2e03c03c050401e, 0x1f03c03c050401f, 0x83c03c0504022, 0x5f0b81581e0360580907029, 0x1e01e0280484036, 0x1383c03c0504038, 0x5f08a1680d0180280207045, 0x483c03c050404a, 0x7b0b615c2683c06c0b0704f, 0xbe16c2984f07e0e40085c0980f01d01e024038e050, 0x5f0b613c26814024000709a, 0x6e0cc118110121582101e030000a09d, 0x2f84f07e09c2e04a02400080a1, 0xba1041f82701e0142f04e0500900f010010000e0a3, 0x1a60cc1180f0123582d0560a01080f01a008000e0a7, 0x690be1742483e07807870af, 0x5d0980d01601402003070b0, 0xb61402103604408060b1, 0xf0d41901702a04808870b3, 0x2f85b0a613c1f8330021402003c0740780d01201c01100b6, 0x18e0ec178270020780d01401c020a0b9, 0xbe11c2700e01401060bd, 0x24c400540a01382404408410090cf, 0x2f85707e09c2201801000080d0, 0x7e0ec1085e0b81682001e034000a0d3, 0xbe1741f83c0740b80f00e010000a0de, 0x298490bc1401b02203c04880e9, 0x1a624c1982909002060fd, 0x2b85405a09c1202003c06c0b09102, 0x2f85d05409011018010000810f, 0x16c2b8180240005111, 0x1742881a0280205116, 0x6989306608c6d09a0b41088118, 0xfc0880f0120e81101e004000911b, 0x2e8490bc1401502203c0488123, 0x6083f0760e41081e0340608127, 0xb61141f85e0a01001301e034050a128, 0x4083f0760e41081e0340608129, 0x570b81180c0120100007132, 0x4483f0660a40f0180280488136, 0x3346281e034060514e, 0x1101200c34036050088716d, 0x5b0ae12c0f8051dc3883f07a0dc0d81a02a048088f173, 0x1f82b0100004181, 0x370660980d0180100007184, 0x36c698961202305185, 0x15e0440780306c0886186, 0x3d85b03e0740d81a02c0500889189, 0x3f07209c078050bc1702b0500840f00f010010000f18e, 0x130200200004199, 0x1c026030040419a, 0x16026020030419b, 0x3986906c088419e, 0x3806604c04041a0, 0xa101a0041e0360680b071a1, 0x1f82b01000041a7, 0x17c2b84f0761701e02c04404891ac, 0x4985f07e0dc198010ac15028042080078c1ad, 0x1520440480306c08861b0, 0xba12c2001401000061b5, 0x1ec3b01e0360680b061bb, 0x17c1d82f04e1682701a01c02891c6, 0x6984b07e0cc138c60bc1702804c0780780800c01000101d0, 0x5f0a61001d02e05008810018024000b1d1, 0x13c2683f04e03c0285e0b80e00f010010000d1da, 0x3686405c09c1100d018028020923d, 0x360f01301e010000625c, 0xd31260cc16829098120725d, 0x1ec3983c06c0b05265, 0x17c2e85b0760cc1b0220240009271, 0x5b0a60cc148110121782801e030000b28b, 0xd30be16c1f8370661402001e0340600a012008000f28c, 0x660b4148110121302401e030000a28d, 0x4985f0660bc4d0500800d81601e0340600900e014011028f, 0x2785e0a40780c0140240008290, 0xbe158280360580886291, 0x4983f0660844d0560a8140220420800d80f01a030039029b, 0x5b0a60cc178090a01001e01e030000b29e, 0xa21142f01e03405062a6, 0x2f84707e0a442aa, 0x2804604c04042b9, 0x3986f06c08842ba, 0x1ba0fc1982701e0246805e0ac14023042074078e2bd, 0x881001000400052c2, 0x4083f0720844d01e03406082c4, 0x3f04e03c4901e02800072c7, 0xa81101001400852cd, 0xb01501001802852e1, 0xe01501802002852e3, 0xf81c01e03004052e9, 0x440489203c0005334, 0x7007c0a81301e0200287335, 0x34c4985309e0cc2e05a0980f00f01a030048d346, 0x3480f0120d81101e0280108347, 0x13e21c4204a0881086355, 0xee1c03102a0440806360, 0x1e248250440840780d018028000a361, 0x5f0ba1042d01a030028739f, 0x1402104004408053a2, 0x1402304004c08053a7, 0x1402504205408853ae, 0x1582804206c08853b0, 0x1402604605809853ba, 0x1402604a0580a853c3, 0x1602804a0700a853c5, 0x1582804c06c0b053c8, 0x1782b05007c0d853cc, 0x1782c05007c0e053cd, 0x1c03106004408053d2, 0x1c03506205408853de, 0x1d83806206c08853e0, 0xb61402603605809863e5, 0x3983c06c0b01101a01c02083ed, 0x1180f09c1302402c03c04883fb, 0x31c2783f04e03c2f05008407893fc, 0x16c2b01e0360680b063fe, 0x3c0485e0ac1402103a0700b81602a048088d400]
private def patchWords9_1 : List Nat := [0xa606c0880f0122882103a05c0a0a401, 0x13c1f82701e2182f0500841009403, 0x7e09c1080f10c1782e0560a0108a407, 0x44078090060d81402203c0509416, 0xba16c198290220242f01e030000a419, 0x5f07e14020010014000741b, 0x17c2d81f03c06c0d0641c, 0x16c2c01f0360580886423, 0x5309e1401b0220300487427, 0x17c0485c0a4010542d, 0x2d8580ac06c0b05430, 0x5e0b40780d0180280387433, 0x2f85c0b007c0e05435, 0x4b07e09c6805e0a01300f018020000b43b, 0x2e0440780d817024030048843d, 0x120a8120220140086448, 0x3d8780e206c088544a, 0x14c2785c0980f01b01e030048944d, 0x2f84907e0a4444f, 0x2a4148110120d8160220140109455, 0xa613c1b0220300486460, 0x698930660a46d09a0b41208463, 0x360440481e0300386464, 0x5f0a613c1f8330021502003a03c0680c01201c010f466, 0x3f87b0f007c0d85469, 0x4d83b06606c0781e020000847b, 0x6983b0660bc2d04e034038848c, 0x3141f83904a0780d0180240409496, 0xc41841582504408410074a7, 0x5b07e0cc118110121782804005c0b01401e030000f4a9, 0xd31260dc1982d0ac13074ab, 0x698930a60cc0880f01200c6d09a0bc1681b02c03c05104ad, 0x1742d8390bc0880f01802000094ae, 0x14c2185e0b40e81702803c04894b0, 0x5d0721782802a0440780c010014000b4b2, 0x13223c4d05a0a810864ba, 0x5f0723406105008810820018020000b4be, 0x34c498530660bc2b0500980d894c3, 0xbe11c2d03a05408864c5, 0x1f82b02000044c6, 0x2f85c0a40a81202202400084d6, 0x5f0a610c2d03a05c0a074d7, 0xda1901682c05409c12074dc, 0x5d0921780f01001400074dd, 0x5d0bc1680f01a03005074ea, 0xbe0242901800800064eb, 0xbe0ec1981101e0241b01e028000a511, 0x1c03502a0200285514, 0x1c0300200200005519, 0x1f83803e03c040551c, 0xe101a0041e0360680b0751f, 0x48920a41280f018028000852b, 0x3a77500f8352c, 0x732e68252f, 0x2dd5bc0f83533, 0x1cc3586906c0885534, 0x548090061f03906406c0888537, 0x9b0760cc0781e008000753c, 0x2d83b0661780c012008000853d, 0xa8110200200085548, 0x2e83f002118210400740b80f01a01c028c550, 0xa90220241f0360580887554, 0x7320fc255c, 0x2641f8390360142f05c0b41602603c03c060d55d, 0x5a60fc256a, 0x2d35a80f8356b, 0xd826040040457f, 0x2f4548a0044080558b, 0x2f85805e0a00f8559a, 0x1782803e03c04055aa, 0x2d8580560a00d855ad, 0x1402002002000055af, 0x1402502a02002855b2, 0x2a85307e1702d0560880f01d036054088c5b5, 0x1402102202000855b6, 0x2c0560500980b055b7, 0x1402602c02003055ba, 0xf30260341e0360680b075bd, 0x7e1402304208008065be, 0x1c43603c06c0d01702c05009895bf, 0x1ec3881b03404808865c1, 0x721582804208008865c5, 0xe4178760e018855ca, 0x3a86f07009845cd, 0x732e6825d0, 0xf61d83603c06c0b065d4, 0x1d20240183604808865d9, 0x1fa3f87b03e06c0d065da, 0xe90220241f03605808875db, 0xd81101e0242f0560a01302103a05c0a0c5dc, 0x6283f0720942f05803c06085e6, 0x6e044078090bc1582804c0841001d02e050088e5e8, 0x1a624c29837066044078090bc1582804c0800e81702804407925ea, 0x5b08203c048030b81301e03a05c0b014022040078f5f0, 0x1f8271a40780c01402400085f1, 0x3b0720846d0d80800780d018014000b5fa, 0x11c2002f05a09c12022040020000a5fb, 0x6983b0660bc4d08e0b413885ff, 0x90780e00f0180200007600, 0x5309e0ec1984c0300487601, 0x1320fc1c8250bc1602201e030010a602, 0x34c4c85f0ba0fc1c82904e03c0285a0a81382604808c0f01901e0200015604, 0x5f0ba1540c010014000760b, 0x1d84e08810017020020000860c]
private def patchWords9 : List Nat := patchWords9_0 ++ patchWords9_1
private def patch9 : Patch := patchWords9.map (unpackEntry 12 11)
private def chunkGoal9 : Prop :=
  ∀ (v : Nat → Bool), tree9.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch9, CheckpointKernel.validCl v e.2

private def chunkCheck9 (trace : List Nat) : Bool :=
  checkChunk 12 4095 81 768 tree9
    (CheckpointKernel.BitStream.mk 0 0 trace) patch9

theorem chunkSound9 {trace} (h : chunkCheck9 trace = true) : chunkGoal9 :=
  fun _ => checkChunk_all h

private def tree10 : Clauses := applyPatch tree9 patch9
private def patchWords10_0 : List Nat := [0x103c0483002, 0x780782008, 0x78078200b, 0xb61042103e03c0486010, 0x16c2983707c0780d0180280489011, 0xbe16c2084203c0486012, 0x3906e0f80f01a028048701b, 0x1c85e0ac1402703e03c038801d, 0x33046044048560a01302101e030000b01e, 0x15de3ed7a030020501f, 0x9e0f41c8560841006021, 0x1360f41d83304e0486022, 0x1f82b1342600f01a0300288029, 0x3909c1302504405c0a8702b, 0x6383f06e09c6a05e0ac150802e, 0x3904e054078030ac1382604a0881081a02e044000f033, 0xd31260dc198230ac1087036, 0x9a1300780d0180140207038, 0x3f09c1202204005c0807039, 0x4983d0760cc2d01a024010803a, 0x5609c2b0540981081f01e028048a03b, 0x18a0e41289803c0680c012020028a041, 0x1b43604c01e03406009010014000a044, 0x3386208e1102002e04e0941109049, 0x7e1402604a0840a8604a, 0x1542783804c060504c, 0x6c0881e030038504e, 0x17c2d83f0660042e0380240209050, 0x2f84f0120d81a0220300008085, 0xac138d20a41280c0120140009089, 0x6c83d0720bc1285c09c110808b, 0x344488271301482502c03c06009010018028d08d, 0x931120cc168560a0130708e, 0xfc2f05c0a01302504203c000908f, 0x118520940a8090100180288092, 0x1960fc1585e0b80786095, 0xd31261682b0500980687099, 0x5b07e09c0880f0121782e0560981081501e034048f09b, 0x698930b612c1e83906e2682e0560a0130210260340600a012008001409c, 0x31c1382504615825044084100909e, 0xd11b03280d018024028709f, 0x2d85102401040a2, 0xac140260380540980d018024028a0a4, 0x1f82301e1382604803c04880ae, 0x990b21041e8390b811070af, 0x5e044078090740d01401e034050a0b3, 0x1322302e0560a81382604a090118a0b4, 0x17c2389803c0680c01202002090b6, 0xcc1789809c1202001e03406009010014000d0bc, 0x9b1260f41d85c0ac13070bf, 0x13624c4e05c0ac13060ca, 0x2641c82f04a1702704408410090d8, 0x5c0ac1301301802000070de, 0x5781501e0f81b03405808880fb, 0x871342082d0540941087103, 0x6382b04e3382d04e0941108105, 0x2644d05e0b41502704a090108910d, 0x4c88d0660a44705a09c1200900a008000c10e, 0x1262444705a09c1206129, 0xde03c1b034044000612f, 0x9911c2282704c0941107131, 0xcf0660bc138180240007140, 0x4c88e0bc1702d04e09812022040020000c144, 0x3f05209c0789e1101702d0560a81382604803c0680c010010001314f, 0x15f40a813016b400f01001c0009183, 0x11e0cc1782701e0006187, 0x720bc1385c09c1180c01001c020a192, 0x17c2383f04e0d851a3, 0x2644488303c04851a9, 0x648d21382480f01201400081af, 0x330b41382604805c0a071bb, 0xef02a03c0183606808871c7, 0x330521682a04e0981202304003c06009010014000f1cd, 0x1320e41782709c0600901001c000a1d7, 0x330b41502704c0901182003403c06009010014000f1f0]
private def patchWords10 : List Nat := patchWords10_0
private def patch10 : Patch := patchWords10.map (unpackEntry 12 11)
private def chunkGoal10 : Prop :=
  ∀ (v : Nat → Bool), tree10.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch10, CheckpointKernel.validCl v e.2

private def chunkCheck10 (trace : List Nat) : Bool :=
  checkChunk 12 4095 81 768 tree10
    (CheckpointKernel.BitStream.mk 0 0 trace) patch10

theorem chunkSound10 {trace} (h : chunkCheck10 trace = true) : chunkGoal10 :=
  fun _ => checkChunk_all h

private def tree11 : Clauses := applyPatch tree10 patch10
private def patchWords11_0 : List Nat := [0x0]
private def patchWords11 : List Nat := patchWords11_0
private def patch11 : Patch := patchWords11.map (unpackEntry 12 11)
private def chunkGoal11 : Prop :=
  ∀ (v : Nat → Bool), tree11.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch11, CheckpointKernel.validCl v e.2

private def chunkCheck11 (trace : List Nat) : Bool :=
  checkChunk 12 4095 81 602 tree11
    (CheckpointKernel.BitStream.mk 0 0 trace) patch11

theorem chunkSound11 {trace} (h : chunkCheck11 trace = true) : chunkGoal11 :=
  fun _ => checkChunk_all h

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checkpointFalse (v : Nat → Bool)
    (checked0 : chunkGoal0) (checked1 : chunkGoal1) (checked2 : chunkGoal2) (checked3 : chunkGoal3) (checked4 : chunkGoal4) (checked5 : chunkGoal5) (checked6 : chunkGoal6) (checked7 : chunkGoal7) (checked8 : chunkGoal8) (checked9 : chunkGoal9) (checked10 : chunkGoal10) (checked11 : chunkGoal11) (hv : ∀ c ∈ makeRecipeCore 179651744 0 ps143 [(11, true)] 2271 c143_12input, CheckpointKernel.validCl v c) : False := by
  have h0 := tree0Valid hv
  have hp0 := checked0 v h0
  have h1 : tree1.All (CheckpointKernel.validCl v) := applyPatch_all patch0 tree0 h0 hp0
  have hp1 := checked1 v h1
  have h2 : tree2.All (CheckpointKernel.validCl v) := applyPatch_all patch1 tree1 h1 hp1
  have hp2 := checked2 v h2
  have h3 : tree3.All (CheckpointKernel.validCl v) := applyPatch_all patch2 tree2 h2 hp2
  have hp3 := checked3 v h3
  have h4 : tree4.All (CheckpointKernel.validCl v) := applyPatch_all patch3 tree3 h3 hp3
  have hp4 := checked4 v h4
  have h5 : tree5.All (CheckpointKernel.validCl v) := applyPatch_all patch4 tree4 h4 hp4
  have hp5 := checked5 v h5
  have h6 : tree6.All (CheckpointKernel.validCl v) := applyPatch_all patch5 tree5 h5 hp5
  have hp6 := checked6 v h6
  have h7 : tree7.All (CheckpointKernel.validCl v) := applyPatch_all patch6 tree6 h6 hp6
  have hp7 := checked7 v h7
  have h8 : tree8.All (CheckpointKernel.validCl v) := applyPatch_all patch7 tree7 h7 hp7
  have hp8 := checked8 v h8
  have h9 : tree9.All (CheckpointKernel.validCl v) := applyPatch_all patch8 tree8 h8 hp8
  have hp9 := checked9 v h9
  have h10 : tree10.All (CheckpointKernel.validCl v) := applyPatch_all patch9 tree9 h9 hp9
  have hp10 := checked10 v h10
  have h11 : tree11.All (CheckpointKernel.validCl v) := applyPatch_all patch10 tree10 h10 hp10
  exact empty_clause (checked11 v h11 (0,0,0) (by decide +kernel))

end CheckpointCase_c143_12

private theorem c143_12 (h0 : CheckpointCase_c143_12.chunkGoal0) (h1 : CheckpointCase_c143_12.chunkGoal1) (h2 : CheckpointCase_c143_12.chunkGoal2) (h3 : CheckpointCase_c143_12.chunkGoal3) (h4 : CheckpointCase_c143_12.chunkGoal4) (h5 : CheckpointCase_c143_12.chunkGoal5) (h6 : CheckpointCase_c143_12.chunkGoal6) (h7 : CheckpointCase_c143_12.chunkGoal7) (h8 : CheckpointCase_c143_12.chunkGoal8) (h9 : CheckpointCase_c143_12.chunkGoal9) (h10 : CheckpointCase_c143_12.chunkGoal10) (h11 : CheckpointCase_c143_12.chunkGoal11) : ReplayGoal 179651744 0 [(11, true)] :=
  recipe_sound (pairPermsOK (ps := ps143) permsOK143) (by decide)
    (fun v => CheckpointCase_c143_12.checkpointFalse v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)
namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := CheckpointCase_c143_12.chunkGoal0 ∧ CheckpointCase_c143_12.chunkGoal1 ∧ CheckpointCase_c143_12.chunkGoal2 ∧ True
def H2 : Prop := CheckpointCase_c143_12.chunkGoal3 ∧ CheckpointCase_c143_12.chunkGoal4 ∧ CheckpointCase_c143_12.chunkGoal5 ∧ True
def H3 : Prop := CheckpointCase_c143_12.chunkGoal6 ∧ CheckpointCase_c143_12.chunkGoal7 ∧ CheckpointCase_c143_12.chunkGoal8 ∧ True
def H4 : Prop := CheckpointCase_c143_12.chunkGoal9 ∧ CheckpointCase_c143_12.chunkGoal10 ∧ CheckpointCase_c143_12.chunkGoal11 ∧ True

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  exact ⟨c143_12 h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2.1 h2.2.2.1 h3.1 h3.2.1 h3.2.2.1 h4.1 h4.2.1 h4.2.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
