import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1

open private ReplayGoal checkReplay replay_sound pairPermsOK refutation_sound makeCNF permOK FixedA column coverFixed cubeLeaf cubeSplit replayStream replayStream_sound compressedTrace rawTrace makeRecipeCore recipeReplayStream recipeReplayStream_sound recipe_sound from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1


local instance (a : Nat) : DecidableRel (FixedA a).Adj := by
  intro i j
  change Decidable (i ≠ j ∧ a.testBit (column (max i.val j.val) + min i.val j.val) = true)
  infer_instance

private def ps178 : List (Array (Fin 8)) := [#[0, 1, 2, 3, 4, 5, 6, 7], #[0, 1, 2, 3, 4, 6, 5, 7]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem permsOK178 : ps178.all (permOK (FixedA 239380228)) = true := by decide +kernel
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

private def c178_n12_n28_n44input : List Nat := [0x5800100700021110004026000814200100940020c04004088800810300104410020142004018400820480100890020806004008c008440401008480220030040206008020c01003040210108040061008011201060020208804040140808204101001820204084040050808, 0x5080200610042012008102401004480210030040806008008c010440402100480401090084006010040c02004180400608084021010404202001840420048080089010300102044020400a0408402081020410200182042008408081081000a1020e0000215000040a80008, 0x40c04004180800608104021020404204001840820048100089020300104044020800a0410402082020410400182082008410081082000a1040e0000415000080a8001005800200700041810008222001004c0020284004012800818080101110021006004040c0081104010, 0x20410800182102008420081084000a1080e0000815000100a8002005800400700081810010222002004c0040284008012801018080201110041006008040c010110402005080400610082012010102402004480410030080806010008c020440404100480801090104006020, 0x8300804410100142020018404080480804090100112020400c0402018080023010120102022020400a0408100481002090200212040800c0800818100083020240104008820800304102010820202104000c208100241002048200089040300108044021000a04204020840, 0x1110101006020040c04004180800308100409020200604024020800a04101001820022084000610808021100e000101a000202a000402a000802a001002a002002c00400380080c08010111002002600401420080114010012802018080402810080222010200c0200818040, 0x80218002043000028600140820005084010090800882080028410080482004090400112080050210008242000848400103080010610000c22002042401c0004034000802a001002a002002a004002c00800380100c0802001300400a1008008a01000940200c040401408080, 0x5088000611002012200102440004488010031000806200008c400480480088090002812004012400082480008490020032000206400020c8009005000220a0000c140080428008085000030a00400940008128000225000c006001100c00028180100830008106000060c00, 0x18210040842000908420011080102210008442000488408009080201210008242000848438004006800800a801000a802000a804000a808000b010000e0200302040044408000981000508200045040004a08006021000a0420008884008030800206100020c2001104400, 0x8206000840c00048184000830200106020020c00804180040830004106000420c04401040180208044041020408201081040018208400441004088200091040081208004241004028200105040010a08500021022004201400840180108044021000604200420840024108, 0x28006003000c20100182020030204006008800c00300184010030102006008400c00280184008030201006020200c00440180018030800806040100c01020180104030010806000900c00060184002030400406008080c00810180012030000c06100040c10008180081030, 0x10882000910400062084002410400482008090400812080012410000c8210005041000a08008141000828200085040004a084000c10200182020030400806080040c10004182000430418000182800030300006088000c0500018110003011000600a000c00c00180240030, 0x2011400102281800208280041030008208801040500208110041011008200a010400c02080240410028082003010420102082020410204082008810400302084010410102082008410400282084008410201082020210400442080018410800882040110401022080104410, 0x500014060002811000500a000a022001400a002800c005002400a00280140030028201005010200a00440140018028200805008100a00420140014028200405010080a08008140401028010205000840a00018141000828100105040010a04002140020428002085040008a0, 0x8020180104030010806000500c08010180402030040406004080c00110181001030080206002040c00108180003030200106020020c00804180080830008106000060c08002180800430020086000810c00082181000230080046008008c00201180010230001046030000a0, 0x80428008085000030a04001140080228002045000108a04000940200128020025000804a000409406000180a000300c0006024000c02800180880030050006011000c00a00180220030014006001800c0088018009003000a006000c00c08040180408030011006000600c0, 0xc048100409002081200808240011048100109020011200202240800248000849004005200100a40480028050005011000a00a001400a0028022005001400a00180140018028040805001100a04010140102028008405004040a00408140800828040105001020a00084140, 0x80409008081200810240022048000c09010041200408240041048080109010011200802240020448002089000211200006240400248008049000019202000a40040148080019009000900500120050024011004800a009000c01200440240018048100809010101201020240, 0x880a01008140081028000605001020a00104140002828004085000110a00401140010228040025000804a000809400200a8000095008001a0040034004006800100d000081a000043400c0024024004802800900880120028024008804800500900060120022024000c0480, 0x150320806064001c0c98006004800c00280180028030008806000500c01008180081030008106000820c00014180040430004086008008c010009802000b004000e001001c000403800c0028024005002800a00880140050028011005000a00a0022014001402800180500, 0xa080033210006461000c84a00194220032824006484800c813001942100320c2006502400c81280191808032811006442200ca0140192104032410806442100c88220190094032480406448080c83010192022032044406400a80c88030190c01032120206500440c8404819, 0x409005230100a50220148844029402805242080a48210148842029009405248040a44808148301029202205204440a440281480150292006052200c0a43004148480829401105208220a4202414800a829040305200160a4001c14cc000198c00033840006624000ce040019, 0x12020920c041248088248805049002a092400c124401824860084941010921202125004424820884940090921012124100c248005849980005318000a7080014e080029890005381000a6820014c840029184005212800a5088014a090029212005204c00a50840148308029, 0x92000930c00127040024d08004989000938100126820024c84004918400922480124250024a1100494120092424012409802480b004942100920c20125024024812804918080928110124422024a014049210409241081244210248822049014409201281240150249201049, 0xa1001131200227020044d040089908011284402250480449090089026011202c0225084044a04808918081128110224422044a0140892104112410822442104480a208912021124044224300444848088940111120822225002444840488998000934800126300024e100049, 0x2084812210902441120480a240900948124805024480a04830140920228120445024402a0480154092006812200d024300604a080c0909018128023024104604a004c090809812020b024100e048005c0900078133000226900044c600089c2001132400226180044e080089, 0x4030a20016144001c28cc00409a4008131801027080204c90040986008138201026840204c480409c08081341010264202048c2040912408121281025088204a090409212081204c1024058204a108409061081281210240942048c044094088812211102500a2049082409, 0x6100a281201440940288c0405140880a2211014500a028908205120840a2210814441102880a205100940a200a8144900828890105106020a240441440888288805051002a0a2400c144401828860085141010a21202145004428820885140090a21012144041428800a851, 0x2022122044424440284880150912006122200c245004448820889140091221012244005448800589100071234800146300028e10005192000a30c00147040028d080051c0800a341001464200288c2005112400a21280145088028a09005121200a204c0144058028a108051, 0x2104222410844441108880a21112402222240444418088890111110222222005444440188884809114011222002a446480048d0400919080122308024449004884a0091422012204c024405804881280911808122211024500a0488822091014412201282440150489201091, 0x1050c2002a184100c30800586100070c324008470201088c20211026042202c0844184108a04821110884224208844051108d2001118c002238400446480088c300111c10022312004464200888c201110940222424044409808880b0111061022204a04446020888844111, 0x1600c28420184184030a04806102500c23010185022030884406140280c24208184821030884206110440c20288184025030802a06124020c22404184180830901106102220c2201418400a830900306110060c21802185040430848086140110c208221850024308404861, 0x240224224044841808909011121002a242180248504049084809214011242082248500249084049210105242002a484100c90800592100072434800187080030c90006186000c38200186840030e04006190800c2308018449003084a006142200c282401848480308130061, 0x250442420888442111080a22210c0144212028850045108208a210809442002a884002d10cc00121a4002431800486480090e080121a1002431200487020090c840121184024224804842500909090121016024204a0484602090884412121042420288484025090802a121, 0x548424805084480a10830142120228420445084402a1080154212006842200d084300610a080c2109018428023084104610a004c210809842020b0840056108201c21000b842000f086600110c900221c100443420088624011089202210940442424088409811080b0221, 0x4038820017104001e20d200421c2008432401086180210e080421a10084321010846102108920421094084284410850482109090421026084202c10850842108308421409084204a1084602210a04442110888428051084841210904242110848422089084051210804a421, 0x212088204c1104058220a10844106108828121104094220a04444110888828051104841220904244110848822089104051220804a44100548824805104480a20830144120228820445104402a2080154412006882200d105040620a008c4104118828013104041620800ac41, 0x840b2008816400502c900105910020b2080416400882c800505940010b2100216410042c808085900110b2000a1664801808901301920030224806044808c083011810901302002a606900220e10044192008830c01106840220d04044190808822481105088220a090441, 0x24000b2180016608002ca10005912000b20c0016504002c908005909000b3010016502002c904005910800b2108016409002ca01005920200b2044016404802c803005940100b2082016408402c804805900500b2801016420202c804405900280b2400816440102c8082059, 0x8080132810026482004c88400990840132048026500804c9010099012013200c026500404c82080990210132012026401404ca0040990808132011026400a04c90020990104132010826480084c88010990402132800226420044c8008899c0000b3400016620002c8c00059, 0x500d280101a4202034804406900280d240081a4401034804206900440d240041a4400834820106900220d200141a5000434840086900110d2000a1a4000c34e000099a000133100026460004c92000990c00133040026508004c89000990600132820026484004c8480099, 0x80185200230a40016148001c29c0000d340001a62000348c0006924000d218001a6080034a10006912000d20c001a5040034908006909000d301001a5020034904006910800d210801a4090034a01006920200d204401a4048034803006940100d208201a40840348048069, 0x808085281010a48202148840429084085204810a50082149010429022085200c10a50042148208429021085201210a4014214a004429080885201110a400a2149002429100485202090a40212148022429001485240050a4400a148201429002285200150a4001a14a000c29, 0x888920051124801224880244901048920109124011224800a44920028922005124100a248011449000a89280031241006248080c4900118920013124000e24e000429a00085310010a460021492004290c0085304010a50802148900429060085282010a48402148480429, 0x2232200226440014c8e000449a0008932001126100224920044982008928401124480224830044941008924201126020224a040449208089221011244102248120449014089280411248082248110449006089280211241042248108449009089200a11250022248804449, 0x20028c22005184100a30810146100228c20015184001a30a000c6104018c202031840046308004c6100058c20007186040188884031102406220404c44300148882029100605220820a444009488002a91402032200c06441040c88048191100832210106440220c88014191, 0x286421002c84900230860046142008c22401184180230a08046121008c24101184410230812046101408c28041184808230811046101208c200c1185004230820846102108c20121184014230880446100888c20051184801230880246101048c20109184011230800a461, 0x20003800000700000066983c02d307085a60e08b4c1c09698380a10007220200e440081c88000b9180008d280011a4800234880046908008d208011a4080234808046900808d200811a4008234800846900088d200091a4000a348000c6988006430400c86040190c040321, 0x210048081809008301200060240208048001009008101200020240200048000009001100e022001c0040038087807010e00e011a01c0430038085807010a00e011201c0220038043807010600e020a01c0014038042007008300e010401c0008038080807008100e000201c, 0x42c06808500d008901a0110034021c06808300d010501a000a034021006804180d000301a0104034000806808080d000101a0100034000006800300b0085016000a02c021005808180b0003016010402c000805804080b0080016000002c001c0480430090085012000a024, 0x208088080811008102200020440200088000011000901e011003c041c07808300f000601e010a03c021007808180f008301e010403c000807808080f008101e000203c020007800000f001201a0122034004406808800d009001a0020034043c06808700d008d01a0218034, 0x4040980408130001026010004c000009800b01100950220128044044c088049011009102200220440440088008011010f022021c0440234088086011010b022021404400280880448110088022010e04404180880030110105022010a044001408804201100830220006044, 0x38130106026010a04c00140980420130103026010604c000c0980810130082026000404c]


namespace CheckpointCase_c178_n12_n28_n44
private def coreWords_0 : List Nat := [0xf0160043, 0x190160043, 0xf01a0043, 0x1b01a0043, 0x1301e0043, 0x1b0260043, 0x1b0320043, 0x1101200c3, 0xf01a00c3, 0x1d01a00c3, 0x1101e00c3, 0x1300e0143, 0x1500e0143, 0x1f00e0143, 0x150160143, 0x1d02a0143, 0x1101201c3, 0x1b01201c3, 0x1501a01c3, 0x1b01a01c3, 0x1302201c3, 0x1502201c3, 0x1b02601c3, 0x190160243, 0x190220243, 0x1b0320243, 0x1501e02c3, 0x1902a02c3, 0x1501e0343, 0x1d02a0343, 0x1302203c3, 0x1502203c3, 0x1902a0443, 0x1d0320543, 0x1d0360643, 0x2f0560843, 0x390560843, 0x3f0560843, 0x2f05a0843, 0x3b05a0843, 0x3f05a0843, 0x3305e0843, 0x3b0660843, 0x3b0720843, 0x3105208c3, 0x3f05208c3, 0x2f05a08c3, 0x3d05a08c3, 0x3f05a08c3, 0x3105e08c3, 0x3304e0943, 0x3504e0943, 0x3f04e0943, 0x350560943, 0x3f0560943, 0x3d06a0943, 0x3105209c3, 0x3b05209c3, 0x3f05209c3, 0x3505a09c3, 0x3b05a09c3, 0x3f05a09c3, 0x3306209c3, 0x3506209c3, 0x3b06609c3, 0x390560a43, 0x3f0560a43, 0x390620a43, 0x3b0720a43, 0x3505e0ac3, 0x3906a0ac3, 0x3505e0b43, 0x3d06a0b43, 0x3d0760b43, 0x330620bc3, 0x350620bc3, 0x3906a0c43, 0x3d0720d43, 0x3d0760e43, 0x4f0961043, 0x590961043, 0x5f0961043, 0x4f09a1043, 0x5b09a1043, 0x5f09a1043, 0x5309e1043, 0x5b0a61043, 0x5b0b21043, 0x5109210c3, 0x5f09210c3, 0x4f09a10c3, 0x5d09a10c3, 0x5f09a10c3, 0x5109e10c3, 0x5308e1143, 0x5508e1143, 0x5f08e1143, 0x550961143, 0x5f0961143, 0x5d0aa1143, 0x5109211c3, 0x5b09211c3, 0x5f09211c3, 0x5509a11c3, 0x5b09a11c3, 0x5f09a11c3, 0x530a211c3, 0x550a211c3, 0x5b0a611c3, 0x590961243, 0x5f0961243, 0x590a21243, 0x5b0b21243, 0x5509e12c3, 0x590aa12c3, 0x5509e1343, 0x5d0aa1343, 0x5d0b61343, 0x530a213c3, 0x550a213c3]
private def coreWords_1 : List Nat := [0x590aa1443, 0x5d0b21543, 0x5d0b61643, 0x6f0d61843, 0x790d61843, 0x7f0d61843, 0x6f0da1843, 0x7b0da1843, 0x7f0da1843, 0x730de1843, 0x7b0e61843, 0x7b0f21843, 0x710d218c3, 0x770d218c3, 0x7f0d218c3, 0x6f0da18c3, 0x7d0da18c3, 0x7f0da18c3, 0x710de18c3, 0x770de18c3, 0x7d0ee18c3, 0x730ce1943, 0x750ce1943, 0x7f0ce1943, 0x750d61943, 0x770d61943, 0x7f0d61943, 0x770e61943, 0x7d0ea1943, 0x7d0ee1943, 0x710d219c3, 0x7b0d219c3, 0x7f0d219c3, 0x750da19c3, 0x7b0da19c3, 0x7f0da19c3, 0x730e219c3, 0x750e219c3, 0x7b0e619c3, 0x770d61a43, 0x790d61a43, 0x7f0d61a43, 0x790e21a43, 0x7b0ee1a43, 0x7b0f21a43, 0x750de1ac3, 0x770de1ac3, 0x790ea1ac3, 0x750de1b43, 0x7d0ea1b43, 0x7d0f61b43, 0x730e21bc3, 0x750e21bc3, 0x770e61bc3, 0x790ea1c43, 0x7b0ee1cc3, 0x7d0f21d43, 0x7d0f61dc3, 0x7d0f61e43, 0x9f1162043, 0x8f11a20c3, 0x9711e20c3, 0x9f10e2143, 0x971262143, 0x9d12e2143, 0x9f11221c3, 0x9b11a21c3, 0x9312221c3, 0x971162243, 0x991162243, 0x9f1162243, 0x991222243, 0x9b12e2243, 0x9b1322243, 0x9511e22c3, 0x9711e22c3, 0x9912a22c3, 0x9511e2343, 0x9d1362343, 0x9312223c3, 0x9512223c3, 0x9712623c3, 0x9912a2443, 0x9b12e24c3, 0x9d13625c3, 0x9d1362643, 0xb91562843, 0xaf15a28c3, 0xb314e2943, 0xb514e2943, 0xb51562943, 0xb71562943, 0xb71662943, 0xb515a29c3, 0xbb15a29c3, 0xbf15a29c3, 0xb516229c3, 0xbb16629c3, 0xdf19a31c3, 0xd51a231c3, 0xdb1ae3243, 0xef1d63843, 0xf91d63843, 0xff1d63843, 0xef1da3843, 0xfb1da3843, 0xff1da3843, 0xf31de3843, 0xfb1e63843, 0xfb1f23843, 0xf11d238c3, 0xf71d238c3, 0xff1d238c3, 0xef1da38c3, 0xfd1da38c3, 0xff1da38c3, 0xf11de38c3, 0xf71de38c3, 0xfd1ee38c3, 0xf31ce3943]
private def coreWords_2 : List Nat := [0xf51ce3943, 0xff1ce3943, 0xf51d63943, 0xf71d63943, 0xff1d63943, 0xf71e63943, 0xfd1ea3943, 0xfd1ee3943, 0xf11d239c3, 0xfb1d239c3, 0xff1d239c3, 0xf51da39c3, 0xfb1da39c3, 0xff1da39c3, 0xf31e239c3, 0xf51e239c3, 0xfb1e639c3, 0xf71d63a43, 0xf91d63a43, 0xff1d63a43, 0xf91e23a43, 0xfb1ee3a43, 0xfb1f23a43, 0xf51de3ac3, 0xf71de3ac3, 0xf91ea3ac3, 0xf51de3b43, 0xfd1ea3b43, 0xfd1f63b43, 0xf31e23bc3, 0xf51e23bc3, 0xf71e63bc3, 0xf91ea3c43, 0xfb1ee3cc3, 0xfd1f23d43, 0xfd1f63dc3, 0xfd1f63e43, 0x558a10160044, 0x568a101a0044, 0x598a10260044, 0x5c8a10320044, 0x548a301200c4, 0x568a301a00c4, 0x588a302200c4, 0x5e8a303a00c4, 0x558a50160144, 0x598a50260144, 0x548a701201c4, 0x568a701a01c4, 0x588a702201c4, 0x558a90160244, 0x5a8ad02a0344, 0x598b10260444, 0x5a8b102a0444, 0x5c8b10320444, 0x5e8b903a0644, 0x658c10160044, 0x668c101a0044, 0x698c10260044, 0x668c301a00c4, 0x688c302200c4, 0x658c50160144, 0x698c50260144, 0x6e8c503a0144, 0x658c90160244, 0x6a8cb02a02c4, 0x6c8cb03202c4, 0x6a8cd02a0344, 0x698d10260444, 0x6c8d10320444, 0x258410560844, 0x2684105a0844, 0x2784105e0844, 0x298410660844, 0x2c8410720844, 0x2d8410760844, 0x2f84107e0844, 0x2484305208c4, 0x2684305a08c4, 0x2784305e08c4, 0x2884306208c4, 0x2e84307a08c4, 0x2f84307e08c4, 0x2384504e0944, 0x258450560944, 0x298450660944, 0x2a84506a0944, 0x2e84507a0944, 0x2f84507e0944, 0x2484705209c4, 0x2684705a09c4, 0x2884706209c4, 0x2984706609c4, 0x2a84706a09c4, 0x2d84707609c4, 0x2f84707e09c4, 0x258490560a44, 0x288490620a44, 0x2c8490720a44, 0x2d8490760a44, 0x2f84907e0a44, 0x2784b05e0ac4, 0x2a84b06a0ac4, 0x2c84b0720ac4, 0x2f84b07e0ac4, 0x2784d05e0b44, 0x2a84d06a0b44, 0x2d84d0760b44, 0x2e84d07a0b44, 0x2f84d07e0b44, 0x2884f0620bc4, 0x2984f0660bc4, 0x2a84f06a0bc4, 0x298510660c44, 0x2a85106a0c44, 0x2c8510720c44, 0x2d8530760cc4, 0x2c8550720d44, 0x2e85507a0d44, 0x2d8590760e44]
private def coreWords_3 : List Nat := [0x2e85907a0e44, 0x2e85b07a0ec4, 0x758e10560844, 0x768e105a0844, 0x778e105e0844, 0x798e10660844, 0x7c8e10720844, 0x7d8e10760844, 0x7f8e107e0844, 0x748e305208c4, 0x768e305a08c4, 0x778e305e08c4, 0x788e306208c4, 0x7e8e307a08c4, 0x7f8e307e08c4, 0x738e504e0944, 0x758e50560944, 0x798e50660944, 0x7a8e506a0944, 0x7e8e507a0944, 0x7f8e507e0944, 0x748e705209c4, 0x768e705a09c4, 0x788e706209c4, 0x798e706609c4, 0x7a8e706a09c4, 0x7d8e707609c4, 0x7f8e707e09c4, 0x758e90560a44, 0x788e90620a44, 0x7c8e90720a44, 0x7d8e90760a44, 0x7f8e907e0a44, 0x778eb05e0ac4, 0x7a8eb06a0ac4, 0x7c8eb0720ac4, 0x7f8eb07e0ac4, 0x778ed05e0b44, 0x7a8ed06a0b44, 0x7d8ed0760b44, 0x7e8ed07a0b44, 0x7f8ed07e0b44, 0x788ef0620bc4, 0x798ef0660bc4, 0x7a8ef06a0bc4, 0x798f10660c44, 0x7a8f106a0c44, 0x7c8f10720c44, 0x7d8f30760cc4, 0x7c8f50720d44, 0x7e8f507a0d44, 0x7d8f90760e44, 0x7e8f907a0e44, 0x7e8fb07a0ec4, 0x4788109e1044, 0x498810a61044, 0x4f8810be1044, 0x4788309e10c4, 0x488830a210c4, 0x4e8830ba10c4, 0x4f8830be10c4, 0x4e8850ba1144, 0x4f8850be1144, 0x4488709211c4, 0x488870a211c4, 0x4a8870aa11c4, 0x4d8870b611c4, 0x4f8870be11c4, 0x4d8890b61244, 0x4f8890be1244, 0x4788b09e12c4, 0x4a88b0aa12c4, 0x4c88b0b212c4, 0x4f88b0be12c4, 0x4788d09e1344, 0x4a88d0aa1344, 0x4d88d0b61344, 0x4f88d0be1344, 0x4888f0a213c4, 0x4988f0a613c4, 0x4a88f0aa13c4, 0x498910a61444, 0x4a8910aa1444, 0x4d8930b614c4, 0x4c8950b21544, 0x4e8950ba1544, 0x4d8990b61644, 0x4e8990ba1644, 0x4e89b0ba16c4, 0x468810da1844, 0x478810de1844, 0x498810e61844, 0x4c8810f21844, 0x4d8810f61844, 0x4f8810fe1844, 0x478830de18c4, 0x488830e218c4, 0x4b8830ee18c4, 0x4e8830fa18c4, 0x4f8830fe18c4, 0x438850ce1944, 0x498850e61944, 0x4a8850ea1944, 0x4b8850ee1944, 0x4e8850fa1944, 0x4f8850fe1944, 0x448870d219c4, 0x488870e219c4, 0x4a8870ea19c4, 0x4d8870f619c4, 0x4f8870fe19c4, 0x488890e21a44, 0x4b8890ee1a44, 0x4c8890f21a44, 0x4d8890f61a44, 0x4f8890fe1a44, 0x4788b0de1ac4, 0x4a88b0ea1ac4, 0x4b88b0ee1ac4, 0x4f88b0fe1ac4]
private def coreWords_4 : List Nat := [0x4788d0de1b44, 0x4a88d0ea1b44, 0x4d88d0f61b44, 0x4f88d0fe1b44, 0x4888f0e21bc4, 0x4988f0e61bc4, 0x4a88f0ea1bc4, 0x4b88f0ee1bc4, 0x498910e61c44, 0x4a8910ea1c44, 0x4c8910f21c44, 0x4b8930ee1cc4, 0x4d8930f61cc4, 0x4c8950f21d44, 0x4e8950fa1d44, 0x4d8970f61dc4, 0x4e8970fa1dc4, 0x4d8990f61e44, 0x4e8990fa1e44, 0x4e89b0fa1ec4, 0x578a10de1844, 0x598a10e61844, 0x5c8a10f21844, 0x5d8a10f61844, 0x5f8a10fe1844, 0x568a30da18c4, 0x588a30e218c4, 0x5b8a30ee18c4, 0x5f8a30fe18c4, 0x538a50ce1944, 0x5a8a50ea1944, 0x5b8a50ee1944, 0x588a70e219c4, 0x5a8a70ea19c4, 0x5d8a70f619c4, 0x5f8a70fe19c4, 0x5b8a90ee1a44, 0x5c8a90f21a44, 0x5a8ab0ea1ac4, 0x5c8ab0f21ac4, 0x5f8ab0fe1ac4, 0x5a8ad0ea1b44, 0x5d8ad0f61b44, 0x588af0e21bc4, 0x598b10e61c44, 0x5a8b10ea1c44, 0x5c8b10f21c44, 0x5b8b30ee1cc4, 0x5c8b50f21d44, 0x5e8b50fa1d44, 0x5d8b70f61dc4, 0x5e8b70fa1dc4, 0x698c10e61844, 0x6c8c10f21844, 0x668c30da18c4, 0x6f8c30fe18c4, 0x6a8c50ea1944, 0x6f8c50fe1944, 0x6f8c70fe19c4, 0x688c90e21a44, 0x6c8c90f21a44, 0x6b8cb0ee1ac4, 0x6f8cb0fe1ac4, 0x678cd0de1b44, 0x6d8cd0f61b44, 0x6e8cd0fa1b44, 0x6f8cd0fe1b44, 0x688cf0e21bc4, 0x6b8cf0ee1bc4, 0x698d10e61c44, 0x6a8d10ea1c44, 0x6c8d10f21c44, 0x6b8d30ee1cc4, 0x6c8d50f21d44, 0x6e8d70fa1dc4, 0x7f8e113e2044, 0x7b8e312e20c4, 0x7f8e313e20c4, 0x738e510e2144, 0x7b8e512e2144, 0x7f8e513e2144, 0x748e711221c4, 0x788e712221c4, 0x798e712621c4, 0x7a8e712a21c4, 0x7d8e713621c4, 0x7f8e713e21c4, 0x7f8e913e2244, 0x7b8eb12e22c4, 0x7c8eb13222c4, 0x7f8eb13e22c4, 0x778ed11e2344, 0x7a8ed12a2344, 0x7d8ed1362344, 0x7e8ed13a2344, 0x7f8ed13e2344, 0x788ef12223c4, 0x7b8ef12e23c4, 0x798f11262444, 0x7a8f112a2444, 0x7c8f11322444, 0x7b8f312e24c4, 0x7e8f513a2544, 0x7d8f713625c4, 0x7e8f713a25c4, 0x7d8f91362644, 0x758e11562844, 0x778e115e2844, 0x798e11662844, 0x7c8e11722844, 0x7d8e11762844, 0x7f8e117e2844, 0x748e315228c4, 0x7b8e316e28c4, 0x7a8e516a2944, 0x7b8e516e2944, 0x7f8e517e2944, 0x7a8e716a29c4, 0x7d8e717629c4, 0x788e91622a44]
private def coreWords_5 : List Nat := [0x7b8e916e2a44, 0x778eb15e2ac4, 0x7b8eb16e2ac4, 0x7c8eb1722ac4, 0x778ed15e2b44, 0x7d8ed1762b44, 0x7f8ed17e2b44, 0x7b8ef16e2bc4, 0x798f11662c44, 0x7a8f116a2c44, 0x7c8f11722c44, 0x7b8f316e2cc4, 0x7d8f31762cc4, 0x7c8f51722d44, 0x7e8f517a2d44, 0x7d8f71762dc4, 0x7e8f717a2dc4, 0x7d8f91762e44, 0x798e11a63044, 0x7c8e11b23044, 0x7f8e11be3044, 0x7f8e31be30c4, 0x7f8e51be3144, 0x7f8e71be31c4, 0x7b8e91ae3244, 0x7c8e91b23244, 0x778eb19e32c4, 0x7b8eb1ae32c4, 0x7c8eb1b232c4, 0x7d8ed1b63344, 0x7f8ed1be3344, 0x7a8f11aa3444, 0x7c8f11b23444, 0x7b8f31ae34c4, 0x7c8f51b23544, 0x7e8f71ba35c4, 0x7d8f91b63644, 0x48088100040040006, 0x68088100140040006, 0x50090100080080006, 0x1302000c0004, 0x780a01001c0100006, 0x180200200004, 0x1a0200280004, 0x70090110180080086, 0x540981100a00c0086, 0x640a8110120140086, 0x740a81101a0140086, 0x680c8110140240086, 0x700c8110180240086, 0x740d01101a0280086, 0x5c0a01200e0100106, 0x700b0120180180106, 0x700b81201801c0106, 0x740b81201a01c0106, 0x740c01201a0200106, 0x780a81301c0140186, 0x700b81301801c0186, 0x780b81301c01c0186, 0x1c0260300184, 0x640b0140120180206, 0x780b81401c01c0206, 0x680c8140140240206, 0x780c81401c0240206, 0x640b0150120180286, 0x740c01501a0200286, 0x780c01501c0200286, 0x780c81501c0240286, 0x1802c0200304, 0x1c02c0300304, 0x7c0e01701e0300386, 0x7c0e81701e0340386, 0x7c0f01701e0380386, 0x1f03003c0404, 0x7c0f01901e0380486, 0x1f03403c0504, 0x1f03803c0604, 0x88108200040040006, 0x8c108200060040006, 0xa8108200140040006, 0x90110200080080006, 0x2304000c0004, 0xa8120200140100006, 0xb81202001c0100006, 0x280400200004, 0x2a0400280004, 0xb0110210180080086, 0xb41102101a0080086, 0x941182100a00c0086, 0xb01182101800c0086, 0xa4128210120140086, 0xb41282101a0140086, 0xa8148210140240086, 0xb0148210180240086, 0xb41502101a0280086, 0x9c1202200e0100106, 0xb01382201801c0106, 0xb41382201a01c0106, 0xb41402201a0200106, 0xb81282301c0140186, 0xb01382301801c0186, 0xb81382301c01c0186, 0x2c0460300184, 0xb81382401c01c0206, 0xa8148240140240206, 0xb81482401c0240206, 0xa4130250120180286, 0xb41402501a0200286, 0xb81402501c0200286, 0xb81482501c0240286, 0x2804c0200304, 0x2c04c0300304, 0xbc1602701e0300386, 0xbc1682701e0340386, 0xbc1702701e0380386, 0x2f05003c0404, 0xbc1702801e0380406, 0xbc1702901e0380486, 0x2f05403c0504, 0x2f05803c0604]
private def coreWords_6 : List Nat := [0xcc188300060040006, 0xe8188300140040006, 0x1d83306000c0005, 0xf81983001c00c0006, 0xe81a0300140100006, 0xf81a03001c0100006, 0x1d8380600200005, 0xf81c03001c0200006, 0x1d83a0600280005, 0xf0190310180080086, 0xf41903101a0080086, 0xd41983100a00c0086, 0xf01983101800c0086, 0xf41a83101a0140086, 0xe81c8310140240086, 0xf01c8310180240086, 0xf41d03101a0280086, 0xd81a03200c0100106, 0xdc1a03200e0100106, 0xe01b0320100180106, 0xf01b0320180180106, 0xf01b83201801c0106, 0xf41b83201a01c0106, 0xf41c03201a0200106, 0xf81a83301c0140186, 0xf01b83301801c0186, 0xf81b83301c01c0186, 0x1e03b0660300185, 0xe41b0340120180206, 0xf81b83401c01c0206, 0xe81c8340140240206, 0xf81c83401c0240206, 0xe01b0350100180286, 0xe41b0350120180286, 0xf41c03501a0200286, 0xf81c03501c0200286, 0xf81c83501c0240286, 0x1d83806c0200305, 0xf01c8360180240306, 0x1e03b06c0300305, 0xfc1e03701e0300386, 0xfc1e83701e0340386, 0xfc1f03701e0380386, 0x1f83b07003c0405, 0xfc1e83801e0340406, 0xfc1f03801e0380406, 0xfc1d03901e0280486, 0xfc1e03901e0300486, 0xfc1f03901e0380486, 0x1f83b07403c0505, 0xfc1e83a01e0340506, 0x1f83c07603c0605, 0x2584308000c0005, 0x1382184001c00c0006, 0x128220400140100006, 0x1382204001c0100006, 0x258480800200005, 0x2584a0800280005, 0x1342284101a0140086, 0x130248410180240086, 0x120230420100180106, 0x1302384201801c0106, 0x1342384201a01c0106, 0x1342404201a0200106, 0x1382284301c0140186, 0x1302384301801c0186, 0x1382384301c01c0186, 0x2604b0860300185, 0x1382384401c01c0206, 0x1382484401c0240206, 0x120230450100180286, 0x124230450120180286, 0x1342404501a0200286, 0x1382404501c0200286, 0x1382484501c0240286, 0x13c2604701e0300386, 0x13c2684701e0340386, 0x13c2704701e0380386, 0x2784b09003c0405, 0x13c2684801e0340406, 0x13c2704801e0380406, 0x13c2504901e0280486, 0x13c2604901e0300486, 0x13c2704901e0380486, 0x2784b09403c0505, 0x13c2684a01e0340506, 0x2784c09603c0605, 0x1c8388700040040006, 0x1cc388700060040006, 0x1e8388700140040006, 0x1e0390700100080006, 0x3d8730e000c0005, 0x1f83987001c00c0006, 0x1e83a0700140100006, 0x1f83a07001c0100006, 0x3d8780e00200005, 0x1f83c07001c0200006, 0x3d87a0e00280005, 0x1f0390710180080086, 0x1f43907101a0080086, 0x1d43987100a00c0086, 0x1f03987101800c0086, 0x1e43a8710120140086, 0x1f43a87101a0140086, 0x1e83c8710140240086, 0x1f03c8710180240086, 0x1f43d07101a0280086, 0x1dc3a07200e0100106, 0x1e03b0720100180106, 0x1f03b0720180180106, 0x1f03b87201801c0106, 0x1f43b87201a01c0106, 0x1f43c07201a0200106, 0x1f83a87301c0140186, 0x1f03b87301801c0186, 0x1f83b87301c01c0186, 0x3e07b0e60300185, 0x1e43b0740120180206, 0x1f83b87401c01c0206, 0x1e83c8740140240206]
private def coreWords_7 : List Nat := [0x1f83c87401c0240206, 0x1e03b0750100180286, 0x1e43b0750120180286, 0x1f43c07501a0200286, 0x1f83c07501c0200286, 0x1f83c87501c0240286, 0x3d8780ec0200305, 0x1f03c8760180240306, 0x3e07b0ec0300305, 0x1fc3e07701e0300386, 0x1fc3e87701e0340386, 0x1fc3f07701e0380386, 0x3f87b0f003c0405, 0x1fc3e87801e0340406, 0x1fc3f07801e0380406, 0x1fc3d07901e0280486, 0x1fc3e07901e0300486, 0x1fc3f07901e0380486, 0x3f87b0f403c0505, 0x1fc3e87a01e0340506, 0x3f87c0f603c0605, 0xc8188300240440806, 0xcc188300260440806, 0xe8188300340440806, 0xd0190300280480806, 0xe0190300300480806, 0x1d83306004c0805, 0xf81983003c04c0806, 0xe81a0300340500806, 0xf81a03003c0500806, 0x1d8380600600805, 0xf81c03003c0600806, 0x1d83a0600680805, 0xf0190310380480886, 0xf41903103a0480886, 0xd41983102a04c0886, 0xf01983103804c0886, 0xe41a8310320540886, 0xf41a83103a0540886, 0xe81c8310340640886, 0xf01c8310380640886, 0xf41d03103a0680886, 0xd81a03202c0500906, 0xdc1a03202e0500906, 0xe01b0320300580906, 0xf01b0320380580906, 0xf01b83203805c0906, 0xf41b83203a05c0906, 0xf41c03203a0600906, 0xf81a83303c0540986, 0xf01b83303805c0986, 0xf81b83303c05c0986, 0x1e03b0660700985, 0xe41b0340320580a06, 0xf81b83403c05c0a06, 0xe81c8340340640a06, 0xf81c83403c0640a06, 0xe01b0350300580a86, 0xe41b0350320580a86, 0xf41c03503a0600a86, 0xf81c03503c0600a86, 0xf81c83503c0640a86, 0x1d83806c0600b05, 0xf01c8360380640b06, 0x1e03b06c0700b05, 0xfc1e03703e0700b86, 0xfc1e83703e0740b86, 0xfc1f03703e0780b86, 0xfc1e83803e0740c06, 0xfc1f03803e0780c06, 0xfc1d03903e0680c86, 0xfc1e03903e0700c86, 0xfc1f03903e0780c86, 0x1f83b07407c0d05, 0xfc1e83a03e0740d06, 0x108208400240440806, 0x10c208400260440806, 0x110210400280480806, 0x2584308004c0805, 0x1382184003c04c0806, 0x128220400340500806, 0x1382204003c0500806, 0x130210410380480886, 0x1342104103a0480886, 0x1142184102a04c0886, 0x1302184103804c0886, 0x124228410320540886, 0x1342284103a0540886, 0x1342504103a0680886, 0x1182204202c0500906, 0x11c2204202e0500906, 0x120230420300580906, 0x130230420380580906, 0x1382284303c0540986, 0x1302384303805c0986, 0x2604b0860700985, 0x124230440320580a06, 0x120230450300580a86, 0x124230450320580a86, 0x1382484503c0640a86, 0x2584808c0600b05, 0x130248460380640b06, 0x2604b08c0700b05, 0x13c2604703e0700b86, 0x13c2684703e0740b86, 0x13c2604903e0700c86, 0x150290500280480806, 0x1782a05003c0500806, 0x2d8580a00600805, 0x170290510380480886, 0x1542985102a04c0886, 0x1642a8510320540886, 0x1742a85103a0540886, 0x1682c8510340640886, 0x1702c8510380640886, 0x1742d05103a0680886, 0x1602b0520300580906, 0x1702b0520380580906, 0x1742b85203a05c0906, 0x1742c05203a0600906]
private def coreWords_8 : List Nat := [0x1702b85303805c0986, 0x2e05b0a60700985, 0x1642b0540320580a06, 0x1682c8540340640a06, 0x1602b0550300580a86, 0x1642b0550320580a86, 0x1742c05503a0600a86, 0x2d8580ac0600b05, 0x2e05b0ac0700b05, 0x17c2e05703e0700b86, 0x2f85b0b007c0c05, 0x17c2f05803e0780c06, 0x17c2d05903e0680c86, 0x17c2e05903e0700c86, 0x17c2f05903e0780c86, 0x2f85b0b407c0d05, 0x17c2e85a03e0740d06, 0x1a0330620300580906, 0x1b43406203a0600906, 0x1b03386303805c0986, 0x1b83386403c05c0a06, 0x1a8348640340640a06, 0x1a0330650300580a86, 0x1a4330650320580a86, 0x3606b0cc0700b05, 0x1bc3706703e0780b86, 0x1bc3606903e0700c86, 0xc8188300440841006, 0xcc188300460841006, 0xe8188300540841006, 0xd0190300480881006, 0xe0190300500881006, 0x1d83306008c1005, 0xf81983005c08c1006, 0xe81a0300540901006, 0xf81a03005c0901006, 0x1d8380600a01005, 0xf81c03005c0a01006, 0x1d83a0600a81005, 0xf0190310580881086, 0xf41903105a0881086, 0xd41983104a08c1086, 0xf01983105808c1086, 0xe41a8310520941086, 0xf41a83105a0941086, 0xe81c8310540a41086, 0xf01c8310580a41086, 0xf41d03105a0a81086, 0xd81a03204c0901106, 0xdc1a03204e0901106, 0xe01b0320500981106, 0xf01b0320580981106, 0xf01b83205809c1106, 0xf41b83205a09c1106, 0xf41c03205a0a01106, 0xf81a83305c0941186, 0xf01b83305809c1186, 0xf81b83305c09c1186, 0x1e03b0660b01185, 0xe41b0340520981206, 0xf81b83405c09c1206, 0xe81c8340540a41206, 0xf81c83405c0a41206, 0xe01b0350500981286, 0xe41b0350520981286, 0xf41c03505a0a01286, 0xf81c03505c0a01286, 0xf81c83505c0a41286, 0x1d83806c0a01305, 0xf01c8360580a41306, 0x1e03b06c0b01305, 0xfc1e03705e0b01386, 0xfc1f03705e0b81386, 0xfc1e83805e0b41406, 0xfc1f03805e0b81406, 0xfc1d03905e0a81486, 0xfc1e03905e0b01486, 0xfc1f03905e0b81486, 0xfc1e83a05e0b41506, 0x148288500440841006, 0x14c288500460841006, 0x168288500540841006, 0x150290500480881006, 0x160290500500881006, 0x2d8530a008c1005, 0x1782985005c08c1006, 0x1682a0500540901006, 0x1782a05005c0901006, 0x2d8580a00a01005, 0x1782c05005c0a01006, 0x2d85a0a00a81005, 0x1542985104a08c1086, 0x1742a85105a0941086, 0x1682c8510540a41086, 0x1702c8510580a41086, 0x1742d05105a0a81086, 0x1582a05204c0901106, 0x15c2a05204e0901106, 0x1602b0520500981106, 0x1742c05205a0a01106, 0x1702b85305809c1186, 0x2e05b0a60b01185, 0x1642b0540520981206, 0x1602b0550500981286, 0x1742c05505a0a01286, 0x2d8580ac0a01305, 0x1702c8560580a41306, 0x2e05b0ac0b01305, 0x17c2e05705e0b01386, 0x17c2f05705e0b81386, 0x2f85b0b00bc1405, 0x17c2e85805e0b41406, 0x17c2f05805e0b81406, 0x17c2e05905e0b01486, 0x2f85b0b40bc1505, 0x17c2e85a05e0b41506, 0x2f85c0b60bc1605, 0x18c308600460841006, 0x190310600480881006, 0x358630c008c1005]
private def coreWords_9 : List Nat := [0x1a8320600540901006, 0x1b83206005c0901006, 0x358680c00a01005, 0x3586a0c00a81005, 0x1a0330620500981106, 0x1b03386205809c1106, 0x1b43406205a0a01106, 0x1a4330640520981206, 0x1a0330650500981286, 0x1a4330650520981286, 0x1b43406505a0a01286, 0x358680cc0a01305, 0x1b0348660580a41306, 0x3786b0d00bc1405, 0x1bc3686805e0b41406, 0x1bc3706805e0b81406, 0x1bc3606905e0b01486, 0x3786c0d60bc1605, 0x1c8388700440841006, 0x1cc388700460841006, 0x1e8388700540841006, 0x1d0390700480881006, 0x1e0390700500881006, 0x3d8730e008c1005, 0x1f83987005c08c1006, 0x1e83a0700540901006, 0x1f83a07005c0901006, 0x3d8780e00a01005, 0x1f83c07005c0a01006, 0x3d87a0e00a81005, 0x1f0390710580881086, 0x1f43907105a0881086, 0x1d43987104a08c1086, 0x1f03987105808c1086, 0x1e43a8710520941086, 0x1f43a87105a0941086, 0x1e83c8710540a41086, 0x1f03c8710580a41086, 0x1f43d07105a0a81086, 0x1d83a07204c0901106, 0x1dc3a07204e0901106, 0x1e03b0720500981106, 0x1f03b0720580981106, 0x1f03b87205809c1106, 0x1f43b87205a09c1106, 0x1f43c07205a0a01106, 0x1f83a87305c0941186, 0x1f03b87305809c1186, 0x1f83b87305c09c1186, 0x3e07b0e60b01185, 0x1e43b0740520981206, 0x1f83b87405c09c1206, 0x1e83c8740540a41206, 0x1f83c87405c0a41206, 0x1e03b0750500981286, 0x1e43b0750520981286, 0x1f43c07505a0a01286, 0x1f83c07505c0a01286, 0x1f83c87505c0a41286, 0x3d8780ec0a01305, 0x1f03c8760580a41306, 0x3e07b0ec0b01305, 0x1fc3e07705e0b01386, 0x1fc3e87805e0b41406, 0x1fc3f07805e0b81406, 0x1fc3d07905e0a81486, 0x1fc3e07905e0b01486, 0x1fc3f07905e0b81486, 0x1fc3e87a05e0b41506, 0x1c8388700640c41806, 0x1cc388700660c41806, 0x1e8388700740c41806, 0x1d0390700680c81806, 0x1e0390700700c81806, 0x1f83987007c0cc1806, 0x1e83a0700740d01806, 0x1f83a07007c0d01806, 0x1f83c07007c0e01806, 0x1f0390710780c81886, 0x1f43907107a0c81886, 0x1d43987106a0cc1886, 0x1f0398710780cc1886, 0x1e43a8710720d41886, 0x1f43a87107a0d41886, 0x1e83c8710740e41886, 0x1f03c8710780e41886, 0x1f43d07107a0e81886, 0x1d83a07206c0d01906, 0x1dc3a07206e0d01906, 0x1e03b0720700d81906, 0x1f03b0720780d81906, 0x1f03b8720780dc1906, 0x1f43b87207a0dc1906, 0x1f43c07207a0e01906, 0x1f83a87307c0d41986, 0x1f03b8730780dc1986, 0x1f83b87307c0dc1986, 0x1e43b0740720d81a06, 0x1f83b87407c0dc1a06, 0x1e83c8740740e41a06, 0x1f83c87407c0e41a06, 0x1e03b0750700d81a86, 0x1e43b0750720d81a86, 0x1f43c07507a0e01a86, 0x1f83c07507c0e01a86, 0x1f83c87507c0e41a86, 0x1f03c8760780e41b06, 0x1fc3e07707e0f01b86, 0x1fc3e87707e0f41b86, 0x1fc3e87807e0f41c06, 0x1fc3d07907e0e81c86, 0x1fc3e07907e0f01c86, 0x1fc3f07907e0f81c86, 0x1fc3e87a07e0f41d06, 0x150290500881082006, 0x16c2c0500961202006, 0x1682c8510941242086, 0x1702c8510981242086, 0x1702c8560981242306, 0x17c2e05909e1302486]
private def coreWords_10 : List Nat := [0x1b0348610b81642886, 0x1bc360690be1702c86, 0xc8180120200080006, 0xd0180140200100006, 0xe0180180200200006, 0xe81801a0200280006, 0x3b0600400004, 0xf81801e0200380006, 0xcc1881302200c0086, 0xd4188150220140086, 0xe81881a0220280086, 0xf01881c0220300086, 0xf41881d0220340086, 0xd0190140240100106, 0xd8190160240180106, 0xdc1901702401c0106, 0xe0190180240200106, 0xf01901c0240300106, 0xf41901d0240340106, 0xd4198150260140186, 0xdc1981702601c0186, 0x3b06604c0184, 0xf81981e0260380186, 0xd81a0160280180206, 0xdc1a01702801c0206, 0xe41a0190280240206, 0xe81a01a0280280206, 0xf81a01e0280380206, 0xd81a81602a0180286, 0xe01a81802a0200286, 0xe41a81902a0240286, 0xf41a81d02a0340286, 0xf81a81e02a0380286, 0xe41b01902c0240306, 0x3b06c0580304, 0xf01b81c02e0300386, 0xf41b81d02e0340386, 0xf81b81e02e0380386, 0xfc1b81f02e03c0386, 0x3b0700600404, 0xf41c01d0300340406, 0xf81c01e0300380406, 0xe81c81a0320280486, 0xf01c81c0320300486, 0xf81c81e0320380486, 0xfc1c81f03203c0486, 0x3b0740680504, 0xf41d01d0340340506, 0x3c0760700604, 0x3f07607c0784, 0xfc1e81f03a03c0686, 0xfc1f01f03c03c0706, 0x110200140200100006, 0x4b0800400004, 0x1382001e0200380006, 0x1282081a0220280086, 0x1302081c0220300086, 0x1342081d0220340086, 0x11c2101702401c0106, 0x120210180240200106, 0x1342101d0240340106, 0x114218150260140186, 0x11c2181702601c0186, 0x4b08604c0184, 0x1382181e0260380186, 0x118220160280180206, 0x11c2201702801c0206, 0x124220190280240206, 0x1282201a0280280206, 0x1382201e0280380206, 0x1182281602a0180286, 0x1202281802a0200286, 0x1342281d02a0340286, 0x1382281e02a0380286, 0x1242301902c0240306, 0x4b08c0580304, 0x1302381c02e0300386, 0x1342381d02e0340386, 0x1382381e02e0380386, 0x13c2381f02e03c0386, 0x4b0900600404, 0x1342401d0300340406, 0x1382401e0300380406, 0x1282481a0320280486, 0x1302481c0320300486, 0x1382481e0320380486, 0x13c2481f03203c0486, 0x4b0940680504, 0x1342501d0340340506, 0x4c0960700604, 0x4f09607c0784, 0x13c2681f03a03c0686, 0x13c2701f03c03c0706, 0xc4180210400040006, 0xc8180220400080006, 0xd0180240400100006, 0x3b0600800004, 0xf81802e0400380006, 0xcc1882304200c0086, 0xd4188250420140086, 0xe81882a0420280086, 0xf01882c0420300086, 0xf41882d0420340086, 0xd8190260440180106, 0xdc1902704401c0106, 0xf01902c0440300106, 0xf41902d0440340106, 0xd4198250460140186, 0xdc1982704601c0186, 0x3b06608c0184, 0xf81982e0460380186, 0xd81a0260480180206, 0xdc1a02704801c0206, 0xe41a0290480240206, 0xe81a02a0480280206, 0xf81a02e0480380206, 0xd81a82604a0180286, 0xe01a82804a0200286, 0xe41a82904a0240286, 0xf41a82d04a0340286]
private def coreWords_11 : List Nat := [0xf81a82e04a0380286, 0xe41b02904c0240306, 0x3b06c0980304, 0xf01b82c04e0300386, 0xf41b82d04e0340386, 0xf81b82e04e0380386, 0xfc1b82f04e03c0386, 0x3b0700a00404, 0xf41c02d0500340406, 0xf81c02e0500380406, 0xe81c82a0520280486, 0xf01c82c0520300486, 0xf81c82e0520380486, 0xfc1c82f05203c0486, 0x3b0740a80504, 0xf41d02d0540340506, 0x3c0760b00604, 0x3f0760bc0784, 0xfc1e82f05a03c0686, 0xfc1f02f05c03c0706, 0x1c4380210400040006, 0x1c8380220400080006, 0x1d0380240400100006, 0x7b0e00800004, 0x1f83802e0400380006, 0x1c8388220420080086, 0x1cc3882304200c0086, 0x1d4388250420140086, 0x1e83882a0420280086, 0x1f03882c0420300086, 0x1f43882d0420340086, 0x1d0390240440100106, 0x1d8390260440180106, 0x1dc3902704401c0106, 0x1e0390280440200106, 0x1f03902c0440300106, 0x1f43902d0440340106, 0x1d4398250460140186, 0x1dc3982704601c0186, 0x7b0e608c0184, 0x1f83982e0460380186, 0x1d83a0260480180206, 0x1dc3a02704801c0206, 0x1e43a0290480240206, 0x1e83a02a0480280206, 0x1f83a02e0480380206, 0x1d83a82604a0180286, 0x1e43a82904a0240286, 0x1f43a82d04a0340286, 0x1f83a82e04a0380286, 0x1e43b02904c0240306, 0x7b0ec0980304, 0x1f03b82c04e0300386, 0x1f43b82d04e0340386, 0x1f83b82e04e0380386, 0x1fc3b82f04e03c0386, 0x7b0f00a00404, 0x1f43c02d0500340406, 0x1f83c02e0500380406, 0x1e83c82a0520280486, 0x1f03c82c0520300486, 0x1f83c82e0520380486, 0x1fc3c82f05203c0486, 0x7b0f40a80504, 0x1f43d02d0540340506, 0x7c0f60b00604, 0x7f0f60bc0784, 0x1fc3e82f05a03c0686, 0x1fc3f02f05c03c0706, 0x1c4380310600040006, 0x1cc3803306000c0006, 0x1d0380340600100006, 0x1e0380380600200006, 0x1e83803a0600280006, 0x1f83803e0600380006, 0x1cc3883306200c0086, 0x1d4388350620140086, 0x1e83883a0620280086, 0x1f03883c0620300086, 0x1f43883d0620340086, 0x1d0390340640100106, 0x1d8390360640180106, 0x1dc3903706401c0106, 0x1e0390380640200106, 0x1f03903c0640300106, 0x1f43903d0640340106, 0x1d4398350660140186, 0x1dc3983706601c0186, 0x1f03983c0660300186, 0x1f83983e0660380186, 0x1d83a0360680180206, 0x1dc3a03706801c0206, 0x1e43a0390680240206, 0x1e83a03a0680280206, 0x1f83a03e0680380206, 0x1d83a83606a0180286, 0x1e43a83906a0240286, 0x1f43a83d06a0340286, 0x1f83a83e06a0380286, 0x1e03b03806c0200306, 0x1e43b03906c0240306, 0x1f03b03c06c0300306, 0x1f03b83c06e0300386, 0x1f43b83d06e0340386, 0x1f83b83e06e0380386, 0x1fc3b83f06e03c0386, 0x1f43c03d0700340406, 0x1f83c03e0700380406, 0x1e83c83a0720280486, 0x1f03c83c0720300486, 0x1f83c83e0720380486, 0x1fc3c83f07203c0486, 0x1f43d03d0740340506, 0x1fc3d03f07403c0506, 0x1fc3e03f07803c0606, 0x1fc3e83f07a03c0686, 0x1fc3f03f07c03c0706, 0x148280420800480806, 0x150280440800500806, 0x154288450820540886]
private def coreWords_12 : List Nat := [0x154298450860540986, 0x15c2984708605c0986, 0x2d85309610c0985, 0x1702984c0860700986, 0x15c2a04708805c0a06, 0x1682a04a0880680a06, 0x1582a84608a0580a86, 0x1782a84e08a0780a86, 0x188300420800480806, 0x1b03084c0820700886, 0x1a83204a0880680a06, 0x1983284608a0580a86, 0x1b03304c08c0700b06, 0x3586a0961280d05, 0x1a4308590a20640886, 0x1a4330590ac0640b06, 0x1b03385c0ae0700b86, 0x1bc3405f0b007c0c06, 0x1c4380310600841006, 0x1c8380320600881006, 0x1cc3803306008c1006, 0x1d0380340600901006, 0x1e0380380600a01006, 0x1e83803a0600a81006, 0x1f83803e0600b81006, 0x1c8388320620881086, 0x1cc3883306208c1086, 0x1d4388350620941086, 0x1e4388390620a41086, 0x1e83883a0620a81086, 0x1f03883c0620b01086, 0x1f43883d0620b41086, 0x1d0390340640901106, 0x1d8390360640981106, 0x1dc3903706409c1106, 0x1e0390380640a01106, 0x1f03903c0640b01106, 0x1f43903d0640b41106, 0x1d4398350660941186, 0x1dc3983706609c1186, 0x1f03983c0660b01186, 0x1d83a0360680981206, 0x1dc3a03706809c1206, 0x1e43a0390680a41206, 0x1e83a03a0680a81206, 0x1f83a03e0680b81206, 0x1d83a83606a0981286, 0x1e03a83806a0a01286, 0x1e43a83906a0a41286, 0x1f43a83d06a0b41286, 0x1f83a83e06a0b81286, 0x1e03b03806c0a01306, 0x1e43b03906c0a41306, 0x1f03b03c06c0b01306, 0x1f43b83d06e0b41386, 0x1f43c03d0700b41406, 0x1f83c03e0700b81406, 0x1e83c83a0720a81486, 0x1f03c83c0720b01486, 0x1f83c83e0720b81486, 0x3d87a0760e81505, 0x1f43d03d0740b41506, 0x358600b61401005, 0x194318550a60941186, 0x1bc3385f0ae0bc1386, 0x1bc3405f0b00bc1406, 0x1bc3485f0b20bc1486, 0x3786b0be16c1785, 0x700600800004, 0x710620840084, 0x720640880104, 0x7306608c0184, 0x740680900204, 0x7506a0940284, 0x7606c0980304, 0x7706e09c0384, 0x780700a00404, 0x790720a40484, 0x7a0740a80504, 0x1ec1d82, 0x7c0780b00604, 0x7d07a0b40684, 0x7e07c0b80704, 0x7f07e0bc0784, 0x600a01000804, 0x650aa1140a84, 0x680b01200c04, 0x6c0b81300e04, 0xf81d03204c088050060048, 0x1f83d0720cc188250460848, 0x2f85d0b214c288450861048, 0x3f87d0f21cc388650c61848, 0x7f8fd1f23cc788e51c63848, 0x17e3782, 0x3e0602, 0x13e03c0603, 0x13f03a0483, 0x9f9400380484, 0x9f81d0265004, 0x28206c2, 0x1412840683, 0xa19440300104, 0x14528c0383, 0x14702a0183, 0xa381500e5204, 0xa48130065284, 0xa594c03c0404, 0xa694e01c0304, 0xa79500340304, 0xa88150165484, 0xa980b0125504, 0xaa80900e5584, 0xab9580200104, 0xac8030025684, 0xad81d0025704, 0x15d07e0e03, 0xae83f0725784, 0x15f07a0c83, 0x3e0482, 0x23c03c0483]
private def coreWords_13 : List Nat := [0x23d03a0783, 0x11ea3e03c0704, 0x23f0360203, 0x11fa400340204, 0x2410320083, 0x120a420300084, 0x1208190069084, 0x2434880283, 0x24502a0303, 0x122a460280304, 0x123a480300484, 0x2490220703, 0x3e0702, 0x33a03c0703, 0x19db3c0380404, 0x33d0360183, 0x19eb3e0340184, 0x33f0320483, 0x19f819026d004, 0x3416840203, 0x34302a0383, 0x1a1b440280384, 0x3450260783, 0x3e0102, 0x43803c0103, 0x43903a0083, 0x21c81d0070e84, 0x43b0360383, 0x21dc3c0340384, 0x43d0320403, 0x21ec3e0300404, 0x43f8800303, 0x44102a0203, 0x2208150131084, 0x2218130031104, 0x222c460300404, 0x223c480340384, 0x4498940303, 0x22580b00f1304, 0x2268150131384, 0x22780b00f1404, 0x228c5203c0104, 0x22981d0071504, 0x22a8130031584, 0x45707e0903, 0x22bc5807c0904, 0x22b83f04b1604, 0x45907a0883, 0x22cc5a0780884, 0x45b0760b83, 0x3e0082, 0x53603c0083, 0x53703a0603, 0x29bd380380604, 0x29b81d0334e04, 0x5390360283, 0x29cd3a0340284, 0x29dd3c0300004, 0x29d8190034f04, 0x53da7c0503, 0x29fd400340504, 0x5410260103, 0x2a081300b5084, 0x2a18130235104, 0x2a2d4601c0184, 0x54701a0203, 0x3e0402, 0x63403c0403, 0x63503a0003, 0x31ae360380004, 0x31a81d0038d84, 0x31be380340304, 0x6390320783, 0x31ce3a03c0604, 0x63bc780683, 0x63d02a0283, 0x31ee3e0280284, 0x31e8150178f84, 0x63f0260703, 0x31f81d0279004, 0x320e420200104, 0x643c880383, 0x322e4601c0304, 0x6470160203, 0x32380b0139204, 0x32480900f9284, 0x32581500f9304, 0x326e4e0300104, 0x3278130079404, 0x3288030039484, 0x65307e0c03, 0x32983f0639504, 0x65507a0803, 0x32ae560780804, 0x32be580740b04, 0x32c83f0739684, 0x65bcb80e83, 0x32ee5e0680a84, 0x65f0660f03, 0x3e0002, 0x73203c0003, 0x73303a0103, 0x399f340380104, 0x39981d00bcd04, 0x7350360503, 0x39af360340504, 0x39a81b02bcd84, 0x7370320703, 0x39bf380380604, 0x39b81d033ce04, 0x739e740183, 0xe760542, 0x73be780503, 0x39e813023cf84, 0x73f0220083]
private def coreWords : List Nat := coreWords_0 ++ coreWords_1 ++ coreWords_2 ++ coreWords_3 ++ coreWords_4 ++ coreWords_5 ++ coreWords_6 ++ coreWords_7 ++ coreWords_8 ++ coreWords_9 ++ coreWords_10 ++ coreWords_11 ++ coreWords_12 ++ coreWords_13
private def coreClauses := coreWords.map fun w => (unpackEntry 0 11 w).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem coreEq : makeRecipeCore 239380228 0 ps178 [(11, false), (27, false), (43, false)] 1675 c178_n12_n28_n44input = coreClauses := by decide +kernel

private def tree0 : Clauses := loadBalancedAux (coreClauses.headD (0,0)) 12 coreClauses

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tree0Valid {v} (hv : ∀ c ∈ makeRecipeCore 239380228 0 ps178 [(11, false), (27, false), (43, false)] 1675 c178_n12_n28_n44input, CheckpointKernel.validCl v c) :
    tree0.All (CheckpointKernel.validCl v) := by
  rw [coreEq] at hv
  unfold tree0
  exact loadBalancedAux_all (hv _ (by decide +kernel)) _ _ hv

private def patchWords0_0 : List Nat := [0x36054068f61cc3806003, 0x1b00e0703011, 0x423882101e0340600a012020038a0c5, 0xe8ee0dc07840d1, 0xee1a4370620941182101e034038a0db, 0x7f8e90e81a01a01e02802080dc, 0x6c8790ea1a430854090100812a, 0x1a61ec368130220141d030058090a12e, 0x150c0e81101a078512f, 0x4685f0b613c2683e0740b881b2, 0x4187f0fa1c43181e03804081ca, 0x1261cc388650b61340d010018010a1cd, 0x3f47a8950ea1942f85109e1342482c0500900f01c02003911ce, 0x5c8790ea1a43085409010081f6, 0xda19c3701e0340386210, 0x348630bc0784215, 0x1ca3f87907c0e41a82301e028018a217, 0x13c2f01e0280405218, 0x3f4738fe1dc0780d0140200389219, 0x740a81e034018521c, 0x1fe39c1381e028040621d, 0x3e0742220, 0x7e0dc0f80f0140200387226, 0x58819026044018d81a43088227, 0xe8ec1d01402604803c0608228, 0x191d83a02804c0900307229, 0xbe10c360680c8110624c, 0x5f0b611c360680c8110724d, 0xff0d23b83706003c0680a00e00c000b251, 0x19c370640981202201e0340389254, 0xfe1a43300a00c0086263, 0xda1843701e0340386264, 0x16c2802a05008c1006265, 0x1f432866028018526a, 0x7b0d81a02904c090030726b, 0x2584903c060426c, 0x3b87207c0dc1a00d01801c010926d, 0x3e87b030030426e, 0x2a84f0200304271, 0x7d8f91e23ac6c85a0a01288274, 0x3f87707c0d01800f01a0300389276, 0x3f86d1b03482f0580a41308278, 0x4f0961d03406003c0607279, 0x3d8670c23f0790ea0dc1b00f01801c030c27a, 0x4f0b41080d014014008727c, 0x1341683a0380385291, 0x4d05a06c2f026038038729e, 0x9a0b41483a03805062a6, 0xb41482701e07852c8, 0x1b00207032cc, 0x9a0b41483a06407062e1, 0x1341682907407052ec, 0x290740c00f01a020028730c, 0x33d0360703357, 0x8c1081e0340600a01202003893a2, 0x1fc3687a0b81182003a06808893af, 0xac1287a0d41902d01a01401093b0, 0x39c2f8471dc3a07201e03403893d1, 0x9c1f01e02804053d2, 0x6687f0fa1bc3683e0780b883d9, 0x13c218760e01b05435, 0x154278760e01b05437, 0x700d0190310600480807438, 0x4f0963d0740e003c060743a, 0x3a8730e20e81a02a01e028020943b, 0xbe12c340640c0100643c, 0x3ac728fe03c0505441, 0x1fe394250460140186444, 0xe51fc3d82301e0280187445, 0xbe124750e61c41286446, 0x3a0340d01400c0006448, 0x2784d0280004449, 0x3ec7387a0dc1981701a01c01894b0, 0x3b8690be1243701e03403884b1, 0x1cc3885f09611c4e03c0640a81301e024040d505, 0xee1b42684102a3e8770e81cc1b8a5d6, 0x3985d09e1343b0740c415085dc, 0x3b84f0e81c82601802003085e2, 0xaa1d83a06602801865f8, 0xda19c3a01e03405065fe, 0x13c268680c81802e0120200289616, 0x3b47381d1dc068562f, 0xf71d634066050098128764a, 0xeb06a0ac2a0480280207657, 0x770d219c3a01e0340507658, 0xde1b43381e0340506659, 0x3786b09a0780d014018018865a, 0x134168760e8050567b, 0xaa134770e601c0186680, 0x2a03c760ea0d81a8668b, 0x1040a8f61dc3b07306e0cc038968c, 0x1e63943a0720d419031060044080a68d, 0x7f8fd1c613c21823038038868e, 0x2f85b09e1041081e034038868f, 0x9e104760ea0d81a86690, 0xde1b47a0e81c01a06691, 0x5f0b611c1a8270f41a83102203c060b692, 0xbe1542382703c0506693, 0xe80d03c0604694, 0x7e8f90f81981301c0300188695, 0x2d85508e09c3d0740c40888696, 0x1a3d87a0e61c00006697, 0x2601c2d0500880686698, 0x1f63dc3e0720380486699, 0x1bc3186c0a0130569a, 0x1fe3c47384c090110669b, 0x3d4788f6030018569c, 0xf61d433850098110669d, 0xea1547c0f61e41f039050030048a69e, 0x530dc1a032060090110769f, 0x7f8e31c20fc330620c009886a0, 0x1543e0780dc1a02704803003896a1, 0xb21541f01e03005066a2, 0x14c2787c0e41b81e01c02403896a3, 0x3f81501a02c3c06e03003886a4, 0x14c278780e41b81c01802403896a5, 0x3e03c0720dc1402001802403896a6, 0x1f03c0720dc1a02804005c0700c012020038d6a7, 0x3cc7b0f00a01302001e03403896a8, 0x740485009806056a9]
private def patchWords0_1 : List Nat := [0xe80d00e07846aa, 0xda19c3281e03405066ab, 0xe80d01604046ac, 0x1242c01e03001856ad, 0x3fc7384c09011056ae, 0xd218c3e01e03804066af, 0xbe1642082103c06066b0, 0xfa1e43a8730e209410876b1, 0x3d8590721b02602c01802086b2, 0xe81502206046b3, 0x7d8ed05a09c7e05c08c10086b4, 0xaa1342e01c01c01866b5, 0x390e01b03406405809076b6, 0x1f8780d81901c02c03001886b7, 0x2d0740d00f01a02800876b8, 0x1f63f82f05c03c07066b9, 0xf11d83903c06c0d019076ba, 0x1ca0fc1285e0b807066bb, 0x1fe3b47304608410066bc, 0x1d01e07836bd, 0x3fc7485f09a0fc3606801802096be, 0x7d8e908c01846bf, 0xd219c3701e03403866c0, 0x3fc748270d81a03201e02804096c1, 0xfb1d63847701e03003876c2, 0xe51f83a83e0720d419876c3, 0xfa1dc1087804808866c4, 0x2f8490d41983104603c06086c5, 0xe81101207846c6, 0x1fe39c2f85909e3e8720e20f81a0330600a81182001a02804126c7, 0x2f85b09e1341681e03403886c8, 0x1d239c7701e03403866c9, 0x3b47381e03405056ca, 0x2a8010f81a83304a08c01886cb, 0xf619c790ec1d01b066cc, 0x3dc7981d1fc06856cd, 0x1ee3bc7300a00c00866ce, 0x9a1d83a06c02803066cf, 0x63503b8d836d0, 0x4587f0ee1ac2a84b03c05086d1, 0x3a0540f01a01802866d2, 0xd61d83603e0680981001e020030a6d3, 0x1ec3685c08c10056d4, 0x3786b06808046d5, 0x1441885c0940f81e01c02402896d6, 0x639c7407836d7, 0x2e04a07c0f00e01202002886d8, 0x3786302003046d9, 0xbe1341683a03803866da, 0x9a1782701c03403866db, 0x7e0540387a0d40e817022034038a6dc, 0xe21bc3103406408866dd, 0x1b82f04e0901180f00e01001896de, 0xf61bc2a85c08c108200340640880e010018010e6df, 0xd84608007046e0, 0x1ec3683c04c08056e1, 0x6f05e0640a87a0d40f81a02203c068b6e2, 0x778eb0a810046e3, 0x1ee1ec338f21d81a866e4, 0x1ec338f21d83a056e5, 0x6f0d41982504608401876e6, 0x1ee3cc2d04e03403866e7, 0x3d86904c01846e8, 0x6f0cc1881502604401876e9, 0x1ee1ec338ec0f01c03606a0d0190a6ea, 0xed07e0f41685e0b807076eb, 0xf601c760e40bc150290420800f01702a04c0881001c03403926ec, 0xf61982e04603801866ed, 0x3f82f05a0a81480e01a02003896ee, 0x3f0f41a83206207408876ef, 0x7b0ee1bc2e04a03802876f0, 0x1ee3cc7201a01c01066f1, 0xfe1ec3682604408066f2, 0x2a01c760e40d819066f3, 0x1341681e02800056f4, 0x1ec3f05e0b807056f5, 0xf31d239c2f01e03403876f6, 0x1d23d82f04603c01866f7, 0xf71ca1782e01c01401876f8, 0x720a41d01a02002866f9, 0x1bc358650bc07856fa, 0x1fc1782e05a03806866fb, 0x1a81d0320540981001a02402896fc, 0x3d86e0b81382404603003086fd, 0x1fe3ac7606c0d019066fe, 0x3587c0dc1782e04e09007086ff, 0x358690bc0784700, 0x1ca0cc1582502a03c3d06c0d4070a701, 0xe90620a42801a0200287702, 0x1a42f03a0540981101e0340289703, 0xf01d40700d0100180287704, 0x3f47d8f00200305705, 0x1ec3505c08c100090100180289706, 0x1c43585d09a0b43d0680c01482403805c098d707, 0xac1281501e01c7606c0d41909708, 0x3dc0a8071d81c8360640240309709, 0x3b4738fc0f41900e01a024010970a, 0x9a11c2e01c024040670b, 0xf61dc3586c0d0150290480780b813010018010e70c, 0x7e83d05a0940a8070d8190870d, 0x750e21ac3703805c098770e, 0xea1c43583805c098670f, 0x1fc368260440805710, 0x7b81501e01c7606c0d41908711, 0x144268330620a43a0680c81802001c024028d712, 0x9e1782e01c0240406713, 0x268680c81802801c0200288714, 0x67a0e01301a0240186715, 0x7f09a1a03005c0a41200e012020028b716, 0x750e21943303c05c0987717, 0x1342c01e0300185718, 0x1582503c0504719, 0xf702a03c7507a0d81a82e048080068b71a, 0x3f8750da1343d06e0cc1702303a068088c71b, 0x9c1281e028040571c, 0xf80f018028040571d, 0x7d0f21cc1086e0d01081701e0340600a012020038f71e, 0x19c3281e028048571f, 0xfa1d02d0540340506720, 0x7f87f0d217c710e00841008721]
private def patchWords0_2 : List Nat := [0x640c0140240440841007722, 0xff0be0fc128231c01007723, 0x3ec7b8fe03c0485724, 0x7f0f2184390320580a87725, 0x7d0e81802a0420800507726, 0xfe19c390320580a06727, 0x1ee3f83d07403c0680a012020038a728, 0xff0be0fc128230421007729, 0x350623f87b01e028040772a, 0xd4188fe03c0680a012020038972b, 0x6a0c42f01e028040672c, 0x1fc3d80f018028040672d, 0x7f01e0340600a012020038872e, 0x1780f018028040572f, 0x3fc2f8e21c01a8330620841009730, 0x7f0fa1e4398710ca19825046084100b731, 0x1d83a0720e00dc1a03201e034038a732, 0xff0fe1f43c8730ca1842f8e21c01d0210400580a80f0140240413733, 0x1e03b0740300505735, 0x788350660c43a0720280488737, 0x3e0780e41b83404005c0700c012020038c739, 0xfa1d01d034034050673a, 0x3fc398650be3887007c0f01a8210400540980f018028049173b, 0xa63e8750e21c01b03504c0941082001e034050e73d, 0x1fe17c2a84f1c43803e0720d81a8340660c01082001e034051273e, 0x3e0780dc1381701c0300388740, 0x378630600404742, 0x1f03c0740e40c80e0180280489744, 0xff1ee17c238e21c01f035066084100b746, 0xff0be0fc128211c41087749, 0x1fe1fc2f8e21c01f03806e0d41983004e0841000e018028039274b, 0x4c87b0f21d41d034034050874c, 0x4f85f09a1244202c050090874d, 0x3fc738e80d81a03201e0340509750]
private def patchWords0 : List Nat := patchWords0_0 ++ patchWords0_1 ++ patchWords0_2
private def patch0 : Patch := patchWords0.map (unpackEntry 12 11)
private def chunkGoal0 : Prop :=
  ∀ (v : Nat → Bool), tree0.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch0, CheckpointKernel.validCl v e.2

private def chunkCheck0 (trace : List Nat) : Bool :=
  checkChunk 12 4095 93 768 tree0
    (CheckpointKernel.BitStream.mk 0 0 trace) patch0

theorem chunkSound0 {trace} (h : chunkCheck0 trace = true) : chunkGoal0 :=
  fun _ => checkChunk_all h

private def tree1 : Clauses := applyPatch tree0 patch0
private def patchWords1_0 : List Nat := [0x1602403805006004600d, 0x1d617c218211c01b83606a0d01982001e0340600a01202003920c4, 0x4f01e0340600a01202003880c8, 0xff0fe1b42f83f1d41a83304a084080b0c9, 0x13c2580f01802804060ca, 0x7f85f1d41b0350660c41282101e034050c11a, 0x48071782802e04808c100811f, 0x1fe1e43b8630be0fc0680b01200c3d06e0d81a8340660941081102003c0700d014020039a12b, 0x4f85f0960fc0580900a0048130, 0xff0be10c1f87c0f01b83606a0d01982502003c0680c01402403931bc, 0xff1c61fc3c85f07e034058011d41e83706c0d4198320620841001502003c04971c3, 0x790860340580900e0140087c0dc080b1c8, 0x17c750e61c41b03406409410891c9, 0x1e43180d016024038050021d83706c0d41a03304a08408111ca, 0xdc1280f01a0300500901001c030a1ce, 0xff0f21b42f84307e09c730e00f81a8340660c41801001a03005131e1, 0x588750e218c590540a410881fa, 0x6f0860840580700a0043e0780d4040b202, 0xff0fa1a42180d0160043c06e0d80800f01a028040f204, 0xfa1e42180d016024038010dc1b01001e028048e205, 0x13016018020030520c, 0x3284b01a02c04807006004550780dc1b0350680cc1081001e028049420d, 0x7f87f0f21842f84307e3987007c0dc1b0350680cc1001602a0380680a012020039820e, 0x7f8670be0fc7606e0d81282102c0500780d0140240390211, 0x3043986101a02c008320580a89214, 0xbe0340381e0340500901001c028a23d, 0xff1c21e42187c0dc1b0350680cc1801001e0380680c0140200393243, 0x7901a02c0480700a0043706c0d41a033062084080f246, 0x194308ea0f81a80e01a0240289249, 0xfb1ee39c708bb08c100724e, 0xff0d617c3701e0340500901001c028b252, 0x3fc2f8ea0d81a8340660c81282101e034050d256, 0xff13e1bc0680b01201c028780d819825042034060f259, 0x3fc2f83f0423a0730680cc1809260, 0x1e43b8230160243e06e0d81a8340660941081001e0340600a0120200395262, 0x790fc1b80f01c0340387266, 0x34018aa1182284102c0540889269, 0x3ec750e20d41982904a08c1089272, 0xff0f61e43b85f0960fc3e06e0d81a8340660840b01402003c0700d0180280397274, 0x1fe17c2183f1cc1f03c0720dc1b0350680cc1001501c0340600a012020039631b, 0x1dc2c84f0e81a03004a0380680a012020028d321, 0x3d8ea0f81e03706c0d41a03304a0841001001e0340600a0120200394322, 0x17c2181e0340500901001c028939a, 0x3c86f0860843e01e0340600a012020038c39d, 0x7f8eb0fe1f43c8710ca18c2f8551f83c87307a0dc1b0350680cc130250420380680c014024039c3a4, 0x27c3f8610be1342580d0160045502c054080d3a9, 0xf21bc0580900e0140086c084080a3b2, 0x7f8f70c20fc1c8ea1cc1e03706c0d4198320620981101101a03003943b3, 0x384268ec1d41f03c0720dc1b0350540380680c01402403913b4, 0xff0fe1b42f83f0d41983004a084080b3b6, 0x3c80d00e1d83706c0d41a0330620941081001e0340600a01202003943c1, 0xbe11c740e41c010063c2, 0x2843986101a02c008320580a893c5, 0x7f8ed0cc1883001e0340508417, 0x530a21243c06e030038741b, 0xeb0ca1e03706c0d41a03304c0941082001e0340600a012020039341c, 0x1bc318780300405421, 0xee1943501c024028642b, 0x1fe1e4368690be0fc3704a0840800f01c034038e436, 0x860840680b01201c028010f81a0a4ad, 0x1fe17c740e40d4198310600941202101e034050e4cd, 0xff0fe1b42f84107e1a0320620c0108b501, 0x3486303c0404502, 0x6f0861b01001e0340600a012020038b503, 0xf71e62601c0320300487504, 0xfa1b4730e21c01d03001e034050a505, 0xff0ee17c7507c0d81a8340660981282101e034050f59f, 0x34038aa1182284302c05409895a0, 0x7f8790de1b42182003c0680c014024040c5a1, 0x3fc3385f1d41e83706c0d41a0320620941080f01a02803915a4, 0xff1c61f4348430421e03702203c0680c014020038f5a5, 0x1e43380d0160043706c0d41a03104a0840800f01402404115a6, 0x7f0fa1bc3483f0421e011018028040b5a7, 0x1bc3185f08e0fc360680cc08095a8, 0xff0ee12c3e07a0dc1b0350680cc130240440841000f01a02803935a9, 0x3fc7584808810055ac, 0xf61e43b06e0d81a8340660941081001e0340600a01202003925b0, 0xe71d83a8390700d81a875f5, 0x3a86f0be14c1986c0d41301d02c054088c69d, 0xff0be10c1f87c0e81b0340640c0080b69e, 0x7e09c340640c008066a3, 0x1fe1a42187c0f01b81001e0380680c014020038e6a7, 0x7f8691d41f03706a0cc150260480880780e01402003906af, 0x3fc3c8770be0fc1e87c0e41b0350680cc1802604a0840b01001e03405156c1, 0x3fc7b8ea1c41f03d06e0d81a83304c0941080f01a02803916c7, 0xe41481a02002856f9, 0xf20842101e0340600a012020038a71e, 0x1ee38c7407c0dc1a06726, 0x1d611c208e41c41f03c0720dc1b035068098128240440840700c0140240396734, 0x660843d06e0340386736, 0x1bc2f81e0340500901001c0289738, 0x3f4708ec1d41f03c0720dc1b0350680981200e018024039173b, 0x1ee38c3e06e038038673c, 0xff0f217c2587c0f41d83706c0d41a03304203c0700d014020039373d, 0x3fc7b8eb0f81e837068034038973e, 0x7f8e307e1b0340640580a0873f, 0x3fc2f83f04e0847b01e0280409741, 0x718790421f03701e0340600a012020038c743, 0x7f87d0be10c1f8e60dc1b0350680cc190c744, 0xfe1e43487c0540981101e038040a745, 0xff1c61e43785f07e0843e06c0d00880f014024040f747, 0xca1a83306008c1000f014024028a748, 0x3e8430421b83401e0340600a012020038c74a, 0x1fe3dc3c85f0f81e83706c0d41a03304a0840780e01a028039274b, 0xff0ce17c7506e0d81a83204c0941080f01a028038f74c, 0x1fe1f43b83f0423b0740780dc1a01101e034038e74e, 0x7f86f0be0fc7506c0d41983004a0840800f01a028041074f, 0x2101a02c048030021080f014024040b751, 0xff1c61f4378210f01a02102203c0680c014024040f752, 0x1cc378780300405753, 0x1f4328780300505754, 0x5f0cc190310600841007755, 0x718210f81e03701e0340600a012020038c756, 0xff0e619c2f84307e3803e06e0d81a8340400580780d0140240393757, 0x1f43c84301a02c0086e0d00800f014024040d758, 0x3fc798211d01a8330620840880f018028040d759, 0x7f87d0de10c108780440780c014024040c75a, 0xff0f21942f83f0f41c03706c0d41983104203c0700d014020039375b, 0x1fe1942f83f0d4198310600840780d014024028e75c, 0x7f87d0f21a42f84307e0847106e0440780d014020039075d]
private def patchWords1_1 : List Nat := [0x1542789a0740d01701a028038975e, 0x7f87f0de1a42f83f0421e81101e028040c75f, 0x7f8690423883e0780dc1201101e0380680c0140200390760, 0x1087c0f01c83706c0d41a02002c0540700c0120200390761, 0x430420340580900e0140087c0f01b8b762, 0xa63d8780e61c01006763, 0x3a85f0860fc730e00f81e03b06c0d41a0300400580a80f0180280494764, 0x2f84307e1b0340640580a08765, 0xbe1143e06a0cc1706766, 0x7e8f71d22dc5005c0901008767, 0x3fc3f86f0d20843e0780440780e018028040d768, 0x7f0ce17c2183f0d00b01401e028048b769, 0x1c43789a0740c01701a020038976a, 0x7f8ed08c1082001e034050876b, 0x58051742c01d030054090876c, 0x7f85f1d4390360680c81282101e034050c76d, 0xff0e617c218e81cc3803e06e0d81a834066080070f76e, 0x3e86f0c61d03604c028040876f, 0xf21d43501c0200286770, 0xff1ee3947307c0d41987771, 0xfd1f41f03d0760e81b80e01a028038b772, 0x7f87f0f21842f84307e3987007c0dc1b0350680cc1001501c0340600a0120200398773, 0x3fc7386c0d01302401e0340509774, 0x3fc3c8670be10c1f8210f81b83606a0d00780d0140240391775, 0x7f87f0f21842f84307e0847307c0dc1b0350680cc0700d0140200394776, 0x7f87f0da3887006e0d01202001e034038c777, 0x7b0f21dc3186e0d81a8340660840881001e0340600a0120200393778, 0x4f85f09611c2182a04c0888779, 0x16c2987a0e81c81a01a028048977a, 0x3f42e87c0e81a030028040050977b, 0x3f4740e00e81b034060098120977c, 0x3fc3c85f0861041f8e61c01f03706c0d41a0330600400700d014020039577d, 0xa61043d06e034038677e, 0xa20c43906c0d41a0260480580a8a77f, 0x1de17c1f8e60ec1a833060094080a780, 0x1fa3b43d0740340506781, 0xbe0340381e0340500901001c028a782, 0x7f8ec0d81a83404c0941208783, 0x1e63c4390700d81a83402c0540a0a784, 0x3fc7507c0e41b0350660981282101e034050d785, 0x1e63843d06e0340386786, 0x3f03e0720e01b80e0120200389787, 0x1fe3a47306a0cc1886788, 0x3586503c0504789, 0x6f0c61e03604c030040778a, 0xf210c0680b01201c028010dc080a78b, 0xff0f21a42f84307e1f03706c03c0700d014020038f78c, 0x9b0f61dc3386104c080778d, 0xff1d41b0350660c41302501e034050b78e, 0x5f07e1d833060080080778f, 0x2a84f13c2680f01a0280388790, 0x1f43c8431c01b83606a0d01981001e0340600a0120200391791, 0x7f85f07e084730660c01188792, 0x17c258680c81805793, 0x7f8e70d81a03201e0340508794, 0x7d0ee17c2183f0d81a8340660580a8b795, 0x980700c8170180240387796, 0xda18c3701e0380386797, 0x3fc3e85f0860fc730780dc1b035068030050d798, 0x1fa3dc748a00b81502804808c100a799, 0x27c3f8610be11c21826044080979a, 0xff0fe1f42f84307e1e03706c0d00800f01a030050f79b, 0x770d21942086e0d81a82604a034038b79c, 0x1fe1a42f84307e3983e0780dc1b0350660c40700d018028039279d, 0xee1a4328270d81a83102c054088a79e, 0xff07e3987107a0f01a8330640c4088b79f, 0x1fe1a42187c0f01b83601e0380680c014020038e7a0, 0xee1a41f8780d81a8330640540880e01a024028e7a1, 0x7f86f0be0fc750720d81a8340660941081001e03405107a2, 0x3fc750e60d81a83306209812897a3, 0x1a43381e03404057a4, 0x1bc3587803005057a5, 0x7a0e41a83306205408877a6, 0x7f85f07e0ac3606a0cc1882601e034050c7a7, 0x9f0be12c2384307e0a877a8, 0x7f85f07e0ac7306a0cc11887a9, 0x3fc3385f1d41f03706c0d41a03204a0840780e01a02803917aa, 0xff0f219c2f83f0f81b83606a0d01902504203c0700d01402003937ab, 0x3fc7b8670be154750e60dc1b0350640941080f01a02803917ac, 0x298510e41c03606a0580a887ad, 0x1d61e03706c0d41a03304c0941081001e0340600a01202003927ae, 0xff0f219c3185f07e1b83606a0d01902504203c0700d01402003937af, 0x7a8ee0f81e03701c03003887b0, 0x7f8e80d81a03004c09010087b1, 0xff0f21dc2f83f0f81e83706c0d41a0330600981282102a0400780d01402003977b2, 0x3fc758680c818057b3, 0x7f8ed0be398720e008410087b4, 0xff0be3983e07a0e41b83606a0d01982604a0840780e01a02803937b5, 0x3987007c0dc1182104003803897b6, 0x3f47d87c0f41b81701c03403897b7, 0x1e43b80b0121f03706c0d41a0330620941081001e0340600a01202003957b8, 0xbe1e83606a0d019832062094108a7b9, 0x3fc2f83f1d83a83d0720dc1b0350660c41082002a03403917ba, 0x1ee3cc3d06e03403867bb, 0x3fc760e40d81a03206208810897bc, 0x7f85f07e1e83806e0d81a8330620941080f01a02803907bd, 0x1fe1fc3c8690ca17c1f8660c0120220420800a81001e03804127be, 0x7b0e617c1f86608008077bf, 0xff0be3a83e06c0d41a03304c0941082001e034050f7c0, 0xbe11c360680c813067c1, 0xff0ce17c1f8ea0f01b83606a0d01902504203c0700d01802803937c2, 0x1a82f01e0340500901001c02897c3, 0x768670be1542083f1c83883e0780dc1b0350680c81282102c03803947c4, 0x1542587c0f01b83404803003897c5, 0x1fe3f47685408410067c6, 0x1bc2f84707e1e83906c0d41a03304a084080d7c7, 0x7f86f0be11c1f86c0d41a0330600981281001e03405107c8, 0xff1ee3ac3c85f07e0c4450841042003d0720e01b0350680cc128230420800800f01a028041b7c9, 0x3fc4f85f07e3983606a0d01903004a084080d7ca, 0x1fe27c2f83f1d43983906c0d41a03204a084080e7cb, 0xff07e1b02601802003077cc, 0xde1f83a01e02804867cd, 0x390623d87601802003077ce, 0x7e0dc0780e01a03003877cf, 0x3f86d0be10c1f81802003087d0, 0xbe0fc108660c418021018020030a7d1, 0x3fc3784303c0680c01402003097d2, 0xb01201c028010d803077d3, 0x3dc308ea0f81a80e01a02402897d4, 0x4f85f08e0fc4508205408887d5]
private def patchWords1_2 : List Nat := [0x3ac2f8430dc1b0350680cc1001001e0340600a01202003917d6, 0xf21a43501a02002867d7, 0x3fc4f87f0d617c2183f0d808097d8, 0x7d83b1d41f03502a03802887d9, 0xff0be11c1f8ea0d4198310480880a8b7da, 0x3f86d07e1a03206004408087db, 0x1ee3947501c02402867dc, 0x3fc750e20d41983206208810897dd, 0x3fc3f86d0be0fc370680c81201101e034038d7de, 0xeb0f61a4308410dc1b03504c094038b7df, 0x6f0f81a80e01202002877e0, 0x590a01280e01a02002877e1, 0x3fc7089f0be1142182404408097e2, 0x2f8e61c8388330640c410887e3, 0xf71d63f80f01a02403877e4, 0xfe1f40780d01402003877e5, 0x1f83a83c0760d81280e01a024028a7e6, 0x1fe38c3606809812067e7, 0x3fc7185f0820fc360680c818097e8, 0x7d0ca12c3c06c09805077e9, 0x3e8770d20843c06a0cc0a81101e028040c7ea, 0x7f05e03c0680a01202003887eb, 0xf71e03a80e01a02002877ec, 0xf71f03983c06e0cc18877ed, 0x3f8670be10c1f8680c00a01201e028048c7ee, 0x6d0fc1b80f01c03403877ef, 0x19c3f06e03c0700d01402003897f0, 0x7f87f0da17c2183f0dc1a03201e034038c7f1, 0x7483b0620a47501a02002887f2, 0xfa1943c06c0980700d014020028a7f3, 0x1e8351d03803e0740d018087f4, 0xf21a8300540901000e01a020028a7f5, 0x7a83d06a0c47501c02002887f6, 0x2f8760d01983206009010087f7, 0xff0be1a8340640c002877f8, 0x1fc3685f0861041f8680c818097f9, 0x1fe1741a86a0bc0780e014020028a7fa, 0x2f84307e1e83906a0cc1903106003c050c7fb, 0x3fc7b0ea1c81b0340640c0160260460880780d01402002917fc, 0x3e8650d40d00e01402402887fd, 0x3e43b8ea0f81a80e01a02402897fe, 0xef1f83a80e01202002877ff, 0xf71de1dc750740380680a012020028b800]
private def patchWords1 : List Nat := patchWords1_0 ++ patchWords1_1 ++ patchWords1_2
private def patch1 : Patch := patchWords1.map (unpackEntry 12 11)
private def chunkGoal1 : Prop :=
  ∀ (v : Nat → Bool), tree1.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch1, CheckpointKernel.validCl v e.2

private def chunkCheck1 (trace : List Nat) : Bool :=
  checkChunk 12 4095 93 768 tree1
    (CheckpointKernel.BitStream.mk 0 0 trace) patch1

theorem chunkSound1 {trace} (h : chunkCheck1 trace = true) : chunkGoal1 :=
  fun _ => checkChunk_all h

private def tree2 : Clauses := applyPatch tree1 patch1
private def patchWords2_0 : List Nat := [0x2c3501e02404050b3, 0x786a03c0600a01202000080b6, 0xbc0800f01402000060b8, 0x3fc2f83f04e1980f01402001890c4, 0x1781f01e02804050c5, 0x3fc3f85f0860fc350660c40981001e034050d0c9, 0xde1c8340580981100e014024020a0d2, 0x32380b00f92840db, 0x790fc1e80f01a028040711a, 0xff1ce0b00c0100180107128, 0x161a80f0140240386129, 0x1b43381e034050512b, 0xb21441601802003061bc, 0x3dc7981a01c01051c3, 0x17c268660c418051c8, 0x790c6124350660a4128230420380680c014024008f1ca, 0x7f85f0d81a8330620941082001e034050c1e1, 0x1fe17c1f8210c00006202, 0xaa0d43e06e0d41982504605c098a204, 0x3fc7585f1cc1b0340640841009205, 0x800a01000c000520d, 0x3fc7486a0cc188520e, 0xbe14c2381a0200106214, 0xbe1c8350660c41282101a020010a243, 0xee1cc3701a01c0106246, 0xfe0bc0780c0140240387256, 0xee18c3701c01c0206259, 0x1fc3e8790e6194318610280409262, 0x17c2486a0cc1885266, 0x1a8311fc0780c0140240408274, 0xb21441f01e030040627b, 0x790e41a00e0140240207294, 0xf71fc0780c0140240387308, 0x3907c0b80f01c0340387309, 0x6f0b20fc350660c41482102e04c0881001801c010f31b, 0x3a0680c00b0100180200308322, 0x720c426018020030634f, 0x1fe0fc1186a0cc188240440800b00c010018010e395, 0xbe1742a84f0820840f01c028038a399, 0x7f85f07e08c350660c4130240440800a8c39d, 0x390623f87b01e030040739e, 0x1cc3786c02003053a4, 0x3186e0cc0700c01401c01883a9, 0xf61d83604c0901000e014010000a3b2, 0x7f87f0da17c1f8ea0ec1a8330620c0120c3b3, 0x1fe3b4230420800b00c010018010a3b4, 0x1fe3b47300600400063b6, 0x3fc2f8ea0d81a82601e03005009006004000d3c1, 0xf71d01e8370640c40700d01201c020b41b, 0x5f0921a83306203c060741c, 0xce1e03b0180280406436, 0x7f8ed03c0680a0060040008439, 0x5f07e1e83906a0cc1903106003c050b4ad, 0xbe3a87306c0d41a033064098120a4c9, 0x7b87d0d81a02d04c0901100d018028020c4d3, 0x1fe17c1f8760c000064db, 0x5f07e1e83906a0cc1903106003c050b4f3, 0xeb1fc1780f01a0240387503, 0xde18c2f86c0d41980f018028018a533, 0xa211c240140240206541, 0x3c428833062160240180240209553, 0xdc1983101c0340600a00e00c008a565, 0xe219c31014024008658c, 0x17c238760e01b024014024020959d, 0x378630be11c36014024020859e, 0x1b43081e034038559f, 0x821782e01e02403865a1, 0x1ea3b47f01e03803865a4, 0x1541a8760e004055a5, 0x2f84d00c00045a6, 0x1c43381402402055a7, 0x17c2386c0d019055a9, 0x278350660bc2401402402085ab, 0x5f09a1200e01401000075b0, 0x7e1e03b06c0cc0e065de, 0x7e1d83806c0c00c065f4, 0xe21bc3101402400865fe, 0xde18c2f86c0c01406607, 0x590901000e014010000766b, 0x7f83f1cc1983102600c008866c, 0x3a87e0e41880f018024008866d, 0x1a83101a3d8730e00200008697, 0x1b4370680c00700a00e0100009699, 0x1001001402000056a1, 0xbe3d8780ec1c014066a5, 0x788390660c42c05203004886a6, 0x5f0b21243806c0d413076af, 0xbe1d83806c0c014066c1, 0xff1f83c03e0700d418076c7, 0xff1da17c1f8ea1cc1b0340640940a0b6da, 0x7b0ce17c2e8510861d8360640900700a012010000f6dc, 0x3fc7b8f00f81e83806a0c818096f1, 0xff1cc388350660c418076f2, 0xf71e23bc740140240207721, 0x6f0c617c2586c0900780a012010000b723, 0x1fe3dc7487a0d41886728, 0x1fe3dc7507a0e41a83101c01c020a72b, 0x1fe17c1f8290d00206733, 0x378630a01304734, 0x17c760e81c81602601e0300189739, 0xbe12c3c06c0c81200e014010000a73b, 0x3ec7987e0f41c81f01e034048973d, 0x3fc718e10be1141f8640c4180973e, 0x6a0c4200140200006741, 0x16c2987e0f41c81f01e0340489743, 0x1fe3dc7181c01c0206744, 0x1f03b0720720d81a00e014024020a747, 0x7a8eb0be10c1f87a0e41a833062028000c74b, 0x7f85f0aa1b03501e03005009006004000c74c, 0x3f0ec1a0330640c0080774e, 0x7a8411dc3b07404c0900700a01201c020c74f, 0x1b43181e0380385751, 0x1e239c740140240206757, 0x7e0a4350660c40a86758, 0xff1ee3ac3706801c0207759, 0x1b43181e038038575a, 0xff1f23a47507a0d4188775f, 0x6f0d81a02c04c0880700a012010000b760, 0x6f0b21e03b0180280407780, 0x13c200140200005788]
private def patchWords2_1 : List Nat := [0x1e8350a41200e0140240208791, 0x1cc3786604c08057a0, 0x3986f02000047ab, 0x7a0e41a83306209410877c4, 0x1b82f01e0340500901001c02897fc, 0x340380303c0680a0120200289801]
private def patchWords2 : List Nat := patchWords2_0 ++ patchWords2_1
private def patch2 : Patch := patchWords2.map (unpackEntry 12 11)
private def chunkGoal2 : Prop :=
  ∀ (v : Nat → Bool), tree2.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch2, CheckpointKernel.validCl v e.2

private def chunkCheck2 (trace : List Nat) : Bool :=
  checkChunk 12 4095 93 768 tree2
    (CheckpointKernel.BitStream.mk 0 0 trace) patch2

theorem chunkSound2 {trace} (h : chunkCheck2 trace = true) : chunkGoal2 :=
  fun _ => checkChunk_all h

private def tree3 : Clauses := applyPatch tree2 patch2
private def patchWords3_0 : List Nat := [0x9a0b42016, 0x3a06c2022, 0x9a0b420b5, 0x890d219c1502601401870bc, 0x3b06608c1001601a01c03080c0, 0x11e2181502601401860c3, 0x790ea1340a876034018712a, 0xee17c268660c01706137, 0x2681d02a068413e, 0x6a0b40e018014018614a, 0x2684103a0504159, 0x268150ec1880d018020010815a, 0x1ee3f83f07a034048615b, 0x1dc3981a01c010515c, 0xea19c36010018010615d, 0x2c84d03a1b83405e0280308172, 0x5f0f41a8320620b410871b2, 0x740380307c05051c5, 0xff0da17c3504c03c05009008004000b1ca, 0x1d239c7d0ec0e01b034064034050a1cd, 0xff1c61300e00e01802071d2, 0x4d02a1e03b0660a001871d9, 0x7b8e60b81182101c00c00881dd, 0x5f0161b03501e02804871e1, 0xce1d8300540a010061f6, 0x7c1220, 0x1f43681a028008522c, 0x5f0160243501e0280487233, 0x1fe3a43e0660380680c01400c008a245, 0x19e8510621781301a0240188264, 0x5f09a1f0370660280007288, 0x18829030018428b, 0x1c8311d83900c0100180108291, 0xe41885e030040529e, 0x7683f05a1f03906a09c1180d01401c018c2a6, 0x1361ec3b86704c01862c8, 0x2d0600a80e01a02002872e1, 0x1dc3e06a0b41280e01a02402892ec, 0x1fe0fc118f20e41a831048088100a2f5, 0xf41c40680a012004000730b, 0x9a1782d01a028038631b, 0x3f83d05a0940a8071fc3f0370640b81382301c024041038a, 0x1a43d06c0c80680c010018010938b, 0x1ac4d0680c81801d0340500800d014014020d390, 0x1bc3586505a0d05391, 0x1ee38c1f86c0d019016028038038a395, 0x3f07706c0d01900e01a01c0189398, 0x1542681c01c01853af, 0x3fc7485f0923a853b2, 0xff0be1b03501e03005009006004000b3c1, 0x9a1d0390620bc1500e01a020038a408, 0x1d0bc150340a, 0x1da17c3606a03c05009008004000a4a4, 0x39c2f8470981200f01402402094ab, 0x2e8550fc1f01f01e03805084c9, 0x7f8eb0841000e00800400084d3, 0x1fa3d47604c0901000e014010000a50d, 0x1ea17c760ea1d03983e06a0cc130a533, 0x3dc3c87509a1c03606a0d01900e01a01c018d542, 0x770e618c770e81c81b87553, 0x7b8f00b81400e01a0200108562, 0x3f82f05a0340485563, 0x1bc3681400400055a2, 0x1342181c03403855db, 0x1342081c03403855dc, 0x3384d02a02c45f7, 0x128380300184602, 0xea1b43e01c01c0186604, 0x1ee3bc338610b20e4188fa1d83a83606a034038e605, 0x1de3b4710540841006606, 0x4d0f81e83806a0a01287608, 0x1fc388671e43b0750760a81009609, 0xef0fe19c268e20ec0a00e01a01c018b60a, 0x1e43a81902a070560b, 0xec1c81e03806c0d0190760c, 0x7b84d1dc1e03806c0d01900e01a01c018c60d, 0x3b47106c0d01902d0540841000e01a01c018d60e, 0x48fa1e83882f01a030050860f, 0x160247d0f41c83883906c0d01782601c034038e610, 0x7e8f70123b83e06e0d01780e01a01c028c611, 0xa6144770e601c0186612, 0xb41082e0340385613, 0x5a0f81701c0340386614, 0x6f0e81c82a0520840507615, 0xee1ac3e03c05c0a06616, 0x640c00a0120220400407624, 0xda19c3283e0380506627, 0x1e43a81c020028562f, 0x7d0c8180220420800007632, 0x1a43388e05c0a01300e0100189633, 0x9a0700a00e00c0006634, 0xff1f83800e00800c0007635, 0x5f08e1b0320580a01307636, 0x6d0ca06c3301c0280387637, 0x190f81a8330600380187638, 0x1e83a0720d01802a0480340509639, 0x1901601f9a06a038040763a, 0x3f0e81a031060068080763b, 0x7e0ec3a0720d41a0330620c00d0a63c, 0x3f0760843906c0d40b0763d, 0x3dc7787a0e41b835062034038963e, 0xe71e83883d0740e4188763f, 0x44038740e41a05640, 0x778eb1d238c4641, 0x1de3ac3c8710361e86642, 0x758e11ec0604643, 0x7f8eb1ce0fc350660140188644, 0x1dc3181c01c0205645, 0x1de3ac3a0680c41806646, 0x1cd40d8150380605647, 0xa85e0b81381f03c0380488648, 0x6b0ca1783649, 0x8fc0c8110340085659, 0x7e8f51d639c1a87c0d4198866d, 0xf71e83c83a0720d01887675, 0x3dc7580e0100105676, 0x17c1f8760cc0185677, 0x358690ec0604678, 0x1b02a02c3679, 0x1da3c83f0740e411821040038038a67a]
private def patchWords3_1 : List Nat := [0x1540a807098060567b, 0x1ee3d47581801c0106682, 0x7b8f20e81c83606a0d01880e01801c010c684, 0x3dc3b8690ce1900e01a01c0109687, 0x740e41882d0440840680800e018010b6ab, 0x770ea1ac3203805c09076b4, 0xfd1da1502104003403876b5, 0xf71e43a83e0720d418876b8, 0x770ca0540786a03803076c8, 0x7b8eb0f81c83401a01c01086d3, 0x770ea1ac3201801c01076d8, 0x3a1780d01402003066dc, 0xff1ea3ac770e40f01b833010018010b6df, 0x1fc0f80d01402404066e2, 0xaa1343e06e03803866ec, 0x3d8671e43b03906c0d406086f4, 0x5a09c1e01c02404066fa, 0x1dc318fc1dc3a056fc, 0x154260180200305701, 0x3bc768540841005703, 0x1f63a40a8f61d80606706, 0x3b87a0b41382501a01c0288707, 0xee1ac310540841000d01801c010a708, 0xeb1ec1502001801c0107709, 0x1dc7b0f20d81882a0420800700d01801c010d70a, 0xfe0f41682502a01c7506e0c81702704603806809010018029270c, 0x3d47881801c018570f, 0x3b8731f03b8720640b41502501a028028c711, 0x3b4268150161505712, 0x770d63b87405e09c1207716, 0xd8260400704717, 0x298510780a80e012020028871a, 0x2a01c7b0ec058060671b, 0x5f09a3f0770e60280007723, 0x1ec3b0160180200306732, 0x1fe3cc7381a020010673b, 0xff1e61dc3384d1ec3b0360540380680c00e00c010f749, 0x17c2c84b028000574c, 0x1fa3b47f01e0340506752, 0x450a41200e0140240207756, 0xd219c7f0fa03c068675b, 0x3ac748fe03c060575d, 0x1e63bc7385d0b20cc0e01801c018a760, 0xbe11c760e81c81306761, 0x1fc3d00f01a0280486762, 0x1fa3d4760580981106764, 0x17c248ea1cc3885767, 0x17c238700d8190260140240209768, 0x17c2784b0280005769, 0x1fe3ac2f8471d8130676e, 0x144278140240085773, 0xee1d4338f01d83a83601801c010a775, 0x450901000e0140100007776, 0x1cc3786504c0805777, 0x1d619c7f0ec0d80780d018028048a778, 0x3a00c2f01a028040677d, 0x54078700d81a8577f, 0xde0fc0e8150e01b03506604c088a785, 0x2f03e0300404787, 0x1ee3ac2f87a0d41682001a024028a78b, 0xea1941e026038018678c, 0xca0f81e0260380186795, 0xde184390120180286796, 0xca17c268620c01506797, 0x790e21843105a0a81087798, 0x2a04c07e3c038030679b, 0x1647e0780ec1b02e04e0940700d012020028d79c, 0x4908e3e8780ea0b4060779d, 0xff1e63943b8111f43d8730740b4150210400380680c00e00c011379e, 0xfa1dc3203a048088679f, 0x770b23d8780e61c01d039054084100b7a1, 0x1dc3787c0680c81101c02002897a2, 0x1e23b4738fc03804867aa, 0xf71de3f00e01202002877ac, 0x3dc7281c02402857ae, 0x798ef1ce1ec3b8590a23b0740e40e81c8360540800b00e01801c01947af, 0x3dc3385502a02c57b2, 0x5f0b41400d01001401077b5, 0x7e8f71e219c2f81501a02c7a0740e41a02e05009401907b7, 0x3fc768660c418057b8, 0x1fa3b47105a0a810867b9, 0x3a8670b81400e01a02001087ba, 0x1fe3ac3f86b0c817867bd, 0x1ee3d42804c0940700c00e00c010a7be, 0xce18c238580a01300e01a030038a7c0, 0x1ee19c238f41e41d0390620981100e01a01c018e7c2, 0x1d43385009811057c5, 0x2c03803001847c7, 0x1542581801c01057c8, 0x2a85103001847c9, 0xf90da19c2f85509e11c1c8f60e81c83104a0900700d01801c01937ca, 0x1f23847b06c0d41302501a030038a7cb]
private def patchWords3 : List Nat := patchWords3_0 ++ patchWords3_1
private def patch3 : Patch := patchWords3.map (unpackEntry 12 11)
private def chunkGoal3 : Prop :=
  ∀ (v : Nat → Bool), tree3.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch3, CheckpointKernel.validCl v e.2

private def chunkCheck3 (trace : List Nat) : Bool :=
  checkChunk 12 4095 93 768 tree3
    (CheckpointKernel.BitStream.mk 0 0 trace) patch3

theorem chunkSound3 {trace} (h : chunkCheck3 trace = true) : chunkGoal3 :=
  fun _ => checkChunk_all h

private def tree4 : Clauses := applyPatch tree3 patch3
private def patchWords4_0 : List Nat := [0x9a3b0750e60e01b035038030018a005, 0x2a02c200e, 0x2a02c201a, 0x7502a1e83101801c010701b, 0x7502a03c038680c00607035, 0x586a02404040b3, 0x1781001402000050b8, 0x7f85f07e09c3301402001880c4, 0x2f03e02804040c5, 0x9e0340600a01202003870c8, 0x7f87f0be10c1f86a0cc18813020034050c0c9, 0x2784b01802804050ca, 0x1d1dc1b830d1, 0x7502a1e83101a03003870db, 0xff1d21d03403402802070dc, 0xf21f83d01a028040611a, 0x1da1340e01a01c0186123, 0x2c350140240385129, 0x36867034050412b, 0x2a181d022034412f, 0x1d43881801c0185131, 0x1e43a8760cc1301601c01c0189133, 0x1fe1b42f86a09805009008004000a1ca, 0x1b82501a0300500901001c03091ce, 0xbe02c3606a02804861e1, 0xea1543806c0d41300e018014018a206, 0x17e1fc358670941186208, 0x1ee3a43d06a034028620f, 0x1b43386e0340385210, 0xff0ce17c1f8ec0dc1b0250420580a00d014024038f211, 0x690c61783215, 0x3947f0f20f81c8350460280189217, 0x2785e0280404218, 0x7e8e71fc3b80d0140200388219, 0x490f41a80d018014018721a, 0x1d02a018321c, 0x3fc73827028040521d, 0x3ec748151d8060521e, 0x768e10340384225, 0xfc1b81f0140200386226, 0x1d1d83a02804c0900607228, 0xbe02c0486a0280486233, 0x54038780ec060523b, 0x17c068070340500901001c028923d, 0x3d07007a0d415024040034028924e, 0x1fe1a47706e0c00680a00e00c000a251, 0x1fe1ac2f86e0340500901001c028a252, 0x3386e0c8130240440340388254, 0x7d8f61d43980e0180140188267, 0x4b092060326c, 0xfe1e0350660c41300c010018028a270, 0x350623f80c0140240407274, 0x7f0ee0f81a03001a0300388276, 0x9e12c3a0680c00606279, 0x7b0ce1847e0f21d41b83601801c030b27a, 0x1642883e030040527b, 0xf81d02e034038529f, 0xf81e02e03803852a0, 0x3e06004032a1, 0xf81e03203804852a2, 0x3e06805032a3, 0x3e07006032a4, 0xb41387a0e81880e01a03003892af, 0x1782d04e03403852c9, 0x1782e04e03803852ca, 0x5e0a004032cb, 0x1782e05203804852cd, 0x5e0a805032ce, 0x5e0b006032cf, 0x3dc728680c81802e01c01401892d9, 0xf41e43b03a0720d01882c050098060b2da, 0x1687c0f41e0370680cc1900e01a0300480800c01401102f7, 0x1f83c06e03003852f8, 0x1f83d06e03403852f9, 0x1f83e06e03803852fa, 0x3f0760e004042fb, 0x1f83d07003404052fc, 0x1f83e07003804052fd, 0x1f83a07202804852fe, 0x1f83c07203004852ff, 0x1f83e0720380485300, 0x3f0760e80504301, 0x1f83d0740340505302, 0x3f0780ec0604303, 0x720f81701c0340386309, 0x520e81801a020028630c, 0x2784d08e034038531c, 0x2784e08e038038531d, 0x4f096120040431e, 0x2784d090034040531f, 0x2784e0900380405320, 0x2784e0920380485323, 0x4f0961280504324, 0x2784d0940340505325, 0x4f09812c0604326, 0x3f87c0ee0300385351, 0x3f87d0ee0340385352, 0x3f87e0ee0380385353, 0x7f0f61e00404354, 0x7f0f00380404355, 0x1e239c3a0680a81206356, 0x3f87c0f20300485358, 0x3f87e0f20380485359, 0x7f0f61e8050435a, 0x3f87d0f4034050535b, 0x7f0f81ec060435c, 0x17c2e85509e1041081c0280389399, 0x2f8430340500901001c028839a, 0x720c47f0f6030040639e, 0x118210340600a01202003883a2, 0x6c0d01902c04c03001873ac, 0xff01e1a82601c01401873c1, 0xeb1d206033cb, 0x7c8f10f01c03606405809083cc, 0xf71e23bc2681d1c41500c01401c018b3cf, 0x7385f08e3b8740e403403883d1, 0x1383e02804043d2, 0x1d43681c01c01853d7, 0xff1da198310600340507417, 0xbe124350660c4060641c]
private def patchWords4_1 : List Nat := [0x1d40a8ec1d01f83e07a0ec1a80e01a030018d41f, 0x1fe1642a86c0340600a006004000a439, 0x9e12c7a0e81c0060643a, 0x750e61c41d034054028020843b, 0x268f61e83800e01a01c0188440, 0x758e51fc0504441, 0x1ca3f87b0460280186445, 0x3b42f86c0d40500900800400094a4, 0x7385f08e1302401402402084ab, 0xbe0fc3d0720d4198320620c0050a4ad, 0x770d217c2486e03403874b1, 0x5d0aa1f83e03e03805074c9, 0x3fc2f8e81c81a8330620c012824042034050d4cd, 0x1f83703e05c03854d6, 0x1f83903e06404854dd, 0x7e0ec0f834e1, 0x1f83d03e07406854e2, 0x1f83e03e07807054e3, 0xf31c4380330640c418074ec, 0x7d0ee2181e02603801874f0, 0xbe0fc3d0720d4198320620c0050a4f3, 0x2784703e05c03854ff, 0x690c60403502, 0x1d63f82f01a0240386503, 0x1f4368e61c43803a0600340509505, 0x2784903e0640485506, 0x9e12c0f8350a, 0x2784d03e074068550b, 0x2784e03e078070550c, 0x1f83705e09c038552e, 0x1f83905e0a40485535, 0x7e0ec1783539, 0x1f83d05e0b4068553a, 0x1f83e05e0b8070553b, 0x3f87705e09c038555f, 0x3f87905e0a40485566, 0xfe1ec178356a, 0x3f87d05e0b4068556b, 0x3f87e05e0b8070556c, 0x3f87707e0dc0385591, 0x3f87907e0e40485597, 0x3f87a07e0e80505599, 0x3f87c07e0f0060559a, 0x3f87d07e0f4068559b, 0x3f87e07e0f8070559c, 0x36861034038459f, 0x1042f05c02403855a1, 0x3d4768fe03803855a4, 0xda0b43d0660c40700d01801c018a5aa, 0x1d43385308e13055ad, 0x3e4788590960e43806c0d40b095b6, 0x1d23d8340640c01702301c014018a5df, 0x2a84d01a02c7a0e603001885e2, 0xfe0fc17835f3, 0xf11de134058e20a801875f7, 0x27c06025ff, 0x6d09a1880e01a01c0187600, 0x1d60fc1c82b1ec0606604, 0x750dc1980e01801c0187608, 0x1342185e038038560a, 0xf71da1dc168f40f81d0350680cc1381301a01c010f610, 0x4780482617, 0x47a0742618, 0x23d47c0703619, 0x6740702625, 0x68a04c262e, 0x8700102630, 0xf21d43301c014018663e, 0x2d8590960e43d06a0340288641, 0x3bc7f0ea0f41a83105e0b80709643, 0x1fe3e47587a0d415024040034028a647, 0xa6c008264b, 0xee1a4338740340506658, 0x6f0d61340d014018018765a, 0xc68040265b, 0xc720642660, 0x6b0c21b01c02c0480507661, 0x12c1f8390560605665, 0xd23e8790ec0ec1982601a030018a667, 0x1fc3b80e01a0300386668, 0xee18c3301c01c0186669, 0x6b0d80b014024030050766a, 0xfd1dc3900d01801c010766e, 0x4704e1d83806c0980b0766f, 0x3e87107a0e81a83101801c0109670, 0x258740d01802401801c0108671, 0xf71e43b02904c0941207672, 0xfb1ee3b47a0740d01807673, 0x4b1ec3d07001801c0107674, 0x6b0d20603678, 0x3686a0380680a00a00c0088679, 0x1fe3dc7287c0d4198667b, 0xe64000267c, 0x3681c034050070060040008682, 0x1fe3dc7287c0d41986687, 0x5b0f81982301c030018768d, 0x5f0b613c20821034038768f, 0x288470e81c8340540300188692, 0x17c2a84704e0505693, 0x1d01a0603694, 0x6d0be0543e0680c01182002c030018b696, 0x1642a83e03005056a2, 0x17c2c84b02a1a03004003001896a4, 0x2f8010f81d0340640c01502001c0340600800c01401106a6, 0x3fc348430f81e0370200380680c014020038d6a7, 0x798f61e01402604003403886a8, 0x1d01a01c36aa, 0x2485803001846ad, 0x17c2c84104206056b0, 0x3ec7f05e0b807056b9, 0x3a03c26bd, 0x1a43386e03403856c0, 0x1f63ac708ee03003866c2, 0x5f0921a83306208c06076c5, 0x1d02202436c6, 0x1640a80f0021281601c03406096c7, 0x3a4738ee03403856c9, 0x768e703405046ca, 0x8b0fe1dc3585509605076d1, 0x740a81a01802856d2]
private def patchWords4_2 : List Nat := [0xc738e826d7, 0x3705e09c1202300e01001886de, 0x2c84a07c0700d01802002886eb, 0x1e63a47385e03403866f6, 0x3a47b05e08c01856f7, 0x6b0d21783700, 0x1f42f8150d0180230400300189706, 0x590921280e01a020028770a, 0x7d0da17c340600a81007712, 0x268580300184718, 0x2b04a0503719, 0x13825028040471c, 0x1f018028040471d, 0x1e4108420340600a012020038971e, 0x33865028048471f, 0x1687a0f01901201c0340600900c014010c722, 0x7d8f71fc0484724, 0x6a0c47f0f6028040672a, 0xd41885e028040572c, 0x3f87b018028040572d, 0xfe0340600a012020038772e, 0x2f018028040472f, 0x3785f0340500901001c0288738, 0x2f8ec1d03902c04c0300188739, 0x7d8f30fc1e83903e034048873d, 0x1dc3281c024028573e, 0x2d8530fc1e83903e0340488743, 0x1fc3c8690f80a8130220380409745, 0x194350660c0118200140240289748, 0xc43e06e0cc0f81e0260380489749, 0x7d086084370680340600a012020038b74a, 0x7f8e71d01b0340640340508750, 0x368630380384751, 0x3f4768fe0340505752, 0x36863038038475a, 0x1a4338fe1f4068575b, 0x3fc3285f07e1a8330620c01080d014024028d75c, 0xce194340340640a0675d, 0xa61042201a01c0106760, 0x3f87a01a0280485762, 0xff1da11821040034050776b, 0xff0be3a87206c0d019025042034050b76d, 0x750de11c138760980b07771, 0x7f8e70d81a0260480340508774, 0x3a47f0f60300405775, 0x3ac338fe1d81b00d0180280489778, 0x17c068070340500901001c0289782, 0x4f87f0ca18c4d03a0680a81101a01c010c785, 0x6b0ca0503789, 0x1cc3381a020010578a, 0x1fe3a83606a0cc1882604a034050a78e, 0x5509e2784d01a0280387790, 0xff1ce1b0340640340507794, 0x3387c0e40c81601c024030879e, 0x198310e41b02601202003087a1, 0x19c1982c0380480800c01401097a3, 0x3486703404047a4, 0xff0be0fc1586c0d41983104c034050b7a7, 0x7b8f30660c47201a02001087b2, 0x768e71e81682a04203803887b7, 0x3dc7887f0623c83a0720cc1881901a020028d7be, 0x3d47681c01c01857c2, 0x3505e0340500901001c02887c3, 0x1e239c7a0740e41a067ca, 0xf61e01402604003403877cb, 0x770d219c3605009812877cd, 0xfc1b80e01a03003867cf, 0x1fe3f47c8f31e2394708770ce3a83606a098120e7d0, 0x3b47c0f603001857d1, 0x7f86f0860680c01402003087d2, 0x3a06c0d01902a04c0340600800e018010c7d6, 0xce3d83a0720a81400d018020018a7dd, 0xea1c43301801c01867de, 0xf11ec1f83d0740e41a02a01a030018b7e2, 0x1ee3ac7f01a02403867e4, 0x1fc3e80d01402003867e5, 0xf51da3f83e0720d40680c01001c010b7ea, 0xfe0bc0680a01202003877eb, 0x68070060680a01202002887ee, 0xda1f83701c03403867ef, 0x3387e0dc0700d01402003887f0, 0x768e303803847f1, 0x3705e0340500901001c02887f2, 0x3fc2e8350d41780e01402002897fa, 0x3d47581801c01057fb, 0x3e47485d0b20e43e0680c00809804, 0x4b0820603807, 0x288490300184808, 0x3fc73838030018580a, 0x1ee3a47a07a0e8188680c, 0xff1c60e4158740c41800e01a020038b80d, 0x1fa3dc7a07a0e8188680f, 0x390f81d0340600500807810, 0x1d23e07b0460300186811, 0xd81a0320380300186812, 0x19c7a0f21d01b0320500981109813, 0xea1ac3381801c0106814, 0xd61840e01a0300386815, 0x1d2124048f80300186816]
private def patchWords4 : List Nat := patchWords4_0 ++ patchWords4_1 ++ patchWords4_2
private def patch4 : Patch := patchWords4.map (unpackEntry 12 11)
private def chunkGoal4 : Prop :=
  ∀ (v : Nat → Bool), tree4.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch4, CheckpointKernel.validCl v e.2

private def chunkCheck4 (trace : List Nat) : Bool :=
  checkChunk 12 4095 93 768 tree4
    (CheckpointKernel.BitStream.mk 0 0 trace) patch4

theorem chunkSound4 {trace} (h : chunkCheck4 trace = true) : chunkGoal4 :=
  fun _ => checkChunk_all h

private def tree5 : Clauses := applyPatch tree4 patch4
private def patchWords5_0 : List Nat := [0x7b87f0da0c40e8e60340308006, 0x1d2074200f, 0x1d0280403021, 0xfe1b41881a020030602f, 0x19c0e862028030505a, 0x3d87601802003050b5, 0xf0d40600a01202000070b6, 0xd60d41886601c01860b7, 0x7a8f11fc1300e01a01c03080bb, 0x743101802803050c0, 0x4e89b05803040c6, 0x3d0761782701c03403870c7, 0x640581c02003050cc, 0x3ac2582b03a1a8330620a805090cd, 0x730de19c740e41c01a070cf, 0x490f41c03505a03001870d0, 0xee1bc790ea1c418860d4, 0x17c2480a00c00850d5, 0xfc168760cc18050d6, 0x2484703a1c0360680c813080d7, 0xee1bc3605209812860d8, 0xf60981180d01401801870d9, 0x670d81a829050098128711c, 0xaa12c7c0ee1c8110611e, 0x3bc7686e0d81a01400e0180209127, 0x1ac3086e0300385128, 0xfe1b41881a0180286136, 0x1340e8f61cc380513e, 0xbe11c2083f00c0006172, 0x92074730e20f01b832046014018a1a2, 0x22024350660c402861b9, 0xee1a47d0ea03402861c5, 0x478730de1b4358320580a881dc, 0x34368803831e3, 0x980f0cc1883002c03803081e5, 0x3bc2a84703a0647507609803091f9, 0x1ec3688a0740b01501a01802891fa, 0x7f8f71da1dc3581d0fc1b81f014018028c1fb, 0xaa12c3c06e0c811061fc, 0xef1c2074750520981287201, 0x5509e1f83703e0280387203, 0x3ec7687a0d81a81501a0180289207, 0x3b43681d0320005208, 0x4b08a0743212, 0xf71f03883c0720c8188721c, 0x660c4180160180200307220, 0xe60747506a0cc0186228, 0x3f87b03e0280405229, 0xf70f41b8320620380680900e014020b242, 0x1fc3b82f0140200386246, 0x3fc1f82d0d8030524b, 0x3fc1f8ec1d01b0340640580a0924f, 0x3a1b0310460280306250, 0x16c2c8fc1d03805253, 0x7e8fb0300304255, 0x1fc1780c0140240386256, 0x1cc3781a020030525c, 0x1a21fc368190260442f0580a4130a278, 0x2c0180180184279, 0x770c63f0790e80e4040727a, 0x6f0f41a80d01001400872db, 0xfd1da1983106003405072e3, 0x7d8e70be0fc340640c01180d00a00c008c2f5, 0x1ee3f80c0140240386308, 0x750ce2581a026028018730a, 0xf20d0198320620c017829012018028b30e, 0xfc158680c81805316, 0x268660c41800e01a0280388317, 0x1a40e87a0e81a8330620c017827046028028d324, 0x2a8510920c43a0680280208345, 0x7d8f51da1f4168740340508350, 0x1da1b40e8fc0f80506354, 0x1fe3ac2f84b03a120638d, 0x2f85308e3b8740e41c012083a4, 0x1542287c0d419853b0, 0xf71de3803e0680cc19031060034050b3b1, 0x2f83f1d41a83302601401883bc, 0x1d63982704601c01863bd, 0x7d8f91ea1f41c87403405083bf, 0x1602b01802c05409063c4, 0x7d8f308c01843c6, 0x7e0a41100a00c00863c7, 0xde1ac2a87002804063c9, 0x7f8ed1d40680a00a00c00883ca, 0x7a0d41903103a04405073cc, 0xaa1d83a07002804063cd, 0x3ec748e603001853cf, 0xfb1c216c2487a0e81a030034034050b40f, 0x1ee3bc790720d41886410, 0x758e10300384411, 0x780e01b0340640580907412, 0xda1340e8190d41983105e08c050a413, 0x750d6074760180280307415, 0xfe19c4b03e04c0186419, 0xe704e3a03a068028020741a, 0xf61b42a84d03a050641b, 0x4d0f81983106008c100741d, 0xba1343d074034050641e, 0x3d4768740d81a014014018020942c, 0x168210340384434, 0x7f8511c81e03a06a0cc18830042034050c476, 0x760d803034d2, 0xd61981702601c01864fa, 0xfa1b4710e00e819031060034050a505, 0x768740c41800e01a01c0188506, 0x6d0221e0350660c41800e01a018028b566, 0x3f47b8e60d41983106003403895c3, 0x39c760ea0e41a82905009812895d6, 0x551fc3f07c0f20bc14875da, 0x1ee3ac3f86d0aa13c098110f41a82f0500981100d00e01802925e1, 0x4d08e07435f7, 0xc7a0542663, 0x13c2586e0d41981300e014018970e, 0x788eb1fc3983e0780dc19831060034050c75c, 0x2c8551e03b07504c0300188775, 0xaa124238fa1e039067be, 0x1e4350600680a01001c02002897fc, 0xe21bc1887a0f01d0330620c0088a801, 0x510720c4138780ec1987802, 0xcc188300500200306803]
private def patchWords5_1 : List Nat := [0x510e8198310600841007805, 0xc43e0720dc1a03303c0500989806, 0x780680c81800e0100180288809, 0x5e08419012018028680b, 0x7885106209c7706e0cc138880e, 0x1481d0f41b03404c0300188811, 0x3f86d07e0b44817, 0x358510623983302e01c0188818, 0x5d0b62784701c0340387819, 0x7d0e81c8350680cc18830034034050b81a, 0x7706e0d01980d00e010018881b, 0x1ee39c3b855096124780ec0f41d0330620bc1402601a01c019281c, 0x2487a0d41982501a014018881d, 0xbe1a0330640c418029012018028a81e, 0xef1da3d8330620c0050781f, 0x768e60cc1883001c0340388820, 0xf41286e0c81782701c01c0109821, 0xf71e23d03d0740e41a03101c01c018b822, 0x5307e1d8340660c818027046034038b823, 0x7606e0d01902604a0180288825, 0x144188760cc0185826, 0x710de1441887a0f01d0350660c4180b827, 0x238ee1d01782701a01c0208828, 0xf11ce3883d0740e41887829, 0x788e20f41e03a0720d419831060014018c82a, 0x3886f0f41d031060068088882b, 0x1fc3886f0da1441887a0e81a80e01a020028d82c, 0x3c4188230f41e03a0720d419831060014018d82d, 0x7a0e81c8310600a8108782e, 0x7883906208c3c0620b0108882f, 0x780d41983106008c1087830, 0xfe1b4188740440806831, 0x1b42a81d1ec398350660c41800d00c014018d832, 0x1e0198310600380680800c014010a833, 0x1d43686a0b81402501801c0189834, 0xf71cc3803e0660c41807835, 0x17c760e80d4198310600180209836, 0xe61982704601c0186837, 0x1b42381d1d41a83305e0300189838, 0x730de1b42a8660280187839, 0x1d42a8ec1d41d83606a0a0130983b, 0x7782f0f41d02a03a034050883c, 0x1d83a87107a0d419831052098120a83d, 0xda17c3b06a0cc1500c01401c018a83e, 0x1c0180180184840, 0x1da1641c8351cc1d00c01401c018a841, 0x1ec2681d0300185843, 0x7608c0b00d0140180187845, 0x5f1f43a8720e20b41087846, 0x2f8591e03b0750740d01300c014010018c847, 0x5f0b21247d0ea1c83887848, 0x5f1e03b0750e40a01307849]
private def patchWords5 : List Nat := patchWords5_0 ++ patchWords5_1
private def patch5 : Patch := patchWords5.map (unpackEntry 12 11)
private def chunkGoal5 : Prop :=
  ∀ (v : Nat → Bool), tree5.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch5, CheckpointKernel.validCl v e.2

private def chunkCheck5 (trace : List Nat) : Bool :=
  checkChunk 12 4095 93 768 tree5
    (CheckpointKernel.BitStream.mk 0 0 trace) patch5

theorem chunkSound5 {trace} (h : chunkCheck5 trace = true) : chunkGoal5 :=
  fun _ => checkChunk_all h

private def tree6 : Clauses := applyPatch tree5 patch5
private def patchWords6_0 : List Nat := [0x741006, 0x6780402009, 0x1500e060300f, 0x3601c2011, 0x6b0dc190270440280007013, 0xd20b43d04c0340480800c014010a01b, 0xf71da1e8340640340480800c014010b01d, 0x1d4338100180105021, 0x1d4338100180105022, 0x7b01e0203027, 0x1ec2080f028000502c, 0x1681500e1e82603a0240308035, 0x510f01b8330620b0118705a, 0xf61a42097, 0x90c0780148c05050a3, 0x3d86d00c00040a4, 0x7a0e41b0350660c41280d00e018028b0b4, 0xa80f01200040b6, 0x6b0dc1902704402800070ba, 0x1e43a8330ec1b03306009c1181a02e04c0680a01201c02110be, 0x3ec1f83b05a0ac2601201802890c0, 0x3f47c8e90f61dc3e0680b41400c00e010018d0c1, 0x3fc7b8ef0be16c3e06a0cc1100d018020038d0cb, 0x6d05a0543d07609806809010018010b0cd, 0x1ac3285f0cc06050ce, 0x1041601802003050d1, 0x12c2287a0d41901d01a01401090d7, 0xda1d81f01a02003060da, 0x3fc3685f1c81a8330440340389115, 0x4f85f0820fc4308204c0888119, 0x1e83606a0cc0a80d00c014018911d, 0x3fc7b8ef0be3e83e06a0cc1100c01001c010d11f, 0x3bc3285f0ec1a8340660c012822018020038d122, 0xf51de1f83703e0280387124, 0xff0a20fc188ec09812816012018028b126, 0xff0ca17c2883f06201c7607a0980b00d012018028f127, 0x3dc3087c0d41380d01201c028912a, 0xaa11c1001400c000612c, 0xf41d03906c0d40d01601a028000a12d, 0xe61c44f09c024040612e, 0xff1ee3b43885f0a212c1f84405806809010018028f12f, 0xf61cc2083f0fc1d809010018028a132, 0xf81b0340600400600a01200c000a134, 0x3d8790100004135, 0x610be0243e0720280487136, 0x3ac1f82b0e41b01601001c030913d, 0x3dc758fe034038513e, 0xee1ac3602c0500906150, 0x390700d81a82604a0580a88159, 0xf30a61441982701c018715a, 0x758710a60cc3906c0d41281000e00c000c15d, 0x1fa3e47487b0ee19c34038030018a180, 0x1742d85509e11c2089e0780981001a028038d19e, 0x7d8e903001841a1, 0x1d63d87a04002800061a2, 0xb212c3a0680c006061a5, 0x890ee1a42484704c01871a7, 0x1ac2003803001851b0, 0x780ec1982001402000071b7, 0x5b0b21d83306002402071b8, 0x1fe1ac2f86e0d81001c018004000a1c2, 0x7c0e40f01001201400071cb, 0xff0fa0fc3806c0d0190310600800680a00e010000f1cc, 0xea1c41702601c01861d7, 0x54088780ec19851d9, 0x3dc2f85d1fc1400d01402403891da, 0x7a8eb0223d82000e00c00081e0, 0x9b0f61bc3a0620680a813014010018b1e2, 0x3c0685406004051e5, 0x1e83b0f81e83704e03403881ec, 0x5f0ba1347d0ea1c838871ee, 0x3e47b85907a0e42500e01402091f3, 0x7e8f71de2780c01402003881f5, 0x1342381401c01851f9, 0x1f43d07705a0a00680a01001c028a1fb, 0x1ee19c2f8471dc3a02501a01c018a1fe, 0x1dc358ee1d039051ff, 0xee1c03501a0200286201, 0xfd1f23a41c87c0d00207208, 0xe107e0bc1081a0300387209, 0xfc3f0760cc018520a, 0xf11ce1e83a0600b01482601a028000b20b, 0x1fe19c2f83f06a1b8340640c00680a01201c020e211, 0x788e80e81b83401401c0208212, 0xda17c0a8680c01182002c030018a213, 0x3f83d0700dc1b0320460800680c014024038d216, 0x7e8f51d61dc3385f0923b83a01a028038c219, 0xee1ac3385f07e03403840030038a21b, 0x6b0be11c74066010018721f, 0x17c360680c8120220140100009220, 0x1fe1ac2f83f0f81d03706c0800900d018028038e221, 0x2f86c0d0190310600881008222, 0xee1ac3385f09201c7f018020038a223, 0xf71de1b4700680cc19031060034050b224, 0xff0be0fc128ea0d81a03204a034050b227, 0x1ea3947505c0941186228, 0xf21ac34014010000622a, 0x3c0760d8198280300200288237, 0x3d8590f01a030018010000823b, 0x3dc7785f0921682a014024020923c, 0x17c2083f0261a00a010010000923d, 0xf51de17c750e40a01307249, 0x1fe3dc3685f0f81a82201a028038a24d, 0x778e10d61981300e00c0008250, 0x288471e83c8740480300188257, 0x7f86d1cc3883501a0280388258, 0x44048780ec198525d, 0x1b01e020325e, 0x5507a0d41884a0200287261, 0x3b4338e41c41883001a01c0189265, 0x3dc7f0ee0340385269, 0xbe124790ea1c41b8360640b41382504401c018e26f, 0x3d87304c0804272, 0x790ee1a43505a0a01287273, 0xf71ea3bc7f0180240087275, 0xfd1ea1542783e0280387277, 0x7d8f70240204278, 0x670be11c038050d8068727e, 0x1e01702801a020010627f, 0x3d47885809c1185286]
private def patchWords6_1 : List Nat := [0xeb1ca0503291, 0xf01702601c0185292, 0xf0190280240205297, 0xf01902a024028529b, 0xb61043c0720d8130629e, 0x1f03c05c03842a0, 0x1f03c06404842a2, 0x7f05809c1180d01402404082a8, 0x1702404001000052ab, 0x1001f01402000052af, 0x1702504601401852bb, 0x1702704601c01852bd, 0x1702704801c02052bf, 0x1702904802402052c1, 0x1702804a02002852c4, 0x1702904a02402852c5, 0x2f05c09c03842ca, 0x3600422cc, 0x2f05c0a404842cd, 0x1f03306000c00052d3, 0x1f03406001000052d5, 0x1f03806002000052d7, 0x3f47a85809811052d9, 0xba16c298780ec19862e3, 0xf41a8311d41d02501402002892e4, 0x3586908208442ec, 0x1f03706801c02052ed, 0x1f03906802402052ef, 0x64078090f81a02f01402400092f0, 0x248130160042704403401082f7, 0x3f07c0dc03842fa, 0x3d8590820840487c0d019030018028000c30e, 0x3d80f0200004315, 0x1543e07a0dc1a81701a01c028931a, 0xf01d8330140200186323, 0x1542589a0740d01501a0280289324, 0x3f0730e000c000532c, 0x3f0740e0010000532e, 0x3f0780e00200005330, 0x1f03405c0900205338, 0x3f0750e60140185341, 0x3f0770e601c0185343, 0x3f0770e801c0205346, 0x3f0790e80240205348, 0x3f0780ea020028534c, 0x3f0790ea024028534d, 0x7f0fc1dc0384353, 0x1e0343a0620c00506354, 0x67a06c2357, 0x3fc798e509a04c3f07c0f01d0390680c4120220180280411358, 0x1342385c0240405380, 0x19c328620a81482101a020010938a, 0x1a4338070e8068538d, 0x1d43385f08e0247404c01c0189390, 0x5f0b6124750e20f81b035066034050b391, 0x2f8410361f83b0700d80508394, 0x1b012028339e, 0x778eb0a8050439f, 0xeb1f41e8370640a805073a2, 0x17c2284107e1c0340640c418093a8, 0x748e71c81e83806408c01883ae, 0x778eb02800043b1, 0xeb1ec3d07401401000073b4, 0xeb09206c7b0e802802073b5, 0x1ea3ac7386f0ce17c2e84908206c760740d41302501401c02123b7, 0x1d4338f01d839053b9, 0xba1547c0ec1c813063ba, 0x3d47585f0e81a82604a08c0500700a010018d3c3, 0xf51d61dc378690ce17c278411f43b03a06a0981280a00e01000133c4, 0x1ea3ac348670be13c208fa1d81d0350540981280a00e01000123c5, 0x1b08c10033c7, 0xf51d619c2e8740c41382604a08c1080d01401c018f3d3, 0x7e8f50f81d03402802802083d4, 0xf51ce1dc2f8491dc3903a06c0d00680a00e010018f3d5, 0x7e8f50ee19c3285f0923b83a01a028038c3d6, 0xeb1dc3b07206c0d01902301a01c018b3d8, 0x1f61ec2f85d09a3e07b0ec0e81c83606208c108e3d9, 0x7d8f11d20a41201a02001083da, 0x7a8f31e21d0390620740900d01001c010c40a, 0x3f47a87b0be04c7b0ee0f81d03906c0d41a03104a0901080d01401c029540d, 0x2f8111f03b8760e40f81d0360680c41200d01401c0190413, 0x770ca054088f81dc3b03401a01c018b415, 0x7f8390fc1f03503c0300288416, 0x1d83a072058030018641b, 0x3c4738740e41a0541f, 0x5109e104260120180287420, 0x1043d06a0981280d0120180289422, 0x770e61c43c05809c1187424, 0x7f8ed0fe1b44425, 0x3fc768760bc0305426, 0x1f03903c0640485427, 0x7b8f3042198320620c00f00d01201c020c428, 0x1f03905c0a40485429, 0x760e01b030030034038742a, 0x14423814024020542c, 0x790ea18c3b06c0cc1802a01a01c020b42d, 0x1e43a807002138220340640a00d01401c020d431, 0x1e43a80900e16027044028038943d, 0x4d87b0e61742d849024020843e, 0x1d43789a0740d01701a028038943f, 0xf61dc3785c0940286441, 0xde1e03b0180280406442, 0x154288780ec1985443, 0x750de154098760a00387447, 0xde1e03b0180280406448, 0x64058070d40405454, 0x144188780ec060546b, 0x780ec1b0330380280407478, 0x1f03003c040000547b, 0x3fc350660981202204001401894a8, 0x1f03005c08000054aa, 0x3f07005c08000054ac, 0x740c00a01001401064b5, 0x3f07007c0c000054b7, 0x3f07405c09002054c7, 0x1ee3ac1f82b03403864cd, 0x1f03703c05c03854d5, 0x3f07407c0d002054dc, 0x3f07705c09c03854e9, 0x7e8f70be1642484e03403884f1]
private def patchWords6_2 : List Nat := [0x3fc7b85f0923b87505a01c02094fe, 0xe41802a02002854ff, 0x3f07907c0e4048550b, 0x7b8fe0f81a80a01001c028850e, 0xfc0f81703511, 0x3f07305c08c0185523, 0xbe1d8330140200186525, 0x1f03505c0940285528, 0xed0cc1883001a028038752a, 0x1f03705c09c038552d, 0x3f07307c0cc0185532, 0x1342f04e0340385534, 0x3f07c0bc170453b, 0x3d87e0bc170453c, 0x6b0f81b82f05c09c1207540, 0xd4188780ec1985541, 0x7f0fc0bc1704546, 0xd212c058070f01d833050028040a547, 0x7d8fe0bc1704550, 0xf01d8360660700506551, 0x3941f8250bc1705555, 0x3f07505c0940285559, 0x1401a014020000555a, 0x1ee3942f05c014018655e, 0x3f07507c0d40285562, 0x1e03a80d0100180286566, 0x3f07707c0dc038556c, 0x3f82f05c0b40685572, 0x5f0aa1343c0760cc1380d01201c020b57c, 0xe6e0642581, 0x3dc2f8590aa1380d01201c0209582, 0x13f2800483586, 0x47a8f8258a, 0x635c6c000358b, 0x733e68010358c, 0xf91c8380280480881007595]
private def patchWords6 : List Nat := patchWords6_0 ++ patchWords6_1 ++ patchWords6_2
private def patch6 : Patch := patchWords6.map (unpackEntry 12 11)
private def chunkGoal6 : Prop :=
  ∀ (v : Nat → Bool), tree6.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch6, CheckpointKernel.validCl v e.2

private def chunkCheck6 (trace : List Nat) : Bool :=
  checkChunk 12 4095 93 768 tree6
    (CheckpointKernel.BitStream.mk 0 0 trace) patch6

theorem chunkSound6 {trace} (h : chunkCheck6 trace = true) : chunkGoal6 :=
  fun _ => checkChunk_all h

private def tree7 : Clauses := applyPatch tree6 patch6
private def patchWords7_0 : List Nat := [0xed0e81883001a01c0187006, 0xf603c2027, 0x1cc3681001c030502c, 0x1fc3681a020030502f, 0xea19c2a84908e1306064, 0x1343906c0d01800901001802890b6, 0xf605420b7, 0x7b09202030b9, 0xf51e23f82601a01c03070bb, 0x7b0ba1543e07405002070c2, 0x8605c0a81300e01401870c3, 0x720d81301601202003070c6, 0x7a0ec2f04e03403860c7, 0xc80b02003040cc, 0x1bc390680b01302201402402090d2, 0x3d85509217040d3, 0x1ec2e8550560a450d6, 0x3102a1f03906c0d006809010018028b0d9, 0x1e03b0700d81802601a030038911b, 0x3b42681a01c0185123, 0x1fc358f41c01f03a06c0d01300d018014018d125, 0x358610300384128, 0x1543c0700d81a83205801c018912e, 0x164248190121285132, 0x3c8750ec1982602c01c0188133, 0x361c83606a0d019026048030028a14a, 0xea1bc0c81300e1f0614c, 0x1642481a020028517e, 0x7e8f51d6044730780cc1882000e00c000c180, 0x1ec3285d0aa06c3e07404002091a2, 0x13c2589a0740b81501a01c02891ae, 0x748ea0941180d01001401881b6, 0x3d85d0361d03505e0b002081bd, 0x1fe38c2600e01802061d2, 0x1a8760e81c83406602001881dc, 0xf71cc1702304200c00871dd, 0x3d8780ec1b02804c03001881e2, 0xb213c3a0720d01502501a020028a1e9, 0xef1da1343e06e03403871f1, 0x7a8ec0f01b03505809812881f3, 0x550a21e03706602003071fa, 0xee1f03300e0140186201, 0x1d42a8700d81a8260180140189206, 0x3f0760cc018420a, 0xf61243606a0b80686223, 0x1f23dc7588b0700606239, 0xfa1ec2486c0b8068623b, 0x7e09c360680c80a0623c, 0x511e83a0710e00a8100723e, 0x1ee1e8370640c40680900e014020a242, 0x3fc7485f0920605245, 0x1dc3186e01c0205259, 0x7e8ed0ba1141e8780d81a03201a020028c25f, 0xfb1ec3a8730180140187267, 0x5d0b212c1c87c0d40287268, 0x2502a0340600800c014018826e, 0x3b42884f0961f0370540340389276, 0xff1fa1ec338530921b035054034060b27f, 0xf0140200100005281, 0x17c2387c0d01000d0180280480600a00c008d285, 0x19c3285109e1882a01a0200109287, 0xf0150260140185290, 0xf21c8340140240206294, 0xf01702801c0205295, 0xf01802a020028529a, 0x7b0ee17c2c8550f81d03205c0a012823028030018f2a6, 0x3fc7e87b0921b0320600a806892b1, 0xa2124730e21c010062da, 0x5a0c01501a02002862e1, 0x1f03506601401852e8, 0x1f03706601c01852ea, 0x1f03806a02002852f3, 0x1f03906a02402852f4, 0x288f41d03883a0680c415082f6, 0x1fe1ec1f8ec1d01b032060050068a2f7, 0x7c0e81a03206005008072fb, 0x3f07c0e004042fd, 0x3f07c0e40484300, 0x2704308000c0005305, 0x270440800100005307, 0xe41f02e0340385309, 0x3b42c8ea1d03803e0680c01280d018014018d310, 0x2704708601c0185312, 0x6b1dc3a0720680a80507315, 0x4d0cc1883001a0280387317, 0x358610300384318, 0x2704808a0200285319, 0x1d61f43d8700d819023042080068a31b, 0x4f09c11c038431d, 0x4f09c1200404320, 0x3b85909e1d0340600940680a012020028c321, 0xf61d43705808c020633b, 0xfe1e00403355, 0x7f0fc1e40484359, 0x3d8f60d81902f0460340188366, 0x3d8770ea1b02804c094020838a, 0x298510fc1e03a07207c040838e, 0xea1d8360580a01306395, 0x7e0ee0d81a03201a01c0188398, 0x2f85d0aa13c208210280388399, 0x630dc1980c01401c01873a9, 0x2a84d01c01843af, 0x358610f803843b8, 0xaa12c3c06c0c813063bb, 0x1e63b47f01a02003863be, 0x1fe03c3504c01401863c1, 0xf31de3ac298e602001873ce, 0xf61bc358591d41e03b05a094020a3d0, 0xde1982504608401863d3, 0x3a86d01c01843d7, 0x1343a0720c41782a01a0200389408, 0xde198250460840186416, 0x1642a81a020028541d, 0x3b47f0ee0340385427, 0x3dc3d83f042388330640c41802c04c0880f00d0120140211428, 0x1dc3286a024028542b, 0x1ec368550ec018542e, 0x3dc7187c0d0020542f, 0x3e87b0921e0350540a00188430, 0x798f10a60cc7304e08c1001201001c010c432]
private def patchWords7_1 : List Nat := [0xa41e02e01c018543e, 0x4d1ec3d07001a01c0187440, 0x2c85506a1e03b06c01c01884b9, 0x7506c0d41882604a08403884bd, 0x3c4778700dc1901201001c01094bf, 0x788ef0f81c03703c02003884c0, 0x1f03303c04c01854c6, 0xba1543f07c07c05064c9, 0x1f03403c05002054cb, 0x1f03503c05402854d0, 0xff1d61082000800400074d3, 0x1f03803c06004054d9, 0x3f07c07c0f044e3, 0x2704003c04000054e6, 0xfa1dc4303c04c01864f0, 0xd41582907803854f4, 0x2704403c05002054f5, 0x2704503c05402854f9, 0x1e23bc2f85d08a0943e06e020038a4fb, 0x1e23bc2287c0e01b83201001c010a4fc, 0x1940a8110f01d854fd, 0x3d8750da02044fe, 0x7f0d61a0240440800507506, 0x4f09c07c0f0450c, 0x3f47a8ec09812020014010000950d, 0x1f03305c08c018551e, 0x1f03805c0a00405531, 0x7b8790ea1343806c0d41a03201a01c018c542, 0x5109e1e03906c0d0130755c, 0x1b8330620340600a00e00c0089565, 0x1ec3385f0321d83806c0d41902c04a010018d56b, 0x7f8e70e41b0340500981108574, 0x1da1ec2f8491d40686578, 0x3dc778720d4188557b, 0x3dc3d86d0aa1041e8350021281f01a024020d57c, 0xaa13c3806c0d41306582, 0x2d85300c0004584, 0xfd1f21f033026030018758d, 0x3d8ee0f81e0390700d81a8330620bc1682c04c010001058e, 0x537a700603590, 0x3f07807c0e00405593, 0xc7e04c2596, 0x7f0fc0fc1f0459c, 0x492044259d, 0x7a8ed1fc03845a4, 0x1ec3305c08c01855a8, 0x1b41687a0cc1880d01801c01895aa, 0x7f05e0b41502901a02003885ae, 0xff1fa38c2784304603875af, 0xbe1342401401000065b0, 0x4d0d01903005002002875b1, 0x13c2f05c02404055b8, 0xfb0763a83e06a05402875c2, 0x730e00f81b82304208003885cd, 0x3dc7187c0dc03855d2, 0x3f8790d21f01502604404085d8, 0x2684303403845db, 0x2684103403845dc, 0x3a47b0680c81802e04601401895df, 0x1f83701a03003855e0, 0xf51dc1f03c06e03003875e1, 0x3e0760e40e41b03401402402095e2, 0xf507a0d4188ea02002875e3, 0x3d06a1482401402402075ec, 0x1f4328780d81300d01402002895f2, 0x1ee3bc3b8ea0e80680a012020028a5f6, 0xb21402501a02002865f9, 0x670fc1b80d01402003875fd, 0xda1343101a01c0186600, 0x1b43f06e0340385601, 0x1d43787c0200285606, 0xea1b83301801c0186608, 0x268430bc038460a, 0x3c875032054460b, 0xf709a3b83c0700d81a03201a01c018b60d, 0x7d0ca1a81a0140240287610, 0x1f43d8760b01305611, 0x8a120200140100006613, 0xb41f02e0340385614, 0xb2120200140100006618, 0x8a148240140240206619, 0x3dc728ea024028561a, 0x6d0c6038361e, 0x6d0c6038361f, 0x1de3f0750120200286620, 0x3fc7b8e301c0205621, 0x7c8771d41f03501a0240288623, 0x3686e0d01800a00e0100008625, 0x7f85d06a1a82f0140200288626, 0x1b43386507c0505627, 0x3c875020028462f, 0x3f0750780ec1b02501a0240289630, 0x3fc7b8ea0f41c83506201c0209631, 0x1340a00e00c0005634, 0x1fe3f07000800c0006635, 0xda1940d8660280386637, 0x321f0350660c00186638, 0x3202c03f340d4040663a, 0x1e43a866014018563e, 0x778fe1d41e8350620bc1708643, 0x3b86301c0204645, 0x150bc1702703e0780487648, 0x1e4350600a81202001a020028964a, 0xf50823b8760e80981200a01201c020b64c, 0x1ee3c07501a020028664d, 0x540980fc78030564e, 0xf71e41d03906c0d41a03101801c010b64f, 0x1dc3186601c0185652, 0x3b86f0f80d0190220200288656, 0x338330580480800c014010865a, 0x7b8e5024028465c, 0x1b04c080365d, 0xb21242501a0200286661, 0x530a20f0150120200287665, 0x3b47907e0e81c8230420800389666, 0x3f87701a0300385668, 0x7a8ed01c0184669, 0xed1c6038366b, 0x6d0d40680a00a00c0087679, 0x3c4768e71f8048567a]
private def patchWords7_2 : List Nat := [0x1542687c0dc038567d, 0x2c81501e0042502c034060867e, 0x590940f80d018020028767f, 0x6d034050070060040007680, 0x1ac3081a0300385682, 0x19c318470b01402601a0300389683, 0xee1940a80f0d40306684, 0x3b8650240284685, 0x1d43283c04c0185686, 0x1887c0dc1981f03c04c0488687, 0x1fe38c1c82b0e81883001a020038a688, 0x1941f03c04c0185689, 0xb61f033046030018668a, 0x1ee3bc7e012020028668d, 0xf31de39c3d8770b2144760e81c81d03906c0a81001601801c019368e, 0xf00d0190300100180287694, 0xba16c4f08e0340386695, 0xed1cc198310600340387699, 0x1ee3c47a07a0e81c83406201c018a69d, 0x3f8710de1b4288310f41d03501a020028c6a6, 0x14c7d0ee0b41280d01001c02896a7, 0x3c8760780e41b03401a02002896a9, 0x1fc3681a02003056aa, 0x5f0ec1a0330640c010076ac, 0xca1f03300e01401866b2, 0x1ac328760cc01856b3, 0x1f63a87301801401866b5, 0x1e63f87d01a02003866bd, 0xe91c604036c4, 0xfe1ec398360680c801876c6, 0x1742d87c0d40c01501a02002896c7, 0xff1e43b03906c0d41a076c8, 0x1fe39c790720d81a066cd, 0x2f8470e41b03401a02001086ce, 0x238740e41b03401a02001086d0, 0x4d0ec1d03001a01c01876d2, 0x7d8e702a3b03906c0d006086d6, 0x39c760ea0e41b03401a02002896db, 0x11c7b0f01d81c83606809812096dc, 0x491f43a80d01801401876de, 0xf70b611c790ec09412076e0, 0x1d03906c0d00c81401801401896e8, 0x4908e04036eb, 0x1ea3c42f85308e09c3f0740e4040a6ec, 0x7a8f31e23a4338650621a086ed, 0xfb1e63c4748670ca17c7b0ea0f81a02a01a020028f6ee, 0x710de2784d01a02003876f0, 0xef0de14c7b0f41cc388700740e4100b6f5, 0x1ec288410f01c83605e09806896fa, 0xca3a87306601401866fd, 0x3c0760d80c01501a02002886ff, 0x798f10be12c1887e0f01d03906c0d4188c702, 0xf01d83906c0d00c81601a020028a704, 0x13c258760e81805708, 0x1fa3e43f07c07c060670c]
private def patchWords7 : List Nat := patchWords7_0 ++ patchWords7_1 ++ patchWords7_2
private def patch7 : Patch := patchWords7.map (unpackEntry 12 11)
private def chunkGoal7 : Prop :=
  ∀ (v : Nat → Bool), tree7.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch7, CheckpointKernel.validCl v e.2

private def chunkCheck7 (trace : List Nat) : Bool :=
  checkChunk 12 4095 93 768 tree7
    (CheckpointKernel.BitStream.mk 0 0 trace) patch7

theorem chunkSound7 {trace} (h : chunkCheck7 trace = true) : chunkGoal7 :=
  fun _ => checkChunk_all h

private def tree8 : Clauses := applyPatch tree7 patch7
private def patchWords8_0 : List Nat := [0x1ec1027, 0xf71d41d03906a0d01880800e014018b02d, 0x17c3a0720d00405043, 0xff1d638c2d85307e1c835062034028b07f, 0xaa14c2281b0bc0386082, 0xca1742d87e07c0686083, 0xbe0343a0720d80406097, 0x3fc2f84b0e41b0350680c81000d00e014018d09a, 0x17c0a8740e4040509e, 0x3586103403840a4, 0x3485f0e81c80800e01401880aa, 0x2f84b0860fc3906a0cc18880af, 0xca3f07306602801860b1, 0xea0f81b03501a01802870b2, 0xd217c3a0720d80400700c014010a0b4, 0xff1ce1c83606802001070b7, 0x1fe3983e0720d81a8340460800680700c014010e0b9, 0x1ee3d03a0720d41a00d00e014010a0be, 0x1ac3087203004850c1, 0xfd1f61f03502a03402870c2, 0x5f0821c83606a03402870c6, 0x7f87f0be10c1f8720d419831026034050c0c9, 0x7f85f0860fc3906c0d41983104c034050c0d1, 0x7b8e90e41a83105a09c11080d3, 0x7e8f70c818840d6, 0x1ea3c4098e40300386116, 0x17c750e60d81a83406408c1000d00e018028d117, 0x361c0360640400506118, 0x18c3302601c0185119, 0x18d4078720d81a80d0140180289127, 0x7f8f71da1c42f84b07e0b009010018028c12f, 0x1f4328760280185130, 0x1fe3ac180100180286133, 0x2f84702a3f8750e60e81a03001001c018c135, 0x3fc768460841005136, 0xfe1e43085b0a61c81602a034028a13d, 0xfb1ee3b02904c094120715a, 0x1fe17c0980b6843983a0720d8040a16d, 0x5f0b61043906c0d41287184, 0xee1a47506c0cc1880d00e018028a1a2, 0x3a8710a611c3e04c01c01881a6, 0x358690cc01841ae, 0xcfc0c813016d0851af, 0xed1fc1d03906202003871ba, 0xff0be04c078070d81a032060028040b1bd, 0x7f8eb0be12c41be, 0x63502603c0d01401802871cb, 0x7f8e90fe1ac2f8090d81a00a012020038c1cf, 0x7d8f30e41a81501a02402881d3, 0x3b8ea1cc3883506601c01881d5, 0x1fe3dc768710da17c258150d013009010018010e1da, 0x3b03906c0d01800901001802891dc, 0xca0643306002801861e2, 0x1fe17c0980b6843b07306c0d419831014020018e1e4, 0x1fe1fc2f83f1d83903906c0d419831026034050e1e7, 0x7f8ed0be13441e9, 0x7f8f70be12c1f8ec0580480800c014010c1ef, 0x3f42a84b1ec3b82d04c03403891f1, 0x798e61c81182001a01c01081f4, 0x2f84b1ec3d0700780dc19081f5, 0x1da054038720d81a030012020030a1f7, 0x768fe0e81a03001402003881f8, 0x3fc7185f0960fc3906a0cc18891f9, 0xfe1e81d03906803405071fb, 0xb20e47a0760e805061fd, 0x1641c8760e80505200, 0x1e239c7f0ec0e41b03501a028038a201, 0x7f86b0be0500901001c0288202, 0x1ea3c4200140200006208, 0x7f0720d41880c014020038821c, 0x3ec798e608c1005221, 0x1fe17c1f8e60ec1a0330640c0118a223, 0x1fe1fc3685f0820fc340640c4180a224, 0x3fc3f86d0be1041f8680c81809226, 0xf71e61dc750740dc1900a012020028b22d, 0xff0be180200140200007230, 0x1ea3c4200140200006238, 0xff0be0343a072020028723b, 0x53702601c0d014014000723d, 0x1fe38c2f80b1cc1d0350660c41800a01001c018e244, 0x5d092044048420340507245, 0x17c2484107e1f03a0680c8180927f, 0x1fa3f87a0540340506314, 0xfd1ee3ac7201a01c01073b7, 0x1fa3d02d05403405063d9]
private def patchWords8 : List Nat := patchWords8_0
private def patch8 : Patch := patchWords8.map (unpackEntry 12 11)
private def chunkGoal8 : Prop :=
  ∀ (v : Nat → Bool), tree8.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch8, CheckpointKernel.validCl v e.2

private def chunkCheck8 (trace : List Nat) : Bool :=
  checkChunk 12 4095 93 768 tree8
    (CheckpointKernel.BitStream.mk 0 0 trace) patch8

theorem chunkSound8 {trace} (h : chunkCheck8 trace = true) : chunkGoal8 :=
  fun _ => checkChunk_all h

private def tree9 : Clauses := applyPatch tree8 patch8
private def patchWords9_0 : List Nat := [0x5f0e8038301a, 0x1a41684c0340480800c014010901b, 0x1ee3b4340640340480800c014010a01d, 0xe91ce3903806408c0187027, 0x2d02a01c2603a0240307035, 0x1b02203c3036, 0x7f8e70be06c350180140188038, 0x17c088740d40505040, 0x5f0e81c83043, 0x1f6394258f61d83a87307409811820014024028e091, 0xc617c1f86601c0186097, 0x7a8730d217c7b0e60d40500700800c000c09a, 0xea1cc1a80d018014018709e, 0xff1d21a80d01801401870aa, 0x1542684801c02050b1, 0x3fc7585f0d41000d01801401890b4, 0xf702201c7506a02803870bc, 0xbe0443e07402800060bd, 0x13c7506e0d41980d00e01401890c1, 0x758e91e805040c4, 0xda0b40a87609806809010018010a0cd, 0xe01b0340640c418018024034038a0ce, 0x921c03505a03001860d0, 0x1f43b89e07c0f050d3, 0x258450d41901d01a01401080d7, 0xea0543101a03003860db, 0xbe01c750780ec1d035066028040a117, 0x1e43f01a028040511a, 0x3606a0cc0a80d00c014018811d, 0x1d63d03a0680280206122, 0x3985f1d41a80800e0140188125, 0xeb0f01d0370640a8050712d, 0xbe390350680cc19031046084040a135, 0x3d47381b040050513d, 0x3dc7f07e034048515b, 0x3d47585f0223d8730720d81a80a00e00c000d15d, 0x5f0300500800c00c000716d, 0x17c750720d40680c0140240289171, 0x1da3ac3485d0aa1d03606a0cc1903104c0940680a01201c021218d, 0x1ea3b87301801c018619f, 0xbe1a8320620b410861b2, 0x17c268760cc18051bb, 0x2884f0f81c03703c02003881c0, 0x768ea0d41983101a02803881c1, 0x748e70e01b03406403405081cd, 0xfe1dc3280e01401861d2, 0x3202c3a0680c005061d8, 0x17c2c86a0900680a00a01000091db, 0x3a4738ea0e01a851e4, 0x1a86a0cc1881e02e01c02081e8, 0x3d0761f03704e03403871ec, 0x5f0961b83406402800071f9, 0x16c2c87c0d018051fd, 0x1ee3ac3385f0d40680c00e014018a1fe, 0x398671e03b07506a0340508205, 0x7d8ed0d81a81501a0180288207, 0x1e239c3a0600b01482601a028000a20b, 0x3dc7486a034028520f, 0x1cc0a8070c80385213, 0x7f0700dc1b0320460800680c014024038c216, 0x921a80d018014018621a, 0x5d0e8190310600841007220, 0x7a8e70be3a83504c0280288231, 0x780ec1d41602601a0200288235, 0x7b8ea1cc1c83506201c018823b, 0x3dc370640c40680900e0140209242, 0x39c0c8f41d41d03806a0d00509244, 0xf71fc1c8350620340387246, 0x5d0a61d0320620c01087249, 0x7b8ea0c81880900e014020824d, 0x7a0e00d415024040034028824e, 0x758731cc3803300e00c000824f, 0xfb1ce0543906c0d00607252, 0x3dc758e40c81880d01201c020925d, 0x1da39c3a06201c0186261, 0x14c238700c81105263, 0xe70d2054088ec1d41c83606a098110b26b, 0x2986e0b41280d01001c028826f, 0x1d239c7a0740c40506272, 0xbe12c740e00100006276, 0xe61a47a0ee1cc1d00a00e00c000a27a, 0x1de38474052098120627e, 0x1c23d0710740e41886287, 0xfe1f01c835062030038728e, 0x788ef0ee1cc3185f0ba14c228700c81280d01001c02902a6, 0x1d61ac0c00e01000062b1, 0xbe06c3406008002062b9, 0xe91ce06c3406004002072c8, 0x110e81a03106002800072d1, 0xde1a80d01001400862db, 0x1a83101a01400852dd, 0xff1ce38c2a8ec0e81880c01400c008b2de, 0x1d03101a02800852e0, 0x2a8f01d83a82501801c01882e4, 0x348630e805042e5, 0x1b83201a01c01052e6, 0x1c03201a02001052e7, 0x1c03501a02002852f2, 0xf71e83b83a06201c02072f3, 0x3f06e03403842f9, 0x3f07003404042fc, 0x1ea39c1001400c00062fe, 0x768eb1dc1d00d01401c02082ff, 0xfe1dc3b02c04c0340387301, 0x3f0740340504302, 0xce18c2f8f61cc1b83404c01c018a30e, 0x3e07b0f01d81d03404c0280209311, 0xf71d41c83506201c0207312, 0x3f47a85f1f43d8760ea0d413024014010000d315, 0x1ee398700060040006317, 0x1442001400c0005319, 0x2a87c0dc1a81701a01c028831a, 0x7a8510823d8770ec1d01a82604a01c020c31b, 0x1ea39c3485f1d41a8320620900680a00e014018e323, 0xbe12c760e81c81306324, 0x1ce17c760e80d41982501a014018a32a, 0x1ce1dc358ee1c81906330, 0xd4178e80e81b83401401c0209334, 0x1e8760e81a032060050080833b, 0x7e1a832062074088633d]
private def patchWords9_1 : List Nat := [0x288740dc1a02401401c0208350, 0x1ce3b0750700d41402604a00c000a358, 0x1901d0240340105366, 0x730be12c340640280007367, 0x1b83203a05c090536d, 0x1a83103a054088536e, 0x7b8e301c020436f, 0x1ac7b0f40e81c80a00e0100189370, 0x1d03103a0680885371, 0x3f03e0740684377, 0x1c03203a0600905378, 0xe21a43101800c008637d, 0x1c03503a0600a85383, 0x3e47a83e030050538a, 0x3486c0c80680c010018010838b, 0x1f83803e0740c0538c, 0x1ea3ac7301801c018638f, 0x3dc7a0e60e81c83406201c0189391, 0x1f83a03e0740d05392, 0x1de154178f41d01000a00800c000a393, 0x398530dc1982701a01c0188399, 0x758e70be12c3c06e0d41980d00e014018c39b, 0x1742c874034050539c, 0x1b82d04e034038539d, 0x1d63e8370640a805063a2, 0x1b81d02e03403853a3, 0x1d01d03403405053b3, 0x1881d02203400853b8, 0x1882d04203400853b9, 0x1a81d02a03402853bf, 0xfe19c740700d413025018010018a3c0, 0x3e87706e03403853c3, 0x3e87106203400853c4, 0x1a82d04a03402853c5, 0xd41903103a04405063cc, 0x1a83105a09410853ce, 0x3e87a07403405053d0, 0x3f87d0f40fc1d053d1, 0x1d02d05403405053d5, 0x1d03105a0a810853d6, 0x1f83a05e0b415053da, 0x1903105a08810853e8, 0x3e87a0e20e818853ec, 0x3e87a0740b415053ef, 0x1b83205a09c11053f5, 0x1c03205a0a011053f6, 0x3e87506a0b412853fe, 0x1c03505a0a01285401, 0x1f83805e0b41405409, 0x3e87506a034028540a, 0x3e8780ea0e01a8540d, 0x3e8750e20d4188540e, 0x3e8770e40dc190540f, 0xfa0b40683413, 0x3f05e0b4068441a, 0x3e8720640b4110541b, 0x1902d044034010541c, 0x17426874034050541e, 0x7f0fa0fc0684421, 0x2086a0981280d0120180288422, 0x3f87d0f00fc1c05423, 0x7d8e70dc1981701a01c0188428, 0x1c02d0500340405429, 0x1c01d030034040542b, 0x3e878070034040542e, 0x3e8780700b4140542f, 0x3e8780e40e01905430, 0x3e8720e20c81885431, 0x3e8720640340105432, 0xcc1086e0340385433, 0x14c2086e034038543b, 0x3f476874034050543c, 0x3dc7986e034038543d, 0x3cc7086e034038543f, 0xe41a8330620540886440, 0x7f8f71e01f03806a0c81808441, 0x3fc7b8e90d41885442, 0x1fe3e4748ea0d41886446, 0x5b0a61f83903e0340487448, 0xe41a833062094108644a, 0x7f8f71d41c83506201c0208450, 0x3bc758790e206c5457, 0x3fc7c8eb0d415024040034028947b, 0x3dc7585f0d41682001a0240289485, 0x3f47b8f40e81885487, 0x3dc748f40e8188548b, 0x5b0b212c1c86a034028748d, 0xef1fc3a8350620bc170748e, 0x490d41982501a0140187494, 0xe81c8310600a81086495, 0xe21bc288310f01d0350660c4180a49f, 0x3dc738770aa12c248f01d81d0330620bc1402601a01c01914a5, 0x3b0750e20d41983105209812094a6, 0x710de1d03106006808874a7, 0x1e239c710740e418864a9]
private def patchWords9 : List Nat := patchWords9_0 ++ patchWords9_1
private def patch9 : Patch := patchWords9.map (unpackEntry 12 11)
private def chunkGoal9 : Prop :=
  ∀ (v : Nat → Bool), tree9.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch9, CheckpointKernel.validCl v e.2

private def chunkCheck9 (trace : List Nat) : Bool :=
  checkChunk 12 4095 93 768 tree9
    (CheckpointKernel.BitStream.mk 0 0 trace) patch9

theorem chunkSound9 {trace} (h : chunkCheck9 trace = true) : chunkGoal9 :=
  fun _ => checkChunk_all h

private def tree10 : Clauses := applyPatch tree9 patch9
private def patchWords10_0 : List Nat := [0x17c1005, 0xda19c0886e098050600d, 0xce0440586e098050600f, 0x3ac3a80b0dc1983201401c0189013, 0xba1543c06c0c8130601a, 0xfc0d83c040020501b, 0x3603c2027, 0xd83c05c020402a, 0x551fc3c8750e20d419031052010000b032, 0x7b8ed0363a87106a0c81888035, 0x7506c0d41682604a00c0008036, 0x19f8190160384038, 0x7d8ed00c0004040, 0x3a83606a0c41302500e00c0009043, 0x378670363f83606a0980508047, 0xed1fc0680a00e00c0007048, 0x348670aa1b83606a098038804a, 0xc81101e068404c, 0x6f0da19c0d8110980507051, 0x3e8650280184054, 0x3f47b89f0fe19c3081b0780809059, 0x1fe3e42884b0363d8750700d41903104c028020e05c, 0x2e85b0aa144258490820d43806a010000c060, 0xed0e80680a00e00c0007062, 0xff0b20fc1c8600280007066, 0x1fe1ac338110dc1300d018028038a069, 0xd61d00d014010000606e, 0x16c2c86c0d019026014010000906f, 0xb6154258490820d40d8700d4020a084, 0x361c8350620941086085, 0x7f8550a210c7b04c0880188086, 0xee1bc3381b0221a83204c028020a087, 0x1fe0fc0d8f61cc0506092, 0x1fe3ac0d8740c016026044028020a097, 0x1bc348670360443504c0280209099, 0x1dc378f21d4388509a, 0x19c0d8110161a83204c028020909f, 0xeb0d603c058780dc19070a0, 0x2203c0380102804860a3, 0xf31ca1b82304003403870af, 0x3c8190161a03001401000080b1, 0xff1ce3a8390700d81a870b3, 0x3c4738ea0a81482604a08403890b4, 0x1cc3384d02a1a03201202003090bd, 0x760ea0dc1902601201802880c0, 0x1cc3786608c10050c9, 0xff07e3d82001402000070cb, 0x1dc2686a0cc1282304203402890cd, 0xb21243806a03001860d0, 0xff1da1dc0d8110c805070da, 0xea1d83301801401860e9, 0x1f639c7501201802860fb, 0x1b4078740280405115, 0x1ee3a83501a0240286117, 0xed02a1a8340660c813025012020030b120, 0x768ea0f81d0350660340508121, 0x154268780dc1982301a0200289126, 0x1ee3ac370680c8050612d, 0x3e4758540901005132, 0x1cc3181301e1d0300140200289134, 0x7e0ea0f81b8330120200288135, 0xb21f03504a0340286145, 0x3a0360680c0130240400340389164, 0x1fe3ac360680c80500700800c000a16b, 0x7d8f308c1004171, 0x7587f0c61b83201401c0208197, 0x7d8f11d4118200120180288199, 0x1fc3b82c04c03403861a0, 0xf01c0360680c818830024034038a1a4, 0x3fc768f608c10051ab, 0x3ec7687c0cc18051bc, 0x5d0b61f03502a03402871d4, 0x1b0340640a41302401402402091da, 0x1d43f06e03003851e6, 0x7d8fe0340600a01201000081ea, 0x3c4738140240205209, 0x7a8ea0e01b03501801c0188211, 0xa213c7a0f21c41506219]
private def patchWords10 : List Nat := patchWords10_0
private def patch10 : Patch := patchWords10.map (unpackEntry 12 11)
private def chunkGoal10 : Prop :=
  ∀ (v : Nat → Bool), tree10.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch10, CheckpointKernel.validCl v e.2

private def chunkCheck10 (trace : List Nat) : Bool :=
  checkChunk 12 4095 93 768 tree10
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
  checkChunk 12 4095 93 652 tree11
    (CheckpointKernel.BitStream.mk 0 0 trace) patch11

theorem chunkSound11 {trace} (h : chunkCheck11 trace = true) : chunkGoal11 :=
  fun _ => checkChunk_all h

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checkpointFalse (v : Nat → Bool)
    (checked0 : chunkGoal0) (checked1 : chunkGoal1) (checked2 : chunkGoal2) (checked3 : chunkGoal3) (checked4 : chunkGoal4) (checked5 : chunkGoal5) (checked6 : chunkGoal6) (checked7 : chunkGoal7) (checked8 : chunkGoal8) (checked9 : chunkGoal9) (checked10 : chunkGoal10) (checked11 : chunkGoal11) (hv : ∀ c ∈ makeRecipeCore 239380228 0 ps178 [(11, false), (27, false), (43, false)] 1675 c178_n12_n28_n44input, CheckpointKernel.validCl v c) : False := by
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

end CheckpointCase_c178_n12_n28_n44

private theorem c178_n12_n28_n44 (h0 : CheckpointCase_c178_n12_n28_n44.chunkGoal0) (h1 : CheckpointCase_c178_n12_n28_n44.chunkGoal1) (h2 : CheckpointCase_c178_n12_n28_n44.chunkGoal2) (h3 : CheckpointCase_c178_n12_n28_n44.chunkGoal3) (h4 : CheckpointCase_c178_n12_n28_n44.chunkGoal4) (h5 : CheckpointCase_c178_n12_n28_n44.chunkGoal5) (h6 : CheckpointCase_c178_n12_n28_n44.chunkGoal6) (h7 : CheckpointCase_c178_n12_n28_n44.chunkGoal7) (h8 : CheckpointCase_c178_n12_n28_n44.chunkGoal8) (h9 : CheckpointCase_c178_n12_n28_n44.chunkGoal9) (h10 : CheckpointCase_c178_n12_n28_n44.chunkGoal10) (h11 : CheckpointCase_c178_n12_n28_n44.chunkGoal11) : ReplayGoal 239380228 0 [(11, false), (27, false), (43, false)] :=
  recipe_sound (pairPermsOK (ps := ps178) permsOK178) (by decide)
    (fun v => CheckpointCase_c178_n12_n28_n44.checkpointFalse v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)
namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1

def H1 : Prop := CheckpointCase_c178_n12_n28_n44.chunkGoal0 ∧ CheckpointCase_c178_n12_n28_n44.chunkGoal1 ∧ CheckpointCase_c178_n12_n28_n44.chunkGoal2 ∧ True
def H2 : Prop := CheckpointCase_c178_n12_n28_n44.chunkGoal3 ∧ CheckpointCase_c178_n12_n28_n44.chunkGoal4 ∧ CheckpointCase_c178_n12_n28_n44.chunkGoal5 ∧ True
def H3 : Prop := CheckpointCase_c178_n12_n28_n44.chunkGoal6 ∧ CheckpointCase_c178_n12_n28_n44.chunkGoal7 ∧ CheckpointCase_c178_n12_n28_n44.chunkGoal8 ∧ True
def H4 : Prop := CheckpointCase_c178_n12_n28_n44.chunkGoal9 ∧ CheckpointCase_c178_n12_n28_n44.chunkGoal10 ∧ CheckpointCase_c178_n12_n28_n44.chunkGoal11 ∧ True

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4
  exact ⟨c178_n12_n28_n44 h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2.1 h2.2.2.1 h3.1 h3.2.1 h3.2.2.1 h4.1 h4.2.1 h4.2.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1
