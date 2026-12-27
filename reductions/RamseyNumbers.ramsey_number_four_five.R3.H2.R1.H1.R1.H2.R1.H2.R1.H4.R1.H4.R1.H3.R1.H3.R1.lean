import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1

open private ReplayGoal checkReplay replay_sound pairPermsOK refutation_sound makeCNF permOK FixedA column coverFixed cubeLeaf cubeSplit replayStream replayStream_sound compressedTrace rawTrace makeRecipeCore recipeReplayStream recipeReplayStream_sound recipe_sound from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1


local instance (a : Nat) : DecidableRel (FixedA a).Adj := by
  intro i j
  change Decidable (i ≠ j ∧ a.testBit (column (max i.val j.val) + min i.val j.val) = true)
  infer_instance

private def ps175 : List (Array (Fin 8)) := [#[0, 1, 2, 3, 4, 5, 6, 7], #[0, 2, 1, 3, 5, 4, 6, 7]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem permsOK175 : ps175.all (permOK (FixedA 237447936)) = true := by decide +kernel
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

private def c175_n12input : List Nat := [0x224001088400200c400440180084030010091002200a0040214008140401042080201410041022008104401100280200450044006008200c01008180204208040141008104201004840220048042009008021201100140200228043000808804101040820204104044010808, 0x11402100180408030080206010500202021040400a080840210101042020048404200480820090100212021001404002280830008105001020500204060040840208102041020208204200840820108100821020a80002184000422800082300010290002016000401c0008, 0x821040a800040a800083080010450002046000406200080a400100a800200b000400e000811200104420020142004104400801880108030020806004020c00814040100888020091004200a008041401004280202808040841008028201080440204088040411008400a010, 0x4280402808080841010028202080440404088080411010400a020011404100180808030100206020500204021040800a08104021020104204004840820048102009020021204100140800228103000820500104050020806004104020820204104020820820084102010820, 0x5001080500210060042040208402041080208210200842020108400821080a800080a800103080020450004046000806200100a400200a800400b000800e001011200204420040142008104401001880208030040806008020c01014040200888040091008200a0100414020, 0x8030080806010020c02014040400888080091010200a020041404004280802808100841020028204080440804088100411020400a040011408100181008030200206040500208021041000a08204021040104208004841020048202009040021208100141000228203000840, 0x1042100048420200484020090800212101001420002284030008805001100500220060044040208802041100208220200844020108800821100a800100a800203080040450008046001006200200a400400a800800b001000e00201120040442008014201010440200188040, 0xa801000b002000e004011200804420100142020104404001880808030100806020020c04014040800888100091020200a040041408004281002808200841040028208080441004088200411040400a080011410100182008030400206080500210021042000a08404021080, 0x104420100284000450804006100200c200081840140088008411000282200208440009088020091000212201001440002288030009005001200500240060048040209002041200208240200848020109000821200a800200a800403080080450010046002006200400a40080, 0x104140100428010085000410a00540020054004018400802280100188020029004002a008002c01000380200448040110808005081004110200062040200c08020181000830200501040022208002441008028200105040010a0800a0210021042000a084020110801022100, 0x488401005080020a100021420014044004208800141100402220020444002088802005100008a200800c40040188001031002801200108240005048020109000821200024240100248010049000109200800a40001148018005002800a00280140030028020105001020a00, 0x800a80001150018006002800c00280180030030020106001020c00104180100430010086000410c005400400540080184010022802002300400310080052010005402000580400070080089010022102000a1040082208000c4100401820040304001060800a021000444200, 0xa1080082210000c4200401840040308001061000a0220004444000488801005100020a200021440014048004209000141200402240020448002089002005200008a400800c8004019000103200280140010828000505002010a00082140002428010025001004a000109400, 0x288110009020801204020240801048100089020005204000640880028108005020400a04010140800828100085020004a040005408800181040030204006040020c080021810a801000a802003080400450080046010006202000a40400058080007010008902002210400, 0x20042202008440101088008211000442200028440003088010111008012200082440500204110040821008100a010200c02040840408048081005010200602041020408104081004810210082040210408801081004210200442040018408800881040110201022040044408, 0x82140008428000485020008a0080114000822800084500120210800442008088420009083000110280022030004411000880a001100a002200a004400c00880140110204022020804400900880410110042022080204402040880108110003022008104400220880014110, 0x1800140880028028005020800a021001400a002800c005004400a00480140050028009005020100a00820140084028100405004080a00210140006028020205002040a00088140005028200105010020a01004140080828004105000220a00014140001828100085001010a0, 0x8020440804088020811002102208010440802088020411001082208008440081088000a1104002220200444008088800411100022220001444000188820009102001220100244004048800209100021220001244000148820005102000a200801440008288180005028000a0, 0x104028004805020080a02010140082028008405010040a00108140003028000505001010a00082140004428000285000030a00101140004228080025000104a0280022018004408800880500110050022041004400a008800c01100240220804044040808804101100120220, 0x4804032840806502100c811201900a4032480406430080c84810192022032024406420180c80130190601032082206402440c81048190109032003206408140c804281904030320206064001c0cc010500600028030005011000a00a00140220028014005001200a00140140, 0xb000033900006690000cc600019c200033240006618000cc8800198900033810006682000ca4200190c40032128006503000c98100191220032224006405800c80700193010032482006482400c822801900d0032841006448200c88840194048032029006440600c802c019, 0x45005201a00a50820148904029110805280900a4052014880c029005805290080a5081014a042029022405201480a49008148601029090205240440a4048814840302900260520c020a41044148048829020905202120a40064148102829008505208060a4040c148003829, 0x411092012212408242480848490019092040a12402142482018490103092000e126c00014e400029a40005318000a6480014c300029910005312000a6820014a4200290c4005212800a50300149810029122005222400a482801480b002900e005260200a49040149048029, 0x40c00926040124488024889004920a009202c0124038024980804924100924120124114024806804942080922410124442024a02404901480922030124016024a4020494204092810812408902480520492402092180412424082490110490122092100c1240098248300849, 0x241011208a0225082044890408940481122030224016044a4020894204112044822490084486010892022112100c224009844820888904031120206226c00024e400049a4000931800127080024c90004986000932200126240024e040049a080092908012431002484a0049, 0x12082128090424052084880c10900582129008425081084811210900a4212480442430088490111090122212100c42400988481049090109212040a4240214848081909b0001139000226900044c600089910011312002252100448620089094011260402244880449808089, 0x4804412840882502110481122090c0241212048240489048403209002641201228240215048081a09b0002139000426300084e10010992002130c00426440084c480109c0802134100425210084862010930202122440424448084807010930102124820424114084a104109, 0x240206218040c424081890110310122062100c0c40098188300831041106201220c408241880848310019062040a0c402141882018310103062000e0c52101048620209094041260408244881049808209241041208a0825082104890420911084128090824406104802c209, 0x860006322000c6240018e040031a08006290800c431001884a003140c006260400c4488018889003120a006202c00c40380189808031241006241200c41140188068031420806224100c4442018a024031014806220300c4016018a402031420406281080c40890188052031, 0x1480a22030144016028a40205142040a28108144089028805205124020a21804144240828901105101220a2100c144009828830085104110a20122144082428808485100190a2040a144021428820185101030a2000e146c00018e400031a40006318000c7080018c900031, 0x24101224120246c00028e400051a4000a31800147080028c90005186000a32200146240028e040051a0800a2908014431002884a005140c00a26040144488028889005120a00a202c0144038028980805124100a24120144114028806805142080a22410144442028a024051, 0x1488222031044016208a10241102248220149044900a08860141109028224045044048a08840341100268220c030441046088048c11020982202130440066088102c1100858220807044040e088003c11b0001234800246480048e040091a08012260402448280489808091, 0x850c20806184040c308003861b0008239001046900208c600411c2008230c01046440208c480411c0808234101045210208862041140c08226041044488208889041120a082202c1044038208980841124108224121044114208806841142088222411044442208a024411, 0x1600c201c0184c04030920806120900c208a0184034030a10406112080c2221018501203080a406110180c200b0185081030a04206102240c20148184900830860106109020c24044184048830840306100260c20c02184104430804886102090c202121840064308102861, 0x101824200b0485081090a04212102242420148484900890848112120222420244484201890820892100912420412484042490800c9210205242010a484100c908003921b0000c34800186240030d04006148400c21880184250030a06006130200c224401844480309050061, 0x60184208230840246108104c21010984200330840816108042c2104038420207084001e10d800121a4002432400486180090c8801218900243810048682009084a012130202422440484448090905012100e02426020484904090904812100d0242241048444209080a4121, 0xc40842128108503021098104211220842224108482821080b042100e084260210849042109048421045084201a1085082210890442111088428091084052210880c42100588429009085021210811242100a48424805084300a10848142120228420245084201a108013421, 0x1208882221110501222080a4441101888200b1105081220a04244102248820149104900a20848144120228820245104201a208013441060188208231040246208104c41010988200331040816208042c4104038820207104001e20d800421a4008432201086240210a420421, 0x19302040a6040214c082019810103302000e606c00220e400441a4008838401106480220c30044191008831201107020220d04044148408821881104250220a060441302088224411044482209050441016088201c1104c042209208441209088208a1104034220a104441, 0x92003030c006064400c0c480181c0803034100604c080c0889018120a030202c06040380c09808181241030241206040340c08904181110830202906044060c0802c181408430204486040290c09201181090230240446040488c08403181041130201226040824c08084981, 0x24105024120a04114140806828142085022410a0444214080a4281101850200b0a05081140a04228102245020148a04300940848128120225020244a041805408208a8100915020412a04042540800ca810205502010aa04100d408081a81b00030348006063000c0e100181, 0x9026024044c04048980801330106016020822c040245808104b0101096020032c040815808042b0104036020206c04001d80d800281a4005031800a06180140c88028189005034100a0431014084a028140c05026040a04488140889028120a050202c0a040381409808281, 0x9072000a0e4000c1cd800301a4006032400c06180180c88030189006038100c06820180a06030130206022440c044481809050301016060201c0c04c041809208301209060208a0c04034180890430111086020290c04406180802c30142046028108c040891808052301, 0xc007240400e440801c8110039006007240200e440401c8208039009007200a00e500201c8804039020807202100e401201c800c039400407210080e408101c8042039002407240040e420081c8201039010207200440e400181c8200839020107202020e402041c8008839, 0x60b2080216408042c808085900810b2002216400242c800285900030b380000e680001cc800039300007310000e520001cc200039240007218000e608001ca10003912000720c000e604001c8880039090007301000e502001c9040039404007210800e411001c80a0039, 0x40800b2410016501002c842005904400b2028016403002c881005902200b2014016401802c900805910100b2082016402402c802805940080b2201016408202c808405900480b2003016500102c840205902040b2010816400902c900105908020b2080416404082c8011059, 0x110d200121a40014348001869c000133400026520004cc2000990c00132840026418004cc080099404013200c026480084c8401099c0000b3400016640002c980005988000b2900016610002c92000590c000b3040016508002c890005906000b3020016424002cc040059, 0x1400d201801a4408034811006900a00d200c01a4804034880806904100d201201a4014034a00406910080d204101a4042034802406900180d280081a4201034810206900840d200481a4800834840106904020d202041a4008834800306904010d204021a40404348040869, 0x5025280104a44020948104129010825200904a4006094a002129080425204084a40210948012129200225210044a410089480811290022252000c4a4c00034a40006924000d218001a5080034890006906000d222001a4240034a04006920800d280801a42100348220069, 0x41031280106240820c4800c189400431210086240810c48012189080231208046240088c48003189020131380004a4c00094a400129840025218004a6080094a100129060025302004a6020094a020129084025208804a40500948810129022025200c04a44040948208129, 0x10105120820a25002144880428900485120030a25001144840228920025121004a241009448081289002251380006268000c49800189880031290006261000c492001890c0031304006250800c48900189060031302006260200c4a020189044031220406240880c48030189, 0x10106120820c24014184a00430910086120410c24042184802430900186128008c24201184810230900846120048c24800984840130904026120204c24001984980028948005124800a24300144a10028912005120c00a25010144842028904405120280a244081448030289, 0x2080e202101c4012038800c07102040e200481c4800838820107101020e200441c4001838820087102010e202021c4020438800887100090e2000a1c4000c3892003090c006128400c24180184a02030908406120880c24050184806030920206122040c240881848030309, 0x10186201030c40046188004c31000586200070c6800038c80007130000e310001c4900038890007106000e302001c4440038c04007120800e208801c4050038806007120200e220401c4088038809007100a00e200c01c4804038880807104100e201201c40140388804071, 0x84086208810c40502189010431102086204410c40482188050431006086240210c44042188208431009086200a10c50022188804431020886202110c4012218800c431400486204090c40212188012431200286210050c4100a1880814310022862000d0c41006188100c31, 0x2088a20091144006228a00245102048a20109144009228900145100228a2000d1441006288100c5101018a201031440046288004c5100058a20007147000218d000431900086260010c6200218c200431240086304010c4180218c080431090086301010c4820218a020431, 0x1018c201031840046308004c6100058c20007187000228d00045190008a26001146200228c20045106008a30201146020228904045140408a21081144110228901045110208a20441144048228805045100608a24021144404228820845100908a200a11450022288804451, 0x8408c20881184050230806046120208c22041184088230809046100a08c200c1184804230880846104108c20121184014230880446102088c20211184012230800c46140048c20409184021230801246120028c21005184100a30808146100228c2000d1841006308100c61, 0x10f34000e064001c0c10038181007022200e060201c0904038120207022040e040881c0809038100a07022020e040241c0880438102087020210e040211c0900138101027020044e041005c08100b8101017020102e040045c08001b8124008c20c011842402309040461, 0x88e200091c4000a388000c7180007128000e248001c4880038908007120800e240801c4802038900207120020e240021c48002389000271300001e500003c900007910000f210001e410003c810007901000f201001e401003c801007900100f200101e400103c8001079, 0x208038001007010100e010201c0400038040007000000e000800c020c0180018030102006010400c00080180808030081006000200c040001804000300000067f3d00b7e7e01700011c5000238900047110008e208011c4080238808047100808e200811c40082388008471, 0x440038048007001000e021e01c0438038007007010d00e011a01c0430038046007000c00e021601c022c038085007008a00e021201c0224038004807010800e011001c0020038083807008700e020c01c0218038003007010500e010a01c0410038042007000400e010601c, 0x21404800280901040120108024001004808180900830120006024040804804100900020120202024020404800080901000120100024000004800c007011700e012e01c025803808a807009500e012801c0050038089807009300e022401c0248038009007011100e012201c, 0x48048088809009101202200240240048008009010f012011e024003c048087009008e012001c0240434048046809000d01202180240230048006009010b012011602404280480450090109012011202404200480440090107012010e02404180480430090006012020a024, 0x41c05804380b0106016010c02c001805808280b0085016000a02c021005804180b0003016020402c020805800100b0081016000202c040005804000b00000160032024046004804c0090018012022e024025804808a80900950120228024025004808980900930120224024, 0x21006804180d010201a0104034040406804080d008001a0000034005405804a00b0093016012402c044405800880b0090016002002c043c05804780b010e016021a02c023405804600b010b016011602c002c05808500b008a016021202c022405808400b0088016001002c, 0xc07804100f010101e010203c000407808000f008001e002a034045006804980d009201a0122034004406808800d009001a0020034043c06804780d010e01a011a034043006804580d010a01a0112034022006808380d008701a000e034041806808280d008501a000a034, 0x24807804880f009001e002003c023c07800780f010e01e011c03c003807808680f008d01e001a03c043007804600f000c01e021603c022807808480f008901e021003c022007808380f008701e020c03c021807808280f000501e020803c021007800200f010301e010603c, 0x234088006811010c02201180440030088085811008b022021404402240880840110088022010e04404180880430110105022010a0440210088041811000302202040440008088080811008102202000440200088000011001801e012e03c045807808a80f009401e012603c, 0x41c0980438130007026010c04c02140980028130084026020604c020c0980018130102026000404c04040980408130100026010004c000009800c0110117022022c044045408804a011009302201240440244088048011010f022001e0440438088047011000e022021a044, 0x98130092026002404c02440980088130110026012004c0040098087813008f026021c04c0238098046813010c026021604c022c098085013008a026021204c02240980048130108026011004c]


namespace CheckpointCase_c175_n12
private def coreWords_0 : List Nat := [0x1f0160043, 0x1901a0043, 0x1b01a0043, 0x1f01a0043, 0x1d0360043, 0xf00e00c3, 0x1f00e00c3, 0x1301200c3, 0x1d01200c3, 0x1f01200c3, 0x1301a00c3, 0x1901a00c3, 0x1301e00c3, 0x1901e00c3, 0x1500e0143, 0x1b00e0143, 0x1f00e0143, 0x110120143, 0x1f0120143, 0x1901a0143, 0x1b01a0143, 0x150220143, 0x1b0220143, 0x1902a0143, 0x1501601c3, 0x1f01601c3, 0x1501e01c3, 0x1d0160243, 0x1f0160243, 0x130220243, 0x1d02a02c3, 0x1b0260343, 0x1302203c3, 0x1502203c3, 0x1902a03c3, 0x1b0260443, 0x1d02a0443, 0x1d0360443, 0x1d0320543, 0x370560843, 0x3d0560843, 0x3f0560843, 0x3905a0843, 0x3b05a0843, 0x3f05a0843, 0x3906e0843, 0x3b06e0843, 0x3d0720843, 0x3d0760843, 0x2f04e08c3, 0x3f04e08c3, 0x3305208c3, 0x3d05208c3, 0x3f05208c3, 0x3305a08c3, 0x3905a08c3, 0x3f05a08c3, 0x3305e08c3, 0x3905e08c3, 0x3d07208c3, 0x3504e0943, 0x3b04e0943, 0x3f04e0943, 0x310520943, 0x3f0520943, 0x3905a0943, 0x3b05a0943, 0x3f05a0943, 0x350620943, 0x3b0620943, 0x3906a0943, 0x3505609c3, 0x3705609c3, 0x3f05609c3, 0x3505e09c3, 0x3705e09c3, 0x3b06e09c3, 0x370560a43, 0x3d0560a43, 0x3f0560a43, 0x330620a43, 0x3d0620a43, 0x370660a43, 0x3d06a0ac3, 0x3b0660b43, 0x330620bc3, 0x350620bc3, 0x370660bc3, 0x3906a0bc3, 0x3906e0bc3, 0x3b0660c43, 0x3d06a0c43, 0x3d0760c43, 0x3b06e0cc3, 0x3d0720d43, 0x570961043, 0x5d0961043, 0x5f0961043, 0x5909a1043, 0x5b09a1043, 0x5f09a1043, 0x590ae1043, 0x5b0ae1043, 0x5d0b21043, 0x5d0b61043, 0x4f08e10c3, 0x5f08e10c3, 0x5309210c3, 0x5d09210c3, 0x5f09210c3, 0x5309a10c3, 0x5909a10c3, 0x5f09a10c3, 0x5309e10c3, 0x5909e10c3, 0x5d0b210c3, 0x5508e1143, 0x5b08e1143, 0x5f08e1143, 0x510921143]
private def coreWords_1 : List Nat := [0x5f0921143, 0x5909a1143, 0x5b09a1143, 0x5f09a1143, 0x550a21143, 0x5b0a21143, 0x590aa1143, 0x5509611c3, 0x5709611c3, 0x5f09611c3, 0x5509e11c3, 0x5709e11c3, 0x5b0ae11c3, 0x570961243, 0x5d0961243, 0x5f0961243, 0x530a21243, 0x5d0a21243, 0x570a61243, 0x5d0aa12c3, 0x5b0a61343, 0x530a213c3, 0x550a213c3, 0x570a613c3, 0x590aa13c3, 0x590ae13c3, 0x5b0a61443, 0x5d0aa1443, 0x5d0b61443, 0x5b0ae14c3, 0x5d0b21543, 0x770d61843, 0x7d0d61843, 0x7f0d61843, 0x790da1843, 0x7b0da1843, 0x7f0da1843, 0x790ee1843, 0x7b0ee1843, 0x7d0f21843, 0x7d0f61843, 0x6f0ce18c3, 0x7f0ce18c3, 0x730d218c3, 0x7d0d218c3, 0x7f0d218c3, 0x730da18c3, 0x790da18c3, 0x7f0da18c3, 0x730de18c3, 0x790de18c3, 0x7d0f218c3, 0x750ce1943, 0x7b0ce1943, 0x7f0ce1943, 0x710d21943, 0x7f0d21943, 0x790da1943, 0x7b0da1943, 0x7f0da1943, 0x750e21943, 0x7b0e21943, 0x790ea1943, 0x750d619c3, 0x770d619c3, 0x7f0d619c3, 0x750de19c3, 0x770de19c3, 0x7b0ee19c3, 0x770d61a43, 0x7d0d61a43, 0x7f0d61a43, 0x730e21a43, 0x7d0e21a43, 0x770e61a43, 0x7d0ea1ac3, 0x7b0e61b43, 0x730e21bc3, 0x750e21bc3, 0x770e61bc3, 0x790ea1bc3, 0x790ee1bc3, 0x7b0e61c43, 0x7d0ea1c43, 0x7d0f61c43, 0x7b0ee1cc3, 0x7d0f21d43, 0x971162043, 0x9d1162043, 0x9f1162043, 0x9911a2043, 0x9b11a2043, 0x9f11a2043, 0x9912e2043, 0x9b12e2043, 0x9d1322043, 0x9d1362043, 0x8f10e20c3, 0x9f10e20c3, 0x9311220c3, 0x9d11220c3, 0x9f11220c3, 0x9311a20c3, 0x9911a20c3, 0x9f11a20c3, 0x9311e20c3, 0x9911e20c3, 0x9d13220c3, 0x9510e2143, 0x9b10e2143, 0x9f10e2143, 0x911122143, 0x9f1122143, 0x9911a2143, 0x9b11a2143, 0x9f11a2143, 0x951222143, 0x9b1222143, 0x9912a2143, 0x9511621c3]
private def coreWords_2 : List Nat := [0x9711621c3, 0x9f11621c3, 0x9511e21c3, 0x9711e21c3, 0x9b12e21c3, 0x971162243, 0x9d1162243, 0x9f1162243, 0x931222243, 0x9d1222243, 0x971262243, 0x9d12a22c3, 0x9b1262343, 0x9312223c3, 0x9512223c3, 0x9712623c3, 0x9912a23c3, 0x9912e23c3, 0x9b1262443, 0x9d12a2443, 0x9d1362443, 0x9b12e24c3, 0x9d1322543, 0xb71562843, 0xbd1562843, 0xbf1562843, 0xb915a2843, 0xbb15a2843, 0xbf15a2843, 0xb916e2843, 0xbb16e2843, 0xbd1722843, 0xbd1762843, 0xaf14e28c3, 0xbf14e28c3, 0xb315228c3, 0xbd15228c3, 0xb315a28c3, 0xb915a28c3, 0xb315e28c3, 0xb915e28c3, 0xbd17228c3, 0xb514e2943, 0xbb14e2943, 0xbf14e2943, 0xb11522943, 0xbf1522943, 0xb915a2943, 0xbb15a2943, 0xbf15a2943, 0xb51622943, 0xbb1622943, 0xb916a2943, 0xb515629c3, 0xb715629c3, 0xbf15629c3, 0xb515e29c3, 0xb715e29c3, 0xbb16e29c3, 0xb71562a43, 0xbd1562a43, 0xbf1562a43, 0xb31622a43, 0xbd1622a43, 0xb71662a43, 0xbd16a2ac3, 0xbb1662b43, 0xb31622bc3, 0xb51622bc3, 0xb71662bc3, 0xb916a2bc3, 0xb916e2bc3, 0xbd16a2c43, 0xbd1762c43, 0xbb16e2cc3, 0xbd1722d43, 0xd71963043, 0xdd1963043, 0xdf1963043, 0xd919a3043, 0xdb19a3043, 0xdf19a3043, 0xd91ae3043, 0xdb1ae3043, 0xdd1b23043, 0xdd1b63043, 0xcf18e30c3, 0xdf18e30c3, 0xd319230c3, 0xdd19230c3, 0xdf19230c3, 0xd319a30c3, 0xd919a30c3, 0xdf19a30c3, 0xd319e30c3, 0xd919e30c3, 0xdd1b230c3, 0xd518e3143, 0xdb18e3143, 0xdf18e3143, 0xd11923143, 0xdf1923143, 0xd919a3143, 0xdb19a3143, 0xdf19a3143, 0xd51a23143, 0xdb1a23143, 0xd91aa3143, 0xd519631c3, 0xd719631c3, 0xdf19631c3, 0xd519e31c3, 0xd719e31c3, 0xdb1ae31c3, 0xd71963243, 0xdd1963243, 0xdf1963243, 0xd31a23243, 0xdd1a23243, 0xd71a63243]
private def coreWords_3 : List Nat := [0xdd1aa32c3, 0xdb1a63343, 0xd31a233c3, 0xd51a233c3, 0xd71a633c3, 0xd91aa33c3, 0xd91ae33c3, 0xdb1a63443, 0xdd1aa3443, 0xdd1b63443, 0xdb1ae34c3, 0xdd1b23543, 0xf71d63843, 0xfd1d63843, 0xff1d63843, 0xf91da3843, 0xfb1da3843, 0xff1da3843, 0xf91ee3843, 0xfb1ee3843, 0xfd1f23843, 0xfd1f63843, 0xef1ce38c3, 0xff1ce38c3, 0xf31d238c3, 0xfd1d238c3, 0xff1d238c3, 0xf31da38c3, 0xf91da38c3, 0xff1da38c3, 0xf31de38c3, 0xf91de38c3, 0xfd1f238c3, 0xf51ce3943, 0xfb1ce3943, 0xff1ce3943, 0xf11d23943, 0xff1d23943, 0xf91da3943, 0xfb1da3943, 0xff1da3943, 0xf51e23943, 0xfb1e23943, 0xf91ea3943, 0xf51d639c3, 0xf71d639c3, 0xff1d639c3, 0xf51de39c3, 0xf71de39c3, 0xfb1ee39c3, 0xf71d63a43, 0xfd1d63a43, 0xff1d63a43, 0xf31e23a43, 0xfd1e23a43, 0xf71e63a43, 0xfd1ea3ac3, 0xfb1e63b43, 0xf31e23bc3, 0xf51e23bc3, 0xf91ea3bc3, 0xf91ee3bc3, 0xfb1e63c43, 0xfd1ea3c43, 0xfd1f63c43, 0xfb1ee3cc3, 0xfd1f23d43, 0x758e10160044, 0x768e101a0044, 0x7c8e10320044, 0x7d8e10360044, 0x7f8e103e0044, 0x738e300e00c4, 0x748e301200c4, 0x768e301a00c4, 0x778e301e00c4, 0x798e302600c4, 0x7c8e303200c4, 0x7e8e303a00c4, 0x7f8e303e00c4, 0x738e500e0144, 0x748e50120144, 0x768e501a0144, 0x788e50220144, 0x7a8e502a0144, 0x7d8e50360144, 0x7f8e503e0144, 0x758e701601c4, 0x778e701e01c4, 0x7a8e702a01c4, 0x7d8e703601c4, 0x7f8e703e01c4, 0x758e90160244, 0x788e90220244, 0x798e90260244, 0x7f8e903e0244, 0x7a8eb02a02c4, 0x7e8eb03a02c4, 0x798ed0260344, 0x7c8ed0320344, 0x7d8ed0360344, 0x788ef02203c4, 0x798ef02603c4, 0x7a8ef02a03c4, 0x7c8ef03203c4, 0x798f10260444, 0x7a8f102a0444, 0x7d8f10360444, 0x7d8f303604c4, 0x7c8f50320544, 0x568a105a0844, 0x5b8a106e0844, 0x598a306608c4, 0x538a504e0944, 0x548a50520944, 0x568a505a0944, 0x588a50620944, 0x5a8a506a0944, 0x5c8a50720944, 0x5d8a50760944]
private def coreWords_4 : List Nat := [0x558a705609c4, 0x578a705e09c4, 0x5a8a706a09c4, 0x558a90560a44, 0x598a90660a44, 0x5b8a906e0a44, 0x5e8a907a0a44, 0x5a8ab06a0ac4, 0x5b8ab06e0ac4, 0x598ad0660b44, 0x5c8ad0720b44, 0x5d8ad0760b44, 0x598af0660bc4, 0x598b10660c44, 0x5a8b106a0c44, 0x5b8b306e0cc4, 0x5c8b50720d44, 0x5e8b507a0d44, 0x5c8b70720dc4, 0x5d8b70760dc4, 0x5e8bb07a0ec4, 0x6f8c307e08c4, 0x6a8c506a0944, 0x6f8c507e0944, 0x698cd0660b44, 0x458810961044, 0x4688109a1044, 0x4b8810ae1044, 0x4e8810ba1044, 0x4488309210c4, 0x4688309a10c4, 0x4788309e10c4, 0x498830a610c4, 0x4e8830ba10c4, 0x4388508e1144, 0x448850921144, 0x4688509a1144, 0x488850a21144, 0x4a8850aa1144, 0x4c8850b21144, 0x4d8850b61144, 0x4f8850be1144, 0x4588709611c4, 0x4788709e11c4, 0x4a8870aa11c4, 0x4b8870ae11c4, 0x458890961244, 0x498890a61244, 0x4b8890ae1244, 0x4e8890ba1244, 0x4a88b0aa12c4, 0x4b88b0ae12c4, 0x4e88b0ba12c4, 0x4988d0a61344, 0x4988f0a613c4, 0x4a88f0aa13c4, 0x4b88f0ae13c4, 0x498910a61444, 0x4a8910aa1444, 0x4d8910b61444, 0x4e8910ba1444, 0x4b8930ae14c4, 0x4e8950ba1544, 0x4c8970b215c4, 0x4e8990ba1644, 0x4e89b0ba16c4, 0x668c109a1044, 0x6b8c10ae1044, 0x6e8c10ba1044, 0x6f8c10be1044, 0x638c308e10c4, 0x648c309210c4, 0x668c309a10c4, 0x678c309e10c4, 0x698c30a610c4, 0x6c8c30b210c4, 0x6e8c30ba10c4, 0x6f8c30be10c4, 0x638c508e1144, 0x648c50921144, 0x668c509a1144, 0x688c50a21144, 0x6a8c50aa1144, 0x6d8c50b61144, 0x6f8c50be1144, 0x658c709611c4, 0x6a8c70aa11c4, 0x6f8c70be11c4, 0x698c90a61244, 0x6b8c90ae1244, 0x6e8c90ba1244, 0x6f8c90be1244, 0x6a8cb0aa12c4, 0x6b8cb0ae12c4, 0x6e8cb0ba12c4, 0x6f8cb0be12c4, 0x698cd0a61344, 0x6c8cd0b21344, 0x6d8cd0b61344, 0x6f8cd0be1344, 0x6a8cf0aa13c4, 0x698d10a61444, 0x6a8d10aa1444, 0x6e8d10ba1444, 0x6b8d30ae14c4, 0x6c8d50b21544, 0x6e8d50ba1544, 0x6c8d70b215c4, 0x6e8d90ba1644, 0x568a10da1844, 0x5e8a10fa1844, 0x568a30da18c4, 0x598a30e618c4, 0x538a50ce1944, 0x548a50d21944, 0x568a50da1944, 0x588a50e21944, 0x5a8a50ea1944, 0x558a70d619c4, 0x558a90d61a44]
private def coreWords_5 : List Nat := [0x598a90e61a44, 0x5e8a90fa1a44, 0x5a8ab0ea1ac4, 0x5b8ab0ee1ac4, 0x5e8ab0fa1ac4, 0x5f8ab0fe1ac4, 0x598ad0e61b44, 0x5c8ad0f21b44, 0x598af0e61bc4, 0x5a8af0ea1bc4, 0x5b8b30ee1cc4, 0x5d8b30f61cc4, 0x5c8b50f21d44, 0x5e8b50fa1d44, 0x5c8b70f21dc4, 0x5e8bb0fa1ec4, 0x7f8eb17e2ac4, 0x48088100040040006, 0x60088100100040006, 0x68088100140040006, 0x5c0901000e0080006, 0x64090100120080006, 0x500981000800c0006, 0x600981001000c0006, 0x640981001200c0006, 0x5c0a01000e0100006, 0x680a0100140100006, 0x680c8100140240006, 0x540901100a0080086, 0xd8120220080085, 0x600a8110100140086, 0x740a81101a0140086, 0xd8180220200085, 0xd81a0220280085, 0x740d01101a0280086, 0x5c0a81200e0140106, 0x640a8120120140106, 0x780b81201c01c0106, 0x780c81201c0240106, 0xf01b0240380105, 0x580a01300c0100186, 0x700a0130180100186, 0x600b0130100180186, 0x780b01301c0180186, 0x700c0130180200186, 0x700c8130180240186, 0x780c81301c0240186, 0x5c0b01400e0180206, 0x680b0140140180206, 0x740b81401a01c0206, 0x740d01401a0280206, 0x740e01401a0300206, 0x5c0b01500e0180286, 0x600b0150100180286, 0x700c0150180200286, 0x700c8150180240286, 0x740e01501a0300286, 0x780b81601c01c0306, 0xd81802c0200305, 0xd81a02c0280305, 0xf01b02c0380305, 0x7c0e81701e0340386, 0x7c0f01701e0380386, 0xf81b03003c0405, 0x7c0e01801e0300406, 0x7c0d01901e0280486, 0x7c0e01901e0300486, 0x7c0f01901e0380486, 0xf81b03403c0505, 0x7c0e81a01e0340506, 0xf81e03603c0705, 0x7c0e81c01e0340606, 0x88108200040040006, 0xa0108200100040006, 0xa8108200140040006, 0x9c1102000e0080006, 0xa4110200120080006, 0x901182000800c0006, 0xa01182001000c0006, 0xa41182001200c0006, 0x9c1202000e0100006, 0xa8120200140100006, 0xa8148200140240006, 0x941102100a0080086, 0x158220420080085, 0xa0128210100140086, 0xb41282101a0140086, 0x158280420200085, 0x1582a0420280085, 0xb41502101a0280086, 0x9c1282200e0140106, 0xa4128220120140106, 0xb81382201c01c0106, 0xb81482201c0240106, 0x1702b0440380105, 0x981202300c0100186, 0xb0120230180100186, 0xa0130230100180186, 0xb81302301c0180186, 0xb0140230180200186, 0xb0148230180240186, 0xb81482301c0240186, 0x9c1302400e0180206, 0xa8130240140180206, 0xb41382401a01c0206, 0xb41502401a0280206, 0xb41602401a0300206, 0x9c1302500e0180286, 0xa0130250100180286, 0xb41382501a01c0286, 0xb0140250180200286, 0xb0148250180240286, 0xb41602501a0300286, 0xb81382601c01c0306, 0x1582804c0200305, 0x1582a04c0280305, 0x1702b04c0380305, 0xbc1682701e0340386, 0x1782b05003c0405, 0xbc1602801e0300406]
private def coreWords_6 : List Nat := [0xbc1502901e0280486, 0xbc1602901e0300486, 0x1782b05403c0505, 0xbc1682a01e0340506, 0x1782e05603c0705, 0xbc1682c01e0340606, 0xc8188300040040006, 0xe0188300100040006, 0xe8188300140040006, 0xdc1903000e0080006, 0xe4190300120080006, 0xd01983000800c0006, 0xe01983001000c0006, 0xe41983001200c0006, 0xdc1a03000e0100006, 0xe81a0300140100006, 0xe81c8300140240006, 0xd41903100a0080086, 0x1d8320620080085, 0xe01a8310100140086, 0xf41a83101a0140086, 0x1d8380620200085, 0x1d83a0620280085, 0xf41d03101a0280086, 0xdc1a83200e0140106, 0xe41a8320120140106, 0xf81b83201c01c0106, 0xf81c83201c0240106, 0x1f03b0640380105, 0xd81a03300c0100186, 0xf01a0330180100186, 0xe01b0330100180186, 0xf81b03301c0180186, 0xf01c0330180200186, 0xf01c8330180240186, 0xf81c83301c0240186, 0xdc1b03400e0180206, 0xe81b0340140180206, 0xf41b83401a01c0206, 0xf41d03401a0280206, 0xf41e03401a0300206, 0xdc1b03500e0180286, 0xe01b0350100180286, 0xf41b83501a01c0286, 0xf01c0350180200286, 0xf01c8350180240286, 0xf41e03501a0300286, 0xf81b83601c01c0306, 0x1d83806c0200305, 0x1d83a06c0280305, 0x1f03b06c0380305, 0xfc1e83701e0340386, 0xfc1f03701e0380386, 0x1f83b07003c0405, 0xfc1e03801e0300406, 0xfc1d03901e0280486, 0xfc1e03901e0300486, 0xfc1f03901e0380486, 0x1f83b07403c0505, 0xfc1e83a01e0340506, 0x1f83e07603c0705, 0xfc1e83c01e0340606, 0x120208400100040006, 0x128208400140040006, 0x128220400140100006, 0x1142104100a0080086, 0x258420820080085, 0x1342284101a0140086, 0x2584a0820280085, 0x1342504101a0280086, 0x124228420120140106, 0x1382484201c0240106, 0x2704b0840380105, 0x1182204300c0100186, 0x130220430180100186, 0x1382304301c0180186, 0x130248430180240186, 0x1382484301c0240186, 0x128230440140180206, 0x1342504401a0280206, 0x1342604401a0300206, 0x130248450180240286, 0x1342604501a0300286, 0x2584808c0200305, 0x2584a08c0280305, 0x2704b08c0380305, 0x2784b09003c0405, 0x13c2604801e0300406, 0x2784b09403c0505, 0x13c2684a01e0340506, 0x2784e09603c0705, 0x13c2684c01e0340606, 0x160288500100040006, 0x15c2905000e0080006, 0x164290500120080006, 0x1602985001000c0006, 0x1642985001200c0006, 0x1542905100a0080086, 0x2d8520a20080085, 0x1602a8510100140086, 0x1742a85101a0140086, 0x2d85a0a20280085, 0x1742d05101a0280086, 0x15c2a85200e0140106, 0x1642a8520120140106, 0x1782c85201c0240106, 0x2f05b0a40380105, 0x1582a05300c0100186, 0x1702a0530180100186, 0x1602b0530100180186, 0x1782b05301c0180186, 0x1702c8530180240186, 0x1782c85301c0240186, 0x1682b0540140180206, 0x1742d05401a0280206, 0x1742e05401a0300206, 0x15c2b05500e0180286, 0x1702c0550180200286, 0x1702c8550180240286, 0x1742e05501a0300286]
private def coreWords_7 : List Nat := [0x2d85a0ac0280305, 0x2f05b0ac0380305, 0x17c2e85701e0340386, 0x17c2f05701e0380386, 0x2f85b0b003c0405, 0x17c2e05801e0300406, 0x17c2d05901e0280486, 0x17c2e05901e0300486, 0x17c2f05901e0380486, 0x2f85b0b403c0505, 0x2f85e0b603c0705, 0x17c2e85c01e0340606, 0x1a0308600100040006, 0x19c3106000e0080006, 0x19c3206000e0100006, 0x1943106100a0080086, 0x358620c20080085, 0x1a0328610100140086, 0x358680c20200085, 0x3586a0c20280085, 0x1a4328620120140106, 0x1b83386201c01c0106, 0x1b83486201c0240106, 0x3706b0c40380105, 0x1983206300c0100186, 0x1b0320630180100186, 0x1b83306301c0180186, 0x1b0340630180200186, 0x1b0348630180240186, 0x1b83486301c0240186, 0x1a8330640140180206, 0x1b43506401a0280206, 0x1b43606401a0300206, 0x1b0348650180240286, 0x1b43606501a0300286, 0x358680cc0200305, 0x3586a0cc0280305, 0x3706b0cc0380305, 0x88108200240440806, 0xa0108200300440806, 0xa8108200340440806, 0x9c1102002e0480806, 0xa4110200320480806, 0x901182002804c0806, 0xa01182003004c0806, 0xa41182003204c0806, 0x9c1202002e0500806, 0xa8120200340500806, 0xa8148200340640806, 0x941102102a0480886, 0xac110210360480886, 0xa0128210300540886, 0xb41282103a0540886, 0xac140210360600886, 0xac150210360680886, 0xb41502103a0680886, 0x9c1282202e0540906, 0xa4128220320540906, 0xb81382203c05c0906, 0xb81482203c0640906, 0xb81582203c06c0906, 0x981202302c0500986, 0xb0120230380500986, 0xa0130230300580986, 0xb81302303c0580986, 0xb0140230380600986, 0xb0148230380640986, 0xb81482303c0640986, 0x9c1302402e0580a06, 0xa8130240340580a06, 0xb41382403a05c0a06, 0xb41502403a0680a06, 0xb41602403a0700a06, 0x9c1302502e0580a86, 0xa0130250300580a86, 0xb41382503a05c0a86, 0xb0140250380600a86, 0xb0148250380640a86, 0xb41602503a0700a86, 0xb81382603c05c0b06, 0xac140260360600b06, 0xac150260360680b06, 0xb81582603c06c0b06, 0xbc1682703e0740b86, 0xbc1702703e0780b86, 0xbc1582803e06c0c06, 0xbc1602803e0700c06, 0xbc1502903e0680c86, 0xbc1602903e0700c86, 0xbc1702903e0780c86, 0xbc1582a03e06c0d06, 0xbc1682a03e0740d06, 0xbc1702b03e0780d86, 0xbc1682c03e0740e06, 0xc8188300240440806, 0xe0188300300440806, 0xe8188300340440806, 0xdc1903002e0480806, 0xe4190300320480806, 0xd01983002804c0806, 0xe01983003004c0806, 0xe41983003204c0806, 0xdc1a03002e0500806, 0xe81a0300340500806, 0xe81c8300340640806, 0xd41903102a0480886, 0xec190310360480886, 0xe01a8310300540886, 0xf41a83103a0540886, 0xec1c0310360600886, 0xec1d0310360680886, 0xf41d03103a0680886, 0xdc1a83202e0540906, 0xe41a8320320540906, 0xf81b83203c05c0906, 0xf81c83203c0640906, 0xf81d83203c06c0906, 0xd81a03302c0500986, 0xf01a0330380500986, 0xe01b0330300580986]
private def coreWords_8 : List Nat := [0xf81b03303c0580986, 0xf01c0330380600986, 0xf01c8330380640986, 0xf81c83303c0640986, 0xdc1b03402e0580a06, 0xe81b0340340580a06, 0xf41b83403a05c0a06, 0xf41d03403a0680a06, 0xf41e03403a0700a06, 0xdc1b03502e0580a86, 0xe01b0350300580a86, 0xf41b83503a05c0a86, 0xf01c0350380600a86, 0xf01c8350380640a86, 0xf41e03503a0700a86, 0xf81b83603c05c0b06, 0xec1c0360360600b06, 0xec1d0360360680b06, 0xf81d83603c06c0b06, 0xfc1e83703e0740b86, 0xfc1f03703e0780b86, 0xfc1d83803e06c0c06, 0xfc1e03803e0700c06, 0xfc1d03903e0680c86, 0xfc1e03903e0700c86, 0xfc1f03903e0780c86, 0xfc1d83a03e06c0d06, 0xfc1e83a03e0740d06, 0xfc1f03b03e0780d86, 0xfc1e83c03e0740e06, 0x1342384403a05c0a06, 0x1342504403a0680a06, 0x1342604403a0700a06, 0x1342384503a05c0a86, 0x1342604503a0700a86, 0x13c2684703e0740b86, 0x13c2704703e0780b86, 0x13c2604903e0700c86, 0x13c2684a03e0740d06, 0x13c2684c03e0740e06, 0x1c8388700240440806, 0x1e0388700300440806, 0x1e8388700340440806, 0x1dc3907002e0480806, 0x1e4390700320480806, 0x1d03987002804c0806, 0x1e03987003004c0806, 0x1e43987003204c0806, 0x1dc3a07002e0500806, 0x1e83a0700340500806, 0x1e83c8700340640806, 0x1d43907102a0480886, 0x1ec390710360480886, 0x1e03a8710300540886, 0x1f43a87103a0540886, 0x1ec3c0710360600886, 0x1ec3d0710360680886, 0x1f43d07103a0680886, 0x1dc3a87202e0540906, 0x1e43a8720320540906, 0x1f83c87203c0640906, 0x1d83a07302c0500986, 0x1f03a0730380500986, 0x1e03b0730300580986, 0x1f83b07303c0580986, 0x1f03c0730380600986, 0x1f03c8730380640986, 0x1f83c87303c0640986, 0x1dc3b07402e0580a06, 0x1e83b0740340580a06, 0x1f43b87403a05c0a06, 0x1f43d07403a0680a06, 0x1f43e07403a0700a06, 0x1dc3b07502e0580a86, 0x1e03b0750300580a86, 0x1f43b87503a05c0a86, 0x1f03c0750380600a86, 0x1f03c8750380640a86, 0x1f43e07503a0700a86, 0x1f83b87603c05c0b06, 0x1ec3d0760360680b06, 0x1f83d87603c06c0b06, 0x1fc3e87703e0740b86, 0x1fc3f07703e0780b86, 0x1fc3d87803e06c0c06, 0x1fc3e07803e0700c06, 0x1fc3d07903e0680c86, 0x1fc3f07903e0780c86, 0x1fc3d87a03e06c0d06, 0x1fc3e87a03e0740d06, 0x1fc3f07b03e0780d86, 0x1fc3e87c03e0740e06, 0xc8188300440841006, 0xe0188300500841006, 0xe8188300540841006, 0xdc1903004e0881006, 0xe4190300520881006, 0xd01983004808c1006, 0xe01983005008c1006, 0xe41983005208c1006, 0xdc1a03004e0901006, 0xe81a0300540901006, 0xe81c8300540a41006, 0xd41903104a0881086, 0xec190310560881086, 0xe01a8310500941086, 0xf41a83105a0941086, 0xec1c0310560a01086, 0xec1d0310560a81086, 0xf41d03105a0a81086, 0xdc1a83204e0941106, 0xe41a8320520941106, 0xf81b83205c09c1106, 0xf81c83205c0a41106, 0xd81a03304c0901186, 0xf01a0330580901186, 0xe01b0330500981186, 0xf81b03305c0981186, 0xf01c0330580a01186, 0xf01c8330580a41186]
private def coreWords_9 : List Nat := [0xf81c83305c0a41186, 0xdc1b03404e0981206, 0xe81b0340540981206, 0xf41b83405a09c1206, 0xf41d03405a0a81206, 0xf41e03405a0b01206, 0xdc1b03504e0981286, 0xe01b0350500981286, 0xf41b83505a09c1286, 0xf01c0350580a01286, 0xf01c8350580a41286, 0xf41e03505a0b01286, 0xf81b83605c09c1306, 0xec1c0360560a01306, 0xec1d0360560a81306, 0xf81d83605c0ac1306, 0xfc1e83705e0b41386, 0xfc1d83805e0ac1406, 0xfc1e83a05e0b41506, 0xfc1e83c05e0b41606, 0x148288500440841006, 0x168288500540841006, 0x15c2905004e0881006, 0x164290500520881006, 0x1502985004808c1006, 0x1602985005008c1006, 0x1642985005208c1006, 0x15c2a05004e0901006, 0x1682a0500540901006, 0x16c290510560881086, 0x1602a8510500941086, 0x1742a85105a0941086, 0x16c2c0510560a01086, 0x1742d05105a0a81086, 0x15c2a85204e0941106, 0x1642a8520520941106, 0x1782b85205c09c1106, 0x1782c85205c0a41106, 0x1582a05304c0901186, 0x1702a0530580901186, 0x1602b0530500981186, 0x1702c0530580a01186, 0x1702c8530580a41186, 0x15c2b05404e0981206, 0x1742b85405a09c1206, 0x1742d05405a0a81206, 0x1742e05405a0b01206, 0x15c2b05504e0981286, 0x1742b85505a09c1286, 0x1702c0550580a01286, 0x1702c8550580a41286, 0x1742e05505a0b01286, 0x16c2c0560560a01306, 0x17c2e85705e0b41386, 0x17c2f05705e0b81386, 0x17c2d85805e0ac1406, 0x17c2e05805e0b01406, 0x17c2d05905e0a81486, 0x17c2e05905e0b01486, 0x17c2e85a05e0b41506, 0x17c2e85c05e0b41606, 0x1c8388700440841006, 0x1e0388700500841006, 0x1e8388700540841006, 0x1dc3907004e0881006, 0x1e4390700520881006, 0x1d03987004808c1006, 0x1e03987005008c1006, 0x1e43987005208c1006, 0x1dc3a07004e0901006, 0x1e83a0700540901006, 0x1e83c8700540a41006, 0x1d43907104a0881086, 0x1ec390710560881086, 0x1e03a8710500941086, 0x1f43a87105a0941086, 0x1ec3c0710560a01086, 0x1ec3d0710560a81086, 0x1f43d07105a0a81086, 0x1dc3a87204e0941106, 0x1e43a8720520941106, 0x1f83b87205c09c1106, 0x1f83d87205c0ac1106, 0x1d83a07304c0901186, 0x1f03a0730580901186, 0x1e03b0730500981186, 0x1f83b07305c0981186, 0x1f03c0730580a01186, 0x1f03c8730580a41186, 0x1f83c87305c0a41186, 0x1dc3b07404e0981206, 0x1e83b0740540981206, 0x1f43b87405a09c1206, 0x1f43d07405a0a81206, 0x1f43e07405a0b01206, 0x1dc3b07504e0981286, 0x1e03b0750500981286, 0x1f43b87505a09c1286, 0x1f03c0750580a01286, 0x1f03c8750580a41286, 0x1f43e07505a0b01286, 0x1f83b87605c09c1306, 0x1ec3c0760560a01306, 0x1ec3d0760560a81306, 0x1f83d87605c0ac1306, 0x1fc3d87805e0ac1406, 0x1fc3e07805e0b01406, 0x1fc3e87a05e0b41506, 0x1fc3e87c05e0b41606, 0x1c8388700640c41806, 0x1e0388700700c41806, 0x1e8388700740c41806, 0x1dc3907006e0c81806, 0x1e4390700720c81806, 0x1d0398700680cc1806, 0x1e0398700700cc1806, 0x1e4398700720cc1806, 0x1dc3a07006e0d01806, 0x1e83a0700740d01806, 0x1e83c8700740e41806]
private def coreWords_10 : List Nat := [0x1d43907106a0c81886, 0x1ec390710760c81886, 0x1e03a8710700d41886, 0x1f43a87107a0d41886, 0x1ec3c0710760e01886, 0x1f43d07107a0e81886, 0x1dc3a87206e0d41906, 0x1e43a8720720d41906, 0x1f83b87207c0dc1906, 0x1f83c87207c0e41906, 0x1d83a07306c0d01986, 0x1f03a0730780d01986, 0x1e03b0730700d81986, 0x1f83b07307c0d81986, 0x1f03c0730780e01986, 0x1f03c8730780e41986, 0x1f83c87307c0e41986, 0x1dc3b07406e0d81a06, 0x1e83b0740740d81a06, 0x1f43b87407a0dc1a06, 0x1f43d07407a0e81a06, 0x1f43e07407a0f01a06, 0x1dc3b07506e0d81a86, 0x1e03b0750700d81a86, 0x1f43b87507a0dc1a86, 0x1f03c0750780e01a86, 0x1f03c8750780e41a86, 0x1f43e07507a0f01a86, 0x1f83b87607c0dc1b06, 0x1ec3c0760760e01b06, 0x1ec3d0760760e81b06, 0x1f83d87607c0ec1b06, 0x1fc3e87707e0f41b86, 0x1fc3f07707e0f81b86, 0x1fc3d87807e0ec1c06, 0x1fc3e07807e0f01c06, 0x1fc3d07907e0e81c86, 0x1fc3e07907e0f01c86, 0x1fc3f07907e0f81c86, 0x1fc3e87a07e0f41d06, 0x1fc3f07b07e0f81d86, 0x1fc3e87c07e0f41e06, 0x148288500841042006, 0x160288500901042006, 0x168288500941042006, 0x15c2905008e1082006, 0x164290500921082006, 0x1502985008810c2006, 0x1602985009010c2006, 0x1642985009210c2006, 0x15c2a05008e1102006, 0x1682a0500941102006, 0x16c290510961082086, 0x1602a8510901142086, 0x1742a85109a1142086, 0x16c2c0510961202086, 0x1742d05109a1282086, 0x15c2a85208e1142106, 0x1642a8520921142106, 0x1782b85209c11c2106, 0x1582a05308c1102186, 0x1702a0530981102186, 0x1602b0530901182186, 0x1702c0530981202186, 0x1702c8530981242186, 0x15c2b05408e1182206, 0x1742b85409a11c2206, 0x1742d05409a1282206, 0x1742e05409a1302206, 0x15c2b05508e1182286, 0x1602b0550901182286, 0x1742b85509a11c2286, 0x1702c0550981202286, 0x1742e05509a1302286, 0x17c2e85709e1342386, 0x17c2f05709e1382386, 0x17c2d85809e12c2406, 0x17c2e05809e1302406, 0x17c2d05909e1282486, 0x17c2e05909e1302486, 0x17c2f05909e1382486, 0x17c2d85a09e12c2506, 0x17c2e85a09e1342506, 0x17c2e85c09e1342606, 0x1a0308600901042006, 0x1a8308600941042006, 0x19c3106008e1082006, 0x1a4310600921082006, 0x1903186008810c2006, 0x1a03186009010c2006, 0x1a43186009210c2006, 0x19c3206008e1102006, 0x1a8320600941102006, 0x1a8348600941242006, 0x1a0328610901142086, 0x1b43286109a1142086, 0x1ac340610961202086, 0x1ac350610961282086, 0x19c3286208e1142106, 0x1a4328620921142106, 0x1b83386209c11c2106, 0x1b83486209c1242106, 0x1983206308c1102186, 0x1b0320630981102186, 0x1a0330630901182186, 0x1b0340630981202186, 0x1b0348630981242186, 0x1b83486309c1242186, 0x19c3306408e1182206, 0x1a8330640941182206, 0x1b43386409a11c2206, 0x1b43506409a1282206, 0x1b43606409a1302206, 0x19c3306508e1182286, 0x1a0330650901182286, 0x1b43386509a11c2286, 0x1b0340650981202286, 0x1b0348650981242286, 0x1b43606509a1302286, 0x1b83386609c11c2306]
private def coreWords_11 : List Nat := [0x1ac340660961202306, 0x1ac350660961282306, 0x1bc3686709e1342386, 0x1bc3586809e12c2406, 0x1bc3606809e1302406, 0x1bc3506909e1282486, 0x1bc3586a09e12c2506, 0x1bc3686a09e1342506, 0x1bc3686c09e1342606, 0x188308600a41442806, 0x1a0308600b01442806, 0x1a8308600b41442806, 0x19c310600ae1482806, 0x1a4310600b21482806, 0x190318600a814c2806, 0x1a0318600b014c2806, 0x1a4318600b214c2806, 0x19c320600ae1502806, 0x1a8320600b41502806, 0x1a8348600b41642806, 0x194310610aa1482886, 0x1a0328610b01542886, 0x1b4328610ba1542886, 0x1ac340610b61602886, 0x19c328620ae1542906, 0x1a4328620b21542906, 0x1b8338620bc15c2906, 0x1b8348620bc1642906, 0x198320630ac1502986, 0x1b0320630b81502986, 0x1a0330630b01582986, 0x1b0340630b81602986, 0x1b0348630b81642986, 0x19c330640ae1582a06, 0x1a8330640b41582a06, 0x1b4338640ba15c2a06, 0x1b4350640ba1682a06, 0x1b4360640ba1702a06, 0x19c330650ae1582a86, 0x1a0330650b01582a86, 0x1b4338650ba15c2a86, 0x1b0340650b81602a86, 0x1b0348650b81642a86, 0x1b4360650ba1702a86, 0x1b8338660bc15c2b06, 0x1bc368670be1742b86, 0x1bc370670be1782b86, 0x1bc358680be16c2c06, 0x1bc360680be1702c06, 0x1bc350690be1682c86, 0x1bc360690be1702c86, 0x1bc3686a0be1742d06, 0x1bc3686c0be1742e06, 0x84100110200040006, 0x88100120200080006, 0x8c1001302000c0006, 0x90100140200100006, 0x9c1001702001c0006, 0xa0100180200200006, 0xa4100190200240006, 0xa81001a0200280006, 0x88108120220080086, 0x94108150220140086, 0xa0108180220200086, 0xa81081a0220280086, 0x158210360440085, 0xb41081d0220340086, 0x94110150240140106, 0x9c1101702401c0106, 0xa4110190240240106, 0x158220360480105, 0xb81101e0240380106, 0x90118140260100186, 0x98118160260180186, 0xa0118180260200186, 0xa4118190260240186, 0xb01181c0260300186, 0xb81181e0260380186, 0x98120160280180206, 0x9c1201702801c0206, 0xa81201a0280280206, 0xb01201c0280300206, 0xb41201d0280340206, 0x981281602a0180286, 0xa41281902a0240286, 0xb01281c02a0300286, 0xb41281d02a0340286, 0x9c1301702c01c0306, 0xa01301802c0200306, 0xa81301a02c0280306, 0x158260360580305, 0xb81301e02c0380306, 0xb41381d02e0340386, 0xb81381e02e0380386, 0xbc1381f02e03c0386, 0x158280360600405, 0xb01401c0300300406, 0xbc1401f03003c0406, 0xa81481a0320280486, 0xb01481c0320300486, 0xb81481e0320380486, 0xbc1481f03203c0486, 0x1582a0360680505, 0xb41501d0340340506, 0xbc1501f03403c0506, 0x1702b03c06c0705, 0x1782b03e06c0785, 0xb41601d0380340606, 0xbc1601f03803c0606, 0xbc1681f03a03c0686, 0xbc1701f03c03c0706, 0xc4180110200040006, 0xc8180120200080006, 0xcc1801302000c0006, 0xd0180140200100006, 0xdc1801702001c0006, 0xe0180180200200006, 0xe4180190200240006, 0xe81801a0200280006, 0xc8188120220080086]
private def coreWords_12 : List Nat := [0xd4188150220140086, 0xe0188180220200086, 0xe81881a0220280086, 0x1d8310360440085, 0xf41881d0220340086, 0xd4190150240140106, 0xdc1901702401c0106, 0xe4190190240240106, 0x1d8320360480105, 0xf81901e0240380106, 0xd0198140260100186, 0xd8198160260180186, 0xe0198180260200186, 0xe4198190260240186, 0xf01981c0260300186, 0xf81981e0260380186, 0xd81a0160280180206, 0xdc1a01702801c0206, 0xe81a01a0280280206, 0xf01a01c0280300206, 0xf41a01d0280340206, 0xd81a81602a0180286, 0xdc1a81702a01c0286, 0xe41a81902a0240286, 0xf01a81c02a0300286, 0xdc1b01702c01c0306, 0xe01b01802c0200306, 0xe81b01a02c0280306, 0x1d8360360580305, 0xf81b01e02c0380306, 0xf41b81d02e0340386, 0xf81b81e02e0380386, 0xfc1b81f02e03c0386, 0x1d8380360600405, 0xfc1c01f03003c0406, 0xe81c81a0320280486, 0xf01c81c0320300486, 0xf81c81e0320380486, 0xfc1c81f03203c0486, 0x1d83a0360680505, 0xf41d01d0340340506, 0xfc1d01f03403c0506, 0x1f03b03c06c0705, 0x1f83b03e06c0785, 0xf41e01d0380340606, 0xfc1e01f03803c0606, 0xfc1e81f03a03c0686, 0xfc1f01f03c03c0706, 0x258410360440085, 0x1342081d0220340086, 0x1182281602a0180286, 0x1382301e02c0380306, 0x13c2401f03003c0406, 0x1282481a0320280486, 0x1382481e0320380486, 0x2584a0360680505, 0x13c2501f03403c0506, 0x2704b03c06c0705, 0x13c2681f03a03c0686, 0x13c2701f03c03c0706, 0xc4180210400040006, 0xc8180220400080006, 0xcc1802304000c0006, 0xd0180240400100006, 0xdc1802704001c0006, 0xe0180280400200006, 0xe4180290400240006, 0xe81802a0400280006, 0xc8188220420080086, 0xd4188250420140086, 0xe0188280420200086, 0xe81882a0420280086, 0x1d8310560840085, 0xf41882d0420340086, 0xd4190250440140106, 0xdc1902704401c0106, 0xe4190290440240106, 0x1d8320560880105, 0xf81902e0440380106, 0xd0198240460100186, 0xd8198260460180186, 0xe0198280460200186, 0xe4198290460240186, 0xf01982c0460300186, 0xf81982e0460380186, 0xd81a0260480180206, 0xdc1a02704801c0206, 0xe81a02a0480280206, 0xf01a02c0480300206, 0xf41a02d0480340206, 0xd81a82604a0180286, 0xdc1a82704a01c0286, 0xe41a82904a0240286, 0xf01a82c04a0300286, 0xdc1b02704c01c0306, 0xe01b02804c0200306, 0xe81b02a04c0280306, 0x1d8360560980305, 0xf81b02e04c0380306, 0xf41b82d04e0340386, 0xf81b82e04e0380386, 0x1d8380560a00405, 0xf01c02c0500300406, 0xe81c82a0520280486, 0xf01c82c0520300486, 0xf81c82e0520380486, 0x1d83a0560a80505, 0xf41d02d0540340506, 0x1f03b05c0ac0705, 0xf41e02d0580340606, 0x148288220420080086, 0x154288250420140086, 0x160288280420200086, 0x1682882a0420280086, 0x2d8510560840085, 0x1742882d0420340086, 0x154290250440140106, 0x15c2902704401c0106, 0x164290290440240106, 0x2d8520560880105]
private def coreWords_13 : List Nat := [0x1782902e0440380106, 0x150298240460100186, 0x158298260460180186, 0x160298280460200186, 0x164298290460240186, 0x1702982c0460300186, 0x1782982e0460380186, 0x1582a0260480180206, 0x1682a02a0480280206, 0x1702a02c0480300206, 0x1582a82604a0180286, 0x1642a82904a0240286, 0x1702a82c04a0300286, 0x1602b02804c0200306, 0x1682b02a04c0280306, 0x2d8560560980305, 0x1782b02e04c0380306, 0x17c2b82f04e03c0386, 0x17c2c02f05003c0406, 0x1682c82a0520280486, 0x1782c82e0520380486, 0x17c2c82f05203c0486, 0x2d85a0560a80505, 0x17c2d02f05403c0506, 0x2f05b05c0ac0705, 0x1742e02d0580340606, 0x17c2f02f05c03c0706, 0x164280490800240006, 0x148288420820080086, 0x154288450820140086, 0x1682884a0820280086, 0x2d8510961040085, 0x154290450840140106, 0x164290490840240106, 0x2d8520961080105, 0x1782904e0840380106, 0x150298440860100186, 0x164298490860240186, 0x1782984e0860380186, 0x1682a04a0880280206, 0x1582a84608a0180286, 0x1642a84908a0240286, 0x1702a84c08a0300286, 0x1682b04a08c0280306, 0x1782b04e08c0380306, 0x17c2b84f08e03c0386, 0x17c2c04f09003c0406, 0x1682c84a0920280486, 0x1702c84c0920300486, 0x1782c84e0920380486, 0x17c2c84f09203c0486, 0x2d85a0961280505, 0x1742d04d0940340506, 0x17c2d04f09403c0506, 0x2f05b09c12c0705, 0x2f85b09e12c0785, 0x1742e04d0980340606, 0x17c2e84f09a03c0686, 0x17c2f04f09c03c0706, 0x194308450820140086, 0x1a0308480820200086, 0x1a83084a0820280086, 0x358610961040085, 0x1b43084d0820340086, 0x358620961080105, 0x1b83104e0840380106, 0x190318440860100186, 0x198318460860180186, 0x1b03184c0860300186, 0x1b83184e0860380186, 0x1a83204a0880280206, 0x1b03204c0880300206, 0x1983284608a0180286, 0x1b03284c08a0300286, 0x1a03304808c0200306, 0x1a83304a08c0280306, 0x358660961180305, 0x1b83304e08c0380306, 0x1a83484a0920280486, 0x1b03484c0920300486, 0x1b83484e0920380486, 0x3586a0961280505, 0x1b43504d0940340506, 0x3706b09c12c0705, 0x1b43604d0980340606, 0x188308520a20080086, 0x1a0308580a20200086, 0x1a83085a0a20280086, 0x358610b61440085, 0x1b43085d0a20340086, 0x194310550a40140106, 0x19c310570a401c0106, 0x1a4310590a40240106, 0x358620b61480105, 0x1b83105e0a40380106, 0x190318540a60100186, 0x198318560a60180186, 0x1a0318580a60200186, 0x1a4318590a60240186, 0x1b03185c0a60300186, 0x1b83185e0a60380186, 0x198320560a80180206, 0x1a83205a0a80280206, 0x1b03205c0a80300206, 0x198328560aa0180286, 0x1a4328590aa0240286, 0x1b03285c0aa0300286, 0x1b43285d0aa0340286, 0x19c330570ac01c0306, 0x1a0330580ac0200306, 0x1a83305a0ac0280306, 0x358660b61580305, 0x1b83305e0ac0380306, 0x1a83485a0b20280486, 0x1b83485e0b20380486, 0x3586a0b61680505, 0x1b43505d0b40340506, 0xc4180210400440806, 0xc8180220400480806, 0xcc1802304004c0806]
private def coreWords_14 : List Nat := [0xd0180240400500806, 0xdc1802704005c0806, 0xe0180280400600806, 0xe4180290400640806, 0xe81802a0400680806, 0xc8188220420480886, 0xd4188250420540886, 0xe0188280420600886, 0xe81882a0420680886, 0xf41882d0420740886, 0xd4190250440540906, 0xe4190290440640906, 0xd0198240460500986, 0xd8198260460580986, 0xe0198280460600986, 0xe4198290460640986, 0xf01982c0460700986, 0xd81a0260480580a06, 0xdc1a02704805c0a06, 0xe81a02a0480680a06, 0xf01a02c0480700a06, 0xf41a02d0480740a06, 0xd81a82604a0580a86, 0xdc1a82704a05c0a86, 0xe01a82804a0600a86, 0xe41a82904a0640a86, 0xf01a82c04a0700a86, 0xf41a82d04a0740a86, 0xdc1b02704c05c0b06, 0xe01b02804c0600b06, 0xe81b02a04c0680b06, 0xf41b82d04e0740b86, 0xfc1b82f04e07c0b86, 0xf01c02c0500700c06, 0xfc1c02f05007c0c06, 0xe81c82a0520680c86, 0xf01c82c0520700c86, 0xf41d02d0540740d06, 0xfc1d82f05607c0d86, 0xf41e02d0580740e06, 0xfc1e02f05807c0e06, 0xfc1e82f05a07c0e86, 0x1c4380210400440806, 0x1c8380220400480806, 0x1cc3802304004c0806, 0x1d0380240400500806, 0x1dc3802704005c0806, 0x1e0380280400600806, 0x1e4380290400640806, 0x1e83802a0400680806, 0x1c8388220420480886, 0x1d4388250420540886, 0x1e0388280420600886, 0x1e83882a0420680886, 0x1ec3882b04206c0886, 0x1f43882d0420740886, 0x1d4390250440540906, 0x1dc3902704405c0906, 0x1e4390290440640906, 0x1f83902e0440780906, 0x1d0398240460500986, 0x1d8398260460580986, 0x1e0398280460600986, 0x1e4398290460640986, 0x1f03982c0460700986, 0x1f83982e0460780986, 0x1d83a0260480580a06, 0x1dc3a02704805c0a06, 0x1e83a02a0480680a06, 0x1f03a02c0480700a06, 0x1f43a02d0480740a06, 0x1d83a82604a0580a86, 0x1dc3a82704a05c0a86, 0x1e03a82804a0600a86, 0x1e43a82904a0640a86, 0x1f03a82c04a0700a86, 0x1f43a82d04a0740a86, 0x1e03b02804c0600b06, 0x1e83b02a04c0680b06, 0x1ec3b02b04c06c0b06, 0x1f83b02e04c0780b06, 0x1f43b82d04e0740b86, 0x1fc3b82f04e07c0b86, 0x1ec3c02b05006c0c06, 0x1fc3c02f05007c0c06, 0x1e83c82a0520680c86, 0x1fc3c82f05207c0c86, 0x1f43d02d0540740d06, 0x1fc3d02f05407c0d06, 0x1fc3d82f05607c0d86, 0x1f43e02d0580740e06, 0x1fc3e02f05807c0e06, 0x1fc3e82f05a07c0e86, 0x1fc3f02f05c07c0f06, 0x1c4380310600440806, 0x1c8380320600480806, 0x1cc3803306004c0806, 0x1d0380340600500806, 0x1dc3803706005c0806, 0x1e0380380600600806, 0x1e4380390600640806, 0x1e83803a0600680806, 0x1c8388320620480886, 0x1d4388350620540886, 0x1f43883d0620740886, 0x1d4390350640540906, 0x1dc3903706405c0906, 0x1e4390390640640906, 0x1f83903e0640780906, 0x1d0398340660500986, 0x1d8398360660580986, 0x1e4398390660640986, 0x1f03983c0660700986, 0x1f83983e0660780986, 0x1d83a0360680580a06, 0x1dc3a03706805c0a06, 0x1e83a03a0680680a06, 0x1f03a03c0680700a06, 0x1f43a03d0680740a06, 0x1d83a83606a0580a86]
private def coreWords_15 : List Nat := [0x1dc3a83706a05c0a86, 0x1e03a83806a0600a86, 0x1e43a83906a0640a86, 0x1f03a83c06a0700a86, 0x1f43a83d06a0740a86, 0x1e83b03a06c0680b06, 0x1ec3b03b06c06c0b06, 0x1f83b03e06c0780b06, 0x1f43b83d06e0740b86, 0x1fc3b83f06e07c0b86, 0x1fc3c03f07007c0c06, 0x1e83c83a0720680c86, 0x1fc3d03f07407c0d06, 0x1fc3d83f07607c0d86, 0x1f43e03d0780740e06, 0x1fc3e03f07807c0e06, 0x1fc3e83f07a07c0e86, 0x1fc3f03f07c07c0f06, 0x1c4380310600841006, 0x1c8380320600881006, 0x1cc3803306008c1006, 0x1d0380340600901006, 0x1dc3803706009c1006, 0x1e0380380600a01006, 0x1e4380390600a41006, 0x1e83803a0600a81006, 0x1c8388320620881086, 0x1d4388350620941086, 0x1e0388380620a01086, 0x1e83883a0620a81086, 0x1ec3883b0620ac1086, 0x1f43883d0620b41086, 0x1d4390350640941106, 0x1dc3903706409c1106, 0x1e4390390640a41106, 0x1f83903e0640b81106, 0x1d0398340660901186, 0x1d8398360660981186, 0x1e0398380660a01186, 0x1e4398390660a41186, 0x1f03983c0660b01186, 0x1d83a0360680981206, 0x1dc3a03706809c1206, 0x1e83a03a0680a81206, 0x1f03a03c0680b01206, 0x1f43a03d0680b41206, 0x1d83a83606a0981286, 0x1dc3a83706a09c1286, 0x1e03a83806a0a01286, 0x1e43a83906a0a41286, 0x1f03a83c06a0b01286, 0x1f43a83d06a0b41286, 0x1dc3b03706c09c1306, 0x1e03b03806c0a01306, 0x1e83b03a06c0a81306, 0x1ec3b03b06c0ac1306, 0x1f43b83d06e0b41386, 0x1ec3c03b0700ac1406, 0x1e83c83a0720a81486, 0x1f43d03d0740b41506, 0x184300510a01042006, 0x190300540a01102006, 0x19c300570a011c2006, 0x1a0300580a01202006, 0x1a4300590a01242006, 0x1a83005a0a01282006, 0x194308550a21142086, 0x1a0308580a21202086, 0x1b43085d0a21342086, 0x19c310570a411c2106, 0x1a0318580a61202186, 0x1a4318590a61242186, 0x1b03185c0a61302186, 0x19c320570a811c2206, 0x1b03205c0a81302206, 0x19c328570aa11c2286, 0x1a0328580aa1202286, 0x1a4328590aa1242286, 0x1b03285c0aa1302286, 0x1b43285d0aa1342286, 0x1b43385d0ae1342386, 0x1bc3385f0ae13c2386, 0x1b03405c0b01302406, 0x1bc3405f0b013c2406, 0x1bc3485f0b213c2486, 0x1bc3605f0b813c2606, 0x1bc3685f0ba13c2686, 0x300400400004, 0x310420440084, 0x320440480104, 0x3304604c0184, 0x340480500204, 0x3504a0540284, 0x3604c0580304, 0x3704e05c0384, 0x380500600404, 0x390520640484, 0x3a0540680504, 0x760ac0d83, 0x3c0580700604, 0x3d05a0740684, 0x3e05c0780704, 0x3f05e07c0784, 0x610a21040084, 0x620a41080104, 0x630a610c0184, 0x640a81100204, 0x650aa1140284, 0x660ac1180304, 0x690b21240484, 0x6a0b41280504, 0xd616c2583, 0x6c0b81300604, 0x6d0ba1340684, 0x6e0bc1380704, 0x6f0be13c0784, 0x700600800804, 0x710620840884, 0x720640880904, 0x7306608c0984]
private def coreWords_16 : List Nat := [0x740680900a04, 0x7506a0940a84, 0x7606c0980b04, 0x7706e09c0b84, 0x780700a00c04, 0x790720a40c84, 0x7a0740a80d04, 0x7c0780b00e04, 0x7d07a0b40e84, 0x7e07c0b80f04, 0x7f07e0bc0f84, 0x1c0340600a01201802804006008008b, 0x1e0380680c0140240300500800c008b, 0x7e1782, 0x1000bc0f83, 0x5f07e4003, 0x10107a1703, 0x809020b80f04, 0x8085d07a4084, 0x1030761683, 0x819040b40e84, 0x8185b0764104, 0x1050721603, 0x829060b00e04, 0x10706e1583, 0x3a0682, 0x17e0380683, 0x1d0365f83, 0xbf9800380684, 0xbf81d0366004, 0x3020642, 0x1813040603, 0x1833080603, 0x18502a0483, 0xc29860280484, 0xc28150266184, 0xc39880280484, 0xc38150266204, 0x18901a0283, 0xc498a0180284, 0xc480d0166284, 0xc598c0180284, 0xc580d0166304, 0x18d0120103, 0xc698e0100104, 0xc680900a6384, 0x18f00e0083, 0xc799000c0084, 0xc78070066404, 0xc89920100104, 0xc880900a6484, 0xc999400c0084, 0xc98070066504, 0x19507a0e83, 0xca9960780e84, 0xca83d0766584, 0xcb9980780e84, 0xcb83d0766604, 0x1990720d83, 0xcc83906e6684, 0xcd83906e6704, 0x19d06a0c83, 0xce99e0680c84, 0xce8350666784, 0xcf9a00680c84, 0xcf8350666804, 0x1a105a0a83, 0xd09a20580a84, 0xd082d0566884, 0xd19a40580a84, 0xd182d0566904, 0x1a50520903, 0xd29a60500904, 0xd39a804c0884, 0xd38270466a04, 0xd49aa0500904, 0xd59ac04c0884, 0xd58270466b04, 0x1ad0ba1683, 0x3e0402, 0x23c03c0403, 0x1f0228f03, 0x23d03a0083, 0x11ea3e0380084, 0x11e81d0068f84, 0x23f0360183, 0x11fa400340184, 0x11f81b00e9004, 0x24102a0303, 0x120a420280304, 0x12081501a9084, 0x2430260283, 0x121a440240284, 0x1218130169104, 0x2450220783, 0x122a4603c0404, 0x12281f0229184, 0x24701e0003, 0x123a4801c0004, 0x12380f0029204, 0x124a4a0280304, 0x12481501a9284, 0x125a4c0240284, 0x1258130169304, 0x126a4e0340184, 0x12681b00e9384, 0x127a500380084, 0x12781d0069404, 0x128a5201c0004, 0x12880f0029484, 0x25307e0c03, 0x129a5407c0c04, 0x12983f0629504, 0x25507a0883, 0x12aa560780884, 0x12a83d0469584, 0x2570760983, 0x12ba580740984, 0x12b83b04e9604, 0x25906a0b03]
private def coreWords_17 : List Nat := [0x12ca5a0680b04, 0x12c83505a9684, 0x25b0660a83, 0x12da5c0640a84, 0x12d8330569704, 0x12ea5e07c0c04, 0x12e83f0629784, 0x25f05e0803, 0x12f82f0429804, 0x130a620680b04, 0x13083505a9884, 0x131a640640a84, 0x1318330569904, 0x132a660740984, 0x13283b04e9984, 0x133a680780884, 0x13482f0429a84, 0x26b0be1403, 0x135a6c0bc1404, 0x13585f0a29b04, 0x26d0ba1083, 0x3e0402, 0x2fa03c0403, 0x1f022be83, 0x2fb03a0183, 0x17dafc0380184, 0x2fd0360083, 0x17eafe0340084, 0x17e81b006bf84, 0x5fe0642, 0x2ff6000603, 0x3016040603, 0x30302a0283, 0x181b040280284, 0x181815016c104, 0x3050260303, 0x182b060240304, 0x18281301ac184, 0x183b0803c0404, 0x18381f022c204, 0x30901e0003, 0x184b0a01c0004, 0x18480f002c284, 0x185b0c0240304, 0x18581301ac304, 0x186b0e0280284, 0x186815016c384, 0x30f0120103, 0x187b100100104, 0x18780900ac404, 0x188b120380184, 0x189b140100104, 0x18980900ac504, 0x18a81b006c584, 0x18bb1801c0004, 0x18b80f002c604, 0x31907e0c03, 0x18cb1a07c0c04, 0x31b07a0983, 0x18d83d04ec704, 0x18eb1e0740884, 0x18fb200700d84, 0x190b220700d84, 0x32306a0a83, 0x3e0382, 0x3f803c0383, 0x1fcbfa0380684, 0x1fc81d036fe84, 0x1fdbfc0380684, 0x1fd81d036ff04, 0x1febfe0300104, 0x3ff8000203, 0x40102a0303, 0x200c020280304, 0x20081501b0084, 0x2018130170104, 0x4050220003, 0x202c060200004, 0x2028110030184, 0x203c0803c0384, 0x204c0a0280304, 0x2058130170304, 0x40d81c0203, 0x2078070070404, 0x208c120300104, 0x2098070070504, 0x20ac160200004, 0x20a8110030584, 0x41707e0b83, 0x20bc1807c0b84, 0x20b83f05f0604, 0x41907a0e83, 0x20cc1a0780e84, 0x20dc1c0780e84, 0x20ec1e0700904, 0x20f8370530804, 0x42106a0b03, 0x4f603c0383, 0x1f01f3d83, 0x4f70320203, 0x27bcf80300204, 0x27b8190133e04, 0x4f99f40103, 0x4fb02a0283, 0x27dcfc0280284, 0x27d8150173f04, 0x4fd0260303, 0x27ecfe0240304, 0x27e81301b3f84, 0x4ff0220003, 0x27f8110034004, 0x280d0203c0384, 0x28081f01f4084, 0x281d040240304, 0x28181301b4104, 0x282d060280284, 0x2828150174184, 0x283d080300204, 0x2838190134204, 0x509a140103]
private def coreWords_18 : List Nat := [0x2858110034304, 0x50d07e0b83, 0x286d0e07c0b84, 0x28683f05f4384, 0x50f0720a03, 0x287d100700a04, 0x2878390534404, 0x51106e0903, 0x288d1206c0904, 0x28883704b4484, 0x51306a0a83, 0x289d140680a84, 0x5150660b03, 0x28ad160640b04, 0x28bd180600804, 0x28cd1a07c0b84, 0x28dd1c0640b04, 0x28ed1e0680a84, 0x28f8390534804, 0x29083704b4884, 0x291d240600804, 0x5250be1383, 0x3e0002, 0x5b403c0003, 0x1f0036d03, 0x2dadb60380184, 0x2da81d00f6d84, 0x5b70360083, 0x2db81b0076e04, 0x5b90320103, 0x2dcdba0300104, 0x5bbb780203, 0x2dedbe0200384, 0x2de81101f6f84, 0x2dfdc00200384, 0x2df81101f7004, 0x5c1b840203, 0x2e1dc40380184, 0x2e181d00f7104, 0x2e2dc60300104, 0x2e381b0077204, 0x2e4dca03c0004, 0x2e481f0037284, 0x5cb07e0803, 0x2e5dcc07c0804, 0x2e583f0437304, 0x5cd07a0983, 0x2e6dce0780984, 0x2e683d04f7384, 0x5cf0760883, 0x2e7dd00740884, 0x2e783b0477404, 0x5d10720903, 0x2e883904b7484, 0x2e9dd406c0a04, 0x2eadd60600b84, 0x2ebdd80600b84, 0x2ecdda06c0a04, 0x2edddc0780984, 0x2ee83904b7784, 0x2ef83b0477804, 0x2f083f0437884, 0x5e30be1003, 0x3e0002, 0x67203c0003, 0x1f0039c83, 0x339e740380084, 0x33981d0079d04, 0x6750360183, 0x33a81b00f9d84, 0x6770320203, 0x33be780300204, 0x33b8190139e04, 0x679cf40103, 0x67b02a0483, 0x33de7c0280484, 0x33ee7e0280484, 0x67f0220383, 0x33fe800200384, 0x33f81101fa004, 0x340e820200384, 0x34081101fa084, 0x68301a0283, 0x341e840180284, 0x34180d017a104, 0x342e860180284, 0x34280d017a184, 0x343e880300204, 0x343819013a204, 0x34481b00fa284, 0x68bd180103, 0x346e8e0380084, 0x34681d007a384, 0x347e9003c0004, 0x34781f003a404, 0x69107e0803, 0x348e9207c0804, 0x34883f043a484, 0x69307a0883, 0x349e940780884, 0x6950760983, 0x34ae960740984, 0x6970720a03]
private def coreWords : List Nat := coreWords_0 ++ coreWords_1 ++ coreWords_2 ++ coreWords_3 ++ coreWords_4 ++ coreWords_5 ++ coreWords_6 ++ coreWords_7 ++ coreWords_8 ++ coreWords_9 ++ coreWords_10 ++ coreWords_11 ++ coreWords_12 ++ coreWords_13 ++ coreWords_14 ++ coreWords_15 ++ coreWords_16 ++ coreWords_17 ++ coreWords_18
private def coreClauses := coreWords.map fun w => (unpackEntry 0 11 w).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem coreEq : makeRecipeCore 237447936 0 ps175 [(11, false)] 2263 c175_n12input = coreClauses := by decide +kernel

private def tree0 : Clauses := loadBalancedAux (coreClauses.headD (0,0)) 12 coreClauses

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tree0Valid {v} (hv : ∀ c ∈ makeRecipeCore 237447936 0 ps175 [(11, false)] 2263 c175_n12input, CheckpointKernel.validCl v c) :
    tree0.All (CheckpointKernel.validCl v) := by
  rw [coreEq] at hv
  unfold tree0
  exact loadBalancedAux_all (hv _ (by decide +kernel)) _ _ hv

private def patchWords0_0 : List Nat := [0x3e0342003, 0x5f0b215c278401b, 0x27c4280c0100185024, 0x3a0442025, 0x7c0189811021850d2, 0xd71a62744a8bc16c2d05901c028048b0d3, 0x2f85a0b215c27850d5, 0x1f1682c84a08c02402070d7, 0x34c6489612020850e2, 0x17da3d03a03c40ed, 0x37c610ac1502985000a00800890fe, 0xdd1aa25c498bc16c2d05901c028048b102, 0x9f12e224420120140107103, 0x1be3146600c010018610a, 0xbb14207c310b, 0x3646281f1682c84b090104020910d, 0x2740f805134220510e, 0x5c8a1038030410f, 0x23f0380600a01201802804006008008b13e, 0xd918207c313f, 0xdb18207c3140, 0x13e22c640c61802206141, 0xc11b43604f09a1302287142, 0x7c028b81642985143, 0xbe114540a61401006144, 0x12e24c6d0ce1902206145, 0x4c8b41642480e0140240108147, 0x7c0289a130228514a, 0x24c0f894118020514c, 0x26c49881038030514f, 0x2f05a0b21240700c0140240289164, 0x1a23246201c0240106166, 0x17a2d459018024028616b, 0x4e0941181e0340386170, 0x7fa0540881801802061e5, 0xbe10c2602c05009861eb, 0x1742083a07006851f3, 0xf218c1e02e03803861f4, 0x3546881f1a401051f5, 0xd319a07c5a0b215815071f7, 0x7f0c81882504408410071fa, 0x37c6380a00800851fe, 0x3e3305e0b41582a861ff, 0x1990720843201, 0xba1541c0300300406218, 0x34c678961202085219, 0xae14c1d02e034038621a, 0x3540f8d2188010521b, 0x7c018d8190318521c, 0x5e89911e07c590a612c2088221, 0x254488960380105222, 0x17c2182c0500985223, 0xaa13c1c0300300406225, 0x37c6480a0080085229, 0x13624c40896038030622b, 0x18d03e01c322c, 0x1ae34c6709a11c220622d, 0xb914207c3233, 0x17a2d45f09e1302406234, 0xfe17c2e8550c8188210300580a8a237, 0x1ec398560a01305239, 0xc81802d0570a814c280723b, 0xa117c2c85709e12c220723f, 0xfe18c3e03c0580986243, 0xcf1a0300580a61442807244, 0x8e1145f0ba1701606245, 0xfa1742a83a0700d01901a028048a246, 0x7c028ba1682a05247, 0x5f0a01301802c0540987249, 0x2f45c89410420052d4, 0x9d1162140d014018020730e, 0x348600b416429050098120218930f, 0x698c015c2a0500961202088310, 0x5f0e01a8310600a01087315, 0xe4178360280085323, 0x1b635c680b014c2806327, 0x3e3485e0b41642a86329, 0x35c638ba15c2a8532a, 0x308590a61402684b082034008932d, 0x7e0f01b01c018010632f, 0x2640f81912c2085330, 0x1800380683333, 0x37c618ac1502985337, 0x1b207c690b41640106342, 0x358680cc1702c05501c0280309344, 0xf8b61682b04345, 0x1b235c6989a11c220634a, 0x310600b215c29050096120208934b, 0x2d40f803164298534c, 0x6f8c903e024434d, 0xd91ae34c6008e110200734f, 0x1b207c0c8b41642584708c110200a350, 0x2f45081f1640605351, 0xdb192314600b014c2807353, 0xf89612823048d7, 0x3e04c28db, 0x9910207c38dc, 0x23f03601438e0, 0x11f81501e03048e5, 0x1842d0520a213024043014008008a8ea, 0x2c8560aa1441280900c01400898ec, 0x5c89503e2d0590aa14424888ed, 0x6c0280103c00858f0, 0xa61345d0a203400868f7, 0x254428b41482882101400800898ff, 0x34c618ae1582a05901, 0x12a2444901c0240106902]
private def patchWords0 : List Nat := patchWords0_0
private def patch0 : Patch := patchWords0.map (unpackEntry 12 11)
private def chunkGoal0 : Prop :=
  ∀ (v : Nat → Bool), tree0.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch0, CheckpointKernel.validCl v e.2

private def chunkCheck0 (trace : List Nat) : Bool :=
  checkChunk 12 4095 96 768 tree0
    (CheckpointKernel.BitStream.mk 0 0 trace) patch0

theorem chunkSound0 {trace} (h : chunkCheck0 trace = true) : chunkGoal0 :=
  fun _ => checkChunk_all h

private def tree1 : Clauses := applyPatch tree0 patch0
private def patchWords1_0 : List Nat := [0x1fc02803002080528d, 0x380500600442fb, 0x7f0fa1a42f8600881087326, 0x7b0f2194380300580987328, 0x5f0b614c1802c054098732b, 0x1e8370680a80d81a032028048932c, 0x7480b0120140186a0c8188832e, 0x7f0e01882804a084100733d, 0x7f0f21943e03c058098734e, 0xfe1e43282c0500986352, 0xbe1142e03c0580986354, 0x6a094130180200186355, 0xfe1943c0380500986356, 0xfa1f83c01e0340406359, 0x17c2282c050098535a, 0xfa1e43282c0500980f01a028048a35c, 0x7e03c0680a012020038735d, 0x3e8630700a01301e0340408363, 0xbe10c340660c01006367, 0x1fc02803002068536b, 0x1fc3382a04808853de, 0x7208c1601c01c03063e1, 0x7180900e00c1c02c05009883e2, 0xac1483c03c07053e3, 0x250500980c00c01001873e7, 0xfa1d00e81c03405c0a07408, 0x17c2582804c080544f, 0xba1047d0f81d41286452, 0x1fc3182c050098545a, 0xbe11c2102a048088645b, 0x620941401a028020645d, 0x1fc3282c0500985467, 0x3f8e41c41102102c0500988468, 0xce1943f01e034050646a, 0xfc1f00f01c0240386471, 0x3f86305c0b01401802401884a7, 0x7480b0120140182a04808884c0, 0x1fc318ec1d039854ea, 0xfe1942404605009864ee, 0x7608c2f03e03c0700c014024038a4f5, 0x7c0f00f01c02403864f6, 0x7f0be0b01402604808874fa, 0x3f85f1cc1081502604808884fb, 0x1fc1382303c0680a00e01802094fc, 0xfe194740e605009864fe, 0x1f82304c0680700c01001884ff, 0x1fc2f8640c41102102804c0809500, 0x1f01e0340500901001c0308501, 0xf4108280340205505, 0x7a0d41f01e0300406506, 0x1fc3184c0901185507, 0xfe1a43102a048088650a, 0x5f0d419031060088108750b, 0x5f0820e81c02a038030750d, 0xbe1242102a048088650f, 0x640c4158250440841007511, 0x2021702602c0380306512, 0x7281101a01c028300580988513, 0x7d0ca1f81802c0500980f01a028048b514, 0xe31e03981c0300580987515, 0x1ac3487e03c0705516, 0xbe1142a0140180206517, 0x1742c85e0640981001e0340509518, 0xf41283e04c0600800c010018951a, 0x1943f0380600b01301e034050951b, 0xfa18c1c028030020651c, 0x20f81d038054068651d, 0x61406803028028551f, 0x2e85b0bc0f81c0300440808521, 0xf4148010bc0f81c0220400689522, 0xfa18c308680340206523, 0xec1382107c0705524, 0xfa18c2c0480300206525, 0x1f43587e0500981001e0380509526, 0x1487e07c0780d0140240388527, 0x34008e60d81983002c04c0809528, 0x3f87d0c20c01602a0340208529, 0x18c2f87e0840a81402403c0700c01201c020d538, 0x1f43087e03c068553b, 0x1b43287e03c068553c, 0x3e86b0fc0780d014024020853e, 0x740a00d01401c0206540, 0xfe1ac140260100186541, 0x18c3f0640640a0130240400780d00e018020d542, 0xc61f83e0660640981001e034038a543, 0x17c2382a0480885549, 0x1ac3387e03c050554a, 0x17c1d833094108140260480880e014018020d54e, 0x17c2482a0480885550, 0xdc1082a0340285551, 0x1583e0640780e0140240388552, 0x1741e83b0bc0f81102003c0609554, 0x3f85f0c41081602804c0808555, 0xc61f81f0380500780e01801c020a556, 0xf21f83e01e0380386559, 0x1782e03e03c070555b, 0xfe17c150240440806596, 0x760f81a01e02804865d0, 0xbe10c1802c0540980a00e018020a5d1, 0xe61f03601c01c03065d4, 0x17c218380640980a00e01802095d8, 0xbe1343206004808065da, 0x5d0b21442401a02802075db, 0xbe144248320540906610, 0x7f0fa1ac360140180207615, 0x3f8630700c81300e018020861b, 0x7c0e80f01a0280386623, 0x3f85b016004350640941001602a048080c625, 0x1d8210380304629, 0x5208c3f03e04c0800f01a028038a62a, 0x2f86c0d41982602c054098862c, 0x2f8430700b81401801c020862d, 0x5201c0187e07c0b01301a028020a62f, 0x1843f01e0340385632, 0x19c3187e0700c01602a03c0680a00e018020d633, 0xe20943f07c07c0780e018028038a637, 0x1241f8270480885645, 0x4e0f01601c01c0306646, 0x2107c0780d014024038764a, 0x17c26824044080564d]
private def patchWords1_1 : List Nat := [0x15c20848034020564f, 0x3f85f07e09c3102a0440808651, 0xfe17c1382a03c0680a00e018020a652, 0x3f8630700a00c00e0180208653, 0x748e301a00c7307c0d81988654, 0x1582703c0504655, 0xf81a01e0340485656, 0xfe17c760ea0c8188220420580a8a657, 0x5f01a02c018011cc1b0350660c41802302c054088f658, 0xbe114140260100186659, 0x660a42b050084088665c, 0x7f0be0a813024044018765d, 0x7609c1083e078070665e, 0x1c821038030465f, 0x1fc3183f04a0985661, 0x1fc3180c0100185662, 0xfe194140260100186663, 0x1fc1f8640c41202103a0580a812022038030d664, 0xfe1942f8680cc188240460740a811010018018e66e, 0x3f83f04e0143101a0180188670, 0x7f0be1881602804c0807671, 0x1742d85e07c0e01b0340640c09673, 0x5f0860f01d02e0500981001a024018b678, 0x230700980c0120100187679, 0xe41083e03c070567b, 0xfe1841602a018028667f, 0x1083e04c0780d0120100188683, 0x1c203c0680b0060043e06e0d81a025042054088e684, 0x1dc3086a0340285685, 0xba16c21030044080668c, 0xbe1040183a0600b81602a0440700c010018018e6ed, 0xc21b03501a0180286744, 0x5d0bc1481f0380680c87747, 0x17c208210340305748, 0x1fc3280c0100185749, 0xbe1041602a018028674a, 0x60604c0185e0780700c010018018a74b, 0xbe1043606a0580a8674d, 0x2085e07c0f01d03806c068874e, 0x4308c0f01c026034018774f, 0x841f03a03c0685751, 0x9a10c250180240286753, 0xde19c3103c06c0c01101a028020a754, 0xde11c3103c0740e01b03004c0880d014010018e755, 0x3f85f04600c1e0260400700c010018018c756, 0x7208c1301c0180186757, 0x540086a0a8128200340540809759, 0xb214c2785e03c040675b, 0x790d41902704a088108775c, 0x1c4378680cc0680a012010018977b, 0x15c288470821300d00e018020979a, 0x3f82a0480881000c010018879c, 0x1e8390520042f03e04c0881001a028030c8d8, 0xf41c8050060042f03e04c0881001a018020d8d9, 0x1030ba0f41d83904408078da, 0x17c108640c41800d00c01001898dd, 0x3d07609c0283e06807878de, 0x17c2180c01001858df, 0x1fc3081a01802858e1, 0xbe034028010d81903002c048080a8e2, 0x1742f05a07c0e81c03403405098e3, 0xee1bc3081802401868e4, 0x2e8410bc0e81701802404088e6, 0xfe17c1602804c08068e7, 0x2f86c0d41a02602c0540a088e8, 0x17c2280c01001858e9, 0xba12c2f04005c0a01001e028048a8eb, 0x2f84104e0f01601c01802888ee, 0x1301e02c0540a00e00c01402098ef, 0x5e0b80f81e0360640b878f1, 0x1301e02c0540700a00c01402098f2, 0x2684a0740c81501a02402888f3, 0x12c2f05207c0f01a03203804898f4, 0xae1042503a0700a868f5, 0xfe1740085e0800e81a02e0540a010018020018e8f6, 0x3840d80b0020e81c02e05408898f8, 0x1742885e0740d058f9, 0x1fc3582804c08058fa, 0xfe1943002804c08068fb, 0x7f0be1282000c01001878fc, 0x1fc328380500981001c01801898fd, 0x7f0c00a01302404408078fe, 0xf51fc3e81f03a0700b87900, 0xfe17c320620c01682604a0840e81a02e0500800c0100180192903, 0xbe1642181c0180186904, 0xe51d03801a02804c0807905, 0x1642084c0380305906, 0xbe10c2002804c0806907, 0x16c2084c0380305908, 0x278580a01300c0100180188909, 0x1fc2f8620941001a02c0500800e010018018d90a, 0x1fc3584808c100590b, 0x7f0f21ac1a02e050080790c, 0x3f86a0941102100c010018890d, 0x7f0f21543506409812822042018018b90e, 0x7f0be0c42d0580981281f03a0700d01402204006009010018019390f, 0x1fc3585f0b40e81a0280440800e012018018d910, 0x5f0aa114260100180187911, 0xfe1b43504a0881086912, 0xfe17c1c86a0b41602604a0840e81a028044060090100180192913, 0x3f8330bc1001e0260400700c010018018c914, 0xfe17c1a8270440806915, 0xfe17c1884a0841001f03a0680a011020038060090100180192916, 0xaa13c230180200186917, 0x2a85a0901001f03a0700a010018024040c918, 0xfe1b4210400440806919, 0x3f86009010820028044080891a, 0x1ec3086c038030591b, 0xbe10c200340500800e010018018a91c, 0x3f85f04600c2003e0700d0170280400700c010018019091d, 0xfe1b42f84d048080691e, 0x7f0da0a013024044080791f, 0x7f0c61682c04a0780a013020038018b920, 0xb6114260100180186921, 0x1742f0400740d0110200300409922, 0x5d0861001702804c0807923, 0xba10c2f04005c0a01001e030048a925, 0x3f86f0ba1883005e0a012821040030040c926, 0x7f0360042f04a0780800c012020018b927, 0xfe188300540901082002e05009010018020018e928]
private def patchWords1 : List Nat := patchWords1_0 ++ patchWords1_1
private def patch1 : Patch := patchWords1.map (unpackEntry 12 11)
private def chunkGoal1 : Prop :=
  ∀ (v : Nat → Bool), tree1.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch1, CheckpointKernel.validCl v e.2

private def chunkCheck1 (trace : List Nat) : Bool :=
  checkChunk 12 4095 96 768 tree1
    (CheckpointKernel.BitStream.mk 0 0 trace) patch1

theorem chunkSound1 {trace} (h : chunkCheck1 trace = true) : chunkGoal1 :=
  fun _ => checkChunk_all h

private def tree2 : Clauses := applyPatch tree1 patch1
private def patchWords2_0 : List Nat := [0x3a0042004, 0x318210060041201e02403081a5, 0x220140180103803061a7, 0x280300207041b4, 0x18c1f81b00a1f81d02603806009010018018d1bd, 0x7b0e61f80f01c02404071be, 0xfa18c3d0680a81202003a0700a8a246, 0x3183f006004428d, 0x5f0d81a03306009011872fb, 0x7080b0023b81d02e0580a8836b, 0x13c218180240185384, 0x1041385e0ac0e80e01a01802893a4, 0xc61f82704c0900780e018024018a3dc, 0xe41181c01c03053e1, 0x1582903c07043e3, 0xd619c3087e03c0706400, 0x3f0520901000c0100187475, 0xfe17c340660c010014024044080a485, 0xfa19c2f82503600c0087e0f41e03706a0d0120220420500981001201c03164d3, 0x1442285e0740d054d8, 0x4e00c3f05a0400700d010018018a4ff, 0x7e09c360680cc1806514, 0x1ec32810018018551a, 0x1ac3087e03c0705526, 0x630060043f02403c0307528, 0x3f01e0380680c0120200188542, 0x4e0941d01e034050654e, 0xba1441d034034050658f, 0xba1642881a02802065db, 0x3d8610380304633, 0x9c028030020705658, 0x610fc0f81c01e0380687664, 0xfe17c1e8290420700c010018018a66e, 0x2f86c0d01983002a0480888683, 0x1f81f0060044684, 0x17c2c84103803056b5, 0xea19434018010018670e, 0x15c278180240185714, 0x7b0ca18c0e00c0100187715, 0xbe1043f06a0880b01502403c068a719, 0x1f86c0d01983002403c0708743, 0x15c2081a030028574e, 0x1ec398630200305754, 0x11c2285e0740d05755, 0x7e0bc078376e, 0x7e0ec138030fc0700c010018018a792, 0xfa1742a8250f41e03506809410820028044080e797, 0xe91d43882804a0881087798, 0x30302ac10381a, 0x61e02402b140380186829, 0xf218c3087e03c070682c, 0x1ec338630be0900900e0180109840, 0x7f0c603c0183e0480780e012018010b846, 0x7e0940c00c010018684f, 0x2e82f0421e82b04204c0700d012018018c852, 0x1442481c0240105853, 0x4fb02b3f03861, 0x51307a0d4387a, 0x1b83403c0480800e012018010987c, 0x630fc1c80f01c03004878d8, 0x3d8630fc0700c01202003088d9, 0x1e82b0e81a03002003c0708905, 0x1c82f07c0900f01c0280108911, 0x154278180200185917, 0x54018010f01601c034044080991a, 0x3087e07c0f01b01a030028891b, 0x1fc2f86a0941202102a0480889924, 0x7f0d617c2002a0480887929, 0x3f8630700a01301c018018892a, 0x2f8430700980e018018018892b, 0x318390061f81f0340640981001e034050c92c, 0x210700d818018020030792d, 0xc0c178270420f81c018020030992e, 0x3f8650680b014010018018892f, 0x2f8450680b0140100180188930, 0x1f43081a0300285931, 0x6f0fc1c01f03806c0c07932, 0x3f8630be0f01d0380440700c010018018c933, 0x17c228420740d0110100180189934, 0xfa1d4330180200186935, 0x1fc3183a0700a00e0100180189936, 0x17c2183a0700a00e0100180189937, 0x3f8750c80f01702a0480700c012020018c938, 0x3f85f0c41802002a0480888939, 0x3f8750ca0700c010018018893a, 0x1fc3083c0740e01602a038030993b, 0x1e430836058030593c, 0xe10d618c0f8010fc0f81c0360580980e018018018f93d, 0xc21f80f01c034030693e, 0x7d0c61f81f03a0700c0793f, 0x860f41d80c0100186940, 0x5f088108150240440807941, 0x590a21202203c0640b81201a028020b942, 0x6304e1f82604808c0e81502203806009010018018f943, 0x1f0061f83104207c090110200380680600a010018f944, 0x3186a0700b0150180180288945, 0x17c2102a0480881000c0100189946, 0x76094130100180186947, 0xbe1040e01a0180286948, 0x650c61f81f03a0700d00e00c010018b949, 0x1742081a030028594a, 0x1bc31818024018594b, 0xbc1382c028030594c, 0x7a08c1d01a030020694d, 0xa213c1a032028048694e, 0x510b01280d018024028794f, 0xe21941d0340340506950, 0xaa1447e0ee1c81106951, 0x3d0881082003a0480700d00c014020b952, 0x3bc0880f1c40e01b03004c0889953, 0xe11fc3b81f03c0740b87954, 0x4e0841f01e0380686955, 0xf218c3f01e0380386956, 0x2087a0f01a0260480380308957, 0x630fc180170280400780e018024018b958, 0x1d83e04c0700d0120200188959, 0x630fc0f81d02e03806009010018018b95a, 0x1ec310240440800e010018018995b, 0x3a86c0cc0700c010018018895c, 0x10107a408395d]
private def patchWords2_1 : List Nat := [0x18c1387e0800f81d02003806009010018018d95e, 0xf61c43f01e038048695f, 0x2f8410420f81d01e0380308960, 0x2020ec190260440800e018024018a961, 0x3d0620981082003a04808810010018018c962, 0x3d87e03c0700c0140240408963, 0x1381b00a1f82d04c0940f81d020038060090100180190964, 0x1d43787e0300405965, 0x1287e0c41001f03a06c0d011020038060090100180190966, 0xe41181c01c0305967, 0x1ec310440841000e0100180189968, 0x1f83d03e0740b80e0180200389969, 0x7f0c60fc1201e038030796a, 0x1d43287e030040596b, 0x630fc0e81702803806009010018018b96c, 0x1d43f07a0c4168270480540901101c030040d96d, 0x1f83d06e0740b81502803c070996e, 0x3f0421f81d02603806009010018018b96f, 0x3f0421e83c06a0380307970, 0x6a0bc130180200186971, 0x2f8410f41e0340480380308972, 0x7580b01201c0084808c1008973, 0x318430fc0780e0180240188974, 0x3d87e0c41081302003806009010018018c975, 0x1041f87e0c41081d02603806009010018018d976, 0x2d04e0941201d02e03c0708977, 0x3a87e0f4138250440740b81401c030040c978, 0x1783e0700980c0120200188979, 0xfe18c1f86003c070697a, 0x1f82304c0700c00c010018897b, 0x3d8710fc0f01301e038018897c, 0xfc1d00f01a028048697d, 0x630fc0f81d02603806009010018018b97e, 0x7e0f00f81d0260380600a01001c018b97f, 0x1187e0f40f81d02603806009010018018c980, 0x1d8330200304981, 0x1ac3f04808c0780e0140100189982, 0x8087c0b80704983, 0x630ec1b8320440580980900e018010b984, 0x3f03e03c0700d0180240408985, 0xf41b8350620740a813018024018a986, 0x17c2186e0d0180200180240189987, 0x210640980e0180240187988, 0x1e43a87e05c0a81202003c0709989, 0x210f41e03502a038030798a, 0xbe034058010d81a83002c054080a98b, 0x17c3d0740d0108200300480881001c01c030d98c, 0xfc360680cc1801302403c070998d, 0x6106a1f81f01e038068798e, 0x3f04e1b034066048080798f, 0x7e08c3706c0d00980c012010018a990, 0xba1441d0280340206991, 0x2f87a0f01a82504408409011020038030c992, 0xf218c3086c0380306993, 0x7081b03202c0087a0f01a88994, 0x720e01a03306004c0807995, 0x2e85509e0f42404004c0808996, 0x3f86307e0944997, 0x780900e01201c0106998, 0xf218c3601c01c0306999, 0xba1443d0740d0120699a, 0x5f07a0a42804004c0901102003c070b99b, 0x7f0be0f4018010f01b0340660700901102003c030f99c, 0x2f8410f41e03504a038030899d, 0x3c86b0c600c3f01e038030899e, 0x9ee1e034038050020699f, 0x390e81b83406005008079a0, 0x3e47684408410059a1, 0x2f8680cc1802002a04808889a2, 0xe91ec3882b05008810879a3, 0xe908e0240186e0d414025044084038b9a4, 0x7c85f1d03883606a0d01082002c0540a0c9a5, 0x8e01c2f03e05c0a81201e01c010a9a6, 0x1742483d0e01983005e0800e81c02a048088d9a7, 0xbe11c3d0780d409011020038030a9a8, 0x4fb02a01c39a9, 0x5f0821e83c06a03803079aa, 0x7a0e41783e03c05069ab, 0x13c3c0740d81a0260480700a099ad, 0x5f0f01a0330460841001a024044080b9ae, 0xf41480f0bc1401f03403c04899af, 0xba1042f03e0740e069b0, 0x1743c0740d0180240400700a099b1, 0x1742483005408859b2, 0x2f0f01c83806a0700a879b3, 0x17c278740d81a03306009010099b4, 0xbe1e03a06c0d0198300480800e01401c01c010e9b6, 0x5f0160243606a0d0198300480540a0b9b7, 0xeb036044058090021c0300500800e81c03405c0a0f9b8, 0x7f0c20843c02a03803079b9, 0x1d01e036068088108200380580a0a9ba]
private def patchWords2 : List Nat := patchWords2_0 ++ patchWords2_1
private def patch2 : Patch := patchWords2.map (unpackEntry 12 11)
private def chunkGoal2 : Prop :=
  ∀ (v : Nat → Bool), tree2.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch2, CheckpointKernel.validCl v e.2

private def chunkCheck2 (trace : List Nat) : Bool :=
  checkChunk 12 4095 96 768 tree2
    (CheckpointKernel.BitStream.mk 0 0 trace) patch2

theorem chunkSound2 {trace} (h : chunkCheck2 trace = true) : chunkGoal2 :=
  fun _ => checkChunk_all h

private def tree3 : Clauses := applyPatch tree2 patch2
private def patchWords3_0 : List Nat := [0x3e290201b, 0x490981180e0100180187024, 0x1d03c01830cf, 0x9a12c2281a03002060d0, 0x5981f00a2d040d1, 0xc41281a02802050d2, 0x26c4981f1782e05b0b416402090d3, 0x2f85d0920a81101a02802080d4, 0x9c1181e0380680a00e01802090d6, 0x24c0f8b41642885009410002090d7, 0x4b0980700a00c01001870d8, 0x9e1342581c0300500900800c008a0d9, 0x2c84503e15840da, 0x15c258a814c28050db, 0xc41785e0a814850dc, 0x3f0460700c00c01001870de, 0x9a07c2504400800860df, 0xa610c5d0ae15016860e0, 0x2fd5fc00830e1, 0x2cc548b402800850e2, 0xaa12c2601c01801860e3, 0x140260380600600800c00080e4, 0x1fc250440840780600800c00090e5, 0xf80600800840e6, 0x2fd03203c30e7, 0x4581f12c23040e8, 0x15c298ba15c2a050e9, 0xb41285e0b416050ea, 0xae13c2401801001860eb, 0xb715607c2b04c0940b070ec, 0x9c1281e03405050ee, 0xdc1785e0b014850ef, 0xee1bc3901802401860f0, 0x1342484303e01050f1, 0xc61c83301a02401860f2, 0xc61c80f01a02401860f3, 0x1985e03c06840f4, 0x30a16c2f05403c04860f5, 0x7781101e01c7005008c10080f6, 0x7681502603c068010a81482704005c080c0f9, 0x7a81501e02c2704a05c0a880fa, 0x47e1fc2c83906e0b40a81301e1502905009c128230420800f81702003c06160fb, 0x7a0e42a04208008060fd, 0x1540f8ba15c2b05404400800890fe, 0x3f85f0ba16c1a82e0500901102003c050c0ff, 0x1d43883c05c0905101, 0x2d8410380304103, 0xec1983e03c0405104, 0x5f0ba12c260340580a07109, 0x3f8710c61a02c04c094118210400780e81702804c09011020030049410a, 0x1d60440780b00e1b0330500981182104007c0e817024044081210c, 0xaa13c24018010018610d, 0xbd03e0145d0b4034008710e, 0x2bc538b40280085111, 0x7f0c6130250400580a01001e038050b112, 0x7c5d0b415c2a02400800c0109116, 0x39c718e101e01c1f03c0740b89117, 0x3b4068600800805118, 0x1da3840880f0bc1602803c0740b8a125, 0x1101e1b02f0580a0130250460841001e03a05c0b0140240400793127, 0x1c20440785e0b01582804c0940f01d02e0580a0e128, 0x1540f852088010512a, 0x2f83d07215020034050080812d, 0xc084f02a03c28046084040812e, 0x2e4578b4028008512f, 0xc4150280420780b812014020008a133, 0x3c8700540a41182002e0480809134, 0xcc1083e03c0685136, 0x7781101e01c7003004c0808138, 0x5d8b303e2d04139, 0x885a0901100f01a01c020813a, 0x1dc3385a09c128513b, 0x7b0dc1a82704c094110713c, 0x3906e1382604a0880a8713e, 0x2d0520941c01e0340607141, 0x9a1145d0b81501206142, 0x730c41682b0420340087144, 0x34c648d40280085145, 0x5f0b210c3d06e0d01687146, 0x18d0126383147, 0x8185e0b41604148, 0x1fc3e06e0b41302401a0280209149, 0x1240f852088010514a, 0x138230dc1a03002803c068814b, 0x2f05c03c070414c, 0xfa1c43101a028008614d, 0x450901180c00c010018714e, 0x6a09c2904a0880c8614f, 0x570820543c06608c0687150, 0xfa1d40a8050cc0606151, 0x3e8750e617c2082b04e1982303403c068c152, 0x34c6889a11c220516a, 0x7c018b81642985173, 0x6300600431a5, 0x7c5c0b214c01851f5, 0xb903e2d0590aa1442487221, 0x19c3287e0c40e81502203c050928d, 0x7c028da1b03205313, 0x19c3f0620740a81202203c05093da, 0x1f83d0060043f0300540901101e024030c400, 0x3180307c0a01201e0380680c012010010c418, 0x2f82a0480881000c010018844a, 0xe41481f0060043f03e0480309477, 0xa4128010f01a03305e07c0800f012018010d485, 0x1e43181c01c03054d3, 0x308620740a81101e03803084f5, 0x1a83103a0600a81101c0240109522, 0x3586103c0704526, 0x2021642a8240380106527, 0x620a41201c0240106528, 0xa4018010fc0e01201e0240309538, 0x1a43f0620600a81202203c070964a, 0xce18c1f02e03c0386652, 0x520f01201c02401066b6, 0x1742a8380600a85715, 0x1f42e85504a1e83c06a0d010820028044080d797, 0x1a43181e0380485846, 0xbe10c360680cc180691a, 0x63072094098030fc0f81902003c050b92c, 0x520f81e01e0380486933]
private def patchWords3_1 : List Nat := [0xfa1e434054090100693d, 0xac148240380105949, 0x18c3c03e0700a00f00e0180209972, 0xc60943c03e0500780a00e018020a97e, 0xcc1186e0d81a0599c, 0xba1543c0700d4140699e, 0x790c600c3606603803079a7, 0x2061742085e07c0e069ac, 0x5208c1201c02401069ae, 0x2e83d0761781f03804408089b5, 0x17c238420740c01502203801099b6, 0x40c2e8410720e859bb, 0x1741c87a0f01a03305e0901001f03a0680901102003c03919bc, 0xbe1e0360680cc1202003806c0b814024040010e9bd, 0x15c3c06e0d0180240400700a099be, 0x3c40d8110120e81c03405c0a099c0, 0xb21542201c01c01069c1, 0xba1442403a0680a069c2, 0x2d81b012380390700d8180280400740e01a02e05003109c3, 0xb21702201c01c01069c4, 0x2e85104a0843c06c0d01983005e0901001801c01c03109c5, 0x1ec3881c02401059c6, 0xfa1d43c0580a012869c7, 0xef03e00c1c03606009879c8, 0xea1c43601c01c03069cb, 0xb81100e01201c01069cc]
private def patchWords3 : List Nat := patchWords3_0 ++ patchWords3_1
private def patch3 : Patch := patchWords3.map (unpackEntry 12 11)
private def chunkGoal3 : Prop :=
  ∀ (v : Nat → Bool), tree3.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch3, CheckpointKernel.validCl v e.2

private def chunkCheck3 (trace : List Nat) : Bool :=
  checkChunk 12 4095 96 768 tree3
    (CheckpointKernel.BitStream.mk 0 0 trace) patch3

theorem chunkSound3 {trace} (h : chunkCheck3 trace = true) : chunkGoal3 :=
  fun _ => checkChunk_all h

private def tree4 : Clauses := applyPatch tree3 patch3
private def patchWords4_0 : List Nat := [0xa842014008401c, 0x2584103c070401e, 0xa8130840680c00e0080088026, 0x3a01820cf, 0x1660cc0f83c0740b8120200380680600800c008e0d0, 0x1640700d0140240300500800c008a0d3, 0xc80d03801840d5, 0x4f703205401cfe02401070d7, 0x5f0a01081802a04408070d9, 0x410740e01501e03803070dd, 0x20017820e8, 0x1540f85e02401050ec, 0x3c86103803040f7, 0x5f09a0f41d8390361001f0220400780e00c00c010f0f8, 0xec1cc1702804c09011870fc, 0xb210c2601c01c0306100, 0x720d41201c01c0106102, 0x1642784c0280305105, 0x2f8480800a0130240440808106, 0x16e2ac5404808c1006107, 0x2a85e0240104108, 0xa1e0fc1c82f008008610a, 0x1780f01c034048510c, 0xac13822028008510e, 0x3e2c02f0580a013025046080070a10f, 0x2dc2b85303e2d05404e08c1000c014024008d110, 0xb61782a01e0280486112, 0x5d0860dc0086a0c01282002e050080b117, 0x778e302203c038780e01988119, 0xa51702c82f0580a4118711c, 0x3e0247305e0941182102804c080a123, 0x2e85b0941081802203c0708125, 0xd41a0250480540a06127, 0x5407afc03c0705128, 0xb71582a02704c0901187129, 0xa914a1f43480a008008712c, 0xe417825028030512f, 0x7c078031582a05131, 0xc41287a0f01b8340220280089132, 0x15c2981f1682b05404e08c1000c014024008d137, 0x2201c0287a0f01a0613d, 0x2b04a0f80f01c034048713f, 0x1582103c0704140, 0xb615c390660640986143, 0x5702603c7007209c1001902e050080b145, 0xc60540984201c0086150, 0x7502a0143303c04c0707151, 0x3e8750820ac1386608c0788152, 0xa8780d41982c04a08c0608153, 0x7d0ea0ac1386603c0707154, 0x470b80780e01201c0107155, 0x11c2283d07c0d05156, 0x470bc0f81b03403c0707157, 0x3e84705609c3c0700d40e80f01c01c010c158, 0x8e1702201c01c0106159, 0x3f8690c209c1283a05006009010018018c15a, 0x54078780e0198515b, 0x6e0bc3f0780e40f8615c, 0x138230840780d01001c008815d, 0x9ee0640a813038010615e, 0x150f01c035066030040715f, 0x3f8690c20e41383a0500900c010018018c160, 0xba1641e8390a80806161, 0x238450740d04162, 0x1742c84507a0e45163, 0xae13c3c0720d41286164, 0x1782b0540980505165, 0xf87e0bc160200380400708166, 0xfe194260460180186167, 0x1d4330600a0120230400240189168, 0x260442d0480880386169, 0x7b0ce1a82704a088108716a, 0x5e0b41602703a028008716b, 0x7c0c84a088108516c, 0xea1c4138110dc1a8320620740880f01c024010e16d, 0xd21f03201c024010616e, 0x1382500e014416f, 0x1502201c3706a0c80107170, 0xa8056040084171, 0x6c02afc03c0705172, 0xaa14c278760e018861a7, 0x2f0461e0390700d40a871d6, 0x16c2384200800851dc, 0x1ac0f8090fc1782d0560a00e814020024010d1e0, 0x5e0343f0780e41981c02804c078a1e6, 0x770de0bc0687e07007871ea, 0x3a0343f0780e407861ec, 0xd0fc1e03a07203c04871ee, 0xf61cc3386202000861f1, 0x378550a613c380660b014081f2, 0xba16c2984202000861f4, 0x3b05209c0e01000800871f5, 0x32a09c1283603c07061f6, 0x1ac390600a41182204003c05091f7, 0x3d8710fc0f00f01c00c01081f8, 0x2061741e83b08408861f9, 0xd617c340600a81202002a048088a1fb, 0x3840086a0940a851fc, 0x1dc3487e0600a81101e03804891fd, 0x3ac058680900a051fe, 0x8084107a0ec4200, 0x32a0e41f03603c0706202, 0x1e43087e03c0705203, 0x2203c0680b00e0140086e0c81802604a08c0c01602a04c0812204, 0x14c2887a0dc1a05205, 0xc41481c0240105206, 0xec188270380105207, 0x790ea1840d84c0580707208, 0x6c0780d0061a83104a0881081602804c000d209, 0x6c0980f47c070520a, 0x1d8310dc1a00e012018010820b, 0xf61dc3e01c024018620c, 0x1742883a0680a0520d, 0x7c0dc1a83206005c090720e, 0x1fc1f8270c4080520f, 0xd21d83601c0200306210, 0x790c8180170240440807211, 0x1e434865048088100100180189212, 0x650fc1d00800c00c0087213, 0xe0143f07a0e80786214]
private def patchWords4_1 : List Nat := [0xd41881c01c0105215, 0x2c0520901181f03804c0408216, 0x1fc1f82d0b0130240460700809217, 0x1f83d01200c0087e0600a81202203c030c219, 0x2fd036bf8321b, 0x1ac3f0780700a01301e038050921c, 0x670221f83e07203c070721d, 0x3e01c3e0720c8070621e, 0x2530760cc1c01c0300500900c010018b21f, 0x338110fc1f0390640700708220, 0x4509c1281d02e0580a87221, 0x760e41981c0280306222, 0xbe0e41a8640780780e01a0280480600800c008e224, 0x1540185e0240105226, 0xfc150240400700c00c0100189227, 0xe40f8320380680600800c0089228, 0x7207c1e0340640700900c010018a229, 0x3904a07c0e00c010018722a, 0x3d07207c0e00c010018722b, 0x748130160243906a0a4128822d, 0x1c82f028008422e, 0x1b8330b41382504803c070822f, 0x7e840120100105230, 0xfe1943404c0901186231, 0x6e0cc1387a0dc1a86232, 0x3d0f41e0350540841001d02a038030b234, 0x3d0561502404003c0707235, 0x3885d0960f43c0680881081b024040010c236, 0xba1141e87a0f01a8340540901182104006c0a8120200180112238, 0x12c2384506c078523a, 0x7406854090100523b, 0x6c0981e00c008523c, 0xba0540680900a1e83c054090118210400780d8e23d, 0x7f07e054068050c412023040050098b23e, 0x543104207c0900d01001c008923f, 0x26034028ea0d81a81902c054090a241, 0xf21843603c06c0b06242, 0x388610ba0540680900a1b02a04808c1082003c06c0b10244, 0x7281501a024028540981208245, 0x610820d41581501a0143606a0c81882604a090118130240440813247, 0x3b42f85d1dc3a87205409011814026048080d248, 0xee19c770ea1c8190624a, 0x7387900e3b8750e40d4190824b, 0xd61a4038720c8070624c, 0x4d0bc1702c024038010724f, 0x16c2a84d03e0105254, 0xe91e03882b0500941087256, 0xe703e06c0385e0b40e8725c, 0xfe1a4350500941080f01c024010a25d, 0xd218c1c8030500800f01c028038a25f, 0x3f8670901182000a0080088260, 0xe70d217c1c8070063a8350640500981102003c070f262, 0x4f702a04c01cf80380107264, 0xff03e0247304808c1007265, 0x4f79f00203266, 0x760c41e01c0240106267, 0x1e8390a81082003e03c0708268, 0x670c60780e01a02003872cd, 0x27b8e303200c7303805009882d4, 0x1c4378680740d01401c02401092fa, 0x8c1f03204c0780e018024018930b, 0x114118460580980e018018018930e, 0x7180f01a0240182e0580a0830f, 0x12c0980f0bc1682102804c0709310, 0xfe18c240460500986311, 0x1d63a42d8091c412822042024010a312, 0x16c208440380105313, 0xae12c098620bc1682402804c078a314, 0x309c120230400100007316, 0x761782d01e0380486317, 0x3305e1782d01e0240187318, 0x7d0421e8350620b41502102a038030b319, 0xfa1ec350620a8108200380600a80e012018010e31a, 0x19c2383d06a064350640c41682a0480841001402600c011131b, 0x6a09c3706a0c80a8631c, 0x3ac058010a8148240460800f81b03004c080d31d, 0x2c841038030431e, 0x4907a0d42804c058098731f, 0xcc1686a0c40c01501c0240109320, 0x1241e8350980b01301c0240109321, 0x3d06a0cc350500980b01301c024010b322, 0xde1742a8700d41086323, 0x54078380600985324, 0x18c2f0560a01202103e0600a01101e038048d325, 0x2a04c350620140086327, 0x2061742f0580700c0632a, 0x14341a83304e1582203e070010932d, 0x1fc2e8090c41081d0300540a01101c024010d330, 0x44058090d0120220420800e01802c0540a0d331, 0x7f0c41502804a0881082003a0700a00e012018010f332, 0x630f41a01d03805c0a07334, 0x318560a4110210400240108336, 0x6307a0d4088090bc1201d02e0500780e012018010f337, 0x3d85d0b20d40d8780d01882f0560a41201d0380600a80e01201c0114338, 0x7f0f61b43e01c0240107339, 0xe85e024010433a, 0x3e0247305e09011820026008008a33b, 0xa40f85e0b41602904a024010933f, 0xa1a0e41f0280280086340, 0xd616c218680bc1000f01201c010a342, 0x7485b012178280420800e01802a03c048c344, 0xf41a83405a0b01282103a05c0a0a346, 0x5b0620bc1385e03c048734a, 0x3c86f028008434b, 0x1fc348580a0128170240400780e012008008d34d, 0x1c43403a0680b81401c024010934f, 0x1fc3786b0f01a02c05008c0d01402003c070d350, 0x3f86f0f01a02d0580a0128230340500800f01c0240110351, 0x54078580a01185353, 0xeb03602c048015f81c0300500901182003a0700d01702803c0713357, 0x580900e0043a06e0d41802c04a0901181a02e0540810358, 0x1ce06c0780b00e1c83806a0a41402503a05c0a0e35b, 0x1e03505a0b01402501c024010935e, 0x7a0e43a0620c0080635f, 0x1fc0d811016024008700c0140250460800e81c03405c0a11360, 0x1e43a81c01c0105361, 0x7b0b61e03505e0a00e01902a03c048b362, 0x3a4048700a00c05364, 0x3c8680c4150260480841000e01201c010c365, 0x1fc3385d0e01a02804a0540a09366]
private def patchWords4_2 : List Nat := [0xe21a01d0380680a00e01201c010a368, 0xec1881c0240105369, 0xd4138780e01a81c01c01c010936a, 0x3a404862084088536c, 0xb615423842008008636d, 0x1c82107c07043a4, 0x1ec3c0680c4120210380500700900e008008d3df, 0x4f70320540680903801073e0, 0x1f83c0680c4120210380500700900e008008d3e4, 0x1642a81c01c01053e5, 0xb606c3d0780d4120220420500980f01c008008e3e6, 0xfe1e034062090108200380500700900e008008e400, 0x1fc1f823042188210280080089404, 0x1c82107c0704405, 0x1d82107c0704414, 0x1fc340600901182000a0080089449, 0x13c23842028008544c, 0x12c23842028008544e, 0xaa12c1187803c0700c01201c010a451, 0x8e1a0300480841000a00a008008a453, 0x1d03c0083455, 0xa80f6040084456, 0x3e0542457, 0x7fa054098110300306458, 0xc42d0540900a00e01201c0109459, 0x12c1f8230d0198545c, 0x8c3f07807c0780e018024038945d, 0xbe12c340660c01006469, 0xbe144228250580a0646b, 0x821781c01e038060646c, 0xc617c228460580a00f01c030048a46d, 0x5a08c1c01e030048646e, 0xbc1081d0340440800f01c024010a470, 0xc61141c02c03c0700c01201c030a472, 0xbe1142002804c0806476, 0x2584903c0704477, 0x1643a0620c01080e00e0180109497, 0x3586903c07044a1, 0x7208c1f01e03803864a2, 0x8fc0d81502601c54a3, 0xfe1840a81301400864b1, 0x338630721f83b03e03c03884da, 0x3d86702a188250440841001e026020008c4db, 0x2d8570840c81302000800884dc, 0x2f0461f03303e03c0700c00e010018b4dd, 0x31a0240299200c00864de, 0xf61dc3003204c08064df, 0x720f81e01e03803864e0, 0x164228480680b01401c01c01094e1, 0x18d07a08c0282804c0780c01000c008b4e2, 0x4e08c1e01e03803864e3, 0xa21242203c06409064e4, 0x980d016024028010d81a83404c0941201902804808104e5, 0x1ec3103c0700c8130240400700c01000c008d4e6, 0xcc8610f80f01d03603806884e7, 0xfa18c3301801001864e8, 0x2e85b0e41983004202000884e9, 0x808510761702203c06409084eb, 0x5708e1043d07803406074ec, 0xc681501a0143d0620840f01201a01c008c4ed, 0x2d8560840f01b01c02000884ef, 0x2f815026034058740e41b8300540a41281702c0500981202003806944f0, 0x7907e054048050e81b8340660c41802a0440840b81402604807134f1, 0xb611c0a8130840e01702401c008a4f2]
private def patchWords4 : List Nat := patchWords4_0 ++ patchWords4_1 ++ patchWords4_2
private def patch4 : Patch := patchWords4.map (unpackEntry 12 11)
private def chunkGoal4 : Prop :=
  ∀ (v : Nat → Bool), tree4.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch4, CheckpointKernel.validCl v e.2

private def chunkCheck4 (trace : List Nat) : Bool :=
  checkChunk 12 4095 96 768 tree4
    (CheckpointKernel.BitStream.mk 0 0 trace) patch4

theorem chunkSound4 {trace} (h : chunkCheck4 trace = true) : chunkGoal4 :=
  fun _ => checkChunk_all h

private def tree5 : Clauses := applyPatch tree4 patch4
private def patchWords5_0 : List Nat := [0x36014200f, 0x360142014, 0xd4028120200185016, 0x15084008301c, 0x2f8420800a0130240440808024, 0x328230f41e0350620a01081d038050080c026, 0x3a0b0205f, 0x3a1102062, 0x6100f01000c0085063, 0x1e01e0380480700c00c010807f, 0x3081f0c41080e01201800880db, 0xfe18c3083f0780e8170280480800f01a024018e0e4, 0x1dc3781802401850f0, 0xba15c2581f1682a01a032028048a0f8, 0x2868630721302302603c03806006008008c0f9, 0x3f86307e08c1d01e03406080fa, 0xf41e01d03803806860fb, 0x14341f839008008510a, 0x2c84f0840084110, 0xf619416026018018612e, 0xfe0fc0a8640840086136, 0x1ec3b83204c0805144, 0xc2188280440841000f01c018008a145, 0xba16c2a81501e1186150, 0x178290460800f01301e0380689151, 0x3f85f07e0a43002e0580780e01a024008c15a, 0x31a0f41182804c0780c01000c008a15d, 0x350060f01d0280400680901000c000b160, 0x1fc2f84e0780e81702804c09011020034008d162, 0xfe18c1f82e0580a80f01a024018a172, 0xe71f43e01f03a0700a87196, 0xca07421b6, 0x2600c1702804000061bd, 0x3a1e021c9, 0x750c207c0281c0340500900c010008b1d7, 0x5f06607431ec, 0x7a81502603c0680b0e41a81902e0580a8c1f1, 0x3a1a02201, 0x3081f00a1880e0140180088224, 0x3507c0b80e0180200387227, 0x3285707a08c0c8150220043c0580a0118220420800e01001c0240314236, 0x7e074223b, 0x2d8470840f019024020008823d, 0x3a8660780980e018020018823e, 0x2c008ee0dc1a83002e054080923f, 0x94c3386307c0780e01a0200189244, 0x7d81b02201c0085008c1008246, 0x1302404205c0b014026028008926e, 0x4f0300500901000c00872a5, 0x9a1141c01e038048630b, 0x8e1141d81e038048630e, 0x670c609c3f03e0700780700c008008b319, 0x1887a0f01a01c01c024010831a, 0x921141d84203c0700900e018010a31b, 0x302610231f, 0x3b04e08c0f01c020010732f, 0x9a1140f01c0240386337, 0x1ec3e01e0380480700c00c0109339, 0xa1a1741e8270360440487007c0e81c03005c0a0e34d, 0x650c41802a0500841007351, 0xd4128180200185355, 0x630981202303e0700780e01801c030b360, 0xda18c0f01c0300486363, 0x650f41e01f03a0700a07365, 0x5f03a1b8339a, 0x1742887a0e81a053d2, 0x710d81882d0540840700900e018010b3e4, 0xbe1381702c0540a01202003c070a3f0, 0x28883d06a09c4400, 0x2021fc218350566382702e0480880f01a024008e40f, 0x2884f06608c5a042024008844b, 0x1e4310540841000e00e018010945b, 0x1e42e8620b41081d0380540780e00e018010d45d, 0xb41181e030048546e, 0x2e85907a0e41001c01c0108472, 0x1f81f0380680780e0180280389475, 0xca18409811038030648a, 0xea1bc3c0580a011864be, 0xb41181e03004854c2, 0x1e4378650d8188280420800d016028038030d4d8, 0x650ba188300500841001d0380540a00e01201c010f4db, 0x2087a0d41882101e03803084e1, 0x7f02603c058010f81c83706a0780c81702c054080f4e2, 0x2707c0e00f01c03404074e6, 0x710721e83c06a0c4110210400740a01001c008008f4e7, 0x5a0ac1281e03404864ec, 0x841f01e03806854ed, 0x7b05208c0a81301e02c3102c04c008b4f0, 0x2f85a0740a01101a01000884f1, 0x16c2b83204c08054f2, 0xa61442d03a05c0a064f3, 0xfa18c3f01e03404064f4, 0x7a81502603c0680b0a41281902e0580a8c4f7, 0x210f41e03501e03803074f8, 0x770fc1e80f01a03003874f9, 0x960d0170280400780e018020018a4fd, 0x1e40a80b002390350600a81281a02a048080d502, 0x320620941102104003c0708503, 0xf61b82704005c0b01502003c070a504, 0x14c278420200085508, 0x1ec398620200085509, 0x7080d0160042604a0580a8850c, 0x2704405c0a81202003c070850e, 0x160047706e0c00e81702c054080a510, 0x4a61f83c0700700c06516, 0x2583f0460804519, 0x14c24842020008551e, 0x3187c07c0f01301e0380188520, 0x5a08c1d01e0340606524, 0x6e0d00e81702c0500807528, 0xa41181e038048552a, 0x94c1e83b4ac0f8552b, 0x12983d052088452c, 0xda18c3801e030040652d, 0x94c3183b0f80f80f01c020018952e, 0x670c61c03703a05c0a81401e038040b52f, 0x16c298420200085530, 0x1fc3186e0c00b81401e0380689531, 0xc480d0166304532, 0x1dc3585f0d81802404603c0709533]
private def patchWords5_1 : List Nat := [0x1e43906a0c00d01902a0480809534, 0xf01d03906a0cc0e019014024028a535, 0x51104e0d81601c0280307536, 0xb61442781c0240106537, 0x2a8330461e0370680900e08539, 0x210f41e01401e038030753a, 0x358680c00a01302003c050853d, 0x410f4188300420500980f01c028030b53f, 0x3586703c0504541, 0x1ec338620080085544, 0x16c2881c0240105545, 0x1b8320620c0110200180240189546, 0xd4178180200185547, 0xf60fc340660c00900f01200c000a548, 0x6060d41d0280300480800c00c000a54a, 0x3507c0c80e018024040754b, 0x18c1f0380500780e00e018020954c, 0x2f8430f01a03302e0580a0854d, 0x1642181c01c030554f, 0xe60c41802c04c08c0e016026044080b553, 0x1842081e0380305555, 0x600981082002c0440800f01c030048b557, 0x1782003a0700d00c01000c0009558, 0x5f0961000f00800c000755a, 0x5e0b00e81a01c030040755b, 0xbe0e41187a0d41001d03405006009010018018e55c, 0x3843185f052180260420580800f01c034048d563, 0x1182003a05c0a00901000c000957e, 0x17c238440841001202203c0709584, 0x790c61443606809c1307595, 0x3b406862084088559b, 0xe108e0dc068e20bc1282102a044070b5ac, 0x2f8450760943604c0941181502603c070c5ad, 0x1da3847f03e0740e065be, 0x7c0e81c01e03806865c1, 0x630ae01c3f06e0d0120230400740e01401e038008f5d2, 0xde18c3404c0901182003a0700a0a5d3, 0x2b87e0f01b8340480800e81c02803c070c5d5, 0x31857098120230400740e01401e038048c5d6, 0x570a61b83404c09010075d7, 0x790c60ec1486c0b01482604808c1001c01e038048f5d9, 0x3905a07435f2, 0xe61a41502404404065fb, 0x1e4308740280305617, 0x2283f04a0b0461d, 0x1e4378560a8108561f, 0xca9980780e84625, 0xf21941a02c028030662e, 0x17c2286c0d01985630]
private def patchWords5 : List Nat := patchWords5_0 ++ patchWords5_1
private def patch5 : Patch := patchWords5.map (unpackEntry 12 11)
private def chunkGoal5 : Prop :=
  ∀ (v : Nat → Bool), tree5.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch5, CheckpointKernel.validCl v e.2

private def chunkCheck5 (trace : List Nat) : Bool :=
  checkChunk 12 4095 96 768 tree5
    (CheckpointKernel.BitStream.mk 0 0 trace) patch5

theorem chunkSound5 {trace} (h : chunkCheck5 trace = true) : chunkGoal5 :=
  fun _ => checkChunk_all h

private def tree6 : Clauses := applyPatch tree5 patch5
private def patchWords6_0 : List Nat := [0xf218c1d8290d81602904c0901182003803c048e004, 0xbc0482008, 0x72178201e, 0x721d03106007c0386025, 0x3986f0c4178405f, 0x221782060, 0xf21782062, 0x30bc0383069, 0x53092178306b, 0x398620bc038406e, 0xfe1cc34862008008606f, 0x7381b01e02c0385a09c1288075, 0x3c03c0480700c00c010707f, 0x398620bc1604080, 0xaa1a82f0520740b86085, 0x1c81f0220141e02c0400088086, 0x1fc3480a00800850bf, 0x3c0700700c01502603c05080d0, 0x2c80d0140240300500800c00890d3, 0x1901a01830d5, 0x1382303c0680a00e01802080d6, 0x961300a00c01001860d8, 0x2d81f0f01902a0520700a00c00800c010c0da, 0x6103e1882101201800870db, 0x820e81c02a03c03060dd, 0x7e08c0c00c01001860de, 0x660d81a01401800860e2, 0x1542584c01801850e3, 0x1c81f0060f840ea, 0x3c86f03203c40ed, 0x1e03806a0cc1602804202800890ef, 0x1c81f0220d81102002800880f1, 0x1982f02000840f5, 0x790c203030f7, 0x13dc3d81b02a044018780b01402003a0700d01702802401110f8, 0x1e83c03a07006850fb, 0x1642184c01c0305100, 0xe41a82401c0105102, 0x5b0820303103, 0x7381b01e02c0383a05c0a88110, 0x1e03505a0b01402503c0480109112, 0x14c248540280085117, 0xa40f832048010511c, 0x1f03204407d080280107123, 0x5d0b6128210300440787125, 0xa80f5f80784128, 0x560941f01e034048613f, 0x2b0420783140, 0x1f1682a02d0540901007142, 0x184310500881082001e0180089145, 0x5e0b8078314c, 0xfa1d4158270cc0786154, 0x8e1700f01201c0106155, 0x7d08e0ac138780e01a81d01e01c010b158, 0x11c2e04401c0105159, 0x7f0be0fc1486005c0b00f01a024008b15a, 0x27b81902a04c415e, 0x557e03e0780485166, 0x1d4388270221b8350640c40e81101e024010d16d, 0x1a43e064024010516e, 0x500600431b4, 0x2b8530a80e81702802803081b6, 0xf61cc3f01e02404061be, 0xea1840f8050340500900c010008a1d7, 0xd40f83204801051de, 0x760a41381000800861f5, 0x6541382506c07851f6, 0x7b0e21f81e01e00c01071f8, 0x3b8690fc0c01502203c04881fd, 0x3c8750ec0104201, 0x6541c83e06c0785202, 0x3c8610fc0784203, 0x188290240104206, 0x1d83104e0104207, 0xf21d43081b0980b06208, 0xd81301e8f8420a, 0x3b0621b834012018010720b, 0x1a43b06c0200305210, 0x1a83101c0104215, 0x3587e0f00e01402603c050821c, 0xce0443f07c0e4078621d, 0x7c0387c0e4190521e, 0x670221f83e0720c80e07220, 0xec1c8330280305222, 0x6103e014310140180087224, 0x6a0f8170180200386227, 0x1c81f0640680600800c0088228, 0xfe120230400580a80600a008008a229, 0x370661682704a090078722f, 0x7a1e83c06a0a81082003a054030a234, 0x7a0ac2a0480800786235, 0x650ae0f41181902a044008780b0140230440841001c0200240313236, 0x1c0183e078048523a, 0xe4178760e8188523b, 0x750cc0f013018020018723e, 0x1298670c60f80f01a0200188244, 0x1ac348070e4190524c, 0x1fc3486a0a01282101e024010925d, 0x1a4318390060a01001e028038925f, 0x1ce1a42f83900e00c7506a0c80a013022040078e262, 0x9ee054098039f00106264, 0xec1883c0240105267, 0xf01702401c010527d, 0xf019024024010527e, 0x1e036048010427f, 0xf0160260180185283, 0xf0190260240185286, 0xf01702c01c0305291, 0x1e0360580304294, 0xf81e02e03c0385296, 0xf81e03203c048529b, 0x1f03c06c078429e, 0x1702704401c01052b4, 0x1702904402401052b5, 0x2e05608801042b6, 0x1702604601801852ba, 0x1702904602401852bd, 0x1702704c01c03052c9, 0x2e05609803042cc, 0xce18c0f01a02003862cd]
private def patchWords6_1 : List Nat := [0x1782d01e03400852d5, 0x1f03706401c01052ea, 0x1f03906402401052eb, 0x3e0760c801042ec, 0x1f03606601801852f0, 0x1f03906602401852f3, 0x3886f0d00e81a02802401082fa, 0x1f03706c01c03052ff, 0x3e0760d80304302, 0x1f83e06e03c0385304, 0x1f83e07203c0485309, 0x3f07c0ec078430c, 0x790a81082000e018010730e, 0x2d8410880104313, 0x310f41e034038024010731a, 0x59082030331e, 0x1982d0d41881802a0240108320, 0x2483d06a130160260240108321, 0x7a0d41986a0a013016026024010a322, 0x7981b02603c0485a09c1208328, 0x7609c1181e020010632f, 0x3000682333, 0x3d87c03c0480700c00c0108339, 0x1f43c854084100533a, 0x2f0560a6018018533e, 0x1fc3c863006030533f, 0x5e0b61580304349, 0x7a0dc1a83403a05c078734a, 0x388680740d017028024010834f, 0x1d606c05809002bf0380600a0120230400740e01a02e0500792357, 0x3c06a0b41602804a024010835e, 0xc61302404607c0e00f01801c030a360, 0x3c87501c0104361, 0x1b43181e0300485363, 0x1c43403a0700d01401201c0109368, 0x1d8310240104369, 0x1a8270f01c03503801c010836a, 0xec138760c8010539a, 0x390420f833a4, 0x3d8780d0188240420700a00900e008008c3df, 0x9ee0640a80d01201063e0, 0x1c82301c03043e1, 0x2b05207833e3, 0xe21b03105a0a81080900e018010a3e4, 0x2c85501c01043e5, 0x16c0d87a0f01a8240440840a01301e008008d3e6, 0x17c2702e0580a81402404007893f0, 0x390420f83405, 0x3b0420f83414, 0x630060f81402403c0680c012010010b418, 0xee1cc3705a09c1206447, 0x154258230f00780c01201c0109451, 0x16c298540280305453, 0x16c2b8740c41802a0180240189455, 0x1885a0a81201401201c0108459, 0x720cc14814008008645b, 0x3c85d0c41682103a0700a80f00e018010c45d, 0x18c2f84508c0b01401e030048946d, 0xf21f03b014018010646f, 0x1f83e01e0240385471, 0x5d0b20f41c82001c0107472, 0x3f03e0700d00f0180280388475, 0x4b0920783477, 0x19430813022030548a, 0x2c8740c41802100e0180108497, 0x6b0d207834a1, 0xe41183e03c03854a2, 0x21b83004a0800b815028040078a4ad, 0xbc1681d03805c00864bd, 0x3c86301c03044d3, 0x3c86f0ca1b0310500841001a02c050030c4d8, 0xca174310600a01082003a0700a81401201c010e4db, 0x5e08c3e06607c0780c00e010018a4dd, 0xe41f03c03c03854e0, 0x410f41a83104203c03074e1, 0x9c1183c03c03854e3, 0x4e0f81c01e03404064e6, 0xe20e43d0780d4188220420800e814020008008e4e7, 0x1083e03c06844ed, 0x5b0ac1081e03602000874ef, 0x610c40e81502203c03074f5, 0xf81e01e02403854f6, 0x421e83c06a03c03064f8, 0x12c1a02e0500800f01802001894fd, 0x9c0187e0b40800d01001801894ff, 0x640c4128220420800787503, 0x1ec3704e0800b81602a0400789504, 0xbe1041d038054030650d, 0x4e0880b815024040078750e, 0x790720f80f00e0180107511, 0x4042e04c0580305512, 0x720f81901e0280486520, 0x350620740c0150220240108522, 0x6b0c20783526, 0x4042c8550480105527, 0x1482303c048452a, 0x1298630761f01f01e020018852e, 0xce18c3806e0740b81502803c040a52f, 0x3f8630dc1801702803c0688531, 0x3b86b0be1b03004808c0788533, 0xa2209c1b02c0280306536, 0x16c2884f0240105537, 0x421e83c02803c030653a, 0x821e8310600840a01301e028030a53f, 0x7e03c0680c0120200187542, 0x2d8510240104545, 0x6a0f819018024040654b, 0x3183e0700a00f00e018020854c, 0x2c84301c030454f, 0x2b07c0c80f0140240387552, 0x3084103c0304555, 0x18c3f03e0700a00f01801c0209556, 0xc0130210400580881001e030048a557, 0x1e43f07c03c0385559, 0x708630be0a43004c0840b01001e034048c563, 0x1702203c048010556f, 0x1702303c04c0185575, 0x1702603c0580305583, 0x2f847088108200240440788584, 0x1702703c05c0385585]
private def patchWords6_2 : List Nat := [0x1702903c064048558c, 0x2e0560780d84591, 0x1f03203c04801055a9, 0x5f08a0ec1286c0981282302a04c078b5ad, 0x1f03303c04c01855af, 0x1f03603c05803055bd, 0x1f03703c05c03855bf, 0xf81d03803c06855c1, 0x1f03903c06404855c5, 0x3e0760780d845ca, 0x1f83e03e07807855cf, 0xc615c0387e0dc1a0240460800e81c02803c008e5d2, 0x1cc3e06c01c03055d4, 0x570fc1e0370680901001d038050078b5d5, 0x630ae130240460800e81c02803c048b5d6, 0xfa1e42a04202800865d9, 0x14c2785402800855eb, 0x1f03205c08801055ee, 0x1d83307803045f2, 0x1f03305c08c01855f4, 0x1f03605c0980305602, 0x1f03705c09c0385604, 0x1f03905c0a40485609, 0x3e0760b8158460c, 0x23d47c0083613, 0x673ce80083614, 0x3fb7f80683616, 0x7c0b80f03617, 0x3116240183618, 0x3f97f4068361c, 0x2fb5f8018361e, 0x5b5b6c0183621, 0x24f4a00083624, 0x68dd1c0083628, 0x3b0420303629, 0xe4118260180185631, 0x7b0c20303633, 0x1c41287e0f80f80f0180280389634, 0x5f08209c1e02c0180287635, 0x390420303636, 0x420c8130180240186637, 0x138050060044638, 0x1843f01e0340305639, 0x7e07c0780d018024040763a, 0xc20d43f03e03c068663b, 0x9c1083e03c068563c, 0xc21f81f03803c068663d, 0x3d86208810820010018018863e, 0x7b0fc0780c014024040763f, 0x2f8430740e0140100180188640, 0x7f0ea1940c0100180187641, 0x3b07c0980d0120200187642, 0xc609c3f04c0901181d02a04406009010018018e643, 0x2f8590820304644, 0x17c2c8430180185646, 0x1642a84401c0105647, 0x1642e04401c0105648, 0x17c2387a0f01a8120220400309649, 0x3487e0c40c015024044078864a, 0x2f8470840e81802a044010864b, 0x1702201201c010564c, 0x5f0820841f03a03c030764e, 0x17c2081a0180285650, 0x410f41e03404c0900307651, 0xbe1043d0780d40306657, 0x5f0821e83c06a0940307658, 0x288490240104659, 0xbe0f41485008009812022040078a65a, 0xfe18c1f82403c030665b, 0xf01201201c010565e, 0x3706807809010012018010865f, 0xa41f03c03c0485660, 0xa41e0240240105663, 0x3c8750fc0b8150240400788664, 0x3f07a0dc0e81702a0500788665, 0x3d0561d0340600400787668, 0x158290480104669, 0x1c82301c030466b, 0x3f0d81a033060048078766c, 0x1fc3183f0c0078566d, 0x3d871024010466e, 0x1ec3887e03c048566f, 0x7b0e21f81e02603c0187670, 0x3486303c0484671, 0x1e43186c01c0305672, 0xf218c0186c0cc0306673, 0x1e43187e03c0385674, 0x1d43886c01c0305675, 0x1010f81703676, 0xc61f83901e0300486677, 0x4041d83204c088100180240189678, 0xfe18410878054030667a, 0x3905e0f81201e028010767b, 0x5a09c1282403a05c078767c, 0x630861f80f018024018767d, 0x5f0860e013018018018767e, 0x250fc1882003e0740d81a02204006009010018018f680, 0x7e0843d0780d40306681, 0x421e83c06a0540306682, 0x5909e0083686, 0x3f8600901182000a0080088688, 0x3c8740a8130210140180088689, 0x6608c3d06e0d00e8668a, 0xf21d80a00c008008668b, 0x5d0f41d0340600a81207694, 0x5d0821e83704e09007876b6, 0x1e606c0980f016004370600b41281d02e054080e6b8, 0x2186e0c01001902e04c08086b9]
private def patchWords6 : List Nat := patchWords6_0 ++ patchWords6_1 ++ patchWords6_2
private def patch6 : Patch := patchWords6.map (unpackEntry 12 11)
private def chunkGoal6 : Prop :=
  ∀ (v : Nat → Bool), tree6.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch6, CheckpointKernel.validCl v e.2

private def chunkCheck6 (trace : List Nat) : Bool :=
  checkChunk 12 4095 96 768 tree6
    (CheckpointKernel.BitStream.mk 0 0 trace) patch6

theorem chunkSound6 {trace} (h : chunkCheck6 trace = true) : chunkGoal6 :=
  fun _ => checkChunk_all h

private def tree7 : Clauses := applyPatch tree6 patch6
private def patchWords7_0 : List Nat := [0x1781008, 0x1c83604c0440485014, 0x5b0920cc2c0520700407017, 0xc61742182d0d81a82502a048030a019, 0xb6124198580a4040601e, 0xde18c3c0580a41186025, 0x3b87306608c3103a0200088026, 0x690c61e02c052094078704f, 0x18c1c8210d81a03002e03c050905f, 0x154288490060105060, 0x7e0f00680c0140240407062, 0x1e42d84906606c330520200089069, 0x1e436849080078506b, 0xd0d81301101e024010706c, 0x7f0ee1a43c0720b01481702a048078b06e, 0x2984f0200084074, 0x790ce1843901e0240107077, 0xca1d8310140200086079, 0xf21a4248330c41802002e03c008a07a, 0x770e61843403a05c0787080, 0x3b06e1482304007c0c87085, 0x7e1b0340660c007860cf, 0x398710ca1a83403a05c07880dc, 0x630d81a8330600980901101e024010b0e0, 0x790ca1241f83304a1f833062054040b0e8, 0x1242002404407850ec, 0x808790b61041984202000880f4, 0x1f43404a0900d01502804007890fa, 0xf21f83901e02804860ff, 0xfe1bc338620080086108, 0x790921d83104003c008710c, 0x3c84906618830040020008810f, 0xe41982f07c0405114, 0xb6054068030a41106115, 0x6e0d81a83402e058078711e, 0x920e41986e0d81a83404005c078a121, 0x650d81a01a02c0500987122, 0x1cc348650fc040512b, 0x630c21b0350660980901101e024010b12c, 0xe61bc328140200086133, 0x3986d0ca1841f03a05c0408139, 0x490720cc3c06c0d416029040020008b148, 0x3300a00c1f014024040714c, 0x720d42e04e0880b8614f, 0x521b0350680cc1301101e024010a150, 0x390b8138260440780b87151, 0x620c0050080040040007156, 0xee1bc3c06a0b01486157, 0x5a0843d0780d40a86160, 0x7706e0cc3d0780d41602902e040078b161, 0x298490200084165, 0x1a0043f07a0f0078616b, 0x3e13015024044010616f, 0x14c1b8330f41e03504e0540789173, 0x1ec3c06a0b0140250440540909190, 0xf41c8330b81582a01e03405091b7, 0x1c8210b815841c9, 0x19c3186c0980a81101e02401091cb, 0x3484301a1c0350540a01281e02a048050c1d6, 0x620942a04802802061df, 0x6d0d41881d02a04808871e0, 0x2182301a00c2503c05c0a881e9, 0xe30860043706a0c01602502e054080b1ec, 0x1d610c2083504a02c310600b00a81102003c030e1ed, 0x820b41282a03c03061ef, 0x521b0350660c41301101e024010a208, 0xeb08602c3c06c0cc16012022040030b20c, 0xfe1b02602a0480886212, 0x3185d0861041686c0d40b81502403c030c218, 0x650ba10c058740d81a833060094030b21f, 0x7b0ee1942e8430161d03606a094030b226, 0x2082d0b014825038054030822a, 0xd418025040054080622b, 0x7b0e619c318250d81a83404c0940e81c028024010f23b, 0xc21541d8290121f83d0740d41a0310580a01301902a0480880f0120180116246, 0x670760a43606a0980a81101e024010b24a, 0x1a1e03305808c018624f, 0x9e10c068780d81a8330620c013025024044080e258, 0x1e83c0740dc1a83403a050078925c, 0x7b0c60340187e080080725e, 0x7a0e41286e0d81a83403e03c050a262, 0xe618c3604e0981206263, 0x18c2c82d01a1e03606a08410015024044080d267, 0x18c068030fc1c85268, 0x114098030a81302401e01801092ad, 0x94c1982d0520952d02202800892c3, 0x318590061c81502404408082c4, 0x398630061001502404408082cf, 0x198310f41b83502a02401082d0, 0x670c6024028030fc06072d1, 0x7681b01a00c3d0780d41a015024044080c2d2, 0x3e47682404408052d3, 0x6c0d01982602a04808872d4, 0x843f07a0f00f852d5, 0x124350640c40785303, 0x3ac218410163b07304c034060930b, 0x1542783502a118120200080009310, 0x2c8430060304314, 0x338590d81a8310600981001d02e0540a0110120180110317, 0x760c40d81a0300480887318, 0x1da38c750780e41a8631b, 0xfe398360660981181202203c050a325, 0x9e10c3c072030048632a, 0x1a4338620540901101e0240109330, 0x9e10c3c0720d41286332, 0xf219c3187203c0486336, 0x72094108220280086337, 0x5284b05a0ac260220400500900c008008c338, 0x12c1582003c050533b, 0x338150e81b0340620c01301502804808810012018011033f, 0x5509e10c230380600987342, 0x1d8370f01a831058090118150240440800f0120180110344, 0x12c1281901a1a8310220400489347, 0x6b03203c36062044078734c, 0xa4128210d4188150220240109350, 0x2183b04a0a04352, 0xfb1e63a4780360600887358, 0x3886f0c40e81a0220240108362, 0x3b47083e0740e05366, 0x670d41881d02a048088736d]
private def patchWords7_1 : List Nat := [0x6309e1041782b04a0540787e0740e01101e024010f37e, 0x490d81a83104c0480880f012018010b39b, 0x410f01a8310300440800f012018010b39c, 0x358430d81a03004c0900e01802a018018c39d, 0x3806c0d419830050098100839e, 0xaa12c1682b03e13012022024010a39f, 0xd61e0390620901182003e0740e00900c008008e3a0, 0x2d0480740e01a02801c01083a1, 0x248620c01001d0380540880f01201c010c3a2, 0x2c0186a0d01882402a05008893a3, 0x318780d81a83404c0900e81c02a050008c3a5, 0x790ea1881202204001073bc, 0x338370f01b8350680b01202302e0540901001201801103dc, 0x6e0bc3c0720d40a863f3, 0x25305a1f83c0720d41182002a0440480600a008008f3f4, 0x2a01c1702a04801063f5, 0x3b04a1b0350660980a873f8, 0x440800a013024044080740f, 0xc8600800f81d0380540808412, 0x76094360680cc0a06446, 0x18c3f07207c0e81c03003c0489448, 0x358610d8030444d, 0x1ac3386c028030544e, 0x1f0321b0340660c01007454, 0x1e43386103c0105455, 0x1ac348630d80305461, 0x12c360680cc1305463, 0x318590a201c018440240108464, 0x358690d80304465, 0x7f0d81882602a0480887466, 0xd81a8340660980c015022024010a46c, 0x1280d0d818026040040078846e, 0x3606a0d01983104c0540888470, 0x124350640c41285473, 0x16024028780e41b035068098128240440840a0e474, 0x580700a00c340660941102103a050098c480, 0x7380b00e0140184a0881088485, 0x1f82501a1b034062098088849a, 0x1c434872024010549f, 0x686c0d01882602c05008884a4, 0x18c3082b04a1e83706a0740e01401e024010d4b8, 0x3c82904a0340286c0d41882602a04c0880f01802804904bd, 0x10c360680cc13054ce, 0x3806c0d4150260480740d014020024010c4d8, 0xb41281e03406054e2, 0x1fc3183b04a0a054e7, 0xce18c3901e03004864ef, 0x1d82501a1b03104c0500888508, 0x2a82902a01c3f0760e81881502403c048c514, 0x290fc1d83903e03c0487521, 0x5e0f81a01e0280486531, 0x1c0360680980c0160280240109546, 0xa20442403a0680a01201e024010a54a, 0x6a0940a8740d81a03104c0700a814022024010e554, 0x490600a81101201c0107557, 0x1e43a8720240105558, 0x4507e094355b, 0x3606a0d01983104c05009011020024010c57c, 0xb00a1c83606a0d01903104c0940a0b586, 0x2b0e81a0330600500807588, 0x680c418020028044080758d, 0x18c2782901e0340187e08c0f81d0380540880f0120080011590, 0xd8700d81a8310600981202003e0740e01a02e0500600900e0080014594, 0x7681b01a00c2d042074088859c, 0x360440186c0d01883004c0900f81d0380680b81401201c01125a7, 0xac3606a0cc1882603a0680901101e024010d5ac, 0x7b0720940686c0d4198260340540a0b5b9, 0xd21f03b01e02401065be, 0xbc1280f0d81a83304c08c0d01502603c048d5c8, 0x7d0c213c350620b412875f1, 0x4f0f41e0350620b4128761a, 0x2582b0d81983104c0680a01101e024010c61d, 0x730e21943103a0680887638, 0xfa1842b82b0d41983105a0940e81a028044078e661]
private def patchWords7 : List Nat := patchWords7_0 ++ patchWords7_1
private def patch7 : Patch := patchWords7.map (unpackEntry 12 11)
private def chunkGoal7 : Prop :=
  ∀ (v : Nat → Bool), tree7.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch7, CheckpointKernel.validCl v e.2

private def chunkCheck7 (trace : List Nat) : Bool :=
  checkChunk 12 4095 96 768 tree7
    (CheckpointKernel.BitStream.mk 0 0 trace) patch7

theorem chunkSound7 {trace} (h : chunkCheck7 trace = true) : chunkGoal7 :=
  fun _ => checkChunk_all h

private def tree8 : Clauses := applyPatch tree7 patch7
private def patchWords8_0 : List Nat := [0x6c0980883004, 0x630980883014, 0x1902a0343017, 0x5102601c0184c0900307019, 0x5206c0184c0440786054, 0x684c0440784057, 0x7881b02a0440487a0e81a08058, 0xec1281501e030505e, 0x29036130120220400787063, 0xb6a06c0c8150060786069, 0x1502603405858090010706c, 0x27c81500f3f040d5, 0x2581f00613040d8, 0x4c0540901102003c06870d9, 0x1cc3087e03c06850e0, 0x540981e01800850e1, 0x1c42887e0f41e00f01201c01090e4, 0xac1481f0361f83c07204400890f9, 0x7807e0f41e02804c0800c016024044080c0fa, 0x18c0a81301a1f83c02803c00890fe, 0x130240380500600a00e0180209106, 0x1b4208780e41a80900c014010910a, 0x2604805c0b0140260280088111, 0x388510760940a8030fc1e83c01e018010c114, 0x1c82509812014026028008811b, 0x3c40d8150221f83d0740d0188911d, 0x1c42883b04a00c3f07a0f00f80f014024010d12c, 0xa4128150980881001e0240109149, 0x1b01601c0086a0cc188300460800e81c02e054088f150, 0x710b41200d0120100107152, 0x51026044260480280307153, 0xa8030640a81201e014010815a, 0x178780e41c03502a0280088162, 0x6d0d618c0181e0240307163, 0x1483e0680800f0140240008174, 0x2a03c1f0380600786185, 0x710c81800900e0080007199, 0x2a04c01cf803c01061b7, 0x1502601c01cfc03c01071bc, 0x686c0d41802602c05408081cb, 0x1c4098110f41a03101a02800891cf, 0x130240300580a8130220400780d012010010d1e3, 0x3606a0d01982602c03c00881e5, 0x2f01a1f83c0720cc0a01301e028008b1e6, 0x260240440800f01a03005081e7, 0x750ce18c3502e05409071ea, 0x3d06a0c41282003005009811020024010c1ee, 0x750ce18c3504e09411071f3, 0xe21bc3f01e02804861f5, 0x3c8710a21e83205a0981200a00e018010c1f6, 0x1ec3681200800051f7, 0x710760940a84c0600a81101e024010b1f9, 0x3686103c06841fd, 0x821e8350620981281602804c010a200, 0xc604c0186e0d80306202, 0x861e83c06e0d01686204, 0x1480b00a00c260480440800f01a030048c208, 0x4f902b3f036066018020720c, 0x6d0c60343502a0440487211, 0x2a04c0386a0c40086212, 0x218010dc1a8310600b01281702a044080c213, 0x19c3087e03c0685214, 0x62014018660c00a013020028020a217, 0x2a01c150240440086218, 0x680cc188300400440807219, 0x72094390660c00981101a028008a21a, 0xda1ac3481f00e1c82604a090118a21c, 0x520940a8030c01301102003c010a21f, 0x7f0d61a0300480800e81802a044010b221, 0xec198220200085226, 0x1b43184106e1a8250480480800f010018008d22f, 0x6d0c606c0a80303c0307234, 0x4f08c1001903004c080723b, 0xc20dc1486e0d41a0290460400780800c008008e244, 0xa4128210980880f01201c0109246, 0xce18c2782904a1b01f03a0700a811010018008e247, 0x1b43182503604c35052098128220420500981001e0180091248, 0xec1683c024010524a, 0x3686503c068424c, 0x5702602c038010f41c83706a0a41382504208009810010008009324f, 0x361e83c06e0d41282402804c0800f014018008e251, 0x1287a0d4188150280440808257, 0x3f09c1302404005c0a07258, 0x338630361f83c06a094120140260400780a010018009025f, 0x19c318050061f8340600901009261, 0x1b0160043d0780c41802002a04c0881001e028008f264, 0xbc138220280085267, 0x3084304a1301802a0440800f014024010c269, 0x430900e014026040030726b, 0x4808c0e014026040030726e, 0x1d8290361301102003c0488274, 0x410f41e02604803c030727d, 0xd60a01302003c0506289, 0x14825042188300400740880f014024010c2b7, 0x1ec338630fc1802704808007892c4, 0x2183f04a0b042c6, 0xce0dc148270dc1a8340600480800f010008008e2c8, 0x6d0c60940a80303c03072cd, 0x3702a01c1502402401072ce, 0x1742084803402052cf, 0x5a0943f07a0f00e862d2, 0xb614c260360600b062d4, 0x2887a0dc1a03004e09001082db, 0xcc1482202000852ed, 0x260443d06e0d006862ef, 0x288050061202304002802082f9, 0x18d0ce18c0480503c0487317, 0x1b43181b02600c3406003c0309319, 0xc21f81f03a0700306325, 0x340600900e81c0280400308330, 0xda18c128030d40a80f012018010a332, 0x1e01c0360600a01302003e0740e0a335, 0xa8050140084338, 0x4f71e210c0d8110740e01a02e050038b33f, 0x943606a0cc1301501e034050934c, 0xe619c3180d00a1b02604a0500981202003c048e34e, 0x16c2984c0200305360, 0x6a0c01001502804c080736d, 0x2e8150260340584808c010837e, 0x4107a1f83c03803c0607387]
private def patchWords8_1 : List Nat := [0xc61843f01e034040639e, 0x3e13015024044030639f, 0x174258380680a01302202800893a5, 0x2380a00800843b0, 0xac1383003c04053b2, 0x4047586b1d81a03005c0980b093b5, 0x2883904a1301601401c03083dc, 0xd60343f0780e404863e0, 0x1b81b02602c008e00f41e0390700d41982c04c0901182002a0480800f01401800983e8, 0x1742a8780e01a853ea, 0x1742083a0700a853f4, 0x1742a8780e01a853f8, 0x11c350640c412853f9, 0x1010a20ec2e03c0640907407, 0xea1bc2a84f0f0008640b, 0x800a013024044080640f, 0x2530520943f0780e40e011012018010b435, 0x4f1f03c87504a0200087444, 0x3d8630fc1e0350680c0130240400700a81401e0280310448, 0x6c0d01982600a008008744e, 0x1d8210480104456, 0x1f43282b04e0943f07a0680789460, 0x18c098110fc1b8340280280089466, 0x1242500a008008546c, 0x780d01983004808c030746e, 0x800a0130240440806470, 0xe41b83306008c10017020020008a480, 0x1bc338620280085493, 0x3b04a1c833060020030749a, 0x8e0e815022008008649b, 0x940d8130f01c8340660c00a81101e018008d4a4, 0x6704a1f83906a0a41281401e034050b4ba, 0x470821e83506209401074d4, 0x4042e04604c01854d7, 0xba1043d0780d412864d8]
private def patchWords8 : List Nat := patchWords8_0 ++ patchWords8_1
private def patch8 : Patch := patchWords8.map (unpackEntry 12 11)
private def chunkGoal8 : Prop :=
  ∀ (v : Nat → Bool), tree8.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch8, CheckpointKernel.validCl v e.2

private def chunkCheck8 (trace : List Nat) : Bool :=
  checkChunk 12 4095 96 768 tree8
    (CheckpointKernel.BitStream.mk 0 0 trace) patch8

theorem chunkSound8 {trace} (h : chunkCheck8 trace = true) : chunkGoal8 :=
  fun _ => checkChunk_all h

private def tree9 : Clauses := applyPatch tree8 patch8
private def patchWords9_0 : List Nat := [0x881001, 0x148270060784004, 0x5206c2008, 0x4303e0143010, 0x290d00a81301e0280400700c010010b013, 0xc60cc0f0180240186014, 0xb6100190300580a813020008008a019, 0x610360342002a03c0487024, 0x3e87e07c0d01801e028040802a, 0xc206c2002a03c028602c, 0x34863052078402f, 0x730c61841d02e054030703e, 0x1841981b0061001501e0240009040, 0x3c0660b0140240460240108041, 0x318390520940f0140200308043, 0xce1e03103a0700a80f014008008a049, 0x268e60f01b033038058098804a, 0x6a0d01802002a050080704b, 0x1202003405c0a010018020018904d, 0x19c3281e034050504e, 0x1f83d07803c0685050, 0xe4148250c41800f0140200309051, 0x1041083e03c0305052, 0x4f0700c8150260200087054, 0x1fc3486a0c40c8150240080089055, 0x19c350620740b8150140080089057, 0x1a43c0380640c01502603c0509059, 0x961042061, 0x3082103c0304063, 0x9a1042064, 0x8e10c206a, 0x9210c206d, 0x9a10c2070, 0x8e1142076, 0x1cc318330d40a85077, 0x921142078, 0x9a114207b, 0x3603c0680b0150140180288080, 0x9611c2081, 0x3f07c0e81c01f01e0280408085, 0x961242087, 0x790c20940d82c03c0487099, 0x1842984f04a00c3c0400700c8150280400780c01402400110d0, 0x2c8310b41201401201c01080d4, 0x6140a81e01800850d5, 0x720941401401802060d8, 0x1f0f4180240460800f81d020008008b0d9, 0x1340780b01201c008780d81a83304e0901181c02c05409910da, 0x860941401e03405060e4, 0xda1841f03803c06060e9, 0x1c8370600800c81702002000890ec, 0x328680700a00c01401802080f1, 0x3d8710c201040f3, 0x3906a0cc180290400640a880f5, 0x268640c418040f9, 0x1841c83303600c2002a03c04890fa, 0x1c21a42681b0160043f07a0f01c83004a03c040e0fd, 0x6509a0140187e0c41802404603c048b100, 0x228330f01a01c0360500308105, 0x228330f01a01c0280280308107, 0xba12c260340580a06109, 0x3610016026004000610b, 0x4f0f01a8200380640a813020020008b10e, 0x1c81b0800c80f0120040008112, 0x3183705e1e83c06a0d01001902a04c090100140200090114, 0x1c4378650f00780c0140240189115, 0x4c068ea0e41b0350320580a89116, 0x4e0941901e028048611b, 0x5a0943d0780d00a06120, 0x6d0d610c108620c00a00f00c008008b125, 0x144268030cc18023012008000912c, 0xa21142403a0680a0612d, 0x624068010d81a83002c054080912f, 0xa4100190260480806132, 0xa213c200140240006135, 0x6506e0cc1386e0d40a87137, 0x920c8150240200086138, 0x3c8610d40b81602a0280088139, 0x730de1880a010008008713f, 0x3c86d0c4180240460800500600a008008c146, 0x7e4002149, 0x278400640c013020028008814e, 0x330360043d0780d4188220400780e8150240400780c0140240193150, 0x2d8530200304152, 0x430061201c02804c0307154, 0xb614c1802c0540986158, 0x630d01983004006409812020020008b15a, 0x2480a008008415c, 0x1fc2e8550c8188210300580a8915e, 0xd8440800b8100120040008168, 0x1f606c0c81301e0047306e0c013820038064098e16b, 0x3f8640c41102102804c080816d, 0xe618c3004e090100616f, 0x2a04c0181e0180106170, 0x1c8330361e0350400540780a012004000c172, 0x388690240104174, 0x1a03106009c120230400280089179, 0x6b0c81883004003c0507191, 0xa01301802c05409861bc, 0x10c2602c05009851eb, 0x6c0d41982602c05409871f9, 0x144248320540905207, 0x2582804c0804213, 0xd610c3004003c0506219, 0x2182c0500984223, 0x34028010d81903002c0480809249, 0x134320600480805264, 0xd4190310600881086269, 0x6c0d41a02602c0540a0726a, 0xe01a8310600a010862b9, 0x24703604c0780b00e00529014018008b2c5, 0x1043606a0580a852d3, 0xfe1f43486008810862dd, 0x10c340660c010052e8, 0xd81a03306009011862fb, 0x218380640980a00e0180208315, 0x430700b81401801c020731b, 0x1142e03c0580985321, 0x2282c0500984326, 0x1142a014018020532b]
private def patchWords9_1 : List Nat := [0x2280c0100184344, 0x2180c0100184347, 0x208210340304354, 0x8209c1e02c018028635a, 0x1041602a018028535f, 0x430740e014010018018739b, 0x59082030339c, 0x2c84301801843a3, 0x2081a01802843b6, 0x1041d03805403053ba, 0x1043d0780d403053bb, 0x821e83c06a09403063bc, 0x10c360680cc18053dc, 0x2702e0580a81402404007883f0, 0x1fc1602804c08053fb, 0xfe1282000c0100186438, 0x10c2002804c080544a, 0x2286c0d0198444f, 0x3184508c0b01401e0300488452, 0x144228250580a05460, 0x12c340660c01005469, 0x430f01a03302e0580a0746b, 0x1142002804c080546d, 0x961000f00800c0006473, 0xf31e20e81c03405c0a07474]
private def patchWords9 : List Nat := patchWords9_0 ++ patchWords9_1
private def patch9 : Patch := patchWords9.map (unpackEntry 12 11)
private def chunkGoal9 : Prop :=
  ∀ (v : Nat → Bool), tree9.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch9, CheckpointKernel.validCl v e.2

private def chunkCheck9 (trace : List Nat) : Bool :=
  checkChunk 12 4095 96 768 tree9
    (CheckpointKernel.BitStream.mk 0 0 trace) patch9

theorem chunkSound9 {trace} (h : chunkCheck9 trace = true) : chunkGoal9 :=
  fun _ => checkChunk_all h

private def tree10 : Clauses := applyPatch tree9 patch9
private def patchWords10_0 : List Nat := [0x6c1002, 0x61002006, 0x6101008, 0x138050060404009, 0x64100b, 0x4003c010300d, 0xa434040040078500f, 0x270800783013, 0x610800783014, 0x860a40a8400400786015, 0xe610c148400400786017, 0x2186c0d0198401f, 0x10c140260400305022, 0xc61f81f03c03c0406023, 0x2a04c02b0603c0086024, 0x630821a81501e0300487026, 0x3285101a00c380600900a01302003c010c027, 0x1cc348620200085028, 0x1941301e0240405029, 0x650d00b01402603c050702a, 0x542c04803c010502c, 0x521b8340660c00e018026040078a02d, 0x1241482703c008503d, 0x690c609c2c048050078703e, 0x921c0350620240106042, 0x2386a0c81884043, 0x430d81a03104e0280087044, 0x730d20940286c0d41881602a028008b04b, 0x3186109209c088050d01602302803c008c04f, 0x490820e01902a0080087052, 0x318570421a0300480800788057, 0x3383504e1a83101e0280088058, 0x1cc3484b05e0840286c0d4188290480880b0150280280091059, 0x318680b0130240380580a0805e, 0x338630c01382204003c0508062, 0x610fc0783069, 0x3e8610a601434062084008806f, 0x1642182e0580a05072, 0x1cc318680cc130240420280089077, 0xcc1400e01802050d7, 0xf20ec1386a0c80a80f014024010a17a]
private def patchWords10 : List Nat := patchWords10_0
private def patch10 : Patch := patchWords10.map (unpackEntry 12 11)
private def chunkGoal10 : Prop :=
  ∀ (v : Nat → Bool), tree10.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch10, CheckpointKernel.validCl v e.2

private def chunkCheck10 (trace : List Nat) : Bool :=
  checkChunk 12 4095 96 768 tree10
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
  checkChunk 12 4095 96 200 tree11
    (CheckpointKernel.BitStream.mk 0 0 trace) patch11

theorem chunkSound11 {trace} (h : chunkCheck11 trace = true) : chunkGoal11 :=
  fun _ => checkChunk_all h

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checkpointFalse (v : Nat → Bool)
    (checked0 : chunkGoal0) (checked1 : chunkGoal1) (checked2 : chunkGoal2) (checked3 : chunkGoal3) (checked4 : chunkGoal4) (checked5 : chunkGoal5) (checked6 : chunkGoal6) (checked7 : chunkGoal7) (checked8 : chunkGoal8) (checked9 : chunkGoal9) (checked10 : chunkGoal10) (checked11 : chunkGoal11) (hv : ∀ c ∈ makeRecipeCore 237447936 0 ps175 [(11, false)] 2263 c175_n12input, CheckpointKernel.validCl v c) : False := by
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

end CheckpointCase_c175_n12

private theorem c175_n12 (h0 : CheckpointCase_c175_n12.chunkGoal0) (h1 : CheckpointCase_c175_n12.chunkGoal1) (h2 : CheckpointCase_c175_n12.chunkGoal2) (h3 : CheckpointCase_c175_n12.chunkGoal3) (h4 : CheckpointCase_c175_n12.chunkGoal4) (h5 : CheckpointCase_c175_n12.chunkGoal5) (h6 : CheckpointCase_c175_n12.chunkGoal6) (h7 : CheckpointCase_c175_n12.chunkGoal7) (h8 : CheckpointCase_c175_n12.chunkGoal8) (h9 : CheckpointCase_c175_n12.chunkGoal9) (h10 : CheckpointCase_c175_n12.chunkGoal10) (h11 : CheckpointCase_c175_n12.chunkGoal11) : ReplayGoal 237447936 0 [(11, false)] :=
  recipe_sound (pairPermsOK (ps := ps175) permsOK175) (by decide)
    (fun v => CheckpointCase_c175_n12.checkpointFalse v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)
namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1

def H1 : Prop := CheckpointCase_c175_n12.chunkGoal0 ∧ CheckpointCase_c175_n12.chunkGoal1 ∧ CheckpointCase_c175_n12.chunkGoal2 ∧ True
def H2 : Prop := CheckpointCase_c175_n12.chunkGoal3 ∧ CheckpointCase_c175_n12.chunkGoal4 ∧ CheckpointCase_c175_n12.chunkGoal5 ∧ True
def H3 : Prop := CheckpointCase_c175_n12.chunkGoal6 ∧ CheckpointCase_c175_n12.chunkGoal7 ∧ CheckpointCase_c175_n12.chunkGoal8 ∧ True
def H4 : Prop := CheckpointCase_c175_n12.chunkGoal9 ∧ CheckpointCase_c175_n12.chunkGoal10 ∧ CheckpointCase_c175_n12.chunkGoal11 ∧ True

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4
  exact ⟨c175_n12 h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2.1 h2.2.2.1 h3.1 h3.2.1 h3.2.2.1 h4.1 h4.2.1 h4.2.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1
