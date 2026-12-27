import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1

open private ReplayGoal checkReplay replay_sound pairPermsOK refutation_sound makeCNF permOK FixedA column coverFixed cubeLeaf cubeSplit replayStream replayStream_sound compressedTrace rawTrace makeRecipeCore recipeReplayStream recipeReplayStream_sound recipe_sound from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1


local instance (a : Nat) : DecidableRel (FixedA a).Adj := by
  intro i j
  change Decidable (i ≠ j ∧ a.testBit (column (max i.val j.val) + min i.val j.val) = true)
  infer_instance

private def ps95 : List (Array (Fin 8)) := [#[0, 1, 2, 3, 4, 5, 6, 7], #[0, 1, 2, 3, 5, 4, 6, 7], #[1, 0, 2, 3, 4, 5, 6, 7], #[1, 0, 2, 3, 5, 4, 6, 7]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem permsOK95 : ps95.all (permOK (FixedA 107328256)) = true := by decide +kernel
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

private def c95_n12input : List Nat := [0x580010070002089000422100080310010091002010a004108200805040104088020411004400a008011401100180208030040206008500201021040200a08040821008024201100240210048040109008800a01001140218004044020808204101020820220084042010808, 0x20440202088042005008008a010800c02040180401030082801010108202005040420108080821010024202100240410048080109010800a020011404180040828008102801020300204201040810208101041021004204100840804108105400010c2000208c00040a40008, 0x1041041004208100841004108205400020540004184000822800102300020310004052000805400100580020070004089000822100100a1002082200400c4008401801040300201060040a0200804440100488021005004020a0080214010140402042080401410084022010, 0x488041005008020a010021402014040404208080141010402202020440402088082005010008a020800c04040180801030102801020108204005040820108100821020024204100240810048100109020800a04001140818004102800820280104030020820104101020820, 0x800a080011410180042028008402801080300210201042010208401041081004210100842004108405400040540008184001022800202300040310008052001005400200580040070008089001022100200a1004082200800c4010401802040300401060080a020100444020, 0xa1008082201000c4020401804040300801060100a0202004440400488081005010020a020021404014040804208100141020402204020440802088102005020008a040800c08040181001030202801040108208005041020108200821040024208100241010048200109040, 0x108210005042020108400821080024210100242010048400109080800a10001142018004402800880280110030022020104401020880104110100422010084400410880540008054001018400202280040230008031001005200200540040058008007001008900202210040, 0x2300100310020052004005400800580100070020089004022100800a1010082202000c4040401808040301001060200a0204004440800488101005020020a040021408014041004208200141040402208020441002088202005040008a080800c10040182001030402801080, 0x20442002088402005080008a100800c20040184001030802801100108220005044020108800821100024220100244010048800109100800a20001144018004802800900280120030024020104801020900104120100424010084800410900540010054002018400402280080, 0x104140100428010085000410a005400200540040184008022801002300200310040052008005401000580200070040089008022101000a1020082204000c4080401810040302001060400a0208004441000488201005040020a0800214100140420042084001410804022100, 0x830400501080022210002442008028400105080010a1000a0220021044000a088008111000822200801440002288008031002801200108240005048020109000821200024240100248010049000109200800a40001148018005002800a00280140030028020105001020a00, 0x2841008088200411040022208001441000188220009040801208008241000848200049040005208800141040028204005040020a08002141031010002a0200150020061004008a008008c01000c402000580400448080110810005082004110400062080200c1002018200, 0x800242020048400809080041210004242000248400029084000a10400142040028404005080400a10004142003010200222040022408140041044008208401040280208030041021008201201040140208018041004808201081040108208011041000608208021040044208, 0x30042021008402201080240210028042003008420101081020210104042004808420081082010210082042008408420041082008210081042004208400441084004210200842010108401021080044210002842100088408011080802210040442002088400051080006210, 0x2008140101028010205000440a08004140400828040105002020a00104140001828200085020010a01002140040428001085000050a08001140800228080045008008a00801140008228050020830002105000420500084050010811002100a0042082008408401080280210, 0x8001240800248020049030000a05000140500028060005022000a01400140440028028005020800a021001400a002800c005008400a0088014009002800a005000c00a08040140408028041005001200a08020140804028020805040080a04010140102028008405040040a0, 0x48024005004800600904020120204024020804800900904010120402024010404801080904008120401024010204800840904004120200824010104801020900044120002824100084808010900802120040424002084800110900006120800224080044800808900041120, 0x2004180200830010106000820c00044180001830200086020010c01002180040430002086000210c0000a181000230100046010008c0100118010023018000902800120280024030004811000900a00120220024014004810400901080120050024006004804200900440120, 0x280018030003011000600a000c02200180140030104006010800c00500180060030042006004400c00480180050030006006040200c02040180208030009006040100c04020180104030200406020080c00810180042030200206010040c00808180081030002206040020c0, 0x802028080405002080a00210140801028080205002040a00108140011028100105008020a00404140040828001105020010a01002140100428008085000410a00022140001428100045010008a00801140020228100025010004a008009400801280008250180006028000c0, 0x8020a0010414011002401100480048090005012020042400202480001490100032004005203000140500028050005006000a02200140140028044005002800a0208014021002800a005000c00a00840140088028009005000a00a000c0140804028040805004100a00120140, 0xd0032841006448200c88840194048032029006440600c802c0194804032840806502100c811201900a4032480406430080c84810192022032024406420180c80130190601032082206402440c81048190109032040a06402140c82018190103032000e064a002804020500, 0x408405201480a43008148481029060105202120a40814148042829b000033900006690000cc600019c200033240006618000cc8800198900033810006682000ca4200190c40032128006503000c98100191220032224006405800c80700193010032482006482400c8228019, 0x209092040a124021424d800029c80005348000a6300014e10002992000530c000a6440014c480029c08005341000a52100148620029094005281800a4c040149208029209005208a00a4034014a104029120805222100a501201480a4029101805200b00a5201014a102029, 0x86000932200126240024e040049a080092908012431002484a004940c00922440124038024980804924100924120124114024806804942080922410124442024a02404901480922030124016024a402049420409281081240890248052049240209218041242408248403049, 0x40481120290224406044802c08948041128408225021044811208900a4112480422430084484810892022112024422420184480130890601112082222402444481048890109112040a22402144482018890103112000e226c00024e400049a4000931800127080024c900049, 0x852120806424040c848003909b0001139000226900044c600089c2001132400226180044c88008989001138100226820044a4200890c401121280225030044981008912201122240224828044807008930101124820224824044822808900d011284102244820448884089, 0xe021260204249040849048109045021201a0425082084890410911082128090424052084880c10900582129008425081084a04210902242120148424900884860110909022124044424048884840310900262120c024241044848048909020921202124240064848102909, 0x122062100c0c40098188300831041106201220c408241880848310019062040a0c402141882018310103062000e0c6c00084e400109a4002131800427080084c90010986002132200426240084e040109a080212908042431008484a010940c021260404244880848890109, 0xa08006290800c431001884a003140c006260400c4488018889003120a006202c00c40380189808031241006241200c41140188068031420806224100c4442018a024031014806220300c4016018a402031420406281080c40890188052031240206218040c42408189011031, 0x12080a2221014501202880a405110180a200b0145081028a04205102240a20148144900828860105109020a24044144048828840305100260a20c02144104428804885102090a20212144006428810285100850a20806144040c288003851b00006348000c6180018c880031, 0x806122004c244180448820889100911220412244042448800c8910205122010a244100c48808189100071236000146900028c300051a0800a29080144250028a06005130200a22440144448028905005101600a201c0144c04028920805120900a208a0144034028a104051, 0x48401221880244250048a060091302012224402444480489050091016012201c0244c040489208091209012208a0244034048a1040911208122221024501204880a4091101812200b0245201048a1020914084122044824402904892010910c0212212042448088488091091, 0x101822200b0445081088a04211102242220148444900888860111109022224044444048888840311100262220c02444104488804891102092220212444006488810291100852220806444040c888003911b0001234800246300048c90009186001232200246240048d040091, 0x8060c2004c184104430804886102090c20212184006430810286100850c20806184040c30800386148402221880444250088a060111302022224404444480889050111016022201c0444c040889208111209022208a0444034088a1041111208222221044501208880a4111, 0xa4000c30c00186820030862006109400c28180184c08030891006111200c24140184058030807006130100c24820184824030822806100d00c2841018448203080a406110180c200b0185201030a10206140840c2044818402903092010610c020c212041848088308091061, 0x202230202446042018c08013181060130208226040244c08104981010930200326040814c0804298104033020206604001cc0889044104118820033107200110c3002219100443120088682011098102211220442224088501211080a422101224420c028841045108048a21, 0x890030381006068200c0a4201810c4030212806050300c09810181122030222406048280c080b018100e030260206049040c09048181045030201a06050820c08904181110830280906040520c0880c181005830284086050210c0811218100a430248046043008c08481181, 0x1485022030a04016140a40228142045028108a04089140805228124025021804a0424094090112810122502100ca040099408300a8104115020122a040825408084a810019502040aa040215408081a81000750360006069000c0c600181c20030324006061800c0c880181, 0x856020806c04040d808003b01a4005031800a07080140c90028186005032200a06240140e040281a0805029080a0431014084a028140c05026040a04488140889028120a050202c0a04038140980828124105024120a04114140806828142085022410a04442140a024281, 0xe06026020c049041809048301045060201a0c05082180890430111086028090c04052180880c30100586029008c05081180a04230102246020148c04900980860130109026024044c04048980840330100266020c02c041045808048b0102096020212c040065808102b01, 0x802072000c0e410041c8100839008107200120e6900300c6006019200c030c01807020300d0406010c40c02818180448830080706010450c020449804029300d2003018c006030c00c06440180a4203010c406021280c05030180981030112206022240c0482818080b0301, 0x420007224000e418001cc080039110007212000e602001ca040039208007280800e421001c8220039014007201800e440801c9008039101007208200e402401c8028039400807220100e408201c8084039004807200300e500101c8402039020407201080e400901c9001039, 0x10100b2082016402402c802805940080b2201016408202c808405900480b2003016500102c840205902040b2010816400902c900105908020b2080416404082c800305901010b2010216700001cd000039900007260000e620001ca400039840007248000e430001cc100039, 0x9132000a264000c4ce000059a0000b32000164c0002cc40005948000b3080016490002c860005982000b2840016448002c830005981000b2220016424002cc04005940800b2410016501002c842005904400b2028016403002c881005902200b2014016401802c9008059, 0x2020132204026408804c809009900a013200c026480404c88080990410132012026401404ca0040991008132041026404204c80240990018132800826420104c81020990084132004826480084c84010990402132020426400884c80030990401132040226404044c8040899, 0x6232080246404048c80409190011232001246400148c8001919c000133400026640004c98000998800132900026610004c92000990c00133040026508004c89000990600133020026444004c84800998080132810026482004ca0200990840132088026405004c8060099, 0x900232810046482008ca0201190840232088046405008c80601191020232044046402808c80301192010232202046410408c80481190050232801046440208c81041190108232009046400608ca0021190804232040846402108c90011190802232080446404088c8011119, 0x11000d212001a6020034a04006920800d210801a411003480a006900c00d204401a4804034880806904100d201201a4014034a00406910080d204101a4042034802406900180d210041a404083480028693000232900046490008c86001194200232240046418008c8880119, 0x80431204086240210c48012189200231210046241008c480811890022312000c6241004c48100989010131201026240044c4800498900053120006627000034d00006990000d260001a6200034a40006984000d248001a4300034c10006942000d224001a4180034c080069, 0x420031224006241800c4c080189110031212006260200c4a040189208031280806242100c48220189014031201806248080c48810189022031202406240280c48030189201031220206241040c48048189005031280106244020c48104189010831200906240060c4a002189, 0x20100e208201c4024038802807110080e204101c4012038800c07102040e201081c4009038900107104020e200441c4001838820087102010e202021c4020438800887100050e200061c70000c4d000189900031260006262000c4a400189840031248006243000c4c100189, 0x101032208206440240c88028191400832220106440820c88084191004832200306440810c88042191002432240046441008c880811910022322000c6441004c88100991010132201026440044c8800499100053220006644900038830007120800e204401c40280388030071, 0x247024004e042009c0820138101027020044e040019c08200b8102017020202e040205c08008b810009702000ae04000dc09800191240032224006441800c88880191208032280806441100c880a019100c032240406444080c88110191012032201406440180c89008191, 0x6007030200e044401c0848038180807028100e050101c0842038104407020280e040301c0901038110207020440e040481c0805038100607024020e044041c08208381009070200a0e050021c0880438102087020210e040121c0800c38140047021008e040811c08042381, 0x10033201006640100cc8010199001033200106640010cc8001199000133300001e500003c900007910000f210001e410003c810007901000f201001e401003c801007900100f200101e400103c800107900010f34000e061001c092003810c007030400e050801c08900381, 0x200038001805010200a00040140404028040805000100a010001400000280030030085006010800c00100180818030083006000600c04080180410030002006020200c02040180008030100006010000c000001900006650000cc9000199100033210006641000cc8100199, 0x22c05808500b008a016021202c022405800480b0108016011002c002005808380b0087016020c02c021805800300b0105016010a02c041005804200b0004016010602c020805800100b0101016010202c040005804000b0000016000401c0404038040807000100e020001c, 0x20006800000d0018016022e02c025c05804b00b0115016012a02c005405808a00b0094016022602c024c05808900b0092016002402c044405804880b0110016012002c004005808780b008f016021c02c023805800700b010d016011a02c043005804600b000c016021602c, 0x3406808600d008c01a0018034042c06804580d010a01a0114034042406804480d010801a0110034041c06804380d010601a010c034001806808280d008501a0208034021006800200d010301a0106034000c06808100d008201a0004034040406804080d000101a0200034, 0x21807800300f010501e000a03c021007804180f000301e020403c020807800100f008101e000203c020007800c80d011801a0030034045c06804b00d011501a0128034024c06808900d011101a0120034004006804780d000f01a021c034023806800700d010d01a011a034, 0x45c07804b00f001601e012a03c045007804a00f011301e012603c004c07808900f009201e002403c044407804880f001101e022003c024007800800f010f01e021c03c023807808680f008c01e021603c002c07808500f010901e011203c042007800400f008701e020c03c, 0x230088045811010a022021204402240880440110107022010e044001c0880830110105022010a044001408804201100830220204044020808808081100810220100044000008801080f00a001e004003c047c07804f00f009d01e023803c026c07804d00f009901e023003c, 0x2280980848130089026021004c02200980838130087026020c04c02180980828130005026020804c02100980020130103026010604c000c0980410130101026010204c0004098080013008002600220440440088008011010f022011e0440438088047011008d0220218044, 0x2240a8084015008802a010e05404180a8043015010502a010a05402100a8041815000302a020405400080a8080815008102a000205404000a8040015000002a002004c023c098007813010e026011c04c0038098086813008d026001a04c0430098046013000c026021604c, 0x1002e021e05c02380b8046817010c02e021605c022c0b8045017008902e021005c041c0b8043017008502e010805c040c0b8041817010202e000405c02040b8080017008002e001c05402340a8006815010c02a011805400300a8085815008b02a0214054]


namespace CheckpointCase_c95_n12
private def coreWords_0 : List Nat := [0x1d0160043, 0x1f0160043, 0x1901a0043, 0x1b01a0043, 0x1f01a0043, 0x1d0360043, 0xf00e00c3, 0x1f00e00c3, 0x1301200c3, 0x1d01200c3, 0x1f01200c3, 0x1301a00c3, 0x1901a00c3, 0x1301e00c3, 0x1901e00c3, 0x1d03200c3, 0x1500e0143, 0x1b00e0143, 0x1f00e0143, 0x110120143, 0x1f0120143, 0x1901a0143, 0x1b01a0143, 0x150220143, 0x1b0220143, 0x1501601c3, 0x1501e01c3, 0x130220243, 0x1d02a02c3, 0x1b0260343, 0x1302203c3, 0x1502203c3, 0x1902a03c3, 0x1b0260443, 0x1d0360443, 0x1d0320543, 0x370560843, 0x3d0560843, 0x3f0560843, 0x3905a0843, 0x3b05a0843, 0x3f05a0843, 0x3906e0843, 0x3b06e0843, 0x3d0720843, 0x3d0760843, 0x2f04e08c3, 0x3f04e08c3, 0x3305208c3, 0x3d05208c3, 0x3f05208c3, 0x3305a08c3, 0x3905a08c3, 0x3f05a08c3, 0x3305e08c3, 0x3905e08c3, 0x3d07208c3, 0x3504e0943, 0x3b04e0943, 0x3f04e0943, 0x310520943, 0x3f0520943, 0x3905a0943, 0x3b05a0943, 0x3f05a0943, 0x350620943, 0x3b0620943, 0x3906a0943, 0x3505609c3, 0x3705609c3, 0x3f05609c3, 0x3505e09c3, 0x3705e09c3, 0x3b06e09c3, 0x370560a43, 0x3d0560a43, 0x3f0560a43, 0x330620a43, 0x3d0620a43, 0x370660a43, 0x3d06a0ac3, 0x3b0660b43, 0x330620bc3, 0x350620bc3, 0x370660bc3, 0x3906a0bc3, 0x3906e0bc3, 0x3b0660c43, 0x3d06a0c43, 0x3d0760c43, 0x3b06e0cc3, 0x3d0720d43, 0x570961043, 0x5d0961043, 0x5f0961043, 0x5909a1043, 0x5b09a1043, 0x5f09a1043, 0x590ae1043, 0x5b0ae1043, 0x5d0b21043, 0x5d0b61043, 0x4f08e10c3, 0x5f08e10c3, 0x5309210c3, 0x5d09210c3, 0x5f09210c3, 0x5309a10c3, 0x5909a10c3, 0x5f09a10c3, 0x5309e10c3, 0x5909e10c3, 0x5d0b210c3, 0x5508e1143, 0x5b08e1143, 0x5f08e1143, 0x510921143, 0x5f0921143, 0x5909a1143, 0x5b09a1143]
private def coreWords_1 : List Nat := [0x5f09a1143, 0x550a21143, 0x5b0a21143, 0x590aa1143, 0x5509611c3, 0x5709611c3, 0x5f09611c3, 0x5509e11c3, 0x5709e11c3, 0x5b0ae11c3, 0x570961243, 0x5d0961243, 0x5f0961243, 0x530a21243, 0x5d0a21243, 0x570a61243, 0x5d0aa12c3, 0x5b0a61343, 0x530a213c3, 0x550a213c3, 0x570a613c3, 0x590aa13c3, 0x590ae13c3, 0x5b0a61443, 0x5d0aa1443, 0x5d0b61443, 0x5b0ae14c3, 0x5d0b21543, 0x770d61843, 0x7d0d61843, 0x7f0d61843, 0x790da1843, 0x7b0da1843, 0x7f0da1843, 0x790ee1843, 0x7b0ee1843, 0x7d0f21843, 0x7d0f61843, 0x6f0ce18c3, 0x7f0ce18c3, 0x730d218c3, 0x7d0d218c3, 0x7f0d218c3, 0x730da18c3, 0x790da18c3, 0x7f0da18c3, 0x730de18c3, 0x790de18c3, 0x7d0f218c3, 0x750ce1943, 0x7b0ce1943, 0x7f0ce1943, 0x710d21943, 0x7f0d21943, 0x790da1943, 0x7b0da1943, 0x7f0da1943, 0x750e21943, 0x7b0e21943, 0x790ea1943, 0x750d619c3, 0x770d619c3, 0x7f0d619c3, 0x750de19c3, 0x770de19c3, 0x7b0ee19c3, 0x770d61a43, 0x7d0d61a43, 0x7f0d61a43, 0x730e21a43, 0x7d0e21a43, 0x770e61a43, 0x7d0ea1ac3, 0x7b0e61b43, 0x730e21bc3, 0x750e21bc3, 0x770e61bc3, 0x790ea1bc3, 0x790ee1bc3, 0x7b0e61c43, 0x7d0ea1c43, 0x7d0f61c43, 0x7b0ee1cc3, 0x7d0f21d43, 0x971162043, 0x9d1162043, 0x9f1162043, 0x9911a2043, 0x9b11a2043, 0x9f11a2043, 0x9912e2043, 0x9b12e2043, 0x9d1322043, 0x9d1362043, 0x8f10e20c3, 0x9f10e20c3, 0x9311220c3, 0x9d11220c3, 0x9f11220c3, 0x9311a20c3, 0x9911a20c3, 0x9f11a20c3, 0x9311e20c3, 0x9911e20c3, 0x9d13220c3, 0x9510e2143, 0x9b10e2143, 0x9f10e2143, 0x911122143, 0x9f1122143, 0x9911a2143, 0x9b11a2143, 0x9f11a2143, 0x951222143, 0x9b1222143, 0x9912a2143, 0x9511621c3, 0x9711621c3, 0x9f11621c3, 0x9511e21c3]
private def coreWords_2 : List Nat := [0x9711e21c3, 0x9b12e21c3, 0x971162243, 0x9d1162243, 0x9f1162243, 0x931222243, 0x9d1222243, 0x971262243, 0x9d12a22c3, 0x9b1262343, 0x9312223c3, 0x9512223c3, 0x9712623c3, 0x9912a23c3, 0x9912e23c3, 0x9b1262443, 0x9d12a2443, 0x9d1362443, 0x9b12e24c3, 0x9d1322543, 0xb71562843, 0xbd1562843, 0xbf1562843, 0xb915a2843, 0xbb15a2843, 0xbf15a2843, 0xb916e2843, 0xbb16e2843, 0xbd1722843, 0xbd1762843, 0xaf14e28c3, 0xbf14e28c3, 0xb315228c3, 0xbd15228c3, 0xbf15228c3, 0xb315a28c3, 0xb915a28c3, 0xbf15a28c3, 0xb315e28c3, 0xb915e28c3, 0xbd17228c3, 0xb514e2943, 0xbb14e2943, 0xbf14e2943, 0xb11522943, 0xbf1522943, 0xb915a2943, 0xbb15a2943, 0xbf15a2943, 0xb51622943, 0xbb1622943, 0xb916a2943, 0xb515629c3, 0xb715629c3, 0xbf15629c3, 0xb515e29c3, 0xb715e29c3, 0xbb16e29c3, 0xb71562a43, 0xbd1562a43, 0xbf1562a43, 0xb31622a43, 0xbd1622a43, 0xb71662a43, 0xbd16a2ac3, 0xbb1662b43, 0xb31622bc3, 0xb51622bc3, 0xb71662bc3, 0xb916a2bc3, 0xb916e2bc3, 0xbb1662c43, 0xbd16a2c43, 0xbd1762c43, 0xbb16e2cc3, 0xbd1722d43, 0xd71963043, 0xdd1963043, 0xdf1963043, 0xd919a3043, 0xdb19a3043, 0xdf19a3043, 0xd91ae3043, 0xdb1ae3043, 0xdd1b23043, 0xdd1b63043, 0xcf18e30c3, 0xdf18e30c3, 0xd319230c3, 0xdd19230c3, 0xdf19230c3, 0xd319a30c3, 0xd919a30c3, 0xdf19a30c3, 0xd319e30c3, 0xd919e30c3, 0xdd1b230c3, 0xdb18e3143, 0xd11923143, 0xdf1923143, 0xd919a3143, 0xdb19a3143, 0xd51a23143, 0xdb1a23143, 0xd91aa3143, 0xd519631c3, 0xd719631c3, 0xdf19631c3, 0xd519e31c3, 0xd719e31c3, 0xdb1ae31c3, 0xd71963243, 0xdd1963243, 0xdf1963243, 0xd31a23243, 0xdd1a23243, 0xd71a63243, 0xdd1aa32c3, 0xdb1a63343, 0xd51a233c3]
private def coreWords_3 : List Nat := [0xd91ae33c3, 0xdb1a63443, 0xdd1aa3443, 0xdd1b63443, 0xdb1ae34c3, 0xf71e63bc3, 0xf91ee3bc3, 0x658c10160044, 0x668c101a0044, 0x6c8c10320044, 0x6d8c10360044, 0x6f8c103e0044, 0x638c300e00c4, 0x648c301200c4, 0x668c301a00c4, 0x678c301e00c4, 0x6c8c303200c4, 0x6f8c303e00c4, 0x638c500e0144, 0x648c50120144, 0x668c501a0144, 0x688c50220144, 0x6a8c502a0144, 0x658c701601c4, 0x678c701e01c4, 0x6d8c703601c4, 0x658c90160244, 0x688c90220244, 0x698c90260244, 0x6a8cb02a02c4, 0x698cd0260344, 0x688cf02203c4, 0x698cf02603c4, 0x6a8cf02a03c4, 0x6c8cf03203c4, 0x698d10260444, 0x6a8d102a0444, 0x6d8d10360444, 0x6d8d303604c4, 0x6c8d50320544, 0x768e501a0144, 0x778e701e01c4, 0x788ef02203c4, 0x668c105a0844, 0x6b8c106e0844, 0x6c8c10720844, 0x6d8c10760844, 0x6e8c107a0844, 0x6f8c107e0844, 0x638c304e08c4, 0x648c305208c4, 0x668c305a08c4, 0x678c305e08c4, 0x698c306608c4, 0x6c8c307208c4, 0x6f8c307e08c4, 0x638c504e0944, 0x648c50520944, 0x688c50620944, 0x6a8c506a0944, 0x6c8c50720944, 0x6d8c50760944, 0x6f8c507e0944, 0x658c705609c4, 0x678c705e09c4, 0x6a8c706a09c4, 0x6b8c706e09c4, 0x6d8c707609c4, 0x6f8c707e09c4, 0x688c90620a44, 0x698c90660a44, 0x6b8c906e0a44, 0x6e8c907a0a44, 0x6f8c907e0a44, 0x6a8cb06a0ac4, 0x6b8cb06e0ac4, 0x6e8cb07a0ac4, 0x6f8cb07e0ac4, 0x698cd0660b44, 0x6c8cd0720b44, 0x6d8cd0760b44, 0x6f8cd07e0b44, 0x688cf0620bc4, 0x698cf0660bc4, 0x6a8cf06a0bc4, 0x6b8cf06e0bc4, 0x6c8cf0720bc4, 0x698d10660c44, 0x6a8d106a0c44, 0x6d8d10760c44, 0x6e8d107a0c44, 0x6b8d306e0cc4, 0x6d8d30760cc4, 0x6c8d50720d44, 0x6d8d70760dc4, 0x6e8d907a0e44, 0x6e8db07a0ec4, 0x7c8f50720d44, 0x4688109a1044, 0x4b8810ae1044, 0x4c8810b21044, 0x4d8810b61044, 0x4e8810ba1044, 0x4f8810be1044, 0x4388308e10c4, 0x4688309a10c4, 0x498830a610c4, 0x4c8830b210c4, 0x4e8830ba10c4, 0x4f8830be10c4, 0x4388508e1144, 0x488850a21144, 0x4a8850aa1144, 0x4c8850b21144, 0x4d8850b61144, 0x4f8850be1144, 0x4788709e11c4, 0x4a8870aa11c4, 0x4b8870ae11c4, 0x4d8870b611c4]
private def coreWords_4 : List Nat := [0x4f8870be11c4, 0x498890a61244, 0x4b8890ae1244, 0x4e8890ba1244, 0x4f8890be1244, 0x4b88b0ae12c4, 0x4e88b0ba12c4, 0x4f88b0be12c4, 0x4988d0a61344, 0x4c88d0b21344, 0x4d88d0b61344, 0x4f88d0be1344, 0x4888f0a213c4, 0x4988f0a613c4, 0x4a88f0aa13c4, 0x4b88f0ae13c4, 0x4c88f0b213c4, 0x498910a61444, 0x4a8910aa1444, 0x4d8910b61444, 0x4e8910ba1444, 0x4b8930ae14c4, 0x4d8930b614c4, 0x4c8950b21544, 0x4e8950ba1544, 0x4c8970b215c4, 0x4d8970b615c4, 0x4e8990ba1644, 0x4e89b0ba16c4, 0x5b8a10ae1044, 0x5e8a10ba1044, 0x5f8a10be1044, 0x578a309e10c4, 0x598a30a610c4, 0x5e8a30ba10c4, 0x5f8a30be10c4, 0x538a508e1144, 0x568a509a1144, 0x588a50a21144, 0x5a8a50aa1144, 0x5c8a50b21144, 0x5d8a50b61144, 0x5f8a50be1144, 0x558a709611c4, 0x578a709e11c4, 0x5a8a70aa11c4, 0x5b8a70ae11c4, 0x5d8a70b611c4, 0x5f8a70be11c4, 0x598a90a61244, 0x5b8a90ae1244, 0x5e8a90ba1244, 0x5f8a90be1244, 0x5a8ab0aa12c4, 0x5b8ab0ae12c4, 0x5e8ab0ba12c4, 0x5f8ab0be12c4, 0x598ad0a61344, 0x5c8ad0b21344, 0x5d8ad0b61344, 0x5f8ad0be1344, 0x588af0a213c4, 0x598af0a613c4, 0x5a8af0aa13c4, 0x5b8af0ae13c4, 0x5c8af0b213c4, 0x598b10a61444, 0x5a8b10aa1444, 0x5d8b10b61444, 0x5e8b10ba1444, 0x5b8b30ae14c4, 0x5d8b30b614c4, 0x5c8b50b21544, 0x5e8b50ba1544, 0x5c8b70b215c4, 0x5d8b70b615c4, 0x5e8b90ba1644, 0x5e8bb0ba16c4, 0x4b8810ee1844, 0x4c8810f21844, 0x4d8810f61844, 0x4e8810fa1844, 0x4f8810fe1844, 0x438830ce18c4, 0x468830da18c4, 0x478830de18c4, 0x498830e618c4, 0x4c8830f218c4, 0x4e8830fa18c4, 0x4f8830fe18c4, 0x438850ce1944, 0x468850da1944, 0x488850e21944, 0x4a8850ea1944, 0x4c8850f21944, 0x4d8850f61944, 0x4f8850fe1944, 0x478870de19c4, 0x4a8870ea19c4, 0x4b8870ee19c4, 0x4d8870f619c4, 0x4f8870fe19c4, 0x498890e61a44, 0x4b8890ee1a44, 0x4e8890fa1a44, 0x4f8890fe1a44, 0x4b88b0ee1ac4, 0x4e88b0fa1ac4, 0x4f88b0fe1ac4, 0x4988d0e61b44, 0x4c88d0f21b44, 0x4d88d0f61b44, 0x4f88d0fe1b44, 0x4888f0e21bc4, 0x4988f0e61bc4, 0x4a88f0ea1bc4, 0x4b88f0ee1bc4, 0x4c88f0f21bc4, 0x498910e61c44, 0x4a8910ea1c44]
private def coreWords_5 : List Nat := [0x4d8910f61c44, 0x4e8910fa1c44, 0x4b8930ee1cc4, 0x4d8930f61cc4, 0x4c8950f21d44, 0x4e8950fa1d44, 0x4c8970f21dc4, 0x4d8970f61dc4, 0x4e8990fa1e44, 0x4e89b0fa1ec4, 0x568a10da1844, 0x5b8a10ee1844, 0x5c8a10f21844, 0x5e8a10fa1844, 0x5f8a10fe1844, 0x598a30e618c4, 0x5c8a30f218c4, 0x5e8a30fa18c4, 0x5f8a30fe18c4, 0x548a50d21944, 0x568a50da1944, 0x588a50e21944, 0x5a8a50ea1944, 0x5c8a50f21944, 0x5d8a50f61944, 0x5f8a50fe1944, 0x578a70de19c4, 0x5a8a70ea19c4, 0x5b8a70ee19c4, 0x5d8a70f619c4, 0x5f8a70fe19c4, 0x588a90e21a44, 0x598a90e61a44, 0x5b8a90ee1a44, 0x5e8a90fa1a44, 0x5f8a90fe1a44, 0x5a8ab0ea1ac4, 0x5b8ab0ee1ac4, 0x5e8ab0fa1ac4, 0x5f8ab0fe1ac4, 0x598ad0e61b44, 0x5c8ad0f21b44, 0x5d8ad0f61b44, 0x5f8ad0fe1b44, 0x588af0e21bc4, 0x598af0e61bc4, 0x5a8af0ea1bc4, 0x5b8af0ee1bc4, 0x5c8af0f21bc4, 0x598b10e61c44, 0x5a8b10ea1c44, 0x5d8b10f61c44, 0x5e8b10fa1c44, 0x5b8b30ee1cc4, 0x5d8b30f61cc4, 0x5c8b50f21d44, 0x5e8b50fa1d44, 0x5c8b70f21dc4, 0x5d8b70f61dc4, 0x5e8b90fa1e44, 0x5e8bb0fa1ec4, 0x6c8c10f21844, 0x7f8e113e2044, 0x748e51122144, 0x7a8e512a2144, 0x7f8e913e2244, 0x798ef12623c4, 0x7a8ef12a23c4, 0x7d8f313624c4, 0x7e8f513a2544, 0x7b8eb16e2ac4, 0x7f8eb17e2ac4, 0x7f8ed17e2b44, 0x7d8f71762dc4, 0x48088100040040006, 0x60088100100040006, 0x68088100140040006, 0x5c0901000e0080006, 0x64090100120080006, 0x600981001000c0006, 0x640981001200c0006, 0x5c0a01000e0100006, 0x680a0100140100006, 0x680c8100140240006, 0x540901100a0080086, 0xd8120220080085, 0x600a8110100140086, 0x740a81101a0140086, 0xd8180220200085, 0xd81a0220280085, 0x740d01101a0280086, 0x5c0a81200e0140106, 0x640a8120120140106, 0x780b81201c01c0106, 0x780c81201c0240106, 0xf01b0240380105, 0x580a01300c0100186, 0x700a0130180100186, 0x600b0130100180186, 0x780b01301c0180186, 0x700c0130180200186, 0x700c8130180240186, 0x780c81301c0240186, 0x5c0b01400e0180206, 0x680b0140140180206, 0x740b81401a01c0206, 0x740d01401a0280206, 0x740e01401a0300206, 0x5c0b01500e0180286, 0x600b0150100180286, 0x700c0150180200286, 0x700c8150180240286, 0x740e01501a0300286, 0x780b81601c01c0306, 0xd81802c0200305, 0xd81a02c0280305, 0xf01b02c0380305, 0x7c0e81701e0340386, 0x7c0f01701e0380386, 0xf81b03003c0405]
private def coreWords_6 : List Nat := [0x7c0e01801e0300406, 0x7c0d01901e0280486, 0x7c0e01901e0300486, 0x7c0f01901e0380486, 0xf81b03403c0505, 0x7c0e81a01e0340506, 0xf81e03603c0705, 0x7c0e81c01e0340606, 0x9c1102000e0080006, 0xa4110200120080006, 0xa01182001000c0006, 0xa8148200140240006, 0x158280420200085, 0x1582a0420280085, 0x9c1282200e0140106, 0xb81382201c01c0106, 0xb81482201c0240106, 0x1702b0440380105, 0x981202300c0100186, 0xb0120230180100186, 0xa0130230100180186, 0xb81302301c0180186, 0xb0140230180200186, 0xb0148230180240186, 0xb81482301c0240186, 0x9c1302400e0180206, 0xa8130240140180206, 0xb41382401a01c0206, 0xb41502401a0280206, 0xb41602401a0300206, 0xb81382601c01c0306, 0x1582804c0200305, 0x1582a04c0280305, 0x1702b04c0380305, 0xbc1682701e0340386, 0xbc1702701e0380386, 0x1782b05003c0405, 0xbc1602801e0300406, 0xbc1502901e0280486, 0xbc1602901e0300486, 0xbc1702901e0380486, 0x1782b05403c0505, 0xbc1682a01e0340506, 0x1782e05603c0705, 0xbc1682c01e0340606, 0xdc1903000e0080006, 0xe4190300120080006, 0xe41983001200c0006, 0x1d8320620080085, 0x1d8380620200085, 0x1d83a0620280085, 0xf41d03101a0280086, 0xdc1a83200e0140106, 0xe41a8320120140106, 0xf81b83201c01c0106, 0xf81c83201c0240106, 0x1f03b0640380105, 0xd81a03300c0100186, 0xf01a0330180100186, 0xe01b0330100180186, 0xf81b03301c0180186, 0xf01c0330180200186, 0xf01c8330180240186, 0xf81c83301c0240186, 0xdc1b03400e0180206, 0xe81b0340140180206, 0xf41b83401a01c0206, 0xf41d03401a0280206, 0xf41e03401a0300206, 0xdc1b03500e0180286, 0xf01c8350180240286, 0xf81b83601c01c0306, 0x1d83806c0200305, 0x1d83a06c0280305, 0x1f03b06c0380305, 0xfc1e83701e0340386, 0xfc1f03701e0380386, 0x1f83b07003c0405, 0xfc1e03801e0300406, 0xfc1d03901e0280486, 0xfc1e03901e0300486, 0xfc1f03901e0380486, 0x1f83b07403c0505, 0xfc1e83a01e0340506, 0x1f83e07603c0705, 0xfc1e83c01e0340606, 0x108208400040040006, 0x120208400100040006, 0x128208400140040006, 0x11c2104000e0080006, 0x124210400120080006, 0x1202184001000c0006, 0x1242184001200c0006, 0x11c2204000e0100006, 0x128220400140100006, 0x128248400140240006, 0x1142104100a0080086, 0x258420820080085, 0x120228410100140086, 0x1342284101a0140086, 0x258480820200085, 0x2584a0820280085, 0x1342504101a0280086, 0x11c2284200e0140106, 0x124228420120140106, 0x1382384201c01c0106, 0x1382484201c0240106, 0x2704b0840380105, 0x1182204300c0100186, 0x130220430180100186, 0x120230430100180186, 0x1382304301c0180186, 0x130240430180200186, 0x130248430180240186, 0x1382484301c0240186, 0x11c2304400e0180206, 0x128230440140180206, 0x1342384401a01c0206, 0x1342504401a0280206, 0x1342604401a0300206]
private def coreWords_7 : List Nat := [0x11c2304500e0180286, 0x1342384501a01c0286, 0x130240450180200286, 0x130248450180240286, 0x1342604501a0300286, 0x1382384601c01c0306, 0x2584808c0200305, 0x2584a08c0280305, 0x2704b08c0380305, 0x13c2684701e0340386, 0x13c2704701e0380386, 0x2784b09003c0405, 0x13c2604801e0300406, 0x13c2504901e0280486, 0x13c2604901e0300486, 0x13c2704901e0380486, 0x2784b09403c0505, 0x13c2684a01e0340506, 0x2784e09603c0705, 0x13c2684c01e0340606, 0x148288500040040006, 0x160288500100040006, 0x168288500140040006, 0x15c2905000e0080006, 0x164290500120080006, 0x1502985000800c0006, 0x1602985001000c0006, 0x1642985001200c0006, 0x15c2a05000e0100006, 0x1682a0500140100006, 0x1682c8500140240006, 0x1542905100a0080086, 0x2d8520a20080085, 0x1602a8510100140086, 0x1742a85101a0140086, 0x2d8580a20200085, 0x2d85a0a20280085, 0x1742d05101a0280086, 0x15c2a85200e0140106, 0x1642a8520120140106, 0x1782b85201c01c0106, 0x1782c85201c0240106, 0x2f05b0a40380105, 0x1582a05300c0100186, 0x1702a0530180100186, 0x1602b0530100180186, 0x1782b05301c0180186, 0x1702c0530180200186, 0x1702c8530180240186, 0x1782c85301c0240186, 0x15c2b05400e0180206, 0x1682b0540140180206, 0x1742b85401a01c0206, 0x1742d05401a0280206, 0x1742e05401a0300206, 0x15c2b05500e0180286, 0x1702c0550180200286, 0x1702c8550180240286, 0x1742e05501a0300286, 0x1782b85601c01c0306, 0x2d8580ac0200305, 0x2d85a0ac0280305, 0x2f05b0ac0380305, 0x17c2e85701e0340386, 0x17c2f05701e0380386, 0x2f85b0b003c0405, 0x17c2e05801e0300406, 0x17c2d05901e0280486, 0x17c2e05901e0300486, 0x17c2f05901e0380486, 0x2f85b0b403c0505, 0x17c2e85a01e0340506, 0x2f85e0b603c0705, 0x17c2e85c01e0340606, 0x88108200240440806, 0xa0108200300440806, 0xa8108200340440806, 0x9c1102002e0480806, 0xa4110200320480806, 0x901182002804c0806, 0xa01182003004c0806, 0xa41182003204c0806, 0x9c1202002e0500806, 0xa8120200340500806, 0xa8148200340640806, 0x941102102a0480886, 0xac110210360480886, 0xa0128210300540886, 0xb41282103a0540886, 0xac140210360600886, 0xac150210360680886, 0xb41502103a0680886, 0x9c1282202e0540906, 0xa4128220320540906, 0xb81382203c05c0906, 0xb81482203c0640906, 0xb81582203c06c0906, 0x981202302c0500986, 0xb0120230380500986, 0xa0130230300580986, 0xb81302303c0580986, 0xb0140230380600986, 0xb0148230380640986, 0xb81482303c0640986, 0x9c1302402e0580a06, 0xa8130240340580a06, 0xb41382403a05c0a06, 0xb41502403a0680a06, 0xb41602403a0700a06, 0x9c1302502e0580a86, 0xa0130250300580a86, 0xb41382503a05c0a86, 0xb0140250380600a86, 0xb0148250380640a86, 0xb41602503a0700a86, 0xb81382603c05c0b06, 0xac140260360600b06, 0xac150260360680b06, 0xb81582603c06c0b06, 0xbc1682703e0740b86]
private def coreWords_8 : List Nat := [0xbc1602803e0700c06, 0xbc1502903e0680c86, 0xbc1682a03e0740d06, 0xbc1682c03e0740e06, 0xc8188300240440806, 0xe0188300300440806, 0xe8188300340440806, 0xdc1903002e0480806, 0xe4190300320480806, 0xd01983002804c0806, 0xe01983003004c0806, 0xe41983003204c0806, 0xdc1a03002e0500806, 0xe81a0300340500806, 0xe81c8300340640806, 0xd41903102a0480886, 0xec190310360480886, 0xe01a8310300540886, 0xf41a83103a0540886, 0xec1c0310360600886, 0xec1d0310360680886, 0xf41d03103a0680886, 0xdc1a83202e0540906, 0xe41a8320320540906, 0xf81b83203c05c0906, 0xf81c83203c0640906, 0xd81a03302c0500986, 0xf01a0330380500986, 0xe01b0330300580986, 0xf81b03303c0580986, 0xf01c0330380600986, 0xf01c8330380640986, 0xf81c83303c0640986, 0xdc1b03402e0580a06, 0xe81b0340340580a06, 0xf41b83403a05c0a06, 0xf41d03403a0680a06, 0xf41e03403a0700a06, 0xdc1b03502e0580a86, 0xe01b0350300580a86, 0xf41b83503a05c0a86, 0xf01c0350380600a86, 0xf01c8350380640a86, 0xf41e03503a0700a86, 0xf81b83603c05c0b06, 0xec1c0360360600b06, 0xf81d83603c06c0b06, 0xfc1e83703e0740b86, 0xfc1d03903e0680c86, 0xfc1e83a03e0740d06, 0xfc1e83c03e0740e06, 0x108208400240440806, 0x120208400300440806, 0x128208400340440806, 0x11c2104002e0480806, 0x124210400320480806, 0x1102184002804c0806, 0x1202184003004c0806, 0x1242184003204c0806, 0x11c2204002e0500806, 0x128220400340500806, 0x128248400340640806, 0x1142104102a0480886, 0x12c210410360480886, 0x120228410300540886, 0x1342284103a0540886, 0x12c240410360600886, 0x12c250410360680886, 0x1342504103a0680886, 0x11c2284202e0540906, 0x124228420320540906, 0x1382384203c05c0906, 0x1382484203c0640906, 0x1382584203c06c0906, 0x1182204302c0500986, 0x130220430380500986, 0x120230430300580986, 0x1382304303c0580986, 0x130240430380600986, 0x130248430380640986, 0x1382484303c0640986, 0x11c2304402e0580a06, 0x128230440340580a06, 0x1342384403a05c0a06, 0x1342504403a0680a06, 0x1342604403a0700a06, 0x11c2304502e0580a86, 0x120230450300580a86, 0x1342384503a05c0a86, 0x130240450380600a86, 0x130248450380640a86, 0x1342604503a0700a86, 0x1382384603c05c0b06, 0x12c240460360600b06, 0x12c250460360680b06, 0x1382584603c06c0b06, 0x13c2684703e0740b86, 0x13c2584803e06c0c06, 0x13c2604803e0700c06, 0x13c2504903e0680c86, 0x13c2604903e0700c86, 0x13c2584a03e06c0d06, 0x13c2684a03e0740d06, 0x13c2684c03e0740e06, 0x148288500240440806, 0x160288500300440806, 0x168288500340440806, 0x15c2905002e0480806, 0x164290500320480806, 0x1502985002804c0806, 0x1602985003004c0806, 0x1642985003204c0806, 0x15c2a05002e0500806, 0x1682a0500340500806, 0x1682c8500340640806, 0x1542905102a0480886, 0x16c290510360480886, 0x1602a8510300540886, 0x1742a85103a0540886, 0x16c2c0510360600886]
private def coreWords_9 : List Nat := [0x16c2d0510360680886, 0x1742d05103a0680886, 0x15c2a85202e0540906, 0x1642a8520320540906, 0x1782b85203c05c0906, 0x1782c85203c0640906, 0x1582a05302c0500986, 0x1702a0530380500986, 0x1602b0530300580986, 0x1782b05303c0580986, 0x1702c0530380600986, 0x1702c8530380640986, 0x1782c85303c0640986, 0x15c2b05402e0580a06, 0x1682b0540340580a06, 0x1742b85403a05c0a06, 0x1742d05403a0680a06, 0x1742e05403a0700a06, 0x15c2b05502e0580a86, 0x1602b0550300580a86, 0x1742b85503a05c0a86, 0x1702c0550380600a86, 0x1702c8550380640a86, 0x1742e05503a0700a86, 0x1782b85603c05c0b06, 0x16c2c0560360600b06, 0x16c2d0560360680b06, 0x1782d85603c06c0b06, 0xc8188300440841006, 0xe0188300500841006, 0xe8188300540841006, 0xdc1903004e0881006, 0xe4190300520881006, 0xd01983004808c1006, 0xe01983005008c1006, 0xe41983005208c1006, 0xdc1a03004e0901006, 0xe81a0300540901006, 0xd41903104a0881086, 0xec190310560881086, 0xe01a8310500941086, 0xf41a83105a0941086, 0xec1c0310560a01086, 0xec1d0310560a81086, 0xf41d03105a0a81086, 0xdc1a83204e0941106, 0xe41a8320520941106, 0xf81b83205c09c1106, 0xf81c83205c0a41106, 0xf81d83205c0ac1106, 0xd81a03304c0901186, 0xf01a0330580901186, 0xe01b0330500981186, 0xf01c8330580a41186, 0xf81c83305c0a41186, 0xdc1b03404e0981206, 0xe81b0340540981206, 0xf41b83405a09c1206, 0xf41d03405a0a81206, 0xf41e03405a0b01206, 0xdc1b03504e0981286, 0xe01b0350500981286, 0xf41b83505a09c1286, 0xf01c0350580a01286, 0xf01c8350580a41286, 0xf41e03505a0b01286, 0xf81b83605c09c1306, 0xec1c0360560a01306, 0xec1d0360560a81306, 0xfc1e83705e0b41386, 0xfc1d03905e0a81486, 0xfc1e83a05e0b41506, 0x19c3206004e0901006, 0x1a8320600540901006, 0x1a8348600540a41006, 0x1a0328610500941086, 0x1a0330630500981186, 0x1b83306305c0981186, 0x1b0340650580a01286, 0x1b0348650580a41286, 0x1b43606505a0b01286, 0x1bc3686705e0b41386, 0x1bc3586805e0ac1406, 0x1bc3606805e0b01406, 0x1bc3506905e0a81486, 0x1bc3706b05e0b81586, 0x1d0398700680cc1806, 0x1e83a0700740d01806, 0x1f03c0750780e01a86, 0x148288500841042006, 0x160288500901042006, 0x168288500941042006, 0x15c2905008e1082006, 0x164290500921082006, 0x1502985008810c2006, 0x1602985009010c2006, 0x1642985009210c2006, 0x15c2a05008e1102006, 0x1682a0500941102006, 0x1682c8500941242006, 0x1542905108a1082086, 0x16c290510961082086, 0x1602a8510901142086, 0x1742a85109a1142086, 0x16c2c0510961202086, 0x16c2d0510961282086, 0x1742d05109a1282086, 0x15c2a85208e1142106, 0x1642a8520921142106, 0x1782b85209c11c2106, 0x1782c85209c1242106, 0x1582a05308c1102186, 0x1702a0530981102186, 0x1602b0530901182186, 0x1782b05309c1182186, 0x1702c0530981202186, 0x1702c8530981242186, 0x1782c85309c1242186, 0x15c2b05408e1182206, 0x1682b0540941182206]
private def coreWords_10 : List Nat := [0x1742b85409a11c2206, 0x1742d05409a1282206, 0x1742e05409a1302206, 0x15c2b05508e1182286, 0x1602b0550901182286, 0x1742b85509a11c2286, 0x1702c0550981202286, 0x1702c8550981242286, 0x1742e05509a1302286, 0x1782b85609c11c2306, 0x16c2c0560961202306, 0x16c2d0560961282306, 0x1782d85609c12c2306, 0x17c2e85709e1342386, 0x17c2f05709e1382386, 0x17c2d85809e12c2406, 0x17c2e05809e1302406, 0x17c2d05909e1282486, 0x17c2e05909e1302486, 0x17c2f05909e1382486, 0x17c2d85a09e12c2506, 0x17c2e85a09e1342506, 0x17c2e85c09e1342606, 0x188308600841042006, 0x1a0308600901042006, 0x19c3106008e1082006, 0x1a4310600921082006, 0x1903186008810c2006, 0x1a03186009010c2006, 0x1a43186009210c2006, 0x19c3206008e1102006, 0x1a8320600941102006, 0x1a8348600941242006, 0x1943106108a1082086, 0x1ac310610961082086, 0x1a0328610901142086, 0x1b43286109a1142086, 0x1ac340610961202086, 0x1ac350610961282086, 0x1b43506109a1282086, 0x19c3286208e1142106, 0x1a4328620921142106, 0x1b83386209c11c2106, 0x1b83486209c1242106, 0x1b83586209c12c2106, 0x1983206308c1102186, 0x1b0320630981102186, 0x1a0330630901182186, 0x1b83306309c1182186, 0x1b0340630981202186, 0x1b0348630981242186, 0x1b83486309c1242186, 0x19c3306408e1182206, 0x1a8330640941182206, 0x1b43386409a11c2206, 0x1b43506409a1282206, 0x1b43606409a1302206, 0x19c3306508e1182286, 0x1a0330650901182286, 0x1b43386509a11c2286, 0x1b0340650981202286, 0x1b0348650981242286, 0x1b43606509a1302286, 0x1b83386609c11c2306, 0x1ac340660961202306, 0x1ac350660961282306, 0x1b83586609c12c2306, 0x1bc3686709e1342386, 0x1bc3706709e1382386, 0x1bc3586809e12c2406, 0x1bc3606809e1302406, 0x1bc3506909e1282486, 0x1bc3606909e1302486, 0x1bc3706909e1382486, 0x1bc3586a09e12c2506, 0x1bc3686a09e1342506, 0x188308600a41442806, 0x1a0308600b01442806, 0x1a8308600b41442806, 0x19c310600ae1482806, 0x1a4310600b21482806, 0x190318600a814c2806, 0x1a0318600b014c2806, 0x1a4318600b214c2806, 0x19c320600ae1502806, 0x1a8320600b41502806, 0x1a8348600b41642806, 0x194310610aa1482886, 0x1ac310610b61482886, 0x1a0328610b01542886, 0x1b4328610ba1542886, 0x1ac340610b61602886, 0x1ac350610b61682886, 0x1b4350610ba1682886, 0x19c328620ae1542906, 0x1a4328620b21542906, 0x1b8338620bc15c2906, 0x1b8348620bc1642906, 0x1b8358620bc16c2906, 0x198320630ac1502986, 0x1b0320630b81502986, 0x1a0330630b01582986, 0x1b8330630bc1582986, 0x1b0340630b81602986, 0x1b0348630b81642986, 0x1b8348630bc1642986, 0x19c330640ae1582a06, 0x1a8330640b41582a06, 0x1b4338640ba15c2a06, 0x1b4350640ba1682a06, 0x1b4360640ba1702a06, 0x19c330650ae1582a86, 0x1a0330650b01582a86, 0x1b4338650ba15c2a86, 0x1b0340650b81602a86, 0x1b0348650b81642a86, 0x1b4360650ba1702a86, 0x1b8338660bc15c2b06, 0x1ac340660b61602b06, 0x1ac350660b61682b06]
private def coreWords_11 : List Nat := [0x1b8358660bc16c2b06, 0x1bc360680be1702c06, 0x1bc350690be1682c86, 0x1bc3586a0be16c2d06, 0x1bc3686a0be1742d06, 0x1dc3a8720ce1943106, 0x1e43a8720d21943106, 0x1e83b0740d41983206, 0x1dc3b0750ce1983286, 0x1f03c8750d81a43286, 0x1f83b8760dc19c3306, 0x1ec3d0760d61a83306, 0x1fc3e8770de1b43386, 0x1fc3f0770de1b83386, 0x1fc3d0790de1a83486, 0x1fc3e0790de1b03486, 0x1fc3d87a0de1ac3506, 0x1fc3e87a0de1b43506, 0x8c1001302000c0006, 0x9c1001702001c0006, 0xa4100190200240006, 0xa81001a0200280006, 0x88108120220080086, 0x158210360440085, 0xb41081d0220340086, 0x94110150240140106, 0x9c1101702401c0106, 0xa4110190240240106, 0x158220360480105, 0xb81101e0240380106, 0x90118140260100186, 0x98118160260180186, 0xa0118180260200186, 0xa4118190260240186, 0xb01181c0260300186, 0xb81181e0260380186, 0x98120160280180206, 0x9c1201702801c0206, 0xa81201a0280280206, 0xb01201c0280300206, 0xb41201d0280340206, 0xb01281c02a0300286, 0x9c1301702c01c0306, 0xa01301802c0200306, 0xa81301a02c0280306, 0x158260360580305, 0xb81301e02c0380306, 0xb41381d02e0340386, 0xb81381e02e0380386, 0xbc1381f02e03c0386, 0x158280360600405, 0xb01401c0300300406, 0xbc1401f03003c0406, 0xa81481a0320280486, 0xb01481c0320300486, 0xb81481e0320380486, 0xbc1481f03203c0486, 0x1582a0360680505, 0xb41501d0340340506, 0xbc1501f03403c0506, 0x1702b03c06c0705, 0x1782b03e06c0785, 0xb41601d0380340606, 0xbc1601f03803c0606, 0xbc1681f03a03c0686, 0xbc1701f03c03c0706, 0xdc1801702001c0006, 0xe0180180200200006, 0xc8188120220080086, 0xe0188180220200086, 0xe81881a0220280086, 0x1d8310360440085, 0xf41881d0220340086, 0xd4190150240140106, 0xdc1901702401c0106, 0xe4190190240240106, 0x1d8320360480105, 0xf81901e0240380106, 0xd0198140260100186, 0xd8198160260180186, 0xe0198180260200186, 0xe4198190260240186, 0xf01981c0260300186, 0xf81981e0260380186, 0xd81a0160280180206, 0xdc1a01702801c0206, 0xe81a01a0280280206, 0xf01a01c0280300206, 0xf41a01d0280340206, 0xd81a81602a0180286, 0xdc1a81702a01c0286, 0xe41a81902a0240286, 0xf01a81c02a0300286, 0xdc1b01702c01c0306, 0xe01b01802c0200306, 0xe81b01a02c0280306, 0x1d8360360580305, 0xf81b01e02c0380306, 0xf41b81d02e0340386, 0xf81b81e02e0380386, 0xfc1b81f02e03c0386, 0x1d8380360600405, 0xf01c01c0300300406, 0xfc1c01f03003c0406, 0xe81c81a0320280486, 0xf01c81c0320300486, 0xf81c81e0320380486, 0xfc1c81f03203c0486, 0x1d83a0360680505, 0xf41d01d0340340506, 0xfc1d01f03403c0506, 0x1f03b03c06c0705, 0x1f83b03e06c0785, 0xf41e01d0380340606, 0xfc1e01f03803c0606, 0xfc1e81f03a03c0686, 0xfc1f01f03c03c0706, 0x104200110200040006, 0x108200120200080006, 0x10c2001302000c0006]
private def coreWords_12 : List Nat := [0x11c2001702001c0006, 0x120200180200200006, 0x124200190200240006, 0x1282001a0200280006, 0x108208120220080086, 0x114208150220140086, 0x120208180220200086, 0x1282081a0220280086, 0x258410360440085, 0x1342081d0220340086, 0x114210150240140106, 0x11c2101702401c0106, 0x124210190240240106, 0x258420360480105, 0x1382101e0240380106, 0x110218140260100186, 0x118218160260180186, 0x120218180260200186, 0x124218190260240186, 0x1302181c0260300186, 0x1382181e0260380186, 0x118220160280180206, 0x11c2201702801c0206, 0x1282201a0280280206, 0x1302201c0280300206, 0x1342201d0280340206, 0x1182281602a0180286, 0x11c2281702a01c0286, 0x1202281802a0200286, 0x1242281902a0240286, 0x1302281c02a0300286, 0x1342281d02a0340286, 0x11c2301702c01c0306, 0x1202301802c0200306, 0x1282301a02c0280306, 0x258460360580305, 0x1382301e02c0380306, 0x1342381d02e0340386, 0x1382381e02e0380386, 0x13c2381f02e03c0386, 0x258480360600405, 0x1302401c0300300406, 0x13c2401f03003c0406, 0x1282481a0320280486, 0x1302481c0320300486, 0x1382481e0320380486, 0x13c2481f03203c0486, 0x2584a0360680505, 0x1342501d0340340506, 0x13c2501f03403c0506, 0x2704b03c06c0705, 0x2784b03e06c0785, 0x1342601d0380340606, 0x13c2601f03803c0606, 0x13c2681f03a03c0686, 0x13c2701f03c03c0706, 0x144280110200040006, 0x148280120200080006, 0x14c2801302000c0006, 0x150280140200100006, 0x15c2801702001c0006, 0x160280180200200006, 0x1682801a0200280006, 0x148288120220080086, 0x154288150220140086, 0x160288180220200086, 0x1682881a0220280086, 0x2d8510360440085, 0x1742881d0220340086, 0x15c2901702401c0106, 0x164290190240240106, 0x2d8520360480105, 0x1782901e0240380106, 0x150298140260100186, 0x158298160260180186, 0x160298180260200186, 0x164298190260240186, 0x1702981c0260300186, 0x1782981e0260380186, 0x1582a0160280180206, 0x15c2a01702801c0206, 0x1682a01a0280280206, 0x1702a01c0280300206, 0x1742a01d0280340206, 0x1582a81602a0180286, 0x15c2a81702a01c0286, 0x1642a81902a0240286, 0x1702a81c02a0300286, 0x15c2b01702c01c0306, 0x1602b01802c0200306, 0x1682b01a02c0280306, 0x2d8560360580305, 0x1782b01e02c0380306, 0x1742b81d02e0340386, 0x1782b81e02e0380386, 0x2d8580360600405, 0x1702c01c0300300406, 0x1682c81a0320280486, 0x1702c81c0320300486, 0x1782c81e0320380486, 0x2d85a0360680505, 0x1742d01d0340340506, 0x2f05b03c06c0705, 0x1742e01d0380340606, 0xc8180220400080006, 0xe0188280420200086, 0x1d8310560840085, 0xd0198240460100186, 0xd8198260460180186, 0xe0198280460200186, 0xe4198290460240186, 0xf01982c0460300186, 0xf81982e0460380186, 0xd81a0260480180206, 0xdc1a02704801c0206, 0xe81a02a0480280206, 0xf01a02c0480300206, 0xf41a02d0480340206, 0xe41a82904a0240286, 0xdc1b02704c01c0306]
private def coreWords_13 : List Nat := [0xe01b02804c0200306, 0xe81b02a04c0280306, 0x1d8360560980305, 0xf41b82d04e0340386, 0xf81b82e04e0380386, 0xfc1b82f04e03c0386, 0x1d8380560a00405, 0xf01c02c0500300406, 0xfc1c02f05003c0406, 0xe81c82a0520280486, 0xf01c82c0520300486, 0xf81c82e0520380486, 0xfc1c82f05203c0486, 0x1d83a0560a80505, 0xf41d02d0540340506, 0xfc1d02f05403c0506, 0x1f03b05c0ac0705, 0x1f83b05e0ac0785, 0xf41e02d0580340606, 0xfc1e02f05803c0606, 0xfc1e82f05a03c0686, 0xfc1f02f05c03c0706, 0x144280410800040006, 0x148280420800080006, 0x14c2804308000c0006, 0x150280440800100006, 0x15c2804708001c0006, 0x160280480800200006, 0x164280490800240006, 0x1682804a0800280006, 0x148288420820080086, 0x154288450820140086, 0x160288480820200086, 0x1682884a0820280086, 0x2d8510961040085, 0x1742884d0820340086, 0x154290450840140106, 0x15c2904708401c0106, 0x164290490840240106, 0x2d8520961080105, 0x1782904e0840380106, 0x150298440860100186, 0x158298460860180186, 0x160298480860200186, 0x164298490860240186, 0x1702984c0860300186, 0x1782984e0860380186, 0x1582a0460880180206, 0x15c2a04708801c0206, 0x1682a04a0880280206, 0x1702a04c0880300206, 0x1742a04d0880340206, 0x1582a84608a0180286, 0x15c2a84708a01c0286, 0x1602a84808a0200286, 0x1642a84908a0240286, 0x1702a84c08a0300286, 0x1742a84d08a0340286, 0x15c2b04708c01c0306, 0x1602b04808c0200306, 0x1682b04a08c0280306, 0x2d8560961180305, 0x1782b04e08c0380306, 0x1742b84d08e0340386, 0x1782b84e08e0380386, 0x17c2b84f08e03c0386, 0x2d8580961200405, 0x1702c04c0900300406, 0x17c2c04f09003c0406, 0x1682c84a0920280486, 0x1702c84c0920300486, 0x1782c84e0920380486, 0x17c2c84f09203c0486, 0x2d85a0961280505, 0x1742d04d0940340506, 0x17c2d04f09403c0506, 0x2f05b09c12c0705, 0x2f85b09e12c0785, 0x1742e04d0980340606, 0x17c2e04f09803c0606, 0x17c2e84f09a03c0686, 0x17c2f04f09c03c0706, 0xc4180210400440806, 0xc8180220400480806, 0xd0180240400500806, 0xdc1802704005c0806, 0xe0180280400600806, 0xe4180290400640806, 0xe81802a0400680806, 0xc8188220420480886, 0xd4188250420540886, 0xe81882a0420680886, 0xf41882d0420740886, 0xd4190250440540906, 0xdc1902704405c0906, 0xe4190290440640906, 0xd0198240460500986, 0xd8198260460580986, 0xe4198290460640986, 0xf01982c0460700986, 0xd81a0260480580a06, 0xdc1a02704805c0a06, 0xe81a02a0480680a06, 0xf41a02d0480740a06, 0xd81a82604a0580a86, 0xdc1a82704a05c0a86, 0xe41a82904a0640a86, 0xf41b82d04e0740b86, 0xe81c82a0520680c86, 0xf41d02d0540740d06, 0x144280410800440806, 0x148280420800480806, 0x14c2804308004c0806, 0x150280440800500806, 0x15c2804708005c0806, 0x160280480800600806, 0x164280490800640806, 0x1682804a0800680806, 0x148288420820480886, 0x154288450820540886]
private def coreWords_14 : List Nat := [0x160288480820600886, 0x1682884a0820680886, 0x1742884d0820740886, 0x154290450840540906, 0x15c2904708405c0906, 0x164290490840640906, 0x150298440860500986, 0x158298460860580986, 0x160298480860600986, 0x164298490860640986, 0x1702984c0860700986, 0x1782984e0860780986, 0x1582a0460880580a06, 0x15c2a04708805c0a06, 0x1682a04a0880680a06, 0x1702a04c0880700a06, 0x1742a04d0880740a06, 0x1582a84608a0580a86, 0x15c2a84708a05c0a86, 0x1602a84808a0600a86, 0x1642a84908a0640a86, 0x1702a84c08a0700a86, 0x1742a84d08a0740a86, 0x15c2b04708c05c0b06, 0x1602b04808c0600b06, 0x1682b04a08c0680b06, 0x1782b04e08c0780b06, 0x1742b84d08e0740b86, 0x1702c04c0900700c06, 0x1682c84a0920680c86, 0x1702c84c0920700c86, 0x1742d04d0940740d06, 0x1742e04d0980740e06, 0x184300510a01042006, 0x188300520a01082006, 0x18c300530a010c2006, 0x190300540a01102006, 0x19c300570a011c2006, 0x1a0300580a01202006, 0x1a4300590a01242006, 0x1a83005a0a01282006, 0x188308520a21082086, 0x194308550a21142086, 0x1a0308580a21202086, 0x1a83085a0a21282086, 0x1ac3085b0a212c2086, 0x1b43085d0a21342086, 0x194310550a41142106, 0x19c310570a411c2106, 0x1a4310590a41242106, 0x1ac3105b0a412c2106, 0x1b83105e0a41382106, 0x190318540a61102186, 0x198318560a61182186, 0x1a0318580a61202186, 0x1a4318590a61242186, 0x1b03185c0a61302186, 0x1b83185e0a61382186, 0x198320560a81182206, 0x19c320570a811c2206, 0x1a83205a0a81282206, 0x1b03205c0a81302206, 0x1b43205d0a81342206, 0x198328560aa1182286, 0x19c328570aa11c2286, 0x1a0328580aa1202286, 0x1a4328590aa1242286, 0x1b03285c0aa1302286, 0x1b43285d0aa1342286, 0x19c330570ac11c2306, 0x1a0330580ac1202306, 0x1a83305a0ac1282306, 0x1ac3305b0ac12c2306, 0x1b83305e0ac1382306, 0x1b83385e0ae1382386, 0x1bc3385f0ae13c2386, 0x1ac3405b0b012c2406, 0x1b03405c0b01302406, 0x1bc3405f0b013c2406, 0x1a83485a0b21282486, 0x1b03485c0b21302486, 0x1b83485e0b21382486, 0x1bc3485f0b213c2486, 0x1ac3505b0b412c2506, 0x1b43505d0b41342506, 0x1bc3505f0b413c2506, 0x1bc3685f0ba13c2686, 0x300400400004, 0x310420440084, 0x320440480104, 0x3304604c0184, 0x340480500204, 0x3504a0540284, 0x3604c0580304, 0x3704e05c0384, 0x380500600404, 0x390520640484, 0x3a0540680504, 0x760ac0d83, 0x3c0580700604, 0x3d05a0740684, 0x3e05c0780704, 0x3f05e07c0784, 0x500800400004, 0x510820440084, 0x520840480104, 0x5308604c0184, 0x540880500204, 0x5508a0540284, 0x5608c0580304, 0x5708e05c0384, 0x580900600404, 0x590920640484, 0x5a0940680504, 0xb612c0d83, 0x5c0980700604, 0x5d09a0740684, 0x5e09c0780704, 0x5f09e07c0784, 0x13e2f82]
private def coreWords_15 : List Nat := [0x10017c2783, 0xbf13e4003, 0x10113a2f03, 0x809021782704, 0x808bd13a4084, 0x1031362e83, 0x819041742684, 0x818bb1364104, 0x1051322e03, 0x829061702604, 0x828b91324184, 0x10712e2d83, 0x8390816c2584, 0x8490a1682504, 0x10b1262c83, 0x3e0f82, 0x13e07c0783, 0x13f03a0f03, 0x9f9400780704, 0x9f83d03a5004, 0x1410360e83, 0xa083b0365084, 0x1430320e03, 0x17c07c0783, 0x3f03e5f03, 0x17d03a0f03, 0xbe97e0780704, 0xbe83d03a5f84, 0x17f0360e83, 0x3a0682, 0x1fa0380683, 0x1d0367e83, 0xfd9fc0380684, 0xfd81d0367f04, 0x3fa0642, 0x1fd3fc0603, 0x1ff4000603, 0x20102a0483, 0x100a020280484, 0x1008150268084, 0x101a040280484, 0x1018150268104, 0x20501a0283, 0x102a060180284, 0x10280d0168184, 0x103a080180284, 0x10380d0168204, 0x2090120103, 0x104a0a0100104, 0x10480900a8284, 0x20b00e0083, 0x105a0c00c0084, 0x1058070068304, 0x106a0e0100104, 0x10680900a8384, 0x107a1000c0084, 0x1078070068404, 0x21107a0e83, 0x108a120780e84, 0x10883d0768484, 0x109a140780e84, 0x10983d0768504, 0x2150720d83, 0x10aa160700d84, 0x10a83906e8584, 0x10ba180700d84, 0x10b83906e8604, 0x21906a0c83, 0x10ca1a0680c84, 0x10c8350668684, 0x10da1c0680c84, 0x10d8350668704, 0x21d05a0a83, 0x10ea1e0580a84, 0x10e82d0568784, 0x10fa200580a84, 0x10f82d0568804, 0x110a220500904, 0x11082904a8884, 0x22304e0883, 0x111a2404c0884, 0x1118270468904, 0x112a260500904, 0x113a2804c0884, 0x1138270468a04, 0x2290ba1683, 0x3e0402, 0x2b803c0403, 0x1f022ae03, 0x2b903a0083, 0x15caba0380084, 0x15c81d006ae84, 0x2bb0360183, 0x15dabc0340184, 0x15d81b00eaf04, 0x2bd02a0303, 0x15eabe0280304, 0x15e81501aaf84, 0x2bf0260283, 0x15fac00240284, 0x15f813016b004, 0x160ac203c0404, 0x16081f022b084, 0x2c301e0003, 0x161ac401c0004, 0x16180f002b104, 0x162ac60280304, 0x16281501ab184, 0x163ac80240284, 0x163813016b204, 0x164aca0340184, 0x16481b00eb284, 0x165acc0380084, 0x16581d006b304, 0x166ace01c0004, 0x16680f002b384, 0x2cf07e0c03, 0x167ad007c0c04, 0x16783f062b404, 0x2d107a0883]
private def coreWords_16 : List Nat := [0x168ad20780884, 0x16883d046b484, 0x2d30760983, 0x169ad40740984, 0x16983b04eb504, 0x2d506a0b03, 0x16aad60680b04, 0x2d70660a83, 0x16bad80640a84, 0x16c83f062b684, 0x16d82f042b704, 0x16eade0680b04, 0x16fae00640a84, 0x17083b04eb884, 0x171ae40780884, 0x17282f042b984, 0x2e70be1403, 0x17385f0a2ba04, 0x2e90ba1083, 0x37603c0403, 0x37703a0183, 0x1bbb780380184, 0x3790360083, 0x1bcb7a0340084, 0x1bc81b006de84, 0x6f60642, 0x37b6f80603, 0x37d6fc0603, 0x37f02a0283, 0x1bf815016e004, 0x3810260303, 0x1c0b820240304, 0x1c081301ae084, 0x1c1b8403c0404, 0x38501e0003, 0x1c280f002e184, 0x1c3b880240304, 0x1c381301ae204, 0x1c4815016e284, 0x38b0120103, 0x1c580900ae304, 0x1c6b8e0380184, 0x1c780900ae404, 0x1c8b920340084, 0x1c881b006e484, 0x1c980f002e504, 0x39507e0c03, 0x1cab9607c0c04, 0x1ca83f062e584, 0x39707a0983, 0x1cbb980780984, 0x1cb83d04ee604, 0x3990760883, 0x1ccb9a0740884, 0x1cc83b046e684, 0x39b0720d83, 0x1cdb9c0700d84, 0x1cd83906ee704, 0x1ceb9e0700d84, 0x1ce83906ee784, 0x1cfba00680a84, 0x3a10660b03, 0x1d0ba20640b04, 0x1d183f062e904, 0x1d282f042e984, 0x1d3ba80640b04, 0x1d4baa0680a84, 0x1d5bac0500904, 0x1d683d04eeb84, 0x1d7bb00500904, 0x1d8bb20740884, 0x1d982f042ed04, 0x3b50be1403, 0x1dabb60bc1404, 0x3b70ba1183, 0x3e0382, 0x47403c0383, 0x23ac760380684, 0x23a81d0371d84, 0x23bc780380684, 0x23b81d0371e04, 0x23cc7a0300104, 0x47b8f80203, 0x47d02a0303, 0x23ec7e0280304, 0x23e81501b1f84, 0x23f8130172004, 0x4810220003, 0x240c820200004, 0x2408110032084, 0x241c8403c0384, 0x242c860280304, 0x24281501b2184, 0x2438130172204, 0x4899140203, 0x245c8c00c0084, 0x2458070072304, 0x246c8e0300104, 0x247c9000c0084, 0x2478070072404, 0x248c920200004, 0x2488110032484, 0x49307e0b83, 0x24983f05f2504, 0x49507a0e83, 0x57203c0383, 0x1f01f5c83, 0x5730320203, 0x2b9d740300204, 0x2b98190135d04, 0x575aec0103, 0x57702a0283, 0x2bbd780280284, 0x2bb8150175e04, 0x5790260303, 0x2bcd7a0240304, 0x2bc81301b5e84, 0x57b0220003, 0x2bd8110035f04, 0x2bed7e03c0384]
private def coreWords_17 : List Nat := [0x2be81f01f5f84, 0x2bfd800240304, 0x2bf81301b6004, 0x2c0d820280284, 0x2c08150176084, 0x2c1d840300204, 0x2c18190136104, 0x585b0c0103, 0x2c38110036204, 0x58907e0b83, 0x2c4d8a07c0b84, 0x2c483f05f6284, 0x58b0720a03, 0x2c5d8c0700a04, 0x2c58390536304, 0x58d06e0903, 0x2c6d8e06c0904, 0x2c683704b6384, 0x58f06a0a83, 0x2c7d900680a84, 0x5910660b03, 0x3e0002, 0x63003c0003, 0x1f0038c03, 0x63103a0183, 0x318e320380184, 0x31881d00f8c84, 0x6330360083, 0x31981b0078d04, 0x6350320103, 0x31ae360300104, 0x637c700203, 0x31ce3a0200384, 0x31c81101f8e84, 0x31de3c0200384, 0x31d81101f8f04, 0x63dc7c0203, 0x31fe400380184, 0x31f81d00f9004, 0x320e420300104, 0x32181b0079104, 0x322e4603c0004, 0x32281f0039184, 0x64707e0803, 0x323e4807c0804, 0x32383f0439204, 0x64907a0983, 0x324e4a0780984, 0x64b0760883, 0x6ee03c0003, 0x1f003bb83, 0x377ef00380084, 0x6f10360183, 0x37881b00fbc84, 0x379ef40300204, 0x379819013bd04, 0x6f5dec0103, 0x37bef80280484, 0x37cefa0280484, 0x37d81101fbf04, 0x37e81101fbf84, 0x37ff000180284, 0x380f020180284, 0x381f040300204, 0x381819013c104, 0x38281b00fc184, 0x707e100103, 0x384f0a0380084, 0x38581f003c304, 0x70d07e0803]
private def coreWords : List Nat := coreWords_0 ++ coreWords_1 ++ coreWords_2 ++ coreWords_3 ++ coreWords_4 ++ coreWords_5 ++ coreWords_6 ++ coreWords_7 ++ coreWords_8 ++ coreWords_9 ++ coreWords_10 ++ coreWords_11 ++ coreWords_12 ++ coreWords_13 ++ coreWords_14 ++ coreWords_15 ++ coreWords_16 ++ coreWords_17
private def coreClauses := coreWords.map fun w => (unpackEntry 0 11 w).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem coreEq : makeRecipeCore 107328256 0 ps95 [(11, false)] 2110 c95_n12input = coreClauses := by decide +kernel

private def tree0 : Clauses := loadBalancedAux (coreClauses.headD (0,0)) 12 coreClauses

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tree0Valid {v} (hv : ∀ c ∈ makeRecipeCore 107328256 0 ps95 [(11, false)] 2110 c95_n12input, CheckpointKernel.validCl v c) :
    tree0.All (CheckpointKernel.validCl v) := by
  rw [coreEq] at hv
  unfold tree0
  exact loadBalancedAux_all (hv _ (by decide +kernel)) _ _ hv

private def patchWords0_0 : List Nat := [0x3e0342004, 0x1d0120783009, 0x8900a2684b0901040907014, 0x4489606c0904015, 0x3a0442022, 0x5f83b06e08c450841040800f01c030048c15f, 0x16e2bc540a605c0a010018024018a163, 0x2241180512c090516a, 0x660c41a01a028020616b, 0x11a2244281e034060616d, 0xa11642980e018024018716e, 0x4d88103e2584173, 0x4488512c0404177, 0x4e0941181e0340386179, 0xf83c06c0b04190, 0x108a140780e84191, 0x9d17c2e04b01e0300507192, 0x4283703e2784e09a12c2404103c0480880d01401001901b9, 0x1762c45903c06409061c9, 0x2744d8951120f00e01a02802091e3, 0xf41881a0280205295, 0x2244b03806c0905296, 0xa9112258420820380407297, 0x224028960480785298, 0x1722d45709c11c2106299, 0xf01d0380600b81602a0500980f01c0340600a012020039129a, 0x1120144b082100090629b, 0xbf1722945400c010018729c, 0x25447818020018529d, 0xbb16e1f83a01e034050729e, 0xb916e0f45d0a805c0a0729f, 0x5208c1e01e03804862a0, 0x5e08c4c09210c0e062a1, 0x3e0780d832d6, 0x26442896028030534a, 0x4f0961200404353, 0x17a2a4550901142086361, 0x2e85c0a8034020537e, 0x1d42a8530780e01b0340640900e018028048d3a8, 0x3700a0f81e03803c0487409, 0x2110460840f01c0340600a012020038b45f, 0xc81802d0570a814c280748e, 0x220145a0a80680a0648f, 0x1f0360680504490, 0x2241b89a130208400240440800e01a0300500900a01001914bc, 0xbd1762cc5309011821874c8, 0x2cc5180e01802054d5, 0x760dc590a414009064f0, 0x41602403805006840652d, 0x1122584601c020030652e, 0x21107a0c4352f, 0x17a2e85401a0280206530, 0x2244f0960380405531, 0x17a2d4530981202186532, 0x16a2c45e01c01c0106533, 0xa51500680a00c0100187534, 0xb71682a01d0340500807535, 0x891060780e0180280487536, 0x1a02c0083a0680a00c014024010a537, 0x5189d17c2784b01e0300508538, 0x1702a05303a0700a00c012020018a539, 0x2244189603c07055db, 0xbf17228c5301c0180187609, 0x2b0420f0361c, 0xb41180507406856bd, 0x17e2845809011822866d8, 0xbe07c0783706, 0xbf1742d00d0140100087708, 0x10113a408370c, 0x1032082e8370e, 0xd80503c0084721, 0x3f80682726, 0x16e2845503a0700a86728, 0x10280d0168204734, 0xcb1a83485f0b41642807736, 0x2c45281a0280205742, 0x460141d0380340206744, 0x278430700a01301e0300488759, 0x5e8bb1722ac2e83a0700a8875c, 0x1d00a0783810, 0x12a23c6f0d81a0278683e, 0x2a8520a21342600f01a030020983f, 0x2784e0961180705840, 0x991a8338660c81802207841, 0x16c2d0580a41440086842, 0xba1602a8520a20540887843, 0xb6154290510a00480887844, 0x9d132224680c01602807845, 0x2fc5488a1082085846, 0x2fc5388a1082085847, 0x2644089e1380705848, 0x3d05a0841801e0300407849, 0xbf13e21c6c0c818c2e0784a, 0x9f1b4350640c2134250784b, 0x27c458c818c300584c, 0xf4148b0154288584d, 0xb41181e030048584e, 0x25447838060098584f, 0x13e234520a21402106850, 0xc80503c0704851, 0x2307c0c80f01c0300487852, 0x9e1340780d0180280387853, 0x9e1240780e0180280487854, 0x2a45189c03c0705855, 0x6483d0520945e0a41382108856, 0x891342381f03a05c0a87857, 0x17e2ec568921082006858, 0x5a08c4f09803c0606859, 0xbf1762b451084104200785a, 0x3b04e08c47084100080785b, 0x1762c45e09c124210685c, 0xa0f81d03803c068685d, 0x36014560a814c020685e, 0x6e09c11805070068685f, 0xfc1488a1082085860, 0x680119c320570ac1502808861, 0x4588903c0704862, 0x7e08c560a814c0a06863, 0x1760fc540a614428045084104200a864, 0x1f8ac150298450841042008865]
private def patchWords0_1 : List Nat := [0x7208c4e08e1080906866, 0x6c068b21482805867, 0x620d81601c0280306868, 0xcc118ca1642a8510921142089869, 0x1f8aa14428045082100088886a, 0x5f8a01142104102804c080886b, 0xbf1420fc45084104200786c, 0x1a0045f0ba170078686d, 0x2f85d0b803c068586e, 0x40c5d0b8154228586f, 0x64078360680885870, 0x7e0941400c0100186871, 0x1b82103e0204872, 0x7c038961082085873, 0x2744a8380600a85874, 0x260441d0380500606875, 0x27c4182c0500985876, 0x17e2dc548320540906877, 0x1960e41680b01201c5c0ac150298a878, 0x17a2a04f098120090110200340600a00c010018e879, 0x808bc078070487a, 0xb61042303c058098687b, 0x4f0bc1680f01a030050787c, 0x2303e014387d, 0x17a2a44489603c070687e, 0xb914a0fc540a00680a0787f, 0x1762cc580961202306880, 0x2fc118b21402284208204c0809881, 0x172294540340580a06882, 0x7a0a44b0901040d86883, 0x6e08c108050340206884, 0x2e4578961040085885, 0x1722dc5402e0500806886, 0x1762dc5402804c0806887, 0x2002f82888, 0x941083c0700c81602a0500980f01c0340600a0120200391889, 0xb71502801702804c080788a, 0x11221402896104090688b, 0x9d1122044d01a030028788c, 0xf01d0380680b81602a0500980f01c0340600a012020039188d, 0x6580b01201c008a814c280888e, 0x6e0d40e81702c054090788f, 0xb61782a01e0280486890, 0x2d84f0bc0780c0140240408891, 0xf21d41e02e0380386892, 0x1d43785008c1001e03a0700b81602603c0700d0180200391893, 0xbb0ba16c2b83c06c0707894, 0x7f0fa1a4300440841007895, 0x6e0bc1282100a0f01c02603c0680a012020038e896, 0xfa1ec3c8500841006897, 0x1e43a85f0c41101e03806c0c01502804c0780e0180240411898, 0x2150720843899, 0xb614c23030058098689a, 0x5e03c06c0c81701c024038889b, 0xfa1e43a054084100689c, 0x990ba1642b83c06c070789d, 0xaa13c1c030030040689e, 0x540a40f01c0360600b01502804c0880f01c0340600a012020039389f, 0x13c1e0360680c01702c0500980f01c0340600a01202003918a0, 0x14c2783606004058a1, 0x16c2083c06c07058a2, 0xde1742d8740a80d818014024040a8a3, 0x6f0e00e01b03003004078a4, 0xea1c41e02e03803868a5, 0xba1541c03003004068a6, 0x1d42c87a0b40f01c0360600700d018020038d8a7, 0x3c8771600e01b03003004088a8, 0xe61682a03c06c0c01702c0540981201e0380680c01402003928a9, 0x1fc3182c05009858aa, 0x5f0b614c1802c05409878ab, 0x5b0aa1381e03805c0a8140260480780e018020038f8ac, 0x16c2a84b0780c81602603804898ad, 0x550bc1480f01c03004878ae, 0x2a8520780e01902a03804888af, 0x2e85b0a613c1e03a0640b80e01a024038c8b0, 0x5f0b214c2182c05009878b1, 0x7f0be19031050094108200300580a8b8b2, 0x4087f0f21840f01c0340600a012020038c8b3, 0x730b60cc2703c0700b80f01c0340600a012020038f8b4, 0x5b0780e0190300580a81301e0380600a012020038f8b5, 0x7b0ea1cc1802c05409878b6, 0x3a8720780e01901c03004888b7, 0x7d0ea17c1e03806c0c01602a0500981101e0380680c01202003938b8, 0x750de0e01b03003004078b9, 0x842d03c0700c81802c0540980f01c0340600a01202003918ba, 0x1ec398740600b01502603c05098bb, 0x730be16c2b84f0a81081e03805c0b01402603c0700d01802803938bc, 0x2442a03c06c0d01901c02804898bd, 0xe60843a05a09c0c01602a04c0780d014020038e8be, 0x930a60843d05c0b41381e0380600700d018020038f8bf, 0x21107a08438c0, 0x1f43c8540841001e02e03803898c1, 0x5b0a80d81a03202804878c2, 0x1f43a8920780d01901c02804898c3, 0x1f42a03c06c0d01901c02804898c4, 0x1682a03c0700d81a0320380680c014024038d8c5, 0x1742a8920780d01901c02804898c6, 0xe61543e03c06c0d01901c028048a8c7, 0x1742d88e0780e81701c03403898c8, 0xb61d02a03c0740e01902e0380680c014024038e8c9, 0xee1cc1d02e03403868ca, 0x730b41501e03a0700b81602a04c0900f01c0340600a01202003938cb, 0xbe12c2602c05009868cc, 0x5f0b81680780d01802804888cd, 0x3a86e0780b81602a0480780e018020038c8ce, 0x1742c8920780e01901c03004898cf, 0xb21541e02e03803868d0, 0xfa1e42f84d0e815068d1, 0xae14c2602e0580a068d2, 0x1f43c8920780e01901c03004898d3, 0x5f09c1301702c0540a078d4, 0x164278ba0740e01701a03003898d5, 0x17c2282c05009858d6, 0xfe1b43104408410068d7, 0x5f0aa11c2202e05409078d8, 0x7f0e41802904608810078d9, 0xbe1343a0620c015068da, 0x1e43083c06c07058db, 0x3f86c0981282302c05409888dc, 0x17c3a0620c01502002c05009898dd]
private def patchWords0_2 : List Nat := [0xba16c2c83c0700d81801c030040a8de, 0x2c8571600e01b03003004088df, 0x3985f0a80f01c0360600b01502804c0880f01c0340600a01202003948e0, 0x750fc1c80f01c03004878e1, 0x1fc3e8600881082002c05009898e2, 0x3985f0421702703c0700d81802804c0880f01c0340600a01202003948e3, 0xfe16c2b8720c01482203c06c070a8e4, 0xfe1f42f8720c01482002c050098a8e5, 0x5e87d0f21c41c03003004088e6]
private def patchWords0 : List Nat := patchWords0_0 ++ patchWords0_1 ++ patchWords0_2
private def patch0 : Patch := patchWords0.map (unpackEntry 12 11)
private def chunkGoal0 : Prop :=
  ∀ (v : Nat → Bool), tree0.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch0, CheckpointKernel.validCl v e.2

private def chunkCheck0 (trace : List Nat) : Bool :=
  checkChunk 12 4095 87 768 tree0
    (CheckpointKernel.BitStream.mk 0 0 trace) patch0

theorem chunkSound0 {trace} (h : chunkCheck0 trace = true) : chunkGoal0 :=
  fun _ => checkChunk_all h

private def tree1 : Clauses := applyPatch tree0 patch0
private def patchWords1_0 : List Nat := [0x4201c0280e0180206026, 0x560a4204a, 0x1fc2f8290480800f01c0340600a00e018020d04b, 0x17c26824044080504c, 0x12c2485e03c0705082, 0x500940e01802c0540887083, 0x9f0be1341602a04808871e7, 0x7f0be0140901001c01871ea, 0x17c3f02c0500800f01c0340600a00e018020d1f3, 0x38050060044209, 0x2780f01c0340600a0120200389248, 0x27c2f84d0580305269, 0x5f0a214826046050098120220400700c012018018f272, 0x4220840282603c0680a012020038a29a, 0xa41181e03804852a0, 0xfe01c0280e0180206311, 0x7a0d00680c01401c0207312, 0x13e17c2384104c0806388, 0x5f0901181602804c08073a8, 0x5f0a01181802c04c08073ac, 0x2f82100a1f81e02c03c0680a00e018020c3af, 0x17c1487e0580800f01c0340600a00e018020d3ca, 0x1f82f0500480800f01c0340600a00e018020d3d9, 0x17c2482a04808853dd, 0x5f0d81a03306009011873e0, 0xbe0a43f03c0480800f01c0340600a00e018020e3ea, 0x420141f03c03c0486409, 0x3f85e0580800f01c0340600a00e018020c458, 0x7f09a1782703a0700c01702c0540a0120220380600901001c019345f, 0x2d82d05208c2f0400400780e018028038c468, 0x7f0f616c1487c0bc0e81c0300580901101e0380600a00e0180213469, 0xf616c148210fc1781e02c03c0700d018028030e46a, 0x1fc3582804c080546b, 0x27c3f86704c018546c, 0xbe01c0280e018020646d, 0xb611c2183d0d0178280400600a81202003c0700c01401c021246e, 0xa0500901001c0186473, 0x27c3f85f04c0185475, 0x9c1281e034050547c, 0x3f8050bc0a01202003c0680a00e018020c54f, 0xbe1f81e0280480800f01c0340600a00e018020e57c, 0xbe1f8150280480800f01c0340600a00e018020e57f, 0x4e08c1e01e038038658a, 0x9e1782801e030040660e, 0x4e08c108050340386614, 0x1fc2f83d076094180260400780c014024040d61b, 0x2f83d0580800f01c0340600a01201c020c61e, 0x13e1fc2f82d00a0981202003c048a61f, 0x2904a0800f01c0340600a012020038b621, 0x27c3f85f0580305626, 0xf616c1487e0e41202303a0700c0160240440780e01401c031266e, 0x1682100e0144678, 0x9f0fe17c1680700a0487679, 0x7e0f40780d018028038767a, 0xe21bc3f01e0280486680, 0x10c835066870474d, 0x5e85d0aa1041a028044080874f, 0x1682500e0144752, 0xba1043d0780d41286754, 0x13e1fc2f82704201415024034038a755, 0x27c3f85f0500205758, 0x5f0a20c42704c0740a01101c01c030b759, 0x17e2f45482a048088675a, 0x5a0900680c01401c020775b, 0x1a83203a0640b81602a048088975d, 0x2d0420141801e0240407849, 0xf61f83e0680901182001e038038a87b, 0xfa1e42e8590e81506889, 0x3f87d0c21743a0620a81081b03005c0b015014024041088d, 0x3b06e0c41601c0180187891, 0x1fc3184c0901185892, 0x750d41881802a0480887893, 0x3e85f0ba0d01802c0540880f018028040c894, 0x1fc2f8210600b01101e03806009010018018d896, 0x17c268640c41805898, 0x1ec2d84b0521f83905e0740e01802c0440780e01401c031189a, 0xbc140180220400700c01001c030a89b, 0x7f0d617c3706409c100789f, 0xbe124350640c411068a0, 0xbe0840282c03c0680a01201c020a8a2, 0x1fc3282c05009858a3, 0xfe19c2d04a08409011020038030a8a4, 0x1fc3c8770da1ac580360600b01501e030040d8a7, 0xf21443e03c0700d81801c030040a8a8, 0x7f0dc1a81702c05409078a9, 0xfc1d00f01a02804868ac, 0xf21d43f01e03803868ad, 0x17c2382a04808858af, 0xaf1542901902a04808878b0, 0xfe17c1602804c08068b1, 0x3f85f0520901001e03804888b3, 0xba1041d03803406068b4, 0x6a0c40e81802a04808878b5, 0x148250780780e01802003888b7, 0x1fc3684408410058b8, 0x5a0941801e03004068b9, 0xfa1d43c0300580a81101e030040a8ba, 0x3d8730600b01502603c05088bb, 0x7f0fa1a43102a04808878bc, 0xfe17c3a06e09c110210400680b015028048088e8be, 0x1642a89a0740e01a01a03005098bf, 0x1c0281201c02058c3, 0xbc1500f01a02804868c5, 0x1780f01c0340600a01202003898c6, 0x1fc3584808c10058c8, 0x1f80f01c0340600a01202003898c9, 0x5e85d0b61642583a0700a888cb, 0x7f0c81881502404408078cd, 0x1742d8590960f01d03805407098ce, 0x4c85d0b213c1e02e03803888cf, 0x5a0940283c03c04868d3, 0x7f09e1343305e0700c01601c0300480800e018018f8d9, 0x1fc3c84c0901181502404408098da, 0x3f86a0981202302a04808888dd, 0x3e83c0700d81802a0440700d018028040c8de, 0x1fc3284c09011858e0, 0x2e85e03c0680c01402404088e3, 0xfc1d01802c0540980f01a028048a8e4, 0xfe17c1502404408068e5, 0x3d04a0840281e03402078e6]
private def patchWords1_1 : List Nat := [0xbe11c3206204808868e7, 0x27c3f8550a61781e02803c0700d018028020d8e8, 0x5e0b40780d01802803878e9, 0x9f0fe17c1602a04808878ea, 0x13e1f43d85f0780a00e01a028020a8eb, 0x2782f01e0380680c01402403898ec, 0x750fc1e01802c0540980f01a030048b8ed, 0xfa1d43103005408868ee, 0x5f0ba1541802c05408878ef, 0x3e8750600b01502804c0880f01a030048c8f0, 0x3f84c0901182002a04808888f1, 0x9f0fa1ec1e02a0480880e01a028020b8f2, 0x520941e01e03804868f3, 0x2f83c0580800f01c0340600a01201c020c8f4, 0xfe17c1e02c0480800f01c024038a8f5, 0x2783f01e0380680c01402403898f6, 0xec1082c03803058f7, 0x7f0e61a43503005408878f8, 0x7f0e41901902a04808078f9, 0x2f85b0f81c81802c05409811020038048c8fa, 0x17c350640c41801602804c08098fb, 0x7f0fa1ec1802604408078fc, 0xb71521fc3483604808878fd, 0x27c3f85f0480800f01c02402098fe, 0x4f87f0b61781e01e0380680c014024020c8ff, 0x27c2f8680500205900, 0x13e1fc2d8550a60f42502c0400680c01401c020e901, 0x27c3f8480500205902, 0x330620b41401a01c0207903, 0xe8160280340600a00e0180209904, 0x3f85f0420141e02c03c0680a00e018020c905, 0x7f0ce0e81802a0480887906, 0x3f05e0580800f01c0340600a00e018020c907, 0x3d8730600b01501c0280308908, 0x720d40e81c0320600b81602a048088b909, 0x2d841038030490a, 0xfe1e81d02a0440680c01401c020a90b, 0x3f85f0580800f01c0340600a00e018020c90c, 0x7b05a08c3f0720400780e018028038b90d, 0xbe120140260480881001c0340600a00e018020e90e, 0x1fc3a85f0d4168290320600981202204007009010018019190f, 0x3f85f00a0a01202003c0680a00e018020c910, 0x2b04e0503911, 0xe60b43f03004c0800f01c0340600a00e018020e912, 0x278500980b0130100180188913, 0x5f0b6134200320480807914, 0x94108300580780c0100180189915, 0x1322544f01e0380386916, 0x3a87e0380600901001c0188917, 0x3a0500680c01401c0207918, 0x7d0f618c350380600a87919, 0x4f03e0700d00e018028038891a, 0x1fc2f8470c81882203405c0b015028028030d91b, 0x1fc3d85b0520840283c0580880f01a01c030d91c, 0xf61dc3903204c080691d, 0xea1bc0c012020018691e, 0x3f86a0740c01602a0480880a00e018020c91f, 0xfe1e8320620881082003a054088a920, 0x5b0a21342301c0240187922, 0x17c2884d08c0e81a02e0540a01101c024018d923, 0xb614c2485e0600b01501e038050a924, 0x5b0e4198320600a41007925, 0xfe1a4150240440806926, 0xb6134200320480806927, 0x5f85f08e0a0130240440808928, 0x1fc3d8610380305929, 0x24c1289e0600b00800e018018992a, 0x3105a0943f07403c050792b, 0x2883704e0942f034028038892c, 0x2d84d0bc0780e018028048892d, 0xa21782d0540740d01401e028048a92e, 0x1fc2f8400740c01702c05409011018024018d92f, 0x1542885e0380385930, 0x3d04e08c1801e0300407931, 0x1342f05005c0901001e0300409932, 0x2b8471780f01b0260380188933, 0x6a0c41601c01c0306934, 0xfe17c230280480881001c03005009010018018e935, 0x7f0be0ec1882d0440800f01c024018b936, 0xbe1e83706a0a01300a010018018a937, 0x7f0ea1c43706609c1102001c018018b938, 0x1fc2685e0a00e81c0320600b81602a0480880e018020039193a, 0x9a11c2f0500600a81101e030040a93b, 0x750cc168270480640c013012020018b93c, 0xba11c2f0500600a81101e030040a93d, 0xbe16c2882804c09011020038030a93e, 0x2884f0980600a012018018893f, 0x5f0b41501d0340500887940, 0x5e0a01301d02e0540780c010018018b941, 0x1342f0500600881001e0300409942, 0x4685509a2782804603c0700c012020018c943, 0x7f0ba1642b85a0981201d02a048088b944, 0x620a41301c0240186945, 0x2f0500740b8150240400780c010018018c946, 0x178280340440800e0180200389947, 0x6f0f01980c0120200187948, 0x1fc3382a0480885949, 0xfe17c2884f0561d02603204c0880e012018018e94a, 0x17c2d04e0840e81702a050088994b, 0x2f8270421402704c0580700800e018018c94c, 0x4e0f01601c01c030694d, 0x3d05609c1189e030038794e, 0xba144260340580a06950]
private def patchWords1 : List Nat := patchWords1_0 ++ patchWords1_1
private def patch1 : Patch := patchWords1.map (unpackEntry 12 11)
private def chunkGoal1 : Prop :=
  ∀ (v : Nat → Bool), tree1.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch1, CheckpointKernel.validCl v e.2

private def chunkCheck1 (trace : List Nat) : Bool :=
  checkChunk 12 4095 87 768 tree1
    (CheckpointKernel.BitStream.mk 0 0 trace) patch1

theorem chunkSound1 {trace} (h : chunkCheck1 trace = true) : chunkGoal1 :=
  fun _ => checkChunk_all h

private def tree2 : Clauses := applyPatch tree1 patch1
private def patchWords2_0 : List Nat := [0x280301c0184024, 0x560842025, 0x5b0a20f01b026038018704b, 0x506006009010010018705c, 0xc4138050740b80c0120200189060, 0x2300a060090100100187061, 0x24028030020405063, 0x2f00a060090100100187066, 0x9a10c2f01e030048606c, 0x5e09c0f01b03205c0a81202203806009010018018f072, 0x1885e05c0981101c0300480800c010018c074, 0x1880505c0680c0120200188077, 0x1ac3087e03c0705094, 0x5f00a060090100100187095, 0x8c0d830038060090100180189097, 0x6d0e81a01d0340500807098, 0x7f0dc1b01702c0540a070a4, 0x1d43887e03803850c3, 0x50600680c012020018716a, 0x2f03e0780e80e01802404081e7, 0x1880504c0680c01202001881f3, 0x50340500900e010018721b, 0x13c0e8170280380680c012020018a28b, 0xc41382300a0b80c01202001892e7, 0x1262784c01a03004062e9, 0xb41280503c06852eb, 0xb81300e00e01801862ee, 0x210640980e01802401872ef, 0xb41080503c06852f2, 0x1262784a01e0340506310, 0x118300380600800e0180188317, 0x1ec168230fc0800e018028038931b, 0x5f0a21702302c0500981001c024018b3a8, 0x5f09c1001702804808073af, 0x25c4987c0cc0f01b01c02401893be, 0x5f0ba1441a02c05008073c1, 0x14c2883a05c0a053ca, 0x5509c1101e02e05409073e0, 0xfe1ec3884a0880a81201c024018a3ea, 0xf61c43301c02401863ee, 0x11215c2480504807863f0, 0x13c238360680505455, 0x620bc11818024018645f, 0x1f43a87e0300405460, 0x1fc2f83a0600a8120220100189464, 0x27c1c8231382381e02e0580909468, 0x17c2582804c0805469, 0x5d0b215c370680c0120746a, 0x188230580700700c0100188478, 0x3f8570dc1702704c0901102002a048088c479, 0x7e0e40780e018028048754f, 0x1bf81501e005c5012020030855a, 0x760c41301c024018655c, 0x398690fc040457d, 0x5e0ac0e81a0280380407610, 0x760c0160100180186617, 0xae12c2402804c080661b, 0x15427818020018561c, 0xf61cc3f01c0240406670, 0x4e0940f01a0300486681, 0xc4168212801f80e0180280389684, 0x310580980e00c0100187754, 0x3f82a0480881000c0100188759, 0x37f02ae00379d, 0x9a11c0f81d02e0540a077ae, 0x1fc3703a05c0b01502804808097b8, 0x9e14026010018018687b, 0x2585e0680a01302003c07088a6, 0x5a0841801e0300406913, 0x9513c0700c01001c018792a, 0x6a0bc180180200186939, 0x288490bc0c81502403c070893a, 0x1fc368240440805952, 0xac1383003c0405954, 0xee1bc0c0120200186956, 0xa21782e01c0240386957, 0xf61c43f01e038048695b, 0x5e0b80f01301c01c0187962]
private def patchWords2 : List Nat := patchWords2_0
private def patch2 : Patch := patchWords2.map (unpackEntry 12 11)
private def chunkGoal2 : Prop :=
  ∀ (v : Nat → Bool), tree2.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch2, CheckpointKernel.validCl v e.2

private def chunkCheck2 (trace : List Nat) : Bool :=
  checkChunk 12 4095 87 768 tree2
    (CheckpointKernel.BitStream.mk 0 0 trace) patch2

theorem chunkSound2 {trace} (h : chunkCheck2 trace = true) : chunkGoal2 :=
  fun _ => checkChunk_all h

private def tree3 : Clauses := applyPatch tree2 patch2
private def patchWords3_0 : List Nat := [0x2600c2000, 0x7c1001, 0x5f0b81600f01b0240440108004, 0x16e2d4528b81540e06007, 0x2600c2008, 0x700a00c300a, 0x5006038300b, 0x20501a820300d, 0x264418ae1582a00e0180280489012, 0x3a0545c0aa0700a8601c, 0xe8be1702c04023, 0x1542881c01c0105024, 0x220141d0340500506026, 0xa0c00f01c0340600a012010018a04b, 0x2803002040405c, 0x1782303c0700c0120100188060, 0x2500a0f81d01e0340507061, 0xa0c00f01c0340600a012010018a062, 0x24c448050480785065, 0x570aa1502381702a0500708066, 0x2d107a0e4306c, 0x941f03204c0780c014024018906f, 0x4e89b03a2584070, 0x390420f83071, 0x27c4e89b1120940d89603c0109072, 0x5c0a40780e01200c0107073, 0x15dc438b41142101a00e0140109074, 0x12c2385c03c0705079, 0xbc138760c4008507d, 0x4e89b1120940d8b014c2804b08403c010c080, 0x580119c3104708a1082008081, 0x128b41602a0500901000808082, 0x3586103c070408b, 0x64008d01702c050098120200908e, 0x57702a01c3092, 0x6e0cc1701a01c0206094, 0xdc178b81642985095, 0x20102a034048054200087096, 0x5b8130222f85c0b01540e08098, 0x17228c018a60380306099, 0x2b4528a313a26c509c, 0x3d0460c00f018020018709d, 0x1e8291202284101e038048809e, 0x1c82f07c05040a1, 0x5730335d030a2, 0xa306e044018ba1502984808a1040f81d03803c070f0a3, 0xb114a28c4e89b0062e056084104078b0a6, 0x13a22c5a0a814020060a7, 0x4c8950b41200d01802802080aa, 0x57302a2b0540a601802070ac, 0x3fa80020ad, 0x5b88902a2e0580ac1542a053038050010c0af, 0x5b8151702c0560aa15029842038050010c0b3, 0x2dc5281317c2e0580aa14c0e090b4, 0x57702a04400d8203c04870b5, 0xdc1781802401850b6, 0x108ba1702a84f09607c07880ba, 0xa313a26c108031742d0560a814c25844084104078f0bd, 0xfc128ac15029850be, 0x3f1582a0530841042001001e038048b0bf, 0xb106e08c018ba1702d0560aa1502981401c024010f0c0, 0x371742e0540a60700a070c1, 0xfc1d80e01402003860c2, 0xa4480841042001001e03804890c5, 0x260445d0ae1500386110, 0x760c44e0840380106158, 0x211742e0540a607c0a0715f, 0x9712622c4302804c0807173, 0x7a0e41d01a028008618b, 0x1742d05409010820840028044080a190, 0x4c88f02800841b9, 0x445d0b41502584208203c00891df, 0x440680313c2484208003c04891ea, 0x27c3f8420440085209, 0x1322544703c05c0906246, 0xb515e27c468890fe0d01702c0540a0b249, 0xb712623c5f0b81602887262, 0x16a294148ba1702b8550a8070070a26b, 0x9c118050200385272, 0x13625c590a6140200627c, 0x9b132214580ac14c2187286, 0x1e831046054068050340088289, 0x851302201d038050098728f, 0x1742c8a60780e01301c0300189297, 0xba16c0289e11c038629a, 0x2644a81c01c01052aa, 0x13e234580a214024062bf, 0x1d03c01832c5, 0x3d0460540281e00c00872e2, 0x154290510a004808862e3, 0x5f8a713e21c42e4, 0x13e20c4803005809862e8, 0x27c438aa14828852ec, 0x9f1502985208603c0680a00800c010b2ed, 0x12a0144d08801c0206309, 0x103136410330a, 0x17e29c4f89d1700680c014010018a30b, 0x2dc4b8311702a85308e1000e81c02a050070d30c, 0x13a2644789e03c0506313, 0x15e2f85d01e0340506314, 0x12e2044401a0300206317, 0x91702c8580a6030018733c, 0x7a08c108050340206343, 0x9f0420144808a1040c01601401c020b37a, 0x2f45489d1122a8537f, 0x5f8a710e2e8550a21142088388, 0x2dc548be1702c0550a6070048938d, 0x13a22c4389e03c0506390, 0x2e4578ac0280305392, 0x4d88717c2780e0180280388395, 0x10e2704201c01c01063a4, 0x251302404608a0600a873a5, 0x5c89b10e2904f01401c01083a6, 0x1722f05201c01c01063a8, 0xc4148981242181201c01c01093ac, 0x745c0a80700a053bb, 0x13225c4189e03803863bc, 0xd41281802001853bf, 0xd41781802001853c1, 0x16a2944e8961100780d018028020a3c6]
private def patchWords3_1 : List Nat := [0x2f45d8a90780e81401c03402093cf, 0xfc1280c01001853d4, 0x7e0b4520a214009063d5, 0x2b4508be03c06853d7, 0x2d45881c01c01053d8, 0x808ba0740e00d01802800883d9, 0x29c5281e03405053dd, 0x54078b816029853e2, 0x528901182180f01a02802083ea, 0x1e83a02c0500980f01a02800893ee, 0x620941f01e03405063ef, 0x26c488bc16429053f0, 0x5a0941f01e03406063f1, 0x2507c0e80f01a0300507409, 0x11a2040d0180280386454, 0x1122144081e0300406455, 0x9b12e2f85c01c0300387456, 0x620940d01401c0206457, 0x4a0e80d01401c0206458, 0xbd17c2604a01e0300507459, 0x391602b0530a0060098745c, 0x13a2444401a028020645d, 0x13a2f8580a61200700d018028038a45e, 0x8713c2500d0180280387460, 0x2c008d21642a8500921142009461, 0x2e0590a612c2384202401c0109463, 0xbf14e23c4389603c0507464, 0x2e45a81c01c0105465, 0x1289e1282201a01e0280208466, 0x11621c4089e03c050646a, 0xac44086100050546c, 0x2e44d8831782c85209c108070946d, 0x12022841080060088646e, 0x4e89b12a2241881a028020846f, 0x7208c1201c01c0106470, 0x12e2044c03a0700a86471, 0x2a8520a213c2384402e01c0209472, 0x2f85a09403c0505473, 0x520944c0901182286475, 0x2f45881a0280205476, 0x12a21c4000e0080006477, 0x124c4f08e05c0385478, 0x13c2604a0880500700a00e010010a479, 0x17e28c5408c110218647a, 0x59e0e01801e030040647d, 0x6a0c41201c01c010647e, 0x1122144c01e030040647f, 0xc41389a1282201401c01c01094bc, 0x350560c80e01402401874bf, 0x26c4383604801054c3, 0xe41a81c01c01054d5, 0x3f1702c0550a60700c074f4, 0x2744d8951782a0480821000880f01a028020d52d, 0xc8e0741f03403c0506533, 0x5f89b178250480820600880d014010008c546, 0x1322141a02c028030654c, 0x4988910a040454d, 0x1722941a02c028030654e, 0x132258410140080086550, 0x12a2444201c01c0106553, 0x2fc5288c1102185557, 0x1682103c0684558, 0x991222144a0140180207561, 0x234428880340205569, 0x11e20c430180240186576, 0x13e264428ac150298657c, 0x9a11c0e81702a050070757d, 0x2444281a028020557e, 0x220410800480881001a028020957f, 0x9d1602a0530a010c2007580, 0xec188270380105583, 0x1322704201c01c0106586, 0x2022a44489e12c0706587, 0xbe1780703589, 0x10a2684401a028020658d, 0x10e2144d01e0340506593, 0x151702c8550a60300487595, 0x991062b8560a812c07075a3, 0x14c2905002e04808810018024018a5b5, 0x5609c4a0881000a065bf, 0x4e0944d0941100a065cb, 0x264570ac1502580e01400800895ef, 0xba15c2a85409a11c07075f6, 0x3202c008d01702c0550a0120200a5f9, 0x1362644b83204c080660b, 0x9913c2580e014008008760c, 0x2b1a42f8590aa124228760d, 0xb81642a853038064050760e, 0xb81602a853038060040760f, 0xcc1889a11c2205611, 0x3f1702c8550a60700c87612, 0xfc1189c11c210120180100189613]
private def patchWords3 : List Nat := patchWords3_0 ++ patchWords3_1
private def patch3 : Patch := patchWords3.map (unpackEntry 12 11)
private def chunkGoal3 : Prop :=
  ∀ (v : Nat → Bool), tree3.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch3, CheckpointKernel.validCl v e.2

private def chunkCheck3 (trace : List Nat) : Bool :=
  checkChunk 12 4095 87 768 tree3
    (CheckpointKernel.BitStream.mk 0 0 trace) patch3

theorem chunkSound3 {trace} (h : chunkCheck3 trace = true) : chunkGoal3 :=
  fun _ => checkChunk_all h

private def tree4 : Clauses := applyPatch tree3 patch3
private def patchWords4_0 : List Nat := [0x21c4289a0340505001, 0x3a0042005, 0x2dc528b81540e05007, 0x5f0bc1302484008, 0x3a0242009, 0x2944982904a2a845084038048901c, 0x29c438ba138070504b, 0x12e24c4602e0580a0605d, 0x2f0460700c0120100187060, 0x4a0141f03a0340506061, 0x141801c0340600a0120100189062, 0x1181e03804c0800e01800c0009064, 0x4988900a0904065, 0x17c2182c0500985067, 0x26c4f096038040506d, 0xa613c2b036060088606e, 0x1283e0640980c014024018806f, 0x2fc5b89d1162e85c0b41582a8540a60700c8d070, 0x4f89d1362241281b12c0108072, 0xb81480e01200c0106073, 0x258470b80704079, 0x1481c0340640900c014024010907b, 0x258470ac050407e, 0x9d1362241281b16029850096108010b080, 0x4e8810ba1181802804c0808086, 0xec13822008008508a, 0x6b0c2070308b, 0xa21582601c0280306090, 0x2dc528b81540e05098, 0x7a08c18018020018609d, 0x3d05224045082038048709e, 0x1460dc088031742a0530901142081f03a070070e0a3, 0x1622945189d13600c5c0ac108208a0a6, 0x1762cc5489912a14c0d018028020a0aa, 0x27c4e82b10007050af, 0x20226c5d09e03804860b4, 0xaee0640a80b012006c4378038048a0b5, 0x211742e05509e12c0f870ba, 0x1462744d8210062e85a0ac1502984b088108208e0bd, 0x7e2b0540a610820840020038048a0bf, 0xfc0c8130200380680c014020038a0c2, 0x1dc3783806409850c4, 0x148901082084002003804880c5, 0xb516226c4b8710580a01301a028008b0c9, 0x3c018b816429850f3, 0x4c088ba15c2a05110, 0xf4148ac1542904508407c0e01802c030048d144, 0x36c628901182185155, 0x9d1220941181902a00c5d0b61682601a026040048f16c, 0x23444885034060516d, 0x9c128230340385179, 0x6281101a01c028b0158298817d, 0x13a2f85c0960300506192, 0x17e2ec5383604400861bb, 0x6983b0660a45d0a813422081c4, 0x991162d0540a614007071df, 0xb515e27c4688907c0d01702c0540a0b1e4, 0x880d0062784908410004881ea, 0x99112214580ac15422871eb, 0x17e2f45b8a108207061fd, 0x548910622904b024020008820e, 0x548911482804b0240200088212, 0x5d8b716227c4185b0200088224, 0x4f01c0340600a0120200388248, 0x2704b01c0180105249, 0x27c4988d0580700c0140240309269, 0x4480512c0904298, 0x1762dc3f074034050629e, 0x1482303804842a0, 0x3a01822c5, 0xf81d02e03403852cd, 0xf81e02e03803852ce, 0x1f03606004042cf, 0xf81c03003004052d0, 0xf81a03202804852d1, 0xf81c03203004852d2, 0xf81e03203804852d3, 0x1f03606805042d4, 0xf81d03403405052d5, 0xf81d03803406052d7, 0x7a08c0a80500c00862e2, 0x1682500a06842eb, 0x13e2a0530a410c0680a00800c010a2ed, 0x32c5f8a704a2e85b0b41502704d08c1100b81601c03001912f2, 0x1782e04e03803852f3, 0x2f0560a004042f4, 0x1782c05003004052f5, 0x1782a05202804852f6, 0x1782c05203004852f7, 0x1782e05203804852f8, 0x2f0560a805042f9, 0x1782d05403405052fa, 0x2f05c0ac07042fb, 0x1782d05803406052fc, 0x99106204560a814c070730c, 0x24c4f0940340505310, 0x2744c88f13c0505313, 0x2bc5f0ba0340505314, 0x1f83e06e038038531c, 0x3f0760e0040431d, 0x1f83c070030040531e, 0x1f83a072028048531f, 0x1f83c0720300485320, 0x1f83e0720380485321, 0x3f0760e80504322, 0x1f83d0740340505323, 0x3f07c0ec0704324, 0x1f83d0780340605325, 0x2784d08e0340385351, 0x2784e08e0380385352, 0x2784c0900300405354, 0x2784a0920280485355, 0x2784c0920300485356, 0x2784e0920380485357, 0x4f0961280504358, 0x2784d0940340505359, 0x4f09c12c070435a, 0x2784d098034060535b, 0xd41881c01c0105380, 0x2f85d0ae0340385387]
private def patchWords4_1 : List Nat := [0x5f0b61600404389, 0x2f85c0b0030040538a, 0x2f85a0b2028048538b, 0x2f85c0b2030048538c, 0x9917c2e85c0ae038048738d, 0x5f0b6168050438e, 0x2f45f0ba034050538f, 0x2744588713c0505390, 0x2f85d0b80340605391, 0x488330462e0590b01542905108c110218180240200090396, 0x4989111a204230320600b013020024030c399, 0x9710e2042b8230320540089e1100d018026040048f39c, 0x2e4568460700b01301801801893ab, 0x15d81501e03043b0, 0x1120444f09c11c07063b1, 0x700c40c01502204007073c5, 0x2d45289d12c2200d01802802093c6, 0x900a1e03803806007073d1, 0x568a117c06843d7, 0x538a503405043dd, 0xa51202304301a02802073ea, 0x1362f05d09603804063ee, 0xc41283e03405053ef, 0x1682503406043f1, 0x4a0f81d01a0300506409, 0x224428810300405455, 0x17a2f84c0940300506459, 0x17e29c4788712c0506464, 0x2513c250440340280207466, 0x22c4388113c050546a, 0x5f0b41280504473, 0x13825034050447c, 0xb3c1c030030040547d, 0x22442898030040547f, 0x5988716c2c01b0320600b013012018018c48d, 0x17e29c1281301a2e85108607c0d81701c030018e490, 0x562d0540a01342584a08a108208a4c4, 0xe2d85a0a4144008650d, 0x6d83d0760dc128bc16c2908512, 0x2dc588be1742e05a0aa0380489529, 0x8b1702a05309c130070752c, 0x4e89b12a2f0540901042001101a028020c52d, 0x191c0e83e0680505533, 0x11220c0e0180280486536, 0xa313a2f84f0960300507538, 0xa8070300204543, 0x2cc568460640b0130120180189549, 0xfc1c80e018028048654f, 0x2544881c01c0105553, 0x2d0420683558, 0x1782703e05c0385559, 0x1782903e0640485560, 0x1782a03e0680505563, 0x2f05607c0d84565, 0x1782c03e0700605567, 0x1782d03e0740685568, 0x23c418180240185576, 0x2844989101e014530861000700d014024020d57f, 0x9c1183c038038558a, 0x1f83703e05c038558c, 0x1f83803e060040558f, 0x291602a8520a20380487593, 0x1f83a03e0680505596, 0x3f07607c0d84598, 0x1f83c03e070060559a, 0x1f83d03e074068559b, 0x1f83e03e078070559c, 0x2784703e05c03855c7, 0x2784803e06004055ca, 0x2784903e06404855ce, 0x2784a03e06805055d1, 0x4f09607c0d845d3, 0x2784c03e07006055d5, 0x2784d03e07406855d6, 0x2784e03e07807055d7, 0x4488312c07045db, 0x2fc5288b0662e85c0b41540e095f4, 0x7208c5e0ac03803065fc, 0x188231742784d03c04c0680c01000c008c60a, 0x2844989100a2c0530861000700d014024020d613, 0x1742e0550a80740e06615, 0x3a7f0261a, 0x2022744a8ba1702a8661c, 0x1f83705e09c038561d, 0x1d833020030461e, 0x17e2e85c0b41582a8540a61300e0a61f, 0x1f83805e0a00405620, 0x4c89507e0ec0d81313c2708621, 0x1f83905e0a40485624, 0x10113a2e85c0b41542a07625, 0x1f83a05e0a80505627, 0x3f0760bc1584629, 0x5f89d1742e05a0aa1502984c03806c0c0c62b, 0x1062045c0ac1502981d0380540a0a62c, 0x13200c4e084038038662d, 0x13e27444881056208664f, 0xec4e08e1102104002e0500909651, 0x2f85709e11c0385659, 0x2f85809e120040565c, 0x2f85909e1240485660, 0x2f85a09e1280505663, 0xbe16c2583665, 0x2f85c09e1300605667, 0x2f85d09e1340685668, 0xa41f0340280485669, 0xbf14a27c4c88b1742d05703204c080b66a, 0xbd02201c028ba150050766c, 0x588a50022d0560a8028020866d, 0xac540a0110200566e, 0x13a24c1e8291140e81c030038048a66f, 0x9d13225c2c83c06c0707670, 0x13a2641d8051702a05309e12424042038064018e671, 0x13225c4a88d0700d816018028030a672, 0x1d83300a2e0540a60440188673, 0x13222c428b41582a06674, 0x3b138248420800640907675, 0x458871380704676, 0x1320ec158271682b0540a6138070a677, 0x274488ba1682a05679, 0xfc1e80d018028038667a]
private def patchWords4_2 : List Nat := [0x1320a45d0b415c2b0550a811421041032048070e67d, 0x9b13223445032054090767e, 0xec1388e11421041080054080967f, 0x264448ac1502984e0960480709680, 0x9c1281a0300485681, 0x13a2445d0b41502506683, 0x9b13225c1d89c06409876dc, 0x5d0ae1500f81c03206006086e2, 0x1960fc1b82b02a02c5d0b61682b04f09a128248e6e3, 0x178230360640a811006328600b41602b0550a21402684c09211c22946e4, 0x1e00c5c0a607009866f4, 0x7e0bc0f836f6, 0x17c0f82706, 0x3400a08028048570f, 0x1320e4108ac1542a05308a1000a8a717, 0x27c0f82718, 0x2b1702d0540a61400e0771b, 0x2f80f8271f, 0x8b1682a0530a01000707720, 0x1b00a0083721, 0x1322541c8291682c85008a1080f81702a040070e727, 0x5389f1122284729, 0x17e29c5708e114210672b, 0x2c008ce15c2a85008e114200972c, 0xae1542804708a1000b87734, 0x6782f1942a85108a104008873e, 0x2fc56884104200574f, 0xc44d09411c2284403a0540a09754, 0xec1881c0240105755, 0x7e0c44d0941102080e01201c010a759, 0xfc1c821038030575d, 0xfc1c8190036401b0300580a812022038030d75e, 0x570040275f, 0x1c83706609c4d08e0540708760, 0x3a0082761, 0xfc1c8330320041b0300580a812022038030d763, 0x2c1584040376d, 0x254428be1702c0576e, 0x40c5f0ba1702685779, 0x2744a8be1702c05781, 0x15e29c500941042006783, 0x3203c5b0a41440706787, 0x6ec0402793, 0x1e2f85c0b21600606794, 0x379036de83798, 0x6f20642799, 0x3f164298520a0064080779e, 0x38370804037a1, 0x4d88113c07047a4, 0x3111c2204208005c08077ac, 0x4145f0b816024057b1, 0x16c2d05109a1302404708c1140b01501c024010e7b3, 0xe4108b61682b01601c01c01097b5, 0x9a1302484808a0700a877b9, 0x17a2a4560300580a867ba, 0xbc1642904f09803404077bb, 0x1422d05101a02800867bc, 0xbf16a2844808e11822877bd, 0x17a2dc5981a02802067be, 0x5a220410800480680c014024020a7bf, 0x17a2e45003404408067c0, 0xa914607037c1, 0x2a45e01c02401057c2, 0x5e8b512a2145301c01c01087c3, 0x2a44481c02401057c4, 0x951702c0550a613024077c5, 0x132254158ae1542904401c028010a7c6, 0x5e8b514e1541e02603801887c7, 0x23c4384005c0981000e00c00097c8, 0x29c1a8151782b81e02e03801897c9, 0x1982d1742884d08203004887ca, 0x4e08c4f09a07806867cb, 0x8e803827cc, 0x29c438850462684101a00c00897ce, 0xa30462e05301802401877d0, 0x3b04e08c4f09a03404077d4, 0x5e8a30462984f09a03401887d7, 0x17a2ec5381000800867d8, 0x48390803837da, 0x4b8870b80f01b02603801887db, 0x9710e2e8570aa13807077e0, 0x29c518ba13807057e3, 0xdc198ba15c2a057e4, 0x5f0ba1702b85409c03804887e6, 0x25c498be1742b857e7, 0x12e2f85d0b815c26867e8, 0xae403827e9, 0x558a717c05047ea, 0x2f45f0b602804057ed, 0x14e21c5d0ae13807067f0, 0x57502a04c0889e13826049086108068b7f2, 0x57b0235f037f6, 0x57dafc03837f7, 0xe41782c02803057f8, 0x1bf8b91260fc0a80f0062a045088108030c7f9, 0x2bc438be1742d85a0a213807097fb, 0x1f8211742e05502a03803087fe, 0x1f8271742b85502a0080088804, 0x251342384608805c0a07806, 0x178b61682881a018024018880d, 0xc60000280e, 0x4a2d85a0a21342384608a1100700c012020018e80f, 0x3a0142810, 0x29154290510240380487819, 0x2fc168ba16c2d0550a41442784e09a11c2304401c028049181b, 0x178b61682880c012020018881d, 0x645c8c0003821, 0x2d1742a8520a20540887822, 0x288e1182204002e0500688824, 0xddc0002829, 0x271742b8550a405c0a8782a, 0x1782302a0145d09e1340680c01000c008c82d, 0x4a0145a0ac1282300d018020018a82e, 0x8241e82302a0a01301800c008982f, 0x4b89312220c298360600888830, 0x5389f1120704831, 0x5f8ae11c2304002e0580808832, 0x2090220243833, 0xc31903184c08c1102187834, 0x12e2044f01c0340606835]
private def patchWords4_3 : List Nat := [0x3d0720dc5d0a212421840026034008b836, 0xc71943085d0aa1482887837, 0x13e26c488b21542904303204c080a838, 0x1e83b0520945e0ba1502904e09a110210c839, 0x2c048da1742a85409a114220983a, 0x33c61898124218583b, 0x19e30c650b81642a8683c, 0x1d8251943085d0aa148288883d, 0x550a41442684c01a030020883f, 0x6d83d0760946709c11c2108840, 0x7a0ec14825012014670ba1502704d08e110210e849, 0x19e0ec128ca1742e0590aa148288a84b, 0x16823030048484e, 0x27c468a41442805850, 0x1900a0703851, 0x460f81901c0300486852, 0x13c2680d0180280386853, 0x13c2480e0180280486854, 0x1522441e83b0522a85208a1080e01501a028020e855, 0x244590aa1182281902e0580a89857, 0xb41189e1300605859, 0x17c2d84e01c024038685a, 0x141f03a070068585d, 0x12e2046c0d2194248685e, 0x8b1120703862, 0x34008be1742e0586d, 0x5f0ba170068486e, 0x2f45488912c0705871, 0x4f05e0380680c0140240388872, 0x4f07e0380680c0140240388873, 0xa41283c0380485879, 0x2644a89e038038587c, 0x1782a01a028048587d, 0xbc1680d018028038687e, 0x9f0fe16c2f03c0380680c014024020b883, 0x7a094108050340206889, 0x2904a0f00e018020038788b, 0x1f83a01a028048588c, 0xb412830030040588d, 0x128210600b00c0100180188890, 0x7a09c118300300406892, 0xb4108300300405893, 0x158270600404894, 0x4b0bc0d0140260400707895, 0x5b09a1780e0180280487896, 0x13225c670c81802206897, 0xb61482884708810c20014020034060b898, 0x17e2845708e118228689a, 0x2f45089a130228589b, 0x1782900e01201c010689c, 0x25c478b8164298589d, 0xcc14890114208589e, 0x274038b81642a84f092114048989f, 0x13e2245e09603801068a0, 0xfc158a814c28058a1, 0x264408bc16c07058a2, 0x1782d85309c0740b815028038018a8a4, 0x8b1502985009c10007078a5, 0x660d81801001800868a6, 0x3f1582a0530a013825845084100070b8a7, 0x13e214540a614020068a8, 0x13e20c540a614020068a9, 0x17606c028ac14c07068ab, 0xbf1522804208210007078ac, 0x7a01c0283e07406868ad, 0x3b04e2384208210008078ae, 0x2ec4783d0762604908610820098b1, 0x760cc5b0b01580c068b2, 0x3b1242184208006408078b3, 0x3a034590a412421068b4, 0x3d04e08c4f0981200c078b6, 0x2022c45089d1742a868b7, 0x2022c41e80d1742e04e0981242101b030030008e8b8, 0xbf1622a45e09c12421078b9, 0xbf1782c84e09210c21078ba, 0xac1502981b03002000878bb, 0xc4f09c13024858bc, 0x7a0740880d01401c02078be, 0xc44e0921080f00d01401c02098c1, 0x1520f40981117027049084034038a8c2, 0x10883d13c260490861082000c006008008c8c4, 0x9d13621c5c0b01542780e014008008b8c5, 0x2fc588a91382484201a02802098c6, 0x44813022014580ac14c25888c7, 0x4f09c1302501f01c03005088c8, 0xf41c89210c2104001a02800898c9, 0xbd1722cc0d01401000878ca, 0x2744881a02802058cb, 0x2cc5881a01c02058cc, 0x4e09210c2101e03203405088ce, 0x3d1702c0550a20600a878cf, 0x5a8ab14207048d0, 0x2841e8b0144270470840600a80e01a028008d8d1, 0x7a094028a61402184001a024020a8d3, 0xbf07a014530a4144280440861082000d014024020f8d5, 0x6380f01601c0288e11421088d7, 0xf4148c61782a05309c11021898d8, 0xb014c2885008e11421018020034050b8d9, 0x7a2c0550a61442804d08e1142204201a028020e8da, 0xf4108051542904508403402098db, 0x941d03803402058dc, 0x7a0ec128ce1902704d08e110210a8dd, 0x2cc5783d0522a858de, 0x1e8291782a85209c1242284202a034020c8df, 0xbc1f03003004058e0, 0x9311e2344503005408878e1, 0x2f45c83404408058e2, 0x2741e8291202281c03003804898e3, 0x25c5d0b81542a05309811422098e4, 0x1481d07c04848e5, 0x22c438ba1682a01f03003804098e6, 0x6e0cc5d0b41500d068e7, 0x408b814c2284303005c0b015018024018c8e8, 0x21c5a0ac1182281a02e0580a898e9, 0x2e85c0b41502985003e0680a098ea, 0x1222145d0b415025068eb, 0x1382100e01201c01068ec, 0x1022784b0901140e01501c024010a8ed, 0x2684c0901140e01501c02401098ee, 0x2dc528a11540e058ef]
private def patchWords4_4 : List Nat := [0xb71422a85409a13007078f0, 0x4f09a13006848f1, 0x10317a2e05509812022878f2, 0x2f45889d1222d058f3, 0x27c4182b1482885009811009898f4, 0x27c4282b10009858f5, 0x5e8b913e20c4082b1482804d098128220c8f6, 0x1d82103803048f7, 0x17e2f45489011420868f8, 0x1722a4158231742d0580aa1442804f09a1302504508806809128fa, 0x14e2945a09e13425068fb, 0x10608c4f0981282201a028030048a8fc, 0x5770320540089e11c22017028024038b8fd, 0x6081b03202c0089a13022888fe, 0x2b0462e85b0b41602a8520a21402784d0981282284403404c09138ff, 0x5f8ad14e17c160260180188900, 0x1d825036064088031942e8550a4144268450580a01290901, 0x2ec4182b0460640a80316c2d05809a130250450880680c0160260400495902, 0x4b89310e2042b83204c0808903, 0x5f8b915a24c4684d0300488904, 0x24c4f09c0380385905, 0x1b00a0383906, 0xc41481c0240105907, 0x340087e0f41e05908, 0xe4178220280085909, 0x1b026018390b, 0x1dc37818024018590c, 0x2b981900e00c2b054098010890d, 0x1ec3b83204c080590e, 0x2bb81902a026c401c024030890f, 0x921702201c0240106910, 0x2f05a0b00684912, 0x1885a0b01201c01c0240108913, 0x2744c8340440805914, 0x3b160290510a00440807915, 0x1f83b01c0280405916, 0x10081501a01c4917, 0x9912e254418590280087919, 0x4c89712a20c1c018028008891a, 0x7e0a442082100080691b, 0x2640d80759c2704908a10820840014020008d91c, 0x17e0fc45084104200691d, 0x1c018bc148070591e, 0x17c2e85c09a12c070691f, 0x36034520a21400086920, 0x1522445e0960200086921, 0x9d1742884f09a0340087922, 0x1b1782c85209c12c0087923, 0x4f88307a0ec198180200088924, 0x4f88307a0d8180180200088925, 0x9f1060f4118260340407926, 0x2fc5b8a90620a45927, 0xa91222904b0220200087928, 0x2a01c550a41440086929, 0x1e82313425044018020018892b, 0x231782984f09a1282200e01a020018b92c, 0xf413823034040592d, 0x7a08c590a614023044086034040a92e, 0x2d04a068392f, 0x16e0c4138aa14828812022034008a930, 0xc41289a1282205931, 0x17a2dc548311742904d098048068a932, 0xbf16e2a4520a00640907934, 0x15c2a8520a005c0906935, 0x2bb13a2e8550a41442784d096128008b936, 0x136244590a40640906937, 0x15d89d1220ac5d0b81542905109a12c008c938]
private def patchWords4 : List Nat := patchWords4_0 ++ patchWords4_1 ++ patchWords4_2 ++ patchWords4_3 ++ patchWords4_4
private def patch4 : Patch := patchWords4.map (unpackEntry 12 11)
private def chunkGoal4 : Prop :=
  ∀ (v : Nat → Bool), tree4.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch4, CheckpointKernel.validCl v e.2

private def chunkCheck4 (trace : List Nat) : Bool :=
  checkChunk 12 4095 87 768 tree4
    (CheckpointKernel.BitStream.mk 0 0 trace) patch4

theorem chunkSound4 {trace} (h : chunkCheck4 trace = true) : chunkGoal4 :=
  fun _ => checkChunk_all h

private def tree5 : Clauses := applyPatch tree4 patch4
private def patchWords5_0 : List Nat := [0x10018018300b, 0x26c5f0ba0180185063, 0x23c4f09c0380485097, 0xfc1c01f03c0740b81602a0500901001c030040e09a, 0x2944b082020008509f, 0x2fc528760380500800c00800890a5, 0x1742884d08410420012022038030a0a6, 0x7d0f203c3b01c01800870a8, 0x40c5f8b714222850bb, 0x3f05e09c5a0a214008070cb, 0x8b10207030cd, 0xcb19c3104e08e108200713d, 0xbb02a03c3141, 0x1100a2f04e09811c2107144, 0x9104a2b05309c12c23842082020008b150, 0x13202c008ce1982f0570ac154220a160, 0x136054078bc14c06861c9, 0x9712a21c4184702800871d0, 0x59e20c0a8bc14c2680d018020018a1d5, 0x528bc01801841e7, 0x13e2044702e0580a861ec, 0x122094560a612c25041028020008a200, 0x2a448896020008520e, 0x13a054580a213c2684a088020008a212, 0x3b04e2b0540a613824842080020008b244, 0x91112094560a613825842082020008b26b, 0xa80d00a2b0540a613825841036020008c289, 0x5d8a103803042ba, 0x5d0ae1542904a08810c20014020020018c2e7, 0x2d0520a21400881001802001892f5, 0x17a2c43f076038040631d, 0x6e0ac560a814c0b0631e, 0x422e85c0aa038030633e, 0x2744a89e0300405375, 0x4f893112044028b0140038837a, 0x1622945409a1282206396, 0x29c4b81b1702d8580ac14828044018020018d39d, 0x26c1881501e2f04a09005c06893a7, 0x29c4a82904a2b04e09611800893af, 0x7e0bc5a0a214024848086100080a3b0, 0x2d44b8931060e4178840680c80a012018010d3d0, 0xad14206833d7, 0x588950620145e0a41080e083d9, 0x4045881100a2e84e094110068945a, 0x17a2845b0140200306464, 0x25c4083a0700a85471, 0xc4128b41582a00d018020018947d, 0xb3c4f0900600405490, 0x214440860600b01301a02802094d2, 0xfc178271682b0510a01282300d018020018d52a, 0x15e01000c008452e, 0x1fd02a01c3543, 0x131742684a010018018755a, 0x5a8a512620c1a0320480880a012008008c56c, 0x2d4528720680c8120140240109573, 0x2d0570ac1500b01401802001895a3, 0x5389d13625c5e0ae12421040020020018c609, 0x1322540880517829043080070048a613, 0x14227c560a6138258470861082084001000c008e617, 0x4c048c61642a0530921102189620, 0xbd1122704701c0280387628, 0x1162d0540a6140070662a, 0x2cc57896104008566a, 0x760e4168ca1742e0560aa118228a67d, 0x2144f09a034050569b, 0x5389f1060bc5209c1182204302c0540980d01402000906aa, 0x2e8570a01342384002e03803096ab, 0x578a711e2e84d01202001886af, 0xfc1081501e014570ac1402784a09211c2304508005406916d5, 0x1960f41b82b01a0144e096118210a6e2, 0x17e2bc1e81100a2604708801c008a708, 0x2f44f889052270470820380509721, 0xa513e20c3722, 0x5289f10a2204733, 0x29c5289e1342505735, 0x6080d0160046708e1182288736, 0x10a83906e8604748, 0x8045f8a102a03c590ac1282484808e118228d74a, 0x56230440860580506751, 0x17a2144d0980580980d014024010a753, 0xbd16a0a4520a20380487756, 0xbf17a2ac458a01000707757, 0x2d4418ba1342600d018018018975d, 0x2d4528180200185764, 0x17e2f45b8a10c20706765, 0x570a61402504708610420010018020018c76b, 0xdc5d0b4150250490800680809770, 0xbd1622444787107c0f01d02e0580a814024040070f774, 0x138231382384201a028040877a, 0x2cf5a00c0377d, 0x620a4590aa1480906786, 0x6a81501e02c028ae1542908788, 0x1362644b83b06e0986789, 0x262d0590ac15429852094124240440861040880d018020019278b, 0x16229c4d89912e0fc1181500a2f04a02e04c0800d018020019278d, 0x2ec5881c024010578e, 0x59e20c0a8bc13c2680d018020018a790, 0x1a8ae154290500180200188791, 0xb0154290510a013425044022020008b792, 0x422684c08a0380306798, 0x1f82f1682885009812424043020024018c79f, 0x4988f13c04047a2, 0x3105e2c85509412422840018020018b7b6, 0xfc118ac15029857b7, 0x891702c8580aa13022877bf, 0x720cc1182601801867c9, 0x25c4781802401857ca, 0x980f016004590ae1542804908e114200c7ce, 0x538a113a2644b88902a0145e0b21482080d01802001907d4, 0xbf17a2844e09211c2284203e0780c81802a038040f7e0, 0x17a29c5089d12e2e8520a213423810012020018e7f9, 0x14e224570aa1400b80c012020018a80f, 0x8241e82302a0680c01000c008982f, 0xbb162054028b41582a853092120238440861042000d0180200193841, 0x4c88113c0704848, 0x5c8af028008485b, 0x27c550a41442804402c0500989861, 0x5e8bb17206c550180200188869, 0xb514e25c520a011c210787b, 0x1889c1242100d01401c0208889]
private def patchWords5_1 : List Nat := [0x4a08e110200140200200188890, 0x2784d0940340485891, 0x5c81b1782d8580ac15429844018020018c8a4, 0x5f8ac1502984e09611c230450881082081201402000908a7, 0x1389211c2284208203405088ad, 0x24c4488202000858d1, 0x5e8bb1722ac1089c12c0f01c01c034060c8d3, 0x26c488780740e01801a03004098d5, 0x138231382384202403404088e6, 0x6e0cc1189a11c22068f6, 0x13a2644689600800868fb, 0xe4178961040085917, 0x2820dc1783e060040691c, 0x14105a0943936, 0x48823110218400340500808938, 0x1889a1282200e01201c0108939, 0x17a284550a80740e0693a, 0x17a2cc588370662e8693b, 0x17e2f04d03c034050693c, 0x6b83b06e0a45d0a8134220893d, 0x2fc1d83701a0145d0b81642b0540a61382584708c11422042024030019593e, 0x7a0141f03a028008693f, 0x20a2e85c09a0340606941, 0x1342500d0140100086942, 0x6681301a014650921142108943, 0xca1882484708a1082087944, 0x2fc570ac11c2001702c0540809946, 0xb112a22c1e81100a2f052084070048b947, 0x118b21482804f09412423044034034060c948, 0x2744a805178040594a, 0xaf136264498bc138070794b, 0x440283a0700a0594c, 0x1060f4048054202c8530a01382581d034020008e94d, 0x57605404805420008694f, 0x12a23c450380600506951, 0x1322a8520a21402704708805c0b014026040070e953, 0x2fc5389b15c2905008e1080709954, 0xbf1460ec148ac1542484708a1000f81802c030040f955, 0xc41489c1242105956, 0x5c8b71322543c82c0500980e014020008c958, 0x2fc520a0110218420821000709959, 0x17e2bc538b0148008695a, 0x2f45a8380600a8595b, 0x224028ba1702b0540a610820814026034060d95c, 0x2c44f83b0522985008e07c0c016026030040d95d, 0x3b0420f8395e, 0x360444e092108070695f, 0x17e2f4158a611421041038050050a960, 0x360344e0921080706961, 0xbd12e2a05308e1142201702804c080b963, 0x5e8971502984e08e1100b814026038030c964, 0x17a284108a80380306965, 0x1c8210380304966, 0x2041089c0380305967, 0x5c8b307e0e40d8191742d0510a0124218170200180190968, 0x6381b01e01c6509a11c2288969, 0x2fc528a30ec0700a010008008996a, 0x5e08c3c0720cc0e0696b, 0x421e83c06a038030696c, 0xf0ec1d03101c018008796e, 0x5f01c0340600a01001c018896f, 0x11e2f85d0860180186970, 0x2145f0ba0180185971, 0xb215c290510a01082007972, 0x2e85c0ae1442680d01801c0089973, 0x2fc5389b148288500841040709974, 0x5d8b30200304975, 0x2f85d0b80180185976, 0x4d8810380304977, 0x1362584601c0200306978, 0xfc1d8270080085979, 0x478ba1682884d012020018897a, 0x25c40821038030597b, 0x2544289e030040597c, 0xbb1722ac45818020018797d, 0x15e0fc1780f1702c0550a6060050a97e, 0x16a2cc578a6020018697f, 0xc4590a4134250470880240109980, 0x2bc5f0b40280485981, 0x2f45a8a60200185982, 0x6f22e85109a1040086983, 0x5e8b91502801a0200380488984, 0x35138238450840200187985, 0x2e4590a814c2801a0200240189986, 0x27c4189c0180185987, 0x4f8bc15c290510a00180188988, 0x2e8510a0134208400220380309989, 0x2cf4120f40a89a1040680c01000c008b98a, 0x2cc578291682801a020038040998b, 0xb3c5f8151782c8540a61482680d018020018d98c, 0x5d0b41502801a028038030898d, 0xbf1062f04d03c038068798e, 0x17e27c418bc14c018698f, 0x9b1642985009e0380407990, 0x2cf4222dc098051702d0590aa14c25049090110218420821000880d0180200197991, 0x1d8b61602b0550a003806009010008000c992, 0x26c4b8b214c2805993, 0x59e2fc528151782c8540a61402080d018020018e994, 0x264418bc15c2b05995, 0x1f8211a83484f0941242008996, 0x4d8971782c0540a61400188997, 0x6989902603c0680b0022f0570ac154220c998, 0x2d0462c8520a00340607999, 0xbd1762e4558211382581e01c034060b99a, 0x5f8bd1762e45589b1040f00c01000c008c99b, 0x231682c8540a0068080799c, 0x231682c8570a814828010018020018b99d, 0x1083e034060499e, 0x1088211342601e03a034060899f, 0x488b215c2904203205c09089a0, 0x3f04e3506909e12824842082100088b9a1, 0xaf10a0cc1881b16028040018020018b9a3, 0x2d8520a01080e81c02a00800099a4, 0x2ec538bc03801059a5, 0xbd1722dc2c83c06c07079a6, 0x620944d0880740b814018020018a9a7, 0x17e29c4d89515c29050018020018a9a8, 0xb41083203004859a9, 0x9710a278470880740a00c01000c000b9aa, 0x478b61682880c01202001889ab]
private def patchWords5_2 : List Nat := [0x1d8b61602980901000c01089ac, 0x1489a1140e81701802401889ad, 0x1122f04b01c02001069ae, 0x9f11206c068bc12407079af, 0x9b12e2144301000c00079b0, 0x1c82702a0144f094120238440841042001f01a03004109b1, 0x29c4f89b1782e04801802001899b4, 0x1012042f039b5, 0xcc118d41682c85109412420899b7]
private def patchWords5 : List Nat := patchWords5_0 ++ patchWords5_1 ++ patchWords5_2
private def patch5 : Patch := patchWords5.map (unpackEntry 12 11)
private def chunkGoal5 : Prop :=
  ∀ (v : Nat → Bool), tree5.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch5, CheckpointKernel.validCl v e.2

private def chunkCheck5 (trace : List Nat) : Bool :=
  checkChunk 12 4095 87 768 tree5
    (CheckpointKernel.BitStream.mk 0 0 trace) patch5

theorem chunkSound5 {trace} (h : chunkCheck5 trace = true) : chunkGoal5 :=
  fun _ => checkChunk_all h

private def tree6 : Clauses := applyPatch tree5 patch5
private def patchWords6_0 : List Nat := [0xf0200183016, 0x2a03c201a, 0x2a03c201f, 0xa0120200184020, 0x1f8b014c2881801000c008805c, 0x1100a0c00c0140240187062, 0x9501e2b8550a41440187066, 0x254078aa1482884e08600c010906f, 0x12a2144c0380600986077, 0xaf13a2545208600c0107079, 0x12a2444703c05c090607d, 0x13a2542403a0700d0170280400480700c00c010e089, 0xbf17a2c053014020018709a, 0x5789d0262904302200c01080bc, 0x5e8bb0b60480700c00c0108141, 0x3485a0b21542984a0921142189159, 0x12e24c4582311c22043080050080a15b, 0x9e1280700d0180280487163, 0x2c8530a013c2500e01a028040916a, 0x1a8270260245a0b21502984a092110218c16b, 0x6281501a024028b41582a0817e, 0xbe1742e05701c0300487189, 0x1820c41780d0160044808e118228a19a, 0x16e2bc4c08603001861a0, 0xf4188ba1682a051c9, 0x4e8951061742d03a06808881d4, 0xba15c2a04f09c03804871d5, 0x2fc5e8950462984501402001891f3, 0x15e064520a210c0f01101200c010a1fc, 0xbf17a2dc5082003800071fd, 0x9912e20c2c8360440087237, 0x9f12e21c3381c0280407245, 0x78a60200184265, 0xbf1762d4538670340507275, 0x12a2784b01c030040627a, 0x17e2e4528340580a0628b, 0xbd11e0545d0a61442704b0840780900d018020018f29b, 0x5d8b713e25443867034050829e, 0x5c0b616028018018020000829f, 0xae1542905008e10807072ae, 0x648130160240289211421082c3, 0xf01b01c01801052cc, 0x6c1f03c03804852d3, 0x7a0845d0b803406062da, 0x17e2c4048ba1702d0540a612823842014020018e2e7, 0x5789d1482181101800c01082ed, 0x5f8b514e26c4b84703405082fa, 0x2fc5c8ad09a0700d01802804892fc, 0x19e30c690b8164298630b, 0x158ba1702d0540a61400d0830c, 0xac14c2704b08e1082081e02e020008b30d, 0xbf17a2c4578a313e2344587605c0b01501c020008f31d, 0x5f8a7178250420140200188323, 0xd4138cc1682b053094118218939d, 0x5d0b41502881d03403804883a3, 0x4d88506a04c5d0b41582a053094020018c3a7, 0x4d0b81682a03e0740d01401c024010b3c2, 0x211342604402803803073d4, 0x15e2e05301202001863e2, 0xa71120700c0140240407467, 0x2bc51818024018547e, 0x26c4389402800854d0, 0xbf1782984201402001874dc, 0x2f44f89d10a08c5d0a204c0680c01000c008d4f1, 0x1382311c21040024034060851a, 0xf4580a20680880d014020008952a, 0x4d8951782584101c020008852e, 0x20629c4f89b10a2f04e086020018a539, 0x17e2744a8bc0300406548, 0x2713c25041034028008754d, 0x4e89507a0d44556, 0x1642980c01200c000655b, 0x2a85109a1202284101c0240109562, 0x9510e0f44d0820cc0d013014020018b575, 0x13e25c4a88708e0506578, 0x17a29c550a213825043014020018a57a, 0x9c4e08e1142104101a028040957b, 0xc80dde0070459f, 0x9c1e03603801055a2, 0x17e2c45783504e04c068ac14c2784a08c1142180e01a02804125a3, 0xf4158d21782c85509c12422895c8, 0xf4158cc1782b05509c11822895cf, 0x4a88502001845da, 0x3d0722a8520a212022043080054098b609, 0x5889f12220c4083d0760940980f016024008bc15c2a8520a21402704d08c1102181902e058071c60a, 0x5e89f13a2e85108404c0680c01000c008c612, 0x138ae1542905108e1140508617, 0xdc1783c024018562b, 0x1622bc498b61442504101c024010a662, 0x2f45383d0462884a0140200189694, 0x2bc538a202800856af, 0x231a02f8580a212020876bb, 0x618231882b85208e10809086d5, 0x2c44a8ae154290510980700c015026024018d6d9, 0x13a2541b8860700c066de, 0x4b89316c2a8520a21402301201800c010c6df, 0x1c82d1442804108003803086e1, 0x5883d042044550a207c0a81101c030048c70b, 0xbd1762744d8931060c40c8150022d85a0981280f81d03805c0a00900e00c0117714, 0x1901e034520a21400707727, 0x2a8520a21382604808810c20015026024018d72b, 0x5e8b913a2542e85a07c0e81c0340540a0c736, 0x4e8be174068474a, 0xbf13e20c540a614408810018020018b74b, 0x148271542905101c028048874d, 0x880d1742d05401a0280488753, 0x4e0944d094104088675d, 0x2715c2a8520a20540907765, 0xba1702a84e08810c2001502804c018b769, 0x488ba1682a04b094038010876b, 0x9c5d0ae1500f00c01200c0109773, 0x4e8ba1602884101a0200088774, 0x24c4489e0380405776, 0x7a0e44a0821000886784, 0x27c418ac1502985785, 0x2644a8ae154290510280280189788, 0x4c8970760c4178211782a8520a2030018c78a, 0x971162b0540a6118070778c, 0x1c82f028008478f, 0x13e214560a814c2306790]
private def patchWords6_1 : List Nat := [0x4a82701e2b8550a41440188791, 0x1e83515c2a8520180200188796, 0x2b04e0f0379d, 0x17e2f45789311e215040b6144270480880580a00e01402401127a0, 0x4e8831582a05309003004087a1, 0x17a2d45509812022867a3, 0x4e89b10a0e44808606009887a5, 0x16a2bc5c01802001867a6, 0x4e08e1182101e02e03406087a7, 0x291542905103c03804877a8, 0x1762f04e08600c01067a9, 0x15e2f85c01802404067aa, 0x254438ae15429057ab, 0x2844d89310a2b84e08e11407097ad, 0x2f45583d07228857ae, 0x12e2045d0b803406067af, 0x12e24c5d0ae15023867b0, 0xe4178aa1442804508210005097b2, 0x3d07609c520a000800077b4, 0xf41c8b414428057b6, 0x404588a113a2a857b8, 0x1920e410813016024028ce1702c85508e108200e7cb, 0x640980c01200c00067d7, 0xa814c2304408610006877e0, 0xbf15e24c13a0816c2905109c1202201702c0500900e01402401137f0, 0x17a2c40880d1682c8520a0028048a7f9, 0x1742c05509a1202281501c024010a7fb, 0xbd15e28c4c086030018780f, 0x138b61682905109a11c2284401800c010c813, 0x68815022024600b4150280881b, 0xe45b0b4154290510a0044080981d, 0x176274540a610c2000e012018010a829, 0x578a313a2904302200c010882b, 0x290510a013c2384602e01c030982d, 0x2744a83d1742d0540a21400a8982f, 0x4e0f01701c01c0106837, 0xdc138251742d05403c038048983e, 0x17e2b42683e0740700d018028048a85f, 0x9c0d8ba1542881e03a0540709869, 0x17a2ec5c8a90ba0c41c01c024010a882, 0x17e2e45689b1261701f03a0700480700c00c010e88d, 0x15e2f05201c024010688f, 0xa31260645d0b81682984b0901142184102200c010f890, 0x5f8b915e2b44d8970fe1a01d03806c0b81602a0500310893, 0xb915e26c4b87e07c0e81c03605c038b896, 0x9705e08c4c0860700a0789e, 0x578a01282184108000c00088a4, 0x5789d1322904302200c01088ac, 0x2f4578a71262884a0821000d898b7, 0x818ba07406848b8, 0x818b115e2500e01a02401088b9, 0x2bc4e8ba1482204302200c01098bf, 0x2dc5781802401858e6, 0x2f4588af144250480821000880e00e018010d8e8, 0xbd1622bc5d09a12822078e9, 0xbf17a2c45789b14825044080024010b8f4, 0x2c0550a41442804d0981102181c022038048d909, 0x16a2bc4c086030018690a, 0x5e8af07a2c0520a21402684c094110218110120180190933]
private def patchWords6 : List Nat := patchWords6_0 ++ patchWords6_1
private def patch6 : Patch := patchWords6.map (unpackEntry 12 11)
private def chunkGoal6 : Prop :=
  ∀ (v : Nat → Bool), tree6.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch6, CheckpointKernel.validCl v e.2

private def chunkCheck6 (trace : List Nat) : Bool :=
  checkChunk 12 4095 87 768 tree6
    (CheckpointKernel.BitStream.mk 0 0 trace) patch6

theorem chunkSound6 {trace} (h : chunkCheck6 trace = true) : chunkGoal6 :=
  fun _ => checkChunk_all h

private def tree7 : Clauses := applyPatch tree6 patch6
private def patchWords7_0 : List Nat := [0xa400c0103024, 0x21c4f09c038038505f, 0x1c89c11c210410800480808066, 0x870262904e09a110018706f, 0x10e2700e01a01c0106076, 0x9d10e2681d0220340087079, 0x15e29c51096128208607c, 0xa31702684b0180100187087, 0x262e0580a814c0186089, 0x8910e0444e01c0240107091, 0x2904a24045082038048709e, 0x14627c4e81313401860a3, 0xbd13e25c438130122905109a114018b0b3, 0x2f45a89812022850ba, 0xa31702985008810c07070bc, 0x17a2c45409a12822060bd, 0xec138131702a05309610401890c0, 0x518970262904e09a1100188104, 0xbd04a2d0540a613426045028038030b14d, 0x9c098b81502984d096104018914e, 0x271742a8520a2054088715f, 0x5e8a30760cc13819022004590a613c2684c09411c228440240440700900e0180118161, 0x2244f094028048516c, 0x6383f0760d41389e13425081a7, 0x32034520a214001061cc, 0x2ac5389c03804851cd, 0x2701e2e0590a61342384502a044010b1da, 0x251702b0540a605009871dd, 0x1382300a2b8520a003403881e0, 0x1e8211742d05409812022881f6, 0x2704604c5c0a814c01871fc, 0xbf17a2ec558230262c8530a413825845084104018f1fe, 0x4b89e1382680e01a0300388200, 0xbd15208c5c0ac0600a87213, 0x10e2700e01201c0106233, 0x931742b8550a21342287265, 0x24c478b61602885273, 0x2c45403a0680a00e01201c0109297, 0x14e2f85c09a12c07062a8, 0x4e89911209c1181b03202c008d01702c0530a013422902bb, 0x17a27c4e89911221c13823036064088011702c8580ac1502804d09407c0d01401c01c011a2d9, 0x12e24c1c8231180a062e5, 0x17e28c4608810c07062ed, 0x291202284101c02401072ef, 0xbd1722744a82704a06c5009a1302201401c024010f2f7, 0x14627c4188810c070637c, 0x4e88b10e0504390, 0x2744b88710215c2f0300500981001c024038d398, 0x2b45189e124048539c, 0x4f8810a80f81a020028000839f, 0x4c8830b41281d03805408883a0, 0x15e28c1380f14c2684708a044010a3a4, 0x16e29c5509a11c22863ab, 0x6481101200c600b014428083b4, 0xbd1442804a09010420073be, 0x29c5189e11c03853c0, 0x5e8a8130250440380680a083c2, 0x17e2dc5584b07c0d863c3, 0x13a20c0989010c01863cf, 0x5e8a30262684b09411001883e2, 0x2744a82704a2d0540a21402684c01c024010d3ec, 0x2f4098a61202184102200c010947a, 0xbc1700900e00c0106488, 0x4e8911bc3586805e0ac070848a, 0x3b16c2c0510a006008874bf, 0x29c4a8871742e05409a11007094c4, 0x548270462904d08e11822015028048010c4e5, 0x5e89f13a08c5d0a204c0680c01000c008c4f1, 0x13e21c520a20080086535, 0x2b44b89510e11c1f0360280309537, 0xbf17a2644988f1742c0550a61442684a08c10c070f53d, 0xc45a0a21402684c08e1100a01301200c010d547, 0x230262e0540a610c018755a, 0x2704a2684708a028048759f, 0x138ba15c2a8520a205408885b2, 0x17a28c5309a11c2201c0300580980a01200c010e5b5, 0xbd14626c1181310c0187612, 0x931122a8520a21380707662, 0x13a24c17827032004600b2150298520a013c2684a08e1142201d0300480880e012018011a66f, 0x2641c8211582a8540a61142009690, 0x17a24c478ba14c2884d098128218a6d9, 0x15e03c5c0b0154298520a21342384403804c010e6ea, 0x5e8a113a264560aa1502984808a1000880e01201c01106f1, 0x13a254580a61402684c0880700a01301c024010e6f4, 0x2641382313c2400e01a01c0109714, 0xec138b61480105715, 0x6e0b4108d416c2d0560a0128200a716, 0x17a29c5189d1362646717, 0x1901a018372b, 0x15e28c1d80f14c0d013022024018a736, 0x1982918c300590a814c280875e, 0x10e2704901c0240106769, 0x11e21c4e01c024010676e, 0x2744c82b04e0885791, 0x1462745c0b01502804c09010c200a79f, 0x26c4389c03801057a0, 0x2744c88506609c4d08e1140880e00e018010d7a9, 0x9c1289e13425057ad, 0x25c498ba15c2a057b0, 0x2b4518b402804857b4, 0x9d1362144c08606009877c7, 0xe41082403801057c9, 0x2744a8b81502981c02602401897d8, 0x4988f1602a8530a21402684301c024010c7f0, 0x1020844d08a03803067f9, 0x760f0130120180186803, 0x2f4588a212823044082100068980b, 0x12e2544380f1702a05309a1140e81c026044018e80c, 0x9d13209c4d08a0740887813, 0x13209c4f09007c0b80e01a01c010a82b, 0xa412834028048582c, 0xec13821038010583e, 0x5e8b504e2905109e134250440821000a00e01201c0110863, 0x5c0b01502981c0260240188882, 0xac540a6140098588d, 0x134238450880740b86890, 0x2f45d8a21202084001c0240109893, 0xaa1442804508210008878a4, 0x1301e01838ac, 0x7e0bc138b614801068bf]
private def patchWords7_1 : List Nat := [0x13c2500e01a03004868e8, 0xb81542a04c08a1100e078ea, 0x2f0540a41342384401c024010990a, 0xb715c2904708a1082007910, 0x1889a1282384401c0240108933, 0x1381901e268450820440108936, 0xbd1742884d0941142087940, 0x188ba1682a00e01201c0108953, 0x5783d04e08c580a41442804d0981282204301c0240110954, 0x1a8311342384401c024010895c, 0x5c0aa13022844086070098896d, 0x5e8a8140250440800700c08974, 0x9d1322b8520a21342181101c024010b97a, 0x2f44e89514c2684c08810c200997d, 0xbd1742a04d098128220797f, 0xba15c2a05003e05c0a07988, 0x27168290510a0044080798a, 0x17a09c530a41442684c0901142181101c024010e98b, 0x2744a89a1300e01501c024010998c, 0xba15c2a04f0940280487991, 0x1742e05a0ac1542a0520a21302404508810c200130220380492992, 0x138b0154290510a013425044022038048c994, 0xbd13a09c580aa1482885009a13022043022038048f9a1, 0x4e8891542884d01c02401089a2, 0x4e08c570aa1482684a0881000a0a9a3, 0xac4408610009859a4, 0x17a2e0540a6128240440841042001c026024018e9a7, 0x2744a8211342601f01c02401099a8, 0x5e89704e2e05409a128238450880700a81401c02401109aa, 0xa4138b01442804d0981140e01801c024010d9ae, 0x17a0e4138b01482885009a1282200e01201c010e9af, 0xbd17209c540a41442684c0941142200e01201c010f9b0, 0x1760ec068b0150298520a01100c01301c024010e9b2, 0xbd15221c5c0a61482884d09411c2200e01201c010f9b3, 0x2ec4083b04206c5b0b01482804d030058070d9b4, 0xa113a2645d0b81602984f0941100d01802804c070f9b6, 0x4e2c0550a41442804f09a1282384401c024038e9b7, 0x4e8991682885009e12807089b8, 0xa713e21c39b9, 0x1602a8510a006008869ba]
private def patchWords7 : List Nat := patchWords7_0 ++ patchWords7_1
private def patch7 : Patch := patchWords7.map (unpackEntry 12 11)
private def chunkGoal7 : Prop :=
  ∀ (v : Nat → Bool), tree7.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch7, CheckpointKernel.validCl v e.2

private def chunkCheck7 (trace : List Nat) : Bool :=
  checkChunk 12 4095 87 768 tree7
    (CheckpointKernel.BitStream.mk 0 0 trace) patch7

theorem chunkSound7 {trace} (h : chunkCheck7 trace = true) : chunkGoal7 :=
  fun _ => checkChunk_all h

private def tree8 : Clauses := applyPatch tree7 patch7
private def patchWords8_0 : List Nat := [0x181001, 0x2644b8951060c44d08a1080a80d018028008d00b, 0x4c8311582a05309e134070800e, 0x188051582a05309e1340708012, 0x4c88b1062b0540a613c0708014, 0x17a2844c8951502984d08810c210400320480880d0180280092016, 0x8b150298500800380507017, 0x2b0540a613c2684103a0340089018, 0xb9142264418ac028008701c, 0x12a20c0a8ac1502984c08a038010a01f, 0x150260703020, 0x1889e1382684c08e1142101501c028010c024, 0x62054560a814c2784d094104070a046, 0x33c650c41702c85508a108208905c, 0x1060c4560a814c2804f09a12023845086038050e060, 0xc44f09a1282380e0140240109062, 0x16783f0622b0540a61342284102a038010c063, 0x390422b0540a60380107064, 0x311342384508405c0a87069, 0x220144d094110050606f, 0x2f4568a50340505070, 0x4a8830622b0540a61402784d08a108070c073, 0x12620c560a814c2186074, 0x2f4580ac1502504808c1142209076, 0xbf14a2c0560a813c2604a09011020840038060060f079, 0xe41688e1082000e014018008907b, 0x620a44908a1080a86082, 0x2844c88507206c560a814c2684a08e1142084001c0280091083, 0x2b0540a613c2384202e01c0109087, 0x562a0530a013c2586089, 0x5c83915028014020028008808d, 0x9511e214188ac1502985009e1382684908a038050f091, 0x9c450841040880d0180280489096, 0xb90720c40d8a814c2804d08e1142201001c028010f09a, 0x4d8871582a05309e06c010809c, 0xd917225c4a88f10a2041c8ce1942b0500340640a8120200380500800c008009709d, 0x5e89f15c2b05409a11c220809e, 0x59e3645c89d12e2544788d10a2041d839062338650c01582985003c0640a8120200380500800c008009e0a3, 0x2744a8a814c2804f03806006090a6, 0x2e0580aa14c250440800700c090ac, 0xac540a614005050b3, 0x4a88f10a1541e02e05409080b5, 0xbf14a25c4a88f11a2144085405c090110200380500800c00800930b6, 0x5b8b31bc3506905e0a805080c0, 0xbd1502984c08810c20070f3, 0x136214560a814c2206141, 0x33c638b61682885146, 0x2d13422842082054088714e, 0x2944e883034040515a, 0x2a45f0b4028048515b, 0x5a8a50ec0d81a024028010815c, 0x5e8a81282204003a0700c0815d, 0x10317a2f85c0b01582a8530a21340c0b160, 0xe4168ca1702b0550981182289161, 0xb0122e0560aa1502604608a110030b166, 0xe4580ac14c2804f09a1282001801c008000d17e, 0x5f8a50dc0f81702401c0108185, 0x5a0844f09a11c0b86189, 0x64811016024580aa1202288192, 0x1920ec13811016024018c01602985009a114208e1ac, 0x4788702800841f3, 0x138211342604502403801081f5, 0x880d0022684a08802804881fc, 0x9d1322344700e0080007200, 0x6c088ca1742c05509a1202289204, 0x2a4528b41442784a0920200089212, 0x12e08c5c0a814c23844038050080a22d, 0x188270260245a0b21502984a092110218c245, 0x970462e0540a6134238450880700a0b26b, 0xbd1722dc3c83c06c0707289, 0x562d0540a61400a0629a, 0x3d174288490861082001101a020008b29d, 0x3041d83904202c0089a13022892a7, 0x17a2ec538a202000862bc, 0x8904e0144708a1082080d018028048b2be, 0x138ae1542905102a03405082ed, 0xab14e05032f5, 0xbc118c415c2905108e108208930d, 0x2715c2a8520a20340507323, 0x7208c5e0ae038038632b, 0x130220144d0880340387333, 0x40c5f8a907a04c068051782a8520a21382304408604c0901101c0340415376, 0x9d13609c5e0ae150240410800380680a00e010008f377, 0x2062e85c09a034060637c, 0xcd05a02c048ba1542a04d08a110068b39a]
private def patchWords8 : List Nat := patchWords8_0
private def patch8 : Patch := patchWords8.map (unpackEntry 12 11)
private def chunkGoal8 : Prop :=
  ∀ (v : Nat → Bool), tree8.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch8, CheckpointKernel.validCl v e.2

private def chunkCheck8 (trace : List Nat) : Bool :=
  checkChunk 12 4095 87 768 tree8
    (CheckpointKernel.BitStream.mk 0 0 trace) patch8

theorem chunkSound8 {trace} (h : chunkCheck8 trace = true) : chunkGoal8 :=
  fun _ => checkChunk_all h

private def tree9 : Clauses := applyPatch tree8 patch8
private def patchWords9_0 : List Nat := [0xa814c278300b, 0x4d8990262c8530a013c070800e, 0x15e0ec1b8a61400c06012, 0x3f1582a05308a1080a87014, 0x283e0740e04015, 0x264078ac1502985016, 0x108ac150298450840340608017, 0x13224c1c82117c2e85c09c11c2001701c008008e018, 0x13223c4f014024040601c, 0x840980d0020f8501f, 0x620a44e0840380106046, 0x59e0fc188295a40f0604c, 0x720844e0961180b06055, 0x980f00a2b0540a611c22844084100080c05c, 0x1c83511c21040020028008805e, 0x2244189e0380485060, 0x26c4c8970760dc5063, 0x8d00a2784c01c0280487066, 0x2b45281c034050506a, 0x391582a05308e11421040014024008b06b, 0x2b40a8bc038048506e, 0xad11e2b8540a013c268450300540700a010018008f070, 0x3b0240440800e0140200308073, 0x25c098ac1502985008e1142204003e0740a80a0100180091074, 0x760b4100120080006075, 0x9902a2b0540a61000087079, 0x9e12c0e01802a038050707a, 0xa2780e0140240386080, 0x2484708a108208150240080089081, 0x5c81b1582a0500340400700a01201c010c083, 0xb915a0e40d8a81482800e014024008b084, 0xa11362644b8ac1502984908810c2001c024020008f087, 0x9b1322780e0140240387089, 0xbf15e0a45008e114210410800700a810018020008f08a, 0x498910b01281c0320600a8808b, 0x1762b40d8a61482804d0981140c01301c024010e08f, 0x1080d0020f84091, 0xdc1981a01c0205094, 0x4788713c0504099, 0x5a8aa0700c01501c01c010809a, 0x390462b0540a6038038709c, 0x12a21c4500e014010609d, 0x3b0422b0540a603801070a3, 0x3b1602b0530a006009870a6, 0x508211582a01d03803803080b0, 0x971502985008e114220410800740e015014024008f0b1, 0x254488620680c01101402000890b2, 0x17a2840880515005060b6, 0x1762b45009210820060b8, 0x1322a0530a0114220420821000e010014024008e0b9, 0x1620cc5b0a80680700a01201c010a0bc, 0x11e0e41482513c20019030040040a0c0, 0x25c4789e03004850c1, 0xbc1181505404850c6, 0x2022fc4481100a2b0530a011c228420821000e01001c02804920c7, 0x2644f09603805050c8, 0x310480800900e00800070cb, 0x515c2b0540a611c220430841000e01001c028040f0d0, 0x5d0a81342604708802800880d6, 0x2744489e1140c01502203804890ec, 0x2f4508311702c8540a60700509104, 0x15a2f00e01201c0106114, 0x12e2b0540a61402384508810820010014020008e13d, 0x620944708810c21040020028008a141, 0xb4c1d8310380105147, 0x720dc168150400006149, 0x5c8ad1400b812020028008814a, 0x14226c5f09e038048614c, 0x104811414010414f, 0x16783d0520944151, 0x4c560a814c2804d08e1142201801c020030d159, 0x760dc590a6140080615a, 0xe41081b1682905001c028038915c, 0x15a2f01e024038010615e, 0x7e0e41389a11c22844014008008a162, 0x15e2b0550a814c238440841000e010014020008e166, 0x15a0c41481b14c2804d0941142081501c020030e16e, 0x50889022014560a814c238450841000e01001c0280490173, 0xad07206c5a0a81482800e014024038b179, 0x15a2844e89e038048617e, 0x1162a0530a00380506187, 0x4f0920700c01501c028048818a, 0x2b45289e134260518f, 0xc4178270280085190, 0x9b13225c1d8310380107199, 0x1622845403a0680a00e014024010a1a0, 0x9211c2104108004808071a7, 0x4a03c0283e07004061a8, 0x568a303004841ab, 0x142084088ac150298440861082001c014024008e1ac, 0x12e0ec560a814c2804d09811c228440380600700a01200800921ad, 0x5789f11a224560a807c0d01702c0540a0c1ae, 0x13624c580ac14c21861b6, 0x11e2784c08a0700c01501c028048a1b7, 0x251582a05303a03405071b8, 0xd81801001800851be, 0x4d88706204c5409e03805081c0, 0x3706a0bc4c09210c0e071c7, 0x760e41381c00800861ce, 0x598af02000841d1, 0x622b8530a011c21840020028008a1d4, 0x1362644b8890760c41782115c2885008a1000a80e01402000921d7, 0x78c015c2985008e10c20081d8, 0x760dc4908610820061da, 0xaf06e2985009a11c2281802a028008b1df, 0x1882f1302484502a02800881e0, 0x562484308006405061e1, 0x720d81101400800861e5, 0x15e2e0550a613c2484501c028048a1e6, 0x2cc4d889062084098ac1502984c0921142181d02e05407111e9, 0x760c44908a1080a861ea, 0x188211742a04c0921140a80e014018008c1ed, 0x16226c5f09e03804861fe, 0x15e0bc4c01802800861ff, 0x3b062248430800380107201, 0x4e89b12a2241881100a0508205, 0x578a6130248430140200088206, 0xbf1722d4568010740e01a02c0500700d014024010f217, 0x560a814c0e81a01a028008821e, 0x2845f01c034050523c]
private def patchWords9_1 : List Nat := [0x260441d02e0500686241, 0x5c8a10380304252, 0xab1420703260, 0x2bc5c0aa14c0e0190300280409267, 0x26c4389e038040529b, 0x15e0e4098ac154238420800600b815020038030e2bd, 0x4c0889e13405052c2, 0x4588703805042ca, 0x6e0cc570a814008062d9]
private def patchWords9 : List Nat := patchWords9_0 ++ patchWords9_1
private def patch9 : Patch := patchWords9.map (unpackEntry 12 11)
private def chunkGoal9 : Prop :=
  ∀ (v : Nat → Bool), tree9.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch9, CheckpointKernel.validCl v e.2

private def chunkCheck9 (trace : List Nat) : Bool :=
  checkChunk 12 4095 87 768 tree9
    (CheckpointKernel.BitStream.mk 0 0 trace) patch9

theorem chunkSound9 {trace} (h : chunkCheck9 trace = true) : chunkGoal9 :=
  fun _ => checkChunk_all h

private def tree10 : Clauses := applyPatch tree9 patch9
private def patchWords10_0 : List Nat := [0x1315c2783007, 0x2a0100b, 0x9f112070300e, 0x4d8971222343d8360600b08014, 0xac520a21402604608810c0509015, 0x98ae1400404016, 0x26c438b61480105017, 0x26c4c89705208c0980d0022a8520a2054098d01f, 0xb3020008304b, 0x578a70280084055, 0xd119e3146d09a128220705a, 0x3a0f8205c, 0x29c528940380485061, 0x2f45683b00a298520a21402704b08e118228420380540711064, 0x16e284550981242286065, 0xae1582a85202e0540687067, 0xbf0f40680c01401c0207068, 0x1560702069, 0x2c8550a41442684c08810c0e015026034040d06c, 0x26c4989e038040506d, 0xb915e0543503805c0a8706e, 0x4c5d0b81642684c0880700409070, 0xe4168a41442805072, 0x3915c2b0550a405c0a87074, 0x508891542904f0980200088076, 0x990062784901c0280107078, 0xb315e1fc1602804c0800900e014010b079, 0x570a41402784c01a020008807a, 0x17e2e45689d1262444084d0ac0e0190300540a013020038051207e, 0x720f81b0140080086081, 0x7e0a4550a41440a86082, 0x5a8891542904c00e0080088083, 0x1420e45d0ae1542905109e1302201501c028008e084, 0x562c8530a00640506085, 0x808a113a2644087, 0x5c8b315e1bc1c032030048808a, 0x5f8b915a2744b89312221c408380640c01602a0500981001c028031408b, 0x2645009411c230400380600a80e00e018010d08c, 0xe4148aa1482881501c028048908d, 0x515c2905008e1182204002e054070b091, 0xf1b83304e08e1182187096, 0x15c2b0550a013c2684708005c0a8a09c, 0x2d1642a8520a2140068709e, 0x2044f098038068509f, 0xbf15a29c3f82c05009870a0, 0x14226c0980516c2904c09210c0e01301a01c020e0a1, 0x4582b02622040a4, 0x2b8520a013c2684708c1102001702a038030d0a5, 0x722e8570ac1542905108c1102181501c028048e0a7, 0x138ae1482784d09405407080a8, 0xbf1722b44e897126244438810762c8520a00700c81802a0500981001c02803170ae, 0x9b10e2b8550a402800870af, 0x9c550a41442801d03803405090b0, 0xc301200c4c08c11021870b1, 0x1f03a07006840b2, 0x698370660c4610b616028880b3, 0x6b83b06e0bc1589a11c22880b6, 0x670d01801a02e05008070b7, 0x1b8211a43085b0b41642c0550a41442804908002401100b9, 0x9f0fe0141f03c0740a00e014024020b0bb, 0x2644288102803050be, 0x6081b016004610ba15428880bf, 0x2c8570a41402784c01c03404090c0, 0xd61842d85a0b014828870c5, 0x2716c2901f03602801070c6, 0x5f8bb15e29c4b893122234438810760bc15823036024018b01482804d08e1100f018026038011c0c7, 0x1762e45789d1020ec0d8b6160290510a00780e01802e0580800e01201c01160ca, 0x15c290510a000800060d0, 0x271742b8550a41440a870d7, 0x16e29c4b88711405060e3, 0x4988f02000840ec, 0xaf14e2844c0380380507114, 0x2b8550a41442784c0880700700d018028008d115, 0x56260440860700506118]
private def patchWords10 : List Nat := patchWords10_0
private def patch10 : Patch := patchWords10.map (unpackEntry 12 11)
private def chunkGoal10 : Prop :=
  ∀ (v : Nat → Bool), tree10.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch10, CheckpointKernel.validCl v e.2

private def chunkCheck10 (trace : List Nat) : Bool :=
  checkChunk 12 4095 87 768 tree10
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
  checkChunk 12 4095 87 461 tree11
    (CheckpointKernel.BitStream.mk 0 0 trace) patch11

theorem chunkSound11 {trace} (h : chunkCheck11 trace = true) : chunkGoal11 :=
  fun _ => checkChunk_all h

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checkpointFalse (v : Nat → Bool)
    (checked0 : chunkGoal0) (checked1 : chunkGoal1) (checked2 : chunkGoal2) (checked3 : chunkGoal3) (checked4 : chunkGoal4) (checked5 : chunkGoal5) (checked6 : chunkGoal6) (checked7 : chunkGoal7) (checked8 : chunkGoal8) (checked9 : chunkGoal9) (checked10 : chunkGoal10) (checked11 : chunkGoal11) (hv : ∀ c ∈ makeRecipeCore 107328256 0 ps95 [(11, false)] 2110 c95_n12input, CheckpointKernel.validCl v c) : False := by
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

end CheckpointCase_c95_n12

private theorem c95_n12 (h0 : CheckpointCase_c95_n12.chunkGoal0) (h1 : CheckpointCase_c95_n12.chunkGoal1) (h2 : CheckpointCase_c95_n12.chunkGoal2) (h3 : CheckpointCase_c95_n12.chunkGoal3) (h4 : CheckpointCase_c95_n12.chunkGoal4) (h5 : CheckpointCase_c95_n12.chunkGoal5) (h6 : CheckpointCase_c95_n12.chunkGoal6) (h7 : CheckpointCase_c95_n12.chunkGoal7) (h8 : CheckpointCase_c95_n12.chunkGoal8) (h9 : CheckpointCase_c95_n12.chunkGoal9) (h10 : CheckpointCase_c95_n12.chunkGoal10) (h11 : CheckpointCase_c95_n12.chunkGoal11) : ReplayGoal 107328256 0 [(11, false)] :=
  recipe_sound (pairPermsOK (ps := ps95) permsOK95) (by decide)
    (fun v => CheckpointCase_c95_n12.checkpointFalse v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)
namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1

def H1 : Prop := CheckpointCase_c95_n12.chunkGoal0 ∧ CheckpointCase_c95_n12.chunkGoal1 ∧ CheckpointCase_c95_n12.chunkGoal2 ∧ True
def H2 : Prop := CheckpointCase_c95_n12.chunkGoal3 ∧ CheckpointCase_c95_n12.chunkGoal4 ∧ CheckpointCase_c95_n12.chunkGoal5 ∧ True
def H3 : Prop := CheckpointCase_c95_n12.chunkGoal6 ∧ CheckpointCase_c95_n12.chunkGoal7 ∧ CheckpointCase_c95_n12.chunkGoal8 ∧ True
def H4 : Prop := CheckpointCase_c95_n12.chunkGoal9 ∧ CheckpointCase_c95_n12.chunkGoal10 ∧ CheckpointCase_c95_n12.chunkGoal11 ∧ True

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4
  exact ⟨c95_n12 h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2.1 h2.2.2.1 h3.1 h3.2.1 h3.2.2.1 h4.1 h4.2.1 h4.2.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
