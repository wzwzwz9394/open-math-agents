import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1

open private ReplayGoal checkReplay replay_sound pairPermsOK refutation_sound makeCNF permOK FixedA column coverFixed cubeLeaf cubeSplit replayStream replayStream_sound compressedTrace rawTrace makeRecipeCore recipeReplayStream recipeReplayStream_sound recipe_sound from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1


local instance (a : Nat) : DecidableRel (FixedA a).Adj := by
  intro i j
  change Decidable (i ≠ j ∧ a.testBit (column (max i.val j.val) + min i.val j.val) = true)
  infer_instance

private def ps132 : List (Array (Fin 8)) := [#[0, 1, 2, 3, 4, 5, 6, 7], #[0, 1, 3, 2, 4, 5, 6, 7], #[0, 1, 2, 3, 5, 4, 6, 7], #[0, 1, 3, 2, 5, 4, 6, 7], #[1, 0, 4, 5, 2, 3, 7, 6], #[1, 0, 4, 5, 3, 2, 7, 6], #[1, 0, 5, 4, 2, 3, 7, 6], #[1, 0, 5, 4, 3, 2, 7, 6]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem permsOK132 : ps132.all (permOK (FixedA 163132161)) = true := by decide +kernel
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

private def c132_n12_n28_44input : List Nat := [0x54000102a0002016000401c00084440010098002050800402500083010010222002040c0041104008050801006100208120040224008201801002300211010040212008040c0100418020060804202100800c20100224020c004041100808028101001820204084040050808, 0x10300204410040142008018401080480204090040112008400c01020180200230041101008401201004240210018040103008010601001820210084041010808006101080120200224040c004081100810028102100820408104080060810802102020420400284083800008, 0x20480400890082006010008c020480404014080802090104006020040c0409004080220810402102008120406002082010410102082000c10410042080408410380001054000202a0004016000801c0010604002088800401300080a1001004a002060200404440084018010, 0x1820810084101010820006104080120801024100044820180084022010800502102010420102084000c1081004210040842000508406800040a800080a800100a800200a800400b00081110010026002014200401140080a04010088802008300400a100800c20104024020, 0x604008088801001300200a1004008a00800940100c0402014080401110081006010040c020041804022080800a101000c2020402404020480800890102006020100c040011808090081011010200502040802408010481001090204006040040c08004181012008200441040, 0x11810090082011010400502080802410010482001090404006080040c100900420022084000c10808042100808420200484004090800112100600220088044001408808041100408220003044040108807000080d00010150002015000401500080150010016002001c0040, 0x80412004082400030480401090000a1200e000201a000402a000802a001002a002002a004002c00800380100c08020111004002600801420100114020012804018080802810100222020200c040041808022081000a102000c2040402408020481000890202006040100c080, 0x30102005020400444080401810022082000a104000c2080402410020482000890402006080100c100480420088084002810804012100082420008484020030800206100020c200900440022088000c1100804220080844000308804009100011220060024008804800140900, 0x480240011048000609004021200404240001848020049000409200011240060028008805000140a00804140040828000305004010a0010214000142801c00080340010054002005400400540080054010005802000700401810080222010004c020028404002280800250100, 0x5804000700801810100222020004c040028408002281000250200301040050208004441004018200103040010608008821000284200030840100908008121000224200801840040308000461002402200440440014088020091000412200042440100188001031000106200, 0x4488010031000806200008c40048048008809000281200401240004248010019000103200010640048028001105000060a00402140040428000185000204a000089400300180005030008106000060c0010218000143001c001003400200540040054008005401000540200, 0x24030001806100080c00810180082030008406000480c08008180201030010206001040c001081854008002a010002a020002c04000380800c08100111020002604001420800114100012820018084002810800206100020c2001104400050880006110020122001024400, 0x81810008302000860428000183000030880006050000c110001811000300a000600c000c01400180180030808006081000c022001800c0030204006010800c00500182010030202006004400c00180180408030041006004200c00240180018030800806010100c0102018, 0x100142004028400205080020a10002142060010208802040880408030081009010200a020400c0408204081020410200282041008408101081000610200422040024408001881080090200812040012408000c8108005020040a040041408004281000250204006040100c08, 0x440420018084200810808102100420420014084200410810082101010420022084000c1084004210200842008108400821080084210004842000308420011082002210040442004088400091080006210800242080048400409080041210004242000248420005081000a10, 0x408140041028004205000240a00018141000828020105002020a0000c141000428020085000810a08001140400228040045001008a0008114000822818001082800210440042028008408801080880210050042006008401201080140210018042100808410101081020210, 0x1001240040248002049000109205000140600028120005014000a04400140280028028005008800a00500140060028022005002400a00180141008028101005010200a00440140018028200805008100a00820140084028200405008080a00810140022028200205010040a0, 0xa0024022004801400900180120088024009004800600904020120404024008804800300904010120102024010404801080904008120101024010204800440904004120200824008104800420904002120080424008084800030904001120080224002044820004901000920, 0x20408400881080030210401042010208401041080108210400842010108401021080044210400442020088400811080042210400242008048400809080003210400142008028400205080010a104000c20200184001030814000901800120480024050004811000900a00120, 0x810180022030200206010040c00408180041030004206040020c04004180100830010106000120c0000c181000430100086004010c00102180010430200046010008c0100118004023000204601800420480084050010811002100a00420050084011010801202104020420, 0x800128040025000204a030000c05000180600030120006014000c04400180280030088006005000c011001800a003000c006004400c00480180050030006006040200c04040180408030011006000600c08020180204030020806002100c000a0181002030080406008080c0, 0x500028060005012000a01400140440028044005002800a00880140050028006005002200a00240140028028003005020100a01020140044028100405004080a00410140042028100205008040a04004140200828008105000420a04002140400428100045010008a00081140, 0x8025000204a00020940000928080015004002a004005400100a800081500c00110120022011004400a008802201102010220102044000c08810041100108220005044008108800411100042220000c44080048808009100101220010244080028808005100040a203000140, 0x4805000500a00060140402028040405004080a00110140006028080205002040a00208140021028000a05010020a00804140080828008105000220a02002140100428004085000410a00042140000c28080045008008a00101140010228000245000018a020009402001280, 0x1106010010c00802180020430002086000210c02001180200230004046010004c01000980040130001026000104c000109804000b0020016002002c00080580300028050005006000a01200140140028044005002800a00880140050028011005000a00a000c01400440280, 0x8001c002003800020700300030050006006000c01200180140030044006002800c00880180050030011006000a00c000c0180044030004806000500c00060180402030040406004080c00110180006030080206002040c00208180021030080106004020c004041800408300, 0x61005281200a4094014a044029108805280500a48410149042029108405220880a4051014804a029005405248040a44808148301029202205204440a440281480150292006052200c0a5040414a008829041105280120a4041414800a829040305200160a4001c148024600, 0x100a092005412480182488030490c010928202124240424a00884904110928012124202424808284900150920806124002c248003849a40005384000a6480014c300029c10005342000a7020014d040029908005224800a5088014a090029212005204c00a4058014a108029, 0xa1000931200126820024c84004918400922480124250024a1100494120092424012409802480b004942100920c20125024024812804918080928110124422024a01404921040924108124421024882204901440920128124015024920104912020920c041248088248111049, 0x10881128050224841044904208910841122088224051044920108912021120c042248088448111089100a112005422480184488030890c011128202224240444a008889041111280122242024448201889000b112000e226600024d2000498c000938400126480024c300049, 0x400921210124240414848201909000b212000e426600044d2000898c001138400226480044c300089c1001134200226240044e040089a08011321002246100448920089094011284402250480449090089026011202c02250840448308089409011204a0224602044a044089, 0x42202128240424848084813010901602128420424184084a048109025021230104250220848844109402821242084248210848822109014421200a84249008848901109060221240444240888848805109002a212400c4244018848600909410121212024250044848208909, 0x240241224048241809049011209100a412005482480190488032090c014128202824240504a008a09041141280128242025048082a0900154120806824002d04cc00109a4002131800426480084c300109c1002134200426240084d0401099080212308042449008484a0109, 0x8c004138400826480104c300209c1004134200826240104e040209a08041321008246101048920209094041284408250481049090209026041202c0825084104830820940904123010825022104884420940284124208824821104884220910444120288824025104802a209, 0x409006204a00c50220188844031402806242080c48210188842031104406202880c4025018802a031240206224040c41808189011031022206220140c400a8189003031100606282020c500441882088314009062020a0c40054188201831000b062000e0c6600104d200209, 0x100a0a2005414480182888030510c010a21202145004428820885140090a21012144041428800a85104030a20016144001c28d200031c20006324000c6180018e080031a10006381000c6820018c840031124006284400c50480189090031026006202c00c50840188308031, 0xb122000e246600028c60005189000a34100144610028892005109400a28440145048028909005102600a202c0145084028830805102500a23010144422028a01405121040a24108144421028882205101440a20128144015028920105112020a20c041448088288111051, 0x409012204a0244602048a04409110881228050244841048904209110841222088244051048804a0910054122480424448084883010912022122044424440284880150912006122200c244300448a08089109011228022244104448a0048910809122020a2440054488201891, 0x2006222200c444300488a08091109012228022444104488a0049110809222020a4440054888201911000b222000e446600048d2000918c001232400246180048d080091890012341002464200488c2009112401221280245088048a090091212012204c02440580488308091, 0x401182208230450026088404c110105822002b044001e08cc0011118402222480444250088a110111212022204c0444058088830811102502223010444422088a014111210422241084444210888822111014422201284440150889201111202222204444444028888015111, 0x40090c2020a1840054308201861000b0c2000e186600208d2004118c008232401046180208e080411a1008231201047020208d0404119080822308104449020884a041102608220c2104502420881284111808822211104442120883014110222822400d0443006088480c11, 0x12400c28440185048030909006102600c202c0185084030830806140900c204a0185022030884406140280c24208184821030884206110440c20288184025030802a06124020c22404184180830901106102220c2201418400a830900306110060c282021850044308208861, 0x2084442210888441111080a2221009444200a88849009108901221060244240448840889108805221002a442400c884401910a080a21401144208228850025108082a2100154420806884002d108003a21a4000c38400186480030c300061c1000c34200187020030c840061, 0x9014828022904104520a004a410809482020a9040055208201a41000b482000e906900110e10022192004430c00887040110d080221a0804432100884490110a1102214120442424088409811080b022142104420c2088502411081282214088442211088500a1109082221, 0x124048212809050481209090241026048202c09050841208308241409048204a0904602120a04424110884828050904841120904224110844822088904051120804a2410054482480490448092083012412022482044490440292080152412006482200c904300520a080a41, 0x61030281206040940c0a044181108830280506048410c09042181108430220886040510c0804a181005430248046044808c08301181202230204446044028c080151812006302200c6050404c0a008981041130280126040414c0800a98104033020016604001cc08c20241, 0x10849022089204051240804a48100549024805204808a408111481002a902400d204401a40a080c81090190280232050026408404c810105902002b204002e40e10018192003030c006064200c08c20181124030212806050880c0a090181212030204c06040580c0a108181, 0x4090a0204a1404602280a0445012104a024109404025280802a5012402a024045404402a8090035010c01a0212034041046808404d010015a020017406600240d04048190809021281205088240a090481212090204c1205084240a048481408890280512048412409042481, 0x500d280101a4402034804406900280d240081a4401034808206900840d200881a4005034900106910020d208041a40808348011069000a0d2000c1a5000434820086901010d200221a4002434800286900030d23081404250280a1105010260a0202c14050842808308501, 0x40145200228a40025148002a29000345380001a6800034c80006984000d248001a6080034a10006912000d20c001a5040034908006980800d281001a4820034884006910400d204801a4050034a01006920200d204401a4048034803006940100d208201a40840348048069, 0x808045281008a48201148840229104045204808a4050114a010229202045204408a4018114a008229041045201208a4014114a004229100845201108a400a1149002229100445202088a40211148022229001445240048a44009148201229020245200448a4002914a000a29, 0x884920050924801124880224901044920108924011124800a249200249220049241009248011249000a49280029242005248200a49001149200129240015248001a49c00045340008a6400114c200229240045304008a50801148900229060045302008a50401149080229, 0x9312000a624000cc48c0024924004921800925080124890024906004928200924840124848024940804924100924420124882024908404920480924050124a010249202049204409240481248030249401049208209240841248048249005049280109244021248404249, 0x24031280406248080c48110189012031200c06250040c48208189009031200a06250020c488041890808312011062400a0c49002189010431201086240110c4800a189200231220046241008c48101189002231200146240018c4a000989080131208026240404c48008989, 0x220e200141c4001838a00087104010e202021c4004438800487100050e200061c70000c4d000189900031310006246000c4c200189240031218006260800c4a10018912003120c006260400c4a080189210031212006260200c4a040189208031221006244100c48420189, 0x24000e284001c4480038830007141000e242001c4820038812007101400e280401c4808038811007101200e200c01c5004038820807102100e201201c4014038880407100880e200501c4801038880207101040e201081c4011038800a07120020e220041c41008388101071, 0x84032204806450080c89010191022032202406440180c8a008191041032201206440140c8a004191100832210106440220c88014191200432202086440210c88022191001432200446440028c88003191400132210026441004c880089910009322000a644000cc8d000071, 0x202a220015444001a888400d110009a22000b446100248a080491090092210812450082489010491006092280212441042488404491008892200512448012488042491020292200152442006488002c91000392230006443000c88900191060032282006460200c88840191, 0x844c20088984005130900126110024c208049840809308011261000a4c2000c9850005308200a6101014c200229840025308002a6100034c2480144430028889005110900a22410144421028890105110410a22042144402428880285110808a220111444801288800a511, 0x11b0200136040016c08001d8124004c28400984480130830026141004c24200984820130884026110404c20480984050130a01026120204c20440984048130803026140104c20820984084130804826100504c28010984402130804426100284c240089844011308082261, 0x10004d208009a4080134808026900804d200809a4008134800826900084d200089a40009348000a691800b0284016041802c0a0805812100b0281016048202c088405814020b0240416040182c080285810088b0200516048012c0800a5810022b020015604001ac08400d81, 0x20c0180018030102006010400c00080180808030081006000200c040001804000300000066983a02d307205a60e10b4c1c09698380a4000b2240016444002c884005910400b2201016440102c880105910010b2200116440012c880015910001b2300009a50001349000269, 0x20c048001809010201201040240008048080809008101200020240200048002007010300e010401c0404038080007000000e0008014040c028041805000300a02040140208028001005010100a01020140004028080005008000a000001400140180820030004006020600c, 0x42c098005813010a026011404c00280980448130088026010e04c001c0980830130105026010a04c00140980420130083026010404c00080980808130081026000204c0200098000013000301e020403c020407800080f008001e000c024021404800280900840120206024, 0x2000c8000019000602e010a05c00140b8042017010302e000605c02080b8001017008102e010005c00000b8003815008602a010a05400140a8042015010302a0106054000c0a8041015000202a010205400040a8040015000002a002004c043c098087013008d026021804c, 0x2080e800101d010103a010207400040e804001d000003a001206c02200d808381b0106036000c06c02140d804201b0103036010606c02080d800101b0101036010206c00040d804001b0000036000a06402100c80418190003032010406400080c808081900810320002064, 0x381f010603e000c07c02140f800281f008403e020607c020c0f800181f010203e010407c00080f808081f008103e000207c02000f800001f000803a010e07402180e800301d010503a010a07400140e804201d008303a0006074]


namespace CheckpointCase_c132_n12_n28_44
private def coreWords_0 : List Nat := [0x3c02c0043, 0x6402c0043, 0x3c0340043, 0x4c03c0043, 0x6c04c0043, 0x6c0640043, 0x4402400c3, 0x3c03400c3, 0x7403400c3, 0x4403c00c3, 0x4c01c0143, 0x5401c0143, 0x5402c0143, 0x740540143, 0x4402401c3, 0x6c02401c3, 0x5403401c3, 0x6c03401c3, 0x4c04401c3, 0x5404401c3, 0x6c04c01c3, 0x6402c0243, 0x640440243, 0x6c0640243, 0x5403c02c3, 0x6405402c3, 0x5403c0343, 0x740540343, 0x4c04403c3, 0x5404403c3, 0x640540443, 0x740640543, 0x7406c0643, 0xbc0ac0843, 0xe40ac0843, 0xfc0ac0843, 0xbc0b40843, 0xec0b40843, 0xfc0b40843, 0xcc0bc0843, 0xec0cc0843, 0xec0e40843, 0xc40a408c3, 0xfc0a408c3, 0xbc0b408c3, 0xf40b408c3, 0xfc0b408c3, 0xc40bc08c3, 0xcc09c0943, 0xd409c0943, 0xfc09c0943, 0xd40ac0943, 0xfc0ac0943, 0xf40d40943, 0xc40a409c3, 0xec0a409c3, 0xfc0a409c3, 0xd40b409c3, 0xec0b409c3, 0xfc0b409c3, 0xcc0c409c3, 0xd40c409c3, 0xec0cc09c3, 0xe40ac0a43, 0xfc0ac0a43, 0xe40c40a43, 0xec0e40a43, 0xd40bc0ac3, 0xe40d40ac3, 0xd40bc0b43, 0xf40d40b43, 0xf40ec0b43, 0xcc0c40bc3, 0xd40c40bc3, 0xe40d40c43, 0xf40e40d43, 0xf40ec0e43, 0x16412c1043, 0x17c12c1043, 0x13c1341043, 0x16c1341043, 0x17c1341043, 0x16c1641043, 0x12410c2, 0x17c13410c3, 0x13c10c2, 0x17410c2, 0x15411c1143, 0x17c11c1143, 0x12c1142, 0x14c1142, 0x1741142, 0x14412411c3, 0x17c12411c3, 0x15413411c3, 0x16c13411c3, 0x17c13411c3, 0x14c14411c3, 0x15414411c3, 0x12c1242, 0x1641441243, 0x16c1242, 0x13c12c2, 0x16415412c3, 0x15413c1343, 0x1741541343, 0x15414413c3, 0x14c13c2, 0x1641541443, 0x16c14c2, 0x1741641543, 0x17416c2, 0x1bc1ac1843, 0x1e41ac1843, 0x1fc1ac1843, 0x1bc1b41843, 0x1ec1b41843, 0x1fc1b41843, 0x1cc1bc1843, 0x1ec1cc1843]
private def coreWords_1 : List Nat := [0x1ec1e41843, 0x1c41a418c3, 0x1dc1a418c3, 0x1fc1a418c3, 0x1bc1b418c3, 0x1f41b418c3, 0x1fc1b418c3, 0x1c41bc18c3, 0x1dc1bc18c3, 0x1f41dc18c3, 0x1cc19c1943, 0x1d419c1943, 0x1fc19c1943, 0x1d41ac1943, 0x1dc1ac1943, 0x1fc1ac1943, 0x1dc1cc1943, 0x1f41d41943, 0x1f41dc1943, 0x1c41a419c3, 0x1ec1a419c3, 0x1fc1a419c3, 0x1d41b419c3, 0x1ec1b419c3, 0x1fc1b419c3, 0x1cc1c419c3, 0x1d41c419c3, 0x1ec1cc19c3, 0x1dc1ac1a43, 0x1e41ac1a43, 0x1fc1ac1a43, 0x1e41c41a43, 0x1ec1dc1a43, 0x1ec1e41a43, 0x1d41bc1ac3, 0x1dc1bc1ac3, 0x1e41d41ac3, 0x1d41bc1b43, 0x1f41d41b43, 0x1f41ec1b43, 0x1cc1c41bc3, 0x1d41c41bc3, 0x1dc1cc1bc3, 0x1e41d41c43, 0x1ec1dc1cc3, 0x1f41e41d43, 0x1f41ec1dc3, 0x1f41ec1e43, 0x27c22c2043, 0x23c2342043, 0x26c2342043, 0x27c2342043, 0x24c23c2043, 0x26c24c2043, 0x26c2642043, 0x24422420c3, 0x25c22420c3, 0x27c22420c3, 0x27423420c3, 0x27c23420c3, 0x24423c20c3, 0x25c23c20c3, 0x27425c20c3, 0x25421c2143, 0x27c21c2143, 0x25422c2143, 0x25c22c2143, 0x27c22c2143, 0x25c24c2143, 0x2742542143, 0x27425c2143, 0x24422421c3, 0x26c22421c3, 0x27c22421c3, 0x25423421c3, 0x26c23421c3, 0x27c23421c3, 0x24c24421c3, 0x25424421c3, 0x26c24c21c3, 0x25c22c2243, 0x27c22c2243, 0x2642442243, 0x26c25c2243, 0x26c2642243, 0x25423c22c3, 0x25c23c22c3, 0x26425422c3, 0x25423c2343, 0x2742542343, 0x27426c2343, 0x24c24423c3, 0x25424423c3, 0x25c24c23c3, 0x2642542443, 0x26c25c24c3, 0x2742642543, 0x27426c25c3, 0x27426c2643, 0x2bc2ac2843, 0x2fc2ac2843, 0x2bc2b42843, 0x2ec2b42843, 0x2fc2b42843, 0x2cc2bc2843, 0x2ec2cc2843, 0x2ec2e42843, 0x2c42a428c3, 0x2fc2a428c3, 0x2bc2b428c3, 0x2f42b428c3, 0x2fc2b428c3, 0x2c42bc28c3, 0x2dc2bc28c3, 0x2f42dc28c3, 0x2cc29c2943, 0x2d429c2943, 0x2fc29c2943, 0x2d42ac2943, 0x2dc2ac2943]
private def coreWords_2 : List Nat := [0x2fc2ac2943, 0x2dc2cc2943, 0x2f42d42943, 0x2f42dc2943, 0x2ec2a429c3, 0x2fc2a429c3, 0x2d42b429c3, 0x2ec2b429c3, 0x2fc2b429c3, 0x2cc2c429c3, 0x2d42c429c3, 0x2ec2cc29c3, 0x2fc2ac2a43, 0x2e42c42a43, 0x2ec2dc2a43, 0x2ec2e42a43, 0x2d42bc2ac3, 0x2dc2bc2ac3, 0x2e42d42ac3, 0x2d42bc2b43, 0x2f42d42b43, 0x2f42ec2b43, 0x2cc2c42bc3, 0x2d42c42bc3, 0x2dc2cc2bc3, 0x2e42d42c43, 0x2ec2dc2cc3, 0x2f42e42d43, 0x2f42ec2dc3, 0x2f42ec2e43, 0x33c32c3043, 0x36432c3043, 0x37c32c3043, 0x33c3343043, 0x36c3343043, 0x37c3343043, 0x34c33c3043, 0x36c34c3043, 0x36c3643043, 0x34432430c3, 0x35c32430c3, 0x37c32430c3, 0x33c33430c3, 0x37433430c3, 0x37c33430c3, 0x34433c30c3, 0x35c33c30c3, 0x37435c30c3, 0x34c31c3143, 0x35431c3143, 0x37c31c3143, 0x35432c3143, 0x35c32c3143, 0x37c32c3143, 0x35c34c3143, 0x3743543143, 0x37435c3143, 0x34432431c3, 0x36c32431c3, 0x37c32431c3, 0x35433431c3, 0x36c33431c3, 0x37c33431c3, 0x34c34431c3, 0x35434431c3, 0x36c34c31c3, 0x35c32c3243, 0x36432c3243, 0x37c32c3243, 0x3643443243, 0x36c35c3243, 0x36c3643243, 0x35433c32c3, 0x35c33c32c3, 0x36435432c3, 0x35433c3343, 0x3743543343, 0x37436c3343, 0x34c34433c3, 0x35434433c3, 0x35c34c33c3, 0x3643543443, 0x36c35c34c3, 0x3743643543, 0x37436c35c3, 0x37436c3643, 0x3bc3ac3843, 0x3e43ac3843, 0x3bc3b43843, 0x3ec3b43843, 0x3cc3bc3843, 0x3ec3e43843, 0x3c43a438c3, 0x3dc3a438c3, 0x3bc3b438c3, 0x3f43b438c3, 0x3fc3b438c3, 0x3c43bc38c3, 0x3dc3bc38c3, 0x3f43dc38c3, 0x3cc39c3943, 0x3d439c3943, 0x3fc39c3943, 0x3d43ac3943, 0x3fc3ac3943, 0x3dc3cc3943, 0x3f43d43943, 0x3f43dc3943, 0x3c43a439c3, 0x3ec3a439c3, 0x3fc3a439c3, 0x3d43b439c3, 0x3ec3b439c3, 0x3fc3b439c3, 0x3cc3c439c3, 0x3d43c439c3, 0x3ec3cc39c3, 0x3dc3ac3a43, 0x3e43ac3a43, 0x3ec3dc3a43]
private def coreWords_3 : List Nat := [0x3ec3e43a43, 0x3d43bc3ac3, 0x3dc3bc3ac3, 0x3e43d43ac3, 0x3d43bc3b43, 0x3f43d43b43, 0x3f43ec3b43, 0x3cc3c43bc3, 0x3d43c43bc3, 0x3dc3cc3bc3, 0x3e43d43c43, 0x3f43e43d43, 0xac08402c0044, 0xb40840340044, 0xbc08403c0044, 0xcc08404c0044, 0xe40840640044, 0xa408c02400c4, 0xb408c03400c4, 0xbc08c03c00c4, 0xc408c04400c4, 0xf408c07400c4, 0x9c09401c0144, 0xac09402c0144, 0xcc09404c0144, 0xd40940540144, 0xf40940740144, 0xa409c02401c4, 0xb409c03401c4, 0xc409c04401c4, 0xcc09c04c01c4, 0xd409c05401c4, 0xac0a402c0244, 0xc40a40440244, 0xe40a40640244, 0xec0a406c0244, 0xbc0ac03c02c4, 0xd40ac05402c4, 0xe40ac06402c4, 0xbc0b403c0344, 0xd40b40540344, 0xec0b406c0344, 0xf40b40740344, 0xc40bc04403c4, 0xcc0bc04c03c4, 0xcc0c404c0444, 0xd40c40540444, 0xe40c40640444, 0xec0cc06c04c4, 0xe40d40640544, 0xf40d40740544, 0xec0e406c0644, 0xf40e40740644, 0x3ac38402c0044, 0x3b43840340044, 0x3bc38403c0044, 0x3cc38404c0044, 0x3e43840640044, 0x3a438c02400c4, 0x3b438c03400c4, 0x3bc38c03c00c4, 0x3c438c04400c4, 0x3f438c07400c4, 0x39c39401c0144, 0x3ac39402c0144, 0x3cc39404c0144, 0x3f43940740144, 0x3a439c02401c4, 0x3b439c03401c4, 0x3c439c04401c4, 0x3ac3a402c0244, 0x3e43a40640244, 0x3ec3a406c0244, 0x3bc3ac03c02c4, 0x3e43ac06402c4, 0x3ec3b406c0344, 0x3c43bc04403c4, 0x3cc3bc04c03c4, 0x3d43bc05403c4, 0x3cc3c404c0444, 0x3e43c40640444, 0x3ec3cc06c04c4, 0x3ec3e406c0644, 0x32c3040ac0844, 0x3343040b40844, 0x33c3040bc0844, 0x34c3040cc0844, 0x3643040e40844, 0x36c3040ec0844, 0x37c3040fc0844, 0x32430c0a408c4, 0x33430c0b408c4, 0x33c30c0bc08c4, 0x34430c0c408c4, 0x37430c0f408c4, 0x37c30c0fc08c4, 0x31c31409c0944, 0x32c3140ac0944, 0x34c3140cc0944, 0x3543140d40944, 0x3743140f40944, 0x37c3140fc0944, 0x32431c0a409c4, 0x33431c0b409c4, 0x34431c0c409c4, 0x34c31c0cc09c4, 0x35431c0d409c4, 0x36c31c0ec09c4, 0x37c31c0fc09c4, 0x32c3240ac0a44, 0x3443240c40a44, 0x3643240e40a44, 0x36c3240ec0a44, 0x37c3240fc0a44, 0x33c32c0bc0ac4, 0x35432c0d40ac4, 0x36432c0e40ac4, 0x37c32c0fc0ac4, 0x33c3340bc0b44, 0x3543340d40b44]
private def coreWords_4 : List Nat := [0x36c3340ec0b44, 0x3743340f40b44, 0x37c3340fc0b44, 0x34433c0c40bc4, 0x34c33c0cc0bc4, 0x35433c0d40bc4, 0x34c3440cc0c44, 0x3543440d40c44, 0x3643440e40c44, 0x36c34c0ec0cc4, 0x3643540e40d44, 0x3743540f40d44, 0x3743640f40e44, 0x37436c0f40ec4, 0x2342041341044, 0x23c20413c1044, 0x24c20414c1044, 0x2642041641044, 0x26c20416c1044, 0x27c20417c1044, 0x24420c14410c4, 0x25c20c10c3, 0x27c20c17c10c4, 0x21c21411c1144, 0x2542141541144, 0x25c2141143, 0x27c21417c1144, 0x22421c12411c4, 0x23421c13411c4, 0x24421c14411c4, 0x24c21c14c11c4, 0x25421c15411c4, 0x26c21c16c11c4, 0x27c21c17c11c4, 0x2442241441244, 0x25c2241243, 0x2642241641244, 0x27c22417c1244, 0x25422c15412c4, 0x25c22c12c3, 0x26422c16412c4, 0x27c22c17c12c4, 0x23c23413c1344, 0x2542341541344, 0x26c23416c1344, 0x2742341741344, 0x27c23417c1344, 0x24423c14413c4, 0x25423c15413c4, 0x25c23c13c3, 0x24c24414c1444, 0x2542441541444, 0x2642441641444, 0x25c24c14c3, 0x2642541641544, 0x2742541741544, 0x26c25c16c3, 0x27425c1743, 0x26c26416c1644, 0x2742641741644, 0x2ac28412c1044, 0x2bc28413c1044, 0x2cc28414c1044, 0x2e42841641044, 0x2ec28416c1044, 0x2fc28417c1044, 0x2c428c14410c4, 0x2dc28c10c3, 0x2fc28c17c10c4, 0x29c29411c1144, 0x2d42941541144, 0x2dc2941143, 0x2fc29417c1144, 0x2c429c14411c4, 0x2d429c15411c4, 0x2ec29c16c11c4, 0x2fc29c17c11c4, 0x2c42a41441244, 0x2dc2a41243, 0x2e42a41641244, 0x2fc2a417c1244, 0x2d42ac15412c4, 0x2dc2ac12c3, 0x2e42ac16412c4, 0x2fc2ac17c12c4, 0x2bc2b413c1344, 0x2d42b41541344, 0x2f42b41741344, 0x2fc2b417c1344, 0x2c42bc14413c4, 0x2d42bc15413c4, 0x2dc2bc13c3, 0x2cc2c414c1444, 0x2d42c41541444, 0x2e42c41641444, 0x2dc2cc14c3, 0x2e42d41641544, 0x2f42d41741544, 0x2ec2dc16c3, 0x2f42dc1743, 0x2ec2e416c1644, 0x2f42e41741644, 0x3bc38413c1044, 0x3ec38416c1044, 0x3fc38417c1044, 0x3b438c13410c4, 0x3c438c14410c4, 0x3dc38c10c3, 0x3fc38c17c10c4, 0x39c39411c1144, 0x3d43941541144, 0x3dc3941143, 0x3fc39417c1144, 0x3c439c14411c4, 0x3d439c15411c4, 0x3ec39c16c11c4, 0x3fc39c17c11c4, 0x3c43a41441244, 0x3dc3a41243, 0x3e43a41641244]
private def coreWords_5 : List Nat := [0x3fc3a417c1244, 0x3d43ac15412c4, 0x3dc3ac12c3, 0x3e43ac16412c4, 0x3fc3ac17c12c4, 0x3bc3b413c1344, 0x3d43b41541344, 0x3ec3b416c1344, 0x3fc3b417c1344, 0x3d43bc15413c4, 0x3dc3bc13c3, 0x3d43c41541444, 0x3e43d41641544, 0x3f43d41741544, 0x3ec3dc16c3, 0x3f43dc1743, 0x3ec3e416c1644, 0x23c2041bc1844, 0x24c2041cc1844, 0x2642041e41844, 0x26c2041ec1844, 0x27c2041fc1844, 0x23c20c1bc18c4, 0x24420c1c418c4, 0x25c20c1dc18c4, 0x27420c1f418c4, 0x27c20c1fc18c4, 0x21c21419c1944, 0x22c2141ac1944, 0x2542141d41944, 0x25c2141dc1944, 0x2742141f41944, 0x27c2141fc1944, 0x24421c1c419c4, 0x24c21c1cc19c4, 0x25421c1d419c4, 0x26c21c1ec19c4, 0x27c21c1fc19c4, 0x2442241c41a44, 0x25c2241dc1a44, 0x2642241e41a44, 0x26c2241ec1a44, 0x27c2241fc1a44, 0x23c22c1bc1ac4, 0x25422c1d41ac4, 0x25c22c1dc1ac4, 0x26422c1e41ac4, 0x27c22c1fc1ac4, 0x23c2341bc1b44, 0x2542341d41b44, 0x26c2341ec1b44, 0x2742341f41b44, 0x27c2341fc1b44, 0x24423c1c41bc4, 0x24c23c1cc1bc4, 0x25423c1d41bc4, 0x25c23c1dc1bc4, 0x24c2441cc1c44, 0x2542441d41c44, 0x2642441e41c44, 0x25c24c1dc1cc4, 0x26c24c1ec1cc4, 0x2642541e41d44, 0x2742541f41d44, 0x26c25c1ec1dc4, 0x27425c1f41dc4, 0x26c2641ec1e44, 0x2742641f41e44, 0x27426c1f41ec4, 0x2bc2841bc1844, 0x2ec2841ec1844, 0x2fc2841fc1844, 0x2c428c1c418c4, 0x2f428c1f418c4, 0x2fc28c1fc18c4, 0x2f42941f41944, 0x2fc2941fc1944, 0x2c429c1c419c4, 0x2d429c1d419c4, 0x2ec29c1ec19c4, 0x2fc29c1fc19c4, 0x2ec2a41ec1a44, 0x2fc2a41fc1a44, 0x2d42ac1d41ac4, 0x2dc2ac1dc1ac4, 0x2e42ac1e41ac4, 0x2fc2ac1fc1ac4, 0x2d42b41d41b44, 0x2ec2b41ec1b44, 0x2fc2b41fc1b44, 0x2c42bc1c41bc4, 0x2cc2bc1cc1bc4, 0x2d42bc1d41bc4, 0x2dc2bc1dc1bc4, 0x2cc2c41cc1c44, 0x2d42c41d41c44, 0x2e42c41e41c44, 0x2dc2cc1dc1cc4, 0x2ec2cc1ec1cc4, 0x2f42d41f41d44, 0x2ec2dc1ec1dc4, 0x2f42dc1f41dc4, 0x2ec2e41ec1e44, 0x2f42e41f41e44, 0x2f42ec1f41ec4, 0x3c438c1c418c4, 0x3f438c1f418c4, 0x3fc38c1fc18c4, 0x3cc3941cc1944, 0x3d43941d41944, 0x3f43941f41944, 0x3fc3941fc1944, 0x3a439c1a419c4, 0x3c439c1c419c4, 0x3cc39c1cc19c4, 0x3dc3a41dc1a44, 0x3bc3ac1bc1ac4, 0x3d43ac1d41ac4, 0x3fc3ac1fc1ac4, 0x3bc3b41bc1b44]
private def coreWords_6 : List Nat := [0x3ec3b41ec1b44, 0x3fc3b41fc1b44, 0x3e43c41e41c44, 0x3dc3cc1dc1cc4, 0x3ec3cc1ec1cc4, 0x3f43dc1f41dc4, 0x3f43ec1f41ec4, 0x33c30423c2044, 0x34c30424c2044, 0x3643042642044, 0x36c30426c2044, 0x37c30427c2044, 0x32430c22420c4, 0x33c30c23c20c4, 0x34430c24420c4, 0x35c30c25c20c4, 0x37430c27420c4, 0x37c30c27c20c4, 0x31c31421c2144, 0x32c31422c2144, 0x34c31424c2144, 0x3543142542144, 0x3743142742144, 0x37c31427c2144, 0x32431c22421c4, 0x34431c24421c4, 0x34c31c24c21c4, 0x35431c25421c4, 0x36c31c26c21c4, 0x37c31c27c21c4, 0x3443242442244, 0x35c32425c2244, 0x3643242642244, 0x36c32426c2244, 0x37c32427c2244, 0x33c32c23c22c4, 0x35432c25422c4, 0x35c32c25c22c4, 0x36432c26422c4, 0x37c32c27c22c4, 0x33c33423c2344, 0x3543342542344, 0x36c33426c2344, 0x3743342742344, 0x37c33427c2344, 0x34433c24423c4, 0x34c33c24c23c4, 0x35433c25423c4, 0x35c33c25c23c4, 0x34c34424c2444, 0x3543442542444, 0x3643442642444, 0x35c34c25c24c4, 0x36c34c26c24c4, 0x3643542642544, 0x3743542742544, 0x36c35c26c25c4, 0x37435c27425c4, 0x36c36426c2644, 0x3743642742644, 0x37436c27426c4, 0x34c3042cc2844, 0x3643042e42844, 0x36c3042ec2844, 0x37c3042fc2844, 0x33430c2b428c4, 0x33c30c2bc28c4, 0x34430c2c428c4, 0x35c30c2dc28c4, 0x37430c2f428c4, 0x37c30c2fc28c4, 0x3543142d42944, 0x3743142f42944, 0x37c3142fc2944, 0x34431c2c429c4, 0x34c31c2cc29c4, 0x35431c2d429c4, 0x36c31c2ec29c4, 0x37c31c2fc29c4, 0x3443242c42a44, 0x35c3242dc2a44, 0x3643242e42a44, 0x36c3242ec2a44, 0x37c3242fc2a44, 0x35432c2d42ac4, 0x35c32c2dc2ac4, 0x36432c2e42ac4, 0x37c32c2fc2ac4, 0x33c3342bc2b44, 0x3543342d42b44, 0x36c3342ec2b44, 0x3743342f42b44, 0x37c3342fc2b44, 0x34433c2c42bc4, 0x34c33c2cc2bc4, 0x35433c2d42bc4, 0x35c33c2dc2bc4, 0x34c3442cc2c44, 0x3543442d42c44, 0x3643442e42c44, 0x35c34c2dc2cc4, 0x36c34c2ec2cc4, 0x3643542e42d44, 0x3743542f42d44, 0x36c35c2ec2dc4, 0x37435c2f42dc4, 0x36c3642ec2e44, 0x3743642f42e44, 0x37436c2f42ec4, 0x3bc38433c3044, 0x3e43843643044, 0x3fc38437c3044, 0x3b439c33431c4, 0x1101081000100080006, 0x1181081000180080006, 0x1501081000500080006, 0x1201101000200100006, 0x1401101000400100006, 0x1701181000700180006, 0x1501201000500200006]
private def coreWords_7 : List Nat := [0x1701201000700200006, 0x1701401000700400006, 0x1601101080600100086, 0x1681101080680100086, 0x1281181080280180086, 0x1601181080600180086, 0x1481281080480280086, 0x1681281080680280086, 0x1501481080500480086, 0x1601481080600480086, 0x1681501080680500086, 0x1301201100300200106, 0x1381201100380200106, 0x1401301100400300106, 0x1601301100600300106, 0x1601381100600380106, 0x1681381100680380106, 0x1681401100680400106, 0x1701281180700280186, 0x1601381180600380186, 0x1701381180700380186, 0x1481301200480300206, 0x1701381200700380206, 0x1501481200500480206, 0x1701481200700480206, 0x1401301280400300286, 0x1481301280480300286, 0x1681401280680400286, 0x1701401280700400286, 0x1701481280700480286, 0x1601481300600480306, 0x1781601380780600386, 0x1781681380780680386, 0x1781701380780700386, 0x1781681400780680406, 0x1781701400780700406, 0x1781501480780500486, 0x1781601480780600486, 0x1781701480780700486, 0x1781681500780680506, 0x1901881800100080006, 0x1981881800180080006, 0x1d01881800500080006, 0x1a01901800200100006, 0x1c01901800400100006, 0x1d81981800180005, 0x1f01981800700180006, 0x1d01a01800500200006, 0x1f01a01800700200006, 0x1d81c01800400005, 0x1f01c01800700400006, 0x1d81d01800500005, 0x1e01901880600100086, 0x1e81901880680100086, 0x1a81981880280180086, 0x1e01981880600180086, 0x1c81a81880480280086, 0x1e81a81880680280086, 0x1d01c81880500480086, 0x1e01c81880600480086, 0x1e81d01880680500086, 0x1b01a01900300200106, 0x1b81a01900380200106, 0x1c01b01900400300106, 0x1e01b01900600300106, 0x1e01b81900600380106, 0x1e81b81900680380106, 0x1e81c01900680400106, 0x1f01a81980700280186, 0x1e01b81980600380186, 0x1f01b81980700380186, 0x1e01d81980600185, 0x1c81b01a00480300206, 0x1f01b81a00700380206, 0x1d01c81a00500480206, 0x1f01c81a00700480206, 0x1c01b01a80400300286, 0x1c81b01a80480300286, 0x1e81c01a80680400286, 0x1f01c01a80700400286, 0x1f01c81a80700480286, 0x1d81c01b00400305, 0x1e01c81b00600480306, 0x1e01d81b00600305, 0x1f81e01b80780600386, 0x1f81e81b80780680386, 0x1f81d81c00780405, 0x1f81e81c00780680406, 0x1f81d01c80780500486, 0x1f81e01c80780600486, 0x1f81f01c80780700486, 0x1f81d81d00780505, 0x1f81e81d00780680506, 0x1f81e01d80780605, 0x2102082000100080006, 0x2182082000180080006, 0x2502082000500080006, 0x2582182000180005, 0x2702182000700180006, 0x2502202000500200006, 0x2702202000700200006, 0x2582402000400005, 0x2702402000700400006, 0x2582502000500005, 0x2602102080600100086, 0x2682102080680100086, 0x2282182080280180086, 0x2602182080600180086, 0x2482282080480280086, 0x2682282080680280086, 0x2502482080500480086, 0x2602482080600480086, 0x2682502080680500086, 0x2402302100400300106, 0x2602302100600300106, 0x2602382100600380106, 0x2682382100680380106, 0x2682402100680400106, 0x2702282180700280186, 0x2602382180600380186]
private def coreWords_8 : List Nat := [0x2702382180700380186, 0x2602582180600185, 0x2482302200480300206, 0x2702382200700380206, 0x2502482200500480206, 0x2702482200700480206, 0x2402302280400300286, 0x2482302280480300286, 0x2682402280680400286, 0x2702402280700400286, 0x2702482280700480286, 0x2582402300400305, 0x2602482300600480306, 0x2602582300600305, 0x2782602380780600386, 0x2782682380780680386, 0x2782702380780700386, 0x2782582400780405, 0x2782682400780680406, 0x2782702400780700406, 0x2782502480780500486, 0x2782602480780600486, 0x2782702480780700486, 0x2782582500780505, 0x2782682500780680506, 0x2782602580780605, 0x2902882800100080006, 0x2982882800180080006, 0x2d02882800500080006, 0x2c02902800400100006, 0x2d82982800180005, 0x2f02982800700180006, 0x2d02a02800500200006, 0x2f02a02800700200006, 0x2d82c02800400005, 0x2f02c02800700400006, 0x2d82d02800500005, 0x2e02902880600100086, 0x2e82902880680100086, 0x2a82982880280180086, 0x2e02982880600180086, 0x2c82a82880480280086, 0x2e82a82880680280086, 0x2d02c82880500480086, 0x2e02c82880600480086, 0x2e82d02880680500086, 0x2b02a02900300200106, 0x2c02b02900400300106, 0x2e02b02900600300106, 0x2e82b82900680380106, 0x2e82c02900680400106, 0x2f02a82980700280186, 0x2e02b82980600380186, 0x2f02b82980700380186, 0x2e02d82980600185, 0x2c82b02a00480300206, 0x2f02b82a00700380206, 0x2d02c82a00500480206, 0x2f02c82a00700480206, 0x2c02b02a80400300286, 0x2c82b02a80480300286, 0x2e82c02a80680400286, 0x2f02c02a80700400286, 0x2f02c82a80700480286, 0x2d82c02b00400305, 0x2e02c82b00600480306, 0x2e02d82b00600305, 0x2f82e02b80780600386, 0x2f82e82b80780680386, 0x2f82d82c00780405, 0x2f82e82c00780680406, 0x2f82f02c00780700406, 0x2f82d02c80780500486, 0x2f82e02c80780600486, 0x2f82d82d00780505, 0x2f82e82d00780680506, 0x2f82e02d80780605, 0x3183083000180080006, 0x3503083000500080006, 0x3203103000200100006, 0x3403103000400100006, 0x3583183000180005, 0x3703183000700180006, 0x3503203000500200006, 0x3703203000700200006, 0x3583403000400005, 0x3703403000700400006, 0x3583503000500005, 0x3603103080600100086, 0x3683103080680100086, 0x3283183080280180086, 0x3603183080600180086, 0x3683283080680280086, 0x3503483080500480086, 0x3603483080600480086, 0x3683503080680500086, 0x3303203100300200106, 0x3383203100380200106, 0x3403303100400300106, 0x3603303100600300106, 0x3603383100600380106, 0x3683383100680380106, 0x3683403100680400106, 0x3703283180700280186, 0x3603383180600380186, 0x3703383180700380186, 0x3603583180600185, 0x3703383200700380206, 0x3503483200500480206, 0x3703483200700480206, 0x3403303280400300286, 0x3483303280480300286, 0x3683403280680400286, 0x3703403280700400286, 0x3703483280700480286, 0x3583403300400305, 0x3603483300600480306, 0x3603583300600305, 0x3783603380780600386, 0x3783683380780680386]
private def coreWords_9 : List Nat := [0x3783703380780700386, 0x3783583400780405, 0x3783683400780680406, 0x3783703400780700406, 0x3783503480780500486, 0x3783603480780600486, 0x3783703480780700486, 0x3783583500780505, 0x3783683500780680506, 0x3783603580780605, 0x1101081000900880806, 0x1181081000980880806, 0x1501081000d00880806, 0x1201101000a00900806, 0x1401101000c00900806, 0x1701181000f00980806, 0x1501201000d00a00806, 0x1701201000f00a00806, 0x1701401000f00c00806, 0x1601101080e00900886, 0x1681101080e80900886, 0x1281181080a80980886, 0x1601181080e00980886, 0x1481281080c80a80886, 0x1681281080e80a80886, 0x1501481080d00c80886, 0x1601481080e00c80886, 0x1681501080e80d00886, 0x1301201100b00a00906, 0x1381201100b80a00906, 0x1401301100c00b00906, 0x1601301100e00b00906, 0x1601381100e00b80906, 0x1681381100e80b80906, 0x1681401100e80c00906, 0x1701281180f00a80986, 0x1601381180e00b80986, 0x1701381180f00b80986, 0x1481301200c80b00a06, 0x1701381200f00b80a06, 0x1501481200d00c80a06, 0x1701481200f00c80a06, 0x1401301280c00b00a86, 0x1481301280c80b00a86, 0x1681401280e80c00a86, 0x1701401280f00c00a86, 0x1701481280f00c80a86, 0x1601481300e00c80b06, 0x1781601380f80e00b86, 0x1781681380f80e80b86, 0x1781701380f80f00b86, 0x1781681400f80e80c06, 0x1781701400f80f00c06, 0x1781501480f80d00c86, 0x1781601480f80e00c86, 0x1781701480f80f00c86, 0x1781681500f80e80d06, 0x1901881800900880806, 0x1981881800980880806, 0x1d01881800d00880806, 0x1a01901800a00900806, 0x1c01901800c00900806, 0x1d81981800980805, 0x1f01981800f00980806, 0x1d01a01800d00a00806, 0x1f01a01800f00a00806, 0x1d81c01800c00805, 0x1d81d01800d00805, 0x1e01901880e00900886, 0x1e81901880e80900886, 0x1a81981880a80980886, 0x1e01981880e00980886, 0x1c81a81880c80a80886, 0x1e81a81880e80a80886, 0x1d01c81880d00c80886, 0x1e01c81880e00c80886, 0x1e81d01880e80d00886, 0x1b01a01900b00a00906, 0x1b81a01900b80a00906, 0x1c01b01900c00b00906, 0x1e01b01900e00b00906, 0x1e01b81900e00b80906, 0x1e81b81900e80b80906, 0x1e81c01900e80c00906, 0x1f01a81980f00a80986, 0x1e01b81980e00b80986, 0x1e01d81980e00985, 0x1c81b01a00c80b00a06, 0x1d01c81a00d00c80a06, 0x1f01c81a00f00c80a06, 0x1c01b01a80c00b00a86, 0x1c81b01a80c80b00a86, 0x1e81c01a80e80c00a86, 0x1f01c01a80f00c00a86, 0x1f01c81a80f00c80a86, 0x1d81c01b00c00b05, 0x1e01c81b00e00c80b06, 0x1e01d81b00e00b05, 0x1f81e81b80f80e80b86, 0x1f81d81c00f80c05, 0x1f81d81d00f80d05, 0x1f81e01d80f80e05, 0x2102082000900880806, 0x2182082000980880806, 0x2502082000d00880806, 0x2202102000a00900806, 0x2402102000c00900806, 0x2582182000980805, 0x2702182000f00980806, 0x2502202000d00a00806, 0x2702202000f00a00806, 0x2582402000c00805, 0x2702402000f00c00806, 0x2582502000d00805, 0x2602102080e00900886, 0x2682102080e80900886, 0x2282182080a80980886, 0x2602182080e00980886, 0x2482282080c80a80886, 0x2682282080e80a80886]
private def coreWords_10 : List Nat := [0x2502482080d00c80886, 0x2602482080e00c80886, 0x2682502080e80d00886, 0x2302202100b00a00906, 0x2382202100b80a00906, 0x2402302100c00b00906, 0x2602302100e00b00906, 0x2602382100e00b80906, 0x2682382100e80b80906, 0x2682402100e80c00906, 0x2702282180f00a80986, 0x2602382180e00b80986, 0x2702382180f00b80986, 0x2602582180e00985, 0x2482302200c80b00a06, 0x2702382200f00b80a06, 0x2502482200d00c80a06, 0x2402302280c00b00a86, 0x2482302280c80b00a86, 0x2682402280e80c00a86, 0x2702402280f00c00a86, 0x2702482280f00c80a86, 0x2582402300c00b05, 0x2602482300e00c80b06, 0x2602582300e00b05, 0x2782602380f80e00b86, 0x2782682380f80e80b86, 0x2782582400f80c05, 0x2782682400f80e80c06, 0x2782502480f80d00c86, 0x2782602480f80e00c86, 0x2782582500f80d05, 0x2782682500f80e80d06, 0x2782602580f80e05, 0x2902882800900880806, 0x2982882800980880806, 0x2d02882800d00880806, 0x2a02902800a00900806, 0x2c02902800c00900806, 0x2d82982800980805, 0x2f02982800f00980806, 0x2d02a02800d00a00806, 0x2f02a02800f00a00806, 0x2d82c02800c00805, 0x2f02c02800f00c00806, 0x2d82d02800d00805, 0x2e02902880e00900886, 0x2e82902880e80900886, 0x2a82982880a80980886, 0x2e02982880e00980886, 0x2c82a82880c80a80886, 0x2e82a82880e80a80886, 0x2e82d02880e80d00886, 0x2b02a02900b00a00906, 0x2b82a02900b80a00906, 0x2c02b02900c00b00906, 0x2e02b02900e00b00906, 0x2e02b82900e00b80906, 0x2e82b82900e80b80906, 0x2e82c02900e80c00906, 0x2f02a82980f00a80986, 0x2e02b82980e00b80986, 0x2e02d82980e00985, 0x2c82b02a00c80b00a06, 0x2d02c82a00d00c80a06, 0x2c02b02a80c00b00a86, 0x2c82b02a80c80b00a86, 0x2e82c02a80e80c00a86, 0x2f02c82a80f00c80a86, 0x2d82c02b00c00b05, 0x2e02c82b00e00c80b06, 0x2e02d82b00e00b05, 0x2f82e02d80f80e05, 0x3903883800900880806, 0x3a03903800a00900806, 0x3c03903800c00900806, 0x3d83983800980805, 0x3f03983800f00980806, 0x3d03a03800d00a00806, 0x3f03a03800f00a00806, 0x3d83c03800c00805, 0x3d83d03800d00805, 0x3e83903880e80900886, 0x3c83a83880c80a80886, 0x3d03c83880d00c80886, 0x3e03b83900e00b80906, 0x3e03b83980e00b80986, 0x3e03d83980e00985, 0x3c83b03a00c80b00a06, 0x3f03b83a00f00b80a06, 0x3d03c83a00d00c80a06, 0x3c83b03a80c80b00a86, 0x3d83c03b00c00b05, 0x3e03c83b00e00c80b06, 0x3e03d83b00e00b05, 0x3f83e03b80f80e00b86, 0x3f83e83b80f80e80b86, 0x3f83f03b80f80f00b86, 0x3f83d83c00f80c05, 0x3f83e83c00f80e80c06, 0x3f83f03c00f80f00c06, 0x3f83d03c80f80d00c86, 0x3f83e03c80f80e00c86, 0x3f83d83d00f80d05, 0x3f83e83d00f80e80d06, 0x3f83e03d80f80e05, 0x1901881801101081006, 0x1981881801181081006, 0x1d01881801501081006, 0x1a01901801201101006, 0x1c01901801401101006, 0x1f01981801701181006, 0x1d01a01801501201006, 0x1f01a01801701201006, 0x1f01c01801701401006, 0x1e01901881601101086, 0x1e81901881681101086, 0x1a81981881281181086, 0x1e01981881601181086, 0x1c81a81881481281086]
private def coreWords_11 : List Nat := [0x1e81a81881681281086, 0x1d01c81881501481086, 0x1e01c81881601481086, 0x1e81d01881681501086, 0x1b01a01901301201106, 0x1b81a01901381201106, 0x1c01b01901401301106, 0x1e01b01901601301106, 0x1e01b81901601381106, 0x1e81b81901681381106, 0x1e81c01901681401106, 0x1f01a81981701281186, 0x1e01b81981601381186, 0x1f01b81981701381186, 0x1c81b01a01481301206, 0x1f01b81a01701381206, 0x1d01c81a01501481206, 0x1f01c81a01701481206, 0x1c01b01a81401301286, 0x1c81b01a81481301286, 0x1e81c01a81681401286, 0x1f01c01a81701401286, 0x1f01c81a81701481286, 0x1e01c81b01601481306, 0x1f81e01b81781601386, 0x1f81f01b81781701386, 0x1f81e81c01781681406, 0x1f81f01c01781701406, 0x1f81d01c81781501486, 0x1f81e01c81781601486, 0x1f81f01c81781701486, 0x1f81e81d01781681506, 0x3103083001101081006, 0x3183083001181081006, 0x3503083001501081006, 0x3203103001201101006, 0x3403103001401101006, 0x3703183001701181006, 0x3503203001501201006, 0x3703203001701201006, 0x3703403001701401006, 0x3603103081601101086, 0x3683103081681101086, 0x3283183081281181086, 0x3603183081601181086, 0x3483283081481281086, 0x3683283081681281086, 0x3503483081501481086, 0x3603483081601481086, 0x3683503081681501086, 0x3303203101301201106, 0x3383203101381201106, 0x3403303101401301106, 0x3603303101601301106, 0x3603383101601381106, 0x3683383101681381106, 0x3683403101681401106, 0x3703283181701281186, 0x3603383181601381186, 0x3703383181701381186, 0x3483303201481301206, 0x3703383201701381206, 0x3503483201501481206, 0x3703483201701481206, 0x3403303281401301286, 0x3483303281481301286, 0x3683403281681401286, 0x3703403281701401286, 0x3703483281701481286, 0x3603483301601481306, 0x3783603381781601386, 0x3783683381781681386, 0x3783683401781681406, 0x3783703401781701406, 0x3783503481781501486, 0x3783603481781601486, 0x3783703481781701486, 0x3783683501781681506, 0x3103083001901881806, 0x3183083001981881806, 0x3503083001d01881806, 0x3203103001a01901806, 0x3403103001c01901806, 0x3583183001d81981806, 0x3703183001f01981806, 0x3503203001d01a01806, 0x3703203001f01a01806, 0x3583403001d81c01806, 0x3703403001f01c01806, 0x3583503001d81d01806, 0x3603103081e01901886, 0x3683103081e81901886, 0x3283183081a81981886, 0x3603183081e01981886, 0x3483283081c81a81886, 0x3683283081e81a81886, 0x3503483081d01c81886, 0x3603483081e01c81886, 0x3683503081e81d01886, 0x3303203101b01a01906, 0x3383203101b81a01906, 0x3403303101c01b01906, 0x3603303101e01b01906, 0x3603383101e01b81906, 0x3683383101e81b81906, 0x3683403101e81c01906, 0x3703283181f01a81986, 0x3603383181e01b81986, 0x3703383181f01b81986, 0x3603583181e01d81986, 0x3483303201c81b01a06, 0x3703383201f01b81a06, 0x3503483201d01c81a06, 0x3703483201f01c81a06, 0x3403303281c01b01a86, 0x3483303281c81b01a86, 0x3683403281e81c01a86, 0x3703403281f01c01a86, 0x3583403301d81c01b06, 0x3603483301e01c81b06]
private def coreWords_12 : List Nat := [0x3603583301e01d81b06, 0x2902882802102082006, 0x2982882802182082006, 0x2d02882802502082006, 0x2a02902802202102006, 0x2c02902802402102006, 0x2f02982802702182006, 0x2d02a02802502202006, 0x2f02a02802702202006, 0x2f02c02802702402006, 0x2e02902882602102086, 0x2e82902882682102086, 0x2a82982882282182086, 0x2e02982882602182086, 0x2c82a82882482282086, 0x2e82a82882682282086, 0x2d02c82882502482086, 0x2e02c82882602482086, 0x2e82d02882682502086, 0x2b02a02902302202106, 0x2b82a02902382202106, 0x2c02b02902402302106, 0x2e02b02902602302106, 0x2e02b82902602382106, 0x2e82b82902682382106, 0x2e82c02902682402106, 0x2f02a82982702282186, 0x2e02b82982602382186, 0x2f02b82982702382186, 0x2c82b02a02482302206, 0x2f02b82a02702382206, 0x2d02c82a02502482206, 0x2f02c82a02702482206, 0x2c02b02a82402302286, 0x2c82b02a82482302286, 0x2e82c02a82682402286, 0x2f02c02a82702402286, 0x2f02c82a82702482286, 0x2d82c02b02582402306, 0x2e02c82b02602482306, 0x2e02d82b02602582306, 0x2f82e02b82782602386, 0x2f82d02c82782502486, 0x2f82e02c82782602486, 0x2f82f02c82782702486, 0x3983883802182082006, 0x3a03903802202102006, 0x3c03903802402102006, 0x3d83983802582182006, 0x3f03983802702182006, 0x3f03a03802702202006, 0x3d83c03802582402006, 0x3f03c03802702402006, 0x3e03903882602102086, 0x3e83903882682102086, 0x3a83983882282182086, 0x3c83a83882482282086, 0x3e83a83882682282086, 0x3e83d03882682502086, 0x3b03a03902302202106, 0x3b83a03902382202106, 0x3c03b03902402302106, 0x3e03b03902602302106, 0x3e03b83902602382106, 0x3e83b83902682382106, 0x3e83c03902682402106, 0x3f03a83982702282186, 0x3f03b83982702382186, 0x3f03b83a02702382206, 0x3f03c83a02702482206, 0x3c83b03a82482302286, 0x3e83c03a82682402286, 0x3f03c03a82702402286, 0x3f03c83a82702482286, 0x3d83c03b02582402306, 0x3f83e03b82782602386, 0x3f83e83b82782682386, 0x3f83e03d82782602586, 0x3983883802982882806, 0x3a03903802a02902806, 0x3d83983802d82982806, 0x3d03a03802d02a02806, 0x3d83c03802d82c02806, 0x3d83d03802d82d02806, 0x3e83903882e82902886, 0x3e03983882e02982886, 0x3e83a83882e82a82886, 0x3e83d03882e82d02886, 0x3b03a03902b02a02906, 0x3b83a03902b82a02906, 0x3e83b83902e82b82906, 0x3e83c03902e82c02906, 0x3f03b83982f02b82986, 0x3e03d83982e02d82986, 0x3c83b03a02c82b02a06, 0x3f03b83a02f02b82a06, 0x3d03c83a02d02c82a06, 0x3f03c83a02f02c82a06, 0x3c03b03a82c02b02a86, 0x3c83b03a82c82b02a86, 0x3f03c83a82f02c82a86, 0x3d83c03b02d82c02b06, 0x3e03d83b02e02d82b06, 0x1881801081000080006, 0x1901801101000100006, 0x1981801181000180006, 0x1a01801201000200006, 0x1c01801401000400006, 0x1d01801501000500006, 0x1f01801701000700006, 0x1901881101080100086, 0x1981881181080180086, 0x1a81881281080280086, 0x1c81881481080480086, 0x1d01881501080500086, 0x1e01881601080600086, 0x1e81881681080680086, 0x1a01901201100200106, 0x1b01901301100300106, 0x1b81901381100380106]
private def coreWords_13 : List Nat := [0x1c01901401100400106, 0x1e01901601100600106, 0x1e81901681100680106, 0x1a81981281180280186, 0x1b81981381180380186, 0x1e01981601180600186, 0x1f01981701180700186, 0x1b01a01301200300206, 0x1b81a01381200380206, 0x1c81a01481200480206, 0x1d01a01501200500206, 0x1f01a01701200700206, 0x1b01a81301280300286, 0x1c01a81401280400286, 0x1c81a81481280480286, 0x1e81a81681280680286, 0x1f01a81701280700286, 0x1c01b01401300400306, 0x1c81b01481300480306, 0x1e01b01601300600306, 0x1e01b81601380600386, 0x1e81b81681380680386, 0x1f01b81701380700386, 0x1f81b81781380780386, 0x1e81c01681400680406, 0x1f01c01701400700406, 0x1d01c81501480500486, 0x1e01c81601480600486, 0x1f01c81701480700486, 0x1f81c81781480780486, 0x1e81d01681500680506, 0x1f81d01781500780506, 0x1f81e01781600780606, 0x1f81e81781680780686, 0x1f81f01781700780706, 0x3083001081000080006, 0x3103001101000100006, 0x3183001181000180006, 0x3203001201000200006, 0x3503001501000500006, 0x3703001701000700006, 0x3183081181080180086, 0x3283081281080280086, 0x3483081481080480086, 0x3503081501080500086, 0x3603081601080600086, 0x3683081681080680086, 0x3203101201100200106, 0x3303101301100300106, 0x3383101381100380106, 0x3403101401100400106, 0x3603101601100600106, 0x3683101681100680106, 0x3283181281180280186, 0x3383181381180380186, 0x3603181601180600186, 0x3703181701180700186, 0x3303201301200300206, 0x3383201381200380206, 0x3503201501200500206, 0x3703201701200700206, 0x3303281301280300286, 0x3483281481280480286, 0x3683281681280680286, 0x3703281701280700286, 0x3403301401300400306, 0x3483301481300480306, 0x3603301601300600306, 0x3603381601380600386, 0x3683381681380680386, 0x3703381701380700386, 0x3783381781380780386, 0x3683401681400680406, 0x3703401701400700406, 0x3783401781400780406, 0x3503481501480500486, 0x3603481601480600486, 0x3703481701480700486, 0x3783481781480780486, 0x3683501681500680506, 0x3783501781500780506, 0x3783601781600780606, 0x3783681781680780686, 0x3783701781700780706, 0x3083001881800080006, 0x3103001901800100006, 0x3183001981800180006, 0x3203001a01800200006, 0x3503001d01800500006, 0x3583001d81800005, 0x3703001f01800700006, 0x3183081981880180086, 0x3283081a81880280086, 0x3503081d01880500086, 0x3603081e01880600086, 0x3683081e81880680086, 0x3203101a01900200106, 0x3303101b01900300106, 0x3383101b81900380106, 0x3403101c01900400106, 0x3603101e01900600106, 0x3683101e81900680106, 0x3283181a81980280186, 0x3383181b81980380186, 0x3583181d81980185, 0x3603181e01980600186, 0x3703181f01980700186, 0x3303201b01a00300206, 0x3383201b81a00380206, 0x3483201c81a00480206, 0x3503201d01a00500206, 0x3703201f01a00700206, 0x3303281b01a80300286, 0x3403281c01a80400286, 0x3483281c81a80480286, 0x3683281e81a80680286, 0x3703281f01a80700286, 0x3403301c01b00400306, 0x3483301c81b00480306, 0x3583301d81b00305]
private def coreWords_14 : List Nat := [0x3603301e01b00600306, 0x3603381e01b80600386, 0x3683381e81b80680386, 0x3703381f01b80700386, 0x3583401d81c00405, 0x3683401e81c00680406, 0x3703401f01c00700406, 0x3503481d01c80500486, 0x3603481e01c80600486, 0x3703481f01c80700486, 0x3583501d81d00505, 0x3683501e81d00680506, 0x3603581e01d80605, 0x2882802082000080006, 0x2902802102000100006, 0x2982802182000180006, 0x2a02802202000200006, 0x2c02802402000400006, 0x2d02802502000500006, 0x2d82802582000005, 0x2f02802702000700006, 0x2902882102080100086, 0x2982882182080180086, 0x2a82882282080280086, 0x2c82882482080480086, 0x2d02882502080500086, 0x2e02882602080600086, 0x2e82882682080680086, 0x2a02902202100200106, 0x2b02902302100300106, 0x2b82902382100380106, 0x2c02902402100400106, 0x2e82902682100680106, 0x2a82982282180280186, 0x2b82982382180380186, 0x2d82982582180185, 0x2e02982602180600186, 0x2f02982702180700186, 0x2b02a02302200300206, 0x2b82a02382200380206, 0x2d02a02502200500206, 0x2f02a02702200700206, 0x2b02a82302280300286, 0x2c02a82402280400286, 0x2c82a82482280480286, 0x2e82a82682280680286, 0x2f02a82702280700286, 0x2c82b02482300480306, 0x2d82b02582300305, 0x2e02b02602300600306, 0x2e02b82602380600386, 0x2e82b82682380680386, 0x2f02b82702380700386, 0x2f82b82782380780386, 0x2d82c02582400405, 0x2e82c02682400680406, 0x2f02c02702400700406, 0x2f82c02782400780406, 0x2d02c82502480500486, 0x2e02c82602480600486, 0x2f02c82702480700486, 0x2f82c82782480780486, 0x2d82d02582500505, 0x2e82d02682500680506, 0x2f82d02782500780506, 0x2e02d82602580605, 0x2f82d82782580785, 0x2f82e02782600780606, 0x2f82e82782680780686, 0x2f82f02782700780706, 0x1881801081000880806, 0x1901801101000900806, 0x1981801181000980806, 0x1a01801201000a00806, 0x1c01801401000c00806, 0x1d01801501000d00806, 0x1f01801701000f00806, 0x1901881101080900886, 0x1981881181080980886, 0x1a81881281080a80886, 0x1c81881481080c80886, 0x1d01881501080d00886, 0x1e01881601080e00886, 0x1e81881681080e80886, 0x1a01901201100a00906, 0x1b01901301100b00906, 0x1b81901381100b80906, 0x1c01901401100c00906, 0x1e01901601100e00906, 0x1e81901681100e80906, 0x1a81981281180a80986, 0x1b81981381180b80986, 0x1e01981601180e00986, 0x1b01a01301200b00a06, 0x1b81a01381200b80a06, 0x1c81a01481200c80a06, 0x1d01a01501200d00a06, 0x1f01a01701200f00a06, 0x1b01a81301280b00a86, 0x1c01a81401280c00a86, 0x1c81a81481280c80a86, 0x1e81a81681280e80a86, 0x1f01a81701280f00a86, 0x1c01b01401300c00b06, 0x1c81b01481300c80b06, 0x1e81b81681380e80b86, 0x1e81c01681400e80c06, 0x1f01c01701400f00c06, 0x1d01c81501480d00c86, 0x1e01c81601480e00c86, 0x1f01c81701480f00c86, 0x1e81d01681500e80d06, 0x1f81e81781680f80e86, 0x2882802082000880806, 0x2902802102000900806, 0x2982802182000980806, 0x2a02802202000a00806, 0x2d02802502000d00806, 0x2d82802582000805, 0x2f02802702000f00806]
private def coreWords_15 : List Nat := [0x2902882102080900886, 0x2982882182080980886, 0x2a82882282080a80886, 0x2a02902202100a00906, 0x2b02902302100b00906, 0x2b82902382100b80906, 0x2c02902402100c00906, 0x2e82902682100e80906, 0x2a82982282180a80986, 0x2b82982382180b80986, 0x2d82982582180985, 0x2e02982602180e00986, 0x2f02982702180f00986, 0x2b02a02302200b00a06, 0x2b82a02382200b80a06, 0x2d02a02502200d00a06, 0x2f02a02702200f00a06, 0x2b02a82302280b00a86, 0x2c02a82402280c00a86, 0x2c82a82482280c80a86, 0x2e82a82682280e80a86, 0x2f02a82702280f00a86, 0x2c82b02482300c80b06, 0x2d82b02582300b05, 0x2e02b82602380e00b86, 0x2f82b82782380f80b86, 0x2f02c02702400f00c06, 0x2d02c82502480d00c86, 0x2e02c82602480e00c86, 0x2d82d02582500d05, 0x2e02d82602580e05, 0x3883802082000880806, 0x3903802102000900806, 0x3d83802582000805, 0x3983882182080980886, 0x3c83882482080c80886, 0x3b83902382100b80906, 0x3e83902682100e80906, 0x3a83982282180a80986, 0x3b83982382180b80986, 0x3d83982582180985, 0x3d03a02502200d00a06, 0x3f03a02702200f00a06, 0x3b03a82302280b00a86, 0x3e83a82682280e80a86, 0x3f03a82702280f00a86, 0x3d83b02582300b05, 0x3d83c02582400c05, 0x3f03c02702400f00c06, 0x3f83d02782500f80d06, 0x3903802902800900806, 0x3983802982800980806, 0x3d83802d82800805, 0x3903882902880900886, 0x3983882982880980886, 0x3c83882c82880c80886, 0x3a03902a02900a00906, 0x3e83902e82900e80906, 0x3b83982b82980b80986, 0x3d83982d82980985, 0x3b03a02b02a00b00a06, 0x3b83a02b82a00b80a06, 0x3c83a02c82a00c80a06, 0x3d03a02d02a00d00a06, 0x3e83a82e82a80e80a86, 0x3d83b02d82b00b05, 0x3e83b82e82b80e80b86, 0x3d83c02d82c00c05, 0x3e03c82e02c80e00c86, 0x3d83d02d82d00d05, 0x3e83d02e82d00e80d06, 0x3083001881801081006, 0x3103001901801101006, 0x3183001981801181006, 0x3203001a01801201006, 0x3403001c01801401006, 0x3503001d01801501006, 0x3703001f01801701006, 0x3103081901881101086, 0x3183081981881181086, 0x3283081a81881281086, 0x3483081c81881481086, 0x3503081d01881501086, 0x3603081e01881601086, 0x3683081e81881681086, 0x3203101a01901201106, 0x3303101b01901301106, 0x3383101b81901381106, 0x3403101c01901401106, 0x3603101e01901601106, 0x3683101e81901681106, 0x3283181a81981281186, 0x3383181b81981381186, 0x3603181e01981601186, 0x3703181f01981701186, 0x3303201b01a01301206, 0x3383201b81a01381206, 0x3483201c81a01481206, 0x3503201d01a01501206, 0x3703201f01a01701206, 0x3303281b01a81301286, 0x3403281c01a81401286, 0x3483281c81a81481286, 0x3683281e81a81681286, 0x3703281f01a81701286, 0x3403301c01b01401306, 0x3483301c81b01481306, 0x3603301e01b01601306, 0x3603381e01b81601386, 0x3683381e81b81681386, 0x3683401e81c01681406, 0x3703401f01c01701406, 0x3503481d01c81501486, 0x3603481e01c81601486, 0x3703481f01c81701486, 0x3683501e81d01681506, 0x3883802882802082006, 0x3903802902802102006, 0x3983802982802182006, 0x3a03802a02802202006]
private def coreWords_16 : List Nat := [0x3d83802d82802582006, 0x3903882902882102086, 0x3983882982882182086, 0x3a83882a82882282086, 0x3a03902a02902202106, 0x3e83902e82902682106, 0x3a83982a82982282186, 0x3b83982b82982382186, 0x3b03a02b02a02302206, 0x3b03a82b02a82302286, 0x3e83a82e82a82682286, 0x3f03a82f02a82702286, 0x3e03b82e02b82602386, 0x3e83b82e82b82682386, 0x3f03b82f02b82702386, 0x3e83c02e82c02682406, 0x3f03c02f02c02702406, 0x3d03c82d02c82502486, 0x3f03c82f02c82702486, 0x3e03d82e02d82602586, 0x3001801000004, 0x3081881080084, 0x3101901100104, 0x3181981180184, 0x3201a01200204, 0x3281a81280284, 0x3301b01300304, 0x3381b81380384, 0x3401c01400404, 0x3481c81480484, 0x3501d01500504, 0x3601e01600604, 0x3681e81680684, 0x3701f01700704, 0x3781f81780784, 0x3802802000804, 0x3882882080884, 0x3902902100904, 0x3982982180984, 0x3a02a02200a04, 0x3a82a82280a84, 0x3b02b02300b04, 0x3b82b82380b84, 0x3d02d02500d04, 0x3d82d82583, 0x3e02e02600e04, 0x3e82e82680e84, 0x3f02f02700f04, 0x7c07406404c04401400c0048, 0xfc0f40e40cc0c409408c0848, 0x1fc1f41e41cc1c419418c1848, 0x2fc2f42e42cc2c429428c2848, 0x37c37436434c34431430c3048, 0x17c1f82, 0x4001f81783, 0x1fc17c4003, 0x4041741f03, 0x4044081f01704, 0x4041f41744084, 0x40c16c1e83, 0x40c4101e81684, 0x40c1ec16c4104, 0x4141641e03, 0x4144181e01604, 0x4141e41644184, 0x41c1d82, 0x41c1dc4203, 0x4241541d03, 0x27c2f82, 0x4f82f82783, 0x2fc27c4f83, 0x4fc2742f03, 0x4fc5002f02704, 0x4fc2f42745004, 0x50426c2e83, 0x5045082e82684, 0x5042ec26c5084, 0x50c2642e03, 0x50c5102e02604, 0x50c2e42645104, 0x51425c2d83, 0x17c1f82, 0x1fc17c5f03, 0x5f41f41745f84, 0x5fc6001e81684, 0x6041e41646084, 0x60c1d82, 0x7e80f80783, 0x7ec0740f03, 0x7ec7f00f00704, 0x7ec0f40747f04, 0x7f406c0e83, 0x7f47f80e80684, 0x7f40ec06c7f84, 0x7fc0640e03, 0x7fc8000e00604, 0x7fc0e40648004, 0x8048082, 0x80c0540d03, 0x80c8100d00504, 0x81404c0c83, 0x13d00f80783, 0x13d40740f03, 0x13d53d80f00704, 0x13dc0ec06d3e04, 0x13e40640e03, 0x7c0602, 0x17c80780603, 0x17cc0740483, 0x17cd7d00700484, 0x17cc07404d7d04, 0x17d406c2, 0x17d57d80683, 0x17dd7e00600104, 0x17e57e80383, 0x17ec0540183, 0x17ed7f00500184, 0x17ec05401d7f04, 0x17f404c00d7f84, 0x17fc0440783]
private def coreWords_17 : List Nat := [0x17fd8000780404, 0x18058080380304, 0x180d8100680304, 0x181402c0503, 0x18158180500284, 0x181405402d8184, 0x181c0240283, 0x181c02c0258204, 0x182402401d8284, 0x182d8300400104, 0x183400c0058384, 0x183c0740058404, 0x18440fc0e03, 0x7c0482, 0x1bc00780483, 0x1bc40740783, 0x1bc5bc80780704, 0x1bcc06c0203, 0x1bcdbd00680204, 0x1bd40640083, 0x1bd5bd80600084, 0x1bd406400dbd84, 0x1bddbe00283, 0x1be40540303, 0x1be5be80500304, 0x1bedbf00600484, 0x1bf40440703, 0x7c0702, 0x1fb80780703, 0x1fbdfc00700404, 0x1fc406c0183, 0x1fc5fc80680184, 0x1fcc0640483, 0x1fcc06404dfd04, 0x1fd5fd80203, 0x1fdc0540383, 0x1fddfe00500384, 0x1fe404c0783, 0x7c0102, 0x23b00780103, 0x23b40740083, 0x23b63b80700084, 0x23b407400e3b84, 0x23bc06c0383, 0x23be3c00680384, 0x23c40640403, 0x23c63c80600404, 0x23ce3d00303, 0x23d40540203, 0x7c0082, 0x27a80780083, 0x27ac0740603, 0x27ae7b00700604, 0x27ac0740667b04, 0x27b406c0283, 0x27b67b80680284, 0x27be7c00600004, 0x27bc0640067c04, 0x27c67c80503, 0x27ce7d00680504, 0x27d404c0103, 0x27d404c0167d84, 0x27dc04c0467e04, 0x27e67e80380184, 0x27ec0340203, 0x7c0402, 0x2ba00780403, 0x2ba40740003, 0x2ba6ba80700004, 0x2ba4074006ba84, 0x2bac06c0303, 0x2baebb00680304, 0x2bb40640783, 0x2bb6bb80780604, 0x2bbebc00683, 0x2bc40540283, 0x2bc6bc80500284, 0x2bc405402ebc84, 0x2bcc04c0703, 0x2bcebd00700484, 0x2bd6bd80400104, 0x2bdc03c2, 0x7c0002, 0x2f980780003, 0x2f9c0740103, 0x2f9efa00700104, 0x2f9c074016fa04, 0x2fa406c0503, 0x2fa6fa80680504, 0x2fa406c056fa84, 0x2fac0640703, 0x2faefb00700604, 0x2fac074066fb04, 0x2fb6fb80183, 0x2fbc0542, 0x2fbefc00503, 0x2fc404c0403, 0x2fc404c046fc84, 0x2fcc0440083]
private def coreWords : List Nat := coreWords_0 ++ coreWords_1 ++ coreWords_2 ++ coreWords_3 ++ coreWords_4 ++ coreWords_5 ++ coreWords_6 ++ coreWords_7 ++ coreWords_8 ++ coreWords_9 ++ coreWords_10 ++ coreWords_11 ++ coreWords_12 ++ coreWords_13 ++ coreWords_14 ++ coreWords_15 ++ coreWords_16 ++ coreWords_17
private def coreClauses := coreWords.map fun w => (unpackEntry 0 12 w).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem coreEq : makeRecipeCore 163132161 0 ps132 [(11, false), (27, false), (43, true)] 2139 c132_n12_n28_44input = coreClauses := by decide +kernel

private def tree0 : Clauses := loadBalancedAux (coreClauses.headD (0,0)) 12 coreClauses

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tree0Valid {v} (hv : ∀ c ∈ makeRecipeCore 163132161 0 ps132 [(11, false), (27, false), (43, true)] 2139 c132_n12_n28_44input, CheckpointKernel.validCl v c) :
    tree0.All (CheckpointKernel.validCl v) := by
  rw [coreEq] at hv
  unfold tree0
  exact loadBalancedAux_all (hv _ (by decide +kernel)) _ _ hv

private def patchWords0_0 : List Nat := [0x34c16c12c308108500f, 0x12c04403c1481085011, 0x6c01c0703014, 0x25c24c22400840b0, 0x25c24c22404400850bf, 0x2d42d828004001800060db, 0x2ba5fcc06402c00c07005070dd, 0x2ba404c03c00ebb007006870e3, 0x2fc2f02b826823807006803880eb, 0x25424437835805004060ec, 0x17816013806003850ee, 0x4fc2f02b823807003860ef, 0xcc06c04c04401426824021080f4, 0x35830005004001800060f6, 0x3e43ac3d80d00805147, 0x2c0143e83c0268240228210814a, 0x2542f82680700680606150, 0x3783580600500405152, 0x2bc2e82a82682402282087153, 0x2f42ec0e00b04154, 0x1781680680500400386158, 0x2ec29c28416c0700180007159, 0x1781681380680385164, 0x32427c2642243481781601488168, 0x2baebb0030316b, 0x2fc29c17c318018516c, 0x178170138070038516f, 0x3783680680500400386171, 0x1fc00700403173, 0x1f41b4188068050008618b, 0x2ec2d0288050048008000718c, 0x74268228208008518f, 0x1781681400680405193, 0x2e02b826826023821821007006891b0, 0x2f827827026807006806071b1, 0x25424417816806805004071b2, 0x16c06c00c13803851b3, 0x17817014007004051b4, 0x2bc28c2b004003051b5, 0x1b41c01a807006804002871b8, 0x3781f821b9, 0x1fc1d81c004003000061ba, 0x35c37834807006805004804003891ee, 0x1f81d817007006005061fc, 0x4041f01c8148070048625d, 0x1bc19416c0640443283181f81d8018a25e, 0x2242702380700380186263, 0x1fc1ac120110100527a, 0x37c3143081a819818862d4, 0x17014812004802052d6, 0x27825806005004052f0, 0x1fc406c0703317, 0x1fc1f41b41d8050000634a, 0x1781501480500485367, 0x1781601480600485368, 0x1781701480700485369, 0x178168150068050536a, 0x1f81e01b8060038536b, 0x1f81e81b8068038536c, 0x1f81d81c0040436d, 0x1f81e81c0068040536e, 0x1f81d01c8050048536f, 0x1f81e01c8060048539c, 0x1f81f01c8070048539d, 0x1f81d81d0050439e, 0x1f81e81d0068050539f, 0x1f81e01d806043a0, 0x27826023806003853a1, 0x27826823806803853a2, 0x27827023807003853a3, 0x27825824004043a4, 0x27826824006804053a5, 0x27827024007004053ce, 0x27825024805004853cf, 0x27826024806004853d0, 0x27827024807004853d1, 0x27825825005043d2, 0x27826825006805053d3, 0x27826025806043d4, 0x2f82e02b806003853d5, 0x2f82e82b806803853d6, 0x2f82d82c004043d7, 0x2f82e82c006804053d8, 0x2f82f02c007004053d9, 0x2f82d02c80500485403, 0x2f82e02c80600485404, 0x2f82d82d00504405, 0x2f82e82d00680505406, 0x2f82e02d80604407, 0x3783603380600385408, 0x3783683380680385409, 0x378370338070038540a, 0x378358340040440b, 0x378368340068040540c, 0x3783703400700405436, 0x3783503480500485437, 0x3783603480600485438, 0x3783703480700485439, 0x378358350050443a, 0x378368350068050543b, 0x378360358060443c, 0x1f81b8178138038543d, 0x1f81c8178148048543e, 0x1f81d0178150050543f, 0x1f81e01781600605440, 0x1f81e81781680685441, 0x12c0bc09408c0840b00a80a0098068060050048040038f495, 0x640240041e81c01a804074bc, 0x1f81f017817007054c4, 0x2782682402282100e80c074cc, 0x5401437031817011864f6, 0xec0e41701481200c864f7, 0x4fc2f02a829822821864ff, 0x3783381781380385500, 0x21c1fc1ec1d419c0680507508, 0xbc09408c0840b00a80a0098068060050048040038e50d, 0x37c34c31c12c3381206541, 0x35434c3443242c424465bf, 0x1bcc06426822820800865d7, 0x34c33c1ec3701c018065d9]
private def patchWords0_1 : List Nat := [0x3400c17817013855da, 0x1fc19c13012011055e1, 0x37834017814004055e3, 0x12c36031030830010865ec, 0x1fc19c13012011055f1, 0x1fc19432831830818865f3, 0x2d42b43f03b839855fc, 0x3c00c17817014055fd, 0x37c3141fc1a430818865fe, 0x27ac06c05404401407065ff, 0x1fc1b43183083001886601, 0x12c10401c1700385602, 0x16c2f82d00680505603, 0x37c31c3101301201106605, 0x16c02400c1c81a01881080c88606, 0x378348178148048562f, 0x3783501781500505635, 0x3783601781600605637, 0x3783681781680685638, 0x3783701781700705639, 0x2f82c0278240040563a, 0x19c19416c1f80505647, 0x2f82c8278248048565f, 0x2f82d02782500505662, 0x2f82d82782584666, 0x2f82e02782600605668, 0x2f82e82782680685669, 0x2f82f0278270070566a, 0x1bc1b4350308300188666b, 0x2f82b823803846c5, 0x7e80f826c9, 0x13d00f826cd, 0x17c806026d0, 0x17fc04426d2, 0x17fd80004036d3, 0x1bc004826d4, 0x1bc407426d5, 0x1f419c1941f80505720, 0x2bc2b4050008000572d, 0x1f43683501f81d0068050772e, 0x1bc5bc80703735, 0x37c3342fc27c1fc1a4194773b, 0x3041f81781701300700680500309744, 0x36c36416c3001005746, 0x2bb403c378358068040674b, 0x1fc1943583181a8070028018874c, 0xec06c06404c160148130108070974d, 0x1fe404c2785, 0x23b00102787, 0x37c3103081b0190130110108100978c, 0x6c004070378d, 0x27a800827a2, 0x7403406037aa, 0xb408c7f007047b0, 0x2ba004027d7, 0x16c27824006804057dd, 0x2bb406427e5, 0x37c34c31403c36834006804003097e7, 0x2c02a807006804003002877e8, 0x8406404c00417816014813010897e9, 0x7403c27ea, 0x2bb6bb806037eb, 0x2f9800027f7, 0x1941f81d817817007005077f8, 0x1bcdbd00203805, 0x2ec2e40700200005806, 0x1481200700600500480200088807, 0x2b8268260238218210070038020018000b808, 0x6404403c380a, 0x25c23c0480280085813, 0x1781601481301080e00c87814, 0x16c06c0641380385815, 0x33c3181d81a81980280187816, 0x16c06c138038020581d, 0x25c2482280d00c8088070048030028a81e, 0xcc04c0440142682402100e8881f, 0x1bcc06c0643829, 0x1601481301281200c80b0782a, 0x2442242e02b82982386839, 0x2682502282102080e8088783a, 0x16c0d41300c80a0583e, 0x1bc1b419c0680505840, 0x1dc18c16c1a01385841, 0x2bc6bc80283844, 0x4c01ebb0070030000684a, 0x4c268210208070010008784b, 0x12c104060038485b, 0x8c2682402382100e8090785c, 0x2fc2e02b8260238218210785d, 0xac0a43f83e03d8585e, 0xf40b42e82d0288088685f, 0x25c23c2c82a82882486860, 0x25c22c2b82a02902386861, 0x2442782580600505862, 0x2bc2ac0500004863, 0x19416c1a01801501006864, 0x1d41ac1a412c1b81606865, 0x3c0341501081005866, 0x1b418c1700704867, 0x1dc18c16c1384868, 0x37435412c3381605869, 0x1a418c1d8040486a, 0x16c12c10403c01c108050786b, 0x2bc2d0280050008000686c, 0xec0b42702382180b8686d, 0x174148060050048008686e, 0x1f81b8138038486f, 0x5401c1401301100306870, 0x1c41bc3483081481086871, 0x19c12c1b81200385872, 0x1fc1bc19c3483303281b0120110100a873, 0x3643040e40640441d81c01808874, 0x16c04401c3875, 0x1fc1b41981181081006876, 0x35432431c16c09c04c0041501009877, 0x17412c0c40941681401300c80b00a80a00680600500480400391878, 0x17412c0941681401300c80c00b00a80a00680600500480400391879, 0x1401280f00e80c00a8687a, 0x1f4188180150110108100787b, 0x1f4190188168160110108787c]
private def patchWords0_2 : List Nat := [0x1fc1941281180a8098687d, 0x1cc1bc1ac1b00c00b0687e, 0x35433c0f4094170140130110070040a87f, 0x16c11c1200c80b00a06880, 0x1f41b81981681601381180680389881, 0x300198190180150148118110100050048b882, 0xf40e43381701601380700600389883, 0x1fc1bc1b43083001901807884, 0x27c17c12c11c0a80986885, 0x3001a01881801201081000408886, 0x1f41ec0e00b04887, 0x1f41e41681500680506888, 0x25c2782700480385889, 0x278068060050048040038788a, 0x27c1fc1a43a00a0588b, 0x27c17c1342a82280b00a8788c, 0x27c1fc1b42a82280b00a8788d, 0x36c1f43001a0198180120110100988e, 0x27c1fc3a01b01301200b00a0888f, 0x27c1fc18c2a82280a80887890, 0x1fc1b41181081005891, 0x27c12c02c02401c00c0b00a8070050038b892, 0x27c17c11c3980985893, 0x27c1fc1b41ac0b00a86894, 0x16c1200f00c80a05895, 0x27c17c3981a81280a80987896, 0x27c17c1142b02300b00907897, 0x27c17c03401c0141281200b00a80a0a898, 0x27c17c11c02401c1b01200b00a0098a899, 0x1fc1b01301281200b00a80a0889a, 0x27c1fc19c398098589b, 0x27c1fc1ac2b02300b00a8789c, 0x27c1fc1942b02300b0090789d, 0x27c1fc1ac3a80a8589e, 0x1fc1b41a8128118108689f, 0x3402c02401c01400c0040a888a0, 0x27c1fc1b40b00a809808878a1, 0x27c17c03401c1b01a81280b00a8098a8a2, 0x27c17c10c2a82280a808878a3, 0x17806805004804003868a4, 0x12c0a009008006003868a5, 0x1fc1b409808808058a6, 0x27c17c11c1a80a809808878a7, 0x27c17c1a81280a809808878a8, 0x27c17c1b01200b00a009008088a9, 0x27c1fc1942a02200a009078aa, 0x27c1fc1b40b00a009008078ab, 0x27c17c1280b00a009008078ac, 0x27c17c11c1200a009809008088ad, 0x27c17c19818811809808808088ae, 0x27c18c17c10408808068af, 0x27c18c17c1200a009008808088b0, 0x27c1fc19c0a009809008078b1, 0x27c17c1200a009809008808088b2]
private def patchWords0 : List Nat := patchWords0_0 ++ patchWords0_1 ++ patchWords0_2
private def patch0 : Patch := patchWords0.map (unpackEntry 12 12)
private def chunkGoal0 : Prop :=
  ∀ (v : Nat → Bool), tree0.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch0, CheckpointKernel.validCl v e.2

private def chunkCheck0 (trace : List Nat) : Bool :=
  checkChunk 12 4095 85 768 tree0
    (CheckpointKernel.BitStream.mk 0 0 trace) patch0

theorem chunkSound0 {trace} (h : chunkCheck0 trace = true) : chunkGoal0 :=
  fun _ => checkChunk_all h

private def tree1 : Clauses := applyPatch tree0 patch0
private def patchWords1_0 : List Nat := [0x23421c27806805050c2, 0x2401c01400c00450c3, 0x27c17c02c01c01400c00470c8, 0x17c01c01400c0040406146, 0x17c01c01400c0045147, 0x27c17c17415414c01400c004138050048040038d14c, 0x27c17c12c04403400c0a8098050048028020c157, 0x1c01400c0044168, 0x1c412c1a00500480380207169, 0x27c17c0ac03400c0041681281201181101080980700680280211170, 0x1f40ac1b01a81a01981381301201181100980500480380280211172, 0x27c17c17415411c02c02401400c004098060c185, 0x27c17c12c11c068048040030028919f, 0x27c1fc1f412c0ac1681301181000b009805004803802802101a7, 0x27c17c11c0ac02c02401400409891ab, 0x27c17c17415414c01400c004138098050048038d1ad, 0x1ac17c278128120068048040030028a1bc, 0x27c17c04400c004168128098068050048030028020e1c3, 0x8c04403400c1401301280a881fe, 0x27c2240a8098088521c, 0x25c17413c2200700380207236, 0x27c17c12c10c0a8088624e, 0x25c17414c12c0480286255, 0x27c17c1240ac1b01681301280b00980680500480380280210257, 0x40418c1741341b01680e00b0068050a258, 0x2f41f41e41742980600187260, 0x114120048020427e, 0x2cc14c1442f804052a0, 0x27c17c11c08c04400c1681401300a8098068050048028f2b3, 0x25417415413c22007003802082c2, 0x27c17c12c1200a80a009006003892c6, 0x27c1fc1ac19c0a809862cc, 0x1ec1c81a804803002862cd, 0x25c17427804803852ce, 0x27c1fc1b43b00b052cf, 0x3e43c41d81b00e00c00b072d2, 0x1b01a01801601301100f00d00a0080a2ef, 0x27c1b417c1281180a80987328, 0x10c1200700380205330, 0x174148120050048030020735d, 0x16c1200480204360, 0x1781500680500485367, 0x27824007006804053a5, 0x27c17c08c04403400c1401300a8098050048028d3c4, 0x2f417415425825005063cf, 0x4041a81681280e00b00700680289403, 0x8c04400c278258240230747f, 0x27c17c17414c12c0a80480288495, 0x1dc1941a804802854be, 0x27c17c1281080a809808874c5, 0x1c81a016014813005004802084c7, 0x27c17c15412c0f80d00a874cb, 0x4fc27417415425805064cc, 0x1f41ec19806001854ed, 0x2c00427806805004804074ee, 0x4fc1743d82a022004803802084f8, 0x1e41ac1441b01a01981681601180c00b006805004803802104fe, 0x27c17c17415412c0ac00c1381180980680500480380280210509, 0x170120048038020550e, 0x1ec1cc0980804511, 0x27825006805004855a9, 0x27c17c1740ac1681301281201101081000b007006803802905cd, 0x27c17c1240ac1b01301281100b0090080b5cf, 0x27c17c13412403002065d3, 0x17c11c09c03401c01402075d4, 0x27c1fc1b42a022003002075d5, 0x25c17414c22804802865d6, 0x17c11c1200b00a009065dc, 0x27c1fc1b41281181080b00a885dd, 0x34c0cc09408419018011010085df, 0x1fc19c1a804804003002875eb, 0x16c12804802845ed, 0x1ac17c1b012011055ee, 0x27c17c11c0a809808865f4, 0x40414427816806805004804003895f5, 0x3c00c17814006804065fc, 0x17c1741240b40ac1b0188168098088a6e2, 0x27c17c1441240b40ac03400c004098a704, 0x4fc2f02a02802202006711, 0x27c17c13412c0300286712, 0x1fc1b01301281100b00a80908716, 0x4041e414413c168128068050048028a717, 0x1fc1901801201101081007721, 0xac1681501101080e8088772f, 0x1fc1ec1b41a81281180700288739, 0x27c17c1042a02902202107742, 0x1fc1a41a81281181086745, 0x27c17c1281200b00a80a00908747, 0x1c41e8190168138110108068038977c, 0x1f41ec2782380700680387780, 0x27c17c0ac1a81681601301281101080b0070068038028f783, 0x404254174278238168070068050038a793, 0x27c1fc1843a03802a0220787f, 0x1e81901681401381101080680389882, 0x27c1fc3a81b01301280b00a88883, 0x4fc2741743d84892, 0x27c17c0b40840041a01281201180a8098060c899, 0x1fc1e8168140138128110108068038028b8a0, 0x4041b417419018858a1, 0x27c17c12c0a809808806003888a7, 0x27c17c1141200f00a009008088ad, 0x1dc1cc0e80b809058ae, 0x27c1fc19428020009008078b1, 0x27c1fc1842a02200a008078b2, 0x11412804802848b3, 0x27c1fc1ac2982180a809878b4, 0x1ac17c1b01a019012011078b7, 0x17c11c12804804003002878b8, 0x27c17c11c10409808068b9, 0x27c17c11c1a00a009808078ba, 0x27c17c1b01a01281201100a80a0098080b8bb, 0x27c1fc19418c09008868bd, 0x4041f01a81280f00a868be, 0x27c19417c1a812811809008888c0, 0x1fc1ac1201100a009068c1, 0x27c17c0b409c02400c1a81281201180a80a009006004803108c2, 0x27c1fc18c29021009008878c3, 0x27c17c0b409c02c02401400c1281201180a80a009004803108c4, 0x27c17c1201100a009008078c5, 0x27c1fc1a419418458c6]
private def patchWords1_1 : List Nat := [0x27c17c0b40041a01281201181100a80a0098060d8c9, 0x12c1200b80a009058cb, 0x14411c17806805004804078cc, 0x27817806805004804068cd, 0x2fc1fc1b41ac14c144068048040030028b8ce, 0x27824806005004858cf, 0x17c12c03c0041200a009078d1, 0x27c1fc1a42802000a008078d2, 0x1f817816816007006806078d3, 0x14c11c17806804058d4, 0x27826806805004003868d5, 0x26c25c27804803858dc, 0x2fc2a82302282180b00a809888dd, 0x25c27825006805004868de, 0x2f82f027807048df, 0x1f41b416815006805068e0, 0x1fc1ac11010009008068e4, 0x8406403c00416013811809888e5, 0x1fc1b411810009808068e6, 0x1fc1541a8168160138128118068048040030028d8e7, 0x14411c12005004802068e8, 0x16c17804838ea, 0x1f81f017807048ec, 0x1f8178168160138070068050040030a8ed, 0x14c1442b02a806804804003002898ee, 0x27c1fc1b42a822803002878f1, 0x1741541441100e00b009078f2, 0x8406403c00416013811009088f3, 0x22c15412c27805058f4, 0x1fc1b41281181080a009008088f6, 0x27c1ac17c12011003002878f9, 0xac08416013811809868fc, 0x1441241180e009808868fd, 0x1fc1f41b41a816812810878fe, 0x4041742780680500480400388900, 0x1fc1f41b41501081006903, 0x1b417c1741281181086906, 0x1fc1a41281181085907]
private def patchWords1 : List Nat := patchWords1_0 ++ patchWords1_1
private def patch1 : Patch := patchWords1.map (unpackEntry 12 12)
private def chunkGoal1 : Prop :=
  ∀ (v : Nat → Bool), tree1.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch1, CheckpointKernel.validCl v e.2

private def chunkCheck1 (trace : List Nat) : Bool :=
  checkChunk 12 4095 85 768 tree1
    (CheckpointKernel.BitStream.mk 0 0 trace) patch1

theorem chunkSound1 {trace} (h : chunkCheck1 trace = true) : chunkGoal1 :=
  fun _ => checkChunk_all h

private def tree2 : Clauses := applyPatch tree1 patch1
private def patchWords2_0 : List Nat := [0x27c11c02c01400c0040707045, 0x27c21c16c16410c0f407404c02c01400c1700980880800680600380300194148, 0x2bc27c26416c0ac04c00c2e82b02a02902682182081781701380980900880800316149, 0x27c10c0f402c0142e8298268218210098090088080068060019114a, 0x27c17c02c01400c004050714b, 0x27c01400c004050048614c, 0x27c11c02c01400c004614f, 0x2ec16c1642980600186151, 0x27c17c01400c0040506157, 0x4fc2fc29421410c2e82982682302282180e0098088080068060050019315e, 0x26c16c1642300600306161, 0x27c10c02c0140043e82e82982902682582302282181701201000980900880800680300198162, 0x27c13c1042e82682302202100980900880800680600380300200192163, 0x27c17c01400c0045167, 0x27c17c1741380680600500380189169, 0x8404c02c004148128108088816d, 0x13c08c1701300c80a86170, 0x1fc1f41e01b0168160130128118110068028018d172, 0x27c17402c01400c0046185, 0x4041fc1b4174128108619e, 0x5042e82a822806802861a2, 0x27c1fc270228118070068040028018a1a7, 0x27c17c0ac02c02401400412011091ab, 0x1e41c41bc1b014813012071ad, 0x19c17c11c31c3, 0x27c01400c00404851ee, 0xe40ac15012010051fe, 0x27c00c0041781380500480188236, 0x6405404dfd00700680187246, 0x2cc29c2a80680400286248, 0x13c09408c04c02c014170130824a, 0x27c19c17c12c030028624c, 0xb408c07400c424e, 0x9404c02c0141481281080888250, 0x2fc29c2302202105251, 0x3ec16c13c1043982e8298268080068038b252, 0x1fc1f41741e8168150138120100060048040030028e254, 0x27c17c12c1700700380280188256, 0x27c17c174218128118070068038028018b257, 0x2f41f413c2981980600380188258, 0x4fc16412c09407404c0142e82181781701481200a8088068060050038019425b, 0x4fc274174154050525f, 0x8c1701481301200c80a07264, 0x13c2602180600380186265, 0x2742642e82d00680506267, 0x17416422821807006002801882b3, 0x13c08c08404c02c00417013082c2, 0x27c17c12c11c10c52c6, 0x9405404c01415014810808882c7, 0x9407404c02c01417014812882c9, 0x7ec08c07400c42cc, 0x8c07400c1b01a01901701281180a8a2cf, 0x4fc2f029821807001862d0, 0x4fc17413c29821807003801882d1, 0x27c08c00c258240230220210090080040b2ef, 0x2642442d02a00500206320, 0x2f417415413c2200700500380209321, 0x13411c1780680505328, 0x9c1481401301280b00a87340, 0x27c17c174138070068060038028018a35d, 0x4fc2742642e8068050635f, 0x37431030816816011010873c4, 0x4fc13c2e8238218070068060050038018b403, 0x9c1681501101080e80887453, 0x2fc2c02900c00b00900807458, 0x27c224270070028018648c, 0x2fc2e42900c00b00a0090080848d, 0x27c17c11c10c1045495, 0xec0ac02c2b02a0230220170120100080030c4ba, 0x2fc21c13c09c00c2f02d82b02a028027026823022822021009008808003144c3, 0xb408c1781701400c064c5, 0x26425423c2580c00b064c7, 0x2fc2e426423c2e82d02902580c00b0090080068050020f4cb, 0x1fc1f417416419816815013812006806004804003002801904cc, 0x2ec2e40f00a008054da, 0x2dc2bc2e82980a808864e2, 0x23c13c10421809808064e6, 0x13c10429821809808003801884e8, 0x2fc29c26409c2e8230210090088080a4e9, 0x26c26416c21809808064ec, 0xec09c23022021009064f4, 0x1fc1e818816812811010874f8, 0x16c0ec09c13044fb, 0x1740b409c03400c15064fe, 0x2f42e42682500680506504, 0x16c1101080e00900880807509, 0x7ec094074014450c, 0x4fc2fc2e421c13c2982682302202100c00b0090080070068050038020019450d, 0x27c1fc1ac298218028018750f, 0x1fc1f41b4198168128110108060018a513, 0x2fc2902302100b00900880808514, 0x32c3140503515, 0x2fc2a02902302202100900880809516, 0x2e42b02902402302202107518, 0x9c1401201101000900807519, 0xb408c02400c17013812075cd, 0x4fc15413c2e82d02a0218070068060050038020018e5d3, 0x11c1781681080e809008806805095e0, 0x2fc2e8290288268228208090088080a5e6, 0x21c20c0d409c2f02d82a0280270230220210090080e5f0, 0x27c23c23425824021808075f2, 0x27c2642242e82a828865f4, 0x2fc2ec13c230220210098088080060038030020018e5f6, 0x5142d829821801855f9, 0x27c1fc178118068060048040030028018b664, 0x2f42e41f413c198060038018866b, 0x25c23c0c80a808856bb, 0x27c23c22c21809008808076c6, 0x27c23c00c2b02a02282180a8098088030b6cd, 0x2fc2a02900b00a009008076e2, 0x2bc13c1042980980806703, 0x2fc09c2e8290268230210090088080a704, 0x29c27c20c0300205707, 0x29c27c23c20c00c030670e, 0x26c16c1642180600186714, 0x2fc2b42980980880806715, 0x640540680480185717, 0xec2b02a02901701201000a0090080a722, 0x29c2b02a82482402302287731, 0x38407404c02c00c004270248228208a732]
private def patchWords2_1 : List Nat := [0xf42e82b0290268230210090873b, 0x2fc2bc28c00c2b0230220030877d, 0x2fc2ac2b0230220210677e, 0x13c2e02980600380186781, 0x2fc21c00c2e82b02682302202100c80a80980880680380310782, 0x13c1e01981880600380187783, 0x2fc21c16408400c2e82682302202101481300c80a80980900880680380314786, 0x27c1fc184298288218208781e, 0x1f81781680700680606878, 0x37c31c27c1f413c198070060038018a88d, 0x4fc2f02a82280700286893, 0x18413c1a81881685894, 0x27c19c17c13c1a01681201108896, 0x27c1fc1ac2982882182087898, 0x9c0941501481200a06899, 0x1fc1f413c198168120110108068060028018c89a, 0x19c13c1a818816858a0, 0x8c03402400c2b02a023022088a2, 0x13c1681180a808858b0, 0x27c1fc0ac02c0240140042902101a0190b8b5, 0x13c03402c02400c2b02a0288230220208168118d8b6, 0x27c1fc19c17416413c070060038018a8ba, 0x27c1fc1ac17416407006002801898bb, 0x1ec1a819807006002801878bc, 0x36c31c3301b01a0190148128108070050038c8c2, 0x33431c06805048c7, 0x4fc17429821807003802801888c8]
private def patchWords2 : List Nat := patchWords2_0 ++ patchWords2_1
private def patch2 : Patch := patchWords2.map (unpackEntry 12 12)
private def chunkGoal2 : Prop :=
  ∀ (v : Nat → Bool), tree2.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch2, CheckpointKernel.validCl v e.2

private def chunkCheck2 (trace : List Nat) : Bool :=
  checkChunk 12 4095 85 768 tree2
    (CheckpointKernel.BitStream.mk 0 0 trace) patch2

theorem chunkSound2 {trace} (h : chunkCheck2 trace = true) : chunkGoal2 :=
  fun _ => checkChunk_all h

private def tree3 : Clauses := applyPatch tree2 patch2
private def patchWords3_0 : List Nat := [0x1f41d41241f81681380407004, 0x37c1d41740640441e01d81901389005, 0x7406c2020, 0x27c08c04c02c01400c178170118080068060038018e043, 0x1fc1f41ec1ac0141b0110040038028018b049, 0x2bb6bb8204c, 0x1ec03c1c830b2, 0x27c02c01400c00408860eb, 0x1742f827807006806004870f0, 0x8c00c1781701380800680600389148, 0x1f41ec1b00600305149, 0x29c27c21c314a, 0x27c21c0b00a0090514d, 0x27c02c01400c004138088714e, 0x4fc13c298238218070068060050038018b153, 0x1fc1741e81280680280107156, 0xa402401c00c118108100080815b, 0xa409c05401c178168150715c, 0x174154060030010515d, 0x1841e01d8060030515e, 0x9c09407404c014178170148815f, 0x1f81e81680684160, 0x1f81680700680605162, 0x1fc1a41441241085163, 0x1041e01b81a81981881381181089165, 0xa409c1781681405166, 0x17409c03c00c1501481381200d00a0a16a, 0x1e41d4070068040030028716e, 0x1fc1ec1ac0141c81b01100408172, 0x1fc1e01a8160138118108048040030028b1a0, 0x1fc1d4174160138118070068048040030028c1a3, 0x1fc1d41ac1a013812011071a5, 0x1f41dc17419041a6, 0x27c1fc1f41ec1ac1b0070040028018a1a7, 0x6c04021a9, 0x40c1741244181e81e01c019081aa, 0x36c3243301e01d81b061b7, 0x37c1fc1a417c3281b012810881f1, 0x31432030007005002000071f8, 0x25422c1681080680500280088206, 0x1ec1ac0141c81b0110048040820d, 0x37c3743443143041ec1743303281e01d81b01a8128018f21f, 0x1ec1cc06c1d84225, 0x37435c1743281285226, 0x37c3441ec17406c3303281e01d81b01a81a0190128038f227, 0x37c32c1b01a01900700500200009233, 0x1ec1ac0141f01c81b01100408236, 0x1d41741f81384247, 0x4144181e03249, 0x3243303281e01d81c81c01b01a8190a24b, 0x1741541e01b0190524d, 0x4043701f00704252, 0x37c31c1b01a01900680507253, 0x33c3201c81b01a0180020000825b, 0x3143303281d81b00480300288261, 0x17c1b01a0190150120110050020000a262, 0x1fc1d41b406c0385268, 0x34c3681681401380400387274, 0x13c08404c02c00417013072c2, 0x37c33417407001800062c9, 0x34c33c1f41ec1ac17c02c01c0141c81b0048040d2ce, 0x36c3583301e01d81b018000082d2, 0x34c1f41ec1ac02c01c0141c81b016813812811810804804102e4, 0x1fc19418c1841c0170168100050040008000c2e5, 0x1d43403283181a814012811882ef, 0x25c2782701701180700380188305, 0x17c1241a81980280186317, 0x25c23c3681d81d0168140050040038a320, 0x3741d81b0168108068030008832b, 0x37c30427c1fc18c008000735f, 0x36c26c25c1d81d01b0170138118068050030c36f, 0x27c1f41d41c417c1042a0220070040000b39c, 0x1fc1d41c418c1e01c81b0190168070050040010008000f3a6, 0x1ec03c1c800043a7, 0x1d41c418c114278070050040010008000b3b0, 0x540141f01a819853bf, 0x37c32c3301e01b019005002000093c1, 0x1ac1f01c817805004003873d9, 0x2ba406402c17012010063da, 0x37c32427c19417c1f01a012083f6, 0x13411c02c1781681380687403, 0x1fc19c1741541100680280088404, 0x36c05403c1f01c81180480408441, 0x36c3543343181701381187442, 0x1243283183081185458, 0x114048028346a, 0x741e01d81b0060548d, 0x35433c3581d81c01b0649f, 0x15413c1e81c01a816864a0, 0x1c01b01a817014013007004000094a1, 0x1fc19418c18416c2781c0070050048040008000d4a2, 0x27c1fc19418c18454a5, 0x1fc19418c1841042781c0170070050048040008000e4a9, 0x1f81f017007044aa, 0x5403c1c01b01a804064ab, 0x1dc18c10c1a017054ad, 0x1f41ec19c13c12408404c02c0041c81b01a0050d4ae, 0x1541441e01b819811864af, 0x2fc1fc19418c18401000800084b2, 0x1fc18c12c1f018017006004084b3, 0x27c17c10429028821020874b4, 0x13c04c02c1d81c0198180170150130120040c4b5, 0x9c04c02401c1b01a0170150148130120b4b6, 0x2bac05401ebc806854b8, 0x13c0a41781500d00c864b9, 0x13c0fc0a40c844ba, 0x6c1f01a018007002864c0, 0x12411c00c1f01b81a017007084c1, 0x1fc18c02c0241a81701301281200b0070b4c3, 0x37c32c3081a819819018818084c5, 0x37435c1fc1dc1cc17012874c7, 0x35c32c10c37017054cb, 0x10c37033832017054d2, 0x35c30c1dc1cc17012864d4, 0x35c31417014812854d5, 0x4c03c01c16814011006874d6, 0x2c1e01c81b01a004803074d8, 0x37c31c3481c81b01a006805084da, 0x37433416810806800864db, 0x1fc1dc1ac1a013812011074dc]
private def patchWords3_1 : List Nat := [0x10c1c81b01a017014807004884de, 0x37436c1e01d806054df, 0x3683601e01d81c8168138110060048a4e0, 0x33c32c1b01a019007005002000094e1, 0x1fc1ec1a41c806004800874e2, 0x1f41ec1940441c81a006005004894e3, 0x5403c1f01c817004804074e4, 0x37433431816812811811010805094e7, 0x17c11c1b01a019054e8, 0x37432430c06005054e9, 0x374324168118108068060050018008a4eb, 0x17c10c1c81b81b01a019074ec, 0x2ba406402c1f01a018064ee, 0x1c41bc19c1c805004800874ef, 0x1bc3583403303281c01b074f0, 0x1141f01c807004854f3, 0x34432430806001800864f4, 0x1141f01c81a844f5, 0x36434432c3501d01a018074f9, 0x1fc18c184174278070060050048018008000c4fa, 0x1fc1343701f007006805004884fc, 0x37436c06003044fd, 0x34c31c1401301100680507501, 0x1241680680280085502, 0x1ec1dc2780600500400387503, 0x14c1442702280700480400288504, 0x1c41e01981601381181087507, 0x3443603181601381181087509, 0x1fc1b41ac14c144070048040030028a50b, 0x1fc1b41ac14c104170070048040030028b50d, 0x1fc1ac1801381201100500008514, 0x36c31c1fc1ac1441c8070048040030028b516, 0x1fc1b41ac14c1f0198170110050040000b541, 0x2ba427c17c07402c01406075a7, 0x1ac16c1b011004855b2, 0x1541441f01b819817065b9, 0x14c14427827007004804075bc, 0x1441f01c81a019817007001885c6, 0x1fc1ac16c1b017811007003885c8, 0x1bcc06402c00845cf, 0x14c27806005004804065d0, 0x34433c1d01c805004865d1, 0x1f01c81b81a019817007004804095d3, 0x16c1f01c807004855d8, 0x36c1f01c818007006004803000095db, 0x1e01b819817816805004075dd, 0x1fc1ac14411c1c8178110048040030028b5de, 0x3743681f01b8198170168110050040010b5e2, 0x27c1fc1ec1842982181c8060048008a5e4, 0x37435c16810806800865e6, 0x3301b01a819013012811005085e7, 0x33436031816013811810875e8, 0x37c13c368190180168148110068048030028c5e9, 0x17404c1f007006805002800800095ea, 0x37c36c3342fc14c144310070048040030028c5ec, 0x37c32c1a019018055ef, 0x27c1fc1b41ac03002865f0, 0x1742f825807045f2, 0x1f81f007035f6, 0x27ac04c07006805002801000085f7, 0x1f019807002801800065f8, 0x1fc19c1041b812011065f9, 0x12406802800845fa, 0x2bac1f41ec03045fb, 0x1fc1741f01680600500400180089600, 0x37436c1e01c81b00500400180009604, 0x24423c1fc1ac1b0178110070040038a60b, 0x1ac17c1f01b01100700280188611, 0x1441f01c81a01701280700280189664, 0x37c30c3042fc1fc19c0180080009674, 0x16c1f01c81a04699, 0x17416806801000856b4, 0x15414427826807005004076c6, 0x1f41d81b01a0180120110050040000a6c7, 0x3743543441e01b819066cb, 0x27c1fc18c18400800066cd, 0x14411c1f01c81a017066e2, 0x1fc1741f01680680600500300109703, 0x1ec1e41c41d80500006704, 0x1fc1741f01400405707, 0x1d41c42780700500480407708, 0x2442082000500180080007709, 0x1fc1ac13c1b0120110670b, 0x1f41ec2f8268070068670c, 0x2fc2f417c288280100070050040018008000c70d, 0x2fc1f418417c1e01d81c81b0070050040020018008000f70e, 0x1f41ec1842f8070050040020018008000b70f, 0x26c1f41ec1840700200180008715, 0x2fc2a4280018008000671e, 0x2fc1fc19c1840700180080008722, 0x27c1fc1841c80480280080008727, 0x1f41ec0840640340046728, 0x27c1fc1f41d81c81b0050048040028008000c729, 0x13c168068028008572a, 0x2f42c428c280260238218050000972b, 0x1fc1c40642781c81b0070050048040028008000d730, 0x1d81800500400180006731, 0x1c41d81800500180006732, 0x1701400700400280006733, 0x30c27c24420c0700406734, 0x27c24420c1d81080700400088736, 0x20c2402000700400006737, 0x26c1f41ec208070050040018008000a738, 0x1f81c8148048473a, 0x2fc1ac1d81c81b0148070048040030028010c73b, 0x1f41ec13c278070060050040038973c, 0x26c1fc1ec19c1742a8258070028018a73d, 0x1f41ec1ac1f81c81b0110050040018a73e, 0x37c32c120110100573f, 0x2ba41f41ec004170128118108028018a740, 0x37c3303281d81b0198190148130128110018c741, 0x37c1e01d81b0198190178120110100070040038028018f743, 0x14c1780680384747, 0x1781380700680385748, 0x16c1341280700280186749, 0x37436c1e01d81b0574a, 0x37c13c1343281e01d81b0148128120070040028018e74e, 0x16415413c1780700406760]
private def patchWords3 : List Nat := patchWords3_0 ++ patchWords3_1
private def patch3 : Patch := patchWords3.map (unpackEntry 12 12)
private def chunkGoal3 : Prop :=
  ∀ (v : Nat → Bool), tree3.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch3, CheckpointKernel.validCl v e.2

private def chunkCheck3 (trace : List Nat) : Bool :=
  checkChunk 12 4095 85 768 tree3
    (CheckpointKernel.BitStream.mk 0 0 trace) patch3

theorem chunkSound3 {trace} (h : chunkCheck3 trace = true) : chunkGoal3 :=
  fun _ => checkChunk_all h

private def tree4 : Clauses := applyPatch tree3 patch3
private def patchWords4_0 : List Nat := [0x6c3182005, 0x6c01c2014, 0x1ec1ac0141c8040502c, 0x1f41ec0740404049, 0x1cc06c20a9, 0x3781e01d81b017817016807006890c0, 0x1d01c818817816814807004003890c8, 0x6c1b81a813840f4, 0x1fc1ec1b41ac17c124074014168040038b157, 0x37c31c1301201105172, 0x17c1e01b81b01981901601381309192, 0x17406c19818041a6, 0x1ec1ac1c804001851a7, 0x6402c1e01d81b01a81301280b091c4, 0x34c31c16814011051cf, 0x36432c06c32005002061f7, 0x31406c32030005051f8, 0x1dc1bc13c31fb, 0x32c3181d81b8198038018720d, 0x1fc1b406c008421f, 0x6c1a81a01701381200607225, 0x1ac17414406c1e81d81907227, 0x3681a0190180168128050040038028a236, 0x17412406c3683503081681380609247, 0x1e412411c1c01a8170624a, 0x1f41ec17c13c1341241b01a8160150148040038010e257, 0x36c06c3481b01a0525b, 0x31c1743101e81b01a01907262, 0x3203101e81a01901881101088263, 0x1141c81b01a8130526c, 0x31c3141781501485273, 0x19c02c1f81e01d80406274, 0x6c05402c3283, 0x1dc18c17406c19852a5, 0x13c37836014806003862c7, 0x17436831014013852c9, 0x1ec1e41c817014812062ce, 0x1ec1ac1c804042e3, 0x1141f01c81a007004002801882e4, 0x27c1fc1942b02a023022072e6, 0x37c1fc06c1a01901801207305, 0x3743101b81b01a0190150128118108040038010d318, 0x36c31c1f01d01c81a0170130120068050b320, 0x1f41ec17c13c1c81b0160150148040010b344, 0x27c1fc1842902882102087345, 0x31c37835017816815014873c4, 0x13c3403301d81c01b019017083d5, 0x1f41ec1cc17c064138120080050038028018008d3d9, 0x34433c15014810853fb, 0x3c1d81c01b0180040643d, 0xfc09c120110100080643e, 0xec06c0640341e01c81b0746c, 0x33c31c30c3783301401301100509488, 0x27c1fc19c17413c06c648c, 0x1ac17406c1f81e81906498, 0x6c3583301d81c01b01a0749a, 0x540441f81d81d01c00f8749c, 0x33c32c1d81d018054a4, 0x33c3503001d81d01a0180128108050a4a8, 0x17c13411402801800864aa, 0x37c1b01a0190180128118068050028018b4c4, 0x1741f81d813805054e1, 0x36434432c1e81c01a81781701601481301201080c8e4f7, 0x1e41241c01a81701406513, 0x14c0680380104541, 0x33c32c0500004542, 0x35c33c25c17406c278656f, 0x37435c17430845b5, 0x2ba63b41f41ec07400465c3, 0x23b40763b835c6, 0x16412417804045d3, 0x1fc1f41ec0442781e01d818016815013811810810007006003801925dc, 0x37c31c1301201105605, 0x1ec1ac0741c8040560b, 0x37431401c3301d81d01b0170148128a659, 0x36c3643701f01a01806664, 0x1941f81d81700700506674, 0x3743341d81d0180168138128108068038b6ae, 0x1f41ec1f81980e056c0, 0x33c33431c1741e818866da, 0x3681d81d0180168138128068038028a6de, 0x36c31c3201481301206700, 0x1f41ac1941d8050570a, 0x16c0441381180700386716, 0x27c17c134124114573b, 0x1f41ec14413c278070040038873e, 0x8406404c0041e01c81601488740, 0x4c0041d81d01c81801501480d09743, 0x32c31406c1a0120060674d, 0x13c134050008000575b, 0x36406c320300050020675c, 0x36435433c3140d41e01b81908760, 0x33c31c17413c3583501e81d81d01c01b01a8c762, 0x37c34431c1143281306775, 0x6c1701380204776, 0x1ac184138038477d, 0x1fc1ac13c1e01b0168110060040010a782, 0x19c1d81800500400006786, 0x740641f81e01d80f86788, 0x27c1fc1ac19c18c5789, 0x16c11c1c81b01a0148678a, 0x1f81f01c8148478b, 0x278238070068060038678c, 0x3601e01d8190170148128060010978e, 0x3641bc13c278070060040038878f, 0x1efaabc80700400100007790, 0x12411c1f01c81a01700407792, 0x1d41b41ac19006003801077a6, 0x7400c1f01c81881701481080c897ae, 0x37436c30c01c3501d01c81b01a0180060b7af, 0x3743681d81d01a0190180168138128108050040038010f7b1, 0x1f81e01c816014857b3, 0x33c3043281c81b01a867bf, 0xe406405402415012010008087cf, 0x19c1941d817007005067d1, 0x1fc1bc1ac13c05000067d2, 0x31c31413c17005057d3, 0x3203101b81b01a019018077d4, 0x31c3101e81c01b81b01a019018097d5, 0x31c31437817014812805077d6]
private def patchWords4_1 : List Nat := [0x2401c00c1a0180120118108100080a7d9, 0x14412436031830857db, 0xe40a41781681501281080d087e0, 0x1ac17c1041c81b014812077e3, 0x3243683101e81c019018877e4, 0x3043483281c81b01a818807003897e6, 0x37c3641d81d01b01a0190180170128118108068050e7eb, 0x35432c1d01c81a81501481280c897f8, 0x35406c2582000505806, 0x13c03400c1b01a81881300a88809, 0x44368350308138118070060038018a81f, 0x1fc1bc1ac1d80500006822, 0x13c04c04402c01400c1e81c01901881701301080e8e830, 0x19c15413c1b01a85834, 0x1fc1cc1c419418c184198070060038018b845, 0x17414406c1b81a0138060784f, 0x640243683281e81a8685c, 0x16c03402401c2780680600388861, 0x33c1cc18c18417c11c368330328038a86b, 0x2741f41e4174278060686d, 0x6c1a81a01401381200607879, 0x33c174368328140128687a, 0x13c3303281b01a80500080008880, 0x3141fc06c3483283201a81a01209882, 0x3241fc1f41bc17c06c3783683503281a81a01101081000600091883, 0x37c37431409404c0141781701489889, 0x32430c1bc06c3783503483281a81a0120060c88f, 0x12406c1701380385892, 0x1441241e01b8138110038018889c, 0x33c32c30805000800068ad, 0x35c33c33413c05000068b4, 0x36c35431c3301b01a019078b5, 0x14411c11435034832014878b6, 0x1fc19c13c12011005002000088b9, 0x1ec19c03c38bb, 0x1fc1bc17c3483303281b01a0190120110b8bd, 0x3683101e81c01b819015014810898be, 0x1f41ec0441f81d058bf, 0x35432c31806003801868c0, 0x1fc1f41e419c17413c06c06088c3, 0x35436831016814013811078c4, 0x6c03c28c5, 0x12c06c17813806005068c9, 0x37435431816814013811006001898ce, 0x1f41dc17438d3, 0x1bc19c3583403303281b0150148108a8d6, 0x1d419c17413c06c29827827005098d7, 0x25c17413c06c27858d8, 0x1a412411c1e81a812810878d9, 0x1f41d417419806001868da, 0x37436430c30413c3503303281b01a019013006005001800908e7, 0x27c1fc1ac19c02801868e9, 0x19c1843483303281b0190168138110038b8ed, 0x3743641f41dc2f807006078ef, 0x1f41ec1f806048f6, 0x17406c1f813806058f7, 0x14412432831830858f8, 0x6c19818000848fb]
private def patchWords4 : List Nat := patchWords4_0 ++ patchWords4_1
private def patch4 : Patch := patchWords4.map (unpackEntry 12 12)
private def chunkGoal4 : Prop :=
  ∀ (v : Nat → Bool), tree4.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch4, CheckpointKernel.validCl v e.2

private def chunkCheck4 (trace : List Nat) : Bool :=
  checkChunk 12 4095 85 768 tree4
    (CheckpointKernel.BitStream.mk 0 0 trace) patch4

theorem chunkSound4 {trace} (h : chunkCheck4 trace = true) : chunkGoal4 :=
  fun _ => checkChunk_all h

private def tree5 : Clauses := applyPatch tree4 patch4
private def patchWords5_0 : List Nat := [0x6c1005, 0x37c31c1b01a01901781501488014, 0x2bac1e01d81b00305017, 0x2f9c06402401c1701481280700509020, 0x36c36417012010050a9, 0x2fc24420c1fc18404c03c278268168050018c0b9, 0x1fc1741e807005004804000880cf, 0x2d828005004001800060db, 0x13c13402830f4, 0x1f41ec0600304149, 0x1e41cc1c4134050514c, 0x1741e81681280280106156, 0x2f41d41c41f0180050040000816f, 0x174050040028008518c, 0x36c33c13c3781500406191, 0x1fc1f41e41c418413c04c1e81b8198190130050000e194, 0x32c3040600384198, 0x1ec1e41cc1a0170120100719b, 0x35432c13c1d01a818815008881a4, 0x1e41a018017015012010071a6, 0x1d41c418416c1f007061a9, 0x37436c3601d81c01b0150148120060018b1b3, 0x37c36c31c37017014812071f7, 0x13c13402c1a017016812071f8, 0x13c13403c3202, 0x37c31c1b01a0190521f, 0x1f81f01a01701481201007225, 0x1ec1f01a01701481201007227, 0x37436c0441f01c81b01a0060822d, 0x3703181701281181000600388235, 0x1fc1941281180280186237, 0x1fc3703181c8170138118100060038018b239, 0x32c3241601381100500007247, 0x37c32c1b01a01901181081008257, 0x37c32c1b01a0190150120100825b, 0x3143301d81b00480300287261, 0x28c1fc1f418c0705266, 0x32c13c1f01a0190180178168060038a268, 0x1b413c13402c1a01701207283, 0x37835005004842a5, 0x29c1fc1ec1d419c05062a6, 0x3543341fc19413c11c11402400c3181d01b01a81a018817013012007132c1, 0x35408c02400c1d01b01a0150130120a2c3, 0x33c3041c81b01a852e2, 0x7405400c1e01b019006072e4, 0x1fc1ec1e41d413c1c81a015005092f6, 0x1f418413c13402c1f81a01701209305, 0x13411c0503328, 0x1fc19418c1e81d81c8198168138120070040028018e32b, 0x35c1fc1f41100600400300108341, 0x30c06403c1f0070008000734e, 0x13c1e0198060038018636b, 0x2bac1ec03c17010003000073a7, 0x34433c2441e41c421006003801093bb, 0x37416c1e01b0178150130060050030000b3dd, 0x1fc17c1341f01981806410, 0x35403c0343081f01c01700700409418, 0x6402c150120100544a, 0x36432431c30c0a4160118108844e, 0x1ac1a4060346c, 0x32c3241f01a81a01701281200f09470, 0x541f01b81a0190038020748c, 0x36c35c3701701481206498, 0x37c32c1fc1ac1a0549a, 0x35413c00c1d01b01a81a0188150130120050c49e, 0x1fc19418c18416c2882781d0070060050048040008000f4a2, 0x1dc18c10c34ad, 0x35434416c27806005004074bb, 0x32c32406034c0, 0x36c1d81b01a8198188180170118100030028c4cb, 0x1741f813807005054e1, 0x1fc1b41ac104170070048040030028a50d, 0x3543341fc19418416c13c02c02400c3701e81a81a01701301100512510, 0x3703181f01a81a01981701200609512, 0x1fc1ac1e01d81b0178170168128070028b522, 0x3743541e01b01905547, 0x1f403c0341e81d01806551, 0x19c12c1b8038456f, 0x36c3341981801181006570, 0x13c13437031817006005075a7, 0x31c2fc2d429c17815005075b4, 0x2e42c41b019006004003001085be, 0x32c1ac3781e81b01a0190180168150050b5d3, 0x1fc17418805004000865d7, 0x1741f018005004000065db, 0x32c1fc1f43203001e01b0180150120108100c5e9, 0x33430c1b819813811805075ea, 0x1f41ec1cc0e406405404c01ebb01a01801781501480a0f5f1, 0x3341fc19418416c13c02c0243701e81d0170050038e5fd, 0x14411c1d01c81a015065ff, 0x27c1fc1740700500400080008600, 0x1fc17403c070050040008760f, 0x40413c1f01c81a85621, 0x1cc19c11c01c1b0190178130040030a629, 0x1f41ec14413c2780400387656, 0x36c31c3701f01c81a06663, 0x3303201d81d01b01a81a0180160138130110060050038f6a8, 0x6405403c1f01c017007000886c2, 0x37c27c1fc17c1043683503303282902881f01b819817016813005126c3, 0x31413c37017011805066da, 0x35432c33806005003801076df, 0x16c27806005004003866e1, 0x6404c03c01c07056f1, 0x16c13403c12803002866f3, 0x36c32c3243001d819818076f6, 0x4c01c1e01b81900400380008703, 0x2e42c4358330060040030770d, 0x13c1c81b01a8130570e, 0x36c3341743181d01a0180160138128118070038008e70f, 0x4042fc2dc25c17c04c03c2782702682181e81b01a81881681080500193720, 0x32c3041e01d81b01781680700389725, 0x1cc1e81a81681380400380288729, 0x5401c1e81c0190573a, 0x37c31430427c1fc18c673d, 0x1f41ec13c278040038028773e, 0x1ec16c1f01a0148100674d, 0x37c32c1b01a0190150108100060038018b74e, 0x27c1fc19c1740700380280188753, 0x1d41bc278268050038675c, 0x36c3641c81b01a0190180128118050028018c76f]
private def patchWords5_1 : List Nat := [0x13c2982582382180380187776, 0x1c41bc1ac1e8168150108777b, 0x32c3783681d81c01b0050038878d, 0x1c41840641f01e81a8170138070048008b790, 0x33427c1fc19418416c03c1e81d0060050048040000e7a4, 0x35433432c13c0d404400c1d81c01b0168118c7bf, 0x33430437803847e0, 0x36c35c1ec3001f01a067ef, 0x36c31c1c81b01a05806, 0x36c35c3701f01c81a06808, 0x2ba407400ebb04815, 0x37c334318118108100681d, 0x37c3341fc13c1c81a0120118881f, 0x1fc1b43183083005823, 0x1781681480600500486829, 0x37c3341cc1c417c16413c3603583181a0170168060050f82c, 0x1cc1c4278070060050048040882e, 0x27c1fc19417c124104684a, 0x23c1f41e42781b8168050038884f, 0x3381e81b81981481301200380189851, 0x3743340500084853, 0x3501e81d81d01701481200508856, 0x3043583403301c01b01a80408858, 0x2781d81d01b8198130070060050038018b866, 0x35c314114148486c, 0x1ec18403c3876, 0x7404c0441d81b81b01a0198130060050b879, 0x16412c0500200005882, 0x33c1fc1b41241d81d01a81308883, 0xb405403400c1d0188150108888f, 0x33c32c1d81d00505892, 0x1f41e41341b81680500387897, 0x1541341f01b819811868a2, 0x1e41cc1c413416805068aa, 0x1fc1f41b405000858ad, 0x3c0041e81b816813812878b1, 0x3301b01a81a013012812006088b3, 0x36c31c1b01a019017014812805098b6, 0x4c04400c1b819813811878c3, 0x3181b81a819813812811805000098c5, 0x1fc1742781e807005004000888c9, 0x27c1fc18414410c29021004003098ca, 0x36c31c32805004803002878cc, 0x16c10411006003001068d0, 0x37435413c1b01a81a0198190148118060038c8d2, 0x33c33032804804003002878d7, 0x4fc28c2d0280240200070050040000a8d8, 0x1f403c0341e81d018068db, 0x4c1e81b819819013811803888e1, 0x2ba403c36035834833032803088e2, 0x16c34033012804003001078e3, 0x34c33c1a0198180120118100060050040b8eb, 0x37c30427c1fc19418c68ec, 0x3343041b819813811805078f0, 0x36c3001a019818012011810088f5, 0x3443381b81a019813812011888f7, 0x27c1fc19418416c03c01c060050040000b8fa, 0x3543441b81a019813812011888fb, 0x36c35c17014812058fd, 0x1fc19418416c03402401c070050038010000c8ff, 0x36c35433c1fc1f41e41c419418417c16c13412c03402401c3401881381200700500400380119901, 0x36c3541fc1f41e41c419417c16c13412c3403280700500400380292902, 0x35433c3683401e81a8188170148120100040010d904, 0x16c1340141b81a8198188138128118a905, 0x35433c1b01a81301286906, 0x35c33c3281e81a8188170148070048a908, 0x4fc2f02802000700006909, 0x16c3401e81d81c0040690a, 0x1fc1f419418c18416c04c03c278060050040c90b, 0x1fc1e41c419416c13403c02c1d81d01b01a0100060040f90c, 0x1c418416c2782681e81d81d01b0070060050040030000f90d, 0x2441c419418416c2782681e81b0070060050040030000f90e, 0x27c214200070018000690f, 0x20c2182000700180006910, 0x35c1fc1f41b43683281e81a8170150120100c911, 0x2fc2dc2942800700180007912, 0x1fc1b41901101081006913, 0x1741f81680604914, 0x1fc03c3703281f01a8168060030010a915, 0x35c30c1341701481200107916, 0x3343001f01d01800700500008917, 0x34433c1e41c416c2780600400389918, 0x18c17403c1800500400300008919, 0x1f4174154180050040000791a, 0x1d41c4178168050040691b, 0x2f41f41d41c4280200050040000991c, 0x1ec1dc03c391d, 0x1c41bc180050008000691e, 0x1ec1c0180040000591f, 0x27c17c10c1041f01b81981708920, 0x1d41c41841f01680700600500409921, 0x17c10c1f01e01b8198170168128070060050040010e922, 0x1fc1d41c418416c04c03c01c070060010b923, 0x1d41c416c2780700600500408924, 0x1c41a41841f01e8170070050040018008000c925, 0x37436c1e01b01601306926, 0x2ba41c40641f01a0180170070050008000b927, 0x36c31430427c1fc18c0600488928, 0x33c30c1e01d8198130120110070050040028c929, 0x1fc1ec17402c1f0050040792a, 0x1cc1bc270220070048038020892c]
private def patchWords5 : List Nat := patchWords5_0 ++ patchWords5_1
private def patch5 : Patch := patchWords5.map (unpackEntry 12 12)
private def chunkGoal5 : Prop :=
  ∀ (v : Nat → Bool), tree5.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch5, CheckpointKernel.validCl v e.2

private def chunkCheck5 (trace : List Nat) : Bool :=
  checkChunk 12 4095 85 768 tree5
    (CheckpointKernel.BitStream.mk 0 0 trace) patch5

theorem chunkSound5 {trace} (h : chunkCheck5 trace = true) : chunkGoal5 :=
  fun _ => checkChunk_all h

private def tree6 : Clauses := applyPatch tree5 patch5
private def patchWords6_0 : List Nat := [0x3c0342002, 0x3181f81d81984004, 0x36c26c25c1d81d01b0170138118050030b005, 0x28c03c2c02b02800400007007, 0x2f428c1f41d42800500007011, 0x3c2d82b0280050040000701a, 0x174008202e, 0x35433419c15413c12411c07404c01400c1b01a0190180f040, 0x27c08c04c02c01400c178170118080060038018d043, 0x2bc405403c3095, 0x25424420c044278200070060050000a0af, 0x2d425c25424c20c044280240200070008000c0b0, 0x2f800820b5, 0x20c1fc18424007004000070b7, 0x2f41ec1d41f018005004000080bf, 0x3781e01d81b017817016807080c0, 0x23421c27805040c2, 0x17cc0757d030c8, 0x25c27823807003850cf, 0xb408427826823850de, 0x37436c1b01a019006001870e2, 0x2ba41ec1f81d81d019818007003090e3, 0x18418816805004800800070e5, 0x4fc27426c06040e8, 0x1c41f81e81d007004003870ef, 0x27417416427806050f0, 0x1fc16c1f01e817004860fe, 0x2ec2dc2f827024850ff, 0x2cc2841040480085100, 0x3743541f41d41b05101, 0x2dc2f80700500385108, 0x31c19418c13c014358300180170060a147, 0x8c0041781380600386148, 0x27c1f41e416c13c11c2a8228070060038028018d14a, 0x2542f82680700605150, 0x4fc13c298238218070060050038018a153, 0x1781680500400385158, 0x1f41dc1d41e80480280087159, 0x1f81e81683160, 0x1a41e81a80400280086162, 0x1781681380384164, 0x27c17c1741380600500380188169, 0x1e41d4070040030028616e, 0x3783680500400385171, 0x1f41b4188050008518b, 0x19418c1e81d81a8198168138120070040038028018e18c, 0xb40540340041d81d01807190, 0x1781681400404193, 0x1f80600483199, 0x27c17c12c11c048040030028819f, 0x5042e82a822802851a2, 0x1fc1d4174160138118070048040030028b1a3, 0x2e02b826826023821821007081b0, 0x2f827827026807006061b1, 0x25424417816805004061b2, 0x1b41c01a807004002861b8, 0x1ac17c27812812004804003002891bc, 0x2f41f41ec1d428805000871f0, 0x3181d819806004003801801081fe, 0x30c1fc1cc18c3603303201b81b0170138120050d206, 0x17c17416412c278070060028018921b, 0x1f01e81c01a8198170168128050048020b220, 0x1fc1f41841e81d0190070060050048008000c22e, 0x1fc1b01301281200300280208231, 0x22c16412c278060523a, 0x6405404dfd00700186246, 0x2cc29c2a80400285248, 0x37c31c1b01a01900506253, 0x32c1381201100600500007254, 0x2f82e80500400385255, 0x17dc074054060038018625e, 0x2f41f42f82d81d8198060018825f, 0x2742642e82d00505267, 0x3643383101681381201107274, 0x4c1e81e0198190188060008827e, 0x10c3703481481280606289, 0x13c278168070060050038008828a, 0x4fc5002f0329d, 0x184168050048038008000729e, 0x1ec03c01800042a1, 0x31c1fc1f41b413c0043381b81a8028a2a9, 0x36c35431c1b01a019005072ac, 0x36c33419413c1b01a81a0198180170130060038010e2af, 0x27c18c13c1e81b8170168060038010a2b0, 0xc34033032031003001072bc, 0x36c30427c1fc19418c13c06003892be, 0x27c17c15411c2882081c01b01a8130a2d1, 0x29828007001800800062d9, 0x37c30417c07001800800072e0, 0x13c36033017006003001072ec, 0x1dc19418c13c1a817062f1, 0x31c27c13c3002882081e81d01b01a81a018016806005003902f5, 0x1fc17c11c1e01b0190060018008930f, 0x19416c13c1341a01806311, 0x36c31c1f01d01c81a0170130120050a320, 0x1a413c11c3381e81b81a8198130038018b322, 0x2e42d42800700400006324, 0x2ba405404c03c432b, 0x26c25c23c1dc038532d, 0x168110108010008534b, 0x3743241f41d41e01d81b0060050008a34e, 0x168128108028008534f, 0x1681501080500085352, 0x32c13c3683181d8198178060040038018b353, 0x1681381100380105358, 0x1681401100400105359, 0x27c17c174138070060038028018935d, 0x1681401280400285363, 0x1781500500484367, 0x178168150050436a, 0x1f81e81b8038436c, 0x1f81e81c0040436e, 0x1fc1ac12c050000536f, 0x35c34c1141e81b81901701481209370, 0x16c1b01a01901801106374, 0x1e8190188010008537d, 0x1e81a81880280085381, 0x1e81d01880500085384, 0x1e81b8190038010538a, 0x1e81c0190040010538b]
private def patchWords6_1 : List Nat := [0x1e81c01a80400285396, 0x1f81e81d0050439f, 0x27826823803843a2, 0x27824007004043a5, 0x37c3701b01a0190180170128118050a3a6, 0x34c33c04000043b0, 0x32431c33803843b1, 0x31c1fc1cc1a413c06400c3583001d81d01a8198180170f3b2, 0x26822820802800853b5, 0x1fc16c0441e01b0190070060048008000b3b8, 0x26823821003801053bc, 0x26824021004001053bd, 0x1ec1cc0640041e01d819809883c5, 0x26824022804002853c8, 0x35c26c25c23c03853ce, 0x9c1681401301100c009073cf, 0x27826825005043d3, 0x2f82e82b803843d6, 0x2f82e82c004043d8, 0x2e829028801000853e6, 0x2e82a828802800853ea, 0x2e82d028805000853ed, 0x2e82b829003801053f1, 0x2e82c029004001053f2, 0x32435005004800800063fd, 0x13411c02c1781681386403, 0x32c31c1240743383301f01d81b8198180130038030020f404, 0x2f82e82d00504406, 0x3783683380384409, 0x378368340040440c, 0x3683103080100085419, 0x31c1a41240741d8198148130841a, 0x368328308028008541c, 0x368350308050008541f, 0x3683383100380105425, 0x3683403100400105426, 0x3683403280400285430, 0x37c3042fc27c2f00700007437, 0x378368350050443b, 0x1842902882802782081d81d01a0198070060050048008001043d, 0x36c35433432c32419c15413c07404c01400c1b01a0190168118111244c, 0xe40641d8198180098018745a, 0x36c35c3181481281080700380189465, 0x1bc0443681f81d81b0198130060028018b49c, 0x2fc2d429c1d01a0198120050020018a4a1, 0x1fc1a412c05403c3301b0160108040030b4ab, 0x36c37032007004802000074b3, 0x1e41c418402c3181f81d0198060040038030010d4b8, 0x35c1b8190170150148128120108040038010c4b9, 0x37c1b01a0190180128118050028018a4c4, 0x37c35c30c3681e81b8190148130120a4ca, 0x23b63b800834cc, 0x37413401c3301e81d81d01b018817014812812006003001104cf, 0x4c03c01c16814011064d6, 0x37c31c3481c81b01a005074da, 0x15413c27807006005003874db, 0x1f41d411c3303203103001c01b01a8180050020d4e1, 0x33832017813803802064e4, 0x36c37837007006005004804084eb, 0x3743443043303101d01c8188060038030010c4fa, 0x1fc1343701f007005004874fc, 0x34c31c1401301100506501, 0x1241680280084502, 0x21c1fc1ec1d419c0506508, 0x178138060040038018650f, 0x14c0380103541, 0x1bc0740441f81d81300600188546, 0x3701e81b8190170168138070060050048000c55f, 0x27825005004845a9, 0x5401c1d81d019818008075b0, 0x32c13c3683183101d8198060040038018b5c9, 0x440241d81c01b01a01301200b095ca, 0x37c32c3181d01a018006003801895cc, 0x32431c1d81c01b01a8130120110050038b5d7, 0x11c1781681080e809008805085e0, 0x37435c16810800855e6, 0x15412c11006003801065f1, 0x40414427816805004804003885f5, 0x12411c04035f7, 0x34c34413c3503303281d01a0190180050038028020018f5f9, 0x12402800835fa, 0x3c00c17814004055fc, 0x34433c2780700600400387600, 0x16c2f82d00504603, 0x1741540441f8070560f, 0x1e81881681080085614, 0x1e8190168110010561a, 0x7400c0043181d81b00400380189625, 0x1e81a81681280285627, 0x1e81b8168138038562d, 0x1e81c01681400405630, 0x1e81d01681500505636, 0x3783681781684638, 0x27c13c074328318198170148060040038018c63a, 0x2ba427c11c07402c014060763b, 0x36c1fc19c13c0143583503183001f01d01901301100500380191642, 0x3683081681080085646, 0x368310168110010564c, 0x3683281681280285657, 0x368338168138038565d, 0x3683401681400405660, 0x37c27c11c074368358340328060040a662, 0x3683501681500505667, 0x2f82e82782684669, 0x3683081e81880085677, 0x3683101e8190010567d, 0x3683281e81a8028568b, 0x3683381e81b80385692, 0x3683401e81c00405695, 0x3683501e81d0050569b, 0x34433c32814812810866a8, 0x1fc19418c1f01b0140130128070038018b6a9, 0x2e828826820800856ab, 0x3743341d81d0180168138128108038a6ae, 0x2e829026821001056b0, 0x27c1fc1f41ac16c13c11c070060038028018c6b4, 0x37436c32814813012806001886ba, 0x2e82a826822802856bd, 0x36c31c32814813012866c2, 0x27c17c12c29828821820876c6]
private def patchWords6_2 : List Nat := [0x1ec19c16c14810006003076ce, 0x2e82d026825005056cf, 0x3681d81d018016813812803802896de, 0x35c26c25c1e42781680600388709, 0x1f41ec2f8268070570c, 0x36c13c328128070060028018870f, 0x640540480184717, 0x37c32c31c27c0280186727, 0x13c168028008472a, 0x13c074328168128060028018872e, 0x3641ac13c11c3703283201a0170128050038020d738, 0x3041f81781701300700500308744, 0x14c1780383747, 0x1781380700384748, 0x2bb403c378358040574b, 0x36c35c3341ac17411c328168148130128108050038020f774, 0x1c41e8190168138110108038877c, 0x1f41ec2782380700386780, 0x278238070060038578c, 0x4042541742782381680700500389793, 0x3681e816837a0, 0x4c0141c81b01901481301100b097b0, 0x4001f827b6, 0x7ec11c0b407401417816810808897c8, 0x4c0041d01c81a01800d00a087cc, 0x1d41ac36033831019067ce, 0x441f81d01c816814867d0, 0x7f47f80e837dc, 0x16c27824004047dd, 0x37c34c31403c36834004003087e7, 0x2c02a807004003002867e8, 0x37c3641d81d01b01a0190180170128118108050d7eb, 0x32c13c0443603501d01a0190180038a7ee, 0x17d57d827f0, 0x180d81003037fa, 0x3543581d81c01b0170138070060040038010c7fb, 0x1c419c13c1e81d01b01a81a005097fc, 0x27c18417c11420816867fe, 0x13c3603283180600380187813, 0x1fc5fc80183817, 0x31c13c3281401300506821, 0x23be3c00383824, 0x27b67b8028382f, 0x27ce7d00503833, 0x37c13c3483281305839, 0x2baebb0030383f, 0x1bc1b419c0504840, 0x2bbebc02842, 0x2fa6fa80503850, 0x1dc1cc19c1b81901401301100389860, 0x16c03402401c2780600387861, 0x36c3341fc1ac13c0443583501d01a0130110050018e86e, 0x1f81781680700605878, 0x1f41b81981681601381180388881, 0x1f41e41681500505888, 0x278060050048040038688a, 0x4041e412c1a01801501007897, 0x36c35c3700700480206898, 0x3341fc1ac13c3583503281a0130110050018c89a, 0x17805004804003858a4, 0x33431c05038c7, 0x3583303181d81d01c01b0160138118108050c8c9, 0x27817805004804058cd, 0x14c11c17804048d4, 0x27826805004003858d5, 0x13c3683281e81c01b804003888d9, 0x16c11c02401400c004370328128070050040038d8da, 0x36c33430c1dc1cc13c00c1a0180050040038018d8dc, 0x5401417013811803868de, 0x1f41b416815005058e0, 0x36c33413c1d81d0180108070038018a8e7, 0x14c1442b02a804804003002888ee, 0x4041742780500480400387900, 0x17c134198188180100692b, 0x12c05403c3301b01a81a0040030992d, 0x27c17c12c288208028008792e]
private def patchWords6 : List Nat := patchWords6_0 ++ patchWords6_1 ++ patchWords6_2
private def patch6 : Patch := patchWords6.map (unpackEntry 12 12)
private def chunkGoal6 : Prop :=
  ∀ (v : Nat → Bool), tree6.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch6, CheckpointKernel.validCl v e.2

private def chunkCheck6 (trace : List Nat) : Bool :=
  checkChunk 12 4095 85 768 tree6
    (CheckpointKernel.BitStream.mk 0 0 trace) patch6

theorem chunkSound6 {trace} (h : chunkCheck6 trace = true) : chunkGoal6 :=
  fun _ => checkChunk_all h

private def tree7 : Clauses := applyPatch tree6 patch6
private def patchWords7_0 : List Nat := [0x3c1000, 0x441f01b81a01980706002, 0x3743583301d81d00600500308003, 0x40500480084005, 0x3743501d81d01880500087007, 0x1c2781f01a01980600500488009, 0x1781680600500485018, 0x1cc1f01a8170138070040028801a, 0x1f41ec17c09c06403401c0041201100a0090c01c, 0x1d41bc278060050048601d, 0x1f41b40500084029, 0x37c3301d81b01a8178138030028020a02a, 0x1bc1b41e8070050008602c, 0x41380500084033, 0x17c3301f01b01a81a0180170120060a037, 0x1cc1bc278060050048603a, 0x13c09c1d81c01b01a8180130120080a03c, 0x640041a8050008503d, 0x1f0180100070050040000703e, 0x17c14411c1c81b01a00507048, 0x27c17c114288208010008704b, 0x1fc1f41b41940500006095, 0x27dc06404c04403401860aa, 0x1f81f01e817040ab, 0x17806005004840ad, 0x1fc1f41a404c1e806005000880ae, 0x17c13419818818050af, 0x1f413c1e81b818806005004800890b0, 0x1fc1b41241a804050b1, 0x32c1f41d81a013812011006005090b2, 0x1d81d01c019818008060b3, 0x41e81a805000850b6, 0x1f41dc17c1b01a81a019812810890b8, 0x1f41ec27805004804060b9, 0x31c1c81b01a019005004070ba, 0x1f41ec1a418c06419818008080bb, 0x36c33c33419818818060bc, 0x27c1fc18c18412c04003070bd, 0x3683081e81a819018805070be, 0x14411c1d01c81a050c3, 0x37430c1b01a013012006005000890c4, 0x3703401b01a0190180170128118070050040c0c5, 0x1f41dc1e801000850c6, 0x1ac1a413805040c7, 0x33c3583301e01d81c81c01b01a0060a0ca, 0x4401c1e818804800860cc, 0x3441443603181e81d01c8168138118050048c0d0, 0x1ec1bc16c10407406404c0041f01d81d01a0180d0d1, 0x37c31c1a019012011060d2, 0x1ac1f81d813805050d5, 0x3381e01d81b017016813807080d7, 0x1fc1cc1bc04003000060d8, 0x3440c43301b01a01301200b080d9, 0x27c1fc19418401000060db, 0x4041e41c412c18015010070de, 0x3181a819818012811810006080df, 0x1ec13c04c01c1a818806005000890e1, 0x32431c05004040e3, 0x13c17007004802850e4, 0x34c33c1d81c004050e5, 0x34c33c1d81c018050e6, 0x2fc27c1fc18c18417c1b81a0138120a0e7, 0x1ac1f81e813805050e8, 0x37c3341fc19418813012011010090e9, 0x6404c01c00840ed, 0x11c2a81f01a0190138070028018008a0f1, 0x3303281c01b01a81a0130120060018008b0f2, 0x35c32c12c11040f7, 0x1ec19416c12c01c1d01a0170120060010b0f8, 0x1fc1b41ac11010050f9, 0x2fc1fc1d41ac19c16c11c050040028018b0fa, 0x4c01c1e81c019050fb, 0x1ec1cc1a418c07406400470fd, 0x32c1201101000600506100, 0x1ec16c1f01a81a01701481180609102, 0x3743581d81d01c00600500400109103, 0x35c1281200100085104, 0x27c1fc19418c16c13c1341a08105, 0x12c3181d81a81981100280188106, 0x32c3701701381200600500008107, 0x31c1d81c01b01a81a0130120110050a109, 0x1d81c01b01a81a0198170148138130120110050028018f10a, 0x3781b01a8178150138130128050910c, 0x3743543681681401381107111, 0x32c1ec16c0641f81f01d81a0170120050b146, 0x18c04c01c1e81905147, 0x1fc18c13c288168060050040010008a14d, 0x1f81e80483150, 0x27c1fc1942882080100087154, 0x1d41b41f0070018515a, 0x1cc1c418c1340600500187162, 0x1f41cc1e81d81c01b01a81a01981701501481201181000600500192165, 0x33431c378150148120040718f, 0x33c32c3781501481080407192, 0x36432c1501201005194, 0x33432c3781e01d81b8198150148120100040c1b0, 0x2902802102001d81d019818008091f4, 0x2fc29c17c12c170070018000820b, 0x32c12c3383101601106223, 0x33432c1443781e01d81b8198160148138120100040e248, 0x34433c3343783501e81d0188070048a26b]
private def patchWords7 : List Nat := patchWords7_0
private def patch7 : Patch := patchWords7.map (unpackEntry 12 12)
private def chunkGoal7 : Prop :=
  ∀ (v : Nat → Bool), tree7.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch7, CheckpointKernel.validCl v e.2

private def chunkCheck7 (trace : List Nat) : Bool :=
  checkChunk 12 4095 85 768 tree7
    (CheckpointKernel.BitStream.mk 0 0 trace) patch7

theorem chunkSound7 {trace} (h : chunkCheck7 trace = true) : chunkGoal7 :=
  fun _ => checkChunk_all h

private def tree8 : Clauses := applyPatch tree7 patch7
private def patchWords8_0 : List Nat := [0x13c0041b00504002, 0x40500083005, 0x640040503007, 0x32c1a0190180060050601c, 0x36c13c3281680600280187021, 0x41b01a01901300506023, 0x1a413c1e81a8168502a, 0x19c18c13c11c00c1e81b01a8170050028b030, 0x36c3243281b01a0190170128118060018b031, 0x13c07400c1b01a01901701681180a8a032, 0x32c3783680504033, 0x1d404c01c1e81900106035, 0x33416c12c00c1e81b01a81a0170138050030028020018f038, 0x13c1d81c01b01a8198180130120080a03c, 0x1ec13c1f01a8170118603d, 0x13c3603281b01a0190060050018903f, 0x36c13c1c81b01a81a01980500189040, 0x1fc1ac01c1e81d81b01a01901701681481281080600500110043, 0x1ec19c1481301205044, 0x19c13c01c1e81b01a0190170130070060050010d045, 0x1dc18c1980700185047, 0x1ec13c1c81b0130040604a, 0x114170138070028018604b, 0x1ec3181f81981485079, 0x1ac1940503085, 0x3343683181e81d81b81a8198188148130120018d086, 0x1f41d41c41e801050aa, 0x13c0741f81e81b017006005080b6, 0x16c1d81b01a8198188180148130128060050040010e0bb, 0x36c32c14404c01c3501e01d01a819819018818017016014813813012812011807005170c4, 0x1ec18c06401c0041d81b01a8170148138130120070040f0c7, 0x32c1b01a0190110108100070060050018b0cd, 0x17c1c81b01a818814812870ce, 0x7400ebb01b01a013012070d1, 0x1ac1f813805040d5, 0xc1b01a0178170138130120060018a0d9, 0x37c30c1b01a013012060e1, 0x1f41c41e81d01b01a81a018817014813813012011005004804110ea, 0x1a416c12c00ebb01e81a8138050040028018c0ec, 0x36432c1e01a819816012811809890ed, 0x1cc17c11404401c0041a0190170050a0f3, 0x1b418c07030fa, 0x1ec1cc0041d01b01a0190180168108050040010d0fb, 0x4401c00c17014812060fd, 0x1cc1e81900400105105, 0x34c3183081e81b8198188180148130120018c108, 0x13c1341d01881805109, 0x32c1e01d81d01b0138070050010910a, 0x1ec1ac1841f0148510d, 0x4c0141e01b81901781601481301080e00b8c112, 0x3343042113, 0x1c81b01a0190180168138118050028018b146, 0x3341fc1f413c1343681c81b01a0170120060050d14b, 0x36c16c3601e01d8198148130050040a14d, 0x42781b01a0190180170168050018a153, 0x1ec1a418c13c1f81d81b0190170130120050c154, 0x1ec1f80700604159, 0x1f41ec16c278070050040715b, 0x1fc1ac18c16c11c028018008815c, 0x1ac0042781b01a01901680500189162, 0x1c41a413c0600185165, 0x16c11c2a8288028018008716a, 0x1ac1f81e8050416e, 0x36432413c1141e81d81c01b0190180170b176, 0x16c12c01c1a0190180617b, 0x27c07402c01400c0041b01a0190170128118060018e17d, 0x13c2a8288028018008617e, 0x1e41cc11c0740041d81b01a81a0198170130050018e184, 0x27c1340041681380500187185, 0x1ac13c06404c01c00c0041e8190170168b18b, 0x18c1e8190040010518c, 0xcc04c0140041901801101008193, 0x1ec1dc1ac13c00c1b01a0130070919c, 0x32c12c1d81d0160110050719d, 0x36c17c3583303281d8198188180148128b19f, 0x1741f816807005051a0, 0x3641fc1f41dc1ac19c13c328170070060028018d1a1, 0x1dc1cc1e801041a2, 0x3643441d01a005002061a3, 0x1f41b41841e805051a8, 0x32c37835817813805061a9, 0x1a41b019016014013011071ab, 0x36c31c16c13041ac, 0xcc04c04401400414011010081ae, 0x1f43203101e8188170130120110108070020c1af, 0x37435433c31c0d417013811881b2, 0x1941e817016815012811805081b4, 0x33c3103001c019018818071b5, 0x35433437007005001861b6, 0x40433c31c1f41bc17404400c1e818816812011010810005101ba, 0x33c3683101e81c01a819018805091bc, 0x1b418c1e831bd, 0x7401c00ebb041c6, 0x19c19416c05041cc, 0x36c3341f019818005061ce, 0x34c31c0cc04c0041d819818081d1, 0x19413c1e81b81a0198170168070060050010c1d2, 0x1bc19413c1e81b01a0198170168130060050010d1d5, 0x32c1e81d81d0170148120060050010a1d8, 0x1941741e815005051d9, 0x1841e81b01a0190170168138118100060050030020018f1db, 0x16412436834032816861dd, 0x16c06404c0041d81d01c0198188180178150148130108f1df, 0x12411c11405041e5, 0x3541f41ec19413c01c2781a0070060050b1e8, 0x1d41ac19006001051e9, 0x17413801031eb, 0x35431c1d81d019818008071ed, 0x36c31c1b01a005003002071f0, 0x1ec1ac01c00c1c81a00500108203, 0x1741e81901884207, 0x3683281681380280106208, 0x36c34c16c1d8198180170148130120a212, 0x1dc1ac13c00c1e81d0188120070050028018c21e, 0x1ec1dc1ac13c07404400c1a0190188170140130110e222, 0x354378178170140138130110822d, 0x13c328168118028018622e, 0x34c33c3583283101a0190188180148128108040d232, 0x1ec1dc1f8148423a, 0x36c3241d8198018523d]
private def patchWords8_1 : List Nat := [0x1ec1dc1a01701481206240, 0x1ec19c1a01481301206244, 0x36c1d81981701481301200188259, 0x32c1fc1ac368050525a, 0x3741ac13c11c06404c0043283181d81a0198190188180170120019225b, 0x1ec13c1f81b81a0190170130120050a25d, 0x12c1b01a01901801386261, 0x36c34c3143181d81981807265, 0x37c3341981881800506267, 0x36c3241e01d81c81b01a0170118100a26a, 0x12c3301d81b01a80300287277, 0x33417c134138050018627e, 0x3341d8198188180170148120050040a281, 0x1bc3303281e01d81c81b01a81a0190150120050020e284]
private def patchWords8 : List Nat := patchWords8_0 ++ patchWords8_1
private def patch8 : Patch := patchWords8.map (unpackEntry 12 12)
private def chunkGoal8 : Prop :=
  ∀ (v : Nat → Bool), tree8.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch8, CheckpointKernel.validCl v e.2

private def chunkCheck8 (trace : List Nat) : Bool :=
  checkChunk 12 4095 85 768 tree8
    (CheckpointKernel.BitStream.mk 0 0 trace) patch8

theorem chunkSound8 {trace} (h : chunkCheck8 trace = true) : chunkGoal8 :=
  fun _ => checkChunk_all h

private def tree9 : Clauses := applyPatch tree8 patch8
private def patchWords9_0 : List Nat := [0x27c1fc19c1740700280187000, 0x40502002, 0x32c0502003, 0x1fc1e81a01801280506005, 0x36c3343181701181006007, 0x4401c1f01a01800006009, 0x3241fc3001a01801280507018, 0x1f8050048301c, 0x134104201d, 0x13c1f81e81b01700600507023, 0x36c31c1fc19c1e8170148128050902b, 0x20416c13c1042785030, 0x1ec16c1a01000600306031, 0x13c1f81e81b01700600507032, 0x26c16c11c2000180006033, 0x1f01a81981801701180607037, 0x32430c3281701401280600508038, 0x3743541b01a01800700500208039, 0x27c16c114104288208138060803a, 0x4041741e8180050503d, 0x1ec19c3683283081a0180138130128a040, 0x1a417c1341281185043, 0x13c3383181981800180007045, 0x1fc1d419c1b0140130110704d, 0x32430413c328168130128704f, 0x1f41ec3381b0170168138070807a, 0x36c31c3281e01d81701481280609086, 0x36c32406001840a8, 0x1fc1bc1ac05000050b0, 0x17c12432831830850b2, 0x1b413c1341a017012060b4, 0x1bc13c18005004050b6, 0x36c3281a819814813012811880bb, 0x7402406000040be, 0x27c1fc1ec19417c104180170148070050040c0bf, 0x35431c27c21c20005002070c1, 0x1ec1a419806001850c4, 0x37435433c3301c01b019070c9, 0x36035813012011006001870cd, 0x25c27823807040cf, 0x7406404c1b01a013012005001890d1, 0x1dc1bc16c1a813812810870d3, 0x1a413c1e816840d4, 0x36c35416c3281d81b01a81a0198170148128118060050f0d9, 0x1fc1ec19c3303203101a070dd, 0x36c1e01d817014812010006080df, 0x6405001030e8, 0x1ec19818007006001800070eb, 0x3203101b01a019018060ec, 0x17816013806040ee, 0x1c41f81e81d007004060ef, 0x35433c16c13c11c10427805001890f3, 0x36c1dc278130120110060050040018a0f8, 0x26c16c16413406003060fb, 0x13c3683283101480400107100, 0x35c33c3281481281086102, 0x33c1641243683281681287103, 0x1fc0640241a01701381280500189107, 0x36c1ec170148120100060710c, 0x37c31430c30427c5111, 0x8c0041781380605148, 0x27c1f41e416c13c11c2a8228070060028018c14a, 0x1fc1741e8180138050614b, 0x378338178138414e, 0x6401c014170148128120050814f, 0x1a41e81b81381180186153, 0x1ec1dc11c3683281f01d01a0188170168138128d157, 0x1781680500404158, 0x36c13c064014338318198170128120050b15f, 0x27c16c1042882081380600108161, 0x36c13c3001801280700500188162, 0x1781681383164, 0x36c31c16c13c0645168, 0x31c3381381200205169, 0x3783680500404171, 0x19c17413c1241e81b01a8050817d, 0x1781701480484184, 0x3381b81383185, 0x36c3201a01800500480207191, 0x36c31c1ec18413c1681280508193, 0x32c3040603198, 0x368338168138419d, 0x36c1ec1943001d81a018005081a3, 0x3703381f01b807051a8, 0x36c3181e81a817013012811805091a9, 0x1741f81e01c814805061aa, 0x3383181b819801851b5, 0x12c10401c17041ba, 0x1ec12406433831817013812805091c2, 0x36c35c32817014812861ce, 0x27c1fc1bc17c14c11c1041e81a8128a1d5, 0x17013812007002051d6, 0x1ec1a436035831851d7, 0x13812011002001051d8, 0x31c31417014812805061db, 0x37c30c1fc17c11c1041e8188128108060050040d1e0, 0x36c1bc1941b01a0198170140138130120110060050018f1e7, 0x1f01b81a007002051ee, 0x37c30427c1fc3201e81a8130128110050040c1f1, 0x3181d819806004001801071fe, 0x1b81a01900200105202, 0x3383203100200105203, 0x36c16c170130100060018720c, 0x32c3181d81b8198018620d, 0x1ec1dc1701481205216, 0x3383201381200205219, 0x1b81a01381200205222, 0x1e01b8160138060522e, 0x1601381180600185231, 0x3703181701281181000607235, 0x1e81b81681384236, 0x1681381100104239, 0x378368338323e, 0x1f81e81b8323f, 0x3683381e81b84255, 0x27c17c12c1700700280187256, 0x2f41f413c2981980600187258, 0x370338170138070525c, 0x17dc074054060018525e, 0x3783703380704263]
private def patchWords9_1 : List Nat := [0x32c13c1f01a01901801781680609268, 0x370338320070020526f, 0x3703383180700185270, 0x2782602380604271, 0x2b82982382180185275, 0x2782682383276, 0x2782702380704284, 0x2702382180700185285, 0x2682382100104289, 0x13c278168070060050008728a, 0x2b82a0238220020528b, 0x2f82b8238328e, 0x2f02b8298070018528f, 0x2e02b82980600185292, 0x2702382200700205295, 0x2f82e82b83296, 0x2e82b82900104297, 0x1fddfe00503298, 0x23be3c0229a, 0x17e57e8229c, 0x1805808030329d, 0x184168050048008000629e, 0x12c10406032a0, 0x33831013811001052a1, 0x36833831001042a3, 0x1e81b819001042a6, 0x3383101b819001052a7, 0x17013811807001852a9, 0x33831813811801852ab, 0x1e01b819806001852ac, 0x36c33419413c1b01a81a0198180170130060010d2af, 0x27c18c13c1e81b817016806001092b0, 0x1b819013811001052b4, 0x3383201b81a002052b7, 0x1f01b819807001852b8, 0x1b819813811801852ba, 0x36c30427c1fc19418c13c06082be, 0x37836033806042c0, 0x36033831806001852c1, 0x36033816013806052c4, 0x1fdc05422c5, 0x13c37836014806052c7, 0x36033831006001052cc, 0x1e01b819006001052cd, 0x16013811006001052cf, 0x1f01b817013807052d1, 0x1f41b819816816013811872d4, 0x1f81b813832d8, 0x19c12c1b812042de, 0x10c12007002042df, 0x40417427805004804062e5, 0x40414427816805004804072ee, 0x27806005004804052ef, 0x27c17c12c0a809808806072f4, 0x27826805004042f5, 0x2f42e41f413c19806001872f9, 0x37c31c27c1f413c19807006001892fa, 0x17012004802042fb, 0x27c1fc19c17416413c07006001892fc, 0x13c1e01981880600186300, 0x36c31c3301b01a0190148128108070050b301, 0x1f41ec2782380705302, 0x1c41e81901681381101087304, 0x4fc1742982180700280187306, 0x4042541742782381680700508308, 0x2f417415413c2200700500208309, 0x27c17c174138070060028018830d, 0x13c2e0298060018530e, 0x1f41ec14413c278040630f, 0x3043483281c81b01a81880708313, 0x1ac1841383314, 0x1781380703317, 0x35432c3180600185318, 0x1fc1cc1c419418c184198070060018a31a, 0x19c1843483303281b0190168138110a31d, 0x1f41ec13c278070060050040831f, 0x3641bc13c2780700600407320, 0x2782380700604321, 0x1a413c11c3381e81b81a8198130018a322, 0x14c1782324, 0x14c0102325, 0x16c0441381180705329, 0x16c03402401c278060632a, 0x3681d81d0180168138128028832b, 0x1441241e01b8138110018732c, 0x1d41b41ac190060010632d, 0x27c1fc1f41ac16c13c11c070060028018b330, 0x1f41ec13c2780400286331, 0x13c3603283180600186333, 0x13c3683281e81c01b80407334, 0x16c2780600500405335, 0x2781d81d01b8198130070060050018a336, 0x15412c1100600105338, 0x3743443043303101d01c8188060030010b33a, 0x1e41c418402c3181f81d0198060040030010c33b, 0x54014170138118533c, 0x1cc1e81a81681380400287340, 0x13c1e0198060018534c, 0x32431c338334e, 0x37c32c3181d01a01800600188350, 0x15413c2780700600506351, 0x3381e81b81981481301200188353, 0x34433c2441e41c42100600108354, 0x34433c2780700600406357, 0x4c01c1e01b81900400007358, 0x1fc19418416c03402401c070050010000b35b, 0x13c298258238218018635c, 0x36c33413c1d81d0180108070018935d, 0x1fc19418c1f01b0140130128070018a35e, 0x36c35c3181481281080700188366, 0x37c32c1b01a0190150108100060018a367, 0x541f01b81a0190020636b, 0x34433c1e41c416c278060040837c, 0x1d41bc2782680505380, 0x8404c02c0041c81a8148128838d]
private def patchWords9 : List Nat := patchWords9_0 ++ patchWords9_1
private def patch9 : Patch := patchWords9.map (unpackEntry 12 12)
private def chunkGoal9 : Prop :=
  ∀ (v : Nat → Bool), tree9.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch9, CheckpointKernel.validCl v e.2

private def chunkCheck9 (trace : List Nat) : Bool :=
  checkChunk 12 4095 85 768 tree9
    (CheckpointKernel.BitStream.mk 0 0 trace) patch9

theorem chunkSound9 {trace} (h : chunkCheck9 trace = true) : chunkGoal9 :=
  fun _ => checkChunk_all h

private def tree10 : Clauses := applyPatch tree9 patch9
private def patchWords10_0 : List Nat := [0x3181000, 0x1380182001, 0x501002, 0x1e81382003, 0x36c1481301204004, 0x740600183005, 0x36c3783583501d81d01800608007, 0x740182008, 0x1381202009, 0x36c1f4138300a, 0x32c1241c81b01a81a0190170138040010b00e, 0x37435401c0604011, 0x32c3041601481305012, 0x1dc13c1a81981701200180108015, 0x1b40141a81981681286016, 0x1f401c1e81901501086018, 0x368338010301a, 0x1ac1f81e8070040501c, 0x33c3683481d81d0188180148130128a020, 0x17c1441e01b0130128110108040028018b023, 0x11c378368170148128120070040028a025, 0x1c1e81a81901281086026, 0x1fc1dc1ac01c4027, 0x1f411401c3681e81906028, 0x35c328170148128108010702c, 0x3683081e81d01a8188060010802d, 0x35433c064368402f, 0x34433c1fc19418c16c01c1d81d0128108060c030, 0x1dc13c1901701200106032, 0x16c01c3683401285033, 0x1fc11401c3683483201e81901209034, 0x1dc19413c1e81a81700107036, 0x33430c3683038, 0x33c30c01c3584039, 0x1c419c1a0150148120603a, 0x36419c13c1143581e81d81d01b01a0190180170130120f03b, 0x3741fc1ac19c368328028018008903d, 0x13c1341d01a0180120603e, 0x35432c0600104045, 0x37432c1fc1ac11c0441e81b01a0190130120028018e046, 0x1240641701280185048, 0x35c32c170120010504f, 0x3743641dc19c13c1240443281d01b01a01901800600180110050, 0x19c13c1b01a81680286051, 0x1cc184168138405a, 0x13c1b01a8030028505e, 0x1cc1bc0241981800006085, 0x1bc19c13c3683583403281b0168908c, 0x1c419c13c1b01a01801207094, 0x1c419c18c3503203001a0190060010a095, 0x35c32c1b01a019018060ac, 0x23c14413c27804050ae]
private def patchWords10 : List Nat := patchWords10_0
private def patch10 : Patch := patchWords10.map (unpackEntry 12 12)
private def chunkGoal10 : Prop :=
  ∀ (v : Nat → Bool), tree10.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch10, CheckpointKernel.validCl v e.2

private def chunkCheck10 (trace : List Nat) : Bool :=
  checkChunk 12 4095 85 768 tree10
    (CheckpointKernel.BitStream.mk 0 0 trace) patch10

theorem chunkSound10 {trace} (h : chunkCheck10 trace = true) : chunkGoal10 :=
  fun _ => checkChunk_all h

private def tree11 : Clauses := applyPatch tree10 patch10
private def patchWords11_0 : List Nat := [0x0]
private def patchWords11 : List Nat := patchWords11_0
private def patch11 : Patch := patchWords11.map (unpackEntry 12 12)
private def chunkGoal11 : Prop :=
  ∀ (v : Nat → Bool), tree11.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch11, CheckpointKernel.validCl v e.2

private def chunkCheck11 (trace : List Nat) : Bool :=
  checkChunk 12 4095 85 169 tree11
    (CheckpointKernel.BitStream.mk 0 0 trace) patch11

theorem chunkSound11 {trace} (h : chunkCheck11 trace = true) : chunkGoal11 :=
  fun _ => checkChunk_all h

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checkpointFalse (v : Nat → Bool)
    (checked0 : chunkGoal0) (checked1 : chunkGoal1) (checked2 : chunkGoal2) (checked3 : chunkGoal3) (checked4 : chunkGoal4) (checked5 : chunkGoal5) (checked6 : chunkGoal6) (checked7 : chunkGoal7) (checked8 : chunkGoal8) (checked9 : chunkGoal9) (checked10 : chunkGoal10) (checked11 : chunkGoal11) (hv : ∀ c ∈ makeRecipeCore 163132161 0 ps132 [(11, false), (27, false), (43, true)] 2139 c132_n12_n28_44input, CheckpointKernel.validCl v c) : False := by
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

end CheckpointCase_c132_n12_n28_44

private theorem c132_n12_n28_44 (h0 : CheckpointCase_c132_n12_n28_44.chunkGoal0) (h1 : CheckpointCase_c132_n12_n28_44.chunkGoal1) (h2 : CheckpointCase_c132_n12_n28_44.chunkGoal2) (h3 : CheckpointCase_c132_n12_n28_44.chunkGoal3) (h4 : CheckpointCase_c132_n12_n28_44.chunkGoal4) (h5 : CheckpointCase_c132_n12_n28_44.chunkGoal5) (h6 : CheckpointCase_c132_n12_n28_44.chunkGoal6) (h7 : CheckpointCase_c132_n12_n28_44.chunkGoal7) (h8 : CheckpointCase_c132_n12_n28_44.chunkGoal8) (h9 : CheckpointCase_c132_n12_n28_44.chunkGoal9) (h10 : CheckpointCase_c132_n12_n28_44.chunkGoal10) (h11 : CheckpointCase_c132_n12_n28_44.chunkGoal11) : ReplayGoal 163132161 0 [(11, false), (27, false), (43, true)] :=
  recipe_sound (pairPermsOK (ps := ps132) permsOK132) (by decide)
    (fun v => CheckpointCase_c132_n12_n28_44.checkpointFalse v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)
namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop := CheckpointCase_c132_n12_n28_44.chunkGoal0 ∧ CheckpointCase_c132_n12_n28_44.chunkGoal1 ∧ CheckpointCase_c132_n12_n28_44.chunkGoal2 ∧ True
def H2 : Prop := CheckpointCase_c132_n12_n28_44.chunkGoal3 ∧ CheckpointCase_c132_n12_n28_44.chunkGoal4 ∧ CheckpointCase_c132_n12_n28_44.chunkGoal5 ∧ True
def H3 : Prop := CheckpointCase_c132_n12_n28_44.chunkGoal6 ∧ CheckpointCase_c132_n12_n28_44.chunkGoal7 ∧ CheckpointCase_c132_n12_n28_44.chunkGoal8 ∧ True
def H4 : Prop := CheckpointCase_c132_n12_n28_44.chunkGoal9 ∧ CheckpointCase_c132_n12_n28_44.chunkGoal10 ∧ CheckpointCase_c132_n12_n28_44.chunkGoal11 ∧ True

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  exact ⟨c132_n12_n28_44 h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2.1 h2.2.2.1 h3.1 h3.2.1 h3.2.2.1 h4.1 h4.2.1 h4.2.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
