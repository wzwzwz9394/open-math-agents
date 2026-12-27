import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1

open private ReplayGoal checkReplay replay_sound pairPermsOK refutation_sound makeCNF permOK FixedA column coverFixed cubeLeaf cubeSplit replayStream replayStream_sound compressedTrace rawTrace makeRecipeCore recipeReplayStream recipeReplayStream_sound recipe_sound from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1


local instance (a : Nat) : DecidableRel (FixedA a).Adj := by
  intro i j
  change Decidable (i ≠ j ∧ a.testBit (column (max i.val j.val) + min i.val j.val) = true)
  infer_instance

private def ps39 : List (Array (Fin 8)) := [#[0, 1, 2, 3, 4, 5, 6, 7], #[0, 2, 1, 3, 4, 6, 5, 7], #[1, 0, 3, 2, 5, 4, 7, 6], #[2, 0, 3, 1, 6, 4, 7, 5], #[1, 3, 0, 2, 5, 7, 4, 6], #[2, 3, 0, 1, 6, 7, 4, 5], #[3, 1, 2, 0, 7, 5, 6, 4], #[3, 2, 1, 0, 7, 6, 5, 4]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem permsOK39 : ps39.all (permOK (FixedA 36770304)) = true := by decide +kernel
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

private def c39_fullinput : List Nat := [0x1110010206002020c00411040080508010061002081200402240082018010023002120100422020080a0401010480201090040206008020c010900402022080400c100880420108084020030804040900801120106002020880404014080800c101100420204084040050808, 0x1820210084041010808006101080120201024040044808180081022010200502042010408102081000c1021004204040840800508107000010d00002150000415000081500010150002016000401c0008604001088800201300040a1000808a00100940020c040041408008, 0x604002088800401300080a1001008a00200940040c0400814080101110021006004040c008041801022080200a100400c2008402401020480200890042006008100c010011802090080411010080502010802402010480401090084006010040c02004180412008080441010, 0x48040408808080281010401202008240410018080083010240102008820400304082010810202102080120401024080044810180082022010400502082010410102082000c1041004208040841000508207000020d00004150000815000101500020150004016000801c0010, 0xc1081004210040842000508407000040d00008150001015000201500040150008016001001c0020604004088800801300100a1002008a00400940080c0401014080201110041006008040c010041802022080400a100800c2010402402020480410030080806010008c020, 0x22080800a101000c2020402404020480800890102006020100c040011808090081011010200502040802408010481001090204006040040c08004181012008200441040018208100841010108200061040801208010241000448201800840220108005021020104201020840, 0x80121001024200044840180088022011000502202010440102088000c1101004220040844000508807000080d00010150002015000401500080150010016002001c0040604008088801001300200a1004008a00800940100c0402014080401110081006010040c0200418040, 0x8a01000940200c0404014080801110101006020040c040041808022081000a102000c2040402408020481000890202006040100c080011810090082011010400502080802410010482001090404006080040c10004182012008400441080018210100842010108400061080, 0x40c2000418401200880044110001822010084401010880006110080122001024400044880180090022012000502402010480102090000c1201004240040848000509007000100d00020150004015000801500100150020016004001c0080604010088802001300400a10080, 0x54002005400400540080054010005802000700401810080222010004c02002840400228080025010030102005020400444080401810008302004410400142080018410080482004090400112080400c1002018200023040120108022021000a0420100484001090804006100, 0x801840040308000461002402200440440014088020091000412200042440100188001031000106200480240011048000609004021200404240001848020049000409200011240060028008805000140a00804140040828000305004010a0010214000142801c000803400100, 0x804180040830000306004010c0010218000143001c00100340020054004005400800540100054020005804000700801810100222020004c040028408002281000250200301040050208004441004018200103040010608008821000284200030840100908008121000224200, 0x10308001061000882200028440003088010091000812200022440080188004031000046200240240044048001409002009200041240004248010019000103200010640048028001105000060a00402140040428000185002004a000409400011280060030008806000140c00, 0x80481008090200812040012408000c8108005020200a04008140800828100085020004a040800c08020181001030200106040010c087000800d001001500200150040015008001501001810200222040004c080028410002282000250400301080050210004442004018400, 0x414200042840c00204140040844008102801020880204050040811008100a010200c0204044040804808108081020810204022040800c08102041020208204021040800a081040210204042040408408011081000610201022040104408010881000910200062042002408, 0x801042040208404041080408210011042000608420021081004210040842004108400421080024210001842100088410011080402210040442004088400091080006210800242080048402009080081210008242000848400049084000a10200142020028400805080040a10, 0x80012404002480080490004092000412400042481800108280021030004209000840a001082200210140042044008402801080880210050042006008402201080240210028042003008420101082020210204042008808400301084010210102042010408401081080050210, 0xc024100404804080900410120042024001404820040901008120101024010204800440900018120800824040104801020900104120010824000904800060904002120400424010084801010900102120002424000184820008902001120080224002044800208900009120, 0x4002180100430004086000410c00042180002430200046010008c01001180040230002046000108c06000240a000480c0009024001202800240880048050009011001200a0024022004801400900180120088024009004800a009000c0120804024080804808100900220120, 0x280181008030101006010200c00440180018030200806008100c00820180084030002806040080c02010180202030020406000880c00030181001030080206002040c002081800210300012060000c0c08004180800830020106002020c00204180004830000306040010c0, 0x82090100212008042400408480004890000312020012402002480080490000492000032404001480080290100032008006400800c800041900004320180006028000c030001809000300a0006022000c01400180440030028006008800c00500180060030022006002400c0, 0x20406000180c02008180021030000a06010020c00804180008830000306010010c00802180020430040046001008c02000980200130001026010002c00400580300048050009009001200a0024022004800a0090100812010102401020480044090001812020082400810480, 0x12020320c0406480880c8111019100a032005406480180c88030190c01032820206424040ca0088190411032801206420240c8201819000b032000e065800180180030048006005000c0110018011003000a006000a00c000c0180044030004806000300c020101802020300, 0x92000330c0006704000cd0800198900033810006682000cc8400191840032248006425000ca1100194120032424006409800c80b001942100320c2006502400c81280191808032811006442200ca0140192104032410806442100c88220190144032012806401500c9201019, 0x210405241080a44210148822029014405201280a4015014920102912020520c040a48088148111029100a05200540a480181488030290c0105282020a4240414a008829041105280120a42024148082829001505208060a4002c1480038299800033480006630000ce100019, 0x4110928012124202424808284900150920806124002c24cc00029a40005318000a6480014c300029a10005312000a6820014c840029184005224800a4250014a110029412005242400a409801480b002942100520c200a50240148128029180805281100a4422014a014029, 0x4120092424012409802480b004942100920c20125024024812804918080928110124422024a01404921040924108124421024882204901440920128124015024920104912020920c041248088248111049100a092005412480182488030490c010928202124240424a008849, 0x2402112240422418084490110890222112005422480184488030890c011121202225004444820888940091121012224100c44800588998000934800126300024e10004992000930c00127040024d08004989000938100126820024c84004918400922480124250024a110049, 0x40092121012424005484820190998001134800226300044e10008992001130c00227040044d08008989001138100226820044c84008918401122480224250044a11008941201124240224098044a04808918081128110224422044a014089210411241082244210448822089, 0x42202128240424848084813010901602128420424184084a04810902502123010425022084884410940282124208424821084884210910442120128424015084920110912022120c044248088848111109100a212400c4244018848600909410121212024250044848208909, 0x94412480482448090483012092022412044482400a90490032090c014128202824240504a008a0904114128012824202504800aa0904034120016826600084d2001098c002138400426480084c300109c1002134200426240084e040109a080213210042461008484a0109, 0xa4004131800827080104c90020986004138200826840104c480209c08041341008264201048c2020912404121280825088104a090209212041204c0824058104a108209061041281208240941048c042094088412211082500a10490822092084412210882441110480a2209, 0x408806221100c500a0189082031208406221080c441101880a2031009406200a80c49008188901031060206240440c40888188805031002a062400c0c44018188600831410106212020c50044188208831400906210120c4041418800a831040306200160c4001c18cc00209, 0x41010a21202145004428820885140090a21012144041428800a85104030a20016144001c28cc00031a40006318000c6480018c300031a10006312000c64200188c20031124006212800c5088018a090031212006204c00c4058018a108031061006281200c40940188c04031, 0x12400a21280145088028a09005121200a204c0144058028a10805106100a281201440940288c0405140880a2211014500a028908205120840a2210814441102880a205100940a200a8144900828890105106020a240441440888288805051002a0a2400c1444018288600851, 0x1808122811024500a048904209110841222088244051048804a0912402122240424418084890110910222122201424400a848900309110061228022245002448800a891000b122000e246600028d2000518c000a32400146180028e080051a1000a312001464200288c20051, 0x2a222400c444401888860091141012221202445004488820891140092221012444041488800a91104032220016444001c88cc000918c001230c00246840048d0400919080122308024449004884a00914220122824024409804880b009142101220c202450240488128091, 0xb822000f046900088c60011192002230c004468400888c20111124022284404450480889090111026022202c04450840888308111409022204a0444602088a044111108822280504448210888842111104422202884440150888901111060222240444440888888805111, 0x42108220c21045024208812841118088228111044422208a0144112104822410904441120880a2411009482200a9044900a08890141106028224045044088a088805411002a822400d044300608a080c1109018228023044104608a004c110809822020b0440056088201c11, 0x10060c21802184240430a00886104110c28012184202430808286100150c20806184002c30800386198008234801046300208e10041192008230c01047040208d08041189008238101046820208c84041118408222481044250208a1104114120822424104409820880b0411, 0x7142308018449003084a006142200c28240184848030813006101600c28420184184030a04806102500c23010185022030884406140280c24208184821030884206110440c20288184025030802a06124020c22404184180830901106102220c2201418400a8309003061, 0x7442308028449005084a00a101601428420284184050a0480a10250142301028502205090820a12084142210828441105080a20a1009414200a828490085083010a12022142201428400a85090030a11006142180228500445082088a14009142101228400545080058a1, 0x2504423010885022110884422140284424208884821110884222110444420288884025110802a2212402442240488418091090112210222442201488400a9109003221100644218028850405108480a21401144208228850025108404a210105442002a884100d108005a21, 0x24028422405084180a1090114210222842201508400aa109003421100684218030850406108480c21401184208230850026108404c210105842002b084100e108005c2100078434200884610110892022109404428440884848110813022101604428420884184110a048221, 0x72833001086900210c60042192008430c01086840210c480421a08084321010846102108920421094084284410850482109090421026084202c10850842108308421409084204a1084602210a04442110888428051084841210904242110448420289084025210802a421, 0x212028204c05040580a0a108141061028281205040940a08c04141408828280505048410a09042141108428220885040510a0804a141005428248045044808a08111141100a28200545048018a088031410c0128280225041044a0a0049410809282002a504100ca08005941, 0x10444820288904025120802a2412402482240490418092090112410222482201490400a920900324110064821802904240520a008a41041148280129042025208082a4100154820806904002d208003a41980028348005063000a0c300141184028212805050880a0a090141, 0x4118828013104202620800ac4104038820017106600120d2002418c004830c00906840120c480241a080482308090449012084a024142204828240904848120813024101604828420904184120a048241025048230109050221208844241402848242089048211208842241, 0x411502020aa040055408c20181412030204a06048018c0800a9819800883410110461022084a0441422088204c1104058220812844118088828111104422220904244101448820129104015220920144106028824045104088a20880544120068821803104240620a008c41, 0x8600a038201406820280a0145012022a021803404104680d20028192005038200a06840140c84028112405028440a05048140909028142105020c20a05024140812828140885028050a04421140882228101445020128a0401514089012810222502400ca04401940a008a81, 0x40107200220e400241ccc006018c00c038401806480300c300601c100c0312018070203008c206014220c0242418050843008c046010144c020129804900b0089016010602c024045804402b0090036011006c021803804240700a008e014009c021013804100f00d200501, 0x108007220800e421001c8120039014007280400e480801c8110039006007280200e410401c8048039005007280100e440201c8404039008807200500e480101c8802039008407200880e400501c9001039100207208040e408081c8011039000a072000c0e500041c8400839, 0x140b2400416440082c820105902020b2001416400182ca00085908010b2080216400442c800485900050b380000e680001cc800039880007230000e610001c92000390c0007304000e508001c8900039060007302000e504001c9080039090007301000e502001c9040039, 0xc000b3040016508002ca08005921000b2120016602002ca04005920800b2210016441002c842005902400b2028016500802c901005902200b2024016401802ca00805904100b2042016402402c802805940080b2201016420202c804405900280b2400816440102c8022059, 0x240132804026480804c81100994010132082026402404c80280994008132201026420204c80440990028132400826440104c80820990014132400426440084c8101099000a132800226420044c82008990005133800016680002cc80005988000b2300016610002c9200059, 0x1008232101046402208c80141192004232008846400508c90011191002232040446400288c80031194001232100246410048ce000099a000133200026620004c8c000998400132480026608004ca1000998100132820026484004cc0400994080132410026442004c8420099, 0x4010d202021a4004434800486900050d3800046680008cc8001198800232300046610008c92001190c00233040046508008c89001190600233020046484008c84801198080232810046441008c84201190240232804046480808c81101190060232802046410408ca004119, 0x10800d220801a4210034812006901400d280401a4808034811006901200d200c01a5004034820806900900d200a01a5002034880406908080d201101a400a034900206910040d202081a4021034802206900140d240041a44008348201069000a0d2000c1a50004348400869, 0x202015204402a4018054a0080a9041015201202a4014054a0040a9100815210102a402205480140a9200415201082a4011054800a0a9100215200142a420045480088a9000915230001a4900034860006942000d224001a4180034a08006921000d212001a50200349040069, 0x400845220108a42021148044229002845240088a4011114800a229200245220048a41009148101229000a45280028a42005148008a29000945230002a490005486000a9420015224002a418005490800a9090015281002a482005488200a9084015204802a4050054a0100a9, 0x20229200145250004a48400949040129340008a62001148c00229240045218008a6080114a100229060045282008a48401148480229808045281008a48201148820229084045204808a4050114a010229202045204408a4018114a008229041045204208a40241148028229, 0xc0029304005250800a4c080149410029242005260200a4a040149208029220805242100a48120149402029240405240880a48090149006029280205241040a48028149400829220105242020a48044149002829240085244010a48042149004429240045244008a48201149, 0x20204920440924018124a00824904104920120924014124a004249100849210109240221248014249200449220089240211248022249001449240049244009248201249000a49280029242005248008a49000949380005268000a4c800149880029230005261000a49200149, 0x840031218006250800c4c040189084031280406248080c48804189080831200506248010c4e000249a00049320009262001248c0024984004924800924300124c10024942004920c00925040124908024909004930100925020124904024908404920480924050124a010249, 0xa0005131000a24600144c20028924005128400a25040144848028980805128100a24820144884028910405121080a24050144a01028920205120440a24018144a008289009051200a0a24402144804428900285124008a240211448022289001451340006262000c48c00189, 0x40100e208201c4084038804807100500e280101c4402038840407100880e200501c4801038880207101040e201081c4011038800a07120020e220041c4100838810107100220e200141c4001838a00087108010e208021c4040438800887100090e2000a1c4000c38e000289, 0x100816210102c402205890020b1100416200882c400505888010b1040216200442c400185884008b1040116202022c400445880048b1000516230001c4900038860007142000e20c001c4840038848007110800e220801c4210038812007101400e240401c40880388030071, 0x2886240090c40412188022431001486240050c4400a188201431020286200450c4002a188003431400186210030c41006188080c31001186200130c4000e188c000b10c001620c002c441005884200b1024016202802c480805880300b1401016208202c4014058a0040b1, 0x4012a20012546800218c800431880086308010c49002188600431820086284010c4180218c080431410086242010c60202189040431104086210810c409021880a0431202086204410c40482188030431041086204210c40242188028431400886220110c42022188044431, 0x20048a20209144021228802245120028a20805144080a288011451000a8a208031440046288004c5100038a218005444100a8842015102402a202805440180a8a00815104102a200a05450020a8840415120042a200885440050a8900115104022a200445440028a8a000951, 0x88a220089444800a888101511000aa22000d4440046888840191104032200c06440210c8802219100223230801144900228860045142008a24201144820228882045108408a20481144050228809045104108a20121144014228a00445110088a210111440222288014451, 0x9004c2208098421013080a026101204c200c0985004130820826102104c200a0984202130804426100284c24008984011130800a26104024c200149842005308200a6100114c2000a986800288c1005111040a22108144409028880a05112020a2200c14450042888028511, 0x4025420044a84001950920046141008c24201184240230884046110408c2108118409023080a046120208c200c1184104230804846100508c22011184202230804446100288c24009184021230802246120028c20805184002a308400c6100118c200131849001308600261, 0x2002a8208055040026a086006212100c42108188409031081106210060c42082188408431084046210028c420805884002b1080036214001c4210038841007108008e2124005421800a8482015088202a100605420820a8402415080282a108085424008a84011150800a2a1, 0x817200082e400085c80008b980000f280001e480003c880007908000f208001e408003c808007900800f200801e400803c800807900080f200081e400083c80008791800c82180190421032090106410090c8200a19042007208004e414200a8241015040182a08014541, 0x833200086640008cc800099980002b280005648000ac880015908002b208005640800ac808015900802b200805640080ac800815900082b200085640008ac8000959800017280002e480005c88000b9080017208002e408005c80800b9008017200802e400805c80080b9, 0x105520010aa400115480012a9000155280009a4800134880026908004d208009a4080134808026900804d200809a4008134800826900084d200089a40009348000a69800033280006648000cc8800199080033208006640800cc8080199008033200806640080cc8008199, 0x40aa200415440042a880045510004aa200055440006a8a00047120008e220011c4200238820047102008e202011c4020238802047100208e200211c4002238800247100028e200031c500015490002a910005521000aa410015481002a901005520100aa401015480102a9, 0xff27017fb4e02fdd9c05ff1b80bfd37017e6de02f4c1c216983822d307025a60e02900033090006611000cc2100198410033081006610100cc2010198401033080106610010cc2001198400133080016610001cc280015448002a884005510400aa204015440402a88040551, 0x20c028001805010200a01040140008028080805008100a000201402000280000050004006020600c020c0180018030102006010400c00080180808030081006000200c040001804000300000067fb900bfbe6017f7ac02fdf5805ff5b00bfe76017f3ec02fcfd805ff9980b, 0xc06808100d008201a0004034040406804080d000101a0100034000405804000b000501202080240210048002009010301201060240208048001009008101200020240200048001807008200e000401c0404038040007000000e000a0140410028042005000400a0206014, 0x2440980880130010026021e04c0438098046813010c026021604c04280980448130088026010e04c04180980828130005026010804c020c0980410130002026020204c02040980008130080026000004c000c07804100f010101e000203c020007800280d008401a0206034, 0xc8003017008502e000a05c04100b8042017000402e020605c020c0b8001817008202e000405c02040b8040017000002e000e05402180a8042815000502a020805402100a8002015010302a0106054000c0a8041015000202a010205400040a8040015000002a002404c, 0x2400c8008019010f032021c06402380c8046819010c0320118064042c0c8045819010a032011406404240c80448190088032010e06404180c80030190105032010a06400140c808201900840320008064020c0c80018190082032000406404040c804081900010320100064, 0x2000e800001d0009036011006c041c0d808301b0006036010a06c00140d808201b0084036000806c040c0d804181b0003036010406c00080d808081b0081036000206c02000d800001b0016032022a06402500c80498190112032002406404440c804881900110320220064, 0xc0f808101f008203e000407c04040f804081f000103e010007c00000f800801d010f03a021c07402340e808601d010b03a021407402240e804401d008703a020c07404140e800281d008403a0008074020c0e800181d010203a010407400080e808081d008103a0002074, 0x381f010603e010a07c00140f804201f010303e010607c]


namespace CheckpointCase_c39_full
private def coreWords_0 : List Nat := [0x3c02c0043, 0x6402c0043, 0x7c02c0043, 0x3c0340043, 0x4c03c0043, 0x6c04c0043, 0x6c0640043, 0x4402400c3, 0x5c02400c3, 0x3c03400c3, 0x7403400c3, 0x7c03400c3, 0x4403c00c3, 0x5c03c00c3, 0x7405c00c3, 0x4c01c0143, 0x5401c0143, 0x5402c0143, 0x5c02c0143, 0x5c04c0143, 0x740540143, 0x7405c0143, 0x4402401c3, 0x6c02401c3, 0x5403401c3, 0x6c03401c3, 0x4c04401c3, 0x5404401c3, 0x6c04c01c3, 0x5c02c0243, 0x6402c0243, 0x640440243, 0x6c05c0243, 0x6c0640243, 0x5403c02c3, 0x5c03c02c3, 0x6405402c3, 0x5403c0343, 0x740540343, 0x7406c0343, 0x4c04403c3, 0x5404403c3, 0x5c04c03c3, 0x640540443, 0x6c05c04c3, 0x740640543, 0x7406c05c3, 0x7406c0643, 0xbc0ac0843, 0xe40ac0843, 0xfc0ac0843, 0xbc0b40843, 0xec0b40843, 0xfc0b40843, 0xcc0bc0843, 0xec0cc0843, 0xec0e40843, 0xc40a408c3, 0xdc0a408c3, 0xfc0a408c3, 0xbc0b408c3, 0xf40b408c3, 0xfc0b408c3, 0xc40bc08c3, 0xdc0bc08c3, 0xf40dc08c3, 0xcc09c0943, 0xd409c0943, 0xfc09c0943, 0xd40ac0943, 0xdc0ac0943, 0xfc0ac0943, 0xdc0cc0943, 0xf40d40943, 0xf40dc0943, 0xc40a409c3, 0xec0a409c3, 0xfc0a409c3, 0xd40b409c3, 0xec0b409c3, 0xfc0b409c3, 0xcc0c409c3, 0xd40c409c3, 0xec0cc09c3, 0xdc0ac0a43, 0xe40ac0a43, 0xfc0ac0a43, 0xe40c40a43, 0xec0dc0a43, 0xec0e40a43, 0xd40bc0ac3, 0xdc0bc0ac3, 0xe40d40ac3, 0xd40bc0b43, 0xf40d40b43, 0xf40ec0b43, 0xcc0c40bc3, 0xd40c40bc3, 0xdc0cc0bc3, 0xe40d40c43, 0xec0dc0cc3, 0xf40e40d43, 0xf40ec0dc3, 0xf40ec0e43, 0x13c12c1043, 0x16412c1043, 0x17c12c1043, 0x13c1341043, 0x16c1341043, 0x17c1341043, 0x14c13c1043, 0x16c14c1043, 0x16c1641043, 0x14412410c3, 0x15c12410c3, 0x17c12410c3, 0x17413410c3, 0x17c13410c3, 0x14413c10c3, 0x15c13c10c3]
private def coreWords_1 : List Nat := [0x17415c10c3, 0x14c11c1143, 0x17c11c1143, 0x15c12c1143, 0x17c12c1143, 0x15c14c1143, 0x1741541143, 0x17415c1143, 0x14412411c3, 0x16c12411c3, 0x17c12411c3, 0x16c13411c3, 0x17c13411c3, 0x14c14411c3, 0x15414411c3, 0x16c14c11c3, 0x15c12c1243, 0x16412c1243, 0x17c12c1243, 0x1641441243, 0x16c15c1243, 0x16c1641243, 0x15413c12c3, 0x15c13c12c3, 0x16415412c3, 0x15413c1343, 0x1741541343, 0x17416c1343, 0x14c14413c3, 0x15414413c3, 0x15c14c13c3, 0x1641541443, 0x16c15c14c3, 0x1741641543, 0x17416c15c3, 0x17416c1643, 0x1bc1ac1843, 0x1e41ac1843, 0x1fc1ac1843, 0x1bc1b41843, 0x1ec1b41843, 0x1fc1b41843, 0x1cc1bc1843, 0x1ec1cc1843, 0x1ec1e41843, 0x1c41a418c3, 0x1dc1a418c3, 0x1fc1a418c3, 0x1bc1b418c3, 0x1f41b418c3, 0x1fc1b418c3, 0x1c41bc18c3, 0x1dc1bc18c3, 0x1f41dc18c3, 0x1cc19c1943, 0x1d419c1943, 0x1fc19c1943, 0x1d41ac1943, 0x1dc1ac1943, 0x1fc1ac1943, 0x1dc1cc1943, 0x1f41d41943, 0x1f41dc1943, 0x1c41a419c3, 0x1ec1a419c3, 0x1fc1a419c3, 0x1d41b419c3, 0x1ec1b419c3, 0x1fc1b419c3, 0x1cc1c419c3, 0x1d41c419c3, 0x1ec1cc19c3, 0x1dc1ac1a43, 0x1e41ac1a43, 0x1fc1ac1a43, 0x1e41c41a43, 0x1ec1dc1a43, 0x1ec1e41a43, 0x1d41bc1ac3, 0x1dc1bc1ac3, 0x1e41d41ac3, 0x1d41bc1b43, 0x1f41d41b43, 0x1f41ec1b43, 0x1cc1c41bc3, 0x1d41c41bc3, 0x1dc1cc1bc3, 0x1e41d41c43, 0x1ec1dc1cc3, 0x1f41e41d43, 0x1f41ec1dc3, 0x1f41ec1e43, 0x23c22c2043, 0x26422c2043, 0x27c22c2043, 0x23c2342043, 0x26c2342043, 0x27c2342043, 0x24c23c2043, 0x26c24c2043, 0x26c2642043, 0x24422420c3, 0x25c22420c3, 0x27c22420c3, 0x23c23420c3, 0x27423420c3, 0x27c23420c3, 0x24423c20c3, 0x25c23c20c3, 0x27425c20c3, 0x24c21c2143, 0x25421c2143, 0x27c21c2143, 0x25422c2143, 0x25c22c2143, 0x27c22c2143, 0x25c24c2143, 0x2742542143, 0x27425c2143, 0x24422421c3]
private def coreWords_2 : List Nat := [0x26c22421c3, 0x27c22421c3, 0x25423421c3, 0x26c23421c3, 0x27c23421c3, 0x24c24421c3, 0x25424421c3, 0x26c24c21c3, 0x25c22c2243, 0x26422c2243, 0x27c22c2243, 0x2642442243, 0x26c25c2243, 0x26c2642243, 0x25423c22c3, 0x25c23c22c3, 0x26425422c3, 0x25423c2343, 0x2742542343, 0x27426c2343, 0x24c24423c3, 0x25424423c3, 0x25c24c23c3, 0x2642542443, 0x26c25c24c3, 0x2742642543, 0x27426c25c3, 0x27426c2643, 0x2bc2ac2843, 0x2e42ac2843, 0x2fc2ac2843, 0x2bc2b42843, 0x2ec2b42843, 0x2fc2b42843, 0x2cc2bc2843, 0x2ec2cc2843, 0x2ec2e42843, 0x2c42a428c3, 0x2dc2a428c3, 0x2fc2a428c3, 0x2bc2b428c3, 0x2f42b428c3, 0x2fc2b428c3, 0x2c42bc28c3, 0x2dc2bc28c3, 0x2f42dc28c3, 0x2cc29c2943, 0x2d429c2943, 0x2fc29c2943, 0x2d42ac2943, 0x2fc2ac2943, 0x2dc2cc2943, 0x2f42d42943, 0x2f42dc2943, 0x2c42a429c3, 0x2ec2a429c3, 0x2fc2a429c3, 0x2d42b429c3, 0x2ec2b429c3, 0x2fc2b429c3, 0x2cc2c429c3, 0x2d42c429c3, 0x2ec2cc29c3, 0x2dc2ac2a43, 0x2fc2ac2a43, 0x2e42c42a43, 0x2ec2dc2a43, 0x2ec2e42a43, 0x2d42bc2ac3, 0x2dc2bc2ac3, 0x2e42d42ac3, 0x2d42bc2b43, 0x2f42d42b43, 0x2f42ec2b43, 0x2cc2c42bc3, 0x2d42c42bc3, 0x2dc2cc2bc3, 0x2e42d42c43, 0x2ec2dc2cc3, 0x2f42e42d43, 0x2f42ec2dc3, 0x2f42ec2e43, 0x33c32c3043, 0x36432c3043, 0x37c32c3043, 0x33c3343043, 0x36c3343043, 0x37c3343043, 0x34c33c3043, 0x36c34c3043, 0x36c3643043, 0x34432430c3, 0x35c32430c3, 0x37c32430c3, 0x33c33430c3, 0x37433430c3, 0x37c33430c3, 0x34433c30c3, 0x35c33c30c3, 0x37435c30c3, 0x34c31c3143, 0x35431c3143, 0x37c31c3143, 0x35432c3143, 0x35c32c3143, 0x37c32c3143, 0x35c34c3143, 0x3743543143, 0x37435c3143, 0x34432431c3, 0x36c32431c3, 0x37c32431c3, 0x35433431c3, 0x36c33431c3, 0x37c33431c3, 0x34c34431c3, 0x35434431c3, 0x36c34c31c3, 0x35c32c3243, 0x36432c3243]
private def coreWords_3 : List Nat := [0x37c32c3243, 0x3643443243, 0x36c35c3243, 0x36c3643243, 0x35433c32c3, 0x35c33c32c3, 0x36435432c3, 0x35433c3343, 0x3743543343, 0x37436c3343, 0x34c34433c3, 0x35434433c3, 0x35c34c33c3, 0x3643543443, 0x36c35c34c3, 0x3743643543, 0x37436c35c3, 0x37436c3643, 0x3bc3ac3843, 0x3e43ac3843, 0x3fc3ac3843, 0x3bc3b43843, 0x3ec3b43843, 0x3fc3b43843, 0x3cc3bc3843, 0x3ec3cc3843, 0x3ec3e43843, 0x3c43a438c3, 0x3dc3a438c3, 0x3fc3a438c3, 0x3bc3b438c3, 0x3f43b438c3, 0x3fc3b438c3, 0x3c43bc38c3, 0x3dc3bc38c3, 0x3f43dc38c3, 0x3cc39c3943, 0x3d439c3943, 0x3fc39c3943, 0x3d43ac3943, 0x3dc3ac3943, 0x3fc3ac3943, 0x3dc3cc3943, 0x3f43d43943, 0x3f43dc3943, 0x3c43a439c3, 0x3ec3a439c3, 0x3fc3a439c3, 0x3d43b439c3, 0x3ec3b439c3, 0x3fc3b439c3, 0x3cc3c439c3, 0x3d43c439c3, 0x3ec3cc39c3, 0x3dc3ac3a43, 0x3e43ac3a43, 0x3fc3ac3a43, 0x3e43c43a43, 0x3ec3dc3a43, 0x3ec3e43a43, 0x3d43bc3ac3, 0x3dc3bc3ac3, 0x3e43d43ac3, 0x3d43bc3b43, 0x3f43d43b43, 0x3f43ec3b43, 0x3dc3cc3bc3, 0x3e43d43c43, 0x3ec3dc3cc3, 0x3f43e43d43, 0x3f43ec3dc3, 0x3f43ec3e43, 0x3ac38402c0044, 0x3b43840340044, 0x3bc38403c0044, 0x3cc38404c0044, 0x3e43840640044, 0x3a438c02400c4, 0x3b438c03400c4, 0x3bc38c03c00c4, 0x3c438c04400c4, 0x3dc38c05c00c4, 0x3f438c07400c4, 0x39c39401c0144, 0x3ac39402c0144, 0x3cc39404c0144, 0x3d43940540144, 0x3dc39405c0144, 0x3f43940740144, 0x3a439c02401c4, 0x3b439c03401c4, 0x3c439c04401c4, 0x3cc39c04c01c4, 0x3d439c05401c4, 0x3ac3a402c0244, 0x3c43a40440244, 0x3dc3a405c0244, 0x3e43a40640244, 0x3ec3a406c0244, 0x3bc3ac03c02c4, 0x3d43ac05402c4, 0x3dc3ac05c02c4, 0x3e43ac06402c4, 0x3bc3b403c0344, 0x3d43b40540344, 0x3ec3b406c0344, 0x3f43b40740344, 0x3d43bc05403c4, 0x3dc3bc05c03c4, 0x3cc3c404c0444, 0x3d43c40540444, 0x3e43c40640444, 0x3dc3cc05c04c4, 0x3ec3cc06c04c4, 0x3e43d40640544, 0x3f43d40740544, 0x3ec3dc06c05c4, 0x3ec3e406c0644, 0x32c3040ac0844, 0x3343040b40844]
private def coreWords_4 : List Nat := [0x33c3040bc0844, 0x34c3040cc0844, 0x3643040e40844, 0x36c3040ec0844, 0x37c3040fc0844, 0x32430c0a408c4, 0x33430c0b408c4, 0x33c30c0bc08c4, 0x34430c0c408c4, 0x35c30c0dc08c4, 0x37430c0f408c4, 0x37c30c0fc08c4, 0x31c31409c0944, 0x32c3140ac0944, 0x34c3140cc0944, 0x3543140d40944, 0x35c3140dc0944, 0x3743140f40944, 0x37c3140fc0944, 0x32431c0a409c4, 0x33431c0b409c4, 0x34431c0c409c4, 0x34c31c0cc09c4, 0x35431c0d409c4, 0x36c31c0ec09c4, 0x37c31c0fc09c4, 0x32c3240ac0a44, 0x3443240c40a44, 0x35c3240dc0a44, 0x3643240e40a44, 0x36c3240ec0a44, 0x37c3240fc0a44, 0x33c32c0bc0ac4, 0x35432c0d40ac4, 0x35c32c0dc0ac4, 0x36432c0e40ac4, 0x37c32c0fc0ac4, 0x33c3340bc0b44, 0x3543340d40b44, 0x36c3340ec0b44, 0x3743340f40b44, 0x37c3340fc0b44, 0x34433c0c40bc4, 0x34c33c0cc0bc4, 0x35433c0d40bc4, 0x35c33c0dc0bc4, 0x34c3440cc0c44, 0x3543440d40c44, 0x3643440e40c44, 0x35c34c0dc0cc4, 0x36c34c0ec0cc4, 0x3643540e40d44, 0x3743540f40d44, 0x36c35c0ec0dc4, 0x37435c0f40dc4, 0x36c3640ec0e44, 0x3743640f40e44, 0x37436c0f40ec4, 0x2ac28412c1044, 0x2b42841341044, 0x2bc28413c1044, 0x2cc28414c1044, 0x2ec28416c1044, 0x2fc28417c1044, 0x2a428c12410c4, 0x2bc28c13c10c4, 0x2c428c14410c4, 0x2dc28c15c10c4, 0x2f428c17410c4, 0x2fc28c17c10c4, 0x29c29411c1144, 0x2ac29412c1144, 0x2cc29414c1144, 0x2d42941541144, 0x2dc29415c1144, 0x2f42941741144, 0x2fc29417c1144, 0x2a429c12411c4, 0x2b429c13411c4, 0x2c429c14411c4, 0x2cc29c14c11c4, 0x2d429c15411c4, 0x2ec29c16c11c4, 0x2fc29c17c11c4, 0x2ac2a412c1244, 0x2c42a41441244, 0x2dc2a415c1244, 0x2e42a41641244, 0x2ec2a416c1244, 0x2fc2a417c1244, 0x2bc2ac13c12c4, 0x2d42ac15412c4, 0x2dc2ac15c12c4, 0x2e42ac16412c4, 0x2fc2ac17c12c4, 0x2bc2b413c1344, 0x2d42b41541344, 0x2ec2b416c1344, 0x2f42b41741344, 0x2fc2b417c1344, 0x2c42bc14413c4, 0x2cc2bc14c13c4, 0x2d42bc15413c4, 0x2dc2bc15c13c4, 0x2cc2c414c1444, 0x2d42c41541444, 0x2e42c41641444, 0x2dc2cc15c14c4, 0x2ec2cc16c14c4, 0x2e42d41641544, 0x2f42d41741544, 0x2ec2dc16c15c4, 0x2f42dc17415c4, 0x2ec2e416c1644, 0x2f42e41741644, 0x2f42ec17416c4, 0x22c2041ac1844, 0x23c2041bc1844, 0x24c2041cc1844, 0x2642041e41844]
private def coreWords_5 : List Nat := [0x26c2041ec1844, 0x27c2041fc1844, 0x22420c1a418c4, 0x23420c1b418c4, 0x23c20c1bc18c4, 0x24420c1c418c4, 0x25c20c1dc18c4, 0x27420c1f418c4, 0x27c20c1fc18c4, 0x21c21419c1944, 0x22c2141ac1944, 0x24c2141cc1944, 0x2542141d41944, 0x25c2141dc1944, 0x2742141f41944, 0x27c2141fc1944, 0x22421c1a419c4, 0x23421c1b419c4, 0x24421c1c419c4, 0x24c21c1cc19c4, 0x25421c1d419c4, 0x26c21c1ec19c4, 0x27c21c1fc19c4, 0x22c2241ac1a44, 0x2442241c41a44, 0x25c2241dc1a44, 0x2642241e41a44, 0x26c2241ec1a44, 0x27c2241fc1a44, 0x23c22c1bc1ac4, 0x25422c1d41ac4, 0x25c22c1dc1ac4, 0x26422c1e41ac4, 0x27c22c1fc1ac4, 0x23c2341bc1b44, 0x2542341d41b44, 0x26c2341ec1b44, 0x2742341f41b44, 0x27c2341fc1b44, 0x24c23c1cc1bc4, 0x25423c1d41bc4, 0x25c23c1dc1bc4, 0x24c2441cc1c44, 0x2542441d41c44, 0x2642441e41c44, 0x25c24c1dc1cc4, 0x26c24c1ec1cc4, 0x2642541e41d44, 0x2742541f41d44, 0x26c25c1ec1dc4, 0x27425c1f41dc4, 0x26c2641ec1e44, 0x2742641f41e44, 0x27426c1f41ec4, 0x3ac38422c2044, 0x3b43842342044, 0x3e43842642044, 0x3ec38426c2044, 0x3fc38427c2044, 0x3dc38c25c20c4, 0x3fc38c27c20c4, 0x39c39421c2144, 0x3ac39422c2144, 0x3dc39425c2144, 0x3f43942742144, 0x3fc39427c2144, 0x3a439c22421c4, 0x3b439c23421c4, 0x3dc3a425c2244, 0x3ec3a426c2244, 0x3fc3a427c2244, 0x3dc3ac25c22c4, 0x3e43ac26422c4, 0x3fc3ac27c22c4, 0x3bc3b423c2344, 0x3d43b42542344, 0x3ec3b426c2344, 0x3f43b42742344, 0x3fc3b427c2344, 0x3dc3cc25c24c4, 0x3f43d42742544, 0x3ec3dc26c25c4, 0x3f43dc27425c4, 0x3f43e42742644, 0x3f43ec27426c4, 0x3643042e42844, 0x37c3042fc2844, 0x34430c2c428c4, 0x37430c2f428c4, 0x37c30c2fc28c4, 0x35c3142dc2944, 0x3743142f42944, 0x35431c2d429c4, 0x36c31c2ec29c4, 0x37c31c2fc29c4, 0x32c3242ac2a44, 0x3443242c42a44, 0x36c3242ec2a44, 0x37c3242fc2a44, 0x33c32c2bc2ac4, 0x35432c2d42ac4, 0x37c32c2fc2ac4, 0x33c3342bc2b44, 0x36c3342ec2b44, 0x3743342f42b44, 0x37c3342fc2b44, 0x34433c2c42bc4, 0x35433c2d42bc4, 0x35c33c2dc2bc4, 0x34c3442cc2c44, 0x3543442d42c44, 0x35c34c2dc2cc4, 0x36c34c2ec2cc4, 0x3743542f42d44, 0x36c35c2ec2dc4, 0x37435c2f42dc4, 0x36c3642ec2e44, 0x37436c2f42ec4, 0x900880800100080006, 0x980880800180080006]
private def coreWords_6 : List Nat := [0xd00880800500080006, 0xd80980800580180006, 0xf00980800700180006, 0xd00a00800500200006, 0xf00a00800700200006, 0xd80c00800580400006, 0xf00c00800700400006, 0xd80d00800580500006, 0xe00900880600100086, 0xe80900880680100086, 0xa80980880280180086, 0xe00980880600180086, 0xc80a80880480280086, 0xe80a80880680280086, 0xd00c80880500480086, 0xe00c80880600480086, 0xe80d00880680500086, 0xb00a00900300200106, 0xb80a00900380200106, 0xc00b00900400300106, 0xe00b00900600300106, 0xe00b80900600380106, 0xe80b80900680380106, 0xe80c00900680400106, 0xf00a80980700280186, 0xe00b80980600380186, 0xf00b80980700380186, 0xe00d80980600580186, 0xc80b00a00480300206, 0xf00b80a00700380206, 0xd00c80a00500480206, 0xf00c80a00700480206, 0xc00b00a80400300286, 0xc80b00a80480300286, 0xe80c00a80680400286, 0xf00c00a80700400286, 0xf00c80a80700480286, 0xd80c00b00580400306, 0xe00c80b00600480306, 0xe00d80b00600580306, 0xf80e00b80780600386, 0xf80e80b80780680386, 0xf80f00b80780700386, 0xf80d80c00780580406, 0xf80e80c00780680406, 0xf80f00c00780700406, 0xf80d00c80780500486, 0xf80e00c80780600486, 0xf80f00c80780700486, 0xf80d80d00780580506, 0xf80e80d00780680506, 0xf80e00d80780600586, 0x1101081000100080006, 0x1181081000180080006, 0x1501081000500080006, 0x1201101000200100006, 0x1401101000400100006, 0x1581181000580180006, 0x1701181000700180006, 0x1501201000500200006, 0x1701201000700200006, 0x1581401000580400006, 0x1701401000700400006, 0x1581501000580500006, 0x1601101080600100086, 0x1681101080680100086, 0x1281181080280180086, 0x1601181080600180086, 0x1481281080480280086, 0x1681281080680280086, 0x1501481080500480086, 0x1601481080600480086, 0x1681501080680500086, 0x1301201100300200106, 0x1381201100380200106, 0x1401301100400300106, 0x1601301100600300106, 0x1601381100600380106, 0x1681381100680380106, 0x1681401100680400106, 0x1701281180700280186, 0x1601381180600380186, 0x1701381180700380186, 0x1601581180600580186, 0x1481301200480300206, 0x1701381200700380206, 0x1501481200500480206, 0x1701481200700480206, 0x1401301280400300286, 0x1481301280480300286, 0x1681401280680400286, 0x1701401280700400286, 0x1701481280700480286, 0x1581401300580400306, 0x1601481300600480306, 0x1601581300600580306, 0x1781601380780600386, 0x1781681380780680386, 0x1781581400780580406, 0x1781681400780680406, 0x1781501480780500486, 0x1781601480780600486, 0x1781581500780580506, 0x1781681500780680506, 0x1781601580780600586, 0x1981881800180080006, 0x1d01881800500080006, 0x1a01901800200100006, 0x1c01901800400100006, 0x1d81981800580180006, 0x1f01981800700180006, 0x1d01a01800500200006, 0x1f01a01800700200006, 0x1d81c01800580400006, 0x1f01c01800700400006, 0x1d81d01800580500006, 0x1e01901880600100086, 0x1e81901880680100086, 0x1a81981880280180086, 0x1e01981880600180086]
private def coreWords_7 : List Nat := [0x1c81a81880480280086, 0x1e81a81880680280086, 0x1d01c81880500480086, 0x1e01c81880600480086, 0x1e81d01880680500086, 0x1b01a01900300200106, 0x1b81a01900380200106, 0x1c01b01900400300106, 0x1e01b01900600300106, 0x1e01b81900600380106, 0x1e81b81900680380106, 0x1e81c01900680400106, 0x1f01a81980700280186, 0x1e01b81980600380186, 0x1f01b81980700380186, 0x1e01d81980600580186, 0x1c81b01a00480300206, 0x1f01b81a00700380206, 0x1d01c81a00500480206, 0x1f01c81a00700480206, 0x1c01b01a80400300286, 0x1c81b01a80480300286, 0x1e81c01a80680400286, 0x1f01c01a80700400286, 0x1f01c81a80700480286, 0x1d81c01b00580400306, 0x1e01c81b00600480306, 0x1e01d81b00600580306, 0x1f81e01b80780600386, 0x1f81e81b80780680386, 0x1f81f01b80780700386, 0x1f81d81c00780580406, 0x1f81e81c00780680406, 0x1f81f01c00780700406, 0x1f81d01c80780500486, 0x1f81e01c80780600486, 0x1f81f01c80780700486, 0x1f81d81d00780580506, 0x1f81e81d00780680506, 0x1f81e01d80780600586, 0x2182082000180080006, 0x2502082000500080006, 0x2582182000580180006, 0x2702182000700180006, 0x2502202000500200006, 0x2702202000700200006, 0x2582402000580400006, 0x2582502000580500006, 0x2602102080600100086, 0x2682102080680100086, 0x2282182080280180086, 0x2482282080480280086, 0x2682282080680280086, 0x2502482080500480086, 0x2602482080600480086, 0x2682502080680500086, 0x2602302100600300106, 0x2602382100600380106, 0x2682382100680380106, 0x2682402100680400106, 0x2702282180700280186, 0x2602382180600380186, 0x2702382180700380186, 0x2602582180600580186, 0x2702382200700380206, 0x2482302280480300286, 0x2682402280680400286, 0x2702402280700400286, 0x2702482280700480286, 0x2582402300580400306, 0x2602482300600480306, 0x2602582300600580306, 0x2782602380780600386, 0x2782682380780680386, 0x2782702380780700386, 0x2782582400780580406, 0x2782682400780680406, 0x2782702400780700406, 0x2782502480780500486, 0x2782602480780600486, 0x2782702480780700486, 0x2782582500780580506, 0x2782682500780680506, 0x2782602580780600586, 0x2d02882800500080006, 0x2a02902800200100006, 0x2d82982800580180006, 0x2f02982800700180006, 0x2d02a02800500200006, 0x2f02a02800700200006, 0x2d82c02800580400006, 0x2f02c02800700400006, 0x2d82d02800580500006, 0x2e02902880600100086, 0x2e82902880680100086, 0x2e02982880600180086, 0x2c82a82880480280086, 0x2e82a82880680280086, 0x2d02c82880500480086, 0x2e02c82880600480086, 0x2e82d02880680500086, 0x2b02a02900300200106, 0x2b82a02900380200106, 0x2e02b02900600300106, 0x2e02b82900600380106, 0x2e82b82900680380106, 0x2e82c02900680400106, 0x2f02a82980700280186, 0x2e02b82980600380186, 0x2f02b82980700380186, 0x2e02d82980600580186, 0x2c82b02a00480300206, 0x2f02b82a00700380206, 0x2d02c82a00500480206, 0x2f02c82a00700480206, 0x2c02b02a80400300286, 0x2c82b02a80480300286, 0x2e82c02a80680400286, 0x2f02c02a80700400286, 0x2f02c82a80700480286]
private def coreWords_8 : List Nat := [0x2d82c02b00580400306, 0x2e02d82b00600580306, 0x2f82e02b80780600386, 0x2f82e82b80780680386, 0x2f82f02b80780700386, 0x2f82d82c00780580406, 0x2f82e82c00780680406, 0x2f82f02c00780700406, 0x2f82d02c80780500486, 0x2f82e02c80780600486, 0x2f82f02c80780700486, 0x2f82d82d00780580506, 0x2f82e82d00780680506, 0x2f82e02d80780600586, 0x3183083000180080006, 0x3503083000500080006, 0x3203103000200100006, 0x3583183000580180006, 0x3703183000700180006, 0x3503203000500200006, 0x3703203000700200006, 0x3583403000580400006, 0x3703403000700400006, 0x3583503000580500006, 0x3683103080680100086, 0x3283183080280180086, 0x3483283080480280086, 0x3683283080680280086, 0x3503483080500480086, 0x3603483080600480086, 0x3683503080680500086, 0x3383203100380200106, 0x3403303100400300106, 0x3603303100600300106, 0x3603383100600380106, 0x3683383100680380106, 0x3683403100680400106, 0x3703283180700280186, 0x3603383180600380186, 0x3703383180700380186, 0x3603583180600580186, 0x3483303200480300206, 0x3703383200700380206, 0x3503483200500480206, 0x3703483200700480206, 0x3403303280400300286, 0x3483303280480300286, 0x3683403280680400286, 0x3703403280700400286, 0x3703483280700480286, 0x3583403300580400306, 0x3603483300600480306, 0x3603583300600580306, 0x3783603380780600386, 0x3783683380780680386, 0x3783703380780700386, 0x3783583400780580406, 0x3783683400780680406, 0x3783703400780700406, 0x3783503480780500486, 0x3783603480780600486, 0x3783703480780700486, 0x3783583500780580506, 0x3783683500780680506, 0x3783603580780600586, 0x1101081000900880806, 0x1181081000980880806, 0x1501081000d00880806, 0x1201101000a00900806, 0x1401101000c00900806, 0x1581181000d80980806, 0x1701181000f00980806, 0x1501201000d00a00806, 0x1701201000f00a00806, 0x1581401000d80c00806, 0x1701401000f00c00806, 0x1581501000d80d00806, 0x1601101080e00900886, 0x1681101080e80900886, 0x1281181080a80980886, 0x1601181080e00980886, 0x1481281080c80a80886, 0x1681281080e80a80886, 0x1501481080d00c80886, 0x1601481080e00c80886, 0x1681501080e80d00886, 0x1301201100b00a00906, 0x1381201100b80a00906, 0x1401301100c00b00906, 0x1601301100e00b00906, 0x1601381100e00b80906, 0x1681381100e80b80906, 0x1681401100e80c00906, 0x1701281180f00a80986, 0x1601381180e00b80986, 0x1701381180f00b80986, 0x1601581180e00d80986, 0x1481301200c80b00a06, 0x1701381200f00b80a06, 0x1501481200d00c80a06, 0x1701481200f00c80a06, 0x1401301280c00b00a86, 0x1481301280c80b00a86, 0x1681401280e80c00a86, 0x1701401280f00c00a86, 0x1701481280f00c80a86, 0x1581401300d80c00b06, 0x1601481300e00c80b06, 0x1601581300e00d80b06, 0x1781601380f80e00b86, 0x1781581400f80d80c06, 0x1781681400f80e80c06, 0x1781501480f80d00c86, 0x1781601480f80e00c86, 0x1781581500f80d80d06, 0x1781681500f80e80d06, 0x1781601580f80e00d86, 0x1901881800900880806, 0x1981881800980880806, 0x1d01881800d00880806]
private def coreWords_9 : List Nat := [0x1a01901800a00900806, 0x1c01901800c00900806, 0x1d81981800d80980806, 0x1f01981800f00980806, 0x1d01a01800d00a00806, 0x1f01a01800f00a00806, 0x1d81c01800d80c00806, 0x1f01c01800f00c00806, 0x1d81d01800d80d00806, 0x1e01901880e00900886, 0x1e81901880e80900886, 0x1a81981880a80980886, 0x1e01981880e00980886, 0x1c81a81880c80a80886, 0x1e81a81880e80a80886, 0x1d01c81880d00c80886, 0x1e01c81880e00c80886, 0x1e81d01880e80d00886, 0x1b01a01900b00a00906, 0x1b81a01900b80a00906, 0x1c01b01900c00b00906, 0x1e01b01900e00b00906, 0x1e01b81900e00b80906, 0x1e81b81900e80b80906, 0x1e81c01900e80c00906, 0x1f01a81980f00a80986, 0x1e01b81980e00b80986, 0x1f01b81980f00b80986, 0x1e01d81980e00d80986, 0x1c81b01a00c80b00a06, 0x1f01b81a00f00b80a06, 0x1d01c81a00d00c80a06, 0x1f01c81a00f00c80a06, 0x1c01b01a80c00b00a86, 0x1c81b01a80c80b00a86, 0x1e81c01a80e80c00a86, 0x1f01c01a80f00c00a86, 0x1f01c81a80f00c80a86, 0x1d81c01b00d80c00b06, 0x1e01c81b00e00c80b06, 0x1e01d81b00e00d80b06, 0x1f81e01b80f80e00b86, 0x1f81d81c00f80d80c06, 0x1f81e81c00f80e80c06, 0x1f81f01c00f80f00c06, 0x1f81d01c80f80d00c86, 0x1f81e01c80f80e00c86, 0x1f81d81d00f80d80d06, 0x1f81e81d00f80e80d06, 0x1f81e01d80f80e00d86, 0x2102082000900880806, 0x2182082000980880806, 0x2202102000a00900806, 0x2702182000f00980806, 0x2702202000f00a00806, 0x2602102080e00900886, 0x2682102080e80900886, 0x2282182080a80980886, 0x2602182080e00980886, 0x2482282080c80a80886, 0x2682282080e80a80886, 0x2502482080d00c80886, 0x2602482080e00c80886, 0x2682502080e80d00886, 0x2382202100b80a00906, 0x2402302100c00b00906, 0x2602302100e00b00906, 0x2602382100e00b80906, 0x2682382100e80b80906, 0x2702282180f00a80986, 0x2702382180f00b80986, 0x2602582180e00d80986, 0x2482302200c80b00a06, 0x2702382200f00b80a06, 0x2502482200d00c80a06, 0x2702482200f00c80a06, 0x2402302280c00b00a86, 0x2482302280c80b00a86, 0x2702402280f00c00a86, 0x2702482280f00c80a86, 0x2582402300d80c00b06, 0x2602482300e00c80b06, 0x2602582300e00d80b06, 0x2782602380f80e00b86, 0x2782682380f80e80b86, 0x2782682400f80e80c06, 0x2782502480f80d00c86, 0x2782582500f80d80d06, 0x2782602580f80e00d86, 0x2902882800900880806, 0x2982882800980880806, 0x2d02882800d00880806, 0x2a02902800a00900806, 0x2c02902800c00900806, 0x2d82982800d80980806, 0x2f02982800f00980806, 0x2d02a02800d00a00806, 0x2f02a02800f00a00806, 0x2d82c02800d80c00806, 0x2f02c02800f00c00806, 0x2d82d02800d80d00806, 0x2e02902880e00900886, 0x2e82902880e80900886, 0x2a82982880a80980886, 0x2e02982880e00980886, 0x2c82a82880c80a80886, 0x2e82a82880e80a80886, 0x2d02c82880d00c80886, 0x2e02c82880e00c80886, 0x2b02a02900b00a00906, 0x2c02b02900c00b00906, 0x2e02b02900e00b00906, 0x2e02b82900e00b80906, 0x2e82b82900e80b80906, 0x2f02a82980f00a80986, 0x2e02b82980e00b80986, 0x2f02b82980f00b80986, 0x2e02d82980e00d80986, 0x2c82b02a00c80b00a06, 0x2f02b82a00f00b80a06]
private def coreWords_10 : List Nat := [0x2d02c82a00d00c80a06, 0x2f02c82a00f00c80a06, 0x2c02b02a80c00b00a86, 0x2c82b02a80c80b00a86, 0x2e82c02a80e80c00a86, 0x2f02c02a80f00c00a86, 0x2f02c82a80f00c80a86, 0x2e02c82b00e00c80b06, 0x2e02d82b00e00d80b06, 0x2f82e82c00f80e80c06, 0x2f82d02c80f80d00c86, 0x2f82e02c80f80e00c86, 0x2f82d82d00f80d80d06, 0x2f82e82d00f80e80d06, 0x3903883800900880806, 0x3983883800980880806, 0x3d03883800d00880806, 0x3a03903800a00900806, 0x3c03903800c00900806, 0x3d83983800d80980806, 0x3f03983800f00980806, 0x3d03a03800d00a00806, 0x3f03a03800f00a00806, 0x3d83c03800d80c00806, 0x3f03c03800f00c00806, 0x3d83d03800d80d00806, 0x3e83903880e80900886, 0x3a83983880a80980886, 0x3e03983880e00980886, 0x3c83a83880c80a80886, 0x3e83a83880e80a80886, 0x3d03c83880d00c80886, 0x3e03c83880e00c80886, 0x3e83d03880e80d00886, 0x3b03a03900b00a00906, 0x3b83a03900b80a00906, 0x3c03b03900c00b00906, 0x3e03b03900e00b00906, 0x3e83b83900e80b80906, 0x3e83c03900e80c00906, 0x3f03a83980f00a80986, 0x3e03b83980e00b80986, 0x3f03b83980f00b80986, 0x3e03d83980e00d80986, 0x3c83b03a00c80b00a06, 0x3f03b83a00f00b80a06, 0x3d03c83a00d00c80a06, 0x3f03c83a00f00c80a06, 0x3c03b03a80c00b00a86, 0x3c83b03a80c80b00a86, 0x3e83c03a80e80c00a86, 0x3f03c03a80f00c00a86, 0x3f03c83a80f00c80a86, 0x3d83c03b00d80c00b06, 0x3e03c83b00e00c80b06, 0x3e03d83b00e00d80b06, 0x3f83e03b80f80e00b86, 0x3f83e83b80f80e80b86, 0x3f83f03b80f80f00b86, 0x3f83d83c00f80d80c06, 0x3f83e83c00f80e80c06, 0x3f83f03c00f80f00c06, 0x3f83d03c80f80d00c86, 0x3f83e03c80f80e00c86, 0x3f83f03c80f80f00c86, 0x3f83d83d00f80d80d06, 0x3f83e83d00f80e80d06, 0x3f83e03d80f80e00d86, 0x1901881801101081006, 0x1981881801181081006, 0x1d01881801501081006, 0x1a01901801201101006, 0x1c01901801401101006, 0x1d81981801581181006, 0x1f01981801701181006, 0x1d01a01801501201006, 0x1f01a01801701201006, 0x1d81c01801581401006, 0x1d81d01801581501006, 0x1e01901881601101086, 0x1e81901881681101086, 0x1a81981881281181086, 0x1e01981881601181086, 0x1c81a81881481281086, 0x1e81a81881681281086, 0x1d01c81881501481086, 0x1e01c81881601481086, 0x1e81d01881681501086, 0x1b01a01901301201106, 0x1b81a01901381201106, 0x1c01b01901401301106, 0x1e01b01901601301106, 0x1e01b81901601381106, 0x1e81b81901681381106, 0x1e81c01901681401106, 0x1f01a81981701281186, 0x1e01b81981601381186, 0x1f01b81981701381186, 0x1e01d81981601581186, 0x1c81b01a01481301206, 0x1f01b81a01701381206, 0x1d01c81a01501481206, 0x1f01c81a01701481206, 0x1c01b01a81401301286, 0x1c81b01a81481301286, 0x1e81c01a81681401286, 0x1f01c01a81701401286, 0x1f01c81a81701481286, 0x1d81c01b01581401306, 0x1e01c81b01601481306, 0x1e01d81b01601581306, 0x2102082001101081006, 0x2182082001181081006, 0x2202102001201101006, 0x2582182001581181006, 0x2702182001701181006, 0x2502202001501201006, 0x2702202001701201006, 0x2582502001581501006, 0x2602102081601101086]
private def coreWords_11 : List Nat := [0x2682102081681101086, 0x2282182081281181086, 0x2602182081601181086, 0x2682282081681281086, 0x2502482081501481086, 0x2682502081681501086, 0x2302202101301201106, 0x2382202101381201106, 0x2402302101401301106, 0x2602302101601301106, 0x2602382101601381106, 0x2682382101681381106, 0x2682402101681401106, 0x2702382181701381186, 0x2602582181601581186, 0x2482302201481301206, 0x2702382201701381206, 0x2502482201501481206, 0x2702482201701481206, 0x2402302281401301286, 0x2582402301581401306, 0x2602482301601481306, 0x2602582301601581306, 0x3103083001101081006, 0x3183083001181081006, 0x3503083001501081006, 0x3203103001201101006, 0x3403103001401101006, 0x3583183001581181006, 0x3703183001701181006, 0x3503203001501201006, 0x3703203001701201006, 0x3583403001581401006, 0x3703403001701401006, 0x3583503001581501006, 0x3603103081601101086, 0x3683103081681101086, 0x3283183081281181086, 0x3603183081601181086, 0x3483283081481281086, 0x3683283081681281086, 0x3503483081501481086, 0x3603483081601481086, 0x3683503081681501086, 0x3303203101301201106, 0x3383203101381201106, 0x3403303101401301106, 0x3603303101601301106, 0x3603383101601381106, 0x3683383101681381106, 0x3683403101681401106, 0x3703283181701281186, 0x3603383181601381186, 0x3703383181701381186, 0x3603583181601581186, 0x3483303201481301206, 0x3703383201701381206, 0x3503483201501481206, 0x3703483201701481206, 0x3403303281401301286, 0x3483303281481301286, 0x3683403281681401286, 0x3703483281701481286, 0x3583403301581401306, 0x3603483301601481306, 0x3603583301601581306, 0x3783683401781681406, 0x3903883801101081006, 0x3983883801181081006, 0x3d03883801501081006, 0x3a03903801201101006, 0x3c03903801401101006, 0x3d83983801581181006, 0x3f03983801701181006, 0x3d03a03801501201006, 0x3f03a03801701201006, 0x3d83c03801581401006, 0x3f03c03801701401006, 0x3d83d03801581501006, 0x3e03903881601101086, 0x3e83903881681101086, 0x3a83983881281181086, 0x3e03983881601181086, 0x3c83a83881481281086, 0x3e83a83881681281086, 0x3d03c83881501481086, 0x3e03c83881601481086, 0x3e83d03881681501086, 0x3b03a03901301201106, 0x3b83a03901381201106, 0x3c03b03901401301106, 0x3e03b03901601301106, 0x3e83b83901681381106, 0x3e83c03901681401106, 0x3f03a83981701281186, 0x3e03b83981601381186, 0x3f03b83981701381186, 0x3e03d83981601581186, 0x3c83b03a01481301206, 0x3f03b83a01701381206, 0x3d03c83a01501481206, 0x3f03c83a01701481206, 0x3c03b03a81401301286, 0x3c83b03a81481301286, 0x3e83c03a81681401286, 0x3f03c03a81701401286, 0x3f03c83a81701481286, 0x3d83c03b01581401306, 0x3e03c83b01601481306, 0x3e03d83b01601581306, 0x3f83e03b81781601386, 0x3f83e83b81781681386, 0x3f83d83c01781581406, 0x3f83e83c01781681406, 0x3f83d03c81781501486, 0x3f83e03c81781601486, 0x3f83d83d01781581506, 0x3f83e83d01781681506, 0x3f83e03d81781601586, 0x2902882801901881806]
private def coreWords_12 : List Nat := [0x2982882801981881806, 0x2d02882801d01881806, 0x2a02902801a01901806, 0x2d82982801d81981806, 0x2f02982801f01981806, 0x2d02a02801d01a01806, 0x2f02a02801f01a01806, 0x2d82d02801d81d01806, 0x2e02902881e01901886, 0x2e82902881e81901886, 0x2a82982881a81981886, 0x2e02982881e01981886, 0x2c82a82881c81a81886, 0x2e02c82881e01c81886, 0x2e82d02881e81d01886, 0x2b02a02901b01a01906, 0x2b82a02901b81a01906, 0x2c02b02901c01b01906, 0x2e02b02901e01b01906, 0x2e02b82901e01b81906, 0x2e82b82901e81b81906, 0x2e82c02901e81c01906, 0x2f02a82981f01a81986, 0x2f02b82981f01b81986, 0x2e02d82981e01d81986, 0x2c82b02a01c81b01a06, 0x2f02b82a01f01b81a06, 0x2d02c82a01d01c81a06, 0x2f02c82a01f01c81a06, 0x2c02b02a81c01b01a86, 0x2c82b02a81c81b01a86, 0x2e82c02a81e81c01a86, 0x2f02c02a81f01c01a86, 0x2f02c82a81f01c81a86, 0x2d82c02b01d81c01b06, 0x2e02d82b01e01d81b06, 0x2f82d02c81f81d01c86, 0x2f82d82d01f81d81d06, 0x2f82e82d01f81e81d06, 0x2f82e02d81f81e01d86, 0x3103083001901881806, 0x3183083001981881806, 0x3503083001d01881806, 0x3203103001a01901806, 0x3403103001c01901806, 0x3583183001d81981806, 0x3703183001f01981806, 0x3503203001d01a01806, 0x3703203001f01a01806, 0x3583403001d81c01806, 0x3583503001d81d01806, 0x3603103081e01901886, 0x3683103081e81901886, 0x3283183081a81981886, 0x3603183081e01981886, 0x3483283081c81a81886, 0x3683283081e81a81886, 0x3503483081d01c81886, 0x3603483081e01c81886, 0x3683503081e81d01886, 0x3303203101b01a01906, 0x3383203101b81a01906, 0x3403303101c01b01906, 0x3603303101e01b01906, 0x3603383101e01b81906, 0x3683383101e81b81906, 0x3683403101e81c01906, 0x3703283181f01a81986, 0x3603383181e01b81986, 0x3703383181f01b81986, 0x3603583181e01d81986, 0x3483303201c81b01a06, 0x3703383201f01b81a06, 0x3503483201d01c81a06, 0x3703483201f01c81a06, 0x3403303281c01b01a86, 0x3483303281c81b01a86, 0x3683403281e81c01a86, 0x3703403281f01c01a86, 0x3703483281f01c81a86, 0x3583403301d81c01b06, 0x3603483301e01c81b06, 0x3603583301e01d81b06, 0x3783683381f81e81b86, 0x3783583401f81d81c06, 0x3783683401f81e81c06, 0x3783503481f81d01c86, 0x3783583501f81d81d06, 0x3783683501f81e81d06, 0x3783603581f81e01d86, 0x3983883801981881806, 0x3d03883801d01881806, 0x3a03903801a01901806, 0x3d83983801d81981806, 0x3f03983801f01981806, 0x3d03a03801d01a01806, 0x3f03a03801f01a01806, 0x3d83c03801d81c01806, 0x3d83d03801d81d01806, 0x3e83903881e81901886, 0x3e03983881e01981886, 0x3c83a83881c81a81886, 0x3e83a83881e81a81886, 0x3d03c83881d01c81886, 0x3e83d03881e81d01886, 0x3b03a03901b01a01906, 0x3b83a03901b81a01906, 0x3c03b03901c01b01906, 0x3e83b83901e81b81906, 0x3e03b83981e01b81986, 0x3f03b83981f01b81986, 0x3e03d83981e01d81986, 0x3c83b03a01c81b01a06, 0x3c03b03a81c01b01a86, 0x3c83b03a81c81b01a86, 0x3f03c83a81f01c81a86, 0x3d83c03b01d81c01b06, 0x3e03d83b01e01d81b06, 0x3f83e83b81f81e81b86, 0x3f83e03d81f81e01d86]
private def coreWords_13 : List Nat := [0x2a02902802202102006, 0x2e82902882682102086, 0x2c82b02a02482302206, 0x2f02c02a82702402286, 0x2e02d82b02602582306, 0x3203103002202102006, 0x3403103002402102006, 0x3503203002502202006, 0x3703203002702202006, 0x3603103082602102086, 0x3683103082682102086, 0x3483283082482282086, 0x3603483082602482086, 0x3303203102302202106, 0x3383203102382202106, 0x3403303102402302106, 0x3603303102602302106, 0x3603383102602382106, 0x3703283182702282186, 0x3703383182702382186, 0x3483303202482302206, 0x3703383202702382206, 0x3503483202502482206, 0x3703483202702482206, 0x3683403282682402286, 0x3703403282702402286, 0x3703483282702482286, 0x3603483302602482306, 0x3783603382782602386, 0x3783683402782682406, 0x3783703402782702406, 0x3783603482782602486, 0x3783683502782682506, 0x3d03a03802d02a02806, 0x3d83d03802d82d02806, 0x3e83a83882e82a82886, 0x3f03a83982f02a82986, 0x3f83e83b82f82e82b86, 0x3f83f03c02f82f02c06, 0x3f83d03c82f82d02c86, 0x3f83e83d02f82e82d06, 0x3d03883803503083006, 0x3d83983803583183006, 0x3f03983803703183006, 0x3f03a03803703203006, 0x3d83c03803583403006, 0x3d83d03803583503006, 0x3e03903883603103086, 0x3e83903883683103086, 0x3e03983883603183086, 0x3e83a83883683283086, 0x3d03c83883503483086, 0x3e03c83883603483086, 0x3e83d03883683503086, 0x3b83a03903383203106, 0x3c03b03903403303106, 0x3e03d83983603583186, 0x3f03c83a03703483206, 0x3e83c03a83683403286, 0x3f03c83a83703483286, 0x3e03d83b03603583306, 0x3f83f03b83783703386, 0x3f83d83c03783583406, 0x3f83f03c03783703406, 0x3f83d03c83783503486, 0x3f83e03c83783603486, 0x3f83f03c83783703486, 0x3f83d83d03783583506, 0x3f83e03d83783603586, 0x1181000980800180006, 0x1201000a00800200006, 0x1501000d00800500006, 0x1581000d80800580006, 0x1701000f00800700006, 0x1101080900880100086, 0x1181080980880180086, 0x1281080a80880280086, 0x1481080c80880480086, 0x1501080d00880500086, 0x1601080e00880600086, 0x1681080e80880680086, 0x1201100a00900200106, 0x1301100b00900300106, 0x1381100b80900380106, 0x1601100e00900600106, 0x1681100e80900680106, 0x1281180a80980280186, 0x1381180b80980380186, 0x1581180d80980580186, 0x1601180e00980600186, 0x1701180f00980700186, 0x1301200b00a00300206, 0x1381200b80a00380206, 0x1501200d00a00500206, 0x1701200f00a00700206, 0x1301280b00a80300286, 0x1481280c80a80480286, 0x1681280e80a80680286, 0x1701280f00a80700286, 0x1401300c00b00400306, 0x1481300c80b00480306, 0x1581300d80b00580306, 0x1601300e00b00600306, 0x1601380e00b80600386, 0x1681380e80b80680386, 0x1701380f00b80700386, 0x1781380f80b80780386, 0x1581400d80c00580406, 0x1681400e80c00680406, 0x1701400f00c00700406, 0x1781400f80c00780406, 0x1501480d00c80500486, 0x1601480e00c80600486, 0x1701480f00c80700486, 0x1781480f80c80780486, 0x1581500d80d00580506, 0x1681500e80d00680506, 0x1781500f80d00780506, 0x1601580e00d80600586, 0x1781580f80d80780586]
private def coreWords_14 : List Nat := [0x1781600f80e00780606, 0x1781680f80e80780686, 0x1781700f80f00780706, 0x1901800900800100006, 0x1981800980800180006, 0x1a01800a00800200006, 0x1d01800d00800500006, 0x1d81800d80800580006, 0x1f01800f00800700006, 0x1901880900880100086, 0x1981880980880180086, 0x1c81880c80880480086, 0x1d01880d00880500086, 0x1e01880e00880600086, 0x1e81880e80880680086, 0x1a01900a00900200106, 0x1b01900b00900300106, 0x1e01900e00900600106, 0x1e81900e80900680106, 0x1a81980a80980280186, 0x1b81980b80980380186, 0x1d81980d80980580186, 0x1e01980e00980600186, 0x1f01980f00980700186, 0x1b01a00b00a00300206, 0x1b81a00b80a00380206, 0x1c81a00c80a00480206, 0x1d01a00d00a00500206, 0x1f01a00f00a00700206, 0x1b01a80b00a80300286, 0x1c01a80c00a80400286, 0x1c81a80c80a80480286, 0x1e81a80e80a80680286, 0x1f01a80f00a80700286, 0x1c01b00c00b00400306, 0x1c81b00c80b00480306, 0x1d81b00d80b00580306, 0x1e01b00e00b00600306, 0x1e01b80e00b80600386, 0x1e81b80e80b80680386, 0x1f01b80f00b80700386, 0x1f81b80f80b80780386, 0x1d81c00d80c00580406, 0x1e81c00e80c00680406, 0x1f01c00f00c00700406, 0x1f01c80f00c80700486, 0x1f81c80f80c80780486, 0x1d81d00d80d00580506, 0x1e81d00e80d00680506, 0x1f81d00f80d00780506, 0x1e01d80e00d80600586, 0x1f81d80f80d80780586, 0x1f81e00f80e00780606, 0x1f81e80f80e80780686, 0x1f81f00f80f00780706, 0x2102000900800100006, 0x2502000d00800500006, 0x2582000d80800580006, 0x2702000f00800700006, 0x2182080980880180086, 0x2482080c80880480086, 0x2602080e00880600086, 0x2682080e80880680086, 0x2202100a00900200106, 0x2402100c00900400106, 0x2602100e00900600106, 0x2682100e80900680106, 0x2282180a80980280186, 0x2382180b80980380186, 0x2582180d80980580186, 0x2602180e00980600186, 0x2702180f00980700186, 0x2302200b00a00300206, 0x2382200b80a00380206, 0x2502200d00a00500206, 0x2702200f00a00700206, 0x2482280c80a80480286, 0x2682280e80a80680286, 0x2702280f00a80700286, 0x2482300c80b00480306, 0x2582300d80b00580306, 0x2602380e00b80600386, 0x2682380e80b80680386, 0x2702380f00b80700386, 0x2782380f80b80780386, 0x2682400e80c00680406, 0x2702400f00c00700406, 0x2782400f80c00780406, 0x2702480f00c80700486, 0x2782480f80c80780486, 0x2682500e80d00680506, 0x2782500f80d00780506, 0x2602580e00d80600586, 0x2782580f80d80780586, 0x2782600f80e00780606, 0x2782680f80e80780686, 0x2782700f80f00780706, 0x2d02800d00800500006, 0x2d82800d80800580006, 0x2f02800f00800700006, 0x2902880900880100086, 0x2982880980880180086, 0x2c82880c80880480086, 0x2e02880e00880600086, 0x2e82880e80880680086, 0x2a02900a00900200106, 0x2b02900b00900300106, 0x2e82900e80900680106, 0x2a82980a80980280186, 0x2b82980b80980380186, 0x2d82980d80980580186, 0x2e02980e00980600186, 0x2f02980f00980700186, 0x2d02a00d00a00500206, 0x2f02a00f00a00700206, 0x2b02a80b00a80300286, 0x2c82a80c80a80480286, 0x2e82a80e80a80680286, 0x2f02a80f00a80700286, 0x2c82b00c80b00480306]
private def coreWords_15 : List Nat := [0x2d82b00d80b00580306, 0x2e02b00e00b00600306, 0x2f02b80f00b80700386, 0x2f82b80f80b80780386, 0x2d82c00d80c00580406, 0x2e82c00e80c00680406, 0x2f82c00f80c00780406, 0x2d02c80d00c80500486, 0x2e02c80e00c80600486, 0x2f02c80f00c80700486, 0x2f82c80f80c80780486, 0x2d82d00d80d00580506, 0x2e82d00e80d00680506, 0x2f82d00f80d00780506, 0x2e02d80e00d80600586, 0x2f82d80f80d80780586, 0x2f82e00f80e00780606, 0x2f82e80f80e80780686, 0x2f82f00f80f00780706, 0x1901801101000100006, 0x1981801181000180006, 0x1a01801201000200006, 0x1c01801401000400006, 0x1d01801501000500006, 0x1d81801581000580006, 0x1f01801701000700006, 0x1901881101080100086, 0x1981881181080180086, 0x1d01881501080500086, 0x1e01881601080600086, 0x1e81881681080680086, 0x1a01901201100200106, 0x1b01901301100300106, 0x1b81901381100380106, 0x1c01901401100400106, 0x1e01901601100600106, 0x1e81901681100680106, 0x1a81981281180280186, 0x1b81981381180380186, 0x1d81981581180580186, 0x1e01981601180600186, 0x1f01981701180700186, 0x1b01a01301200300206, 0x1b81a01381200380206, 0x1d01a01501200500206, 0x1f01a01701200700206, 0x1b01a81301280300286, 0x1c01a81401280400286, 0x1c81a81481280480286, 0x1e81a81681280680286, 0x1f01a81701280700286, 0x1c01b01401300400306, 0x1c81b01481300480306, 0x1d81b01581300580306, 0x1e01b01601300600306, 0x1e01b81601380600386, 0x1e81b81681380680386, 0x1f01b81701380700386, 0x1d81c01581400580406, 0x1e81c01681400680406, 0x1f01c01701400700406, 0x1d01c81501480500486, 0x1e01c81601480600486, 0x1f01c81701480700486, 0x1d81d01581500580506, 0x1e81d01681500680506, 0x1e01d81601580600586, 0x2182001181000180006, 0x2202001201000200006, 0x2582001581000580006, 0x2182081181080180086, 0x2602081601080600086, 0x2202101201100200106, 0x2302101301100300106, 0x2382101381100380106, 0x2682101681100680106, 0x2282181281180280186, 0x2382181381180380186, 0x2582181581180580186, 0x2602181601180600186, 0x2702181701180700186, 0x2302201301200300206, 0x2382201381200380206, 0x2502201501200500206, 0x2702201701200700206, 0x2302281301280300286, 0x2482281481280480286, 0x2682281681280680286, 0x2702281701280700286, 0x2402301401300400306, 0x2482301481300480306, 0x2582301581300580306, 0x2602301601300600306, 0x2682381681380680386, 0x2702381701380700386, 0x2582401581400580406, 0x2682401681400680406, 0x2502481501480500486, 0x2602481601480600486, 0x2702481701480700486, 0x2582501581500580506, 0x2682501681500680506, 0x2602581601580600586, 0x3183001181000180006, 0x3203001201000200006, 0x3583001581000580006, 0x3703001701000700006, 0x3183081181080180086, 0x3483081481080480086, 0x3503081501080500086, 0x3603081601080600086, 0x3683081681080680086, 0x3203101201100200106, 0x3303101301100300106, 0x3683101681100680106, 0x3283181281180280186, 0x3383181381180380186, 0x3583181581180580186, 0x3603181601180600186, 0x3703181701180700186]
private def coreWords_16 : List Nat := [0x3303201301200300206, 0x3383201381200380206, 0x3483201481200480206, 0x3503201501200500206, 0x3703201701200700206, 0x3303281301280300286, 0x3483281481280480286, 0x3683281681280680286, 0x3703281701280700286, 0x3403301401300400306, 0x3483301481300480306, 0x3583301581300580306, 0x3603301601300600306, 0x3683381681380680386, 0x3703381701380700386, 0x3783381781380780386, 0x3583401581400580406, 0x3683401681400680406, 0x3703401701400700406, 0x3503481501480500486, 0x3703481701480700486, 0x3783481781480780486, 0x3583501581500580506, 0x3683501681500680506, 0x3603581601580600586, 0x3783581781580780586, 0x3783681781680780686, 0x2d02801d01800500006, 0x2d82801d81800580006, 0x2f02801f01800700006, 0x2982881981880180086, 0x2c82881c81880480086, 0x2d02881d01880500086, 0x2e02881e01880600086, 0x2e82881e81880680086, 0x2b02901b01900300106, 0x2b82901b81900380106, 0x2e02901e01900600106, 0x2e82901e81900680106, 0x2a82981a81980280186, 0x2b82981b81980380186, 0x2d82981d81980580186, 0x2e02981e01980600186, 0x2f02981f01980700186, 0x2b02a01b01a00300206, 0x2d02a01d01a00500206, 0x2f02a01f01a00700206, 0x2b02a81b01a80300286, 0x2c02a81c01a80400286, 0x2c82a81c81a80480286, 0x2e82a81e81a80680286, 0x2f02a81f01a80700286, 0x2c82b01c81b00480306, 0x2d82b01d81b00580306, 0x2e02b01e01b00600306, 0x2e82b81e81b80680386, 0x2f02b81f01b80700386, 0x2f82b81f81b80780386, 0x2e82c01e81c00680406, 0x2f02c01f01c00700406, 0x2f82c01f81c00780406, 0x2f02c81f01c80700486, 0x2f82c81f81c80780486, 0x2d82d01d81d00580506, 0x2e82d01e81d00680506, 0x2f82d01f81d00780506, 0x2e02d81e01d80600586, 0x2f82d81f81d80780586, 0x2f82e01f81e00780606, 0x2f82e81f81e80780686, 0x2f82f01f81f00780706, 0x3183001981800180006, 0x3203001a01800200006, 0x3583001d81800580006, 0x3703001f01800700006, 0x3183081981880180086, 0x3503081d01880500086, 0x3603081e01880600086, 0x3683081e81880680086, 0x3203101a01900200106, 0x3303101b01900300106, 0x3383101b81900380106, 0x3603101e01900600106, 0x3683101e81900680106, 0x3283181a81980280186, 0x3383181b81980380186, 0x3583181d81980580186, 0x3603181e01980600186, 0x3703181f01980700186, 0x3303201b01a00300206, 0x3383201b81a00380206, 0x3503201d01a00500206, 0x3703201f01a00700206, 0x3303281b01a80300286, 0x3483281c81a80480286, 0x3683281e81a80680286, 0x3703281f01a80700286, 0x3403301c01b00400306, 0x3483301c81b00480306, 0x3583301d81b00580306, 0x3683381e81b80680386, 0x3703381f01b80700386, 0x3783381f81b80780386, 0x3583401d81c00580406, 0x3683401e81c00680406, 0x3703401f01c00700406, 0x3503481d01c80500486, 0x3703481f01c80700486, 0x3783481f81c80780486, 0x3583501d81d00580506, 0x3683501e81d00680506, 0x3783501f81d00780506, 0x3603581e01d80600586, 0x3783581f81d80780586, 0x3783601f81e00780606, 0x3783681f81e80780686, 0x3783701f81f00780706, 0x2e82902682100680106, 0x2a82982282180280186, 0x2d82982582180580186]
private def coreWords_17 : List Nat := [0x2e02982602180600186, 0x2e82a82682280680286, 0x2f02a82702280700286, 0x2d82b02582300580306, 0x2f82b82782380780386, 0x2f02c82702480700486, 0x2d82d02582500580506, 0x2f82d02782500780506, 0x2e02d82602580600586, 0x2f82d82782580780586, 0x2f82e82782680780686, 0x3203102202100200106, 0x3303102302100300106, 0x3383102382100380106, 0x3683102682100680106, 0x3283182282180280186, 0x3383182382180380186, 0x3603182602180600186, 0x3303202302200300206, 0x3383202382200380206, 0x3703202702200700206, 0x3303282302280300286, 0x3483282482280480286, 0x3683282682280680286, 0x3703282702280700286, 0x3403302402300400306, 0x3583302582300580306, 0x3603302602300600306, 0x3603382602380600386, 0x3683382682380680386, 0x3703382702380700386, 0x3783382782380780386, 0x3583402582400580406, 0x3703402702400700406, 0x3703482702480700486, 0x3683502682500680506, 0x3783502782500780506, 0x3603582602580600586, 0x3783582782580780586, 0x3783682782680780686, 0x3783702782700780706, 0x1881801081000880806, 0x1901801101000900806, 0x1981801181000980806, 0x1a01801201000a00806, 0x1c01801401000c00806, 0x1d01801501000d00806, 0x1d81801581000d80806, 0x1f01801701000f00806, 0x1901881101080900886, 0x1981881181080980886, 0x1a81881281080a80886, 0x1c81881481080c80886, 0x1d01881501080d00886, 0x1e01881601080e00886, 0x1e81881681080e80886, 0x1a01901201100a00906, 0x1b01901301100b00906, 0x1b81901381100b80906, 0x1c01901401100c00906, 0x1e01901601100e00906, 0x1e81901681100e80906, 0x1a81981281180a80986, 0x1b81981381180b80986, 0x1d81981581180d80986, 0x1e01981601180e00986, 0x1f01981701180f00986, 0x1b01a01301200b00a06, 0x1b81a01381200b80a06, 0x1c81a01481200c80a06, 0x1d01a01501200d00a06, 0x1f01a01701200f00a06, 0x1b01a81301280b00a86, 0x1c81a81481280c80a86, 0x1e81a81681280e80a86, 0x1c01b01401300c00b06, 0x1c81b01481300c80b06, 0x1d81b01581300d80b06, 0x1e01b01601300e00b06, 0x1e01b81601380e00b86, 0x1d81c01581400d80c06, 0x1e81c01681400e80c06, 0x1d01c81501480d00c86, 0x1f01c81701480f00c86, 0x1d81d01581500d80d06, 0x1e81d01681500e80d06, 0x1e01d81601580e00d86, 0x2102001101000900806, 0x2182001181000980806, 0x2202001201000a00806, 0x2402001401000c00806, 0x2502001501000d00806, 0x2582001581000d80806, 0x2102081101080900886, 0x2282081281080a80886, 0x2502081501080d00886, 0x2602081601080e00886, 0x2202101201100a00906, 0x2302101301100b00906, 0x2602101601100e00906, 0x2682101681100e80906, 0x2382181381180b80986, 0x2582181581180d80986, 0x2602181601180e00986, 0x2702181701180f00986, 0x2302201301200b00a06, 0x2502201501200d00a06, 0x2702201701200f00a06, 0x2302281301280b00a86, 0x2682281681280e80a86, 0x2402301401300c00b06, 0x2482301481300c80b06, 0x2582301581300d80b06, 0x2602301601300e00b06, 0x2502481501480d00c86, 0x2582501581500d80d06, 0x2602581601580e00d86, 0x3883801081000880806, 0x3983801181000980806, 0x3a03801201000a00806]
private def coreWords_18 : List Nat := [0x3c03801401000c00806, 0x3d03801501000d00806, 0x3d83801581000d80806, 0x3f03801701000f00806, 0x3903881101080900886, 0x3983881181080980886, 0x3a83881281080a80886, 0x3c83881481080c80886, 0x3d03881501080d00886, 0x3e03881601080e00886, 0x3e83881681080e80886, 0x3a03901201100a00906, 0x3b03901301100b00906, 0x3c03901401100c00906, 0x3e83901681100e80906, 0x3a83981281180a80986, 0x3b83981381180b80986, 0x3d83981581180d80986, 0x3e03981601180e00986, 0x3f03981701180f00986, 0x3b03a01301200b00a06, 0x3b83a01381200b80a06, 0x3c83a01481200c80a06, 0x3d03a01501200d00a06, 0x3b03a81301280b00a86, 0x3c03a81401280c00a86, 0x3c83a81481280c80a86, 0x3e83a81681280e80a86, 0x3c03b01401300c00b06, 0x3c83b01481300c80b06, 0x3d83b01581300d80b06, 0x3e03b01601300e00b06, 0x3e83b81681380e80b86, 0x3f83b81781380f80b86, 0x3e83c01681400e80c06, 0x3f03c01701400f00c06, 0x3f83c01781400f80c06, 0x3d03c81501480d00c86, 0x3f03c81701480f00c86, 0x3f83c81781480f80c86, 0x3d83d01581500d80d06, 0x3e83d01681500e80d06, 0x3f83d01781500f80d06, 0x3f83d81781580f80d86, 0x3f83e01781600f80e06, 0x3f83e81781680f80e86, 0x2982801981800980806, 0x2d02801d01800d00806, 0x2f02801f01800f00806, 0x2982881981880980886, 0x2a82881a81880a80886, 0x2d02881d01880d00886, 0x2e82881e81880e80886, 0x2a02901a01900a00906, 0x2b02901b01900b00906, 0x2e82901e81900e80906, 0x2d82981d81980d80986, 0x2f02981f01980f00986, 0x2b02a01b01a00b00a06, 0x2d02a01d01a00d00a06, 0x2f02a01f01a00f00a06, 0x2b02a81b01a80b00a86, 0x2c02b01c01b00c00b06, 0x2c82b01c81b00c80b06, 0x2d82b01d81b00d80b06, 0x2e02b01e01b00e00b06, 0x2d82d01d81d00d80d06, 0x3883801881800880806, 0x3983801981800980806, 0x3a03801a01800a00806, 0x3d03801d01800d00806, 0x3983881981880980886, 0x3a83881a81880a80886, 0x3c83881c81880c80886, 0x3d03881d01880d00886, 0x3e83881e81880e80886, 0x3b03901b01900b00906, 0x3b83901b81900b80906, 0x3c03901c01900c00906, 0x3e83901e81900e80906, 0x3a83981a81980a80986, 0x3b83981b81980b80986, 0x3d83981d81980d80986, 0x3e03981e01980e00986, 0x3f03981f01980f00986, 0x3b03a01b01a00b00a06, 0x3b83a01b81a00b80a06, 0x3d03a01d01a00d00a06, 0x3c03a81c01a80c00a86, 0x3c03b01c01b00c00b06, 0x3c83b01c81b00c80b06, 0x3d83b01d81b00d80b06, 0x3e03b01e01b00e00b06, 0x3e83b81e81b80e80b86, 0x3e83c01e81c00e80c06, 0x3f03c81f01c80f00c86, 0x3d83d01d81d00d80d06, 0x3e83d01e81d00e80d06, 0x3f83d01f81d00f80d06, 0x2a82882282080a80886, 0x2b02902302100b00906, 0x2b82902382100b80906, 0x2b02a82302280b00a86, 0x2e02b02602300e00b06, 0x2e02b82602380e00b86, 0x3a03802a02800a00806, 0x3903882902880900886, 0x3983882982880980886, 0x3c83882c82880c80886, 0x3e83882e82880e80886, 0x3b03902b02900b00906, 0x3b83982b82980b80986, 0x3b03a02b02a00b00a06, 0x3f03a02f02a00f00a06, 0x3b03a82b02a80b00a86, 0x3e83a82e82a80e80a86, 0x3c03b02c02b00c00b06, 0x3c83b02c82b00c80b06, 0x3d83b02d82b00d80b06, 0x3e03b02e02b00e00b06]
private def coreWords_19 : List Nat := [0x3f83c82f82c80f80c86, 0x3f83e82f82e80f80e86, 0x3103001901801101006, 0x3203001a01801201006, 0x3503001d01801501006, 0x3583001d81801581006, 0x3183081981881181086, 0x3503081d01881501086, 0x3203101a01901201106, 0x3303101b01901301106, 0x3683101e81901681106, 0x3283181a81981281186, 0x3383181b81981381186, 0x3583181d81981581186, 0x3303201b01a01301206, 0x3483201c81a01481206, 0x3503201d01a01501206, 0x3703201f01a01701206, 0x3303281b01a81301286, 0x3403281c01a81401286, 0x3403301c01b01401306, 0x3583301d81b01581306, 0x3603301e01b01601306, 0x3583401d81c01581406, 0x3583501d81d01581506, 0x3683501e81d01681506, 0x3983801981801181006, 0x3a03801a01801201006, 0x3d83801d81801581006, 0x3983881981881181086, 0x3d03881d01881501086, 0x3e83881e81881681086, 0x3b03901b01901301106, 0x3b83901b81901381106, 0x3e83901e81901681106, 0x3a83981a81981281186, 0x3b83981b81981381186, 0x3d83981d81981581186, 0x3e03981e01981601186, 0x3b03a01b01a01301206, 0x3b83a01b81a01381206, 0x3d03a01d01a01501206, 0x3b03a81b01a81301286, 0x3e83a81e81a81681286, 0x3c03b01c01b01401306, 0x3c83b01c81b01481306, 0x3d83b01d81b01581306, 0x3e03b01e01b01601306, 0x3e03b81e01b81601386, 0x3d83c01d81c01581406, 0x3e83c01e81c01681406, 0x3f03c01f01c01701406, 0x3e83d01e81d01681506, 0x3103082102081101086, 0x3283082282081281086, 0x3503082502081501086, 0x3203102202101201106, 0x3303102302101301106, 0x3683102682101681106, 0x3583182582181581186, 0x3303202302201301206, 0x3383202382201381206, 0x3503202502201501206, 0x3303282302281301286, 0x3603302602301601306, 0x3683382682381681386, 0x3583502582501581506, 0x3683502682501681506, 0x3a03803203001201006, 0x3d03803503001501006, 0x3d83803583001581006, 0x3f03803703001701006, 0x3903883103081101086, 0x3983883183081181086, 0x3d03883503081501086, 0x3a83983283181281186, 0x3d83983583181581186, 0x3c83a03483201481206, 0x3d03a03503201501206, 0x3b03a83303281301286, 0x3c83a83483281481286, 0x3c83b03483301481306, 0x3d83b03583301581306, 0x3e83c03683401681406, 0x3d83d03583501581506, 0x3983802982801981806, 0x3d03882d02881d01886, 0x3e83882e82881e81886, 0x3a83982a82981a81986, 0x3b03a82b02a81b01a86, 0x3e83b82e82b81e81b86, 0x3f03c82f02c81f01c86, 0x3983803183001981806, 0x3d83803583001d81806, 0x3b03a03303201b01a06, 0x3b83a03383201b81a06, 0x3e83a83683281e81a86, 0x3d83b03583301d81b06, 0x3d83d03583501d81d06, 0x3e03d83603581e01d86, 0x1801000800004, 0x1881080880084, 0x1901100900104, 0x1981180980184, 0x1a01200a00204, 0x1a81280a80284, 0x1b01300b00304, 0x1b81380b80384, 0x1c01400c00404, 0x1c81480c80484, 0x1d01500d00504, 0x1d81580d80584, 0x1e01600e00604, 0x1e81680e80684, 0x1f01700f00704, 0x1f81780f80784, 0x2001000800004, 0x2081080880084, 0x2101100900104, 0x2181180980184]
private def coreWords_20 : List Nat := [0x2201200a00204, 0x2281280a80284, 0x2301300b00304, 0x2381380b80384, 0x2401400c00404, 0x2481480c80484, 0x2501500d00504, 0x2581580d80584, 0x2601600e00604, 0x2681680e80684, 0x2701700f00704, 0x2781780f80784, 0x2801800800004, 0x2881880880084, 0x2901900900104, 0x2981980980184, 0x2a01a00a00204, 0x2a81a80a80284, 0x2b01b00b00304, 0x2b81b80b80384, 0x2c01c00c00404, 0x2c81c80c80484, 0x2d01d00d00504, 0x2d81d80d80584, 0x2e01e00e00604, 0x2e81e80e80684, 0x2f01f00f00704, 0x2f81f80f80784, 0x2802000800004, 0x2882080880084, 0x2902100900104, 0x2982180980184, 0x2a02200a00204, 0x2a82280a80284, 0x2b02300b00304, 0x2b82380b80384, 0x2c02400c00404, 0x2c82480c80484, 0x2d02500d00504, 0x2d82580d80584, 0x2e02600e00604, 0x2e82680e80684, 0x2f02700f00704, 0x2f82780f80784, 0x3001801000004, 0x3081881080084, 0x3101901100104, 0x3181981180184, 0x3201a01200204, 0x3281a81280284, 0x3301b01300304, 0x3381b81380384, 0x3401c01400404, 0x3481c81480484, 0x3501d01500504, 0x3581d81580584, 0x3601e01600604, 0x3681e81680684, 0x3701f01700704, 0x3002001000004, 0x3082081080084, 0x3102101100104, 0x3182181180184, 0x3202201200204, 0x3282281280284, 0x3302301300304, 0x3382381380384, 0x3402401400404, 0x3482481480484, 0x3502501500504, 0x3582581580584, 0x3602601600604, 0x3682681680684, 0x3702701700704, 0x3801801000804, 0x3881881080884, 0x3901901100904, 0x3981981180984, 0x3a01a01200a04, 0x3a81a81280a84, 0x3b01b01300b04, 0x3b81b81380b84, 0x3c01c01400c04, 0x3c81c81480c84, 0x3d01d01500d04, 0x3d81d81580d84, 0x3e01e01600e04, 0x3e81e81680e84, 0x3f01f01700f04, 0x3802801800804, 0x3882881880884, 0x3902901900904, 0x3982981980984, 0x3a02a01a00a04, 0x3a82a81a80a84, 0x3b02b01b00b04, 0x3b82b81b80b84, 0x3c02c01c00c04, 0x3c82c81c80c84, 0x3d02d01d00d04, 0x3d82d81d80d84, 0x3e82e81e80e84, 0x3f02f01f00f04, 0x3803001801004, 0x3883081881084, 0x3903101901104, 0x3983181981184, 0x3a03201a01204, 0x3a83281a81284, 0x3b03301b01304, 0x3b83381b81384, 0x3c03401c01404, 0x3c83481c81484, 0x3d03501d01504, 0x3d83581d81584, 0x3e03601e01604, 0x3e83681e81684, 0x3f03701f01704, 0x7c07406404c04401400c0048, 0xfc0f40e40cc0c409408c0848]
private def coreWords_21 : List Nat := [0x17c17416414c14411410c1048, 0x1fc1f41e41cc1c419418c1848, 0x78070068060048040030028018010008000c, 0x78070068060058050040028020010008000c, 0x78070068060058050048028020010008000c, 0x78070068060050048040030028010008000c, 0x78070068060058050040038028010008000c, 0x78070068060058050048040028010008000c, 0x78070068060058050048040028020008000c, 0x78070068060048040038030028020010008c, 0x78070068060058040038030028020010008c, 0x78070068060058050048030028020010008c, 0x78070068060058050048038028020010008c, 0x78070068060050048040038030020010008c, 0x78070068060058048040038030020010008c, 0x78070068060058048040038030028010008c, 0x78070068060058050048040030028020008c, 0xfc1782, 0x4001780f83, 0x17c0fc4003, 0x4040f41703, 0x4044081700f04, 0x4041740f44084, 0x40c0ec1683, 0x40c4101680e84, 0x40c16c0ec4104, 0x4140e41603, 0x4144181600e04, 0x4141640e44184, 0x41c0dc1583, 0x7c0f82, 0x5f80f80783, 0x5fc0740f03, 0x5fc6000f00704, 0x5fc0f40746004, 0x60406c0e83, 0x6046080e80684, 0x6040ec06c6084, 0x60c0640e03, 0x60c6100e00604, 0x60c0e40646104, 0x61405c0d83, 0x6146180d80584, 0x6140dc05c6184, 0x61c0540d03, 0x7c1782, 0x9f01780783, 0x9f41740749f84, 0x9fc06c1683, 0x9fca001680684, 0xa040641603, 0xde80f80783, 0xdec0740f03, 0xdecdf00f00704, 0xdf406c0e83, 0xdf4df80e80684, 0xdfce000e00604, 0xdfc0e4064e004, 0xe0405c0d83, 0xe04e080d80584, 0xe040dc05ce084, 0xe0c0540d03, 0x11e01780783, 0x11e40741703, 0x15d81f80783, 0x15dc0741f03, 0x15dd5e01f00704, 0x15dc1f40755e04, 0x15e406c1e83, 0x15e55e81e80684, 0x15e41ec06d5e84, 0x15ec0641e03, 0x15ec1e40655f04, 0x15f55f81d80584, 0x15fc0541d03, 0x17d01f80783, 0x17d40741f03, 0x17d41f40757d84, 0x17dd7e01e80684, 0x17e40641e03, 0x7c0602, 0x1bc80780603, 0x1bcc0740483, 0x1bcdbd00700484, 0x1bcc07404dbd04, 0x1bd406c0583, 0x1bd5bd80680584, 0x1bddbe00600104, 0x1be5be80580384, 0x1bec0540183, 0x1bec05401dbf04, 0x1bf404c00dbf84, 0x1bfdc000780404, 0x1c05c080380304, 0x1c0dc100680304, 0x1c1405402dc184, 0x1c1c02c025c204, 0x1c2402401dc284, 0x1c2dc300400104, 0x1c3400c005c384, 0x1c3c074005c404, 0x1c440fc0e03, 0x1c440fc0e5c484, 0x1c4dc500f00c84, 0x1c540ec0d83, 0x7c0482, 0x1fc00780483, 0x1fc40740783, 0x1fc5fc80780704, 0x1fcc06c0203, 0x1fcdfd00680204, 0x1fd40640083, 0x1fd5fd80600084, 0x1fd406400dfd84, 0x1fdc05c0283, 0x1fddfe00580284, 0x1fdc05c02dfe04, 0x1fe40540303, 0x1fe5fe80500304, 0x1fedff00600484]
private def coreWords_22 : List Nat := [0x1ff40440703, 0x7c0702, 0x23b80780703, 0x23be3c00700404, 0x23c406c0183, 0x23c63c80680184, 0x23cc0640483, 0x23ce3d00600484, 0x23cc06404e3d04, 0x23d405c0203, 0x23d63d80580204, 0x23d405c0263d84, 0x23dc0540383, 0x23de3e00500384, 0x23e404c0783, 0x7c0102, 0x27b00780103, 0x27b40740083, 0x27b67b80700084, 0x27b407400e7b84, 0x27bc06c0383, 0x27be7c00680384, 0x27c40640403, 0x27c67c80600404, 0x27cc05c0303, 0x27ce7d00580304, 0x27cc05c0367d04, 0x27d40540203, 0x27d67d80500204, 0x27d40540267d84, 0x27dc04c0003, 0x27dc04c0067e04, 0x27e67e80600404, 0x27ee7f00680384, 0x27f67f80580304, 0x27f405c0367f84, 0x27fe8000280184, 0x27fc02c01e8004, 0x28068080500204, 0x28040540268084, 0x280e8100280184, 0x280c02c01e8104, 0x28168180780104, 0x281e8200700084, 0x281c07400e8204, 0x282404c0068284, 0x282c0fc0903, 0x282e8300f80904, 0x282c0fc0968304, 0x28340f40883, 0x28368380f00884, 0x28340f408e8384, 0x283c0ec0b83, 0x283c0ec0be8404, 0x28468480e00c04, 0x284e8500d80b04, 0x28540d40a68584, 0x285c0cc0803, 0x7c0082, 0x2ba80780083, 0x2bac0740603, 0x2baebb00700604, 0x2bac074066bb04, 0x2bb406c0283, 0x2bb6bb80680284, 0x2bbc0640003, 0x2bbebc00600004, 0x2bbc064006bc04, 0x2bc405c0503, 0x2bc6bc80580504, 0x2bc405c056bc84, 0x2bcc0540683, 0x2bcebd00680504, 0x2bd404c0103, 0x2bd404c016bd84, 0x2bdc04c046be04, 0x2be6be80380184, 0x2bec0340203, 0x7c0402, 0x2fa00780403, 0x2fa40740003, 0x2fa6fa80700004, 0x2fa4074006fa84, 0x2fac06c0303, 0x2faefb00680304, 0x2fac06c036fb04, 0x2fb40640783, 0x2fb6fb80780604, 0x2fbc05c0683, 0x2fbefc00680584, 0x2fc40540283, 0x2fc405402efc84, 0x2fcc07404efd04, 0x2fd6fd80400104, 0x2fdefe00580384, 0x2fe6fe80380304, 0x2fec02c026ff04, 0x2ff402401eff84, 0x2ffc05401f0004, 0x30070080600104, 0x300c04c00f0104, 0x301400c0070184, 0x301c0fc0c03, 0x7c0002, 0x33980780003, 0x339c0740103, 0x339f3a00700104, 0x339c0740173a04, 0x33a406c0503, 0x33a73a80680504, 0x33a406c0573a84, 0x33ac0640703, 0x33af3b00700604, 0x33ac0740673b04, 0x33b73b80580184, 0x33bc0540583, 0x33bf3c00580504, 0x33c404c0473c84, 0x33cc0440083]
private def coreWords : List Nat := coreWords_0 ++ coreWords_1 ++ coreWords_2 ++ coreWords_3 ++ coreWords_4 ++ coreWords_5 ++ coreWords_6 ++ coreWords_7 ++ coreWords_8 ++ coreWords_9 ++ coreWords_10 ++ coreWords_11 ++ coreWords_12 ++ coreWords_13 ++ coreWords_14 ++ coreWords_15 ++ coreWords_16 ++ coreWords_17 ++ coreWords_18 ++ coreWords_19 ++ coreWords_20 ++ coreWords_21 ++ coreWords_22
private def coreClauses := coreWords.map fun w => (unpackEntry 0 12 w).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem coreEq : makeRecipeCore 36770304 0 ps39 [] 2759 c39_fullinput = coreClauses := by decide +kernel

private def tree0 : Clauses := loadBalancedAux (coreClauses.headD (0,0)) 12 coreClauses

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tree0Valid {v} (hv : ∀ c ∈ makeRecipeCore 36770304 0 ps39 [] 2759 c39_fullinput, CheckpointKernel.validCl v c) :
    tree0.All (CheckpointKernel.validCl v) := by
  rw [coreEq] at hv
  unfold tree0
  exact loadBalancedAux_all (hv _ (by decide +kernel)) _ _ hv

private def patchWords0_0 : List Nat := [0x6c0640540784006, 0x38c1782015, 0xd41781500700680486017, 0x6c05c0780704020, 0xd4178150070068040602c, 0x6c05c078302e, 0x5403c1780f00185069, 0x1780600583079, 0x541780f00a00185080, 0x2a41243881880885089, 0x6c178210d, 0x541780f00400185180, 0x6c07804831ab, 0xd40541780f001851b7, 0x7417821d7, 0x23d405e3d831dc, 0x840541780f0018521a, 0x9c178168070068048621b, 0x15413c0a41780600286226, 0x2ac12c1780900105227, 0x2a4124178098018522d, 0x2b417413411c0f0098070018822e, 0x2a01780a00204292, 0x339c0773a03294, 0xd41780f00a807002801801082a1, 0x16c1440c40bc17803803001882a3, 0x16c0d405417815007006872c1, 0x1fc1b40180080005332, 0x1780f00c80c00a8090070038018010a334, 0x3201781200204338, 0xdc0bc0640880780480087371, 0x1fc1a42a829828853a0, 0x5404417813843a1, 0x1fcc06405c04407807006805083a8, 0x25c1dc1c81a01780f00c80a0088942f, 0x13c1781580d80d00c06433, 0x16c1780e00d84434, 0xf40ec178346a, 0xbc0b40540341781681501301080d0080038018d46b, 0x36c0ec0e40dc09c0600580188471, 0x2cc2c02800d80c00900807495, 0x26c1ec35815805854b2, 0x3ac05c05402c0040d80d008084b5, 0x1540bc04c02417816006003884b9, 0x28017808000044bd, 0xd40b417807003854c8, 0x29817809801844d0, 0x1b41d817815815010003801884e8, 0x17814006805804054ea, 0x37c35c31433807003801874ed, 0x60c1781600e0456a, 0x3ec3b40cc0340041781680808589, 0x3b43840540343880e80d00888596, 0x16c0f41781500d85597, 0x13c05c05404c1781500e80d00c80b0088038018d598, 0x4144181603599, 0x1780a8090028010559a, 0xdc1780c0070068040659b, 0x84054178160158068060030010959c, 0x14413c050048008559d, 0x1fc1b41581381180c80a8088058038018b59e, 0x13c1040d40bc1405611, 0x36c0bc0ac054178168150060038028010b64f, 0x3d40543f81781400c06686, 0x1781702692, 0x6040dc0c40a406406866af, 0x27b40bc05401c1781600f00a0098080060028c6c8, 0x2b01780b0030471e, 0x15c14413c1780d8098080068048028010b738, 0xdc3b0178070068058040038018978f, 0x3d405403c01c1381180b80988795, 0x1c1781500504799, 0xec0a41781601585842, 0x1781301101080b00900887855, 0x6403c0780700680480187856, 0x3ac1240bc05402c0041781581501000a8088080060e86d, 0x16c12405c1a01781300f00e80d00a80a0088060038010f89a, 0x5c0240e80a8088068689c, 0x1540bc178160060038028010889d, 0x1d41b419807003801868cc, 0x1f41ec15813005803068df, 0xbc06403c0041780f068e2, 0x1781601581300f00d008805002098e7, 0xbc01c178160050040038010893b, 0x1781200a0020493c, 0x1fc1a41281080a80886947, 0xbc06401c178160050697c, 0xc40bc05401c1780f00a0058040028a9ea, 0x5416812811010806800879f4, 0xc40bc0b409c3d03886a06, 0x2fc2b42f00700180006a07, 0x1e41a41780400285a08, 0x6c04c0440d80980806a09, 0x1540cc1781680f00e00680408a0a, 0x13c1781500d80d00c86a16, 0x540e80a80900880680087a17, 0x3343703380780700380187a2b, 0xdc1780b80700680386a5b, 0x640540043b01780186aa3, 0x17415c0f40dc4aa5, 0x2fb6fb80783aa7, 0xd40943f03983800806ac7, 0xcc0bc1581401005ac9, 0x16c14c3d83983801586aca, 0x5404c03c0780700680307acb, 0x1780c00700680400306acc, 0x1781280a80284ace, 0x4140e44183acf, 0x640541401301280306ad0, 0x1ac1781281100280106ad1, 0x640c80a80880780700480088ad2, 0x1741540e00b00905ad3, 0x1781180980184ad4, 0xf40dc1681101080886ad5, 0x1741540f40d44ad7, 0x1540f41780680505ad9, 0x1ec1cc0d80980805ada, 0x6404403c0780700686adb, 0x5c04c0e80900880086adc, 0x2542440600380185add]
private def patchWords0_1 : List Nat := [0x1741540f40d40905ade, 0x15c15413c1080c80a80887adf, 0x1ec1a80d80980800700480300289ae0, 0x1781080880084ae1, 0x1781300b00304ae2, 0xec0cc0c400c1781580f07ae4, 0x1fc1b41a00f00d00a00807ae5, 0xd40bc1401301285ae6, 0x1fc1b41501081000700380188ae7, 0x540441781601385ae8, 0xec0dc0bc1481281086ae9, 0xc40bc1781501485aea, 0xec0dc1780700480306aec, 0x5404c03c0780700686aed, 0x1fc1a40d8098080070068048030028008baee, 0x1781100900104aef, 0x35c0ec0dc0bc0940680380108af0, 0xcc04401c1781680680500088af1, 0x1443a01a01680a0070068040030028008baf2, 0xdc0942281601581300e8070068028aaf3, 0x1fc1ec1b41800f00980807af4, 0xdc06405c0541780f00e87af5, 0x2bb67d405c04c0680600500008af6, 0x1781680680400385af7, 0x1fc1a41681080680600180088af8, 0x1ec1981800f00d80980807af9, 0x1c81880e00d00c80a80887afa, 0x1fc1b41081000880806afb, 0x1781000800004afc, 0x3cc04c0440041401000c00808aff, 0x14c0cc054178160158130080060040030028cb00, 0x3e83881681501281101087b01, 0x1fc1b40d00880800700380188b03, 0x3d43ac3b01601301106b05, 0x5401c1401301105b07, 0x7405c0780604b08, 0x34c0cc0c41781680680400280109b09, 0x33431c3380780680386b0a, 0x27c405c05404c01c0606b0b, 0x14413c1780d00c85b0d, 0xec0b40f00700180006b0e, 0xe40d41780700405b10, 0x1dc1cc0680380105b11, 0x7401c0780084b12, 0x1fc1dc18c1c80f00c80a07b13, 0x2a42e82c00780680400287b14, 0x1f41ec1b00e00d80b06b15, 0x1fc1d419c0400300106b16, 0x1fc1d41381180b8098040030028010ab17, 0x1fc1c01b00400300280107b18]
private def patchWords0 : List Nat := patchWords0_0 ++ patchWords0_1
private def patch0 : Patch := patchWords0.map (unpackEntry 12 12)
private def chunkGoal0 : Prop :=
  ∀ (v : Nat → Bool), tree0.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch0, CheckpointKernel.validCl v e.2

private def chunkCheck0 (trace : List Nat) : Bool :=
  checkChunk 12 4095 72 768 tree0
    (CheckpointKernel.BitStream.mk 0 0 trace) patch0

theorem chunkSound0 {trace} (h : chunkCheck0 trace = true) : chunkGoal0 :=
  fun _ => checkChunk_all h

private def tree1 : Clauses := applyPatch tree0 patch0
private def patchWords1_0 : List Nat := [0x6c01c078301c, 0x1c00c058040030502c, 0x541780f03069, 0x4c03c01c058040030606b, 0x2741f40e80d8068058607b, 0x16c14405e7c01781381100a0040038028010c080, 0x2b42842f80780680386110, 0x1741540600300105180, 0x1f41ec06005803051b7, 0x16c15c17004802051ba, 0x2b416c1340f80e807806871db, 0x17416c060058030521a, 0xf00680580500400300100008220, 0x2741f42b00b00305227, 0x5402c3c83880d00c80a8088822e, 0x3c01c1700580400306256, 0x2741f433013003052b3, 0x27426c0600580305308, 0x2742540600300105380, 0x2f41741142b013006005803001093af, 0x16c01c1700f005804804003002893bd, 0xec0dc0f004802053c0, 0x1b419c0f80e80d05468, 0x2f418417415c0e00d8080078068060058050000d46b, 0x17c4081700f00480400387472, 0xec09c1481301200b06476, 0x16c1700f00d805804802074a1, 0x16c0ec0b405804803803002084a2, 0x2fa406402c07807006803074ab, 0x2b417415c1340ec0dc00c168068040038010c4af, 0x1b41d80f80d80980800780588523, 0x2a416c144124178040028756a, 0x1700f00e80d8070068058757e, 0x2741f41940d40941501100500109589, 0x2741f41680e8068559c, 0x1fc1b41681101080f00d80980809600, 0x3c01c0d80580400306607, 0x2f42741f42e82681e80e00d8060058a619, 0x17415c13c1680e80a8088763a, 0x2741f4110090010564f, 0x2741f40e80e00900680600108682, 0x17c1141700f00a80986686, 0x1781580d8078058568f, 0x26c1ec1600e00605693, 0x1740f00e8070068058050040030000a6a0, 0x2741f41500d005056a1, 0x2741f419417c0f8090080078058050010000c6c7, 0x2741f41300b003056c8, 0xec0cc0d005805000066c9, 0x2741f41941140d009005001086d1, 0x17c1741340b41680e8088078068038a6df, 0x2541d42b00b003056f1, 0xec03c01c05804003066f2, 0x2f41742b01300b009003001086fa, 0x1740dc01c1580e8058048040030028a6fb, 0x17415c13c0dc1680e80887703, 0xf41681500e80c00680500400109709, 0x17416c0d80b00580306716, 0x2741f41940dc158110058010871e, 0x1f41e40e80d00680506738, 0x16c15c0f00c80a05752, 0xb41701381180f00e80b8078068038a753, 0x1701580f00d80700586762, 0xc41581501181000d80807766, 0x27c25c22c120110100676b, 0x16c0ec0f00b0058048030020878e, 0xf40ec1e81701681181101081000f80d80780700680580310793, 0x1740f40e41680e80780680508795, 0x1f417406806005805003001087f5, 0x35c0dc3701681280e8070068048028a7fb, 0x3c01c1e80d805804003077fd, 0x15c1141700700480286806, 0x1fc1ec1b40f00980806818, 0xdc0b41681581300f80f00e8058048040030028d81a, 0x3701701300b0070030681b, 0xdc0cc0e80680380106821, 0x17415c1680e80a80880680380109828, 0x2f01580f00d80700586847, 0x1700f00e80b0070068030784b, 0x2f42b42e81e81d01886863, 0x2fc405403c386d, 0x1b41d01681501000680500008894, 0x2741f40e80b00680306897, 0x2041842701f00f80f0078070889a, 0x1ec1b40fc0b41f00f068a0, 0x26c1ec1300b003058a9, 0xec0dc1701580f8098078068058038010b8ac, 0x17c17413409808808068b8, 0x26c25c27017012010007804802898d3, 0x1f41dc1e81901601301100e80d0088a8d5, 0xdc0b408c0e807806803878dc, 0x1f41dc1e816811010868e1, 0xf40f80d007806805805078e2, 0x1f41d81181081000f80d80b0078058030b925, 0x1740f00e80d807006805879c6, 0x2b41341e80e806859ea, 0x3c01c1700f005804003079f3, 0x17c16c1040600480306a02, 0x26c1ec2b00b00305a0a, 0xec0840f00780480286a11, 0x2f41741680e80b00680307a12, 0x1041700f00b80980480400288a13, 0x1541441700f00b80986a16, 0x1340b41700f00480400387a20, 0x17c12c1100a00900806a21, 0x1dc1940f00c80700486a22, 0x1f01d81701181000f80d80b0078058030ba32, 0x1f41741681300f00d80b0070058030aa33, 0x25c1dc1f00f00b80700680380109a34, 0x2741f43681680685a35, 0x36c2741f40ec0b41700f00308a36, 0x2b417c16c13c1340780680388a37, 0x15c13c1480d00c80a80887a38, 0x1c1700e80d80b00580400380309a39, 0x17415c1341680f00d80b0070058030aa3a, 0x1ec1bc1b40d00880806a3b, 0x1dc1ac1e80680380106a3c, 0x2b417c17413c1340780700388a3d, 0x1740f40e80d80b0068058040038030010ba3e, 0x1dc17c1e81681380680380280109a3f]
private def patchWords1_1 : List Nat := [0x1c41bc0d00c80885a40, 0xec0840600480305a45, 0x2ec1ec16c2f02801f01c81a0160148130ba7c, 0x1f41ec1181081000f80d80b0078058030ba80, 0x16c15c1f01c81a01706a81, 0x16c0ec0dc0b4170078068058038010aa82, 0x1b41841f00780700386a84, 0xec0dc1f00f80800780700380289aaa, 0x1f41b41e80d00c8088080078068038aaab, 0x17c0ec0b41701680f00780680309aac, 0x1ac1e81b80780680380107aad, 0x19c1e81c00680400106aae, 0x1541441600e00b80986aaf, 0x16c1641700f00a00806ab0, 0x1f01e81800f00a0098080068040010aab1, 0x33417415c0ec0dc0b4168070068040038010cab2, 0x17c0dc4081700f00c80b0068040038030bab3, 0x17415c1e81d0188168068040038010aab4, 0x2e81300e80b00680306ab5, 0x2b417c1741340480400387ab6, 0x12c0f40c41201181101081000e00d8098080cabb, 0x2741f41600e00605ac8, 0x2ec2741f416c0e00606acd, 0x1340fc0b41700f05ad6, 0xe40d40f00700400286ad8, 0x2f01680f00e80700686ae3, 0xe40c40b41701000f00800780489ae4, 0x1f41ec0e00d80b05aeb, 0xcc0b409c0e80680406aec, 0x1fc1dc1ac1901201101007af4, 0x2741f42d80d80585af5, 0x16c15c13c0d00c80a80887afb, 0x16c1041700700480286afd, 0xc40640f80f00e80780700680509afe, 0xf40ec1701681300700680308aff, 0x2741f412c1e81301100e80d0068050ab02, 0x1f41b41681501085b04, 0x2741f41580d80585b06, 0x2ec2741f416c0d80586b09, 0xb41701000f00c00700400288b0c, 0x2741f40ec0dc1681580680588b0f, 0x2dc15c2f01680e80a8070068048028ab17, 0x24c1cc3101100105b19, 0x1f41ac1940f80d80780587b1a, 0xf41f01701480c80700480280109b1b, 0x1dc1e81681381280680380288b1c, 0x2742343683500680506b1d, 0x1dc1941f00700480286b1e, 0x17415c0ec0b402c01c1e81681300f00d8078068038030fb1f, 0xb408c0f00780700386b20, 0x1740ec0dc1f01681300b0078068058038030010db21, 0x3740f41901100105b22, 0x2ec16c1d80d80585b23, 0x2741f43581580585b24, 0x16c14c1443583500e00b8098058050ab25, 0xec0dc1f01e8168158070068058038010bb26, 0x1f41943583500580506b27, 0x1f41d41900e00b00906b28, 0x17c15412c0e00b80906b29, 0x1dc1cc1900e80b80906b2a, 0x26c1ec1580d80585b2b, 0x16c14c1580d80980806b2c, 0x15c0f40dc0c401c1681100f80e8078068bb2d, 0xf80f00480400385b2e, 0xcc1901681481100d8098080068048010bb2f, 0x1341700f00980805b30, 0x1b41f01501081000f00b8078070038ab31, 0x1441581000d80d00980807b32, 0x15c03c01c0580400306b33, 0x1f41b40e80d00900880680108b34, 0x1bc1b41800d00880806b35, 0x1f41b41e80980880800780680509b36, 0x15c12c1100b80a00906b37, 0x1dc1ac0b80a00905b38, 0xf80e80680500400386b39, 0x1b41e81681501380680500388b3a, 0x35c0ec0dc0ac1681280680288b3b, 0x17c11c1100b00a00906b3c, 0xfc0dc0941f01a81980f07b3d, 0x1740ec0dc1f01681581181000b00780700680580380300110b3e, 0xdc1f01b81a81980f00987b3f, 0x15c0ec0dc1f01e81b8190168110108070040cb40, 0x1dc1940700480285b41, 0x17c16c1441581300d80d0098080048030028cb42, 0xf40cc0941901100780480280109b43, 0x26c1ec2d80d80585b45, 0xdc0940f00700480286b46, 0x1ec1841f01b00f00c80a0060058030ab47, 0x1781680e80780685b48, 0x3c01c00c3b49, 0x2f80f80d80c80b80780580480389b4a, 0x6402c0480400305b4b, 0x1ec1b41f00f00980806b4d, 0x3340fc0ec0b40680500400388b4e, 0xdc0bc0b00480300286b4f, 0x26c1ec16c1581300580480308b50, 0x22c01c2680f80e80d00900780689b52, 0x27c23422c2680e80900887b53, 0x1b40741f00f00980800787b55]
private def patchWords1 : List Nat := patchWords1_0 ++ patchWords1_1
private def patch1 : Patch := patchWords1.map (unpackEntry 12 12)
private def chunkGoal1 : Prop :=
  ∀ (v : Nat → Bool), tree1.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch1, CheckpointKernel.validCl v e.2

private def chunkCheck1 (trace : List Nat) : Bool :=
  checkChunk 12 4095 72 768 tree1
    (CheckpointKernel.BitStream.mk 0 0 trace) patch1

theorem chunkSound1 {trace} (h : chunkCheck1 trace = true) : chunkGoal1 :=
  fun _ => checkChunk_all h

private def tree2 : Clauses := applyPatch tree1 patch1
private def patchWords2_0 : List Nat := [0x1c00c058300b, 0xec05c01c1300f0070050038030020a019, 0xfc1701281201180f0098070020902c, 0x1c00c098058406c, 0x13410c2074, 0xb409c0e80780680506075, 0xfc1b01301281181080f0098070068038030020d111, 0xf409c04403401c1981301200e8078070038c1ce, 0xf80f00d8078070058050040038927f, 0x17c1240ec1700f00d8098048040038a29f, 0x1b40b40e807807006805003883a0, 0x1dc1e80f00c80a8088068038010946b, 0x17c1340ec0b4098078070038847d, 0x16c0ec05805004803803002084a2, 0xf00e80d807006805864aa, 0x2ec16c0b40f00c809808007004894af, 0xec05401c00c13054be, 0x17c0ec0b401c00c1301200f0098040a52a, 0x29c17c16c11c078068050040038952b, 0x19c17c11c1b01300780500480209578, 0x9c0f00e8070068058048038020957e, 0x17c0ec0b401c00c1701301200f0098a589, 0x1b40dc03401c1300e8078070058040038b595, 0x16c0b41700f00c804865a1, 0x1b40b4098088080078070068050038a5e4, 0xec0a41601581180986600, 0x1ec1b40ec0b40985613, 0x17c398198098078070068058050040038010c615, 0x2ec18c17c17416c1243983881b01180a0070048038020f639, 0x334378338078070068038763c, 0x4040f40ec0d8466b, 0x17415c1240fc0541301280b0068040030010c691, 0x17c16c11c3981b0130120098078068050048020d697, 0x1340ec0cc1700f056ca, 0x1341201000700500200007704, 0x3b403401c00c0040980880808708, 0x2b417c13401c0e8078070068050040038b709, 0x1681401280f80e8078068050038970c, 0x3401c1e81b01301201180b00a0098078040c70f, 0x19c1e81b0130120110078068050040a710, 0xfc0a43983880e00980807769, 0x3340fc0b43480500486772, 0xfc3b01b0130078070068058050048038b782, 0xec0b4170168078068030778e, 0x1b417c17415c1e8168118078070068050038020d793, 0x17c1340f009808808067b1, 0x1b01301281200b00a80a0078060058a7ba, 0x1ec1b40d809808808007807004897c9, 0x1b40f403401c1300e80d80b0098078070058040038e82e, 0x3b403401c00c0041181081008858, 0x17c17416c0ec0541581301281180d80b0098048030e85f, 0x1b41181081000780700680500389860, 0x1040f40dc0bc1301281080e80b00a8a863, 0x1ec17416c0f41f01300e80d80b00a0090068058050e87e, 0x19c1941e8078068050688f, 0xdc0ac0e80680380106896, 0x1ec1b40fc0b40f058a0, 0xec09c3981981180f0078070068050040038010d8ac, 0x4040f440838b5, 0xfc0a412811810809868b7, 0x13411c0e807806858bb, 0x1dc1940ec1981800f009807004898c3, 0xec0dc04802048c4, 0xfc0b411810810058cf, 0xc40f80e807806805003878db, 0x31c0fc09c01c0e8078070068058050040b8dd, 0x14c11c11006804001068de, 0x1ec1740f409c1f01300e80d80b00a009007806805805004108e3, 0x1b418c07807003858ee, 0x4041701680e80700686903, 0x19c0ec09c1b0190070050048020990a, 0x1ec1f80f80d80c80780580488913, 0x16c0b40e80580500480380300209925, 0x17c11c0b00a0090592c, 0xfc0ec398198118078068050040038a93f, 0x1641701581000700580500400009942, 0x19c1e81b00c80b00a0078068040010a943, 0x1f41ec1601581305948, 0x35c1ec1cc1ac17c0dc2301981801681581301180e80b00a806804803939a4, 0x36c25c1dc0ec22012002079bb, 0xfc01c3981981180e8078070068058050040c9c6, 0x39c0ec0c40a406402401c1a0120078068040c9ee, 0x17c11c09c1300e8078068050048038020ba20, 0xdc0f80f00e80480386a32, 0x19c1e81b00b00a0090078068050040aa33, 0x16c0f00e80b00700680307a3a, 0x17c1701180f00a80980807a3f, 0x17c0ec09c03401c1b01981300f00b0078070040038010fa5b, 0x2b417c16c1340780680500388a63, 0x16c1301200e00d80c00b0070048038020ba80, 0xfc0ec0b4130070068050040038030aab4, 0x3b43983883801e81901880f00d8098080babb, 0x41416c0ec0e41700f06acf, 0xf403401c1784af3, 0x3783400780700680580407b02, 0x1b41e81981181081000780680389b1e, 0x1701680f00e80700686b1f, 0x17c0ec0b401c00c1301200f0098010ab2f, 0xb41701680e80780700680508b44, 0xdc0f00a00700480380207b4a, 0x17409c3981301201180e80a0090078068050048020eb4c, 0xe40f00d80800700580500400009b4f, 0x1ec1b417c11c0f40d41981881300b00980700500480380210b50, 0x1b41740ec0a41e81681300f00d80980780700680500480390b51, 0x1dc11c0fc1b01301280b00a08b53, 0x1b417c1740fc03401c00c0041e81681300f00d80b00a00980811b54, 0x1b419c1e80780680506b56, 0x38417c16c1243983881607b57, 0x1b41841e80780680386b58, 0x1d416403401c1e81b01681301180b00a0098078040eb59, 0x17c16c11c1300c80b00a07b5a, 0x3ac1ac3a03981b01601301180e00b0098bb5b, 0x31c0fc0ec09c0780680500400389b5c, 0x1ec1dc1f00700480206b5d, 0x25c1dc1200a00205b5e, 0x1b40ec0b40f80f00d00c8098088070068038cb5f, 0x1a419c1e80780680406b60, 0x29c2f82e80780680500407b61, 0x2f41741d80d80585b62, 0x15c1701200700480380207b63]
private def patchWords2_1 : List Nat := [0x1b40fc0ec0a43c83b01e80f0098078070068050038eb64, 0x1ec19c1b00c80b00a06b65, 0x1ec19c16c0fc0ec3983881b01301180f00d80b0098070fb66, 0x1701300f00b00700306b67, 0x39c3b03a00c80b00a00907b68, 0x36c3703200700480200007b69, 0x1ec0fc0ec0a43983881c81b01a00f00d80b0098db6a, 0x1ec17c16c0ec09c04c03401c1f01981801300f00c80b00a00780700400394b6b, 0xfc0ec0843c83b00b00a07b6c, 0x31c0d409c1501200780680500209b6d, 0x17416c14c0d80980806b6e, 0x1540f40ec0d40b80980700400289b6f, 0x1441701200700480380207b70, 0x1b40fc0b40780700680500388b71, 0x19c17c11c1e81b0130078068050040ab72, 0x17c16c398198098078068050040038ab73, 0x3681701680f00700686b74, 0x17416c1300e00d80b06b75, 0x17c16c11c1c81b01a01307b76, 0x2ec2cc1ec19c16c2f01f01601309b77, 0x2ec2cc1ec16c2f01f01c81a0160130ab78, 0x1b417415c0ec0dc1e8168070068050040038010db79, 0x17c16c0ec0dc09c04c03401c1e81981801300b00780700400391b7a, 0x1b417c0ec0dc09c1e8198170168078070068040038010fb7b, 0x17c11c0ec09c1300b00680400109b7c, 0x1ec17c0ec0dc09c04c03401c1f01981801300b00780700400391b7d, 0x1bc1ac18c1581500580507b7e, 0x29c2f82d80780580500407b7f, 0x17c398198098078070068058050048040bb80, 0x16c1041e01c81b01306b81, 0x38417c16c0dc3b83983881c81b01a01300980880580500400011b82, 0x19c1940780500485b83, 0x1ec19c0dc01c1b00e80b00a0078068050038cb84, 0x39c0dc0cc01c3b01301100e80b0068038bb85, 0x17c11c1b01a01901306b86, 0xdc0ac1b01a01900b06b87, 0x1ec19c0dc1b01900b00a07b88, 0x39c17c16c11c0dc03401c1300e80b0038bb89, 0x1b417c1e81801701180f00e80a8098088078070068050fb8a, 0x39c1b417c0fc0dc01c3b01e81981301180f00e80980780700680500480394b8b, 0x29c2f82d00780680500487b8c, 0x39c01c1a01200a05b8d, 0x39c14c11c01c3b0130120110068040ab8e, 0x1b418c1e80780680386b8f, 0x39c1ec1b417c11c0dc03401c1300e80b0040038db90, 0x39c1ec1b416c0fc0dc01c3b01981301180f00e80b00980780700680480394b91, 0x13c1601180e00d80980887b92, 0x1b419c0780680505b93, 0x1b41f01980f00980800700388b94, 0x39c16c15c01c3b01300b00a00489b95, 0x1b41281181080f80f0098070068040038bb96, 0x1a419c1b0130120110078068050040ab97, 0x39c01c3b00e80c00b00a0090068040ab98, 0x14411c1200500480206b99, 0x1ec1b41881281181080f80f00a0070020bb9a, 0x16c1241180e00d80986b9b, 0x1ec3681680f00d80700680588b9c, 0x19c17c11c1b01901401307b9d, 0x39c15c15404403401c168160140130120110068038eb9e, 0x1b41741241e81881281181080e00d80980780680400380110b9f, 0x16c1241300e00d80b06ba0, 0xcc0f80f00700400386ba1, 0xfc0ec0b401c00c1300f00980409ba2, 0x39c04403401c1581401301281109ba3, 0x17c16c11c04403401c0141b01301201100980780680500210ba4, 0x29c17c15411c0780680500488ba5, 0xec0b403401c1b0198168158130118098070068048020fba7, 0x3340ec0b41681501380680500389ba8]
private def patchWords2 : List Nat := patchWords2_0 ++ patchWords2_1
private def patch2 : Patch := patchWords2.map (unpackEntry 12 12)
private def chunkGoal2 : Prop :=
  ∀ (v : Nat → Bool), tree2.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch2, CheckpointKernel.validCl v e.2

private def chunkCheck2 (trace : List Nat) : Bool :=
  checkChunk 12 4095 72 768 tree2
    (CheckpointKernel.BitStream.mk 0 0 trace) patch2

theorem chunkSound2 {trace} (h : chunkCheck2 trace = true) : chunkGoal2 :=
  fun _ => checkChunk_all h

private def tree3 : Clauses := applyPatch tree2 patch2
private def patchWords3_0 : List Nat := [0x6c1980f00980580186002, 0x7401c200e, 0x1781015, 0x540441601381180606017, 0xec01c00c3019, 0x17c01c00c1981301200980488020, 0x1e41b40f41601581300f80e8060030028b068, 0xf40d41601300600306069, 0x541f01980f0098058606c, 0x1e41d40700400285071, 0x1e41b41681601300e80680600309072, 0x1b41840f80e80780686079, 0x1e41d40541980700286080, 0x16c11c05c1601300600307081, 0x17c11c1300300200106083, 0x1e41b40841601581300e80600309088, 0x2341b41180980185089, 0x17c05401c00c4105, 0xfc05c0141300e80b0060030810d, 0x840741980f0098060058018810f, 0x17c0b409c05401c0e8070068038020a111, 0x60c6100e03118, 0x17c01c00c1300f851a5, 0x1681300e80b006803061d7, 0x29c17c14411c0f80c007804081ee, 0xec0cc158118100080621b, 0x2341d41b41740f00d00700508226, 0x2f01300f00b0070030622d, 0xec0e40d41300b00700480300289234, 0x17c0b401c00c428e, 0x2341b41742d00f00d00700508292, 0x36c0ec0e409c160118060018829e, 0x1e41a01800f00d00a0080729f, 0x2641e41500d005052a0, 0x3d40543281a812852a1, 0x6c0540f00a008052a3, 0x17c0ec09c03401c1b01300f0070068040038010d2a5, 0x19c17c11c1b0148130078068050040a2ab, 0x1f01981881181080f006805000892b1, 0xb40f80e807806805003872b8, 0x1ec19c0c80b00a007806805082bc, 0x1fc1ac1140ec0ac0f00a0080078070058040038028018f2c1, 0x1f41981800d80980880800180089330, 0x11c1b01a01904331, 0x6c04c1d81981800786333, 0x31c09c04c01c3680f80f00780689334, 0x31c09c01c3680f80f00780680509335, 0x4041701280a80700286336, 0x5c00c1f01b81a00706337, 0xf40b401c0e80a80680287338, 0x39c01c1b01300b0533b, 0x2f417410c05c00c3b01881300d80b0088b33c, 0xd405c00c0f80c80500487350, 0x22c1ac1500d005053a1, 0x17416c0e00d80b053aa, 0x17c01c1b01981300b0098070068060050048020d3ad, 0x1f41740b408c01c1e81601401300e8050b3b7, 0x1a419c07806804053b9, 0x1e01d80e00d80b009807806805093c8, 0x19c17c11c01c1b0130078068050020010b3d0, 0x27c41dc1ac01c1e0038010742d, 0x5c04401c014078050008742e, 0x164154070040028542f, 0x2541d41400c00405430, 0x1fd406401c0504431, 0x2401c00c3432, 0x1c41bc0500480085433, 0x2c41441d00d00505434, 0x2b417c1340f00c00a0098080078068038b462, 0x2e42d42c0070040028646a, 0x2d42b42f8070038547f, 0x2f41b401c1d01880d00780508494, 0x1f411c0fc0cc2e81e81981280d80b00a0098068058018f49a, 0x39c01c2b01b00b0549b, 0xfc09c0b003002001064a4, 0x16c1f01981180f009805874a8, 0x1f01980f00b009805803001884ad, 0xb40840e807806803864b6, 0xec0dc04401c0f054b9, 0x1dc1ac03802001054bb, 0x1f41e418806805000864bd, 0x2b417c16c13412007006803802094be, 0x2f40ec0d43702881d01880f00b0070068050040008e4c8, 0xbc05c04c3581d81581281080f00c80a80a0088020010f4cd, 0x11c0fc0ac0b044ce, 0x1f41ec2e02d82b054d0, 0x29c11c1e80e806854e1, 0x36c0ec1a012002054e7, 0x2f41b401c1d01880f00e80b0068050040008c4e8, 0x17416410806805000864ea, 0x8c0f80e807806804003874f3, 0x4401c1701481200706506, 0x1ec1b417c0ec0dc09c04c03401c198130070038d52a, 0x17c16c11c1300480300207536, 0xcc09c1e81c0190556a, 0x1f41ec0f40ec4574, 0x3dc05c04c02c388148128108857b, 0x3340ec0bc0b4128118108070068038010b589, 0x34431c3301c81b01a06597, 0x31c3303201c81b01a01907598, 0x2d41541a80a8028559a, 0x3ac02c3201a0120559b, 0x3240a41a81981281180a801885a3, 0x17c01c1981300f80e80d80b009808007006806005003802105a5, 0x27b407405c35c5, 0x3fc3b419818818055fa, 0x31c3683400780680400107606, 0x3f43b41e81d01885608, 0x17c1241180a8098088660b, 0x1b4198098088080070068038860c, 0xf40d40e80680400380107612, 0x19c1b00c80b00a0078068040010964e, 0x3ac02c1a01200a05655, 0x1241a81981881285656, 0xb40a00800700500200007657, 0x1b41340700680500386659, 0x1a419c0e80a8078068050038028965a, 0x4040f40ec366b, 0xec0a4128118108078060058867f, 0xfc0a4128118108568a]
private def patchWords3_1 : List Nat := [0x44024198188118108668d, 0x243a01a01281080f80e80e00a0068008b68f, 0x4c01f3aa7c00780680087690, 0xf00e80b00700680306691, 0x1ec1840600480305692, 0x3b439c3c00f80e80c06697, 0x39c04401c0f80e80d80c00b00a8090a6b2, 0x37435c30806801000866cf, 0x17c0cc01c1981300f80e80b0070068060050038020e708, 0xd40c40b41f01b8198670d, 0xf41681501101080e8088770f, 0x16c11c03c1601581400f80e80d0068a754, 0x36c0f40ec0cc128118108070048020a784, 0x1ec19c16c11c478f, 0x11c0f40ec09c05c01c130078068050a793, 0x15c14c1680680380106799, 0x3c0f80e80d00c0068679a, 0x1b41e80e80d00b806805003887cf, 0x1dc1a41980a809808867d2, 0x4403c0e80d00880686805, 0x1b41840780680385839, 0x4041f0198170118098683a, 0x6c03c0783842, 0x17c1181080a8098088080784b, 0x1a419c0f80e80780686850, 0x7c1855, 0x19c11c1a00680500486874, 0x1b41f01d81980980800700680389877, 0x1f41f80f80e00680600507891, 0x14413c1200500480206892, 0x17416c0cc0b403c1300e0098070060050040030d89b, 0xec0cc1700f00b0070030789d, 0x174134168068050008689e, 0x1741680f00e80e007006806088bb, 0x1ac10c198180120118110100038020010b8c3, 0x12c0a009008048c5, 0x1ac17c16c1981801581381301201180c80b00a803802001108ca, 0xb41601581381181000e80e0068060048040008d8cb, 0x2ec16c2700f007058cd, 0x1740dc05403c01c1580e805888d6, 0x2f42b42e806805000868e0, 0xb403c1401300f80f00e80e0070040030b8e7, 0x3340d40b408c01c05000078f4, 0x1ec19c0e00d80b00700480208907, 0x2dc28c070038020590a, 0x3342741f40b4150050693b, 0x334368350068050008693c, 0x3dc3a405c00c3e81681281088943, 0x1f41b41e80680500086946, 0xb401c0e80d0050595b, 0x1f41d41bc1b0160140130796b, 0x2741f41b01601581300e8088068008a97c, 0x3340b43d01d015059a4, 0x1140d40b40941700f069d6, 0x5404c01c1e819006803879e9, 0x1e81900f80e80d00c8068040038010a9f6, 0x2ec16c3c81c80c859ff, 0x16c1b00f80e80b00680307a05, 0x5404c03c0684a08, 0x740540680584a0f, 0x5fc0f00e80d80680586a10, 0x1341981881804a14, 0x3cc04c1981180985a15, 0x35c0dc1f01700705a21, 0xc40bc1e81d01880e86a28, 0x2ec16c3d81d80d85a2e, 0x36c34c3581581181006a2f, 0x6402c0103a3a, 0x1ac1a41d80f80e00d86a41, 0xfc0dc08c0b80700380207a49, 0x15c13c0c80a80885a51, 0x35c3383200700380200107a5b, 0x2fc2280a80284a5f, 0x4c02c3581d81580f00c80a80889a8a, 0xf40f80b80680600386a9e, 0x2241a41680e80685aa3, 0x2241a41180980185ab7, 0x27c405c05401c0605ab9, 0x1bc18c1b00d80c00b06abb, 0x19c1b0190130120110078068050040aac7, 0x2241a41981581301180d80b0098068050bacb, 0x1f41b40e80d00680506acc, 0x1ec1a41981601581186ace, 0xec1580d80b00980600580308adf, 0x1b41ac09c1e80a0078068050038020010bb50, 0x2b41341f00f00705b58, 0x1ec1dc0700480205b5d, 0x29c17c11c120070068060050048020ab64, 0x1ec1a41980e00d80986b69, 0x1ec1b411c1301201100e00d80b00980700680500400380200111b6a, 0x17c1340bc1281180f00980888b6f, 0x27c1fc3201200205b72, 0x1b41981181081000700680388b79, 0x36c33c3341181081006b7a, 0x1fc1a41981281181086b7b, 0x17c16c11c3981b0130120098078068050040038dba2, 0xa408c0f00700405ba4, 0x2241a43281280285ba6, 0x39c04403401c0141401301108ba9]
private def patchWords3 : List Nat := patchWords3_0 ++ patchWords3_1
private def patch3 : Patch := patchWords3.map (unpackEntry 12 12)
private def chunkGoal3 : Prop :=
  ∀ (v : Nat → Bool), tree3.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch3, CheckpointKernel.validCl v e.2

private def chunkCheck3 (trace : List Nat) : Bool :=
  checkChunk 12 4095 72 768 tree3
    (CheckpointKernel.BitStream.mk 0 0 trace) patch3

theorem chunkSound3 {trace} (h : chunkCheck3 trace = true) : chunkGoal3 :=
  fun _ => checkChunk_all h

private def tree4 : Clauses := applyPatch tree3 patch3
private def patchWords4_0 : List Nat := [0x6c0042005, 0x6c0640543006, 0x1c00c200b, 0x540441601381185017, 0x1741340680500085019, 0x6c01c201c, 0x17413401c0504020, 0x11c2981300c80b00a00987026, 0x1c1180f80e80a8098050048802c, 0x6c05c202e, 0x12c104206a, 0x134104206d, 0x12410c2073, 0xb409c0680504075, 0x11c114207a, 0x12c114207c, 0x12411c2082, 0x11c1300300200105083, 0x13411c2084, 0x12c124208a, 0x19c01c0f80e80b00900500480389105, 0x2b42842f80680385110, 0xb409c05401c0e80700680380209111, 0x1c419c1a00500480206131, 0xdc01c0f0028417a, 0x1681200e80a00680206190, 0x8c02c01c0141180f00c80b80a0090050048c1a5, 0x6c04821ab, 0x31c0dc0cc09c01c0f00a0058050048a1af, 0x11c09c1300c80b00a004871ca, 0xf409c04403401c1981301200e8070038b1ce, 0x2b416c1340f80e806861db, 0x2fc284104321f, 0x2fc28c10c3225, 0x2fc294114322c, 0x2fc29c11c3233, 0x2fc2a41243239, 0x2fc2ac12c323e, 0x2fc2b41343243, 0xf80f00d8070058050040038827f, 0xb401c1700f80f00e80d8090048010a28e, 0x3ac03c02c0141b81900b8090829c, 0xec09c03401c1b01300f0070068040038010c2a5, 0xb401c1580f80f00e80d804882aa, 0x19c11c1b014813006805004082ab, 0xb40f80e806805003862b8, 0x12c1a019018012052ec, 0xf80e00b806003852f8, 0xf80e80b806803852f9, 0xf80f00b807003852fa, 0xf80d80c005804052fb, 0xf80e80c006804052fc, 0xf80f00c007004052fd, 0xf80d00c805004852fe, 0xf80e00c806004852ff, 0xf80f00c80700485300, 0xf80d80d00580505301, 0xf80e80d00680505302, 0xf80e00d80600585303, 0xec04c01c3981981180f80f08334, 0x31c09c01c3480f80f00e8050048020a335, 0x39c01c1b00f80e80b0088733c, 0x1cc19c1b0040030010634f, 0x13401c1180f00b80980500008350, 0x39c1340f401c1981180f80e80509358, 0x1b01a01901701301180f00a8098935a, 0x1f81e01b80600385364, 0x1f81e81b80680385365, 0x1f81f01b80700385366, 0x1f81d81c00580405367, 0x1f81e81c00680405368, 0x1f81f01c00700405369, 0x1f81d01c8050048536a, 0x1f81e01c8060048536b, 0x1f81f01c8070048536c, 0x1f81d81d0058050536d, 0x1f81e81d0068050536e, 0x1f81e01d8060058536f, 0xdc0bc0640880480086371, 0x19c0c00b00a00900680500488380, 0x2702280f00b8098070048040028938b, 0xdc0cc09c01c0141180f00a0090050048b38e, 0x2782602380600385390, 0x2782682380680385391, 0x2782702380700385392, 0x2782582400580405393, 0x2782682400680405394, 0x2782702400700405395, 0x2782502480500485396, 0x2782602480600485397, 0x2782702480700485398, 0x2782582500580505399, 0x278268250068050539a, 0x278260258060058539b, 0x1b40b40e807006805003873a0, 0x1fcc06405c04407006805073a8, 0x1c1b01981300b0098070068060050048020c3ad, 0x1c0140f80f00e80d863b7, 0x1a419c06804043b9, 0x2f82e02b806003853c2, 0x2f82e82b806803853c3, 0x2f82f02b807003853c4, 0x2f82d82c005804053c5, 0x2f82e82c006804053c6, 0x2f82f02c007004053c7, 0x2f82e02c806004853c9, 0x2f82f02c807004853ca, 0x2f82d82d005805053cb, 0x2f82e82d006805053cc, 0x2f82e02d806005853cd, 0x3340cc0c401c35005004804000093cf, 0x19c11c01c1b013006805002001093d0, 0x37836033806003853f5, 0x37836833806803853f6, 0x37837033807003853f7, 0x37835834005804053f8, 0x37836834006804053f9, 0x37837034007004053fa, 0x37835034805004853fb, 0x37836034806004853fc]
private def patchWords4_1 : List Nat := [0x37837034807004853fd, 0x37835835005805053fe, 0x37836835006805053ff, 0x3783603580600585400, 0x12c1b01a01901305432, 0x2b41340f00c00a00980800680389462, 0x4081700f00480400386472, 0x1340ec0b4098070038647d, 0x3340ec0d40b401c050647e, 0x640540480184482, 0x1240a809808844a4, 0x2fa406402c07006803064ab, 0x39c01c3900f00e80c00b00a009094af, 0xb40840e806803854b6, 0x1e01c01b01a01901301100c009094be, 0x39c0dc08c01c0141180f00b80a0090050048c4c1, 0xdc01c0f003802854c8, 0x3241ec1a40a43781980e009808894cc, 0x4403c01c1f01a018005004884d7, 0x4c03c01c02801054dc, 0x8c0f80e806804003864f3, 0x1b41d80f80d80980800587523, 0x4403401c0141401301100f80e8098a526, 0x1ec1b40ec0dc09c04c03401c198130070038c52a, 0x16c11c1300480300206536, 0x1b401c1980f80e80e00b8098060050048040000d56b, 0x19c11c1b01300500480207578, 0x40416c3603583301300c80a0070020a57a, 0x39c0dc0c40b408c01c1981180f00e80b8098058050e58c, 0x1b40dc03401c1300e8070058040038a595, 0x1f417416c01c2701300f00e885a5, 0x1c1300f00b009003001075a7, 0x1dc1bc12419845ab, 0x3c01c04002802055b8, 0xfc0a401c0e802855c7, 0x1b40b409808808007006805003895e4, 0x31c3683400680400106606, 0x1241180a8098088560b, 0x29c16c11c0f80e8068660f, 0x2f82e82782680685615, 0x3783682782680685639, 0x334378338070068038663c, 0x3dc05c03c0240140b80a0090863f, 0x31c0fc0ec0c409c0680407640, 0x19c1b00c80b00a0068040010864e, 0x1a419c0e80a8068050038028865a, 0x39c11c01c1300c80b00a0048867b, 0x1141700f00a80985686, 0x1fc1981880a80980880807694, 0x1240a8088028008569f, 0x1b41980f00d8098080070068050038008b6aa, 0x1f81b80f80b803856b9, 0x1f81c80f80c804856be, 0x1f81d00f80d005056c1, 0x1f81d80f80d805856c3, 0x1f81e00f80e006056c4, 0x1f81e80f80e806856c5, 0x1f81f00f80f007056c6, 0x2741f41940f8090080058050010000a6c7, 0x7403406036d4, 0x1ec11c0541d81a01981801200a0058038b6dc, 0x1741340b41680e808806803886df, 0x2782380f80b803856e4, 0x2782400f80c004056e7, 0x2782480f80c804856e9, 0x2782500f80d005056eb, 0x2782580f80d805856ed, 0x2782600f80e006056ee, 0x2782680f80e806856ef, 0x2782700f80f007056f0, 0x1f41b406805000856f6, 0x19c0c80b00a009006805004086fa, 0xcc01c1981300f80e80b0070068060050038020d708, 0x2f82e81f81e80685709, 0x2f82b80f80b8038570b, 0x1681401280f80e8068050038870c, 0x2f82c00f80c0040570e, 0x19c1e81b01301201100680500409710, 0x2f82c80f80c80485712, 0x2f82d00f80d00505715, 0x2f82d80f80d80585717, 0x2f82e00f80e00605718, 0x2f82e80f80e80685719, 0x2f82f00f80f0070571a, 0x3c03401c0400280106753, 0xdc0bc0f0070048028675d, 0x39c03402401c0140b00a00908764, 0xfc3b01b0130070068058050048038a782, 0xec0b4170168068030678e, 0x11c0f40ec09c05c01c1300680509793, 0x1740f40e41680e80680507795, 0x1340f009808808057b1, 0x2f82b81f81b803857b9, 0x1b01301281200b00a80a006005897ba, 0x2f82c01f81c004057bc, 0x2f82c81f81c804857be, 0x2f82d01f81d005057c1, 0x2f82d81f81d805857c3, 0x2f82e01f81e006057c4, 0x3783681f81e806857c5, 0x2f82f01f81f007057c6, 0x1ec1b40d809808808007004887c9, 0x3783381f81b803857e6, 0x3783481f81c804857ec, 0x3783501f81d005057ef, 0x3783581f81d805857f1, 0x3783601f81e006057f2, 0x23b807027f3, 0x3783701f81f007057f4, 0x5401c04804003802801077f5, 0x2f82b827823803857fc, 0x2f82d027825005057ff, 0x2f82d82782580585801, 0x3783582782580585802, 0x3783382782380385817, 0x378350278250050581c, 0x2fb4064281e, 0x6403c070068048018681f, 0x3783702782700705820, 0xdc0cc0680380105821]
private def patchWords4_2 : List Nat := [0x1b40dc1980f0098070068050038008a823, 0x23c1bc1500d0050582a, 0x2f82780f83833, 0x1b41840680384839, 0x2f4174188088008583a, 0x1181080a8098088080684b, 0x1a419c0f80e80685850, 0x2f81f80f83856, 0x35c3703683401f01a8198068040010a858, 0x5f80f8285d, 0x1b41181081000700680500388860, 0x13c130128048040030028786f, 0x39c01c3a00f00c80b00a0090040038028010c882, 0xde80f8288b, 0x19c1941e8068050588f, 0x19c0dc01c0e80b00a0090050040038a892, 0x2041842701f00f80f0070789a, 0xfc08401c0f0048030028789b, 0x16c1640f00a0080589e, 0xfc0b401c1b00f00d0080050040038a8a1, 0x2981b01981300b009868a4, 0xec09c3981981180f0070068050040038010c8ac, 0x1dc1ac11c1b048af, 0x17413409808808058b8, 0x16c15c0f00a008007004802888b9, 0x2fa004028bc, 0x3b43983800f009808808078bd, 0x9c0f00a807004804002878be, 0x1ac01c1e805004003801078c0, 0x5401c04803802000868c3, 0x19c0fc05c1301201100e80b0068050048038020d8ca, 0x1c05004804003002801000088cb, 0x1a41e81c006804002868ce, 0x26c25c27017012010004802888d3, 0x1ac1841e806803801068d6, 0xfc01c0f00e809003001078d9, 0x16412401c02848da, 0xc40f80e806805003868db, 0xdc0b408c0e806803868dc, 0x1fc004828dd, 0x14c11c06804001058de, 0xf40f80d006805805068e2, 0x1ec1740f409c1f01300e80d80b00a0090068058050040f8e3, 0x1b418c07003848ee, 0x1ec1f80f80d80c80580487913, 0x241e01d8198188060018791a, 0x11c0b00a0090492c, 0x70068060058050048030028020010008b93a, 0xfc0ec398198118068050040038993f, 0x840f00a00700480380207943, 0x70068060048040030028018010008000b97b, 0x16c14c1d81981801186985, 0x27b0010298b, 0x15c13c1300c80b00a869c2, 0xfc01c3981981180e8070068058050040b9c6, 0x1fc407429c7, 0x17416414c14411410c10479d8, 0x1fc5fc807039da, 0x17413401c12802859db, 0x70068060058050048028020010008000b9dc, 0x9c01c3980f00a0090080050048040028000c9dd, 0x36c31c1c81b01a059de, 0x3340dc0d40cc0b4084058050048008000b9df, 0x1b40fc0b401c1980f00e80b8098050a9e0, 0xf80c807006005004869e1, 0x16c3981980f80e809806879e2, 0x339800029e3, 0x70068060058050048038028020010008b9e4, 0x70068060050048040038030020010008b9e5, 0xf40dc0c806005004800879e6, 0x13401c0f00b809805000079e7, 0x39c03c03401c3300f80f00e80e00b8098060050048040f9e8, 0xfc40029eb, 0x39c0ec0c40a406402401c1a0120068040b9ee, 0x33435034805004800869f3, 0x2a42e82c006804002869f7, 0x16c1040600480305a02, 0x19c03c03401c3301300b80a0098090080050048040ea03, 0x1bc80602a04, 0x2fb6fb82a0b, 0xec0840f00480285a11, 0x15d81f82a18, 0x28168180103a20, 0x17d01f82a23, 0x6404403c0700685a29, 0x3343703380700380186a2b, 0x11c0e80c80b00a00680207a30, 0x2241a43581580585a31, 0x19c1e81b00b00a00900680500409a33, 0x2b416c13c1340680386a37, 0x2b417413c1340700386a3d, 0x1701180f00a80980806a3f, 0x23e404c2a42, 0x2ba80082a43, 0x33431c3380680385a44, 0x1d41ac1a00380200106a49, 0xec0b41701680f00680307a4b, 0x2b41741340480400386a52, 0x16c0ec0dc0b41700680580380109a5e, 0x16c1441581300d80d0098080048030028ba60, 0x2b416c1340680500386a63, 0xcc0bc1701201000700480380209a64, 0x15c0f40dc0c401c1681100f80e8068aa7a, 0x15412c0e00b80905a82, 0x1b41841f00700385a84, 0x1b40741f00f00980806a8b, 0x1b41f01501081000f00b80700389a99, 0x1f41b41e80980880800680508a9f, 0xdc4081700f00c80b0068040038030aaa6, 0x1f41b41e80d00c80880800680389aa7, 0xf40cc0941901100480280108aaa, 0x1ac1e81b80680380106aab, 0x1f41ac1940f80d80586aac, 0xc40640f80f00e80700680508aad, 0x11c1100b00a00905ab1, 0xe40c40b41701000f00800488ab3, 0xb408c0f00700385ab6, 0xb41701680e80700680507ab8, 0x19c1b01901301201100680500409ac7, 0x1dc1a40c80a80880680380108ad1]
private def patchWords4_3 : List Nat := [0x38416c0dc3b83983881c81b01a01300980880580500400010ad2, 0x13c3881880880700680600388ad4, 0x13c1041300c80b00a86ad9, 0x11c0ec09c1300b00680400108adb, 0x5401c0d80480200086ade, 0x2241a41280a80285ae1, 0x12c0340043a03901301207ae2, 0x1b419c0680504ae4, 0x22c1ac2f80f84ae5, 0x40c2741f41680685ae7, 0x4041701200c80a00800700688ae8, 0x17415c13c1e81a81881287aea, 0x3ac3940f80d80d05aed, 0x32c0ac1e01600605aef, 0x36432c12c3104af1, 0x1dc05401f3aa7c0310110070068028aaf3, 0x15405401c1601381100e00b80989af7, 0x1b41980f00e8098070068050038008aaf9, 0x6c0541601381185afc, 0x19c1940500484afe, 0x32c3783680680500386b00, 0x29c11c1200700680600500480209b08, 0x19c11c1b01901401306b0a, 0x1f41ec3603583301d86b0d, 0x26c1ec3181180185b10, 0x36c1f43603581d81701680e8070068ab12, 0x1b418c1e80680385b14, 0x3981980980700680580500480409b15, 0x16c3981980980680500400388b1a, 0x1b41e81981181081000680388b1e, 0x16c11c3981b0130120098068050040038bb20, 0x1a419c1e80680405b21, 0x1ec1cc3583183005b26, 0x29c15411c0680500486b29, 0x29c2f82e80680500406b2d, 0x1ec1a43603583181d86b2f, 0x39c01c2a01a00a05b3e, 0x2241a42f80f84b47, 0x29c2241a411c0e80686b48, 0x4c01c1681401105b51, 0x1c1a01981200a00980580500489b54, 0xdc0f00980700380280187b59, 0x11c0b409c1a01981801200c80a0070068038018db66, 0x1ac05c00c1f01b80700387b6a, 0x1240dc01c0a00980380200088b7d, 0xdc08c0a00700380206b7e, 0x1240dc03c01c0980880207b85, 0x4040f401c0600580500300088b8b, 0x3c01c0140040205b8e, 0x1c1680f00e80e00606b90, 0x1fdc05c03c3b91, 0x3ac1ac3983881b0190160130118110108bb94, 0x1f41dc0680100085b95, 0x1c419c0bc1b01a00c80a0068040010ab97, 0x5c01c0140f00c80a86b9f, 0x11c1a01900200105baa, 0xf40c80880600500480087bab, 0x4041701281180a80986bad]
private def patchWords4 : List Nat := patchWords4_0 ++ patchWords4_1 ++ patchWords4_2 ++ patchWords4_3
private def patch4 : Patch := patchWords4.map (unpackEntry 12 12)
private def chunkGoal4 : Prop :=
  ∀ (v : Nat → Bool), tree4.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch4, CheckpointKernel.validCl v e.2

private def chunkCheck4 (trace : List Nat) : Bool :=
  checkChunk 12 4095 72 768 tree4
    (CheckpointKernel.BitStream.mk 0 0 trace) patch4

theorem chunkSound4 {trace} (h : chunkCheck4 trace = true) : chunkGoal4 :=
  fun _ => checkChunk_all h

private def tree5 : Clauses := applyPatch tree4 patch4
private def patchWords5_0 : List Nat := [0x16c11c1c81b01a01306015, 0x3583281580580285027, 0x1b41840f80e80685079, 0x22420c05804040dd, 0x1fc1cc1b01301100c8088048030028008b119, 0xb401c0903191, 0x5c01c0f00904194, 0xdc08c01c0141180f00b80a0090050048b1a5, 0xdc08c01c3981180f00b80a0090050048b1af, 0x16c15c04802041ba, 0x4c15811806005802861e4, 0x29c14411c0f80c004061ee, 0x5c1601481281080480087220, 0x2bc2ac2d00d80d00806234, 0x32c0ac1d81580585263, 0x1fc1ac1b01301201106282, 0x3283101580600580286284, 0xec0b401c170158058038010828e, 0x10c0ec01c1700f00880800580489290, 0x5c04c01c0e80905292, 0x1ec19c0c80b00a006805072bc, 0x1fc1ac1140ec0ac0f00a0080070058040038028018e2c1, 0x34c0fc39819811806804072ce, 0x13401c0f00980800506324, 0x6c04c1d81981805333, 0x19c0b00a00900680500480408335, 0x1fc1b40b40880705337, 0x1c0e80900280105358, 0x16401c1580600580286378, 0x1c328158058028537d, 0x328158068058048028638a, 0x158118060058028538d, 0x39c09c01c4081681080f00b0050040010b38e, 0x6404401c0284397, 0x20c18c1700f007053af, 0xec0dc05c01c0f004863c0, 0x1e01d80e00d80b009806805083c8, 0x1b40fc0d403c03401c1b81800e80b8098090000d3d6, 0x3643243281e81c01a863da, 0x2741f410c0ec1700f00b80a0080058a401, 0x5c04401c014050008642e, 0x2641e4328128028546e, 0x1e41dc328130128120110060058028018b470, 0x25c1dc3683280680380287474, 0x2f420c18c1741580d80587481, 0x1a40443583201e81a8158120068058028b48c, 0x2741f42880880085491, 0x2f41b401c1d01880d00507494, 0x18c05c02401c1581201180d80a0098040b495, 0xec0dc0b401c0041b0088058050048038b497, 0x17401c168108050010649d, 0x1fcc05c04401dfd854a0, 0xb404403c01c0a008005874ac, 0x1b401c1800f00b809805000084af, 0x19c11c13006805004001074c1, 0x37404432815806805805002884d3, 0x4c03c01c02844dc, 0xec03402401c1981601481301180f80f00d00c80a0098f4df, 0xf80f00d8080070060058050040000a4e9, 0x10c2f02c80900880800700480289526, 0x29c16c11c068050040038752b, 0xdc0cc01c3501200e8058050048020000b536, 0x1ac1a41d80600585545, 0x15c1540c40bc0ac09405401c148110088028c55d, 0x2f42982800d80980880807581, 0x2f417416c10c01c0e8088758c, 0x1a43603583403301d81b07594, 0x2f82f01f01b819804804075b7, 0x35c30c3683281f81e81b8190148130128b5f3, 0x3503480500480200086602, 0x3441dc328310158128118058050040028b61d, 0x1ac12c1d81901200600587621, 0x1ac1a40600584626, 0x3741dc0dc3281a0158128068058050028b628, 0x1a43683281e81d8068058050038028a62c, 0x36c35c25c1f41dc12c3281a8118068038018c62d, 0x3741dc11c0dc3281a0158068058050028b62e, 0x3143603580600580186638, 0x20c18c1200a0020563b, 0x1a418c1581180d8098068040863d, 0xec0a4128118108060058767f, 0x4c01f3aa7c00680086690, 0xec0dc01c1681581080f0058050010a699, 0x1c1c81301100c8088048030028010a69b, 0x1bc1b418005000800066b2, 0x1fd5fd800836c7, 0x10c0fc0ec01c1180f00d80b00a0098080050040038e6c9, 0x2481301201100f80c8088048030028008b6cc, 0x19417401c3581580f009005801096d1, 0x1c1681201100e80d00c80a0088048028b6e9, 0x35437834807006004866f3, 0x1740e80e00d80d00b009006805096f4, 0x2f417416410c0e008806000886f7, 0x1f41d40e00b00905737, 0x1fc1b42f81f01701300700308751, 0x35c32c1dc0dc3201280287760, 0x1fc1b405401c1f00f80e8088070040a763, 0x11c0ec0b40a403401c148100088048040028c769, 0x1ac1941d8058050576b, 0x1fc12c11c1a01905786, 0x5404c01c0f80e00d86794, 0xec0b401c13004804003803002897b0, 0x19c1301200b00a006805004087be, 0x1dc1ac12c04c15812011006005897c8, 0x1c0f00e80d809057ca, 0x1e418436832806802867de, 0x37435433806003801067fe, 0x1ec1f01a8070048028018780e, 0x36c35c3280700480286816, 0x1b41700f00e80e0070068060881a, 0x1b40f403401c1300e80d80b0098070058040038d82e, 0x1681580e80d80680586834, 0x1ec12c11c1a0190583d, 0x6c03c2842, 0x1dc1cc0e80b80905855, 0x39c05c05403c02401c0041381201101000f80d80d00b80a1085b, 0x2f42b4068050008585f, 0x39c01c3301b01305875, 0x1b418c01c1980f00b8098050887b, 0x1dc1740f404c01c1f00e80d80d00a0090050c882]
private def patchWords5_1 : List Nat := [0x4401c0280104886, 0x1c3981981200980500480208891, 0x16c15c0c408c03c01c0e80d8048028010b8ac, 0x940e80c006804002868b9, 0x1ec1a40dc32815812805802802098d3, 0x1b41840d40c40b401c05078d8, 0xdc08c01c02848d9, 0x1b419c0f80e806858e0, 0x16c15c09408c03c01c0e80d8048028a8e7, 0xb403401c0f00d008808004804098f4, 0x25c1dc3201200205929, 0x3241dc19418411c3683283101a81a00700600580380200190931, 0x25c1dc3281280285934, 0x15c01c1481201100e80d00880289937, 0x36c12c11c3203105939, 0x16c15c09403c01c0e80d80b80a0048028b93a, 0x15c0a401c1201100e80d00880289965, 0x1fc18c1c813012011004803002899dc, 0x1741f01981881800f80e8088070040030008c9dd, 0x1601380e00b809809069df, 0x1d41bc04003002859e0, 0x1d40f80e00b8098070040030028010a9e4, 0x141a819816015812811806001899e5, 0x15c13c14804802800869e8, 0x1ec1481300d8098088080070048030a9f3, 0x6401c0140500205a03, 0xec0b41981881800886a15, 0x1dc0740641f84a1b, 0x35c11c0dc3101a01900207a2a, 0x1f41b41880e80d00886a4b, 0x35c0dc1a01200205a56, 0x35c3243281e81a81886aaa, 0x1dc1a401c0284aad, 0x1a401c1601580600580287acb, 0x34431c12c3101300680507ad2, 0x1dc19c12c0dc0641f01a81300f0068050038028018eaf2, 0x14411c1d01c81a01206af3, 0x12c11c1a01900680386af4, 0x1fc1dc1941a80700280187af7, 0x3783400700680580406b02, 0x1dc3703281a80700680280088b03, 0x2fa407400c006fb00686b08, 0x35c1dc01c1a01580580287b16, 0x1dc3383203101a00700480280089b28, 0x19c11c1e81a00680506b2a, 0x31c0fc0ec09c0680500400388b31, 0x31c0d409c1501200680500208b34, 0x29c2f82d80580500406b36, 0x29c2f82d00680500486b3c, 0x1dc1a81880680480280087b3f, 0x1dc1ac1f01201101000700388b42, 0x1b419c1e80680505b43, 0x16c11c1300c80b00a06b44, 0x1340bc1281180f00980887b49, 0x11c1b01a01901305b4c, 0x1dc1f81c00700680406b50, 0x25c23c2680680280086b52, 0x25c2682080680280100087b55, 0x1dc1ac1e81201101000680388b56, 0x25c2782680680380280087b57, 0x3683581e81b81a8158150100068038028bb5a, 0x35c32c12c0600385b5c, 0x25c22c370348320270120110100068038bb60, 0x1dc1ac3383203105b61, 0x36c35c1f01c81a05b64, 0x25c22c2681201101000680388b6b, 0x33c32c3581581501006b6c, 0x36c31c1ec1dc1b05b6d, 0x1dc3683281e8120110100068038028ab6f, 0x1ec1dc3703483205b71, 0x1c41b41a0150120100068060038018ab73, 0x35c3143280700480286b76, 0x36c31c0ec158118070058038028018ab7c, 0x25c1dc3681680685b7d, 0x36c31c1dc1f01a00700380200009b80, 0x1ec1a41581180580186b82, 0x25c1dc1a41e81881681280280209b83, 0x1dc1a41281180680400280188b84, 0x32c3240600584b85, 0x1dc1bc1e81681281086b86, 0x12c3203101a01905b89, 0x33431c3680680505b8a, 0x31c3143680680505b8c, 0x1643683281281180700680280189b8f, 0x25c22c3383203105b93, 0x1fc19c12c1b01305b96, 0x12c3203103004b98, 0x1fc19c12c1300680506b9d, 0xfc0dc0940f00700280187b9e, 0x12c11c0fc0dc0f00a00700280189ba2, 0x37419412c04c3683281d81580a0070060058028dba3, 0x25c22c3203101201106ba5, 0x26c25c0f00c80a05ba7, 0x1943282581d8130128120110060058028018cba8, 0x36c35c12c11c3105ba9, 0x36c35c11c3283100700280188bac, 0x2602581301201100600580188bae, 0x1fc1dc1ac1201101006baf, 0x1ec1dc3703483281a86bb1, 0x31c3143580580505bb2, 0x33431c0680504bb3, 0x1dc1a41a80680400280180088bb4, 0x6c0240580284bb5, 0x3743343280680280086bb7]
private def patchWords5 : List Nat := patchWords5_0 ++ patchWords5_1
private def patch5 : Patch := patchWords5.map (unpackEntry 12 12)
private def chunkGoal5 : Prop :=
  ∀ (v : Nat → Bool), tree5.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch5, CheckpointKernel.validCl v e.2

private def chunkCheck5 (trace : List Nat) : Bool :=
  checkChunk 12 4095 72 768 tree5
    (CheckpointKernel.BitStream.mk 0 0 trace) patch5

theorem chunkSound5 {trace} (h : chunkCheck5 trace = true) : chunkGoal5 :=
  fun _ => checkChunk_all h

private def tree6 : Clauses := applyPatch tree5 patch5
private def patchWords6_0 : List Nat := [0x25c1dc1a412c1a80580287006, 0x3280580283014, 0x32c12c3201380380200007027, 0x7406c058302d, 0x1f41dc168110108502f, 0x12413811006806003801070d6, 0x27b405c05401c06003860d7, 0x1a419c00c1e81b806860da, 0xec0dc17014812050df, 0xdc01c0a806802850f9, 0x6c32805802840fb, 0x19c06c1f01e8188168110108070918c, 0x12c0dc0ac0e8090068038718e, 0x32c05c02c3201285196, 0x1e41a41e80680400286197, 0x541f81f01c81b807006871c0, 0x32c1a405c02c128520a, 0x1f41dc15c12c1a01681207255, 0x170148128048028526f, 0x19c1f01b80700380206284, 0x33c30c13c10c3585285, 0x15c1140700280185296, 0x1ec1dc1701481205298, 0x32c33832007006806003802001092ae, 0x1f41dc17413411052b2, 0x36c0fc0ec09c3281280b002801892c4, 0x2bdc07404403403852ec, 0x12c2202101300680386336, 0x4c03c158100058018635c, 0x1e41ac12c0ac1d81a00800600589375, 0x2ec2dc2a8070048028637d, 0x2342042380680385389, 0x1dc1ac12c06c158058638a, 0x15412c1e01b8190538c, 0xec0dc0541f81d01c81301201100f80f0070068028018f39e, 0x3ac3d83d037835835030073ae, 0x1fc1ac12c33bf, 0x36c3781f81f01d807005873d9, 0x1a419c1941d805805063da, 0x1ac1e81b81a01381201100680389400, 0x36c31c19c1680f80e80687401, 0x17416c0f40ec4466, 0x1a418c158140130070038020846c, 0x1dc3b83a03901b81a0070038020946f, 0x17415c06c1d81980980587470, 0x1dc1f01a01701481381207473, 0xdc0ac1381201105474, 0x20c18c3201200205485, 0x21c19c1680e80685487, 0x4c03c158100068058018748b, 0xec09c230220130120648c, 0x17413403c0340685492, 0x12c06c170058028549a, 0x14c13c35834030054cd, 0x1cc19c1a806804002864d3, 0x2ec29c0c80b00a054f0, 0x1dc1ac0dc0ac44f5, 0xbc0ac058050000551f, 0x2741f43081080085521, 0x1dc1701080700680380200100089524, 0xac0a41f81d80585527, 0x1ac12c1a01901385528, 0x1381100680600380200107533, 0x1ec1a41d80600580186534, 0x1dc18c0700380205535, 0x1dc1e81681381281080680388538, 0x37c12c320310130553c, 0x21c19c2f80f8453f, 0x22c06c2700580205547, 0x12c0fc09c130090554b, 0x33c30c3581581401306561, 0x13c1343503083001086579, 0x1bc1ac3583503001d8657b, 0x1281181080f00b8070038020858f, 0xf00b80700380200186594, 0x11c0fc0ec1480b007002801885a2, 0x11c0fc1681281101080e806802895a6, 0x19c11c1900f80e806865a8, 0xf41481301281080c80a875b4, 0x1b435030830007006803801885ba, 0x1d41b407003801855c1, 0x17415c1240bc3d81d81280a0070068060038020010e5cd, 0x1d41bc1a814013012865cf, 0x12c1a019018045d3, 0x1cc19c12c1d81a006805804002895d6, 0x1741541e01b019011065d7, 0x15c14c06803801055e6, 0x33c3043281c81b01a865ec, 0x1bc1841a814813012806803885f2, 0x27425c16811010855f3, 0x15c14c06803801055f9, 0xdc04c01c0e80680286615, 0x11c09c07404400c130128068050028a617, 0xdc0a409c0e8068040028761d, 0x14c11c1c01b01a81286621, 0x35c0dc2201200205622, 0x27c22c12c3623, 0x1bc1842201381201000380200009624, 0x32c3240ac0700680600380200109625, 0x1dc1ac12c1384627, 0x3343503081d01981881180680509628, 0xdc1681381101080e8090762d, 0x34431c3101b01a0190068050862e, 0x29c11c0ac2780b05630, 0x1e01b01901881601106633, 0x31c12c3683383201300680388634, 0x541e01d81b01980600587635, 0x23c00400003637, 0x2dc17415c124070068060038020010a642, 0x12c0fc0ac3647, 0x19c12c1d81a01300680580508648, 0x1c419c1501200d00a0068040864c, 0x29c16c11c0680500406653, 0x4400c170138120070665a, 0x37c31c12c32013056ae, 0xfc09c1b01a01900a0068050881c, 0xc409c1481301200a0068050888a, 0x19c12c1d81b01a01300580508b6f, 0x35c0dc1b81380385b7c, 0x19c1f81d80580500406b7f]
private def patchWords6_1 : List Nat := [0x17416c2602582301586b8a, 0x2581d81581180580500400188bb0, 0x11c0fc0dc09c0f00700280188bb6]
private def patchWords6 : List Nat := patchWords6_0 ++ patchWords6_1
private def patch6 : Patch := patchWords6.map (unpackEntry 12 12)
private def chunkGoal6 : Prop :=
  ∀ (v : Nat → Bool), tree6.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch6, CheckpointKernel.validCl v e.2

private def chunkCheck6 (trace : List Nat) : Bool :=
  checkChunk 12 4095 72 768 tree6
    (CheckpointKernel.BitStream.mk 0 0 trace) patch6

theorem chunkSound6 {trace} (h : chunkCheck6 trace = true) : chunkGoal6 :=
  fun _ => checkChunk_all h

private def tree7 : Clauses := applyPatch tree6 patch6
private def patchWords7_0 : List Nat := [0x74068200a, 0x16c0b401c0f0030506b, 0x11c0300200104083, 0x16c0b409c01c40d5, 0x6403c00406801850dd, 0x16c0b401c0f008002860ea, 0x1b402401c1981681200e8068050038a0fc, 0x1dc17401c0e84106, 0x1dc1bc06401c1f0040610f, 0x1fc1f416c0b409c1e80f00208111, 0x6401c1f01c81a80500407114, 0x1dc17416c06401c1f00480408117, 0x1dc17416c05c01c0600487123, 0x37c334198188180068050038812b, 0x1dc01c038313a, 0x3343040680384147, 0x278238068060038515a, 0x36c1d41b4320068050018715c, 0x32c05c02c1284172, 0x16c10403c0041300306175, 0x1ac1b81a0070068060038020010917c, 0x19c15c1141f0140070048040818a, 0x37436c0600580305195, 0x3843d038836835034830871a0, 0xb408406803841a1, 0xb401c1f01a01800a005003881a3, 0x1dc05401c31a4, 0xbc0ac05c04c01c1f01a81580e00d80c80b0098040038f1a6, 0x1e81a016812006802061b0, 0xc40bc05004800851b2, 0xcc0bc05804000051c0, 0x13401c1f01a018012005071c3, 0x5c02c3a81a812851c4, 0x17416c03c02c1b81a81a01901000a8060050048040008f1cb, 0x37833806806003851d2, 0xbc05c01c0f004804002871d3, 0x16c0b401c1601581480f00d80a0080040b1da, 0x1fdc05dfe031de, 0x5c01c1f01b81980f004804002891df, 0xfc0ac1a019018051e6, 0x1340fc0b4320a, 0xfc0ac1a01901800a0620b, 0x19c11c148130068050040720e, 0x1601381180f80e80b80680500409210, 0x1ec17416401c1f01b80e8058038010a228, 0x1e41a4184068040028623a, 0x40c05402c1700f00b80680580389247, 0x2ec1ec17416c1f01c81a00700489248, 0x4041f0170070424b, 0x1241a8198188425d, 0x3540d41b8138038525e, 0xfc0ac1b81a01900b86265, 0x540440241601181086274, 0x13401c1f0198180050627a, 0x3681e81b81a8158150100068038028a285, 0xb405c02401c1580f00e80d8050048a28e, 0x27c2341fc18c1181081007294, 0x23421c278068050529b, 0x16c0b40a401c1d81581280f00d8080a2ab, 0x12412802801800852bf, 0x19c1f81e806805004062c7, 0x2741f405402c0f00e806805803892cc, 0x3c00414813012803062cf, 0x40c0ec05402c1700f006805803892f7, 0x17416413c01c128050040028832d, 0x1ac16c0b401c1d81480f00d8080040038020010d348, 0x24160158118108060018734d, 0xbc0b401c0e80505371, 0x2782500680580500486372, 0x3383101e81e01b81a01907374, 0x16c1b00b00680500380307387, 0x11c3303203104389, 0x32431c04c368338068638f, 0x36c1f01e81981180680600580189390, 0x9c0f80e80680500406392, 0x1f41e41dc01c0505393, 0x17416c3603583305396, 0x6404401c3397, 0x37436c1d41b41743483300e8068018a39a, 0x940f00c807004802863a0, 0x15414406003801853ae, 0x1d41b402401c1680e806805003893c1, 0x37c31c09c09433803802001083df, 0x16c04401c1e01d81b015814813093e0, 0x3740f40e40b409406003001083e1, 0x36c31c1d41b417416c0e80b0068018a3e9, 0x1fc1b40b407003853f8, 0x16c0bc03c03402c1b81a01901801581300c80b0050040f42d, 0xe40f80e80680500406430, 0x1b401c1681301200e8068058050040038b435, 0x1e01901601301101080700388448, 0xe40a41401301280b06451, 0x1ec1b40341b80f00e8068038846d, 0x124328318308128546f, 0xcc0bc1581000d80d0098080848f, 0x1ec1dc1ac1801701206494, 0x16c39819809806805004074a2, 0x1741681280e80d806805802800894ad, 0x16c1501080d00c808808074b1, 0x2f41b403401c1d01980f00e80b0068038b4c4, 0x12c0fc09c13044c6, 0x1581000e00d80d00b0098080070040028b4c7, 0xec0540b809806806003802884c8, 0x940f00c007004002864df, 0x1641a80f80e00a806002874e6, 0x1741140d409c1d019805001884e8, 0x2741f416c0b409c1981180d0088080070038030018e4ed, 0x1c16011010804003801074ff, 0x41f01d01981681300f00e80b0068050038018d520, 0x1d81c01b01801581406525, 0x33c32c1bc1ac3501d8652f, 0x1ec1a40600580185534, 0x3d40543b01681301100e80b0090068a53a, 0x2f417416c01c1e8188148060048953e, 0x15c10c0700380205548, 0x940540141f01981680f00e8068018a54b, 0x3d40940543b01981681301100f00e80b0068010d550, 0x15c348328308070068060038020010a552, 0x3d40543b0168140130128110068010a555, 0x1dc02c01c2f01580f00d8755c]
private def patchWords7_1 : List Nat := [0xf40ec060058455d, 0x26c1ec2301d01501481300d00c80b0a562, 0xdc08c0700380205569, 0x2ec16c1f00f0070556e, 0x26c1ec2301d01581501300d80d00b0a57b, 0x1bc13c0f40940541d01981681501401300e80b0068e57e, 0xdc0a409401c1f01e86587, 0x13c1d01c81a01801501207588, 0xf404c01c1f01700e8040038858a, 0x2f417416c1541e81d00680508590, 0x13416815005000855a3, 0x17415c01c01045a4, 0x3d40541681401300e80c00b006895a6, 0xbc08c1581401300b065ad, 0x1f417416c05c2701300f00e885ba, 0x7405c25c5, 0xf40940541f01d01981681501401300e80b0068d5c8, 0x35c30c07003802055ca, 0x3d41540543b01d01681401300e80d00c80b0068d5d4, 0x3d40540143c03b01681401300e80a8068b5d5, 0x2741f42e80e806855d6, 0x31436830816815012810875da, 0xec09405402c1681400b806803895dd, 0xf40ec0b806806003865e0, 0x17413401c16806802801075e1, 0x17411406005802855e3, 0x2dc2741f415c09001065e5, 0x32c31405805045e6, 0x1241680e80a808855e8, 0xf40dc01c0e801055ef, 0x17416c1e01d81b055f1, 0x11c34834033032812865f4, 0x1d01b81501380500386604, 0x1fc1a41243609, 0x1fc1a41e80e80a80886610, 0x1f416c01c0e80d80600580300109614, 0x17416c1000d80d00800600300109617, 0xb409c03c0f04620, 0x2f41741e81d01680d00680508625, 0x2741f41b01601580e80880680089628, 0x20c18c370170070562a, 0x37435c01c010462b, 0x1f41dc1d40f402c01c0f80e00b0050a636, 0x6402c01c050463e, 0x1740f41681581300e80d80d00b0068050b646, 0x1dc0ec0dc01c1c81a80f00108649, 0x2f4174208088008564a, 0x36c0ec1981180185650, 0x16c15c3703483201706654, 0x1d41bc1a80c00b00a86657, 0x17416413c01c1580d80c00b00509658, 0x3740f40ec08c01c1e8188765b]
private def patchWords7 : List Nat := patchWords7_0 ++ patchWords7_1
private def patch7 : Patch := patchWords7.map (unpackEntry 12 12)
private def chunkGoal7 : Prop :=
  ∀ (v : Nat → Bool), tree7.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch7, CheckpointKernel.validCl v e.2

private def chunkCheck7 (trace : List Nat) : Bool :=
  checkChunk 12 4095 72 768 tree7
    (CheckpointKernel.BitStream.mk 0 0 trace) patch7

theorem chunkSound7 {trace} (h : chunkCheck7 trace = true) : chunkGoal7 :=
  fun _ => checkChunk_all h

private def tree8 : Clauses := applyPatch tree7 patch7
private def patchWords8_0 : List Nat := [0x640541981300680406006, 0x1c100b, 0x5c054130068040500e, 0x29c1b411c0f40b405c130098068060048040030d00f, 0xf40ec09c0b00600480307010, 0x29c11c1300e80b00680307016, 0x1b419c0b409c0685018, 0x1b40f40b40d0068038601a, 0x5403c130068040501b, 0x19c3703603181180e8068060801c, 0x1b40e80d00880680380280088020, 0x19c1b01a8068048040030028802c, 0x1b40f40b409c0680386034, 0x9c08c0e8068040038020010806b, 0xfc0f409c1300e80680600580309072, 0x54198130068040028607b, 0x11c0c409c0e80b00680207088, 0x16c1f01981180700580380288098, 0x23cc0563d004840a8, 0xf40541981300e806804070c9, 0x29c1ac11c0f40840f80e8068060038028b0d5, 0x29c11c0e80a006802060d7, 0x1cc1b40ec09c1981301180e00d80b0068038010d0ea, 0x1b41a40bc1c80f80e00d80c8088068038010c0f9, 0xec0cc11810810008860fc, 0x1fc1b40ec0bc1981481300b0098088068038c105, 0x2fc1a00a00204106, 0x2fc1e41bc0ec0bc09c05c1e81d01c81a01880680600380110108, 0x17416c11c1b01981601401300f80e80d00c8088080068038029110c, 0xec1d01c81881800d0088710f, 0x9c0541981300680406111, 0x5402c0240f80e00d86113, 0xf408c1700600580506114, 0x9c03c0f00e80680306115, 0x3b438c05c0540340f80e80d00c8068040038010d116, 0x1601580e00d80b00986117, 0xf40dc05c1201100e80a0088068038010b119, 0x1cc1d01880e80d0088080711a, 0x12405c0241284123, 0x19c0fc09c1b00e80680400108126, 0x1cc19c068040010512f, 0x27c1fc11c0f405c1b01300e00d80b00980880680600380110131, 0x21c19c0f80e80d00c8088068040038010b13a, 0x19c0ec09c1b00b0068040010813d, 0x1ec0f40b42f81f81f00e8098070058048b13e, 0x19c1e80d00c80880680400380109149, 0x19c11c1b0130068040010714b, 0x16c13c0e41c81b01a01581301200d8098068038d14c, 0x1b40b409c0f0068038614f, 0x21c19c1400c00405154, 0xfc05c04c0240e80880687171, 0x29c11c1c00c00405175, 0x1b419c09c0e8068040038010817a, 0x21c19c368168068517c, 0x31c0c409c1c81b01a0068040010917d, 0x2f81200f80a00205189, 0x19c09c1300f00e8068040038010918a, 0x1b409c1981301180e8068058040038028b18b, 0x1b419c0ec0f0098068060040038010a18e, 0x1b419c1c80f00e8098068060040038a191, 0xec0c40bc1d01c81881807194, 0x4040f41b01981300e8098068058038028b19c, 0x16c11c0c409c1300b061a0, 0x11c0e80c00b006804002871a3, 0x31c0f40b409c0541b01300e8068040028b1a5, 0x1f41a412c11c3181b01981680d00c808806805804003802901a6, 0x1dc1f019807003802861ad, 0x1f41680f80f00e80a806802881af, 0x1f01b01981581401300d00c8088070038028c1b2, 0x1f41dc0f80e80d00c8068040038010a1b4, 0x35c32c12c11c06803861ba, 0x12c1f01980f80f007002871bb, 0x16c3a01a00a006805004003881bf, 0xc409c1481301200b061c1, 0x9c0e80c006804001061c2, 0x1dc1ac2b82a02901a061cb, 0x3681681300b00680306277, 0x1ec1e41d805805004000072a9, 0x36c0ec1e016006052c5, 0x35c0dc1681200e806802072c6]
private def patchWords8 : List Nat := patchWords8_0
private def patch8 : Patch := patchWords8.map (unpackEntry 12 12)
private def chunkGoal8 : Prop :=
  ∀ (v : Nat → Bool), tree8.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch8, CheckpointKernel.validCl v e.2

private def chunkCheck8 (trace : List Nat) : Bool :=
  checkChunk 12 4095 72 768 tree8
    (CheckpointKernel.BitStream.mk 0 0 trace) patch8

theorem chunkSound8 {trace} (h : chunkCheck8 trace = true) : chunkGoal8 :=
  fun _ => checkChunk_all h

private def tree9 : Clauses := applyPatch tree8 patch8
private def patchWords9_0 : List Nat := [0x6c1980f00980585002, 0x540402006, 0x24160158118108060600b, 0x6c040200e, 0x9c0542010, 0x2301d01501301201180d00b00a0098a018, 0x32c2241a40ac160060601a, 0x5400c3301b01300e80d0088080901b, 0x1b417405c0541501300e80d00689022, 0xb41501081000d00680387024, 0x3d40542b01b00b05025, 0xb408c070038402c, 0x17411c1601300e80b00680600309034, 0x2d417415413c124070038020803c, 0x17416c05c0540241501300e80d0068a042, 0x1740541381100680106068, 0x3d40541b01300b05069, 0x1741340fc0ec09c040038706b, 0x38c3d0380170150118100070038028a071, 0x3d408c05c0540340241581401301200b0b072, 0x31c0b40a409c1b01a0130120807b, 0x1741340541b01600b0070707d, 0xcc09c1401301100b06088, 0x2341b41180984089, 0x32c3040543096, 0x1d01581501080d80d0088070038020a0a8, 0x1b415010810006803860c9, 0x17405c0541501301180e80d006890d5, 0x3b41340ec0343d01500f80d80d00c8088060c0d6, 0x3d40540341401300c00b070da, 0x6403c00406840dd, 0x31c36833806806003801070e3, 0x25c20c07003802050e4, 0x11c0540341d01b01601581501301280d00a0c0e5, 0x2b413c13405406850e9, 0xdc08c05407002850ea, 0x2d417415411c05406860f9, 0xe00d809806005850fc, 0x3d40540340c00b00a809070ff, 0x1d41bc1401301285104, 0x1d415411c0541b01300f80e80689108, 0x36c0ec0e40dc09c060058710c, 0x1fc1a4128118108510d, 0x1fc1a4134128410f, 0x1d40541401301280b00a00900709111, 0x1d41bc0c00b00a85116, 0x3d417416c11c08c05c0540241300d80b0b118, 0x26c1ec2301b01581300d80b08119, 0xf40bc05402c1b01681581501301200e80d00b0068e11b, 0x1b40b40d00680385125, 0x3b41740540343d01681501281081000d80d0080068e126, 0x1741540f40ec1300c80b0068038010a12f, 0x17416c118060058513a, 0x16c13c11c05c0543b01d01881581501300e80d0088068f13d, 0x11c1d01500e80d00a00980680209143, 0xd80980800580005147, 0x3dc3a43d01681501086149, 0x543d01b01701501301180f80e80d0088080068008e14b, 0x6403c070068048514f, 0x2d415413c05402c1180707150, 0x1201180a00980205151, 0x15c1701180700380286154, 0x36c1d41b4320068050615c, 0x1740f40ec05c3d01e81a81901500d0068010c162, 0x1bc17413c11c0543d03801b01501300e80d00c8088068f163, 0x3b43843d00f80e80d06167, 0x16c1040541701100f00e80d8090068a169, 0x1d419c11c0f80e8068616b, 0x4040ec05402c1700f00680580389175, 0xf40dc0d41b01a0160130118098028a176, 0x2e02b8060038010517a, 0x170138118070038517b, 0x1d40541b8198070517d, 0x1d4174154054198140130110068917f, 0x1d419c11c1b01401306185, 0x1cc1b419c0cc09c518a, 0x14413c11c1500d00c8088718e, 0xf00b80980700385191, 0x5404c0141581185195, 0x15413c0d40bc0541306197, 0x1581180d8098058519d, 0x17415c1500e80d0088619f, 0x1d419c1b00c00b009061a3, 0x3d41dc05401419811009007081a4, 0x1381180b809803851a5, 0x16013811806003851b3, 0x1a819818802800851b4, 0x14c11c0bc0541b01981501300d00c80b00a0068d1b7, 0x1e019818806000851c2, 0x19818809808800851c3, 0x19818811810800851c5, 0x1281180a809802851c9, 0xf00a809807002851cb, 0xa809808802800851ce, 0x1a81980a809802851d3, 0x1a819812811802851d4, 0x1d41b407003841da, 0x1e01980e009806051db, 0x1e01d819806005851de, 0x3603181e019806051df, 0x1e01b819806003851e1, 0x1e019816011806051e6, 0x17012811807002851e7, 0x1701180f009807051e8, 0x33831813811803851eb, 0x36033831806003851ee, 0x2e02980e009806051f0, 0x2b82980b809803851fb, 0x2f02980f00980705204, 0x298218098320b, 0x2e02d8298060058520e, 0x2981980983212, 0x2a82980a8098028521d, 0x2e02982880600085220, 0x2982880980880085222, 0x2f02a82980700285223, 0x3583181581180585227, 0x3583181d81980585228, 0x318198118322a, 0x318218118322c]
private def patchWords9_1 : List Nat := [0x318300118100000522e, 0x3283181281180285235, 0x370338318070038523a, 0x1f01981701180705240, 0x2702181701180705241, 0x370318170118070524c, 0x1701181000700005254, 0x1601180e00980605256, 0x1581181000580005257, 0x160158118060058525b, 0x118100098080000525c, 0x160118108060008525f, 0x1181080980880085262, 0x1181081000080005263, 0x218118098326f, 0x1981180983270, 0x3603181601180605275, 0x128118108028008527a, 0x3583183000580005285, 0x3183083000080005286, 0x3703183000700005287, 0x1d81980d8098058528e, 0x1f01980f0098070528f, 0x2d82981d81980585290, 0x2f02981f01980705292, 0x1f01a81980700285294, 0x1d81981581180585296, 0x1f01b8198070038529c, 0x1f019818007000052a5, 0x3703181f019807052aa, 0x19818011810000052ab, 0x1b819813811803852ad, 0x2b82981b819803852ae, 0x1d819818005800052af, 0x2fc2b42f007000052b0, 0x2e02b829806003852b1, 0x21820811810800852b3, 0x23c63c806832b7, 0x21820820000800052b8, 0x27021820007000052b9, 0x25424406003842ba, 0x33b73b805832bb, 0xe00b809806003852bd, 0x12412802800842bf, 0xf009808007000052c1, 0xec0b40f007000052c8, 0x1fc1b400800042cd, 0xe009808806000852ce, 0x25821815811805852cf, 0x2582180d809805852d1, 0x33437033807003852d2, 0x2f02b829807003852da, 0x2f029828007000052db, 0x23821813811803852de, 0x2602180e009806052e3, 0x2282180a809802852e7, 0x2702180f009807052e8, 0x26021816011806052e9, 0x27023821807003852ea, 0x26023821806003852eb, 0xdc0f009807003802862f2, 0x2241a411809842f7, 0x3143603580600585304, 0x1ec1a40600584305, 0x1541440600384306, 0x2602581301201100600587307, 0xf00b80700380205308, 0x1c41b41a01501201000680600389309, 0x11c0fc0ec1480b0070028730a, 0x1ec1a4158118058530d, 0x4c03c1581000680586312, 0x4c03c1581000585313, 0x36c0ec1981184314, 0x37436c1d41b41743483300e8068931a, 0x36c31c1d41b417416c0e80b0068931b, 0x1741140d409c1d0198050731c, 0x41f01d01981681300f00e80b0068050038c31f]
private def patchWords9 : List Nat := patchWords9_0 ++ patchWords9_1
private def patch9 : Patch := patchWords9.map (unpackEntry 12 12)
private def chunkGoal9 : Prop :=
  ∀ (v : Nat → Bool), tree9.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch9, CheckpointKernel.validCl v e.2

private def chunkCheck9 (trace : List Nat) : Bool :=
  checkChunk 12 4095 72 768 tree9
    (CheckpointKernel.BitStream.mk 0 0 trace) patch9

theorem chunkSound9 {trace} (h : chunkCheck9 trace = true) : chunkGoal9 :=
  fun _ => checkChunk_all h

private def tree10 : Clauses := applyPatch tree9 patch9
private def patchWords10_0 : List Nat := [0x541006, 0x74100a, 0x118100b, 0xf409c2010, 0xb409c2011, 0x1341017, 0x9c1d00d00684018, 0x1b406c1f01984019, 0x1741d00f00e80d0068601a, 0x114101b, 0x124101c, 0x9c03c1d00684020, 0x1b409c1d00684022, 0x1f41dc1d40e80900886024, 0x1b419c06c1d00e80d00887025, 0x1f41b406c0e80d00886027, 0xb406c0d80d00985029, 0x2741f4350150402b, 0x6c1f01980c80b00a8602c, 0xfc09c0b0302d, 0x1fc19c1b0130120110602f, 0x1a419c06c1f04030, 0xd40bc0841c81b01a80b07031, 0x19c0f41d01b01301100f80d00b0058a032, 0x1a419c1d00684034, 0x37c35411c370338070038703c, 0x3541d40d41c01b01900f0098070038a042, 0x1f01d00f00d04044, 0x31c09c1d01504047, 0x3743541a404c3181d01680f00e8090068b04b, 0x1d41f01b0198128038000704d, 0x5c0241a8198188504e, 0x1d41740dc06c1b01500e80d0090088038b055, 0x6c0f00d00a0088080605b, 0x2f41741d00d04060, 0x1f41b406c1d01980e80900888063, 0x3540ec0d40b403c1b01300f00709068, 0x1f41dc0e80900885069, 0x1b419c06c1f0406b, 0x1bc1ac06c1d0406c, 0x2d41542f00d00c80b0070058038000a06d, 0x1d40b41f01b01981500d0058038000a06f, 0xa409c06c0f04071, 0x1ac2f82301300f80b00a87072, 0x17415c1e81901881106073, 0x1ac06c1d81d04077, 0x1d41540f40dc0b406c1f01b01700d0038b07a, 0x1dc1ac06c1d0190138120110807b, 0x19c1b01a80c80c00b00a8707d, 0x1f41740f43e81d01500e80e00b0090058b080, 0x1d41b819807006003860a6, 0x11c0e80a009806802060d7, 0x1d419c1b01401301106171]
private def patchWords10 : List Nat := patchWords10_0
private def patch10 : Patch := patchWords10.map (unpackEntry 12 12)
private def chunkGoal10 : Prop :=
  ∀ (v : Nat → Bool), tree10.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch10, CheckpointKernel.validCl v e.2

private def chunkCheck10 (trace : List Nat) : Bool :=
  checkChunk 12 4095 72 768 tree10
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
  checkChunk 12 4095 72 178 tree11
    (CheckpointKernel.BitStream.mk 0 0 trace) patch11

theorem chunkSound11 {trace} (h : chunkCheck11 trace = true) : chunkGoal11 :=
  fun _ => checkChunk_all h

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checkpointFalse (v : Nat → Bool)
    (checked0 : chunkGoal0) (checked1 : chunkGoal1) (checked2 : chunkGoal2) (checked3 : chunkGoal3) (checked4 : chunkGoal4) (checked5 : chunkGoal5) (checked6 : chunkGoal6) (checked7 : chunkGoal7) (checked8 : chunkGoal8) (checked9 : chunkGoal9) (checked10 : chunkGoal10) (checked11 : chunkGoal11) (hv : ∀ c ∈ makeRecipeCore 36770304 0 ps39 [] 2759 c39_fullinput, CheckpointKernel.validCl v c) : False := by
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

end CheckpointCase_c39_full

private theorem c39_full (h0 : CheckpointCase_c39_full.chunkGoal0) (h1 : CheckpointCase_c39_full.chunkGoal1) (h2 : CheckpointCase_c39_full.chunkGoal2) (h3 : CheckpointCase_c39_full.chunkGoal3) (h4 : CheckpointCase_c39_full.chunkGoal4) (h5 : CheckpointCase_c39_full.chunkGoal5) (h6 : CheckpointCase_c39_full.chunkGoal6) (h7 : CheckpointCase_c39_full.chunkGoal7) (h8 : CheckpointCase_c39_full.chunkGoal8) (h9 : CheckpointCase_c39_full.chunkGoal9) (h10 : CheckpointCase_c39_full.chunkGoal10) (h11 : CheckpointCase_c39_full.chunkGoal11) : ReplayGoal 36770304 0 [] :=
  recipe_sound (pairPermsOK (ps := ps39) permsOK39) (by decide)
    (fun v => CheckpointCase_c39_full.checkpointFalse v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)
namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1

def H1 : Prop := CheckpointCase_c39_full.chunkGoal0 ∧ CheckpointCase_c39_full.chunkGoal1 ∧ CheckpointCase_c39_full.chunkGoal2 ∧ True
def H2 : Prop := CheckpointCase_c39_full.chunkGoal3 ∧ CheckpointCase_c39_full.chunkGoal4 ∧ CheckpointCase_c39_full.chunkGoal5 ∧ True
def H3 : Prop := CheckpointCase_c39_full.chunkGoal6 ∧ CheckpointCase_c39_full.chunkGoal7 ∧ CheckpointCase_c39_full.chunkGoal8 ∧ True
def H4 : Prop := CheckpointCase_c39_full.chunkGoal9 ∧ CheckpointCase_c39_full.chunkGoal10 ∧ CheckpointCase_c39_full.chunkGoal11 ∧ True

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4
  exact ⟨c39_full h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2.1 h2.2.2.1 h3.1 h3.2.1 h3.2.2.1 h4.1 h4.2.1 h4.2.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
