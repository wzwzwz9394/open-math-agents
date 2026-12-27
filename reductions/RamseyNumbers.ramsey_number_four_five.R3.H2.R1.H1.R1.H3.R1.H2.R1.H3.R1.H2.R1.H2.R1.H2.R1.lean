import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1

open private ReplayGoal checkReplay replay_sound pairPermsOK refutation_sound makeCNF permOK FixedA column coverFixed cubeLeaf cubeSplit replayStream replayStream_sound compressedTrace rawTrace makeRecipeCore recipeReplayStream recipeReplayStream_sound recipe_sound from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1


local instance (a : Nat) : DecidableRel (FixedA a).Adj := by
  intro i j
  change Decidable (i ≠ j ∧ a.testBit (column (max i.val j.val) + min i.val j.val) = true)
  infer_instance

private def ps86 : List (Array (Fin 8)) := [#[0, 1, 2, 3, 4, 5, 6, 7], #[0, 1, 3, 2, 4, 5, 6, 7], #[0, 2, 1, 3, 4, 5, 6, 7], #[0, 3, 1, 2, 4, 5, 6, 7], #[0, 2, 3, 1, 4, 5, 6, 7], #[0, 3, 2, 1, 4, 5, 6, 7], #[0, 1, 2, 3, 4, 5, 7, 6], #[0, 1, 3, 2, 4, 5, 7, 6], #[0, 2, 1, 3, 4, 5, 7, 6], #[0, 3, 1, 2, 4, 5, 7, 6], #[0, 2, 3, 1, 4, 5, 7, 6], #[0, 3, 2, 1, 4, 5, 7, 6]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem permsOK86 : ps86.all (permOK (FixedA 97978240)) = true := by decide +kernel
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

private def c86_fullinput : List Nat := [0x1110010206002020c00411040080508010061002081200402240082018010023002120100422020080a0401010480201090044006008040c01004180212008040441008018201080840200308040409008011201060020208804040140808204101001820204084040050808, 0x1820210084041010808006101080120201024040044808180081022010200502042010408102081000c1021004204040840800508107000010d00002150000415000081500010150002016000401c0008604001088800201300040a1000808a00100940020c040041408008, 0x604002088800401300080a1001008a00200940040c0400814080101110021006004040c008041801022080200a100400c2008402401020480200890042006008100c010011802090080411010080502010802402010480401090084006010040c02004180412008080441010, 0x802404010480801090104006020040c0400418081200810044102001820410084081010810006102080120401024080044810180082022010400502082010410102082000c1041004208040841000508207000020d00004150000815000101500020150004016000801c0010, 0x7000040d00008150001015000201500040150008016001001c0020604004088800801300100a1002008a00400940080c0401014080201110041006008040c010041802022080400a100800c2010402402020480400890082006010100c020011804090080811010100502020, 0x604008088801001300200a1004008a00800940100c0402014080401110081006010040c020110404005080800610102012020400c040480408088081002810204012040042408100181012008200441040018208100841020048201800840220108005021020104204010840, 0xa0410100482002090400212080800c1000818200083040240108008821000304202010840202108000c21010024200204840180088022011000502202010440102088000c1101004220040844000508807000080d00010150002015000401500080150010016002001c0040, 0xa1200e000201a000402a000802a001002a002002a004002c00800380100c08020111004002600801420100114020012804018080802810100222020200c040081808008301004410200142040018408080481004090200112040400c080201810002302012010402202080, 0x80482004090400112080400c1002018200023040120108022021000a0420100484002090800212100800c2000818400083080240110008822000304402010880202110000c220100244002048800089100300120044024000a04804020900204120001824020084800810900, 0x80124001024800c005000140a00804140040828000305004010a0010214000142801c0008034001005400200540040054008005401000580200c08040111008002601001420200114040012808018081002810200222040200c0800818100083020044104001420800184100, 0x44404000980800508100045020004a04006020800a0410008882008030400206080020c100110420005084000610802012100102420004484010030800806100008c200480440088088002811004012200082440008488020031000206200020c40011048000609004021200, 0x4488010031000806200240240044048001409002009200041240004248010019000103200010640008828010085001010a00006140080128001025000c006001100c00804180040830000306000810c007000400d00080150010015002001500400150080016010001c0200, 0x102210010442001088400091081001210040242002048400209080021210e00100150020015004001500800150100016020001c0400604080088810001302000a1040008a08000941000c0420014084001110801006100020c2001104400050880006110020122001024400, 0x500210060042022008402401080280210030042101008410201080440210018042040808404101080420210014042080408408081080810210022042000c084020410802082100210420012084000c108400421010084201010840102108002421000184210008840401108, 0xb032000e064c0022008804400180881008110200422040024403000480220090006012040202402040481002090200112004022403000180220030006006040200c02040180018030200406040020c00804180a000420c000842200108140021044004202800840880108, 0x409003204a006460200ca0440191088032805006484100c90420191084032208806405100c804a0190054032480406448080c83010192022032044406440280c80150192006032200c06430040ca0808190901032802206410440ca0048190809032020a06400540c8201819, 0x90105280220a4104414a0048290809052020a0a40054148201829000b052000e0a660000cd2000198c00033840006648000cc300019c100033420006624000ce040019a080033210006461000c89200190940032844006504800c9090019026003202c006508400c8308019, 0x94005284400a50480149090029026005202c00a50840148308029409005204a00a4602014a044029108805280500a48410149042029108405220880a4051014804a029005405248040a44808148301029202205204440a440281480150292006052200c0a4300414a080829, 0x12020920c041248088248111049100a092005412480182488030490c010928202124240424a00884904110928012124202424808284900150920806124002c248003849980005348000a6300014c900029860005342000a6240014e040029a08005321000a46100148920029, 0x9401124208224821044884208910441120288224025044802a08918400922480124250024a1100494120092424012409802480b004942100920c20125024024812804918080928110124422024a014049210409241081244210248822049014409201281240150249201049, 0x18408121281024841204904240910848122089024051204804a40900548133000826900104c600209a1004131200826820104c84020918404121280824841104904220910844122088824051104804a20900544133000226900044c600089a10011312002268200448c20089, 0x208406221080c441101880a2031009406200a80c49008188901031060206240440c40888188805031002a062400c0c44018188600831410106212020c50044188208831400906210120c4041418800a831040306200160c4001c18cc00409a4008131801026240204d040409, 0x150a20806144002c288003851980006348000c6300018e10003192000630c000c7040018d080031890006381000c64200188c20031124006212800c5088018a090031212006204c00c4058018a108031061006281200c40940188c04031408806221100c500a0189082031, 0x42100a20c20145024028812805118080a28110144422028a01405121040a24108144421028882205101440a20128144015028920105112020a20c041448088288111051100a0a2005414480182888030510c010a28202144240428a00885104110a280121442024288082851, 0x1442220128444015088920111112022220c044448088888111111100a222005444480188888031110c012228202444240488a00891104112228012444202488808291100152220806444002c88800391118400a22480144250028a11005141200a2424014409802880b0051, 0x98002234800446300088e10011192002230c00447040088d08011189002238100446820088c84011118402222480444250088a1101114120222424044409808880b011142102220c20445024088812811118082228110444422088a014111210422241084444210888822111, 0x18080c28110184422030a01406121040c24108184421030882206101440c20128184015030920106112020c20c041848088308111061100a0c2005418480183088030610c010c28202184240430a00886104110c28012184202430808286100150c20806184002c308003861, 0x12022420c044848088908111121100a242005448480189088031210c012428202484240490a00892104112428012484202490808292100152420806484002c90800392118400c22480184250030a11006141200c2424018409803080b006142100c20c201850240308128061, 0x72834800486300090c90012186002434200486240090d0401219080242308048449009084a01214220242424048409809080b012142102420c20485024090812812118082428110484422090a014121210424241084844210908822121014424201284840150909201121, 0x61028204a05046020a0a044141108828280505048410a09042141108428220885040510a0804a141005428248045044808a08301141202228204445044028a080151412006282200c5043004a08480941401128208225050024a084049410105282002a504100ca08005941, 0x400990210132040056408005c8100079038400a07020140a110281412050204c0a050841408308281409050204a0a05022140a01428106025024044a04088940801528140115020822a050025408404a81184028224805042500a0a090141212028204c05040580a0a108141, 0x4088c028051804025300802a6012402c020c05804808b008111601002ac028023804104700a004e010809c02002b804100f008005e010007c028441204098240a10848106109023011205022240a01448106029024045204088a408015481100690218032050046408208c81, 0x80807201100e400a01c9002039100407202080e402101c8022039001407240040e440081c8201039020207200440e400281c8003039400107210020e410041c80088390009072000a0e4000c1ce1006019200c02844180504830081306014210c020c218050243008128601, 0x180007308000e490001c8600039820007284000e448001c8300039810007282000e484001c8480039808007281000e482001c8840039104007210800e409001c80a0039402007240400e408801c8090039006007280200e410401c8108039009007200a00e500201c8804039, 0x4100b2042016402402c802805940080b2201016420202c804405900280b2400816440102c804205900440b2002816480082c880105904020b2040416400882c800505940010b2100216410042c808085900110b2001216400142c8001859c00007340000e640001cc400039, 0x4020d200441a4002834800306940010d210021a4100434808086900110d200121a4001434800186918000b2480016430002c890005906000b2420016424002ca04005920800b2210016441002c842005902400b2028016500802c901005902200b2024016401802ca008059, 0x6000d282001a4840034848006940800d241001a4420034882006908400d204801a4050034a01006920200d204401a4018034a00806904100d201201a4014034a00406910080d210101a4022034801406920040d220081a4041034804206900440d200281a48008348801069, 0x509121011224022244801448920049120209224021244802248900149134000a26200144c20028924005121800a24240144c04028910405121080a24050144901028900605120820a24202144804428920045120088a240051448c0006924000d218001a50800348900069, 0x90e2000a1c4000c38d0006098800c13080182490030486006098100c12120182602030490106090060c12082182401430484046090028c12400982440130480426090044c12002982620024492004890c0091242012242402449040489084091240412240182448208489, 0x20200e204401c4048038803007140100e208201c4084038804807100500e280101c4402038840407100880e200501c4801038880207101040e201081c4011038800a07120020e220041c4100838810107100220e200141c4001838a00087108010e208021c40404388008871, 0x200426220084c40210988022131001426240044c44008988201131020226200444c40028988003131400126210024c41004988080931001126200124c4001498800193124000e218001c5080038830007141000e212001c4820038882007108400e204801c4050038a010071, 0xa00026320004c4600098c200131240026218004c6080098a100131810026282004c4240098a040131208026221004c44100988420131024026202804c50080989010131012026200c04c50040988208131021026201204c4014098a004131100826210104c40220988014131, 0x2202a200c05450040a8820815102102a201205440140a8880415108082a2011054400a0a8900215110042a201085440110a8800a15120022a220045441008a8810115100222a200145440018a8a00095108012a208025440404a8800895100092a2000a544000ca8e000131, 0x442c200285848008b0880116104022c204045840088b0800516100062c280025842004b0820096101012c200225840024b0800296100032c230005449000a8860015142002a224005441800a8908015109002a241005444200a8882015108402a204805440500a89010151, 0xc002c284005844800b0830016141002c242005842400b0a04016120802c221005844100b0842016102402c202805850080b0901016102202c200c05850040b0820816102102c201205840140b0a00416110082c210105840220b0801416120042c220085840410b08042161, 0x1000d121001a2410034480406890040d120041a2400434480046890004d1300001e500003c900007910000f210001e410003c810007901000f201001e401003c801007900100f200101e400103c800107900010f28401a05008340a0086814008d020051a046000b09200161, 0xff93017fe6602fedac05fee380bfbc7017ef2e02fdb5c05fea780b7e3f017a60f00b4c1c416983842d307045a60e04b4c1c05200017120002e220005c42000b8820017102002e202005c40200b8802017100202e200205c40020b8800217100022e200025c60003449000689, 0x408028041005000200a02020140204028000805010000a010001400000280028030104006010800c00100180818030083006000600c04080180410030002006020200c02040180008030100006000000cff74017fee402fedd805fb3f00bff71017feca02ffd5405fdea80b, 0x20407800080f010001e0006034040806800100d010101a0102034000406808000d008001a0000034000805808080b0001016020002c000c048081009000201201020240400048040009000200e020201c0204038000807010000e000001c0010028081805008300a0006014, 0x4180d808281b0085036000a06c02100d804181b0082036000406c04040d804081b0001036010006c00000d8002015008302a000605404080a8041015000202a020205402040a8000815010002a0100054001007808180f008301e000603c040807804100f000201e020203c, 0x2000f800001f000703a010c07404140e804281d000503a020807402100e800201d010303a0106074000c0e804101d000203a010207400040e804001d000003a002206c02400d800801b010f036021c06c02340d808601b010b036021406c02240d804401b0087036000e06c, 0x181080828210085042000a084041010804202100040420106084000c1080410210002042020208402041080008210080042000008400200f804381f008603e000c07c04140f804281f000503e020807c02100f800201f010303e010607c000c0f804101f000203e010207c, 0x1280048230088046020e08c04181180030230085046000a08c04101180420230004046020608c020c1180018230082046000408c04041180408230001046010008c0000118008021010f042021c0840234108086021010b042021408402241080440210087042020c084, 0x48128048825001104a02200940240128008025010f04a021c0940038128046825010c04a02160940428128044825008804a010e0940418128043025000604a020a0940214128002825008404a0008094020c128001825008204a00040940404128040825000104a0100094, 0x1c138083027000604e010a09c0014138042027000404e020609c020c138001827010204e010409c0008138080827008104e000209c0200138000027001304a0224094]


namespace CheckpointCase_c86_full
private def coreWords_0 : List Nat := [0x3c02c0043, 0x6402c0043, 0x3c0340043, 0x6c0340043, 0x4c03c0043, 0x6c04c0043, 0x6c0640043, 0x4402400c3, 0x5c02400c3, 0x3c03400c3, 0x7403400c3, 0x4403c00c3, 0x5c03c00c3, 0x7405c00c3, 0x4c01c0143, 0x5401c0143, 0x7c01c0143, 0x5402c0143, 0x5c02c0143, 0x5c04c0143, 0x740540143, 0x7405c0143, 0x4402401c3, 0x6c02401c3, 0x5403401c3, 0x6c03401c3, 0x4c04401c3, 0x5404401c3, 0x6c04c01c3, 0x5c02c0243, 0x6402c0243, 0x640440243, 0x6c05c0243, 0x6c0640243, 0x5403c02c3, 0x5c03c02c3, 0x6405402c3, 0x5403c0343, 0x740540343, 0x7406c0343, 0x4c04403c3, 0x5404403c3, 0x5c04c03c3, 0x640540443, 0x6c05c04c3, 0x740640543, 0x7406c05c3, 0x7406c0643, 0xbc0ac0843, 0xe40ac0843, 0xfc0ac0843, 0xbc0b40843, 0xec0b40843, 0xfc0b40843, 0xcc0bc0843, 0xec0cc0843, 0xec0e40843, 0xc40a408c3, 0xdc0a408c3, 0xfc0a408c3, 0xbc0b408c3, 0xf40b408c3, 0xfc0b408c3, 0xc40bc08c3, 0xdc0bc08c3, 0xf40dc08c3, 0xcc09c0943, 0xd409c0943, 0xfc09c0943, 0xd40ac0943, 0xdc0ac0943, 0xfc0ac0943, 0xdc0cc0943, 0xf40d40943, 0xf40dc0943, 0xc40a409c3, 0xec0a409c3, 0xfc0a409c3, 0xd40b409c3, 0xec0b409c3, 0xfc0b409c3, 0xcc0c409c3, 0xd40c409c3, 0xec0cc09c3, 0xdc0ac0a43, 0xe40ac0a43, 0xfc0ac0a43, 0xe40c40a43, 0xec0dc0a43, 0xec0e40a43, 0xd40bc0ac3, 0xdc0bc0ac3, 0xe40d40ac3, 0xd40bc0b43, 0xf40d40b43, 0xf40ec0b43, 0xcc0c40bc3, 0xd40c40bc3, 0xdc0cc0bc3, 0xe40d40c43, 0xec0dc0cc3, 0xf40e40d43, 0xf40ec0dc3, 0xf40ec0e43, 0x13c12c1043, 0x16412c1043, 0x17c12c1043, 0x13c1341043, 0x16c1341043, 0x17c1341043, 0x14c13c1043, 0x16c14c1043, 0x16c1641043, 0x14412410c3, 0x15c12410c3, 0x17c12410c3, 0x13c13410c3, 0x17413410c3, 0x17c13410c3, 0x14413c10c3]
private def coreWords_1 : List Nat := [0x15c13c10c3, 0x17415c10c3, 0x14c11c1143, 0x15411c1143, 0x17c11c1143, 0x15412c1143, 0x15c12c1143, 0x17c12c1143, 0x15c14c1143, 0x1741541143, 0x17415c1143, 0x14412411c3, 0x16c12411c3, 0x17c12411c3, 0x15413411c3, 0x16c13411c3, 0x17c13411c3, 0x14c14411c3, 0x15414411c3, 0x16c14c11c3, 0x15c12c1243, 0x16412c1243, 0x17c12c1243, 0x1641441243, 0x16c15c1243, 0x16c1641243, 0x15413c12c3, 0x15c13c12c3, 0x16415412c3, 0x15413c1343, 0x1741541343, 0x17416c1343, 0x14c14413c3, 0x15414413c3, 0x15c14c13c3, 0x1641541443, 0x16c15c14c3, 0x1741641543, 0x17416c15c3, 0x17416c1643, 0x1fc1ac1843, 0x1fc1b41843, 0x1cc1bc1843, 0x1ec1cc1843, 0x1ec1e41843, 0x1fc1a418c3, 0x1fc1b418c3, 0x1c41bc18c3, 0x1dc1bc18c3, 0x1f41dc18c3, 0x1fc19c1943, 0x1d41ac1943, 0x1fc1ac1943, 0x1dc1cc1943, 0x1f41d41943, 0x1f41dc1943, 0x1fc1a419c3, 0x1fc1b419c3, 0x1cc1c419c3, 0x1d41c419c3, 0x1ec1cc19c3, 0x1e41ac1a43, 0x1fc1ac1a43, 0x1e41c41a43, 0x1ec1dc1a43, 0x1ec1e41a43, 0x1d41bc1ac3, 0x1dc1bc1ac3, 0x1e41d41ac3, 0x1d41bc1b43, 0x1f41d41b43, 0x1f41ec1b43, 0x1cc1c41bc3, 0x1d41c41bc3, 0x1dc1cc1bc3, 0x1e41d41c43, 0x1ec1dc1cc3, 0x1f41e41d43, 0x1f41ec1dc3, 0x1f41ec1e43, 0x23c22c2043, 0x26422c2043, 0x27c22c2043, 0x23c2342043, 0x26c2342043, 0x27c2342043, 0x24c23c2043, 0x26c24c2043, 0x26c2642043, 0x25c22420c3, 0x27c22420c3, 0x23c23420c3, 0x27423420c3, 0x27c23420c3, 0x24423c20c3, 0x25c23c20c3, 0x27425c20c3, 0x24c21c2143, 0x25421c2143, 0x27c21c2143, 0x25422c2143, 0x25c22c2143, 0x27c22c2143, 0x25c24c2143, 0x2742542143, 0x27425c2143, 0x24422421c3, 0x26c22421c3, 0x27c22421c3, 0x25423421c3, 0x26c23421c3, 0x27c23421c3, 0x24c24421c3, 0x25424421c3, 0x26c24c21c3, 0x25c22c2243, 0x26422c2243, 0x27c22c2243, 0x2642442243, 0x26c25c2243]
private def coreWords_2 : List Nat := [0x26c2642243, 0x25423c22c3, 0x25c23c22c3, 0x26425422c3, 0x25423c2343, 0x2742542343, 0x27426c2343, 0x24c24423c3, 0x25424423c3, 0x25c24c23c3, 0x2642542443, 0x26c25c24c3, 0x2742642543, 0x27426c25c3, 0x27426c2643, 0x2bc2ac2843, 0x2e42ac2843, 0x2fc2ac2843, 0x2bc2b42843, 0x2ec2b42843, 0x2fc2b42843, 0x2cc2bc2843, 0x2ec2cc2843, 0x2ec2e42843, 0x2c42a428c3, 0x2dc2a428c3, 0x2fc2a428c3, 0x2bc2b428c3, 0x2f42b428c3, 0x2fc2b428c3, 0x2c42bc28c3, 0x2dc2bc28c3, 0x2f42dc28c3, 0x2cc29c2943, 0x2d429c2943, 0x2fc29c2943, 0x2d42ac2943, 0x2dc2ac2943, 0x2fc2ac2943, 0x2dc2cc2943, 0x2f42d42943, 0x2f42dc2943, 0x2c42a429c3, 0x2ec2a429c3, 0x2fc2a429c3, 0x2d42b429c3, 0x2ec2b429c3, 0x2fc2b429c3, 0x2cc2c429c3, 0x2d42c429c3, 0x2ec2cc29c3, 0x2dc2ac2a43, 0x2e42ac2a43, 0x2fc2ac2a43, 0x2e42c42a43, 0x2ec2dc2a43, 0x2ec2e42a43, 0x2d42bc2ac3, 0x2dc2bc2ac3, 0x2e42d42ac3, 0x2d42bc2b43, 0x2f42d42b43, 0x2f42ec2b43, 0x2d42c42bc3, 0x2dc2cc2bc3, 0x2e42d42c43, 0x2ec2dc2cc3, 0x2f42e42d43, 0x2f42ec2dc3, 0x2f42ec2e43, 0x33c32c3043, 0x36432c3043, 0x37c32c3043, 0x33c3343043, 0x36c3343043, 0x37c3343043, 0x34c33c3043, 0x36c3643043, 0x35c32430c3, 0x37c32430c3, 0x37c33430c3, 0x34433c30c3, 0x35c33c30c3, 0x34c31c3143, 0x35431c3143, 0x37c31c3143, 0x35432c3143, 0x35c32c3143, 0x37c32c3143, 0x35c34c3143, 0x3743543143, 0x37435c3143, 0x34432431c3, 0x36c32431c3, 0x37c32431c3, 0x35433431c3, 0x36c33431c3, 0x37c33431c3, 0x34c34431c3, 0x35434431c3, 0x36c34c31c3, 0x35c32c3243, 0x36432c3243, 0x37c32c3243, 0x3643443243, 0x36c35c3243, 0x36c3643243, 0x35433c32c3, 0x35c33c32c3, 0x36435432c3, 0x35433c3343, 0x3743543343, 0x34c34433c3, 0x35434433c3, 0x35c34c33c3, 0x3643543443, 0x36c35c34c3, 0x3743643543, 0x37436c35c3, 0x37436c3643]
private def coreWords_3 : List Nat := [0x3e43ac3843, 0x3bc3b43843, 0x3ec3b43843, 0x3fc3b43843, 0x3ec3cc3843, 0x3ec3e43843, 0x3dc3a438c3, 0x3fc3a438c3, 0x3bc3b438c3, 0x3f43b438c3, 0x3fc3b438c3, 0x3dc3bc38c3, 0x3cc39c3943, 0x3d439c3943, 0x3fc39c3943, 0x3d43ac3943, 0x3dc3ac3943, 0x3fc3ac3943, 0x3dc3cc3943, 0x3f43d43943, 0x3f43dc3943, 0x3ec3a439c3, 0x3fc3a439c3, 0x3d43b439c3, 0x3ec3b439c3, 0x3fc3b439c3, 0x3cc3c439c3, 0x3d43c439c3, 0x3ec3cc39c3, 0x3dc3ac3a43, 0x3fc3ac3a43, 0x3e43c43a43, 0x3ec3dc3a43, 0x3ec3e43a43, 0x3d43bc3ac3, 0x3dc3bc3ac3, 0x3e43d43ac3, 0x3d43bc3b43, 0x3f43d43b43, 0x3f43ec3b43, 0x3cc3c43bc3, 0x3d43c43bc3, 0x3dc3cc3bc3, 0x3e43d43c43, 0x3ec3dc3cc3, 0x3f43e43d43, 0x3f43ec3e43, 0x2ac28402c0044, 0x2b42840340044, 0x2bc28403c0044, 0x2cc28404c0044, 0x2e42840640044, 0x2a428c02400c4, 0x2b428c03400c4, 0x2bc28c03c00c4, 0x2c428c04400c4, 0x2dc28c05c00c4, 0x2f428c07400c4, 0x29c29401c0144, 0x2ac29402c0144, 0x2cc29404c0144, 0x2d42940540144, 0x2dc29405c0144, 0x2f42940740144, 0x2a429c02401c4, 0x2b429c03401c4, 0x2c429c04401c4, 0x2cc29c04c01c4, 0x2d429c05401c4, 0x2ac2a402c0244, 0x2c42a40440244, 0x2dc2a405c0244, 0x2e42a40640244, 0x2ec2a406c0244, 0x2bc2ac03c02c4, 0x2d42ac05402c4, 0x2dc2ac05c02c4, 0x2e42ac06402c4, 0x2bc2b403c0344, 0x2d42b40540344, 0x2ec2b406c0344, 0x2f42b40740344, 0x2c42bc04403c4, 0x2cc2bc04c03c4, 0x2d42bc05403c4, 0x2dc2bc05c03c4, 0x2cc2c404c0444, 0x2d42c40540444, 0x2e42c40640444, 0x2dc2cc05c04c4, 0x2ec2cc06c04c4, 0x2e42d40640544, 0x2f42d40740544, 0x2ec2e406c0644, 0x2f42e40740644, 0x25c2141dc1944, 0x27c2141fc1944, 0x27c2241fc1a44, 0x23c2341bc1b44, 0x26c2341ec1b44, 0x27c2341fc1b44, 0x24423c1c41bc4, 0x2642441e41c44, 0x26c2641ec1e44, 0x35c3141dc1944, 0x37c3141fc1944, 0x37c3241fc1a44, 0x36c3341ec1b44, 0x37c3341fc1b44, 0x34433c1c41bc4, 0x3643441e41c44, 0x36c3641ec1e44, 0x3fc3941fc1944, 0x3fc3a41fc1a44, 0x3fc3b41fc1b44, 0x3c43bc1c41bc4, 0x3e43c41e41c44, 0x3ec3e41ec1e44, 0x900880800100080006, 0x980880800180080006]
private def coreWords_4 : List Nat := [0xd00880800500080006, 0xa00900800200100006, 0xc00900800400100006, 0xd80980800580180006, 0xf00980800700180006, 0xd00a00800500200006, 0xf00a00800700200006, 0xd80c00800580400006, 0xf00c00800700400006, 0xd80d00800580500006, 0xe00900880600100086, 0xe80900880680100086, 0xa80980880280180086, 0xe00980880600180086, 0xc80a80880480280086, 0xe80a80880680280086, 0xd00c80880500480086, 0xe00c80880600480086, 0xe80d00880680500086, 0xb00a00900300200106, 0xb80a00900380200106, 0xc00b00900400300106, 0xe00b00900600300106, 0xe00b80900600380106, 0xe80b80900680380106, 0xe80c00900680400106, 0xf00a80980700280186, 0xe00b80980600380186, 0xf00b80980700380186, 0xe00d80980600580186, 0xc80b00a00480300206, 0xf00b80a00700380206, 0xd00c80a00500480206, 0xf00c80a00700480206, 0xc00b00a80400300286, 0xc80b00a80480300286, 0xe80c00a80680400286, 0xf00c00a80700400286, 0xf00c80a80700480286, 0xd80c00b00580400306, 0xe00c80b00600480306, 0xe00d80b00600580306, 0xf80e00b80780600386, 0xf80e80b80780680386, 0xf80f00b80780700386, 0xf80d80c00780580406, 0xf80e80c00780680406, 0xf80f00c00780700406, 0xf80d00c80780500486, 0xf80e00c80780600486, 0xf80f00c80780700486, 0xf80d80d00780580506, 0xf80e80d00780680506, 0xf80e00d80780600586, 0x1101081000100080006, 0x1181081000180080006, 0x1501081000500080006, 0x1201101000200100006, 0x1401101000400100006, 0x1581181000580180006, 0x1701181000700180006, 0x1501201000500200006, 0x1701201000700200006, 0x1581401000580400006, 0x1701401000700400006, 0x1581501000580500006, 0x1601101080600100086, 0x1681101080680100086, 0x1281181080280180086, 0x1601181080600180086, 0x1481281080480280086, 0x1681281080680280086, 0x1501481080500480086, 0x1601481080600480086, 0x1681501080680500086, 0x1301201100300200106, 0x1381201100380200106, 0x1401301100400300106, 0x1601301100600300106, 0x1601381100600380106, 0x1681381100680380106, 0x1681401100680400106, 0x1701281180700280186, 0x1601381180600380186, 0x1701381180700380186, 0x1601581180600580186, 0x1481301200480300206, 0x1701381200700380206, 0x1501481200500480206, 0x1701481200700480206, 0x1401301280400300286, 0x1481301280480300286, 0x1681401280680400286, 0x1701401280700400286, 0x1701481280700480286, 0x1581401300580400306, 0x1601481300600480306, 0x1601581300600580306, 0x1781601380780600386, 0x1781681380780680386, 0x1781701380780700386, 0x1781581400780580406, 0x1781681400780680406, 0x1781501480780500486, 0x1781601480780600486, 0x1781581500780580506, 0x1781681500780680506, 0x1781601580780600586, 0x1901881800100080006, 0x1981881800180080006, 0x1d01881800500080006, 0x1a01901800200100006, 0x1c01901800400100006, 0x1d81981800580180006, 0x1f01981800700180006, 0x1d01a01800500200006, 0x1f01a01800700200006, 0x1d81c01800580400006, 0x1f01c01800700400006, 0x1d81d01800580500006]
private def coreWords_5 : List Nat := [0x1e01901880600100086, 0x1e81901880680100086, 0x1a81981880280180086, 0x1e01981880600180086, 0x1c81a81880480280086, 0x1e81a81880680280086, 0x1d01c81880500480086, 0x1e01c81880600480086, 0x1e81d01880680500086, 0x1b01a01900300200106, 0x1b81a01900380200106, 0x1c01b01900400300106, 0x1e01b01900600300106, 0x1e01b81900600380106, 0x1e81b81900680380106, 0x1e81c01900680400106, 0x1f01a81980700280186, 0x1e01b81980600380186, 0x1f01b81980700380186, 0x1e01d81980600580186, 0x1c81b01a00480300206, 0x1f01b81a00700380206, 0x1d01c81a00500480206, 0x1f01c81a00700480206, 0x1c01b01a80400300286, 0x1c81b01a80480300286, 0x1e81c01a80680400286, 0x1f01c01a80700400286, 0x1f01c81a80700480286, 0x1d81c01b00580400306, 0x1e01c81b00600480306, 0x1e01d81b00600580306, 0x2302202100300200106, 0x2382202100380200106, 0x2402302100400300106, 0x2602302100600300106, 0x2602382100600380106, 0x2682382100680380106, 0x2682402100680400106, 0x2582402300580400306, 0x2602582300600580306, 0x2782682380780680386, 0x2782582400780580406, 0x2782682400780680406, 0x2782582500780580506, 0x2782682500780680506, 0x2782602580780600586, 0x3303203100300200106, 0x3383203100380200106, 0x3403303100400300106, 0x3603303100600300106, 0x3603383100600380106, 0x3683383100680380106, 0x3683403100680400106, 0x3583403300580400306, 0x3603583300600580306, 0x3783603380780600386, 0x3783683380780680386, 0x3783583400780580406, 0x3783683400780680406, 0x3783583500780580506, 0x3783683500780680506, 0x3783603580780600586, 0x3b03a03900300200106, 0x3b83a03900380200106, 0x3c03b03900400300106, 0x3e03b03900600300106, 0x3e03b83900600380106, 0x3e83b83900680380106, 0x3e83c03900680400106, 0x3d83c03b00580400306, 0x3e03d83b00600580306, 0x3f83e83b80780680386, 0x3f83d83c00780580406, 0x3f83d83d00780580506, 0x3f83e83d00780680506, 0x3f83e03d80780600586, 0x1101081000900880806, 0x1181081000980880806, 0x1501081000d00880806, 0x1201101000a00900806, 0x1401101000c00900806, 0x1581181000d80980806, 0x1701181000f00980806, 0x1501201000d00a00806, 0x1701201000f00a00806, 0x1581401000d80c00806, 0x1701401000f00c00806, 0x1581501000d80d00806, 0x1601101080e00900886, 0x1681101080e80900886, 0x1281181080a80980886, 0x1601181080e00980886, 0x1481281080c80a80886, 0x1681281080e80a80886, 0x1501481080d00c80886, 0x1601481080e00c80886, 0x1681501080e80d00886, 0x1301201100b00a00906, 0x1381201100b80a00906, 0x1401301100c00b00906, 0x1601301100e00b00906, 0x1601381100e00b80906, 0x1681381100e80b80906, 0x1681401100e80c00906, 0x1701281180f00a80986, 0x1601381180e00b80986, 0x1701381180f00b80986, 0x1601581180e00d80986, 0x1481301200c80b00a06, 0x1701381200f00b80a06, 0x1501481200d00c80a06, 0x1701481200f00c80a06, 0x1401301280c00b00a86, 0x1481301280c80b00a86, 0x1681401280e80c00a86, 0x1701401280f00c00a86, 0x1701481280f00c80a86, 0x1581401300d80c00b06, 0x1601481300e00c80b06]
private def coreWords_6 : List Nat := [0x1601581300e00d80b06, 0x1781601380f80e00b86, 0x1781701380f80f00b86, 0x1781581400f80d80c06, 0x1781681400f80e80c06, 0x1781701400f80f00c06, 0x1781501480f80d00c86, 0x1781601480f80e00c86, 0x1781701480f80f00c86, 0x1781581500f80d80d06, 0x1781681500f80e80d06, 0x1781601580f80e00d86, 0x1901881800900880806, 0x1981881800980880806, 0x1d01881800d00880806, 0x1a01901800a00900806, 0x1c01901800c00900806, 0x1d81981800d80980806, 0x1f01981800f00980806, 0x1d01a01800d00a00806, 0x1f01a01800f00a00806, 0x1d81c01800d80c00806, 0x1f01c01800f00c00806, 0x1d81d01800d80d00806, 0x1e01901880e00900886, 0x1e81901880e80900886, 0x1a81981880a80980886, 0x1e01981880e00980886, 0x1c81a81880c80a80886, 0x1e81a81880e80a80886, 0x1d01c81880d00c80886, 0x1e01c81880e00c80886, 0x1e81d01880e80d00886, 0x1b01a01900b00a00906, 0x1b81a01900b80a00906, 0x1c01b01900c00b00906, 0x1e01b01900e00b00906, 0x1e01b81900e00b80906, 0x1e81b81900e80b80906, 0x1e81c01900e80c00906, 0x1f01a81980f00a80986, 0x1e01b81980e00b80986, 0x1f01b81980f00b80986, 0x1e01d81980e00d80986, 0x1c81b01a00c80b00a06, 0x1f01b81a00f00b80a06, 0x1d01c81a00d00c80a06, 0x1f01c81a00f00c80a06, 0x1c01b01a80c00b00a86, 0x1c81b01a80c80b00a86, 0x1e81c01a80e80c00a86, 0x1f01c01a80f00c00a86, 0x1f01c81a80f00c80a86, 0x1d81c01b00d80c00b06, 0x1e01c81b00e00c80b06, 0x1e01d81b00e00d80b06, 0x2902882800900880806, 0x2982882800980880806, 0x2d02882800d00880806, 0x2a02902800a00900806, 0x2c02902800c00900806, 0x2d82982800d80980806, 0x2f02982800f00980806, 0x2d02a02800d00a00806, 0x2f02a02800f00a00806, 0x2d82c02800d80c00806, 0x2f02c02800f00c00806, 0x2d82d02800d80d00806, 0x2e02902880e00900886, 0x2e82902880e80900886, 0x2a82982880a80980886, 0x2e02982880e00980886, 0x2c82a82880c80a80886, 0x2e82a82880e80a80886, 0x2d02c82880d00c80886, 0x2e02c82880e00c80886, 0x2e82d02880e80d00886, 0x2b02a02900b00a00906, 0x2b82a02900b80a00906, 0x2c02b02900c00b00906, 0x2e02b02900e00b00906, 0x2e02b82900e00b80906, 0x2e82b82900e80b80906, 0x2e82c02900e80c00906, 0x2f02a82980f00a80986, 0x2e02b82980e00b80986, 0x2f02b82980f00b80986, 0x2e02d82980e00d80986, 0x2c82b02a00c80b00a06, 0x2f02b82a00f00b80a06, 0x2d02c82a00d00c80a06, 0x2f02c82a00f00c80a06, 0x2c02b02a80c00b00a86, 0x2c82b02a80c80b00a86, 0x2e82c02a80e80c00a86, 0x2f02c02a80f00c00a86, 0x2f02c82a80f00c80a86, 0x2d82c02b00d80c00b06, 0x2e02c82b00e00c80b06, 0x2e02d82b00e00d80b06, 0x2f82e02b80f80e00b86, 0x2f82e82b80f80e80b86, 0x2f82f02b80f80f00b86, 0x2f82d82c00f80d80c06, 0x2f82e82c00f80e80c06, 0x2f82f02c00f80f00c06, 0x2f82d02c80f80d00c86, 0x2f82e02c80f80e00c86, 0x2f82f02c80f80f00c86, 0x2f82d82d00f80d80d06, 0x2f82e82d00f80e80d06, 0x2f82e02d80f80e00d86, 0x1901881801101081006, 0x1981881801181081006, 0x1d01881801501081006, 0x1a01901801201101006, 0x1c01901801401101006, 0x1d81981801581181006, 0x1f01981801701181006, 0x1d01a01801501201006]
private def coreWords_7 : List Nat := [0x1f01a01801701201006, 0x1d81c01801581401006, 0x1f01c01801701401006, 0x1d81d01801581501006, 0x1e01901881601101086, 0x1e81901881681101086, 0x1a81981881281181086, 0x1e01981881601181086, 0x1c81a81881481281086, 0x1e81a81881681281086, 0x1d01c81881501481086, 0x1e01c81881601481086, 0x1e81d01881681501086, 0x1b01a01901301201106, 0x1b81a01901381201106, 0x1c01b01901401301106, 0x1e01b01901601301106, 0x1e01b81901601381106, 0x1e81b81901681381106, 0x1e81c01901681401106, 0x1f01a81981701281186, 0x1e01b81981601381186, 0x1f01b81981701381186, 0x1e01d81981601581186, 0x1c81b01a01481301206, 0x1f01b81a01701381206, 0x1d01c81a01501481206, 0x1f01c81a01701481206, 0x1c01b01a81401301286, 0x1c81b01a81481301286, 0x1e81c01a81681401286, 0x1f01c01a81701401286, 0x1f01c81a81701481286, 0x1d81c01b01581401306, 0x1e01c81b01601481306, 0x1e01d81b01601581306, 0x2902882801101081006, 0x2982882801181081006, 0x2d02882801501081006, 0x2a02902801201101006, 0x2c02902801401101006, 0x2d82982801581181006, 0x2f02982801701181006, 0x2d02a02801501201006, 0x2f02a02801701201006, 0x2d82c02801581401006, 0x2f02c02801701401006, 0x2d82d02801581501006, 0x2e02902881601101086, 0x2e82902881681101086, 0x2a82982881281181086, 0x2e02982881601181086, 0x2c82a82881481281086, 0x2e82a82881681281086, 0x2d02c82881501481086, 0x2e02c82881601481086, 0x2e82d02881681501086, 0x2b02a02901301201106, 0x2b82a02901381201106, 0x2c02b02901401301106, 0x2e02b02901601301106, 0x2e02b82901601381106, 0x2e82b82901681381106, 0x2e82c02901681401106, 0x2f02a82981701281186, 0x2e02b82981601381186, 0x2f02b82981701381186, 0x2e02d82981601581186, 0x2c82b02a01481301206, 0x2f02b82a01701381206, 0x2d02c82a01501481206, 0x2f02c82a01701481206, 0x2c02b02a81401301286, 0x2c82b02a81481301286, 0x2e82c02a81681401286, 0x2f02c82a81701481286, 0x2d82c02b01581401306, 0x2e02c82b01601481306, 0x2e02d82b01601581306, 0x2f82e02b81781601386, 0x2f82e82b81781681386, 0x2f82d82c01781581406, 0x2f82e82c01781681406, 0x2f82d02c81781501486, 0x2f82e02c81781601486, 0x2f82d82d01781581506, 0x2f82e82d01781681506, 0x2902882801901881806, 0x2982882801981881806, 0x2d02882801d01881806, 0x2a02902801a01901806, 0x2c02902801c01901806, 0x2d82982801d81981806, 0x2f02982801f01981806, 0x2d02a02801d01a01806, 0x2f02a02801f01a01806, 0x2d82c02801d81c01806, 0x2d82d02801d81d01806, 0x2e02902881e01901886, 0x2e82902881e81901886, 0x2a82982881a81981886, 0x2e02982881e01981886, 0x2c82a82881c81a81886, 0x2e82a82881e81a81886, 0x2d02c82881d01c81886, 0x2e02c82881e01c81886, 0x2e82d02881e81d01886, 0x2b02a02901b01a01906, 0x2b82a02901b81a01906, 0x2c02b02901c01b01906, 0x2e02b02901e01b01906, 0x2e02b82901e01b81906, 0x2e82b82901e81b81906, 0x2e82c02901e81c01906, 0x2f02a82981f01a81986, 0x2e02b82981e01b81986, 0x2f02b82981f01b81986, 0x2e02d82981e01d81986, 0x2c82b02a01c81b01a06, 0x2d02c82a01d01c81a06]
private def coreWords_8 : List Nat := [0x2f02c82a01f01c81a06, 0x2c02b02a81c01b01a86, 0x2c82b02a81c81b01a86, 0x2e82c02a81e81c01a86, 0x2f02c02a81f01c01a86, 0x2d82c02b01d81c01b06, 0x2e02c82b01e01c81b06, 0x2e02d82b01e01d81b06, 0x3583183002582182006, 0x3703183002702182006, 0x3503203002502202006, 0x3703203002702202006, 0x3283183082282182086, 0x3483283082482282086, 0x3683283082682282086, 0x3503483082502482086, 0x3703283182702282186, 0x3703383182702382186, 0x3483303202482302206, 0x3703383202702382206, 0x3503483202502482206, 0x3703483202702482206, 0x3483303282482302286, 0x3703403282702402286, 0x3703483282702482286, 0x3783703382782702386, 0x3783703482782702486, 0x3903883802102082006, 0x3983883802182082006, 0x3a03903802202102006, 0x3d83983802582182006, 0x3f03983802702182006, 0x3d03a03802502202006, 0x3f03a03802702202006, 0x3d83d03802582502006, 0x3e03903882602102086, 0x3a83983882282182086, 0x3c83a83882482282086, 0x3e83a83882682282086, 0x3d03c83882502482086, 0x3f03a83982702282186, 0x3f03b83982702382186, 0x3e03d83982602582186, 0x3d03c83a02502482206, 0x3f03c83a02702482206, 0x3c83b03a82482302286, 0x3f03c83a82702482286, 0x3903883803103083006, 0x3983883803183083006, 0x3d03883803503083006, 0x3a03903803203103006, 0x3d83983803583183006, 0x3f03983803703183006, 0x3d03a03803503203006, 0x3f03a03803703203006, 0x3a83983883283183086, 0x3c83a83883483283086, 0x3e83a83883683283086, 0x3d03c83883503483086, 0x3e83d03883683503086, 0x3b03a03903303203106, 0x3b83a03903383203106, 0x3f03a83983703283186, 0x3f03b83983703383186, 0x3c83b03a03483303206, 0x3f03b83a03703383206, 0x3d03c83a03503483206, 0x3f03c83a03703483206, 0x3c83b03a83483303286, 0x3f03c03a83703403286, 0x3f03c83a83703483286, 0x3f83e03c83783603486, 0x3f83f03c83783703486, 0x1081000880800080006, 0x1101000900800100006, 0x1181000980800180006, 0x1201000a00800200006, 0x1501000d00800500006, 0x1581000d80800580006, 0x1701000f00800700006, 0x1101080900880100086, 0x1181080980880180086, 0x1281080a80880280086, 0x1481080c80880480086, 0x1501080d00880500086, 0x1601080e00880600086, 0x1681080e80880680086, 0x1201100a00900200106, 0x1301100b00900300106, 0x1381100b80900380106, 0x1401100c00900400106, 0x1601100e00900600106, 0x1681100e80900680106, 0x1281180a80980280186, 0x1381180b80980380186, 0x1581180d80980580186, 0x1601180e00980600186, 0x1701180f00980700186, 0x1301200b00a00300206, 0x1381200b80a00380206, 0x1481200c80a00480206, 0x1501200d00a00500206, 0x1701200f00a00700206, 0x1301280b00a80300286, 0x1401280c00a80400286, 0x1481280c80a80480286, 0x1681280e80a80680286, 0x1701280f00a80700286, 0x1401300c00b00400306, 0x1481300c80b00480306, 0x1581300d80b00580306, 0x1601300e00b00600306, 0x1601380e00b80600386, 0x1681380e80b80680386, 0x1701380f00b80700386, 0x1781380f80b80780386, 0x1581400d80c00580406, 0x1681400e80c00680406, 0x1701400f00c00700406, 0x1781400f80c00780406]
private def coreWords_9 : List Nat := [0x1501480d00c80500486, 0x1601480e00c80600486, 0x1701480f00c80700486, 0x1781480f80c80780486, 0x1581500d80d00580506, 0x1681500e80d00680506, 0x1781500f80d00780506, 0x1601580e00d80600586, 0x1781580f80d80780586, 0x1781600f80e00780606, 0x1781680f80e80780686, 0x1781700f80f00780706, 0x1881800880800080006, 0x1901800900800100006, 0x1981800980800180006, 0x1a01800a00800200006, 0x1c01800c00800400006, 0x1d01800d00800500006, 0x1d81800d80800580006, 0x1f01800f00800700006, 0x1981880980880180086, 0x1a81880a80880280086, 0x1c81880c80880480086, 0x1d01880d00880500086, 0x1e01880e00880600086, 0x1e81880e80880680086, 0x1a01900a00900200106, 0x1b01900b00900300106, 0x1b81900b80900380106, 0x1e01900e00900600106, 0x1e81900e80900680106, 0x1a81980a80980280186, 0x1b81980b80980380186, 0x1d81980d80980580186, 0x1e01980e00980600186, 0x1f01980f00980700186, 0x1b01a00b00a00300206, 0x1b81a00b80a00380206, 0x1c81a00c80a00480206, 0x1d01a00d00a00500206, 0x1f01a00f00a00700206, 0x1b01a80b00a80300286, 0x1c01a80c00a80400286, 0x1c81a80c80a80480286, 0x1e81a80e80a80680286, 0x1f01a80f00a80700286, 0x1c01b00c00b00400306, 0x1c81b00c80b00480306, 0x1d81b00d80b00580306, 0x1e01b00e00b00600306, 0x1e01b80e00b80600386, 0x1e81b80e80b80680386, 0x1f01b80f00b80700386, 0x1d81c00d80c00580406, 0x1e81c00e80c00680406, 0x1d01c80d00c80500486, 0x1e01c80e00c80600486, 0x1d81d00d80d00580506, 0x1e81d00e80d00680506, 0x1e01d80e00d80600586, 0x1881801081000080006, 0x1901801101000100006, 0x1981801181000180006, 0x1a01801201000200006, 0x1c01801401000400006, 0x1d01801501000500006, 0x1d81801581000580006, 0x1f01801701000700006, 0x1901881101080100086, 0x1981881181080180086, 0x1a81881281080280086, 0x1d01881501080500086, 0x1e01881601080600086, 0x1e81881681080680086, 0x1a01901201100200106, 0x1b01901301100300106, 0x1b81901381100380106, 0x1c01901401100400106, 0x1e01901601100600106, 0x1e81901681100680106, 0x1a81981281180280186, 0x1b81981381180380186, 0x1d81981581180580186, 0x1e01981601180600186, 0x1f01981701180700186, 0x1b01a01301200300206, 0x1b81a01381200380206, 0x1d01a01501200500206, 0x1f01a01701200700206, 0x1b01a81301280300286, 0x1c81a81481280480286, 0x1e81a81681280680286, 0x1f01a81701280700286, 0x1c01b01401300400306, 0x1c81b01481300480306, 0x1d81b01581300580306, 0x1e01b01601300600306, 0x1e01b81601380600386, 0x1e81b81681380680386, 0x1f01b81701380700386, 0x1d81c01581400580406, 0x1e81c01681400680406, 0x1f01c01701400700406, 0x1d01c81501480500486, 0x1e01c81601480600486, 0x1f01c81701480700486, 0x1d81d01581500580506, 0x1e81d01681500680506, 0x1e01d81601580600586, 0x3203102202100200106, 0x3303102302100300106, 0x3683102682100680106, 0x3383182382180380186, 0x3583182582180580186, 0x3503202502200500206, 0x3303282302280300286, 0x3683282682280680286, 0x3403302402300400306, 0x3583302582300580306, 0x3603302602300600306]
private def coreWords_10 : List Nat := [0x3783382782380780386, 0x3583402582400580406, 0x3583502582500580506, 0x3683502682500680506, 0x3783502782500780506, 0x3783582782580780586, 0x3783682782680780686, 0x3a03902202100200106, 0x3b03902302100300106, 0x3b83902382100380106, 0x3c03902402100400106, 0x3e83902682100680106, 0x3a83982282180280186, 0x3b83982382180380186, 0x3d83982582180580186, 0x3b03a02302200300206, 0x3d03a02502200500206, 0x3b03a82302280300286, 0x3e83a82682280680286, 0x3d83b02582300580306, 0x3e83b82682380680386, 0x3d83c02582400580406, 0x3e83c02682400680406, 0x3d83d02582500580506, 0x3e83d02682500680506, 0x3f83d82782580780586, 0x3a03903203100200106, 0x3b03903303100300106, 0x3b83903383100380106, 0x3e03903603100600106, 0x3e83903683100680106, 0x3a83983283180280186, 0x3d83983583180580186, 0x3b03a03303200300206, 0x3d03a03503200500206, 0x3b03a83303280300286, 0x3e83a83683280680286, 0x3f83b83783380780386, 0x3d83c03583400580406, 0x3f83c03783400780406, 0x3d83d03583500580506, 0x3e83d03683500680506, 0x3f83d03783500780506, 0x3f83d83783580780586, 0x3f83e83783680780686, 0x1881801081000880806, 0x1901801101000900806, 0x1981801181000980806, 0x1a01801201000a00806, 0x1c01801401000c00806, 0x1d01801501000d00806, 0x1d81801581000d80806, 0x1f01801701000f00806, 0x1901881101080900886, 0x1981881181080980886, 0x1a81881281080a80886, 0x1c81881481080c80886, 0x1d01881501080d00886, 0x1e01881601080e00886, 0x1e81881681080e80886, 0x1a01901201100a00906, 0x1b01901301100b00906, 0x1b81901381100b80906, 0x1c01901401100c00906, 0x1e01901601100e00906, 0x1e81901681100e80906, 0x1a81981281180a80986, 0x1b81981381180b80986, 0x1d81981581180d80986, 0x1e01981601180e00986, 0x1f01981701180f00986, 0x1b01a01301200b00a06, 0x1b81a01381200b80a06, 0x1c81a01481200c80a06, 0x1d01a01501200d00a06, 0x1f01a01701200f00a06, 0x1b01a81301280b00a86, 0x1c01a81401280c00a86, 0x1c81a81481280c80a86, 0x1e81a81681280e80a86, 0x1f01a81701280f00a86, 0x1c01b01401300c00b06, 0x1c81b01481300c80b06, 0x1d81b01581300d80b06, 0x1e01b01601300e00b06, 0x1e81b81681380e80b86, 0x1d81c01581400d80c06, 0x1f01c01701400f00c06, 0x1d01c81501480d00c86, 0x1f01c81701480f00c86, 0x1d81d01581500d80d06, 0x1e81d01681500e80d06, 0x2882801081000880806, 0x2902801101000900806, 0x2982801181000980806, 0x2a02801201000a00806, 0x2c02801401000c00806, 0x2d02801501000d00806, 0x2d82801581000d80806, 0x2f02801701000f00806, 0x2902881101080900886, 0x2982881181080980886, 0x2a82881281080a80886, 0x2c82881481080c80886, 0x2d02881501080d00886, 0x2e02881601080e00886, 0x2e82881681080e80886, 0x2a02901201100a00906, 0x2b02901301100b00906, 0x2b82901381100b80906, 0x2e02901601100e00906, 0x2e82901681100e80906, 0x2a82981281180a80986, 0x2b82981381180b80986, 0x2d82981581180d80986, 0x2e02981601180e00986, 0x2f02981701180f00986, 0x2b02a01301200b00a06, 0x2b82a01381200b80a06, 0x2c82a01481200c80a06]
private def coreWords_11 : List Nat := [0x2d02a01501200d00a06, 0x2f02a01701200f00a06, 0x2b02a81301280b00a86, 0x2c02a81401280c00a86, 0x2e82a81681280e80a86, 0x2f02a81701280f00a86, 0x2c02b01401300c00b06, 0x2c82b01481300c80b06, 0x2d82b01581300d80b06, 0x2e02b01601300e00b06, 0x2e02b81601380e00b86, 0x2e82b81681380e80b86, 0x2f02b81701380f00b86, 0x2d82c01581400d80c06, 0x2f02c01701400f00c06, 0x2f82c01781400f80c06, 0x2f02c81701480f00c86, 0x2f82c81781480f80c86, 0x2d82d01581500d80d06, 0x2e82d01681500e80d06, 0x2f82d01781500f80d06, 0x2e02d81601580e00d86, 0x2f82e01781600f80e06, 0x2f82e81781680f80e86, 0x2f82f01781700f80f06, 0x2882801881800880806, 0x2902801901800900806, 0x2982801981800980806, 0x2a02801a01800a00806, 0x2c02801c01800c00806, 0x2d02801d01800d00806, 0x2d82801d81800d80806, 0x2f02801f01800f00806, 0x2902881901880900886, 0x2982881981880980886, 0x2a82881a81880a80886, 0x2c82881c81880c80886, 0x2d02881d01880d00886, 0x2e02881e01880e00886, 0x2e82881e81880e80886, 0x2a02901a01900a00906, 0x2b02901b01900b00906, 0x2b82901b81900b80906, 0x2e02901e01900e00906, 0x2e82901e81900e80906, 0x2a82981a81980a80986, 0x2b82981b81980b80986, 0x2d82981d81980d80986, 0x2e02981e01980e00986, 0x2b02a01b01a00b00a06, 0x2b82a01b81a00b80a06, 0x2c82a01c81a00c80a06, 0x2d02a01d01a00d00a06, 0x2f02a01f01a00f00a06, 0x2b02a81b01a80b00a86, 0x2c82a81c81a80c80a86, 0x2e82a81e81a80e80a86, 0x2c02b01c01b00c00b06, 0x2c82b01c81b00c80b06, 0x2d82b01d81b00d80b06, 0x2e02b01e01b00e00b06, 0x2e02b81e01b80e00b86, 0x2e82b81e81b80e80b86, 0x2d82c01d81c00d80c06, 0x2e82c01e81c00e80c06, 0x2d02c81d01c80d00c86, 0x2e02c81e01c80e00c86, 0x2f02c81f01c80f00c86, 0x2d82d01d81d00d80d06, 0x2e82d01e81d00e80d06, 0x2e02d81e01d80e00d86, 0x2882801881801081006, 0x2902801901801101006, 0x2982801981801181006, 0x2a02801a01801201006, 0x2c02801c01801401006, 0x2d02801d01801501006, 0x2d82801d81801581006, 0x2f02801f01801701006, 0x2902881901881101086, 0x2982881981881181086, 0x2a82881a81881281086, 0x2c82881c81881481086, 0x2d02881d01881501086, 0x2e02881e01881601086, 0x2e82881e81881681086, 0x2a02901a01901201106, 0x2b02901b01901301106, 0x2b82901b81901381106, 0x2c02901c01901401106, 0x2e02901e01901601106, 0x2e82901e81901681106, 0x2a82981a81981281186, 0x2b82981b81981381186, 0x2d82981d81981581186, 0x2e02981e01981601186, 0x2f02981f01981701186, 0x2b02a01b01a01301206, 0x2b82a01b81a01381206, 0x2c82a01c81a01481206, 0x2d02a01d01a01501206, 0x2f02a01f01a01701206, 0x2b02a81b01a81301286, 0x2c82a81c81a81481286, 0x2e82a81e81a81681286, 0x2f02a81f01a81701286, 0x2c02b01c01b01401306, 0x2c82b01c81b01481306, 0x2d82b01d81b01581306, 0x2e02b01e01b01601306, 0x2e02b81e01b81601386, 0x2e82b81e81b81681386, 0x2f02b81f01b81701386, 0x2d82c01d81c01581406, 0x2e82c01e81c01681406, 0x2f02c01f01c01701406, 0x2d02c81d01c81501486, 0x2e02c81e01c81601486, 0x2f02c81f01c81701486, 0x2d82d01d81d01581506]
private def coreWords_12 : List Nat := [0x2e82d01e81d01681506, 0x2e02d81e01d81601586, 0x3a83983283182282186, 0x3f03983703182702186, 0x3f03a03703202702206, 0x3f03a83703282702286, 0x3f03c83703482702486, 0x1801000800004, 0x1881080880084, 0x1901100900104, 0x1981180980184, 0x1a01200a00204, 0x1a81280a80284, 0x1b01300b00304, 0x1b81380b80384, 0x1c01400c00404, 0x1c81480c80484, 0x1d01500d00504, 0x1d81580d80584, 0x1e01600e00604, 0x1e81680e80684, 0x1f01700f00704, 0x1f81780f80784, 0x3903102100104, 0x3983182180184, 0x3a03202200204, 0x3a83282280284, 0x3b03302300304, 0x3b83382380384, 0x3d03502500504, 0x3d83582580584, 0x3e03602600604, 0x3e83682680684, 0x3f83782780784, 0x2801801000804, 0x2881881080884, 0x2901901100904, 0x2981981180984, 0x2a01a01200a04, 0x2a81a81280a84, 0x2b01b01300b04, 0x2b81b81380b84, 0x2c01c01400c04, 0x2c81c81480c84, 0x2d01d01500d04, 0x2d81d81580d84, 0x2e01e01600e04, 0x2e81e81680e84, 0x2f01f01700f04, 0x7c07406404c04401400c0048, 0xfc0f40e40cc0c409408c0848, 0x17c17416414c14411410c1048, 0x1fc1f41e41cc1c419418c1848, 0x27c27426424c24421420c2048, 0x3fc3f43e43cc3c439438c3848, 0x70068060058050048028020018010008000c, 0x78070068060058050040030018010008000c, 0x78070068060050048038030020010008000c, 0x78070068060050048040038020010008000c, 0x78070068060058048040038030010008000c, 0x78070068060058050040038030010008000c, 0x78070068060058048040030028018008000c, 0x78070068060058050048040028020008000c, 0x78070068060058050048040038020008000c, 0x78070068060058048040038030020010000c, 0x78070068060058050048040030020010000c, 0x78070068060058050048040030028010000c, 0x78070068060058050048040030028020000c, 0x78070068060050048030028020018010008c, 0x78070068060058048040030028020010008c, 0x78070068060058050048040030028020008c, 0x78070068060058050048040030028020010c, 0x17c1f82, 0x1fc17c4003, 0x4041741f03, 0x4044081f01704, 0x4041f41744084, 0x40c16c1e83, 0x40c4101e81684, 0x40c1ec16c4104, 0x4141641e03, 0x4144181e01604, 0x4141e41644184, 0x41c15c1d83, 0x41c4201d81584, 0x41c1dc15c4204, 0x4241541d03, 0xfc1782, 0x4f81780f83, 0x17c0fc4f83, 0x4fc0f41703, 0x4fc5001700f04, 0x4fc1740f45004, 0x5040ec1683, 0x5045081680e84, 0x50416c0ec5084, 0x50c0e41603, 0x50c5101600e04, 0x50c1640e45104, 0x5140dc1583, 0xfc1f82, 0x1fc0fc5f03, 0x5f40f41f03, 0x5f45f81f00f04, 0x5f41f40f45f84, 0x5fc0ec1e83, 0x7681780f83, 0x17c0fc7683, 0x76c7701700f04, 0x7740ec1683, 0x77416c0ec7784, 0x77c0e41603, 0x1fc0fc8e03, 0x8e40f41f03, 0x8e41f40f48e84, 0x8ec0ec1e83, 0x37c3f82, 0x9d83f83783, 0x3fc37c9d83, 0x9dc3743f03]
private def coreWords_13 : List Nat := [0x9dc9e03f03704, 0x9dc3f43749e04, 0x9e436c3e83, 0x9e43ec36c9e84, 0x9ec3643e03, 0x1fc17cad03, 0xad41741f03, 0xad4ad81f01704, 0xad41f4174ad84, 0xadc16c1e83, 0xadcae01e81684, 0xadc1ec16cae04, 0xae41641e03, 0xae4ae81e01604, 0xae41e4164ae84, 0xaec15c1d83, 0x11381780f83, 0x17c0fd1383, 0x113c0f41703, 0x113d1401700f04, 0x113c1740f51404, 0x11440ec1683, 0x11451481680e84, 0x114416c0ed1484, 0x114c0e41603, 0x114d1501600e04, 0x11540dc1583, 0x7c0602, 0x15a80780603, 0x15ac0740483, 0x15ad5b00700484, 0x15ac07404d5b04, 0x15b406c0583, 0x15b55b80680584, 0x15bd5c00600104, 0x15c55c80580384, 0x15cc0540183, 0x15cd5d00500184, 0x15cc05401d5d04, 0x15d404c00d5d84, 0x15dc0440783, 0x15dd5e00780404, 0x15e55e80380304, 0x15ed5f00680304, 0x15f405402d5f84, 0x15fc02c0256004, 0x160402401d6084, 0x160d6100400104, 0x161400c0056184, 0x161c0740056204, 0x16240fc0e03, 0x16256280f80e04, 0x162c0f40c83, 0x7c0482, 0x19a00780483, 0x19a40740783, 0x19a59a80780704, 0x19ac06c0203, 0x19ad9b00680204, 0x19b40640083, 0x19b59b80600084, 0x19b406400d9b84, 0x19bc05c0283, 0x19bd9c00580284, 0x19bc05c02d9c04, 0x19c40540303, 0x19c59c80500304, 0x19c40540359c84, 0x19cd9d00600484, 0x19d40440703, 0x7c0702, 0x1d980780703, 0x1d9dda00700404, 0x1da406c0183, 0x1da5da80680184, 0x1dac0640483, 0x1daddb00600484, 0x1dac06404ddb04, 0x1db405c0203, 0x1db5db80580204, 0x1db405c025db84, 0x1dbc0540383, 0x1dbddc00500384, 0x1dbc05403ddc04, 0x1dc404c0783, 0x1dc5dc80780484, 0x1dcddd00400004, 0x1dd403c0283, 0x7c0102, 0x21900780103, 0x21940740083, 0x21961980700084, 0x219407400e1984, 0x219c06c0383, 0x219e1a00680384, 0x21a40640403, 0x21a61a80600404, 0x21ac05c0303, 0x21ae1b00580304, 0x21ac05c0361b04, 0x21b40540203, 0x21b61b80500204, 0x21b40540261b84, 0x21bc04c0003, 0x21bc04c0061c04, 0x21c61c80600404, 0x21ce1d00680384, 0x21d61d80580304, 0x21dc02c01e1e04, 0x21e40540261e84, 0x21ec02c01e1f04, 0x21f61f80780104, 0x21fc07400e2004, 0x220404c0062084, 0x220c0fc0903, 0x7c0082, 0x25880780083, 0x258c0740603, 0x258e5900700604, 0x258c0740665904]
private def coreWords_14 : List Nat := [0x259406c0283, 0x25965980680284, 0x259c0640003, 0x259e5a00600004, 0x259c0640065a04, 0x25a405c0503, 0x25a65a80580504, 0x25a405c0565a84, 0x25ac0540683, 0x25ae5b00680504, 0x25b404c0103, 0x25b404c0165b84, 0x25bc04c0465c04, 0x25c65c80380184, 0x25cc0340203, 0x7c0402, 0x29800780403, 0x29840740003, 0x29869880700004, 0x29840740069884, 0x298c06c0303, 0x298e9900680304, 0x29940640783, 0x29969980780604, 0x299c05c0683, 0x299e9a00680584, 0x29a40540283, 0x29a69a80500284, 0x29a405402e9a84, 0x29ac04c0703, 0x29ae9b00700484, 0x29ac07404e9b04, 0x29b69b80400104, 0x29be9c00580384, 0x29c69c80380304, 0x29cc02c0269d04, 0x29d402401e9d84, 0x29dc05401e9e04, 0x29e69e80600104, 0x29ec00c0483, 0x29ec04c00e9f04, 0x29f400c0069f84, 0x29fc0fc0c03, 0x29fea000f80c04, 0x29fc0fc0c6a004, 0x2a040f40803, 0x2a06a080f00804, 0x2a0c0ec0b03, 0x2a0c0ec0b6a104, 0x2a140e40f83, 0x7c0002, 0x2d780780003, 0x2d7c0740103, 0x2d7ed800700104, 0x2d7c074016d804, 0x2d8406c0503, 0x2d86d880680504, 0x2d8406c056d884, 0x2d8c0640703, 0x2d8ed900700604, 0x2d8c074066d904, 0x2d9405c0183, 0x2d96d980580184, 0x2d9c0540583, 0x2d9eda00580504, 0x2da404c0403, 0x2da404c046da84, 0x2dac0440083]
private def coreWords : List Nat := coreWords_0 ++ coreWords_1 ++ coreWords_2 ++ coreWords_3 ++ coreWords_4 ++ coreWords_5 ++ coreWords_6 ++ coreWords_7 ++ coreWords_8 ++ coreWords_9 ++ coreWords_10 ++ coreWords_11 ++ coreWords_12 ++ coreWords_13 ++ coreWords_14
private def coreClauses := coreWords.map fun w => (unpackEntry 0 12 w).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem coreEq : makeRecipeCore 97978240 0 ps86 [] 1748 c86_fullinput = coreClauses := by decide +kernel

private def tree0 : Clauses := loadBalancedAux (coreClauses.headD (0,0)) 11 coreClauses

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tree0Valid {v} (hv : ∀ c ∈ makeRecipeCore 97978240 0 ps86 [] 1748 c86_fullinput, CheckpointKernel.validCl v c) :
    tree0.All (CheckpointKernel.validCl v) := by
  rw [coreEq] at hv
  unfold tree0
  exact loadBalancedAux_all (hv _ (by decide +kernel)) _ _ hv

private def patchWords0_0 : List Nat := [0x360200001819, 0x3602e1020, 0xfc03c102c, 0x3a028018008202e, 0xfe0f40c403401400800438c8, 0x17203202a0121400e80d00c040c9, 0x3602001818ca, 0x2402001801401000800438cb, 0x2a02601e18cc, 0x14cf4d003418cd, 0xd40c403402401400c00438ce, 0x4e04a03c02802428cf, 0x89e2fa27e20207a07207406803402850d0, 0xba0b207406803402830d1, 0x56a2020ba0b606c02c30d2, 0x1601200e00a00600230d3, 0x56a2020ba0b603002c30d4, 0xbe07a04a0b803c02c02838d5, 0x3aae003000820d6, 0xfe0fa0ea0420ac0a008c08006405c05805404803402c02001c88d7, 0xfe0fa0b20ae0960c00a808808448d8, 0xbe0b608e05805004830d9, 0xbe0d80d40cc09405805404c40da, 0xfe0d60be09620db, 0xfe0b20ae0960c80c008808440dc, 0x14e0d601a01200e00a0d838dd, 0xfe0ec0cc0ac09408c08005404c48de, 0xbe04a0b809403c03802c02801448df, 0xfe0be0b60d80b809407805805404c50e0, 0x56e0fa0b20f40b40a803402840e1, 0xfa0f20b40a803402830e2, 0xfe0d809809408805805404840e3, 0xfe0e20ce0d006405805038e4, 0xfe0d809809409005805405040e5, 0xb608209803002401830e6, 0xfe0e40d806405805405038e7, 0xbe09a04c04404028e8, 0xfe0d60c809008808030e9, 0xfe0d60c005004804030ea, 0x4207c07803c02401c30eb, 0x4604207c03c03002c02802401c48ec, 0xa609e0ec0cc0c008c30ed, 0xfe0fa0b601a0160120060020d40c40b809407805805405004c88ee, 0xe20de0a80a408428ef, 0xbe08e05805004828f0, 0xfe0ca09408c05404c30f1, 0xfe0d209408c08428f2, 0xfe0e00d806005805404838f3, 0xfe0b606604e0420b809408c07805c05805405004803803403002c02802402001cb0f4, 0x1200e00a00600205030f5, 0xbe0ba04209405403c03403002c02401458f6, 0xfa0da0ba0420b405804803402848f7, 0xfa0ee0b408808428f8, 0xbe09e08209406405805438f9, 0xfe0d60d805805004830fa, 0xda0be05204a03c03402c02802402001458fb, 0xda0be0660520420b805404804403c03803401c68fc, 0xb608e09406405805430fd, 0x7a04a07c03c02c02830fe, 0xbe0cc0c40c00900880800580500485136, 0x8a20bc0b403c0342937, 0x420bc03c03403002c02401c4138, 0x14201a0160020d80d40580544139, 0x5204e03c034020293a, 0x15a01a00e0060020cc0c40c0413b, 0xbe09a0cc0c40c008c313c, 0xda05204003c03402c020393d, 0xfe0be08e0d8094058054393e, 0x15601601200a140090088080413f, 0x5604203c03001c2940, 0xda0be04a04203c03402c0280240145141, 0x5204603c02c0202942, 0x14e01200e00a1580580500484143, 0x1600214c0d40cc0c005404c0404944, 0x9609208e0bc03c02c0203945, 0x9a08e0bc03c0340283146, 0x4a0020d80bc09403c02c0280240200145947, 0x9608a0bc03c02c0283148, 0x960920bc03c03002c3149, 0x7c07803c02402001c314a, 0x2fa0da0420d40cc05404c038034024014594b, 0xda05a04a04003c02c02802402001c514c, 0x5604a03c02c028294d, 0x15201601200e00605404c044414e, 0xbe09209405404c044314f, 0xfe0d60500480402950, 0x5a04603c03801c2951, 0xbe08e0d80d00c80903152, 0x15601600a0021500d00c80c04153, 0xbe05a04a04209403c03402c0280240145954, 0x15a01a00e00600204c0440404155, 0xba0420d80940580540340240180145156, 0xbe09a08004c0440403157, 0x14e01a01200e00a0580500484158, 0xbe01a01200e00a0d805805004c0485159, 0x5605203c03002c295a, 0xbe04a01200e00a006002395b, 0xfe0da04c044040295c, 0x15201601200e0060d40cc0c4415d, 0xbe0920d40cc0c4094315e, 0xbe08e01600a1581500d80d4094090050048615f, 0x760420580300240183160, 0xbe0960500480402961, 0x15601601200a0020500480404162, 0x4a0420bc03c03402c0280240144963, 0x5a04e03c0340282964, 0x56e0fa0ba0b60d80983165, 0xbe09a0cc0c40c02966, 0x5a04203c03401c2967, 0x2fa0f80d40cc05404c3168, 0xbe04a0b809408c05404c03c02c0285169, 0x56a2020ba09a0d807403403002c028018596a, 0xbe04a0b809008005004003c02c028516b, 0xda0be0d409008808005805404803c03402c020696c, 0xfe0da0d405404c044316d, 0xfe15014809408c05405004c048014516e, 0x27e15a0da1501400d40cc0c40c00b809409008c050716f, 0x1a01200e0060020d80bc04003c0280245970, 0xfe0ce0d80580500483171, 0xbe07a05a0b803c0340283972]
private def patchWords0_1 : List Nat := [0x4e07c07403c0340280203973, 0x15601601200a0020900880804174, 0x5a0d80b80b403c03403002c02802402001c0186975, 0x2020da0ba0420580480340284176, 0xfa0f60c20d80300240183977, 0xda04201200e00a09809405004803402c0200180147178, 0xda0be04a09405004c04003c03803402c0280200147179, 0x20e0ae210197a, 0xbe06e04e0b809c09005c05003c034028020617b, 0x15e15a14e0fe0da14807005c04c038020014617c, 0x56a2020d809405405004803c038034028014617d, 0xd206604a0420d40ac05403402c014517e, 0x6e04a054038024014317f, 0x420d809809407c07005c05003c03402c0280240200180148180, 0xbe05a04a0d809809405003c03402c0280240200180147981, 0xfe01a00e0020d80d409809008006c05805405004c0407982, 0x7a0460bc03c03402c3183, 0xbc0b803c0382184, 0xe20d205a0dc0d40cc06c05404c03c02c0280206985, 0xfe0e60e20ca0c60020d40d00b809408c08005c0500400380240200149986, 0x1561521580f00ec0d83187, 0x1560be0a20920561581500f00d805004c0440406988, 0x4e07c03c03402c0280240204189, 0xfa0ba0cc0c00bc08806c04c04003c02c598a, 0xba09a0bc03c034028318b, 0xbe05204a0420d405803c03402c028024020014698c, 0x9604a0bc03c03402c028024020014518d, 0x7c06803c03402c028024398e, 0xfa0520420d80d407806c058054038034024020014718f, 0xfe0be0ba07e07a0d80d40b40680580540340280147190, 0xbe05204a0d809809406c04c04403c03803402c0280147991, 0xda0be01a01200e00a0060020944992, 0xfa0960d40b407406c05c05403402c01c0146193, 0xfa0de0ec0d40cc07006c05404c0440340200146994, 0xfe0ce0d80980900883195, 0x14214c1440f00d40cc0c43be2, 0x3603202acd403c2e04, 0x14c34c40001ea2, 0x14d202a01e1eda, 0x360020381edb, 0x14602201a0060ec0e00d80d40c84edd, 0xda0e40d00380280240103edf, 0xea0e20da0cc03801c00c3ee0, 0x3202a02603803402c01c01000c4ee1, 0x16be03a02e1ee2]
private def patchWords0 : List Nat := patchWords0_0 ++ patchWords0_1
private def patch0 : Patch := patchWords0.map (unpackEntry 11 12)
private def chunkGoal0 : Prop :=
  ∀ (v : Nat → Bool), tree0.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch0, CheckpointKernel.validCl v e.2

private def chunkCheck0 (trace : List Nat) : Bool :=
  checkChunk 11 2047 91 768 tree0
    (CheckpointKernel.BitStream.mk 0 0 trace) patch0

theorem chunkSound0 {trace} (h : chunkCheck0 trace = true) : chunkGoal0 :=
  fun _ => checkChunk_all h

private def tree1 : Clauses := applyPatch tree0 patch0
private def patchWords1_0 : List Nat := [0x89e2fa27e20207a07207403402848d0, 0xe00a00600220d3, 0xbe00a00600203c02401c38d7, 0xbe0ba04e00a00600206c03c01c48ec, 0xae0b808c03801c01400c38f4, 0xfe0fa04e0d80b407405003c03403002c02800c68f5, 0x7604207c03c0300243147, 0xfa0da0420d40cc05404c03c034030024014614b, 0xbe06e0520b808c04c03c03803401c01400c614c, 0xce0be0960b40740480443953, 0xbe07a0720b803c0340283954, 0x1600a0020bc06c03c02802401c4955, 0xbe00e0060020b804003c02c0280240200180140107156, 0x6e04a050038024010315b, 0xfe0ce098090088295f, 0xfe01601200a00209809409008805405004803c03401c7962, 0xfe0be0ba06e05209404c0400340145165, 0xbe0960b805004003c02c028416b, 0x56e0fa0f40c80b40a8098088034028516e, 0xfe0be0d409405805405004c0484970, 0x560520ac0a008006c03c03002401c5176, 0xfa0da0be0b409405004c04003c03803402c0280200147979, 0xbe0ba08c07405404c04804403403002c02801c00c717d, 0xd20d80c80700600580483980, 0xbe0ba06c04003c03402c0280240200180140106981, 0xfe0da0be0ba0cc0c408808006c04c04003402c0280200188182, 0x4207c03c03403002802401c418c, 0xce0be09605e0e405404c04403c03401c598d, 0x56e0fa0ba0b60d82990, 0xbe0ba05209406c04003c03803402c0280200180147191, 0x820b809003802401c0103992, 0xfe0f60ce0ba04e0d80b409008808408005003c03803401c8193, 0xd60420cc0ac09c09808c06c04c02c0185996, 0xfe0ee0da0d606805003802801c01051c7, 0xf20d20d403402001431c8, 0xb20a20e80d00c008031c9, 0xd60be09a0520d80d00c80c009405804c04804403803402001489ca, 0xbe04a0420d40b80ac03c03402c02802401461cb, 0x56a2020ba0d80d409407006c05803402c01461cc, 0xfa0a615814c0d809c08c08406c05c05804c04469cd, 0x2060fa0be06e05004003c03402c02802402001801401079ce, 0xbe09608e06005804802802401049cf, 0xb60a606c04c04029d0, 0xaa09608807005c04831d1, 0xda0960520d409008808004803c03803402c02001471d2, 0xba08a0bc03c02c02831d3, 0x7205204205403402001439d4, 0xd604a0d005c05003802801c01049d5, 0xbe09605605003c03002c02801c49d6, 0xd00c00b80a809008808039d7, 0xfe0d20d405404c04431d8, 0xba0560520bc03c03402c02802049d9, 0x2020d00c00a809008808039da, 0xfe0d20d407004c04403402001449db, 0x9608206a0bc09808807004841dc, 0xbe0960b804c04003c03402802401c01401061dd, 0xd605605003c03002c02801c4278, 0xa20b809003802401c0103a79, 0xb60bc06c04c04003c030024427a, 0x6204e050028024010327b, 0xe20ce0d0028024010327c, 0x1561580ec0d80d006c058050427d, 0x2060fa0b20f40b40ac0a808406c068527e, 0x6a05e04207c03c03002401c427f, 0xbe0960420b805003c03002802401c0105a80, 0x14e00e0d80980582a81, 0xbe08e0b807405404c03803402401400c5a82, 0x2060f40d40940340143283, 0x56e2060fa0ba0b62a84, 0xba06a0bc06c03c03402c0280204a85, 0xb809008007806004003802401c0105286, 0xbc06c03c03402c02802401c4287, 0xbe08e0d80d00c82a88, 0xbe06a0560b805003c03803001c0105289, 0xbe04e0f40b405004003c0340300240145a8a, 0xfe0e20ce028024010328b, 0xee0ca0d4038024014328c, 0xfe0be0d409405405004c0440104a8d, 0x1a00e0061540d80d405805404c044528e, 0xe20d00a809c09002801c010428f, 0x1561520fa0ba1581480ec0d80b40980340286290, 0x6e0520f40d40340143291, 0xbe0420b809405004c03c03402c0280240200180140107a92, 0xbe0ba04209405405003c03402c0280240140106a93, 0x4e04201e00600205003c0280240140105a94, 0x2060fe0fa0da0ba0c80840340284a95, 0x4207805003802401c0103a96, 0xfa0be0ba0520d80d408805802c0180145a97, 0xfe00e0d809809008c08805804c4a98, 0x2020da0ba0420480340283a99, 0xda0be0ba04203c03402c028024014529a, 0xfe0da08c08404c044329b, 0xfe0ce0d80d0060058048028024010529c, 0xfe0fa0be0a608e0d80d409407006c04c0340146a9d, 0x6207c07003c03002401c3a9e, 0xfa0c20be09608e0d80d002802401c0105a9f, 0x6e04605003801c01032a0, 0xfe0d60be08e0b803802401c0104aa1, 0x6a05a05605003801c0103aa2, 0xba0b60bc03c03002c32a3, 0x7606e05003802401032a4, 0xfa0be06e05200a0020cc0b404c03400c5b1d, 0xbe05204e00a00600206c03c01c01453ba, 0xba0520bc0b403c03403002843c8, 0xb60bc06c06003c03002401c43c9, 0xba06a0bc07403c03402c02802001853ca, 0xbe0b608e0b80380240103bcb, 0xce0be01601200a00205405004803c03401c63cc, 0xfe0da0d409408c08433cd, 0xb609208c03002c00c33ce, 0x4e04a07403c03402833cf, 0xbe0b807805004c03801000c43d0, 0xbe0b805004c03c03803402c02801000c5bd1, 0x5206c04c03c03402c02402001400c53d2, 0xb808c06c04c03802c01c01400c4bd3, 0xf60e60ac08c0802bd4, 0xbe08e04e0a405805033d5, 0xfa0f60cc03002c00c33d6, 0xe20d80c80b00980900883bd7, 0xbe0ba08e06c04c03c03803403002c02801c00c6bd8]
private def patchWords1_1 : List Nat := [0xbe08e0b806c06003c03402401c01053d9, 0x5a04e0a809008005003c03401c4bda, 0x4e0a80900880800500403bdb, 0x5e0420e40d80d405403c03401c4bdc, 0xbe0ba0ae01600600209008c05004c03c03802c02801c00c83dd, 0x5e05605202207c07403c03402c4bde, 0xbe0f40b405004804003401443df, 0x7206a0380200142be0, 0x15a01a0060020f00d40c40b00940840680500406be1, 0x20a0b220c1be3, 0xbe0ba04e0f405003c03403002401c0145be4, 0xfe0fa0f604e05805003002c00c4be5, 0x1a0060020f00ec0d80d40c40b00980940840680500407be6, 0xbe09604e0a805004033e7, 0x5e02a01a0060ec0e80e00d80c409806c0680586be8, 0xfe0ce04e0e40d80580503be9, 0xfa0be0b808c07406c05403803402c01c01400c6bea, 0xfa0be08e05e0f40b409406405805404c04403402001c7beb, 0xfe0ce04e00603c03402802443ec, 0xf60de0be0ae08e04e0060ec0d808406c05405003c03402401c0140109bed, 0x56e0fa0ba0b20f40b403402843ee, 0x15a02a01a0060e80c40a808443ef, 0x2e00a1580f00ec0d80d409c09008806c0580546bf0, 0xbe06e09809008805405003c03402401c01463f1, 0x15a01a0060020a808c08408043f2, 0xfe0160120d409409005405004c04453f3, 0x15a1420220061701640e80e40c40b009c08c07c0740607bf4, 0xbe06e0b805c04c03c03803401c00c53f5, 0xd60be0d80d009008833f6, 0xfe0d605604e0d805003c03402c02853f7, 0x4e03a00a0060ec0d806c03c03402c53f8, 0xbe04e00a0060020d808c06c03c01c0145bf9, 0xbe08e05604e0320b409405805003c03402c0146bfa, 0xf20560320d80d409809008805805003c03402c01473fb, 0x20a0d20760e80d40c40c00ac09807c06c06805803c03803402c02001c014a3fc, 0xfa0ee0ba0f40e80c40b408443fd, 0x15a02a01a0060020ec0e80d00c00b409408406805073fe, 0xfa0be08e04e0061400d80b806c05805405003c03402c01c0148bff, 0xba0ae0f40c80c40b43400, 0xfe04e0d80d40b409408c05805003401400c6401, 0x20a0f00d80c80980883402, 0x20a0d20f40d80c80b40a00980884c03, 0x15a14e14616007c0740603c04, 0x15a03a03202600a0021440f80e80e40d00c80c00b80b008c08408007c074060048b405, 0x60b809809408c05805401400c4c06, 0x3a00a1400f80e80d80c80c00b80a80800580486c07, 0x15a14203a03202602200a0060020f80e80e40d00c80c00b80b008c08408007c074060048c408, 0xda0be0960b808c0740540340144c62, 0x4e0060f40d80d40c40ac0a809809008806c05805002c7ca0, 0xfa0f20e20a80900680503ca5, 0xfe0f80cc0b809003801401000c4ca6, 0x6a04e0d80c80900880700580504ca7, 0xfa02a00a0d80c80a80880700680580485ca8, 0x17203202a0120a809006805044a9, 0xfe04e03a00a0060d806c05805405003c02c0146caa, 0x760720b809008005034ab]
private def patchWords1 : List Nat := patchWords1_0 ++ patchWords1_1
private def patch1 : Patch := patchWords1.map (unpackEntry 11 12)
private def chunkGoal1 : Prop :=
  ∀ (v : Nat → Bool), tree1.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch1, CheckpointKernel.validCl v e.2

private def chunkCheck1 (trace : List Nat) : Bool :=
  checkChunk 11 2047 91 768 tree1
    (CheckpointKernel.BitStream.mk 0 0 trace) patch1

theorem chunkSound1 {trace} (h : chunkCheck1 trace = true) : chunkGoal1 :=
  fun _ => checkChunk_all h

private def tree2 : Clauses := applyPatch tree1 patch1
private def patchWords2_0 : List Nat := [0x3600e1017, 0x3600e101c, 0xa00600218d3, 0xaa06e0260060020bc07801c40d7, 0xbe00a00600206c03c01c38ec, 0xbe00a0060020d803c02801c40f5, 0xce01e03402401401000438f6, 0xda0be08e06e0520b809403c03803401c01460fc, 0x7606a04e020018008310e, 0xda0d60ae03202600a0020bc0b806005805404803c02801801000c912f, 0xbe06e05202a0d803c03803402c01c01400c614c, 0xbe06e0d803c02c02402001801400c5153, 0x5206c03c03402c02402001400c4962, 0x1e0340280240200140100044163, 0xbe00a0060020d806c03c01c416a, 0x6a06207c03c03001c316c, 0xbe06e0560f40b403c03803401c014516f, 0xbe03c02c02802402001801400c4979, 0xbe0d809407405403803401400c497d, 0xbe00606c03c02c02402001801400c5182, 0x150207607207c078298a, 0xbe0ba0b60d82190, 0xbe00a0060020d803c01c3993, 0xbe0ba06e05003c03403002c02401801400c6282, 0xce202a01e1a93, 0xbe0ba0060f40e80cc0c409408c05003402c01c01400c7b1d, 0xfe0f80dc07805003801c01000c4b2c, 0xda0ba0520bc06c03c03402c02801c00c5b36, 0xfe0da0b408808407806c04c0404b39, 0xfa0f603002c0182b3b, 0x6e06607c03c03401c3387, 0xbe09606e05605003c03803401c4b88, 0xce0be0960380280100003b99, 0x520bc03403002c0280243b9b, 0xba0ae06200a0bc03c03402001c4b9c, 0xfe0da0ba0ae0b409407805004003002c00c63a3, 0xb60bc03002c0242ba7, 0xda0ba02a02602200a0020bc0ac07806405405004403c03001000c93b9, 0xda0be0ba0b206c03402c02843ba, 0xd40b40a409406c04c04003402401453c0, 0xce0be09609823c6, 0x1560160d00900502bcc, 0xb809403802402001400c3bd0, 0x6e05609c09008805033d1, 0xbe04e0f40b405003c0340300240180145bd2, 0xa609e0ec0e00c008033d3, 0xee0f80cc03801c01400c3bd8, 0xce01e00e0240102bda, 0x5a04e05c03c03401c33dd, 0xbe08e06e0560b805003c03803401c00c5beb, 0xcc0c00b408808407806c04c0404bf4, 0xda0be0ba09606e02600600203c02c02801c00c6bf5, 0x16e1560d00c809008833f9, 0xbc0b403c03402802001c3bfa, 0x1580ec0d80d00b409408406c05805053fb, 0xfa0ea0ce0ba0920ec0d80c80b009853fc, 0xf60e80d00900800680640500404bfe, 0xd60be0d80900882bff, 0x9a0bc0b804c04003c0340284401, 0xbe09606e0b80500403404, 0xb809007806405c0500403c05, 0xfa0ee0c80740480443406, 0xfe0ce0560d805803c03002c0284c07, 0xfe0f80cc0b809408c0803c08, 0xba0bc0b403403002c028024020010545e, 0xda0d40ac08c08006405404403401c0085c85, 0x4e04a06c03c02c02834a0, 0xfe0ba0ae0f40c40b40943ca8, 0x60d80bc06c05003c03403002c02801c01801000c74aa, 0x15601600a00208808004804044ac, 0xe60f00cc03002c01c00c3cad, 0xbe0960cc0c40c005805004844ae, 0xd40cc0b809809008006c05004c03803002c02402001801400c8caf, 0x920980880700600580483cb0, 0xbe09604e0320020c00900700500400340200146cb1, 0x5604206c03c03002c34b2, 0xda0ba0bc06c05003c03402c02801c00c5cb3, 0x17203202a0120020e80c40c00b809809008005805074b4, 0xda0a20c40c00b80a809008007803801c01064b5, 0xda0060bc06c05003c03402c02801c01000c64b6, 0xaa0a208c03001c00c34b7, 0xba0ae09e06e07c07806405003c03801c01064b8, 0xd60500480100082cb9, 0xbe0160d80d409409008c05805405054ba, 0x5607c07406c03c03402c02801c4cbb, 0x15a14203200207c07005c3cbc, 0xfe0da06e0d407805404c03801c00c54bd, 0x5607c06c03c03002c0283cbe, 0x860b008c03002c01c00c3cbf, 0x3ba2820820760722cc0, 0x1420320260020a409809407c07005c54c1, 0x1561400ec0d00c80c00ac08044c2, 0xfa0ea0ce0920d80c809808844c3, 0x5604e04203c03403002402044c4, 0xee0be08e07205a0560d80b806c05003c03403002c02801c84c5, 0xee0da0be0ba05206c05803402c02854c6, 0x14e1480f40d80c80b409808844c7, 0x15601600a1580f00ec0d80d00c84cc8, 0xbe0060cc09807805805404c01400c54c9, 0x1420260020bc0a409806405844ca, 0xfe0d606e0560402ccb, 0x17a03a00a0061700f40c80c40b00980885ccc, 0x160060f40e80d00c40b809809409007805805405074cd, 0xfa0f209e0960e80c00a009008808006805064ce, 0xfe0160061540f40e80c40b80980940900780580540507ccf, 0xbe0ba06e04e0060020d80cc03c03402c02801c00c74d0, 0x5a0cc0c40c003c03803402801c4cd1, 0xfa0da0be08e06e0060b409405805404c03803401c00c7cd2, 0xe60be0060d80cc0c40b809c08c05801c00c64d3, 0x320121440f00d40c40a80900700680540500446cd4, 0xfe0d809809409001801401044d5, 0xda0be06e04e0160120060d00b809409005805405003c0340288cd6, 0x6604207c03c03401c34d7, 0xf60e606c04c02c00c34d8, 0x1400e80cc0c00a009808806804c04054d9, 0xda0aa06e0bc0ac09c08c03c02c01c01400c64da, 0xda06e0020bc0b803c03402c02801c01801000c6cdb, 0xfa0b604e0421440d80d40b00ac09c09808805805405004403c03402c02801000cb4dc, 0xfe0fa0c60b60cc0ac05002c01000c54ea, 0xd60cc0ac09c08c02c01c00c44ef]
private def patchWords2_1 : List Nat := [0x16a15a1560b009c08834f0, 0xfa0ea0d80b00980883507, 0x14c203a0060034c8034352d, 0xe60d40bc0b40a808407805805405003c03803002c01c01401000c9536, 0xe60cc0ac09c08c02c01c00c4537, 0x6e0bc0b403c03803402001c454e, 0xfe0d80d40ac09c08c06405805405003402c02001c01400c855b, 0x5a0b808c08007803c03402801c4d6e, 0xcc0b408808407806c04c03802c00c5576, 0xfe0da0ac09c08c06405404402c01c00c5d91, 0xa20a80800680500440403d93, 0xce0d80d40240200180143d98, 0xd40ac08c08007406405403402401455a2, 0xece03202a03803402400c3da3, 0xce07a06e04e02a0d80bc0a003c03402401c0146da4, 0xd60d805004803c03401c3da5, 0xfe0fa0da06804404035a6, 0xac0a808007806406005805405004c04403803001c01000c0088db6, 0xce0640580500200180083db7, 0xd80d00b80a80900780680500300180085db8, 0xba0aa09e0a40640580543db9, 0x9e0820a006005805435ba, 0xda0ec0cc0c00ac0a80a008003801c00c5dbb, 0xda0d40ac0a80a008006405404403803401c00c00875bc, 0xba0aa09e07605e0020bc0a008005805405003000875bd, 0xfe0da0a808408003801c00c45be, 0xe60cc0c00ac08c08003401c0084dbf, 0xfa0e60ca0c00ac0a80803dc0, 0xa602a0bc0b40ac0a807806806405805405004403803403001c01000c008a5c1, 0xe60a609e0c00b40ac0a806405805003803403001c01000c0088dd5, 0x2e02a02201a0060020d40ac0a00980940680540440407dd6, 0xd60b00a009808806804404003001c01000865e5, 0xbe0b609205a0560e00d80d409408c0500340280240100040008de6, 0xfe0fa0ca0c20d80d40ac0a009806806405405004c04403001c00c95e8, 0xd60ac0a808001c0100083df2, 0xeda03202a02603803401c01000c4df5, 0x6a05e04e0a00980880583e0e, 0xaa09e0e00d80d4094360f, 0xbe05a0b809c08c0500340280240100005e14, 0xd40b00ac0980780740540380340145615, 0xce0f00580480280240103e16, 0xba0b60d803002c0243617, 0xbe05a0b809408c05403c0340284e18, 0xce0be0620b809408405805404c03c02c0286619, 0xce0f00b809405403402c028024010561a, 0xfa06205204a0f003002c0240044e1b, 0x56e0fa0ce0ba04a0f00d80b407005803403002c028761c, 0xba0aa0f00d80c82e2a, 0xfa0520f00b40b00ac03403002c4e2e, 0xfe0f20ee0be0ba0f40c80b403403002c0280186e40]
private def patchWords2 : List Nat := patchWords2_0 ++ patchWords2_1
private def patch2 : Patch := patchWords2.map (unpackEntry 11 12)
private def chunkGoal2 : Prop :=
  ∀ (v : Nat → Bool), tree2.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch2, CheckpointKernel.validCl v e.2

private def chunkCheck2 (trace : List Nat) : Bool :=
  checkChunk 11 2047 91 768 tree2
    (CheckpointKernel.BitStream.mk 0 0 trace) patch2

theorem chunkSound2 {trace} (h : chunkCheck2 trace = true) : chunkGoal2 :=
  fun _ => checkChunk_all h

private def tree3 : Clauses := applyPatch tree2 patch2
private def patchWords3_0 : List Nat := [0xbe08e0020900580500400280104803, 0x9a00e04c0440400380283810, 0x6e02e01e00e0b00ac098080070024501c, 0xbe0ba08e0900580500100004027, 0xfc082c, 0x3a028008182e, 0x3a03602c182f, 0x1e00e02401020e0, 0x9204a0bc0b804003402838ec, 0xbc0b80500400282930, 0x1e0cc03402c0240180100044141, 0x6a05a0f00dc0cc04c0380200144956, 0x6e04a050024010295b, 0x760420300240182960, 0x1e03402c0240180140100044163, 0xd20340300280240200180140044977, 0x2e01e00e058024297c, 0x980880300200180100083981, 0x7e0b8034028024020014004000498f, 0xfa0be0b607e06a0420b80640500340280106193, 0x7e02e01e00e0242994, 0x2e01e00e03002429ca, 0xbe0b80b00a403002401000441cb, 0xfe0ee0be0ba0f40e80c405003401401000861ce, 0x7205204203402001431d4, 0x7e0d80cc0c40c00400183a08, 0x760b80b403403002c0280240180100005a6c, 0x7a0bc07c06c04c0400340300244a7a, 0xbc06c02c02802401c3287, 0xbe0d80d40b809809408c05403c0340285a92, 0xb601e00e02c0240103293, 0x5e04602c0200182a94, 0xd60d00cc0b009c08c0280240100005295, 0xb607e07a06a0420340283a99, 0x7606e0380240102aa4, 0x220bc0ac05004003402c0280004b3c, 0xa209e0bc0280242b86, 0xbc0b40ac09805003402c02801c0005392, 0xec0cc0c40c00b809008007804c040539b, 0x2e01e00e0d80980300243b9e, 0xbe02e01e00e0980580243bbb, 0xd201400c00423e1, 0x56e0fa0ba0f40c40b40980880340280045be8, 0xbc0b80ac06403402c00c00043ed, 0xbe0ba08e06e09005805001043f1, 0xbe0ba0a608e06e02601a0f40c009007806405405001c01083f5, 0xfe0de0d208206e01e0d40ac05c0340145bf6, 0x6e0520340140042c44, 0xf60c20300240182c5e, 0x6e0260bc05004003402c02802000c54aa, 0xda05002801000c00434b3, 0x3a01a0340280002ccc, 0x1e00e0b40a008801034d0, 0x3202a03803401000c34db, 0xba0260220d80bc0ac09808805003402c02801000074dc, 0xb608e09806405805034ea, 0xbe0aa09a0900380100003d2b, 0xbe0b6098064058050040018010000553e, 0x15a0aa0320221740bc0b40b00880840740600546d3f, 0x14e01200e00a0d00c80500484550, 0xee03200a0d40c40c00b40b00980940880800640540447d5d, 0xda0d0028024010000357f, 0xbe01e0163b80b806c04003c03403002c0200186d9e, 0x820b00ac03002c01835a1, 0x3e0dd1, 0xd607e0b80240142dde, 0xb60ae0b80240102de1, 0xb60b20b803801000035e3, 0xfa0be0ae0aa0e40d80d40d009408c0500480340280240100008de6, 0xda0b80b409807406c04803402c02802401801400875e7, 0x2020ba2041dec, 0xbe07a04a0f00ec0d80b805803402855f4, 0xda04e02a0260f80d00bc0a005003803403001000475f5, 0xb00980880500400380280100004e14, 0x760660ec0cc0c0040361b, 0x9e0ec0d00cc0c00b808c07005c048024014662d, 0xd20d803403002c0240200180140085630, 0x1e0b40b00980880840340300084e33, 0xba07a06e0bc0880340283e37, 0xd80d00ac09808c08806405805004802c00c6638, 0xfe0d60d8018010008363d, 0x14c20f601e0160d80b803402c0240185640, 0xaa01e0160d80bc0b40b00980880840780680500400347e4d, 0xbe0d80b809809408c08805805402c0280246657, 0x7a05a0b4084034004365a, 0x36024165e, 0x7606e0d80d00b00980880680380280105e70, 0x6e05e164154144054368b, 0x12c603a0320260032dc03402c0284e94, 0xda06a0bc0b00ac09808804003402c02801c00c0007696, 0xee0d605c05001c0103699, 0x2601e03402c014008369a, 0xc005004c04001000c0003e9b, 0x7604e09809008806c05802c0284e9f, 0xb80a40240140102ea4, 0xfe0fa0e60e20ca0c20be0b60920ec0d40cc0ac08c0847ea9, 0xbe0b608203002401836be, 0xfe0be0920cc0c408c0803ebf, 0xfe0de0d60d00280100003ec0, 0x7c0640300280240200143ec1, 0xcc0a409408406c05c04c02c01c00c56c2, 0xfa0f20d20c40340280043ed4, 0xbe09e08204e0a009405805446d5, 0xfe0fa0da0ec02c0280003ed6, 0x15615c1480b009c0900883ed7, 0x760660ec0cc0c003002401846d8, 0xbc07c0740700340300243ed9, 0xb60a60ec0cc0c008036dc, 0xfe0be09606a0f40d00c007407005c03401466de, 0x2020be0960d00c007005c04846e0, 0xda0be08e03a0f80b805805003402856e1, 0xca0c20ba0ae0aa0d80bc09407003c03402866e2, 0xd602a01200e0f80cc0c40c00300240180140046ee3, 0xce0be0ba07403403002401846e4, 0xce0d402402001801436e5, 0xd20520c40c00340240200140044ee6, 0x7e0420d80d401801436e7, 0x7e05207403401400436e8, 0x9a00e00a0ec0d80d40cc0ac02c0180145ee9, 0xbe0960d00c005004036ea]
private def patchWords3_1 : List Nat := [0x6a05a0f00dc0cc03802001446eb, 0xfe0f00ec07006c05804c3eec, 0xfe07a06e0f00c407004c3eed, 0xbe0760d80d40b809808c04c0400180145eee, 0xbe0ae0960dc0d00c836ef, 0xec0cc0c00bc07c0340300240184ef0, 0xfe0ba02e01200e0d009809008c06c05004c66f1, 0x760660d80d00c80c00b807c0400340240200180140047ef2, 0xbe09a0cc0c004c04036f3, 0xee0f80d00cc0c00b80500400240200145ef4, 0xfa0da0c403402800436f5, 0xfa0ea0d803001800836f6, 0xb20a20960e80d00c036f7, 0xe60c20c803401c00836f8, 0xfe0f20d607a0d00c005004046f9, 0x7a0760ec0cc0c007c0300240184efa, 0xba09a0f803c03402836fb, 0xbe04a1681500e80d00a804c0444efc, 0xba09a0340280042efd, 0x15a14e02a00e0bc0b40a83efe, 0x16a02a01e00e07807005c04c46ff, 0xd60be09a04c0400340240140044f00, 0x5a04e0420740340300240200140045701, 0x5a04e0e80d00c004003c0340204f02, 0x16a02a01e00e09c08c05c04c4703, 0x9a08207403c0342f04, 0xaa0960980300180083705, 0x6a0740440340140080043f06, 0xfe0d60be09a0b40340140044707, 0xa80a409007c0740680640340300240180140046f08, 0x17016c14c08c08408007c07006c0585709, 0x5e0420240180142f0a, 0x74064054034024018014004470b, 0x7e02e02a01e00e024370c, 0x15e02e02a01e00206c068040470d, 0x16814006c0680500440403f0e, 0x9e09a080068044040370f, 0x9a0860241f10, 0xd607202e01200e0f80c40bc07c06c0500240180140047f11, 0x7406003c0340200140083f12, 0xbe0b40840340140080043f13, 0x9a08e07403c0342f14, 0xfe0e00d80200180140083f15, 0xf20ea0c00380200003716, 0x1200e15c0dc0d00cc05c05004c4f17, 0x14c20fe0fa0da01e0ec03c03402c0180005f18, 0xf60c20d80240180143719, 0xfe0ba07e0740340280180140044f1a, 0xba0ae0c80c4008004371b, 0xd607606e0780400240143f1c, 0x2820f40b4034271d, 0xfe0be0d80980500480400180144f1e, 0xc20c4034024014004371f, 0xf00d80c80bc07c0680280244720, 0xbe00e0f80f00d40c407006c0580500240200180140047f21, 0xa602e01e01214c0dc0d00c809c09008c06c04c6f22, 0xbe0f80d40d00c00240143f23, 0x760720f80d00c00503724, 0xba0b607006c0582f25, 0x9408406c04c0400340240140044f26, 0xd601200e0f80d00c00b80b407006c05804c0240180140048727, 0x7205207c03c0340203728, 0xfa0f607006c0582f29, 0xba0b60f00ec0cc0bc07c06c068020018008672a, 0x760720ec0cc0c007c0243f2b, 0x7a06e074034008004372c, 0x7204207c03c0380340280200144f2d, 0x9a0b408407805c04c0340280044f2e, 0x7606e07c024272f, 0x8e09807c0740700580500480340280245f30, 0x15e02e01e0020ac08006c0404731, 0xb408407c07403c0340140080044f32, 0x7a06e04e00e07c0240200044733, 0xc607a04e08c08007c06c0580400340280240200147734, 0xee0de0c40240140043735, 0xfe0ce07a06e0d80580340140044f36, 0xa20920b007005c04c0280240044f37, 0x7a0bc0b407c0340243738, 0x15203202e01200e0b00ac08c4739, 0xfe0e20ce04e0d80580503f3a, 0xbe08e0d80d0058050373b, 0x6604e07c03c0340280203f3c, 0xb20820f40d4034014373d, 0xfe0d60d00ac0a808005c0500484f3e, 0xbe0920b4034014004373f, 0xe00d40380340200180143f40, 0x820f40e40d40940340240144741, 0x9a00e00a0bc2742, 0x5a05605207803c03802c02801c4f43, 0xfa0ba07a05a0d80c80b40340284f44, 0xba0aa0bc07006c0480443f45, 0xba0b60bc07006c2f46, 0x6a05e0d80d40980943747, 0xc20ae0320020d80d40bc0b409809403c0346748, 0x1e0d80d40b40980940840340144f49, 0xee0de0a40940842f4a, 0xba0ae0f40c80c42f4b, 0xfa08e05e03a0c40bc0b80a406c04c02c02800c6f4c, 0x7e05e0420a4098094374d, 0x3a02a02c01c00c2f4e, 0xf40dc0c803802801c0083f4f, 0xf40c80c40bc06c03802c3f50, 0x3a02e0281f51, 0xbe07e0420d40cc0c40c009008801400c5f52, 0x7e04e0980900882f53, 0x3602a0160382754, 0xbe04a0b809005003802c0280104f55, 0x17603601a0ac09809006c0580504f56, 0x2600e0b40a00882f57, 0x20a0d20ec0d80ac0a00983f58, 0x1a09c0900880800100083f59, 0x2a01a00a0d40cc0c40043f5a, 0xbe0b608206a0980640583f5b, 0x3a01200a006275c, 0xda0be03a0120b80580500340284f5d, 0xbe0ba0ae09e08e0d40cc0c406c05804c5f5e, 0x4a0500400380280100003f5f, 0xda0be09200c0042f60, 0xda05203402c02000c0043f61, 0xda03a0280200100043762]
private def patchWords3_2 : List Nat := [0xda0d203802800c0043763, 0x7a07207c0340282f64]
private def patchWords3 : List Nat := patchWords3_0 ++ patchWords3_1 ++ patchWords3_2
private def patch3 : Patch := patchWords3.map (unpackEntry 11 12)
private def chunkGoal3 : Prop :=
  ∀ (v : Nat → Bool), tree3.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch3, CheckpointKernel.validCl v e.2

private def chunkCheck3 (trace : List Nat) : Bool :=
  checkChunk 11 2047 91 768 tree3
    (CheckpointKernel.BitStream.mk 0 0 trace) patch3

theorem chunkSound3 {trace} (h : chunkCheck3 trace = true) : chunkGoal3 :=
  fun _ => checkChunk_all h

private def tree4 : Clauses := applyPatch tree3 patch3
private def patchWords4_0 : List Nat := [0xda0041006, 0x3a02e100d, 0xaa05616c1680ec0d40cc09808807c07006c04c01400c7815, 0xde0d208206e01e0d40ac05c034014502c, 0xd60c210a0, 0xda0c210a1, 0xd20c610a5, 0xda0c610a6, 0xce0ca10aa, 0x2a00e0ac0a009802c30ab, 0xd60ca10ac, 0xd20ce10b0, 0xda0ce10b1, 0x2a00e03001000428b5, 0xd60d210b6, 0xf40c403401400800430c8, 0x3202a03401000428cb, 0x4e04a02802420cf, 0xbe07a04a0b802c02830d5, 0xfa0b20ae0960c00a808808440d8, 0xd60be09618db, 0xb20ae0960c80c008808438dc, 0xec0cc0ac09408c08005404c40de, 0xbe04a0b809403802c02801440df, 0xd809809408805805404838e3, 0xe20ce0d006405805030e4, 0xd809809409005805405038e5, 0xe40d806405805405030e7, 0xd60c809008808028e9, 0xd60c005004804028ea, 0x4207c07802401c28eb, 0xfa0b601a0160120060020d40c40b809407805805405004c80ee, 0xca09408c05404c28f1, 0xd209408c08420f2, 0xe00d806005805404830f3, 0xbe00a0060020d802801c38f5, 0xe60de06609c07c28f6, 0xd60d805805004828fa, 0xda0d60be01e00e0f80e80cc0c009c07c07405c04c02c02401801400898fb, 0xda0be08e06e0520b809403803401c01458fc, 0x7a04a07c02c02828fe, 0x7a07c06803402c028312f, 0x8a20bc0b40342137, 0x3a00e0041938, 0x5204e034020213a, 0xda05204003402c020313d, 0xbe08e0d8094058054313e, 0x5604203001c2140, 0x5e0560ec0e80c00403141, 0x5204602c0202142, 0x9609208e0bc02c0203145, 0x9a08e0bc0340282946, 0x7604207c0300242947, 0x9608a0bc02c0282948, 0x960920bc03002c2949, 0x7c07802402001c294a, 0xfa0da0420d40cc05404c034030024014594b, 0xbe06e05202a0d803803402c01c01400c594c, 0x5604a02c028214d, 0xd60500480402150, 0x5a04603801c2151, 0xe60660d00cc0c009c07c05c0340240200146152, 0xbe06e0d802c02402001801400c4953, 0xbe07a0720b80340283154, 0xea0da0860b809809005003803402c01c5955, 0x5605203002c215a, 0xda04c044040215c, 0xbe0920d40cc0c4295e, 0xce098090088215f, 0x5206c03402c02402001400c4162, 0x5a04e0340282164, 0xbe0ba06e05209404c0400340144965, 0x5a04203401c2167, 0xbe04a0b809408c05404c02c0284969, 0xbe00a0060020d806c01c396a, 0xbe0960b805004002c028396b, 0x6a06207c03001c296c, 0xda0be0960520120a409c03402c01c516d, 0xbe06e0560f40b403803401c014496f, 0xbe0d409405805405004c0484170, 0xce0d80580500482971, 0xbe07a05a0b80340283172, 0x4e07c0740340280203173, 0x5a0d80b80b403403002c02802402001c0186175, 0x560520ac0a008006c03002401c4976, 0x2601e00e0340142977, 0xee0da0860b80ac09809005003803402c01c0086978, 0xbe02c02802402001801400c4179, 0xbe06e04e0b809c09005c050034028020597b, 0xee0da0ae07e0b809c09809005003803402c01c008717e, 0xbe00606c02c02402001801400c4982, 0x7a0460bc03402c2983, 0xbc0b80381984, 0xe20d205a0dc0d40cc06c05404c02c0280206185, 0xe60e20ca0c60020d40d00b809408c08005c0500400380240200149186, 0x4e07c03402c0280240203989, 0xba09a0bc034028298b, 0x4207c03403002802401c398c, 0xce0be09605e0e405404c04403401c518d, 0x7c06803402c028024318e, 0xbe0ba05209406c04003803402c0280200180146991, 0xce0d80980900882995, 0xee0da0d606805003802801c01049c7, 0xee0be0ba0f40e80c405003401401000859ce, 0xda0960520d409008808004803803402c02001469d2, 0xba08a0bc02c02829d3, 0xbe09605605003002c02801c41d6, 0xd20d405404c04429d8, 0xce0b60660dc0bc07c07407005c04c03459d9, 0xd20d407004c04403402001441db, 0xbe0960b804c04003402802401c01401059dd, 0xe06806405805002401039fe, 0x7c07005c03001c2a0a, 0x7c07405c03401c2a0b, 0x7c07805c03801c2a0c, 0x7c06c06002c0202a0d, 0x7c0740600340202a0e, 0x7c0780600380202a0f, 0x7c0680640280242a10, 0x7c0700640300242a11]
private def patchWords4_1 : List Nat := [0x7c0780640380242a12, 0x7c06c06802c0282a13, 0x7c0740680340282a14, 0x7c07006c03002c2a15, 0xbc0b009c03001c2a42, 0xbc0b409c03401c2a43, 0xbc0b809c03801c2a44, 0xbc0ac0a002c0202a45, 0xbc0b40a00340202a46, 0xbc0a80a40280242a47, 0xbc0b00a40300242a48, 0xbc0ac0a802c0282a49, 0xbc0b40a80340282a4a, 0xbc0b00ac03002c2a4b, 0xd605605003002c02801c3a78, 0x6a05e04207c03002401c3a7f, 0xbe0aa09e02600e0f80d40cc0b44a80, 0xbe0ba06e05003403002c02401801400c5a82, 0xba06a0bc06c03402c0280204285, 0xbe06a0560b805003803001c0104a89, 0x7e0f80381a8a, 0xe20ce0280240102a8b, 0xbe0d409405405004c044010428d, 0xbe0d80d40b809809408c0540340285292, 0xe0d809809008c08805804c4298, 0xda0be0ba04203402c0280240144a9a, 0xda08c08404c0442a9b, 0xce0d80d00600580480280240104a9c, 0xfa0be0a608e0d80d409407006c04c034014629d, 0x6207c07003002401c329e, 0x720620f80d00c007c03402842a1, 0xba0b60bc03002c2aa3, 0xf80dc07805003801c01000c432c, 0xda07e05a03803401c3333, 0xda0ba0520bc06c03402c02801c00c5336, 0xee0da0ae0f40e80b809c09809005004c03803402c01c0088339, 0xda0be0f80d00b80803386, 0x6e06607c03401c2b87, 0xbe09606e05605003803401c4388, 0xbe0a208e07a0e80c8028008439c, 0x15602e02a0160020ec0e80c043a3, 0xde0f80d40380240200143ba7, 0xda09e0960ec0ac0a003801c00c4bb9, 0xba0520bc0b40340300283bc8, 0xb60bc06c06003002401c3bc9, 0xba06a0bc07403402c0280200184bca, 0xda0d409408c0842bcd, 0x4e04a0740340282bcf, 0xbe04e0f40b405003403002401801453d2, 0xbe08e0b806c06003402401c0104bd9, 0x5e0420e40d80d405403401c43dc, 0x5a04e05c03401c2bdd, 0x5e05605202207c07403402c43de, 0xbe0ba04e0f405003403002401c01453e4, 0xfa0f604e05805003002c00c43e5, 0xce04e0e40d805805033e9, 0xbe08e06e0560b805003803401c00c53eb, 0xce04e00603402802433ec, 0x160120d409409005405004c0444bf3, 0xcde02e00a1bf5, 0x5a05605207803802c02801c43f6, 0xd605604e0d805003402c02843f7, 0x4e03a00a0060ec0d806c03402c4bf8, 0xbc0b403402802001c33fa, 0x9a0bc0b804c0400340283c01, 0xce0560d805803002c0283c07, 0xf80cc0b809408c0803408, 0xbc09c07c05c01c2c33, 0xbc0a007c0600202c37, 0xbc0a407c0640242c3b, 0xbc0a807c0680282c3e, 0xbc0ac07c06c02c2c40, 0xbc0b007c0700302c41, 0xbc0b407c0740342c42, 0xbc0b807c0780382c43, 0x9208e0340202448, 0xe80e40c407c07803802001c444e, 0xe20be07e04e0120f40d40c80b80980900500340087455, 0xa60cc06c06405803402c02401c0180085c67, 0x7207c0600380340203478, 0x3ba2820760720b8090347f, 0x4e04a06c02c0282ca0, 0xf80cc0b809003801401000c44a6, 0xba0ae0f40c40b409434a8, 0x5604206c03002c2cb2, 0x10d70d80181cb3, 0xba0ae0920bc0a80340043cb5, 0xda0060bc06c05003402c02801c01000c5cb6, 0xba0ae09e06e07c07806405003801c0105cb8, 0x5607c07406c03402c02801c44bb, 0xda06e0d407805404c03801c00c4cbd, 0x5607c06c03002c02834be, 0x5604e0420340300240203cc4, 0xee0be08e07205a0560d80b806c05003403002c02801c7cc5, 0xd606e05604024cb, 0x160061540f40e80c40b809809409007805805405074cf, 0x5a0cc0c40c003803402801c44d1, 0xd80980940900180140103cd5, 0xda0be06e04e0160120060d00b809409005805405003402884d6, 0x6604207c03401c2cd7, 0xda0aa0bc0ac02c02001c01400c4cda, 0xbc03803403002c02802001c44fd, 0xe60d40bc0b40a808407805805405003803002c01c01401000c8d36, 0xda1400f80b009808807806c0680500440406541, 0x2020da0ba0ae0c82d48, 0x6e0bc0b403803402001c3d4e, 0xd80d40ac09c08c06405805405003402c02001c01400c7d5b, 0x5a0b808c08007803402801c456e, 0x10d60ba02a00e0bc03403002001c0045588, 0xda0ac09c08c06405404402c01c00c5591, 0xbe01e0163b80b806c04003403002c020018659e, 0xce07a06e04e02a0d80bc0a003402401c01465a4, 0xd60d805004803401c35a5, 0xfa0da0680440402da6, 0xda0560520ec04c03001c3dbc, 0x5207006c03002c00c35bd, 0xda0a808408003801c00c3dbe, 0xca0c20ba0ae0aa0d80bc0940700340285dd1, 0xfa0f20e60e20ca0c60c23dd4, 0x3803403002c02802001800c0080040005dd8]
private def patchWords4_2 : List Nat := [0x3803403002802401c0180100080040005dd9, 0x3803403002802402001c0100080040005dda, 0x3803403002c02402001c0180080040005ddb, 0x3803403002c02802001c0180080040005ddc, 0x3803403002c02402001801400c0040005ddd, 0x3803403002c02802402001c0100040005ddf, 0x3803403002c02402001c0180100080005de0, 0x3803403002c0280240200180140080005de2, 0xda08e0f809407c07406c06805805403803401c01400c7de4, 0x6604e07c0340202de7, 0xfa0ca0c20d80d40ac0a009806806405405004c04403001c00c8de8, 0xbe20015e9, 0x7a07c05c03403001c35f5, 0x3603202acd42604, 0x7e2f81605, 0x2fa07a2fc1e08, 0x7e4701610, 0xbe05a0b809408c0540340284618, 0xce0be0620b809408405805404c02c0285e19, 0xbe568161d, 0xad40301634, 0xd60d80b009c07c07005c04c4636, 0x7a07c06003402c0203639, 0xe20da0be07e0f40d40c80b809005805004c0480340087e3a, 0xee0620e80c407c07406803401c4e3c, 0xd60d80180100082e3d, 0xaeeaf00201e41, 0xcd0024164e, 0xcd203a164f, 0xcd2cd40381e50, 0x5e0560e80d00c005003001c4658, 0x9e0960ec0e80d00c00bc03001c4e59, 0x5605c05003803403001c0100084e5b, 0xda0e80e407c06804403401c465c, 0xda0be0960ec0e0064058050010008565d, 0xecc038165f, 0x14ca032166b, 0xee2026166c, 0x2201e00e024266d, 0x12c72d00380340300140003e6e, 0x3203402400c0042e6f, 0x10c80081671, 0x10fb0fc0081e87, 0x12c4004168c, 0xd60ce0be0d80d007403403002401801400c6693, 0x14c002016a0, 0x14cb4cc0301ea6, 0x16bc00016a7, 0xfa0e60e20ca0c20be0b60920ec0d40cc0ac08c08476a9, 0xbe0920cc0c408c08036bf, 0xde0d60d002801000036c0, 0xfa0da0ec02c02800036c3, 0xbe09606a0f40d00c007407005c0340145ed6, 0x720560e80d00c007c03803402001456d8, 0xf20d607a0d00c00500403ede, 0xce0b60bc07c07005c04c02c0280200005ee2, 0xe20da0b607e04a0d40b80ac09809409005805004c03802c01c8ee3, 0x6a0620c80c004c04003803001400c0045ee4, 0xae0a609c03401c00836e6, 0xf00ec07006c05804c36ec, 0x7a06e0f00c407004c36ed, 0xba09a0f80340282ef0, 0xba02e01200e0d009809008c06c05004c5ef1, 0x5a04e0e80d00c004003402046f2, 0xee0ae0f40b809c09403803401c00856f5, 0x9a08207403426f9, 0xee0e603401c0082efa, 0xd60be09a0b40340140043efb, 0xf20ca0be08e01e0d00c007c07407005c0340240200147f00, 0x9a08e0740342702, 0xe00d80200180140083704, 0x740600340200140083707, 0xee0be0960520b80a409c09803402c01c0086711, 0xba07e0740340280180140044712, 0xbe0d80980500480400180144714, 0x7205207c0340202f15, 0x14c20fa0da01e0ec03402c0180004f18, 0xce07a06e0d8058034014004471a, 0x660420b809c03803401c3f1b, 0xe20ce04e0d8058050371e, 0xf20ca08e06601e0ec0d00cc0c007c07006c05c0340240200148f20, 0xee0c60b809c0902f21, 0x6604e07c0340280203723, 0x1660260dc09c05c2f27, 0x7204207c0380340280200144728, 0xda02601e0ec0e02f2a, 0x7a06e0340080042f2c, 0xd60d00ac0a808005c050048472d, 0x1660260c80880482f30, 0x3a0320081f32, 0x320120f80e00d40083733, 0xc20ae0320020d80d40bc0b40980940345f36, 0xed20b603201e016024373a, 0xca0b60b201e01600e0d80b807c07405c0240206f3c, 0xe60ca06e06201e0160d00a409c09809007c07404c03402c00c8f3e, 0x2020b60b206e06a01e01600e0d80d00c80b808c07405c04c0480240209f43, 0x6e05609c0900882f48, 0xbe08e08209406405805403401c0085751, 0xba0ae02a0dc0d00c80900340044f5d, 0xe80dc0d00c80c00900880240180145760, 0x3201203402400c2f61, 0x520bc0380340300280203f62, 0xc60be09a05203202a0260d80d40d00c80940146f63, 0x3202601e0082765, 0xbe0f80cc05805004803800c4766, 0x7a0bc07c07006c0380343f67, 0xbc05003803403002c0280100004f68, 0xaa0bc07c0700380303769, 0xaa0a203001c00c2f6a, 0x5605203602a0262f6b, 0xee0ca0760d40cc07805403800c4f6c, 0x9e0e80d00c00a8098090064058050576d, 0xda07605a03801c2f6e, 0x20a0f0070030276f, 0xda0be0920d42770, 0x7a0bc0380340280080043f71, 0xbc0700380340300283772, 0xbc07c07403803403002c3f73, 0xf20d20740600542f74, 0x2020f80d00900380103775]
private def patchWords4_3 : List Nat := [0x7605207c03002c2f76, 0x2e00a0340300100043777, 0x2060f40740342778, 0x2e0260120f40c40340043f79, 0x6a04a03801400c2f7a, 0xbe09601a0ec0e80c00900100084f7b, 0x14c202b4c808c08004c0400340004f7c, 0x9e0960e80d00c0090377d, 0xba0bc09c03403001c377e, 0xf20d2072052277f, 0xba0520f80cc0b407c03803400c4f80, 0xea0da03801c00c2f81, 0xfa0be0ba0aa0d80d40940700340300145f82, 0xda0ec0d407805404c03802c01c00c5783, 0x15602a0160120020e80d00c04784, 0xda0be0a60960ec0e003401c0084f85, 0xbe0a608e0f40e00c80b43f86, 0xda0ba09e09a03801c00c3f87, 0x6a04a0a009809407c05803001c4f88, 0x16a14e0a00980882f89, 0x8e02e0060ec0e80cc0c408406c06804c044678a, 0xb608e0720a4098094064058478b, 0x6605e0ac0a009807c05803401c4f8c, 0xba0ae09e02a034004378d, 0xaa0b809403802001400c3f8e, 0xbc0ac0a80a006c03001c3f8f, 0x6e04a0380240142f90, 0xee0e80c40340280240043f91, 0xa40940240180140043792, 0xee0d40b40940340240143f93, 0xfa0da0720e80d00a009809406804003801c6794, 0xba0e80d00c80c00900803f95, 0x2020ee0da0d60ae0cc0b409c08c0880340086796, 0x2020ee0ae0cc0b409c09408c0880640580500340240140088797, 0xda0a203201e01200e0020e80d00cc0c009c09008c0680508798, 0xda0d603202a01e0120020e80b009c07005c6799, 0xb20a202a01e00e0e80d009c08c06805c5f9a, 0xf60e6076066279b, 0xe60de06609c07c01c379c, 0x2a00e0f40e00c8034379d, 0x760660361f9e, 0x6604e0f40e00c8074379f, 0xd80d00c809c07c05c04c01c00c4fa0, 0x3601e17a1, 0x2601e0ec0e00c000037a2, 0xce0d80b009c07c07005c04c47a3, 0x6e0460b809c09005037a4, 0x1e0020b809408c03802401047a5, 0x720ec0cc0c007c03402802402001457a6, 0x520b80a009408c0780543fa7]
private def patchWords4 : List Nat := patchWords4_0 ++ patchWords4_1 ++ patchWords4_2 ++ patchWords4_3
private def patch4 : Patch := patchWords4.map (unpackEntry 11 12)
private def chunkGoal4 : Prop :=
  ∀ (v : Nat → Bool), tree4.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch4, CheckpointKernel.validCl v e.2

private def chunkCheck4 (trace : List Nat) : Bool :=
  checkChunk 11 2047 91 768 tree4
    (CheckpointKernel.BitStream.mk 0 0 trace) patch4

theorem chunkSound4 {trace} (h : chunkCheck4 trace = true) : chunkGoal4 :=
  fun _ => checkChunk_all h

private def tree5 : Clauses := applyPatch tree4 patch4
private def patchWords5_0 : List Nat := [0xda01c1015, 0xda0ec102c, 0xda03a10d4, 0xd609008808020e9, 0x16c203603018ec, 0xda0b808c07400c28ee, 0xfa0ee0be07a0b803002c02840f7, 0x6205e0f40e80c407430fb, 0xda07e07a03420fc, 0x520f40d40b409407c03002c40fd, 0x1500f40e80c40b8098090078058050511c, 0x5e0560ec0e80c02941, 0x14fe0720520340202943, 0xba0a20e80e40c40bc03403001c00c5145, 0xa209e0e80e40c403001c00c414b, 0xbe0ae09601c0100083155, 0xf80e40d40cc078054034020008495c, 0x6604e074034020008316d, 0x6604e0340200082978, 0x2022040f8197e, 0x9603a0a808c04c01c00c398d, 0x3a02202c01c0082a36, 0xd60560ec0e80c007003001c0084a80, 0xda07e05a0402284, 0x7206a0b80940380143299, 0xfa0da0be08e0840300200180084a9a, 0x820f80e40dc0d00b80903a9b, 0x720560f80d00c00783303, 0x9a08203401c231d, 0x1520120d40940542b36, 0x6205e0e40c40a40843339, 0xb2092094034020014334a, 0x320020b809408c00c0083b7f, 0x1641580b00a40980940903b95, 0x2020da0ba0740342b9b, 0xfa0ee07a06e239c, 0xd60560ec0e80d00c003001c0084b9f, 0xb80a40980940840640543ba8, 0x7a06e0b409c09408403401c43b9, 0xda0760720e807803802800043ba, 0xba0bc07403402c0280240200184bca, 0x1e0060020b809400c33d0, 0xa609e0ec0e00c02bd3, 0xb20aa0b8038020014342c, 0xb809002401c0100003467, 0x3b627e0760720b80900783c7f, 0x6604e0f40c803400834ae, 0xae09e0e40d40c40a434b4, 0x14e01a01200e00a09809008844d2, 0x2e02200e0060bc0a403400844da, 0xa208601a0160f40e80d40cc09809409008c06805805003803001c00c9ce1, 0xb80b40a40a009408c0380340140105527, 0xee0d601c0100082d2a, 0x7c05c03803403001c352e, 0x3a02201c008252f, 0xda07e0520d4257f, 0xda0a20960bc0b007005c04c0380340200180146dbb, 0xa609e08e09806c0600583dbe, 0x9e08609806c06005835e4, 0x2200e0060f80e40d00383e67, 0x2e00a0060b809001c3700, 0xee0d60f403401c008372a, 0x3a01e0081f52, 0x3202a0980900880340103f83, 0x9e082098064058054378b, 0xde0e80d40d00b80a40980940580380145f94, 0x7a05a0f40e80c42f98, 0xbe0b808003801000c0003f99, 0x20f40b409c09408803400847a5, 0x560520ac0a808007806c03801c4fa9, 0xbe0d80b80a80a409409008c08406005404803403002801c01000c97aa, 0xfa0260dc0a80a409409008c08408005403403001c01000887ab, 0xde0e80d00a80a40900803fac, 0x5204e0e00d80d40a808408005403803401c67ad, 0x5a08c08408004c03803401c47ae, 0xea0be0960d009003801000847af, 0x960a808c08002c02801000c0004fb0, 0xae09204203a0a808c05404c01c00c57b1, 0x9203a0bc0a80282fb2, 0xce0d406406005805437b3, 0x5604a03a03227b4, 0x10ca03202e01203801c37b5, 0xaa0a208c07005c04c37b6, 0xa009407006c0580380340200144fb7, 0xbe0aa09601c01000837b8, 0x720560e80d00c02fbb, 0xe60de0cc02c00c00037bd, 0xbe0a208e0e80e40d00a43fbe, 0xde0d80d40a40a00980943fc1, 0x6607c07803802001c37c2, 0x5605204e0ec0e00c006c03401c4fc3, 0xf20ea0b809403801437c4, 0x16e15a15602e0261440f40e80c40b80b00a409008477c5, 0x7a06e0b408803400837c8, 0xbe2800b80780640380243fcb, 0x760520ec0cc0ac08c37cc, 0x16c0ec0e80cc0ac0a808c06005804857cd, 0x2a01e0b80a409403837ce, 0x6e06607403401c00837cf, 0xbe0aa08e0980200180083fd0, 0x6605e0560ec0e80c037d1, 0x5607405c03401c00837d2, 0x560ec0e80c007403401c00847d3, 0x320160380340082fd4, 0xbe08e07a00e0b80a409809006405003400867d8, 0xd20520d407003402c02001447d9, 0x7a04e0f40e80c40a409809007c06403402c0206fdd, 0x2200e0060b80a40900383fde, 0xde0d60f40e80a80a409003402000857e1]
private def patchWords5 : List Nat := patchWords5_0
private def patch5 : Patch := patchWords5.map (unpackEntry 11 12)
private def chunkGoal5 : Prop :=
  ∀ (v : Nat → Bool), tree5.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch5, CheckpointKernel.validCl v e.2

private def chunkCheck5 (trace : List Nat) : Bool :=
  checkChunk 11 2047 91 768 tree5
    (CheckpointKernel.BitStream.mk 0 0 trace) patch5

theorem chunkSound5 {trace} (h : chunkCheck5 trace = true) : chunkGoal5 :=
  fun _ => checkChunk_all h

private def tree6 : Clauses := applyPatch tree5 patch5
private def patchWords6_0 : List Nat := [0xda0806, 0xfa0be08e08202600e0f40300280185015, 0xfa0b807805404c04003803002c028018582c, 0xfa0f20e60e20ca02e01e07c074486c, 0x9608a07c06c02c287e, 0xaa06a0bc04401c0103086, 0x5600e0b807804003802c02801848a1, 0x320b809809007805004804003801850a6, 0x3201e01600e03828b1, 0xfa0b807804003803002c02801800c50bd, 0x5204e04a03402828be, 0x4e01e0b802c02801830bf, 0x3201600e0b809003830ca, 0xbe0b808c07805404c04038d2, 0x8e00e0b807804003802c02801848d4, 0x1601200e0f40d40d00c40b809809409008c07805004c78d9, 0xbe0d40cc09405805404c38da, 0x14e0d601a01200e00a30dd, 0x9809408805805404830e3, 0x9809409005805405030e5, 0x9a0020f40e80dc0d40b409403402850e6, 0xe406405805405028e7, 0xfa0e60e20be08e06606205205404c04003402c02001478ee, 0xe006005805404828f3, 0xbe00a00600202801c30f5, 0xd605805004820fa, 0xb807805805403801801438fc, 0x4e0b803803402c02801800c411c, 0x16a0ba0b616c1580ac0a03931, 0x4e00e0b807803802c02801c0184936, 0x14201a0160020d40580543939, 0xb60b20c00a808808003001c413b, 0x2201e00e193d, 0xbe08e094058054293e, 0x3a01e1148, 0xbe06e05202a03803402c01c01400c514c, 0xe606602e01e0f40d00cc09c07c05c0205952, 0xbe06e02c02402001801400c4153, 0xbe01a01200e00a05805004c0484959, 0xbe00a00600206c01c316a, 0xce0580500482171, 0xe20f40cc0b80a80a409409008c08408006005805404803803000c9175, 0xe20ae09e0cc0a809409008c08006005805404803002c00c817a, 0xbe09407405403803401400c417d, 0xd20c80700600580483180, 0x1561521580f00ec2987, 0x1560be0a20920561581500f005004c0440406188, 0xbe0ba0b61990, 0xb80800380100002993, 0xba0720d00b009807c06c06802801c5195, 0xbe0820f40e40d403402401441c7, 0x56a2020ba0d409407006c05803402c01459cc, 0xfa0a615814c09c08c08406c05c05804c04461cd, 0x4a07806403802401431ce, 0x1e0160120e80d40d00b809c09408c06805805405071d2, 0xfa0e80cc0c008c08408002c02800051dc, 0x6a02e0060bc06403031dd, 0x2e0b808003801000031e2, 0x420e40d40b809c03803403001c4a08, 0xfa0920cc0a808c05403403002c00c5244, 0xd00c80180100082a61, 0xe00c80200180082a63, 0xf00c80300180082a64, 0xfa0f20e20c60f40d00cc0b40a809408c08005805404803400c8a6c, 0xe00d40200180142a70, 0xe40d40240180142a71, 0xec0e002c0200182a75, 0xf00e40300240182a76, 0xf00ec03002c0182a77, 0xce02e01e0e80bc04c02001800c4a7a, 0x1561580ec0d006c0580503a7d, 0x14e00e0980582281, 0xe20ce0d00a80a40903284, 0xbe08e0d00c82288, 0x1a00e0061540d405805404c0444a8e, 0x1561520fa0ba1581480ec0b40980340285a90, 0xfa0be0ba0520d408805802c0180145297, 0xe09809008c08805804c3a98, 0x2a0dc0b80a409c09408c0384299, 0xe20ba0ae0dc0cc0b40a809408c08408005805404803803002c00c929a, 0xce0d0060058048028024010429c, 0xfa0be0a608e0d409407006c04c0340145a9d, 0xfa0c20be09608e0d002802401c010529f, 0xfa0ce09205e02a0f00b40a80a006c06805805004003803403002c01c9aa1, 0x860a806c06801c0100083ad9, 0x7607207803801000032e2, 0x6a04e0e00580542ae6, 0x16a02a0d40940542aef, 0xd00c80580500482af1, 0xe00c80600580482af3, 0xf00c80700580482af4, 0xe40d00640580502afc, 0xe00d40600580542b00, 0xe40d40640580542b01, 0xec0e006c0600582b05, 0xf00e40700640582b06, 0xf00ec07006c0582b07, 0x3a0060ec06c0582b2d, 0xce06a05603403001c00c3b33, 0x160ec0d006c0580500183b3c, 0xd00c80980900882b55, 0xe00c80a00980882b57, 0xf00c80b00980882b58, 0xe40d00a40980902b60, 0xe00d40a00980942b64, 0xe40d40a40980942b65, 0xec0e00ac0a00982b69, 0xf00e40b00a40982b6a, 0xf00ec0b00ac0982b6b, 0x1400ec0d00c00b409408406c0500405386, 0xce0be0ae0960640580543b92, 0xbe09a0660a809406804403401c0085394, 0x660420d409809403401c3b96, 0x27e0b809408c05404c3397, 0x28215a01a0f40b42b9b, 0xaa02e0bc010239d, 0x7e07a0d009408c08808405404c4ba5, 0x1a00607805c04c00c33aa, 0x160b40a80880840340043bb0, 0x1581501480d00c82bb3]
private def patchWords6_1 : List Nat := [0x1601581480e00c82bb5, 0x1701581480f00c82bb6, 0x5e01a01600e0b40a809408808406c05805004c03473b7, 0x2020f807803823ba, 0x1641581500e40d02bbe, 0x2a0dc0c80b80a409c09403843bf, 0x1601581540e00d42bc1, 0x1641581540e40d42bc2, 0x16c1601580ec0e02bc5, 0x17016c1580f00ec2bc7, 0xbe00e0f80cc09408c05804c43cd, 0x5201e01600e0f80380340300084bd0, 0xbe07a00e0b803002c02801c43d8, 0x14602201a0060ec0e00d40c843e6, 0x7a06e05e0520b40940843bed, 0x3202e00a01023f5, 0x7c07403403002802001c3c18, 0xde02e02601a01600e0e80e40d009408c07006c06405805404c01c9422, 0x14e0be08a02601a00e0ec0e40d00c408c08406c05804c0408427, 0x2e01600214c09408c06c05404c040542d, 0x20207a01600e0d009408c07c07006c0680640580500347c2e, 0x1601207c07006c2c2f, 0x2020f80d40cc09408c3443, 0x7a0760160d007c05002c3c45, 0xc80580480180082c53, 0xd00580500180102c5c, 0xd40580540180142c61, 0x360ec0cc0c002c2c62, 0xe00600580200182c66, 0xec06c05802c0182c68, 0xf00700580300182c69, 0x6e02e07c05c01c2c6c, 0xd206a0dc0d40cc09c03001c00c4c74, 0xfa0be07a01200e0d40c40b803002801c5c75, 0xc80980880180082c83, 0xb60a60ec0cc0c02c85, 0xd00980900180102c8d, 0xd40980940180142c91, 0xe00a00980200182c95, 0xe40a40980240182c96, 0xec0ac09802c0182c97, 0xf00b00980300182c98, 0x9608207c07005c2c9e, 0xbe09608602e0060a806800844a6, 0x7602e01e0ec0cc0c007c06444b1, 0x3a03401c0100082cb3, 0xce02e01e0e404c02000c3cb6, 0xa209e0e80e402802434b7, 0xbe0160d409409008c0580540504cba, 0xb80a003802001400034bd, 0xd20e40240140042cc5, 0x9a05a0b405c03402802400444c6, 0x7a05a07c0340282cc9, 0xaa06a0bc01c01000834ca, 0xba0d00c80980900800680500404ccd, 0xe602e01e0d00c80bc09c08c07c06405c02064ce, 0xf20be0960c80980880340200144ccf, 0xe60be0060cc0c40b809c08c05801c00c5cd3, 0xd60720560e807c0380340200144cd6, 0x720b809809407c0540380340144ce8, 0xc80980880580482ced, 0x8e02a01609c09409008803801c4cee, 0xd00980900580502cf7, 0xd40980940580542cfc, 0x1601580e00a00982d01, 0xe40a40980640582d02, 0xec0ac09806c0582d03, 0xf00b00980700582d04, 0xad603a00e0282509, 0x15a0fa0f20e60e20ca16c1680740680445d10, 0xfa0e20ca0c60c20a204e0e80dc0d009c08c08006804003402001c0089d1c, 0xea02a0e00d40b809c09408c03803002001c0086d25, 0xfa0f20e60e20ca0be08e0f40b808006805003401c7530, 0x8e02e01609c09003001c0084531, 0xee0be0720f00d00b40b00ac09407c06c06803002801c7d35, 0x160d40d00cc0b809c09409008c05003801c653e, 0x3a00a0a80900800303541, 0xd20be0b60b20f82d45, 0x6a0d40b809c09809408803801c0085547, 0xbe0b60820e40d42d48, 0x1581480c80580482d51, 0x2a00e0380002553, 0x1581500d00580502d59, 0xd40ac09c08c06405805405003402c02001c01400c755b, 0xfa0ea0c4030008004355d, 0x1581540d40580542d5e, 0xb60a201200e0d00cc08c08007005c05004c02c0280007d61, 0x1641580e40640582d62, 0x16c1580ec06c0582d63, 0x1701580f00700582d64, 0xfa0ee0d2034008004356b, 0x9e02a0ec0d40bc0b40a80a408408007806406005805405003803001c010008ad74, 0xfa0c80c40340300080043d7f, 0x9a0120b80940800400380004582, 0x2e00e00a0380100043583, 0x1581500d00980902d89, 0x1581540d40980942d8e, 0x15a02a01a0020e80c00a80804591, 0x1580980581d92, 0x16c1580ec0ac0982d94, 0x1701580f00b00982d95, 0x2e00e038028020010004000459e, 0xa605202e0060bc0680303da4, 0xd605004803401c2da5, 0xbe07a0b803403002c0280080044da6, 0x980580181dad, 0xfa0f20e60e20ca0a60ec0bc07406804403465b6, 0xd00b80a809007806805003001800855b8, 0x1e00e0b808003803002c01800800055bb, 0x560b808007803802401c00045bc, 0x1761660ac08c0802dca, 0xfa0ca0c60c20ba0aa02e0f40e807c07006c05804c04002801c8dd1, 0xfa0f20e60e20ca0c60d002801000055d2, 0x16816407c0680640500443dd5, 0xe00a0bc08803802c02801c45d6, 0xb808004c03803403002c0280080040005dd8, 0x7a06a0b809405805004c03803001c0105dd9, 0xbe0d40d009406005805404c0280240105dda, 0x6a0b40a009407c07403401c45db, 0xfa0d20cc03403002800c00445dc]
private def patchWords6_2 : List Nat := [0xbe09206205805404c0483ddf, 0xf207a0760d00b809406405c05805003802c02801c01000085e0, 0xbe08e0d00b803803002c01401000055e2, 0x1460061500d00980900103de5, 0xfa0be0a20960520d008c08005804c03403002c02802001800800095e6, 0x6a05a07c03801c2de8, 0xbe07a0460b803403002c0280184deb, 0x6e04603801c0102def, 0x5e0560ac08002c00035f4, 0xbe0d40b809408c08405805404c02c0280240106df6, 0x9e07606e0d00bc0b807003401c0105601, 0x360100081e04, 0xbe0920f00cc0b80b00ac0804607, 0xd20be0b808c08005404c03403002c0280200180007612, 0x1521540f40d40cc07405404c4613, 0x7205600e0b80800380003e19, 0xd205204c03002c0203624, 0xfa0f20e20c60c20be0a208e0e84e2d, 0x4e0f40e80c40b80a409809008803402c020663a, 0x9e0860ac02c0200183651, 0x2e01e0101e54, 0xcda032cdc1e55, 0xae08609003801c0103659, 0x9e08206405805403401c3e5c, 0xe20ce0f806806404403801c0104e5d, 0xaa09c09001c0100083674, 0x6a02e00a07c0640540303e7a, 0xee06405805403401c010008467d, 0xae08603801c0102e7e, 0x6e06603401c0082e7f, 0xaa08602e0ac06c02001c0180100085680, 0x6a02e0a009809407c03001c4681, 0xfa0ca0ac0a806c0683682, 0xba0860bc0ac0a806c03403001c4e83, 0x6a0b00a00980880580483e84, 0xe20de0680640442e85, 0x2a01a0f00dc0cc09809008803401c0105e86, 0xbc0ac0a806c0682e87, 0xba0aa08602e0d006c01c0104688, 0xc60c20ba0e807c07006c06804002801c5e89, 0xe20ce0640600580540280100004e8a, 0xd60dc01c0100082e96, 0xba0ae02a0bc0b003402401c46ab, 0x6207c07803802401c36ad, 0xbe0d405405004c0440103eae, 0xd200a0020e806804c0443eb7, 0xfa0f60760b009808807006c46c3, 0x3a01600a02c0042ec6, 0xc202e0e80d009c09008802801c01056c7, 0xfa0f20ca0c60c20ae0aa04602e0f40b40a009809006c05801c8ec9, 0xba0aa0760d40d00b409407c07006c03803402801c0147ecf, 0xe202e0dc0d409405003001c01401000c00866d6, 0xaa0bc07006c04803801c3ed8, 0x920220120b009c01c36d9, 0x760720d00c00b009808806846da, 0x3202e01207c07801c36dc, 0xd20aa0760ec0b00ac09806c46df, 0x3202e01000026e1, 0xd60b408808407806c06806004c04001c0100086ee3, 0xcda03202e01026e4, 0xe00a00980940882ee7, 0xe20ba0aa0dc0c801c01000846ed, 0xce0ba0aa06406005805402801000056f4, 0x6a04a03a00a0bc0b809804402c01c0145ef9, 0x6a03a00a0060bc0b809802c01c4efc]
private def patchWords6 : List Nat := patchWords6_0 ++ patchWords6_1 ++ patchWords6_2
private def patch6 : Patch := patchWords6.map (unpackEntry 11 12)
private def chunkGoal6 : Prop :=
  ∀ (v : Nat → Bool), tree6.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch6, CheckpointKernel.validCl v e.2

private def chunkCheck6 (trace : List Nat) : Bool :=
  checkChunk 11 2047 91 768 tree6
    (CheckpointKernel.BitStream.mk 0 0 trace) patch6

theorem chunkSound6 {trace} (h : chunkCheck6 trace = true) : chunkGoal6 :=
  fun _ => checkChunk_all h

private def tree7 : Clauses := applyPatch tree6 patch6
private def patchWords7_0 : List Nat := [0xbc0805, 0xde0d40a40a00980943006, 0x200081c, 0x5680868, 0xd205404c0442069, 0xb60820660b807806805004c04003402c02001c686b, 0xae09e0060580542871, 0x1200e0b809408c0800480280004872, 0x6a04e0c80980882874, 0xe60d00c805c0500480403875, 0x6a05e0a409408407c02c020407a, 0xe60c805004804404003401c008487b, 0xae09e05e058054287e, 0x2a00e0c80980882883, 0xe601a0b808c07806c06805004c04804003402c01c0087884, 0xe00a07c06802c2886, 0xb608207e0660320c80b808c06c06805004c04804003402c02001c9087, 0xd20760660b4084034024014004488c, 0xf60cc0b808c03803002c00c408d, 0xae09e0d40580542897, 0xe606e06600e0ec0e806804403402c01c589e, 0xc80b808c08803803402c02800c489f, 0x4e03a0c808c03403002c02800c48a6, 0x17203202a0120020e80d00c040c9, 0x4e04a08c03402c02801c01801000c00058d7, 0x9608c08003002c02801c01000c00050d9, 0x3a00609408405c05805400040dc, 0x1721560e80d00c028dd, 0xfa0d203403002800c00438df, 0xa808c08408000400030e9, 0xf20d60ce0b20560b809408c07004c02800060ea, 0xe80c00b408808403802c02801000c00058ec, 0x3a09408c03002c02801000c00048f5, 0x6e05e0a409408405430fb, 0xd60060b80a409408407805c0580540380346107, 0xed20361120, 0x5a0b808c04c02802000c0004126, 0xd609408c08407805c05403803401c00c5928, 0x3a09809408c02c02801000c0004930, 0xd60a80a408406c06005801c0100085131, 0x3a09408c04c02c02801000c0004932, 0x16be03a09408c0840043137, 0xce09a0b80940580280003945, 0xce04e00e0d00580480283946, 0x9a0420b009404c0443149, 0xb20aa02e0120b809408c3963, 0x15a0c204e04200e0ec0d40cc0b809c09408c05403002c02801c896a, 0xae07a02a0b808c05c03803401c00c517a, 0x27e0ba07a0722840b43183, 0x3a00e0281984, 0xc206602e01e0d00cc09c07c05c024020018014698a, 0x4a0b809408c04c02c028398b, 0x2e00e00a0020380103195, 0xee0d407806405404403401c00849a1, 0x2e01203803403002800039a7, 0x3201e00e01021c0, 0x920d40cc09c09407006c06005804c03401c61c4, 0xfa0e202a01a0060d40d00b40a809c09008808406c05805403002c01c01000ca9c6, 0xaa09206605e05602e06c02801000851d3, 0xb00ac09c09808c08806806405004403402c02001c01801400889d9, 0x17a15a1680b40a808431dd, 0xae0660ec0d409406c05805405002801c01000869e1, 0x3600811f9, 0xea07e0560d0050038010008423f, 0xaa09207606605e05202e00e0d409c07c07006c0400280100088a42, 0xd606c06804001c0100083a43, 0xea0e20920d409401c0100084245, 0xaa09e09206c0280100083a46, 0xa609e0a006c0600403247, 0x920420b80b40a409c06c05402801c0100086248, 0xe60e20920ec0d40ac09c08003801c0100086249, 0x920d40ac09c06405805402801c0100085a4a, 0x6204e0280240102a4b, 0xd609206205805404c03802801c0105256, 0x7e07a07606c058038326c, 0xd60920620e805805403802801c010527a, 0x920ec0e80e006005805403803402801c010627b, 0xaa09e0e00d42285, 0xfa0d20ba0aa09e09402c0280004a87, 0xd604e0d005002801c010008428f, 0xbe0d40b809809408c0540340284a92, 0x7605a07c03803402800c0004293, 0xcc0c00b408808403802c00c0004a9a, 0x1560160ec0ac06c2aa1, 0xee04e0d40d005805405001c01000852a3, 0xae0a603401c0082ad1, 0xae09e07a02a05805403803401c00c52d2, 0x720620420b40a80340283ad3, 0x7e05209408c08405432d4, 0xf80d40940780542ad5, 0x6205e0a409408405432d6, 0x2a0160020d40a809408006805404052d7, 0xfa07a0ec0b40a806c0580340284ad8, 0xe20d60ba0d009008c08004c0404ada, 0xd60ae0d009406c06005805404c01c01000c0006adb, 0xd60ae09e07c06c06005805404c03401c0100006ae9, 0xfa00e0f00cc0c008c07c06c05804c03402802401c72fa, 0x60020ec0b40a809408c08408006c05805002c6afd, 0xaa09e0600580542b03, 0x9a07a0d40b40a809408c08406c0580340280006b04, 0x3a01a00a09408c08400c3b08, 0xae09e02a01200a0c00580540384b0d, 0x4a0b809408c06c02c0283b18, 0xfa0d607a03609408405c058054028010000631d, 0x9a0f80d4094078054034028431f, 0xba0ae0f40c40942b23, 0xfa0c80a80a408406c06005803403001c0080046b2b, 0x7605a0360780382b2c, 0xae09e07805805401c0003b30, 0xfa0ee0d40b40940843331, 0x9a0f80d409408c0580340280004b32, 0xc205e1740f40e80b009c0980880740680640540447338, 0x2a0020a80980800680580404349, 0x2a00e060058048008335b, 0x6205209408c0840543378, 0x1640e80e40d40b009c0880680640545385, 0xd409c08c05c04c0240200180144b9d, 0xba0aa0dc0b409c08c07805c05004c539e, 0x60e80d40c40b009c09808806805805404463ae, 0x1701480b009c0980880680440404bb1]
private def patchWords7_1 : List Nat := [0x6e05e0e40d40c404433b8, 0x1720fa0960061741600ec0e00d40d00b00980740680600540440400109bc2, 0xca0d40ac08c06c04c0380240144bc8, 0x7206205e0e80e40d00683bca, 0xe20c80b009809008833d7, 0x5e0420e40d405403401c3bdc, 0xce04e0e40580502be9, 0x2e00a1580f00ec0d409c09008806c05805463f0, 0xd605604e05003402c0283bf7, 0x1580ec0d00b409408406c0580504bfb, 0xfa0ea0ce0ba0920ec0c80b00984bfc, 0xd60be09008823ff, 0x20a0f00c80980882c02, 0x20a0d20f40c80b40a00980884403, 0xce05605803002c0283407, 0x6a04e0c809008807005805044a7, 0xfa0ea0ce0920c80980883cc3, 0x14e1480f40c80b40980883cc7, 0x15601600a1580f00ec0d00c844c8, 0xfa0f60c209e0d40b009809444ca, 0xe206603a03202200a0b80a409c09007c06c05802c01c01000c00494dc, 0xfa0ea0b00980882d07, 0xba0ae00a0d40c40a409402c01400c553f, 0x3202a03801000c2d69, 0xce0d40240200180143598, 0xd00c809c07c05c04c01c00c45c8, 0x56e0fa0ce0ba04a0f00b407005803403002c0286e1c, 0xba0aa0f00c8262a, 0xd60b009c07c07005c04c3e36, 0xd6018010008263d, 0x14c20f601e0160b803402c0240184e40, 0xbe0b809809408c08805805402c0280245e57, 0xd60ce0be0d007403403002401801400c5e93, 0xce0b009c07c07005c04c3ecc, 0xfa0ba07a05a0c80b403402846d2, 0xfa0be0ba0aa0d409407003403001456d3, 0x9a00e00a0ec0d40cc0ac02c01801456e9, 0xbe0760d40b809808c04c04001801456ee, 0xfa0ea0300180082ef6, 0xe00200180140082f02, 0x6a05e0d40980942f04, 0xbe0980500480400180143f10, 0x20a0d20ec0ac0a00983714, 0xf60c20240180142f16, 0x1e0d40b40980940840340144718, 0xbe08e0d00580502f19, 0xe20ce04e0580502f1a, 0xca0b60b201e01600e0b807c07405c0240206725, 0x5204e0e00d40a808408005403803401c5f34]
private def patchWords7 : List Nat := patchWords7_0 ++ patchWords7_1
private def patch7 : Patch := patchWords7.map (unpackEntry 11 12)
private def chunkGoal7 : Prop :=
  ∀ (v : Nat → Bool), tree7.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch7, CheckpointKernel.validCl v e.2

private def chunkCheck7 (trace : List Nat) : Bool :=
  checkChunk 11 2047 91 768 tree7
    (CheckpointKernel.BitStream.mk 0 0 trace) patch7

theorem chunkSound7 {trace} (h : chunkCheck7 trace = true) : chunkGoal7 :=
  fun _ => checkChunk_all h

private def tree8 : Clauses := applyPatch tree7 patch7
private def patchWords8_0 : List Nat := [0xae0060d4028202c, 0xae09e1071, 0x9a04e01e01600e0d40b80b009c0940580540500340287872, 0xd20d40940580542878, 0x5603a00609405803402801c407e, 0xae0d405805403402c0283884, 0x3a09c09405403403002801c0180100005893, 0x360021097, 0xd20320060d409c09405403402c028509a, 0x3a03202200a0d405805403402c02801c004609e, 0x3202201e03400428bd, 0x10ca03202e02a03401c00438cb, 0x5603a00609c05802801c38d9, 0xae09005c05004803803403001c48dc, 0xae0520020d409405403803403002801c01000868e6, 0xae09a03202e0220b803400440e9, 0x9a09003802801000030f5, 0x3a0320220d405805403402c02801c00458fd, 0x15616c16807c06c0680403901, 0x8e0560a409006c05805003402c01c00c000610e, 0x5603202a0120020f00e80d00c00b05117, 0x5605201e00a0060343131, 0xae0660ec0d409405805405003402801c0100086933, 0x5a0a409408407805403802c02801c00c0006137, 0xae09a05202e0220d40b805403402801c5938, 0xae05a05209408c05403803402c028020594e, 0xd605605c04802801c0100004156, 0xba09a08803403002c0280184160, 0xae09a05204e0d40b80580540340285170, 0xd205605202a03402c317a, 0xae05a09005c0500480340284185, 0x220d40b809c09008808007c06005805404803403002c02801c0049188, 0xae09a04f0d00d40b805805403402801c598f, 0x9408c05805004801400c3991, 0xd6056036028219a, 0x5607c07403402801c008399b, 0x3a094084054028004319f, 0x920d40a409c09408407006c06005804c03401c01000879c4, 0xae09003801c01000831c5, 0x9a02e01e0d405805400439d2, 0x5a0b808004003803402800041d4, 0xfa0ba0560ec0b409c08806c04003403002c02800071d6, 0xae05605202e0d409409005803803401c01061dc, 0x5605206802c02829dd, 0xba0560d409408c05805003402c01400c00061de, 0xae09605a0e80d009803403002801c00859e7, 0x9a03201e05404c04403400441f1, 0xae04e0220d40b808c08408007805805405003002801c7a01, 0x10d202e02a00e0302a39, 0x2e01e0a40940842a3f, 0x5a05605207804c04002c02801c0005246, 0xfa09205e0560ec0d40a409809408407004c04401c010008826f, 0xae04e01a00e0d40b80b409408408007805805405003403002802001c010a27d, 0xcd80a409408407c07006c0380340240045a80, 0xd605602a01603402c01c3a84, 0x4e01e00e0b803402c028014004000528e, 0x9605a0b809c05003402c028429f, 0x6e0520b408403400432a5, 0xe60d207a05a0360d403001442b1, 0x5a05605203803402c02801c42bd, 0x3a09408c08402800432d2, 0xfa0f60560520582ad3, 0x5605201e00605803402800842d5, 0xca0c60d40d00b80a80a409c09809008808007006c05804c0340200149ad8, 0xd20d40940840180100083ae4, 0x16be03a02a1ae9, 0xae08600e0cc0940900580500480380340200146af3, 0x5605204e02a03402c32fd, 0x9a07a0d40b409408c08406c0580380340280100007304, 0xfa0e60ca0c60c209e0520ec0d40cc06c06804c0340287b0d, 0x9e05a0360a409409008405402801c5315, 0x3a02a01c004231d, 0x9a00c004000231f, 0xfa0520cc0b404c04403403002c00c0045b23, 0x14e09601200e0d409c05805405003803402c02801c0147b28, 0x6a05a03605c232b, 0x14fe05e0a409408405402c0204330, 0xd209a0941b3d, 0x9a0d40b809c05805405004c02c02801c00c0046b3f, 0x5603a00609c09409004c04002c0285350, 0x3a00a0060d40a409405c04c02c02801c5b67, 0x15a01a0061480b40880840804379, 0xae05a08c08003803402801c437c, 0xae08a0361b85, 0xd203a02a0ec02c01c0083b91, 0x5209408c08405403803402c0204b93, 0x5605202a0b008c08403402c0204b94, 0x5a04e0b40a808407c0680380340240200086398, 0x1e0020d40580542b99, 0x6604e044034008004339a, 0x3a0060d009404c02c028010439b, 0xee0d40a409408403401c00843a4, 0x7a07406c05c05803803402801c4ba5, 0x5a0d00b809407805405003803402853a8, 0x5e05602c0280002baa, 0xfa0e60d205a04601e02c02800c0040005bb7, 0x5603a02a0060ec0d40d009408405805003402c01c0087bc1, 0x760560520d40b409c09408808405c03802c01c01000c7bc2, 0x17614e0d00980902bc4, 0xfa0ee0a409408403802801c0084bc9, 0x9609808c05804c2bda, 0xfa05e0560ec0d005802c02843ea, 0x5e0560ec0e802c02833f6, 0xa0a409408c0840140043bf8, 0x27e0ae0760b807806405c0500404bfa, 0xee0560dc0d005c04803803402801c0100046400, 0x760220060b80a409408406c05c04803802c01c0140087c01, 0x8e05602a0ec0cc0a405805002c4c12, 0x9e05a05605202e0060a409408403402801c0086c13, 0x9605609c0500482c33, 0x2e00a0b80a40940383437, 0xa0f80d00a40940380143c38, 0x15a16c0ec0e80cc06c06804c443b, 0x6e05605001c010008343e, 0xfa0ee0560d00580480340280044c40, 0xfa0f20e20c605e05602e0f40ec0a409809407c07006c06803802801c9c41, 0xe609e05e0ec0d00c80a408406c06804404003401c0100088442, 0x120b809408c0800480380280004c48, 0x9e09a0680440402c49, 0xe20de0d40a4094084344b]
private def patchWords8_1 : List Nat := [0x5a0560060d009403402c02801c010545b, 0xfa0ee0a409408405c0500480444c60, 0xfa0aa09e02e0ec0d00c80a409809406c06805004c04003803401c0089c65, 0x5a02a0cc0a808c08408004002c01c00c5c66, 0x5a0f80380340282c67, 0x2e00a0a409408c0840043c6a, 0xe20d009406c06805004002801c0100085c6d, 0x3a0120060282474, 0xae06e01200e0d00cc09008c05c0500480340280207476, 0x6a05a05602e05003801c0080044c79, 0x7a0160d006c05c05805003803402c02801c6486, 0x9e0e80e40d40d00a40940904495, 0x10d20320121c96, 0xfa0ee0d00a409408405c0500484c9e, 0xfa0e60e20ca0c60560ec0d005004803002c01c0180087c9f, 0xd20ae09a09604e0d408405805403803402c02001c0147caa, 0x9e09a05e05a05604034b0, 0x5a0560ec0cc04c03803402c01c00c0085cb4, 0xb60ae03801c0102cb5, 0xd605604e02a0e40d005803402c01c54b8, 0x5602a0cc0c80c009408c05804c02c0085cb9, 0xd60560ec05805002c0183cc0, 0x602c02402001801400c3cc1, 0xe60560e80d00c805805004003401c0085cce, 0xfa0de0aa05204e0d40cc0b40b009808808405805403402884d3, 0xf00e40d00a40980940200180144cd5, 0x7205205403402001434da, 0x6604209c03803401c34e7, 0xc206e05e0e80d40c40740680444cf1, 0x9605609c08805c0480280100004cf5, 0xfa0e60cc0b409c03403002c01c00c0005cf6, 0x1520120cc08c04c2cfd]
private def patchWords8 : List Nat := patchWords8_0 ++ patchWords8_1
private def patch8 : Patch := patchWords8.map (unpackEntry 11 12)
private def chunkGoal8 : Prop :=
  ∀ (v : Nat → Bool), tree8.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch8, CheckpointKernel.validCl v e.2

private def chunkCheck8 (trace : List Nat) : Bool :=
  checkChunk 11 2047 91 768 tree8
    (CheckpointKernel.BitStream.mk 0 0 trace) patch8

theorem chunkSound8 {trace} (h : chunkCheck8 trace = true) : chunkGoal8 :=
  fun _ => checkChunk_all h

private def tree9 : Clauses := applyPatch tree8 patch8
private def patchWords9_0 : List Nat := [0x8e0020900580500400280104003, 0x8e0d00b803803002c0140100004805, 0x1560160ec06c2014, 0xfa08e08202600e0f40300280184815, 0x2040f8101c, 0x9608e05001c00c2826, 0xba08e0900580500100003827, 0x9605002c01c00c282c, 0xba0d409407006c05803402c0144868, 0x96082106a, 0x9605a05001c01400c306b, 0x9a082106d, 0xee09a0cc08c03803402800c0044871, 0x920861073, 0x9a0861076, 0x360132c80382079, 0x8e08a107c, 0x16c1600ec0e00a0287d, 0x9608a107f, 0xeda02eedc1880, 0xec0e00a006c0602882, 0x5201600e0b809408c08004c03802c02801c0106884, 0x9208e1085, 0x16e02e0d00900502887, 0x9a08e1088, 0xe20d604e01e0ec05003402c02800c508c, 0x96092108e, 0x7605a00a07004c04003803001c00c5090, 0x8006c04002c000289c, 0x2a00e0a009802c28ab, 0x5a04e0a80a409005003402000848cb, 0x89e2fa27e07a07207403402840d0, 0xb808c07805404c04030d2, 0xd209602e01616809805801c00c48d4, 0x7a04a0b802c02828d5, 0x9a01601200e00609409008c05048d6, 0xf60ba0aa0c820d7, 0xec0cc08c06c04c28d8, 0x5e05a0a809008005002401801448d9, 0x15a15601601200a09c09008808048da, 0xd609610db, 0x5607c07403402801c30dc, 0xec0cc09408c08005404c38de, 0x360d40b809c08805805402800448e6, 0x9a04c04404020e8, 0x5204e0120d40cc05805403803403001c01400468e9, 0x8e05605202a0cc0a409006c03402c00c58ea, 0x8e05604e02a0120d40b80a409406805003803402c01c01400c88ec, 0x9a09401400c00428ee, 0x8e05805004820f0, 0x16c14c08c06c04c28f4, 0xfa0ee07a0b803002c02838f7, 0x9e08209406405805430f9, 0x8c06c04c02c00c28fc, 0xd600e0a409809005804c0340200085105, 0x3a01a01602c01c00c3106, 0xec06c02c1907, 0x14c203a02b4cc03401c310a, 0xf60e60de0d408006003403001c000510e, 0x5a04e0e80d00b4050040034020008511c, 0x2e0b809c0900102922, 0x16c0ec06c1924, 0x5605201600e03803402c0044126, 0xb809c07805403802402001c0144933, 0x5a0d40b809c05403803402c0280105135, 0xa006c06002c0202938, 0x9a0cc0c40c008c293c, 0x8e094058054213e, 0x76052036030213f, 0xd609205a0e805003803402001c4943, 0x6e05202a03803402c01c01400c494c, 0xa008002c020000294e, 0x9209405404c044294f, 0xfa08e06606205605202e01e00e0d409c09004c0340047952, 0x6e02c02402001801400c3953, 0x7a0720b80340282954, 0xec0e00a002c0202955, 0x1a01200e00a05805004c0484159, 0x920d40cc0c4215e, 0x960500480402161, 0xb009803002c0182962, 0xba06e05209404c0400340144165, 0x9a0cc0c40c02166, 0x4a0b809408c05404c02c0284169, 0x960b805004002c028316b, 0x6e0560f40b403803401c014416f, 0xd20d40cc05805404c03803403002c01c00c0080047170, 0x7a05a0b80340282972, 0x560520a008006c03002401c4176, 0x2c02802402001801400c3979, 0x6e04e0b809c09005c050034028020517b, 0x9407405403803401400c397d, 0xaa09601c010008297e, 0x606c02c02402001801400c4182, 0xec09806c0582185, 0x5a04e05403803401c014004418a, 0x2e01f2d0098058034004398f, 0xba0b61190, 0xd60420cc09c09808c06c04c02c0185196, 0x8e05602e01e0d409c09003402800c00459ba, 0x5a00e0d405405004c03802401049bb, 0xec0e00a009821c4, 0x16c1580ec09821c5, 0xec09802c01821c6, 0xba0f811c7, 0xba0f811cb, 0xd409405405004c04401039cc, 0x9608e06005804802802401041cf, 0x8e0ec0d409c08804c02c01400c49d3, 0xfa0ba56c19d6, 0x7605a0b808c05403401c39d7, 0xb009c09808c08806806405004403402c02001c01801400881d9, 0xd00c00a809008808031da, 0xf00ec0b003002c29de, 0xf00ec0b009821e1, 0x17016c0b007006c29e7, 0xb007006c03002c29ea, 0x5a0b809c08c07805404c39ee, 0xb009807006c0582a01, 0x3a0d40cc05404c02c0280044204]
private def patchWords9_1 : List Nat := [0xf00ec0cc0b008c2a17, 0xde0d00a80900880800640580504a1a, 0x8c08002c00c0002a1b, 0x17016c14c0b008c2a1f, 0xa808002c0280002a21, 0xec0cc08c02c00c2a22, 0x5605204e03402c02801c3a29, 0xb008c03002c00c2a35, 0x16c14c0ec0cc08c2a36, 0xba0b20a60a208a0860823a40, 0xb008c07006c04c2a41, 0x8c08006c04c0402a42, 0xa008006c0600402a48, 0xe60e20920ec0d409c08003801c0100085a49, 0x920d409c06405805402801c010008524a, 0xa808006c0680402a4d, 0x5a00e0ec0d40cc09005405004c03803402401c6a5c, 0xec0c008006c0402a6f, 0x16c14008006c0402a7b, 0x5a01e0160120d409c09409005405004c5a7d, 0x2060fa0b20f40b40a808406c0684a7e, 0x7e27c1280, 0xba06e05003403002c02401801400c5282, 0x8e0d00c81a88, 0x7e3b41289, 0x160d409409008c058054050428d, 0xd40b809809408c0540340284292, 0x7e89c1293, 0x28a06e1295, 0xa009806c0600582a97, 0xec0e80c00a80802a98, 0x16c1681400a80802a99, 0x16c1680ec0e80a82a9a, 0xec0e80a802c0282a9c, 0xfa0a608e0d409407006c04c034014529d, 0x4a0f803802c0282a9f, 0x9605a04e01609c05003401c42a1, 0xec0e80a806c0682aa5, 0x16c1680a806c0682aaa, 0xa806c06802c0282aae, 0x16c1400ec0c00802ab0, 0xec0cc0c008c0802ab8, 0x16c14c14008c0802abe, 0x16c1601400a00802ac4, 0xec0c008002c0002ace, 0xd60cc09c08c02c01c00c3acf, 0xfa0e60ca0c00a808032d0, 0xe60cc0c008c08003401c00842d1, 0xba04e0f405003403002401c0144ad5, 0x4e0f40b40500340300240180144ad6, 0x8e0b806c06003402401c01042d8, 0x9606e05605003803401c3adb, 0xb608e0b803802401032e7, 0xd408c0800740640540340240144ae9, 0xf60e608c08022ee, 0xce0960981af3, 0x8e04e0a40580502afa, 0x1561400ec0d00c80c00803b0c, 0x8e06e0560b805003803401c00c4b11, 0xf40b40500480400340143b14, 0xfa0ec0d40cc07c07406c05404c0380340280200147316, 0x9606e0b80500402b17, 0x9604e0a80500402b18, 0xb809408c0800480380280004320, 0xd60900881b23, 0xd60a808001c0100083327, 0x4a0b809005003802c028010432d, 0xfa0ba0aa0d40940700340300144b30, 0xba2041332, 0xf80d00900380102b37, 0xf80cc05805004803800c3b39, 0x9a00e00a0ec0d40cc02c0180144b3c, 0xb60820300240182b44, 0x15203202e01200e0b008c3b45, 0x960d00c007005c0483349, 0x920cc0c408c0802b4b, 0xd60d00a808005c0500483b53, 0xee0c609c090235c, 0xfa0520f00b40b003403002c435f, 0x980500480400180143363, 0x820b003002c0182b69, 0x9e08204e0a00940580543b6a, 0x5a0b809408c0540340283b6b, 0xe207e04e0120f40d40c80b80980900500340086b71, 0x20a0d20ec0a00982b75, 0xfa0e60e20ca0c20b60920ec0d40cc08c0846376, 0x920b40340140042b77, 0xb608206a098064058337c, 0x5605204e01e03402c0043b84, 0x8e0d00580502385, 0xd60ce0d007403403002401801400c5386, 0xd609a0b40340140043388, 0xe0b809c09408c05c05004c0480380340280006b8a, 0xb4084034014008004338b, 0x6605e0a009807c05803401c438d, 0xb808003801000c000338e, 0xd405405004c044010338f, 0xaa08e0980200180083392, 0xe0f80cc09408c05804c3b98, 0x560520a808007806c03801c439e, 0xd20aa0760ec0b009806c3b9f, 0xf80780381ba7, 0xcc09c09006c04c04402c00c0044ba8, 0xf80d40cc09408c2bad, 0xd20b60b20f823b0, 0xf20960c809808803402001443b1, 0xea0960d00900380100083bb2, 0x16c0ec0e80cc0a808c0600580484bb9, 0xd40d009406005805404c02802401053ba, 0x9e08602c0200182bbb, 0xfa0ca0a806c0682bbf, 0x760520ec0cc08c2bc1, 0x920f00cc0b80b008033c2, 0xaa08602e06c02001c0180100084bc6, 0xca0d408c06c04c03802401443c8, 0xfa0f20e20c60c20a208e0e843cb, 0x9608602e0060a80680083bcd, 0x7a00e0b803002c02801c3bd0, 0xb60820e40d423d2, 0x17616608c08023d4]
private def patchWords9_2 : List Nat := [0x8e09c09005805003801c0100004bd8, 0x360160a808002c2bdf, 0x320160a809006805033e3]
private def patchWords9 : List Nat := patchWords9_0 ++ patchWords9_1 ++ patchWords9_2
private def patch9 : Patch := patchWords9.map (unpackEntry 11 12)
private def chunkGoal9 : Prop :=
  ∀ (v : Nat → Bool), tree9.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch9, CheckpointKernel.validCl v e.2

private def chunkCheck9 (trace : List Nat) : Bool :=
  checkChunk 11 2047 91 768 tree9
    (CheckpointKernel.BitStream.mk 0 0 trace) patch9

theorem chunkSound9 {trace} (h : chunkCheck9 trace = true) : chunkGoal9 :=
  fun _ => checkChunk_all h

private def tree10 : Clauses := applyPatch tree9 patch9
private def patchWords10_0 : List Nat := [0xc0805, 0x5602c1006, 0x360807, 0x5602a100a, 0x5a05609809008805001c010008480b, 0x2a01e0d40980942811, 0x2a0001015, 0x960560ec06c01c2817, 0x2a01e0d409808802c3019, 0x56e0fa0f40b40a8098088028401f, 0xfa0d20ba09e08e0f409402c0280005020, 0xe20ec0cc07006c06804c0200180085021, 0xee0e60880140080043025, 0x8e02a0101826, 0x8e08002c0280200003028, 0x1e0020d40980942829, 0xfa0ee02a0a8090068050030402b, 0xfa0d209e08e08201e01a09405c04c048028602c, 0x9202a0d409802c282e, 0xa209e08e0b4028004302f, 0x5600a0ec06c01c2830, 0xce02a0101833, 0x2e02a09407c06c04c01c3851, 0x560ec06c05001c2853, 0x15a14e02a07c0740680443868, 0xaa09603001c008286b, 0xc205a05600a0c405001c386c, 0x9601e0ec0d408c08007005c05004c04802c0286871, 0x1580ec0d409809405c0500484074, 0xee02a01e0d40942878, 0xe60ce0d40740600543079, 0xfa0e20ca0c60c209e0820d4098094074054607a, 0x10ca0fa0aa02e0120d40a009407001c507b, 0x9a09205604e0120ec0cc09408c05001c008607d, 0x5a05600a09408406c05004c01c487e, 0xfa0e609e08201e0f40dc0d409808807405c04803002c0280008880, 0xea09202a0d40b809c08c08006806404403801c6882, 0xaa09602e01c0082884, 0xea0ce02a188c, 0xfa0ba0b20f40b4028308d, 0xe20120dc0cc09008c07005c05004c5090, 0xea0e202a0dc0b009c08c3897, 0xee08e05203209805804c04804003802c01c6099, 0x6e05604202801c289a, 0xaa0960f009803801c010389e, 0xee06e0d406405404403803401c010008589f, 0xfa0ee09a07a05a02a0c038a1, 0xfa0ee09a02a0c007406804440a6, 0x6e0560b809c05c02801c38a8, 0x2e02a01201c20b5, 0x9a01e01a09408c04802838b9, 0x15a15014805c05004804038ce, 0xee0320220020d408804803801448d0, 0x5605208c08004c03001c38d4, 0x5a04e01e05402401400438da, 0xee0d40cc09408c08430df, 0xfa0f00b009808828e6, 0x1e0160a808002c28e9, 0x220e80e40d002828ea, 0x2e01e0980582120, 0x960220060020d003802801c413b, 0x1680ec0e80d00a8090074054044494b, 0x5a04e0a808408003803401c4170, 0x1440e80cc0c40a009808806804c044518e, 0xea0d603001c008298f, 0x9a05208c08004c04031a5]
private def patchWords10 : List Nat := patchWords10_0
private def patch10 : Patch := patchWords10.map (unpackEntry 11 12)
private def chunkGoal10 : Prop :=
  ∀ (v : Nat → Bool), tree10.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch10, CheckpointKernel.validCl v e.2

private def chunkCheck10 (trace : List Nat) : Bool :=
  checkChunk 11 2047 91 768 tree10
    (CheckpointKernel.BitStream.mk 0 0 trace) patch10

theorem chunkSound10 {trace} (h : chunkCheck10 trace = true) : chunkGoal10 :=
  fun _ => checkChunk_all h

private def tree11 : Clauses := applyPatch tree10 patch10
private def patchWords11_0 : List Nat := [0x0]
private def patchWords11 : List Nat := patchWords11_0
private def patch11 : Patch := patchWords11.map (unpackEntry 11 12)
private def chunkGoal11 : Prop :=
  ∀ (v : Nat → Bool), tree11.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch11, CheckpointKernel.validCl v e.2

private def chunkCheck11 (trace : List Nat) : Bool :=
  checkChunk 11 2047 91 397 tree11
    (CheckpointKernel.BitStream.mk 0 0 trace) patch11

theorem chunkSound11 {trace} (h : chunkCheck11 trace = true) : chunkGoal11 :=
  fun _ => checkChunk_all h

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checkpointFalse (v : Nat → Bool)
    (checked0 : chunkGoal0) (checked1 : chunkGoal1) (checked2 : chunkGoal2) (checked3 : chunkGoal3) (checked4 : chunkGoal4) (checked5 : chunkGoal5) (checked6 : chunkGoal6) (checked7 : chunkGoal7) (checked8 : chunkGoal8) (checked9 : chunkGoal9) (checked10 : chunkGoal10) (checked11 : chunkGoal11) (hv : ∀ c ∈ makeRecipeCore 97978240 0 ps86 [] 1748 c86_fullinput, CheckpointKernel.validCl v c) : False := by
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

end CheckpointCase_c86_full

private theorem c86_full (h0 : CheckpointCase_c86_full.chunkGoal0) (h1 : CheckpointCase_c86_full.chunkGoal1) (h2 : CheckpointCase_c86_full.chunkGoal2) (h3 : CheckpointCase_c86_full.chunkGoal3) (h4 : CheckpointCase_c86_full.chunkGoal4) (h5 : CheckpointCase_c86_full.chunkGoal5) (h6 : CheckpointCase_c86_full.chunkGoal6) (h7 : CheckpointCase_c86_full.chunkGoal7) (h8 : CheckpointCase_c86_full.chunkGoal8) (h9 : CheckpointCase_c86_full.chunkGoal9) (h10 : CheckpointCase_c86_full.chunkGoal10) (h11 : CheckpointCase_c86_full.chunkGoal11) : ReplayGoal 97978240 0 [] :=
  recipe_sound (pairPermsOK (ps := ps86) permsOK86) (by decide)
    (fun v => CheckpointCase_c86_full.checkpointFalse v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)
namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := CheckpointCase_c86_full.chunkGoal0 ∧ CheckpointCase_c86_full.chunkGoal1 ∧ CheckpointCase_c86_full.chunkGoal2 ∧ True
def H2 : Prop := CheckpointCase_c86_full.chunkGoal3 ∧ CheckpointCase_c86_full.chunkGoal4 ∧ CheckpointCase_c86_full.chunkGoal5 ∧ True
def H3 : Prop := CheckpointCase_c86_full.chunkGoal6 ∧ CheckpointCase_c86_full.chunkGoal7 ∧ CheckpointCase_c86_full.chunkGoal8 ∧ True
def H4 : Prop := CheckpointCase_c86_full.chunkGoal9 ∧ CheckpointCase_c86_full.chunkGoal10 ∧ CheckpointCase_c86_full.chunkGoal11 ∧ True

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  exact ⟨c86_full h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2.1 h2.2.2.1 h3.1 h3.2.1 h3.2.2.1 h4.1 h4.2.1 h4.2.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
