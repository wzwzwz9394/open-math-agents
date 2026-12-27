import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1

open private ReplayGoal checkReplay replay_sound pairPermsOK refutation_sound makeCNF permOK FixedA column coverFixed cubeLeaf cubeSplit replayStream replayStream_sound compressedTrace rawTrace makeRecipeCore recipeReplayStream recipeReplayStream_sound recipe_sound from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1


local instance (a : Nat) : DecidableRel (FixedA a).Adj := by
  intro i j
  change Decidable (i ≠ j ∧ a.testBit (column (max i.val j.val) + min i.val j.val) = true)
  infer_instance

private def ps109 : List (Array (Fin 8)) := [#[0, 1, 2, 3, 4, 5, 6, 7], #[0, 1, 3, 2, 4, 5, 6, 7], #[0, 1, 2, 3, 4, 5, 7, 6], #[0, 1, 3, 2, 4, 5, 7, 6], #[0, 1, 2, 3, 5, 4, 6, 7], #[0, 1, 3, 2, 5, 4, 6, 7], #[0, 1, 2, 3, 5, 4, 7, 6], #[0, 1, 3, 2, 5, 4, 7, 6], #[1, 0, 4, 5, 2, 3, 6, 7], #[1, 0, 4, 5, 3, 2, 6, 7], #[1, 0, 4, 5, 2, 3, 7, 6], #[1, 0, 4, 5, 3, 2, 7, 6], #[1, 0, 5, 4, 2, 3, 6, 7], #[1, 0, 5, 4, 3, 2, 6, 7], #[1, 0, 5, 4, 2, 3, 7, 6], #[1, 0, 5, 4, 3, 2, 7, 6]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem permsOK109 : ps109.all (permOK (FixedA 127796308)) = true := by decide +kernel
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

private def c109_n12input : List Nat := [0x38001044800200c4004024400804280102808020841004028200880440104088020411004400a008011401100180208030040206008500201021040200a08040821008024201100240210048040109008800a01001140218004044020808204101020820220084042010808, 0x20440202088042005008008a010800c02040180401030082801010108202005040420108080821010024202100240410048080109010800a020011404180040828008102801020300204201040810208101041021004204100840804108106100010460002052000402c0008, 0x2801040300208200841020108205400020540004184000822800102300020310004052000805400100580020070004089000822100100a1002082200400c4008401801040300201060040a0200804440100488021005004020a0080214010140402042080401410084022010, 0x380040448008110801005080204110040062008200c010201802028080401110080122010041402004280402808080841010028202080440404088080411010400a020800c04008180814008100141020804204020840820048102009020800a04001140818004102800820, 0x488081005010020a0200282040804408040881020050204006040200c080a0041000a082040210400242081002410100482040050406001080a002100a004204020840802108080421002084202a000202a00040c2000811400101180020188004029000802a001002c0020, 0xa8010014202000c404004180800888100085020010304008410801042100802420008484008208800821100a800100a800203080040450008046001006200200a400400a800800b001000e0020112004044200801420101044020401804040300801060100a020200444040, 0x28240100848004109000121200801240080248000849004005200008a400c0028014005001400a00180140100828008105000820a00802140080428002085001180100188020015004000c40800418100104420100284020030800045100500120050024002084801500080, 0x188040029008002a010002c02000380400448080110810005082004110400062080200c10020182000830400501080022210002442008028400105080010a1000a0220021044000a088020111001022200104440100288000451004006200200c40008188014009000841200, 0x104480100290000452004006400200c8000819001400a00084140002828010085000410a00012140080128008025000084a004005400008a800c0030014006001400c00180180100830008106000820c00802180080430002086002a002002a00400c2008011401001180200, 0xa11000822200084442a004002a00800c2010011402001180400188080029010002a020002c04000380800448100110820005084004110800062100200c20020184000830800501100022220002444008028800105100010a2000a0240021048000a090020112001022400, 0x240210084042008408400881080030210011042000a084020210800442100018420400884004110800422100024420002884002090800212104200220420044012008804201100420220044044001808800281100808220011044000a088000c11001042200108440009088, 0x81006004200c00440184004030080806008100c00220180014030800406040080c04010180202030010406000880c00050180006030800206080040c04008180101030008206000840c00028184000830400106020020c02004180020830210021021004200600841020108, 0x820a00014142000428200085020010a010021400104283000030500006050000c06000182200030140006044000c0280018208003021000600a000c00c00180840030088006009000c00a001800c0030804006020800c00900184010030402006010400c20040182008030, 0x3000a02100140220028024005002800a00300142010028102005010400a00480142008028201005008200a10020141004028040805002100a10010140802028040405004080a00110142001028100205010040a00808140005028000605080020a080041404008280101050, 0x80844008108800221100014220800444040088804011100202220010444000888800051100006220800244080048804009100101220008244000148820005102000a200801440c000141400028140005018000a0880014050002811000500a000a082001408400280280050, 0x801840c00088140011014002201800440880088050011011002200a0044082008808401100280220030044021008802201100240220028044003008820101101020220104044004808820081102010220082044100208810041100408220021044000608820021101004220, 0x88084009010800a021000c042080408402081080090210401042040208401041082004210200842008108400421080044210400442020088401011080022210400242020048402009080101210008242000448400019082000a102001420008284100030810006100800c20, 0x80848008109000221204002240200448020089001011200006240800248080049004009200101240008248000249020005202000a4020014802002900200520300042050008405001080600210220042014008404401080280210208042021008400a010800c02100840420, 0x800188080031004006200400c406000480a000900a001200c00240440048028009008801200500240410048042009001401200180240108048011009001201200140240018048100809000901204010240402048010409001081204008240401048010209000841204004240, 0x41008804201100140220018044010808801101100120220014044001808810081100810220082044002408810041101008220041044004208810021101004220040844002108810011100802220040444000888810009100801220080244004048810005101000a200041440, 0x10029000405200020a404000c8020019002003201800140140028018005004400a00280140028028003005000900a00810140082028002405008020a00204140020428020045002008a0000514001012806000880a001100a002200c00440440088028011008802200500440, 0x80086004010c00102180004430020046002008c00101180000a30080026002004c00080980004130040016001002c000105800a00480220090014012001402400180480108090011012000602400820480024090080412002082400108480200490020092000412404001480, 0x8004a00400940040128002025008002a002005400080a8000415008001a0080034008006800800d006000600a000c00a00180110030021006000a00c000c0180014030001806010080c00810180082030002406008040c00208180400830040106001020c000841800088300, 0x601032082206402440c81048190109032003206408140c804281904030320206064001c0cb0005005000a0050014006002800a005000a00a000a014000c028008405000880a00050140006028040205001040a00048140200828020105000820a0008414000842800044500, 0xc40032128006503000c98100191220032224006405800c80700193010032482006482400c822801900d0032841006448200c88840194048032029006440600c802c0194804032840806502100c811201900a4032480406430080c84810192022032024406420180c8013019, 0x120805222100a5012014880c029005805290080a5081014a042029022405201480a490081486010290902052100c0a400981483008290205052010a0a4040c148003829b000033900006690000cc600019c200033240006618000cc8800198900033810006682000ca420019, 0x902092100c12400982483008490411092041212408142480428490403092000e126c00014e400029a40005318000a7080014c900029860005322000a6240014e040029a08005290800a431001484a002940c005224400a40380149808029241005241200a4034014a104029, 0x8c000938400126480024c30004991000931200127020024d04004948400921880124250024a06004912200922240124c040249208049209009208a0125082024890404911080928090124052024880c04900580929008125081024a042049022409201481249008248601049, 0x1208412221082501210480a4209101841200b0825201104a1022094084412044882402910492012090c02412120482480890480912090806412004c8241805048208a0900914120412824042504800ca090205412010a824100d048081a0900074136000127200024d200049, 0x205812010b024100e048081c0900078136000827200104d2002098c004138400826480104c30020991004131200827020104d04020948404121880824250104a060209302041224408244481049050209016041201c0824c041049208209209041208a0824034104a104209, 0x112081201c1024c042049208409209081208a1024034204a1044091208812221102501220480a4409101881200b1025201204a1024094084812044902402920492014090c028121205024808a0480914090806812004d0241806048208c0900918120413024042604800cc09, 0x4084122044824430084884810910122122100c244009848830089104111220412244042448800c8910205122010a244100c48808189100071236001027200204d2004098c008132401026180204c88040989008134101025210204862040909408128181024c082048910409, 0x40842220448444029088860111109022224044444048888840311100262220c02444104488804891102092220212444006488810291100852220806444040c888003911860012290802444880488890091016012201c0244824048890409101481222030244016048a102091, 0x60142208228440245088104a11010942200328440815088042a1104034220206844001d08c300111a0802229080444310088a060111302022224404444480889050111016022201c0444c040889208111209022208a044501208880a4111101822200b0445201088a102111, 0x9404228180844c08108891021111204224140844058108807021130104224820844824108822821100d04228410844482108888421140484220290844406108802c21148044228408845021108811221100a442248048443009088481211202242202448442019088013211, 0x588228409045021208811241100a48224805044300a08848141120228220245044201a088013411060182208230440246088104c11010982200330440816088042c1104038220207044001e08d800211a4004231800846480108c300211910042341008452101088620211, 0x260c20c02184104430804886102090c20212184006430804286104030c20206184001c30a4204110c40822128104503020898104111220822224104482820880b041100e082260210449042089048411045082201a1045082208890441111088228091044052208880c411, 0x91000c38100186820030a4200610c400c28180184c08030891006111200c24140184058030807006130100c24820184824030822806100d00c28410184482030888406140480c20290184406030802c06142040c20448184029030920106109020c240441840488308403061, 0x109c0200338040817008042e010403c020207804001f00d800181c80030348006070800c0c900181910030341006042408c0809118101033021280504c080a09050141016028240445041804a08208941009128201223068200909808121b0000c34800186480030c300061, 0x1120c02414180405830080706013010c024821804824300822860100d0c02841180448230088846014048c020291804406300802c6014804c028409805021300811260100a4c024805804300b0084816012022c020245804201b0080136010601c0208238040247008104e01, 0x204432010886400910c90012190802432080486404090c80112190006432080286404050c8040a190011432001286400150c8001a19b000c039001806900300e1006019200c030c01806440300c480601c080c03410180521030086206010940c028181804c083008910601, 0xc00433040086508010c89002190600433020086444010c84802198080432810086482010ca0202190840432088086405010c80602192020432204086402810c80302192010432202086410410c80482190050432801086440210c80842190048432003086500110c8402219, 0x4008832201106408220c80844190048832003106500120c84024190204832010906400920c900141908028320805064040a0c80114190006832080306408060c8080c190011832001306400160c8001c19c000433400086640010c98002198800432900086610010c9200219, 0x4010d201021a4004434800486900050d200061a4c0020ca4004192400832180106508020c89004190600832220106424020ca0404192080832808106421020c82204190140832018106480820c88104190220832014106401820c90084191010832082106402420c8028419, 0x12000d20c001a6040034888006980800d280801a4210034822006900c00d220401a4088034803006920100d220201a4104034804806900500d280101a4402034810406900480d200301a5001034840206902040d201081a4800834840106904020d202041a40088348003069, 0x108c120091824006304a0026090804c12040982402130480126092002c121005824100b0480816090022c12000d8241007048100e090101c1201038240047048004e090005c120007827000034d00006990000d260001a6200034a40006984000d248001a6080034a100069, 0x8800c12900182610030492006090c00c13040182508030489006090600c13020182444030484806098080c128101824820304a0206090840c12088182405030480606091020c12044182402830480306092010c12202182410430480486090050c1280118244023048104609, 0x201c2202038440207088008e110009c22000b844000f089800191840032304006441800c8c080191808032210806444080c88110191006032240206444040c88028191400832204106440060c88102191200232200446440018c88040991c000c1340018264003049800609, 0x1100c22808184411030880a061100c0c22404184440830881106110120c22014184401830890086111010c22082184402430880286114008c22201184408230880846110048c22003184500130881026110084c220049844800b0882016110102c220045844001b088200e11, 0x13c3000186500030c90006191000c32100186410030c81006190100c32010186401030c80106190010c32001186400130c80016190001c3200c07070000d0881016100602c200a05844020b0802416100242c200445840018b0800896100092c20006584c003088300611, 0x14028082005008400a0008014040c028041805000300a02040140208028001005010100a01020140004028080005008000a000001400100180418030082006020200c0004018040003000000640001e110003c201007840100f080101e100103c200107840010f080011e1, 0x40f804001f0003026020404c000809804081300800260006044040808800101101010220102044000408808001100800220000044001007804180f000301e010403c000807808080f008101e000203c040007804000f000001e0004024020404800080900800120000024, 0x230118006023010b046011608c04281180450230109046011208c00241180840230088046001008c041c1180438230106046010c08c00181180828230085046020808c02101180020230083046010408c00081180808230081046020008c0200118000023000203e010207c, 0x200128000025001a046013208c026011800c0230117046012e08c045811804b0230115046012a08c005411808a0230094046002808c044c1180498230112046012408c00481180888230091046022008c0240118008023010f046021c08c0038118086823008d046021808c, 0x34128086025008c04a0018094042c128045825010a04a01140940424128044825010804a0110094041c128043825010604a010c0940018128082825008504a02080940210128002025010304a0106094000c128081025008204a00040940404128040825000104a0200094, 0x230138085827008b04e001609c0428138084827008904e021009c0020138043827010604e010c09c0018138082827000504e010809c020c138001827010204e010409c0008138040827000104e010009c0040128047825000f04a021c0940238128007025010d04a011a094, 0x47413804e827009c04e023609c026c13800d827009a04e013209c046013804c027011704e012e09c025813804a827001504e022809c0250138089827009304e002609c0448138009027009104e002209c0440138048027001004e021e09c0438138047027010d04e011a09c, 0x20415800082b010005601000ac0040148047829010e052011a0a40430148006029008b05202140a402241480440290107052010e0a4001c1480830290085052000a0a40210148041829010205201040a40404148040829008005200000a4008013808f827009f04e023c09c, 0x16800802b008f056001e0ac043815804702b000e056011a0ac003415808602b008c05600180ac042c15804502b010905601120ac042015804402b0107056010e0ac041815804302b0105056000a0ac041015804202b000405602060ac020c15800182b008205602020ac, 0x20417800082f010005e01000bc000017800702d008d05a001a0b4043016800602d010b05a01160b4042816804482d010805a01100b4021c16808302d008605a020a0b4021416800282d008405a01060b4040816804102d000205a02020b4020416800082d010005a01000b4, 0x44017804802f001005e021e0bc023c17808702f008e05e011a0bc043017808582f008b05e02140bc022817808482f008905e00120bc042017804402f010705e010e0bc001c17804302f008505e000a0bc021017808182f008305e00060bc040817804102f000205e02020bc, 0x420bc028017808f82f011e05e023a0bc027017804d82f009a05e01320bc046017808b82f009605e012a0bc045017804982f001305e02240bc024817808882f009105e00220bc]


namespace CheckpointCase_c109_n12
private def coreWords_0 : List Nat := [0x1d00580043, 0x1f00580043, 0x1900680043, 0x1b00680043, 0x1f00680043, 0x1d00d80043, 0xf003800c3, 0x1f003800c3, 0x13004800c3, 0x1d004800c3, 0x1f004800c3, 0x13006800c3, 0x19006800c3, 0x13007800c3, 0x19007800c3, 0x1d00c800c3, 0x1500380143, 0x1b00380143, 0x1f00380143, 0x1100480143, 0x1f00480143, 0x1900680143, 0x1b00680143, 0x1f00680143, 0x1500880143, 0x1b00880143, 0x1900a80143, 0x15005801c3, 0x15007801c3, 0x1300880243, 0x1b00980343, 0x13008803c3, 0x15008803c3, 0x1900a803c3, 0x1b00980443, 0x1d00d80443, 0x3701580843, 0x3d01580843, 0x3f01580843, 0x3901680843, 0x3b01680843, 0x3f01680843, 0x3901b80843, 0x3b01b80843, 0x3d01c80843, 0x3d01d80843, 0x2f013808c3, 0x3f013808c3, 0x33014808c3, 0x3d014808c3, 0x3f014808c3, 0x33016808c3, 0x39016808c3, 0x3f016808c3, 0x33017808c3, 0x39017808c3, 0x3d01c808c3, 0x3501380943, 0x3b01380943, 0x3f01380943, 0x3101480943, 0x3f01480943, 0x3901680943, 0x3b01680943, 0x3f01680943, 0x3501880943, 0x3b01880943, 0x3901a80943, 0x35015809c3, 0x37015809c3, 0x3f015809c3, 0x35017809c3, 0x37017809c3, 0x3b01b809c3, 0x3701580a43, 0x3d01580a43, 0x3f01580a43, 0x3301880a43, 0x3d01880a43, 0x3701980a43, 0x3d01a80ac3, 0x3b01980b43, 0x3301880bc3, 0x3501880bc3, 0x3701980bc3, 0x3901a80bc3, 0x3901b80bc3, 0x3b01980c43, 0x3d01a80c43, 0x3d01d80c43, 0x3b01b80cc3, 0x3d01c80d43, 0x5d02581043, 0x5f02581043, 0x5902b81043, 0x5b02b81043, 0x5d02c81043, 0x5d02d81043, 0x4f023810c3, 0x5f023810c3, 0x5d024810c3, 0x5f024810c3, 0x59026810c3, 0x5f026810c3, 0x53027810c3, 0x5d02c810c3, 0x5502381143, 0x5f02381143, 0x5f02481143, 0x5902681143, 0x5b02681143, 0x5f02681143, 0x5502881143, 0x5b02881143, 0x5902a81143, 0x55025811c3, 0x57025811c3, 0x55027811c3, 0x57027811c3, 0x5b02b811c3]
private def coreWords_1 : List Nat := [0x5d02581243, 0x5f02581243, 0x5302881243, 0x5d02881243, 0x5702981243, 0x5d02a812c3, 0x5b02981343, 0x53028813c3, 0x55028813c3, 0x57029813c3, 0x5902a813c3, 0x5902b813c3, 0x5b02981443, 0x5d02a81443, 0x5d02d81443, 0x5b02b814c3, 0x5d02c81543, 0x7703581843, 0x7d03581843, 0x7f03581843, 0x7f03681843, 0x7b03b81843, 0x7d03c81843, 0x7d03d81843, 0x7f033818c3, 0x7d034818c3, 0x7f034818c3, 0x73036818c3, 0x7f036818c3, 0x73037818c3, 0x7d03c818c3, 0x7b03381943, 0x7f03381943, 0x7f03481943, 0x7b03681943, 0x7f03681943, 0x7503881943, 0x77035819c3, 0x7f035819c3, 0x75037819c3, 0x77037819c3, 0x7b03b819c3, 0x7703581a43, 0x7d03581a43, 0x7f03581a43, 0x7d03881a43, 0x7703981a43, 0x7d03a81ac3, 0x7b03981b43, 0x7303881bc3, 0x7503881bc3, 0x7703981bc3, 0x7903a81bc3, 0x7903b81bc3, 0x7b03981c43, 0x7d03a81c43, 0x7d03d81c43, 0x7b03b81cc3, 0x7d03c81d43, 0x9704582043, 0x9904682043, 0x93044820c3, 0x9d044820c3, 0x99046820c3, 0x99047820c3, 0x9504382143, 0x95045821c3, 0x97047821c3, 0x9704582243, 0x9304882243, 0x9704982243, 0x97049823c3, 0x9b04b824c3, 0xb705582843, 0xbb05b82843, 0xbd05c82843, 0xaf053828c3, 0xbf05382943, 0xbf05482943, 0xb905682943, 0xb705582a43, 0xb305882a43, 0xb705982bc3, 0xb905b82bc3, 0xbb05982c43, 0xd706583043, 0xdd06583043, 0xdf06583043, 0xd906683043, 0xdb06683043, 0xdf06683043, 0xd906b83043, 0xdb06b83043, 0xdd06c83043, 0xdd06d83043, 0xcf063830c3, 0xdf063830c3, 0xd3064830c3, 0xdd064830c3, 0xdf064830c3, 0xd3066830c3, 0xd9066830c3, 0xdf066830c3, 0xd3067830c3, 0xd9067830c3, 0xdd06c830c3, 0xd506383143, 0xdb06383143, 0xdf06383143, 0xd106483143, 0xdf06483143, 0xd906683143, 0xdb06683143, 0xdf06683143, 0xd506883143, 0xdb06883143, 0xd906a83143, 0xd5065831c3, 0xd7065831c3, 0xdf065831c3]
private def coreWords_2 : List Nat := [0xd5067831c3, 0xd7067831c3, 0xdb06b831c3, 0xd706583243, 0xdd06583243, 0xdf06583243, 0xd306883243, 0xdd06883243, 0xd706983243, 0xdd06a832c3, 0xdb06983343, 0xd3068833c3, 0xd5068833c3, 0xd7069833c3, 0xd906a833c3, 0xd906b833c3, 0xdb06983443, 0xdd06a83443, 0xdd06d83443, 0xdb06b834c3, 0xdd06c83543, 0xf707583843, 0xfd07583843, 0xff07583843, 0xf907683843, 0xfb07683843, 0xff07683843, 0xf907b83843, 0xfb07b83843, 0xfd07c83843, 0xfd07d83843, 0xef073838c3, 0xff073838c3, 0xf3074838c3, 0xfd074838c3, 0xff074838c3, 0xf3076838c3, 0xf9076838c3, 0xff076838c3, 0xf3077838c3, 0xf9077838c3, 0xfd07c838c3, 0xf507383943, 0xfb07383943, 0xff07383943, 0xf107483943, 0xff07483943, 0xf907683943, 0xfb07683943, 0xff07683943, 0xf507883943, 0xfb07883943, 0xf907a83943, 0xf5075839c3, 0xf7075839c3, 0xff075839c3, 0xf5077839c3, 0xf7077839c3, 0xfb07b839c3, 0xf707583a43, 0xfd07583a43, 0xff07583a43, 0xf307883a43, 0xfd07883a43, 0xf707983a43, 0xfd07a83ac3, 0xfb07983b43, 0xf307883bc3, 0xf507883bc3, 0xf707983bc3, 0xf907a83bc3, 0xf907b83bc3, 0xfb07983c43, 0xfd07a83c43, 0xfd07d83c43, 0xfb07b83cc3, 0xfd07c83d43, 0x11608100580044, 0x11a08100680044, 0x10e083003800c4, 0x112083004800c4, 0x11a083006800c4, 0x11e083007800c4, 0x10e08500380144, 0x11208500480144, 0x11a08500680144, 0x12a08500a80144, 0x116087005801c4, 0x11608900580244, 0x12208900880244, 0x12608900980244, 0x12a08b00a802c4, 0x12608d00980344, 0x13208f00c803c4, 0x13609100d80444, 0x1560a100580044, 0x15a0a100680044, 0x14e0a3003800c4, 0x1520a3004800c4, 0x15a0a3006800c4, 0x15e0a3007800c4, 0x1720a300c800c4, 0x14e0a500380144, 0x15a0a500680144, 0x16a0a500a80144, 0x1560a7005801c4, 0x15e0a7007801c4, 0x1560a900580244, 0x1620a900880244, 0x1660a900980244, 0x16a0ab00a802c4, 0x1660ad00980344, 0x1760ad00d80344, 0x1620af008803c4, 0x1720af00c803c4, 0x1760b100d80444, 0x9a04101680844, 0xae04101b80844, 0xb204101c80844, 0xba04101e80844]
private def coreWords_3 : List Nat := [0xbe04101f80844, 0x8e043013808c4, 0x9a043016808c4, 0x9e043017808c4, 0xa6043019808c4, 0xb204301c808c4, 0xba04301e808c4, 0xbe04301f808c4, 0x8e04501380944, 0x9204501480944, 0x9a04501680944, 0xa204501880944, 0xaa04501a80944, 0xb204501c80944, 0xb604501d80944, 0xbe04501f80944, 0x96047015809c4, 0x9e047017809c4, 0xaa04701a809c4, 0xae04701b809c4, 0xbe04701f809c4, 0xa204901880a44, 0xa604901980a44, 0xae04901b80a44, 0xba04901e80a44, 0xbe04901f80a44, 0xae04b01b80ac4, 0xba04b01e80ac4, 0xbe04b01f80ac4, 0xa604d01980b44, 0xb204d01c80b44, 0xbe04d01f80b44, 0xa204f01880bc4, 0xa604f01980bc4, 0xaa04f01a80bc4, 0xae04f01b80bc4, 0xb204f01c80bc4, 0xa605101980c44, 0xaa05101a80c44, 0xb605101d80c44, 0xba05101e80c44, 0xae05301b80cc4, 0xb605301d80cc4, 0xb205501c80d44, 0xba05501e80d44, 0xb205701c80dc4, 0xb605701d80dc4, 0xba05901e80e44, 0xba05b01e80ec4, 0xda06101680844, 0xee06101b80844, 0xf606101d80844, 0xfa06101e80844, 0xfe06101f80844, 0xce063013808c4, 0xde063017808c4, 0xe6063019808c4, 0xf206301c808c4, 0xfa06301e808c4, 0xfe06301f808c4, 0xce06501380944, 0xd206501480944, 0xea06501a80944, 0xf206501c80944, 0xf606501d80944, 0xfe06501f80944, 0xde067017809c4, 0xea06701a809c4, 0xee06701b809c4, 0xf606701d809c4, 0xfe06701f809c4, 0xe606901980a44, 0xee06901b80a44, 0xfa06901e80a44, 0xfe06901f80a44, 0xee06b01b80ac4, 0xfa06b01e80ac4, 0xfe06b01f80ac4, 0xe606d01980b44, 0xf206d01c80b44, 0xf606d01d80b44, 0xfe06d01f80b44, 0xe206f01880bc4, 0xe606f01980bc4, 0xea06f01a80bc4, 0xee06f01b80bc4, 0xf206f01c80bc4, 0xe607101980c44, 0xea07101a80c44, 0xf607101d80c44, 0xfa07101e80c44, 0xee07301b80cc4, 0xf607301d80cc4, 0xf207501c80d44, 0xfa07501e80d44, 0xf207701c80dc4, 0xf607701d80dc4, 0xfa07901e80e44, 0xfa07b01e80ec4, 0x1ae0c102b81044, 0x1ba0c102e81044, 0x1be0c102f81044, 0x18e0c3023810c4, 0x19e0c3027810c4, 0x1a60c3029810c4, 0x1b20c302c810c4, 0x1ba0c302e810c4, 0x1be0c302f810c4, 0x18e0c502381144, 0x1920c502481144, 0x19a0c502681144, 0x1a20c502881144, 0x1aa0c502a81144, 0x1b20c502c81144, 0x1b60c502d81144, 0x1be0c502f81144, 0x1960c7025811c4, 0x19e0c7027811c4, 0x1aa0c702a811c4, 0x1ae0c702b811c4]
private def coreWords_4 : List Nat := [0x1b60c702d811c4, 0x1be0c702f811c4, 0x1960c902581244, 0x1a60c902981244, 0x1ae0c902b81244, 0x1ba0c902e81244, 0x1be0c902f81244, 0x1ae0cb02b812c4, 0x1ba0cb02e812c4, 0x1be0cb02f812c4, 0x1a60cd02981344, 0x1b20cd02c81344, 0x1b60cd02d81344, 0x1be0cd02f81344, 0x1a20cf028813c4, 0x1a60cf029813c4, 0x1aa0cf02a813c4, 0x1ae0cf02b813c4, 0x1b20cf02c813c4, 0x1a60d102981444, 0x1aa0d102a81444, 0x1b60d102d81444, 0x1ba0d102e81444, 0x1ae0d302b814c4, 0x1b60d302d814c4, 0x1b20d502c81544, 0x1ba0d502e81544, 0x1b20d702c815c4, 0x1b60d702d815c4, 0x1ba0d902e81644, 0x1ba0db02e816c4, 0x1ee0e102b81044, 0x1f20e102c81044, 0x1fa0e102e81044, 0x1fe0e102f81044, 0x1de0e3027810c4, 0x1fa0e302e810c4, 0x1fe0e302f810c4, 0x1ce0e502381144, 0x1da0e502681144, 0x1e20e502881144, 0x1ea0e502a81144, 0x1f20e502c81144, 0x1f60e502d81144, 0x1fe0e502f81144, 0x1de0e7027811c4, 0x1ee0e702b811c4, 0x1f60e702d811c4, 0x1fe0e702f811c4, 0x1e20e902881244, 0x1e60e902981244, 0x1ee0e902b81244, 0x1fa0e902e81244, 0x1fe0e902f81244, 0x1ee0eb02b812c4, 0x1fa0eb02e812c4, 0x1fe0eb02f812c4, 0x1e60ed02981344, 0x1f20ed02c81344, 0x1fe0ed02f81344, 0x1e20ef028813c4, 0x1e60ef029813c4, 0x1ea0ef02a813c4, 0x1ee0ef02b813c4, 0x1f20ef02c813c4, 0x1e60f102981444, 0x1ea0f102a81444, 0x1f60f102d81444, 0x1fa0f102e81444, 0x1ee0f302b814c4, 0x1f60f302d814c4, 0x1f20f502c81544, 0x1fa0f502e81544, 0x1f20f702c815c4, 0x1f60f702d815c4, 0x1fa0f902e81644, 0x1fa0fb02e816c4, 0x1ae0c103b81844, 0x1b20c103c81844, 0x1b60c103d81844, 0x1ba0c103e81844, 0x1be0c103f81844, 0x1920c3034818c4, 0x19e0c3037818c4, 0x1a60c3039818c4, 0x1b20c303c818c4, 0x1ba0c303e818c4, 0x1be0c303f818c4, 0x18e0c503381944, 0x1aa0c503a81944, 0x1b20c503c81944, 0x1b60c503d81944, 0x1be0c503f81944, 0x19e0c7037819c4, 0x1aa0c703a819c4, 0x1ae0c703b819c4, 0x1be0c703f819c4, 0x1a60c903981a44, 0x1ae0c903b81a44, 0x1ba0c903e81a44, 0x1be0c903f81a44, 0x1aa0cb03a81ac4, 0x1ae0cb03b81ac4, 0x1ba0cb03e81ac4, 0x1be0cb03f81ac4, 0x1a60cd03981b44, 0x1be0cd03f81b44, 0x1a20cf03881bc4, 0x1a60cf03981bc4, 0x1aa0cf03a81bc4, 0x1ae0cf03b81bc4, 0x1b20cf03c81bc4, 0x1a60d103981c44, 0x1aa0d103a81c44, 0x1b60d103d81c44, 0x1ba0d103e81c44, 0x1ae0d303b81cc4, 0x1b60d303d81cc4, 0x1b20d503c81d44, 0x1ba0d503e81d44]
private def coreWords_5 : List Nat := [0x1b20d703c81dc4, 0x1b60d703d81dc4, 0x1ba0d903e81e44, 0x1ba0db03e81ec4, 0x1ee0e103b81844, 0x1f20e103c81844, 0x1fa0e103e81844, 0x1fe0e103f81844, 0x1de0e3037818c4, 0x1fa0e303e818c4, 0x1fe0e303f818c4, 0x1ea0e503a81944, 0x1f20e503c81944, 0x1f60e503d81944, 0x1fe0e503f81944, 0x1de0e7037819c4, 0x1ee0e703b819c4, 0x1f60e703d819c4, 0x1fe0e703f819c4, 0x1e60e903981a44, 0x1ee0e903b81a44, 0x1fa0e903e81a44, 0x1fe0e903f81a44, 0x1ea0eb03a81ac4, 0x1ee0eb03b81ac4, 0x1fa0eb03e81ac4, 0x1fe0eb03f81ac4, 0x1e60ed03981b44, 0x1f20ed03c81b44, 0x1f60ed03d81b44, 0x1fe0ed03f81b44, 0x1e20ef03881bc4, 0x1e60ef03981bc4, 0x1ea0ef03a81bc4, 0x1ee0ef03b81bc4, 0x1f20ef03c81bc4, 0x1e60f103981c44, 0x1ea0f103a81c44, 0x1f60f103d81c44, 0x1fa0f103e81c44, 0x1ee0f303b81cc4, 0x1f60f303d81cc4, 0x1f20f503c81d44, 0x1fa0f503e81d44, 0x1f20f703c81dc4, 0x1f60f703d81dc4, 0x1fa0f903e81e44, 0x1fa0fb03e81ec4, 0x1a60c3049820c4, 0x1920c504482144, 0x1b20c504c82144, 0x1b60c504d82144, 0x1aa0c704a821c4, 0x1ae0c904b82244, 0x1ba0c904e82244, 0x1a60cd04982344, 0x1b20cd04c82344, 0x1b60cd04d82344, 0x1aa0cf04a823c4, 0x1a60d104982444, 0x1aa0d104a82444, 0x1ae0d304b824c4, 0x1b60d304d824c4, 0x1b20d704c825c4, 0x1b60d704d825c4, 0x1ba0db04e826c4, 0x1f20e104c82044, 0x1f60e104d82044, 0x1fe0e104f82044, 0x1de0e3047820c4, 0x1e60e3049820c4, 0x1f20e304c820c4, 0x1fe0e304f820c4, 0x1e20e504882144, 0x1f20e504c82144, 0x1f60e504d82144, 0x1e60e904982244, 0x1ee0eb04b822c4, 0x1fa0eb04e822c4, 0x1e60ed04982344, 0x1f20ed04c82344, 0x1e20ef048823c4, 0x1ee0ef04b823c4, 0x1f20ef04c823c4, 0x1e60f104982444, 0x1ea0f104a82444, 0x1ee0f304b824c4, 0x1f60f304d824c4, 0x1f20f504c82544, 0x19a0c105682844, 0x1ae0c105b82844, 0x1ba0c105e82844, 0x19e0c3057828c4, 0x1a60c3059828c4, 0x1b20c305c828c4, 0x1be0c305f828c4, 0x1920c505482944, 0x1aa0c505a82944, 0x1b20c505c82944, 0x1b60c505d82944, 0x19e0c7057829c4, 0x1aa0c705a829c4, 0x1b60c705d829c4, 0x1be0c705f829c4, 0x1a20c905882a44, 0x1a60c905982a44, 0x1ae0c905b82a44, 0x1ba0c905e82a44, 0x1be0c905f82a44, 0x1ae0cb05b82ac4, 0x1ba0cb05e82ac4, 0x1a60cd05982b44, 0x1b20cd05c82b44, 0x1b60cd05d82b44, 0x1be0cd05f82b44, 0x1a20cf05882bc4, 0x1a60cf05982bc4, 0x1a60d105982c44, 0x1aa0d105a82c44, 0x1b60d105d82c44]
private def coreWords_6 : List Nat := [0x1b60d305d82cc4, 0x1b60d705d82dc4, 0x1ba0d905e82e44, 0x1ba0db05e82ec4, 0x1f20e105c82844, 0x1f60e105d82844, 0x1fa0e105e82844, 0x1fe0e105f82844, 0x1de0e3057828c4, 0x1e60e3059828c4, 0x1f20e305c828c4, 0x1fe0e305f828c4, 0x1ea0e505a82944, 0x1f20e505c82944, 0x1f60e505d82944, 0x1fe0e505f82944, 0x1de0e7057829c4, 0x1e60e905982a44, 0x1ea0eb05a82ac4, 0x1ee0eb05b82ac4, 0x1fa0eb05e82ac4, 0x1fe0eb05f82ac4, 0x1e60ed05982b44, 0x1f20ed05c82b44, 0x1fe0ed05f82b44, 0x1e20ef05882bc4, 0x1e60ef05982bc4, 0x1ee0ef05b82bc4, 0x1f20ef05c82bc4, 0x1e60f105982c44, 0x1ea0f105a82c44, 0x1ee0f305b82cc4, 0x1f20f505c82d44, 0x1f20f705c82dc4, 0x1f60f705d82dc4, 0x1fa0f905e82e44, 0x1fa0fb05e82ec4, 0x12008804000400100006, 0x18008804001000100006, 0x1a008804001400100006, 0x17009004000e00200006, 0x19009004001200200006, 0x14009804000800300006, 0x18009804001000300006, 0x19009804001200300006, 0x1700a004000e00400006, 0x1a00a004001400400006, 0x1a00c804001400900006, 0x15009004400a00200086, 0xd804802200200085, 0x1800a804401000500086, 0x1d00a804401a00500086, 0xd806002200800085, 0xd806802200a00085, 0x1d00d004401a00a00086, 0x1700a804800e00500106, 0x1900a804801200500106, 0x1e00b804801c00700106, 0x1e00c804801c00900106, 0xf006c02400e00105, 0x1600a004c00c00400186, 0x1c00a004c01800400186, 0x1800b004c01000600186, 0x1e00b004c01c00600186, 0x1c00c004c01800800186, 0x1c00c804c01800900186, 0x1e00c804c01c00900186, 0x1700b005000e00600206, 0x1a00b005001400600206, 0x1d00b805001a00700206, 0x1d00d005001a00a00206, 0x1d00e005001a00c00206, 0x1700b005400e00600286, 0x1800b005401000600286, 0x1c00c005401800800286, 0x1c00c805401800900286, 0x1d00e005401a00c00286, 0x1e00b805801c00700306, 0xd806002c00800305, 0xd806802c00a00305, 0xf006c02c00e00305, 0x1f00e805c01e00d00386, 0x1f00f005c01e00e00386, 0xf806c03000f00405, 0x1f00e006001e00c00406, 0x1f00d006401e00a00486, 0x1f00e006401e00c00486, 0x1f00f006401e00e00486, 0xf806c03400f00505, 0x1f00e806801e00d00506, 0xf807803600f00705, 0x1f00e807001e00d00606, 0x22010808000400100006, 0x28010808001000100006, 0x27011008000e00200006, 0x29011008001200200006, 0x2a014808001400900006, 0x25011008400a00200086, 0x15808804200200085, 0x1580a004200800085, 0x1580a804200a00085, 0x2d015008401a00a00086, 0x27012808800e00500106, 0x29012808801200500106, 0x2e013808801c00700106, 0x2e014808801c00900106, 0x1700ac04400e00105, 0x26012008c00c00400186, 0x2c012008c01800400186, 0x2e013008c01c00600186, 0x2c014008c01800800186, 0x2c014808c01800900186, 0x2e014808c01c00900186, 0x27013009000e00600206, 0x2d013809001a00700206, 0x2d015009001a00a00206, 0x2d016009001a00c00206, 0x27013009400e00600286, 0x2c014809401800900286, 0x2e013809801c00700306]
private def coreWords_7 : List Nat := [0x1580a004c00800305, 0x1580a804c00a00305, 0x1700ac04c00e00305, 0x2f016809c01e00d00386, 0x2f017009c01e00e00386, 0x1780ac05000f00405, 0x2f01600a001e00c00406, 0x2f01500a401e00a00486, 0x2f01600a401e00c00486, 0x2f01700a401e00e00486, 0x1780ac05400f00505, 0x2f01680a801e00d00506, 0x1780b805600f00705, 0x2f01680b001e00d00606, 0x3201880c000400100006, 0x3a01880c001400100006, 0x3701900c000e00200006, 0x3901900c001200200006, 0x3901980c001200300006, 0x3a01a00c001400400006, 0x3a01c80c001400900006, 0x3501900c400a00200086, 0x1d80c806200200085, 0x1d80e006200800085, 0x1d80e806200a00085, 0x3d01d00c401a00a00086, 0x3701a80c800e00500106, 0x3901a80c801200500106, 0x3e01b80c801c00700106, 0x3e01c80c801c00900106, 0x1f00ec06400e00105, 0x3601a00cc00c00400186, 0x3c01a00cc01800400186, 0x3801b00cc01000600186, 0x3e01b00cc01c00600186, 0x3c01c00cc01800800186, 0x3c01c80cc01800900186, 0x3e01c80cc01c00900186, 0x3a01b00d001400600206, 0x3d01b80d001a00700206, 0x3d01d00d001a00a00206, 0x3d01e00d001a00c00206, 0x3c01c00d401800800286, 0x3c01c80d401800900286, 0x3e01b80d801c00700306, 0x1d80e006c00800305, 0x1d80e806c00a00305, 0x1f00ec06c00e00305, 0x3f01e80dc01e00d00386, 0x3f01f00dc01e00e00386, 0x1f80ec07000f00405, 0x3f01e00e001e00c00406, 0x3f01d00e401e00a00486, 0x3f01e00e401e00c00486, 0x3f01f00e401e00e00486, 0x1f80ec07400f00505, 0x3f01e80e801e00d00506, 0x1f80f807600f00705, 0x3f01e80f001e00d00606, 0x62030818000400100006, 0x68030818001000100006, 0x6a030818001400100006, 0x67031018000e00200006, 0x69031018001200200006, 0x64031818000800300006, 0x68031818001000300006, 0x69031818001200300006, 0x67032018000e00400006, 0x6a032018001400400006, 0x6a034818001400900006, 0x65031018400a00200086, 0x3581880c200200085, 0x68032818401000500086, 0x6d032818401a00500086, 0x3581a00c200800085, 0x3581a80c200a00085, 0x6d035018401a00a00086, 0x67032818800e00500106, 0x69032818801200500106, 0x6e033818801c00700106, 0x6e034818801c00900106, 0x3701ac0c400e00105, 0x66032018c00c00400186, 0x6c032018c01800400186, 0x68033018c01000600186, 0x6e033018c01c00600186, 0x6c034018c01800800186, 0x6c034818c01800900186, 0x6e034818c01c00900186, 0x67033019000e00600206, 0x6a033019001400600206, 0x6d033819001a00700206, 0x6d035019001a00a00206, 0x6d036019001a00c00206, 0x67033019400e00600286, 0x68033019401000600286, 0x6d033819401a00700286, 0x6c034019401800800286, 0x6c034819401800900286, 0x6d036019401a00c00286, 0x6e033819801c00700306, 0x3581a00cc00800305, 0x3581a80cc00a00305, 0x3701ac0cc00e00305, 0x6f036819c01e00d00386, 0x6f037019c01e00e00386, 0x3781ac0d000f00405, 0x6f03601a001e00c00406, 0x6f03501a401e00a00486, 0x6f03601a401e00c00486, 0x6f03701a401e00e00486, 0x3781ac0d400f00505, 0x6f03681a801e00d00506, 0x3781b80d600f00705, 0x6f03681b001e00d00606, 0x7203881c000400100006, 0x7803881c001000100006, 0x7a03881c001400100006, 0x7703901c000e00200006, 0x7903901c001200200006]
private def coreWords_8 : List Nat := [0x7403981c000800300006, 0x7803981c001000300006, 0x7903981c001200300006, 0x7703a01c000e00400006, 0x7a03a01c001400400006, 0x7a03c81c001400900006, 0x7503901c400a00200086, 0x3d81c80e200200085, 0x7803a81c401000500086, 0x7d03a81c401a00500086, 0x3d81e00e200800085, 0x3d81e80e200a00085, 0x7d03d01c401a00a00086, 0x7703a81c800e00500106, 0x7903a81c801200500106, 0x7e03b81c801c00700106, 0x7e03c81c801c00900106, 0x3f01ec0e400e00105, 0x7603a01cc00c00400186, 0x7c03a01cc01800400186, 0x7803b01cc01000600186, 0x7e03b01cc01c00600186, 0x7c03c01cc01800800186, 0x7c03c81cc01800900186, 0x7e03c81cc01c00900186, 0x7703b01d000e00600206, 0x7a03b01d001400600206, 0x7d03b81d001a00700206, 0x7d03d01d001a00a00206, 0x7d03e01d001a00c00206, 0x7703b01d400e00600286, 0x7c03c01d401800800286, 0x7c03c81d401800900286, 0x7d03e01d401a00c00286, 0x7e03b81d801c00700306, 0x3d81e00ec00800305, 0x3d81e80ec00a00305, 0x3f01ec0ec00e00305, 0x7f03e81dc01e00d00386, 0x3f81ec0f000f00405, 0x7f03e01e001e00c00406, 0x7f03d01e401e00a00486, 0x7f03e01e401e00c00486, 0x3f81ec0f400f00505, 0x7f03e81e801e00d00506, 0x3f81f80f600f00705, 0x7f03e81f001e00d00606, 0x42020810002401100806, 0x48020810003001100806, 0x4a020810003401100806, 0x47021010002e01200806, 0x49021010003201200806, 0x44021810002801300806, 0x48021810003001300806, 0x49021810003201300806, 0x4a022010003401400806, 0x4a024810003401900806, 0x45021010402a01200886, 0x4b021010403601200886, 0x48022810403001500886, 0x4b024010403601800886, 0x4b025010403601a00886, 0x49022810803201500906, 0x4e023810803c01700906, 0x4e024810803c01900906, 0x46022010c02c01400986, 0x4c022010c03801400986, 0x48023010c03001600986, 0x4c024810c03801900986, 0x4d023811003a01700a06, 0x47023011402e01600a86, 0x48023011403001600a86, 0x4c024011403801800a86, 0x4c024811403801900a86, 0x4e025811803c01b00b06, 0x4f025012403e01a00c86, 0x52028814002401100806, 0x58028814003001100806, 0x5a028814003401100806, 0x57029014002e01200806, 0x59029014003201200806, 0x54029814002801300806, 0x58029814003001300806, 0x59029814003201300806, 0x5702a014002e01400806, 0x5a02a014003401400806, 0x5a02c814003401900806, 0x55029014402a01200886, 0x5b029014403601200886, 0x5802a814403001500886, 0x5d02a814403a01500886, 0x5b02c014403601800886, 0x5b02d014403601a00886, 0x5702a814802e01500906, 0x5902a814803201500906, 0x5e02b814803c01700906, 0x5e02c814803c01900906, 0x5e02d814803c01b00906, 0x5602a014c02c01400986, 0x5c02a014c03801400986, 0x5802b014c03001600986, 0x5e02b014c03c01600986, 0x5a02b015003401600a06, 0x5d02b815003a01700a06, 0x5d02d015003a01a00a06, 0x5d02e015003a01c00a06, 0x5702b015402e01600a86, 0x5802b015403001600a86, 0x5d02b815403a01700a86, 0x5c02c015403801800a86, 0x5c02c815403801900a86, 0x5d02e015403a01c00a86, 0x5e02b815803c01700b06, 0x5b02d015803601a00b06, 0x5e02d815803c01b00b06, 0x5f02e815c03e01d00b86, 0x5f02d016403e01a00c86, 0x62030818002401100806, 0x68030818003001100806, 0x6a030818003401100806]
private def coreWords_9 : List Nat := [0x67031018002e01200806, 0x69031018003201200806, 0x64031818002801300806, 0x68031818003001300806, 0x69031818003201300806, 0x67032018002e01400806, 0x6a032018003401400806, 0x6a034818003401900806, 0x65031018402a01200886, 0x6b031018403601200886, 0x68032818403001500886, 0x6d032818403a01500886, 0x6b034018403601800886, 0x6b035018403601a00886, 0x6d035018403a01a00886, 0x67032818802e01500906, 0x69032818803201500906, 0x6e033818803c01700906, 0x6e034818803c01900906, 0x6e035818803c01b00906, 0x66032018c02c01400986, 0x6c032018c03801400986, 0x68033018c03001600986, 0x6e033018c03c01600986, 0x6c034018c03801800986, 0x6c034818c03801900986, 0x6e034818c03c01900986, 0x67033019002e01600a06, 0x6a033019003401600a06, 0x6d033819003a01700a06, 0x6d035019003a01a00a06, 0x6d036019003a01c00a06, 0x67033019402e01600a86, 0x68033019403001600a86, 0x6d033819403a01700a86, 0x6c034019403801800a86, 0x6c034819403801900a86, 0x6d036019403a01c00a86, 0x6e033819803c01700b06, 0x6b034019803601800b06, 0x6b035019803601a00b06, 0x6e035819803c01b00b06, 0x6f036819c03e01d00b86, 0x6f03601a003e01c00c06, 0x6f03501a403e01a00c86, 0x6f03601a403e01c00c86, 0x6f03581a803e01b00d06, 0x6f03681a803e01d00d06, 0x6f03681b003e01d00e06, 0x7203881c002401100806, 0x7803881c003001100806, 0x7a03881c003401100806, 0x7703901c002e01200806, 0x7903901c003201200806, 0x7403981c002801300806, 0x7803981c003001300806, 0x7903981c003201300806, 0x7703a01c002e01400806, 0x7a03a01c003401400806, 0x7a03c81c003401900806, 0x7503901c402a01200886, 0x7b03901c403601200886, 0x7803a81c403001500886, 0x7d03a81c403a01500886, 0x7b03c01c403601800886, 0x7b03d01c403601a00886, 0x7d03d01c403a01a00886, 0x7703a81c802e01500906, 0x7903a81c803201500906, 0x7e03b81c803c01700906, 0x7e03c81c803c01900906, 0x7603a01cc02c01400986, 0x7c03a01cc03801400986, 0x7803b01cc03001600986, 0x7e03b01cc03c01600986, 0x7c03c01cc03801800986, 0x7c03c81cc03801900986, 0x7e03c81cc03c01900986, 0x7703b01d002e01600a06, 0x7a03b01d003401600a06, 0x7d03b81d003a01700a06, 0x7d03d01d003a01a00a06, 0x7d03e01d003a01c00a06, 0x7703b01d402e01600a86, 0x7803b01d403001600a86, 0x7d03b81d403a01700a86, 0x7c03c01d403801800a86, 0x7c03c81d403801900a86, 0x7d03e01d403a01c00a86, 0x7e03b81d803c01700b06, 0x7b03c01d803601800b06, 0x7b03d01d803601a00b06, 0x7e03d81d803c01b00b06, 0x3201880c004402101006, 0x3801880c005002101006, 0x3a01880c005402101006, 0x3701900c004e02201006, 0x3401980c004802301006, 0x3801980c005002301006, 0x3901980c005202301006, 0x3701a00c004e02401006, 0x3a01a00c005402401006, 0x3a01c80c005402901006, 0x3501900c404a02201086, 0x3b01900c405602201086, 0x3801a80c405002501086, 0x3d01a80c405a02501086, 0x3b01c00c405602801086, 0x3d01d00c405a02a01086, 0x3701a80c804e02501106, 0x3901a80c805202501106, 0x3e01c80c805c02901106, 0x3601a00cc04c02401186, 0x3c01a00cc05802401186, 0x3801b00cc05002601186, 0x3e01b00cc05c02601186, 0x3c01c00cc05802801186, 0x3c01c80cc05802901186, 0x3e01c80cc05c02901186, 0x3701b00d004e02601206]
private def coreWords_10 : List Nat := [0x3a01b00d005402601206, 0x3d01b80d005a02701206, 0x3d01d00d005a02a01206, 0x3d01e00d005a02c01206, 0x3701b00d404e02601286, 0x3801b00d405002601286, 0x3d01b80d405a02701286, 0x3c01c00d405802801286, 0x3c01c80d405802901286, 0x3d01e00d405a02c01286, 0x3e01b80d805c02701306, 0x3b01d00d805602a01306, 0x3e01d80d805c02b01306, 0x3f01e80dc05e02d01386, 0x3f01f00dc05e02e01386, 0x3f01e00e005e02c01406, 0x3f01d00e405e02a01486, 0x3f01e00e405e02c01486, 0x3f01e80e805e02d01506, 0x3f01e80f005e02d01606, 0x5d02e015005a02c01206, 0x5f02e815c05e02d01386, 0x47022010006e03401806, 0x5702a014006e03401806, 0x5a02a014007403401806, 0x5a02c814007403901806, 0x5d02a814407a03501886, 0x5802b015407003601a86, 0x5d02b815407a03701a86, 0x5d02e015407a03c01a86, 0x5b02c015807603801b06, 0x58028814009004102006, 0x5802a814409004502086, 0x5b02c014409604802086, 0x5f02e815c09e04d02386, 0x5f02e016009e04c02406, 0x5f02e016409e04c02486, 0x5f02f016409e04e02486, 0x5f02e816809e04d02506, 0x5f02f016c09e04e02586, 0x5f02e817009e04d02606, 0x7203881c00c406103006, 0x7803881c00d006103006, 0x7a03881c00d406103006, 0x7703901c00ce06203006, 0x7903901c00d206203006, 0x7403981c00c806303006, 0x7803981c00d006303006, 0x7903981c00d206303006, 0x7703a01c00ce06403006, 0x7a03a01c00d406403006, 0x7a03c81c00d406903006, 0x7503901c40ca06203086, 0x7b03901c40d606203086, 0x7803a81c40d006503086, 0x7d03a81c40da06503086, 0x7b03c01c40d606803086, 0x7b03d01c40d606a03086, 0x7d03d01c40da06a03086, 0x7703a81c80ce06503106, 0x7903a81c80d206503106, 0x7e03b81c80dc06703106, 0x7e03c81c80dc06903106, 0x7e03d81c80dc06b03106, 0x7603a01cc0cc06403186, 0x7c03a01cc0d806403186, 0x7803b01cc0d006603186, 0x7e03b01cc0dc06603186, 0x7c03c01cc0d806803186, 0x7c03c81cc0d806903186, 0x7e03c81cc0dc06903186, 0x7703b01d00ce06603206, 0x7a03b01d00d406603206, 0x7d03b81d00da06703206, 0x7d03d01d00da06a03206, 0x7d03e01d00da06c03206, 0x7703b01d40ce06603286, 0x7803b01d40d006603286, 0x7d03b81d40da06703286, 0x7c03c01d40d806803286, 0x7c03c81d40d806903286, 0x7d03e01d40da06c03286, 0x7e03b81d80dc06703306, 0x7b03c01d80d606803306, 0x7b03d01d80d606a03306, 0x7e03d81d80dc06b03306, 0x7f03e81dc0de06d03386, 0x7f03f01dc0de06e03386, 0x7f03d81e00de06b03406, 0x7f03e01e00de06c03406, 0x7f03d01e40de06a03486, 0x7f03e01e40de06c03486, 0x7f03f01e40de06e03486, 0x7f03e81e80de06d03506, 0x7f03f01ec0de06e03586, 0x7f03e81f00de06d03606, 0x61030004402000100006, 0x62030004802000200006, 0x63030004c02000300006, 0x64030005002000400006, 0x67030005c02000700006, 0x68030006002000800006, 0x6a030006802000a00006, 0x62030804802200200086, 0x65030805402200500086, 0x68030806002200800086, 0x6a030806802200a00086, 0x35818403601100085, 0x6d030807402200d00086, 0x65031005402400500106, 0x67031005c02400700106, 0x69031006402400900106, 0x35818803601200105, 0x6e031007802400e00106, 0x64031805002600400186, 0x66031805802600600186, 0x68031806002600800186, 0x6c031807002600c00186, 0x6e031807802600e00186, 0x66032005802800600206]
private def coreWords_11 : List Nat := [0x67032005c02800700206, 0x6a032006802800a00206, 0x6c032007002800c00206, 0x6d032007402800d00206, 0x66032805802a00600286, 0x67032805c02a00700286, 0x6c032807002a00c00286, 0x6d032807402a00d00286, 0x67033005c02c00700306, 0x68033006002c00800306, 0x6a033006802c00a00306, 0x35819803601600305, 0x6e033007802c00e00306, 0x6d033807402e00d00386, 0x6e033807802e00e00386, 0x6f033807c02e00f00386, 0x3581a003601800405, 0x6c034007003000c00406, 0x6f034007c03000f00406, 0x6a034806803200a00486, 0x6c034807003200c00486, 0x6e034807803200e00486, 0x6f034807c03200f00486, 0x3581a803601a00505, 0x6d035007403400d00506, 0x6f035007c03400f00506, 0x3701ac03c01b00705, 0x3781ac03e01b00785, 0x6d036007403800d00606, 0x6f036007c03800f00606, 0x6f036807c03a00f00686, 0x6f037007c03c00f00706, 0x71038004402000100006, 0x72038004802000200006, 0x73038004c02000300006, 0x74038005002000400006, 0x78038006002000800006, 0x79038006402000900006, 0x7a038006802000a00006, 0x72038804802200200086, 0x75038805402200500086, 0x78038806002200800086, 0x7a038806802200a00086, 0x3d81c403601100085, 0x7d038807402200d00086, 0x75039005402400500106, 0x77039005c02400700106, 0x79039006402400900106, 0x3d81c803601200105, 0x7e039007802400e00106, 0x74039805002600400186, 0x76039805802600600186, 0x78039806002600800186, 0x79039806402600900186, 0x7c039807002600c00186, 0x7e039807802600e00186, 0x7603a005802800600206, 0x7703a005c02800700206, 0x7a03a006802800a00206, 0x7c03a007002800c00206, 0x7d03a007402800d00206, 0x7603a805802a00600286, 0x7703a805c02a00700286, 0x7903a806402a00900286, 0x7c03a807002a00c00286, 0x7d03a807402a00d00286, 0x7703b005c02c00700306, 0x7803b006002c00800306, 0x7a03b006802c00a00306, 0x3d81d803601600305, 0x7e03b007802c00e00306, 0x7d03b807402e00d00386, 0x7e03b807802e00e00386, 0x3d81e003601800405, 0x7c03c007003000c00406, 0x7a03c806803200a00486, 0x7c03c807003200c00486, 0x7e03c807803200e00486, 0x3d81e803601a00505, 0x7d03d007403400d00506, 0x3f01ec03c01b00705, 0x7d03e007403800d00606, 0x31018008404000100006, 0x32018008804000200006, 0x33018008c04000300006, 0x34018009004000400006, 0x37018009c04000700006, 0x3a01800a804000a00006, 0x32018808804200200086, 0x35018809404200500086, 0x3801880a004200800086, 0x3a01880a804200a00086, 0x1d80c405602100085, 0x3d01880b404200d00086, 0x37019009c04400700106, 0x3901900a404400900106, 0x1d80c805602200105, 0x3e01900b804400e00106, 0x34019809004600400186, 0x36019809804600600186, 0x3901980a404600900186, 0x3c01980b004600c00186, 0x3e01980b804600e00186, 0x3601a009804800600206, 0x3701a009c04800700206, 0x3a01a00a804800a00206, 0x3c01a00b004800c00206, 0x3d01a00b404800d00206, 0x3601a809804a00600286, 0x3901a80a404a00900286, 0x3c01a80b004a00c00286, 0x3701b009c04c00700306, 0x3a01b00a804c00a00306, 0x1d80d805602600305, 0x3e01b00b804c00e00306, 0x3f01b80bc04e00f00386, 0x3c01c00b005000c00406, 0x3f01c00bc05000f00406, 0x3a01c80a805200a00486, 0x3c01c80b005200c00486]
private def coreWords_12 : List Nat := [0x3e01c80b805200e00486, 0x3f01c80bc05200f00486, 0x3d01d00b405400d00506, 0x3f01d00bc05400f00506, 0x1f00ec05c02b00705, 0x1f80ec05e02b00785, 0x3d01e00b405800d00606, 0x3f01e00bc05800f00606, 0x3f01e80bc05a00f00686, 0x3f01f00bc05c00f00706, 0x7103801840c000100006, 0x7203801880c000200006, 0x73038018c0c000300006, 0x7403801900c000400006, 0x77038019c0c000700006, 0x7803801a00c000800006, 0x7903801a40c000900006, 0x7a03801a80c000a00006, 0x7203881880c200200086, 0x7503881940c200500086, 0x7803881a00c200800086, 0x7a03881a80c200a00086, 0x3d81c40d606100085, 0x7d03881b40c200d00086, 0x7503901940c400500106, 0x77039019c0c400700106, 0x7903901a40c400900106, 0x3d81c80d606200105, 0x7e03901b80c400e00106, 0x7403981900c600400186, 0x7603981980c600600186, 0x7803981a00c600800186, 0x7903981a40c600900186, 0x7c03981b00c600c00186, 0x7e03981b80c600e00186, 0x7603a01980c800600206, 0x7703a019c0c800700206, 0x7a03a01a80c800a00206, 0x7c03a01b00c800c00206, 0x7d03a01b40c800d00206, 0x7603a81980ca00600286, 0x7703a819c0ca00700286, 0x7903a81a40ca00900286, 0x7c03a81b00ca00c00286, 0x7703b019c0cc00700306, 0x7803b01a00cc00800306, 0x7a03b01a80cc00a00306, 0x3d81d80d606600305, 0x7e03b01b80cc00e00306, 0x7d03b81b40ce00d00386, 0x7e03b81b80ce00e00386, 0x7f03b81bc0ce00f00386, 0x3d81e00d606800405, 0x7c03c01b00d000c00406, 0x7f03c01bc0d000f00406, 0x7a03c81a80d200a00486, 0x7c03c81b00d200c00486, 0x7e03c81b80d200e00486, 0x7f03c81bc0d200f00486, 0x3d81e80d606a00505, 0x7d03d01b40d400d00506, 0x7f03d01bc0d400f00506, 0x3f01ec0dc06b00705, 0x3f81ec0de06b00785, 0x7d03e01b40d800d00606, 0x7f03e01bc0d800f00606, 0x7f03e81bc0da00f00686, 0x7f03f01bc0dc00f00706, 0x57028011c08001700806, 0x52028810808201200886, 0x55028811408201500886, 0x5d028813408201d00886, 0x59029012408401900906, 0x54029811008601400986, 0x59029812408601900986, 0x5e029813808601e00986, 0x5602a011808801600a06, 0x5c02a013008801c00a06, 0x5d02a013408801d00a06, 0x5602a811808a01600a86, 0x5902a812408a01900a86, 0x5c02a813008a01c00a86, 0x5b02b012c08c01b00b06, 0x5f02b813c08e01f00b86, 0x5f02c013c09001f00c06, 0x5a02c812809201a00c86, 0x5f02c813c09201f00c86, 0x5f02d013c09401f00d06, 0x5d02e013409801d00e06, 0x7103801840c001100806, 0x7203801880c001200806, 0x73038018c0c001300806, 0x7403801900c001400806, 0x77038019c0c001700806, 0x7803801a00c001800806, 0x7903801a40c001900806, 0x7a03801a80c001a00806, 0x7203881880c201200886, 0x7503881940c201500886, 0x7803881a00c201800886, 0x7a03881a80c201a00886, 0x7d03881b40c201d00886, 0x7503901940c401500906, 0x77039019c0c401700906, 0x7903901a40c401900906, 0x7e03901b80c401e00906, 0x7403981900c601400986, 0x7603981980c601600986, 0x7803981a00c601800986, 0x7903981a40c601900986, 0x7c03981b00c601c00986, 0x7e03981b80c601e00986, 0x7603a01980c801600a06, 0x7703a019c0c801700a06, 0x7a03a01a80c801a00a06, 0x7c03a01b00c801c00a06, 0x7d03a01b40c801d00a06, 0x7603a81980ca01600a86, 0x7703a819c0ca01700a86, 0x7803a81a00ca01800a86]
private def coreWords_13 : List Nat := [0x7903a81a40ca01900a86, 0x7c03a81b00ca01c00a86, 0x7d03a81b40ca01d00a86, 0x7703b019c0cc01700b06, 0x7803b01a00cc01800b06, 0x7a03b01a80cc01a00b06, 0x7e03b01b80cc01e00b06, 0x7c03c01b00d001c00c06, 0x7a03c81a80d201a00c86, 0x7d03e01b40d801d00e06, 0x5102800c406002101006, 0x5302800cc06002301006, 0x5402800d006002401006, 0x5202880c806202201086, 0x5502880d406202501086, 0x5502900d406402501106, 0x5602980d806602601186, 0x5c02980f006602c01186, 0x5602a00d806802601206, 0x5602a80d806a02601286, 0x5c02a80f006a02c01286, 0x5f02f013c09c02f01706, 0x5602a811808a03601a86, 0x1c00c001000004, 0x1c40c201100084, 0x1c80c401200104, 0x1cc0c601300184, 0x1d00c801400204, 0x1d40ca01500284, 0x1d80cc01600304, 0x1dc0ce01700384, 0x1e00d001800404, 0x1e40d201900484, 0x1e80d401a00504, 0xf606b00d83, 0x1f00d801c00604, 0x1f40da01d00684, 0x1f80dc01e00704, 0x1fc0de01f00784, 0x14008003001004, 0x14408203101084, 0x14808403201104, 0x14c08603301184, 0x15008803401204, 0x15408a03501284, 0x15808c03601304, 0x15c08e03701384, 0x17009803c01604, 0x17c09e03f01784, 0x2f81f82, 0x10003f01783, 0x10102e81f03, 0x20207d02e84084, 0x20610403d01684, 0x20a10603c01604, 0x10702b81d83, 0x6f83f82, 0x13e07f03783, 0xff06f84f83, 0x13f06e83f03, 0x27e14007e03704, 0x27e0fd06e85004, 0x14106d83e83, 0x28214207d03684, 0x2820fb06d85084, 0x14306c83e03, 0x28614407c03604, 0x2860f906c85104, 0x14506b83d83, 0x28a14607b03584, 0x28a0f706b85184, 0x14706a83d03, 0x4f82f82, 0x1fa05f02783, 0x1fb04e82f03, 0x3f61fc05e02704, 0x1fd04d82e83, 0x2f81f82, 0x33403f01783, 0x7f02f8cd03, 0x33502e81f03, 0x66a33603e01704, 0x66a07d02e8cd84, 0x33702d81e83, 0x66e33803d01684, 0x33902c81e03, 0x67233a03c01604, 0x33b02b81d83, 0xf80f82, 0x3f201f00783, 0x3f00f8fc83, 0x3f300e80f03, 0x7e63f401e00704, 0x7e603d00e8fd04, 0x3f500d80e83, 0x7ea03b00d8fd84, 0x3f700c80e03, 0x4b001f00783, 0x9624b201e00704, 0x4b300d80e83, 0x96603b00d92d04, 0x4b500c80e03, 0x9e401f00783, 0x9e500e80f03, 0x13ca9e601e00704, 0x9e700d80e83, 0xe80682, 0xae200e00683, 0x1d00dab883, 0x15c6ae400e00684, 0x15c601d00dab904, 0x57280642, 0xae557300603, 0xae757400603, 0xae900a80483, 0x15d2aea00a00484, 0x15d2015009aba84, 0x15d6aec00a00484, 0x15d6015009abb04, 0xaed00680283]
private def coreWords_14 : List Nat := [0x15daaee00600284, 0x15da00d005abb84, 0x15deaf000600284, 0x15de00d005abc04, 0xaf100480103, 0x15e2af200400104, 0x15e2009002abc84, 0xaf300380083, 0x15e6af400300084, 0x15e6007001abd04, 0x15eaaf600400104, 0x15ea009002abd84, 0x15eeaf800300084, 0x15ee007001abe04, 0xaf901e80e83, 0x15f2afa01e00e84, 0x15f203d01dabe84, 0x15f6afc01e00e84, 0x15f603d01dabf04, 0xafd01c80d83, 0x15fa03901babf84, 0x15fe03901bac004, 0xb0101a80c83, 0x1602b0201a00c84, 0x1602035019ac084, 0x1606b0401a00c84, 0x1606035019ac104, 0xb0501680a83, 0x160ab0601600a84, 0x160a02d015ac184, 0x160eb0801600a84, 0x160e02d015ac204, 0xb0901480903, 0x1612b0a01400904, 0x1612029012ac284, 0xb0b01380883, 0x1616b0c01300884, 0x1616027011ac304, 0x161ab0e01400904, 0x161a029012ac384, 0x161eb1001300884, 0x161e027011ac404, 0xb1102e81683, 0x1622b1202e01684, 0x1626b1402e01684, 0xb1502c81583, 0xf80402, 0xba000f00403, 0x1f008ae803, 0xba100e80083, 0x1742ba200e00084, 0x174201d001ae884, 0xba300d80183, 0x1746ba400d00184, 0x174601b003ae904, 0xba500a80303, 0x174aba600a00304, 0x174a015006ae984, 0xba700980283, 0x174eba800900284, 0x174e013005aea04, 0x1752baa00f00404, 0x175201f008aea84, 0xbab00780003, 0x1756bac00700004, 0x175600f000aeb04, 0x175abae00a00304, 0x175a015006aeb84, 0x175ebb000900284, 0x175e013005aec04, 0x1762bb200d00184, 0x176201b003aec84, 0x1766bb400e00084, 0x176601d001aed04, 0x176abb600700004, 0x176a00f000aed84, 0xbb701f80c03, 0x176ebb801f00c04, 0x176e03f018aee04, 0xbb901e80883, 0x1772bba01e00884, 0x177203d011aee84, 0xbbb01d80983, 0x1776bbc01d00984, 0x177603b013aef04, 0xbbd01a80b03, 0x177abbe01a00b04, 0xbbf01980a83, 0xc5e00f00403, 0xc5f00e80183, 0x18bec6000e00184, 0xc6100d80083, 0x18c2c6200d00084, 0x18c201b001b1884, 0x63180642, 0xc6363200603, 0xc6563300603, 0xc6700a80283, 0x18ce015005b1a04, 0xc6900980303, 0x18d2c6a00900304, 0x18d2013006b1a84, 0x18d6c6c00f00404, 0xc6d00780003, 0x18da00f000b1b84, 0x18dec7000900304, 0x18de013006b1c04, 0x18e2015005b1c84, 0xc7300480103, 0x18e6c7400400104, 0x18e6009002b1d04, 0x18eac7600e00184, 0x18eec7800400104, 0x18ee009002b1e04, 0x18f2c7a00d00084, 0x18f201b001b1e84, 0x18f600f000b1f04, 0xc7d01f80c03, 0x18fac7e01f00c04, 0x18fa03f018b1f84]
private def coreWords_15 : List Nat := [0xc7f01e80983, 0x18fec8001e00984, 0xc8101d80883, 0x190203b011b2084, 0xc8301c80d83, 0x1906c8401c00d84, 0x190603901bb2104, 0x190ac8601c00d84, 0x190a03901bb2184, 0xc8701a80a83, 0x190ec8801a00a84, 0x1912c8a01900b04, 0x1916c8c01f00c04, 0x191603f018b2304, 0x191ac8e01700804, 0x191a02f010b2384, 0x191ec9001900b04, 0x1922c9201a00a84, 0xc9301480903, 0x1926c9401400904, 0x1926029012b2504, 0x192ac9601e00984, 0x192ec9801400904, 0x192e029012b2604, 0x193203b011b2684, 0x1936c9c01700804, 0x193602f010b2704, 0xc9d02f81403, 0xf80382, 0xd5c00f00383, 0x1abad5e00e00684, 0x1aba01d00db5784, 0x1abed6000e00684, 0x1abe01d00db5804, 0x1ac2d6200c00104, 0xd636b200203, 0xd6500a80303, 0x1acad6600a00304, 0x1ace013005b5a04, 0xd6900880003, 0x1ad2d6a00800004, 0x1ad2011000b5a84, 0x1ad6d6c00f00384, 0x1adad6e00a00304, 0x1ade013005b5c04, 0xd716b900203, 0xd7300380083, 0x1ae6007001b5d04, 0x1aead7600c00104, 0x1aee007001b5e04, 0x1af2d7a00800004, 0xd7b01f80b83, 0xe5a00f00383, 0x1f007b9683, 0xe5b00c80203, 0x1cb6e5c00c00204, 0x1cb6019004b9704, 0xe5d72f00103, 0xe5f00a80283, 0x1cbee6000a00284, 0x1cbe015005b9804, 0xe6100980303, 0x1cc2e6200900304, 0x1cc2013006b9884, 0xe6300880003, 0x1cc6011000b9904, 0x1ccae6600f00384, 0x1cca01f007b9984, 0x1ccee6800900304, 0x1cce013006b9a04, 0x1cd2e6a00a00284, 0x1cd2015005b9a84, 0x1cd6e6c00c00204, 0x1cd6019004b9b04, 0xe6d73700103, 0x1cde011000b9c04, 0xe7101f80b83, 0x1ce2e7201f00b84, 0x1ce203f017b9c84, 0xe7301c80a03, 0x1ce6e7401c00a04, 0xe7501b80903, 0x1ceae7601b00904, 0x1cea037012b9d84, 0xe7701a80a83, 0x1ceee7801a00a84, 0xe7901980b03, 0xf80002, 0xf1800f00003, 0x1f000bc603, 0xf1900e80183, 0x1e32f1a00e00184, 0x1e3201d003bc684, 0xf1b00d80083, 0x1e36f1c00d00084, 0x1e3601b001bc704, 0x1e3af1e00c00104, 0xf1f79000203, 0xf2100880383, 0x1e42f2200800384, 0x1e42011007bc884, 0x1e46f2400800384, 0x1e46011007bc904, 0xf2579300203, 0x1e4ef2800e00184, 0x1e4e01d003bca04, 0x1e52f2a00c00104, 0x1e5601b001bcb04, 0x1e5af2e00f00004, 0x1e5a01f000bcb84, 0xf2f01f80803, 0x1e5e03f010bcc04, 0xf3101e80983, 0x1e62f3201e00984, 0xf3301d80883, 0xf80002, 0xfd600f00003, 0x1f000bf583, 0xfd700e80083, 0x1faefd800e00084]
private def coreWords_16 : List Nat := [0x1fae01d001bf604, 0xfd900d80183, 0x1fb2fda00d00184, 0x1fb201b003bf684, 0xfdb00c80203, 0x1fb6fdc00c00204, 0x1fb6019004bf704, 0xfdd7ef00103, 0xfdf00a80483, 0x1fbefe000a00484, 0x1fc2fe200a00484, 0xfe300880383, 0x1fc6fe400800384, 0x1fc6011007bf904, 0x1fcafe600800384, 0x1fca011007bf984, 0xfe700680283, 0x1fcefe800600284, 0x1fce00d005bfa04, 0x1fd2fea00600284, 0x1fd200d005bfa84, 0x1fd6fec00c00204, 0x1fd6019004bfb04, 0x1fda01b003bfb84, 0xfef7f800103, 0x1fe2ff200e00084, 0x1fe201d001bfc84, 0x1fe6ff400f00004, 0x1fe601f000bfd04, 0xff501f80803, 0x1feaff601f00804, 0x1fea03f010bfd84, 0xff701e80883, 0x1feeff801e00884, 0x1fee03d011bfe04, 0x1ff2ffa01d00984, 0x1ff203b013bfe84, 0xffb01c80a03, 0x1ff6ffc01c00a04, 0x1ffa037012bff84, 0x1fff00001a00c84, 0x200300201a00c84, 0x2006031017c0104, 0x200a031017c0184, 0x200f00801600a84, 0x201300a01600a84, 0x201700c01c00a04, 0x201b00e01d00984, 0x201e037012c0404, 0x202203d011c0484, 0x202603f010c0504, 0x202b01602f01004, 0x101702e81083]
private def coreWords : List Nat := coreWords_0 ++ coreWords_1 ++ coreWords_2 ++ coreWords_3 ++ coreWords_4 ++ coreWords_5 ++ coreWords_6 ++ coreWords_7 ++ coreWords_8 ++ coreWords_9 ++ coreWords_10 ++ coreWords_11 ++ coreWords_12 ++ coreWords_13 ++ coreWords_14 ++ coreWords_15 ++ coreWords_16
private def coreClauses := coreWords.map fun w => (unpackEntry 0 13 w).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem coreEq : makeRecipeCore 127796308 0 ps109 [(11, false)] 1973 c109_n12input = coreClauses := by decide +kernel

private def tree0 : Clauses := loadBalancedAux (coreClauses.headD (0,0)) 12 coreClauses

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tree0Valid {v} (hv : ∀ c ∈ makeRecipeCore 127796308 0 ps109 [(11, false)] 1973 c109_n12input, CheckpointKernel.validCl v c) :
    tree0.All (CheckpointKernel.validCl v) := by
  rw [coreEq] at hv
  unfold tree0
  exact loadBalancedAux_all (hv _ (by decide +kernel)) _ _ hv

private def patchWords0_0 : List Nat := [0xf802c2001, 0xf80342004, 0xe80242009, 0x7083f01f40e600d00086017, 0xe80442023, 0x39c4036011004807802400e00600189066, 0x6e836c1aa0c303e8174607e, 0x1ca0ec01a00c0058014008003080b3, 0xd306480241b80c4061000870b5, 0x5041f40f8075032850b6, 0x3707c03c81d00e601c009870b8, 0x1f20f307682341680b205500e00680320150098c0ba, 0xf7079838c02a00d005801415403601a00c805802a0120088f0bb, 0x17809c1a80c200a000860be, 0x79838c01600105200c80540240110080a0bf, 0x6c835419a024011008060c0, 0x1e60e305a0280068032011008080c2, 0x69835018401a00a000860c3, 0x6e83441bc01e00d005060c4, 0x3fc1c60e105f80a004c024011008090c5, 0xd906a8334184024011008070c6, 0xa801c19c0ca062001060ca, 0x1e80b404201e00d006060cb, 0x6e83041f40f800d006060cc, 0x7b83cc1c609300a801406c0340120088a146, 0xf907a83cc1da0b3009802c0120aa01c00d006402c01500a0f14a, 0x1b80cc1f40ee07400b8614c, 0x18e0c107e03e81f001e00e00688158, 0xb404a01e00d0060515a, 0x7f838c1cc02c0140098615d, 0xdd01e808403c01c00c004801c0060020000b164, 0x440120dc0620038516a, 0xfd01e80a40420d406403007172, 0xc805402200b004800c6178, 0xb801e00e004801c00c00300108199, 0x1be0cb06281fc0c404a0220108819e, 0x7f83f41c00d406803181840c001a0080a1ce, 0x3741b20cf06383140de04000e006001c0060020000d1dd, 0x6d8314058026006001861eb, 0x35c18e0fa07703a85203, 0xfd07103801a80d00610300720d, 0x3741b60c301e836003c01c00c004801c0060020000d238, 0x7e83841ba03d06c03401840c00100060a23d, 0x6b83241e40ea01900a86260, 0xfd07080b41d40e201d00a8726b, 0x33418201e00d00605289, 0x6a0fc07300980380180080018828b, 0x3741dc0ec07503a01cc0ce0660318928d, 0x36c19c0ca06100b805802a0120088928e, 0x3b069034018c0c001300807291, 0x6a831c18002e01200806292, 0x7f83841aa0d3068824407c0340190080a293, 0x1380d806001e00800086296, 0x15da00d005abc04297, 0x16808407401e00d00606298, 0xc7061807803801a00800387299, 0x1f20e507183841320240110080829a, 0x32c1920c300f0070529c, 0x16001048020806002a0110080829d, 0x1960c100f0070429e, 0x7c83941c60b900580040540240110080a29f, 0x3c41f80f206a0348078034019009092a0, 0x6b83041f40f8075032862a1, 0x19e0c3052028005c024011008082a2, 0x1f80fa06e00e803c01c00d004882a7, 0x579802400e005001abe062a8, 0xc107e03e81f00ea00f007072a9, 0xdd06a830419403801800a872aa, 0x1f20ef072838413202e012008082ab, 0x7f83d41e60f107682b407c03401900c0a2ac, 0x7602d00d80341f80f6076039882ae, 0xfb07982f81740b8059026072af, 0x6f03681b001e00e006862b0, 0x15d201f004805042b4, 0x6b830407403800d006062b9, 0x1b20c505902a8070032015009082ba, 0x1a20cf05602a806002e01600a882c2, 0x36c1820fc07b007052c3, 0xbc04e0f6071000852c6, 0xdc04e0fa07703a852c9, 0x6d835c1e40e6070030062cb, 0x1b60d105c02a807403801800a882cf, 0x7800c1f80f2073007062d1, 0x7c83b415600b004801c07002c0140098a2d2, 0x1f20ef072838417202e012008082d3, 0x1f20e50718384172024011008082d4, 0x7d83941c20bb007800c05c0240110080a2d8, 0x880241f80f2072007062dd, 0x1b80bc070018009001862e6, 0x7b83cc1dc01a007002062e8, 0x3fc1d203f01e80a452e9, 0x3f01b80a41a40ca06200a872eb, 0x880241b80d2062007062ec, 0xae9006802c012af206e034818801c00a0048b2ee, 0x7983b407402200d000862ef, 0x3ac1c20fc076007053ed, 0x3901c40e006e035803c01c00d003093f0, 0x1cea03501380a843f1, 0x31c18a03e01d00d053f8, 0xc506d035007c03a01a00a073f9, 0x18a0da01f00e807003401500a083fa, 0x27e0dd06d834018c036012001083fe, 0x1fa0e006a03401900c0018008083ff, 0xdd06180f41a00c601c00987400, 0x6e832c19803401600a06403, 0x1be0cb062830c0fe04a02201088404, 0xf801e00e004801c00c00300108405, 0x1be0db06281940f005e02d01608406, 0x3e01d803c01c0060010640b, 0x1ba0db06181f40ba03801800a8840f, 0x1be0c503e01b803c01c0070010841a, 0x2e015803c01c0060010641f, 0x6f837418603801400986420, 0x3e41be0dd06d835c1960c302e807803800e0060010d426, 0x1ae0cf03b815c0f406a02d0128842a, 0x7c037007803800e0060010742f, 0x3f41d60e306e836c0ba07a03501889430, 0x7f83f41c603801400986466, 0x520de06b00f807001e00c004884bb, 0x6e830c1b403a01c00a064bd]
private def patchWords0_1 : List Nat := [0xff07383801880c200f007074cf, 0x3fc1f80e600e004801c00c003001094d0, 0x1fa0e101e808444d1, 0xff07e838c1f403a01c00a074d2, 0xdf06e832c1b403a01a00a074d6, 0x6d834c1f80f607603706505, 0x1f801e00e004801c00c00300108523, 0x1fa0dd03e817407a01e00e0060858c, 0x37c1ba0cb07803801a00c406000d005802800f0070d597, 0x1fc0fc00f007045e3, 0x6e830c18c038014009865e4, 0x1fa0dd06180f40420da00f007085e7, 0xff07e83801b00d006503081800340140080b5e9, 0x7f83b41c00c4061030065ea, 0x3741b603d01083f818402200f007095eb, 0x8c03603c0130078038012006001895ec, 0x7f83f41ce0e006a030818003801800a8a5ed, 0xff073835819c0c4007001075ee, 0xfe01f007835f0, 0xff07e838c1cc038014009875f2, 0x6f83141b801c006001865f3, 0xdd06d036007403801500a075f5, 0x1fa0e306c83f818803a01c00a004c01e0070010c5f6, 0x1fa0e006803201840c00140080863e, 0x2200906e007802400e00600188646, 0x3f41ea03801800a8564a, 0x1fe0e702b811c0b801e00e0038864b, 0x7e83841ba0d501c00a8664c, 0xfd06e80f41c40e0068030818003a0150088b64d, 0x1ce20dd06d809c1fc0c600f0010864e, 0x7e83c41c00340140080664f, 0x9f03f82651, 0x7f838c1980c600600186663, 0x3f41e20e102e80f404607003101809664, 0xae400e00683683, 0x1d00dab903684, 0xdd06d830c0fa05d01e80847685, 0xfa05d01e80c40c406002101008686, 0xe800826c1, 0xbb701faee036de, 0xd80141f80ec073001866e9, 0xdd06d80f40460c2015009804001e00e004801c00c0030010f75a, 0xdd06d80f40460d4061009804001e00e004801c00c0030010f75b, 0x1fe0fd06e836c07a02306c03281840340130080c75c, 0x1fe0fd01383e81f00ea06c032018c0300150088c75d, 0xf406a0d80680328575e, 0x3a01b00f00184762, 0xe300980441f40e800d0060777b, 0xdd06d830c0fa05d01e8080777e, 0x3741860fa07c03a01cc02e01400809784, 0xf407603507c03c81d80ea0660328978b, 0x7f83a41f801c00900106790, 0x34c18602e01600a0579e, 0x1fc0fc07d03e047b5, 0xd83781b80d6068007867b6, 0x980441f40ee074006867b7, 0x6e830c1f00e800c002067b8, 0xe0de06b035003c018004001087b9, 0xf801c1d40e4071001067ba, 0xf40520f0075038857bb, 0x720fc076039007801c006001087bc, 0xdd07d03e01d40e206d032877bd, 0x460fc07c039804c01c00c001887be, 0x738837819c02e00f003867bf, 0x7c1f80ec073001857c0, 0x1fe01b07e03e81f00ec07303681b00c800c0018c7c1, 0x6a834418000e002000067c2, 0x7983a41c40d6068030867c3, 0xe5b00cb97037c4, 0xf907483941f80f6076039877c5, 0x6c835418000e002000067c6, 0xf40420fa07c03a857c7, 0x6d83141f80ec073037067c8, 0x3e01b00383b01d4018004001087c9, 0x1f80841d80ea006002867ca, 0xaf901e80c437cb, 0x520f0075038807c01e00e004887cc, 0xd80f807801e00e004867cd, 0x6c8354184004001000067ce, 0xa801c03c018004001067cf, 0xdd06f034803c01800a004877d0, 0x1f809c1d40e4071009067d1, 0xd906b832c05c028007002077d2, 0x3f01d80941e00ec07300c077d3, 0x3b01b83e01e00ec07303381880c00180080b7d4, 0x720fc07a03c806401c00a004887d5, 0xec0660d6068033057d6, 0x1ba0fa07c03881b401a00c000887d7, 0x1e805401e00d005801406001a00c0018a7d8, 0x1d80dc1a40c6060008067d9, 0x1fa0e106c034019403a01a00a087da, 0x13f0a003f037db, 0x3b01b83f01e80f2068031818001c00a0048b7dc, 0xff07b83a41f801c009001077dd, 0x6e83241f40ea071036867de, 0x3f41ba07d02e80f41b402000f007097df, 0x1f80f40520ea072038867e0, 0x1fa0e106d0360190030015008887e1, 0x6a83441b801c007001067e2, 0x6c835c1aa00e002000067e3, 0xaf300f801c37e4, 0x1da0e107e03e847e5, 0x574807c1f80ec073002067e6, 0x7e83a41c0030011008067e7, 0xdd06d830c1bc01e00c004077e8, 0xec0420fc07b007057e9, 0x6e836c1a60c307703b01d40de00f0050a7ea, 0x1e805401e00d00580c003c01a00c0018a7eb, 0x66830c1b401e00d006067ec, 0xe406a01c007001057ed, 0x7c83d41c20fc00e001067ee, 0x7a83c41f801c007001067ef, 0x7983f01c801c007001067f0, 0x7e0390038012007001067f1, 0x6c00a0fc076039857f2, 0x1b78d03f01d80e600e001877f3, 0x1c80dc0660ce064030067f4, 0x7f83cc1d20fc00e001067f5, 0xf40460ec074039807401e00d006097f6, 0x33018809419c0c8060008077f7]
private def patchWords0_2 : List Nat := [0x7a015007803401603000d006087f8, 0x1c808c1f80ec073009867f9, 0x3d01580941f40f407603a077fa, 0x3d07a03b01d00e601600a004800e0050010b7fb, 0x6c0020fc07b03b057fc, 0x3701e0090038012007001077fd, 0x360130038078038014005000887fe, 0xfc076027002000857ff, 0x16808c06801e00a00486800, 0x6e83441860c103e81746801, 0x15600b004801c00202801300808802, 0xec05a01200200005803, 0x2507d03e01d00e601c00a07804, 0xfd03e817407a02306a03401900c20600080b805, 0x7a83741b60c707c03a81c80de00f0050a806, 0xfc04e0ea07203885807, 0x1101f00f006402e00f00707808, 0x1fa0e0064030006002801100808809, 0x1fa0fb03e81740f006802c0120880a, 0x3f41c20da06c0328580b, 0xfd07003601a00ca06403000680280110080b80c, 0x7e80f41b40d806803281900c00110080a80d, 0x4601b01e00780380120060018880e, 0xfa05d01e80ec0f006802c0120880f, 0x5a02b011806c03c01c00a00488810, 0x1ee0d7065808c1f00e601400808811, 0x7e838c1f403a01c00a06812, 0x1580a403601e00e00486813, 0x1d80dc05a0d206303006814, 0x15806c1d80e807300b003c01c00a0048a815, 0xf706e830c1f00e606903187816, 0x3e817407a03b01a808c6817, 0x6e83541f00ea01c00a86818, 0xdd068832c0fa05d03101087819, 0x3f41e80e006a03201840c00140080981a, 0x7e02f01e007002400c0030010881b, 0x1fa0e106d035019003801800a8881c, 0x3f41ba03d06d03501840c00110080981d, 0x7e80f41b40d806a03401940c20110080a81e, 0x3f41f20e006d03501900300110080981f, 0x1e80c41b40d406100886820, 0x7e80f41c00d806803281840c00110080a821, 0x7e83801b00d006500d00600280110080a822, 0xfa05d01e80e40e006a02801288823, 0x1ba0c903e81740e806002a01008824, 0x7e83740fa05d01e80841a802200f0070a825, 0x6e836c1b20c903e81746826, 0x6c02200900f006002400e00600189827, 0x18602306c035019003e01c00d005001e00c0048c828, 0xfd06e836c07a023010830803c0180090018b829, 0x18602306c030007c03801400780300120030000c82a, 0x1f808c1d80e807300a0682c, 0xe301183e01d003e01c00a003c0180090018b82d, 0xdb066830c1b001e00c0048782f, 0x1fa0f906e836c07a02106100888830, 0xfb07c83b41c001200200007831, 0x6e80f41e80ec07403601a00cc01600a0a832, 0x3741b603d010836018402200f00700300120070010d833, 0xfd07d83cc1d80d606803307834, 0x6d833418001200200006836, 0x1e60e506e836c07a0ec07403981a80cc06100e807002a01400890837, 0x1e60db07a03b01d00e606a034019803a01a00a0c838, 0x1fa03d01083501900c206000c0883a, 0x1fe0e503e01b803c01c0070010883b, 0x1fe0e506c833c0f006e030007803000e0020000c83d, 0xd906783140fc07803b007803000e0020000b83e, 0x4101f80f406e02100f00707840]
private def patchWords0 : List Nat := patchWords0_0 ++ patchWords0_1 ++ patchWords0_2
private def patch0 : Patch := patchWords0.map (unpackEntry 12 13)
private def chunkGoal0 : Prop :=
  ∀ (v : Nat → Bool), tree0.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch0, CheckpointKernel.validCl v e.2

private def chunkCheck0 (trace : List Nat) : Bool :=
  checkChunk 12 4095 96 768 tree0
    (CheckpointKernel.BitStream.mk 0 0 trace) patch0

theorem chunkSound0 {trace} (h : chunkCheck0 trace = true) : chunkGoal0 :=
  fun _ => checkChunk_all h

private def tree1 : Clauses := applyPatch tree0 patch0
private def patchWords1_0 : List Nat := [0xdd01e83f01b001e00e005002400e0060010b062, 0x6c02200906e007802801200700309064, 0x1fa0dd06c81f40be05702280f406a058014007802801200600110071, 0x18a01b06e00f803c01c00c005002400e0020000c082, 0x6280fc1b801e00e005002400e0060010a08e, 0x7e837407e037017809403c01c00c005002400e0060010e09c, 0xac04e03400f0050509f, 0x3f41ba03d010836018001e00e005002400e0060010d0a0, 0xfd06e80fc07a00b00080d003c01c00c005002400c0030010f0c2, 0x1fa0dd03e817407e037017809403200b004801c00600100a00390155, 0xdd01e806c03c01c00c004801c0060020000b164, 0x6e836c1b20cb03e8174616b, 0x18a03d06e036003c01c00c004801c0060020000c170, 0x5402200b004800c5178, 0x3f41a603d01383801b00d006500e004001e00c0048d179, 0x3dc1de0d80690318519e, 0x1e83e01d00e607003681b00d0065032018403400f0050e1aa, 0x3f41ba03d005802400e00100f005002400e0060010d1ce, 0x3d06d03501900c001a00a071d4, 0x1fa0dd01f80f003c01c00c004801c0060020000c1dd, 0xf40360110048078030012007001891ef, 0x1fa0dd01e802c01200100f005002400e0060010c206, 0x440120dc01e009803c01200700189220, 0x3701b40d801d00e005402800f00709238, 0x440160090018038523a, 0xfd06e80f405202106a030818003000f0070b25e, 0xfd06e806c03c01c00c005002400e0020000b279, 0x7e83841ba03d06d036004001e00e0060a295, 0xdd01e804401e00900183f01b003400a0030b2b2, 0xdd008802c01200300080d072b3, 0x1e80a41b00d006500e062dc, 0x5c027007803800e00600107338, 0x3f41ba03f01e80841b003400f00600280120060018d347, 0xf40460ec07403981bc0d800f0060935a, 0xfd07c837418203f072038004001e00e006002400e0020000f35c, 0x6e83641a60cf03f00780380180090038a379, 0x1fa0dd06c817407a01e00e005002400e0060010c37e, 0xff07281f00ec01e00e00107381, 0x6d835c1800120030000638a, 0x6e80fc03c01c00a004801c00c0020000a3fe, 0xfc1f80ec01e007002400e0060010940f, 0x7e837407a0d806a00f803c01c00c004801c00c0050010e426, 0x7e837407a0d401f00d003c01c00c004801c00c0050010e430, 0xdf06b832c0fa06b00f00507496, 0x7d02e80f41b40d4064030818007802c00d0b4a3, 0x37c1860d801700b0050018009001894d5, 0x3ec02200907e039054d7, 0x7e837407a02906a03401840c000f0070a58c, 0x6e80f403200900180f86597, 0xfc07c00f007045a9, 0x6e806c03c01c00c005002400e0020000a5ae, 0x3f81f00d800f006055e1, 0x3f41ba03f01e80d403c01c00c005002400c0030010d5e9, 0xfd06e836c06602507d03e01d80ea071030818003801600a00240060020001361c, 0x6e80f401e00900180f80680140060010a61f, 0x3f41ba07d02e80f40420d800f0070964d, 0x1410a103e83657, 0xfd06e80f401600900380041b00c000f005002400e0060010f664, 0x1fe0fd07803901c00d806803180680240110080c665, 0x2f8cd02667, 0x37402200b00480780300140090038966e, 0x3741aa03d01a8360566f, 0x3f407a0d806a030006801800a00009685, 0xff07e838c1d00d806403187686, 0x7e83741c00d806803081800340140080a75a, 0x1ee0ef03e007803800e0060010875b, 0xfd07c837407a02107a03601a8030015008803c01c00a0048f7bc, 0x6c012c6000f005002400e006001897c1, 0x3f41ba0d903e817407e037012834007001e00a0048d801, 0x6d83781a801e00a00486805, 0x1fa0dd01e836018003e00f00600280120020000c80a, 0x1e80a41a00c206000806821, 0x3701981780a801e00a00487825, 0x3fc1f80dc063007002400e0030010982a, 0x1fa0e906e80f40460f807503501a00c20600080c82b, 0x7e83741b603d06a03080400120020000a82e, 0x3d06a03401840c001100807835, 0x7f838c1f801c00600186839, 0xfd07083741b203d06d008003c0180090018b83c, 0xdd00d80f803c01c00c005002400e0020000b83d, 0xff072837407e0e806f00d003c01c00c005002400e0020000f83e, 0x1ba0c3011836007002c014009803c0180090018c83f, 0x1f00b805200f007002400e00600109840, 0x31012008002400e00200007841, 0xfd07080f41b40d406403000700300140080b842, 0x6c022009000837003c01400900389843, 0x7a02307603a01cc0de06d035005002000f006002400e00200010844, 0x3f41f203d07003681a80c801100809845, 0xcd06183041b001e00c00487846, 0x3681a80cc06400d005001200200009847, 0xff071830c1f00e806c03301900180090018b848, 0x3f418603d07003681b00d4066032004402000f006002400600200011849, 0x7e83e41c00340110080684a, 0x3f41f00e006c03401940340140080984b, 0x3ec0760f0076038007003001600980400180090018d84c, 0xff01e80a41e00e20110080784d, 0xdd01f80dc0420da06c00a0784e, 0x3f41c00d806803281840340140080984f, 0x3f41d203d01483885850, 0x1e80a41a00ca06100886851, 0xff072837418203d01c80cc05e01e00e006002400e0020000f852, 0x2706b03401940c201800887853, 0x3d01383781b40d60680328184022010007802400e0020000f854, 0x18a03f06e00d003c01c00c005002400e0020000c855, 0x1fe0e5070837418203d01c809004001e00e006002400e00200010856, 0x6f037003c01c00900386857, 0x3f01e80e801d00d005002000e00309858, 0xf407202f03f01e003c01c00c00389859, 0x6f83141a803401600a0685a, 0x3e41e60ef03f01e003c0180090038985b, 0xff07c83941e80d40660320785c, 0x1e80ac1a80c80600080685d, 0x3fc1ca0cc0640318585e, 0x3f41ba0d501e836007c03401000780300140090018d85f, 0x7e831407a0fa07c03b01d40d406603281900120020000e860, 0x7f80f40520f007100806861, 0x7e83c41d80d406603206862, 0x1ba0ec075033006802c01500a08863, 0x3f01980a41e00ea07100a87864, 0x7e83e41c00d406103006865]
private def patchWords1_1 : List Nat := [0x1e009003801200700106866, 0x3fc1ca02c01400985867, 0x6e834c1e80e2070035018003401600a0a868, 0x1fa0dd01283d01c40e006803301940c606000d005802a01400990869, 0xff073837c1ba0c707000e005002600f0070b86a, 0xfc04a0ec0740398586b, 0x7f83e81c40da06c032818c02e01600a004c0180090018e86c, 0x1e60ef032018002400e0020000886d, 0x1fe0fd070837c1ba03a01a00a0886e, 0x1410a103e8386f, 0xfd07c837418203f01283901c001e00e006002400e0020000f870, 0x941f40f807803b01d403801600a89871, 0x7b83cc1e803a01a00a06872, 0xfd07c835c1a607e03c01d803c01c00c0048b873, 0x7e837407a0d806803081800340110080a874, 0xff07e83dc1c204100f00707875, 0x37407a035008803c01200300a00309876, 0xff07b83ac0d607400f00507877, 0x1fa0dd06d036019403e01a008003c0140090000c878, 0x3d01a83601a003e01c00987879, 0x3f41ba0d101e808418003000f0070987a, 0x3f41e203a01a00a0587b, 0xff06d83540be04503a00b00480140060010b87c, 0x6e806c03c01c00a004801c00c0020000a87d, 0x6e83641a203d01a00a0687e, 0xdd06d80f407202906000980480200070010b87f, 0x7e83741a20f406c030006002a0110080a880, 0x1fa0dd06c00e006803001500508881, 0xff07a83941f801c00600187882, 0x1fe0fd06f83741b203506a00e006002a0050010c883, 0x7e837407a03506c030005001e00e005002400e0060010e884, 0xf40420da06c03285885, 0xfd07c837418205d01e80ec06e02b06c007803800e0060010f886, 0x1ee0ef02e007803800e00600108887, 0x6e02f03e007803800e00600108888, 0x32015004800c4889, 0x1d80f806801e00a0048688a, 0xfd06e830407a03906c034006801e00e005002400e0060010f88b, 0x1fa0dd03e81741e80e003001000680280100050c88c, 0x5702983781a801e00a0048788d, 0x1fe03f07803881c00d0066032018c0c001600a0c88e, 0xff072834c19e07c03200780380120070010b88f, 0x3f41ba03f01e836018001e00c005002400e0020000d890, 0x3f41f60dd06d85081a801e00a00489891, 0x7e83741b203f01e80d003c0140090000a892, 0x1fa0e106e83541b003a01a00a08893, 0x1e80e41a80c206000d06894, 0x7e83741b20e006800c004001e00a0048a895, 0x1e80d41f00e8073036819c0c806000a0a896, 0x1ba03d005802400e00100f005002400e0060010c897, 0x1fa0dd03e817407e0370128360180038019007803801400900310898, 0x6e836c1aa0c903e81746899, 0x2706f03681b00ca01d00e0789a, 0xfd06f831c1c80e20610300789b, 0xdd06c03180700300140098789c, 0x3f41be0dd063830007002c0140098989d, 0x3f41d20d00650308589e, 0x5d02580fc06e02b00f0050789f, 0x1ba0cb03e81740f007002c014088a0, 0x6e02f02e007803800e006001088a1, 0x3f40fa05d06d03601a80d0065032018404a01c00a0d8a2, 0xfd01f80dc04a02106d03501900c206000e0b8a3, 0x7e838c1b00c801c00a068a4, 0x1f00d003c01a00a004868a5, 0x1fa0f106d0350184038014009888a6, 0x1f80e404203400a003068a7, 0x37c1960c5061817c58a8, 0xde06a01780a801e00a004878a9, 0xff07e831407e0e406e03601900c601d00d0050024011008003c01c007001138aa, 0xf307780f406e021032007002400e0020000b8ab, 0x1f80941980c806300a068ac, 0x7e83ec1f20e903e817468ad, 0x2f80fc04a021002000068ae, 0x37c1aa0c503280dc06601e00a004898af, 0x1e80dc0420e4032007002400e0020000a8b0, 0x6f83341a8034011008068b1, 0x6c83d01c80e006a005002400e0020000a8b2, 0xfd07603981a00cc064031878b3, 0x1fa0df06e80fc07a0e006c00e006802000c0050c8b4, 0xfc04a0cc064031858b5, 0x3f41be0dd01e83d01c00d801a008804001800a0018d8b6, 0x1ba03501f00f003c01c00c005002400c0030010c8b7, 0xfd06f837407e03d06c00d003c01c00c005002400c0030010f8b8, 0x7e837407e03d070036007003401000780300140090018e8b9, 0xa083f41f20dd01e80841e80d806a00c005402200f0070e8ba, 0x1f80b41b40d406400f006801c0090010a8bb, 0x1f80a407801c009001068bc, 0xfd06e80f403c01c00c004801c00c0030010b8bd, 0x3f41ba0d901e80f807003001500780300140090018d8be, 0xff07e83841ba0d901e80780300140090018b8bf, 0x1a00b000abc003801800a004888c0, 0xf406602306f036819c0c806000f898c1, 0xd701a80440120fc07103781b40ce06100f807402a0110018f8c2, 0x1fe0fd07c83b41ce0d706981fc07a03500e0060028012006001908c3, 0x3f81e80d400f005058c4, 0xff07d80440120fc006001878c5, 0xdd01e806c01203e00f006002400e0060018b8c6, 0x1ba0db06a81f803c01c00d005088c7, 0x1bc0d806a007803801a00a004888c8, 0x7f83f41ba03d07003601a803401400880400180080018e8c9, 0x2820fa01d006848ca, 0xa083f41c20dd01e836004001e00e0060a8cb, 0xdd01e83f007c01e00e005002400e0060010b8cc, 0x1fa0dd01e80f807401e00e00600240100060018c8cd, 0xff07e83c01c00d406803081800180080018b8ce, 0x3f41ba03d06c03401940c201f00e006801e00c0040d8cf, 0x1e80d407c01e00c004068d0, 0x63e80f407603e00f004068d1, 0xe207003501a00c4061030078d2, 0x1ba03d06a00f807401e00e00600240100060018c8d3, 0x1ba03d00a802400603e006001888d4, 0x14107e83e41ba03d01483601a803400f0070b8d5, 0x1fa0dd07c03801b00d406800d005002000f0070c8d6, 0x7f83f41be0dd01e80e41b00d406800d003c01c00c0028e8d7, 0x1fa0df06e80f40760d806a00f807003400f0070030012005001108d8, 0xdd06d834c07a03906f035007c03400f0038b8d9, 0x7e83dc1d60dd02e80f407201e00e006001c00c0050010e8da, 0x2820fd070836448db, 0x19808c05400e006002868dc, 0x6e8324184030015008868dd]
private def patchWords1 : List Nat := patchWords1_0 ++ patchWords1_1
private def patch1 : Patch := patchWords1.map (unpackEntry 12 13)
private def chunkGoal1 : Prop :=
  ∀ (v : Nat → Bool), tree1.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch1, CheckpointKernel.validCl v e.2

private def chunkCheck1 (trace : List Nat) : Bool :=
  checkChunk 12 4095 96 768 tree1
    (CheckpointKernel.BitStream.mk 0 0 trace) patch1

theorem chunkSound1 {trace} (h : chunkCheck1 trace = true) : chunkGoal1 :=
  fun _ => checkChunk_all h

private def tree2 : Clauses := applyPatch tree1 patch1
private def patchWords2_0 : List Nat := [0xdd004800c3062, 0x3b419e02107a03881c00dc06d035007802a011007803801a00a00491071, 0x1fe0fd01f802400e00500183601a803c0120060c09c, 0x32009002800c40a0, 0x37407a00900180d050c2, 0x3fc1fa0f907b83b41d60df062830407e027006801c00a03a01700780380180090039513f, 0x1ba0d901f80f406a0fc00f00700300140090010c142, 0xff072837c19205f01f80b405600d005802400a0030120088f144, 0xfd06e834407a02106c00e006002a00f0070b14e, 0xd801407802c01300706151, 0x6f83241c80e201200886155, 0x6e80f402a00900183606161, 0x6e80f403601e00e006002400e0030010a164, 0x1ba03d06c00f803c01c00c004801c00a0020000c179, 0x1fe0dd01f80f41e80e807003501840c001800a8c189, 0x1c20dd01f80141f80d401e00780380180090040c18d, 0x3e01e00e003c01c00c0048719b, 0x7a03506c03501a002600f005081aa, 0xdd06080f40420d800f007071ce, 0x7483f81e801e00a004861d7, 0x1fa0f906e80fc07a035010836003c01c00a0048c206, 0xa80440120fc0770390623d, 0xfb07c80ec04601b078038007803801800b004c02000f00700300120030011324c, 0x3741920300150088525d, 0x7e834c0720f407003501900c00140080a279, 0xaed006abc03297, 0x36819c0c801e00a004801c009001092a3, 0x32c18e0d400f005052b2, 0x3f41ea0dd06a836052b3, 0xd307d03d01d80e806a032072c1, 0x7f83f41ca0e106f835c19a0cb02f80fc05200d005802400a03c01b009122d6, 0x1fa0f907b83b417203c01b00b082f1, 0x1fe0fd01f802400e00500183881a803c0120060c2f3, 0x7d83f01c801c00900106338, 0x6f835418e03f01483286347, 0x7f83e41ea0fc06d033819001c0090010a358, 0x1fa0dd06d831c1b003801600a004c01e00c0040c35c, 0x6e80f403601e00e006002400e0030010a379, 0x3fc1d203f0138388537e, 0x6e836c18003601800b00240060020000a38a, 0x1d80c407801c009001063f2, 0x7e02702c014003c018008001883fe, 0x1fe0fd074837407e021002836019003c01c00a003c01c00c004103ff, 0x7f80fc1d40e206503101840c00130090a403, 0x6f832407e0270650090640f, 0x5f01f809c0d00600240100741d, 0x1fa0df06880fc1d40e407103301940c20140098c421, 0x1f80b41c80e207000906425, 0x1fa0dd01e80f803c01c00c004801c00c0050010c426, 0x1ba03d00a80f806801e00e006002400e0020000c430, 0x3e01e00d003c01c00c004874a3, 0x1ba03f01e80541a803400f00700300120070010c4bb, 0x30c1b002e01600a003c018009001894d5, 0x3fc1ca03d01a80cc04600e00500109514, 0x6e80f402a00900180d06515, 0xc69007b1c003c0120080030751d, 0xcc05e0d60680308552d, 0x3f41ea0d80680328554c, 0x1fa0e906e8324458c, 0x3f41c00d806a0300068030011008003c0180080018d597, 0x1a809c05400e005001065b0, 0x70837407e00900283f007801e00c0048a5c9, 0x3901b81780a001e00c004075e5, 0x7c03c01d00e003c01c00c004885e9, 0x3fc1da0eb02f80fc04a00d00282a895eb, 0x2f017003c01c009003865ed, 0x1f80841e00ec07500c065f6, 0x6e802400603e00c001065f8, 0x1880941b40d406400a0661c, 0xf907a80fc1d00e00170080761f, 0x340060aa03601a80c404c02501089626, 0x3400a0aa03601a80c804c02501109627, 0x340020a603601980c004c02301009629, 0x7f83b41d60df06283040be03f01480340160090028004e62c, 0x3fc1da0df06383040be00d00082989647, 0x1f20db06383901c00ce0600010864e, 0x7f83b407e02703e017009804600f0070a664, 0x66830c1b001e00c00486685, 0xf907403801a80ce064030076f9, 0x7b83841d00da06c03206740, 0x37407e02106d036007802800e0030975c, 0x37c07e02707603a01cc0cc0650090975d, 0x680055e001c00c004867bc, 0x7a83941f80e601c00c004c01c0070010a7fa, 0xdd069830c072037019830077fb, 0xfc1c80e207003301900c601400989801, 0xff07e83bc1c60180090018780c, 0xdd07a03a01c40e006a0300780d, 0xc506c032007403801400987819, 0x7f83f41be0e207003601900c001600a004c01e00c0048e81a, 0x6e83241f00f00750360681e, 0x3f41f20d406103005820, 0x3fc1fa0f9076837c18e05f01980c40300120080018d824, 0x6f837418e0ea07203881940380140098a828, 0xfd07803801a80d0061030003c0180080018b829, 0x6e830c07e03d0118318682b, 0xdf062817c0d40620250108782e, 0x7a839c1d400e00500106830, 0xff06b80d402200907e03781b40ce06100f807402a0110018f832, 0x3741b60de060007802401000300009833, 0x1e80c41b40d406400d06837, 0xf707981780b801e00e00487838, 0x1e80841b00ca00c0028683c, 0x3f41ba0d501e805406801e00e006002400e0060010d83d, 0x6e836c1aa0c902e80dc06601e00a0048a83e, 0xdd07d03d01d00e206d0350783f, 0xf907b80cc06205e02e00780380180090040b840, 0x67830c1b001800900186844, 0x1f809c1b40ca06100e86848, 0x7e83841b00ca00c00286849, 0x7e837c07e0e407103601900c0014009804001e00c0048e852, 0x7e83741aa03f01e805406801e00e006002400e0020000e854, 0x1ba0e8071038018002801100808859, 0xfc1b40ce06500c00580100060018985f, 0x37c1820ea07203881b00ca01600a004c01e00c0048d868, 0x3fc1fa0e901f80a4586c, 0x7f83f41d20dd06880fc00a0f807503601a80c801e00a003c01c00c00492870, 0xfd07480e41c80e006d03501900280110080b874, 0x7e83ec1f205e00f00700340180090038a876, 0x1480f807801e00e00486878]
private def patchWords2_1 : List Nat := [0x7f83f41d202a0120088687a, 0x1fe0fd06f830407e02707603881a802400f0070c87d, 0x3901b817803c01c00d00600280120080038b87f, 0x7f839c1c402a01200886880, 0x1f809c1940c406100906883, 0xfc0520ca06203085884, 0xd901f80841d80e806503201840280120088b886, 0x2820fd0708328488b, 0x7e83841ba0e206d0328688c, 0xd80f006c02c0120070688e, 0xde06a007803801a00c0048788f, 0x1f80840360fa07c03a00780280120070a890, 0x3701981780b801e00e00487892, 0xd802400e00301e00906895, 0xdf07a03a01c40e006a03007897, 0x1500880240060ee07503907898, 0x3fc07e0fc07600f00380120070010989d, 0x3fc1fa0e306f80fc04e0d8065009098a2, 0x3fc1da0eb02f80fc04600d00182a898a3, 0x7e83ac1be0e206a030068ab, 0x1fa0df07403981c80e2070030088b4, 0x3f07603a01cc0e0014009878b6, 0x37c19203f014832858b7, 0x7f839c07e029071009068b9, 0x37c1820ea07203881b002c014009803c01c00c0048d8bb, 0x7f83f41c60df065836068bd, 0x7f83b41d60df06283040be03f01380340160070028004e8be, 0x7f83f41ca0e106f835c19a0cb02f80fc04e00d005801c00a03c01b009128c0, 0x7e83d406e03302f00780380140090038a8c2, 0x3f41ea05e00f0070034014009003898c6, 0x7e837c07e0ea07203881b80ca064030818003c0140098e8c8, 0x3fc1fa0e706d80fc01600900380140060f807603a81c40d80640300078026012006158c9, 0x3fc1d20c101f803401200307d03e01d40e206c03100780280120068030014008003958cc, 0x1fe0ed06f80fc1d40e206e033019403c0130090c8cd, 0x3f41be0db06283b01d40d4066032898ce, 0xe706c80841f40e806e03681a80c801e00a003801a00a0038f8d3, 0xdd01e805401200301f003078d4, 0x69830c19400e006002868de, 0x1ba03d01f00d003c01c00c004801c00c0050010c8df, 0xdd01e805407c01e00e00600240060020000b8e3]
private def patchWords2 : List Nat := patchWords2_0 ++ patchWords2_1
private def patch2 : Patch := patchWords2.map (unpackEntry 12 13)
private def chunkGoal2 : Prop :=
  ∀ (v : Nat → Bool), tree2.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch2, CheckpointKernel.validCl v e.2

private def chunkCheck2 (trace : List Nat) : Bool :=
  checkChunk 12 4095 96 768 tree2
    (CheckpointKernel.BitStream.mk 0 0 trace) patch2

theorem chunkSound2 {trace} (h : chunkCheck2 trace = true) : chunkGoal2 :=
  fun _ => checkChunk_all h

private def tree3 : Clauses := applyPatch tree2 patch2
private def patchWords3_0 : List Nat := [0x3fc1fa03f00480140060d401e00609071, 0xe701f8084309c, 0x7c00e0ea072038850ba, 0x7383f8210f, 0x7c05802801300185126, 0x3fc1fa03f004801c00a00301e0060913f, 0x31418601f01c00d006402c01400989144, 0x1b00c601c00c80500260080008814a, 0xdc0660fa07703a0514c, 0x3f41ea0db06b80fc072025011808403c01c00d0050d166, 0x73806c1ec01e00e0008616b, 0x1b60d5064831408a01a00a002081d5, 0xf7079834c19a05300f817071ea, 0xfd07a81780ac01e00e00507206, 0x36402a0070018310520a, 0x1ce03f00f80b04211, 0x6f830407e02707603a01cc02400f0070a2ba, 0xc306c0318070032014009872c5, 0x7e83c41c40da06a030862cc, 0x3f41d80e606a0330190010006001892d0, 0x15d201f579001042d6, 0xdc05e018009001852e6, 0xe405e0f607a038852f0, 0x7f839c1c40ca062030862f3, 0xae957600483331, 0x18a0c801600a004c01e00d0050838a, 0xfc06201f00380205395, 0x6283781b401e00d00506401, 0x33c18601800900185418, 0x5df80e005401800900286422, 0x7f83b407e02d0710090642c, 0x3f41ba0d507f03e0550c, 0xfc04600c0040018550d, 0xfc03e01b0130018550e, 0x3fc1fa0e306f80fc04e0ca0610090957c, 0x1f80c405201c00900106597, 0x6e806c01a00700f00700300120070020a5ae, 0xa801c0060dc067031065af, 0x1fa0e307700e807002e014008085b8, 0xcf06f0078030014009004075c9, 0x1fa0e906f830407e0e4071030805002600f0070c5dc, 0x7c032009736001055eb, 0x6483781b801e00e004865ee, 0x3f07703a01c80e001700807623, 0x1b80841f40f800d00606624, 0x37c18602c01400985625, 0x3ac1ce0e200a00085627, 0xed07083f03628, 0x3a0150018078462a, 0xdf06583e81e80ec07403701a801c0090018b62c, 0x1a809404c0180080018662d, 0xf80542640, 0x37c18605f01f80b405600d00182a89641, 0x11600b004801c00202801300808642, 0xff073811c0b801e00e0038764b, 0x3800c1bc0d606a0070664d, 0x1430a203e0365a, 0x7d03d01d80e806f03701a801e00e0048a661, 0x7f00f82662, 0xdd007800c0580280130030766e, 0x1ba0d501e80d4466f, 0x6401afd800f0070568b, 0xc802400601e0090018668d, 0xaed57800283690, 0x2a013004801d5d801e00c00088692, 0xdc05e018009001856c0, 0x1ba0db06c83240ba01e00d006086ce, 0xc6700ab1a036f2, 0xe806426fd, 0xfc04e0ca06203085700, 0x37c07e02707603a01cc0ca0610090975d, 0x1d00f00183762, 0x13008801407402e014006877ba, 0x1ee0f401d00d006402800a004887c1, 0xbb907b839407e03d018807c0120f40750010b7c9, 0x1c0060de06b035057ca, 0x3f41fc0e20680078038018008003897e5, 0x6b01f80dc05601e00e0050780c, 0x30c07e0370158034016009003800c0020280130050d81a, 0x3e81d00de06a00e805001e00a0048981b, 0x9800c05802801300186824, 0x741a80c806000505828, 0x2ee55e203d018801403401800300089840, 0x7e837c1aa0c507603986852, 0x3f41ba0d501f80f403601500f00700300120070010d854, 0x37c07e02907603a01cc0cc06503089856, 0x1ce0d7063801c1dc0d400f00088863, 0x73811c0b801e00e00386869, 0x1ce0d506383b8486a, 0x1ae0cb07103801b8022010007002400c0040018c876, 0x1ae0e2070037007002c015008804001c00c004801800a0040019087d, 0x3f3018806c07801c0090010787f, 0xdf06c831c07e0ec07403981900c20600090b886, 0x19a83741b60d506481746899, 0x7381f00b804600f001868a0, 0x3f407e0fa07503901c402600d006001800a0040018d8a2, 0x7b839c1c403a015008868a3, 0x6d831419002c014009868a6, 0x3f402a0fe00f0060024006002000898ab, 0x37c07e02707603a01cc0cc064009098b8, 0x1ba0de06c00f005002400f00700300120080010c8b9, 0x1de0e700a000848bb, 0x73980a004c018004001868be, 0x6e83541bc01e00c004068c0, 0x1fa0f106e83f81c401e00c004088c6, 0x7b83cc1ce01a007002068c8, 0x7a02107d03a01c40da064030888c9, 0x1f80d404a018008001868cc, 0xfc1b40ce06400f004801c009001098cd, 0x7d03b01d00da06603200500120020000a8cf, 0x1f83e81d00e006d032018002800e0030a8d3, 0xfd07180dc04e02107d00a078d5, 0xd405e018008001858d6, 0x1fa0f907d03d81e80e201a008888d7, 0x3200306f007848d8, 0x7e83ec1ce015071000868d9, 0x3f41ea0dd00783f81a001e00e006898da, 0x3f01383e81ec0e200d000878e0, 0x1fa0f101e80c448e1, 0xfc0520ea072038858e2]
private def patchWords3_1 : List Nat := [0x7e83ac1f401a00a002068e4, 0x6c00ac6000f007058e5, 0xe707f007838e6, 0x1fa0f906e835418603f01e83801b40c600f0070c8e7, 0x7e83d41ce00e005001068e8, 0x1e80d41b00d0063009868e9, 0xf707980f41e80d8069034018c0c00130080b8ea, 0x1fa0d501e806c02a0fe00f00700300120070010c8eb, 0x1e36019007807048ec, 0x1fa0d501e806c02a0fe07100780380180070010c8ed, 0xfc06202b012802c00e001014009803c01c00a0030d8ee, 0x1fa03d00d805400e0fe07d03d01c401e0020008c8ef, 0x7e83e41a60e206500f005801e00c003801800a0020008e8f0, 0x1ce015003800848f1, 0x6c02601e003000858f2, 0xfc05a0e4071038058f3, 0x3e01b003aec848f4, 0x7e80fc04201f07b03b068f5, 0x35c1a60fe07d03b858f6, 0x32015003807848f7, 0x36418a0ee07603a01bc01e00a004898f8, 0x3e407e01f07703b01d00e0017008098f9, 0x34c19e0de00f004058fa, 0x1ae14207f03e81dc01e00e004888fb, 0x6783781ac01e00a004068fc, 0xf1b00f802438fd, 0xd706083e81f00ea00f007078fe, 0x7e83f81ec01e00a004068ff, 0x7f03e01ac01e00e00506900, 0x1b60d906b81780b801e00e00688901, 0xdd06f036003c01c00d00407902, 0x39c1be0c901f80b05903, 0x39c1e801a00a00085904, 0x6f836418a03401600a06905, 0x1ce0c701f801c07002c00f00088906, 0x1080441f80f607200e005001c00d0060a907, 0x39c07e00700280b05908, 0x17c07e02501180845909, 0x3cc1de0e70080008590a, 0x1ba0db06a81f40c401a00a0008890b, 0x420fc07d037003c01c00d0048890c, 0x3dc1e60dd06a817803c01c00a0048990d, 0x1ba0db06a83240ba01a00a0020890e, 0x6602f0080008490f, 0x7e83d40420fa07500e005401c0090010a910, 0xd9069830c18c02c01400987911, 0xd9062831806002c01400987912, 0x1c80bc04202c00e00306913, 0x3701ac0d401600a004c01e00a00089914, 0x1ba0db06c835c0bc01e00e00688915, 0xf507881d80c401400800087916, 0xf5078836c1ae05f01f808c0340140080008b917, 0x3c41f80e406e034819c0c400e00389918, 0x39c1b20cd00200085919, 0x1ba03f01880841bc0da06c032807002800f0070c91a, 0x6c837018801c0070010691b, 0x6f831419002c0140098691c, 0xd906b831419402e01600a8791d, 0xa801c00603801900a8691e, 0x1ae01d00383201880c00090038891f, 0x1ce0dd06483104920, 0x6e830c19002e01600a004c02000f0068a921, 0xf507383741aa03c01700907922, 0x6b83b81c80e006f036803c01c00d0050a923, 0xbb957883ec1ce03100a837003801a0030008b924, 0x7380c41f40ee01700a86925, 0x3741960c8014009804001e00e00509926, 0x39c1ba03f017801418802c00d00509927, 0xf1077839c01a03401900507928, 0x1d80c41bc0dc06900c804c01e00d0050a929, 0x1b60d506281fc0ca01a00a0020892a, 0xf7062804c1f40ee07103781b80d2068031805c02c013008003c01a00a0009392b, 0x35c1820de00f0068592c, 0xe706b83141f40ee067032805c02c0100030b92d, 0x73801c1bc0dc067032818801e00e0050a92e, 0x7380fc00e0de06e032018801e00d0050a92f, 0x9801c00602e01600a06931, 0x3180fc07a02300f00706932, 0x3b41d20e706b833c0b801e00e00389933, 0x79839c19e0c901f837018c02e016006802800e0040008e934, 0x7380fc1dc0e801700b06935]
private def patchWords3 : List Nat := patchWords3_0 ++ patchWords3_1
private def patch3 : Patch := patchWords3.map (unpackEntry 12 13)
private def chunkGoal3 : Prop :=
  ∀ (v : Nat → Bool), tree3.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch3, CheckpointKernel.validCl v e.2

private def chunkCheck3 (trace : List Nat) : Bool :=
  checkChunk 12 4095 96 768 tree3
    (CheckpointKernel.BitStream.mk 0 0 trace) patch3

theorem chunkSound3 {trace} (h : chunkCheck3 trace = true) : chunkGoal3 :=
  fun _ => checkChunk_all h

private def tree4 : Clauses := applyPatch tree3 patch3
private def patchWords4_0 : List Nat := [0x7380fc2000, 0x7c1001, 0x7580541f80f803a00706004, 0x6e81f40c603d07100086007, 0x7a02300283e81f00e80730060800a, 0x7400ef2e00f0010500f, 0xc6106e803c1f80f807403980380180090040b012, 0xa80241f80f807403980fc01c0090010a014, 0x1500483f01f00e807303700380120030010b05e, 0xd707f03d01b801c00a0048705f, 0x2a00700c00204060, 0x36011004837002801200700308064, 0x1ce201b008802402400e00600188066, 0x541f00e80730020506d, 0xa80241f80f807403981c006a00e0048a06e, 0x6c0020fc07c03d81d00e600e00209073, 0x7380d41f00f0013007003000e0040018a074, 0xa804c01200700c00086075, 0x1900a80203076, 0x3ac02a0f800e00205087, 0x1fe0e500880241b801c00900388089, 0xd804c0f807600e0008608a, 0x31407e0dc00e005002400e0060010908e, 0x15c1f80f807b01f80b401c00d00409093, 0x1fc02a00707e01a803801200200089095, 0x5d1806c0260fc07b0070609a, 0x1ce0df01400980480220040018809c, 0x5602701a0050409f, 0x3e817407a03903f006060a2, 0x7f83f407a01500483e01e80e8073038018001c00c0018e0a3, 0xaf907883ac1ca0dd03f80540260fc03500700300100030008f0a9, 0x6e830c1bc01c00d004060ac, 0xd804c0120fc07b007060ba, 0xe706380dc0260f600f006870c2, 0x3741a20de00d005050c4, 0xf405a02100d006050cb, 0x3d41ca0d7069830c0a6014002000890cd, 0x3d00a804401201c00c001870ce, 0x572aba02125, 0xe807300e005802801300807126, 0x15f203d00a803c01a00b00d0060812b, 0x7b83f81f001c00c00486144, 0xc706083f01f40f800e00687158, 0x5a02500d0060415a, 0x37407a01b00e006002400e00300109164, 0xc501e83701b001c00c004801c0060020000b170, 0x7e0f407603801a80cc06000d08173, 0x397402a011005b9805178, 0x6402a07c00e00485185, 0xf1077835c1d00e006a03007186, 0x1fa0f501e80d4418d, 0x5c00e004801c00c00300107199, 0x3e81f80f001a00c0040619f, 0x1fe0dd03e81e41f801c00d004081be, 0x3fc02a01300483f01f00e603f007091cc, 0x1fe01b07e00f0038012007001081d6, 0x1e20eb06e81fc02a00b00283f01c807401e0070030010003000901dc, 0xfd06e80fc07801c00c004801c0060020000b1dd, 0x18e0fc0770370038012007001081e0, 0xff06f831c1f80fa07703a01b801c0090010b1e2, 0x18e0fa07703a01bc0dc00e004881ea, 0x7a01b0088024030012007001881ef, 0xae900a804401601e00c00307200, 0x1f80f807303501840c001300800380180080018c207, 0x3e81f00f207703a81bc0dc014009804001c0080038d20f, 0x27e0e106e83284211, 0x7f83f402a00907c03d01d00e6070030006001c00c0018e220, 0x3c41de0dd07403801bc0d406000409236, 0x1b80da06c00e807002a01400708238, 0xf402a01300483e81f00e807300d80600180080018d23d, 0x7f80c402a00907d03e01e80e8073038018003c013009003801800800192241, 0x7f80fc0620fa07c03d01d00e60700308180026012006803001000300092245, 0x3f01e808c1f00e600c00187249, 0x3641aa0dc012008804001c0070030924c, 0x7e837407a02901083501840c00180070a25e, 0xe706f831c3269, 0x19a0c100d00604289, 0x7e83d407c03600e00506295, 0x9c06c03000800085296, 0xb404203a00d00605298, 0x63830c03801a00800386299, 0x1960c90618070429c, 0xcb0608070329e, 0x2d015808c03601c00a004872a0, 0x6b830419001a00c002062a7, 0x6083f01f40f8075007062a9, 0x3781b40d800e006852b0, 0xa804401203c012007062b4, 0xff06380fc0720f407403981c00c206000c004c0240080008f2d6, 0x39c00e0da065032003401800a002092e0, 0xd706f037018c028013008003c01c00d0048b2fd, 0xf807402e00d00385321, 0xf807802e00e00385322, 0x7c03601800404323, 0xf807003000c00405324, 0xf806803200a00485325, 0xf807003200c00485326, 0xf807803200e00485327, 0x7c03601a00504328, 0xf807403400d00505329, 0x7c03c01b0070432a, 0xf807403800d0060532b, 0x3781a403e0190048532c, 0x580836c1f00f407403981c00c001f00f005c02401000700300100030009233f, 0x1fa03901380540120f807a03a01cc0e006000f807801c00c00190346, 0xdb063830005c0240110080734a, 0x1780b404e00d0038534b, 0x1780b804e00e0038534c, 0xbc0560280040434d, 0x1780b005000c0040534e, 0x1780a805200a0048534f, 0x1780b005200c00485350, 0x1780b805200e00485351, 0xbc05602a00504352, 0x1780b405400d00505353, 0xbc05c02b00704354, 0x1780b405800d00605355, 0xc7061837807803601700b003801a00c0040b357, 0x7a02307603a01cc0de06c0060835a, 0xff076831c1e80e00610300735b]
private def patchWords4_1 : List Nat := [0xf402a00f006802c06001a00c0018935d, 0x1b009801c03801400500087363, 0x3781b803e01e00705369, 0x3f81e40de06900485372, 0x73831c1f40ee06f00506374, 0x6e83781a401800a00486378, 0xfc0760380040437a, 0x3781b80d200e0048537b, 0x1f80e807200a0048537c, 0x3781b00d200c0048537d, 0xfc07603a0050437f, 0x3781a80d200a00485380, 0x7f83940f807600e00106381, 0x1f80f407800d00605382, 0xfe07e00703395, 0x3f81f40de06d006853ab, 0x3781b40ce00d003853b0, 0x3781b80ce00e003853b1, 0x1bc0d6068004043b2, 0x3781b00d000c004053b3, 0x1bc0d606a005043b4, 0x1bc0dc06b007043b5, 0x3781b403e01d006853b6, 0x37819c03e017003853b7, 0x3781b40d400d005053b8, 0x3f81dc0de067003853b9, 0x3781b40d800d006053ba, 0x3f81f40ee00d003853e6, 0x1fc0f6078004043e7, 0x3f81f00f000c004053e8, 0x3f81e80f200a004853e9, 0x3f81f00f200c004853ea, 0x1fc0f607a005043eb, 0x3f81f40f400d005053ec, 0x3f81f40f800d006053ee, 0x1c80e207003701ac01c00d003083f0, 0x7c00e004801c00c00300107405, 0x1f00ec01c0060010540b, 0xe706f83243414, 0xdf06281f00dc01c0070010741a, 0x1700ac01c0060010541f, 0x3f81e80de06a00505422, 0xb404603400a00485425, 0x3e01b803800e0060010642f, 0x6f835c19607d03580506496, 0x3781a803e01a0050549d, 0xdd06d8314190028013008074a7, 0x6e836c1860de00c004064be, 0x3741b60d306183b81d80ea06f005094bf, 0x5d0004024c0, 0x62f004024c1, 0x3f81e00de068004054c9, 0x7f839c1c00c4061007064cf, 0x3341860da00d006054d0, 0x6c1bc0dc06b03405507, 0x3781a003e0180040550e, 0xfc00e004801c00c00300107523, 0x3f41f20340110080552f, 0xac0360ec074039805801c00a00489537, 0x1ee0e706b831c4538, 0xba95d50040353a, 0xfc07602f0158453e, 0x1f80e005e02800405541, 0x1bc0d601f00d84543, 0x3781b003e01c00605545, 0x1f80dc05e02700385546, 0xe6573300383547, 0xd6b6b600383565, 0xc6b63600403567, 0xac05201b00e00485569, 0x1f900f8257e, 0x7983a415600b00380040640280130080a581, 0x66023002837819c0c801c00b005002000f0070c589, 0x25800f82591, 0x4f200f8259b, 0x6c07c03c00e0048559d, 0x880f8078032017007065a1, 0x2907803a81c403e00e004875a3, 0x3d41ba0db06383e01d40e406f005095a5, 0x1f80f005e02c006055a7, 0x1fc0f606f035845a8, 0x72d003825be, 0x6ae003825ca, 0x3c41ce0df06181fc07603901b80680280100030008d5cc, 0x39c41bc0ce017003855d3, 0x7eb000025d6, 0x78c000025da, 0xff37fa000035dd, 0x36011004806002400e006001885df, 0x1fc0f806c006045e1, 0x7f83f41ee0e1020807065e2, 0xf7077817003800e006001075e3, 0xfd06e830c07a02106d007075e7, 0x1b80cc0bc05400a004865eb, 0x6400a0de00f007055ec, 0x7f00f825f0, 0x3701781f003800e00600107600, 0xe61009800c3607, 0xa0839c1be0dd01880bc1f40d801c0050a621, 0x1f80bc04e03c00e00106629, 0x37017817003800e0060010762c, 0xec07c03400a00485640, 0x39c1920f001e00705641, 0x11004837002400e00600187646, 0x39c18601300883d81ac0d00670068964b, 0x5702d01200340180070020764d, 0x1fa0dd03e817407a0da01000708654, 0x36c1bc0d400a00485661, 0xf707781f003800e00600107666, 0x3781b801c00900385670, 0xff07281f00dc01c00700107671, 0x2b814c1bc0d400a00486672, 0x7e83e41ae0d303f01e00ec01c00c0048a679, 0x2300d80f00380120060018767e, 0xdd06a83901c40e006c032007403801700b00500260020008f67f, 0x71808c1f00e801f00e00500180090018a688, 0x66830c1820d800c00486689, 0x6d83341860d800c00486692, 0x1f20f307781f80f0018009003886be, 0x31f407a03b01f004056bf]
private def patchWords4_2 : List Nat := [0x6f035003801a00c004866cd, 0x4b01f80f406e02b00f007076ce, 0x5e007001837019002c014009803c01c00a0010c764, 0x57c83f41e20e701e805401a00b00d0040a76b, 0x7202f00a0008476d, 0x15009802403c00600200087771, 0xdd06d83141a003001300807774, 0x1bc0dc01d00b805001e00e00488782, 0x1b80f807401a00c00386788, 0x7381f00b801e007001867b9, 0x13f073836c1f80dc06b0070781a, 0x162205d01e80ec482b, 0x2ba402200d07d03e01dc0e800d00609840, 0x4fc1e20dd01d00685847, 0x3641ae07003301880300100030008984c, 0x6a831418c01800800186860, 0xf507880ec07203702f017003801a00a0040b863, 0x4fc1fa0dd07d03e01c401a00c00089870, 0x37418602e01600a004c02000f0068989f, 0x3f41e20e701c804c07801a003000898a0, 0xfd078836c07203706e03180bc03c01600780340100030008f8a2, 0xe406e0230380198030010003000898aa, 0x1ce05f03e001848b9, 0xd70630300064028013008078c3, 0xe101683881b80d206300f004c02200d0008b8c8, 0x7a83c41ba0db01f808c1bc0d000f00700340140080008e8e7, 0xba300d80143903, 0x3ec1e20e700e00105906, 0x1ba0db06a83240fa01a00a00208908, 0x73837007802600e00186921, 0xfd07881780ac01e00e00407922, 0xdd06f00f806801800a00407924, 0x1ae02d06f031805c028013008003c01a0070020c927, 0x2860f801c00604928, 0x1ae0cb06400a004c02000f0070892b, 0xabc806802c01400700280120040010a92d, 0x39c1be0dd06a83e81dc0380190098992f, 0x6e032005802801300780380120070010a930, 0x3fc1e60ed01b80cc1f80ee00e00109934, 0x3741b60c507903981c00d000800309935, 0x5d5806c02600f005801c002bb600a0008a936, 0x34002af000e00485937, 0x3fc07e0fc07703b01c003c01700a09938, 0x3cc1e203701983a05939, 0xd804c01e00b003800576c01e00a0008a93a, 0x1be0c901f809c1d80e80730308893b, 0x3781b80c801d00b805001e00e0048993c, 0xe706b831c1f801c0090010793d, 0x6e835418e0de06c033807c01e00e0068a940, 0xdd01c837819c0c801f00d005c01e00a0048b941, 0x73835c18e01b00f00086942, 0xff07b83b406402e01200807943, 0x1ba00306f036019003801400788944, 0xd83d81e00e407100086945, 0x31c18a01e00d00505946, 0xe700983d806c02600f00687947, 0xf404203e00f00685948, 0x1b80e805001a00700206949, 0x3b41d20e702f8118594a, 0x6983441a801a00a0020694b, 0x1e80f807401e00d0050694c, 0x6b834c07402800d0020694e, 0x2b814c0b001a00c00206950, 0x3741b203401100805954]
private def patchWords4 : List Nat := patchWords4_0 ++ patchWords4_1 ++ patchWords4_2
private def patch4 : Patch := patchWords4.map (unpackEntry 12 13)
private def chunkGoal4 : Prop :=
  ∀ (v : Nat → Bool), tree4.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch4, CheckpointKernel.validCl v e.2

private def chunkCheck4 (trace : List Nat) : Bool :=
  checkChunk 12 4095 96 768 tree4
    (CheckpointKernel.BitStream.mk 0 0 trace) patch4

theorem chunkSound4 {trace} (h : chunkCheck4 trace = true) : chunkGoal4 :=
  fun _ => checkChunk_all h

private def tree5 : Clauses := applyPatch tree4 patch4
private def patchWords5_0 : List Nat := [0xf407c03a00d00505001, 0xa80082004, 0x3a0077970010400f, 0xcb063830c19001800900187012, 0x7f837c02a0e600d00406014, 0x6383901c40e006e033003801a0070030a01a, 0x1fe03d01d80641d00e4067032007c02e0140048c021, 0x1fe0df06080541cc01800800308066, 0x7e83f81f001a00c0040606e, 0x7f83f41d20ca06203086075, 0x1900a800c3076, 0xa833018c0100060018607a, 0xc500d837007c01c00c005002400e0020000b082, 0x3f41f00e601d00e003401800800189095, 0x3f41f20dd06883040360e8070031018401c0090020d097, 0x3fc1be0150730328030012008003090a3, 0x7b01d80dc062062008000870a9, 0x27e0fc01e007040bb, 0x73831c06e01307b006860c2, 0xf907180b805001c0070020711b, 0x5201b06803281880c200e0048812b, 0xdd06c80fc07a03507e00700300140090010b142, 0xfc1d80e807303801940c406100a09146, 0x7f83f41f20df01f80dc1cc0e201d00880340100030008e14b, 0x7e83741a203d01083600700300150070a14e, 0xff068833c18e0fc07b00d006402000e0068b158, 0xa801c1940c400c0048615e, 0x1fa0f506d835c07e039012808c04201c00d0050c166, 0x37c1860ec07403985169, 0x39c0360f600e0008516b, 0x3fc1da0c406103005173, 0x39419a03d00d83a01cc0da067032007c02e0140048d178, 0xfb07c83dc0ae05e00d00607179, 0xd7064812406202902f0040717d, 0x7e83cc1d20e200800086185, 0x7983c01c40c201e00c804801a0080008a199, 0x1f00f007001c00c0048619b, 0xac04201b00e004851a4, 0x3d01a83601a80d0013005071aa, 0xfd07d83e41ee05e00e006871ad, 0x1c60df00d837019801c009003081ba, 0x36c19e0f807903981bc0dc00e004091be, 0x7e830c05a01b00783e01e40e8073036819c0cc06500d005002200a004921cc, 0x6e830407a02106c007061ce, 0x3a41fc0f400a004851d7, 0x6f832c186003006001861dc, 0x2a0cc0640318030012006001881e0, 0x3fc1fa0e307083741b001c00d004091eb, 0x19a0c300c004841ee, 0x7f03601a801c00c005061f2, 0x574805402200b00c00306200, 0x7e83d40bc05600e00506206, 0x6f80fc04e0ec07403981840c00110080a207, 0x1e80ac1e80e807000a06208, 0xff07883a007403401600a00380120070010b21c, 0xff07083541a60d105f00f80680320180080b220, 0x1e80ec05a0f207203806224, 0x6f832418e0c102f81006236, 0x2907803a81c80e200e0048723d, 0x1b80ac1d80e807300b06241, 0x6d83f01ec0ec06e03180640260100070a245, 0x7f839407a0da067032007c02e0140048a247, 0x1680ac04a01b07c03a01cc01c00a0048a24b, 0xec05a01b0068048524f, 0x6e830419003a01c00a06252, 0x1fe0df01e80ec0120ce06400f805c02800c0048c253, 0xc706180f807801c00d00407264, 0xbc1e80e807303881c00280110080926f, 0x1fa0e306b831c05a01b073031018401c00a0048c279, 0x1ae0c707703b01d00dc06600c805402400e0048c28a, 0x3fc1c601b06e033018c01c00900309293, 0x7800c1f00f207300486299, 0x1b809c1b40ce06500a862ac, 0x37014806c1e40e606d033819401c0090018b2ad, 0x1960c706a005042b2, 0x7f83941c605f002000862b7, 0x37c18203f01383b01d00e6012007092ba, 0x14806c07801c009001062bc, 0xdd06a0320074034014008072be, 0x1ba0c707c03a81b0038015005082c2, 0xf4072022001000052d0, 0x9c07c03c00e003852e2, 0x6b83781b80c6014009804001c00d0048a2fd, 0x3fc1d20e7070817c5318, 0xc706e00f006c02e00e0038735c, 0x9c07801c0070010535d, 0x37407a01b00e006002400e00300109379, 0xc506400b005002600d0050738a, 0xc700880241b801c009003873f1, 0x3b01881780b001a00c004073ff, 0x3141bc0da00d00505401, 0x7b83bc07002600c00186405, 0x17c07e0290138084541d, 0x33519b01f03433, 0x33c18e03601a00885445, 0x1be0c707300b005002600200088460, 0x1f00f006801c00c004864a3, 0x1fe0fd06e80ec06e0fa07c03880340180080008c4cd, 0x1860d801700b0050018009001884d5, 0x634803d8e00120080030651d, 0x3301180141bc0ce06400e00580280100070b589, 0x7e83a41be0c70710308658e, 0xcd41fa0f903d01a009001a00c00209593, 0x7e03e007035a9, 0x37403600d0038070030012007002095ae, 0x7c83f01c801c007001065b9, 0x678378030014009004065c9, 0x1ba0c306f00b805802800c004885d3, 0xfd074837c18203f07203881840280130070b5dc, 0x1c80dc0bc05000c004065e5, 0x3e01e00e807001c00c004875e9, 0x3200506f007045ec, 0x1780b801c009003855ed, 0x3241bc0dc00e004855ee, 0x1d00a800c362a, 0x7e83c407603901b817803801a00c0040a646, 0x3e81e80ee07400e805001800800189654, 0xff076817c07e02703e00707664, 0x38c1cc0de06900b005002600e00489669, 0x3200d7ec0070468b]
private def patchWords5_1 : List Nat := [0x640120030090018568d, 0x7703801b80ce01e00b805802000d0060a6ca, 0x2580fc07a037015807066ce, 0xe9071807036d6, 0x1180e807001a00c002066db, 0xf806801a00a004856e1, 0x1fc0f406a005046e8, 0xfd06e80f41b00c001f00600280120020000b6f6, 0xfd07c83781ac01c00d0040770b, 0xff07e80fc0460e607103281880c20130080b714, 0x7e83ec1e60e200800086716, 0x3f01dc0ea067030005c02c0150080971a, 0x5041fa0e106e80f41b002000e00609725, 0x1be0d5062819406e03300a00488732, 0x1fa0fb06e836c2840d400a0048873d, 0x1c60e601600a004c01c00c00488747, 0x1ba0db06f03000240100030000874a, 0xdd06d83540fc01c00d0050774b, 0x7f83cc1d20e20020008674d, 0xf406a03e00c0040574e, 0x7203702f01700b401c00d00608755, 0x460fe01c00c005802801000708756, 0x3fc1fa0e601c00c005802801300809758, 0x1be0c107503901c40d806500b005002600c0048c759, 0x3601100480041b80140090038875f, 0x1b80cc0bc05c00e00486760, 0x6f03500bc05400a00486761, 0xe80182762, 0x2f003800c1b80c801600a004c01c00a0010b764, 0x7e03b81d00ce01800a804401c0070020a766, 0x3f41ea03701981780380140090038976c, 0x7b83cc0bc05c00e0048676e, 0x3741b60d5064817406e03300a0048976f, 0xa407c03c00e00485772, 0xc501f837006801c00c005002400e0020000b773, 0x6e80f402a03e00e00600240060020000a775, 0x3580fc06e02b00e0050677c, 0x1fa0fe07103400380180080038877d, 0xde06e00e805c02800e00487782, 0x3741aa0de00c00405786, 0x1fa0f506e803c1fc0d000e0068878f, 0x3600563000704791, 0x7e031015809401600700080a004c01c00a0030c793, 0x39c1ba0d800e0068030010004001897a2, 0x36013003000847a3, 0x1b20c507703b01d00de00a004887a6, 0x19001837837a7, 0x1a60cf06f004047a8, 0x33c1bc0d600a004057a9, 0x3f41fc0f600a004057aa, 0x6b83041f40f8075007067ab, 0xd70a103f81f40ee00e004877ac, 0x1900a801c37ad, 0x3f81f00d600e005057ae, 0x7383f827af, 0x1f40e806f035007402800a004887b0, 0x6e83781b001c00d004067b3, 0x2107e03e81b801c00d004877b4, 0x1ee0f306e83540bc01c00a004887b6, 0x39c0f805c007001857b9, 0x1b80d606a00b005002600a000887be, 0xdd06d83641ae05e00e006877bf, 0xdd01f80c40420de06d03601940380140070b7c0, 0x35c1dc0e407003781b401c00d005097c9, 0x1ba0cb06400a004c02000e005087cc, 0xec0620de06e034806402600d005097cd, 0x1ae0c106f006847cf, 0x39c00e0de06e03381940c400e005097d0, 0x7e838c02a0e600e002067d8, 0x18c07e03d011807057df, 0x1da0e9073835c19e05c00e003887e4, 0x6c02600f005801c002bb600a000897e5, 0x1ba0c301700b0050026010006887e6, 0x37019002c0140098038012007001097e8, 0x1bc0dc06400e805c02800e004887ea, 0x3d41e20dd06d80fc0460de06800700340140080008d7eb, 0xd70658320050026010007077ec, 0xd83f01d80e6003000867f3, 0xd7016837818c02e014009804001a0070020b7f6, 0x7303701b00c601a008804001c00c0018a7fd, 0x7e83c40bc05600e004067fe, 0x3741aa0c706f036019c03e00e00689800, 0x6e80e41bc0ce06400f806802e00a0048a805, 0x39c1ae0c700d80085806, 0xdd00183781b00c801c00a07808, 0x18e0c500d0050480a, 0x7a02101f0068480c, 0x73804c1ec0360130068680e, 0x3f41e20d906b81f803801a00c00409810, 0x15a013006801415403201500908815, 0xe706e80d004402000e00680300100040018b81b, 0x6f830c1d00e600400186825, 0x7c838c06e0e601e00b06827, 0x1fa0f906e83644829, 0x7e80f40620e601a00880400180080018a82f, 0x6383781b80d800e0068683b, 0x36c1a203c01900905843, 0xec04e02301e00705846, 0x1fe0fd07483981c403201700800300100030008c854, 0x7e80541f00e600800206855, 0x36c1a203c01900905857, 0xd106e03100780320170090785b, 0x74837c18e0ea07103086869, 0x3fc1da0ea07203881c00c406100709873, 0x6380fc1dc0ea07003781b802e00e0068a875, 0xfd07c83741bc01c00d00407876, 0xa083e81c40c200d00086877, 0x6883241b803c01900906878, 0x2f80fc04e07c00e00186888, 0x1f60f706c835c0ae05e00d0060888a]
private def patchWords5 : List Nat := patchWords5_0 ++ patchWords5_1
private def patch5 : Patch := patchWords5.map (unpackEntry 12 13)
private def chunkGoal5 : Prop :=
  ∀ (v : Nat → Bool), tree5.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch5, CheckpointKernel.validCl v e.2

private def chunkCheck5 (trace : List Nat) : Bool :=
  checkChunk 12 4095 96 768 tree5
    (CheckpointKernel.BitStream.mk 0 0 trace) patch5

theorem chunkSound5 {trace} (h : chunkCheck5 trace = true) : chunkGoal5 :=
  fun _ => checkChunk_all h

private def tree6 : Clauses := applyPatch tree5 patch5
private def patchWords6_0 : List Nat := [0x1ba03d07101d802000c00200088007, 0xebcb8200f, 0xcd01183f81f00e206500b005002600d0008b05d, 0x7f83f41d201507500a003400e0060020a074, 0xc80542076, 0x2b80dc02a0e4071012003400e0060020a077, 0xeb07480703087, 0x3f41a60d107103801840c001600a004c0120020008d08b, 0x7f80f404a0d806300e805001c0020008a091, 0x5d01e80e406205e00c0040709c, 0x7e83cc1d20d306180fc05e0f807600a004c01a0090008e0b4, 0xcf01d83f01f40e8071037006c02200d0008b0b7, 0xdd061830419001a00c002070b9, 0xfe07b035830c7, 0x1fa0f5069830c07e02f07100b00500260090008c0cd, 0xcb064807030f3, 0x6b80fc05a0e407100686105, 0x1be01507300684111, 0xe507083881b40d80640008711a, 0x1a00c601800b004c02000d0060811c, 0x1a60c3040803400a00103601300640240110080c13e, 0x1fa0f506c83541a603b07b01780340120040008c143, 0x3441bc0d200900085145, 0x37c07a03501383701b00c601d00a00380180080018d14b, 0x34c04e02506c0318514e, 0x35c1bc0da00d00385150, 0x35c18601106900c8050026012008003801a00a0020d156, 0xec073007002000c00400187157, 0xff07e836407e007071036818401a00a0008b15f, 0x2c80e406e0350118008616d, 0x32404e02506c03185170, 0x9203d01980a404a01c00900108171, 0xfd079039807003201300807188, 0x1fa0c9079037018003801900a004c02000e0038c18c, 0x1fe0e706280f406e033013806c1b80d806903401900c601d00e006801c00a00494190, 0xf00710308078032013009004001a0080008b199, 0x3c80e406e035011800861a1, 0xd203d01980a404a01c009001081a5, 0x3c80e406e025002000861a7, 0x9c04a0d8063004851bf, 0x3fc1fa0dd06a80f41b00d006503080740280130070d1c2, 0x1fe0ee067030005c02c015008081ce, 0x37c19603c01b000851e9, 0x3fc1fa03f01d80ac1f0038008000891ec, 0xfd07803981b00d0063030071f0, 0xe901f80f407603707d03e01cc02000e0068b200, 0x1f60f5072817c08a01a00a0020820b, 0xf407602707903a81c803e0190050920f, 0x6c02601c00500085219, 0x1500183f81d40e40710068721a, 0x540260d806403185239, 0x4e02506c0318423b, 0x1f20e401a008804001c00700108248, 0x1f60f507281940c401a00a00088263, 0x37c18a02c01400985265, 0x3f41e80e201f00e806803200c00489267, 0x9800c07402800d00506273, 0x1820d806400e807002800e00308278, 0x36c1820c801f00e807002800c0030927b, 0x1e80ec06e02906c034019400c0020008a27d, 0x35c1e40ee07603a81cc0e401900a004c02000d0050d288, 0x7983a40be03f015802c00e00101a00c805002600a0048e28c, 0x1e20ef07483841cc0e200d0008828f, 0x7480ec0360e607000c004c02000e0010a290, 0x3cc1d20fa07100f006401a009000892a4, 0xcb063805032b2, 0xf807401a00a003852b5, 0xeb070807032b6, 0x31c0720e806e035807c03000d000892bf, 0x38c18e0c307c03b01d40e606e033007002a0110008d2c2, 0x1ec0f007203881b40d8064000882c6, 0x3841ae0e606300c8050026010006892c7, 0x7b03b0038014008003062c8, 0xdc06703281880c0017009072ca, 0xff07803881a00ca061030072cd, 0x1be0e2070030818002c014009882d2, 0x31c1b80d600e001052d6, 0x3c41ca0e200d000852d9, 0xfa07a03a01b80d206200f807003000d0008b2da, 0x7602507803b01cc02600d006082db, 0xf301d804c0060c000e005072e1, 0x1b002800832e5, 0x7c83b4152011005802407003001600a8a2e7, 0x7f83941c60df060817c62ed, 0x1d80dc0bc05400d005062f1, 0x1c20d1071036818403c00d000882f2, 0x1fe0e9070817c07e02d015802c0020aa0350020c2f4, 0x7d03a0034014007002062fd, 0x1d203f01e80ec07203707d039804402000e0068c300, 0x9800c05c02c01400306313, 0xec06e0d20630300531b, 0x3fc1f20e100e0030532e, 0x3041ac0cc01c00c005401c00a0030933b, 0x6f03681b003e01d00d005c01800a0040a33c, 0x2600307503901c403a00d0050833f, 0x1b00b003801400800306340, 0x7f83981c00d2064031818001c0020008a345, 0x9f83741f40e200d00086346, 0x19e0c101c80dc1d40e4071032018c03c0140008c34c, 0x572809c04a0d80630048634e, 0x3fc1d20fa07103781b801a0090008935a, 0x1fe0e701b809c03601c00a00088362, 0x7f80f404a0d8064031807402800e0008a363, 0xff07480f40660fa07103781b80ce00d0008b364, 0x1ee0e101b809c1d40d806903188373, 0x1f40ec06200800085377, 0xcf01e83c01cc0e2070037806c0300100060b381, 0x1fe03d013808c1dc0e001200808382, 0x1fe0c901e806c1cc0d8069031807c03a01c00a004c01c0020009038d, 0x3b41ca0fe00d00605391, 0xf806801c00d00485396, 0x1fe0f501e80ec04e0ee071038083a6, 0xe404e0ea072038819003c014000893a7, 0x1380941b00c6062004863a9, 0xdb06680440120d801a00c004402000e0060b3c8, 0xf301f809c1d40e4017009073db, 0x3741b603f06400c005c026011008093de, 0xdb01d80dc18c0c0018008073e6, 0x1180f806401c00c004863ed, 0x36c18e0dc00e001053ef]
private def patchWords6_1 : List Nat := [0xbc07c03600a004053f3, 0x3ec1e60db0608398060026010007093fe, 0x7602100e00304403, 0xff07080dc04e0d806903180380140080030b404, 0x6f836c18a06502f01680b00560270038a406, 0xf3074802c00e00103501280640280130080b407, 0x1fe03f01183a81cc0ca06203088408, 0x1f00d803801800a00406409, 0x79838c03800e0060020640c, 0xc700483581880c200e0010740d, 0xe3063808c0360ca062030807c02e01600a805001c00c0048f40e, 0x3dc1e601a00700205410, 0x33418203e01c00605416, 0x1a60cd012008804001a00c00508417, 0x1fe0f600e005002000c0020008841a, 0x1d80b41a40c60600098641e, 0x1da0e500d00604421, 0xe9073038006403001300807424, 0x31c1e40e407100c805c02801200880340140070020d426, 0x3fc1980c806300a80480220100070942a, 0x1fe0cc06403180480220020008842b, 0xff07203881940c40610300742d, 0x3f81ec01c00a0040542e, 0xc1012806c1a003e01e00b07430, 0x7a013007838818403e01800608431, 0x2ba407c03400d00485434, 0x3f300e80e83463, 0x5603e01b00084496, 0xfd072838403401400700207497, 0xa804c07c0340180068649e, 0x7883881b80ce06200d004401a00a0008a4a0, 0x33418a03e01c006054b0, 0x3e817407a03b01a80a464b2, 0xff01d83401980c806300c004c0220020008b4b6, 0xe206e033818803401800880340140080008b4b9, 0x1c80d41b80ce06200b864bb, 0xc106f036007c03a01c007074c2, 0x1fe0e903d01e00bc05a02c012084c3, 0x1d804407c03c017007064c8, 0x3c41de0e607100e006402600a000894d4, 0x220dc06c035818c02400e001884d5, 0x6e834419003a01a00a064d6, 0x2906e03601ac0c600e001874e5, 0x1f20ef07100084504, 0x6e83e01c403c01c00c80300140090008a508, 0x7a03b01c80dc05201c0060010850a, 0xd1064806c1a40c600e00487513, 0x7e83d41b20d7069817803801800a0048a514, 0x6e809c04a0d806300486515, 0x5f01f808c0c804400200087518, 0x35c1a601a00700205523, 0x69817c07e02507103381900c00170008a52c, 0x3c81cc0dc06c034818c03401100809530, 0xa837019c0cc06403180380180090030a533, 0x6f83241c80e20020008653e, 0x3f41b20d706980fc04a0e207003080500260100070d541, 0x1c203d01d806c1cc0da06c032804c0240100008c546, 0x3641aa0d600e00105547, 0x3f41ba0d507c03600740340140080954d, 0x7f83c41ce0c5007801c002bb607e03b819c0cc064031806002a013008804001c00200096550, 0xf407601b07303801b40d806500980480220100008d566, 0x7380f41d00e001800980480200020008a56a, 0xd906183580580280130070756f, 0x3fc1a60c907803881ac0c20600070957c, 0x35c18e0c300d00385581, 0x6e835407a03306f03480bc03e0090008a586, 0x1b20c506b03200580280130050858d, 0x7e83641fc0d600e0050658f, 0xd806300e006403001400987591, 0x1bc03e01e00d003801800a00408594, 0x34c19e0cc00800305595, 0xd907a03901c40e006103007596, 0xfc07802c006045a7, 0x1a6027012806c1bc0da019005085ab, 0x3fc1da03b01683901c40c000e005002000e0060020d5b3, 0x7f83f41b20d701f80941c40da064030806401c00a0048e5c3, 0x1fe0f3076809004402000e005002000e0060020c5c8, 0xdc06c035818c02600e001875cc, 0x2506f036018c038019007075cf, 0x7e83d41b20d7069817c04a0e206100b005002600e0048e5d1, 0xd906280941f00f0073036819002c0140098b5df, 0x3f01d80941c0032013008075e6, 0x1fc0ee0710070030014008003885e8, 0x3fc1de0ed01e80a41cc032013008095ef, 0x1fa0f506b834c0bc01c00a004885f4, 0x5f01f809404601906f007075f7, 0x1f60f506c835c1aa03f07e03881b80c200d0008c5f8, 0x1fe0ef01e80a41c403401000088609, 0x3dc07e0fc071036818401a00a0008961b, 0x3f41c20fe00d0060561d, 0x1b80d806b031807802400e00188620, 0x1fe0fd078831407a02907103501980c80610070c621, 0x5b01d80dc0f807a02e00707622, 0x38c0fe07d03180705627, 0x7702b80ec07203701481e0762b, 0x7f83c41b201500183b81b80d6066032018c030015008804001c00c0019262d, 0xfe01a008804001c00d0040762e, 0x5a0f007100f806001800800088645, 0x7e83dc1ea0dd06c83881b40ce06400e006402a0080008e647, 0xfd407c03a01c0060564b, 0x7b83bc07003201300086663, 0x6b83041bc03e01d00e0666c, 0x1b20c500d83b81d80e806f033819803e0180050c66d, 0xee03701780840d004e02401008671, 0x1c60df06980f404e01b06c031807c03a01c00d0c675, 0xcf01f83901c40ca064031807802e01400980480200020008f67a, 0x19e0ea07203881900c601a00b00500260100008c67b, 0x1b203d01380940020ee070035019803e0100008c67c, 0x33c1860380190098567d, 0x2a81780a401c00c00486685, 0x1ae01b07f03981c00da06c03200500260100070c688, 0x1fe0fd074812406e03300e00488689, 0x641b80d600e0018568b, 0xfc0420da06c032819002800e0030968c, 0x7e02106d036019403600e0030868e, 0x6a834419c03c01700906692, 0xbbb01d80dc369b, 0x3fc1cc0e001900a004c020002000896a4, 0x7f839c048022002000866a5, 0x3fc1c20fc07303881b40d806400900440200020008d6a6]
private def patchWords6_2 : List Nat := [0x7b83841d40da06c032866a7, 0x5201b07803a81c401c009001086a8, 0x6883141900c601d00d00500180080018a6a9, 0x7b83941c20da06c032066aa, 0x3681b00c806300f0070028002000896ab, 0x2c80e406e035021000866ac, 0x3bc01e0e4071032018c0c003c016007c03c01d00b8050024010000916ad, 0xd9067800836ae, 0xc7075039005402400d005076af, 0xdd06a80dc06605e009000876b0, 0x1aa03701983781a405e009000886b1, 0xf404e0ea07203881b003600c000896b2, 0x7a03901b000846b3, 0xbc056008000846b4, 0x1e83a81c80e206c032018c0360140008a6b5, 0x7f838c1980c8063007066b6, 0x3d01583601900c601c005076b7, 0x4e02501b005046b8, 0x5041ee0f3067032056b9, 0xdf071038018002c014009876ba, 0x3d01a81780ac00c002000876bb, 0x1e60e9008000846bc, 0x3901a81780b401a00c005076bd, 0x1fa0f901e80a41cc0c8063030086be, 0x7f83a407e03901a808c0b401a0040008a6c4, 0x6383c81d40e407100b805802800d0050a6c5, 0x3c81d40e4071032818802e01600a096c7, 0x1d20e6072038805c02c014009804001a0080008c6c9, 0x3341920c500d005056cb, 0xe901f838805c02c014009804001a0080008b6d1, 0x73839426d3, 0x3e41ca0e1071000856d4, 0x1f80b41c80e2002000866d8, 0x1fa0e906483a81c80e2065030886e1, 0x2d015808436e2, 0xae900a803c36e3, 0xcd07e00f807803a012008804001c00d0040b6e4, 0x1e60ef008000846e5, 0xff07e00f003801a009004076e6, 0x3f013837019c0c401e000876e7, 0xdf06e033803800e006001076ec, 0x88014074038014006066ee, 0x36015009807046f3, 0x76033008003046f5, 0x3b06e03601ac0c600e001876f6, 0xff07703b005c02c01500a076f8, 0x1fe0f006803301940c6061030086fa, 0x3400a03e01d00e05706, 0x7f80dc04e0fa07700a0670c, 0x3fc1c60da06c03381900c601800b004c01c0090010d70d, 0x4400a03a01a00a0570e, 0xd3068032806002c0150088770f, 0x1fe0df06983340360fc074036018c0c200e0010c710, 0x6e800c1b00c801c00a06711, 0x4c00602e01600a05712, 0x27e0ff00a80441f80c600e00488713, 0x69830c06602701180a06715, 0x27e0ff00d83f01980c806300e805001c0090010c717, 0x1fa0f700683901b003e01d00e006802800c0010c719, 0x7c03a01c0068471b, 0x19009800c371c, 0x541b00c80630020571d, 0x3541a201c0070010571f, 0x2edc07a02901280f85720, 0x6f833407a02901a008804001c0070010a721, 0x7e83c41c403a01a00886722, 0x60fc07203881b80c601d00a804401c0090010c723, 0x13f07f80f405201b00183301900c601d00d004402000e0048f724, 0x6c00a0d60680330573c, 0x3dc1e603701983b85748, 0x7f83cc1de03d01480806749, 0x4fc1f601b07e03901980c600e0048974c, 0x6980541b80cc06403180380180090030a74f, 0x3fc1ce0ca06203085752, 0x4fc1b601b07e03901980c600e00489755, 0x3f41ba0d506c00e806802801100809757, 0x66a05d01e80c40d80660260118875b, 0x7f83b41ce0df062817c07a03701980c40380120060010e76b]
private def patchWords6 : List Nat := patchWords6_0 ++ patchWords6_1 ++ patchWords6_2
private def patch6 : Patch := patchWords6.map (unpackEntry 12 13)
private def chunkGoal6 : Prop :=
  ∀ (v : Nat → Bool), tree6.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch6, CheckpointKernel.validCl v e.2

private def chunkCheck6 (trace : List Nat) : Bool :=
  checkChunk 12 4095 96 768 tree6
    (CheckpointKernel.BitStream.mk 0 0 trace) patch6

theorem chunkSound6 {trace} (h : chunkCheck6 trace = true) : chunkGoal6 :=
  fun _ => checkChunk_all h

private def tree7 : Clauses := applyPatch tree6 patch6
private def patchWords7_0 : List Nat := [0x1680341f80e200200086002, 0x3a407a02107e03b01cc0da06400e00640280130008d015, 0x2b01380503044, 0x560020008305c, 0x3fc1f80e201e00b804801a00800089061, 0xe202b00083063, 0xfe06501d80d404a01a00a00208067, 0x760de02b00084068, 0x460e207000f807401a00800088069, 0x7e83a41be03901383901c403c0140008a06a, 0x1e00e206f00f807801a0080008806b, 0x3541a203c0170090506c, 0x3f01e808c1f00e807300e0706f, 0x9804400a03a01400086072, 0x3f41e20e200d0008507d, 0x1fe0e907100c80540240020008807f, 0x8407c03c00e00605086, 0xba05902b00084088, 0xdf060817c0c80620220108708c, 0xf7072038006402e0120080708d, 0x1c20db01c808c1cc0e201f00f004801a0080008c08f, 0xfa03d01d80d405201a00a00208098, 0xdd01d837807c01c00d00487099, 0x1ba03b06f030807c01a0080008809b, 0x3b011804c1bc03e00d0008709d, 0xfc0460ec0740398509e, 0xf807803a81cc0380180050709f, 0x3b01180141bc0dc01f000870a1, 0xf407602300983781b803e00c000890a4, 0x6280f406a0de01800b005002600d0050a0a5, 0x3f41e201a00a002050a8, 0x360fc07403901c403a01c00880240040010000c0ad, 0x7f83b41c8004001000060b0, 0x1fc0ec074006000850b1, 0x7f830c07203701983f007801a0090008a0b5, 0x7d83a407a03b01180141cc0de06703200580280130008e0ba, 0x1ca0db00d804c1f803c002000880bf, 0xff07e837c1cc0e006100b00500260100008b0c7, 0x73838c2110, 0x1be03d01d83981c40dc011008003400e0040008c13e, 0x1be03b07303881b803e011008003400e0040008c143, 0x6e03601ac0c600e0018614b, 0x1d202301083f01d80e606d03200640280130008c14d, 0xf406202200d00085156, 0x1fa0df01c80d41f00e803c01600ac0280040008c158, 0x37407a01b00a836018c01c00900189161, 0x7f83941ba0d500d83b018403c0090008a162, 0x3f01d00e401d00b805001c00900109164, 0xff077038005c0280120080716e, 0x1280f807402200d00086175, 0xff01f80f40520e2066032004402000d0008b176, 0xd706480fc06e031014809c1c40d806800f002000c0020008f17d, 0x4203e00e00684184, 0x1ee0d701f83b01c40dc06703301880c001e00c804802000800090185, 0x30c07e0de01d00a00340120040008918a, 0x3b815c072037014809c6193, 0x3d01d83981c40dc067031004401a0080008b198, 0x6f80ec1c40dc06100f807801a0080008a199, 0x3fc1be0ec07403980480220020008919c, 0x3f01a83b01bc0dc02b00f00580120040008b1a8, 0xfc076008000841ab, 0x38c1fc01c00d004051b1, 0x1fe0fd01f80d404a0ec07500a081b3, 0x6b834c06602d03a01500a40140090030a1b6, 0x32c050026010000851b7, 0xff07e83a406e03303c01600380180090020b1b8, 0x1fe0f707783b407a03501780940d00520240070028012006001101bc, 0x7181d802000c002000861c5, 0x37407601106f00f804402000d000891cc, 0x7f808c03600d07400f00580120020008a1cf, 0x31407603706f030006002000d005091d0, 0x6a80f406a0fe009000861d2, 0x3741bc0da00d000851e8, 0x1ba0d306183b0198056004000881fa, 0x1ba02506f034007c01800a004081fe, 0x1780b405800e00685201, 0x9c06c02200200085209, 0x3fc1bc0dc02b008804001200400089210, 0x7f83740760e206f008803400e0040008a212, 0xd706783f81e00c000c0008721e, 0xe907e03c81cc0da06400c80500260100008b220, 0x1aa05d02a80f41f80de01d00d00440120020008c221, 0x7183741b60fe00e00606222, 0x1fe0dd01d80141c40de01100088226, 0xfc1f80f007203881c00de01c00c804c01a0080008d228, 0x6180dc1f00e8073037807002800e0048a24b, 0x1c40de06e00f804401a00800088277, 0xba05501e83f01d80e601d00e006803001500900440120020009027c, 0x3b80fc072037014809c02000c0020008a27f, 0x1d804c02200507303881bc0dc0110008a28a, 0x3fc07e03b07400f002400c00200089293, 0x334188032012008804001a00c0050929a, 0x7b83841f80e600d0008629c, 0x2ba402200d004801052a0, 0x3fc1ba0c3074039818c0c000e003092b8, 0x6e83541fc0de06c035819c0c80090008a2bb, 0x7f837c1c40c201c00b00500260100008a2bf, 0xfd07080f403600d07a03a01cc0e201800980400120020008f2c1, 0x3c41de03d0730388064026011000892c6, 0x7a039001000042d0, 0x31c1b40d400d000852d4, 0xff07e836c1aa03d07a03b01d00d806403000680280090008f2df, 0x1ba0db069815806c022004000882e0, 0x2506f03501a003e00a004072ed, 0x1fe03b01180141c403e009000882f3, 0x3ec1c203c01b007052f4, 0x7e838c1d00180040018632c, 0x7f83f41be0cf01c83981c40e006e00f00580280130008e332, 0xd707e03c81cc0e407003781b80d200d0050b33a, 0xa404a0f8078039807c03800a00489341, 0x3f41be03f07a03a005000c00200089348, 0xc701b809c19c0ca01500907349, 0x3fc1f00e8071037819803e01c00900440120020008d355, 0x3741860e8070037803401200400089356, 0x1fe0df01f80ec04602100980441c40dc01e0008c35c, 0x7f83f418603f01a83c01c00de01e00e80340120040008e37a, 0x6f81540a20f0071038007403801600a004c01a0080008e391, 0xdb06c806c1f803c00200087402, 0x3601106d032818403a0150018840e, 0x1a0fc07403881bc0cc01f00900440120020008c41f]
private def patchWords7_1 : List Nat := [0x2d01283781a80d000a00407423, 0x1ca0ec06a03401980c600a00308431, 0x3440ee05502883780c404200d00089497, 0x6180f406a0fc07903a01cc0e4070037805001a0080008e498, 0x7e83c01d003001100800340180040018a49a, 0x1bc0d801e00c804801a00c004084a1, 0x7d03501880b4050025010874a2, 0x1f80ec06202106e033819803c0110008a4a6, 0x1c603900d80341f40f807500d00400120020008c4aa, 0x6d830c07203500983f01bc01c00c0010a4ac, 0xaa03d01a80940a401c009001084af, 0x7e0ec07400a0040004001000084b2, 0x1f80b4044004001000064b7, 0x30c07601300883781b803e00d000894b9, 0x1fe0dd01e80ec04600507103780580280130008c4c2, 0x3fc1fa0dd06d835407a0ec07403981b00c80090008d4c4, 0x1fe0f507283741b60c600a004884c5, 0xff06e836c1b20f800a004874c6, 0x3fc1f20e506e836c1f40c2009000894c7, 0x1ba0c301e80d41bc02600d005084cd, 0x1fe037019806c0220fc06c03401940c201d00d005002000e001904d5, 0xf907780083504, 0x6c835c1aa0c303401580900420040008a508, 0x1be0e407100b005002600200088518, 0x1fa0e906e83e00740340140080852c, 0xcd01f809c19403a00c00487533, 0xdd06a80ec07c01c00d0048754e, 0xff06e80ec1cc0e206f030807802c014009803400e0040008f56f, 0x1f603b078038807c01800800088577, 0xff06e836c07e03d071008804001a0040008b57a, 0xc307903981c00de01e00b804801a0080008b57b, 0x1a83f01b00d001e00e00540180070008a587, 0x1fe03d01d808c1cc0dc069031818002c0140098c588, 0x6b835418e07f03380086589, 0xff06f837407a03b011838807c01a0040008b590, 0x3fc1be0dd01d808c00a0e201f00089593, 0x18e03f01b80a404e02400d00508599, 0x1fe0ed071009004402000d0060859c, 0x6e0da067032007c03400a0048859e, 0x18809c04601b07d03e01d40380090008a5a2, 0x1ba0d501e83e81e80ec07403401840c000a0048c5a8, 0x1fe0df01f80ec04602107103700340120040008c5b6, 0x6380dc03601106d032807402a00c0018a5cc, 0xb404a03c00e004855e5, 0x3f41b601b07200f0058024009000895ec, 0x3fc1be0c501f80b0050024002000895f1, 0x7f80fc1980c806300b00500240020008a617, 0x1e80ec04603e00c00406619, 0x7f839c05c02a0120008661b, 0x7f03380dc04e05602100087627, 0x1fe0df01d80dc026011071037018403c01c009804001a0040009064b, 0x3e01e003801800a805001c00c0020964c, 0x3fc1be03d01d808c026011071037007c01a0040008d669, 0x1b80d201e00c804c02400d00508675, 0x7f83340360c806300f00580240090008a67a, 0x3fc1ee0dd06d835407e02301083881a00c201e00c803401200400091689, 0x320030090018468b, 0x3941ae05507f03700a40120020008968d, 0x38c1f80c601800a804401c00400189698, 0xf406a05e02b0008569c, 0x18e0dc06500e805c02a00e001086f6, 0x5e02706d033819402a00200088702, 0x5a02300c00484718, 0xcf011806c0220dc06d035819402c0150018b732, 0xd9066832805c02a0120008773d, 0xfd07703981b40ce065032018003a01c00c00540260110070f746, 0x17808c07001800900186750, 0x6c835818401c00200086751, 0x1ae0d300980444765, 0x1fe0fd01183d01b40ce06400e80680280090008c77f, 0xa407801c00900105781, 0xec07c03c00e00485796, 0xff07e839807003201600a004c0200020008b799, 0x6583200500260100008679b, 0xfa077036819c0ca0640070779c, 0x3ec1ee0320130080579d, 0x7e03d81dc0ec07503901b40ce0650008a7b1, 0x3f81b406c03400a003067b2]
private def patchWords7 : List Nat := patchWords7_0 ++ patchWords7_1
private def patch7 : Patch := patchWords7.map (unpackEntry 12 13)
private def chunkGoal7 : Prop :=
  ∀ (v : Nat → Bool), tree7.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch7, CheckpointKernel.validCl v e.2

private def chunkCheck7 (trace : List Nat) : Bool :=
  checkChunk 12 4095 96 768 tree7
    (CheckpointKernel.BitStream.mk 0 0 trace) patch7

theorem chunkSound7 {trace} (h : chunkCheck7 trace = true) : chunkGoal7 :=
  fun _ => checkChunk_all h

private def tree8 : Clauses := applyPatch tree7 patch7
private def patchWords8_0 : List Nat := [0xd0008200a, 0x7f83f41bc0da00900086017, 0x7f80ec1f80de0090008601d, 0x3f01e80ec0460e80730098701f, 0xff00880083021, 0x7f83641f80e807303881bc0da0640008a030, 0x2b0008205c, 0x6b80f40460e807303801b80da06703201800320080008e05d, 0x3f01d80e807103701980c801400089061, 0x19a03d01183781b40ce06400f807001c00c0048c063, 0xaf100880243065, 0x3f41da0e100d00605067, 0xff076809004402000d00607068, 0xf107603a01a80ce06603207069, 0xe707e036819c0c80090008706b, 0x7f83f01d00e607103781b80da0640008a072, 0x3a41f801c00900105079, 0x1ba0d906b83881c00d00620308807c, 0x7f83f41c40de0090008607d, 0x36c1bc0dc00e0048507e, 0x1e80a41e00e200800086080, 0x3641ae0c507e03a01cc0e206e03681900100060008d081, 0x7180ec06e0f8074036819c0c801c00c0a083, 0x7e03d01483901c402201000708084, 0x6e83541f00f000c00406085, 0xff076809004402000d00607088, 0xda067032007c03400a0048708c, 0xfc072036819c0c80090008708f, 0x7f83940d203701480086092, 0x37c18a0c3060817c5093, 0x7f83f01d00e607103781b40c80090008a09b, 0x3fc05201307e03981c40e006f03701b00ca0100008d09d, 0x7e0ec07403981c00c4061000880a1, 0x2307703a01cc0e0014008070a4, 0x15d2011006802440a5, 0x18a0fc07603981bc0dc00d005080a6, 0x6e83641920de009000860a7, 0x1b40d80650320074038009000880a9, 0x6e80f405201307e03a01cc0e207003781b40d80080008e0aa, 0x1ba02901283781b003c008000880ab, 0xf404e0da0670328190028008000890ac, 0x3fc1fa0dd01e80a41d00e206d000890ad, 0xef07300e0064026008000870ae, 0x7b80dc1f80e8073036819c0ca06400f006402a0080008e0b2, 0x7e83a01cc0de06e03680740280090008a0b4, 0x3f407a0e006d03601a00ca06100a090b5, 0x3f41be0c3074039818c0c000d006090b7, 0xfd06e836407a02906d007070b9, 0x1c603d01d80a41f00da06703200600240110008c0ba, 0x5e0f807403981a80c2014000880be, 0xfd07c83a019c0c8060000870c3, 0x3f41ba0f007503981b40c801e00e80700280090008d0c7, 0x19e0c706f0050410f, 0x1fa03d01d808c1e00ea0730008813e, 0xdd01f83a01c40e006d03200740280110008b143, 0x6780e41d40e607203881c00c806300f00580280130008e14d, 0xff07e83a41b60e606f03601a00ca0600008b156, 0xcc05202200800085158, 0x7e837419203d07403781b40280090008a15f, 0xfd07403981b00c806303007162, 0x3fc1f20e806a03381900c000e00309166, 0x1e83e01d00e606d035019c0c806000a0a16d, 0x7f838c1be0c506400706175, 0x7e837c1b60e807303881b00c80630008a176, 0x7f837c07e0ec07400086178, 0x37c1920dc00900085179, 0xfd06c83a01cc0da064030807c0280090008b17a, 0x37c18e0e40710008517e, 0xdf06c83341e80e407103807185, 0x1fa03d01a83c01d40e607103681b00c80140008c18a, 0x7e839c1be0d907903c01d40e4071036819003e0090008e18e, 0x3fc1da0d707003781b40c200d0050918f, 0x1be0db06380084196, 0x37c19a0e407100085198, 0x1fa0db06c80f41f40f207503901c40e006e033019002800900090199, 0xd7067830c0de0130080008719d, 0x6e835c1820610098008619f, 0x2200906e033018803c00e006881a8, 0x37c0fe063011000851be, 0xdf06283b01d00e600d005071d0, 0x7602507603a01cc02800d006081e3, 0xc406100a8048022010007071f8, 0x1be0d506283b01cc0dc00d005081fa, 0x32c1d00e607000085204, 0x7a03b01a831018402401100708210, 0x1fa0f207303781b80d800e00688227, 0xdb06283c01d80e600d00507264, 0x19808c1dc0ec07400a0628e]
private def patchWords8 : List Nat := patchWords8_0
private def patch8 : Patch := patchWords8.map (unpackEntry 12 13)
private def chunkGoal8 : Prop :=
  ∀ (v : Nat → Bool), tree8.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch8, CheckpointKernel.validCl v e.2

private def chunkCheck8 (trace : List Nat) : Bool :=
  checkChunk 12 4095 96 768 tree8
    (CheckpointKernel.BitStream.mk 0 0 trace) patch8

theorem chunkSound8 {trace} (h : chunkCheck8 trace = true) : chunkGoal8 :=
  fun _ => checkChunk_all h

private def tree9 : Clauses := applyPatch tree8 patch8
private def patchWords9_0 : List Nat := [0x81002, 0x2906d03203004, 0x7f83e41ca01307400506007, 0x5201b00983f01b00c80130070800a, 0x1ba01306f036807c03c00e00508012, 0x1d01f00483014, 0x1d20d900983f018803e01900a80380140080010c015, 0x3f41d20d801f00f003801800a004001c00c0040010d017, 0x36418a0130640050501d, 0xbb701e80a4301e, 0xf40520f807803501840c000c00409021, 0x3200500e00484024, 0x1b203d00d804c00a0fc06200c00540260110070c028, 0x6c804c1b40c800d00506030, 0x3641bc0dc00e0038505c, 0xe901480541f80da00e0048705d, 0x1b203f00d80141f80da01e009004401c0090018c061, 0x3f41d203d0148070506a, 0x6c833419c02e0120080606b, 0xff01e80b40260e2015008803801a0080018b070, 0xe5f00ab9803072, 0x3f41f203f017806c07802401100700300120080018d077, 0xff06f83f01b801c00a004802000e0060010b07d, 0x7b83841b40d80650070607f, 0x3541b80d801e00b804801800800189080, 0x1fa03f004801c00a03c00e00488081, 0x6c83541b803c01700906083, 0x7e83e01d00e606d03601900180080018a08a, 0xfd06c83e01d00e606d03200300120080018b08b, 0xfd06a833c07a035074036019003e01500880380120070010f08d, 0x14805400e0fc00e0048608f, 0xd900380141b40c800a00207090, 0x7a02901f007003001400900408091, 0x1fa0dd06c83241c40da06503008092, 0x1fe01100483f003801200700108094, 0x2900983f01b403c00e00507096, 0x3fc02200907e03a01b40d8067032003800c0030010d09a, 0x1a60c906f0040409b, 0x6f831c0540240110050609d, 0x7f837c1f80dc015009004401c00a0018a0a1, 0xc802020a7, 0xf40720d4061030050a9, 0x3d06c032018c0c0014009870aa, 0x3d06f03601a803e00c005070ab, 0x1f201d074038040ac, 0x1b60c106f007040ad, 0x33c18e0dc00e001050ae, 0x19e02906e0360038012003001080b0, 0x1b203d01a803c1f80e806e036819c0c801b00c00540240110070030014009001140b1, 0x1e80841b40d800d006060b2, 0x7c83bc1e0036018008860b3, 0x6c835407a021004801c00a0fc07403981900c600e0048e0b4, 0x907e032005402401100700280120070010b0b8, 0x1ba0d900e832040b9, 0x7b80f41d00e606d03601940280130070a0ba, 0xd901e802400e00507e03a01cc0c8015009004401c00a0048f0bc, 0x7f83cc02200907e03a01cc0da067032003800c0030010e0be, 0x3fc1b201b00880241f80e807303681a80c801c00c00540260110070030014009001150bf, 0xf106c835401e0fc07403701b40c800e0010b0c2, 0x4401203e00e0060028012007001090c3, 0x3b01d0030016005002000e006002090c7, 0x7983c41d00da067032060c8, 0x1fe0e901f80a440ca, 0x1fe0e701e80a402400e005001080cb, 0x1e80f806401800a004860cd, 0x1d203f0148060028012008003880cf, 0xfb06c83341f80e8073032018c0c400e0030b0dc, 0x1fa0f900e83a040dd, 0x7e80a403a0c801e004860ed, 0x1b80841f40f807500a86107, 0x6f831c02a00700e00106108, 0x1fa0cb07403981b00c800e0050811a, 0x3641aa0dc01e00d804800e00200009122, 0x36419a03f0148328513e, 0xfd07703a01b40ce06403007140, 0xd9067837006c03001100700300120030010b143, 0x1fa0db01e83c01cc0e406c032018c0c00140010c176, 0xf707703a01b40ce0640300718b, 0x1b809c1b40ce065005061a0, 0xdb07903c01cc0e0063030071ac, 0x1e80841b40d806400a061c2, 0x1b809c1b40ce06400a061e8]
private def patchWords9 : List Nat := patchWords9_0
private def patch9 : Patch := patchWords9.map (unpackEntry 12 13)
private def chunkGoal9 : Prop :=
  ∀ (v : Nat → Bool), tree9.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch9, CheckpointKernel.validCl v e.2

private def chunkCheck9 (trace : List Nat) : Bool :=
  checkChunk 12 4095 96 768 tree9
    (CheckpointKernel.BitStream.mk 0 0 trace) patch9

theorem chunkSound9 {trace} (h : chunkCheck9 trace = true) : chunkGoal9 :=
  fun _ => checkChunk_all h

private def tree10 : Clauses := applyPatch tree9 patch9
private def patchWords10_0 : List Nat := [0x39c1000, 0xf81001, 0xa41004, 0x4c1007, 0x3500e00503008, 0xdd00e0050300a, 0x1f20e800e0050400b, 0xd801c1b802c0130070600d, 0x74806c1f801c0040018600e, 0x3f41f20e906e80e05012, 0x1fe0fb07983941c60e106983440fe03301780b4036011007803415406a00200014014, 0x5f01f82015, 0x7083041f80f800e00306017, 0x1aa0dc01e00b804801800800188018, 0x3f404200900383901c40e006e033019002600e0068d01a, 0x7e830404200900380141b803800e0068a01c, 0x7f806c1f803c0130070601d, 0xec0660f007600985021, 0xff07e83dc1d60d501d808401a0cc06500d004c01c0080018f022, 0x37c1c80e2070032018c02600d0060902e, 0x1fa0e906f83901c40e001300708032, 0x1be0c901380704039, 0xff07e838400a0e807303501980c800c0018b03a, 0x3cc1e20da0670320503c, 0x1d20df00d83881b802c0130070803e, 0x1d20df0648070403f, 0xdd06883a0304a, 0xdf06c831407a01b06e036819003400e0048b04e, 0x64837018801c0090010605d, 0x507c03c01d00e600c0018708a, 0x7d83c41f80dc06903106142, 0x2bc4012007002abe0514a, 0x3a41be0c707503885166, 0x3a41be0c70750388516b]
private def patchWords10 : List Nat := patchWords10_0
private def patch10 : Patch := patchWords10.map (unpackEntry 12 13)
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
private def patch11 : Patch := patchWords11.map (unpackEntry 12 13)
private def chunkGoal11 : Prop :=
  ∀ (v : Nat → Bool), tree11.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch11, CheckpointKernel.validCl v e.2

private def chunkCheck11 (trace : List Nat) : Bool :=
  checkChunk 12 4095 96 166 tree11
    (CheckpointKernel.BitStream.mk 0 0 trace) patch11

theorem chunkSound11 {trace} (h : chunkCheck11 trace = true) : chunkGoal11 :=
  fun _ => checkChunk_all h

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checkpointFalse (v : Nat → Bool)
    (checked0 : chunkGoal0) (checked1 : chunkGoal1) (checked2 : chunkGoal2) (checked3 : chunkGoal3) (checked4 : chunkGoal4) (checked5 : chunkGoal5) (checked6 : chunkGoal6) (checked7 : chunkGoal7) (checked8 : chunkGoal8) (checked9 : chunkGoal9) (checked10 : chunkGoal10) (checked11 : chunkGoal11) (hv : ∀ c ∈ makeRecipeCore 127796308 0 ps109 [(11, false)] 1973 c109_n12input, CheckpointKernel.validCl v c) : False := by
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

end CheckpointCase_c109_n12

private theorem c109_n12 (h0 : CheckpointCase_c109_n12.chunkGoal0) (h1 : CheckpointCase_c109_n12.chunkGoal1) (h2 : CheckpointCase_c109_n12.chunkGoal2) (h3 : CheckpointCase_c109_n12.chunkGoal3) (h4 : CheckpointCase_c109_n12.chunkGoal4) (h5 : CheckpointCase_c109_n12.chunkGoal5) (h6 : CheckpointCase_c109_n12.chunkGoal6) (h7 : CheckpointCase_c109_n12.chunkGoal7) (h8 : CheckpointCase_c109_n12.chunkGoal8) (h9 : CheckpointCase_c109_n12.chunkGoal9) (h10 : CheckpointCase_c109_n12.chunkGoal10) (h11 : CheckpointCase_c109_n12.chunkGoal11) : ReplayGoal 127796308 0 [(11, false)] :=
  recipe_sound (pairPermsOK (ps := ps109) permsOK109) (by decide)
    (fun v => CheckpointCase_c109_n12.checkpointFalse v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)
namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1

def H1 : Prop := CheckpointCase_c109_n12.chunkGoal0 ∧ CheckpointCase_c109_n12.chunkGoal1 ∧ CheckpointCase_c109_n12.chunkGoal2 ∧ True
def H2 : Prop := CheckpointCase_c109_n12.chunkGoal3 ∧ CheckpointCase_c109_n12.chunkGoal4 ∧ CheckpointCase_c109_n12.chunkGoal5 ∧ True
def H3 : Prop := CheckpointCase_c109_n12.chunkGoal6 ∧ CheckpointCase_c109_n12.chunkGoal7 ∧ CheckpointCase_c109_n12.chunkGoal8 ∧ True
def H4 : Prop := CheckpointCase_c109_n12.chunkGoal9 ∧ CheckpointCase_c109_n12.chunkGoal10 ∧ CheckpointCase_c109_n12.chunkGoal11 ∧ True

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4
  exact ⟨c109_n12 h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2.1 h2.2.2.1 h3.1 h3.2.1 h3.2.2.1 h4.1 h4.2.1 h4.2.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1
