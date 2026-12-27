import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1

open private ReplayGoal checkReplay replay_sound pairPermsOK refutation_sound makeCNF permOK FixedA column coverFixed cubeLeaf cubeSplit replayStream replayStream_sound compressedTrace rawTrace makeRecipeCore recipeReplayStream recipeReplayStream_sound recipe_sound from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1


local instance (a : Nat) : DecidableRel (FixedA a).Adj := by
  intro i j
  change Decidable (i ≠ j ∧ a.testBit (column (max i.val j.val) + min i.val j.val) = true)
  infer_instance

private def ps9 : List (Array (Fin 8)) := [#[0, 1, 2, 3, 4, 5, 6, 7], #[0, 2, 1, 4, 3, 6, 5, 7], #[1, 0, 3, 2, 5, 4, 7, 6], #[2, 0, 4, 1, 6, 3, 7, 5], #[1, 3, 0, 5, 2, 7, 4, 6], #[2, 4, 0, 6, 1, 7, 3, 5], #[3, 1, 5, 0, 7, 2, 6, 4], #[4, 2, 6, 0, 7, 1, 5, 3], #[3, 5, 1, 7, 0, 6, 2, 4], #[4, 6, 2, 7, 0, 5, 1, 3], #[5, 3, 7, 1, 6, 0, 4, 2], #[6, 4, 7, 2, 5, 0, 3, 1], #[5, 7, 3, 6, 1, 4, 0, 2], #[6, 7, 4, 5, 2, 3, 0, 1], #[7, 5, 6, 3, 4, 1, 2, 0], #[7, 6, 5, 4, 3, 2, 1, 0]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem permsOK9 : ps9.all (permOK (FixedA 15062688)) = true := by decide +kernel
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

private def c9_n12_n28_44input : List Nat := [0x4c001028400201280041808008111001020600208820040284008030801100900208120040224008801801040300200460042202008042401100180201030040106008018201080840200308040089008300101044020200a0404102080800c101100420204084040050808, 0x4480210030040806008008c010440402100480401090084006010040c02004180400608084021010404202001840420048080089010300102044020400a0408402081020410200182042008408081081000a1020e0000215000040a80008058001007000218100042220008, 0x824041001808010301024010200882041008408020481018008208041040408208003041040108201021040e0000415000080a8001005800200700041810008222001004c0020284004012800818080101110021006004040c0081104010050802006100420120081024010, 0x1120806002100880420014084080410804082100030420401084010210800142101a000102a000202a000402a000802a001002c00204440040098008050801004500202810040222008020c0100284020030804100900808120100224020801804002300812010100502020, 0x301008050201004440204018040103008010601008820200284040030808100901008120200224040801808040301000460202402040440408014081020090200412040042408100181001030200106040480208011041000608204021040404208001841020048200409040, 0x48022001104400060880402110040422000184402004880040910001122006002400880480014090080412004082400030480401090010212000142401c00020340004054000805400100540020054004005800800700101810020222004004c008028401002280200250040, 0x5802000700401810080222010004c020028404002280800250100301020050204004440804018100103020010604008820800284100030820100904008120800224100801820040304000460802402100440420014084020090800412100042420100184001030800106100, 0x480440088088002811004012200082440008488020031000206200020c400900480022090000c120080424008084800030900400920008124000224800c005001100a00028140040828000305004010a0010214000142801c000803400100540020054004005400800540100, 0xc180100430004086000050c007000400d00080150010015002001500400150080016010001c0200604040088808001301000a1020008a04000940800c0410014082001110401006080040c100041820022084000a108000c2100402420020484010030800806100008c200, 0x8308004411000142200018440080488004091000112200400c4002018800023100120120022024000a0480100490002092000212400800c8000819000083200240140008828000305002010a00202140000c28010025000204a001800c00220180005030020106001020c00, 0x400421008084200810840012108000c210800442004088400411080042210002442040048401009080081210008242000848438004005400800540100054020005404000380800c08100111020002604001420800114100012820018084002810800222100200c2000818400, 0x1241020028200805040040a080041410004282140008418001084400210280042088008408801080500210060042012008401401084040210408042011008400601081020210084042002808410081081010210022042000c084020410802082100210420012084000c108, 0x3000410280082088010408802080500410060082012010400c0208404041040808201101040060208102041008408200281040808208011041000608201021040104208010841000908200061042002208040441004088200091040006208400241002048200209040021208, 0x30081009010200a020400c040804408100181020408204021040800a081020210200442040018408040881004110200422040024408001881008090200812040012408000c8108005020040a040041408004281000250204006040100c08008181000830200086042800208, 0x201042020208400441080018210800842040108401021080104210010842000908400061084002210400442008088400811080012210000c42100048410009080081210008242000848400049084000a10200142020028400805080040a10002142028010208802040280408, 0x1028200105040010a080009410800182040030404006080100c1000818200043041800108280021030004208800840500108110021011004200a008400c01080240210028042003008420101082020210204042008808400301084010210102042008408400281084008210, 0x4808200501040060208402041040408204081040110208006041080208202041040108208005041080108204021040404208008841000308210011040802208020441002088200211040012208000c41080048208009040101208010241000248200019042000a082001410, 0x80200c02040180208030021006080100c02020180204030008806080080c04010180102030010406001080c10008180201030020206080020c01004180040830400086020010c0200218008043000408606000820a001040c002082200410140082044010401402080180410, 0x4082400410480042090002412080042401008480101090400112008022400204482000490100092010012400402480020490280006030000c09000180a00030220006014000c01400180440030028006003000c0110018012003000c006080400c080801801100300060060, 0x200184020030800806100040c20500024060004812000901400120440024028004802800900880120050024006004802200900240120018024100804810100901020120044024001804820080900810120082024008404820040900808120081024002204820020901004120, 0x2014800102900008520280042048008405001081100210050042003008401101080060210402042040408404081080030210401042010208401041080108210400842010108401021080044210400442020088400811080082210008442008048410005080200a104000c20, 0x102048010409001081200050240801048040209004041200408240011048000609020021201004240040848004109000421200024240001848100089010011200402240040448004089000031204001240400248010049000409200041240001248100029008005200800a40, 0x4101032120206500440c82088194009032101206404140c800a8190403032000e065800120280024030004809000900a001202200240140048044009002801200880240050048006009002201200240240028048003009020101202020240204048008809000301204010240, 0x9800033180006708000cc480019c080033410006461000c84a00194220032824006484800c813001942100320c2006502400c81280191808032811006500a00c90820192084032210806402500c802a0192402032240406418080c9011019002a032400c06440180c8600819, 0x42100520c200a50240148128029408805221100a500a0149082029208405221080a441101480a2029009405200a80a49008148901029060205240440a40888148805029002a052400c0a4401814a080829401105208220a50024148082829001505208060a4002c148003829, 0x60209240441240888248805049002a092400c124401824860084941010921202125004424820884940090921012124041424800a84904030920016124001c24d200029c20005324000a6180014d080029a08005321000a4490014a110029412005242400a409801480b0029, 0x86000938200126840024c480049c08009341001264200248c2004912400921280125088024a090049212009204c0124058024a108049061009281201240940248c040494088092211012500a02490820492084092210812441102480a2049009409200a81249008248901049, 0x108806280500c48410189042031108406220880c4051018804a031005406248040c44808188301031202206204440c440281880150312006062200c0c5040418a008831041106280120c4041418800a831040306200160c4001c18cc00049a4000931800127080024c900049, 0x2a0a2400c144401828860085141010a21202145004428820885140090a21012144041428800a85104030a20016144001c28d20003192000630c000c6840018d040031908006224800c5088018a090031212006204c00c4058018a108031061006281200c4094018a044031, 0xa1000a381001464200288c2005112400a21280145088028a09005121200a204c0144058028a10805106100a281201440940288c0405140880a2211014500a028908205120840a2210814441102880a205100940a200a8144900828890105106020a240441440888288805051, 0x10882228050444841088904211110842222088444051088804a1110054222480444448088883011112022222044444440288880151111006222180244504048884809114011222082244500248884049110105222002a444100c88800591100072234800146480028c300051, 0x4009442020a8840055108201a21000b442000e886600088d2001118c002238400446480088c300111c1002234200446240088e040111a08022321004446100888920111094022284404450480889090111026022202c04450840888308111409022204a0444602088a044111, 0x124044284408850481109090221026044202c08850841108308221409044204a0885022110884422140284424208884821110884222110444420288884025110802a2212402442240488418091090112210222442201488400a9109003221100644282028850045108208a21, 0x402828242085048210a08842141104428202885040250a0802a141240228224045041808a090111410222282201450400a8a09003141100628218025050404a08480941401128208225050024a084049410105282002a504100ca0800594100072834800886480110c300221, 0x105882002b104100e208005c41000788330005069000a0c600141c20028324005061800a0e080141a10028312005070200a0d040141908028230805044900a084a0141422028282405048480a08130141016028284205041840a0a048141025028230105050220a08844141, 0x1608828421104184220a04844102508823011105022220884444140288824209104821220884244110448820289104025220802a44124028822405104180a2090114410222882201510400aa209003441100688218031050406208480c41401188208231050026208404c41, 0x6026024044c040889808805301002a602400cc044019808600b0141016021202c050045808208b0140096021012c04041580800ab0104036020016c04001d80d200441c2008832401106180220e0804418900882308110449022084a0441422088282411048482208130441, 0x86006038200c06840180c480301c0806034100c064201808c2030112406021280c05088180a090301212060204c0c04058180a10830106106028120c040941808c0430140886022110c0500a180908230120846022108c0441118080a2301009460200a8c049009808901301, 0x2104a02410940442128088225010144a02012940401528092015011202a020c05404808a808111501100aa020055404801a8088035010c01a0282034050046808208d014009a021013404041680800ad010403a020017404001e80cc00301a4006031800c07080180c900301, 0x809c02020b8040057008005e019800a034801406300280e1005019200a030c01407040280d0805018900a038101406820280c8405011840a022481404250280a1105014120a02424140409828080b05014210a020c2140502428081285011808a028111404422280a014501, 0x8900c0341018064203008c206011240c02128180504830090906010160c028421804184300a0486010250c02301180502230088446014028c02420980441130080a26010094c0200a9804180b008805601002ac02400d804401b00a080e010901c028023804104700a004e01, 0x6007280200e410401c8108039009007200a00e500201c8804039008807200500e480101c8802039010407201080e401101c800a039200207220040e410081c8101039000a072000c0e500041c800883900030733001806900300c600601c200c030c01807040300d080601, 0x280b2400816440102c804205900440b2002816480082c880105904020b2004416400282ca00085908010b20022164000c2ce000039a00007248000e608001ca10003912000720c000e504001c9080039808007281000e482001c8840039024007280400e480801c8110039, 0xc0000b3400016620002c8c0005924000b2180016608002ca10005912000b20c0016504002c908005909000b3010016502002c904005910800b2108016409002ca01005920200b2044016401802ca00805904100b2042016402402c802805940080b2201016420202c8044059, 0x602a280205441040a8810815100902a200a05450020a8880415108082a2011054400a0a8900215110042a202085440210a8802215100142a240045444008a8820115102022a200445440028a8800315140012a210025441004a8808095100112a200125440014a88001951, 0x4001a8210035041006a08080d410011a8200135040016a08001d41a0002a320005446000a8c20015124002a218005450800a8890015106002a302005448400a8848015180802a281005448200a8884015110402a210805440900a880a015140202a240405440880a88090151, 0x1080a8220815042102a081205410140a8280415048082a081105410120a8200c15050042a082085410210a8201215040142a0a0045411008a8210115040222a080145412004a8220095040412a080425410044a820029504800aa082015410202a820045504002aa08003541, 0x1008e021011c0402238080147010104e020109c04011380800a7010402e020015c04001b80a000f010401e020203c040047808004f010003e0340015046002a0c2005412400a8218015060802a089005410600a8302015050402a090805410900a8301015050202a09040541, 0x40180800030080006000000cd307085a60e04b4c1c056000701a000e031001c0610038092007018200e020c01c0604038084807018080e028101c0442038084207010240e020281c0480838081107010120e0200c1c0500438082087010210e020121c04014380a004701, 0x806808080d008101a0002034040006804000d000001a000401c0404038000807010000e010001c0000038002805008400a0206014000c028081005008200a00040140404028040805000100a020001402000280000050003006020400c02080180010030101006010200c, 0x20c0b8001817008202e020205c02040b8000817008002e000e05404180a8003015008502a000a05402100a8081815008302a000605404080a8041015000202a020205402040a8000815008002a0000054000c08808101100820220102044020008800180d010201a0104034, 0x42c1180850230089046011008c021c1180038230106046020a08c02141180028230084046010608c02081180010230101046010208c00041180400230000046000a07402100e808181d000303a010407402040e800081d008003a000c05c04140b8042817000502e010805c, 0x14138042027010304e000609c0408138041027000204e010209c0200138000027000704a010c0940414128042825000504a0108094040c128041825000304a01040940008128040825000104a010009400001280088230110046002008c043c118087023008d046021808c, 0x40415804082b000105601000ac0000158008829011005200200a4043c148087029008d05202180a4042c148085029008905201100a4021c1480830290105052000a0a40210148041829000305201040a40008148080829008105200020a40200148000029000604e010a09c, 0x42c16808502d008905a01100b4021c16808302d000605a020a0b4021416800282d008405a01060b4000c16804102d000205a02020b4020416800082d008005a00000b4002415804402b0107056020c0ac001815804282b008405602060ac020c15800182b008205600040ac, 0x702f010d05e01180bc022c17804502f008905e01100bc041c17800382f010605e010a0bc001417804202f010305e01060bc000c17808102f008205e00040bc040417804082f000105e01000bc000017800882d011005a00200b4043c16808702d008d05a02180b4]


namespace CheckpointCase_c9_n12_n28_44
private def coreWords_0 : List Nat := [0xf00580043, 0x1900580043, 0x1f00580043, 0xf00680043, 0x1b00680043, 0x1300780043, 0x1b00980043, 0x1b00c80043, 0x11004800c3, 0xf006800c3, 0x1d006800c3, 0x11007800c3, 0x1300380143, 0x1500380143, 0x1f00380143, 0x1500580143, 0x1d00a80143, 0x11004801c3, 0x1b004801c3, 0x1f004801c3, 0x15006801c3, 0x1b006801c3, 0x1f006801c3, 0x13008801c3, 0x15008801c3, 0x1b009801c3, 0x1900580243, 0x1900880243, 0x1b00c80243, 0x15007802c3, 0x1900a802c3, 0x1500780343, 0x1d00a80343, 0x1d00d80343, 0x13008803c3, 0x15008803c3, 0x1900a80443, 0x1d00c80543, 0x1d00d80643, 0x2f01580843, 0x3901580843, 0x3f01580843, 0x2f01680843, 0x3b01680843, 0x3f01680843, 0x3301780843, 0x3b01980843, 0x3b01c80843, 0x31014808c3, 0x3f014808c3, 0x2f016808c3, 0x3d016808c3, 0x3f016808c3, 0x31017808c3, 0x3301380943, 0x3501380943, 0x3f01380943, 0x3501580943, 0x3f01580943, 0x3d01a80943, 0x31014809c3, 0x3b014809c3, 0x3f014809c3, 0x35016809c3, 0x3b016809c3, 0x3f016809c3, 0x33018809c3, 0x35018809c3, 0x3b019809c3, 0x3901580a43, 0x3f01580a43, 0x3901880a43, 0x3b01c80a43, 0x3501780ac3, 0x3901a80ac3, 0x3501780b43, 0x3d01a80b43, 0x3d01d80b43, 0x3301880bc3, 0x3501880bc3, 0x3901a80c43, 0x3d01c80d43, 0x3d01d80e43, 0x5902581043, 0x5f02581043, 0x4f02681043, 0x5b02681043, 0x5f02681043, 0x5b02c81043, 0x24810c2, 0x5f026810c3, 0x27810c2, 0x2e810c2, 0x5502381143, 0x5f02381143, 0x2581142, 0x2981142, 0x2e81142, 0x51024811c3, 0x5f024811c3, 0x55026811c3, 0x5b026811c3, 0x5f026811c3, 0x53028811c3, 0x55028811c3, 0x2581242, 0x5902881243, 0x2d81242, 0x27812c2, 0x5902a812c3, 0x5502781343, 0x5d02a81343, 0x55028813c3, 0x29813c2, 0x5902a81443, 0x2d814c2, 0x5d02c81543, 0x2e816c2, 0x6f03581843, 0x7903581843]
private def coreWords_1 : List Nat := [0x7f03581843, 0x6f03681843, 0x7b03681843, 0x7f03681843, 0x7303781843, 0x7b03981843, 0x7b03c81843, 0x71034818c3, 0x77034818c3, 0x7f034818c3, 0x6f036818c3, 0x7d036818c3, 0x7f036818c3, 0x71037818c3, 0x77037818c3, 0x7d03b818c3, 0x7303381943, 0x7503381943, 0x7f03381943, 0x7503581943, 0x7703581943, 0x7f03581943, 0x7703981943, 0x7d03a81943, 0x7d03b81943, 0x71034819c3, 0x7b034819c3, 0x7f034819c3, 0x75036819c3, 0x7b036819c3, 0x7f036819c3, 0x73038819c3, 0x75038819c3, 0x7b039819c3, 0x7703581a43, 0x7903581a43, 0x7f03581a43, 0x7903881a43, 0x7b03b81a43, 0x7b03c81a43, 0x7503781ac3, 0x7703781ac3, 0x7903a81ac3, 0x7503781b43, 0x7d03a81b43, 0x7d03d81b43, 0x7303881bc3, 0x7503881bc3, 0x7703981bc3, 0x7903a81c43, 0x7b03b81cc3, 0x7d03c81d43, 0x7d03d81dc3, 0x7d03d81e43, 0xaf05582843, 0xb905582843, 0xbf05582843, 0xaf05682843, 0xbb05682843, 0xbf05682843, 0xb305782843, 0xbb05982843, 0xbb05c82843, 0xb1054828c3, 0xb7054828c3, 0xbf054828c3, 0xaf056828c3, 0xbd056828c3, 0xbf056828c3, 0xb1057828c3, 0xb7057828c3, 0xbd05b828c3, 0xb305382943, 0xb505382943, 0xbf05382943, 0xb505582943, 0xb705582943, 0xbf05582943, 0xb705982943, 0xbd05a82943, 0xbd05b82943, 0xb1054829c3, 0xbb054829c3, 0xbf054829c3, 0xb5056829c3, 0xbb056829c3, 0xbf056829c3, 0xb3058829c3, 0xb5058829c3, 0xbb059829c3, 0xb705582a43, 0xb905582a43, 0xbf05582a43, 0xb905882a43, 0xbb05b82a43, 0xbb05c82a43, 0xb505782ac3, 0xb705782ac3, 0xb905a82ac3, 0xb505782b43, 0xbd05a82b43, 0xbd05d82b43, 0xb305882bc3, 0xb505882bc3, 0xb705982bc3, 0xb905a82c43, 0xbb05b82cc3, 0xbd05c82d43, 0xbd05d82dc3, 0xbd05d82e43, 0xcf06583043, 0xd906583043, 0xdf06583043, 0xcf06683043, 0xdb06683043, 0xd306783043, 0xdb06983043, 0xdb06c83043, 0xd1064830c3, 0xd7064830c3]
private def coreWords_2 : List Nat := [0xdf064830c3, 0xcf066830c3, 0xdd066830c3, 0xdf066830c3, 0xd1067830c3, 0xd7067830c3, 0xdd06b830c3, 0xd306383143, 0xd506383143, 0xdf06383143, 0xd506583143, 0xd706583143, 0xdf06583143, 0xd706983143, 0xdd06a83143, 0xdd06b83143, 0xd1064831c3, 0xdb064831c3, 0xdf064831c3, 0xdb066831c3, 0xdf066831c3, 0xd3068831c3, 0xd5068831c3, 0xdb069831c3, 0xd706583243, 0xd906583243, 0xdf06583243, 0xd906883243, 0xdb06b83243, 0xdb06c83243, 0xd5067832c3, 0xd7067832c3, 0xd906a832c3, 0xd506783343, 0xdd06a83343, 0xdd06d83343, 0xd3068833c3, 0xd5068833c3, 0xd7069833c3, 0xd906a83443, 0xdb06b834c3, 0xdd06c83543, 0xdd06d835c3, 0xdd06d83643, 0xef07583843, 0xf907583843, 0xff07583843, 0xef07683843, 0xfb07683843, 0xff07683843, 0xf307783843, 0xfb07983843, 0xfb07c83843, 0xf7074838c3, 0xff074838c3, 0xef076838c3, 0xfd076838c3, 0xff076838c3, 0xf1077838c3, 0xf7077838c3, 0xfd07b838c3, 0xf307383943, 0xf507383943, 0xff07383943, 0xf507583943, 0xf707583943, 0xff07583943, 0xf707983943, 0xfd07a83943, 0xfd07b83943, 0xf1074839c3, 0xfb074839c3, 0xff074839c3, 0xf5076839c3, 0xfb076839c3, 0xff076839c3, 0xf3078839c3, 0xf5078839c3, 0xfb079839c3, 0xf707583a43, 0xf907583a43, 0xff07583a43, 0xf907883a43, 0xfb07b83a43, 0xfb07c83a43, 0xf507783ac3, 0xf707783ac3, 0xf907a83ac3, 0xf507783b43, 0xfd07a83b43, 0xfd07d83b43, 0xf307883bc3, 0xf707983bc3, 0xf907a83c43, 0xfb07b83cc3, 0xfd07c83d43, 0xfd07d83e43, 0x1560a100580044, 0x15a0a100680044, 0x15e0a100780044, 0x1660a100980044, 0x1720a100c80044, 0x1520a3004800c4, 0x15a0a3006800c4, 0x15e0a3007800c4, 0x1620a3008800c4, 0x17a0a300e800c4, 0x14e0a500380144, 0x1560a500580144, 0x1660a500980144, 0x16a0a500a80144, 0x17a0a500e80144, 0x1520a7004801c4, 0x15a0a7006801c4, 0x1620a7008801c4, 0x1660a7009801c4, 0x16a0a700a801c4, 0x1560a900580244, 0x1620a900880244, 0x1720a900c80244]
private def coreWords_3 : List Nat := [0x1760a900d80244, 0x15e0ab007802c4, 0x16a0ab00a802c4, 0x1720ab00c802c4, 0x15e0ad00780344, 0x16a0ad00a80344, 0x1760ad00d80344, 0x17a0ad00e80344, 0x1660af009803c4, 0x16a0af00a803c4, 0x1660b100980444, 0x16a0b100a80444, 0x1720b100c80444, 0x1760b300d804c4, 0x1720b500c80544, 0x17a0b500e80544, 0x1760b900d80644, 0x17a0b900e80644, 0x1960c100580044, 0x19a0c100680044, 0x19e0c100780044, 0x1a60c100980044, 0x1b20c100c80044, 0x1920c3004800c4, 0x19a0c3006800c4, 0x19e0c3007800c4, 0x1a20c3008800c4, 0x1ba0c300e800c4, 0x18e0c500380144, 0x1960c500580144, 0x1a60c500980144, 0x1aa0c500a80144, 0x1ba0c500e80144, 0x1920c7004801c4, 0x19a0c7006801c4, 0x1a20c7008801c4, 0x1a60c7009801c4, 0x1aa0c700a801c4, 0x1960c900580244, 0x1a20c900880244, 0x1b20c900c80244, 0x19e0cb007802c4, 0x1aa0cb00a802c4, 0x1b20cb00c802c4, 0x19e0cd00780344, 0x1aa0cd00a80344, 0x1b60cd00d80344, 0x1ba0cd00e80344, 0x1a20cf008803c4, 0x1aa0cf00a803c4, 0x1a60d100980444, 0x1aa0d100a80444, 0x1b20d100c80444, 0x1b60d300d804c4, 0x1b20d500c80544, 0x1b60d900d80644, 0x1ba0d900e80644, 0x1d60e100580044, 0x1da0e100680044, 0x1de0e100780044, 0x1e60e100980044, 0x1f20e100c80044, 0x1d20e3004800c4, 0x1da0e3006800c4, 0x1de0e3007800c4, 0x1e20e3008800c4, 0x1fa0e300e800c4, 0x1ce0e500380144, 0x1d60e500580144, 0x1e60e500980144, 0x1ea0e500a80144, 0x1d20e7004801c4, 0x1da0e7006801c4, 0x1e20e7008801c4, 0x1e60e7009801c4, 0x1ea0e700a801c4, 0x1d60e900580244, 0x1e20e900880244, 0x1f20e900c80244, 0x1de0eb007802c4, 0x1ea0eb00a802c4, 0x1f20eb00c802c4, 0x1de0ed00780344, 0x1ea0ed00a80344, 0x1e20ef008803c4, 0x1e60ef009803c4, 0x1ea0ef00a803c4, 0x1e60f100980444, 0x1ea0f100a80444, 0x1f60f300d804c4, 0x1f20f500c80544, 0x1960c101580844, 0x19e0c101780844, 0x1a60c101980844, 0x1b20c101c80844, 0x1b60c101d80844, 0x1be0c101f80844, 0x1920c3014808c4, 0x19a0c3016808c4, 0x19e0c3017808c4, 0x1a20c3018808c4, 0x1ba0c301e808c4, 0x1be0c301f808c4, 0x18e0c501380944, 0x1960c501580944, 0x1a60c501980944, 0x1aa0c501a80944, 0x1ba0c501e80944, 0x1be0c501f80944, 0x1920c7014809c4, 0x19a0c7016809c4, 0x1a20c7018809c4, 0x1a60c7019809c4, 0x1aa0c701a809c4, 0x1b60c701d809c4, 0x1be0c701f809c4, 0x1960c901580a44, 0x1a20c901880a44, 0x1b20c901c80a44, 0x1b60c901d80a44]
private def coreWords_4 : List Nat := [0x1be0c901f80a44, 0x19e0cb01780ac4, 0x1aa0cb01a80ac4, 0x1b20cb01c80ac4, 0x1be0cb01f80ac4, 0x19e0cd01780b44, 0x1aa0cd01a80b44, 0x1b60cd01d80b44, 0x1ba0cd01e80b44, 0x1be0cd01f80b44, 0x1a20cf01880bc4, 0x1a60cf01980bc4, 0x1aa0cf01a80bc4, 0x1a60d101980c44, 0x1aa0d101a80c44, 0x1b20d101c80c44, 0x1b60d301d80cc4, 0x1b20d501c80d44, 0x1ba0d501e80d44, 0x1b60d901d80e44, 0x1ba0d901e80e44, 0x1ba0db01e80ec4, 0x1d60e101580844, 0x1de0e101780844, 0x1e60e101980844, 0x1f20e101c80844, 0x1f60e101d80844, 0x1fe0e101f80844, 0x1d20e3014808c4, 0x1da0e3016808c4, 0x1de0e3017808c4, 0x1e20e3018808c4, 0x1fa0e301e808c4, 0x1fe0e301f808c4, 0x1ce0e501380944, 0x1d60e501580944, 0x1e60e501980944, 0x1ea0e501a80944, 0x1fa0e501e80944, 0x1fe0e501f80944, 0x1d20e7014809c4, 0x1da0e7016809c4, 0x1e20e7018809c4, 0x1e60e7019809c4, 0x1ea0e701a809c4, 0x1f60e701d809c4, 0x1fe0e701f809c4, 0x1d60e901580a44, 0x1e20e901880a44, 0x1f20e901c80a44, 0x1f60e901d80a44, 0x1fe0e901f80a44, 0x1de0eb01780ac4, 0x1ea0eb01a80ac4, 0x1f20eb01c80ac4, 0x1fe0eb01f80ac4, 0x1de0ed01780b44, 0x1ea0ed01a80b44, 0x1f60ed01d80b44, 0x1fa0ed01e80b44, 0x1fe0ed01f80b44, 0x1e20ef01880bc4, 0x1e60ef01980bc4, 0x1ea0ef01a80bc4, 0x1e60f101980c44, 0x1ea0f101a80c44, 0x1f60f301d80cc4, 0x1f20f501c80d44, 0x1fa0f501e80d44, 0x1f60f901d80e44, 0x1fa0f901e80e44, 0x1fa0fb01e80ec4, 0xde06102781044, 0xe606102981044, 0xf206102c81044, 0xf606102d81044, 0xfe06102f81044, 0xe2063028810c4, 0x77031810c3, 0xfe06302f810c4, 0xea06502a81144, 0x7703281143, 0xfe06502f81144, 0xe2067028811c4, 0xe6067029811c4, 0xea06702a811c4, 0xf606702d811c4, 0xfe06702f811c4, 0xe206902881244, 0x7703481243, 0xf206902c81244, 0xfe06902f81244, 0xea06b02a812c4, 0x77035812c3, 0xf206b02c812c4, 0xfe06b02f812c4, 0xde06d02781344, 0xea06d02a81344, 0xfa06d02e81344, 0xfe06d02f81344, 0xe206f028813c4, 0xea06f02a813c4, 0x77037813c3, 0xe607102981444, 0xea07102a81444, 0xf207102c81444, 0x77039814c3, 0xf207502c81544, 0xfa07502e81544, 0x7b03b816c3, 0x7d03b81743, 0xf607902d81644, 0xfa07902e81644, 0x15e0a102781044, 0x1660a102981044, 0x1720a102c81044, 0x1760a102d81044, 0x17e0a102f81044, 0x1620a3028810c4, 0xb7051810c3]
private def coreWords_5 : List Nat := [0x17e0a302f810c4, 0x16a0a502a81144, 0xb705281143, 0x17e0a502f81144, 0x15a0a7026811c4, 0x1620a7028811c4, 0x1660a7029811c4, 0x16a0a702a811c4, 0x1760a702d811c4, 0x17e0a702f811c4, 0x1620a902881244, 0xb705481243, 0x1720a902c81244, 0x17e0a902f81244, 0x16a0ab02a812c4, 0xb7055812c3, 0x1720ab02c812c4, 0x17e0ab02f812c4, 0x15e0ad02781344, 0x16a0ad02a81344, 0x1760ad02d81344, 0x17a0ad02e81344, 0x17e0ad02f81344, 0x1620af028813c4, 0x16a0af02a813c4, 0xb7057813c3, 0x1660b102981444, 0x16a0b102a81444, 0x1720b102c81444, 0xb7059814c3, 0x1720b502c81544, 0x17a0b502e81544, 0xbb05b816c3, 0xbd05b81743, 0x1760b902d81644, 0x17a0b902e81644, 0x1de0e102781044, 0x1e60e102981044, 0x1f20e102c81044, 0x1f60e102d81044, 0x1fe0e102f81044, 0xf7071810c3, 0x1fe0e302f810c4, 0xf707281143, 0x1e20e7028811c4, 0x1e60e7029811c4, 0x1ea0e702a811c4, 0x1f60e702d811c4, 0x1fe0e702f811c4, 0x1e20e902881244, 0xf707481243, 0x1f20e902c81244, 0x1fe0e902f81244, 0x1ea0eb02a812c4, 0xf7075812c3, 0x1f20eb02c812c4, 0x1fe0eb02f812c4, 0x1de0ed02781344, 0x1f60ed02d81344, 0x1fa0ed02e81344, 0x1fe0ed02f81344, 0x1e20ef028813c4, 0xf7077813c3, 0x1e60f102981444, 0xf7079814c3, 0x1fa0f502e81544, 0xfb07b816c3, 0xfd07b81743, 0x1fa0f902e81644, 0x1960c103581844, 0x19e0c103781844, 0x1a60c103981844, 0x1b20c103c81844, 0x1b60c103d81844, 0x1be0c103f81844, 0x1920c3034818c4, 0x19e0c3037818c4, 0x1a20c3038818c4, 0x1ae0c303b818c4, 0x1ba0c303e818c4, 0x1be0c303f818c4, 0x18e0c503381944, 0x1a60c503981944, 0x1aa0c503a81944, 0x1ae0c503b81944, 0x1ba0c503e81944, 0x1be0c503f81944, 0x1920c7034819c4, 0x19a0c7036819c4, 0x1a20c7038819c4, 0x1a60c7039819c4, 0x1aa0c703a819c4, 0x1b60c703d819c4, 0x1be0c703f819c4, 0x1960c903581a44, 0x1a20c903881a44, 0x1ae0c903b81a44, 0x1b20c903c81a44, 0x1b60c903d81a44, 0x1be0c903f81a44, 0x19e0cb03781ac4, 0x1aa0cb03a81ac4, 0x1ae0cb03b81ac4, 0x1b20cb03c81ac4, 0x1be0cb03f81ac4, 0x19e0cd03781b44, 0x1aa0cd03a81b44, 0x1b60cd03d81b44, 0x1ba0cd03e81b44, 0x1be0cd03f81b44, 0x1a20cf03881bc4, 0x1a60cf03981bc4, 0x1aa0cf03a81bc4, 0x1ae0cf03b81bc4, 0x1a60d103981c44, 0x1aa0d103a81c44, 0x1b20d103c81c44, 0x1ae0d303b81cc4, 0x1b60d303d81cc4, 0x1b20d503c81d44]
private def coreWords_6 : List Nat := [0x1ba0d503e81d44, 0x1b60d703d81dc4, 0x1ba0d703e81dc4, 0x1b60d903d81e44, 0x1ba0d903e81e44, 0x1ba0db03e81ec4, 0x12008804000400100006, 0x1a008804001400100006, 0x14009004000800200006, 0x18009004001000200006, 0x4c02000300004, 0x1e009804001c00300006, 0x1a00a004001400400006, 0x1e00a004001c00400006, 0x6002000800004, 0x1e00c004001c00800006, 0x6802000a00004, 0x1c009004401800200086, 0x1d009004401a00200086, 0x15009804400a00300086, 0x1d00a804401a00500086, 0x1a00c804401400900086, 0x1c00c804401800900086, 0x1d00d004401a00a00086, 0x1600a004800c00400106, 0x1700a004800e00400106, 0x1c00b804801800700106, 0x1d00b804801a00700106, 0x1d00c004801a00800106, 0x1e00a804c01c00500186, 0x1e00b804c01c00700186, 0x7002600c00184, 0x1900b005001200600206, 0x1e00b805001c00700206, 0x1a00c805001400900206, 0x1e00c805001c00900206, 0x1900b005401200600286, 0x1d00c005401a00800286, 0x1e00c005401c00800286, 0x1e00c805401c00900286, 0x6002c00800304, 0x7002c00c00304, 0x1f00e805c01e00d00386, 0x1f00f005c01e00e00386, 0x7c03000f00404, 0x1f00f006401e00e00486, 0x7c03400f00504, 0x7c03800f00604, 0x22010808000400100006, 0x23010808000600100006, 0x2a010808001400100006, 0x24011008000800200006, 0x28011008001000200006, 0x2e011808001c00300006, 0x2a012008001400400006, 0x2e012008001c00400006, 0x2e014008001c00800006, 0x2c011008401800200086, 0x2d011008401a00200086, 0x25011808400a00300086, 0x2c011808401800300086, 0x29012808401200500086, 0x2d012808401a00500086, 0x2a014808401400900086, 0x2c014808401800900086, 0x2d015008401a00a00086, 0x26012008800c00400106, 0x27012008800e00400106, 0x28013008801000600106, 0x2c013008801800600106, 0x2c013808801800700106, 0x2d013808801a00700106, 0x2d014008801a00800106, 0x2e012808c01c00500186, 0x2c013808c01800700186, 0x2e013808c01c00700186, 0x29013009001200600206, 0x2e013809001c00700206, 0x2a014809001400900206, 0x2e014809001c00900206, 0x28013009401000600286, 0x29013009401200600286, 0x2d014009401a00800286, 0x2e014009401c00800286, 0x2e014809401c00900286, 0x2c014809801800900306, 0x2f016009c01e00c00386, 0x2f016809c01e00d00386, 0x2f01680a001e00d00406, 0x2f01500a401e00a00486, 0x2f01600a401e00c00486, 0x2f01700a401e00e00486, 0x2f01680a801e00d00506, 0x3201880c000400100006, 0x3301880c000600100006, 0x3a01880c001400100006, 0x3401900c000800200006, 0x3801900c001000200006, 0x1d80cc06000300005, 0x3e01980c001c00300006, 0x3a01a00c001400400006, 0x3e01a00c001c00400006, 0x1d80e006000800005, 0x3e01c00c001c00800006, 0x1d80e806000a00005, 0x3c01900c401800200086, 0x3d01900c401a00200086, 0x3501980c400a00300086, 0x3c01980c401800300086, 0x3901a80c401200500086, 0x3d01a80c401a00500086, 0x3a01c80c401400900086, 0x3c01c80c401800900086, 0x3d01d00c401a00a00086, 0x3601a00c800c00400106, 0x3701a00c800e00400106, 0x3801b00c801000600106, 0x3c01b00c801800600106, 0x3c01b80c801800700106, 0x3d01b80c801a00700106]
private def coreWords_7 : List Nat := [0x3d01c00c801a00800106, 0x3e01a80cc01c00500186, 0x3c01b80cc01800700186, 0x3e01b80cc01c00700186, 0x1e00ec06600c00185, 0x3901b00d001200600206, 0x3e01b80d001c00700206, 0x3a01c80d001400900206, 0x3e01c80d001c00900206, 0x3801b00d401000600286, 0x3901b00d401200600286, 0x3d01c00d401a00800286, 0x3e01c00d401c00800286, 0x3e01c80d401c00900286, 0x1d80e006c00800305, 0x3c01c80d801800900306, 0x1e00ec06c00c00305, 0x3f01e00dc01e00c00386, 0x3f01e80dc01e00d00386, 0x3f01f00dc01e00e00386, 0x1f80ec07000f00405, 0x3f01e80e001e00d00406, 0x3f01f00e001e00e00406, 0x3f01d00e401e00a00486, 0x3f01e00e401e00c00486, 0x3f01f00e401e00e00486, 0x1f80ec07400f00505, 0x3f01e80e801e00d00506, 0x1f80f007600f00605, 0x22010808002401100806, 0x23010808002601100806, 0x2a010808003401100806, 0x24011008002801200806, 0x28011008003001200806, 0x2e011808003c01300806, 0x2a012008003401400806, 0x2e012008003c01400806, 0x2e014008003c01800806, 0x2c011008403801200886, 0x2d011008403a01200886, 0x25011808402a01300886, 0x2c011808403801300886, 0x29012808403201500886, 0x2d012808403a01500886, 0x2a014808403401900886, 0x2c014808403801900886, 0x2d015008403a01a00886, 0x26012008802c01400906, 0x27012008802e01400906, 0x28013008803001600906, 0x2c013008803801600906, 0x2c013808803801700906, 0x2d013808803a01700906, 0x2d014008803a01800906, 0x2e012808c03c01500986, 0x2c013808c03801700986, 0x2e013808c03c01700986, 0x29013009003201600a06, 0x2e013809003c01700a06, 0x2a014809003401900a06, 0x2e014809003c01900a06, 0x28013009403001600a86, 0x29013009403201600a86, 0x2d014009403a01800a86, 0x2e014009403c01800a86, 0x2e014809403c01900a86, 0x2c014809803801900b06, 0x2f016009c03e01c00b86, 0x2f016809c03e01d00b86, 0x2f01680a003e01d00c06, 0x2f01500a403e01a00c86, 0x2f01600a403e01c00c86, 0x2f01680a803e01d00d06, 0x3201880c002401100806, 0x3301880c002601100806, 0x3a01880c003401100806, 0x3401900c002801200806, 0x3801900c003001200806, 0x1d80cc06001300805, 0x3e01980c003c01300806, 0x3a01a00c003401400806, 0x3e01a00c003c01400806, 0x1d80e006001800805, 0x3e01c00c003c01800806, 0x1d80e806001a00805, 0x3c01900c403801200886, 0x3d01900c403a01200886, 0x3501980c402a01300886, 0x3c01980c403801300886, 0x3901a80c403201500886, 0x3d01a80c403a01500886, 0x3a01c80c403401900886, 0x3c01c80c403801900886, 0x3d01d00c403a01a00886, 0x3601a00c802c01400906, 0x3701a00c802e01400906, 0x3801b00c803001600906, 0x3c01b00c803801600906, 0x3c01b80c803801700906, 0x3d01b80c803a01700906, 0x3d01c00c803a01800906, 0x3e01a80cc03c01500986, 0x3c01b80cc03801700986, 0x3e01b80cc03c01700986, 0x1e00ec06601c00985, 0x3901b00d003201600a06, 0x3e01b80d003c01700a06, 0x3a01c80d003401900a06, 0x3e01c80d003c01900a06, 0x3801b00d403001600a86, 0x3901b00d403201600a86, 0x3d01c00d403a01800a86, 0x3e01c00d403c01800a86, 0x3e01c80d403c01900a86, 0x1d80e006c01800b05, 0x3c01c80d803801900b06, 0x1e00ec06c01c00b05, 0x3f01e00dc03e01c00b86, 0x3f01f00dc03e01e00b86, 0x3f01e80e003e01d00c06]
private def coreWords_8 : List Nat := [0x3f01d00e403e01a00c86, 0x3f01e00e403e01c00c86, 0x3f01e80e803e01d00d06, 0x52028814002401100806, 0x53028814002601100806, 0x5a028814003401100806, 0x54029014002801200806, 0x58029014003001200806, 0x2d814c0a001300805, 0x5e029814003c01300806, 0x5a02a014003401400806, 0x5e02a014003c01400806, 0x2d81600a001800805, 0x5e02c014003c01800806, 0x2d81680a001a00805, 0x5c029014403801200886, 0x55029814402a01300886, 0x5c029814403801300886, 0x5902a814403201500886, 0x5d02a814403a01500886, 0x5a02c814403401900886, 0x5c02c814403801900886, 0x5d02d014403a01a00886, 0x5602a014802c01400906, 0x5702a014802e01400906, 0x5802b014803001600906, 0x5c02b014803801600906, 0x5c02b814803801700906, 0x5d02b814803a01700906, 0x5d02c014803a01800906, 0x5e02a814c03c01500986, 0x5c02b814c03801700986, 0x5e02b814c03c01700986, 0x2e016c0a601c00985, 0x5902b015003201600a06, 0x5e02b815003c01700a06, 0x5a02c815003401900a06, 0x5e02c815003c01900a06, 0x5802b015403001600a86, 0x5902b015403201600a86, 0x5d02c015403a01800a86, 0x5e02c015403c01800a86, 0x5e02c815403c01900a86, 0x2d81600ac01800b05, 0x5c02c815803801900b06, 0x2e016c0ac01c00b05, 0x5f02e015c03e01c00b86, 0x5f02e815c03e01d00b86, 0x5f02f015c03e01e00b86, 0x2f816c0b001f00c05, 0x5f02e816003e01d00c06, 0x5f02f016003e01e00c06, 0x5f02d016403e01a00c86, 0x5f02e016403e01c00c86, 0x5f02f016403e01e00c86, 0x2f816c0b401f00d05, 0x5f02e816803e01d00d06, 0x2f81700b601f00e05, 0x62030818004402101006, 0x63030818004602101006, 0x6a030818005402101006, 0x64031018004802201006, 0x68031018005002201006, 0x6e031818005c02301006, 0x6a032018005402401006, 0x6e032018005c02401006, 0x6e034018005c02801006, 0x6c031018405802201086, 0x6d031018405a02201086, 0x65031818404a02301086, 0x6c031818405802301086, 0x69032818405202501086, 0x6d032818405a02501086, 0x6a034818405402901086, 0x6c034818405802901086, 0x6d035018405a02a01086, 0x66032018804c02401106, 0x67032018804e02401106, 0x68033018805002601106, 0x6c033018805802601106, 0x6c033818805802701106, 0x6d033818805a02701106, 0x6d034018805a02801106, 0x6e032818c05c02501186, 0x6c033818c05802701186, 0x6e033818c05c02701186, 0x69033019005202601206, 0x6e033819005c02701206, 0x6a034819005402901206, 0x6e034819005c02901206, 0x68033019405002601286, 0x69033019405202601286, 0x6d034019405a02801286, 0x6e034019405c02801286, 0x6e034819405c02901286, 0x6c034819805802901306, 0x6f03501a405e02a01486, 0x6f03601a405e02c01486, 0x6f03681a805e02d01506, 0x52028814006403101806, 0x53028814006603101806, 0x5a028814007403101806, 0x54029014006803201806, 0x58029014007003201806, 0x5b029814007603301806, 0x5e029814007c03301806, 0x5a02a014007403401806, 0x5e02a014007c03401806, 0x5b02c014007603801806, 0x5e02c014007c03801806, 0x5b02d014007603a01806, 0x5c029014407803201886, 0x5d029014407a03201886, 0x55029814406a03301886, 0x5c029814407803301886, 0x5902a814407203501886, 0x5d02a814407a03501886, 0x5a02c814407403901886, 0x5c02c814407803901886, 0x5d02d014407a03a01886]
private def coreWords_9 : List Nat := [0x5602a014806c03401906, 0x5702a014806e03401906, 0x5802b014807003601906, 0x5c02b014807803601906, 0x5c02b814807803701906, 0x5d02b814807a03701906, 0x5d02c014807a03801906, 0x5e02a814c07c03501986, 0x5c02b814c07803701986, 0x5e02b814c07c03701986, 0x5c02d814c07803b01986, 0x5902b015007203601a06, 0x5e02b815007c03701a06, 0x5a02c815007403901a06, 0x5e02c815007c03901a06, 0x5802b015407003601a86, 0x5902b015407203601a86, 0x5d02c015407a03801a86, 0x5e02c015407c03801a86, 0x5e02c815407c03901a86, 0x5b02c015807603801b06, 0x5c02c815807803901b06, 0x5c02d815807803b01b06, 0x5f02e015c07e03c01b86, 0x5f02e815c07e03d01b86, 0x5f02f015c07e03e01b86, 0x5f02d816007e03b01c06, 0x5f02e816007e03d01c06, 0x5f02f016007e03e01c06, 0x5f02d016407e03a01c86, 0x5f02e016407e03c01c86, 0x5f02f016407e03e01c86, 0x5f02d816807e03b01d06, 0x5f02e816807e03d01d06, 0x5f02e016c07e03c01d86, 0x7203881c006403101806, 0x7303881c006603101806, 0x7a03881c007403101806, 0x7403901c006803201806, 0x7803901c007003201806, 0x7b03981c007603301806, 0x7e03981c007c03301806, 0x7a03a01c007403401806, 0x7e03a01c007c03401806, 0x7b03c01c007603801806, 0x7e03c01c007c03801806, 0x7b03d01c007603a01806, 0x7c03901c407803201886, 0x7d03901c407a03201886, 0x7503981c406a03301886, 0x7c03981c407803301886, 0x7903a81c407203501886, 0x7d03a81c407a03501886, 0x7a03c81c407403901886, 0x7c03c81c407803901886, 0x7d03d01c407a03a01886, 0x7603a01c806c03401906, 0x7703a01c806e03401906, 0x7803b01c807003601906, 0x7c03b01c807803601906, 0x7c03b81c807803701906, 0x7d03b81c807a03701906, 0x7d03c01c807a03801906, 0x7e03a81cc07c03501986, 0x7c03b81cc07803701986, 0x7e03b81cc07c03701986, 0x7c03d81cc07803b01986, 0x7903b01d007203601a06, 0x7e03b81d007c03701a06, 0x7a03c81d007403901a06, 0x7e03c81d007c03901a06, 0x7803b01d407003601a86, 0x7903b01d407203601a86, 0x7d03c01d407a03801a86, 0x7e03c01d407c03801a86, 0x7e03c81d407c03901a86, 0x7b03c01d807603801b06, 0x7c03c81d807803901b06, 0x7c03d81d807803b01b06, 0x7f03d81e007e03b01c06, 0x7f03f01e007e03e01c06, 0x7f03d01e407e03a01c86, 0x7f03e01e407e03c01c86, 0x7f03f01e407e03e01c86, 0x7f03e81e807e03d01d06, 0x6203081800a405102806, 0x6303081800a605102806, 0x6a03081800b405102806, 0x6403101800a805202806, 0x6803101800b005202806, 0x6b03181800b605302806, 0x6e03181800bc05302806, 0x6a03201800b405402806, 0x6e03201800bc05402806, 0x6b03401800b605802806, 0x6e03401800bc05802806, 0x6b03501800b605a02806, 0x6c03101840b805202886, 0x6d03101840ba05202886, 0x6503181840aa05302886, 0x6c03181840b805302886, 0x6903281840b205502886, 0x6d03281840ba05502886, 0x6a03481840b405902886, 0x6c03481840b805902886, 0x6d03501840ba05a02886, 0x6603201880ac05402906, 0x6703201880ae05402906, 0x6803301880b005602906, 0x6c03301880b805602906, 0x6c03381880b805702906, 0x6d03381880ba05702906, 0x6d03401880ba05802906, 0x6e032818c0bc05502986, 0x6c033818c0b805702986, 0x6e033818c0bc05702986, 0x6c035818c0b805b02986, 0x6903301900b205602a06, 0x6e03381900bc05702a06, 0x6a03481900b405902a06]
private def coreWords_10 : List Nat := [0x6e03481900bc05902a06, 0x6803301940b005602a86, 0x6903301940b205602a86, 0x6d03401940ba05802a86, 0x6e03401940bc05802a86, 0x6e03481940bc05902a86, 0x6b03401980b605802b06, 0x6c03481980b805902b06, 0x6c03581980b805b02b06, 0x6f036019c0be05c02b86, 0x6f036819c0be05d02b86, 0x6f037019c0be05e02b86, 0x6f03581a00be05b02c06, 0x6f03681a00be05d02c06, 0x6f03701a00be05e02c06, 0x6f03501a40be05a02c86, 0x6f03601a40be05c02c86, 0x6f03701a40be05e02c86, 0x6f03581a80be05b02d06, 0x6f03681a80be05d02d06, 0x6f03601ac0be05c02d86, 0x7203881c00a405102806, 0x7303881c00a605102806, 0x7a03881c00b405102806, 0x7403901c00a805202806, 0x7803901c00b005202806, 0x7b03981c00b605302806, 0x7e03981c00bc05302806, 0x7a03a01c00b405402806, 0x7e03a01c00bc05402806, 0x7e03c01c00bc05802806, 0x7b03d01c00b605a02806, 0x7c03901c40b805202886, 0x7d03901c40ba05202886, 0x7503981c40aa05302886, 0x7c03981c40b805302886, 0x7903a81c40b205502886, 0x7d03a81c40ba05502886, 0x7a03c81c40b405902886, 0x7c03c81c40b805902886, 0x7d03d01c40ba05a02886, 0x7603a01c80ac05402906, 0x7703a01c80ae05402906, 0x7803b01c80b005602906, 0x7c03b01c80b805602906, 0x7c03b81c80b805702906, 0x7d03b81c80ba05702906, 0x7d03c01c80ba05802906, 0x7e03a81cc0bc05502986, 0x7c03b81cc0b805702986, 0x7e03b81cc0bc05702986, 0x7c03d81cc0b805b02986, 0x7903b01d00b205602a06, 0x7e03b81d00bc05702a06, 0x7a03c81d00b405902a06, 0x7e03c81d00bc05902a06, 0x7803b01d40b005602a86, 0x7903b01d40b205602a86, 0x7d03c01d40ba05802a86, 0x7e03c01d40bc05802a86, 0x7e03c81d40bc05902a86, 0x7b03c01d80b605802b06, 0x7c03c81d80b805902b06, 0x7c03d81d80b805b02b06, 0x7f03e01dc0be05c02b86, 0x7f03e81dc0be05d02b86, 0x7f03f01dc0be05e02b86, 0x7f03d81e00be05b02c06, 0x7f03e81e00be05d02c06, 0x7f03f01e00be05e02c06, 0x7f03d01e40be05a02c86, 0x7f03e01e40be05c02c86, 0x7f03f01e40be05e02c86, 0x7f03d81e80be05b02d06, 0x7f03e81e80be05d02d06, 0x7f03e01ec0be05c02d86, 0x7303881c00c606103006, 0x7403901c00c806203006, 0x7803901c00d006203006, 0x7b03981c00d606303006, 0x7e03981c00dc06303006, 0x7a03a01c00d406403006, 0x7e03a01c00dc06403006, 0x7b03c01c00d606803006, 0x7e03c01c00dc06803006, 0x7c03901c40d806203086, 0x7d03901c40da06203086, 0x7503981c40ca06303086, 0x7c03981c40d806303086, 0x7a03c81c40d406903086, 0x7603a01c80cc06403106, 0x7703a01c80ce06403106, 0x7803b01c80d006603106, 0x7c03b01c80d806603106, 0x7d03c01c80da06803106, 0x7e03a81cc0dc06503186, 0x7c03b81cc0d806703186, 0x7e03b81cc0dc06703186, 0x7c03d81cc0d806b03186, 0x7903b01d00d206603206, 0x7e03b81d00dc06703206, 0x7a03c81d00d406903206, 0x7e03c81d00dc06903206, 0x7803b01d40d006603286, 0x7d03c01d40da06803286, 0x7e03c01d40dc06803286, 0x7b03c01d80d606803306, 0x7c03c81d80d806903306, 0x7c03d81d80d806b03306, 0x7f03e01dc0de06c03386, 0x7f03e81dc0de06d03386, 0x7f03d81e00de06b03406, 0x7f03e81e00de06d03406, 0x7f03f01e00de06e03406, 0x7f03d01e40de06a03486, 0x7f03f01e40de06e03486, 0x7f03d81e80de06b03506, 0x7f03e81e80de06d03506, 0x7f03e01ec0de06c03586, 0x21010004402000100006]
private def coreWords_11 : List Nat := [0x24010005002000400006, 0x2e010007802000e00006, 0x22010804802200200086, 0x23010804c02200300086, 0x29010806402200900086, 0x2a010806802200a00086, 0x2c010807002200c00086, 0x2d010807402200d00086, 0x24011005002400400106, 0x26011005802400600106, 0x27011005c02400700106, 0x28011006002400800106, 0x2c011007002400c00106, 0x2d011007402400d00106, 0x25011805402600500186, 0x27011805c02600700186, 0x2c011807002600c00186, 0x2e011807802600e00186, 0x26012005802800600206, 0x27012005c02800700206, 0x29012006402800900206, 0x2a012006802800a00206, 0x2e012007802800e00206, 0x26012805802a00600286, 0x29012806402a00900286, 0x2d012807402a00d00286, 0x2e012807802a00e00286, 0x29013006402c00900306, 0x2c013807002e00c00386, 0x2d013807402e00d00386, 0x2e013807802e00e00386, 0x2f013807c02e00f00386, 0x2d014007403000d00406, 0x2e014007803000e00406, 0x2a014806803200a00486, 0x2c014807003200c00486, 0x2e014807803200e00486, 0x2f014807c03200f00486, 0x2d015007403400d00506, 0x2f016807c03a00f00686, 0x2f017007c03c00f00706, 0x31018004402000100006, 0x34018005002000400006, 0xec06001000004, 0x3e018007802000e00006, 0x33018804c02200300086, 0x35018805402200500086, 0x3a018806802200a00086, 0x3c018807002200c00086, 0x3d018807402200d00086, 0x34019005002400400106, 0x36019005802400600106, 0x37019005c02400700106, 0x3c019007002400c00106, 0x3d019007402400d00106, 0x35019805402600500186, 0x37019805c02600700186, 0xec06601300184, 0x3c019807002600c00186, 0x3e019807802600e00186, 0x3601a005802800600206, 0x3701a005c02800700206, 0x3901a006402800900206, 0x3a01a006802800a00206, 0x3e01a007802800e00206, 0x3601a805802a00600286, 0x3901a806402a00900286, 0x3d01a807402a00d00286, 0x3e01a807802a00e00286, 0x3901b006402c00900306, 0xec06c01600304, 0x3c01b807002e00c00386, 0x3d01b807402e00d00386, 0x3e01b807802e00e00386, 0x3f01b807c02e00f00386, 0xec07001800404, 0x3d01c007403000d00406, 0x3e01c007803000e00406, 0x3a01c806803200a00486, 0x3c01c807003200c00486, 0x3e01c807803200e00486, 0x3f01c807c03200f00486, 0xec07401a00504, 0x3d01d007403400d00506, 0xf007601c00604, 0xfc07601f00784, 0x3f01e807c03a00f00686, 0x3f01f007c03c00f00706, 0x5102800c406001100806, 0x5202800c806001200806, 0x5302800cc06001300806, 0x5402800d006001400806, 0x5802800e006001800806, 0x5a02800e806001a00806, 0x2d814007603000805, 0x5e02800f806001e00806, 0x5202880c806201200886, 0x5302880cc06201300886, 0x5502880d406201500886, 0x5902880e406201900886, 0x5a02880e806201a00886, 0x5c02880f006201c00886, 0x5d02880f406201d00886, 0x5402900d006401400906, 0x5602900d806401600906, 0x5702900dc06401700906, 0x5802900e006401800906, 0x5c02900f006401c00906, 0x5d02900f406401d00906, 0x5502980d406601500986, 0x5702980dc06601700986, 0x2d814c07603300985, 0x5c02980f006601c00986, 0x5e02980f806601e00986, 0x5602a00d806801600a06, 0x5702a00dc06801700a06, 0x5902a00e406801900a06, 0x5a02a00e806801a00a06, 0x5e02a00f806801e00a06, 0x5602a80d806a01600a86]
private def coreWords_12 : List Nat := [0x5802a80e006a01800a86, 0x5902a80e406a01900a86, 0x5d02a80f406a01d00a86, 0x5e02a80f806a01e00a86, 0x5802b00e006c01800b06, 0x5902b00e406c01900b06, 0x2d815807603600b05, 0x5c02b00f006c01c00b06, 0x5c02b80f006e01c00b86, 0x5d02b80f406e01d00b86, 0x5e02b80f806e01e00b86, 0x5f02b80fc06e01f00b86, 0x2d816007603800c05, 0x5d02c00f407001d00c06, 0x5f02c00fc07001f00c06, 0x5a02c80e807201a00c86, 0x5c02c80f007201c00c86, 0x5e02c80f807201e00c86, 0x2d816807603a00d05, 0x5d02d00f407401d00d06, 0x5f02d00fc07401f00d06, 0x2e016c07803b00e05, 0x5f02e00fc07801f00e06, 0x5f02e80fc07a01f00e86, 0x7103801440a003101806, 0x7203801480a003201806, 0x73038014c0a003301806, 0x7403801500a003401806, 0x7803801600a003801806, 0x7a03801680a003a01806, 0x7b038016c0a003b01806, 0x7e03801780a003e01806, 0x7203881480a203201886, 0x73038814c0a203301886, 0x7503881540a203501886, 0x7903881640a203901886, 0x7a03881680a203a01886, 0x7d03881740a203d01886, 0x7403901500a403401906, 0x7603901580a403601906, 0x77039015c0a403701906, 0x7803901600a403801906, 0x7c03901700a403c01906, 0x7d03901740a403d01906, 0x7503981540a603501986, 0x77039815c0a603701986, 0x7b039816c0a603b01986, 0x7c03981700a603c01986, 0x7e03981780a603e01986, 0x7603a01580a803601a06, 0x7703a015c0a803701a06, 0x7903a01640a803901a06, 0x7a03a01680a803a01a06, 0x7e03a01780a803e01a06, 0x7603a81580aa03601a86, 0x7803a81600aa03801a86, 0x7903a81640aa03901a86, 0x7d03a81740aa03d01a86, 0x7e03a81780aa03e01a86, 0x7803b01600ac03801b06, 0x7903b01640ac03901b06, 0x7b03b016c0ac03b01b06, 0x7c03b01700ac03c01b06, 0x7c03b81700ae03c01b86, 0x7d03b81740ae03d01b86, 0x7e03b81780ae03e01b86, 0x7f03b817c0ae03f01b86, 0x7b03c016c0b003b01c06, 0x7d03c01740b003d01c06, 0x7e03c01780b003e01c06, 0x7f03c017c0b003f01c06, 0x7a03c81680b203a01c86, 0x7c03c81700b203c01c86, 0x7f03c817c0b203f01c86, 0x7b03d016c0b403b01d06, 0x7d03d01740b403d01d06, 0x7f03d017c0b403f01d06, 0x7c03d81700b603c01d86, 0x7f03e817c0ba03f01e86, 0x7103801840c005102806, 0x73038018c0c005302806, 0x7403801900c005402806, 0x7803801a00c005802806, 0x7a03801a80c005a02806, 0x7e03801b80c005e02806, 0x7203881880c205202886, 0x73038818c0c205302886, 0x7a03881a80c205a02886, 0x7403901900c405402906, 0x7603901980c405602906, 0x77039019c0c405702906, 0x7803901a00c405802906, 0x7503981940c605502986, 0x77039819c0c605702986, 0x7b03981ac0c605b02986, 0x7c03981b00c605c02986, 0x7e03981b80c605e02986, 0x7603a01980c805602a06, 0x7703a019c0c805702a06, 0x7903a01a40c805902a06, 0x7a03a01a80c805a02a06, 0x7e03a01b80c805e02a06, 0x7603a81980ca05602a86, 0x7803a81a00ca05802a86, 0x7903a81a40ca05902a86, 0x7d03a81b40ca05d02a86, 0x7803b01a00cc05802b06, 0x7903b01a40cc05902b06, 0x7b03b01ac0cc05b02b06, 0x7c03b81b00ce05c02b86, 0x7e03b81b80ce05e02b86, 0x7f03b81bc0ce05f02b86, 0x7b03c01ac0d005b02c06, 0x7f03c01bc0d005f02c06, 0x7a03c81a80d205a02c86, 0x7f03c81bc0d205f02c86, 0x7d03d01b40d405d02d06, 0x7f03d01bc0d405f02d06, 0x7f03d81bc0d605f02d86, 0x7f03e81bc0da05f02e86]
private def coreWords_13 : List Nat := [0x7f03f01bc0dc05f02f06, 0x3e01d00c804c02200500180048, 0x7e03d01c80cc06202501180848, 0xfe07d03c81cc0e206503181848, 0x1f81782, 0x10002f00f83, 0x5f01f84003, 0x10101e81703, 0x20210202e00f04, 0x20205d01e84084, 0x10301d81683, 0x20610402d00e84, 0x20605b01d84104, 0x10501c81603, 0xf80f82, 0x1be01f00783, 0x3f00f86f83, 0x1bf00e80f03, 0x37e1c001e00704, 0x37e03d00e87004, 0x1c100d80e83, 0x3821c201d00684, 0x38203b00d87084, 0x1c300c80e03, 0x38603900c87104, 0xe287182, 0x1c700a80d03, 0xf81782, 0x2bc02f00783, 0x5f00f8af03, 0x2bd00e81703, 0x57a05d00e8af84, 0x2bf00d81683, 0xf81f82, 0x5b603f00783, 0x7f00f96d83, 0x5b700e81f03, 0xb6e5b803e00704, 0xb6e07d00e96e04, 0x5b900d81e83, 0xb725ba03d00684, 0xb7207b00d96e84, 0x5bb00c81e03, 0x77203f00783, 0xee677403e00704, 0xeea77603d00684, 0xeea07b00d9dd84, 0x77700c81e03, 0xf82f82, 0x92e05f00783, 0x92f00e82f03, 0x125e93005e00704, 0x125e0bd00ea4c04, 0x93100d82e83, 0x126293205d00684, 0x12620bb00da4c84, 0x93300c82e03, 0x126693405c00604, 0x12660b900ca4d04, 0x93549b02d83, 0x93700a82d03, 0x126e93805a00504, 0x93900982c83, 0x12720b3009a4e84, 0x93b00882c03, 0xa2c06f00783, 0xa2d00e83703, 0x145aa2e06e00704, 0x145a0dd00ea8b84, 0x145ea3006d00684, 0xa3100c83603, 0x1462a3206c00604, 0xa3351a03583, 0xa3500a83503, 0x146aa3606a00504, 0x146a0d500aa8d84, 0xa3700983483, 0xd2607f00783, 0xd2700e83f03, 0x1a4ed2807e00704, 0x1a52d2a07d00684, 0xd2b00c83e03, 0x1a560f900cb4b04, 0xd2d69703d83, 0xd2f00a83d03, 0xf80602, 0xee200f00603, 0xee300e80483, 0x1dc6ee400e00484, 0x1dc601d009bb904, 0x772806c2, 0xee577300683, 0x1dceee800c00104, 0xee977500383, 0xeeb00a80183, 0x1dd6eec00a00184, 0x1dd6015003bbb04, 0x1dda013001bbb84, 0xeef00880783, 0x1ddeef000f00404, 0x1de2ef200700304, 0x1de6ef400d00304, 0x1dea015005bbd84, 0x1dee00b004bbe04, 0x1df2009003bbe84, 0x1df6efc00800104, 0x1dfa003000bbf84, 0x1dfe01d000bc004, 0xf0101f80e03, 0x1e0203f01cbc084, 0xf0301e80c83, 0xf80482, 0xfe000f00483, 0xfe100e80783, 0x1fc2fe200f00704, 0xfe300d80203, 0x1fc6fe400d00204, 0xfe500c80083, 0x1fcafe600c00084, 0x1fca019001bf984]
private def coreWords_14 : List Nat := [0xfe77f400283, 0xfe900a80303, 0x1fd2fea00a00304, 0x1fd2015006bfa84, 0x1fd6fec00c00484, 0xfed00880703, 0xf80702, 0x10de00f00703, 0x21bf0e000e00404, 0x10e100d80183, 0x21c30e200d00184, 0x21c201b003c3884, 0x10e300c80483, 0x21c6019009c3904, 0x10e587300203, 0x10e700a80383, 0x21cf0e800a00384, 0x10e900980783, 0xf80102, 0x11dc00f00103, 0x11dd00e80083, 0x23bb1de00e00084, 0x23ba01d001c7784, 0x11df00d80383, 0x23bf1e000d00384, 0x11e100c80403, 0x23c31e200c00404, 0x11e38f200303, 0x11e500a80203, 0x23ca015004c7984, 0x23ce013000c7a04, 0x23d31ea00c00404, 0x23d71ec00d00384, 0x11ed8f700303, 0x23de00b003c7c04, 0x23e2015004c7c84, 0x23e600b003c7d04, 0x23eb1f600f00104, 0x23ee01d001c7e04, 0x23f2013000c7e84, 0x11fb01f80903, 0x23f603f012c7f04, 0x11fd01e80883, 0xf80082, 0x12da00f00083, 0x12db00e80603, 0x25b72dc00e00604, 0x25b601d00ccb704, 0x12dd00d80283, 0x25bb2de00d00284, 0x12df00c80003, 0x25bf2e000c00004, 0x25be019000cb804, 0x12e197100503, 0x25c72e400d00504, 0x12e500980103, 0x25ca013002cb984, 0x25ce013008cba04, 0x25d32ea00700184, 0x12eb00680203, 0xf80402, 0x13d800f00403, 0x13d900e80003, 0x27b33da00e00004, 0x27b201d000cf684, 0x13db00d80303, 0x27b73dc00d00304, 0x13dd00c80783, 0x27bb3de00f00604, 0x13df9f000683, 0x13e100a80283, 0x27c33e200a00284, 0x27c2015005cf884, 0x13e300980703, 0x27c601d009cf904, 0x27cb3e600800104, 0x13e79f400383, 0x27d33ea00700304, 0x27d600b004cfb04, 0x27da009003cfb84, 0x27de015003cfc04, 0x27e33f200c00104, 0x27e6013001cfd04, 0x27ea003000cfd84, 0x13f701f80c03, 0x27ee03f018cfe04, 0x13f901e80803, 0xf80002, 0x14d600f00003, 0x14d700e80103, 0x29af4d800e00104, 0x29ae01d002d3604, 0x14d900d80503, 0x29b34da00d00504, 0x29b201b00ad3684, 0x14db00c80703, 0x29b74dc00e00604, 0x29b601d00cd3704, 0x14dda6f00183, 0xa6f80542, 0x14dfa7000503, 0x29c2013008d3884, 0x14e300880083, 0x29c6011001d3904, 0x29cb4e600700204, 0x29cf4e800600284, 0x29d34ea00d00284, 0x29d74ec00600204, 0x29db4ee00700184, 0x29de013002d3c04, 0x14f100180783]
private def coreWords : List Nat := coreWords_0 ++ coreWords_1 ++ coreWords_2 ++ coreWords_3 ++ coreWords_4 ++ coreWords_5 ++ coreWords_6 ++ coreWords_7 ++ coreWords_8 ++ coreWords_9 ++ coreWords_10 ++ coreWords_11 ++ coreWords_12 ++ coreWords_13 ++ coreWords_14
private def coreClauses := coreWords.map fun w => (unpackEntry 0 13 w).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem coreEq : makeRecipeCore 15062688 0 ps9 [(11, false), (27, false), (43, true)] 1791 c9_n12_n28_44input = coreClauses := by decide +kernel

private def tree0 : Clauses := loadBalancedAux (coreClauses.headD (0,0)) 12 coreClauses

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem tree0Valid {v} (hv : ∀ c ∈ makeRecipeCore 15062688 0 ps9 [(11, false), (27, false), (43, true)] 1791 c9_n12_n28_44input, CheckpointKernel.validCl v c) :
    tree0.All (CheckpointKernel.validCl v) := by
  rw [coreEq] at hv
  unfold tree0
  exact loadBalancedAux_all (hv _ (by decide +kernel)) _ _ hv

private def patchWords0_0 : List Nat := [0xa80340f806e03300386020, 0x1b00780343021, 0x8c04200d005802400e0050018004912d, 0xef008803c01a00b03801a871bc, 0x17404200d005802400e005001800492d5, 0x6d007803432d9, 0x1b00c003e00d00600280120010000932b, 0x36c1a60f6073038054ff, 0xc404e0f605b02c014c076038019895e3, 0x1f8400261e, 0xfe37f20020368c, 0x21c001e00e00404697, 0x1940be04501f00785698, 0xd805403c01c00c001066ee, 0xb60b005000e806002a012008086f0, 0x9e0e606b033818c0b6057029886f3, 0x21007803408403c01600a876ff, 0xf00681d83700, 0x7c03c01700384701, 0xd006501700b405002601287702, 0x2e014809001e00900206703, 0x14205f02d813c0820de06d03388704, 0x14e05f02d814408e0de06d03408705, 0x1ce05f02d814408e0de06d03408706, 0x57814409e0a001800806707, 0x2a414e0de06d03405708, 0x16a015008803401603001600a88709, 0x74839c1dc0de06d0338670a, 0x1d80e407801c0040000670b, 0xef028813c09a0d60680330770c, 0x16a015008802c07803001600a8870d, 0xa902f81440920de06b0340770e, 0x57814409e04d01800b0670f, 0x2b41420de06d03385710, 0x2ac1420de06c03385711, 0x14c0b401a00700105712, 0xbb02d81641b00d606302987713, 0x19407203e01e007803401000700109714, 0x39028012008804001200807715, 0xa302f810c1bc0d606a02d07716, 0xf2076032018006803001200808717, 0x5f02381d807c02600f00187718, 0xdc06401700a404e02401007719, 0x1c80ac0900440200090671a, 0x3a81e80c806201d00a804401a0070010a71b, 0x7f03a81ac15c0a80520190771c, 0x9e07e01f00e803c01c00d0038871d, 0x77027819003400e0040010771e, 0x6e032006803000e0040010771f, 0x1fc0de05f02780bc0b405202500e806803001600a8d720, 0x1ec0d207600c00185721, 0x1e40ce05901c81d80d806002d012807403401800b0d722, 0x13c0b403a01500885723, 0x3d81840c801800600106724, 0x22809407c03c01500786725, 0x17409403a01500885726, 0xa601a00700104727, 0x1fc0be04303200f005002401100809728, 0x17c09602801200805729, 0x2401000780280120080672a, 0x2f80ec0a404801e00b00540280120080a72b, 0x3b02e014809404601e00a8772c, 0x3f81bc0c607601800b0672d, 0x7602e00f807802600f0018772e, 0x1bc0c205d012008804001a0070010972f, 0x3d817c0b804e00e006803000e0030010a730, 0xca05a02700f803c01a00700108731, 0x2f02e014809004001e00a07732, 0x2840b604100580040f406a01d00a89733, 0x2702e01680a404a023011007802a00d0010b734, 0x1940fc03e01e00785735, 0x3901a80bc04e05a029013009404400d0010b736, 0x1c80bc04205202601286737, 0x32819807802600e00186738, 0x19408a03e01e00785739, 0x7f03a01c80680320140088773a, 0x19809c0b404400d0010673b, 0xba04d05902a007803201600a0873c, 0x5202500f00740320150088773d, 0xd805403c0180070010673e, 0xee300ebb90373f, 0x2282c014003001200806740, 0xb505902a007803201600a07741, 0x1a2013008800c1b005802901088742, 0xbe04106f03581a00c005b02c08743, 0x8281600a404c01900b06744, 0xfc06202900c00185745, 0x29012807803201500886746, 0x10c0a403c01900a05747, 0x5502d011003401000700107748, 0x8281600a404201900886749, 0xb603c01900a0474a, 0x2e014807803201500a0674b, 0x2e819807802600e0018674c, 0x1bc09e04d0160030574d, 0x4400e03c01900a0574e, 0xfe07c03b019807802a0130080874f, 0x54814409200d00081d80d80300160080a750, 0xfe07203600c805802a01400908751, 0x2e813415c0a803e01b80d806801600a0a752, 0x38812c01a07603601a806402c0150098a753, 0x38819c0f803c01900a06754, 0x7103e01a807803201500987755, 0x5f029811c09403001600a87756, 0x17c09403c01900c005802a01300889757, 0x7f02f817401a00b004801c00600103b01b007803801900b005402601100513758, 0x3c01a0a803701b00d002e01600a09759, 0x15200b004801c0d40660150098875a, 0xfc07a02702700b8575b, 0xba04e01c00b804801a00a0008875c, 0x54817c0b204901f00e0675d, 0xd205f02480f8475e, 0x1bc0da0140010000575f, 0x19c0d803e00d006002801200100009760, 0x2700780343761, 0x3c0160a603701a80cc02e01500989762, 0x1fc601900880084763, 0x7d03a817403401400900087764, 0x8603c01700a04765, 0x7303381840d403a01800a87766]
private def patchWords0_1 : List Nat := [0xa603a01700904767, 0xf40b801e00c00505768, 0xf407c01e00c00505769, 0x3f01d003c01a00a0048676a, 0xf207503f01f00cc03c0130000876b, 0x7f036819407e02702400b0776c, 0x1d0038000376d, 0x5b01e802c03c01c00a0048776e, 0x1d40da05501a81b80880380160090976f, 0x1880bc0a804200a00086770, 0x3f01780840f807203500f07771, 0x3f81b40e801400100006772, 0x10801c0f806e033017009c04801f007803801800a0048e773, 0xa404800e006002801200400088774, 0x4301f81f00dc06601e00b87775, 0x1f809c09804802200b06776, 0x2a010803401400900086777, 0x32c01e00b00281680b004e02401109778, 0x1e40d200f006831015c0ac05402900b004e0260110d779, 0x1fc60190058008477a, 0x3140ea07303280fc04a0be05a02c8977b, 0xfe05f00681d807803201800b00540260110040c77c, 0x1d80cc07801c0030000677d, 0x3140ea06501f80cc04a0be05a02c8977e, 0x1a603301880841880500220100877f, 0x1c40a605102481a007403001500680280120040008d780, 0x7e01f00f007401e00e00687781, 0x1d40ce05d00d006002801200300089782, 0x1a809c0e006c03200c06783, 0x1a80cc03c01d00c005402600e00680300140030008d784, 0x2c81540a003c01800a86785, 0x7703881840cc03c01d00c005402400d00600280120030008f786, 0x8403c01d00c005402400d00600280120030008c787, 0x1b007c01a00c005002400600100009788, 0xfe06102180f807801c00400008789, 0x7f03080d40b803e01e00600240080010000b78a, 0x7f03a01c80280120040008778b, 0xe606102981440d403a01800a8878c, 0x7f03081740aa05302880f007403001500680280120040008f78d, 0x2e82f816003e01e00c0678e, 0x1e00d01f0060478f, 0x4b05301d80d406601500987790, 0x1be07f031818418804402101008791, 0x6202306203000a004402101008792, 0x5d05301f00ec06a033018007002e0150098b793, 0x1e00d01f00f04794, 0xf00680f83795, 0x3b018002801000300006796, 0x3205202100e005c02400f00700340140090008c797, 0x1d40e203801700985798, 0x4140fe07701e808401607c02d011007403201800b005002400f006803001400900415799, 0x9603f0138130479a, 0x3c81d80c00140080000679b, 0x14808403801900a80440140010000979c, 0x1d0078000379d, 0x2a80f406c035019807402c0150098979e, 0xf207700c80e005c02400e00680280120010000c79f, 0x7703c01b0070032016009077a0, 0x3e81d40ba01a00a000867a1, 0xa004a0210070034010005000887a2, 0x2c812c084014001000067a3, 0x12c01a07603601a80cc02c015009897a4, 0x590288108034014001000077a5, 0xf20620300070028010001000087a6, 0xd05b01d80d8066016009877a7, 0x3901880bc07401a00a000877a8, 0x6503c01b807c038017009877a9, 0x1e40c401c00d005002000a001000097aa, 0x17c08e039017808409403001600a897ab, 0x1d40aa076036013009403001600a897ac, 0x278134084014001000067ad, 0x3b813407e06c01600980380140010000a7ae, 0x535c03200b003807803801a00a000897af, 0x28801c0a804402100700340140010000a7b0, 0x3f016810007801c001000077b1, 0x7701081b00b804e024010007802c01500a0b7b2, 0xce05f02381e803c01a00a004087b3, 0x1d40e207600c001857b4, 0x9404201e00a803801a005000887b5, 0x11408c03c015009857b6, 0x5f02a801c0b804a02000f005402600e0000b7b7, 0x1880bc042014009000867b8, 0xc405e014009000857b9, 0xf207506f034817c0b805a02c887ba, 0x2e82b00ec06c03500f005c02c01500a0a7bb, 0x6781bc0c6061003801408c0440210100a7bc, 0x18e009003801419c04e024011087bd, 0x1ce011006801c00a070036019087be, 0x2400e0ee067032018c0ae054029897bf, 0x3bc066031007803401607203801a897c0, 0x1ce00d004801c00a06c034019087c1, 0x900380141dc0e606702b814c04e0240110b7c2, 0x1a2033018808c194052025010887c3, 0xee06c035013009403201600a887c4, 0x1a80c40b004e023009867c5, 0x3040de06101f808417c0ba05c02b897c6, 0x33c0960e6065031816c0aa053028897c7, 0x4701f809c37c8, 0x18e009003801419804c024011087c9, 0x230100038006001000067ca, 0x2180fc04e02102600f067cb, 0x33018808c19405c02d01480a004c0250108b7cc, 0x2c0120ac03601a80d002c01500a097cd, 0x18e07b038819c1940ba05802a887ce, 0x2e815406603107f02f81740b605a02c00fc07c03a01c8e7cf, 0xa705e02a80f807203801a877d0, 0x1fe04b01f808c1540a2035018887d1, 0x18e07b038819c0ca05a028011087d2, 0x73815408e033012804c01e0fe05d02b814807e03a01c8e7d3, 0x3b81d40de0fe077037817c0b605a02b8a7d4, 0x40409605c01700a057d5, 0x16a055025811c0d4066015009887d6, 0x12c062058017009057d7, 0x1dc0d806a02c013007003201600a897d8, 0x1e603301880940420b0052028087d9, 0x4f6c07002c00f003057da, 0x4e02500f005047db, 0xf407200b01d00d003c01a00a004897dc, 0x4b05601d80d806a01600a877dd, 0x1cc0a6051018004057de]
private def patchWords0_2 : List Nat := [0xfe07903a817c01a00700181d80d804201e00e005802a013008907df, 0x6802c012007001800407403801a00c806002c01500a004c01e00a004927e0, 0x7601c00d006001800a004077e1, 0x5683501900c005402800f806801e00a0a7e2, 0xfc07600f0068030014009004087e3, 0x105028813008802c014009077e4, 0x17407803a01a00b803801a00a003897e5, 0xee04f01e00e805c01c00d003887e6, 0x6280cc04a00b00281700a404c0250108a7e7, 0x33018808c04200d005800418805202801300940440210100f7e8, 0x120030620300090044021010087e9, 0x27811c01a00b004801c00a003000831018006802c012807803a01c00b805802a014009967ea, 0x304066021006802c002052026012897eb, 0x16e05d027829814007c03801a00c00380170098c7ec, 0xba05201c00d006401800a004887ed, 0xc503e819405e02100380141780ae0530280b7ee, 0x15600b0048014140068032018087ef, 0xcc062023006801c0060ca029014009804a0230108d7f0, 0x19a00d003800c1b0058023010887f1, 0xc5019809401a00b002800c0a404c0250108b7f2, 0x19a00d003800c1800a6051028087f3, 0xf6079018808c1980c402d01600a004c0220108c7f4, 0xcd056803400e003060028077f5, 0x1fc0ce02c014009057f6, 0x1741b80c60600298140076033009897f7, 0x15a05d006801c1540a003b01d00c003c0150098c7f8, 0x4e01e00e805c01c00d003877f9, 0xba04f05301d80cc03c017009887fa, 0x1b20c9005802400605a025010887fb, 0x7f038819c0d003201600a077fc, 0x4905601d80d806801600a077fd, 0x15600b0048014002068032018087fe, 0x2b41540a603d01a807803a015009897ff, 0x7f03c81a40f803c01500987800, 0xf207502f811c0ec03c01c00b805402600f0040c801, 0x2b409e00d004801c00600106203000ec066026012008803c01700991802, 0x278034012007002800c1880c005001d80e806803301800b004c024011008403c01700996803, 0x59814c0a200d00381d80cc0300160098a804, 0x79006802400e00500183101540a603b01980b004c024011008403c01500993805, 0x2f41760ac01c00b05806, 0x1e41740aa035019807803a01500989807, 0x3340de06d006800c1880ba05702a01480580220108d808, 0x1de03501780841d00b405402808809, 0x3f817407a0250108034016076011007803401800a0048e80a, 0x17409a0a803e01b00d003c01600a0980b, 0x29013006402c01500a0680c, 0x17401200306203001500a40500100980d, 0x15a00d00180041480640310180880e, 0x15200b004801c17803c0150098880f, 0x380141dc0e805702a014c0a40370198a810, 0x1d200b004801c00606a03301888811, 0xe207e03b007803401800a00488812, 0x3981c407e02702600c806002c01500a0a813, 0xb7029812c0e406a01900a87814, 0x15a00d003800c00206603101808815, 0xfc07c00f006802801200800388816, 0xa605100580141580a801900c005802a0140090c817, 0x7f02e82b015007603600f005c02c01500a0b818, 0x1fc0ee05d01080f006402200f00600280120080038d819, 0x5202300f0040481a, 0x5d019802c00e00505602a00ec06803300f007402e01600a805002400d0041381b, 0x108034016009003801400600103b00c8a81c, 0x3f81ac0d802c0140090681d, 0x1e409e04d05401d80b403a01800b805802800d0040d81e, 0x3f81d40be00d003800c0ec03c01d00e006402c015009804401c00c0049281f, 0x82816009804401600906820, 0xba059027810414c07c03b01980c00380170098c821, 0xfe00d005801c00a00305702a00ec06e03600f005c02c01400910822, 0xfe00d005802400e00500182b80f007603701b007803a01800b805802a01400914823, 0x108034016009003801400600103b0090a824, 0x1200306203001500a405102808825, 0xad05802a807803a01800a87826, 0x14e00d003801415002c01400908827, 0x17c08e02c01400905828, 0x3f81a40cc02a01300886829, 0x15200b004801c00606a0330188882a, 0xc102e80ec05e0210620138782b, 0x27811c06200d005802400e00500180041880c003b01b00d005802400f005c02c0150099682c, 0x1ce00d004801c00a0cc0640310882d]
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
private def patchWords1_0 : List Nat := [0x3f802400e005001800460f4, 0x2400e00500180045110, 0x16e0a405001100800240110080812a, 0x2701e00a80380120080028712d, 0x2e82a014c07603300f005c02a0140098a130, 0xfe077011800407802000f00680280120080028c13d, 0x3f01c003c01c00d0040625c, 0x1fc0be05d00681d80b403a01600a804402000f0050d27f, 0x5202700f004042d5, 0x1d200b004801c1540a6035019884fd, 0x39c066027006801c1d007203601a09506, 0x1fc06a027005801c00a00300080f0950d, 0x1100182b01540a603501980c403001600a8b517, 0x1780b403a00f0068554f, 0x1780b803c00f00705550, 0x3f81d40da03c017009865ca, 0xb803c015009803c012007002085f1, 0x11006802c00e00500180040d4066031018006002c0150090f5f6, 0xd406207803701985607, 0xfe027006802c00e005000817007802a0080020c728, 0x77033018007802601100807733, 0x1fc0be04103b010805402601100809758, 0x1fc0ee05f01e00a805002601100809766, 0x20205c01e00b805402800e0028877b, 0xf205902881a803801a008002887bf, 0x7f02e80ac0020a603b00f004802200f00680280120080028f7c2, 0x2dc1580aa03901b00d4064016009097c9, 0x1a80040fc03c00f00680280120080028a7dc, 0x1e802c05801e00d00600280120080030a7e0, 0x7701e00e805c01c00d003877e6, 0x7f02f81740ec03c01a00a804c0220100050b7ea, 0x3f817402200b0038014006001034019807803a01800b0054028012008127f3, 0x17402200b002800c0020a603501980c406001f00f006002c015009117f5, 0x2c0020a603501980c002a013008097fb, 0x770108170078032016008803c0140090038b802, 0xee033010817007801c00d00388803, 0x5f023010805402601100807805, 0x5e02d007803401400800387808, 0x4040ea07102e012807803400e00680280120080028d80d, 0xa40580180080030580f, 0x14e011006801c00a03001600908810, 0x1fc0ee06803000f005802801200809817, 0x14e07f02e801c15007603600f005c02c01500a0c818, 0x1dc0f805a01d00a803801a00900289819, 0x1fc06a029005801c00a00300081a00cc03c0180090d81b, 0x7f02f80cc0ec05a02201080540240110080b81c, 0x7f015808c00e00300082980ec02400f00680280120080028f81e, 0x1fc0be07601e00a004c0240110080981f, 0xb105c02980f006e03301887822, 0xa204900680040ec06c034018006002c0140080c823, 0xfa05d03b013807002e00c00388824, 0x1dc0ca01c0090028582c, 0x29c0fe00300082a014807602e00f004802200f00680280120080029182e, 0x1fc0be07602100a804c0240110080982f, 0xfe076033018805402601100808830, 0x1fc0be07602e00f005402401100700340120080028d831, 0x81816809404201500886832, 0x5602500f00504833, 0x16e0ab005801415006e03401908834, 0x3400e0aa03601a80cc02c01500989835, 0x7f03b018005002601200807836, 0x7f034019005802801200807837, 0x1fc0be06401e00b005002401100809838, 0x5a02700f00504839, 0x5602900f0060483a, 0x1f40ba07601c00c805c0180090038983b, 0x3140e606501f80d404a0be05a02c8983c, 0x5f02e011807802a0130080783d, 0x5982bc14e0b60180080683e, 0x5a01d00b805402200d0038783f, 0x1fc0c205f01e00a004c02401100809840, 0x14e00d003801415006c03401908841, 0xfa06306903280b805202501088842, 0xbc03c00f007003401400800388843, 0x7780d406602f01180340020ba05a028814007803901b0e844, 0xa204905601b00d003001600a08845, 0x6a033017808c01a00107402c815c0ac05401d00dc06803101810846, 0x2a40fe051024803400e00300081d80cc0300160080d847, 0xbe05c02000f005402801300808848, 0x16808c07801e00e00386849, 0x5602a80f006c03400e006002c01500a0a84a, 0x5e82b40ba02b050016008802c0120080a84b, 0xbc0560e605702a814c06e0350198984c, 0xef02f810406a02f01182f816c0b405401e80e80680310180f84d, 0xc90588144072029013808c14c0a20230108b84e, 0x3a81540f406a02d00e806002a00d0040a84f, 0x19200b004801c00604a02301088850, 0x1e809401600900380141980c805e02a814c04c0240110e851, 0x7701e00b805402800e00287852, 0xf606d017808c1900c402d01380980480220108c853, 0x5f024011005802801200807854, 0x15a00d00380040cc06001300808855, 0x7f03b81a40c002601100807856, 0xb7052817415007c03901a07857, 0x1d203901980bc05202707601e00e406e0360198c858, 0x1fc0ee05f01e00a004c02401100809859, 0x7f015808c00e00103b00f006002400f00680280120080028f85a, 0x8281fc0be049056016808803a01800b005002400d0040e85b, 0xfe07703300f00540260110080885c, 0x1fc0ee03c015009804402000f00700340140080038d85d, 0x59814c08e0760330098685e, 0x5e82b40ba00b00081e80d406201a0080a85f, 0x14a00b00380140d406601500988860, 0x7f03e81e40e206303082c81580a805201a0b861, 0x7603306503081740b205502888862, 0xee02301e00a805001c00800288863, 0xe606106a03081680b205102808864, 0x1cc0c203901a80941840b405902881400580220108d865, 0x4800c1900c402701300900440210100a866, 0x3f81f40f207103181841640a805201c80d003c0170098e867, 0x7f02f80f4046064012008003c0120080028b868, 0x16808407801e00e00386869, 0xac07c01e00c0050586a, 0x1fc0ce05c01e00a804c02000f0070986b, 0x3f81dc07802a00f00680280120080028a86c, 0xee06a01e00e805401c00d0028886d, 0x1fc0ee05f03201100580280120080986e, 0xfe077011817007802401000780280120080028c86f, 0x3b81f00d403c01700980380120080028a870, 0x15808407801e00d00486871]
private def patchWords1_1 : List Nat := [0x1fc04600103b017007802400f00680280120080028d872, 0x5605e01e008803c01c00d00508873, 0x3801415c0a803701a00cc0640170098a874, 0x3f81dc07a02300f00680280120080028a875, 0x17009403c017009803801200800289876, 0x7a05e00f00684877, 0x7f011801c0020a805201d807802400f00680280120080028f878, 0x3b81ac0c802e01400906879, 0x20207701e80a803801a0090028887a, 0x3b81e80b803a01700a004801c0090028a87b, 0x1140b801c0090028587c, 0x35018817008c02e01400900380120080028b87d, 0x3f817c06202900c800c0020a805301d80b804401c00b8058026012008804001c0080029687e, 0x14e00d004801c00a06c0340190887f, 0x15e0a100680040d806a01600a88880, 0x142019007800414c03801700988881, 0x1dc0d206401c009004401a00800289882, 0xbe035018817005c02c01400900380120080028c883, 0x8601900082980cc06201c00b80580260110080c884, 0x3f80041500a603b00f007002a01300780340120080028e885, 0x5c029807002e01300886886, 0x57829814002601100806887, 0x1b603d01d80a41800bc05402808888, 0xfa07706803001780b605802808889, 0x14201900780041480380170090888a, 0x3a01680ae05602a00e806e03601a0988b, 0xc506303001780b60530280788c, 0xc40520ec05802b015007003601a0988d, 0x18e00d004801c00a04c0240110888e, 0xfa07706303001780b60530280888f, 0x3bc1da07403101805890, 0x3f81e00ec03801600986891, 0xd703e81dc0d60c602e01187892, 0x5a82b40e200d00182980cc02e0130088a893, 0xac0420e6055029814006a03301809894, 0x7b838c1d00bc05702a06895, 0x142019000829007002e01600908896, 0xb7054817414c03c01500987897, 0x340060e8073038016c0a605102800e406c0340190d898, 0x7f015800414c07602e011007802401100780340140090040f899, 0x1e40ea07c01c00b804c01c0080028989a, 0x1c203b01580841740aa03d01a8889b, 0x7901a80c40d405c02500700340120080028b89c, 0x1f40ee06b01580841cc0ca06302d81540a805302800d006002e0119189d, 0x39c01200705a02b015007403601a0989e, 0x960e606b032818c0b60550298889f, 0x1640960e606c03581940c6055029898a0, 0x1381f807803400f00680280120080028a8a1, 0xb7052810c0e4062019008878a2, 0xba03d01800a803c01a008002888a3, 0xb905402800f8074034018078a4, 0x1200700280040fc03c008002888a5, 0x3f82980ec05c01e00a803c0120080028a8a6, 0xc103f818407a03b01a808403200105f02e816801e00e0068f8a7, 0x1fc0ba07601e00a804802200f00680280120080028d8a8, 0x1fc0be01900082980ec03801700a804c0240110080d8a9, 0x7f015808c00e00105301d807802400f00680280120080028f8aa, 0x5b82ac14202e014009068ab, 0x1fc0d605f01e816808802c01500a004801a0080028d8ac, 0xa7054029014007c03a01a00c00380160090b8ad, 0x15808407801e00d004868ae, 0x3f81e40d201a008002868af, 0x7903801a803801a008002878b0, 0xb703c81c40a20a6033011007002e0130090b8b1, 0x12c08802e014009058b2, 0xe901e80ec06a03101580a401200305e02c015407a03a0188f8b3, 0x1da03d01a83e81d00bc05702a00f40740310180c8b4, 0x16e0a203901900c4032012008888b5, 0x3f81ac1500a405001a068b6, 0x6202906e03000b8050024010088b7, 0xd404a0e805a02a0148074034019098b8, 0x2e829814003c013008068b9, 0x3d01800a803c01a008002878ba, 0x3e01e00e807001e00e006878bb, 0x1fc0da03303b0168078038015009803c01c00d0028d8bc, 0x5d00c800414c07e03c01d80dc06c03300f004c02000f0068f8bd, 0xfe0ae05401d80d806601c00b80500260100068024010006002908be, 0xd405a0e805a02b015007403601a098bf, 0x1da03b01a80b404607a03a018888c0, 0x1d203f01d80c40520be05d02c088c1, 0x3981c40b404c02500680240100060028a8c2, 0x1d20f405d02d816807a03b01d088c3, 0x18201900780041f00ee073031888c4, 0x1fc0d202a013008858c5, 0x7e03b01a80cc06202d07402f81740b005602a00e807203601a108c6, 0x1ea03501880b404a0b0056029088c7, 0x1d20ec05b02b015407603601a888c8, 0x1d20bd05780fc07602d07a02f81740b605601e80ec07403601a908c9, 0xa703f817406a02d01280041580a805201d807802200f0068028012008002938ca, 0x1fc0f205a02100f0074038015008803c01c00d0028d8cb, 0x18a03f01a80cc04a0be05a02c888cc, 0x1e80d400207e00f00680280120080028a8cd, 0x1ea035017809c15c0a6037019888ce, 0x9c07803a017007803801a007002098cf, 0x3f80d4016007002800c00203c0150040a8d0, 0x7f03b81bc0be07402e00700280120070020b8d1, 0x2f80bc0b803c01500a004c01c0090020a8d2, 0x6a02b01e0078038018007002088d3, 0x7f03b81a40f803c015009878d4, 0x3f81dc0ba03c01500980380120070020a8d5, 0x3f817401a00b00380040ec06601e00b00540280130080e8d6, 0x3f81c40ce014009002068d7, 0xfe05d0178034016007000819807802c01500a004c01c009002108d8, 0x7f03b817c0b803c01600a004802000e0020b8d9, 0x2e0120038012007002068da, 0x3040f20610068004188058026011098db, 0x7f02f817406200b003801400600101e00b80540260110080f8dc, 0x3f817c0ba00d005801c00207c03b01980c003c01c00c805802a013008928dd, 0xad02e82c014003e01e00e806002a0120080b8de, 0xb9058828414407a03a018878df, 0x1d2039014809c0460b8053028888e0, 0x192039014809c046058023010888e1, 0x7f03e81cc0ca05d01980bc04600d00580140020c805602a00d805201600a938e2, 0x14200d00580040d806a01600a888e3, 0x2c00a0ac03601a80c802c015009098e4, 0x27008801c07803200f004878e5, 0x1d2029013808c14c0a2033018888e6, 0x11001829814007603301880c003c0180080b8e7, 0x7703e01a0038012007002078e8, 0x5882b415600b00380141d00a805301e80ec07403701a00cc06401d009128e9]
private def patchWords1_2 : List Nat := [0x19600b0028004190048022010088ea, 0x1ce035019809c1d00b405902a088eb, 0x5f02c007c03c01d00c068ec, 0x1da00d003800c0020a6051028088ed, 0x1f41740b805a0298144074033018898ee, 0xc503e81cc0ca02f011802c00a0c805e02b81500520250108f8ef, 0x2c415a07f03980bc04600b00380141d80e805402981440a003b01d00dc06c03401980c803a012008198f0, 0x28811c090014009002068f1, 0x18e00d003801419004c024011088f2, 0x16207702981441680a203a018888f3, 0x3e818c06602706501700a404a0230108a8f4, 0x2c415a077034817407203501980bc04e00d00380140060e806402d01500a603a01980c4058024002198f5, 0x1f00d003c0180080038012007002098f6, 0x7f03e817c0a2076034016006002c01000600280120060020f8f7, 0xfe06703b00c0058014009002088f8, 0x1ea03901a80bc04e078037019888f9, 0x15a07d06503181540a605101e80d406601d00a8c8fa, 0xcc05e00d003800c1b00c602c014809c04c0230108d8fb, 0x16207102981441680a203a018888fc, 0x1600105302880d4066031018088fd, 0x14e0110038014074030016009088fe, 0x7f03380d404e014009002078ff, 0x15807603601a80d002c01500a08900, 0x1080f807801e00900386901, 0x7f03680a40ec06602d010807803001600a804c01e0090038f902]
private def patchWords1 : List Nat := patchWords1_0 ++ patchWords1_1 ++ patchWords1_2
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
private def patchWords2_0 : List Nat := [0x7f03b80d402200500180047002, 0xe0050018004400e, 0x24811c0b401a00800286062, 0x5681fc0fa06302f80e406a0c806202f01700b4059028809c048022010120eb, 0x1a801c00a00300080f0611a, 0x7f03e01b803800e0040018712e, 0x3f801c00a00300081706136, 0x7f02f80e406a02700880140060010160060b139, 0xfe05f01c809c02200300081d809403c01800b005402400d0029013c, 0x1c00a00300080f0513d, 0x105b01d80d8060016008071aa, 0x19e035017808c042054021010081c4, 0x20a05500081f80b803c01d00c00580280120078028012007002101fd, 0x5102482b81480a003701a00c80300120080b28b, 0x4140ea07302e815405e07603601a807402c00f0050d487, 0x1640b005600c806002c015009084fb, 0x6202300c803c0020c402c014009c0440210100c509, 0xd402200700081f80b803c01500780280120070020d50d, 0x75037019803801800700187513, 0xfe06901c009804401a0080028851c, 0x3b81740fc01e0090038651e, 0x2f01702550, 0x1240b804401c009004401c00800289592, 0xfe05d01e80d005801e00d00500240100060028c5bc, 0xba0e005e02d814007c03b018085be, 0x3f817c072035017809c022005001800409402c00e0060e5c5, 0x3a81b40fc01e00e003865db, 0x9e0ec05602a815007603701b00d406801700a0c5ef, 0x7f03b81a40ba03d01780040d806a01a00b003c01a00a0048f5f6, 0x18a07f03e81941a40be05e02c88608, 0x960ec06b03301940b605602a8860c, 0x1580f005c01c00700206617, 0xd00182a80f406c03501980c403a01600a8b628, 0x17c0b204401c00c005802801200809634, 0x3f817c0ba03f01780840f807203500c005802a0140090e635, 0x3f013813805c01c00700207636, 0x51680f407601d00c8068665c, 0x1640b005600c806002c01500908662, 0x340020a403601900c002c01200809666, 0x6281f40c601300580141780b20550288a706, 0x7902f811c0fc03c015009803c0140090020b728, 0x1aa03d01a80c40560bc05802a88799, 0x9607603601a80cc02c015009887a4, 0xfe06c01600a8050024006002887ab, 0xe607106f037017c0bc05902c087ac, 0xd404e011003800c00207e01e00a803c0140090020d7c2, 0xd400207e01e0078034014009004097dc, 0xfe05d01f80a400e00301e00d005402600e0068028012007002107df, 0x15407e03d03f0078034014009003897e0, 0x3f01d806002c00f00680300140090038a7e5, 0x17409200700281f00ec06c03501980c003801700b0054028013009117e8, 0x7f03c81a80b403c01d00a803c01c00d0028b7ec, 0x7f01e00d005002401000780380140070020b7f3, 0xf205d02c81440d403c01800a887f5, 0x1e40c205d01881a007002e01200700280120070020d7f7, 0xbe04906f037019c0c805e02b88804, 0x1e808c1d40e605e02a814c0a203e01a8a80a, 0x81f80b803c01a00c005002401000780280120070020e812, 0xb803c015007002400e0050020881b, 0x6e81f40f2063019809c0b00520230108a81e, 0xfe05f01e00a004c0240110080881f, 0x3b81cc07402e00d00386821, 0xbe00103f017007802a01400780280120070020c82e, 0x3f01d8078030015007803401800a0048a831, 0xb7055802c00a06e03401907834, 0x3f81d80e003001600806846, 0xc800414c07c03b01d00d0066031018007002e0130088e847, 0x1dc601b0008070484d, 0x18e035019809c1900540290120884f, 0x192039014808c1a405802901088853, 0x162071030817407203501980bc04e00d00380140060e806402d01500a205001e00e807203301880b004e0240021c858, 0x2840be053020806400207e03c01c89859, 0x2e80d400e00303f00f005402600f00600280120070020e85a, 0x19809c03c01400800306862, 0x3a817406602703f01d8068030012007803801a00a0038e86c, 0x7f03a81cc0e205f02981100700300160090b86d, 0x2e80640020a601e00e005c0260110080a86f, 0x1d40fc07c03b00c004001e00900389872, 0x2982f817003e01c00c86873, 0x5b818417c0b803f01e00dc01e00d0038a878, 0x7f03a81d807002e01600980380100060028b87e, 0x3a81d80d803801800b06893, 0xfe05f03b012805802a00600288898, 0x3a81b40d001c00700206899, 0x3f81b4052076033016808403c01800a804c01e0090038e8a6, 0x7903901a0038014009002078a7, 0xe607101e80d41fc0f406f02f81780b405902c0c8a8, 0x1740aa038016009058a9, 0xbe04d05c02c807c03801900b088aa, 0x2e803401600105800f006002c0150080a8ab, 0x5982c40fe0b805101e00ec06601800b0a8ac, 0x5f02e013803800e004001878c4, 0x1c20e605c02a814c078035019888d0, 0xa40460f405a02a0144074034018898d2, 0x1c20a100680041e40ea05902a888d6, 0x142019007800417c03e01c00b888d8, 0x2c40a204f0238064022078037019898d9, 0x3f81dc0be03c01600a00480200060020a8dc, 0x1d80b41d00e405d02900f406c0340190a8dd, 0x960ec05b02b015407603601a888de, 0x58829c16407403901a068e2, 0x1ce035019809c1d007403901a088e7, 0x5f028811c09403201600a878ea, 0xfa06d06903200b8052026012088ed, 0x5e02306903201880b2055028809c0480220100c8f7, 0x7f02e804401600700081d80d806601e00c005802a0130080f903, 0x1880a41900c002e01500a00480220100a904, 0xfe06701a80f006002a01300780280120070020c905, 0xfe07a02d00e805401e00d00288906, 0xfe07603601980b403a01600a804c01e00d0028c907, 0xd404a0fa05d02d014807a03a01909908, 0x19203b01980a404a02302d01600a404a0220108c909, 0x1da00d003800c14c0a20330188890a, 0x19e03501980bc1900540290120890b, 0x2e82980dc06a03300f005c02a0130080a90c, 0x1620a701d80d405202505201e80e806c0340190c90d, 0xa701f80ec06a031014809400e00505f02c015007403701b00d00660320099390e, 0x2840fe07d03c81c40c606105902a014806e0340190d90f, 0x5582a40920be01f00e06910, 0xc8062013809804802201007911]
private def patchWords2_1 : List Nat := [0x29c0fe07d03c81cc0c606101f80ec06a03301880b4052025003801417c0b005501b00d006602701300900440200099d912, 0x2ac14e03f01d80c405a029012803400e00507a03781a80be05801e80dc06c03401915913, 0x2e82c014003c01800806914, 0x2e80440060da06201406915, 0x3140fa06501980941900bc05902a09916, 0x680041900c405602a01480480220100a917, 0xa705802900f407003601907918, 0x5d01d80a4022003062014009c04c0240100b919, 0xc906f035017c0ba05b02d0791a, 0x15a05d027813417c03e01e00b8891b, 0x1aa03501880b41880500260110891c, 0x3c0060a403701900c402e0120088991d, 0x6e81cc0c203d01a808c1680b20510280a91e, 0x6f81fc0c6061003801408c0440210100a91f, 0x1580a402200700183b01600ac05502a014c0a203601a0e920, 0xdd03e81cc0c606101e80d41680b20510280b921, 0x1da0e100c80041dc0de06c03388922, 0x16e0a603701980c402e01300888923, 0x7f03b81cc0be05d02a00700280120070020b924, 0xec06607603301805925, 0x2200706e03000b805002301008926, 0xa2f06080ec04201900080687927, 0xfe05d02a80fc06202f03900d00380140090020c928, 0xb105902880f007403901887929, 0x1dc0ba03a01700700340120070020992a, 0x14201900680041480380160090892b, 0xc40520e005802a01400700340180992c, 0x1cc0e203101580a40420dc05e02c81600aa0540280d92d, 0x6e817407a03b01a808c692e, 0xb705802b00e006c0350190792f, 0xba04d05902a807803201600a88930, 0x5d01d82980ec06e03601a00cc04601c00b805801c0070020f931, 0x1fc0ba05503c01d807002c00f00509932, 0x5e02307c03901700ae05202888933, 0x192039014809c0460b805302888934, 0xbc0460e6057029814406e03301889935, 0x7902e80c40dc06801c00b804801c0070020b936, 0xcd06903200b805402901207937, 0xfa07906703181780b805702988938, 0xfe06a01600a804c00c00500188939, 0x1c201300680041d007203601a0893a, 0x3e81e407e02706702f81780b80570298a93b, 0x34c06602f009801419004e0240110993c, 0x1600505802b006002c0150090893d, 0x15e0178293e, 0x9203501783d016c0b405702a00ec07403701a0c93f, 0x1d207f03e81e40e607103283d016c0b4053028814007603a01990940, 0x17a0a403d01b00c803a01600908941, 0x17c0b804a01e00b005402600600289942, 0x2c40b2051009804400607803901889943, 0x5d005800416003e01e00e806002c0150080b944, 0x1fc0ee05f00e804400a00300081f00dc04402100e005c02c01300911945, 0xbe03902d014008803001600908946, 0x3f81dc0d205f00e804407c03801900c005c02c014009003c00e00600212948, 0x3f81e40d803001600a80500240060020a949, 0x3b81bc07e02103e016808803c01d0090a94a, 0xfe05d01f80e405207c01e00c005402600d0038c94b, 0x1dc0f806802600f006402c01500a0994c, 0x4902601100700300160090794d, 0x1fc0ee05f01600a804c00c0050018994e, 0x1a00306c03100b004c0220108894f, 0x14809c03a1c200f00686950, 0x52817c08a01d00280786951, 0xc906203080b405802201087952, 0xf2071026011007003001600908953, 0x13008803801800b005002400600209954, 0x37407a02300e806400a05802201089955, 0x5602106e03181780aa05302808956, 0xa905e02c807c03c01900a87958, 0xfa06306903281780b205502888959, 0xd405e0e805a02b815007403701a0995a, 0x3a00305302800f80660310180895b, 0x15600b00280041440640310180895c, 0x17a01d00c80140060380120088895e, 0x3f817c0cc062022010804c0240110080a95f, 0xa500e80140f807203500787962]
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
private def patchWords3_0 : List Nat := [0x1b00380783019, 0x3f817c072035013804400a00300080b0a0eb, 0x3b81ac0ba02300581680b004601d00e005002600f0070034014008003920f4, 0xc804401a00703400e006002c0150090a10a, 0xf00183781b40be05d02d015c05a0250108b10e, 0x17a04f01a80c405a02307903b017c0b605902c0c11e, 0x1fc05e01900a801c5121, 0xea06d00a801c412f, 0xdf06d03080b404a02201087135, 0x1fc0be035013804400a003000812807802c0150060d139, 0x5d01d819807c03c00900387140, 0x3f80d405e0190038030614c, 0x1640aa03c01800a851ca, 0x3f80d405e01900380a0620e, 0x1d40e203b00a801c5230, 0x1d40e202d00a803c00e07601e00d005c0280130080d283, 0xb702e812c16403c01900a8728f, 0x7f03881bc06803201400887294, 0x2cc14e0da068031052c2, 0x17809c01e00d00385327, 0x640220b6056029807003001600989329, 0x390188070034019008803801a0080028a3a4, 0x7a03907703980f807803701988479, 0x1dc0ea07100a801c547c, 0x3f814c06a02f00c801c648d, 0xe105381fc0f607103480f4072033012808c04201500380041b807c03c01b80cc052027013009004402000f9b4cf, 0x7f01a80bc04a019003819874dc, 0x3f81dc0d602b03a00e004c0140080000a4e0, 0x7c03c01d00e044e9, 0x5f02580cc05e02705800f006002c0150090b4ec, 0xfe05d01a80bc032007034019884f2, 0x1ba07d031812407a03b01a815084f6, 0x18a07f03e81941fc0fc05f02f084fb, 0x3d012803c01200700083700b805202701300900460220100f505, 0xfe05302881d807003001600800280120040000c506, 0x1d40e202f00a801c5509, 0x39c066031012805401200706d03401880b405902a0d50e, 0xfc04e04c01c00c806002c0150090951a, 0x3d01c83981c007c03c01d80dc0660310180b520, 0x6b02f812c07002600a00407538, 0x38817406a019008801c14c07a03701a00700300160090e540, 0x3c01b00d003801600900380120070020a566, 0x20207503880f404401a008001085b8, 0xfe05f01c80d404e00300081b00d005a02500f80780300160068030014009003945c5, 0xe40560e605c02a814c078035019895cf, 0x15e07f03880b41700ac05502980ec06a0330180068032011008105de, 0x5881fc0fa05f02e80e406a033017809c01a00b00380140060e806402e01540a603601a00cc05201d00900380140090021e605, 0xf80642619, 0x10108101703620, 0x1d00c003401000500106645, 0x7f01a80bc03200700e00407648, 0x93149902e8364e, 0xf406a02f05f02f01700b203e00f8964f, 0x15a0a703f81f40f207303881941500a205001d0c655, 0xab05a02800ec07403401807656, 0x5d829c0ee0b605501b00d406801f00d0a657, 0x33805401e06c03500f86658, 0x2f817009403c01900a803800e0040018a662, 0x3b81cc0dc01a0070010666a, 0x40a403c01a00c805402801100700340100050010d66b, 0xfe06d03400f00680280110080866c, 0xfe500cbf98368f, 0x10c09c01c0070020569b, 0x13d900ecf6836d0, 0x2501e00c803c01c009002876d1, 0xfe06901880a404401a00800288712, 0x3501781e00dc0660080030771c, 0x1dc07802a013007803801200700209739, 0x5f02e813402a00f05401f00dc06c03400f806803201600a0f752, 0xea015005801c476c, 0x30015007803801a0080028776e, 0x4f01f00f006001e00900087785, 0x773805402200b00c00386794, 0x17201900480040f80740340180879f, 0x1fc0d605f02c011007002c014009097ed, 0x3a00d003807847ee, 0x5382a014007c03a01a00c00380160090a7f0, 0x1b403201100381a007003001600909815, 0x1fc0ee03a015007803801a00900289819, 0x3c81dc1740b405101a00380120070020a829, 0x142013006800417003801900b0882d, 0xd805401201e00e00386844, 0xc802c0e80680300050684a, 0x1dc0d606301481c008c02400e00409851, 0x7703281a00380120070020786d, 0x8a01c0090028487c, 0xa705c02880700320120088789d, 0x1f40f2073031818406602706f02f81780b205302800b0052023010918a6, 0x17c09004401c00b005002400e005002400e0040000d8a8, 0x29c032013004800c00207c03a01a00c003e01c00c805c02c012008918ad, 0x5182f817003e01c00b868b3, 0x10101e80ec38b4, 0xe40520ee05c02b815007803701a098cb, 0x3b817c09a03d007812007c01e0040010a8cd, 0xe206100c804401a00705602980d006602e00e006002e016009108d0, 0xe702580b416c0ac05502980ec06c0350198b8de, 0x1620ad0558124052027005801c00a0a805301e80ec07403701a00cc06401d009148e9, 0x3e81d00d003401500780280120070020a8ee, 0x3a81a007003001600900380120070020a8f0, 0x32c18a0fe07b03d058f3, 0x5d01d801c07c03c00900387909, 0xba03b03b00f807802a00900388916, 0x15409e03001600a8591b, 0x7303080ac04201100383700d005c0280118b920, 0x6081cc0c205902480ec05601100383700d005c0200080e924, 0x3f80d405e0190038010692b, 0x1a80bc0b405002500e86933, 0x7f03b818c07a03501480640880240070020b945, 0x27b201d00780784947, 0x13dd9ef00783957, 0x1c80c40e807203401800b404a00d0028a95d, 0x16c09401c00900285960, 0x16a01900a803c0f006e01c00b88961, 0xbe04d00c805401e00900381e00e806e03601a007c03a01c00d005c02c01400994963, 0x3b81ac0a203100c802400e0b403a01c80b003a01c00d005c02800f007003401200600296964, 0x3101380940e807203400a07965, 0x7703580c401e074039016008c03801a00b805001e00d0040f966, 0x8081dc04604a01500a003801a0080028a967, 0x1903e01d00d006000400007968, 0x6202703a01a00c002000f00408969]
private def patchWords3_1 : List Nat := [0xa801c0e006c0320040696a, 0x152019004801c07002e0130088896b, 0x438c0320150008020596c, 0x7f03401900c002c012008003c0100060010b96d, 0xe8068031018006802000f0040896e, 0xf40e806803201880c002000f0040996f, 0x17c088042016009004402000600109970, 0x2e015c06e03200f807002e01300909971, 0x3201100780784972, 0xd80640f806e03400386973, 0x5f021010004c02401100807974, 0x57813c09a01900481b00d003801600a0a975, 0x12406a01903701b00d0066025011007c03801600a004801a00800391976, 0x5f02c81040a001a00800287977, 0x1f00e006000800005978, 0x17c03a019008803400a046021007803400e0050020d979, 0xe005000812808401e00e0028897a, 0x14812808c04200c0040697b, 0x7703801b006002c0150090797c, 0xfe05f02380040f806e025007002000c0050018c97d, 0x14808403801a00c804401c0080028997e, 0x29018007803801a0080028797f, 0x4c00a0b803c01c80c803801900909980, 0x13d900e80640b404a02100687981, 0x6702f814408e01c00d00407982, 0x17805c01e00d00385983, 0x40407a04a01500885984, 0x7d03f01b803c01a00c00387985, 0x7602103b01980c005802901308986, 0x4701381500a404800f00407987, 0xfe05f028812c03207a03b01800740300150068c988, 0x66076033018007c02600d00388989, 0xcc04203e00d0038598a, 0xf40b004e02300f805c02600d0038998b, 0xf406a0580260110598c, 0xa80440b004e0230038698d, 0x5f02681d807c02c00f0030798e, 0x1ec0ee07e00f0048598f, 0x2701281500a403401100407990, 0x73038814c08801a00800107991, 0x7a00f00081d807c01e00400108992, 0x9ee80c401e03e00f00686993, 0x4905a01d80e806801a00a07994, 0x24803c0ec07403701a00cc04601f00b804c01e00c0040e995, 0x54829c0ba03e01e00c06996, 0x2480d40560da06101506997, 0x1b40be04d00f007003401400900389998, 0x15a05d006801c00203c01300808999, 0x5681f40ba051026812401a00103600f006002c0140080e99a, 0xba01100382800780300130080899b, 0xa702e81d00d806801f00f006803001600a0b99c, 0x18a04f01980ac04a00d0018130899d, 0x7f033817409e03d03b00f806002c0140080b99e, 0xb100c80441640ae03a01c80d00380170098b99f, 0x1100183701880c005e02c01400440210100b9a0, 0x18a02b014804c00a0dc05e02c81540540290120c9a1, 0x2dc0fe00d001800415c0a403a01c80d8068032018807002e016009119a2, 0xfe07103380ac0420dc05f02f01600aa0530280c9a3, 0x2dc1a80c205a02c814007403901a099a4, 0xf406a03301782f81780b203e00f899a5, 0x1cc0ce03a018009059a6, 0x7f01a80bc01a007000814807801e00a004801c00a0040010f9a7, 0xc804401600700282b00d406603100e006002c0150090e9a8, 0xbf05a02c8068032014008879a9, 0x1720ab00c82f807c030012008089aa, 0x7303f01f007c01e00e003879ab, 0x1c602f014808c15c0a803701a089ac, 0xe606f018008049ad, 0xb903981bc1780b003e01a879ae, 0x700350070034010006002879af, 0x3e81c40de01500381880680320110040a9b0, 0x5a0280068028011008069b1, 0x5e023008003049b2, 0xfe07d036813449b3, 0x3a81c402a00f00380c869b4, 0x5c029007002400e005002079b5, 0x2901e00c803c01c009002879b6, 0x1dc06603103c01b80cc03c01700700340120080028d9b7, 0xb702981441700b402100e006803201100780380120080028f9b8, 0xe805c0280120070034012005001099b9, 0x3f80cc05e01e00e006802000c0050010a9ba, 0x3f81dc0ba05305702a014803401900a004401c0090028e9bb, 0x5c02d816807601c00d003801a0080028a9bc, 0xba0340190088034010007001089bd, 0x2a80ec07205201900780380120060028a9be, 0xa105a0288074034019008879bf, 0x39014807803801a008002879c0, 0xfe05303a00d006402801100800340100050010c9c1, 0x24c415a0ab050806459c2, 0x3d81dc0d401c009002869c3, 0x9a04b0290070028012007002089c4, 0x1dc0dc03a017007803400e005001099c5, 0xbc042012006002859c6, 0x1fc0f607603a00d0064028011008099c7, 0x1ba03d01c80b404a0b8056029089c8, 0x1cc0ca06102e80e406602f014808c01a007002800c1700b605301d80cc0580290138098048023010199c9, 0x7f05d02d00ec07401d00d00640280110080b9ca, 0x1cc0de07401a008059cb, 0x56812403200b003801416807a03a01b80d406803301900c4038015009929cc, 0x2a0148068032014008869cd, 0x1ce02d01380941d006c034019089ce, 0x2ac14a03300680140ec06c033016809402c0150068d9cf, 0x3f81a40a6011006801c00603c01800b0054026010007802800e004000129d0, 0xc103f81e40e607103080f40460be05e02c81600580290108f9d1, 0x1fc0da076034007002800e004000099d2, 0x7d02e8180058014006000079d3, 0xad05302800f8066031018079d4, 0x6a02502e00a803c012007002089d5, 0x2e415a019008802c07803a01800a899d6, 0x2b403201100582980f006e033018807803a01800a8d9d7, 0xfe06701a818006002a01000780280120070020c9d8, 0x29013002400c005002069d9, 0xee03c015009803c012007002089da, 0x26817007802000e000069db, 0x2c40a6051008800c0f0074039018899dc, 0x2f415a0790388174070030016009099dd, 0x1900882f816c03e01c00c079de, 0x6103200d006402200d006002000e0060010b9df, 0xfe075034817c0ba05101e00e806002c0150080038014004000109e0, 0x1740ec05e01e00a803c01a009003899e1]
private def patchWords3_2 : List Nat := [0x1e00c805001e009002069e2, 0xfe05f01a804400e05a02100f006403001600a803c014007002109e3, 0x9ec814c03a00700f006869e4, 0xfe05f02980d405203c01800b00540260110078028012007002109e5, 0x3f814c06a029008803400e06801e00c005802a013008003c014007002129e6, 0x1241480a00220100060028012008099e7, 0xe206f03400c0040014009002089e8, 0x3c81a40d403a01800a869e9, 0x51804401a00b002800c06002c0150090a9ea, 0x14804400e0be05c02b80f007603701b00cc05a025010807803001600a929eb, 0x15a07d02e803401600700283201540a605101e80d4066029012008003a01800b0054014009002189ec, 0x2b03c01980c4060013008879ed, 0x7703f01b803c01c00d003879ee, 0xee03f01e809403801a009002889ef, 0xfe06b02f81e00cc06202d00e804c02200d0028c9f0, 0x5e829c14a0b401f00d069f1, 0x3f00f807401e00d004869f2, 0x3d803c00207c03400f805001c0040010a9f3, 0x550260110030010006001079f4, 0xf806803000f8078034014006802000e0060010c9f5, 0x1980c40f806e03300f069f6, 0x4c0020a803901a00c0032014008099f7, 0x192019004801c006058023010889f8, 0x4c0020b401f00d0064028011008099f9, 0x20205b01900a049fa, 0x1c80d40a404a019008869fb, 0x3d012803c0020c802e014809c0480220100b9fc, 0x3b80fc01600900381f00dc06a03401980c005a022006002000e006001129fe, 0x1a80b40f806e033009869ff, 0x7702f80fc05a07c033011005002200d006002000e0060010fa00, 0x20205b02200a004001800600108a01, 0x2303e01b80d003c00800307a02, 0x1dc0be03f019802c00e07c03601a80cc044014006002000e00600111a03, 0x3a81d80d801800800306a04, 0x3d03f01f00f006e01f00b803c01c00d0048ba05, 0x3c0020a803701a00c002e01400809a06, 0x5e82f816803e01d00d06a07, 0x2482d014003401400806a08, 0x1e809419005c02901380980480220100aa09, 0x2e803c0020a6037019807802e0130080aa0a, 0xa700c803c0020b405401e00dc06401f00f006802e0140080fa0b, 0x14201900780040f006e01c00b88a0c, 0x640120ae03c01b80d003801700a09a0d, 0x3101481e00dc06601700407a0e, 0x75038816c07a031012806401e0090038004050026010007002000c00500113a0f, 0x2f812c0a803401400806a10, 0x19e015007800c00205402101008a11, 0x2a00706103000a804602101008a12, 0x1fc0ee07102f810401e00900380040dc06c033016809402e014009804001000600295a13]
private def patchWords3 : List Nat := patchWords3_0 ++ patchWords3_1 ++ patchWords3_2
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
private def patchWords4_0 : List Nat := [0x8801c2011, 0x3f818401200700082a00f407603a01b00cc03c01700b005402801300512012, 0x1600906e03480b805202501208013, 0xdd06903280a404c02501087015, 0xfc07a03b007803401400800388016, 0x8801c2017, 0x15407604201c008803c01200400089018, 0x26810c205a, 0x14e05f02d815408e0de06d03508104, 0x9e0a603b01a80cc03c01c00b80540260110080c10a, 0x3200900380040f807403901a00c005a02100e006802800d00490111, 0x1500381c0312b, 0xe307303800f80760330180712c, 0x7500a801c312f, 0x76029003810807002200700088140, 0x1600506d03400b40500250110814c, 0x53817c0aa04701a80940020de06d02e80b804a02000f005401800800112162, 0x3f81ec0da03100e805400e07601700a0a177, 0x703f00e005c02600a0048718b, 0x4801c08403e01c00880280120070008a198, 0x10102e80f407205a00d005071b1, 0x6602502e00f0028012007002081bc, 0xa703e818c0b604701f80d4066031014809402600b00083781b40b202e01500a404a021010171fd, 0xfc05a06603101805230, 0x5f02e816409e019008803400207c03b01c00d8064030010807c03801700b004c0240110081727f, 0x5b01e00b805001c00900287283, 0x1780b40e806203000886284, 0x8802c00a00305301e00d806a03301900c406001f00f006002c01500912286, 0x3f819c06a03001600a80280120070020a28b, 0x31c17607503981a40ce03f01e808c17c0bc05a02b8150054029010912af, 0x520150038108070022007000882e6, 0xfe05302881d00d003a01800a80280120040000c31c, 0xb7057817414c07c03501987329, 0xee01500381f843bd, 0x7700a803c00e030017007073be, 0xee0780360160098018009003083f3, 0x6380cc042015004801c0a80520240100a460, 0x1d204901c80a41cc07803b0198847a, 0x1481a80cc06200c0040647c, 0x1a80c40dc068025011808402a0070020a48d, 0x2e40ba059020806402207c038018094dc, 0x2e40ba05900c804400207c038018094f2, 0x3b81740d0012007002064ff, 0xee03f00a801c4509, 0x7e02b01e007002800e0040000850d, 0x3781840d003801600900280120070020a517, 0xfc05e02d00a00005522, 0x34018007002c012005002400e0040000a523, 0x2d804c016001027011808804200f0008a52a, 0x5902881d807003000c00407540, 0xbc03a00f0068454f, 0x1740fc03801800b003401400900389566, 0x1700b603301880c003e01c00b085a0, 0x17c0a206a031017007802a013008804001c00d0040d5ab, 0x7f035808407c03c00e00680240100060028b5b8, 0xba04f01f80f406802e01600680280120070020c5c5, 0x5c828416007a03801a865d7, 0xab053804c01a00703b01d00e407003601a0b5f0, 0x18c0b605901a80a404a021009802c00e00103b01a808403a01c0088030014007001155f2, 0x1740fc03e009003855f7, 0xec07201c00400005605, 0x1dc0e601a0070010566a, 0xee015003817007801c00900288678, 0xee06e01e00b804801c0070010867b, 0x4e01e00b803801a0070010767c, 0x7701e00b803801a0070010767d, 0xee05f02182d00e803e01a0088867e, 0xfe07702e80fc07802e00e004802000c0050010c67f, 0x1dc02a00702e00b804401c00900289680, 0xfe07701f80a40b803c01100700340120080028c681, 0x8180f005c02801200700340120050010a682, 0x7f03b814c00e054024011808003a0090028b683, 0xfe07101e80ec04204201c00d004401c00d004802000c00500110684, 0x53022010807403801a009804401a0080010b685, 0xfe05f01e80d40c804400600108686, 0xb2055017814808403c01500888687, 0x7f10048268a, 0x2e007c03801900b805802601200889692, 0x10e100d80783699, 0x1fc0be03d03200b805002400e006802400c0050010d6ad, 0x3d012803c0020c802e01380980480220100b6ae, 0x1dc076015003817005c01c009002896af, 0x18a03d01980ac04a0bc05902a886b0, 0x1fc0ee07403000d0050026011008096b1, 0xfe01900a802400e03801a00b80500260110028c6b2, 0xb302981440820d6068030076b3, 0x6402a0b203c01d00e403801a00c896b4, 0x2d40a601500382800cc06203000f807003201600a0d6b5, 0x5081dc0a601500381700740380160098a6b6, 0x9c01e07402100e807002e00f004896b7, 0x192019004801c0060b8053028886b8, 0x7702f810c02a007000811007003401900b80580280090028f6b9, 0x28403200f00082d807c03801700b096ba, 0x13f7018004036e4, 0x7f039016807402a00f00700340120060028b6e5, 0x7f036806402a00705102800f006201c0098b6e6, 0x19e03501980bc046054029010886f3, 0x2b40ba0b001f00f007403001500809710, 0x7e03501880a41e80de05f02d01600a803a01a0c728, 0x14801c084038011008003000e0020008a74e, 0x7f03981c40be03d013806402a00f004812808403e01c00a003801a00900113752, 0x3b80a400e04201c008803000e0020008a760, 0xba07e01e00b004c01a00c005002400c0010000c76b, 0x1840ec0700080030576c, 0x5a82c414c07803701986773, 0x6801c00b8058028012005002400e0040000b774, 0x2d416205101a80cc05e02306403101500a40290108d779, 0x1ba07d032818c18004402101008780, 0x6282ac0fa07302e80bc04600b002832015806c035014808402c0150091278a, 0x3f817c07607803b010807002a0130088a7be, 0x13801c0fc07600e003867c2, 0x3100381f80ec03c01900700280100070010b7e5, 0x7303e01a003800e004000077e8, 0x1560a9028812407c03c01d00c08804, 0x19e0bb03a81cc0de03f01182f81680540290108c812, 0x6902f812407207603601680880300160090b815, 0x1600105301d80d4066031018007802e0150098c847, 0xba00b00282c007c03c01d00c005802a0120080c858, 0x4c00e07e03b00f00380140070010986c, 0xfe07700c805401e00705102800f007203100e005c02600900290870]
private def patchWords4_1 : List Nat := [0x18817007c03c01700a00380120080028a87b, 0x2f816c0a204700a802400e06202c00e0068030014009804802201000712887, 0x55806401600505301b80d006401c0098a89d, 0x3b81c40c404e017009804802200e006802000e0050010e89e, 0x15007800c1700a603a01c80c40380170098b8a0, 0x2600900180040f8074034018007c03801900b8058026012008908ad, 0xa603501580e848cd, 0xb103b81a405207c03a011007402a00d0050b8f5, 0x3b80fc07802e01400980380120080028a91d, 0xd206401700a805202601207937, 0x5f828c0be053028812c1a40d00660328a967, 0x20204301700a0496a, 0x3f81a00c802c012008003c0100060010a96d, 0xb804e017007803801a00c003889b0, 0x3d81d00c0034014008069b4, 0x17e0a302982e007003201600a089b8, 0x2fc15a066031018059d7, 0xce05f02d811c03c01a00a004089e4, 0x5f82b4144066031018069f0, 0x6d02f809403200f004801c0060ce05c01f80e8072034015009c048022010808003a01c00b804c01e0090029b9f3, 0x19007800414c0a203301880c00380170098b9f5, 0xa700a802400e06801a00a079fd, 0x1dc0fc02e00f0070034018007001099fe, 0x18809c0a805202400a06a00, 0x3b80740fc07000d00406a03, 0x20203d021008803401000700108a05, 0x2f815409604401c00b804c0100060010aa0e, 0x196015005802400205402401008a0f, 0x1a6033012808419004802201008a14, 0x3d01c817005c01e00d00387a15, 0x3f81dc05e07403901800500180080030aa16, 0x7a03901881d00c004401700a00340100070010ca17, 0x3e81dc0e001a00800106a18, 0x5602100f00604a19, 0x1881d80e806603000806a1a, 0x1fc0be04b003800405c02c01500780340100070010da1b, 0x2101f00b803c01a00c00387a1c, 0xba02f00580040e807203601a80d003c01800b005402601000410a1d, 0x7702f812c076074034011007003401700a004c0100060010fa1e, 0x7701f81f00dc06801700a003801a0090028ba1f, 0x20205c02900b805001c00900288a20, 0x17c0a204b018809403200f001800417007e03a01c80d004201d00e005c02600f00695a21, 0xbe04b02200e006802e01400980400100060010ca22, 0x1e80c404e025011806401e00900380040b8052023010808002800e00292a23, 0x1d603f01d80cc05e02b05f02e81640ae03f01c8ca24, 0xf4062027012806401e009003814809003801600a003801000600291a25, 0x3b81c40de07401a00880400120060028aa26, 0xbe05b028810c08202f015805401200703f01c80d806a03301880a403801800994a27, 0x32407602b01480240060ba05502889a28, 0x16a01900a801c07002e01300888a29, 0x7903880a40a404a02300700340120080028ba2a, 0x17409c01a00700105a2b, 0x14605f02d814408604101f80ec06602f015800414c07e03d01c80d806a02900e006002601000318a2c, 0x16a01900a801c0f006601c00988a2d, 0xb404201d00a804401a00700108a2e, 0x38806402600105a02b015007403901b00c806201c00d005802601100812a2f, 0x17e05f02281040c806001200808a30, 0x1880bc0e807203100886a31, 0x2500c800417007403901a00b404201d00e005c02a00f0068fa32, 0x4e03000800304a33, 0x7e02702200a004402000600108a34, 0x9c07001e00c00305a35, 0x3b80bc0fc03e00e00680240100060028aa36, 0x2f80bc07802c00e004802000c0050010aa37, 0x1e809419c0c805e02b815004e0240110aa38, 0x1d00e005802601200780240100060028aa39, 0x1880bc00e00500080486a3a, 0x5400e07e01f00785a3b, 0x3817808802e01600900440120060010aa3c, 0x1740fc03e01e00785a3d, 0xbe03b02600f807803201600a805002400e0018ca3e, 0x2e80bc04e03e01900a00380100070010aa3f, 0x37815409e0b605a00d06a40, 0x2e82d816806e03300d00380180070018aa41, 0x1f809c0a004c02200c06a42, 0xea071011801c0fc076032012807802a0130070ca43, 0x17c0aa04e023007003000e00400189a44, 0x15409e03201600a85a45, 0x5d029819806402c015009803800e0030000ba46, 0x1b40d205303500e806002a01300800300120070008da47, 0x2c415207803301885a48, 0xde06d00d81d00e406200a00088a49, 0xa605101e00d406603101807a4b, 0x1a80940f806a03300a86a4c, 0x1f80f407400d00505a4d, 0xfe06d011812008803001200408a4e, 0xfe06d01f808c09004401400908a4f, 0xfe06d01a808c09004401d00a004801e00d0038ca50, 0x1fc0be04901a804400600103d017008c03c01d00b005402400d00611a51, 0x605c026012007802c01400208a52, 0x2e81980c001c00300006a53, 0x17402206603000f807801e00700009a54, 0x3f817c0d005a01d00a004801a0040010aa55, 0xee300d80043a56, 0xa801c09804401600906a57, 0x76066029013009404601e00b005402800e0018ca58, 0x7203400f006803201600a07a59, 0x3981840fc01e00d00386a5a, 0x7e03b00b003801400700307a5b, 0x7702e814c09203c01900a07a5c, 0x3a808c0ec06c01e00b004c01c0070018aa5d, 0x3a81c40ba00d00381d80d8068032015007802c01500a004c01c00a00392a60, 0xb7054829c15803001600a87a61, 0x1c401207e03b017009403c01500980380100060010da62, 0x2840be04f020806400207e03c01b89a63, 0x1f80e405205a02100906a64, 0x7b030816c07802801200807a66, 0x9c03200700280f005402800e00389a67, 0x39014806402a01e00e00687a68, 0xb601e00900204a69, 0xb7053028007802601100807a6a, 0x5b01a80cc05e02506402b81500a402a0130ba6b, 0x6602f06f036017c0b805902b88a6c, 0x19e03501980bc1bc0be05a02c88a6d, 0x5a82ac1bc0d806702f86a6e, 0x5b828c15c03c01700a06a6f, 0x14e05f02a811c1bc0da06a02e88a70, 0x14604f05301d80cc03c01700988a71, 0xc205f02d813c08201e00d00388a72, 0x37c0fe06303080fc04a04402101009a73]
private def patchWords4_2 : List Nat := [0x4f05301d80dc06601700987a74, 0x1b603b01980a40b805202601208a75, 0x5b01d80d806601600986a77, 0xd5066829c07603305b01d80dc06601e00e005c02a0130088fa78, 0xce05f02381f00dc03e01c00b08a79, 0x27803c09803e01c00b06a7a, 0x5c81640a201900081f00ec0700320180aa7b, 0x59023010805402601100807a7c, 0xfe071033811c0b401e00d00408a7d, 0x7f038819c0ba04700f00407a7e, 0x1740b203b03f01c80a004201f009804402000f0040da7f, 0x17414003c01a00c005002601100809a80, 0x142013006802c00207203601a88a81, 0x77038819c0ba03b0058004078034013008804001c0080018fa82, 0x7602100c00304a83, 0xe003c01800600185a84, 0xbe05101c80bc04204c02500b005401c00d006002800e00300090a85, 0x3981bc0e806603000806a86, 0x5e828c0a2043005801406002c0150090aa87, 0x2600105a02880e807203101808a88, 0x51817c0a204301f00c06a89, 0xb502f814406a02700082c00b404e026010806002c012006802800e00300093a8a, 0x7f03901a806402c01500887a8b, 0x5e05402900f804401e00c00408a8c, 0x2d81f80e801e00d00506a8d, 0x16c02600700081f807801e00e00509a8f, 0x1fc0be04b02300f005802a00f00680280100070010da90, 0x2f812c0d406602600b005402801300780340100070010ea91, 0x25801c07802e01600780340100070010aa92, 0x2903501980c402a00f00407a93, 0x1be0c902e80fc04a02302c01108a94, 0xcc05e0e805902b815007203701a09a95, 0x1980840b404e00d00386a96, 0xda074039007803401400900088a97, 0x5f02580ac04001e00c00507a98, 0x12c0b801c00400005a9b, 0x8601c00700204a9c, 0x1ce05f02a814c08e0de06a03488a9d, 0xb805002500c005401e00c00508a9e]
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
private def patchWords5_0 : List Nat := [0xa801c200d, 0xa803c2014, 0x3810807002200700086017, 0x3d02700e805c01e00d0038701d, 0x17c09607000f00700340100060028901f, 0x9602e01400904053, 0x3f81840e40120060028605d, 0xe204703b00e003001000600108062, 0x1780f807801c00900406064, 0x28012808803c01500980340100060010a065, 0x1520ae03d01b80cc03a017009880fe, 0x1f40ba04d01600305103, 0x7e07c0370128058028013007002800c0050018c111, 0xda06100380384116, 0x6d03f01b803c01c00d00387121, 0x3b81f80dc01e00d00386129, 0xd206700e0040412b, 0x6903e00700300100050018712f, 0xfc07901f80f807203501a07141, 0xfb07503880e406a0330188714d, 0x7102880fc0f806e03300f005c02c01400700340120080028f164, 0x7e03700b003c01a00700307171, 0x1d00a80683177, 0x17c08a03c0150098518d, 0xf206b06903080b005202501088198, 0x4603000800304199, 0x66027008003041a3, 0x3381f80f801c009004061b2, 0x5d82a415c078037019861b3, 0x1e2015009804401207403901a081b5, 0x4701f8128058028006002871be, 0x3f817c07202f03b01d00a404a01d00d006402a0140088e22d, 0x3881b40a203c01d00b803801a0070010a27d, 0x1de03101780b40560b005602a8827e, 0xf606901300184283, 0xfe067030807002401000600288292, 0x27b2013007807003401400600288297, 0x1c058018005000852b6, 0x3c81ac0b600d00183480b004c0250108a2e6, 0x5a029013007003000a003000882f0, 0x5a01c00c005002400a003000882f4, 0x1c0a004a00e002852fb, 0x4040fa07901e80e405001c0090028930d, 0x5c02500700240100050018738b, 0x2580b416c0ac05502980ec06c0350198a3bd, 0x154096018007001053be, 0x2580b416c0ac05502980ec06c0350198a3ef, 0x2501e007803801400500187420, 0x1780a400e03c00900286421, 0x14c08e01a00800105422, 0x7f02f80f40e8072034016008803201600a0b44f, 0x101017801c0b801200500107458, 0xe406a01c0080028545f, 0x6881e40e206701f80cc05e02d05f02e01640ae0560298e460, 0xcc04205a02500b803400e00500109461, 0x6d80fc07603901980b417c0b805902b0a479, 0x1e601300880041c80b00520280848b, 0x1da03f01d80b41e807e03d01d0848c, 0xce04b01c80a40d405401600900400180050008c4a1, 0x19603f01c80bc0560be05c02b884b6, 0x13804401e03c01600a80300140050008a4c5, 0x4a01e00a803801a005000874ce, 0xfe07d01c81d80e805a01a00b003c01a0060028c4cf, 0x1c80ac1d80e405602a80f006c0350190a4e2, 0x2500f0054018005000864ea, 0xf302981441d80b605802b074ed, 0x10c058018005000854ef, 0x16006002800a003000864f4, 0x11c07001e00c00185500, 0x39407a02300a804c00a07e03e01d00e406a0340188d505, 0x380f803c01c00c00286509, 0xfe05f023810405606201e009803000a0030008c50e, 0x7d03b810c0d401a00500087518, 0x39014808c02a00d06902d01640a202e01600a80520260120f519, 0x2f812c05601e00c00506520, 0x440120a003801a00c00300140080952a, 0x440120ac03801b00d003001600a0954d, 0x4b035018805801800500087556, 0x1ec07a039011805402601100680140020f205801f80f807403901a80d006201f00c1556a, 0x2c40e206702580f407207403500d00580180050008d579, 0x15a0a102f810402600103f01f00e403e01d00d0c5b8, 0x2d016407e03a01c80d006201a00a095c9, 0xb505680540220b203f01f00e407003501a0b5e2, 0x2dc1620b405401d00e406e034019095ed, 0xbe04301e80e41e407e03e01e00e406a0340188c5f2, 0x39407a02b012804c00a07c03901a895fb, 0xcc0620ec06903401980b205802b0960b, 0xcc0420f405a02c81400740390180960c, 0x40407603902e00f05624, 0x2a41460b001f00c05657, 0x16201500980440e807203401888658, 0x16201500880240e806801a00a0866b, 0x18207f03c818419c0be05c02b88678, 0x1380941b00ce05c02b814c0580270110a680, 0x1fc0e202300380040e807201e00a804c0120060028d682, 0xa105902880f007203501887683, 0x7f03580ac0e806001400807684, 0x5b00a803400a0b005101e80e8064031018007403401800b0f685, 0x7f03b01d006802c01000307687, 0x3f01b803801a00c0038668e, 0x162015009804401207403901a0868f, 0x16e07d03d818c0c204b01e80e405e029011805400a0d205e02e01680b205102800e8072034015003c01c00d0061c690, 0x16a015006801416007803601a00c803001600a8c691, 0x3901481c00d806a01600607693, 0x1740aa03f01380e05694, 0x2c0120bc03e01a80d003c01500a09695, 0x1ba07d03c81b40ca058026011086a6, 0xb301e80e402601100280041e00e405801f80f807803901b00d4068018008136aa, 0x3640f206100c80541e80e8070032096ab, 0x7103901b007003201600a076ac, 0x2d01640b003a01c80d006201f00c096ae, 0x2582c015803001600a866af, 0x1c80840e406c035016809c02c00d0038a6b0, 0xfe07403000d0050026011008086b1, 0xf207102f811c030010006001086b2, 0x49782b414e0a3499007066b5, 0x1980941980c805902b015004c0240110a6b6, 0x1f80e4056048022010066b7, 0x17201900a80040e806001a008086b8, 0x7b033816c09c01c007001876b9]
private def patchWords5_1 : List Nat := [0x3f011815009004402000a804001c0050018b6ba, 0x7202903b016806801a00a004086bb, 0xe406c03501a006402c00f006086c3, 0xb705982c4170078037019076c7, 0x19815009004402000a004001c0050018a6d4, 0x17407203103e01b80d006002500f096d5, 0x7f03b81ac0ba03900380d076d6, 0x174072029025004056d7, 0x16807a03b01d00d003a01a00a086d8, 0x3903e01a00c005e01e00a076d9, 0x1540a2038017009856da, 0x1900082d814c038013008076db, 0x3f81dc0ba03d01c81a80d006001f00a0a6dc, 0xdf81dc07a01b00a81f00d006001d0078a6dd, 0x1fc0ee05f02e815405e06a03400f806802800d0018d6de, 0xfe05d02a80bc0f806a01f00d005001a0080018c6df, 0x7f02f817402a07c03501600340180030008b6e0, 0x4c02200305601e00e407003601a00c403001600a0d6e1, 0x56805402600d002800c00207203501900c406001a0080e6e2, 0x1e81a80c405a02100e80340180050008a6e3, 0x3b819c0be055023810c07a013008802400a07e03e01e00e406c03501a00c405a01f00c00500220100019a6e4, 0x1fc0ee05f03601a007c01e00e006801c00c0040010d731, 0xbe04b01e00a003801a0070010874e, 0x3040fa06302d80cc06200d00580040a004c0250108d760, 0x31801c0f406400700106789, 0xd906581f40f205b0690170778d, 0xfa079031816c01a00306901700b004c0250108c78f, 0x3f81e40d605900c801c00607a03b017009401c00d0050e797, 0x1e40b206a02e012803801a0080028979c, 0x6980cc04a021004800c0900440210100a7a2, 0xa8048021010006802000f004087dc, 0x2d834819404c02501086810, 0xc406001400900440210100781b, 0x5102781b00c8030016006803000e0040010b829, 0x3f81940b205103600c806002c015006803000e0030010e82e, 0xe2059028813c0c80180070010885a, 0x28403200f00080f807002e0130090988a, 0x2f814409e04d00a804401606401f00e806803001600a803801a00c003928a5, 0xb500a804401607c038018007403001600a8b8ca, 0x7a02507803801780b0052028088cf, 0x3140e606501e80941900bc05902a098d0, 0x32814409e03d014808c02207603601600600180070010e8d1, 0x7a03908100e805c01e00d003888e5, 0x152019004801c006078033018888ee, 0x1680a203b01d0074034019008888fe, 0x7e02702200e806402800d00108903, 0x80816c05001c00900286909, 0x10101e80880340100070010790a, 0x7703880f406a031031013805c02200e006802000e0050010f919, 0x3f80c404e0740390088691f, 0x2f810808003401300880400100060010a920, 0x2600105a02a00e807203401808921, 0x14c07603701980c402e01300888923, 0xe406a00700e0028592b, 0x3d81e40e203c01400806949, 0x1740a803a01a00885990, 0x7e02d06c034817c0b805902b08998, 0xfe05f02182d00e803e01a008889a8, 0xbc04205201e00a8044018008003099c1, 0x7202106303080b0046021010089c4, 0x1e40e204b018811008002e01200880400100060010d9cc, 0x5f02300f0054026011008079d0, 0xf406a03a01c0098024010006002899d3, 0xc802419c0c402c01380980480220100a9db, 0x510210100068026011008079e1, 0x7f03881e007002e013009004401c0090028b9e3, 0x7f00380040ec02e01600a801c00c0050010b9e5, 0x3a407602b014802400607a035018899e6, 0x5c82ac096031017009069eb, 0x6f81fc0c606101a80940a80440210100aa0b]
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
private def patchWords6_0 : List Nat := [0x2d402a00505901e00e006c03200f80680320140068d010, 0x1903f00d004001c00800387016, 0x3a80e401e06c01e00c005802a0130070a021, 0x7501a809c3023, 0x3a80d404e01d03300186025, 0xe806c2026, 0x1d40ce03001600905056, 0x6d02681a80cc01e00500187083, 0xfe04b01380640120b405900f805c01a0080038c0fb, 0x7f03b809c0b804801e00800380140080038b110, 0x2b414a06105502880e806a0330188911a, 0x8080f40e807203100a80380100070028a121, 0x7901e80d4062029037009003801a0070028b134, 0xd400e06e03500f805c02600d00389136, 0x2a40fe06302f812c1540a6037019807c02e00d0038d140, 0x1500682e016c07601c00d005801a0080028b145, 0x2f812c0a403401900b005001c0070018a14f, 0x3a06a01400184171, 0xe2007035017009c03e01400900380100070028c18c, 0x3a06a00500184197, 0x3a00b003000841a0, 0xbe04700a81d007c03801700a081a5, 0x40407a03900d005051b1, 0xba04f03f00d0038018008003881c2, 0x5f02380540c003e01700b005002600d0040b1f6, 0xea06d01a80b0420e, 0x7b03380740fc0280130018722b, 0xfe06d01e80d406002c01200408241, 0xfc07000e0040425c, 0x1fc0be05d02c813c03201100081f00ec070036019007c03801700b004c0240110081527f, 0x3f00381b80d002e013009003801a0070020b281, 0x1dc07e00703f013803801000700289284, 0x2d40be04700c80540e406c03500f807002e0130088d285, 0x2101e00a003801200700207286, 0xfe05f02280f807002c013009004401c00a004802000e00400010293, 0xfc07a07e01a00a8038018008003892a9, 0x1d406a07e016007052af, 0xbe04501a80c40d405c01f00e0058026012008803801a007002902b8, 0x3a81bc0d803001600a862cb, 0x5607e01a0080038018008003882d6, 0x7f02e00b005002401000700300100070018b2df, 0x2b0138074006028005001872e9, 0x3e01a005032fe, 0xfe045010817009003a01600a004801c00c0050c30f, 0x3f80fc04600703701a007802e013009003801a0090038e31f, 0x17201900a802400207403401808320, 0x1d40720350160070532b, 0x1fc0fa06501d802400e00501e00b805802a014009804801a0090039133d, 0xb404201e00d00385351, 0x4b011807403202c01500a00480100050008b35d, 0x7f03e81d40ce06c01e00c005802600e0018b35e, 0x7f0088170074028012008003801800a0018b39b, 0xa601900a82f807c03801a00c883f4, 0x1580a407802600e001863f5, 0xfe07d036819400e00500d00388415, 0x1a402200903f01f00e006a030016809003c014009004001c00d00291464, 0x1d2039014809c0460780330188846a, 0x17207f02f811c04e03e00d0040846e, 0x6a02f010801c1e807a03c01b00d406603201880b405402100f006002c01400914474, 0xe0816809403a0150028647a, 0xe805c01a009804001c00a0038848c, 0xaf05681f40c204f01a809c01a009003801414c06e03601a007802e014003934cb, 0x3c81640fc07c01e00a805001c00d0028a4ce, 0x34c0e6061009804400a050022010094d3, 0x1d406a03103e01e005c02c00e003894dc, 0x14e00d004801c0d806801600a084eb, 0x58027011807c034018003874ed, 0x7f02f81b80b804a017009803800e0050018b501, 0x3f00d004001c0080038650a, 0x3f81b407003201800b005402400c0018a51a, 0xd605f02580f8451f, 0xfc03e01a00c803801a00800388521, 0x5302881240ec03c01a00c806002c0140040b523, 0xce07601800b005002400f00508525, 0x502e014809404600e0028755d, 0x1fc07202b00e80a004c02201000609562, 0x16e069029812404e07601e00c805802800f0050c56d, 0x1dc03a00b02300b80580280130018958f, 0x15a0b203e01c8078034019008885b1, 0xe407c02e00d003855b9, 0x1c80a40f406a00d002865ba, 0x6580e4056025006800c0b004c0220108a5bd, 0xd205f02481d80b404401800b004801e00a0038c5da, 0xfc05a0f205f02c815807e03901b095dc, 0xb503a81cc0e205f02580bc02a07601f00d006402800d0040f5de, 0x1980c407801c007001865fe, 0xb5013809400a0b203c01b00c80220080030b600, 0xfe07702e80fc03200b01e00980380140090038c607, 0x7c1619, 0xfe06901e80d405e05201900208626, 0xfe06d03480fc08802c01500908633, 0x1d40e205f02480e408803001600900340140090008d636, 0x258064078028012008003c01c0070020a637, 0x1d40e2039017809c00e00500081100780300160090d638, 0x17c052025003811807802601000789639, 0x1fc03a07c037019807002e0160098963b, 0x1dc03a07e0350018563e, 0x1dd4b7201b00c81f004c01c00400189646, 0x17809c02e00f00385647, 0x6981cc0e206101e80940b80500220100a665, 0x19603901780ac04a05802701108667, 0x3740fa06301e80e404a05802201089668, 0x6202706e03281780b005502988669, 0x3e81dc0d403a0150088666d, 0x3a07e03b00604671, 0x3f81d805802600600186677, 0x1dc03a06a00c00185679, 0x1fc0ee03900e80a004c0220100060967a, 0x2780cc06207401e00d004001c00d0038a67b, 0xc405e0740390188567e, 0x13404200b00282a014c06c03501980c405c024010007803001600a805002400e00415696, 0x7e03d013813006002c0140090869b, 0x5d01e80e40220b405902a00f407603601680a803400d0010f6a2, 0x1c0b802400e004001c00a002000896a8, 0x3d01a804c0020c802e01500a404e0240100b6a9, 0x1dc607f00a80440cc0600240110074034014009004402000e001906ab, 0x3b80e403a06a015001866b0, 0x3900e80f836b3, 0x5f03b01d00d806802200d00580280120080b6b4, 0x12404e01d00c802c054028004001896bf]
private def patchWords6_1 : List Nat := [0x1fc0fa07701f80a404201d03500e00540260040000d6c1, 0x12c05601d014009056c2, 0x3a019008803446c4, 0x20203900e81f8058024011003086c5, 0x2c00a0b003301880c003e01e00e806002c0150090d6c6, 0x1d80e403203000e000066c8, 0x1aa03901a80bc04e058027011886c9, 0x1901e00c005002000e000076ca, 0x2d4162078037019856cb, 0xfe077034813405e02103601680a404802000f006002c014009106cc, 0x7b03b819c0be04702180f405e02d009804401200503f01f00e406a034018807c030014001976e4, 0x14605f021805402203e01a00c086e5, 0x5f02082d816003e018008076e6, 0x1903501980c4060003000876e7, 0x7202700e80d0050022010003086eb, 0xfe07700e806401600303501900c403801900b0054026012008906f1, 0x7f03381a806403001600a876f2, 0x7a03900e806046f4, 0x3b807403200b00181e80d806a03301900c403e01c00c806002c015009926f5, 0x2f811c058028006002066f6, 0x3380ac05201d005001866f9, 0x5d02380d403a01100081f80f00760390098b6fa, 0x2d011807436fb, 0x7f03380fc054026011008076fc, 0x14201900980040fc07803901b086fd, 0x2d00e80f836fe, 0x17c0aa04703e00f8068032010007803800e0050018d708, 0xc40b805202400f005001c00700189714, 0xb405101e00e406a03100e80680280110080b715, 0xfa07b02f811c07c01e00c00188717, 0x2f812c06602f01380a0671b, 0xfa07700a811803c01c00c0018871c, 0xbf0218104078026011008003801a0070018b72e, 0x5202700e8064473f, 0x3f804401e05c01d00a004801c00a0018a752, 0x5e02b07803b015c0a803b01c00dc06c03501a0c76d, 0x7400e0380160078576f, 0xc802407803001500706773, 0x3681f80dc01e00d00386774, 0x7f02f817409a04900580240f807603601a807802c01500a0f783, 0xbc04607603801b05793, 0xe803c279d, 0x3c01b0070032016009067a0, 0xf206b02c80440f805a02100f005001c00d0028c7a9, 0x7d03b813c0f401a007001077b5, 0xfc07a03900882d01640a803d01d80a803400d0010d7b6, 0x1f80a407801c005001867d7, 0x1fc0be04501e00b005002401100809838, 0x3e81d40ba06c01e00c005802600e0018a843, 0x2e814407e02b01180040d806801e00c00500240100040e84b, 0x3881740a204f02682a00d803c01800b805802800e0038e84d, 0xf205903f012803801a00800288851, 0x5d49802f817003e01c00707866, 0x79037819c09e03f01e80e406602505a01e80ec07402a00d0f868, 0x1fc07202f01380840f407002600e806001e00d0038d870, 0x17c08a03101e00a85873, 0x166013008801400207003201808880, 0x7f02f81f00cc05a01d00a803801a0050018b881, 0x3f81dc07e02901e00800380140080038a882, 0xb404c01900b005401a00700108885, 0x3f81b40be04b01780540b402a00d0028a887, 0x1b603d01d80a40420bc05402808888, 0x1fc0fa079029812c04e01503b01b0068032015008803c01a0080029188f, 0x51021802c00e00500082800d406603201880c00300120080f892, 0x3981540a605001e00dc06a03301809894, 0x5f025811c17006603100f807003201600a0b895, 0x3f810407e02701e00d00500240110080a89c, 0x2c81540a605101a80c401a008002898a0, 0x1e05c02500d004001c008001888a2, 0x1fc0be02d01e00a004801c00a003898a8, 0xec04e0ea05d02a814c07a035019898b2, 0x2207402e00d004001c00a003888bd, 0x16a01900a803400a078036019088be, 0xb405900f8068032014008878cb, 0x1fc09c03801700b004c02400e005001c0080030000d8d5, 0xb505c02900f006e036019078de, 0xc607603700b003c01a007003088e9, 0xba04d00580240f806c03501a007802c01500a0c8eb, 0x5681940a204f02480d401a0aa03d01b00d406601e00e806002c0140080038010007001968ee, 0x1fc0be01500880140d406202e013898ef, 0x1680540ec074030006868f0, 0x2982e00cc06203000f807003201600a0a8f2, 0x7702f80440e8072035013807803201600a803801a00a0038f8f7, 0x28012803801a008002868fb, 0xd406202500a80705902, 0x5401203e01d00b85905, 0x17201900a802400203401400808907, 0x2e40fe053025809c02a07403600f807003401700a0d90e, 0xee05f02380440e806a02700f006402c015009803801a00a00390912, 0x3a819c0d403001600a86913, 0x3e81d40d80380160090691e, 0x7701e80d40f006c01900b0791f, 0x9c01e00301800b05922, 0x3f81d00b8034013007003401800a0018a923, 0x20203d01700a803c01a00700288924, 0x1fc07e02700c81980c406002601280580240030008d926, 0x12402a07603a01b00d003401600a0992d, 0x3c81d40d803001600a86931, 0x15a00d00380040f80660310180893e, 0x1fc0d203f01480a85942, 0x6d00e81f83947, 0x19025011808404000300087948, 0x3e819c0be03d01681f80540220100050a950, 0x3801b006002c01500906957, 0xea06f02780d406207c01700b004801c0070018c95c, 0x2481b00580280060020695d, 0x3f81b406a07c03701980780300160098a961, 0x19203b01880ac05205a02801288963, 0x5300e806417c03e01c00c87964, 0xc501f808c02601100183601a40be05e02d81600580290108f966, 0x1a601300880140020b005202808967, 0x2e01000780280130080696e, 0x3200b00381f00e406800f00708976, 0x2480d405601100183681940540280128a979, 0xc506803001780b60580280797d, 0x31407e02106802f81780b605802809985, 0x3881bc09e00700e00286987, 0x3680a438406a03300a803c01a0050018a988, 0x5a806402a00501c00b80580260120088a98b, 0xcb05c81bc0be05d02c813c06a02b00c80440020c803e01c00d402601200893992]
private def patchWords6_2 : List Nat := [0x2600106a03200a805202401008995, 0x2e40fe06f02f81740b204f01e80ec06a02b010806402601100180041b40c803e01c00d4054024009804802200e0069d997, 0x145a03b01080640020dc06802f01600a000e0068c99b, 0x59817c09a0de06b03401600a403d01c00d80640160090e9a7, 0xab05281741bc0d606802c015007c03901a0b9a9, 0x3f817c08403c01d00b00500240110080a9af, 0xe817829b3, 0x6f03080c403200703e01a005802400e0040b9b5, 0x1fc0d206601d00c0054018003000899b7, 0xf405a05c00f005059b9, 0x13007801c05801c008002879ba, 0x5f02700c005802801200800380180070018b9bb, 0x1d40e207e03400b005002400e003899bc, 0x18a03d015809418c0bc055029889c3, 0x1bc0c201900483100b005002701300900440210100d9c9, 0x3200b01a008049ca, 0x16809c03c01d00d006002a00d00600280100070018d9d5, 0x62011007817009004601d00a004801c00a0018c9d8, 0x2d414e03f01d80cc05e02d009801417c0b205201f80e406c03501a119d9, 0x49782d415a0a1499007069db, 0x5f02e801c0f006c03501980c404801e00c005c02c0140090f9df, 0x54022078037019859e0, 0xfe06d02f814809003801900b00540140040000c9ec, 0xd206c01c00c806002c015009089ee, 0x9803801900c005802a014009089f0, 0x46017009801c00a003000879f3, 0x2840be04100c804c00207e03c01c899f8, 0x8081ec0ce05f02380a403a00103f00f00680260110080e9fb, 0x1fc0be02d0140098048022010005099fc, 0x1fc0ce02f01180840d402c01500a099fe, 0x5f02e813c09a049011807407802c0080030ba06]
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
private def patchWords7_0 : List Nat := [0x7f01300183004, 0x17c01e02c01300185006, 0xd80042007, 0xe8018200a, 0x17c07802c01300185020, 0x1d404c01000700185021, 0x20a01102f00f807403401300188025, 0xc802c0f806803000706026, 0x1b40ce07e00d005050ed, 0x15600f00580240dc06801700a080f8, 0xfe06303083701a40be05e02c81540440210100c0fc, 0x2b80f406e034019807402e014009890fe, 0x1ec0ce03901083281840ba05502880b00460210100d106, 0xad03b819c0ba03f01c809404600f00580241740b605a02880e406c03501a00c8062030013809804a023011008403a01400700340140080032310e, 0xac01e03e01e00185111, 0x19c0be047010803c0fc05c01e00d005802800e0040d11d, 0x3b817c05802600a00186122, 0x2d811c07202f014808c02a01300680140020b805b02d01640ae05602a014c07a03a01b80d00640310181a124, 0x1e80d41e407e03e01d00e406a0340188a126, 0x2dc02600505502800e406a03101100800240110080d12a, 0x1f40ee05f02380c4046021007802c00607e03301900b803c01d00d005802801300715132, 0x16605d009804400203c01800808135, 0xab05081740ec07403400f807803401800a0b138, 0x1960ad03b81d40d603f01082d81680a00330188c13b, 0x15e07d03b81d40d605f02a813c08e03f01980c404602100580241880a203401980b804a02100b005001c0080001c13e, 0x1d40ce05d01e80c40fc03a01a009803801a00a0038d141, 0x3b81bc0cc02a01300886143, 0x17c08e01905c01e00d806201c00b80580260110070d144, 0x2a80f806c035018807802c01500889147, 0x2e414e019009802400a0e803d01d00e406c03401900c402c01200891149, 0xf307d03901740b00570290714b, 0x1780840e406c03500b0614c, 0x3f819c07e0290130080614d, 0xf407203400d0050515a, 0x2f817409a00b032012807c03a01a00c005802a00e0068e15f, 0x10805401603e01700386168, 0x1900a80f00680260070018716c, 0x15e07f03b81d40d605f027811c06603101182880cc06203001700b404201d00d00380140080001816f, 0x3b81bc05e02103600b06170, 0x19607f03a81ac1ac0be05b02d08171, 0x6180cc04a00d004800c0a404c0240110a177, 0x14600d004800c0d806801600a08179, 0x2bc0fe07d03b81d40d605f027811c072033012808c04200b004800c1540a203301800b804402100700280100060001d183, 0x9e047055028807402a01300888188, 0x30c07e023007800c1fc0ee05f02b89191, 0x3f81dc0ea07302e800c00207a03801b00c804a02300f8068032014008804001a00700196196, 0xee02f01081f80d802c00d00388197, 0xea01b03b01b007002c01300188198, 0x1b00780703199, 0x7702d813c0c801a0070010719b, 0x3f81dc0be02c014009004001c0090028a1a0, 0x1de00f005800c1540a2035018881a8, 0x2f415a07a03a018851b1, 0x5d0230068030014003000871ba, 0x75037813c068032014008871bd, 0x1a409207e03b013808c018007001891be, 0x3d01d80d402600500083a01500a003d01d00e406c03401900c4032012008931c3, 0x7f02f817405e011034019007403401800b005401a0070010f1f4, 0x3b81c409e0110320118074030015006803000e0030010e1f6, 0x1f603d01d80a404207c034018081fa, 0x7f03b817c0d003801900c005802a0140090b203, 0x7702e80540cc01a00700187214, 0x3f81dc0ea05f00a80440d406601a00a004001a0070018e218, 0x5f01680a408c03e01300800340180070018b225, 0x4601700a804c00e00500187226, 0x1580a41d80e405602a81500a403601a8a227, 0x580141740a203d01a80c806201d00a8a22b, 0x6c03207c01300185234, 0x56817401a00101e00d00500260110080a258, 0x1d40ce05d00d804409c03a01a00a804c0220070018d264, 0x7a03900d0050427a, 0x2f80540b404e01e00a804c01a0070018a27f, 0x7f03b81ac0ba00e00400187285, 0x7a039018808c03607c03b01b00c802c0130018c288, 0xee05f00a80f00540260070018828b, 0x7e03d01c80c404601b006802c00a07203601a80c802c0130019028d, 0x5f00a813807802a01400980340180070018b28e, 0xf206902e816406802800a0020829d, 0x7503580f402a07603601a007c02e0140070b2a6, 0x77037817c07402a011006803000e0030010b2b1, 0x240060e40540290144068032018892b3, 0x17409600d00082c00f807203500e806002c0150080d2b9, 0xf206f02f812c0e804401d00d006002a011006803000e003001102c6, 0xe606702c0108070032013008882cd, 0x55813c09a01900580140f006e0360190a2d0, 0x17c0b805002600f006002c015008092d1, 0x2c0120b203901a80d003201500a092d2, 0x3b81d40d006601900b00500180070018a2db, 0x15605f02580c407c038017009082e8, 0x7f01f80b4050026012005072e9, 0x5e01800b005401a00a003872f5, 0x38201b01300184301, 0x15a04900a80340020340140080832a, 0x5800418c0c2053028814004a0230108a330, 0xee015033017008c01800700188337, 0x8e03900781700b404001d00b00380100060000c357, 0x1f80ac0d006403000a0635c, 0x1a00306903280a404c0250108835d, 0xfe06702f80640b804a01c00b00480140030000c35e, 0x5c81ec0be04701e80ec06a02b0148064026009002800415407e03e01d00e406a03401880b805402701000700260120081e36d, 0x10e18710018338c, 0x340060aa03601a80c402c015008893a8, 0x3f800c0d806802f00f807803401900b005001a0070018e3c9, 0xc804c02200d002800c00207e03c01d00e406c03501a00c403001200812451, 0xe505080a4046015009803400a00105c02d01640ac05502880e80680310181345b, 0x15605f025806402203e01c00c08468, 0x16e0ad01e80a4046015006801415407803a01c80d806a03401900c405a02100e806001a00c0029846c, 0x7f03b817409e00e00400187473, 0x3200b05902880f00720350188847e, 0x1fc0da05d003000054a0, 0x438c032014007002054d5, 0x610320188034018002000874e1, 0x17c0b803c01900a803800e004001894e3, 0x2b40be05d026804c07c03c01900c094ee, 0x7f03b81cc0ba00e004001874f3, 0x1740b204901f80e4042013008800417c0bc05001f00ec070034018114f7, 0x34c06602f014808c02600500081380900440210100d4f8, 0x4f01880bc07802a00700187507, 0xfe07702f817405e01103501a007c03c01a00a004001a0050019050c, 0x1fc0ee06f02f805400607a03501900b803401900a004401a0070019150e]
private def patchWords7_1 : List Nat := [0x3cc06602500980440020b00520280952a, 0x16e0b105681fc0ce063030817c09603d01c80bc05202305a02800dc03e01a00b00340180050019855d, 0x61037019003401800700107574, 0x8604600700184584, 0x7702f814402a011035019809c03a01800a80340180030010f58f, 0xb005500f007403001600a87598, 0x77027819803400e003001075a8, 0xbe04e01700a004c00e004001885be, 0xb205601e00e406c03501a075bf, 0x15408c03c01800b0054018007001895c8, 0x2c414e07403901a055e1, 0x7f03b81ac0f401a007001075f4, 0x16207d03c816c06602f014808c02a013008803400a00103d01d00c005c02a013809804a024011008403a01a0081c62b, 0xab05082b00f00760360190763e, 0x4c00a0ac03901b00c80320160090964c, 0x15a01500680040e806001a00808651, 0x5b00a803400a0b005601e80e806e03401900c406001f00e806803001600a9365a, 0x5e81e40e205d03b01b00700300160090a65c, 0xc802c0d806803000e005802400e0050a65f, 0x3f81dc0ba03201600a801c0080030000a661, 0xb705502880f407203501887662, 0xde06e02f81780b205802b87663, 0x3f81dc0be03201600a801c0080030000a664, 0x2dc0f200d001800415407203601a80c80620160090d679, 0x16601300880141400300120080867a, 0x1fc0f204f01e80d405205a022010807002400e006802000e00500011688, 0x5c82dc1500a203d01d00e406a0340188a689, 0x7f031818402600506e02f81780b205802b81540440210100f690, 0x5f02680640220b603b01b007c03801800b0b6a3, 0x1be07f035819c0c604a023010886a4, 0x13c08c02a013008856c1]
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
private def patchWords8_0 : List Nat := [0x1300182004, 0xbe01900700184006, 0xce05f02e80ec0d002c00700188010, 0xd801c2019, 0x2f817406a02c0070018601e, 0x2f817405802a00700186020, 0x2f812c0a801400400006021, 0x4c02200b00282f01600a003e01c80d40300120080d025, 0x18e03501980a404e05402901208026, 0xc81f00d406603000186045, 0x2600b002800414407403901a80d0066031018006002c0150091007f, 0x3b81740cc00e00500186082, 0xee05f02e80ec0d002c00700188092, 0x5802b006002c015009060cc, 0x3f817402a07c03b01b00d006601800b00500180070018e0e8, 0x1f80e406801a00c805802800e003890e9, 0x7702e80540cc018007001870eb, 0x3b81cc0ba07e00e003860f2, 0x1dc0d605d011802c0b405802300e80700280130070034014008003910f4, 0x7102881a00b404401d00b80500240070020b0f7, 0x2f817406a01902100f006002e01600a004801c0070028e0f9, 0x7303f01d80d003c01a00a004001c00c0038b0fb, 0x3d01d80603103, 0xa6b00002112, 0xbe07603a01700280080030000811a, 0x1fc0ce03d01a80a05121, 0x1dc0ba06a03300f006402a00700189122, 0x3b817c0ba07e03400e80580280070018a123, 0xea07e01800b005401c00c00388126, 0x1cc02a07c03400f807402e00e00389127, 0x3f81c40d207600c00186128, 0x17408c03a01a00a80440180070018912a, 0x96d0008212f, 0x1d40ce07e03400b005002400e00389133, 0xba03f013805401603a00c0038813a, 0xd803416003e01d00d006002c0150090a13c, 0x2f812402a07603a01b007c03401600a0a140, 0x5c82ac0e806801a00a06141, 0xf605f027006803000e00300108144, 0x4f02400d006402c01500a07145, 0x1de03501980bc1d007403901a08149, 0xf807402e00d0038514e, 0x1f80f406e00d00385155, 0x6c02a01c00c0010515f, 0x4f03f00f807401c00d00387168, 0x5b903b806c03207c03a0020716c, 0x1fc0ee06702f8174074034016008002000e0050018d170, 0x3f00f807803a00e00686176, 0xe1050803401600107902c87193, 0x51029013007003201600a07196, 0x4c02200e006002c01400907197, 0x1780b405400d00505198, 0x1e40a204f00181d80cc03c01d00c005c0280070018d19c, 0x1e40ea01c0080028519e, 0x2f81700800080030000619f, 0x3f81ac0be076033016807402a0050018a1a1, 0x1540a203c01800b0054018007001891a4, 0x5a815409603901880bc05a02b01380941b80bc02c0130088034014008921a5, 0xad05502880f406a033018871a9, 0x5d00a80e8048018007001071ae, 0x17c09a05c003000051b2, 0x3601900582c814407803a01c80c403a01800a8c1b5, 0xfc07603a005041b8, 0xb102e814409a049009804407803201600a0b1b9, 0x771006021bb, 0x162015008800c164034019008881c0, 0x3e01c006031c1, 0x7a03e00c005041c2, 0x16e07f02f810c1540a6035019881c3, 0x2ec16e0ab02e813407803201600a091c7, 0x1780b405000d004051cb, 0x1780b004e00c003851cd, 0x5602101e003841d8, 0x29ae019005801c03801a00a000881d9, 0x7702e812407802800e002071da, 0x1f80f403e01d006851db, 0x18a07f03e81cc0ca0be05e02c881dc, 0x17008c00e005001851e4, 0xb703881bc0ba035009804415806c03501a00740300160090f1e9, 0x2e8338188058027012061ef, 0xf206a03300e805401a005001881f2, 0x28811c068032014008861f3, 0x1f80f407400d005051f4, 0x2a00d05b01d80e806c01a00b081f5, 0x5d0288068030014003000871fa, 0x2db01f821fc, 0x1e6033017809c15c0a60370198820b, 0x16e07f03e81c40c205d028813405202700d806402200305602a00ec06e03600f807002e0160091820f, 0x1f80f806e00e00385214, 0x2ac1520b401f00d05215, 0x1f80f006e00c00385217, 0x7e03b00f8321e, 0xb705902b00e406c03501a07224, 0xcf06e03181780aa05302807225, 0x3740fa07903280f404605802201089226, 0xa404e0ee05702a014c06e03401989227, 0x16201500980440e807201a00c88234, 0x2f81740ec03a01c00d002800e0040018a236, 0x1f80e801a00a0048523e, 0xfc07803b00604252, 0x1f80f807200e00485255, 0x19200900183100b405802201088257, 0x32011005801415806c03500e006002c0150090c258, 0x3f817c0ec07402200d00580280120080a264, 0x1ba07d03c818c1880580220108827f, 0x1f80f007200c00485280, 0x13008803801600a004801c00800289283, 0x9ec00402288, 0x10e000e0040328a, 0x3e0180040328b, 0x1180f807401a0080038628d, 0x11404a03e01e00a8528e, 0xba03101d00a805002400d0028828f, 0xdf00f82290, 0x7a05c00c00504291, 0x5e82d40ba07603600b06298, 0xf807803200e0048529c, 0x6c02a0180070010529d, 0x17809c03e017003852a3, 0x1700a4048009002052a6]
private def patchWords8_1 : List Nat := [0x9ee806422a9, 0x5681f409600b00283581940c6060029814407a03501980c803a015009122b0, 0xca05f02280f842b1, 0x49702f822b2, 0x7e03b0068030014009004072b9, 0xb404603c00e003852c0, 0xfe07701e00a804c02201000700340140080038c2c6, 0x2f0168034014008003862d0, 0x29013804032d5, 0x3b80840b803c01900b00440140090038a2d8, 0x2b012805032da, 0x5603e00c005042dc, 0xfe06702e00f0054026010007082e3, 0xac04203c00d004852e8, 0x6702f811c0f401a00a004072ed, 0x29011804032ee, 0x2b014806032ef, 0x3d02f006832f0, 0x1fc0ee03d0118068028012008002892f4, 0x2d013805032fa, 0x27b6038016003042fc, 0x27012805032fd, 0x7903a817c08e07601e00e005c02a0130040b2ff, 0x7e03e006802801200800387301, 0x1f00f007403800e0068631c, 0x3f81e40d405a01e00e805401c00d0028a320, 0xfe06d01981d80b403c01c00a804c01c00d0028c326, 0x1e80c005401a00800286328, 0xcc04e0140080030532c, 0x5c01e00a804c01200700207335, 0x1d40da07e00e00385359, 0x7f02e80f406802c00d00500240100060028b35a, 0x1dc0ba07e0090038535b, 0x1f80ec03c01800a803401800a0048935c, 0xfe05d02a81e00ec0380160050835e, 0x57813c09a07603600b0635f, 0xaa03f01e81f803401400900388360, 0x20a07503981740aa02f03b01b00d403a0160050c361, 0x3f80f006802801200800380140070020a362, 0x9c0fc03c01a006802801200800289363, 0x3f81dc0d205d01e80bc00206c03500d005801a00a0048e364, 0xbc02e00d0038436d, 0xba07e01f00f04370, 0x1f807c03a00d0048538b, 0x19008803c338c, 0x1c80a403801a00800286392, 0x4f7406200f01f00685393, 0x2f81340ec03e016003063a3, 0x4e03800c003043a8, 0x6702f816c08e01a00a004073b5, 0xad02f817409a01b006807073bb, 0x1d006801c33c1, 0x6102f816c09e04100d003873c3, 0x2780f8078030009000863c4, 0x7701e00a804c012007002073c7, 0xee03c0150098038012007002083ca]
private def patchWords8 : List Nat := patchWords8_0 ++ patchWords8_1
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
private def patchWords9_0 : List Nat := [0x181002, 0x441004, 0x541006, 0x6c1007, 0x4f601008, 0x5f00c8038300a, 0x3b81bc0f801c0090028600b, 0xbe0350160038400d, 0xd40fc0760160070500f, 0xfe07701f80f005402601100808010, 0x1f80ec03c00c00385011, 0xee03f01480f005c02c00e00388012, 0x1dc0ba07e00c00385013, 0x5f01a80340e402a00e00387014, 0xbe05d01a80384015, 0xd40fc02c00e00485016, 0xaa03b02100e004401200400088018, 0x1dc0be03501500385019, 0x1e80d005c02c0070020601b, 0x7f03b81840ba00d00580f007002e01600a805002600c0038f01c, 0x1e813807402e00d0038601d, 0x1fc0f806a01e00c806002c0150098901e, 0xbe04b03800700340100060028801f, 0xee03c01800b805001c00c00388020, 0x3301280340060d802c01480980460220108b022, 0x2f80d406202a00e00386023, 0x1fc07e03501680ac5024, 0x1aa03501880b404a05002601108025, 0x6102381d807001800600107026, 0x5f01a803407002a00e00387030, 0x17414c07603300f005c02a01400989032, 0x10103b80f005c01c00700287036, 0x1840ba02103b01a009c03c01c00b805001c00c0038d037, 0xfe03f01680ac403c, 0x7703e00f006002e00e0038703d, 0x7f02e81d80c003c01800b00540280130080b03f, 0xfe05f032011005802801200808040, 0xfe05f02e802c14c076030011007803801700b005402801300390052, 0xa00102a01084055, 0x5d00181d809c03c01c00c805c01c00c0038b056, 0x18a03501980941840540290108805f, 0xb702e813c15003c01700a0707a, 0x2f81040ec07400a0000607f, 0x5f02d809404200b00181700a404c025012008804202000f005402600e00013082, 0x7702f817404e07401e00c005802a0100038b083, 0xd3019809419005c024011008003c0140098b091, 0x2e801400205202100606092, 0x1fc0c205d01781f00d003c01800b00540280130038d09b, 0x1fc0ee07102f80bc04e021036016807803001600a8d09f, 0x17407e027000810807002e00c003890ae, 0x5d03b01b00d403c01800b00540280130080b0b0, 0x10301d817009404601e00a870b2, 0x1fc0ee06102f80bc0b803c01600a805002600e0038d0b8, 0xfe077028811c01206c033018007803001600a8050026010003900be, 0x3f817c0ec05c01e00a80500260100070a0bf, 0x3f817c0d003a01600a004802000d0010a0c7, 0xd8062016009c04c022010870fc, 0x1dc0fc06e00d00385129, 0x5a02100d00384351, 0x5c02700b803801a00c003873db, 0x2b010806033ef, 0x1480c003801a008002863f4, 0x1800a803801a008002863f5, 0x1280f006401c00900286400, 0x1480f006401c0090028640b, 0x7002800409404200e00287419, 0xf607703f00484420, 0xfe07701d00a803801a00900288424, 0x6d03a01c803401400900087429, 0x1c07c01c00c0028544a, 0x3a00701c00b04450, 0x16c0fc07400d00505459, 0x7a02d02e00504460, 0xbe029012801c08c03c01300808464]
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
private def patchWords10_0 : List Nat := [0x0]
private def patchWords10 : List Nat := patchWords10_0
private def patch10 : Patch := patchWords10.map (unpackEntry 12 13)
private def chunkGoal10 : Prop :=
  ∀ (v : Nat → Bool), tree10.All (CheckpointKernel.validCl v) →
    ∀ e ∈ patch10, CheckpointKernel.validCl v e.2

private def chunkCheck10 (trace : List Nat) : Bool :=
  checkChunk 12 4095 96 258 tree10
    (CheckpointKernel.BitStream.mk 0 0 trace) patch10

theorem chunkSound10 {trace} (h : chunkCheck10 trace = true) : chunkGoal10 :=
  fun _ => checkChunk_all h

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checkpointFalse (v : Nat → Bool)
    (checked0 : chunkGoal0) (checked1 : chunkGoal1) (checked2 : chunkGoal2) (checked3 : chunkGoal3) (checked4 : chunkGoal4) (checked5 : chunkGoal5) (checked6 : chunkGoal6) (checked7 : chunkGoal7) (checked8 : chunkGoal8) (checked9 : chunkGoal9) (checked10 : chunkGoal10) (hv : ∀ c ∈ makeRecipeCore 15062688 0 ps9 [(11, false), (27, false), (43, true)] 1791 c9_n12_n28_44input, CheckpointKernel.validCl v c) : False := by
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
  exact empty_clause (checked10 v h10 (0,0,0) (by decide +kernel))

end CheckpointCase_c9_n12_n28_44

private theorem c9_n12_n28_44 (h0 : CheckpointCase_c9_n12_n28_44.chunkGoal0) (h1 : CheckpointCase_c9_n12_n28_44.chunkGoal1) (h2 : CheckpointCase_c9_n12_n28_44.chunkGoal2) (h3 : CheckpointCase_c9_n12_n28_44.chunkGoal3) (h4 : CheckpointCase_c9_n12_n28_44.chunkGoal4) (h5 : CheckpointCase_c9_n12_n28_44.chunkGoal5) (h6 : CheckpointCase_c9_n12_n28_44.chunkGoal6) (h7 : CheckpointCase_c9_n12_n28_44.chunkGoal7) (h8 : CheckpointCase_c9_n12_n28_44.chunkGoal8) (h9 : CheckpointCase_c9_n12_n28_44.chunkGoal9) (h10 : CheckpointCase_c9_n12_n28_44.chunkGoal10) : ReplayGoal 15062688 0 [(11, false), (27, false), (43, true)] :=
  recipe_sound (pairPermsOK (ps := ps9) permsOK9) (by decide)
    (fun v => CheckpointCase_c9_n12_n28_44.checkpointFalse v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1

def H1 : Prop := CheckpointCase_c9_n12_n28_44.chunkGoal0 ∧ CheckpointCase_c9_n12_n28_44.chunkGoal1 ∧ CheckpointCase_c9_n12_n28_44.chunkGoal2 ∧ True
def H2 : Prop := CheckpointCase_c9_n12_n28_44.chunkGoal3 ∧ CheckpointCase_c9_n12_n28_44.chunkGoal4 ∧ CheckpointCase_c9_n12_n28_44.chunkGoal5 ∧ True
def H3 : Prop := CheckpointCase_c9_n12_n28_44.chunkGoal6 ∧ CheckpointCase_c9_n12_n28_44.chunkGoal7 ∧ CheckpointCase_c9_n12_n28_44.chunkGoal8 ∧ True
def H4 : Prop := CheckpointCase_c9_n12_n28_44.chunkGoal9 ∧ CheckpointCase_c9_n12_n28_44.chunkGoal10 ∧ True

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4
  exact ⟨c9_n12_n28_44 h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2.1 h2.2.2.1 h3.1 h3.2.1 h3.2.2.1 h4.1 h4.2.1, trivial⟩

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
