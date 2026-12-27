import OMAReductions.R_shuffle_square_two_cuts_R1_H2_R1

-- Credit: @Cameron-Lyons
-- For any even-count binary word on at most twelve monochromatic runs.
--
-- A vertex is an original run. In the first phase, a loop supplies one
-- occurrence, and an edge supplies the two indicated occurrences. Pair
-- singletons of the same color until one run of each color remains.
-- Parity now lets every loop supply two occurrences. In the second phase
-- an exchange on two edges preserves the multiset of endpoints.
--
-- At a leaf the edges admit a chain of pairs of positions after two cuts.
-- A multiplicity repeats an entry in this chain. Sorting the tagged
-- endpoints reads the permuted blocks, with identical tag projections.
-- The finite certificate is checked by reduction in the kernel.

namespace RunPairs
open List

abbrev Word := List (Fin 2)

def Goal (w : Word) : Prop :=
  ∃ a b c : Word, w = a ++ b ++ c ∧
    ∃ z : List (Fin 2 × Bool),
      (z.map Prod.fst = b ++ a ++ c ∨
       z.map Prod.fst = a ++ c ++ b ∨
       z.map Prod.fst = c ++ b ++ a) ∧
      (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst

def other (d : Fin 2) : Fin 2 := ⟨1 - d.val, by omega⟩

lemma other_ne (d : Fin 2) : other d ≠ d := by
  rcases d with ⟨u, hu⟩
  simp only [other, ne_eq, Fin.mk.injEq]
  omega

def letter (d : Fin 2) (i : Nat) := if i % 2 = 0 then d else other d

lemma encode (rs : List Word) (hr : ∀ r ∈ rs, ∃ d, ∀ e ∈ r, e = d) :
    ∃ (d : Fin 2) (ws : List Nat), ws.Pairwise (· ≤ ·) ∧ (∀ i ∈ ws, i < rs.length) ∧
      ws.map (letter d) = rs.flatMap id := by
  induction rs with
  | nil => exact ⟨0, [], by simp⟩
  | cons r rs ih =>
    obtain ⟨d, hd⟩ := hr r (by simp)
    obtain ⟨e, vs, hs, hb, he⟩ := ih fun l hl => hr l (mem_cons_of_mem _ hl)
    have aux : ∃ us : List Nat, us.Pairwise (· ≤ ·) ∧ (∀ i ∈ us, i < rs.length + 1) ∧
        us.map (letter d) = rs.flatMap id := by
      by_cases h : e = d
      · subst e
        exact ⟨vs, hs, fun i hi => Nat.lt_succ_of_lt (hb i hi), he⟩
      · refine ⟨vs.map Nat.succ, pairwise_map.mpr (hs.imp fun h => Nat.succ_le_succ h), ?_, ?_⟩
        · intro i hi
          obtain ⟨v, hv, rfl⟩ := mem_map.mp hi
          exact Nat.succ_lt_succ (hb v hv)
        · rw [← he, map_map]
          apply map_congr_left
          intro i _
          rcases d with ⟨v, hv⟩
          rcases e with ⟨w, hw⟩
          simp only [Function.comp_apply, letter, other]
          simp only [Fin.mk.injEq] at h
          split <;> split <;> simp only [Fin.mk.injEq] <;> omega
    obtain ⟨us, hu, hlen, hu'⟩ := aux
    refine ⟨d, replicate r.length 0 ++ us, pairwise_append.mpr
      ⟨pairwise_replicate.mpr (.inr le_rfl), hu, fun _ ha _ _ => ?_⟩, ?_, ?_⟩
    · obtain ⟨_, rfl⟩ := mem_replicate.mp ha
      exact Nat.zero_le _
    · intro v hv
      simp only [length_cons]
      rcases mem_append.mp hv with hm|hm
      · obtain ⟨_, rfl⟩ := mem_replicate.mp hm
        omega
      · exact hlen v hm
    · have hh : replicate r.length d = r := by
        exact (eq_replicate_iff.mpr ⟨rfl, hd⟩).symm
      rw [map_append, map_replicate, hu', flatMap_cons]
      change replicate r.length d ++ _ = r ++ _
      rw [hh]

abbrev Edge := Nat × Nat

def canon (x y : Nat) : Edge := (min x y, max x y)

def contents (single : Bool) (p : Edge) : List Nat :=
  if single && p.1 == p.2 then [p.1] else [p.1, p.2]

lemma canon_perm (x y : Nat) : (contents false (canon x y)).Perm [x, y] := by
  rcases Nat.le_total x y with h|h
  · simp [contents, canon, min_eq_left h, max_eq_right h]
  · simp only [contents, canon, min_eq_right h, max_eq_left h, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    exact Perm.swap _ _ []

def index (p : Edge) : Nat := 16 * p.1 + p.2

def basic (p : Edge) : Bool := p.1 < 12 && p.2 < 12 && p.1 % 2 == p.2 % 2

def marked (g : Nat) (p : Edge) : Prop := basic p = true ∧ g.testBit (index p) = true

lemma same_index {p q : Edge} (hp : basic p) (hq : basic q)
    (h : index p = index q) : p = q := by
  simp [basic] at hp hq
  unfold index at h
  exact Prod.ext (by omega) (by omega)

def mark (p : Edge) : Nat := 2 ^ index p

def mask : List Edge → Nat
  | [] => 0
  | p :: ps => mark p ||| mask ps

lemma mask_iff (p : Edge) (ps : List Edge) :
    (mask ps).testBit (index p) = true ↔ ∃ q ∈ ps, index q = index p := by
  induction ps with
  | nil => simp [mask]
  | cons q qs ih =>
    simp only [mask, Nat.testBit_or, Bool.or_eq_true, mark, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, mem_cons]
    exact ⟨fun h => h.elim (fun h' => ⟨q, .inl rfl, h'⟩)
      (fun ⟨e, he, h'⟩ => ⟨e, .inr he, h'⟩),
      fun ⟨e, he, h⟩ => he.elim (fun he => .inl (he ▸ h)) (fun he => .inr ⟨e, he, h⟩)⟩

def trim (g : Nat) (p : Edge) := g ^^^ (g &&& mark p)

lemma marked_trim {g : Nat} {p q : Edge} (hp : basic p) (hq : marked g q) (hne : q ≠ p) :
    marked (trim g p) q := by
  have h : index p ≠ index q := fun he => hne (same_index hp hq.1 he).symm
  exact ⟨hq.1, by simp [trim, Nat.testBit_xor, Nat.testBit_and, mark,
    h, hq.2]⟩

def Good (xs : List Nat) : Prop :=
  ∀ (ws : List Nat) (d : Fin 2), xs.Perm ws → ws.Pairwise (· ≤ ·) →
    (∀ v, Even ((ws.map (letter d)).count v)) → Goal (ws.map (letter d))

def Can (single : Bool) (g : Nat) : Prop :=
  ∀ es : List Edge, (∀ p ∈ es, marked g p) → Good (es.flatMap (contents single))

lemma takeCopies (es : List Edge) (p : Edge) :
    ∃ (m : Nat) (us : List Edge), es.Perm (replicate m p ++ us) ∧ p ∉ us := by
  let f := fun e : Edge => e == p
  refine ⟨(es.filter f).length, es.filter (fun e => !f e), ?_, by simp [f]⟩
  have h : es.filter f = replicate (es.filter f).length p := by
    apply eq_replicate_iff.mpr
    exact ⟨rfl, fun _ h => eq_of_beq (mem_filter.mp h).2⟩
  rw [← h]
  exact (filter_append_perm f es).symm

def pivotOK (p q : Edge) (r : List Edge) : Bool :=
  basic p && basic q && !(p == q) && !(r.contains p) && r.all basic

-- Replace copies of two edges in pairs until one of them is gone.
lemma pivot {s : Bool} {g : Nat} {p q : Edge} {r : List Edge}
    (hv : pivotOK p q r)
    (hpq : (contents s p ++ contents s q).Perm (r.flatMap (contents s)))
    (hl : Can s (trim (g ||| mask r) p)) (hr : Can s (trim (g ||| mask r) q)) :
    Can s g := by
  simp [pivotOK] at hv
  obtain ⟨⟨⟨⟨hp, hq⟩, hn⟩, hpr⟩, hbasic⟩ := hv
  let big := g ||| mask r
  have aux : ∀ es : List Edge, (∀ e ∈ es, marked big e) → Good (es.flatMap (contents s)) := by
    intro es
    induction h : es.count p using Nat.strong_induction_on generalizing es with
    | h n ih =>
      intro he
      by_cases h1 : p ∈ es
      case neg => exact hl es fun e hm => marked_trim hp (he e hm) (by rintro rfl; contradiction)
      by_cases h2 : q ∈ es
      case neg => exact hr es fun e hm => marked_trim hq (he e hm) (by rintro rfl; contradiction)
      let tail := (es.erase p).erase q
      have split : es.Perm (p :: q :: tail) :=
        (perm_cons_erase h1).trans (.cons _ (perm_cons_erase ((mem_erase_of_ne (Ne.symm hn)).mpr h2)))
      have hnew : ∀ e ∈ r ++ tail, marked big e := by
        intro e hm
        rcases mem_append.mp hm with hm|hm
        · exact ⟨hbasic e.1 e.2 hm, by
            rw [show big = g ||| mask r from rfl, Nat.testBit_or, Bool.or_eq_true]
            exact .inr ((mask_iff _ _).mpr ⟨e, hm, rfl⟩)⟩
        · exact he e (erase_subset (erase_subset hm))
      have less : (r ++ tail).count p < n := by
        have hc := count_pos_iff.mpr h1
        rw [count_append, count_eq_zero_of_not_mem hpr, Nat.zero_add]
        dsimp [tail]
        rw [count_erase_of_ne hn, count_erase_self]
        omega
      have pe : (es.flatMap (contents s)).Perm ((r ++ tail).flatMap (contents s)) := by
        apply (split.flatMap_right _).trans
        rw [flatMap_cons, flatMap_cons, flatMap_append, ← append_assoc]
        exact hpq.append_right _
      intro ws d hw
      exact ih _ less _ rfl hnew ws d (pe.symm.trans hw)
  intro es he
  apply aux
  intro e hm
  exact ⟨(he e hm).1, by simp [big, Nat.testBit_or, (he e hm).2]⟩

lemma match_singles (i j : Nat) (h : pivotOK (i,i) (j,j) [canon i j]) :
    (contents true (i,i) ++ contents true (j,j)).Perm
      ([canon i j].flatMap (contents true)) := by
  have hne : i ≠ j := by
    rintro rfl
    simp [pivotOK] at h
  have hv : (canon i j).1 ≠ (canon i j).2 := by simp only [canon]; omega
  simpa [contents, hv] using canon_perm i j |>.symm

lemma match_pairs (i j u v : Nat) :
    (contents false (canon i j) ++ contents false (canon u v)).Perm
      ([canon i u, canon j v].flatMap (contents false)) := by
  rw [flatMap_cons, flatMap_singleton]
  exact ((canon_perm i j).append (canon_perm u v)).trans
    ((Perm.cons i (Perm.swap u j [v])).trans ((canon_perm i u).append (canon_perm j v)).symm)

def baseGraph : Nat := 196160925819928469369054889925754756127253533585039294465

lemma base_loop (x : Nat) (hx : x < 12) : marked baseGraph (x,x) := by
  have h : (range 12).all (fun i => baseGraph.testBit (index (i,i))) := by decide +kernel
  exact ⟨by simp [basic, hx], all_eq_true.mp h x (mem_range.mpr hx)⟩

def bridgeOK (g i j : Nat) : Bool :=
  i < 12 && j < 12 && i % 2 == 0 && j % 2 == 1 &&
    (g &&& baseGraph == mark (i,i) ||| mark (j,j))

lemma loop_iff (i j g x : Nat) (h : g &&& baseGraph = mark (i,i) ||| mark (j,j))
    (hx : x < 12) : marked g (x,x) ↔ x = i ∨ x = j := by
  have ha := congrArg (fun n : Nat => n.testBit (index (x,x))) h
  simp only [Nat.testBit_and, Nat.testBit_or, (base_loop x hx).2, Bool.and_true, mark,
    Nat.testBit_two_pow] at ha
  rw [marked, ha]
  rw [Bool.or_eq_true]
  constructor
  · rintro ⟨_, hc|hc⟩
    · have hh := of_decide_eq_true hc
      unfold index at hh
      left
      omega
    · have hh := of_decide_eq_true hc
      unfold index at hh
      right
      omega
  · intro hc
    refine ⟨(base_loop x hx).1, ?_⟩
    rcases hc with rfl|rfl
    · exact .inl (decide_eq_true rfl)
    · exact .inr (decide_eq_true rfl)

lemma single_loop (m i : Nat) :
    (replicate m (i,i)).flatMap (contents true) = replicate m i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [replicate_succ, flatMap_cons, ih, replicate_succ]; simp [contents]

lemma double_loop (m i : Nat) :
    (replicate m (i,i)).flatMap (contents false) = replicate (m + m) i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [replicate_succ, flatMap_cons, ih, show m+1+(m+1) = (m+m)+1+1 by omega,
        replicate_succ, replicate_succ (n := m+m)]
    rfl

lemma pairs_even (es : List Edge) (he : ∀ p ∈ es, basic p = true) (d t : Fin 2) :
    Even (((es.flatMap (contents false)).map (letter d)).count t) := by
  induction es with
  | nil => simp
  | cons p es ih =>
    have hp := he p (mem_cons_self ..)
    simp [basic] at hp
    have heq : letter d p.1 = letter d p.2 := by simp only [letter, hp.2]
    rw [flatMap_cons, map_append, count_append]
    apply Even.add _ (ih fun q hq => he _ (mem_cons_of_mem _ hq))
    by_cases h : letter d p.2 = t
    · simp [contents, heq, h]
    · simp [contents, heq, h]

-- Only one singleton type of each color is left. Each must occur evenly.
lemma bridge {i j g : Nat} (h : bridgeOK g i j) (hc : Can false g) : Can true g := by
  simp only [bridgeOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hi, hj⟩, hi0⟩, hj1⟩, hm⟩ := h
  have mi := (loop_iff i j g i hm hi).mpr (.inl rfl)
  have mj := (loop_iff i j g j hm hj).mpr (.inr rfl)
  intro es he ws d hperm hs hev
  obtain ⟨m, us, hu, hni⟩ := takeCopies es (i,i)
  obtain ⟨n, ts, ht, hnj⟩ := takeCopies us (j,j)
  have sub : ts ⊆ us := fun _ h => ht.symm.subset (mem_append_right _ h)
  have good : ∀ p ∈ ts, marked g p := fun p hp =>
    he p (hu.symm.subset (mem_append_right _ (sub hp)))
  have noLoop : ∀ p ∈ ts, contents true p = contents false p := by
    rintro ⟨x,y⟩ hxy
    have hne : x ≠ y := by
      rintro rfl
      have hx := (good _ hxy).1
      simp [basic] at hx
      rcases (loop_iff i j g x hm hx).mp (good _ hxy) with rfl|rfl
      · exact hni (sub hxy)
      · exact hnj hxy
    simp [contents, hne]
  have perm : (replicate m i ++ (replicate n j ++ ts.flatMap (contents false))).Perm ws := by
    have h' := ((hu.trans ((Perm.refl _).append ht)).flatMap_right (contents true)).symm.trans hperm
    rw [flatMap_append, flatMap_append, single_loop, single_loop] at h'
    have st : (ts.flatMap (contents false)).Perm (ts.flatMap (contents true)) :=
      Perm.flatMap_left ts fun p hp => by rw [noLoop p hp]
    exact ((Perm.refl _).append ((Perm.refl _).append st)).trans h'
  have counts (t : Fin 2) := (perm.map (letter d)).count_eq t
  have ev (t : Fin 2) := pairs_even ts (fun p hp => (good p hp).1) d t
  have hi' : letter d i = d := by simp [letter, hi0]
  have hj' : letter d j = other d := by simp [letter, hj1]
  have evenM : Even m := by
    have hh := hev d
    rw [← counts] at hh
    have hz : (replicate n (other d)).count d = 0 :=
      count_eq_zero_of_not_mem (by simp [Ne.symm (other_ne d)])
    simpa [hi', hj', hz, Nat.even_add, ev] using hh
  have evenN : Even n := by
    have hh := hev (other d)
    rw [← counts] at hh
    have hz : (replicate m d).count (other d) = 0 :=
      count_eq_zero_of_not_mem (by simp [other_ne])
    simpa [hi', hj', hz, Nat.even_add, ev] using hh
  obtain ⟨a, rfl⟩ := evenM
  obtain ⟨b, rfl⟩ := evenN
  refine hc (replicate a (i,i) ++ (replicate b (j,j) ++ ts)) ?_ ws d ?_ hs hev
  · intro p hp
    rcases mem_append.mp hp with hm'|ht'
    · obtain ⟨_, rfl⟩ := mem_replicate.mp hm'
      exact mi
    rcases mem_append.mp ht' with hn'|ht''
    · obtain ⟨_, rfl⟩ := mem_replicate.mp hn'
      exact mj
    exact good _ ht''
  · rw [flatMap_append, flatMap_append, double_loop, double_loop]
    exact perm

-- A position consists of a block number and its original run number.
def label (p : Nat) := p % 16

abbrev Frame := Edge × Edge × Edge

def layout (i j o : Nat) : Frame :=
  if o = 0 then ((i,j), (0,i), (j,11))
  else if o = 1 then ((0,i), (j,11), (i,j))
  else ((j,11), (i,j), (0,i))

def inside (band : Edge) (p : Nat) : Bool := band.1 ≤ label p && label p ≤ band.2

def fits (f : Frame) (p : Nat) : Bool :=
  if p < 16 then inside f.1 p
  else if p < 32 then inside f.2.1 p
  else p < 48 && inside f.2.2 p

def Within (band : Edge) (xs : List Nat) :=
  xs.Pairwise (· ≤ ·) ∧ ∀ x ∈ xs, band.1 ≤ x ∧ x ≤ band.2

lemma cutPositions (n : Nat) (xs : List Nat) (hs : xs.Pairwise (· ≤ ·)) :
    ∃ l r : List Nat, xs = l ++ r ∧ (∀ x ∈ l, x < n) ∧ (∀ x ∈ r, n ≤ x) := by
  induction xs with
  | nil => exact ⟨[], [], by simp⟩
  | cons x xs ih =>
    obtain ⟨ha, hb⟩ := pairwise_cons.mp hs
    by_cases h : x < n
    · obtain ⟨l, r, rfl, hl, hr⟩ := ih hb
      refine ⟨x :: l, r, rfl, ?_, hr⟩
      exact fun y hy => (mem_cons.mp hy).elim (fun he => he.symm ▸ h) (hl y)
    · refine ⟨[], x :: xs, rfl, by simp, ?_⟩
      intro y hy
      have h' : n ≤ x := Nat.le_of_not_lt h
      exact (mem_cons.mp hy).elim (fun he => he.symm ▸ h') (fun hh => h'.trans (ha y hh))

lemma within_block (band : Edge) (xs : List Nat) (r : Nat) (hs : xs.Pairwise (· ≤ ·))
    (h : ∀ x ∈ xs, x / 16 = r ∧ inside band x = true) : Within band (xs.map label) := by
  constructor
  · apply pairwise_map.mpr
    refine hs.imp_of_mem ?_
    intro a b ha hb hab
    have h1 := (h a ha).1
    have h2 := (h b hb).1
    unfold label
    omega
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hv
    simpa only [inside, Bool.and_eq_true, decide_eq_true_eq] using (h x hx).2

lemma split_blocks (f : Frame) (xs : List Nat) (hs : xs.Pairwise (· ≤ ·))
    (hf : ∀ p ∈ xs, fits f p = true) :
    ∃ a b c : List Nat, xs.map label = a ++ b ++ c ∧
      Within f.1 a ∧ Within f.2.1 b ∧ Within f.2.2 c := by
  obtain ⟨u, rest, rfl, hu, hr⟩ := cutPositions 16 xs hs
  obtain ⟨su, sr, _⟩ := pairwise_append.mp hs
  obtain ⟨v, w, rfl, hv, hw⟩ := cutPositions 32 rest sr
  obtain ⟨sv, sw, _⟩ := pairwise_append.mp sr
  refine ⟨u.map label, v.map label, w.map label, by simp,
    within_block _ _ 0 su ?_, within_block _ _ 1 sv ?_, within_block _ _ 2 sw ?_⟩
  · intro p hp
    have hi := hu p hp
    exact ⟨by omega, by simpa [fits, hi] using hf p (mem_append_left _ hp)⟩
  · intro p hp
    have hi := hr p (mem_append_left _ hp)
    have hj := hv p hp
    have h := hf p (mem_append_right _ (mem_append_left _ hp))
    exact ⟨by omega, by simpa [fits, Nat.not_lt.mpr hi, hj] using h⟩
  · intro p hp
    have hi := hr p (mem_append_right _ hp)
    have hj := hw p hp
    have h := hf p (mem_append_right _ (mem_append_right _ hp))
    simp [fits, Nat.not_lt.mpr hi, Nat.not_lt.mpr hj] at h
    exact ⟨by omega, h.2⟩

lemma sorted_blocks {i j : Nat} (hij : i ≤ j) {a b c ws : List Nat}
    (ha : Within (0,i) a) (hb : Within (i,j) b) (hc : Within (j,11) c)
    (hs : ws.Pairwise (· ≤ ·)) (hp : (a ++ b ++ c).Perm ws) : ws = a ++ b ++ c := by
  refine (hp.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm) ?_ hs).symm
  apply pairwise_append.mpr
  refine ⟨pairwise_append.mpr ⟨ha.1, hb.1, ?_⟩, hc.1, ?_⟩
  · exact fun x hx y hy => (ha.2 _ hx).2.trans (hb.2 _ hy).1
  · intro x hx y hy
    apply Nat.le_trans _ (hc.2 _ hy).1
    rcases mem_append.mp hx with hx|hx
    · exact (ha.2 _ hx).2.trans hij
    · exact (hb.2 _ hx).2

lemma rearrange {i j o : Nat} (hij : i ≤ j) {xs ws : List Nat}
    (hs : xs.Pairwise (· ≤ ·)) (hf : ∀ p ∈ xs, fits (layout i j o) p = true)
    (hws : ws.Pairwise (· ≤ ·)) (hp : (xs.map label).Perm ws) :
    ∃ a b c : List Nat, ws = a ++ b ++ c ∧
      (xs.map label = b ++ a ++ c ∨ xs.map label = a ++ c ++ b ∨ xs.map label = c ++ b ++ a) := by
  obtain ⟨u, v, w, he, hu, hv, hw⟩ := split_blocks _ _ hs hf
  rw [he] at hp
  by_cases h : o = 0
  · simp only [layout, if_pos h] at hu hv hw
    exact ⟨v, u, w, sorted_blocks hij hv hu hw hws
      ((perm_append_comm.append_right w).trans hp), .inl he⟩
  simp only [layout, if_neg h] at hu hv hw
  by_cases h' : o = 1
  · simp only [if_pos h'] at hu hv hw
    rw [append_assoc] at hp
    refine ⟨u, w, v, sorted_blocks hij hu hw hv hws ?_, .inr (.inl he)⟩
    rw [append_assoc]
    exact (perm_append_comm.append_left u).trans hp
  · simp only [if_neg h'] at hu hv hw
    refine ⟨w, v, u, sorted_blocks hij hw hv hu hws ?_, .inr (.inr he)⟩
    rw [append_assoc]
    exact (perm_append_comm (l₁ := w) (l₂ := v ++ u)).trans
      ((perm_append_comm.append_right w).trans hp)

def weak (p q : Edge) : Prop := p.1 ≤ q.1 ∧ p.2 ≤ q.2

def link (p : Edge) := canon (label p.1) (label p.2)

-- Expand a chain in the two position orders by the required edge multiplicities.
lemma expand_chain (cs es : List Edge) (hc : cs.Pairwise weak) (he : es ⊆ cs.map link) :
    ∃ ps : List Edge, ps ⊆ cs ∧ ps.Pairwise weak ∧ (ps.map link).Perm es := by
  induction cs generalizing es with
  | nil =>
    have h : es = [] := eq_nil_of_subset_nil he
    exact ⟨[], by simp [h]⟩
  | cons p cs ih =>
    obtain ⟨hfront, htail⟩ := pairwise_cons.mp hc
    obtain ⟨m, ts, ht, hn⟩ := takeCopies es (link p)
    have hsub : ts ⊆ cs.map link := by
      intro e hm
      have h := he (ht.symm.subset (mem_append_right _ hm))
      rw [map_cons] at h
      exact (mem_cons.mp h).resolve_left (fun h' => hn (h' ▸ hm))
    obtain ⟨us, hu, hs, hp⟩ := ih ts htail hsub
    refine ⟨replicate m p ++ us, ?_, pairwise_append.mpr
      ⟨pairwise_replicate.mpr (.inr ⟨le_rfl, le_rfl⟩), hs, ?_⟩, ?_⟩
    · intro e hm
      rcases mem_append.mp hm with hm|hm
      · obtain ⟨_, rfl⟩ := mem_replicate.mp hm
        exact mem_cons_self ..
      · exact mem_cons_of_mem _ (hu hm)
    · intro e hm q hq
      obtain ⟨_, rfl⟩ := mem_replicate.mp hm
      exact hfront q (hu hq)
    · rw [map_append, map_replicate]
      exact ((Perm.refl _).append hp).trans ht.symm

abbrev Tags := List (Nat × Bool)

def copies (ps : List Edge) : Tags := ps.flatMap (fun p => [(p.1,true), (p.2,false)])

lemma copies_perm (ps : List Edge) :
    ((copies ps).map Prod.fst |>.map label).Perm ((ps.map link).flatMap (contents false)) := by
  induction ps with
  | nil => exact Perm.refl _
  | cons p ps ih =>
    rw [map_cons, flatMap_cons]
    exact (canon_perm (label p.1) (label p.2)).symm.append ih

lemma copies_filter (ps : List Edge) :
    ((copies ps).filter Prod.snd).map Prod.fst = ps.map Prod.fst ∧
    ((copies ps).filter (fun p => !p.2)).map Prod.fst = ps.map Prod.snd := by
  induction ps with
  | nil => exact ⟨rfl, rfl⟩
  | cons p ps ih =>
    change (((p.1,true) :: (p.2,false) :: copies ps).filter _).map _ = _ ∧
      (((p.1,true) :: (p.2,false) :: copies ps).filter _).map _ = _
    simp [ih.1, ih.2]

lemma ordered_copies (ps : List Edge) (hs : ps.Pairwise weak) :
    ∃ z : Tags, z.Perm (copies ps) ∧ (z.map Prod.fst).Pairwise (· ≤ ·) ∧
      (z.filter Prod.snd).map Prod.fst = ps.map Prod.fst ∧
      (z.filter (fun p => !p.2)).map Prod.fst = ps.map Prod.snd := by
  let cmp := fun a b : Nat × Bool => decide (a.1 ≤ b.1)
  let z := (copies ps).mergeSort cmp
  have hp : z.Perm (copies ps) := mergeSort_perm _ _
  have ht : ∀ a b c, cmp a b → cmp b c → cmp a c := by
    intro a b c hab hbc
    exact decide_eq_true (Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
  have hu : ∀ a b, (cmp a b || cmp b a) = true := by
    intro a b
    rw [Bool.or_eq_true]
    exact ((Nat.le_total a.1 b.1).imp decide_eq_true decide_eq_true)
  have hz : z.Pairwise (fun a b => a.1 ≤ b.1) :=
    (pairwise_mergeSort ht hu (copies ps)).imp fun h => of_decide_eq_true h
  have proj (b : Nat × Bool → Bool) (f : Edge → Nat)
      (he : ((copies ps).filter b).map Prod.fst = ps.map f)
      (hle : ∀ p q, weak p q → f p ≤ f q) : (z.filter b).map Prod.fst = ps.map f := by
    have h := (hp.filter b).map Prod.fst
    rw [he] at h
    exact h.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm)
      (pairwise_map.mpr (hz.filter b)) (pairwise_map.mpr (hs.imp (fun {p q} => hle p q)))
  exact ⟨z, hp, pairwise_map.mpr hz, proj _ _ (copies_filter ps).1 (fun _ _ h => h.1),
    proj _ _ (copies_filter ps).2 (fun _ _ h => h.2)⟩

lemma link_color {p : Edge} (h : basic (link p)) (d : Fin 2) :
    letter d (label p.1) = letter d (label p.2) := by
  rcases Nat.le_total (label p.1) (label p.2) with hv|hv
  · simp [link, basic, canon, min_eq_left hv, max_eq_right hv] at h
    simp only [letter, h.2]
  · simp [link, basic, canon, min_eq_right hv, max_eq_left hv] at h
    simp only [letter, h.2]

def viable (f : Frame) (p : Edge) : Bool :=
  fits f p.1 && fits f p.2 && basic (link p)

lemma seed {g i j o : Nat} {cs : List Edge} (hij : i ≤ j)
    (hc : cs.Pairwise weak) (hv : ∀ p ∈ cs, viable (layout i j o) p = true)
    (hm : mask (cs.map link) = g) : Can false g := by
  have valid (p : Edge) (hp : p ∈ cs) :
      (fits (layout i j o) p.1 = true ∧ fits (layout i j o) p.2 = true) ∧
      basic (link p) = true := by
    simpa only [viable, Bool.and_eq_true] using hv p hp
  intro es he ws d hw hs _
  have sub : es ⊆ cs.map link := by
    intro e h
    obtain ⟨hb, hbit⟩ := he _ h
    rw [← hm] at hbit
    obtain ⟨q, hq, heq⟩ := (mask_iff _ _).mp hbit
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hq
    exact mem_map.mpr ⟨p, hp, same_index (valid p hp).2 hb heq⟩
  obtain ⟨ps, hps, hsort, hmap⟩ := expand_chain cs es hc sub
  obtain ⟨z, hz, hzs, h1, h2⟩ := ordered_copies ps hsort
  have perm : ((z.map Prod.fst).map label).Perm ws :=
    ((hz.map Prod.fst).map label).trans
      ((copies_perm ps).trans ((hmap.flatMap_right _).trans hw))
  have fit : ∀ p ∈ z.map Prod.fst, fits (layout i j o) p = true := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := mem_map.mp hp
    obtain ⟨q, hq, hmem⟩ := mem_flatMap.mp (hz.subset ht)
    have hq' := (valid _ (hps hq)).1
    simp only [mem_cons, not_mem_nil, or_false] at hmem
    rcases hmem with rfl|rfl
    · exact hq'.1
    · exact hq'.2
  obtain ⟨a, b, c, habc, horder⟩ := rearrange hij hzs fit hs perm
  let paint := fun p : Nat × Bool => (letter d (label p.1), p.2)
  refine ⟨a.map (letter d), b.map (letter d), c.map (letter d), by simp [habc],
    z.map paint, ?_, ?_⟩
  · have hcol : (z.map paint).map Prod.fst =
        ((z.map Prod.fst).map label).map (letter d) := by simp [map_map, Function.comp_def, paint]
    rw [hcol]
    rcases horder with hh|hh|hh
    · exact .inl (by simp [hh])
    · exact .inr (.inl (by simp [hh]))
    · exact .inr (.inr (by simp [hh]))
  · have hproj (pred : Bool → Bool) :
        ((z.map paint).filter (fun t => pred t.2)).map Prod.fst =
          ((z.filter (fun t => pred t.2)).map Prod.fst).map (letter d ∘ label) := by
      simp [filter_map, map_map, Function.comp_def, paint]
    refine (hproj id).trans (Eq.trans ?_ (hproj Bool.not).symm)
    change ((z.filter Prod.snd).map Prod.fst).map _ =
      ((z.filter (fun t => !t.2)).map Prod.fst).map _
    rw [h1, h2, map_map, map_map]
    exact map_congr_left fun p hp => link_color (valid p (hps hp)).2 d

-- Read a chain from pairs of six-bit positions, least significant pair first.
def unpack : Nat → Nat → List Edge
  | 0, _ => []
  | n+1, code => (code % 64, (code / 64) % 64) :: unpack n (code / 4096)

def checkChain (f : Frame) (prev : Edge) : List Edge → Bool
  | [] => true
  | p :: ps => prev.1 ≤ p.1 && prev.2 ≤ p.2 && viable f p && checkChain f p ps

lemma chain_sound {f : Frame} {ps : List Edge} {p : Edge} (h : checkChain f p ps) :
    (∀ q ∈ ps, weak p q) ∧ ps.Pairwise weak ∧ (∀ q ∈ ps, viable f q = true) := by
  induction ps generalizing p with
  | nil => simp
  | cons q ps ih =>
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, hv⟩, ht⟩ := h
    obtain ⟨hweak, hs, hval⟩ := ih ht
    refine ⟨?_, pairwise_cons.mpr ⟨hweak, hs⟩, ?_⟩
    · intro r hr
      rcases mem_cons.mp hr with rfl|hr
      · exact ⟨h1, h2⟩
      · exact ⟨h1.trans (hweak r hr).1, h2.trans (hweak r hr).2⟩
    · intro r hr
      rcases mem_cons.mp hr with rfl|hr
      · exact hv
      · exact hval _ hr

def checkSeed (g i j o code : Nat) : Bool :=
  let ps := unpack 12 code
  i ≤ j && checkChain (layout i j o) (0,0) ps && mask (ps.map link) == g

lemma seed_sound {g i j o code : Nat} (h : checkSeed g i j o code) : Can false g := by
  simp only [checkSeed, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨_, hs, hv⟩ := chain_sound h.1.2
  exact seed h.1.1 hs hv h.2

inductive Plan where
  | T (i j : Nat) (left right : Plan)
  | B (i j : Nat) (child : Plan)
  | M (i j u v : Nat) (left right : Plan)
  | L (i j o code : Nat)

def verify (s : Bool) (g : Nat) : Plan → Bool
  | .T i j l r =>
    let add := [canon i j]
    let big := g ||| mask add
    s && pivotOK (i,i) (j,j) add &&
      verify true (trim big (i,i)) l && verify true (trim big (j,j)) r
  | .B i j t => s && bridgeOK g i j && verify false g t
  | .M i j u v l r =>
    let add := [canon i u, canon j v]
    let big := g ||| mask add
    !s && pivotOK (canon i j) (canon u v) add &&
      verify false (trim big (canon i j)) l && verify false (trim big (canon u v)) r
  | .L i j o code => !s && checkSeed g i j o code

lemma verify_sound {s : Bool} {g : Nat} {t : Plan} (h : verify s g t) : Can s g := by
  induction t generalizing s g with
  | T i j l r il ir =>
    simp only [verify, Bool.and_eq_true] at h
    obtain ⟨⟨⟨rfl, hg⟩, hl⟩, hr⟩ := h
    exact pivot hg (match_singles i j hg) (il hl) (ir hr)
  | B i j t ih =>
    simp only [verify, Bool.and_eq_true] at h
    obtain ⟨⟨rfl, hg⟩, ht⟩ := h
    exact bridge hg (ih ht)
  | M i j u v l r il ir =>
    simp only [verify, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨rfl, hg⟩, hl⟩, hr⟩ := h
    exact pivot hg (match_pairs i j u v) (il hl) (ir hr)
  | L i j o code =>
    simp only [verify, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨rfl, h⟩ := h
    exact seed_sound h

lemma apply_base (hb : Can true baseGraph) (w : Word) (he : ∀ v, Even (w.count v))
    (hr : ∃ rs : List Word, rs.length ≤ 12 ∧ rs.flatMap id = w ∧
      ∀ r ∈ rs, ∃ d, ∀ e ∈ r, e = d) : Goal w := by
  obtain ⟨rs, hn, rfl, hu⟩ := hr
  obtain ⟨d, ws, hs, hl, heq⟩ := encode rs hu
  rw [← heq] at he ⊢
  refine hb (ws.map fun i => (i,i)) ?_ ws d ?_ hs he
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hp
    exact base_loop i ((hl i hi).trans_le hn)
  · suffices (ws.map fun i => (i,i)).flatMap (contents true) = ws by rw [this]
    clear hs hl heq he
    induction ws with
    | nil => rfl
    | cons v vs ih => rw [map_cons, flatMap_cons, ih]; simp [contents]

lemma split_tournament (i j g : Nat) (h : pivotOK (i,i) (j,j) [canon i j])
    (hl : Can true (trim (g ||| mask [canon i j]) (i,i)))
    (hr : Can true (trim (g ||| mask [canon i j]) (j,j))) : Can true g :=
  pivot h (match_singles i j h) hl hr

-- T pairs singletons, B changes the loop convention, M exchanges two
-- pairs. In L i j o code, i and j are the runs cut, o selects the block
-- order, and the 24 six-bit fields of code list the twelve pairs.

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
def branch16 : Plan :=
  (.T 4 6
    (.T 5 7
    (.T 6 8
    (.T 8 10
    (.T 7 9
    (.T 9 11 (.B 10 11 (.L 6 11 1 15221057126630511173296777168156568792600704)) (.B 10 9 (.L 6 10 1 14867077044118351168732368016798006071005312)))
    (.T 7 11 (.B 10 11 (.L 4 11 1 15221057126630510147971869981890921492123776)) (.B 10 7 (.L 6 7 1 13805206993116753642556332691609380614574208))))
    (.T 7 9
    (.T 9 11 (.B 8 11 (.L 7 8 0 15221140867992976632674100977660808558871048)) (.B 8 9 (.L 7 8 1 14159184416517941291014529944287867107545216)))
    (.T 7 11 (.B 8 11 (.L 7 8 1 14159100675808235322869789111277774755860608)) (.B 8 7 (.L 6 7 1 13805207262791670514111716476865825609617536)))))
    (.T 6 10
    (.T 7 11
    (.T 9 11 (.B 10 11 (.L 8 10 1 14867058140190972733505033298994156490461312)) (.B 10 9 (.L 8 10 1 14867077040151537800277601150000794851610752)))
    (.T 7 9 (.B 10 9 (.L 4 10 1 14867077044114151050746906215913405043970176)) (.B 10 7 (.L 6 7 1 13805207242347161308553087389748391505039488))))
    (.T 9 11
    (.T 7 11 (.B 6 11 (.L 5 6 0 15221140888443904852315505339093830662160774)) (.B 6 7 (.L 6 7 0 15210249167949029978006537739769473264284038)))
    (.T 7 9 (.B 6 9 (.L 5 6 1 13451226952138929127340727638448149954826368)) (.B 6 7 (.L 6 7 1 13805136793268376082250222141242589915648128))))))
    (.T 8 10
    (.T 6 10
    (.T 5 9
    (.T 9 11 (.B 10 11 (.L 5 11 1 15221057126635502547832685486306502013358208)) (.B 10 9 (.L 7 9 1 14513164748264549559475804135755365518938240)))
    (.T 5 11 (.B 10 11 (.L 2 11 1 15221057126635502740807431386735778892353664)) (.B 10 5 (.L 4 5 1 13097249528737742388291093679585315531788416))))
    (.T 5 9
    (.T 9 11
    (.B 6 11 (.L 5 6 0 15221140867999236880946837901956140744900998))
    (.B 6 9 (.M 6 6 8 10 (.L 7 9 1 14513164748333953429838299695487310019432576) (.L 5 6 1 13451227159840944712221284842548110339870848))))
    (.T 5 11 (.B 6 11 (.L 5 6 1 13451143211429224378015164201679139032010880)) (.B 6 5 (.L 5 6 1 13451156711401056568566998380969595004260480)))))
    (.T 6 8
    (.T 5 11
    (.T 9 11 (.B 8 11 (.L 2 11 1 15221140867989253223433400848497581912494208)) (.B 8 9 (.L 8 9 1 14513164748334129217928341129293660282425472)))
    (.T 5 9 (.B 8 9 (.L 6 9 1 14513096957706184473612270272817364290244736)) (.B 8 5 (.L 4 5 1 13097249756874283172673121176630794140782720))))
    (.T 9 11
    (.T 5 11 (.B 6 11 (.L 5 6 1 13451143211434374247042266386595979654336640)) (.B 6 5 (.L 5 6 1 13451156711406206437594100565886435626586240)))
    (.T 5 9
    (.B 6 9 (.M 6 6 10 8 (.L 7 9 1 14513164748333953429838299695487310019432576) (.L 5 6 1 13451227159840944712221284842548110339870848)))
    (.B 6 5 (.L 5 6 1 13451156710757169330277247112320123585433728)))))))
    (.T 4 8
    (.T 8 10
    (.T 7 9
    (.T 5 9
    (.T 9 11 (.B 10 11 (.L 4 11 1 15221057126630511367126382668197436611891328)) (.B 10 9 (.L 4 10 1 14867077044119144707734883599701956132343936)))
    (.T 5 11 (.B 10 11 (.L 2 11 1 15221057126630511366866541821888173271945344)) (.B 10 5 (.L 4 5 1 13097249528737741169693921695349823949770880))))
    (.T 5 11
    (.T 7 11
    (.B 10 11 (.L 8 11 1 15221057116243364433073833350870339179778176))
    (.B 10 7 (.M 4 8 10 10 (.L 6 10 1 14867160785472893929048788458091992564109440) (.L 7 8 1 14082875009905557835154333194876037219750016))))
    (.T 5 7
    (.B 10 7 (.M 4 8 10 10 (.L 2 10 1 14867160785472894125948706923705968397914240) (.L 4 5 1 13042718157253502229489222334203072122458240)))
    (.B 10 5 (.M 4 8 10 10 (.L 4 5 1 13097249736429775224704298310114228669517952) (.L 4 5 1 13097249736480322792388398957498909709832320))))))
    (.T 5 9
    (.T 7 9
    (.T 9 11 (.B 8 11 (.L 7 8 0 15221140867992977856404539516086321009984008)) (.B 8 9 (.L 6 8 1 14159184665758332053957480312073162142257280)))
    (.T 7 11 (.B 8 11 (.L 7 8 1 14159100675808235323168551425374070046986368)) (.B 8 7 (.L 6 8 1 14159116875840432577972996854297449743519872))))
    (.T 5 11
    (.T 7 11
    (.B 8 11 (.M 9 5 11 11 (.L 8 11 0 15112223545586013028457078907247955672597000) (.L 7 8 1 14159184416526658826384313678611868440858752)))
    (.B 8 7 (.L 7 8 1 14082958751269292284556817046300047232995456)))
    (.T 5 7 (.B 8 7 (.L 4 5 1 13042801898617235460591989102501661680341120)) (.B 8 5 (.L 4 5 1 13097249756924991672571773656416951357673600))))))
    (.T 4 10
    (.T 5 11
    (.T 7 11
    (.T 9 11 (.B 10 11 (.L 8 10 1 14867058140190973957533053559895246821396608)) (.B 10 9 (.L 8 10 1 14867077040151539024305621410901885182546048)))
    (.T 7 9
    (.B 10 9 (.L 8 10 1 14867077033661167951137086875238764771020928))
    (.B 10 7 (.M 8 4 10 10 (.L 6 10 1 14867160785472893929048788458091992564109440) (.L 7 8 1 14082875009905557835154333194876037219750016)))))
    (.T 7 9
    (.T 5 9 (.B 10 9 (.L 2 10 1 14867077044119143643322737461944165377773696)) (.B 10 5 (.L 4 5 1 13097249736429773967412055365244864206475392)))
    (.T 5 7
    (.B 10 7 (.M 8 4 10 10 (.L 2 10 1 14867160785472894125948706923705968397914240) (.L 4 5 1 13042718157253502229489222334203072122458240)))
    (.B 10 5 (.M 8 4 10 10 (.L 4 5 1 13097249736429775224704298310114228669517952) (.L 4 5 1 13097249736480322792388398957498909709832320))))))
    (.T 7 11
    (.T 9 11
    (.T 5 11 (.B 4 11 (.L 3 4 0 15221140888448898664121442022571324115271940)) (.B 4 5 (.L 4 5 0 15210249193595979688933156503801027640971524)))
    (.T 5 9
    (.B 4 9 (.M 7 11 9 9 (.L 3 4 1 12743269487759916654402776941479993331683456) (.L 3 4 1 12743269487769899402879574248016779869425792)))
    (.B 4 5 (.L 4 5 1 13097176628894999647157522879885491854643328))))
    (.T 7 9
    (.T 5 9
    (.B 4 9 (.M 11 7 9 9 (.L 3 4 1 12743269487759916654402776941479993331683456) (.L 3 4 1 12743269487769899402879574248016779869425792)))
    (.B 4 5 (.L 4 5 1 13097176628894838714952415780449754968494208)))
    (.T 5 7 (.B 4 7 (.L 3 4 1 12743269674368067755879851337435126172487808)) (.B 4 5 (.L 4 5 1 13097176628940555840612615419656802394706048))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem branch16_ok : Can true 196160925819928469369054889925754756127260289036020350980 :=
  verify_sound (t := branch16) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
def branch34 : Plan :=
  (.T 6 10
    (.T 3 7
    (.T 4 10
    (.T 8 10
    (.T 7 11 (.B 10 11 (.L 3 11 1 15221057126635503959961960240963306996371584)) (.B 10 7 (.L 7 10 1 14867058409926739315193017671909845175636096)))
    (.T 7 11 (.B 8 11 (.L 7 8 1 14159100675813386720806942240949100971036800)) (.B 8 7 (.L 7 8 1 14159116875779585349469143256097648137736320))))
    (.T 4 8
    (.T 7 11 (.B 8 11 (.L 7 8 0 15221140883250342471186293133764045581124104)) (.B 8 7 (.L 7 8 0 15210227900311081386724103845360291069067719)))
    (.T 7 11
    (.B 4 11 (.L 3 4 0 15221140888443907289883097556613647368208644))
    (.B 4 7
    (.M 5 3 7 7
    (.M 4 4 6 10 (.L 4 7 1 13805220537933154438659938632616553422262400) (.L 4 7 0 15210249167299834375064971970645965055475972))
    (.M 5 7 9 11 (.L 3 4 1 12743269487769900621476800432792311878652032) (.L 3 4 1 12743269674368068975072095699052233478639744)))))))
    (.T 8 10
    (.T 4 10
    (.T 3 11
    (.B 10 11 (.L 4 11 1 15221057126635503959961932534774384588230784))
    (.B 10 3 (.M 2 4 10 10 (.L 3 10 1 14867158146821725821448097570886197751582848) (.L 2 3 1 12389292230517379257726254383042664952762496))))
    (.T 3 11 (.B 4 11 (.L 3 4 1 12743185747055361774411417098196263551897728)) (.B 4 3 (.L 3 4 1 12743196547032827526852884441628628329697408))))
    (.T 4 8
    (.T 3 11
    (.B 8 11 (.M 6 10 8 8 (.L 0 11 1 15221140867989253223730982570969242228603008) (.L 0 11 1 15221140867999235972207779877506028766345344)))
    (.B 8 3 (.M 6 10 8 8 (.L 2 3 1 12389292084803396358044537820941577295237248) (.L 2 3 1 12389292084803398795238990164033993502888064))))
    (.T 3 11 (.B 4 11 (.L 3 4 1 12743185747055361774411269524243673875484800)) (.B 4 3 (.L 3 4 1 12743196547032827526852736867676038653284480))))))
    (.T 7 11
    (.T 6 8
    (.T 4 8
    (.T 3 11
    (.B 8 11 (.M 10 6 8 8 (.L 4 11 1 15221140867989253223730973338548259582120064) (.L 4 11 1 15221140867999235972207770645085046119862400)))
    (.B 8 3
    (.M 10 6 8 8
    (.M 3 3 7 11 (.L 4 11 1 15210165390889523809734370395698638799769728) (.L 2 3 1 12389292084803396358044537820941577295237248))
    (.M 3 3 7 11 (.L 4 11 1 15210165431778861570696137970376297392377984) (.L 2 3 1 12389292084803398795238990164033993502888064)))))
    (.T 3 11 (.B 4 11 (.L 3 4 1 12743185747055362993008498024432364306567296)) (.B 4 3 (.L 3 4 1 12743196547032828745449965367864729084366976))))
    (.T 4 6
    (.T 3 11 (.B 6 11 (.L 0 11 1 15221140888443904852093572853948492534364288)) (.B 6 3 (.L 2 3 1 12389292084808390169477243531459882776268928)))
    (.T 3 11 (.B 4 11 (.L 3 4 1 12743185747055362993008497988403567287603328)) (.B 4 3 (.L 3 4 1 12743196547032828745449965331835932065403008)))))
    (.T 3 7
    (.T 4 8
    (.T 6 8 (.B 8 7 (.L 6 7 1 13805207242352151464194332811488666585927808)) (.B 6 7 (.L 6 7 0 15210249167949031201736976278194985715396998)))
    (.T 4 6
    (.B 6 7
    (.M 7 7 9 11
    (.M 5 3 9 7 (.L 4 6 1 13451240473265317049978543962185748389302400) (.M 0 2 6 4 (.L 6 7 0 15210249167954022570842162564584075562082694) (.L 5 6 0 15210249173146319434510202559993875315843462)))
    (.M 4 6 10 6 (.L 6 7 1 13739870389297244902168381182860664169566336) (.L 3 4 1 12688821816111020044096155717671991129149568))))
    (.B 4 7
    (.M 5 3 7 7
    (.M 4 4 10 6 (.L 4 7 1 13805220537933154438659938632616553422262400) (.L 4 7 0 15210249167299834375064971970645965055475972))
    (.M 5 7 9 11 (.M 3 7 9 11 (.L 3 4 1 12743183087950174601945061672104069750853760) (.L 3 4 1 12743183253454636967742692331513640244744320)) (.L 3 4 1 12743266994818371417442612637303647675093120))))))
    (.T 6 8
    (.T 4 8
    (.B 8 3 (.M 2 4 8 8 (.L 7 8 0 15210227900301098638247306521090581001175560) (.M 2 4 2 8 (.L 2 3 0 15210249173142596020655861066814123891761282) (.L 2 3 0 15210249173142596020433799147862534450585730))))
    (.B 4 3 (.L 3 4 0 15210249173142596020358222530792424429600963)))
    (.T 4 6
    (.B 6 3 (.M 2 4 6 6 (.L 3 6 0 15210249173142594447534881046715913209131203) (.L 3 6 0 15210249173142594447534881046768552328310979)))
    (.B 4 3 (.M 0 2 4 4 (.L 3 6 0 15210249173142594447534942151036550444499139) (.L 3 6 0 15210249173142594447534881046196806281867459))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem branch34_ok : Can true 196160925854182413993997927071114933767822755975429357572 :=
  verify_sound (t := branch34) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
def branch35 : Plan :=
  (.T 8 10
    (.T 3 9
    (.T 4 10
    (.T 6 10
    (.T 7 9
    (.B 10 9 (.L 5 9 1 14513180720165208642416333062737794161184896))
    (.B 10 7 (.M 3 9 7 7 (.L 7 10 1 14867160781586276801595265765733900514758784) (.L 7 9 1 14502275712523079528943811114201557991428224))))
    (.T 7 9
    (.B 6 9 (.L 6 9 1 14513164748330403018113984187865620292571264))
    (.B 6 7
    (.M 7 7 11 9
    (.M 4 10 6 6
    (.M 3 9 11 7 (.L 6 10 1 14856185346016523242882231622691452946747520) (.L 6 9 1 14502275712583941616662162907092348905984128))
    (.M 5 3 7 9
    (.M 3 9 7 11 (.M 4 6 8 10 (.L 4 7 1 13794318206656399816986727534176105248067712) (.L 4 7 1 13794245099116631646911226913208577477578880)) (.L 4 7 1 13794245099116631646613717842520713361887360))
    (.M 6 4 8 10 (.L 5 8 1 14148225181637980860746981139214327958212736) (.L 3 4 1 12688737909242824447493340012439408957198464))))
    (.M 6 6 8 10 (.L 6 7 1 13805207262852520219407433518705008360296576) (.L 6 7 1 13805207262852534726517268894255104834408576))))))
    (.T 4 6
    (.T 7 9 (.B 6 9 (.L 6 9 1 14513164748330403021731316913743768526262400)) (.B 6 7 (.L 3 4 1 12688737909237831854360133465149229704679552)))
    (.T 7 9
    (.B 4 9 (.M 4 4 8 10 (.L 5 9 1 14513180720165210696277408525369629792276608) (.L 3 4 1 12743269653923557371014157850301722373394560)))
    (.B 4 7 (.L 3 4 1 12743269653923558589611313693636149459554432)))))
    (.T 3 7
    (.T 4 10
    (.T 6 10
    (.B 10 7 (.M 9 3 7 7 (.L 7 10 1 14867160781586276801595265765733900514758784) (.L 7 9 1 14502275712523079528943811114201557991428224)))
    (.B 6 7 (.L 5 7 1 13805136793268377340128238291371387054198912)))
    (.T 4 6
    (.B 6 7 (.M 2 4 6 6 (.L 3 6 1 13451240455411815128056509279083157292585088) (.M 0 2 4 6 (.L 3 7 2 12378397876600957297642289534773994931651015) (.L 3 7 2 12378324769061189127566788913806467161162183))))
    (.B 4 7 (.M 0 2 4 4 (.L 3 7 2 12378397897045626178123100688058033996595655) (.M 2 0 6 4 (.L 3 7 2 12378397876600957297642289534773994931651015) (.L 3 7 2 12378324769061189127566788913806467161162183))))))
    (.T 6 10
    (.T 4 10
    (.B 10 3 (.M 2 4 10 10 (.L 3 10 1 14867160805932539412347701047749186411040896) (.L 2 3 1 12389205684983672776302342227471440808775808)))
    (.B 4 3 (.L 3 4 0 15210165431788845228247243247685552684679363)))
    (.T 4 6
    (.B 6 3 (.M 2 4 6 6 (.L 3 6 0 15210165431782425265148030002062825025188035) (.L 3 6 0 15210165431782425265148030002115464144367811)))
    (.B 4 3 (.M 0 2 4 4 (.L 3 6 0 15210165431782425265148091106383462260555971) (.L 3 6 0 15210165431782425265148030001543718097924291)))))))
    (.T 6 8
    (.T 4 8
    (.T 3 7
    (.T 7 9 (.B 8 9 (.L 7 8 1 14159184416517941291015783187696298282979456)) (.B 8 7 (.L 6 7 1 13805204355105429734608317439805971162206336)))
    (.T 3 9 (.B 8 9 (.L 8 9 1 14513164748334129221853953554021556861800576)) (.B 8 3 (.L 2 3 1 12389289426347404788212792013327456734548096))))
    (.T 7 9
    (.T 3 9
    (.B 4 9 (.M 4 4 10 8 (.L 6 9 1 14513180720165210735567497662845077970227328) (.L 3 4 1 12743269653923557371014160192173528606052480)))
    (.B 4 3 (.L 3 4 1 12743196546383790419238376654331421290926208)))
    (.T 3 7
    (.B 4 7
    (.M 4 4 10 8
    (.M 10 4 6 8 (.L 6 7 1 13805204355105431862317759961553318645076096) (.L 6 7 1 13805204355105431862912778138394893942001792))
    (.M 7 7 11 9 (.L 3 4 1 12743269487769899402582065172825316126363776) (.M 4 4 6 8 (.L 5 7 1 13805207262852534687822050323639845258006656) (.L 3 4 1 12743269674408635051571698464693894274355328)))))
    (.B 4 3 (.L 3 4 0 15210165411334192690177345803608797471588547)))))
    (.T 4 6
    (.T 7 9
    (.T 3 9 (.B 6 9 (.L 6 9 1 14513180720165210734973364929719040731779200)) (.B 6 3 (.L 2 3 1 12389289426347406006809872899031160842883200)))
    (.T 3 7
    (.B 6 7
    (.M 4 6 8 6
    (.L 6 7 0 15210165411332924730090927179541855086604678)
    (.M 6 4 10 8
    (.L 5 7 1 13805136793268377339915659165587462788223104)
    (.M 7 7 11 9
    (.M 5 3 9 7 (.L 4 6 1 13451240473265317049978543962185748389302400) (.M 0 2 6 4 (.L 6 7 0 15210249167954022570842162564584075562082694) (.L 5 6 0 15210249173146319434510202559993875315843462)))
    (.M 4 6 10 6 (.L 6 7 1 13739870389297244902168381182860664169566336) (.L 3 4 1 12688821816111020044096155717671991129149568))))))
    (.B 6 3 (.M 2 4 6 6 (.L 3 6 0 15210165411334191117354004319532286251118787) (.L 3 6 0 15210165411334191117354004319584925370298563)))))
    (.T 7 9
    (.T 3 9
    (.B 4 9 (.M 4 6 10 8 (.M 4 4 8 10 (.L 6 9 1 14513180720165210735567497662845077970227328) (.L 3 4 1 12743269653923557371014160192173528606052480)) (.L 3 4 1 12743269653923557371014160156144731587088512)))
    (.B 4 3 (.L 3 4 1 12743196546383790419238376618302624271962240)))
    (.T 3 7
    (.B 4 7
    (.M 0 2 4 4
    (.M 1 3 7 7 (.M 4 4 8 6 (.L 6 7 0 15210165411332924724957714812666880991719879) (.L 4 7 0 15210165411332764977740590195500245057028356)) (.L 3 6 0 15210165411334191123398708375288804959338756))
    (.M 1 3 7 7
    (.M 5 3 7 7
    (.M 2 0 6 4 (.L 6 7 0 15210165411332923506360561275175463119253959) (.L 6 7 0 15210165411332923511493773642054766543794631))
    (.M 0 2 6 4 (.L 3 5 0 15210165411334191471580265242251402833576259) (.L 3 5 0 15210165411334191471580265242164266537075011)))
    (.L 3 6 0 15210165411334191123398708360370631193674051))))
    (.B 4 3 (.M 0 2 4 4 (.L 3 6 0 15210165411334191117354065423852923486486723) (.L 3 6 0 15210165411334191117354004319013179323855043))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem branch35_ok : Can true 1496634766621665777186644341646020220109426990252036 :=
  verify_sound (t := branch35) (by decide +kernel)

theorem branch17_ok : Can true 196160925819928469369054889925716070501034872702243438596 :=
  split_tournament 9 11 _ (by decide +kernel) branch34_ok branch35_ok

theorem branch8_ok : Can true 196160925819928469369054889925754756127253533636579295236 :=
  split_tournament 3 5 _ (by decide +kernel) branch16_ok branch17_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
def branch36 : Plan :=
  (.T 2 10
    (.T 8 10
    (.T 5 7
    (.T 3 7
    (.T 7 11
    (.B 10 11 (.M 2 10 6 8 (.L 8 10 1 14867160781516858070510731793549057946554496) (.L 7 10 2 13794328843077158411600356041624363394183818)))
    (.B 10 7 (.M 2 10 6 8 (.M 6 8 10 10 (.L 7 10 1 14867058409926739315191616872286077183594624) (.L 6 7 1 13805207013561423432149433135116978301440128)) (.L 7 10 1 14867160781577720163968970184305227261022336))))
    (.T 3 11
    (.B 10 11
    (.M 7 3 9 11
    (.M 0 2 10 10 (.L 10 11 0 15221119262764598823800953498093169145848458) (.L 4 11 0 15221111160803481658878207319358572175843781))
    (.M 7 3 11 11 (.L 4 10 1 14867160785477885500446088453452158280142976) (.L 4 10 1 14867160785477885500446946227051585774293120))))
    (.B 10 3
    (.M 6 8 10 10
    (.M 3 3 5 7 (.L 5 10 1 14867158123126719929680404513756871828181120) (.M 4 2 10 10 (.L 3 10 1 14867158146821725821448097570886197751582848) (.L 2 3 1 12389292230517379257726254383042664952762496)))
    (.L 2 3 1 12389292230517379257726109115504830536487040)))))
    (.T 3 11
    (.T 5 11
    (.B 10 11 (.M 2 10 6 8 (.L 6 11 1 15221057126629558790899652433132926716874880) (.M 7 5 11 11 (.L 6 10 1 14867160781577705691917098133863838794911872) (.L 6 10 1 14867160781577720121655681054077668087828608))))
    (.B 10 5 (.M 6 8 10 10 (.L 5 10 1 14867158123126719929084650772995357362884736) (.L 2 5 2 11958994499555821265610636673975112490045765))))
    (.T 3 5
    (.B 10 5 (.M 6 8 10 10 (.L 5 10 1 14867158123126719929085386336915296531255424) (.L 2 3 1 12345649542017792652383866797303171652522112)))
    (.B 10 3
    (.M 6 8 10 10
    (.M 3 3 7 5 (.L 5 10 1 14867158123126719929680404513756871828181120) (.M 4 2 10 10 (.L 3 10 1 14867158146821725821448097570886197751582848) (.L 2 3 1 12389292230517379257726254383042664952762496)))
    (.L 2 3 1 12389292230517379257726109115496034443464832))))))
    (.T 5 7
    (.T 3 7
    (.T 7 11
    (.B 8 11 (.L 8 11 0 15221116562110894320357463795541401863225864))
    (.B 8 7 (.M 2 10 6 8 (.L 6 7 1 13805207013561421304439990613369630818570368) (.L 7 11 0 15110522112657542634427115102442811937554887))))
    (.T 3 11
    (.B 8 11 (.M 2 10 6 8 (.L 0 11 1 15221140867989253223433473500281378112911488) (.M 11 3 5 7 (.L 7 11 0 15221113882561037049120099819132611182756360) (.L 7 11 0 15221114297295748624589456648006005479211528))))
    (.B 8 3 (.L 2 3 1 12389292230517379257131090938663255239561344))))
    (.T 3 5
    (.T 5 11 (.B 8 11 (.L 5 11 0 15221113840358330304382451721885562615914949)) (.B 8 5 (.L 2 5 2 12024415134918709759105273272418711042281797)))
    (.T 3 11 (.B 8 11 (.L 5 11 0 15221111181902338734550705914271442055225797)) (.B 8 3 (.L 2 3 1 12389292230517379257131090938654459146539136))))))
    (.T 2 8
    (.T 3 11
    (.T 5 7
    (.T 7 11
    (.B 8 11 (.L 4 8 1 14159200620449512317249895024812071783764096))
    (.B 8 7 (.M 7 7 9 11 (.L 4 8 1 14159200620449527133844740221707236982657152) (.L 4 8 1 14159116879085792687464570919319799906177152))))
    (.T 5 11 (.B 8 11 (.L 4 8 1 14159200620439371112448069189600098158121088)) (.B 8 5 (.L 4 8 1 14159200620440175773473604686778782588866688))))
    (.T 3 5
    (.T 5 7
    (.B 8 7
    (.M 5 3 9 11
    (.M 9 5 7 7 (.M 7 7 11 9 (.L 4 8 1 14159200620449527133844740221707236982657152) (.L 4 8 1 14159116879085792687464570919319799906177152)) (.L 4 8 1 14159200620449366201639633122271500096508032))
    (.M 9 5 7 7 (.L 4 8 1 14159116879085632973455288840386351280689280) (.L 4 8 1 14159200620449366204558055608684940838572160))))
    (.B 8 5 (.M 5 3 9 11 (.L 4 8 1 14159200620440175734787978459110648998269056) (.L 4 8 1 14159200620440175737706400945524089740333184))))
    (.T 3 7
    (.B 8 7
    (.M 7 3 9 11
    (.M 7 7 11 9 (.M 5 3 9 11 (.L 4 8 1 14159200617204180665055365854439939890745472) (.L 4 8 1 14159200617204180667973788340853380632809600)) (.L 4 8 1 14159116875840447436871021572554791074926720))
    (.M 11 3 7 7 (.L 3 8 1 14159116878436755580148455515669238909767808) (.L 4 8 1 14159200617204182718311978407264460934484096))))
    (.B 8 3 (.M 4 2 8 8 (.L 3 8 0 15210222581984135179102173253088631709774019) (.M 2 4 6 8 (.L 3 8 0 15210222581984135179102908817008570878144707) (.L 3 8 0 15210222581984135179102908996589606019543235)))))))
    (.T 7 11
    (.T 3 5
    (.T 5 11
    (.B 2 11
    (.M 4 2 6 8
    (.M 2 2 6 8 (.M 10 2 6 8 (.L 3 6 1 13440265017208904551451065431691191714058368) (.L 3 6 1 13440265017208904551451065462090489198809216)) (.L 2 4 0 15221140888448898315865782638149860593770626))
    (.L 2 4 0 15221140888448898315865766478864960587833474)))
    (.B 2 5
    (.M 2 2 6 8
    (.M 10 2 8 6 (.L 5 8 2 13097260372896090013032948968748972726063752) (.M 6 2 10 8 (.L 5 10 2 13097260372896090013042396044163422554469707) (.L 5 10 2 13097260372896090013042396187715660676904267)))
    (.L 2 5 0 15210249193595821193913041175603792638386306))))
    (.T 3 11
    (.B 2 11 (.M 2 2 6 8 (.M 0 2 8 6 (.L 3 6 0 15221140888447472208940671184691148603273539) (.L 3 6 0 15221140888447472208940670791189131161776451)) (.L 3 5 0 15221140888447472208940525523643187847246147)))
    (.B 2 3 (.M 2 2 6 8 (.M 0 2 8 6 (.L 3 6 0 15210249187754487228656600442774269793153219) (.L 3 6 0 15210249187754487228654988658510829421080771)) (.L 3 5 0 15210249187754487228059972790327013104955587)))))
    (.T 3 7
    (.T 5 7
    (.B 2 7
    (.M 2 2 6 8
    (.M 10 2 8 6 (.M 8 2 8 6 (.L 6 7 1 13805207013561421304439990613369630818570368) (.L 7 8 2 13794328843077158411600353681447874663580168)) (.L 7 10 2 13805220558378468462452306195641929019209163))
    (.L 2 7 0 15210249166650638584991799078278344333074562)))
    (.B 2 5
    (.M 10 2 6 8
    (.M 3 7 5 5 (.L 2 5 0 15210249173142595672121457530431212501344386) (.L 2 5 0 15210249173142595672121602798540792964063362))
    (.M 3 7 5 5 (.L 2 5 0 15210249173151152313672998078891315247980674) (.L 2 5 0 15210249173151152313673143347000895710699650)))))
    (.T 3 5
    (.B 2 5
    (.M 10 2 6 8
    (.M 7 3 5 5 (.L 2 5 0 15210249173142595672121457530431212501344386) (.L 2 5 0 15210249173142595672121602798540792964063362))
    (.M 7 3 5 5 (.L 2 5 0 15210249173151152313672998078891315247980674) (.L 2 5 0 15210249173151152313673143347000895710699650))))
    (.B 2 3 (.M 2 2 6 8 (.M 0 2 8 6 (.L 2 7 0 15210249166650639997322564160114410889949379) (.L 2 7 0 15210249166650639990720695817062646881202371)) (.L 2 7 0 15210249166650612755992605549685037335326850))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem branch36_ok : Can true 196160925854182413993997942282960821837646329708030722052 :=
  verify_sound (t := branch36) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
def branch37 : Plan :=
  (.T 7 11
    (.T 6 10
    (.T 2 10
    (.T 3 5
    (.T 5 11
    (.B 10 11 (.M 8 6 10 10 (.L 5 10 2 13086284916236038025833897207877672165487242) (.L 5 11 2 13086284916236038026140853356222987682230987)))
    (.B 10 5 (.M 8 6 10 10 (.L 5 10 1 14867160805926753279508346888169294991724672) (.L 5 11 2 13097260372896090013041880688250862404678987))))
    (.T 3 11
    (.B 10 11 (.M 0 2 10 10 (.L 10 11 0 15221119615521258024135296521879102903329418) (.L 5 11 0 15221111181902338734550706004629379550306822)))
    (.B 10 3
    (.M 4 2 10 10
    (.M 4 10 8 6
    (.M 0 2 10 10 (.L 10 11 0 15123115281981189999311868663532829242598026) (.L 0 3 2 11250013257333693117084397256355330127048899))
    (.M 0 2 10 10 (.L 10 11 0 15123115281991172747788665970069615780340362) (.L 0 3 2 11250013257333693117084397256363988781117635)))
    (.M 4 10 8 6 (.L 2 3 1 12389292230517380476323335304775166080061568) (.L 2 3 1 12389292230517380476323480572884746542780544))))))
    (.T 3 11
    (.T 5 11
    (.B 2 11 (.M 2 2 6 10 (.L 6 11 0 15221114297290596317838922132297844001366534) (.M 2 2 8 6 (.L 6 8 1 14148211640071917560690766731623958332575872) (.L 1 2 0 15221140888448899883313831661381164430532738))))
    (.B 2 5 (.L 2 5 2 12035304170715877188491100590635885489316165)))
    (.T 3 5 (.B 2 5 (.L 2 5 2 12035320121396128106693700118450540124332357)) (.B 2 3 (.L 2 5 2 12035320142550682580623098767985024589914630)))))
    (.T 2 6
    (.T 3 5
    (.T 5 11 (.B 6 11 (.L 2 6 2 12024417814529254701199635298228200850612614)) (.B 6 5 (.L 5 6 2 13086284916236037946936938508738892295856518)))
    (.T 3 11 (.B 6 11 (.L 2 6 2 12024417793374700226703627737029561477521798)) (.B 6 3 (.L 2 6 2 12024417814529254700633541616094202130620806))))
    (.T 3 5
    (.T 5 11
    (.B 2 11 (.L 2 6 2 12035320143204884374388461185998805451432454))
    (.B 2 5 (.M 5 5 9 11 (.L 2 6 2 12035320143204884374388461365579840592830982) (.M 5 5 7 11 (.L 2 6 2 12035320143204884374388461365623683618988550) (.L 2 5 2 12035320142550682581189928012908455127699781)))))
    (.T 3 11 (.B 2 11 (.L 2 6 2 12035320143199719688237461184152809689866758)) (.B 2 3 (.L 2 6 2 12035320143204884374388322979533440705651206))))))
    (.T 3 7
    (.T 5 7
    (.T 2 6
    (.T 6 10
    (.B 10 7 (.M 8 6 10 10 (.L 7 10 1 14867058409926739315191616872286077183594624) (.L 6 7 1 13805207013561423432149433135116978301440128)))
    (.B 6 7 (.L 6 7 0 15210249167949029983139822740703567842931078)))
    (.T 2 10
    (.B 10 7 (.M 10 2 8 6 (.M 6 8 10 10 (.L 7 10 1 14867058409926739315191616872286077183594624) (.L 6 7 1 13805207013561423432149433135116978301440128)) (.L 7 10 1 14867160781577720163968970184305227261022336)))
    (.B 2 7 (.M 7 7 9 11 (.L 1 2 1 12035312023390886929346441672517760869733504) (.M 2 2 8 6 (.L 3 6 2 12378324769061191413291397440864593408979399) (.L 1 2 1 12035312168450680414365679456167714418857088))))))
    (.T 6 10
    (.T 2 10
    (.B 10 5 (.M 3 7 5 5 (.L 9 10 0 15123115614288187726953203043153001079939722) (.L 9 10 0 15123115614288187727548221219994576376865418)))
    (.B 2 5 (.M 3 7 5 5 (.L 1 2 1 12035312023390888147943667808593792580981888) (.L 1 2 1 12035312023390888147943667844059639646524544))))
    (.T 2 6
    (.B 6 5 (.L 5 6 0 15210249173142594492274731006382630778724677))
    (.B 2 5 (.M 3 7 5 5 (.L 2 5 0 15210249173142594801454026717271854806999170) (.L 3 5 0 15210249173142594801761068975568083027767619))))))
    (.T 6 10
    (.T 2 10
    (.T 3 5
    (.B 10 5 (.M 7 3 5 5 (.L 9 10 0 15123115614288187726953203043153001079939722) (.L 9 10 0 15123115614288187727548221219994576376865418)))
    (.B 10 3
    (.M 4 2 10 10
    (.M 4 10 8 6 (.L 9 10 0 15123115614288188946145447373807860947919498) (.L 9 10 0 15123115614379301333036851362040436490805898))
    (.M 4 10 8 6 (.L 2 3 1 12389205684988664149945650069843468549361792) (.L 2 3 1 12389205684988664150540668246685043846287488)))))
    (.T 3 5
    (.B 2 5 (.M 7 3 5 5 (.L 1 2 1 12035312023390888147943667808593792580981888) (.L 1 2 1 12035312023390888147943667844059639646524544)))
    (.B 2 3 (.L 2 3 1 12389216464521620736118579769476856614228096))))
    (.T 2 6
    (.T 3 5
    (.B 6 5 (.L 5 6 0 15210249173142594448148938590448665901949253))
    (.B 6 3 (.M 4 2 6 6 (.L 3 6 0 15210249173142594447534881046715913209131203) (.L 3 6 0 15210249173142594447534881046768552328310979))))
    (.T 3 5
    (.B 2 5 (.M 7 3 5 5 (.L 2 5 0 15210249173142594801454026717271854806999170) (.L 3 5 0 15210249173142594801761068975568083027767619)))
    (.B 2 3 (.L 3 5 0 15210249173142594453282003365078681328562371)))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem branch37_ok : Can true 196160925854182326881712015593316576126664433162181410820 :=
  verify_sound (t := branch37) (by decide +kernel)

theorem branch18_ok : Can true 196160925854182413993997927071153619098893511747592257540 :=
  split_tournament 6 8 _ (by decide +kernel) branch36_ok branch37_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
def branch19 : Plan :=
  (.T 8 10
    (.T 3 7
    (.T 5 7
    (.T 2 6
    (.T 6 10
    (.T 7 9 (.B 10 9 (.L 7 9 1 14513180720165193787040013184634161304703104)) (.B 10 7 (.L 7 10 1 14867160781586276801593864966110132522717312)))
    (.T 7 9
    (.B 6 9 (.M 6 6 8 10 (.L 7 9 1 14513180720165210731344300903276673986465920) (.L 5 6 1 13451226952138929127340727656255771558809728)))
    (.B 6 7 (.L 5 6 1 13451226952143920501281617221103377179218048))))
    (.T 2 10
    (.T 7 9 (.B 10 9 (.L 5 10 1 14867077044118351168425412465558562525679744)) (.B 10 7 (.L 7 10 1 14867160781586276805520510732765330007658624)))
    (.T 7 9
    (.B 2 9
    (.M 5 7 9 9
    (.M 3 7 9 9 (.M 2 2 8 10 (.L 3 8 2 12378324769710387170371005210808787799937609) (.L 1 2 1 12035312023380904181167298740244265975944320)) (.L 1 2 1 12035312023385895555405697375779735712044160))
    (.L 1 2 1 12035312023385895555405552107670155249325184)))
    (.B 2 7 (.L 1 2 1 12035312023385895554810533930828579952399488)))))
    (.T 5 9
    (.T 2 6
    (.T 6 10
    (.B 10 9 (.L 7 9 1 14513164748264549559475804153492618378743936))
    (.B 6 9 (.M 6 6 8 10 (.L 7 9 1 14513164748333953429838299713224562879238272) (.L 5 6 1 13451227159840944712221284860355731943854208))))
    (.T 2 10
    (.B 10 9 (.L 5 10 1 14867077043469314061108559011992250484527232))
    (.B 2 9
    (.M 7 5 9 9
    (.M 3 7 9 9 (.M 2 2 8 10 (.L 3 8 2 12378324769710387170371005210808787799937609) (.L 1 2 1 12035312023380904181167298740244265975944320)) (.L 1 2 1 12035312023385895555405697375779735712044160))
    (.L 1 2 1 12035312023385895555405552107670155249325184)))))
    (.T 6 10
    (.T 2 10
    (.B 10 5 (.M 3 7 5 5 (.L 5 10 1 14867160805926755330347107801764557686050944) (.L 5 10 1 14867160805926755330347253069874138148769920)))
    (.B 2 5 (.M 3 7 5 5 (.L 1 2 1 12035312023385896774002778243746186960573568) (.L 1 2 1 12035312023385896774002778279212034026116224))))
    (.T 2 6
    (.B 6 5 (.L 5 6 0 15210165431782583766212908490404729682682181))
    (.B 2 5 (.M 3 7 5 5 (.L 2 5 0 15210165431783851725992432430695450414162050) (.L 3 5 0 15210165431783851726299474688991678634930499)))))))
    (.T 6 10
    (.T 2 10
    (.T 3 5
    (.T 5 9
    (.B 10 9 (.L 9 10 0 15123031872929444612796462837744584006083145))
    (.B 10 5 (.M 7 3 5 5 (.L 5 10 1 14867160805926755330347107801764557686050944) (.L 5 10 1 14867160805926755330347253069874138148769920))))
    (.T 3 9
    (.B 10 9 (.L 9 10 0 15123031872929286156471434309069396918182473))
    (.B 10 3 (.M 4 2 10 10 (.L 3 10 1 14867160805932539412347701047749186411040896) (.L 2 3 1 12389205684983672776302342227471440808775808)))))
    (.T 5 9
    (.T 3 9
    (.B 2 9 (.M 1 3 9 9 (.L 9 10 0 15123031872929447089281004300579524860744265) (.L 1 2 1 12035312148006171248394796204932369602057344)))
    (.B 2 3 (.L 2 3 1 12389216464521619517521426268023031853748352)))
    (.T 3 5
    (.B 2 5 (.M 7 3 5 5 (.L 1 2 1 12035312023385896774002778243746186960573568) (.L 1 2 1 12035312023385896774002778279212034026116224)))
    (.B 2 3 (.L 2 3 1 12389216464521619517521426231985438741762176)))))
    (.T 2 6
    (.T 3 9
    (.T 5 9
    (.B 6 9 (.M 7 3 9 9 (.L 6 9 1 14513164748330403018113911553815159388246144) (.L 4 6 1 13451227159840945931125610121398047449288832)))
    (.B 6 5 (.L 4 6 1 13451156710757169330881855308044640239489152)))
    (.T 3 5
    (.B 6 5 (.L 5 6 0 15210165431782425265762087545795577718006085))
    (.B 6 3 (.M 4 2 6 6 (.L 3 6 0 15210165431782425265148030002062825025188035) (.L 3 6 0 15210165431782425265148030002115464144367811)))))
    (.T 5 9
    (.T 3 9
    (.B 2 9 (.M 1 3 9 9 (.L 8 9 0 15210144158942356781383011057843769149002313) (.L 1 2 1 12035225623566170754471184799867025593472128)))
    (.B 2 3 (.L 2 3 0 15210165431783854163569485220143054683381890)))
    (.T 3 5
    (.B 2 5 (.M 7 3 5 5 (.L 2 5 0 15210165431783851725992432430695450414162050) (.L 3 5 0 15210165431783851726299474688991678634930499)))
    (.B 2 3 (.L 3 5 0 15210165431783851377820409078502276935725251)))))))
    (.T 7 9
    (.T 2 6
    (.T 6 8
    (.T 5 9
    (.T 3 9
    (.B 8 9 (.L 6 8 1 14159200637648837165531248592247036775764096))
    (.B 8 3 (.M 4 2 8 6 (.L 3 8 2 12389300207867719306311053273692877737198088) (.L 3 8 2 12389300207867731647025819899827493137842696))))
    (.T 3 5
    (.B 8 5 (.L 5 8 2 13097260372896090013022766344337767543636488))
    (.B 8 3
    (.M 4 2 8 6
    (.M 3 5 7 9 (.L 3 8 2 12389300207867719306311064838945516917654024) (.L 3 8 2 12389300207867719306311064805731469665796616))
    (.M 3 5 7 9 (.L 3 8 2 12389300207867731647025831465080132318298632) (.L 3 8 2 12389300207867731647025831431866085066441224))))))
    (.T 5 9
    (.T 3 9 (.B 6 9 (.L 6 9 1 14513180720165210734972406851953041768976512)) (.B 6 3 (.L 3 6 2 12389213804802660376342997232536130181685638)))
    (.T 3 5 (.B 6 5 (.L 5 6 2 13086284916236037946936936202891552698163590)) (.B 6 3 (.L 3 6 2 12389213804802660376390368471317416310235526)))))
    (.T 2 8
    (.T 5 9
    (.T 3 9 (.B 8 9 (.L 2 8 2 11969969956267060854232745189162972694745608)) (.B 8 3 (.L 3 8 2 12389213805451857200942028065753372748710408)))
    (.T 3 5
    (.B 8 5 (.L 5 8 2 13097260372896090013032948947066455216128520))
    (.B 8 3 (.M 3 5 7 9 (.L 3 8 2 12389213805451857200942039631006011929166344) (.L 3 8 2 12389213805451857200942039597791964677308936)))))
    (.T 5 9
    (.T 3 9 (.B 2 9 (.L 2 8 2 12035306850270738330968791535093271948464713)) (.B 2 3 (.L 2 3 0 15210165411339185283310552657499098712121474)))
    (.T 3 5 (.B 2 5 (.L 2 5 0 15210165411339183715938138765889626906304642)) (.B 2 3 (.L 2 5 0 15210165411339183715936749153484467157610626))))))
    (.T 6 8
    (.T 2 8
    (.T 3 5
    (.T 5 7 (.B 8 7 (.L 7 8 0 15210165406140606840478003666916781150208455)) (.B 8 5 (.L 5 8 2 13097260372896090013032211080690002647613960)))
    (.T 3 7
    (.B 8 7 (.L 7 8 0 15210165406140606801792377439248647559610823))
    (.B 8 3 (.M 4 2 8 8 (.L 7 8 0 15210165406140627866720396254819918528676360) (.M 2 4 2 8 (.L 2 3 0 15210165411334192690474984339630496933748866) (.L 2 3 0 15210165411334192690252922420678907492573314))))))
    (.T 3 5
    (.T 5 7
    (.B 2 7 (.M 3 5 7 7 (.M 2 2 6 8 (.L 7 8 0 15210165406140606841082614168977025802994119) (.L 2 7 0 15210165411332606327979456886757837786587266)) (.L 2 5 0 15210165411334192341940726071357166006050946)))
    (.B 2 5 (.L 2 5 0 15210165411334192341940580803247585543331970)))
    (.T 3 7
    (.B 2 7 (.M 1 3 7 7 (.L 7 8 0 15210165406140606801792377421515724029194695) (.L 2 4 0 15210165411334192341997394469151601748615298)))
    (.B 2 3 (.M 4 2 8 2 (.L 2 3 0 15210165411334192690474984339630496933748866) (.L 2 3 0 15210165411334192690252922420678907492573314))))))
    (.T 2 6
    (.T 3 7
    (.T 5 7 (.B 6 7 (.L 6 7 0 15210165411332923511493773642050437214138758)) (.B 6 5 (.L 5 6 0 15210165411334191162093854279199003820712261)))
    (.T 3 5
    (.B 6 5 (.L 5 6 0 15210165411334191117968061863265038943936837))
    (.B 6 3 (.M 4 2 6 6 (.L 3 6 0 15210165411334191117354004319532286251118787) (.L 3 6 0 15210165411334191117354004319584925370298563)))))
    (.T 5 7
    (.T 3 7
    (.B 2 7 (.M 2 2 8 6 (.L 7 8 0 15210165406140606841082614168977025802994119) (.L 2 7 0 15210165411332606327979456886757837786587266)))
    (.B 2 3 (.L 2 3 0 15210165411334191471655750436443415910555778)))
    (.T 3 5 (.B 2 5 (.L 2 5 0 15210165411334191471273149990088227848986754)) (.B 2 3 (.L 2 5 0 15210165411334191471271760377683068100292738))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem branch19_ok : Can true 1496634766621665777186644380331351290865199153152004 :=
  verify_sound (t := branch19) (by decide +kernel)

theorem branch9_ok : Can true 196160925819928469369054889925754755832105628474406338564 :=
  split_tournament 9 11 _ (by decide +kernel) branch18_ok branch19_ok

theorem branch4_ok : Can true 196160925819928469369054889925754756127253533585039687684 :=
  split_tournament 2 4 _ (by decide +kernel) branch8_ok branch9_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
def branch20 : Plan :=
  (.T 2 6
    (.T 4 6
    (.T 5 7
    (.T 6 10
    (.T 8 10
    (.T 7 11 (.B 10 11 (.L 5 11 1 15221057126635502547332114639267387493060736)) (.B 10 7 (.L 7 10 1 14867058409926739315191616854553154707787904)))
    (.T 7 11 (.B 8 11 (.L 7 8 1 14159100675813386720805541423592410503188608)) (.B 8 7 (.L 6 7 1 13739786399292875099701332410625641147011200))))
    (.T 6 8
    (.T 7 11 (.B 8 11 (.L 7 8 0 15221140883250340028858555807474787654631944)) (.B 8 7 (.L 6 7 1 13805207242352151464194259871474907054084224)))
    (.T 7 11 (.B 6 11 (.L 5 6 0 15221140888443904852315505338526412852191622)) (.B 6 7 (.L 6 7 0 15210249167949029978006610391557187028414854)))))
    (.T 8 10
    (.T 6 10
    (.T 5 11
    (.B 10 11 (.L 6 11 1 15221057126635502547227336556327227448103040))
    (.B 10 5 (.M 5 5 9 11 (.L 6 10 1 14867160805926755330346369373748770613497984) (.L 4 5 1 13097249528737742388291093679589663095656576))))
    (.T 5 11 (.B 6 11 (.L 5 6 1 13451143211434374247646729296477993369866368)) (.B 6 5 (.L 5 6 1 13451156711406206438198563475768449342115968))))
    (.T 6 8
    (.T 5 11 (.B 8 11 (.L 1 11 1 15221140867989253223433400866230506502232192)) (.B 8 5 (.L 4 5 1 13097249549182408831280016035415288535847040)))
    (.T 5 11 (.B 6 11 (.L 5 6 1 13451143211434374247042266386670678782513280)) (.B 6 5 (.L 5 6 1 13451156711406206437594100565961134754762880))))))
    (.T 4 10
    (.T 8 10
    (.T 5 11
    (.T 7 11 (.B 10 11 (.L 6 10 1 14867160781577705691917025140084029384298624)) (.B 10 7 (.L 7 10 1 14867058409926739315490526742602039675326592)))
    (.T 5 7
    (.B 10 7 (.L 7 10 1 14867058409926754132085371939497204874219648))
    (.B 10 5 (.M 5 5 9 11 (.L 6 10 1 14867160781586118306882120080082774335950976) (.L 4 5 1 13097249736429775224694853577152836942958720)))))
    (.T 5 11
    (.T 7 11
    (.B 8 11 (.M 4 10 8 8 (.L 8 11 0 15112223545586014247351814167214951424885256) (.L 8 10 1 14856169104449503926702225572461760622628992)))
    (.B 8 7 (.M 7 7 9 11 (.L 7 8 1 14159184665758334182271533317584744272892032) (.L 7 8 1 14159184665817755304157231570779902235644032))))
    (.T 5 7 (.B 8 7 (.L 3 7 2 12378324769056186630913331494121656629100999)) (.B 8 5 (.L 4 5 1 13097249736434766598645187874966181853794432)))))
    (.T 4 8
    (.T 5 11
    (.T 7 11 (.B 8 11 (.L 6 8 1 14159100675813387591223940038835184643870848)) (.B 8 7 (.L 6 8 1 14159116875779586219886141053983731810570368)))
    (.T 5 7
    (.B 8 7 (.M 7 5 9 11 (.L 6 8 1 14159116875130549112569287600417419769417856) (.L 6 8 1 14159116875189811778129957324937390644269184)))
    (.B 8 5
    (.M 6 4 8 8
    (.M 2 6 8 8 (.L 5 8 0 15210225241195887924665897574074139893584197) (.L 5 8 0 15210225241195887924665897574117982919741765))
    (.M 7 5 9 11 (.L 4 5 1 13097249736434765341352944930096817390751872) (.L 4 5 1 13097249736480321534798592736902388640387200))))))
    (.T 7 11
    (.T 5 11 (.B 4 11 (.L 2 4 0 15221140888448898664121442040383431611003906)) (.B 4 5 (.L 4 5 0 15210249193595979688933229119555476361859332)))
    (.T 5 7
    (.B 4 7 (.M 7 7 9 11 (.M 5 7 9 11 (.L 3 4 1 12743269487769899402879574248021110253424768) (.L 3 4 1 12743269674368067756474869514281031853412480)) (.L 3 4 1 12743269674368067755879851337439456556486784)))
    (.B 4 5 (.M 5 7 9 11 (.L 4 5 1 13097176628894999647157522879889839418511488) (.L 4 5 1 13097176628940555840603170686695410668146816))))))))
    (.T 4 10
    (.T 2 10
    (.T 8 10
    (.T 5 11
    (.T 7 11 (.B 10 11 (.L 6 10 1 14867160781577705691917025499809049620516992)) (.B 10 7 (.L 7 10 1 14867058409926739315490527102327059911544960)))
    (.T 5 7
    (.B 10 7 (.L 7 10 1 14867058409926754132085372299222225110438016))
    (.B 10 5
    (.M 6 2 10 10
    (.L 5 10 1 14867158123126719929084650755262434887078016)
    (.M 5 5 9 11 (.L 6 10 1 14856269087388656706219546644755857428713600) (.M 2 6 8 10 (.L 1 5 2 11605014209352740133483887480120929242861893) (.L 1 5 2 11605014209352740133483887623673167365296453)))))))
    (.T 5 11
    (.T 7 11
    (.B 8 11 (.M 6 2 8 10 (.L 5 8 1 14159200617194185575863752346715586961346688) (.L 6 8 1 14159200617143479513074526554249189317677184)))
    (.B 8 7 (.L 2 7 2 11969886214903325030290828907067044408623559)))
    (.T 5 7
    (.B 8 7 (.M 3 1 7 5 (.L 2 7 2 12024331186522280654382667673944491091329479) (.L 2 7 2 12024331393565117888458919361598032218980807)))
    (.B 8 5 (.M 2 10 8 8 (.L 3 8 2 12378324769710385948500970352371396740940296) (.M 6 2 8 10 (.L 5 8 1 14148225143339800154814228743349943015313536) (.L 5 8 0 15210225241205870673142694880654769457484101)))))))
    (.T 2 8
    (.T 5 11
    (.T 7 11 (.B 8 11 (.L 6 8 1 14159100675813387591224085630640988323844224)) (.B 8 7 (.L 6 8 1 14159116875779586219886286645789535490543744)))
    (.T 5 7
    (.B 8 7 (.M 7 5 9 11 (.L 6 8 1 14159116875130549112569433192223223449391232) (.L 6 8 1 14159116875189811778130102916743194324242560)))
    (.B 8 5 (.M 6 2 8 8 (.L 5 8 0 15210225241205870673142694880610926431326533) (.L 5 8 0 15210225241205870673142694880654769457484101)))))
    (.T 7 11
    (.T 5 11
    (.B 2 11 (.L 1 2 0 15221140888448898664716605489838186142113922))
    (.B 2 5 (.M 2 2 4 10 (.L 4 5 0 15210249193595982126722699657789809380053317) (.L 2 5 0 15210249193595821193913040815878772402167938))))
    (.T 5 7
    (.B 2 7
    (.M 2 2 4 10
    (.M 1 5 7 7
    (.M 6 2 4 10 (.L 4 7 0 15210249167309818342138995448772940195975556) (.L 7 10 2 13805220537933799581971422408303107222320587))
    (.M 6 2 10 4 (.M 5 7 9 11 (.L 4 10 2 12732304833724354610953212990669717493032202) (.L 1 5 2 11615989873695000507773983655723608995811781)) (.L 2 6 0 15210249173151152313729813690913320431264002)))
    (.L 2 7 0 15210249166650638584990178070642867106226306)))
    (.B 2 5
    (.M 2 2 4 10
    (.L 4 7 0 15210249167309818342138995448777280226873669)
    (.M 6 2 10 2 (.L 2 5 0 15210249173151152313672997719166295011762306) (.M 6 2 8 2 (.L 2 5 0 15210249173142595672121457170706192265126018) (.L 2 5 0 15210249173142594801454026357546834570780802)))))))))
    (.T 2 8
    (.T 4 8
    (.T 5 11
    (.T 7 11 (.B 8 11 (.L 6 8 1 14159100675813387591223940362531407861125248)) (.B 8 7 (.L 6 8 1 14159116875779586219886141377679955027824768)))
    (.T 5 7
    (.B 8 7 (.M 7 5 9 11 (.L 6 8 1 14159116875130549112569287924113642986672256) (.L 6 8 1 14159116875189811778129957648633613861523584)))
    (.B 8 5 (.M 6 2 8 8 (.L 5 8 0 15210225241195887924665897574074139893584197) (.L 5 8 0 15210225241195887924665897574117982919741765)))))
    (.T 5 7
    (.T 7 11
    (.B 4 11 (.L 4 7 0 15221140888442478397506271421247633630187780))
    (.B 4 7
    (.M 1 5 7 7
    (.M 6 2 4 8
    (.L 4 7 0 15210249167299835593355169360360173475479812)
    (.M 2 6 4 4 (.L 4 7 0 15210249167299652378229355124079488405094660) (.M 2 6 10 4 (.L 4 7 0 15210249167309818342138995448772940195975556) (.L 7 10 2 13805220537933799581971422408303107222320587))))
    (.L 4 7 0 15210249167299835599399873418927112623771908))))
    (.T 5 11 (.B 4 11 (.L 5 8 0 15221140882601144425619405974043557208805829)) (.B 4 5 (.L 5 8 0 15210225241195886744754297630239918053413189)))))
    (.T 2 4
    (.T 5 7
    (.T 7 11
    (.B 4 11 (.L 4 7 0 15221140888442478352776016095506354166059268))
    (.B 4 7
    (.M 7 7 9 11
    (.M 8 2 10 4 (.L 4 7 2 12743280290379731979392793683234714976551495) (.L 4 8 2 12743280290379732018386111604880349399388808))
    (.M 8 2 4 4 (.L 4 7 2 12732304833724036399301957547630791663841735) (.M 3 1 7 5 (.L 2 7 2 12024331186522280654113492819917487043015111) (.L 2 7 2 12024331393565117888189744507571028170666439))))))
    (.T 5 11 (.B 4 11 (.L 5 8 0 15221140882601119666809175533472319935893957)) (.B 4 5 (.L 4 8 2 12743280290379732018386111604872238389568201))))
    (.T 7 11
    (.T 5 11
    (.B 2 11 (.L 2 4 0 15221140888448898664036418672719877073019010))
    (.B 2 5 (.M 2 2 10 4 (.L 4 5 0 15210249193595982126722699657789809380053317) (.L 2 5 0 15210249193595821193913040815878772402167938))))
    (.T 5 7
    (.B 2 7
    (.M 2 2 10 4
    (.M 1 5 7 7
    (.M 6 2 4 10 (.L 4 7 0 15210249167309818342138995448772940195975556) (.L 7 10 2 13805220537933799581971422408303107222320587))
    (.M 6 2 10 4 (.M 5 7 9 11 (.L 4 10 2 12732304833724354610953212990669717493032202) (.L 1 5 2 11615989873695000507773983655723608995811781)) (.L 2 6 0 15210249173151152313729813690913320431264002)))
    (.L 2 7 0 15210249166650638584990178070642867106226306)))
    (.B 2 5
    (.M 2 2 10 4
    (.L 4 7 0 15210249167309818342138995448777280226873669)
    (.M 6 2 10 2 (.L 2 5 0 15210249173151152313672997719166295011762306) (.M 6 2 8 2 (.L 2 5 0 15210249173142595672121457170706192265126018) (.L 2 5 0 15210249173142594801454026357546834570780802)))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem branch20_ok : Can true 196160925854182413993997927071153619394039165058414018564 :=
  verify_sound (t := branch20) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
def branch42 : Plan :=
  (.T 4 8
    (.T 1 11
    (.T 2 6
    (.T 6 8
    (.T 8 10
    (.B 10 11 (.M 7 11 9 11 (.L 6 11 1 15221057126630511173296850378205782015217792) (.L 2 11 1 15221057126630510148269379069748655023722624)))
    (.B 8 11 (.L 2 11 1 15221140867989253223730973356325059416559744)))
    (.T 6 10
    (.B 10 11 (.L 10 11 0 15123115281981189999609523020059141846381194))
    (.B 6 11 (.M 4 8 6 6 (.L 0 1 1 11648157089654586196054013636477822264218752) (.L 0 1 1 11648157089654586196054158904587402726937728)))))
    (.T 2 8
    (.T 8 10
    (.B 10 11 (.M 7 11 9 11 (.L 4 11 1 15221057126630511173287403339441037598527616) (.L 2 11 1 15221057126630510109574308109114782142697600)))
    (.B 8 11 (.L 2 11 1 15221140867989253185035902395691186535534720)))
    (.T 2 10
    (.B 10 11 (.M 10 2 4 8 (.L 10 11 0 15123115281331994397282014810149509126730378) (.L 10 11 0 15123115281341977145758812116686295664472714)))
    (.B 2 11 (.M 10 2 4 8 (.L 1 2 1 12035228282676350519763500114304301984912512) (.L 1 2 1 12035228282676350519763645382413882447631488))))))
    (.T 6 10
    (.T 2 8
    (.T 8 10
    (.B 10 1
    (.M 1 1 7 11
    (.M 11 1 11 7 (.L 8 10 1 14867160781516858075950970633606933380862080) (.L 4 11 1 15221057126635502547525802010442354400170112))
    (.M 4 8 10 10
    (.M 2 8 10 10 (.M 0 2 10 10 (.L 1 10 1 14867158146827352278680453925689822167176832) (.L 0 1 1 11681334724599991916212082537807281086338176)) (.L 0 1 1 11681334620424386322598602755964939010905216))
    (.L 0 1 1 11681334620424386322598457487855358548186240))))
    (.B 8 1
    (.M 6 10 8 8
    (.M 1 1 7 11 (.L 2 11 1 15210165390889523810069686121608217541480576) (.L 0 1 1 11681334620424383884808986967921367043609728))
    (.M 1 1 7 11 (.L 2 11 1 15210165431778861571031453696285876134088832) (.L 0 1 1 11681334620424386322003439311013783251260544)))))
    (.T 2 10
    (.B 10 1
    (.M 0 2 10 10
    (.M 10 2 4 8 (.L 10 11 0 15123115281991172748690783236398913645748874) (.L 10 11 0 15123115281991175185885235579491329853399690))
    (.M 10 2 4 8 (.L 0 1 1 11681334724599993134809308673892108890608768) (.L 0 1 1 11681334724599993134809308709357955956151424))))
    (.B 2 1 (.M 10 2 4 8 (.L 1 2 1 12035236382659449834104192929368650581546112) (.L 1 2 1 12035236382659449834104192964834497647088768)))))
    (.T 6 8
    (.T 2 8
    (.B 8 1
    (.M 10 6 8 8
    (.M 1 1 7 11 (.L 2 11 1 15210165390889523810069686121608217541480576) (.L 0 1 1 11681334620424383884808986967921367043609728))
    (.M 1 1 7 11 (.L 2 11 1 15210165431778861571031453696285876134088832) (.L 0 1 1 11681334620424386322003439311013783251260544))))
    (.B 2 1 (.L 1 2 1 12035236382659449834104047661259070118827136)))
    (.T 2 6
    (.B 6 1 (.M 4 8 6 6 (.L 0 1 1 11681334620429377696241692660702419664835712) (.L 0 1 1 11681334620429377696241837928812000127554688)))
    (.B 2 1 (.L 1 2 1 12035236382659449834104047661250274025804928))))))
    (.T 4 10
    (.T 6 10
    (.T 2 10
    (.T 1 11
    (.B 10 11 (.M 2 10 8 4 (.L 10 11 0 15123115281991172748690783236403242971476618) (.L 10 11 0 15123115281991175185885235579495659179127434)))
    (.B 10 1
    (.M 0 2 10 10
    (.M 2 10 8 4 (.L 10 11 0 15123115281991172748690783236398913645748874) (.L 10 11 0 15123115281991175185885235579491329853399690))
    (.M 2 10 8 4 (.L 0 1 1 11681334724599993134809308673892108890608768) (.L 0 1 1 11681334724599993134809308709357955956151424)))))
    (.T 1 11
    (.B 2 11 (.M 2 10 8 4 (.L 1 2 1 12035228282676350519773092421794376998196352) (.L 1 2 1 12035228282676350519773092457260224063739008)))
    (.B 2 1 (.M 2 10 8 4 (.L 1 2 1 12035236382659449834104192929368650581546112) (.L 1 2 1 12035236382659449834104192964834497647088768)))))
    (.T 2 6
    (.T 1 11
    (.B 6 11 (.M 4 10 6 6 (.M 8 4 6 6 (.L 0 1 1 11648157089654586196054013636477822264218752) (.L 0 1 1 11648157089654586196054158904587402726937728)) (.L 0 1 1 11648157089654586196649177081428978023863424)))
    (.B 6 1 (.M 4 10 6 6 (.M 8 4 6 6 (.L 0 1 1 11681334620429377696241692660702419664835712) (.L 0 1 1 11681334620429377696241837928812000127554688)) (.L 0 1 1 11681334620429377696836856105653575424480384))))
    (.T 1 11 (.B 2 11 (.L 1 2 1 12035228282676350519773092421785580905174144)) (.B 2 1 (.L 1 2 1 12035236382659449834104192929359854488523904)))))
    (.T 4 6
    (.T 2 6
    (.T 1 11
    (.B 6 11 (.M 10 4 6 6 (.M 8 4 6 6 (.L 0 1 1 11648157089654586196054013636477822264218752) (.L 0 1 1 11648157089654586196054158904587402726937728)) (.L 0 1 1 11648157089654586196649177081428978023863424)))
    (.B 6 1 (.M 10 4 6 6 (.M 8 4 6 6 (.L 0 1 1 11681334620429377696241692660702419664835712) (.L 0 1 1 11681334620429377696241837928812000127554688)) (.L 0 1 1 11681334620429377696836856105653575424480384))))
    (.T 1 11 (.B 2 11 (.L 1 2 1 12035228282676350519763500078838454919369856)) (.B 2 1 (.L 1 2 1 12035236382659449834094600586412728502719616))))
    (.T 2 4
    (.T 1 11
    (.B 4 11 (.M 1 11 7 11 (.L 4 7 0 15221140888442478391461642323170158429356292) (.M 1 11 9 11 (.L 4 9 0 15221140861395700673283782489027837655793924) (.L 4 11 0 15219153186866833324475267347944917884748036))))
    (.B 4 1 (.M 5 1 11 1 (.L 0 1 1 11681334620429378915434082277191123817272448) (.L 1 4 0 15210249193597247649093950396705984456953921))))
    (.T 1 11
    (.B 2 11 (.M 5 1 11 11 (.L 1 2 1 12035228282676350520070601510206505204061312) (.M 1 5 1 11 (.L 1 2 1 12035236382659449834401702017780778787411072) (.L 1 4 0 15210249193597247649093950054150937799827521))))
    (.B 2 1 (.M 5 1 11 1 (.L 1 2 1 12035236382659449834401702017780778787411072) (.L 1 4 0 15210249193597247649093950054150937799827521))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem branch42_ok : Can true 196160925854182414003967137039501802814590049876926136324 :=
  verify_sound (t := branch42) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
def branch43 : Plan :=
  (.T 1 7
    (.T 2 8
    (.T 4 8
    (.T 6 10
    (.T 8 10
    (.B 10 7 (.M 7 7 9 11 (.L 8 10 1 14867160781586261946313466193338877881356416) (.L 5 7 1 13805207242347162566218524431905216365596800)))
    (.B 8 7 (.L 5 7 1 13805207242352153940159413996752821986005120)))
    (.T 6 8 (.B 8 7 (.L 6 7 1 13805207242352151464194332829300618573910144)) (.B 6 7 (.L 6 7 0 15210249167949031202034483042472422673248646))))
    (.T 4 10
    (.T 6 10
    (.B 10 7 (.M 8 4 10 10 (.M 2 8 10 10 (.L 7 10 1 14867058409926739315193018013910601590116480) (.L 5 7 1 13805207242352153940669574845012324131803264)) (.L 5 7 1 13805207242352153940669429576902743669084288)))
    (.B 6 7 (.L 5 7 1 13805136793268378558725391846674756914647168)))
    (.T 4 6
    (.B 6 7 (.M 2 8 6 4 (.L 6 7 0 15210249167299813350031727735120144073781638) (.L 6 7 0 15210249167299835594266808644296958667420038)))
    (.B 4 7 (.M 5 1 7 7 (.L 4 7 0 15210249167299835593355169360360173475479812) (.L 4 7 0 15210249167299835593355169360404016501637380))))))
    (.T 2 10
    (.T 4 10
    (.T 6 10
    (.B 10 7 (.M 8 2 10 10 (.L 7 10 1 14867058409926739315193018013910601590116480) (.L 5 7 1 13805207242352153940669574845012324131803264)))
    (.B 6 7 (.L 5 7 1 13805136793268378558725537114784337377366144)))
    (.T 4 6
    (.B 6 7 (.M 2 10 6 4 (.M 10 4 6 6 (.L 6 8 2 13451240475862109364967677970725070563746505) (.L 7 8 0 15210227900311059103496440562985466348204487)) (.L 6 7 0 15210249167309818342743605950833745205162374)))
    (.B 4 7 (.M 5 1 7 7 (.L 3 7 1 13805220537923816676295962583957874559160448) (.L 4 7 0 15210249167309818341831966666940803039379716)))))
    (.T 2 6
    (.T 4 6
    (.B 6 7 (.L 7 10 2 13805136796570066350868655640004517664437707))
    (.B 4 7 (.M 5 1 7 7 (.M 2 6 4 4 (.L 4 7 0 15210249166650615270912501670513176363942148) (.L 7 10 2 13805220537933799581971422408303107222320587)) (.L 3 7 0 15210249166650638772430434996681099210932484))))
    (.T 2 4
    (.B 4 7
    (.M 6 2 4 4
    (.M 5 1 7 7 (.L 4 7 0 15210249166650615270912501670513176363942148) (.L 4 7 0 15210249166650615270912501670557019390099716))
    (.M 5 1 7 7
    (.L 7 10 2 13805220537933799581971422408303107222320587)
    (.M 10 2 6 4
    (.M 8 2 6 4 (.M 0 2 4 6 (.L 1 6 0 15210249173142594414837129013621759790817473) (.L 1 6 0 15210249173142594414837129013665602816975041)) (.L 2 6 0 15210249173142595672178273142453217684627714))
    (.L 2 6 0 15210249173151152313729813690913320431264002)))))
    (.B 2 7 (.L 2 7 0 15210249166650638578350530795728145935769730))))))
    (.T 6 10
    (.T 4 10
    (.T 2 10
    (.T 8 10
    (.B 10 1 (.M 0 2 10 10 (.L 1 10 1 14867160805932540785800796631147426301089408) (.M 1 1 11 7 (.L 2 10 1 14856269111085882247552116849831211493228672) (.L 0 1 1 11681334724599991916212082537807281086338176))))
    (.B 8 1 (.L 1 7 2 11681326767754369329935376442788863155929608)))
    (.T 2 8 (.B 8 1 (.L 1 8 2 11681326767754370587246638016835822811910664)) (.B 2 1 (.L 1 2 0 15210249173152581206402684725011916108865601))))
    (.T 4 8
    (.T 2 8
    (.B 8 1 (.M 0 2 8 8 (.L 7 8 0 15210227900311081391857461498082098356978184) (.M 0 2 0 8 (.L 0 1 0 15210249173152578769208305047507204489613312) (.L 0 1 0 15210249173152578769208250833168292311732224))))
    (.B 2 1 (.L 1 2 0 15210249173152578769208232381919499901214785)))
    (.T 2 4 (.B 4 1 (.L 1 4 0 15210249173152578768825573101096289195266113)) (.B 2 1 (.L 1 4 0 15210249173152578768825572758541242538139713)))))
    (.T 6 8
    (.T 4 8
    (.T 2 8
    (.B 8 1 (.M 0 2 8 8 (.L 7 8 0 15210227900301098643380664191545311819235848) (.M 0 2 0 8 (.L 0 1 0 15210249173142596020731507740970417951870976) (.L 0 1 0 15210249173142596020731453526631505773989888))))
    (.B 2 1 (.L 1 2 0 15210249173142596020731435075382713363472449)))
    (.T 2 4 (.B 4 1 (.L 1 4 0 15210249173142596020348775794559502657523777)) (.B 2 1 (.L 1 4 0 15210249173142596020348775452004456000397377))))
    (.T 2 4
    (.T 4 6
    (.B 6 1 (.M 0 2 6 4 (.L 1 6 0 15210249173142594414588394287749236142116929) (.L 1 6 0 15210249173142594414588394287793079168274497)))
    (.B 4 1 (.M 5 1 7 1 (.L 1 4 0 15210249173142594801751608422010029502894145) (.L 1 4 0 15210249173142594801539043131284160519082049))))
    (.T 2 6 (.B 6 1 (.L 1 6 0 15210249173142594414539619924637882602229825)) (.B 2 1 (.L 1 6 0 15210249173142594408188034699335200575856705)))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem branch43_ok : Can true 1496623348640134763331562154685247843345767565230084 :=
  verify_sound (t := branch43) (by decide +kernel)

theorem branch21_ok : Can true 196160925854182413993997927071114933767811496924823552004 :=
  split_tournament 7 11 _ (by decide +kernel) branch42_ok branch43_ok

theorem branch10_ok : Can true 196160925854182413993997927071153619394039165058412052484 :=
  split_tournament 1 5 _ (by decide +kernel) branch20_ok branch21_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
def branch44 : Plan :=
  (.T 1 5
    (.T 2 6
    (.T 6 10
    (.T 5 7
    (.T 7 9 (.B 10 9 (.L 7 9 1 14513180720165193787040013166901238828896384)) (.B 10 7 (.L 7 10 1 14867160781586276801593864948377210046910592)))
    (.T 5 9
    (.B 10 9 (.L 7 9 1 14513164748264549559475804135759695902937216))
    (.B 10 5 (.M 5 5 11 9 (.L 6 10 1 14867160805926755330346369373748770613497984) (.L 4 5 1 13097249528737742388291093679589663095656576)))))
    (.T 5 9
    (.T 7 9 (.B 6 9 (.L 6 9 1 14513164748330403018113911211823063741763712)) (.B 6 7 (.L 3 6 2 12378324769056185373583252961820079850025350)))
    (.T 5 7 (.B 6 7 (.L 5 6 1 13451227159840945930521001925748229923410048)) (.B 6 5 (.L 5 6 0 15210165431782583765915472036038732265578821)))))
    (.T 2 10
    (.T 5 7
    (.T 7 9 (.B 10 9 (.L 5 10 1 14867077044118351168425339831503773351284864)) (.B 10 7 (.L 7 10 2 13805220537933800800568648579809655396541066)))
    (.T 5 9
    (.B 10 9 (.L 5 10 1 14867077043469314061108486377937461310132352))
    (.B 10 5
    (.M 10 2 4 6
    (.M 5 5 11 9 (.L 6 10 1 14867160781586118306882120080082774335950976) (.L 4 5 1 13097249736429775224694853577152836942958720))
    (.M 6 2 10 10
    (.L 5 10 1 14867160805926755330347107603887650115424384)
    (.M 2 6 2 10 (.L 2 5 2 12035220429352141481200783750134309377036613) (.M 2 6 4 10 (.L 2 5 2 12035220429352141636547751570614158326780229) (.L 2 5 0 15210165431783851725992432070970430177943682))))))))
    (.T 5 9
    (.T 7 9
    (.B 2 9
    (.M 2 2 8 10
    (.M 8 2 4 6 (.L 5 9 1 14513180723415546489572340067015089457991808) (.L 5 9 1 14513180723415546489572485335124669920710784))
    (.M 8 2 4 6 (.L 1 2 1 12035312023380904181167226070723629467571328) (.L 1 2 1 12035312023380904181167226106189476533113984))))
    (.B 2 7 (.M 5 9 7 7 (.L 1 2 1 12035312023385895554810533913095657208157312) (.L 1 2 1 12035312023385895555405552089937232505083008))))
    (.T 5 7
    (.B 2 7 (.M 9 5 7 7 (.L 1 2 1 12035312023385895554810533913095657208157312) (.L 1 2 1 12035312023385895555405552089937232505083008)))
    (.B 2 5
    (.M 6 2 10 2
    (.M 2 10 4 6 (.M 2 2 6 4 (.L 4 5 0 15210165431783851726001965636604154972754245) (.L 2 5 0 15210165431783851725992432070970430177943682)) (.L 1 5 2 11615989873694998186635894513899251852661061))
    (.M 2 2 4 6 (.L 4 5 0 15210165431783851726001965636604154972754245) (.L 2 5 0 15210165431783851725992432070970430177943682))))))))
    (.T 1 9
    (.T 2 6
    (.T 6 10
    (.T 7 9
    (.B 10 9 (.L 6 9 2 13440348760560799314086735296860389605155401))
    (.B 10 7 (.M 7 7 11 9 (.L 6 10 2 13440348760560799314086810240140356630389386) (.L 6 10 2 13440348760560799314086810240132385171088010))))
    (.T 7 9
    (.B 6 9 (.L 6 9 1 14513180720165208645949548869633357034295424))
    (.B 6 7 (.M 1 9 7 7 (.L 6 7 2 13440348760560799314077067995662334445253063) (.L 6 9 2 13451240475862109364967605336679077482373833)))))
    (.T 2 10
    (.T 7 9 (.B 10 9 (.L 6 10 2 13440348760560799314394281723846228778721930)) (.B 10 7 (.L 7 10 2 13805134137459885366969589868868866911806090)))
    (.T 7 9
    (.B 2 9
    (.M 2 2 8 10
    (.M 8 2 4 6 (.L 5 9 1 14513180720165210696278291681062906718064768) (.L 5 9 1 14513180720165210696873309857904482014990464))
    (.M 8 2 4 6 (.L 1 2 1 12035312148006170029499985951301387875521664) (.L 1 2 1 12035312148006170029499985986767234941064320))))
    (.B 2 7 (.L 1 2 1 12035312148006171248097141794635814961681536)))))
    (.T 1 7
    (.T 2 6
    (.T 6 10
    (.B 10 7
    (.M 9 1 7 7
    (.M 7 7 11 9 (.M 1 7 11 9 (.L 4 10 1 14867160785482084399325044841087301579444352) (.L 6 7 2 13440348760560799314077866988609347741319751)) (.L 6 7 2 13440348760560799314077129100497749281108423))
    (.L 6 9 2 13440348760560799314087325596052916947952266)))
    (.B 6 7 (.M 9 1 7 7 (.L 6 7 2 13440348760560799314077067995662334445253063) (.L 6 9 2 13451240475862109364967605336679077482373833))))
    (.T 2 10
    (.B 10 7 (.L 7 10 2 13805134137459885366969589868904051283894922))
    (.B 2 7 (.M 2 2 4 6 (.M 0 2 4 6 (.L 1 7 2 11626881568551801508145174773487561385476551) (.L 1 7 2 11626881568602349075829275420872242425790919)) (.L 1 7 2 11626881589047017956310086574156281490735559)))))
    (.T 6 10
    (.T 2 10
    (.B 10 1
    (.M 4 6 10 10
    (.L 1 9 2 11681329426864558999083589262799534488593034)
    (.M 2 10 4 6
    (.M 4 6 4 10
    (.L 1 4 0 15210165431788845189552170283784497322004545)
    (.M 0 2 4 4 (.L 1 6 0 15210165431782266769476082312362441277444161) (.M 0 2 6 4 (.L 1 6 0 15210165431782266775874964016701391174897729) (.L 1 5 0 15210165431782266775874964016745234201055297))))
    (.L 2 4 0 15210165431788846447439633188437759304409346))))
    (.B 2 1
    (.M 2 10 4 6
    (.M 2 2 6 4 (.M 0 2 4 6 (.L 1 6 0 15210165431782266769476082312371099931512897) (.L 1 6 0 15210165431782266769476082491952135072911425)) (.L 1 6 0 15210165431782266769476155126006925304012865))
    (.L 2 4 0 15210165431787419082626913187097896199135362))))
    (.T 2 6
    (.B 6 1 (.L 1 6 0 15210165431782266775829288724890295382839361))
    (.B 2 1 (.M 5 1 7 1 (.L 1 6 0 15210165431782266776126797831650938072866881) (.L 1 2 1 12035236382010411508189893060211157416809600))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem branch44_ok : Can true 1496634766883002634981925120272403578741646017822724 :=
  verify_sound (t := branch44) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
def branch45 : Plan :=
  (.T 2 10
    (.T 4 10
    (.T 1 5
    (.T 5 7
    (.T 7 9
    (.B 10 9 (.L 5 10 1 14867077044118351168425339615893941190922368))
    (.B 10 7 (.M 2 10 6 4 (.L 7 10 1 14867160781586276805519552295269982538567808) (.L 7 10 1 14867160781586276805519552654995002774786176))))
    (.T 5 9
    (.B 10 9 (.L 5 10 1 14867077043469314061108486162327629149769856))
    (.B 10 5
    (.M 6 4 10 10
    (.L 5 10 1 14867160805926755330347107603887650115424384)
    (.M 2 10 4 6 (.M 4 6 4 10 (.L 4 5 2 12732304833718870455215889200212773491724613) (.L 4 5 0 15210165431783851726000637452730506371420420)) (.L 1 5 2 11615989873695000507773468173987267288518981))))))
    (.T 1 7
    (.T 7 9
    (.B 10 9
    (.M 6 4 10 10
    (.L 7 9 1 14513180720165193787041414326258685711224960)
    (.M 1 7 9 9
    (.L 5 9 1 14513180720165208645939218476779297571606656)
    (.M 6 4 8 10 (.L 7 9 1 14502275712592483399306379631693175651569792) (.M 2 10 6 4 (.L 6 9 0 15210141499740883889636862368532495960666630) (.L 6 9 0 15210141499842137481330092191977045129196038))))))
    (.B 10 7
    (.M 6 4 10 10
    (.L 7 10 1 14867160781586276801595266107734656929239168)
    (.M 2 10 4 6 (.L 4 7 2 12732304833719045024756741117673900307935687) (.M 2 4 6 10 (.L 1 7 2 11626881589047017956876908902654802368164295) (.L 1 7 2 11626881589047017956310224924710444942520775))))))
    (.T 1 9
    (.B 10 9
    (.M 6 4 10 10
    (.L 1 9 2 11626881589047021652265925596157834949075529)
    (.M 7 1 9 9
    (.L 5 9 1 14513180720165208645939218476779297571606656)
    (.M 6 4 8 10 (.L 7 9 1 14502275712592483399306379631693175651569792) (.M 2 10 6 4 (.L 6 9 0 15210141499740883889636862368532495960666630) (.L 6 9 0 15210141499842137481330092191977045129196038))))))
    (.B 10 1
    (.M 6 4 10 10
    (.L 1 9 2 11681329426864558999083589262799534488593034)
    (.M 2 10 4 6
    (.M 4 6 4 10
    (.L 1 4 0 15210165431788845189552170283784497322004545)
    (.M 0 2 4 4 (.L 1 6 0 15210165431782266769476082312362441277444161) (.M 0 2 6 4 (.L 1 6 0 15210165431782266775874964016701391174897729) (.L 1 5 0 15210165431782266775874964016745234201055297))))
    (.L 2 4 0 15210165431788846447439633188437759304409346)))))))
    (.T 5 7
    (.T 1 9
    (.T 7 9
    (.B 4 9 (.M 5 7 9 9 (.L 4 9 1 14513178061709218294705436711041771691053184) (.L 1 4 2 11605014186296628053086473026467234500329732)))
    (.B 4 7 (.L 1 4 2 11605014186296628053086473026458575846260996)))
    (.T 1 7
    (.B 4 7 (.L 3 7 1 13805220537923816676295889949907413654835328))
    (.B 4 1
    (.M 1 1 5 7
    (.L 4 7 0 15210165425946085110729199898642213481496836)
    (.M 0 2 4 10
    (.L 4 6 0 15210165425946085116773903939427918214086916)
    (.M 2 0 4 4 (.L 1 7 2 11681329426859555282633072855776643206910600) (.M 2 0 6 4 (.L 1 7 2 11681329426859555283228091032618218503836296) (.L 1 7 2 11681329426859567623942857658752833904480904))))))))
    (.T 5 9
    (.T 1 9
    (.B 4 9 (.M 7 5 9 9 (.L 4 9 1 14513178061709218294705436711041771691053184) (.L 1 4 2 11605014186296628053086473026467234500329732)))
    (.B 4 1 (.L 1 4 2 11681324088143184391271289591761872782639364)))
    (.T 1 5
    (.B 4 5
    (.M 2 10 4 4
    (.M 6 4 10 4 (.L 4 5 2 12732304833718870455215889200212773491724613) (.L 4 5 0 15210165431783851726000637452730506371420420))
    (.M 10 2 6 4 (.M 4 6 4 10 (.L 4 5 2 12732304833718870455215889200212773491724613) (.L 4 5 0 15210165431783851726000637452730506371420420)) (.L 1 5 2 11615989873695000507773468173987267288518981))))
    (.B 4 1
    (.M 6 4 10 4
    (.M 2 10 4 4
    (.M 0 2 4 4 (.L 4 5 2 12732304813274216430063365756270109603942853) (.M 0 2 10 4 (.L 4 5 2 12732304813274216433642919550285300675924421) (.L 1 5 0 15210165431787260394129969298357466920915009)))
    (.L 1 5 2 11681326767754365634546359658936699877347781))
    (.M 2 10 4 6 (.L 1 4 0 15210165431783851726077448844707756126244929) (.M 0 2 4 4 (.L 1 5 2 11681326747249007981310374499477646137905605) (.L 1 5 2 11681326747309696753796300982074300803862981)))))))))
    (.T 2 4
    (.T 5 7
    (.T 1 9
    (.T 7 9 (.B 4 9 (.L 7 10 2 13794245060824086200938595653485136108107274)) (.B 4 7 (.L 0 4 1 12732304833724353390551529773152733532603668)))
    (.T 1 7
    (.B 4 7 (.L 7 10 2 13805220537923816833494625101761991357543946))
    (.B 4 1
    (.M 10 2 6 4
    (.M 0 2 4 4 (.L 1 5 0 15210165431782266776126797813865373273690177) (.L 1 5 0 15210165431782266776126797813918012392869953))
    (.M 1 1 5 7
    (.M 0 2 4 4
    (.L 1 4 1 12743280290379255428711833766687395433157888)
    (.M 3 1 5 7
    (.M 2 0 2 4 (.L 2 5 0 15210165431787419082627046922610389751439490) (.M 7 1 3 5 (.L 1 2 1 12035312148006171248394648594942187602445440) (.L 1 2 1 12035312148006171248394648594949746744886400)))
    (.L 3 5 0 15210165431787419082626913223131986802000195)))
    (.M 10 2 4 4 (.L 1 4 0 15210165431788845189552170283784497322004545) (.L 2 4 0 15210165431788846447439633188437759304409346)))))))
    (.T 5 9
    (.T 1 9 (.B 4 9 (.L 9 10 0 15123031519518597255073196275708708222440009)) (.B 4 1 (.L 1 4 2 11681237439088693156804511607596298752508164)))
    (.T 1 5
    (.B 4 5 (.M 10 2 6 4 (.L 4 5 0 15210165431783851726000637452730506371420420) (.M 10 2 4 4 (.L 4 5 2 12732304833718870455215889200212773491724613) (.L 1 5 2 11615989873695000507773468173987267288518981))))
    (.B 4 1 (.M 10 2 6 4 (.L 1 4 0 15210165431783851726077448844707756126244929) (.M 0 2 4 4 (.L 1 5 2 11681326747249007981310374499477646137905605) (.L 1 5 2 11681326747309696753796300982074300803862981)))))))
    (.T 5 7
    (.T 1 9
    (.T 7 9
    (.B 2 9
    (.M 2 2 6 4
    (.L 7 10 2 13794245101713423961900363228162794700715530)
    (.M 5 7 9 9 (.M 2 2 8 10 (.L 3 9 1 14513180723415546489562892992177565409742976) (.L 1 2 1 12035312148006170029500060926665033597588608)) (.L 1 2 1 12035312148006171248097287081041268122064000))))
    (.B 2 7 (.L 1 2 1 12035312148006171248097141812931825098298496)))
    (.T 1 7
    (.B 2 7 (.M 2 2 6 4 (.L 7 10 2 13805220537933799581971422408298777895286282) (.L 2 7 0 15210165425291895702967782968851356397346946)))
    (.B 2 1 (.M 10 2 6 4 (.L 1 5 0 15210165431782266776126797831650935925383233) (.M 1 1 5 7 (.L 2 5 0 15210165431787419082627046922614730872856706) (.L 2 4 0 15210165431787419082626913187097896199135362))))))
    (.T 5 9
    (.T 1 9
    (.B 2 9
    (.M 2 2 6 4
    (.L 9 10 0 15123031519518597255668214452550283519365705)
    (.M 7 5 9 9 (.M 2 2 8 10 (.L 3 9 1 14513180723415546489562892992177565409742976) (.L 1 2 1 12035312148006170029500060926665033597588608)) (.L 1 2 1 12035312148006171248097287081041268122064000))))
    (.B 2 1 (.L 1 4 2 11681324088143818371621305178679931303645572)))
    (.T 1 5
    (.B 2 5 (.M 10 2 6 4 (.M 2 2 6 4 (.L 4 5 0 15210165431783851726001965636604154972754245) (.L 2 5 0 15210165431783851725992432070970430177943682)) (.L 1 5 2 11615989873694998186635894513899251852661061)))
    (.B 2 1 (.M 10 2 6 4 (.L 1 4 0 15210165431783851726077448502152709469118529) (.L 1 5 2 11681326767754365633979675680992342451704261))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem branch45_ok : Can true 1496634766883002634976854517871785809040838557827076 :=
  verify_sound (t := branch45) (by decide +kernel)

theorem branch22_ok : Can true 1496634766883002634981925120271518135026107959345156 :=
  split_tournament 4 6 _ (by decide +kernel) branch44_ok branch45_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
def branch23 : Plan :=
  (.T 7 9
    (.T 4 8
    (.T 1 5
    (.T 5 9
    (.T 2 6
    (.T 6 8
    (.B 8 9 (.L 6 8 1 14159200637648837165531248574514114299957376))
    (.B 6 9 (.M 4 8 6 6 (.L 6 9 1 14513180720165210734972406509960946122494080) (.L 6 8 1 14148295630016862023126652324639675943489664))))
    (.T 2 8
    (.B 8 9 (.L 3 8 2 12378324769710385948798688155054694621024776))
    (.B 2 9 (.M 2 2 10 8 (.L 5 9 1 14513180723415546489572485335124669920710784) (.L 1 2 1 12035312023380904181167226106189476533113984)))))
    (.T 2 8
    (.T 6 8
    (.B 8 5 (.M 5 5 7 9 (.L 5 8 1 14159200620449353821932141143506797695078528) (.L 5 8 0 15210165405491408722970733115417597981774149)))
    (.B 6 5 (.L 5 6 1 13451156710757169330584294356460815919091840)))
    (.T 2 6
    (.B 6 5 (.L 5 6 0 15210165411337916104626832597087686370025797))
    (.B 2 5 (.M 2 2 4 8 (.L 4 5 0 15210165411339183755228316376308040352420165) (.L 2 5 0 15210165411339183715938138406164606670086274))))))
    (.T 1 9
    (.T 2 6
    (.T 6 8
    (.B 8 9 (.L 8 9 0 15210144138411545862304238418329812586500616))
    (.B 6 9 (.M 4 8 6 6 (.L 6 9 1 14513180720165210734973365163712570926567552) (.L 6 9 1 14513180720165210735568383340554146223493248))))
    (.T 2 8
    (.B 8 9 (.L 8 9 0 15210144138411387367293583661986491908002312))
    (.B 2 9 (.M 2 2 10 8 (.L 5 9 1 14513180720165210696873309857904482014990464) (.L 1 2 1 12035312148006170029499985986767234941064320)))))
    (.T 6 8
    (.T 2 8
    (.B 8 1 (.M 0 2 8 8 (.L 8 9 0 15210144138411545862908701328132797848650248) (.L 1 6 0 15210165411337599114550242025247123146805313)))
    (.B 2 1 (.L 1 2 1 12035236382010411507892458947725762325386368)))
    (.T 2 6
    (.B 6 1 (.M 4 8 6 6 (.L 0 1 1 11681331961968393533574322028273697731449984) (.L 0 1 1 11681331961968393533574467296383278194168960)))
    (.B 2 1 (.L 1 2 1 12035236382010411507892458947716966232364160))))))
    (.T 4 6
    (.T 2 6
    (.T 1 5
    (.T 5 9
    (.B 6 9 (.M 8 4 6 6 (.L 6 9 1 14513180720165210734972406509960946122494080) (.L 6 8 1 14148295630016862023126652324639675943489664)))
    (.B 6 5 (.L 5 6 0 15210165411337916104031814420246111073100101)))
    (.T 1 9
    (.B 6 9 (.M 8 4 6 6 (.L 6 9 1 14513180720165210734973365163712570926567552) (.L 6 9 1 14513180720165210735568383340554146223493248)))
    (.B 6 1 (.M 8 4 6 6 (.L 0 1 1 11681331961968393533574322028273697731449984) (.L 0 1 1 11681331961968393533574467296383278194168960)))))
    (.T 5 9
    (.T 1 9
    (.B 2 9
    (.M 2 2 4 6
    (.L 4 9 1 14513180723415546489572340067059091397939328)
    (.M 2 4 10 8 (.M 2 2 8 10 (.L 4 9 1 14513180723415546489572485335124691395547264) (.L 1 2 1 12035312148006170029500060927236781791515776)) (.L 1 2 1 12035312148006170029500060927227983551009920))))
    (.B 2 1 (.L 1 2 1 12035236382010411507892531581771895261631616)))
    (.T 1 5
    (.B 2 5 (.M 3 1 5 5 (.L 5 6 0 15210165411337916104031816708356196756902213) (.L 2 3 0 15210165411339184064193866190578949260583042)))
    (.B 2 1 (.L 1 2 0 15210165411339184064193884637315187855597633)))))
    (.T 2 4
    (.T 5 9
    (.T 1 9 (.B 4 9 (.L 4 9 1 14513180723415546489572340031593244332396672)) (.B 4 1 (.L 0 1 1 11681331961968393533871976384795406131598464)))
    (.T 1 5 (.B 4 5 (.L 4 5 0 15210165411339183754631970015592816454160644)) (.B 4 1 (.L 1 4 0 15210165411339184064193791228915134933766209))))
    (.T 5 9
    (.T 1 9
    (.B 2 9
    (.M 2 2 6 4
    (.L 4 9 1 14513180723415546489572340067059091397939328)
    (.M 2 4 10 8 (.M 2 2 8 10 (.L 4 9 1 14513180723415546489572485335124691395547264) (.L 1 2 1 12035312148006170029500060927236781791515776)) (.L 1 2 1 12035312148006170029500060927227983551009920))))
    (.B 2 1 (.L 1 2 1 12035236382010411507892531581771893114147968)))
    (.T 1 5
    (.B 2 5 (.M 3 1 5 5 (.L 4 5 0 15210165411339183754633225565407345497100613) (.L 1 4 0 15210165411339184064193791246652538117693570)))
    (.B 2 1 (.L 1 4 0 15210165411339184064193790886360088276639809)))))))
    (.T 6 8
    (.T 2 8
    (.T 4 8
    (.T 1 5
    (.T 5 7
    (.B 8 7 (.M 7 7 11 9 (.L 5 8 1 14148225181642972234985255259310795376038016) (.L 5 7 1 13805220555786679861811792680368530113958016)))
    (.B 8 5 (.M 5 5 9 7 (.L 5 8 1 14159200620449353821932141143506797695078528) (.L 5 8 0 15210165405491408722970733115417597981774149))))
    (.T 1 7
    (.B 8 7 (.L 6 7 1 13805204355105429734608317457617923150188672))
    (.B 8 1 (.M 0 2 8 8 (.L 7 8 0 15210165406140627871853753925274649346736648) (.L 0 7 0 15210165411332449090549236233768910967279681)))))
    (.T 1 7
    (.T 5 7
    (.B 4 7 (.M 7 7 11 9 (.M 5 7 9 11 (.L 4 8 2 12743193869465664925450689315041579352494728) (.L 4 8 2 12743193869465664925450616680986789123490440)) (.L 4 8 2 12743193869465664925153107592566002531992200)))
    (.B 4 5 (.M 5 5 9 7 (.M 7 5 11 9 (.L 4 8 2 12743193869465664925450689315041579352494728) (.L 4 8 2 12743193869465664925450616680986789123490440)) (.L 5 8 0 15210165405491407543059133171579037167669573))))
    (.T 1 5
    (.B 4 5 (.L 4 5 0 15210165411334192380989990338794095801291012))
    (.B 4 1 (.M 2 8 4 4 (.L 1 4 0 15210165411334192690167899067375875699511361) (.L 2 4 0 15210165411334192690475000484394008339030274))))))
    (.T 2 4
    (.T 1 7
    (.T 5 7 (.B 4 7 (.L 7 8 0 15210165406140606840180494578495993504100807)) (.B 4 5 (.L 5 8 2 13097176631532355563332883394850074141692552)))
    (.T 1 5
    (.B 4 5
    (.M 0 2 4 4
    (.M 3 1 5 5 (.L 3 5 0 15210165411334192341997263036671962237649156) (.L 3 5 0 15210165411334192341997262715790488787501316))
    (.M 7 1 5 5
    (.M 0 4 8 2 (.L 2 5 0 15210165411334192342294905863978487096811778) (.L 1 5 0 15210165411334192303254954215850102389481665))
    (.M 4 2 6 8
    (.M 3 1 5 7 (.L 7 8 0 15210165406140606840785032464238700782978119) (.L 3 6 0 15210165411334192341995934531912509970465091))
    (.M 4 0 8 2 (.L 4 7 0 15210165411332766229333002497149345774457220) (.M 3 1 7 5 (.L 4 7 0 15210165411332765010735848959657927901991300) (.L 4 7 0 15210165411332765010735776325603137672987012)))))))
    (.B 4 1 (.M 8 2 4 4 (.L 1 4 0 15210165411334192690167899067375875699511361) (.L 2 4 0 15210165411334192690475000484394008339030274)))))
    (.T 1 7
    (.T 5 7
    (.B 2 7 (.M 2 2 6 8 (.L 7 8 0 15210165406140606840775512755337568801026503) (.L 2 7 0 15210165411332606521417035063907254243696770)))
    (.B 2 5 (.L 2 5 0 15210165411334192341997396775557560915730562)))
    (.T 1 5 (.B 2 5 (.L 2 5 0 15210165411334192341997248841317001049677954)) (.B 2 1 (.L 2 4 0 15210165411334192341997262679752756052369538))))))
    (.T 5 7
    (.T 1 7
    (.T 2 4
    (.T 4 6 (.B 6 7 (.L 6 7 0 15210165411332923506360413682918201713521030)) (.B 4 7 (.L 6 7 0 15210165411332923506360416007061552406753735)))
    (.T 2 6
    (.B 6 7 (.L 6 7 0 15210165411332923506350968949952462423093638))
    (.B 2 7 (.M 2 2 8 6 (.L 7 8 0 15210165406140606840775512755337568801026503) (.L 2 7 0 15210165411332606521417035063907254243696770)))))
    (.T 4 6
    (.T 2 6
    (.B 6 1 (.M 0 2 6 6 (.L 6 7 0 15210165411332923506360561256866462065254790) (.L 1 4 0 15210165411334191471570745566010024754155585)))
    (.B 2 1 (.L 1 6 0 15210165411334191084657800677795586386698305)))
    (.T 2 4 (.B 4 1 (.L 1 4 0 15210165411334191471570731694826402544881729)) (.B 2 1 (.L 1 4 0 15210165411334191471570731352271355887755329)))))
    (.T 1 5
    (.T 2 6
    (.T 4 6 (.B 6 5 (.L 5 6 0 15210165411334191161796417824833006403608901)) (.B 4 5 (.L 4 5 0 15210165411334191471282683177696590893961476)))
    (.T 2 4 (.B 4 5 (.L 4 5 0 15210165411334191471271910279157544515817732)) (.B 2 5 (.L 2 5 0 15210165411334191471273149630363207612768386))))
    (.T 4 6
    (.T 2 6
    (.B 6 1 (.M 0 2 6 6 (.L 5 6 0 15210165411334191161797673392384786158346630) (.L 0 5 0 15210165411334191471263777908905723728498753)))
    (.B 2 1 (.L 1 2 0 15210165411334191471358259812500586482901057)))
    (.T 2 4 (.B 4 1 (.L 1 4 0 15210165411334191471358166404100533561069633)) (.B 2 1 (.L 1 4 0 15210165411334191471358166061545486903943233))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem branch23_ok : Can true 57090343270332673112098216668222400965697470468 :=
  verify_sound (t := branch23) (by decide +kernel)

theorem branch11_ok : Can true 1496634766621665777186644380331646436518509972946948 :=
  split_tournament 8 10 _ (by decide +kernel) branch22_ok branch23_ok

theorem branch5_ok : Can true 196160925819928469369054889925754756127251281785226133508 :=
  split_tournament 9 11 _ (by decide +kernel) branch10_ok branch11_ok

theorem branch2_ok : Can true 196160925819928469369054889925754756127253533585039294468 :=
  split_tournament 1 3 _ (by decide +kernel) branch4_ok branch5_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
def branch48 : Plan :=
  (.T 0 4
    (.T 4 10
    (.T 8 10
    (.T 7 11
    (.T 5 11 (.B 10 11 (.L 3 11 1 15221057126635503959961960211689910484074624)) (.B 10 5 (.L 5 10 1 14867160781577719292937034014650999724048512)))
    (.T 5 7
    (.B 10 7 (.M 4 10 6 10 (.L 7 10 1 14867058409926739315191616854548825381011584) (.L 7 10 1 14867160781577720163968011746805550465155200)))
    (.B 10 5 (.L 5 10 1 14867160805926753280008917537384279556751488))))
    (.T 5 7
    (.T 7 11
    (.B 8 11 (.M 6 10 8 8 (.L 5 8 1 14159200620449512317249845449666830535753856) (.M 2 0 10 4 (.L 5 11 2 13086368678054107192148470332593027170480843) (.L 5 11 2 13086368678044441356321730083406614808539851))))
    (.B 8 7 (.L 5 8 1 14159116879085791465547471535170989969113216)))
    (.T 5 11
    (.B 8 11 (.M 6 10 8 8 (.L 5 8 1 14159200620439371112448019614454856910110848) (.M 2 0 10 4 (.L 5 11 0 15221113840363322897794205257610262818611653) (.L 5 11 0 15221113840363322897218076546700166102540741))))
    (.B 8 5 (.M 6 10 8 8 (.L 2 5 2 12024331373110306429528859455042398671622469) (.L 2 5 2 12024331373110306429528859455051057325691205))))))
    (.T 4 8
    (.T 5 11
    (.T 7 11
    (.B 8 11 (.M 10 4 8 8 (.M 6 10 8 8 (.L 3 11 1 15221140867989253223730973345347674913636480) (.L 3 11 1 15221140867999235972207770651884461451378816)) (.L 3 11 1 15221140867999238409402222994976877659029632)))
    (.B 8 7 (.L 5 8 1 14159116875835442461622061408262476660736128)))
    (.T 5 7
    (.B 8 7 (.L 5 8 1 14159116879080627998206328676094036866498688))
    (.B 8 5 (.M 5 5 9 11 (.L 5 8 1 14159114196280595073429151177799634405818496) (.L 5 8 1 14159114196280607065973281754921047491084416)))))
    (.T 7 11
    (.T 5 11
    (.B 4 11 (.M 4 4 6 10 (.L 0 11 1 15221140888443907289883043373886815412947072) (.L 3 4 0 15221140888448898664121442022650488951947524)))
    (.B 4 5 (.M 4 4 6 10 (.L 4 5 1 13097249549187402643232381532198146180907136) (.L 4 5 0 15210249193595979688933156503233609663271172))))
    (.T 5 7
    (.B 4 7
    (.M 3 5 7 7
    (.M 1 5 7 7
    (.M 4 4 6 10 (.L 4 7 1 13805220537933154438659938632616573806837888) (.L 4 7 0 15210249167299834375055452277234753020117252))
    (.M 5 7 9 11 (.L 3 4 1 12743269487769900621476800432800971594137728) (.L 2 4 1 12743269674408635051869352839528795587215488)))
    (.M 5 7 9 11 (.L 3 4 1 12743269487769900621476800432792312940068992) (.L 3 4 1 12743269674368068975072095699052234540056704))))
    (.B 4 5 (.M 5 7 9 11 (.L 4 5 1 13097176628894999647464570123942707204194432) (.L 3 4 1 12743269674368068975072095668089987101884544)))))))
    (.T 8 10
    (.T 0 10
    (.T 7 11
    (.T 5 11 (.B 10 11 (.L 5 10 2 13086368678044438880134695364300749325251210)) (.B 10 5 (.L 5 10 1 14867160805926753279508346888217628372893824)))
    (.T 5 7
    (.B 10 7 (.M 7 7 9 11 (.M 5 7 9 11 (.L 3 10 1 14867160785482879157137245223150501226872960) (.L 3 10 1 14867160785482876874685297790730619381612672)) (.L 3 10 1 14867160785472894126208500484193832843870336)))
    (.B 10 5 (.L 5 10 1 14867160805926753280008917735401810765545600))))
    (.T 5 7
    (.T 7 11
    (.B 0 11 (.L 5 11 2 13086368678044438998014484777121167387177675))
    (.B 0 7 (.M 7 7 9 11 (.M 5 7 9 11 (.L 3 10 1 14856185349271851241645549694426113945108480) (.L 3 10 1 14856185349262502318468866502590075758968832)) (.L 3 10 1 14856185308373164557507098927912417166360576))))
    (.T 5 11 (.B 0 11 (.L 5 11 0 15221113840363322897217935980634538391396805)) (.B 0 5 (.L 5 11 0 15099460235078906412333204626898841946050885)))))
    (.T 0 8
    (.T 7 11
    (.T 5 11
    (.B 8 11
    (.M 6 10 8 8
    (.L 5 8 2 13086368678044438840834927378683745299628552)
    (.M 0 8 10 6 (.L 5 11 2 13086368678044438880441651512646064841994955) (.M 0 8 0 10 (.L 5 11 2 13086368678044438998014484777112371125859019) (.L 5 8 2 13086368678044438998004815166736900333277832)))))
    (.B 8 5
    (.M 6 10 8 8
    (.L 5 8 2 13097260393345750267147030608666502204260872)
    (.M 0 8 10 6 (.L 5 11 2 13097260393345750267156700219050770382501195) (.M 0 8 0 10 (.L 5 11 2 13097260393345750267185404524046977976808779) (.L 5 8 2 13097260393345750267185402163302257402876552))))))
    (.T 5 7 (.B 8 7 (.L 5 8 2 13086368678044438840537429855555110530744840)) (.B 8 5 (.L 5 8 2 13097260393345750267146955668773032086241800))))
    (.T 7 11
    (.T 5 11 (.B 0 11 (.L 5 10 2 13086368678044438998004965103689524569223883)) (.B 0 5 (.L 5 10 2 13097260393345750267185402199907958727161163)))
    (.T 5 7 (.B 0 7 (.L 5 8 2 13086368678044438998004742535505667756429960)) (.B 0 5 (.L 5 8 2 13097260393345750267185402145006384973648520)))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem branch48_ok : Can true 196160925854182413993998003130189633087812262042680688645 :=
  verify_sound (t := branch48) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
def branch98 : Plan :=
  (.T 7 11
    (.T 4 8
    (.T 0 10
    (.T 8 10
    (.B 10 11
    (.M 6 10 8 10
    (.M 2 0 10 10
    (.M 5 3 11 7 (.M 1 5 7 11 (.L 8 11 2 14148308925603503836558327209665924560106187) (.L 8 11 2 14148308925603501476735127321909775533650635)) (.L 8 11 2 14148308925593518728258330015372988995908299))
    (.L 8 11 0 15221116562115885694902963844148917133152904))
    (.L 9 10 0 15221119615602387663461542485220078039114378)))
    (.B 8 11
    (.M 6 10 8 8
    (.L 8 11 0 15221116562115885694902963844140115654377992)
    (.M 10 6 10 8
    (.M 2 0 10 10
    (.M 5 3 11 7 (.M 1 5 7 11 (.L 8 11 2 14148308925603503836558327209665924560106187) (.L 8 11 2 14148308925603501476735127321909775533650635)) (.L 8 11 2 14148308925593518728258330015372988995908299))
    (.L 8 11 0 15221116562115885694902963844148917133152904))
    (.L 9 10 0 15221119615602387663461542485220078039114378)))))
    (.T 0 8
    (.B 8 11
    (.M 8 0 6 10
    (.M 10 6 8 8
    (.L 8 11 0 15221116562115885694902963844140115654377992)
    (.M 10 6 10 8
    (.M 2 0 10 10
    (.M 5 3 11 7 (.M 1 5 7 11 (.L 8 11 2 14148308925603503836558327209665924560106187) (.L 8 11 2 14148308925603501476735127321909775533650635)) (.L 8 11 2 14148308925593518728258330015372988995908299))
    (.L 8 11 0 15221116562115885694902963844148917133152904))
    (.L 9 10 0 15221119615602387663461542485220078039114378)))
    (.M 5 3 11 7
    (.M 1 5 11 11 (.L 2 8 1 14159200640894829881343151328034843000832128) (.M 5 1 9 11 (.L 2 8 1 14159200640894829881343886891954782169202816) (.L 2 8 1 14159200640894829881343887065343367822966912)))
    (.M 1 5 11 11 (.L 2 8 1 14159200640894827560205577667946827564974208) (.M 5 1 9 11 (.L 2 8 1 14159200640894827560206313231866766733344896) (.L 2 8 1 14159200640894827560206313405255352387108992))))))
    (.B 0 11 (.L 0 4 0 15221140888443906902932444475032064594804736))))
    (.T 0 4
    (.T 4 10 (.B 10 11 (.L 8 10 1 14867058140190972738935827406081963307565184)) (.B 4 11 (.L 3 4 0 15221140888443907289883097556692812204884228)))
    (.T 0 10 (.B 10 11 (.L 9 10 0 15221119615602387624468814861645411113804426)) (.B 0 11 (.L 0 4 0 15221140888443906902875701101310859499012096)))))
    (.T 0 4
    (.T 4 10
    (.T 8 10 (.B 10 7 (.L 7 10 1 14867058409926739315193017671909846232858752)) (.B 8 7 (.L 7 8 1 14159116875779585349469143256097649194958976)))
    (.T 4 8
    (.B 8 7 (.L 7 8 0 15210227900311081386724103863097543928873415))
    (.B 4 7
    (.M 5 3 7 7
    (.M 1 5 7 7
    (.M 4 4 6 10 (.L 4 7 1 13805220537933154438659938632616573806837888) (.L 4 7 0 15210249167299834375055452277234753020117252))
    (.M 5 7 9 11 (.L 3 4 1 12743269487769900621476800432800971594137728) (.L 2 4 1 12743269674408635051869352839528795587215488)))
    (.M 5 7 9 11 (.L 3 4 1 12743269487769900621476800432792312940068992) (.L 3 4 1 12743269674368068975072095699052234540056704))))))
    (.T 8 10
    (.T 0 10
    (.B 10 7 (.M 7 7 9 11 (.M 3 7 9 11 (.L 3 10 1 14867160785482720700812216694475314138972288) (.L 3 10 1 14867160785482718379674643034387298703114368)) (.L 3 10 1 14867160785472894087522874256525699253272704)))
    (.B 0 7 (.M 7 7 9 11 (.M 3 7 9 11 (.L 3 10 1 14856185348622814134328696240859801903955968) (.L 3 10 1 14856185348613306754826984520348576629915648)) (.L 3 10 1 14856185308373006101182070399237230078459904))))
    (.T 0 8
    (.B 8 7
    (.M 7 7 9 11
    (.M 11 7 11 9
    (.M 5 3 9 7
    (.M 1 5 7 9
    (.M 0 8 6 10 (.M 7 9 11 11 (.L 7 8 1 14159100675813386720806869606902971507933312) (.L 7 8 1 14159184665758334181973951612846420310098048)) (.L 7 8 0 15221140867992977851261952761622893439255048))
    (.L 7 8 0 15221140867997969225500351397158363175354888))
    (.L 7 8 0 15221140867997969225500206129048782712635912))
    (.M 2 0 8 8
    (.M 4 0 8 8
    (.M 5 3 9 7 (.M 1 5 7 9 (.L 7 10 0 15221116935956109640718729744116379902575112) (.L 7 10 0 15221116935956109640152045766172022476931592)) (.L 7 10 0 15221116935956107202957593423079606269280776))
    (.L 7 10 0 15221116935956107202957527706553843679003207))
    (.L 7 10 0 15221116935956107202957527672776846473724487)))
    (.M 2 0 8 8
    (.M 4 0 8 8
    (.M 5 3 9 7 (.M 1 5 7 9 (.L 7 10 0 15112139783133407791584459848521671732396487) (.L 7 10 0 15112139783133405470446886188433656296538567)) (.L 7 10 0 15112139783123422721970088881896869758796231))
    (.L 7 10 0 15112139783123422721700913992373299981873607))
    (.L 7 10 0 15112139783123422721700775641792747160236487))))
    (.B 0 7
    (.M 7 7 9 11
    (.M 11 7 11 9
    (.M 0 8 6 10
    (.M 5 3 9 7
    (.M 1 5 7 9 (.M 7 9 11 11 (.L 0 11 1 15221140867999237190498049955606158073397248) (.L 6 7 1 13739870140656611677630226184890649252724736)) (.L 0 1 0 15221140867999237190498049934491205493063680))
    (.L 0 3 0 15221140867999237190497956526175759123349504))
    (.L 0 7 0 15221140867994244165029868145378126763393024))
    (.L 7 10 0 15221116935956107202957527672768600136516167))
    (.L 7 10 0 15112139783123422721700775608015749954957767)))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem branch98_ok : Can true 196160925854182413993998003130150947461620622706109054981 :=
  verify_sound (t := branch98) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
def branch99 : Plan :=
  (.T 4 8
    (.T 0 10
    (.T 8 10
    (.T 3 11
    (.B 10 11
    (.M 2 0 10 10
    (.L 10 11 0 15221119262769590159344356166654285997712010)
    (.M 2 0 6 10 (.L 3 8 0 15221140881951951267080458132811231272907075) (.M 2 0 8 10 (.L 3 8 0 15221140881951951267078689551223164369645891) (.L 3 8 0 15221140881951951259862913565398346483118403)))))
    (.B 10 3
    (.M 1 5 11 3
    (.M 4 8 10 10 (.L 3 10 1 14867158146821725821448097570886198814572672) (.L 0 3 2 11250005240417196125158674667474168027820227))
    (.M 1 5 3 3 (.L 10 11 0 15121670411149612082150141297364720219628170) (.L 10 11 0 15121670411149612082150286565474300682347146)))))
    (.T 3 11
    (.B 8 11
    (.M 6 10 8 8
    (.M 1 5 11 3 (.L 2 11 2 12024339350456297886788000661681638090781387) (.L 0 8 1 14159200640894827560234434248936761548441216))
    (.M 1 5 11 3 (.L 2 11 2 12024339350456297887383018838523213387707083) (.L 0 11 2 11294260748501960329969740820471089507644107))))
    (.B 8 3
    (.M 2 0 6 10
    (.M 6 10 8 8 (.L 3 8 0 15210222581451035960122430893797959833759939) (.L 3 8 0 15210222581451038397316883236890376041410755))
    (.M 2 0 8 10 (.L 3 8 0 15210222581451035953482783618883238663303363) (.M 0 2 8 8 (.L 3 8 0 15210222581441528573981071898372013389263043) (.L 3 8 0 15210222581441501494042712530678499970920643)))))))
    (.T 0 8
    (.T 3 11
    (.B 8 11
    (.M 2 0 6 10
    (.M 8 0 6 10 (.M 10 6 8 8 (.L 3 8 0 15221140881951792655408314209703605558849859) (.L 3 8 0 15221140881951792656003332386545180855775555)) (.L 3 8 0 15221140881951790334270740549615590122991939))
    (.M 2 0 8 8 (.L 3 8 0 15221140881951790334269119541980112896143683) (.L 3 8 0 15221140881951790327657806465962609596969283))))
    (.B 8 3
    (.M 2 0 6 10
    (.M 8 0 6 10 (.M 10 6 8 8 (.L 3 8 0 15210222581451035960122430893797959833759939) (.L 3 8 0 15210222581451038397316883236890376041410755)) (.L 3 8 0 15210222581441528580620719173286734559719619))
    (.M 2 0 8 8 (.L 3 8 0 15210222581441528573981071898372013389263043) (.L 3 8 0 15210222581441501494042712530678499970920643)))))
    (.T 3 11
    (.B 0 11
    (.M 8 0 6 10
    (.M 1 5 11 3 (.L 3 11 0 15221111638165121783375583648198896807326019) (.L 0 11 2 11327354559006723368255164145756030584009419))
    (.M 1 5 11 3 (.L 2 8 1 14148308925593516133298540453705240787025920) (.L 0 8 1 14148308925593518727375174759235386462961664))))
    (.B 0 3
    (.M 8 0 6 10
    (.M 1 5 3 3 (.L 0 3 2 11327343756396733320336234606417041220186307) (.M 1 5 11 3 (.L 0 3 2 11327343756396734579135043928402283235914051) (.L 0 1 1 11648581113380089277764589775171620866359296)))
    (.M 1 5 11 3 (.L 2 8 1 14148308925593516290458897003607033498828800) (.M 1 5 3 3 (.L 0 8 1 14148308925593516290487755897199706123534336) (.L 0 8 1 14148308925593518727682208240292122331185152))))))))
    (.T 4 10
    (.T 0 10
    (.T 3 11
    (.B 10 11
    (.M 2 0 10 10
    (.L 10 11 0 15221119262120394595702474184412786868658826)
    (.M 0 2 4 10 (.L 10 11 0 15221119262120394595702474184417529603597322) (.M 2 0 6 10 (.L 3 8 0 15221140881951951267069242494114075613344067) (.L 3 8 0 15221140881951951259862911241254997017243971)))))
    (.B 10 3
    (.M 1 5 11 3
    (.M 8 4 10 10 (.L 3 10 1 14867158146821725821448097570886198814572672) (.L 0 3 2 11250005240417196125158674667474168027820227))
    (.M 1 5 3 3 (.L 10 11 0 15121667752044583405001542036184287617786506) (.L 10 11 0 15121667752044583405001687304293868080505482)))))
    (.T 3 11
    (.B 0 11 (.M 1 5 11 3 (.L 3 11 0 15221111638165121783375583648207555461394755) (.L 0 11 2 11327354559006725805449616488848446791660235)))
    (.B 0 3 (.M 1 5 3 3 (.L 0 3 2 11327343756396733320336234641882888285728963) (.M 1 5 11 3 (.L 0 3 2 11327343756396734579135043928410941889982787) (.L 0 1 1 11648581113380091714959042118264037074010112))))))
    (.T 0 4
    (.T 3 11 (.B 4 11 (.L 3 4 1 12743185747055361735716198563609802055876736)) (.B 4 3 (.L 3 4 1 12743196547032827488157665907042166833676416)))
    (.T 3 11 (.B 0 11 (.L 0 11 1 15221140867350040369573170271694191937978368)) (.B 0 3 (.L 2 3 1 12389292084803240300218815698797100081348608))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem branch99_ok : Can true 196160925854182413993333389132258489525170970975782567941 :=
  verify_sound (t := branch99) (by decide +kernel)

theorem branch49_ok : Can true 196160925854182413993998003130150947461586845708903776261 :=
  split_tournament 3 7 _ (by decide +kernel) branch98_ok branch99_ok

theorem branch24_ok : Can true 196160925854182413993998003130189633087805506643239632901 :=
  split_tournament 3 5 _ (by decide +kernel) branch48_ok branch49_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
def branch100 : Plan :=
  (.T 1 7
    (.T 7 11
    (.T 0 10
    (.T 8 10
    (.B 10 11
    (.M 6 10 8 10
    (.M 2 0 10 10 (.M 5 1 11 7 (.L 8 11 2 14148308925603503836558327209665924560106187) (.L 8 11 2 14148308925603501476735127321909775533650635)) (.L 8 11 0 15221116562115885695497982020990492430078600))
    (.L 9 10 0 15221119615602387663461542520685925104657034)))
    (.B 8 11
    (.M 6 10 8 8
    (.L 8 11 0 15221116562115885695497982020981690951303688)
    (.M 10 6 10 8
    (.M 2 0 10 10 (.M 5 1 11 7 (.L 8 11 2 14148308925603503836558327209665924560106187) (.L 8 11 2 14148308925603501476735127321909775533650635)) (.L 8 11 0 15221116562115885695497982020990492430078600))
    (.L 9 10 0 15221119615602387663461542520685925104657034)))))
    (.T 0 8
    (.B 8 11
    (.M 8 0 6 10
    (.M 10 6 8 8
    (.L 8 11 0 15221116562115885695497982020981690951303688)
    (.M 10 6 10 8
    (.M 2 0 10 10 (.M 5 1 11 7 (.L 8 11 2 14148308925603503836558327209665924560106187) (.L 8 11 2 14148308925603501476735127321909775533650635)) (.L 8 11 0 15221116562115885695497982020990492430078600))
    (.L 9 10 0 15221119615602387663461542520685925104657034)))
    (.M 1 7 11 11
    (.M 5 1 11 11 (.L 2 8 1 14159200640894829881343151328034843000832128) (.M 5 1 9 11 (.L 2 8 1 14159200640894829881343886891954782169202816) (.L 2 8 1 14159200640894829881343887065343367822966912)))
    (.M 7 1 9 11 (.M 5 1 9 11 (.L 2 8 1 14159200640894829881938905068796357466128512) (.L 2 8 1 14159200640894829881938905242184943119892608)) (.L 2 8 1 14159200640894829881939025146021422231978112)))))
    (.B 0 11 (.L 0 4 0 15221140888443906902932444475040723248873472))))
    (.T 8 10
    (.T 0 10
    (.B 10 7
    (.M 0 10 4 8
    (.M 4 8 10 10 (.L 7 10 1 14867058409926739315193017671918504886927488) (.L 5 7 1 13805207242352153940669429559169820136571008))
    (.M 5 1 7 7 (.M 0 10 6 10 (.L 7 10 1 14867058409926739315191616872290408624816256) (.L 7 10 1 14867160781577720163968970418298758513033344)) (.L 5 10 1 14867160805926753280009063038977238293807232))))
    (.B 0 7
    (.M 0 10 4 8
    (.L 5 7 1 13805207242352153940064891708822590222499840)
    (.M 7 7 9 11
    (.M 3 7 9 11 (.M 1 7 9 11 (.L 1 10 1 14856185348623291979490914523203349296709632) (.L 1 10 1 14856185348623289619667714635447200270254080)) (.L 1 10 1 14856185348613306871190917328910413732511744))
    (.L 1 10 1 14856185308373006217546003207799067181056000)))))
    (.T 0 8
    (.B 8 7
    (.M 0 8 4 8
    (.L 5 7 1 13805207242352153940159413979019898453491840)
    (.M 5 1 7 7
    (.M 0 8 6 10 (.L 6 7 1 13739786399292875099701332716663639959928960) (.L 7 8 2 13794328863531811259155113372917108925039112))
    (.M 1 5 11 7
    (.M 0 8 6 10
    (.M 6 10 8 8 (.L 6 11 1 15210165390889522397605121058654342289031296) (.L 6 11 1 15210165431778860158566888633332000881639552))
    (.M 11 1 11 7 (.L 7 8 2 13794328863531811259155113369486632646377992) (.L 0 7 1 13794328863531811259155190691859982148797952)))
    (.M 6 10 8 8 (.L 0 8 1 14148225184239767026756521695404899258435072) (.M 0 8 10 6 (.L 0 1 1 11648581113380250209979143949453701516625024) (.L 0 8 1 14148225184239767026756521695404899258861056)))))))
    (.B 0 7
    (.M 7 7 9 11
    (.M 11 7 11 9
    (.M 5 1 9 7
    (.M 0 8 6 10 (.M 7 9 11 11 (.L 0 11 1 15221140867999237190805006084530799706112000) (.L 6 7 1 13739870140656611677630301125426236308848640)) (.L 0 3 0 15221140867994245816566659304284077729251328))
    (.L 0 3 0 15221140867999237190805057957552469941157888))
    (.M 0 0 4 8 (.M 2 0 8 4 (.L 7 10 0 15221116935956109640151980049646259886654023) (.L 7 10 0 15221116935956109640151980015869262681375303)) (.L 7 10 0 15221116935956109640151980015861016344166983)))
    (.M 0 0 4 8 (.M 2 0 8 4 (.L 7 10 0 15112139783133405470177711298910086519615943) (.L 7 10 0 15112139783133405470177572948329533697978823)) (.L 7 10 0 15112139783133405470177572914552536492700103)))))))
    (.T 0 10
    (.T 8 10
    (.T 1 11
    (.B 10 11 (.L 10 11 0 15221119262769590159344501434759810954338954))
    (.B 10 1
    (.M 4 8 10 10
    (.M 1 1 3 7 (.L 3 10 1 14867158146821725821448242874496673275969664) (.M 2 0 10 10 (.L 1 10 1 14867158146827352278680453925689822167176832) (.L 0 1 1 11681334724599991916212082537807281086338176)))
    (.L 0 1 1 11681334724599991916212082502341573607756928))))
    (.T 1 11
    (.B 8 11 (.M 6 10 8 8 (.L 0 8 1 14159200640894829997428886592029177756092032) (.L 0 11 2 11294260748501960329969740855936936573186763)))
    (.B 8 1 (.M 6 10 8 8 (.L 0 1 1 11681334724599991915616919057390417848112256) (.L 0 1 1 11681334724599991916211937234231993145037952)))))
    (.T 0 8
    (.T 1 11
    (.B 8 11 (.M 8 0 6 10 (.M 10 6 8 8 (.L 0 8 1 14159200640894829997428886592029177756092032) (.L 0 11 2 11294260748501960329969740855936936573186763)) (.L 0 8 1 14159200640894829997428886592029177755993600)))
    (.B 8 1
    (.M 8 0 6 10
    (.M 10 6 8 8 (.L 0 1 1 11681334724599991915616919057390417848112256) (.L 0 1 1 11681334724599991916211937234231993145037952))
    (.M 1 1 3 7 (.L 0 8 1 14159200640894829997428961551375138873148928) (.L 1 8 0 15210219922985537010790594354444661399752769)))))
    (.T 1 11
    (.B 0 11 (.M 8 0 6 10 (.L 0 11 2 11327354559006723368255164181221877649552075) (.L 0 8 1 14148308925603501475851972065772173000704000)))
    (.B 0 1
    (.M 8 0 6 10
    (.L 0 1 1 11681334724599991876921845772617522679906304)
    (.M 8 0 10 0 (.L 0 1 1 11681334724599991915607472000285656270503936) (.M 1 1 9 11 (.L 0 8 1 14148308925603501475851972173295614506827776) (.L 0 1 1 11681334745069934579930406111316826086965248)))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem branch100_ok : Can true 196160925854182413993998003130150951888830193197146832901 :=
  verify_sound (t := branch100) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
def branch101 : Plan :=
  (.T 0 10
    (.T 8 10
    (.T 1 11
    (.T 3 11
    (.B 10 11
    (.M 5 1 3 11
    (.M 4 8 10 10 (.M 3 11 9 11 (.L 10 11 0 15221119262769592635829045221733634507055754) (.L 2 10 1 14867160805932539566636748066294860956041344)) (.L 2 11 2 12024339350456297887383164106632793850426059))
    (.L 10 11 0 15221119262769590159344356166650230491619978)))
    (.B 10 3
    (.M 5 1 3 11
    (.M 4 8 10 10 (.L 3 10 1 14867158146821725821448097570886198814572672) (.L 0 3 2 11250005240417196125158674667474168027820227))
    (.M 1 5 3 3 (.L 10 11 0 15121670411149612082150141297364720219628170) (.L 10 11 0 15121670411149612082150286565474300682347146)))))
    (.T 1 3
    (.B 10 3 (.M 5 1 3 3 (.L 10 11 0 15121670411149612082150141297364720219628170) (.L 10 11 0 15121670411149612082150286565474300682347146)))
    (.B 10 1
    (.M 4 8 10 10
    (.M 1 1 7 3 (.L 3 10 1 14867158146821725821448242874496673275969664) (.M 2 0 10 10 (.L 1 10 1 14867158146827352278680453925689822167176832) (.L 0 1 1 11681334724599991916212082537807281086338176)))
    (.L 0 1 1 11681334724599991916212082502341571459748992)))))
    (.T 1 11
    (.T 3 11
    (.B 8 11
    (.M 6 10 8 8
    (.M 5 1 3 11 (.L 2 11 2 12024339350456297886788000661681638090781387) (.L 0 8 1 14159200640894827560234434248936761548441216))
    (.M 5 1 3 11 (.L 2 11 2 12024339350456297887383018838523213387707083) (.L 0 11 2 11294260748501960329969740820471089507644107))))
    (.B 8 3
    (.M 2 0 6 10
    (.M 6 10 8 8 (.L 3 8 0 15210222602545378249111428884944150767349955) (.L 3 8 0 15210222602545378249706447061785726064275651))
    (.M 2 0 8 10 (.L 3 8 0 15210222602545378249109807877308673540501699) (.M 0 2 8 8 (.L 3 8 0 15210222602545375927972234217220658104643779) (.L 3 8 0 15210222602545375921360921141203154805469379))))))
    (.T 1 3
    (.B 8 3
    (.M 6 10 8 8
    (.M 5 1 3 3 (.L 0 1 1 11648581113380247772784764240407414772143232) (.L 0 1 1 11648581113380247772784764240407416886072448))
    (.M 5 1 3 3 (.L 0 1 1 11648581113380250209979216583499830979794048) (.L 0 1 1 11648581113380250209979216583499833093723264))))
    (.B 8 1 (.M 6 10 8 8 (.L 0 1 1 11681334724599991915616919057390415700104320) (.L 0 1 1 11681334724599991916211937234231990997030016))))))
    (.T 0 8
    (.T 1 11
    (.T 3 11
    (.B 8 11
    (.M 2 0 6 10
    (.M 8 0 6 10 (.M 10 6 8 8 (.L 0 8 1 14159200640894828778831728442851741456238208) (.L 0 11 2 11294260748501960329969740838204014030271179)) (.L 0 8 1 14159200640894828778831728442851741456139776))
    (.M 2 0 8 8 (.L 3 8 0 15221140881956942640752027540593113053544899) (.L 3 8 0 15221140881956942640750413450486663467778499))))
    (.B 8 3
    (.M 2 0 6 10
    (.M 8 0 6 10 (.M 10 6 8 8 (.L 3 8 0 15210222602545378249111428884944150767349955) (.L 3 8 0 15210222602545378249706447061785726064275651)) (.L 3 8 0 15210222602545375927973855224856135331492035))
    (.M 2 0 8 8 (.L 3 8 0 15210222602545375927972234217220658104643779) (.L 3 8 0 15210222602545375921360921141203154805469379)))))
    (.T 1 3
    (.B 8 3
    (.M 5 1 9 11
    (.M 3 1 9 11 (.M 3 3 11 9 (.L 3 8 1 14159197961339346152670512229634056426356864) (.L 3 8 1 14159197961339346152671077161171313781375104)) (.L 3 8 1 14159197961339346152671077304723551903809664))
    (.M 5 1 3 3 (.L 3 8 1 14159197961339346153171648151907734296461440) (.L 3 8 1 14159197961339346153171793420017314759180416))))
    (.B 8 1
    (.M 8 0 6 10
    (.M 10 6 8 8 (.L 0 1 1 11681334724599991915616919057390415700104320) (.L 0 1 1 11681334724599991916211937234231990997030016))
    (.M 1 1 7 3 (.L 0 8 1 14159200640894829997428961551375138873148928) (.L 1 8 0 15210219922985537010790594354444661399752769))))))
    (.T 1 11
    (.T 3 11
    (.B 0 11
    (.M 8 0 6 10
    (.M 5 1 3 11 (.L 3 11 0 15221111638165121783375583648198896807326019) (.L 0 11 2 11327354559006723368255164145756030584009419))
    (.M 5 1 3 11 (.L 2 8 1 14148308925593516133298540453705240787025920) (.L 0 8 1 14148308925593518727375174759235386462961664))))
    (.B 0 3
    (.M 5 1 9 11
    (.M 3 3 9 11 (.L 3 8 1 14137333466341673345550583695355206808633344) (.L 3 8 1 14137333466341673347864543271961332963344384))
    (.M 5 1 3 11 (.L 0 3 2 11251117845793199009442741616595635186970819) (.M 1 5 3 3 (.L 0 1 1 11648581216901509113399941790535940879941632) (.L 0 1 1 11648581216901509113399941790544599534010368))))))
    (.T 1 3
    (.B 0 3
    (.M 8 0 6 10
    (.M 5 1 3 3 (.L 0 1 1 11648581113380089277764589775162962212290560) (.L 0 1 1 11648581113380089277764589775171620866359296))
    (.M 5 1 3 3 (.L 0 8 1 14148308925593516290487755897199706123534336) (.L 0 8 1 14148308925593518727682208240292122331185152))))
    (.B 0 1
    (.M 8 0 6 10
    (.L 0 1 1 11681334724599991876921845772608724439400448)
    (.M 8 0 10 0 (.L 0 1 1 11681334724599991915607472000276858029998080) (.M 1 1 9 11 (.L 0 8 1 14148308925593357795170067767323091082936320) (.L 0 1 1 11681334745069934579930406111308027846459392)))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem branch101_ok : Can true 196160925854182413993333389132258493952380541466820345861 :=
  verify_sound (t := branch101) (by decide +kernel)

theorem branch50_ok : Can true 196160925854182413993998003130150951888796416199941554181 :=
  split_tournament 3 7 _ (by decide +kernel) branch100_ok branch101_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
def branch51 : Plan :=
  (.T 4 10
    (.T 0 10
    (.T 3 7
    (.T 1 7
    (.T 7 11
    (.B 10 11 (.L 9 10 0 15221119615602409907696623429862739698295434))
    (.B 10 7
    (.M 7 7 9 11
    (.M 0 10 4 10 (.L 8 10 1 14867058424469225743717640068135295986434176) (.M 9 7 9 11 (.L 9 10 0 15123115614288029232528119424275088224592457) (.L 1 10 1 14867077044113992555764660604557448064796288)))
    (.M 8 4 10 10 (.L 7 10 0 15112140178072646204994960328760576658665927) (.M 0 10 4 8 (.L 2 7 2 12024334052715862473265712064612496356700615) (.L 7 10 0 15112140178072646204995107940457201493373383))))))
    (.T 1 11
    (.B 10 11 (.L 10 11 0 15221119262120394595702619452518311825285770))
    (.B 10 1
    (.M 8 4 10 10
    (.M 1 1 3 7 (.L 3 10 1 14867158146821725821448242874496673275969664) (.M 2 0 10 10 (.L 1 10 1 14867158146827352278680453925689822167176832) (.L 0 1 1 11681334724599991916212082537807281086338176)))
    (.L 0 1 1 11681334724599991916212082502341573607756928)))))
    (.T 1 11
    (.T 3 11
    (.B 10 11
    (.M 5 1 3 11
    (.M 8 4 10 10 (.M 3 11 9 11 (.L 10 11 0 15221119262769592635829045221733634507055754) (.L 2 10 1 14867160805932539566636748066294860956041344)) (.L 2 11 2 12024339350456297887383164106632793850426059))
    (.L 10 11 0 15221119262120394595702474184408731362566794)))
    (.B 10 3
    (.M 5 1 3 11
    (.M 8 4 10 10 (.L 3 10 1 14867158146821725821448097570886198814572672) (.L 0 3 2 11250005240417196125158674667474168027820227))
    (.M 1 5 3 3 (.L 10 11 0 15121667752044583405001542036184287617786506) (.L 10 11 0 15121667752044583405001687304293868080505482)))))
    (.T 1 3
    (.B 10 3 (.M 5 1 3 3 (.L 10 11 0 15121667752044583405001542036184287617786506) (.L 10 11 0 15121667752044583405001687304293868080505482)))
    (.B 10 1
    (.M 8 4 10 10
    (.M 1 1 7 3 (.L 3 10 1 14867158146821725821448242874496673275969664) (.M 2 0 10 10 (.L 1 10 1 14867158146827352278680453925689822167176832) (.L 0 1 1 11681334724599991916212082537807281086338176)))
    (.L 0 1 1 11681334724599991916212082502341571459748992))))))
    (.T 3 7
    (.T 1 7
    (.T 7 11
    (.B 0 11 (.L 0 4 0 15221140888443906903480238987053602093662208))
    (.B 0 7
    (.M 7 7 9 11
    (.M 9 7 9 11
    (.L 9 10 0 15123115614379301333036996665611395105071689)
    (.M 0 0 4 10 (.M 10 0 10 4 (.L 8 10 1 14867077033661166732539860721434139911258240) (.L 1 10 1 14867077044113992555764660604557448064796288)) (.L 1 9 1 14513180702312332019538951937280362079059968)))
    (.M 0 0 4 10 (.L 1 6 2 11615906132391481938069520703025545186931143) (.M 10 0 8 4 (.L 5 7 1 13805207242347002852218612127664668171304960) (.L 1 10 1 14856185308373006217546003207799067181056000))))))
    (.T 1 11 (.B 0 11 (.L 0 11 2 11327354559006725805449616524314293857202891)) (.B 0 1 (.L 0 1 1 11681334724599991877516863949459097976832000))))
    (.T 1 11
    (.T 3 11
    (.B 0 11 (.M 5 1 3 11 (.L 3 11 0 15221111638165121783375583648207555461394755) (.L 0 11 2 11327354559006725805449616488848446791660235)))
    (.B 0 3 (.M 5 1 3 11 (.L 0 3 2 11251117845793199007936306726293141896573123) (.M 1 5 3 3 (.L 0 1 1 11648581113380091714959042118255378419941376) (.L 0 1 1 11648581113380091714959042118264037074010112)))))
    (.T 1 3
    (.B 0 3 (.M 5 1 3 3 (.L 0 1 1 11648581113380091714959042118255378419941376) (.L 0 1 1 11648581113380091714959042118264037074010112)))
    (.B 0 1 (.L 0 1 1 11681334724599991877516863949450299736326144))))))
    (.T 0 4
    (.T 7 11
    (.T 1 3
    (.T 3 11
    (.B 4 11
    (.M 2 0 4 4
    (.L 1 4 1 12743280290384397870320724098085377029707008)
    (.M 0 2 0 4
    (.L 1 4 1 12732304852835525640105147760538389685731328)
    (.M 2 4 6 10
    (.L 0 11 1 15221140888443907289883041067472058004799488)
    (.M 5 1 11 3 (.L 0 11 1 15221140888448898664121439703007527740899328) (.M 0 0 4 2 (.L 2 4 0 15221140888448898664121421269495988017438978) (.L 0 1 0 15221140888448898664121439720743680652869632)))))))
    (.B 4 3
    (.M 4 4 6 10
    (.M 0 4 10 6
    (.M 5 1 3 3 (.L 0 3 2 11250013257323545703230042206981286935146691) (.M 1 5 11 3 (.L 0 3 2 11250013257328701742845998603095595512512835) (.L 0 1 1 11648581113385241584812633395876878126748800)))
    (.M 5 1 11 3
    (.M 0 4 0 10 (.L 0 3 2 11327343756396733320336309600085358400782531) (.L 3 4 2 12378324730757842477259831180939389913022852))
    (.M 5 1 3 3 (.L 0 3 1 12389300207857898786929012233788094258951424) (.L 0 5 0 15210249193595664943207129659040467891523712))))
    (.M 5 1 11 3 (.L 3 4 2 12378324726797622616814524677048135472136452) (.L 3 4 0 15210249193597247649093950094130155577426115)))))
    (.T 1 11
    (.B 4 11
    (.M 4 4 6 10
    (.L 1 6 0 15221140888447313521040221197395561555431617)
    (.M 1 11 7 11 (.L 4 6 0 15221140888442478397199317599856638834524420) (.M 1 11 9 11 (.L 4 8 0 15221140861502104095540437188005541247992068) (.L 3 10 0 15221108481248632897029235563357834690707716)))))
    (.B 4 1 (.M 4 4 6 10 (.L 1 6 0 15210249187104501588413452480049721832640577) (.M 5 1 11 1 (.L 0 4 2 11262009541938248556807453825486388236665092) (.L 1 4 0 15210249193597247649093950396706134780809281))))))
    (.T 1 7
    (.T 3 7
    (.B 4 7
    (.M 4 4 6 10
    (.M 2 0 6 4 (.L 6 7 0 15210249167959013945080633869644511922385351) (.L 6 7 0 15210249167959013950213846236523815346926023))
    (.M 5 1 7 7 (.L 4 7 0 15210249167299834375055452277234753020117252) (.L 4 7 0 15210249167299834375055452277278596046274820))))
    (.B 4 3 (.L 3 4 0 15210249173152578768835165429697962453254339)))
    (.T 1 3 (.B 4 3 (.L 3 4 0 15210249173152578768825572798520460315738307)) (.B 4 1 (.L 1 4 0 15210249173152578768825573101096439519121473)))))
    (.T 3 7
    (.T 1 7
    (.T 7 11 (.B 0 11 (.L 0 0 0 15221140888443907289883116043407451182596096)) (.B 0 7 (.L 5 7 1 13805120613746688748161019773882154499964928)))
    (.T 1 11 (.B 0 11 (.L 0 1 1 11648157089649436326795585839277655498162176)) (.B 0 1 (.L 0 1 1 11681334620424227826983264863502252898779136))))
    (.T 1 11
    (.T 3 11
    (.B 0 11 (.L 5 11 1 15221140867347504449250803490208448791445504))
    (.B 0 3
    (.M 5 1 3 11
    (.M 0 0 10 4
    (.M 2 0 4 10 (.L 3 7 0 15210222602545378211011373794741426159104195) (.M 2 0 6 10 (.L 3 8 0 15210222602545378203765640260476922569699523) (.L 3 8 0 15210222602545348686632828549690992943706307)))
    (.M 0 0 6 10 (.M 2 0 6 10 (.L 3 8 0 15210222602545378203765494992367342106980547) (.L 3 8 0 15210222602545348686632683281581412480987331)) (.L 3 8 0 15210222602545348686075444036602794345771203)))
    (.M 1 5 3 3
    (.L 0 3 1 12389300207863048617185410618414083355967488)
    (.M 1 3 1 5
    (.L 0 1 1 11681334620424227826983264828036405833236480)
    (.M 1 1 9 11 (.L 0 3 1 12378324749909913908066371206804396043141120) (.M 0 4 6 10 (.L 0 1 1 11681334745069776085514769531806419903840256) (.L 0 1 1 11681334745069783474469379016419935707987968))))))))
    (.T 1 3
    (.B 0 3
    (.M 5 1 3 3
    (.L 0 3 1 12389300207863048617185410618414083355967488)
    (.M 1 3 1 5
    (.L 0 1 1 11681334620424227826983264828036405833236480)
    (.M 1 1 9 11 (.L 0 3 1 12378324749909913908066371206804396043141120) (.M 0 4 6 10 (.L 0 1 1 11681334745069776085514769531806419903840256) (.L 0 1 1 11681334745069783474469379016419935707987968))))))
    (.B 0 1
    (.M 3 1 5 1
    (.L 0 1 1 11681334620424227826983264828036405833236480)
    (.M 1 1 9 11 (.L 0 3 1 12378324749909913908066371206804396043141120) (.M 0 4 6 10 (.L 0 1 1 11681334745069776085514769531806419903840256) (.L 0 1 1 11681334745069783474469379016419935707987968))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem branch51_ok : Can true 196160925854182326881712071369904305560044818846632247301 :=
  verify_sound (t := branch51) (by decide +kernel)

theorem branch25_ok : Can true 196160925854182413993998003130150947461577838509649166341 :=
  split_tournament 4 8 _ (by decide +kernel) branch50_ok branch51_ok

theorem branch12_ok : Can true 196160925854182413993998003130189633087805506643237666821 :=
  split_tournament 1 5 _ (by decide +kernel) branch24_ok branch25_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
def branch104 : Plan :=
  (.T 1 5
    (.T 0 4
    (.T 4 8
    (.T 5 11
    (.B 8 11 (.M 10 6 8 8 (.L 3 11 1 15221140867989253223730973345347674913636480) (.L 3 11 1 15221140867999235972207770651884461451378816)))
    (.B 8 5 (.M 5 5 9 11 (.L 5 8 1 14159200617199176911321981714052484091084928) (.L 5 8 1 14159100904005640591052878736064047725150336))))
    (.T 5 11
    (.B 4 11 (.M 4 4 6 8 (.L 0 11 1 15221140888443904852688591030794399205296256) (.M 4 4 10 6 (.L 0 11 1 15221140888443907289883043373886815412947072) (.L 3 4 0 15221140888448898664121442022650488951947524))))
    (.B 4 5 (.M 4 4 6 8 (.L 4 5 1 13097249549187402642712921219082485207400576) (.M 4 4 10 6 (.L 4 5 1 13097249549187402643232381532198146180907136) (.L 4 5 0 15210249193595979688933156503233609663271172))))))
    (.T 0 8
    (.T 5 11
    (.B 8 11
    (.M 10 6 8 8
    (.L 5 8 2 13086368678044438840834927378683745299628552)
    (.M 0 8 10 6 (.L 5 11 2 13086368678044438880441651512646064841994955) (.M 0 8 0 10 (.L 5 11 2 13086368678044438998014484777112371125859019) (.L 5 8 2 13086368678044438998004815166736900333277832)))))
    (.B 8 5
    (.M 10 6 8 8
    (.L 5 8 2 13097260393345750267147030608666502204260872)
    (.M 0 8 10 6 (.L 5 11 2 13097260393345750267156700219050770382501195) (.M 0 8 0 10 (.L 5 11 2 13097260393345750267185404524046977976808779) (.L 5 8 2 13097260393345750267185402163302257402876552))))))
    (.T 5 11
    (.B 0 11 (.M 0 8 10 6 (.L 5 11 0 15221113840363322897217935980634539448361478) (.M 8 0 10 0 (.L 5 11 2 13086368678044438998014484777112371125859019) (.L 5 8 2 13086368678044438998004815166736900333277832))))
    (.B 0 5 (.M 0 8 10 6 (.L 5 11 0 15099460235078906412333204626903171273351493) (.M 8 0 10 0 (.L 5 11 2 13097260393345750267185404524046977976808779) (.L 5 8 2 13097260393345750267185402163302257402876552)))))))
    (.T 1 11
    (.T 0 4
    (.T 4 8
    (.B 8 11 (.M 10 6 8 8 (.L 4 11 1 15221140867989253223730973338592127287820416) (.L 4 11 1 15221140867999235972207770645128913825562752)))
    (.B 4 11
    (.M 2 0 4 4
    (.M 4 4 6 8 (.L 1 8 0 15221140881307113058332976044063379409875202) (.M 4 4 10 6 (.L 1 10 0 15221108977239065784128491661177506615275778) (.L 4 10 2 12743280310834069211178424876114012863771339)))
    (.M 2 0 2 4 (.L 1 8 0 15221140881307113058332976044063378319089794) (.L 1 2 1 12035228282676350519772947153671671115678848)))))
    (.T 0 8
    (.B 8 11 (.M 1 11 9 11 (.L 8 9 0 15221140883250320221203942316271514618462728) (.M 10 6 8 8 (.L 5 11 2 13086368678044440139538335363703207978906315) (.L 5 11 2 13086368678044440139538335363711866632975051))))
    (.B 0 11 (.L 0 5 1 13086368678044440137734023603028616110145536))))
    (.T 4 8
    (.T 0 8
    (.B 8 1
    (.M 1 1 9 11
    (.M 5 1 9 11 (.M 3 5 11 9 (.L 3 8 1 14159200640894194798750737769118553906086016) (.L 3 8 1 14159200640894194798751450274608400937517184)) (.L 3 8 1 14159200640894194798751450454189436078915712))
    (.M 1 1 3 5 (.L 3 8 1 14159197958743198942501605777298273641431168) (.M 2 0 8 8 (.L 1 8 1 14159197981789166121900357939584375319696896) (.L 0 1 1 11681334745069935799132097516813698244351104)))))
    (.B 0 1
    (.M 1 1 9 11
    (.M 5 1 9 11 (.M 3 5 11 9 (.L 3 8 1 14148308923001727690154393423856883779239936) (.L 3 8 1 14148308923001727693072815910270324521304064)) (.L 3 8 1 14148308923001727693073551474190263689674752))
    (.L 0 1 1 11681334745069935799132097516800572823961600))))
    (.T 0 4
    (.B 4 1
    (.M 2 0 4 4
    (.M 4 4 6 8
    (.L 1 8 0 15210219940843406339537304431431653633564737)
    (.M 4 4 10 6
    (.L 1 10 0 15079540878121771197969272130896686954324033)
    (.M 5 1 11 1 (.M 1 11 3 5 (.L 3 4 0 15210249193597247649093952706503882490003716) (.L 0 4 1 12732304813274685708182637232684067676308736)) (.L 4 5 0 15210249193595979688933156503792230292537604))))
    (.M 2 0 2 4 (.L 1 8 0 15210219940843406339537304431427185776533569) (.L 1 2 1 12035236382659449834104047661245944699028608))))
    (.B 0 1 (.L 0 1 1 11681334620429377696241837910511658516086784))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem branch104_ok : Can true 196159429276505787159378992807717404312449111267108585477 :=
  verify_sound (t := branch104) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
def branch105 : Plan :=
  (.T 4 8
    (.T 0 8
    (.T 1 3
    (.T 3 11
    (.B 8 11
    (.M 3 11 7 11
    (.L 7 8 0 15221140883250340033991840790667161516409352)
    (.M 10 6 8 8
    (.L 3 8 2 12378324728121293895400606390933957869339144)
    (.M 0 8 10 6 (.L 3 11 0 15221111139704623246459298045367892871754051) (.M 0 8 0 10 (.L 3 11 0 15221111139704623364032131309834199155618115) (.L 3 8 2 12378324730758165639193079736045319068881544))))))
    (.B 8 3
    (.M 1 3 9 11
    (.M 5 3 9 11 (.M 3 3 9 11 (.L 3 8 1 14159200640894194798750737769109895252017280) (.L 3 8 1 14159200617199189293532918242932314114883712)) (.L 3 8 1 14159200640894194798751450418723726452326528))
    (.M 1 3 11 3 (.L 3 8 1 14159197958743198942501460365636455056277632) (.L 3 8 1 14159197958743198942501460509188693178712192)))))
    (.T 1 11
    (.B 8 11
    (.M 1 11 9 11
    (.L 8 9 0 15221140883250320222115361335575441825628680)
    (.M 10 6 8 8 (.L 8 11 0 15221116562115883218408755097338684142813704) (.M 4 8 6 10 (.L 6 11 2 13440264977653538830891106975716196837274315) (.L 8 11 0 15221116562115884476305590098645791084151432)))))
    (.B 8 1
    (.M 1 1 9 11
    (.M 3 1 11 9
    (.M 5 3 9 11 (.L 3 8 1 14159200640894194798750737769118553906086016) (.L 3 8 1 14159200640894194798751450274608400937517184))
    (.M 3 1 3 11 (.L 3 8 1 14159197958743198942501460365636455056277632) (.L 3 8 1 14159197958743198942501460509188693178712192)))
    (.M 1 1 5 3 (.L 3 8 1 14159197958743198942501605777298273641431168) (.M 2 0 8 8 (.L 1 8 1 14159197981789166121900357939584375319696896) (.L 0 1 1 11681334745069935799132097516813698244351104)))))))
    (.T 1 11
    (.T 3 11
    (.B 0 11 (.M 0 8 10 6 (.L 3 11 0 15221111638165121783375583666503566420361539) (.M 7 11 9 11 (.L 3 9 0 15221140881956942634101173832585292965495107) (.L 3 11 0 15221111638165121783375951448459206677512515))))
    (.B 0 3 (.M 5 3 9 11 (.M 3 3 9 11 (.L 3 8 1 14148308923001727692572270427930989525729280) (.L 3 8 1 14148308923001727692572835359468246880747520)) (.L 3 8 1 14148308923001727693073406206652429273399296))))
    (.T 1 3
    (.B 0 3
    (.M 0 8 10 6
    (.L 0 1 1 11648581113385241584217615200730631102791680)
    (.M 3 1 7 11
    (.M 3 3 11 7 (.M 5 3 9 11 (.L 3 8 1 14148308925603025949985234420070041627656192) (.L 3 8 1 14148308925603025952903656906483482369720320)) (.L 2 8 1 14148308925593516290458897003607033498828800))
    (.L 0 8 1 14148308925593516290487755897199706123534336))))
    (.B 0 1
    (.M 1 1 9 11
    (.M 3 1 11 9 (.M 5 3 9 11 (.L 3 8 1 14148308923001727690154393423856883779239936) (.L 3 8 1 14148308923001727693072815910270324521304064)) (.L 0 3 2 11327343756396734579432920817087710081597763))
    (.L 0 1 1 11681334745069935799132097516800570676477952))))))
    (.T 0 4
    (.T 1 11
    (.T 3 11
    (.B 4 11 (.M 2 0 4 4 (.L 3 8 0 15221140881956943705163985757772230766379268) (.M 0 2 0 4 (.L 0 11 1 15210249173142596019829261302099736945078272) (.L 2 11 1 15210249173142596019829261282642772294631424))))
    (.B 4 3
    (.M 2 0 4 4
    (.L 3 8 0 15210222602549735759353091782886809874219203)
    (.M 0 2 8 4
    (.M 0 8 10 6 (.L 3 6 0 15210249187759481040646691079867513603109059) (.L 3 6 0 15210249187759481040089451834888895467892931))
    (.M 0 8 10 6
    (.M 2 0 6 10 (.L 3 6 0 15210249187759481040646690684113696347926723) (.M 0 2 8 6 (.L 3 6 0 15210249187759481040089451439135078212710595) (.L 3 6 0 15210249187759481040087839654871637840638147)))
    (.M 2 0 6 8 (.L 3 6 0 15210249187759481040089451439135078212710595) (.L 3 6 0 15210249187759481040087839654871637840638147)))))))
    (.T 1 3
    (.B 4 3
    (.M 4 4 6 8
    (.L 0 3 1 12389300207863048617492366746211037318821120)
    (.M 4 4 10 6 (.L 0 3 1 12389300207863048617492366781676884384363776) (.M 11 1 5 3 (.L 3 4 0 15210249193597247649093952399973164791120067) (.L 0 3 1 12389300207863048617492439415731674615465216)))))
    (.B 4 1
    (.M 2 0 4 4
    (.M 4 4 6 8
    (.L 1 6 0 15210249187104499151217376643286523240517697)
    (.M 4 4 10 6 (.L 1 6 0 15210249187104501588411828986378939448168513) (.M 11 1 5 3 (.L 3 4 0 15210249193597247649093952706503882490003716) (.L 0 4 1 12732304813274685708182637232684067676308736))))
    (.M 0 2 0 4
    (.M 0 0 8 4
    (.M 0 8 10 6 (.L 1 6 0 15210249187105293908733813657963808980471873) (.L 1 6 0 15210249187105291626281866225543927135211585))
    (.M 0 8 10 6 (.L 0 5 2 11327346457045765916373467396770996249190918) (.M 4 0 6 8 (.L 0 6 1 13440264998752394765318597138678408059813888) (.L 1 6 0 15210249187105291619073763905109787327336513))))
    (.L 0 1 1 11681334620429377696241837910507328400523264))))))
    (.T 1 11
    (.T 3 11
    (.B 0 11 (.L 4 11 1 15221140888443904852537363280759223960993792))
    (.B 0 3
    (.M 3 3 7 11
    (.L 4 11 1 15210249173142595401312626717845373875388416)
    (.M 0 4 6 8
    (.M 0 0 10 6 (.M 2 0 6 10 (.L 3 8 0 15210222602545378203765494848815103984545987) (.L 3 8 0 15210222602545348686632683138029174358552771)) (.L 3 8 0 15210222602545348686075443893050556223336643))
    (.M 0 0 10 6 (.M 2 0 6 10 (.L 3 8 0 15210222602545378203765494992367342106980547) (.L 3 8 0 15210222602545348686632683281581412480987331)) (.L 3 8 0 15210222602545348686075444036602794345771203))))))
    (.T 1 3
    (.B 0 3 (.L 0 3 1 12389300207863048617492366746211036227960832))
    (.B 0 1
    (.M 3 1 7 11
    (.L 0 1 1 11681334620429377696241837946540592974004224)
    (.M 1 1 9 11
    (.L 0 3 1 12378324749909913908066225938694815580422144)
    (.M 0 4 6 8 (.L 0 1 1 11681334745069776084919751354964844606914560) (.M 4 0 10 6 (.L 0 1 1 11681334745069776085514769531806419903840256) (.L 0 1 1 11681334745069783474469379016419935707987968))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem branch105_ok : Can true 196159429276505787159378992807678718686223694933331673093 :=
  verify_sound (t := branch105) (by decide +kernel)

theorem branch52_ok : Can true 196159429276505787159378992807717404312442355867667529733 :=
  split_tournament 3 5 _ (by decide +kernel) branch104_ok branch105_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
def branch53 : Plan :=
  (.T 4 8
    (.T 0 8
    (.T 1 5
    (.T 3 5
    (.T 5 7
    (.B 8 7 (.M 0 8 4 8 (.M 2 0 8 4 (.L 7 8 0 15210227900301077612004986584983403724046791) (.L 7 8 0 15210227900301077612004986584975157386838471)) (.L 7 8 0 15210227900301077612004986584975155239354823)))
    (.B 8 5 (.M 0 8 4 8 (.M 2 0 8 4 (.L 5 8 2 13097260393345752588889067181385389915804168) (.L 5 8 2 13097260393345750267751493521297374479946248)) (.L 5 8 2 13097260393345750267147030611490059892593160))))
    (.T 3 7
    (.B 8 7 (.L 7 8 0 15210227900301098638247306556551959016407495))
    (.B 8 3 (.M 1 5 3 3 (.L 7 8 0 15210227900301098638247306521090581000651272) (.L 7 8 0 15210227900301098638247306556556428066193928)))))
    (.T 1 3
    (.T 3 7
    (.B 8 7 (.L 7 8 0 15210227900301098638247304214680152783749575))
    (.B 8 3 (.M 5 1 3 3 (.L 7 8 0 15210227900301098638247306521090581000651272) (.L 7 8 0 15210227900301098638247306556556428066193928))))
    (.T 1 7
    (.B 8 7 (.L 7 8 0 15210227900301098638237859481714413493322183))
    (.B 8 1 (.M 2 0 8 8 (.L 7 8 0 15210227900301098643380664191545311819235848) (.M 0 2 0 8 (.L 0 1 0 15210249173142596020731507740970417951870976) (.L 0 1 0 15210249173142596020731453526631505773989888)))))))
    (.T 1 5
    (.T 3 5
    (.T 5 7
    (.B 0 7 (.M 0 0 4 8 (.M 2 0 8 4 (.L 7 8 0 15210227900301077612004986584983403726143943) (.L 7 8 0 15210227900301077612004986584975157388935623)) (.L 7 8 0 15210227900301077612004986584975155375669703)))
    (.B 0 5 (.M 0 0 4 8 (.M 2 0 8 4 (.L 4 5 0 15210249173142595711170940057025592579871748) (.L 5 8 2 13097260393345750267752086141247304173658825)) (.L 0 5 0 15210249173142595633433469543007964868640768))))
    (.T 3 7
    (.B 0 7 (.L 7 8 0 15210227900301098638247306556551959152722375))
    (.B 0 3 (.M 1 5 3 3 (.L 0 3 0 15210249173142596020646416333707632043360256) (.L 0 3 0 15210249173142596020646416333857028185784320)))))
    (.T 1 3
    (.T 3 7
    (.B 0 7 (.L 7 8 0 15210227900301098638247304214680152920064455))
    (.B 0 3 (.M 5 1 3 3 (.L 0 3 0 15210249173142596020646416333707632043360256) (.L 0 3 0 15210249173142596020646416333857028185784320))))
    (.T 1 7
    (.B 0 7 (.L 7 8 0 15210227900301098638237859481714413629637063))
    (.B 0 1 (.M 0 8 10 6 (.L 0 1 1 11681248220609651676710099198518586570702848) (.L 0 7 0 15210249166001444240242953921872169552580608)))))))
    (.T 0 4
    (.T 3 7
    (.T 1 7
    (.T 5 7
    (.B 4 7 (.M 2 0 4 4 (.L 7 8 0 15210227900301077611707404862507826903544263) (.M 2 0 8 4 (.L 7 8 0 15210227900301077612609376860735928082395591) (.L 7 8 0 15210227900301077612609376860727681745187271))))
    (.B 4 5
    (.M 2 0 4 4
    (.L 4 5 0 15210249173142595710873358334550013609263364)
    (.M 2 0 8 4
    (.M 3 7 5 5 (.L 4 5 0 15210249173142595711170867422970802348770308) (.L 7 8 0 15210227900301077612609451801197229384434759))
    (.M 3 7 5 5 (.L 5 8 2 13097260372901081387271274987963265108714185) (.L 7 8 0 15210227900301077612609451801197227371168839))))))
    (.T 1 5
    (.B 4 5 (.L 4 5 0 15210249173142595710873357995289858643611908))
    (.B 4 1 (.M 1 1 3 7 (.L 3 4 0 15210249173142596020358368123165645033455876) (.L 1 4 0 15210249173142596020348775794559652981379137)))))
    (.T 1 5
    (.T 3 5 (.B 4 5 (.L 4 5 0 15210249173142595710873212727180278180892932)) (.B 4 3 (.L 3 4 0 15210249173142596020358222855051595452793027)))
    (.T 1 3
    (.B 4 3 (.L 3 4 0 15210249173142596020358220224949413068423363))
    (.B 4 1 (.M 2 0 4 4 (.L 4 5 0 15210249173142595710871957177924508467609860) (.L 1 3 0 15210249173142596020433778394716829807022145))))))
    (.T 1 5
    (.T 3 5
    (.T 5 7
    (.B 0 7 (.M 0 0 8 4 (.M 2 0 8 4 (.L 7 8 0 15210227900301077612004986584983403726143943) (.L 7 8 0 15210227900301077612004986584975157388935623)) (.L 7 8 0 15210227900301077612004986584975155375669703)))
    (.B 0 5 (.M 5 7 9 11 (.L 4 5 1 13097246890731411072881175393172335450652672) (.L 4 5 1 13097247097774248306957427080825876578304000))))
    (.T 3 7 (.B 0 7 (.L 6 7 0 15210249167949031201736976295932238577598919)) (.B 0 3 (.L 2 3 0 15210249173142596020433799165600750674968771))))
    (.T 1 7
    (.T 3 7 (.B 0 7 (.L 6 7 0 15210249167949031201738302155662536451621319)) (.B 0 3 (.L 2 3 0 15210249173142596020433925986966257428136131)))
    (.T 1 3 (.B 0 3 (.L 3 4 0 15210249173142596020348775491983673982468291)) (.B 0 1 (.L 0 7 0 15210206627459601258786429943482836297453568)))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem branch53_ok : Can true 45672013290175187330370286745695651758306623493 :=
  verify_sound (t := branch53) (by decide +kernel)

theorem branch26_ok : Can true 196159429276505787149409782839330535265663802915564945413 :=
  split_tournament 7 11 _ (by decide +kernel) branch52_ok branch53_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
def branch27 : Plan :=
  (.T 7 11
    (.T 0 4
    (.T 4 6
    (.T 1 5
    (.T 3 5
    (.T 5 11 (.B 6 11 (.L 0 11 1 15221140888443904852093572853952823908370560)) (.B 6 5 (.L 4 5 1 13097249549187402642712794397716978454233216)))
    (.T 3 11 (.B 6 11 (.L 0 11 1 15221140888443904852093572853952822918363264)) (.B 6 3 (.L 2 3 1 12389292084808390169477243531459883833491584))))
    (.T 1 3
    (.T 3 11 (.B 6 11 (.L 3 6 2 12378324747957329554319380976827647135867270)) (.B 6 3 (.L 3 6 2 12378324747957329554357750204500963003228550)))
    (.T 1 11 (.B 6 11 (.L 0 6 2 11261161536025455190037930989792690285076870)) (.B 6 1 (.L 1 6 0 15210249187104499150623981960115730328064065)))))
    (.T 1 5
    (.T 3 5
    (.T 5 11
    (.B 4 11 (.M 4 4 8 6 (.L 0 11 1 15221140888443904852688591030794399205296256) (.M 4 4 10 6 (.L 0 11 1 15221140888443907289883043373886815412947072) (.L 3 4 0 15221140888448898664121442022650488951947524))))
    (.B 4 5 (.M 4 4 8 6 (.L 4 5 1 13097249549187402642712921219082485207400576) (.M 4 4 10 6 (.L 4 5 1 13097249549187402643232381532198146180907136) (.L 4 5 0 15210249193595979688933156503233609663271172)))))
    (.T 3 11 (.B 4 11 (.L 3 4 1 12743185747055362993008497988403568349020288)) (.B 4 3 (.L 3 4 1 12743196547032828745449965331835933126819968))))
    (.T 1 3
    (.T 3 11 (.B 4 11 (.L 3 6 2 12378324747957329554664704026450578425537030)) (.B 4 3 (.L 3 6 2 12378324747957329554664713393937803356168710)))
    (.T 1 11
    (.B 4 11 (.M 2 0 4 4 (.L 1 4 1 12743280290374256665518898262864742602511616) (.M 2 0 6 4 (.L 1 6 0 15221140888447313520443506676659951175213249) (.L 1 6 0 15221140888447313520443506676703794201370817))))
    (.B 4 1 (.M 2 0 4 4 (.L 1 4 1 12743280290374739462134219561171953260958976) (.M 2 0 6 4 (.L 1 6 0 15210249187104499144270775546989604458205249) (.L 1 6 0 15210249187104499144270775726570639599603777))))))))
    (.T 0 6
    (.T 3 5
    (.T 1 5
    (.T 5 11 (.B 6 11 (.L 5 6 2 13086368678044438801189775130570324621418886)) (.B 6 5 (.L 5 6 2 13086368678044438801237736665161969455620486)))
    (.T 1 11
    (.B 6 11 (.L 0 5 1 13086368678044440137734023603028616109712768))
    (.B 6 1 (.M 1 1 3 5 (.L 0 6 2 11272901278343407136755235110917488198574470) (.L 0 6 2 11272901506479950358331714951055383015219590)))))
    (.T 1 3
    (.T 3 11 (.B 6 11 (.L 3 6 2 12378324727512659416555644790274476145140102)) (.B 6 3 (.L 3 6 2 12378324727512659416594014017947792012501382)))
    (.T 1 11
    (.B 6 11 (.L 0 6 2 11272901278333264674344270867315398329524614))
    (.B 6 1 (.M 1 1 5 3 (.L 0 6 2 11272901278343407136755235110917488198574470) (.L 0 6 2 11272901506479950358331714951055383015219590))))))
    (.T 3 5
    (.T 1 5
    (.T 5 11 (.B 0 11 (.L 5 6 2 13086368678044438997995136174488825767682566)) (.B 0 5 (.L 5 6 2 13086368678044438997995147883847856930972166)))
    (.T 1 11
    (.B 0 11 (.L 0 5 1 13086368678044440137734023603028616109621248))
    (.B 0 1 (.M 1 1 3 5 (.L 0 6 2 11327349344292490122444103818901247417147910) (.L 0 6 2 11327349344348187520691559014174718582874630)))))
    (.T 1 3
    (.T 3 11 (.B 0 11 (.L 3 6 2 12378324730758017046791017977842033062601222)) (.B 0 3 (.L 3 6 2 12378324730758017046791027345329257993232902)))
    (.T 1 11
    (.B 0 11 (.L 0 6 2 11327349344292487646256991767083961750675974))
    (.B 0 1 (.M 1 1 5 3 (.L 0 6 2 11327349344292490122444103818901247417147910) (.L 0 6 2 11327349344348187520691559014174718582874630))))))))
    (.T 5 7
    (.T 1 7
    (.T 3 7
    (.T 0 4
    (.T 4 6
    (.B 6 7 (.M 2 0 6 4 (.L 6 7 0 15210249167949029978006610373260625122718086) (.L 6 7 0 15210249167949029983139822740136149898785158)))
    (.B 4 7 (.M 2 0 4 4 (.L 6 7 0 15210249167949029978006465105719013285327303) (.M 2 0 6 4 (.L 6 7 0 15210249167949029978006610373828593748046279) (.L 6 7 0 15210249167949029983139822740707897172586951)))))
    (.T 0 6 (.B 6 7 (.L 6 7 0 15210249167949029983139820434293140685091206)) (.B 0 7 (.L 6 7 0 15210249167949029983141076001849251880567239))))
    (.T 0 6
    (.T 4 6
    (.B 6 3 (.M 3 3 5 7 (.M 2 0 4 6 (.L 6 7 0 15210249167949029978006537739768784847135110) (.L 6 7 0 15210249167949029983139750106644309623202182)) (.L 3 6 0 15210249173142594453579510108760262063698115)))
    (.B 4 3 (.M 2 0 4 6 (.L 3 4 0 15210249173142594801761141969435029788442819) (.L 3 4 0 15210249173142594801761141969347893491941571))))
    (.T 0 4 (.B 4 3 (.L 3 4 0 15210249173142594801761141969347891344457923)) (.B 0 3 (.L 2 3 0 15210249173142594801836699833152972857082051)))))
    (.T 0 6
    (.T 4 6
    (.T 1 3
    (.B 6 3 (.L 6 7 0 15210249167949029978006390147516542113309062))
    (.B 6 1 (.M 2 0 6 6 (.L 6 7 0 15210249167949029978006610355519592694047110) (.L 1 4 0 15210249173142594801751622293193651712168001))))
    (.T 1 3 (.B 4 3 (.L 6 7 0 15210249167949029978006465087981759502775302)) (.B 4 1 (.L 1 4 0 15210249173142594801751622293184993058099265))))
    (.T 0 4
    (.T 1 3
    (.B 4 3 (.M 2 0 4 4 (.L 2 4 0 15210249173142594801751622260533897944379587) (.L 2 4 0 15210249173142594801751622260455557740900547)))
    (.B 4 1 (.L 1 4 0 15210249173142594801751622257068235108913217)))
    (.T 1 3
    (.B 0 3 (.M 1 7 9 11 (.L 0 3 1 12389300207862890161167338217531520568000512) (.L 0 3 1 12389300207862897550121947702145036372148224)))
    (.B 0 1 (.L 1 3 0 15210249173142594801751622260446759463161921))))))
    (.T 4 6
    (.T 0 6
    (.T 1 3
    (.T 3 5 (.B 6 5 (.L 5 6 0 15210249173142594491977296857859640427831621)) (.B 6 3 (.L 5 6 0 15210249173142594491977296858427059465118086)))
    (.T 1 5
    (.B 6 5 (.L 5 6 0 15210249173142594491977294552016631214137669))
    (.B 6 1 (.M 2 0 6 6 (.L 5 6 0 15210249173142594491978550119568413116359046) (.L 0 5 0 15210249173142594801444654636089350686511169)))))
    (.T 1 3
    (.T 3 5 (.B 0 5 (.L 5 6 0 15210249173142594491977296857859640598225221)) (.B 0 3 (.L 0 3 0 15210249173142594801539115783014767307259904)))
    (.T 1 5 (.B 0 5 (.L 5 6 0 15210249173142594491977294552016631384531269)) (.B 0 1 (.L 0 5 0 15210249173142594801444654239724134098800640)))))
    (.T 0 4
    (.T 1 5
    (.T 3 5 (.B 4 5 (.L 4 5 0 15210249173142594801463487288558351153385732)) (.B 4 3 (.L 3 4 0 15210249173142594801539045458810514023923907)))
    (.T 1 3 (.B 4 3 (.L 3 4 0 15210249173142594801539042828708331639554243)) (.B 4 1 (.L 1 4 0 15210249173142594801539043131284310842937409))))
    (.T 1 5
    (.T 3 5 (.B 0 5 (.L 4 5 0 15210249173142594801463487595093398145532229)) (.B 0 3 (.L 2 3 0 15210249173142594801539063905633754922680515)))
    (.T 1 3 (.B 0 3 (.L 3 4 0 15210249173142594801539042828708331844026563)) (.B 0 1 (.L 0 5 0 15210249173142594182416342885761074466131968))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem branch27_ok : Can true 196159429276505700037123856149686289554681906369715634181 :=
  verify_sound (t := branch27) (by decide +kernel)

theorem branch13_ok : Can true 196159429276505787149409767627523332526910984955126480901 :=
  split_tournament 6 8 _ (by decide +kernel) branch26_ok branch27_ok

theorem branch6_ok : Can true 196160925854182413993997927071153619394041416841045344261 :=
  split_tournament 6 10 _ (by decide +kernel) branch12_ok branch13_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
def branch56 : Plan :=
  (.T 4 10
    (.T 1 5
    (.T 3 5
    (.T 7 9
    (.T 5 9 (.B 10 9 (.L 5 9 1 14513180723415546489070908924686347940135040)) (.B 10 5 (.L 5 10 1 14867074385013322491073605961803033356533888)))
    (.T 5 7
    (.B 10 7 (.M 4 10 6 10 (.L 7 10 1 14867160781586276801593864948372880720134272) (.L 7 10 1 14867160781586276805519552295265653211791488)))
    (.B 10 5 (.M 5 7 11 9 (.L 5 10 1 14867074381762984647643693920460474770522240) (.L 5 10 1 14867160785472734218463297379424807410466944)))))
    (.T 3 7
    (.T 7 9 (.B 10 9 (.L 7 9 1 14513180720165193787041413984257930353967232)) (.B 10 7 (.L 7 10 1 14867160781586276801595265765733901571981440)))
    (.T 3 9
    (.B 10 9 (.L 7 9 1 14513164748264549559774639101639375631417472))
    (.B 10 3 (.M 3 3 11 9 (.M 2 0 10 4 (.L 10 11 0 15121670411159755763436656223134743167279754) (.L 5 10 1 14867160805926755291652034355143691553734784)) (.L 2 3 1 12389292064358729915353197187591530792091776))))))
    (.T 1 7
    (.T 3 7
    (.T 7 9 (.B 10 9 (.L 7 9 1 14513180720165193787041413984266589008035968)) (.B 10 7 (.L 7 10 1 14867160781586276801595265765742560226050176)))
    (.T 3 9
    (.B 10 9 (.L 7 9 1 14513164748264549559774639101648034285486208))
    (.B 10 3 (.M 3 3 11 9 (.M 11 3 11 9 (.L 3 11 1 15221057126635503959962080144808445828137088) (.L 0 11 1 15221057126635503959999748404644612410292352)) (.L 2 3 1 12389292064358729915353197187599089934532736)))))
    (.T 1 3
    (.T 3 9 (.B 10 9 (.L 3 9 2 12378324748611528873452255379610568258789961)) (.B 10 3 (.L 3 9 2 12389300207862739056608205890052400633389706)))
    (.T 1 9
    (.B 10 9 (.L 3 9 2 12378324749260725696497332311874879783215689))
    (.B 10 1 (.M 0 4 10 10 (.M 2 0 10 10 (.L 1 10 1 14867160805932540785800914229140896199480960) (.L 0 1 1 11681248220604660303066864026238944321279104)) (.L 0 9 0 15210133520579013876412178129670951603540033)))))))
    (.T 3 9
    (.T 1 9
    (.T 5 9
    (.T 7 9
    (.B 4 9 (.L 4 9 1 14513180720165208645736894588341960076951680))
    (.B 4 7
    (.M 4 4 6 10
    (.M 5 9 7 7
    (.L 4 7 1 13805220537933165599472573129640167429111936)
    (.M 1 9 5 7
    (.M 3 9 5 7 (.M 10 4 10 6 (.L 7 9 1 14502275712523079528644976148317549993394304) (.L 5 10 1 14867160785482086449866296450511320793481344)) (.L 5 9 1 14502289025967747045276644663906613404369024))
    (.L 5 9 1 14502289025967747045276644663994436895637632)))
    (.M 5 9 7 7 (.L 0 4 2 11250097019147089040100826156561514309894404) (.L 0 4 2 11250097019147089040100826156570172963963140)))))
    (.T 5 7
    (.B 4 7 (.M 4 4 6 10 (.L 4 7 1 13805220537933166818069799313852749484916864) (.M 9 5 7 7 (.L 0 4 2 11250097019147089040100826156561514309894404) (.L 0 4 2 11250097019147089040100826156570172963963140))))
    (.B 4 5 (.L 0 4 2 11250097019147089040100826174303096496476420))))
    (.T 1 7
    (.T 5 7
    (.B 4 7 (.M 4 4 6 10 (.L 4 7 1 13805220537933154438362429561937368345215104) (.L 4 7 0 15210165425941093736788310333750764834930948)))
    (.B 4 5 (.M 0 4 6 10 (.M 9 1 5 7 (.L 2 5 1 13097176628935564505367019388131782342213760) (.L 2 5 1 13097176628935564505367019388139204045701248)) (.L 4 7 0 15210165425941093736788310333790278533796100))))
    (.T 1 5
    (.B 4 5 (.L 4 5 0 15210165431787577578242178480968134217191684))
    (.B 4 1 (.M 1 1 3 9 (.L 3 4 0 15210165431788845228842407016900348585459972) (.L 1 4 0 15210165431788845189552170283784647645859905))))))
    (.T 3 7
    (.T 1 7
    (.T 5 7
    (.B 4 7 (.M 4 4 6 10 (.L 4 7 1 13805220537933154438362429561928709691146368) (.L 4 7 0 15210165425941091299593857990658348627280132)))
    (.B 4 5 (.M 0 4 6 10 (.L 3 5 1 13097176628935564505367019352101748372668544) (.L 4 7 0 15210165425941091299593857990697862326145284))))
    (.T 1 5
    (.B 4 5 (.L 4 5 0 15210165431787577577647160304126558920265988))
    (.B 4 1 (.M 1 1 3 7 (.L 3 4 0 15210165431788845228247388840058773288534276) (.M 1 1 9 3 (.L 3 4 0 15210165431788845228842407016900348585459972) (.L 1 4 0 15210165431788845189552170283784647645859905))))))
    (.T 1 5
    (.T 3 5 (.B 4 5 (.L 4 5 0 15210165431787577577647015036016978457547012)) (.B 4 3 (.L 3 4 0 15210165431788845228247243571944723707871427)))
    (.T 1 3
    (.B 4 3 (.L 3 4 0 15210165431788845228247240941842541323501763))
    (.B 4 1 (.M 2 0 4 4 (.L 4 5 0 15210165431787577577645759486761208744263940) (.L 1 3 0 15210165431788845537807808932955026786881601))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem branch56_ok : Can true 1496634766883002635057984156285211901367692784959508 :=
  verify_sound (t := branch56) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
def branch57 : Plan :=
  (.T 0 10
    (.T 3 7
    (.T 1 7
    (.T 5 7
    (.T 7 9
    (.B 10 9 (.M 0 10 6 10 (.L 7 9 1 14513180720165193787040013184638492745924736) (.L 5 10 1 14867077044118351168425412483344148766654592)))
    (.B 10 7 (.M 0 10 6 10 (.L 7 10 1 14867160781586276801593864966114463963938944) (.L 7 10 1 14867160781586276805520510966758861259669632))))
    (.T 5 9
    (.B 10 9 (.L 9 10 0 15123031872929444652086772200960333477093961))
    (.B 10 5 (.M 1 7 5 5 (.M 3 7 5 5 (.L 5 10 1 14867160805926755330347107801812891067220096) (.L 5 10 1 14867160805926755330347253069922471529939072)) (.L 5 10 1 14867160805926755330347253105388318595481728)))))
    (.T 1 5
    (.T 5 9
    (.B 10 9 (.L 9 10 0 15123031872929444613391553666373870919656009))
    (.B 10 5 (.M 7 1 5 5 (.M 3 7 5 5 (.L 5 10 1 14867160805926755330347107801812891067220096) (.L 5 10 1 14867160805926755330347253069922471529939072)) (.L 5 10 1 14867160805926755330347253105388318595481728))))
    (.T 1 9
    (.B 10 9 (.M 9 1 3 7 (.L 9 10 0 15123031872929286157066525137698683831755337) (.L 9 10 0 15123031872929288594260977480791100039406153)))
    (.B 10 1
    (.M 1 1 11 9
    (.M 9 1 3 7 (.L 4 10 1 14867160805926755291652179802838659016687744) (.L 4 10 1 14867160805926755292247197979680234313613440))
    (.M 9 1 3 7 (.L 0 1 1 11681334724595000541973608890879367820870784) (.L 0 1 1 11681334724595000541973608926345214886413440)))))))
    (.T 1 5
    (.T 3 5
    (.T 5 9
    (.B 10 9 (.L 9 10 0 15123031872929444612796535489532295622730313))
    (.B 10 5 (.M 7 3 5 5 (.L 5 10 1 14867160805926755330347107801812891067220096) (.L 5 10 1 14867160805926755330347253069922471529939072))))
    (.T 3 9
    (.B 10 9 (.L 9 10 0 15123031872929286156471506960857108534829641))
    (.B 10 3
    (.M 4 0 10 10
    (.M 1 5 3 3 (.L 3 10 1 14867160805932539412347701047749196063965312) (.L 3 10 1 14867160805932539412347701047757854718034048))
    (.M 1 5 3 3 (.L 0 3 1 12389300207857898786631430511316846763128064) (.L 0 9 0 15210133520579013876411662738283886623330432))))))
    (.T 3 9
    (.T 1 9
    (.B 10 9 (.M 1 9 7 3 (.L 9 10 0 15123031872929286157066525137698683831755337) (.L 9 10 0 15123031872929288594260977480791100039406153)))
    (.B 10 1
    (.M 1 1 11 9
    (.M 1 9 7 3 (.L 4 10 1 14867160805926755291652179802838659016687744) (.L 4 10 1 14867160805926755292247197979680234313613440))
    (.M 1 9 7 3 (.L 0 1 1 11681334724595000541973608890879367820870784) (.L 0 1 1 11681334724595000541973608926345214886413440)))))
    (.T 1 3
    (.B 10 3
    (.M 4 0 10 10
    (.M 5 1 3 3 (.L 3 10 1 14867160805932539412347701047749196063965312) (.L 3 10 1 14867160805932539412347701047757854718034048))
    (.M 5 1 3 3 (.L 0 3 1 12389300207857898786631430511316846763128064) (.L 0 9 0 15210133520579013876411662738283886623330432))))
    (.B 10 1
    (.M 4 0 10 10
    (.M 1 1 7 3
    (.L 3 10 1 14867160805932539412347701083223701783576704)
    (.M 1 3 11 9 (.M 1 1 9 11 (.L 2 10 1 14867160805932539567203688057594679503880320) (.L 0 1 1 11681334724595000541973683866814762525725824)) (.L 0 1 1 11681334724595000541973683866805964284695680)))
    (.M 0 4 0 10 (.L 0 1 1 11681248220604660303066791356709508783538176) (.L 1 3 0 15210165431788845537807808932868027929333825))))))))
    (.T 3 7
    (.T 1 7
    (.T 5 7
    (.T 7 9
    (.B 0 9 (.M 0 0 6 10 (.M 10 0 10 6 (.L 7 9 1 14513180720165193787040013184638492745924736) (.L 5 10 1 14867077044118351168425412483344148766654592)) (.L 5 9 1 14513164748330404240627008179072991832309760)))
    (.B 0 7 (.M 4 0 10 0 (.M 2 0 10 0 (.L 0 7 1 13794328863531335774094817283467584986771456) (.L 2 7 1 13794328840480374781543827660776722804506624)) (.L 4 7 1 13794231765252583021815683422832272263872512))))
    (.T 5 9
    (.B 0 9 (.L 9 10 0 15123031872929444652086772200960333579330121))
    (.B 0 5 (.M 1 7 5 5 (.M 3 7 5 5 (.L 0 0 1 11294260748501961548269312635486931379552256) (.L 0 0 1 11294260748501961548269457903596511842271232)) (.L 0 0 1 11294260748501961548269457939062358907813888)))))
    (.T 1 5
    (.T 5 9
    (.B 0 9 (.L 9 10 0 15123031872929444613391553666373871021892169))
    (.B 0 5 (.M 7 1 5 5 (.M 3 7 5 5 (.L 0 0 1 11294260748501961548269312635486931379552256) (.L 0 0 1 11294260748501961548269457903596511842271232)) (.L 0 0 1 11294260748501961548269457939062358907813888))))
    (.T 1 9
    (.B 0 9 (.M 9 1 3 7 (.L 9 10 0 15123031872929286157066525137698683933991497) (.L 9 10 0 15123031872929288594260977480791100141642313)))
    (.B 0 1 (.M 9 1 3 7 (.L 0 1 1 11681248220604660302759689960807443003342848) (.L 0 1 1 11681248220604660302759835228917023466061824))))))
    (.T 5 9
    (.T 3 9
    (.T 1 9
    (.B 0 9 (.M 1 9 7 3 (.L 9 10 0 15123031872929447089281224544052749786980937) (.L 9 10 0 15123031872929447089876242720894325083906633)))
    (.B 0 1 (.M 1 9 7 3 (.L 0 1 1 11681248220604660302769282268297518016626688) (.L 0 1 1 11681248220604660302769282303763365082169344))))
    (.T 1 3
    (.B 0 3 (.L 0 3 1 12389300207857898786631430493583923230015488))
    (.B 0 1 (.M 2 0 4 0 (.L 0 9 0 15210133520579012657814436566733209605509120) (.L 0 1 1 11681248220604660302769282268284391808040960)))))
    (.T 3 5
    (.T 1 5
    (.B 0 5 (.M 7 3 5 5 (.L 0 0 1 11294260748501961548269312635486931379552256) (.L 0 0 1 11294260748501961548269457903596511842271232)))
    (.B 0 1 (.L 0 1 1 11681248220604660302769134658307335228227584)))
    (.T 1 3
    (.B 0 3 (.L 0 3 1 12389300207857898786631430493575124989509632))
    (.B 0 1 (.M 2 0 4 0 (.L 0 7 0 15210165424647059925062652462386517803012096) (.L 0 1 1 11681248220604660302769134658303005112664064))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem branch57_ok : Can true 1496634766883002635057984156284916753462513432133653 :=
  verify_sound (t := branch57) (by decide +kernel)

theorem branch28_ok : Can true 1496634766883002635057984156285211901367692784959493 :=
  split_tournament 0 4 _ (by decide +kernel) branch56_ok branch57_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
def branch29 : Plan :=
  (.T 5 9
    (.T 1 7
    (.T 3 9
    (.T 0 4
    (.T 4 6
    (.T 7 9
    (.B 6 9
    (.M 1 7 9 9
    (.M 6 6 8 10 (.M 4 6 8 10 (.L 4 9 1 14502205266755492144160217996833163341463680) (.L 4 9 1 14502205266746143220983534804997125155324032)) (.L 4 9 1 14502205225856805460021767230319466562715776))
    (.L 4 6 1 13451240473265317049681034891506563312255104)))
    (.B 6 7 (.L 4 7 1 13805136796569432368369806361341575723745408)))
    (.T 7 9
    (.B 4 9
    (.M 1 7 9 9
    (.L 4 9 1 14513180723415546489071769184360752147857536)
    (.M 4 4 10 6
    (.M 1 7 5 9 (.L 5 9 1 14502289025967747045276644663994436895637632) (.M 2 0 6 4 (.L 1 7 2 11626881568551801508711924485690604934169159) (.L 1 7 2 11626881568602349076396025133075285974483527)))
    (.M 7 1 5 9 (.L 0 4 2 11250097019147089040100826156570172963963140) (.L 4 7 1 13794245060823442314919364082116981972533376)))))
    (.B 4 7
    (.M 2 0 4 4
    (.M 3 9 7 7 (.L 4 7 2 12743280287128760269049925444162798083142087) (.M 4 6 8 10 (.L 4 9 2 12743280310828918122429437570357333469729481) (.L 4 9 2 12743280310828918122429437570349224571474633)))
    (.M 1 7 3 9 (.L 3 6 2 12378324768401998435702972470429843384988103) (.L 4 7 2 12732304833719043767473888736192482146283975))))))
    (.T 0 6
    (.T 7 9
    (.B 6 9 (.M 1 7 9 9 (.L 6 9 1 14513164748330403018113911553898655666667648) (.L 4 6 1 13451227159840945931125610156868243135922304)))
    (.B 6 7 (.L 6 7 1 13805136793268377339915734141593088764674176)))
    (.T 7 9 (.B 0 9 (.L 7 9 1 14513078327356108926386052677564162535587840)) (.B 0 7 (.L 0 7 2 11327346685197445413243379161078892096418247)))))
    (.T 3 7
    (.T 0 4
    (.T 4 6
    (.B 6 7 (.L 4 7 1 13805136796569432368369806355703280096510080))
    (.B 4 7
    (.M 4 4 10 6
    (.L 4 7 1 13805134134863093051682996364694650906214528)
    (.M 7 3 5 9
    (.M 9 5 7 7 (.L 4 7 1 13805220537923816676295889937804127095488640) (.M 1 7 9 5 (.L 0 4 2 11250097019147089040100826156570172963963140) (.L 4 7 1 13794245060823442314919364082116981972533376)))
    (.L 4 7 0 15210165425941091299593857990658348627280132)))))
    (.T 0 6 (.B 6 7 (.L 6 7 0 15210165426590289344872678490809152499904902)) (.B 0 7 (.L 6 7 0 15210165426590289344873934058365263695380935))))
    (.T 0 6
    (.T 4 6
    (.B 6 3 (.M 3 3 5 9 (.L 3 6 1 13451240455416796598467637552479113762570368) (.L 3 6 0 15210165431782425271192659064107173879754947)))
    (.B 4 3 (.M 2 0 4 6 (.L 3 4 0 15210165431783853854008990204605972878475459) (.L 3 4 0 15210165431783853854008990204518836581974211))))
    (.T 0 4 (.B 4 3 (.L 3 4 0 15210165431783853854008990204518834434490563)) (.B 0 3 (.L 2 3 0 15210165431783854163569557889668984671895747))))))
    (.T 1 9
    (.T 3 9
    (.T 0 4
    (.T 4 6
    (.B 6 9
    (.M 7 1 9 9
    (.M 6 6 8 10 (.M 4 6 8 10 (.L 4 9 1 14502205266755492144160217996833163341463680) (.L 4 9 1 14502205266746143220983534804997125155324032)) (.L 4 9 1 14502205225856805460021767230319466562715776))
    (.L 4 6 1 13451240473265317049681034891506563312255104)))
    (.B 4 9
    (.M 7 1 9 9
    (.L 4 9 1 14513180723415546489071769184360752147857536)
    (.M 4 4 10 6
    (.M 1 7 5 9 (.L 5 9 1 14502289025967747045276644663994436895637632) (.M 2 0 6 4 (.L 1 7 2 11626881568551801508711924485690604934169159) (.L 1 7 2 11626881568602349076396025133075285974483527)))
    (.M 7 1 5 9 (.L 0 4 2 11250097019147089040100826156570172963963140) (.L 4 7 1 13794245060823442314919364082116981972533376))))))
    (.T 0 6
    (.B 6 9 (.M 7 1 9 9 (.L 6 9 1 14513164748330403018113911553898655666667648) (.L 4 6 1 13451227159840945931125610156868243135922304)))
    (.B 0 9 (.L 7 9 1 14513078078119282521933343130056984386600960))))
    (.T 0 6
    (.T 4 6
    (.B 6 3 (.M 3 3 5 9 (.L 2 6 1 13451240455416806502294907986121930829201536) (.L 2 6 1 13451240455407457579118224794285892643061888)))
    (.B 4 3 (.M 2 0 4 6 (.L 3 4 0 15210165431783853854604008381447548175401155) (.L 3 4 0 15210165431783853854604008381360411878899907))))
    (.T 0 4 (.B 4 3 (.L 2 4 1 12743196546383790419535958389482033895178368)) (.B 0 3 (.L 2 3 0 15210165431783854164089018202784645645402307)))))
    (.T 0 6
    (.T 4 6
    (.T 1 3
    (.B 6 3 (.M 6 6 8 10 (.M 4 6 8 10 (.L 3 9 2 12389300207862897551628235035668555865821897) (.L 3 9 2 12389300207862897551628235035660446967567049)) (.L 3 9 2 12389300207862897551628235000194599902024393)))
    (.B 6 1
    (.M 2 0 6 6
    (.M 1 1 5 9 (.M 3 1 9 5 (.L 1 6 1 13451240475862111686373911038617909326517632) (.L 1 6 1 13451240475862109365236337378529893890659712)) (.L 1 6 0 15210165431782266769177837660030374171643969))
    (.L 1 4 0 15210165431783853815313844300696461211603009))))
    (.T 1 3
    (.B 4 3 (.M 4 6 8 10 (.L 4 9 2 12743196549015996349791310788751017559495369) (.L 4 9 2 12743196549015996349791310788742908661240521)))
    (.B 4 1 (.L 1 4 0 15210165431783853815313844300687802557534273))))
    (.T 0 4
    (.T 1 3 (.B 4 3 (.L 4 9 2 12743196549015996349791310932866205635351241)) (.B 4 1 (.L 1 4 0 15210165431783853815313844264571044608348225)))
    (.T 1 3
    (.B 0 3 (.M 3 1 5 9 (.L 2 5 0 15210165431783853815313843943690395826008259) (.L 3 6 0 15210165431782266770137375212549448297361603)))
    (.B 0 1 (.L 1 3 0 15210165431783853815313844267949568962596929)))))))
    (.T 5 7
    (.T 1 7
    (.T 3 7
    (.T 0 4
    (.T 4 6
    (.B 6 7 (.M 2 0 6 4 (.L 6 7 0 15210165426590286902545016086684220729880966) (.L 6 7 0 15210165426590286907678228453559745505948038)))
    (.B 4 7 (.M 2 0 4 4 (.L 4 7 2 12743280310828757187192346330369064545321415) (.M 2 0 6 4 (.L 6 7 0 15210165426590286902545016087252189355209159) (.L 6 7 0 15210165426590286907678228454131492779749831)))))
    (.T 0 6 (.B 6 7 (.L 5 6 1 13451227159840945930521001943485501020307584)) (.B 0 7 (.L 5 6 1 13385806337875371820799827075159259408236544))))
    (.T 0 6
    (.T 4 6
    (.B 6 3
    (.M 3 3 5 7
    (.M 2 0 4 6 (.L 6 7 0 15210165426590286902544943453192380454297990) (.L 6 7 0 15210165426590286907678155820067905230365062))
    (.M 3 3 9 5 (.L 3 6 1 13451240455416796598467637552479113762570368) (.L 3 6 0 15210165431782425271192659064107173879754947))))
    (.B 4 3 (.M 2 0 4 6 (.L 3 4 0 15210165431783851726299547682858625395605699) (.L 3 4 0 15210165431783851726299547682771489099104451))))
    (.T 0 4 (.B 4 3 (.L 3 4 0 15210165431783851726299547682771486951620803)) (.B 0 3 (.L 2 3 0 15210165431783851726375105546576568464244931)))))
    (.T 0 6
    (.T 4 6
    (.T 1 3
    (.B 6 3 (.L 6 7 0 15210165426590286902544795860940137720471942))
    (.B 6 1 (.M 2 0 6 6 (.L 6 7 0 15210165426590286902545016068943188301209990) (.L 1 4 0 15210165431783851726290028006617247319330881))))
    (.T 1 3 (.B 4 3 (.L 4 7 2 12743196549015996310798065467950604674175624)) (.B 4 1 (.L 1 4 0 15210165431783851726290028006608588665262145))))
    (.T 0 4
    (.T 1 3
    (.B 4 3 (.M 2 0 4 4 (.L 2 4 0 15210165431783851726290027973957493551542467) (.L 2 4 0 15210165431783851726290027973879153348063427)))
    (.B 4 1 (.L 1 4 0 15210165431783851726290027970491830716076097)))
    (.T 1 3
    (.B 0 3 (.M 7 1 3 3 (.L 0 3 0 15210165431783851726375030570503926750642176) (.L 0 1 0 15210165431783851726375123993320660180402176)))
    (.B 0 1 (.L 1 3 0 15210165431783851726290027973870355070324801))))))
    (.T 4 6
    (.T 0 6
    (.T 1 3
    (.T 3 5 (.B 6 5 (.L 5 6 0 15210165431782583765915474341881739331789125)) (.B 6 3 (.L 5 6 0 15210165431782583765915474342449158369075590)))
    (.T 1 5
    (.B 6 5 (.L 5 6 0 15210165431782583765915472036038730118095173))
    (.B 6 1 (.M 2 0 6 6 (.L 5 6 0 15210165431782583765916727603590512020316550) (.L 0 5 0 15210165431783851725983060349512946293674049)))))
    (.T 1 3
    (.T 3 5 (.B 0 5 (.L 5 6 0 15210165431782583765915474341881739502182725)) (.B 0 3 (.L 0 3 0 15210165431783851726077521496438362914422784)))
    (.T 1 5 (.B 0 5 (.L 5 6 0 15210165431782583765915472036038730288488773)) (.B 0 1 (.L 0 5 0 15210165431783851725983059953147729705963520)))))
    (.T 0 4
    (.T 1 5
    (.T 3 5 (.B 4 5 (.L 4 5 0 15210165431783851726001893001981946760548612)) (.B 4 3 (.L 3 4 0 15210165431783851726077451172234109631086787)))
    (.T 1 3 (.B 4 3 (.L 3 4 0 15210165431783851726077448542131927246717123)) (.B 4 1 (.L 1 4 0 15210165431783851726077448844707906450100289))))
    (.T 1 5
    (.T 3 5 (.B 0 5 (.L 4 5 0 15210165431783851726001893308516993752695109)) (.B 0 3 (.L 2 3 0 15210165431783851726077469619057350529843395)))
    (.T 1 3 (.B 0 3 (.L 3 4 0 15210165431783851726077448542131927451189443)) (.B 0 1 (.L 0 5 0 15210165431781315805754292140381676666884096))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem branch29_ok : Can true 57090256158046822481489984651006846004673773573 :=
  verify_sound (t := branch29) (by decide +kernel)

theorem branch14_ok : Can true 1496634766883002634981925120271518137277890592636933 :=
  split_tournament 6 10 _ (by decide +kernel) branch28_ok branch29_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
def branch60 : Plan :=
  (.T 0 4
    (.T 4 8
    (.T 6 8
    (.T 1 5
    (.T 5 9
    (.B 8 9 (.L 5 8 1 14159200637648837165531248574509784973181056))
    (.B 8 5 (.M 2 0 8 4 (.L 5 8 2 13097260393345752588889067177998744835097096) (.L 5 8 2 13097260393345750267751493517910729399239176))))
    (.T 1 9
    (.B 8 9 (.L 8 9 0 15210144138411545862006729347641948470809096))
    (.B 8 1
    (.M 1 1 7 9
    (.M 7 1 3 5 (.L 8 9 0 15210144138411545862611194581596943044350472) (.L 8 9 0 15210144138411545862611339849706523507069448))
    (.M 7 1 3 5 (.L 0 1 1 11681331961968392314977241142565664296273024) (.L 0 1 1 11681331961968392314977241142574322950341760))))))
    (.T 1 5
    (.T 5 9
    (.B 6 9 (.M 4 8 6 6 (.L 6 9 1 14513180720165210734972406509956616795717760) (.L 6 8 1 14148295630016862023126652324635346616713344)))
    (.B 6 5 (.L 5 6 1 13451156710757169330584294356377321755115648)))
    (.T 1 9
    (.B 6 9 (.M 4 8 6 6 (.L 6 9 2 13451240455417441703083947558470102234731081) (.L 8 9 0 15210144138411545862313685493176155395887689)))
    (.B 6 1 (.M 4 8 6 6 (.L 0 1 1 11681331961968393533574322028269368404608128) (.L 0 1 1 11681331961968393533574467296378948867327104))))))
    (.T 4 6
    (.T 1 5
    (.T 5 9
    (.B 6 9 (.M 8 4 6 6 (.L 6 9 1 14513180720165210734972406509956616795717760) (.L 6 8 1 14148295630016862023126652324635346616713344)))
    (.B 6 5 (.L 5 6 0 15210165411337916104031816762126713566552389)))
    (.T 1 9
    (.B 6 9 (.M 8 4 6 6 (.L 6 9 2 13451240455417441703083947558470102234731081) (.L 8 9 0 15210144138411545862313685493176155395887689)))
    (.B 6 1 (.M 8 4 6 6 (.L 0 1 1 11681331961968393533574322028269368404608128) (.L 0 1 1 11681331961968393533574467296378948867327104)))))
    (.T 5 9
    (.T 1 9
    (.B 4 9 (.M 2 0 4 4 (.M 4 4 10 8 (.L 9 10 0 15123031520177778043676492003257329446589001) (.L 4 9 0 15210138819637642474597963425135834586169604)) (.L 4 9 1 14513180723415546489572340049326167865426048)))
    (.B 4 1 (.M 2 0 4 4 (.M 1 9 3 5 (.L 3 4 0 15210165411339184064193793538713032966816004) (.L 0 4 1 12732304813274527251559954329745588944454912)) (.L 0 1 1 11681331961968393533871976384799735458825344))))
    (.T 1 5
    (.B 4 5 (.L 4 5 0 15210165411339183754633225564844256843288836))
    (.B 4 1 (.M 2 0 4 4 (.L 4 5 0 15210165411339183754633225565402877472555268) (.L 1 2 0 15210165411339184064193812003264748429779009)))))))
    (.T 1 5
    (.T 0 6
    (.T 6 8
    (.T 5 9 (.B 8 9 (.L 5 8 2 13086368678044438802149373820580092031832584)) (.B 8 5 (.L 5 8 2 13097260393345750267137585875137675521458696)))
    (.T 5 9
    (.B 6 9 (.M 2 0 6 6 (.M 4 0 6 6 (.L 6 9 2 13451154054948044557459809193833950555705929) (.L 5 8 2 13086368678053790203624001075768673964954185)) (.L 5 8 2 13086368678044441280447317883932635778814537)))
    (.B 6 5 (.L 5 6 2 13086368678044438801237734359314629857927558))))
    (.T 0 8
    (.T 5 9 (.B 8 9 (.L 5 8 2 13086368678044438843252851687477483971842568)) (.B 8 5 (.L 5 8 2 13097260393345750267147620903913773517537800)))
    (.T 5 9 (.B 0 9 (.L 5 8 2 13086368678044438998005405480288851929633353)) (.B 0 5 (.L 0 5 0 15210165411339183677240706045500639983173632)))))
    (.T 1 9
    (.T 0 8
    (.T 6 8 (.B 8 9 (.L 5 9 2 13086368678044440100545164982245478403707465)) (.B 6 9 (.L 6 9 2 13451154054943526269456486644559197560934985)))
    (.T 0 6
    (.B 6 9 (.L 6 9 2 13451154054943526269456486788674385636790857))
    (.B 0 9 (.M 5 1 9 9 (.M 3 5 9 9 (.L 0 8 2 11272901506535653929019630308590539940598345) (.L 3 5 0 15210165411339184974123197228076370870944067)) (.L 0 5 1 13086368678044440099038877666463679629492224)))))
    (.T 6 8
    (.T 0 8
    (.B 8 1
    (.M 1 1 7 9
    (.M 7 1 3 5 (.L 8 9 0 15210144138411544604723876948427606778216968) (.L 8 9 0 15210144138411544605318895125269182075142664))
    (.M 7 1 3 5
    (.M 1 1 11 9 (.L 0 8 1 14148222484235258125956934163166410330703360) (.L 0 1 1 11681334745069934579939853150116915937543296))
    (.M 1 1 11 9 (.L 0 8 1 14148222525124595886918701737844068923311616) (.L 0 1 1 11681334745069934579939853150125574591612032)))))
    (.B 0 1 (.M 1 1 11 9 (.L 0 5 1 13086368678044440139537967581747567721971712) (.L 0 1 1 11681334745069934580237362202508767768608768))))
    (.T 0 6
    (.B 6 1 (.M 1 1 3 5 (.L 0 6 2 11272901278343407136755232805070148600881542) (.L 0 6 2 11272901506479950358331712645208043417526662)))
    (.B 0 1 (.M 1 1 3 5 (.L 0 6 2 11327349344292490122444103818338296406503942) (.L 0 6 2 11327349344348187520691559013611767572230662))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem branch60_ok : Can true 57090343272326515105775590477587118738192334853 :=
  verify_sound (t := branch60) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
def branch61 : Plan :=
  (.T 1 9
    (.T 3 9
    (.T 0 4
    (.T 4 8
    (.T 6 8
    (.B 8 9 (.M 3 9 11 9 (.M 5 3 9 11 (.L 4 9 1 14513096961602785610250067275195753845227648) (.L 4 9 1 14513096961602785610250067449147289452413056)) (.L 4 9 1 14513096961602785610250041904721406913937536)))
    (.B 6 9
    (.M 4 8 6 6
    (.M 1 9 5 3 (.L 6 9 1 14513180720165210734973364929719041789001856) (.L 6 9 1 14513180720165210734973364929806865280270464))
    (.M 1 9 5 3 (.L 6 9 1 14513180720165210735568383106560617085927552) (.L 6 9 1 14513180720165210735568383106648440577196160)))))
    (.T 4 6
    (.B 6 9
    (.M 8 4 6 6
    (.M 1 9 5 3 (.L 6 9 1 14513180720165210734973364929719041789001856) (.L 6 9 1 14513180720165210734973364929806865280270464))
    (.M 1 9 5 3 (.L 6 9 1 14513180720165210735568383106560617085927552) (.L 6 9 1 14513180720165210735568383106648440577196160))))
    (.B 4 9
    (.M 5 3 9 9
    (.L 4 9 1 14513180723415546489572340031544934540509312)
    (.M 1 9 3 5 (.M 3 5 3 9 (.L 3 4 2 12378324726797622578128825779855035257602308) (.L 3 4 0 15210165411339184064193793232182315267932355)) (.L 0 4 2 11262009541947755897623466648804513296171268))))))
    (.T 6 8
    (.T 0 8
    (.B 8 9 (.M 5 3 9 9 (.L 4 8 1 14159200637648849545536127414370708097073280) (.M 3 5 11 9 (.L 4 8 1 14159200637648849545536249624050196422852736) (.L 4 8 1 14159200637648849548454672110463637164916864))))
    (.B 0 9 (.M 5 3 9 9 (.L 4 8 1 14148295630067570523110380376680450063073280) (.M 3 5 11 9 (.L 4 8 1 14148295630067570523610951223864632455725056) (.L 4 8 1 14148295630067582477469455573317911950393344)))))
    (.T 0 6
    (.B 6 9
    (.M 5 3 9 9
    (.L 6 9 1 14513180720165210734972406852036538047398016)
    (.M 1 9 3 5 (.L 3 6 2 12378324727512659417151250957079070550024582) (.M 1 3 5 9 (.L 0 6 2 11272901506479952680035970283240416279028102) (.L 0 6 2 11272901506479950358898396623152400843170182)))))
    (.B 0 9
    (.M 5 3 7 9
    (.L 6 9 1 14513180720165210735269913633967732777549824)
    (.M 5 3 9 9 (.L 6 9 1 14513164748333969503717323492760453391056896) (.M 1 9 5 3 (.L 5 8 0 15210165405496400136499368482401571636797893) (.L 5 8 0 15210165405496424856614527962338936028684741))))))))
    (.T 0 8
    (.T 6 8
    (.T 4 8
    (.B 8 3 (.M 3 3 7 9 (.M 5 3 9 7 (.L 2 8 1 14159200640894829842648668357365501056254080) (.L 2 8 1 14159200640894827560196720924945619210993792)) (.L 2 8 1 14159200640894827559639481679967001075777664)))
    (.B 4 3
    (.M 2 0 4 8
    (.M 0 8 4 4 (.L 3 8 0 15210165404847229105234879981123312936829123) (.L 3 6 0 15210165411337758828205348924380252942381251))
    (.M 0 2 4 4 (.L 3 6 0 15210165411337758828205348546359359219712195) (.M 2 0 6 8 (.L 3 6 0 15210165411337758828205348528626435687198915) (.L 3 6 0 15210165411337758828203736744362995315126467))))))
    (.T 4 6
    (.B 6 3 (.M 2 0 6 8 (.L 3 6 0 15210165411337758828205348528573785830600899) (.L 3 6 0 15210165411337758828203736744310345458528451)))
    (.B 4 3
    (.M 2 0 6 8
    (.M 2 6 4 4 (.L 3 6 0 15210165411337758828205348546359348482293955) (.L 3 6 0 15210165411337758828205348528626424949780675))
    (.M 2 6 4 4 (.M 0 2 4 4 (.L 3 6 0 15210165411337758828203797848630982693896387) (.L 3 6 0 15210165411337758828203736743791238531264707)) (.L 3 6 0 15210165411337758828203736744362984577708227))))))
    (.T 4 6
    (.T 0 6 (.B 6 3 (.L 2 6 1 13451240455407457579118224776552970167255168)) (.B 0 3 (.L 2 6 1 13440264978307084475024551319512885305540608)))
    (.T 0 4
    (.B 4 3 (.M 2 0 4 4 (.L 3 6 0 15210165411337758828203797848630982693896387) (.L 3 6 0 15210165411337758828203736743791238531264707)))
    (.B 0 3 (.L 3 6 0 15210165411337758828203736711140141232828611))))))
    (.T 4 6
    (.T 0 8
    (.T 6 8
    (.T 1 3
    (.B 8 3 (.L 6 9 2 13440264978307727103425492429739104797496009))
    (.B 8 1
    (.M 1 1 5 3
    (.L 6 9 2 13440265019197064864387260004416763390104265)
    (.M 4 6 8 8 (.M 2 0 8 8 (.L 8 9 0 15210144138411545862908701328132797848650248) (.L 1 6 0 15210165411337599114550242025247123146805313)) (.L 1 6 0 15210165411337599114550241989781276081262657)))))
    (.T 1 3
    (.B 6 3 (.L 0 6 1 13451240455407457736009924135284488603264512))
    (.B 6 1 (.M 1 1 5 3 (.L 0 6 1 13451240455417440484486721441821275141006848) (.L 1 6 0 15210165411337599114550096721671695618543681)))))
    (.T 0 6
    (.T 1 3
    (.B 6 3 (.L 0 6 1 13451240455407457736009924135284488603174272))
    (.B 6 1 (.M 1 1 5 3 (.L 0 6 1 13451240455417440484486721441821275140916608) (.L 1 6 0 15210165411337599113992857476693077483327553))))
    (.T 1 3
    (.B 0 3 (.L 0 6 1 13440264978307727103425124683812398830190592))
    (.B 0 1 (.M 2 0 4 6 (.L 0 6 1 13440264998752394765308782299605020022669312) (.M 9 1 5 3 (.L 0 3 0 15210165411339183677243065481112390583193600) (.L 1 4 0 15210165411339184935130469208742582167539777)))))))
    (.T 4 8
    (.T 0 8
    (.T 1 3
    (.B 8 3 (.L 8 9 0 15210144138411384929801476962363707591000584))
    (.B 8 1
    (.M 1 1 5 3
    (.L 8 9 0 15210144138411384929801622230473288053719560)
    (.M 6 4 8 8 (.M 2 0 8 8 (.L 8 9 0 15210144138411545862908701328132797848650248) (.L 1 6 0 15210165411337599114550242025247123146805313)) (.L 1 6 0 15210165411337599114550241989781276081262657)))))
    (.T 1 3
    (.B 0 3 (.M 9 1 5 3 (.L 0 4 0 15210165411339183677790934951261836474318848) (.M 0 8 6 4 (.L 0 3 1 12389300207862890160869756512793195884052480) (.L 0 3 1 12389300207862890160869756512793197695991808))))
    (.B 0 1
    (.M 2 0 4 8
    (.M 0 0 4 8 (.L 1 5 0 15210165411337599114540649286497869056708673) (.L 1 6 0 15210165411337599107342139272982058215673921))
    (.M 1 1 11 9 (.L 0 6 1 13440264998752395983915895944275078158483456) (.L 0 1 1 11681334745069934580237212322708838762938368))))))
    (.T 0 4
    (.T 1 3
    (.B 4 3 (.M 9 1 5 3 (.L 3 4 0 15210165411339184064193793232182315267932355) (.L 0 3 1 12389300207862890160869756512793195883611392)))
    (.B 4 1 (.M 9 1 5 3 (.M 2 0 4 4 (.L 3 4 0 15210165411339184064193793538713032966816004) (.L 0 3 0 15210165411339184064193811984967891392663617)) (.L 0 4 2 11262009541938248518121754928293288022130948))))
    (.T 1 3
    (.B 0 3 (.L 0 3 1 12389300207862890160869756494488525213794304))
    (.B 0 1 (.M 9 1 5 3 (.L 0 3 0 15210165411339184064193811984879916486496256) (.L 0 4 2 11327346685177156831765726504403536430776708))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem branch61_ok : Can true 57090343272326515105736904851361702404415422469 :=
  verify_sound (t := branch61) (by decide +kernel)

theorem branch30_ok : Can true 57090343272326515105775590477580363338751279109 :=
  split_tournament 3 5 _ (by decide +kernel) branch60_ok branch61_ok

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
def branch31 : Plan :=
  (.T 6 8
    (.T 1 5
    (.T 0 4
    (.T 4 8
    (.T 3 5
    (.T 5 7
    (.B 8 7 (.M 2 0 8 4 (.L 7 8 0 15210165406140606840478076318712741251547591) (.L 7 8 0 15210165406140606840478076318704494914339271)))
    (.B 8 5 (.M 2 0 8 4 (.L 5 8 2 13097260393345752588889067181385240648647176) (.L 5 8 2 13097260393345750267751493521297225212789256))))
    (.T 3 7
    (.B 8 7 (.L 6 7 1 13805204355105429734608317439805972219428992))
    (.B 8 3 (.M 3 3 9 7 (.M 9 3 9 7 (.L 7 8 1 14159184416517941291015783187696299340202112) (.L 8 9 1 14513164748334129221853953554021557919023232)) (.L 2 3 1 12389289426347404788212792013327457791770752)))))
    (.T 3 7
    (.T 5 7
    (.B 4 7
    (.M 4 4 6 8
    (.M 2 0 6 4 (.L 7 8 0 15210165406140606840785105098293493027860935) (.M 2 0 8 4 (.L 7 8 0 15210165406140606841082614186714280676065735) (.L 7 8 0 15210165406140606841082614186714278662799815)))
    (.M 1 5 7 7 (.L 4 7 0 15210165411332765010726256632147934432477444) (.L 4 7 0 15210165411332765010726256632191777458635012))))
    (.B 4 5
    (.M 2 0 4 4
    (.M 1 5 7 5 (.L 4 5 0 15210165411334192380692481607366386651250948) (.L 4 5 0 15210165411334192380692481574715289352814852))
    (.M 2 4 6 8 (.M 5 7 11 9 (.L 4 5 1 13097249549182410049877296412005136694509696) (.L 4 5 1 13097249735780578403472610125009132004049024)) (.L 4 7 0 15210165411332765010735848959662257229025605)))))
    (.T 3 5 (.B 4 5 (.L 4 5 0 15210165411334192380692335999996651222880516)) (.B 4 3 (.L 3 4 0 15210165411334192690177346127867968494780611)))))
    (.T 0 8
    (.T 3 5
    (.T 5 7 (.B 8 7 (.L 7 8 0 15210165406140606840478076318704492766855623)) (.B 8 5 (.L 5 8 2 13097260393345750267147030611489910625436168)))
    (.T 3 7
    (.B 8 7 (.L 7 8 0 15210165406140606801792450091036359176257991))
    (.B 8 3
    (.M 4 0 8 8
    (.M 1 5 3 3 (.L 7 8 0 15210165406140627866720396254819918528152072) (.L 7 8 0 15210165406140627866720396290285765593694728))
    (.M 1 5 3 3 (.L 0 7 0 15210165411332449090547467490324071687393408) (.L 0 7 0 15210165411332449090547467490324073801322624))))))
    (.T 3 5
    (.T 5 7 (.B 0 7 (.L 7 8 0 15210165406140606840478076318704492903170503)) (.B 0 5 (.L 0 5 0 15210165411334192303252592815824337910628352)))
    (.T 3 7
    (.B 0 7 (.L 7 8 0 15210165406140606801792450091036359312572871))
    (.B 0 3 (.M 1 5 3 3 (.L 0 7 0 15210165411332449083293247300890545342644224) (.L 0 7 0 15210165411332449083293247300899203996712960)))))))
    (.T 4 8
    (.T 0 8
    (.T 1 3
    (.T 3 7
    (.B 8 7 (.L 7 8 0 15210165406140627866720393948409490311250375))
    (.B 8 3 (.M 5 1 3 3 (.L 7 8 0 15210165406140627866720396254819918528152072) (.L 7 8 0 15210165406140627866720396290285765593694728))))
    (.T 1 7
    (.B 8 7 (.L 7 8 0 15210165406140627866710949215443751020822983))
    (.B 8 1 (.M 2 0 8 8 (.L 7 8 0 15210165406140627871853753925274649346736648) (.L 0 7 0 15210165411332449090549236233768910967279681)))))
    (.T 1 3
    (.T 3 7
    (.B 0 7 (.L 7 8 0 15210165406140627866720393948409490447565255))
    (.B 0 3 (.M 5 1 3 3 (.L 0 3 0 15210165411334192690465539606524005085347840) (.L 0 3 0 15210165411334192690465539606673401227771904))))
    (.T 1 7 (.B 0 7 (.L 7 8 0 15210165406140627866710949215443751157137863)) (.B 0 1 (.L 0 7 0 15210165411332449090547465183917975047245824)))))
    (.T 0 4
    (.T 1 7
    (.T 3 7
    (.B 4 7
    (.M 4 4 6 8
    (.M 2 0 6 4 (.L 6 7 0 15210165411332924724957787464454594755850695) (.L 6 7 0 15210165411332924730090999831333898180391367))
    (.M 5 1 7 7 (.L 4 7 0 15210165411332765010726256632147934432477444) (.L 4 7 0 15210165411332765010726256632191777458635012))))
    (.B 4 3 (.L 3 4 0 15210165411334192690177491395977548957499587)))
    (.T 1 3 (.B 4 3 (.L 3 4 0 15210165411334192690167898764800046819983555)) (.B 4 1 (.L 1 4 0 15210165411334192690167899067376026023366721))))
    (.T 1 7
    (.T 3 7 (.B 0 7 (.L 6 7 0 15210165411332924730092253057009405822828999)) (.B 0 3 (.L 2 3 0 15210165411334192690253049259782630470123715)))
    (.T 1 3 (.B 0 3 (.L 3 4 0 15210165411334192690167898764800047024455875)) (.B 0 1 (.L 0 7 0 15210165400947063045913486138125138310467584)))))))
    (.T 5 7
    (.T 1 7
    (.T 3 7
    (.T 0 4
    (.T 4 6
    (.B 6 7 (.M 2 0 6 4 (.L 6 7 0 15210165411332923506360561274607494493925766) (.L 6 7 0 15210165411332923511493773641483019269992838)))
    (.B 4 7 (.M 2 0 4 4 (.L 6 7 0 15210165411332923506360416007065882656534983) (.M 2 0 6 4 (.L 6 7 0 15210165411332923506360561275175463119253959) (.L 6 7 0 15210165411332923511493773642054766543794631)))))
    (.T 0 6 (.B 6 7 (.L 6 7 0 15210165411332923511493771335640010056298886)) (.B 0 7 (.L 6 7 0 15210165411332923511495026903196121251774919))))
    (.T 0 6
    (.T 4 6
    (.B 6 3 (.M 3 3 5 7 (.M 2 0 4 6 (.L 6 7 0 15210165411332923506360488641115654218342790) (.L 6 7 0 15210165411332923511493701007991178994409862)) (.L 3 6 0 15210165411334191123398633381576635105685699)))
    (.B 4 3 (.M 2 0 4 6 (.L 3 4 0 15210165411334191471580265242251402830430403) (.L 3 4 0 15210165411334191471580265242164266533929155))))
    (.T 0 4 (.B 4 3 (.L 3 4 0 15210165411334191471580265242164264386445507)) (.B 0 3 (.L 2 3 0 15210165411334191471655823105969345899069635)))))
    (.T 0 6
    (.T 4 6
    (.T 1 3
    (.B 6 3 (.L 6 7 0 15210165411332923506360341048863411484516742))
    (.B 6 1 (.M 2 0 6 6 (.L 6 7 0 15210165411332923506360561256866462065254790) (.L 1 4 0 15210165411334191471570745566010024754155585))))
    (.T 1 3 (.B 4 3 (.L 6 7 0 15210165411332923506360415989328628873982982)) (.B 4 1 (.L 1 4 0 15210165411334191471570745566001366100086849))))
    (.T 0 4
    (.T 1 3
    (.B 4 3 (.M 2 0 4 4 (.L 2 4 0 15210165411334191471570745533350270986367171) (.L 2 4 0 15210165411334191471570745533271930782888131)))
    (.B 4 1 (.L 1 4 0 15210165411334191471570745529884608150900801)))
    (.T 1 3
    (.B 0 3 (.M 7 1 3 3 (.L 0 3 0 15210165411334191471655748129896704185466880) (.L 0 1 0 15210165411334191471655841552713437615226880)))
    (.B 0 1 (.L 1 3 0 15210165411334191471570745533263132505149505))))))
    (.T 4 6
    (.T 0 6
    (.T 1 3
    (.T 3 5 (.B 6 5 (.L 5 6 0 15210165411334191161796420130676013469819205)) (.B 6 3 (.L 5 6 0 15210165411334191161796420131243432507105670)))
    (.T 1 5
    (.B 6 5 (.L 5 6 0 15210165411334191161796417824833004256125253))
    (.B 6 1 (.M 2 0 6 6 (.L 5 6 0 15210165411334191161797673392384786158346630) (.L 0 5 0 15210165411334191471263777908905723728498753)))))
    (.T 1 3
    (.T 3 5 (.B 0 5 (.L 5 6 0 15210165411334191161796420130676013640212805)) (.B 0 3 (.L 0 3 0 15210165411334191471358239055831140349247488)))
    (.T 1 5 (.B 0 5 (.L 5 6 0 15210165411334191161796417824833004426518853)) (.B 0 1 (.L 0 5 0 15210165411334191471263777512540507140788224)))))
    (.T 0 4
    (.T 1 5
    (.T 3 5 (.B 4 5 (.L 4 5 0 15210165411334191471282610561374724195373316)) (.B 4 3 (.L 3 4 0 15210165411334191471358168731626887065911491)))
    (.T 1 3 (.B 4 3 (.L 3 4 0 15210165411334191471358166101524704681541827)) (.B 4 1 (.L 1 4 0 15210165411334191471358166404100683884924993))))
    (.T 1 5
    (.T 3 5 (.B 0 5 (.L 4 5 0 15210165411334191471282610867909771187519813)) (.B 0 3 (.L 2 3 0 15210165411334191471358187178450127964668099)))
    (.T 1 3 (.B 0 3 (.L 3 4 0 15210165411334191471358166101524704886014147)) (.B 0 1 (.L 0 5 0 15210165411334190852235466158577447508119552))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem branch31_ok : Can true 45672361731343450055201760658436305777829478405 :=
  verify_sound (t := branch31) (by decide +kernel)

theorem branch15_ok : Can true 57090343270332673112098216668224652748330762245 :=
  split_tournament 7 9 _ (by decide +kernel) branch30_ok branch31_ok

theorem branch7_ok : Can true 1496634766621665777186644380331646438770292606238725 :=
  split_tournament 8 10 _ (by decide +kernel) branch14_ok branch15_ok

theorem branch3_ok : Can true 196160925819928469369054889925754756127253533567859425285 :=
  split_tournament 9 11 _ (by decide +kernel) branch6_ok branch7_ok

theorem branch1_ok : Can true 196160925819928469369054889925754756127253533585039294465 :=
  split_tournament 0 2 _ (by decide +kernel) branch2_ok branch3_ok


theorem twelve_runs (w : Word) (he : ∀ v, Even (w.count v))
    (hr : ∃ rs : List Word, rs.length ≤ 12 ∧ rs.flatMap id = w ∧
      ∀ r ∈ rs, ∃ d, ∀ e ∈ r, e = d) : Goal w :=
  apply_base branch1_ok w he hr

end RunPairs

theorem OMA.solution : OMA.R_shuffle_square_two_cuts_R1_H2_R1.H2 := by
  unfold OMA.R_shuffle_square_two_cuts_R1_H2_R1.H2
  intro w he _ _ _ hr _ _ _ _
  exact RunPairs.twelve_runs w he hr
