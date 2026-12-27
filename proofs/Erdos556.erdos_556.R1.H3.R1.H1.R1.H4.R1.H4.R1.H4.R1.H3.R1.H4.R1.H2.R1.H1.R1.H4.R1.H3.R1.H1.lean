import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1

/-!
Proof of `Erdos556.erdos_556.R1.H3.R1.H1.R1.H4.R1.H4.R1.H4.R1.H3.R1.H3.R1.H4.R1.H3.R1.H1` (`AbsR2Engine`).
Parametric (`m >= 10`) soundness proof for `r = 2` Top-2 3-connected core discharging,
Kneser window cap (`kneserWinCapR2`), coupled side excess (`coupledSideExcessR2`),
Case-I layered peeling (`checkCase1R2`), and Voss-Zuluaga termination.
-/

namespace H3AbsR2

open SimpleGraph Finset
open scoped Classical

def phi2 {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (u : Fin a ⊕ Fin b → ℕ) : ℕ :=
  (∑ v ∈ S, u v) - ((S.offDiag.image (fun p => u p.1 + u p.2)).max.getD 0)

noncomputable def bipEdgesIn {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (S : Finset (Fin a ⊕ Fin b)) : ℕ :=
  (Finset.univ.filter fun p : Fin a × Fin b =>
    Sum.inl p.1 ∈ S ∧ Sum.inr p.2 ∈ S ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)).card

def Top2CoreEngine : Prop :=
  (∀ (D a b u_min : ℕ), 1 ≤ D → 2 * D ≤ u_min → 3 ≤ a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ u : Fin a ⊕ Fin b → ℕ, (∀ v, u_min ≤ u v) →
      phi2 (Finset.univ : Finset (Fin a ⊕ Fin b)) u < D * bipEdgesIn G Finset.univ →
      ∃ K : Finset (Fin a ⊕ Fin b), 4 ≤ K.card ∧
        (G.induce (K : Set (Fin a ⊕ Fin b))).Connected ∧
        (∀ x : (K : Set (Fin a ⊕ Fin b)),
          ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}).Connected) ∧
        (∀ x y : (K : Set (Fin a ⊕ Fin b)), x ≠ y →
          ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x ∧ z ≠ y}).Connected) ∧
        phi2 K u < D * bipEdgesIn G K ∧
        ∀ v ∈ K, u_min < D * (K.filter (G.Adj v)).card) ∧
  (∀ (D a b u_min : ℕ), 1 ≤ D → 2 * D ≤ u_min →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ (u : Fin a ⊕ Fin b → ℕ) (K E : Finset (Fin a ⊕ Fin b)),
        E ⊆ K → 3 ≤ (K \ E).card → (∀ v ∈ K, u_min ≤ u v) →
        (∀ v ∈ K, (E.filter (G.Adj v)).card ≤ 1) →
        phi2 K u < D * bipEdgesIn G K →
        phi2 (K \ E) (fun v => u v - D) < D * bipEdgesIn G (K \ E))

def BipGHLM : Prop :=
  ∀ (a b : ℕ), 3 ≤ a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ (x y : Fin a ⊕ Fin b), x ≠ y → ¬ G.Adj x y →
        let Gxy : SimpleGraph (Fin a ⊕ Fin b) := G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
        (Gxy.Connected ∧ ∀ v : Fin a ⊕ Fin b, (Gxy.induce {w | w ≠ v}).Connected) →
        ∀ k : ℕ, 1 ≤ k →
          (∀ v : Fin a ⊕ Fin b, v ≠ x → v ≠ y →
            k + 1 ≤ (Finset.univ.filter fun w : Fin a ⊕ Fin b => G.Adj v w).card) →
          ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k →
            ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j

def JacksonVZ : Prop :=
  (∀ (m a b : ℕ), 5 ≤ m →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin a × Fin b =>
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        if min a b ≤ m - 1 then a * b
        else if min a b ≤ 2 * m - 2 then (m - 1) * max a b + min a b - (m - 1)
        else (m - 1) * (a + b - (2 * m - 3))) ∧
  (∀ (m a b : ℕ), 5 ≤ m → m ≤ a → m ≤ b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (G.Connected ∧ ∀ v : Fin a ⊕ Fin b, (G.induce {w | w ≠ v}).Connected) →
      (∀ x : Fin a, (m + 3) / 2 ≤
        (Finset.univ.filter fun y : Fin b => G.Adj (Sum.inl x) (Sum.inr y)).card) →
      (∀ y : Fin b, (m + 3) / 2 ≤
        (Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y)).card) →
      ∃ k : ℕ, m ≤ k ∧ cycleGraph (2 * k) ⊑ G)

/- === Auxiliary Computable Functions for `H1` and `H2` -/

/-- Exact cyclic `{2..d+1}`-free bound `dCSharp m d` on `ZMod (m + d)`. -/
def dCSharp (m d : ℕ) : ℕ :=
  let L := m + d
  if d = 1 then
    if L % 4 = 0 then L / 2
    else if L % 2 = 1 then (L - 1) / 2
    else (L - 2) / 2
  else if m - 3 ≤ d then 2
  else (2 * L) / (d + 3)

/-- Exact sharp single-cycle edge bound `eCSharp m d`. -/
def eCSharp (m d : ℕ) : ℕ :=
  let L := m + d
  if m - 2 ≤ d then 2 * L
  else 2 * L + (m - 2 - d) * (L / ((d + 3) / 2))

/-- Interval `{2..d+1}`-free independence number on `[0, u)`. -/
def alphaIv (u d : ℕ) : ℕ :=
  2 * (u / (d + 3)) + min 2 (u % (d + 3))

/-- Forbidden difference predicate on `Z_{L2} x Z_{L1}` for Delsarte Cayley graph. -/
def isForbDelsarte (m d1 d2 dx dy : ℕ) : Bool :=
  let L1 := m + d1
  let L2 := m + d2
  let bad : ℕ → Bool := fun h => decide (m ≤ h ∧ h < m + d1)
  if dx = 0 ∧ dy = 0 then false
  else if dx = 0 then bad (1 + dy) || bad (1 + L1 - dy)
  else if dy = 0 then bad (1 + dx) || bad (1 + L2 - dx)
  else
    bad (1 + dx + dy) || bad (1 + dx + L1 - dy) ||
    bad (1 + L2 - dx + dy) || bad (1 + L2 - dx + L1 - dy)

/-- Analytic `1-chord+v` lower bound on killed chords for `d = 1` (`L = m + 1`, weight `W0`). -/
def minFcapD1 (L W0 : ℕ) : ℕ :=
  if 4 * W0 ≤ L then 0
  else
    let hi1 := min (W0 / 2) (L / 4)
    let vals : List ℕ :=
      (List.range (hi1 + 1)).flatMap fun n1 =>
        let n3_min := 4 * W0 - L - 3 * n1
        let n3_max := W0 - n1
        if n3_max < n3_min then []
        else
          (List.range (n3_max - n3_min + 1)).map fun k =>
            let n3 := n3_min + k
            (4 * n1 * n1 + W0 * n3) - (2 * n1 * min n1 n3 + 4 * n1 + 2 * n3)
    match vals with
    | [] => 0
    | v :: vs => vs.foldl min v

/-- Analytic `1-chord+v` lower bound on killed chords for `d = 2` (`L = m + 2`, weight `W0`). -/
def minFcapD2 (L W0 : ℕ) : ℕ :=
  if 4 * W0 ≤ L then 0
  else
    let c1 := (4 * W0 - L + 2) / 3
    6 * c1 * c1 - 8 * c1

/-- Exact cyclic `{1}`-free (no adjacent) independence number of a boolean mask on `Fin L`. -/
def alphaCycRuns (L : ℕ) (surv : ℕ → Bool) : ℕ :=
  if (List.range L).all surv then L / 2
  else
    match (List.range L).find? (fun i => !(surv i)) with
    | none => L / 2
    | some r0 =>
      let res := (List.range L).foldl (fun (st : ℕ × ℕ) idx =>
        if surv ((r0 + idx) % L) then (st.1 + 1, st.2)
        else (0, st.2 + (st.1 + 1) / 2)) (0, 0)
      res.2 + (res.1 + 1) / 2

/-- Exact `H3-1` equal-length bound for `d >= 2`. -/
def eC1C2EqualGen (m d : ℕ) : ℕ :=
  let L := m + d
  let smax := dCSharp m d
  let best :=
    ((List.range (smax + 1)).flatMap fun ns =>
      let zs := ((d + 1) * ns + 1) / 2
      let rem_s := L - (ns + zs)
      let a1 := min ns (L / 4)
      let b1 := ns - a1
      (List.range (smax + 1)).map fun nt =>
        let zt := ((d + 1) * nt + 1) / 2
        let rem_t := L - (nt + zt)
        let a2 := min nt (L / 4)
        let b2 := nt - a2
        let main := if L % 2 = 1 then ns * nt else 2 * (a1 * a2 + b1 * b2)
        main + d * (rem_s + rem_t)).foldl max 0
  2 * best

/-- Exact `H4-1C'` Case A bound for `d = 1`, odd `L = 2 * M + 1`. -/
def h41cPrimeCaseA (L : ℕ) : ℕ :=
  let M := (L - 1) / 2
  ((List.range (M + 1)).flatMap fun ns =>
    let zs := if ns ≥ 1 then ns + 1 else 0
    let rem_s := L - (ns + zs)
    (List.range (M + 1)).map fun nt =>
      if ns = M ∧ nt = M then 0
      else
        let zt := if nt ≥ 1 then nt + 1 else 0
        let rem_t := L - (nt + zt)
        ns * nt + rem_s + rem_t).foldl max 0

/-- Theorem H3-4 Divisor-Kneser coset cap `maxDfreeQR L d q r`. -/
def maxDfreeQR (L d q r : ℕ) : ℕ :=
  let h := L / q
  let cap_all := dCSharp (L - d) d
  if r = q then cap_all
  else
    let base0 :=
      if q = 2 then L / 4
      else if q % 2 = 1 then min r ((q - 1) / 2) * h
      else
        let v0 := min r (2 * (q / 4)) * h
        if q / 2 ≤ r then max v0 (L / 4 + min (r - q / 2) (q / 4) * h)
        else v0
    let base1 := if 2 ≤ q ∧ q ≤ d + 1 ∧ 2 ≤ h then min base0 (r * (h / 2)) else base0
    min cap_all base1

/-- Minimal number of `q`-cosets needed to hold a `{2..d+1}`-free set of size `w`. -/
def minRForQ (L d q w : ℕ) : ℕ :=
  if w = 0 then 0
  else
    match (List.range q).find? (fun k => decide (w ≤ maxDfreeQR L d q (k + 1))) with
    | some k => k + 1
    | none => q

/-- Maximum elements of a `d+3`-window hit by `c` cosets of `q Z_L`. -/
def missBound (q c d : ℕ) : ℕ :=
  let span := d + 3
  c * (span / q) + min c (span % q)

/-- Theorem H3-4 exact window intersection lower bound `kappaWin m d wa wb`. -/
def kappaWin (m d wa wb : ℕ) : ℕ :=
  if wa = 0 ∨ wb = 0 then 0
  else
    let L := m + d
    let divs := (List.range L).filterMap fun k =>
      let q := k + 1
      if L % q = 0 then some q else none
    divs.foldl (fun best q =>
      let h := L / q
      let ra := minRForQ L d q wa
      let rb := minRForQ L d q wb
      let c_min := min q (max ((wa + h - 1) / h) (max ((wb + h - 1) / h) (ra + rb - 1)))
      min best (c_min * h - missBound q c_min d)) (m - 3)

/-- Exact integer upper bound on `m_i + m_j` for `m_1 >= ... >= m_a >= 0`, `m_r <= cap`, `sum m <= S_tot`. -/
def maxPairSumFloor (i j cap S_tot : ℕ) : ℕ :=
  if i = j then
    if i = 0 then 2 * cap else 2 * min cap (S_tot / i)
  else
    let lo := min i j
    let hi := max i j
    let v1 := min (2 * cap) ((2 * S_tot) / hi)
    let x2 := min cap (S_tot / lo)
    let y2 := min x2 ((S_tot - lo * x2) / (hi - lo))
    max v1 (x2 + y2)

/-- Candidate zipper orderings of `rem_idxs` between endpoints `i1` and `i2` (1-indexed). -/
def bestPathMaxPairFloor (i1 i2 : ℕ) (rem : List ℕ) (cap S_tot : ℕ) : ℕ :=
  let hi_e := max i1 i2
  let lo_e := min i1 i2
  let zipA : List ℕ → Bool → List ℕ := fun l startLeft =>
    ((List.range l.length).foldl (fun (st : List ℕ × List ℕ × Bool) _ =>
      match st.1 with
      | [] => st
      | x :: xs =>
        if st.2.2 then (xs, x :: st.2.1, false)
        else
          match (x :: xs).reverse with
          | [] => st
          | y :: ys => (ys.reverse, y :: st.2.1, true)) (l, [], startLeft)).2.1.reverse
  let seqA := hi_e :: (zipA rem true ++ [lo_e])
  let seqB := hi_e :: (zipA rem false ++ [lo_e])
  let evalSeq : List ℕ → ℕ := fun s =>
    (s.zip s.tail).foldl (fun acc p => max acc (maxPairSumFloor p.1 p.2 cap S_tot)) 0
  min (evalSeq seqA) (evalSeq seqB)

/-- Exact-integer Dropped-Zipper-Hall verifier (`zhCheckOk a t y0 S_tot r_drop`). -/
def zhCheckOk (a t y0 S_tot r_drop : ℕ) : Bool :=
  let ap := a - r_drop
  if ¬ (2 ≤ t ∧ t ≤ a ∧ 2 * t > a ∧ r_drop + 2 ≤ t ∧ ap + 1 ≤ y0) then false
  else if a = t then true
  else
    let q := a - t
    let cap := y0 - t
    let Aprime := (List.range ap).map (fun j => r_drop + 1 + j)
    let i1s := (List.range (a - t + 1)).map (fun j => t + j)
    let i2s := (List.range (a - (t - 1) + 1)).map (fun j => (t - 1) + j)
    i1s.all fun i1 =>
      i2s.all fun i2 =>
        if i1 = i2 then true
        else
          let avail := Aprime.filter (fun x => decide (x ≠ i1 ∧ x ≠ i2))
          (List.range (ap - 1)).all fun k =>
            let rem := avail.drop (avail.length - k)
            let w := bestPathMaxPairFloor i1 i2 rem cap S_tot
            decide (w + 2 + min (2 * q) (k + 1) ≤ y0)

/- === Engine Specifications `H1` and `H2` -/

def CrossAndChordEngines : Prop :=
  -- (1) Sharp cyclic `{2..d+1}`-free bound `dCSharp`
  (∀ (m d : ℕ) [NeZero (m + d)], 5 ≤ m → 1 ≤ d →
    ∀ S : Finset (ZMod (m + d)),
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod (m + d)) ∉ S) →
      S.card ≤ dCSharp m d) ∧
  -- (2) Sharp single-cycle edge bound `eCSharp`
  (∀ (m d : ℕ) (_hm : 5 ≤ m) (_hd : 1 ≤ d),
    let L := m + d
    ∀ G : SimpleGraph (Fin L ⊕ Fin L),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl i) (Sum.inr i)) →
      (∀ i : Fin L, G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) →
      (∀ k : ℕ, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        eCSharp m d) ∧
  -- (3) Exact `1-chord+v` diagonal chord-kill for `d = 1` + analytic `minFcapD1` / `minFcapD2`
  (∀ (m : ℕ) (_hm : 5 ≤ m),
    let L := m + 1
    ∀ G : SimpleGraph (Fin (L + 1) ⊕ Fin L),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i)) →
      (∀ i : Fin L, G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cycleGraph (2 * m) ⊑ G) →
      let S : Finset (Fin L) := Finset.univ.filter fun j : Fin L => G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr j)
      let eC := (Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card
      eC ≤ 2 * L + ∑ t ∈ Finset.Icc 3 (L - 2),
        alphaCycRuns L (fun p =>
          let q := (p + L - t) % L
          let inS : ℕ → Bool := fun x => decide (⟨x % L, Nat.mod_lt _ (by omega)⟩ ∈ S)
          !( (inS (p + 1) && inS (q + 1)) ||
             (inS (p + L - 1) && inS (q + L - 2)) ||
             (inS p && inS (q + 2)) ||
             (inS (p + L - 2) && inS (q + L - 1)) )) ∧
      eC ≤ 2 * L + ((m - 3) * L - minFcapD1 L S.card) / 2) ∧
  (∀ (m : ℕ) (_hm : 5 ≤ m),
    let L := m + 2
    ∀ G : SimpleGraph (Fin (L + 1) ⊕ Fin L),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i)) →
      (∀ i : Fin L, G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cycleGraph (2 * m) ⊑ G) → ¬ (cycleGraph (2 * (m + 1)) ⊑ G) →
      let S : Finset (Fin L) := Finset.univ.filter fun j : Fin L => G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr j)
      let eC := (Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card
      eC ≤ 2 * L + ((m - 4) * L - minFcapD2 L S.card) / 2) ∧
  -- (4) Theorem H3-2 Doubleton Cylinder 2-Row Cross-Cycle Bound (`1 <= d1 < d2`)
  (∀ (m d1 d2 : ℕ) (_hm : 5 ≤ m) (_hd1 : 1 ≤ d1) (_hd12 : d1 < d2),
    let L1 := m + d1
    let L2 := m + d2
    let H := L1 - d1 - 1
    4 < H →
    ∀ G : SimpleGraph (Fin (L1 + L2) ⊕ Fin (L1 + L2)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L1, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L1, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L1); omega⟩)) →
      (∀ i : Fin L2, G.Adj (Sum.inl ⟨L1 + i.val, by omega⟩) (Sum.inr ⟨L1 + i.val, by omega⟩)) →
      (∀ i : Fin L2, G.Adj (Sum.inr ⟨L1 + i.val, by omega⟩)
        (Sum.inl ⟨L1 + (i.val + 1) % L2, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩)) →
      (∀ k : ℕ, m ≤ k → k < L1 → ¬ (cycleGraph (2 * k) ⊑ G)) →
      let z0 := if L1 % 2 = 0 then 2 else 1
      let e12 := (Finset.univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
        ((p.1.val < L1 ∧ L1 ≤ p.2.val) ∨ (L1 ≤ p.1.val ∧ p.2.val < L1)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card
      e12 ≤ 2 * ((L2 * ((H * dCSharp m d1 + 2 * L1 - 3 * z0) / 2)) / H) ∧
      (d1 = 1 → d2 = 2 → 3 ≤ H - 1 →
        e12 ≤ 2 * ((L2 * ((H * ((2 * L1) / 5) + 5 * L1 - 6 * z0) / 2)) / H)) ∧
      (d1 = 1 → d2 = 3 → 4 ≤ H - 1 →
        let ac24 := if L1 % 2 = 0 then 2 * (L1 / 6) else L1 / 3
        e12 ≤ 2 * ((L2 * ((H * ac24 + 6 * L1 - 7 * z0) / 2)) / H))) ∧
  -- (5) Theorem H3-1 General `d1 = d2 >= 2` + Theorem H4-1C' Rotated-Grid Odd-`L` (`d1 = d2 = 1`)
  (∀ (m d : ℕ) (_hm : 5 ≤ m) (_hd : 2 ≤ d),
    let L := m + d
    ∀ G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨L + i.val, by omega⟩)
        (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ k : ℕ, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
        ((p.1.val < L ∧ L ≤ p.2.val) ∨ (L ≤ p.1.val ∧ p.2.val < L)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ eC1C2EqualGen m d) ∧
  (∀ (m W1 W2 : ℕ) (_hm : 6 ≤ m) (_hodd : (m + 1) % 2 = 1),
    let L := m + 1
    let M := (L - 1) / 2
    ∀ G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨L + i.val, by omega⟩)
        (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cycleGraph (2 * m) ⊑ G) →
      (∀ x : Fin L, (Finset.univ.filter fun y : Fin L =>
        G.Adj (Sum.inl ⟨L + x.val, by omega⟩) (Sum.inr ⟨y.val, by omega⟩)).card ≤ W1) →
      (∀ y : Fin L, (Finset.univ.filter fun x : Fin L =>
        G.Adj (Sum.inl ⟨L + x.val, by omega⟩) (Sum.inr ⟨y.val, by omega⟩)).card ≤ W2) →
      (∀ x : Fin L, (Finset.univ.filter fun y : Fin L =>
        G.Adj (Sum.inl ⟨x.val, by omega⟩) (Sum.inr ⟨L + y.val, by omega⟩)).card ≤ W2) →
      (∀ y : Fin L, (Finset.univ.filter fun x : Fin L =>
        G.Adj (Sum.inl ⟨x.val, by omega⟩) (Sum.inr ⟨L + y.val, by omega⟩)).card ≤ W1) →
      (Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
        ((p.1.val < L ∧ L ≤ p.2.val) ∨ (L ≤ p.1.val ∧ p.2.val < L)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        2 * max (h41cPrimeCaseA L) (M * M - (M - min W1 W2) * (M - min W1 W2))) ∧
  -- (6) Universal Pure-`Int` 1D-Bracketed Tensor PSD Delsarte Bound
  (∀ (m d1 d2 : ℕ) (_hm : 5 ≤ m) (_hd1 : 1 ≤ d1) (_hd12 : d1 ≤ d2),
    let L1 := m + d1
    let L2 := m + d2
    ∀ G : SimpleGraph (Fin (L1 + L2) ⊕ Fin (L1 + L2)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L1, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L1, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L1); omega⟩)) →
      (∀ i : Fin L2, G.Adj (Sum.inl ⟨L1 + i.val, by omega⟩) (Sum.inr ⟨L1 + i.val, by omega⟩)) →
      (∀ i : Fin L2, G.Adj (Sum.inr ⟨L1 + i.val, by omega⟩)
        (Sum.inl ⟨L1 + (i.val + 1) % L2, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩)) →
      (∀ k : ℕ, m ≤ k → k < L1 → ¬ (cycleGraph (2 * k) ⊑ G)) →
      ∀ (terms : List ((Fin L2 → ℤ) × (Fin L2 → ℤ) × (Fin L1 → ℤ) × (Fin L1 → ℤ) × ℕ))
        (D_hi M1 : ℤ), 0 < M1 →
        (∀ (x : Fin L2) (y : Fin L1),
          (terms.map fun t => (t.2.2.2.2 : ℤ) *
            (t.1 x * t.1 x + t.2.1 x * t.2.1 x) *
            (t.2.2.1 y * t.2.2.1 y + t.2.2.2.1 y * t.2.2.2.1 y)).sum ≤ D_hi) →
        (∀ (x x' : Fin L2) (y y' : Fin L1),
          (x ≠ x' ∨ y ≠ y') →
          isForbDelsarte m d1 d2 ((x.val + L2 - x'.val) % L2) ((y.val + L1 - y'.val) % L1) = false →
          (terms.map fun t => (t.2.2.2.2 : ℤ) *
            (t.1 x * t.1 x' + t.2.1 x * t.2.1 x') *
            (t.2.2.1 y * t.2.2.1 y' + t.2.2.2.1 y * t.2.2.2.1 y')).sum ≤ -M1) →
        (Finset.univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
          ((p.1.val < L1 ∧ L1 ≤ p.2.val) ∨ (L1 ≤ p.1.val ∧ p.2.val < L1)) ∧
            G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
          2 * (1 + (D_hi / M1).toNat))

def TradeoffAndZipperEngines : Prop :=
  -- (1) Cyclic Gap-Partition Sumset Theorem (powering exact Gap-DP tradeoffs on `ZMod L`)
  (∀ (L d k : ℕ) [NeZero L], 6 ≤ L → 1 ≤ d → 1 ≤ k → k < L →
    ∀ (S T : Finset (ZMod L)), S.Nonempty →
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S) →
      (∀ y ∈ T, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T) →
      (∃ a : ZMod L, ∀ t : ℕ, t < k → a + (t : ZMod L) ∉ (S ×ˢ T).image (fun p => p.1 - p.2)) →
      ∃ gaps : List ℕ,
        gaps.length = S.card ∧
        gaps.sum = L ∧
        (∀ g ∈ gaps, g = 1 ∨ d + 2 ≤ g) ∧
        (∀ i : Fin gaps.length,
          gaps[i.val] = 1 → gaps[(i.val + 1) % gaps.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)) ≠ 1) ∧
        T.card ≤ (gaps.map fun g => alphaIv (g - k) d).sum) ∧
  -- (2) Theorem H3-4 Divisor-Kneser Window Cap (`kappaWin m d wa wb`)
  (∀ (m d : ℕ) [NeZero (m + d)], 5 ≤ m → 1 ≤ d →
    let L := m + d
    ∀ (S T : Finset (ZMod L)), S.Nonempty → T.Nonempty →
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S) →
      (∀ y ∈ T, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T) →
      let D := (S ×ˢ T).image (fun p : ZMod L × ZMod L => p.1 - p.2)
      kappaWin m d S.card T.card ≤
        ((Finset.Icc 1 (m - 3)).filter (fun r => (r : ZMod L) ∈ D)).card) ∧
  -- (3) Unified Zipper-Hall & Dropped-Zipper-Hall Common-Neighbor Path Engine
  (∀ (a y0 t S_tot r_drop : ℕ),
    zhCheckOk a t y0 S_tot r_drop = true →
    ∀ G : SimpleGraph (Fin a ⊕ Fin y0),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ x : Fin a, t ≤ (Finset.univ.filter fun y : Fin y0 => G.Adj (Sum.inl x) (Sum.inr y)).card) →
      (∀ y : Fin y0, t ≤ (Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y)).card) →
      a * y0 ≤ (Finset.univ.filter fun p : Fin a × Fin y0 => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card + S_tot →
      ∀ (y1 y2 : Fin y0), y1 ≠ y2 →
        ∀ k : ℕ, 1 ≤ k → k ≤ a - r_drop →
          ∃ P : G.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * k)

/- === Auxiliary Computable Functions for `H3.R1.H3.R1` -/

def chordBound (m d W0 : ℕ) : ℕ :=
  let L := m + d
  if d = 1 then min (eCSharp m d) (2 * L + ((m - 3) * L - minFcapD1 L W0) / 2)
  else if d = 2 then min (eCSharp m d) (2 * L + ((m - 4) * L - minFcapD2 L W0) / 2)
  else eCSharp m d

def eC1C2EqualW (m d W1 W2 : ℕ) : ℕ :=
  let L := m + d
  if d = 1 then
    let base :=
      if L % 4 = 0 then (L * L) / 2
      else if L % 2 = 1 then ((L - 1) * (L - 1)) / 2
      else ((L - 2) * (L - 2)) / 2
    if L % 2 = 1 then
      let M := (L - 1) / 2
      let wmin := min W1 W2
      min base (2 * max (h41cPrimeCaseA L) (M * M - (M - wmin) * (M - wmin)))
    else base
  else eC1C2EqualGen m d

def eC1C2Base (m d1 d2 : ℕ) : ℕ :=
  let L1 := m + d1
  let L2 := m + d2
  let b0 := min (2 * L2 * dCSharp m d1)
    (L2 * (2 * (L1 / (d1 + 3)) + min 2 (L1 % (d1 + 3))) + 3 * (L1 + L2))
  if d1 = d2 then
    if d1 = 1 then
      let eq1 :=
        if L1 % 4 = 0 then (L1 * L1) / 2
        else if L1 % 2 = 1 then ((L1 - 1) * (L1 - 1)) / 2
        else ((L1 - 2) * (L1 - 2)) / 2
      min b0 eq1
    else min b0 (eC1C2EqualGen m d1)
  else
    let H := m - 1
    let z0 := if L1 % 2 = 0 then 2 else 1
    if 4 < H then
      let b1 := min b0 (2 * ((L2 * ((H * dCSharp m d1 + 2 * L1 - 3 * z0) / 2)) / H))
      let b2 :=
        if d1 = 1 ∧ d2 = 2 ∧ 3 ≤ H - 1 then
          min b1 (2 * ((L2 * ((H * ((2 * L1) / 5) + 5 * L1 - 6 * z0) / 2)) / H))
        else b1
      if d1 = 1 ∧ d2 = 3 ∧ 4 ≤ H - 1 then
        let ac24 := if L1 % 2 = 0 then 2 * (L1 / 6) else L1 / 3
        min b2 (2 * ((L2 * ((H * ac24 + 6 * L1 - 7 * z0) / 2)) / H))
      else b2
    else b0

def e12EdgeBound (e12B : ℕ → ℕ → ℕ → ℕ) (m d1 d2 W1 W2 : ℕ) : ℕ :=
  let L1 := m + d1
  let L2 := m + d2
  let b0 := min (e12B m d1 d2) (2 * L2 * W1)
  if d1 = d2 then min b0 (min (2 * L1 * W2) (eC1C2EqualW m d1 W1 W2)) else b0

def eC21_35 (m d W0 : ℕ) : ℕ :=
  if m = 21 ∧ d = 1 ∧ W0 = 10 then 180
  else if m = 23 ∧ d = 1 ∧ W0 = 8 then 252
  else if m = 23 ∧ d = 1 ∧ W0 = 9 then 248
  else if m = 23 ∧ d = 1 ∧ W0 = 10 then 236
  else if m = 23 ∧ d = 1 ∧ W0 = 11 then 193
  else if m = 23 ∧ d = 1 ∧ W0 = 12 then 168
  else chordBound m d W0

def e12_21_35 (m d1 d2 : ℕ) : ℕ :=
  if m = 22 ∧ d1 = 1 ∧ d2 = 2 then 236
  else if m = 23 ∧ d1 = 1 ∧ d2 = 2 then 260
  else if m = 24 ∧ d1 = 1 ∧ d2 = 2 then 288
  else if m = 27 ∧ d1 = 1 ∧ d2 = 2 then 348
  else eC1C2Base m d1 d2

def gapBound (L d k s1 : ℕ) : ℕ :=
  let n2 := (s1 + 1) / 2
  if L < (s1 - n2) + n2 * (d + 2) then 0 else
  let b1 := alphaIv (L - (s1 - n2) - (n2 - 1) * (d + 2) - k) d
  if k ≤ 2 * d + 2 ∧ 2 ≤ s1 then
    if d + 2 ≤ k then max b1 ((2 * (L - s1) - 2 * n2 * (k - d - 2)) / (d + 3))
    else max b1 ((2 * (L - s1) + 2 * (min s1 ((L - s1) / (d + 1))) * (d + 2 - k)) / (d + 3))
  else b1

def tradeT (m d k s : ℕ) : ℕ :=
  let L := m + d
  if s = 0 then dCSharp m d
  else if dCSharp m d < s ∨ L ≤ k then 0
  else
    let b0 := min (dCSharp m d) (gapBound L d k s)
    let b1 := if 2 * d + 3 ≤ k ∧ k < L then min b0 ((2 * (L + 2 * d + 3 - k)) / (d + 3) - s) else b0
    let b2 := if d + 2 ≤ k ∧ k ≤ 2 * d + 2 ∧ k < L then min b1 ((2 * L - (k - d) * s) / (d + 3)) else b1
    if d = 1 ∧ 3 ≤ k ∧ k < L ∧ 10 ≤ L then min b2 (L - k + 2 + L / (k - 1) - 2 * s) else b2

def maxCFreeEG (a b m : ℕ) : ℕ :=
  let lo := min a b
  let hi := max a b
  if lo ≤ m - 1 then a * b
  else if lo ≤ 2 * m - 2 then (m - 1) * hi + lo - (m - 1)
  else (m - 1) * (a + b - (2 * m - 3))

def symStep (dmax : ℕ) (f : List ℕ) : List ℕ :=
  (List.range (dmax + 1)).map fun s1 =>
    if s1 = 0 then dmax
    else
      let hi := f.getD s1 0
      ((List.range hi).map (fun j => j + 1)).foldl
        (fun acc s2 => if s1 ≤ f.getD s2 0 then s2 else acc) 0

def getF (m d k : ℕ) (y0_del : Bool) : List ℕ :=
  let L := m + d
  let dmax := dCSharp m d
  let f0 : List ℕ :=
    (List.range (dmax + 1)).map fun s1 =>
      if s1 = 0 then dmax
      else
        let v0 := if k < 3 then dmax else tradeT m d k s1
        if y0_del then
          if d = 1 then min v0 ((4 * L) / 5 - s1)
          else if d = 2 then min v0 ((2 * L) / 3 - s1)
          else v0
        else v0
  symStep dmax (symStep dmax f0)

def m0OfF (f : List ℕ) (W : ℕ) : ℕ :=
  let Whi := min W (f.length - 1)
  ((List.range (Whi + 1)).find? (fun M0 =>
    (List.range (Whi - M0)).all (fun j => decide (f.getD (M0 + 1 + j) 0 ≤ M0)))).elim Whi id

def excOfF (f : List ℕ) (W deg_pen : ℕ) : ℕ × ℕ :=
  let M0 := m0OfF f W
  let Whi := min W (f.length - 1)
  let best :=
    (List.range (Whi - M0)).foldl (fun acc j =>
      let w := M0 + 1 + j
      let fw := f.getD w 0
      let val := (w - M0) - deg_pen * (M0 - fw)
      max acc val) 0
  (M0, best)

def coupledSideExcessR2 (M_cur M_new W1 W2 m1 m2 : ℕ) (f1 f2 : List ℕ) : ℕ :=
  if M_cur ≤ M_new then 0
  else
    let hi1 := min W1 (f1.length - 1)
    let hi2 := min W2 (f2.length - 1)
    (List.range (hi1 - m1)).foldl (fun acc1 j1 =>
      let s1 := m1 + 1 + j1
      let v21 := f1.getD s1 0
      (List.range (hi2 - m2)).foldl (fun acc2 j2 =>
        let s2 := m2 + 1 + j2
        let v12 := f2.getD s2 0
        let e1 := min M_cur (s1 + v12) - M_new
        let e2 := min M_cur (v21 + s2) - M_new
        max acc2 (e1 + e2)) acc1) (M_cur - M_new)

def insertSortedNat (x : ℕ) (l : List ℕ) : List ℕ :=
  (l.foldr (fun h (acc : List ℕ × List ℕ) =>
    if x < h then (x :: h :: acc.2, h :: acc.2)
    else if x = h then (h :: acc.2, h :: acc.2)
    else (h :: acc.1, h :: acc.2)) ([x], [])).1

def sortDedupNat (xs : List ℕ) : List ℕ :=
  xs.foldl (fun acc x => insertSortedNat x acc) []

def checkLinearIv (a ylo yhi ea eb wA wya wyb lam C P_acc R_c1 mbYz extra_peel bad_tot n_max : ℕ) : Bool :=
  if yhi < ylo then true
  else
    [ylo, yhi].all fun y0 =>
      let n := a + y0
      let val_H := 1000 * (ea * y0 + eb) + lam * (wA + wya * y0 + wyb)
      decide (val_H + P_acc * n + R_c1 < C * (n - 2)) &&
      if n < n_max then
        decide (val_H + mbYz + extra_peel + lam * bad_tot + P_acc * (n + 1) + R_c1 < C * (n - 1)) &&
        decide (val_H + mbYz * (n_max - n) + extra_peel + lam * bad_tot + P_acc * n_max + R_c1 < C * (n_max - 2))
      else true

def mkIntervals (W : ℕ) (pts : List ℕ) : List (ℕ × ℕ) :=
  let st := pts.foldl (fun (acc : ℕ × List (ℕ × ℕ)) p =>
    if acc.1 ≤ p ∧ p ≤ W then (p + 1, acc.2 ++ [(acc.1, p)]) else acc) (1, [(0, 0)])
  if st.1 ≤ W then st.2 ++ [(st.1, W)] else st.2

def kneserIntervals (m d W : ℕ) : List (ℕ × ℕ) :=
  if W = 0 then [(0, 0)]
  else if W ≤ 8 then (0, 0) :: (List.range W).map (fun j => (j + 1, j + 1))
  else
    let L := m + d
    let jumps := (List.range (W - 1)).filterMap fun j =>
      let w := j + 2
      if kappaWin m d (w - 1) (w - 1) + 3 ≤ kappaWin m d w w then some (w - 1) else none
    let base1 := [L / 4, L / 3, (2 * L) / 5, (3 * L) / 7, W - 4, W - 2, W - 1, W] ++ jumps
    let pts1 := sortDedupNat (base1.filter fun x => decide (1 ≤ x ∧ x ≤ W))
    let pts :=
      if pts1.length ≤ 7 then pts1
      else
        let base2 := [L / 4, L / 3, (2 * L) / 5, W - 3, W - 1, W] ++ jumps.take 3
        let must := (sortDedupNat (base2.filter fun x => decide (1 ≤ x ∧ x ≤ W))).take 7
        sortDedupNat (must ++ [W])
    mkIntervals W pts

def kneserWinCapR2 (m d1 d2 W0 W1 : ℕ) : ℕ × ℕ :=
  let B := m - 3
  let ivs0 := kneserIntervals m d1 W0
  let ivs1 := kneserIntervals m d2 W1
  let scan := ivs0.foldl (fun (st : ℕ × List (ℕ × ℕ × ℕ × ℕ)) p0 =>
    let k0 := if 1 ≤ p0.1 then kappaWin m d1 p0.1 p0.1 else 0
    ivs1.foldl (fun (st2 : ℕ × List (ℕ × ℕ × ℕ × ℕ)) p1 =>
      let k1 := if 1 ≤ p1.1 then kappaWin m d2 p1.1 p1.1 else 0
      if 1 ≤ p0.1 ∧ 1 ≤ p1.1 ∧ B < k0 + k1 then
        (st2.1, (p0.1, p0.2, p1.1, p1.2) :: st2.2)
      else
        (max st2.1 (p0.2 + p1.2), st2.2)) st) (0, [])
  let W_cap := scan.1
  let high := scan.2.filter fun c => decide (W_cap < c.2.1 + c.2.2.2)
  let cliques : List (List (ℕ × ℕ × ℕ × ℕ)) :=
    high.foldl (fun cls c =>
      (cls.foldr (fun cl (acc : List (List (ℕ × ℕ × ℕ × ℕ)) × List (List (ℕ × ℕ × ℕ × ℕ))) =>
        if cl.all (fun c2 => decide (B < kappaWin m d1 c.1 c2.1 + kappaWin m d2 c.2.2.1 c2.2.2.1)) then
          ((c :: cl) :: acc.2, cl :: acc.2)
        else (cl :: acc.1, cl :: acc.2)) ([[c]], [])).1) []
  let ex_side := cliques.foldl (fun acc cl =>
    acc + cl.foldl (fun mx c => max mx (c.2.1 + c.2.2.2 - W_cap)) 0) 0
  (min (W0 + W1) W_cap, 2 * ex_side)

def checkCase1R2 (m d1 d2 lam C W W1 W2 P_acc R_c1 delta1 : ℕ) : Bool :=
  let aR := 2 * m - 1 - d1 - d2
  let bR := 2 * m - 2 - d1 - d2
  if m ≤ delta1 ∨ bR < delta1 then true
  else
    let n_max := min (aR + bR) ((m - 1) + aR)
    let a_cap := min (m - 1) aR
    let t_auto := max delta1 ((a_cap + 3) / 2)
    let ts := (List.range (a_cap + 1 - t_auto)).map (fun j => t_auto + j)
    let pA1 := excOfF (getF m d1 (delta1 - 1) false) W1 (delta1 - 1)
    let pA2 := excOfF (getF m d2 (delta1 - 1) false) W2 (delta1 - 1)
    let M0A_K := min W (pA1.1 + pA2.1); let exA_K := pA1.2 + pA2.2
    let pY1 := excOfF (getF m d1 (delta1 - 2) false) W1 (delta1 - 1)
    let pY2 := excOfF (getF m d2 (delta1 - 2) false) W2 (delta1 - 1)
    let M0Y_K := min W (pY1.1 + pY2.1); let exY_K := pY1.2 + pY2.2
    let cA0 := if delta1 < t_auto then M0A_K else W
    let cY0 := if delta1 < t_auto then M0Y_K else W
    let wsScan := ts.foldl (fun (st : ℕ × ℕ × List (ℕ × ℕ)) t =>
      let cA := min st.1 (m0OfF (getF m d1 (t - 1) false) W1 + m0OfF (getF m d2 (t - 1) false) W2)
      let cY := min st.2.1 (m0OfF (getF m d1 (t - 2) false) W1 + m0OfF (getF m d2 (t - 2) false) W2)
      (cA, cY, st.2.2 ++ [(cA, cY)])) (cA0, cY0, [])
    let wsPairs := wsScan.2.2
    let deg0 := t_auto - 1
    let noCoreOk : Bool :=
      if delta1 < t_auto then
        let wslope := max M0A_K M0Y_K
        let wconst := exA_K + exY_K
        let p1_hi := min (2 * deg0) n_max
        let p1 := if 2 * delta1 ≤ p1_hi then
          ([2 * delta1, p1_hi].all fun n =>
            decide (1000 * ((n * n) / 4) + lam * (W * n) + P_acc * n + R_c1 < C * (n - 2))) ||
          ([2 * delta1, p1_hi].all fun n =>
            decide (1000 * ((n * n) / 4) + lam * (wslope * n + wconst) + P_acc * n + R_c1 < C * (n - 2)))
          else true
        let n_lo2 := max (2 * delta1) (2 * deg0)
        let p2 := if n_lo2 ≤ n_max then
          ([n_lo2, n_max].all fun n =>
            decide (1000 * (deg0 * (n - deg0)) + lam * (W * n) + P_acc * n + R_c1 < C * (n - 2))) ||
          ([n_lo2, n_max].all fun n =>
            decide (1000 * (deg0 * (n - deg0)) + lam * (wslope * n + wconst) + P_acc * n + R_c1 < C * (n - 2)))
          else true
        p1 && p2
      else true
    if !noCoreOk then false
    else
      let K_lay := ts.length - 1
      (List.range ts.length).all fun r =>
        let tr := ts.getD r 0
        if n_max < 2 * tr then true
        else
          let qA1 := excOfF (getF m d1 (tr - 1) false) W1 (tr - 1)
          let qA2 := excOfF (getF m d2 (tr - 1) false) W2 (tr - 1)
          let M0A_tr := qA1.1 + qA2.1; let exA_tr := qA1.2 + qA2.2
          let qY1 := excOfF (getF m d1 (tr - 2) false) W1 (tr - 1)
          let qY2 := excOfF (getF m d2 (tr - 2) false) W2 (tr - 1)
          let M0Y_tr := qY1.1 + qY2.1; let exY_tr := qY1.2 + qY2.2
          let deg_top := if r = K_lay then a_cap else ts.getD (r + 1) 0 - 1
          let bA0 := if delta1 < t_auto then 1000 * deg0 + lam * M0A_K else 0
          let bY0 := if delta1 < t_auto then 1000 * deg0 + lam * M0Y_K else 0
          let mbA := (List.range r).foldl (fun acc j =>
            max acc (1000 * (ts.getD (j + 1) 0 - 1) + lam * (wsPairs.getD j (W, W)).1)) bA0
          let mbY := (List.range r).foldl (fun acc j =>
            max acc (1000 * (ts.getD (j + 1) 0 - 1) + lam * (wsPairs.getD j (W, W)).2)) bY0
          let badA := if 0 < r then W - (wsPairs.getD (r - 1) (W, W)).1 else if delta1 < t_auto then W - M0A_K else 0
          let badY := if 0 < r then W - (wsPairs.getD (r - 1) (W, W)).2 else if delta1 < t_auto then W - M0Y_K else 0
          let bad_tot := 2 * (badA + badY)
          let extra_peel := (a_cap - tr) * (mbA - mbY)
          (List.range (a_cap + 1 - tr)).all fun ja =>
            let a := tr + ja
            let wA := min (W * a) (M0A_tr * a + exA_tr)
            let y_hi_a := min aR (n_max - a)
            if y_hi_a < tr then true
            else
              let rawCuts := [tr, y_hi_a, y_hi_a + 1]
                ++ (if tr < deg_top + 1 ∧ deg_top + 1 ≤ y_hi_a then [deg_top + 1] else [])
              let cuts := sortDedupNat rawCuts
              (List.range (cuts.length - 1)).all fun ci =>
                let ylo := cuts.getD ci 0
                let yhi := cuts.getD (ci + 1) 0 - 1
                if yhi < ylo then true
                else
                  let ea := if deg_top < a ∧ deg_top + 1 ≤ ylo then deg_top else a
                  let eb := if deg_top < a ∧ deg_top + 1 ≤ ylo then deg_top * (a - deg_top) else 0
                  [(W, 0), (M0Y_tr, exY_tr)].any fun p =>
                    checkLinearIv a ylo yhi ea eb wA p.1 p.2 lam C P_acc R_c1 mbY extra_peel bad_tot n_max

def checkC1ModeR2 (m d1 d2 lam C M_cur W1 W2 P_acc delta : ℕ) (mode : Option ℕ) : Bool :=
  let ps : Option (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    mode.elim (some (C, M_cur, P_acc, 0, delta)) fun M_new =>
      let f1 := getF m d1 (delta - 1) false
      let f2 := getF m d2 (delta - 1) false
      let m1 := m0OfF f1 W1; let m2 := m0OfF f2 W2
      if M_new = min M_cur (m1 + m2) ∧ M_new < M_cur ∧ 0 < delta then
        let ex := coupledSideExcessR2 M_cur M_new W1 W2 m1 m2 f1 f2
        let dp := (lam * ex + delta - 1) / delta
        let dc := (2 * dp + (2 * delta - 3)) / (2 * delta - 2)
        let C1 := C - dc; let P1 := P_acc + dp
        if dc < C ∧ lam * M_new + P1 + 2000 < C1 then
          some (C1, M_new, P1, 2 * lam * ex, (C1 - lam * M_new - P1) / 1000 + 1)
        else none
      else none
  ps.elim false fun p => checkCase1R2 m d1 d2 lam p.1 p.2.1 W1 W2 p.2.2.1 p.2.2.2.1 p.2.2.2.2

def verifyR2Steps (m d1 d2 lam W1 W2 : ℕ)
    (C M_cur P_acc : ℕ) (steps : List (Option ℕ × ℕ)) (term : Option (Option ℕ)) : Bool :=
  (steps.foldr (fun (st : Option ℕ × ℕ) (ih : ℕ → ℕ → ℕ → Bool) => fun C M_cur P_acc =>
    let c1m := st.1
    let M_new := st.2
    if C ≤ lam * M_cur + P_acc + 2000 then false
    else
      let delta := (C - lam * M_cur - P_acc) / 1000 + 1
      if delta < 3 then false
      else if !checkC1ModeR2 m d1 d2 lam C M_cur W1 W2 P_acc delta c1m then false
      else
        let f1 := getF m d1 (delta - 2) true
        let f2 := getF m d2 (delta - 2) true
        let m1 := m0OfF f1 W1; let m2 := m0OfF f2 W2
        if M_new = min M_cur (m1 + m2) ∧ M_new < M_cur then
          let ex := coupledSideExcessR2 M_cur M_new W1 W2 m1 m2 f1 f2
          let dp := (lam * ex + delta - 1) / delta
          let dc := (2 * dp + (2 * m - 3)) / (2 * m - 2)
          if lam * M_new + dp < lam * M_cur ∧ dc < C then
            ih (C - dc) M_new (P_acc + dp)
          else false
        else false)
    (fun C M_cur P_acc =>
      if C ≤ lam * M_cur + P_acc + 2000 then false
      else
        let delta := (C - lam * M_cur - P_acc) / 1000 + 1
        term.elim (decide (m ≤ delta))
          (fun c1m => decide ((m + 3) / 2 ≤ delta) && checkC1ModeR2 m d1 d2 lam C M_cur W1 W2 P_acc delta c1m)))
    C M_cur P_acc

def verifyR2Box (m d1 d2 eFixed W1 W2 : ℕ)
    (wit : Option (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))) : Bool :=
  let target := ((4 * m - 1) * (4 * m - 2) + 2) / 3
  let aR := 2 * m - 1 - d1 - d2
  let yR := 2 * m - 2 - d1 - d2
  let nR := aR + yR
  let E_EG := maxCFreeEG aR yR m
  let kn := kneserWinCapR2 m d1 d2 W1 W2
  wit.elim
    (decide (eFixed + E_EG + nR * (W1 + W2) < target) ||
     decide (eFixed + kn.2 + E_EG + nR * kn.1 < target))
    fun w =>
      let useKn := w.1; let lam := w.2.1; let steps := w.2.2.1; let term := w.2.2.2
      let Wcap := if useKn then kn.1 else W1 + W2
      let eF := if useKn then eFixed + kn.2 else eFixed
      if lam < 1000 ∨ target ≤ eF ∨ nR ≤ 2 then false
      else
        let rhs := lam * (target - eF) - (lam - 1000) * E_EG
        let c1 := if 1 < rhs then (rhs - 1) / nR else 0
        let c2 := if 2 * lam * Wcap + 1 < rhs then (rhs - 2 * lam * Wcap - 1) / (nR - 2) else 0
        let C := max c1 c2
        0 < C && verifyR2Steps m d1 d2 lam W1 W2 C Wcap 0 steps term

/- === `r = 3` Top-1 2-Connected Core Endpoint Verifier -/

def epsAllpairsTop1 (delta u_min a_max y_max : ℕ) : ℕ :=
  ([0, 1].flatMap fun eA =>
    [0, 1].flatMap fun eY =>
      let e := eA + eY
      if e = 0 then []
      else
        let y_lo := max 1 (delta - eY); let y_hi := y_max - eY
        let a_lo := max 1 (delta - eA); let a_hi := a_max - eA
        if y_hi < y_lo ∨ a_hi < a_lo then []
        else
          [a_lo, a_hi].flatMap fun a =>
            [y_lo, y_hi].map fun y =>
              let n1 := a + y
              if n1 ≤ 1 then 0
              else
                let lhs := 1000 * (eA * y + eY * a + eA * eY)
                let base := e * u_min
                if base < lhs then (lhs - base + (n1 - 2)) / (n1 - 1) else 0).foldl max 0

def ValidECBound (eCB : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ (d : ℕ) (_hd1 : 1 ≤ d) (_hd_hi : d ≤ 2 * m - 2),
    let L := m + d
    ∀ G : SimpleGraph (Fin (L + 1) ⊕ Fin L),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i)) →
      (∀ i : Fin L, G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ k : ℕ, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G)) →
      let S : Finset (Fin L) := Finset.univ.filter fun j : Fin L => G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr j)
      let eC := (Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card
      eC ≤ eCB m d S.card

def ValidE12Bound (e12B : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ (d1 d2 : ℕ) (_hd1 : 1 ≤ d1) (_hd12 : d1 ≤ d2) (_hd_hi : d1 + d2 ≤ 2 * m - 2),
    let L1 := m + d1
    let L2 := m + d2
    ∀ G : SimpleGraph (Fin (L1 + L2) ⊕ Fin (L1 + L2)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L1, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L1, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L1); omega⟩)) →
      (∀ i : Fin L2, G.Adj (Sum.inl ⟨L1 + i.val, by omega⟩) (Sum.inr ⟨L1 + i.val, by omega⟩)) →
      (∀ i : Fin L2, G.Adj (Sum.inr ⟨L1 + i.val, by omega⟩)
        (Sum.inl ⟨L1 + (i.val + 1) % L2, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩)) →
      (∀ k : ℕ, m ≤ k → k < L1 → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
        ((p.1.val < L1 ∧ L1 ≤ p.2.val) ∨ (L1 ≤ p.1.val ∧ p.2.val < L1)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ e12B m d1 d2

def R2Data (eCB e12B : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : Prop :=
  ∃ d1 d2 : ℕ, 1 ≤ d1 ∧ d1 ≤ 7 ∧ d1 ≤ d2 ∧ d1 + d2 ≤ 2 * m - 2 ∧
  ∃ W1 W2 : ℕ, W1 ≤ dCSharp m d1 ∧ W2 ≤ dCSharp m d2 ∧ (d1 = d2 → W1 ≤ W2) ∧
  ∃ (R : SimpleGraph (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)))
    (w1 w2 : Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2) → ℕ),
    (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ∧
    (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R)) ∧
    (∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2) ∧
    (4 * m - 1) * (4 * m - 2) ≤ 3 * (eCB m d1 W1 + eCB m d2 W2 +
      e12EdgeBound e12B m d1 d2 W1 W2 +
      (Finset.univ.filter fun p : Fin (2 * m - 1 - d1 - d2) × Fin (2 * m - 2 - d1 - d2) =>
        R.Adj (Sum.inl p.1) (Sum.inr p.2)).card + ∑ v, (w1 v + w2 v)) ∧
    (∀ x y, x ≠ y → ∀ k ℓ : ℕ, 3 ≤ k →
      (∀ j : ℕ, j < k → ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧
        P.length ≤ (if x.isLeft = y.isLeft then 2 * m - 2 else 2 * m - 3)) →
      w1 y ≤ tradeT m d1 k (w1 x) ∧ w2 y ≤ tradeT m d2 k (w2 x)) ∧
    (∀ x y z, x ≠ y → R.Adj x z → R.Adj y z →
      (d1 = 1 → 5 * (w1 x + w1 y) ≤ 4 * (m + d1)) ∧ (d1 = 2 → 3 * (w1 x + w1 y) ≤ 2 * (m + d1)) ∧
      (d2 = 1 → 5 * (w2 x + w2 y) ≤ 4 * (m + d2)) ∧ (d2 = 2 → 3 * (w2 x + w2 y) ≤ 2 * (m + d2))) ∧
    (∀ x y, x ≠ y → x.isLeft = y.isLeft →
      1 ≤ w1 x → 1 ≤ w1 y → 1 ≤ w2 x → 1 ≤ w2 y →
      kappaWin m d1 (w1 x) (w1 y) + kappaWin m d2 (w2 x) (w2 y) ≤ m - 3)


lemma foldl_min_le_of_pw {α : Type} (l : List α) (f g : α → ℕ)
    (hfg : ∀ a ∈ l, f a ≤ g a) :
    ∀ x y, x ≤ y → l.foldl (fun acc a => min acc (f a)) x ≤ l.foldl (fun acc a => min acc (g a)) y := by
  induction l with
  | nil => intro x y h; exact h
  | cons a t ih =>
    intro x y hxy; simp only [List.foldl_cons]
    exact ih (fun b hb => hfg b (by simp [hb])) _ _ (min_le_min hxy (hfg a (by simp)))

lemma find?_range_le_of_imp {n : ℕ} {p q : ℕ → Bool}
    (hpq : ∀ k < n, q k = true → p k = true) :
    (match (List.range n).find? p with | some k => k + 1 | none => n) ≤
    (match (List.range n).find? q with | some k => k + 1 | none => n) := by
  cases hq : (List.range n).find? q with
  | none =>
    cases hp : (List.range n).find? p with
    | none => exact le_refl _
    | some k1 =>
      have hk1 := List.mem_range.mp (List.mem_of_find?_eq_some hp)
      change k1 + 1 ≤ n; omega
  | some k2 =>
    have hk2_mem : k2 < n := List.mem_range.mp (List.mem_of_find?_eq_some hq)
    have hqk2 : q k2 = true := List.find?_some hq
    have hpk2 : p k2 = true := hpq k2 hk2_mem hqk2
    cases hp : (List.range n).find? p with
    | none =>
      exfalso
      have := List.find?_eq_none.mp hp k2 (List.mem_range.mpr hk2_mem)
      simp [hpk2] at this
    | some k1 =>
      -- Show `k1 ≤ k2`: if `k2 < k1`, then `k2` appeared before `k1` in `List.range n`, contradicting `find? p = some k1`!
      rw [List.find?_eq_some_iff_getElem] at hp
      obtain ⟨_, i, hi, hget, hbefore⟩ := hp
      have hi_lt : i < n := by simpa using hi
      have hk1_eq : i = k1 := by simpa [List.getElem_range] using hget
      change k1 + 1 ≤ k2 + 1
      by_contra hgt
      have hk2_lt : k2 < i := by omega
      have hnot := hbefore k2 (by omega)
      simp [List.getElem_range, hpk2] at hnot

lemma minRForQ_mono (L d q w1 w2 : ℕ) (h12 : w1 ≤ w2) :
    minRForQ L d q w1 ≤ minRForQ L d q w2 := by
  unfold minRForQ
  by_cases hw1 : w1 = 0
  · simp [hw1]
  · have hw2 : w2 ≠ 0 := by omega
    simp only [hw1, hw2, ↓reduceIte]
    exact find?_range_le_of_imp fun k _ h => by
      simp only [decide_eq_true_eq] at h ⊢; omega

lemma kappaWin_mono (m d wa1 wa2 wb1 wb2 : ℕ) (hm : 5 ≤ m) (hd : 1 ≤ d)
    (ha : wa1 ≤ wa2) (hb : wb1 ≤ wb2) :
    kappaWin m d wa1 wb1 ≤ kappaWin m d wa2 wb2 := by
  unfold kappaWin
  by_cases h0 : wa1 = 0 ∨ wb1 = 0
  · simp [h0]
  · have h0' : ¬ (wa2 = 0 ∨ wb2 = 0) := by omega
    simp only [h0, h0', ↓reduceIte]
    apply foldl_min_le_of_pw
    · intro q hq
      simp only [List.mem_filterMap, List.mem_range] at hq
      obtain ⟨k, hk, hqeq⟩ := hq
      split_ifs at hqeq with hdiv
      · injection hqeq with hqeq; subst hqeq
        have hqpos : 0 < k + 1 := by omega
        have hqle : k + 1 ≤ m + d := by omega
        have hqh : (k + 1) * ((m + d) / (k + 1)) = m + d := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)
        have h1 := minRForQ_mono (m + d) d (k + 1) wa1 wa2 ha
        have h2 := minRForQ_mono (m + d) d (k + 1) wb1 wb2 hb
        set h := (m + d) / (k + 1)
        have hc_le : min (k + 1) (max ((wa1 + h - 1) / h) (max ((wb1 + h - 1) / h) (minRForQ (m + d) d (k + 1) wa1 + minRForQ (m + d) d (k + 1) wb1 - 1))) ≤
            min (k + 1) (max ((wa2 + h - 1) / h) (max ((wb2 + h - 1) / h) (minRForQ (m + d) d (k + 1) wa2 + minRForQ (m + d) d (k + 1) wb2 - 1))) := by
          apply min_le_min (le_refl _)
          apply max_le_max (Nat.div_le_div_right (by omega))
          apply max_le_max (Nat.div_le_div_right (by omega))
          omega
        -- Show `c ↦ c * h - missBound (k+1) c d` is monotone in `c`!
        have hmono_c : ∀ c1 c2 : ℕ, c1 ≤ c2 → c1 * h - missBound (k + 1) c1 d ≤ c2 * h - missBound (k + 1) c2 d := by
          intro c1 c2 h12
          unfold missBound
          have hspan_dm : (k + 1) * ((d + 3) / (k + 1)) + (d + 3) % (k + 1) = d + 3 := Nat.div_add_mod (d + 3) (k + 1)
          have hrem_lt : (d + 3) % (k + 1) < k + 1 := Nat.mod_lt _ hqpos
          have hh_ge : (d + 3) / (k + 1) + (if 0 < (d + 3) % (k + 1) then 1 else 0) ≤ h := by
            by_cases hr : 0 < (d + 3) % (k + 1)
            · simp only [hr, ↓reduceIte]
              by_contra hlt
              have hle : h ≤ (d + 3) / (k + 1) := by omega
              have : (k + 1) * h ≤ (k + 1) * ((d + 3) / (k + 1)) := Nat.mul_le_mul_left _ hle
              omega
            · simp only [hr, ↓reduceIte, add_zero]
              by_contra hlt
              have hle : h + 1 ≤ (d + 3) / (k + 1) := by omega
              have : (k + 1) * (h + 1) ≤ (k + 1) * ((d + 3) / (k + 1)) := Nat.mul_le_mul_left _ hle
              rw [Nat.mul_add, mul_one] at this; omega
          have hstep : ∀ c : ℕ, c * h - (c * ((d + 3) / (k + 1)) + min c ((d + 3) % (k + 1))) ≤
              (c + 1) * h - ((c + 1) * ((d + 3) / (k + 1)) + min (c + 1) ((d + 3) % (k + 1))) := by
            intro c
            rw [Nat.add_mul, one_mul, Nat.add_mul, one_mul]
            by_cases hcr : c < (d + 3) % (k + 1)
            · have hpos : 0 < (d + 3) % (k + 1) := by omega
              simp only [hpos, ↓reduceIte] at hh_ge
              have hmin1 : min c ((d + 3) % (k + 1)) = c := min_eq_left (by omega)
              have hmin2 : min (c + 1) ((d + 3) % (k + 1)) = c + 1 := min_eq_left (by omega)
              rw [hmin1, hmin2]; omega
            · have hmin1 : min c ((d + 3) % (k + 1)) = (d + 3) % (k + 1) := min_eq_right (by omega)
              have hmin2 : min (c + 1) ((d + 3) % (k + 1)) = (d + 3) % (k + 1) := min_eq_right (by omega)
              rw [hmin1, hmin2]; split_ifs at hh_ge <;> omega
          induction h12 with
          | refl => exact le_refl _
          | @step c2' _ ih => exact ih.trans (hstep c2')
        exact hmono_c _ _ hc_le
    · exact le_refl _

lemma mem_mkIntervals (W : ℕ) (pts : List ℕ) (w : ℕ) (hw : w ≤ W) :
    ∃ p ∈ mkIntervals W pts, p.1 ≤ w ∧ w ≤ p.2 := by
  unfold mkIntervals
  have hinv : ∀ (l : List ℕ) (st : ℕ × List (ℕ × ℕ)),
      st.1 ≤ W + 1 → (∀ x < st.1, ∃ p ∈ st.2, p.1 ≤ x ∧ x ≤ p.2) →
      let st' := l.foldl (fun (acc : ℕ × List (ℕ × ℕ)) p =>
        if acc.1 ≤ p ∧ p ≤ W then (p + 1, acc.2 ++ [(acc.1, p)]) else acc) st
      st'.1 ≤ W + 1 ∧ ∀ x < st'.1, ∃ p ∈ st'.2, p.1 ≤ x ∧ x ≤ p.2 := by
    intro l; induction l with
    | nil => intro st h1 h2; exact ⟨h1, h2⟩
    | cons a t ih =>
      intro st h1 h2; simp only [List.foldl_cons]
      by_cases hcond : st.1 ≤ a ∧ a ≤ W
      · simp only [hcond, ↓reduceIte]
        apply ih (a + 1, st.2 ++ [(st.1, a)]) (by omega)
        intro x hx
        by_cases hx1 : x < st.1
        · obtain ⟨p, hp, hlo, hhi⟩ := h2 x hx1
          exact ⟨p, List.mem_append_left _ hp, hlo, hhi⟩
        · exact ⟨(st.1, a), by simp, by omega, by omega⟩
      · simp only [hcond, ↓reduceIte]
        exact ih st h1 h2
  have hbase := hinv pts (1, [(0, 0)]) (by omega) (fun x hx => ⟨(0, 0), by simp, by omega, by omega⟩)
  dsimp at hbase ⊢
  set st := pts.foldl (fun (acc : ℕ × List (ℕ × ℕ)) p =>
    if acc.1 ≤ p ∧ p ≤ W then (p + 1, acc.2 ++ [(acc.1, p)]) else acc) (1, [(0, 0)])
  by_cases hle : st.1 ≤ W
  · simp only [hle, ↓reduceIte]
    by_cases hw1 : w < st.1
    · obtain ⟨p, hp, hlo, hhi⟩ := hbase.2 w hw1
      exact ⟨p, List.mem_append_left _ hp, hlo, hhi⟩
    · exact ⟨(st.1, W), by simp, by omega, hw⟩
  · simp only [hle, ↓reduceIte]
    exact hbase.2 w (by omega)

lemma mem_kneserIntervals (m d W w : ℕ) (hw : w ≤ W) :
    ∃ p ∈ kneserIntervals m d W, p.1 ≤ w ∧ w ≤ p.2 := by
  unfold kneserIntervals
  by_cases h0 : W = 0
  · subst h0; simp only [↓reduceIte]; exact ⟨(0, 0), by simp, by omega, by omega⟩
  · by_cases h8 : W ≤ 8
    · simp only [h0, h8, ↓reduceIte]
      by_cases hw0 : w = 0
      · exact ⟨(0, 0), by simp, by omega, by omega⟩
      · refine ⟨(w, w), List.mem_cons_of_mem _ ?_, le_refl _, le_refl _⟩
        simp only [List.mem_map, List.mem_range]
        exact ⟨w - 1, by omega, Prod.ext (by omega) (by omega)⟩
    · simp only [h0, h8, ↓reduceIte]
      exact mem_mkIntervals W _ w hw

-- Generic clique-cover placement invariant for `kneserWinCapR3` (and reusable for R2!)
lemma foldl_place_inv {α : Type} (conf : α → α → Bool)
    (hconf_sym : ∀ a b, conf a b = conf b a)
    (place : List (List α) → α → List (List α))
    (h_nil : ∀ c, place [] c = [[c]])
    (h_cons : ∀ cl rest c, place (cl :: rest) c =
      if cl.all (fun c2 => conf c c2) then (c :: cl) :: rest else cl :: place rest c)
    (l : List α) :
    let cliques := l.foldl place []
    (∀ c ∈ l, ∃ cl ∈ cliques, c ∈ cl) ∧
    (∀ cl ∈ cliques, ∀ c1 ∈ cl, ∀ c2 ∈ cl, c1 = c2 ∨ conf c1 c2 = true) := by
  have hstep : ∀ (cls : List (List α)) (c : α),
      (∀ cl ∈ cls, ∀ c1 ∈ cl, ∀ c2 ∈ cl, c1 = c2 ∨ conf c1 c2 = true) →
      (∃ cl ∈ place cls c, c ∈ cl) ∧
      (∀ cl ∈ cls, ∀ x ∈ cl, ∃ cl' ∈ place cls c, x ∈ cl') ∧
      (∀ cl ∈ place cls c, ∀ c1 ∈ cl, ∀ c2 ∈ cl, c1 = c2 ∨ conf c1 c2 = true) := by
    intro cls; induction cls with
    | nil =>
      intro c _
      rw [h_nil]
      refine ⟨⟨[c], by simp, by simp⟩, fun _ h => by simp at h, ?_⟩
      intro cl hcl c1 hc1 c2 hc2
      simp only [List.mem_singleton] at hcl; subst hcl
      simp only [List.mem_singleton] at hc1 hc2; left; rw [hc1, hc2]
    | cons cl rest ih =>
      intro c hcls
      rw [h_cons]
      by_cases hall : cl.all (fun c2 => conf c c2) = true
      · simp only [hall, ↓reduceIte]
        refine ⟨⟨c :: cl, by simp, by simp⟩, ?_, ?_⟩
        · intro cl0 hcl0 x hx
          simp only [List.mem_cons] at hcl0
          rcases hcl0 with rfl | hrest
          · exact ⟨c :: cl0, by simp, by simp [hx]⟩
          · exact ⟨cl0, by simp [hrest], hx⟩
        · intro cl0 hcl0 c1 hc1 c2 hc2
          simp only [List.mem_cons] at hcl0
          rcases hcl0 with rfl | hrest
          · simp only [List.mem_cons] at hc1 hc2
            rcases hc1 with rfl | hc1' <;> rcases hc2 with rfl | hc2'
            · exact Or.inl rfl
            · exact Or.inr (List.all_eq_true.mp hall c2 hc2')
            · exact Or.inr (by rw [hconf_sym]; exact List.all_eq_true.mp hall c1 hc1')
            · exact hcls cl (by simp) c1 hc1' c2 hc2'
          · exact hcls cl0 (by simp [hrest]) c1 hc1 c2 hc2
      · simp only [hall, ↓reduceIte]
        obtain ⟨h1, h2, h3⟩ := ih c (fun cl0 h => hcls cl0 (by simp [h]))
        refine ⟨?_, ?_, ?_⟩
        · obtain ⟨cl', hcl', hc'⟩ := h1; exact ⟨cl', by simp [hcl'], hc'⟩
        · intro cl0 hcl0 x hx
          simp only [List.mem_cons] at hcl0
          rcases hcl0 with rfl | hrest
          · exact ⟨cl0, by simp, hx⟩
          · obtain ⟨cl', hcl', hx'⟩ := h2 cl0 hrest x hx
            exact ⟨cl', by simp [hcl'], hx'⟩
        · intro cl0 hcl0 c1 hc1 c2 hc2
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hcl0
          rcases hcl0 with rfl | hrest
          · exact hcls cl0 (by simp) c1 hc1 c2 hc2
          · exact h3 cl0 hrest c1 hc1 c2 hc2
  have hfold : ∀ (l : List α) (cls : List (List α)),
      (∀ cl ∈ cls, ∀ c1 ∈ cl, ∀ c2 ∈ cl, c1 = c2 ∨ conf c1 c2 = true) →
      (∀ cl ∈ cls, ∀ x ∈ cl, ∃ cl' ∈ l.foldl place cls, x ∈ cl') ∧
      (∀ c ∈ l, ∃ cl' ∈ l.foldl place cls, c ∈ cl') ∧
      (∀ cl ∈ l.foldl place cls, ∀ c1 ∈ cl, ∀ c2 ∈ cl, c1 = c2 ∨ conf c1 c2 = true) := by
    intro l; induction l with
    | nil => intro cls h; exact ⟨fun cl hcl x hx => ⟨cl, hcl, hx⟩, fun _ hc => by simp at hc, h⟩
    | cons x t ih =>
      intro cls hcls; simp only [List.foldl_cons]
      obtain ⟨hx_in, hprev, hvalid⟩ := hstep cls x hcls
      obtain ⟨ht_prev, ht_in, ht_valid⟩ := ih (place cls x) hvalid
      refine ⟨?_, ?_, ht_valid⟩
      · intro cl hcl z hz
        obtain ⟨cl1, hcl1, hz1⟩ := hprev cl hcl z hz
        exact ht_prev cl1 hcl1 z hz1
      · intro c hc; simp only [List.mem_cons] at hc
        rcases hc with rfl | hct
        · obtain ⟨cl1, hcl1, hx1⟩ := hx_in
          exact ht_prev cl1 hcl1 c hx1
        · exact ht_in c hct
  obtain ⟨_, h1, h2⟩ := hfold l [] (fun _ h => by simp at h)
  exact ⟨h1, h2⟩

def placeList {α : Type} (conf : α → α → Bool) (c : α) : List (List α) → List (List α)
  | [] => [[c]]
  | cl :: rest => if cl.all (fun c2 => conf c c2) then (c :: cl) :: rest else cl :: placeList conf c rest

lemma foldl_max_ge {α : Type} (l : List α) (f : α → ℕ) (init : ℕ) :
    (init ≤ l.foldl (fun mx c => max mx (f c)) init) ∧
    (∀ c ∈ l, f c ≤ l.foldl (fun mx c => max mx (f c)) init) := by
  induction l generalizing init with
  | nil => exact ⟨le_refl _, fun _ h => by simp at h⟩
  | cons a t ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (max init (f a))
    refine ⟨le_trans (le_max_left _ _) h1, fun c hc => ?_⟩
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hct
    · exact le_trans (le_max_right _ _) h1
    · exact h2 c hct

lemma getD_map_range {n : ℕ} (f : ℕ → ℕ) (i : ℕ) (hi : i < n) :
    ((List.range n).map f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]

lemma symStep_len (dmax : ℕ) (f : List ℕ) : (symStep dmax f).length = dmax + 1 := by
  simp [symStep]

lemma getF_len (m d k : ℕ) (y0_del : Bool) : (getF m d k y0_del).length = dCSharp m d + 1 := by
  simp [getF, symStep_len]

lemma foldl_sym_ge (f : List ℕ) (s1 hi target : ℕ) (h1 : 1 ≤ target) (h2 : target ≤ hi)
    (hcond : s1 ≤ f.getD target 0) :
    target ≤ ((List.range hi).map (· + 1)).foldl (fun acc s2 => if s1 ≤ f.getD s2 0 then s2 else acc) 0 := by
  have hgen : ∀ (n : ℕ), target ≤ n →
      target ≤ ((List.range n).map (· + 1)).foldl (fun acc s2 => if s1 ≤ f.getD s2 0 then s2 else acc) 0 := by
    intro n; induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro hle
      rw [List.range_succ, List.map_append, List.foldl_append, List.map_singleton, List.foldl_cons, List.foldl_nil]
      by_cases heq : target = n + 1
      · subst heq; simp only [hcond, ↓reduceIte]; exact le_refl _
      · have hlt : target ≤ n := by omega
        have hprev := ih hlt
        split_ifs <;> omega
  exact hgen hi h2

lemma symStep_sound {α : Type} {dmax : ℕ} {f : List ℕ} {P : α → α → Prop} {w : α → ℕ}
    (hsym : ∀ x y, P x y → P y x)
    (hcap : ∀ x, w x ≤ dmax)
    (hf : ∀ x y, P x y → w y ≤ f.getD (w x) 0) :
    ∀ x y, P x y → w y ≤ (symStep dmax f).getD (w x) 0 := by
  intro x y hxy
  unfold symStep
  rw [getD_map_range _ (w x) (by have := hcap x; omega)]
  by_cases hwx : w x = 0
  · simp [hwx, hcap y]
  · simp only [hwx, ↓reduceIte]
    by_cases hwy : w y = 0
    · omega
    · exact foldl_sym_ge f (w x) (f.getD (w x) 0) (w y) (by omega) (hf x y hxy) (hf y x (hsym x y hxy))

lemma getF_false_sound {α : Type} {m d k : ℕ} {P : α → α → Prop} {w : α → ℕ}
    (hsym : ∀ x y, P x y → P y x)
    (hcap : ∀ x, w x ≤ dCSharp m d)
    (htrade : 3 ≤ k → ∀ x y, P x y → w y ≤ tradeT m d k (w x)) :
    ∀ x y, P x y → w y ≤ (getF m d k false).getD (w x) 0 := by
  have hf0 : ∀ x y, P x y → w y ≤ (((List.range (dCSharp m d + 1)).map fun s1 =>
      if s1 = 0 then dCSharp m d
      else if k < 3 then dCSharp m d else tradeT m d k s1)).getD (w x) 0 := by
    intro x y hxy
    rw [getD_map_range _ (w x) (by have := hcap x; omega)]
    by_cases h0 : w x = 0
    · simp [h0, hcap y]
    · by_cases hk : k < 3
      · simp [h0, hk, hcap y]
      · simp only [h0, hk, ↓reduceIte]; exact htrade (by omega) x y hxy
  unfold getF; simp only [Bool.false_eq_true, ↓reduceIte]
  exact symStep_sound hsym hcap (symStep_sound hsym hcap hf0)

lemma m0OfF_le (f : List ℕ) (W : ℕ) : m0OfF f W ≤ min W (f.length - 1) := by
  unfold m0OfF
  dsimp only
  cases hf : (List.range (min W (f.length - 1) + 1)).find? (fun M0 =>
      (List.range (min W (f.length - 1) - M0)).all (fun j => decide (f.getD (M0 + 1 + j) 0 ≤ M0))) with
  | none => exact le_refl _
  | some M0 =>
    have hlt := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    change M0 ≤ min W (f.length - 1); omega

lemma m0OfF_sound (f : List ℕ) (W s : ℕ) (hgt : m0OfF f W < s) (hle : s ≤ min W (f.length - 1)) :
    f.getD s 0 ≤ m0OfF f W := by
  unfold m0OfF at hgt ⊢
  dsimp only at hgt ⊢
  cases hf : (List.range (min W (f.length - 1) + 1)).find? (fun M0 =>
      (List.range (min W (f.length - 1) - M0)).all (fun j => decide (f.getD (M0 + 1 + j) 0 ≤ M0))) with
  | none => rw [hf] at hgt; simp only [Option.elim_none] at hgt; omega
  | some M0 =>
    rw [hf] at hgt
    simp only [Option.elim_some, id_eq] at hgt ⊢
    have hok := List.find?_some hf
    have h1 := List.all_eq_true.mp hok (s - M0 - 1) (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq] at h1
    rwa [show M0 + 1 + (s - M0 - 1) = s by omega] at h1

lemma at_most_one_above_m0 {α : Type} [DecidableEq α] {S : Finset α} {w : α → ℕ} {f : List ℕ} {W : ℕ}
    (hW : ∀ x ∈ S, w x ≤ min W (f.length - 1))
    (hf : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → w y ≤ f.getD (w x) 0) :
    (S.filter fun x => m0OfF f W < w x).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  by_contra hne
  have hx' := mem_filter.mp hx; have hy' := mem_filter.mp hy
  have h1 := hf x hx'.1 y hy'.1 hne
  have h2 := m0OfF_sound f W (w x) hx'.2 (hW x hx'.1)
  omega

lemma excOfF_sound {α : Type} [DecidableEq α] {S : Finset α} {w : α → ℕ} {f : List ℕ} {W deg_pen : ℕ}
    (hcard : deg_pen + 1 ≤ S.card)
    (hW : ∀ x ∈ S, w x ≤ min W (f.length - 1))
    (hf : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → w y ≤ f.getD (w x) 0) :
    ∑ x ∈ S, w x ≤ (excOfF f W deg_pen).1 * S.card + (excOfF f W deg_pen).2 := by
  let M0 := m0OfF f W
  let ex := (excOfF f W deg_pen).2
  change ∑ x ∈ S, w x ≤ M0 * S.card + ex
  by_cases hall : ∀ x ∈ S, w x ≤ M0
  · calc ∑ x ∈ S, w x ≤ ∑ _x ∈ S, M0 := Finset.sum_le_sum hall
      _ = S.card * M0 := by simp
      _ ≤ M0 * S.card + ex := by rw [Nat.mul_comm]; omega
  · push_neg at hall
    obtain ⟨x0, hx0, hgt⟩ := hall
    have hother : ∀ y ∈ S.erase x0, w y ≤ f.getD (w x0) 0 := by
      intro y hy; exact hf x0 hx0 y (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm
    have hfx_le : f.getD (w x0) 0 ≤ M0 := m0OfF_sound f W (w x0) hgt (hW x0 hx0)
    have hsum : ∑ x ∈ S, w x ≤ w x0 + (S.card - 1) * f.getD (w x0) 0 := by
      rw [← Finset.add_sum_erase S w hx0]
      have h2 : ∑ y ∈ S.erase x0, w y ≤ ∑ _y ∈ S.erase x0, f.getD (w x0) 0 := Finset.sum_le_sum hother
      simp only [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hx0] at h2
      omega
    have hex_ge : (w x0 - M0) - deg_pen * (M0 - f.getD (w x0) 0) ≤ ex := by
      have hj : w x0 - M0 - 1 ∈ List.range (min W (f.length - 1) - M0) :=
        List.mem_range.mpr (by have := hW x0 hx0; omega)
      have hge := (foldl_max_ge (List.range (min W (f.length - 1) - M0))
        (fun j => ((M0 + 1 + j) - M0) - deg_pen * (M0 - f.getD (M0 + 1 + j) 0)) 0).2 _ hj
      rwa [show M0 + 1 + (w x0 - M0 - 1) = w x0 by omega] at hge
    have hmul : deg_pen * (M0 - f.getD (w x0) 0) ≤ (S.card - 1) * (M0 - f.getD (w x0) 0) :=
      Nat.mul_le_mul_right _ (by omega)
    have hmul_sub : (S.card - 1) * M0 - (S.card - 1) * f.getD (w x0) 0 = (S.card - 1) * (M0 - f.getD (w x0) 0) := by
      rw [Nat.mul_sub]
    have hmul_le : (S.card - 1) * f.getD (w x0) 0 ≤ (S.card - 1) * M0 := Nat.mul_le_mul_left _ hfx_le
    have hcard_mul : M0 * S.card = M0 + (S.card - 1) * M0 := by
      have : S.card = 1 + (S.card - 1) := by omega
      conv_lhs => rw [this, Nat.mul_add, Nat.mul_one, Nat.mul_comm]
    omega

/-! === Part 3: Graph Helpers (`bipEdgesIn`, Degeneracy, 2-Conn `t_auto`-Core, `BipGHLM` Wrapper) -/

lemma bipEdgesIn_le_sides {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) (S : Finset (Fin a ⊕ Fin b)) :
    let SL := S.filter (·.isLeft)
    let SR := S.filter (·.isRight)
    bipEdgesIn G S ≤ SL.card * SR.card := by
  intro SL SR
  unfold bipEdgesIn
  have hcard : SL.card * SR.card = (Finset.univ.filter fun p : Fin a × Fin b => Sum.inl p.1 ∈ S ∧ Sum.inr p.2 ∈ S).card := by
    have hL : SL.card = (Finset.univ.filter fun x : Fin a => Sum.inl x ∈ S).card := by
      apply Finset.card_bij (fun v hv => match v with | Sum.inl x => x | Sum.inr _ => ⟨0, by
        have := (mem_filter.mp hv).2; simp at this⟩)
      · intro v hv; cases v with
        | inl x => simp only [SL, mem_filter, mem_univ, true_and] at hv ⊢; exact hv.1
        | inr y => simp [SL] at hv
      · intro u hu v hv heq; cases u <;> cases v <;> simp [SL] at hu hv heq ⊢; exact heq
      · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx
        exact ⟨Sum.inl x, by simp [SL, hx], rfl⟩
    have hR : SR.card = (Finset.univ.filter fun y : Fin b => Sum.inr y ∈ S).card := by
      apply Finset.card_bij (fun v hv => match v with | Sum.inr y => y | Sum.inl _ => ⟨0, by
        have := (mem_filter.mp hv).2; simp at this⟩)
      · intro v hv; cases v with
        | inr y => simp only [SR, mem_filter, mem_univ, true_and] at hv ⊢; exact hv.1
        | inl x => simp [SR] at hv
      · intro u hu v hv heq; cases u <;> cases v <;> simp [SR] at hu hv heq ⊢; exact heq
      · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy
        exact ⟨Sum.inr y, by simp [SR, hy], rfl⟩
    rw [hL, hR, ← Finset.card_product]
    congr 1; ext p; simp [Finset.mem_product]
  rw [hcard]
  exact Finset.card_le_card fun p hp => by simp only [mem_filter, mem_univ, true_and] at hp ⊢; exact ⟨hp.1, hp.2.1⟩

lemma bipEdgesIn_le_rect {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) (S : Finset (Fin a ⊕ Fin b)) :
    bipEdgesIn G S ≤ a * b := by
  unfold bipEdgesIn
  calc _ ≤ (Finset.univ : Finset (Fin a × Fin b)).card := Finset.card_filter_le _ _
    _ = a * b := by simp

lemma bipEdgesIn_le_sq_div4 {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) (S : Finset (Fin a ⊕ Fin b)) :
    bipEdgesIn G S ≤ (S.card * S.card) / 4 := by
  let SL := S.filter (·.isLeft); let SR := S.filter (·.isRight)
  have h1 : bipEdgesIn G S ≤ SL.card * SR.card := bipEdgesIn_le_sides G S
  have hsum : SL.card + SR.card = S.card := by
    have hdisj : Disjoint SL SR := by
      rw [Finset.disjoint_left]; intro v h1 h2; cases v <;> simp [SL, SR] at h1 h2
    have hu : SL ∪ SR = S := by ext v; cases v <;> simp [SL, SR]
    rw [← Finset.card_union_of_disjoint hdisj, hu]
  have h4 : 4 * (SL.card * SR.card) ≤ S.card * S.card := by
    rw [← hsum]
    have hsq : (SL.card - SR.card : ℤ) ^ 2 ≥ 0 := sq_nonneg _
    zify; nlinarith
  omega

lemma bipEdgesIn_erase {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (hG : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (S : Finset (Fin a ⊕ Fin b)) (v : Fin a ⊕ Fin b) (hv : v ∈ S) :
    bipEdgesIn G S = bipEdgesIn G (S.erase v) + (S.filter (G.Adj v)).card := by
  unfold bipEdgesIn
  cases v with
  | inl x =>
    let A := Finset.univ.filter fun p : Fin a × Fin b =>
      Sum.inl p.1 ∈ S.erase (Sum.inl x) ∧ Sum.inr p.2 ∈ S.erase (Sum.inl x) ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
    let B := Finset.univ.filter fun p : Fin a × Fin b =>
      p.1 = x ∧ Sum.inr p.2 ∈ S ∧ G.Adj (Sum.inl x) (Sum.inr p.2)
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [A, B, mem_filter, mem_univ, true_and, mem_erase] at hp1 hp2
      exact hp1.1.1 (congrArg Sum.inl hp2.1)
    have hu : A ∪ B = Finset.univ.filter fun p : Fin a × Fin b =>
        Sum.inl p.1 ∈ S ∧ Sum.inr p.2 ∈ S ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2) := by
      ext p; simp only [mem_union, A, B, mem_filter, mem_univ, true_and, mem_erase]
      constructor
      · rintro (⟨⟨_, h1⟩, ⟨_, h2⟩, h3⟩ | ⟨rfl, h2, h3⟩)
        · exact ⟨h1, h2, h3⟩
        · exact ⟨hv, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        by_cases hx : p.1 = x
        · right; subst hx; exact ⟨rfl, h2, h3⟩
        · left; exact ⟨⟨fun h => hx (Sum.inl.inj h), h1⟩, ⟨by simp, h2⟩, h3⟩
    have hB : B.card = (S.filter (G.Adj (Sum.inl x))).card := by
      apply Finset.card_bij (fun p _ => Sum.inr p.2)
      · intro p hp; simp only [B, mem_filter, mem_univ, true_and] at hp ⊢; exact ⟨hp.2.1, hp.2.2⟩
      · intro p1 hp1 p2 hp2 heq; simp only [B, mem_filter, mem_univ, true_and] at hp1 hp2
        exact Prod.ext (hp1.1.trans hp2.1.symm) (Sum.inr.inj heq)
      · intro w hw; simp only [mem_filter] at hw
        cases w with
        | inl x' => exfalso; have := hG _ _ hw.2; simp at this
        | inr y => exact ⟨(x, y), by simp [B, hw.1, hw.2], rfl⟩
    rw [← hu, Finset.card_union_of_disjoint hdisj, hB]
  | inr y =>
    let A := Finset.univ.filter fun p : Fin a × Fin b =>
      Sum.inl p.1 ∈ S.erase (Sum.inr y) ∧ Sum.inr p.2 ∈ S.erase (Sum.inr y) ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
    let B := Finset.univ.filter fun p : Fin a × Fin b =>
      Sum.inl p.1 ∈ S ∧ p.2 = y ∧ G.Adj (Sum.inl p.1) (Sum.inr y)
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [A, B, mem_filter, mem_univ, true_and, mem_erase] at hp1 hp2
      exact hp1.2.1.1 (congrArg Sum.inr hp2.2.1)
    have hu : A ∪ B = Finset.univ.filter fun p : Fin a × Fin b =>
        Sum.inl p.1 ∈ S ∧ Sum.inr p.2 ∈ S ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2) := by
      ext p; simp only [mem_union, A, B, mem_filter, mem_univ, true_and, mem_erase]
      constructor
      · rintro (⟨⟨_, h1⟩, ⟨_, h2⟩, h3⟩ | ⟨h1, rfl, h3⟩)
        · exact ⟨h1, h2, h3⟩
        · exact ⟨h1, hv, h3⟩
      · rintro ⟨h1, h2, h3⟩
        by_cases hy : p.2 = y
        · right; subst hy; exact ⟨h1, rfl, h3⟩
        · left; exact ⟨⟨by simp, h1⟩, ⟨fun h => hy (Sum.inr.inj h), h2⟩, h3⟩
    have hB : B.card = (S.filter (G.Adj (Sum.inr y))).card := by
      apply Finset.card_bij (fun p _ => Sum.inl p.1)
      · intro p hp; simp only [B, mem_filter, mem_univ, true_and] at hp ⊢; exact ⟨hp.1, hp.2.2.symm⟩
      · intro p1 hp1 p2 hp2 heq; simp only [B, mem_filter, mem_univ, true_and] at hp1 hp2
        exact Prod.ext (Sum.inl.inj heq) (hp1.2.1.trans hp2.2.1.symm)
      · intro w hw; simp only [mem_filter] at hw
        cases w with
        | inr y' => exfalso; have := hG _ _ hw.2; simp at this
        | inl x => exact ⟨(x, y), by simp [B, hw.1, hw.2.symm], rfl⟩
    rw [← hu, Finset.card_union_of_disjoint hdisj, hB]

lemma degen_edges_le {a b d : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (hG : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (H : Finset (Fin a ⊕ Fin b))
    (hdeg : ∀ S ⊆ H, S.Nonempty → ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ d)
    (h2d : 2 * d ≤ H.card) :
    bipEdgesIn G H ≤ d * (H.card - d) := by
  induction hn : H.card generalizing H with
  | zero =>
    have h0 : H = ∅ := Finset.card_eq_zero.mp hn
    subst h0; simp [bipEdgesIn]
  | succ n ih =>
    by_cases hbase : n + 1 = 2 * d
    · have hsq := bipEdgesIn_le_sq_div4 G H
      rw [hn, hbase] at hsq
      rw [hbase]
      have : (2 * d) * (2 * d) / 4 = d * d := by
        rw [show 2 * d * (2 * d) = 4 * (d * d) by ring, Nat.mul_div_right _ (by omega)]
      have hsub : 2 * d - d = d := by omega
      rw [hsub]; omega
    · obtain ⟨v, hv, hdv⟩ := hdeg H (Subset.refl _) (Finset.card_pos.mp (by omega))
      have her := bipEdgesIn_erase G hG H v hv
      have hcard' : (H.erase v).card = n := by rw [Finset.card_erase_of_mem hv, hn]; omega
      have hih := ih (H.erase v) (fun S hS => hdeg S (hS.trans (Finset.erase_subset _ _))) (by omega) hcard'
      rw [her, hcard'] at *
      have : d * (n - d) + d = d * (n + 1 - d) := by
        rw [show n + 1 - d = (n - d) + 1 by omega, Nat.mul_add, mul_one]
      omega

lemma ghlm_same_side_in_H {a b k : ℕ} (hk : 1 ≤ k) (hGHLM : BipGHLM)
    (G : SimpleGraph (Fin a ⊕ Fin b))
    (hG : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (H : Finset (Fin a ⊕ Fin b))
    (hHcard : 3 ≤ H.card)
    (hconn : (G.induce (H : Set (Fin a ⊕ Fin b))).Connected ∧
      ∀ z : (H : Set (Fin a ⊕ Fin b)), ((G.induce (H : Set (Fin a ⊕ Fin b))).induce {w | w ≠ z}).Connected)
    (hdeg : ∀ v ∈ H, k + 1 ≤ (H.filter (G.Adj v)).card)
    (x y : Fin a ⊕ Fin b) (hx : x ∈ H) (hy : y ∈ H) (hxy : x ≠ y) (hsame : x.isLeft = y.isLeft) :
    ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k →
      ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧ ∀ v ∈ P.support, v ∈ H := by
  let HL := H.filter (·.isLeft); let HR := H.filter (·.isRight)
  have hsum : HL.card + HR.card = H.card := by
    have hdisj : Disjoint HL HR := by rw [Finset.disjoint_left]; intro v h1 h2; cases v <;> simp [HL, HR] at h1 h2
    have hu : HL ∪ HR = H := by ext v; cases v <;> simp [HL, HR]
    rw [← Finset.card_union_of_disjoint hdisj, hu]
  let eL : Fin HL.card ≃ HL := (Fintype.equivFinOfCardEq (Fintype.card_coe HL)).symm
  let eR : Fin HR.card ≃ HR := (Fintype.equivFinOfCardEq (Fintype.card_coe HR)).symm
  let φ : Fin HL.card ⊕ Fin HR.card ≃ H :=
    { toFun := fun s => match s with
        | Sum.inl i => ⟨(eL i).1, (mem_filter.mp (eL i).2).1⟩
        | Sum.inr j => ⟨(eR j).1, (mem_filter.mp (eR j).2).1⟩
      invFun := fun ⟨v, hv⟩ =>
        if hL : v.isLeft then Sum.inl (eL.symm ⟨v, mem_filter.mpr ⟨hv, hL⟩⟩)
        else Sum.inr (eR.symm ⟨v, mem_filter.mpr ⟨hv, by cases v <;> simp_all⟩⟩)
      left_inv := fun s => by
        cases s with
        | inl i =>
          have hL : (eL i).1.isLeft = true := (mem_filter.mp (eL i).2).2
          simp [hL]
        | inr j =>
          have hR : (eR j).1.isRight = true := (mem_filter.mp (eR j).2).2
          have hL : ¬ ((eR j).1.isLeft = true) := by cases h' : (eR j).1 <;> simp_all
          simp [hL]
      right_inv := fun ⟨v, hv⟩ => by
        by_cases hL : v.isLeft <;> simp [hL] }
  let G' : SimpleGraph (Fin HL.card ⊕ Fin HR.card) := (G.induce (H : Set (Fin a ⊕ Fin b))).comap φ
  have hG' : ∀ u v, G'.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
    intro u v huv
    cases u with
    | inl i1 =>
      cases v with
      | inl i2 =>
        simp only [G', φ, SimpleGraph.comap_adj, SimpleGraph.induce_adj] at huv
        exfalso; have h1 := (mem_filter.mp (eL i1).2).2; have h2 := (mem_filter.mp (eL i2).2).2
        rcases hG _ _ huv with ⟨_, h⟩ | ⟨h, _⟩
        · cases h1e : (eL i1).1 <;> cases h2e : (eL i2).1 <;> simp_all
        · cases h1e : (eL i1).1 <;> cases h2e : (eL i2).1 <;> simp_all
      | inr _ => exact Or.inl ⟨rfl, rfl⟩
    | inr j1 =>
      cases v with
      | inl _ => exact Or.inr ⟨rfl, rfl⟩
      | inr j2 =>
        simp only [G', φ, SimpleGraph.comap_adj, SimpleGraph.induce_adj] at huv
        exfalso; have h1 := (mem_filter.mp (eR j1).2).2; have h2 := (mem_filter.mp (eR j2).2).2
        rcases hG _ _ huv with ⟨h, _⟩ | ⟨_, h⟩
        · cases h1e : (eR j1).1 <;> cases h2e : (eR j2).1 <;> simp_all
        · cases h1e : (eR j1).1 <;> cases h2e : (eR j2).1 <;> simp_all
  let x' := φ.symm ⟨x, hx⟩; let y' := φ.symm ⟨y, hy⟩
  have hxy' : x' ≠ y' := fun h => hxy (congrArg Subtype.val (φ.symm.injective h))
  have hnadj : ¬ G'.Adj x' y' := by
    intro hadj
    change G.Adj (φ x').1 (φ y').1 at hadj
    simp only [x', y', Equiv.apply_symm_apply] at hadj
    rcases hG x y hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases x <;> cases y <;> simp_all
  have hG'_conn : G'.Connected ∧ ∀ v, (G'.induce {w | w ≠ v}).Connected := by
    constructor
    · haveI : Nonempty (Fin HL.card ⊕ Fin HR.card) := ⟨x'⟩
      rw [SimpleGraph.connected_iff_exists_forall_reachable] at hconn ⊢
      obtain ⟨u0, hu0⟩ := hconn.1
      refine ⟨φ.symm u0, fun w => ?_⟩
      obtain ⟨p⟩ := hu0 (φ w)
      have hw : G'.Walk (φ.symm u0) (φ.symm (φ w)) := p.map ⟨φ.symm, fun {a1 a2} h => by
        show G.Adj (φ (φ.symm a1)).1 (φ (φ.symm a2)).1; simpa using h⟩
      rw [φ.symm_apply_apply] at hw; exact ⟨hw⟩
    · intro v
      have hcv := hconn.2 (φ v)
      let e : {w : Fin HL.card ⊕ Fin HR.card | w ≠ v} ≃ {w : (H : Set (Fin a ⊕ Fin b)) | w ≠ φ v} :=
        { toFun := fun ⟨w, hw⟩ => ⟨φ w, fun h => hw (φ.injective h)⟩
          invFun := fun ⟨w, hw⟩ => ⟨φ.symm w, fun h => hw (by rw [← h, φ.apply_symm_apply])⟩
          left_inv := fun ⟨w, _⟩ => Subtype.ext (φ.symm_apply_apply w)
          right_inv := fun ⟨w, _⟩ => Subtype.ext (φ.apply_symm_apply w) }
      haveI : Nonempty {w : (H : Set (Fin a ⊕ Fin b)) | w ≠ φ v} := hcv.nonempty
      haveI : Nonempty {w : Fin HL.card ⊕ Fin HR.card | w ≠ v} := ⟨e.symm (Classical.arbitrary _)⟩
      rw [SimpleGraph.connected_iff_exists_forall_reachable] at hcv ⊢
      obtain ⟨u0, hu0⟩ := hcv
      refine ⟨e.symm u0, fun w => ?_⟩
      obtain ⟨p⟩ := hu0 (e w)
      have hw : (G'.induce {w | w ≠ v}).Walk (e.symm u0) (e.symm (e w)) :=
        p.map ⟨e.symm, fun {a1 a2} h => by
          show G.Adj (φ (e.symm a1).1).1 (φ (e.symm a2).1).1
          simpa [e] using h⟩
      rw [e.symm_apply_apply] at hw; exact ⟨hw⟩
  have hGxy_conn : (G' ⊔ SimpleGraph.fromEdgeSet {s(x', y')}).Connected ∧
      ∀ v, ((G' ⊔ SimpleGraph.fromEdgeSet {s(x', y')}).induce {w | w ≠ v}).Connected := by
    have hle : G' ≤ G' ⊔ SimpleGraph.fromEdgeSet {s(x', y')} := le_sup_left
    constructor
    · exact hG'_conn.1.mono hle
    · intro v; exact (hG'_conn.2 v).mono (fun _ _ h => hle h)
  have hdeg' : ∀ v, v ≠ x' → v ≠ y' → k + 1 ≤ (Finset.univ.filter fun w => G'.Adj v w).card := by
    intro v _ _
    have hcard_eq : (Finset.univ.filter fun w => G'.Adj v w).card = (H.filter (G.Adj (φ v).1)).card := by
      apply Finset.card_bij (fun w _ => (φ w).1)
      · intro w hw; simp only [mem_filter, mem_univ, true_and] at hw ⊢; exact ⟨(φ w).2, hw⟩
      · intro w1 _ w2 _ heq; exact φ.injective (Subtype.ext heq)
      · intro u hu; simp only [mem_filter] at hu
        exact ⟨φ.symm ⟨u, hu.1⟩, by simp [G', hu.2], by simp⟩
    rw [hcard_eq]; exact hdeg (φ v).1 (φ v).2
  obtain ⟨ℓ, hℓ, hpaths⟩ := hGHLM HL.card HR.card (by omega) G' hG' x' y' hxy' hnadj hGxy_conn k hk hdeg'
  refine ⟨ℓ, hℓ, fun j hj => ?_⟩
  obtain ⟨P', hP'_path, hP'_len⟩ := hpaths j hj
  let emb : G' →g G := ⟨fun w => (φ w).1, fun {u v} h => h⟩
  have hemb_inj : Function.Injective (fun w => (φ w).1) := Subtype.val_injective.comp φ.injective
  have hx_eq : (φ x').1 = x := by simp [x']
  have hy_eq : (φ y').1 = y := by simp [y']
  let P0 : G.Walk (φ x').1 (φ y').1 := P'.map emb
  let P : G.Walk x y := P0.copy hx_eq hy_eq
  refine ⟨P, ?_, ?_, ?_⟩
  · rw [show P = P0.copy hx_eq hy_eq from rfl, SimpleGraph.Walk.isPath_copy]
    exact hP'_path.map (f := emb) hemb_inj
  · simp [P, P0, hP'_len]
  · intro v hv
    rw [SimpleGraph.Walk.support_copy] at hv
    simp only [P0, SimpleGraph.Walk.support_map, List.mem_map] at hv
    obtain ⟨w, _, rfl⟩ := hv
    exact (φ w).2

lemma convex_quad_le_endpoints_gen (n lo hi A B C D : ℕ) (hlo : lo ≤ n) (hhi : n ≤ hi)
    (h1 : 1000 * ((lo * lo) / 4) + B * lo + A < C * lo + D)
    (h2 : 1000 * ((hi * hi) / 4) + B * hi + A < C * hi + D) :
    1000 * ((n * n) / 4) + B * n + A < C * n + D := by
  by_cases h1eq : n = lo
  · subst h1eq; exact h1
  by_cases h2eq : n = hi
  · subst h2eq; exact h2
  have h1000 : ∀ x : ℕ, 1000 * ((x * x) / 4) = 250 * (x * x - x % 2) := by
    intro x
    have hmod : x * x % 4 = x % 2 := by
      have : x = 2 * (x / 2) + x % 2 := (Nat.div_add_mod x 2).symm
      rcases Nat.mod_two_eq_zero_or_one x with h | h
      · have hx : x = 2 * (x / 2) := by omega
        conv_lhs => rw [hx]
        rw [show 2 * (x / 2) * (2 * (x / 2)) = 4 * ((x / 2) * (x / 2)) by ring, Nat.mul_mod_right, h]
      · have hx : x = 2 * (x / 2) + 1 := by omega
        conv_lhs => rw [hx]
        rw [show (2 * (x / 2) + 1) * (2 * (x / 2) + 1) = 4 * ((x / 2) * (x / 2) + x / 2) + 1 by ring,
            Nat.mul_add_mod, h]
    have hdiv : 4 * ((x * x) / 4) = x * x - x % 2 := by have := Nat.div_add_mod (x * x) 4; omega
    omega
  rw [h1000] at h1 h2 ⊢
  have hprod : 1 ≤ (n - lo) * (hi - n) := Nat.mul_pos (by omega) (by omega)
  have hlo2 : lo % 2 ≤ 1 := by omega
  have hhi2 : hi % 2 ≤ 1 := by omega
  have hn2 : n % 2 ≤ 1 := by omega
  have hlo_sq : lo % 2 ≤ lo * lo := by have := Nat.mod_le lo 2; nlinarith
  have hhi_sq : hi % 2 ≤ hi * hi := by have := Nat.mod_le hi 2; nlinarith
  have hn_sq : n % 2 ≤ n * n := by have := Nat.mod_le n 2; nlinarith
  zify [hlo_sq, hhi_sq, hn_sq, hlo, hhi] at h1 h2 hprod hlo2 hhi2 hn2 ⊢
  have hjen : (hi - lo : ℤ) * ((n : ℤ) * n - n % 2) ≤
      (hi - n) * ((lo : ℤ) * lo - lo % 2) + (n - lo) * ((hi : ℤ) * hi - hi % 2) := by
    have : 0 ≤ ((n : ℤ) % 2) := Int.emod_nonneg _ (by omega)
    nlinarith
  have h1' : (hi - n : ℤ) * (250 * ((lo : ℤ) * lo - lo % 2) + B * lo + A) < (hi - n : ℤ) * (C * lo + D) :=
    mul_lt_mul_of_pos_left h1 (by omega)
  have h2' : (n - lo : ℤ) * (250 * ((hi : ℤ) * hi - hi % 2) + B * hi + A) < (n - lo : ℤ) * (C * hi + D) :=
    mul_lt_mul_of_pos_left h2 (by omega)
  nlinarith

lemma affine_lt_endpoints_gen (n lo hi A B C D : ℕ) (hlo : lo ≤ n) (hhi : n ≤ hi)
    (h1 : B * lo + A < C * lo + D) (h2 : B * hi + A < C * hi + D) :
    B * n + A < C * n + D := by
  by_cases h1eq : n = lo; · subst h1eq; exact h1
  by_cases h2eq : n = hi; · subst h2eq; exact h2
  zify at h1 h2 ⊢
  have h1' := mul_lt_mul_of_pos_left h1 (show (0 : ℤ) < hi - n by omega)
  have h2' := mul_lt_mul_of_pos_left h2 (show (0 : ℤ) < n - lo by omega)
  have hsum : (hi - lo : ℤ) * (B * n + A) < (hi - lo : ℤ) * (C * n + D) := by linarith
  exact lt_of_mul_lt_mul_left hsum (by omega)

lemma sortDedupNat_props (xs : List ℕ) :
    (sortDedupNat xs).Pairwise (· < ·) ∧ ∀ y, y ∈ sortDedupNat xs ↔ y ∈ xs := by
  have hins_snd : ∀ (v : ℕ) (xs : List ℕ),
      (xs.foldr (fun h (acc : List ℕ × List ℕ) =>
        if v < h then (v :: h :: acc.2, h :: acc.2)
        else if v = h then (h :: acc.2, h :: acc.2)
        else (h :: acc.1, h :: acc.2)) ([v], [])).2 = xs := by
    intro v xs; induction xs with
    | nil => rfl
    | cons h t ih => simp only [List.foldr_cons]; split_ifs <;> exact congrArg (h :: ·) ih
  have hins_cons : ∀ (v h : ℕ) (t : List ℕ),
      insertSortedNat v (h :: t) = if v < h then v :: h :: t else if v = h then h :: t else h :: insertSortedNat v t := by
    intro v h t; unfold insertSortedNat; simp only [List.foldr_cons]
    split_ifs <;> simp only [hins_snd]
  have hins_mem : ∀ (v : ℕ) (xs : List ℕ) (y : ℕ), y ∈ insertSortedNat v xs ↔ y = v ∨ y ∈ xs := by
    intro v xs; induction xs with
    | nil => intro y; simp [insertSortedNat]
    | cons h t ih =>
      intro y; rw [hins_cons]
      split_ifs with h1 h2
      · simp [List.mem_cons]
      · subst h2; simp only [List.mem_cons]; tauto
      · simp only [List.mem_cons, ih]; tauto
  have hins_sorted : ∀ (v : ℕ) (xs : List ℕ), xs.Pairwise (· < ·) → (insertSortedNat v xs).Pairwise (· < ·) := by
    intro v xs; induction xs with
    | nil => intro _; simp [insertSortedNat]
    | cons h t ih =>
      intro hpw; rw [hins_cons]
      rw [List.pairwise_cons] at hpw
      split_ifs with h1 h2
      · rw [List.pairwise_cons]; refine ⟨fun y hy => ?_, List.pairwise_cons.mpr hpw⟩
        simp only [List.mem_cons] at hy; rcases hy with rfl | hyt
        · exact h1
        · exact lt_trans h1 (hpw.1 y hyt)
      · exact List.pairwise_cons.mpr hpw
      · rw [List.pairwise_cons]; refine ⟨fun y hy => ?_, ih hpw.2⟩
        rw [hins_mem] at hy; rcases hy with rfl | hyt
        · omega
        · exact hpw.1 y hyt
  have hfold : ∀ (ys acc : List ℕ), acc.Pairwise (· < ·) →
      (ys.foldl (fun a x => insertSortedNat x a) acc).Pairwise (· < ·) ∧
      ∀ y, y ∈ ys.foldl (fun a x => insertSortedNat x a) acc ↔ y ∈ ys ∨ y ∈ acc := by
    intro ys; induction ys with
    | nil => intro acc hpw; exact ⟨hpw, fun y => by simp⟩
    | cons h t ih =>
      intro acc hpw; simp only [List.foldl_cons]
      obtain ⟨hpw', hmem'⟩ := ih (insertSortedNat h acc) (hins_sorted h acc hpw)
      refine ⟨hpw', fun y => ?_⟩
      rw [hmem', hins_mem]; simp only [List.mem_cons]; tauto
  obtain ⟨h1, h2⟩ := hfold xs [] List.Pairwise.nil
  exact ⟨h1, fun y => by unfold sortDedupNat; rw [h2]; simp⟩

lemma sortDedupNat_covers (l : List ℕ) (a b x : ℕ) (ha : a ∈ l) (hb : b ∈ l)
    (hax : a ≤ x) (hxb : x < b) :
    let s := sortDedupNat l
    ∃ i < s.length - 1, s.getD i 0 ≤ x ∧ x < s.getD (i + 1) 0 := by
  intro s
  obtain ⟨hpw, hmem⟩ := sortDedupNat_props l
  have ha' : a ∈ s := (hmem a).mpr ha
  have hb' : b ∈ s := (hmem b).mpr hb
  -- By induction on sorted list `s`:
  have hgen : ∀ (ys : List ℕ), ys.Pairwise (· < ·) →
      (∃ u ∈ ys, u ≤ x) → (∃ v ∈ ys, x < v) →
      ∃ i < ys.length - 1, ys.getD i 0 ≤ x ∧ x < ys.getD (i + 1) 0 := by
    intro ys; induction ys with
    | nil => intro _ ⟨_, h, _⟩; simp at h
    | cons h t ih =>
      intro hpw' ⟨u, hu, hux⟩ ⟨v, hv, hxv⟩
      cases t with
      | nil => simp at hu hv; subst hu; subst hv; omega
      | cons h2 t2 =>
        rw [List.pairwise_cons] at hpw'
        have hh_le : h ≤ x := by
          rw [List.mem_cons] at hu
          rcases hu with rfl | hut
          · exact hux
          · have := hpw'.1 u hut; omega
        by_cases hx2 : x < h2
        · exact ⟨0, by simp, by simpa using hh_le, by simpa using hx2⟩
        · have hv' : v ∈ h2 :: t2 := by
            rw [List.mem_cons] at hv
            rcases hv with rfl | hvt
            · omega
            · exact hvt
          obtain ⟨i, hi, h1, h2'⟩ := ih hpw'.2 ⟨h2, by simp, by omega⟩ ⟨v, hv', hxv⟩
          exact ⟨i + 1, by simp at hi ⊢; omega, by simpa using h1, by simpa using h2'⟩
  exact hgen s hpw ⟨a, ha', hax⟩ ⟨b, hb', hxb⟩

/-! === Part 4: Maximal `t`-Cores (`maxCore`), `checkTcoresR3_sound`, `epsAllpairsTop1`, `runR3Aux` -/

noncomputable def maxCore {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) (K : Finset (Fin a ⊕ Fin b)) (t : ℕ) :
    Finset (Fin a ⊕ Fin b) :=
  (K.powerset.filter fun S => ∀ v ∈ S, t ≤ (S.filter (G.Adj v)).card).biUnion id

lemma maxCore_subset {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) (K : Finset (Fin a ⊕ Fin b)) (t : ℕ) :
    maxCore G K t ⊆ K := by
  intro v hv; simp only [maxCore, mem_biUnion, mem_filter, mem_powerset, id_eq] at hv
  obtain ⟨S, ⟨hSK, _⟩, hvS⟩ := hv; exact hSK hvS

lemma subset_maxCore {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) {K S : Finset (Fin a ⊕ Fin b)} {t : ℕ}
    (hSK : S ⊆ K) (hdeg : ∀ v ∈ S, t ≤ (S.filter (G.Adj v)).card) :
    S ⊆ maxCore G K t := by
  intro v hv; simp only [maxCore, mem_biUnion, mem_filter, mem_powerset, id_eq]
  exact ⟨S, ⟨hSK, hdeg⟩, hv⟩

lemma maxCore_deg {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) (K : Finset (Fin a ⊕ Fin b)) (t : ℕ) :
    ∀ v ∈ maxCore G K t, t ≤ ((maxCore G K t).filter (G.Adj v)).card := by
  intro v hv; simp only [maxCore, mem_biUnion, mem_filter, mem_powerset, id_eq] at hv
  obtain ⟨S, ⟨hSK, hSdeg⟩, hvS⟩ := hv
  have hsub : S ⊆ maxCore G K t := subset_maxCore G hSK hSdeg
  exact (hSdeg v hvS).trans (Finset.card_le_card fun w hw => by
    simp only [mem_filter] at hw ⊢; exact ⟨hsub hw.1, hw.2⟩)

lemma maxCore_anti {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) (K : Finset (Fin a ⊕ Fin b)) {t1 t2 : ℕ}
    (hle : t1 ≤ t2) : maxCore G K t2 ⊆ maxCore G K t1 :=
  subset_maxCore G (maxCore_subset G K t2) (fun v hv => le_trans hle (maxCore_deg G K t2 v hv))

lemma maxCore_peel_edges {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (hG : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (K : Finset (Fin a ⊕ Fin b)) (t : ℕ) :
    bipEdgesIn G K ≤ bipEdgesIn G (maxCore G K t) + (t - 1) * (K.card - (maxCore G K t).card) := by
  let H := maxCore G K t
  have hgen : ∀ (S : Finset (Fin a ⊕ Fin b)), H ⊆ S → S ⊆ K →
      bipEdgesIn G S ≤ bipEdgesIn G H + (t - 1) * (S.card - H.card) := by
    intro S; induction hn : S.card generalizing S with
    | zero => intro hHS _; have : S = H := by
                have h0 : S = ∅ := Finset.card_eq_zero.mp hn
                rw [h0] at hHS ⊢; exact (Finset.subset_empty.mp hHS).symm
              subst this; simp
    | succ n ih =>
      intro hHS hSK
      by_cases heq : S = H
      · subst heq; simp
      · have hnotcore : ¬ (∀ v ∈ S, t ≤ (S.filter (G.Adj v)).card) := fun hc =>
          heq (Finset.Subset.antisymm (subset_maxCore G hSK hc) hHS)
        push_neg at hnotcore
        obtain ⟨v, hvS, hdv⟩ := hnotcore
        have hv_notH : v ∉ H := fun hvH => by
          have hdH : t ≤ (H.filter (G.Adj v)).card := maxCore_deg G K t v hvH
          have hle := Finset.card_le_card (Finset.filter_subset_filter (G.Adj v) hHS)
          omega
        have hHsub' : H ⊆ S.erase v := fun w hw => mem_erase.mpr ⟨fun he => hv_notH (he ▸ hw), hHS hw⟩
        have hcard' : (S.erase v).card = n := by rw [Finset.card_erase_of_mem hvS, hn]; omega
        have hih := ih (S.erase v) hcard' hHsub' ((Finset.erase_subset _ _).trans hSK)
        have her := bipEdgesIn_erase G hG S v hvS
        have hHle : H.card ≤ n := by rw [← hcard']; exact Finset.card_le_card hHsub'
        have hsub : n + 1 - H.card = n - H.card + 1 := by omega
        rw [her, hsub, Nat.mul_add, mul_one]; omega
  exact hgen K (maxCore_subset G K t) (Subset.refl K)

lemma maxCore_empty_degen {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) (K : Finset (Fin a ⊕ Fin b)) (t : ℕ)
    (hemp : maxCore G K t = ∅) :
    ∀ S ⊆ K, S.Nonempty → ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ t - 1 := by
  intro S hSK hSne
  by_contra hno; push_neg at hno
  have hsub : S ⊆ maxCore G K t := subset_maxCore G hSK (fun v hv => by have := hno v hv; omega)
  rw [hemp] at hsub
  obtain ⟨v, hv⟩ := hSne; exact absurd (hsub hv) (by simp)

lemma maxCore_idem {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) (K : Finset (Fin a ⊕ Fin b)) {t1 t2 : ℕ}
    (hle : t1 ≤ t2) : maxCore G (maxCore G K t1) t2 = maxCore G K t2 := by
  apply Finset.Subset.antisymm
  · exact subset_maxCore G ((maxCore_subset G _ t2).trans (maxCore_subset G K t1)) (maxCore_deg G _ t2)
  · exact subset_maxCore G (maxCore_anti G K hle) (maxCore_deg G K t2)


/-! === Part 1B: `kneserWinCapR2_bound`, `getF_true_sound`, `getF_min_sound`, `coupledSideExcessR2_sound`, `telescope_bad_sum` === -/

lemma kneserWinCapR2_bound {a b m d1 d2 W1 W2 : ℕ}
    (hm : 5 ≤ m) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2)
    (w1 w2 : Fin a ⊕ Fin b → ℕ)
    (hw : ∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2)
    (hkn : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      1 ≤ w1 x → 1 ≤ w1 y → 1 ≤ w2 x → 1 ≤ w2 y →
      kappaWin m d1 (w1 x) (w1 y) + kappaWin m d2 (w2 x) (w2 y) ≤ m - 3) :
    let kn := kneserWinCapR2 m d1 d2 W1 W2
    (∑ v, (w1 v + w2 v)) ≤ (∑ v, min kn.1 (w1 v + w2 v)) + kn.2 := by
  intro kn
  let B := m - 3
  let ivs0 := kneserIntervals m d1 W1
  let ivs1 := kneserIntervals m d2 W2
  let scan := ivs0.foldl (fun (st : ℕ × List (ℕ × ℕ × ℕ × ℕ)) p0 =>
    let k0 := if 1 ≤ p0.1 then kappaWin m d1 p0.1 p0.1 else 0
    ivs1.foldl (fun (st2 : ℕ × List (ℕ × ℕ × ℕ × ℕ)) p1 =>
      let k1 := if 1 ≤ p1.1 then kappaWin m d2 p1.1 p1.1 else 0
      if 1 ≤ p0.1 ∧ 1 ≤ p1.1 ∧ B < k0 + k1 then
        (st2.1, (p0.1, p0.2, p1.1, p1.2) :: st2.2)
      else
        (max st2.1 (p0.2 + p1.2), st2.2)) st) (0, [])
  let W_cap := scan.1
  let high := scan.2.filter fun c => decide (W_cap < c.2.1 + c.2.2.2)
  let conf (c c2 : ℕ × ℕ × ℕ × ℕ) : Bool :=
    decide (B < kappaWin m d1 c.1 c2.1 + kappaWin m d2 c.2.2.1 c2.2.2.1)
  let placeFn : List (List (ℕ × ℕ × ℕ × ℕ)) → (ℕ × ℕ × ℕ × ℕ) →
      List (List (ℕ × ℕ × ℕ × ℕ)) := fun cls c =>
    (cls.foldr (fun cl (acc : List (List (ℕ × ℕ × ℕ × ℕ)) × List (List (ℕ × ℕ × ℕ × ℕ))) =>
      if cl.all (fun c2 => conf c c2) then ((c :: cl) :: acc.2, cl :: acc.2)
      else (cl :: acc.1, cl :: acc.2)) ([[c]], [])).1
  let cliques := high.foldl placeFn []
  let ex_side := cliques.foldl (fun acc cl =>
    acc + cl.foldl (fun mx c => max mx (c.2.1 + c.2.2.2 - W_cap)) 0) 0
  have hkn1 : kn.1 = min (W1 + W2) W_cap := rfl
  have hkn2 : kn.2 = 2 * ex_side := rfl
  have hplace_snd : ∀ (cls : List (List (ℕ × ℕ × ℕ × ℕ))) (c : ℕ × ℕ × ℕ × ℕ),
      (cls.foldr (fun cl (acc : List (List (ℕ × ℕ × ℕ × ℕ)) × List (List (ℕ × ℕ × ℕ × ℕ))) =>
        if cl.all (fun c2 => conf c c2) then ((c :: cl) :: acc.2, cl :: acc.2)
        else (cl :: acc.1, cl :: acc.2)) ([[c]], [])).2 = cls := by
    intro cls c; induction cls with
    | nil => rfl
    | cons cl rest ih =>
      simp only [List.foldr_cons]
      split_ifs <;> exact congrArg (cl :: ·) ih
  have hplace_nil : ∀ c, placeFn [] c = [[c]] := fun _ => rfl
  have hplace_cons : ∀ cl rest c, placeFn (cl :: rest) c =
      if cl.all (fun c2 => conf c c2) then (c :: cl) :: rest else cl :: placeFn rest c := by
    intro cl rest c; dsimp only [placeFn]; simp only [List.foldr_cons]
    split_ifs
    · exact congrArg ((c :: cl) :: ·) (hplace_snd rest c)
    · rfl
  have hmin_eq : ∀ v, min kn.1 (w1 v + w2 v) = min W_cap (w1 v + w2 v) := by
    intro v; rw [hkn1]; have := hw v; omega
  have hscan_inv : ∀ p0 ∈ ivs0, ∀ p1 ∈ ivs1,
      (p0.1, p0.2, p1.1, p1.2) ∈ scan.2 ∨ p0.2 + p1.2 ≤ W_cap := by
    have hfold1 : ∀ (p0 : ℕ × ℕ) (l1 : List (ℕ × ℕ)) (st : ℕ × List (ℕ × ℕ × ℕ × ℕ)),
        let k0 := if 1 ≤ p0.1 then kappaWin m d1 p0.1 p0.1 else 0
        let res := l1.foldl (fun st2 p1 =>
          let k1 := if 1 ≤ p1.1 then kappaWin m d2 p1.1 p1.1 else 0
          if 1 ≤ p0.1 ∧ 1 ≤ p1.1 ∧ B < k0 + k1 then
            (st2.1, (p0.1, p0.2, p1.1, p1.2) :: st2.2)
          else (max st2.1 (p0.2 + p1.2), st2.2)) st
        st.1 ≤ res.1 ∧ (∀ c ∈ st.2, c ∈ res.2) ∧
        (∀ p1 ∈ l1, (p0.1, p0.2, p1.1, p1.2) ∈ res.2 ∨ p0.2 + p1.2 ≤ res.1) := by
      intro p0 l1; induction l1 with
      | nil => intro st; exact ⟨le_refl _, fun _ h => h, fun _ h => by simp at h⟩
      | cons a t ih =>
        intro st; simp only [List.foldl_cons]
        set k0 := if 1 ≤ p0.1 then kappaWin m d1 p0.1 p0.1 else 0
        set k1 := if 1 ≤ a.1 then kappaWin m d2 a.1 a.1 else 0
        by_cases hcond : 1 ≤ p0.1 ∧ 1 ≤ a.1 ∧ B < k0 + k1
        · rw [if_pos hcond]
          obtain ⟨h1, h2, h3⟩ := ih (st.1, (p0.1, p0.2, a.1, a.2) :: st.2)
          refine ⟨h1, fun c hc => h2 c (List.mem_cons_of_mem _ hc), fun p1 hp1 => ?_⟩
          simp only [List.mem_cons] at hp1
          rcases hp1 with rfl | hp1t
          · exact Or.inl (h2 _ (List.mem_cons_self ..))
          · exact h3 p1 hp1t
        · rw [if_neg hcond]
          obtain ⟨h1, h2, h3⟩ := ih (max st.1 (p0.2 + a.2), st.2)
          refine ⟨le_trans (le_max_left _ _) h1, h2, fun p1 hp1 => ?_⟩
          simp only [List.mem_cons] at hp1
          rcases hp1 with rfl | hp1t
          · exact Or.inr (le_trans (le_max_right _ _) h1)
          · exact h3 p1 hp1t
    have hfold0 : ∀ (l0 : List (ℕ × ℕ)) (st : ℕ × List (ℕ × ℕ × ℕ × ℕ)),
        let res := l0.foldl (fun st0 p0 =>
          let k0 := if 1 ≤ p0.1 then kappaWin m d1 p0.1 p0.1 else 0
          ivs1.foldl (fun st2 p1 =>
            let k1 := if 1 ≤ p1.1 then kappaWin m d2 p1.1 p1.1 else 0
            if 1 ≤ p0.1 ∧ 1 ≤ p1.1 ∧ B < k0 + k1 then
              (st2.1, (p0.1, p0.2, p1.1, p1.2) :: st2.2)
            else (max st2.1 (p0.2 + p1.2), st2.2)) st0) st
        st.1 ≤ res.1 ∧ (∀ c ∈ st.2, c ∈ res.2) ∧
        (∀ p0 ∈ l0, ∀ p1 ∈ ivs1, (p0.1, p0.2, p1.1, p1.2) ∈ res.2 ∨ p0.2 + p1.2 ≤ res.1) := by
      intro l0; induction l0 with
      | nil => intro st; exact ⟨le_refl _, fun _ h => h, fun _ h => by simp at h⟩
      | cons a t ih =>
        intro st; simp only [List.foldl_cons]
        obtain ⟨ha1, ha2, ha3⟩ := hfold1 a ivs1 st
        obtain ⟨ht1, ht2, ht3⟩ := ih _
        refine ⟨le_trans ha1 ht1, fun c hc => ht2 c (ha2 c hc), fun p0 hp0 p1 hp1 => ?_⟩
        simp only [List.mem_cons] at hp0
        rcases hp0 with rfl | hp0t
        · rcases ha3 p1 hp1 with h | h
          · exact Or.inl (ht2 _ h)
          · exact Or.inr (le_trans h ht1)
        · exact ht3 p0 hp0t p1 hp1
    exact (hfold0 ivs0 (0, [])).2.2
  have hscan_self : ∀ c ∈ scan.2, 1 ≤ c.1 ∧ 1 ≤ c.2.2.1 ∧ conf c c = true := by
    have hfold1 : ∀ (p0 : ℕ × ℕ) (l1 : List (ℕ × ℕ)) (st : ℕ × List (ℕ × ℕ × ℕ × ℕ)),
        (∀ c ∈ st.2, 1 ≤ c.1 ∧ 1 ≤ c.2.2.1 ∧ conf c c = true) →
        ∀ c ∈ (l1.foldl (fun st2 p1 =>
          let k0 := if 1 ≤ p0.1 then kappaWin m d1 p0.1 p0.1 else 0
          let k1 := if 1 ≤ p1.1 then kappaWin m d2 p1.1 p1.1 else 0
          if 1 ≤ p0.1 ∧ 1 ≤ p1.1 ∧ B < k0 + k1 then
            (st2.1, (p0.1, p0.2, p1.1, p1.2) :: st2.2)
          else (max st2.1 (p0.2 + p1.2), st2.2)) st).2,
        1 ≤ c.1 ∧ 1 ≤ c.2.2.1 ∧ conf c c = true := by
      intro p0 l1; induction l1 with
      | nil => intro st hst; exact hst
      | cons a t ih =>
        intro st hst; simp only [List.foldl_cons]
        change ∀ c ∈ (t.foldl _
          (if 1 ≤ p0.1 ∧ 1 ≤ a.1 ∧
              B < (if 1 ≤ p0.1 then kappaWin m d1 p0.1 p0.1 else 0) +
                  (if 1 ≤ a.1 then kappaWin m d2 a.1 a.1 else 0)
           then (st.1, (p0.1, p0.2, a.1, a.2) :: st.2)
           else (max st.1 (p0.2 + a.2), st.2))).2, _
        by_cases hcond : 1 ≤ p0.1 ∧ 1 ≤ a.1 ∧
            B < (if 1 ≤ p0.1 then kappaWin m d1 p0.1 p0.1 else 0) +
                (if 1 ≤ a.1 then kappaWin m d2 a.1 a.1 else 0)
        · rw [if_pos hcond]
          apply ih; intro c hc; simp only [List.mem_cons] at hc
          rcases hc with rfl | hct
          · obtain ⟨h1, h2, h3⟩ := hcond
            rw [if_pos h1, if_pos h2] at h3
            exact ⟨h1, h2, decide_eq_true h3⟩
          · exact hst c hct
        · rw [if_neg hcond]; exact ih _ hst
    have hfold0 : ∀ (l0 : List (ℕ × ℕ)) (st : ℕ × List (ℕ × ℕ × ℕ × ℕ)),
        (∀ c ∈ st.2, 1 ≤ c.1 ∧ 1 ≤ c.2.2.1 ∧ conf c c = true) →
        ∀ c ∈ (l0.foldl (fun st0 p0 =>
          let k0 := if 1 ≤ p0.1 then kappaWin m d1 p0.1 p0.1 else 0
          ivs1.foldl (fun st2 p1 =>
            let k1 := if 1 ≤ p1.1 then kappaWin m d2 p1.1 p1.1 else 0
            if 1 ≤ p0.1 ∧ 1 ≤ p1.1 ∧ B < k0 + k1 then
              (st2.1, (p0.1, p0.2, p1.1, p1.2) :: st2.2)
            else (max st2.1 (p0.2 + p1.2), st2.2)) st0) st).2,
        1 ≤ c.1 ∧ 1 ≤ c.2.2.1 ∧ conf c c = true := by
      intro l0; induction l0 with
      | nil => intro st hst; exact hst
      | cons a t ih =>
        intro st hst; simp only [List.foldl_cons]
        exact ih _ (hfold1 a ivs1 st hst)
    exact hfold0 ivs0 (0, []) (fun _ h => by simp at h)
  have hconf_symm : ∀ x y, conf x y = conf y x := by
    intro x y
    have hkw_symm : ∀ d u v, kappaWin m d u v = kappaWin m d v u := by
      intro d u v; dsimp only [kappaWin]
      by_cases h0 : u = 0 ∨ v = 0
      · rw [if_pos h0, if_pos h0.symm]
      · rw [if_neg h0, if_neg (fun h => h0 h.symm)]
        congr 1; funext best q
        have hmax : max ((u + (m + d) / q - 1) / ((m + d) / q))
              (max ((v + (m + d) / q - 1) / ((m + d) / q))
                (minRForQ (m + d) d q u + minRForQ (m + d) d q v - 1)) =
            max ((v + (m + d) / q - 1) / ((m + d) / q))
              (max ((u + (m + d) / q - 1) / ((m + d) / q))
                (minRForQ (m + d) d q v + minRForQ (m + d) d q u - 1)) := by
          rw [Nat.add_comm (minRForQ (m + d) d q u), max_left_comm]
        rw [hmax]
    simp only [conf, hkw_symm d1 x.1 y.1, hkw_symm d2 x.2.2.1 y.2.2.1]
  obtain ⟨hcl_cov, hcl_pair⟩ := foldl_place_inv conf hconf_symm placeFn hplace_nil hplace_cons high
  have hside : ∀ (S : Finset (Fin a ⊕ Fin b)), (∀ x ∈ S, ∀ y ∈ S, x.isLeft = y.isLeft) →
      ∑ v ∈ S, ((w1 v + w2 v) - W_cap) ≤ ex_side := by
    intro S hS_same
    let S_hi := S.filter fun v => W_cap < w1 v + w2 v
    have hsum_eq : ∑ v ∈ S, ((w1 v + w2 v) - W_cap) = ∑ v ∈ S_hi, ((w1 v + w2 v) - W_cap) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun v _ => ?_
      by_cases h : W_cap < w1 v + w2 v <;> simp [h]; omega
    rw [hsum_eq]
    have hv_cl : ∀ v ∈ S_hi, ∃ idx : Fin cliques.length, ∃ c ∈ cliques[idx.val],
        c.1 ≤ w1 v ∧ w1 v ≤ c.2.1 ∧ c.2.2.1 ≤ w2 v ∧ w2 v ≤ c.2.2.2 ∧ c ∈ scan.2 := by
      intro v hv
      have hgt : W_cap < w1 v + w2 v := (mem_filter.mp hv).2
      obtain ⟨p0, hp0, h0lo, h0hi⟩ := mem_kneserIntervals m d1 W1 (w1 v) (hw v).1
      obtain ⟨p1, hp1, h1lo, h1hi⟩ := mem_kneserIntervals m d2 W2 (w2 v) (hw v).2
      have hmem_scan : (p0.1, p0.2, p1.1, p1.2) ∈ scan.2 := by
        rcases hscan_inv p0 hp0 p1 hp1 with h | h
        · exact h
        · omega
      have hmem_high : (p0.1, p0.2, p1.1, p1.2) ∈ high := by
        simp only [high, List.mem_filter, decide_eq_true_eq]
        exact ⟨hmem_scan, by omega⟩
      obtain ⟨cl, hcl_mem, hc_cl⟩ := hcl_cov (p0.1, p0.2, p1.1, p1.2) hmem_high
      obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hcl_mem
      exact ⟨⟨idx, hidx_lt⟩, (p0.1, p0.2, p1.1, p1.2), hc_cl, h0lo, h0hi, h1lo, h1hi, hmem_scan⟩
    choose idx cell hcell_cl h0lo h0hi h1lo h1hi hcell_scan using hv_cl
    have hinj : ∀ u (hu : u ∈ S_hi), ∀ v (hv : v ∈ S_hi), idx u hu = idx v hv → u = v := by
      intro u hu v hv heq
      by_contra hne
      have hsame := hS_same u (mem_filter.mp hu).1 v (mem_filter.mp hv).1
      have hmem_cl : cliques[(idx u hu).val] ∈ cliques := List.getElem_mem _
      have hc2 : cell v hv ∈ cliques[(idx u hu).val] := by rw [heq]; exact hcell_cl v hv
      have hsu := hscan_self _ (hcell_scan u hu)
      have hsv := hscan_self _ (hcell_scan v hv)
      have hcf : conf (cell u hu) (cell v hv) = true := by
        rcases hcl_pair _ hmem_cl (cell u hu) (hcell_cl u hu) (cell v hv) hc2 with heqc | hcf
        · rw [heqc]; exact hsv.2.2
        · exact hcf
      simp only [conf, decide_eq_true_eq] at hcf
      have hle := hkn u v hne hsame (by have := h0lo u hu; omega) (by have := h0lo v hv; omega)
        (by have := h1lo u hu; omega) (by have := h1lo v hv; omega)
      have hm1 := kappaWin_mono m d1 _ _ _ _ hm hd1 (h0lo u hu) (h0lo v hv)
      have hm2 := kappaWin_mono m d2 _ _ _ _ hm hd2 (h1lo u hu) (h1lo v hv)
      dsimp only [B] at hcf; omega
    let valC : (ℕ × ℕ × ℕ × ℕ) → ℕ := fun c => c.2.1 + c.2.2.2 - W_cap
    let clVal (i : Fin cliques.length) : ℕ := cliques[i.val].foldl (fun mx c => max mx (valC c)) 0
    have hex_eq : ex_side = ∑ i : Fin cliques.length, clVal i := by
      have hgen : ∀ (l : List (List (ℕ × ℕ × ℕ × ℕ))) (init : ℕ),
          l.foldl (fun acc cl => acc + cl.foldl (fun mx c => max mx (valC c)) 0) init =
          init + ∑ i : Fin l.length, l[i.val].foldl (fun mx c => max mx (valC c)) 0 := by
        intro l; induction l with
        | nil => intro init; simp
        | cons x t ih =>
          intro init; simp only [List.foldl_cons, Fin.sum_univ_succ, List.length_cons,
            Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
          rw [ih, Nat.add_assoc]
      simpa [ex_side, clVal, valC] using hgen cliques 0
    rw [hex_eq]
    calc ∑ v ∈ S_hi, ((w1 v + w2 v) - W_cap)
        = ∑ v : S_hi, ((w1 v.1 + w2 v.1) - W_cap) := (Finset.sum_attach S_hi _).symm
      _ ≤ ∑ v : S_hi, clVal (idx v.1 v.2) := by
          apply Finset.sum_le_sum; intro v _
          have h1 : (w1 v.1 + w2 v.1) - W_cap ≤ valC (cell v.1 v.2) := by
            have := h0hi v.1 v.2; have := h1hi v.1 v.2; dsimp [valC]; omega
          exact h1.trans ((foldl_max_ge cliques[(idx v.1 v.2).val] valC 0).2 (cell v.1 v.2) (hcell_cl v.1 v.2))
      _ = ∑ i ∈ Finset.univ.image (fun v : S_hi => idx v.1 v.2), clVal i := by
          symm; apply Finset.sum_image
          intro x _ y _ hxy; exact Subtype.ext (hinj x.1 x.2 y.1 y.2 hxy)
      _ ≤ ∑ i : Fin cliques.length, clVal i := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  let SL : Finset (Fin a ⊕ Fin b) := Finset.univ.filter (fun v => v.isLeft)
  let SR : Finset (Fin a ⊕ Fin b) := Finset.univ.filter (fun v => !v.isLeft)
  have hL := hside SL (fun x hx y hy => by
    have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2; rw [hx', hy'])
  have hR := hside SR (fun x hx y hy => by
    have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2
    rw [Bool.not_eq_true'] at hx' hy'; rw [hx', hy'])
  have htot_ex : ∑ v : Fin a ⊕ Fin b, ((w1 v + w2 v) - W_cap) ≤ kn.2 := by
    have hdisj : Disjoint SL SR := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      have h1 := (mem_filter.mp hv1).2; have h2 := (mem_filter.mp hv2).2; simp [h1] at h2
    have hunion : SL ∪ SR = Finset.univ := by
      ext v; simp only [mem_union, SL, SR, mem_filter, mem_univ, true_and, iff_true]
      cases v.isLeft <;> simp
    rw [← hunion, Finset.sum_union hdisj, hkn2]; omega
  have hsplit : ∀ v : Fin a ⊕ Fin b, w1 v + w2 v = min W_cap (w1 v + w2 v) + ((w1 v + w2 v) - W_cap) := by
    intro v; omega
  calc ∑ v, (w1 v + w2 v)
      = ∑ v, (min W_cap (w1 v + w2 v) + ((w1 v + w2 v) - W_cap)) := Finset.sum_congr rfl fun v _ => hsplit v
    _ = (∑ v, min W_cap (w1 v + w2 v)) + ∑ v, ((w1 v + w2 v) - W_cap) := Finset.sum_add_distrib
    _ = (∑ v, min kn.1 (w1 v + w2 v)) + ∑ v, ((w1 v + w2 v) - W_cap) := by
        congr 1; exact Finset.sum_congr rfl fun v _ => (hmin_eq v).symm
    _ ≤ (∑ v, min kn.1 (w1 v + w2 v)) + kn.2 := Nat.add_le_add_left htot_ex _

lemma getF_true_sound {α : Type} {m d k : ℕ} {P : α → α → Prop} {w : α → ℕ}
    (hPsym : ∀ x y, P x y → P y x)
    (hw : ∀ x, w x ≤ dCSharp m d)
    (hT : ∀ x y, P x y → 3 ≤ k → w y ≤ tradeT m d k (w x))
    (hCN : ∀ x y, P x y →
      (d = 1 → 5 * (w x + w y) ≤ 4 * (m + d)) ∧ (d = 2 → 3 * (w x + w y) ≤ 2 * (m + d))) :
    ∀ x y, P x y → w y ≤ (getF m d k true).getD (w x) 0 := by
  let dmax := dCSharp m d
  let L := m + d
  let f0 : List ℕ :=
    (List.range (dmax + 1)).map fun s1 =>
      if s1 = 0 then dmax
      else
        let v0 := if k < 3 then dmax else tradeT m d k s1
        if d = 1 then min v0 ((4 * L) / 5 - s1)
        else if d = 2 then min v0 ((2 * L) / 3 - s1)
        else v0
  have hf0_sound : ∀ x y, P x y → w y ≤ f0.getD (w x) 0 := by
    intro x y hxy
    have hwx : w x < dmax + 1 := Nat.lt_succ_of_le (hw x)
    change w y ≤ ((List.range (dmax + 1)).map _).getD (w x) 0
    rw [getD_map_range _ (w x) hwx]
    dsimp only
    by_cases h0 : w x = 0
    · rw [if_pos h0]; exact hw y
    · rw [if_neg h0]
      have hv0 : w y ≤ if k < 3 then dmax else tradeT m d k (w x) := by
        by_cases hk3 : k < 3
        · rw [if_pos hk3]; exact hw y
        · rw [if_neg hk3]; exact hT x y hxy (by omega)
      by_cases hd1 : d = 1
      · rw [if_pos hd1]
        have hc := (hCN x y hxy).1 hd1
        exact le_min hv0 (by dsimp [L]; omega)
      · rw [if_neg hd1]
        by_cases hd2 : d = 2
        · rw [if_pos hd2]
          have hc := (hCN x y hxy).2 hd2
          exact le_min hv0 (by dsimp [L]; omega)
        · rw [if_neg hd2]; exact hv0
  have h1 := symStep_sound hPsym hw hf0_sound
  exact symStep_sound hPsym hw h1

lemma alphaIv_mono (d u1 u2 : ℕ) (h : u1 ≤ u2) : alphaIv u1 d ≤ alphaIv u2 d := by
  simp only [alphaIv]
  have hd : 0 < d + 3 := by omega
  have hq : u1 / (d + 3) ≤ u2 / (d + 3) := Nat.div_le_div_right h
  by_cases hlt : u1 / (d + 3) < u2 / (d + 3)
  · omega
  · have heq : u1 / (d + 3) = u2 / (d + 3) := by omega
    have h1 := Nat.div_add_mod u1 (d + 3)
    have h2 := Nat.div_add_mod u2 (d + 3)
    have hmod : u1 % (d + 3) ≤ u2 % (d + 3) := by nlinarith
    omega

lemma dCSharp_le_two_L_div (m d : ℕ) (hm : 5 ≤ m) (hd : 1 ≤ d) :
    dCSharp m d ≤ (2 * (m + d)) / (d + 3) := by
  unfold dCSharp; dsimp only
  by_cases hd1 : d = 1
  · rw [if_pos hd1]; subst hd1; split_ifs <;> omega
  · rw [if_neg hd1]
    by_cases hbig : m - 3 ≤ d
    · rw [if_pos hbig]
      exact (Nat.le_div_iff_mul_le (by omega : 0 < d + 3)).mpr (by omega)
    · rw [if_neg hbig]

lemma min_dCSharp_gapBound_anti (m d k s1 s2 : ℕ) (hm : 5 ≤ m) (hd : 1 ≤ d)
    (hs1 : 2 ≤ s1) (h12 : s1 ≤ s2) :
    min (dCSharp m d) (gapBound (m + d) d k s2) ≤ min (dCSharp m d) (gapBound (m + d) d k s1) := by
  let L := m + d
  unfold gapBound; dsimp only
  set n2_1 := (s1 + 1) / 2
  set n2_2 := (s2 + 1) / 2
  have hn2_le : n2_1 ≤ n2_2 := by omega
  have hsub_le : s1 - n2_1 ≤ s2 - n2_2 := by omega
  have hreq_le : (s1 - n2_1) + n2_1 * (d + 2) ≤ (s2 - n2_2) + n2_2 * (d + 2) := by nlinarith
  by_cases hL2 : L < (s2 - n2_2) + n2_2 * (d + 2)
  · rw [if_pos hL2]; exact min_le_of_right_le (Nat.zero_le _)
  · have hL1 : ¬ L < (s1 - n2_1) + n2_1 * (d + 2) := by omega
    rw [if_neg hL2, if_neg hL1]
    have hb1_le : alphaIv (L - (s2 - n2_2) - (n2_2 - 1) * (d + 2) - k) d ≤
        alphaIv (L - (s1 - n2_1) - (n2_1 - 1) * (d + 2) - k) d := by
      apply alphaIv_mono
      have hmul : (n2_1 - 1) * (d + 2) ≤ (n2_2 - 1) * (d + 2) := Nat.mul_le_mul_right _ (by omega)
      omega
    by_cases hk : k ≤ 2 * d + 2
    · have hk1 : k ≤ 2 * d + 2 ∧ 2 ≤ s1 := ⟨hk, hs1⟩
      have hk2 : k ≤ 2 * d + 2 ∧ 2 ≤ s2 := ⟨hk, by omega⟩
      rw [if_pos hk2, if_pos hk1]
      by_cases hdk : d + 2 ≤ k
      · rw [if_pos hdk, if_pos hdk]
        have hv_le : (2 * (L - s2) - 2 * n2_2 * (k - d - 2)) / (d + 3) ≤
            (2 * (L - s1) - 2 * n2_1 * (k - d - 2)) / (d + 3) := by
          apply Nat.div_le_div_right
          have h1 : n2_1 * (k - d - 2) ≤ n2_2 * (k - d - 2) := Nat.mul_le_mul_right _ hn2_le
          have h2 : 2 * n2_1 * (k - d - 2) ≤ 2 * n2_2 * (k - d - 2) := by nlinarith only [h1]
          omega
        exact min_le_min le_rfl (max_le_max hb1_le hv_le)
      · rw [if_neg hdk, if_neg hdk]
        by_cases hmin1 : s1 ≤ (L - s1) / (d + 1)
        · have hbig : dCSharp m d ≤ (2 * (L - s1) + 2 * min s1 ((L - s1) / (d + 1)) * (d + 2 - k)) / (d + 3) := by
            rw [min_eq_left hmin1]
            have hge : 2 * L ≤ 2 * (L - s1) + 2 * s1 * (d + 2 - k) := by
              have hpos : 1 ≤ d + 2 - k := by omega
              have hn2_mul : n2_1 ≤ n2_1 * (d + 2) := Nat.le_mul_of_pos_right _ (by omega)
              have hs1L : s1 ≤ L := by omega
              have h2s : 2 * s1 ≤ 2 * s1 * (d + 2 - k) := Nat.le_mul_of_pos_right _ hpos
              omega
            exact le_trans (dCSharp_le_two_L_div m d hm hd) (Nat.div_le_div_right hge)
          exact le_trans (min_le_left _ _) (le_min le_rfl (le_trans hbig (le_max_right _ _)))
        · have hm1 : min s1 ((L - s1) / (d + 1)) = (L - s1) / (d + 1) := min_eq_right (by omega)
          have hm2 : min s2 ((L - s2) / (d + 1)) = (L - s2) / (d + 1) := by
            apply min_eq_right
            have : (L - s2) / (d + 1) ≤ (L - s1) / (d + 1) := Nat.div_le_div_right (by omega)
            omega
          rw [hm1, hm2]
          have hv_le : (2 * (L - s2) + 2 * ((L - s2) / (d + 1)) * (d + 2 - k)) / (d + 3) ≤
              (2 * (L - s1) + 2 * ((L - s1) / (d + 1)) * (d + 2 - k)) / (d + 3) := by
            apply Nat.div_le_div_right
            have hq : (L - s2) / (d + 1) ≤ (L - s1) / (d + 1) := Nat.div_le_div_right (by omega)
            have h1 : ((L - s2) / (d + 1)) * (d + 2 - k) ≤ ((L - s1) / (d + 1)) * (d + 2 - k) :=
              Nat.mul_le_mul_right _ hq
            have h2 : 2 * ((L - s2) / (d + 1)) * (d + 2 - k) ≤ 2 * ((L - s1) / (d + 1)) * (d + 2 - k) := by
              nlinarith only [h1]
            omega
          exact min_le_min le_rfl (max_le_max hb1_le hv_le)
    · have hk1 : ¬ (k ≤ 2 * d + 2 ∧ 2 ≤ s1) := fun h => hk h.1
      have hk2 : ¬ (k ≤ 2 * d + 2 ∧ 2 ≤ s2) := fun h => hk h.1
      rw [if_neg hk2, if_neg hk1]
      exact min_le_min le_rfl hb1_le

lemma tradeT_anti_ge2 (m d k s1 s2 : ℕ) (hm : 5 ≤ m) (hd : 1 ≤ d)
    (hs1 : 2 ≤ s1) (h12 : s1 ≤ s2) :
    tradeT m d k s2 ≤ tradeT m d k s1 := by
  unfold tradeT; dsimp only
  have hs1_ne : s1 ≠ 0 := by omega
  have hs2_ne : s2 ≠ 0 := by omega
  rw [if_neg hs2_ne, if_neg hs1_ne]
  by_cases h2 : dCSharp m d < s2 ∨ m + d ≤ k
  · rw [if_pos h2]; exact Nat.zero_le _
  · have h1 : ¬ (dCSharp m d < s1 ∨ m + d ≤ k) := by omega
    rw [if_neg h2, if_neg h1]
    have hb0 := min_dCSharp_gapBound_anti m d k s1 s2 hm hd hs1 h12
    have hstep : ∀ (P : Prop) [Decidable P] (a1 a2 b1 b2 : ℕ),
        a2 ≤ a1 → (P → b2 ≤ b1) →
        (if P then min a2 b2 else a2) ≤ (if P then min a1 b1 else a1) := by
      intro P _ a1 a2 b1 b2 ha hb
      by_cases hP : P
      · rw [if_pos hP, if_pos hP]; exact min_le_min ha (hb hP)
      · rw [if_neg hP, if_neg hP]; exact ha
    have hb1 := hstep (2 * d + 3 ≤ k ∧ k < m + d) _ _
      (2 * (m + d + 2 * d + 3 - k) / (d + 3) - s1)
      (2 * (m + d + 2 * d + 3 - k) / (d + 3) - s2) hb0 (fun _ => by omega)
    have hb2 := hstep (d + 2 ≤ k ∧ k ≤ 2 * d + 2 ∧ k < m + d) _ _
      ((2 * (m + d) - (k - d) * s1) / (d + 3))
      ((2 * (m + d) - (k - d) * s2) / (d + 3)) hb1 (fun _ =>
      Nat.div_le_div_right (by have := Nat.mul_le_mul_left (k - d) h12; omega))
    exact hstep (d = 1 ∧ 3 ≤ k ∧ k < m + d ∧ 10 ≤ m + d) _ _
      (m + d - k + 2 + (m + d) / (k - 1) - 2 * s1)
      (m + d - k + 2 + (m + d) / (k - 1) - 2 * s2) hb2 (fun _ => by omega)

lemma symStep_anti_ge2 (dmax : ℕ) (f : List ℕ)
    (hf : ∀ s1 s2, 2 ≤ s1 → s1 ≤ s2 → s2 ≤ dmax → f.getD s2 0 ≤ f.getD s1 0) :
    ∀ s1 s2, 2 ≤ s1 → s1 ≤ s2 → s2 ≤ dmax →
      (symStep dmax f).getD s2 0 ≤ (symStep dmax f).getD s1 0 := by
  intro s1 s2 hs1 h12 hs2
  simp only [symStep]
  rw [getD_map_range _ s2 (by omega), getD_map_range _ s1 (by omega)]
  rw [if_neg (by omega), if_neg (by omega)]
  have hhi : f.getD s2 0 ≤ f.getD s1 0 := hf s1 s2 hs1 h12 hs2
  have hfold_le : ∀ (hi : ℕ),
      let res := ((List.range hi).map (fun j => j + 1)).foldl
        (fun acc x => if s2 ≤ f.getD x 0 then x else acc) 0
      res = 0 ∨ (1 ≤ res ∧ res ≤ hi ∧ s2 ≤ f.getD res 0) := by
    intro hi
    have hgen : ∀ (l : List ℕ) (init : ℕ),
        (init = 0 ∨ (1 ≤ init ∧ init ≤ hi ∧ s2 ≤ f.getD init 0)) →
        (∀ x ∈ l, 1 ≤ x ∧ x ≤ hi) →
        let res := l.foldl (fun acc x => if s2 ≤ f.getD x 0 then x else acc) init
        res = 0 ∨ (1 ≤ res ∧ res ≤ hi ∧ s2 ≤ f.getD res 0) := by
      intro l; induction l with
      | nil => intro init h _; exact h
      | cons a t ih =>
        intro init h hl; simp only [List.foldl_cons]
        have ha := hl a (List.mem_cons_self ..)
        apply ih
        · split_ifs with hc
          · exact Or.inr ⟨ha.1, ha.2, hc⟩
          · exact h
        · exact fun x hx => hl x (List.mem_cons_of_mem _ hx)
    exact hgen _ 0 (Or.inl rfl) (fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      rw [List.mem_range] at hj; omega)
  rcases hfold_le (f.getD s2 0) with h0 | ⟨h1, h2, h3⟩
  · rw [h0]; exact Nat.zero_le _
  · exact foldl_sym_ge f s1 (f.getD s1 0) _ h1 (le_trans h2 hhi) (le_trans h12 h3)

lemma getF_anti_ge2 (m d k : ℕ) (y0_del : Bool) (hm : 5 ≤ m) (hd : 1 ≤ d) :
    ∀ s1 s2, 2 ≤ s1 → s1 ≤ s2 → s2 ≤ dCSharp m d →
      (getF m d k y0_del).getD s2 0 ≤ (getF m d k y0_del).getD s1 0 := by
  let dmax := dCSharp m d
  let L := m + d
  let f0 : List ℕ :=
    (List.range (dmax + 1)).map fun s1 =>
      if s1 = 0 then dmax
      else
        let v0 := if k < 3 then dmax else tradeT m d k s1
        if y0_del then
          if d = 1 then min v0 ((4 * L) / 5 - s1)
          else if d = 2 then min v0 ((2 * L) / 3 - s1)
          else v0
        else v0
  have hf0 : ∀ s1 s2, 2 ≤ s1 → s1 ≤ s2 → s2 ≤ dmax → f0.getD s2 0 ≤ f0.getD s1 0 := by
    intro s1 s2 hs1 h12 hs2
    simp only [f0]
    rw [getD_map_range _ s2 (by omega), getD_map_range _ s1 (by omega)]
    have hs1_ne : s1 ≠ 0 := by omega
    have hs2_ne : s2 ≠ 0 := by omega
    rw [if_neg hs2_ne, if_neg hs1_ne]
    have hv : (if k < 3 then dmax else tradeT m d k s2) ≤ (if k < 3 then dmax else tradeT m d k s1) := by
      split_ifs
      · exact le_rfl
      · exact tradeT_anti_ge2 m d k s1 s2 hm hd hs1 h12
    cases y0_del
    · simpa using hv
    · simp only [↓reduceIte]
      by_cases hd1 : d = 1
      · rw [if_pos hd1, if_pos hd1]; exact min_le_min hv (by omega)
      · rw [if_neg hd1, if_neg hd1]
        by_cases hd2 : d = 2
        · rw [if_pos hd2, if_pos hd2]; exact min_le_min hv (by omega)
        · rw [if_neg hd2, if_neg hd2]; exact hv
  exact symStep_anti_ge2 dmax _ (symStep_anti_ge2 dmax f0 hf0)

lemma getF_one_ge_two_of_two_ge_two (m d k : ℕ) (y0_del : Bool) (hm : 5 ≤ m) (hd : 1 ≤ d)
    (h2 : 2 ≤ (getF m d k y0_del).getD 2 0) :
    1 ≤ (getF m d k y0_del).getD 1 0 := by
  let dmax := dCSharp m d
  let L := m + d
  let f0 : List ℕ :=
    (List.range (dmax + 1)).map fun s1 =>
      if s1 = 0 then dmax
      else
        let v0 := if k < 3 then dmax else tradeT m d k s1
        if y0_del then
          if d = 1 then min v0 ((4 * L) / 5 - s1)
          else if d = 2 then min v0 ((2 * L) / 3 - s1)
          else v0
        else v0
  have hsym_le : ∀ (f : List ℕ) (s : ℕ), 1 ≤ s → s ≤ dmax → (symStep dmax f).getD s 0 ≤ f.getD s 0 := by
    intro f s hs1 hsd
    simp only [symStep]; rw [getD_map_range _ s (by omega), if_neg (by omega)]
    have hgen : ∀ (l : List ℕ) (init : ℕ), init ≤ f.getD s 0 → (∀ x ∈ l, x ≤ f.getD s 0) →
        l.foldl (fun acc x => if s ≤ f.getD x 0 then x else acc) init ≤ f.getD s 0 := by
      intro l; induction l with
      | nil => intro init h _; exact h
      | cons a t ih =>
        intro init h hl; simp only [List.foldl_cons]
        apply ih
        · split_ifs
          · exact hl a (List.mem_cons_self ..)
          · exact h
        · exact fun x hx => hl x (List.mem_cons_of_mem _ hx)
    exact hgen _ 0 (Nat.zero_le _) (fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx; rw [List.mem_range] at hj; omega)
  have hdmax2 : 2 ≤ dmax := by
    by_contra hlt
    have hge : (getF m d k y0_del).length ≤ 2 := by rw [getF_len]; omega
    have : (getF m d k y0_del).getD 2 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    omega
  have hf0_2 : 2 ≤ f0.getD 2 0 :=
    le_trans h2 (le_trans (hsym_le _ 2 (by omega) hdmax2) (hsym_le f0 2 (by omega) hdmax2))
  have hf0_1 : 2 ≤ f0.getD 1 0 := by
    simp only [f0] at hf0_2 ⊢
    rw [getD_map_range _ 2 (by omega)] at hf0_2
    rw [getD_map_range _ 1 (by omega)]
    rw [if_neg (by omega)] at hf0_2; rw [if_neg (by omega)]
    have ht12 : 2 ≤ (if k < 3 then dmax else tradeT m d k 2) → 2 ≤ (if k < 3 then dmax else tradeT m d k 1) := by
      intro ht2
      by_cases hk3 : k < 3
      · rw [if_pos hk3] at ht2 ⊢; exact ht2
      · rw [if_neg hk3] at ht2 ⊢
        unfold tradeT at ht2 ⊢; dsimp only at ht2 ⊢
        rw [if_neg (by omega)] at ht2; rw [if_neg (by omega)]
        by_cases hbad : dmax < 2 ∨ L ≤ k
        · rw [if_pos hbad] at ht2; omega
        · have hbad1 : ¬ (dmax < 1 ∨ L ≤ k) := by omega
          rw [if_neg hbad] at ht2; rw [if_neg hbad1]
          have hite_le : ∀ (P : Prop) [Decidable P] (a b : ℕ), (if P then min a b else a) ≤ a := fun P _ a b => by
            by_cases hP : P
            · rw [if_pos hP]; exact min_le_left _ _
            · rw [if_neg hP]
          have hite_right : ∀ (P : Prop) [Decidable P] (a b : ℕ), P → (if P then min a b else a) ≤ b := fun P _ a b hP => by
            rw [if_pos hP]; exact min_le_right _ _
          have hb2_2 : 2 ≤ (if d + 2 ≤ k ∧ k ≤ 2 * d + 2 ∧ k < L then
                min (if 2 * d + 3 ≤ k ∧ k < L then min (min dmax (gapBound L d k 2))
                      (2 * (L + 2 * d + 3 - k) / (d + 3) - 2) else min dmax (gapBound L d k 2))
                  ((2 * L - (k - d) * 2) / (d + 3))
              else if 2 * d + 3 ≤ k ∧ k < L then min (min dmax (gapBound L d k 2))
                    (2 * (L + 2 * d + 3 - k) / (d + 3) - 2) else min dmax (gapBound L d k 2)) :=
            le_trans ht2 (hite_le (d = 1 ∧ 3 ≤ k ∧ k < L ∧ 10 ≤ L) _ _)
          have hb1_2 : 2 ≤ (if 2 * d + 3 ≤ k ∧ k < L then min (min dmax (gapBound L d k 2))
                (2 * (L + 2 * d + 3 - k) / (d + 3) - 2) else min dmax (gapBound L d k 2)) :=
            le_trans hb2_2 (hite_le (d + 2 ≤ k ∧ k ≤ 2 * d + 2 ∧ k < L) _ _)
          have hb0_2 : 2 ≤ min dmax (gapBound L d k 2) :=
            le_trans hb1_2 (hite_le (2 * d + 3 ≤ k ∧ k < L) _ _)
          have hgb2 : 2 ≤ gapBound L d k 2 := le_trans hb0_2 (min_le_right _ _)
          have halpha2 : ∀ u : ℕ, 2 ≤ alphaIv u d → 2 ≤ u := by
            intro u hu; unfold alphaIv at hu
            by_cases hq : 1 ≤ u / (d + 3)
            · have := (Nat.le_div_iff_mul_le (by omega : 0 < d + 3)).mp hq; omega
            · have hq0 : u / (d + 3) = 0 := by omega
              have hmod := Nat.div_add_mod u (d + 3)
              rw [hq0, mul_zero, zero_add] at hmod
              rw [hq0] at hu; omega
          have hgb1 : 2 ≤ gapBound L d k 1 := by
            unfold gapBound at hgb2 ⊢; dsimp only at hgb2 ⊢
            by_cases hL2 : L < (2 - (2 + 1) / 2) + (2 + 1) / 2 * (d + 2)
            · rw [if_pos hL2] at hgb2; omega
            · rw [if_neg hL2] at hgb2
              have hL1 : ¬ L < (1 - (1 + 1) / 2) + (1 + 1) / 2 * (d + 2) := by omega
              rw [if_neg hL1, if_neg (by omega : ¬ (k ≤ 2 * d + 2 ∧ 2 ≤ 1))]
              have hLk : 2 ≤ L - k := by
                by_cases hk : k ≤ 2 * d + 2
                · rw [if_pos ⟨hk, le_rfl⟩] at hgb2
                  by_cases hdk : d + 2 ≤ k
                  · rw [if_pos hdk] at hgb2
                    rcases le_max_iff.mp hgb2 with ha | hv
                    · have := halpha2 _ ha; omega
                    · have := (Nat.le_div_iff_mul_le (by omega : 0 < d + 3)).mp hv; omega
                  · rw [if_neg hdk] at hgb2; omega
                · rw [if_neg (fun h => hk h.1)] at hgb2
                  have := halpha2 _ hgb2; omega
              have hsub : L - (1 - (1 + 1) / 2) - ((1 + 1) / 2 - 1) * (d + 2) - k = L - k := by omega
              rw [hsub]; unfold alphaIv
              by_cases hq0 : (L - k) / (d + 3) = 0
              · have hmod := Nat.div_add_mod (L - k) (d + 3)
                rw [hq0, mul_zero, zero_add] at hmod
                rw [hq0]; omega
              · omega
          have hb0_1 : 2 ≤ min dmax (gapBound L d k 1) := le_min hdmax2 hgb1
          have hstep2 : ∀ (P : Prop) [Decidable P] (a b : ℕ), 2 ≤ a → (P → 2 ≤ b) → 2 ≤ (if P then min a b else a) := by
            intro P _ a b ha hb
            by_cases hP : P
            · rw [if_pos hP]; exact le_min ha (hb hP)
            · rw [if_neg hP]; exact ha
          have hb1_1 := hstep2 (2 * d + 3 ≤ k ∧ k < L) _
            (2 * (L + 2 * d + 3 - k) / (d + 3) - 1) hb0_1 (fun hc => by
            have h2v := le_trans hb1_2 (hite_right (2 * d + 3 ≤ k ∧ k < L) _ _ hc); omega)
          have hb2_1 := hstep2 (d + 2 ≤ k ∧ k ≤ 2 * d + 2 ∧ k < L) _
            ((2 * L - (k - d) * 1) / (d + 3)) hb1_1 (fun hc => by
            have h2v := le_trans hb2_2 (hite_right (d + 2 ≤ k ∧ k ≤ 2 * d + 2 ∧ k < L) _ _ hc)
            exact le_trans h2v (Nat.div_le_div_right (Nat.sub_le_sub_left (Nat.mul_le_mul_left (k - d) (show 1 ≤ 2 by decide)) (2 * L))))
          exact hstep2 (d = 1 ∧ 3 ≤ k ∧ k < L ∧ 10 ≤ L) _
            (L - k + 2 + L / (k - 1) - 2 * 1) hb2_1 (fun hc => by
            have h2v := le_trans ht2 (hite_right (d = 1 ∧ 3 ≤ k ∧ k < L ∧ 10 ≤ L) _ _ hc)
            dsimp only [L] at h2v ⊢; omega)
    cases y0_del
    · simpa using ht12 (by simpa using hf0_2)
    · simp only [↓reduceIte] at hf0_2 ⊢
      by_cases hd1 : d = 1
      · rw [if_pos hd1] at hf0_2 ⊢
        exact le_min (ht12 (le_trans hf0_2 (min_le_left _ _))) (by have := le_trans hf0_2 (min_le_right _ _); omega)
      · rw [if_neg hd1] at hf0_2 ⊢
        by_cases hd2 : d = 2
        · rw [if_pos hd2] at hf0_2 ⊢
          exact le_min (ht12 (le_trans hf0_2 (min_le_left _ _))) (by have := le_trans hf0_2 (min_le_right _ _); omega)
        · rw [if_neg hd2] at hf0_2 ⊢; exact ht12 hf0_2
  have hf1_1 : 1 ≤ (symStep dmax f0).getD 1 0 := by
    simp only [symStep]; rw [getD_map_range _ 1 (by omega), if_neg (by omega)]
    exact foldl_sym_ge f0 1 (f0.getD 1 0) 1 le_rfl (by omega) (by omega)
  simp only [getF, symStep]; rw [getD_map_range _ 1 (by omega), if_neg (by omega)]
  exact foldl_sym_ge (symStep dmax f0) 1 ((symStep dmax f0).getD 1 0) 1 le_rfl hf1_1 hf1_1

lemma getF_min_sound {α : Type} {m d k M : ℕ} {y0_del : Bool} {P : α → α → Prop} {w : α → ℕ}
    (hm : 5 ≤ m) (hd : 1 ≤ d)
    (hPsym : ∀ x y, P x y → P y x)
    (hw : ∀ x, w x ≤ dCSharp m d)
    (hF : ∀ x y, P x y → w y ≤ (getF m d k y0_del).getD (w x) 0) :
    ∀ x y, P x y → min (w y) M ≤ (getF m d k y0_del).getD (min (w x) M) 0 := by
  intro x y hxy
  have hxy1 := hF x y hxy
  have hyx1 := hF y x (hPsym x y hxy)
  by_cases hM0 : M = 0
  · subst hM0; simp
  · by_cases hwxM : w x ≤ M
    · have h1 : min (w x) M = w x := min_eq_left hwxM
      rw [h1]; exact le_trans (min_le_left _ _) hxy1
    · have h1 : min (w x) M = M := min_eq_right (by omega)
      rw [h1]
      by_cases hM2 : 2 ≤ M
      · exact le_trans (min_le_left _ _)
          (le_trans hxy1 (getF_anti_ge2 m d k y0_del hm hd M (w x) hM2 (by omega) (hw x)))
      · have hM1 : M = 1 := by omega
        subst hM1
        by_cases hwy0 : w y = 0
        · rw [hwy0]; simp
        · by_cases hwy1 : w y = 1
          · rw [hwy1] at hyx1 ⊢; omega
          · have h2 : 2 ≤ (getF m d k y0_del).getD 2 0 :=
              le_trans (by omega : 2 ≤ w y)
                (le_trans hxy1 (getF_anti_ge2 m d k y0_del hm hd 2 (w x) le_rfl (by omega) (hw x)))
            exact le_trans (min_le_right _ _) (getF_one_ge_two_of_two_ge_two m d k y0_del hm hd h2)

lemma coupledSideExcessR2_sound {α : Type} [DecidableEq α]
    {S : Finset α} {w1 w2 : α → ℕ} {f1 f2 : List ℕ} {M_cur M_new W1 W2 m1 m2 : ℕ}
    (hM_lt : M_new < M_cur)
    (hM_eq : M_new = min M_cur (m1 + m2))
    (hm1 : m1 = m0OfF f1 W1) (hm2 : m2 = m0OfF f2 W2)
    (hW1 : W1 ≤ f1.length - 1) (hW2 : W2 ≤ f2.length - 1)
    (hw1 : ∀ v ∈ S, w1 v ≤ W1) (hw2 : ∀ v ∈ S, w2 v ≤ W2)
    (hf1 : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → w1 y ≤ f1.getD (w1 x) 0)
    (hf2 : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → w2 y ≤ f2.getD (w2 x) 0) :
    ∑ v ∈ S, (min M_cur (w1 v + w2 v) - min M_new (w1 v + w2 v)) ≤
      coupledSideExcessR2 M_cur M_new W1 W2 m1 m2 f1 f2 := by
  have hM_sum : M_new = m1 + m2 := by omega
  let E := S.filter fun v => M_new < min M_cur (w1 v + w2 v)
  have hsum_E : ∑ v ∈ S, (min M_cur (w1 v + w2 v) - min M_new (w1 v + w2 v)) =
      ∑ v ∈ E, (min M_cur (w1 v + w2 v) - M_new) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : M_new < min M_cur (w1 v + w2 v)
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega
  rw [hsum_E]
  let E1 := S.filter fun v => m1 < w1 v
  let E2 := S.filter fun v => m2 < w2 v
  have hE1_card : E1.card ≤ 1 := by
    dsimp [E1]; rw [hm1]; exact at_most_one_above_m0 (fun v hv => le_min (hw1 v hv) (le_trans (hw1 v hv) hW1)) hf1
  have hE2_card : E2.card ≤ 1 := by
    dsimp [E2]; rw [hm2]; exact at_most_one_above_m0 (fun v hv => le_min (hw2 v hv) (le_trans (hw2 v hv) hW2)) hf2
  have hE_sub : E ⊆ E1 ∪ E2 := by
    intro v hv; obtain ⟨hvS, hvgt⟩ := mem_filter.mp hv
    rw [Finset.mem_union, mem_filter, mem_filter]
    by_contra hnot; push Not at hnot
    have := hnot.1 hvS; have := hnot.2 hvS; omega
  have hE_card : E.card ≤ 2 := le_trans (Finset.card_le_card hE_sub) (le_trans (Finset.card_union_le _ _) (by omega))
  simp only [coupledSideExcessR2, if_neg (by omega : ¬ M_cur ≤ M_new)]
  set hi1 := min W1 (f1.length - 1)
  set hi2 := min W2 (f2.length - 1)
  have hhi1 : hi1 = W1 := min_eq_left hW1
  have hhi2 : hi2 = W2 := min_eq_left hW2
  have hbase : ∀ (l1 : List ℕ) (init : ℕ),
      init ≤ l1.foldl (fun acc1 j1 =>
        let s1 := m1 + 1 + j1
        let v21 := f1.getD s1 0
        (List.range (hi2 - m2)).foldl (fun acc2 j2 =>
          let s2 := m2 + 1 + j2
          let v12 := f2.getD s2 0
          let e1 := min M_cur (s1 + v12) - M_new
          let e2 := min M_cur (v21 + s2) - M_new
          max acc2 (e1 + e2)) acc1) init := by
    intro l1; induction l1 with
    | nil => intro init; exact le_rfl
    | cons a t ih =>
      intro init; simp only [List.foldl_cons]
      exact le_trans (foldl_max_ge _ _ init).1 (ih _)
  by_cases hE0 : E.card = 0
  · rw [Finset.card_eq_zero.mp hE0]; simp
  · by_cases hE1 : E.card = 1
    · obtain ⟨v, hEv⟩ := Finset.card_eq_one.mp hE1
      rw [hEv, Finset.sum_singleton]
      exact le_trans (by omega : min M_cur (w1 v + w2 v) - M_new ≤ M_cur - M_new) (hbase _ _)
    · have hE2 : E.card = 2 := by omega
      obtain ⟨u, v, huv, hEuv⟩ := Finset.card_eq_two.mp hE2
      rw [hEuv, Finset.sum_pair huv]
      have huE : u ∈ E := by rw [hEuv]; simp
      have hvE : v ∈ E := by rw [hEuv]; simp
      have huS : u ∈ S := (mem_filter.mp huE).1
      have hvS : v ∈ S := (mem_filter.mp hvE).1
      have hpair_cases : (m1 < w1 u ∧ m2 < w2 v) ∨ (m1 < w1 v ∧ m2 < w2 u) := by
        have huU := hE_sub huE; have hvU := hE_sub hvE
        rw [Finset.mem_union, mem_filter, mem_filter] at huU hvU
        rcases huU with ⟨_, hu1⟩ | ⟨_, hu2⟩ <;> rcases hvU with ⟨_, hv1⟩ | ⟨_, hv2⟩
        · exfalso
          have hsub : ({u, v} : Finset α) ⊆ E1 := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact mem_filter.mpr ⟨by assumption, by assumption⟩
          have := Finset.card_le_card hsub; rw [Finset.card_pair huv] at this; omega
        · exact Or.inl ⟨hu1, hv2⟩
        · exact Or.inr ⟨hv1, hu2⟩
        · exfalso
          have hsub : ({u, v} : Finset α) ⊆ E2 := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact mem_filter.mpr ⟨by assumption, by assumption⟩
          have := Finset.card_le_card hsub; rw [Finset.card_pair huv] at this; omega
      have hhit : ∀ (a b : α), a ∈ S → b ∈ S → a ≠ b → m1 < w1 a → m2 < w2 b →
          (min M_cur (w1 a + w2 a) - M_new) + (min M_cur (w1 b + w2 b) - M_new) ≤
            (List.range (hi1 - m1)).foldl (fun acc1 j1 =>
              let s1 := m1 + 1 + j1
              let v21 := f1.getD s1 0
              (List.range (hi2 - m2)).foldl (fun acc2 j2 =>
                let s2 := m2 + 1 + j2
                let v12 := f2.getD s2 0
                let e1 := min M_cur (s1 + v12) - M_new
                let e2 := min M_cur (v21 + s2) - M_new
                max acc2 (e1 + e2)) acc1) (M_cur - M_new) := by
        intro a b haS hbS hab ha1 hb2
        have hwa : w1 a ≤ hi1 := by rw [hhi1]; exact hw1 a haS
        have hwb : w2 b ≤ hi2 := by rw [hhi2]; exact hw2 b hbS
        have hwa2 : w2 a ≤ f2.getD (w2 b) 0 := hf2 b hbS a haS hab.symm
        have hwb1 : w1 b ≤ f1.getD (w1 a) 0 := hf1 a haS b hbS hab
        set j1 := w1 a - m1 - 1
        set j2 := w2 b - m2 - 1
        have hj1_mem : j1 ∈ List.range (hi1 - m1) := List.mem_range.mpr (by omega)
        have hj2_mem : j2 ∈ List.range (hi2 - m2) := List.mem_range.mpr (by omega)
        have hs1_eq : m1 + 1 + j1 = w1 a := by omega
        have hs2_eq : m2 + 1 + j2 = w2 b := by omega
        have hfold_hit : ∀ (l1 : List ℕ) (init : ℕ), j1 ∈ l1 →
            ((min M_cur (m1 + 1 + j1 + f2.getD (m2 + 1 + j2) 0) - M_new) +
             (min M_cur (f1.getD (m1 + 1 + j1) 0 + (m2 + 1 + j2)) - M_new)) ≤
            l1.foldl (fun acc1 j1' =>
              let s1 := m1 + 1 + j1'
              let v21 := f1.getD s1 0
              (List.range (hi2 - m2)).foldl (fun acc2 j2' =>
                let s2 := m2 + 1 + j2'
                let v12 := f2.getD s2 0
                let e1 := min M_cur (s1 + v12) - M_new
                let e2 := min M_cur (v21 + s2) - M_new
                max acc2 (e1 + e2)) acc1) init := by
          intro l1; induction l1 with
          | nil => intro _ h; simp at h
          | cons x xs ih =>
            intro init hx; simp only [List.foldl_cons, List.mem_cons] at hx ⊢
            rcases hx with rfl | hxs
            · exact le_trans ((foldl_max_ge (List.range (hi2 - m2)) (fun j2' =>
                (min M_cur (m1 + 1 + j1 + f2.getD (m2 + 1 + j2') 0) - M_new) +
                (min M_cur (f1.getD (m1 + 1 + j1) 0 + (m2 + 1 + j2')) - M_new)) init).2 j2 hj2_mem) (hbase xs _)
            · exact ih _ hxs
        have h1 := hfold_hit (List.range (hi1 - m1)) (M_cur - M_new) hj1_mem
        rw [hs1_eq, hs2_eq] at h1
        have hle1 : min M_cur (w1 a + w2 a) - M_new ≤ min M_cur (w1 a + f2.getD (w2 b) 0) - M_new := by omega
        have hle2 : min M_cur (w1 b + w2 b) - M_new ≤ min M_cur (f1.getD (w1 a) 0 + w2 b) - M_new := by omega
        omega
      rcases hpair_cases with ⟨hu1, hv2⟩ | ⟨hv1, hu2⟩
      · exact hhit u v huS hvS huv hu1 hv2
      · rw [Nat.add_comm]; exact hhit v u hvS huS huv.symm hv1 hu2

lemma telescope_bad_sum {α : Type} [DecidableEq α] {k B W : ℕ}
    (S : Fin (k + 1) → Finset α) (w : α → ℕ) (c : Fin k → ℕ)
    (hS_anti : ∀ j : Fin k, S j.succ ⊆ S j.castSucc)
    (hc_anti : ∀ j1 j2 : Fin k, j1.val ≤ j2.val → c j2 ≤ c j1)
    (hw : ∀ v ∈ S 0, w v ≤ W)
    (hbad : ∀ j : Fin k, ((S j.castSucc).filter (fun v => c j < w v)).card ≤ B) :
    ∑ j : Fin k, ∑ v ∈ S j.castSucc \ S j.succ, (w v - c j) ≤
      if hk : 0 < k then B * (W - c ⟨k - 1, by omega⟩) else 0 := by
  by_cases hk : 0 < k
  · rw [dif_pos hk]
    have hS_mono_all : ∀ i j : Fin (k + 1), i.val ≤ j.val → S j ⊆ S i := by
      intro i j hij
      have hgen : ∀ d : ℕ, ∀ (hi : i.val + d ≤ k), S ⟨i.val + d, by omega⟩ ⊆ S i := by
        intro d; induction d with
        | zero => intro _; exact Finset.Subset.refl _
        | succ d ih =>
          intro hi
          have hstep := hS_anti ⟨i.val + d, by omega⟩
          exact Finset.Subset.trans hstep (ih (by omega))
      have hEq : (⟨i.val + (j.val - i.val), by omega⟩ : Fin (k + 1)) = j := Fin.ext (by dsimp; omega)
      rw [← hEq]; exact hgen (j.val - i.val) (by omega)
    let c_last := c ⟨k - 1, by omega⟩
    let X := Finset.Ico c_last W
    have hsub_eq : ∀ (j : Fin k) (v : α), v ∈ S j.castSucc \ S j.succ →
        w v - c j = ∑ x ∈ X, if c j ≤ x ∧ x < w v then 1 else 0 := by
      intro j v hv
      have hv0 : v ∈ S 0 := hS_mono_all 0 j.castSucc (Nat.zero_le _) (Finset.mem_sdiff.mp hv).1
      have hwv : w v ≤ W := hw v hv0
      have hcj_ge : c_last ≤ c j := by
        dsimp [c_last]; exact hc_anti j ⟨k - 1, by omega⟩ (by have := j.isLt; dsimp; omega)
      rw [Finset.sum_boole, Nat.cast_id]
      have hfilt : X.filter (fun x => c j ≤ x ∧ x < w v) = Finset.Ico (c j) (w v) := by
        ext x; simp only [X, mem_filter, Finset.mem_Ico]; omega
      rw [hfilt, Nat.card_Ico]
    calc ∑ j : Fin k, ∑ v ∈ S j.castSucc \ S j.succ, (w v - c j)
        = ∑ j : Fin k, ∑ v ∈ S j.castSucc \ S j.succ, ∑ x ∈ X, if c j ≤ x ∧ x < w v then 1 else 0 := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v hv => hsub_eq j v hv
      _ = ∑ j : Fin k, ∑ x ∈ X, ∑ v ∈ S j.castSucc \ S j.succ, if c j ≤ x ∧ x < w v then 1 else 0 := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ x ∈ X, ∑ j : Fin k, ∑ v ∈ S j.castSucc \ S j.succ, if c j ≤ x ∧ x < w v then 1 else 0 :=
            Finset.sum_comm
      _ ≤ ∑ x ∈ X, B := by
            apply Finset.sum_le_sum; intro x hx
            have hx_ge : c_last ≤ x := (Finset.mem_Ico.mp hx).1
            have hex : ∃ n : ℕ, ∃ hn : n < k, c ⟨n, hn⟩ ≤ x := ⟨k - 1, by omega, hx_ge⟩
            let n0 := Nat.find hex
            obtain ⟨hn0, hc0⟩ := Nat.find_spec hex
            let j0 : Fin k := ⟨n0, hn0⟩
            have hmin : ∀ j : Fin k, c j ≤ x → j0.val ≤ j.val := fun j hcj =>
              Nat.find_min' hex ⟨j.isLt, hcj⟩
            let L : Fin k → Finset α := fun j => (S j.castSucc \ S j.succ).filter (fun v => c j ≤ x ∧ x < w v)
            have hsum_L : ∑ j : Fin k, ∑ v ∈ S j.castSucc \ S j.succ, (if c j ≤ x ∧ x < w v then 1 else 0) =
                ∑ j : Fin k, (L j).card := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_boole, Nat.cast_id]
            rw [hsum_L]
            have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) L := by
              intro j1 _ j2 _ hne
              change Disjoint (L j1) (L j2)
              rw [Finset.disjoint_left]; intro v hv1 hv2
              have h1 := Finset.mem_sdiff.mp (mem_filter.mp hv1).1
              have h2 := Finset.mem_sdiff.mp (mem_filter.mp hv2).1
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
              · exact h1.2 (hS_mono_all j1.succ j2.castSucc (by dsimp; omega) h2.1)
              · exact h2.2 (hS_mono_all j2.succ j1.castSucc (by dsimp; omega) h1.1)
            rw [← Finset.card_biUnion hdisj]
            have hsub : Finset.univ.biUnion L ⊆ (S j0.castSucc).filter (fun v => c j0 < w v) := by
              intro v hv
              obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hv
              obtain ⟨hvs, hcj, hxw⟩ := mem_filter.mp hvj
              have hj0 : j0.val ≤ j.val := hmin j hcj
              exact mem_filter.mpr ⟨hS_mono_all j0.castSucc j.castSucc (by dsimp; omega) (Finset.mem_sdiff.mp hvs).1,
                by have hj0c : c j0 ≤ x := hc0; omega⟩
            exact le_trans (Finset.card_le_card hsub) (hbad j0)
      _ = B * (W - c_last) := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, Nat.mul_comm]
  · rw [dif_neg hk]
    have hk0 : k = 0 := by omega
    subst hk0; simp

/-! === Part 3A: Side-Swap, `phi2` Core Lower Bound, Discharging Subcore, and `checkLinearIv_sound` -/

def swapGraph {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) : SimpleGraph (Fin b ⊕ Fin a) where
  Adj u v := G.Adj u.swap v.swap
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.ne rfl⟩

lemma swap_involution {a b : ℕ} (u : Fin a ⊕ Fin b) : u.swap.swap = u := by
  cases u <;> rfl

lemma swap_injective {a b : ℕ} : Function.Injective (Sum.swap : Fin a ⊕ Fin b → Fin b ⊕ Fin a) :=
  fun u v h => by rw [← swap_involution u, ← swap_involution v, h]

lemma swapGraph_bip {a b : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)}
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) :
    ∀ u v, (swapGraph G).Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
  intro u v h
  have h1 := hbip u.swap v.swap h
  cases u <;> cases v <;> simp_all

lemma swapGraph_noC {a b k : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)}
    (hnoC : ¬ (cycleGraph (2 * k) ⊑ G)) :
    ¬ (cycleGraph (2 * k) ⊑ swapGraph G) := by
  intro ⟨emb⟩
  apply hnoC
  refine ⟨⟨⟨fun i => (emb i).swap, fun h => emb.toHom.map_rel h⟩, fun i j h => emb.injective (swap_injective h)⟩⟩

lemma swapGraph_bipEdgesIn {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) (S : Finset (Fin a ⊕ Fin b)) :
    bipEdgesIn (swapGraph G) (S.image Sum.swap) = bipEdgesIn G S := by
  simp only [bipEdgesIn]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and, Finset.mem_image] at hp ⊢
    obtain ⟨⟨u, hu, huq⟩, ⟨v, hv, hvq⟩, hadj⟩ := hp
    have hu' : u = Sum.inr p.1 := by rw [← swap_involution u, huq]; rfl
    have hv' : v = Sum.inl p.2 := by rw [← swap_involution v, hvq]; rfl
    subst hu'; subst hv'
    have hadj' : G.Adj (Sum.inr p.1) (Sum.inl p.2) := hadj
    exact ⟨hv, hu, hadj'.symm⟩
  · intro p1 _ p2 _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq
    refine ⟨(q.2, q.1), ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and, Finset.mem_image]
    exact ⟨⟨Sum.inr q.2, hq.2.1, rfl⟩, ⟨Sum.inl q.1, hq.1, rfl⟩, hq.2.2.symm⟩

lemma swapGraph_deg {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) (S : Finset (Fin a ⊕ Fin b)) (v : Fin b ⊕ Fin a) :
    ((S.image Sum.swap).filter ((swapGraph G).Adj v)).card = (S.filter (G.Adj v.swap)).card := by
  refine Finset.card_bij (fun w _ => w.swap) ?_ (fun _ _ _ _ h => swap_injective h) ?_
  · intro w hw
    simp only [mem_filter, Finset.mem_image] at hw ⊢
    obtain ⟨⟨u, hu, rfl⟩, hadj⟩ := hw
    have hadj' : G.Adj v.swap u := by simpa [swapGraph, swap_involution] using hadj
    rw [swap_involution]
    exact ⟨hu, hadj'⟩
  · intro u hu
    simp only [mem_filter] at hu
    refine ⟨u.swap, ?_, swap_involution u⟩
    simp only [mem_filter, Finset.mem_image]
    exact ⟨⟨u, hu.1, rfl⟩, by change G.Adj v.swap u.swap.swap; rw [swap_involution]; exact hu.2⟩

lemma swapGraph_phi2 {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (u : Fin a ⊕ Fin b → ℕ) :
    phi2 (S.image Sum.swap) (fun v => u v.swap) = phi2 S u := by
  simp only [phi2]
  have hsum : ∑ v ∈ S.image Sum.swap, u v.swap = ∑ v ∈ S, u v := by
    rw [Finset.sum_image (fun _ _ _ _ h => swap_injective h)]
    refine Finset.sum_congr rfl fun v _ => by rw [swap_involution]
  have himg : (S.image Sum.swap).offDiag.image (fun p => u p.1.swap + u p.2.swap) =
      S.offDiag.image (fun p => u p.1 + u p.2) := by
    ext x; simp only [Finset.mem_image, Finset.mem_offDiag]
    constructor
    · rintro ⟨⟨p1, p2⟩, ⟨⟨v1, hv1, rfl⟩, ⟨v2, hv2, rfl⟩, hne⟩, rfl⟩
      rw [swap_involution, swap_involution]
      exact ⟨(v1, v2), ⟨hv1, hv2, fun h => hne (congrArg Sum.swap h)⟩, rfl⟩
    · rintro ⟨⟨v1, v2⟩, ⟨hv1, hv2, hne⟩, rfl⟩
      refine ⟨(v1.swap, v2.swap), ⟨⟨v1, hv1, rfl⟩, ⟨v2, hv2, rfl⟩, fun h => hne (swap_injective h)⟩, ?_⟩
      rw [swap_involution, swap_involution]
  rw [hsum, himg]

lemma swapGraph_conn {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) (S : Finset (Fin a ⊕ Fin b))
    (hc : (G.induce (S : Set (Fin a ⊕ Fin b))).Connected) :
    ((swapGraph G).induce ((S.image Sum.swap : Finset (Fin b ⊕ Fin a)) : Set (Fin b ⊕ Fin a))).Connected := by
  let e : (S : Set (Fin a ⊕ Fin b)) ≃ ((S.image Sum.swap : Finset (Fin b ⊕ Fin a)) : Set (Fin b ⊕ Fin a)) :=
    { toFun := fun x => ⟨x.1.swap, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp x.2))⟩
      invFun := fun y => ⟨y.1.swap, by
        have hy := Finset.mem_image.mp (Finset.mem_coe.mp y.2)
        obtain ⟨u, hu, huq⟩ := hy; rw [← huq, swap_involution]; exact Finset.mem_coe.mpr hu⟩
      left_inv := fun x => Subtype.ext (swap_involution x.1)
      right_inv := fun y => Subtype.ext (swap_involution y.1) }
  let iso : G.induce (S : Set (Fin a ⊕ Fin b)) ≃g
      (swapGraph G).induce ((S.image Sum.swap : Finset (Fin b ⊕ Fin a)) : Set (Fin b ⊕ Fin a)) :=
    { toEquiv := e
      map_rel_iff' := by intro x y; simp [swapGraph, e, swap_involution] }
  exact iso.connected_iff.mp hc

lemma swapGraph_two_conn {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) (S : Finset (Fin a ⊕ Fin b))
    (h2 : ∀ x : (S : Set (Fin a ⊕ Fin b)), ((G.induce (S : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}).Connected) :
    ∀ x : ((S.image Sum.swap : Finset (Fin b ⊕ Fin a)) : Set (Fin b ⊕ Fin a)),
      (((swapGraph G).induce ((S.image Sum.swap : Finset (Fin b ⊕ Fin a)) : Set (Fin b ⊕ Fin a))).induce {z | z ≠ x}).Connected := by
  intro x
  have hxS : x.1.swap ∈ S := by
    obtain ⟨u, hu, huq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp x.2)
    rw [← huq, swap_involution]; exact hu
  let x0 : (S : Set (Fin a ⊕ Fin b)) := ⟨x.1.swap, Finset.mem_coe.mpr hxS⟩
  let e : {z : (S : Set (Fin a ⊕ Fin b)) // z ≠ x0} ≃
      {z : ((S.image Sum.swap : Finset (Fin b ⊕ Fin a)) : Set (Fin b ⊕ Fin a)) // z ≠ x} :=
    { toFun := fun z => ⟨⟨z.1.1.swap, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp z.1.2))⟩,
        fun h => z.2 (Subtype.ext (show z.1.1 = x.1.swap from by
          have h1 : z.1.1.swap = x.1 := congrArg Subtype.val h
          rw [← h1, swap_involution]))⟩
      invFun := fun z => ⟨⟨z.1.1.swap, by
          obtain ⟨u, hu, huq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp z.1.2)
          rw [← huq, swap_involution]; exact Finset.mem_coe.mpr hu⟩,
        fun h => z.2 (Subtype.ext (by
          have h1 : z.1.1.swap = x.1.swap := congrArg Subtype.val h
          exact swap_injective h1))⟩
      left_inv := fun z => Subtype.ext (Subtype.ext (swap_involution z.1.1))
      right_inv := fun z => Subtype.ext (Subtype.ext (swap_involution z.1.1)) }
  let iso : (G.induce (S : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x0} ≃g
      ((swapGraph G).induce ((S.image Sum.swap : Finset (Fin b ⊕ Fin a)) : Set (Fin b ⊕ Fin a))).induce {z | z ≠ x} :=
    { toEquiv := e
      map_rel_iff' := by intro u v; simp [swapGraph, e, swap_involution] }
  exact iso.connected_iff.mp (h2 x0)

lemma swapGraph_walk_iff {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) {u v : Fin b ⊕ Fin a} :
    ∀ k : ℕ, (∃ P : (swapGraph G).Walk u v, P.IsPath ∧ P.length = k) ↔
      (∃ P : G.Walk u.swap v.swap, P.IsPath ∧ P.length = k) := by
  intro k
  let hom1 : swapGraph G →g G := ⟨Sum.swap, fun h => h⟩
  let hom2 : G →g swapGraph G := ⟨Sum.swap, fun h => by simp [swapGraph, swap_involution]; exact h⟩
  constructor
  · rintro ⟨P, hPp, hPl⟩
    refine ⟨P.map hom1, ?_, by simp [hPl]⟩
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
    exact hPp.support_nodup.map swap_injective
  · rintro ⟨P, hPp, hPl⟩
    refine ⟨(P.map hom2).copy (swap_involution u) (swap_involution v), ?_, by simp [hPl]⟩
    rw [SimpleGraph.Walk.isPath_copy, SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
    exact hPp.support_nodup.map swap_injective

lemma phi2_core_lower {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) (K : Finset (Fin a ⊕ Fin b))
    (w : Fin a ⊕ Fin b → ℕ) (lam C P_acc : ℕ)
    (hK2 : 2 ≤ K.card)
    (hbound : ∀ v ∈ K, lam * w v + P_acc ≤ C)
    (hphi : phi2 K (fun v => C - lam * w v - P_acc) < 1000 * bipEdgesIn G K) :
    C * (K.card - 2) < 1000 * bipEdgesIn G K + lam * (∑ v ∈ K, w v) + P_acc * K.card := by
  set u : Fin a ⊕ Fin b → ℕ := fun v => C - lam * w v - P_acc
  have hsum : (∑ v ∈ K, u v) + lam * (∑ v ∈ K, w v) + P_acc * K.card = C * K.card := by
    have h1 : ∑ v ∈ K, (u v + lam * w v + P_acc) = ∑ _v ∈ K, C :=
      Finset.sum_congr rfl fun v hv => by have := hbound v hv; dsimp [u]; omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, Nat.mul_comm K.card P_acc,
      Nat.mul_comm K.card C] at h1
    exact h1
  have hmax_le : (K.offDiag.image (fun p => u p.1 + u p.2)).max.getD 0 ≤ 2 * C := by
    cases hm : (K.offDiag.image (fun p => u p.1 + u p.2)).max with
    | bot => exact Nat.zero_le _
    | coe m =>
      have hmem := Finset.mem_of_max hm
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hmem
      change u p.1 + u p.2 ≤ 2 * C
      dsimp [u]; omega
  simp only [phi2] at hphi
  have hC2 : C * (K.card - 2) + 2 * C = C * K.card := by
    calc C * (K.card - 2) + 2 * C = C * (K.card - 2 + 2) := by ring
      _ = C * K.card := by congr 1; omega
  omega

lemma phi2_discharge_subcore {a b : ℕ}
    (hT2 : Top2CoreEngine)
    (G : SimpleGraph (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (K : Finset (Fin a ⊕ Fin b)) (hK3 : 3 ≤ K.card)
    (w w' : Fin a ⊕ Fin b → ℕ) {W' lam C P_acc dc dp : ℕ}
    (hw'_le_w : ∀ v ∈ K, w' v ≤ w v)
    (hw'_le_W' : ∀ v ∈ K, w' v ≤ W')
    (hdc_lt : dc < C)
    (hC_pos : lam * W' + (P_acc + dp) + 2000 < C - dc)
    (hw_bound : ∀ v ∈ K, lam * w v + P_acc ≤ C)
    (hdisch : lam * (∑ v ∈ K, (w v - w' v)) ≤ dp * K.card)
    (hdc_ge : 2 * dp ≤ dc * (K.card - 2))
    (hphi : phi2 K (fun v => C - lam * w v - P_acc) < 1000 * bipEdgesIn G K) :
    let C' := C - dc
    let P' := P_acc + dp
    let d' := (C' - lam * W' - P') / 1000 + 1
    ∃ K' ⊆ K, 4 ≤ K'.card ∧
      (G.induce (K' : Set (Fin a ⊕ Fin b))).Connected ∧
      (∀ x : (K' : Set (Fin a ⊕ Fin b)),
        ((G.induce (K' : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}).Connected) ∧
      (∀ x y : (K' : Set (Fin a ⊕ Fin b)), x ≠ y →
        ((G.induce (K' : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x ∧ z ≠ y}).Connected) ∧
      phi2 K' (fun v => C' - lam * w' v - P') < 1000 * bipEdgesIn G K' ∧
      ∀ v ∈ K', d' ≤ (K'.filter (G.Adj v)).card := by
  intro C' P' d'
  let u : Fin a ⊕ Fin b → ℕ := fun v => C - lam * w v - P_acc
  let u' : Fin a ⊕ Fin b → ℕ := fun v => C' - lam * w' v - P'
  let u'_min : ℕ := C' - lam * W' - P'
  have hu'_ge_min : ∀ v ∈ K, u'_min ≤ u' v := fun v hv => by
    have := hw'_le_W' v hv
    have : lam * w' v ≤ lam * W' := Nat.mul_le_mul_left lam this
    dsimp [u', u'_min, C', P']; omega
  have hu'_ge_u : ∀ v ∈ K, u v ≤ u' v + dc + dp := fun v hv => by
    have h1 := hw'_le_w v hv
    have h2 := hw'_le_W' v hv
    have h3 : lam * w' v ≤ lam * w v := Nat.mul_le_mul_left lam h1
    have h4 : lam * w' v ≤ lam * W' := Nat.mul_le_mul_left lam h2
    dsimp [u, u', C', P']; omega
  have hsum_u' : (∑ v ∈ K, u' v) + dc * K.card ≤ ∑ v ∈ K, u v := by
    have hA : (∑ v ∈ K, u v) + lam * (∑ v ∈ K, w v) + P_acc * K.card = C * K.card := by
      have h1 : ∑ v ∈ K, (u v + lam * w v + P_acc) = ∑ _v ∈ K, C :=
        Finset.sum_congr rfl fun v hv => by have := hw_bound v hv; dsimp [u]; omega
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, Nat.mul_comm K.card P_acc,
        Nat.mul_comm K.card C] at h1
      exact h1
    have hB : (∑ v ∈ K, u' v) + lam * (∑ v ∈ K, w' v) + P' * K.card = C' * K.card := by
      have h1 : ∑ v ∈ K, (u' v + lam * w' v + P') = ∑ _v ∈ K, C' :=
        Finset.sum_congr rfl fun v hv => by
          have := hw'_le_W' v hv
          have : lam * w' v ≤ lam * W' := Nat.mul_le_mul_left lam this
          dsimp [u', C', P']; omega
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, Nat.mul_comm K.card P',
        Nat.mul_comm K.card C'] at h1
      exact h1
    have hdiff : ∑ v ∈ K, w v = (∑ v ∈ K, w' v) + ∑ v ∈ K, (w v - w' v) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v hv => by have := hw'_le_w v hv; omega
    have hCeq : C' * K.card + dc * K.card = C * K.card := by
      rw [← Nat.add_mul]; congr 1; dsimp [C']; omega
    have hPeq : P' * K.card = P_acc * K.card + dp * K.card := by
      dsimp [P']; ring
    have hlam : lam * (∑ v ∈ K, w v) = lam * (∑ v ∈ K, w' v) + lam * (∑ v ∈ K, (w v - w' v)) := by
      rw [hdiff, Nat.mul_add]
    omega
  have hmax_u' : (K.offDiag.image (fun p => u p.1 + u p.2)).max.getD 0 ≤
      (K.offDiag.image (fun p => u' p.1 + u' p.2)).max.getD 0 + 2 * dc + 2 * dp := by
    cases hm : (K.offDiag.image (fun p => u p.1 + u p.2)).max with
    | bot => exact Nat.zero_le _
    | coe m =>
      have hmem := Finset.mem_of_max hm
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hmem
      have hp1 := (Finset.mem_offDiag.mp hp).1
      have hp2 := (Finset.mem_offDiag.mp hp).2.1
      have hle' : u' p.1 + u' p.2 ≤ (K.offDiag.image (fun p => u' p.1 + u' p.2)).max.getD 0 := by
        have hne : (K.offDiag.image (fun p => u' p.1 + u' p.2)).Nonempty :=
          ⟨u' p.1 + u' p.2, Finset.mem_image_of_mem _ hp⟩
        obtain ⟨m', hm'⟩ := Finset.max_of_nonempty hne
        rw [hm']; change u' p.1 + u' p.2 ≤ m'
        exact Finset.le_max_of_eq (Finset.mem_image_of_mem (fun p => u' p.1 + u' p.2) hp) hm'
      have h1 := hu'_ge_u p.1 hp1
      have h2 := hu'_ge_u p.2 hp2
      change u p.1 + u p.2 ≤ _
      omega
  have hphi' : phi2 K u' < 1000 * bipEdgesIn G K := by
    simp only [phi2] at hphi ⊢
    set s1 := ∑ v ∈ K, u v
    set s2 := ∑ v ∈ K, u' v
    set m1 := (K.offDiag.image (fun p => u p.1 + u p.2)).max.getD 0
    set m2 := (K.offDiag.image (fun p => u' p.1 + u' p.2)).max.getD 0
    have hdcK : dc * (K.card - 2) + 2 * dc = dc * K.card := by
      calc dc * (K.card - 2) + 2 * dc = dc * (K.card - 2 + 2) := by ring
        _ = dc * K.card := by congr 1; omega
    omega
  -- Reindex `K` to `Fin aK ⊕ Fin bK` and apply `Top2CoreEngine.1`!
  let KL := K.filter (fun v => v.isLeft)
  let KR := K.filter (fun v => v.isRight)
  set aK := KL.card
  set bK := KR.card
  have hKcard : aK + bK = K.card := by
    have hdisj : Disjoint KL KR := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have hv1 := (mem_filter.mp h1).2; have hv2 := (mem_filter.mp h2).2
      cases v <;> simp at hv1 hv2
    have hunion : KL ∪ KR = K := by
      ext v; simp only [mem_union, KL, KR, mem_filter]; cases v <;> simp
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  let eL : Fin aK ≃ {v : Fin a ⊕ Fin b // v ∈ KL} := (Fintype.equivFinOfCardEq (by simp [aK])).symm
  let eR : Fin bK ≃ {v : Fin a ⊕ Fin b // v ∈ KR} := (Fintype.equivFinOfCardEq (by simp [bK])).symm
  let emb : Fin aK ⊕ Fin bK → Fin a ⊕ Fin b := fun s =>
    match s with | Sum.inl x => (eL x).1 | Sum.inr y => (eR y).1
  have hemb_inj : Function.Injective emb := by
    intro s1 s2 heq
    cases s1 with
    | inl x1 =>
      cases s2 with
      | inl x2 => exact congrArg Sum.inl (eL.injective (Subtype.ext heq))
      | inr y2 =>
        have h1 := (mem_filter.mp (eL x1).2).2; have h2 := (mem_filter.mp (eR y2).2).2
        dsimp only [emb] at heq; rw [heq] at h1
        rcases hv : (eR y2).1 with i | j <;> rw [hv] at h1 h2 <;> simp at h1 h2
    | inr y1 =>
      cases s2 with
      | inl x2 =>
        have h1 := (mem_filter.mp (eR y1).2).2; have h2 := (mem_filter.mp (eL x2).2).2
        dsimp only [emb] at heq; rw [heq] at h1
        rcases hv : (eL x2).1 with i | j <;> rw [hv] at h1 h2 <;> simp at h1 h2
      | inr y2 => exact congrArg Sum.inr (eR.injective (Subtype.ext heq))
  have hemb_mem : ∀ s, emb s ∈ K := fun s => by
    cases s with
    | inl x => exact (mem_filter.mp (eL x).2).1
    | inr y => exact (mem_filter.mp (eR y).2).1
  have hemb_surj : ∀ v ∈ K, ∃ s, emb s = v := fun v hv => by
    cases hv' : v with
    | inl x => exact ⟨Sum.inl (eL.symm ⟨Sum.inl x, mem_filter.mpr ⟨hv' ▸ hv, rfl⟩⟩), by simp [emb]⟩
    | inr y => exact ⟨Sum.inr (eR.symm ⟨Sum.inr y, mem_filter.mpr ⟨hv' ▸ hv, rfl⟩⟩), by simp [emb]⟩
  let GK : SimpleGraph (Fin aK ⊕ Fin bK) :=
    { Adj := fun s1 s2 => G.Adj (emb s1) (emb s2)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  have hGK_bip : ∀ s1 s2, GK.Adj s1 s2 → (s1.isLeft ∧ s2.isRight) ∨ (s1.isRight ∧ s2.isLeft) := by
    intro s1 s2 h
    have hb := hbip _ _ h
    cases s1 with
    | inl x1 =>
      have h1 := (mem_filter.mp (eL x1).2).2
      cases s2 with
      | inl x2 =>
        have h2 := (mem_filter.mp (eL x2).2).2
        dsimp [emb] at hb
        rcases hv1 : (eL x1).1 with i1 | j1 <;> rcases hv2 : (eL x2).1 with i2 | j2 <;>
          (rw [hv1] at h1 hb; rw [hv2] at h2 hb; simp at h1 h2 hb)
      | inr _ => exact Or.inl ⟨rfl, rfl⟩
    | inr y1 =>
      have h1 := (mem_filter.mp (eR y1).2).2
      cases s2 with
      | inl _ => exact Or.inr ⟨rfl, rfl⟩
      | inr y2 =>
        have h2 := (mem_filter.mp (eR y2).2).2
        dsimp [emb] at hb
        rcases hv1 : (eR y1).1 with i1 | j1 <;> rcases hv2 : (eR y2).1 with i2 | j2 <;>
          (rw [hv1] at h1 hb; rw [hv2] at h2 hb; simp at h1 h2 hb)
  have himg_univ : (Finset.univ : Finset (Fin aK ⊕ Fin bK)).image emb = K := by
    ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨s, rfl⟩; exact hemb_mem s, hemb_surj v⟩
  have hphi_GK : phi2 (Finset.univ : Finset (Fin aK ⊕ Fin bK)) (fun s => u' (emb s)) = phi2 K u' := by
    simp only [phi2]
    have hsum : ∑ s : Fin aK ⊕ Fin bK, u' (emb s) = ∑ v ∈ K, u' v := by
      rw [← himg_univ, Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
    have himg : (Finset.univ : Finset (Fin aK ⊕ Fin bK)).offDiag.image (fun p => u' (emb p.1) + u' (emb p.2)) =
        K.offDiag.image (fun p => u' p.1 + u' p.2) := by
      ext x; simp only [Finset.mem_image, Finset.mem_offDiag, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨s1, s2⟩, hne, rfl⟩
        exact ⟨(emb s1, emb s2), ⟨hemb_mem s1, hemb_mem s2, fun h => hne (hemb_inj h)⟩, rfl⟩
      · rintro ⟨⟨v1, v2⟩, ⟨hv1, hv2, hne⟩, rfl⟩
        obtain ⟨s1, rfl⟩ := hemb_surj v1 hv1
        obtain ⟨s2, rfl⟩ := hemb_surj v2 hv2
        exact ⟨(s1, s2), fun h => hne (congrArg emb h), rfl⟩
    rw [hsum, himg]
  have hgetL_ex : ∀ x : Fin aK, ∃ i : Fin a, (eL x).1 = Sum.inl i := fun x => by
    have h1 := (mem_filter.mp (eL x).2).2
    rcases hv : (eL x).1 with i | j
    · exact ⟨i, rfl⟩
    · rw [hv] at h1; simp at h1
  have hgetR_ex : ∀ y : Fin bK, ∃ j : Fin b, (eR y).1 = Sum.inr j := fun y => by
    have h2 := (mem_filter.mp (eR y).2).2
    rcases hv : (eR y).1 with i | j
    · rw [hv] at h2; simp at h2
    · exact ⟨j, rfl⟩
  let getL (x : Fin aK) : Fin a := Classical.choose (hgetL_ex x)
  let getR (y : Fin bK) : Fin b := Classical.choose (hgetR_ex y)
  have hgetL : ∀ x : Fin aK, (eL x).1 = Sum.inl (getL x) := fun x => Classical.choose_spec (hgetL_ex x)
  have hgetR : ∀ y : Fin bK, (eR y).1 = Sum.inr (getR y) := fun y => Classical.choose_spec (hgetR_ex y)
  have hedge_GK : ∀ S : Finset (Fin aK ⊕ Fin bK), bipEdgesIn GK S = bipEdgesIn G (S.image emb) := by
    intro S
    simp only [bipEdgesIn]
    refine Finset.card_bij (fun p _ => (getL p.1, getR p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_univ, true_and, Finset.mem_image] at hp ⊢
      refine ⟨⟨Sum.inl p.1, hp.1, hgetL p.1⟩, ⟨Sum.inr p.2, hp.2.1, hgetR p.2⟩, ?_⟩
      have hadj : G.Adj (eL p.1).1 (eR p.2).1 := hp.2.2
      rwa [hgetL p.1, hgetR p.2] at hadj
    · intro p1 _ p2 _ heq
      have hx : getL p1.1 = getL p2.1 := congrArg Prod.fst heq
      have hy : getR p1.2 = getR p2.2 := congrArg Prod.snd heq
      have hx' : (eL p1.1).1 = (eL p2.1).1 := by rw [hgetL, hgetL, hx]
      have hy' : (eR p1.2).1 = (eR p2.2).1 := by rw [hgetR, hgetR, hy]
      exact Prod.ext (eL.injective (Subtype.ext hx')) (eR.injective (Subtype.ext hy'))
    · intro q hq
      simp only [mem_filter, mem_univ, true_and, Finset.mem_image] at hq
      obtain ⟨⟨s1, hs1, hs1eq⟩, ⟨s2, hs2, hs2eq⟩, hadj⟩ := hq
      cases s1 with
      | inr y1 =>
        have h1 := (mem_filter.mp (eR y1).2).2; dsimp [emb] at hs1eq; rw [hs1eq] at h1; simp at h1
      | inl x1 =>
        cases s2 with
        | inl x2 =>
          have h2 := (mem_filter.mp (eL x2).2).2; dsimp [emb] at hs2eq; rw [hs2eq] at h2; simp at h2
        | inr y2 =>
          refine ⟨(x1, y2), ?_, ?_⟩
          · simp only [mem_filter, mem_univ, true_and]
            exact ⟨hs1, hs2, by change G.Adj (emb (Sum.inl x1)) (emb (Sum.inr y2)); rw [hs1eq, hs2eq]; exact hadj⟩
          · have h1 : Sum.inl (getL x1) = Sum.inl q.1 := (hgetL x1).symm.trans hs1eq
            have h2 : Sum.inr (getR y2) = Sum.inr q.2 := (hgetR y2).symm.trans hs2eq
            exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
  have hphi_GK_lt : phi2 (Finset.univ : Finset (Fin aK ⊕ Fin bK)) (fun s => u' (emb s)) <
      1000 * bipEdgesIn GK Finset.univ := by
    rw [hphi_GK, hedge_GK, himg_univ]; exact hphi'
  obtain ⟨S', hS'4, hS'c, hS'2, hS'3, hS'phi, hS'deg⟩ :=
    hT2.1 1000 aK bK u'_min (by omega) (by dsimp [u'_min, C', P']; omega) (by omega)
      GK hGK_bip (fun s => u' (emb s)) (fun s => hu'_ge_min (emb s) (hemb_mem s)) hphi_GK_lt
  let K' := S'.image emb
  have hK'sub : K' ⊆ K := fun v hv => by
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hv; exact hemb_mem s
  have hK'card : K'.card = S'.card := Finset.card_image_of_injective S' hemb_inj
  let iso : GK.induce (S' : Set (Fin aK ⊕ Fin bK)) ≃g G.induce (K' : Set (Fin a ⊕ Fin b)) :=
    { toFun := fun s => ⟨emb s.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem emb (Finset.mem_coe.mp s.2))⟩
      invFun := fun v => ⟨Classical.choose (Finset.mem_image.mp (Finset.mem_coe.mp v.2)),
        Finset.mem_coe.mpr (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_coe.mp v.2))).1⟩
      left_inv := fun s => Subtype.ext (hemb_inj (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem emb (Finset.mem_coe.mp s.2)))).2)
      right_inv := fun v => Subtype.ext (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_coe.mp v.2))).2
      map_rel_iff' := by intro _ _; rfl }
  refine ⟨K', hK'sub, by omega, iso.connected_iff.mp hS'c, ?_, ?_, ?_, ?_⟩
  · intro x
    let iso1 : (GK.induce (S' : Set (Fin aK ⊕ Fin bK))).induce {z | z ≠ iso.symm x} ≃g
        (G.induce (K' : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x} :=
      { toFun := fun z => ⟨iso z.1, fun h => z.2 (iso.injective (h.trans (iso.apply_symm_apply x).symm))⟩
        invFun := fun z => ⟨iso.symm z.1, fun h => z.2 (iso.symm.injective h)⟩
        left_inv := fun z => Subtype.ext (iso.symm_apply_apply z.1)
        right_inv := fun z => Subtype.ext (iso.apply_symm_apply z.1)
        map_rel_iff' := by intro u v; exact iso.map_rel_iff }
    exact iso1.connected_iff.mp (hS'2 (iso.symm x))
  · intro x y hxy
    let iso2 : (GK.induce (S' : Set (Fin aK ⊕ Fin bK))).induce {z | z ≠ iso.symm x ∧ z ≠ iso.symm y} ≃g
        (G.induce (K' : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x ∧ z ≠ y} :=
      { toFun := fun z => ⟨iso z.1,
          ⟨fun h => z.2.1 (iso.injective (h.trans (iso.apply_symm_apply x).symm)),
           fun h => z.2.2 (iso.injective (h.trans (iso.apply_symm_apply y).symm))⟩⟩
        invFun := fun z => ⟨iso.symm z.1,
          ⟨fun h => z.2.1 (iso.symm.injective h), fun h => z.2.2 (iso.symm.injective h)⟩⟩
        left_inv := fun z => Subtype.ext (iso.symm_apply_apply z.1)
        right_inv := fun z => Subtype.ext (iso.apply_symm_apply z.1)
        map_rel_iff' := by intro u v; exact iso.map_rel_iff }
    exact iso2.connected_iff.mp (hS'3 (iso.symm x) (iso.symm y) (fun h => hxy (iso.symm.injective h)))
  · rw [← hedge_GK S']
    have hphi_S' : phi2 K' u' = phi2 S' (fun s => u' (emb s)) := by
      simp only [phi2, K']
      rw [Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
      congr 1; congr 1; congr 1
      ext x; simp only [Finset.mem_image, Finset.mem_offDiag]
      constructor
      · rintro ⟨⟨v1, v2⟩, ⟨⟨s1, hs1, rfl⟩, ⟨s2, hs2, rfl⟩, hne⟩, rfl⟩
        exact ⟨(s1, s2), ⟨hs1, hs2, fun h => hne (congrArg emb h)⟩, rfl⟩
      · rintro ⟨⟨s1, s2⟩, ⟨hs1, hs2, hne⟩, rfl⟩
        exact ⟨(emb s1, emb s2), ⟨⟨s1, hs1, rfl⟩, ⟨s2, hs2, rfl⟩, fun h => hne (hemb_inj h)⟩, rfl⟩
    rw [hphi_S']; exact hS'phi
  · intro v hv
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
    have hd := hS'deg s hs
    have hdeg_eq : (K'.filter (G.Adj (emb s))).card = (S'.filter (GK.Adj s)).card := by
      refine Finset.card_bij (fun w hw => Classical.choose (Finset.mem_image.mp (mem_filter.mp hw).1)) ?_ ?_ ?_
      · intro w hw
        have hspec := Classical.choose_spec (Finset.mem_image.mp (mem_filter.mp hw).1)
        exact mem_filter.mpr ⟨hspec.1, by change G.Adj (emb s) _; rw [hspec.2]; exact (mem_filter.mp hw).2⟩
      · intro w1 hw1 w2 hw2 heq
        have h1 := (Classical.choose_spec (Finset.mem_image.mp (mem_filter.mp hw1).1)).2
        have h2 := (Classical.choose_spec (Finset.mem_image.mp (mem_filter.mp hw2).1)).2
        rw [← h1, ← h2, heq]
      · intro t ht
        refine ⟨emb t, mem_filter.mpr ⟨Finset.mem_image_of_mem emb (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩, ?_⟩
        exact hemb_inj (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem emb (mem_filter.mp ht).1))).2
    rw [hdeg_eq]; dsimp [d']; omega

lemma checkLinearIv_sound {a ylo yhi ea eb wA wya wyb lam C P_acc R_c1 mbYz extra_peel bad_tot n_max y0 N : ℕ}
    (hok : checkLinearIv a ylo yhi ea eb wA wya wyb lam C P_acc R_c1 mbYz extra_peel bad_tot n_max = true)
    (h1 : ylo ≤ y0) (h2 : y0 ≤ yhi)
    (hn2 : 2 ≤ a + ylo) (hN1 : a + y0 ≤ N) (hN2 : N ≤ n_max)
    (hsafe : a + yhi < n_max ∨ ylo = yhi) :
    let n := a + y0
    let val_H := 1000 * (ea * y0 + eb) + lam * (wA + wya * y0 + wyb)
    (N = n → val_H + P_acc * n + R_c1 < C * (n - 2)) ∧
    (n < N → val_H + mbYz * (N - n) + extra_peel + lam * bad_tot + P_acc * N + R_c1 < C * (N - 2)) := by
  intro n val_H
  unfold checkLinearIv at hok
  rw [if_neg (by omega : ¬ yhi < ylo)] at hok
  have hlo := List.all_eq_true.mp hok ylo (by simp)
  have hhi := List.all_eq_true.mp hok yhi (by simp)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlo hhi
  constructor
  · intro hNeq
    have hlo1 : (1000 * ea + lam * wya + P_acc) * ylo + (1000 * eb + lam * (wA + wyb) + P_acc * a + R_c1 + 2 * C) <
        C * ylo + C * a := by
      have hmul : C * (a + ylo - 2) + 2 * C = C * ylo + C * a := by
        calc C * (a + ylo - 2) + 2 * C = C * (a + ylo - 2 + 2) := by ring
          _ = C * (a + ylo) := by congr 1; omega
          _ = C * ylo + C * a := by ring
      have := hlo.1; linarith
    have hhi1 : (1000 * ea + lam * wya + P_acc) * yhi + (1000 * eb + lam * (wA + wyb) + P_acc * a + R_c1 + 2 * C) <
        C * yhi + C * a := by
      have hmul : C * (a + yhi - 2) + 2 * C = C * yhi + C * a := by
        calc C * (a + yhi - 2) + 2 * C = C * (a + yhi - 2 + 2) := by ring
          _ = C * (a + yhi) := by congr 1; omega
          _ = C * yhi + C * a := by ring
      have := hhi.1; linarith
    have hmid := affine_lt_endpoints_gen y0 ylo yhi
      (1000 * eb + lam * (wA + wyb) + P_acc * a + R_c1 + 2 * C) (1000 * ea + lam * wya + P_acc)
      C (C * a) h1 h2 hlo1 hhi1
    have hmul : C * (n - 2) + 2 * C = C * y0 + C * a := by
      calc C * (n - 2) + 2 * C = C * (n - 2 + 2) := by ring
        _ = C * (a + y0) := by congr 1; omega
        _ = C * y0 + C * a := by ring
    dsimp [val_H, n] at hmul ⊢; linarith
  · intro hNlt
    have hStep1 : val_H + mbYz + extra_peel + lam * bad_tot + P_acc * (n + 1) + R_c1 < C * (n - 1) ∧
        val_H + mbYz * (n_max - n) + extra_peel + lam * bad_tot + P_acc * n_max + R_c1 < C * (n_max - 2) := by
      rcases hsafe with hlt | heq
      · have hlo2 := hlo.2; rw [if_pos (by omega)] at hlo2
        have hhi2 := hhi.2; rw [if_pos hlt] at hhi2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hlo2 hhi2
        constructor
        · have hA1 : (1000 * ea + lam * wya + P_acc) * ylo +
              (1000 * eb + lam * (wA + wyb) + mbYz + extra_peel + lam * bad_tot + P_acc * (a + 1) + R_c1 + C) <
              C * ylo + C * a := by
            have hmul : C * (a + ylo - 1) + C = C * ylo + C * a := by
              calc C * (a + ylo - 1) + C = C * (a + ylo - 1 + 1) := by ring
                _ = C * (a + ylo) := by congr 1; omega
                _ = C * ylo + C * a := by ring
            have := hlo2.1; linarith
          have hA2 : (1000 * ea + lam * wya + P_acc) * yhi +
              (1000 * eb + lam * (wA + wyb) + mbYz + extra_peel + lam * bad_tot + P_acc * (a + 1) + R_c1 + C) <
              C * yhi + C * a := by
            have hmul : C * (a + yhi - 1) + C = C * yhi + C * a := by
              calc C * (a + yhi - 1) + C = C * (a + yhi - 1 + 1) := by ring
                _ = C * (a + yhi) := by congr 1; omega
                _ = C * yhi + C * a := by ring
            have := hhi2.1; linarith
          have hmid := affine_lt_endpoints_gen y0 ylo yhi
            (1000 * eb + lam * (wA + wyb) + mbYz + extra_peel + lam * bad_tot + P_acc * (a + 1) + R_c1 + C)
            (1000 * ea + lam * wya + P_acc)
            C (C * a) h1 h2 hA1 hA2
          have hmul : C * (n - 1) + C = C * y0 + C * a := by
            calc C * (n - 1) + C = C * (n - 1 + 1) := by ring
              _ = C * (a + y0) := by congr 1; omega
              _ = C * y0 + C * a := by ring
          dsimp [val_H, n] at hmul ⊢; linarith
        · have hB1 : (1000 * ea + lam * wya) * ylo +
              (1000 * eb + lam * (wA + wyb) + mbYz * (n_max - a) + extra_peel + lam * bad_tot + P_acc * n_max + R_c1) <
              mbYz * ylo + C * (n_max - 2) := by
            have hmul : mbYz * (n_max - (a + ylo)) + mbYz * ylo = mbYz * (n_max - a) := by
              rw [← Nat.mul_add]; congr 1; omega
            have := hlo2.2; linarith
          have hB2 : (1000 * ea + lam * wya) * yhi +
              (1000 * eb + lam * (wA + wyb) + mbYz * (n_max - a) + extra_peel + lam * bad_tot + P_acc * n_max + R_c1) <
              mbYz * yhi + C * (n_max - 2) := by
            have hmul : mbYz * (n_max - (a + yhi)) + mbYz * yhi = mbYz * (n_max - a) := by
              rw [← Nat.mul_add]; congr 1; omega
            have := hhi2.2; linarith
          have hmid := affine_lt_endpoints_gen y0 ylo yhi
            (1000 * eb + lam * (wA + wyb) + mbYz * (n_max - a) + extra_peel + lam * bad_tot + P_acc * n_max + R_c1)
            (1000 * ea + lam * wya)
            mbYz (C * (n_max - 2)) h1 h2 hB1 hB2
          have hmul : mbYz * (n_max - n) + mbYz * y0 = mbYz * (n_max - a) := by
            rw [← Nat.mul_add]; congr 1; dsimp [n]; omega
          dsimp [val_H, n] at hmul ⊢; linarith
      · have hy0_eq : y0 = ylo := by omega
        subst hy0_eq
        have hlo2 := hlo.2; rw [if_pos (by omega : a + y0 < n_max)] at hlo2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hlo2
        exact hlo2
    -- Interpolate in `N ∈ [n + 1, n_max]`!
    have hE1 : (mbYz + P_acc) * (n + 1) + (val_H + extra_peel + lam * bad_tot + R_c1 + 2 * C) <
        C * (n + 1) + mbYz * n := by
      have hmul : C * (n - 1) + 2 * C = C * (n + 1) := by
        calc C * (n - 1) + 2 * C = C * (n - 1 + 2) := by ring
          _ = C * (n + 1) := by congr 1; omega
      have := hStep1.1; linarith
    have hE2 : (mbYz + P_acc) * n_max + (val_H + extra_peel + lam * bad_tot + R_c1 + 2 * C) <
        C * n_max + mbYz * n := by
      have hmulC : C * (n_max - 2) + 2 * C = C * n_max := by
        calc C * (n_max - 2) + 2 * C = C * (n_max - 2 + 2) := by ring
          _ = C * n_max := by congr 1; omega
      have hmulM : mbYz * (n_max - n) + mbYz * n = mbYz * n_max := by
        rw [← Nat.mul_add]; congr 1; omega
      have := hStep1.2; linarith
    have hmid := affine_lt_endpoints_gen N (n + 1) n_max
      (val_H + extra_peel + lam * bad_tot + R_c1 + 2 * C) (mbYz + P_acc)
      C (mbYz * n) (by omega) hN2 hE1 hE2
    have hmulC : C * (N - 2) + 2 * C = C * N := by
      calc C * (N - 2) + 2 * C = C * (N - 2 + 2) := by ring
        _ = C * N := by congr 1; omega
    have hmulM : mbYz * (N - n) + mbYz * n = mbYz * N := by
      rw [← Nat.mul_add]; congr 1; omega
    linarith

lemma walk_len_le_two_left_in_S {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (hG : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (S : Finset (Fin a ⊕ Fin b)) {x y : Fin a ⊕ Fin b} (P : G.Walk x y)
    (hP : P.IsPath) (hPsup : ∀ v ∈ P.support, v ∈ S) :
    P.length ≤ 2 * (S.filter (·.isLeft)).card := by
  have hL : (P.support.filter (·.isLeft)).length ≤ (S.filter (·.isLeft)).card := by
    have hnd := hP.support_nodup.filter (·.isLeft)
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card fun v hv => by
      simp only [List.mem_toFinset, List.mem_filter] at hv
      exact mem_filter.mpr ⟨hPsup v hv.1, hv.2⟩
  have hpos : ∀ {u v : Fin a ⊕ Fin b} (W : G.Walk u v), u.isLeft = true → 1 ≤ (W.support.filter (·.isLeft)).length := by
    intro u v W hu; cases W <;> simp [hu]
  have hpos_end : ∀ {u v : Fin a ⊕ Fin b} (W : G.Walk u v), v.isLeft = true → 1 ≤ (W.support.filter (·.isLeft)).length := by
    intro u v W hv
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨W.end_mem_support, hv⟩)
  have hwalk : ∀ {u v : Fin a ⊕ Fin b} (Q : G.Walk u v),
      Q.length ≤ 2 * (Q.support.filter (·.isLeft)).length -
        (if u.isLeft ∧ v.isLeft then 2 else if u.isLeft ∨ v.isLeft then 1 else 0) := by
    intro u v Q; induction Q with
    | nil => cases u <;> simp
    | @cons u' v' w' hadj Q' ih =>
      simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.support_cons, List.filter_cons]
      have h1 := hG u' v' hadj
      cases u' with
      | inl _ =>
        cases v' with
        | inl _ => simp at h1
        | inr _ =>
          cases w' with
          | inl _ => have hpe := hpos_end Q' rfl; simp at ih ⊢; omega
          | inr _ => simp at ih ⊢; omega
      | inr _ =>
        cases v' with
        | inr _ => simp at h1
        | inl _ =>
          have hp := hpos Q' rfl
          cases w' <;> simp at ih ⊢ <;> omega
  have h0 := hwalk P
  omega

lemma tcore_two_connected_left {a b t : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (hG : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (H : Finset (Fin a ⊕ Fin b)) (hHne : H.Nonempty)
    (ht2 : 2 ≤ t)
    (hL_small : (H.filter (·.isLeft)).card + 1 < 2 * t)
    (hdeg : ∀ v ∈ H, t ≤ (H.filter (G.Adj v)).card) :
    (G.induce (H : Set (Fin a ⊕ Fin b))).Connected ∧
    ∀ z : (H : Set (Fin a ⊕ Fin b)), ((G.induce (H : Set (Fin a ⊕ Fin b))).induce {w | w ≠ z}).Connected := by
  have hconn_of : ∀ (S : Finset (Fin a ⊕ Fin b)) (d_min : ℕ),
      S.Nonempty →
      (∀ y ∈ S, y.isRight → d_min ≤ (S.filter (G.Adj y)).card) →
      (∀ x ∈ S, x.isLeft → 1 ≤ (S.filter (G.Adj x)).card) →
      (S.filter (·.isLeft)).card < 2 * d_min →
      (G.induce (S : Set (Fin a ⊕ Fin b))).Connected := by
    intro S d_min hSne hRdeg hLdeg hSL
    haveI : Nonempty (S : Set (Fin a ⊕ Fin b)) :=
      ⟨⟨hSne.choose, Finset.mem_coe.mpr hSne.choose_spec⟩⟩
    refine ⟨fun u v => ?_⟩
    by_contra hnr
    let Cu : Finset (Fin a ⊕ Fin b) := S.filter fun w => ∃ hw : w ∈ S, (G.induce (S : Set (Fin a ⊕ Fin b))).Reachable u ⟨w, Finset.mem_coe.mpr hw⟩
    let Cv : Finset (Fin a ⊕ Fin b) := S.filter fun w => ∃ hw : w ∈ S, (G.induce (S : Set (Fin a ⊕ Fin b))).Reachable v ⟨w, Finset.mem_coe.mpr hw⟩
    have hdisj : Disjoint (Cu.filter (·.isLeft)) (Cv.filter (·.isLeft)) := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      obtain ⟨_, _, hru⟩ := mem_filter.mp (mem_filter.mp hw1).1
      obtain ⟨_, _, hrv⟩ := mem_filter.mp (mem_filter.mp hw2).1
      exact hnr (hru.trans hrv.symm)
    have hcomp_ge : ∀ (x : (S : Set (Fin a ⊕ Fin b))),
        d_min ≤ ((S.filter fun w => ∃ hw : w ∈ S, (G.induce (S : Set (Fin a ⊕ Fin b))).Reachable x ⟨w, Finset.mem_coe.mpr hw⟩).filter (·.isLeft)).card := by
      intro x
      have hxS : x.1 ∈ S := Finset.mem_coe.mp x.2
      have hexR : ∃ y : (S : Set (Fin a ⊕ Fin b)), y.1.isRight ∧ (G.induce (S : Set (Fin a ⊕ Fin b))).Reachable x y := by
        cases hx : x.1 with
        | inr j => exact ⟨x, by rw [hx]; rfl, SimpleGraph.Reachable.refl x⟩
        | inl i =>
          have hpos : 0 < (S.filter (G.Adj x.1)).card := by have := hLdeg x.1 hxS (by rw [hx]; rfl); omega
          obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
          obtain ⟨hyS, hadj⟩ := mem_filter.mp hy
          have hyR : y.isRight := by
            rcases hG _ _ hadj with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact h2
            · rw [hx] at h1; simp at h1
          exact ⟨⟨y, Finset.mem_coe.mpr hyS⟩, hyR, SimpleGraph.Adj.reachable hadj⟩
      obtain ⟨y, hyR, hry⟩ := hexR
      have hyS : y.1 ∈ S := Finset.mem_coe.mp y.2
      have hsub : S.filter (G.Adj y.1) ⊆
          (S.filter fun w => ∃ hw : w ∈ S, (G.induce (S : Set (Fin a ⊕ Fin b))).Reachable x ⟨w, Finset.mem_coe.mpr hw⟩).filter (·.isLeft) := by
        intro w hw; obtain ⟨hwS, hadj⟩ := mem_filter.mp hw
        have hwL : w.isLeft := by
          rcases hG _ _ hadj with ⟨h1, _⟩ | ⟨_, h2⟩
          · rcases hv : y.1 with i | j <;> rw [hv] at hyR h1 <;> simp at hyR h1
          · exact h2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hwS, hwS, hry.trans (SimpleGraph.Adj.reachable hadj)⟩, hwL⟩
      exact le_trans (hRdeg y.1 hyS hyR) (Finset.card_le_card hsub)
    have hsubU : Cu.filter (·.isLeft) ∪ Cv.filter (·.isLeft) ⊆ S.filter (·.isLeft) := by
      intro w hw; rcases Finset.mem_union.mp hw with h | h <;>
        exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩
    have hcU := hcomp_ge u; have hcV := hcomp_ge v
    have hle := Finset.card_le_card hsubU
    rw [Finset.card_union_of_disjoint hdisj] at hle
    dsimp only [Cu, Cv] at hle; omega
  constructor
  · exact hconn_of H t hHne (fun y hy _ => hdeg y hy) (fun x hx _ => le_trans (by omega) (hdeg x hx)) (by omega)
  · intro z
    have hzH : z.1 ∈ H := Finset.mem_coe.mp z.2
    let H' := H.erase z.1
    have hH'ne : H'.Nonempty := by
      have := hdeg z.1 hzH
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (H.filter (G.Adj z.1)).card)
      exact ⟨w, Finset.mem_erase.mpr ⟨(mem_filter.mp hw).2.ne.symm, (mem_filter.mp hw).1⟩⟩
    let iso : (G.induce (H : Set (Fin a ⊕ Fin b))).induce {w | w ≠ z} ≃g G.induce (H' : Set (Fin a ⊕ Fin b)) :=
      { toFun := fun w => ⟨w.1.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h => w.2 (Subtype.ext h), Finset.mem_coe.mp w.1.2⟩)⟩
        invFun := fun w => ⟨⟨w.1, Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp w.2))⟩,
          fun h => (Finset.ne_of_mem_erase (Finset.mem_coe.mp w.2)) (congrArg (fun x : (H : Set (Fin a ⊕ Fin b)) => x.1) h)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := by intro _ _; rfl }
    have hdeg_lose1 : ∀ v ∈ H', t - 1 ≤ (H'.filter (G.Adj v)).card := fun v hv => by
      have hvH := Finset.mem_of_mem_erase hv
      have hsub : H.filter (G.Adj v) ⊆ insert z.1 (H'.filter (G.Adj v)) := by
        intro w hw; obtain ⟨hwH, hadj⟩ := mem_filter.mp hw
        by_cases hwz : w = z.1
        · exact Finset.mem_insert.mpr (Or.inl hwz)
        · exact Finset.mem_insert.mpr (Or.inr (mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwz, hwH⟩, hadj⟩))
      have h1 := hdeg v hvH
      have h2 := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
      omega
    apply iso.connected_iff.mpr
    cases hz' : z.1 with
    | inr j =>
      refine hconn_of H' t hH'ne ?_ (fun x hx _ => le_trans (by omega) (hdeg_lose1 x hx)) ?_
      · intro y hy hyR
        have hsub : H.filter (G.Adj y) ⊆ H'.filter (G.Adj y) := by
          intro w hw; obtain ⟨hwH, hadj⟩ := mem_filter.mp hw
          refine mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, hwH⟩, hadj⟩
          intro hwz; rw [hwz, hz'] at hadj
          rcases hG _ _ hadj with ⟨h1, _⟩ | ⟨_, h2⟩
          · cases y <;> simp at hyR h1
          · simp at h2
        exact le_trans (hdeg y (Finset.mem_of_mem_erase hy)) (Finset.card_le_card hsub)
      · have hle := Finset.card_le_card (Finset.filter_subset_filter (fun v : Fin a ⊕ Fin b => v.isLeft) (Finset.erase_subset z.1 H))
        dsimp only [H']; omega
    | inl i =>
      refine hconn_of H' (t - 1) hH'ne (fun y hy _ => hdeg_lose1 y hy) (fun x hx _ => le_trans (by omega) (hdeg_lose1 x hx)) ?_
      have hfilt : H'.filter (·.isLeft) = (H.filter (·.isLeft)).erase z.1 := by
        ext v; simp only [H', mem_filter, Finset.mem_erase]; tauto
      have hzL : z.1 ∈ H.filter (·.isLeft) := mem_filter.mpr ⟨hzH, by rw [hz']; rfl⟩
      have hposL : 0 < (H.filter (·.isLeft)).card := Finset.card_pos.mpr ⟨z.1, hzL⟩
      rw [hfilt, Finset.card_erase_of_mem hzL]; omega

lemma sortDedupNat_no_mem_between (l : List ℕ) (i : ℕ) (hi : i < (sortDedupNat l).length - 1)
    (z : ℕ) (hz : z ∈ l) :
    ¬ ((sortDedupNat l).getD i 0 < z ∧ z < (sortDedupNat l).getD (i + 1) 0) := by
  obtain ⟨hpw, hmem⟩ := sortDedupNat_props l
  have hz' : z ∈ sortDedupNat l := (hmem z).mpr hz
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz'
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  rintro ⟨h1, h2⟩
  by_cases hki : k ≤ i
  · by_cases hkeq : k = i
    · subst hkeq; omega
    · have := (List.pairwise_iff_getElem.mp hpw) k i hk (by omega) (by omega); omega
  · by_cases hkeq : k = i + 1
    · subst hkeq; omega
    · have := (List.pairwise_iff_getElem.mp hpw) (i + 1) k (by omega) hk (by omega); omega

lemma noCore_contra {a0 b0 lam C W P_acc R_c1 delta1 deg0 n_max wslope wconst : ℕ}
    (R : SimpleGraph (Fin a0 ⊕ Fin b0))
    (hbip : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (K : Finset (Fin a0 ⊕ Fin b0))
    (hK_ge_2del : 2 * delta1 ≤ K.card) (hK_le_nmax : K.card ≤ n_max)
    (hdel3 : 3 ≤ delta1)
    (w : Fin a0 ⊕ Fin b0 → ℕ)
    (hsumW : ∑ v ∈ K, w v ≤ W * K.card)
    (hsumExc : ∑ v ∈ K, w v ≤ wslope * K.card + wconst)
    (hdegen : ∀ T : Finset (Fin a0 ⊕ Fin b0), T ⊆ K → T.Nonempty → ∃ v ∈ T, (T.filter (R.Adj v)).card ≤ deg0)
    (hpot : C * (K.card - 2) < 1000 * bipEdgesIn R K + lam * ∑ v ∈ K, w v + P_acc * K.card + R_c1)
    (hp1 : (if 2 * delta1 ≤ min (2 * deg0) n_max then
      ([2 * delta1, min (2 * deg0) n_max].all fun n =>
        decide (1000 * ((n * n) / 4) + lam * (W * n) + P_acc * n + R_c1 < C * (n - 2))) ||
      ([2 * delta1, min (2 * deg0) n_max].all fun n =>
        decide (1000 * ((n * n) / 4) + lam * (wslope * n + wconst) + P_acc * n + R_c1 < C * (n - 2)))
      else true) = true)
    (hp2 : (if max (2 * delta1) (2 * deg0) ≤ n_max then
      ([max (2 * delta1) (2 * deg0), n_max].all fun n =>
        decide (1000 * (deg0 * (n - deg0)) + lam * (W * n) + P_acc * n + R_c1 < C * (n - 2))) ||
      ([max (2 * delta1) (2 * deg0), n_max].all fun n =>
        decide (1000 * (deg0 * (n - deg0)) + lam * (wslope * n + wconst) + P_acc * n + R_c1 < C * (n - 2)))
      else true) = true) :
    False := by
  by_cases hK_le_2deg : K.card ≤ 2 * deg0
  · set p1_hi := min (2 * deg0) n_max
    rw [if_pos (by omega : 2 * delta1 ≤ p1_hi)] at hp1
    have he_sq : bipEdgesIn R K ≤ (K.card * K.card) / 4 := bipEdgesIn_le_sq_div4 R K
    rcases Bool.or_eq_true_iff.mp hp1 with ha | hb
    · have h1 := of_decide_eq_true (List.all_eq_true.mp ha (2 * delta1) (by simp))
      have h2 := of_decide_eq_true (List.all_eq_true.mp ha p1_hi (by simp))
      have hlt := convex_quad_le_endpoints_gen K.card (2 * delta1) p1_hi
        (R_c1 + 2 * C) (lam * W + P_acc) C 0 hK_ge_2del (by omega)
        (by have hmul : C * (2 * delta1 - 2) + 2 * C = C * (2 * delta1) := by
              calc C * (2 * delta1 - 2) + 2 * C = C * (2 * delta1 - 2 + 2) := by ring
                _ = C * (2 * delta1) := by congr 1; omega
            linarith only [h1, hmul])
        (by have hmul : C * (p1_hi - 2) + 2 * C = C * p1_hi := by
              calc C * (p1_hi - 2) + 2 * C = C * (p1_hi - 2 + 2) := by ring
                _ = C * p1_hi := by congr 1; omega
            linarith only [h2, hmul])
      have hmul : C * (K.card - 2) + 2 * C = C * K.card := by
        calc C * (K.card - 2) + 2 * C = C * (K.card - 2 + 2) := by ring
          _ = C * K.card := by congr 1; omega
      have hlamW : lam * ∑ v ∈ K, w v ≤ lam * (W * K.card) := Nat.mul_le_mul_left lam hsumW
      linarith only [hpot, he_sq, hlt, hmul, hlamW]
    · have h1 := of_decide_eq_true (List.all_eq_true.mp hb (2 * delta1) (by simp))
      have h2 := of_decide_eq_true (List.all_eq_true.mp hb p1_hi (by simp))
      have hlt := convex_quad_le_endpoints_gen K.card (2 * delta1) p1_hi
        (lam * wconst + R_c1 + 2 * C) (lam * wslope + P_acc) C 0 hK_ge_2del (by omega)
        (by have hmul : C * (2 * delta1 - 2) + 2 * C = C * (2 * delta1) := by
              calc C * (2 * delta1 - 2) + 2 * C = C * (2 * delta1 - 2 + 2) := by ring
                _ = C * (2 * delta1) := by congr 1; omega
            linarith only [h1, hmul])
        (by have hmul : C * (p1_hi - 2) + 2 * C = C * p1_hi := by
              calc C * (p1_hi - 2) + 2 * C = C * (p1_hi - 2 + 2) := by ring
                _ = C * p1_hi := by congr 1; omega
            linarith only [h2, hmul])
      have hmul : C * (K.card - 2) + 2 * C = C * K.card := by
        calc C * (K.card - 2) + 2 * C = C * (K.card - 2 + 2) := by ring
          _ = C * K.card := by congr 1; omega
      have hlamE : lam * ∑ v ∈ K, w v ≤ lam * (wslope * K.card + wconst) := Nat.mul_le_mul_left lam hsumExc
      linarith only [hpot, he_sq, hlt, hmul, hlamE]
  · set n_lo2 := max (2 * delta1) (2 * deg0)
    rw [if_pos (by omega : n_lo2 ≤ n_max)] at hp2
    have he_deg : bipEdgesIn R K ≤ deg0 * (K.card - deg0) := degen_edges_le R hbip K hdegen (by omega)
    rcases Bool.or_eq_true_iff.mp hp2 with ha | hb
    · have h1 := of_decide_eq_true (List.all_eq_true.mp ha n_lo2 (by simp))
      have h2 := of_decide_eq_true (List.all_eq_true.mp ha n_max (by simp))
      have hlt := affine_lt_endpoints_gen K.card n_lo2 n_max
        (R_c1 + 2 * C) (1000 * deg0 + lam * W + P_acc) C (1000 * deg0 * deg0) (by omega) hK_le_nmax
        (by have hmul1 : C * (n_lo2 - 2) + 2 * C = C * n_lo2 := by
              calc C * (n_lo2 - 2) + 2 * C = C * (n_lo2 - 2 + 2) := by ring
                _ = C * n_lo2 := by congr 1; omega
            have hmul2 : deg0 * (n_lo2 - deg0) + deg0 * deg0 = deg0 * n_lo2 := by
              rw [← Nat.mul_add]; congr 1; omega
            linarith only [h1, hmul1, hmul2])
        (by have hmul1 : C * (n_max - 2) + 2 * C = C * n_max := by
              calc C * (n_max - 2) + 2 * C = C * (n_max - 2 + 2) := by ring
                _ = C * n_max := by congr 1; omega
            have hmul2 : deg0 * (n_max - deg0) + deg0 * deg0 = deg0 * n_max := by
              rw [← Nat.mul_add]; congr 1; omega
            linarith only [h2, hmul1, hmul2])
      have hmul1 : C * (K.card - 2) + 2 * C = C * K.card := by
        calc C * (K.card - 2) + 2 * C = C * (K.card - 2 + 2) := by ring
          _ = C * K.card := by congr 1; omega
      have hmul2 : deg0 * (K.card - deg0) + deg0 * deg0 = deg0 * K.card := by
        rw [← Nat.mul_add]; congr 1; omega
      have hlamW : lam * ∑ v ∈ K, w v ≤ lam * (W * K.card) := Nat.mul_le_mul_left lam hsumW
      linarith only [hpot, he_deg, hlt, hmul1, hmul2, hlamW]
    · have h1 := of_decide_eq_true (List.all_eq_true.mp hb n_lo2 (by simp))
      have h2 := of_decide_eq_true (List.all_eq_true.mp hb n_max (by simp))
      have hlt := affine_lt_endpoints_gen K.card n_lo2 n_max
        (lam * wconst + R_c1 + 2 * C) (1000 * deg0 + lam * wslope + P_acc) C (1000 * deg0 * deg0)
        (by omega) hK_le_nmax
        (by have hmul1 : C * (n_lo2 - 2) + 2 * C = C * n_lo2 := by
              calc C * (n_lo2 - 2) + 2 * C = C * (n_lo2 - 2 + 2) := by ring
                _ = C * n_lo2 := by congr 1; omega
            have hmul2 : deg0 * (n_lo2 - deg0) + deg0 * deg0 = deg0 * n_lo2 := by
              rw [← Nat.mul_add]; congr 1; omega
            linarith only [h1, hmul1, hmul2])
        (by have hmul1 : C * (n_max - 2) + 2 * C = C * n_max := by
              calc C * (n_max - 2) + 2 * C = C * (n_max - 2 + 2) := by ring
                _ = C * n_max := by congr 1; omega
            have hmul2 : deg0 * (n_max - deg0) + deg0 * deg0 = deg0 * n_max := by
              rw [← Nat.mul_add]; congr 1; omega
            linarith only [h2, hmul1, hmul2])
      have hmul1 : C * (K.card - 2) + 2 * C = C * K.card := by
        calc C * (K.card - 2) + 2 * C = C * (K.card - 2 + 2) := by ring
          _ = C * K.card := by congr 1; omega
      have hmul2 : deg0 * (K.card - deg0) + deg0 * deg0 = deg0 * K.card := by
        rw [← Nat.mul_add]; congr 1; omega
      have hlamE : lam * ∑ v ∈ K, w v ≤ lam * (wslope * K.card + wconst) := Nat.mul_le_mul_left lam hsumExc
      linarith only [hpot, he_deg, hlt, hmul1, hmul2, hlamE]

lemma core_chain_peel_edges {a0 b0 : ℕ}
    (R : SimpleGraph (Fin a0 ⊕ Fin b0))
    (hbip : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (K : Finset (Fin a0 ⊕ Fin b0)) {delta1 t_auto r : ℕ} {ts : List ℕ}
    (hK_deg : ∀ v ∈ K, delta1 ≤ (K.filter (R.Adj v)).card)
    (hdelta_le : delta1 ≤ t_auto)
    (hr_lt : r < ts.length)
    (hts_getD : ∀ j, j < ts.length → ts.getD j 0 = t_auto + j) :
    let H := fun j => maxCore R K (ts.getD j 0)
    let S : Fin (r + 2) → Finset (Fin a0 ⊕ Fin b0) := fun idx => if idx.val = 0 then K else H (idx.val - 1)
    let degL : Fin (r + 1) → ℕ := fun j => if j.val = 0 then t_auto - 1 else ts.getD j.val 0 - 1
    (∀ j : Fin (r + 1), S j.succ ⊆ S j.castSucc) ∧
    bipEdgesIn R K ≤ bipEdgesIn R (H r) + ∑ j : Fin (r + 1), degL j * (S j.castSucc \ S j.succ).card := by
  intro H S degL
  have hH_sub_K : ∀ j, H j ⊆ K := fun j => maxCore_subset R K _
  have hH_anti : ∀ j1 j2, j1 ≤ j2 → j2 < ts.length → H j2 ⊆ H j1 := fun j1 j2 h12 hj2 => by
    apply maxCore_anti R K; rw [hts_getD j1 (by omega), hts_getD j2 hj2]; omega
  have hS_anti : ∀ j : Fin (r + 1), S j.succ ⊆ S j.castSucc := by
    intro j
    have hsucc : S j.succ = H j.val := rfl
    rw [hsucc]; dsimp only [S, Fin.val_castSucc]
    by_cases hj0 : j.val = 0
    · rw [if_pos hj0, hj0]; exact hH_sub_K 0
    · rw [if_neg hj0]; exact hH_anti (j.val - 1) j.val (by omega) (by omega)
  refine ⟨hS_anti, ?_⟩
  have hstep : ∀ j : Fin (r + 1),
      bipEdgesIn R (S j.castSucc) ≤ bipEdgesIn R (S j.succ) + degL j * (S j.castSucc \ S j.succ).card := by
    intro j
    have hsucc : S j.succ = H j.val := rfl
    by_cases hj0 : j.val = 0
    · have h1 : S j.castSucc = K := by dsimp only [S, Fin.val_castSucc]; rw [if_pos hj0]
      have h2 : S j.succ = H 0 := by rw [hsucc, hj0]
      have h3 : degL j = t_auto - 1 := if_pos hj0
      rw [h1, h2, h3]
      by_cases hdt : delta1 < t_auto
      · have ht0 : ts.getD 0 0 = t_auto := by rw [hts_getD 0 (by omega)]; omega
        have hEq : H 0 = maxCore R K t_auto := by dsimp [H]; rw [ht0]
        have hpe := maxCore_peel_edges R hbip K t_auto
        have hcd := Finset.card_sdiff_add_card_eq_card (maxCore_subset R K t_auto)
        have hsub_eq : K.card - (maxCore R K t_auto).card = (K \ maxCore R K t_auto).card := by omega
        rw [hEq, ← hsub_eq]; exact hpe
      · have ht0 : ts.getD 0 0 = delta1 := by rw [hts_getD 0 (by omega)]; omega
        have hEq : H 0 = K := Finset.Subset.antisymm (hH_sub_K 0)
          (subset_maxCore R Finset.Subset.rfl (fun v hv => by rw [ht0]; exact hK_deg v hv))
        rw [hEq, Finset.sdiff_self, Finset.card_empty, Nat.mul_zero, Nat.add_zero]
    · have h1 : S j.castSucc = H (j.val - 1) := by dsimp only [S, Fin.val_castSucc]; rw [if_neg hj0]
      have h3 : degL j = ts.getD j.val 0 - 1 := if_neg hj0
      rw [h1, hsucc, h3]
      have hIdem : H j.val = maxCore R (H (j.val - 1)) (ts.getD j.val 0) :=
        (maxCore_idem R K (by rw [hts_getD (j.val - 1) (by omega), hts_getD j.val (by omega)]; omega)).symm
      have hpe := maxCore_peel_edges R hbip (H (j.val - 1)) (ts.getD j.val 0)
      have hcd := Finset.card_sdiff_add_card_eq_card (maxCore_subset R (H (j.val - 1)) (ts.getD j.val 0))
      have hsub_eq : (H (j.val - 1)).card - (maxCore R (H (j.val - 1)) (ts.getD j.val 0)).card =
          (H (j.val - 1) \ maxCore R (H (j.val - 1)) (ts.getD j.val 0)).card := by omega
      rw [hIdem, ← hsub_eq]; exact hpe
  have htele : ∀ n (hn : n ≤ r + 1),
      bipEdgesIn R (S 0) ≤ bipEdgesIn R (S ⟨n, by omega⟩) +
        ∑ j : Fin n, degL ⟨j.val, by omega⟩ * (S ⟨j.val, by omega⟩ \ S ⟨j.val + 1, by omega⟩).card := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hns; rw [Fin.sum_univ_castSucc]
      have h1 := ih (by omega); have h2 := hstep ⟨n, by omega⟩; dsimp at h2 ⊢; omega
  have hSlast : S ⟨r + 1, by omega⟩ = H r := rfl
  refine le_trans (htele (r + 1) le_rfl) ?_
  rw [hSlast]; apply Nat.add_le_add_left
  exact le_of_eq (Finset.sum_congr rfl fun _ _ => rfl)

lemma core_chain_props_left {a0 b0 : ℕ}
    (R : SimpleGraph (Fin a0 ⊕ Fin b0))
    (hbip : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (K : Finset (Fin a0 ⊕ Fin b0)) {a_cap t_auto r : ℕ} {ts : List ℕ}
    (hKL_le : (K.filter (fun v => v.isLeft)).card ≤ a_cap)
    (ht_ge2 : 2 ≤ t_auto)
    (ht_2conn : a_cap + 1 < 2 * t_auto)
    (hr_lt : r < ts.length)
    (hts_getD : ∀ j, j < ts.length → ts.getD j 0 = t_auto + j)
    (hHr_ne : (maxCore R K (ts.getD r 0)).Nonempty) :
    ∀ j ≤ r,
      let Hj := maxCore R K (ts.getD j 0)
      Hj.Nonempty ∧
      ts.getD j 0 ≤ (Hj.filter (fun v => v.isLeft)).card ∧
      ts.getD j 0 ≤ (Hj.filter (fun v => v.isRight)).card ∧
      (R.induce (Hj : Set (Fin a0 ⊕ Fin b0))).Connected ∧
      (∀ x : (Hj : Set (Fin a0 ⊕ Fin b0)),
        ((R.induce (Hj : Set (Fin a0 ⊕ Fin b0))).induce {z | z ≠ x}).Connected) := by
  intro j hjr
  have hj_lt : j < ts.length := by omega
  have htj_eq : ts.getD j 0 = t_auto + j := hts_getD j hj_lt
  have htr_eq : ts.getD r 0 = t_auto + r := hts_getD r hr_lt
  have hHj_ne : (maxCore R K (ts.getD j 0)).Nonempty :=
    hHr_ne.mono (maxCore_anti R K (by omega))
  have hHj_deg : ∀ v ∈ maxCore R K (ts.getD j 0), ts.getD j 0 ≤ ((maxCore R K (ts.getD j 0)).filter (R.Adj v)).card :=
    fun v hv => maxCore_deg R K _ v hv
  have hL_ge : ts.getD j 0 ≤ ((maxCore R K (ts.getD j 0)).filter (fun v => v.isLeft)).card := by
    obtain ⟨v0, hv0⟩ := hHj_ne
    cases hv0' : v0 with
    | inr y0 =>
      have hsub : (maxCore R K (ts.getD j 0)).filter (R.Adj (Sum.inr y0)) ⊆ (maxCore R K (ts.getD j 0)).filter (fun v => v.isLeft) := by
        intro u hu; obtain ⟨huH, hadj⟩ := mem_filter.mp hu
        refine mem_filter.mpr ⟨huH, ?_⟩
        rcases hbip _ _ hadj with ⟨h1, _⟩ | ⟨_, h2⟩
        · simp at h1
        · exact h2
      exact le_trans (hHj_deg (Sum.inr y0) (hv0' ▸ hv0)) (Finset.card_le_card hsub)
    | inl x0 =>
      have hne_n : ((maxCore R K (ts.getD j 0)).filter (R.Adj (Sum.inl x0))).Nonempty :=
        Finset.card_pos.mp (by have := hHj_deg (Sum.inl x0) (hv0' ▸ hv0); omega)
      obtain ⟨y0, hy0⟩ := hne_n
      have hy0R : y0.isRight := by
        rcases hbip _ _ (mem_filter.mp hy0).2 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · simp at h1
      have hsub : (maxCore R K (ts.getD j 0)).filter (R.Adj y0) ⊆ (maxCore R K (ts.getD j 0)).filter (fun v => v.isLeft) := by
        intro u hu; obtain ⟨huH, hadj⟩ := mem_filter.mp hu
        refine mem_filter.mpr ⟨huH, ?_⟩
        rcases hbip _ _ hadj with ⟨h1, _⟩ | ⟨_, h2⟩
        · cases y0 <;> simp at hy0R h1
        · exact h2
      exact le_trans (hHj_deg y0 (mem_filter.mp hy0).1) (Finset.card_le_card hsub)
  have hR_ge : ts.getD j 0 ≤ ((maxCore R K (ts.getD j 0)).filter (fun v => v.isRight)).card := by
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < ((maxCore R K (ts.getD j 0)).filter (fun v => v.isLeft)).card)
    have hx0L := (mem_filter.mp hx0).2
    have hsub : (maxCore R K (ts.getD j 0)).filter (R.Adj x0) ⊆ (maxCore R K (ts.getD j 0)).filter (fun v => v.isRight) := by
      intro u hu; obtain ⟨huH, hadj⟩ := mem_filter.mp hu
      refine mem_filter.mpr ⟨huH, ?_⟩
      rcases hbip _ _ hadj with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · cases x0 <;> simp at hx0L h1
    exact le_trans (hHj_deg x0 (mem_filter.mp hx0).1) (Finset.card_le_card hsub)
  have hL_le : ((maxCore R K (ts.getD j 0)).filter (fun v => v.isLeft)).card ≤ a_cap :=
    le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (maxCore_subset R K _))) hKL_le
  obtain ⟨hc, h2c⟩ := tcore_two_connected_left R hbip (maxCore R K (ts.getD j 0)) hHj_ne (by omega)
    (by omega : ((maxCore R K (ts.getD j 0)).filter (fun v => v.isLeft)).card + 1 < 2 * ts.getD j 0) hHj_deg
  exact ⟨hHj_ne, hL_ge, hR_ge, hc, h2c⟩

lemma peel_chain_potential_bound {a0 b0 r B W lam mbA mbY badA badY extra_cnt : ℕ}
    (R : SimpleGraph (Fin a0 ⊕ Fin b0))
    (S : Fin (r + 2) → Finset (Fin a0 ⊕ Fin b0))
    (w : Fin a0 ⊕ Fin b0 → ℕ)
    (degL capA capY : Fin (r + 1) → ℕ)
    (isSmallY : Fin (r + 1) → Prop) [DecidablePred isSmallY]
    (hS_anti : ∀ j : Fin (r + 1), S j.succ ⊆ S j.castSucc)
    (hpeel_edges : bipEdgesIn R (S 0) ≤ bipEdgesIn R (S ⟨r + 1, by omega⟩) +
      ∑ j : Fin (r + 1), degL j * (S j.castSucc \ S j.succ).card)
    (hw_le : ∀ v ∈ S 0, w v ≤ W)
    (hcapA_anti : ∀ j1 j2 : Fin (r + 1), j1.val ≤ j2.val → capA j2 ≤ capA j1)
    (hcapY_anti : ∀ j1 j2 : Fin (r + 1), j1.val ≤ j2.val → capY j2 ≤ capY j1)
    (hcapA_bad : ∀ j : Fin (r + 1), (((S j.castSucc).filter (fun v => v.isLeft)).filter (fun v => capA j < w v)).card ≤ B)
    (hcapY_bad : ∀ j : Fin (r + 1), (((S j.castSucc).filter (fun v => v.isRight)).filter (fun v => capY j < w v)).card ≤ B)
    (hbadA_ge : B * (W - capA ⟨r, by omega⟩) ≤ badA)
    (hbadY_ge : B * (W - capY ⟨r, by omega⟩) ≤ badY)
    (hrate_A : ∀ j : Fin (r + 1), (S j.castSucc \ S j.succ).Nonempty →
      1000 * degL j + lam * capA j ≤ mbY + (mbA - mbY))
    (hrate_Y : ∀ j : Fin (r + 1), (S j.castSucc \ S j.succ).Nonempty →
      1000 * degL j + lam * capY j ≤ if isSmallY j then mbY + (mbA - mbY) else mbY)
    (hcnt_le : ∑ j : Fin (r + 1),
      (((S j.castSucc).filter (fun v => v.isLeft) \ (S j.succ).filter (fun v => v.isLeft)).card +
        if isSmallY j then ((S j.castSucc).filter (fun v => v.isRight) \ (S j.succ).filter (fun v => v.isRight)).card else 0) ≤
      extra_cnt) :
    1000 * bipEdgesIn R (S 0) + lam * ∑ v ∈ S 0, w v ≤
      1000 * bipEdgesIn R (S ⟨r + 1, by omega⟩) + lam * ∑ v ∈ S ⟨r + 1, by omega⟩, w v +
        mbY * ((S 0).card - (S ⟨r + 1, by omega⟩).card) + extra_cnt * (mbA - mbY) + lam * (badA + badY) := by
  let LA (j : Fin (r + 1)) := (S j.castSucc).filter (fun v => v.isLeft) \ (S j.succ).filter (fun v => v.isLeft)
  let LY (j : Fin (r + 1)) := (S j.castSucc).filter (fun v => v.isRight) \ (S j.succ).filter (fun v => v.isRight)
  have hbadA_tel : ∑ j : Fin (r + 1), ∑ v ∈ LA j, (w v - capA j) ≤ badA := by
    let SL : Fin ((r + 1) + 1) → Finset (Fin a0 ⊕ Fin b0) := fun i => (S i).filter (fun v => v.isLeft)
    have h1 := telescope_bad_sum (k := r + 1) (B := B) (W := W) SL w capA
      (fun j v hv => mem_filter.mpr ⟨hS_anti j (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩) hcapA_anti
      (fun v hv => hw_le v (mem_filter.mp hv).1) (fun j => by convert hcapA_bad j using 2)
    rw [dif_pos (by omega)] at h1
    exact le_trans h1 hbadA_ge
  have hbadY_tel : ∑ j : Fin (r + 1), ∑ v ∈ LY j, (w v - capY j) ≤ badY := by
    let SR : Fin ((r + 1) + 1) → Finset (Fin a0 ⊕ Fin b0) := fun i => (S i).filter (fun v => v.isRight)
    have h1 := telescope_bad_sum (k := r + 1) (B := B) (W := W) SR w capY
      (fun j v hv => mem_filter.mpr ⟨hS_anti j (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩) hcapY_anti
      (fun v hv => hw_le v (mem_filter.mp hv).1) (fun j => by convert hcapY_bad j using 2)
    rw [dif_pos (by omega)] at h1
    exact le_trans h1 hbadY_ge
  have hL_split : ∀ j : Fin (r + 1), S j.castSucc \ S j.succ = LA j ∪ LY j ∧ Disjoint (LA j) (LY j) := by
    intro j; constructor
    · ext v; simp only [LA, LY, mem_union, mem_sdiff, mem_filter]; cases v <;> simp <;> tauto
    · rw [Finset.disjoint_left]; intro v h1 h2
      have hv1 := (mem_filter.mp (Finset.mem_sdiff.mp h1).1).2
      have hv2 := (mem_filter.mp (Finset.mem_sdiff.mp h2).1).2; cases v <;> simp at hv1 hv2
  have hcard_sum : ∑ j : Fin (r + 1), (S j.castSucc \ S j.succ).card = (S 0).card - (S ⟨r + 1, by omega⟩).card := by
    have hgen : ∀ n (hn : n ≤ r + 1),
        (S ⟨n, by omega⟩).card + ∑ j : Fin n, (S ⟨j.val, by omega⟩ \ S ⟨j.val + 1, by omega⟩).card = (S 0).card := by
      intro n; induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hns; rw [Fin.sum_univ_castSucc]
        have h1 := ih (by omega); have h2 := Finset.card_sdiff_add_card_eq_card (hS_anti ⟨n, by omega⟩)
        dsimp at h2 ⊢; omega
    have h0 := hgen (r + 1) le_rfl
    have heq : (∑ j : Fin (r + 1), (S ⟨j.val, by omega⟩ \ S ⟨j.val + 1, by omega⟩).card) =
        ∑ j : Fin (r + 1), (S j.castSucc \ S j.succ).card := Finset.sum_congr rfl fun _ _ => rfl
    rw [heq] at h0; omega
  have hsum_w_peel : ∑ v ∈ S 0, w v = (∑ v ∈ S ⟨r + 1, by omega⟩, w v) + ∑ j : Fin (r + 1), ∑ v ∈ S j.castSucc \ S j.succ, w v := by
    have hgen : ∀ n (hn : n ≤ r + 1),
        (∑ v ∈ S ⟨n, by omega⟩, w v) + ∑ j : Fin n, ∑ v ∈ S ⟨j.val, by omega⟩ \ S ⟨j.val + 1, by omega⟩, w v =
          ∑ v ∈ S 0, w v := by
      intro n; induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hns; rw [Fin.sum_univ_castSucc]
        have h1 := ih (by omega); have h2 := Finset.sum_sdiff (f := w) (hS_anti ⟨n, by omega⟩)
        dsimp at h2 ⊢; omega
    have h0 := hgen (r + 1) le_rfl
    have heq : (∑ j : Fin (r + 1), ∑ v ∈ S ⟨j.val, by omega⟩ \ S ⟨j.val + 1, by omega⟩, w v) =
        ∑ j : Fin (r + 1), ∑ v ∈ S j.castSucc \ S j.succ, w v := Finset.sum_congr rfl fun _ _ => rfl
    rw [heq] at h0; omega
  have hlayer_all : ∑ j : Fin (r + 1),
        (1000 * (degL j * (S j.castSucc \ S j.succ).card) + lam * ∑ v ∈ S j.castSucc \ S j.succ, w v) ≤
        mbY * ((S 0).card - (S ⟨r + 1, by omega⟩).card) + extra_cnt * (mbA - mbY) + lam * (badA + badY) := by
    have hper : ∀ j : Fin (r + 1),
        1000 * (degL j * (S j.castSucc \ S j.succ).card) + lam * ∑ v ∈ S j.castSucc \ S j.succ, w v ≤
        mbY * (S j.castSucc \ S j.succ).card +
        ((LA j).card + if isSmallY j then (LY j).card else 0) * (mbA - mbY) +
        lam * ((∑ v ∈ LA j, (w v - capA j)) + (∑ v ∈ LY j, (w v - capY j))) := by
      intro j
      by_cases hemp : S j.castSucc \ S j.succ = ∅
      · obtain ⟨hu, _⟩ := hL_split j
        have hLA0 : LA j = ∅ := Finset.subset_empty.mp (by rw [← hemp, hu]; exact Finset.subset_union_left)
        have hLY0 : LY j = ∅ := Finset.subset_empty.mp (by rw [← hemp, hu]; exact Finset.subset_union_right)
        rw [hemp, hLA0, hLY0]; simp
      · have hne : (S j.castSucc \ S j.succ).Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        obtain ⟨hu, hdisj⟩ := hL_split j
        have hcard_j : (S j.castSucc \ S j.succ).card = (LA j).card + (LY j).card := by
          rw [hu, Finset.card_union_of_disjoint hdisj]
        have hsum_j : ∑ v ∈ S j.castSucc \ S j.succ, w v = (∑ v ∈ LA j, w v) + (∑ v ∈ LY j, w v) := by
          rw [hu, Finset.sum_union hdisj]
        have hwA_j : ∑ v ∈ LA j, w v ≤ capA j * (LA j).card + ∑ v ∈ LA j, (w v - capA j) := by
          have h1 : ∑ v ∈ LA j, w v ≤ ∑ v ∈ LA j, (capA j + (w v - capA j)) :=
            Finset.sum_le_sum fun v _ => by omega
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm] at h1; exact h1
        have hwY_j : ∑ v ∈ LY j, w v ≤ capY j * (LY j).card + ∑ v ∈ LY j, (w v - capY j) := by
          have h1 : ∑ v ∈ LY j, w v ≤ ∑ v ∈ LY j, (capY j + (w v - capY j)) :=
            Finset.sum_le_sum fun v _ => by omega
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm] at h1; exact h1
        have hrA := hrate_A j hne
        have hrY := hrate_Y j hne
        rw [hcard_j, hsum_j]
        split_ifs at hrY ⊢
        · nlinarith only [hrA, hrY, hwA_j, hwY_j]
        · nlinarith only [hrA, hrY, hwA_j, hwY_j]
    have hsum_per := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hper j
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum_per
    rw [hcard_sum] at hsum_per
    rw [Finset.sum_add_distrib] at hcnt_le
    have hmul_ex : (∑ j : Fin (r + 1), (LA j).card + ∑ j : Fin (r + 1), if isSmallY j then (LY j).card else 0) * (mbA - mbY) ≤
        extra_cnt * (mbA - mbY) := Nat.mul_le_mul_right _ hcnt_le
    have hmul_bad : lam * ((∑ j : Fin (r + 1), ∑ v ∈ LA j, (w v - capA j)) +
        (∑ j : Fin (r + 1), ∑ v ∈ LY j, (w v - capY j))) ≤ lam * (badA + badY) :=
      Nat.mul_le_mul_left lam (by omega)
    have hsum_lhs : 1000 * (∑ i : Fin (r + 1), degL i * (S i.castSucc \ S i.succ).card) +
        lam * (∑ i : Fin (r + 1), ∑ v ∈ S i.castSucc \ S i.succ, w v) =
        ∑ j : Fin (r + 1), (1000 * (degL j * (S j.castSucc \ S j.succ).card) + lam * ∑ v ∈ S j.castSucc \ S j.succ, w v) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [← hsum_lhs]; omega
  rw [hsum_w_peel]
  have h1 : 1000 * bipEdgesIn R (S 0) ≤ 1000 * bipEdgesIn R (S ⟨r + 1, by omega⟩) +
      ∑ j : Fin (r + 1), 1000 * (degL j * (S j.castSucc \ S j.succ).card) := by
    rw [← Finset.mul_sum]; exact le_trans (Nat.mul_le_mul_left 1000 hpeel_edges) (le_of_eq (Nat.mul_add ..))
  have h2 : lam * ((∑ v ∈ S ⟨r + 1, by omega⟩, w v) + ∑ j : Fin (r + 1), ∑ v ∈ S j.castSucc \ S j.succ, w v) =
      lam * (∑ v ∈ S ⟨r + 1, by omega⟩, w v) + ∑ j : Fin (r + 1), lam * ∑ v ∈ S j.castSucc \ S j.succ, w v := by
    rw [Nat.mul_add]; congr 1; rw [Finset.mul_sum]
  rw [h2]
  have hsum_comb : (∑ j : Fin (r + 1), 1000 * (degL j * (S j.castSucc \ S j.succ).card)) +
      (∑ j : Fin (r + 1), lam * ∑ v ∈ S j.castSucc \ S j.succ, w v) =
      ∑ j : Fin (r + 1), (1000 * (degL j * (S j.castSucc \ S j.succ).card) + lam * ∑ v ∈ S j.castSucc \ S j.succ, w v) :=
    Finset.sum_add_distrib.symm
  omega

/-! === Part 3C: `checkCase1R2_sound` and `checkC1ModeR2_sound` -/

lemma foldl_wsScanR2_spec (m d1 d2 W W1 W2 : ℕ) (ts : List ℕ) (cA0 cY0 : ℕ) :
    let step : (ℕ × ℕ × List (ℕ × ℕ)) → ℕ → (ℕ × ℕ × List (ℕ × ℕ)) := fun st t =>
      let cA := min st.1 (m0OfF (getF m d1 (t - 1) false) W1 + m0OfF (getF m d2 (t - 1) false) W2)
      let cY := min st.2.1 (m0OfF (getF m d1 (t - 2) false) W1 + m0OfF (getF m d2 (t - 2) false) W2)
      (cA, cY, st.2.2 ++ [(cA, cY)])
    let res := ts.foldl step (cA0, cY0, [])
    let pairs := res.2.2
    pairs.length = ts.length ∧
    (∀ j, j < ts.length → (pairs.getD j (W, W)).1 ≤ cA0 ∧ (pairs.getD j (W, W)).2 ≤ cY0) ∧
    (∀ j1 j2, j1 ≤ j2 → j2 < ts.length →
      (pairs.getD j2 (W, W)).1 ≤ (pairs.getD j1 (W, W)).1 ∧
      (pairs.getD j2 (W, W)).2 ≤ (pairs.getD j1 (W, W)).2) ∧
    (∀ j, j < ts.length →
      ((pairs.getD j (W, W)).1 = cA0 ∨
        ∃ i ≤ j, (pairs.getD j (W, W)).1 =
          m0OfF (getF m d1 (ts.getD i 0 - 1) false) W1 + m0OfF (getF m d2 (ts.getD i 0 - 1) false) W2) ∧
      ((pairs.getD j (W, W)).2 = cY0 ∨
        ∃ i ≤ j, (pairs.getD j (W, W)).2 =
          m0OfF (getF m d1 (ts.getD i 0 - 2) false) W1 + m0OfF (getF m d2 (ts.getD i 0 - 2) false) W2)) := by
  intro step res pairs
  have hgen : ∀ (l : List ℕ) (a y : ℕ) (acc : List (ℕ × ℕ)),
      (∀ p ∈ acc, a ≤ p.1 ∧ y ≤ p.2) →
      (∀ i1 i2, i1 ≤ i2 → i2 < acc.length →
        (acc.getD i2 (W, W)).1 ≤ (acc.getD i1 (W, W)).1 ∧
        (acc.getD i2 (W, W)).2 ≤ (acc.getD i1 (W, W)).2) →
      let out := l.foldl step (a, y, acc)
      out.2.2.length = acc.length + l.length ∧
      (∀ j < acc.length, out.2.2.getD j (W, W) = acc.getD j (W, W)) ∧
      (∀ j, acc.length ≤ j → j < acc.length + l.length →
        (out.2.2.getD j (W, W)).1 ≤ a ∧ (out.2.2.getD j (W, W)).2 ≤ y) ∧
      (∀ j1 j2, j1 ≤ j2 → j2 < acc.length + l.length →
        (out.2.2.getD j2 (W, W)).1 ≤ (out.2.2.getD j1 (W, W)).1 ∧
        (out.2.2.getD j2 (W, W)).2 ≤ (out.2.2.getD j1 (W, W)).2) ∧
      (∀ j, acc.length ≤ j → j < acc.length + l.length →
        ((out.2.2.getD j (W, W)).1 = a ∨
          ∃ i ≤ j - acc.length, (out.2.2.getD j (W, W)).1 =
            m0OfF (getF m d1 (l.getD i 0 - 1) false) W1 + m0OfF (getF m d2 (l.getD i 0 - 1) false) W2) ∧
        ((out.2.2.getD j (W, W)).2 = y ∨
          ∃ i ≤ j - acc.length, (out.2.2.getD j (W, W)).2 =
            m0OfF (getF m d1 (l.getD i 0 - 2) false) W1 + m0OfF (getF m d2 (l.getD i 0 - 2) false) W2)) := by
    intro l; induction l with
    | nil =>
      intro a y acc _ hmono
      refine ⟨by simp, fun _ _ => rfl, fun _ h1 h2 => by simp only [List.length_nil, add_zero] at h2; omega,
        fun j1 j2 h12 h2 => by simp only [List.length_nil, add_zero] at h2; exact hmono j1 j2 h12 h2,
        fun _ h1 h2 => by simp only [List.length_nil, add_zero] at h2; omega⟩
    | cons t rest ih =>
      intro a y acc hacc hmono
      simp only [List.foldl_cons]
      set a' := min a (m0OfF (getF m d1 (t - 1) false) W1 + m0OfF (getF m d2 (t - 1) false) W2)
      set y' := min y (m0OfF (getF m d1 (t - 2) false) W1 + m0OfF (getF m d2 (t - 2) false) W2)
      have ha'_le : a' ≤ a := min_le_left _ _
      have hy'_le : y' ≤ y := min_le_left _ _
      have hacc' : ∀ p ∈ acc ++ [(a', y')], a' ≤ p.1 ∧ y' ≤ p.2 := by
        intro p hp; rcases List.mem_append.mp hp with h1 | h2
        · have := hacc p h1; omega
        · simp at h2; subst h2; exact ⟨le_rfl, le_rfl⟩
      have hget_app : ∀ j < acc.length, (acc ++ [(a', y')]).getD j (W, W) = acc.getD j (W, W) := by
        intro j hj; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
      have hget_last : (acc ++ [(a', y')]).getD acc.length (W, W) = (a', y') := by
        simp [List.getD_eq_getElem?_getD]
      have hmono' : ∀ i1 i2, i1 ≤ i2 → i2 < (acc ++ [(a', y')]).length →
          ((acc ++ [(a', y')]).getD i2 (W, W)).1 ≤ ((acc ++ [(a', y')]).getD i1 (W, W)).1 ∧
          ((acc ++ [(a', y')]).getD i2 (W, W)).2 ≤ ((acc ++ [(a', y')]).getD i1 (W, W)).2 := by
        intro i1 i2 h12 hi2; simp only [List.length_append, List.length_singleton] at hi2
        by_cases h2 : i2 < acc.length
        · rw [hget_app i1 (by omega), hget_app i2 h2]; exact hmono i1 i2 h12 h2
        · have hi2e : i2 = acc.length := by omega
          subst hi2e; rw [hget_last]
          by_cases h1 : i1 < acc.length
          · rw [hget_app i1 h1]
            have hmem : acc.getD i1 (W, W) ∈ acc := by
              rw [List.getD_eq_getElem _ _ h1]; exact List.getElem_mem h1
            exact ⟨le_trans ha'_le (hacc _ hmem).1, le_trans hy'_le (hacc _ hmem).2⟩
          · have hi1e : i1 = acc.length := by omega
            subst hi1e; rw [hget_last]; exact ⟨le_rfl, le_rfl⟩
      obtain ⟨hlen, hpref, hle, hmo, hchar⟩ := ih a' y' (acc ++ [(a', y')]) hacc' hmono'
      simp only [List.length_append, List.length_singleton] at hlen hpref hle hmo hchar
      refine ⟨by rw [hlen]; simp only [List.length_cons]; omega,
        fun j hj => by rw [hpref j (by omega), hget_app j hj],
        fun j hj1 hj2 => ?_,
        fun j1 j2 h12 hj2 => by simp only [List.length_cons] at hj2; exact hmo j1 j2 h12 (by omega),
        fun j hj1 hj2 => ?_⟩
      · by_cases hje : j = acc.length
        · subst hje; rw [hpref acc.length (by omega), hget_last]; exact ⟨ha'_le, hy'_le⟩
        · have := hle j (by omega) (by simp only [List.length_cons] at hj2; omega)
          exact ⟨le_trans this.1 ha'_le, le_trans this.2 hy'_le⟩
      · by_cases hje : j = acc.length
        · subst hje; rw [hpref acc.length (by omega), hget_last]; dsimp only
          constructor
          · rcases min_choice a (m0OfF (getF m d1 (t - 1) false) W1 + m0OfF (getF m d2 (t - 1) false) W2) with h | h
            · exact Or.inl h
            · exact Or.inr ⟨0, by omega, by simp only [List.getD_cons_zero]; exact h⟩
          · rcases min_choice y (m0OfF (getF m d1 (t - 2) false) W1 + m0OfF (getF m d2 (t - 2) false) W2) with h | h
            · exact Or.inl h
            · exact Or.inr ⟨0, by omega, by simp only [List.getD_cons_zero]; exact h⟩
        · obtain ⟨hcA, hcY⟩ := hchar j (by omega) (by simp only [List.length_cons] at hj2; omega)
          constructor
          · rcases hcA with h | ⟨i, hi, heq⟩
            · rw [h]
              rcases min_choice a (m0OfF (getF m d1 (t - 1) false) W1 + m0OfF (getF m d2 (t - 1) false) W2) with h1 | h1
              · exact Or.inl h1
              · exact Or.inr ⟨0, by omega, by simp only [List.getD_cons_zero]; exact h1⟩
            · exact Or.inr ⟨i + 1, by omega, by simp only [List.getD_cons_succ]; exact heq⟩
          · rcases hcY with h | ⟨i, hi, heq⟩
            · rw [h]
              rcases min_choice y (m0OfF (getF m d1 (t - 2) false) W1 + m0OfF (getF m d2 (t - 2) false) W2) with h1 | h1
              · exact Or.inl h1
              · exact Or.inr ⟨0, by omega, by simp only [List.getD_cons_zero]; exact h1⟩
            · exact Or.inr ⟨i + 1, by omega, by simp only [List.getD_cons_succ]; exact heq⟩
  obtain ⟨hlen, _, hle, hmo, hchar⟩ := hgen ts cA0 cY0 [] (fun _ h => by simp at h) (fun _ _ _ h => by simp at h)
  simp only [List.length_nil, zero_add, Nat.sub_zero] at hlen hle hmo hchar
  exact ⟨hlen, fun j hj => hle j (Nat.zero_le _) hj, hmo, fun j hj => hchar j (Nat.zero_le _) hj⟩

lemma checkCase1R2_peel_bound {a0 b0 m d1 d2 lam W W1 W2 delta1 r a_cap t_auto M0A_K M0Y_K cA0 cY0 mbA mbY badA badY : ℕ}
    {ts : List ℕ} {wsPairs : List (ℕ × ℕ)}
    (hm : 10 ≤ m) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2) (hdel3 : 3 ≤ delta1)
    (hdel_le_acap : delta1 ≤ a_cap) (ht_auto : t_auto = max delta1 ((a_cap + 3) / 2))
    (hts_len : ts.length = a_cap + 1 - t_auto)
    (hts_getD : ∀ j, j < ts.length → ts.getD j 0 = t_auto + j)
    (hr_lt : r < ts.length)
    (hM0A_eq : M0A_K = min W (m0OfF (getF m d1 (delta1 - 1) false) W1 + m0OfF (getF m d2 (delta1 - 1) false) W2))
    (hM0Y_eq : M0Y_K = min W (m0OfF (getF m d1 (delta1 - 2) false) W1 + m0OfF (getF m d2 (delta1 - 2) false) W2))
    (hcA0_eq : cA0 = if delta1 < t_auto then M0A_K else W)
    (hcY0_eq : cY0 = if delta1 < t_auto then M0Y_K else W)
    (hws_le0 : ∀ j < ts.length, (wsPairs.getD j (W, W)).1 ≤ cA0 ∧ (wsPairs.getD j (W, W)).2 ≤ cY0)
    (hws_mono : ∀ j1 j2, j1 ≤ j2 → j2 < ts.length →
      (wsPairs.getD j2 (W, W)).1 ≤ (wsPairs.getD j1 (W, W)).1 ∧
      (wsPairs.getD j2 (W, W)).2 ≤ (wsPairs.getD j1 (W, W)).2)
    (hws_char : ∀ j < ts.length,
      ((wsPairs.getD j (W, W)).1 = cA0 ∨
        ∃ i ≤ j, (wsPairs.getD j (W, W)).1 =
          m0OfF (getF m d1 (ts.getD i 0 - 1) false) W1 + m0OfF (getF m d2 (ts.getD i 0 - 1) false) W2) ∧
      ((wsPairs.getD j (W, W)).2 = cY0 ∨
        ∃ i ≤ j, (wsPairs.getD j (W, W)).2 =
          m0OfF (getF m d1 (ts.getD i 0 - 2) false) W1 + m0OfF (getF m d2 (ts.getD i 0 - 2) false) W2))
    (hmbA_b0 : (if delta1 < t_auto then 1000 * (t_auto - 1) + lam * M0A_K else 0) ≤ mbA)
    (hmbY_b0 : (if delta1 < t_auto then 1000 * (t_auto - 1) + lam * M0Y_K else 0) ≤ mbY)
    (hmbA_ge : ∀ j < r, 1000 * (ts.getD (j + 1) 0 - 1) + lam * (wsPairs.getD j (W, W)).1 ≤ mbA)
    (hmbY_ge : ∀ j < r, 1000 * (ts.getD (j + 1) 0 - 1) + lam * (wsPairs.getD j (W, W)).2 ≤ mbY)
    (hbadA_eq : badA = if 0 < r then W - (wsPairs.getD (r - 1) (W, W)).1 else if delta1 < t_auto then W - M0A_K else 0)
    (hbadY_eq : badY = if 0 < r then W - (wsPairs.getD (r - 1) (W, W)).2 else if delta1 < t_auto then W - M0Y_K else 0)
    (R : SimpleGraph (Fin a0 ⊕ Fin b0))
    (hbip : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (K : Finset (Fin a0 ⊕ Fin b0))
    (hK_conn : (R.induce (K : Set (Fin a0 ⊕ Fin b0))).Connected)
    (hK_2conn : ∀ x : (K : Set (Fin a0 ⊕ Fin b0)),
      ((R.induce (K : Set (Fin a0 ⊕ Fin b0))).induce {z | z ≠ x}).Connected)
    (hK_deg : ∀ v ∈ K, delta1 ≤ (K.filter (R.Adj v)).card)
    (hKL_le : (K.filter (fun v => v.isLeft)).card ≤ a_cap)
    (w1 w2 : Fin a0 ⊕ Fin b0 → ℕ)
    (hS_f_side : ∀ (S : Finset (Fin a0 ⊕ Fin b0)) (t k : ℕ),
      S ⊆ K → 3 ≤ t → 1 ≤ k → k ≤ t - 1 →
      (R.induce (S : Set (Fin a0 ⊕ Fin b0))).Connected →
      (∀ x : (S : Set (Fin a0 ⊕ Fin b0)), ((R.induce (S : Set (Fin a0 ⊕ Fin b0))).induce {z | z ≠ x}).Connected) →
      (∀ v ∈ S, t ≤ (S.filter (R.Adj v)).card) →
      ∀ (side : Bool), ∀ x ∈ S.filter (fun v => v.isLeft = side), ∀ y ∈ S.filter (fun v => v.isLeft = side), x ≠ y →
        w1 y ≤ (getF m d1 k false).getD (w1 x) 0 ∧ w2 y ≤ (getF m d2 k false).getD (w2 x) 0)
    (hat_most_two : ∀ (S : Finset (Fin a0 ⊕ Fin b0)) (k : ℕ), S ⊆ K →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        w1 y ≤ (getF m d1 k false).getD (w1 x) 0 ∧ w2 y ≤ (getF m d2 k false).getD (w2 x) 0) →
      (S.filter (fun v => m0OfF (getF m d1 k false) W1 + m0OfF (getF m d2 k false) W2 < min W (w1 v + w2 v))).card ≤ 2)
    (hHj_props : ∀ j ≤ r,
      let Hj := maxCore R K (ts.getD j 0)
      Hj.Nonempty ∧
      ts.getD j 0 ≤ (Hj.filter (fun v => v.isLeft)).card ∧
      ts.getD j 0 ≤ (Hj.filter (fun v => v.isRight)).card ∧
      (R.induce (Hj : Set (Fin a0 ⊕ Fin b0))).Connected ∧
      (∀ x : (Hj : Set (Fin a0 ⊕ Fin b0)),
        ((R.induce (Hj : Set (Fin a0 ⊕ Fin b0))).induce {z | z ≠ x}).Connected)) :
    1000 * bipEdgesIn R K + lam * ∑ v ∈ K, min W (w1 v + w2 v) ≤
      1000 * bipEdgesIn R (maxCore R K (ts.getD r 0)) + lam * ∑ v ∈ maxCore R K (ts.getD r 0), min W (w1 v + w2 v) +
        mbY * (K.card - (maxCore R K (ts.getD r 0)).card) +
        (a_cap - ts.getD r 0) * (mbA - mbY) + lam * (2 * (badA + badY)) := by
  let H := fun j => maxCore R K (ts.getD j 0)
  let w : Fin a0 ⊕ Fin b0 → ℕ := fun v => min W (w1 v + w2 v)
  have htr_eq : ts.getD r 0 = t_auto + r := hts_getD r hr_lt
  have hH_sub_K : ∀ j, H j ⊆ K := fun j => maxCore_subset R K _
  have hH_anti : ∀ j1 j2, j1 ≤ j2 → j2 < ts.length → H j2 ⊆ H j1 := fun j1 j2 h12 hj2 => by
    apply maxCore_anti R K; rw [hts_getD j1 (by omega), hts_getD j2 hj2]; omega
  have hH_deg : ∀ j, ∀ v ∈ H j, ts.getD j 0 ≤ ((H j).filter (R.Adj v)).card :=
    fun j v hv => maxCore_deg R K _ v hv
  obtain ⟨_, ha_ge_tr, _, _, _⟩ := hHj_props r le_rfl
  obtain ⟨hS_anti_raw, hpeel_edges_raw⟩ := core_chain_peel_edges R hbip K hK_deg (by omega) hr_lt hts_getD
  let S : Fin (r + 2) → Finset (Fin a0 ⊕ Fin b0) := fun idx => if idx.val = 0 then K else H (idx.val - 1)
  let degL : Fin (r + 1) → ℕ := fun j => if j.val = 0 then t_auto - 1 else ts.getD j.val 0 - 1
  have hS_anti : ∀ j : Fin (r + 1), S j.succ ⊆ S j.castSucc := hS_anti_raw
  have hpeel_edges : bipEdgesIn R (S 0) ≤ bipEdgesIn R (S ⟨r + 1, by omega⟩) +
      ∑ j : Fin (r + 1), degL j * (S j.castSucc \ S j.succ).card := hpeel_edges_raw
  have hS0 : S 0 = K := rfl
  have hSlast : S ⟨r + 1, by omega⟩ = H r := rfl
  let capA : Fin (r + 1) → ℕ := fun j => if j.val = 0 then cA0 else (wsPairs.getD (j.val - 1) (W, W)).1
  let capY : Fin (r + 1) → ℕ := fun j => if j.val = 0 then cY0 else (wsPairs.getD (j.val - 1) (W, W)).2
  have hcapA_anti : ∀ j1 j2 : Fin (r + 1), j1.val ≤ j2.val → capA j2 ≤ capA j1 := by
    intro j1 j2 h12; dsimp [capA]; split_ifs
    · exact le_rfl
    · omega
    · exact (hws_le0 (j2.val - 1) (by omega)).1
    · exact (hws_mono (j1.val - 1) (j2.val - 1) (by omega) (by omega)).1
  have hcapY_anti : ∀ j1 j2 : Fin (r + 1), j1.val ≤ j2.val → capY j2 ≤ capY j1 := by
    intro j1 j2 h12; dsimp [capY]; split_ifs
    · exact le_rfl
    · omega
    · exact (hws_le0 (j2.val - 1) (by omega)).2
    · exact (hws_mono (j1.val - 1) (j2.val - 1) (by omega) (by omega)).2
  have hcapA_bad : ∀ j : Fin (r + 1), (((S j.castSucc).filter (fun v => v.isLeft)).filter (fun v => capA j < w v)).card ≤ 2 := by
    intro j
    have hK_cA0 : ∀ T ⊆ K.filter (fun v => v.isLeft), (T.filter (fun v => cA0 < w v)).card ≤ 2 := by
      intro T hTK
      by_cases hdt : delta1 < t_auto
      · rw [hcA0_eq, if_pos hdt, hM0A_eq]
        by_cases hW_sm : W ≤ m0OfF (getF m d1 (delta1 - 1) false) W1 + m0OfF (getF m d2 (delta1 - 1) false) W2
        · rw [min_eq_left hW_sm]
          have hemp : T.filter (fun v => W < w v) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro v _; dsimp [w]; omega
          rw [hemp]; simp
        · rw [min_eq_right (by omega)]
          exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hTK))
            (hat_most_two (K.filter (fun v => v.isLeft)) (delta1 - 1) (Finset.filter_subset _ K)
              (fun x hx y hy hxy => hS_f_side K delta1 (delta1 - 1) Finset.Subset.rfl hdel3 (by omega) le_rfl
                hK_conn hK_2conn hK_deg true x (by simpa using hx) y (by simpa using hy) hxy))
      · rw [hcA0_eq, if_neg hdt]
        have hemp : T.filter (fun v => W < w v) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro v _; dsimp [w]; omega
        rw [hemp]; simp
    by_cases hj0 : j.val = 0
    · have hcap : capA j = cA0 := if_pos hj0
      have hSj : S j.castSucc = K := by dsimp only [S, Fin.val_castSucc]; rw [if_pos hj0]
      simp only [hcap, hSj]; exact hK_cA0 _ Finset.Subset.rfl
    · have hcap : capA j = (wsPairs.getD (j.val - 1) (W, W)).1 := if_neg hj0
      have hSj : S j.castSucc = H (j.val - 1) := by dsimp only [S, Fin.val_castSucc]; rw [if_neg hj0]
      simp only [hcap, hSj]
      rcases (hws_char (j.val - 1) (by omega)).1 with hc0 | ⟨i, hij, hci⟩
      · rw [hc0]; exact hK_cA0 _ (Finset.filter_subset_filter _ (hH_sub_K _))
      · rw [hci]
        obtain ⟨_, _, _, hHi_c, hHi_2c⟩ := hHj_props i (by omega)
        have hti : ts.getD i 0 = t_auto + i := hts_getD i (by omega)
        exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset_filter _ (hH_anti i (j.val - 1) hij (by omega)))))
          (hat_most_two ((H i).filter (fun v => v.isLeft)) (ts.getD i 0 - 1)
            (Finset.Subset.trans (Finset.filter_subset _ _) (hH_sub_K i))
            (fun x hx y hy hxy => hS_f_side (H i) (ts.getD i 0) (ts.getD i 0 - 1) (hH_sub_K i) (by omega) (by omega) le_rfl
              hHi_c hHi_2c (hH_deg i) true x (by simpa using hx) y (by simpa using hy) hxy))
  have hcapY_bad : ∀ j : Fin (r + 1), (((S j.castSucc).filter (fun v => v.isRight)).filter (fun v => capY j < w v)).card ≤ 2 := by
    intro j
    have hK_cY0 : ∀ T ⊆ K.filter (fun v => v.isRight), (T.filter (fun v => cY0 < w v)).card ≤ 2 := by
      intro T hTK
      by_cases hdt : delta1 < t_auto
      · rw [hcY0_eq, if_pos hdt, hM0Y_eq]
        by_cases hW_sm : W ≤ m0OfF (getF m d1 (delta1 - 2) false) W1 + m0OfF (getF m d2 (delta1 - 2) false) W2
        · rw [min_eq_left hW_sm]
          have hemp : T.filter (fun v => W < w v) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro v _; dsimp [w]; omega
          rw [hemp]; simp
        · rw [min_eq_right (by omega)]
          exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hTK))
            (hat_most_two (K.filter (fun v => v.isRight)) (delta1 - 2) (Finset.filter_subset _ K)
              (fun x hx y hy hxy => hS_f_side K delta1 (delta1 - 2) Finset.Subset.rfl hdel3 (by omega) (by omega)
                hK_conn hK_2conn hK_deg false x
                  (mem_filter.mpr ⟨(mem_filter.mp hx).1, by have h := (mem_filter.mp hx).2; cases x <;> simp at h ⊢⟩)
                  y (mem_filter.mpr ⟨(mem_filter.mp hy).1, by have h := (mem_filter.mp hy).2; cases y <;> simp at h ⊢⟩) hxy))
      · rw [hcY0_eq, if_neg hdt]
        have hemp : T.filter (fun v => W < w v) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro v _; dsimp [w]; omega
        rw [hemp]; simp
    by_cases hj0 : j.val = 0
    · have hcap : capY j = cY0 := if_pos hj0
      have hSj : S j.castSucc = K := by dsimp only [S, Fin.val_castSucc]; rw [if_pos hj0]
      simp only [hcap, hSj]; exact hK_cY0 _ Finset.Subset.rfl
    · have hcap : capY j = (wsPairs.getD (j.val - 1) (W, W)).2 := if_neg hj0
      have hSj : S j.castSucc = H (j.val - 1) := by dsimp only [S, Fin.val_castSucc]; rw [if_neg hj0]
      simp only [hcap, hSj]
      rcases (hws_char (j.val - 1) (by omega)).2 with hc0 | ⟨i, hij, hci⟩
      · rw [hc0]; exact hK_cY0 _ (Finset.filter_subset_filter _ (hH_sub_K _))
      · rw [hci]
        obtain ⟨_, _, _, hHi_c, hHi_2c⟩ := hHj_props i (by omega)
        have hti : ts.getD i 0 = t_auto + i := hts_getD i (by omega)
        exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset_filter _ (hH_anti i (j.val - 1) hij (by omega)))))
          (hat_most_two ((H i).filter (fun v => v.isRight)) (ts.getD i 0 - 2)
            (Finset.Subset.trans (Finset.filter_subset _ _) (hH_sub_K i))
            (fun x hx y hy hxy => hS_f_side (H i) (ts.getD i 0) (ts.getD i 0 - 2) (hH_sub_K i) (by omega) (by omega) (by omega)
              hHi_c hHi_2c (hH_deg i) false x
              (mem_filter.mpr ⟨(mem_filter.mp hx).1, by have h := (mem_filter.mp hx).2; cases x <;> simp at h ⊢⟩)
              y (mem_filter.mpr ⟨(mem_filter.mp hy).1, by have h := (mem_filter.mp hy).2; cases y <;> simp at h ⊢⟩) hxy))
  have hbadA_ge : 2 * (W - capA ⟨r, by omega⟩) ≤ 2 * badA := by
    rw [hbadA_eq]; dsimp [capA]; by_cases hr0 : 0 < r
    · rw [if_neg (by omega), if_pos hr0]
    · rw [if_pos (by omega), if_neg hr0, hcA0_eq]; split_ifs <;> omega
  have hbadY_ge : 2 * (W - capY ⟨r, by omega⟩) ≤ 2 * badY := by
    rw [hbadY_eq]; dsimp [capY]; by_cases hr0 : 0 < r
    · rw [if_neg (by omega), if_pos hr0]
    · rw [if_pos (by omega), if_neg hr0, hcY0_eq]; split_ifs <;> omega
  have hrate : ∀ j : Fin (r + 1), (S j.castSucc \ S j.succ).Nonempty →
      1000 * degL j + lam * capA j ≤ mbY + (mbA - mbY) ∧ 1000 * degL j + lam * capY j ≤ mbY := by
    intro j hne
    by_cases hj0 : j.val = 0
    · dsimp [degL, capA, capY]; rw [if_pos hj0, if_pos hj0, if_pos hj0]
      by_cases hdt : delta1 < t_auto
      · rw [hcA0_eq, hcY0_eq, if_pos hdt, if_pos hdt]
        rw [if_pos hdt] at hmbA_b0 hmbY_b0; omega
      · exfalso
        have ht0 : ts.getD 0 0 = delta1 := by rw [hts_getD 0 (by omega)]; omega
        have hEq : H 0 = K := Finset.Subset.antisymm (hH_sub_K 0)
          (subset_maxCore R Finset.Subset.rfl (fun v hv => by rw [ht0]; exact hK_deg v hv))
        have hS1 : S j.castSucc = K := by dsimp only [S, Fin.val_castSucc]; rw [if_pos hj0]
        have hS2 : S j.succ = H 0 := by change H j.val = H 0; rw [hj0]
        rw [hS1, hS2, hEq, Finset.sdiff_self] at hne; exact Finset.not_nonempty_empty hne
    · dsimp [degL, capA, capY]; rw [if_neg hj0, if_neg hj0, if_neg hj0]
      have hA := hmbA_ge (j.val - 1) (by omega)
      have hY := hmbY_ge (j.val - 1) (by omega)
      have hidx : j.val - 1 + 1 = j.val := by omega
      rw [hidx] at hA hY; omega
  have hcnt_le : ∑ j : Fin (r + 1),
      (((S j.castSucc).filter (fun v => v.isLeft) \ (S j.succ).filter (fun v => v.isLeft)).card +
        if False then ((S j.castSucc).filter (fun v => v.isRight) \ (S j.succ).filter (fun v => v.isRight)).card else 0) ≤
      a_cap - ts.getD r 0 := by
    simp only [ite_false, Nat.add_zero]
    have hgen : ∀ n (hn : n ≤ r + 1),
        ((S ⟨n, by omega⟩).filter (fun v => v.isLeft)).card +
          ∑ j : Fin n, ((S ⟨j.val, by omega⟩).filter (fun v => v.isLeft) \ (S ⟨j.val + 1, by omega⟩).filter (fun v => v.isLeft)).card =
          ((S 0).filter (fun v => v.isLeft)).card := by
      intro n; induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hns; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
        have h1 := ih (by omega)
        have h2 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter (fun v => v.isLeft) (hS_anti ⟨n, by omega⟩))
        dsimp at h2 ⊢; omega
    have h0 := hgen (r + 1) le_rfl
    have heq : (∑ j : Fin (r + 1), ((S ⟨j.val, by omega⟩).filter (fun v => v.isLeft) \ (S ⟨j.val + 1, by omega⟩).filter (fun v => v.isLeft)).card) =
        ∑ j : Fin (r + 1), ((S j.castSucc).filter (fun v => v.isLeft) \ (S j.succ).filter (fun v => v.isLeft)).card :=
      Finset.sum_congr rfl fun _ _ => rfl
    rw [hS0, hSlast, heq] at h0; dsimp only [H] at h0; omega
  have hres := peel_chain_potential_bound (B := 2) (W := W) (lam := lam) (mbA := mbA) (mbY := mbY)
    (badA := 2 * badA) (badY := 2 * badY) (extra_cnt := a_cap - ts.getD r 0)
    R S w degL capA capY (fun _ => False) hS_anti hpeel_edges (fun v _ => min_le_left _ _)
    hcapA_anti hcapY_anti hcapA_bad hcapY_bad hbadA_ge hbadY_ge
    (fun j hne => (hrate j hne).1) (fun j hne => by simp only [ite_false]; exact (hrate j hne).2) hcnt_le
  have hbad_eq : 2 * badA + 2 * badY = 2 * (badA + badY) := by rw [Nat.mul_add]
  rw [hbad_eq] at hres; exact hres

lemma checkCase1R2_sound {a0 b0 m d1 d2 lam C W W1 W2 P_acc R_c1 delta1 : ℕ}
    (hm : 10 ≤ m) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2) (hdel3 : 3 ≤ delta1)
    (hGHLM : BipGHLM)
    (R : SimpleGraph (Fin a0 ⊕ Fin b0))
    (hbip : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (K : Finset (Fin a0 ⊕ Fin b0))
    (hK_ne : K.Nonempty)
    (hK_conn : (R.induce (K : Set (Fin a0 ⊕ Fin b0))).Connected)
    (hK_2conn : ∀ x : (K : Set (Fin a0 ⊕ Fin b0)),
      ((R.induce (K : Set (Fin a0 ⊕ Fin b0))).induce {z | z ≠ x}).Connected)
    (hK_deg : ∀ v ∈ K, delta1 ≤ (K.filter (R.Adj v)).card)
    (hKL_le : (K.filter (fun v => v.isLeft)).card ≤ min (m - 1) (2 * m - 1 - d1 - d2))
    (hKR_le : (K.filter (fun v => v.isRight)).card ≤ 2 * m - 1 - d1 - d2)
    (hK_tot : K.card ≤ (2 * m - 1 - d1 - d2) + (2 * m - 2 - d1 - d2))
    (hK_min_bR : min (K.filter (fun v => v.isLeft)).card (K.filter (fun v => v.isRight)).card ≤ 2 * m - 2 - d1 - d2)
    (w1 w2 : Fin a0 ⊕ Fin b0 → ℕ)
    (hW1_le : W1 ≤ dCSharp m d1) (hW2_le : W2 ≤ dCSharp m d2)
    (hw1_le : ∀ v ∈ K, w1 v ≤ W1) (hw2_le : ∀ v ∈ K, w2 v ≤ W2)
    (hF : ∀ k, ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
      (∃ ℓ : ℕ, ∀ j : ℕ, j < k →
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧ P.length ≤ 2 * m - 2) →
      w1 y ≤ (getF m d1 k false).getD (w1 x) 0 ∧ w2 y ≤ (getF m d2 k false).getD (w2 x) 0)
    (hpot : C * (K.card - 2) < 1000 * bipEdgesIn R K + lam * (∑ v ∈ K, min W (w1 v + w2 v)) + P_acc * K.card + R_c1)
    (hok : checkCase1R2 m d1 d2 lam C W W1 W2 P_acc R_c1 delta1 = true) :
    False := by
  unfold checkCase1R2 at hok
  set aR := 2 * m - 1 - d1 - d2
  set bR := 2 * m - 2 - d1 - d2
  let w : Fin a0 ⊕ Fin b0 → ℕ := fun v => min W (w1 v + w2 v)
  have hw_le : ∀ v ∈ K, w v ≤ W := fun v _ => min_le_left _ _
  have hKL_ge_del : delta1 ≤ (K.filter (fun v => v.isLeft)).card := by
    obtain ⟨v0, hv0⟩ := hK_ne
    cases hv0' : v0 with
    | inr y0 =>
      have hsub : K.filter (R.Adj (Sum.inr y0)) ⊆ K.filter (fun v => v.isLeft) := by
        intro u hu; obtain ⟨huK, hadj⟩ := mem_filter.mp hu
        refine mem_filter.mpr ⟨huK, ?_⟩
        rcases hbip _ _ hadj with ⟨h1, _⟩ | ⟨_, h2⟩
        · simp at h1
        · exact h2
      exact le_trans (hK_deg (Sum.inr y0) (hv0' ▸ hv0)) (Finset.card_le_card hsub)
    | inl x0 =>
      have hne_n : (K.filter (R.Adj (Sum.inl x0))).Nonempty :=
        Finset.card_pos.mp (by have := hK_deg (Sum.inl x0) (hv0' ▸ hv0); omega)
      obtain ⟨y0, hy0⟩ := hne_n
      have hy0R : y0.isRight := by
        rcases hbip _ _ (mem_filter.mp hy0).2 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · simp at h1
      have hsub : K.filter (R.Adj y0) ⊆ K.filter (fun v => v.isLeft) := by
        intro u hu; obtain ⟨huK, hadj⟩ := mem_filter.mp hu
        refine mem_filter.mpr ⟨huK, ?_⟩
        rcases hbip _ _ hadj with ⟨h1, _⟩ | ⟨_, h2⟩
        · cases y0 <;> simp at hy0R h1
        · exact h2
      exact le_trans (hK_deg y0 (mem_filter.mp hy0).1) (Finset.card_le_card hsub)
  have hKR_ge_del : delta1 ≤ (K.filter (fun v => v.isRight)).card := by
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < (K.filter (fun v => v.isLeft)).card)
    have hx0L := (mem_filter.mp hx0).2
    have hsub : K.filter (R.Adj x0) ⊆ K.filter (fun v => v.isRight) := by
      intro u hu; obtain ⟨huK, hadj⟩ := mem_filter.mp hu
      refine mem_filter.mpr ⟨huK, ?_⟩
      rcases hbip _ _ hadj with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · cases x0 <;> simp at hx0L h1
    exact le_trans (hK_deg x0 (mem_filter.mp hx0).1) (Finset.card_le_card hsub)
  have hdel_ok : ¬ (m ≤ delta1 ∨ bR < delta1) := by omega
  rw [if_neg hdel_ok] at hok
  set n_max := min (aR + bR) ((m - 1) + aR)
  set a_cap := min (m - 1) aR
  set t_auto := max delta1 ((a_cap + 3) / 2)
  set ts := (List.range (a_cap + 1 - t_auto)).map (fun j => t_auto + j)
  set pA1 := excOfF (getF m d1 (delta1 - 1) false) W1 (delta1 - 1)
  set pA2 := excOfF (getF m d2 (delta1 - 1) false) W2 (delta1 - 1)
  set M0A_K := min W (pA1.1 + pA2.1); set exA_K := pA1.2 + pA2.2
  set pY1 := excOfF (getF m d1 (delta1 - 2) false) W1 (delta1 - 1)
  set pY2 := excOfF (getF m d2 (delta1 - 2) false) W2 (delta1 - 1)
  set M0Y_K := min W (pY1.1 + pY2.1); set exY_K := pY1.2 + pY2.2
  set cA0 := if delta1 < t_auto then M0A_K else W
  set cY0 := if delta1 < t_auto then M0Y_K else W
  have hK_split : (K.filter (fun v => v.isLeft)).card + (K.filter (fun v => v.isRight)).card = K.card := by
    have hdisj : Disjoint (K.filter (fun v => v.isLeft)) (K.filter (fun v => v.isRight)) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have hv1 := (mem_filter.mp h1).2; have hv2 := (mem_filter.mp h2).2; cases v <;> simp at hv1 hv2
    have hu : K.filter (fun v => v.isLeft) ∪ K.filter (fun v => v.isRight) = K := by
      ext v; simp only [mem_union, mem_filter]; cases v <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hu]
  have hK_le_nmax : K.card ≤ n_max := by omega
  have hK_ge_2del : 2 * delta1 ≤ K.card := by omega
  have hts_len : ts.length = a_cap + 1 - t_auto := by simp [ts]
  have hts_pos : 0 < ts.length := by omega
  have hts_getD : ∀ j, j < ts.length → ts.getD j 0 = t_auto + j := fun j hj => by
    simp only [ts]; rw [getD_map_range _ j (by omega)]
  have hW1_f : ∀ k, W1 ≤ (getF m d1 k false).length - 1 := fun k => by rw [getF_len]; omega
  have hW2_f : ∀ k, W2 ≤ (getF m d2 k false).length - 1 := fun k => by rw [getF_len]; omega
  have hS_f_side : ∀ (S : Finset (Fin a0 ⊕ Fin b0)) (t k : ℕ),
      S ⊆ K → 3 ≤ t → 1 ≤ k → k ≤ t - 1 →
      (R.induce (S : Set (Fin a0 ⊕ Fin b0))).Connected →
      (∀ x : (S : Set (Fin a0 ⊕ Fin b0)), ((R.induce (S : Set (Fin a0 ⊕ Fin b0))).induce {z | z ≠ x}).Connected) →
      (∀ v ∈ S, t ≤ (S.filter (R.Adj v)).card) →
      ∀ (side : Bool), ∀ x ∈ S.filter (fun v => v.isLeft = side), ∀ y ∈ S.filter (fun v => v.isLeft = side), x ≠ y →
        w1 y ≤ (getF m d1 k false).getD (w1 x) 0 ∧ w2 y ≤ (getF m d2 k false).getD (w2 x) 0 := by
    intro S t k hSK ht3 hk1 hkt hSc hS2 hSdeg side x hx y hy hxy
    have hxS := (mem_filter.mp hx).1; have hxside := (mem_filter.mp hx).2
    have hyS := (mem_filter.mp hy).1; have hyside := (mem_filter.mp hy).2
    have hSL_le : (S.filter (fun v => v.isLeft)).card ≤ m - 1 :=
      le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hSK)) (le_trans hKL_le (min_le_left _ _))
    have hS3 : 3 ≤ S.card := by
      have h1 := hSdeg x hxS; have := Finset.card_le_card (Finset.filter_subset (R.Adj x) S); omega
    obtain ⟨ℓ, hℓ2, hpaths⟩ := ghlm_same_side_in_H hk1 hGHLM R hbip S hS3 ⟨hSc, hS2⟩
      (fun v hv => le_trans (by omega : k + 1 ≤ t) (hSdeg v hv)) x y hxS hyS hxy (hxside.trans hyside.symm)
    refine hF k x (hSK hxS) y (hSK hyS) hxy ⟨ℓ, fun j hj => ?_⟩
    obtain ⟨P, hPp, hPl, hPsup⟩ := hpaths j hj
    have hPlen_le : P.length ≤ 2 * m - 2 := by
      have hle := walk_len_le_two_left_in_S R hbip S P hPp hPsup; omega
    exact ⟨P, hPp, hPl, by omega, hPlen_le⟩
  -- Helper: at most 2 vertices in `S_side` have `w v > m0_1 + m0_2`!
  have hat_most_two : ∀ (S : Finset (Fin a0 ⊕ Fin b0)) (k : ℕ), S ⊆ K →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        w1 y ≤ (getF m d1 k false).getD (w1 x) 0 ∧ w2 y ≤ (getF m d2 k false).getD (w2 x) 0) →
      (S.filter (fun v => m0OfF (getF m d1 k false) W1 + m0OfF (getF m d2 k false) W2 < w v)).card ≤ 2 := by
    intro S k hSK hpair
    let E1 := S.filter (fun v => m0OfF (getF m d1 k false) W1 < w1 v)
    let E2 := S.filter (fun v => m0OfF (getF m d2 k false) W2 < w2 v)
    have h1 : E1.card ≤ 1 := at_most_one_above_m0
      (fun v hv => le_min (hw1_le v (hSK hv)) (le_trans (hw1_le v (hSK hv)) (hW1_f k)))
      (fun x hx y hy hxy => (hpair x hx y hy hxy).1)
    have h2 : E2.card ≤ 1 := at_most_one_above_m0
      (fun v hv => le_min (hw2_le v (hSK hv)) (le_trans (hw2_le v (hSK hv)) (hW2_f k)))
      (fun x hx y hy hxy => (hpair x hx y hy hxy).2)
    have hsub : S.filter (fun v => m0OfF (getF m d1 k false) W1 + m0OfF (getF m d2 k false) W2 < w v) ⊆ E1 ∪ E2 := by
      intro v hv; obtain ⟨hvS, hvgt⟩ := mem_filter.mp hv
      rw [Finset.mem_union, mem_filter, mem_filter]
      by_contra hnot; push Not at hnot
      have := hnot.1 hvS; have := hnot.2 hvS; dsimp [w] at hvgt; omega
    exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (by omega))
  -- Define `H j := maxCore R K (ts.getD j 0)`!
  let H : ℕ → Finset (Fin a0 ⊕ Fin b0) := fun j => maxCore R K (ts.getD j 0)
  have hH_sub_K : ∀ j, H j ⊆ K := fun j => maxCore_subset R K _
  have hH_anti : ∀ j1 j2, j1 ≤ j2 → j2 < ts.length → H j2 ⊆ H j1 := fun j1 j2 h12 hj2 => by
    apply maxCore_anti R K; rw [hts_getD j1 (by omega), hts_getD j2 hj2]; omega
  have hH_deg : ∀ j, ∀ v ∈ H j, ts.getD j 0 ≤ ((H j).filter (R.Adj v)).card :=
    fun j v hv => maxCore_deg R K _ v hv
  set deg0 := t_auto - 1
  obtain ⟨hnoCoreOk, hok⟩ := (by intro b c h; cases b <;> simp at h; exact ⟨rfl, h⟩ :
    ∀ b c : Bool, (if !b then false else c) = true → b = true ∧ c = true) _ _ hok
  -- Helper: `∑ v ∈ S, w v ≤ min W (p1.1 + p2.1) * S.card + (p1.2 + p2.2)`!
  have hsum_exc2 : ∀ (S : Finset (Fin a0 ⊕ Fin b0)) (k deg_pen : ℕ), S ⊆ K → deg_pen + 1 ≤ S.card →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        w1 y ≤ (getF m d1 k false).getD (w1 x) 0 ∧ w2 y ≤ (getF m d2 k false).getD (w2 x) 0) →
      let q1 := excOfF (getF m d1 k false) W1 deg_pen
      let q2 := excOfF (getF m d2 k false) W2 deg_pen
      ∑ v ∈ S, w v ≤ min W (q1.1 + q2.1) * S.card + (q1.2 + q2.2) := by
    intro S k deg_pen hSK hcard hpair q1 q2
    by_cases hW_sm : W ≤ q1.1 + q2.1
    · rw [min_eq_left hW_sm]
      calc ∑ v ∈ S, w v ≤ ∑ _v ∈ S, W := Finset.sum_le_sum fun v _ => min_le_left _ _
        _ = W * S.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ W * S.card + (q1.2 + q2.2) := Nat.le_add_right _ _
    · rw [min_eq_right (by omega)]
      have h1 := excOfF_sound (S := S) (w := w1) (f := getF m d1 k false) (W := W1) (deg_pen := deg_pen)
        hcard (fun v hv => le_min (hw1_le v (hSK hv)) (le_trans (hw1_le v (hSK hv)) (hW1_f k)))
        (fun x hx y hy hxy => (hpair x hx y hy hxy).1)
      have h2 := excOfF_sound (S := S) (w := w2) (f := getF m d2 k false) (W := W2) (deg_pen := deg_pen)
        hcard (fun v hv => le_min (hw2_le v (hSK hv)) (le_trans (hw2_le v (hSK hv)) (hW2_f k)))
        (fun x hx y hy hxy => (hpair x hx y hy hxy).2)
      have hle : ∑ v ∈ S, w v ≤ (∑ v ∈ S, w1 v) + (∑ v ∈ S, w2 v) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun v _ => min_le_right _ _
      have hmul : (q1.1 + q2.1) * S.card = q1.1 * S.card + q2.1 * S.card := Nat.add_mul ..
      dsimp only [q1, q2] at hmul ⊢; omega
  by_cases hH0_empty : H 0 = ∅
  · have hdel_lt : delta1 < t_auto := by
      by_contra hge
      have ht0 : ts.getD 0 0 = delta1 := by rw [hts_getD 0 hts_pos]; omega
      have hKsub : K ⊆ H 0 := subset_maxCore R Finset.Subset.rfl (fun v hv => by rw [ht0]; exact hK_deg v hv)
      rw [hH0_empty] at hKsub; exact hK_ne.ne_empty (Finset.subset_empty.mp hKsub)
    rw [if_pos hdel_lt] at hnoCoreOk
    simp only [Bool.and_eq_true] at hnoCoreOk
    obtain ⟨hp1, hp2⟩ := hnoCoreOk
    have hsumW : ∑ v ∈ K, w v ≤ W * K.card := by
      calc ∑ v ∈ K, w v ≤ ∑ _v ∈ K, W := Finset.sum_le_sum fun v _ => min_le_left _ _
        _ = W * K.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have hsumExc : ∑ v ∈ K, w v ≤ max M0A_K M0Y_K * K.card + (exA_K + exY_K) := by
      have hL : ∑ v ∈ K.filter (fun v => v.isLeft), w v ≤ M0A_K * (K.filter (fun v => v.isLeft)).card + exA_K :=
        hsum_exc2 (K.filter (fun v => v.isLeft)) (delta1 - 1) (delta1 - 1) (Finset.filter_subset _ K)
          (by omega) (fun x hx y hy hxy => hS_f_side K delta1 (delta1 - 1) Finset.Subset.rfl hdel3 (by omega) le_rfl
            hK_conn hK_2conn hK_deg true x (by simpa using hx) y (by simpa using hy) hxy)
      have hR : ∑ v ∈ K.filter (fun v => v.isRight), w v ≤ M0Y_K * (K.filter (fun v => v.isRight)).card + exY_K :=
        hsum_exc2 (K.filter (fun v => v.isRight)) (delta1 - 2) (delta1 - 1) (Finset.filter_subset _ K)
          (by omega) (fun x hx y hy hxy => hS_f_side K delta1 (delta1 - 2) Finset.Subset.rfl hdel3 (by omega) (by omega)
            hK_conn hK_2conn hK_deg false x
            (mem_filter.mpr ⟨(mem_filter.mp hx).1, by have h := (mem_filter.mp hx).2; cases x <;> simp at h ⊢⟩)
            y (mem_filter.mpr ⟨(mem_filter.mp hy).1, by have h := (mem_filter.mp hy).2; cases y <;> simp at h ⊢⟩) hxy)
      have hdisj : Disjoint (K.filter (fun v => v.isLeft)) (K.filter (fun v => v.isRight)) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        have hv1 := (mem_filter.mp h1).2; have hv2 := (mem_filter.mp h2).2; cases v <;> simp at hv1 hv2
      have hu : K.filter (fun v => v.isLeft) ∪ K.filter (fun v => v.isRight) = K := by
        ext v; simp only [mem_union, mem_filter]; cases v <;> simp
      have hsum_split : ∑ v ∈ K, w v = (∑ v ∈ K.filter (fun v => v.isLeft), w v) + ∑ v ∈ K.filter (fun v => v.isRight), w v := by
        rw [← Finset.sum_union hdisj, hu]
      rw [hsum_split]
      have hmL : M0A_K * (K.filter (fun v => v.isLeft)).card ≤ max M0A_K M0Y_K * (K.filter (fun v => v.isLeft)).card :=
        Nat.mul_le_mul_right _ (le_max_left _ _)
      have hmR : M0Y_K * (K.filter (fun v => v.isRight)).card ≤ max M0A_K M0Y_K * (K.filter (fun v => v.isRight)).card :=
        Nat.mul_le_mul_right _ (le_max_right _ _)
      have hadd : max M0A_K M0Y_K * (K.filter (fun v => v.isLeft)).card + max M0A_K M0Y_K * (K.filter (fun v => v.isRight)).card =
          max M0A_K M0Y_K * K.card := by rw [← Nat.mul_add, hK_split]
      linarith only [hL, hR, hmL, hmR, hadd]
    have hdegen : ∀ T : Finset (Fin a0 ⊕ Fin b0), T ⊆ K → T.Nonempty → ∃ v ∈ T, (T.filter (R.Adj v)).card ≤ deg0 := by
      have ht0 : ts.getD 0 0 = t_auto := by rw [hts_getD 0 hts_pos]; omega
      have h0 := maxCore_empty_degen R K t_auto (by rw [← ht0]; exact hH0_empty)
      intro T hTK hTne; obtain ⟨v, hvT, hvd⟩ := h0 T hTK hTne; exact ⟨v, hvT, by omega⟩
    exact noCore_contra R hbip K hK_ge_2del hK_le_nmax hdel3 w hsumW hsumExc hdegen hpot hp1 hp2
  -- Otherwise `H 0 ≠ ∅`: pick largest `r < ts.length` with `(H r).Nonempty`!
  have hex_r : ∃ r : ℕ, r < ts.length ∧ (H r).Nonempty ∧ (r + 1 < ts.length → H (r + 1) = ∅) := by
    let S_ne := (Finset.range ts.length).filter (fun j => (H j).Nonempty)
    have hS0 : 0 ∈ S_ne := mem_filter.mpr ⟨Finset.mem_range.mpr hts_pos, Finset.nonempty_iff_ne_empty.mpr hH0_empty⟩
    let r := S_ne.max' ⟨0, hS0⟩
    have hr_mem := Finset.max'_mem S_ne ⟨0, hS0⟩
    obtain ⟨hr_lt, hr_ne⟩ := mem_filter.mp hr_mem
    refine ⟨r, Finset.mem_range.mp hr_lt, hr_ne, fun hlt => ?_⟩
    by_contra hne
    have hr1_mem : r + 1 ∈ S_ne := mem_filter.mpr ⟨Finset.mem_range.mpr hlt, Finset.nonempty_iff_ne_empty.mpr hne⟩
    have := Finset.le_max' S_ne (r + 1) hr1_mem; omega
  obtain ⟨r, hr_lt, hHr_ne, hHr_top⟩ := hex_r
  have hrok := List.all_eq_true.mp hok r (List.mem_range.mpr hr_lt)
  set tr := ts.getD r 0
  have htr_eq : tr = t_auto + r := hts_getD r hr_lt
  have hHj_props := core_chain_props_left R hbip K hKL_le (by omega) (by omega) hr_lt hts_getD hHr_ne
  obtain ⟨_, ha_ge_tr, hy_ge_tr, hHr_conn, hHr_2conn⟩ := hHj_props r le_rfl
  set a := ((H r).filter (fun v => v.isLeft)).card
  set y0 := ((H r).filter (fun v => v.isRight)).card
  have ha_le : a ≤ a_cap := le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (hH_sub_K r))) hKL_le
  have hy_le : y0 ≤ aR := le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (hH_sub_K r))) hKR_le
  have hHr_card : a + y0 = (H r).card := by
    have hdisj : Disjoint ((H r).filter (fun v => v.isLeft)) ((H r).filter (fun v => v.isRight)) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have hv1 := (mem_filter.mp h1).2; have hv2 := (mem_filter.mp h2).2; cases v <;> simp at hv1 hv2
    have hu : (H r).filter (fun v => v.isLeft) ∪ (H r).filter (fun v => v.isRight) = H r := by
      ext v; simp only [mem_union, mem_filter]; cases v <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hu]
  have hK_ge_Hr : (H r).card ≤ K.card := Finset.card_le_card (hH_sub_K r)
  have h2tr_le : 2 * tr ≤ n_max := by omega
  rw [if_neg (by omega : ¬ n_max < 2 * tr)] at hrok
  set wsScan := ts.foldl (fun (st : ℕ × ℕ × List (ℕ × ℕ)) t =>
    let cA := min st.1 (m0OfF (getF m d1 (t - 1) false) W1 + m0OfF (getF m d2 (t - 1) false) W2)
    let cY := min st.2.1 (m0OfF (getF m d1 (t - 2) false) W1 + m0OfF (getF m d2 (t - 2) false) W2)
    (cA, cY, st.2.2 ++ [(cA, cY)])) (cA0, cY0, [])
  set wsPairs := wsScan.2.2
  obtain ⟨hws_len, hws_le0, hws_mono, hws_char⟩ := foldl_wsScanR2_spec m d1 d2 W W1 W2 ts cA0 cY0
  have hja_mem : a - tr ∈ List.range (a_cap + 1 - tr) := List.mem_range.mpr (by omega)
  have hjaok := List.all_eq_true.mp hrok (a - tr) hja_mem
  have ha_eq : tr + (a - tr) = a := by omega
  rw [ha_eq] at hjaok
  set qA1 := excOfF (getF m d1 (tr - 1) false) W1 (tr - 1)
  set qA2 := excOfF (getF m d2 (tr - 1) false) W2 (tr - 1)
  set M0A_tr := qA1.1 + qA2.1; set exA_tr := qA1.2 + qA2.2
  set qY1 := excOfF (getF m d1 (tr - 2) false) W1 (tr - 1)
  set qY2 := excOfF (getF m d2 (tr - 2) false) W2 (tr - 1)
  set M0Y_tr := qY1.1 + qY2.1; set exY_tr := qY1.2 + qY2.2
  set K_lay := ts.length - 1
  set deg_top := if r = K_lay then a_cap else ts.getD (r + 1) 0 - 1
  set bA0 := if delta1 < t_auto then 1000 * deg0 + lam * M0A_K else 0
  set bY0 := if delta1 < t_auto then 1000 * deg0 + lam * M0Y_K else 0
  set mbA := (List.range r).foldl (fun acc j =>
    max acc (1000 * (ts.getD (j + 1) 0 - 1) + lam * (wsPairs.getD j (W, W)).1)) bA0
  set mbY := (List.range r).foldl (fun acc j =>
    max acc (1000 * (ts.getD (j + 1) 0 - 1) + lam * (wsPairs.getD j (W, W)).2)) bY0
  set badA := if 0 < r then W - (wsPairs.getD (r - 1) (W, W)).1 else if delta1 < t_auto then W - M0A_K else 0
  set badY := if 0 < r then W - (wsPairs.getD (r - 1) (W, W)).2 else if delta1 < t_auto then W - M0Y_K else 0
  set bad_tot := 2 * (badA + badY)
  set extra_peel := (a_cap - tr) * (mbA - mbY)
  set wA := min (W * a) (M0A_tr * a + exA_tr)
  set y_hi_a := min aR (n_max - a)
  have hy_le_hia : y0 ≤ y_hi_a := by omega
  rw [if_neg (by omega : ¬ y_hi_a < tr)] at hjaok
  set rawCuts := [tr, y_hi_a, y_hi_a + 1]
    ++ (if tr < deg_top + 1 ∧ deg_top + 1 ≤ y_hi_a then [deg_top + 1] else [])
  set cuts := sortDedupNat rawCuts
  have htr_in : tr ∈ rawCuts := by simp [rawCuts]
  have hyhi_in : y_hi_a ∈ rawCuts := by simp [rawCuts]
  have hyhi1_in : y_hi_a + 1 ∈ rawCuts := by simp [rawCuts]
  obtain ⟨ci, hci_lt, hylo_le, hy_lt_hi⟩ := sortDedupNat_covers rawCuts tr (y_hi_a + 1) y0 htr_in hyhi1_in hy_ge_tr (by omega)
  have hcut_nodiv := sortDedupNat_no_mem_between rawCuts ci hci_lt
  have hciok := List.all_eq_true.mp hjaok ci (List.mem_range.mpr hci_lt)
  set ylo := cuts.getD ci 0
  set yhi := cuts.getD (ci + 1) 0 - 1
  have hyhi_ge : y0 ≤ yhi := by dsimp only [yhi, cuts]; omega
  rw [if_neg (by omega : ¬ yhi < ylo)] at hciok
  have hsafe : a + yhi < n_max ∨ ylo = yhi := by
    by_cases hlt : yhi < y_hi_a
    · left; omega
    · right
      have hno := hcut_nodiv y_hi_a hyhi_in
      have hno1 := hcut_nodiv (y_hi_a + 1) hyhi1_in
      dsimp only [ylo, yhi, cuts] at hlt hno hno1 hylo_le hy_lt_hi ⊢; omega
  set ea := if deg_top < a ∧ deg_top + 1 ≤ ylo then deg_top else a
  set eb := if deg_top < a ∧ deg_top + 1 ≤ ylo then deg_top * (a - deg_top) else 0
  have heHr : bipEdgesIn R (H r) ≤ ea * y0 + eb := by
    dsimp only [ea, eb]
    by_cases hcond : deg_top < a ∧ deg_top + 1 ≤ ylo
    · rw [if_pos hcond, if_pos hcond]
      have hr_not_top : r ≠ K_lay := by
        intro heq; have : deg_top = a_cap := if_pos heq; omega
      have hr1_lt : r + 1 < ts.length := by omega
      have hdeg_top_eq : deg_top = ts.getD (r + 1) 0 - 1 := if_neg hr_not_top
      have hHr_degen : ∀ T : Finset (Fin a0 ⊕ Fin b0), T ⊆ H r → T.Nonempty → ∃ v ∈ T, (T.filter (R.Adj v)).card ≤ deg_top := by
        have hmt : maxCore R (H r) (ts.getD (r + 1) 0) = ∅ := by
          rw [maxCore_idem R K (by rw [hts_getD r hr_lt, hts_getD (r + 1) hr1_lt]; omega)]
          exact hHr_top hr1_lt
        have h0 := maxCore_empty_degen R (H r) (ts.getD (r + 1) 0) hmt
        intro T hT hTne; obtain ⟨v, hvT, hvd⟩ := h0 T hT hTne; exact ⟨v, hvT, by omega⟩
      have h1 := degen_edges_le R hbip (H r) hHr_degen (by omega)
      have hmul : deg_top * ((H r).card - deg_top) = deg_top * y0 + deg_top * (a - deg_top) := by
        rw [← Nat.mul_add]; congr 1; omega
      rw [← hmul]; exact h1
    · rw [if_neg hcond, if_neg hcond, Nat.add_zero]
      exact bipEdgesIn_le_sides R (H r)
  have hwA_bound : ∑ v ∈ (H r).filter (fun v => v.isLeft), w v ≤ wA := by
    refine le_min ?_ ?_
    · calc ∑ v ∈ (H r).filter (fun v => v.isLeft), w v
          ≤ ∑ _v ∈ (H r).filter (fun v => v.isLeft), W := Finset.sum_le_sum fun v _ => min_le_left _ _
        _ = W * a := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    · have h1 : ∑ v ∈ (H r).filter (fun v => v.isLeft), w v ≤ min W M0A_tr * a + exA_tr :=
        hsum_exc2 ((H r).filter (fun v => v.isLeft)) (tr - 1) (tr - 1)
          (Finset.Subset.trans (Finset.filter_subset _ _) (hH_sub_K r)) (by omega)
          (fun x hx y hy hxy => hS_f_side (H r) tr (tr - 1) (hH_sub_K r) (by omega) (by omega) le_rfl
            hHr_conn hHr_2conn (hH_deg r) true x (by simpa using hx) y (by simpa using hy) hxy)
      exact le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_right a (min_le_right W M0A_tr)) exA_tr)
  -- Peeling bound for `K \ H r` (with `B = 2` bad vertices per side)!
  have hpeel_bound :
      (K.card = (H r).card →
        1000 * bipEdgesIn R K + lam * ∑ v ∈ K, w v ≤
        1000 * bipEdgesIn R (H r) + lam * ∑ v ∈ H r, w v) ∧
      ((H r).card < K.card →
        1000 * bipEdgesIn R K + lam * ∑ v ∈ K, w v ≤
        1000 * bipEdgesIn R (H r) + lam * ∑ v ∈ H r, w v +
          mbY * (K.card - (H r).card) + extra_peel + lam * bad_tot) := by
    constructor
    · intro hcard_eq
      have hEq : H r = K := Finset.eq_of_subset_of_card_le (hH_sub_K r) (by omega)
      rw [hEq]
    · intro _hlt_card
      exact checkCase1R2_peel_bound (lam := lam) (W := W) (a_cap := a_cap) (mbA := mbA) (mbY := mbY)
        (badA := badA) (badY := badY) (ts := ts) (wsPairs := wsPairs)
        hm hd1 hd2 hdel3 (by omega) rfl hts_len hts_getD hr_lt rfl rfl rfl rfl
        hws_le0 hws_mono hws_char
        (foldl_max_ge _ _ bA0).1 (foldl_max_ge _ _ bY0).1
        (fun j hj => (foldl_max_ge (List.range r) (fun j => 1000 * (ts.getD (j + 1) 0 - 1) + lam * (wsPairs.getD j (W, W)).1) bA0).2 j (List.mem_range.mpr hj))
        (fun j hj => (foldl_max_ge (List.range r) (fun j => 1000 * (ts.getD (j + 1) 0 - 1) + lam * (wsPairs.getD j (W, W)).2) bY0).2 j (List.mem_range.mpr hj))
        rfl rfl R hbip K hK_conn hK_2conn hK_deg hKL_le w1 w2 hS_f_side hat_most_two hHj_props
  have hHr_w_split : ∑ v ∈ H r, w v = (∑ v ∈ (H r).filter (fun v => v.isLeft), w v) +
      (∑ v ∈ (H r).filter (fun v => v.isRight), w v) := by
    have hdisj : Disjoint ((H r).filter (fun v => v.isLeft)) ((H r).filter (fun v => v.isRight)) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have hv1 := (mem_filter.mp h1).2; have hv2 := (mem_filter.mp h2).2; cases v <;> simp at hv1 hv2
    have hu : (H r).filter (fun v => v.isLeft) ∪ (H r).filter (fun v => v.isRight) = H r := by
      ext v; simp only [mem_union, mem_filter]; cases v <;> simp
    rw [← Finset.sum_union hdisj, hu]
  have hclose : ∀ wya wyb,
      ∑ v ∈ (H r).filter (fun v => v.isRight), w v ≤ wya * y0 + wyb →
      checkLinearIv a ylo yhi ea eb wA wya wyb lam C P_acc R_c1 mbY extra_peel bad_tot n_max = true →
      False := by
    intro wya wyb hwY_le hlin
    obtain ⟨hEq, hLt⟩ := checkLinearIv_sound hlin hylo_le hyhi_ge (by omega) (by omega) hK_le_nmax hsafe
    have hvalH : 1000 * bipEdgesIn R (H r) + lam * ∑ v ∈ H r, w v ≤
        1000 * (ea * y0 + eb) + lam * (wA + wya * y0 + wyb) := by
      rw [hHr_w_split]
      have h1 : 1000 * bipEdgesIn R (H r) ≤ 1000 * (ea * y0 + eb) := Nat.mul_le_mul_left 1000 heHr
      have h2 : lam * ((∑ v ∈ (H r).filter (fun v => v.isLeft), w v) + ∑ v ∈ (H r).filter (fun v => v.isRight), w v) ≤
          lam * (wA + wya * y0 + wyb) := Nat.mul_le_mul_left lam (by omega)
      omega
    by_cases hcard : K.card = (H r).card
    · have h1 := hEq (by rw [hHr_card]; exact hcard)
      have h2 := hpeel_bound.1 hcard
      have hKeq : K.card = a + y0 := hcard.trans hHr_card.symm
      have hpot' : C * (a + y0 - 2) < 1000 * bipEdgesIn R K + lam * ∑ v ∈ K, w v + P_acc * (a + y0) + R_c1 := by
        have hp : C * (K.card - 2) < 1000 * bipEdgesIn R K + lam * ∑ v ∈ K, w v + P_acc * K.card + R_c1 := hpot
        rw [hKeq] at hp; exact hp
      exact lt_asymm hpot' (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right (le_trans h2 hvalH) _) _) h1)
    · have hcard_lt : (H r).card < K.card := Nat.lt_of_le_of_ne hK_ge_Hr (Ne.symm hcard)
      have h1 := hLt (by rw [hHr_card]; exact hcard_lt)
      have h2 := hpeel_bound.2 hcard_lt
      rw [← hHr_card] at h2
      have h3 : 1000 * bipEdgesIn R K + lam * ∑ v ∈ K, w v ≤
          1000 * (ea * y0 + eb) + lam * (wA + wya * y0 + wyb) + mbY * (K.card - (a + y0)) + extra_peel + lam * bad_tot :=
        le_trans h2 (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hvalH _) _) _)
      exact lt_asymm hpot (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right h3 _) _) h1)
  dsimp only at hciok
  obtain ⟨pc, hpc_mem, hpc_ok⟩ := List.any_eq_true.mp hciok
  rcases List.mem_cons.mp hpc_mem with hpc1 | hpc2
  · subst hpc1
    exact hclose W 0 (by
      calc ∑ v ∈ (H r).filter (fun v => v.isRight), w v
          ≤ ∑ _v ∈ (H r).filter (fun v => v.isRight), W := Finset.sum_le_sum fun v _ => min_le_left _ _
        _ = W * y0 + 0 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm, Nat.add_zero]) hpc_ok
  · rw [List.mem_singleton] at hpc2; subst hpc2
    have htr3 : 3 ≤ tr := by
      have h1 : delta1 ≤ t_auto := le_max_left _ _
      have h2 : t_auto ≤ tr := by rw [htr_eq]; exact Nat.le_add_right _ _
      exact le_trans hdel3 (le_trans h1 h2)
    have htr_sub1 : tr - 1 + 1 ≤ ((H r).filter (fun v => v.isRight)).card := by
      rw [Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 3) htr3)]; exact hy_ge_tr
    have h1 : ∑ v ∈ (H r).filter (fun v => v.isRight), w v ≤ min W M0Y_tr * y0 + exY_tr :=
      hsum_exc2 ((H r).filter (fun v => v.isRight)) (tr - 2) (tr - 1)
        (Finset.Subset.trans (Finset.filter_subset _ _) (hH_sub_K r)) htr_sub1
        (fun x hx y hy hxy => hS_f_side (H r) tr (tr - 2) (hH_sub_K r) htr3
          (Nat.le_sub_of_add_le htr3) (Nat.sub_le_sub_left (by decide : 1 ≤ 2) tr)
          hHr_conn hHr_2conn (hH_deg r) false x
          (mem_filter.mpr ⟨(mem_filter.mp hx).1, by have h := (mem_filter.mp hx).2; cases x <;> simp at h ⊢⟩)
          y (mem_filter.mpr ⟨(mem_filter.mp hy).1, by have h := (mem_filter.mp hy).2; cases y <;> simp at h ⊢⟩) hxy)
    exact hclose M0Y_tr exY_tr (le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_right y0 (min_le_right W M0Y_tr)) exY_tr)) hpc_ok

lemma checkCase1R2_sound_either {m d1 d2 lam C W W1 W2 P_acc R_c1 delta1 : ℕ}
    (hm : 10 ≤ m) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2) (hdel3 : 3 ≤ delta1)
    (hGHLM : BipGHLM)
    (R : SimpleGraph (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)))
    (hbip : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (K : Finset (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)))
    (hK_ne : K.Nonempty)
    (hK_conn : (R.induce (K : Set (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)))).Connected)
    (hK_2conn : ∀ x : (K : Set (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2))),
      ((R.induce (K : Set (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)))).induce {z | z ≠ x}).Connected)
    (hK_deg : ∀ v ∈ K, delta1 ≤ (K.filter (R.Adj v)).card)
    (hC1 : (K.filter (fun v => v.isLeft)).card ≤ m - 1 ∨ (K.filter (fun v => v.isRight)).card ≤ m - 1)
    (w1 w2 : Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2) → ℕ)
    (hW1_le : W1 ≤ dCSharp m d1) (hW2_le : W2 ≤ dCSharp m d2)
    (hw1_le : ∀ v ∈ K, w1 v ≤ W1) (hw2_le : ∀ v ∈ K, w2 v ≤ W2)
    (hF : ∀ k, ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
      (∃ ℓ : ℕ, ∀ j : ℕ, j < k →
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧ P.length ≤ 2 * m - 2) →
      w1 y ≤ (getF m d1 k false).getD (w1 x) 0 ∧ w2 y ≤ (getF m d2 k false).getD (w2 x) 0)
    (hpot : C * (K.card - 2) < 1000 * bipEdgesIn R K + lam * (∑ v ∈ K, min W (w1 v + w2 v)) + P_acc * K.card + R_c1)
    (hok : checkCase1R2 m d1 d2 lam C W W1 W2 P_acc R_c1 delta1 = true) :
    False := by
  have hKL_aR : (K.filter (fun v => v.isLeft)).card ≤ 2 * m - 1 - d1 - d2 := by
    calc (K.filter (fun v => v.isLeft)).card
        ≤ (Finset.univ.filter (fun v : Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2) => v.isLeft)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      _ = 2 * m - 1 - d1 - d2 := by
          conv_rhs => rw [← Fintype.card_fin (2 * m - 1 - d1 - d2), ← Finset.card_univ]
          refine Finset.card_bij (fun v hv => by cases v with | inl x => exact x | inr _ => simp at hv)
            (fun _ _ => Finset.mem_univ _)
            (fun v1 hv1 v2 hv2 h => by cases v1 <;> cases v2 <;> simp at hv1 hv2 h ⊢; exact h)
            (fun x _ => ⟨Sum.inl x, mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
  have hKR_bR : (K.filter (fun v => v.isRight)).card ≤ 2 * m - 2 - d1 - d2 := by
    calc (K.filter (fun v => v.isRight)).card
        ≤ (Finset.univ.filter (fun v : Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2) => v.isRight)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      _ = 2 * m - 2 - d1 - d2 := by
          conv_rhs => rw [← Fintype.card_fin (2 * m - 2 - d1 - d2), ← Finset.card_univ]
          refine Finset.card_bij (fun v hv => by cases v with | inl _ => simp at hv | inr y => exact y)
            (fun _ _ => Finset.mem_univ _)
            (fun v1 hv1 v2 hv2 h => by cases v1 <;> cases v2 <;> simp at hv1 hv2 h ⊢; exact h)
            (fun y _ => ⟨Sum.inr y, mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
  have hK_tot : K.card ≤ (2 * m - 1 - d1 - d2) + (2 * m - 2 - d1 - d2) := by
    have := Finset.card_le_univ K; simpa [Fintype.card_sum, Fintype.card_fin] using this
  rcases hC1 with hL | hR
  · exact checkCase1R2_sound hm hd1 hd2 hdel3 hGHLM R hbip K hK_ne hK_conn hK_2conn hK_deg
      (le_min hL hKL_aR) (by omega) hK_tot (by omega) w1 w2 hW1_le hW2_le hw1_le hw2_le hF hpot hok
  · let Ks := K.image Sum.swap
    have hKs_card : Ks.card = K.card := Finset.card_image_of_injective K swap_injective
    have hKsL : (Ks.filter (fun v => v.isLeft)).card = (K.filter (fun v => v.isRight)).card := by
      refine Finset.card_bij (fun v _ => v.swap) ?_ (fun _ _ _ _ h => swap_injective h) ?_
      · intro v hv; obtain ⟨hvK, hvL⟩ := mem_filter.mp hv; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hvK
        rw [swap_involution]; refine mem_filter.mpr ⟨hu, ?_⟩; cases u <;> simp at hvL ⊢
      · intro u hu; obtain ⟨huK, huR⟩ := mem_filter.mp hu
        refine ⟨u.swap, mem_filter.mpr ⟨Finset.mem_image_of_mem _ huK, ?_⟩, swap_involution u⟩; cases u <;> simp at huR ⊢
    have hKsR : (Ks.filter (fun v => v.isRight)).card = (K.filter (fun v => v.isLeft)).card := by
      refine Finset.card_bij (fun v _ => v.swap) ?_ (fun _ _ _ _ h => swap_injective h) ?_
      · intro v hv; obtain ⟨hvK, hvR⟩ := mem_filter.mp hv; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hvK
        rw [swap_involution]; refine mem_filter.mpr ⟨hu, ?_⟩; cases u <;> simp at hvR ⊢
      · intro u hu; obtain ⟨huK, huL⟩ := mem_filter.mp hu
        refine ⟨u.swap, mem_filter.mpr ⟨Finset.mem_image_of_mem _ huK, ?_⟩, swap_involution u⟩; cases u <;> simp at huL ⊢
    have hsum_sw : ∑ v ∈ Ks, min W (w1 v.swap + w2 v.swap) = ∑ v ∈ K, min W (w1 v + w2 v) := by
      rw [Finset.sum_image (fun _ _ _ _ h => swap_injective h)]
      exact Finset.sum_congr rfl fun v _ => by rw [swap_involution]
    refine checkCase1R2_sound hm hd1 hd2 hdel3 hGHLM (swapGraph R) (swapGraph_bip hbip) Ks
      (hK_ne.image _) (swapGraph_conn R K hK_conn) (swapGraph_two_conn R K hK_2conn)
      (fun v hv => by obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv; rw [swapGraph_deg, swap_involution]; exact hK_deg u hu)
      (by omega) (by omega) (by omega) (by omega)
      (fun v => w1 v.swap) (fun v => w2 v.swap) hW1_le hW2_le
      (fun v hv => by obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv; rw [swap_involution]; exact hw1_le u hu)
      (fun v hv => by obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv; rw [swap_involution]; exact hw2_le u hu)
      (fun k x hx y hy hxy ⟨ℓ, hp⟩ => by
        obtain ⟨ux, hux, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨uy, huy, rfl⟩ := Finset.mem_image.mp hy
        rw [swap_involution, swap_involution]
        refine hF k ux hux uy huy (fun h => hxy (congrArg Sum.swap h)) ⟨ℓ, fun j hj => ?_⟩
        obtain ⟨P, hPp, hPl, hge, hle⟩ := hp j hj
        obtain ⟨Q, hQp, hQl⟩ := (swapGraph_walk_iff R (ℓ + 2 * j)).mp ⟨P, hPp, hPl⟩
        exact ⟨Q.copy (swap_involution ux) (swap_involution uy), by simpa using hQp, by simpa using hQl,
          by simp only [SimpleGraph.Walk.length_copy, hQl]; omega,
          by simp only [SimpleGraph.Walk.length_copy, hQl]; omega⟩)
      (by rw [hKs_card, swapGraph_bipEdgesIn, hsum_sw]; exact hpot) hok

lemma checkC1ModeR2_sound {m d1 d2 lam C M_cur W1 W2 P_acc delta : ℕ} {mode : Option ℕ}
    (hm : 10 ≤ m) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2) (hdel3 : 3 ≤ delta)
    (hT2 : Top2CoreEngine) (hGHLM : BipGHLM)
    (R : SimpleGraph (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)))
    (hbip : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (K : Finset (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)))
    (hK4 : 4 ≤ K.card)
    (hK_conn : (R.induce (K : Set (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)))).Connected)
    (hK_2conn : ∀ x : (K : Set (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2))),
      ((R.induce (K : Set (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)))).induce {z | z ≠ x}).Connected)
    (hK_deg : ∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card)
    (hC1 : (K.filter (fun v => v.isLeft)).card ≤ m - 1 ∨ (K.filter (fun v => v.isRight)).card ≤ m - 1)
    (w1 w2 : Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2) → ℕ)
    (hW1_le : W1 ≤ dCSharp m d1) (hW2_le : W2 ≤ dCSharp m d2)
    (hw1_le : ∀ v ∈ K, w1 v ≤ W1) (hw2_le : ∀ v ∈ K, w2 v ≤ W2)
    (hC_pos : lam * M_cur + P_acc + 2000 < C)
    (hF : ∀ k, ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
      (∃ ℓ : ℕ, ∀ j : ℕ, j < k →
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧ P.length ≤ 2 * m - 2) →
      w1 y ≤ (getF m d1 k false).getD (w1 x) 0 ∧ w2 y ≤ (getF m d2 k false).getD (w2 x) 0)
    (hphi : phi2 K (fun v => C - lam * min M_cur (w1 v + w2 v) - P_acc) < 1000 * bipEdgesIn R K)
    (hok : checkC1ModeR2 m d1 d2 lam C M_cur W1 W2 P_acc delta mode = true) :
    False := by
  have hK_ne : K.Nonempty := Finset.card_pos.mp (by omega)
  let w : Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2) → ℕ := fun v => min M_cur (w1 v + w2 v)
  have hbound : ∀ v ∈ K, lam * w v + P_acc ≤ C := fun v _ => by
    dsimp only [w]; have := Nat.mul_le_mul_left lam (min_le_left M_cur (w1 v + w2 v)); omega
  cases mode with
  | none =>
    unfold checkC1ModeR2 at hok; simp only [Option.elim_none, Option.elim_some] at hok
    have hpot := phi2_core_lower R K w lam C P_acc (by omega) hbound hphi
    exact checkCase1R2_sound_either hm hd1 hd2 hdel3 hGHLM R hbip K hK_ne hK_conn hK_2conn hK_deg
      hC1 w1 w2 hW1_le hW2_le hw1_le hw2_le hF (by omega) hok
  | some M_new =>
    unfold checkC1ModeR2 at hok; simp only [Option.elim_some] at hok
    set f1 := getF m d1 (delta - 1) false
    set f2 := getF m d2 (delta - 1) false
    set m1 := m0OfF f1 W1; set m2 := m0OfF f2 W2
    have hcond1 : M_new = min M_cur (m1 + m2) ∧ M_new < M_cur ∧ 0 < delta := by
      by_contra h; rw [if_neg h] at hok; exact Bool.false_ne_true hok
    rw [if_pos hcond1] at hok
    obtain ⟨hM_eq, hM_lt, _⟩ := hcond1
    set ex := coupledSideExcessR2 M_cur M_new W1 W2 m1 m2 f1 f2
    set dp := (lam * ex + delta - 1) / delta
    set dc := (2 * dp + (2 * delta - 3)) / (2 * delta - 2)
    set C1 := C - dc; set P1 := P_acc + dp
    have hcond2 : dc < C ∧ lam * M_new + P1 + 2000 < C1 := by
      by_contra h; rw [if_neg h] at hok; exact Bool.false_ne_true hok
    rw [if_pos hcond2] at hok
    simp only [Option.elim_some] at hok
    obtain ⟨hdc_lt, hC1_pos⟩ := hcond2
    set d1c := (C1 - lam * M_new - P1) / 1000 + 1
    have hKL_ge : delta ≤ (K.filter (fun v => v.isLeft)).card := by
      obtain ⟨v0, hv0⟩ := hK_ne
      cases hv0' : v0 with
      | inr y0 =>
        have hsub : K.filter (R.Adj (Sum.inr y0)) ⊆ K.filter (fun v => v.isLeft) := by
          intro u hu; obtain ⟨huK, hadj⟩ := mem_filter.mp hu
          refine mem_filter.mpr ⟨huK, ?_⟩
          rcases hbip _ _ hadj with ⟨h1, _⟩ | ⟨_, h2⟩
          · simp at h1
          · exact h2
        exact le_trans (hK_deg (Sum.inr y0) (hv0' ▸ hv0)) (Finset.card_le_card hsub)
      | inl x0 =>
        have hne_n : (K.filter (R.Adj (Sum.inl x0))).Nonempty :=
          Finset.card_pos.mp (by have := hK_deg (Sum.inl x0) (hv0' ▸ hv0); omega)
        obtain ⟨y0, hy0⟩ := hne_n
        have hy0R : y0.isRight := by
          rcases hbip _ _ (mem_filter.mp hy0).2 with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · simp at h1
        have hsub : K.filter (R.Adj y0) ⊆ K.filter (fun v => v.isLeft) := by
          intro u hu; obtain ⟨huK, hadj⟩ := mem_filter.mp hu
          refine mem_filter.mpr ⟨huK, ?_⟩
          rcases hbip _ _ hadj with ⟨h1, _⟩ | ⟨_, h2⟩
          · cases y0 <;> simp at hy0R h1
          · exact h2
        exact le_trans (hK_deg y0 (mem_filter.mp hy0).1) (Finset.card_le_card hsub)
    have hKR_ge : delta ≤ (K.filter (fun v => v.isRight)).card := by
      obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < (K.filter (fun v => v.isLeft)).card)
      have hx0L := (mem_filter.mp hx0).2
      have hsub : K.filter (R.Adj x0) ⊆ K.filter (fun v => v.isRight) := by
        intro u hu; obtain ⟨huK, hadj⟩ := mem_filter.mp hu
        refine mem_filter.mpr ⟨huK, ?_⟩
        rcases hbip _ _ hadj with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · cases x0 <;> simp at hx0L h1
      exact le_trans (hK_deg x0 (mem_filter.mp hx0).1) (Finset.card_le_card hsub)
    have hK_split : (K.filter (fun v => v.isLeft)).card + (K.filter (fun v => v.isRight)).card = K.card := by
      have hdisj : Disjoint (K.filter (fun v => v.isLeft)) (K.filter (fun v => v.isRight)) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        have hv1 := (mem_filter.mp h1).2; have hv2 := (mem_filter.mp h2).2; cases v <;> simp at hv1 hv2
      have hu : K.filter (fun v => v.isLeft) ∪ K.filter (fun v => v.isRight) = K := by
        ext v; simp only [mem_union, mem_filter]; cases v <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hu]
    have hf_side : ∀ (side : Bool), ∀ x ∈ K.filter (fun v => v.isLeft = side),
        ∀ y ∈ K.filter (fun v => v.isLeft = side), x ≠ y →
          w1 y ≤ f1.getD (w1 x) 0 ∧ w2 y ≤ f2.getD (w2 x) 0 := by
      intro side x hx y hy hxy
      have hxK := (mem_filter.mp hx).1; have hxs := (mem_filter.mp hx).2
      have hyK := (mem_filter.mp hy).1; have hys := (mem_filter.mp hy).2
      obtain ⟨ℓ, hℓ2, hp⟩ := ghlm_same_side_in_H (by omega : 1 ≤ delta - 1) hGHLM R hbip K (by omega)
        ⟨hK_conn, hK_2conn⟩ (fun v hv => by have := hK_deg v hv; omega) x y hxK hyK hxy (hxs.trans hys.symm)
      refine hF (delta - 1) x hxK y hyK hxy ⟨ℓ, fun j hj => ?_⟩
      obtain ⟨P, hPp, hPl, hPsup⟩ := hp j hj
      have hPlen_le : P.length ≤ 2 * m - 2 := by
        rcases hC1 with hL | hR
        · have := walk_len_le_two_left_in_S R hbip K P hPp hPsup; omega
        · let hom : R →g swapGraph R := ⟨Sum.swap, fun h => by simp [swapGraph]; exact h⟩
          let Q := P.map hom
          have hQp : Q.IsPath := by
            rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
            exact hPp.support_nodup.map swap_injective
          have hQsup : ∀ z ∈ Q.support, z ∈ K.image Sum.swap := by
            intro z hz; rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
            obtain ⟨u, hu, rfl⟩ := hz; exact Finset.mem_image_of_mem _ (hPsup u hu)
          have h1 := walk_len_le_two_left_in_S (swapGraph R) (swapGraph_bip hbip) (K.image Sum.swap) Q hQp hQsup
          have hcard : ((K.image Sum.swap).filter (fun v => v.isLeft)).card = (K.filter (fun v => v.isRight)).card := by
            refine Finset.card_bij (fun v _ => v.swap) ?_ (fun _ _ _ _ h => swap_injective h) ?_
            · intro v hv; obtain ⟨hvK, hvL⟩ := mem_filter.mp hv; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hvK
              rw [swap_involution]; refine mem_filter.mpr ⟨hu, ?_⟩; cases u <;> simp at hvL ⊢
            · intro u hu; obtain ⟨huK, huR⟩ := mem_filter.mp hu
              refine ⟨u.swap, mem_filter.mpr ⟨Finset.mem_image_of_mem _ huK, ?_⟩, swap_involution u⟩; cases u <;> simp at huR ⊢
          have hQl : Q.length = P.length := SimpleGraph.Walk.length_map hom P
          omega
      exact ⟨P, hPp, hPl, by omega, hPlen_le⟩
    let w' : Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2) → ℕ := fun v => min M_new (w1 v + w2 v)
    have hside_ex : ∀ (side : Bool), ∑ v ∈ K.filter (fun v => v.isLeft = side), (w v - w' v) ≤ ex := fun side =>
      coupledSideExcessR2_sound hM_lt hM_eq rfl rfl (by dsimp [f1]; rw [getF_len]; omega)
        (by dsimp [f2]; rw [getF_len]; omega)
        (fun v hv => hw1_le v (mem_filter.mp hv).1) (fun v hv => hw2_le v (mem_filter.mp hv).1)
        (fun x hx y hy hxy => (hf_side side x hx y hy hxy).1)
        (fun x hx y hy hxy => (hf_side side x hx y hy hxy).2)
    have hdp_mul : lam * ex ≤ dp * delta := by
      have hdiv := Nat.div_add_mod (lam * ex + delta - 1) delta
      have hmod := Nat.mod_lt (lam * ex + delta - 1) (by omega : 0 < delta)
      have hsub : (lam * ex + delta - 1) + 1 = lam * ex + delta := by omega
      dsimp [dp]; nlinarith only [hdiv, hmod, hsub]
    have hdisch : lam * ∑ v ∈ K, (w v - w' v) ≤ dp * K.card := by
      have hdisj : Disjoint (K.filter (fun v => v.isLeft = true)) (K.filter (fun v => v.isLeft = false)) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        have hv1 := (mem_filter.mp h1).2; have hv2 := (mem_filter.mp h2).2
        rw [hv1] at hv2; exact Bool.noConfusion hv2
      have hu : K.filter (fun v => v.isLeft = true) ∪ K.filter (fun v => v.isLeft = false) = K := by
        ext v; simp only [mem_union, mem_filter]; cases v.isLeft <;> simp
      have hsum_split : ∑ v ∈ K, (w v - w' v) =
          (∑ v ∈ K.filter (fun v => v.isLeft = true), (w v - w' v)) +
          ∑ v ∈ K.filter (fun v => v.isLeft = false), (w v - w' v) := by
        rw [← Finset.sum_union hdisj, hu]
      rw [hsum_split, Nat.mul_add]
      have h1 : lam * ∑ v ∈ K.filter (fun v => v.isLeft = true), (w v - w' v) ≤ dp * (K.filter (fun v => v.isRight)).card :=
        le_trans (Nat.mul_le_mul_left lam (hside_ex true)) (le_trans hdp_mul (Nat.mul_le_mul_left dp hKR_ge))
      have h2 : lam * ∑ v ∈ K.filter (fun v => v.isLeft = false), (w v - w' v) ≤ dp * (K.filter (fun v => v.isLeft)).card :=
        le_trans (Nat.mul_le_mul_left lam (hside_ex false)) (le_trans hdp_mul (Nat.mul_le_mul_left dp hKL_ge))
      have hK_mul : dp * (K.filter (fun v => v.isRight)).card + dp * (K.filter (fun v => v.isLeft)).card = dp * K.card := by
        rw [← Nat.mul_add]; congr 1; omega
      omega
    have hdc_ge : 2 * dp ≤ dc * (K.card - 2) := by
      have hdiv := Nat.div_add_mod (2 * dp + (2 * delta - 3)) (2 * delta - 2)
      have hmod := Nat.mod_lt (2 * dp + (2 * delta - 3)) (by omega : 0 < 2 * delta - 2)
      have hsub : (2 * dp + (2 * delta - 3)) + 1 = 2 * dp + (2 * delta - 2) := by omega
      have h2d : 2 * delta - 2 ≤ K.card - 2 := by omega
      have h1 : 2 * dp ≤ dc * (2 * delta - 2) := by dsimp [dc]; nlinarith only [hdiv, hmod, hsub]
      exact le_trans h1 (Nat.mul_le_mul_left dc h2d)
    obtain ⟨K', hK'sub, hK'4, hK'c, hK'2, _, hK'phi, hK'deg⟩ :=
      phi2_discharge_subcore hT2 R hbip K (by omega) w w'
        (fun v _ => by dsimp [w, w']; omega) (fun v _ => min_le_left _ _)
        hdc_lt hC1_pos hbound hdisch hdc_ge hphi
    have hK'C1 : (K'.filter (fun v => v.isLeft)).card ≤ m - 1 ∨ (K'.filter (fun v => v.isRight)).card ≤ m - 1 := by
      rcases hC1 with hL | hR
      · exact Or.inl (le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hK'sub)) hL)
      · exact Or.inr (le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hK'sub)) hR)
    have hK'pot := phi2_core_lower R K' w' lam C1 P1 (by omega)
      (fun v _ => by dsimp only [w']; have := Nat.mul_le_mul_left lam (min_le_left M_new (w1 v + w2 v)); omega) hK'phi
    exact checkCase1R2_sound_either hm hd1 hd2 (by omega) hGHLM R hbip K'
      (Finset.card_pos.mp (by omega)) hK'c hK'2 hK'deg hK'C1 w1 w2 hW1_le hW2_le
      (fun v hv => hw1_le v (hK'sub hv)) (fun v hv => hw2_le v (hK'sub hv))
      (fun k x hx y hy hxy hp => hF k x (hK'sub hx) y (hK'sub hy) hxy hp)
      (by dsimp only [w'] at hK'pot; omega) hok

/-! === Part 4: Case II Discharging, Voss Termination, Box Verifiers, and `OMA.solution` -/

lemma cycle_of_path_and_common_nbr {a b : ℕ}
    (G : SimpleGraph (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    {z x y : Fin a ⊕ Fin b} (hxz : G.Adj x z) (hyz : G.Adj y z)
    (P : G.Walk x y) (hPp : P.IsPath) (hP2 : 2 ≤ P.length) (hz : z ∉ P.support) :
    ∃ k : ℕ, 2 * k = P.length + 2 ∧ cycleGraph (2 * k) ⊑ G := by
  -- Parity of `P.length`: since `x` and `y` are both adjacent to `z`, they are on the same side, so `P.length` is even!
  have hpar : ∀ {u v : Fin a ⊕ Fin b} (W : G.Walk u v), (W.length % 2 = 0) ↔ (u.isLeft = v.isLeft) := by
    intro u v W; induction W with
    | nil => simp
    | @cons u' v' w' hadj W' ih =>
      simp only [SimpleGraph.Walk.length_cons]
      have hflip : (W'.length + 1) % 2 = 0 ↔ ¬ (W'.length % 2 = 0) := by omega
      rw [hflip, ih]
      rcases hbip u' v' hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        cases u' <;> cases v' <;> cases w' <;> simp at h1 h2 ⊢
  have hsame : x.isLeft = y.isLeft := by
    have h1 := hbip x z hxz; have h2 := hbip y z hyz
    cases x <;> cases y <;> cases z <;> simp_all
  have heven : P.length % 2 = 0 := (hpar P).mpr hsame
  let k := P.length / 2 + 1
  have h2k : 2 * k = P.length + 2 := by dsimp [k]; omega
  refine ⟨k, h2k, ?_⟩
  letI : NeZero (2 * k) := ⟨by omega⟩
  have hslen : P.support.length = P.length + 1 := SimpleGraph.Walk.length_support P
  let f : Fin (2 * k) → Fin a ⊕ Fin b := fun i =>
    if hi : i.val ≤ P.length then P.support[i.val]'(by omega) else z
  have hfinj : Function.Injective f := by
    intro i j hij
    have hi := i.isLt; have hj := j.isLt
    dsimp only [f] at hij
    by_cases hi1 : i.val ≤ P.length <;> by_cases hj1 : j.val ≤ P.length
    · rw [dif_pos hi1, dif_pos hj1] at hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hPp.support_nodup).mp hij)
    · rw [dif_pos hi1, dif_neg hj1] at hij
      exfalso; apply hz; rw [← hij]; exact List.getElem_mem (by omega)
    · rw [dif_neg hi1, dif_pos hj1] at hij
      exfalso; apply hz; rw [hij]; exact List.getElem_mem (by omega)
    · exact Fin.ext (by omega)
  have hP0 : P.support[0]'(by omega) = x := by
    rw [← SimpleGraph.Walk.getVert_eq_support_getElem P (by omega)]; exact SimpleGraph.Walk.getVert_zero P
  have hPend : P.support[P.length]'(by omega) = y := by
    rw [← SimpleGraph.Walk.getVert_eq_support_getElem P (by omega)]; exact SimpleGraph.Walk.getVert_length P
  have hPadj : ∀ t (ht : t < P.length), G.Adj (P.support[t]'(by omega)) (P.support[t + 1]'(by omega)) := by
    intro t ht
    rw [← SimpleGraph.Walk.getVert_eq_support_getElem P (by omega),
        ← SimpleGraph.Walk.getVert_eq_support_getElem P (by omega)]
    exact P.adj_getVert_succ ht
  have hfadj : ∀ i : Fin (2 * k), G.Adj (f i) (f (i + 1)) := by
    intro i; have hi := i.isLt
    have hsucc : (i + 1).val = if i.val + 1 < 2 * k then i.val + 1 else 0 := by
      have hone : (1 : Fin (2 * k)).val = 1 := by change 1 % (2 * k) = 1; exact Nat.mod_eq_of_lt (by omega)
      rw [Fin.val_add, hone]
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · have heq : i.val + 1 = 2 * k := by omega
        rw [heq, Nat.mod_self]
    dsimp only [f]
    by_cases h1 : i.val < P.length
    · have hi1 : i.val ≤ P.length := by omega
      have h2 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
      rw [dif_pos hi1, dif_pos (by omega)]
      convert hPadj i.val h1 using 2
    · by_cases h2 : i.val = P.length
      · have hi1 : i.val ≤ P.length := by omega
        have hsucc_eq : (i + 1).val = P.length + 1 := by rw [hsucc, if_pos (by omega)]; omega
        rw [dif_pos hi1, dif_neg (by omega)]
        have hleft : P.support[i.val]'(by omega) = y := by convert hPend using 2
        rw [hleft]; exact hyz
      · have hi_last : i.val = P.length + 1 := by omega
        have hsucc_eq : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
        rw [dif_neg (by omega), dif_pos (by omega)]
        have hright : P.support[(i + 1).val]'(by omega) = x := by convert hP0 using 2
        rw [hright]; exact hxz.symm
  refine ⟨⟨⟨f, fun {u v} huv => ?_⟩, hfinj⟩⟩
  have hone : (1 : Fin (2 * k)).val = 1 := by change 1 % (2 * k) = 1; exact Nat.mod_eq_of_lt (by omega)
  rcases SimpleGraph.cycleGraph_adj'.mp huv with h1 | h2
  · have h1' : u - v = 1 := Fin.ext (by rw [h1, hone])
    have : u = v + 1 := eq_add_of_sub_eq' h1'
    rw [this]; exact (hfadj v).symm
  · have h2' : v - u = 1 := Fin.ext (by rw [h2, hone])
    have : v = u + 1 := eq_add_of_sub_eq' h2'
    rw [this]; exact hfadj u

lemma ghlm_common_nbr_in_K {a b m delta : ℕ}
    (hm : 5 ≤ m) (hdel3 : 3 ≤ delta)
    (hGHLM : BipGHLM)
    (G : SimpleGraph (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hnoC : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G))
    (K : Finset (Fin a ⊕ Fin b)) (hK4 : 4 ≤ K.card)
    (hK2 : ∀ x : (K : Set (Fin a ⊕ Fin b)), ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}).Connected)
    (hK3 : ∀ x y : (K : Set (Fin a ⊕ Fin b)), x ≠ y →
      ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x ∧ z ≠ y}).Connected)
    (hKdeg : ∀ v ∈ K, delta ≤ (K.filter (G.Adj v)).card)
    {z : Fin a ⊕ Fin b} (hz : z ∈ K)
    {x y : Fin a ⊕ Fin b} (hx : x ∈ K.filter (G.Adj z)) (hy : y ∈ K.filter (G.Adj z)) (hxy : x ≠ y) :
    ∃ ℓ : ℕ, ∀ j : ℕ, j < delta - 2 →
      ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧ P.length ≤ 2 * m - 2 := by
  let K' := K.erase z
  have hK'3 : 3 ≤ K'.card := by rw [Finset.card_erase_of_mem hz]; omega
  let zK : (K : Set (Fin a ⊕ Fin b)) := ⟨z, Finset.mem_coe.mpr hz⟩
  let iso : (G.induce (K : Set (Fin a ⊕ Fin b))).induce {u | u ≠ zK} ≃g G.induce (K' : Set (Fin a ⊕ Fin b)) :=
    { toFun := fun u => ⟨u.1.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr
        ⟨fun h => u.2 (Subtype.ext h), Finset.mem_coe.mp u.1.2⟩)⟩
      invFun := fun u => ⟨⟨u.1, Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp u.2))⟩,
        fun h => (Finset.ne_of_mem_erase (Finset.mem_coe.mp u.2)) (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := by intro _ _; rfl }
  have hK'c : (G.induce (K' : Set (Fin a ⊕ Fin b))).Connected := iso.connected_iff.mp (hK2 zK)
  have hK'2 : ∀ u : (K' : Set (Fin a ⊕ Fin b)), ((G.induce (K' : Set (Fin a ⊕ Fin b))).induce {w | w ≠ u}).Connected := by
    intro u
    let uK : (K : Set (Fin a ⊕ Fin b)) := ⟨u.1, Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp u.2))⟩
    have hzu : zK ≠ uK := fun h => (Finset.ne_of_mem_erase (Finset.mem_coe.mp u.2)) (congrArg Subtype.val h).symm
    let iso2 : (G.induce (K : Set (Fin a ⊕ Fin b))).induce {w | w ≠ zK ∧ w ≠ uK} ≃g
        (G.induce (K' : Set (Fin a ⊕ Fin b))).induce {w | w ≠ u} :=
      { toFun := fun w => ⟨⟨w.1.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr
            ⟨fun h => w.2.1 (Subtype.ext h), Finset.mem_coe.mp w.1.2⟩)⟩,
          fun h => w.2.2 (Subtype.ext (congrArg (fun x : (K' : Set (Fin a ⊕ Fin b)) => x.1) h))⟩
        invFun := fun w => ⟨⟨w.1.1, Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp w.1.2))⟩,
          ⟨fun h => (Finset.ne_of_mem_erase (Finset.mem_coe.mp w.1.2)) (congrArg (fun x : (K : Set (Fin a ⊕ Fin b)) => x.1) h),
           fun h => w.2 (Subtype.ext (congrArg (fun x : (K : Set (Fin a ⊕ Fin b)) => x.1) h))⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := by intro _ _; rfl }
    exact iso2.connected_iff.mp (hK3 zK uK hzu)
  have hK'deg : ∀ v ∈ K', delta - 1 ≤ (K'.filter (G.Adj v)).card := by
    intro v hv
    have hvK := Finset.mem_of_mem_erase hv
    have hsub : K.filter (G.Adj v) ⊆ insert z (K'.filter (G.Adj v)) := by
      intro w hw; obtain ⟨hwK, hadj⟩ := mem_filter.mp hw
      by_cases hwz : w = z
      · exact Finset.mem_insert.mpr (Or.inl hwz)
      · exact Finset.mem_insert.mpr (Or.inr (mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwz, hwK⟩, hadj⟩))
    have h1 := hKdeg v hvK
    have h2 := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
    omega
  have hxK' : x ∈ K' := Finset.mem_erase.mpr ⟨(mem_filter.mp hx).2.ne.symm, (mem_filter.mp hx).1⟩
  have hyK' : y ∈ K' := Finset.mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm, (mem_filter.mp hy).1⟩
  have hsame : x.isLeft = y.isLeft := by
    have h1 := hbip z x (mem_filter.mp hx).2
    have h2 := hbip z y (mem_filter.mp hy).2
    cases x <;> cases y <;> cases z <;> simp at h1 h2 ⊢
  obtain ⟨ℓ, hℓ2, hp⟩ := ghlm_same_side_in_H (by omega : 1 ≤ delta - 2) hGHLM G hbip K' hK'3 ⟨hK'c, hK'2⟩
    (fun v hv => by have := hK'deg v hv; omega) x y hxK' hyK' hxy hsame
  refine ⟨ℓ, fun j hj => ?_⟩
  obtain ⟨P, hPp, hPl, hPsup⟩ := hp j hj
  have hznot : z ∉ P.support := fun hmem => (Finset.notMem_erase z K) (hPsup z hmem)
  have hPlen_le : P.length ≤ 2 * m - 2 := by
    by_contra hgt
    obtain ⟨k, h2k, hcyc⟩ := cycle_of_path_and_common_nbr G hbip (mem_filter.mp hx).2.symm (mem_filter.mp hy).2.symm P hPp (by omega) hznot
    exact hnoC k (by omega) hcyc
  exact ⟨P, hPp, hPl, by omega, hPlen_le⟩

lemma double_count_discharge {a b delta ex lam dp : ℕ}
    (hdel_pos : 0 < delta)
    (G : SimpleGraph (Fin a ⊕ Fin b))
    (K : Finset (Fin a ⊕ Fin b))
    (hdeg : ∀ v ∈ K, delta ≤ (K.filter (G.Adj v)).card)
    (w w' : Fin a ⊕ Fin b → ℕ)
    (hlocal : ∀ z ∈ K, ∑ v ∈ K.filter (G.Adj z), (w v - w' v) ≤ ex)
    (hdp : lam * ex ≤ dp * delta) :
    lam * (∑ v ∈ K, (w v - w' v)) ≤ dp * K.card := by
  have hdc : delta * (∑ v ∈ K, (w v - w' v)) ≤ K.card * ex := by
    calc delta * (∑ v ∈ K, (w v - w' v))
        = ∑ v ∈ K, delta * (w v - w' v) := Finset.mul_sum ..
      _ ≤ ∑ v ∈ K, (K.filter (G.Adj v)).card * (w v - w' v) :=
          Finset.sum_le_sum fun v hv => Nat.mul_le_mul_right _ (hdeg v hv)
      _ = ∑ v ∈ K, ∑ _z ∈ K.filter (G.Adj v), (w v - w' v) := by
          refine Finset.sum_congr rfl fun v _ => by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ v ∈ K, ∑ z ∈ K, if G.Adj v z then (w v - w' v) else 0 := by
          refine Finset.sum_congr rfl fun v _ => by rw [Finset.sum_filter]
      _ = ∑ z ∈ K, ∑ v ∈ K, if G.Adj v z then (w v - w' v) else 0 := Finset.sum_comm
      _ = ∑ z ∈ K, ∑ v ∈ K.filter (G.Adj z), (w v - w' v) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun v _ => by simp [G.adj_comm]
      _ ≤ ∑ _z ∈ K, ex := Finset.sum_le_sum fun z hz => hlocal z hz
      _ = K.card * ex := by rw [Finset.sum_const, smul_eq_mul]
  have h1 : delta * (lam * (∑ v ∈ K, (w v - w' v))) ≤ delta * (dp * K.card) := by
    calc delta * (lam * (∑ v ∈ K, (w v - w' v)))
        = lam * (delta * (∑ v ∈ K, (w v - w' v))) := by ring
      _ ≤ lam * (K.card * ex) := Nat.mul_le_mul_left lam hdc
      _ = K.card * (lam * ex) := by ring
      _ ≤ K.card * (dp * delta) := Nat.mul_le_mul_left K.card hdp
      _ = delta * (dp * K.card) := by ring
  exact Nat.le_of_mul_le_mul_left h1 hdel_pos

lemma voss_contra_of_two_conn {a b m : ℕ}
    (hm : 5 ≤ m) (hJVZ : JacksonVZ)
    (G : SimpleGraph (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hnoC : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G))
    (K : Finset (Fin a ⊕ Fin b))
    (hK_conn : (G.induce (K : Set (Fin a ⊕ Fin b))).Connected)
    (hK_2conn : ∀ x : (K : Set (Fin a ⊕ Fin b)),
      ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}).Connected)
    (hKL : m ≤ (K.filter (fun v => v.isLeft)).card)
    (hKR : m ≤ (K.filter (fun v => v.isRight)).card)
    (hdeg : ∀ v ∈ K, (m + 3) / 2 ≤ (K.filter (G.Adj v)).card) :
    False := by
  let KL := K.filter (fun v => v.isLeft)
  let KR := K.filter (fun v => v.isRight)
  set aK := KL.card
  set bK := KR.card
  let eL : Fin aK ≃ {v : Fin a ⊕ Fin b // v ∈ KL} := (Fintype.equivFinOfCardEq (by simp [aK])).symm
  let eR : Fin bK ≃ {v : Fin a ⊕ Fin b // v ∈ KR} := (Fintype.equivFinOfCardEq (by simp [bK])).symm
  let emb : Fin aK ⊕ Fin bK → Fin a ⊕ Fin b := fun s =>
    match s with | Sum.inl x => (eL x).1 | Sum.inr y => (eR y).1
  have hemb_inj : Function.Injective emb := by
    intro s1 s2 heq
    cases s1 with
    | inl x1 =>
      cases s2 with
      | inl x2 => exact congrArg Sum.inl (eL.injective (Subtype.ext heq))
      | inr y2 =>
        have h1 := (mem_filter.mp (eL x1).2).2; have h2 := (mem_filter.mp (eR y2).2).2
        dsimp only [emb] at heq; rw [heq] at h1
        rcases hv : (eR y2).1 with i | j <;> rw [hv] at h1 h2 <;> simp at h1 h2
    | inr y1 =>
      cases s2 with
      | inl x2 =>
        have h1 := (mem_filter.mp (eR y1).2).2; have h2 := (mem_filter.mp (eL x2).2).2
        dsimp only [emb] at heq; rw [heq] at h1
        rcases hv : (eL x2).1 with i | j <;> rw [hv] at h1 h2 <;> simp at h1 h2
      | inr y2 => exact congrArg Sum.inr (eR.injective (Subtype.ext heq))
  let GK : SimpleGraph (Fin aK ⊕ Fin bK) :=
    { Adj := fun s1 s2 => G.Adj (emb s1) (emb s2)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  have hGK_bip : ∀ s1 s2, GK.Adj s1 s2 → (s1.isLeft ∧ s2.isRight) ∨ (s1.isRight ∧ s2.isLeft) := by
    intro s1 s2 h; have hb := hbip _ _ h
    cases s1 with
    | inl x1 =>
      have h1 := (mem_filter.mp (eL x1).2).2
      cases s2 with
      | inl x2 =>
        have h2 := (mem_filter.mp (eL x2).2).2; dsimp [emb] at hb
        rcases hv1 : (eL x1).1 with i1 | j1 <;> rcases hv2 : (eL x2).1 with i2 | j2 <;>
          (rw [hv1] at h1 hb; rw [hv2] at h2 hb; simp at h1 h2 hb)
      | inr _ => exact Or.inl ⟨rfl, rfl⟩
    | inr y1 =>
      have h1 := (mem_filter.mp (eR y1).2).2
      cases s2 with
      | inl _ => exact Or.inr ⟨rfl, rfl⟩
      | inr y2 =>
        have h2 := (mem_filter.mp (eR y2).2).2; dsimp [emb] at hb
        rcases hv1 : (eR y1).1 with i1 | j1 <;> rcases hv2 : (eR y2).1 with i2 | j2 <;>
          (rw [hv1] at h1 hb; rw [hv2] at h2 hb; simp at h1 h2 hb)
  have hemb_mem : ∀ s, emb s ∈ K := fun s => by
    cases s with | inl x => exact (mem_filter.mp (eL x).2).1 | inr y => exact (mem_filter.mp (eR y).2).1
  have hemb_surj : ∀ v ∈ K, ∃ s, emb s = v := fun v hv => by
    cases hv' : v with
    | inl x => exact ⟨Sum.inl (eL.symm ⟨Sum.inl x, mem_filter.mpr ⟨hv' ▸ hv, rfl⟩⟩), by simp [emb]⟩
    | inr y => exact ⟨Sum.inr (eR.symm ⟨Sum.inr y, mem_filter.mpr ⟨hv' ▸ hv, rfl⟩⟩), by simp [emb]⟩
  let iso : GK ≃g G.induce (K : Set (Fin a ⊕ Fin b)) :=
    { toFun := fun s => ⟨emb s, Finset.mem_coe.mpr (hemb_mem s)⟩
      invFun := fun v => Classical.choose (hemb_surj v.1 (Finset.mem_coe.mp v.2))
      left_inv := fun s => hemb_inj (Classical.choose_spec (hemb_surj (emb s) (hemb_mem s)))
      right_inv := fun v => Subtype.ext (Classical.choose_spec (hemb_surj v.1 (Finset.mem_coe.mp v.2)))
      map_rel_iff' := by intro _ _; rfl }
  have hGK_c : GK.Connected := iso.connected_iff.mpr hK_conn
  have hGK_2c : ∀ v : Fin aK ⊕ Fin bK, (GK.induce {w | w ≠ v}).Connected := by
    intro v
    let iso1 : GK.induce {w | w ≠ v} ≃g (G.induce (K : Set (Fin a ⊕ Fin b))).induce {w | w ≠ iso v} :=
      { toFun := fun w => ⟨iso w.1, fun h => w.2 (iso.injective h)⟩
        invFun := fun w => ⟨iso.symm w.1, fun h => w.2 (iso.symm.injective (h.trans (iso.symm_apply_apply v).symm))⟩
        left_inv := fun w => Subtype.ext (iso.symm_apply_apply w.1)
        right_inv := fun w => Subtype.ext (iso.apply_symm_apply w.1)
        map_rel_iff' := by intro _ _; exact iso.map_rel_iff }
    exact iso1.connected_iff.mpr (hK_2conn (iso v))
  have hdegL : ∀ x : Fin aK, (m + 3) / 2 ≤ (Finset.univ.filter fun y : Fin bK => GK.Adj (Sum.inl x) (Sum.inr y)).card := by
    intro x
    have hxK := (mem_filter.mp (eL x).2).1
    have hxL := (mem_filter.mp (eL x).2).2
    have hcard : (K.filter (G.Adj (eL x).1)).card =
        (Finset.univ.filter fun y : Fin bK => GK.Adj (Sum.inl x) (Sum.inr y)).card := by
      refine Finset.card_bij (fun w hw => eR.symm ⟨w, mem_filter.mpr ⟨(mem_filter.mp hw).1, ?_⟩⟩) ?_ ?_ ?_
      · rcases hbip _ _ (mem_filter.mp hw).2 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · rcases hv : (eL x).1 with i | j <;> rw [hv] at hxL h1 <;> simp at hxL h1
      · intro w hw; simp only [mem_filter, mem_univ, true_and, GK, emb, Equiv.apply_symm_apply]
        exact (mem_filter.mp hw).2
      · intro w1 _ w2 _ heq; exact congrArg Subtype.val (eR.symm.injective heq)
      · intro y hy; exact ⟨(eR y).1, mem_filter.mpr ⟨(mem_filter.mp (eR y).2).1, (mem_filter.mp hy).2⟩, by simp⟩
    rw [← hcard]; exact hdeg _ hxK
  have hdegR : ∀ y : Fin bK, (m + 3) / 2 ≤ (Finset.univ.filter fun x : Fin aK => GK.Adj (Sum.inl x) (Sum.inr y)).card := by
    intro y
    have hyK := (mem_filter.mp (eR y).2).1
    have hyR := (mem_filter.mp (eR y).2).2
    have hcard : (K.filter (G.Adj (eR y).1)).card =
        (Finset.univ.filter fun x : Fin aK => GK.Adj (Sum.inl x) (Sum.inr y)).card := by
      refine Finset.card_bij (fun w hw => eL.symm ⟨w, mem_filter.mpr ⟨(mem_filter.mp hw).1, ?_⟩⟩) ?_ ?_ ?_
      · rcases hbip _ _ (mem_filter.mp hw).2 with ⟨h1, _⟩ | ⟨_, h2⟩
        · rcases hv : (eR y).1 with i | j <;> rw [hv] at hyR h1 <;> simp at hyR h1
        · exact h2
      · intro w hw; simp only [mem_filter, mem_univ, true_and, GK, emb, Equiv.apply_symm_apply]
        exact (mem_filter.mp hw).2.symm
      · intro w1 _ w2 _ heq; exact congrArg Subtype.val (eL.symm.injective heq)
      · intro x hx; exact ⟨(eL x).1, mem_filter.mpr ⟨(mem_filter.mp (eL x).2).1, (mem_filter.mp hx).2.symm⟩, by simp⟩
    rw [← hcard]; exact hdeg _ hyK
  obtain ⟨k, hkm, ⟨cyc⟩⟩ := hJVZ.2 m aK bK hm hKL hKR GK hGK_bip ⟨hGK_c, hGK_2c⟩ hdegL hdegR
  exact hnoC k hkm ⟨⟨⟨fun i => emb (cyc i), fun h => cyc.toHom.map_rel h⟩, fun i j h => cyc.injective (hemb_inj h)⟩⟩


lemma verifyR2Steps_sound {m d1 d2 lam W1 W2 : ℕ}
    (hm : 10 ≤ m) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2)
    (hT2 : Top2CoreEngine) (hGHLM : BipGHLM) (hJVZ : JacksonVZ)
    (R : SimpleGraph (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)))
    (hbip : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hnoC : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (w1 w2 : Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2) → ℕ)
    (hW1_le : W1 ≤ dCSharp m d1) (hW2_le : W2 ≤ dCSharp m d2)
    (hw1_le : ∀ v, w1 v ≤ W1) (hw2_le : ∀ v, w2 v ≤ W2)
    (hF : ∀ k, ∀ x y, x ≠ y →
      (∃ ℓ : ℕ, ∀ j : ℕ, j < k →
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧ P.length ≤ 2 * m - 2) →
      w1 y ≤ (getF m d1 k false).getD (w1 x) 0 ∧ w2 y ≤ (getF m d2 k false).getD (w2 x) 0)
    (hFt : ∀ k, ∀ x y z, x ≠ y → R.Adj x z → R.Adj y z →
      (∃ ℓ : ℕ, ∀ j : ℕ, j < k →
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧ P.length ≤ 2 * m - 2) →
      w1 y ≤ (getF m d1 k true).getD (w1 x) 0 ∧ w2 y ≤ (getF m d2 k true).getD (w2 x) 0)
    (steps : List (Option ℕ × ℕ)) (term : Option (Option ℕ)) :
    ∀ (C M_cur P_acc : ℕ) (K : Finset (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2))),
      4 ≤ K.card →
      (R.induce (K : Set (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)))).Connected →
      (∀ x : (K : Set (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2))),
        ((R.induce (K : Set (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)))).induce {z | z ≠ x}).Connected) →
      (∀ x y : (K : Set (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2))), x ≠ y →
        ((R.induce (K : Set (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)))).induce {z | z ≠ x ∧ z ≠ y}).Connected) →
      (∀ v ∈ K, (C - lam * M_cur - P_acc) / 1000 + 1 ≤ (K.filter (R.Adj v)).card) →
      phi2 K (fun v => C - lam * min M_cur (w1 v + w2 v) - P_acc) < 1000 * bipEdgesIn R K →
      verifyR2Steps m d1 d2 lam W1 W2 C M_cur P_acc steps term = true →
      False := by
  induction steps with
  | nil =>
    intro C M_cur P_acc K hK4 hKc hK2 _ hKdeg hphi hok
    unfold verifyR2Steps at hok; simp only [List.foldr_nil] at hok
    have hC_pos : lam * M_cur + P_acc + 2000 < C := by
      by_contra h; rw [if_pos (by omega)] at hok; exact Bool.false_ne_true hok
    rw [if_neg (by omega : ¬ C ≤ lam * M_cur + P_acc + 2000)] at hok
    set delta := (C - lam * M_cur - P_acc) / 1000 + 1
    have hdel3 : 3 ≤ delta := by dsimp [delta]; omega
    cases term with
    | none =>
      simp only [Option.elim_none] at hok
      have hdm : m ≤ delta := of_decide_eq_true hok
      have hK_ne : K.Nonempty := Finset.card_pos.mp (by omega)
      have hKL : m ≤ (K.filter (fun v => v.isLeft)).card := by
        obtain ⟨v0, hv0⟩ := hK_ne
        cases hv0' : v0 with
        | inr y0 =>
          have hsub : K.filter (R.Adj (Sum.inr y0)) ⊆ K.filter (fun v => v.isLeft) := by
            intro u hu; obtain ⟨huK, hadj⟩ := mem_filter.mp hu
            refine mem_filter.mpr ⟨huK, ?_⟩
            rcases hbip _ _ hadj with ⟨h1, _⟩ | ⟨_, h2⟩
            · simp at h1
            · exact h2
          exact le_trans hdm (le_trans (hKdeg (Sum.inr y0) (hv0' ▸ hv0)) (Finset.card_le_card hsub))
        | inl x0 =>
          obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by have := hKdeg (Sum.inl x0) (hv0' ▸ hv0); omega : 0 < (K.filter (R.Adj (Sum.inl x0))).card)
          have hy0R : y0.isRight := by
            rcases hbip _ _ (mem_filter.mp hy0).2 with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact h2
            · simp at h1
          have hsub : K.filter (R.Adj y0) ⊆ K.filter (fun v => v.isLeft) := by
            intro u hu; obtain ⟨huK, hadj⟩ := mem_filter.mp hu
            refine mem_filter.mpr ⟨huK, ?_⟩
            rcases hbip _ _ hadj with ⟨h1, _⟩ | ⟨_, h2⟩
            · cases y0 <;> simp at hy0R h1
            · exact h2
          exact le_trans hdm (le_trans (hKdeg y0 (mem_filter.mp hy0).1) (Finset.card_le_card hsub))
      have hKR : m ≤ (K.filter (fun v => v.isRight)).card := by
        obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < (K.filter (fun v => v.isLeft)).card)
        have hx0L := (mem_filter.mp hx0).2
        have hsub : K.filter (R.Adj x0) ⊆ K.filter (fun v => v.isRight) := by
          intro u hu; obtain ⟨huK, hadj⟩ := mem_filter.mp hu
          refine mem_filter.mpr ⟨huK, ?_⟩
          rcases hbip _ _ hadj with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · cases x0 <;> simp at hx0L h1
        exact le_trans hdm (le_trans (hKdeg x0 (mem_filter.mp hx0).1) (Finset.card_le_card hsub))
      exact voss_contra_of_two_conn (by omega) hJVZ R hbip hnoC K hKc hK2 hKL hKR
        (fun v hv => le_trans (by omega) (hKdeg v hv))
    | some c1m =>
      simp only [Option.elim_some, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨hvoss, hc1ok⟩ := hok
      by_cases hC1 : (K.filter (fun v => v.isLeft)).card ≤ m - 1 ∨ (K.filter (fun v => v.isRight)).card ≤ m - 1
      · exact checkC1ModeR2_sound hm hd1 hd2 hdel3 hT2 hGHLM R hbip K hK4 hKc hK2 hKdeg hC1
          w1 w2 hW1_le hW2_le (fun v _ => hw1_le v) (fun v _ => hw2_le v) hC_pos
          (fun k x _ y _ hxy hp => hF k x y hxy hp) hphi hc1ok
      · push Not at hC1
        exact voss_contra_of_two_conn (by omega) hJVZ R hbip hnoC K hKc hK2 (by omega) (by omega)
          (fun v hv => le_trans hvoss (hKdeg v hv))
  | cons hd_step rest ih =>
    rcases hd_step with ⟨c1m, M_new⟩
    intro C M_cur P_acc K hK4 hKc hK2 hK3 hKdeg hphi hok
    unfold verifyR2Steps at hok; simp only [List.foldr_cons] at hok
    have hC_pos : lam * M_cur + P_acc + 2000 < C := by
      by_contra h; rw [if_pos (by omega)] at hok; exact Bool.false_ne_true hok
    rw [if_neg (by omega : ¬ C ≤ lam * M_cur + P_acc + 2000)] at hok
    set delta := (C - lam * M_cur - P_acc) / 1000 + 1
    have hdel3 : 3 ≤ delta := by
      by_contra h; rw [if_pos (by omega)] at hok; exact Bool.false_ne_true hok
    rw [if_neg (by omega : ¬ delta < 3)] at hok
    have hc1ok : checkC1ModeR2 m d1 d2 lam C M_cur W1 W2 P_acc delta c1m = true := by
      by_contra h
      have hf : checkC1ModeR2 m d1 d2 lam C M_cur W1 W2 P_acc delta c1m = false := Bool.eq_false_iff.mpr h
      rw [if_pos (by simp [hf])] at hok; exact Bool.false_ne_true hok
    rw [if_neg (by simp [hc1ok])] at hok
    by_cases hC1 : (K.filter (fun v => v.isLeft)).card ≤ m - 1 ∨ (K.filter (fun v => v.isRight)).card ≤ m - 1
    · exact checkC1ModeR2_sound hm hd1 hd2 hdel3 hT2 hGHLM R hbip K hK4 hKc hK2 hKdeg hC1
        w1 w2 hW1_le hW2_le (fun v _ => hw1_le v) (fun v _ => hw2_le v) hC_pos
        (fun k x _ y _ hxy hp => hF k x y hxy hp) hphi hc1ok
    push Not at hC1
    have hK_ge_2m : 2 * m ≤ K.card := by
      have hdisj : Disjoint (K.filter (fun v => v.isLeft)) (K.filter (fun v => v.isRight)) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        have hv1 := (mem_filter.mp h1).2; have hv2 := (mem_filter.mp h2).2; cases v <;> simp at hv1 hv2
      have hu : K.filter (fun v => v.isLeft) ∪ K.filter (fun v => v.isRight) = K := by
        ext v; simp only [mem_union, mem_filter]; cases v <;> simp
      have hcard : (K.filter (fun v => v.isLeft)).card + (K.filter (fun v => v.isRight)).card = K.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hu]
      omega
    set f1 := getF m d1 (delta - 2) true
    set f2 := getF m d2 (delta - 2) true
    set m1 := m0OfF f1 W1; set m2 := m0OfF f2 W2
    have hcond1 : M_new = min M_cur (m1 + m2) ∧ M_new < M_cur := by
      by_contra h; rw [if_neg h] at hok; exact Bool.false_ne_true hok
    rw [if_pos hcond1] at hok
    obtain ⟨hM_eq, hM_lt⟩ := hcond1
    set ex := coupledSideExcessR2 M_cur M_new W1 W2 m1 m2 f1 f2
    set dp := (lam * ex + delta - 1) / delta
    set dc := (2 * dp + (2 * m - 3)) / (2 * m - 2)
    have hcond2 : lam * M_new + dp < lam * M_cur ∧ dc < C := by
      by_contra h; rw [if_neg h] at hok; exact Bool.false_ne_true hok
    rw [if_pos hcond2] at hok
    obtain ⟨_, hdc_lt⟩ := hcond2
    let w : Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2) → ℕ := fun v => min M_cur (w1 v + w2 v)
    let w' : Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2) → ℕ := fun v => min M_new (w1 v + w2 v)
    have hlocal : ∀ z ∈ K, ∑ v ∈ K.filter (R.Adj z), (w v - w' v) ≤ ex := fun z hz =>
      coupledSideExcessR2_sound hM_lt hM_eq rfl rfl (by dsimp [f1]; rw [getF_len]; omega)
        (by dsimp [f2]; rw [getF_len]; omega) (fun v _ => hw1_le v) (fun v _ => hw2_le v)
        (fun x hx y hy hxy => (hFt (delta - 2) x y z hxy (mem_filter.mp hx).2.symm (mem_filter.mp hy).2.symm
          (ghlm_common_nbr_in_K (by omega) hdel3 hGHLM R hbip hnoC K hK4 hK2 hK3 hKdeg hz hx hy hxy)).1)
        (fun x hx y hy hxy => (hFt (delta - 2) x y z hxy (mem_filter.mp hx).2.symm (mem_filter.mp hy).2.symm
          (ghlm_common_nbr_in_K (by omega) hdel3 hGHLM R hbip hnoC K hK4 hK2 hK3 hKdeg hz hx hy hxy)).2)
    have hdp_mul : lam * ex ≤ dp * delta := by
      have hdiv := Nat.div_add_mod (lam * ex + delta - 1) delta
      have hmod := Nat.mod_lt (lam * ex + delta - 1) (by omega : 0 < delta)
      have hsub : (lam * ex + delta - 1) + 1 = lam * ex + delta := by omega
      dsimp [dp]; nlinarith only [hdiv, hmod, hsub]
    have hdisch := double_count_discharge (by omega) R K hKdeg w w' hlocal hdp_mul
    have hdc_ge : 2 * dp ≤ dc * (K.card - 2) := by
      have hdiv := Nat.div_add_mod (2 * dp + (2 * m - 3)) (2 * m - 2)
      have hmod := Nat.mod_lt (2 * dp + (2 * m - 3)) (by omega : 0 < 2 * m - 2)
      have hsub : (2 * dp + (2 * m - 3)) + 1 = 2 * dp + (2 * m - 2) := by omega
      have h1 : 2 * dp ≤ dc * (2 * m - 2) := by dsimp [dc]; nlinarith only [hdiv, hmod, hsub]
      exact le_trans h1 (Nat.mul_le_mul_left dc (by omega))
    have hC'_pos : lam * M_new + (P_acc + dp) + 2000 < C - dc := by
      cases rest with
      | nil => simp only [List.foldr_nil] at hok; by_contra h; rw [if_pos (by omega)] at hok; exact Bool.false_ne_true hok
      | cons _ _ => simp only [List.foldr_cons] at hok; by_contra h; rw [if_pos (by omega)] at hok; exact Bool.false_ne_true hok
    have hbound : ∀ v ∈ K, lam * w v + P_acc ≤ C := fun v _ => by
      dsimp only [w]; have := Nat.mul_le_mul_left lam (min_le_left M_cur (w1 v + w2 v)); omega
    obtain ⟨K', _, hK'4, hK'c, hK'2, hK'3, hK'phi, hK'deg⟩ :=
      phi2_discharge_subcore hT2 R hbip K (by omega) w w'
        (fun v _ => by dsimp [w, w']; omega) (fun v _ => min_le_left _ _)
        hdc_lt hC'_pos hbound hdisch hdc_ge hphi
    exact ih (C - dc) M_new (P_acc + dp) K' hK'4 hK'c hK'2 hK'3 hK'deg hK'phi hok


private lemma phi2_univ_init_arith1 {Su Mu E Sw CnR Rhs : ℕ}
    (h1 : Rhs ≤ 1000 * E + Sw) (h2 : Su + Sw = CnR) (h3 : CnR ≤ Rhs - 1) (h4 : 1 < Rhs) :
    Su - Mu < 1000 * E := by omega

private lemma phi2_univ_init_arith2 {Su Mu E Sw C2 CnR CnR2 Rhs W2 : ℕ}
    (h1 : Rhs ≤ 1000 * E + Sw) (h2 : Su + Sw = CnR) (h3 : CnR2 + C2 = CnR)
    (h4 : CnR2 ≤ Rhs - W2 - 1) (h5 : W2 + 1 < Rhs) (h6 : C2 - W2 ≤ Mu) (h7 : W2 ≤ C2)
    (h8 : Mu < Su) :
    Su - Mu < 1000 * E := by omega

private lemma offDiag_max_lt_sum {a b : ℕ} (hab : 3 ≤ a + b) (u : Fin a ⊕ Fin b → ℕ)
    (hu_pos : ∀ v, 1 ≤ u v) :
    (Finset.univ.offDiag.image (fun p => u p.1 + u p.2)).max.getD 0 < ∑ v : Fin a ⊕ Fin b, u v := by
  have hcard_univ : (Finset.univ : Finset (Fin a ⊕ Fin b)).card = a + b := by
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have hne : (Finset.univ : Finset (Fin a ⊕ Fin b)).offDiag.Nonempty := by
    obtain ⟨x, _, y, _, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ : Finset (Fin a ⊕ Fin b)).card)
    exact ⟨(x, y), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hxy⟩⟩
  obtain ⟨m0, hm0⟩ := Finset.max_of_nonempty (Finset.Nonempty.image hne (fun p : (Fin a ⊕ Fin b) × (Fin a ⊕ Fin b) => u p.1 + u p.2))
  rw [hm0]
  obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp (Finset.mem_of_max hm0)
  have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
  have hcard_pair : ({p.1, p.2} : Finset (Fin a ⊕ Fin b)).card = 2 := Finset.card_pair hpne
  have hdiff_ne : ((Finset.univ : Finset (Fin a ⊕ Fin b)) \ {p.1, p.2}).Nonempty := by
    rw [← Finset.card_pos]
    have hcd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({p.1, p.2} : Finset (Fin a ⊕ Fin b)))
    omega
  obtain ⟨z, hz⟩ := hdiff_ne
  have hznot : z ∉ ({p.1, p.2} : Finset (Fin a ⊕ Fin b)) := (Finset.mem_sdiff.mp hz).2
  have hsum_le : ∑ v ∈ insert z ({p.1, p.2} : Finset (Fin a ⊕ Fin b)), u v ≤ ∑ v : Fin a ⊕ Fin b, u v :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_insert hznot, Finset.sum_pair hpne] at hsum_le
  have huz := hu_pos z
  change m0 < ∑ v : Fin a ⊕ Fin b, u v
  omega

lemma phi2_univ_init {a b lam C W0 target eF E_EG : ℕ}
    (G : SimpleGraph (Fin a ⊕ Fin b))
    (w : Fin a ⊕ Fin b → ℕ)
    (hw_le : ∀ v, w v ≤ W0)
    (hn3 : 3 ≤ a + b)
    (hlam : 1000 ≤ lam) (heF : eF < target)
    (hE_le : bipEdgesIn G Finset.univ ≤ E_EG)
    (htot : target ≤ eF + bipEdgesIn G Finset.univ + ∑ v, w v)
    (hC_pos : lam * W0 + 2000 < C)
    (hC_eq : C = max (if 1 < lam * (target - eF) - (lam - 1000) * E_EG then
        (lam * (target - eF) - (lam - 1000) * E_EG - 1) / (a + b) else 0)
      (if 2 * lam * W0 + 1 < lam * (target - eF) - (lam - 1000) * E_EG then
        (lam * (target - eF) - (lam - 1000) * E_EG - 2 * lam * W0 - 1) / (a + b - 2) else 0)) :
    phi2 (Finset.univ : Finset (Fin a ⊕ Fin b)) (fun v => C - lam * w v) < 1000 * bipEdgesIn G Finset.univ := by
  set nR := a + b
  set rhs := lam * (target - eF) - (lam - 1000) * E_EG
  set c1 := if 1 < rhs then (rhs - 1) / nR else 0
  set c2 := if 2 * lam * W0 + 1 < rhs then (rhs - 2 * lam * W0 - 1) / (nR - 2) else 0
  have hrhs_le : rhs ≤ 1000 * bipEdgesIn G Finset.univ + lam * ∑ v, w v := by
    have h1 : lam * (target - eF) ≤ lam * bipEdgesIn G Finset.univ + lam * ∑ v, w v := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left lam (by omega)
    have h2 : lam * bipEdgesIn G Finset.univ = 1000 * bipEdgesIn G Finset.univ + (lam - 1000) * bipEdgesIn G Finset.univ := by
      have hlam_eq : 1000 + (lam - 1000) = lam := by omega
      calc lam * bipEdgesIn G Finset.univ = (1000 + (lam - 1000)) * bipEdgesIn G Finset.univ := by rw [hlam_eq]
        _ = 1000 * bipEdgesIn G Finset.univ + (lam - 1000) * bipEdgesIn G Finset.univ := Nat.add_mul ..
    have h3 : (lam - 1000) * bipEdgesIn G Finset.univ ≤ (lam - 1000) * E_EG := Nat.mul_le_mul_left _ hE_le
    dsimp [rhs]; omega
  let u : Fin a ⊕ Fin b → ℕ := fun v => C - lam * w v
  have hsum_u : (∑ v : Fin a ⊕ Fin b, u v) + lam * ∑ v, w v = C * nR := by
    have h1 : ∑ v : Fin a ⊕ Fin b, (u v + lam * w v) = ∑ _v : Fin a ⊕ Fin b, C :=
      Finset.sum_congr rfl fun v _ => by have := Nat.mul_le_mul_left lam (hw_le v); dsimp [u]; omega
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin, smul_eq_mul, Nat.mul_comm (a + b) C] at h1
    exact h1
  have hmax_ge : 2 * C - 2 * lam * W0 ≤ (Finset.univ.offDiag.image (fun p => u p.1 + u p.2)).max.getD 0 := by
    have hne : (Finset.univ : Finset (Fin a ⊕ Fin b)).offDiag.Nonempty := by
      have hcard : 2 ≤ (Finset.univ : Finset (Fin a ⊕ Fin b)).card := by
        rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
      obtain ⟨x, _, y, _, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ : Finset (Fin a ⊕ Fin b)).card)
      exact ⟨(x, y), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hxy⟩⟩
    obtain ⟨p, hp⟩ := hne
    obtain ⟨m0, hm0⟩ := Finset.max_of_nonempty (Finset.Nonempty.image ⟨p, hp⟩ (fun p : (Fin a ⊕ Fin b) × (Fin a ⊕ Fin b) => u p.1 + u p.2))
    rw [hm0]
    have hle := Finset.le_max_of_eq (Finset.mem_image_of_mem (fun p => u p.1 + u p.2) hp) hm0
    have h1 := Nat.mul_le_mul_left lam (hw_le p.1)
    have h2 := Nat.mul_le_mul_left lam (hw_le p.2)
    have h12 : lam * w p.1 + lam * w p.2 ≤ 2 * lam * W0 := by linarith only [h1, h2]
    change 2 * C - 2 * lam * W0 ≤ m0
    dsimp [u] at hle; omega
  have hC_pos0 : 0 < C := by omega
  rcases max_choice c1 c2 with hC1 | hC2
  · have hC_eq1 : C = c1 := hC_eq.trans hC1
    have h1lt : 1 < rhs := by
      by_contra h; dsimp [c1] at hC_eq1; rw [if_neg h] at hC_eq1; omega
    have hCnR : C * nR ≤ rhs - 1 := by
      rw [hC_eq1]; dsimp [c1]; rw [if_pos h1lt]; exact Nat.div_mul_le_self (rhs - 1) nR
    unfold phi2
    exact phi2_univ_init_arith1 hrhs_le hsum_u hCnR h1lt
  · have hC_eq2 : C = c2 := hC_eq.trans hC2
    have h2lt : 2 * lam * W0 + 1 < rhs := by
      by_contra h; dsimp [c2] at hC_eq2; rw [if_neg h] at hC_eq2; omega
    have hCnR2 : C * (nR - 2) ≤ rhs - 2 * lam * W0 - 1 := by
      rw [hC_eq2]; dsimp [c2]; rw [if_pos h2lt]; exact Nat.div_mul_le_self _ (nR - 2)
    have hmul : C * (nR - 2) + 2 * C = C * nR := by
      rw [Nat.mul_comm 2 C, ← Nat.mul_add, Nat.sub_add_cancel (by omega : 2 ≤ nR)]
    have h2C : 2 * lam * W0 ≤ 2 * C := by rw [Nat.mul_assoc]; omega
    have hmax_lt : (Finset.univ.offDiag.image (fun p => u p.1 + u p.2)).max.getD 0 < ∑ v : Fin a ⊕ Fin b, u v :=
      offDiag_max_lt_sum hn3 u (fun v => by have := Nat.mul_le_mul_left lam (hw_le v); dsimp only [u]; omega)
    unfold phi2
    exact phi2_univ_init_arith2 hrhs_le hsum_u hmul hCnR2 h2lt hmax_ge h2C hmax_lt


lemma verifyR2Box_sound {m d1 d2 eFixed W1 W2 : ℕ}
    {wit : Option (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))}
    (hm : 10 ≤ m) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2)
    (hW1_le : W1 ≤ dCSharp m d1) (hW2_le : W2 ≤ dCSharp m d2)
    (hT2 : Top2CoreEngine) (hGHLM : BipGHLM) (hJVZ : JacksonVZ)
    (R : SimpleGraph (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)))
    (w1 w2 : Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2) → ℕ)
    (hbip : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hnoC : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw_le : ∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2)
    (hedge : (4 * m - 1) * (4 * m - 2) ≤ 3 * (eFixed +
      (Finset.univ.filter fun p : Fin (2 * m - 1 - d1 - d2) × Fin (2 * m - 2 - d1 - d2) =>
        R.Adj (Sum.inl p.1) (Sum.inr p.2)).card + ∑ v, (w1 v + w2 v)))
    (hTR : ∀ x y, x ≠ y → ∀ k ℓ : ℕ, 3 ≤ k →
      (∀ j : ℕ, j < k → ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧
        P.length ≤ (if x.isLeft = y.isLeft then 2 * m - 2 else 2 * m - 3)) →
      w1 y ≤ tradeT m d1 k (w1 x) ∧ w2 y ≤ tradeT m d2 k (w2 x))
    (hCN : ∀ x y z, x ≠ y → R.Adj x z → R.Adj y z →
      (d1 = 1 → 5 * (w1 x + w1 y) ≤ 4 * (m + d1)) ∧ (d1 = 2 → 3 * (w1 x + w1 y) ≤ 2 * (m + d1)) ∧
      (d2 = 1 → 5 * (w2 x + w2 y) ≤ 4 * (m + d2)) ∧ (d2 = 2 → 3 * (w2 x + w2 y) ≤ 2 * (m + d2)))
    (hKN : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      1 ≤ w1 x → 1 ≤ w1 y → 1 ≤ w2 x → 1 ≤ w2 y →
      kappaWin m d1 (w1 x) (w1 y) + kappaWin m d2 (w2 x) (w2 y) ≤ m - 3)
    (hok : verifyR2Box m d1 d2 eFixed W1 W2 wit = true) :
    False := by
  unfold verifyR2Box at hok
  let target := ((4 * m - 1) * (4 * m - 2) + 2) / 3
  let aR := 2 * m - 1 - d1 - d2
  let yR := 2 * m - 2 - d1 - d2
  let nR := aR + yR
  let E_EG := maxCFreeEG aR yR m
  let kn := kneserWinCapR2 m d1 d2 W1 W2
  have htarget_le : target ≤ eFixed + bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
    have he_eq : bipEdgesIn R Finset.univ = (Finset.univ.filter fun p : Fin aR × Fin yR =>
        R.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by unfold bipEdgesIn; congr 1; ext p; simp
    rw [← he_eq] at hedge; dsimp [target]; omega
  have hE_le : bipEdgesIn R Finset.univ ≤ E_EG := by
    have h1 := hJVZ.1 m aR yR (by omega) R hbip hnoC
    have he_eq : bipEdgesIn R Finset.univ = (Finset.univ.filter fun p : Fin aR × Fin yR =>
        R.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by unfold bipEdgesIn; congr 1; ext p; simp
    rw [he_eq]; exact h1
  have hkn_bound := kneserWinCapR2_bound (by omega) hd1 hd2 w1 w2 hw_le hKN
  cases wit with
  | none =>
    simp only [Option.elim_none] at hok
    rcases Bool.or_eq_true_iff.mp hok with h1 | h2
    · have hlt : eFixed + E_EG + nR * (W1 + W2) < target := of_decide_eq_true h1
      have hsum : ∑ v, (w1 v + w2 v) ≤ nR * (W1 + W2) := by
        calc ∑ v, (w1 v + w2 v) ≤ ∑ _v : Fin aR ⊕ Fin yR, (W1 + W2) := Finset.sum_le_sum fun v _ => by have := hw_le v; omega
          _ = nR * (W1 + W2) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
      omega
    · have hlt : eFixed + kn.2 + E_EG + nR * kn.1 < target := of_decide_eq_true h2
      have hsum : ∑ v, min kn.1 (w1 v + w2 v) ≤ nR * kn.1 := by
        calc ∑ v, min kn.1 (w1 v + w2 v) ≤ ∑ _v : Fin aR ⊕ Fin yR, kn.1 := Finset.sum_le_sum fun v _ => min_le_left _ _
          _ = nR * kn.1 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
      linarith only [htarget_le, hE_le, hkn_bound, hsum, hlt]
  | some p =>
    simp only [Option.elim_some] at hok
    rcases p with ⟨useKn, lam, steps, term⟩
    set Wcap := if useKn then kn.1 else W1 + W2
    set eF := if useKn then eFixed + kn.2 else eFixed
    have hcond : ¬ (lam < 1000 ∨ target ≤ eF ∨ nR ≤ 2) := by
      intro h; rw [if_pos h] at hok; exact Bool.false_ne_true hok
    rw [if_neg hcond] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hC0, hsteps⟩ := hok
    set rhs := lam * (target - eF) - (lam - 1000) * E_EG
    set c1 := if 1 < rhs then (rhs - 1) / nR else 0
    set c2 := if 2 * lam * Wcap + 1 < rhs then (rhs - 2 * lam * Wcap - 1) / (nR - 2) else 0
    set C := max c1 c2
    have hC_pos : lam * Wcap + 2000 < C := by
      cases steps with
      | nil => unfold verifyR2Steps at hsteps; simp only [List.foldr_nil] at hsteps; by_contra h; rw [if_pos (by omega)] at hsteps; exact Bool.false_ne_true hsteps
      | cons _ _ => unfold verifyR2Steps at hsteps; simp only [List.foldr_cons] at hsteps; by_contra h; rw [if_pos (by omega)] at hsteps; exact Bool.false_ne_true hsteps
    have htot_cap : target ≤ eF + bipEdgesIn R Finset.univ + ∑ v, min Wcap (w1 v + w2 v) := by
      cases useKn
      · simp only [Wcap, eF, Bool.false_eq_true, ↓reduceIte]
        have hmin : ∀ v, min (W1 + W2) (w1 v + w2 v) = w1 v + w2 v := fun v => min_eq_right (by have := hw_le v; omega)
        simp only [hmin]; exact htarget_le
      · simp only [Wcap, eF, ↓reduceIte]; linarith only [htarget_le, hkn_bound]
    have hphi := phi2_univ_init R (fun v => min Wcap (w1 v + w2 v)) (fun v => min_le_left _ _)
      (by omega) (by omega) (by omega) hE_le htot_cap hC_pos rfl
    obtain ⟨K, hK4, hKc, hK2, hK3, hKphi, hKdeg⟩ :=
      hT2.1 1000 aR yR (C - lam * Wcap) (by omega) (by omega) (by omega)
        R hbip (fun v => C - lam * min Wcap (w1 v + w2 v))
        (fun v => by have := Nat.mul_le_mul_left lam (min_le_left Wcap (w1 v + w2 v)); omega) hphi
    have hpar : ∀ {u v : Fin aR ⊕ Fin yR} (W : R.Walk u v), (W.length % 2 = 0) ↔ (u.isLeft = v.isLeft) := by
      intro u v W; induction W with
      | nil => simp
      | @cons u' v' w' hadj W' ih =>
        simp only [SimpleGraph.Walk.length_cons]
        have hflip : (W'.length + 1) % 2 = 0 ↔ ¬ (W'.length % 2 = 0) := by omega
        rw [hflip, ih]
        rcases hbip u' v' hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          cases u' <;> cases v' <;> cases w' <;> simp at h1 h2 ⊢
    have hF_all : ∀ k, ∀ x y, x ≠ y →
        (∃ ℓ : ℕ, ∀ j : ℕ, j < k →
          ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧ P.length ≤ 2 * m - 2) →
        w1 y ≤ (getF m d1 k false).getD (w1 x) 0 ∧ w2 y ≤ (getF m d2 k false).getD (w2 x) 0 := by
      intro k x y hxy hp
      let P_rel : _ → _ → Prop := fun u v => u ≠ v ∧
        ∃ ℓ : ℕ, ∀ j : ℕ, j < k →
          ∃ P : R.Walk u v, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧ P.length ≤ 2 * m - 2
      have hPsym : ∀ u v, P_rel u v → P_rel v u := by
        rintro u v ⟨huv, ℓ, hp'⟩; refine ⟨huv.symm, ℓ, fun j hj => ?_⟩
        obtain ⟨P, hPp, hPl, h1, h2⟩ := hp' j hj
        exact ⟨P.reverse, hPp.reverse, by simp [hPl], by simp [hPl]; omega, by simp [hPl]; omega⟩
      have hTpair : ∀ u v, P_rel u v → 3 ≤ k → w1 v ≤ tradeT m d1 k (w1 u) ∧ w2 v ≤ tradeT m d2 k (w2 u) := by
        rintro u v ⟨huv, ℓ, hp'⟩ hk3
        refine hTR u v huv k ℓ hk3 (fun j hj => ?_)
        obtain ⟨P, hPp, hPl, h1, h2⟩ := hp' j hj
        refine ⟨P, hPp, hPl, h1, ?_⟩
        split_ifs with hs
        · exact h2
        · have hodd : P.length % 2 = 1 := by have := (hpar P).not.mpr hs; omega
          omega
      exact ⟨getF_false_sound (P := P_rel) (w := w1) hPsym (fun v => le_trans (hw_le v).1 hW1_le)
          (fun hk3 u v h => (hTpair u v h hk3).1) x y ⟨hxy, hp⟩,
        getF_false_sound (P := P_rel) (w := w2) hPsym (fun v => le_trans (hw_le v).2 hW2_le)
          (fun hk3 u v h => (hTpair u v h hk3).2) x y ⟨hxy, hp⟩⟩
    have hFt_all : ∀ k, ∀ x y z, x ≠ y → R.Adj x z → R.Adj y z →
        (∃ ℓ : ℕ, ∀ j : ℕ, j < k →
          ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧ P.length ≤ 2 * m - 2) →
        w1 y ≤ (getF m d1 k true).getD (w1 x) 0 ∧ w2 y ≤ (getF m d2 k true).getD (w2 x) 0 := by
      intro k x y z hxy hxz hyz hp
      let P_rel : _ → _ → Prop := fun u v => u ≠ v ∧ R.Adj u z ∧ R.Adj v z ∧
        ∃ ℓ : ℕ, ∀ j : ℕ, j < k →
          ∃ P : R.Walk u v, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧ P.length ≤ 2 * m - 2
      have hPsym : ∀ u v, P_rel u v → P_rel v u := by
        rintro u v ⟨huv, huz, hvz, ℓ, hp'⟩; refine ⟨huv.symm, hvz, huz, ℓ, fun j hj => ?_⟩
        obtain ⟨P, hPp, hPl, h1, h2⟩ := hp' j hj
        exact ⟨P.reverse, hPp.reverse, by simp [hPl], by simp [hPl]; omega, by simp [hPl]; omega⟩
      have hTpair : ∀ u v, P_rel u v → 3 ≤ k → w1 v ≤ tradeT m d1 k (w1 u) ∧ w2 v ≤ tradeT m d2 k (w2 u) := by
        rintro u v ⟨huv, huz, hvz, ℓ, hp'⟩ hk3
        have hsame : u.isLeft = v.isLeft := by
          have h1 := hbip u z huz; have h2 := hbip v z hvz
          cases u <;> cases v <;> cases z <;> simp at h1 h2 ⊢
        refine hTR u v huv k ℓ hk3 (fun j hj => ?_)
        obtain ⟨P, hPp, hPl, h1, h2⟩ := hp' j hj
        exact ⟨P, hPp, hPl, h1, by rw [if_pos hsame]; exact h2⟩
      exact ⟨getF_true_sound (P := P_rel) (w := w1) hPsym (fun v => le_trans (hw_le v).1 hW1_le)
          (fun u v h hk3 => (hTpair u v h hk3).1)
          (fun u v ⟨huv, huz, hvz, _⟩ => ⟨(hCN u v z huv huz hvz).1, (hCN u v z huv huz hvz).2.1⟩) x y ⟨hxy, hxz, hyz, hp⟩,
        getF_true_sound (P := P_rel) (w := w2) hPsym (fun v => le_trans (hw_le v).2 hW2_le)
          (fun u v h hk3 => (hTpair u v h hk3).2)
          (fun u v ⟨huv, huz, hvz, _⟩ => ⟨(hCN u v z huv huz hvz).2.2.1, (hCN u v z huv huz hvz).2.2.2⟩) x y ⟨hxy, hxz, hyz, hp⟩⟩
    exact verifyR2Steps_sound hm hd1 hd2 hT2 hGHLM hJVZ R hbip hnoC w1 w2 hW1_le hW2_le
      (fun v => (hw_le v).1) (fun v => (hw_le v).2) hF_all hFt_all steps term C Wcap 0 K
      hK4 hKc hK2 hK3 (fun v hv => by have := hKdeg v hv; omega) (by simpa using hKphi) hsteps


theorem main :
    OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro m eCB e12B hm hT2 hGHLM hJVZ hECle hR2 hWit2
  obtain ⟨d1, d2, hd1, hd7, hd12, hd_hi, W1, W2, hW1, hW2, hW12, R, w1, w2, hbip, hnoC, hw, hedge, hTR, hCN, hKN⟩ := hR2
  obtain ⟨isFine, hfine⟩ := hWit2 d1 d2 hd1 hd7 hd12 hd_hi
  obtain ⟨wit, hwit⟩ := hfine W1 W2 hW1 hW2 hW12
  have h1 : (if isFine then W1 else dCSharp m d1) ≤ dCSharp m d1 := by
    cases isFine
    · exact le_rfl
    · exact hW1
  have h2 : (if isFine then W2 else dCSharp m d2) ≤ dCSharp m d2 := by
    cases isFine
    · exact le_rfl
    · exact hW2
  have hw' : ∀ v, w1 v ≤ (if isFine then W1 else dCSharp m d1) ∧ w2 v ≤ (if isFine then W2 else dCSharp m d2) := by
    intro v; cases isFine
    · exact ⟨le_trans (hw v).1 hW1, le_trans (hw v).2 hW2⟩
    · exact hw v
  have hedge' : (4 * m - 1) * (4 * m - 2) ≤ 3 * ((if isFine then eCB m d1 W1 + eCB m d2 W2 + e12EdgeBound e12B m d1 d2 W1 W2
      else eCSharp m d1 + eCSharp m d2 + e12B m d1 d2) +
      (Finset.univ.filter fun p : Fin (2 * m - 1 - d1 - d2) × Fin (2 * m - 2 - d1 - d2) =>
        R.Adj (Sum.inl p.1) (Sum.inr p.2)).card + ∑ v, (w1 v + w2 v)) := by
    cases isFine
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have he1 : eCB m d1 W1 ≤ eCSharp m d1 := hECle d1 W1 hd1 (by omega) hW1
      have he2 : eCB m d2 W2 ≤ eCSharp m d2 := hECle d2 W2 (by omega) (by omega) hW2
      have he12 : e12EdgeBound e12B m d1 d2 W1 W2 ≤ e12B m d1 d2 := by
        unfold e12EdgeBound; dsimp only; split_ifs
        · exact le_trans (min_le_left _ _) (min_le_left _ _)
        · exact min_le_left _ _
      exact le_trans hedge (Nat.mul_le_mul_left 3
        (Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.add_le_add (Nat.add_le_add he1 he2) he12) _) _))
    · simp only [↓reduceIte]; exact hedge
  exact verifyR2Box_sound hm hd1 (by omega) h1 h2 hT2 hGHLM hJVZ R w1 w2 hbip hnoC hw' hedge' hTR hCN hKN hwit

end H3AbsR2

theorem OMA.solution :
    OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 :=
  H3AbsR2.main
