import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1

/-!
Proof of `Erdos556.erdos_556.R1.H3.R1.H1.R1.H4.R1.H4.R1.H4.R1.H3.R1.H3.R1.H2.R1.H1` (`AbsR1Engine`).
Parametric (`m >= 10`) soundness proof for `r = 1` Top-2 3-connected core discharging,
analytic Zipper-Hall (`zhFastPureT1`), Case-I layered peeling (`checkCase1R1`),
and Voss-Zuluaga termination.
-/

namespace H3AbsR1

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

def zhWin (m d a : ℕ) : ℕ :=
  let L := m + d
  if m ≤ 2 * a + d + 3 ∧ a ≤ m - 1 then
    let lo := min (d + 2) (m - 1 - a)
    let hi := max (m - 2) (d + 1 + a)
    min L (hi - lo + 1)
  else min L a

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

def getZhF (m d a : ℕ) : List ℕ :=
  getF m d (zhWin m d a) false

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

def zhFastPureT1 (a t y0 : ℕ) : Bool :=
  if ¬ (2 ≤ t ∧ t ≤ a ∧ a < 2 * t ∧ a + 1 ≤ y0 ∧ 6 ≤ a) then false
  else if a = t then true
  else
    let q := a - t
    if t ≤ 2 + 2 * q ∨ y0 < 2 + 2 * q then false
    else
      let rem := y0 - 2 - 2 * q
      let denom_a := if q = 1 then t - 2 else t - 1
      decide ((q - 1) * y0 + t ≤ denom_a * (t - 2 - 2 * q)) &&
      decide (2 * q * y0 ≤ (a / 2) * rem) &&
      decide (q * y0 ≤ ((t - 2) / 2) * rem)

def zhAllA (m t aR : ℕ) : Bool :=
  (List.range (m - t)).all fun j =>
    let a := t + j
    if a + 1 ≤ aR then zhFastPureT1 a t (a + 1) && zhFastPureT1 a t aR else true

def zhYInterval (a t aR : ℕ) : ℕ × ℕ :=
  if ¬ (2 ≤ t ∧ t ≤ a ∧ a < 2 * t ∧ 6 ≤ a) then (1, 0)
  else if a = t then (a + 1, aR)
  else
    let q := a - t
    if t ≤ 2 + 2 * q then (1, 0)
    else if a / 2 ≤ 2 * q ∨ (t - 2) / 2 ≤ q then (1, 0)
    else
      let c1 := a / 2 - 2 * q
      let c2 := (t - 2) / 2 - q
      let y1 := ((a / 2) * (2 + 2 * q) + c1 - 1) / c1
      let y2 := (((t - 2) / 2) * (2 + 2 * q) + c2 - 1) / c2
      let y_lo := max (a + 1) (max y1 y2)
      let denom_a := if q = 1 then t - 2 else t - 1
      let rhs_a := denom_a * (t - 2 - 2 * q)
      if rhs_a < t then (1, 0)
      else
        let y_hi := if q = 1 then aR else min aR ((rhs_a - t) / (q - 1))
        (y_lo, y_hi)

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

def checkCase1R1 (m d lam C W P_acc R_c1 delta1 : ℕ) : Bool :=
  if m ≤ delta1 then true
  else
    let aR := 3 * m - 1 - d
    let n_max := (m - 1) + aR
    let t_auto := max delta1 ((m + 2) / 2)
    let ts := (List.range (m - t_auto)).map (fun j => t_auto + j)
    let pK := excOfF (getF m d (delta1 - 1) false) W (delta1 - 1)
    let pKY := excOfF (getF m d (delta1 - 2) false) W (delta1 - 1)
    let M0_K := pK.1; let ex_K := pK.2
    let M0_KY := pKY.1; let ex_KY := pKY.2
    let cA0 := if delta1 < t_auto then min W M0_K else W
    let cY0 := if delta1 < t_auto then min W M0_KY else W
    let wsScan := ts.foldl (fun (st : ℕ × ℕ × ℕ × List (ℕ × ℕ)) t =>
      let cA := min st.1 (m0OfF (getF m d (t - 1) false) W)
      let cYm := min st.2.1 (m0OfF (getF m d (t - 2) false) W)
      let cYz0 := min st.2.2.1 cYm
      let cYz := if zhAllA m t aR then min cYz0 (m0OfF (getZhF m d t) W) else cYz0
      (cA, cYm, cYz, st.2.2.2 ++ [(cA, cYz)])) (cA0, cY0, cY0, [])
    let wsPairs := wsScan.2.2.2
    let deg0 := t_auto - 1
    let noCoreOk : Bool :=
      if delta1 < t_auto then
        let wslope := max M0_K M0_KY
        let wconst := ex_K + ex_KY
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
          let pA := excOfF (getF m d (tr - 1) false) W (tr - 1)
          let pY := excOfF (getF m d (tr - 2) false) W (tr - 1)
          let deg_top := if r = K_lay then m - 1 else ts.getD (r + 1) 0 - 1
          let bA0 := if delta1 < t_auto then 1000 * deg0 + lam * M0_K else 0
          let bY0 := if delta1 < t_auto then 1000 * deg0 + lam * M0_KY else 0
          let mbA := (List.range r).foldl (fun acc j =>
            max acc (1000 * (ts.getD (j + 1) 0 - 1) + lam * (wsPairs.getD j (W, W)).1)) bA0
          let mbYz := (List.range r).foldl (fun acc j =>
            max acc (1000 * (ts.getD (j + 1) 0 - 1) + lam * (wsPairs.getD j (W, W)).2)) bY0
          let badA := if 0 < r then W - (wsPairs.getD (r - 1) (W, W)).1 else if delta1 < t_auto then W - M0_K else 0
          let badYz := if 0 < r then W - (wsPairs.getD (r - 1) (W, W)).2 else if delta1 < t_auto then W - M0_KY else 0
          let bad_tot := badA + badYz
          let extra_peel := 2 * (m - 1 - tr) * (mbA - mbYz)
          (List.range (m - tr)).all fun ja =>
            let a := tr + ja
            let wA := min (W * a) (pA.1 * a + pA.2)
            let zy := zhYInterval a tr aR
            let zy_lo := zy.1; let zy_hi := zy.2
            let fz := if zy_lo ≤ zy_hi then getZhF m d a else []
            let rawCuts := [tr, aR, aR + 1]
              ++ (if tr < deg_top + 1 ∧ deg_top + 1 ≤ aR then [deg_top + 1] else [])
              ++ (if tr < zy_lo ∧ zy_lo ≤ aR then [zy_lo] else [])
              ++ (if tr < zy_hi + 1 ∧ zy_hi + 1 ≤ aR then [zy_hi + 1] else [])
            let cuts := sortDedupNat rawCuts
            (List.range (cuts.length - 1)).all fun ci =>
              let ylo := cuts.getD ci 0
              let yhi := cuts.getD (ci + 1) 0 - 1
              if yhi < ylo then true
              else
                let ea := if deg_top < a ∧ deg_top + 1 ≤ ylo then deg_top else a
                let eb := if deg_top < a ∧ deg_top + 1 ≤ ylo then deg_top * (a - deg_top) else 0
                let cands : List (ℕ × ℕ) :=
                  [(W, 0), pY] ++
                  if zy_lo ≤ zy_hi ∧ zy_lo ≤ ylo ∧ yhi ≤ zy_hi then [excOfF fz W (ylo - 1)] else []
                cands.any fun p =>
                  checkLinearIv a ylo yhi ea eb wA p.1 p.2 lam C P_acc R_c1 mbYz extra_peel bad_tot n_max

def checkC1ModeR1 (m d lam C W P_acc delta : ℕ) (mode : Option ℕ) : Bool :=
  let ps : Option (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    mode.elim (some (C, W, P_acc, 0, delta)) fun M0_c1 =>
      let f1 := getF m d (delta - 1) false
      if M0_c1 = m0OfF f1 W ∧ M0_c1 < W ∧ 0 < delta then
        let dp_c1 := (lam * (W - M0_c1) + delta - 1) / delta
        let dc_c1 := (2 * dp_c1 + (2 * delta - 3)) / (2 * delta - 2)
        let C_c1 := C - dc_c1
        let P_c1 := P_acc + dp_c1
        if dc_c1 < C ∧ lam * M0_c1 + P_c1 + 2000 < C_c1 then
          some (C_c1, M0_c1, P_c1, 2 * lam * (W - M0_c1), (C_c1 - lam * M0_c1 - P_c1) / 1000 + 1)
        else none
      else none
  ps.elim false fun p => checkCase1R1 m d lam p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

def verifyR1Steps (m d lam : ℕ)
    (C W P_acc : ℕ) (steps : List (Option ℕ × ℕ)) (term : Option (Option ℕ)) : Bool :=
  (steps.foldr (fun (st : Option ℕ × ℕ) (ih : ℕ → ℕ → ℕ → Bool) => fun C W P_acc =>
    let c1m := st.1
    let M_next := st.2
    if C ≤ lam * W + P_acc + 2000 then false
    else
      let delta := (C - lam * W - P_acc) / 1000 + 1
      if delta < 3 then false
      else if !checkC1ModeR1 m d lam C W P_acc delta c1m then false
      else
        let M0 := m0OfF (getF m d (delta - 2) true) W
        if M0 ≤ M_next ∧ M_next < W then
          let dp := (lam * (W - M_next) + delta - 1) / delta
          let dc := (2 * dp + (2 * m - 3)) / (2 * m - 2)
          if lam * M_next + dp < lam * W ∧ dc < C then
            ih (C - dc) M_next (P_acc + dp)
          else false
        else false)
    (fun C W P_acc =>
      if C ≤ lam * W + P_acc + 2000 then false
      else
        let delta := (C - lam * W - P_acc) / 1000 + 1
        term.elim (decide (m ≤ delta))
          (fun c1m => decide ((m + 3) / 2 ≤ delta) && checkC1ModeR1 m d lam C W P_acc delta c1m)))
    C W P_acc

def verifyR1Box (m d eC W0 : ℕ)
    (wit : Option (ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))) : Bool :=
  let target := ((4 * m - 1) * (4 * m - 2) + 2) / 3
  let aR := 3 * m - 1 - d
  let yR := 3 * m - 2 - d
  let nR := aR + yR
  let E_EG := maxCFreeEG aR yR m
  wit.elim (decide (eC + E_EG + nR * W0 < target)) fun w =>
    let lam := w.1; let steps := w.2.1; let term := w.2.2
    if lam < 1000 ∨ target ≤ eC then false
    else
      let rhs := lam * (target - eC) - (lam - 1000) * E_EG
      let c1 := if 1 < rhs then (rhs - 1) / nR else 0
      let c2 := if 2 * lam * W0 + 1 < rhs then (rhs - 2 * lam * W0 - 1) / (nR - 2) else 0
      let C := max c1 c2
      0 < C && verifyR1Steps m d lam C W0 0 steps term

/- === Kneser Window Cap (`r = 2, 3`) -/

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

def R1Data (eCB : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ d ≤ 7 ∧ ∃ W0 : ℕ, W0 ≤ dCSharp m d ∧
  ∃ (R : SimpleGraph (Fin (3 * m - 1 - d) ⊕ Fin (3 * m - 2 - d)))
    (w : Fin (3 * m - 1 - d) ⊕ Fin (3 * m - 2 - d) → ℕ),
    (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ∧
    (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R)) ∧
    (∀ v, w v ≤ W0) ∧
    (4 * m - 1) * (4 * m - 2) ≤ 3 * (eCB m d W0 +
      (Finset.univ.filter fun p : Fin (3 * m - 1 - d) × Fin (3 * m - 2 - d) =>
        R.Adj (Sum.inl p.1) (Sum.inr p.2)).card + ∑ v, w v) ∧
    (∀ x y, x ≠ y → ∀ k ℓ : ℕ, 3 ≤ k →
      (∀ j : ℕ, j < k → ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧
        P.length ≤ (if x.isLeft = y.isLeft then 2 * m - 2 else 2 * m - 3)) →
      w y ≤ tradeT m d k (w x)) ∧
    (∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ a : ℕ, 3 ≤ a → a ≤ m - 1 →
      (∀ j : ℕ, 1 ≤ j → j ≤ a → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
      w y ≤ tradeT m d (zhWin m d a) (w x)) ∧
    (∀ x y z, x ≠ y → R.Adj x z → R.Adj y z →
      (d = 1 → 5 * (w x + w y) ≤ 4 * (m + d)) ∧ (d = 2 → 3 * (w x + w y) ≤ 2 * (m + d)))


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

/-! === Part 2: Analytic Zipper-Hall (`walk_of_bipartite_path`, `zhFastPureT1_sound`, `zhYInterval_sound`, `zhAllA_sound`) -/

lemma walk_of_bipartite_path {a y0 k : ℕ} (hk : 1 ≤ k)
    (G : SimpleGraph (Fin a ⊕ Fin y0))
    (y1 y2 : Fin y0) (hy12 : y1 ≠ y2)
    (v : Fin k → Fin a) (hv_inj : Function.Injective v)
    (u : Fin (k - 1) → Fin y0) (hu_inj : Function.Injective u)
    (hu_ne1 : ∀ r, u r ≠ y1) (hu_ne2 : ∀ r, u r ≠ y2)
    (hfirst : G.Adj (Sum.inr y1) (Sum.inl (v ⟨0, by omega⟩)))
    (hlast : G.Adj (Sum.inl (v ⟨k - 1, by omega⟩)) (Sum.inr y2))
    (hmid1 : ∀ r : Fin (k - 1), G.Adj (Sum.inl (v ⟨r.val, by omega⟩)) (Sum.inr (u r)))
    (hmid2 : ∀ r : Fin (k - 1), G.Adj (Sum.inr (u r)) (Sum.inl (v ⟨r.val + 1, by omega⟩))) :
    ∃ P : G.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * k := by
  have htail : ∀ (d : ℕ) (hd : d ≤ k - 1),
      ∃ W : G.Walk (Sum.inl (v ⟨k - 1 - d, by omega⟩)) (Sum.inr y2),
        W.IsPath ∧ W.length = 2 * d + 1 ∧
        (∀ x : Fin a, Sum.inl x ∈ W.support → ∃ j : Fin k, k - 1 - d ≤ j.val ∧ v j = x) ∧
        (∀ y : Fin y0, Sum.inr y ∈ W.support → y = y2 ∨ ∃ r : Fin (k - 1), k - 1 - d ≤ r.val ∧ u r = y) := by
    intro d
    induction d with
    | zero =>
      intro _
      have hidx : (⟨k - 1 - 0, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by simp)
      refine ⟨SimpleGraph.Walk.cons (hidx ▸ hlast) SimpleGraph.Walk.nil, ?_, by simp, ?_, ?_⟩
      · rw [SimpleGraph.Walk.isPath_def]; simp
      · intro x hx; simp at hx; exact ⟨⟨k - 1, by omega⟩, by dsimp; omega, hx.symm⟩
      · intro y hy; simp at hy; exact Or.inl hy
    | succ d ih =>
      intro hd
      obtain ⟨W, hWpath, hWlen, hW_L, hW_R⟩ := ih (by omega)
      let r : Fin (k - 1) := ⟨k - 1 - (d + 1), by omega⟩
      have hr1 : (⟨r.val + 1, by omega⟩ : Fin k) = ⟨k - 1 - d, by omega⟩ := Fin.ext (by dsimp [r]; omega)
      have he1 : G.Adj (Sum.inl (v ⟨k - 1 - (d + 1), by omega⟩)) (Sum.inr (u r)) := hmid1 r
      have he2 : G.Adj (Sum.inr (u r)) (Sum.inl (v ⟨k - 1 - d, by omega⟩)) := hr1 ▸ hmid2 r
      have hu_not_W : Sum.inr (u r) ∉ W.support := by
        intro hmem
        rcases hW_R (u r) hmem with heq | ⟨r', hr', hreq⟩
        · exact hu_ne2 r heq
        · have := hu_inj hreq; have : r'.val = r.val := congrArg Fin.val this; dsimp [r] at this; omega
      let W1 := SimpleGraph.Walk.cons he2 W
      have hW1_path : W1.IsPath := hWpath.cons hu_not_W
      have hv_not_W1 : Sum.inl (v ⟨k - 1 - (d + 1), by omega⟩) ∉ W1.support := by
        intro hmem
        simp only [W1, SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
        rcases hmem with h | h
        · cases h
        · obtain ⟨j, hj, hjeq⟩ := hW_L _ h
          have := hv_inj hjeq; have : j.val = k - 1 - (d + 1) := congrArg Fin.val this; omega
      let W2 := SimpleGraph.Walk.cons he1 W1
      refine ⟨W2, hW1_path.cons hv_not_W1, by simp [W2, W1, hWlen]; omega, ?_, ?_⟩
      · intro x hx
        simp only [W2, W1, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with h | h | h
        · exact ⟨⟨k - 1 - (d + 1), by omega⟩, le_rfl, (Sum.inl.inj h).symm⟩
        · cases h
        · obtain ⟨j, hj, hjeq⟩ := hW_L x h; exact ⟨j, by omega, hjeq⟩
      · intro y hy
        simp only [W2, W1, SimpleGraph.Walk.support_cons, List.mem_cons] at hy
        rcases hy with h | h | h
        · cases h
        · exact Or.inr ⟨r, le_rfl, (Sum.inr.inj h).symm⟩
        · rcases hW_R y h with rfl | ⟨r', hr', hreq⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨r', by omega, hreq⟩
  obtain ⟨W, hWpath, hWlen, _, hW_R⟩ := htail (k - 1) le_rfl
  have h0eq : (⟨k - 1 - (k - 1), by omega⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext (by simp)
  have he0 : G.Adj (Sum.inr y1) (Sum.inl (v ⟨k - 1 - (k - 1), by omega⟩)) := h0eq.symm ▸ hfirst
  have hy1_not_W : Sum.inr y1 ∉ W.support := by
    intro hmem
    rcases hW_R y1 hmem with heq | ⟨r, _, hreq⟩
    · exact hy12 heq
    · exact hu_ne1 r hreq
  exact ⟨SimpleGraph.Walk.cons he0 W, hWpath.cons hy1_not_W, by simp [hWlen]; omega⟩

lemma zh_pair_bound_alg {a t y0 lo hi m_lo m_hi : ℕ}
    (ht2 : 2 ≤ t) (hta : t < a) (h2ta : a < 2 * t) (hy0 : a + 1 ≤ y0) (ha6 : 6 ≤ a)
    (htq : 2 + 2 * (a - t) < t)
    (hH1 : ((a - t) - 1) * y0 + t ≤ (if a - t = 1 then t - 2 else t - 1) * (t - 2 - 2 * (a - t)))
    (hH2 : 2 * (a - t) * y0 ≤ (a / 2) * (y0 - 2 - 2 * (a - t)))
    (hlo1 : 1 ≤ lo) (hlohi : lo < hi) (hhi_a : hi ≤ a)
    (hhi_half : a / 2 ≤ hi)
    (hsum_idx : (if a - t = 1 then t - 2 else t - 1) + 2 ≤ lo + hi)
    (hm_ord : m_hi ≤ m_lo) (hm_cap : m_lo ≤ y0 - t)
    (hm_sum : lo * m_lo + (hi - lo) * m_hi ≤ (a - t) * y0) :
    m_lo + m_hi ≤ y0 - 2 - 2 * (a - t) := by
  set q := a - t
  set cap := y0 - t
  set S := q * y0
  set rem := y0 - 2 - 2 * q
  set denom_a := if q = 1 then t - 2 else t - 1
  have hcap_lt_rem : cap < rem := by omega
  have hrc : rem - cap = t - 2 - 2 * q := by omega
  have hS_H1 : S ≤ cap + denom_a * (rem - cap) := by
    have hq1 : 1 ≤ q := by omega
    have h1 : S = (q - 1) * y0 + y0 := by
      have : q = (q - 1) + 1 := by omega
      calc S = ((q - 1) + 1) * y0 := by rw [← this]
        _ = (q - 1) * y0 + y0 := by ring
    rw [hrc]; omega
  have h3a : 3 * (a / 2) ≤ 2 * (denom_a + 2) := by
    by_cases hq1 : q = 1
    · have hd : denom_a = t - 2 := if_pos hq1
      rw [hd]; omega
    · have hd : denom_a = t - 1 := if_neg hq1
      rw [hd] at hH1 ⊢
      have hq2 : 2 ≤ q := by omega
      have h1 : (q - 1) * (t + q + 1) + t ≤ (q - 1) * y0 + t := by
        have hty : t + q + 1 ≤ y0 := by omega
        nlinarith only [hty]
      have h2 : q * t ≤ (q - 1) * (t + q + 1) + t := by
        have hqeq : (q - 1) + 1 = q := by omega
        nlinarith only [hqeq, hq2]
      have h3 : (t - 1) * (t - 2 - 2 * q) ≤ t * (t - 2 * q) := by
        have ht1 : t - 1 ≤ t := by omega
        have ht2q : t - 2 - 2 * q ≤ t - 2 * q := by omega
        nlinarith only [ht1, ht2q]
      have hqt : q * t ≤ t * (t - 2 * q) := le_trans h2 (le_trans h1 (le_trans hH1 h3))
      have hqt' : 3 * q * t ≤ t * t := by
        have hsub : (t - 2 * q) + 2 * q = t := by omega
        nlinarith only [hqt, hsub]
      have h3q : 3 * q ≤ t := by nlinarith only [hqt', ht2]
      omega
  have hH2' : 2 * S ≤ (a / 2) * rem := by
    dsimp [S, rem, q]; rw [← Nat.mul_assoc]; exact hH2
  have h3S : 3 * S ≤ (denom_a + 2) * rem := by
    have h6 : 6 * S ≤ 2 * (denom_a + 2) * rem := by nlinarith only [hH2', h3a]
    linarith only [h6]
  set d := rem - cap
  have hrem_eq : rem = cap + d := by omega
  set dh := hi - lo
  have hhi_eq : hi = lo + dh := by omega
  have hm_sum' : lo * m_lo + dh * m_hi ≤ S := hm_sum
  by_cases hle2 : hi ≤ 2 * lo
  · have h1 : hi * (m_lo + m_hi) ≤ 2 * (lo * m_lo + dh * m_hi) := by
      nlinarith only [hhi_eq, hle2, hm_ord]
    have h2 : hi * (m_lo + m_hi) ≤ hi * rem := by
      nlinarith only [h1, hm_sum', hH2', hhi_half]
    nlinarith only [h2, hlo1, hlohi]
  · have h2lo_lt : 2 * lo < hi := by omega
    have hS_or : S ≤ lo * rem ∨ S ≤ lo * cap + dh * d := by
      by_cases h2lo_ge : denom_a + 2 ≤ 2 * lo
      · left; nlinarith only [h3S, h2lo_ge]
      · set gap := denom_a + 2 - 2 * lo
        have hgap_eq : 2 * lo + gap = denom_a + 2 := by omega
        have hgap_le : gap ≤ dh := by omega
        by_cases h3c : 2 * rem ≤ 3 * cap
        · right
          have hge1 : lo * cap + gap * d ≤ lo * cap + dh * d := by nlinarith only [hgap_le]
          have hlo_eq : (lo - 1) + 1 = lo := by omega
          have hge2 : cap + denom_a * d ≤ lo * cap + gap * d := by
            nlinarith only [hgap_eq, h3c, hrem_eq, hlo_eq]
          omega
        · by_contra hnot; push Not at hnot
          obtain ⟨hL1, hL2⟩ := hnot
          set w1 := 2 * rem - 3 * cap
          have hw1_cap : w1 + cap = 2 * d := by omega
          have hcomb : rem * (denom_a + 2) * d ≤ w1 * (lo * rem) + rem * (lo * cap + dh * d) := by
            calc rem * (denom_a + 2) * d
                = rem * ((2 * lo + gap) * d) := by rw [hgap_eq]; ring
              _ = rem * (lo * (2 * d) + gap * d) := by ring
              _ = rem * (lo * (w1 + cap) + gap * d) := by rw [← hw1_cap]
              _ = w1 * (lo * rem) + rem * (lo * cap + gap * d) := by ring
              _ ≤ w1 * (lo * rem) + rem * (lo * cap + dh * d) := by
                  have hgd : gap * d ≤ dh * d := Nat.mul_le_mul_right d hgap_le
                  nlinarith only [hgd]
          have hbound : 3 * d * S ≤ rem * (denom_a + 2) * d := by nlinarith only [h3S]
          have hsum_w : w1 + rem = 3 * d := by omega
          have hd_pos : 0 < d := by omega
          nlinarith only [hL1, hL2, hcomb, hbound, hsum_w, hd_pos]
    rcases hS_or with hL1 | hL2
    · have h1 : lo * (m_lo + m_hi) ≤ lo * m_lo + dh * m_hi := by nlinarith only [h2lo_lt, hhi_eq]
      nlinarith only [h1, hm_sum', hL1, hlo1]
    · have h1 : dh * (m_lo + m_hi) + lo * cap ≤ lo * m_lo + dh * m_hi + dh * cap := by
        nlinarith only [h2lo_lt, hhi_eq, hm_cap]
      have h2 : dh * (m_lo + m_hi) + lo * cap ≤ lo * cap + dh * rem := by
        nlinarith only [h1, hm_sum', hL2, hrem_eq]
      have hdh_pos : 0 < dh := by omega
      nlinarith only [h2, hdh_pos]

lemma zhFastPureT1_sound {a t y0 : ℕ}
    (hok : zhFastPureT1 a t y0 = true)
    (G : SimpleGraph (Fin a ⊕ Fin y0))
    (hdegA : ∀ x : Fin a, t ≤ (Finset.univ.filter fun y : Fin y0 => G.Adj (Sum.inl x) (Sum.inr y)).card)
    (hdegY : ∀ y : Fin y0, t ≤ (Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y)).card)
    (y1 y2 : Fin y0) (hy12 : y1 ≠ y2)
    (k : ℕ) (hk1 : 1 ≤ k) (hka : k ≤ a) :
    ∃ P : G.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * k := by
  unfold zhFastPureT1 at hok
  have hcond : 2 ≤ t ∧ t ≤ a ∧ a < 2 * t ∧ a + 1 ≤ y0 ∧ 6 ≤ a := by
    by_contra hnot; rw [if_pos hnot] at hok; exact Bool.false_ne_true hok
  obtain ⟨ht2, hta, h2ta, hy0, ha6⟩ := hcond
  rw [if_neg (not_not.mpr ⟨ht2, hta, h2ta, hy0, ha6⟩)] at hok
  by_cases hat : a = t
  · have hcomplete : ∀ (x : Fin a) (y : Fin y0), G.Adj (Sum.inl x) (Sum.inr y) := by
      intro x y
      have hcard := hdegY y
      have hfull : (Finset.univ.filter fun x' : Fin a => G.Adj (Sum.inl x') (Sum.inr y)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by
          rw [Fintype.card_fin]
          have := Finset.card_le_univ (Finset.univ.filter fun x' : Fin a => G.Adj (Sum.inl x') (Sum.inr y))
          rw [Fintype.card_fin] at this; omega)
      have hmem : x ∈ Finset.univ.filter fun x' : Fin a => G.Adj (Sum.inl x') (Sum.inr y) := by
        rw [hfull]; exact Finset.mem_univ x
      exact (Finset.mem_filter.mp hmem).2
    let Y' : Finset (Fin y0) := Finset.univ \ {y1, y2}
    have hY'card : Y'.card = y0 - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, Finset.card_pair hy12]
    let ys : List (Fin y0) := Y'.toList
    have hys_len : ys.length = y0 - 2 := by rw [Finset.length_toList, hY'card]
    have hys_nodup : ys.Nodup := Finset.nodup_toList Y'
    refine walk_of_bipartite_path hk1 G y1 y2 hy12
      (fun j : Fin k => ⟨j.val, by omega⟩) (fun j1 j2 h => Fin.ext (Fin.mk.inj h))
      (fun r : Fin (k - 1) => ys[r.val]'(by omega))
      (fun r1 r2 h => Fin.ext (Fin.mk.inj
        (List.nodup_iff_injective_getElem.mp hys_nodup (a₁ := ⟨r1.val, by omega⟩) (a₂ := ⟨r2.val, by omega⟩) h)))
      (fun r heq => by
        have hmem : ys[r.val]'(by omega) ∈ Y' := Finset.mem_toList.mp (List.getElem_mem _)
        rw [heq] at hmem; exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_insert_self _ _))
      (fun r heq => by
        have hmem : ys[r.val]'(by omega) ∈ Y' := Finset.mem_toList.mp (List.getElem_mem _)
        rw [heq] at hmem; exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      (hcomplete _ _).symm (hcomplete _ _) (fun _ => hcomplete _ _) (fun _ => (hcomplete _ _).symm)
  rw [if_neg hat] at hok
  have hta_lt : t < a := by omega
  by_cases hk_one : k = 1
  · subst hk_one
    let N1 := Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y1)
    let N2 := Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y2)
    have h1 : t ≤ N1.card := hdegY y1; have h2 : t ≤ N2.card := hdegY y2
    have hinter : (N1 ∩ N2).Nonempty := by
      have hu := Finset.card_union_add_card_inter N1 N2
      have hle : (N1 ∪ N2).card ≤ a := by simpa using Finset.card_le_univ (N1 ∪ N2)
      exact Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hinter
    have hx1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2
    have hx2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
    exact walk_of_bipartite_path le_rfl G y1 y2 hy12
      (fun _ => x) (fun i j _ => Fin.ext (by omega))
      (fun r => Fin.elim0 ⟨r.val, by have := r.isLt; omega⟩)
      (fun r => by have := r.isLt; omega)
      (fun r => by have := r.isLt; omega)
      (fun r => by have := r.isLt; omega)
      hx1.symm hx2 (fun r => by have := r.isLt; omega) (fun r => by have := r.isLt; omega)
  have hk2 : 2 ≤ k := by omega
  set q := a - t
  have hcond2 : ¬ (t ≤ 2 + 2 * q ∨ y0 < 2 + 2 * q) := by
    intro hbad; rw [if_pos hbad] at hok; exact Bool.false_ne_true hok
  rw [if_neg hcond2] at hok
  have htq : 2 + 2 * q < t := by omega
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hH1, hH2⟩, _hH3⟩ := hok
  set cap := y0 - t
  set S_tot := q * y0
  set rem := y0 - 2 - 2 * q
  set denom_a := if q = 1 then t - 2 else t - 1
  let miss : Fin a → ℕ := fun x =>
    (Finset.univ.filter fun y : Fin y0 => ¬ G.Adj (Sum.inl x) (Sum.inr y)).card
  have hmiss_cap : ∀ x : Fin a, miss x ≤ cap := fun x => by
    have hd := hdegA x
    have hsplit : (Finset.univ.filter fun y : Fin y0 => G.Adj (Sum.inl x) (Sum.inr y)).card + miss x = y0 := by
      rw [← Finset.card_union_of_disjoint]
      · have : (Finset.univ.filter fun y : Fin y0 => G.Adj (Sum.inl x) (Sum.inr y)) ∪
            (Finset.univ.filter fun y : Fin y0 => ¬ G.Adj (Sum.inl x) (Sum.inr y)) = Finset.univ := by
          ext y; simp [em]
        rw [this, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.disjoint_left]; intro y h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    omega
  have hmiss_sum : ∑ x : Fin a, miss x ≤ S_tot := by
    have hmiss_prod : ∑ x : Fin a, miss x =
        ∑ y : Fin y0, (Finset.univ.filter fun x : Fin a => ¬ G.Adj (Sum.inl x) (Sum.inr y)).card := by
      calc ∑ x : Fin a, miss x
          = ∑ x : Fin a, ∑ y : Fin y0, if ¬ G.Adj (Sum.inl x) (Sum.inr y) then 1 else 0 := by
              refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.sum_boole, Nat.cast_id]
        _ = ∑ y : Fin y0, ∑ x : Fin a, if ¬ G.Adj (Sum.inl x) (Sum.inr y) then 1 else 0 := Finset.sum_comm
        _ = ∑ y : Fin y0, (Finset.univ.filter fun x : Fin a => ¬ G.Adj (Sum.inl x) (Sum.inr y)).card := by
              refine Finset.sum_congr rfl fun y _ => ?_; rw [Finset.sum_boole, Nat.cast_id]
    rw [hmiss_prod]
    have hrow : ∀ y : Fin y0, (Finset.univ.filter fun x : Fin a => ¬ G.Adj (Sum.inl x) (Sum.inr y)).card ≤ q := by
      intro y; have hd := hdegY y
      have hsplit : (Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y)).card +
          (Finset.univ.filter fun x : Fin a => ¬ G.Adj (Sum.inl x) (Sum.inr y)).card = a := by
        rw [← Finset.card_union_of_disjoint]
        · have : (Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y)) ∪
              (Finset.univ.filter fun x : Fin a => ¬ G.Adj (Sum.inl x) (Sum.inr y)) = Finset.univ := by
            ext x; simp [em]
          rw [this, Finset.card_univ, Fintype.card_fin]
        · rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      omega
    calc ∑ y : Fin y0, (Finset.univ.filter fun x : Fin a => ¬ G.Adj (Sum.inl x) (Sum.inr y)).card
        ≤ ∑ _y : Fin y0, q := Finset.sum_le_sum fun y _ => hrow y
      _ = S_tot := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
  let leKey : Fin a → Fin a → Prop := fun x y => miss y < miss x ∨ (miss y = miss x ∧ x.val ≤ y.val)
  have hleKey_trans : ∀ x y z, leKey x y → leKey y z → leKey x z := by
    intro x y z h1 h2; rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, le_trans l1 l2⟩
  have hleKey_antisymm : ∀ x y, leKey x y → leKey y x → x = y := by
    intro x y h1 h2; rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
    · omega
    · omega
    · omega
    · exact Fin.ext (le_antisymm l1 l2)
  have hleKey_total : ∀ x y, leKey x y ∨ leKey y x := by
    intro x y; by_cases hlt : miss y < miss x
    · exact Or.inl (Or.inl hlt)
    · by_cases hgt : miss x < miss y
      · exact Or.inr (Or.inl hgt)
      · rcases le_total x.val y.val with h | h
        · exact Or.inl (Or.inr ⟨by omega, h⟩)
        · exact Or.inr (Or.inr ⟨by omega, h⟩)
  haveI : IsTrans (Fin a) leKey := ⟨hleKey_trans⟩
  haveI : IsAntisymm (Fin a) leKey := ⟨hleKey_antisymm⟩
  haveI : IsTotal (Fin a) leKey := ⟨hleKey_total⟩
  let sortedA : List (Fin a) := (Finset.univ : Finset (Fin a)).sort leKey
  have hsort_len : sortedA.length = a := by rw [Finset.length_sort, Finset.card_univ, Fintype.card_fin]
  have hsort_nodup : sortedA.Nodup := Finset.sort_nodup _ leKey
  have hsort_sorted : sortedA.Pairwise leKey := Finset.pairwise_sort _ leKey
  let ord : Fin a → Fin a := fun p => sortedA[p.val]'(by omega)
  have hord_inj : Function.Injective ord := fun p1 p2 h =>
    Fin.ext (Fin.mk.inj
      (List.nodup_iff_injective_getElem.mp hsort_nodup (a₁ := ⟨p1.val, by omega⟩) (a₂ := ⟨p2.val, by omega⟩) h))
  have hord_bij : Function.Bijective ord :=
    (Fintype.bijective_iff_injective_and_card ord).mpr ⟨hord_inj, rfl⟩
  have hord_mono : ∀ p1 p2 : Fin a, p1.val ≤ p2.val → miss (ord p2) ≤ miss (ord p1) := by
    intro p1 p2 hpq
    by_cases heq : p1.val = p2.val
    · have : p1 = p2 := Fin.ext heq; subst this; exact le_rfl
    · have hrel := (List.pairwise_iff_getElem.mp hsort_sorted) p1.val p2.val (by omega) (by omega) (by omega)
      dsimp only [leKey, ord] at hrel ⊢
      rcases hrel with h | ⟨h, _⟩ <;> omega
  have hord_sum : ∑ p : Fin a, miss (ord p) ≤ S_tot := by
    have heq : ∑ p : Fin a, miss (ord p) = ∑ x : Fin a, miss x :=
      Fintype.sum_bijective ord hord_bij _ _ (fun _ => rfl)
    rw [heq]; exact hmiss_sum
  have hprefix_sum : ∀ (lo hi : ℕ) (hlo1 : 1 ≤ lo) (hlohi : lo < hi) (hhi_a : hi ≤ a),
      lo * miss (ord ⟨lo - 1, by omega⟩) + (hi - lo) * miss (ord ⟨hi - 1, by omega⟩) ≤ S_tot := by
    intro lo hi hlo1 hlohi hhi_a
    let S1 := Finset.univ.filter fun p : Fin a => p.val < lo
    let S2 := Finset.univ.filter fun p : Fin a => lo ≤ p.val ∧ p.val < hi
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hc1 : S1.card = lo := by
      conv_rhs => rw [← Finset.card_range lo]
      refine Finset.card_bij (fun p _ => p.val) (fun p hp => Finset.mem_range.mpr (mem_filter.mp hp).2)
        (fun _ _ _ _ h => Fin.ext h) (fun r hr => ⟨⟨r, by rw [Finset.mem_range] at hr; omega⟩,
          mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
    have hc2 : S2.card = hi - lo := by
      conv_rhs => rw [← Nat.card_Ico lo hi]
      refine Finset.card_bij (fun p _ => p.val) (fun p hp => Finset.mem_Ico.mpr (mem_filter.mp hp).2)
        (fun _ _ _ _ h => Fin.ext h) (fun r hr => ⟨⟨r, by have := (Finset.mem_Ico.mp hr).2; omega⟩,
          mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hr⟩, rfl⟩)
    have hs1 : lo * miss (ord ⟨lo - 1, by omega⟩) ≤ ∑ p ∈ S1, miss (ord p) := by
      calc lo * miss (ord ⟨lo - 1, by omega⟩)
          = ∑ _p ∈ S1, miss (ord ⟨lo - 1, by omega⟩) := by rw [Finset.sum_const, hc1, smul_eq_mul]
        _ ≤ ∑ p ∈ S1, miss (ord p) := Finset.sum_le_sum fun p hp =>
            hord_mono p ⟨lo - 1, by omega⟩ (by have := (mem_filter.mp hp).2; dsimp; omega)
    have hs2 : (hi - lo) * miss (ord ⟨hi - 1, by omega⟩) ≤ ∑ p ∈ S2, miss (ord p) := by
      calc (hi - lo) * miss (ord ⟨hi - 1, by omega⟩)
          = ∑ _p ∈ S2, miss (ord ⟨hi - 1, by omega⟩) := by rw [Finset.sum_const, hc2, smul_eq_mul]
        _ ≤ ∑ p ∈ S2, miss (ord p) := Finset.sum_le_sum fun p hp =>
            hord_mono p ⟨hi - 1, by omega⟩ (by have := (mem_filter.mp hp).2; dsimp; omega)
    have hsub : ∑ p ∈ S1 ∪ S2, miss (ord p) ≤ ∑ p : Fin a, miss (ord p) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    rw [Finset.sum_union hdisj] at hsub
    omega
  have hex_i1 : ∃ i1 : ℕ, ∃ (_ : t ≤ i1) (_ : i1 ≤ a), G.Adj (Sum.inl (ord ⟨i1 - 1, by omega⟩)) (Sum.inr y1) := by
    by_contra hnot; push Not at hnot
    let N1 := Finset.univ.filter fun p : Fin a => G.Adj (Sum.inl (ord p)) (Sum.inr y1)
    have hN1_card : t ≤ N1.card := by
      have heq : N1.card = (Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y1)).card := by
        refine Finset.card_bij (fun p _ => ord p) ?_ (fun p1 _ p2 _ h => hord_inj h) ?_
        · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
        · intro x hx; obtain ⟨p, rfl⟩ := hord_bij.2 x
          exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩
      rw [heq]; exact hdegY y1
    have hsub : N1 ⊆ Finset.univ.filter fun p : Fin a => p.val < t - 1 := by
      intro p hp; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      have hbad := hnot (p.val + 1) (by omega) (by omega)
      have hpeq : (⟨p.val + 1 - 1, by omega⟩ : Fin a) = p := Fin.ext (by simp)
      rw [hpeq] at hbad; exact hbad (Finset.mem_filter.mp hp).2
    have hle := Finset.card_le_card hsub
    have hfc : (Finset.univ.filter fun p : Fin a => p.val < t - 1).card = t - 1 := by
      conv_rhs => rw [← Finset.card_range (t - 1)]
      refine Finset.card_bij (fun p _ => p.val) (fun p hp => Finset.mem_range.mpr (mem_filter.mp hp).2)
        (fun _ _ _ _ h => Fin.ext h) (fun r hr => ⟨⟨r, by rw [Finset.mem_range] at hr; omega⟩,
          mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
    omega
  obtain ⟨i1, hi1_lo, hi1_hi, hi1_adj⟩ := hex_i1
  have hex_i2 : ∃ i2 : ℕ, ∃ (_ : t - 1 ≤ i2) (_ : i2 ≤ a), i2 ≠ i1 ∧ G.Adj (Sum.inl (ord ⟨i2 - 1, by omega⟩)) (Sum.inr y2) := by
    by_contra hnot; push Not at hnot
    let S2 := Finset.univ.filter fun p : Fin a => G.Adj (Sum.inl (ord p)) (Sum.inr y2)
    let N2 := S2.erase ⟨i1 - 1, by omega⟩
    have hN2_card : t - 1 ≤ N2.card := by
      have heq : S2.card = (Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y2)).card := by
        refine Finset.card_bij (fun p _ => ord p) ?_ (fun p1 _ p2 _ h => hord_inj h) ?_
        · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
        · intro x hx; obtain ⟨p, rfl⟩ := hord_bij.2 x
          exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩
      have hge := hdegY y2
      by_cases hm : (⟨i1 - 1, by omega⟩ : Fin a) ∈ S2
      · have hce : N2.card = S2.card - 1 := Finset.card_erase_of_mem hm; omega
      · have hce : N2 = S2 := Finset.erase_eq_of_notMem hm; rw [hce]; omega
    have hsub : N2 ⊆ Finset.univ.filter fun p : Fin a => p.val < t - 2 := by
      intro p hp; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      have hpne : p.val + 1 ≠ i1 := fun h => (Finset.ne_of_mem_erase hp) (Fin.ext (by dsimp; omega))
      have hbad := hnot (p.val + 1) (by omega) (by omega) hpne
      have hpeq : (⟨p.val + 1 - 1, by omega⟩ : Fin a) = p := Fin.ext (by simp)
      rw [hpeq] at hbad; exact hbad (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2
    have hle := Finset.card_le_card hsub
    have hfc : (Finset.univ.filter fun p : Fin a => p.val < t - 2).card = t - 2 := by
      conv_rhs => rw [← Finset.card_range (t - 2)]
      refine Finset.card_bij (fun p _ => p.val) (fun p hp => Finset.mem_range.mpr (mem_filter.mp hp).2)
        (fun _ _ _ _ h => Fin.ext h) (fun r hr => ⟨⟨r, by rw [Finset.mem_range] at hr; omega⟩,
          mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
    omega
  obtain ⟨i2, hi2_lo, hi2_hi, hi2_ne, hi2_adj⟩ := hex_i2
  let hi_e := max i1 i2
  let lo_e := min i1 i2
  have hhi_e_ge : t ≤ hi_e := le_trans hi1_lo (le_max_left _ _)
  have hlo_e_ge : t - 1 ≤ lo_e := le_min (by omega) hi2_lo
  have hlo_lt_hi : lo_e < hi_e := by dsimp [lo_e, hi_e]; omega
  let Aall := (List.range a).map (fun j => j + 1)
  let avail := Aall.filter (fun x => decide (x ≠ hi_e ∧ x ≠ lo_e))
  let k' := k - 2
  let d0 := (a - 2) - k'
  let remL := avail.drop d0
  have hAall_pw : Aall.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij; simp only [Aall, List.getElem_map, List.getElem_range]; omega
  have hAall_nodup : Aall.Nodup := hAall_pw.imp (fun h => Nat.ne_of_lt h)
  have hAall_mem : ∀ x, x ∈ Aall ↔ 1 ≤ x ∧ x ≤ a := fun x => by
    simp only [Aall, List.mem_map, List.mem_range]
    exact ⟨by rintro ⟨j, hj, rfl⟩; omega, fun ⟨h1, h2⟩ => ⟨x - 1, by omega, by omega⟩⟩
  have havail_pw : avail.Pairwise (· < ·) := hAall_pw.filter _
  have havail_nodup : avail.Nodup := havail_pw.imp (fun h => Nat.ne_of_lt h)
  have havail_len : avail.length = a - 2 := by
    have h1 : avail.toFinset = Aall.toFinset \ {hi_e, lo_e} := by
      ext x; simp only [avail, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
        Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    have hcard := congrArg Finset.card h1
    have hlo_ne : hi_e ≠ lo_e := by omega
    have hhi_le : hi_e ≤ a := max_le hi1_hi hi2_hi
    have hlo_ge1 : 1 ≤ lo_e := le_min (by omega) (by omega)
    rw [List.toFinset_card_of_nodup havail_nodup,
      Finset.card_sdiff_of_subset (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [List.mem_toFinset, hAall_mem]; rcases hx with rfl | rfl <;> omega),
      List.toFinset_card_of_nodup hAall_nodup, Finset.card_pair hlo_ne] at hcard
    have hlen : Aall.length = a := by simp [Aall]
    omega
  have havail_ge : ∀ i (hi : i < avail.length), i + 1 ≤ avail[i] := by
    intro i; induction i with
    | zero =>
      intro hi0
      have hmem := List.mem_filter.mp (List.getElem_mem hi0)
      have := (hAall_mem _).mp hmem.1; omega
    | succ i ih =>
      intro his
      have hlt := (List.pairwise_iff_getElem.mp havail_pw) i (i + 1) (by omega) his (by omega)
      have := ih (by omega); omega
  have hrem_len : remL.length = k' := by simp [remL, havail_len, d0]; omega
  have hrem_pw : remL.Pairwise (· < ·) := havail_pw.drop
  have hrem_nodup : remL.Nodup := hrem_pw.imp (fun h => Nat.ne_of_lt h)
  have hrem_mem : ∀ x ∈ remL, 1 ≤ x ∧ x ≤ a ∧ x ≠ hi_e ∧ x ≠ lo_e := fun x hx => by
    have hmf := List.mem_filter.mp (List.mem_of_mem_drop hx)
    have hA := (hAall_mem x).mp hmf.1
    have hne := of_decide_eq_true hmf.2
    exact ⟨hA.1, hA.2, hne.1, hne.2⟩
  have hrem_ge : ∀ p (hp : p < k'), p + d0 + 1 ≤ remL[p]'(by omega) := by
    intro p hp
    have hget : remL[p]'(by omega) = avail[d0 + p]'(by omega) := by
      simp [remL, List.getElem_drop]
    rw [hget]
    have := havail_ge (d0 + p) (by omega); omega
  -- Explicit zipper function `rawFn : Fin k → ℕ`!
  let zipIdx (p : ℕ) : ℕ := if p % 2 = 0 then p / 2 else k' - 1 - p / 2
  have hzipIdx_lt : ∀ p, p < k' → zipIdx p < k' := fun p hp => by dsimp [zipIdx]; split_ifs <;> omega
  have hzipIdx_inj : ∀ p1 p2, p1 < k' → p2 < k' → zipIdx p1 = zipIdx p2 → p1 = p2 := by
    intro p1 p2 h1 h2 heq; dsimp [zipIdx] at heq; split_ifs at heq <;> omega
  let rawFn : Fin k → ℕ := fun j =>
    if hj0 : j.val = 0 then hi_e
    else if hje : j.val = k - 1 then lo_e
    else remL[zipIdx (j.val - 1)]'(by have := hzipIdx_lt (j.val - 1) (by omega); omega)
  have hraw_rng : ∀ j : Fin k, 1 ≤ rawFn j ∧ rawFn j ≤ a := by
    intro j; dsimp only [rawFn]; split_ifs
    · dsimp [hi_e]; omega
    · dsimp [lo_e]; omega
    · have hmem := hrem_mem _ (List.getElem_mem (l := remL) (n := zipIdx (j.val - 1))
        (by have := hzipIdx_lt (j.val - 1) (by omega); omega))
      exact ⟨hmem.1, hmem.2.1⟩
  have hraw_inj : Function.Injective rawFn := by
    intro j1 j2 heq
    have h1 := j1.isLt; have h2 := j2.isLt
    dsimp only [rawFn] at heq
    split_ifs at heq with ha1 ha2 hb1 hb2 hc1 hc2
    · exact Fin.ext (by omega)
    · omega
    · have := hrem_mem _ (List.getElem_mem (l := remL) (n := zipIdx (j2.val - 1)) (by have := hzipIdx_lt (j2.val - 1) (by omega); omega)); omega
    · omega
    · exact Fin.ext (by omega)
    · have := hrem_mem _ (List.getElem_mem (l := remL) (n := zipIdx (j2.val - 1)) (by have := hzipIdx_lt (j2.val - 1) (by omega); omega)); omega
    · have := hrem_mem _ (List.getElem_mem (l := remL) (n := zipIdx (j1.val - 1)) (by have := hzipIdx_lt (j1.val - 1) (by omega); omega)); omega
    · have := hrem_mem _ (List.getElem_mem (l := remL) (n := zipIdx (j1.val - 1)) (by have := hzipIdx_lt (j1.val - 1) (by omega); omega)); omega
    · have hidx := (List.Nodup.getElem_inj_iff hrem_nodup).mp heq
      have := hzipIdx_inj (j1.val - 1) (j2.val - 1) (by omega) (by omega) hidx
      exact Fin.ext (by omega)
  have hraw_pair_idx : ∀ (r : ℕ) (hr : r + 1 < k),
      let u := rawFn ⟨r, by omega⟩
      let w := rawFn ⟨r + 1, by omega⟩
      a / 2 ≤ max u w ∧ denom_a + 2 ≤ u + w := by
    intro r hr; dsimp only [rawFn]
    have hda_le : denom_a + 2 ≤ a - 1 := by dsimp [denom_a]; split_ifs <;> omega
    have hda_t1 : denom_a + 2 ≤ t + 1 := by dsimp [denom_a]; split_ifs <;> omega
    by_cases hr0 : r = 0
    · subst hr0
      rw [dif_pos rfl, dif_neg (by omega)]
      by_cases hk2_eq : 1 = k - 1
      · rw [dif_pos hk2_eq]; constructor
        · exact le_trans (by omega : a / 2 ≤ hi_e) (le_max_left _ _)
        · omega
      · rw [dif_neg hk2_eq]
        have hrem1 := (hrem_mem _ (List.getElem_mem (l := remL) (n := zipIdx 0)
          (by have := hzipIdx_lt 0 (by omega); omega))).1
        constructor
        · exact le_trans (by omega : a / 2 ≤ hi_e) (le_max_left _ _)
        · change denom_a + 2 ≤ hi_e + remL[zipIdx 0]'_; omega
    · rw [dif_neg hr0, dif_neg (by omega), dif_neg (by omega)]
      by_cases hre : r + 1 = k - 1
      · rw [dif_pos hre]
        have hge := hrem_ge (zipIdx (r - 1)) (hzipIdx_lt (r - 1) (by omega))
        have hz_ge2 : 2 ≤ remL[zipIdx (r - 1)]'(by have := hzipIdx_lt (r - 1) (by omega); omega) := by
          by_cases hk1_eq : k' = 1
          · have : d0 = a - 3 := by omega
            omega
          · have : r - 1 = k' - 1 := by omega
            have : 1 ≤ zipIdx (r - 1) := by dsimp [zipIdx]; split_ifs <;> omega
            omega
        constructor
        · exact le_trans (by omega : a / 2 ≤ lo_e) (le_max_right _ _)
        · omega
      · rw [dif_neg hre]
        have h1_ge := hrem_ge (zipIdx (r - 1)) (hzipIdx_lt (r - 1) (by omega))
        have h2_ge := hrem_ge (zipIdx (r + 1 - 1)) (hzipIdx_lt (r + 1 - 1) (by omega))
        have hsum_z : zipIdx (r - 1) + zipIdx (r + 1 - 1) ≥ k' - 1 := by
          dsimp [zipIdx]; split_ifs <;> omega
        have hmax_z : 2 * max (zipIdx (r - 1)) (zipIdx (r + 1 - 1)) ≥ k' := by
          dsimp [zipIdx]; split_ifs <;> omega
        have hmax_val : a / 2 ≤ max (remL[zipIdx (r - 1)]'(by have := hzipIdx_lt (r - 1) (by omega); omega))
            (remL[zipIdx (r + 1 - 1)]'(by have := hzipIdx_lt (r + 1 - 1) (by omega); omega)) := by
          have : max (zipIdx (r - 1)) (zipIdx (r + 1 - 1)) + d0 + 1 ≤
              max (remL[zipIdx (r - 1)]'(by have := hzipIdx_lt (r - 1) (by omega); omega))
                (remL[zipIdx (r + 1 - 1)]'(by have := hzipIdx_lt (r + 1 - 1) (by omega); omega)) := by
            rcases le_total (zipIdx (r - 1)) (zipIdx (r + 1 - 1)) with hle | hle
            · rw [max_eq_right hle]; exact le_trans h2_ge (le_max_right _ _)
            · rw [max_eq_left hle]; exact le_trans h1_ge (le_max_left _ _)
          omega
        exact ⟨hmax_val, by omega⟩
  -- Orient `seqFn : Fin k → ℕ` from `i1` to `i2`!
  let seqFn : Fin k → ℕ := fun j =>
    if i2 ≤ i1 then rawFn j else rawFn ⟨k - 1 - j.val, by omega⟩
  have hseq_rng : ∀ j : Fin k, 1 ≤ seqFn j ∧ seqFn j ≤ a := fun j => by
    dsimp only [seqFn]; split_ifs <;> exact hraw_rng _
  have hseq_inj : Function.Injective seqFn := by
    intro j1 j2 heq; dsimp only [seqFn] at heq; split_ifs at heq
    · exact hraw_inj heq
    · have := congrArg Fin.val (hraw_inj heq); dsimp at this; exact Fin.ext (by omega)
  have hseq_first : seqFn ⟨0, by omega⟩ = i1 := by
    dsimp only [seqFn]; split_ifs with h
    · dsimp [rawFn]; exact max_eq_left h
    · dsimp [rawFn]; rw [dif_neg (by omega), dif_pos (by omega)]; exact min_eq_left (by omega)
  have hseq_last : seqFn ⟨k - 1, by omega⟩ = i2 := by
    dsimp only [seqFn]; split_ifs with h
    · dsimp [rawFn]; rw [dif_neg (by omega), dif_pos (by omega)]; exact min_eq_right h
    · dsimp [rawFn]; rw [dif_pos (by omega)]; exact max_eq_right (by omega)
  have hseq_pair_miss : ∀ (r : ℕ) (hr : r + 1 < k),
      miss (ord ⟨seqFn ⟨r, by omega⟩ - 1, by have := hseq_rng ⟨r, by omega⟩; omega⟩) +
      miss (ord ⟨seqFn ⟨r + 1, by omega⟩ - 1, by have := hseq_rng ⟨r + 1, by omega⟩; omega⟩) ≤ rem := by
    intro r hr
    set u := seqFn ⟨r, by omega⟩
    set w := seqFn ⟨r + 1, by omega⟩
    have hu := hseq_rng ⟨r, by omega⟩
    have hw := hseq_rng ⟨r + 1, by omega⟩
    have huw_ne : u ≠ w := fun h => by
      have := congrArg Fin.val (hseq_inj h); dsimp at this; omega
    have hidx : a / 2 ≤ max u w ∧ denom_a + 2 ≤ u + w := by
      dsimp only [u, w, seqFn]; split_ifs
      · exact hraw_pair_idx r hr
      · have hrev := hraw_pair_idx (k - 2 - r) (by omega)
        have h1 : rawFn ⟨k - 1 - r, by omega⟩ = rawFn ⟨k - 2 - r + 1, by omega⟩ :=
          congrArg rawFn (Fin.ext (by dsimp; omega))
        have h2 : rawFn ⟨k - 1 - (r + 1), by omega⟩ = rawFn ⟨k - 2 - r, by omega⟩ :=
          congrArg rawFn (Fin.ext (by dsimp; omega))
        refine ⟨?_, ?_⟩
        · rw [h1, h2, max_comm]; exact hrev.1
        · rw [h1, h2, Nat.add_comm (rawFn _)]; exact hrev.2
    set lo := min u w
    set hi := max u w
    have hlo1 : 1 ≤ lo := le_min hu.1 hw.1
    have hlohi : lo < hi := by dsimp [lo, hi]; omega
    have hhi_a : hi ≤ a := max_le hu.2 hw.2
    have hsum_lh : denom_a + 2 ≤ lo + hi := by dsimp [lo, hi]; omega
    have hbound := zh_pair_bound_alg ht2 hta_lt h2ta hy0 ha6 htq hH1 hH2 hlo1 hlohi hhi_a hidx.1 hsum_lh
      (hord_mono ⟨lo - 1, by omega⟩ ⟨hi - 1, by omega⟩ (by dsimp; omega))
      (hmiss_cap _) (hprefix_sum lo hi hlo1 hlohi hhi_a)
    rcases le_total u w with hle | hle
    · have hlo_eq : lo = u := min_eq_left hle
      have hhi_eq : hi = w := max_eq_right hle
      simpa [hlo_eq, hhi_eq] using hbound
    · have hlo_eq : lo = w := min_eq_right hle
      have hhi_eq : hi = u := max_eq_left hle
      rw [Nat.add_comm]; simpa [hlo_eq, hhi_eq] using hbound
  let v : Fin k → Fin a := fun j => ord ⟨seqFn j - 1, by have := hseq_rng j; omega⟩
  have hv_inj : Function.Injective v := fun j1 j2 heq => by
    have hfin := congrArg Fin.val (hord_inj heq); dsimp at hfin
    have h1 := hseq_rng j1; have h2 := hseq_rng j2
    exact hseq_inj (by omega)
  let Y' : Finset (Fin y0) := Finset.univ \ {y1, y2}
  have hY'card : Y'.card = y0 - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, Finset.card_pair hy12]
  let C : Fin (k - 1) → Finset (Fin y0) := fun r =>
    Y'.filter fun y => G.Adj (Sum.inl (v ⟨r.val, by omega⟩)) (Sum.inr y) ∧
                       G.Adj (Sum.inl (v ⟨r.val + 1, by omega⟩)) (Sum.inr y)
  have hC_card : ∀ r : Fin (k - 1), 2 * q ≤ (C r).card := by
    intro r
    have hr := r.isLt
    have hmw : miss (v ⟨r.val, by omega⟩) + miss (v ⟨r.val + 1, by omega⟩) ≤ rem :=
      hseq_pair_miss r.val (by omega)
    let M1 := Finset.univ.filter fun y : Fin y0 => ¬ G.Adj (Sum.inl (v ⟨r.val, by omega⟩)) (Sum.inr y)
    let M2 := Finset.univ.filter fun y : Fin y0 => ¬ G.Adj (Sum.inl (v ⟨r.val + 1, by omega⟩)) (Sum.inr y)
    have hsub : Y' ⊆ C r ∪ M1 ∪ M2 := by
      intro y hy; simp only [C, M1, M2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases ha1 : G.Adj (Sum.inl (v ⟨r.val, by omega⟩)) (Sum.inr y)
      · by_cases ha2 : G.Adj (Sum.inl (v ⟨r.val + 1, by omega⟩)) (Sum.inr y)
        · left; left; exact ⟨hy, ha1, ha2⟩
        · right; exact ha2
      · left; right; exact ha1
    have hle := Finset.card_le_card hsub
    have hu1 := Finset.card_union_le (C r ∪ M1) M2
    have hu2 := Finset.card_union_le (C r) M1
    have hM1 : M1.card = miss (v ⟨r.val, by omega⟩) := rfl
    have hM2 : M2.card = miss (v ⟨r.val + 1, by omega⟩) := rfl
    omega
  have hHall : ∀ I : Finset (Fin (k - 1)), I.card ≤ (I.biUnion C).card := by
    intro I
    by_cases hI0 : I = ∅
    · subst hI0; simp
    · by_cases hsmall : I.card ≤ 2 * q
      · obtain ⟨r0, hr0⟩ := Finset.nonempty_iff_ne_empty.mpr hI0
        exact le_trans hsmall (le_trans (hC_card r0)
          (Finset.card_le_card (Finset.subset_biUnion_of_mem C hr0)))
      · have hY'sub : Y' ⊆ I.biUnion C := by
          intro y hy
          let BadX : Finset (Fin a) := Finset.univ.filter fun x : Fin a => ¬ G.Adj (Sum.inl x) (Sum.inr y)
          have hBadX_le : BadX.card ≤ q := by
            have hd := hdegY y
            have hsplit : (Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y)).card + BadX.card = a := by
              rw [← Finset.card_union_of_disjoint]
              · have : (Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y)) ∪ BadX = Finset.univ := by
                  ext x; simp [BadX, em]
                rw [this, Finset.card_univ, Fintype.card_fin]
              · rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
            omega
          let BadR1 := I.filter fun r => v ⟨r.val, by omega⟩ ∈ BadX
          let BadR2 := I.filter fun r => v ⟨r.val + 1, by omega⟩ ∈ BadX
          have hB1 : BadR1.card ≤ BadX.card :=
            Finset.card_le_card_of_injOn (fun r => v ⟨r.val, by omega⟩)
              (fun r hr => Finset.mem_coe.mpr (Finset.mem_filter.mp hr).2)
              (fun r1 _ r2 _ heq => Fin.ext (by have := congrArg Fin.val (hv_inj heq); simpa using this))
          have hB2 : BadR2.card ≤ BadX.card :=
            Finset.card_le_card_of_injOn (fun r => v ⟨r.val + 1, by omega⟩)
              (fun r hr => Finset.mem_coe.mpr (Finset.mem_filter.mp hr).2)
              (fun r1 _ r2 _ heq => Fin.ext (by have := congrArg Fin.val (hv_inj heq); dsimp at this; omega))
          have hne_good : (I \ (BadR1 ∪ BadR2)).Nonempty := by
            have hle_u : (BadR1 ∪ BadR2).card ≤ 2 * q := le_trans (Finset.card_union_le _ _) (by omega)
            have hle_s : I.card ≤ (I \ (BadR1 ∪ BadR2)).card + (BadR1 ∪ BadR2).card := by
              have := Finset.card_sdiff_add_card_inter I (BadR1 ∪ BadR2)
              have := Finset.card_le_card (Finset.inter_subset_right (s₁ := I) (s₂ := BadR1 ∪ BadR2))
              omega
            exact Finset.card_pos.mp (by omega)
          obtain ⟨r, hr⟩ := hne_good
          have hrI := (Finset.mem_sdiff.mp hr).1
          have hrNot := (Finset.mem_sdiff.mp hr).2
          have h1 : G.Adj (Sum.inl (v ⟨r.val, by omega⟩)) (Sum.inr y) := by
            by_contra hna; apply hrNot; exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hrI, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hna⟩⟩)
          have h2 : G.Adj (Sum.inl (v ⟨r.val + 1, by omega⟩)) (Sum.inr y) := by
            by_contra hna; apply hrNot; exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hrI, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hna⟩⟩)
          exact Finset.mem_biUnion.mpr ⟨r, hrI, Finset.mem_filter.mpr ⟨hy, h1, h2⟩⟩
        have hI_le : I.card ≤ k - 1 := by simpa using Finset.card_le_univ I
        exact le_trans (by omega : I.card ≤ Y'.card) (Finset.card_le_card hY'sub)
  obtain ⟨u, hu_inj, hu_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective C).mp hHall
  refine walk_of_bipartite_path hk1 G y1 y2 hy12 v hv_inj u hu_inj ?_ ?_ ?_ ?_ ?_ ?_
  · intro r heq
    have hY := (Finset.mem_filter.mp (hu_mem r)).1
    rw [heq] at hY; exact (Finset.mem_sdiff.mp hY).2 (Finset.mem_insert_self _ _)
  · intro r heq
    have hY := (Finset.mem_filter.mp (hu_mem r)).1
    rw [heq] at hY; exact (Finset.mem_sdiff.mp hY).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · dsimp only [v]; simp only [hseq_first]; exact hi1_adj.symm
  · dsimp only [v]; simp only [hseq_last]; exact hi2_adj
  · intro r; exact (Finset.mem_filter.mp (hu_mem r)).2.1
  · intro r; exact (Finset.mem_filter.mp (hu_mem r)).2.2.symm

lemma zhFastPureT1_induced {aR yR t : ℕ}
    (G : SimpleGraph (Fin aR ⊕ Fin yR))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (H : Finset (Fin aR ⊕ Fin yR))
    (hdeg : ∀ v ∈ H, t ≤ (H.filter (G.Adj v)).card)
    (hok : zhFastPureT1 (H.filter (fun v => v.isLeft)).card t (H.filter (fun v => v.isRight)).card = true)
    (y1 y2 : Fin aR ⊕ Fin yR) (hy1 : y1 ∈ H) (hy2 : y2 ∈ H)
    (hy1R : y1.isRight) (hy2R : y2.isRight) (hy12 : y1 ≠ y2)
    (k : ℕ) (hk1 : 1 ≤ k) (hka : k ≤ (H.filter (fun v => v.isLeft)).card) :
    ∃ P : G.Walk y1 y2, P.IsPath ∧ P.length = 2 * k := by
  let HL := H.filter (fun v => v.isLeft)
  let HR := H.filter (fun v => v.isRight)
  set a := HL.card
  set y0 := HR.card
  let eL : Fin a ≃ {v : Fin aR ⊕ Fin yR // v ∈ HL} := (Fintype.equivFinOfCardEq (by simp [a])).symm
  let eR : Fin y0 ≃ {v : Fin aR ⊕ Fin yR // v ∈ HR} := (Fintype.equivFinOfCardEq (by simp [y0])).symm
  let emb : Fin a ⊕ Fin y0 → Fin aR ⊕ Fin yR := fun s =>
    match s with
    | Sum.inl x => (eL x).1
    | Sum.inr y => (eR y).1
  have hemb_inj : Function.Injective emb := by
    intro s1 s2 heq
    cases s1 with
    | inl x1 =>
      cases s2 with
      | inl x2 => exact congrArg Sum.inl (eL.injective (Subtype.ext heq))
      | inr y2' =>
        have h1 := (mem_filter.mp (eL x1).2).2
        have h2 := (mem_filter.mp (eR y2').2).2
        dsimp only [emb] at heq; rw [heq] at h1
        rcases hv : (eR y2').1 with x | y <;> rw [hv] at h1 h2 <;> simp at h1 h2
    | inr y1' =>
      cases s2 with
      | inl x2 =>
        have h1 := (mem_filter.mp (eR y1').2).2
        have h2 := (mem_filter.mp (eL x2).2).2
        dsimp only [emb] at heq; rw [heq] at h1
        rcases hv : (eL x2).1 with x | y <;> rw [hv] at h1 h2 <;> simp at h1 h2
      | inr y2' => exact congrArg Sum.inr (eR.injective (Subtype.ext heq))
  let GH : SimpleGraph (Fin a ⊕ Fin y0) :=
    { Adj := fun u v => G.Adj (emb u) (emb v)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  have hdegA : ∀ x : Fin a, t ≤ (Finset.univ.filter fun y : Fin y0 => GH.Adj (Sum.inl x) (Sum.inr y)).card := by
    intro x
    have hxH : (eL x).1 ∈ H := (mem_filter.mp (eL x).2).1
    have hxL : (eL x).1.isLeft := (mem_filter.mp (eL x).2).2
    have hcard_eq : (H.filter (G.Adj (eL x).1)).card =
        (Finset.univ.filter fun y : Fin y0 => GH.Adj (Sum.inl x) (Sum.inr y)).card := by
      refine Finset.card_bij (fun w hw => eR.symm ⟨w, mem_filter.mpr ⟨(mem_filter.mp hw).1, ?_⟩⟩) ?_ ?_ ?_
      · rcases hbip _ _ (mem_filter.mp hw).2 with ⟨_, hR⟩ | ⟨hR, _⟩
        · exact hR
        · rcases hv : (eL x).1 with i | j <;> rw [hv] at hxL hR <;> simp at hxL hR
      · intro w hw; simp only [mem_filter, mem_univ, true_and, GH, emb, Equiv.apply_symm_apply]
        exact (mem_filter.mp hw).2
      · intro w1 _ w2 _ heq
        have := congrArg Subtype.val (eR.symm.injective heq); exact this
      · intro y hy
        have hadj : G.Adj (eL x).1 (eR y).1 := (mem_filter.mp hy).2
        exact ⟨(eR y).1, mem_filter.mpr ⟨(mem_filter.mp (eR y).2).1, hadj⟩, by simp⟩
    rw [← hcard_eq]; exact hdeg _ hxH
  have hdegY : ∀ y : Fin y0, t ≤ (Finset.univ.filter fun x : Fin a => GH.Adj (Sum.inl x) (Sum.inr y)).card := by
    intro y
    have hyH : (eR y).1 ∈ H := (mem_filter.mp (eR y).2).1
    have hyR : (eR y).1.isRight := (mem_filter.mp (eR y).2).2
    have hcard_eq : (H.filter (G.Adj (eR y).1)).card =
        (Finset.univ.filter fun x : Fin a => GH.Adj (Sum.inl x) (Sum.inr y)).card := by
      refine Finset.card_bij (fun w hw => eL.symm ⟨w, mem_filter.mpr ⟨(mem_filter.mp hw).1, ?_⟩⟩) ?_ ?_ ?_
      · rcases hbip _ _ (mem_filter.mp hw).2 with ⟨hL, _⟩ | ⟨_, hL⟩
        · rcases hv : (eR y).1 with i | j <;> rw [hv] at hyR hL <;> simp at hyR hL
        · exact hL
      · intro w hw; simp only [mem_filter, mem_univ, true_and, GH, emb, Equiv.apply_symm_apply]
        exact (mem_filter.mp hw).2.symm
      · intro w1 _ w2 _ heq
        have := congrArg Subtype.val (eL.symm.injective heq); exact this
      · intro x hx
        have hadj : G.Adj (eL x).1 (eR y).1 := (mem_filter.mp hx).2
        exact ⟨(eL x).1, mem_filter.mpr ⟨(mem_filter.mp (eL x).2).1, hadj.symm⟩, by simp⟩
    rw [← hcard_eq]; exact hdeg _ hyH
  let i1 : Fin y0 := eR.symm ⟨y1, mem_filter.mpr ⟨hy1, hy1R⟩⟩
  let i2 : Fin y0 := eR.symm ⟨y2, mem_filter.mpr ⟨hy2, hy2R⟩⟩
  have hi12 : i1 ≠ i2 := fun h => hy12 (congrArg Subtype.val (eR.symm.injective h))
  obtain ⟨P, hPp, hPl⟩ := zhFastPureT1_sound hok GH hdegA hdegY i1 i2 hi12 k hk1 hka
  let hom : GH →g G := ⟨emb, fun h => h⟩
  have he1 : emb (Sum.inr i1) = y1 := by simp [emb, i1]
  have he2 : emb (Sum.inr i2) = y2 := by simp [emb, i2]
  refine ⟨(P.map hom).copy he1 he2, ?_, by simp [hPl]⟩
  rw [SimpleGraph.Walk.isPath_copy, SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
  exact hPp.support_nodup.map hemb_inj

lemma zhFastPureT1_linear {a t ylo yhi y : ℕ}
    (hlo : zhFastPureT1 a t ylo = true) (hhi : zhFastPureT1 a t yhi = true)
    (h1 : ylo ≤ y) (h2 : y ≤ yhi) :
    zhFastPureT1 a t y = true := by
  unfold zhFastPureT1 at hlo hhi ⊢
  have hc1 : 2 ≤ t ∧ t ≤ a ∧ a < 2 * t ∧ a + 1 ≤ ylo ∧ 6 ≤ a := by
    by_contra h; rw [if_pos h] at hlo; exact Bool.false_ne_true hlo
  have hc2 : 2 ≤ t ∧ t ≤ a ∧ a < 2 * t ∧ a + 1 ≤ yhi ∧ 6 ≤ a := by
    by_contra h; rw [if_pos h] at hhi; exact Bool.false_ne_true hhi
  rw [if_neg (not_not.mpr hc1)] at hlo
  rw [if_neg (not_not.mpr hc2)] at hhi
  rw [if_neg (not_not.mpr ⟨hc1.1, hc1.2.1, hc1.2.2.1, by omega, hc1.2.2.2.2⟩)]
  by_cases hat : a = t
  · rw [if_pos hat]
  · rw [if_neg hat] at hlo hhi ⊢
    set q := a - t
    have hq1 : ¬ (t ≤ 2 + 2 * q ∨ ylo < 2 + 2 * q) := by
      intro h; rw [if_pos h] at hlo; exact Bool.false_ne_true hlo
    have hq2 : ¬ (t ≤ 2 + 2 * q ∨ yhi < 2 + 2 * q) := by
      intro h; rw [if_pos h] at hhi; exact Bool.false_ne_true hhi
    rw [if_neg hq1] at hlo
    rw [if_neg hq2] at hhi
    rw [if_neg (by omega : ¬ (t ≤ 2 + 2 * q ∨ y < 2 + 2 * q))]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlo hhi ⊢
    obtain ⟨⟨ha1, hb1⟩, hc1'⟩ := hlo
    obtain ⟨⟨ha2, hb2⟩, hc2'⟩ := hhi
    have hlin_aux : ∀ (c A B : ℕ), c * ylo ≤ A * (ylo - B) → c * yhi ≤ A * (yhi - B) →
        B ≤ ylo → B ≤ y → c * y ≤ A * (y - B) := by
      intro c A B hlo_b hhi_b hB1 hBy
      have hs1 : A * (ylo - B) + A * B = A * ylo := by rw [← Nat.mul_add]; congr 1; omega
      have hs2 : A * (yhi - B) + A * B = A * yhi := by rw [← Nat.mul_add]; congr 1; omega
      have hs3 : A * (y - B) + A * B = A * y := by rw [← Nat.mul_add]; congr 1; omega
      by_cases hcA : c ≤ A
      · have hdiff : (A - c) * ylo ≤ (A - c) * y := Nat.mul_le_mul_left (A - c) h1
        have hmul1 : (A - c) * ylo + c * ylo = A * ylo := by rw [← Nat.add_mul]; congr 1; omega
        have hmul2 : (A - c) * y + c * y = A * y := by rw [← Nat.add_mul]; congr 1; omega
        omega
      · have hdiff : (c - A) * y ≤ (c - A) * yhi := Nat.mul_le_mul_left (c - A) h2
        have hmul1 : (c - A) * y + A * y = c * y := by rw [← Nat.add_mul]; congr 1; omega
        have hmul2 : (c - A) * yhi + A * yhi = c * yhi := by rw [← Nat.add_mul]; congr 1; omega
        omega
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have : (q - 1) * y ≤ (q - 1) * yhi := Nat.mul_le_mul_left (q - 1) h2
      omega
    · simpa [Nat.mul_assoc, Nat.sub_sub] using
        hlin_aux (2 * q) (a / 2) (2 + 2 * q) (by simpa [Nat.mul_assoc, Nat.sub_sub] using hb1)
          (by simpa [Nat.mul_assoc, Nat.sub_sub] using hb2) (by omega) (by omega)
    · simpa [Nat.sub_sub] using
        hlin_aux q ((t - 2) / 2) (2 + 2 * q) (by simpa [Nat.sub_sub] using hc1')
          (by simpa [Nat.sub_sub] using hc2') (by omega) (by omega)

lemma zhYInterval_sound {a t aR y : ℕ}
    (h1 : (zhYInterval a t aR).1 ≤ y) (h2 : y ≤ (zhYInterval a t aR).2) :
    zhFastPureT1 a t y = true := by
  unfold zhYInterval at h1 h2
  by_cases hcond : ¬ (2 ≤ t ∧ t ≤ a ∧ a < 2 * t ∧ 6 ≤ a)
  · rw [if_pos hcond] at h1 h2; dsimp at h1 h2; omega
  rw [if_neg hcond] at h1 h2
  push Not at hcond
  by_cases hat : a = t
  · rw [if_pos hat] at h1 h2; dsimp at h1 h2
    unfold zhFastPureT1
    rw [if_neg (by omega), if_pos hat]
  rw [if_neg hat] at h1 h2
  set q := a - t
  by_cases htq : t ≤ 2 + 2 * q
  · rw [if_pos htq] at h1 h2; dsimp at h1 h2; omega
  rw [if_neg htq] at h1 h2
  by_cases hc0 : a / 2 ≤ 2 * q ∨ (t - 2) / 2 ≤ q
  · rw [if_pos hc0] at h1 h2; dsimp at h1 h2; omega
  rw [if_neg hc0] at h1 h2
  set c1 := a / 2 - 2 * q
  set c2 := (t - 2) / 2 - q
  set y1 := ((a / 2) * (2 + 2 * q) + c1 - 1) / c1
  set y2 := (((t - 2) / 2) * (2 + 2 * q) + c2 - 1) / c2
  set y_lo := max (a + 1) (max y1 y2)
  set denom_a := if q = 1 then t - 2 else t - 1
  set rhs_a := denom_a * (t - 2 - 2 * q)
  by_cases hrhs : rhs_a < t
  · rw [if_pos hrhs] at h1 h2; dsimp at h1 h2; omega
  rw [if_neg hrhs] at h1 h2; dsimp at h1 h2
  have hc1_pos : 0 < c1 := by omega
  have hc2_pos : 0 < c2 := by omega
  have hy_a1 : a + 1 ≤ y := le_trans (le_max_left _ _) h1
  have hy_y1 : y1 ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h1
  have hy_y2 : y2 ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h1
  have hB1 : (a / 2) * (2 + 2 * q) ≤ c1 * y := by
    have hdiv := Nat.div_add_mod ((a / 2) * (2 + 2 * q) + c1 - 1) c1
    have hmod := Nat.mod_lt ((a / 2) * (2 + 2 * q) + c1 - 1) hc1_pos
    have hsub : ((a / 2) * (2 + 2 * q) + c1 - 1) + 1 = (a / 2) * (2 + 2 * q) + c1 := by omega
    have hy1_eq : c1 * y1 + ((a / 2) * (2 + 2 * q) + c1 - 1) % c1 = (a / 2) * (2 + 2 * q) + c1 - 1 := hdiv
    nlinarith
  have hB2 : ((t - 2) / 2) * (2 + 2 * q) ≤ c2 * y := by
    have hdiv := Nat.div_add_mod (((t - 2) / 2) * (2 + 2 * q) + c2 - 1) c2
    have hmod := Nat.mod_lt (((t - 2) / 2) * (2 + 2 * q) + c2 - 1) hc2_pos
    have hsub : (((t - 2) / 2) * (2 + 2 * q) + c2 - 1) + 1 = ((t - 2) / 2) * (2 + 2 * q) + c2 := by omega
    have hy2_eq : c2 * y2 + (((t - 2) / 2) * (2 + 2 * q) + c2 - 1) % c2 = ((t - 2) / 2) * (2 + 2 * q) + c2 - 1 := hdiv
    nlinarith
  have hB0 : (q - 1) * y + t ≤ rhs_a := by
    by_cases hq1 : q = 1
    · rw [hq1]; simp; omega
    · rw [if_neg hq1] at h2
      have hy_div : y ≤ (rhs_a - t) / (q - 1) := le_trans h2 (min_le_right _ _)
      have hmul := (Nat.le_div_iff_mul_le (by omega : 0 < q - 1)).mp hy_div
      have hsub : (rhs_a - t) + t = rhs_a := by omega
      nlinarith
  have hc1_eq : c1 + 2 * q = a / 2 := by omega
  have hc2_eq : c2 + q = (t - 2) / 2 := by omega
  unfold zhFastPureT1
  rw [if_neg (by omega), if_neg hat, if_neg (by omega)]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact hB0
  · have h1' : 2 * q * y + (a / 2) * (2 + 2 * q) ≤ (a / 2) * y := by
      have hmul_c : c1 * y + 2 * q * y = (a / 2) * y := by rw [← Nat.add_mul, hc1_eq]
      omega
    have hmul : (a / 2) * (y - 2 - 2 * q) + (a / 2) * (2 + 2 * q) = (a / 2) * y := by
      rw [← Nat.mul_add]; congr 1; omega
    change 2 * q * y ≤ a / 2 * (y - 2 - 2 * q); omega
  · have h1' : q * y + ((t - 2) / 2) * (2 + 2 * q) ≤ ((t - 2) / 2) * y := by
      have hmul_c : c2 * y + q * y = ((t - 2) / 2) * y := by rw [← Nat.add_mul, hc2_eq]
      omega
    have hmul : ((t - 2) / 2) * (y - 2 - 2 * q) + ((t - 2) / 2) * (2 + 2 * q) = ((t - 2) / 2) * y := by
      rw [← Nat.mul_add]; congr 1; omega
    change q * y ≤ (t - 2) / 2 * (y - 2 - 2 * q); omega

lemma zhAllA_sound {m t aR a y : ℕ}
    (hm : 1 ≤ m) (hok : zhAllA m t aR = true) (hta : t ≤ a) (ham : a ≤ m - 1)
    (hy1 : a + 1 ≤ y) (hy2 : y ≤ aR) :
    zhFastPureT1 a t y = true := by
  unfold zhAllA at hok
  have hmem : a - t ∈ List.range (m - t) := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp hok (a - t) hmem
  dsimp only at h1
  have haeq : t + (a - t) = a := by omega
  rw [haeq, if_pos (by omega)] at h1
  simp only [Bool.and_eq_true] at h1
  exact zhFastPureT1_linear h1.1 h1.2 hy1 hy2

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

/-! === Part 3B: `checkCase1R1_sound` and `checkC1ModeR1_sound` -/

lemma foldl_wsScanR1_spec (m d W aR : ℕ) (ts : List ℕ) (cA0 cYm0 cYz0 : ℕ) (hYz_le : cYz0 ≤ cYm0) :
    let step : (ℕ × ℕ × ℕ × List (ℕ × ℕ)) → ℕ → (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := fun st t =>
      let cA := min st.1 (m0OfF (getF m d (t - 1) false) W)
      let cYm := min st.2.1 (m0OfF (getF m d (t - 2) false) W)
      let cYz0' := min st.2.2.1 cYm
      let cYz := if zhAllA m t aR then min cYz0' (m0OfF (getZhF m d t) W) else cYz0'
      (cA, cYm, cYz, st.2.2.2 ++ [(cA, cYz)])
    let res := ts.foldl step (cA0, cYm0, cYz0, [])
    let pairs := res.2.2.2
    pairs.length = ts.length ∧
    (∀ j, j < ts.length → (pairs.getD j (W, W)).1 ≤ cA0 ∧ (pairs.getD j (W, W)).2 ≤ cYz0) ∧
    (∀ j1 j2, j1 ≤ j2 → j2 < ts.length →
      (pairs.getD j2 (W, W)).1 ≤ (pairs.getD j1 (W, W)).1 ∧
      (pairs.getD j2 (W, W)).2 ≤ (pairs.getD j1 (W, W)).2) ∧
    (∀ j, j < ts.length →
      ((pairs.getD j (W, W)).1 = cA0 ∨
        ∃ i ≤ j, (pairs.getD j (W, W)).1 = m0OfF (getF m d (ts.getD i 0 - 1) false) W) ∧
      ((pairs.getD j (W, W)).2 = cYz0 ∨
        (∃ i ≤ j, (pairs.getD j (W, W)).2 = m0OfF (getF m d (ts.getD i 0 - 2) false) W) ∨
        (∃ i ≤ j, zhAllA m (ts.getD i 0) aR = true ∧
          (pairs.getD j (W, W)).2 = m0OfF (getZhF m d (ts.getD i 0)) W))) := by
  intro step res pairs
  -- Generalized induction on `ts` tracking invariant on prefix `acc`!
  have hgen : ∀ (l : List ℕ) (a ym yz : ℕ) (acc : List (ℕ × ℕ)),
      yz ≤ ym →
      (∀ p ∈ acc, a ≤ p.1 ∧ yz ≤ p.2) →
      (∀ i1 i2, i1 ≤ i2 → i2 < acc.length →
        (acc.getD i2 (W, W)).1 ≤ (acc.getD i1 (W, W)).1 ∧
        (acc.getD i2 (W, W)).2 ≤ (acc.getD i1 (W, W)).2) →
      let out := l.foldl step (a, ym, yz, acc)
      out.2.2.2.length = acc.length + l.length ∧
      (∀ j < acc.length, out.2.2.2.getD j (W, W) = acc.getD j (W, W)) ∧
      (∀ j, acc.length ≤ j → j < acc.length + l.length →
        (out.2.2.2.getD j (W, W)).1 ≤ a ∧ (out.2.2.2.getD j (W, W)).2 ≤ yz) ∧
      (∀ j1 j2, j1 ≤ j2 → j2 < acc.length + l.length →
        (out.2.2.2.getD j2 (W, W)).1 ≤ (out.2.2.2.getD j1 (W, W)).1 ∧
        (out.2.2.2.getD j2 (W, W)).2 ≤ (out.2.2.2.getD j1 (W, W)).2) ∧
      (∀ j, acc.length ≤ j → j < acc.length + l.length →
        ((out.2.2.2.getD j (W, W)).1 = a ∨
          ∃ i ≤ j - acc.length, (out.2.2.2.getD j (W, W)).1 = m0OfF (getF m d (l.getD i 0 - 1) false) W) ∧
        ((out.2.2.2.getD j (W, W)).2 = yz ∨ (out.2.2.2.getD j (W, W)).2 = ym ∨
          (∃ i ≤ j - acc.length, (out.2.2.2.getD j (W, W)).2 = m0OfF (getF m d (l.getD i 0 - 2) false) W) ∨
          (∃ i ≤ j - acc.length, zhAllA m (l.getD i 0) aR = true ∧
            (out.2.2.2.getD j (W, W)).2 = m0OfF (getZhF m d (l.getD i 0)) W))) := by
    intro l; induction l with
    | nil =>
      intro a ym yz acc _ _ hmono
      refine ⟨by simp, fun _ _ => rfl, fun _ h1 h2 => by simp only [List.length_nil, add_zero] at h2; omega,
        fun j1 j2 h12 h2 => by simp only [List.length_nil, add_zero] at h2; exact hmono j1 j2 h12 h2,
        fun _ h1 h2 => by simp only [List.length_nil, add_zero] at h2; omega⟩
    | cons t rest ih =>
      intro a ym yz acc hyz hacc hmono
      simp only [List.foldl_cons]
      set a' := min a (m0OfF (getF m d (t - 1) false) W)
      set ym' := min ym (m0OfF (getF m d (t - 2) false) W)
      set yz0' := min yz ym'
      set yz' := if zhAllA m t aR then min yz0' (m0OfF (getZhF m d t) W) else yz0'
      have ha'_le : a' ≤ a := min_le_left _ _
      have hyz'_le_yz : yz' ≤ yz := by
        dsimp [yz', yz0']; split_ifs
        · exact le_trans (min_le_left _ _) (min_le_left _ _)
        · exact min_le_left _ _
      have hyz'_le_ym' : yz' ≤ ym' := by
        dsimp [yz', yz0']; split_ifs
        · exact le_trans (min_le_left _ _) (min_le_right _ _)
        · exact min_le_right _ _
      have hacc' : ∀ p ∈ acc ++ [(a', yz')], a' ≤ p.1 ∧ yz' ≤ p.2 := by
        intro p hp; rcases List.mem_append.mp hp with h1 | h2
        · have := hacc p h1; omega
        · simp at h2; subst h2; exact ⟨le_rfl, le_rfl⟩
      have hget_app : ∀ j < acc.length, (acc ++ [(a', yz')]).getD j (W, W) = acc.getD j (W, W) := by
        intro j hj; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
      have hget_last : (acc ++ [(a', yz')]).getD acc.length (W, W) = (a', yz') := by
        simp [List.getD_eq_getElem?_getD]
      have hmono' : ∀ i1 i2, i1 ≤ i2 → i2 < (acc ++ [(a', yz')]).length →
          ((acc ++ [(a', yz')]).getD i2 (W, W)).1 ≤ ((acc ++ [(a', yz')]).getD i1 (W, W)).1 ∧
          ((acc ++ [(a', yz')]).getD i2 (W, W)).2 ≤ ((acc ++ [(a', yz')]).getD i1 (W, W)).2 := by
        intro i1 i2 h12 hi2; simp only [List.length_append, List.length_singleton] at hi2
        by_cases h2 : i2 < acc.length
        · rw [hget_app i1 (by omega), hget_app i2 h2]; exact hmono i1 i2 h12 h2
        · have hi2e : i2 = acc.length := by omega
          subst hi2e; rw [hget_last]
          by_cases h1 : i1 < acc.length
          · rw [hget_app i1 h1]
            have hmem : acc.getD i1 (W, W) ∈ acc := by
              rw [List.getD_eq_getElem _ _ h1]; exact List.getElem_mem h1
            exact ⟨le_trans ha'_le (hacc _ hmem).1, le_trans hyz'_le_yz (hacc _ hmem).2⟩
          · have hi1e : i1 = acc.length := by omega
            subst hi1e; rw [hget_last]; exact ⟨le_rfl, le_rfl⟩
      obtain ⟨hlen, hpref, hle, hmo, hchar⟩ := ih a' ym' yz' (acc ++ [(a', yz')]) hyz'_le_ym' hacc' hmono'
      simp only [List.length_append, List.length_singleton] at hlen hpref hle hmo hchar
      refine ⟨by rw [hlen]; simp only [List.length_cons]; omega,
        fun j hj => by rw [hpref j (by omega), hget_app j hj],
        fun j hj1 hj2 => ?_,
        fun j1 j2 h12 hj2 => by simp only [List.length_cons] at hj2; exact hmo j1 j2 h12 (by omega),
        fun j hj1 hj2 => ?_⟩
      · by_cases hje : j = acc.length
        · subst hje; rw [hpref acc.length (by omega), hget_last]; exact ⟨ha'_le, hyz'_le_yz⟩
        · have := hle j (by omega) (by simp only [List.length_cons] at hj2; omega)
          exact ⟨le_trans this.1 ha'_le, le_trans this.2 hyz'_le_yz⟩
      · by_cases hje : j = acc.length
        · subst hje; rw [hpref acc.length (by omega), hget_last]; dsimp only
          constructor
          · rcases min_choice a (m0OfF (getF m d (t - 1) false) W) with h | h
            · exact Or.inl h
            · exact Or.inr ⟨0, by omega, by simp only [List.getD_cons_zero]; exact h⟩
          · have hyz0_ch : yz0' = yz ∨ yz0' = ym ∨ yz0' = m0OfF (getF m d (t - 2) false) W := by
              rcases min_choice yz ym' with h | h
              · exact Or.inl h
              · rcases min_choice ym (m0OfF (getF m d (t - 2) false) W) with h2 | h2
                · exact Or.inr (Or.inl (h.trans h2))
                · exact Or.inr (Or.inr (h.trans h2))
            by_cases hzh : zhAllA m t aR = true
            · have hyz_eq : yz' = min yz0' (m0OfF (getZhF m d t) W) := if_pos hzh
              rcases min_choice yz0' (m0OfF (getZhF m d t) W) with h | h
              · rw [hyz_eq, h]
                rcases hyz0_ch with h1 | h1 | h1
                · exact Or.inl h1
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr (Or.inl ⟨0, by omega, by simp only [List.getD_cons_zero]; exact h1⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨0, by omega, by simp only [List.getD_cons_zero]; exact hzh,
                  by simp only [List.getD_cons_zero]; rw [hyz_eq]; exact h⟩))
            · have hyz_eq : yz' = yz0' := if_neg hzh
              rw [hyz_eq]
              rcases hyz0_ch with h1 | h1 | h1
              · exact Or.inl h1
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Or.inl ⟨0, by omega, by simp only [List.getD_cons_zero]; exact h1⟩))
        · obtain ⟨hcA, hcY⟩ := hchar j (by omega) (by simp only [List.length_cons] at hj2; omega)
          constructor
          · rcases hcA with h | ⟨i, hi, heq⟩
            · rw [h]
              rcases min_choice a (m0OfF (getF m d (t - 1) false) W) with h1 | h1
              · exact Or.inl h1
              · exact Or.inr ⟨0, by omega, by simp only [List.getD_cons_zero]; exact h1⟩
            · exact Or.inr ⟨i + 1, by omega, by simp only [List.getD_cons_succ]; exact heq⟩
          · rcases hcY with h | h | ⟨i, hi, heq⟩ | ⟨i, hi, hzh, heq⟩
            · rw [h]
              have hyz0_ch : yz0' = yz ∨ yz0' = ym ∨ yz0' = m0OfF (getF m d (t - 2) false) W := by
                rcases min_choice yz ym' with h1 | h1
                · exact Or.inl h1
                · rcases min_choice ym (m0OfF (getF m d (t - 2) false) W) with h2 | h2
                  · exact Or.inr (Or.inl (h1.trans h2))
                  · exact Or.inr (Or.inr (h1.trans h2))
              by_cases hzh : zhAllA m t aR = true
              · have hyz_eq : yz' = min yz0' (m0OfF (getZhF m d t) W) := if_pos hzh
                rcases min_choice yz0' (m0OfF (getZhF m d t) W) with h1 | h1
                · rw [hyz_eq, h1]
                  rcases hyz0_ch with h2 | h2 | h2
                  · exact Or.inl h2
                  · exact Or.inr (Or.inl h2)
                  · exact Or.inr (Or.inr (Or.inl ⟨0, by omega, by simp only [List.getD_cons_zero]; exact h2⟩))
                · exact Or.inr (Or.inr (Or.inr ⟨0, by omega, by simp only [List.getD_cons_zero]; exact hzh,
                    by simp only [List.getD_cons_zero]; rw [hyz_eq]; exact h1⟩))
              · have hyz_eq : yz' = yz0' := if_neg hzh
                rw [hyz_eq]
                rcases hyz0_ch with h2 | h2 | h2
                · exact Or.inl h2
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr (Or.inl ⟨0, by omega, by simp only [List.getD_cons_zero]; exact h2⟩))
            · rw [h]
              rcases min_choice ym (m0OfF (getF m d (t - 2) false) W) with h1 | h1
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Or.inl ⟨0, by omega, by simp only [List.getD_cons_zero]; exact h1⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨i + 1, by omega, by simp only [List.getD_cons_succ]; exact heq⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨i + 1, by omega, by simp only [List.getD_cons_succ]; exact hzh,
                by simp only [List.getD_cons_succ]; exact heq⟩))
  obtain ⟨hlen, _, hle, hmo, hchar⟩ := hgen ts cA0 cYm0 cYz0 [] hYz_le (fun _ h => by simp at h) (fun _ _ _ h => by simp at h)
  simp only [List.length_nil, zero_add, Nat.sub_zero] at hlen hle hmo hchar
  refine ⟨hlen, fun j hj => hle j (Nat.zero_le _) hj, hmo, fun j hj => ?_⟩
  obtain ⟨hA, hY⟩ := hchar j (Nat.zero_le _) hj
  refine ⟨hA, ?_⟩
  rcases hY with h | h | h | h
  · exact Or.inl h
  · exact Or.inl (le_antisymm (hle j (Nat.zero_le _) hj).2 (h ▸ hYz_le))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

lemma checkCase1R1_peel_bound {a0 b0 m d lam W delta1 r t_auto M0_K M0_KY cA0 cY0 mbA mbYz badA badYz : ℕ}
    {ts : List ℕ} {wsPairs : List (ℕ × ℕ)}
    (hm : 10 ≤ m) (hd1 : 1 ≤ d) (hd7 : d ≤ 7) (hdel3 : 3 ≤ delta1) (hdel_lt_m : delta1 < m)
    (ht_auto : t_auto = max delta1 ((m + 2) / 2))
    (hts_len : ts.length = m - t_auto)
    (hts_getD : ∀ j, j < ts.length → ts.getD j 0 = t_auto + j)
    (hr_lt : r < ts.length)
    (hM0K_eq : M0_K = m0OfF (getF m d (delta1 - 1) false) W)
    (hM0KY_eq : M0_KY = m0OfF (getF m d (delta1 - 2) false) W)
    (hM0K_le : M0_K ≤ W) (hM0KY_le : M0_KY ≤ W)
    (hcA0_eq : cA0 = if delta1 < t_auto then min W M0_K else W)
    (hcY0_eq : cY0 = if delta1 < t_auto then min W M0_KY else W)
    (hws_le0 : ∀ j < ts.length, (wsPairs.getD j (W, W)).1 ≤ cA0 ∧ (wsPairs.getD j (W, W)).2 ≤ cY0)
    (hws_mono : ∀ j1 j2, j1 ≤ j2 → j2 < ts.length →
      (wsPairs.getD j2 (W, W)).1 ≤ (wsPairs.getD j1 (W, W)).1 ∧
      (wsPairs.getD j2 (W, W)).2 ≤ (wsPairs.getD j1 (W, W)).2)
    (hws_char : ∀ j < ts.length,
      ((wsPairs.getD j (W, W)).1 = cA0 ∨
        ∃ i ≤ j, (wsPairs.getD j (W, W)).1 = m0OfF (getF m d (ts.getD i 0 - 1) false) W) ∧
      ((wsPairs.getD j (W, W)).2 = cY0 ∨
        (∃ i ≤ j, (wsPairs.getD j (W, W)).2 = m0OfF (getF m d (ts.getD i 0 - 2) false) W) ∨
        (∃ i ≤ j, zhAllA m (ts.getD i 0) (3 * m - 1 - d) = true ∧
          (wsPairs.getD j (W, W)).2 = m0OfF (getZhF m d (ts.getD i 0)) W)))
    (hmbA_b0 : (if delta1 < t_auto then 1000 * (t_auto - 1) + lam * M0_K else 0) ≤ mbA)
    (hmbYz_b0 : (if delta1 < t_auto then 1000 * (t_auto - 1) + lam * M0_KY else 0) ≤ mbYz)
    (hmbA_ge : ∀ j < r, 1000 * (ts.getD (j + 1) 0 - 1) + lam * (wsPairs.getD j (W, W)).1 ≤ mbA)
    (hmbYz_ge : ∀ j < r, 1000 * (ts.getD (j + 1) 0 - 1) + lam * (wsPairs.getD j (W, W)).2 ≤ mbYz)
    (hbadA_eq : badA = if 0 < r then W - (wsPairs.getD (r - 1) (W, W)).1 else if delta1 < t_auto then W - M0_K else 0)
    (hbadYz_eq : badYz = if 0 < r then W - (wsPairs.getD (r - 1) (W, W)).2 else if delta1 < t_auto then W - M0_KY else 0)
    (R : SimpleGraph (Fin a0 ⊕ Fin b0))
    (hbip : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (K : Finset (Fin a0 ⊕ Fin b0))
    (hK_conn : (R.induce (K : Set (Fin a0 ⊕ Fin b0))).Connected)
    (hK_2conn : ∀ x : (K : Set (Fin a0 ⊕ Fin b0)),
      ((R.induce (K : Set (Fin a0 ⊕ Fin b0))).induce {z | z ≠ x}).Connected)
    (hK_deg : ∀ v ∈ K, delta1 ≤ (K.filter (R.Adj v)).card)
    (hKL_le : (K.filter (fun v => v.isLeft)).card ≤ m - 1)
    (hKR_le : (K.filter (fun v => v.isRight)).card ≤ 3 * m - 1 - d)
    (w : Fin a0 ⊕ Fin b0 → ℕ) (hW_le : W ≤ dCSharp m d) (hw_le : ∀ v ∈ K, w v ≤ W)
    (hS_f_side : ∀ (S : Finset (Fin a0 ⊕ Fin b0)) (t k : ℕ),
      S ⊆ K → 3 ≤ t → 1 ≤ k → k ≤ t - 1 →
      (R.induce (S : Set (Fin a0 ⊕ Fin b0))).Connected →
      (∀ x : (S : Set (Fin a0 ⊕ Fin b0)), ((R.induce (S : Set (Fin a0 ⊕ Fin b0))).induce {z | z ≠ x}).Connected) →
      (∀ v ∈ S, t ≤ (S.filter (R.Adj v)).card) →
      ∀ (side : Bool), ∀ x ∈ S.filter (fun v => v.isLeft = side), ∀ y ∈ S.filter (fun v => v.isLeft = side), x ≠ y →
        w y ≤ (getF m d k false).getD (w x) 0)
    (hZH : ∀ a, 3 ≤ a → a ≤ m - 1 → ∀ x ∈ K, ∀ y ∈ K, x ≠ y → x.isLeft = y.isLeft →
      (∀ j : ℕ, 1 ≤ j → j ≤ a → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
      w y ≤ (getZhF m d a).getD (w x) 0)
    (hHj_props : ∀ j ≤ r,
      let Hj := maxCore R K (ts.getD j 0)
      Hj.Nonempty ∧
      ts.getD j 0 ≤ (Hj.filter (fun v => v.isLeft)).card ∧
      ts.getD j 0 ≤ (Hj.filter (fun v => v.isRight)).card ∧
      (R.induce (Hj : Set (Fin a0 ⊕ Fin b0))).Connected ∧
      (∀ x : (Hj : Set (Fin a0 ⊕ Fin b0)),
        ((R.induce (Hj : Set (Fin a0 ⊕ Fin b0))).induce {z | z ≠ x}).Connected)) :
    1000 * bipEdgesIn R K + lam * ∑ v ∈ K, w v ≤
      1000 * bipEdgesIn R (maxCore R K (ts.getD r 0)) + lam * ∑ v ∈ maxCore R K (ts.getD r 0), w v +
        mbYz * (K.card - (maxCore R K (ts.getD r 0)).card) +
        2 * (m - 1 - ts.getD r 0) * (mbA - mbYz) + lam * (badA + badYz) := by
  let H := fun j => maxCore R K (ts.getD j 0)
  have htr_eq : ts.getD r 0 = t_auto + r := hts_getD r hr_lt
  have hH_sub_K : ∀ j, H j ⊆ K := fun j => maxCore_subset R K _
  have hH_anti : ∀ j1 j2, j1 ≤ j2 → j2 < ts.length → H j2 ⊆ H j1 := fun j1 j2 h12 hj2 => by
    apply maxCore_anti R K; rw [hts_getD j1 (by omega), hts_getD j2 hj2]; omega
  have hH_deg : ∀ j, ∀ v ∈ H j, ts.getD j 0 ≤ ((H j).filter (R.Adj v)).card :=
    fun j v hv => maxCore_deg R K _ v hv
  have hW_f : ∀ k, W ≤ (getF m d k false).length - 1 := fun k => by rw [getF_len]; omega
  obtain ⟨_, ha_ge_tr, hy_ge_tr, _, _⟩ := hHj_props r le_rfl
  obtain ⟨hS_anti_raw, hpeel_edges_raw⟩ := core_chain_peel_edges R hbip K hK_deg (by omega) hr_lt hts_getD
  let S : Fin (r + 2) → Finset (Fin a0 ⊕ Fin b0) := fun idx => if idx.val = 0 then K else H (idx.val - 1)
  let degL : Fin (r + 1) → ℕ := fun j => if j.val = 0 then t_auto - 1 else ts.getD j.val 0 - 1
  have hS_anti : ∀ j : Fin (r + 1), S j.succ ⊆ S j.castSucc := hS_anti_raw
  have hpeel_edges : bipEdgesIn R (S 0) ≤ bipEdgesIn R (S ⟨r + 1, by omega⟩) +
      ∑ j : Fin (r + 1), degL j * (S j.castSucc \ S j.succ).card := hpeel_edges_raw
  have hS0 : S 0 = K := rfl
  have hSlast : S ⟨r + 1, by omega⟩ = H r := rfl
  have hbad_cA0 : ∀ (side : Bool) (T : Finset (Fin a0 ⊕ Fin b0)),
      T ⊆ K.filter (fun v => v.isLeft = side) → (T.filter (fun v => cA0 < w v)).card ≤ 1 := by
    intro side T hTK
    by_cases hdt : delta1 < t_auto
    · have hc : cA0 = M0_K := by rw [hcA0_eq, if_pos hdt, min_eq_right hM0K_le]
      rw [hc, hM0K_eq]
      have hF_K := hS_f_side K delta1 (delta1 - 1) Finset.Subset.rfl hdel3 (by omega) le_rfl hK_conn hK_2conn hK_deg side
      have h1 := at_most_one_above_m0 (S := K.filter (fun v => v.isLeft = side)) (w := w)
        (f := getF m d (delta1 - 1) false) (W := W)
        (fun v hv => le_min (hw_le v (mem_filter.mp hv).1) (le_trans (hw_le v (mem_filter.mp hv).1) (hW_f _))) hF_K
      exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hTK)) h1
    · have hc : cA0 = W := by rw [hcA0_eq, if_neg hdt]
      rw [hc]
      have hemp : T.filter (fun v => W < w v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro v hv; have := hw_le v (mem_filter.mp (hTK hv)).1; omega
      rw [hemp]; simp
  have hbad_cY0 : ∀ T ⊆ K.filter (fun v => v.isRight), (T.filter (fun v => cY0 < w v)).card ≤ 1 := by
    intro T hTK
    by_cases hdt : delta1 < t_auto
    · have hc : cY0 = M0_KY := by rw [hcY0_eq, if_pos hdt, min_eq_right hM0KY_le]
      rw [hc, hM0KY_eq]
      have hF_K := hS_f_side K delta1 (delta1 - 2) Finset.Subset.rfl hdel3 (by omega) (by omega) hK_conn hK_2conn hK_deg false
      have h1 := at_most_one_above_m0 (S := K.filter (fun v => v.isRight)) (w := w)
        (f := getF m d (delta1 - 2) false) (W := W)
        (fun v hv => le_min (hw_le v (mem_filter.mp hv).1) (le_trans (hw_le v (mem_filter.mp hv).1) (hW_f _)))
        (fun x hx y hy hxy => hF_K x
          (mem_filter.mpr ⟨(mem_filter.mp hx).1, by have h := (mem_filter.mp hx).2; cases x <;> simp at h ⊢⟩)
          y (mem_filter.mpr ⟨(mem_filter.mp hy).1, by have h := (mem_filter.mp hy).2; cases y <;> simp at h ⊢⟩) hxy)
      exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hTK)) h1
    · have hc : cY0 = W := by rw [hcY0_eq, if_neg hdt]
      rw [hc]
      have hemp : T.filter (fun v => W < w v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro v hv; have := hw_le v (mem_filter.mp (hTK hv)).1; omega
      rw [hemp]; simp
  have hbadA_side : ∀ (side : Bool) (j : ℕ), j < r →
      (((H j).filter (fun v => v.isLeft = side)).filter (fun v => (wsPairs.getD j (W, W)).1 < w v)).card ≤ 1 := by
    intro side j hj
    rcases (hws_char j (by omega)).1 with hc0 | ⟨i, hij, hci⟩
    · rw [hc0]; exact hbad_cA0 side _ (Finset.filter_subset_filter _ (hH_sub_K j))
    · rw [hci]
      obtain ⟨_, _, _, hHi_c, hHi_2c⟩ := hHj_props i (by omega)
      have hti : ts.getD i 0 = t_auto + i := hts_getD i (by omega)
      have hF_Hi := hS_f_side (H i) (ts.getD i 0) (ts.getD i 0 - 1) (hH_sub_K i) (by omega) (by omega) le_rfl hHi_c hHi_2c (hH_deg i) side
      have h1 := at_most_one_above_m0 (S := (H i).filter (fun v => v.isLeft = side)) (w := w)
        (f := getF m d (ts.getD i 0 - 1) false) (W := W)
        (fun v hv => le_min (hw_le v (hH_sub_K i (mem_filter.mp hv).1))
          (le_trans (hw_le v (hH_sub_K i (mem_filter.mp hv).1)) (hW_f _))) hF_Hi
      exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset_filter _ (hH_anti i j hij (by omega))))) h1
  have hbadYz_j : ∀ j < r, m ≤ ((H j).filter (fun v => v.isRight)).card →
      (((H j).filter (fun v => v.isRight)).filter (fun v => (wsPairs.getD j (W, W)).2 < w v)).card ≤ 1 := by
    intro j hj hRge_m
    rcases (hws_char j (by omega)).2 with hc0 | ⟨i, hij, hci⟩ | ⟨i, hij, hzh, hci⟩
    · rw [hc0]; exact hbad_cY0 _ (Finset.filter_subset_filter _ (hH_sub_K j))
    · rw [hci]
      obtain ⟨_, _, _, hHi_c, hHi_2c⟩ := hHj_props i (by omega)
      have hti : ts.getD i 0 = t_auto + i := hts_getD i (by omega)
      have hF_Hi := hS_f_side (H i) (ts.getD i 0) (ts.getD i 0 - 2) (hH_sub_K i) (by omega) (by omega) (by omega) hHi_c hHi_2c (hH_deg i) false
      have h1 := at_most_one_above_m0 (S := (H i).filter (fun v => v.isRight)) (w := w)
        (f := getF m d (ts.getD i 0 - 2) false) (W := W)
        (fun v hv => le_min (hw_le v (hH_sub_K i (mem_filter.mp hv).1))
          (le_trans (hw_le v (hH_sub_K i (mem_filter.mp hv).1)) (hW_f _)))
        (fun x hx y hy hxy => hF_Hi x
          (mem_filter.mpr ⟨(mem_filter.mp hx).1, by have h := (mem_filter.mp hx).2; cases x <;> simp at h ⊢⟩)
          y (mem_filter.mpr ⟨(mem_filter.mp hy).1, by have h := (mem_filter.mp hy).2; cases y <;> simp at h ⊢⟩) hxy)
      exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset_filter _ (hH_anti i j hij (by omega))))) h1
    · rw [hci]
      obtain ⟨_, hHiL_ge, _, _, _⟩ := hHj_props i (by omega)
      have hti : ts.getD i 0 = t_auto + i := hts_getD i (by omega)
      have hHiL_le : ((H i).filter (fun v => v.isLeft)).card ≤ m - 1 :=
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (hH_sub_K i))) hKL_le
      have hHiR_ge : m ≤ ((H i).filter (fun v => v.isRight)).card :=
        le_trans hRge_m (Finset.card_le_card (Finset.filter_subset_filter _ (hH_anti i j hij (by omega))))
      have hHiR_le : ((H i).filter (fun v => v.isRight)).card ≤ 3 * m - 1 - d :=
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (hH_sub_K i))) hKR_le
      have hzh_ok : zhFastPureT1 ((H i).filter (fun v => v.isLeft)).card (ts.getD i 0) ((H i).filter (fun v => v.isRight)).card = true :=
        zhAllA_sound (by omega) hzh hHiL_ge hHiL_le (by omega) hHiR_le
      have hF_zh : ∀ x ∈ (H i).filter (fun v => v.isRight), ∀ y ∈ (H i).filter (fun v => v.isRight), x ≠ y →
          w y ≤ (getZhF m d (ts.getD i 0)).getD (w x) 0 := by
        intro x hx y hy hxy
        refine hZH (ts.getD i 0) (by omega) (by omega) x (hH_sub_K i (mem_filter.mp hx).1)
          y (hH_sub_K i (mem_filter.mp hy).1) hxy ?_ (fun k hk1 hkt =>
            zhFastPureT1_induced R hbip (H i) (hH_deg i) hzh_ok x y
              (mem_filter.mp hx).1 (mem_filter.mp hy).1 (mem_filter.mp hx).2 (mem_filter.mp hy).2 hxy
              k hk1 (le_trans hkt hHiL_ge))
        have h1 := (mem_filter.mp hx).2; have h2 := (mem_filter.mp hy).2
        cases x <;> cases y <;> simp at h1 h2 ⊢
      have h1 := at_most_one_above_m0 (S := (H i).filter (fun v => v.isRight)) (w := w)
        (f := getZhF m d (ts.getD i 0)) (W := W)
        (fun v hv => le_min (hw_le v (hH_sub_K i (mem_filter.mp hv).1))
          (le_trans (hw_le v (hH_sub_K i (mem_filter.mp hv).1)) (hW_f _))) hF_zh
      exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset_filter _ (hH_anti i j hij (by omega))))) h1
  let capA : Fin (r + 1) → ℕ := fun j => if j.val = 0 then cA0 else (wsPairs.getD (j.val - 1) (W, W)).1
  have hcapA_anti : ∀ j1 j2 : Fin (r + 1), j1.val ≤ j2.val → capA j2 ≤ capA j1 := by
    intro j1 j2 h12; dsimp [capA]; split_ifs
    · exact le_rfl
    · omega
    · exact (hws_le0 (j2.val - 1) (by omega)).1
    · exact (hws_mono (j1.val - 1) (j2.val - 1) (by omega) (by omega)).1
  have hcapA_bad : ∀ j : Fin (r + 1), (((S j.castSucc).filter (fun v => v.isLeft)).filter (fun v => capA j < w v)).card ≤ 1 := by
    intro j
    by_cases hj0 : j.val = 0
    · have hcap : capA j = cA0 := if_pos hj0
      have hSj : S j.castSucc = K := by dsimp only [S, Fin.val_castSucc]; rw [if_pos hj0]
      simp only [hcap, hSj]; exact hbad_cA0 true _ (by intro v hv; simpa using hv)
    · have hcap : capA j = (wsPairs.getD (j.val - 1) (W, W)).1 := if_neg hj0
      have hSj : S j.castSucc = H (j.val - 1) := by dsimp only [S, Fin.val_castSucc]; rw [if_neg hj0]
      simp only [hcap, hSj]
      exact le_trans (Finset.card_le_card (by intro v hv; simpa using hv)) (hbadA_side true (j.val - 1) (by omega))
  let cYz_last := if 0 < r then (wsPairs.getD (r - 1) (W, W)).2 else cY0
  have hcYz_last_le : ∀ j < r, cYz_last ≤ (wsPairs.getD j (W, W)).2 := fun j hj => by
    dsimp [cYz_last]; rw [if_pos (by omega)]
    exact (hws_mono j (r - 1) (by omega) (by omega)).2
  have hcYz_last_le0 : cYz_last ≤ cY0 := by
    dsimp [cYz_last]; split_ifs with hr0
    · exact (hws_le0 (r - 1) (by omega)).2
    · exact le_rfl
  let capYAux : ℕ → ℕ := fun n => Nat.rec (motive := fun _ => ℕ) cY0 (fun k prev =>
    if m ≤ ((H k).filter (fun v => v.isRight)).card then (wsPairs.getD k (W, W)).2
    else max cYz_last (min prev (wsPairs.getD k (W, W)).1)) n
  let capY : Fin (r + 1) → ℕ := fun j => capYAux j.val
  have hcapY_ge_last : ∀ n ≤ r, cYz_last ≤ capYAux n := by
    intro n; induction n with
    | zero => intro _; exact hcYz_last_le0
    | succ k _ => intro hks; dsimp [capYAux]; split_ifs; exact hcYz_last_le k (by omega); exact le_max_left _ _
  have hcapY_step_le : ∀ k < r, capYAux (k + 1) ≤ capYAux k := by
    intro k hk; dsimp [capYAux]
    by_cases hkm : m ≤ ((H k).filter (fun v => v.isRight)).card
    · rw [if_pos hkm]
      cases k with
      | zero => exact (hws_le0 0 (by omega)).2
      | succ k' =>
        have hk'm : m ≤ ((H k').filter (fun v => v.isRight)).card :=
          le_trans hkm (Finset.card_le_card (Finset.filter_subset_filter _ (hH_anti k' (k' + 1) (by omega) (by omega))))
        dsimp [capYAux]; rw [if_pos hk'm]
        exact (hws_mono k' (k' + 1) (by omega) (by omega)).2
    · rw [if_neg hkm]; exact max_le (hcapY_ge_last k (by omega)) (min_le_left _ _)
  have hcapY_anti : ∀ j1 j2 : Fin (r + 1), j1.val ≤ j2.val → capY j2 ≤ capY j1 := by
    intro j1 j2 h12
    have hgen : ∀ d, j1.val + d ≤ r → capYAux (j1.val + d) ≤ capYAux j1.val := by
      intro d; induction d with
      | zero => intro _; exact le_rfl
      | succ d ih => intro h; exact le_trans (hcapY_step_le (j1.val + d) (by omega)) (ih (by omega))
    have hEq : j1.val + (j2.val - j1.val) = j2.val := by omega
    dsimp [capY]; rw [← hEq]; exact hgen (j2.val - j1.val) (by omega)
  have hcapY_bad : ∀ (n : ℕ) (hn : n ≤ r),
      (@Finset.filter (Fin a0 ⊕ Fin b0) (fun v => capYAux n < w v) (fun v => Nat.decLt (capYAux n) (w v))
        ((S ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_of_le hn)⟩).filter (fun v : Fin a0 ⊕ Fin b0 => v.isRight))).card ≤ 1 := by
    intro n; induction n with
    | zero => intro _; exact hbad_cY0 _ Finset.Subset.rfl
    | succ k ih =>
      intro hks
      have hSk : S ⟨k + 1, by omega⟩ = H k := rfl
      rw [hSk]
      by_cases hkm : m ≤ ((H k).filter (fun v => v.isRight)).card
      · have hcap : capYAux (k + 1) = (wsPairs.getD k (W, W)).2 := by dsimp [capYAux]; rw [if_pos hkm]
        simp only [hcap]; exact hbadYz_j k (by omega) hkm
      · have hcap : capYAux (k + 1) = max cYz_last (min (capYAux k) (wsPairs.getD k (W, W)).1) := by
          dsimp [capYAux]; rw [if_neg hkm]
        simp only [hcap]
        rcases le_total (wsPairs.getD k (W, W)).1 (capYAux k) with hmin | hmin
        · have hge : (wsPairs.getD k (W, W)).1 ≤ max cYz_last (min (capYAux k) (wsPairs.getD k (W, W)).1) := by
            rw [min_eq_right hmin]; exact le_max_right _ _
          refine le_trans (Finset.card_le_card ?_) (hbadA_side false k (by omega))
          intro v hv; obtain ⟨hvR, hgt⟩ := mem_filter.mp hv
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hvR).1, ?_⟩, by omega⟩
          have h := (mem_filter.mp hvR).2; cases v <;> simp at h ⊢
        · have hge : capYAux k ≤ max cYz_last (min (capYAux k) (wsPairs.getD k (W, W)).1) := by
            rw [min_eq_left hmin]; exact le_max_right _ _
          have hsubS : H k ⊆ S ⟨k, by omega⟩ := hS_anti ⟨k, by omega⟩
          have ihk := ih (Nat.le_of_succ_le hks)
          refine le_trans (Finset.card_le_card ?_) ihk
          intro v hv; obtain ⟨hvR, hgt⟩ := mem_filter.mp hv
          exact (@Finset.mem_filter (Fin a0 ⊕ Fin b0) (fun v => capYAux k < w v)
            (fun v => Nat.decLt (capYAux k) (w v)) _ v).mpr ⟨Finset.filter_subset_filter _ hsubS hvR, by omega⟩
  have hbadA_ge : 1 * (W - capA ⟨r, by omega⟩) ≤ badA := by
    rw [one_mul, hbadA_eq]; dsimp [capA]
    by_cases hr0 : 0 < r
    · rw [if_neg (by omega), if_pos hr0]
    · rw [if_pos (by omega), if_neg hr0, hcA0_eq]; split_ifs with hdt; rw [min_eq_right hM0K_le]; omega
  have hbadY_ge : 1 * (W - capY ⟨r, by omega⟩) ≤ badYz := by
    rw [one_mul, hbadYz_eq]; have hge := hcapY_ge_last r le_rfl
    have hEq : (if 0 < r then W - (wsPairs.getD (r - 1) (W, W)).2 else if delta1 < t_auto then W - M0_KY else 0) = W - cYz_last := by
      dsimp [cYz_last]; split_ifs with hr0 hdt
      · rfl
      · rw [hcY0_eq, if_pos hdt, min_eq_right hM0KY_le]
      · rw [hcY0_eq, if_neg hdt]; omega
    rw [hEq]; dsimp [capY]; omega
  let isSmallY : Fin (r + 1) → Prop := fun j => ¬ (j.val = 0 ∨ m ≤ ((H (j.val - 1)).filter (fun v => v.isRight)).card)
  have hrate_A : ∀ j : Fin (r + 1), (S j.castSucc \ S j.succ).Nonempty →
      1000 * degL j + lam * capA j ≤ mbYz + (mbA - mbYz) := by
    intro j hne
    have hle : 1000 * degL j + lam * capA j ≤ mbA := by
      by_cases hj0 : j.val = 0
      · dsimp [degL, capA]; rw [if_pos hj0, if_pos hj0]
        by_cases hdt : delta1 < t_auto
        · rw [hcA0_eq, if_pos hdt, min_eq_right hM0K_le]; rw [if_pos hdt] at hmbA_b0; exact hmbA_b0
        · exfalso
          have ht0 : ts.getD 0 0 = delta1 := by rw [hts_getD 0 (by omega)]; omega
          have hEq : H 0 = K := Finset.Subset.antisymm (hH_sub_K 0)
            (subset_maxCore R Finset.Subset.rfl (fun v hv => by rw [ht0]; exact hK_deg v hv))
          have hS1 : S j.castSucc = K := by dsimp only [S, Fin.val_castSucc]; rw [if_pos hj0]
          have hS2 : S j.succ = H 0 := by change H j.val = H 0; rw [hj0]
          rw [hS1, hS2, hEq, Finset.sdiff_self] at hne; exact Finset.not_nonempty_empty hne
      · dsimp [degL, capA]; rw [if_neg hj0, if_neg hj0]
        have h := hmbA_ge (j.val - 1) (by omega)
        have hidx : j.val - 1 + 1 = j.val := by omega
        rwa [hidx] at h
    omega
  have hrate_Y : ∀ j : Fin (r + 1), (S j.castSucc \ S j.succ).Nonempty →
      1000 * degL j + lam * capY j ≤ if isSmallY j then mbYz + (mbA - mbYz) else mbYz := by
    intro j hne
    by_cases hj0 : j.val = 0
    · rw [if_neg (by dsimp [isSmallY]; tauto)]
      dsimp [degL, capY]; rw [if_pos hj0, hj0]; dsimp [capYAux]
      by_cases hdt : delta1 < t_auto
      · rw [hcY0_eq, if_pos hdt, min_eq_right hM0KY_le]; rw [if_pos hdt] at hmbYz_b0; exact hmbYz_b0
      · exfalso
        have ht0 : ts.getD 0 0 = delta1 := by rw [hts_getD 0 (by omega)]; omega
        have hEq : H 0 = K := Finset.Subset.antisymm (hH_sub_K 0)
          (subset_maxCore R Finset.Subset.rfl (fun v hv => by rw [ht0]; exact hK_deg v hv))
        have hS1 : S j.castSucc = K := by dsimp only [S, Fin.val_castSucc]; rw [if_pos hj0]
        have hS2 : S j.succ = H 0 := by change H j.val = H 0; rw [hj0]
        rw [hS1, hS2, hEq, Finset.sdiff_self] at hne; exact Finset.not_nonempty_empty hne
    · dsimp [degL, capY]; rw [if_neg hj0]
      have hjeq : j.val = (j.val - 1) + 1 := by omega
      by_cases hkm : m ≤ ((H (j.val - 1)).filter (fun v => v.isRight)).card
      · rw [if_neg (by dsimp [isSmallY]; tauto)]
        have hcap : capYAux j.val = (wsPairs.getD (j.val - 1) (W, W)).2 := by
          rw [hjeq]; dsimp [capYAux]; rw [if_pos hkm]
        rw [hcap]
        have h := hmbYz_ge (j.val - 1) (by omega); rwa [← hjeq] at h
      · rw [if_pos (by dsimp [isSmallY]; tauto)]
        have hcap : capYAux j.val = max cYz_last (min (capYAux (j.val - 1)) (wsPairs.getD (j.val - 1) (W, W)).1) := by
          rw [hjeq]; dsimp [capYAux]; rw [if_neg hkm]
        rw [hcap]
        have hcap_le : max cYz_last (min (capYAux (j.val - 1)) (wsPairs.getD (j.val - 1) (W, W)).1) ≤
            max (wsPairs.getD (j.val - 1) (W, W)).2 (wsPairs.getD (j.val - 1) (W, W)).1 :=
          max_le (le_trans (hcYz_last_le (j.val - 1) (by omega)) (le_max_left _ _))
            (le_trans (min_le_right _ _) (le_max_right _ _))
        have h1 := hmbYz_ge (j.val - 1) (by omega)
        have h2 := hmbA_ge (j.val - 1) (by omega)
        rw [← hjeq] at h1 h2
        rcases le_total (wsPairs.getD (j.val - 1) (W, W)).2 (wsPairs.getD (j.val - 1) (W, W)).1 with hle | hle
        · rw [max_eq_right hle] at hcap_le
          have := Nat.mul_le_mul_left lam hcap_le; omega
        · rw [max_eq_left hle] at hcap_le
          have := Nat.mul_le_mul_left lam hcap_le; omega
  have hLA_sum_le : ∑ j : Fin (r + 1), ((S j.castSucc).filter (fun v => v.isLeft) \ (S j.succ).filter (fun v => v.isLeft)).card ≤ m - 1 - ts.getD r 0 := by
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
  have hLY_small_le : ∑ j : Fin (r + 1),
      (if isSmallY j then ((S j.castSucc).filter (fun v => v.isRight) \ (S j.succ).filter (fun v => v.isRight)).card else 0) ≤ m - 1 - ts.getD r 0 := by
    by_cases hex : ∃ j : Fin (r + 1), isSmallY j
    · let S_sm := (Finset.univ : Finset (Fin (r + 1))).filter isSmallY
      have hSne : S_sm.Nonempty := by obtain ⟨j, hj⟩ := hex; exact ⟨j, mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      set j0 := S_sm.min' hSne with hj0_def
      have hj0_cond : isSmallY j0 := (mem_filter.mp (Finset.min'_mem S_sm hSne)).2
      clear_value j0
      have hj0_gt0 : 0 < j0.val := by dsimp [isSmallY] at hj0_cond; omega
      have hR_j0_le : ((S j0.castSucc).filter (fun v => v.isRight)).card ≤ m - 1 := by
        have hSj0 : S j0.castSucc = H (j0.val - 1) := by dsimp only [S, Fin.val_castSucc]; rw [if_neg (by omega)]
        rw [hSj0]; dsimp [isSmallY] at hj0_cond; omega
      have hsum_tail : ∑ j : Fin (r + 1),
          (if j0.val ≤ j.val then ((S j.castSucc).filter (fun v => v.isRight) \ (S j.succ).filter (fun v => v.isRight)).card else 0) ≤ m - 1 - ts.getD r 0 := by
        have hgen : ∀ n (hn : n ≤ r + 1), j0.val ≤ n →
            ((S ⟨n, by omega⟩).filter (fun v => v.isRight)).card +
              ∑ j : Fin n, (if j0.val ≤ j.val then
                ((S ⟨j.val, by omega⟩).filter (fun v => v.isRight) \ (S ⟨j.val + 1, by omega⟩).filter (fun v => v.isRight)).card else 0) =
              ((S j0.castSucc).filter (fun v => v.isRight)).card := by
          intro n; induction n with
          | zero => intro _ hle; omega
          | succ n ih =>
            intro hns hle
            by_cases hlast : j0.val = n + 1
            · have hzero : ∑ j : Fin (n + 1), (if j0.val ≤ j.val then
                  ((S ⟨j.val, by omega⟩).filter (fun v => v.isRight) \ (S ⟨j.val + 1, by omega⟩).filter (fun v => v.isRight)).card else 0) = 0 :=
                Finset.sum_eq_zero fun j _ => if_neg (by have := j.isLt; omega)
              rw [hzero, Nat.add_zero]
              have hfin : (⟨n + 1, by omega⟩ : Fin (r + 2)) = j0.castSucc := Fin.ext (by rw [Fin.val_castSucc]; exact hlast.symm)
              rw [hfin]
            rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
            by_cases heq : j0.val = n
            · have hzero : ∑ j : Fin n, (if j0.val ≤ j.val then
                  ((S ⟨j.val, by omega⟩).filter (fun v => v.isRight) \ (S ⟨j.val + 1, by omega⟩).filter (fun v => v.isRight)).card else 0) = 0 :=
                Finset.sum_eq_zero fun j _ => if_neg (by have := j.isLt; omega)
              rw [hzero, zero_add, if_pos (by omega)]
              have h2 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter (fun v => v.isRight) (hS_anti ⟨n, by omega⟩))
              have hfin : (⟨n, by omega⟩ : Fin (r + 2)) = j0.castSucc := Fin.ext (by rw [Fin.val_castSucc]; exact heq.symm)
              dsimp at h2 ⊢; rw [← hfin]; omega
            · have hle' : j0.val ≤ n := by omega
              have h1 := ih (by omega) hle'
              rw [if_pos hle']
              have h2 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter (fun v => v.isRight) (hS_anti ⟨n, by omega⟩))
              dsimp at h2 ⊢; omega
        have h0 := hgen (r + 1) le_rfl (by omega)
        have heq : (∑ j : Fin (r + 1), (if j0.val ≤ j.val then
              ((S ⟨j.val, by omega⟩).filter (fun v => v.isRight) \ (S ⟨j.val + 1, by omega⟩).filter (fun v => v.isRight)).card else 0)) =
            ∑ j : Fin (r + 1), (if j0.val ≤ j.val then ((S j.castSucc).filter (fun v => v.isRight) \ (S j.succ).filter (fun v => v.isRight)).card else 0) :=
          Finset.sum_congr rfl fun _ _ => rfl
        rw [hSlast, heq] at h0; dsimp only [H] at h0; omega
      refine le_trans (Finset.sum_le_sum fun j _ => ?_) hsum_tail
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 (by rw [hj0_def]; exact Finset.min'_le S_sm j (mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
      · exact Nat.zero_le _
      · exact Nat.zero_le _
    · push Not at hex
      rw [Finset.sum_eq_zero fun j _ => if_neg (hex j)]; exact Nat.zero_le _
  have hcnt_le : ∑ j : Fin (r + 1),
      (((S j.castSucc).filter (fun v => v.isLeft) \ (S j.succ).filter (fun v => v.isLeft)).card +
        if isSmallY j then ((S j.castSucc).filter (fun v => v.isRight) \ (S j.succ).filter (fun v => v.isRight)).card else 0) ≤
      2 * (m - 1 - ts.getD r 0) := by
    rw [Finset.sum_add_distrib]; omega
  exact peel_chain_potential_bound (B := 1) (W := W) (lam := lam) (mbA := mbA) (mbY := mbYz)
    (badA := badA) (badY := badYz) (extra_cnt := 2 * (m - 1 - ts.getD r 0))
    R S w degL capA capY isSmallY hS_anti hpeel_edges hw_le hcapA_anti hcapY_anti hcapA_bad
    (fun j => hcapY_bad j.val (by omega)) hbadA_ge hbadY_ge hrate_A hrate_Y hcnt_le

lemma checkCase1R1_sound {a0 b0 m d lam C W P_acc R_c1 delta1 : ℕ}
    (hm : 10 ≤ m) (hd1 : 1 ≤ d) (hd7 : d ≤ 7) (hdel3 : 3 ≤ delta1)
    (hGHLM : BipGHLM)
    (R : SimpleGraph (Fin a0 ⊕ Fin b0))
    (hbip : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (K : Finset (Fin a0 ⊕ Fin b0))
    (hK_ne : K.Nonempty)
    (hK_conn : (R.induce (K : Set (Fin a0 ⊕ Fin b0))).Connected)
    (hK_2conn : ∀ x : (K : Set (Fin a0 ⊕ Fin b0)),
      ((R.induce (K : Set (Fin a0 ⊕ Fin b0))).induce {z | z ≠ x}).Connected)
    (hK_deg : ∀ v ∈ K, delta1 ≤ (K.filter (R.Adj v)).card)
    (hKL_le : (K.filter (fun v => v.isLeft)).card ≤ m - 1)
    (hKR_le : (K.filter (fun v => v.isRight)).card ≤ 3 * m - 1 - d)
    (w : Fin a0 ⊕ Fin b0 → ℕ) (hW_le : W ≤ dCSharp m d) (hw_le : ∀ v ∈ K, w v ≤ W)
    (hF : ∀ k, ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
      (∃ ℓ : ℕ, ∀ j : ℕ, j < k →
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧ P.length ≤ 2 * m - 2) →
      w y ≤ (getF m d k false).getD (w x) 0)
    (hZH : ∀ a, 3 ≤ a → a ≤ m - 1 → ∀ x ∈ K, ∀ y ∈ K, x ≠ y → x.isLeft = y.isLeft →
      (∀ j : ℕ, 1 ≤ j → j ≤ a → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
      w y ≤ (getZhF m d a).getD (w x) 0)
    (hpot : C * (K.card - 2) < 1000 * bipEdgesIn R K + lam * (∑ v ∈ K, w v) + P_acc * K.card + R_c1)
    (hok : checkCase1R1 m d lam C W P_acc R_c1 delta1 = true) :
    False := by
  unfold checkCase1R1 at hok
  -- First show `delta1 ≤ |K_L|` and `delta1 ≤ |K_R|`!
  have hKL_ge_del : delta1 ≤ (K.filter (fun v => v.isLeft)).card := by
    obtain ⟨v0, hv0⟩ := hK_ne
    have hdeg0 := hK_deg v0 hv0
    cases hv0' : v0 with
    | inr y0 =>
      have hsub : K.filter (R.Adj (Sum.inr y0)) ⊆ K.filter (fun v => v.isLeft) := by
        intro u hu; obtain ⟨huK, hadj⟩ := mem_filter.mp hu
        refine mem_filter.mpr ⟨huK, ?_⟩
        rcases hbip _ _ hadj with ⟨h1, _⟩ | ⟨_, h2⟩
        · simp at h1
        · exact h2
      rw [hv0'] at hdeg0; exact le_trans hdeg0 (Finset.card_le_card hsub)
    | inl x0 =>
      rw [hv0'] at hdeg0
      have hne_nbr : (K.filter (R.Adj (Sum.inl x0))).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨y0, hy0⟩ := hne_nbr
      have hy0K := (mem_filter.mp hy0).1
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
      exact le_trans (hK_deg y0 hy0K) (Finset.card_le_card hsub)
  have hKR_ge_del : delta1 ≤ (K.filter (fun v => v.isRight)).card := by
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < (K.filter (fun v => v.isLeft)).card)
    have hx0K := (mem_filter.mp hx0).1
    have hx0L := (mem_filter.mp hx0).2
    have hsub : K.filter (R.Adj x0) ⊆ K.filter (fun v => v.isRight) := by
      intro u hu; obtain ⟨huK, hadj⟩ := mem_filter.mp hu
      refine mem_filter.mpr ⟨huK, ?_⟩
      rcases hbip _ _ hadj with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · cases x0 <;> simp at hx0L h1
    exact le_trans (hK_deg x0 hx0K) (Finset.card_le_card hsub)
  have hdel_lt_m : delta1 < m := by omega
  rw [if_neg (by omega : ¬ m ≤ delta1)] at hok
  set aR := 3 * m - 1 - d
  set n_max := (m - 1) + aR
  set t_auto := max delta1 ((m + 2) / 2)
  set ts := (List.range (m - t_auto)).map (fun j => t_auto + j)
  set pK := excOfF (getF m d (delta1 - 1) false) W (delta1 - 1)
  set pKY := excOfF (getF m d (delta1 - 2) false) W (delta1 - 1)
  set M0_K := pK.1; set ex_K := pK.2
  set M0_KY := pKY.1; set ex_KY := pKY.2
  set cA0 := if delta1 < t_auto then min W M0_K else W
  set cY0 := if delta1 < t_auto then min W M0_KY else W
  have hK_split : (K.filter (fun v => v.isLeft)).card + (K.filter (fun v => v.isRight)).card = K.card := by
    have hdisj : Disjoint (K.filter (fun v => v.isLeft)) (K.filter (fun v => v.isRight)) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have hv1 := (mem_filter.mp h1).2; have hv2 := (mem_filter.mp h2).2; cases v <;> simp at hv1 hv2
    have hu : K.filter (fun v => v.isLeft) ∪ K.filter (fun v => v.isRight) = K := by
      ext v; simp only [mem_union, mem_filter]; cases v <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hu]
  have hK_le_nmax : K.card ≤ n_max := by omega
  have hK_ge_2del : 2 * delta1 ≤ K.card := by omega
  have hts_len : ts.length = m - t_auto := by simp [ts]
  have hts_pos : 0 < ts.length := by omega
  have hts_getD : ∀ j, j < ts.length → ts.getD j 0 = t_auto + j := fun j hj => by
    simp only [ts]; rw [getD_map_range _ j (by omega)]
  -- Helper: GHLM paths on any 2-connected subset `S ⊆ K` with min-deg `≥ t` (`3 ≤ t`)!
  have hS_f_side : ∀ (S : Finset (Fin a0 ⊕ Fin b0)) (t k : ℕ),
      S ⊆ K → 3 ≤ t → 1 ≤ k → k ≤ t - 1 →
      (R.induce (S : Set (Fin a0 ⊕ Fin b0))).Connected →
      (∀ x : (S : Set (Fin a0 ⊕ Fin b0)), ((R.induce (S : Set (Fin a0 ⊕ Fin b0))).induce {z | z ≠ x}).Connected) →
      (∀ v ∈ S, t ≤ (S.filter (R.Adj v)).card) →
      ∀ (side : Bool), ∀ x ∈ S.filter (fun v => v.isLeft = side), ∀ y ∈ S.filter (fun v => v.isLeft = side), x ≠ y →
        w y ≤ (getF m d k false).getD (w x) 0 := by
    intro S t k hSK ht3 hk1 hkt hSc hS2 hSdeg side x hx y hy hxy
    have hxS := (mem_filter.mp hx).1; have hxside := (mem_filter.mp hx).2
    have hyS := (mem_filter.mp hy).1; have hyside := (mem_filter.mp hy).2
    have hSL_le : (S.filter (fun v => v.isLeft)).card ≤ m - 1 :=
      le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hSK)) hKL_le
    have hS3 : 3 ≤ S.card := by
      have h1 := hSdeg x hxS
      have hsub : S.filter (R.Adj x) ⊆ S := Finset.filter_subset _ S
      have := Finset.card_le_card hsub; omega
    obtain ⟨ℓ, hℓ2, hpaths⟩ := ghlm_same_side_in_H hk1 hGHLM R hbip S hS3 ⟨hSc, hS2⟩
      (fun v hv => le_trans (by omega : k + 1 ≤ t) (hSdeg v hv)) x y hxS hyS hxy (hxside.trans hyside.symm)
    refine hF k x (hSK hxS) y (hSK hyS) hxy ⟨ℓ, fun j hj => ?_⟩
    obtain ⟨P, hPp, hPl, hPsup⟩ := hpaths j hj
    have hPlen_le : P.length ≤ 2 * m - 2 := by
      have hle := walk_len_le_two_left_in_S R hbip S P hPp hPsup
      omega
    exact ⟨P, hPp, hPl, by omega, hPlen_le⟩
  have hW_f : ∀ k, W ≤ (getF m d k false).length - 1 := fun k => by rw [getF_len]; omega
  have hM0K_le : M0_K ≤ W := le_trans (m0OfF_le _ W) (min_le_left _ _)
  have hM0KY_le : M0_KY ≤ W := le_trans (m0OfF_le _ W) (min_le_left _ _)
  have hcA0_le : cA0 ≤ W := by dsimp [cA0]; split_ifs <;> omega
  have hcY0_le : cY0 ≤ W := by dsimp [cY0]; split_ifs <;> omega
  -- Define the `t`-core chain `H j := maxCore R K (ts.getD j 0)`!
  let H : ℕ → Finset (Fin a0 ⊕ Fin b0) := fun j => maxCore R K (ts.getD j 0)
  have hH_sub_K : ∀ j, H j ⊆ K := fun j => maxCore_subset R K _
  have hH_anti : ∀ j1 j2, j1 ≤ j2 → j2 < ts.length → H j2 ⊆ H j1 := fun j1 j2 h12 hj2 => by
    apply maxCore_anti R K; rw [hts_getD j1 (by omega), hts_getD j2 hj2]; omega
  have hH_deg : ∀ j, ∀ v ∈ H j, ts.getD j 0 ≤ ((H j).filter (R.Adj v)).card :=
    fun j v hv => maxCore_deg R K _ v hv
  -- Split off `noCoreOk` cleanly!
  set deg0 := t_auto - 1
  obtain ⟨hnoCoreOk, hok⟩ := (by intro b c h; cases b <;> simp at h; exact ⟨rfl, h⟩ :
    ∀ b c : Bool, (if !b then false else c) = true → b = true ∧ c = true) _ _ hok
  -- Split on whether `H 0 = ∅`!
  by_cases hH0_empty : H 0 = ∅
  · -- Then `delta1 < t_auto` (otherwise `K ⊆ H 0`), and `K` is `deg0`-degenerate!
    have hdel_lt : delta1 < t_auto := by
      by_contra hge
      have ht0 : ts.getD 0 0 = delta1 := by rw [hts_getD 0 hts_pos]; omega
      have hKsub : K ⊆ H 0 := subset_maxCore R Finset.Subset.rfl (fun v hv => by rw [ht0]; exact hK_deg v hv)
      rw [hH0_empty] at hKsub
      exact hK_ne.ne_empty (Finset.subset_empty.mp hKsub)
    rw [if_pos hdel_lt] at hnoCoreOk
    simp only [Bool.and_eq_true] at hnoCoreOk
    obtain ⟨hp1, hp2⟩ := hnoCoreOk
    have hsumW : ∑ v ∈ K, w v ≤ W * K.card := by
      calc ∑ v ∈ K, w v ≤ ∑ _v ∈ K, W := Finset.sum_le_sum fun v hv => hw_le v hv
        _ = W * K.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have hsumExc : ∑ v ∈ K, w v ≤ max M0_K M0_KY * K.card + (ex_K + ex_KY) := by
      have hL : ∑ v ∈ K.filter (fun v => v.isLeft), w v ≤ M0_K * (K.filter (fun v => v.isLeft)).card + ex_K := by
        have hF_L := hS_f_side K delta1 (delta1 - 1) Finset.Subset.rfl hdel3 (by omega) le_rfl hK_conn hK_2conn hK_deg true
        have h1 := excOfF_sound (S := K.filter (fun v => v.isLeft)) (w := w) (f := getF m d (delta1 - 1) false)
          (W := W) (deg_pen := delta1 - 1) (by omega)
          (fun v hv => le_min (hw_le v (mem_filter.mp hv).1) (le_trans (hw_le v (mem_filter.mp hv).1) (hW_f _)))
          (fun x hx y hy hxy => hF_L x (by simpa using hx) y (by simpa using hy) hxy)
        exact h1
      have hR : ∑ v ∈ K.filter (fun v => v.isRight), w v ≤ M0_KY * (K.filter (fun v => v.isRight)).card + ex_KY := by
        have hF_R := hS_f_side K delta1 (delta1 - 2) Finset.Subset.rfl hdel3 (by omega) (by omega) hK_conn hK_2conn hK_deg false
        have h1 := excOfF_sound (S := K.filter (fun v => v.isRight)) (w := w) (f := getF m d (delta1 - 2) false)
          (W := W) (deg_pen := delta1 - 1) (by omega)
          (fun v hv => le_min (hw_le v (mem_filter.mp hv).1) (le_trans (hw_le v (mem_filter.mp hv).1) (hW_f _)))
          (fun x hx y hy hxy => hF_R x
            (mem_filter.mpr ⟨(mem_filter.mp hx).1, by have h := (mem_filter.mp hx).2; cases x <;> simp at h ⊢⟩)
            y (mem_filter.mpr ⟨(mem_filter.mp hy).1, by have h := (mem_filter.mp hy).2; cases y <;> simp at h ⊢⟩) hxy)
        exact h1
      have hdisj : Disjoint (K.filter (fun v => v.isLeft)) (K.filter (fun v => v.isRight)) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        have hv1 := (mem_filter.mp h1).2; have hv2 := (mem_filter.mp h2).2; cases v <;> simp at hv1 hv2
      have hu : K.filter (fun v => v.isLeft) ∪ K.filter (fun v => v.isRight) = K := by
        ext v; simp only [mem_union, mem_filter]; cases v <;> simp
      have hsum_split : ∑ v ∈ K, w v = (∑ v ∈ K.filter (fun v => v.isLeft), w v) + ∑ v ∈ K.filter (fun v => v.isRight), w v := by
        rw [← Finset.sum_union hdisj, hu]
      rw [hsum_split]
      have hmL : M0_K * (K.filter (fun v => v.isLeft)).card ≤ max M0_K M0_KY * (K.filter (fun v => v.isLeft)).card :=
        Nat.mul_le_mul_right _ (le_max_left _ _)
      have hmR : M0_KY * (K.filter (fun v => v.isRight)).card ≤ max M0_K M0_KY * (K.filter (fun v => v.isRight)).card :=
        Nat.mul_le_mul_right _ (le_max_right _ _)
      have hadd : max M0_K M0_KY * (K.filter (fun v => v.isLeft)).card + max M0_K M0_KY * (K.filter (fun v => v.isRight)).card =
          max M0_K M0_KY * K.card := by rw [← Nat.mul_add, hK_split]
      linarith only [hL, hR, hmL, hmR, hadd]
    have hdegen : ∀ T : Finset (Fin a0 ⊕ Fin b0), T ⊆ K → T.Nonempty → ∃ v ∈ T, (T.filter (R.Adj v)).card ≤ deg0 := by
      have ht0 : ts.getD 0 0 = t_auto := by rw [hts_getD 0 hts_pos]; omega
      have h0 := maxCore_empty_degen R K t_auto (by rw [← ht0]; exact hH0_empty)
      intro T hTK hTne; obtain ⟨v, hvT, hvd⟩ := h0 T hTK hTne; exact ⟨v, hvT, by omega⟩
    exact noCore_contra R hbip K hK_ge_2del hK_le_nmax hdel3 w hsumW hsumExc hdegen hpot hp1 hp2
  -- Otherwise `H 0 ≠ ∅`: pick LARGEST `r < ts.length` with `(H r).Nonempty`!
  have hex_r : ∃ r : ℕ, r < ts.length ∧ (H r).Nonempty ∧ (r + 1 < ts.length → H (r + 1) = ∅) := by
    let S_ne := (Finset.range ts.length).filter (fun j => (H j).Nonempty)
    have hS0 : 0 ∈ S_ne := mem_filter.mpr ⟨Finset.mem_range.mpr hts_pos, Finset.nonempty_iff_ne_empty.mpr hH0_empty⟩
    let r := S_ne.max' ⟨0, hS0⟩
    have hr_mem := Finset.max'_mem S_ne ⟨0, hS0⟩
    obtain ⟨hr_lt, hr_ne⟩ := mem_filter.mp hr_mem
    refine ⟨r, Finset.mem_range.mp hr_lt, hr_ne, fun hlt => ?_⟩
    by_contra hne
    have hr1_mem : r + 1 ∈ S_ne := mem_filter.mpr ⟨Finset.mem_range.mpr hlt, Finset.nonempty_iff_ne_empty.mpr hne⟩
    have := Finset.le_max' S_ne (r + 1) hr1_mem
    omega
  obtain ⟨r, hr_lt, hHr_ne, hHr_top⟩ := hex_r
  have hrok := List.all_eq_true.mp hok r (List.mem_range.mpr hr_lt)
  set tr := ts.getD r 0
  have htr_eq : tr = t_auto + r := hts_getD r hr_lt
  have htr_ge : (m + 2) / 2 ≤ tr := by omega
  have htr_lt_m : tr < m := by omega
  -- Helper: every nonempty `H j` (`j ≤ r`) has `|H j ∩ L| ≥ ts[j]`, `|H j ∩ R| ≥ ts[j]`, and is 2-connected!
  have hHj_props : ∀ j ≤ r,
      (H j).Nonempty ∧
      ts.getD j 0 ≤ ((H j).filter (fun v => v.isLeft)).card ∧
      ts.getD j 0 ≤ ((H j).filter (fun v => v.isRight)).card ∧
      (R.induce ((H j) : Set (Fin a0 ⊕ Fin b0))).Connected ∧
      (∀ x : ((H j) : Set (Fin a0 ⊕ Fin b0)),
        ((R.induce ((H j) : Set (Fin a0 ⊕ Fin b0))).induce {z | z ≠ x}).Connected) := by
    intro j hjr
    have hj_lt : j < ts.length := by omega
    have htj_eq : ts.getD j 0 = t_auto + j := hts_getD j hj_lt
    have hHj_ne : (H j).Nonempty := hHr_ne.mono (hH_anti j r hjr hr_lt)
    have hHj_deg := hH_deg j
    have hL_ge : ts.getD j 0 ≤ ((H j).filter (fun v => v.isLeft)).card := by
      obtain ⟨v0, hv0⟩ := hHj_ne
      cases hv0' : v0 with
      | inr y0 =>
        have hsub : (H j).filter (R.Adj (Sum.inr y0)) ⊆ (H j).filter (fun v => v.isLeft) := by
          intro u hu; obtain ⟨huH, hadj⟩ := mem_filter.mp hu
          refine mem_filter.mpr ⟨huH, ?_⟩
          rcases hbip _ _ hadj with ⟨h1, _⟩ | ⟨_, h2⟩
          · simp at h1
          · exact h2
        exact le_trans (hHj_deg (Sum.inr y0) (hv0' ▸ hv0)) (Finset.card_le_card hsub)
      | inl x0 =>
        have hne_n : ((H j).filter (R.Adj (Sum.inl x0))).Nonempty :=
          Finset.card_pos.mp (by have := hHj_deg (Sum.inl x0) (hv0' ▸ hv0); omega)
        obtain ⟨y0, hy0⟩ := hne_n
        have hy0R : y0.isRight := by
          rcases hbip _ _ (mem_filter.mp hy0).2 with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · simp at h1
        have hsub : (H j).filter (R.Adj y0) ⊆ (H j).filter (fun v => v.isLeft) := by
          intro u hu; obtain ⟨huH, hadj⟩ := mem_filter.mp hu
          refine mem_filter.mpr ⟨huH, ?_⟩
          rcases hbip _ _ hadj with ⟨h1, _⟩ | ⟨_, h2⟩
          · cases y0 <;> simp at hy0R h1
          · exact h2
        exact le_trans (hHj_deg y0 (mem_filter.mp hy0).1) (Finset.card_le_card hsub)
    have hR_ge : ts.getD j 0 ≤ ((H j).filter (fun v => v.isRight)).card := by
      obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < ((H j).filter (fun v => v.isLeft)).card)
      have hx0L := (mem_filter.mp hx0).2
      have hsub : (H j).filter (R.Adj x0) ⊆ (H j).filter (fun v => v.isRight) := by
        intro u hu; obtain ⟨huH, hadj⟩ := mem_filter.mp hu
        refine mem_filter.mpr ⟨huH, ?_⟩
        rcases hbip _ _ hadj with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · cases x0 <;> simp at hx0L h1
      exact le_trans (hHj_deg x0 (mem_filter.mp hx0).1) (Finset.card_le_card hsub)
    have hL_le : ((H j).filter (fun v => v.isLeft)).card ≤ m - 1 :=
      le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (hH_sub_K j))) hKL_le
    obtain ⟨hc, h2c⟩ := tcore_two_connected_left R hbip (H j) hHj_ne (by omega)
      (by omega : ((H j).filter (fun v => v.isLeft)).card + 1 < 2 * ts.getD j 0) hHj_deg
    exact ⟨hHj_ne, hL_ge, hR_ge, hc, h2c⟩
  obtain ⟨_, ha_ge_tr, hy_ge_tr, hHr_conn, hHr_2conn⟩ := hHj_props r le_rfl
  set a := ((H r).filter (fun v => v.isLeft)).card
  set y0 := ((H r).filter (fun v => v.isRight)).card
  have ha_le : a ≤ m - 1 := le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (hH_sub_K r))) hKL_le
  have hy_le : y0 ≤ aR := le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (hH_sub_K r))) hKR_le
  have hHr_card : a + y0 = (H r).card := by
    have hdisj : Disjoint ((H r).filter (fun v => v.isLeft)) ((H r).filter (fun v => v.isRight)) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have hv1 := (mem_filter.mp h1).2; have hv2 := (mem_filter.mp h2).2; cases v <;> simp at hv1 hv2
    have hu : (H r).filter (fun v => v.isLeft) ∪ (H r).filter (fun v => v.isRight) = H r := by
      ext v; simp only [mem_union, mem_filter]; cases v <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hu]
  have h2tr_le : 2 * tr ≤ n_max := by
    have := Finset.card_le_card (hH_sub_K r); omega
  rw [if_neg (by omega : ¬ n_max < 2 * tr)] at hrok
  -- Extract `wsPairs` properties!
  set wsScan := ts.foldl (fun (st : ℕ × ℕ × ℕ × List (ℕ × ℕ)) t =>
    let cA := min st.1 (m0OfF (getF m d (t - 1) false) W)
    let cYm := min st.2.1 (m0OfF (getF m d (t - 2) false) W)
    let cYz0 := min st.2.2.1 cYm
    let cYz := if zhAllA m t aR then min cYz0 (m0OfF (getZhF m d t) W) else cYz0
    (cA, cYm, cYz, st.2.2.2 ++ [(cA, cYz)])) (cA0, cY0, cY0, [])
  set wsPairs := wsScan.2.2.2
  obtain ⟨hws_len, hws_le0, hws_mono, hws_char⟩ := foldl_wsScanR1_spec m d W aR ts cA0 cY0 cY0 le_rfl
  -- Check `ja = a - tr`!
  have hja_mem : a - tr ∈ List.range (m - tr) := List.mem_range.mpr (by omega)
  have hjaok := List.all_eq_true.mp hrok (a - tr) hja_mem
  have ha_eq : tr + (a - tr) = a := by omega
  rw [ha_eq] at hjaok
  set pA := excOfF (getF m d (tr - 1) false) W (tr - 1)
  set pY := excOfF (getF m d (tr - 2) false) W (tr - 1)
  set K_lay := ts.length - 1
  set deg_top := if r = K_lay then m - 1 else ts.getD (r + 1) 0 - 1
  set bA0 := if delta1 < t_auto then 1000 * deg0 + lam * M0_K else 0
  set bY0 := if delta1 < t_auto then 1000 * deg0 + lam * M0_KY else 0
  set mbA := (List.range r).foldl (fun acc j =>
    max acc (1000 * (ts.getD (j + 1) 0 - 1) + lam * (wsPairs.getD j (W, W)).1)) bA0
  set mbYz := (List.range r).foldl (fun acc j =>
    max acc (1000 * (ts.getD (j + 1) 0 - 1) + lam * (wsPairs.getD j (W, W)).2)) bY0
  set badA := if 0 < r then W - (wsPairs.getD (r - 1) (W, W)).1 else if delta1 < t_auto then W - M0_K else 0
  set badYz := if 0 < r then W - (wsPairs.getD (r - 1) (W, W)).2 else if delta1 < t_auto then W - M0_KY else 0
  set bad_tot := badA + badYz
  set extra_peel := 2 * (m - 1 - tr) * (mbA - mbYz)
  set wA := min (W * a) (pA.1 * a + pA.2)
  set zy := zhYInterval a tr aR
  set zy_lo := zy.1; set zy_hi := zy.2
  set fz := if zy_lo ≤ zy_hi then getZhF m d a else []
  set rawCuts := [tr, aR, aR + 1]
    ++ (if tr < deg_top + 1 ∧ deg_top + 1 ≤ aR then [deg_top + 1] else [])
    ++ (if tr < zy_lo ∧ zy_lo ≤ aR then [zy_lo] else [])
    ++ (if tr < zy_hi + 1 ∧ zy_hi + 1 ≤ aR then [zy_hi + 1] else [])
  set cuts := sortDedupNat rawCuts
  -- Find interval `[ylo, yhi]` covering `y0 ∈ [tr, aR]`!
  have htr_in : tr ∈ rawCuts := by simp [rawCuts]
  have haR_in : aR ∈ rawCuts := by simp [rawCuts]
  have haR1_in : aR + 1 ∈ rawCuts := by simp [rawCuts]
  obtain ⟨ci, hci_lt, hylo_le, hy_lt_hi⟩ := sortDedupNat_covers rawCuts tr (aR + 1) y0 htr_in haR1_in hy_ge_tr (by omega)
  have hcut_nodiv := sortDedupNat_no_mem_between rawCuts ci hci_lt
  have hciok := List.all_eq_true.mp hjaok ci (List.mem_range.mpr hci_lt)
  set ylo := cuts.getD ci 0
  set yhi := cuts.getD (ci + 1) 0 - 1
  have hyhi_ge : y0 ≤ yhi := by dsimp only [yhi, cuts]; omega
  rw [if_neg (by omega : ¬ yhi < ylo)] at hciok
  -- Interval safety for `checkLinearIv_sound`: `a + yhi < n_max ∨ ylo = yhi`!
  have hsafe : a + yhi < n_max ∨ ylo = yhi := by
    by_cases hlt : yhi < aR
    · left; omega
    · right
      have haR_le : aR ≤ yhi := by omega
      have hno := hcut_nodiv aR haR_in
      have hyhi_le : yhi ≤ aR := by
        have hno1 := hcut_nodiv (aR + 1) haR1_in
        dsimp only [yhi, cuts] at haR_le hno hno1 ⊢; omega
      dsimp only [ylo, yhi, cuts] at haR_le hyhi_le hno hylo_le hy_lt_hi ⊢; omega
  -- Bound edges of `H r` by `ea * y0 + eb`!
  set ea := if deg_top < a ∧ deg_top + 1 ≤ ylo then deg_top else a
  set eb := if deg_top < a ∧ deg_top + 1 ≤ ylo then deg_top * (a - deg_top) else 0
  have heHr : bipEdgesIn R (H r) ≤ ea * y0 + eb := by
    dsimp only [ea, eb]
    by_cases hcond : deg_top < a ∧ deg_top + 1 ≤ ylo
    · rw [if_pos hcond, if_pos hcond]
      have hr_not_top : r ≠ K_lay := by
        intro heq; have : deg_top = m - 1 := if_pos heq; omega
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
  -- Bound `∑_{v ∈ H r ∩ L} w v ≤ wA`!
  have hwA_bound : ∑ v ∈ (H r).filter (fun v => v.isLeft), w v ≤ wA := by
    refine le_min ?_ ?_
    · calc ∑ v ∈ (H r).filter (fun v => v.isLeft), w v
          ≤ ∑ _v ∈ (H r).filter (fun v => v.isLeft), W := Finset.sum_le_sum fun v hv => hw_le v (hH_sub_K r (mem_filter.mp hv).1)
        _ = W * a := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    · have hF_A := hS_f_side (H r) tr (tr - 1) (hH_sub_K r) (by omega) (by omega) le_rfl hHr_conn hHr_2conn (hH_deg r) true
      exact excOfF_sound (S := (H r).filter (fun v => v.isLeft)) (w := w) (f := getF m d (tr - 1) false)
        (W := W) (deg_pen := tr - 1) (by omega)
        (fun v hv => le_min (hw_le v (hH_sub_K r (mem_filter.mp hv).1))
          (le_trans (hw_le v (hH_sub_K r (mem_filter.mp hv).1)) (hW_f _)))
        (fun x hx y hy hxy => hF_A x (by simpa using hx) y (by simpa using hy) hxy)
  -- Bound peeling cost `K \ H r`!
  have hpeel_bound :
      (K.card = (H r).card →
        1000 * bipEdgesIn R K + lam * ∑ v ∈ K, w v ≤
        1000 * bipEdgesIn R (H r) + lam * ∑ v ∈ H r, w v) ∧
      ((H r).card < K.card →
        1000 * bipEdgesIn R K + lam * ∑ v ∈ K, w v ≤
        1000 * bipEdgesIn R (H r) + lam * ∑ v ∈ H r, w v +
          mbYz * (K.card - (H r).card) + extra_peel + lam * bad_tot) := by
    constructor
    · intro hcard_eq
      have hEq : H r = K := Finset.eq_of_subset_of_card_le (hH_sub_K r) (by omega)
      rw [hEq]
    · intro _hlt_card
      exact checkCase1R1_peel_bound (lam := lam) (mbA := mbA) (mbYz := mbYz) (badA := badA) (badYz := badYz)
        (ts := ts) (wsPairs := wsPairs) hm hd1 hd7 hdel3 hdel_lt_m rfl hts_len hts_getD hr_lt
        rfl rfl hM0K_le hM0KY_le rfl rfl hws_le0 hws_mono hws_char
        (foldl_max_ge _ _ bA0).1 (foldl_max_ge _ _ bY0).1
        (fun j hj => (foldl_max_ge (List.range r) (fun j => 1000 * (ts.getD (j + 1) 0 - 1) + lam * (wsPairs.getD j (W, W)).1) bA0).2 j (List.mem_range.mpr hj))
        (fun j hj => (foldl_max_ge (List.range r) (fun j => 1000 * (ts.getD (j + 1) 0 - 1) + lam * (wsPairs.getD j (W, W)).2) bY0).2 j (List.mem_range.mpr hj))
        rfl rfl R hbip K hK_conn hK_2conn hK_deg hKL_le hKR_le w hW_le hw_le hS_f_side hZH hHj_props
  -- Split `∑ v ∈ H r, w v` into Left and Right!
  have hHr_w_split : ∑ v ∈ H r, w v = (∑ v ∈ (H r).filter (fun v => v.isLeft), w v) +
      (∑ v ∈ (H r).filter (fun v => v.isRight), w v) := by
    have hdisj : Disjoint ((H r).filter (fun v => v.isLeft)) ((H r).filter (fun v => v.isRight)) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have hv1 := (mem_filter.mp h1).2; have hv2 := (mem_filter.mp h2).2; cases v <;> simp at hv1 hv2
    have hu : (H r).filter (fun v => v.isLeft) ∪ (H r).filter (fun v => v.isRight) = H r := by
      ext v; simp only [mem_union, mem_filter]; cases v <;> simp
    rw [← Finset.sum_union hdisj, hu]
  -- Finish via `okW || okY || okZ`!
  have hK_ge_Hr : (H r).card ≤ K.card := Finset.card_le_card (hH_sub_K r)
  have hclose : ∀ wya wyb,
      ∑ v ∈ (H r).filter (fun v => v.isRight), w v ≤ wya * y0 + wyb →
      checkLinearIv a ylo yhi ea eb wA wya wyb lam C P_acc R_c1 mbYz extra_peel bad_tot n_max = true →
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
    · have h1 := hEq (by omega)
      have h2 := hpeel_bound.1 hcard
      rw [← hHr_card] at hcard; rw [hcard] at hpot; omega
    · have h1 := hLt (by omega)
      have h2 := hpeel_bound.2 (by omega)
      rw [← hHr_card] at h2; omega
  dsimp only at hciok
  obtain ⟨pc, hpc_mem, hpc_ok⟩ := List.any_eq_true.mp hciok
  rcases List.mem_append.mp hpc_mem with hpc12 | hpc3
  · rcases List.mem_cons.mp hpc12 with hpc1 | hpc2
    · subst hpc1
      exact hclose W 0 (by
        calc ∑ v ∈ (H r).filter (fun v => v.isRight), w v
            ≤ ∑ _v ∈ (H r).filter (fun v => v.isRight), W := Finset.sum_le_sum fun v hv => hw_le v (hH_sub_K r (mem_filter.mp hv).1)
          _ = W * y0 + 0 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm, Nat.add_zero]) hpc_ok
    · rw [List.mem_singleton] at hpc2; subst hpc2
      have hF_Y := hS_f_side (H r) tr (tr - 2) (hH_sub_K r) (by omega) (by omega) (by omega) hHr_conn hHr_2conn (hH_deg r) false
      exact hclose pY.1 pY.2 (excOfF_sound (S := (H r).filter (fun v => v.isRight)) (w := w)
        (f := getF m d (tr - 2) false) (W := W) (deg_pen := tr - 1) (by omega)
        (fun v hv => le_min (hw_le v (hH_sub_K r (mem_filter.mp hv).1))
          (le_trans (hw_le v (hH_sub_K r (mem_filter.mp hv).1)) (hW_f _)))
        (fun x hx y hy hxy => hF_Y x
          (mem_filter.mpr ⟨(mem_filter.mp hx).1, by have h := (mem_filter.mp hx).2; cases x <;> simp at h ⊢⟩)
          y (mem_filter.mpr ⟨(mem_filter.mp hy).1, by have h := (mem_filter.mp hy).2; cases y <;> simp at h ⊢⟩) hxy)) hpc_ok
  · by_cases hzc : zy_lo ≤ zy_hi ∧ zy_lo ≤ ylo ∧ yhi ≤ zy_hi
    · rw [if_pos hzc, List.mem_singleton] at hpc3; subst hpc3
      have hfz_eq : fz = getZhF m d a := if_pos hzc.1
      have hzh_ok : zhFastPureT1 a tr y0 = true :=
        zhYInterval_sound (aR := aR) (le_trans hzc.2.1 hylo_le) (le_trans hyhi_ge hzc.2.2)
      have ha3 : 3 ≤ a := by omega
      have hF_zh : ∀ x ∈ (H r).filter (fun v => v.isRight), ∀ y ∈ (H r).filter (fun v => v.isRight), x ≠ y →
          w y ≤ (getZhF m d a).getD (w x) 0 := by
        intro x hx y hy hxy
        refine hZH a ha3 ha_le x (hH_sub_K r (mem_filter.mp hx).1)
          y (hH_sub_K r (mem_filter.mp hy).1) hxy ?_ (fun k hk1 hka =>
            zhFastPureT1_induced R hbip (H r) (hH_deg r) hzh_ok x y
              (mem_filter.mp hx).1 (mem_filter.mp hy).1 (mem_filter.mp hx).2 (mem_filter.mp hy).2 hxy k hk1 hka)
        have h1 := (mem_filter.mp hx).2; have h2 := (mem_filter.mp hy).2
        cases x <;> cases y <;> simp at h1 h2 ⊢
      have hW_fz : W ≤ fz.length - 1 := by rw [hfz_eq, getZhF, getF_len]; omega
      exact hclose (excOfF fz W (ylo - 1)).1 (excOfF fz W (ylo - 1)).2
        (excOfF_sound (S := (H r).filter (fun v => v.isRight)) (w := w) (f := fz) (W := W) (deg_pen := ylo - 1)
          (by omega)
          (fun v hv => le_min (hw_le v (hH_sub_K r (mem_filter.mp hv).1))
            (le_trans (hw_le v (hH_sub_K r (mem_filter.mp hv).1)) hW_fz))
          (by rw [hfz_eq]; exact hF_zh)) hpc_ok
    · rw [if_neg hzc] at hpc3; exact absurd hpc3 (List.not_mem_nil)

lemma checkCase1R1_sound_either {a0 b0 m d lam C W P_acc R_c1 delta1 : ℕ}
    (hm : 10 ≤ m) (hd1 : 1 ≤ d) (hd7 : d ≤ 7) (hdel3 : 3 ≤ delta1)
    (ha0 : a0 ≤ 3 * m - 1 - d) (hb0 : b0 ≤ 3 * m - 1 - d)
    (hGHLM : BipGHLM)
    (R : SimpleGraph (Fin a0 ⊕ Fin b0))
    (hbip : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (K : Finset (Fin a0 ⊕ Fin b0))
    (hK_ne : K.Nonempty)
    (hK_conn : (R.induce (K : Set (Fin a0 ⊕ Fin b0))).Connected)
    (hK_2conn : ∀ x : (K : Set (Fin a0 ⊕ Fin b0)),
      ((R.induce (K : Set (Fin a0 ⊕ Fin b0))).induce {z | z ≠ x}).Connected)
    (hK_deg : ∀ v ∈ K, delta1 ≤ (K.filter (R.Adj v)).card)
    (hC1 : (K.filter (fun v => v.isLeft)).card ≤ m - 1 ∨ (K.filter (fun v => v.isRight)).card ≤ m - 1)
    (w : Fin a0 ⊕ Fin b0 → ℕ) (hW_le : W ≤ dCSharp m d) (hw_le : ∀ v ∈ K, w v ≤ W)
    (hF : ∀ k, ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
      (∃ ℓ : ℕ, ∀ j : ℕ, j < k →
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧ P.length ≤ 2 * m - 2) →
      w y ≤ (getF m d k false).getD (w x) 0)
    (hZH : ∀ a, 3 ≤ a → a ≤ m - 1 → ∀ x ∈ K, ∀ y ∈ K, x ≠ y → x.isLeft = y.isLeft →
      (∀ j : ℕ, 1 ≤ j → j ≤ a → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
      w y ≤ (getZhF m d a).getD (w x) 0)
    (hpot : C * (K.card - 2) < 1000 * bipEdgesIn R K + lam * (∑ v ∈ K, w v) + P_acc * K.card + R_c1)
    (hok : checkCase1R1 m d lam C W P_acc R_c1 delta1 = true) :
    False := by
  rcases hC1 with hL | hR
  · have hKR_le : (K.filter (fun v => v.isRight)).card ≤ 3 * m - 1 - d := by
      have h1 : (K.filter (fun v => v.isRight)).card ≤ b0 := by
        calc (K.filter (fun v => v.isRight)).card
            ≤ (Finset.univ.filter (fun v : Fin a0 ⊕ Fin b0 => v.isRight)).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
          _ = b0 := by
              conv_rhs => rw [← Fintype.card_fin b0, ← Finset.card_univ]
              refine Finset.card_bij (fun v hv => by cases v with | inl _ => simp at hv | inr y => exact y)
                (fun _ _ => Finset.mem_univ _)
                (fun v1 hv1 v2 hv2 h => by
                  cases v1 <;> cases v2 <;> simp at hv1 hv2 h ⊢; exact h)
                (fun y _ => ⟨Sum.inr y, mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      omega
    exact checkCase1R1_sound hm hd1 hd7 hdel3 hGHLM R hbip K hK_ne hK_conn hK_2conn hK_deg hL hKR_le w hW_le hw_le hF hZH hpot hok
  · -- Swap sides!
    let Ks := K.image Sum.swap
    have hKs_card : Ks.card = K.card := Finset.card_image_of_injective K swap_injective
    have hKsL : (Ks.filter (fun v => v.isLeft)).card = (K.filter (fun v => v.isRight)).card := by
      refine Finset.card_bij (fun v _ => v.swap) ?_ (fun _ _ _ _ h => swap_injective h) ?_
      · intro v hv; obtain ⟨hvK, hvL⟩ := mem_filter.mp hv
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hvK
        rw [swap_involution]; refine mem_filter.mpr ⟨hu, ?_⟩
        cases u <;> simp at hvL ⊢
      · intro u hu; obtain ⟨huK, huR⟩ := mem_filter.mp hu
        refine ⟨u.swap, mem_filter.mpr ⟨Finset.mem_image_of_mem _ huK, ?_⟩, swap_involution u⟩
        cases u <;> simp at huR ⊢
    have hKsR : (Ks.filter (fun v => v.isRight)).card ≤ 3 * m - 1 - d := by
      have h1 : (Ks.filter (fun v => v.isRight)).card ≤ a0 := by
        calc (Ks.filter (fun v => v.isRight)).card
            ≤ (Finset.univ.filter (fun v : Fin b0 ⊕ Fin a0 => v.isRight)).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
          _ = a0 := by
              conv_rhs => rw [← Fintype.card_fin a0, ← Finset.card_univ]
              refine Finset.card_bij (fun v hv => by cases v with | inl _ => simp at hv | inr y => exact y)
                (fun _ _ => Finset.mem_univ _)
                (fun v1 hv1 v2 hv2 h => by cases v1 <;> cases v2 <;> simp at hv1 hv2 h ⊢; exact h)
                (fun y _ => ⟨Sum.inr y, mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      omega
    have hsum_sw : ∑ v ∈ Ks, w v.swap = ∑ v ∈ K, w v := by
      rw [Finset.sum_image (fun _ _ _ _ h => swap_injective h)]
      exact Finset.sum_congr rfl fun v _ => by rw [swap_involution]
    refine checkCase1R1_sound hm hd1 hd7 hdel3 hGHLM (swapGraph R) (swapGraph_bip hbip) Ks
      (hK_ne.image _) (swapGraph_conn R K hK_conn) (swapGraph_two_conn R K hK_2conn)
      (fun v hv => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
        rw [swapGraph_deg, swap_involution]; exact hK_deg u hu)
      (by omega) hKsR (fun v => w v.swap) hW_le
      (fun v hv => by obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv; rw [swap_involution]; exact hw_le u hu)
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
      (fun a ha3 ham x hx y hy hxy hsame hp => by
        obtain ⟨ux, hux, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨uy, huy, rfl⟩ := Finset.mem_image.mp hy
        rw [swap_involution, swap_involution]
        refine hZH a ha3 ham ux hux uy huy (fun h => hxy (congrArg Sum.swap h))
          (by cases ux <;> cases uy <;> simp at hsame ⊢) (fun j hj1 hja => ?_)
        obtain ⟨P, hPp, hPl⟩ := hp j hj1 hja
        obtain ⟨Q, hQp, hQl⟩ := (swapGraph_walk_iff R (2 * j)).mp ⟨P, hPp, hPl⟩
        exact ⟨Q.copy (swap_involution ux) (swap_involution uy), by simpa using hQp, by simpa using hQl⟩)
      (by rw [hKs_card, swapGraph_bipEdgesIn, hsum_sw]; exact hpot) hok

lemma checkC1ModeR1_sound {a0 b0 m d lam C W P_acc delta : ℕ} {mode : Option ℕ}
    (hm : 10 ≤ m) (hd1 : 1 ≤ d) (hd7 : d ≤ 7) (hdel3 : 3 ≤ delta)
    (ha0 : a0 ≤ 3 * m - 1 - d) (hb0 : b0 ≤ 3 * m - 1 - d)
    (hT2 : Top2CoreEngine) (hGHLM : BipGHLM)
    (R : SimpleGraph (Fin a0 ⊕ Fin b0))
    (hbip : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (K : Finset (Fin a0 ⊕ Fin b0))
    (hK4 : 4 ≤ K.card)
    (hK_conn : (R.induce (K : Set (Fin a0 ⊕ Fin b0))).Connected)
    (hK_2conn : ∀ x : (K : Set (Fin a0 ⊕ Fin b0)),
      ((R.induce (K : Set (Fin a0 ⊕ Fin b0))).induce {z | z ≠ x}).Connected)
    (hK_deg : ∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card)
    (hC1 : (K.filter (fun v => v.isLeft)).card ≤ m - 1 ∨ (K.filter (fun v => v.isRight)).card ≤ m - 1)
    (w : Fin a0 ⊕ Fin b0 → ℕ) (hW_le : W ≤ dCSharp m d) (hw_le : ∀ v ∈ K, w v ≤ W)
    (hC_pos : lam * W + P_acc + 2000 < C)
    (hF : ∀ k, ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
      (∃ ℓ : ℕ, ∀ j : ℕ, j < k →
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧ P.length ≤ 2 * m - 2) →
      w y ≤ (getF m d k false).getD (w x) 0)
    (hZH : ∀ a, 3 ≤ a → a ≤ m - 1 → ∀ x ∈ K, ∀ y ∈ K, x ≠ y → x.isLeft = y.isLeft →
      (∀ j : ℕ, 1 ≤ j → j ≤ a → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
      w y ≤ (getZhF m d a).getD (w x) 0)
    (hphi : phi2 K (fun v => C - lam * w v - P_acc) < 1000 * bipEdgesIn R K)
    (hok : checkC1ModeR1 m d lam C W P_acc delta mode = true) :
    False := by
  have hK_ne : K.Nonempty := Finset.card_pos.mp (by omega)
  have hbound : ∀ v ∈ K, lam * w v + P_acc ≤ C := fun v hv => by
    have := Nat.mul_le_mul_left lam (hw_le v hv); omega
  cases mode with
  | none =>
    unfold checkC1ModeR1 at hok; simp only [Option.elim_none, Option.elim_some] at hok
    have hpot := phi2_core_lower R K w lam C P_acc (by omega) hbound hphi
    exact checkCase1R1_sound_either hm hd1 hd7 hdel3 ha0 hb0 hGHLM R hbip K hK_ne hK_conn hK_2conn hK_deg
      hC1 w hW_le hw_le hF hZH (by omega) hok
  | some M0_c1 =>
    unfold checkC1ModeR1 at hok; simp only [Option.elim_some] at hok
    set f1 := getF m d (delta - 1) false
    have hcond1 : M0_c1 = m0OfF f1 W ∧ M0_c1 < W ∧ 0 < delta := by
      by_contra h; rw [if_neg h] at hok; exact Bool.false_ne_true hok
    rw [if_pos hcond1] at hok
    obtain ⟨hM0_eq, hM0_lt, _⟩ := hcond1
    set dp_c1 := (lam * (W - M0_c1) + delta - 1) / delta
    set dc_c1 := (2 * dp_c1 + (2 * delta - 3)) / (2 * delta - 2)
    set C_c1 := C - dc_c1
    set P_c1 := P_acc + dp_c1
    have hcond2 : dc_c1 < C ∧ lam * M0_c1 + P_c1 + 2000 < C_c1 := by
      by_contra h; rw [if_neg h] at hok; exact Bool.false_ne_true hok
    rw [if_pos hcond2] at hok
    simp only [Option.elim_some] at hok
    obtain ⟨hdc_lt, hC1_pos⟩ := hcond2
    set d_c1 := (C_c1 - lam * M0_c1 - P_c1) / 1000 + 1
    -- Both `K ∩ L` and `K ∩ R` have size `≥ delta`, and AT MOST ONE vertex per side has `w > M0_c1`!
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
    -- Every same-side pair in `K` has `delta - 1` paths of length `≤ 2 * m - 2`!
    have hf1_side : ∀ (side : Bool), ∀ x ∈ K.filter (fun v => v.isLeft = side),
        ∀ y ∈ K.filter (fun v => v.isLeft = side), x ≠ y → w y ≤ f1.getD (w x) 0 := by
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
        · -- Swap to apply `walk_len_le_two_left_in_S` to Right side!
          let hom : R →g swapGraph R := ⟨Sum.swap, fun h => by simp [swapGraph]; exact h⟩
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
            · intro v hv; obtain ⟨hvK, hvL⟩ := mem_filter.mp hv
              obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hvK
              rw [swap_involution]; refine mem_filter.mpr ⟨hu, ?_⟩
              cases u <;> simp at hvL ⊢
            · intro u hu; obtain ⟨huK, huR⟩ := mem_filter.mp hu
              refine ⟨u.swap, mem_filter.mpr ⟨Finset.mem_image_of_mem _ huK, ?_⟩, swap_involution u⟩
              cases u <;> simp at huR ⊢
          have hQl : Q.length = P.length := SimpleGraph.Walk.length_map hom P
          omega
      exact ⟨P, hPp, hPl, by omega, hPlen_le⟩
    have hW_f1 : W ≤ f1.length - 1 := by dsimp [f1]; rw [getF_len]; omega
    let w' : Fin a0 ⊕ Fin b0 → ℕ := fun v => min (w v) M0_c1
    have hside_ex : ∀ (side : Bool), ∑ v ∈ K.filter (fun v => v.isLeft = side), (w v - w' v) ≤ W - M0_c1 := by
      intro side
      let S := K.filter (fun v => v.isLeft = side)
      let E := S.filter (fun v => M0_c1 < w v)
      have hE1 : E.card ≤ 1 := by
        dsimp [E]; rw [hM0_eq]; exact at_most_one_above_m0
          (fun v hv => le_min (hw_le v (mem_filter.mp hv).1) (le_trans (hw_le v (mem_filter.mp hv).1) hW_f1))
          (hf1_side side)
      have hsum : ∑ v ∈ S, (w v - w' v) = ∑ v ∈ E, (w v - M0_c1) := by
        conv_rhs => dsimp [E]; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        dsimp [w']; by_cases h : M0_c1 < w v <;> simp [h] <;> omega
      rw [hsum]
      calc ∑ v ∈ E, (w v - M0_c1)
          ≤ ∑ _v ∈ E, (W - M0_c1) := Finset.sum_le_sum fun v hv => by have := hw_le v (mem_filter.mp (mem_filter.mp hv).1).1; omega
        _ = E.card * (W - M0_c1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 1 * (W - M0_c1) := Nat.mul_le_mul_right _ hE1
        _ = W - M0_c1 := one_mul _
    have hdp_mul : lam * (W - M0_c1) ≤ dp_c1 * delta := by
      have hdiv := Nat.div_add_mod (lam * (W - M0_c1) + delta - 1) delta
      have hmod := Nat.mod_lt (lam * (W - M0_c1) + delta - 1) (by omega : 0 < delta)
      have hsub : (lam * (W - M0_c1) + delta - 1) + 1 = lam * (W - M0_c1) + delta := by omega
      dsimp [dp_c1]; nlinarith only [hdiv, hmod, hsub]
    have hdisch : lam * ∑ v ∈ K, (w v - w' v) ≤ dp_c1 * K.card := by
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
      have hL_ex := hside_ex true
      have hR_ex := hside_ex false
      have h1 : lam * ∑ v ∈ K.filter (fun v => v.isLeft = true), (w v - w' v) ≤ dp_c1 * (K.filter (fun v => v.isRight)).card :=
        le_trans (Nat.mul_le_mul_left lam hL_ex) (le_trans hdp_mul (Nat.mul_le_mul_left dp_c1 hKR_ge))
      have h2 : lam * ∑ v ∈ K.filter (fun v => v.isLeft = false), (w v - w' v) ≤ dp_c1 * (K.filter (fun v => v.isLeft)).card :=
        le_trans (Nat.mul_le_mul_left lam hR_ex) (le_trans hdp_mul (Nat.mul_le_mul_left dp_c1 hKL_ge))
      have hK_mul : dp_c1 * (K.filter (fun v => v.isRight)).card + dp_c1 * (K.filter (fun v => v.isLeft)).card =
          dp_c1 * K.card := by rw [← Nat.mul_add]; congr 1; omega
      omega
    have hdc_ge : 2 * dp_c1 ≤ dc_c1 * (K.card - 2) := by
      have hdiv := Nat.div_add_mod (2 * dp_c1 + (2 * delta - 3)) (2 * delta - 2)
      have hmod := Nat.mod_lt (2 * dp_c1 + (2 * delta - 3)) (by omega : 0 < 2 * delta - 2)
      have hsub : (2 * dp_c1 + (2 * delta - 3)) + 1 = 2 * dp_c1 + (2 * delta - 2) := by omega
      have h2d : 2 * delta - 2 ≤ K.card - 2 := by omega
      have h1 : 2 * dp_c1 ≤ dc_c1 * (2 * delta - 2) := by dsimp [dc_c1]; nlinarith only [hdiv, hmod, hsub]
      exact le_trans h1 (Nat.mul_le_mul_left dc_c1 h2d)
    obtain ⟨K', hK'sub, hK'4, hK'c, hK'2, _, hK'phi, hK'deg⟩ :=
      phi2_discharge_subcore hT2 R hbip K (by omega) w w'
        (fun v _ => min_le_left _ _) (fun v _ => min_le_right _ _)
        hdc_lt hC1_pos hbound hdisch hdc_ge hphi
    have hK'C1 : (K'.filter (fun v => v.isLeft)).card ≤ m - 1 ∨ (K'.filter (fun v => v.isRight)).card ≤ m - 1 := by
      rcases hC1 with hL | hR
      · exact Or.inl (le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hK'sub)) hL)
      · exact Or.inr (le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hK'sub)) hR)
    have hK'pot := phi2_core_lower R K' w' lam C_c1 P_c1 (by omega)
      (fun v _ => by dsimp only [w']; have := Nat.mul_le_mul_left lam (min_le_right (w v) M0_c1); omega) hK'phi
    have hK'F : ∀ k, ∀ x ∈ K', ∀ y ∈ K', x ≠ y →
        (∃ ℓ : ℕ, ∀ j : ℕ, j < k →
          ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧ P.length ≤ 2 * m - 2) →
        w' y ≤ (getF m d k false).getD (w' x) 0 := by
      intro k x hx y hy hxy hp
      let P_rel : Fin a0 ⊕ Fin b0 → Fin a0 ⊕ Fin b0 → Prop := fun u v =>
        u ∈ K ∧ v ∈ K ∧ u ≠ v ∧
        ∃ ℓ : ℕ, ∀ j : ℕ, j < k →
          ∃ P : R.Walk u v, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧ P.length ≤ 2 * m - 2
      have hPsym : ∀ u v, P_rel u v → P_rel v u := by
        rintro u v ⟨hu, hv, huv, ℓ, hp'⟩
        refine ⟨hv, hu, huv.symm, ℓ, fun j hj => ?_⟩
        obtain ⟨P, hPp, hPl, h1, h2⟩ := hp' j hj
        exact ⟨P.reverse, hPp.reverse, by simp [hPl], by simp [hPl]; omega, by simp [hPl]; omega⟩
      let w0 : Fin a0 ⊕ Fin b0 → ℕ := fun v => if v ∈ K then w v else 0
      have h1 := getF_min_sound (m := m) (d := d) (k := k) (M := M0_c1) (y0_del := false) (P := P_rel) (w := w0)
        (by omega) hd1 hPsym
        (fun v => by dsimp [w0]; split_ifs with hv; exact le_trans (hw_le v hv) hW_le; exact Nat.zero_le _)
        (fun u v ⟨hu, hv, huv, hp'⟩ => by
          dsimp [w0]; rw [if_pos hu, if_pos hv]; exact hF k u hu v hv huv hp')
        x y ⟨hK'sub hx, hK'sub hy, hxy, hp⟩
      dsimp [w0, w'] at h1 ⊢; rw [if_pos (hK'sub hx), if_pos (hK'sub hy)] at h1; exact h1
    have hK'ZH : ∀ a, 3 ≤ a → a ≤ m - 1 → ∀ x ∈ K', ∀ y ∈ K', x ≠ y → x.isLeft = y.isLeft →
        (∀ j : ℕ, 1 ≤ j → j ≤ a → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w' y ≤ (getZhF m d a).getD (w' x) 0 := by
      intro a ha3 ham x hx y hy hxy hsame hp
      let P_rel : Fin a0 ⊕ Fin b0 → Fin a0 ⊕ Fin b0 → Prop := fun u v =>
        u ∈ K ∧ v ∈ K ∧ u ≠ v ∧ u.isLeft = v.isLeft ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ a → ∃ P : R.Walk u v, P.IsPath ∧ P.length = 2 * j
      have hPsym : ∀ u v, P_rel u v → P_rel v u := by
        rintro u v ⟨hu, hv, huv, hs, hp'⟩
        refine ⟨hv, hu, huv.symm, hs.symm, fun j hj1 hja => ?_⟩
        obtain ⟨P, hPp, hPl⟩ := hp' j hj1 hja
        exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩
      let w0 : Fin a0 ⊕ Fin b0 → ℕ := fun v => if v ∈ K then w v else 0
      have h1 := getF_min_sound (m := m) (d := d) (k := zhWin m d a) (M := M0_c1) (y0_del := false) (P := P_rel) (w := w0)
        (by omega) hd1 hPsym
        (fun v => by dsimp [w0]; split_ifs with hv; exact le_trans (hw_le v hv) hW_le; exact Nat.zero_le _)
        (fun u v ⟨hu, hv, huv, hs, hp'⟩ => by
          dsimp [w0]; rw [if_pos hu, if_pos hv]; exact hZH a ha3 ham u hu v hv huv hs hp')
        x y ⟨hK'sub hx, hK'sub hy, hxy, hsame, hp⟩
      dsimp [w0, w'] at h1 ⊢; rw [if_pos (hK'sub hx), if_pos (hK'sub hy)] at h1; exact h1
    exact checkCase1R1_sound_either hm hd1 hd7 (by omega) ha0 hb0 hGHLM R hbip K'
      (Finset.card_pos.mp (by omega)) hK'c hK'2 hK'deg hK'C1 w' (by omega) (fun v _ => min_le_right _ _)
      hK'F hK'ZH (by omega) hok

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


lemma verifyR1Steps_sound {m d lam : ℕ}
    (hm : 10 ≤ m) (hd1 : 1 ≤ d) (hd7 : d ≤ 7)
    (hT2 : Top2CoreEngine) (hGHLM : BipGHLM) (hJVZ : JacksonVZ)
    (R : SimpleGraph (Fin (3 * m - 1 - d) ⊕ Fin (3 * m - 2 - d)))
    (hbip : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hnoC : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (steps : List (Option ℕ × ℕ)) (term : Option (Option ℕ)) :
    ∀ (C W P_acc : ℕ) (K : Finset (Fin (3 * m - 1 - d) ⊕ Fin (3 * m - 2 - d)))
      (w : Fin (3 * m - 1 - d) ⊕ Fin (3 * m - 2 - d) → ℕ),
      W ≤ dCSharp m d → (∀ v ∈ K, w v ≤ W) →
      4 ≤ K.card →
      (R.induce (K : Set (Fin (3 * m - 1 - d) ⊕ Fin (3 * m - 2 - d)))).Connected →
      (∀ x : (K : Set (Fin (3 * m - 1 - d) ⊕ Fin (3 * m - 2 - d))),
        ((R.induce (K : Set (Fin (3 * m - 1 - d) ⊕ Fin (3 * m - 2 - d)))).induce {z | z ≠ x}).Connected) →
      (∀ x y : (K : Set (Fin (3 * m - 1 - d) ⊕ Fin (3 * m - 2 - d))), x ≠ y →
        ((R.induce (K : Set (Fin (3 * m - 1 - d) ⊕ Fin (3 * m - 2 - d)))).induce {z | z ≠ x ∧ z ≠ y}).Connected) →
      (∀ v ∈ K, (C - lam * W - P_acc) / 1000 + 1 ≤ (K.filter (R.Adj v)).card) →
      phi2 K (fun v => C - lam * w v - P_acc) < 1000 * bipEdgesIn R K →
      (∀ k, ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
        (∃ ℓ : ℕ, ∀ j : ℕ, j < k →
          ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧ P.length ≤ 2 * m - 2) →
        w y ≤ (getF m d k false).getD (w x) 0) →
      (∀ k, ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, x ≠ y → R.Adj x z → R.Adj y z →
        (∃ ℓ : ℕ, ∀ j : ℕ, j < k →
          ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧ P.length ≤ 2 * m - 2) →
        w y ≤ (getF m d k true).getD (w x) 0) →
      (∀ a, 3 ≤ a → a ≤ m - 1 → ∀ x ∈ K, ∀ y ∈ K, x ≠ y → x.isLeft = y.isLeft →
        (∀ j : ℕ, 1 ≤ j → j ≤ a → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w y ≤ (getZhF m d a).getD (w x) 0) →
      verifyR1Steps m d lam C W P_acc steps term = true →
      False := by
  induction steps with
  | nil =>
    intro C W P_acc K w hW_le hw_le hK4 hKc hK2 _ hKdeg hphi hF hFt hZH hok
    unfold verifyR1Steps at hok; simp only [List.foldr_nil] at hok
    have hC_pos : lam * W + P_acc + 2000 < C := by
      by_contra h; rw [if_pos (by omega)] at hok; exact Bool.false_ne_true hok
    rw [if_neg (by omega : ¬ C ≤ lam * W + P_acc + 2000)] at hok
    set delta := (C - lam * W - P_acc) / 1000 + 1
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
      · exact checkC1ModeR1_sound hm hd1 hd7 hdel3 le_rfl (by omega) hT2 hGHLM R hbip K hK4 hKc hK2 hKdeg hC1
          w hW_le hw_le hC_pos hF hZH hphi hc1ok
      · push Not at hC1
        exact voss_contra_of_two_conn (by omega) hJVZ R hbip hnoC K hKc hK2 (by omega) (by omega)
          (fun v hv => le_trans hvoss (hKdeg v hv))
  | cons hd_step rest ih =>
    rcases hd_step with ⟨c1m, M_next⟩
    intro C W P_acc K w hW_le hw_le hK4 hKc hK2 hK3 hKdeg hphi hF hFt hZH hok
    unfold verifyR1Steps at hok; simp only [List.foldr_cons] at hok
    have hC_pos : lam * W + P_acc + 2000 < C := by
      by_contra h; rw [if_pos (by omega)] at hok; exact Bool.false_ne_true hok
    rw [if_neg (by omega : ¬ C ≤ lam * W + P_acc + 2000)] at hok
    set delta := (C - lam * W - P_acc) / 1000 + 1
    have hdel3 : 3 ≤ delta := by
      by_contra h; rw [if_pos (by omega)] at hok; exact Bool.false_ne_true hok
    rw [if_neg (by omega : ¬ delta < 3)] at hok
    have hc1ok : checkC1ModeR1 m d lam C W P_acc delta c1m = true := by
      by_contra h
      have hf : checkC1ModeR1 m d lam C W P_acc delta c1m = false := Bool.eq_false_iff.mpr h
      rw [if_pos (by simp [hf])] at hok; exact Bool.false_ne_true hok
    rw [if_neg (by simp [hc1ok])] at hok
    -- Case split: Case I vs Case II!
    by_cases hC1 : (K.filter (fun v => v.isLeft)).card ≤ m - 1 ∨ (K.filter (fun v => v.isRight)).card ≤ m - 1
    · exact checkC1ModeR1_sound hm hd1 hd7 hdel3 le_rfl (by omega) hT2 hGHLM R hbip K hK4 hKc hK2 hKdeg hC1
        w hW_le hw_le hC_pos hF hZH hphi hc1ok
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
    set M0 := m0OfF (getF m d (delta - 2) true) W
    have hcond1 : M0 ≤ M_next ∧ M_next < W := by
      by_contra h; rw [if_neg h] at hok; exact Bool.false_ne_true hok
    rw [if_pos hcond1] at hok
    obtain ⟨hM0_le, hM_lt⟩ := hcond1
    set dp := (lam * (W - M_next) + delta - 1) / delta
    set dc := (2 * dp + (2 * m - 3)) / (2 * m - 2)
    have hcond2 : lam * M_next + dp < lam * W ∧ dc < C := by
      by_contra h; rw [if_neg h] at hok; exact Bool.false_ne_true hok
    rw [if_pos hcond2] at hok
    obtain ⟨hdrop, hdc_lt⟩ := hcond2
    let w' : Fin (3 * m - 1 - d) ⊕ Fin (3 * m - 2 - d) → ℕ := fun v => min (w v) M_next
    have hlocal : ∀ z ∈ K, ∑ v ∈ K.filter (R.Adj z), (w v - w' v) ≤ W - M_next := by
      intro z hz
      let Nz := K.filter (R.Adj z)
      let Ez := Nz.filter (fun v => M_next < w v)
      have hW_f : W ≤ (getF m d (delta - 2) true).length - 1 := by rw [getF_len]; omega
      have hEz1 : Ez.card ≤ 1 := by
        have hsub : Ez ⊆ Nz.filter (fun v => M0 < w v) := fun v hv =>
          mem_filter.mpr ⟨(mem_filter.mp hv).1, by have := (mem_filter.mp hv).2; omega⟩
        refine le_trans (Finset.card_le_card hsub) (at_most_one_above_m0
          (fun v hv => le_min (hw_le v (mem_filter.mp hv).1) (le_trans (hw_le v (mem_filter.mp hv).1) hW_f))
          (fun x hx y hy hxy => hFt (delta - 2) x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 z hz hxy
            (mem_filter.mp hx).2.symm (mem_filter.mp hy).2.symm
            (ghlm_common_nbr_in_K (by omega) hdel3 hGHLM R hbip hnoC K hK4 hK2 hK3 hKdeg hz hx hy hxy)))
      have hsum : ∑ v ∈ Nz, (w v - w' v) = ∑ v ∈ Ez, (w v - M_next) := by
        conv_rhs => dsimp [Ez]; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        dsimp [w']; by_cases h : M_next < w v <;> simp [h] <;> omega
      rw [hsum]
      calc ∑ v ∈ Ez, (w v - M_next)
          ≤ ∑ _v ∈ Ez, (W - M_next) := Finset.sum_le_sum fun v hv => by have := hw_le v (mem_filter.mp (mem_filter.mp hv).1).1; omega
        _ = Ez.card * (W - M_next) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 1 * (W - M_next) := Nat.mul_le_mul_right _ hEz1
        _ = W - M_next := one_mul _
    have hdp_mul : lam * (W - M_next) ≤ dp * delta := by
      have hdiv := Nat.div_add_mod (lam * (W - M_next) + delta - 1) delta
      have hmod := Nat.mod_lt (lam * (W - M_next) + delta - 1) (by omega : 0 < delta)
      have hsub : (lam * (W - M_next) + delta - 1) + 1 = lam * (W - M_next) + delta := by omega
      dsimp [dp]; nlinarith only [hdiv, hmod, hsub]
    have hdisch := double_count_discharge (by omega) R K hKdeg w w' hlocal hdp_mul
    have hdc_ge : 2 * dp ≤ dc * (K.card - 2) := by
      have hdiv := Nat.div_add_mod (2 * dp + (2 * m - 3)) (2 * m - 2)
      have hmod := Nat.mod_lt (2 * dp + (2 * m - 3)) (by omega : 0 < 2 * m - 2)
      have hsub : (2 * dp + (2 * m - 3)) + 1 = 2 * dp + (2 * m - 2) := by omega
      have h1 : 2 * dp ≤ dc * (2 * m - 2) := by dsimp [dc]; nlinarith only [hdiv, hmod, hsub]
      exact le_trans h1 (Nat.mul_le_mul_left dc (by omega))
    have hC'_pos : lam * M_next + (P_acc + dp) + 2000 < C - dc := by
      cases rest with
      | nil =>
        simp only [List.foldr_nil] at hok
        by_contra h; rw [if_pos (by omega)] at hok; exact Bool.false_ne_true hok
      | cons _ _ =>
        simp only [List.foldr_cons] at hok
        by_contra h; rw [if_pos (by omega)] at hok; exact Bool.false_ne_true hok
    have hbound : ∀ v ∈ K, lam * w v + P_acc ≤ C := fun v hv => by
      have := Nat.mul_le_mul_left lam (hw_le v hv); omega
    obtain ⟨K', hK'sub, hK'4, hK'c, hK'2, hK'3, hK'phi, hK'deg⟩ :=
      phi2_discharge_subcore hT2 R hbip K (by omega) w w'
        (fun v _ => min_le_left _ _) (fun v _ => min_le_right _ _)
        hdc_lt hC'_pos hbound hdisch hdc_ge hphi
    let w0 : Fin (3 * m - 1 - d) ⊕ Fin (3 * m - 2 - d) → ℕ := fun v => if v ∈ K then w v else 0
    have hw0_le : ∀ v, w0 v ≤ dCSharp m d := fun v => by
      dsimp [w0]; split_ifs with hv; exact le_trans (hw_le v hv) hW_le; exact Nat.zero_le _
    refine ih (C - dc) M_next (P_acc + dp) K' w' (by omega) (fun v _ => min_le_right _ _)
      hK'4 hK'c hK'2 hK'3 hK'deg hK'phi ?_ ?_ ?_ hok
    · intro k x hx y hy hxy hp
      let P_rel : _ → _ → Prop := fun u v =>
        u ∈ K ∧ v ∈ K ∧ u ≠ v ∧
        ∃ ℓ : ℕ, ∀ j : ℕ, j < k →
          ∃ P : R.Walk u v, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧ P.length ≤ 2 * m - 2
      have hPsym : ∀ u v, P_rel u v → P_rel v u := by
        rintro u v ⟨hu, hv, huv, ℓ, hp'⟩
        refine ⟨hv, hu, huv.symm, ℓ, fun j hj => ?_⟩
        obtain ⟨P, hPp, hPl, h1, h2⟩ := hp' j hj
        exact ⟨P.reverse, hPp.reverse, by simp [hPl], by simp [hPl]; omega, by simp [hPl]; omega⟩
      have h1 := getF_min_sound (m := m) (d := d) (k := k) (M := M_next) (y0_del := false) (P := P_rel) (w := w0)
        (by omega) hd1 hPsym hw0_le
        (fun u v ⟨hu, hv, huv, hp'⟩ => by dsimp [w0]; rw [if_pos hu, if_pos hv]; exact hF k u hu v hv huv hp')
        x y ⟨hK'sub hx, hK'sub hy, hxy, hp⟩
      dsimp [w0, w'] at h1 ⊢; rw [if_pos (hK'sub hx), if_pos (hK'sub hy)] at h1; exact h1
    · intro k x hx y hy z hz hxy hxz hyz hp
      let P_rel : _ → _ → Prop := fun u v =>
        u ∈ K ∧ v ∈ K ∧ u ≠ v ∧ R.Adj u z ∧ R.Adj v z ∧
        ∃ ℓ : ℕ, ∀ j : ℕ, j < k →
          ∃ P : R.Walk u v, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧ P.length ≤ 2 * m - 2
      have hPsym : ∀ u v, P_rel u v → P_rel v u := by
        rintro u v ⟨hu, hv, huv, huz, hvz, ℓ, hp'⟩
        refine ⟨hv, hu, huv.symm, hvz, huz, ℓ, fun j hj => ?_⟩
        obtain ⟨P, hPp, hPl, h1, h2⟩ := hp' j hj
        exact ⟨P.reverse, hPp.reverse, by simp [hPl], by simp [hPl]; omega, by simp [hPl]; omega⟩
      have h1 := getF_min_sound (m := m) (d := d) (k := k) (M := M_next) (y0_del := true) (P := P_rel) (w := w0)
        (by omega) hd1 hPsym hw0_le
        (fun u v ⟨hu, hv, huv, huz, hvz, hp'⟩ => by
          dsimp [w0]; rw [if_pos hu, if_pos hv]; exact hFt k u hu v hv z (hK'sub hz) huv huz hvz hp')
        x y ⟨hK'sub hx, hK'sub hy, hxy, hxz, hyz, hp⟩
      dsimp [w0, w'] at h1 ⊢; rw [if_pos (hK'sub hx), if_pos (hK'sub hy)] at h1; exact h1
    · intro a ha3 ham x hx y hy hxy hsame hp
      let P_rel : _ → _ → Prop := fun u v =>
        u ∈ K ∧ v ∈ K ∧ u ≠ v ∧ u.isLeft = v.isLeft ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ a → ∃ P : R.Walk u v, P.IsPath ∧ P.length = 2 * j
      have hPsym : ∀ u v, P_rel u v → P_rel v u := by
        rintro u v ⟨hu, hv, huv, hs, hp'⟩
        refine ⟨hv, hu, huv.symm, hs.symm, fun j hj1 hja => ?_⟩
        obtain ⟨P, hPp, hPl⟩ := hp' j hj1 hja
        exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩
      have h1 := getF_min_sound (m := m) (d := d) (k := zhWin m d a) (M := M_next) (y0_del := false) (P := P_rel) (w := w0)
        (by omega) hd1 hPsym hw0_le
        (fun u v ⟨hu, hv, huv, hs, hp'⟩ => by dsimp [w0]; rw [if_pos hu, if_pos hv]; exact hZH a ha3 ham u hu v hv huv hs hp')
        x y ⟨hK'sub hx, hK'sub hy, hxy, hsame, hp⟩
      dsimp [w0, w'] at h1 ⊢; rw [if_pos (hK'sub hx), if_pos (hK'sub hy)] at h1; exact h1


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


lemma verifyR1Box_sound {m d eC W0 : ℕ} {wit : Option (ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))}
    (hm : 10 ≤ m) (hd1 : 1 ≤ d) (hd7 : d ≤ 7) (hW0_le : W0 ≤ dCSharp m d)
    (hT2 : Top2CoreEngine) (hGHLM : BipGHLM) (hJVZ : JacksonVZ)
    (R : SimpleGraph (Fin (3 * m - 1 - d) ⊕ Fin (3 * m - 2 - d)))
    (w : Fin (3 * m - 1 - d) ⊕ Fin (3 * m - 2 - d) → ℕ)
    (hbip : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hnoC : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw_le : ∀ v, w v ≤ W0)
    (hedge : (4 * m - 1) * (4 * m - 2) ≤ 3 * (eC +
      (Finset.univ.filter fun p : Fin (3 * m - 1 - d) × Fin (3 * m - 2 - d) =>
        R.Adj (Sum.inl p.1) (Sum.inr p.2)).card + ∑ v, w v))
    (hTR : ∀ x y, x ≠ y → ∀ k ℓ : ℕ, 3 ≤ k →
      (∀ j : ℕ, j < k → ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧
        P.length ≤ (if x.isLeft = y.isLeft then 2 * m - 2 else 2 * m - 3)) →
      w y ≤ tradeT m d k (w x))
    (hZH : ∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ a : ℕ, 3 ≤ a → a ≤ m - 1 →
      (∀ j : ℕ, 1 ≤ j → j ≤ a → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
      w y ≤ tradeT m d (zhWin m d a) (w x))
    (hCN : ∀ x y z, x ≠ y → R.Adj x z → R.Adj y z →
      (d = 1 → 5 * (w x + w y) ≤ 4 * (m + d)) ∧ (d = 2 → 3 * (w x + w y) ≤ 2 * (m + d)))
    (hok : verifyR1Box m d eC W0 wit = true) :
    False := by
  unfold verifyR1Box at hok
  let target := ((4 * m - 1) * (4 * m - 2) + 2) / 3
  let aR := 3 * m - 1 - d
  let yR := 3 * m - 2 - d
  let nR := aR + yR
  let E_EG := maxCFreeEG aR yR m
  have htarget_le : target ≤ eC + bipEdgesIn R Finset.univ + ∑ v, w v := by
    have he_eq : bipEdgesIn R Finset.univ = (Finset.univ.filter fun p : Fin aR × Fin yR =>
        R.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
      unfold bipEdgesIn; congr 1; ext p; simp
    rw [← he_eq] at hedge; dsimp [target]; omega
  have hE_le : bipEdgesIn R Finset.univ ≤ E_EG := by
    have h1 := hJVZ.1 m aR yR (by omega) R hbip hnoC
    have he_eq : bipEdgesIn R Finset.univ = (Finset.univ.filter fun p : Fin aR × Fin yR =>
        R.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by unfold bipEdgesIn; congr 1; ext p; simp
    rw [he_eq]; exact h1
  cases wit with
  | none =>
    simp only [Option.elim_none] at hok
    have hlt : eC + E_EG + nR * W0 < target := of_decide_eq_true hok
    have hsum : ∑ v, w v ≤ nR * W0 := by
      calc ∑ v, w v ≤ ∑ _v : Fin aR ⊕ Fin yR, W0 := Finset.sum_le_sum fun v _ => hw_le v
        _ = nR * W0 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
    omega
  | some p =>
    simp only [Option.elim_some] at hok
    rcases p with ⟨lam, steps, term⟩
    have hcond : ¬ (lam < 1000 ∨ target ≤ eC) := by
      intro h; rw [if_pos h] at hok; exact Bool.false_ne_true hok
    rw [if_neg hcond] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hC0, hsteps⟩ := hok
    set rhs := lam * (target - eC) - (lam - 1000) * E_EG
    set c1 := if 1 < rhs then (rhs - 1) / nR else 0
    set c2 := if 2 * lam * W0 + 1 < rhs then (rhs - 2 * lam * W0 - 1) / (nR - 2) else 0
    set C := max c1 c2
    have hC_pos : lam * W0 + 2000 < C := by
      cases steps with
      | nil => unfold verifyR1Steps at hsteps; simp only [List.foldr_nil] at hsteps; by_contra h; rw [if_pos (by omega)] at hsteps; exact Bool.false_ne_true hsteps
      | cons _ _ => unfold verifyR1Steps at hsteps; simp only [List.foldr_cons] at hsteps; by_contra h; rw [if_pos (by omega)] at hsteps; exact Bool.false_ne_true hsteps
    have hphi := phi2_univ_init R w hw_le (by omega) (by omega) (by omega) hE_le htarget_le hC_pos rfl
    obtain ⟨K, hK4, hKc, hK2, hK3, hKphi, hKdeg⟩ :=
      hT2.1 1000 aR yR (C - lam * W0) (by omega) (by omega) (by dsimp [aR, yR]; omega)
        R hbip (fun v => C - lam * w v) (fun v => by have := Nat.mul_le_mul_left lam (hw_le v); omega) hphi
    have hF_all : ∀ k, ∀ x y, x ≠ y →
        (∃ ℓ : ℕ, ∀ j : ℕ, j < k →
          ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧ P.length ≤ 2 * m - 2) →
        w y ≤ (getF m d k false).getD (w x) 0 := by
      intro k x y hxy hp
      let P_rel : _ → _ → Prop := fun u v => u ≠ v ∧
        ∃ ℓ : ℕ, ∀ j : ℕ, j < k →
          ∃ P : R.Walk u v, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧ P.length ≤ 2 * m - 2
      have hPsym : ∀ u v, P_rel u v → P_rel v u := by
        rintro u v ⟨huv, ℓ, hp'⟩; refine ⟨huv.symm, ℓ, fun j hj => ?_⟩
        obtain ⟨P, hPp, hPl, h1, h2⟩ := hp' j hj
        exact ⟨P.reverse, hPp.reverse, by simp [hPl], by simp [hPl]; omega, by simp [hPl]; omega⟩
      have hpar : ∀ {u v : Fin aR ⊕ Fin yR} (W : R.Walk u v), (W.length % 2 = 0) ↔ (u.isLeft = v.isLeft) := by
        intro u v W; induction W with
        | nil => simp
        | @cons u' v' w' hadj W' ih =>
          simp only [SimpleGraph.Walk.length_cons]
          have hflip : (W'.length + 1) % 2 = 0 ↔ ¬ (W'.length % 2 = 0) := by omega
          rw [hflip, ih]
          rcases hbip u' v' hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            cases u' <;> cases v' <;> cases w' <;> simp at h1 h2 ⊢
      refine getF_false_sound (P := P_rel) (w := w) hPsym (fun v => le_trans (hw_le v) hW0_le) ?_ x y ⟨hxy, hp⟩
      rintro hk3 u v ⟨huv, ℓ, hp'⟩
      refine hTR u v huv k ℓ hk3 (fun j hj => ?_)
      obtain ⟨P, hPp, hPl, h1, h2⟩ := hp' j hj
      refine ⟨P, hPp, hPl, h1, ?_⟩
      split_ifs with hs
      · exact h2
      · have hodd : P.length % 2 = 1 := by have := (hpar P).not.mpr hs; omega
        omega
    have hFt_all : ∀ k, ∀ x y z, x ≠ y → R.Adj x z → R.Adj y z →
        (∃ ℓ : ℕ, ∀ j : ℕ, j < k →
          ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧ P.length ≤ 2 * m - 2) →
        w y ≤ (getF m d k true).getD (w x) 0 := by
      intro k x y z hxy hxz hyz hp
      let P_rel : _ → _ → Prop := fun u v => u ≠ v ∧ R.Adj u z ∧ R.Adj v z ∧
        ∃ ℓ : ℕ, ∀ j : ℕ, j < k →
          ∃ P : R.Walk u v, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧ P.length ≤ 2 * m - 2
      have hPsym : ∀ u v, P_rel u v → P_rel v u := by
        rintro u v ⟨huv, huz, hvz, ℓ, hp'⟩; refine ⟨huv.symm, hvz, huz, ℓ, fun j hj => ?_⟩
        obtain ⟨P, hPp, hPl, h1, h2⟩ := hp' j hj
        exact ⟨P.reverse, hPp.reverse, by simp [hPl], by simp [hPl]; omega, by simp [hPl]; omega⟩
      refine getF_true_sound (P := P_rel) (w := w) hPsym (fun v => le_trans (hw_le v) hW0_le) ?_
        (fun u v ⟨huv, huz, hvz, _⟩ => hCN u v z huv huz hvz) x y ⟨hxy, hxz, hyz, hp⟩
      rintro u v ⟨huv, huz, hvz, ℓ, hp'⟩ hk3
      have hsame : u.isLeft = v.isLeft := by
        have h1 := hbip u z huz; have h2 := hbip v z hvz
        cases u <;> cases v <;> cases z <;> simp at h1 h2 ⊢
      refine hTR u v huv k ℓ hk3 (fun j hj => ?_)
      obtain ⟨P, hPp, hPl, h1, h2⟩ := hp' j hj
      exact ⟨P, hPp, hPl, h1, by rw [if_pos hsame]; exact h2⟩
    have hZH_all : ∀ a, 3 ≤ a → a ≤ m - 1 → ∀ x y, x ≠ y → x.isLeft = y.isLeft →
        (∀ j : ℕ, 1 ≤ j → j ≤ a → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w y ≤ (getZhF m d a).getD (w x) 0 := by
      intro a ha3 ham x y hxy hsame hp
      let P_rel : _ → _ → Prop := fun u v => u ≠ v ∧ u.isLeft = v.isLeft ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ a → ∃ P : R.Walk u v, P.IsPath ∧ P.length = 2 * j
      have hPsym : ∀ u v, P_rel u v → P_rel v u := by
        rintro u v ⟨huv, hs, hp'⟩; refine ⟨huv.symm, hs.symm, fun j hj1 hja => ?_⟩
        obtain ⟨P, hPp, hPl⟩ := hp' j hj1 hja
        exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩
      exact getF_false_sound (P := P_rel) (w := w) hPsym (fun v => le_trans (hw_le v) hW0_le)
        (fun _ u v ⟨huv, hs, hp'⟩ => hZH u v huv hs a ha3 ham hp') x y ⟨hxy, hsame, hp⟩
    exact verifyR1Steps_sound hm hd1 hd7 hT2 hGHLM hJVZ R hbip hnoC steps term C W0 0 K w
      hW0_le (fun v _ => hw_le v) hK4 hKc hK2 hK3
      (fun v hv => by have := hKdeg v hv; omega) (by simpa using hKphi)
      (fun k x _ y _ hxy hp => hF_all k x y hxy hp)
      (fun k x _ y _ z _ hxy hxz hyz hp => hFt_all k x y z hxy hxz hyz hp)
      (fun a ha3 ham x _ y _ hxy hs hp => hZH_all a ha3 ham x y hxy hs hp) hsteps


theorem main :
    OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro m eCB hm hT2 hGHLM hJVZ hR1 hWit1
  obtain ⟨d, hd1, hd7, W0, hW0, R, w, hbip, hnoC, hw, hedge, hTR, hZH, hCN⟩ := hR1
  obtain ⟨wit, hwit⟩ := hWit1 d W0 hd1 hd7 hW0
  exact verifyR1Box_sound hm hd1 hd7 hW0 hT2 hGHLM hJVZ R w hbip hnoC hw hedge hTR hZH hCN hwit

end H3AbsR1

theorem OMA.solution :
    OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 :=
  H3AbsR1.main
