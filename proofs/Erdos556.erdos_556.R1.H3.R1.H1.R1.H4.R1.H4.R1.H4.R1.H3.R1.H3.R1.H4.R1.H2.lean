import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1

namespace H4R1H2

open SimpleGraph Finset
open scoped Classical

def CycleBounds : Prop :=
  (∀ (m d : ℕ) (_hm : 5 ≤ m) (_hd : 1 ≤ d),
    let L := m + d
    ∀ G : SimpleGraph (Fin L ⊕ Fin L),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl i) (Sum.inr i)) →
      (∀ i : Fin L, G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) →
      (∀ k : ℕ, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G)) →
      2 * (Finset.univ.filter fun p : Fin L × Fin L =>
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        if d ≤ m - 2 then 4 * L + (m - 2 - d) * L else 4 * L) ∧
  (∀ (m d : ℕ) (_hm : 5 ≤ m) (_hd : 1 ≤ d),
    let L := m + d
    ∀ S : Finset (Fin L),
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 →
        (⟨(x.val + t) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∉ S) →
      S.card ≤ 2 * (L / (d + 3)) + min 2 (L % (d + 3))) ∧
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
      (Finset.univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
        ((p.1.val < L1 ∧ L1 ≤ p.2.val) ∨ (L1 ≤ p.1.val ∧ p.2.val < L1)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        L2 * (2 * (L1 / (d1 + 3)) + min 2 (L1 % (d1 + 3))) + 3 * (L1 + L2))

def KneserBounds : Prop :=
  ∀ (L : ℕ) [NeZero L], 10 ≤ L →
    ∀ (S T : Finset (ZMod L)), S.Nonempty → T.Nonempty →
      (∀ x ∈ S, x + 2 ∉ S) → (∀ y ∈ T, y + 2 ∉ T) →
      let D := (S ×ˢ T).image (fun p : ZMod L × ZMod L => p.1 - p.2)
      (L < 3 * S.card → L < 3 * T.card → 3 * L ≤ 5 * D.card) ∧
      (2 * L < 5 * S.card → 2 * L < 5 * T.card → 5 * L ≤ 7 * D.card) ∧
      (3 * L < 7 * S.card → 3 * L < 7 * T.card → 3 * L ≤ 4 * D.card) ∧
      (∀ k : ℕ, 3 ≤ k →
        (∃ a : ZMod L, ∀ t : ℕ, t < k → a + (t : ZMod L) ∉ D) →
        2 * S.card + T.card ≤ L - k + 2 + L / (k - 1))

def phi1 {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (u : Fin a ⊕ Fin b → ℕ) : ℕ :=
  (∑ v ∈ S, u v) - ((S.image u).max.getD 0)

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

def FiniteEngines : Prop :=
  (∀ (L d : ℕ) [NeZero L], 6 ≤ L → 1 ≤ d →
    ∀ (S T : Finset (ZMod L)), S.Nonempty → T.Nonempty →
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S) →
      (∀ y ∈ T, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T) →
      let D := (S ×ˢ T).image (fun p : ZMod L × ZMod L => p.1 - p.2)
      (∀ k : ℕ, 2 * d + 3 ≤ k → k < L →
        (∃ a : ZMod L, ∀ t : ℕ, t < k → a + (t : ZMod L) ∉ D) →
        (d + 3) * (S.card + T.card) ≤ 2 * (L + 2 * d + 3 - k)) ∧
      (∀ k : ℕ, d + 2 ≤ k → k ≤ 2 * d + 2 → k < L →
        (∃ a : ZMod L, ∀ t : ℕ, t < k → a + (t : ZMod L) ∉ D) →
        (k - d) * S.card + (d + 3) * T.card ≤ 2 * L) ∧
      (d = 1 → (3 : ZMod L) ∉ D → (-(3 : ZMod L)) ∉ D → 5 * (S.card + T.card) ≤ 4 * L) ∧
      (d = 2 → (3 : ZMod L) ∉ D → (4 : ZMod L) ∉ D → (-(3 : ZMod L)) ∉ D → (-(4 : ZMod L)) ∉ D →
        3 * (S.card + T.card) ≤ 2 * L)) ∧
  (∀ (m : ℕ) (_hm : 6 ≤ m),
    let L := m + 1
    ∀ G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨L + i.val, by omega⟩)
        (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cycleGraph (2 * m) ⊑ G) →
      2 * (Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
        ((p.1.val < L ∧ L ≤ p.2.val) ∨ (L ≤ p.1.val ∧ p.2.val < L)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        if L % 4 = 0 then L * L else if L % 2 = 1 then (L - 1) * (L - 1) else (L - 2) * (L - 2)) ∧
  (∀ (D a b u_min : ℕ), 1 ≤ D → D ≤ u_min → 2 ≤ a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ u : Fin a ⊕ Fin b → ℕ, (∀ v, u_min ≤ u v) →
      phi1 (Finset.univ : Finset (Fin a ⊕ Fin b)) u < D * bipEdgesIn G Finset.univ →
      ∃ K : Finset (Fin a ⊕ Fin b), 3 ≤ K.card ∧
        (G.induce (K : Set (Fin a ⊕ Fin b))).Connected ∧
        (∀ x : (K : Set (Fin a ⊕ Fin b)),
          ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}).Connected) ∧
        phi1 K u < D * bipEdgesIn G K ∧
        ∀ v ∈ K, u_min < D * (K.filter (G.Adj v)).card)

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

/- ### Auxiliary Computable Functions for `H1` and `H2` -/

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

/- ### Engine Specifications `H1` and `H2` -/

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

/- ### Auxiliary Computable Functions for `H3.R1.H3.R1` -/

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

/- ### Kneser Window Cap (`r = 2, 3`) -/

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

def kneserWinCapR3 (m d1 d2 d3 W0 W1 W2 : ℕ) : ℕ × ℕ :=
  let B := m - 3
  let ivs0 := kneserIntervals m d1 W0
  let ivs1 := kneserIntervals m d2 W1
  let ivs2 := kneserIntervals m d3 W2
  let scan := ivs0.foldl (fun (st0 : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) p0 =>
    let k0 := if 1 ≤ p0.1 then kappaWin m d1 p0.1 p0.1 else 0
    ivs1.foldl (fun (st1 : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) p1 =>
      let k1 := if 1 ≤ p1.1 then kappaWin m d2 p1.1 p1.1 else 0
      let f01 := decide (1 ≤ p0.1 ∧ 1 ≤ p1.1 ∧ B < k0 + k1)
      ivs2.foldl (fun (st2 : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) p2 =>
        let k2 := if 1 ≤ p2.1 then kappaWin m d3 p2.1 p2.1 else 0
        if f01 || decide (1 ≤ p0.1 ∧ 1 ≤ p2.1 ∧ B < k0 + k2) ||
            decide (1 ≤ p1.1 ∧ 1 ≤ p2.1 ∧ B < k1 + k2) then
          (st2.1, (p0, p1, p2) :: st2.2)
        else
          (max st2.1 (p0.2 + p1.2 + p2.2), st2.2)) st1) st0) (0, [])
  let W_cap := scan.1
  let high := scan.2.filter fun c => decide (W_cap < c.1.2 + c.2.1.2 + c.2.2.2)
  let conf (c c2 : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) : Bool :=
    decide (1 ≤ c.1.1 ∧ 1 ≤ c2.1.1 ∧ 1 ≤ c.2.1.1 ∧ 1 ≤ c2.2.1.1 ∧
      B < kappaWin m d1 c.1.1 c2.1.1 + kappaWin m d2 c.2.1.1 c2.2.1.1) ||
    decide (1 ≤ c.1.1 ∧ 1 ≤ c2.1.1 ∧ 1 ≤ c.2.2.1 ∧ 1 ≤ c2.2.2.1 ∧
      B < kappaWin m d1 c.1.1 c2.1.1 + kappaWin m d3 c.2.2.1 c2.2.2.1) ||
    decide (1 ≤ c.2.1.1 ∧ 1 ≤ c2.2.1.1 ∧ 1 ≤ c.2.2.1 ∧ 1 ≤ c2.2.2.1 ∧
      B < kappaWin m d2 c.2.1.1 c2.2.1.1 + kappaWin m d3 c.2.2.1 c2.2.2.1)
  let cliques : List (List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) :=
    high.foldl (fun cls c =>
      (cls.foldr (fun cl (acc : List (List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) × List (List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)))) =>
        if cl.all (fun c2 => conf c c2) then
          ((c :: cl) :: acc.2, cl :: acc.2)
        else (cl :: acc.1, cl :: acc.2)) ([[c]], [])).1) []
  let ex_side := cliques.foldl (fun acc cl =>
    acc + cl.foldl (fun mx c => max mx (c.1.2 + c.2.1.2 + c.2.2.2 - W_cap)) 0) 0
  (min (W0 + W1 + W2) W_cap, 2 * ex_side)

/- ### `r = 2` Endpoint Case-I & Trace Verifier -/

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

/- ### `r = 3` Top-1 2-Connected Core Endpoint Verifier -/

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

def checkTcoresR3 (m d1 d2 d3 aR yR lam C W W1 W2 W3 delta t_auto : ℕ) : Bool :=
  let n_max := aR + yR
  let checkNoPeel (n_lo n_hi deg_lim : ℕ) : Bool :=
    if n_hi < n_lo then true
    else
      let p1_hi := min (2 * deg_lim) n_hi
      let ok1 := if n_lo ≤ p1_hi then
        [n_lo, p1_hi].all fun n =>
          decide (1000 * min (aR * yR) ((n * n) / 4) + lam * W * n < C * (n - 1))
        else true
      let p2_lo := max n_lo (2 * deg_lim)
      let ok2 := if p2_lo ≤ n_hi then
        ([p2_lo, n_hi].all fun n => decide (1000 * (deg_lim * (n - deg_lim)) + lam * W * n < C * (n - 1))) ||
        ([p2_lo, n_hi].all fun n => decide (1000 * (aR * yR) + lam * W * n < C * (n - 1)))
        else true
      ok1 && ok2
  if yR < t_auto then checkNoPeel (2 * delta) n_max yR
  else
    let ts := (List.range (yR + 1 - t_auto)).map (fun j => t_auto + j)
    let wsScan := ts.foldl (fun (st : ℕ × List ℕ) t =>
      let w1 := m0OfF (getF m d1 (t - 1) false) W1
      let w2 := m0OfF (getF m d2 (t - 1) false) W2
      let w3 := m0OfF (getF m d3 (t - 1) false) W3
      let cw := min st.1 (w1 + w2 + w3)
      (cw, st.2 ++ [cw])) (W, [])
    let ws := wsScan.2
    let deg0 := t_auto - 1
    if !checkNoPeel (2 * delta) n_max deg0 then false
    else
      let K_lay := ts.length - 1
      (List.range ts.length).all fun r =>
        let tr := ts.getD r 0
        let s_lo := 2 * tr
        if n_max < s_lo then true
        else
          let deg_top := if r = K_lay then yR else ts.getD (r + 1) 0 - 1
          let mb := (List.range r).foldl (fun acc j =>
            max acc (1000 * (ts.getD (j + 1) 0 - 1) + lam * ws.getD j W)) (1000 * deg0 + lam * W)
          let bad_below := (List.range r).foldl (fun acc j =>
            let prev := if j = 0 then W else ws.getD (j - 1) W
            acc + 6 * (prev - ws.getD j W)) 0
          let e1 := excOfF (getF m d1 (tr - 1) false) W1 (tr - 1)
          let e2 := excOfF (getF m d2 (tr - 1) false) W2 (tr - 1)
          let e3 := excOfF (getF m d3 (tr - 1) false) W3 (tr - 1)
          let tot_M0 := e1.1 + e2.1 + e3.1
          let tot_ex := 2 * (e1.2 + e2.2 + e3.2)
          let n_cap := if 0 < deg_top then deg_top + (aR * yR) / deg_top else n_max + 1
          let rawCuts := [s_lo, n_max, n_max + 1]
            ++ (if s_lo < 2 * deg_top ∧ 2 * deg_top ≤ n_max then [2 * deg_top] else [])
            ++ (if s_lo < n_cap ∧ n_cap ≤ n_max then [n_cap] else [])
          let cuts := sortDedupNat rawCuts
          (List.range (cuts.length - 1)).all fun ci =>
            let nlo := cuts.getD ci 0
            let nhi := cuts.getD (ci + 1) 0 - 1
            if nhi < nlo then true
            else
              let ePiece (n : ℕ) : ℕ :=
                if nhi ≤ 2 * deg_top then (n * n) / 4
                else if n_cap ≤ nlo then aR * yR
                else deg_top * (n - deg_top)
              let pieceOk (w_sl w_co : ℕ) : Bool :=
                [nlo, nhi].all fun n =>
                  let vh := 1000 * ePiece n + lam * (w_sl * n + w_co)
                  decide (vh < C * (n - 1)) &&
                  if n < n_max then
                    decide (vh + mb + lam * bad_below < C * n) &&
                    decide (vh + mb * (n_max - n) + lam * bad_below < C * (n_max - 1))
                  else true
              pieceOk W 0 || pieceOk tot_M0 tot_ex

def runR3Aux (m d1 d2 d3 aR yR lam fuel C W W1 W2 W3 : ℕ) : Bool :=
  (fuel.repeat (fun (ih : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) => fun C W W1 W2 W3 =>
    if C ≤ lam * W + 1000 then false
    else
      let u_min := C - lam * W
      let delta := u_min / 1000 + 1
      if yR < delta then true
      else
        let t_auto := max delta ((aR + 2) / 2)
        if checkTcoresR3 m d1 d2 d3 aR yR lam C W W1 W2 W3 delta t_auto then true
        else if delta < 2 then false
        else
          let wn1 := m0OfF (getF m d1 (delta - 1) false) W1
          let wn2 := m0OfF (getF m d2 (delta - 1) false) W2
          let wn3 := m0OfF (getF m d3 (delta - 1) false) W3
          let drop1 := W1 - wn1; let drop2 := W2 - wn2; let drop3 := W3 - wn3
          let bestDrop := max drop1 (max drop2 drop3)
          if bestDrop = 0 then false
          else
            let tup :=
              if bestDrop = drop1 then (wn1, W2, W3)
              else if bestDrop = drop2 then (W1, wn2, W3)
              else (W1, W2, wn3)
            let W1' := tup.1; let W2' := tup.2.1; let W3' := tup.2.2
            let W' := min W (W1' + W2' + W3')
            let e1 := epsAllpairsTop1 delta u_min aR yR
            if C ≤ e1 then false
            else ih (C - e1) W' W1' W2' W3')
    (fun _ _ _ _ _ => false)) C W W1 W2 W3

def verifyR3Box (m d1 d2 d3 eFixed W1 W2 W3 : ℕ) (wit : Option (Bool × ℕ)) : Bool :=
  let target := ((4 * m - 1) * (4 * m - 2) + 2) / 3
  let aR := m - 1 - d1 - d2 - d3
  let yR := m - 2 - d1 - d2 - d3
  let nR := aR + yR
  let E_R := aR * yR
  let kn := kneserWinCapR3 m d1 d2 d3 W1 W2 W3
  wit.elim
    (decide (eFixed + E_R + nR * (W1 + W2 + W3) < target) ||
     decide (eFixed + kn.2 + E_R + nR * kn.1 < target))
    fun w =>
      let useKn := w.1; let lam := w.2
      let Wcap := if useKn then kn.1 else W1 + W2 + W3
      let eF := if useKn then eFixed + kn.2 else eFixed
      if lam < 1000 ∨ target ≤ eF ∨ aR = 0 ∨ yR = 0 then false
      else
        let rhs := lam * (target - eF) - (lam - 1000) * E_R
        let c1 := if 1 < rhs then (rhs - 1) / nR else 0
        let c2 := if lam * Wcap + 1 < rhs then (rhs - lam * Wcap - 1) / (nR - 1) else 0
        let C := max c1 c2
        0 < C && runR3Aux m d1 d2 d3 aR yR lam 20 C Wcap W1 W2 W3

/- ### Abstract Residual Specifications (`R1Data`, `R2Data`, `R3Data`) -/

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

def R3Data (eCB e12B : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : Prop :=
  ∃ d1 d2 d3 : ℕ, 1 ≤ d1 ∧ d1 ≤ 7 ∧ d1 ≤ d2 ∧ d2 ≤ d3 ∧ d1 + d2 + d3 ≤ m - 2 ∧
  ∃ W1 W2 W3 : ℕ, W1 ≤ dCSharp m d1 ∧ W2 ≤ dCSharp m d2 ∧ W3 ≤ dCSharp m d3 ∧
    (d1 = d2 → W1 ≤ W2) ∧ (d2 = d3 → W2 ≤ W3) ∧
  ∃ (R : SimpleGraph (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3)))
    (w1 w2 w3 : Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3) → ℕ),
    (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ∧
    (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R)) ∧
    (∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2 ∧ w3 v ≤ W3) ∧
    (4 * m - 1) * (4 * m - 2) ≤ 3 * (eCB m d1 W1 + eCB m d2 W2 + eCB m d3 W3 +
      e12EdgeBound e12B m d1 d2 W1 W2 + e12EdgeBound e12B m d1 d3 W1 W3 + e12EdgeBound e12B m d2 d3 W2 W3 +
      (Finset.univ.filter fun p : Fin (m - 1 - d1 - d2 - d3) × Fin (m - 2 - d1 - d2 - d3) =>
        R.Adj (Sum.inl p.1) (Sum.inr p.2)).card + ∑ v, (w1 v + w2 v + w3 v)) ∧
    (∀ x y, x ≠ y → ∀ k ℓ : ℕ, 3 ≤ k →
      (∀ j : ℕ, j < k → ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧
        P.length ≤ (if x.isLeft = y.isLeft then 2 * m - 4 else 2 * m - 3)) →
      w1 y ≤ tradeT m d1 k (w1 x) ∧ w2 y ≤ tradeT m d2 k (w2 x) ∧ w3 y ≤ tradeT m d3 k (w3 x)) ∧
    (∀ x y, x ≠ y → x.isLeft = y.isLeft →
      (1 ≤ w1 x → 1 ≤ w1 y → 1 ≤ w2 x → 1 ≤ w2 y →
        kappaWin m d1 (w1 x) (w1 y) + kappaWin m d2 (w2 x) (w2 y) ≤ m - 3) ∧
      (1 ≤ w1 x → 1 ≤ w1 y → 1 ≤ w3 x → 1 ≤ w3 y →
        kappaWin m d1 (w1 x) (w1 y) + kappaWin m d3 (w3 x) (w3 y) ≤ m - 3) ∧
      (1 ≤ w2 x → 1 ≤ w2 y → 1 ≤ w3 x → 1 ≤ w3 y →
        kappaWin m d2 (w2 x) (w2 y) + kappaWin m d3 (w3 x) (w3 y) ≤ m - 3))


/-! ### Part 2: 1D-Bracketed Pure-`Int` Tensor PSD Delsarte Certificates & `ValidE12Bound e12_21_35` -/

def maxProd4 (a2 b2 a1 b1 : ℤ) : ℤ :=
  max (max (a2 * a1) (a2 * b1)) (max (b2 * a1) (b2 * b1))

lemma mul_le_maxProd4 {a2 b2 a1 b1 u v : ℤ} (hu1 : a2 ≤ u) (hu2 : u ≤ b2)
    (hv1 : a1 ≤ v) (hv2 : v ≤ b1) : u * v ≤ maxProd4 a2 b2 a1 b1 := by
  unfold maxProd4
  by_cases hv : 0 ≤ v
  · have h1 : u * v ≤ b2 * v := mul_le_mul_of_nonneg_right hu2 hv
    by_cases hb2 : 0 ≤ b2
    · exact h1.trans ((mul_le_mul_of_nonneg_left hv2 hb2).trans (le_trans (le_max_right _ _) (le_max_right _ _)))
    · exact h1.trans ((mul_le_mul_of_nonpos_left hv1 (by omega)).trans (le_trans (le_max_left _ _) (le_max_right _ _)))
  · have h1 : u * v ≤ a2 * v := mul_le_mul_of_nonpos_right hu1 (by omega)
    by_cases ha2 : 0 ≤ a2
    · exact h1.trans ((mul_le_mul_of_nonneg_left hv2 ha2).trans (le_trans (le_max_right _ _) (le_max_left _ _)))
    · exact h1.trans ((mul_le_mul_of_nonpos_left hv1 (by omega)).trans (le_trans (le_max_left _ _) (le_max_left _ _)))

def checkBracket1D (L : ℕ) (cs ss los his : Array (Array ℤ)) : Bool :=
  (List.range cs.size).all fun r =>
    let c := cs.getD r #[]
    let s := ss.getD r #[]
    let lo := los.getD r #[]
    let hi := his.getD r #[]
    (List.range L).all fun x =>
      (List.range L).all fun xp =>
        let dx := (x + L - xp) % L
        let v := c.getD x 0 * c.getD xp 0 + s.getD x 0 * s.getD xp 0
        decide (lo.getD dx 0 ≤ v ∧ v ≤ hi.getD dx 0)

def checkDelsarteOffDx (m d1 d2 : ℕ)
    (lo2 hi2 lo1 hi1 : Array (Array ℤ))
    (coeffs : List (ℕ × ℕ × ℕ)) (M1 : ℤ) (dx : ℕ) : Bool :=
  (List.range (m + d1)).all fun dy =>
    if (dx = 0 ∧ dy = 0) ∨ isForbDelsarte m d1 d2 dx dy then true
    else
      let tot := (coeffs.map fun t =>
        (t.2.2 : ℤ) * maxProd4
          ((lo2.getD t.1 #[]).getD dx 0) ((hi2.getD t.1 #[]).getD dx 0)
          ((lo1.getD t.2.1 #[]).getD dy 0) ((hi1.getD t.2.1 #[]).getD dy 0)).sum
      decide (tot ≤ -M1)

def checkDelsarteCert (m d1 d2 : ℕ)
    (c2s s2s lo2 hi2 c1s s1s lo1 hi1 : Array (Array ℤ))
    (coeffs : List (ℕ × ℕ × ℕ)) (D_hi M1 : ℤ) (target : ℕ) : Bool :=
  let L1 := m + d1
  let L2 := m + d2
  decide (0 < M1) &&
  decide (2 * (1 + (D_hi / M1).toNat) ≤ target) &&
  checkBracket1D L2 c2s s2s lo2 hi2 &&
  checkBracket1D L1 c1s s1s lo1 hi1 &&
  decide ((coeffs.map fun t => (t.2.2 : ℤ) * (hi2.getD t.1 #[]).getD 0 0 * (hi1.getD t.2.1 #[]).getD 0 0).sum ≤ D_hi) &&
  (List.range L2).all (checkDelsarteOffDx m d1 d2 lo2 hi2 lo1 hi1 coeffs M1)

lemma checkDelsarteCert_of_parts (m d1 d2 : ℕ)
    (c2s s2s lo2 hi2 c1s s1s lo1 hi1 : Array (Array ℤ))
    (coeffs : List (ℕ × ℕ × ℕ)) (D_hi M1 : ℤ) (target : ℕ)
    (h1 : (decide (0 < M1) && decide (2 * (1 + (D_hi / M1).toNat) ≤ target) &&
      decide ((coeffs.map fun t => (t.2.2 : ℤ) * (hi2.getD t.1 #[]).getD 0 0 * (hi1.getD t.2.1 #[]).getD 0 0).sum ≤ D_hi)) = true)
    (hbr2 : checkBracket1D (m + d2) c2s s2s lo2 hi2 = true)
    (hbr1 : checkBracket1D (m + d1) c1s s1s lo1 hi1 = true)
    (hoff : ∀ dx < m + d2, checkDelsarteOffDx m d1 d2 lo2 hi2 lo1 hi1 coeffs M1 dx = true) :
    checkDelsarteCert m d1 d2 c2s s2s lo2 hi2 c1s s1s lo1 hi1 coeffs D_hi M1 target = true := by
  unfold checkDelsarteCert
  simp only [Bool.and_eq_true] at h1 ⊢
  refine ⟨⟨⟨⟨⟨h1.1.1, h1.1.2⟩, hbr2⟩, hbr1⟩, h1.2⟩, ?_⟩
  rw [List.all_eq_true]; intro dx hdx; exact hoff dx (List.mem_range.mp hdx)

lemma delsarte_of_cert (m d1 d2 : ℕ) (hm : 5 ≤ m) (hd1 : 1 ≤ d1) (hd12 : d1 ≤ d2)
    (c2s s2s lo2 hi2 c1s s1s lo1 hi1 : Array (Array ℤ))
    (coeffs : List (ℕ × ℕ × ℕ)) (D_hi M1 : ℤ) (target : ℕ)
    (hidx : coeffs.all (fun t => decide (t.1 < c2s.size ∧ t.2.1 < c1s.size)) = true)
    (hchk : checkDelsarteCert m d1 d2 c2s s2s lo2 hi2 c1s s1s lo1 hi1 coeffs D_hi M1 target = true)
    (hCC : CrossAndChordEngines)
    (G : SimpleGraph (Fin ((m + d1) + (m + d2)) ⊕ Fin ((m + d1) + (m + d2))))
    (hG : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (h1a : ∀ i : Fin (m + d1), G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩))
    (h1b : ∀ i : Fin (m + d1), G.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % (m + d1), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + d1); omega⟩))
    (h2a : ∀ i : Fin (m + d2), G.Adj (Sum.inl ⟨(m + d1) + i.val, by omega⟩) (Sum.inr ⟨(m + d1) + i.val, by omega⟩))
    (h2b : ∀ i : Fin (m + d2), G.Adj (Sum.inr ⟨(m + d1) + i.val, by omega⟩)
      (Sum.inl ⟨(m + d1) + (i.val + 1) % (m + d2), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + d2); omega⟩))
    (hmid : ∀ k : ℕ, m ≤ k → k < m + d1 → ¬ (cycleGraph (2 * k) ⊑ G)) :
    (Finset.univ.filter fun p : Fin ((m + d1) + (m + d2)) × Fin ((m + d1) + (m + d2)) =>
      ((p.1.val < m + d1 ∧ m + d1 ≤ p.2.val) ∨ (m + d1 ≤ p.1.val ∧ p.2.val < m + d1)) ∧
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ target := by
  let L1 := m + d1; let L2 := m + d2
  unfold checkDelsarteCert at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hM1, htarget⟩, hbr2⟩, hbr1⟩, hdiag⟩, hoff⟩ := hchk
  have hb2 : ∀ r < c2s.size, ∀ x xp : Fin L2,
      let dx := (x.val + L2 - xp.val) % L2
      let v := (c2s.getD r #[]).getD x.val 0 * (c2s.getD r #[]).getD xp.val 0 +
               (s2s.getD r #[]).getD x.val 0 * (s2s.getD r #[]).getD xp.val 0
      (lo2.getD r #[]).getD dx 0 ≤ v ∧ v ≤ (hi2.getD r #[]).getD dx 0 := by
    intro r hr x xp
    unfold checkBracket1D at hbr2
    have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hbr2 r (List.mem_range.mpr hr))
      x.val (List.mem_range.mpr x.isLt)) xp.val (List.mem_range.mpr xp.isLt)
    simpa using this
  have hb1 : ∀ r < c1s.size, ∀ y yp : Fin L1,
      let dy := (y.val + L1 - yp.val) % L1
      let v := (c1s.getD r #[]).getD y.val 0 * (c1s.getD r #[]).getD yp.val 0 +
               (s1s.getD r #[]).getD y.val 0 * (s1s.getD r #[]).getD yp.val 0
      (lo1.getD r #[]).getD dy 0 ≤ v ∧ v ≤ (hi1.getD r #[]).getD dy 0 := by
    intro r hr y yp
    unfold checkBracket1D at hbr1
    have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hbr1 r (List.mem_range.mpr hr))
      y.val (List.mem_range.mpr y.isLt)) yp.val (List.mem_range.mpr yp.isLt)
    simpa using this
  let terms : List ((Fin L2 → ℤ) × (Fin L2 → ℤ) × (Fin L1 → ℤ) × (Fin L1 → ℤ) × ℕ) :=
    coeffs.map fun t =>
      (fun x => (c2s.getD t.1 #[]).getD x.val 0,
       fun x => (s2s.getD t.1 #[]).getD x.val 0,
       fun y => (c1s.getD t.2.1 #[]).getD y.val 0,
       fun y => (s1s.getD t.2.1 #[]).getD y.val 0,
       t.2.2)
  have hsum_le : ∀ {α : Type} (l : List α) (f g : α → ℤ),
      (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum := by
    intro α l f g h; induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons]; exact add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
  have hD_ok : ∀ (x : Fin L2) (y : Fin L1),
      (terms.map fun t => (t.2.2.2.2 : ℤ) *
        (t.1 x * t.1 x + t.2.1 x * t.2.1 x) *
        (t.2.2.1 y * t.2.2.1 y + t.2.2.2.1 y * t.2.2.2.1 y)).sum ≤ D_hi := by
    intro x y
    refine le_trans ?_ hdiag
    simp only [terms, List.map_map]
    apply hsum_le; intro t ht
    have hti := List.all_eq_true.mp hidx t ht; simp only [decide_eq_true_eq] at hti
    have h2 := (hb2 t.1 hti.1 x x).2
    have h1 := (hb1 t.2.1 hti.2 y y).2
    have hz2 : (x.val + L2 - x.val) % L2 = 0 := by rw [show x.val + L2 - x.val = L2 by omega, Nat.mod_self]
    have hz1 : (y.val + L1 - y.val) % L1 = 0 := by rw [show y.val + L1 - y.val = L1 by omega, Nat.mod_self]
    simp only [hz2] at h2; simp only [hz1] at h1
    have hnn2 : 0 ≤ (c2s.getD t.1 #[]).getD x.val 0 * (c2s.getD t.1 #[]).getD x.val 0 +
        (s2s.getD t.1 #[]).getD x.val 0 * (s2s.getD t.1 #[]).getD x.val 0 :=
      add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have hnn1 : 0 ≤ (c1s.getD t.2.1 #[]).getD y.val 0 * (c1s.getD t.2.1 #[]).getD y.val 0 +
        (s1s.getD t.2.1 #[]).getD y.val 0 * (s1s.getD t.2.1 #[]).getD y.val 0 :=
      add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have hprod : ((c2s.getD t.1 #[]).getD x.val 0 * (c2s.getD t.1 #[]).getD x.val 0 +
          (s2s.getD t.1 #[]).getD x.val 0 * (s2s.getD t.1 #[]).getD x.val 0) *
        ((c1s.getD t.2.1 #[]).getD y.val 0 * (c1s.getD t.2.1 #[]).getD y.val 0 +
          (s1s.getD t.2.1 #[]).getD y.val 0 * (s1s.getD t.2.1 #[]).getD y.val 0) ≤
        (hi2.getD t.1 #[]).getD 0 0 * (hi1.getD t.2.1 #[]).getD 0 0 :=
      mul_le_mul h2 h1 hnn1 (le_trans hnn2 h2)
    have hmul := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg t.2.2)
    simpa [Function.comp, mul_assoc] using hmul
  have hO_ok : ∀ (x x' : Fin L2) (y y' : Fin L1),
      (x ≠ x' ∨ y ≠ y') →
      isForbDelsarte m d1 d2 ((x.val + L2 - x'.val) % L2) ((y.val + L1 - y'.val) % L1) = false →
      (terms.map fun t => (t.2.2.2.2 : ℤ) *
        (t.1 x * t.1 x' + t.2.1 x * t.2.1 x') *
        (t.2.2.1 y * t.2.2.1 y' + t.2.2.2.1 y * t.2.2.2.1 y')).sum ≤ -M1 := by
    intro x x' y y' hne hnf
    let dx := (x.val + L2 - x'.val) % L2
    let dy := (y.val + L1 - y'.val) % L1
    have hne_d : ¬ (dx = 0 ∧ dy = 0) := by
      rintro ⟨hdx, hdy⟩
      have hx : x = x' := Fin.ext (by
        have := x.isLt; have := x'.isLt
        by_cases hle : x'.val ≤ x.val
        · have h1 : (x.val + L2 - x'.val) % L2 = x.val - x'.val := by
            rw [show x.val + L2 - x'.val = (x.val - x'.val) + L2 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have h1 : (x.val + L2 - x'.val) % L2 = x.val + L2 - x'.val := Nat.mod_eq_of_lt (by omega)
          omega)
      have hy : y = y' := Fin.ext (by
        have := y.isLt; have := y'.isLt
        by_cases hle : y'.val ≤ y.val
        · have h1 : (y.val + L1 - y'.val) % L1 = y.val - y'.val := by
            rw [show y.val + L1 - y'.val = (y.val - y'.val) + L1 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have h1 : (y.val + L1 - y'.val) % L1 = y.val + L1 - y'.val := Nat.mod_eq_of_lt (by omega)
          omega)
      rcases hne with h | h <;> contradiction
    have hoff_dx : checkDelsarteOffDx m d1 d2 lo2 hi2 lo1 hi1 coeffs M1 dx = true :=
      List.all_eq_true.mp hoff dx (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
    unfold checkDelsarteOffDx at hoff_dx
    have hoff_d := List.all_eq_true.mp hoff_dx dy (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
    have hcond_f : ¬ ((dx = 0 ∧ dy = 0) ∨ isForbDelsarte m d1 d2 dx dy = true) := by
      rintro (h | h)
      · exact hne_d h
      · simp [dx, dy, hnf] at h
    simp only [hcond_f, ↓reduceIte, decide_eq_true_eq] at hoff_d
    refine le_trans ?_ hoff_d
    simp only [terms, List.map_map]
    apply hsum_le; intro t ht
    have hti := List.all_eq_true.mp hidx t ht; simp only [decide_eq_true_eq] at hti
    have h2 := hb2 t.1 hti.1 x x'
    have h1 := hb1 t.2.1 hti.2 y y'
    have hmp := mul_le_maxProd4 h2.1 h2.2 h1.1 h1.2
    have hmul := mul_le_mul_of_nonneg_left hmp (Nat.cast_nonneg t.2.2)
    simpa [Function.comp, mul_assoc, dx, dy] using hmul
  exact (hCC.2.2.2.2.2.2.2 m d1 d2 hm hd1 hd12 G hG h1a h1b h2a h2b hmid terms D_hi M1 hM1 hD_ok hO_ok).trans htarget

def del_22_c2 : Array (Array ℤ) := #[
  #[100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000],
  #[100000, 96593, 86603, 70711, 50000, 25882, 0, -25882, -50000, -70711, -86603, -96593, -100000, -96593, -86603, -70711, -50000, -25882, 0, 25882, 50000, 70711, 86603, 96593],
  #[100000, 86603, 50000, 0, -50000, -86603, -100000, -86603, -50000, 0, 50000, 86603, 100000, 86603, 50000, 0, -50000, -86603, -100000, -86603, -50000, 0, 50000, 86603],
  #[100000, 70711, 0, -70711, -100000, -70711, 0, 70711, 100000, 70711, 0, -70711, -100000, -70711, 0, 70711, 100000, 70711, 0, -70711, -100000, -70711, 0, 70711],
  #[100000, 50000, -50000, -100000, -50000, 50000, 100000, 50000, -50000, -100000, -50000, 50000, 100000, 50000, -50000, -100000, -50000, 50000, 100000, 50000, -50000, -100000, -50000, 50000],
  #[100000, 25882, -86603, -70711, 50000, 96593, 0, -96593, -50000, 70711, 86603, -25882, -100000, -25882, 86603, 70711, -50000, -96593, 0, 96593, 50000, -70711, -86603, 25882],
  #[100000, 0, -100000, 0, 100000, 0, -100000, 0, 100000, 0, -100000, 0, 100000, 0, -100000, 0, 100000, 0, -100000, 0, 100000, 0, -100000, 0],
  #[100000, -25882, -86603, 70711, 50000, -96593, 0, 96593, -50000, -70711, 86603, 25882, -100000, 25882, 86603, -70711, -50000, 96593, 0, -96593, 50000, 70711, -86603, -25882],
  #[100000, -50000, -50000, 100000, -50000, -50000, 100000, -50000, -50000, 100000, -50000, -50000, 100000, -50000, -50000, 100000, -50000, -50000, 100000, -50000, -50000, 100000, -50000, -50000],
  #[100000, -70711, 0, 70711, -100000, 70711, 0, -70711, 100000, -70711, 0, 70711, -100000, 70711, 0, -70711, 100000, -70711, 0, 70711, -100000, 70711, 0, -70711],
  #[100000, -86603, 50000, 0, -50000, 86603, -100000, 86603, -50000, 0, 50000, -86603, 100000, -86603, 50000, 0, -50000, 86603, -100000, 86603, -50000, 0, 50000, -86603],
  #[100000, -96593, 86603, -70711, 50000, -25882, 0, 25882, -50000, 70711, -86603, 96593, -100000, 96593, -86603, 70711, -50000, 25882, 0, -25882, 50000, -70711, 86603, -96593],
  #[100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000]
]
def del_22_s2 : Array (Array ℤ) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 25882, 50000, 70711, 86603, 96593, 100000, 96593, 86603, 70711, 50000, 25882, 0, -25882, -50000, -70711, -86603, -96593, -100000, -96593, -86603, -70711, -50000, -25882],
  #[0, 50000, 86603, 100000, 86603, 50000, 0, -50000, -86603, -100000, -86603, -50000, 0, 50000, 86603, 100000, 86603, 50000, 0, -50000, -86603, -100000, -86603, -50000],
  #[0, 70711, 100000, 70711, 0, -70711, -100000, -70711, 0, 70711, 100000, 70711, 0, -70711, -100000, -70711, 0, 70711, 100000, 70711, 0, -70711, -100000, -70711],
  #[0, 86603, 86603, 0, -86603, -86603, 0, 86603, 86603, 0, -86603, -86603, 0, 86603, 86603, 0, -86603, -86603, 0, 86603, 86603, 0, -86603, -86603],
  #[0, 96593, 50000, -70711, -86603, 25882, 100000, 25882, -86603, -70711, 50000, 96593, 0, -96593, -50000, 70711, 86603, -25882, -100000, -25882, 86603, 70711, -50000, -96593],
  #[0, 100000, 0, -100000, 0, 100000, 0, -100000, 0, 100000, 0, -100000, 0, 100000, 0, -100000, 0, 100000, 0, -100000, 0, 100000, 0, -100000],
  #[0, 96593, -50000, -70711, 86603, 25882, -100000, 25882, 86603, -70711, -50000, 96593, 0, -96593, 50000, 70711, -86603, -25882, 100000, -25882, -86603, 70711, 50000, -96593],
  #[0, 86603, -86603, 0, 86603, -86603, 0, 86603, -86603, 0, 86603, -86603, 0, 86603, -86603, 0, 86603, -86603, 0, 86603, -86603, 0, 86603, -86603],
  #[0, 70711, -100000, 70711, 0, -70711, 100000, -70711, 0, 70711, -100000, 70711, 0, -70711, 100000, -70711, 0, 70711, -100000, 70711, 0, -70711, 100000, -70711],
  #[0, 50000, -86603, 100000, -86603, 50000, 0, -50000, 86603, -100000, 86603, -50000, 0, 50000, -86603, 100000, -86603, 50000, 0, -50000, 86603, -100000, 86603, -50000],
  #[0, 25882, -50000, 70711, -86603, 96593, -100000, 96593, -86603, 70711, -50000, 25882, 0, -25882, 50000, -70711, 86603, -96593, 100000, -96593, 86603, -70711, 50000, -25882],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]
def del_22_lo2 : Array (Array ℤ) := #[
  #[10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000],
  #[10000000000, 9659300000, 8660300000, 7071100000, 5000000000, 2588191154, 0, -2588234733, -5000079609, -7071143579, -8660329725, -9659343579, -10000091042, -9659343579, -8660329725, -7071143579, -5000079609, -2588234733, 0, 2588191154, 5000000000, 7071100000, 8660300000, 9659300000],
  #[10000000000, 8660300000, 5000000000, 0, -5000079609, -8660300000, -10000079609, -8660300000, -5000079609, 0, 5000000000, 8660300000, 10000000000, 8660300000, 5000000000, 0, -5000079609, -8660300000, -10000079609, -8660300000, -5000079609, 0, 5000000000, 8660300000],
  #[10000000000, 7071100000, 0, -7071100000, -10000091042, -7071100000, 0, 7071100000, 10000000000, 7071100000, 0, -7071100000, -10000091042, -7071100000, 0, 7071100000, 10000000000, 7071100000, 0, -7071100000, -10000091042, -7071100000, 0, 7071100000],
  #[10000000000, 5000000000, -5000079609, -10000079609, -5000079609, 5000000000, 10000000000, 5000000000, -5000079609, -10000079609, -5000079609, 5000000000, 10000000000, 5000000000, -5000079609, -10000079609, -5000079609, 5000000000, 10000000000, 5000000000, -5000079609, -10000079609, -5000079609, 5000000000],
  #[10000000000, 2588191154, -8660329725, -7071143579, 5000000000, 9659300000, 0, -9659343579, -5000079609, 7071100000, 8660300000, -2588234733, -10000091042, -2588234733, 8660300000, 7071100000, -5000079609, -9659343579, 0, 9659300000, 5000000000, -7071143579, -8660329725, 2588191154],
  #[10000000000, 0, -10000000000, 0, 10000000000, 0, -10000000000, 0, 10000000000, 0, -10000000000, 0, 10000000000, 0, -10000000000, 0, 10000000000, 0, -10000000000, 0, 10000000000, 0, -10000000000, 0],
  #[10000000000, -2588234733, -8660329725, 7071100000, 5000000000, -9659343579, 0, 9659300000, -5000079609, -7071143579, 8660300000, 2588191154, -10000091042, 2588191154, 8660300000, -7071143579, -5000079609, 9659300000, 0, -9659343579, 5000000000, 7071100000, -8660329725, -2588234733],
  #[10000000000, -5000079609, -5000079609, 10000000000, -5000079609, -5000079609, 10000000000, -5000079609, -5000079609, 10000000000, -5000079609, -5000079609, 10000000000, -5000079609, -5000079609, 10000000000, -5000079609, -5000079609, 10000000000, -5000079609, -5000079609, 10000000000, -5000079609, -5000079609],
  #[10000000000, -7071100000, 0, 7071100000, -10000091042, 7071100000, 0, -7071100000, 10000000000, -7071100000, 0, 7071100000, -10000091042, 7071100000, 0, -7071100000, 10000000000, -7071100000, 0, 7071100000, -10000091042, 7071100000, 0, -7071100000],
  #[10000000000, -8660300000, 5000000000, 0, -5000079609, 8660300000, -10000079609, 8660300000, -5000079609, 0, 5000000000, -8660300000, 10000000000, -8660300000, 5000000000, 0, -5000079609, 8660300000, -10000079609, 8660300000, -5000079609, 0, 5000000000, -8660300000],
  #[10000000000, -9659343579, 8660300000, -7071143579, 5000000000, -2588234733, 0, 2588191154, -5000079609, 7071100000, -8660329725, 9659300000, -10000091042, 9659300000, -8660329725, 7071100000, -5000079609, 2588191154, 0, -2588234733, 5000000000, -7071143579, 8660300000, -9659343579],
  #[10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000]
]
def del_22_hi2 : Array (Array ℤ) := #[
  #[10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000],
  #[10000091042, 9659343579, 8660329725, 7071143579, 5000079609, 2588234733, 0, -2588191154, -5000000000, -7071100000, -8660300000, -9659300000, -10000000000, -9659300000, -8660300000, -7071100000, -5000000000, -2588191154, 0, 2588234733, 5000079609, 7071143579, 8660329725, 9659343579],
  #[10000079609, 8660300000, 5000079609, 0, -5000000000, -8660300000, -10000000000, -8660300000, -5000000000, 0, 5000079609, 8660300000, 10000079609, 8660300000, 5000079609, 0, -5000000000, -8660300000, -10000000000, -8660300000, -5000000000, 0, 5000079609, 8660300000],
  #[10000091042, 7071100000, 0, -7071100000, -10000000000, -7071100000, 0, 7071100000, 10000091042, 7071100000, 0, -7071100000, -10000000000, -7071100000, 0, 7071100000, 10000091042, 7071100000, 0, -7071100000, -10000000000, -7071100000, 0, 7071100000],
  #[10000079609, 5000079609, -5000000000, -10000000000, -5000000000, 5000079609, 10000079609, 5000079609, -5000000000, -10000000000, -5000000000, 5000079609, 10000079609, 5000079609, -5000000000, -10000000000, -5000000000, 5000079609, 10000079609, 5000079609, -5000000000, -10000000000, -5000000000, 5000079609],
  #[10000091042, 2588234733, -8660300000, -7071100000, 5000079609, 9659343579, 0, -9659300000, -5000000000, 7071143579, 8660329725, -2588191154, -10000000000, -2588191154, 8660329725, 7071143579, -5000000000, -9659300000, 0, 9659343579, 5000079609, -7071100000, -8660300000, 2588234733],
  #[10000000000, 0, -10000000000, 0, 10000000000, 0, -10000000000, 0, 10000000000, 0, -10000000000, 0, 10000000000, 0, -10000000000, 0, 10000000000, 0, -10000000000, 0, 10000000000, 0, -10000000000, 0],
  #[10000091042, -2588191154, -8660300000, 7071143579, 5000079609, -9659300000, 0, 9659343579, -5000000000, -7071100000, 8660329725, 2588234733, -10000000000, 2588234733, 8660329725, -7071100000, -5000000000, 9659343579, 0, -9659300000, 5000079609, 7071143579, -8660300000, -2588191154],
  #[10000079609, -5000000000, -5000000000, 10000079609, -5000000000, -5000000000, 10000079609, -5000000000, -5000000000, 10000079609, -5000000000, -5000000000, 10000079609, -5000000000, -5000000000, 10000079609, -5000000000, -5000000000, 10000079609, -5000000000, -5000000000, 10000079609, -5000000000, -5000000000],
  #[10000091042, -7071100000, 0, 7071100000, -10000000000, 7071100000, 0, -7071100000, 10000091042, -7071100000, 0, 7071100000, -10000000000, 7071100000, 0, -7071100000, 10000091042, -7071100000, 0, 7071100000, -10000000000, 7071100000, 0, -7071100000],
  #[10000079609, -8660300000, 5000079609, 0, -5000000000, 8660300000, -10000000000, 8660300000, -5000000000, 0, 5000079609, -8660300000, 10000079609, -8660300000, 5000079609, 0, -5000000000, 8660300000, -10000000000, 8660300000, -5000000000, 0, 5000079609, -8660300000],
  #[10000091042, -9659300000, 8660329725, -7071100000, 5000079609, -2588191154, 0, 2588234733, -5000000000, 7071143579, -8660300000, 9659343579, -10000000000, 9659343579, -8660300000, 7071143579, -5000000000, 2588234733, 0, -2588191154, 5000079609, -7071100000, 8660329725, -9659300000],
  #[10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000]
]
def del_22_c1 : Array (Array ℤ) := #[
  #[100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000],
  #[100000, 96292, 85442, 68255, 46007, 20346, -6824, -33488, -57668, -77571, -91721, -99069, -99069, -91721, -77571, -57668, -33488, -6824, 20346, 46007, 68255, 85442, 96292],
  #[100000, 85442, 46007, -6824, -57668, -91721, -99069, -77571, -33488, 20346, 68255, 96292, 96292, 68255, 20346, -33488, -77571, -99069, -91721, -57668, -6824, 46007, 85442],
  #[100000, 68255, -6824, -77571, -99069, -57668, 20346, 85442, 96292, 46007, -33488, -91721, -91721, -33488, 46007, 96292, 85442, 20346, -57668, -99069, -77571, -6824, 68255],
  #[100000, 46007, -57668, -99069, -33488, 68255, 96292, 20346, -77571, -91721, -6824, 85442, 85442, -6824, -91721, -77571, 20346, 96292, 68255, -33488, -99069, -57668, 46007],
  #[100000, 20346, -91721, -57668, 68255, 85442, -33488, -99069, -6824, 96292, 46007, -77571, -77571, 46007, 96292, -6824, -99069, -33488, 85442, 68255, -57668, -91721, 20346],
  #[100000, -6824, -99069, 20346, 96292, -33488, -91721, 46007, 85442, -57668, -77571, 68255, 68255, -77571, -57668, 85442, 46007, -91721, -33488, 96292, 20346, -99069, -6824],
  #[100000, -33488, -77571, 85442, 20346, -99069, 46007, 68255, -91721, -6824, 96292, -57668, -57668, 96292, -6824, -91721, 68255, 46007, -99069, 20346, 85442, -77571, -33488],
  #[100000, -57668, -33488, 96292, -77571, -6824, 85442, -91721, 20346, 68255, -99069, 46007, 46007, -99069, 68255, 20346, -91721, 85442, -6824, -77571, 96292, -33488, -57668],
  #[100000, -77571, 20346, 46007, -91721, 96292, -57668, -6824, 68255, -99069, 85442, -33488, -33488, 85442, -99069, 68255, -6824, -57668, 96292, -91721, 46007, 20346, -77571],
  #[100000, -91721, 68255, -33488, -6824, 46007, -77571, 96292, -99069, 85442, -57668, 20346, 20346, -57668, 85442, -99069, 96292, -77571, 46007, -6824, -33488, 68255, -91721],
  #[100000, -99069, 96292, -91721, 85442, -77571, 68255, -57668, 46007, -33488, 20346, -6824, -6824, 20346, -33488, 46007, -57668, 68255, -77571, 85442, -91721, 96292, -99069]
]
def del_22_s1 : Array (Array ℤ) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 26980, 51958, 73084, 88789, 97908, 99767, 94226, 81697, 63109, 39840, 13617, -13617, -39840, -63109, -81697, -94226, -99767, -97908, -88789, -73084, -51958, -26980],
  #[0, 51958, 88789, 99767, 81697, 39840, -13617, -63109, -94226, -97908, -73084, -26980, 26980, 73084, 97908, 94226, 63109, 13617, -39840, -81697, -99767, -88789, -51958],
  #[0, 73084, 99767, 63109, -13617, -81697, -97908, -51958, 26980, 88789, 94226, 39840, -39840, -94226, -88789, -26980, 51958, 97908, 81697, 13617, -63109, -99767, -73084],
  #[0, 88789, 81697, -13617, -94226, -73084, 26980, 97908, 63109, -39840, -99767, -51958, 51958, 99767, 39840, -63109, -97908, -26980, 73084, 94226, 13617, -81697, -88789],
  #[0, 97908, 39840, -81697, -73084, 51958, 94226, -13617, -99767, -26980, 88789, 63109, -63109, -88789, 26980, 99767, 13617, -94226, -51958, 73084, 81697, -39840, -97908],
  #[0, 99767, -13617, -97908, 26980, 94226, -39840, -88789, 51958, 81697, -63109, -73084, 73084, 63109, -81697, -51958, 88789, 39840, -94226, -26980, 97908, 13617, -99767],
  #[0, 94226, -63109, -51958, 97908, -13617, -88789, 73084, 39840, -99767, 26980, 81697, -81697, -26980, 99767, -39840, -73084, 88789, 13617, -97908, 51958, 63109, -94226],
  #[0, 81697, -94226, 26980, 63109, -99767, 51958, 39840, -97908, 73084, 13617, -88789, 88789, -13617, -73084, 97908, -39840, -51958, 99767, -63109, -26980, 94226, -81697],
  #[0, 63109, -97908, 88789, -39840, -26980, 81697, -99767, 73084, -13617, -51958, 94226, -94226, 51958, 13617, -73084, 99767, -81697, 26980, 39840, -88789, 97908, -63109],
  #[0, 39840, -73084, 94226, -99767, 88789, -63109, 26980, 13617, -51958, 81697, -97908, 97908, -81697, 51958, -13617, -26980, 63109, -88789, 99767, -94226, 73084, -39840],
  #[0, 13617, -26980, 39840, -51958, 63109, -73084, 81697, -88789, 94226, -97908, 99767, -99767, 97908, -94226, 88789, -81697, 73084, -63109, 51958, -39840, 26980, -13617]
]
def del_22_lo1 : Array (Array ℤ) := #[
  #[10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000],
  #[9999936180, 9629142182, 8544132360, 6825476748, 4600604140, 2034499254, -682526031, -3348871110, -5766907296, -7757161807, -9172193998, -9906938808, -9906938808, -9172193998, -7757161807, -5766907296, -3348871110, -682526031, 2034499254, 4600604140, 6825476748, 8544132360, 9629142182],
  #[9999936180, 8544132360, 4600604140, -682526031, -5766907296, -9172193998, -9906938808, -7757161807, -3348871110, 2034499254, 6825476748, 9629142182, 9629142182, 6825476748, 2034499254, -3348871110, -7757161807, -9906938808, -9172193998, -5766907296, -682526031, 4600604140, 8544132360],
  #[9999936180, 6825476748, -682526031, -7757161807, -9906938808, -5766907296, 2034499254, 8544132360, 9629142182, 4600604140, -3348871110, -9172193998, -9172193998, -3348871110, 4600604140, 9629142182, 8544132360, 2034499254, -5766907296, -9906938808, -7757161807, -682526031, 6825476748],
  #[9999936180, 4600604140, -5766907296, -9906938808, -3348871110, 6825476748, 9629142182, 2034499254, -7757161807, -9172193998, -682526031, 8544132360, 8544132360, -682526031, -9172193998, -7757161807, 2034499254, 9629142182, 6825476748, -3348871110, -9906938808, -5766907296, 4600604140],
  #[9999936180, 2034499254, -9172193998, -5766907296, 6825476748, 8544132360, -3348871110, -9906938808, -682526031, 9629142182, 4600604140, -7757161807, -7757161807, 4600604140, 9629142182, -682526031, -9906938808, -3348871110, 8544132360, 6825476748, -5766907296, -9172193998, 2034499254],
  #[9999936180, -682526031, -9906938808, 2034499254, 9629142182, -3348871110, -9172193998, 4600604140, 8544132360, -5766907296, -7757161807, 6825476748, 6825476748, -7757161807, -5766907296, 8544132360, 4600604140, -9172193998, -3348871110, 9629142182, 2034499254, -9906938808, -682526031],
  #[9999936180, -3348871110, -7757161807, 8544132360, 2034499254, -9906938808, 4600604140, 6825476748, -9172193998, -682526031, 9629142182, -5766907296, -5766907296, 9629142182, -682526031, -9172193998, 6825476748, 4600604140, -9906938808, 2034499254, 8544132360, -7757161807, -3348871110],
  #[9999936180, -5766907296, -3348871110, 9629142182, -7757161807, -682526031, 8544132360, -9172193998, 2034499254, 6825476748, -9906938808, 4600604140, 4600604140, -9906938808, 6825476748, 2034499254, -9172193998, 8544132360, -682526031, -7757161807, 9629142182, -3348871110, -5766907296],
  #[9999936180, -7757161807, 2034499254, 4600604140, -9172193998, 9629142182, -5766907296, -682526031, 6825476748, -9906938808, 8544132360, -3348871110, -3348871110, 8544132360, -9906938808, 6825476748, -682526031, -5766907296, 9629142182, -9172193998, 4600604140, 2034499254, -7757161807],
  #[9999936180, -9172193998, 6825476748, -3348871110, -682526031, 4600604140, -7757161807, 9629142182, -9906938808, 8544132360, -5766907296, 2034499254, 2034499254, -5766907296, 8544132360, -9906938808, 9629142182, -7757161807, 4600604140, -682526031, -3348871110, 6825476748, -9172193998],
  #[9999936180, -9906938808, 9629142182, -9172193998, 8544132360, -7757161807, 6825476748, -5766907296, 4600604140, -3348871110, 2034499254, -682526031, -682526031, 2034499254, -3348871110, 4600604140, -5766907296, 6825476748, -7757161807, 8544132360, -9172193998, 9629142182, -9906938808]
]
def del_22_hi1 : Array (Array ℤ) := #[
  #[10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000],
  #[10000130570, 9629263061, 8544260395, 6825633264, 4600714872, 2034617052, -682350449, -3348700932, -5766749994, -7757076204, -9172016748, -9906826056, -9906826056, -9172016748, -7757076204, -5766749994, -3348700932, -682350449, 2034617052, 4600714872, 6825633264, 8544260395, 9629263061],
  #[10000130570, 8544260395, 4600714872, -682350449, -5766749994, -9172016748, -9906826056, -7757076204, -3348700932, 2034617052, 6825633264, 9629263061, 9629263061, 6825633264, 2034617052, -3348700932, -7757076204, -9906826056, -9172016748, -5766749994, -682350449, 4600714872, 8544260395],
  #[10000130570, 6825633264, -682350449, -7757076204, -9906826056, -5766749994, 2034617052, 8544260395, 9629263061, 4600714872, -3348700932, -9172016748, -9172016748, -3348700932, 4600714872, 9629263061, 8544260395, 2034617052, -5766749994, -9906826056, -7757076204, -682350449, 6825633264],
  #[10000130570, 4600714872, -5766749994, -9906826056, -3348700932, 6825633264, 9629263061, 2034617052, -7757076204, -9172016748, -682350449, 8544260395, 8544260395, -682350449, -9172016748, -7757076204, 2034617052, 9629263061, 6825633264, -3348700932, -9906826056, -5766749994, 4600714872],
  #[10000130570, 2034617052, -9172016748, -5766749994, 6825633264, 8544260395, -3348700932, -9906826056, -682350449, 9629263061, 4600714872, -7757076204, -7757076204, 4600714872, 9629263061, -682350449, -9906826056, -3348700932, 8544260395, 6825633264, -5766749994, -9172016748, 2034617052],
  #[10000130570, -682350449, -9906826056, 2034617052, 9629263061, -3348700932, -9172016748, 4600714872, 8544260395, -5766749994, -7757076204, 6825633264, 6825633264, -7757076204, -5766749994, 8544260395, 4600714872, -9172016748, -3348700932, 9629263061, 2034617052, -9906826056, -682350449],
  #[10000130570, -3348700932, -7757076204, 8544260395, 2034617052, -9906826056, 4600714872, 6825633264, -9172016748, -682350449, 9629263061, -5766749994, -5766749994, 9629263061, -682350449, -9172016748, 6825633264, 4600714872, -9906826056, 2034617052, 8544260395, -7757076204, -3348700932],
  #[10000130570, -5766749994, -3348700932, 9629263061, -7757076204, -682350449, 8544260395, -9172016748, 2034617052, 6825633264, -9906826056, 4600714872, 4600714872, -9906826056, 6825633264, 2034617052, -9172016748, 8544260395, -682350449, -7757076204, 9629263061, -3348700932, -5766749994],
  #[10000130570, -7757076204, 2034617052, 4600714872, -9172016748, 9629263061, -5766749994, -682350449, 6825633264, -9906826056, 8544260395, -3348700932, -3348700932, 8544260395, -9906826056, 6825633264, -682350449, -5766749994, 9629263061, -9172016748, 4600714872, 2034617052, -7757076204],
  #[10000130570, -9172016748, 6825633264, -3348700932, -682350449, 4600714872, -7757076204, 9629263061, -9906826056, 8544260395, -5766749994, 2034617052, 2034617052, -5766749994, 8544260395, -9906826056, 9629263061, -7757076204, 4600714872, -682350449, -3348700932, 6825633264, -9172016748],
  #[10000130570, -9906826056, 9629263061, -9172016748, 8544260395, -7757076204, 6825633264, -5766749994, 4600714872, -3348700932, 2034617052, -682350449, -682350449, 2034617052, -3348700932, 4600714872, -5766749994, 6825633264, -7757076204, 8544260395, -9172016748, 9629263061, -9906826056]
]
def del_22_coeffs : List (ℕ × ℕ × ℕ) := [(0,1,126248), (0,2,52267), (0,3,17239), (0,5,531), (0,6,12512), (0,7,52995), (0,9,36896), (1,0,104960), (1,1,196164), (1,2,101052), (1,3,34431), (1,4,209), (1,5,32362), (1,6,119635), (1,7,59604), (1,8,103962), (1,10,39530), (1,11,55678), (2,0,17859), (2,1,53791), (2,2,50917), (2,4,48213), (2,5,119423), (2,6,107848), (2,7,181576), (2,8,89873), (2,9,93552), (2,10,95880), (2,11,111046), (3,0,20888), (3,1,36551), (3,2,6025), (3,4,40967), (3,5,90294), (3,6,128219), (3,7,116654), (3,8,206755), (3,9,191388), (3,10,152885), (3,11,105453), (4,0,64708), (4,1,112801), (4,2,110988), (4,3,56448), (4,6,66090), (4,7,128613), (4,8,161731), (4,9,205997), (4,10,133482), (4,11,115567), (5,0,99732), (5,1,184860), (5,2,145174), (5,3,181450), (5,4,65505), (5,6,11414), (5,7,61075), (5,8,86933), (5,9,87177), (5,10,122756), (5,11,73992), (6,0,68567), (6,1,138276), (6,2,196534), (6,3,153497), (6,4,202315), (6,5,88401), (6,8,52416), (6,9,65628), (6,10,39252), (6,11,6639), (7,1,79152), (7,2,122368), (7,3,179084), (7,4,116309), (7,5,100934), (7,6,44289), (7,7,92421), (7,8,75388), (7,9,69283), (7,10,16333), (8,1,13302), (8,2,65116), (8,3,65475), (8,4,56277), (8,5,36159), (8,6,101353), (8,7,55377), (8,8,149896), (8,9,101941), (8,10,80873), (8,11,113157), (9,0,24483), (9,2,31546), (9,3,33557), (9,4,40405), (9,5,70014), (9,6,5653), (9,7,46640), (9,8,24903), (9,9,158881), (9,10,219327), (9,11,216165), (10,1,83945), (10,2,48239), (10,3,121437), (10,4,101134), (10,5,39267), (10,6,56904), (10,9,57421), (10,10,209940), (10,11,251690), (11,0,71464), (11,1,82429), (11,2,159744), (11,3,90511), (11,4,165679), (11,5,152597), (11,6,86979), (11,7,55791), (11,10,55778), (11,11,151122), (12,0,42782), (12,1,93626), (12,2,30616), (12,3,79532), (12,4,71782), (12,5,109249), (12,6,83326), (12,7,17391), (12,8,6335), (12,11,22802)]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_22_idx : del_22_coeffs.all (fun t => decide (t.1 < del_22_c2.size ∧ t.2.1 < del_22_c1.size)) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_22_h1 : (decide (0 < (9986281300992982884910930 : ℤ)) && decide (2 * (1 + ((1170615418549459982340546910 : ℤ) / (9986281300992982884910930 : ℤ)).toNat) ≤ 236) && decide ((del_22_coeffs.map fun t => (t.2.2 : ℤ) * (del_22_hi2.getD t.1 #[]).getD 0 0 * (del_22_hi1.getD t.2.1 #[]).getD 0 0).sum ≤ (1170615418549459982340546910 : ℤ))) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_22_br2 : checkBracket1D 24 del_22_c2 del_22_s2 del_22_lo2 del_22_hi2 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_22_br1 : checkBracket1D 23 del_22_c1 del_22_s1 del_22_lo1 del_22_hi1 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_22_dx_0 : checkDelsarteOffDx 22 1 2 del_22_lo2 del_22_hi2 del_22_lo1 del_22_hi1 del_22_coeffs 9986281300992982884910930 0 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_22_dx_1 : checkDelsarteOffDx 22 1 2 del_22_lo2 del_22_hi2 del_22_lo1 del_22_hi1 del_22_coeffs 9986281300992982884910930 1 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_22_dx_2 : checkDelsarteOffDx 22 1 2 del_22_lo2 del_22_hi2 del_22_lo1 del_22_hi1 del_22_coeffs 9986281300992982884910930 2 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_22_dx_3 : checkDelsarteOffDx 22 1 2 del_22_lo2 del_22_hi2 del_22_lo1 del_22_hi1 del_22_coeffs 9986281300992982884910930 3 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_22_dx_4 : checkDelsarteOffDx 22 1 2 del_22_lo2 del_22_hi2 del_22_lo1 del_22_hi1 del_22_coeffs 9986281300992982884910930 4 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_22_dx_5 : checkDelsarteOffDx 22 1 2 del_22_lo2 del_22_hi2 del_22_lo1 del_22_hi1 del_22_coeffs 9986281300992982884910930 5 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_22_dx_6 : checkDelsarteOffDx 22 1 2 del_22_lo2 del_22_hi2 del_22_lo1 del_22_hi1 del_22_coeffs 9986281300992982884910930 6 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_22_dx_7 : checkDelsarteOffDx 22 1 2 del_22_lo2 del_22_hi2 del_22_lo1 del_22_hi1 del_22_coeffs 9986281300992982884910930 7 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_22_dx_8 : checkDelsarteOffDx 22 1 2 del_22_lo2 del_22_hi2 del_22_lo1 del_22_hi1 del_22_coeffs 9986281300992982884910930 8 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_22_dx_9 : checkDelsarteOffDx 22 1 2 del_22_lo2 del_22_hi2 del_22_lo1 del_22_hi1 del_22_coeffs 9986281300992982884910930 9 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_22_dx_10 : checkDelsarteOffDx 22 1 2 del_22_lo2 del_22_hi2 del_22_lo1 del_22_hi1 del_22_coeffs 9986281300992982884910930 10 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_22_dx_11 : checkDelsarteOffDx 22 1 2 del_22_lo2 del_22_hi2 del_22_lo1 del_22_hi1 del_22_coeffs 9986281300992982884910930 11 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_22_dx_12 : checkDelsarteOffDx 22 1 2 del_22_lo2 del_22_hi2 del_22_lo1 del_22_hi1 del_22_coeffs 9986281300992982884910930 12 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_22_dx_13 : checkDelsarteOffDx 22 1 2 del_22_lo2 del_22_hi2 del_22_lo1 del_22_hi1 del_22_coeffs 9986281300992982884910930 13 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_22_dx_14 : checkDelsarteOffDx 22 1 2 del_22_lo2 del_22_hi2 del_22_lo1 del_22_hi1 del_22_coeffs 9986281300992982884910930 14 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_22_dx_15 : checkDelsarteOffDx 22 1 2 del_22_lo2 del_22_hi2 del_22_lo1 del_22_hi1 del_22_coeffs 9986281300992982884910930 15 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_22_dx_16 : checkDelsarteOffDx 22 1 2 del_22_lo2 del_22_hi2 del_22_lo1 del_22_hi1 del_22_coeffs 9986281300992982884910930 16 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_22_dx_17 : checkDelsarteOffDx 22 1 2 del_22_lo2 del_22_hi2 del_22_lo1 del_22_hi1 del_22_coeffs 9986281300992982884910930 17 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_22_dx_18 : checkDelsarteOffDx 22 1 2 del_22_lo2 del_22_hi2 del_22_lo1 del_22_hi1 del_22_coeffs 9986281300992982884910930 18 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_22_dx_19 : checkDelsarteOffDx 22 1 2 del_22_lo2 del_22_hi2 del_22_lo1 del_22_hi1 del_22_coeffs 9986281300992982884910930 19 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_22_dx_20 : checkDelsarteOffDx 22 1 2 del_22_lo2 del_22_hi2 del_22_lo1 del_22_hi1 del_22_coeffs 9986281300992982884910930 20 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_22_dx_21 : checkDelsarteOffDx 22 1 2 del_22_lo2 del_22_hi2 del_22_lo1 del_22_hi1 del_22_coeffs 9986281300992982884910930 21 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_22_dx_22 : checkDelsarteOffDx 22 1 2 del_22_lo2 del_22_hi2 del_22_lo1 del_22_hi1 del_22_coeffs 9986281300992982884910930 22 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_22_dx_23 : checkDelsarteOffDx 22 1 2 del_22_lo2 del_22_hi2 del_22_lo1 del_22_hi1 del_22_coeffs 9986281300992982884910930 23 = true := by decide
set_option maxHeartbeats 800000 in
lemma del_22_ok : checkDelsarteCert 22 1 2 del_22_c2 del_22_s2 del_22_lo2 del_22_hi2 del_22_c1 del_22_s1 del_22_lo1 del_22_hi1 del_22_coeffs 1170615418549459982340546910 9986281300992982884910930 236 = true := by
  apply checkDelsarteCert_of_parts 22 1 2 del_22_c2 del_22_s2 del_22_lo2 del_22_hi2 del_22_c1 del_22_s1 del_22_lo1 del_22_hi1 del_22_coeffs 1170615418549459982340546910 9986281300992982884910930 236 del_22_h1 del_22_br2 del_22_br1
  intro dx hdx; interval_cases dx
  · exact del_22_dx_0
  · exact del_22_dx_1
  · exact del_22_dx_2
  · exact del_22_dx_3
  · exact del_22_dx_4
  · exact del_22_dx_5
  · exact del_22_dx_6
  · exact del_22_dx_7
  · exact del_22_dx_8
  · exact del_22_dx_9
  · exact del_22_dx_10
  · exact del_22_dx_11
  · exact del_22_dx_12
  · exact del_22_dx_13
  · exact del_22_dx_14
  · exact del_22_dx_15
  · exact del_22_dx_16
  · exact del_22_dx_17
  · exact del_22_dx_18
  · exact del_22_dx_19
  · exact del_22_dx_20
  · exact del_22_dx_21
  · exact del_22_dx_22
  · exact del_22_dx_23

def del_23_c2 : Array (Array ℤ) := #[
  #[1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000],
  #[1000000, 968583, 876307, 728969, 535827, 309017, 62791, -187381, -425779, -637424, -809017, -929776, -992115, -992115, -929776, -809017, -637424, -425779, -187381, 62791, 309017, 535827, 728969, 876307, 968583],
  #[1000000, 876307, 535827, 62791, -425779, -809017, -992115, -929776, -637424, -187381, 309017, 728969, 968583, 968583, 728969, 309017, -187381, -637424, -929776, -992115, -809017, -425779, 62791, 535827, 876307],
  #[1000000, 728969, 62791, -637424, -992115, -809017, -187381, 535827, 968583, 876307, 309017, -425779, -929776, -929776, -425779, 309017, 876307, 968583, 535827, -187381, -809017, -992115, -637424, 62791, 728969],
  #[1000000, 535827, -425779, -992115, -637424, 309017, 968583, 728969, -187381, -929776, -809017, 62791, 876307, 876307, 62791, -809017, -929776, -187381, 728969, 968583, 309017, -637424, -992115, -425779, 535827],
  #[1000000, 309017, -809017, -809017, 309017, 1000000, 309017, -809017, -809017, 309017, 1000000, 309017, -809017, -809017, 309017, 1000000, 309017, -809017, -809017, 309017, 1000000, 309017, -809017, -809017, 309017],
  #[1000000, 62791, -992115, -187381, 968583, 309017, -929776, -425779, 876307, 535827, -809017, -637424, 728969, 728969, -637424, -809017, 535827, 876307, -425779, -929776, 309017, 968583, -187381, -992115, 62791],
  #[1000000, -187381, -929776, 535827, 728969, -809017, -425779, 968583, 62791, -992115, 309017, 876307, -637424, -637424, 876307, 309017, -992115, 62791, 968583, -425779, -809017, 728969, 535827, -929776, -187381],
  #[1000000, -425779, -637424, 968583, -187381, -809017, 876307, 62791, -929776, 728969, 309017, -992115, 535827, 535827, -992115, 309017, 728969, -929776, 62791, 876307, -809017, -187381, 968583, -637424, -425779],
  #[1000000, -637424, -187381, 876307, -929776, 309017, 535827, -992115, 728969, 62791, -809017, 968583, -425779, -425779, 968583, -809017, 62791, 728969, -992115, 535827, 309017, -929776, 876307, -187381, -637424],
  #[1000000, -809017, 309017, 309017, -809017, 1000000, -809017, 309017, 309017, -809017, 1000000, -809017, 309017, 309017, -809017, 1000000, -809017, 309017, 309017, -809017, 1000000, -809017, 309017, 309017, -809017],
  #[1000000, -929776, 728969, -425779, 62791, 309017, -637424, 876307, -992115, 968583, -809017, 535827, -187381, -187381, 535827, -809017, 968583, -992115, 876307, -637424, 309017, 62791, -425779, 728969, -929776],
  #[1000000, -992115, 968583, -929776, 876307, -809017, 728969, -637424, 535827, -425779, 309017, -187381, 62791, 62791, -187381, 309017, -425779, 535827, -637424, 728969, -809017, 876307, -929776, 968583, -992115]
]
def del_23_s2 : Array (Array ℤ) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 248690, 481754, 684547, 844328, 951057, 998027, 982287, 904827, 770513, 587785, 368125, 125333, -125333, -368125, -587785, -770513, -904827, -982287, -998027, -951057, -844328, -684547, -481754, -248690],
  #[0, 481754, 844328, 998027, 904827, 587785, 125333, -368125, -770513, -982287, -951057, -684547, -248690, 248690, 684547, 951057, 982287, 770513, 368125, -125333, -587785, -904827, -998027, -844328, -481754],
  #[0, 684547, 998027, 770513, 125333, -587785, -982287, -844328, -248690, 481754, 951057, 904827, 368125, -368125, -904827, -951057, -481754, 248690, 844328, 982287, 587785, -125333, -770513, -998027, -684547],
  #[0, 844328, 904827, 125333, -770513, -951057, -248690, 684547, 982287, 368125, -587785, -998027, -481754, 481754, 998027, 587785, -368125, -982287, -684547, 248690, 951057, 770513, -125333, -904827, -844328],
  #[0, 951057, 587785, -587785, -951057, 0, 951057, 587785, -587785, -951057, 0, 951057, 587785, -587785, -951057, 0, 951057, 587785, -587785, -951057, 0, 951057, 587785, -587785, -951057],
  #[0, 998027, 125333, -982287, -248690, 951057, 368125, -904827, -481754, 844328, 587785, -770513, -684547, 684547, 770513, -587785, -844328, 481754, 904827, -368125, -951057, 248690, 982287, -125333, -998027],
  #[0, 982287, -368125, -844328, 684547, 587785, -904827, -248690, 998027, -125333, -951057, 481754, 770513, -770513, -481754, 951057, 125333, -998027, 248690, 904827, -587785, -684547, 844328, 368125, -982287],
  #[0, 904827, -770513, -248690, 982287, -587785, -481754, 998027, -368125, -684547, 951057, -125333, -844328, 844328, 125333, -951057, 684547, 368125, -998027, 481754, 587785, -982287, 248690, 770513, -904827],
  #[0, 770513, -982287, 481754, 368125, -951057, 844328, -125333, -684547, 998027, -587785, -248690, 904827, -904827, 248690, 587785, -998027, 684547, 125333, -844328, 951057, -368125, -481754, 982287, -770513],
  #[0, 587785, -951057, 951057, -587785, 0, 587785, -951057, 951057, -587785, 0, 587785, -951057, 951057, -587785, 0, 587785, -951057, 951057, -587785, 0, 587785, -951057, 951057, -587785],
  #[0, 368125, -684547, 904827, -998027, 951057, -770513, 481754, -125333, -248690, 587785, -844328, 982287, -982287, 844328, -587785, 248690, 125333, -481754, 770513, -951057, 998027, -904827, 684547, -368125],
  #[0, 125333, -248690, 368125, -481754, 587785, -684547, 770513, -844328, 904827, -951057, 982287, -998027, 998027, -982287, 951057, -904827, 844328, -770513, 684547, -587785, 481754, -368125, 248690, -125333]
]
def del_23_lo2 : Array (Array ℤ) := #[
  #[1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000],
  #[999999389530, 968582694148, 876306049775, 728967394551, 535826237067, 309016438899, 62789656129, -187382045219, -425780254191, -637424750284, -809017910960, -929777078092, -992115183048, -992115183048, -929777078092, -809017910960, -637424750284, -425780254191, -187382045219, 62789656129, 309016438899, 535826237067, 728967394551, 876306049775, 968582694148],
  #[999999389530, 876306049775, 535826237067, 62789656129, -425780254191, -809017910960, -992115183048, -929777078092, -637424750284, -187382045219, 309016438899, 728967394551, 968582694148, 968582694148, 728967394551, 309016438899, -187382045219, -637424750284, -929777078092, -992115183048, -809017910960, -425780254191, 62789656129, 535826237067, 876306049775],
  #[999999389530, 728967394551, 62789656129, -637424750284, -992115183048, -809017910960, -187382045219, 535826237067, 968582694148, 876306049775, 309016438899, -425780254191, -929777078092, -929777078092, -425780254191, 309016438899, 876306049775, 968582694148, 535826237067, -187382045219, -809017910960, -992115183048, -637424750284, 62789656129, 728967394551],
  #[999999389530, 535826237067, -425780254191, -992115183048, -637424750284, 309016438899, 968582694148, 728967394551, -187382045219, -929777078092, -809017910960, 62789656129, 876306049775, 876306049775, 62789656129, -809017910960, -929777078092, -187382045219, 728967394551, 968582694148, 309016438899, -637424750284, -992115183048, -425780254191, 535826237067],
  #[999999712514, 309017000000, -809017910960, -809017910960, 309017000000, 999999712514, 309017000000, -809017910960, -809017910960, 309017000000, 999999712514, 309017000000, -809017910960, -809017910960, 309017000000, 999999712514, 309017000000, -809017910960, -809017910960, 309017000000, 999999712514, 309017000000, -809017910960, -809017910960, 309017000000],
  #[999999389530, 62789656129, -992115183048, -187382045219, 968582694148, 309016438899, -929777078092, -425780254191, 876306049775, 535826237067, -809017910960, -637424750284, 728967394551, 728967394551, -637424750284, -809017910960, 535826237067, 876306049775, -425780254191, -929777078092, 309016438899, 968582694148, -187382045219, -992115183048, 62789656129],
  #[999999389530, -187382045219, -929777078092, 535826237067, 728967394551, -809017910960, -425780254191, 968582694148, 62789656129, -992115183048, 309016438899, 876306049775, -637424750284, -637424750284, 876306049775, 309016438899, -992115183048, 62789656129, 968582694148, -425780254191, -809017910960, 728967394551, 535826237067, -929777078092, -187382045219],
  #[999999389530, -425780254191, -637424750284, 968582694148, -187382045219, -809017910960, 876306049775, 62789656129, -929777078092, 728967394551, 309016438899, -992115183048, 535826237067, 535826237067, -992115183048, 309016438899, 728967394551, -929777078092, 62789656129, 876306049775, -809017910960, -187382045219, 968582694148, -637424750284, -425780254191],
  #[999999389530, -637424750284, -187382045219, 876306049775, -929777078092, 309016438899, 535826237067, -992115183048, 728967394551, 62789656129, -809017910960, 968582694148, -425780254191, -425780254191, 968582694148, -809017910960, 62789656129, 728967394551, -992115183048, 535826237067, 309016438899, -929777078092, 876306049775, -187382045219, -637424750284],
  #[999999712514, -809017910960, 309017000000, 309017000000, -809017910960, 999999712514, -809017910960, 309017000000, 309017000000, -809017910960, 999999712514, -809017910960, 309017000000, 309017000000, -809017910960, 999999712514, -809017910960, 309017000000, 309017000000, -809017910960, 999999712514, -809017910960, 309017000000, 309017000000, -809017910960],
  #[999999389530, -929777078092, 728967394551, -425780254191, 62789656129, 309016438899, -637424750284, 876306049775, -992115183048, 968582694148, -809017910960, 535826237067, -187382045219, -187382045219, 535826237067, -809017910960, 968582694148, -992115183048, 876306049775, -637424750284, 309016438899, 62789656129, -425780254191, 728967394551, -929777078092],
  #[999999389530, -992115183048, 968582694148, -929777078092, 876306049775, -809017910960, 728967394551, -637424750284, 535826237067, -425780254191, 309016438899, -187382045219, 62789656129, 62789656129, -187382045219, 309016438899, -425780254191, 535826237067, -637424750284, 728967394551, -809017910960, 876306049775, -929777078092, 968582694148, -992115183048]
]
def del_23_hi2 : Array (Array ℤ) := #[
  #[1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000],
  #[1000000923538, 968584050986, 876307342201, 728969274197, 535827692195, 309017629783, 62791267933, -187380839752, -425779000000, -637423525982, -809016221158, -929776000000, -992114233658, -992114233658, -929776000000, -809016221158, -637423525982, -425779000000, -187380839752, 62791267933, 309017629783, 535827692195, 728969274197, 876307342201, 968584050986],
  #[1000000923538, 876307342201, 535827692195, 62791267933, -425779000000, -809016221158, -992114233658, -929776000000, -637423525982, -187380839752, 309017629783, 728969274197, 968584050986, 968584050986, 728969274197, 309017629783, -187380839752, -637423525982, -929776000000, -992114233658, -809016221158, -425779000000, 62791267933, 535827692195, 876307342201],
  #[1000000923538, 728969274197, 62791267933, -637423525982, -992114233658, -809016221158, -187380839752, 535827692195, 968584050986, 876307342201, 309017629783, -425779000000, -929776000000, -929776000000, -425779000000, 309017629783, 876307342201, 968584050986, 535827692195, -187380839752, -809016221158, -992114233658, -637423525982, 62791267933, 728969274197],
  #[1000000923538, 535827692195, -425779000000, -992114233658, -637423525982, 309017629783, 968584050986, 728969274197, -187380839752, -929776000000, -809016221158, 62791267933, 876307342201, 876307342201, 62791267933, -809016221158, -929776000000, -187380839752, 728969274197, 968584050986, 309017629783, -637423525982, -992114233658, -425779000000, 535827692195],
  #[1000000923538, 309017300064, -809017000000, -809017000000, 309017300064, 1000000923538, 309017300064, -809017000000, -809017000000, 309017300064, 1000000923538, 309017300064, -809017000000, -809017000000, 309017300064, 1000000923538, 309017300064, -809017000000, -809017000000, 309017300064, 1000000923538, 309017300064, -809017000000, -809017000000, 309017300064],
  #[1000000923538, 62791267933, -992114233658, -187380839752, 968584050986, 309017629783, -929776000000, -425779000000, 876307342201, 535827692195, -809016221158, -637423525982, 728969274197, 728969274197, -637423525982, -809016221158, 535827692195, 876307342201, -425779000000, -929776000000, 309017629783, 968584050986, -187380839752, -992114233658, 62791267933],
  #[1000000923538, -187380839752, -929776000000, 535827692195, 728969274197, -809016221158, -425779000000, 968584050986, 62791267933, -992114233658, 309017629783, 876307342201, -637423525982, -637423525982, 876307342201, 309017629783, -992114233658, 62791267933, 968584050986, -425779000000, -809016221158, 728969274197, 535827692195, -929776000000, -187380839752],
  #[1000000923538, -425779000000, -637423525982, 968584050986, -187380839752, -809016221158, 876307342201, 62791267933, -929776000000, 728969274197, 309017629783, -992114233658, 535827692195, 535827692195, -992114233658, 309017629783, 728969274197, -929776000000, 62791267933, 876307342201, -809016221158, -187380839752, 968584050986, -637423525982, -425779000000],
  #[1000000923538, -637423525982, -187380839752, 876307342201, -929776000000, 309017629783, 535827692195, -992114233658, 728969274197, 62791267933, -809016221158, 968584050986, -425779000000, -425779000000, 968584050986, -809016221158, 62791267933, 728969274197, -992114233658, 535827692195, 309017629783, -929776000000, 876307342201, -187380839752, -637423525982],
  #[1000000923538, -809017000000, 309017300064, 309017300064, -809017000000, 1000000923538, -809017000000, 309017300064, 309017300064, -809017000000, 1000000923538, -809017000000, 309017300064, 309017300064, -809017000000, 1000000923538, -809017000000, 309017300064, 309017300064, -809017000000, 1000000923538, -809017000000, 309017300064, 309017300064, -809017000000],
  #[1000000923538, -929776000000, 728969274197, -425779000000, 62791267933, 309017629783, -637423525982, 876307342201, -992114233658, 968584050986, -809016221158, 535827692195, -187380839752, -187380839752, 535827692195, -809016221158, 968584050986, -992114233658, 876307342201, -637423525982, 309017629783, 62791267933, -425779000000, 728969274197, -929776000000],
  #[1000000923538, -992114233658, 968584050986, -929776000000, 876307342201, -809016221158, 728969274197, -637423525982, 535827692195, -425779000000, 309017629783, -187380839752, 62791267933, 62791267933, -187380839752, 309017629783, -425779000000, 535827692195, -637423525982, 728969274197, -809016221158, 876307342201, -929776000000, 968584050986, -992114233658]
]
def del_23_c1 : Array (Array ℤ) := #[
  #[1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000],
  #[1000000, 965926, 866025, 707107, 500000, 258819, 0, -258819, -500000, -707107, -866025, -965926, -1000000, -965926, -866025, -707107, -500000, -258819, 0, 258819, 500000, 707107, 866025, 965926],
  #[1000000, 866025, 500000, 0, -500000, -866025, -1000000, -866025, -500000, 0, 500000, 866025, 1000000, 866025, 500000, 0, -500000, -866025, -1000000, -866025, -500000, 0, 500000, 866025],
  #[1000000, 707107, 0, -707107, -1000000, -707107, 0, 707107, 1000000, 707107, 0, -707107, -1000000, -707107, 0, 707107, 1000000, 707107, 0, -707107, -1000000, -707107, 0, 707107],
  #[1000000, 500000, -500000, -1000000, -500000, 500000, 1000000, 500000, -500000, -1000000, -500000, 500000, 1000000, 500000, -500000, -1000000, -500000, 500000, 1000000, 500000, -500000, -1000000, -500000, 500000],
  #[1000000, 258819, -866025, -707107, 500000, 965926, 0, -965926, -500000, 707107, 866025, -258819, -1000000, -258819, 866025, 707107, -500000, -965926, 0, 965926, 500000, -707107, -866025, 258819],
  #[1000000, 0, -1000000, 0, 1000000, 0, -1000000, 0, 1000000, 0, -1000000, 0, 1000000, 0, -1000000, 0, 1000000, 0, -1000000, 0, 1000000, 0, -1000000, 0],
  #[1000000, -258819, -866025, 707107, 500000, -965926, 0, 965926, -500000, -707107, 866025, 258819, -1000000, 258819, 866025, -707107, -500000, 965926, 0, -965926, 500000, 707107, -866025, -258819],
  #[1000000, -500000, -500000, 1000000, -500000, -500000, 1000000, -500000, -500000, 1000000, -500000, -500000, 1000000, -500000, -500000, 1000000, -500000, -500000, 1000000, -500000, -500000, 1000000, -500000, -500000],
  #[1000000, -707107, 0, 707107, -1000000, 707107, 0, -707107, 1000000, -707107, 0, 707107, -1000000, 707107, 0, -707107, 1000000, -707107, 0, 707107, -1000000, 707107, 0, -707107],
  #[1000000, -866025, 500000, 0, -500000, 866025, -1000000, 866025, -500000, 0, 500000, -866025, 1000000, -866025, 500000, 0, -500000, 866025, -1000000, 866025, -500000, 0, 500000, -866025],
  #[1000000, -965926, 866025, -707107, 500000, -258819, 0, 258819, -500000, 707107, -866025, 965926, -1000000, 965926, -866025, 707107, -500000, 258819, 0, -258819, 500000, -707107, 866025, -965926],
  #[1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000]
]
def del_23_s1 : Array (Array ℤ) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 258819, 500000, 707107, 866025, 965926, 1000000, 965926, 866025, 707107, 500000, 258819, 0, -258819, -500000, -707107, -866025, -965926, -1000000, -965926, -866025, -707107, -500000, -258819],
  #[0, 500000, 866025, 1000000, 866025, 500000, 0, -500000, -866025, -1000000, -866025, -500000, 0, 500000, 866025, 1000000, 866025, 500000, 0, -500000, -866025, -1000000, -866025, -500000],
  #[0, 707107, 1000000, 707107, 0, -707107, -1000000, -707107, 0, 707107, 1000000, 707107, 0, -707107, -1000000, -707107, 0, 707107, 1000000, 707107, 0, -707107, -1000000, -707107],
  #[0, 866025, 866025, 0, -866025, -866025, 0, 866025, 866025, 0, -866025, -866025, 0, 866025, 866025, 0, -866025, -866025, 0, 866025, 866025, 0, -866025, -866025],
  #[0, 965926, 500000, -707107, -866025, 258819, 1000000, 258819, -866025, -707107, 500000, 965926, 0, -965926, -500000, 707107, 866025, -258819, -1000000, -258819, 866025, 707107, -500000, -965926],
  #[0, 1000000, 0, -1000000, 0, 1000000, 0, -1000000, 0, 1000000, 0, -1000000, 0, 1000000, 0, -1000000, 0, 1000000, 0, -1000000, 0, 1000000, 0, -1000000],
  #[0, 965926, -500000, -707107, 866025, 258819, -1000000, 258819, 866025, -707107, -500000, 965926, 0, -965926, 500000, 707107, -866025, -258819, 1000000, -258819, -866025, 707107, 500000, -965926],
  #[0, 866025, -866025, 0, 866025, -866025, 0, 866025, -866025, 0, 866025, -866025, 0, 866025, -866025, 0, 866025, -866025, 0, 866025, -866025, 0, 866025, -866025],
  #[0, 707107, -1000000, 707107, 0, -707107, 1000000, -707107, 0, 707107, -1000000, 707107, 0, -707107, 1000000, -707107, 0, 707107, -1000000, 707107, 0, -707107, 1000000, -707107],
  #[0, 500000, -866025, 1000000, -866025, 500000, 0, -500000, 866025, -1000000, 866025, -500000, 0, 500000, -866025, 1000000, -866025, 500000, 0, -500000, 866025, -1000000, 866025, -500000],
  #[0, 258819, -500000, 707107, -866025, 965926, -1000000, 965926, -866025, 707107, -500000, 258819, 0, -258819, 500000, -707107, 866025, -965926, 1000000, -965926, 866025, -707107, 500000, -258819],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]
def del_23_lo1 : Array (Array ℤ) := #[
  #[1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000],
  #[999999300625, 965925564150, 866025000000, 707106564150, 499999300625, 258818839675, 0, -258819275525, -500000309449, -707107000000, -866025762715, -965926000000, -1000000618898, -965926000000, -866025762715, -707107000000, -500000309449, -258819275525, 0, 258818839675, 499999300625, 707106564150, 866025000000, 965925564150],
  #[999999300625, 866025000000, 499999300625, 0, -500000000000, -866025000000, -1000000000000, -866025000000, -500000000000, 0, 499999300625, 866025000000, 999999300625, 866025000000, 499999300625, 0, -500000000000, -866025000000, -1000000000000, -866025000000, -500000000000, 0, 499999300625, 866025000000],
  #[1000000000000, 707107000000, 0, -707107000000, -1000000618898, -707107000000, 0, 707107000000, 1000000000000, 707107000000, 0, -707107000000, -1000000618898, -707107000000, 0, 707107000000, 1000000000000, 707107000000, 0, -707107000000, -1000000618898, -707107000000, 0, 707107000000],
  #[999999300625, 499999300625, -500000000000, -1000000000000, -500000000000, 499999300625, 999999300625, 499999300625, -500000000000, -1000000000000, -500000000000, 499999300625, 999999300625, 499999300625, -500000000000, -1000000000000, -500000000000, 499999300625, 999999300625, 499999300625, -500000000000, -1000000000000, -500000000000, 499999300625],
  #[999999300625, 258818839675, -866025762715, -707107000000, 499999300625, 965925564150, 0, -965926000000, -500000309449, 707106564150, 866025000000, -258819275525, -1000000618898, -258819275525, 866025000000, 707106564150, -500000309449, -965926000000, 0, 965925564150, 499999300625, -707107000000, -866025762715, 258818839675],
  #[1000000000000, 0, -1000000000000, 0, 1000000000000, 0, -1000000000000, 0, 1000000000000, 0, -1000000000000, 0, 1000000000000, 0, -1000000000000, 0, 1000000000000, 0, -1000000000000, 0, 1000000000000, 0, -1000000000000, 0],
  #[999999300625, -258819275525, -866025762715, 707106564150, 499999300625, -965926000000, 0, 965925564150, -500000309449, -707107000000, 866025000000, 258818839675, -1000000618898, 258818839675, 866025000000, -707107000000, -500000309449, 965925564150, 0, -965926000000, 499999300625, 707106564150, -866025762715, -258819275525],
  #[999999300625, -500000000000, -500000000000, 999999300625, -500000000000, -500000000000, 999999300625, -500000000000, -500000000000, 999999300625, -500000000000, -500000000000, 999999300625, -500000000000, -500000000000, 999999300625, -500000000000, -500000000000, 999999300625, -500000000000, -500000000000, 999999300625, -500000000000, -500000000000],
  #[1000000000000, -707107000000, 0, 707107000000, -1000000618898, 707107000000, 0, -707107000000, 1000000000000, -707107000000, 0, 707107000000, -1000000618898, 707107000000, 0, -707107000000, 1000000000000, -707107000000, 0, 707107000000, -1000000618898, 707107000000, 0, -707107000000],
  #[999999300625, -866025000000, 499999300625, 0, -500000000000, 866025000000, -1000000000000, 866025000000, -500000000000, 0, 499999300625, -866025000000, 999999300625, -866025000000, 499999300625, 0, -500000000000, 866025000000, -1000000000000, 866025000000, -500000000000, 0, 499999300625, -866025000000],
  #[999999300625, -965926000000, 866025000000, -707107000000, 499999300625, -258819275525, 0, 258818839675, -500000309449, 707106564150, -866025762715, 965925564150, -1000000618898, 965925564150, -866025762715, 707106564150, -500000309449, 258818839675, 0, -258819275525, 499999300625, -707107000000, 866025000000, -965926000000],
  #[1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000]
]
def del_23_hi1 : Array (Array ℤ) := #[
  #[1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000],
  #[1000000618898, 965926000000, 866025762715, 707107000000, 500000309449, 258819275525, 0, -258818839675, -499999300625, -707106564150, -866025000000, -965925564150, -999999300625, -965925564150, -866025000000, -707106564150, -499999300625, -258818839675, 0, 258819275525, 500000309449, 707107000000, 866025762715, 965926000000],
  #[1000000000000, 866025000000, 500000000000, 0, -499999300625, -866025000000, -999999300625, -866025000000, -499999300625, 0, 500000000000, 866025000000, 1000000000000, 866025000000, 500000000000, 0, -499999300625, -866025000000, -999999300625, -866025000000, -499999300625, 0, 500000000000, 866025000000],
  #[1000000618898, 707107000000, 0, -707107000000, -1000000000000, -707107000000, 0, 707107000000, 1000000618898, 707107000000, 0, -707107000000, -1000000000000, -707107000000, 0, 707107000000, 1000000618898, 707107000000, 0, -707107000000, -1000000000000, -707107000000, 0, 707107000000],
  #[1000000000000, 500000000000, -499999300625, -999999300625, -499999300625, 500000000000, 1000000000000, 500000000000, -499999300625, -999999300625, -499999300625, 500000000000, 1000000000000, 500000000000, -499999300625, -999999300625, -499999300625, 500000000000, 1000000000000, 500000000000, -499999300625, -999999300625, -499999300625, 500000000000],
  #[1000000618898, 258819275525, -866025000000, -707106564150, 500000309449, 965926000000, 0, -965925564150, -499999300625, 707107000000, 866025762715, -258818839675, -999999300625, -258818839675, 866025762715, 707107000000, -499999300625, -965925564150, 0, 965926000000, 500000309449, -707106564150, -866025000000, 258819275525],
  #[1000000000000, 0, -1000000000000, 0, 1000000000000, 0, -1000000000000, 0, 1000000000000, 0, -1000000000000, 0, 1000000000000, 0, -1000000000000, 0, 1000000000000, 0, -1000000000000, 0, 1000000000000, 0, -1000000000000, 0],
  #[1000000618898, -258818839675, -866025000000, 707107000000, 500000309449, -965925564150, 0, 965926000000, -499999300625, -707106564150, 866025762715, 258819275525, -999999300625, 258819275525, 866025762715, -707106564150, -499999300625, 965926000000, 0, -965925564150, 500000309449, 707107000000, -866025000000, -258818839675],
  #[1000000000000, -499999300625, -499999300625, 1000000000000, -499999300625, -499999300625, 1000000000000, -499999300625, -499999300625, 1000000000000, -499999300625, -499999300625, 1000000000000, -499999300625, -499999300625, 1000000000000, -499999300625, -499999300625, 1000000000000, -499999300625, -499999300625, 1000000000000, -499999300625, -499999300625],
  #[1000000618898, -707107000000, 0, 707107000000, -1000000000000, 707107000000, 0, -707107000000, 1000000618898, -707107000000, 0, 707107000000, -1000000000000, 707107000000, 0, -707107000000, 1000000618898, -707107000000, 0, 707107000000, -1000000000000, 707107000000, 0, -707107000000],
  #[1000000000000, -866025000000, 500000000000, 0, -499999300625, 866025000000, -999999300625, 866025000000, -499999300625, 0, 500000000000, -866025000000, 1000000000000, -866025000000, 500000000000, 0, -499999300625, 866025000000, -999999300625, 866025000000, -499999300625, 0, 500000000000, -866025000000],
  #[1000000618898, -965925564150, 866025762715, -707106564150, 500000309449, -258818839675, 0, 258819275525, -499999300625, 707107000000, -866025000000, 965926000000, -999999300625, 965926000000, -866025000000, 707107000000, -499999300625, 258819275525, 0, -258818839675, 500000309449, -707106564150, 866025762715, -965925564150],
  #[1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000]
]
def del_23_coeffs : List (ℕ × ℕ × ℕ) := [(0,1,1458907), (0,2,637131), (0,3,385905), (0,6,496343), (0,7,669429), (0,9,151388), (1,0,1158241), (1,1,2062912), (1,2,1451871), (1,3,399669), (1,4,153657), (1,5,769428), (1,6,817080), (1,7,759636), (1,8,1195984), (1,10,299248), (1,11,645677), (1,12,123652), (2,0,79101), (2,1,630100), (2,2,366451), (2,3,399667), (2,4,855116), (2,5,714587), (2,6,1098851), (2,7,1364478), (2,8,539909), (2,9,1426032), (2,10,993911), (2,11,897474), (2,12,1056544), (3,0,189633), (3,5,973582), (3,6,1056155), (3,7,1099545), (3,8,1910531), (3,9,1553454), (3,10,1624504), (3,11,2113297), (3,12,516567), (4,0,526682), (4,1,1062057), (4,2,613084), (4,5,97814), (4,6,517051), (4,7,1195334), (4,8,1803732), (4,9,2060583), (4,10,1737183), (4,11,977414), (4,12,757833), (5,0,901973), (5,1,1503385), (5,2,1311225), (5,3,1886046), (5,4,807865), (5,7,580383), (5,8,780167), (5,9,1209653), (5,10,1261011), (5,11,946152), (6,0,487945), (6,1,1723709), (6,2,2347180), (6,3,1777661), (6,4,2135685), (6,5,885822), (6,6,12247), (6,9,621364), (6,10,532545), (6,11,31255), (6,12,86556), (7,0,559863), (7,1,982821), (7,2,1383442), (7,3,2340899), (7,4,1191307), (7,5,1298520), (7,6,768713), (7,8,693948), (7,9,391610), (7,10,184872), (7,11,210718), (8,1,597784), (8,2,1069922), (8,3,577936), (8,4,854307), (8,5,599529), (8,6,314833), (8,7,1233412), (8,8,1142165), (8,9,1261380), (8,10,966777), (8,11,764488), (8,12,244092), (9,2,231072), (9,3,475346), (9,4,299717), (9,5,137859), (9,6,619492), (9,7,413222), (9,8,1192253), (9,9,1858261), (9,10,1680347), (9,11,1687960), (9,12,1112148), (10,1,233870), (10,2,2933), (10,3,757664), (10,4,1041851), (10,5,710717), (10,6,209547), (10,7,673870), (10,8,37237), (10,9,418011), (10,10,1965503), (10,11,2840556), (10,12,1314175), (11,0,637253), (11,1,693011), (11,2,1076973), (11,3,1069592), (11,4,970502), (11,5,1420246), (11,6,1228171), (11,7,148188), (11,8,42401), (11,10,636125), (11,11,1813434), (11,12,1115427), (12,0,875167), (12,1,1977093), (12,2,1390743), (12,3,1148848), (12,4,1481788), (12,5,1637364), (12,6,1324474), (12,7,840253), (12,8,75170), (12,11,264657), (12,12,278438)]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_23_idx : del_23_coeffs.all (fun t => decide (t.1 < del_23_c2.size ∧ t.2.1 < del_23_c1.size)) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_23_h1 : (decide (0 < (999913274741042953083576371370 : ℤ)) && decide (2 * (1 + ((129966667685143143896636716332836 : ℤ) / (999913274741042953083576371370 : ℤ)).toNat) ≤ 260) && decide ((del_23_coeffs.map fun t => (t.2.2 : ℤ) * (del_23_hi2.getD t.1 #[]).getD 0 0 * (del_23_hi1.getD t.2.1 #[]).getD 0 0).sum ≤ (129966667685143143896636716332836 : ℤ))) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_23_br2 : checkBracket1D 25 del_23_c2 del_23_s2 del_23_lo2 del_23_hi2 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_23_br1 : checkBracket1D 24 del_23_c1 del_23_s1 del_23_lo1 del_23_hi1 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_23_dx_0 : checkDelsarteOffDx 23 1 2 del_23_lo2 del_23_hi2 del_23_lo1 del_23_hi1 del_23_coeffs 999913274741042953083576371370 0 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_23_dx_1 : checkDelsarteOffDx 23 1 2 del_23_lo2 del_23_hi2 del_23_lo1 del_23_hi1 del_23_coeffs 999913274741042953083576371370 1 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_23_dx_2 : checkDelsarteOffDx 23 1 2 del_23_lo2 del_23_hi2 del_23_lo1 del_23_hi1 del_23_coeffs 999913274741042953083576371370 2 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_23_dx_3 : checkDelsarteOffDx 23 1 2 del_23_lo2 del_23_hi2 del_23_lo1 del_23_hi1 del_23_coeffs 999913274741042953083576371370 3 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_23_dx_4 : checkDelsarteOffDx 23 1 2 del_23_lo2 del_23_hi2 del_23_lo1 del_23_hi1 del_23_coeffs 999913274741042953083576371370 4 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_23_dx_5 : checkDelsarteOffDx 23 1 2 del_23_lo2 del_23_hi2 del_23_lo1 del_23_hi1 del_23_coeffs 999913274741042953083576371370 5 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_23_dx_6 : checkDelsarteOffDx 23 1 2 del_23_lo2 del_23_hi2 del_23_lo1 del_23_hi1 del_23_coeffs 999913274741042953083576371370 6 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_23_dx_7 : checkDelsarteOffDx 23 1 2 del_23_lo2 del_23_hi2 del_23_lo1 del_23_hi1 del_23_coeffs 999913274741042953083576371370 7 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_23_dx_8 : checkDelsarteOffDx 23 1 2 del_23_lo2 del_23_hi2 del_23_lo1 del_23_hi1 del_23_coeffs 999913274741042953083576371370 8 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_23_dx_9 : checkDelsarteOffDx 23 1 2 del_23_lo2 del_23_hi2 del_23_lo1 del_23_hi1 del_23_coeffs 999913274741042953083576371370 9 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_23_dx_10 : checkDelsarteOffDx 23 1 2 del_23_lo2 del_23_hi2 del_23_lo1 del_23_hi1 del_23_coeffs 999913274741042953083576371370 10 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_23_dx_11 : checkDelsarteOffDx 23 1 2 del_23_lo2 del_23_hi2 del_23_lo1 del_23_hi1 del_23_coeffs 999913274741042953083576371370 11 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_23_dx_12 : checkDelsarteOffDx 23 1 2 del_23_lo2 del_23_hi2 del_23_lo1 del_23_hi1 del_23_coeffs 999913274741042953083576371370 12 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_23_dx_13 : checkDelsarteOffDx 23 1 2 del_23_lo2 del_23_hi2 del_23_lo1 del_23_hi1 del_23_coeffs 999913274741042953083576371370 13 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_23_dx_14 : checkDelsarteOffDx 23 1 2 del_23_lo2 del_23_hi2 del_23_lo1 del_23_hi1 del_23_coeffs 999913274741042953083576371370 14 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_23_dx_15 : checkDelsarteOffDx 23 1 2 del_23_lo2 del_23_hi2 del_23_lo1 del_23_hi1 del_23_coeffs 999913274741042953083576371370 15 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_23_dx_16 : checkDelsarteOffDx 23 1 2 del_23_lo2 del_23_hi2 del_23_lo1 del_23_hi1 del_23_coeffs 999913274741042953083576371370 16 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_23_dx_17 : checkDelsarteOffDx 23 1 2 del_23_lo2 del_23_hi2 del_23_lo1 del_23_hi1 del_23_coeffs 999913274741042953083576371370 17 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_23_dx_18 : checkDelsarteOffDx 23 1 2 del_23_lo2 del_23_hi2 del_23_lo1 del_23_hi1 del_23_coeffs 999913274741042953083576371370 18 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_23_dx_19 : checkDelsarteOffDx 23 1 2 del_23_lo2 del_23_hi2 del_23_lo1 del_23_hi1 del_23_coeffs 999913274741042953083576371370 19 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_23_dx_20 : checkDelsarteOffDx 23 1 2 del_23_lo2 del_23_hi2 del_23_lo1 del_23_hi1 del_23_coeffs 999913274741042953083576371370 20 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_23_dx_21 : checkDelsarteOffDx 23 1 2 del_23_lo2 del_23_hi2 del_23_lo1 del_23_hi1 del_23_coeffs 999913274741042953083576371370 21 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_23_dx_22 : checkDelsarteOffDx 23 1 2 del_23_lo2 del_23_hi2 del_23_lo1 del_23_hi1 del_23_coeffs 999913274741042953083576371370 22 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_23_dx_23 : checkDelsarteOffDx 23 1 2 del_23_lo2 del_23_hi2 del_23_lo1 del_23_hi1 del_23_coeffs 999913274741042953083576371370 23 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_23_dx_24 : checkDelsarteOffDx 23 1 2 del_23_lo2 del_23_hi2 del_23_lo1 del_23_hi1 del_23_coeffs 999913274741042953083576371370 24 = true := by decide
set_option maxHeartbeats 800000 in
lemma del_23_ok : checkDelsarteCert 23 1 2 del_23_c2 del_23_s2 del_23_lo2 del_23_hi2 del_23_c1 del_23_s1 del_23_lo1 del_23_hi1 del_23_coeffs 129966667685143143896636716332836 999913274741042953083576371370 260 = true := by
  apply checkDelsarteCert_of_parts 23 1 2 del_23_c2 del_23_s2 del_23_lo2 del_23_hi2 del_23_c1 del_23_s1 del_23_lo1 del_23_hi1 del_23_coeffs 129966667685143143896636716332836 999913274741042953083576371370 260 del_23_h1 del_23_br2 del_23_br1
  intro dx hdx; interval_cases dx
  · exact del_23_dx_0
  · exact del_23_dx_1
  · exact del_23_dx_2
  · exact del_23_dx_3
  · exact del_23_dx_4
  · exact del_23_dx_5
  · exact del_23_dx_6
  · exact del_23_dx_7
  · exact del_23_dx_8
  · exact del_23_dx_9
  · exact del_23_dx_10
  · exact del_23_dx_11
  · exact del_23_dx_12
  · exact del_23_dx_13
  · exact del_23_dx_14
  · exact del_23_dx_15
  · exact del_23_dx_16
  · exact del_23_dx_17
  · exact del_23_dx_18
  · exact del_23_dx_19
  · exact del_23_dx_20
  · exact del_23_dx_21
  · exact del_23_dx_22
  · exact del_23_dx_23
  · exact del_23_dx_24

def del_24_c2 : Array (Array ℤ) := #[
  #[100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000],
  #[100000, 97094, 88546, 74851, 56806, 35460, 12054, -12054, -35460, -56806, -74851, -88546, -97094, -100000, -97094, -88546, -74851, -56806, -35460, -12054, 12054, 35460, 56806, 74851, 88546, 97094],
  #[100000, 88546, 56806, 12054, -35460, -74851, -97094, -97094, -74851, -35460, 12054, 56806, 88546, 100000, 88546, 56806, 12054, -35460, -74851, -97094, -97094, -74851, -35460, 12054, 56806, 88546],
  #[100000, 74851, 12054, -56806, -97094, -88546, -35460, 35460, 88546, 97094, 56806, -12054, -74851, -100000, -74851, -12054, 56806, 97094, 88546, 35460, -35460, -88546, -97094, -56806, 12054, 74851],
  #[100000, 56806, -35460, -97094, -74851, 12054, 88546, 88546, 12054, -74851, -97094, -35460, 56806, 100000, 56806, -35460, -97094, -74851, 12054, 88546, 88546, 12054, -74851, -97094, -35460, 56806],
  #[100000, 35460, -74851, -88546, 12054, 97094, 56806, -56806, -97094, -12054, 88546, 74851, -35460, -100000, -35460, 74851, 88546, -12054, -97094, -56806, 56806, 97094, 12054, -88546, -74851, 35460],
  #[100000, 12054, -97094, -35460, 88546, 56806, -74851, -74851, 56806, 88546, -35460, -97094, 12054, 100000, 12054, -97094, -35460, 88546, 56806, -74851, -74851, 56806, 88546, -35460, -97094, 12054],
  #[100000, -12054, -97094, 35460, 88546, -56806, -74851, 74851, 56806, -88546, -35460, 97094, 12054, -100000, 12054, 97094, -35460, -88546, 56806, 74851, -74851, -56806, 88546, 35460, -97094, -12054],
  #[100000, -35460, -74851, 88546, 12054, -97094, 56806, 56806, -97094, 12054, 88546, -74851, -35460, 100000, -35460, -74851, 88546, 12054, -97094, 56806, 56806, -97094, 12054, 88546, -74851, -35460],
  #[100000, -56806, -35460, 97094, -74851, -12054, 88546, -88546, 12054, 74851, -97094, 35460, 56806, -100000, 56806, 35460, -97094, 74851, 12054, -88546, 88546, -12054, -74851, 97094, -35460, -56806],
  #[100000, -74851, 12054, 56806, -97094, 88546, -35460, -35460, 88546, -97094, 56806, 12054, -74851, 100000, -74851, 12054, 56806, -97094, 88546, -35460, -35460, 88546, -97094, 56806, 12054, -74851],
  #[100000, -88546, 56806, -12054, -35460, 74851, -97094, 97094, -74851, 35460, 12054, -56806, 88546, -100000, 88546, -56806, 12054, 35460, -74851, 97094, -97094, 74851, -35460, -12054, 56806, -88546],
  #[100000, -97094, 88546, -74851, 56806, -35460, 12054, 12054, -35460, 56806, -74851, 88546, -97094, 100000, -97094, 88546, -74851, 56806, -35460, 12054, 12054, -35460, 56806, -74851, 88546, -97094],
  #[100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000]
]
def del_24_s2 : Array (Array ℤ) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 23932, 46472, 66312, 82298, 93502, 99271, 99271, 93502, 82298, 66312, 46472, 23932, 0, -23932, -46472, -66312, -82298, -93502, -99271, -99271, -93502, -82298, -66312, -46472, -23932],
  #[0, 46472, 82298, 99271, 93502, 66312, 23932, -23932, -66312, -93502, -99271, -82298, -46472, 0, 46472, 82298, 99271, 93502, 66312, 23932, -23932, -66312, -93502, -99271, -82298, -46472],
  #[0, 66312, 99271, 82298, 23932, -46472, -93502, -93502, -46472, 23932, 82298, 99271, 66312, 0, -66312, -99271, -82298, -23932, 46472, 93502, 93502, 46472, -23932, -82298, -99271, -66312],
  #[0, 82298, 93502, 23932, -66312, -99271, -46472, 46472, 99271, 66312, -23932, -93502, -82298, 0, 82298, 93502, 23932, -66312, -99271, -46472, 46472, 99271, 66312, -23932, -93502, -82298],
  #[0, 93502, 66312, -46472, -99271, -23932, 82298, 82298, -23932, -99271, -46472, 66312, 93502, 0, -93502, -66312, 46472, 99271, 23932, -82298, -82298, 23932, 99271, 46472, -66312, -93502],
  #[0, 99271, 23932, -93502, -46472, 82298, 66312, -66312, -82298, 46472, 93502, -23932, -99271, 0, 99271, 23932, -93502, -46472, 82298, 66312, -66312, -82298, 46472, 93502, -23932, -99271],
  #[0, 99271, -23932, -93502, 46472, 82298, -66312, -66312, 82298, 46472, -93502, -23932, 99271, 0, -99271, 23932, 93502, -46472, -82298, 66312, 66312, -82298, -46472, 93502, 23932, -99271],
  #[0, 93502, -66312, -46472, 99271, -23932, -82298, 82298, 23932, -99271, 46472, 66312, -93502, 0, 93502, -66312, -46472, 99271, -23932, -82298, 82298, 23932, -99271, 46472, 66312, -93502],
  #[0, 82298, -93502, 23932, 66312, -99271, 46472, 46472, -99271, 66312, 23932, -93502, 82298, 0, -82298, 93502, -23932, -66312, 99271, -46472, -46472, 99271, -66312, -23932, 93502, -82298],
  #[0, 66312, -99271, 82298, -23932, -46472, 93502, -93502, 46472, 23932, -82298, 99271, -66312, 0, 66312, -99271, 82298, -23932, -46472, 93502, -93502, 46472, 23932, -82298, 99271, -66312],
  #[0, 46472, -82298, 99271, -93502, 66312, -23932, -23932, 66312, -93502, 99271, -82298, 46472, 0, -46472, 82298, -99271, 93502, -66312, 23932, 23932, -66312, 93502, -99271, 82298, -46472],
  #[0, 23932, -46472, 66312, -82298, 93502, -99271, 99271, -93502, 82298, -66312, 46472, -23932, 0, 23932, -46472, 66312, -82298, 93502, -99271, 99271, -93502, 82298, -66312, 46472, -23932],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]
def del_24_lo2 : Array (Array ℤ) := #[
  #[10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000],
  #[9999882440, 9709330882, 8854496732, 7485065234, 5680600000, 3545966028, 1205263376, -1205400000, -3546124648, -5680747332, -7485212404, -8854602202, -9709471882, -10000040900, -9709471882, -8854602202, -7485212404, -5680747332, -3546124648, -1205400000, 1205263376, 3545966028, 5680600000, 7485065234, 8854496732, 9709330882],
  #[9999882440, 8854496732, 5680600000, 1205263376, -3546124648, -7485212404, -9709471882, -9709471882, -7485212404, -3546124648, 1205263376, 5680600000, 8854496732, 9999882440, 8854496732, 5680600000, 1205263376, -3546124648, -7485212404, -9709471882, -9709471882, -7485212404, -3546124648, 1205263376, 5680600000, 8854496732],
  #[9999882440, 7485065234, 1205263376, -5680747332, -9709471882, -8854602202, -3546124648, 3545966028, 8854496732, 9709330882, 5680600000, -1205400000, -7485212404, -10000040900, -7485212404, -1205400000, 5680600000, 9709330882, 8854496732, 3545966028, -3546124648, -8854602202, -9709471882, -5680747332, 1205263376, 7485065234],
  #[9999882440, 5680600000, -3546124648, -9709471882, -7485212404, 1205263376, 8854496732, 8854496732, 1205263376, -7485212404, -9709471882, -3546124648, 5680600000, 9999882440, 5680600000, -3546124648, -9709471882, -7485212404, 1205263376, 8854496732, 8854496732, 1205263376, -7485212404, -9709471882, -3546124648, 5680600000],
  #[9999882440, 3545966028, -7485212404, -8854602202, 1205263376, 9709330882, 5680600000, -5680747332, -9709471882, -1205400000, 8854496732, 7485065234, -3546124648, -10000040900, -3546124648, 7485065234, 8854496732, -1205400000, -9709471882, -5680747332, 5680600000, 9709330882, 1205263376, -8854602202, -7485212404, 3545966028],
  #[9999882440, 1205263376, -9709471882, -3546124648, 8854496732, 5680600000, -7485212404, -7485212404, 5680600000, 8854496732, -3546124648, -9709471882, 1205263376, 9999882440, 1205263376, -9709471882, -3546124648, 8854496732, 5680600000, -7485212404, -7485212404, 5680600000, 8854496732, -3546124648, -9709471882, 1205263376],
  #[9999882440, -1205400000, -9709471882, 3545966028, 8854496732, -5680747332, -7485212404, 7485065234, 5680600000, -8854602202, -3546124648, 9709330882, 1205263376, -10000040900, 1205263376, 9709330882, -3546124648, -8854602202, 5680600000, 7485065234, -7485212404, -5680747332, 8854496732, 3545966028, -9709471882, -1205400000],
  #[9999882440, -3546124648, -7485212404, 8854496732, 1205263376, -9709471882, 5680600000, 5680600000, -9709471882, 1205263376, 8854496732, -7485212404, -3546124648, 9999882440, -3546124648, -7485212404, 8854496732, 1205263376, -9709471882, 5680600000, 5680600000, -9709471882, 1205263376, 8854496732, -7485212404, -3546124648],
  #[9999882440, -5680747332, -3546124648, 9709330882, -7485212404, -1205400000, 8854496732, -8854602202, 1205263376, 7485065234, -9709471882, 3545966028, 5680600000, -10000040900, 5680600000, 3545966028, -9709471882, 7485065234, 1205263376, -8854602202, 8854496732, -1205400000, -7485212404, 9709330882, -3546124648, -5680747332],
  #[9999882440, -7485212404, 1205263376, 5680600000, -9709471882, 8854496732, -3546124648, -3546124648, 8854496732, -9709471882, 5680600000, 1205263376, -7485212404, 9999882440, -7485212404, 1205263376, 5680600000, -9709471882, 8854496732, -3546124648, -3546124648, 8854496732, -9709471882, 5680600000, 1205263376, -7485212404],
  #[9999882440, -8854602202, 5680600000, -1205400000, -3546124648, 7485065234, -9709471882, 9709330882, -7485212404, 3545966028, 1205263376, -5680747332, 8854496732, -10000040900, 8854496732, -5680747332, 1205263376, 3545966028, -7485212404, 9709330882, -9709471882, 7485065234, -3546124648, -1205400000, 5680600000, -8854602202],
  #[9999882440, -9709471882, 8854496732, -7485212404, 5680600000, -3546124648, 1205263376, 1205263376, -3546124648, 5680600000, -7485212404, 8854496732, -9709471882, 9999882440, -9709471882, 8854496732, -7485212404, 5680600000, -3546124648, 1205263376, 1205263376, -3546124648, 5680600000, -7485212404, 8854496732, -9709471882],
  #[10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000]
]
def del_24_hi2 : Array (Array ℤ) := #[
  #[10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000],
  #[10000040900, 9709471882, 8854602202, 7485212404, 5680747332, 3546124648, 1205400000, -1205263376, -3545966028, -5680600000, -7485065234, -8854496732, -9709330882, -9999882440, -9709330882, -8854496732, -7485065234, -5680600000, -3545966028, -1205263376, 1205400000, 3546124648, 5680747332, 7485212404, 8854602202, 9709471882],
  #[10000040900, 8854602202, 5680747332, 1205400000, -3545966028, -7485065234, -9709330882, -9709330882, -7485065234, -3545966028, 1205400000, 5680747332, 8854602202, 10000040900, 8854602202, 5680747332, 1205400000, -3545966028, -7485065234, -9709330882, -9709330882, -7485065234, -3545966028, 1205400000, 5680747332, 8854602202],
  #[10000040900, 7485212404, 1205400000, -5680600000, -9709330882, -8854496732, -3545966028, 3546124648, 8854602202, 9709471882, 5680747332, -1205263376, -7485065234, -9999882440, -7485065234, -1205263376, 5680747332, 9709471882, 8854602202, 3546124648, -3545966028, -8854496732, -9709330882, -5680600000, 1205400000, 7485212404],
  #[10000040900, 5680747332, -3545966028, -9709330882, -7485065234, 1205400000, 8854602202, 8854602202, 1205400000, -7485065234, -9709330882, -3545966028, 5680747332, 10000040900, 5680747332, -3545966028, -9709330882, -7485065234, 1205400000, 8854602202, 8854602202, 1205400000, -7485065234, -9709330882, -3545966028, 5680747332],
  #[10000040900, 3546124648, -7485065234, -8854496732, 1205400000, 9709471882, 5680747332, -5680600000, -9709330882, -1205263376, 8854602202, 7485212404, -3545966028, -9999882440, -3545966028, 7485212404, 8854602202, -1205263376, -9709330882, -5680600000, 5680747332, 9709471882, 1205400000, -8854496732, -7485065234, 3546124648],
  #[10000040900, 1205400000, -9709330882, -3545966028, 8854602202, 5680747332, -7485065234, -7485065234, 5680747332, 8854602202, -3545966028, -9709330882, 1205400000, 10000040900, 1205400000, -9709330882, -3545966028, 8854602202, 5680747332, -7485065234, -7485065234, 5680747332, 8854602202, -3545966028, -9709330882, 1205400000],
  #[10000040900, -1205263376, -9709330882, 3546124648, 8854602202, -5680600000, -7485065234, 7485212404, 5680747332, -8854496732, -3545966028, 9709471882, 1205400000, -9999882440, 1205400000, 9709471882, -3545966028, -8854496732, 5680747332, 7485212404, -7485065234, -5680600000, 8854602202, 3546124648, -9709330882, -1205263376],
  #[10000040900, -3545966028, -7485065234, 8854602202, 1205400000, -9709330882, 5680747332, 5680747332, -9709330882, 1205400000, 8854602202, -7485065234, -3545966028, 10000040900, -3545966028, -7485065234, 8854602202, 1205400000, -9709330882, 5680747332, 5680747332, -9709330882, 1205400000, 8854602202, -7485065234, -3545966028],
  #[10000040900, -5680600000, -3545966028, 9709471882, -7485065234, -1205263376, 8854602202, -8854496732, 1205400000, 7485212404, -9709330882, 3546124648, 5680747332, -9999882440, 5680747332, 3546124648, -9709330882, 7485212404, 1205400000, -8854496732, 8854602202, -1205263376, -7485065234, 9709471882, -3545966028, -5680600000],
  #[10000040900, -7485065234, 1205400000, 5680747332, -9709330882, 8854602202, -3545966028, -3545966028, 8854602202, -9709330882, 5680747332, 1205400000, -7485065234, 10000040900, -7485065234, 1205400000, 5680747332, -9709330882, 8854602202, -3545966028, -3545966028, 8854602202, -9709330882, 5680747332, 1205400000, -7485065234],
  #[10000040900, -8854496732, 5680747332, -1205263376, -3545966028, 7485212404, -9709330882, 9709471882, -7485065234, 3546124648, 1205400000, -5680600000, 8854602202, -9999882440, 8854602202, -5680600000, 1205400000, 3546124648, -7485065234, 9709471882, -9709330882, 7485212404, -3545966028, -1205263376, 5680747332, -8854496732],
  #[10000040900, -9709330882, 8854602202, -7485065234, 5680747332, -3545966028, 1205400000, 1205400000, -3545966028, 5680747332, -7485065234, 8854602202, -9709330882, 10000040900, -9709330882, 8854602202, -7485065234, 5680747332, -3545966028, 1205400000, 1205400000, -3545966028, 5680747332, -7485065234, 8854602202, -9709330882],
  #[10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000]
]
def del_24_c1 : Array (Array ℤ) := #[
  #[100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000],
  #[100000, 96858, 87631, 72897, 53583, 30902, 6279, -18738, -42578, -63742, -80902, -92978, -99211, -99211, -92978, -80902, -63742, -42578, -18738, 6279, 30902, 53583, 72897, 87631, 96858],
  #[100000, 87631, 53583, 6279, -42578, -80902, -99211, -92978, -63742, -18738, 30902, 72897, 96858, 96858, 72897, 30902, -18738, -63742, -92978, -99211, -80902, -42578, 6279, 53583, 87631],
  #[100000, 72897, 6279, -63742, -99211, -80902, -18738, 53583, 96858, 87631, 30902, -42578, -92978, -92978, -42578, 30902, 87631, 96858, 53583, -18738, -80902, -99211, -63742, 6279, 72897],
  #[100000, 53583, -42578, -99211, -63742, 30902, 96858, 72897, -18738, -92978, -80902, 6279, 87631, 87631, 6279, -80902, -92978, -18738, 72897, 96858, 30902, -63742, -99211, -42578, 53583],
  #[100000, 30902, -80902, -80902, 30902, 100000, 30902, -80902, -80902, 30902, 100000, 30902, -80902, -80902, 30902, 100000, 30902, -80902, -80902, 30902, 100000, 30902, -80902, -80902, 30902],
  #[100000, 6279, -99211, -18738, 96858, 30902, -92978, -42578, 87631, 53583, -80902, -63742, 72897, 72897, -63742, -80902, 53583, 87631, -42578, -92978, 30902, 96858, -18738, -99211, 6279],
  #[100000, -18738, -92978, 53583, 72897, -80902, -42578, 96858, 6279, -99211, 30902, 87631, -63742, -63742, 87631, 30902, -99211, 6279, 96858, -42578, -80902, 72897, 53583, -92978, -18738],
  #[100000, -42578, -63742, 96858, -18738, -80902, 87631, 6279, -92978, 72897, 30902, -99211, 53583, 53583, -99211, 30902, 72897, -92978, 6279, 87631, -80902, -18738, 96858, -63742, -42578],
  #[100000, -63742, -18738, 87631, -92978, 30902, 53583, -99211, 72897, 6279, -80902, 96858, -42578, -42578, 96858, -80902, 6279, 72897, -99211, 53583, 30902, -92978, 87631, -18738, -63742],
  #[100000, -80902, 30902, 30902, -80902, 100000, -80902, 30902, 30902, -80902, 100000, -80902, 30902, 30902, -80902, 100000, -80902, 30902, 30902, -80902, 100000, -80902, 30902, 30902, -80902],
  #[100000, -92978, 72897, -42578, 6279, 30902, -63742, 87631, -99211, 96858, -80902, 53583, -18738, -18738, 53583, -80902, 96858, -99211, 87631, -63742, 30902, 6279, -42578, 72897, -92978],
  #[100000, -99211, 96858, -92978, 87631, -80902, 72897, -63742, 53583, -42578, 30902, -18738, 6279, 6279, -18738, 30902, -42578, 53583, -63742, 72897, -80902, 87631, -92978, 96858, -99211]
]
def del_24_s1 : Array (Array ℤ) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 24869, 48175, 68455, 84433, 95106, 99803, 98229, 90483, 77051, 58779, 36812, 12533, -12533, -36812, -58779, -77051, -90483, -98229, -99803, -95106, -84433, -68455, -48175, -24869],
  #[0, 48175, 84433, 99803, 90483, 58779, 12533, -36812, -77051, -98229, -95106, -68455, -24869, 24869, 68455, 95106, 98229, 77051, 36812, -12533, -58779, -90483, -99803, -84433, -48175],
  #[0, 68455, 99803, 77051, 12533, -58779, -98229, -84433, -24869, 48175, 95106, 90483, 36812, -36812, -90483, -95106, -48175, 24869, 84433, 98229, 58779, -12533, -77051, -99803, -68455],
  #[0, 84433, 90483, 12533, -77051, -95106, -24869, 68455, 98229, 36812, -58779, -99803, -48175, 48175, 99803, 58779, -36812, -98229, -68455, 24869, 95106, 77051, -12533, -90483, -84433],
  #[0, 95106, 58779, -58779, -95106, 0, 95106, 58779, -58779, -95106, 0, 95106, 58779, -58779, -95106, 0, 95106, 58779, -58779, -95106, 0, 95106, 58779, -58779, -95106],
  #[0, 99803, 12533, -98229, -24869, 95106, 36812, -90483, -48175, 84433, 58779, -77051, -68455, 68455, 77051, -58779, -84433, 48175, 90483, -36812, -95106, 24869, 98229, -12533, -99803],
  #[0, 98229, -36812, -84433, 68455, 58779, -90483, -24869, 99803, -12533, -95106, 48175, 77051, -77051, -48175, 95106, 12533, -99803, 24869, 90483, -58779, -68455, 84433, 36812, -98229],
  #[0, 90483, -77051, -24869, 98229, -58779, -48175, 99803, -36812, -68455, 95106, -12533, -84433, 84433, 12533, -95106, 68455, 36812, -99803, 48175, 58779, -98229, 24869, 77051, -90483],
  #[0, 77051, -98229, 48175, 36812, -95106, 84433, -12533, -68455, 99803, -58779, -24869, 90483, -90483, 24869, 58779, -99803, 68455, 12533, -84433, 95106, -36812, -48175, 98229, -77051],
  #[0, 58779, -95106, 95106, -58779, 0, 58779, -95106, 95106, -58779, 0, 58779, -95106, 95106, -58779, 0, 58779, -95106, 95106, -58779, 0, 58779, -95106, 95106, -58779],
  #[0, 36812, -68455, 90483, -99803, 95106, -77051, 48175, -12533, -24869, 58779, -84433, 98229, -98229, 84433, -58779, 24869, 12533, -48175, 77051, -95106, 99803, -90483, 68455, -36812],
  #[0, 12533, -24869, 36812, -48175, 58779, -68455, 77051, -84433, 90483, -95106, 98229, -99803, 99803, -98229, 95106, -90483, 84433, -77051, 68455, -58779, 48175, -36812, 24869, -12533]
]
def del_24_lo1 : Array (Array ℤ) := #[
  #[10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000],
  #[9999898610, 9685746432, 8763005003, 7289587745, 5358227379, 3090119775, 627835916, -1873892578, -4257860715, -6374337018, -8090269178, -9297859173, -9921229539, -9921229539, -9297859173, -8090269178, -6374337018, -4257860715, -1873892578, 627835916, 3090119775, 5358227379, 7289587745, 8763005003, 9685746432],
  #[9999898610, 8763005003, 5358227379, 627835916, -4257860715, -8090269178, -9921229539, -9297859173, -6374337018, -1873892578, 3090119775, 7289587745, 9685746432, 9685746432, 7289587745, 3090119775, -1873892578, -6374337018, -9297859173, -9921229539, -8090269178, -4257860715, 627835916, 5358227379, 8763005003],
  #[9999898610, 7289587745, 627835916, -6374337018, -9921229539, -8090269178, -1873892578, 5358227379, 9685746432, 8763005003, 3090119775, -4257860715, -9297859173, -9297859173, -4257860715, 3090119775, 8763005003, 9685746432, 5358227379, -1873892578, -8090269178, -9921229539, -6374337018, 627835916, 7289587745],
  #[9999898610, 5358227379, -4257860715, -9921229539, -6374337018, 3090119775, 9685746432, 7289587745, -1873892578, -9297859173, -8090269178, 627835916, 8763005003, 8763005003, 627835916, -8090269178, -9297859173, -1873892578, 7289587745, 9685746432, 3090119775, -6374337018, -9921229539, -4257860715, 5358227379],
  #[10000000000, 3090162763, -8090269178, -8090269178, 3090162763, 10000000000, 3090162763, -8090269178, -8090269178, 3090162763, 10000000000, 3090162763, -8090269178, -8090269178, 3090162763, 10000000000, 3090162763, -8090269178, -8090269178, 3090162763, 10000000000, 3090162763, -8090269178, -8090269178, 3090162763],
  #[9999898610, 627835916, -9921229539, -1873892578, 9685746432, 3090119775, -9297859173, -4257860715, 8763005003, 5358227379, -8090269178, -6374337018, 7289587745, 7289587745, -6374337018, -8090269178, 5358227379, 8763005003, -4257860715, -9297859173, 3090119775, 9685746432, -1873892578, -9921229539, 627835916],
  #[9999898610, -1873892578, -9297859173, 5358227379, 7289587745, -8090269178, -4257860715, 9685746432, 627835916, -9921229539, 3090119775, 8763005003, -6374337018, -6374337018, 8763005003, 3090119775, -9921229539, 627835916, 9685746432, -4257860715, -8090269178, 7289587745, 5358227379, -9297859173, -1873892578],
  #[9999898610, -4257860715, -6374337018, 9685746432, -1873892578, -8090269178, 8763005003, 627835916, -9297859173, 7289587745, 3090119775, -9921229539, 5358227379, 5358227379, -9921229539, 3090119775, 7289587745, -9297859173, 627835916, 8763005003, -8090269178, -1873892578, 9685746432, -6374337018, -4257860715],
  #[9999898610, -6374337018, -1873892578, 8763005003, -9297859173, 3090119775, 5358227379, -9921229539, 7289587745, 627835916, -8090269178, 9685746432, -4257860715, -4257860715, 9685746432, -8090269178, 627835916, 7289587745, -9921229539, 5358227379, 3090119775, -9297859173, 8763005003, -1873892578, -6374337018],
  #[10000000000, -8090269178, 3090162763, 3090162763, -8090269178, 10000000000, -8090269178, 3090162763, 3090162763, -8090269178, 10000000000, -8090269178, 3090162763, 3090162763, -8090269178, 10000000000, -8090269178, 3090162763, 3090162763, -8090269178, 10000000000, -8090269178, 3090162763, 3090162763, -8090269178],
  #[9999898610, -9297859173, 7289587745, -4257860715, 627835916, 3090119775, -6374337018, 8763005003, -9921229539, 9685746432, -8090269178, 5358227379, -1873892578, -1873892578, 5358227379, -8090269178, 9685746432, -9921229539, 8763005003, -6374337018, 3090119775, 627835916, -4257860715, 7289587745, -9297859173],
  #[9999898610, -9921229539, 9685746432, -9297859173, 8763005003, -8090269178, 7289587745, -6374337018, 5358227379, -4257860715, 3090119775, -1873892578, 627835916, 627835916, -1873892578, 3090119775, -4257860715, 5358227379, -6374337018, 7289587745, -8090269178, 8763005003, -9297859173, 9685746432, -9921229539]
]
def del_24_hi1 : Array (Array ℤ) := #[
  #[10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000],
  #[10000104445, 9685906764, 8763145613, 7289785140, 5358361536, 3090217382, 627972098, -1873758388, -4257741317, -6374200000, -8090103955, -9297695861, -9921062215, -9921062215, -9297695861, -8090103955, -6374200000, -4257741317, -1873758388, 627972098, 3090217382, 5358361536, 7289785140, 8763145613, 9685906764],
  #[10000104445, 8763145613, 5358361536, 627972098, -4257741317, -8090103955, -9921062215, -9297695861, -6374200000, -1873758388, 3090217382, 7289785140, 9685906764, 9685906764, 7289785140, 3090217382, -1873758388, -6374200000, -9297695861, -9921062215, -8090103955, -4257741317, 627972098, 5358361536, 8763145613],
  #[10000104445, 7289785140, 627972098, -6374200000, -9921062215, -8090103955, -1873758388, 5358361536, 9685906764, 8763145613, 3090217382, -4257741317, -9297695861, -9297695861, -4257741317, 3090217382, 8763145613, 9685906764, 5358361536, -1873758388, -8090103955, -9921062215, -6374200000, 627972098, 7289785140],
  #[10000104445, 5358361536, -4257741317, -9921062215, -6374200000, 3090217382, 9685906764, 7289785140, -1873758388, -9297695861, -8090103955, 627972098, 8763145613, 8763145613, 627972098, -8090103955, -9297695861, -1873758388, 7289785140, 9685906764, 3090217382, -6374200000, -9921062215, -4257741317, 5358361536],
  #[10000104445, 3090201970, -8090200000, -8090200000, 3090201970, 10000104445, 3090201970, -8090200000, -8090200000, 3090201970, 10000104445, 3090201970, -8090200000, -8090200000, 3090201970, 10000104445, 3090201970, -8090200000, -8090200000, 3090201970, 10000104445, 3090201970, -8090200000, -8090200000, 3090201970],
  #[10000104445, 627972098, -9921062215, -1873758388, 9685906764, 3090217382, -9297695861, -4257741317, 8763145613, 5358361536, -8090103955, -6374200000, 7289785140, 7289785140, -6374200000, -8090103955, 5358361536, 8763145613, -4257741317, -9297695861, 3090217382, 9685906764, -1873758388, -9921062215, 627972098],
  #[10000104445, -1873758388, -9297695861, 5358361536, 7289785140, -8090103955, -4257741317, 9685906764, 627972098, -9921062215, 3090217382, 8763145613, -6374200000, -6374200000, 8763145613, 3090217382, -9921062215, 627972098, 9685906764, -4257741317, -8090103955, 7289785140, 5358361536, -9297695861, -1873758388],
  #[10000104445, -4257741317, -6374200000, 9685906764, -1873758388, -8090103955, 8763145613, 627972098, -9297695861, 7289785140, 3090217382, -9921062215, 5358361536, 5358361536, -9921062215, 3090217382, 7289785140, -9297695861, 627972098, 8763145613, -8090103955, -1873758388, 9685906764, -6374200000, -4257741317],
  #[10000104445, -6374200000, -1873758388, 8763145613, -9297695861, 3090217382, 5358361536, -9921062215, 7289785140, 627972098, -8090103955, 9685906764, -4257741317, -4257741317, 9685906764, -8090103955, 627972098, 7289785140, -9921062215, 5358361536, 3090217382, -9297695861, 8763145613, -1873758388, -6374200000],
  #[10000104445, -8090200000, 3090201970, 3090201970, -8090200000, 10000104445, -8090200000, 3090201970, 3090201970, -8090200000, 10000104445, -8090200000, 3090201970, 3090201970, -8090200000, 10000104445, -8090200000, 3090201970, 3090201970, -8090200000, 10000104445, -8090200000, 3090201970, 3090201970, -8090200000],
  #[10000104445, -9297695861, 7289785140, -4257741317, 627972098, 3090217382, -6374200000, 8763145613, -9921062215, 9685906764, -8090103955, 5358361536, -1873758388, -1873758388, 5358361536, -8090103955, 9685906764, -9921062215, 8763145613, -6374200000, 3090217382, 627972098, -4257741317, 7289785140, -9297695861],
  #[10000104445, -9921062215, 9685906764, -9297695861, 8763145613, -8090103955, 7289785140, -6374200000, 5358361536, -4257741317, 3090217382, -1873758388, 627972098, 627972098, -1873758388, 3090217382, -4257741317, 5358361536, -6374200000, 7289785140, -8090103955, 8763145613, -9297695861, 9685906764, -9921062215]
]
def del_24_coeffs : List (ℕ × ℕ × ℕ) := [(0,1,123640), (0,2,54845), (0,3,24140), (0,5,11254), (0,6,8622), (0,7,74323), (0,8,8946), (0,9,24574), (1,0,137137), (1,1,233923), (1,2,109698), (1,3,36021), (1,6,112313), (1,7,73041), (1,8,148700), (1,9,7889), (1,10,18529), (1,11,11764), (1,12,34332), (2,0,20552), (2,1,89657), (2,2,75361), (2,4,37402), (2,5,92159), (2,6,97304), (2,7,165750), (2,8,61606), (2,9,120130), (2,10,45174), (2,11,117835), (2,12,156880), (3,0,13831), (3,1,32497), (3,2,35929), (3,5,97276), (3,6,127920), (3,7,80673), (3,8,189609), (3,9,145256), (3,10,212508), (3,11,163877), (3,12,152000), (4,0,67837), (4,1,87427), (4,2,80576), (4,3,43343), (4,6,54743), (4,7,137111), (4,8,151976), (4,9,261382), (4,10,218372), (4,11,149616), (4,12,99374), (5,0,72984), (5,1,173383), (5,2,119241), (5,3,178755), (5,4,102647), (5,6,21659), (5,7,70370), (5,8,112797), (5,9,135432), (5,10,143230), (5,11,127839), (5,12,72118), (6,0,90218), (6,1,145183), (6,2,212819), (6,3,163687), (6,4,209991), (6,5,91458), (6,8,63636), (6,9,53424), (6,10,96450), (6,11,64360), (6,12,6967), (7,0,29397), (7,1,123659), (7,2,146595), (7,3,251224), (7,4,166125), (7,5,169058), (7,6,5628), (7,9,82555), (7,10,45312), (7,11,1937), (8,1,39136), (8,2,149583), (8,3,97164), (8,4,125046), (8,5,27874), (8,6,70843), (8,8,134549), (8,9,103674), (8,10,66607), (8,11,48055), (8,12,26697), (9,1,10448), (9,2,17076), (9,3,56498), (9,5,25932), (9,6,28363), (9,7,105808), (9,8,36494), (9,9,172748), (9,10,148337), (9,11,115718), (9,12,150505), (10,1,5523), (10,3,62730), (10,4,63819), (10,5,67688), (10,6,60620), (10,7,16776), (10,8,51414), (10,9,2313), (10,10,174145), (10,11,231474), (10,12,231804), (11,0,24966), (11,1,17759), (11,2,108429), (11,3,54313), (11,4,155570), (11,5,98817), (11,6,65918), (11,7,78226), (11,10,59551), (11,11,232430), (11,12,243895), (12,0,63122), (12,1,202255), (12,2,63943), (12,3,189441), (12,4,100703), (12,5,176486), (12,6,177038), (12,7,67736), (12,8,24564), (12,11,63844), (12,12,167205), (13,0,76774), (13,1,79532), (13,2,108417), (13,3,11951), (13,4,91000), (13,5,102556), (13,6,85751), (13,7,61835), (13,8,17345), (13,12,44336)]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_24_idx : del_24_coeffs.all (fun t => decide (t.1 < del_24_c2.size ∧ t.2.1 < del_24_c1.size)) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_24_h1 : (decide (0 < (9975648364296440878922600 : ℤ)) && decide (2 * (1 + ((1432813888628988092019828000 : ℤ) / (9975648364296440878922600 : ℤ)).toNat) ≤ 288) && decide ((del_24_coeffs.map fun t => (t.2.2 : ℤ) * (del_24_hi2.getD t.1 #[]).getD 0 0 * (del_24_hi1.getD t.2.1 #[]).getD 0 0).sum ≤ (1432813888628988092019828000 : ℤ))) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_24_br2 : checkBracket1D 26 del_24_c2 del_24_s2 del_24_lo2 del_24_hi2 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_24_br1 : checkBracket1D 25 del_24_c1 del_24_s1 del_24_lo1 del_24_hi1 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_24_dx_0 : checkDelsarteOffDx 24 1 2 del_24_lo2 del_24_hi2 del_24_lo1 del_24_hi1 del_24_coeffs 9975648364296440878922600 0 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_24_dx_1 : checkDelsarteOffDx 24 1 2 del_24_lo2 del_24_hi2 del_24_lo1 del_24_hi1 del_24_coeffs 9975648364296440878922600 1 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_24_dx_2 : checkDelsarteOffDx 24 1 2 del_24_lo2 del_24_hi2 del_24_lo1 del_24_hi1 del_24_coeffs 9975648364296440878922600 2 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_24_dx_3 : checkDelsarteOffDx 24 1 2 del_24_lo2 del_24_hi2 del_24_lo1 del_24_hi1 del_24_coeffs 9975648364296440878922600 3 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_24_dx_4 : checkDelsarteOffDx 24 1 2 del_24_lo2 del_24_hi2 del_24_lo1 del_24_hi1 del_24_coeffs 9975648364296440878922600 4 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_24_dx_5 : checkDelsarteOffDx 24 1 2 del_24_lo2 del_24_hi2 del_24_lo1 del_24_hi1 del_24_coeffs 9975648364296440878922600 5 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_24_dx_6 : checkDelsarteOffDx 24 1 2 del_24_lo2 del_24_hi2 del_24_lo1 del_24_hi1 del_24_coeffs 9975648364296440878922600 6 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_24_dx_7 : checkDelsarteOffDx 24 1 2 del_24_lo2 del_24_hi2 del_24_lo1 del_24_hi1 del_24_coeffs 9975648364296440878922600 7 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_24_dx_8 : checkDelsarteOffDx 24 1 2 del_24_lo2 del_24_hi2 del_24_lo1 del_24_hi1 del_24_coeffs 9975648364296440878922600 8 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_24_dx_9 : checkDelsarteOffDx 24 1 2 del_24_lo2 del_24_hi2 del_24_lo1 del_24_hi1 del_24_coeffs 9975648364296440878922600 9 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_24_dx_10 : checkDelsarteOffDx 24 1 2 del_24_lo2 del_24_hi2 del_24_lo1 del_24_hi1 del_24_coeffs 9975648364296440878922600 10 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_24_dx_11 : checkDelsarteOffDx 24 1 2 del_24_lo2 del_24_hi2 del_24_lo1 del_24_hi1 del_24_coeffs 9975648364296440878922600 11 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_24_dx_12 : checkDelsarteOffDx 24 1 2 del_24_lo2 del_24_hi2 del_24_lo1 del_24_hi1 del_24_coeffs 9975648364296440878922600 12 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_24_dx_13 : checkDelsarteOffDx 24 1 2 del_24_lo2 del_24_hi2 del_24_lo1 del_24_hi1 del_24_coeffs 9975648364296440878922600 13 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_24_dx_14 : checkDelsarteOffDx 24 1 2 del_24_lo2 del_24_hi2 del_24_lo1 del_24_hi1 del_24_coeffs 9975648364296440878922600 14 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_24_dx_15 : checkDelsarteOffDx 24 1 2 del_24_lo2 del_24_hi2 del_24_lo1 del_24_hi1 del_24_coeffs 9975648364296440878922600 15 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_24_dx_16 : checkDelsarteOffDx 24 1 2 del_24_lo2 del_24_hi2 del_24_lo1 del_24_hi1 del_24_coeffs 9975648364296440878922600 16 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_24_dx_17 : checkDelsarteOffDx 24 1 2 del_24_lo2 del_24_hi2 del_24_lo1 del_24_hi1 del_24_coeffs 9975648364296440878922600 17 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_24_dx_18 : checkDelsarteOffDx 24 1 2 del_24_lo2 del_24_hi2 del_24_lo1 del_24_hi1 del_24_coeffs 9975648364296440878922600 18 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_24_dx_19 : checkDelsarteOffDx 24 1 2 del_24_lo2 del_24_hi2 del_24_lo1 del_24_hi1 del_24_coeffs 9975648364296440878922600 19 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_24_dx_20 : checkDelsarteOffDx 24 1 2 del_24_lo2 del_24_hi2 del_24_lo1 del_24_hi1 del_24_coeffs 9975648364296440878922600 20 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_24_dx_21 : checkDelsarteOffDx 24 1 2 del_24_lo2 del_24_hi2 del_24_lo1 del_24_hi1 del_24_coeffs 9975648364296440878922600 21 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_24_dx_22 : checkDelsarteOffDx 24 1 2 del_24_lo2 del_24_hi2 del_24_lo1 del_24_hi1 del_24_coeffs 9975648364296440878922600 22 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_24_dx_23 : checkDelsarteOffDx 24 1 2 del_24_lo2 del_24_hi2 del_24_lo1 del_24_hi1 del_24_coeffs 9975648364296440878922600 23 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_24_dx_24 : checkDelsarteOffDx 24 1 2 del_24_lo2 del_24_hi2 del_24_lo1 del_24_hi1 del_24_coeffs 9975648364296440878922600 24 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_24_dx_25 : checkDelsarteOffDx 24 1 2 del_24_lo2 del_24_hi2 del_24_lo1 del_24_hi1 del_24_coeffs 9975648364296440878922600 25 = true := by decide
set_option maxHeartbeats 800000 in
lemma del_24_ok : checkDelsarteCert 24 1 2 del_24_c2 del_24_s2 del_24_lo2 del_24_hi2 del_24_c1 del_24_s1 del_24_lo1 del_24_hi1 del_24_coeffs 1432813888628988092019828000 9975648364296440878922600 288 = true := by
  apply checkDelsarteCert_of_parts 24 1 2 del_24_c2 del_24_s2 del_24_lo2 del_24_hi2 del_24_c1 del_24_s1 del_24_lo1 del_24_hi1 del_24_coeffs 1432813888628988092019828000 9975648364296440878922600 288 del_24_h1 del_24_br2 del_24_br1
  intro dx hdx; interval_cases dx
  · exact del_24_dx_0
  · exact del_24_dx_1
  · exact del_24_dx_2
  · exact del_24_dx_3
  · exact del_24_dx_4
  · exact del_24_dx_5
  · exact del_24_dx_6
  · exact del_24_dx_7
  · exact del_24_dx_8
  · exact del_24_dx_9
  · exact del_24_dx_10
  · exact del_24_dx_11
  · exact del_24_dx_12
  · exact del_24_dx_13
  · exact del_24_dx_14
  · exact del_24_dx_15
  · exact del_24_dx_16
  · exact del_24_dx_17
  · exact del_24_dx_18
  · exact del_24_dx_19
  · exact del_24_dx_20
  · exact del_24_dx_21
  · exact del_24_dx_22
  · exact del_24_dx_23
  · exact del_24_dx_24
  · exact del_24_dx_25

def del_27_c2 : Array (Array ℤ) := #[
  #[100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000],
  #[100000, 97662, 90758, 79609, 64739, 46841, 26753, 5414, -16178, -37014, -56119, -72600, -85686, -94765, -99414, -99414, -94765, -85686, -72600, -56119, -37014, -16178, 5414, 26753, 46841, 64739, 79609, 90758, 97662],
  #[100000, 90758, 64739, 26753, -16178, -56119, -85686, -99414, -94765, -72600, -37014, 5414, 46841, 79609, 97662, 97662, 79609, 46841, 5414, -37014, -72600, -94765, -99414, -85686, -56119, -16178, 26753, 64739, 90758],
  #[100000, 79609, 26753, -37014, -85686, -99414, -72600, -16178, 46841, 90758, 97662, 64739, 5414, -56119, -94765, -94765, -56119, 5414, 64739, 97662, 90758, 46841, -16178, -72600, -99414, -85686, -37014, 26753, 79609],
  #[100000, 64739, -16178, -85686, -94765, -37014, 46841, 97662, 79609, 5414, -72600, -99414, -56119, 26753, 90758, 90758, 26753, -56119, -99414, -72600, 5414, 79609, 97662, 46841, -37014, -94765, -85686, -16178, 64739],
  #[100000, 46841, -56119, -99414, -37014, 64739, 97662, 26753, -72600, -94765, -16178, 79609, 90758, 5414, -85686, -85686, 5414, 90758, 79609, -16178, -94765, -72600, 26753, 97662, 64739, -37014, -99414, -56119, 46841],
  #[100000, 26753, -85686, -72600, 46841, 97662, 5414, -94765, -56119, 64739, 90758, -16178, -99414, -37014, 79609, 79609, -37014, -99414, -16178, 90758, 64739, -56119, -94765, 5414, 97662, 46841, -72600, -85686, 26753],
  #[100000, 5414, -99414, -16178, 97662, 26753, -94765, -37014, 90758, 46841, -85686, -56119, 79609, 64739, -72600, -72600, 64739, 79609, -56119, -85686, 46841, 90758, -37014, -94765, 26753, 97662, -16178, -99414, 5414],
  #[100000, -16178, -94765, 46841, 79609, -72600, -56119, 90758, 26753, -99414, 5414, 97662, -37014, -85686, 64739, 64739, -85686, -37014, 97662, 5414, -99414, 26753, 90758, -56119, -72600, 79609, 46841, -94765, -16178],
  #[100000, -37014, -72600, 90758, 5414, -94765, 64739, 46841, -99414, 26753, 79609, -85686, -16178, 97662, -56119, -56119, 97662, -16178, -85686, 79609, 26753, -99414, 46841, 64739, -94765, 5414, 90758, -72600, -37014],
  #[100000, -56119, -37014, 97662, -72600, -16178, 90758, -85686, 5414, 79609, -94765, 26753, 64739, -99414, 46841, 46841, -99414, 64739, 26753, -94765, 79609, 5414, -85686, 90758, -16178, -72600, 97662, -37014, -56119],
  #[100000, -72600, 5414, 64739, -99414, 79609, -16178, -56119, 97662, -85686, 26753, 46841, -94765, 90758, -37014, -37014, 90758, -94765, 46841, 26753, -85686, 97662, -56119, -16178, 79609, -99414, 64739, 5414, -72600],
  #[100000, -85686, 46841, 5414, -56119, 90758, -99414, 79609, -37014, -16178, 64739, -94765, 97662, -72600, 26753, 26753, -72600, 97662, -94765, 64739, -16178, -37014, 79609, -99414, 90758, -56119, 5414, 46841, -85686],
  #[100000, -94765, 79609, -56119, 26753, 5414, -37014, 64739, -85686, 97662, -99414, 90758, -72600, 46841, -16178, -16178, 46841, -72600, 90758, -99414, 97662, -85686, 64739, -37014, 5414, 26753, -56119, 79609, -94765],
  #[100000, -99414, 97662, -94765, 90758, -85686, 79609, -72600, 64739, -56119, 46841, -37014, 26753, -16178, 5414, 5414, -16178, 26753, -37014, 46841, -56119, 64739, -72600, 79609, -85686, 90758, -94765, 97662, -99414]
]
def del_27_s2 : Array (Array ℤ) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 21497, 41989, 60517, 76216, 88351, 96355, 99853, 98683, 92898, 82769, 68770, 51555, 31930, 10812, -10812, -31930, -51555, -68770, -82769, -92898, -98683, -99853, -96355, -88351, -76216, -60517, -41989, -21497],
  #[0, 41989, 76216, 96355, 98683, 82769, 51555, 10812, -31930, -68770, -92898, -99853, -88351, -60517, -21497, 21497, 60517, 88351, 99853, 92898, 68770, 31930, -10812, -51555, -82769, -98683, -96355, -76216, -41989],
  #[0, 60517, 96355, 92898, 51555, -10812, -68770, -98683, -88351, -41989, 21497, 76216, 99853, 82769, 31930, -31930, -82769, -99853, -76216, -21497, 41989, 88351, 98683, 68770, 10812, -51555, -92898, -96355, -60517],
  #[0, 76216, 98683, 51555, -31930, -92898, -88351, -21497, 60517, 99853, 68770, -10812, -82769, -96355, -41989, 41989, 96355, 82769, 10812, -68770, -99853, -60517, 21497, 88351, 92898, 31930, -51555, -98683, -76216],
  #[0, 88351, 82769, -10812, -92898, -76216, 21497, 96355, 68770, -31930, -98683, -60517, 41989, 99853, 51555, -51555, -99853, -41989, 60517, 98683, 31930, -68770, -96355, -21497, 76216, 92898, 10812, -82769, -88351],
  #[0, 96355, 51555, -68770, -88351, 21497, 99853, 31930, -82769, -76216, 41989, 98683, 10812, -92898, -60517, 60517, 92898, -10812, -98683, -41989, 76216, 82769, -31930, -99853, -21497, 88351, 68770, -51555, -96355],
  #[0, 99853, 10812, -98683, -21497, 96355, 31930, -92898, -41989, 88351, 51555, -82769, -60517, 76216, 68770, -68770, -76216, 60517, 82769, -51555, -88351, 41989, 92898, -31930, -96355, 21497, 98683, -10812, -99853],
  #[0, 98683, -31930, -88351, 60517, 68770, -82769, -41989, 96355, 10812, -99853, 21497, 92898, -51555, -76216, 76216, 51555, -92898, -21497, 99853, -10812, -96355, 41989, 82769, -68770, -60517, 88351, 31930, -98683],
  #[0, 92898, -68770, -41989, 99853, -31930, -76216, 88351, 10812, -96355, 60517, 51555, -98683, 21497, 82769, -82769, -21497, 98683, -51555, -60517, 96355, -10812, -88351, 76216, 31930, -99853, 41989, 68770, -92898],
  #[0, 82769, -92898, 21497, 68770, -98683, 41989, 51555, -99853, 60517, 31930, -96355, 76216, 10812, -88351, 88351, -10812, -76216, 96355, -31930, -60517, 99853, -51555, -41989, 98683, -68770, -21497, 92898, -82769],
  #[0, 68770, -99853, 76216, -10812, -60517, 98683, -82769, 21497, 51555, -96355, 88351, -31930, -41989, 92898, -92898, 41989, 31930, -88351, 96355, -51555, -21497, 82769, -98683, 60517, 10812, -76216, 99853, -68770],
  #[0, 51555, -88351, 99853, -82769, 41989, 10812, -60517, 92898, -98683, 76216, -31930, -21497, 68770, -96355, 96355, -68770, 21497, 31930, -76216, 98683, -92898, 60517, -10812, -41989, 82769, -99853, 88351, -51555],
  #[0, 31930, -60517, 82769, -96355, 99853, -92898, 76216, -51555, 21497, 10812, -41989, 68770, -88351, 98683, -98683, 88351, -68770, 41989, -10812, -21497, 51555, -76216, 92898, -99853, 96355, -82769, 60517, -31930],
  #[0, 10812, -21497, 31930, -41989, 51555, -60517, 68770, -76216, 82769, -88351, 92898, -96355, 98683, -99853, 99853, -98683, 96355, -92898, 88351, -82769, 76216, -68770, 60517, -51555, 41989, -31930, 21497, -10812]
]
def del_27_lo2 : Array (Array ℤ) := #[
  #[10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000],
  #[9999900170, 9766170723, 9075702636, 7960880325, 6473807127, 4684017411, 2675224467, 541317879, -1617910074, -3701447270, -5611947093, -7260010734, -8568640842, -9476614330, -9941432883, -9941432883, -9476614330, -8568640842, -7260010734, -5611947093, -3701447270, -1617910074, 541317879, 2675224467, 4684017411, 6473807127, 7960880325, 9075702636, 9766170723],
  #[9999900170, 9075702636, 6473807127, 2675224467, -1617910074, -5611947093, -8568640842, -9941432883, -9476614330, -7260010734, -3701447270, 541317879, 4684017411, 7960880325, 9766170723, 9766170723, 7960880325, 4684017411, 541317879, -3701447270, -7260010734, -9476614330, -9941432883, -8568640842, -5611947093, -1617910074, 2675224467, 6473807127, 9075702636],
  #[9999900170, 7960880325, 2675224467, -3701447270, -8568640842, -9941432883, -7260010734, -1617910074, 4684017411, 9075702636, 9766170723, 6473807127, 541317879, -5611947093, -9476614330, -9476614330, -5611947093, 541317879, 6473807127, 9766170723, 9075702636, 4684017411, -1617910074, -7260010734, -9941432883, -8568640842, -3701447270, 2675224467, 7960880325],
  #[9999900170, 6473807127, -1617910074, -8568640842, -9476614330, -3701447270, 4684017411, 9766170723, 7960880325, 541317879, -7260010734, -9941432883, -5611947093, 2675224467, 9075702636, 9075702636, 2675224467, -5611947093, -9941432883, -7260010734, 541317879, 7960880325, 9766170723, 4684017411, -3701447270, -9476614330, -8568640842, -1617910074, 6473807127],
  #[9999900170, 4684017411, -5611947093, -9941432883, -3701447270, 6473807127, 9766170723, 2675224467, -7260010734, -9476614330, -1617910074, 7960880325, 9075702636, 541317879, -8568640842, -8568640842, 541317879, 9075702636, 7960880325, -1617910074, -9476614330, -7260010734, 2675224467, 9766170723, 6473807127, -3701447270, -9941432883, -5611947093, 4684017411],
  #[9999900170, 2675224467, -8568640842, -7260010734, 4684017411, 9766170723, 541317879, -9476614330, -5611947093, 6473807127, 9075702636, -1617910074, -9941432883, -3701447270, 7960880325, 7960880325, -3701447270, -9941432883, -1617910074, 9075702636, 6473807127, -5611947093, -9476614330, 541317879, 9766170723, 4684017411, -7260010734, -8568640842, 2675224467],
  #[9999900170, 541317879, -9941432883, -1617910074, 9766170723, 2675224467, -9476614330, -3701447270, 9075702636, 4684017411, -8568640842, -5611947093, 7960880325, 6473807127, -7260010734, -7260010734, 6473807127, 7960880325, -5611947093, -8568640842, 4684017411, 9075702636, -3701447270, -9476614330, 2675224467, 9766170723, -1617910074, -9941432883, 541317879],
  #[9999900170, -1617910074, -9476614330, 4684017411, 7960880325, -7260010734, -5611947093, 9075702636, 2675224467, -9941432883, 541317879, 9766170723, -3701447270, -8568640842, 6473807127, 6473807127, -8568640842, -3701447270, 9766170723, 541317879, -9941432883, 2675224467, 9075702636, -5611947093, -7260010734, 7960880325, 4684017411, -9476614330, -1617910074],
  #[9999900170, -3701447270, -7260010734, 9075702636, 541317879, -9476614330, 6473807127, 4684017411, -9941432883, 2675224467, 7960880325, -8568640842, -1617910074, 9766170723, -5611947093, -5611947093, 9766170723, -1617910074, -8568640842, 7960880325, 2675224467, -9941432883, 4684017411, 6473807127, -9476614330, 541317879, 9075702636, -7260010734, -3701447270],
  #[9999900170, -5611947093, -3701447270, 9766170723, -7260010734, -1617910074, 9075702636, -8568640842, 541317879, 7960880325, -9476614330, 2675224467, 6473807127, -9941432883, 4684017411, 4684017411, -9941432883, 6473807127, 2675224467, -9476614330, 7960880325, 541317879, -8568640842, 9075702636, -1617910074, -7260010734, 9766170723, -3701447270, -5611947093],
  #[9999900170, -7260010734, 541317879, 6473807127, -9941432883, 7960880325, -1617910074, -5611947093, 9766170723, -8568640842, 2675224467, 4684017411, -9476614330, 9075702636, -3701447270, -3701447270, 9075702636, -9476614330, 4684017411, 2675224467, -8568640842, 9766170723, -5611947093, -1617910074, 7960880325, -9941432883, 6473807127, 541317879, -7260010734],
  #[9999900170, -8568640842, 4684017411, 541317879, -5611947093, 9075702636, -9941432883, 7960880325, -3701447270, -1617910074, 6473807127, -9476614330, 9766170723, -7260010734, 2675224467, 2675224467, -7260010734, 9766170723, -9476614330, 6473807127, -1617910074, -3701447270, 7960880325, -9941432883, 9075702636, -5611947093, 541317879, 4684017411, -8568640842],
  #[9999900170, -9476614330, 7960880325, -5611947093, 2675224467, 541317879, -3701447270, 6473807127, -8568640842, 9766170723, -9941432883, 9075702636, -7260010734, 4684017411, -1617910074, -1617910074, 4684017411, -7260010734, 9075702636, -9941432883, 9766170723, -8568640842, 6473807127, -3701447270, 541317879, 2675224467, -5611947093, 7960880325, -9476614330],
  #[9999900170, -9941432883, 9766170723, -9476614330, 9075702636, -8568640842, 7960880325, -7260010734, 6473807127, -5611947093, 4684017411, -3701447270, 2675224467, -1617910074, 541317879, 541317879, -1617910074, 2675224467, -3701447270, 4684017411, -5611947093, 6473807127, -7260010734, 7960880325, -8568640842, 9075702636, -9476614330, 9766170723, -9941432883]
]
def del_27_hi2 : Array (Array ℤ) := #[
  #[10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000],
  #[10000090685, 9766265826, 9075815786, 7960997640, 6473938443, 4684172571, 2675366250, 541456839, -1617740535, -3701320317, -5611800875, -7259899302, -8568515229, -9476454695, -9941310213, -9941310213, -9476454695, -8568515229, -7259899302, -5611800875, -3701320317, -1617740535, 541456839, 2675366250, 4684172571, 6473938443, 7960997640, 9075815786, 9766265826],
  #[10000090685, 9075815786, 6473938443, 2675366250, -1617740535, -5611800875, -8568515229, -9941310213, -9476454695, -7259899302, -3701320317, 541456839, 4684172571, 7960997640, 9766265826, 9766265826, 7960997640, 4684172571, 541456839, -3701320317, -7259899302, -9476454695, -9941310213, -8568515229, -5611800875, -1617740535, 2675366250, 6473938443, 9075815786],
  #[10000090685, 7960997640, 2675366250, -3701320317, -8568515229, -9941310213, -7259899302, -1617740535, 4684172571, 9075815786, 9766265826, 6473938443, 541456839, -5611800875, -9476454695, -9476454695, -5611800875, 541456839, 6473938443, 9766265826, 9075815786, 4684172571, -1617740535, -7259899302, -9941310213, -8568515229, -3701320317, 2675366250, 7960997640],
  #[10000090685, 6473938443, -1617740535, -8568515229, -9476454695, -3701320317, 4684172571, 9766265826, 7960997640, 541456839, -7259899302, -9941310213, -5611800875, 2675366250, 9075815786, 9075815786, 2675366250, -5611800875, -9941310213, -7259899302, 541456839, 7960997640, 9766265826, 4684172571, -3701320317, -9476454695, -8568515229, -1617740535, 6473938443],
  #[10000090685, 4684172571, -5611800875, -9941310213, -3701320317, 6473938443, 9766265826, 2675366250, -7259899302, -9476454695, -1617740535, 7960997640, 9075815786, 541456839, -8568515229, -8568515229, 541456839, 9075815786, 7960997640, -1617740535, -9476454695, -7259899302, 2675366250, 9766265826, 6473938443, -3701320317, -9941310213, -5611800875, 4684172571],
  #[10000090685, 2675366250, -8568515229, -7259899302, 4684172571, 9766265826, 541456839, -9476454695, -5611800875, 6473938443, 9075815786, -1617740535, -9941310213, -3701320317, 7960997640, 7960997640, -3701320317, -9941310213, -1617740535, 9075815786, 6473938443, -5611800875, -9476454695, 541456839, 9766265826, 4684172571, -7259899302, -8568515229, 2675366250],
  #[10000090685, 541456839, -9941310213, -1617740535, 9766265826, 2675366250, -9476454695, -3701320317, 9075815786, 4684172571, -8568515229, -5611800875, 7960997640, 6473938443, -7259899302, -7259899302, 6473938443, 7960997640, -5611800875, -8568515229, 4684172571, 9075815786, -3701320317, -9476454695, 2675366250, 9766265826, -1617740535, -9941310213, 541456839],
  #[10000090685, -1617740535, -9476454695, 4684172571, 7960997640, -7259899302, -5611800875, 9075815786, 2675366250, -9941310213, 541456839, 9766265826, -3701320317, -8568515229, 6473938443, 6473938443, -8568515229, -3701320317, 9766265826, 541456839, -9941310213, 2675366250, 9075815786, -5611800875, -7259899302, 7960997640, 4684172571, -9476454695, -1617740535],
  #[10000090685, -3701320317, -7259899302, 9075815786, 541456839, -9476454695, 6473938443, 4684172571, -9941310213, 2675366250, 7960997640, -8568515229, -1617740535, 9766265826, -5611800875, -5611800875, 9766265826, -1617740535, -8568515229, 7960997640, 2675366250, -9941310213, 4684172571, 6473938443, -9476454695, 541456839, 9075815786, -7259899302, -3701320317],
  #[10000090685, -5611800875, -3701320317, 9766265826, -7259899302, -1617740535, 9075815786, -8568515229, 541456839, 7960997640, -9476454695, 2675366250, 6473938443, -9941310213, 4684172571, 4684172571, -9941310213, 6473938443, 2675366250, -9476454695, 7960997640, 541456839, -8568515229, 9075815786, -1617740535, -7259899302, 9766265826, -3701320317, -5611800875],
  #[10000090685, -7259899302, 541456839, 6473938443, -9941310213, 7960997640, -1617740535, -5611800875, 9766265826, -8568515229, 2675366250, 4684172571, -9476454695, 9075815786, -3701320317, -3701320317, 9075815786, -9476454695, 4684172571, 2675366250, -8568515229, 9766265826, -5611800875, -1617740535, 7960997640, -9941310213, 6473938443, 541456839, -7259899302],
  #[10000090685, -8568515229, 4684172571, 541456839, -5611800875, 9075815786, -9941310213, 7960997640, -3701320317, -1617740535, 6473938443, -9476454695, 9766265826, -7259899302, 2675366250, 2675366250, -7259899302, 9766265826, -9476454695, 6473938443, -1617740535, -3701320317, 7960997640, -9941310213, 9075815786, -5611800875, 541456839, 4684172571, -8568515229],
  #[10000090685, -9476454695, 7960997640, -5611800875, 2675366250, 541456839, -3701320317, 6473938443, -8568515229, 9766265826, -9941310213, 9075815786, -7259899302, 4684172571, -1617740535, -1617740535, 4684172571, -7259899302, 9075815786, -9941310213, 9766265826, -8568515229, 6473938443, -3701320317, 541456839, 2675366250, -5611800875, 7960997640, -9476454695],
  #[10000090685, -9941310213, 9766265826, -9476454695, 9075815786, -8568515229, 7960997640, -7259899302, 6473938443, -5611800875, 4684172571, -3701320317, 2675366250, -1617740535, 541456839, 541456839, -1617740535, 2675366250, -3701320317, 4684172571, -5611800875, 6473938443, -7259899302, 7960997640, -8568515229, 9075815786, -9476454695, 9766265826, -9941310213]
]
def del_27_c1 : Array (Array ℤ) := #[
  #[100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000],
  #[100000, 97493, 90097, 78183, 62349, 43388, 22252, 0, -22252, -43388, -62349, -78183, -90097, -97493, -100000, -97493, -90097, -78183, -62349, -43388, -22252, 0, 22252, 43388, 62349, 78183, 90097, 97493],
  #[100000, 90097, 62349, 22252, -22252, -62349, -90097, -100000, -90097, -62349, -22252, 22252, 62349, 90097, 100000, 90097, 62349, 22252, -22252, -62349, -90097, -100000, -90097, -62349, -22252, 22252, 62349, 90097],
  #[100000, 78183, 22252, -43388, -90097, -97493, -62349, 0, 62349, 97493, 90097, 43388, -22252, -78183, -100000, -78183, -22252, 43388, 90097, 97493, 62349, 0, -62349, -97493, -90097, -43388, 22252, 78183],
  #[100000, 62349, -22252, -90097, -90097, -22252, 62349, 100000, 62349, -22252, -90097, -90097, -22252, 62349, 100000, 62349, -22252, -90097, -90097, -22252, 62349, 100000, 62349, -22252, -90097, -90097, -22252, 62349],
  #[100000, 43388, -62349, -97493, -22252, 78183, 90097, 0, -90097, -78183, 22252, 97493, 62349, -43388, -100000, -43388, 62349, 97493, 22252, -78183, -90097, 0, 90097, 78183, -22252, -97493, -62349, 43388],
  #[100000, 22252, -90097, -62349, 62349, 90097, -22252, -100000, -22252, 90097, 62349, -62349, -90097, 22252, 100000, 22252, -90097, -62349, 62349, 90097, -22252, -100000, -22252, 90097, 62349, -62349, -90097, 22252],
  #[100000, 0, -100000, 0, 100000, 0, -100000, 0, 100000, 0, -100000, 0, 100000, 0, -100000, 0, 100000, 0, -100000, 0, 100000, 0, -100000, 0, 100000, 0, -100000, 0],
  #[100000, -22252, -90097, 62349, 62349, -90097, -22252, 100000, -22252, -90097, 62349, 62349, -90097, -22252, 100000, -22252, -90097, 62349, 62349, -90097, -22252, 100000, -22252, -90097, 62349, 62349, -90097, -22252],
  #[100000, -43388, -62349, 97493, -22252, -78183, 90097, 0, -90097, 78183, 22252, -97493, 62349, 43388, -100000, 43388, 62349, -97493, 22252, 78183, -90097, 0, 90097, -78183, -22252, 97493, -62349, -43388],
  #[100000, -62349, -22252, 90097, -90097, 22252, 62349, -100000, 62349, 22252, -90097, 90097, -22252, -62349, 100000, -62349, -22252, 90097, -90097, 22252, 62349, -100000, 62349, 22252, -90097, 90097, -22252, -62349],
  #[100000, -78183, 22252, 43388, -90097, 97493, -62349, 0, 62349, -97493, 90097, -43388, -22252, 78183, -100000, 78183, -22252, -43388, 90097, -97493, 62349, 0, -62349, 97493, -90097, 43388, 22252, -78183],
  #[100000, -90097, 62349, -22252, -22252, 62349, -90097, 100000, -90097, 62349, -22252, -22252, 62349, -90097, 100000, -90097, 62349, -22252, -22252, 62349, -90097, 100000, -90097, 62349, -22252, -22252, 62349, -90097],
  #[100000, -97493, 90097, -78183, 62349, -43388, 22252, 0, -22252, 43388, -62349, 78183, -90097, 97493, -100000, 97493, -90097, 78183, -62349, 43388, -22252, 0, 22252, -43388, 62349, -78183, 90097, -97493],
  #[100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000]
]
def del_27_s1 : Array (Array ℤ) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 22252, 43388, 62349, 78183, 90097, 97493, 100000, 97493, 90097, 78183, 62349, 43388, 22252, 0, -22252, -43388, -62349, -78183, -90097, -97493, -100000, -97493, -90097, -78183, -62349, -43388, -22252],
  #[0, 43388, 78183, 97493, 97493, 78183, 43388, 0, -43388, -78183, -97493, -97493, -78183, -43388, 0, 43388, 78183, 97493, 97493, 78183, 43388, 0, -43388, -78183, -97493, -97493, -78183, -43388],
  #[0, 62349, 97493, 90097, 43388, -22252, -78183, -100000, -78183, -22252, 43388, 90097, 97493, 62349, 0, -62349, -97493, -90097, -43388, 22252, 78183, 100000, 78183, 22252, -43388, -90097, -97493, -62349],
  #[0, 78183, 97493, 43388, -43388, -97493, -78183, 0, 78183, 97493, 43388, -43388, -97493, -78183, 0, 78183, 97493, 43388, -43388, -97493, -78183, 0, 78183, 97493, 43388, -43388, -97493, -78183],
  #[0, 90097, 78183, -22252, -97493, -62349, 43388, 100000, 43388, -62349, -97493, -22252, 78183, 90097, 0, -90097, -78183, 22252, 97493, 62349, -43388, -100000, -43388, 62349, 97493, 22252, -78183, -90097],
  #[0, 97493, 43388, -78183, -78183, 43388, 97493, 0, -97493, -43388, 78183, 78183, -43388, -97493, 0, 97493, 43388, -78183, -78183, 43388, 97493, 0, -97493, -43388, 78183, 78183, -43388, -97493],
  #[0, 100000, 0, -100000, 0, 100000, 0, -100000, 0, 100000, 0, -100000, 0, 100000, 0, -100000, 0, 100000, 0, -100000, 0, 100000, 0, -100000, 0, 100000, 0, -100000],
  #[0, 97493, -43388, -78183, 78183, 43388, -97493, 0, 97493, -43388, -78183, 78183, 43388, -97493, 0, 97493, -43388, -78183, 78183, 43388, -97493, 0, 97493, -43388, -78183, 78183, 43388, -97493],
  #[0, 90097, -78183, -22252, 97493, -62349, -43388, 100000, -43388, -62349, 97493, -22252, -78183, 90097, 0, -90097, 78183, 22252, -97493, 62349, 43388, -100000, 43388, 62349, -97493, 22252, 78183, -90097],
  #[0, 78183, -97493, 43388, 43388, -97493, 78183, 0, -78183, 97493, -43388, -43388, 97493, -78183, 0, 78183, -97493, 43388, 43388, -97493, 78183, 0, -78183, 97493, -43388, -43388, 97493, -78183],
  #[0, 62349, -97493, 90097, -43388, -22252, 78183, -100000, 78183, -22252, -43388, 90097, -97493, 62349, 0, -62349, 97493, -90097, 43388, 22252, -78183, 100000, -78183, 22252, 43388, -90097, 97493, -62349],
  #[0, 43388, -78183, 97493, -97493, 78183, -43388, 0, 43388, -78183, 97493, -97493, 78183, -43388, 0, 43388, -78183, 97493, -97493, 78183, -43388, 0, 43388, -78183, 97493, -97493, 78183, -43388],
  #[0, 22252, -43388, 62349, -78183, 90097, -97493, 100000, -97493, 90097, -78183, 62349, -43388, 22252, 0, -22252, 43388, -62349, 78183, -90097, 97493, -100000, 97493, -90097, 78183, -62349, 43388, -22252],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]
def del_27_lo1 : Array (Array ℤ) := #[
  #[10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000],
  #[9999979290, 9749252163, 9009661857, 7818257272, 6234864728, 4338800000, 2225183688, 0, -2225253849, -4338862941, -6234950865, -7818357045, -9009733545, -9749300000, -10000036553, -9749300000, -9009733545, -7818357045, -6234950865, -4338862941, -2225253849, 0, 2225183688, 4338800000, 6234864728, 7818257272, 9009661857, 9749252163],
  #[9999979290, 9009661857, 6234864728, 2225183688, -2225253849, -6234950865, -9009733545, -10000036553, -9009733545, -6234950865, -2225253849, 2225183688, 6234864728, 9009661857, 9999979290, 9009661857, 6234864728, 2225183688, -2225253849, -6234950865, -9009733545, -10000036553, -9009733545, -6234950865, -2225253849, 2225183688, 6234864728, 9009661857],
  #[9999979290, 7818257272, 2225183688, -4338862941, -9009733545, -9749300000, -6234950865, 0, 6234864728, 9749252163, 9009661857, 4338800000, -2225253849, -7818357045, -10000036553, -7818357045, -2225253849, 4338800000, 9009661857, 9749252163, 6234864728, 0, -6234950865, -9749300000, -9009733545, -4338862941, 2225183688, 7818257272],
  #[9999979290, 6234864728, -2225253849, -9009733545, -9009733545, -2225253849, 6234864728, 9999979290, 6234864728, -2225253849, -9009733545, -9009733545, -2225253849, 6234864728, 9999979290, 6234864728, -2225253849, -9009733545, -9009733545, -2225253849, 6234864728, 9999979290, 6234864728, -2225253849, -9009733545, -9009733545, -2225253849, 6234864728],
  #[9999979290, 4338800000, -6234950865, -9749300000, -2225253849, 7818257272, 9009661857, 0, -9009733545, -7818357045, 2225183688, 9749252163, 6234864728, -4338862941, -10000036553, -4338862941, 6234864728, 9749252163, 2225183688, -7818357045, -9009733545, 0, 9009661857, 7818257272, -2225253849, -9749300000, -6234950865, 4338800000],
  #[9999979290, 2225183688, -9009733545, -6234950865, 6234864728, 9009661857, -2225253849, -10000036553, -2225253849, 9009661857, 6234864728, -6234950865, -9009733545, 2225183688, 9999979290, 2225183688, -9009733545, -6234950865, 6234864728, 9009661857, -2225253849, -10000036553, -2225253849, 9009661857, 6234864728, -6234950865, -9009733545, 2225183688],
  #[10000000000, 0, -10000000000, 0, 10000000000, 0, -10000000000, 0, 10000000000, 0, -10000000000, 0, 10000000000, 0, -10000000000, 0, 10000000000, 0, -10000000000, 0, 10000000000, 0, -10000000000, 0, 10000000000, 0, -10000000000, 0],
  #[9999979290, -2225253849, -9009733545, 6234864728, 6234864728, -9009733545, -2225253849, 9999979290, -2225253849, -9009733545, 6234864728, 6234864728, -9009733545, -2225253849, 9999979290, -2225253849, -9009733545, 6234864728, 6234864728, -9009733545, -2225253849, 9999979290, -2225253849, -9009733545, 6234864728, 6234864728, -9009733545, -2225253849],
  #[9999979290, -4338862941, -6234950865, 9749252163, -2225253849, -7818357045, 9009661857, 0, -9009733545, 7818257272, 2225183688, -9749300000, 6234864728, 4338800000, -10000036553, 4338800000, 6234864728, -9749300000, 2225183688, 7818257272, -9009733545, 0, 9009661857, -7818357045, -2225253849, 9749252163, -6234950865, -4338862941],
  #[9999979290, -6234950865, -2225253849, 9009661857, -9009733545, 2225183688, 6234864728, -10000036553, 6234864728, 2225183688, -9009733545, 9009661857, -2225253849, -6234950865, 9999979290, -6234950865, -2225253849, 9009661857, -9009733545, 2225183688, 6234864728, -10000036553, 6234864728, 2225183688, -9009733545, 9009661857, -2225253849, -6234950865],
  #[9999979290, -7818357045, 2225183688, 4338800000, -9009733545, 9749252163, -6234950865, 0, 6234864728, -9749300000, 9009661857, -4338862941, -2225253849, 7818257272, -10000036553, 7818257272, -2225253849, -4338862941, 9009661857, -9749300000, 6234864728, 0, -6234950865, 9749252163, -9009733545, 4338800000, 2225183688, -7818357045],
  #[9999979290, -9009733545, 6234864728, -2225253849, -2225253849, 6234864728, -9009733545, 9999979290, -9009733545, 6234864728, -2225253849, -2225253849, 6234864728, -9009733545, 9999979290, -9009733545, 6234864728, -2225253849, -2225253849, 6234864728, -9009733545, 9999979290, -9009733545, 6234864728, -2225253849, -2225253849, 6234864728, -9009733545],
  #[9999979290, -9749300000, 9009661857, -7818357045, 6234864728, -4338862941, 2225183688, 0, -2225253849, 4338800000, -6234950865, 7818257272, -9009733545, 9749252163, -10000036553, 9749252163, -9009733545, 7818257272, -6234950865, 4338800000, -2225253849, 0, 2225183688, -4338862941, 6234864728, -7818357045, 9009661857, -9749300000],
  #[10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000]
]
def del_27_hi1 : Array (Array ℤ) := #[
  #[10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000],
  #[10000036553, 9749300000, 9009733545, 7818357045, 6234950865, 4338862941, 2225253849, 0, -2225183688, -4338800000, -6234864728, -7818257272, -9009661857, -9749252163, -9999979290, -9749252163, -9009661857, -7818257272, -6234864728, -4338800000, -2225183688, 0, 2225253849, 4338862941, 6234950865, 7818357045, 9009733545, 9749300000],
  #[10000036553, 9009733545, 6234950865, 2225253849, -2225183688, -6234864728, -9009661857, -9999979290, -9009661857, -6234864728, -2225183688, 2225253849, 6234950865, 9009733545, 10000036553, 9009733545, 6234950865, 2225253849, -2225183688, -6234864728, -9009661857, -9999979290, -9009661857, -6234864728, -2225183688, 2225253849, 6234950865, 9009733545],
  #[10000036553, 7818357045, 2225253849, -4338800000, -9009661857, -9749252163, -6234864728, 0, 6234950865, 9749300000, 9009733545, 4338862941, -2225183688, -7818257272, -9999979290, -7818257272, -2225183688, 4338862941, 9009733545, 9749300000, 6234950865, 0, -6234864728, -9749252163, -9009661857, -4338800000, 2225253849, 7818357045],
  #[10000036553, 6234950865, -2225183688, -9009661857, -9009661857, -2225183688, 6234950865, 10000036553, 6234950865, -2225183688, -9009661857, -9009661857, -2225183688, 6234950865, 10000036553, 6234950865, -2225183688, -9009661857, -9009661857, -2225183688, 6234950865, 10000036553, 6234950865, -2225183688, -9009661857, -9009661857, -2225183688, 6234950865],
  #[10000036553, 4338862941, -6234864728, -9749252163, -2225183688, 7818357045, 9009733545, 0, -9009661857, -7818257272, 2225253849, 9749300000, 6234950865, -4338800000, -9999979290, -4338800000, 6234950865, 9749300000, 2225253849, -7818257272, -9009661857, 0, 9009733545, 7818357045, -2225183688, -9749252163, -6234864728, 4338862941],
  #[10000036553, 2225253849, -9009661857, -6234864728, 6234950865, 9009733545, -2225183688, -9999979290, -2225183688, 9009733545, 6234950865, -6234864728, -9009661857, 2225253849, 10000036553, 2225253849, -9009661857, -6234864728, 6234950865, 9009733545, -2225183688, -9999979290, -2225183688, 9009733545, 6234950865, -6234864728, -9009661857, 2225253849],
  #[10000000000, 0, -10000000000, 0, 10000000000, 0, -10000000000, 0, 10000000000, 0, -10000000000, 0, 10000000000, 0, -10000000000, 0, 10000000000, 0, -10000000000, 0, 10000000000, 0, -10000000000, 0, 10000000000, 0, -10000000000, 0],
  #[10000036553, -2225183688, -9009661857, 6234950865, 6234950865, -9009661857, -2225183688, 10000036553, -2225183688, -9009661857, 6234950865, 6234950865, -9009661857, -2225183688, 10000036553, -2225183688, -9009661857, 6234950865, 6234950865, -9009661857, -2225183688, 10000036553, -2225183688, -9009661857, 6234950865, 6234950865, -9009661857, -2225183688],
  #[10000036553, -4338800000, -6234864728, 9749300000, -2225183688, -7818257272, 9009733545, 0, -9009661857, 7818357045, 2225253849, -9749252163, 6234950865, 4338862941, -9999979290, 4338862941, 6234950865, -9749252163, 2225253849, 7818357045, -9009661857, 0, 9009733545, -7818257272, -2225183688, 9749300000, -6234864728, -4338800000],
  #[10000036553, -6234864728, -2225183688, 9009733545, -9009661857, 2225253849, 6234950865, -9999979290, 6234950865, 2225253849, -9009661857, 9009733545, -2225183688, -6234864728, 10000036553, -6234864728, -2225183688, 9009733545, -9009661857, 2225253849, 6234950865, -9999979290, 6234950865, 2225253849, -9009661857, 9009733545, -2225183688, -6234864728],
  #[10000036553, -7818257272, 2225253849, 4338862941, -9009661857, 9749300000, -6234864728, 0, 6234950865, -9749252163, 9009733545, -4338800000, -2225183688, 7818357045, -9999979290, 7818357045, -2225183688, -4338800000, 9009733545, -9749252163, 6234950865, 0, -6234864728, 9749300000, -9009661857, 4338862941, 2225253849, -7818257272],
  #[10000036553, -9009661857, 6234950865, -2225183688, -2225183688, 6234950865, -9009661857, 10000036553, -9009661857, 6234950865, -2225183688, -2225183688, 6234950865, -9009661857, 10000036553, -9009661857, 6234950865, -2225183688, -2225183688, 6234950865, -9009661857, 10000036553, -9009661857, 6234950865, -2225183688, -2225183688, 6234950865, -9009661857],
  #[10000036553, -9749252163, 9009733545, -7818257272, 6234950865, -4338800000, 2225253849, 0, -2225183688, 4338862941, -6234864728, 7818357045, -9009661857, 9749300000, -9999979290, 9749300000, -9009661857, 7818357045, -6234864728, 4338862941, -2225183688, 0, 2225253849, -4338800000, 6234950865, -7818257272, 9009733545, -9749252163],
  #[10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000]
]
def del_27_coeffs : List (ℕ × ℕ × ℕ) := [(0,1,133695), (0,2,81169), (0,3,36121), (0,6,7405), (0,7,28181), (0,8,36123), (0,9,75960), (0,11,21829), (0,13,14780), (1,0,125740), (1,1,232503), (1,2,129834), (1,3,64548), (1,4,23808), (1,5,12339), (1,6,40507), (1,7,75954), (1,8,141700), (1,9,42657), (1,10,111972), (1,12,24289), (1,13,46703), (1,14,24007), (2,0,28367), (2,1,103276), (2,2,81681), (2,3,28754), (2,4,45904), (2,5,47230), (2,6,93193), (2,7,151337), (2,8,88509), (2,9,164119), (2,10,41037), (2,11,84843), (2,12,84776), (2,13,42805), (2,14,78456), (3,0,14921), (3,2,38000), (3,3,12997), (3,5,80785), (3,6,115370), (3,7,108987), (3,8,186983), (3,9,102435), (3,10,163366), (3,11,136077), (3,12,93999), (3,13,186742), (3,14,6084), (4,0,29707), (4,1,58833), (4,2,27914), (4,3,36947), (4,5,4863), (4,6,66839), (4,7,125984), (4,8,104489), (4,9,168497), (4,10,190947), (4,11,179124), (4,12,194013), (4,13,33206), (4,14,89920), (5,0,65500), (5,1,131687), (5,2,110425), (5,3,85428), (5,4,42038), (5,6,11676), (5,7,36532), (5,8,85669), (5,9,149844), (5,10,155202), (5,11,192631), (5,12,117897), (5,13,148148), (6,0,83878), (6,1,160860), (6,2,169126), (6,3,122166), (6,4,169999), (6,5,70987), (6,8,40895), (6,9,62245), (6,10,110385), (6,11,109195), (6,12,118969), (6,13,40793), (6,14,43723), (7,0,66254), (7,1,137327), (7,2,126717), (7,3,236617), (7,4,150418), (7,5,200397), (7,6,67586), (7,8,16971), (7,9,7877), (7,10,78518), (7,11,60267), (7,12,34530), (7,13,43717), (7,14,8491), (8,0,24815), (8,1,61350), (8,2,165766), (8,3,119344), (8,4,231258), (8,5,130611), (8,6,132210), (8,7,56616), (8,9,118316), (8,10,28542), (8,11,60960), (8,12,28173), (9,1,49405), (9,2,40978), (9,3,156524), (9,4,93711), (9,5,101281), (9,6,82326), (9,7,64562), (9,8,123030), (9,9,66257), (9,10,157472), (9,11,67353), (9,12,50468), (9,13,31540), (9,14,16719), (10,2,65715), (10,3,48179), (10,4,53725), (10,5,61115), (10,6,24608), (10,7,99891), (10,8,48924), (10,9,116171), (10,10,118596), (10,11,141848), (10,12,120653), (10,13,132931), (10,14,56734), (11,0,3917), (11,2,53092), (11,3,40017), (11,4,69801), (11,5,42375), (11,6,78762), (11,7,12069), (11,8,74259), (11,9,17786), (11,10,42210), (11,11,157055), (11,12,202634), (11,13,211604), (11,14,118976), (12,1,75252), (12,2,10506), (12,3,115272), (12,4,99916), (12,5,97196), (12,6,75698), (12,7,93179), (12,11,59882), (12,12,194963), (12,13,239316), (12,14,131294), (13,0,68910), (13,1,47791), (13,2,137972), (13,3,77515), (13,4,121245), (13,5,162287), (13,6,146759), (13,7,94619), (13,8,67668), (13,9,5302), (13,12,73959), (13,13,182192), (13,14,77872), (14,0,73219), (14,1,168435), (14,2,92448), (14,3,106192), (14,4,130468), (14,5,165659), (14,6,188793), (14,7,158693), (14,8,94161), (14,9,44707), (14,10,1743), (14,13,33966), (14,14,50875)]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_27_idx : del_27_coeffs.all (fun t => decide (t.1 < del_27_c2.size ∧ t.2.1 < del_27_c1.size)) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_27_h1 : (decide (0 < (9980113398895733164090285 : ℤ)) && decide (2 * (1 + ((1736509124621716957332012490 : ℤ) / (9980113398895733164090285 : ℤ)).toNat) ≤ 348) && decide ((del_27_coeffs.map fun t => (t.2.2 : ℤ) * (del_27_hi2.getD t.1 #[]).getD 0 0 * (del_27_hi1.getD t.2.1 #[]).getD 0 0).sum ≤ (1736509124621716957332012490 : ℤ))) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_27_br2 : checkBracket1D 29 del_27_c2 del_27_s2 del_27_lo2 del_27_hi2 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_27_br1 : checkBracket1D 28 del_27_c1 del_27_s1 del_27_lo1 del_27_hi1 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_27_dx_0 : checkDelsarteOffDx 27 1 2 del_27_lo2 del_27_hi2 del_27_lo1 del_27_hi1 del_27_coeffs 9980113398895733164090285 0 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_27_dx_1 : checkDelsarteOffDx 27 1 2 del_27_lo2 del_27_hi2 del_27_lo1 del_27_hi1 del_27_coeffs 9980113398895733164090285 1 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_27_dx_2 : checkDelsarteOffDx 27 1 2 del_27_lo2 del_27_hi2 del_27_lo1 del_27_hi1 del_27_coeffs 9980113398895733164090285 2 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_27_dx_3 : checkDelsarteOffDx 27 1 2 del_27_lo2 del_27_hi2 del_27_lo1 del_27_hi1 del_27_coeffs 9980113398895733164090285 3 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_27_dx_4 : checkDelsarteOffDx 27 1 2 del_27_lo2 del_27_hi2 del_27_lo1 del_27_hi1 del_27_coeffs 9980113398895733164090285 4 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_27_dx_5 : checkDelsarteOffDx 27 1 2 del_27_lo2 del_27_hi2 del_27_lo1 del_27_hi1 del_27_coeffs 9980113398895733164090285 5 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_27_dx_6 : checkDelsarteOffDx 27 1 2 del_27_lo2 del_27_hi2 del_27_lo1 del_27_hi1 del_27_coeffs 9980113398895733164090285 6 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_27_dx_7 : checkDelsarteOffDx 27 1 2 del_27_lo2 del_27_hi2 del_27_lo1 del_27_hi1 del_27_coeffs 9980113398895733164090285 7 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_27_dx_8 : checkDelsarteOffDx 27 1 2 del_27_lo2 del_27_hi2 del_27_lo1 del_27_hi1 del_27_coeffs 9980113398895733164090285 8 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_27_dx_9 : checkDelsarteOffDx 27 1 2 del_27_lo2 del_27_hi2 del_27_lo1 del_27_hi1 del_27_coeffs 9980113398895733164090285 9 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_27_dx_10 : checkDelsarteOffDx 27 1 2 del_27_lo2 del_27_hi2 del_27_lo1 del_27_hi1 del_27_coeffs 9980113398895733164090285 10 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_27_dx_11 : checkDelsarteOffDx 27 1 2 del_27_lo2 del_27_hi2 del_27_lo1 del_27_hi1 del_27_coeffs 9980113398895733164090285 11 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_27_dx_12 : checkDelsarteOffDx 27 1 2 del_27_lo2 del_27_hi2 del_27_lo1 del_27_hi1 del_27_coeffs 9980113398895733164090285 12 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_27_dx_13 : checkDelsarteOffDx 27 1 2 del_27_lo2 del_27_hi2 del_27_lo1 del_27_hi1 del_27_coeffs 9980113398895733164090285 13 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_27_dx_14 : checkDelsarteOffDx 27 1 2 del_27_lo2 del_27_hi2 del_27_lo1 del_27_hi1 del_27_coeffs 9980113398895733164090285 14 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_27_dx_15 : checkDelsarteOffDx 27 1 2 del_27_lo2 del_27_hi2 del_27_lo1 del_27_hi1 del_27_coeffs 9980113398895733164090285 15 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_27_dx_16 : checkDelsarteOffDx 27 1 2 del_27_lo2 del_27_hi2 del_27_lo1 del_27_hi1 del_27_coeffs 9980113398895733164090285 16 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_27_dx_17 : checkDelsarteOffDx 27 1 2 del_27_lo2 del_27_hi2 del_27_lo1 del_27_hi1 del_27_coeffs 9980113398895733164090285 17 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_27_dx_18 : checkDelsarteOffDx 27 1 2 del_27_lo2 del_27_hi2 del_27_lo1 del_27_hi1 del_27_coeffs 9980113398895733164090285 18 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_27_dx_19 : checkDelsarteOffDx 27 1 2 del_27_lo2 del_27_hi2 del_27_lo1 del_27_hi1 del_27_coeffs 9980113398895733164090285 19 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_27_dx_20 : checkDelsarteOffDx 27 1 2 del_27_lo2 del_27_hi2 del_27_lo1 del_27_hi1 del_27_coeffs 9980113398895733164090285 20 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_27_dx_21 : checkDelsarteOffDx 27 1 2 del_27_lo2 del_27_hi2 del_27_lo1 del_27_hi1 del_27_coeffs 9980113398895733164090285 21 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_27_dx_22 : checkDelsarteOffDx 27 1 2 del_27_lo2 del_27_hi2 del_27_lo1 del_27_hi1 del_27_coeffs 9980113398895733164090285 22 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_27_dx_23 : checkDelsarteOffDx 27 1 2 del_27_lo2 del_27_hi2 del_27_lo1 del_27_hi1 del_27_coeffs 9980113398895733164090285 23 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_27_dx_24 : checkDelsarteOffDx 27 1 2 del_27_lo2 del_27_hi2 del_27_lo1 del_27_hi1 del_27_coeffs 9980113398895733164090285 24 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_27_dx_25 : checkDelsarteOffDx 27 1 2 del_27_lo2 del_27_hi2 del_27_lo1 del_27_hi1 del_27_coeffs 9980113398895733164090285 25 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_27_dx_26 : checkDelsarteOffDx 27 1 2 del_27_lo2 del_27_hi2 del_27_lo1 del_27_hi1 del_27_coeffs 9980113398895733164090285 26 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_27_dx_27 : checkDelsarteOffDx 27 1 2 del_27_lo2 del_27_hi2 del_27_lo1 del_27_hi1 del_27_coeffs 9980113398895733164090285 27 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
lemma del_27_dx_28 : checkDelsarteOffDx 27 1 2 del_27_lo2 del_27_hi2 del_27_lo1 del_27_hi1 del_27_coeffs 9980113398895733164090285 28 = true := by decide
set_option maxHeartbeats 800000 in
lemma del_27_ok : checkDelsarteCert 27 1 2 del_27_c2 del_27_s2 del_27_lo2 del_27_hi2 del_27_c1 del_27_s1 del_27_lo1 del_27_hi1 del_27_coeffs 1736509124621716957332012490 9980113398895733164090285 348 = true := by
  apply checkDelsarteCert_of_parts 27 1 2 del_27_c2 del_27_s2 del_27_lo2 del_27_hi2 del_27_c1 del_27_s1 del_27_lo1 del_27_hi1 del_27_coeffs 1736509124621716957332012490 9980113398895733164090285 348 del_27_h1 del_27_br2 del_27_br1
  intro dx hdx; interval_cases dx
  · exact del_27_dx_0
  · exact del_27_dx_1
  · exact del_27_dx_2
  · exact del_27_dx_3
  · exact del_27_dx_4
  · exact del_27_dx_5
  · exact del_27_dx_6
  · exact del_27_dx_7
  · exact del_27_dx_8
  · exact del_27_dx_9
  · exact del_27_dx_10
  · exact del_27_dx_11
  · exact del_27_dx_12
  · exact del_27_dx_13
  · exact del_27_dx_14
  · exact del_27_dx_15
  · exact del_27_dx_16
  · exact del_27_dx_17
  · exact del_27_dx_18
  · exact del_27_dx_19
  · exact del_27_dx_20
  · exact del_27_dx_21
  · exact del_27_dx_22
  · exact del_27_dx_23
  · exact del_27_dx_24
  · exact del_27_dx_25
  · exact del_27_dx_26
  · exact del_27_dx_27
  · exact del_27_dx_28

lemma e12_deg_bound (m d1 d2 : ℕ) (hm : 5 ≤ m) (hd1 : 1 ≤ d1)
    (hCC : CrossAndChordEngines)
    (G : SimpleGraph (Fin ((m + d1) + (m + d2)) ⊕ Fin ((m + d1) + (m + d2))))
    (h1a : ∀ i : Fin (m + d1), G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩))
    (h1b : ∀ i : Fin (m + d1), G.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % (m + d1), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + d1); omega⟩))
    (hmid : ∀ k : ℕ, m ≤ k → k < m + d1 → ¬ (cycleGraph (2 * k) ⊑ G)) :
    (Finset.univ.filter fun p : Fin ((m + d1) + (m + d2)) × Fin ((m + d1) + (m + d2)) =>
      ((p.1.val < m + d1 ∧ m + d1 ≤ p.2.val) ∨ (m + d1 ≤ p.1.val ∧ p.2.val < m + d1)) ∧
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ 2 * (m + d2) * dCSharp m d1 := by
  let L1 := m + d1; let L2 := m + d2
  haveI : NeZero L1 := ⟨by omega⟩
  -- Split cross edges into L1-left × L2-right and L2-left × L1-right, each fiber over C2 has size ≤ dCSharp m d1!
  have hS_forb_L : ∀ j : Fin L2,
      (Finset.univ.filter fun i : Fin L1 => G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨L1 + j.val, by omega⟩)).card ≤
        dCSharp m d1 := by
    intro j
    let S : Finset (ZMod L1) := (Finset.univ.filter fun i : Fin L1 =>
      G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨L1 + j.val, by omega⟩)).image (fun i : Fin L1 => (i.val : ZMod L1))
    have hcard : S.card = (Finset.univ.filter fun i : Fin L1 =>
        G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨L1 + j.val, by omega⟩)).card := by
      apply Finset.card_image_of_injOn
      intro a _ b _ hab
      have := congrArg ZMod.val hab
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at this
      exact Fin.ext this
    rw [← hcard]
    apply hCC.1 m d1 hm hd1 S
    intro x hx t ht1 ht2 hxt
    simp only [S, mem_image, mem_filter, mem_univ, true_and] at hx hxt
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, hbeq⟩ := hxt
    have hbv : b.val = (a.val + t) % L1 := by
      have := congrArg ZMod.val hbeq
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt b.isLt] at this
      rw [this, ← Nat.cast_add, ZMod.val_natCast]
    -- Shorten C_{2L1} by replacing the 2t-edge path from inl a to inl b with the 2-edge path inl a - inr(L1+j) - inl b!
    -- Resulting cycle length = 2*(L1 - t + 1), with m ≤ L1 - t + 1 < L1!
    let k := L1 - t + 1
    apply hmid k (by omega) (by omega)
    let emb : Fin (2 * k) → Fin (L1 + L2) ⊕ Fin (L1 + L2) := fun idx =>
      if idx.val = 0 then Sum.inr ⟨L1 + j.val, by omega⟩
      else if idx.val % 2 = 1 then
        Sum.inl ⟨(a.val + t + idx.val / 2) % L1, by have := Nat.mod_lt (a.val + t + idx.val / 2) (by omega : 0 < L1); omega⟩
      else
        Sum.inr ⟨(a.val + t + idx.val / 2 - 1) % L1, by have := Nat.mod_lt (a.val + t + idx.val / 2 - 1) (by omega : 0 < L1); omega⟩
    have hemb_inj : Function.Injective emb := by
      intro u v huv
      by_cases hu0 : u.val = 0 <;> by_cases hv0 : v.val = 0
      · exact Fin.ext (by omega)
      · by_cases hv1 : v.val % 2 = 1
        · simp only [emb, hu0, hv0, hv1, ↓reduceIte] at huv; cases huv
        · simp only [emb, hu0, hv0, hv1, ↓reduceIte] at huv
          have := congrArg Fin.val (Sum.inr.inj huv); dsimp at this
          have := Nat.mod_lt (a.val + t + v.val / 2 - 1) (by omega : 0 < L1); omega
      · by_cases hu1 : u.val % 2 = 1
        · simp only [emb, hu0, hv0, hu1, ↓reduceIte] at huv; cases huv
        · simp only [emb, hu0, hv0, hu1, ↓reduceIte] at huv
          have := congrArg Fin.val (Sum.inr.inj huv); dsimp at this
          have := Nat.mod_lt (a.val + t + u.val / 2 - 1) (by omega : 0 < L1); omega
      · by_cases hu1 : u.val % 2 = 1 <;> by_cases hv1 : v.val % 2 = 1
        · simp only [emb, hu0, hv0, hu1, hv1, ↓reduceIte] at huv
          have hmod := congrArg Fin.val (Sum.inl.inj huv); dsimp at hmod
          have h1 : ((a.val + t + u.val / 2 : ℕ) : ZMod L1) = ((a.val + t + v.val / 2 : ℕ) : ZMod L1) := by
            rw [ZMod.natCast_eq_natCast_iff']; exact hmod
          have h2 : ((u.val / 2 : ℕ) : ZMod L1) = ((v.val / 2 : ℕ) : ZMod L1) := by
            push_cast at h1; exact add_left_cancel h1
          have h3 := congrArg ZMod.val h2
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
          exact Fin.ext (by omega)
        · simp only [emb, hu0, hv0, hu1, hv1, ↓reduceIte] at huv; cases huv
        · simp only [emb, hu0, hv0, hu1, hv1, ↓reduceIte] at huv; cases huv
        · simp only [emb, hu0, hv0, hu1, hv1, ↓reduceIte] at huv
          have hmod := congrArg Fin.val (Sum.inr.inj huv); dsimp at hmod
          rw [show a.val + t + u.val / 2 - 1 = (a.val + t - 1) + u.val / 2 by omega,
              show a.val + t + v.val / 2 - 1 = (a.val + t - 1) + v.val / 2 by omega] at hmod
          have h1 : (((a.val + t - 1) + u.val / 2 : ℕ) : ZMod L1) = (((a.val + t - 1) + v.val / 2 : ℕ) : ZMod L1) := by
            rw [ZMod.natCast_eq_natCast_iff']; exact hmod
          have h2 : ((u.val / 2 : ℕ) : ZMod L1) = ((v.val / 2 : ℕ) : ZMod L1) := by
            push_cast at h1; exact add_left_cancel h1
          have h3 := congrArg ZMod.val h2
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
          exact Fin.ext (by omega)
    have hstep : ∀ u : Fin (2 * k),
        G.Adj (emb u) (emb ⟨(u.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) := by
      intro u
      by_cases hu0 : u.val = 0
      · have hu1 : (u.val + 1) % (2 * k) = 1 := by rw [hu0]; exact Nat.mod_eq_of_lt (by omega)
        simp only [emb, hu1]
        simp only [hu0, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) % 2 = 1 by omega,
          show (1 : ℕ) / 2 = 0 by omega, Nat.add_zero]
        have heq : (⟨(a.val + t) % L1, by have := Nat.mod_lt (a.val + t) (by omega : 0 < L1); omega⟩ : Fin (L1 + L2)) =
            ⟨b.val, by omega⟩ := Fin.ext hbv.symm
        rw [heq]; exact hb.symm
      · by_cases hulast : u.val = 2 * k - 1
        · have hun : (u.val + 1) % (2 * k) = 0 := by rw [show u.val + 1 = 2 * k by omega]; exact Nat.mod_self _
          simp only [emb, hun]; simp only [hu0, ↓reduceIte, show u.val % 2 = 1 by omega]
          have hv : (a.val + t + u.val / 2) % L1 = a.val := by
            rw [show u.val / 2 = L1 - t by omega, show a.val + t + (L1 - t) = a.val + L1 by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
          have heq : (⟨(a.val + t + u.val / 2) % L1, by have := Nat.mod_lt (a.val + t + u.val / 2) (by omega : 0 < L1); omega⟩ : Fin (L1 + L2)) =
              ⟨a.val, by omega⟩ := Fin.ext hv
          rw [heq]; exact ha
        · have hun : (u.val + 1) % (2 * k) = u.val + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [emb, hun]; simp only [hu0, show u.val + 1 ≠ 0 by omega, ↓reduceIte]
          by_cases hodd : u.val % 2 = 1
          · simp only [hodd, show (u.val + 1) % 2 ≠ 1 by omega, ↓reduceIte]
            convert h1a ⟨(a.val + t + u.val / 2) % L1, Nat.mod_lt _ (by omega)⟩ using 2
            exact Fin.ext (by dsimp; congr 1; omega)
          · simp only [hodd, show (u.val + 1) % 2 = 1 by omega, ↓reduceIte]
            have hmod : (a.val + t + (u.val + 1) / 2) % L1 = ((a.val + t + u.val / 2 - 1) % L1 + 1) % L1 := by
              have hdv : (u.val + 1) / 2 = u.val / 2 := by omega
              rw [hdv, Nat.mod_add_mod,
                show a.val + t + u.val / 2 - 1 + 1 = a.val + t + u.val / 2 by omega]
            have hinst := h1b ⟨(a.val + t + u.val / 2 - 1) % L1, Nat.mod_lt _ (by omega)⟩
            convert hinst using 2; exact Fin.ext hmod
    refine ⟨⟨⟨emb, ?_⟩, hemb_inj⟩⟩
    intro u v huv
    have hcyc : ∀ (n : ℕ) (hn : 3 ≤ n) (x y : Fin n), (cycleGraph n).Adj x y →
        y = ⟨(x.val + 1) % n, Nat.mod_lt _ (by omega)⟩ ∨ x = ⟨(y.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
      intro n hn x y hxy'
      cases n with
      | zero => omega
      | succ n1 =>
        cases n1 with
        | zero => omega
        | succ n2 =>
          rw [SimpleGraph.cycleGraph_adj] at hxy'
          rcases hxy' with h1 | h2
          · right
            have hy : x = y + 1 := by rw [← h1, add_sub_cancel]
            have hv : x.val = (y.val + 1) % (n2 + 2) := by
              rw [hy, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n2 + 2)]
            exact Fin.ext hv
          · left
            have hx : y = x + 1 := by rw [← h2, add_sub_cancel]
            have hv : y.val = (x.val + 1) % (n2 + 2) := by
              rw [hx, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n2 + 2)]
            exact Fin.ext hv
    rcases hcyc (2 * k) (by omega) u v huv with hv | hu
    · rw [hv]; exact hstep u
    · rw [hu]; exact (hstep v).symm
  -- Symmetric bound for `inl (L1 + j)` -> `inr i` (swap sides of G with reversed cycle direction):
  have hS_forb_R : ∀ j : Fin L2,
      (Finset.univ.filter fun i : Fin L1 => G.Adj (Sum.inl ⟨L1 + j.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)).card ≤
        dCSharp m d1 := by
    intro j
    let S : Finset (ZMod L1) := (Finset.univ.filter fun i : Fin L1 =>
      G.Adj (Sum.inl ⟨L1 + j.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)).image (fun i : Fin L1 => (i.val : ZMod L1))
    have hcard : S.card = (Finset.univ.filter fun i : Fin L1 =>
        G.Adj (Sum.inl ⟨L1 + j.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)).card := by
      apply Finset.card_image_of_injOn
      intro a _ b _ hab
      have := congrArg ZMod.val hab
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at this
      exact Fin.ext this
    rw [← hcard]
    apply hCC.1 m d1 hm hd1 S
    intro x hx t ht1 ht2 hxt
    simp only [S, mem_image, mem_filter, mem_univ, true_and] at hx hxt
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, hbeq⟩ := hxt
    have hbv : b.val = (a.val + t) % L1 := by
      have := congrArg ZMod.val hbeq
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt b.isLt] at this
      rw [this, ← Nat.cast_add, ZMod.val_natCast]
    let k := L1 - t + 1
    apply hmid k (by omega) (by omega)
    let emb : Fin (2 * k) → Fin (L1 + L2) ⊕ Fin (L1 + L2) := fun idx =>
      if idx.val = 0 then Sum.inl ⟨L1 + j.val, by omega⟩
      else if idx.val % 2 = 1 then
        Sum.inr ⟨(a.val + t + idx.val / 2) % L1, by have := Nat.mod_lt (a.val + t + idx.val / 2) (by omega : 0 < L1); omega⟩
      else
        Sum.inl ⟨(a.val + t + idx.val / 2) % L1, by have := Nat.mod_lt (a.val + t + idx.val / 2) (by omega : 0 < L1); omega⟩
    have hemb_inj : Function.Injective emb := by
      intro u v huv
      by_cases hu0 : u.val = 0 <;> by_cases hv0 : v.val = 0
      · exact Fin.ext (by omega)
      · by_cases hv1 : v.val % 2 = 1
        · simp only [emb, hu0, hv0, hv1, ↓reduceIte] at huv; cases huv
        · simp only [emb, hu0, hv0, hv1, ↓reduceIte] at huv
          have := congrArg Fin.val (Sum.inl.inj huv); dsimp at this
          have := Nat.mod_lt (a.val + t + v.val / 2) (by omega : 0 < L1); omega
      · by_cases hu1 : u.val % 2 = 1
        · simp only [emb, hu0, hv0, hu1, ↓reduceIte] at huv; cases huv
        · simp only [emb, hu0, hv0, hu1, ↓reduceIte] at huv
          have := congrArg Fin.val (Sum.inl.inj huv); dsimp at this
          have := Nat.mod_lt (a.val + t + u.val / 2) (by omega : 0 < L1); omega
      · by_cases hu1 : u.val % 2 = 1 <;> by_cases hv1 : v.val % 2 = 1
        · simp only [emb, hu0, hv0, hu1, hv1, ↓reduceIte] at huv
          have hmod := congrArg Fin.val (Sum.inr.inj huv); dsimp at hmod
          have h1 : ((a.val + t + u.val / 2 : ℕ) : ZMod L1) = ((a.val + t + v.val / 2 : ℕ) : ZMod L1) := by
            rw [ZMod.natCast_eq_natCast_iff']; exact hmod
          have h2 : ((u.val / 2 : ℕ) : ZMod L1) = ((v.val / 2 : ℕ) : ZMod L1) := by
            push_cast at h1; exact add_left_cancel h1
          have h3 := congrArg ZMod.val h2
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
          exact Fin.ext (by omega)
        · simp only [emb, hu0, hv0, hu1, hv1, ↓reduceIte] at huv; cases huv
        · simp only [emb, hu0, hv0, hu1, hv1, ↓reduceIte] at huv; cases huv
        · simp only [emb, hu0, hv0, hu1, hv1, ↓reduceIte] at huv
          have hmod := congrArg Fin.val (Sum.inl.inj huv); dsimp at hmod
          have h1 : ((a.val + t + u.val / 2 : ℕ) : ZMod L1) = ((a.val + t + v.val / 2 : ℕ) : ZMod L1) := by
            rw [ZMod.natCast_eq_natCast_iff']; exact hmod
          have h2 : ((u.val / 2 : ℕ) : ZMod L1) = ((v.val / 2 : ℕ) : ZMod L1) := by
            push_cast at h1; exact add_left_cancel h1
          have h3 := congrArg ZMod.val h2
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
          exact Fin.ext (by omega)
    have hstep : ∀ u : Fin (2 * k),
        G.Adj (emb u) (emb ⟨(u.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) := by
      intro u
      by_cases hu0 : u.val = 0
      · have hu1 : (u.val + 1) % (2 * k) = 1 := by rw [hu0]; exact Nat.mod_eq_of_lt (by omega)
        simp only [emb, hu1]
        simp only [hu0, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) % 2 = 1 by omega,
          show (1 : ℕ) / 2 = 0 by omega, Nat.add_zero]
        have heq : (⟨(a.val + t) % L1, by have := Nat.mod_lt (a.val + t) (by omega : 0 < L1); omega⟩ : Fin (L1 + L2)) =
            ⟨b.val, by omega⟩ := Fin.ext hbv.symm
        rw [heq]; exact hb
      · by_cases hulast : u.val = 2 * k - 1
        · have hun : (u.val + 1) % (2 * k) = 0 := by rw [show u.val + 1 = 2 * k by omega]; exact Nat.mod_self _
          simp only [emb, hun]; simp only [hu0, ↓reduceIte, show u.val % 2 = 1 by omega]
          have hv : (a.val + t + u.val / 2) % L1 = a.val := by
            rw [show u.val / 2 = L1 - t by omega, show a.val + t + (L1 - t) = a.val + L1 by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
          have heq : (⟨(a.val + t + u.val / 2) % L1, by have := Nat.mod_lt (a.val + t + u.val / 2) (by omega : 0 < L1); omega⟩ : Fin (L1 + L2)) =
              ⟨a.val, by omega⟩ := Fin.ext hv
          rw [heq]; exact ha.symm
        · have hun : (u.val + 1) % (2 * k) = u.val + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [emb, hun]; simp only [hu0, show u.val + 1 ≠ 0 by omega, ↓reduceIte]
          by_cases hodd : u.val % 2 = 1
          · simp only [hodd, show (u.val + 1) % 2 ≠ 1 by omega, ↓reduceIte]
            have hmod : (a.val + t + (u.val + 1) / 2) % L1 = ((a.val + t + u.val / 2) % L1 + 1) % L1 := by
              rw [show (u.val + 1) / 2 = u.val / 2 + 1 by omega, Nat.mod_add_mod,
                show a.val + t + (u.val / 2 + 1) = a.val + t + u.val / 2 + 1 by omega]
            have hinst := h1b ⟨(a.val + t + u.val / 2) % L1, Nat.mod_lt _ (by omega)⟩
            convert hinst using 2; exact Fin.ext hmod
          · simp only [hodd, show (u.val + 1) % 2 = 1 by omega, ↓reduceIte]
            convert h1a ⟨(a.val + t + u.val / 2) % L1, Nat.mod_lt _ (by omega)⟩ using 2
            exact Fin.ext (by dsimp; congr 1; omega)
    refine ⟨⟨⟨emb, ?_⟩, hemb_inj⟩⟩
    intro u v huv
    have hcyc : ∀ (n : ℕ) (hn : 3 ≤ n) (x y : Fin n), (cycleGraph n).Adj x y →
        y = ⟨(x.val + 1) % n, Nat.mod_lt _ (by omega)⟩ ∨ x = ⟨(y.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
      intro n hn x y hxy'
      cases n with
      | zero => omega
      | succ n1 =>
        cases n1 with
        | zero => omega
        | succ n2 =>
          rw [SimpleGraph.cycleGraph_adj] at hxy'
          rcases hxy' with h1 | h2
          · right
            have hy : x = y + 1 := by rw [← h1, add_sub_cancel]
            have hv : x.val = (y.val + 1) % (n2 + 2) := by
              rw [hy, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n2 + 2)]
            exact Fin.ext hv
          · left
            have hx : y = x + 1 := by rw [← h2, add_sub_cancel]
            have hv : y.val = (x.val + 1) % (n2 + 2) := by
              rw [hx, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n2 + 2)]
            exact Fin.ext hv
    rcases hcyc (2 * k) (by omega) u v huv with hv | hu
    · rw [hv]; exact hstep u
    · rw [hu]; exact (hstep v).symm
  -- Combine both sides!
  let A := Finset.univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
    p.1.val < L1 ∧ L1 ≤ p.2.val ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let B := Finset.univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
    L1 ≤ p.1.val ∧ p.2.val < L1 ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  have hsub : (Finset.univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
      ((p.1.val < L1 ∧ L1 ≤ p.2.val) ∨ (L1 ≤ p.1.val ∧ p.2.val < L1)) ∧
        G.Adj (Sum.inl p.1) (Sum.inr p.2)) ⊆ A ∪ B := by
    intro p hp; simp only [mem_union, A, B, mem_filter, mem_univ, true_and] at hp ⊢
    rcases hp.1 with h | h
    · exact Or.inl ⟨h.1, h.2, hp.2⟩
    · exact Or.inr ⟨h.1, h.2, hp.2⟩
  have hA : A.card ≤ L2 * dCSharp m d1 := by
    have hbij : A.card = ∑ j : Fin L2,
        (Finset.univ.filter fun i : Fin L1 => G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨L1 + j.val, by omega⟩)).card := by
      rw [← Finset.card_sigma]
      apply Finset.card_bij (fun p hp => ⟨⟨p.2.val - L1, by have := p.2.isLt; omega⟩, ⟨p.1.val, (mem_filter.mp hp).2.1⟩⟩)
      · intro p hp; simp only [A, mem_filter, mem_univ, true_and] at hp; simp only [mem_sigma, mem_univ, true_and, mem_filter]
        have heq : (⟨L1 + (p.2.val - L1), by have := p.2.isLt; omega⟩ : Fin (L1 + L2)) = p.2 := Fin.ext (by dsimp; omega)
        rw [heq]; exact hp.2.2
      · intro p1 hp1 p2 hp2 heq
        simp only [A, mem_filter, mem_univ, true_and] at hp1 hp2
        have h1 := congrArg (fun z => z.1.val) heq; have h2 := congrArg (fun z => z.2.val) heq; dsimp at h1 h2
        exact Prod.ext (Fin.ext h2) (Fin.ext (by omega))
      · intro q hq; simp only [mem_sigma, mem_univ, true_and, mem_filter] at hq
        refine ⟨(⟨q.2.val, by omega⟩, ⟨L1 + q.1.val, by omega⟩), ?_, ?_⟩
        · simp only [A, mem_filter, mem_univ, true_and]; exact ⟨q.2.isLt, by omega, hq⟩
        · apply Sigma.ext
          · exact Fin.ext (by simp)
          · apply heq_of_eq; exact Fin.ext (by simp)
    rw [hbij]
    calc ∑ j : Fin L2, _ ≤ ∑ _j : Fin L2, dCSharp m d1 := Finset.sum_le_sum fun j _ => hS_forb_L j
      _ = L2 * dCSharp m d1 := by simp
  have hB : B.card ≤ L2 * dCSharp m d1 := by
    have hbij : B.card = ∑ j : Fin L2,
        (Finset.univ.filter fun i : Fin L1 => G.Adj (Sum.inl ⟨L1 + j.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)).card := by
      rw [← Finset.card_sigma]
      apply Finset.card_bij (fun p hp => ⟨⟨p.1.val - L1, by have := p.1.isLt; omega⟩, ⟨p.2.val, (mem_filter.mp hp).2.2.1⟩⟩)
      · intro p hp; simp only [B, mem_filter, mem_univ, true_and] at hp; simp only [mem_sigma, mem_univ, true_and, mem_filter]
        have heq : (⟨L1 + (p.1.val - L1), by have := p.1.isLt; omega⟩ : Fin (L1 + L2)) = p.1 := Fin.ext (by dsimp; omega)
        rw [heq]; exact hp.2.2
      · intro p1 hp1 p2 hp2 heq
        simp only [B, mem_filter, mem_univ, true_and] at hp1 hp2
        have h1 := congrArg (fun z => z.1.val) heq; have h2 := congrArg (fun z => z.2.val) heq; dsimp at h1 h2
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext h2)
      · intro q hq; simp only [mem_sigma, mem_univ, true_and, mem_filter] at hq
        refine ⟨(⟨L1 + q.1.val, by omega⟩, ⟨q.2.val, by omega⟩), ?_, ?_⟩
        · simp only [B, mem_filter, mem_univ, true_and]; exact ⟨by omega, q.2.isLt, hq⟩
        · apply Sigma.ext
          · exact Fin.ext (by simp)
          · apply heq_of_eq; exact Fin.ext (by simp)
    rw [hbij]
    calc ∑ j : Fin L2, _ ≤ ∑ _j : Fin L2, dCSharp m d1 := Finset.sum_le_sum fun j _ => hS_forb_R j
      _ = L2 * dCSharp m d1 := by simp
  calc _ ≤ (A ∪ B).card := Finset.card_le_card hsub
    _ ≤ A.card + B.card := Finset.card_union_le A B
    _ ≤ 2 * L2 * dCSharp m d1 := by linarith

lemma validE12_21_35 (hCB : CycleBounds) (hFE : FiniteEngines) (hCC : CrossAndChordEngines)
    (m : ℕ) (hm1 : 21 ≤ m) (hm2 : m ≤ 35) : ValidE12Bound e12_21_35 m := by
  intro d1 d2 hd1 hd12 hdhi; dsimp only; intro G hG h1a h1b h2a h2b hmid
  have hbase : (Finset.univ.filter fun p : Fin ((m + d1) + (m + d2)) × Fin ((m + d1) + (m + d2)) =>
      ((p.1.val < m + d1 ∧ m + d1 ≤ p.2.val) ∨ (m + d1 ≤ p.1.val ∧ p.2.val < m + d1)) ∧
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ eC1C2Base m d1 d2 := by
    have hb_deg := e12_deg_bound m d1 d2 (by omega) hd1 hCC G h1a h1b hmid
    have hb_cb := hCB.2.2 m d1 d2 (by omega) hd1 hd12 G hG h1a h1b h2a h2b hmid
    have hb0 : _ ≤ min (2 * (m + d2) * dCSharp m d1)
        ((m + d2) * (2 * ((m + d1) / (d1 + 3)) + min 2 ((m + d1) % (d1 + 3))) + 3 * ((m + d1) + (m + d2))) :=
      le_min hb_deg hb_cb
    unfold eC1C2Base; dsimp only
    by_cases heq : d1 = d2
    · subst heq; simp only [↓reduceIte]
      by_cases hd1_1 : d1 = 1
      · subst hd1_1; simp only [↓reduceIte]
        have hfe2 := hFE.2.1 m (by omega) G hG h1a h1b h2a h2b (hmid m (le_refl m) (by omega))
        exact le_min hb0 (by split_ifs at hfe2 ⊢ <;> omega)
      · simp only [hd1_1, ↓reduceIte]
        exact le_min hb0 (hCC.2.2.2.2.2.1 m d1 (by omega) (by omega) G hG h1a h1b h2a h2b hmid)
    · simp only [heq, ↓reduceIte]
      have hH : 4 < m - 1 := by omega
      simp only [hH, ↓reduceIte]
      have h32 := hCC.2.2.2.2.1 m d1 d2 (by omega) hd1 (by omega) (by omega) G hG h1a h1b h2a h2b hmid
      have h32_1 : (Finset.univ.filter fun p : Fin ((m + d1) + (m + d2)) × Fin ((m + d1) + (m + d2)) =>
          ((p.1.val < m + d1 ∧ m + d1 ≤ p.2.val) ∨ (m + d1 ≤ p.1.val ∧ p.2.val < m + d1)) ∧
            G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
          2 * (((m + d2) * (((m - 1) * dCSharp m d1 + 2 * (m + d1) - 3 * (if (m + d1) % 2 = 0 then 2 else 1)) / 2)) / (m - 1)) := by
        simpa [show m + d1 - d1 - 1 = m - 1 by omega] using h32.1
      have hb1 := le_min hb0 h32_1
      by_cases h13 : d1 = 1 ∧ d2 = 3 ∧ 4 ≤ m - 1 - 1
      · rcases h13 with ⟨rfl, rfl, h4⟩
        simp only [show ¬ (1 = 1 ∧ 3 = 2 ∧ 3 ≤ m - 1 - 1) by omega, show (1 = 1 ∧ 3 = 3 ∧ 4 ≤ m - 1 - 1) by omega, ↓reduceIte]
        have h32_3 : (Finset.univ.filter fun p : Fin ((m + 1) + (m + 3)) × Fin ((m + 1) + (m + 3)) =>
            ((p.1.val < m + 1 ∧ m + 1 ≤ p.2.val) ∨ (m + 1 ≤ p.1.val ∧ p.2.val < m + 1)) ∧
              G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
            2 * (((m + 3) * (((m - 1) * (if (m + 1) % 2 = 0 then 2 * ((m + 1) / 6) else (m + 1) / 3) + 6 * (m + 1) - 7 * (if (m + 1) % 2 = 0 then 2 else 1)) / 2)) / (m - 1)) := by
          simpa [show m + 1 - 1 - 1 = m - 1 by omega] using h32.2.2 rfl rfl (by omega)
        exact le_min hb1 h32_3
      · simp only [h13, ↓reduceIte]
        by_cases h12 : d1 = 1 ∧ d2 = 2 ∧ 3 ≤ m - 1 - 1
        · rcases h12 with ⟨rfl, rfl, h3⟩
          simp only [show (1 = 1 ∧ 2 = 2 ∧ 3 ≤ m - 1 - 1) by omega, ↓reduceIte]
          have h32_2 : (Finset.univ.filter fun p : Fin ((m + 1) + (m + 2)) × Fin ((m + 1) + (m + 2)) =>
              ((p.1.val < m + 1 ∧ m + 1 ≤ p.2.val) ∨ (m + 1 ≤ p.1.val ∧ p.2.val < m + 1)) ∧
                G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
              2 * (((m + 2) * (((m - 1) * (2 * (m + 1) / 5) + 5 * (m + 1) - 6 * (if (m + 1) % 2 = 0 then 2 else 1)) / 2)) / (m - 1)) := by
            simpa [show m + 1 - 1 - 1 = m - 1 by omega] using h32.2.1 rfl rfl (by omega)
          exact le_min hb1 h32_2
        · simp only [h12, ↓reduceIte]; exact hb1
  unfold e12_21_35
  split_ifs with h22 h23 h24 h27
  · rcases h22 with ⟨rfl, rfl, rfl⟩
    exact delsarte_of_cert 22 1 2 (by omega) (by omega) (by omega) _ _ _ _ _ _ _ _ _ _ _ 236 del_22_idx del_22_ok hCC G hG h1a h1b h2a h2b hmid
  · rcases h23 with ⟨rfl, rfl, rfl⟩
    exact delsarte_of_cert 23 1 2 (by omega) (by omega) (by omega) _ _ _ _ _ _ _ _ _ _ _ 260 del_23_idx del_23_ok hCC G hG h1a h1b h2a h2b hmid
  · rcases h24 with ⟨rfl, rfl, rfl⟩
    exact delsarte_of_cert 24 1 2 (by omega) (by omega) (by omega) _ _ _ _ _ _ _ _ _ _ _ 288 del_24_idx del_24_ok hCC G hG h1a h1b h2a h2b hmid
  · rcases h27 with ⟨rfl, rfl, rfl⟩
    exact delsarte_of_cert 27 1 2 (by omega) (by omega) (by omega) _ _ _ _ _ _ _ _ _ _ _ 348 del_27_idx del_27_ok hCC G hG h1a h1b h2a h2b hmid
  · exact hbase


end H4R1H2

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro hCB hFE hCC m hm1 hm2
  exact H4R1H2.validE12_21_35 hCB hFE hCC m hm1 hm2
