import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1

namespace H4ValidE12

open SimpleGraph Finset

section
open scoped Classical
 Finset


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

private noncomputable def bipEdgesIn {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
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

def eC14_20 (m d W0 : ℕ) : ℕ :=
  if m = 14 ∧ d = 1 ∧ W0 = 5 then 84
  else if m = 14 ∧ d = 1 ∧ W0 = 6 then 68
  else if m = 14 ∧ d = 1 ∧ W0 = 7 then 61
  else if m = 14 ∧ d = 2 ∧ W0 = 5 then 100
  else if m = 14 ∧ d = 2 ∧ W0 = 6 then 82
  else if m = 15 ∧ d = 1 ∧ W0 = 4 then 114
  else if m = 15 ∧ d = 1 ∧ W0 = 5 then 104
  else if m = 15 ∧ d = 1 ∧ W0 = 6 then 86
  else if m = 15 ∧ d = 1 ∧ W0 = 7 then 82
  else if m = 15 ∧ d = 1 ∧ W0 = 8 then 64
  else if m = 16 ∧ d = 1 ∧ W0 = 5 then 134
  else if m = 16 ∧ d = 1 ∧ W0 = 6 then 120
  else if m = 16 ∧ d = 1 ∧ W0 = 7 then 110
  else if m = 16 ∧ d = 1 ∧ W0 = 8 then 92
  else if m = 17 ∧ d = 1 ∧ W0 = 5 then 156
  else if m = 17 ∧ d = 1 ∧ W0 = 6 then 134
  else if m = 17 ∧ d = 1 ∧ W0 = 7 then 128
  else if m = 17 ∧ d = 1 ∧ W0 = 8 then 111
  else if m = 18 ∧ d = 1 ∧ W0 = 8 then 156
  else if m = 18 ∧ d = 1 ∧ W0 = 9 then 136
  else if m = 19 ∧ d = 1 ∧ W0 = 6 then 172
  else if m = 19 ∧ d = 1 ∧ W0 = 7 then 163
  else if m = 19 ∧ d = 1 ∧ W0 = 8 then 150
  else if m = 19 ∧ d = 1 ∧ W0 = 9 then 147
  else if m = 19 ∧ d = 1 ∧ W0 = 10 then 129
  else if m = 20 ∧ d = 1 ∧ W0 = 10 then 179
  else chordBound m d W0

def e12_14_20 (m d1 d2 : ℕ) : ℕ :=
  if m = 14 ∧ d1 = 1 ∧ d2 = 2 then 110
  else if m = 14 ∧ d1 = 2 ∧ d2 = 2 then 94
  else if m = 15 ∧ d1 = 1 ∧ d2 = 2 then 118
  else if m = 15 ∧ d1 = 1 ∧ d2 = 3 then 102
  else if m = 15 ∧ d1 = 3 ∧ d2 = 3 then 72
  else if m = 16 ∧ d1 = 1 ∧ d2 = 2 then 128
  else if m = 16 ∧ d1 = 2 ∧ d2 = 2 then 116
  else if m = 18 ∧ d1 = 1 ∧ d2 = 2 then 166
  else if m = 20 ∧ d1 = 1 ∧ d2 = 2 then 202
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


end

def isForbDelsarteC (m d1 d2 dx dy : ℕ) : Bool :=
  let L1 := m + d1
  let L2 := m + d2
  let bad : ℕ → Bool := fun h => decide (m ≤ h ∧ h < m + d1)
  if dx = 0 ∧ dy = 0 then false
  else if dx = 0 then bad (1 + dy) || bad (1 + L1 - dy)
  else if dy = 0 then bad (1 + dx) || bad (1 + L2 - dx)
  else
    bad (1 + dx + dy) || bad (1 + dx + L1 - dy) ||
    bad (1 + L2 - dx + dy) || bad (1 + L2 - dx + L1 - dy)

lemma isForbDelsarteC_eq (m d1 d2 dx dy : ℕ) :
    isForbDelsarteC m d1 d2 dx dy = isForbDelsarte m d1 d2 dx dy := by
  unfold isForbDelsarteC isForbDelsarte
  simp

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
    if (dx = 0 ∧ dy = 0) ∨ isForbDelsarteC m d1 d2 dx dy then true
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

section
open scoped Classical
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
    have hcond_f : ¬ ((dx = 0 ∧ dy = 0) ∨ isForbDelsarteC m d1 d2 dx dy = true) := by
      rw [isForbDelsarteC_eq]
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


end

def del_14_1_2_c2 : Array (Array ℤ) := #[#[10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000],#[10000, 9239, 7071, 3827, 0, -3827, -7071, -9239, -10000, -9239, -7071, -3827, 0, 3827, 7071, 9239],#[10000, 7071, 0, -7071, -10000, -7071, 0, 7071, 10000, 7071, 0, -7071, -10000, -7071, 0, 7071],#[10000, 3827, -7071, -9239, 0, 9239, 7071, -3827, -10000, -3827, 7071, 9239, 0, -9239, -7071, 3827],#[10000, 0, -10000, 0, 10000, 0, -10000, 0, 10000, 0, -10000, 0, 10000, 0, -10000, 0],#[10000, -3827, -7071, 9239, 0, -9239, 7071, 3827, -10000, 3827, 7071, -9239, 0, 9239, -7071, -3827],#[10000, -7071, 0, 7071, -10000, 7071, 0, -7071, 10000, -7071, 0, 7071, -10000, 7071, 0, -7071],#[10000, -9239, 7071, -3827, 0, 3827, -7071, 9239, -10000, 9239, -7071, 3827, 0, -3827, 7071, -9239],#[10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000]]
def del_14_1_2_s2 : Array (Array ℤ) := #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],#[0, 3827, 7071, 9239, 10000, 9239, 7071, 3827, 0, -3827, -7071, -9239, -10000, -9239, -7071, -3827],#[0, 7071, 10000, 7071, 0, -7071, -10000, -7071, 0, 7071, 10000, 7071, 0, -7071, -10000, -7071],#[0, 9239, 7071, -3827, -10000, -3827, 7071, 9239, 0, -9239, -7071, 3827, 10000, 3827, -7071, -9239],#[0, 10000, 0, -10000, 0, 10000, 0, -10000, 0, 10000, 0, -10000, 0, 10000, 0, -10000],#[0, 9239, -7071, -3827, 10000, -3827, -7071, 9239, 0, -9239, 7071, 3827, -10000, 3827, 7071, -9239],#[0, 7071, -10000, 7071, 0, -7071, 10000, -7071, 0, 7071, -10000, 7071, 0, -7071, 10000, -7071],#[0, 3827, -7071, 9239, -10000, 9239, -7071, 3827, 0, -3827, 7071, -9239, 10000, -9239, 7071, -3827],#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def del_14_1_2_lo2 : Array (Array ℤ) := #[#[100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000],#[99998082, 92389686, 70710000, 38268252, 0, -38270000, -70715306, -92390000, -100005050, -92390000, -70715306, -38270000, 0, 38268252, 70710000, 92389686],#[99998082, 70710000, 0, -70710000, -100000000, -70710000, 0, 70710000, 99998082, 70710000, 0, -70710000, -100000000, -70710000, 0, 70710000],#[99998082, 38268252, -70715306, -92390000, 0, 92389686, 70710000, -38270000, -100005050, -38270000, 70710000, 92389686, 0, -92390000, -70715306, 38268252],#[100000000, 0, -100000000, 0, 100000000, 0, -100000000, 0, 100000000, 0, -100000000, 0, 100000000, 0, -100000000, 0],#[99998082, -38270000, -70715306, 92389686, 0, -92390000, 70710000, 38268252, -100005050, 38268252, 70710000, -92390000, 0, 92389686, -70715306, -38270000],#[99998082, -70710000, 0, 70710000, -100000000, 70710000, 0, -70710000, 99998082, -70710000, 0, 70710000, -100000000, 70710000, 0, -70710000],#[99998082, -92390000, 70710000, -38270000, 0, 38268252, -70715306, 92389686, -100005050, 92389686, -70715306, 38268252, 0, -38270000, 70710000, -92390000],#[100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000]]
def del_14_1_2_hi2 : Array (Array ℤ) := #[#[100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000],#[100005050, 92390000, 70715306, 38270000, 0, -38268252, -70710000, -92389686, -99998082, -92389686, -70710000, -38268252, 0, 38270000, 70715306, 92390000],#[100000000, 70710000, 0, -70710000, -99998082, -70710000, 0, 70710000, 100000000, 70710000, 0, -70710000, -99998082, -70710000, 0, 70710000],#[100005050, 38270000, -70710000, -92389686, 0, 92390000, 70715306, -38268252, -99998082, -38268252, 70715306, 92390000, 0, -92389686, -70710000, 38270000],#[100000000, 0, -100000000, 0, 100000000, 0, -100000000, 0, 100000000, 0, -100000000, 0, 100000000, 0, -100000000, 0],#[100005050, -38268252, -70710000, 92390000, 0, -92389686, 70715306, 38270000, -99998082, 38270000, 70715306, -92389686, 0, 92390000, -70710000, -38268252],#[100000000, -70710000, 0, 70710000, -99998082, 70710000, 0, -70710000, 100000000, -70710000, 0, 70710000, -99998082, 70710000, 0, -70710000],#[100005050, -92389686, 70715306, -38268252, 0, 38270000, -70710000, 92390000, -99998082, 92390000, -70710000, 38270000, 0, -38268252, 70715306, -92389686],#[100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000]]
def del_14_1_2_c1 : Array (Array ℤ) := #[#[10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000],#[10000, 9135, 6691, 3090, -1045, -5000, -8090, -9781, -9781, -8090, -5000, -1045, 3090, 6691, 9135],#[10000, 6691, -1045, -8090, -9781, -5000, 3090, 9135, 9135, 3090, -5000, -9781, -8090, -1045, 6691],#[10000, 3090, -8090, -8090, 3090, 10000, 3090, -8090, -8090, 3090, 10000, 3090, -8090, -8090, 3090],#[10000, -1045, -9781, 3090, 9135, -5000, -8090, 6691, 6691, -8090, -5000, 9135, 3090, -9781, -1045],#[10000, -5000, -5000, 10000, -5000, -5000, 10000, -5000, -5000, 10000, -5000, -5000, 10000, -5000, -5000],#[10000, -8090, 3090, 3090, -8090, 10000, -8090, 3090, 3090, -8090, 10000, -8090, 3090, 3090, -8090],#[10000, -9781, 9135, -8090, 6691, -5000, 3090, -1045, -1045, 3090, -5000, 6691, -8090, 9135, -9781]]
def del_14_1_2_s1 : Array (Array ℤ) := #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],#[0, 4067, 7431, 9511, 9945, 8660, 5878, 2079, -2079, -5878, -8660, -9945, -9511, -7431, -4067],#[0, 7431, 9945, 5878, -2079, -8660, -9511, -4067, 4067, 9511, 8660, 2079, -5878, -9945, -7431],#[0, 9511, 5878, -5878, -9511, 0, 9511, 5878, -5878, -9511, 0, 9511, 5878, -5878, -9511],#[0, 9945, -2079, -9511, 4067, 8660, -5878, -7431, 7431, 5878, -8660, -4067, 9511, 2079, -9945],#[0, 8660, -8660, 0, 8660, -8660, 0, 8660, -8660, 0, 8660, -8660, 0, 8660, -8660],#[0, 5878, -9511, 9511, -5878, 0, 5878, -9511, 9511, -5878, 0, 5878, -9511, 9511, -5878],#[0, 2079, -4067, 5878, -7431, 8660, -9511, 9945, -9945, 9511, -8660, 7431, -5878, 4067, -2079]]
def del_14_1_2_lo1 : Array (Array ℤ) := #[#[100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000],#[99988714, 91344162, 66907736, 30896800, -10454780, -50002660, -80911021, -97815945, -97815945, -80911021, -50002660, -10454780, 30896800, 66907736, 91344162],#[99988714, 66907736, -10454780, -80911021, -97815945, -50002660, 30896800, 91344162, 91344162, 30896800, -50002660, -97815945, -80911021, -10454780, 66907736],#[99998984, 30897216, -80911021, -80911021, 30897216, 99998984, 30897216, -80911021, -80911021, 30897216, 99998984, 30897216, -80911021, -80911021, 30897216],#[99988714, -10454780, -97815945, 30896800, 91344162, -50002660, -80911021, 66907736, 66907736, -80911021, -50002660, 91344162, 30896800, -97815945, -10454780],#[99995600, -50000000, -50000000, 99995600, -50000000, -50000000, 99995600, -50000000, -50000000, 99995600, -50000000, -50000000, 99995600, -50000000, -50000000],#[99998984, -80911021, 30897216, 30897216, -80911021, 99998984, -80911021, 30897216, 30897216, -80911021, 99998984, -80911021, 30897216, 30897216, -80911021],#[99988714, -97815945, 91344162, -80911021, 66907736, -50002660, 30896800, -10454780, -10454780, 30896800, -50002660, 66907736, -80911021, 91344162, -97815945]]
def del_14_1_2_hi1 : Array (Array ℤ) := #[#[100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000],#[100007221, 91357845, 66915260, 30907558, -10449921, -49992390, -80893390, -97804728, -97804728, -80893390, -49992390, -10449921, 30907558, 66915260, 91357845],#[100007221, 66915260, -10449921, -80893390, -97804728, -49992390, 30907558, 91357845, 91357845, 30907558, -49992390, -97804728, -80893390, -10449921, 66915260],#[100007221, 30907558, -80900000, -80900000, 30907558, 100007221, 30907558, -80900000, -80900000, 30907558, 100007221, 30907558, -80900000, -80900000, 30907558],#[100007221, -10449921, -97804728, 30907558, 91357845, -49992390, -80893390, 66915260, 66915260, -80893390, -49992390, 91357845, 30907558, -97804728, -10449921],#[100000000, -49995600, -49995600, 100000000, -49995600, -49995600, 100000000, -49995600, -49995600, 100000000, -49995600, -49995600, 100000000, -49995600, -49995600],#[100007221, -80900000, 30907558, 30907558, -80900000, 100007221, -80900000, 30907558, 30907558, -80900000, 100007221, -80900000, 30907558, 30907558, -80900000],#[100007221, -97804728, 91357845, -80893390, 66915260, -49992390, 30907558, -10449921, -10449921, 30907558, -49992390, 66915260, -80893390, 91357845, -97804728]]
def del_14_1_2_coeffs : List (ℕ × ℕ × ℕ) := [(0,1,10487),(0,4,235),(0,5,2076),(1,0,8232),(1,1,11945),(1,3,2289),(1,4,15438),(1,5,7365),(1,6,6820),(1,7,7980),(2,0,4322),(2,1,1586),(2,2,195),(2,3,5552),(2,4,11072),(2,5,25559),(2,6,20852),(2,7,16486),(3,0,8497),(3,1,20916),(3,2,12439),(3,4,3715),(3,5,13049),(3,6,17053),(3,7,15037),(4,0,8166),(4,1,18938),(4,2,23822),(4,3,10395),(4,6,7723),(5,1,7295),(5,2,8732),(5,3,6331),(5,4,2589),(5,5,12450),(5,6,7610),(5,7,2374),(6,2,2995),(6,3,4299),(6,4,521),(6,6,17541),(6,7,27107),(7,0,5640),(7,1,8079),(7,2,16893),(7,3,12337),(7,4,4837),(7,6,4173),(7,7,26057),(8,0,5112),(8,1,11993),(8,2,5822),(8,3,11171),(8,4,9522),(8,7,2625)]
set_option maxRecDepth 2000 in
lemma del_14_1_2_idx : del_14_1_2_coeffs.all (fun t => decide (t.1 < del_14_1_2_c2.size ∧ t.2.1 < del_14_1_2_c1.size)) = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_1_2_h1 : (decide (0 < (99561823738857589192 : ℤ)) && decide (2 * (1 + ((5423918555020572620950 : ℤ) / (99561823738857589192 : ℤ)).toNat) ≤ 110) && decide ((del_14_1_2_coeffs.map fun t => (t.2.2 : ℤ) * (del_14_1_2_hi2.getD t.1 #[]).getD 0 0 * (del_14_1_2_hi1.getD t.2.1 #[]).getD 0 0).sum ≤ (5423918555020572620950 : ℤ))) = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_1_2_br2 : checkBracket1D 16 del_14_1_2_c2 del_14_1_2_s2 del_14_1_2_lo2 del_14_1_2_hi2 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_1_2_br1 : checkBracket1D 15 del_14_1_2_c1 del_14_1_2_s1 del_14_1_2_lo1 del_14_1_2_hi1 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_1_2_dx_0 : checkDelsarteOffDx 14 1 2 del_14_1_2_lo2 del_14_1_2_hi2 del_14_1_2_lo1 del_14_1_2_hi1 del_14_1_2_coeffs 99561823738857589192 0 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_1_2_dx_1 : checkDelsarteOffDx 14 1 2 del_14_1_2_lo2 del_14_1_2_hi2 del_14_1_2_lo1 del_14_1_2_hi1 del_14_1_2_coeffs 99561823738857589192 1 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_1_2_dx_2 : checkDelsarteOffDx 14 1 2 del_14_1_2_lo2 del_14_1_2_hi2 del_14_1_2_lo1 del_14_1_2_hi1 del_14_1_2_coeffs 99561823738857589192 2 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_1_2_dx_3 : checkDelsarteOffDx 14 1 2 del_14_1_2_lo2 del_14_1_2_hi2 del_14_1_2_lo1 del_14_1_2_hi1 del_14_1_2_coeffs 99561823738857589192 3 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_1_2_dx_4 : checkDelsarteOffDx 14 1 2 del_14_1_2_lo2 del_14_1_2_hi2 del_14_1_2_lo1 del_14_1_2_hi1 del_14_1_2_coeffs 99561823738857589192 4 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_1_2_dx_5 : checkDelsarteOffDx 14 1 2 del_14_1_2_lo2 del_14_1_2_hi2 del_14_1_2_lo1 del_14_1_2_hi1 del_14_1_2_coeffs 99561823738857589192 5 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_1_2_dx_6 : checkDelsarteOffDx 14 1 2 del_14_1_2_lo2 del_14_1_2_hi2 del_14_1_2_lo1 del_14_1_2_hi1 del_14_1_2_coeffs 99561823738857589192 6 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_1_2_dx_7 : checkDelsarteOffDx 14 1 2 del_14_1_2_lo2 del_14_1_2_hi2 del_14_1_2_lo1 del_14_1_2_hi1 del_14_1_2_coeffs 99561823738857589192 7 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_1_2_dx_8 : checkDelsarteOffDx 14 1 2 del_14_1_2_lo2 del_14_1_2_hi2 del_14_1_2_lo1 del_14_1_2_hi1 del_14_1_2_coeffs 99561823738857589192 8 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_1_2_dx_9 : checkDelsarteOffDx 14 1 2 del_14_1_2_lo2 del_14_1_2_hi2 del_14_1_2_lo1 del_14_1_2_hi1 del_14_1_2_coeffs 99561823738857589192 9 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_1_2_dx_10 : checkDelsarteOffDx 14 1 2 del_14_1_2_lo2 del_14_1_2_hi2 del_14_1_2_lo1 del_14_1_2_hi1 del_14_1_2_coeffs 99561823738857589192 10 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_1_2_dx_11 : checkDelsarteOffDx 14 1 2 del_14_1_2_lo2 del_14_1_2_hi2 del_14_1_2_lo1 del_14_1_2_hi1 del_14_1_2_coeffs 99561823738857589192 11 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_1_2_dx_12 : checkDelsarteOffDx 14 1 2 del_14_1_2_lo2 del_14_1_2_hi2 del_14_1_2_lo1 del_14_1_2_hi1 del_14_1_2_coeffs 99561823738857589192 12 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_1_2_dx_13 : checkDelsarteOffDx 14 1 2 del_14_1_2_lo2 del_14_1_2_hi2 del_14_1_2_lo1 del_14_1_2_hi1 del_14_1_2_coeffs 99561823738857589192 13 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_1_2_dx_14 : checkDelsarteOffDx 14 1 2 del_14_1_2_lo2 del_14_1_2_hi2 del_14_1_2_lo1 del_14_1_2_hi1 del_14_1_2_coeffs 99561823738857589192 14 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_1_2_dx_15 : checkDelsarteOffDx 14 1 2 del_14_1_2_lo2 del_14_1_2_hi2 del_14_1_2_lo1 del_14_1_2_hi1 del_14_1_2_coeffs 99561823738857589192 15 = true := by decide
set_option maxHeartbeats 1000000 in
lemma del_14_1_2_ok : checkDelsarteCert 14 1 2 del_14_1_2_c2 del_14_1_2_s2 del_14_1_2_lo2 del_14_1_2_hi2 del_14_1_2_c1 del_14_1_2_s1 del_14_1_2_lo1 del_14_1_2_hi1 del_14_1_2_coeffs 5423918555020572620950 99561823738857589192 110 = true := by
  apply checkDelsarteCert_of_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ del_14_1_2_h1 del_14_1_2_br2 del_14_1_2_br1
  intro dx hdx; interval_cases dx
  · exact del_14_1_2_dx_0
  · exact del_14_1_2_dx_1
  · exact del_14_1_2_dx_2
  · exact del_14_1_2_dx_3
  · exact del_14_1_2_dx_4
  · exact del_14_1_2_dx_5
  · exact del_14_1_2_dx_6
  · exact del_14_1_2_dx_7
  · exact del_14_1_2_dx_8
  · exact del_14_1_2_dx_9
  · exact del_14_1_2_dx_10
  · exact del_14_1_2_dx_11
  · exact del_14_1_2_dx_12
  · exact del_14_1_2_dx_13
  · exact del_14_1_2_dx_14
  · exact del_14_1_2_dx_15
def del_14_2_2_c2 : Array (Array ℤ) := #[#[10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000],#[10000, 9239, 7071, 3827, 0, -3827, -7071, -9239, -10000, -9239, -7071, -3827, 0, 3827, 7071, 9239],#[10000, 7071, 0, -7071, -10000, -7071, 0, 7071, 10000, 7071, 0, -7071, -10000, -7071, 0, 7071],#[10000, 3827, -7071, -9239, 0, 9239, 7071, -3827, -10000, -3827, 7071, 9239, 0, -9239, -7071, 3827],#[10000, 0, -10000, 0, 10000, 0, -10000, 0, 10000, 0, -10000, 0, 10000, 0, -10000, 0],#[10000, -3827, -7071, 9239, 0, -9239, 7071, 3827, -10000, 3827, 7071, -9239, 0, 9239, -7071, -3827],#[10000, -7071, 0, 7071, -10000, 7071, 0, -7071, 10000, -7071, 0, 7071, -10000, 7071, 0, -7071],#[10000, -9239, 7071, -3827, 0, 3827, -7071, 9239, -10000, 9239, -7071, 3827, 0, -3827, 7071, -9239],#[10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000]]
def del_14_2_2_s2 : Array (Array ℤ) := #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],#[0, 3827, 7071, 9239, 10000, 9239, 7071, 3827, 0, -3827, -7071, -9239, -10000, -9239, -7071, -3827],#[0, 7071, 10000, 7071, 0, -7071, -10000, -7071, 0, 7071, 10000, 7071, 0, -7071, -10000, -7071],#[0, 9239, 7071, -3827, -10000, -3827, 7071, 9239, 0, -9239, -7071, 3827, 10000, 3827, -7071, -9239],#[0, 10000, 0, -10000, 0, 10000, 0, -10000, 0, 10000, 0, -10000, 0, 10000, 0, -10000],#[0, 9239, -7071, -3827, 10000, -3827, -7071, 9239, 0, -9239, 7071, 3827, -10000, 3827, 7071, -9239],#[0, 7071, -10000, 7071, 0, -7071, 10000, -7071, 0, 7071, -10000, 7071, 0, -7071, 10000, -7071],#[0, 3827, -7071, 9239, -10000, 9239, -7071, 3827, 0, -3827, 7071, -9239, 10000, -9239, 7071, -3827],#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def del_14_2_2_lo2 : Array (Array ℤ) := #[#[100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000],#[99998082, 92389686, 70710000, 38268252, 0, -38270000, -70715306, -92390000, -100005050, -92390000, -70715306, -38270000, 0, 38268252, 70710000, 92389686],#[99998082, 70710000, 0, -70710000, -100000000, -70710000, 0, 70710000, 99998082, 70710000, 0, -70710000, -100000000, -70710000, 0, 70710000],#[99998082, 38268252, -70715306, -92390000, 0, 92389686, 70710000, -38270000, -100005050, -38270000, 70710000, 92389686, 0, -92390000, -70715306, 38268252],#[100000000, 0, -100000000, 0, 100000000, 0, -100000000, 0, 100000000, 0, -100000000, 0, 100000000, 0, -100000000, 0],#[99998082, -38270000, -70715306, 92389686, 0, -92390000, 70710000, 38268252, -100005050, 38268252, 70710000, -92390000, 0, 92389686, -70715306, -38270000],#[99998082, -70710000, 0, 70710000, -100000000, 70710000, 0, -70710000, 99998082, -70710000, 0, 70710000, -100000000, 70710000, 0, -70710000],#[99998082, -92390000, 70710000, -38270000, 0, 38268252, -70715306, 92389686, -100005050, 92389686, -70715306, 38268252, 0, -38270000, 70710000, -92390000],#[100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000]]
def del_14_2_2_hi2 : Array (Array ℤ) := #[#[100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000],#[100005050, 92390000, 70715306, 38270000, 0, -38268252, -70710000, -92389686, -99998082, -92389686, -70710000, -38268252, 0, 38270000, 70715306, 92390000],#[100000000, 70710000, 0, -70710000, -99998082, -70710000, 0, 70710000, 100000000, 70710000, 0, -70710000, -99998082, -70710000, 0, 70710000],#[100005050, 38270000, -70710000, -92389686, 0, 92390000, 70715306, -38268252, -99998082, -38268252, 70715306, 92390000, 0, -92389686, -70710000, 38270000],#[100000000, 0, -100000000, 0, 100000000, 0, -100000000, 0, 100000000, 0, -100000000, 0, 100000000, 0, -100000000, 0],#[100005050, -38268252, -70710000, 92390000, 0, -92389686, 70715306, 38270000, -99998082, 38270000, 70715306, -92389686, 0, 92390000, -70710000, -38268252],#[100000000, -70710000, 0, 70710000, -99998082, 70710000, 0, -70710000, 100000000, -70710000, 0, 70710000, -99998082, 70710000, 0, -70710000],#[100005050, -92389686, 70715306, -38268252, 0, 38270000, -70710000, 92390000, -99998082, 92390000, -70710000, 38270000, 0, -38268252, 70715306, -92389686],#[100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000]]
def del_14_2_2_c1 : Array (Array ℤ) := #[#[10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000],#[10000, 9239, 7071, 3827, 0, -3827, -7071, -9239, -10000, -9239, -7071, -3827, 0, 3827, 7071, 9239],#[10000, 7071, 0, -7071, -10000, -7071, 0, 7071, 10000, 7071, 0, -7071, -10000, -7071, 0, 7071],#[10000, 3827, -7071, -9239, 0, 9239, 7071, -3827, -10000, -3827, 7071, 9239, 0, -9239, -7071, 3827],#[10000, 0, -10000, 0, 10000, 0, -10000, 0, 10000, 0, -10000, 0, 10000, 0, -10000, 0],#[10000, -3827, -7071, 9239, 0, -9239, 7071, 3827, -10000, 3827, 7071, -9239, 0, 9239, -7071, -3827],#[10000, -7071, 0, 7071, -10000, 7071, 0, -7071, 10000, -7071, 0, 7071, -10000, 7071, 0, -7071],#[10000, -9239, 7071, -3827, 0, 3827, -7071, 9239, -10000, 9239, -7071, 3827, 0, -3827, 7071, -9239],#[10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000]]
def del_14_2_2_s1 : Array (Array ℤ) := #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],#[0, 3827, 7071, 9239, 10000, 9239, 7071, 3827, 0, -3827, -7071, -9239, -10000, -9239, -7071, -3827],#[0, 7071, 10000, 7071, 0, -7071, -10000, -7071, 0, 7071, 10000, 7071, 0, -7071, -10000, -7071],#[0, 9239, 7071, -3827, -10000, -3827, 7071, 9239, 0, -9239, -7071, 3827, 10000, 3827, -7071, -9239],#[0, 10000, 0, -10000, 0, 10000, 0, -10000, 0, 10000, 0, -10000, 0, 10000, 0, -10000],#[0, 9239, -7071, -3827, 10000, -3827, -7071, 9239, 0, -9239, 7071, 3827, -10000, 3827, 7071, -9239],#[0, 7071, -10000, 7071, 0, -7071, 10000, -7071, 0, 7071, -10000, 7071, 0, -7071, 10000, -7071],#[0, 3827, -7071, 9239, -10000, 9239, -7071, 3827, 0, -3827, 7071, -9239, 10000, -9239, 7071, -3827],#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def del_14_2_2_lo1 : Array (Array ℤ) := #[#[100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000],#[99998082, 92389686, 70710000, 38268252, 0, -38270000, -70715306, -92390000, -100005050, -92390000, -70715306, -38270000, 0, 38268252, 70710000, 92389686],#[99998082, 70710000, 0, -70710000, -100000000, -70710000, 0, 70710000, 99998082, 70710000, 0, -70710000, -100000000, -70710000, 0, 70710000],#[99998082, 38268252, -70715306, -92390000, 0, 92389686, 70710000, -38270000, -100005050, -38270000, 70710000, 92389686, 0, -92390000, -70715306, 38268252],#[100000000, 0, -100000000, 0, 100000000, 0, -100000000, 0, 100000000, 0, -100000000, 0, 100000000, 0, -100000000, 0],#[99998082, -38270000, -70715306, 92389686, 0, -92390000, 70710000, 38268252, -100005050, 38268252, 70710000, -92390000, 0, 92389686, -70715306, -38270000],#[99998082, -70710000, 0, 70710000, -100000000, 70710000, 0, -70710000, 99998082, -70710000, 0, 70710000, -100000000, 70710000, 0, -70710000],#[99998082, -92390000, 70710000, -38270000, 0, 38268252, -70715306, 92389686, -100005050, 92389686, -70715306, 38268252, 0, -38270000, 70710000, -92390000],#[100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000]]
def del_14_2_2_hi1 : Array (Array ℤ) := #[#[100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000],#[100005050, 92390000, 70715306, 38270000, 0, -38268252, -70710000, -92389686, -99998082, -92389686, -70710000, -38268252, 0, 38270000, 70715306, 92390000],#[100000000, 70710000, 0, -70710000, -99998082, -70710000, 0, 70710000, 100000000, 70710000, 0, -70710000, -99998082, -70710000, 0, 70710000],#[100005050, 38270000, -70710000, -92389686, 0, 92390000, 70715306, -38268252, -99998082, -38268252, 70715306, 92390000, 0, -92389686, -70710000, 38270000],#[100000000, 0, -100000000, 0, 100000000, 0, -100000000, 0, 100000000, 0, -100000000, 0, 100000000, 0, -100000000, 0],#[100005050, -38268252, -70710000, 92390000, 0, -92389686, 70715306, 38270000, -99998082, 38270000, 70715306, -92389686, 0, 92390000, -70710000, -38268252],#[100000000, -70710000, 0, 70710000, -99998082, 70710000, 0, -70710000, 100000000, -70710000, 0, 70710000, -99998082, 70710000, 0, -70710000],#[100005050, -92389686, 70715306, -38268252, 0, 38270000, -70710000, 92390000, -99998082, 92390000, -70710000, 38270000, 0, -38268252, 70715306, -92389686],#[100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000]]
def del_14_2_2_coeffs : List (ℕ × ℕ × ℕ) := [(0,2,2751),(0,3,1375),(0,4,2352),(0,5,13040),(0,7,12409),(1,0,362),(1,1,20441),(1,3,5879),(1,4,10761),(1,5,5325),(1,6,24454),(1,8,8027),(2,0,9872),(2,4,13051),(2,5,13870),(2,6,9633),(2,7,9265),(2,8,639),(3,1,2851),(3,2,481),(3,5,11626),(3,6,10418),(3,7,16081),(4,1,10370),(4,2,4982),(4,6,7069),(4,7,5018),(4,8,12549),(5,0,13142),(5,1,12963),(5,2,14865),(5,5,8729),(5,8,316),(6,1,24182),(6,2,20170),(6,3,12289),(6,4,6240),(7,0,11711),(7,2,9389),(7,3,16508),(7,4,5584),(7,7,18809),(7,8,9703),(8,1,7510),(8,2,639),(8,6,14361),(8,7,9883),(8,8,4901)]
set_option maxRecDepth 2000 in
lemma del_14_2_2_idx : del_14_2_2_coeffs.all (fun t => decide (t.1 < del_14_2_2_c2.size ∧ t.2.1 < del_14_2_2_c1.size)) = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_2_2_h1 : (decide (0 < (99840998501747694212 : ℤ)) && decide (2 * (1 + ((4668690811280204030000 : ℤ) / (99840998501747694212 : ℤ)).toNat) ≤ 94) && decide ((del_14_2_2_coeffs.map fun t => (t.2.2 : ℤ) * (del_14_2_2_hi2.getD t.1 #[]).getD 0 0 * (del_14_2_2_hi1.getD t.2.1 #[]).getD 0 0).sum ≤ (4668690811280204030000 : ℤ))) = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_2_2_br2 : checkBracket1D 16 del_14_2_2_c2 del_14_2_2_s2 del_14_2_2_lo2 del_14_2_2_hi2 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_2_2_br1 : checkBracket1D 16 del_14_2_2_c1 del_14_2_2_s1 del_14_2_2_lo1 del_14_2_2_hi1 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_2_2_dx_0 : checkDelsarteOffDx 14 2 2 del_14_2_2_lo2 del_14_2_2_hi2 del_14_2_2_lo1 del_14_2_2_hi1 del_14_2_2_coeffs 99840998501747694212 0 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_2_2_dx_1 : checkDelsarteOffDx 14 2 2 del_14_2_2_lo2 del_14_2_2_hi2 del_14_2_2_lo1 del_14_2_2_hi1 del_14_2_2_coeffs 99840998501747694212 1 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_2_2_dx_2 : checkDelsarteOffDx 14 2 2 del_14_2_2_lo2 del_14_2_2_hi2 del_14_2_2_lo1 del_14_2_2_hi1 del_14_2_2_coeffs 99840998501747694212 2 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_2_2_dx_3 : checkDelsarteOffDx 14 2 2 del_14_2_2_lo2 del_14_2_2_hi2 del_14_2_2_lo1 del_14_2_2_hi1 del_14_2_2_coeffs 99840998501747694212 3 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_2_2_dx_4 : checkDelsarteOffDx 14 2 2 del_14_2_2_lo2 del_14_2_2_hi2 del_14_2_2_lo1 del_14_2_2_hi1 del_14_2_2_coeffs 99840998501747694212 4 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_2_2_dx_5 : checkDelsarteOffDx 14 2 2 del_14_2_2_lo2 del_14_2_2_hi2 del_14_2_2_lo1 del_14_2_2_hi1 del_14_2_2_coeffs 99840998501747694212 5 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_2_2_dx_6 : checkDelsarteOffDx 14 2 2 del_14_2_2_lo2 del_14_2_2_hi2 del_14_2_2_lo1 del_14_2_2_hi1 del_14_2_2_coeffs 99840998501747694212 6 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_2_2_dx_7 : checkDelsarteOffDx 14 2 2 del_14_2_2_lo2 del_14_2_2_hi2 del_14_2_2_lo1 del_14_2_2_hi1 del_14_2_2_coeffs 99840998501747694212 7 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_2_2_dx_8 : checkDelsarteOffDx 14 2 2 del_14_2_2_lo2 del_14_2_2_hi2 del_14_2_2_lo1 del_14_2_2_hi1 del_14_2_2_coeffs 99840998501747694212 8 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_2_2_dx_9 : checkDelsarteOffDx 14 2 2 del_14_2_2_lo2 del_14_2_2_hi2 del_14_2_2_lo1 del_14_2_2_hi1 del_14_2_2_coeffs 99840998501747694212 9 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_2_2_dx_10 : checkDelsarteOffDx 14 2 2 del_14_2_2_lo2 del_14_2_2_hi2 del_14_2_2_lo1 del_14_2_2_hi1 del_14_2_2_coeffs 99840998501747694212 10 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_2_2_dx_11 : checkDelsarteOffDx 14 2 2 del_14_2_2_lo2 del_14_2_2_hi2 del_14_2_2_lo1 del_14_2_2_hi1 del_14_2_2_coeffs 99840998501747694212 11 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_2_2_dx_12 : checkDelsarteOffDx 14 2 2 del_14_2_2_lo2 del_14_2_2_hi2 del_14_2_2_lo1 del_14_2_2_hi1 del_14_2_2_coeffs 99840998501747694212 12 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_2_2_dx_13 : checkDelsarteOffDx 14 2 2 del_14_2_2_lo2 del_14_2_2_hi2 del_14_2_2_lo1 del_14_2_2_hi1 del_14_2_2_coeffs 99840998501747694212 13 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_2_2_dx_14 : checkDelsarteOffDx 14 2 2 del_14_2_2_lo2 del_14_2_2_hi2 del_14_2_2_lo1 del_14_2_2_hi1 del_14_2_2_coeffs 99840998501747694212 14 = true := by decide
set_option maxRecDepth 2000 in
lemma del_14_2_2_dx_15 : checkDelsarteOffDx 14 2 2 del_14_2_2_lo2 del_14_2_2_hi2 del_14_2_2_lo1 del_14_2_2_hi1 del_14_2_2_coeffs 99840998501747694212 15 = true := by decide
set_option maxHeartbeats 1000000 in
lemma del_14_2_2_ok : checkDelsarteCert 14 2 2 del_14_2_2_c2 del_14_2_2_s2 del_14_2_2_lo2 del_14_2_2_hi2 del_14_2_2_c1 del_14_2_2_s1 del_14_2_2_lo1 del_14_2_2_hi1 del_14_2_2_coeffs 4668690811280204030000 99840998501747694212 94 = true := by
  apply checkDelsarteCert_of_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ del_14_2_2_h1 del_14_2_2_br2 del_14_2_2_br1
  intro dx hdx; interval_cases dx
  · exact del_14_2_2_dx_0
  · exact del_14_2_2_dx_1
  · exact del_14_2_2_dx_2
  · exact del_14_2_2_dx_3
  · exact del_14_2_2_dx_4
  · exact del_14_2_2_dx_5
  · exact del_14_2_2_dx_6
  · exact del_14_2_2_dx_7
  · exact del_14_2_2_dx_8
  · exact del_14_2_2_dx_9
  · exact del_14_2_2_dx_10
  · exact del_14_2_2_dx_11
  · exact del_14_2_2_dx_12
  · exact del_14_2_2_dx_13
  · exact del_14_2_2_dx_14
  · exact del_14_2_2_dx_15
def del_15_1_2_c2 : Array (Array ℤ) := #[#[10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000],#[10000, 9325, 7390, 4457, 923, -2737, -6026, -8502, -9830, -9830, -8502, -6026, -2737, 923, 4457, 7390, 9325],#[10000, 7390, 923, -6026, -9830, -8502, -2737, 4457, 9325, 9325, 4457, -2737, -8502, -9830, -6026, 923, 7390],#[10000, 4457, -6026, -9830, -2737, 7390, 9325, 923, -8502, -8502, 923, 9325, 7390, -2737, -9830, -6026, 4457],#[10000, 923, -9830, -2737, 9325, 4457, -8502, -6026, 7390, 7390, -6026, -8502, 4457, 9325, -2737, -9830, 923],#[10000, -2737, -8502, 7390, 4457, -9830, 923, 9325, -6026, -6026, 9325, 923, -9830, 4457, 7390, -8502, -2737],#[10000, -6026, -2737, 9325, -8502, 923, 7390, -9830, 4457, 4457, -9830, 7390, 923, -8502, 9325, -2737, -6026],#[10000, -8502, 4457, 923, -6026, 9325, -9830, 7390, -2737, -2737, 7390, -9830, 9325, -6026, 923, 4457, -8502],#[10000, -9830, 9325, -8502, 7390, -6026, 4457, -2737, 923, 923, -2737, 4457, -6026, 7390, -8502, 9325, -9830]]
def del_15_1_2_s2 : Array (Array ℤ) := #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],#[0, 3612, 6737, 8952, 9957, 9618, 7980, 5264, 1837, -1837, -5264, -7980, -9618, -9957, -8952, -6737, -3612],#[0, 6737, 9957, 7980, 1837, -5264, -9618, -8952, -3612, 3612, 8952, 9618, 5264, -1837, -7980, -9957, -6737],#[0, 8952, 7980, -1837, -9618, -6737, 3612, 9957, 5264, -5264, -9957, -3612, 6737, 9618, 1837, -7980, -8952],#[0, 9957, 1837, -9618, -3612, 8952, 5264, -7980, -6737, 6737, 7980, -5264, -8952, 3612, 9618, -1837, -9957],#[0, 9618, -5264, -6737, 8952, 1837, -9957, 3612, 7980, -7980, -3612, 9957, -1837, -8952, 6737, 5264, -9618],#[0, 7980, -9618, 3612, 5264, -9957, 6737, 1837, -8952, 8952, -1837, -6737, 9957, -5264, -3612, 9618, -7980],#[0, 5264, -8952, 9957, -7980, 3612, 1837, -6737, 9618, -9618, 6737, -1837, -3612, 7980, -9957, 8952, -5264],#[0, 1837, -3612, 5264, -6737, 7980, -8952, 9618, -9957, 9957, -9618, 8952, -7980, 6737, -5264, 3612, -1837]]
def del_15_1_2_lo2 : Array (Array ℤ) := #[#[100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000],#[99993076, 93239772, 73894840, 44566302, 9217691, -27372394, -60273455, -85029506, -98300000, -98300000, -85029506, -60273455, -27372394, 9217691, 44566302, 73894840, 93239772],#[99993076, 73894840, 9217691, -60273455, -98300000, -85029506, -27372394, 44566302, 93239772, 93239772, 44566302, -27372394, -85029506, -98300000, -60273455, 9217691, 73894840],#[99993076, 44566302, -60273455, -98300000, -27372394, 73894840, 93239772, 9217691, -85029506, -85029506, 9217691, 93239772, 73894840, -27372394, -98300000, -60273455, 44566302],#[99993076, 9217691, -98300000, -27372394, 93239772, 44566302, -85029506, -60273455, 73894840, 73894840, -60273455, -85029506, 44566302, 93239772, -27372394, -98300000, 9217691],#[99993076, -27372394, -85029506, 73894840, 44566302, -98300000, 9217691, 93239772, -60273455, -60273455, 93239772, 9217691, -98300000, 44566302, 73894840, -85029506, -27372394],#[99993076, -60273455, -27372394, 93239772, -85029506, 9217691, 73894840, -98300000, 44566302, 44566302, -98300000, 73894840, 9217691, -85029506, 93239772, -27372394, -60273455],#[99993076, -85029506, 44566302, 9217691, -60273455, 93239772, -98300000, 73894840, -27372394, -27372394, 73894840, -98300000, 93239772, -60273455, 9217691, 44566302, -85029506],#[99993076, -98300000, 93239772, -85029506, 73894840, -60273455, 44566302, -27372394, 9217691, 9217691, -27372394, 44566302, -60273455, 73894840, -85029506, 93239772, -98300000]]
def del_15_1_2_hi2 : Array (Array ℤ) := #[#[100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000],#[100003469, 93254331, 73909081, 44579078, 9236444, -27357709, -60257134, -85014755, -98289920, -98289920, -85014755, -60257134, -27357709, 9236444, 44579078, 73909081, 93254331],#[100003469, 73909081, 9236444, -60257134, -98289920, -85014755, -27357709, 44579078, 93254331, 93254331, 44579078, -27357709, -85014755, -98289920, -60257134, 9236444, 73909081],#[100003469, 44579078, -60257134, -98289920, -27357709, 73909081, 93254331, 9236444, -85014755, -85014755, 9236444, 93254331, 73909081, -27357709, -98289920, -60257134, 44579078],#[100003469, 9236444, -98289920, -27357709, 93254331, 44579078, -85014755, -60257134, 73909081, 73909081, -60257134, -85014755, 44579078, 93254331, -27357709, -98289920, 9236444],#[100003469, -27357709, -85014755, 73909081, 44579078, -98289920, 9236444, 93254331, -60257134, -60257134, 93254331, 9236444, -98289920, 44579078, 73909081, -85014755, -27357709],#[100003469, -60257134, -27357709, 93254331, -85014755, 9236444, 73909081, -98289920, 44579078, 44579078, -98289920, 73909081, 9236444, -85014755, 93254331, -27357709, -60257134],#[100003469, -85014755, 44579078, 9236444, -60257134, 93254331, -98289920, 73909081, -27357709, -27357709, 73909081, -98289920, 93254331, -60257134, 9236444, 44579078, -85014755],#[100003469, -98289920, 93254331, -85014755, 73909081, -60257134, 44579078, -27357709, 9236444, 9236444, -27357709, 44579078, -60257134, 73909081, -85014755, 93254331, -98289920]]
def del_15_1_2_c1 : Array (Array ℤ) := #[#[10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000],#[10000, 9239, 7071, 3827, 0, -3827, -7071, -9239, -10000, -9239, -7071, -3827, 0, 3827, 7071, 9239],#[10000, 7071, 0, -7071, -10000, -7071, 0, 7071, 10000, 7071, 0, -7071, -10000, -7071, 0, 7071],#[10000, 3827, -7071, -9239, 0, 9239, 7071, -3827, -10000, -3827, 7071, 9239, 0, -9239, -7071, 3827],#[10000, 0, -10000, 0, 10000, 0, -10000, 0, 10000, 0, -10000, 0, 10000, 0, -10000, 0],#[10000, -3827, -7071, 9239, 0, -9239, 7071, 3827, -10000, 3827, 7071, -9239, 0, 9239, -7071, -3827],#[10000, -7071, 0, 7071, -10000, 7071, 0, -7071, 10000, -7071, 0, 7071, -10000, 7071, 0, -7071],#[10000, -9239, 7071, -3827, 0, 3827, -7071, 9239, -10000, 9239, -7071, 3827, 0, -3827, 7071, -9239],#[10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000]]
def del_15_1_2_s1 : Array (Array ℤ) := #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],#[0, 3827, 7071, 9239, 10000, 9239, 7071, 3827, 0, -3827, -7071, -9239, -10000, -9239, -7071, -3827],#[0, 7071, 10000, 7071, 0, -7071, -10000, -7071, 0, 7071, 10000, 7071, 0, -7071, -10000, -7071],#[0, 9239, 7071, -3827, -10000, -3827, 7071, 9239, 0, -9239, -7071, 3827, 10000, 3827, -7071, -9239],#[0, 10000, 0, -10000, 0, 10000, 0, -10000, 0, 10000, 0, -10000, 0, 10000, 0, -10000],#[0, 9239, -7071, -3827, 10000, -3827, -7071, 9239, 0, -9239, 7071, 3827, -10000, 3827, 7071, -9239],#[0, 7071, -10000, 7071, 0, -7071, 10000, -7071, 0, 7071, -10000, 7071, 0, -7071, 10000, -7071],#[0, 3827, -7071, 9239, -10000, 9239, -7071, 3827, 0, -3827, 7071, -9239, 10000, -9239, 7071, -3827],#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def del_15_1_2_lo1 : Array (Array ℤ) := #[#[100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000],#[99998082, 92389686, 70710000, 38268252, 0, -38270000, -70715306, -92390000, -100005050, -92390000, -70715306, -38270000, 0, 38268252, 70710000, 92389686],#[99998082, 70710000, 0, -70710000, -100000000, -70710000, 0, 70710000, 99998082, 70710000, 0, -70710000, -100000000, -70710000, 0, 70710000],#[99998082, 38268252, -70715306, -92390000, 0, 92389686, 70710000, -38270000, -100005050, -38270000, 70710000, 92389686, 0, -92390000, -70715306, 38268252],#[100000000, 0, -100000000, 0, 100000000, 0, -100000000, 0, 100000000, 0, -100000000, 0, 100000000, 0, -100000000, 0],#[99998082, -38270000, -70715306, 92389686, 0, -92390000, 70710000, 38268252, -100005050, 38268252, 70710000, -92390000, 0, 92389686, -70715306, -38270000],#[99998082, -70710000, 0, 70710000, -100000000, 70710000, 0, -70710000, 99998082, -70710000, 0, 70710000, -100000000, 70710000, 0, -70710000],#[99998082, -92390000, 70710000, -38270000, 0, 38268252, -70715306, 92389686, -100005050, 92389686, -70715306, 38268252, 0, -38270000, 70710000, -92390000],#[100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000]]
def del_15_1_2_hi1 : Array (Array ℤ) := #[#[100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000],#[100005050, 92390000, 70715306, 38270000, 0, -38268252, -70710000, -92389686, -99998082, -92389686, -70710000, -38268252, 0, 38270000, 70715306, 92390000],#[100000000, 70710000, 0, -70710000, -99998082, -70710000, 0, 70710000, 100000000, 70710000, 0, -70710000, -99998082, -70710000, 0, 70710000],#[100005050, 38270000, -70710000, -92389686, 0, 92390000, 70715306, -38268252, -99998082, -38268252, 70715306, 92390000, 0, -92389686, -70710000, 38270000],#[100000000, 0, -100000000, 0, 100000000, 0, -100000000, 0, 100000000, 0, -100000000, 0, 100000000, 0, -100000000, 0],#[100005050, -38268252, -70710000, 92390000, 0, -92389686, 70715306, 38270000, -99998082, 38270000, 70715306, -92389686, 0, 92390000, -70710000, -38268252],#[100000000, -70710000, 0, 70710000, -99998082, 70710000, 0, -70710000, 100000000, -70710000, 0, 70710000, -99998082, 70710000, 0, -70710000],#[100005050, -92389686, 70715306, -38268252, 0, 38270000, -70710000, 92390000, -99998082, 92390000, -70710000, 38270000, 0, -38268252, 70715306, -92389686],#[100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000]]
def del_15_1_2_coeffs : List (ℕ × ℕ × ℕ) := [(0,1,1394),(0,2,2687),(0,3,3551),(0,4,468),(0,5,9006),(0,7,10558),(1,0,7964),(1,1,13720),(1,3,3144),(1,4,12889),(1,5,11589),(1,6,14085),(1,8,7199),(2,1,16355),(2,2,318),(2,3,2326),(2,4,15709),(2,5,6200),(2,6,16407),(2,7,3242),(2,8,1902),(3,0,4981),(3,1,9485),(3,2,13152),(3,5,13856),(3,6,2285),(3,7,18251),(4,0,9754),(4,1,4122),(4,2,15986),(4,3,6668),(4,5,9260),(4,6,14773),(4,7,6275),(4,8,5119),(5,1,12212),(5,2,11005),(5,3,18030),(5,4,5477),(5,5,9380),(5,6,17092),(5,7,2669),(5,8,6622),(6,1,15393),(6,2,8392),(6,3,14481),(6,4,10297),(6,5,1368),(6,6,9366),(6,7,17899),(6,8,4304),(7,0,9762),(7,2,19404),(7,4,11701),(7,5,990),(7,7,21978),(7,8,4422),(8,1,9044),(8,2,3064),(8,3,18092),(8,4,6555),(8,5,4643),(8,7,852),(8,8,12892)]
set_option maxRecDepth 2000 in
lemma del_15_1_2_idx : del_15_1_2_coeffs.all (fun t => decide (t.1 < del_15_1_2_c2.size ∧ t.2.1 < del_15_1_2_c1.size)) = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_2_h1 : (decide (0 < (99491881449043178828 : ℤ)) && decide (2 * (1 + ((5821001823475479617800 : ℤ) / (99491881449043178828 : ℤ)).toNat) ≤ 118) && decide ((del_15_1_2_coeffs.map fun t => (t.2.2 : ℤ) * (del_15_1_2_hi2.getD t.1 #[]).getD 0 0 * (del_15_1_2_hi1.getD t.2.1 #[]).getD 0 0).sum ≤ (5821001823475479617800 : ℤ))) = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_2_br2 : checkBracket1D 17 del_15_1_2_c2 del_15_1_2_s2 del_15_1_2_lo2 del_15_1_2_hi2 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_2_br1 : checkBracket1D 16 del_15_1_2_c1 del_15_1_2_s1 del_15_1_2_lo1 del_15_1_2_hi1 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_2_dx_0 : checkDelsarteOffDx 15 1 2 del_15_1_2_lo2 del_15_1_2_hi2 del_15_1_2_lo1 del_15_1_2_hi1 del_15_1_2_coeffs 99491881449043178828 0 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_2_dx_1 : checkDelsarteOffDx 15 1 2 del_15_1_2_lo2 del_15_1_2_hi2 del_15_1_2_lo1 del_15_1_2_hi1 del_15_1_2_coeffs 99491881449043178828 1 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_2_dx_2 : checkDelsarteOffDx 15 1 2 del_15_1_2_lo2 del_15_1_2_hi2 del_15_1_2_lo1 del_15_1_2_hi1 del_15_1_2_coeffs 99491881449043178828 2 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_2_dx_3 : checkDelsarteOffDx 15 1 2 del_15_1_2_lo2 del_15_1_2_hi2 del_15_1_2_lo1 del_15_1_2_hi1 del_15_1_2_coeffs 99491881449043178828 3 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_2_dx_4 : checkDelsarteOffDx 15 1 2 del_15_1_2_lo2 del_15_1_2_hi2 del_15_1_2_lo1 del_15_1_2_hi1 del_15_1_2_coeffs 99491881449043178828 4 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_2_dx_5 : checkDelsarteOffDx 15 1 2 del_15_1_2_lo2 del_15_1_2_hi2 del_15_1_2_lo1 del_15_1_2_hi1 del_15_1_2_coeffs 99491881449043178828 5 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_2_dx_6 : checkDelsarteOffDx 15 1 2 del_15_1_2_lo2 del_15_1_2_hi2 del_15_1_2_lo1 del_15_1_2_hi1 del_15_1_2_coeffs 99491881449043178828 6 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_2_dx_7 : checkDelsarteOffDx 15 1 2 del_15_1_2_lo2 del_15_1_2_hi2 del_15_1_2_lo1 del_15_1_2_hi1 del_15_1_2_coeffs 99491881449043178828 7 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_2_dx_8 : checkDelsarteOffDx 15 1 2 del_15_1_2_lo2 del_15_1_2_hi2 del_15_1_2_lo1 del_15_1_2_hi1 del_15_1_2_coeffs 99491881449043178828 8 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_2_dx_9 : checkDelsarteOffDx 15 1 2 del_15_1_2_lo2 del_15_1_2_hi2 del_15_1_2_lo1 del_15_1_2_hi1 del_15_1_2_coeffs 99491881449043178828 9 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_2_dx_10 : checkDelsarteOffDx 15 1 2 del_15_1_2_lo2 del_15_1_2_hi2 del_15_1_2_lo1 del_15_1_2_hi1 del_15_1_2_coeffs 99491881449043178828 10 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_2_dx_11 : checkDelsarteOffDx 15 1 2 del_15_1_2_lo2 del_15_1_2_hi2 del_15_1_2_lo1 del_15_1_2_hi1 del_15_1_2_coeffs 99491881449043178828 11 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_2_dx_12 : checkDelsarteOffDx 15 1 2 del_15_1_2_lo2 del_15_1_2_hi2 del_15_1_2_lo1 del_15_1_2_hi1 del_15_1_2_coeffs 99491881449043178828 12 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_2_dx_13 : checkDelsarteOffDx 15 1 2 del_15_1_2_lo2 del_15_1_2_hi2 del_15_1_2_lo1 del_15_1_2_hi1 del_15_1_2_coeffs 99491881449043178828 13 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_2_dx_14 : checkDelsarteOffDx 15 1 2 del_15_1_2_lo2 del_15_1_2_hi2 del_15_1_2_lo1 del_15_1_2_hi1 del_15_1_2_coeffs 99491881449043178828 14 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_2_dx_15 : checkDelsarteOffDx 15 1 2 del_15_1_2_lo2 del_15_1_2_hi2 del_15_1_2_lo1 del_15_1_2_hi1 del_15_1_2_coeffs 99491881449043178828 15 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_2_dx_16 : checkDelsarteOffDx 15 1 2 del_15_1_2_lo2 del_15_1_2_hi2 del_15_1_2_lo1 del_15_1_2_hi1 del_15_1_2_coeffs 99491881449043178828 16 = true := by decide
set_option maxHeartbeats 1000000 in
lemma del_15_1_2_ok : checkDelsarteCert 15 1 2 del_15_1_2_c2 del_15_1_2_s2 del_15_1_2_lo2 del_15_1_2_hi2 del_15_1_2_c1 del_15_1_2_s1 del_15_1_2_lo1 del_15_1_2_hi1 del_15_1_2_coeffs 5821001823475479617800 99491881449043178828 118 = true := by
  apply checkDelsarteCert_of_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ del_15_1_2_h1 del_15_1_2_br2 del_15_1_2_br1
  intro dx hdx; interval_cases dx
  · exact del_15_1_2_dx_0
  · exact del_15_1_2_dx_1
  · exact del_15_1_2_dx_2
  · exact del_15_1_2_dx_3
  · exact del_15_1_2_dx_4
  · exact del_15_1_2_dx_5
  · exact del_15_1_2_dx_6
  · exact del_15_1_2_dx_7
  · exact del_15_1_2_dx_8
  · exact del_15_1_2_dx_9
  · exact del_15_1_2_dx_10
  · exact del_15_1_2_dx_11
  · exact del_15_1_2_dx_12
  · exact del_15_1_2_dx_13
  · exact del_15_1_2_dx_14
  · exact del_15_1_2_dx_15
  · exact del_15_1_2_dx_16
def del_15_1_3_c2 : Array (Array ℤ) := #[#[10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000],#[10000, 9397, 7660, 5000, 1736, -1736, -5000, -7660, -9397, -10000, -9397, -7660, -5000, -1736, 1736, 5000, 7660, 9397],#[10000, 7660, 1736, -5000, -9397, -9397, -5000, 1736, 7660, 10000, 7660, 1736, -5000, -9397, -9397, -5000, 1736, 7660],#[10000, 5000, -5000, -10000, -5000, 5000, 10000, 5000, -5000, -10000, -5000, 5000, 10000, 5000, -5000, -10000, -5000, 5000],#[10000, 1736, -9397, -5000, 7660, 7660, -5000, -9397, 1736, 10000, 1736, -9397, -5000, 7660, 7660, -5000, -9397, 1736],#[10000, -1736, -9397, 5000, 7660, -7660, -5000, 9397, 1736, -10000, 1736, 9397, -5000, -7660, 7660, 5000, -9397, -1736],#[10000, -5000, -5000, 10000, -5000, -5000, 10000, -5000, -5000, 10000, -5000, -5000, 10000, -5000, -5000, 10000, -5000, -5000],#[10000, -7660, 1736, 5000, -9397, 9397, -5000, -1736, 7660, -10000, 7660, -1736, -5000, 9397, -9397, 5000, 1736, -7660],#[10000, -9397, 7660, -5000, 1736, 1736, -5000, 7660, -9397, 10000, -9397, 7660, -5000, 1736, 1736, -5000, 7660, -9397],#[10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000]]
def del_15_1_3_s2 : Array (Array ℤ) := #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],#[0, 3420, 6428, 8660, 9848, 9848, 8660, 6428, 3420, 0, -3420, -6428, -8660, -9848, -9848, -8660, -6428, -3420],#[0, 6428, 9848, 8660, 3420, -3420, -8660, -9848, -6428, 0, 6428, 9848, 8660, 3420, -3420, -8660, -9848, -6428],#[0, 8660, 8660, 0, -8660, -8660, 0, 8660, 8660, 0, -8660, -8660, 0, 8660, 8660, 0, -8660, -8660],#[0, 9848, 3420, -8660, -6428, 6428, 8660, -3420, -9848, 0, 9848, 3420, -8660, -6428, 6428, 8660, -3420, -9848],#[0, 9848, -3420, -8660, 6428, 6428, -8660, -3420, 9848, 0, -9848, 3420, 8660, -6428, -6428, 8660, 3420, -9848],#[0, 8660, -8660, 0, 8660, -8660, 0, 8660, -8660, 0, 8660, -8660, 0, 8660, -8660, 0, 8660, -8660],#[0, 6428, -9848, 8660, -3420, -3420, 8660, -9848, 6428, 0, -6428, 9848, -8660, 3420, 3420, -8660, 9848, -6428],#[0, 3420, -6428, 8660, -9848, 9848, -8660, 6428, -3420, 0, 3420, -6428, 8660, -9848, 9848, -8660, 6428, -3420],#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def del_15_1_3_lo2 : Array (Array ℤ) := #[#[100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000],#[99994784, 93963680, 76600000, 49993352, 17356416, -17367800, -50005184, -76607209, -93970000, -100000009, -93970000, -76607209, -50005184, -17367800, 17356416, 49993352, 76600000, 93963680],#[99994784, 76600000, 17356416, -50005184, -93970000, -93970000, -50005184, 17356416, 76600000, 99994784, 76600000, 17356416, -50005184, -93970000, -93970000, -50005184, 17356416, 76600000],#[99995600, 49995600, -50000000, -100000000, -50000000, 49995600, 99995600, 49995600, -50000000, -100000000, -50000000, 49995600, 99995600, 49995600, -50000000, -100000000, -50000000, 49995600],#[99994784, 17356416, -93970000, -50005184, 76600000, 76600000, -50005184, -93970000, 17356416, 99994784, 17356416, -93970000, -50005184, 76600000, 76600000, -50005184, -93970000, 17356416],#[99994784, -17367800, -93970000, 49993352, 76600000, -76607209, -50005184, 93963680, 17356416, -100000009, 17356416, 93963680, -50005184, -76607209, 76600000, 49993352, -93970000, -17367800],#[99995600, -50000000, -50000000, 99995600, -50000000, -50000000, 99995600, -50000000, -50000000, 99995600, -50000000, -50000000, 99995600, -50000000, -50000000, 99995600, -50000000, -50000000],#[99994784, -76607209, 17356416, 49993352, -93970000, 93963680, -50005184, -17367800, 76600000, -100000009, 76600000, -17367800, -50005184, 93963680, -93970000, 49993352, 17356416, -76607209],#[99994784, -93970000, 76600000, -50005184, 17356416, 17356416, -50005184, 76600000, -93970000, 99994784, -93970000, 76600000, -50005184, 17356416, 17356416, -50005184, 76600000, -93970000],#[100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000]]
def del_15_1_3_hi2 : Array (Array ℤ) := #[#[100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000],#[100000009, 93970000, 76607209, 50005184, 17367800, -17356416, -49993352, -76600000, -93963680, -99994784, -93963680, -76600000, -49993352, -17356416, 17367800, 50005184, 76607209, 93970000],#[100000009, 76607209, 17367800, -49993352, -93963680, -93963680, -49993352, 17367800, 76607209, 100000009, 76607209, 17367800, -49993352, -93963680, -93963680, -49993352, 17367800, 76607209],#[100000000, 50000000, -49995600, -99995600, -49995600, 50000000, 100000000, 50000000, -49995600, -99995600, -49995600, 50000000, 100000000, 50000000, -49995600, -99995600, -49995600, 50000000],#[100000009, 17367800, -93963680, -49993352, 76607209, 76607209, -49993352, -93963680, 17367800, 100000009, 17367800, -93963680, -49993352, 76607209, 76607209, -49993352, -93963680, 17367800],#[100000009, -17356416, -93963680, 50005184, 76607209, -76600000, -49993352, 93970000, 17367800, -99994784, 17367800, 93970000, -49993352, -76600000, 76607209, 50005184, -93963680, -17356416],#[100000000, -49995600, -49995600, 100000000, -49995600, -49995600, 100000000, -49995600, -49995600, 100000000, -49995600, -49995600, 100000000, -49995600, -49995600, 100000000, -49995600, -49995600],#[100000009, -76600000, 17367800, 50005184, -93963680, 93970000, -49993352, -17356416, 76607209, -99994784, 76607209, -17356416, -49993352, 93970000, -93963680, 50005184, 17367800, -76600000],#[100000009, -93963680, 76607209, -49993352, 17367800, 17367800, -49993352, 76607209, -93963680, 100000009, -93963680, 76607209, -49993352, 17367800, 17367800, -49993352, 76607209, -93963680],#[100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000]]
def del_15_1_3_c1 : Array (Array ℤ) := #[#[10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000],#[10000, 9239, 7071, 3827, 0, -3827, -7071, -9239, -10000, -9239, -7071, -3827, 0, 3827, 7071, 9239],#[10000, 7071, 0, -7071, -10000, -7071, 0, 7071, 10000, 7071, 0, -7071, -10000, -7071, 0, 7071],#[10000, 3827, -7071, -9239, 0, 9239, 7071, -3827, -10000, -3827, 7071, 9239, 0, -9239, -7071, 3827],#[10000, 0, -10000, 0, 10000, 0, -10000, 0, 10000, 0, -10000, 0, 10000, 0, -10000, 0],#[10000, -3827, -7071, 9239, 0, -9239, 7071, 3827, -10000, 3827, 7071, -9239, 0, 9239, -7071, -3827],#[10000, -7071, 0, 7071, -10000, 7071, 0, -7071, 10000, -7071, 0, 7071, -10000, 7071, 0, -7071],#[10000, -9239, 7071, -3827, 0, 3827, -7071, 9239, -10000, 9239, -7071, 3827, 0, -3827, 7071, -9239],#[10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000]]
def del_15_1_3_s1 : Array (Array ℤ) := #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],#[0, 3827, 7071, 9239, 10000, 9239, 7071, 3827, 0, -3827, -7071, -9239, -10000, -9239, -7071, -3827],#[0, 7071, 10000, 7071, 0, -7071, -10000, -7071, 0, 7071, 10000, 7071, 0, -7071, -10000, -7071],#[0, 9239, 7071, -3827, -10000, -3827, 7071, 9239, 0, -9239, -7071, 3827, 10000, 3827, -7071, -9239],#[0, 10000, 0, -10000, 0, 10000, 0, -10000, 0, 10000, 0, -10000, 0, 10000, 0, -10000],#[0, 9239, -7071, -3827, 10000, -3827, -7071, 9239, 0, -9239, 7071, 3827, -10000, 3827, 7071, -9239],#[0, 7071, -10000, 7071, 0, -7071, 10000, -7071, 0, 7071, -10000, 7071, 0, -7071, 10000, -7071],#[0, 3827, -7071, 9239, -10000, 9239, -7071, 3827, 0, -3827, 7071, -9239, 10000, -9239, 7071, -3827],#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def del_15_1_3_lo1 : Array (Array ℤ) := #[#[100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000],#[99998082, 92389686, 70710000, 38268252, 0, -38270000, -70715306, -92390000, -100005050, -92390000, -70715306, -38270000, 0, 38268252, 70710000, 92389686],#[99998082, 70710000, 0, -70710000, -100000000, -70710000, 0, 70710000, 99998082, 70710000, 0, -70710000, -100000000, -70710000, 0, 70710000],#[99998082, 38268252, -70715306, -92390000, 0, 92389686, 70710000, -38270000, -100005050, -38270000, 70710000, 92389686, 0, -92390000, -70715306, 38268252],#[100000000, 0, -100000000, 0, 100000000, 0, -100000000, 0, 100000000, 0, -100000000, 0, 100000000, 0, -100000000, 0],#[99998082, -38270000, -70715306, 92389686, 0, -92390000, 70710000, 38268252, -100005050, 38268252, 70710000, -92390000, 0, 92389686, -70715306, -38270000],#[99998082, -70710000, 0, 70710000, -100000000, 70710000, 0, -70710000, 99998082, -70710000, 0, 70710000, -100000000, 70710000, 0, -70710000],#[99998082, -92390000, 70710000, -38270000, 0, 38268252, -70715306, 92389686, -100005050, 92389686, -70715306, 38268252, 0, -38270000, 70710000, -92390000],#[100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000]]
def del_15_1_3_hi1 : Array (Array ℤ) := #[#[100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000],#[100005050, 92390000, 70715306, 38270000, 0, -38268252, -70710000, -92389686, -99998082, -92389686, -70710000, -38268252, 0, 38270000, 70715306, 92390000],#[100000000, 70710000, 0, -70710000, -99998082, -70710000, 0, 70710000, 100000000, 70710000, 0, -70710000, -99998082, -70710000, 0, 70710000],#[100005050, 38270000, -70710000, -92389686, 0, 92390000, 70715306, -38268252, -99998082, -38268252, 70715306, 92390000, 0, -92389686, -70710000, 38270000],#[100000000, 0, -100000000, 0, 100000000, 0, -100000000, 0, 100000000, 0, -100000000, 0, 100000000, 0, -100000000, 0],#[100005050, -38268252, -70710000, 92390000, 0, -92389686, 70715306, 38270000, -99998082, 38270000, 70715306, -92389686, 0, 92390000, -70710000, -38268252],#[100000000, -70710000, 0, 70710000, -99998082, 70710000, 0, -70710000, 100000000, -70710000, 0, 70710000, -99998082, 70710000, 0, -70710000],#[100005050, -92389686, 70715306, -38268252, 0, 38270000, -70710000, 92390000, -99998082, 92390000, -70710000, 38270000, 0, -38268252, 70715306, -92389686],#[100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000]]
def del_15_1_3_coeffs : List (ℕ × ℕ × ℕ) := [(0,1,9155),(0,3,1842),(0,4,5231),(0,5,2212),(1,0,3670),(1,1,4129),(1,3,11925),(1,4,12642),(1,6,3882),(1,7,13595),(1,8,7433),(2,4,6188),(2,5,16552),(2,6,10698),(2,7,13361),(2,8,11006),(3,0,7794),(3,1,18431),(3,2,16481),(3,5,7055),(3,6,6545),(3,7,1290),(4,1,16167),(4,2,25797),(4,3,12393),(4,5,948),(4,6,1125),(4,8,563),(5,0,563),(5,2,1125),(5,3,948),(5,5,12393),(5,6,25797),(5,7,16167),(6,1,1290),(6,2,6545),(6,3,7055),(6,6,16481),(6,7,18431),(6,8,7794),(7,0,11006),(7,1,13361),(7,2,10698),(7,3,16552),(7,4,6188),(8,0,7433),(8,1,13595),(8,2,3882),(8,4,12642),(8,5,11925),(8,7,4129),(8,8,3670),(9,3,2212),(9,4,5231),(9,5,1842),(9,7,9155),(9,8,10000)]
set_option maxRecDepth 2000 in
lemma del_15_1_3_idx : del_15_1_3_coeffs.all (fun t => decide (t.1 < del_15_1_3_c2.size ∧ t.2.1 < del_15_1_3_c1.size)) = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_3_h1 : (decide (0 < (99703769592013508608 : ℤ)) && decide (2 * (1 + ((5062330655291296463000 : ℤ) / (99703769592013508608 : ℤ)).toNat) ≤ 102) && decide ((del_15_1_3_coeffs.map fun t => (t.2.2 : ℤ) * (del_15_1_3_hi2.getD t.1 #[]).getD 0 0 * (del_15_1_3_hi1.getD t.2.1 #[]).getD 0 0).sum ≤ (5062330655291296463000 : ℤ))) = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_3_br2 : checkBracket1D 18 del_15_1_3_c2 del_15_1_3_s2 del_15_1_3_lo2 del_15_1_3_hi2 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_3_br1 : checkBracket1D 16 del_15_1_3_c1 del_15_1_3_s1 del_15_1_3_lo1 del_15_1_3_hi1 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_3_dx_0 : checkDelsarteOffDx 15 1 3 del_15_1_3_lo2 del_15_1_3_hi2 del_15_1_3_lo1 del_15_1_3_hi1 del_15_1_3_coeffs 99703769592013508608 0 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_3_dx_1 : checkDelsarteOffDx 15 1 3 del_15_1_3_lo2 del_15_1_3_hi2 del_15_1_3_lo1 del_15_1_3_hi1 del_15_1_3_coeffs 99703769592013508608 1 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_3_dx_2 : checkDelsarteOffDx 15 1 3 del_15_1_3_lo2 del_15_1_3_hi2 del_15_1_3_lo1 del_15_1_3_hi1 del_15_1_3_coeffs 99703769592013508608 2 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_3_dx_3 : checkDelsarteOffDx 15 1 3 del_15_1_3_lo2 del_15_1_3_hi2 del_15_1_3_lo1 del_15_1_3_hi1 del_15_1_3_coeffs 99703769592013508608 3 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_3_dx_4 : checkDelsarteOffDx 15 1 3 del_15_1_3_lo2 del_15_1_3_hi2 del_15_1_3_lo1 del_15_1_3_hi1 del_15_1_3_coeffs 99703769592013508608 4 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_3_dx_5 : checkDelsarteOffDx 15 1 3 del_15_1_3_lo2 del_15_1_3_hi2 del_15_1_3_lo1 del_15_1_3_hi1 del_15_1_3_coeffs 99703769592013508608 5 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_3_dx_6 : checkDelsarteOffDx 15 1 3 del_15_1_3_lo2 del_15_1_3_hi2 del_15_1_3_lo1 del_15_1_3_hi1 del_15_1_3_coeffs 99703769592013508608 6 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_3_dx_7 : checkDelsarteOffDx 15 1 3 del_15_1_3_lo2 del_15_1_3_hi2 del_15_1_3_lo1 del_15_1_3_hi1 del_15_1_3_coeffs 99703769592013508608 7 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_3_dx_8 : checkDelsarteOffDx 15 1 3 del_15_1_3_lo2 del_15_1_3_hi2 del_15_1_3_lo1 del_15_1_3_hi1 del_15_1_3_coeffs 99703769592013508608 8 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_3_dx_9 : checkDelsarteOffDx 15 1 3 del_15_1_3_lo2 del_15_1_3_hi2 del_15_1_3_lo1 del_15_1_3_hi1 del_15_1_3_coeffs 99703769592013508608 9 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_3_dx_10 : checkDelsarteOffDx 15 1 3 del_15_1_3_lo2 del_15_1_3_hi2 del_15_1_3_lo1 del_15_1_3_hi1 del_15_1_3_coeffs 99703769592013508608 10 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_3_dx_11 : checkDelsarteOffDx 15 1 3 del_15_1_3_lo2 del_15_1_3_hi2 del_15_1_3_lo1 del_15_1_3_hi1 del_15_1_3_coeffs 99703769592013508608 11 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_3_dx_12 : checkDelsarteOffDx 15 1 3 del_15_1_3_lo2 del_15_1_3_hi2 del_15_1_3_lo1 del_15_1_3_hi1 del_15_1_3_coeffs 99703769592013508608 12 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_3_dx_13 : checkDelsarteOffDx 15 1 3 del_15_1_3_lo2 del_15_1_3_hi2 del_15_1_3_lo1 del_15_1_3_hi1 del_15_1_3_coeffs 99703769592013508608 13 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_3_dx_14 : checkDelsarteOffDx 15 1 3 del_15_1_3_lo2 del_15_1_3_hi2 del_15_1_3_lo1 del_15_1_3_hi1 del_15_1_3_coeffs 99703769592013508608 14 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_3_dx_15 : checkDelsarteOffDx 15 1 3 del_15_1_3_lo2 del_15_1_3_hi2 del_15_1_3_lo1 del_15_1_3_hi1 del_15_1_3_coeffs 99703769592013508608 15 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_3_dx_16 : checkDelsarteOffDx 15 1 3 del_15_1_3_lo2 del_15_1_3_hi2 del_15_1_3_lo1 del_15_1_3_hi1 del_15_1_3_coeffs 99703769592013508608 16 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_1_3_dx_17 : checkDelsarteOffDx 15 1 3 del_15_1_3_lo2 del_15_1_3_hi2 del_15_1_3_lo1 del_15_1_3_hi1 del_15_1_3_coeffs 99703769592013508608 17 = true := by decide
set_option maxHeartbeats 1000000 in
lemma del_15_1_3_ok : checkDelsarteCert 15 1 3 del_15_1_3_c2 del_15_1_3_s2 del_15_1_3_lo2 del_15_1_3_hi2 del_15_1_3_c1 del_15_1_3_s1 del_15_1_3_lo1 del_15_1_3_hi1 del_15_1_3_coeffs 5062330655291296463000 99703769592013508608 102 = true := by
  apply checkDelsarteCert_of_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ del_15_1_3_h1 del_15_1_3_br2 del_15_1_3_br1
  intro dx hdx; interval_cases dx
  · exact del_15_1_3_dx_0
  · exact del_15_1_3_dx_1
  · exact del_15_1_3_dx_2
  · exact del_15_1_3_dx_3
  · exact del_15_1_3_dx_4
  · exact del_15_1_3_dx_5
  · exact del_15_1_3_dx_6
  · exact del_15_1_3_dx_7
  · exact del_15_1_3_dx_8
  · exact del_15_1_3_dx_9
  · exact del_15_1_3_dx_10
  · exact del_15_1_3_dx_11
  · exact del_15_1_3_dx_12
  · exact del_15_1_3_dx_13
  · exact del_15_1_3_dx_14
  · exact del_15_1_3_dx_15
  · exact del_15_1_3_dx_16
  · exact del_15_1_3_dx_17
def del_15_3_3_c2 : Array (Array ℤ) := #[#[1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000],#[1000, 940, 766, 500, 174, -174, -500, -766, -940, -1000, -940, -766, -500, -174, 174, 500, 766, 940],#[1000, 500, -500, -1000, -500, 500, 1000, 500, -500, -1000, -500, 500, 1000, 500, -500, -1000, -500, 500],#[1000, 174, -940, -500, 766, 766, -500, -940, 174, 1000, 174, -940, -500, 766, 766, -500, -940, 174],#[1000, -174, -940, 500, 766, -766, -500, 940, 174, -1000, 174, 940, -500, -766, 766, 500, -940, -174],#[1000, -500, -500, 1000, -500, -500, 1000, -500, -500, 1000, -500, -500, 1000, -500, -500, 1000, -500, -500],#[1000, -940, 766, -500, 174, 174, -500, 766, -940, 1000, -940, 766, -500, 174, 174, -500, 766, -940],#[1000, -1000, 1000, -1000, 1000, -1000, 1000, -1000, 1000, -1000, 1000, -1000, 1000, -1000, 1000, -1000, 1000, -1000]]
def del_15_3_3_s2 : Array (Array ℤ) := #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],#[0, 342, 643, 866, 985, 985, 866, 643, 342, 0, -342, -643, -866, -985, -985, -866, -643, -342],#[0, 866, 866, 0, -866, -866, 0, 866, 866, 0, -866, -866, 0, 866, 866, 0, -866, -866],#[0, 985, 342, -866, -643, 643, 866, -342, -985, 0, 985, 342, -866, -643, 643, 866, -342, -985],#[0, 985, -342, -866, 643, 643, -866, -342, 985, 0, -985, 342, 866, -643, -643, 866, 342, -985],#[0, 866, -866, 0, 866, -866, 0, 866, -866, 0, 866, -866, 0, 866, -866, 0, 866, -866],#[0, 342, -643, 866, -985, 985, -866, 643, -342, 0, 342, -643, 866, -985, 985, -866, 643, -342],#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def del_15_3_3_lo2 : Array (Array ℤ) := #[#[1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000],#[999956, 939838, 766000, 499956, 173307, -174000, -500430, -766639, -940010, -1000564, -940010, -766639, -500430, -174000, 173307, 499956, 766000, 939838],#[999956, 499956, -500000, -1000000, -500000, 499956, 999956, 499956, -500000, -1000000, -500000, 499956, 999956, 499956, -500000, -1000000, -500000, 499956],#[999956, 173307, -940010, -500430, 766000, 766000, -500430, -940010, 173307, 999956, 173307, -940010, -500430, 766000, 766000, -500430, -940010, 173307],#[999956, -174000, -940010, 499956, 766000, -766639, -500430, 939838, 173307, -1000564, 173307, 939838, -500430, -766639, 766000, 499956, -940010, -174000],#[999956, -500000, -500000, 999956, -500000, -500000, 999956, -500000, -500000, 999956, -500000, -500000, 999956, -500000, -500000, 999956, -500000, -500000],#[999956, -940010, 766000, -500430, 173307, 173307, -500430, 766000, -940010, 999956, -940010, 766000, -500430, 173307, 173307, -500430, 766000, -940010],#[1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000]]
def del_15_3_3_hi2 : Array (Array ℤ) := #[#[1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000],#[1000564, 940010, 766639, 500430, 174000, -173307, -499956, -766000, -939838, -999956, -939838, -766000, -499956, -173307, 174000, 500430, 766639, 940010],#[1000000, 500000, -499956, -999956, -499956, 500000, 1000000, 500000, -499956, -999956, -499956, 500000, 1000000, 500000, -499956, -999956, -499956, 500000],#[1000564, 174000, -939838, -499956, 766639, 766639, -499956, -939838, 174000, 1000564, 174000, -939838, -499956, 766639, 766639, -499956, -939838, 174000],#[1000564, -173307, -939838, 500430, 766639, -766000, -499956, 940010, 174000, -999956, 174000, 940010, -499956, -766000, 766639, 500430, -939838, -173307],#[1000000, -499956, -499956, 1000000, -499956, -499956, 1000000, -499956, -499956, 1000000, -499956, -499956, 1000000, -499956, -499956, 1000000, -499956, -499956],#[1000564, -939838, 766639, -499956, 174000, 174000, -499956, 766639, -939838, 1000564, -939838, 766639, -499956, 174000, 174000, -499956, 766639, -939838],#[1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000]]
def del_15_3_3_c1 : Array (Array ℤ) := #[#[1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000],#[1000, 940, 766, 500, 174, -174, -500, -766, -940, -1000, -940, -766, -500, -174, 174, 500, 766, 940],#[1000, 766, 174, -500, -940, -940, -500, 174, 766, 1000, 766, 174, -500, -940, -940, -500, 174, 766],#[1000, 500, -500, -1000, -500, 500, 1000, 500, -500, -1000, -500, 500, 1000, 500, -500, -1000, -500, 500],#[1000, -500, -500, 1000, -500, -500, 1000, -500, -500, 1000, -500, -500, 1000, -500, -500, 1000, -500, -500],#[1000, -766, 174, 500, -940, 940, -500, -174, 766, -1000, 766, -174, -500, 940, -940, 500, 174, -766],#[1000, -940, 766, -500, 174, 174, -500, 766, -940, 1000, -940, 766, -500, 174, 174, -500, 766, -940],#[1000, -1000, 1000, -1000, 1000, -1000, 1000, -1000, 1000, -1000, 1000, -1000, 1000, -1000, 1000, -1000, 1000, -1000]]
def del_15_3_3_s1 : Array (Array ℤ) := #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],#[0, 342, 643, 866, 985, 985, 866, 643, 342, 0, -342, -643, -866, -985, -985, -866, -643, -342],#[0, 643, 985, 866, 342, -342, -866, -985, -643, 0, 643, 985, 866, 342, -342, -866, -985, -643],#[0, 866, 866, 0, -866, -866, 0, 866, 866, 0, -866, -866, 0, 866, 866, 0, -866, -866],#[0, 866, -866, 0, 866, -866, 0, 866, -866, 0, 866, -866, 0, 866, -866, 0, 866, -866],#[0, 643, -985, 866, -342, -342, 866, -985, 643, 0, -643, 985, -866, 342, 342, -866, 985, -643],#[0, 342, -643, 866, -985, 985, -866, 643, -342, 0, 342, -643, 866, -985, 985, -866, 643, -342],#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def del_15_3_3_lo1 : Array (Array ℤ) := #[#[1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000],#[999956, 939838, 766000, 499956, 173307, -174000, -500430, -766639, -940010, -1000564, -940010, -766639, -500430, -174000, 173307, 499956, 766000, 939838],#[999956, 766000, 173307, -500430, -940010, -940010, -500430, 173307, 766000, 999956, 766000, 173307, -500430, -940010, -940010, -500430, 173307, 766000],#[999956, 499956, -500000, -1000000, -500000, 499956, 999956, 499956, -500000, -1000000, -500000, 499956, 999956, 499956, -500000, -1000000, -500000, 499956],#[999956, -500000, -500000, 999956, -500000, -500000, 999956, -500000, -500000, 999956, -500000, -500000, 999956, -500000, -500000, 999956, -500000, -500000],#[999956, -766639, 173307, 499956, -940010, 939838, -500430, -174000, 766000, -1000564, 766000, -174000, -500430, 939838, -940010, 499956, 173307, -766639],#[999956, -940010, 766000, -500430, 173307, 173307, -500430, 766000, -940010, 999956, -940010, 766000, -500430, 173307, 173307, -500430, 766000, -940010],#[1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000]]
def del_15_3_3_hi1 : Array (Array ℤ) := #[#[1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000],#[1000564, 940010, 766639, 500430, 174000, -173307, -499956, -766000, -939838, -999956, -939838, -766000, -499956, -173307, 174000, 500430, 766639, 940010],#[1000564, 766639, 174000, -499956, -939838, -939838, -499956, 174000, 766639, 1000564, 766639, 174000, -499956, -939838, -939838, -499956, 174000, 766639],#[1000000, 500000, -499956, -999956, -499956, 500000, 1000000, 500000, -499956, -999956, -499956, 500000, 1000000, 500000, -499956, -999956, -499956, 500000],#[1000000, -499956, -499956, 1000000, -499956, -499956, 1000000, -499956, -499956, 1000000, -499956, -499956, 1000000, -499956, -499956, 1000000, -499956, -499956],#[1000564, -766000, 174000, 500430, -939838, 940010, -499956, -173307, 766639, -999956, 766639, -173307, -499956, 940010, -939838, 500430, 174000, -766000],#[1000564, -939838, 766639, -499956, 174000, 174000, -499956, 766639, -939838, 1000564, -939838, 766639, -499956, 174000, 174000, -499956, 766639, -939838],#[1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000]]
def del_15_3_3_coeffs : List (ℕ × ℕ × ℕ) := [(0,7,4282),(1,1,15407),(2,1,3537),(2,4,5718),(2,5,16463),(2,6,20000),(3,1,16659),(3,2,15833),(3,3,4099),(3,4,20000),(3,5,23341),(3,6,8760),(3,7,15901),(4,0,15901),(4,1,8760),(4,2,23341),(4,3,20000),(4,4,4099),(4,5,15833),(4,6,16659),(5,1,20000),(5,2,16463),(5,3,5718),(5,6,3537),(6,6,15407),(7,0,4282),(7,7,10000)]
set_option maxRecDepth 2000 in
lemma del_15_3_3_idx : del_15_3_3_coeffs.all (fun t => decide (t.1 < del_15_3_3_c2.size ∧ t.2.1 < del_15_3_3_c1.size)) = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_3_3_h1 : (decide (0 < (9850731302365712 : ℤ)) && decide (2 * (1 + ((350270770895360000 : ℤ) / (9850731302365712 : ℤ)).toNat) ≤ 72) && decide ((del_15_3_3_coeffs.map fun t => (t.2.2 : ℤ) * (del_15_3_3_hi2.getD t.1 #[]).getD 0 0 * (del_15_3_3_hi1.getD t.2.1 #[]).getD 0 0).sum ≤ (350270770895360000 : ℤ))) = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_3_3_br2 : checkBracket1D 18 del_15_3_3_c2 del_15_3_3_s2 del_15_3_3_lo2 del_15_3_3_hi2 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_3_3_br1 : checkBracket1D 18 del_15_3_3_c1 del_15_3_3_s1 del_15_3_3_lo1 del_15_3_3_hi1 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_3_3_dx_0 : checkDelsarteOffDx 15 3 3 del_15_3_3_lo2 del_15_3_3_hi2 del_15_3_3_lo1 del_15_3_3_hi1 del_15_3_3_coeffs 9850731302365712 0 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_3_3_dx_1 : checkDelsarteOffDx 15 3 3 del_15_3_3_lo2 del_15_3_3_hi2 del_15_3_3_lo1 del_15_3_3_hi1 del_15_3_3_coeffs 9850731302365712 1 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_3_3_dx_2 : checkDelsarteOffDx 15 3 3 del_15_3_3_lo2 del_15_3_3_hi2 del_15_3_3_lo1 del_15_3_3_hi1 del_15_3_3_coeffs 9850731302365712 2 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_3_3_dx_3 : checkDelsarteOffDx 15 3 3 del_15_3_3_lo2 del_15_3_3_hi2 del_15_3_3_lo1 del_15_3_3_hi1 del_15_3_3_coeffs 9850731302365712 3 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_3_3_dx_4 : checkDelsarteOffDx 15 3 3 del_15_3_3_lo2 del_15_3_3_hi2 del_15_3_3_lo1 del_15_3_3_hi1 del_15_3_3_coeffs 9850731302365712 4 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_3_3_dx_5 : checkDelsarteOffDx 15 3 3 del_15_3_3_lo2 del_15_3_3_hi2 del_15_3_3_lo1 del_15_3_3_hi1 del_15_3_3_coeffs 9850731302365712 5 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_3_3_dx_6 : checkDelsarteOffDx 15 3 3 del_15_3_3_lo2 del_15_3_3_hi2 del_15_3_3_lo1 del_15_3_3_hi1 del_15_3_3_coeffs 9850731302365712 6 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_3_3_dx_7 : checkDelsarteOffDx 15 3 3 del_15_3_3_lo2 del_15_3_3_hi2 del_15_3_3_lo1 del_15_3_3_hi1 del_15_3_3_coeffs 9850731302365712 7 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_3_3_dx_8 : checkDelsarteOffDx 15 3 3 del_15_3_3_lo2 del_15_3_3_hi2 del_15_3_3_lo1 del_15_3_3_hi1 del_15_3_3_coeffs 9850731302365712 8 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_3_3_dx_9 : checkDelsarteOffDx 15 3 3 del_15_3_3_lo2 del_15_3_3_hi2 del_15_3_3_lo1 del_15_3_3_hi1 del_15_3_3_coeffs 9850731302365712 9 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_3_3_dx_10 : checkDelsarteOffDx 15 3 3 del_15_3_3_lo2 del_15_3_3_hi2 del_15_3_3_lo1 del_15_3_3_hi1 del_15_3_3_coeffs 9850731302365712 10 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_3_3_dx_11 : checkDelsarteOffDx 15 3 3 del_15_3_3_lo2 del_15_3_3_hi2 del_15_3_3_lo1 del_15_3_3_hi1 del_15_3_3_coeffs 9850731302365712 11 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_3_3_dx_12 : checkDelsarteOffDx 15 3 3 del_15_3_3_lo2 del_15_3_3_hi2 del_15_3_3_lo1 del_15_3_3_hi1 del_15_3_3_coeffs 9850731302365712 12 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_3_3_dx_13 : checkDelsarteOffDx 15 3 3 del_15_3_3_lo2 del_15_3_3_hi2 del_15_3_3_lo1 del_15_3_3_hi1 del_15_3_3_coeffs 9850731302365712 13 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_3_3_dx_14 : checkDelsarteOffDx 15 3 3 del_15_3_3_lo2 del_15_3_3_hi2 del_15_3_3_lo1 del_15_3_3_hi1 del_15_3_3_coeffs 9850731302365712 14 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_3_3_dx_15 : checkDelsarteOffDx 15 3 3 del_15_3_3_lo2 del_15_3_3_hi2 del_15_3_3_lo1 del_15_3_3_hi1 del_15_3_3_coeffs 9850731302365712 15 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_3_3_dx_16 : checkDelsarteOffDx 15 3 3 del_15_3_3_lo2 del_15_3_3_hi2 del_15_3_3_lo1 del_15_3_3_hi1 del_15_3_3_coeffs 9850731302365712 16 = true := by decide
set_option maxRecDepth 2000 in
lemma del_15_3_3_dx_17 : checkDelsarteOffDx 15 3 3 del_15_3_3_lo2 del_15_3_3_hi2 del_15_3_3_lo1 del_15_3_3_hi1 del_15_3_3_coeffs 9850731302365712 17 = true := by decide
set_option maxHeartbeats 1000000 in
lemma del_15_3_3_ok : checkDelsarteCert 15 3 3 del_15_3_3_c2 del_15_3_3_s2 del_15_3_3_lo2 del_15_3_3_hi2 del_15_3_3_c1 del_15_3_3_s1 del_15_3_3_lo1 del_15_3_3_hi1 del_15_3_3_coeffs 350270770895360000 9850731302365712 72 = true := by
  apply checkDelsarteCert_of_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ del_15_3_3_h1 del_15_3_3_br2 del_15_3_3_br1
  intro dx hdx; interval_cases dx
  · exact del_15_3_3_dx_0
  · exact del_15_3_3_dx_1
  · exact del_15_3_3_dx_2
  · exact del_15_3_3_dx_3
  · exact del_15_3_3_dx_4
  · exact del_15_3_3_dx_5
  · exact del_15_3_3_dx_6
  · exact del_15_3_3_dx_7
  · exact del_15_3_3_dx_8
  · exact del_15_3_3_dx_9
  · exact del_15_3_3_dx_10
  · exact del_15_3_3_dx_11
  · exact del_15_3_3_dx_12
  · exact del_15_3_3_dx_13
  · exact del_15_3_3_dx_14
  · exact del_15_3_3_dx_15
  · exact del_15_3_3_dx_16
  · exact del_15_3_3_dx_17
def del_16_1_2_c2 : Array (Array ℤ) := #[#[10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000],#[10000, 9397, 7660, 5000, 1736, -1736, -5000, -7660, -9397, -10000, -9397, -7660, -5000, -1736, 1736, 5000, 7660, 9397],#[10000, 7660, 1736, -5000, -9397, -9397, -5000, 1736, 7660, 10000, 7660, 1736, -5000, -9397, -9397, -5000, 1736, 7660],#[10000, 5000, -5000, -10000, -5000, 5000, 10000, 5000, -5000, -10000, -5000, 5000, 10000, 5000, -5000, -10000, -5000, 5000],#[10000, 1736, -9397, -5000, 7660, 7660, -5000, -9397, 1736, 10000, 1736, -9397, -5000, 7660, 7660, -5000, -9397, 1736],#[10000, -1736, -9397, 5000, 7660, -7660, -5000, 9397, 1736, -10000, 1736, 9397, -5000, -7660, 7660, 5000, -9397, -1736],#[10000, -5000, -5000, 10000, -5000, -5000, 10000, -5000, -5000, 10000, -5000, -5000, 10000, -5000, -5000, 10000, -5000, -5000],#[10000, -7660, 1736, 5000, -9397, 9397, -5000, -1736, 7660, -10000, 7660, -1736, -5000, 9397, -9397, 5000, 1736, -7660],#[10000, -9397, 7660, -5000, 1736, 1736, -5000, 7660, -9397, 10000, -9397, 7660, -5000, 1736, 1736, -5000, 7660, -9397],#[10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000]]
def del_16_1_2_s2 : Array (Array ℤ) := #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],#[0, 3420, 6428, 8660, 9848, 9848, 8660, 6428, 3420, 0, -3420, -6428, -8660, -9848, -9848, -8660, -6428, -3420],#[0, 6428, 9848, 8660, 3420, -3420, -8660, -9848, -6428, 0, 6428, 9848, 8660, 3420, -3420, -8660, -9848, -6428],#[0, 8660, 8660, 0, -8660, -8660, 0, 8660, 8660, 0, -8660, -8660, 0, 8660, 8660, 0, -8660, -8660],#[0, 9848, 3420, -8660, -6428, 6428, 8660, -3420, -9848, 0, 9848, 3420, -8660, -6428, 6428, 8660, -3420, -9848],#[0, 9848, -3420, -8660, 6428, 6428, -8660, -3420, 9848, 0, -9848, 3420, 8660, -6428, -6428, 8660, 3420, -9848],#[0, 8660, -8660, 0, 8660, -8660, 0, 8660, -8660, 0, 8660, -8660, 0, 8660, -8660, 0, 8660, -8660],#[0, 6428, -9848, 8660, -3420, -3420, 8660, -9848, 6428, 0, -6428, 9848, -8660, 3420, 3420, -8660, 9848, -6428],#[0, 3420, -6428, 8660, -9848, 9848, -8660, 6428, -3420, 0, 3420, -6428, 8660, -9848, 9848, -8660, 6428, -3420],#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def del_16_1_2_lo2 : Array (Array ℤ) := #[#[100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000],#[99994784, 93963680, 76600000, 49993352, 17356416, -17367800, -50005184, -76607209, -93970000, -100000009, -93970000, -76607209, -50005184, -17367800, 17356416, 49993352, 76600000, 93963680],#[99994784, 76600000, 17356416, -50005184, -93970000, -93970000, -50005184, 17356416, 76600000, 99994784, 76600000, 17356416, -50005184, -93970000, -93970000, -50005184, 17356416, 76600000],#[99995600, 49995600, -50000000, -100000000, -50000000, 49995600, 99995600, 49995600, -50000000, -100000000, -50000000, 49995600, 99995600, 49995600, -50000000, -100000000, -50000000, 49995600],#[99994784, 17356416, -93970000, -50005184, 76600000, 76600000, -50005184, -93970000, 17356416, 99994784, 17356416, -93970000, -50005184, 76600000, 76600000, -50005184, -93970000, 17356416],#[99994784, -17367800, -93970000, 49993352, 76600000, -76607209, -50005184, 93963680, 17356416, -100000009, 17356416, 93963680, -50005184, -76607209, 76600000, 49993352, -93970000, -17367800],#[99995600, -50000000, -50000000, 99995600, -50000000, -50000000, 99995600, -50000000, -50000000, 99995600, -50000000, -50000000, 99995600, -50000000, -50000000, 99995600, -50000000, -50000000],#[99994784, -76607209, 17356416, 49993352, -93970000, 93963680, -50005184, -17367800, 76600000, -100000009, 76600000, -17367800, -50005184, 93963680, -93970000, 49993352, 17356416, -76607209],#[99994784, -93970000, 76600000, -50005184, 17356416, 17356416, -50005184, 76600000, -93970000, 99994784, -93970000, 76600000, -50005184, 17356416, 17356416, -50005184, 76600000, -93970000],#[100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000]]
def del_16_1_2_hi2 : Array (Array ℤ) := #[#[100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000],#[100000009, 93970000, 76607209, 50005184, 17367800, -17356416, -49993352, -76600000, -93963680, -99994784, -93963680, -76600000, -49993352, -17356416, 17367800, 50005184, 76607209, 93970000],#[100000009, 76607209, 17367800, -49993352, -93963680, -93963680, -49993352, 17367800, 76607209, 100000009, 76607209, 17367800, -49993352, -93963680, -93963680, -49993352, 17367800, 76607209],#[100000000, 50000000, -49995600, -99995600, -49995600, 50000000, 100000000, 50000000, -49995600, -99995600, -49995600, 50000000, 100000000, 50000000, -49995600, -99995600, -49995600, 50000000],#[100000009, 17367800, -93963680, -49993352, 76607209, 76607209, -49993352, -93963680, 17367800, 100000009, 17367800, -93963680, -49993352, 76607209, 76607209, -49993352, -93963680, 17367800],#[100000009, -17356416, -93963680, 50005184, 76607209, -76600000, -49993352, 93970000, 17367800, -99994784, 17367800, 93970000, -49993352, -76600000, 76607209, 50005184, -93963680, -17356416],#[100000000, -49995600, -49995600, 100000000, -49995600, -49995600, 100000000, -49995600, -49995600, 100000000, -49995600, -49995600, 100000000, -49995600, -49995600, 100000000, -49995600, -49995600],#[100000009, -76600000, 17367800, 50005184, -93963680, 93970000, -49993352, -17356416, 76607209, -99994784, 76607209, -17356416, -49993352, 93970000, -93963680, 50005184, 17367800, -76600000],#[100000009, -93963680, 76607209, -49993352, 17367800, 17367800, -49993352, 76607209, -93963680, 100000009, -93963680, 76607209, -49993352, 17367800, 17367800, -49993352, 76607209, -93963680],#[100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000]]
def del_16_1_2_c1 : Array (Array ℤ) := #[#[10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000],#[10000, 9325, 7390, 4457, 923, -2737, -6026, -8502, -9830, -9830, -8502, -6026, -2737, 923, 4457, 7390, 9325],#[10000, 7390, 923, -6026, -9830, -8502, -2737, 4457, 9325, 9325, 4457, -2737, -8502, -9830, -6026, 923, 7390],#[10000, 4457, -6026, -9830, -2737, 7390, 9325, 923, -8502, -8502, 923, 9325, 7390, -2737, -9830, -6026, 4457],#[10000, 923, -9830, -2737, 9325, 4457, -8502, -6026, 7390, 7390, -6026, -8502, 4457, 9325, -2737, -9830, 923],#[10000, -2737, -8502, 7390, 4457, -9830, 923, 9325, -6026, -6026, 9325, 923, -9830, 4457, 7390, -8502, -2737],#[10000, -6026, -2737, 9325, -8502, 923, 7390, -9830, 4457, 4457, -9830, 7390, 923, -8502, 9325, -2737, -6026],#[10000, -8502, 4457, 923, -6026, 9325, -9830, 7390, -2737, -2737, 7390, -9830, 9325, -6026, 923, 4457, -8502],#[10000, -9830, 9325, -8502, 7390, -6026, 4457, -2737, 923, 923, -2737, 4457, -6026, 7390, -8502, 9325, -9830]]
def del_16_1_2_s1 : Array (Array ℤ) := #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],#[0, 3612, 6737, 8952, 9957, 9618, 7980, 5264, 1837, -1837, -5264, -7980, -9618, -9957, -8952, -6737, -3612],#[0, 6737, 9957, 7980, 1837, -5264, -9618, -8952, -3612, 3612, 8952, 9618, 5264, -1837, -7980, -9957, -6737],#[0, 8952, 7980, -1837, -9618, -6737, 3612, 9957, 5264, -5264, -9957, -3612, 6737, 9618, 1837, -7980, -8952],#[0, 9957, 1837, -9618, -3612, 8952, 5264, -7980, -6737, 6737, 7980, -5264, -8952, 3612, 9618, -1837, -9957],#[0, 9618, -5264, -6737, 8952, 1837, -9957, 3612, 7980, -7980, -3612, 9957, -1837, -8952, 6737, 5264, -9618],#[0, 7980, -9618, 3612, 5264, -9957, 6737, 1837, -8952, 8952, -1837, -6737, 9957, -5264, -3612, 9618, -7980],#[0, 5264, -8952, 9957, -7980, 3612, 1837, -6737, 9618, -9618, 6737, -1837, -3612, 7980, -9957, 8952, -5264],#[0, 1837, -3612, 5264, -6737, 7980, -8952, 9618, -9957, 9957, -9618, 8952, -7980, 6737, -5264, 3612, -1837]]
def del_16_1_2_lo1 : Array (Array ℤ) := #[#[100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000],#[99993076, 93239772, 73894840, 44566302, 9217691, -27372394, -60273455, -85029506, -98300000, -98300000, -85029506, -60273455, -27372394, 9217691, 44566302, 73894840, 93239772],#[99993076, 73894840, 9217691, -60273455, -98300000, -85029506, -27372394, 44566302, 93239772, 93239772, 44566302, -27372394, -85029506, -98300000, -60273455, 9217691, 73894840],#[99993076, 44566302, -60273455, -98300000, -27372394, 73894840, 93239772, 9217691, -85029506, -85029506, 9217691, 93239772, 73894840, -27372394, -98300000, -60273455, 44566302],#[99993076, 9217691, -98300000, -27372394, 93239772, 44566302, -85029506, -60273455, 73894840, 73894840, -60273455, -85029506, 44566302, 93239772, -27372394, -98300000, 9217691],#[99993076, -27372394, -85029506, 73894840, 44566302, -98300000, 9217691, 93239772, -60273455, -60273455, 93239772, 9217691, -98300000, 44566302, 73894840, -85029506, -27372394],#[99993076, -60273455, -27372394, 93239772, -85029506, 9217691, 73894840, -98300000, 44566302, 44566302, -98300000, 73894840, 9217691, -85029506, 93239772, -27372394, -60273455],#[99993076, -85029506, 44566302, 9217691, -60273455, 93239772, -98300000, 73894840, -27372394, -27372394, 73894840, -98300000, 93239772, -60273455, 9217691, 44566302, -85029506],#[99993076, -98300000, 93239772, -85029506, 73894840, -60273455, 44566302, -27372394, 9217691, 9217691, -27372394, 44566302, -60273455, 73894840, -85029506, 93239772, -98300000]]
def del_16_1_2_hi1 : Array (Array ℤ) := #[#[100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000],#[100003469, 93254331, 73909081, 44579078, 9236444, -27357709, -60257134, -85014755, -98289920, -98289920, -85014755, -60257134, -27357709, 9236444, 44579078, 73909081, 93254331],#[100003469, 73909081, 9236444, -60257134, -98289920, -85014755, -27357709, 44579078, 93254331, 93254331, 44579078, -27357709, -85014755, -98289920, -60257134, 9236444, 73909081],#[100003469, 44579078, -60257134, -98289920, -27357709, 73909081, 93254331, 9236444, -85014755, -85014755, 9236444, 93254331, 73909081, -27357709, -98289920, -60257134, 44579078],#[100003469, 9236444, -98289920, -27357709, 93254331, 44579078, -85014755, -60257134, 73909081, 73909081, -60257134, -85014755, 44579078, 93254331, -27357709, -98289920, 9236444],#[100003469, -27357709, -85014755, 73909081, 44579078, -98289920, 9236444, 93254331, -60257134, -60257134, 93254331, 9236444, -98289920, 44579078, 73909081, -85014755, -27357709],#[100003469, -60257134, -27357709, 93254331, -85014755, 9236444, 73909081, -98289920, 44579078, 44579078, -98289920, 73909081, 9236444, -85014755, 93254331, -27357709, -60257134],#[100003469, -85014755, 44579078, 9236444, -60257134, 93254331, -98289920, 73909081, -27357709, -27357709, 73909081, -98289920, 93254331, -60257134, 9236444, 44579078, -85014755],#[100003469, -98289920, 93254331, -85014755, 73909081, -60257134, 44579078, -27357709, 9236444, 9236444, -27357709, 44579078, -60257134, 73909081, -85014755, 93254331, -98289920]]
def del_16_1_2_coeffs : List (ℕ × ℕ × ℕ) := [(0,1,4964),(0,3,2164),(0,4,4449),(0,5,5969),(0,7,3002),(1,0,6153),(1,1,14264),(1,2,1603),(1,3,1694),(1,4,11505),(1,5,10494),(1,6,12274),(1,8,8222),(2,0,3030),(2,1,6240),(2,3,4745),(2,4,9481),(2,5,16338),(2,6,10795),(2,7,17261),(2,8,8543),(3,0,3284),(3,1,9310),(3,2,12071),(3,4,6359),(3,5,11359),(3,6,18200),(3,7,10465),(3,8,10496),(4,0,5733),(4,1,11267),(4,2,19861),(4,3,11619),(4,5,5523),(4,6,11201),(4,7,9873),(4,8,1356),(5,0,1684),(5,1,12788),(5,2,10974),(5,3,18879),(5,4,1631),(5,5,5297),(5,6,8033),(5,7,6923),(6,1,1368),(6,2,12646),(6,3,3822),(6,4,10847),(6,6,14333),(6,7,9545),(6,8,8535),(7,0,2637),(7,2,4598),(7,3,11046),(7,4,6339),(7,5,6398),(7,7,19475),(7,8,15714),(8,1,15724),(8,2,5769),(8,3,13287),(8,4,13013),(8,5,8737),(8,7,78),(8,8,19825),(9,0,6477),(9,1,1426),(9,2,8223),(9,3,6764),(9,4,9452),(9,5,3290),(9,8,5140)]
set_option maxRecDepth 2000 in
lemma del_16_1_2_idx : del_16_1_2_coeffs.all (fun t => decide (t.1 < del_16_1_2_c2.size ∧ t.2.1 < del_16_1_2_c1.size)) = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_1_2_h1 : (decide (0 < (99432700992436035661 : ℤ)) && decide (2 * (1 + ((6319049526297759616827 : ℤ) / (99432700992436035661 : ℤ)).toNat) ≤ 128) && decide ((del_16_1_2_coeffs.map fun t => (t.2.2 : ℤ) * (del_16_1_2_hi2.getD t.1 #[]).getD 0 0 * (del_16_1_2_hi1.getD t.2.1 #[]).getD 0 0).sum ≤ (6319049526297759616827 : ℤ))) = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_1_2_br2 : checkBracket1D 18 del_16_1_2_c2 del_16_1_2_s2 del_16_1_2_lo2 del_16_1_2_hi2 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_1_2_br1 : checkBracket1D 17 del_16_1_2_c1 del_16_1_2_s1 del_16_1_2_lo1 del_16_1_2_hi1 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_1_2_dx_0 : checkDelsarteOffDx 16 1 2 del_16_1_2_lo2 del_16_1_2_hi2 del_16_1_2_lo1 del_16_1_2_hi1 del_16_1_2_coeffs 99432700992436035661 0 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_1_2_dx_1 : checkDelsarteOffDx 16 1 2 del_16_1_2_lo2 del_16_1_2_hi2 del_16_1_2_lo1 del_16_1_2_hi1 del_16_1_2_coeffs 99432700992436035661 1 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_1_2_dx_2 : checkDelsarteOffDx 16 1 2 del_16_1_2_lo2 del_16_1_2_hi2 del_16_1_2_lo1 del_16_1_2_hi1 del_16_1_2_coeffs 99432700992436035661 2 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_1_2_dx_3 : checkDelsarteOffDx 16 1 2 del_16_1_2_lo2 del_16_1_2_hi2 del_16_1_2_lo1 del_16_1_2_hi1 del_16_1_2_coeffs 99432700992436035661 3 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_1_2_dx_4 : checkDelsarteOffDx 16 1 2 del_16_1_2_lo2 del_16_1_2_hi2 del_16_1_2_lo1 del_16_1_2_hi1 del_16_1_2_coeffs 99432700992436035661 4 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_1_2_dx_5 : checkDelsarteOffDx 16 1 2 del_16_1_2_lo2 del_16_1_2_hi2 del_16_1_2_lo1 del_16_1_2_hi1 del_16_1_2_coeffs 99432700992436035661 5 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_1_2_dx_6 : checkDelsarteOffDx 16 1 2 del_16_1_2_lo2 del_16_1_2_hi2 del_16_1_2_lo1 del_16_1_2_hi1 del_16_1_2_coeffs 99432700992436035661 6 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_1_2_dx_7 : checkDelsarteOffDx 16 1 2 del_16_1_2_lo2 del_16_1_2_hi2 del_16_1_2_lo1 del_16_1_2_hi1 del_16_1_2_coeffs 99432700992436035661 7 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_1_2_dx_8 : checkDelsarteOffDx 16 1 2 del_16_1_2_lo2 del_16_1_2_hi2 del_16_1_2_lo1 del_16_1_2_hi1 del_16_1_2_coeffs 99432700992436035661 8 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_1_2_dx_9 : checkDelsarteOffDx 16 1 2 del_16_1_2_lo2 del_16_1_2_hi2 del_16_1_2_lo1 del_16_1_2_hi1 del_16_1_2_coeffs 99432700992436035661 9 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_1_2_dx_10 : checkDelsarteOffDx 16 1 2 del_16_1_2_lo2 del_16_1_2_hi2 del_16_1_2_lo1 del_16_1_2_hi1 del_16_1_2_coeffs 99432700992436035661 10 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_1_2_dx_11 : checkDelsarteOffDx 16 1 2 del_16_1_2_lo2 del_16_1_2_hi2 del_16_1_2_lo1 del_16_1_2_hi1 del_16_1_2_coeffs 99432700992436035661 11 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_1_2_dx_12 : checkDelsarteOffDx 16 1 2 del_16_1_2_lo2 del_16_1_2_hi2 del_16_1_2_lo1 del_16_1_2_hi1 del_16_1_2_coeffs 99432700992436035661 12 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_1_2_dx_13 : checkDelsarteOffDx 16 1 2 del_16_1_2_lo2 del_16_1_2_hi2 del_16_1_2_lo1 del_16_1_2_hi1 del_16_1_2_coeffs 99432700992436035661 13 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_1_2_dx_14 : checkDelsarteOffDx 16 1 2 del_16_1_2_lo2 del_16_1_2_hi2 del_16_1_2_lo1 del_16_1_2_hi1 del_16_1_2_coeffs 99432700992436035661 14 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_1_2_dx_15 : checkDelsarteOffDx 16 1 2 del_16_1_2_lo2 del_16_1_2_hi2 del_16_1_2_lo1 del_16_1_2_hi1 del_16_1_2_coeffs 99432700992436035661 15 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_1_2_dx_16 : checkDelsarteOffDx 16 1 2 del_16_1_2_lo2 del_16_1_2_hi2 del_16_1_2_lo1 del_16_1_2_hi1 del_16_1_2_coeffs 99432700992436035661 16 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_1_2_dx_17 : checkDelsarteOffDx 16 1 2 del_16_1_2_lo2 del_16_1_2_hi2 del_16_1_2_lo1 del_16_1_2_hi1 del_16_1_2_coeffs 99432700992436035661 17 = true := by decide
set_option maxHeartbeats 1000000 in
lemma del_16_1_2_ok : checkDelsarteCert 16 1 2 del_16_1_2_c2 del_16_1_2_s2 del_16_1_2_lo2 del_16_1_2_hi2 del_16_1_2_c1 del_16_1_2_s1 del_16_1_2_lo1 del_16_1_2_hi1 del_16_1_2_coeffs 6319049526297759616827 99432700992436035661 128 = true := by
  apply checkDelsarteCert_of_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ del_16_1_2_h1 del_16_1_2_br2 del_16_1_2_br1
  intro dx hdx; interval_cases dx
  · exact del_16_1_2_dx_0
  · exact del_16_1_2_dx_1
  · exact del_16_1_2_dx_2
  · exact del_16_1_2_dx_3
  · exact del_16_1_2_dx_4
  · exact del_16_1_2_dx_5
  · exact del_16_1_2_dx_6
  · exact del_16_1_2_dx_7
  · exact del_16_1_2_dx_8
  · exact del_16_1_2_dx_9
  · exact del_16_1_2_dx_10
  · exact del_16_1_2_dx_11
  · exact del_16_1_2_dx_12
  · exact del_16_1_2_dx_13
  · exact del_16_1_2_dx_14
  · exact del_16_1_2_dx_15
  · exact del_16_1_2_dx_16
  · exact del_16_1_2_dx_17
def del_16_2_2_c2 : Array (Array ℤ) := #[#[10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000],#[10000, 9397, 7660, 5000, 1736, -1736, -5000, -7660, -9397, -10000, -9397, -7660, -5000, -1736, 1736, 5000, 7660, 9397],#[10000, 7660, 1736, -5000, -9397, -9397, -5000, 1736, 7660, 10000, 7660, 1736, -5000, -9397, -9397, -5000, 1736, 7660],#[10000, 5000, -5000, -10000, -5000, 5000, 10000, 5000, -5000, -10000, -5000, 5000, 10000, 5000, -5000, -10000, -5000, 5000],#[10000, 1736, -9397, -5000, 7660, 7660, -5000, -9397, 1736, 10000, 1736, -9397, -5000, 7660, 7660, -5000, -9397, 1736],#[10000, -1736, -9397, 5000, 7660, -7660, -5000, 9397, 1736, -10000, 1736, 9397, -5000, -7660, 7660, 5000, -9397, -1736],#[10000, -5000, -5000, 10000, -5000, -5000, 10000, -5000, -5000, 10000, -5000, -5000, 10000, -5000, -5000, 10000, -5000, -5000],#[10000, -7660, 1736, 5000, -9397, 9397, -5000, -1736, 7660, -10000, 7660, -1736, -5000, 9397, -9397, 5000, 1736, -7660],#[10000, -9397, 7660, -5000, 1736, 1736, -5000, 7660, -9397, 10000, -9397, 7660, -5000, 1736, 1736, -5000, 7660, -9397],#[10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000]]
def del_16_2_2_s2 : Array (Array ℤ) := #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],#[0, 3420, 6428, 8660, 9848, 9848, 8660, 6428, 3420, 0, -3420, -6428, -8660, -9848, -9848, -8660, -6428, -3420],#[0, 6428, 9848, 8660, 3420, -3420, -8660, -9848, -6428, 0, 6428, 9848, 8660, 3420, -3420, -8660, -9848, -6428],#[0, 8660, 8660, 0, -8660, -8660, 0, 8660, 8660, 0, -8660, -8660, 0, 8660, 8660, 0, -8660, -8660],#[0, 9848, 3420, -8660, -6428, 6428, 8660, -3420, -9848, 0, 9848, 3420, -8660, -6428, 6428, 8660, -3420, -9848],#[0, 9848, -3420, -8660, 6428, 6428, -8660, -3420, 9848, 0, -9848, 3420, 8660, -6428, -6428, 8660, 3420, -9848],#[0, 8660, -8660, 0, 8660, -8660, 0, 8660, -8660, 0, 8660, -8660, 0, 8660, -8660, 0, 8660, -8660],#[0, 6428, -9848, 8660, -3420, -3420, 8660, -9848, 6428, 0, -6428, 9848, -8660, 3420, 3420, -8660, 9848, -6428],#[0, 3420, -6428, 8660, -9848, 9848, -8660, 6428, -3420, 0, 3420, -6428, 8660, -9848, 9848, -8660, 6428, -3420],#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def del_16_2_2_lo2 : Array (Array ℤ) := #[#[100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000],#[99994784, 93963680, 76600000, 49993352, 17356416, -17367800, -50005184, -76607209, -93970000, -100000009, -93970000, -76607209, -50005184, -17367800, 17356416, 49993352, 76600000, 93963680],#[99994784, 76600000, 17356416, -50005184, -93970000, -93970000, -50005184, 17356416, 76600000, 99994784, 76600000, 17356416, -50005184, -93970000, -93970000, -50005184, 17356416, 76600000],#[99995600, 49995600, -50000000, -100000000, -50000000, 49995600, 99995600, 49995600, -50000000, -100000000, -50000000, 49995600, 99995600, 49995600, -50000000, -100000000, -50000000, 49995600],#[99994784, 17356416, -93970000, -50005184, 76600000, 76600000, -50005184, -93970000, 17356416, 99994784, 17356416, -93970000, -50005184, 76600000, 76600000, -50005184, -93970000, 17356416],#[99994784, -17367800, -93970000, 49993352, 76600000, -76607209, -50005184, 93963680, 17356416, -100000009, 17356416, 93963680, -50005184, -76607209, 76600000, 49993352, -93970000, -17367800],#[99995600, -50000000, -50000000, 99995600, -50000000, -50000000, 99995600, -50000000, -50000000, 99995600, -50000000, -50000000, 99995600, -50000000, -50000000, 99995600, -50000000, -50000000],#[99994784, -76607209, 17356416, 49993352, -93970000, 93963680, -50005184, -17367800, 76600000, -100000009, 76600000, -17367800, -50005184, 93963680, -93970000, 49993352, 17356416, -76607209],#[99994784, -93970000, 76600000, -50005184, 17356416, 17356416, -50005184, 76600000, -93970000, 99994784, -93970000, 76600000, -50005184, 17356416, 17356416, -50005184, 76600000, -93970000],#[100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000]]
def del_16_2_2_hi2 : Array (Array ℤ) := #[#[100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000],#[100000009, 93970000, 76607209, 50005184, 17367800, -17356416, -49993352, -76600000, -93963680, -99994784, -93963680, -76600000, -49993352, -17356416, 17367800, 50005184, 76607209, 93970000],#[100000009, 76607209, 17367800, -49993352, -93963680, -93963680, -49993352, 17367800, 76607209, 100000009, 76607209, 17367800, -49993352, -93963680, -93963680, -49993352, 17367800, 76607209],#[100000000, 50000000, -49995600, -99995600, -49995600, 50000000, 100000000, 50000000, -49995600, -99995600, -49995600, 50000000, 100000000, 50000000, -49995600, -99995600, -49995600, 50000000],#[100000009, 17367800, -93963680, -49993352, 76607209, 76607209, -49993352, -93963680, 17367800, 100000009, 17367800, -93963680, -49993352, 76607209, 76607209, -49993352, -93963680, 17367800],#[100000009, -17356416, -93963680, 50005184, 76607209, -76600000, -49993352, 93970000, 17367800, -99994784, 17367800, 93970000, -49993352, -76600000, 76607209, 50005184, -93963680, -17356416],#[100000000, -49995600, -49995600, 100000000, -49995600, -49995600, 100000000, -49995600, -49995600, 100000000, -49995600, -49995600, 100000000, -49995600, -49995600, 100000000, -49995600, -49995600],#[100000009, -76600000, 17367800, 50005184, -93963680, 93970000, -49993352, -17356416, 76607209, -99994784, 76607209, -17356416, -49993352, 93970000, -93963680, 50005184, 17367800, -76600000],#[100000009, -93963680, 76607209, -49993352, 17367800, 17367800, -49993352, 76607209, -93963680, 100000009, -93963680, 76607209, -49993352, 17367800, 17367800, -49993352, 76607209, -93963680],#[100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000]]
def del_16_2_2_c1 : Array (Array ℤ) := #[#[10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000, 10000],#[10000, 9397, 7660, 5000, 1736, -1736, -5000, -7660, -9397, -10000, -9397, -7660, -5000, -1736, 1736, 5000, 7660, 9397],#[10000, 7660, 1736, -5000, -9397, -9397, -5000, 1736, 7660, 10000, 7660, 1736, -5000, -9397, -9397, -5000, 1736, 7660],#[10000, 5000, -5000, -10000, -5000, 5000, 10000, 5000, -5000, -10000, -5000, 5000, 10000, 5000, -5000, -10000, -5000, 5000],#[10000, 1736, -9397, -5000, 7660, 7660, -5000, -9397, 1736, 10000, 1736, -9397, -5000, 7660, 7660, -5000, -9397, 1736],#[10000, -1736, -9397, 5000, 7660, -7660, -5000, 9397, 1736, -10000, 1736, 9397, -5000, -7660, 7660, 5000, -9397, -1736],#[10000, -5000, -5000, 10000, -5000, -5000, 10000, -5000, -5000, 10000, -5000, -5000, 10000, -5000, -5000, 10000, -5000, -5000],#[10000, -7660, 1736, 5000, -9397, 9397, -5000, -1736, 7660, -10000, 7660, -1736, -5000, 9397, -9397, 5000, 1736, -7660],#[10000, -9397, 7660, -5000, 1736, 1736, -5000, 7660, -9397, 10000, -9397, 7660, -5000, 1736, 1736, -5000, 7660, -9397],#[10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000]]
def del_16_2_2_s1 : Array (Array ℤ) := #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],#[0, 3420, 6428, 8660, 9848, 9848, 8660, 6428, 3420, 0, -3420, -6428, -8660, -9848, -9848, -8660, -6428, -3420],#[0, 6428, 9848, 8660, 3420, -3420, -8660, -9848, -6428, 0, 6428, 9848, 8660, 3420, -3420, -8660, -9848, -6428],#[0, 8660, 8660, 0, -8660, -8660, 0, 8660, 8660, 0, -8660, -8660, 0, 8660, 8660, 0, -8660, -8660],#[0, 9848, 3420, -8660, -6428, 6428, 8660, -3420, -9848, 0, 9848, 3420, -8660, -6428, 6428, 8660, -3420, -9848],#[0, 9848, -3420, -8660, 6428, 6428, -8660, -3420, 9848, 0, -9848, 3420, 8660, -6428, -6428, 8660, 3420, -9848],#[0, 8660, -8660, 0, 8660, -8660, 0, 8660, -8660, 0, 8660, -8660, 0, 8660, -8660, 0, 8660, -8660],#[0, 6428, -9848, 8660, -3420, -3420, 8660, -9848, 6428, 0, -6428, 9848, -8660, 3420, 3420, -8660, 9848, -6428],#[0, 3420, -6428, 8660, -9848, 9848, -8660, 6428, -3420, 0, 3420, -6428, 8660, -9848, 9848, -8660, 6428, -3420],#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def del_16_2_2_lo1 : Array (Array ℤ) := #[#[100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000],#[99994784, 93963680, 76600000, 49993352, 17356416, -17367800, -50005184, -76607209, -93970000, -100000009, -93970000, -76607209, -50005184, -17367800, 17356416, 49993352, 76600000, 93963680],#[99994784, 76600000, 17356416, -50005184, -93970000, -93970000, -50005184, 17356416, 76600000, 99994784, 76600000, 17356416, -50005184, -93970000, -93970000, -50005184, 17356416, 76600000],#[99995600, 49995600, -50000000, -100000000, -50000000, 49995600, 99995600, 49995600, -50000000, -100000000, -50000000, 49995600, 99995600, 49995600, -50000000, -100000000, -50000000, 49995600],#[99994784, 17356416, -93970000, -50005184, 76600000, 76600000, -50005184, -93970000, 17356416, 99994784, 17356416, -93970000, -50005184, 76600000, 76600000, -50005184, -93970000, 17356416],#[99994784, -17367800, -93970000, 49993352, 76600000, -76607209, -50005184, 93963680, 17356416, -100000009, 17356416, 93963680, -50005184, -76607209, 76600000, 49993352, -93970000, -17367800],#[99995600, -50000000, -50000000, 99995600, -50000000, -50000000, 99995600, -50000000, -50000000, 99995600, -50000000, -50000000, 99995600, -50000000, -50000000, 99995600, -50000000, -50000000],#[99994784, -76607209, 17356416, 49993352, -93970000, 93963680, -50005184, -17367800, 76600000, -100000009, 76600000, -17367800, -50005184, 93963680, -93970000, 49993352, 17356416, -76607209],#[99994784, -93970000, 76600000, -50005184, 17356416, 17356416, -50005184, 76600000, -93970000, 99994784, -93970000, 76600000, -50005184, 17356416, 17356416, -50005184, 76600000, -93970000],#[100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000]]
def del_16_2_2_hi1 : Array (Array ℤ) := #[#[100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000, 100000000],#[100000009, 93970000, 76607209, 50005184, 17367800, -17356416, -49993352, -76600000, -93963680, -99994784, -93963680, -76600000, -49993352, -17356416, 17367800, 50005184, 76607209, 93970000],#[100000009, 76607209, 17367800, -49993352, -93963680, -93963680, -49993352, 17367800, 76607209, 100000009, 76607209, 17367800, -49993352, -93963680, -93963680, -49993352, 17367800, 76607209],#[100000000, 50000000, -49995600, -99995600, -49995600, 50000000, 100000000, 50000000, -49995600, -99995600, -49995600, 50000000, 100000000, 50000000, -49995600, -99995600, -49995600, 50000000],#[100000009, 17367800, -93963680, -49993352, 76607209, 76607209, -49993352, -93963680, 17367800, 100000009, 17367800, -93963680, -49993352, 76607209, 76607209, -49993352, -93963680, 17367800],#[100000009, -17356416, -93963680, 50005184, 76607209, -76600000, -49993352, 93970000, 17367800, -99994784, 17367800, 93970000, -49993352, -76600000, 76607209, 50005184, -93963680, -17356416],#[100000000, -49995600, -49995600, 100000000, -49995600, -49995600, 100000000, -49995600, -49995600, 100000000, -49995600, -49995600, 100000000, -49995600, -49995600, 100000000, -49995600, -49995600],#[100000009, -76600000, 17367800, 50005184, -93963680, 93970000, -49993352, -17356416, 76607209, -99994784, 76607209, -17356416, -49993352, 93970000, -93963680, 50005184, 17367800, -76600000],#[100000009, -93963680, 76607209, -49993352, 17367800, 17367800, -49993352, 76607209, -93963680, 100000009, -93963680, 76607209, -49993352, 17367800, 17367800, -49993352, 76607209, -93963680],#[100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000, 100000000, -100000000]]
def del_16_2_2_coeffs : List (ℕ × ℕ × ℕ) := [(0,1,1342),(0,3,2977),(0,4,3072),(0,5,7179),(1,1,14156),(1,2,9735),(1,3,1000),(1,5,5840),(1,6,17845),(1,8,1966),(1,9,6601),(2,0,4431),(2,1,5699),(2,3,150),(2,4,6244),(2,5,13900),(2,6,2796),(2,7,19646),(2,8,17782),(2,9,2350),(3,1,14717),(3,4,16515),(3,5,4116),(3,6,16720),(3,7,10867),(3,8,11882),(3,9,5650),(4,0,10560),(4,1,717),(4,2,22957),(4,3,11548),(4,5,5126),(4,6,4431),(4,7,14702),(4,9,1608),(5,0,10655),(5,1,18000),(5,3,18691),(5,8,6567),(5,9,1163),(6,1,9727),(6,2,13939),(6,3,2432),(6,6,7551),(6,8,13673),(7,2,10633),(7,4,14632),(7,7,19069),(7,9,12090),(8,1,16095),(8,2,1069),(8,3,11148),(8,4,4553),(8,5,9585),(8,6,2738),(8,8,19331),(8,9,9197),(9,0,7144),(9,2,9335),(9,3,5650),(9,6,2977),(9,7,4116),(9,8,8521),(9,9,3399)]
set_option maxRecDepth 2000 in
lemma del_16_2_2_idx : del_16_2_2_coeffs.all (fun t => decide (t.1 < del_16_2_2_c2.size ∧ t.2.1 < del_16_2_2_c1.size)) = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_2_2_h1 : (decide (0 < (99638666025268004800 : ℤ)) && decide (2 * (1 + ((5705070696609920898324 : ℤ) / (99638666025268004800 : ℤ)).toNat) ≤ 116) && decide ((del_16_2_2_coeffs.map fun t => (t.2.2 : ℤ) * (del_16_2_2_hi2.getD t.1 #[]).getD 0 0 * (del_16_2_2_hi1.getD t.2.1 #[]).getD 0 0).sum ≤ (5705070696609920898324 : ℤ))) = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_2_2_br2 : checkBracket1D 18 del_16_2_2_c2 del_16_2_2_s2 del_16_2_2_lo2 del_16_2_2_hi2 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_2_2_br1 : checkBracket1D 18 del_16_2_2_c1 del_16_2_2_s1 del_16_2_2_lo1 del_16_2_2_hi1 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_2_2_dx_0 : checkDelsarteOffDx 16 2 2 del_16_2_2_lo2 del_16_2_2_hi2 del_16_2_2_lo1 del_16_2_2_hi1 del_16_2_2_coeffs 99638666025268004800 0 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_2_2_dx_1 : checkDelsarteOffDx 16 2 2 del_16_2_2_lo2 del_16_2_2_hi2 del_16_2_2_lo1 del_16_2_2_hi1 del_16_2_2_coeffs 99638666025268004800 1 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_2_2_dx_2 : checkDelsarteOffDx 16 2 2 del_16_2_2_lo2 del_16_2_2_hi2 del_16_2_2_lo1 del_16_2_2_hi1 del_16_2_2_coeffs 99638666025268004800 2 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_2_2_dx_3 : checkDelsarteOffDx 16 2 2 del_16_2_2_lo2 del_16_2_2_hi2 del_16_2_2_lo1 del_16_2_2_hi1 del_16_2_2_coeffs 99638666025268004800 3 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_2_2_dx_4 : checkDelsarteOffDx 16 2 2 del_16_2_2_lo2 del_16_2_2_hi2 del_16_2_2_lo1 del_16_2_2_hi1 del_16_2_2_coeffs 99638666025268004800 4 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_2_2_dx_5 : checkDelsarteOffDx 16 2 2 del_16_2_2_lo2 del_16_2_2_hi2 del_16_2_2_lo1 del_16_2_2_hi1 del_16_2_2_coeffs 99638666025268004800 5 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_2_2_dx_6 : checkDelsarteOffDx 16 2 2 del_16_2_2_lo2 del_16_2_2_hi2 del_16_2_2_lo1 del_16_2_2_hi1 del_16_2_2_coeffs 99638666025268004800 6 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_2_2_dx_7 : checkDelsarteOffDx 16 2 2 del_16_2_2_lo2 del_16_2_2_hi2 del_16_2_2_lo1 del_16_2_2_hi1 del_16_2_2_coeffs 99638666025268004800 7 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_2_2_dx_8 : checkDelsarteOffDx 16 2 2 del_16_2_2_lo2 del_16_2_2_hi2 del_16_2_2_lo1 del_16_2_2_hi1 del_16_2_2_coeffs 99638666025268004800 8 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_2_2_dx_9 : checkDelsarteOffDx 16 2 2 del_16_2_2_lo2 del_16_2_2_hi2 del_16_2_2_lo1 del_16_2_2_hi1 del_16_2_2_coeffs 99638666025268004800 9 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_2_2_dx_10 : checkDelsarteOffDx 16 2 2 del_16_2_2_lo2 del_16_2_2_hi2 del_16_2_2_lo1 del_16_2_2_hi1 del_16_2_2_coeffs 99638666025268004800 10 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_2_2_dx_11 : checkDelsarteOffDx 16 2 2 del_16_2_2_lo2 del_16_2_2_hi2 del_16_2_2_lo1 del_16_2_2_hi1 del_16_2_2_coeffs 99638666025268004800 11 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_2_2_dx_12 : checkDelsarteOffDx 16 2 2 del_16_2_2_lo2 del_16_2_2_hi2 del_16_2_2_lo1 del_16_2_2_hi1 del_16_2_2_coeffs 99638666025268004800 12 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_2_2_dx_13 : checkDelsarteOffDx 16 2 2 del_16_2_2_lo2 del_16_2_2_hi2 del_16_2_2_lo1 del_16_2_2_hi1 del_16_2_2_coeffs 99638666025268004800 13 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_2_2_dx_14 : checkDelsarteOffDx 16 2 2 del_16_2_2_lo2 del_16_2_2_hi2 del_16_2_2_lo1 del_16_2_2_hi1 del_16_2_2_coeffs 99638666025268004800 14 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_2_2_dx_15 : checkDelsarteOffDx 16 2 2 del_16_2_2_lo2 del_16_2_2_hi2 del_16_2_2_lo1 del_16_2_2_hi1 del_16_2_2_coeffs 99638666025268004800 15 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_2_2_dx_16 : checkDelsarteOffDx 16 2 2 del_16_2_2_lo2 del_16_2_2_hi2 del_16_2_2_lo1 del_16_2_2_hi1 del_16_2_2_coeffs 99638666025268004800 16 = true := by decide
set_option maxRecDepth 2000 in
lemma del_16_2_2_dx_17 : checkDelsarteOffDx 16 2 2 del_16_2_2_lo2 del_16_2_2_hi2 del_16_2_2_lo1 del_16_2_2_hi1 del_16_2_2_coeffs 99638666025268004800 17 = true := by decide
set_option maxHeartbeats 1000000 in
lemma del_16_2_2_ok : checkDelsarteCert 16 2 2 del_16_2_2_c2 del_16_2_2_s2 del_16_2_2_lo2 del_16_2_2_hi2 del_16_2_2_c1 del_16_2_2_s1 del_16_2_2_lo1 del_16_2_2_hi1 del_16_2_2_coeffs 5705070696609920898324 99638666025268004800 116 = true := by
  apply checkDelsarteCert_of_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ del_16_2_2_h1 del_16_2_2_br2 del_16_2_2_br1
  intro dx hdx; interval_cases dx
  · exact del_16_2_2_dx_0
  · exact del_16_2_2_dx_1
  · exact del_16_2_2_dx_2
  · exact del_16_2_2_dx_3
  · exact del_16_2_2_dx_4
  · exact del_16_2_2_dx_5
  · exact del_16_2_2_dx_6
  · exact del_16_2_2_dx_7
  · exact del_16_2_2_dx_8
  · exact del_16_2_2_dx_9
  · exact del_16_2_2_dx_10
  · exact del_16_2_2_dx_11
  · exact del_16_2_2_dx_12
  · exact del_16_2_2_dx_13
  · exact del_16_2_2_dx_14
  · exact del_16_2_2_dx_15
  · exact del_16_2_2_dx_16
  · exact del_16_2_2_dx_17
def del_18_1_2_c2 : Array (Array ℤ) := #[#[1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000],#[1000000, 951057, 809017, 587785, 309017, 0, -309017, -587785, -809017, -951057, -1000000, -951057, -809017, -587785, -309017, 0, 309017, 587785, 809017, 951057],#[1000000, 809017, 309017, -309017, -809017, -1000000, -809017, -309017, 309017, 809017, 1000000, 809017, 309017, -309017, -809017, -1000000, -809017, -309017, 309017, 809017],#[1000000, 587785, -309017, -951057, -809017, 0, 809017, 951057, 309017, -587785, -1000000, -587785, 309017, 951057, 809017, 0, -809017, -951057, -309017, 587785],#[1000000, 309017, -809017, -809017, 309017, 1000000, 309017, -809017, -809017, 309017, 1000000, 309017, -809017, -809017, 309017, 1000000, 309017, -809017, -809017, 309017],#[1000000, 0, -1000000, 0, 1000000, 0, -1000000, 0, 1000000, 0, -1000000, 0, 1000000, 0, -1000000, 0, 1000000, 0, -1000000, 0],#[1000000, -309017, -809017, 809017, 309017, -1000000, 309017, 809017, -809017, -309017, 1000000, -309017, -809017, 809017, 309017, -1000000, 309017, 809017, -809017, -309017],#[1000000, -587785, -309017, 951057, -809017, 0, 809017, -951057, 309017, 587785, -1000000, 587785, 309017, -951057, 809017, 0, -809017, 951057, -309017, -587785],#[1000000, -809017, 309017, 309017, -809017, 1000000, -809017, 309017, 309017, -809017, 1000000, -809017, 309017, 309017, -809017, 1000000, -809017, 309017, 309017, -809017],#[1000000, -951057, 809017, -587785, 309017, 0, -309017, 587785, -809017, 951057, -1000000, 951057, -809017, 587785, -309017, 0, 309017, -587785, 809017, -951057],#[1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000, 1000000, -1000000]]
def del_18_1_2_s2 : Array (Array ℤ) := #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],#[0, 309017, 587785, 809017, 951057, 1000000, 951057, 809017, 587785, 309017, 0, -309017, -587785, -809017, -951057, -1000000, -951057, -809017, -587785, -309017],#[0, 587785, 951057, 951057, 587785, 0, -587785, -951057, -951057, -587785, 0, 587785, 951057, 951057, 587785, 0, -587785, -951057, -951057, -587785],#[0, 809017, 951057, 309017, -587785, -1000000, -587785, 309017, 951057, 809017, 0, -809017, -951057, -309017, 587785, 1000000, 587785, -309017, -951057, -809017],#[0, 951057, 587785, -587785, -951057, 0, 951057, 587785, -587785, -951057, 0, 951057, 587785, -587785, -951057, 0, 951057, 587785, -587785, -951057],#[0, 1000000, 0, -1000000, 0, 1000000, 0, -1000000, 0, 1000000, 0, -1000000, 0, 1000000, 0, -1000000, 0, 1000000, 0, -1000000],#[0, 951057, -587785, -587785, 951057, 0, -951057, 587785, 587785, -951057, 0, 951057, -587785, -587785, 951057, 0, -951057, 587785, 587785, -951057],#[0, 809017, -951057, 309017, 587785, -1000000, 587785, 309017, -951057, 809017, 0, -809017, 951057, -309017, -587785, 1000000, -587785, -309017, 951057, -809017],#[0, 587785, -951057, 951057, -587785, 0, 587785, -951057, 951057, -587785, 0, 587785, -951057, 951057, -587785, 0, 587785, -951057, 951057, -587785],#[0, 309017, -587785, 809017, -951057, 1000000, -951057, 809017, -587785, 309017, 0, -309017, 587785, -809017, 951057, -1000000, 951057, -809017, 587785, -309017],#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def del_18_1_2_lo2 : Array (Array ℤ) := #[#[1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000],#[999999712514, 951056114690, 809017000000, 587785000000, 309017000000, 0, -309017300064, -587785723624, -809017910960, -951057000000, -1000000923538, -951057000000, -809017910960, -587785723624, -309017300064, 0, 309017000000, 587785000000, 809017000000, 951056114690],#[999999712514, 809017000000, 309017000000, -309017300064, -809017910960, -1000000923538, -809017910960, -309017300064, 309017000000, 809017000000, 999999712514, 809017000000, 309017000000, -309017300064, -809017910960, -1000000923538, -809017910960, -309017300064, 309017000000, 809017000000],#[999999712514, 587785000000, -309017300064, -951057000000, -809017910960, 0, 809017000000, 951056114690, 309017000000, -587785723624, -1000000923538, -587785723624, 309017000000, 951056114690, 809017000000, 0, -809017910960, -951057000000, -309017300064, 587785000000],#[999999712514, 309017000000, -809017910960, -809017910960, 309017000000, 999999712514, 309017000000, -809017910960, -809017910960, 309017000000, 999999712514, 309017000000, -809017910960, -809017910960, 309017000000, 999999712514, 309017000000, -809017910960, -809017910960, 309017000000],#[1000000000000, 0, -1000000000000, 0, 1000000000000, 0, -1000000000000, 0, 1000000000000, 0, -1000000000000, 0, 1000000000000, 0, -1000000000000, 0, 1000000000000, 0, -1000000000000, 0],#[999999712514, -309017300064, -809017910960, 809017000000, 309017000000, -1000000923538, 309017000000, 809017000000, -809017910960, -309017300064, 999999712514, -309017300064, -809017910960, 809017000000, 309017000000, -1000000923538, 309017000000, 809017000000, -809017910960, -309017300064],#[999999712514, -587785723624, -309017300064, 951056114690, -809017910960, 0, 809017000000, -951057000000, 309017000000, 587785000000, -1000000923538, 587785000000, 309017000000, -951057000000, 809017000000, 0, -809017910960, 951056114690, -309017300064, -587785723624],#[999999712514, -809017910960, 309017000000, 309017000000, -809017910960, 999999712514, -809017910960, 309017000000, 309017000000, -809017910960, 999999712514, -809017910960, 309017000000, 309017000000, -809017910960, 999999712514, -809017910960, 309017000000, 309017000000, -809017910960],#[999999712514, -951057000000, 809017000000, -587785723624, 309017000000, 0, -309017300064, 587785000000, -809017910960, 951056114690, -1000000923538, 951056114690, -809017910960, 587785000000, -309017300064, 0, 309017000000, -587785723624, 809017000000, -951057000000],#[1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000]]
def del_18_1_2_hi2 : Array (Array ℤ) := #[#[1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000],#[1000000923538, 951057000000, 809017910960, 587785723624, 309017300064, 0, -309017000000, -587785000000, -809017000000, -951056114690, -999999712514, -951056114690, -809017000000, -587785000000, -309017000000, 0, 309017300064, 587785723624, 809017910960, 951057000000],#[1000000923538, 809017910960, 309017300064, -309017000000, -809017000000, -999999712514, -809017000000, -309017000000, 309017300064, 809017910960, 1000000923538, 809017910960, 309017300064, -309017000000, -809017000000, -999999712514, -809017000000, -309017000000, 309017300064, 809017910960],#[1000000923538, 587785723624, -309017000000, -951056114690, -809017000000, 0, 809017910960, 951057000000, 309017300064, -587785000000, -999999712514, -587785000000, 309017300064, 951057000000, 809017910960, 0, -809017000000, -951056114690, -309017000000, 587785723624],#[1000000923538, 309017300064, -809017000000, -809017000000, 309017300064, 1000000923538, 309017300064, -809017000000, -809017000000, 309017300064, 1000000923538, 309017300064, -809017000000, -809017000000, 309017300064, 1000000923538, 309017300064, -809017000000, -809017000000, 309017300064],#[1000000000000, 0, -1000000000000, 0, 1000000000000, 0, -1000000000000, 0, 1000000000000, 0, -1000000000000, 0, 1000000000000, 0, -1000000000000, 0, 1000000000000, 0, -1000000000000, 0],#[1000000923538, -309017000000, -809017000000, 809017910960, 309017300064, -999999712514, 309017300064, 809017910960, -809017000000, -309017000000, 1000000923538, -309017000000, -809017000000, 809017910960, 309017300064, -999999712514, 309017300064, 809017910960, -809017000000, -309017000000],#[1000000923538, -587785000000, -309017000000, 951057000000, -809017000000, 0, 809017910960, -951056114690, 309017300064, 587785723624, -999999712514, 587785723624, 309017300064, -951056114690, 809017910960, 0, -809017000000, 951057000000, -309017000000, -587785000000],#[1000000923538, -809017000000, 309017300064, 309017300064, -809017000000, 1000000923538, -809017000000, 309017300064, 309017300064, -809017000000, 1000000923538, -809017000000, 309017300064, 309017300064, -809017000000, 1000000923538, -809017000000, 309017300064, 309017300064, -809017000000],#[1000000923538, -951056114690, 809017910960, -587785000000, 309017300064, 0, -309017000000, 587785723624, -809017000000, 951057000000, -999999712514, 951057000000, -809017000000, 587785723624, -309017000000, 0, 309017300064, -587785000000, 809017910960, -951056114690],#[1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000, 1000000000000, -1000000000000]]
def del_18_1_2_c1 : Array (Array ℤ) := #[#[1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000],#[1000000, 945817, 789141, 546948, 245485, -82579, -401695, -677282, -879474, -986361, -986361, -879474, -677282, -401695, -82579, 245485, 546948, 789141, 945817],#[1000000, 789141, 245485, -401695, -879474, -986361, -677282, -82579, 546948, 945817, 945817, 546948, -82579, -677282, -986361, -879474, -401695, 245485, 789141],#[1000000, 546948, -401695, -986361, -677282, 245485, 945817, 789141, -82579, -879474, -879474, -82579, 789141, 945817, 245485, -677282, -986361, -401695, 546948],#[1000000, 245485, -879474, -677282, 546948, 945817, -82579, -986361, -401695, 789141, 789141, -401695, -986361, -82579, 945817, 546948, -677282, -879474, 245485],#[1000000, -82579, -986361, 245485, 945817, -401695, -879474, 546948, 789141, -677282, -677282, 789141, 546948, -879474, -401695, 945817, 245485, -986361, -82579],#[1000000, -401695, -677282, 945817, -82579, -879474, 789141, 245485, -986361, 546948, 546948, -986361, 245485, 789141, -879474, -82579, 945817, -677282, -401695],#[1000000, -677282, -82579, 789141, -986361, 546948, 245485, -879474, 945817, -401695, -401695, 945817, -879474, 245485, 546948, -986361, 789141, -82579, -677282],#[1000000, -879474, 546948, -82579, -401695, 789141, -986361, 945817, -677282, 245485, 245485, -677282, 945817, -986361, 789141, -401695, -82579, 546948, -879474],#[1000000, -986361, 945817, -879474, 789141, -677282, 546948, -401695, 245485, -82579, -82579, 245485, -401695, 546948, -677282, 789141, -879474, 945817, -986361]]
def del_18_1_2_s1 : Array (Array ℤ) := #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],#[0, 324699, 614213, 837166, 969400, 996584, 915773, 735724, 475947, 164595, -164595, -475947, -735724, -915773, -996584, -969400, -837166, -614213, -324699],#[0, 614213, 969400, 915773, 475947, -164595, -735724, -996584, -837166, -324699, 324699, 837166, 996584, 735724, 164595, -475947, -915773, -969400, -614213],#[0, 837166, 915773, 164595, -735724, -969400, -324699, 614213, 996584, 475947, -475947, -996584, -614213, 324699, 969400, 735724, -164595, -915773, -837166],#[0, 969400, 475947, -735724, -837166, 324699, 996584, 164595, -915773, -614213, 614213, 915773, -164595, -996584, -324699, 837166, 735724, -475947, -969400],#[0, 996584, -164595, -969400, 324699, 915773, -475947, -837166, 614213, 735724, -735724, -614213, 837166, 475947, -915773, -324699, 969400, 164595, -996584],#[0, 915773, -735724, -324699, 996584, -475947, -614213, 969400, -164595, -837166, 837166, 164595, -969400, 614213, 475947, -996584, 324699, 735724, -915773],#[0, 735724, -996584, 614213, 164595, -837166, 969400, -475947, -324699, 915773, -915773, 324699, 475947, -969400, 837166, -164595, -614213, 996584, -735724],#[0, 475947, -837166, 996584, -915773, 614213, -164595, -324699, 735724, -969400, 969400, -735724, 324699, 164595, -614213, 915773, -996584, 837166, -475947],#[0, 164595, -324699, 475947, -614213, 735724, -837166, 915773, -969400, 996584, -996584, 969400, -915773, 837166, -735724, 614213, -475947, 324699, -164595]]
def del_18_1_2_lo1 : Array (Array ℤ) := #[#[1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000],#[999998960297, 945816250180, 789139679550, 546947096845, 245484624960, -82580038461, -401696157123, -677282000000, -879474294636, -986362239974, -986362239974, -879474294636, -677282000000, -401696157123, -82580038461, 245484624960, 546947096845, 789139679550, 945816250180],#[999998960297, 789139679550, 245484624960, -401696157123, -879474294636, -986362239974, -677282000000, -82580038461, 546947096845, 945816250180, 945816250180, 546947096845, -82580038461, -677282000000, -986362239974, -879474294636, -401696157123, 245484624960, 789139679550],#[999998960297, 546947096845, -401696157123, -986362239974, -677282000000, 245484624960, 945816250180, 789139679550, -82580038461, -879474294636, -879474294636, -82580038461, 789139679550, 945816250180, 245484624960, -677282000000, -986362239974, -401696157123, 546947096845],#[999998960297, 245484624960, -879474294636, -677282000000, 546947096845, 945816250180, -82580038461, -986362239974, -401696157123, 789139679550, 789139679550, -401696157123, -986362239974, -82580038461, 945816250180, 546947096845, -677282000000, -879474294636, 245484624960],#[999998960297, -82580038461, -986362239974, 245484624960, 945816250180, -401696157123, -879474294636, 546947096845, 789139679550, -677282000000, -677282000000, 789139679550, 546947096845, -879474294636, -401696157123, 945816250180, 245484624960, -986362239974, -82580038461],#[999998960297, -401696157123, -677282000000, 945816250180, -82580038461, -879474294636, 789139679550, 245484624960, -986362239974, 546947096845, 546947096845, -986362239974, 245484624960, 789139679550, -879474294636, -82580038461, 945816250180, -677282000000, -401696157123],#[999998960297, -677282000000, -82580038461, 789139679550, -986362239974, 546947096845, 245484624960, -879474294636, 945816250180, -401696157123, -401696157123, 945816250180, -879474294636, 245484624960, 546947096845, -986362239974, 789139679550, -82580038461, -677282000000],#[999998960297, -879474294636, 546947096845, -82580038461, -401696157123, 789139679550, -986362239974, 945816250180, -677282000000, 245484624960, 245484624960, -677282000000, 945816250180, -986362239974, 789139679550, -401696157123, -82580038461, 546947096845, -879474294636],#[999998960297, -986362239974, 945816250180, -879474294636, 789139679550, -677282000000, 546947096845, -401696157123, 245484624960, -82580038461, -82580038461, 245484624960, -401696157123, 546947096845, -677282000000, 789139679550, -879474294636, 945816250180, -986362239974]]
def del_18_1_2_hi1 : Array (Array ℤ) := #[#[1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000],#[1000001127250, 945817540296, 789141042582, 546948969867, 245486279040, -82578437085, -401694450259, -677280537142, -879472659836, -986360296178, -986360296178, -879472659836, -677280537142, -401694450259, -82578437085, 245486279040, 546948969867, 789141042582, 945817540296],#[1000001127250, 789141042582, 245486279040, -401694450259, -879472659836, -986360296178, -677280537142, -82578437085, 546948969867, 945817540296, 945817540296, 546948969867, -82578437085, -677280537142, -986360296178, -879472659836, -401694450259, 245486279040, 789141042582],#[1000001127250, 546948969867, -401694450259, -986360296178, -677280537142, 245486279040, 945817540296, 789141042582, -82578437085, -879472659836, -879472659836, -82578437085, 789141042582, 945817540296, 245486279040, -677280537142, -986360296178, -401694450259, 546948969867],#[1000001127250, 245486279040, -879472659836, -677280537142, 546948969867, 945817540296, -82578437085, -986360296178, -401694450259, 789141042582, 789141042582, -401694450259, -986360296178, -82578437085, 945817540296, 546948969867, -677280537142, -879472659836, 245486279040],#[1000001127250, -82578437085, -986360296178, 245486279040, 945817540296, -401694450259, -879472659836, 546948969867, 789141042582, -677280537142, -677280537142, 789141042582, 546948969867, -879472659836, -401694450259, 945817540296, 245486279040, -986360296178, -82578437085],#[1000001127250, -401694450259, -677280537142, 945817540296, -82578437085, -879472659836, 789141042582, 245486279040, -986360296178, 546948969867, 546948969867, -986360296178, 245486279040, 789141042582, -879472659836, -82578437085, 945817540296, -677280537142, -401694450259],#[1000001127250, -677280537142, -82578437085, 789141042582, -986360296178, 546948969867, 245486279040, -879472659836, 945817540296, -401694450259, -401694450259, 945817540296, -879472659836, 245486279040, 546948969867, -986360296178, 789141042582, -82578437085, -677280537142],#[1000001127250, -879472659836, 546948969867, -82578437085, -401694450259, 789141042582, -986360296178, 945817540296, -677280537142, 245486279040, 245486279040, -677280537142, 945817540296, -986360296178, 789141042582, -401694450259, -82578437085, 546948969867, -879472659836],#[1000001127250, -986360296178, 945817540296, -879472659836, 789141042582, -677280537142, 546948969867, -401694450259, 245486279040, -82578437085, -82578437085, 245486279040, -401694450259, 546948969867, -677280537142, 789141042582, -879472659836, 945817540296, -986360296178]]
def del_18_1_2_coeffs : List (ℕ × ℕ × ℕ) := [(0,1,1363453),(0,2,637207),(0,3,88243),(0,5,117711),(0,6,247308),(0,7,345994),(1,0,892415),(1,1,1767256),(1,2,976454),(1,3,352039),(1,4,65889),(1,5,953629),(1,6,1299418),(1,7,365912),(1,8,482876),(1,9,736612),(2,0,96282),(2,1,139889),(2,4,1062541),(2,5,1221748),(2,6,1341966),(2,7,1845269),(2,8,1459964),(2,9,1375165),(3,0,514051),(3,1,644891),(3,2,16270),(3,4,184624),(3,5,761479),(3,6,1366397),(3,7,2044376),(3,8,2280293),(3,9,1237912),(4,0,1051683),(4,1,1995955),(4,2,1479194),(4,3,683406),(4,5,85634),(4,6,557776),(4,7,1075938),(4,8,981222),(4,9,1129771),(5,0,1139716),(5,1,1735911),(5,2,1858663),(5,3,1940378),(5,4,1153805),(5,7,211362),(5,8,517486),(6,1,1165164),(6,2,1532490),(6,3,1247335),(6,4,774301),(6,5,837785),(6,6,1022665),(6,7,793495),(6,8,72174),(6,9,567136),(7,0,122123),(7,2,542033),(7,3,299920),(7,4,258313),(7,5,710601),(7,6,859674),(7,7,1202904),(7,8,1819072),(7,9,2027125),(8,1,476799),(8,2,587616),(8,3,569819),(8,4,553606),(8,6,38634),(8,7,703045),(8,8,2228193),(8,9,2992438),(9,0,564667),(9,1,1103295),(9,2,1352969),(9,3,1640375),(9,4,899216),(9,5,793134),(9,8,651861),(9,9,1633893),(10,0,551061),(10,1,833359),(10,2,598068),(10,3,801189),(10,4,1224731),(10,5,371881),(10,6,54988)]
set_option maxRecDepth 2000 in
lemma del_18_1_2_idx : del_18_1_2_coeffs.all (fun t => decide (t.1 < del_18_1_2_c2.size ∧ t.2.1 < del_18_1_2_c1.size)) = true := by decide
set_option maxRecDepth 2000 in
lemma del_18_1_2_h1 : (decide (0 < (999872657574057924585314483996 : ℤ)) && decide (2 * (1 + ((82962729994148526656975031872500 : ℤ) / (999872657574057924585314483996 : ℤ)).toNat) ≤ 166) && decide ((del_18_1_2_coeffs.map fun t => (t.2.2 : ℤ) * (del_18_1_2_hi2.getD t.1 #[]).getD 0 0 * (del_18_1_2_hi1.getD t.2.1 #[]).getD 0 0).sum ≤ (82962729994148526656975031872500 : ℤ))) = true := by decide
set_option maxRecDepth 2000 in
lemma del_18_1_2_br2 : checkBracket1D 20 del_18_1_2_c2 del_18_1_2_s2 del_18_1_2_lo2 del_18_1_2_hi2 = true := by decide
set_option maxRecDepth 2000 in
lemma del_18_1_2_br1 : checkBracket1D 19 del_18_1_2_c1 del_18_1_2_s1 del_18_1_2_lo1 del_18_1_2_hi1 = true := by decide
set_option maxRecDepth 2000 in
lemma del_18_1_2_dx_0 : checkDelsarteOffDx 18 1 2 del_18_1_2_lo2 del_18_1_2_hi2 del_18_1_2_lo1 del_18_1_2_hi1 del_18_1_2_coeffs 999872657574057924585314483996 0 = true := by decide
set_option maxRecDepth 2000 in
lemma del_18_1_2_dx_1 : checkDelsarteOffDx 18 1 2 del_18_1_2_lo2 del_18_1_2_hi2 del_18_1_2_lo1 del_18_1_2_hi1 del_18_1_2_coeffs 999872657574057924585314483996 1 = true := by decide
set_option maxRecDepth 2000 in
lemma del_18_1_2_dx_2 : checkDelsarteOffDx 18 1 2 del_18_1_2_lo2 del_18_1_2_hi2 del_18_1_2_lo1 del_18_1_2_hi1 del_18_1_2_coeffs 999872657574057924585314483996 2 = true := by decide
set_option maxRecDepth 2000 in
lemma del_18_1_2_dx_3 : checkDelsarteOffDx 18 1 2 del_18_1_2_lo2 del_18_1_2_hi2 del_18_1_2_lo1 del_18_1_2_hi1 del_18_1_2_coeffs 999872657574057924585314483996 3 = true := by decide
set_option maxRecDepth 2000 in
lemma del_18_1_2_dx_4 : checkDelsarteOffDx 18 1 2 del_18_1_2_lo2 del_18_1_2_hi2 del_18_1_2_lo1 del_18_1_2_hi1 del_18_1_2_coeffs 999872657574057924585314483996 4 = true := by decide
set_option maxRecDepth 2000 in
lemma del_18_1_2_dx_5 : checkDelsarteOffDx 18 1 2 del_18_1_2_lo2 del_18_1_2_hi2 del_18_1_2_lo1 del_18_1_2_hi1 del_18_1_2_coeffs 999872657574057924585314483996 5 = true := by decide
set_option maxRecDepth 2000 in
lemma del_18_1_2_dx_6 : checkDelsarteOffDx 18 1 2 del_18_1_2_lo2 del_18_1_2_hi2 del_18_1_2_lo1 del_18_1_2_hi1 del_18_1_2_coeffs 999872657574057924585314483996 6 = true := by decide
set_option maxRecDepth 2000 in
lemma del_18_1_2_dx_7 : checkDelsarteOffDx 18 1 2 del_18_1_2_lo2 del_18_1_2_hi2 del_18_1_2_lo1 del_18_1_2_hi1 del_18_1_2_coeffs 999872657574057924585314483996 7 = true := by decide
set_option maxRecDepth 2000 in
lemma del_18_1_2_dx_8 : checkDelsarteOffDx 18 1 2 del_18_1_2_lo2 del_18_1_2_hi2 del_18_1_2_lo1 del_18_1_2_hi1 del_18_1_2_coeffs 999872657574057924585314483996 8 = true := by decide
set_option maxRecDepth 2000 in
lemma del_18_1_2_dx_9 : checkDelsarteOffDx 18 1 2 del_18_1_2_lo2 del_18_1_2_hi2 del_18_1_2_lo1 del_18_1_2_hi1 del_18_1_2_coeffs 999872657574057924585314483996 9 = true := by decide
set_option maxRecDepth 2000 in
lemma del_18_1_2_dx_10 : checkDelsarteOffDx 18 1 2 del_18_1_2_lo2 del_18_1_2_hi2 del_18_1_2_lo1 del_18_1_2_hi1 del_18_1_2_coeffs 999872657574057924585314483996 10 = true := by decide
set_option maxRecDepth 2000 in
lemma del_18_1_2_dx_11 : checkDelsarteOffDx 18 1 2 del_18_1_2_lo2 del_18_1_2_hi2 del_18_1_2_lo1 del_18_1_2_hi1 del_18_1_2_coeffs 999872657574057924585314483996 11 = true := by decide
set_option maxRecDepth 2000 in
lemma del_18_1_2_dx_12 : checkDelsarteOffDx 18 1 2 del_18_1_2_lo2 del_18_1_2_hi2 del_18_1_2_lo1 del_18_1_2_hi1 del_18_1_2_coeffs 999872657574057924585314483996 12 = true := by decide
set_option maxRecDepth 2000 in
lemma del_18_1_2_dx_13 : checkDelsarteOffDx 18 1 2 del_18_1_2_lo2 del_18_1_2_hi2 del_18_1_2_lo1 del_18_1_2_hi1 del_18_1_2_coeffs 999872657574057924585314483996 13 = true := by decide
set_option maxRecDepth 2000 in
lemma del_18_1_2_dx_14 : checkDelsarteOffDx 18 1 2 del_18_1_2_lo2 del_18_1_2_hi2 del_18_1_2_lo1 del_18_1_2_hi1 del_18_1_2_coeffs 999872657574057924585314483996 14 = true := by decide
set_option maxRecDepth 2000 in
lemma del_18_1_2_dx_15 : checkDelsarteOffDx 18 1 2 del_18_1_2_lo2 del_18_1_2_hi2 del_18_1_2_lo1 del_18_1_2_hi1 del_18_1_2_coeffs 999872657574057924585314483996 15 = true := by decide
set_option maxRecDepth 2000 in
lemma del_18_1_2_dx_16 : checkDelsarteOffDx 18 1 2 del_18_1_2_lo2 del_18_1_2_hi2 del_18_1_2_lo1 del_18_1_2_hi1 del_18_1_2_coeffs 999872657574057924585314483996 16 = true := by decide
set_option maxRecDepth 2000 in
lemma del_18_1_2_dx_17 : checkDelsarteOffDx 18 1 2 del_18_1_2_lo2 del_18_1_2_hi2 del_18_1_2_lo1 del_18_1_2_hi1 del_18_1_2_coeffs 999872657574057924585314483996 17 = true := by decide
set_option maxRecDepth 2000 in
lemma del_18_1_2_dx_18 : checkDelsarteOffDx 18 1 2 del_18_1_2_lo2 del_18_1_2_hi2 del_18_1_2_lo1 del_18_1_2_hi1 del_18_1_2_coeffs 999872657574057924585314483996 18 = true := by decide
set_option maxRecDepth 2000 in
lemma del_18_1_2_dx_19 : checkDelsarteOffDx 18 1 2 del_18_1_2_lo2 del_18_1_2_hi2 del_18_1_2_lo1 del_18_1_2_hi1 del_18_1_2_coeffs 999872657574057924585314483996 19 = true := by decide
set_option maxHeartbeats 1000000 in
lemma del_18_1_2_ok : checkDelsarteCert 18 1 2 del_18_1_2_c2 del_18_1_2_s2 del_18_1_2_lo2 del_18_1_2_hi2 del_18_1_2_c1 del_18_1_2_s1 del_18_1_2_lo1 del_18_1_2_hi1 del_18_1_2_coeffs 82962729994148526656975031872500 999872657574057924585314483996 166 = true := by
  apply checkDelsarteCert_of_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ del_18_1_2_h1 del_18_1_2_br2 del_18_1_2_br1
  intro dx hdx; interval_cases dx
  · exact del_18_1_2_dx_0
  · exact del_18_1_2_dx_1
  · exact del_18_1_2_dx_2
  · exact del_18_1_2_dx_3
  · exact del_18_1_2_dx_4
  · exact del_18_1_2_dx_5
  · exact del_18_1_2_dx_6
  · exact del_18_1_2_dx_7
  · exact del_18_1_2_dx_8
  · exact del_18_1_2_dx_9
  · exact del_18_1_2_dx_10
  · exact del_18_1_2_dx_11
  · exact del_18_1_2_dx_12
  · exact del_18_1_2_dx_13
  · exact del_18_1_2_dx_14
  · exact del_18_1_2_dx_15
  · exact del_18_1_2_dx_16
  · exact del_18_1_2_dx_17
  · exact del_18_1_2_dx_18
  · exact del_18_1_2_dx_19
def del_20_1_2_c2 : Array (Array ℤ) := #[#[100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000],#[100000, 95949, 84125, 65486, 41542, 14231, -14231, -41542, -65486, -84125, -95949, -100000, -95949, -84125, -65486, -41542, -14231, 14231, 41542, 65486, 84125, 95949],#[100000, 84125, 41542, -14231, -65486, -95949, -95949, -65486, -14231, 41542, 84125, 100000, 84125, 41542, -14231, -65486, -95949, -95949, -65486, -14231, 41542, 84125],#[100000, 65486, -14231, -84125, -95949, -41542, 41542, 95949, 84125, 14231, -65486, -100000, -65486, 14231, 84125, 95949, 41542, -41542, -95949, -84125, -14231, 65486],#[100000, 41542, -65486, -95949, -14231, 84125, 84125, -14231, -95949, -65486, 41542, 100000, 41542, -65486, -95949, -14231, 84125, 84125, -14231, -95949, -65486, 41542],#[100000, 14231, -95949, -41542, 84125, 65486, -65486, -84125, 41542, 95949, -14231, -100000, -14231, 95949, 41542, -84125, -65486, 65486, 84125, -41542, -95949, 14231],#[100000, -14231, -95949, 41542, 84125, -65486, -65486, 84125, 41542, -95949, -14231, 100000, -14231, -95949, 41542, 84125, -65486, -65486, 84125, 41542, -95949, -14231],#[100000, -41542, -65486, 95949, -14231, -84125, 84125, 14231, -95949, 65486, 41542, -100000, 41542, 65486, -95949, 14231, 84125, -84125, -14231, 95949, -65486, -41542],#[100000, -65486, -14231, 84125, -95949, 41542, 41542, -95949, 84125, -14231, -65486, 100000, -65486, -14231, 84125, -95949, 41542, 41542, -95949, 84125, -14231, -65486],#[100000, -84125, 41542, 14231, -65486, 95949, -95949, 65486, -14231, -41542, 84125, -100000, 84125, -41542, -14231, 65486, -95949, 95949, -65486, 14231, 41542, -84125],#[100000, -95949, 84125, -65486, 41542, -14231, -14231, 41542, -65486, 84125, -95949, 100000, -95949, 84125, -65486, 41542, -14231, -14231, 41542, -65486, 84125, -95949],#[100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000, 100000, -100000]]
def del_20_1_2_s2 : Array (Array ℤ) := #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],#[0, 28173, 54064, 75575, 90963, 98982, 98982, 90963, 75575, 54064, 28173, 0, -28173, -54064, -75575, -90963, -98982, -98982, -90963, -75575, -54064, -28173],#[0, 54064, 90963, 98982, 75575, 28173, -28173, -75575, -98982, -90963, -54064, 0, 54064, 90963, 98982, 75575, 28173, -28173, -75575, -98982, -90963, -54064],#[0, 75575, 98982, 54064, -28173, -90963, -90963, -28173, 54064, 98982, 75575, 0, -75575, -98982, -54064, 28173, 90963, 90963, 28173, -54064, -98982, -75575],#[0, 90963, 75575, -28173, -98982, -54064, 54064, 98982, 28173, -75575, -90963, 0, 90963, 75575, -28173, -98982, -54064, 54064, 98982, 28173, -75575, -90963],#[0, 98982, 28173, -90963, -54064, 75575, 75575, -54064, -90963, 28173, 98982, 0, -98982, -28173, 90963, 54064, -75575, -75575, 54064, 90963, -28173, -98982],#[0, 98982, -28173, -90963, 54064, 75575, -75575, -54064, 90963, 28173, -98982, 0, 98982, -28173, -90963, 54064, 75575, -75575, -54064, 90963, 28173, -98982],#[0, 90963, -75575, -28173, 98982, -54064, -54064, 98982, -28173, -75575, 90963, 0, -90963, 75575, 28173, -98982, 54064, 54064, -98982, 28173, 75575, -90963],#[0, 75575, -98982, 54064, 28173, -90963, 90963, -28173, -54064, 98982, -75575, 0, 75575, -98982, 54064, 28173, -90963, 90963, -28173, -54064, 98982, -75575],#[0, 54064, -90963, 98982, -75575, 28173, 28173, -75575, 98982, -90963, 54064, 0, -54064, 90963, -98982, 75575, -28173, -28173, 75575, -98982, 90963, -54064],#[0, 28173, -54064, 75575, -90963, 98982, -98982, 90963, -75575, 54064, -28173, 0, 28173, -54064, 75575, -90963, 98982, -98982, 90963, -75575, 54064, -28173],#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def del_20_1_2_lo2 : Array (Array ℤ) := #[#[10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000],#[9999928530, 9594854697, 8412490689, 6548529605, 4154070105, 1423100000, -1423212759, -4154200000, -6548633384, -8412544382, -9594948137, -10000005133, -9594948137, -8412544382, -6548633384, -4154200000, -1423212759, 1423100000, 4154070105, 6548529605, 8412490689, 9594854697],#[9999928530, 8412490689, 4154070105, -1423212759, -6548633384, -9594948137, -9594948137, -6548633384, -1423212759, 4154070105, 8412490689, 9999928530, 8412490689, 4154070105, -1423212759, -6548633384, -9594948137, -9594948137, -6548633384, -1423212759, 4154070105, 8412490689],#[9999928530, 6548529605, -1423212759, -8412544382, -9594948137, -4154200000, 4154070105, 9594854697, 8412490689, 1423100000, -6548633384, -10000005133, -6548633384, 1423100000, 8412490689, 9594854697, 4154070105, -4154200000, -9594948137, -8412544382, -1423212759, 6548529605],#[9999928530, 4154070105, -6548633384, -9594948137, -1423212759, 8412490689, 8412490689, -1423212759, -9594948137, -6548633384, 4154070105, 9999928530, 4154070105, -6548633384, -9594948137, -1423212759, 8412490689, 8412490689, -1423212759, -9594948137, -6548633384, 4154070105],#[9999928530, 1423100000, -9594948137, -4154200000, 8412490689, 6548529605, -6548633384, -8412544382, 4154070105, 9594854697, -1423212759, -10000005133, -1423212759, 9594854697, 4154070105, -8412544382, -6548633384, 6548529605, 8412490689, -4154200000, -9594948137, 1423100000],#[9999928530, -1423212759, -9594948137, 4154070105, 8412490689, -6548633384, -6548633384, 8412490689, 4154070105, -9594948137, -1423212759, 9999928530, -1423212759, -9594948137, 4154070105, 8412490689, -6548633384, -6548633384, 8412490689, 4154070105, -9594948137, -1423212759],#[9999928530, -4154200000, -6548633384, 9594854697, -1423212759, -8412544382, 8412490689, 1423100000, -9594948137, 6548529605, 4154070105, -10000005133, 4154070105, 6548529605, -9594948137, 1423100000, 8412490689, -8412544382, -1423212759, 9594854697, -6548633384, -4154200000],#[9999928530, -6548633384, -1423212759, 8412490689, -9594948137, 4154070105, 4154070105, -9594948137, 8412490689, -1423212759, -6548633384, 9999928530, -6548633384, -1423212759, 8412490689, -9594948137, 4154070105, 4154070105, -9594948137, 8412490689, -1423212759, -6548633384],#[9999928530, -8412544382, 4154070105, 1423100000, -6548633384, 9594854697, -9594948137, 6548529605, -1423212759, -4154200000, 8412490689, -10000005133, 8412490689, -4154200000, -1423212759, 6548529605, -9594948137, 9594854697, -6548633384, 1423100000, 4154070105, -8412544382],#[9999928530, -9594948137, 8412490689, -6548633384, 4154070105, -1423212759, -1423212759, 4154070105, -6548633384, 8412490689, -9594948137, 9999928530, -9594948137, 8412490689, -6548633384, 4154070105, -1423212759, -1423212759, 4154070105, -6548633384, 8412490689, -9594948137],#[10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000]]
def del_20_1_2_hi2 : Array (Array ℤ) := #[#[10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000],#[10000005133, 9594948137, 8412544382, 6548633384, 4154200000, 1423212759, -1423100000, -4154070105, -6548529605, -8412490689, -9594854697, -9999928530, -9594854697, -8412490689, -6548529605, -4154070105, -1423100000, 1423212759, 4154200000, 6548633384, 8412544382, 9594948137],#[10000005133, 8412544382, 4154200000, -1423100000, -6548529605, -9594854697, -9594854697, -6548529605, -1423100000, 4154200000, 8412544382, 10000005133, 8412544382, 4154200000, -1423100000, -6548529605, -9594854697, -9594854697, -6548529605, -1423100000, 4154200000, 8412544382],#[10000005133, 6548633384, -1423100000, -8412490689, -9594854697, -4154070105, 4154200000, 9594948137, 8412544382, 1423212759, -6548529605, -9999928530, -6548529605, 1423212759, 8412544382, 9594948137, 4154200000, -4154070105, -9594854697, -8412490689, -1423100000, 6548633384],#[10000005133, 4154200000, -6548529605, -9594854697, -1423100000, 8412544382, 8412544382, -1423100000, -9594854697, -6548529605, 4154200000, 10000005133, 4154200000, -6548529605, -9594854697, -1423100000, 8412544382, 8412544382, -1423100000, -9594854697, -6548529605, 4154200000],#[10000005133, 1423212759, -9594854697, -4154070105, 8412544382, 6548633384, -6548529605, -8412490689, 4154200000, 9594948137, -1423100000, -9999928530, -1423100000, 9594948137, 4154200000, -8412490689, -6548529605, 6548633384, 8412544382, -4154070105, -9594854697, 1423212759],#[10000005133, -1423100000, -9594854697, 4154200000, 8412544382, -6548529605, -6548529605, 8412544382, 4154200000, -9594854697, -1423100000, 10000005133, -1423100000, -9594854697, 4154200000, 8412544382, -6548529605, -6548529605, 8412544382, 4154200000, -9594854697, -1423100000],#[10000005133, -4154070105, -6548529605, 9594948137, -1423100000, -8412490689, 8412544382, 1423212759, -9594854697, 6548633384, 4154200000, -9999928530, 4154200000, 6548633384, -9594854697, 1423212759, 8412544382, -8412490689, -1423100000, 9594948137, -6548529605, -4154070105],#[10000005133, -6548529605, -1423100000, 8412544382, -9594854697, 4154200000, 4154200000, -9594854697, 8412544382, -1423100000, -6548529605, 10000005133, -6548529605, -1423100000, 8412544382, -9594854697, 4154200000, 4154200000, -9594854697, 8412544382, -1423100000, -6548529605],#[10000005133, -8412490689, 4154200000, 1423212759, -6548529605, 9594948137, -9594854697, 6548633384, -1423100000, -4154070105, 8412544382, -9999928530, 8412544382, -4154070105, -1423100000, 6548633384, -9594854697, 9594948137, -6548529605, 1423212759, 4154200000, -8412490689],#[10000005133, -9594854697, 8412544382, -6548529605, 4154200000, -1423100000, -1423100000, 4154200000, -6548529605, 8412544382, -9594854697, 10000005133, -9594854697, 8412544382, -6548529605, 4154200000, -1423100000, -1423100000, 4154200000, -6548529605, 8412544382, -9594854697],#[10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000, 10000000000, -10000000000]]
def del_20_1_2_c1 : Array (Array ℤ) := #[#[100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000],#[100000, 95557, 82624, 62349, 36534, 7473, -22252, -50000, -73305, -90097, -98883, -98883, -90097, -73305, -50000, -22252, 7473, 36534, 62349, 82624, 95557],#[100000, 82624, 36534, -22252, -73305, -98883, -90097, -50000, 7473, 62349, 95557, 95557, 62349, 7473, -50000, -90097, -98883, -73305, -22252, 36534, 82624],#[100000, 62349, -22252, -90097, -90097, -22252, 62349, 100000, 62349, -22252, -90097, -90097, -22252, 62349, 100000, 62349, -22252, -90097, -90097, -22252, 62349],#[100000, 36534, -73305, -90097, 7473, 95557, 62349, -50000, -98883, -22252, 82624, 82624, -22252, -98883, -50000, 62349, 95557, 7473, -90097, -73305, 36534],#[100000, 7473, -98883, -22252, 95557, 36534, -90097, -50000, 82624, 62349, -73305, -73305, 62349, 82624, -50000, -90097, 36534, 95557, -22252, -98883, 7473],#[100000, -22252, -90097, 62349, 62349, -90097, -22252, 100000, -22252, -90097, 62349, 62349, -90097, -22252, 100000, -22252, -90097, 62349, 62349, -90097, -22252],#[100000, -50000, -50000, 100000, -50000, -50000, 100000, -50000, -50000, 100000, -50000, -50000, 100000, -50000, -50000, 100000, -50000, -50000, 100000, -50000, -50000],#[100000, -73305, 7473, 62349, -98883, 82624, -22252, -50000, 95557, -90097, 36534, 36534, -90097, 95557, -50000, -22252, 82624, -98883, 62349, 7473, -73305],#[100000, -90097, 62349, -22252, -22252, 62349, -90097, 100000, -90097, 62349, -22252, -22252, 62349, -90097, 100000, -90097, 62349, -22252, -22252, 62349, -90097],#[100000, -98883, 95557, -90097, 82624, -73305, 62349, -50000, 36534, -22252, 7473, 7473, -22252, 36534, -50000, 62349, -73305, 82624, -90097, 95557, -98883]]
def del_20_1_2_s1 : Array (Array ℤ) := #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],#[0, 29476, 56332, 78183, 93087, 99720, 97493, 86603, 68017, 43388, 14904, -14904, -43388, -68017, -86603, -97493, -99720, -93087, -78183, -56332, -29476],#[0, 56332, 93087, 97493, 68017, 14904, -43388, -86603, -99720, -78183, -29476, 29476, 78183, 99720, 86603, 43388, -14904, -68017, -97493, -93087, -56332],#[0, 78183, 97493, 43388, -43388, -97493, -78183, 0, 78183, 97493, 43388, -43388, -97493, -78183, 0, 78183, 97493, 43388, -43388, -97493, -78183],#[0, 93087, 68017, -43388, -99720, -29476, 78183, 86603, -14904, -97493, -56332, 56332, 97493, 14904, -86603, -78183, 29476, 99720, 43388, -68017, -93087],#[0, 99720, 14904, -97493, -29476, 93087, 43388, -86603, -56332, 78183, 68017, -68017, -78183, 56332, 86603, -43388, -93087, 29476, 97493, -14904, -99720],#[0, 97493, -43388, -78183, 78183, 43388, -97493, 0, 97493, -43388, -78183, 78183, 43388, -97493, 0, 97493, -43388, -78183, 78183, 43388, -97493],#[0, 86603, -86603, 0, 86603, -86603, 0, 86603, -86603, 0, 86603, -86603, 0, 86603, -86603, 0, 86603, -86603, 0, 86603, -86603],#[0, 68017, -99720, 78183, -14904, -56332, 97493, -86603, 29476, 43388, -93087, 93087, -43388, -29476, 86603, -97493, 56332, 14904, -78183, 99720, -68017],#[0, 43388, -78183, 97493, -97493, 78183, -43388, 0, 43388, -78183, 97493, -97493, 78183, -43388, 0, 43388, -78183, 97493, -97493, 78183, -43388],#[0, 14904, -29476, 43388, -56332, 68017, -78183, 86603, -93087, 97493, -99720, 99720, -97493, 93087, -86603, 78183, -68017, 56332, -43388, 29476, -14904]]
def del_20_1_2_lo1 : Array (Array ℤ) := #[#[10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000],#[9999922725, 9555654222, 8262305673, 6234846975, 3653356479, 747247026, -2225253849, -5000079609, -7330586279, -9009733545, -9888332349, -9888332349, -9009733545, -7330586279, -5000079609, -2225253849, 747247026, 3653356479, 6234846975, 8262305673, 9555654222],#[9999922725, 8262305673, 3653356479, -2225253849, -7330586279, -9888332349, -9009733545, -5000079609, 747247026, 6234846975, 9555654222, 9555654222, 6234846975, 747247026, -5000079609, -9009733545, -9888332349, -7330586279, -2225253849, 3653356479, 8262305673],#[9999979290, 6234864728, -2225253849, -9009733545, -9009733545, -2225253849, 6234864728, 9999979290, 6234864728, -2225253849, -9009733545, -9009733545, -2225253849, 6234864728, 9999979290, 6234864728, -2225253849, -9009733545, -9009733545, -2225253849, 6234864728],#[9999922725, 3653356479, -7330586279, -9009733545, 747247026, 9555654222, 6234846975, -5000079609, -9888332349, -2225253849, 8262305673, 8262305673, -2225253849, -9888332349, -5000079609, 6234846975, 9555654222, 747247026, -9009733545, -7330586279, 3653356479],#[9999922725, 747247026, -9888332349, -2225253849, 9555654222, 3653356479, -9009733545, -5000079609, 8262305673, 6234846975, -7330586279, -7330586279, 6234846975, 8262305673, -5000079609, -9009733545, 3653356479, 9555654222, -2225253849, -9888332349, 747247026],#[9999979290, -2225253849, -9009733545, 6234864728, 6234864728, -9009733545, -2225253849, 9999979290, -2225253849, -9009733545, 6234864728, 6234864728, -9009733545, -2225253849, 9999979290, -2225253849, -9009733545, 6234864728, 6234864728, -9009733545, -2225253849],#[10000000000, -5000079609, -5000079609, 10000000000, -5000079609, -5000079609, 10000000000, -5000079609, -5000079609, 10000000000, -5000079609, -5000079609, 10000000000, -5000079609, -5000079609, 10000000000, -5000079609, -5000079609, 10000000000, -5000079609, -5000079609],#[9999922725, -7330586279, 747247026, 6234846975, -9888332349, 8262305673, -2225253849, -5000079609, 9555654222, -9009733545, 3653356479, 3653356479, -9009733545, 9555654222, -5000079609, -2225253849, 8262305673, -9888332349, 6234846975, 747247026, -7330586279],#[9999979290, -9009733545, 6234864728, -2225253849, -2225253849, 6234864728, -9009733545, 9999979290, -9009733545, 6234864728, -2225253849, -2225253849, 6234864728, -9009733545, 9999979290, -9009733545, 6234864728, -2225253849, -2225253849, 6234864728, -9009733545],#[9999922725, -9888332349, 9555654222, -9009733545, 8262305673, -7330586279, 6234846975, -5000079609, 3653356479, -2225253849, 747247026, 747247026, -2225253849, 3653356479, -5000079609, 6234846975, -7330586279, 8262305673, -9009733545, 9555654222, -9888332349]]
def del_20_1_2_hi1 : Array (Array ℤ) := #[#[10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000, 10000000000],#[10000079609, 9555786279, 8262406899, 6234950865, 3653444181, 747369304, -2225139972, -4999936793, -7330456413, -9009617058, -9888232671, -9888232671, -9009617058, -7330456413, -4999936793, -2225139972, 747369304, 3653444181, 6234950865, 8262406899, 9555786279],#[10000079609, 8262406899, 3653444181, -2225139972, -7330456413, -9888232671, -9009617058, -4999936793, 747369304, 6234950865, 9555786279, 9555786279, 6234950865, 747369304, -4999936793, -9009617058, -9888232671, -7330456413, -2225139972, 3653444181, 8262406899],#[10000036553, 6234950865, -2225183688, -9009661857, -9009661857, -2225183688, 6234950865, 10000036553, 6234950865, -2225183688, -9009661857, -9009661857, -2225183688, 6234950865, 10000036553, 6234950865, -2225183688, -9009661857, -9009661857, -2225183688, 6234950865],#[10000079609, 3653444181, -7330456413, -9009617058, 747369304, 9555786279, 6234950865, -4999936793, -9888232671, -2225139972, 8262406899, 8262406899, -2225139972, -9888232671, -4999936793, 6234950865, 9555786279, 747369304, -9009617058, -7330456413, 3653444181],#[10000079609, 747369304, -9888232671, -2225139972, 9555786279, 3653444181, -9009617058, -4999936793, 8262406899, 6234950865, -7330456413, -7330456413, 6234950865, 8262406899, -4999936793, -9009617058, 3653444181, 9555786279, -2225139972, -9888232671, 747369304],#[10000036553, -2225183688, -9009661857, 6234950865, 6234950865, -9009661857, -2225183688, 10000036553, -2225183688, -9009661857, 6234950865, 6234950865, -9009661857, -2225183688, 10000036553, -2225183688, -9009661857, 6234950865, 6234950865, -9009661857, -2225183688],#[10000079609, -5000000000, -5000000000, 10000079609, -5000000000, -5000000000, 10000079609, -5000000000, -5000000000, 10000079609, -5000000000, -5000000000, 10000079609, -5000000000, -5000000000, 10000079609, -5000000000, -5000000000, 10000079609, -5000000000, -5000000000],#[10000079609, -7330456413, 747369304, 6234950865, -9888232671, 8262406899, -2225139972, -4999936793, 9555786279, -9009617058, 3653444181, 3653444181, -9009617058, 9555786279, -4999936793, -2225139972, 8262406899, -9888232671, 6234950865, 747369304, -7330456413],#[10000036553, -9009661857, 6234950865, -2225183688, -2225183688, 6234950865, -9009661857, 10000036553, -9009661857, 6234950865, -2225183688, -2225183688, 6234950865, -9009661857, 10000036553, -9009661857, 6234950865, -2225183688, -2225183688, 6234950865, -9009661857],#[10000079609, -9888232671, 9555786279, -9009617058, 8262406899, -7330456413, 6234950865, -4999936793, 3653444181, -2225139972, 747369304, 747369304, -2225139972, 3653444181, -4999936793, 6234950865, -7330456413, 8262406899, -9009617058, 9555786279, -9888232671]]
def del_20_1_2_coeffs : List (ℕ × ℕ × ℕ) := [(0,1,99343),(0,3,3883),(0,5,41690),(0,6,26003),(0,7,85509),(0,9,13619),(0,10,1282),(1,0,96720),(1,1,162809),(1,2,43804),(1,4,43360),(1,5,72333),(1,6,208417),(1,7,30626),(1,8,43961),(1,10,101981),(2,0,19053),(2,1,47471),(2,2,70768),(2,4,101238),(2,5,194218),(2,6,86152),(2,7,134178),(2,8,36715),(2,9,120662),(2,10,135262),(3,0,22265),(3,1,105726),(3,2,41622),(3,3,39370),(3,4,34600),(3,5,102680),(3,6,136548),(3,7,128047),(3,8,262687),(3,9,148929),(3,10,47487),(4,0,75020),(4,1,100563),(4,2,181422),(4,3,73224),(4,5,15140),(4,6,120231),(4,7,175965),(4,8,159169),(4,9,140561),(4,10,49685),(5,0,59621),(5,1,135999),(5,2,108865),(5,3,235034),(5,4,128323),(5,6,4886),(5,7,98655),(5,8,92345),(5,9,80523),(5,10,50012),(6,1,56268),(6,2,172700),(6,3,201323),(6,4,187450),(6,7,72514),(6,8,115954),(6,9,40368),(7,1,28951),(7,2,131997),(7,3,97447),(7,4,13236),(7,5,65819),(7,6,57259),(7,7,170959),(7,8,122906),(7,9,26105),(7,10,35181),(8,1,59288),(8,2,20191),(8,3,42439),(8,4,57535),(8,5,75638),(8,6,89618),(8,8,133762),(8,9,171911),(8,10,120496),(9,0,15145),(9,2,122489),(9,3,91318),(9,4,111189),(9,5,110734),(9,6,22648),(9,9,210504),(9,10,211093),(10,0,34880),(10,1,147276),(10,2,46719),(10,3,154253),(10,4,163883),(10,5,114186),(10,6,136053),(10,9,38183),(10,10,201393),(11,0,81166),(11,1,56489),(11,2,39561),(11,3,16280),(11,4,91553),(11,5,128805),(11,6,37249),(11,7,46052),(11,10,51934)]
set_option maxRecDepth 2000 in
lemma del_20_1_2_idx : del_20_1_2_coeffs.all (fun t => decide (t.1 < del_20_1_2_c2.size ∧ t.2.1 < del_20_1_2_c1.size)) = true := by decide
set_option maxRecDepth 2000 in
lemma del_20_1_2_h1 : (decide (0 < (9990479893837338298778069 : ℤ)) && decide (2 * (1 + ((1002467995292185585095359765 : ℤ) / (9990479893837338298778069 : ℤ)).toNat) ≤ 202) && decide ((del_20_1_2_coeffs.map fun t => (t.2.2 : ℤ) * (del_20_1_2_hi2.getD t.1 #[]).getD 0 0 * (del_20_1_2_hi1.getD t.2.1 #[]).getD 0 0).sum ≤ (1002467995292185585095359765 : ℤ))) = true := by decide
set_option maxRecDepth 2000 in
lemma del_20_1_2_br2 : checkBracket1D 22 del_20_1_2_c2 del_20_1_2_s2 del_20_1_2_lo2 del_20_1_2_hi2 = true := by decide
set_option maxRecDepth 2000 in
lemma del_20_1_2_br1 : checkBracket1D 21 del_20_1_2_c1 del_20_1_2_s1 del_20_1_2_lo1 del_20_1_2_hi1 = true := by decide
set_option maxRecDepth 2000 in
lemma del_20_1_2_dx_0 : checkDelsarteOffDx 20 1 2 del_20_1_2_lo2 del_20_1_2_hi2 del_20_1_2_lo1 del_20_1_2_hi1 del_20_1_2_coeffs 9990479893837338298778069 0 = true := by decide
set_option maxRecDepth 2000 in
lemma del_20_1_2_dx_1 : checkDelsarteOffDx 20 1 2 del_20_1_2_lo2 del_20_1_2_hi2 del_20_1_2_lo1 del_20_1_2_hi1 del_20_1_2_coeffs 9990479893837338298778069 1 = true := by decide
set_option maxRecDepth 2000 in
lemma del_20_1_2_dx_2 : checkDelsarteOffDx 20 1 2 del_20_1_2_lo2 del_20_1_2_hi2 del_20_1_2_lo1 del_20_1_2_hi1 del_20_1_2_coeffs 9990479893837338298778069 2 = true := by decide
set_option maxRecDepth 2000 in
lemma del_20_1_2_dx_3 : checkDelsarteOffDx 20 1 2 del_20_1_2_lo2 del_20_1_2_hi2 del_20_1_2_lo1 del_20_1_2_hi1 del_20_1_2_coeffs 9990479893837338298778069 3 = true := by decide
set_option maxRecDepth 2000 in
lemma del_20_1_2_dx_4 : checkDelsarteOffDx 20 1 2 del_20_1_2_lo2 del_20_1_2_hi2 del_20_1_2_lo1 del_20_1_2_hi1 del_20_1_2_coeffs 9990479893837338298778069 4 = true := by decide
set_option maxRecDepth 2000 in
lemma del_20_1_2_dx_5 : checkDelsarteOffDx 20 1 2 del_20_1_2_lo2 del_20_1_2_hi2 del_20_1_2_lo1 del_20_1_2_hi1 del_20_1_2_coeffs 9990479893837338298778069 5 = true := by decide
set_option maxRecDepth 2000 in
lemma del_20_1_2_dx_6 : checkDelsarteOffDx 20 1 2 del_20_1_2_lo2 del_20_1_2_hi2 del_20_1_2_lo1 del_20_1_2_hi1 del_20_1_2_coeffs 9990479893837338298778069 6 = true := by decide
set_option maxRecDepth 2000 in
lemma del_20_1_2_dx_7 : checkDelsarteOffDx 20 1 2 del_20_1_2_lo2 del_20_1_2_hi2 del_20_1_2_lo1 del_20_1_2_hi1 del_20_1_2_coeffs 9990479893837338298778069 7 = true := by decide
set_option maxRecDepth 2000 in
lemma del_20_1_2_dx_8 : checkDelsarteOffDx 20 1 2 del_20_1_2_lo2 del_20_1_2_hi2 del_20_1_2_lo1 del_20_1_2_hi1 del_20_1_2_coeffs 9990479893837338298778069 8 = true := by decide
set_option maxRecDepth 2000 in
lemma del_20_1_2_dx_9 : checkDelsarteOffDx 20 1 2 del_20_1_2_lo2 del_20_1_2_hi2 del_20_1_2_lo1 del_20_1_2_hi1 del_20_1_2_coeffs 9990479893837338298778069 9 = true := by decide
set_option maxRecDepth 2000 in
lemma del_20_1_2_dx_10 : checkDelsarteOffDx 20 1 2 del_20_1_2_lo2 del_20_1_2_hi2 del_20_1_2_lo1 del_20_1_2_hi1 del_20_1_2_coeffs 9990479893837338298778069 10 = true := by decide
set_option maxRecDepth 2000 in
lemma del_20_1_2_dx_11 : checkDelsarteOffDx 20 1 2 del_20_1_2_lo2 del_20_1_2_hi2 del_20_1_2_lo1 del_20_1_2_hi1 del_20_1_2_coeffs 9990479893837338298778069 11 = true := by decide
set_option maxRecDepth 2000 in
lemma del_20_1_2_dx_12 : checkDelsarteOffDx 20 1 2 del_20_1_2_lo2 del_20_1_2_hi2 del_20_1_2_lo1 del_20_1_2_hi1 del_20_1_2_coeffs 9990479893837338298778069 12 = true := by decide
set_option maxRecDepth 2000 in
lemma del_20_1_2_dx_13 : checkDelsarteOffDx 20 1 2 del_20_1_2_lo2 del_20_1_2_hi2 del_20_1_2_lo1 del_20_1_2_hi1 del_20_1_2_coeffs 9990479893837338298778069 13 = true := by decide
set_option maxRecDepth 2000 in
lemma del_20_1_2_dx_14 : checkDelsarteOffDx 20 1 2 del_20_1_2_lo2 del_20_1_2_hi2 del_20_1_2_lo1 del_20_1_2_hi1 del_20_1_2_coeffs 9990479893837338298778069 14 = true := by decide
set_option maxRecDepth 2000 in
lemma del_20_1_2_dx_15 : checkDelsarteOffDx 20 1 2 del_20_1_2_lo2 del_20_1_2_hi2 del_20_1_2_lo1 del_20_1_2_hi1 del_20_1_2_coeffs 9990479893837338298778069 15 = true := by decide
set_option maxRecDepth 2000 in
lemma del_20_1_2_dx_16 : checkDelsarteOffDx 20 1 2 del_20_1_2_lo2 del_20_1_2_hi2 del_20_1_2_lo1 del_20_1_2_hi1 del_20_1_2_coeffs 9990479893837338298778069 16 = true := by decide
set_option maxRecDepth 2000 in
lemma del_20_1_2_dx_17 : checkDelsarteOffDx 20 1 2 del_20_1_2_lo2 del_20_1_2_hi2 del_20_1_2_lo1 del_20_1_2_hi1 del_20_1_2_coeffs 9990479893837338298778069 17 = true := by decide
set_option maxRecDepth 2000 in
lemma del_20_1_2_dx_18 : checkDelsarteOffDx 20 1 2 del_20_1_2_lo2 del_20_1_2_hi2 del_20_1_2_lo1 del_20_1_2_hi1 del_20_1_2_coeffs 9990479893837338298778069 18 = true := by decide
set_option maxRecDepth 2000 in
lemma del_20_1_2_dx_19 : checkDelsarteOffDx 20 1 2 del_20_1_2_lo2 del_20_1_2_hi2 del_20_1_2_lo1 del_20_1_2_hi1 del_20_1_2_coeffs 9990479893837338298778069 19 = true := by decide
set_option maxRecDepth 2000 in
lemma del_20_1_2_dx_20 : checkDelsarteOffDx 20 1 2 del_20_1_2_lo2 del_20_1_2_hi2 del_20_1_2_lo1 del_20_1_2_hi1 del_20_1_2_coeffs 9990479893837338298778069 20 = true := by decide
set_option maxRecDepth 2000 in
lemma del_20_1_2_dx_21 : checkDelsarteOffDx 20 1 2 del_20_1_2_lo2 del_20_1_2_hi2 del_20_1_2_lo1 del_20_1_2_hi1 del_20_1_2_coeffs 9990479893837338298778069 21 = true := by decide
set_option maxHeartbeats 1000000 in
lemma del_20_1_2_ok : checkDelsarteCert 20 1 2 del_20_1_2_c2 del_20_1_2_s2 del_20_1_2_lo2 del_20_1_2_hi2 del_20_1_2_c1 del_20_1_2_s1 del_20_1_2_lo1 del_20_1_2_hi1 del_20_1_2_coeffs 1002467995292185585095359765 9990479893837338298778069 202 = true := by
  apply checkDelsarteCert_of_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ del_20_1_2_h1 del_20_1_2_br2 del_20_1_2_br1
  intro dx hdx; interval_cases dx
  · exact del_20_1_2_dx_0
  · exact del_20_1_2_dx_1
  · exact del_20_1_2_dx_2
  · exact del_20_1_2_dx_3
  · exact del_20_1_2_dx_4
  · exact del_20_1_2_dx_5
  · exact del_20_1_2_dx_6
  · exact del_20_1_2_dx_7
  · exact del_20_1_2_dx_8
  · exact del_20_1_2_dx_9
  · exact del_20_1_2_dx_10
  · exact del_20_1_2_dx_11
  · exact del_20_1_2_dx_12
  · exact del_20_1_2_dx_13
  · exact del_20_1_2_dx_14
  · exact del_20_1_2_dx_15
  · exact del_20_1_2_dx_16
  · exact del_20_1_2_dx_17
  · exact del_20_1_2_dx_18
  · exact del_20_1_2_dx_19
  · exact del_20_1_2_dx_20
  · exact del_20_1_2_dx_21

open scoped Classical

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


lemma validE12_14_20 (hCB : CycleBounds) (hFE : FiniteEngines) (hCC : CrossAndChordEngines)
    (m : ℕ) (hm1 : 14 ≤ m) (hm2 : m ≤ 20) : ValidE12Bound e12_14_20 m := by
  intro d1 d2 hd1 hd12 hd_hi
  dsimp only
  intro G hbip h1a h1b h2a h2b hmid
  have hbase : (Finset.univ.filter fun p : Fin ((m + d1) + (m + d2)) × Fin ((m + d1) + (m + d2)) =>
      ((p.1.val < m + d1 ∧ m + d1 ≤ p.2.val) ∨ (m + d1 ≤ p.1.val ∧ p.2.val < m + d1)) ∧
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ eC1C2Base m d1 d2 := by
    let e12 := (Finset.univ.filter fun p : Fin ((m + d1) + (m + d2)) × Fin ((m + d1) + (m + d2)) =>
        ((p.1.val < m + d1 ∧ m + d1 ≤ p.2.val) ∨ (m + d1 ≤ p.1.val ∧ p.2.val < m + d1)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card
    change e12 ≤ eC1C2Base m d1 d2
    have hb_deg := e12_deg_bound m d1 d2 (by omega) hd1 hCC G h1a h1b hmid
    have hb_cb := hCB.2.2 m d1 d2 (by omega) hd1 hd12 G hbip h1a h1b h2a h2b hmid
    have hb0 : e12 ≤ min (2 * (m + d2) * dCSharp m d1)
        ((m + d2) * (2 * ((m + d1) / (d1 + 3)) + min 2 ((m + d1) % (d1 + 3))) + 3 * ((m + d1) + (m + d2))) :=
      le_min hb_deg hb_cb
    unfold eC1C2Base
    by_cases heq : d1 = d2
    · subst heq; simp only [↓reduceIte]
      by_cases hd1_1 : d1 = 1
      · subst hd1_1; simp only [↓reduceIte]
        have hfe2 := hFE.2.1 m (by omega) G hbip h1a h1b h2a h2b (hmid m (le_refl m) (by omega))
        exact le_min hb0 (by split_ifs at hfe2 ⊢ <;> omega)
      · simp only [hd1_1, ↓reduceIte]
        exact le_min hb0 (hCC.2.2.2.2.2.1 m d1 (by omega) (by omega) G hbip h1a h1b h2a h2b hmid)
    · simp only [heq, ↓reduceIte]
      have hH : 4 < m - 1 := by omega
      simp only [hH, ↓reduceIte]
      have h32 := hCC.2.2.2.2.1 m d1 d2 (by omega) hd1 (by omega) (by omega) G hbip h1a h1b h2a h2b hmid
      have h32_1 : e12 ≤ 2 * (((m + d2) * (((m - 1) * dCSharp m d1 + 2 * (m + d1) - 3 * (if (m + d1) % 2 = 0 then 2 else 1)) / 2)) / (m - 1)) := by
        simpa [show m + d1 - d1 - 1 = m - 1 by omega] using h32.1
      have hb1 := le_min hb0 h32_1
      by_cases h12 : d1 = 1 ∧ d2 = 2 ∧ 3 ≤ m - 1 - 1
      · rw [if_pos h12]; rcases h12 with ⟨rfl, rfl, h3⟩
        have h32_2 : e12 ≤ 2 * (((m + 2) * (((m - 1) * (2 * (m + 1) / 5) + 5 * (m + 1) - 6 * (if (m + 1) % 2 = 0 then 2 else 1)) / 2)) / (m - 1)) := by
          simpa [e12, show m + 1 - 1 - 1 = m - 1 by omega] using h32.2.1 rfl rfl (by omega)
        exact le_min hb1 h32_2
      · rw [if_neg h12]
        by_cases h13 : d1 = 1 ∧ d2 = 3 ∧ 4 ≤ m - 1 - 1
        · rw [if_pos h13]; rcases h13 with ⟨rfl, rfl, h4⟩
          have h32_3 : e12 ≤ 2 * (((m + 3) * (((m - 1) * (if (m + 1) % 2 = 0 then 2 * ((m + 1) / 6) else (m + 1) / 3) + 6 * (m + 1) - 7 * (if (m + 1) % 2 = 0 then 2 else 1)) / 2)) / (m - 1)) := by
            simpa [e12, show m + 1 - 1 - 1 = m - 1 by omega] using h32.2.2 rfl rfl (by omega)
          exact le_min hb1 h32_3
        · rw [if_neg h13]; exact hb1
  unfold e12_14_20
  by_cases h1 : m = 14 ∧ d1 = 1 ∧ d2 = 2
  · rw [if_pos h1]; rcases h1 with ⟨rfl, rfl, rfl⟩
    exact delsarte_of_cert 14 1 2 (by omega) (by omega) (by omega) del_14_1_2_c2 del_14_1_2_s2 del_14_1_2_lo2 del_14_1_2_hi2 del_14_1_2_c1 del_14_1_2_s1 del_14_1_2_lo1 del_14_1_2_hi1 del_14_1_2_coeffs 5423918555020572620950 99561823738857589192 110 del_14_1_2_idx del_14_1_2_ok hCC G hbip h1a h1b h2a h2b hmid
  rw [if_neg h1]
  by_cases h2 : m = 14 ∧ d1 = 2 ∧ d2 = 2
  · rw [if_pos h2]; rcases h2 with ⟨rfl, rfl, rfl⟩
    exact delsarte_of_cert 14 2 2 (by omega) (by omega) (by omega) del_14_2_2_c2 del_14_2_2_s2 del_14_2_2_lo2 del_14_2_2_hi2 del_14_2_2_c1 del_14_2_2_s1 del_14_2_2_lo1 del_14_2_2_hi1 del_14_2_2_coeffs 4668690811280204030000 99840998501747694212 94 del_14_2_2_idx del_14_2_2_ok hCC G hbip h1a h1b h2a h2b hmid
  rw [if_neg h2]
  by_cases h3 : m = 15 ∧ d1 = 1 ∧ d2 = 2
  · rw [if_pos h3]; rcases h3 with ⟨rfl, rfl, rfl⟩
    exact delsarte_of_cert 15 1 2 (by omega) (by omega) (by omega) del_15_1_2_c2 del_15_1_2_s2 del_15_1_2_lo2 del_15_1_2_hi2 del_15_1_2_c1 del_15_1_2_s1 del_15_1_2_lo1 del_15_1_2_hi1 del_15_1_2_coeffs 5821001823475479617800 99491881449043178828 118 del_15_1_2_idx del_15_1_2_ok hCC G hbip h1a h1b h2a h2b hmid
  rw [if_neg h3]
  by_cases h4 : m = 15 ∧ d1 = 1 ∧ d2 = 3
  · rw [if_pos h4]; rcases h4 with ⟨rfl, rfl, rfl⟩
    exact delsarte_of_cert 15 1 3 (by omega) (by omega) (by omega) del_15_1_3_c2 del_15_1_3_s2 del_15_1_3_lo2 del_15_1_3_hi2 del_15_1_3_c1 del_15_1_3_s1 del_15_1_3_lo1 del_15_1_3_hi1 del_15_1_3_coeffs 5062330655291296463000 99703769592013508608 102 del_15_1_3_idx del_15_1_3_ok hCC G hbip h1a h1b h2a h2b hmid
  rw [if_neg h4]
  by_cases h5 : m = 15 ∧ d1 = 3 ∧ d2 = 3
  · rw [if_pos h5]; rcases h5 with ⟨rfl, rfl, rfl⟩
    exact delsarte_of_cert 15 3 3 (by omega) (by omega) (by omega) del_15_3_3_c2 del_15_3_3_s2 del_15_3_3_lo2 del_15_3_3_hi2 del_15_3_3_c1 del_15_3_3_s1 del_15_3_3_lo1 del_15_3_3_hi1 del_15_3_3_coeffs 350270770895360000 9850731302365712 72 del_15_3_3_idx del_15_3_3_ok hCC G hbip h1a h1b h2a h2b hmid
  rw [if_neg h5]
  by_cases h6 : m = 16 ∧ d1 = 1 ∧ d2 = 2
  · rw [if_pos h6]; rcases h6 with ⟨rfl, rfl, rfl⟩
    exact delsarte_of_cert 16 1 2 (by omega) (by omega) (by omega) del_16_1_2_c2 del_16_1_2_s2 del_16_1_2_lo2 del_16_1_2_hi2 del_16_1_2_c1 del_16_1_2_s1 del_16_1_2_lo1 del_16_1_2_hi1 del_16_1_2_coeffs 6319049526297759616827 99432700992436035661 128 del_16_1_2_idx del_16_1_2_ok hCC G hbip h1a h1b h2a h2b hmid
  rw [if_neg h6]
  by_cases h7 : m = 16 ∧ d1 = 2 ∧ d2 = 2
  · rw [if_pos h7]; rcases h7 with ⟨rfl, rfl, rfl⟩
    exact delsarte_of_cert 16 2 2 (by omega) (by omega) (by omega) del_16_2_2_c2 del_16_2_2_s2 del_16_2_2_lo2 del_16_2_2_hi2 del_16_2_2_c1 del_16_2_2_s1 del_16_2_2_lo1 del_16_2_2_hi1 del_16_2_2_coeffs 5705070696609920898324 99638666025268004800 116 del_16_2_2_idx del_16_2_2_ok hCC G hbip h1a h1b h2a h2b hmid
  rw [if_neg h7]
  by_cases h8 : m = 18 ∧ d1 = 1 ∧ d2 = 2
  · rw [if_pos h8]; rcases h8 with ⟨rfl, rfl, rfl⟩
    exact delsarte_of_cert 18 1 2 (by omega) (by omega) (by omega) del_18_1_2_c2 del_18_1_2_s2 del_18_1_2_lo2 del_18_1_2_hi2 del_18_1_2_c1 del_18_1_2_s1 del_18_1_2_lo1 del_18_1_2_hi1 del_18_1_2_coeffs 82962729994148526656975031872500 999872657574057924585314483996 166 del_18_1_2_idx del_18_1_2_ok hCC G hbip h1a h1b h2a h2b hmid
  rw [if_neg h8]
  by_cases h9 : m = 20 ∧ d1 = 1 ∧ d2 = 2
  · rw [if_pos h9]; rcases h9 with ⟨rfl, rfl, rfl⟩
    exact delsarte_of_cert 20 1 2 (by omega) (by omega) (by omega) del_20_1_2_c2 del_20_1_2_s2 del_20_1_2_lo2 del_20_1_2_hi2 del_20_1_2_c1 del_20_1_2_s1 del_20_1_2_lo1 del_20_1_2_hi1 del_20_1_2_coeffs 1002467995292185585095359765 9990479893837338298778069 202 del_20_1_2_idx del_20_1_2_ok hCC G hbip h1a h1b h2a h2b hmid
  rw [if_neg h9]
  exact hbase

end H4ValidE12

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.H2 :=
  H4ValidE12.validE12_14_20
