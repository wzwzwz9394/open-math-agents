import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1

/-!
# Proof of `Erdos556.erdos_556.R1.H3.R1.H1.R1.H4.R1.H4.R1.H4.R1.H3.R1.H3.R1.H3` (`AbsR3Engine`)

Parametric (`m >= 10`) soundness proof for `r = 3` Top-1 2-connected core peeling:
1. Monotonicity of `kappaWin` and soundness of `kneserWinCapR3`.
2. Soundness of 2x-symmetrized tradeoff `getF`, `m0OfF`, and `excOfF`.
3. Maximal `t`-cores (`maxCore`), 2-connectivity of `t_auto`-cores, degeneracy edge bound,
   telescoping bad-vertex sum, and piecewise-convex endpoint soundness of `checkTcoresR3`.
4. Top-1 iterative deletion (`epsAllpairsTop1`, `runR3Aux`, `verifyR3Box`) using
   `FiniteEngines.2.2` and `BipGHLM`.
-/

namespace H3AbsR3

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
                let okW := checkLinearIv a ylo yhi ea eb wA W 0 lam C P_acc R_c1 mbYz extra_peel bad_tot n_max
                let okY := checkLinearIv a ylo yhi ea eb wA pY.1 pY.2 lam C P_acc R_c1 mbYz extra_peel bad_tot n_max
                let okZ :=
                  if zy_lo ≤ zy_hi ∧ zy_lo ≤ ylo ∧ yhi ≤ zy_hi then
                    let pZ := excOfF fz W (ylo - 1)
                    checkLinearIv a ylo yhi ea eb wA pZ.1 pZ.2 lam C P_acc R_c1 mbYz extra_peel bad_tot n_max
                  else false
                okW || okY || okZ

def checkC1ModeR1 (m d lam C W P_acc delta : ℕ) (mode : Option ℕ) : Bool :=
  mode.elim (checkCase1R1 m d lam C W P_acc 0 delta) fun M0_c1 =>
    let f1 := getF m d (delta - 1) false
    if M0_c1 = m0OfF f1 W ∧ M0_c1 < W ∧ 0 < delta then
      let dp_c1 := (lam * (W - M0_c1) + delta - 1) / delta
      let dc_c1 := (2 * dp_c1 + (2 * delta - 3)) / (2 * delta - 2)
      let C_c1 := C - dc_c1
      let P_c1 := P_acc + dp_c1
      if dc_c1 < C ∧ lam * M0_c1 + P_c1 + 2000 < C_c1 then
        let d_c1 := (C_c1 - lam * M0_c1 - P_c1) / 1000 + 1
        checkCase1R1 m d lam C_c1 M0_c1 P_c1 (2 * lam * (W - M0_c1)) d_c1
      else false
    else false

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
                  checkLinearIv a ylo yhi ea eb wA W 0 lam C P_acc R_c1 mbY extra_peel bad_tot n_max ||
                  checkLinearIv a ylo yhi ea eb wA M0Y_tr exY_tr lam C P_acc R_c1 mbY extra_peel bad_tot n_max

def checkC1ModeR2 (m d1 d2 lam C M_cur W1 W2 P_acc delta : ℕ) (mode : Option ℕ) : Bool :=
  mode.elim (checkCase1R2 m d1 d2 lam C M_cur W1 W2 P_acc 0 delta) fun M_new =>
    let f1 := getF m d1 (delta - 1) false
    let f2 := getF m d2 (delta - 1) false
    let m1 := m0OfF f1 W1; let m2 := m0OfF f2 W2
    if M_new = min M_cur (m1 + m2) ∧ M_new < M_cur ∧ 0 < delta then
      let ex := coupledSideExcessR2 M_cur M_new W1 W2 m1 m2 f1 f2
      let dp := (lam * ex + delta - 1) / delta
      let dc := (2 * dp + (2 * delta - 3)) / (2 * delta - 2)
      let C1 := C - dc; let P1 := P_acc + dp
      if dc < C ∧ lam * M_new + P1 + 2000 < C1 then
        let d1c := (C1 - lam * M_new - P1) / 1000 + 1
        checkCase1R2 m d1 d2 lam C1 M_new W1 W2 P1 (2 * lam * ex) d1c
      else false
    else false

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


/-! ### Part 1: `kappaWin` Monotonicity & `kneserWinCapR3` Soundness -/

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

lemma kneserWinCapR3_bound {a b m d1 d2 d3 W1 W2 W3 : ℕ}
    (hm : 5 ≤ m) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2) (hd3 : 1 ≤ d3)
    (w1 w2 w3 : Fin a ⊕ Fin b → ℕ)
    (hw : ∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2 ∧ w3 v ≤ W3)
    (hkn : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      (1 ≤ w1 x → 1 ≤ w1 y → 1 ≤ w2 x → 1 ≤ w2 y →
        kappaWin m d1 (w1 x) (w1 y) + kappaWin m d2 (w2 x) (w2 y) ≤ m - 3) ∧
      (1 ≤ w1 x → 1 ≤ w1 y → 1 ≤ w3 x → 1 ≤ w3 y →
        kappaWin m d1 (w1 x) (w1 y) + kappaWin m d3 (w3 x) (w3 y) ≤ m - 3) ∧
      (1 ≤ w2 x → 1 ≤ w2 y → 1 ≤ w3 x → 1 ≤ w3 y →
        kappaWin m d2 (w2 x) (w2 y) + kappaWin m d3 (w3 x) (w3 y) ≤ m - 3)) :
    let kn := kneserWinCapR3 m d1 d2 d3 W1 W2 W3
    (∑ v, (w1 v + w2 v + w3 v)) ≤ (∑ v, min kn.1 (w1 v + w2 v + w3 v)) + kn.2 := by
  intro kn
  -- Decompose `kn` components directly from `kneserWinCapR3`:
  let B := m - 3
  let ivs0 := kneserIntervals m d1 W1
  let ivs1 := kneserIntervals m d2 W2
  let ivs2 := kneserIntervals m d3 W3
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
  let placeFn : List (List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) → ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) →
      List (List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) := fun cls c => placeList conf c cls
  let cliques := high.foldl placeFn []
  let ex_side := cliques.foldl (fun acc cl =>
    acc + cl.foldl (fun mx c => max mx (c.1.2 + c.2.1.2 + c.2.2.2 - W_cap)) 0) 0
  have hkn1 : kn.1 = min (W1 + W2 + W3) W_cap := rfl
  have hkn2 : kn.2 = 2 * ex_side := by
    dsimp only [kn, kneserWinCapR3, ex_side, cliques]
    have hf_eq : ∀ (f : List (List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) → ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) →
          List (List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)))),
        (∀ c, f [] c = [[c]]) → (∀ cl rest c, f (cl :: rest) c = if cl.all (fun c2 => conf c c2) then (c :: cl) :: rest else cl :: f rest c) →
        high.foldl f [] = high.foldl placeFn [] := by
      intro f hf0 hfc
      have hfg : ∀ cls c, f cls c = placeFn cls c := by
        intro cls; induction cls with
        | nil => intro c; rw [hf0]; rfl
        | cons cl rest ih => intro c; rw [hfc, ih]; rfl
      congr 1; funext cls c; exact hfg cls c
    congr 1; congr 1
    apply hf_eq _ (fun _ => rfl)
    intro cl rest c
    have h2 : ∀ (l : List (List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)))),
        (l.foldr (fun cl0 (acc : List (List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) × List (List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)))) =>
          if cl0.all (fun c2 => conf c c2) then ((c :: cl0) :: acc.2, cl0 :: acc.2)
          else (cl0 :: acc.1, cl0 :: acc.2)) ([[c]], [])).2 = l := by
      intro l; induction l with
      | nil => rfl
      | cons hd tl ih => simp only [List.foldr_cons]; split_ifs <;> exact congrArg (hd :: ·) ih
    simp only [List.foldr_cons]
    split_ifs with hall
    · exact congrArg ((c :: cl) :: ·) (h2 rest)
    · rfl
  -- Note `min (min (W1+W2+W3) W_cap) (w1 v + w2 v + w3 v) = min W_cap (w1 v + w2 v + w3 v)` since `w1+w2+w3 ≤ W1+W2+W3`!
  have hmin_eq : ∀ v, min kn.1 (w1 v + w2 v + w3 v) = min W_cap (w1 v + w2 v + w3 v) := by
    intro v; rw [hkn1]; have := hw v; omega
  -- Scan invariant: every `(p0, p1, p2) ∈ ivs0 × ivs1 × ivs2` either is in `scan.2` (with self-conflict) OR has `p0.2+p1.2+p2.2 ≤ W_cap`!
  have hscan_inv : ∀ p0 ∈ ivs0, ∀ p1 ∈ ivs1, ∀ p2 ∈ ivs2,
      (p0, p1, p2) ∈ scan.2 ∨ p0.2 + p1.2 + p2.2 ≤ W_cap := by
    -- Helper: foldl preserves `st.1` non-decreasing and `st.2` growing!
    have hfold2 : ∀ (p0 p1 : ℕ × ℕ) (l2 : List (ℕ × ℕ)) (st : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))),
        let k0 := if 1 ≤ p0.1 then kappaWin m d1 p0.1 p0.1 else 0
        let k1 := if 1 ≤ p1.1 then kappaWin m d2 p1.1 p1.1 else 0
        let f01 := decide (1 ≤ p0.1 ∧ 1 ≤ p1.1 ∧ B < k0 + k1)
        let res := l2.foldl (fun st2 p2 =>
          let k2 := if 1 ≤ p2.1 then kappaWin m d3 p2.1 p2.1 else 0
          if f01 || decide (1 ≤ p0.1 ∧ 1 ≤ p2.1 ∧ B < k0 + k2) ||
              decide (1 ≤ p1.1 ∧ 1 ≤ p2.1 ∧ B < k1 + k2) then
            (st2.1, (p0, p1, p2) :: st2.2)
          else (max st2.1 (p0.2 + p1.2 + p2.2), st2.2)) st
        st.1 ≤ res.1 ∧ (∀ c ∈ st.2, c ∈ res.2) ∧
        (∀ p2 ∈ l2, (p0, p1, p2) ∈ res.2 ∨ p0.2 + p1.2 + p2.2 ≤ res.1) := by
      intro p0 p1 l2; induction l2 with
      | nil => intro st; exact ⟨le_refl _, fun _ h => h, fun _ h => by simp at h⟩
      | cons a t ih =>
        intro st; simp only [List.foldl_cons]
        set k0 := if 1 ≤ p0.1 then kappaWin m d1 p0.1 p0.1 else 0
        set k1 := if 1 ≤ p1.1 then kappaWin m d2 p1.1 p1.1 else 0
        set f01 := decide (1 ≤ p0.1 ∧ 1 ≤ p1.1 ∧ B < k0 + k1)
        set k2 := if 1 ≤ a.1 then kappaWin m d3 a.1 a.1 else 0
        by_cases hc : (f01 || decide (1 ≤ p0.1 ∧ 1 ≤ a.1 ∧ B < k0 + k2) ||
            decide (1 ≤ p1.1 ∧ 1 ≤ a.1 ∧ B < k1 + k2)) = true
        · simp only [hc, ↓reduceIte]
          obtain ⟨h1, h2, h3⟩ := ih (st.1, (p0, p1, a) :: st.2)
          refine ⟨h1, fun c h => h2 c (by simp [h]), fun p2 hp2 => ?_⟩
          simp only [List.mem_cons] at hp2
          rcases hp2 with rfl | ht
          · exact Or.inl (h2 _ (by simp))
          · exact h3 p2 ht
        · simp only [hc, ↓reduceIte]
          obtain ⟨h1, h2, h3⟩ := ih (max st.1 (p0.2 + p1.2 + a.2), st.2)
          refine ⟨le_trans (le_max_left _ _) h1, h2, fun p2 hp2 => ?_⟩
          simp only [List.mem_cons] at hp2
          rcases hp2 with rfl | ht
          · exact Or.inr (le_trans (le_max_right _ _) h1)
          · exact h3 p2 ht
    have hfold1 : ∀ (p0 : ℕ × ℕ) (l1 : List (ℕ × ℕ)) (st : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))),
        let k0 := if 1 ≤ p0.1 then kappaWin m d1 p0.1 p0.1 else 0
        let res := l1.foldl (fun st1 p1 =>
          let k1 := if 1 ≤ p1.1 then kappaWin m d2 p1.1 p1.1 else 0
          let f01 := decide (1 ≤ p0.1 ∧ 1 ≤ p1.1 ∧ B < k0 + k1)
          ivs2.foldl (fun st2 p2 =>
            let k2 := if 1 ≤ p2.1 then kappaWin m d3 p2.1 p2.1 else 0
            if f01 || decide (1 ≤ p0.1 ∧ 1 ≤ p2.1 ∧ B < k0 + k2) ||
                decide (1 ≤ p1.1 ∧ 1 ≤ p2.1 ∧ B < k1 + k2) then
              (st2.1, (p0, p1, p2) :: st2.2)
            else (max st2.1 (p0.2 + p1.2 + p2.2), st2.2)) st1) st
        st.1 ≤ res.1 ∧ (∀ c ∈ st.2, c ∈ res.2) ∧
        (∀ p1 ∈ l1, ∀ p2 ∈ ivs2, (p0, p1, p2) ∈ res.2 ∨ p0.2 + p1.2 + p2.2 ≤ res.1) := by
      intro p0 l1; induction l1 with
      | nil => intro st; exact ⟨le_refl _, fun _ h => h, fun _ h => by simp at h⟩
      | cons a t ih =>
        intro st; simp only [List.foldl_cons]
        obtain ⟨h1, h2, h3⟩ := hfold2 p0 a ivs2 st
        obtain ⟨h1', h2', h3'⟩ := ih _
        refine ⟨h1.trans h1', fun c hc => h2' c (h2 c hc), fun p1 hp1 p2 hp2 => ?_⟩
        simp only [List.mem_cons] at hp1
        rcases hp1 with rfl | ht
        · rcases h3 p2 hp2 with hm1 | hm2
          · exact Or.inl (h2' _ hm1)
          · exact Or.inr (hm2.trans h1')
        · exact h3' p1 ht p2 hp2
    have hfold0 : ∀ (l0 : List (ℕ × ℕ)) (st : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))),
        let res := l0.foldl (fun st0 p0 =>
          let k0 := if 1 ≤ p0.1 then kappaWin m d1 p0.1 p0.1 else 0
          ivs1.foldl (fun st1 p1 =>
            let k1 := if 1 ≤ p1.1 then kappaWin m d2 p1.1 p1.1 else 0
            let f01 := decide (1 ≤ p0.1 ∧ 1 ≤ p1.1 ∧ B < k0 + k1)
            ivs2.foldl (fun st2 p2 =>
              let k2 := if 1 ≤ p2.1 then kappaWin m d3 p2.1 p2.1 else 0
              if f01 || decide (1 ≤ p0.1 ∧ 1 ≤ p2.1 ∧ B < k0 + k2) ||
                  decide (1 ≤ p1.1 ∧ 1 ≤ p2.1 ∧ B < k1 + k2) then
                (st2.1, (p0, p1, p2) :: st2.2)
              else (max st2.1 (p0.2 + p1.2 + p2.2), st2.2)) st1) st0) st
        st.1 ≤ res.1 ∧ (∀ c ∈ st.2, c ∈ res.2) ∧
        (∀ p0 ∈ l0, ∀ p1 ∈ ivs1, ∀ p2 ∈ ivs2, (p0, p1, p2) ∈ res.2 ∨ p0.2 + p1.2 + p2.2 ≤ res.1) := by
      intro l0; induction l0 with
      | nil => intro st; exact ⟨le_refl _, fun _ h => h, fun _ h => by simp at h⟩
      | cons a t ih =>
        intro st; simp only [List.foldl_cons]
        obtain ⟨h1, h2, h3⟩ := hfold1 a ivs1 st
        obtain ⟨h1', h2', h3'⟩ := ih _
        refine ⟨h1.trans h1', fun c hc => h2' c (h2 c hc), fun p0 hp0 p1 hp1 p2 hp2 => ?_⟩
        simp only [List.mem_cons] at hp0
        rcases hp0 with rfl | ht
        · rcases h3 p1 hp1 p2 hp2 with hm1 | hm2
          · exact Or.inl (h2' _ hm1)
          · exact Or.inr (hm2.trans h1')
        · exact h3' p0 ht p1 hp1 p2 hp2
    exact (hfold0 ivs0 (0, [])).2.2
  -- Also every `c ∈ scan.2` has `conf c c = true` (self-conflict)!
  have hscan_self : ∀ c ∈ scan.2, conf c c = true := by
    have h2 : ∀ (p0 p1 : ℕ × ℕ) (l2 : List (ℕ × ℕ)) (st : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))),
        (∀ c ∈ st.2, conf c c = true) →
        let k0 := if 1 ≤ p0.1 then kappaWin m d1 p0.1 p0.1 else 0
        let k1 := if 1 ≤ p1.1 then kappaWin m d2 p1.1 p1.1 else 0
        let f01 := decide (1 ≤ p0.1 ∧ 1 ≤ p1.1 ∧ B < k0 + k1)
        let res := l2.foldl (fun st2 p2 =>
          let k2 := if 1 ≤ p2.1 then kappaWin m d3 p2.1 p2.1 else 0
          if f01 || decide (1 ≤ p0.1 ∧ 1 ≤ p2.1 ∧ B < k0 + k2) ||
              decide (1 ≤ p1.1 ∧ 1 ≤ p2.1 ∧ B < k1 + k2) then
            (st2.1, (p0, p1, p2) :: st2.2)
          else (max st2.1 (p0.2 + p1.2 + p2.2), st2.2)) st
        ∀ c ∈ res.2, conf c c = true := by
      intro p0 p1 l2; induction l2 with
      | nil => intro st h; exact h
      | cons a t ih =>
        intro st hst; simp only [List.foldl_cons]
        set k0 := if 1 ≤ p0.1 then kappaWin m d1 p0.1 p0.1 else 0
        set k1 := if 1 ≤ p1.1 then kappaWin m d2 p1.1 p1.1 else 0
        set f01 := decide (1 ≤ p0.1 ∧ 1 ≤ p1.1 ∧ B < k0 + k1)
        set k2 := if 1 ≤ a.1 then kappaWin m d3 a.1 a.1 else 0
        by_cases hc : (f01 || decide (1 ≤ p0.1 ∧ 1 ≤ a.1 ∧ B < k0 + k2) ||
            decide (1 ≤ p1.1 ∧ 1 ≤ a.1 ∧ B < k1 + k2)) = true
        · simp only [hc, ↓reduceIte]
          apply ih; intro c hc'; simp only [List.mem_cons] at hc'
          rcases hc' with rfl | hst'
          · simp only [conf, f01, Bool.or_eq_true, decide_eq_true_eq] at hc ⊢
            rcases hc with (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩
            · left; left; refine ⟨h1, h1, h2, h2, ?_⟩; simpa [k0, k1, h1, h2] using h3
            · left; right; refine ⟨h1, h1, h2, h2, ?_⟩; simpa [k0, k2, h1, h2] using h3
            · right; refine ⟨h1, h1, h2, h2, ?_⟩; simpa [k1, k2, h1, h2] using h3
          · exact hst c hst'
        · simp only [hc, ↓reduceIte]; exact ih _ hst
    have h1 : ∀ (p0 : ℕ × ℕ) (l1 : List (ℕ × ℕ)) (st : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))),
        (∀ c ∈ st.2, conf c c = true) →
        ∀ c ∈ (l1.foldl (fun st1 p1 =>
          let k0 := if 1 ≤ p0.1 then kappaWin m d1 p0.1 p0.1 else 0
          let k1 := if 1 ≤ p1.1 then kappaWin m d2 p1.1 p1.1 else 0
          let f01 := decide (1 ≤ p0.1 ∧ 1 ≤ p1.1 ∧ B < k0 + k1)
          ivs2.foldl (fun st2 p2 =>
            let k2 := if 1 ≤ p2.1 then kappaWin m d3 p2.1 p2.1 else 0
            if f01 || decide (1 ≤ p0.1 ∧ 1 ≤ p2.1 ∧ B < k0 + k2) ||
                decide (1 ≤ p1.1 ∧ 1 ≤ p2.1 ∧ B < k1 + k2) then
              (st2.1, (p0, p1, p2) :: st2.2)
            else (max st2.1 (p0.2 + p1.2 + p2.2), st2.2)) st1) st).2, conf c c = true := by
      intro p0 l1; induction l1 with
      | nil => intro st h; exact h
      | cons a t ih => intro st hst; simp only [List.foldl_cons]; exact ih _ (h2 p0 a ivs2 st hst)
    have h0 : ∀ (l0 : List (ℕ × ℕ)) (st : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))),
        (∀ c ∈ st.2, conf c c = true) →
        ∀ c ∈ (l0.foldl (fun st0 p0 =>
          let k0 := if 1 ≤ p0.1 then kappaWin m d1 p0.1 p0.1 else 0
          ivs1.foldl (fun st1 p1 =>
            let k1 := if 1 ≤ p1.1 then kappaWin m d2 p1.1 p1.1 else 0
            let f01 := decide (1 ≤ p0.1 ∧ 1 ≤ p1.1 ∧ B < k0 + k1)
            ivs2.foldl (fun st2 p2 =>
              let k2 := if 1 ≤ p2.1 then kappaWin m d3 p2.1 p2.1 else 0
              if f01 || decide (1 ≤ p0.1 ∧ 1 ≤ p2.1 ∧ B < k0 + k2) ||
                  decide (1 ≤ p1.1 ∧ 1 ≤ p2.1 ∧ B < k1 + k2) then
                (st2.1, (p0, p1, p2) :: st2.2)
              else (max st2.1 (p0.2 + p1.2 + p2.2), st2.2)) st1) st0) st).2, conf c c = true := by
      intro l0; induction l0 with
      | nil => intro st h; exact h
      | cons a t ih => intro st hst; simp only [List.foldl_cons]; exact ih _ (h1 a ivs1 st hst)
    exact h0 ivs0 (0, []) (fun _ h => by simp at h)
  -- `conf` is symmetric because `kappaWin m d wa wb = kappaWin m d wb wa`!
  have hkappa_sym : ∀ d wa wb, kappaWin m d wa wb = kappaWin m d wb wa := by
    intro d wa wb; unfold kappaWin
    by_cases h0 : wa = 0 ∨ wb = 0
    · have h0' : wb = 0 ∨ wa = 0 := Or.symm h0; simp [h0, h0']
    · have h0' : ¬ (wb = 0 ∨ wa = 0) := by tauto
      simp only [h0, h0', ↓reduceIte]
      congr 1; funext best q
      have hmax : max ((wa + (m + d) / q - 1) / ((m + d) / q)) (max ((wb + (m + d) / q - 1) / ((m + d) / q)) (minRForQ (m + d) d q wa + minRForQ (m + d) d q wb - 1)) =
          max ((wb + (m + d) / q - 1) / ((m + d) / q)) (max ((wa + (m + d) / q - 1) / ((m + d) / q)) (minRForQ (m + d) d q wb + minRForQ (m + d) d q wa - 1)) := by
        rw [Nat.add_comm (minRForQ (m + d) d q wa), max_left_comm]
      rw [hmax]
  have hconf_sym : ∀ c1 c2, conf c1 c2 = conf c2 c1 := by
    intro c1 c2; simp only [conf, hkappa_sym d1 c1.1.1 c2.1.1, hkappa_sym d2 c1.2.1.1 c2.2.1.1, hkappa_sym d3 c1.2.2.1 c2.2.2.1]
    congr 1; congr 1
    · exact decide_eq_decide.mpr (by tauto)
    · exact decide_eq_decide.mpr (by tauto)
    · exact decide_eq_decide.mpr (by tauto)
  obtain ⟨hcl_cov, hcl_pair⟩ := foldl_place_inv conf hconf_sym placeFn (fun _ => rfl) (fun _ _ _ => rfl) high
  -- Helper: bound excess on ONE side `S` (all same `isLeft`):
  have hside : ∀ (S : Finset (Fin a ⊕ Fin b)), (∀ x ∈ S, ∀ y ∈ S, x.isLeft = y.isLeft) →
      ∑ v ∈ S, ((w1 v + w2 v + w3 v) - W_cap) ≤ ex_side := by
    intro S hS_same
    let S_hi := S.filter fun v => W_cap < w1 v + w2 v + w3 v
    have hsum_eq : ∑ v ∈ S, ((w1 v + w2 v + w3 v) - W_cap) = ∑ v ∈ S_hi, ((w1 v + w2 v + w3 v) - W_cap) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun v _ => ?_
      by_cases h : W_cap < w1 v + w2 v + w3 v <;> simp [h]; omega
    rw [hsum_eq]
    -- Every `v ∈ S_hi` has a cell `c_v ∈ high` and a clique index `idx v : Fin cliques.length`!
    have hv_cl : ∀ v ∈ S_hi, ∃ idx : Fin cliques.length, ∃ c ∈ cliques[idx.val],
        c.1.1 ≤ w1 v ∧ w1 v ≤ c.1.2 ∧ c.2.1.1 ≤ w2 v ∧ w2 v ≤ c.2.1.2 ∧ c.2.2.1 ≤ w3 v ∧ w3 v ≤ c.2.2.2 ∧
        c ∈ scan.2 := by
      intro v hv
      have hgt : W_cap < w1 v + w2 v + w3 v := (mem_filter.mp hv).2
      obtain ⟨p0, hp0, h0lo, h0hi⟩ := mem_kneserIntervals m d1 W1 (w1 v) (hw v).1
      obtain ⟨p1, hp1, h1lo, h1hi⟩ := mem_kneserIntervals m d2 W2 (w2 v) (hw v).2.1
      obtain ⟨p2, hp2, h2lo, h2hi⟩ := mem_kneserIntervals m d3 W3 (w3 v) (hw v).2.2
      have hmem_scan : (p0, p1, p2) ∈ scan.2 := by
        rcases hscan_inv p0 hp0 p1 hp1 p2 hp2 with h | h
        · exact h
        · omega
      have hmem_high : (p0, p1, p2) ∈ high := by
        simp only [high, List.mem_filter, decide_eq_true_eq]
        exact ⟨hmem_scan, by omega⟩
      obtain ⟨cl, hcl_mem, hc_cl⟩ := hcl_cov (p0, p1, p2) hmem_high
      obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hcl_mem
      exact ⟨⟨idx, hidx_lt⟩, (p0, p1, p2), hc_cl, h0lo, h0hi, h1lo, h1hi, h2lo, h2hi, hmem_scan⟩
    choose idx cell hcell_cl h0lo h0hi h1lo h1hi h2lo h2hi hcell_scan using hv_cl
    -- Show `idx` is injective on `S_hi`!
    have hinj : ∀ u (hu : u ∈ S_hi), ∀ v (hv : v ∈ S_hi), idx u hu = idx v hv → u = v := by
      intro u hu v hv heq
      by_contra hne
      have hsame := hS_same u (mem_filter.mp hu).1 v (mem_filter.mp hv).1
      have hmem_cl : cliques[(idx u hu).val] ∈ cliques := List.getElem_mem _
      have hc2 : cell v hv ∈ cliques[(idx u hu).val] := by rw [heq]; exact hcell_cl v hv
      have hcf : conf (cell u hu) (cell v hv) = true := by
        rcases hcl_pair _ hmem_cl (cell u hu) (hcell_cl u hu) (cell v hv) hc2 with heqc | hcf
        · rw [heqc]; exact hscan_self _ (hcell_scan v hv)
        · exact hcf
      simp only [conf, Bool.or_eq_true, decide_eq_true_eq] at hcf
      have hkuv := hkn u v hne hsame
      rcases hcf with (⟨a1, a2, b1, b2, hgt⟩ | ⟨a1, a2, b1, b2, hgt⟩) | ⟨a1, a2, b1, b2, hgt⟩
      · have hle := hkuv.1 (by have := h0lo u hu; omega) (by have := h0lo v hv; omega)
          (by have := h1lo u hu; omega) (by have := h1lo v hv; omega)
        have hm1 := kappaWin_mono m d1 _ _ _ _ hm hd1 (h0lo u hu) (h0lo v hv)
        have hm2 := kappaWin_mono m d2 _ _ _ _ hm hd2 (h1lo u hu) (h1lo v hv)
        omega
      · have hle := hkuv.2.1 (by have := h0lo u hu; omega) (by have := h0lo v hv; omega)
          (by have := h2lo u hu; omega) (by have := h2lo v hv; omega)
        have hm1 := kappaWin_mono m d1 _ _ _ _ hm hd1 (h0lo u hu) (h0lo v hv)
        have hm2 := kappaWin_mono m d3 _ _ _ _ hm hd3 (h2lo u hu) (h2lo v hv)
        omega
      · have hle := hkuv.2.2 (by have := h1lo u hu; omega) (by have := h1lo v hv; omega)
          (by have := h2lo u hu; omega) (by have := h2lo v hv; omega)
        have hm1 := kappaWin_mono m d2 _ _ _ _ hm hd2 (h1lo u hu) (h1lo v hv)
        have hm2 := kappaWin_mono m d3 _ _ _ _ hm hd3 (h2lo u hu) (h2lo v hv)
        omega
    -- Relate `ex_side` to sum over `Fin cliques.length`!
    let clVal (i : Fin cliques.length) : ℕ :=
      cliques[i.val].foldl (fun mx c => max mx (c.1.2 + c.2.1.2 + c.2.2.2 - W_cap)) 0
    have hex_eq : ex_side = ∑ i : Fin cliques.length, clVal i := by
      have hgen : ∀ (l : List (List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)))) (init : ℕ),
          l.foldl (fun acc cl => acc + cl.foldl (fun mx c => max mx (c.1.2 + c.2.1.2 + c.2.2.2 - W_cap)) 0) init =
          init + ∑ i : Fin l.length, l[i.val].foldl (fun mx c => max mx (c.1.2 + c.2.1.2 + c.2.2.2 - W_cap)) 0 := by
        intro l; induction l with
        | nil => intro init; simp
        | cons a t ih =>
          intro init; simp only [List.foldl_cons, Fin.sum_univ_succ, List.length_cons,
            Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
          rw [ih]; omega
      simpa [ex_side, clVal] using hgen cliques 0
    rw [hex_eq]
    -- Map `S_hi` injectively into `Fin cliques.length`!
    calc ∑ v ∈ S_hi, ((w1 v + w2 v + w3 v) - W_cap)
        = ∑ v : S_hi, ((w1 v.1 + w2 v.1 + w3 v.1) - W_cap) := (Finset.sum_attach S_hi _).symm
      _ ≤ ∑ v : S_hi, clVal (idx v.1 v.2) := by
          apply Finset.sum_le_sum; intro v _
          have h1 : (w1 v.1 + w2 v.1 + w3 v.1) - W_cap ≤
              (cell v.1 v.2).1.2 + (cell v.1 v.2).2.1.2 + (cell v.1 v.2).2.2.2 - W_cap := by
            have := h0hi v.1 v.2; have := h1hi v.1 v.2; have := h2hi v.1 v.2; omega
          exact h1.trans ((foldl_max_ge _ (fun c : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) =>
            c.1.2 + c.2.1.2 + c.2.2.2 - W_cap) 0).2 (cell v.1 v.2) (hcell_cl v.1 v.2))
      _ = ∑ i ∈ Finset.univ.image (fun v : S_hi => idx v.1 v.2), clVal i := by
          symm; apply Finset.sum_image
          intro x _ y _ hxy; exact Subtype.ext (hinj x.1 x.2 y.1 y.2 hxy)
      _ ≤ ∑ i : Fin cliques.length, clVal i := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  -- Split `Finset.univ` into Left and Right!
  let SL : Finset (Fin a ⊕ Fin b) := Finset.univ.filter (fun v => v.isLeft)
  let SR : Finset (Fin a ⊕ Fin b) := Finset.univ.filter (fun v => !v.isLeft)
  have hL := hside SL (fun x hx y hy => by
    have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2; rw [hx', hy'])
  have hR := hside SR (fun x hx y hy => by
    have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2
    cases x <;> cases y <;> simp at hx' hy' ⊢)
  have htot_ex : ∑ v : Fin a ⊕ Fin b, ((w1 v + w2 v + w3 v) - W_cap) ≤ kn.2 := by
    have hdisj : Disjoint SL SR := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      have h1 := (mem_filter.mp hv1).2; have h2 := (mem_filter.mp hv2).2; simp [h1] at h2
    have hunion : SL ∪ SR = Finset.univ := by
      ext v; simp only [mem_union, SL, SR, mem_filter, mem_univ, true_and, iff_true]
      cases v.isLeft <;> simp
    rw [← hunion, Finset.sum_union hdisj, hkn2]; omega
  have hsplit : ∀ v : Fin a ⊕ Fin b, w1 v + w2 v + w3 v = min W_cap (w1 v + w2 v + w3 v) + ((w1 v + w2 v + w3 v) - W_cap) := by
    intro v; omega
  calc ∑ v, (w1 v + w2 v + w3 v)
      = ∑ v, (min W_cap (w1 v + w2 v + w3 v) + ((w1 v + w2 v + w3 v) - W_cap)) := Finset.sum_congr rfl fun v _ => hsplit v
    _ = (∑ v, min W_cap (w1 v + w2 v + w3 v)) + ∑ v, ((w1 v + w2 v + w3 v) - W_cap) := Finset.sum_add_distrib
    _ = (∑ v, min kn.1 (w1 v + w2 v + w3 v)) + ∑ v, ((w1 v + w2 v + w3 v) - W_cap) := by
        congr 1; exact Finset.sum_congr rfl fun v _ => (hmin_eq v).symm
    _ ≤ (∑ v, min kn.1 (w1 v + w2 v + w3 v)) + kn.2 := Nat.add_le_add_left htot_ex _

/-! ### Part 2: Soundness of `getF`, `m0OfF`, and `excOfF` -/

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

/-! ### Part 3: Graph Helpers (`bipEdgesIn`, Degeneracy, 2-Conn `t_auto`-Core, `BipGHLM` Wrapper) -/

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

lemma peel_to_tcore {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (hG : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (K : Finset (Fin a ⊕ Fin b)) (t : ℕ) :
    ∃ H ⊆ K, (∀ v ∈ H, t ≤ (H.filter (G.Adj v)).card) ∧
      bipEdgesIn G K ≤ bipEdgesIn G H + (t - 1) * (K.card - H.card) := by
  induction hn : K.card generalizing K with
  | zero =>
    have h0 : K = ∅ := Finset.card_eq_zero.mp hn
    subst h0
    exact ⟨∅, Subset.refl _, fun _ h => by simp at h, by simp [bipEdgesIn]⟩
  | succ n ih =>
    by_cases hall : ∀ v ∈ K, t ≤ (K.filter (G.Adj v)).card
    · exact ⟨K, Subset.refl _, hall, by simp⟩
    · push_neg at hall
      obtain ⟨v, hv, hdv⟩ := hall
      have hcard' : (K.erase v).card = n := by rw [Finset.card_erase_of_mem hv, hn]; omega
      obtain ⟨H, hHsub, hHdeg, hHe⟩ := ih (K.erase v) hcard'
      refine ⟨H, hHsub.trans (Finset.erase_subset _ _), hHdeg, ?_⟩
      have her := bipEdgesIn_erase G hG K v hv
      have hHle : H.card ≤ n := by rw [← hcard']; exact Finset.card_le_card hHsub
      have hsub : n + 1 - H.card = n - H.card + 1 := by omega
      rw [her, hsub, Nat.mul_add, mul_one]
      omega

-- 2-connectivity of any `t`-core `H` with `2 * t ≥ |H_L| + 2` (or `2 * t ≥ a + 2`):
lemma tcore_two_connected {a b t : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (hG : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (H : Finset (Fin a ⊕ Fin b)) (hHne : H.Nonempty)
    (hdeg : ∀ v ∈ H, t ≤ (H.filter (G.Adj v)).card)
    (ht2 : 2 ≤ t) (h2ta : a + 1 ≤ 2 * t) (h2tb : b + 1 ≤ 2 * t) :
    let GH := G.induce (H : Set (Fin a ⊕ Fin b))
    GH.Connected ∧ ∀ z : (H : Set (Fin a ⊕ Fin b)), (GH.induce {w | w ≠ z}).Connected := by
  intro GH
  -- Helper: given any subset `S = H \ {z}` (or `H`), show `G.induce S` is connected!
  have hconn_of : ∀ (S : Finset (Fin a ⊕ Fin b)),
      S.Nonempty →
      (∀ x ∈ S, x.isLeft → 1 ≤ (S.filter (G.Adj x)).card) →
      (∀ y ∈ S, y.isRight → t - 1 ≤ (S.filter (G.Adj y)).card) →
      (∀ y1 ∈ S, ∀ y2 ∈ S, y1.isRight → y2.isRight → ∃ x ∈ S, x.isLeft ∧ G.Adj x y1 ∧ G.Adj x y2) →
      (G.induce (S : Set (Fin a ⊕ Fin b))).Connected := by
    intro S hSne hL1 _ hYcomm
    -- First show `S` has at least one right vertex `y0`:
    obtain ⟨v0, hv0⟩ := hSne
    have hexY : ∃ y0 ∈ S, y0.isRight := by
      cases v0 with
      | inr y => exact ⟨Sum.inr y, hv0, rfl⟩
      | inl x =>
        have hpos := hL1 (Sum.inl x) hv0 rfl
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter (G.Adj (Sum.inl x))).card)
        have hw' := mem_filter.mp hw
        have hR : w.isRight := by cases w with | inl _ => exfalso; have := hG _ _ hw'.2; simp at this | inr _ => rfl
        exact ⟨w, hw'.1, hR⟩
    obtain ⟨y0, hy0, hy0R⟩ := hexY
    haveI : Nonempty (S : Set (Fin a ⊕ Fin b)) := ⟨⟨y0, hy0⟩⟩
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨y0, hy0⟩, fun ⟨u, hu⟩ => ?_⟩
    cases u with
    | inr y =>
      obtain ⟨x, hxS, _, hxy0, hxy⟩ := hYcomm y0 hy0 (Sum.inr y) hu hy0R rfl
      have h1 : (G.induce (S : Set (Fin a ⊕ Fin b))).Adj ⟨y0, hy0⟩ ⟨x, hxS⟩ := hxy0.symm
      have h2 : (G.induce (S : Set (Fin a ⊕ Fin b))).Adj ⟨x, hxS⟩ ⟨Sum.inr y, hu⟩ := hxy
      exact h1.reachable.trans h2.reachable
    | inl x =>
      have hpos := hL1 (Sum.inl x) hu rfl
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter (G.Adj (Sum.inl x))).card)
      have hw' := mem_filter.mp hw
      have hR : w.isRight := by cases w with | inl _ => exfalso; have := hG _ _ hw'.2; simp at this | inr _ => rfl
      obtain ⟨x', hx'S, _, hx'y0, hx'w⟩ := hYcomm y0 hy0 w hw'.1 hy0R hR
      have h1 : (G.induce (S : Set (Fin a ⊕ Fin b))).Adj ⟨y0, hy0⟩ ⟨x', hx'S⟩ := hx'y0.symm
      have h2 : (G.induce (S : Set (Fin a ⊕ Fin b))).Adj ⟨x', hx'S⟩ ⟨w, hw'.1⟩ := hx'w
      have h3 : (G.induce (S : Set (Fin a ⊕ Fin b))).Adj ⟨w, hw'.1⟩ ⟨Sum.inl x, hu⟩ := hw'.2.symm
      exact (h1.reachable.trans h2.reachable).trans h3.reachable
  have hYcomm_full : ∀ (S : Finset (Fin a ⊕ Fin b)) (d_min : ℕ),
      (∀ y ∈ S, y.isRight → d_min ≤ (S.filter (G.Adj y)).card) →
      (S.filter (·.isLeft)).card < 2 * d_min →
      ∀ y1 ∈ S, ∀ y2 ∈ S, y1.isRight → y2.isRight → ∃ x ∈ S, x.isLeft ∧ G.Adj x y1 ∧ G.Adj x y2 := by
    intro S d_min hdm h2d y1 hy1 y2 hy2 hy1R hy2R
    let N1 := S.filter (G.Adj y1); let N2 := S.filter (G.Adj y2)
    have hsub1 : N1 ⊆ S.filter (·.isLeft) := fun v hv => by
      have hv' := mem_filter.mp hv; refine mem_filter.mpr ⟨hv'.1, ?_⟩
      cases v <;> cases y1 <;> simp at hy1R ⊢; exfalso; have := hG _ _ hv'.2; simp at this
    have hsub2 : N2 ⊆ S.filter (·.isLeft) := fun v hv => by
      have hv' := mem_filter.mp hv; refine mem_filter.mpr ⟨hv'.1, ?_⟩
      cases v <;> cases y2 <;> simp at hy2R ⊢; exfalso; have := hG _ _ hv'.2; simp at this
    have hinter : (N1 ∩ N2).Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hdisj : Disjoint N1 N2 := Finset.disjoint_iff_inter_eq_empty.mpr hempty
      have hu := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
      rw [Finset.card_union_of_disjoint hdisj] at hu
      have h1 : d_min ≤ N1.card := hdm y1 hy1 hy1R
      have h2 : d_min ≤ N2.card := hdm y2 hy2 hy2R
      omega
    obtain ⟨x, hx⟩ := hinter
    have hx1 := mem_filter.mp (mem_inter.mp hx).1
    have hx2 := mem_filter.mp (mem_inter.mp hx).2
    exact ⟨x, hx1.1, (mem_filter.mp (hsub1 (mem_inter.mp hx).1)).2, hx1.2.symm, hx2.2.symm⟩
  have hHL_le : ∀ S : Finset (Fin a ⊕ Fin b), (S.filter (·.isLeft)).card ≤ a := by
    intro S
    calc (S.filter (·.isLeft)).card ≤ (Finset.univ.filter (fun v : Fin a ⊕ Fin b => v.isLeft)).card :=
          Finset.card_le_card (fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩)
      _ = a := by
          have : (Finset.univ.filter (fun v : Fin a ⊕ Fin b => v.isLeft)) = Finset.univ.image Sum.inl := by
            ext v; cases v <;> simp
          rw [this, Finset.card_image_of_injective _ Sum.inl_injective]; simp
  constructor
  · exact hconn_of H hHne (fun x hx _ => by have := hdeg x hx; omega) (fun y hy _ => by have := hdeg y hy; omega)
      (hYcomm_full H t (fun y hy _ => hdeg y hy) (by have := hHL_le H; omega))
  · intro ⟨z, hz⟩
    let S := H.erase z
    have hSne : S.Nonempty := by
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by have := hdeg z hz; omega : 0 < (H.filter (G.Adj z)).card)
      have hw' := mem_filter.mp hw
      exact ⟨w, mem_erase.mpr ⟨fun h => G.ne_of_adj hw'.2 h.symm, hw'.1⟩⟩
    have hdegS : ∀ v ∈ S, t - 1 ≤ (S.filter (G.Adj v)).card := by
      intro v hv
      have hvH : v ∈ H := mem_of_mem_erase hv
      have hsub : H.filter (G.Adj v) ⊆ S.filter (G.Adj v) ∪ {z} := by
        intro w hw; simp only [mem_union, mem_singleton, mem_filter, S, mem_erase] at hw ⊢
        by_cases hwz : w = z
        · exact Or.inr hwz
        · exact Or.inl ⟨⟨hwz, hw.1⟩, hw.2⟩
      have hc := Finset.card_le_card hsub
      have hu : (S.filter (G.Adj v) ∪ {z}).card ≤ (S.filter (G.Adj v)).card + 1 := by
        simpa [Finset.card_singleton] using Finset.card_union_le (S.filter (G.Adj v)) {z}
      have := hdeg v hvH; omega
    have hconnS : (G.induce (S : Set (Fin a ⊕ Fin b))).Connected := by
      cases z with
      | inl zx =>
        -- For `x ∈ S` (left side), deleting `zx` (also left side) loses 0 neighbors of `x`!
        have hdegX : ∀ x ∈ S, x.isLeft → t ≤ (S.filter (G.Adj x)).card := by
          intro x hx hxL
          have hsub : H.filter (G.Adj x) ⊆ S.filter (G.Adj x) := by
            intro w hw; simp only [S, mem_filter, mem_erase] at hw ⊢
            refine ⟨⟨fun hwz => ?_, hw.1⟩, hw.2⟩
            subst hwz; have := hG _ _ hw.2; cases x <;> simp at hxL this
          exact (hdeg x (mem_of_mem_erase hx)).trans (Finset.card_le_card hsub)
        have hSR_le : (S.filter (·.isRight)).card ≤ b := by
          calc (S.filter (·.isRight)).card ≤ (Finset.univ.filter (fun v : Fin a ⊕ Fin b => v.isRight)).card :=
                Finset.card_le_card (fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩)
            _ = b := by
                have : (Finset.univ.filter (fun v : Fin a ⊕ Fin b => v.isRight)) = Finset.univ.image Sum.inr := by
                  ext v; cases v <;> simp
                rw [this, Finset.card_image_of_injective _ Sum.inr_injective]; simp
        have hXcomm : ∀ x1 ∈ S, ∀ x2 ∈ S, x1.isLeft → x2.isLeft → ∃ y ∈ S, y.isRight ∧ G.Adj x1 y ∧ G.Adj x2 y := by
          intro x1 hx1 x2 hx2 hx1L hx2L
          let N1 := S.filter (G.Adj x1); let N2 := S.filter (G.Adj x2)
          have hsub1 : N1 ⊆ S.filter (·.isRight) := fun v hv => by
            have hv' := mem_filter.mp hv; refine mem_filter.mpr ⟨hv'.1, ?_⟩
            cases v <;> cases x1 <;> simp at hx1L ⊢; exfalso; have := hG _ _ hv'.2; simp at this
          have hsub2 : N2 ⊆ S.filter (·.isRight) := fun v hv => by
            have hv' := mem_filter.mp hv; refine mem_filter.mpr ⟨hv'.1, ?_⟩
            cases v <;> cases x2 <;> simp at hx2L ⊢; exfalso; have := hG _ _ hv'.2; simp at this
          have hinter : (N1 ∩ N2).Nonempty := by
            by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have hdisj : Disjoint N1 N2 := Finset.disjoint_iff_inter_eq_empty.mpr hempty
            have hu := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
            rw [Finset.card_union_of_disjoint hdisj] at hu
            have h1 : t ≤ N1.card := hdegX x1 hx1 hx1L
            have h2 : t ≤ N2.card := hdegX x2 hx2 hx2L
            omega
          obtain ⟨y, hy⟩ := hinter
          have hy1 := mem_filter.mp (mem_inter.mp hy).1
          have hy2 := mem_filter.mp (mem_inter.mp hy).2
          exact ⟨y, hy1.1, (mem_filter.mp (hsub1 (mem_inter.mp hy).1)).2, hy1.2, hy2.2⟩
        obtain ⟨v0, hv0⟩ := hSne
        have hexX : ∃ x0 ∈ S, x0.isLeft := by
          cases v0 with
          | inl x => exact ⟨Sum.inl x, hv0, rfl⟩
          | inr y =>
            have hpos := hdegS (Sum.inr y) hv0
            obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter (G.Adj (Sum.inr y))).card)
            have hw' := mem_filter.mp hw
            have hL : w.isLeft := by cases w with | inr _ => exfalso; have := hG _ _ hw'.2; simp at this | inl _ => rfl
            exact ⟨w, hw'.1, hL⟩
        obtain ⟨x0, hx0, hx0L⟩ := hexX
        haveI : Nonempty (S : Set (Fin a ⊕ Fin b)) := ⟨⟨x0, hx0⟩⟩
        rw [SimpleGraph.connected_iff_exists_forall_reachable]
        refine ⟨⟨x0, hx0⟩, fun ⟨u, hu⟩ => ?_⟩
        cases u with
        | inl x =>
          obtain ⟨y, hyS, _, hx0y, hxy⟩ := hXcomm x0 hx0 (Sum.inl x) hu hx0L rfl
          have h1 : (G.induce (S : Set (Fin a ⊕ Fin b))).Adj ⟨x0, hx0⟩ ⟨y, hyS⟩ := hx0y
          have h2 : (G.induce (S : Set (Fin a ⊕ Fin b))).Adj ⟨y, hyS⟩ ⟨Sum.inl x, hu⟩ := hxy.symm
          exact h1.reachable.trans h2.reachable
        | inr y =>
          have hpos := hdegS (Sum.inr y) hu
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter (G.Adj (Sum.inr y))).card)
          have hw' := mem_filter.mp hw
          have hL : w.isLeft := by cases w with | inr _ => exfalso; have := hG _ _ hw'.2; simp at this | inl _ => rfl
          obtain ⟨y', hy'S, _, hx0y', hwy'⟩ := hXcomm x0 hx0 w hw'.1 hx0L hL
          have h1 : (G.induce (S : Set (Fin a ⊕ Fin b))).Adj ⟨x0, hx0⟩ ⟨y', hy'S⟩ := hx0y'
          have h2 : (G.induce (S : Set (Fin a ⊕ Fin b))).Adj ⟨y', hy'S⟩ ⟨w, hw'.1⟩ := hwy'.symm
          have h3 : (G.induce (S : Set (Fin a ⊕ Fin b))).Adj ⟨w, hw'.1⟩ ⟨Sum.inr y, hu⟩ := hw'.2.symm
          exact (h1.reachable.trans h2.reachable).trans h3.reachable
      | inr zy =>
        -- For `y ∈ S` (right side), deleting `zy` (also right side) loses 0 neighbors of `y`!
        have hdegY : ∀ y ∈ S, y.isRight → t ≤ (S.filter (G.Adj y)).card := by
          intro y hy hyR
          have hsub : H.filter (G.Adj y) ⊆ S.filter (G.Adj y) := by
            intro w hw; simp only [S, mem_filter, mem_erase] at hw ⊢
            refine ⟨⟨fun hwz => ?_, hw.1⟩, hw.2⟩
            subst hwz; have := hG _ _ hw.2; cases y <;> simp at hyR this
          exact (hdeg y (mem_of_mem_erase hy)).trans (Finset.card_le_card hsub)
        exact hconn_of S hSne (fun x hx _ => by have := hdegS x hx; omega) (fun y hy _ => hdegS y hy)
          (hYcomm_full S t hdegY (by have := hHL_le S; omega))
    -- Transport connectedness from `G.induce S` to `GH.induce {w | w ≠ ⟨z, hz⟩}` via obvious equiv!
    let e : (S : Set (Fin a ⊕ Fin b)) ≃ {w : (H : Set (Fin a ⊕ Fin b)) | w ≠ ⟨z, hz⟩} :=
      { toFun := fun ⟨v, hv⟩ => ⟨⟨v, mem_of_mem_erase hv⟩, fun h => (ne_of_mem_erase hv) (congrArg Subtype.val h)⟩
        invFun := fun ⟨⟨v, hv⟩, hne⟩ => ⟨v, mem_erase.mpr ⟨fun h => hne (Subtype.ext h), hv⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    haveI : Nonempty (S : Set (Fin a ⊕ Fin b)) := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
    haveI : Nonempty {w : (H : Set (Fin a ⊕ Fin b)) | w ≠ ⟨z, hz⟩} :=
      ⟨e (Classical.arbitrary _)⟩
    rw [SimpleGraph.connected_iff_exists_forall_reachable] at hconnS ⊢
    obtain ⟨u0, hu0⟩ := hconnS
    refine ⟨e u0, fun w => ?_⟩
    obtain ⟨p⟩ := hu0 (e.symm w)
    have hwalk : (GH.induce {w | w ≠ ⟨z, hz⟩}).Walk (e u0) (e (e.symm w)) :=
      p.map ⟨e, fun {x y} h => h⟩
    rw [e.apply_symm_apply] at hwalk
    exact ⟨hwalk⟩

-- Wrapper applying `BipGHLM` to a 2-connected induced bipartite subset `H ⊆ Fin a ⊕ Fin b`!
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

lemma walk_len_le_two_left {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (hG : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    {x y : Fin a ⊕ Fin b} (P : G.Walk x y) (hP : P.IsPath) :
    P.length ≤ 2 * a := by
  -- Every 2 consecutive vertices of `P` contain a Left vertex, and `P.support` is nodup!
  have hL : (P.support.filter (·.isLeft)).length ≤ a := by
    have hnd := hP.support_nodup.filter (·.isLeft)
    have hcard : (P.support.filter (·.isLeft)).toFinset.card = (P.support.filter (·.isLeft)).length :=
      List.toFinset_card_of_nodup hnd
    rw [← hcard]
    calc _ ≤ (Finset.univ.filter (fun v : Fin a ⊕ Fin b => v.isLeft)).card :=
          Finset.card_le_card fun v hv => by simp only [List.mem_toFinset, List.mem_filter] at hv; simp [hv.2]
      _ = a := by
          have : (Finset.univ.filter (fun v : Fin a ⊕ Fin b => v.isLeft)) = Finset.univ.image Sum.inl := by
            ext v; cases v <;> simp
          rw [this, Finset.card_image_of_injective _ Sum.inl_injective]; simp
  -- By induction on `P`: `P.length ≤ 2 * (P.support.filter (·.isLeft)).length`!
  have hwalk : ∀ {u v : Fin a ⊕ Fin b} (Q : G.Walk u v),
      Q.length ≤ 2 * (Q.support.filter (·.isLeft)).length - (if u.isLeft ∧ v.isLeft then 2 else if u.isLeft ∨ v.isLeft then 1 else 0) := by
    intro u v Q; induction Q with
    | nil => cases u <;> simp
    | @cons u w v hadj Q' ih =>
      simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.support_cons, List.filter_cons]
      rcases hG u w hadj with ⟨huL, hwR⟩ | ⟨huR, hwL⟩
      · have hwL : ¬ (w.isLeft = true) := by cases w <;> simp_all
        simp only [huL, ↓reduceIte, List.length_cons]
        simp only [hwL, false_and, false_or] at ih
        cases hv : v.isLeft
        · simp [hv] at ih ⊢; omega
        · have hv_mem : 1 ≤ (Q'.support.filter (·.isLeft)).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨Q'.end_mem_support, hv⟩)
          simp [hv] at ih ⊢; omega
      · have huL : ¬ (u.isLeft = true) := by cases u <;> simp_all
        have hw_mem : 1 ≤ (Q'.support.filter (·.isLeft)).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨Q'.start_mem_support, hwL⟩)
        simp only [huL, ↓reduceIte]
        simp only [hwL, true_and, true_or] at ih
        cases hv : v.isLeft <;> simp [hv] at ih ⊢ <;> omega
  have := hwalk P; omega

/-! ### Part 4: Piecewise-Convex Endpoint Soundness of `checkTcoresR3` -/

lemma convex_quad_le_endpoints (n lo hi A B C : ℕ) (hlo : lo ≤ n) (hhi : n ≤ hi)
    (h1 : 1000 * ((lo * lo) / 4) + B * lo + A < C * lo)
    (h2 : 1000 * ((hi * hi) / 4) + B * hi + A < C * hi) :
    1000 * ((n * n) / 4) + B * n + A < C * n := by
  -- Use `4 * ((x*x)/4) ≤ x*x` and `4 * ((x*x)/4) ≥ x*x - 1` (since `x^2 % 4 ∈ {0, 1}`)!
  -- Wait: for integers, is `f(n) = 250 * n^2` exact? `1000 * (n*n/4) = 250 * (n*n - n%2)`!
  -- Specifically: `(n * n) / 4 = (n * n - n % 2) / 4`, and `4 ∣ (n*n - n%2)` so `1000 * ((n*n)/4) = 250 * (n*n - n%2)`!
  -- Wait: could `(n*n - n%2)` jump by +250 at an even `n` between odd `lo` and odd `hi`?!
  -- Check: at `n = lo + 1` (even), `n^2` vs `lo^2 - 1`: `f_even(n) = 250 * n^2`, while `f_odd(lo) = 250 * lo^2 - 250`!
  -- Wait: for `n` strictly between `lo` and `hi` (`lo + 1 ≤ n ≤ hi - 1`), `(n - lo) * (hi - n) ≥ 1`, so
  -- `lo * hi - n^2`... Wait: `250 * n^2 ≤ (hi-n)/(hi-lo) * 250*lo^2 + (n-lo)/(hi-lo) * 250*hi^2 - 250*(n-lo)*(hi-n)`!
  -- Since `(n - lo) * (hi - n) ≥ 1`, the Jensen deficit `250 * (n - lo) * (hi - n) ≥ 250` COMPLETELY ABSORBS THE `-250` PARITY DROP AT ODD ENDPOINTS!!
  -- WHOA!! CHECK THAT ALGEBRA!
  -- `(hi - lo) * (n^2 - n%2) ≤ (hi - n) * (lo^2 - lo%2) + (n - lo) * (hi^2 - hi%2)`!
  -- Difference RHS - LHS = `(hi - lo) * ((n - lo)*(hi - n) + n%2) - (hi - n)*(lo%2) - (n - lo)*(hi%2)`!
  -- Since `lo%2 ≤ 1` and `hi%2 ≤ 1`: `(hi - n)*(lo%2) + (n - lo)*(hi%2) ≤ (hi - n) + (n - lo) = hi - lo`!
  -- And when `lo < n < hi`, `(n - lo)*(hi - n) ≥ 1`, so `(hi - lo) * (n - lo) * (hi - n) ≥ hi - lo`!!
  -- SO `1000 * ((n*n)/4)` IS **100% DISCRETE-CONVEX ON ALL INTEGERS `ℕ`**!!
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
  have h1' : (hi - n : ℤ) * (250 * ((lo : ℤ) * lo - lo % 2) + B * lo + A) < (hi - n : ℤ) * (C * lo) :=
    mul_lt_mul_of_pos_left h1 (by omega)
  have h2' : (n - lo : ℤ) * (250 * ((hi : ℤ) * hi - hi % 2) + B * hi + A) < (n - lo : ℤ) * (C * hi) :=
    mul_lt_mul_of_pos_left h2 (by omega)
  nlinarith

lemma affine_lt_of_endpoints (n lo hi slope const C : ℕ) (hlo : lo ≤ n) (hhi : n ≤ hi)
    (h1 : slope * lo + const < C * lo) (h2 : slope * hi + const < C * hi) :
    slope * n + const < C * n := by
  by_cases h1eq : n = lo; · subst h1eq; exact h1
  by_cases h2eq : n = hi; · subst h2eq; exact h2
  zify at h1 h2 ⊢
  have h1' := mul_lt_mul_of_pos_left h1 (show (0 : ℤ) < hi - n by omega)
  have h2' := mul_lt_mul_of_pos_left h2 (show (0 : ℤ) < n - lo by omega)
  have hsum : (hi - lo : ℤ) * (slope * n + const) < (hi - lo : ℤ) * (C * n) := by linarith
  exact lt_of_mul_lt_mul_left hsum (by omega)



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

lemma affine_le_endpoints_gen (n lo hi A B C D : ℕ) (hlo : lo ≤ n) (hhi : n ≤ hi)
    (h1 : B * lo + A ≤ C * lo + D) (h2 : B * hi + A ≤ C * hi + D) :
    B * n + A ≤ C * n + D := by
  by_cases h1eq : n = lo; · subst h1eq; exact h1
  by_cases h2eq : n = hi; · subst h2eq; exact h2
  zify at h1 h2 ⊢
  have h1' := mul_le_mul_of_nonneg_left h1 (show (0 : ℤ) ≤ hi - n by omega)
  have h2' := mul_le_mul_of_nonneg_left h2 (show (0 : ℤ) ≤ n - lo by omega)
  have hsum : (hi - lo : ℤ) * (B * n + A) ≤ (hi - lo : ℤ) * (C * n + D) := by linarith
  exact le_of_mul_le_mul_left hsum (by omega)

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

lemma ePiece_lt_endpoints (n nlo nhi deg_top n_cap rect A B C1 D1 : ℕ)
    (hnlo : nlo ≤ n) (hnhi : n ≤ nhi)
    (hdeg_le : ¬ (nhi ≤ 2 * deg_top) → 2 * deg_top ≤ nlo)
    (h1 : 1000 * (if nhi ≤ 2 * deg_top then (nlo * nlo) / 4 else if n_cap ≤ nlo then rect else deg_top * (nlo - deg_top)) + B * nlo + A < C1 * nlo + D1)
    (h2 : 1000 * (if nhi ≤ 2 * deg_top then (nhi * nhi) / 4 else if n_cap ≤ nlo then rect else deg_top * (nhi - deg_top)) + B * nhi + A < C1 * nhi + D1) :
    1000 * (if nhi ≤ 2 * deg_top then (n * n) / 4 else if n_cap ≤ nlo then rect else deg_top * (n - deg_top)) + B * n + A < C1 * n + D1 := by
  by_cases hc1 : nhi ≤ 2 * deg_top
  · simp only [hc1, ↓reduceIte] at h1 h2 ⊢
    exact convex_quad_le_endpoints_gen n nlo nhi A B C1 D1 hnlo hnhi h1 h2
  · simp only [hc1, ↓reduceIte] at h1 h2 ⊢
    by_cases hc2 : n_cap ≤ nlo
    · simp only [hc2, ↓reduceIte] at h1 h2 ⊢
      have := affine_lt_endpoints_gen n nlo nhi (1000 * rect + A) B C1 D1 hnlo hnhi (by omega) (by omega)
      omega
    · simp only [hc2, ↓reduceIte] at h1 h2 ⊢
      have h2d : 2 * deg_top ≤ nlo := hdeg_le hc1
      have hsub_eq : ∀ k, deg_top ≤ k → 1000 * (deg_top * (k - deg_top)) + 1000 * deg_top * deg_top =
          (1000 * deg_top) * k := fun k hk => by zify [hk]; ring
      have h1' : (1000 * deg_top + B) * nlo + A < C1 * nlo + (D1 + 1000 * deg_top * deg_top) := by
        have := hsub_eq nlo (by omega); nlinarith
      have h2' : (1000 * deg_top + B) * nhi + A < C1 * nhi + (D1 + 1000 * deg_top * deg_top) := by
        have := hsub_eq nhi (by omega); nlinarith
      have hmid := affine_lt_endpoints_gen n nlo nhi A (1000 * deg_top + B) C1
        (D1 + 1000 * deg_top * deg_top) hnlo hnhi h1' h2'
      have := hsub_eq n (by omega); nlinarith

lemma pieceOk_contra (n N n_max nlo nhi deg_top n_cap rect lam C mb bad_below eK wK eHr wHr w_sl w_co : ℕ)
    (hnlo : nlo ≤ n) (hnhi : n ≤ nhi) (hn1 : 1 ≤ n) (hnlo1 : 1 ≤ nlo)
    (hn_le_N : n ≤ N) (hN_le_max : N ≤ n_max)
    (hdeg_le : ¬ (nhi ≤ 2 * deg_top) → 2 * deg_top ≤ nlo)
    (hnmax_cut : n < n_max → nhi < n_max)
    (hpot : C * (N - 1) ≤ 1000 * eK + lam * wK)
    (hpeel : 1000 * eK + lam * wK ≤ 1000 * eHr + lam * wHr + mb * (N - n) + lam * bad_below)
    (heq_case : N = n → eK = eHr ∧ wK = wHr)
    (heHr : eHr ≤ (if nhi ≤ 2 * deg_top then (n * n) / 4 else if n_cap ≤ nlo then rect else deg_top * (n - deg_top)))
    (hwHr : wHr ≤ w_sl * n + w_co)
    (hpok : ([nlo, nhi].all fun k =>
      let eP := if nhi ≤ 2 * deg_top then (k * k) / 4 else if n_cap ≤ nlo then rect else deg_top * (k - deg_top)
      let vh := 1000 * eP + lam * (w_sl * k + w_co)
      decide (vh < C * (k - 1)) &&
      if k < n_max then
        decide (vh + mb + lam * bad_below < C * k) &&
        decide (vh + mb * (n_max - k) + lam * bad_below < C * (n_max - 1))
      else true) = true) : False := by
  let eP (k : ℕ) : ℕ :=
    if nhi ≤ 2 * deg_top then (k * k) / 4 else if n_cap ≤ nlo then rect else deg_top * (k - deg_top)
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hpok
  obtain ⟨⟨hp_lo1, hp_lo2⟩, ⟨hp_hi1, hp_hi2⟩⟩ := hpok
  have hHr_val : 1000 * eHr + lam * wHr ≤ 1000 * eP n + lam * (w_sl * n + w_co) := by
    have := Nat.mul_le_mul_left lam hwHr
    change eHr ≤ eP n at heHr
    omega
  by_cases hKN : N = n
  · have hlt := ePiece_lt_endpoints n nlo nhi deg_top n_cap rect (lam * w_co + C) (lam * w_sl) C 0
      hnlo hnhi hdeg_le
      (by rw [Nat.mul_sub C nlo 1, mul_one] at hp_lo1; rw [Nat.mul_add, ← mul_assoc] at hp_lo1; omega)
      (by rw [Nat.mul_sub C nhi 1, mul_one] at hp_hi1; rw [Nat.mul_add, ← mul_assoc] at hp_hi1; omega)
    obtain ⟨heEq, hwEq⟩ := heq_case hKN
    rw [heEq, hwEq, hKN, Nat.mul_sub C n 1, mul_one] at hpot
    rw [Nat.mul_add, ← mul_assoc] at hHr_val
    change 1000 * eP n + lam * w_sl * n + (lam * w_co + C) < C * n + 0 at hlt
    omega
  · have hn_lt : n < n_max := by omega
    have hnlo_lt : nlo < n_max := by omega
    have hnhi_lt : nhi < n_max := hnmax_cut hn_lt
    simp only [hnlo_lt, hnhi_lt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hp_lo2 hp_hi2
    have hN1 : 1000 * eP n + lam * (w_sl * n + w_co) + mb + lam * bad_below < C * n := by
      have h := ePiece_lt_endpoints n nlo nhi deg_top n_cap rect (lam * w_co + mb + lam * bad_below) (lam * w_sl) C 0
        hnlo hnhi hdeg_le
        (by have := hp_lo2.1; rw [Nat.mul_add, ← mul_assoc] at this; omega)
        (by have := hp_hi2.1; rw [Nat.mul_add, ← mul_assoc] at this; omega)
      rw [Nat.mul_add, ← mul_assoc]; change 1000 * eP n + lam * w_sl * n + (lam * w_co + mb + lam * bad_below) < C * n + 0 at h; omega
    have hNmax : 1000 * eP n + lam * (w_sl * n + w_co) + mb * (n_max - n) + lam * bad_below < C * (n_max - 1) := by
      have h := ePiece_lt_endpoints n nlo nhi deg_top n_cap rect (lam * w_co + mb * n_max + lam * bad_below) (lam * w_sl) mb (C * (n_max - 1))
        hnlo hnhi hdeg_le
        (by have := hp_lo2.2; rw [Nat.mul_add, ← mul_assoc, Nat.mul_sub mb n_max nlo] at this; have := Nat.mul_le_mul_left mb (le_of_lt hnlo_lt); omega)
        (by have := hp_hi2.2; rw [Nat.mul_add, ← mul_assoc, Nat.mul_sub mb n_max nhi] at this; have := Nat.mul_le_mul_left mb (le_of_lt hnhi_lt); omega)
      rw [Nat.mul_add, ← mul_assoc, Nat.mul_sub mb n_max n]
      have := Nat.mul_le_mul_left mb (le_of_lt hn_lt)
      change 1000 * eP n + lam * w_sl * n + (lam * w_co + mb * n_max + lam * bad_below) < mb * n + C * (n_max - 1) at h
      omega
    have hN_lo : n + 1 ≤ N := by omega
    have hN_mid : 1000 * eP n + lam * (w_sl * n + w_co) + mb * (N - n) + lam * bad_below < C * (N - 1) := by
      have h1_N : 1 ≤ N := by omega
      have h1_max : 1 ≤ n_max := by omega
      have hle_max : n ≤ n_max := by omega
      zify [h1_N, h1_max, hn_le_N, hle_max] at hN1 hNmax hN_lo hN_le_max ⊢
      by_cases heq1 : (N : ℤ) = (n : ℤ) + 1
      · rw [heq1]; linarith
      by_cases heq2 : (N : ℤ) = (n_max : ℤ)
      · rw [heq2]; linarith
      have hm1 := mul_lt_mul_of_pos_left hN1 (show (0 : ℤ) < n_max - N by omega)
      have hm2 := mul_lt_mul_of_pos_left hNmax (show (0 : ℤ) < N - (n + 1) by omega)
      have hsum : (n_max - (n + 1) : ℤ) * (1000 * eP n + lam * (w_sl * n + w_co) +
          mb * (N - n) + lam * bad_below) < (n_max - (n + 1) : ℤ) * (C * (N - 1)) := by
        linarith
      exact lt_of_mul_lt_mul_left hsum (by omega)
    omega

lemma noPeel_contra (aR yR lam C W delta n_max N eK deg_lim : ℕ)
    (hnmax : n_max = aR + yR) (haR : 1 ≤ aR) (hyR : 1 ≤ yR) (hyR_le : yR ≤ aR)
    (hN3 : 3 ≤ N) (hN_lo : 2 * delta ≤ N) (hN_hi : N ≤ n_max)
    (hpotW : C * (N - 1) ≤ 1000 * eK + lam * W * N)
    (he_sq : eK ≤ (N * N) / 4) (he_rect : eK ≤ aR * yR)
    (hdl_le : deg_lim ≤ yR) (hdeg_e : 2 * deg_lim ≤ N → eK ≤ deg_lim * (N - deg_lim))
    (hok : (let p1_hi := min (2 * deg_lim) n_max
      let ok1 := if 2 * delta ≤ p1_hi then
        [2 * delta, p1_hi].all fun n =>
          decide (1000 * min (aR * yR) ((n * n) / 4) + lam * W * n < C * (n - 1))
        else true
      let p2_lo := max (2 * delta) (2 * deg_lim)
      let ok2 := if p2_lo ≤ n_max then
        ([p2_lo, n_max].all fun n => decide (1000 * (deg_lim * (n - deg_lim)) + lam * W * n < C * (n - 1))) ||
        ([p2_lo, n_max].all fun n => decide (1000 * (aR * yR) + lam * W * n < C * (n - 1)))
        else true
      ok1 && ok2) = true) : False := by
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hok1, hok2⟩ := hok
  by_cases hle2d : N ≤ 2 * deg_lim
  · have hp1 : 2 * delta ≤ min (2 * deg_lim) n_max := by omega
    simp only [hp1, ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hok1
    have hmin_eq : ∀ n ≤ 2 * deg_lim, min (aR * yR) ((n * n) / 4) = (n * n) / 4 := by
      intro n hn; apply min_eq_right
      have : n * n ≤ 4 * (aR * yR) := by nlinarith
      omega
    rw [hmin_eq (2 * delta) (by omega), hmin_eq (min (2 * deg_lim) n_max) (min_le_left _ _)] at hok1
    have h2d_pos : 1 ≤ 2 * delta := by
      by_contra h0; have hd0 : delta = 0 := by omega
      subst hd0; simp at hok1
    have hC_d : C * (2 * delta - 1) + C = C * (2 * delta) := by
      rw [Nat.mul_sub, mul_one]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right C (by omega))
    have hC_p : C * (min (2 * deg_lim) n_max - 1) + C = C * min (2 * deg_lim) n_max := by
      rw [Nat.mul_sub, mul_one]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right C (by omega))
    have hlt_n := convex_quad_le_endpoints N (2 * delta) (min (2 * deg_lim) n_max) C (lam * W) C
      hN_lo (by omega) (by omega) (by omega)
    have hC_k : C * (N - 1) + C = C * N := by
      rw [Nat.mul_sub, mul_one]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right C (by omega))
    omega
  · have hp2 : max (2 * delta) (2 * deg_lim) ≤ n_max := by omega
    simp only [hp2, ↓reduceIte, Bool.or_eq_true, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true, decide_eq_true_eq] at hok2
    rcases hok2 with ⟨hl1, hl2⟩ | ⟨hc1, hc2⟩
    · have hlo : max (2 * delta) (2 * deg_lim) ≤ N := by omega
      have hdeg_lin : ∀ n, 1 ≤ n → deg_lim ≤ n →
          1000 * (deg_lim * (n - deg_lim)) + lam * W * n < C * (n - 1) →
          (1000 * deg_lim + lam * W) * n + C < C * n + 1000 * deg_lim * deg_lim := by
        intro n hn1 hnd hlt
        have h1 : deg_lim * (n - deg_lim) + deg_lim * deg_lim = deg_lim * n := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hnd]
        have h2 : C * (n - 1) + C = C * n := by
          rw [Nat.mul_sub, mul_one]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right C hn1)
        have h3 : (1000 * deg_lim + lam * W) * n = 1000 * (deg_lim * n) + lam * W * n := by ring
        have h4 : 1000 * (deg_lim * (n - deg_lim)) + 1000 * (deg_lim * deg_lim) = 1000 * (deg_lim * n) := by
          rw [← Nat.mul_add, h1]
        have h5 : 1000 * deg_lim * deg_lim = 1000 * (deg_lim * deg_lim) := by ring
        omega
      have hm1 : 1 ≤ max (2 * delta) (2 * deg_lim) := by
        by_contra h0; have hz : max (2 * delta) (2 * deg_lim) = 0 := by omega
        rw [hz] at hl1; simp at hl1
      have h1' := hdeg_lin (max (2 * delta) (2 * deg_lim)) hm1 (by omega) hl1
      have h2' := hdeg_lin n_max (by omega) (by omega) hl2
      have hmid : (1000 * deg_lim + lam * W) * N + C < C * N + 1000 * deg_lim * deg_lim :=
        affine_lt_endpoints_gen N (max (2 * delta) (2 * deg_lim)) n_max C
          (1000 * deg_lim + lam * W) C (1000 * deg_lim * deg_lim) hlo hN_hi h1' h2'
      have hed := hdeg_e (by omega)
      have h1 : deg_lim * (N - deg_lim) + deg_lim * deg_lim = deg_lim * N := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : deg_lim ≤ N)]
      have h2 : C * (N - 1) + C = C * N := by
        rw [Nat.mul_sub, mul_one]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right C (by omega))
      have h3 : (1000 * deg_lim + lam * W) * N = 1000 * (deg_lim * N) + lam * W * N := by ring
      have h4 : 1000 * (deg_lim * (N - deg_lim)) + 1000 * (deg_lim * deg_lim) = 1000 * (deg_lim * N) := by
        rw [← Nat.mul_add, h1]
      have h5 : 1000 * deg_lim * deg_lim = 1000 * (deg_lim * deg_lim) := by ring
      omega
    · have hlo : max (2 * delta) (2 * deg_lim) ≤ N := by omega
      have hm1 : 1 ≤ max (2 * delta) (2 * deg_lim) := by
        by_contra h0; have hz : max (2 * delta) (2 * deg_lim) = 0 := by omega
        rw [hz] at hc1; simp at hc1
      have h1' : lam * W * max (2 * delta) (2 * deg_lim) + (1000 * (aR * yR) + C) < C * max (2 * delta) (2 * deg_lim) := by
        have hC_m : C * (max (2 * delta) (2 * deg_lim) - 1) + C = C * max (2 * delta) (2 * deg_lim) := by
          rw [Nat.mul_sub, mul_one]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right C hm1)
        omega
      have h2' : lam * W * n_max + (1000 * (aR * yR) + C) < C * n_max := by
        have hC_n : C * (n_max - 1) + C = C * n_max := by
          rw [Nat.mul_sub, mul_one]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right C (by omega))
        omega
      have hmid := affine_lt_of_endpoints N (max (2 * delta) (2 * deg_lim)) n_max
        (lam * W) (1000 * (aR * yR) + C) C hlo hN_hi h1' h2'
      rw [Nat.mul_sub, mul_one] at hpotW; omega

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

/-! ### Part 4: Maximal `t`-Cores (`maxCore`), `checkTcoresR3_sound`, `epsAllpairsTop1`, `runR3Aux` -/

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

lemma wsScan_props (W t_auto : ℕ) (f : ℕ → ℕ) (ts : List ℕ)
    (hts_get : ∀ i < ts.length, ts.getD i 0 = t_auto + i) :
    let ws := (ts.foldl (fun (acc : ℕ × List ℕ) t =>
      let cw := min acc.1 (f t)
      (cw, acc.2 ++ [cw])) (W, [])).2
    ws.length = ts.length ∧
    (∀ j < ts.length, ws.getD j W = min (if j = 0 then W else ws.getD (j - 1) W) (f (t_auto + j))) := by
  have hfold : ∀ (l : List ℕ) (st : ℕ × List ℕ),
      (st.1 = if st.2.length = 0 then W else st.2.getD (st.2.length - 1) W) →
      (∀ j < st.2.length, st.2.getD j W = min (if j = 0 then W else st.2.getD (j - 1) W) (f (t_auto + j))) →
      (∀ i < l.length, l.getD i 0 = t_auto + st.2.length + i) →
      let res := l.foldl (fun (acc : ℕ × List ℕ) t =>
        let cw := min acc.1 (f t)
        (cw, acc.2 ++ [cw])) st
      res.2.length = st.2.length + l.length ∧
      (∀ j < res.2.length, res.2.getD j W = min (if j = 0 then W else res.2.getD (j - 1) W) (f (t_auto + j))) := by
    intro l; induction l with
    | nil => intro st _ h2 _; exact ⟨by simp, h2⟩
    | cons a t ih =>
      intro st h1 h2 h4; simp only [List.foldl_cons]
      have ha_eq : a = t_auto + st.2.length := by simpa using h4 0 (by simp)
      let cw := min st.1 (f a)
      have hget_app : ∀ j < (st.2 ++ [cw]).length,
          (st.2 ++ [cw]).getD j W = if j < st.2.length then st.2.getD j W else cw := by
        intro j hj
        by_cases hlt : j < st.2.length
        · simp [hlt, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        · have heq : j = st.2.length := by simp at hj; omega
          subst heq; simp [List.getD_eq_getElem?_getD]
      have h1' : cw = if (st.2 ++ [cw]).length = 0 then W else (st.2 ++ [cw]).getD ((st.2 ++ [cw]).length - 1) W := by
        simp only [List.length_append, List.length_singleton, Nat.add_eq_zero, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        rw [hget_app st.2.length (by simp)]; simp
      have h2' : ∀ j < (st.2 ++ [cw]).length, (st.2 ++ [cw]).getD j W =
          min (if j = 0 then W else (st.2 ++ [cw]).getD (j - 1) W) (f (t_auto + j)) := by
        intro j hj; rw [hget_app j hj]
        by_cases hlt : j < st.2.length
        · simp only [hlt, ↓reduceIte]
          by_cases hj0 : j = 0
          · subst hj0; simpa using h2 0 hlt
          · simp only [hj0, ↓reduceIte]; rw [hget_app (j - 1) (by omega)]
            simp only [show j - 1 < st.2.length by omega, ↓reduceIte]
            simpa [hj0] using h2 j hlt
        · have heq : j = st.2.length := by simp at hj; omega
          subst heq; simp only [lt_irrefl, ↓reduceIte, ← ha_eq]
          by_cases hlen0 : st.2.length = 0
          · simp only [hlen0, ↓reduceIte] at h1 ⊢; rw [← h1]
          · simp only [hlen0, ↓reduceIte] at h1 ⊢
            rw [hget_app (st.2.length - 1) (by simp)]
            simp only [show st.2.length - 1 < st.2.length by omega, ↓reduceIte, ← h1]; rfl
      have h4' : ∀ i < t.length, t.getD i 0 = t_auto + (st.2 ++ [cw]).length + i := by
        intro i hi; have := h4 (i + 1) (by simp; omega); simp only [List.length_append, List.length_singleton]
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
      obtain ⟨a1, a2⟩ := ih (cw, st.2 ++ [cw]) h1' h2' h4'
      have hlen_step : (t.foldl (fun (acc : ℕ × List ℕ) t =>
          let cw' := min acc.1 (f t)
          (cw', acc.2 ++ [cw'])) (cw, st.2 ++ [cw])).2.length = st.2.length + (a :: t).length := by
        simp only [List.length_append, List.length_singleton] at a1
        simp only [List.length_cons]; omega
      exact ⟨hlen_step, a2⟩
  obtain ⟨h1, h2⟩ := hfold ts (W, []) rfl (fun _ h => by simp at h)
    (fun i hi => by simp only [List.length_nil, Nat.add_zero]; exact hts_get i hi)
  have hlen : (ts.foldl (fun (acc : ℕ × List ℕ) t =>
      let cw := min acc.1 (f t)
      (cw, acc.2 ++ [cw])) (W, [])).2.length = ts.length := by simpa using h1
  exact ⟨hlen, fun j hj => h2 j (by omega)⟩

lemma sortDedupNat_no_cut_between (rawCuts : List ℕ) (ci : ℕ)
    (hci_lt : ci < (sortDedupNat rawCuts).length - 1) (x : ℕ) (hx : x ∈ rawCuts) :
    ¬ ((sortDedupNat rawCuts).getD ci 0 < x ∧ x ≤ (sortDedupNat rawCuts).getD (ci + 1) 0 - 1) := by
  intro ⟨h1, h2⟩
  obtain ⟨hpw, hmem⟩ := sortDedupNat_props rawCuts
  have hx_mem : x ∈ sortDedupNat rawCuts := (hmem x).mpr hx
  obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hx_mem
  have hci0 : ci < (sortDedupNat rawCuts).length := by omega
  have hci1 : ci + 1 < (sortDedupNat rawCuts).length := by omega
  have hget0 : (sortDedupNat rawCuts).getD ci 0 = (sortDedupNat rawCuts)[ci] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hci0]; rfl
  have hget1 : (sortDedupNat rawCuts).getD (ci + 1) 0 = (sortDedupNat rawCuts)[ci + 1] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hci1]; rfl
  rw [hget0] at h1; rw [hget1] at h2
  have hpw_get := List.pairwise_iff_getElem.mp hpw
  by_cases hj1 : j ≤ ci
  · by_cases hje : j = ci
    · subst hje; omega
    · have := hpw_get j ci hj_lt hci0 (by omega); omega
  · by_cases hje : j = ci + 1
    · subst hje; omega
    · have := hpw_get (ci + 1) j hci1 hj_lt (by omega); omega

lemma checkTcoresR3_sound {a y aR yR m d1 d2 d3 lam C W W1 W2 W3 delta t_auto : ℕ}
    (hGHLM : BipGHLM)
    (ha_le : a ≤ aR) (hy_le : y ≤ yR)
    (hR_le : aR ≤ m - 2) (haR : 1 ≤ aR) (hyR : 1 ≤ yR) (hyR_le : yR ≤ aR)
    (hR : SimpleGraph (Fin a ⊕ Fin y))
    (hRb : ∀ u v, hR.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (w1 w2 w3 w_cap : Fin a ⊕ Fin y → ℕ)
    (hK : Finset (Fin a ⊕ Fin y))
    (hKcard : 3 ≤ hK.card)
    (hKdeg : ∀ v ∈ hK, delta ≤ (hK.filter (hR.Adj v)).card)
    (hw1 : ∀ v ∈ hK, w1 v ≤ W1) (hw2 : ∀ v ∈ hK, w2 v ≤ W2) (hw3 : ∀ v ∈ hK, w3 v ≤ W3)
    (hW1 : W1 ≤ dCSharp m d1) (hW2 : W2 ≤ dCSharp m d2) (hW3 : W3 ≤ dCSharp m d3)
    (hwcap_le : ∀ v ∈ hK, w_cap v ≤ W ∧ w_cap v ≤ w1 v + w2 v + w3 v)
    (htrade : ∀ x y, x ≠ y → ∀ k ℓ : ℕ, 3 ≤ k →
      (∀ j : ℕ, j < k → ∃ P : hR.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧
        P.length ≤ (if x.isLeft = y.isLeft then 2 * m - 4 else 2 * m - 3)) →
      w1 y ≤ tradeT m d1 k (w1 x) ∧ w2 y ≤ tradeT m d2 k (w2 x) ∧ w3 y ≤ tradeT m d3 k (w3 x))
    (ht_auto : t_auto = max delta ((aR + 2) / 2))
    (hphi : phi1 hK (fun v => C - lam * w_cap v) < 1000 * bipEdgesIn hR hK)
    (hC_big : lam * W + 1000 < C)
    (hchk : checkTcoresR3 m d1 d2 d3 aR yR lam C W W1 W2 W3 delta t_auto = true) :
    False := by
  let n_max := aR + yR
  have hpot : C * (hK.card - 1) ≤ 1000 * bipEdgesIn hR hK + lam * ∑ v ∈ hK, w_cap v := by
    unfold phi1 at hphi
    have hmax_le : ((hK.image (fun v => C - lam * w_cap v)).max.getD 0) ≤ C := by
      cases hm : (hK.image (fun v => C - lam * w_cap v)).max with
      | bot => exact Nat.zero_le C
      | coe x =>
        change x ≤ C
        have hx := Finset.mem_of_max hm; simp only [mem_image] at hx
        obtain ⟨v, _, rfl⟩ := hx; omega
    have hle_sum : lam * ∑ v ∈ hK, w_cap v ≤ C * hK.card := by
      calc lam * ∑ v ∈ hK, w_cap v = ∑ v ∈ hK, lam * w_cap v := Finset.mul_sum _ _ _
        _ ≤ ∑ _v ∈ hK, C := Finset.sum_le_sum fun v hv => by
            have := Nat.mul_le_mul_left lam (hwcap_le v hv).1; omega
        _ = C * hK.card := by simp [Nat.mul_comm]
    have hsum_u : ∑ v ∈ hK, (C - lam * w_cap v) = C * hK.card - lam * ∑ v ∈ hK, w_cap v := by
      have hle_v : ∀ v ∈ hK, lam * w_cap v ≤ C := fun v hv => by
        have := (hwcap_le v hv).1; have := Nat.mul_le_mul_left lam this; omega
      have hadd : (∑ v ∈ hK, (C - lam * w_cap v)) + ∑ v ∈ hK, (lam * w_cap v) = ∑ _v ∈ hK, C := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v hv => Nat.sub_add_cancel (hle_v v hv)
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm, ← Finset.mul_sum] at hadd; omega
    have hC_le : C ≤ C * hK.card := Nat.le_mul_of_pos_right C (by omega)
    have hC_sub : C * (hK.card - 1) + C = C * hK.card := by
      rw [Nat.mul_sub, mul_one]; exact Nat.sub_add_cancel hC_le
    rw [hsum_u] at hphi
    omega
  have hside_lo : ∀ (H : Finset (Fin a ⊕ Fin y)) (t : ℕ), H.Nonempty →
      (∀ v ∈ H, t ≤ (H.filter (hR.Adj v)).card) →
      2 * t ≤ H.card ∧ (1 ≤ t → t ≤ (H.filter (·.isLeft)).card ∧ t ≤ (H.filter (·.isRight)).card) := by
    intro H t hHne hHdeg
    have hadj_ne : ∀ u v, hR.Adj u v → u.isLeft ≠ v.isLeft := fun u v huv => by
      rcases hRb u v huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · cases u <;> cases v <;> simp at h1 h2 ⊢
      · cases u <;> cases v <;> simp at h1 h2 ⊢
    by_cases ht0 : t = 0
    · subst ht0; exact ⟨by omega, fun h => by omega⟩
    · obtain ⟨v0, hv0⟩ := hHne
      have hd0 := hHdeg v0 hv0
      obtain ⟨v1, hv1⟩ := Finset.card_pos.mp (by omega : 0 < (H.filter (hR.Adj v0)).card)
      have hv1' := mem_filter.mp hv1
      have hd1 := hHdeg v1 hv1'.1
      have hdisj : Disjoint (H.filter (hR.Adj v0)) (H.filter (hR.Adj v1)) := by
        rw [Finset.disjoint_left]; intro z hz0 hz1
        have h1 := hadj_ne v0 v1 hv1'.2
        have h2 := hadj_ne v0 z (mem_filter.mp hz0).2
        have h3 := hadj_ne v1 z (mem_filter.mp hz1).2
        cases v0 <;> cases v1 <;> cases z <;> simp at h1 h2 h3
      have hu := Finset.card_le_card (Finset.union_subset (Finset.filter_subset (hR.Adj v0) H) (Finset.filter_subset (hR.Adj v1) H))
      rw [Finset.card_union_of_disjoint hdisj] at hu
      refine ⟨by omega, fun _ => ?_⟩
      rcases hRb v0 v1 hv1'.2 with ⟨hL0, hR1⟩ | ⟨hR0, hL1⟩
      · have hsubR : H.filter (hR.Adj v0) ⊆ H.filter (·.isRight) := fun w hw => by
          have hw' := mem_filter.mp hw; refine mem_filter.mpr ⟨hw'.1, ?_⟩
          have hne := hadj_ne v0 w hw'.2; cases w <;> simp [hL0] at hne ⊢
        have hsubL : H.filter (hR.Adj v1) ⊆ H.filter (·.isLeft) := fun w hw => by
          have hw' := mem_filter.mp hw; refine mem_filter.mpr ⟨hw'.1, ?_⟩
          have hne := hadj_ne v1 w hw'.2; cases v1 <;> cases w <;> simp at hR1 hne ⊢
        exact ⟨hd1.trans (Finset.card_le_card hsubL), hd0.trans (Finset.card_le_card hsubR)⟩
      · have hsubL : H.filter (hR.Adj v0) ⊆ H.filter (·.isLeft) := fun w hw => by
          have hw' := mem_filter.mp hw; refine mem_filter.mpr ⟨hw'.1, ?_⟩
          have hne := hadj_ne v0 w hw'.2; cases v0 <;> cases w <;> simp at hR0 hne ⊢
        have hsubR : H.filter (hR.Adj v1) ⊆ H.filter (·.isRight) := fun w hw => by
          have hw' := mem_filter.mp hw; refine mem_filter.mpr ⟨hw'.1, ?_⟩
          have hne := hadj_ne v1 w hw'.2; cases w <;> simp [hL1] at hne ⊢
        exact ⟨hd0.trans (Finset.card_le_card hsubL), hd1.trans (Finset.card_le_card hsubR)⟩
  have hK_lo : 2 * delta ≤ hK.card := (hside_lo hK delta (Finset.card_pos.mp (by omega)) hKdeg).1
  have hK_hi : hK.card ≤ n_max := by
    calc hK.card ≤ (Finset.univ : Finset (Fin a ⊕ Fin y)).card := Finset.card_le_univ hK
      _ = a + y := by simp
      _ ≤ n_max := by omega
  -- Helper: checkNoPeel soundness!
  have hnoPeel_contra : ∀ (deg_lim : ℕ), deg_lim ≤ yR →
      (2 * deg_lim ≤ hK.card → bipEdgesIn hR hK ≤ deg_lim * (hK.card - deg_lim)) →
      (let p1_hi := min (2 * deg_lim) n_max
       let ok1 := if 2 * delta ≤ p1_hi then
         [2 * delta, p1_hi].all fun n =>
           decide (1000 * min (aR * yR) ((n * n) / 4) + lam * W * n < C * (n - 1))
         else true
       let p2_lo := max (2 * delta) (2 * deg_lim)
       let ok2 := if p2_lo ≤ n_max then
         ([p2_lo, n_max].all fun n => decide (1000 * (deg_lim * (n - deg_lim)) + lam * W * n < C * (n - 1))) ||
         ([p2_lo, n_max].all fun n => decide (1000 * (aR * yR) + lam * W * n < C * (n - 1)))
         else true
       ok1 && ok2) = true → False := by
    intro deg_lim hdl_le hdeg_e hok
    have hwsum : ∑ v ∈ hK, w_cap v ≤ W * hK.card := by
      calc ∑ v ∈ hK, w_cap v ≤ ∑ _v ∈ hK, W := Finset.sum_le_sum fun v hv => (hwcap_le v hv).1
        _ = W * hK.card := by simp [Nat.mul_comm]
    have hpotW : C * (hK.card - 1) ≤ 1000 * bipEdgesIn hR hK + lam * W * hK.card := by
      have := Nat.mul_le_mul_left lam hwsum; rw [← mul_assoc] at this; omega
    exact noPeel_contra aR yR lam C W delta n_max hK.card (bipEdgesIn hR hK) deg_lim
      rfl haR hyR hyR_le hKcard hK_lo hK_hi hpotW
      (bipEdgesIn_le_sq_div4 hR hK) ((bipEdgesIn_le_rect hR hK).trans (Nat.mul_le_mul ha_le hy_le))
      hdl_le hdeg_e hok
  -- Helper: any bipartite graph on `Fin a ⊕ Fin y` has degeneracy ≤ yR!
  have hdegen_yR : ∀ (H : Finset (Fin a ⊕ Fin y)),
      ∀ S ⊆ H, S.Nonempty → ∃ v ∈ S, (S.filter (hR.Adj v)).card ≤ yR := by
    intro H S _ hSne
    by_cases hL : (S.filter (·.isLeft)).Nonempty
    · obtain ⟨v, hv⟩ := hL; have hv' := mem_filter.mp hv
      refine ⟨v, hv'.1, ?_⟩
      calc (S.filter (hR.Adj v)).card ≤ (Finset.univ.filter fun w : Fin a ⊕ Fin y => w.isRight).card := by
            apply Finset.card_le_card; intro w hw; simp only [mem_filter, mem_univ, true_and] at hw ⊢
            rcases hRb v w hw.2 with ⟨_, hRw⟩ | ⟨hRv, _⟩
            · exact hRw
            · have hvL := hv'.2; cases v <;> simp at hRv hvL
        _ ≤ yR := by
            have : (Finset.univ.filter fun w : Fin a ⊕ Fin y => w.isRight) = Finset.univ.image Sum.inr := by
              ext w; cases w <;> simp
            rw [this, Finset.card_image_of_injective _ Sum.inr_injective]; simp; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hL
      obtain ⟨v, hv⟩ := hSne; refine ⟨v, hv, ?_⟩
      have h0 : (S.filter (hR.Adj v)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro w hw hadj
        have hvR : v.isRight := by
          cases v with
          | inr _ => rfl
          | inl x => exfalso; have : Sum.inl x ∈ S.filter (·.isLeft) := mem_filter.mpr ⟨hv, rfl⟩; rw [hL] at this; simp at this
        have hwL : w.isLeft := by
          rcases hRb v w hadj with ⟨hLv, _⟩ | ⟨_, hLw⟩
          · cases v <;> simp at hLv hvR
          · exact hLw
        have : w ∈ S.filter (·.isLeft) := mem_filter.mpr ⟨hw, hwL⟩; rw [hL] at this; simp at this
      omega
  unfold checkTcoresR3 at hchk
  simp only [show ¬ (aR + yR < 2 * delta) by omega, ↓reduceIte] at hchk
  by_cases hta_gt : yR < t_auto
  · simp only [hta_gt, ↓reduceIte] at hchk
    exact hnoPeel_contra yR (le_refl yR) (fun h2d => degen_edges_le hR hRb hK (hdegen_yR hK) h2d) hchk
  · simp only [hta_gt, ↓reduceIte] at hchk
    set ts := (List.range (yR + 1 - t_auto)).map (fun j => t_auto + j)
    set wsScan := ts.foldl (fun (st : ℕ × List ℕ) t =>
      let w1' := m0OfF (getF m d1 (t - 1) false) W1
      let w2' := m0OfF (getF m d2 (t - 1) false) W2
      let w3' := m0OfF (getF m d3 (t - 1) false) W3
      let cw := min st.1 (w1' + w2' + w3')
      (cw, st.2 ++ [cw])) (W, [])
    set ws := wsScan.2
    set deg0 := t_auto - 1
    set noCoreB := (let p1_hi := min (2 * deg0) n_max
        let ok1 := if 2 * delta ≤ p1_hi then
          [2 * delta, p1_hi].all fun n =>
            decide (1000 * min (aR * yR) ((n * n) / 4) + lam * W * n < C * (n - 1))
          else true
        let p2_lo := max (2 * delta) (2 * deg0)
        let ok2 := if p2_lo ≤ n_max then
          ([p2_lo, n_max].all fun n => decide (1000 * (deg0 * (n - deg0)) + lam * W * n < C * (n - 1))) ||
          ([p2_lo, n_max].all fun n => decide (1000 * (aR * yR) + lam * W * n < C * (n - 1)))
          else true
        ok1 && ok2)
    have hnoCore_ok : noCoreB = true := by
      by_cases hc : noCoreB = true
      · exact hc
      · exfalso
        have hf : (!noCoreB) = true := by simp [Bool.eq_false_iff.mpr hc]
        change (if (!noCoreB) = true then false else _) = true at hchk
        rw [if_pos hf] at hchk; cases hchk
    have hlayers_ok : ((List.range ts.length).all fun r =>
      let tr := ts.getD r 0
      let s_lo := 2 * tr
      if n_max < s_lo then true
      else
        let deg_top := if r = ts.length - 1 then yR else ts.getD (r + 1) 0 - 1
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
            pieceOk W 0 || pieceOk tot_M0 tot_ex) = true := by
      have hnf : ¬ ((!noCoreB) = true) := by simp [hnoCore_ok]
      change (if (!noCoreB) = true then false else _) = true at hchk
      rwa [if_neg hnf] at hchk
    have hts_len : ts.length = yR + 1 - t_auto := by simp [ts]
    have hts_pos : 0 < ts.length := by omega
    have hts_get : ∀ j < ts.length, ts.getD j 0 = t_auto + j := fun j hj => by
      simp only [ts]; exact getD_map_range (fun k => t_auto + k) j (by rw [← hts_len]; exact hj)
    -- Prove properties of `ws`:
    have hws_props : ws.length = ts.length ∧
        (∀ j < ts.length, ws.getD j W = min (if j = 0 then W else ws.getD (j - 1) W)
          (m0OfF (getF m d1 (t_auto + j - 1) false) W1 +
           m0OfF (getF m d2 (t_auto + j - 1) false) W2 +
           m0OfF (getF m d3 (t_auto + j - 1) false) W3)) :=
      wsScan_props W t_auto (fun t =>
        m0OfF (getF m d1 (t - 1) false) W1 +
        m0OfF (getF m d2 (t - 1) false) W2 +
        m0OfF (getF m d3 (t - 1) false) W3) ts hts_get
    -- Same-side tradeoff in any nonempty `t`-core with `t ≥ t_auto`:
    have htcore_trade : ∀ (H : Finset (Fin a ⊕ Fin y)) (t : ℕ), H ⊆ hK → H.Nonempty →
        t_auto ≤ t → (∀ v ∈ H, t ≤ (H.filter (hR.Adj v)).card) →
        (∀ vx ∈ H, ∀ vy ∈ H, vx ≠ vy → vx.isLeft = vy.isLeft →
          w1 vy ≤ (getF m d1 (t - 1) false).getD (w1 vx) 0 ∧
          w2 vy ≤ (getF m d2 (t - 1) false).getD (w2 vx) 0 ∧
          w3 vy ≤ (getF m d3 (t - 1) false).getD (w3 vx) 0) := by
      intro H t hHsub hHne ht_ge hHdeg
      have hP : ∀ (vx vy : H), (vx ≠ vy ∧ vx.1.isLeft = vy.1.isLeft) →
          (3 ≤ t - 1 → w1 vy.1 ≤ tradeT m d1 (t - 1) (w1 vx.1) ∧
            w2 vy.1 ≤ tradeT m d2 (t - 1) (w2 vx.1) ∧ w3 vy.1 ≤ tradeT m d3 (t - 1) (w3 vx.1)) := by
        intro ⟨vx, hvx⟩ ⟨vy, hvy⟩ ⟨hne, hsame⟩ hk3
        have h2ta : a + 1 ≤ 2 * t := by omega
        have h2tb : y + 1 ≤ 2 * t := by omega
        have hH2conn := tcore_two_connected hR hRb H hHne hHdeg (by omega) h2ta h2tb
        have hHcard : 3 ≤ H.card := by
          have := (hside_lo H t hHne hHdeg).1; omega
        have hne' : vx ≠ vy := fun h => hne (Subtype.ext h)
        obtain ⟨ℓ, hℓ, hpaths⟩ := ghlm_same_side_in_H (k := t - 1) (by omega) hGHLM hR hRb H hHcard hH2conn
          (fun v hv => by have := hHdeg v hv; omega) vx vy hvx hvy hne' hsame
        apply htrade vx vy hne' (t - 1) ℓ hk3
        intro j hj
        obtain ⟨P, hP_path, hP_len, _⟩ := hpaths j hj
        have hlen_le := walk_len_le_two_left hR hRb P hP_path
        refine ⟨P, hP_path, hP_len, by omega, ?_⟩
        simp only [hsame, ↓reduceIte]; omega
      let P_rel : H → H → Prop := fun x y => x ≠ y ∧ x.1.isLeft = y.1.isLeft
      have hPsym : ∀ x y, P_rel x y → P_rel y x := fun x y ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩
      have h1 := getF_false_sound (m := m) (d := d1) (k := t - 1) (P := P_rel) (w := fun z : H => w1 z.1)
        hPsym (fun z => (hw1 z.1 (hHsub z.2)).trans hW1) (fun hk3 x y hxy => (hP x y hxy hk3).1)
      have h2 := getF_false_sound (m := m) (d := d2) (k := t - 1) (P := P_rel) (w := fun z : H => w2 z.1)
        hPsym (fun z => (hw2 z.1 (hHsub z.2)).trans hW2) (fun hk3 x y hxy => (hP x y hxy hk3).2.1)
      have h3 := getF_false_sound (m := m) (d := d3) (k := t - 1) (P := P_rel) (w := fun z : H => w3 z.1)
        hPsym (fun z => (hw3 z.1 (hHsub z.2)).trans hW3) (fun hk3 x y hxy => (hP x y hxy hk3).2.2)
      intro x hx y hy hxy hsame
      have hrel : P_rel ⟨x, hx⟩ ⟨y, hy⟩ := ⟨fun h => hxy (congrArg Subtype.val h), hsame⟩
      exact ⟨h1 _ _ hrel, h2 _ _ hrel, h3 _ _ hrel⟩
    -- Check if `maxCore hR hK t_auto` is empty!
    by_cases hH0_emp : maxCore hR hK t_auto = ∅
    · exact hnoPeel_contra deg0 (by omega)
        (fun h2d => degen_edges_le hR hRb hK (maxCore_empty_degen hR hK t_auto hH0_emp) h2d) hnoCore_ok
    · -- Let `r < ts.length` be the LARGEST index such that `maxCore hR hK (t_auto + r)` is nonempty!
      let nonempIdx := (Finset.range ts.length).filter fun j => (maxCore hR hK (t_auto + j)).Nonempty
      have h0_mem : 0 ∈ nonempIdx := mem_filter.mpr ⟨mem_range.mpr hts_pos, Finset.nonempty_iff_ne_empty.mpr hH0_emp⟩
      let r := nonempIdx.max' ⟨0, h0_mem⟩
      have hr_mem : r ∈ nonempIdx := Finset.max'_mem nonempIdx ⟨0, h0_mem⟩
      have hr_lt : r < ts.length := mem_range.mp (mem_filter.mp hr_mem).1
      have hr_ne : (maxCore hR hK (t_auto + r)).Nonempty := (mem_filter.mp hr_mem).2
      have hr_max : ∀ j < ts.length, r < j → maxCore hR hK (t_auto + j) = ∅ := by
        intro j hj hgt; by_contra hne
        have hj_mem : j ∈ nonempIdx := mem_filter.mpr ⟨mem_range.mpr hj, Finset.nonempty_iff_ne_empty.mpr hne⟩
        have := Finset.le_max' nonempIdx j hj_mem; omega
      let tr := t_auto + r
      let Hr := maxCore hR hK tr
      have htr_eq : ts.getD r 0 = tr := hts_get r hr_lt
      have hHr_sub : Hr ⊆ hK := maxCore_subset hR hK tr
      have hHr_deg : ∀ v ∈ Hr, tr ≤ (Hr.filter (hR.Adj v)).card := maxCore_deg hR hK tr
      have hHr_lo : 2 * tr ≤ Hr.card := (hside_lo Hr tr hr_ne hHr_deg).1
      have hHr_hi : Hr.card ≤ hK.card := Finset.card_le_card hHr_sub
      have hs_lo_le : 2 * tr ≤ n_max := by omega
      -- Extract the `r`-th layer check from `hlayers_ok`!
      have hlay_r := List.all_eq_true.mp hlayers_ok r (List.mem_range.mpr hr_lt)
      clear hlayers_ok hnoCore_ok hchk
      simp only [htr_eq, show ¬ (n_max < 2 * tr) by omega, ↓reduceIte] at hlay_r
      set deg_top := if r = ts.length - 1 then yR else ts.getD (r + 1) 0 - 1
      set mb := (List.range r).foldl (fun acc j =>
        max acc (1000 * (ts.getD (j + 1) 0 - 1) + lam * ws.getD j W)) (1000 * deg0 + lam * W)
      set bad_below := (List.range r).foldl (fun acc j =>
        let prev := if j = 0 then W else ws.getD (j - 1) W
        acc + 6 * (prev - ws.getD j W)) 0
      -- Show `Hr` has degeneracy ≤ `deg_top`!
      have hHr_degen : ∀ S ⊆ Hr, S.Nonempty → ∃ v ∈ S, (S.filter (hR.Adj v)).card ≤ deg_top := by
        by_cases hrlast : r = ts.length - 1
        · have hdt : deg_top = yR := by simp [deg_top, hrlast]
          rw [hdt]; exact hdegen_yR Hr
        · have hdt : deg_top = tr := by
            have h1 : r + 1 < ts.length := by omega
            simp only [deg_top, hrlast, ↓reduceIte]
            rw [hts_get (r + 1) h1]; omega
          rw [hdt]
          have hemp_next : maxCore hR Hr (tr + 1) = ∅ := by
            rw [maxCore_idem hR hK (by omega : tr ≤ tr + 1)]
            exact hr_max (r + 1) (by omega) (by omega)
          intro S hS hSne
          obtain ⟨v, hv, hd⟩ := maxCore_empty_degen hR Hr (tr + 1) hemp_next S hS hSne
          exact ⟨v, hv, by omega⟩
      -- Show `Hr` weight bound: `∑ v ∈ Hr, w_cap v ≤ tot_M0 * Hr.card + tot_ex`!
      set e1 := excOfF (getF m d1 (tr - 1) false) W1 (tr - 1)
      set e2 := excOfF (getF m d2 (tr - 1) false) W2 (tr - 1)
      set e3 := excOfF (getF m d3 (tr - 1) false) W3 (tr - 1)
      have hHr_w_ex : ∑ v ∈ Hr, w_cap v ≤ (e1.1 + e2.1 + e3.1) * Hr.card + 2 * (e1.2 + e2.2 + e3.2) := by
        have htr1 : 1 ≤ tr := by omega
        obtain ⟨hL_ge, hR_ge⟩ := (hside_lo Hr tr hr_ne hHr_deg).2 htr1
        have htrd := htcore_trade Hr tr hHr_sub hr_ne (by omega) hHr_deg
        let HrL := Hr.filter (·.isLeft); let HrR := Hr.filter (·.isRight)
        have hdisj : Disjoint HrL HrR := by rw [Finset.disjoint_left]; intro v h1 h2; cases v <;> simp [HrL, HrR] at h1 h2
        have hunion : HrL ∪ HrR = Hr := by ext v; cases v <;> simp [HrL, HrR]
        have hcard_sum : HrL.card + HrR.card = Hr.card := by rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hside_exc : ∀ (S : Finset (Fin a ⊕ Fin y)), S ⊆ Hr → tr ≤ S.card →
            (∀ x ∈ S, ∀ y ∈ S, x.isLeft = y.isLeft) →
            ∑ v ∈ S, w_cap v ≤ (e1.1 + e2.1 + e3.1) * S.card + (e1.2 + e2.2 + e3.2) := by
          intro S hSH hSc hSsame
          have h1 : ∑ v ∈ S, w1 v ≤ e1.1 * S.card + e1.2 := excOfF_sound (S := S) (w := w1) (f := getF m d1 (tr - 1) false) (W := W1) (deg_pen := tr - 1)
            (by omega) (fun x hx => by rw [getF_len]; exact le_min (hw1 x (hHr_sub (hSH hx))) ((hw1 x (hHr_sub (hSH hx))).trans hW1))
            (fun x hx y hy hne => (htrd x (hSH hx) y (hSH hy) hne (hSsame x hx y hy)).1)
          have h2 : ∑ v ∈ S, w2 v ≤ e2.1 * S.card + e2.2 := excOfF_sound (S := S) (w := w2) (f := getF m d2 (tr - 1) false) (W := W2) (deg_pen := tr - 1)
            (by omega) (fun x hx => by rw [getF_len]; exact le_min (hw2 x (hHr_sub (hSH hx))) ((hw2 x (hHr_sub (hSH hx))).trans hW2))
            (fun x hx y hy hne => (htrd x (hSH hx) y (hSH hy) hne (hSsame x hx y hy)).2.1)
          have h3 : ∑ v ∈ S, w3 v ≤ e3.1 * S.card + e3.2 := excOfF_sound (S := S) (w := w3) (f := getF m d3 (tr - 1) false) (W := W3) (deg_pen := tr - 1)
            (by omega) (fun x hx => by rw [getF_len]; exact le_min (hw3 x (hHr_sub (hSH hx))) ((hw3 x (hHr_sub (hSH hx))).trans hW3))
            (fun x hx y hy hne => (htrd x (hSH hx) y (hSH hy) hne (hSsame x hx y hy)).2.2)
          have hsum_le : ∑ v ∈ S, w_cap v ≤ (∑ v ∈ S, w1 v) + (∑ v ∈ S, w2 v) + (∑ v ∈ S, w3 v) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun v hv => (hwcap_le v (hHr_sub (hSH hv))).2
          have hmul : (e1.1 + e2.1 + e3.1) * S.card = e1.1 * S.card + e2.1 * S.card + e3.1 * S.card := by ring
          omega
        have hL_sum := hside_exc HrL (Finset.filter_subset _ _) hL_ge (fun x hx y hy => by
          rw [(mem_filter.mp hx).2, (mem_filter.mp hy).2])
        have hR_sum := hside_exc HrR (Finset.filter_subset _ _) hR_ge (fun x hx y hy => by
          have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2
          cases x <;> cases y <;> simp at hx' hy' ⊢)
        have hsum_Hr : ∑ v ∈ Hr, w_cap v = (∑ v ∈ HrL, w_cap v) + ∑ v ∈ HrR, w_cap v := by
          conv_lhs => rw [← hunion]
          exact Finset.sum_union hdisj
        have : (e1.1 + e2.1 + e3.1) * Hr.card = (e1.1 + e2.1 + e3.1) * HrL.card + (e1.1 + e2.1 + e3.1) * HrR.card := by
          rw [← hcard_sum, Nat.mul_add]
        omega
      -- Peeling + telescoping weight bound from `hK` down to `Hr`:
      -- `1000 * bipEdgesIn hR hK + lam * ∑ v ∈ hK, w_cap v ≤ 1000 * bipEdgesIn hR Hr + lam * ∑ v ∈ Hr, w_cap v + mb * (hK.card - Hr.card) + lam * bad_below`!
      have hpeel_tot : 1000 * bipEdgesIn hR hK + lam * ∑ v ∈ hK, w_cap v ≤
          1000 * bipEdgesIn hR Hr + lam * ∑ v ∈ Hr, w_cap v + mb * (hK.card - Hr.card) + lam * bad_below := by
        -- Prove by induction on `k ≤ r`:
        -- `1000 * e(hK) + lam * ∑_{hK \ H_k} w_cap ≤ 1000 * e(H_k) + mb(k) * (|hK| - |H_k|) + lam * bad_below(k) + lam * ∑_{v ∈ H_k} (w_cap v - ws(k-1))`?
        -- EVEN CLEANER!! Prove by induction on `k ≤ r` (with `H(-1) = hK`, `H(j) = maxCore hR hK (t_auto + j)`):
        -- `1000 * (e(hK) - e(H_k)) + lam * ∑_{v ∈ hK \ H_k} w_cap v + lam * ∑_{v ∈ H_k} (w_cap v - prev_w k) ≤ mb(k) * (|hK| - |H_k|) + lam * bad_below(k)`!
        -- WAIT A SECOND!! CHECK THAT ONE-LINE TELESCOPING INVARIANT!!
        -- Define `prevW k := if k = 0 then W else ws.getD (k - 1) W`!
        -- Notice `∑_{v ∈ H_k} (w_cap v - prevW k)` is the excess STILL INSIDE `H_k` above `prevW k`!
        -- - Base `k = 0`: `prevW 0 = W`, so `w_cap v - W = 0` for all `v ∈ H_0`!
        --   And `e(hK) - e(H_0) ≤ deg0 * (|hK| - |H_0|)`, `w_cap v ≤ W` for `v ∈ hK \ H_0`,
        --   so `1000*(e(hK) - e(H_0)) + lam * ∑_{hK \ H_0} w_cap ≤ (1000 * deg0 + lam * W) * (|hK| - |H_0|)`!!
        -- - Step `k → k + 1` (`k < r`):
        --   On `H_k` (`t_k`-core, nonempty since `H_r ⊆ H_k`!), AT MOST `6` vertices `Bad_k ⊆ H_k` have `w_cap v > ws[k]`!
        --   So `∑_{v ∈ H_k} (w_cap v - ws[k]) ≤ ∑_{v ∈ H_k} (w_cap v - prevW k) + 6 * (prevW k - ws[k])`!
        --   Wait: CHECK THAT POINTWISE FOR EVERY `v ∈ H_k`!
        --   * If `v ∉ Bad_k`: `w_cap v ≤ ws[k]`, so `w_cap v - ws[k] = 0 ≤ w_cap v - prevW k`!
        --   * If `v ∈ Bad_k`: `w_cap v - ws[k] ≤ (w_cap v - prevW k) + (prevW k - ws[k])` (by `ws[k] ≤ prevW k`!)!
        --   SUM OVER `v ∈ H_k`:
        --   `∑_{v ∈ H_k} (w_cap v - ws[k]) ≤ (∑_{v ∈ H_k} (w_cap v - prevW k)) + |Bad_k| * (prevW k - ws[k])`
        --   `≤ (∑_{v ∈ H_k} (w_cap v - prevW k)) + 6 * (prevW k - ws[k])`!!
        --   Now split `H_k = (H_k \ H_{k+1}) ∪ H_{k+1}`:
        --   * On `H_k \ H_{k+1}`: `w_cap v ≤ ws[k] + (w_cap v - ws[k])`, and `e(H_k) - e(H_{k+1}) ≤ (t_{k+1} - 1) * |H_k \ H_{k+1}|`!
        --   * Combine with IH! DONE IN 25 LINES!!
        have hinv : ∀ k ≤ r,
            let Hk := maxCore hR hK (t_auto + k)
            let prevW := if k = 0 then W else ws.getD (k - 1) W
            let mbk := (List.range k).foldl (fun acc j =>
              max acc (1000 * (ts.getD (j + 1) 0 - 1) + lam * ws.getD j W)) (1000 * deg0 + lam * W)
            let badk := (List.range k).foldl (fun acc j =>
              let prev := if j = 0 then W else ws.getD (j - 1) W
              acc + 6 * (prev - ws.getD j W)) 0
            1000 * bipEdgesIn hR hK + lam * (∑ v ∈ hK \ Hk, w_cap v) + lam * (∑ v ∈ Hk, (w_cap v - prevW)) ≤
              1000 * bipEdgesIn hR Hk + mbk * (hK.card - Hk.card) + lam * badk := by
          intro k; induction k with
          | zero =>
            intro _
            simp only [Nat.add_zero, List.range_zero, List.foldl_nil, ↓reduceIte, mul_zero, add_zero]
            have hpeel0 : bipEdgesIn hR hK ≤ bipEdgesIn hR (maxCore hR hK t_auto) + deg0 * (hK.card - (maxCore hR hK t_auto).card) :=
              maxCore_peel_edges hR hRb hK t_auto
            have hzero : ∑ v ∈ maxCore hR hK t_auto, (w_cap v - W) = 0 := by
              apply Finset.sum_eq_zero; intro v hv
              have := (hwcap_le v (maxCore_subset hR hK t_auto hv)).1; omega
            have hdiff_w : ∑ v ∈ hK \ maxCore hR hK t_auto, w_cap v ≤ W * (hK.card - (maxCore hR hK t_auto).card) := by
              calc ∑ v ∈ hK \ maxCore hR hK t_auto, w_cap v
                  ≤ ∑ _v ∈ hK \ maxCore hR hK t_auto, W := Finset.sum_le_sum fun v hv => (hwcap_le v (mem_sdiff.mp hv).1).1
                _ = W * (hK \ maxCore hR hK t_auto).card := by simp [Nat.mul_comm]
                _ = W * (hK.card - (maxCore hR hK t_auto).card) := by rw [Finset.card_sdiff_of_subset (maxCore_subset hR hK t_auto)]
            rw [hzero, mul_zero, add_zero]
            have h1 : (1000 * deg0 + lam * W) * (hK.card - (maxCore hR hK t_auto).card) =
                1000 * (deg0 * (hK.card - (maxCore hR hK t_auto).card)) + lam * (W * (hK.card - (maxCore hR hK t_auto).card)) := by ring
            rw [h1]
            have := Nat.mul_le_mul_left lam hdiff_w
            omega
          | succ k ih =>
            intro hk_le
            have hk_lt : k < ts.length := by omega
            have hprev_ih := ih (by omega)
            let Hk := maxCore hR hK (t_auto + k)
            let Hk1 := maxCore hR hK (t_auto + (k + 1))
            let prevW := if k = 0 then W else ws.getD (k - 1) W
            let wk := ws.getD k W
            have hwk_eq : wk = min prevW (m0OfF (getF m d1 (t_auto + k - 1) false) W1 +
                m0OfF (getF m d2 (t_auto + k - 1) false) W2 + m0OfF (getF m d3 (t_auto + k - 1) false) W3) :=
              hws_props.2 k hk_lt
            have hwk_le : wk ≤ prevW := by rw [hwk_eq]; exact min_le_left _ _
            have hHk1_sub : Hk1 ⊆ Hk := maxCore_anti hR hK (by omega)
            have hHk_sub : Hk ⊆ hK := maxCore_subset hR hK (t_auto + k)
            have hHk_ne : Hk.Nonempty := hr_ne.mono (maxCore_anti hR hK (by omega : t_auto + k ≤ tr))
            -- At most 6 bad vertices in `Hk` with `w_cap v > wk`!
            have htrd_k := htcore_trade Hk (t_auto + k) hHk_sub hHk_ne (by omega) (maxCore_deg hR hK (t_auto + k))
            let B1L := (Hk.filter (·.isLeft)).filter fun v => m0OfF (getF m d1 (t_auto + k - 1) false) W1 < w1 v
            let B1R := (Hk.filter (·.isRight)).filter fun v => m0OfF (getF m d1 (t_auto + k - 1) false) W1 < w1 v
            let B2L := (Hk.filter (·.isLeft)).filter fun v => m0OfF (getF m d2 (t_auto + k - 1) false) W2 < w2 v
            let B2R := (Hk.filter (·.isRight)).filter fun v => m0OfF (getF m d2 (t_auto + k - 1) false) W2 < w2 v
            let B3L := (Hk.filter (·.isLeft)).filter fun v => m0OfF (getF m d3 (t_auto + k - 1) false) W3 < w3 v
            let B3R := (Hk.filter (·.isRight)).filter fun v => m0OfF (getF m d3 (t_auto + k - 1) false) W3 < w3 v
            have hB1L : B1L.card ≤ 1 := at_most_one_above_m0
              (fun x hx => by rw [getF_len]; exact le_min (hw1 x (hHk_sub (mem_filter.mp hx).1)) ((hw1 x (hHk_sub (mem_filter.mp hx).1)).trans hW1))
              (fun x hx y hy hne => (htrd_k x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne (by rw [(mem_filter.mp hx).2, (mem_filter.mp hy).2])).1)
            have hB1R : B1R.card ≤ 1 := at_most_one_above_m0
              (fun x hx => by rw [getF_len]; exact le_min (hw1 x (hHk_sub (mem_filter.mp hx).1)) ((hw1 x (hHk_sub (mem_filter.mp hx).1)).trans hW1))
              (fun x hx y hy hne => (htrd_k x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne (by
                have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2; cases x <;> cases y <;> simp at hx' hy' ⊢)).1)
            have hB2L : B2L.card ≤ 1 := at_most_one_above_m0
              (fun x hx => by rw [getF_len]; exact le_min (hw2 x (hHk_sub (mem_filter.mp hx).1)) ((hw2 x (hHk_sub (mem_filter.mp hx).1)).trans hW2))
              (fun x hx y hy hne => (htrd_k x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne (by rw [(mem_filter.mp hx).2, (mem_filter.mp hy).2])).2.1)
            have hB2R : B2R.card ≤ 1 := at_most_one_above_m0
              (fun x hx => by rw [getF_len]; exact le_min (hw2 x (hHk_sub (mem_filter.mp hx).1)) ((hw2 x (hHk_sub (mem_filter.mp hx).1)).trans hW2))
              (fun x hx y hy hne => (htrd_k x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne (by
                have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2; cases x <;> cases y <;> simp at hx' hy' ⊢)).2.1)
            have hB3L : B3L.card ≤ 1 := at_most_one_above_m0
              (fun x hx => by rw [getF_len]; exact le_min (hw3 x (hHk_sub (mem_filter.mp hx).1)) ((hw3 x (hHk_sub (mem_filter.mp hx).1)).trans hW3))
              (fun x hx y hy hne => (htrd_k x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne (by rw [(mem_filter.mp hx).2, (mem_filter.mp hy).2])).2.2)
            have hB3R : B3R.card ≤ 1 := at_most_one_above_m0
              (fun x hx => by rw [getF_len]; exact le_min (hw3 x (hHk_sub (mem_filter.mp hx).1)) ((hw3 x (hHk_sub (mem_filter.mp hx).1)).trans hW3))
              (fun x hx y hy hne => (htrd_k x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne (by
                have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2; cases x <;> cases y <;> simp at hx' hy' ⊢)).2.2)
            let Bad := B1L ∪ B1R ∪ B2L ∪ B2R ∪ B3L ∪ B3R
            have hBad_card : Bad.card ≤ 6 := by
              change (B1L ∪ B1R ∪ B2L ∪ B2R ∪ B3L ∪ B3R).card ≤ 6
              have := Finset.card_union_le (B1L ∪ B1R ∪ B2L ∪ B2R ∪ B3L) B3R
              have := Finset.card_union_le (B1L ∪ B1R ∪ B2L ∪ B2R) B3L
              have := Finset.card_union_le (B1L ∪ B1R ∪ B2L) B2R
              have := Finset.card_union_le (B1L ∪ B1R) B2L
              have := Finset.card_union_le B1L B1R
              omega
            have hpt : ∀ v ∈ Hk, w_cap v - wk ≤ (w_cap v - prevW) + if v ∈ Bad then prevW - wk else 0 := by
              intro v hv
              by_cases hvB : v ∈ Bad
              · simp only [hvB, ↓reduceIte]; omega
              · simp only [hvB, ↓reduceIte, add_zero]
                have hnot1 : w1 v ≤ m0OfF (getF m d1 (t_auto + k - 1) false) W1 := by
                  by_contra hgt; replace hgt := Nat.lt_of_not_ge hgt
                  cases v with
                  | inl x => exact hvB (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hv, rfl⟩, hgt⟩))))))
                  | inr y => exact hvB (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hv, rfl⟩, hgt⟩))))))
                have hnot2 : w2 v ≤ m0OfF (getF m d2 (t_auto + k - 1) false) W2 := by
                  by_contra hgt; replace hgt := Nat.lt_of_not_ge hgt
                  cases v with
                  | inl x => exact hvB (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hv, rfl⟩, hgt⟩)))))
                  | inr y => exact hvB (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hv, rfl⟩, hgt⟩))))
                have hnot3 : w3 v ≤ m0OfF (getF m d3 (t_auto + k - 1) false) W3 := by
                  by_contra hgt; replace hgt := Nat.lt_of_not_ge hgt
                  cases v with
                  | inl x => exact hvB (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hv, rfl⟩, hgt⟩)))
                  | inr y => exact hvB (mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hv, rfl⟩, hgt⟩))
                have hwv_le : w_cap v ≤ m0OfF (getF m d1 (t_auto + k - 1) false) W1 +
                    m0OfF (getF m d2 (t_auto + k - 1) false) W2 + m0OfF (getF m d3 (t_auto + k - 1) false) W3 := by
                  have h2 := (hwcap_le v (hHk_sub hv)).2
                  exact h2.trans (Nat.add_le_add (Nat.add_le_add hnot1 hnot2) hnot3)
                rcases min_cases prevW (m0OfF (getF m d1 (t_auto + k - 1) false) W1 +
                    m0OfF (getF m d2 (t_auto + k - 1) false) W2 + m0OfF (getF m d3 (t_auto + k - 1) false) W3) with ⟨hmin, _⟩ | ⟨hmin, _⟩
                · rw [hwk_eq, hmin]
                · rw [Nat.sub_eq_zero_of_le (by rw [hwk_eq, hmin]; exact hwv_le)]
                  exact Nat.zero_le _
            have hsum_Hk : ∑ v ∈ Hk, (w_cap v - wk) ≤ (∑ v ∈ Hk, (w_cap v - prevW)) + 6 * (prevW - wk) := by
              calc ∑ v ∈ Hk, (w_cap v - wk)
                  ≤ ∑ v ∈ Hk, ((w_cap v - prevW) + if v ∈ Bad then prevW - wk else 0) := Finset.sum_le_sum hpt
                _ = (∑ v ∈ Hk, (w_cap v - prevW)) + ∑ v ∈ Hk, (if v ∈ Bad then prevW - wk else 0) := Finset.sum_add_distrib
                _ ≤ (∑ v ∈ Hk, (w_cap v - prevW)) + 6 * (prevW - wk) := by
                    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
                    have hc : (Hk.filter (· ∈ Bad)).card ≤ 6 := (Finset.card_le_card fun v hv => (mem_filter.mp hv).2).trans hBad_card
                    have := Nat.mul_le_mul_right (prevW - wk) hc; omega
            -- Split `Hk = (Hk \ Hk1) ∪ Hk1`:
            have hdisj1 : Disjoint (Hk \ Hk1) Hk1 := disjoint_sdiff_self_left
            have hunion1 : (Hk \ Hk1) ∪ Hk1 = Hk := Finset.sdiff_union_of_subset hHk1_sub
            have hdisj2 : Disjoint (hK \ Hk) (Hk \ Hk1) := by
              rw [Finset.disjoint_left]; intro v h1 h2; exact (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1
            have hunion2 : (hK \ Hk) ∪ (Hk \ Hk1) = hK \ Hk1 := by
              ext v; simp only [mem_union, mem_sdiff]; constructor
              · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                · exact ⟨h1, fun h => h2 (hHk1_sub h)⟩
                · exact ⟨hHk_sub h1, h2⟩
              · rintro ⟨h1, h2⟩; by_cases hv : v ∈ Hk
                · exact Or.inr ⟨hv, h2⟩
                · exact Or.inl ⟨h1, hv⟩
            have hpeel_k : bipEdgesIn hR Hk ≤ bipEdgesIn hR Hk1 + (ts.getD (k + 1) 0 - 1) * (Hk.card - Hk1.card) := by
              have hts1 : ts.getD (k + 1) 0 = t_auto + (k + 1) := hts_get (k + 1) (by omega)
              rw [hts1]
              have hid := maxCore_idem hR hK (by omega : t_auto + k ≤ t_auto + (k + 1))
              have hp := maxCore_peel_edges hR hRb Hk (t_auto + (k + 1))
              simpa [Hk, Hk1, hid] using hp
            have hslice_w : ∑ v ∈ Hk \ Hk1, w_cap v ≤ wk * (Hk.card - Hk1.card) + ∑ v ∈ Hk \ Hk1, (w_cap v - wk) := by
              have h1 : ∀ v ∈ Hk \ Hk1, w_cap v ≤ wk + (w_cap v - wk) := fun v _ => by omega
              calc ∑ v ∈ Hk \ Hk1, w_cap v
                  ≤ ∑ v ∈ Hk \ Hk1, (wk + (w_cap v - wk)) := Finset.sum_le_sum h1
                _ = (∑ _v ∈ Hk \ Hk1, wk) + ∑ v ∈ Hk \ Hk1, (w_cap v - wk) := Finset.sum_add_distrib
                _ = wk * (Hk.card - Hk1.card) + ∑ v ∈ Hk \ Hk1, (w_cap v - wk) := by
                    rw [Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset hHk1_sub, Nat.mul_comm]
            -- Combine with `hprev_ih`!
            simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            have hprev_eq : (if k + 1 = 0 then W else ws.getD (k + 1 - 1) W) = wk := by simp [wk]
            rw [hprev_eq]
            let mbk := (List.range k).foldl (fun acc j =>
              max acc (1000 * (ts.getD (j + 1) 0 - 1) + lam * ws.getD j W)) (1000 * deg0 + lam * W)
            let badk := (List.range k).foldl (fun acc j =>
              let prev := if j = 0 then W else ws.getD (j - 1) W
              acc + 6 * (prev - ws.getD j W)) 0
            let mbk1 := max mbk (1000 * (ts.getD (k + 1) 0 - 1) + lam * wk)
            have hle_mb1 : mbk ≤ mbk1 := le_max_left _ _
            have hle_mb2 : 1000 * (ts.getD (k + 1) 0 - 1) + lam * wk ≤ mbk1 := le_max_right _ _
            have hcards : hK.card - Hk1.card = (hK.card - Hk.card) + (Hk.card - Hk1.card) := by
              have := Finset.card_le_card hHk_sub; have := Finset.card_le_card hHk1_sub; omega
            rw [← hunion2, Finset.sum_union hdisj2]
            have hHk_split : (∑ v ∈ Hk \ Hk1, (w_cap v - wk)) + (∑ v ∈ Hk1, (w_cap v - wk)) = ∑ v ∈ Hk, (w_cap v - wk) := by
              rw [← Finset.sum_union hdisj1, hunion1]
            have hmul1 : mbk * (hK.card - Hk.card) ≤ mbk1 * (hK.card - Hk.card) := Nat.mul_le_mul_right _ hle_mb1
            have hmul2 : (1000 * (ts.getD (k + 1) 0 - 1) + lam * wk) * (Hk.card - Hk1.card) ≤ mbk1 * (Hk.card - Hk1.card) :=
              Nat.mul_le_mul_right _ hle_mb2
            have hmul_dist : (1000 * (ts.getD (k + 1) 0 - 1) + lam * wk) * (Hk.card - Hk1.card) =
                1000 * ((ts.getD (k + 1) 0 - 1) * (Hk.card - Hk1.card)) + lam * (wk * (Hk.card - Hk1.card)) := by ring
            have hmul_c : mbk1 * (hK.card - Hk1.card) = mbk1 * (hK.card - Hk.card) + mbk1 * (Hk.card - Hk1.card) := by
              rw [hcards, Nat.mul_add]
            have hlam_sum := Nat.mul_le_mul_left lam hsum_Hk
            have hlam_sl := Nat.mul_le_mul_left lam hslice_w
            rw [Nat.mul_add] at hlam_sum hlam_sl
            have hlam_bad : lam * (badk + 6 * (prevW - wk)) = lam * badk + lam * (6 * (prevW - wk)) := Nat.mul_add _ _ _
            have hlam_diff : lam * ((∑ v ∈ hK \ Hk, w_cap v) + ∑ v ∈ Hk \ Hk1, w_cap v) =
                lam * (∑ v ∈ hK \ Hk, w_cap v) + lam * (∑ v ∈ Hk \ Hk1, w_cap v) := Nat.mul_add _ _ _
            have hlam_sp : lam * ((∑ v ∈ Hk \ Hk1, (w_cap v - wk)) + ∑ v ∈ Hk1, (w_cap v - wk)) =
                lam * (∑ v ∈ Hk \ Hk1, (w_cap v - wk)) + lam * (∑ v ∈ Hk1, (w_cap v - wk)) := Nat.mul_add _ _ _
            have h1000_peel : 1000 * bipEdgesIn hR Hk ≤
                1000 * bipEdgesIn hR Hk1 + 1000 * ((ts.getD (k + 1) 0 - 1) * (Hk.card - Hk1.card)) := by
              have := Nat.mul_le_mul_left 1000 hpeel_k; rw [Nat.mul_add] at this; exact this
            rw [hHk_split] at hlam_sp
            change 1000 * bipEdgesIn hR hK + lam * ((∑ v ∈ hK \ Hk, w_cap v) + ∑ v ∈ Hk \ Hk1, w_cap v) +
                lam * ∑ v ∈ Hk1, (w_cap v - wk) ≤
                1000 * bipEdgesIn hR Hk1 + mbk1 * (hK.card - Hk1.card) + lam * (badk + 6 * (prevW - wk))
            change 1000 * bipEdgesIn hR hK + lam * ∑ v ∈ hK \ Hk, w_cap v +
                lam * ∑ v ∈ Hk, (w_cap v - prevW) ≤
                1000 * bipEdgesIn hR Hk + mbk * (hK.card - Hk.card) + lam * badk at hprev_ih
            omega
        have hfinal := hinv r (le_refl r)
        have hdisj_r : Disjoint (hK \ Hr) Hr := disjoint_sdiff_self_left
        have hunion_r : (hK \ Hr) ∪ Hr = hK := Finset.sdiff_union_of_subset hHr_sub
        have hsum_split : ∑ v ∈ hK, w_cap v = (∑ v ∈ hK \ Hr, w_cap v) + ∑ v ∈ Hr, w_cap v := by
          rw [← Finset.sum_union hdisj_r, hunion_r]
        rw [hsum_split, Nat.mul_add]
        change 1000 * bipEdgesIn hR hK + lam * ∑ v ∈ hK \ Hr, w_cap v +
            lam * ∑ v ∈ Hr, (w_cap v - if r = 0 then W else ws.getD (r - 1) W) ≤
            1000 * bipEdgesIn hR Hr + mb * (hK.card - Hr.card) + lam * bad_below at hfinal
        omega
      -- Now locate `n := Hr.card` in `cuts` and apply `hlay_r`!
      let n_cap := if 0 < deg_top then deg_top + (aR * yR) / deg_top else n_max + 1
      let rawCuts := [2 * tr, n_max, n_max + 1]
        ++ (if 2 * tr < 2 * deg_top ∧ 2 * deg_top ≤ n_max then [2 * deg_top] else [])
        ++ (if 2 * tr < n_cap ∧ n_cap ≤ n_max then [n_cap] else [])
      let cuts := sortDedupNat rawCuts
      obtain ⟨ci, hci_lt, hnlo_le, hnhi_gt⟩ := sortDedupNat_covers rawCuts (2 * tr) (n_max + 1) Hr.card
        (by simp [rawCuts]) (by simp [rawCuts]) hHr_lo (by omega)
      have hci_ok := List.all_eq_true.mp hlay_r ci (List.mem_range.mpr hci_lt)
      let nlo := cuts.getD ci 0
      let nhi := cuts.getD (ci + 1) 0 - 1
      change nlo ≤ Hr.card at hnlo_le
      change Hr.card < cuts.getD (ci + 1) 0 at hnhi_gt
      have hnhi_ge : nlo ≤ nhi := by omega
      have hn_le_nhi : Hr.card ≤ nhi := by omega
      change (if nhi < nlo then true else _) = true at hci_ok
      simp only [show ¬ (nhi < nlo) by omega, ↓reduceIte, Bool.or_eq_true] at hci_ok
      -- Show `e(Hr) ≤ ePiece Hr.card` and `ePiece` is valid on `[nlo, nhi]`!
      -- Notice `2 * deg_top` and `n_cap` are in `cuts` whenever they lie in `(2 * tr, n_max]`, so NO cut point lies strictly inside `(nlo, nhi]`!
      have hno_cut_in : ∀ x ∈ rawCuts, ¬ (nlo < x ∧ x ≤ nhi) :=
        fun x hx => sortDedupNat_no_cut_between rawCuts ci hci_lt x hx
      have hnlo_ge_slo : 2 * tr ≤ nlo := by
        by_contra hlt
        -- `2 * tr ∈ rawCuts`, so `2 * tr` cannot lie in `(nlo, nhi]` AND `Hr.card ≥ 2 * tr` implies `2 * tr ≤ nhi`!
        exact hno_cut_in (2 * tr) (by simp [rawCuts]) ⟨by omega, by omega⟩
      have hnhi_le_nmax : nhi ≤ n_max := by
        by_contra hgt
        exact hno_cut_in (n_max + 1) (by simp [rawCuts]) ⟨by omega, by omega⟩
      
      -- Unified `ePiece` bound and convexity on `[nlo, nhi]`:
      have hdeg_le_nlo : ¬ (nhi ≤ 2 * deg_top) → 2 * deg_top ≤ nlo := by
        intro hgt
        by_contra hlt
        have hmem_dt : 2 * deg_top ∈ rawCuts := by
          simp only [rawCuts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
          left; right
          split_ifs with hcond
          · simp
          · exfalso; exact hcond ⟨by omega, by omega⟩
        exact hno_cut_in (2 * deg_top) hmem_dt ⟨by omega, by omega⟩
      have heHr : bipEdgesIn hR Hr ≤
          (if nhi ≤ 2 * deg_top then (Hr.card * Hr.card) / 4
           else if n_cap ≤ nlo then aR * yR
           else deg_top * (Hr.card - deg_top)) := by
        by_cases h1 : nhi ≤ 2 * deg_top
        · simp only [h1, ↓reduceIte]; exact bipEdgesIn_le_sq_div4 hR Hr
        · simp only [h1, ↓reduceIte]
          by_cases h2 : n_cap ≤ nlo
          · simp only [h2, ↓reduceIte]; exact (bipEdgesIn_le_rect hR Hr).trans (Nat.mul_le_mul ha_le hy_le)
          · simp only [h2, ↓reduceIte]
            have h2d : 2 * deg_top ≤ Hr.card := by have := hdeg_le_nlo h1; omega
            exact degen_edges_le hR hRb Hr hHr_degen h2d
      have hnmax_cut : Hr.card < n_max → nhi < n_max := fun hn_lt => by
        by_contra hge
        have hmem_nm : n_max ∈ rawCuts :=
          List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        exact hno_cut_in n_max hmem_nm ⟨by omega, by omega⟩
      have heq_case : hK.card = Hr.card → bipEdgesIn hR hK = bipEdgesIn hR Hr ∧ ∑ v ∈ hK, w_cap v = ∑ v ∈ Hr, w_cap v := by
        intro hKN; have hHr_eq : Hr = hK := Finset.eq_of_subset_of_card_le hHr_sub (by omega)
        rw [hHr_eq]; exact ⟨rfl, rfl⟩
      rcases hci_ok with hWok | hExok
      · exact pieceOk_contra Hr.card hK.card n_max nlo nhi deg_top n_cap (aR * yR) lam C mb bad_below
          (bipEdgesIn hR hK) (∑ v ∈ hK, w_cap v) (bipEdgesIn hR Hr) (∑ v ∈ Hr, w_cap v) W 0
          hnlo_le hn_le_nhi (by omega) (by omega) (Finset.card_le_card hHr_sub) hK_hi
          hdeg_le_nlo hnmax_cut hpot hpeel_tot heq_case heHr
          (by calc ∑ v ∈ Hr, w_cap v ≤ ∑ _v ∈ Hr, W := Finset.sum_le_sum fun v hv => (hwcap_le v (hHr_sub hv)).1
                _ = W * Hr.card + 0 := by simp [Nat.mul_comm])
          hWok
      · exact pieceOk_contra Hr.card hK.card n_max nlo nhi deg_top n_cap (aR * yR) lam C mb bad_below
          (bipEdgesIn hR hK) (∑ v ∈ hK, w_cap v) (bipEdgesIn hR Hr) (∑ v ∈ Hr, w_cap v)
          (e1.1 + e2.1 + e3.1) (2 * (e1.2 + e2.2 + e3.2))
          hnlo_le hn_le_nhi (by omega) (by omega) (Finset.card_le_card hHr_sub) hK_hi
          hdeg_le_nlo hnmax_cut hpot hpeel_tot heq_case heHr hHr_w_ex hExok

/-! ### Part 5: `epsAllpairsTop1_sound`, `runR3Aux_sound`, `verifyR3Box_sound`, and `OMA.solution` -/

lemma phi1_sdiff_drop {a b : ℕ} (K B : Finset (Fin a ⊕ Fin b)) (u : Fin a ⊕ Fin b → ℕ) (u_min : ℕ)
    (hBK : B ⊆ K) (hK1_ne : (K \ B).Nonempty) (humin : ∀ v ∈ K, u_min ≤ u v) :
    phi1 (K \ B) u + B.card * u_min ≤ phi1 K u := by
  have hK_ne : K.Nonempty := hK1_ne.mono Finset.sdiff_subset
  obtain ⟨v0, hv0_mem, hv0_max⟩ := Finset.exists_max_image (K \ B) u hK1_ne
  obtain ⟨v1, hv1_mem, hv1_max⟩ := Finset.exists_max_image K u hK_ne
  have hmax_K1 : ((K \ B).image u).max.getD 0 = u v0 := by
    have hle : ((K \ B).image u).max = ((u v0 : ℕ) : WithBot ℕ) := by
      apply le_antisymm
      · rw [Finset.max_le_iff]; intro x hx; simp only [mem_image] at hx
        obtain ⟨w, hw, rfl⟩ := hx; exact WithBot.coe_le_coe.mpr (hv0_max w hw)
      · exact Finset.le_max (mem_image.mpr ⟨v0, hv0_mem, rfl⟩)
    rw [hle]; rfl
  have hmax_K : (K.image u).max.getD 0 = u v1 := by
    have hle : (K.image u).max = ((u v1 : ℕ) : WithBot ℕ) := by
      apply le_antisymm
      · rw [Finset.max_le_iff]; intro x hx; simp only [mem_image] at hx
        obtain ⟨w, hw, rfl⟩ := hx; exact WithBot.coe_le_coe.mpr (hv1_max w hw)
      · exact Finset.le_max (mem_image.mpr ⟨v1, hv1_mem, rfl⟩)
    rw [hle]; rfl
  unfold phi1
  rw [hmax_K1, hmax_K]
  have hdisj : Disjoint (K \ B) B := disjoint_sdiff_self_left
  have hunion : (K \ B) ∪ B = K := Finset.sdiff_union_of_subset hBK
  have hsum_split : ∑ v ∈ K, u v = (∑ v ∈ K \ B, u v) + ∑ v ∈ B, u v := by
    conv_lhs => rw [← hunion]
    exact Finset.sum_union hdisj
  have hv0_le_sum : u v0 ≤ ∑ v ∈ K \ B, u v := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv0_mem
  have hv1_le_sum : u v1 ≤ ∑ v ∈ K, u v := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv1_mem
  by_cases hv1_in : v1 ∈ B
  · have hB_sum : ∑ v ∈ B, u v = u v1 + ∑ v ∈ B.erase v1, u v := (Finset.add_sum_erase B u hv1_in).symm
    have hBe_ge : (B.erase v1).card * u_min ≤ ∑ v ∈ B.erase v1, u v := by
      calc (B.erase v1).card * u_min = ∑ _v ∈ B.erase v1, u_min := by simp
        _ ≤ ∑ v ∈ B.erase v1, u v := Finset.sum_le_sum fun v hv => humin v (hBK (Finset.mem_of_mem_erase hv))
    have hBcard : B.card = (B.erase v1).card + 1 := by
      rw [Finset.card_erase_of_mem hv1_in]; have := Finset.card_pos.mpr ⟨v1, hv1_in⟩; omega
    have hv0_ge : u_min ≤ u v0 := humin v0 (Finset.sdiff_subset hv0_mem)
    rw [hBcard, Nat.add_mul, one_mul]
    omega
  · have hv1_in_K1 : v1 ∈ K \ B := mem_sdiff.mpr ⟨hv1_mem, hv1_in⟩
    have hv0_eq : u v0 = u v1 := le_antisymm (hv1_max v0 (Finset.sdiff_subset hv0_mem)) (hv0_max v1 hv1_in_K1)
    have hB_ge : B.card * u_min ≤ ∑ v ∈ B, u v := by
      calc B.card * u_min = ∑ _v ∈ B, u_min := by simp
        _ ≤ ∑ v ∈ B, u v := Finset.sum_le_sum fun v hv => humin v (hBK hv)
    omega

lemma phi1_sub_const {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (u : Fin a ⊕ Fin b → ℕ) (c : ℕ)
    (hSne : S.Nonempty) (hc : ∀ v ∈ S, c ≤ u v) :
    phi1 S (fun v => u v - c) + c * (S.card - 1) = phi1 S u := by
  obtain ⟨v0, hv0_mem, hv0_max⟩ := Finset.exists_max_image S u hSne
  have hmax1 : (S.image u).max.getD 0 = u v0 := by
    have hle : (S.image u).max = ((u v0 : ℕ) : WithBot ℕ) := by
      apply le_antisymm
      · rw [Finset.max_le_iff]; intro x hx; simp only [mem_image] at hx
        obtain ⟨w, hw, rfl⟩ := hx; exact WithBot.coe_le_coe.mpr (hv0_max w hw)
      · exact Finset.le_max (mem_image.mpr ⟨v0, hv0_mem, rfl⟩)
    rw [hle]; rfl
  have hmax2 : (S.image (fun v => u v - c)).max.getD 0 = u v0 - c := by
    have hle : (S.image (fun v => u v - c)).max = ((u v0 - c : ℕ) : WithBot ℕ) := by
      apply le_antisymm
      · rw [Finset.max_le_iff]; intro x hx; simp only [mem_image] at hx
        obtain ⟨w, hw, rfl⟩ := hx
        exact WithBot.coe_le_coe.mpr (Nat.sub_le_sub_right (hv0_max w hw) c)
      · exact Finset.le_max (mem_image.mpr ⟨v0, hv0_mem, rfl⟩)
    rw [hle]; rfl
  have hsum : (∑ v ∈ S, (u v - c)) + c * S.card = ∑ v ∈ S, u v := by
    have h1 : (∑ v ∈ S, (u v - c)) + ∑ _v ∈ S, c = ∑ v ∈ S, u v := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v hv => Nat.sub_add_cancel (hc v hv)
    simpa [Finset.sum_const, smul_eq_mul, Nat.mul_comm] using h1
  unfold phi1
  rw [hmax1, hmax2]
  dsimp only
  have h1 : 1 ≤ S.card := Finset.card_pos.mpr hSne
  have hcmul : c * (S.card - 1) + c = c * S.card := by rw [Nat.mul_sub, mul_one]; have := Nat.le_mul_of_pos_right c h1; omega
  have hv0_le1 : u v0 - c ≤ ∑ v ∈ S, (u v - c) :=
    Finset.single_le_sum (f := fun v => u v - c) (fun _ _ => Nat.zero_le _) hv0_mem
  have hv0_le2 : u v0 ≤ ∑ v ∈ S, u v := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv0_mem
  have hcv0 : c ≤ u v0 := hc v0 hv0_mem
  omega

lemma bipEdgesIn_sdiff_bound {a y : ℕ} (G : SimpleGraph (Fin a ⊕ Fin y))
    (K B : Finset (Fin a ⊕ Fin y)) (hBK : B ⊆ K) :
    let eA := (B.filter (·.isLeft)).card
    let eY := (B.filter (·.isRight)).card
    let a1 := ((K \ B).filter (·.isLeft)).card
    let y1 := ((K \ B).filter (·.isRight)).card
    bipEdgesIn G K ≤ bipEdgesIn G (K \ B) + (eA * y1 + eY * a1 + eA * eY) := by
  intro eA eY a1 y1
  unfold bipEdgesIn
  let S := Finset.univ.filter fun p : Fin a × Fin y =>
    Sum.inl p.1 ∈ K ∧ Sum.inr p.2 ∈ K ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let S0 := Finset.univ.filter fun p : Fin a × Fin y =>
    Sum.inl p.1 ∈ K \ B ∧ Sum.inr p.2 ∈ K \ B ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let BL := (B.filter (·.isLeft)).preimage Sum.inl (fun _ _ _ _ h => Sum.inl.inj h)
  let BR := (B.filter (·.isRight)).preimage Sum.inr (fun _ _ _ _ h => Sum.inr.inj h)
  let K1L := ((K \ B).filter (·.isLeft)).preimage Sum.inl (fun _ _ _ _ h => Sum.inl.inj h)
  let K1R := ((K \ B).filter (·.isRight)).preimage Sum.inr (fun _ _ _ _ h => Sum.inr.inj h)
  have hBL_c : BL.card = eA := by
    apply Finset.card_bij (fun x _ => Sum.inl x)
    · intro x hx; exact mem_preimage.mp hx
    · intro _ _ _ _ h; exact Sum.inl.inj h
    · intro v hv; cases v with
      | inl x => exact ⟨x, mem_preimage.mpr hv, rfl⟩
      | inr _ => simp at hv
  have hBR_c : BR.card = eY := by
    apply Finset.card_bij (fun x _ => Sum.inr x)
    · intro x hx; exact mem_preimage.mp hx
    · intro _ _ _ _ h; exact Sum.inr.inj h
    · intro v hv; cases v with
      | inr x => exact ⟨x, mem_preimage.mpr hv, rfl⟩
      | inl _ => simp at hv
  have hK1L_c : K1L.card = a1 := by
    apply Finset.card_bij (fun x _ => Sum.inl x)
    · intro x hx; exact mem_preimage.mp hx
    · intro _ _ _ _ h; exact Sum.inl.inj h
    · intro v hv; cases v with
      | inl x => exact ⟨x, mem_preimage.mpr hv, rfl⟩
      | inr _ => simp at hv
  have hK1R_c : K1R.card = y1 := by
    apply Finset.card_bij (fun x _ => Sum.inr x)
    · intro x hx; exact mem_preimage.mp hx
    · intro _ _ _ _ h; exact Sum.inr.inj h
    · intro v hv; cases v with
      | inr x => exact ⟨x, mem_preimage.mpr hv, rfl⟩
      | inl _ => simp at hv
  have hsub : S ⊆ S0 ∪ (BL ×ˢ K1R) ∪ (K1L ×ˢ BR) ∪ (BL ×ˢ BR) := by
    intro p hp
    simp only [S, mem_filter, mem_univ, true_and] at hp
    by_cases h1 : Sum.inl p.1 ∈ B <;> by_cases h2 : Sum.inr p.2 ∈ B
    · exact mem_union.mpr (Or.inr (Finset.mem_product.mpr
        ⟨Finset.mem_preimage.mpr (Finset.mem_filter.mpr ⟨h1, rfl⟩),
         Finset.mem_preimage.mpr (Finset.mem_filter.mpr ⟨h2, rfl⟩)⟩))
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (Finset.mem_product.mpr
        ⟨Finset.mem_preimage.mpr (Finset.mem_filter.mpr ⟨h1, rfl⟩),
         Finset.mem_preimage.mpr (Finset.mem_filter.mpr ⟨mem_sdiff.mpr ⟨hp.2.1, h2⟩, rfl⟩)⟩))))))
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (Finset.mem_product.mpr
        ⟨Finset.mem_preimage.mpr (Finset.mem_filter.mpr ⟨mem_sdiff.mpr ⟨hp.1, h1⟩, rfl⟩),
         Finset.mem_preimage.mpr (Finset.mem_filter.mpr ⟨h2, rfl⟩)⟩))))
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
        (mem_filter.mpr ⟨mem_univ _, mem_sdiff.mpr ⟨hp.1, h1⟩, mem_sdiff.mpr ⟨hp.2.1, h2⟩, hp.2.2⟩))))))
  have hc1 := Finset.card_le_card hsub
  have hu1 := Finset.card_union_le (S0 ∪ (BL ×ˢ K1R) ∪ (K1L ×ˢ BR)) (BL ×ˢ BR)
  have hu2 := Finset.card_union_le (S0 ∪ (BL ×ˢ K1R)) (K1L ×ˢ BR)
  have hu3 := Finset.card_union_le S0 (BL ×ˢ K1R)
  simp only [Finset.card_product, hBL_c, hBR_c, hK1L_c, hK1R_c] at hu1 hu2 hu3
  have hcomm : a1 * eY = eY * a1 := Nat.mul_comm a1 eY
  change S.card ≤ S0.card + (eA * y1 + eY * a1 + eA * eY)
  omega

lemma epsAllpairsTop1_sound {a y aR yR delta u_min : ℕ}
    (ha_le : a ≤ aR) (hy_le : y ≤ yR) (hdelta2 : 2 ≤ delta)
    (G : SimpleGraph (Fin a ⊕ Fin y))
    (hGb : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (u : Fin a ⊕ Fin y → ℕ) (K B : Finset (Fin a ⊕ Fin y))
    (hBK : B ⊆ K) (hBne : B.Nonempty)
    (hBL : (B.filter (·.isLeft)).card ≤ 1) (hBR : (B.filter (·.isRight)).card ≤ 1)
    (hKdeg : ∀ v ∈ K, delta ≤ (K.filter (G.Adj v)).card)
    (humin : ∀ v ∈ K, u_min ≤ u v)
    (hphi : phi1 K u < 1000 * bipEdgesIn G K)
    (he1_le : ∀ v ∈ K \ B, epsAllpairsTop1 delta u_min aR yR ≤ u v) :
    phi1 (K \ B) (fun v => u v - epsAllpairsTop1 delta u_min aR yR) < 1000 * bipEdgesIn G (K \ B) := by
  set e1 := epsAllpairsTop1 delta u_min aR yR
  set eA := (B.filter (·.isLeft)).card
  set eY := (B.filter (·.isRight)).card
  set e := eA + eY
  set a1 := ((K \ B).filter (·.isLeft)).card
  set y1 := ((K \ B).filter (·.isRight)).card
  have hB_card : B.card = e := by
    have hd : Disjoint (B.filter (·.isLeft)) (B.filter (·.isRight)) := by
      rw [Finset.disjoint_left]; intro v h1 h2; cases v <;> simp at h1 h2
    have hu : B.filter (·.isLeft) ∪ B.filter (·.isRight) = B := by ext v; cases v <;> simp
    rw [← hu, Finset.card_union_of_disjoint hd]
  have he_pos : 0 < e := by rw [← hB_card]; exact Finset.card_pos.mpr hBne
  have hK1_card : (K \ B).card = a1 + y1 := by
    have hd : Disjoint ((K \ B).filter (·.isLeft)) ((K \ B).filter (·.isRight)) := by
      rw [Finset.disjoint_left]; intro v h1 h2; cases v <;> simp at h1 h2
    have hu : (K \ B).filter (·.isLeft) ∪ (K \ B).filter (·.isRight) = K \ B := by ext v; cases v <;> simp
    rw [← hu, Finset.card_union_of_disjoint hd]
  -- Show `delta ≤ |K_L|` and `delta ≤ |K_R|`!
  have hKL_ge : delta ≤ (K.filter (·.isLeft)).card ∧ delta ≤ (K.filter (·.isRight)).card := by
    obtain ⟨v0, hv0⟩ := hBne.mono hBK
    have hd0 := hKdeg v0 hv0
    obtain ⟨v1, hv1⟩ := Finset.card_pos.mp (by omega : 0 < (K.filter (G.Adj v0)).card)
    have hv1' := mem_filter.mp hv1
    have hd1 := hKdeg v1 hv1'.1
    rcases hGb v0 v1 hv1'.2 with ⟨hL0, hR1⟩ | ⟨hR0, hL1⟩
    · have hRsub : K.filter (G.Adj v0) ⊆ K.filter (·.isRight) := fun w hw => by
        have hw' := mem_filter.mp hw; refine mem_filter.mpr ⟨hw'.1, ?_⟩
        rcases hGb v0 w hw'.2 with ⟨_, hRw⟩ | ⟨hRv, _⟩
        · exact hRw
        · cases v0 <;> simp_all
      have hLsub : K.filter (G.Adj v1) ⊆ K.filter (·.isLeft) := fun w hw => by
        have hw' := mem_filter.mp hw; refine mem_filter.mpr ⟨hw'.1, ?_⟩
        rcases hGb v1 w hw'.2 with ⟨hLv, _⟩ | ⟨_, hLw⟩
        · cases v1 <;> simp_all
        · exact hLw
      exact ⟨hd1.trans (Finset.card_le_card hLsub), hd0.trans (Finset.card_le_card hRsub)⟩
    · have hLsub : K.filter (G.Adj v0) ⊆ K.filter (·.isLeft) := fun w hw => by
        have hw' := mem_filter.mp hw; refine mem_filter.mpr ⟨hw'.1, ?_⟩
        rcases hGb v0 w hw'.2 with ⟨hLv, _⟩ | ⟨_, hLw⟩
        · cases v0 <;> simp_all
        · exact hLw
      have hRsub : K.filter (G.Adj v1) ⊆ K.filter (·.isRight) := fun w hw => by
        have hw' := mem_filter.mp hw; refine mem_filter.mpr ⟨hw'.1, ?_⟩
        rcases hGb v1 w hw'.2 with ⟨_, hRw⟩ | ⟨hRv, _⟩
        · exact hRw
        · cases v1 <;> simp_all
      exact ⟨hd0.trans (Finset.card_le_card hLsub), hd1.trans (Finset.card_le_card hRsub)⟩
  have hKL_split : (K.filter (·.isLeft)).card = a1 + eA := by
    have hd : Disjoint ((K \ B).filter (·.isLeft)) (B.filter (·.isLeft)) := by
      rw [Finset.disjoint_left]; intro v h1 h2; exact (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
    have hu : (K \ B).filter (·.isLeft) ∪ B.filter (·.isLeft) = K.filter (·.isLeft) := by
      ext v; simp only [mem_union, mem_filter, mem_sdiff]; constructor
      · rintro (⟨⟨h1, _⟩, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2⟩
        · exact ⟨hBK h1, h2⟩
      · rintro ⟨h1, h2⟩; by_cases hv : v ∈ B
        · exact Or.inr ⟨hv, h2⟩
        · exact Or.inl ⟨⟨h1, hv⟩, h2⟩
    rw [← hu, Finset.card_union_of_disjoint hd]
  have hKR_split : (K.filter (·.isRight)).card = y1 + eY := by
    have hd : Disjoint ((K \ B).filter (·.isRight)) (B.filter (·.isRight)) := by
      rw [Finset.disjoint_left]; intro v h1 h2; exact (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
    have hu : (K \ B).filter (·.isRight) ∪ B.filter (·.isRight) = K.filter (·.isRight) := by
      ext v; simp only [mem_union, mem_filter, mem_sdiff]; constructor
      · rintro (⟨⟨h1, _⟩, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2⟩
        · exact ⟨hBK h1, h2⟩
      · rintro ⟨h1, h2⟩; by_cases hv : v ∈ B
        · exact Or.inr ⟨hv, h2⟩
        · exact Or.inl ⟨⟨h1, hv⟩, h2⟩
    rw [← hu, Finset.card_union_of_disjoint hd]
  have hKL_le : (K.filter (·.isLeft)).card ≤ a := by
    have : (Finset.univ.filter fun w : Fin a ⊕ Fin y => w.isLeft) = Finset.univ.image Sum.inl := by
      ext w; cases w <;> simp
    calc (K.filter (·.isLeft)).card ≤ (Finset.univ.filter fun w : Fin a ⊕ Fin y => w.isLeft).card :=
          Finset.card_le_card fun w hw => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩
      _ = a := by rw [this, Finset.card_image_of_injective _ Sum.inl_injective]; simp
  have hKR_le : (K.filter (·.isRight)).card ≤ y := by
    have : (Finset.univ.filter fun w : Fin a ⊕ Fin y => w.isRight) = Finset.univ.image Sum.inr := by
      ext w; cases w <;> simp
    calc (K.filter (·.isRight)).card ≤ (Finset.univ.filter fun w : Fin a ⊕ Fin y => w.isRight).card :=
          Finset.card_le_card fun w hw => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩
      _ = y := by rw [this, Finset.card_image_of_injective _ Sum.inr_injective]; simp
  set a_lo := max 1 (delta - eA)
  set a_hi := aR - eA
  set y_lo := max 1 (delta - eY)
  set y_hi := yR - eY
  have ha1_lo : a_lo ≤ a1 := by omega
  have ha1_hi : a1 ≤ a_hi := by omega
  have hy1_lo : y_lo ≤ y1 := by omega
  have hy1_hi : y1 ≤ y_hi := by omega
  -- Extract the 4 corner bounds from `e1 = epsAllpairsTop1 delta u_min aR yR`:
  have hcorner : ∀ ac yc : ℕ, ac ∈ [a_lo, a_hi] → yc ∈ [y_lo, y_hi] →
      1000 * (eA * yc + eY * ac + eA * eY) ≤ e * u_min + e1 * (ac + yc - 1) := by
    intro ac yc hac hyc
    have hval_le : (let n1 := ac + yc
        if n1 ≤ 1 then 0
        else
          let lhs := 1000 * (eA * yc + eY * ac + eA * eY)
          let base := e * u_min
          if base < lhs then (lhs - base + (n1 - 2)) / (n1 - 1) else 0) ≤ e1 := by
      have hmem : (let n1 := ac + yc
          if n1 ≤ 1 then 0
          else
            let lhs := 1000 * (eA * yc + eY * ac + eA * eY)
            let base := e * u_min
            if base < lhs then (lhs - base + (n1 - 2)) / (n1 - 1) else 0) ∈
          ([0, 1].flatMap fun eA' =>
            [0, 1].flatMap fun eY' =>
              let e' := eA' + eY'
              if e' = 0 then []
              else
                let y_lo' := max 1 (delta - eY'); let y_hi' := yR - eY'
                let a_lo' := max 1 (delta - eA'); let a_hi' := aR - eA'
                if y_hi' < y_lo' ∨ a_hi' < a_lo' then []
                else
                  [a_lo', a_hi'].flatMap fun a' =>
                    [y_lo', y_hi'].map fun y' =>
                      let n1 := a' + y'
                      if n1 ≤ 1 then 0
                      else
                        let lhs := 1000 * (eA' * y' + eY' * a' + eA' * eY')
                        let base := e' * u_min
                        if base < lhs then (lhs - base + (n1 - 2)) / (n1 - 1) else 0) := by
        rw [List.mem_flatMap]; refine ⟨eA, by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, ?_⟩
        rw [List.mem_flatMap]; refine ⟨eY, by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, ?_⟩
        simp only [show ¬ (eA + eY = 0) by omega, ↓reduceIte, show ¬ (yR - eY < max 1 (delta - eY) ∨ aR - eA < max 1 (delta - eA)) by omega]
        rw [List.mem_flatMap]; refine ⟨ac, hac, ?_⟩
        rw [List.mem_map]; exact ⟨yc, hyc, rfl⟩
      exact (foldl_max_ge _ id 0).2 _ hmem
    have hn1_ge2 : 2 ≤ ac + yc := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hac hyc
      rcases hac with rfl | rfl <;> rcases hyc with rfl | rfl <;> omega
    simp only [show ¬ (ac + yc ≤ 1) by omega, ↓reduceIte] at hval_le
    split_ifs at hval_le with hlt
    · have hpos : 0 < ac + yc - 1 := by omega
      have hmul := Nat.mul_le_mul_right (ac + yc - 1) hval_le
      have hdiv := Nat.div_add_mod (1000 * (eA * yc + eY * ac + eA * eY) - e * u_min + (ac + yc - 2)) (ac + yc - 1)
      have hmod := Nat.mod_lt (1000 * (eA * yc + eY * ac + eA * eY) - e * u_min + (ac + yc - 2)) hpos
      rw [Nat.mul_comm] at hmul
      omega
    · omega
  -- Interpolate in `ac ∈ [a_lo, a_hi]` at `y_lo` and `y_hi`, then in `yc ∈ [y_lo, y_hi]` at `a1`:
  have hrow : ∀ yc : ℕ, yc ∈ [y_lo, y_hi] →
      1000 * (eA * yc + eY * a1 + eA * eY) ≤ e * u_min + e1 * (a1 + yc - 1) := by
    intro yc hyc
    have h1 := hcorner a_lo yc (by simp) hyc
    have h2 := hcorner a_hi yc (by simp) hyc
    have hyc1 : 1 ≤ yc := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hyc; rcases hyc with rfl | rfl <;> omega
    have h_a := affine_le_endpoints_gen a1 a_lo a_hi (1000 * (eA * yc + eA * eY)) (1000 * eY) e1
      (e * u_min + e1 * (yc - 1)) ha1_lo ha1_hi
      (by have : e1 * (a_lo + yc - 1) = e1 * a_lo + e1 * (yc - 1) := by rw [← Nat.mul_add]; congr 1; omega
          linarith)
      (by have : e1 * (a_hi + yc - 1) = e1 * a_hi + e1 * (yc - 1) := by rw [← Nat.mul_add]; congr 1; omega
          linarith)
    have : e1 * (a1 + yc - 1) = e1 * a1 + e1 * (yc - 1) := by rw [← Nat.mul_add]; congr 1; omega
    linarith
  have hmid : 1000 * (eA * y1 + eY * a1 + eA * eY) ≤ e * u_min + e1 * (a1 + y1 - 1) := by
    have h1 := hrow y_lo (by simp)
    have h2 := hrow y_hi (by simp)
    have ha1_1 : 1 ≤ a1 := by omega
    have h_y := affine_le_endpoints_gen y1 y_lo y_hi (1000 * (eY * a1 + eA * eY)) (1000 * eA) e1
      (e * u_min + e1 * (a1 - 1)) hy1_lo hy1_hi
      (by have : e1 * (a1 + y_lo - 1) = e1 * y_lo + e1 * (a1 - 1) := by rw [← Nat.mul_add]; congr 1; omega
          linarith)
      (by have : e1 * (a1 + y_hi - 1) = e1 * y_hi + e1 * (a1 - 1) := by rw [← Nat.mul_add]; congr 1; omega
          linarith)
    have : e1 * (a1 + y1 - 1) = e1 * y1 + e1 * (a1 - 1) := by rw [← Nat.mul_add]; congr 1; omega
    linarith
  have hK1_ne : (K \ B).Nonempty := Finset.card_pos.mp (by omega)
  have hdrop := phi1_sdiff_drop K B u u_min hBK hK1_ne humin
  have hsubc := phi1_sub_const (K \ B) u e1 hK1_ne he1_le
  have hedge := bipEdgesIn_sdiff_bound G K B hBK
  change bipEdgesIn G K ≤ bipEdgesIn G (K \ B) + (eA * y1 + eY * a1 + eA * eY) at hedge
  rw [hB_card] at hdrop
  rw [hK1_card] at hsubc
  omega

lemma nat_repeat_succ {α : Type} (f : α → α) (n : ℕ) (a : α) :
    Nat.repeat f (n + 1) a = f (Nat.repeat f n a) := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih => first | rfl | exact ih (f a)

lemma runR3Aux_C_gt {m d1 d2 d3 aR yR lam fuel C W W1 W2 W3 : ℕ}
    (h : runR3Aux m d1 d2 d3 aR yR lam fuel C W W1 W2 W3 = true) :
    lam * W + 1000 < C := by
  cases fuel with
  | zero => simp [runR3Aux, Nat.repeat] at h
  | succ f =>
    unfold runR3Aux at h
    rw [nat_repeat_succ] at h
    dsimp only at h
    by_cases hle : C ≤ lam * W + 1000
    · simp [hle] at h
    · omega

lemma runR3Aux_sound {m d1 d2 d3 aR yR lam : ℕ}
    (hFE : FiniteEngines) (hGHLM : BipGHLM)
    (haR_le : aR ≤ m - 2) (haR : 1 ≤ aR) (hyR : 1 ≤ yR) (hyR_le : yR ≤ aR)
    (fuel : ℕ) :
    ∀ (a y C W W1 W2 W3 : ℕ), a ≤ aR → y ≤ yR →
      W1 ≤ dCSharp m d1 → W2 ≤ dCSharp m d2 → W3 ≤ dCSharp m d3 →
      ∀ (G : SimpleGraph (Fin a ⊕ Fin y)),
        (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
        ∀ (w1 w2 w3 w_cap : Fin a ⊕ Fin y → ℕ),
          (∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2 ∧ w3 v ≤ W3) →
          (∀ v, w_cap v ≤ W ∧ w_cap v ≤ w1 v + w2 v + w3 v) →
          (∀ x y, x ≠ y → ∀ k ℓ : ℕ, 3 ≤ k →
            (∀ j : ℕ, j < k → ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧
              P.length ≤ (if x.isLeft = y.isLeft then 2 * m - 4 else 2 * m - 3)) →
            w1 y ≤ tradeT m d1 k (w1 x) ∧ w2 y ≤ tradeT m d2 k (w2 x) ∧ w3 y ≤ tradeT m d3 k (w3 x)) →
          phi1 (Finset.univ : Finset (Fin a ⊕ Fin y)) (fun v => C - lam * w_cap v) <
            1000 * bipEdgesIn G Finset.univ →
          runR3Aux m d1 d2 d3 aR yR lam fuel C W W1 W2 W3 = true →
          False := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; simp [runR3Aux, Nat.repeat] at h
  | succ f ih =>
    intro a y C W W1 W2 W3 ha_le hy_le hW1 hW2 hW3 G hGb w1 w2 w3 w_cap hw hwcap htrade hphi hrun
    have hC_gt : lam * W + 1000 < C := runR3Aux_C_gt hrun
    unfold runR3Aux at hrun
    rw [nat_repeat_succ] at hrun
    dsimp only at hrun
    simp only [show ¬ (C ≤ lam * W + 1000) by omega, ↓reduceIte] at hrun
    set u_min := C - lam * W
    set delta := u_min / 1000 + 1
    have h2ab : 2 ≤ a + y := by
      by_contra hlt
      have h0 : bipEdgesIn G Finset.univ = 0 := by
        have := bipEdgesIn_le_rect G Finset.univ
        have : a * y = 0 := by
          cases a with
          | zero => simp
          | succ a' => cases y with | zero => simp | succ y' => omega
        omega
      omega
    have humin_v : ∀ v, u_min ≤ C - lam * w_cap v := fun v => by
      have := Nat.mul_le_mul_left lam (hwcap v).1; omega
    obtain ⟨K, hKcard, hKconn, hK2conn, hKphi, hKdeg_raw⟩ :=
      hFE.2.2 1000 a y u_min (by omega) (by omega) h2ab G hGb (fun v => C - lam * w_cap v) humin_v hphi
    have hKdeg : ∀ v ∈ K, delta ≤ (K.filter (G.Adj v)).card := fun v hv => by
      have := hKdeg_raw v hv; omega
    by_cases hyd : yR < delta
    · -- `K` has min degree ≥ `delta > yR ≥ y`, impossible since `K_L` is nonempty!
      obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
      have hd0 := hKdeg v0 hv0
      obtain ⟨v1, hv1⟩ := Finset.card_pos.mp (by omega : 0 < (K.filter (G.Adj v0)).card)
      have hv1' := mem_filter.mp hv1
      obtain ⟨vL, hvL, hvL_isL⟩ : ∃ v ∈ K, v.isLeft := by
        rcases hGb v0 v1 hv1'.2 with ⟨hL0, _⟩ | ⟨_, hL1⟩
        · exact ⟨v0, hv0, hL0⟩
        · exact ⟨v1, hv1'.1, hL1⟩
      have hdeg_le : (K.filter (G.Adj vL)).card ≤ y := by
        have hsub : K.filter (G.Adj vL) ⊆ Finset.univ.image Sum.inr := fun w hw => by
          have hw' := mem_filter.mp hw
          rcases hGb vL w hw'.2 with ⟨_, hRw⟩ | ⟨hRv, _⟩
          · cases w with | inr z => exact mem_image.mpr ⟨z, mem_univ _, rfl⟩ | inl _ => simp at hRw
          · cases vL <;> simp at hvL_isL hRv
        calc (K.filter (G.Adj vL)).card ≤ (Finset.univ.image (Sum.inr : Fin y → Fin a ⊕ Fin y)).card :=
              Finset.card_le_card hsub
          _ = y := by rw [Finset.card_image_of_injective _ Sum.inr_injective]; simp
      have := hKdeg vL hvL; omega
    · simp only [hyd, ↓reduceIte] at hrun
      set t_auto := max delta ((aR + 2) / 2)
      by_cases htc : checkTcoresR3 m d1 d2 d3 aR yR lam C W W1 W2 W3 delta t_auto = true
      · exact checkTcoresR3_sound hGHLM ha_le hy_le haR_le haR hyR hyR_le G hGb w1 w2 w3 w_cap K hKcard hKdeg
          (fun v _ => (hw v).1) (fun v _ => (hw v).2.1) (fun v _ => (hw v).2.2)
          hW1 hW2 hW3 (fun v _ => hwcap v) htrade rfl hKphi hC_gt htc
      · simp only [htc, Bool.false_eq_true, ↓reduceIte] at hrun
        by_cases hd2 : delta < 2
        · simp [hd2] at hrun
        · simp only [hd2, ↓reduceIte] at hrun
          set wn1 := m0OfF (getF m d1 (delta - 1) false) W1
          set wn2 := m0OfF (getF m d2 (delta - 1) false) W2
          set wn3 := m0OfF (getF m d3 (delta - 1) false) W3
          set drop1 := W1 - wn1; set drop2 := W2 - wn2; set drop3 := W3 - wn3
          set bestDrop := max drop1 (max drop2 drop3)
          by_cases hbd0 : bestDrop = 0
          · simp [hbd0] at hrun
          · simp only [hbd0, ↓reduceIte] at hrun
            set tup := if bestDrop = drop1 then (wn1, W2, W3)
              else if bestDrop = drop2 then (W1, wn2, W3) else (W1, W2, wn3)
            set W1' := tup.1; set W2' := tup.2.1; set W3' := tup.2.2
            set W' := min W (W1' + W2' + W3')
            set e1 := epsAllpairsTop1 delta u_min aR yR
            have hCe1 : ¬ (C ≤ e1) := fun h => by simp [h] at hrun
            simp only [hCe1, ↓reduceIte] at hrun
            have hC'_gt : lam * W' + 1000 < C - e1 := runR3Aux_C_gt hrun
            -- Same-side tradeoff in 2-connected `K` with min degree ≥ `delta`:
            have hK_trade : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → x.isLeft = y.isLeft →
                w1 y ≤ (getF m d1 (delta - 1) false).getD (w1 x) 0 ∧
                w2 y ≤ (getF m d2 (delta - 1) false).getD (w2 x) 0 ∧
                w3 y ≤ (getF m d3 (delta - 1) false).getD (w3 x) 0 := by
              have hP : ∀ (x y : K), (x ≠ y ∧ x.1.isLeft = y.1.isLeft) →
                  (3 ≤ delta - 1 → w1 y.1 ≤ tradeT m d1 (delta - 1) (w1 x.1) ∧
                    w2 y.1 ≤ tradeT m d2 (delta - 1) (w2 x.1) ∧ w3 y.1 ≤ tradeT m d3 (delta - 1) (w3 x.1)) := by
                intro ⟨x, hx⟩ ⟨y, hy⟩ ⟨hne, hsame⟩ hk3
                have hne' : x ≠ y := fun h => hne (Subtype.ext h)
                obtain ⟨ℓ, hℓ, hpaths⟩ := ghlm_same_side_in_H (k := delta - 1) (by omega) hGHLM G hGb K hKcard
                  ⟨hKconn, hK2conn⟩ (fun v hv => by have := hKdeg v hv; omega) x y hx hy hne' hsame
                apply htrade x y hne' (delta - 1) ℓ hk3
                intro j hj
                obtain ⟨P, hP_path, hP_len, _⟩ := hpaths j hj
                have hlen_le := walk_len_le_two_left G hGb P hP_path
                refine ⟨P, hP_path, hP_len, by omega, ?_⟩
                simp only [hsame, ↓reduceIte]; omega
              let P_rel : K → K → Prop := fun x y => x ≠ y ∧ x.1.isLeft = y.1.isLeft
              have hPsym : ∀ x y, P_rel x y → P_rel y x := fun x y ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩
              have h1 := getF_false_sound (m := m) (d := d1) (k := delta - 1) (P := P_rel) (w := fun z : K => w1 z.1)
                hPsym (fun z => (hw z.1).1.trans hW1) (fun hk3 x y hxy => (hP x y hxy hk3).1)
              have h2 := getF_false_sound (m := m) (d := d2) (k := delta - 1) (P := P_rel) (w := fun z : K => w2 z.1)
                hPsym (fun z => (hw z.1).2.1.trans hW2) (fun hk3 x y hxy => (hP x y hxy hk3).2.1)
              have h3 := getF_false_sound (m := m) (d := d3) (k := delta - 1) (P := P_rel) (w := fun z : K => w3 z.1)
                hPsym (fun z => (hw z.1).2.2.trans hW3) (fun hk3 x y hxy => (hP x y hxy hk3).2.2)
              intro x hx y hy hxy hsame
              have hrel : P_rel ⟨x, hx⟩ ⟨y, hy⟩ := ⟨fun h => hxy (congrArg Subtype.val h), hsame⟩
              exact ⟨h1 _ _ hrel, h2 _ _ hrel, h3 _ _ hrel⟩
            -- Build bad set `B ⊆ K` with `|B_L| ≤ 1`, `|B_R| ≤ 1` such that `∀ v ∈ K \ B, w_i v ≤ W_i'`!
            obtain ⟨B, hBK, hBL, hBR, hK1_w, hW'_le⟩ :
                ∃ B ⊆ K, (B.filter (·.isLeft)).card ≤ 1 ∧ (B.filter (·.isRight)).card ≤ 1 ∧
                  (∀ v ∈ K \ B, w1 v ≤ W1' ∧ w2 v ≤ W2' ∧ w3 v ≤ W3') ∧
                  (W1' ≤ dCSharp m d1 ∧ W2' ≤ dCSharp m d2 ∧ W3' ≤ dCSharp m d3) := by
              by_cases hc1 : bestDrop = drop1
              · have htup : W1' = wn1 ∧ W2' = W2 ∧ W3' = W3 := by simp [W1', W2', W3', tup, hc1]
                let BL := (K.filter (·.isLeft)).filter fun v => wn1 < w1 v
                let BR := (K.filter (·.isRight)).filter fun v => wn1 < w1 v
                have hBLc : BL.card ≤ 1 := at_most_one_above_m0
                  (fun x hx => by rw [getF_len]; exact le_min (hw x).1 ((hw x).1.trans hW1))
                  (fun x hx y hy hne => (hK_trade x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne
                    (by rw [(mem_filter.mp hx).2, (mem_filter.mp hy).2])).1)
                have hBRc : BR.card ≤ 1 := at_most_one_above_m0
                  (fun x hx => by rw [getF_len]; exact le_min (hw x).1 ((hw x).1.trans hW1))
                  (fun x hx y hy hne => (hK_trade x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne
                    (by have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2
                        cases x <;> cases y <;> simp at hx' hy' ⊢)).1)
                refine ⟨BL ∪ BR, Finset.union_subset ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
                  ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)), ?_, ?_, ?_, ?_⟩
                · have : (BL ∪ BR).filter (·.isLeft) ⊆ BL := fun v hv => by
                    have hv' := mem_filter.mp hv; rcases mem_union.mp hv'.1 with h | h
                    · exact h
                    · have htmp := (mem_filter.mp (mem_filter.mp h).1).2
                      have htmp2 := hv'.2
                      cases v <;> simp at htmp htmp2
                  exact (Finset.card_le_card this).trans hBLc
                · have : (BL ∪ BR).filter (·.isRight) ⊆ BR := fun v hv => by
                    have hv' := mem_filter.mp hv; rcases mem_union.mp hv'.1 with h | h
                    · have htmp := (mem_filter.mp (mem_filter.mp h).1).2
                      have htmp2 := hv'.2
                      cases v <;> simp at htmp htmp2
                    · exact h
                  exact (Finset.card_le_card this).trans hBRc
                · intro v hv; have hv' := mem_sdiff.mp hv
                  refine ⟨?_, htup.2.1 ▸ (hw v).2.1, htup.2.2 ▸ (hw v).2.2⟩
                  rw [htup.1]; by_contra hgt; push_neg at hgt
                  cases v with
                  | inl x => exact hv'.2 (mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨hv'.1, rfl⟩, hgt⟩)))
                  | inr z => exact hv'.2 (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨hv'.1, rfl⟩, hgt⟩)))
                · refine ⟨?_, htup.2.1 ▸ hW2, htup.2.2 ▸ hW3⟩
                  rw [htup.1]; exact (m0OfF_le _ _).trans ((min_le_left _ _).trans hW1)
              · by_cases hc2 : bestDrop = drop2
                · have htup : W1' = W1 ∧ W2' = wn2 ∧ W3' = W3 := by
                    simp only [W1', W2', W3', tup, if_neg hc1, if_pos hc2, and_self]
                  let BL := (K.filter (·.isLeft)).filter fun v => wn2 < w2 v
                  let BR := (K.filter (·.isRight)).filter fun v => wn2 < w2 v
                  have hBLc : BL.card ≤ 1 := at_most_one_above_m0
                    (fun x hx => by rw [getF_len]; exact le_min (hw x).2.1 ((hw x).2.1.trans hW2))
                    (fun x hx y hy hne => (hK_trade x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne
                      (by rw [(mem_filter.mp hx).2, (mem_filter.mp hy).2])).2.1)
                  have hBRc : BR.card ≤ 1 := at_most_one_above_m0
                    (fun x hx => by rw [getF_len]; exact le_min (hw x).2.1 ((hw x).2.1.trans hW2))
                    (fun x hx y hy hne => (hK_trade x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne
                      (by have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2
                          cases x <;> cases y <;> simp at hx' hy' ⊢)).2.1)
                  refine ⟨BL ∪ BR, Finset.union_subset ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
                    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)), ?_, ?_, ?_, ?_⟩
                  · have : (BL ∪ BR).filter (·.isLeft) ⊆ BL := fun v hv => by
                      have hv' := mem_filter.mp hv; rcases mem_union.mp hv'.1 with h | h
                      · exact h
                      · have htmp := (mem_filter.mp (mem_filter.mp h).1).2
                        have htmp2 := hv'.2
                        cases v <;> simp at htmp htmp2
                    exact (Finset.card_le_card this).trans hBLc
                  · have : (BL ∪ BR).filter (·.isRight) ⊆ BR := fun v hv => by
                      have hv' := mem_filter.mp hv; rcases mem_union.mp hv'.1 with h | h
                      · have htmp := (mem_filter.mp (mem_filter.mp h).1).2
                        have htmp2 := hv'.2
                        cases v <;> simp at htmp htmp2
                      · exact h
                    exact (Finset.card_le_card this).trans hBRc
                  · intro v hv; have hv' := mem_sdiff.mp hv
                    refine ⟨htup.1 ▸ (hw v).1, ?_, htup.2.2 ▸ (hw v).2.2⟩
                    rw [htup.2.1]; by_contra hgt; push_neg at hgt
                    cases v with
                    | inl x => exact hv'.2 (mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨hv'.1, rfl⟩, hgt⟩)))
                    | inr z => exact hv'.2 (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨hv'.1, rfl⟩, hgt⟩)))
                  · refine ⟨htup.1 ▸ hW1, ?_, htup.2.2 ▸ hW3⟩
                    rw [htup.2.1]; exact (m0OfF_le _ _).trans ((min_le_left _ _).trans hW2)
                · have htup : W1' = W1 ∧ W2' = W2 ∧ W3' = wn3 := by
                    simp only [W1', W2', W3', tup, if_neg hc1, if_neg hc2, and_self]
                  let BL := (K.filter (·.isLeft)).filter fun v => wn3 < w3 v
                  let BR := (K.filter (·.isRight)).filter fun v => wn3 < w3 v
                  have hBLc : BL.card ≤ 1 := at_most_one_above_m0
                    (fun x hx => by rw [getF_len]; exact le_min (hw x).2.2 ((hw x).2.2.trans hW3))
                    (fun x hx y hy hne => (hK_trade x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne
                      (by rw [(mem_filter.mp hx).2, (mem_filter.mp hy).2])).2.2)
                  have hBRc : BR.card ≤ 1 := at_most_one_above_m0
                    (fun x hx => by rw [getF_len]; exact le_min (hw x).2.2 ((hw x).2.2.trans hW3))
                    (fun x hx y hy hne => (hK_trade x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne
                      (by have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2
                          cases x <;> cases y <;> simp at hx' hy' ⊢)).2.2)
                  refine ⟨BL ∪ BR, Finset.union_subset ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
                    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)), ?_, ?_, ?_, ?_⟩
                  · have : (BL ∪ BR).filter (·.isLeft) ⊆ BL := fun v hv => by
                      have hv' := mem_filter.mp hv; rcases mem_union.mp hv'.1 with h | h
                      · exact h
                      · have htmp := (mem_filter.mp (mem_filter.mp h).1).2
                        have htmp2 := hv'.2
                        cases v <;> simp at htmp htmp2
                    exact (Finset.card_le_card this).trans hBLc
                  · have : (BL ∪ BR).filter (·.isRight) ⊆ BR := fun v hv => by
                      have hv' := mem_filter.mp hv; rcases mem_union.mp hv'.1 with h | h
                      · have htmp := (mem_filter.mp (mem_filter.mp h).1).2
                        have htmp2 := hv'.2
                        cases v <;> simp at htmp htmp2
                      · exact h
                    exact (Finset.card_le_card this).trans hBRc
                  · intro v hv; have hv' := mem_sdiff.mp hv
                    refine ⟨htup.1 ▸ (hw v).1, htup.2.1 ▸ (hw v).2.1, ?_⟩
                    rw [htup.2.2]; by_contra hgt; push_neg at hgt
                    cases v with
                    | inl x => exact hv'.2 (mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨hv'.1, rfl⟩, hgt⟩)))
                    | inr z => exact hv'.2 (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨hv'.1, rfl⟩, hgt⟩)))
                  · refine ⟨htup.1 ▸ hW1, htup.2.1 ▸ hW2, ?_⟩
                    rw [htup.2.2]; exact (m0OfF_le _ _).trans ((min_le_left _ _).trans hW3)
            -- Check `w_cap v ≤ W'` and `e1 ≤ C - lam * w_cap v` on `K1 := K \ B`:
            set K1 := K \ B
            have hwcap_K1 : ∀ v ∈ K1, w_cap v ≤ W' ∧ e1 ≤ C - lam * w_cap v := fun v hv => by
              have h1 := hK1_w v hv
              have h2 := hwcap v
              have hleW' : w_cap v ≤ W' := le_min h2.1 (by omega)
              have hmul := Nat.mul_le_mul_left lam hleW'
              exact ⟨hleW', by omega⟩
            -- Get strict potential inequality on `K1` with `u' v = (C - e1) - lam * w_cap v`:
            have hK1_phi : phi1 K1 (fun v => (C - e1) - lam * w_cap v) < 1000 * bipEdgesIn G K1 := by
              have hu_eq : ∀ v ∈ K1, (C - e1) - lam * w_cap v = (C - lam * w_cap v) - e1 := fun v hv => by
                have := (hwcap_K1 v hv).2; omega
              have hphi_eq : phi1 K1 (fun v => (C - e1) - lam * w_cap v) =
                  phi1 K1 (fun v => (C - lam * w_cap v) - e1) := by
                unfold phi1
                have hs : ∑ v ∈ K1, ((C - e1) - lam * w_cap v) = ∑ v ∈ K1, ((C - lam * w_cap v) - e1) :=
                  Finset.sum_congr rfl hu_eq
                have hi : K1.image (fun v => (C - e1) - lam * w_cap v) =
                    K1.image (fun v => (C - lam * w_cap v) - e1) := by
                  ext z; simp only [mem_image]; constructor <;>
                    (rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, by rw [hu_eq v hv]⟩)
                rw [hs, hi]
              rw [hphi_eq]
              by_cases hBne : B.Nonempty
              · exact epsAllpairsTop1_sound ha_le hy_le (by omega) G hGb (fun v => C - lam * w_cap v)
                  K B hBK hBne hBL hBR hKdeg (fun v _ => humin_v v) hKphi (fun v hv => (hwcap_K1 v hv).2)
              · rw [Finset.not_nonempty_iff_eq_empty] at hBne
                have hK1_eq : K1 = K := by simp [K1, hBne]
                rw [hK1_eq]
                have hsub := phi1_sub_const K (fun v => C - lam * w_cap v) e1
                  (Finset.card_pos.mp (by omega)) (fun v hv => (hwcap_K1 v (hK1_eq ▸ hv)).2)
                omega
            -- Reindex `K1` to `Fin a1 ⊕ Fin y1` and invoke `ih`!
            let L1 : Finset (Fin a) := (K1.filter (·.isLeft)).preimage Sum.inl (fun _ _ _ _ h => Sum.inl.inj h)
            let R1 : Finset (Fin y) := (K1.filter (·.isRight)).preimage Sum.inr (fun _ _ _ _ h => Sum.inr.inj h)
            let eL : Fin L1.card ≃ L1 := L1.equivFin.symm
            let eR : Fin R1.card ≃ R1 := R1.equivFin.symm
            let emb : Fin L1.card ⊕ Fin R1.card → Fin a ⊕ Fin y :=
              Sum.map (fun i => (eL i).1) (fun j => (eR j).1)
            have hemb_inj : Function.Injective emb := by
              intro u1 u2 heq; cases u1 with
              | inl i1 => cases u2 with
                | inl i2 => congr 1; apply eL.injective; exact Subtype.ext (Sum.inl.inj heq)
                | inr _ => simp [emb] at heq
              | inr j1 => cases u2 with
                | inl _ => simp [emb] at heq
                | inr j2 => congr 1; apply eR.injective; exact Subtype.ext (Sum.inr.inj heq)
            have hemb_mem : ∀ z, emb z ∈ K1 := by
              intro z; cases z with
              | inl i => exact (mem_filter.mp (mem_preimage.mp (eL i).2)).1
              | inr j => exact (mem_filter.mp (mem_preimage.mp (eR j).2)).1
            have hemb_img : Finset.univ.image emb = K1 := by
              ext v; simp only [mem_image, mem_univ, true_and]; constructor
              · rintro ⟨z, rfl⟩; exact hemb_mem z
              · intro hv; cases v with
                | inl x =>
                  have hx : x ∈ L1 := mem_preimage.mpr (mem_filter.mpr ⟨hv, rfl⟩)
                  exact ⟨Sum.inl (eL.symm ⟨x, hx⟩), by simp [emb]⟩
                | inr z =>
                  have hz : z ∈ R1 := mem_preimage.mpr (mem_filter.mpr ⟨hv, rfl⟩)
                  exact ⟨Sum.inr (eR.symm ⟨z, hz⟩), by simp [emb]⟩
            let G1 : SimpleGraph (Fin L1.card ⊕ Fin R1.card) := G.comap emb
            have hG1b : ∀ u v, G1.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
              intro u v huv; rcases hGb (emb u) (emb v) huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · cases u <;> cases v <;> simp [emb] at h1 h2 ⊢
              · cases u <;> cases v <;> simp [emb] at h1 h2 ⊢
            have hphi_G1 : phi1 (Finset.univ : Finset (Fin L1.card ⊕ Fin R1.card))
                (fun z => (C - e1) - lam * w_cap (emb z)) = phi1 K1 (fun v => (C - e1) - lam * w_cap v) := by
              unfold phi1
              have hs : ∑ z : Fin L1.card ⊕ Fin R1.card, ((C - e1) - lam * w_cap (emb z)) =
                  ∑ v ∈ K1, ((C - e1) - lam * w_cap v) := by
                rw [← hemb_img, Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
              have hi : (Finset.univ : Finset (Fin L1.card ⊕ Fin R1.card)).image
                  (fun z => (C - e1) - lam * w_cap (emb z)) =
                  K1.image (fun v => (C - e1) - lam * w_cap v) := by
                rw [← hemb_img, Finset.image_image]; rfl
              rw [hs, hi]
            have hedges_G1 : bipEdgesIn G1 Finset.univ = bipEdgesIn G K1 := by
              unfold bipEdgesIn
              apply Finset.card_bij (fun p _ => ((eL p.1).1, (eR p.2).1))
              · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢
                refine ⟨hemb_mem (Sum.inl p.1), hemb_mem (Sum.inr p.2), hp⟩
              · intro p1 _ p2 _ heq
                have h1 : eL p1.1 = eL p2.1 := Subtype.ext (Prod.mk.inj heq).1
                have h2 : eR p1.2 = eR p2.2 := Subtype.ext (Prod.mk.inj heq).2
                exact Prod.ext (eL.injective h1) (eR.injective h2)
              · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq
                have hq1 : q.1 ∈ L1 := mem_preimage.mpr (mem_filter.mpr ⟨hq.1, rfl⟩)
                have hq2 : q.2 ∈ R1 := mem_preimage.mpr (mem_filter.mpr ⟨hq.2.1, rfl⟩)
                refine ⟨(eL.symm ⟨q.1, hq1⟩, eR.symm ⟨q.2, hq2⟩), ?_, by simp⟩
                simp only [mem_filter, mem_univ, true_and, G1, SimpleGraph.comap_adj, emb]
                simpa using hq.2.2
            have ha1_le : L1.card ≤ aR := (Finset.card_le_univ L1).trans (by simpa using ha_le)
            have hy1_le : R1.card ≤ yR := (Finset.card_le_univ R1).trans (by simpa using hy_le)
            let hom : G1 →g G := ⟨emb, fun h => h⟩
            exact ih L1.card R1.card (C - e1) W' W1' W2' W3' ha1_le hy1_le hW'_le.1 hW'_le.2.1 hW'_le.2.2
              G1 hG1b (fun z => w1 (emb z)) (fun z => w2 (emb z)) (fun z => w3 (emb z)) (fun z => w_cap (emb z))
              (fun z => hK1_w (emb z) (hemb_mem z))
              (fun z => ⟨(hwcap_K1 (emb z) (hemb_mem z)).1, (hwcap (emb z)).2⟩)
              (fun x1 y1 hne k ℓ hk3 hpaths => by
                apply htrade (emb x1) (emb y1) (fun h => hne (hemb_inj h)) k ℓ hk3
                intro j hj
                obtain ⟨P, hP_path, hP_len, hP2, hPmax⟩ := hpaths j hj
                have hsame : (emb x1).isLeft = (emb y1).isLeft ↔ x1.isLeft = y1.isLeft := by
                  cases x1 <;> cases y1 <;> simp [emb]
                have hmap_path : (P.map hom).IsPath := by
                  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
                  exact hP_path.support_nodup.map hemb_inj
                refine ⟨P.map hom, hmap_path, by simpa using hP_len, by simpa using hP2, ?_⟩
                simp only [SimpleGraph.Walk.length_map, hsame]; exact hPmax)
              (by rw [hphi_G1, hedges_G1]; exact hK1_phi)
              hrun

lemma verifyR3Box_sound {m d1 d2 d3 eFixed W1 W2 W3 : ℕ} {wit : Option (Bool × ℕ)}
    (hm : 10 ≤ m) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2) (hd3 : 1 ≤ d3) (hd_sum : d1 + d2 + d3 ≤ m - 2)
    (hW1 : W1 ≤ dCSharp m d1) (hW2 : W2 ≤ dCSharp m d2) (hW3 : W3 ≤ dCSharp m d3)
    (hFE : FiniteEngines) (hGHLM : BipGHLM)
    (R : SimpleGraph (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3)))
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (w1 w2 w3 : Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3) → ℕ)
    (hw : ∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2 ∧ w3 v ≤ W3)
    (hge : (4 * m - 1) * (4 * m - 2) ≤ 3 * (eFixed +
      (Finset.univ.filter fun p : Fin (m - 1 - d1 - d2 - d3) × Fin (m - 2 - d1 - d2 - d3) =>
        R.Adj (Sum.inl p.1) (Sum.inr p.2)).card + ∑ v, (w1 v + w2 v + w3 v)))
    (htrade : ∀ x y, x ≠ y → ∀ k ℓ : ℕ, 3 ≤ k →
      (∀ j : ℕ, j < k → ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧
        P.length ≤ (if x.isLeft = y.isLeft then 2 * m - 4 else 2 * m - 3)) →
      w1 y ≤ tradeT m d1 k (w1 x) ∧ w2 y ≤ tradeT m d2 k (w2 x) ∧ w3 y ≤ tradeT m d3 k (w3 x))
    (hkn : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      (1 ≤ w1 x → 1 ≤ w1 y → 1 ≤ w2 x → 1 ≤ w2 y →
        kappaWin m d1 (w1 x) (w1 y) + kappaWin m d2 (w2 x) (w2 y) ≤ m - 3) ∧
      (1 ≤ w1 x → 1 ≤ w1 y → 1 ≤ w3 x → 1 ≤ w3 y →
        kappaWin m d1 (w1 x) (w1 y) + kappaWin m d3 (w3 x) (w3 y) ≤ m - 3) ∧
      (1 ≤ w2 x → 1 ≤ w2 y → 1 ≤ w3 x → 1 ≤ w3 y →
        kappaWin m d2 (w2 x) (w2 y) + kappaWin m d3 (w3 x) (w3 y) ≤ m - 3))
    (hver : verifyR3Box m d1 d2 d3 eFixed W1 W2 W3 wit = true) : False := by
  let target := ((4 * m - 1) * (4 * m - 2) + 2) / 3
  let aR := m - 1 - d1 - d2 - d3
  let yR := m - 2 - d1 - d2 - d3
  let nR := aR + yR
  let E_R := aR * yR
  let kn := kneserWinCapR3 m d1 d2 d3 W1 W2 W3
  have hbip_eq : (Finset.univ.filter fun p : Fin aR × Fin yR =>
      R.Adj (Sum.inl p.1) (Sum.inr p.2)).card = bipEdgesIn R Finset.univ := by
    unfold bipEdgesIn; congr 1; ext p; simp
  have htarget_le : target ≤ eFixed + bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v + w3 v) := by
    change (4 * m - 1) * (4 * m - 2) ≤ 3 * (eFixed + (Finset.univ.filter fun p : Fin aR × Fin yR =>
      R.Adj (Sum.inl p.1) (Sum.inr p.2)).card + ∑ v, (w1 v + w2 v + w3 v)) at hge
    rw [hbip_eq] at hge; omega
  have heR_le : bipEdgesIn R Finset.univ ≤ E_R := bipEdgesIn_le_rect R Finset.univ
  have hkn_bd := kneserWinCapR3_bound (m := m) (by omega) hd1 hd2 hd3 w1 w2 w3 hw hkn
  change ∑ v, (w1 v + w2 v + w3 v) ≤ (∑ v, min kn.1 (w1 v + w2 v + w3 v)) + kn.2 at hkn_bd
  unfold verifyR3Box at hver
  match wit with
  | none =>
    simp only [Option.elim_none, Bool.or_eq_true, decide_eq_true_eq] at hver
    rcases hver with h1 | h2
    · change eFixed + E_R + nR * (W1 + W2 + W3) < target at h1
      have hsum : ∑ v, (w1 v + w2 v + w3 v) ≤ nR * (W1 + W2 + W3) := by
        calc ∑ v, (w1 v + w2 v + w3 v) ≤ ∑ _v : Fin aR ⊕ Fin yR, (W1 + W2 + W3) :=
              Finset.sum_le_sum fun v _ => by have := hw v; omega
          _ = nR * (W1 + W2 + W3) := by simp [nR]
      omega
    · change eFixed + kn.2 + E_R + nR * kn.1 < target at h2
      have hsum : ∑ v, min kn.1 (w1 v + w2 v + w3 v) ≤ nR * kn.1 := by
        calc ∑ v, min kn.1 (w1 v + w2 v + w3 v) ≤ ∑ _v : Fin aR ⊕ Fin yR, kn.1 :=
              Finset.sum_le_sum fun v _ => min_le_left _ _
          _ = nR * kn.1 := by simp [nR]
      omega
  | some (useKn, lam) =>
    set Wcap := if useKn then kn.1 else W1 + W2 + W3
    set eF := if useKn then eFixed + kn.2 else eFixed
    set rhs := lam * (target - eF) - (lam - 1000) * E_R
    set c1 := if 1 < rhs then (rhs - 1) / nR else 0
    set c2 := if lam * Wcap + 1 < rhs then (rhs - lam * Wcap - 1) / (nR - 1) else 0
    set C := max c1 c2
    change (if lam < 1000 ∨ target ≤ eF ∨ aR = 0 ∨ yR = 0 then false
      else decide (0 < C) && runR3Aux m d1 d2 d3 aR yR lam 20 C Wcap W1 W2 W3) = true at hver
    have hcond : ¬ (lam < 1000 ∨ target ≤ eF ∨ aR = 0 ∨ yR = 0) := by
      intro hc; rw [if_pos hc] at hver; cases hver
    rw [if_neg hcond] at hver
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hver
    obtain ⟨hC_pos, hrun⟩ := hver
    have hlam : 1000 ≤ lam := by omega
    have haR_pos : 1 ≤ aR := by omega
    have hyR_pos : 1 ≤ yR := by omega
    let w_cap : Fin aR ⊕ Fin yR → ℕ := fun v => min Wcap (w1 v + w2 v + w3 v)
    have hsum_wcap : target ≤ eF + bipEdgesIn R Finset.univ + ∑ v, w_cap v := by
      cases hkn_b : useKn
      · have hW : Wcap = W1 + W2 + W3 := by simp [Wcap, hkn_b]
        have heF : eF = eFixed := by simp [eF, hkn_b]
        have heq : ∀ v, w_cap v = w1 v + w2 v + w3 v := fun v => by
          dsimp only [w_cap]; rw [hW]; exact min_eq_right (by have := hw v; omega)
        simp_rw [heq]; rw [heF]; exact htarget_le
      · have hW : Wcap = kn.1 := by simp [Wcap, hkn_b]
        have heF : eF = eFixed + kn.2 := by simp [eF, hkn_b]
        have heq : (∑ v : Fin aR ⊕ Fin yR, w_cap v) = ∑ v : Fin aR ⊕ Fin yR, min kn.1 (w1 v + w2 v + w3 v) :=
          Finset.sum_congr rfl fun v _ => by dsimp only [w_cap]; rw [hW]
        rw [heq, heF]
        calc target ≤ eFixed + bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v + w3 v) := htarget_le
          _ ≤ eFixed + bipEdgesIn R Finset.univ + ((∑ v, min kn.1 (w1 v + w2 v + w3 v)) + kn.2) :=
                Nat.add_le_add_left hkn_bd _
          _ = eFixed + kn.2 + bipEdgesIn R Finset.univ + ∑ v, min kn.1 (w1 v + w2 v + w3 v) := by omega
    have hrhs_le : rhs ≤ 1000 * bipEdgesIn R Finset.univ + lam * ∑ v, w_cap v := by
      have h1 : lam * (target - eF) ≤ lam * bipEdgesIn R Finset.univ + lam * ∑ v, w_cap v := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left lam (by omega)
      have h2 : lam * bipEdgesIn R Finset.univ ≤ 1000 * bipEdgesIn R Finset.univ + (lam - 1000) * E_R := by
        have h3 : (lam - 1000) * bipEdgesIn R Finset.univ ≤ (lam - 1000) * E_R := Nat.mul_le_mul_left _ heR_le
        have h4 : 1000 * bipEdgesIn R Finset.univ + (lam - 1000) * bipEdgesIn R Finset.univ =
            lam * bipEdgesIn R Finset.univ := by rw [← Nat.add_mul, Nat.add_sub_of_le hlam]
        omega
      omega
    have hC_gt : lam * Wcap + 1000 < C := runR3Aux_C_gt hrun
    have hsum_u : ∑ v : Fin aR ⊕ Fin yR, (C - lam * w_cap v) = C * nR - lam * ∑ v, w_cap v := by
      have hle : ∀ v, lam * w_cap v ≤ C := fun v => by
        have h1 : w_cap v ≤ Wcap := min_le_left Wcap (w1 v + w2 v + w3 v)
        have h2 := Nat.mul_le_mul_left lam h1
        omega
      have hadd : (∑ v, (C - lam * w_cap v)) + ∑ v, (lam * w_cap v) = ∑ _v : Fin aR ⊕ Fin yR, C := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (hle v)
      have hcard : (Finset.univ : Finset (Fin aR ⊕ Fin yR)).card = nR := by
        rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      rw [Finset.sum_const, hcard, smul_eq_mul, Nat.mul_comm, ← Finset.mul_sum] at hadd
      omega
    have hmax_ge : C - lam * Wcap ≤ ((Finset.univ : Finset (Fin aR ⊕ Fin yR)).image (fun v => C - lam * w_cap v)).max.getD 0 := by
      let v0 : Fin aR ⊕ Fin yR := Sum.inl ⟨0, by omega⟩
      have hmem : C - lam * w_cap v0 ∈ (Finset.univ : Finset (Fin aR ⊕ Fin yR)).image (fun v => C - lam * w_cap v) :=
        mem_image.mpr ⟨v0, mem_univ _, rfl⟩
      have hle := Finset.le_max hmem
      cases hm_eq : ((Finset.univ : Finset (Fin aR ⊕ Fin yR)).image (fun v => C - lam * w_cap v)).max with
      | bot => rw [hm_eq] at hle; cases hle
      | coe x =>
        rw [hm_eq] at hle
        change C - lam * Wcap ≤ x
        have hx : C - lam * w_cap v0 ≤ x := WithBot.coe_le_coe.mp hle
        have h1 : w_cap v0 ≤ Wcap := min_le_left Wcap (w1 v0 + w2 v0 + w3 v0)
        have h2 := Nat.mul_le_mul_left lam h1
        omega
    have hphi : phi1 (Finset.univ : Finset (Fin aR ⊕ Fin yR)) (fun v => C - lam * w_cap v) <
        1000 * bipEdgesIn R Finset.univ := by
      have hlam_sum_le : lam * ∑ v : Fin aR ⊕ Fin yR, w_cap v ≤ nR * (lam * Wcap) := by
        have h1 : ∑ v : Fin aR ⊕ Fin yR, w_cap v ≤ nR * Wcap := by
          calc ∑ v : Fin aR ⊕ Fin yR, w_cap v ≤ ∑ _v : Fin aR ⊕ Fin yR, Wcap :=
                Finset.sum_le_sum fun v _ => min_le_left _ _
            _ = nR * Wcap := by simp [nR]
        calc lam * ∑ v : Fin aR ⊕ Fin yR, w_cap v ≤ lam * (nR * Wcap) := Nat.mul_le_mul_left lam h1
          _ = nR * (lam * Wcap) := by ring
      have hlam_sum_lt1 : lam * ∑ v : Fin aR ⊕ Fin yR, w_cap v < C * nR := by
        have hlt : nR * (lam * Wcap) < nR * C := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        rw [Nat.mul_comm nR C] at hlt; omega
      have hlam_sum_lt2 : lam * ∑ v : Fin aR ⊕ Fin yR, w_cap v < C * (nR - 1) + lam * Wcap := by
        have hsplit : (nR - 1) * (lam * Wcap) + lam * Wcap = nR * (lam * Wcap) := by
          rw [Nat.sub_mul, one_mul]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))
        have hlt : (nR - 1) * (lam * Wcap) < (nR - 1) * C := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        rw [Nat.mul_comm (nR - 1) C] at hlt; omega
      unfold phi1
      rw [hsum_u]
      by_cases hc : c2 ≤ c1
      · have hC_eq : C = c1 := max_eq_left hc
        have h1lt : 1 < rhs := by by_contra h; simp [c1, h] at hC_eq; omega
        have hc1_mul : C * nR < rhs := by
          have hdiv : c1 * nR ≤ rhs - 1 := by simp only [c1, h1lt, ↓reduceIte]; exact Nat.div_mul_le_self _ _
          rw [hC_eq]; omega
        omega
      · have hC_eq : C = c2 := max_eq_right (le_of_not_ge hc)
        have h2lt : lam * Wcap + 1 < rhs := by by_contra h; simp [c2, h] at hC_eq; omega
        have hc2_mul : C * (nR - 1) + lam * Wcap < rhs := by
          have hdiv : c2 * (nR - 1) ≤ rhs - lam * Wcap - 1 := by
            simp only [c2, h2lt, ↓reduceIte]; exact Nat.div_mul_le_self _ _
          rw [hC_eq]; omega
        have hCmul : C * (nR - 1) + C = C * nR := by
          rw [Nat.mul_sub, mul_one]; exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right C (by omega : 0 < nR))
        have hC_geW : lam * Wcap ≤ C := by omega
        have hsub_C : C * nR - (C - lam * Wcap) = C * (nR - 1) + lam * Wcap := by omega
        omega
    exact runR3Aux_sound hFE hGHLM (by omega) haR_pos hyR_pos (by omega) 20
      aR yR C Wcap W1 W2 W3 (le_refl aR) (le_refl yR) hW1 hW2 hW3
      R hRb w1 w2 w3 w_cap hw (fun v => ⟨min_le_left _ _, min_le_right _ _⟩) htrade hphi hrun

theorem main : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro m eCB e12B hm hFE hGHLM hECle hR3 hW3
  obtain ⟨d1, d2, d3, hd1, hd1_7, hd12, hd23, hd_sum,
    W1, W2, W3, hW1, hW2, hW3_le, hW12, hW23,
    R, w1, w2, w3, hRb, _hno2m, hw, hge, htrade, hkn⟩ := hR3
  have hd2 : 1 ≤ d2 := by omega
  have hd3 : 1 ≤ d3 := by omega
  rcases hW3 d1 d2 d3 hd1 hd1_7 hd12 hd23 hd_sum with ⟨wit, hver⟩ | hfine
  · -- Coarse witness: lift `eCB ≤ eCSharp`, `e12EdgeBound ≤ e12B`, `W_i ≤ dCSharp m d_i`!
    have he1 : eCB m d1 W1 ≤ eCSharp m d1 := hECle d1 W1 hd1 (by omega) hW1
    have he2 : eCB m d2 W2 ≤ eCSharp m d2 := hECle d2 W2 hd2 (by omega) hW2
    have he3 : eCB m d3 W3 ≤ eCSharp m d3 := hECle d3 W3 hd3 (by omega) hW3_le
    have h12_le : ∀ a b wa wb, e12EdgeBound e12B m a b wa wb ≤ e12B m a b := fun a b wa wb => by
      unfold e12EdgeBound; split_ifs
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact min_le_left _ _
    have h12 := h12_le d1 d2 W1 W2
    have h13 := h12_le d1 d3 W1 W3
    have h23 := h12_le d2 d3 W2 W3
    have heFixed_le :
        eCB m d1 W1 + eCB m d2 W2 + eCB m d3 W3 +
          e12EdgeBound e12B m d1 d2 W1 W2 + e12EdgeBound e12B m d1 d3 W1 W3 + e12EdgeBound e12B m d2 d3 W2 W3 ≤
        eCSharp m d1 + eCSharp m d2 + eCSharp m d3 + e12B m d1 d2 + e12B m d1 d3 + e12B m d2 d3 := by omega
    have hge' : (4 * m - 1) * (4 * m - 2) ≤ 3 * (
        (eCSharp m d1 + eCSharp m d2 + eCSharp m d3 + e12B m d1 d2 + e12B m d1 d3 + e12B m d2 d3) +
        (Finset.univ.filter fun p : Fin (m - 1 - d1 - d2 - d3) × Fin (m - 2 - d1 - d2 - d3) =>
          R.Adj (Sum.inl p.1) (Sum.inr p.2)).card + ∑ v, (w1 v + w2 v + w3 v)) :=
      hge.trans (Nat.mul_le_mul_left 3 (Nat.add_le_add_right (Nat.add_le_add_right heFixed_le _) _))
    exact verifyR3Box_sound hm hd1 hd2 hd3 hd_sum (le_refl _) (le_refl _) (le_refl _)
      hFE hGHLM R hRb w1 w2 w3
      (fun v => ⟨(hw v).1.trans hW1, (hw v).2.1.trans hW2, (hw v).2.2.trans hW3_le⟩)
      hge' htrade hkn hver
  · obtain ⟨wit, hver⟩ := hfine W1 W2 W3 hW1 hW2 hW3_le hW12 hW23
    exact verifyR3Box_sound hm hd1 hd2 hd3 hd_sum hW1 hW2 hW3_le
      hFE hGHLM R hRb w1 w2 w3 hw hge htrade hkn hver

end H3AbsR3

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 :=
  H3AbsR3.main
