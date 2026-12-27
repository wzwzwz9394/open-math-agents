import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1

/-!
Proof of `Erdos556.erdos_556.R1.H3.R1.H1.R1.H4.R1.H4.R1.H4.R1.H3.R1.H3.R1.H1` (`SetupEngines`):
parametric `r = 1, 2, 3` maximal disjoint shortest mid-cycle extraction and abstract residual setup
for `10 <= m`.
-/

namespace Erdos556EvenH3R1H3R1H1

open SimpleGraph Finset
open Sum (inl inr)
open Classical (choose choose_spec)
open scoped Classical

private abbrev SG := SimpleGraph
private abbrev cG := cycleGraph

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

/- Auxiliary Computable Functions for `H1` and `H2` -/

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

/- Engine Specifications `H1` and `H2` -/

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

/- Auxiliary Computable Functions for `H3.R1.H3.R1` -/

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

/- Abstract Residual Specifications (`R1Data`, `R2Data`, `R3Data`) -/

def isDfreeMask (L d mask : ℕ) : Bool :=
  (List.range L).all fun x =>
    if (mask >>> x) &&& 1 == 1 then
      (List.range d).all fun j =>
        let t := j + 2
        ((mask >>> ((x + t) % L)) &&& 1 == 0)
    else true

def popcntL (L mask : ℕ) : ℕ :=
  (List.range L).foldl (fun acc x => acc + ((mask >>> x) &&& 1)) 0

def exactMaxT (L d : ℕ) (forb : ℕ → Bool) (wS : ℕ) : ℕ :=
  let allDfree := (List.range (1 <<< L)).filter (fun m => isDfreeMask L d m)
  let sMasks := allDfree.filter fun m =>
    popcntL L m == wS && (wS == 0 || (m &&& 1 == 1))
  sMasks.foldl (fun best sm =>
    let allowedT := (List.range L).foldl (fun acc t =>
      let ok := (List.range L).all fun s =>
        if (sm >>> s) &&& 1 == 1 then !forb ((s + L - t) % L) else true
      if ok then acc ||| (1 <<< t) else acc) 0
    let bestT := allDfree.foldl (fun b tm =>
      if (tm &&& allowedT) == tm then max b (popcntL L tm) else b) 0
    max best bestT) 0

def diffFullWinMask (L maxA sm tm : ℕ) : ℕ :=
  (List.range maxA).foldl (fun acc r =>
    if r < L then
      let hit := (List.range L).any fun s =>
        ((sm >>> s) &&& 1 == 1) &&
        (((tm >>> ((s + L - r) % L)) &&& 1 == 1) || ((tm >>> ((s + r) % L)) &&& 1 == 1))
      if hit then acc ||| (1 <<< r) else acc
    else acc) 0

def exactKneserFullForb (m d1 d2 p1 q1 p2 q2 : ℕ) : Bool :=
  if p1 = 0 ∨ q1 = 0 ∨ p2 = 0 ∨ q2 = 0 then false
  else
    let L1 := m + d1
    let L2 := m + d2
    let maxA := m + d1 - 1
    let df1 := (List.range (1 <<< L1)).filter (fun mk => isDfreeMask L1 d1 mk)
    let df2 := (List.range (1 <<< L2)).filter (fun mk => isDfreeMask L2 d2 mk)
    let s1s := df1.filter fun mk => popcntL L1 mk == p1 && (mk &&& 1 == 1)
    let t1s := df1.filter fun mk => popcntL L1 mk == q1
    let s2s := df2.filter fun mk => popcntL L2 mk == p2 && (mk &&& 1 == 1)
    let t2s := df2.filter fun mk => popcntL L2 mk == q2
    let w1s := (s1s.flatMap fun sm => t1s.map fun tm => diffFullWinMask L1 maxA sm tm).eraseDups
    let w2s := (s2s.flatMap fun sm => t2s.map fun tm => diffFullWinMask L2 maxA sm tm).eraseDups
    w1s.all fun m1 =>
      w2s.all fun m2 =>
        (List.range d1).any fun dh =>
          let h := m + dh
          (List.range (h - 1)).any fun r1 =>
            let r2 := h - r1 - 2
            (((m1 >>> r1) &&& 1) == 1) && (((m2 >>> r2) &&& 1) == 1)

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
      (d = 1 → 5 * (w x + w y) ≤ 4 * (m + d)) ∧ (d = 2 → 3 * (w x + w y) ≤ 2 * (m + d))) ∧
    (∀ x y, x ≠ y → x.isLeft = y.isLeft →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (m + d - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w y ≤ exactMaxT (m + d) d forb (w x)) ∧
    (∀ x y, x.isLeft → y.isRight →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (m + d - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w y ≤ exactMaxT (m + d) d forb (w x) ∧
        w x ≤ exactMaxT (m + d) d (fun r => forb ((m + d - r) % (m + d))) (w y))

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
      kappaWin m d1 (w1 x) (w1 y) + kappaWin m d2 (w2 x) (w2 y) ≤ m - 3) ∧
    (∀ x y, x ≠ y → x.isLeft = y.isLeft →
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d1 → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d1 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (m + d1 - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w1 y ≤ exactMaxT (m + d1) d1 forb (w1 x)) ∧
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d2 → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d2 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (m + d2 - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w2 y ≤ exactMaxT (m + d2) d2 forb (w2 x))) ∧
    (∀ x y, x.isLeft → y.isRight →
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d1 → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d1 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (m + d1 - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w1 y ≤ exactMaxT (m + d1) d1 forb (w1 x) ∧
        w1 x ≤ exactMaxT (m + d1) d1 (fun r => forb ((m + d1 - r) % (m + d1))) (w1 y)) ∧
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d2 → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d2 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (m + d2 - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w2 y ≤ exactMaxT (m + d2) d2 forb (w2 x) ∧
        w2 x ≤ exactMaxT (m + d2) d2 (fun r => forb ((m + d2 - r) % (m + d2))) (w2 y))) ∧
    (∀ x y, x ≠ y → x.isLeft = y.isLeft →
      exactKneserFullForb m d1 d2 (w1 x) (w1 y) (w2 x) (w2 y) = false) ∧
    (m = 11 → d1 = 1 → d2 = 1 →
      ∃ eC1 eC2 : ℕ, eC1 ≤ eCB 11 1 W1 ∧ eC2 ≤ eCB 11 1 W2 ∧
        (4 * 11 - 1) * (4 * 11 - 2) ≤ 3 * (eC1 + eC2 + e12EdgeBound e12B 11 1 1 W1 W2 +
          (Finset.univ.filter fun p : Fin (2 * m - 1 - d1 - d2) × Fin (2 * m - 2 - d1 - d2) =>
            R.Adj (Sum.inl p.1) (Sum.inr p.2)).card + ∑ v, (w1 v + w2 v)) ∧
        ((∃ x y, x ≠ y ∧ x.isLeft = y.isLeft ∧ 4 ≤ w1 x ∧ 4 ≤ w1 y ∧
          (∃ P0 : R.Walk x y, P0.IsPath ∧ P0.length = 2) ∧
          (∃ l0 : ℕ, 1 ≤ l0 ∧ l0 ≤ 7 ∧ ∀ j : ℕ, j < 3 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j))) → eC1 ≤ 28) ∧
        ((∃ x y, x ≠ y ∧ x.isLeft = y.isLeft ∧ 4 ≤ w2 x ∧ 4 ≤ w2 y ∧
          (∃ P0 : R.Walk x y, P0.IsPath ∧ P0.length = 2) ∧
          (∃ l0 : ℕ, 1 ≤ l0 ∧ l0 ≤ 7 ∧ ∀ j : ℕ, j < 3 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j))) → eC2 ≤ 28))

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


lemma alphaIv_zero (d : ℕ) : alphaIv 0 d = 0 := by
  simp [alphaIv]

lemma alphaIv_mono {u v : ℕ} (d : ℕ) (h : u ≤ v) : alphaIv u d ≤ alphaIv v d := by
  unfold alphaIv
  have hq : u / (d + 3) ≤ v / (d + 3) := Nat.div_le_div_right h
  have hu := Nat.div_add_mod u (d + 3)
  have hv := Nat.div_add_mod v (d + 3)
  rcases Nat.lt_or_ge (u / (d + 3)) (v / (d + 3)) with hlt | hge
  · omega
  · have heq : u / (d + 3) = v / (d + 3) := le_antisymm hq hge
    rw [heq] at hu ⊢
    omega

lemma alphaIv_eq (d Q t : ℕ) (ht : t < d + 3) :
    alphaIv ((d + 3) * Q + t) d = 2 * Q + min 2 t := by
  unfold alphaIv
  have h1 : ((d + 3) * Q + t) / (d + 3) = Q := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, Nat.add_zero]
  have h2 : ((d + 3) * Q + t) % (d + 3) = t := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  rw [h1, h2]

lemma alphaIv_ge (d Q t u : ℕ) (ht : t < d + 3) (hu : (d + 3) * Q + t ≤ u) :
    2 * Q + min 2 t ≤ alphaIv u d := by
  rw [← alphaIv_eq d Q t ht]
  exact alphaIv_mono d hu

lemma alphaIv_key (a d : ℕ) : (d + 3) * alphaIv a d ≤ 2 * a + 2 * (d + 1) := by
  unfold alphaIv
  have ha := Nat.div_add_mod a (d + 3)
  have hr := Nat.mod_lt a (show 0 < d + 3 by omega)
  set q := a / (d + 3)
  set r := a % (d + 3)
  have e : (d + 3) * (2 * q + min 2 r) = 2 * ((d + 3) * q) + (d + 3) * min 2 r := by ring
  rw [e]
  rcases Nat.lt_or_ge r 2 with h | h
  · interval_cases r
    · simp
      omega
    · simp
      omega
  · have hm : min 2 r = 2 := by omega
    rw [hm]
    omega

lemma alphaIv_super (x y d : ℕ) : alphaIv x d + alphaIv y d ≤ alphaIv (x + y + d + 1) d := by
  have hx := Nat.div_add_mod x (d + 3)
  have hy := Nat.div_add_mod y (d + 3)
  have hrx := Nat.mod_lt x (show 0 < d + 3 by omega)
  have hry := Nat.mod_lt y (show 0 < d + 3 by omega)
  have ex : alphaIv x d = 2 * (x / (d + 3)) + min 2 (x % (d + 3)) := rfl
  have ey : alphaIv y d = 2 * (y / (d + 3)) + min 2 (y % (d + 3)) := rfl
  rw [ex, ey]
  set q1 := x / (d + 3)
  set q2 := y / (d + 3)
  set r1 := x % (d + 3)
  set r2 := y % (d + 3)
  have e1 : (d + 3) * (q1 + q2) = (d + 3) * q1 + (d + 3) * q2 := by ring
  have e2 : (d + 3) * (q1 + q2 + 1) = (d + 3) * q1 + (d + 3) * q2 + (d + 3) := by ring
  have e3 : (d + 3) * (q1 + q2 + 2) = (d + 3) * q1 + (d + 3) * q2 + 2 * (d + 3) := by ring
  rcases Nat.lt_or_ge (r1 + r2) 2 with h | h
  · have := alphaIv_ge d (q1 + q2) (d + 1) (x + y + d + 1) (by omega) (by omega)
    omega
  · rcases Nat.lt_or_ge (r1 + r2 - 2) (d + 3) with h' | h'
    · have := alphaIv_ge d (q1 + q2 + 1) (r1 + r2 - 2) (x + y + d + 1) h' (by omega)
      omega
    · have := alphaIv_ge d (q1 + q2 + 2) 0 (x + y + d + 1) (by omega) (by omega)
      omega

/-- count of gaps equal to one -/
def cnt1 (l : List ℕ) : ℕ := (l.map fun g => if g = 1 then 1 else 0).sum

/-- count of gaps not equal to one -/
def cnt2 (l : List ℕ) : ℕ := (l.map fun g => if g = 1 then 0 else 1).sum

/-- the alpha sum -/
def asum (d k : ℕ) (l : List ℕ) : ℕ := (l.map fun g => alphaIv (g - k) d).sum

lemma cnt_cons (g : ℕ) (l : List ℕ) :
    cnt1 (g :: l) = (if g = 1 then 1 else 0) + cnt1 l ∧
    cnt2 (g :: l) = (if g = 1 then 0 else 1) + cnt2 l := by
  simp [cnt1, cnt2]

lemma asum_cons (d k g : ℕ) (l : List ℕ) :
    asum d k (g :: l) = alphaIv (g - k) d + asum d k l := by
  simp [asum]

lemma asum_nil (d k : ℕ) : asum d k [] = 0 := by simp [asum]

lemma F1 : ∀ l : List ℕ, cnt1 l + cnt2 l = l.length
  | [] => by simp [cnt1, cnt2]
  | g :: l => by
    have ih := F1 l
    obtain ⟨h1, h2⟩ := cnt_cons g l
    rw [h1, h2, List.length_cons]
    split_ifs <;> omega

lemma F2 (d : ℕ) : ∀ l : List ℕ, (∀ g ∈ l, g = 1 ∨ d + 2 ≤ g) →
    cnt1 l + cnt2 l * (d + 2) ≤ l.sum
  | [], _ => by simp [cnt1, cnt2]
  | g :: l, h => by
    have ih := F2 d l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hg := h g (List.mem_cons_self)
    obtain ⟨h1, h2⟩ := cnt_cons g l
    rw [h1, h2, List.sum_cons]
    have e : (1 + cnt2 l) * (d + 2) = cnt2 l * (d + 2) + (d + 2) := by ring
    have e3 : (0 + cnt2 l) = cnt2 l := by ring
    split_ifs with hg1
    · rw [e3]
      omega
    · rw [e]
      omega

lemma F3 (d k : ℕ) (hk1 : d + 2 ≤ k) (hk2 : k ≤ 2 * d + 2) :
    ∀ l : List ℕ, (∀ g ∈ l, g = 1 ∨ d + 2 ≤ g) →
    (d + 3) * asum d k l + 2 * (cnt2 l * (k - d - 2)) + 2 * l.length ≤ 2 * l.sum
  | [], _ => by simp [cnt2, asum]
  | g :: l, h => by
    have ih := F3 d k hk1 hk2 l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hg := h g (List.mem_cons_self)
    obtain ⟨_, h2⟩ := cnt_cons g l
    rw [h2, asum_cons, List.sum_cons, List.length_cons]
    have e1 : (d + 3) * (alphaIv (g - k) d + asum d k l)
        = (d + 3) * alphaIv (g - k) d + (d + 3) * asum d k l := by ring
    have e2 : (1 + cnt2 l) * (k - d - 2) = (k - d - 2) + cnt2 l * (k - d - 2) := by ring
    have e3 : (0 + cnt2 l) = cnt2 l := by ring
    rw [e1]
    split_ifs with hg1
    · subst hg1
      have : 1 - k = 0 := by omega
      rw [this, alphaIv_zero, e3]
      omega
    · rw [e2]
      rcases Nat.lt_or_ge k g with hgk | hgk
      · have key := alphaIv_key (g - k) d
        omega
      · have : g - k = 0 := by omega
        rw [this, alphaIv_zero]
        omega

lemma F4 (d k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ d + 1) :
    ∀ l : List ℕ, (∀ g ∈ l, g = 1 ∨ d + 2 ≤ g) →
    (d + 3) * asum d k l + 2 * l.length ≤ 2 * l.sum + 2 * (cnt2 l * (d + 2 - k))
  | [], _ => by simp [cnt2, asum]
  | g :: l, h => by
    have ih := F4 d k hk1 hk l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hg := h g (List.mem_cons_self)
    obtain ⟨_, h2⟩ := cnt_cons g l
    rw [h2, asum_cons, List.sum_cons, List.length_cons]
    have e1 : (d + 3) * (alphaIv (g - k) d + asum d k l)
        = (d + 3) * alphaIv (g - k) d + (d + 3) * asum d k l := by ring
    have e2 : (1 + cnt2 l) * (d + 2 - k) = (d + 2 - k) + cnt2 l * (d + 2 - k) := by ring
    have e3 : (0 + cnt2 l) = cnt2 l := by ring
    rw [e1]
    split_ifs with hg1
    · subst hg1
      have : 1 - k = 0 := by omega
      rw [this, alphaIv_zero, e3]
      omega
    · rw [e2]
      have key := alphaIv_key (g - k) d
      omega

lemma F5 (d k : ℕ) (hk : 2 * d + 3 ≤ k) :
    ∀ l : List ℕ, (∀ g ∈ l, g = 1 ∨ d + 2 ≤ g) →
    asum d k l ≤ alphaIv (l.sum + (d + 2) - cnt1 l - cnt2 l * (d + 2) - k) d
  | [], _ => by simp [asum]
  | g :: l, h => by
    have ih := F5 d k hk l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hg := h g (List.mem_cons_self)
    have hF2 := F2 d l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨h1, h2⟩ := cnt_cons g l
    rw [h1, h2, asum_cons, List.sum_cons]
    have e : (1 + cnt2 l) * (d + 2) = cnt2 l * (d + 2) + (d + 2) := by ring
    have e3 : (0 + cnt2 l) = cnt2 l := by ring
    split_ifs with hg1
    · subst hg1
      have : 1 - k = 0 := by omega
      rw [this, alphaIv_zero, e3, Nat.zero_add]
      refine le_trans ih (alphaIv_mono d ?_)
      omega
    · rw [e]
      rcases Nat.lt_or_ge k g with hgk | hgk
      · rcases Nat.lt_or_ge k (l.sum + (d + 2) - cnt1 l - cnt2 l * (d + 2)) with hk2 | hk2
        · have hs := alphaIv_super (g - k)
            (l.sum + (d + 2) - cnt1 l - cnt2 l * (d + 2) - k) d
          have := Nat.add_le_add_left ih (alphaIv (g - k) d)
          refine le_trans this (le_trans hs (alphaIv_mono d ?_))
          omega
        · have : l.sum + (d + 2) - cnt1 l - cnt2 l * (d + 2) - k = 0 := by omega
          rw [this, alphaIv_zero] at ih
          have : asum d k l = 0 := by omega
          rw [this, Nat.add_zero]
          apply alphaIv_mono d
          omega
      · have : g - k = 0 := by omega
        rw [this, alphaIv_zero, Nat.zero_add]
        refine le_trans ih (alphaIv_mono d ?_)
        omega

lemma succ_mod_inj {n i j : ℕ} (hi : i < n) (hj : j < n) (h : (i + 1) % n = (j + 1) % n) :
    i = j := by
  have key : ∀ m, m < n → (m + 1) % n = if m + 1 = n then 0 else m + 1 := by
    intro m hm
    split_ifs with h'
    · rw [h', Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [key i hi, key j hj] at h
  split_ifs at h <;> omega

lemma count_le (gaps : List ℕ) (hlen : 1 ≤ gaps.length)
    (hnoadj : ∀ i : Fin gaps.length, gaps[i.val] = 1 →
      gaps[(i.val + 1) % gaps.length]'(Nat.mod_lt _ (by omega)) ≠ 1) :
    cnt1 gaps ≤ cnt2 gaps := by
  unfold cnt1 cnt2
  rw [← Fin.sum_univ_fun_getElem, ← Fin.sum_univ_fun_getElem]
  have e2 : ∀ i : Fin gaps.length, (if gaps[i.val] = 1 then 0 else 1)
      = (if ¬ gaps[i.val] = 1 then 1 else 0) := by
    intro i
    split_ifs <;> simp_all
  simp only [e2]
  rw [← Finset.card_filter, ← Finset.card_filter]
  apply Finset.card_le_card_of_injOn
    (fun i : Fin gaps.length => (⟨(i.val + 1) % gaps.length, Nat.mod_lt _ (by omega)⟩ :
      Fin gaps.length))
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
    exact hnoadj i hi
  · intro i _ j _ hij
    simp only [Fin.mk.injEq] at hij
    exact Fin.ext (succ_mod_inj i.isLt j.isLt hij)

theorem gap_sum_le_counts (L d k : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) (gaps : List ℕ)
    (hlen : 1 ≤ gaps.length) (hsum : gaps.sum = L) (hval : ∀ g ∈ gaps, g = 1 ∨ d + 2 ≤ g)
    (hcnt : cnt1 gaps ≤ cnt2 gaps) :
    asum d k gaps ≤ gapBound L d k gaps.length := by
  have hF1 := F1 gaps
  have hF2 := F2 d gaps hval
  rw [hsum] at hF2
  simp only [gapBound]
  set s1 := gaps.length with hs1
  set n2 := (s1 + 1) / 2 with hn2
  set m1 := cnt1 gaps with hm1
  set m2 := cnt2 gaps with hm2
  have hn2m2 : n2 ≤ m2 := by omega
  have hn2pos : 1 ≤ n2 := by omega
  obtain ⟨t, ht⟩ : ∃ t, m2 = n2 + t := ⟨m2 - n2, by omega⟩
  have em2 : m2 * (d + 2) = n2 * (d + 2) + t * (d + 2) := by rw [ht]; ring
  have et : t ≤ t * (d + 2) := Nat.le_mul_of_pos_right t (by omega)
  have en2 : (n2 - 1) * (d + 2) + (d + 2) = n2 * (d + 2) := by
    rw [← Nat.succ_mul]; congr 1; omega
  split_ifs with hA hB hC
  · exfalso
    omega
  · -- d + 2 ≤ k ≤ 2d+2
    apply le_max_of_le_right
    rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
    have h3 := F3 d k hC hB.1 gaps hval
    rw [hsum, ← hm2, ← hs1] at h3
    have hle : n2 * (k - d - 2) ≤ m2 * (k - d - 2) := Nat.mul_le_mul_right _ hn2m2
    rw [Nat.mul_assoc]
    omega
  · -- k < d + 2
    apply le_max_of_le_right
    rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
    have h4 := F4 d k hk (by omega) gaps hval
    rw [hsum, ← hm2, ← hs1] at h4
    have hM : m2 ≤ min s1 ((L - s1) / (d + 1)) := by
      apply le_min
      · omega
      · rw [Nat.le_div_iff_mul_le (by omega)]
        have : m2 * (d + 2) = m2 * (d + 1) + m2 := by ring
        omega
    have hle : m2 * (d + 2 - k) ≤ min s1 ((L - s1) / (d + 1)) * (d + 2 - k) :=
      Nat.mul_le_mul_right _ hM
    rw [Nat.mul_assoc]
    omega
  · -- b1 case
    rcases Nat.lt_or_ge s1 2 with hs | hs
    · have hs1' : gaps.length = 1 := by omega
      obtain ⟨g, rfl⟩ := List.length_eq_one_iff.mp hs1'
      have hn21 : n2 = 1 := by omega
      have hs11 : s1 = 1 := by omega
      rw [hn21, hs11]
      simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hsum
      rw [asum_cons, asum_nil, hsum]
      simp
    · have hk3 : 2 * d + 3 ≤ k := by omega
      have h5 := F5 d k hk3 gaps hval
      rw [hsum, ← hm1, ← hm2] at h5
      refine le_trans h5 (alphaIv_mono d ?_)
      omega

theorem gap_sum_le (L d k : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) (gaps : List ℕ) (hlen : 1 ≤ gaps.length)
    (hsum : gaps.sum = L) (hval : ∀ g ∈ gaps, g = 1 ∨ d + 2 ≤ g)
    (hnoadj : ∀ i : Fin gaps.length, gaps[i.val] = 1 →
      gaps[(i.val + 1) % gaps.length]'(Nat.mod_lt _ (by omega)) ≠ 1) :
    (gaps.map fun g => alphaIv (g - k) d).sum ≤ gapBound L d k gaps.length :=
  gap_sum_le_counts L d k hd hk gaps hlen hsum hval (count_le gaps hlen hnoadj)


lemma fin_val_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 := by
  have hi := i.isLt
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : i.val + 1 = n := by omega
    rw [this, Nat.mod_self]
lemma fin_sub_one_eq_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (x y : Fin n)
    (h : (y - x).val = 1) : y = x + 1 := by
  have h1 : y - x = 1 := by
    apply Fin.ext
    rw [h, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  exact eq_add_of_sub_eq' h1
lemma cycleGraph_of_seq {V : Type*} {G : SG V} {k : ℕ} [NeZero (2 * k)] (hk : 2 ≤ k)
    (f : Fin (2 * k) → V) (hinj : Function.Injective f)
    (hstep : ∀ t : Fin (2 * k), G.Adj (f t) (f (t + 1))) :
    cG (2 * k) ⊑ G := by
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro u v huv
  rcases SimpleGraph.cycleGraph_adj'.mp huv with h | h
  · have hu : u = v + 1 := fin_sub_one_eq_add_one (by omega : 2 ≤ 2 * k) v u h
    rw [hu]; exact (hstep v).symm
  · have hv : v = u + 1 := fin_sub_one_eq_add_one (by omega : 2 ≤ 2 * k) u v h
    rw [hv]; exact hstep u
lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [← card_union_of_disjoint]
  · congr 1; ext x; simp only [mem_union, mem_filter]; tauto
  · rw [Finset.disjoint_left]; intro x h1 h2
    exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
lemma unpC {a b L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (G : SG (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hcyc : cG (2 * L) ⊑ G) :
    ∃ (x : Fin L → Fin a) (y : Fin L → Fin b),
      Function.Injective x ∧ Function.Injective y ∧
      (∀ i : Fin L, G.Adj (inl (x i)) (inr (y i))) ∧
      (∀ i : Fin L, G.Adj (inr (y i)) (inl (x (i + 1)))) := by
  letI : NeZero (2 * L) := ⟨by omega⟩
  letI : NeZero L := ⟨by omega⟩
  obtain ⟨copy⟩ := hcyc
  have hstep0 : ∀ t : Fin (2 * L), G.Adj (copy t) (copy (t + 1)) := by
    intro t
    apply copy.toHom.map_rel
    rw [SimpleGraph.cycleGraph_adj']
    right
    have : t + 1 - t = 1 := by abel
    rw [this, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * L)]
  have hshift : ∃ f : Fin (2 * L) → Fin a ⊕ Fin b,
      Function.Injective f ∧ (∀ t : Fin (2 * L), G.Adj (f t) (f (t + 1))) ∧ (f 0).isLeft := by
    by_cases h0 : (copy 0).isLeft
    · exact ⟨copy, copy.injective, hstep0, h0⟩
    · refine ⟨fun t => copy (t + 1), ?_, ?_, ?_⟩
      · intro u v huv; exact add_right_cancel (copy.injective huv)
      · intro t; exact hstep0 (t + 1)
      · have hadj := hstep0 0
        rcases hbip _ _ hadj with ⟨hl, _⟩ | ⟨_, hr⟩
        · exact (h0 hl).elim
        · simpa using hr
  obtain ⟨f, hfinj, hfstep, hf0⟩ := hshift
  have hpar : ∀ k : ℕ, (hk : k < 2 * L) →
      (k % 2 = 0 → (f ⟨k, hk⟩).isLeft) ∧ (k % 2 = 1 → (f ⟨k, hk⟩).isRight) := by
    intro k
    induction k with
    | zero => intro hk; refine ⟨fun _ => hf0, fun h => by omega⟩
    | succ k ih =>
      intro hk
      have hk' : k < 2 * L := by omega
      have hprev := ih hk'
      have hsucc : (⟨k, hk'⟩ : Fin (2 * L)) + 1 = ⟨k + 1, hk⟩ := by
        apply Fin.ext; rw [fin_val_add_one (by omega : 2 ≤ 2 * L)]; simp [hk]
      have hadj := hfstep ⟨k, hk'⟩
      rw [hsucc] at hadj
      refine ⟨fun he => ?_, fun ho => ?_⟩
      · have hr : (f ⟨k, hk'⟩).isRight := hprev.2 (by omega)
        rcases hbip _ _ hadj with ⟨hl, _⟩ | ⟨_, hl⟩
        · cases hfk : f ⟨k, hk'⟩ <;> simp [hfk] at hr hl
        · exact hl
      · have hl : (f ⟨k, hk'⟩).isLeft := hprev.1 (by omega)
        rcases hbip _ _ hadj with ⟨_, hr⟩ | ⟨hr, _⟩
        · exact hr
        · cases hfk : f ⟨k, hk'⟩ <;> simp [hfk] at hr hl
  have hx_ex : ∀ i : Fin L, ∃ a₀ : Fin a, f ⟨2 * i.val, by omega⟩ = inl a₀ := by
    intro i; have hl := (hpar (2 * i.val) (by omega)).1 (by omega)
    cases hfv : f ⟨2 * i.val, by omega⟩ with
    | inl a₀ => exact ⟨a₀, rfl⟩
    | inr b₀ => simp [hfv] at hl
  have hy_ex : ∀ i : Fin L, ∃ b₀ : Fin b, f ⟨2 * i.val + 1, by omega⟩ = inr b₀ := by
    intro i; have hr := (hpar (2 * i.val + 1) (by omega)).2 (by omega)
    cases hfv : f ⟨2 * i.val + 1, by omega⟩ with
    | inl a₀ => simp [hfv] at hr
    | inr b₀ => exact ⟨b₀, rfl⟩
  let x : Fin L → Fin a := fun i => choose (hx_ex i)
  let y : Fin L → Fin b := fun i => choose (hy_ex i)
  have hx_eq : ∀ i : Fin L, f ⟨2 * i.val, by omega⟩ = inl (x i) :=
    fun i => choose_spec (hx_ex i)
  have hy_eq : ∀ i : Fin L, f ⟨2 * i.val + 1, by omega⟩ = inr (y i) :=
    fun i => choose_spec (hy_ex i)
  refine ⟨x, y, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have h1 : f ⟨2 * i.val, by omega⟩ = f ⟨2 * j.val, by omega⟩ := by rw [hx_eq i, hx_eq j, hij]
    have h2 : 2 * i.val = 2 * j.val := congrArg Fin.val (hfinj h1)
    exact Fin.ext (by omega)
  · intro i j hij
    have h1 : f ⟨2 * i.val + 1, by omega⟩ = f ⟨2 * j.val + 1, by omega⟩ := by
      rw [hy_eq i, hy_eq j, hij]
    have h2 : 2 * i.val + 1 = 2 * j.val + 1 := congrArg Fin.val (hfinj h1)
    exact Fin.ext (by omega)
  · intro i
    have hadj := hfstep ⟨2 * i.val, by omega⟩
    have hsucc : (⟨2 * i.val, by omega⟩ : Fin (2 * L)) + 1 = ⟨2 * i.val + 1, by omega⟩ := by
      apply Fin.ext; rw [fin_val_add_one (by omega : 2 ≤ 2 * L)]
      have hlt : 2 * i.val + 1 < 2 * L := by omega
      simp [hlt]
    rw [hsucc, hx_eq i, hy_eq i] at hadj; exact hadj
  · intro i
    have hi1 : (i + 1).val < L := (i + 1).isLt
    have hadj := hfstep ⟨2 * i.val + 1, by omega⟩
    have hsucc : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * L)) + 1 =
        ⟨2 * (i + 1).val, by omega⟩ := by
      apply Fin.ext; dsimp only
      rw [fin_val_add_one (by omega : 2 ≤ 2 * L), fin_val_add_one hL]
      dsimp only; split_ifs <;> omega
    rw [hsucc, hy_eq i, hx_eq (i + 1)] at hadj; exact hadj
def pbB {a b a' b' : ℕ} (G : SG (Fin a ⊕ Fin b))
    (fL : Fin a' → Fin a) (fR : Fin b' → Fin b)
    (hfL : Function.Injective fL) (hfR : Function.Injective fR) :
    SG (Fin a' ⊕ Fin b') :=
  { Adj := fun u v => match u, v with
      | inl x, inl y => G.Adj (inl (fL x)) (inl (fL y))
      | inl x, inr y => G.Adj (inl (fL x)) (inr (fR y))
      | inr x, inl y => G.Adj (inr (fR x)) (inl (fL y))
      | inr x, inr y => G.Adj (inr (fR x)) (inr (fR y))
    symm := ⟨fun u v h => by cases u <;> cases v <;> exact h.symm⟩
    loopless := ⟨fun u h => by cases u <;> exact h.ne rfl⟩ }
lemma pbB_b {a b a' b' : ℕ} (G : SG (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (fL : Fin a' → Fin a) (fR : Fin b' → Fin b)
    (hfL : Function.Injective fL) (hfR : Function.Injective fR) :
    ∀ u v, (pbB G fL fR hfL hfR).Adj u v →
      (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
  intro u v huv; cases u <;> cases v <;> exact hbip _ _ huv
lemma pbB_c {a b a' b' : ℕ} (G : SG (Fin a ⊕ Fin b))
    (fL : Fin a' → Fin a) (fR : Fin b' → Fin b)
    (hfL : Function.Injective fL) (hfR : Function.Injective fR) :
    pbB G fL fR hfL hfR ⊑ G := by
  refine ⟨⟨⟨Sum.map fL fR, fun {u v} h => by cases u <;> cases v <;> exact h⟩, ?_⟩⟩
  intro u v huv; cases u <;> cases v <;> dsimp only [Sum.map] at huv
  · exact congrArg inl (hfL (inl.inj huv))
  · cases huv
  · cases huv
  · exact congrArg inr (hfR (inr.inj huv))
structure CObj {a b : ℕ} (B : SG (Fin a ⊕ Fin b)) (m d : ℕ) where
  x : Fin (m + d) → Fin a
  y : Fin (m + d) → Fin b
  hx : Function.Injective x
  hy : Function.Injective y
  hxy : ∀ i : Fin (m + d), B.Adj (inl (x i)) (inr (y i))
  hyx : ∀ i : Fin (m + d), B.Adj (inr (y i))
    (inl (x ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by have := i.isLt; omega)⟩))
def CObj.lSet {a b m d : ℕ} {B : SG (Fin a ⊕ Fin b)}
    (C : CObj B m d) : Finset (Fin a) := univ.image C.x
def CObj.rSet {a b m d : ℕ} {B : SG (Fin a ⊕ Fin b)}
    (C : CObj B m d) : Finset (Fin b) := univ.image C.y
lemma CObj.lSet_card {a b m d : ℕ} {B : SG (Fin a ⊕ Fin b)}
    (C : CObj B m d) : C.lSet.card = m + d := by
  rw [CObj.lSet, card_image_of_injective _ C.hx, card_fin]
lemma CObj.rSet_card {a b m d : ℕ} {B : SG (Fin a ⊕ Fin b)}
    (C : CObj B m d) : C.rSet.card = m + d := by
  rw [CObj.rSet, card_image_of_injective _ C.hy, card_fin]
def zFin {L : ℕ} [NeZero L] (z : ZMod L) : Fin L := ⟨z.val, ZMod.val_lt z⟩
lemma zFin_injective {L : ℕ} [NeZero L] : Function.Injective (@zFin L _) :=
  fun _ _ h => ZMod.val_injective L (congrArg Fin.val h)
noncomputable def attS {a b m d : ℕ} [NeZero (m + d)]
    {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d) (v : Fin a ⊕ Fin b) :
    Finset (ZMod (m + d)) :=
  match v with
  | inl u => univ.filter fun j : ZMod (m + d) => B.Adj (inl u) (inr (C.y (zFin j)))
  | inr w => univ.filter fun i : ZMod (m + d) => B.Adj (inl (C.x (zFin i))) (inr w)
def inC {a b m d : ℕ} {B : SG (Fin a ⊕ Fin b)}
    (C : CObj B m d) (v : Fin a ⊕ Fin b) : Prop :=
  match v with
  | inl u => u ∈ C.lSet
  | inr w => w ∈ C.rSet
lemma attS_forb_step {a b m d : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d)
    (v : Fin a ⊕ Fin b) (hv : ¬ inC C v)
    (hnoMid : ∀ k : ℕ, m ≤ k → k < m + d →
      ¬ (cG (2 * k) ⊑ B.induce {z | inC C z ∨ z = v})) :
    letI : NeZero (m + d) := ⟨by omega⟩
    ∀ x ∈ attS C v, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 →
      (((x.val + t) % (m + d) : ℕ) : ZMod (m + d)) ∉ attS C v := by
  letI : NeZero (m + d) := ⟨by omega⟩
  let L := m + d
  intro x hx t ht2 htd hx2
  let k := L - t + 1
  have hk_ge : m ≤ k := by omega
  have hk_lt : k < L := by omega
  have hk2 : 2 ≤ k := by omega
  let S : Set (Fin a ⊕ Fin b) := {z | inC C z ∨ z = v}
  have hmemC_x : ∀ i : Fin L, inl (C.x i) ∈ S := fun i => Or.inl (mem_image_of_mem _ (mem_univ i))
  have hmemC_y : ∀ i : Fin L, inr (C.y i) ∈ S := fun i => Or.inl (mem_image_of_mem _ (mem_univ i))
  have hmem_v : v ∈ S := Or.inr rfl
  have hneq_x : ∀ i : Fin L, inl (C.x i) ≠ v := fun i h => hv (h ▸ mem_image_of_mem _ (mem_univ i))
  have hneq_y : ∀ i : Fin L, inr (C.y i) ≠ v := fun i h => hv (h ▸ mem_image_of_mem _ (mem_univ i))
  apply hnoMid k hk_ge hk_lt
  cases v with
  | inl u =>
    have hx_adj : B.Adj (inl u) (inr (C.y (zFin x))) := (mem_filter.mp hx).2
    have hx2_adj : B.Adj (inl u) (inr (C.y ⟨(x.val + t) % L, Nat.mod_lt _ (by omega)⟩)) := by
      have h2 := (mem_filter.mp hx2).2
      convert h2 using 3
      apply Fin.ext; dsimp only [zFin]
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))]
    let f : Fin (2 * k) → S := fun idx =>
      if idx.val = 0 then ⟨inl u, hmem_v⟩
      else if idx.val % 2 = 1 then
        ⟨inr (C.y ⟨(x.val + t + idx.val / 2) % L, Nat.mod_lt _ (by omega)⟩), hmemC_y _⟩
      else
        ⟨inl (C.x ⟨(x.val + t + idx.val / 2) % L, Nat.mod_lt _ (by omega)⟩), hmemC_x _⟩
    letI : NeZero (2 * k) := ⟨by omega⟩
    refine cycleGraph_of_seq hk2 f ?_ ?_
    · intro i j hij
      have hval : (f i).val = (f j).val := congrArg Subtype.val hij
      dsimp only [f] at hval
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
      · exact Fin.ext (by omega)
      · simp only [hi0, hj0, ↓reduceIte] at hval
        split_ifs at hval with hjo
        exact absurd hval.symm (hneq_x _)
      · simp only [hi0, hj0, ↓reduceIte] at hval
        split_ifs at hval with hio
        exact absurd hval (hneq_x _)
      · simp only [hi0, hj0, ↓reduceIte] at hval
        have hi := i.isLt; have hj := j.isLt
        by_cases hio : i.val % 2 = 1 <;> by_cases hjo : j.val % 2 = 1
        · simp only [hio, hjo, ↓reduceIte] at hval
          have heq := Fin.mk.inj (C.hy (inr.inj hval))
          have h1 : i.val / 2 < L := by omega
          have h2 : j.val / 2 < L := by omega
          have hmod : (i.val / 2) % L = (j.val / 2) % L := by
            have : ((x.val + t) + i.val / 2) % L = ((x.val + t) + j.val / 2) % L := heq
            have hsub : ∀ a b c : ℕ, a < L → b < L → (c + a) % L = (c + b) % L → a = b := by
              intro a b c ha hb hab
              have hmod1 : (c % L + a) % L = (c % L + b) % L := by
                rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact hab
              have hcl := Nat.mod_lt c (by omega : 0 < L)
              have ha' : (c % L + a) % L = if c % L + a < L then c % L + a else c % L + a - L := by
                split_ifs with hlt
                · exact Nat.mod_eq_of_lt hlt
                · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
              have hb' : (c % L + b) % L = if c % L + b < L then c % L + b else c % L + b - L := by
                split_ifs with hlt
                · exact Nat.mod_eq_of_lt hlt
                · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
              rw [ha', hb'] at hmod1; split_ifs at hmod1 <;> omega
            rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
            exact hsub _ _ (x.val + t) h1 h2 this
          rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
          exact Fin.ext (by omega)
        · simp only [hio, hjo, ↓reduceIte] at hval; cases hval
        · simp only [hio, hjo, ↓reduceIte] at hval; cases hval
        · simp only [hio, hjo, ↓reduceIte] at hval
          have heq := Fin.mk.inj (C.hx (inl.inj hval))
          have h1 : i.val / 2 < L := by omega
          have h2 : j.val / 2 < L := by omega
          have hsub : ∀ a b c : ℕ, a < L → b < L → (c + a) % L = (c + b) % L → a = b := by
            intro a b c ha hb hab
            have hcl := Nat.mod_lt c (by omega : 0 < L)
            have hmod1 : (c % L + a) % L = (c % L + b) % L := by
              rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact hab
            have ha' : (c % L + a) % L = if c % L + a < L then c % L + a else c % L + a - L := by
              split_ifs with hlt
              · exact Nat.mod_eq_of_lt hlt
              · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
            have hb' : (c % L + b) % L = if c % L + b < L then c % L + b else c % L + b - L := by
              split_ifs with hlt
              · exact Nat.mod_eq_of_lt hlt
              · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
            rw [ha', hb'] at hmod1; split_ifs at hmod1 <;> omega
          have := hsub _ _ (x.val + t) h1 h2 heq
          exact Fin.ext (by omega)
    · intro i
      have hi := i.isLt
      have hsucc := fin_val_add_one (by omega : 2 ≤ 2 * k) i
      change B.Adj (f i).val (f (i + 1)).val
      dsimp only [f]
      by_cases hi0 : i.val = 0
      · have hi1 : (i + 1).val = 1 := by rw [hsucc, if_pos (by omega)]; omega
        simp only [hi0, hi1, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) % 2 = 1 by omega,
          show (1 : ℕ) / 2 = 0 by omega, Nat.add_zero]
        exact hx2_adj
      · by_cases hilast : i.val = 2 * k - 1
        · have hi1 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
          have hio : i.val % 2 = 1 := by omega
          simp only [hi0, hio, hi1, ↓reduceIte]
          have hidx : (⟨(x.val + t + i.val / 2) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin x := by
            apply Fin.ext; dsimp only [zFin]
            have hsum : x.val + t + i.val / 2 = x.val + L := by omega
            rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (ZMod.val_lt x)]
          rw [hidx]; exact hx_adj.symm
        · have hi1 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
          have hi1_ne0 : (i + 1).val ≠ 0 := by omega
          by_cases hio : i.val % 2 = 1
          · have hi1_even : (i + 1).val % 2 ≠ 1 := by omega
            simp only [hi0, hio, hi1_ne0, hi1_even, ↓reduceIte]
            let idx0 : Fin L := ⟨(x.val + t + i.val / 2) % L, Nat.mod_lt _ (by omega)⟩
            have hstep := C.hyx idx0
            convert hstep using 3
            apply Fin.ext; dsimp only [idx0]
            have hdiv : (i + 1).val / 2 = i.val / 2 + 1 := by omega
            rw [hdiv, Nat.mod_add_mod]; congr 1
          · have hi1_odd : (i + 1).val % 2 = 1 := by omega
            simp only [hi0, hio, hi1_ne0, hi1_odd, ↓reduceIte]
            have hdiv : (i + 1).val / 2 = i.val / 2 := by omega
            rw [hdiv]
            exact C.hxy ⟨(x.val + t + i.val / 2) % L, Nat.mod_lt _ (by omega)⟩
  | inr w =>
    have hx_adj : B.Adj (inl (C.x (zFin x))) (inr w) := (mem_filter.mp hx).2
    have hx2_adj : B.Adj (inl (C.x ⟨(x.val + t) % L, Nat.mod_lt _ (by omega)⟩)) (inr w) := by
      have h2 := (mem_filter.mp hx2).2
      convert h2 using 3
      apply Fin.ext; dsimp only [zFin]
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))]
    let f : Fin (2 * k) → S := fun idx =>
      if idx.val = 0 then ⟨inr w, hmem_v⟩
      else if idx.val % 2 = 1 then
        ⟨inl (C.x ⟨(x.val + t + idx.val / 2) % L, Nat.mod_lt _ (by omega)⟩), hmemC_x _⟩
      else
        ⟨inr (C.y ⟨(x.val + t + (idx.val / 2 - 1)) % L, Nat.mod_lt _ (by omega)⟩), hmemC_y _⟩
    letI : NeZero (2 * k) := ⟨by omega⟩
    refine cycleGraph_of_seq hk2 f ?_ ?_
    · intro i j hij
      have hval : (f i).val = (f j).val := congrArg Subtype.val hij
      dsimp only [f] at hval
      have hsub : ∀ a b c : ℕ, a < L → b < L → (c + a) % L = (c + b) % L → a = b := by
        intro a b c ha hb hab
        have hcl := Nat.mod_lt c (by omega : 0 < L)
        have hmod1 : (c % L + a) % L = (c % L + b) % L := by
          rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact hab
        have ha' : (c % L + a) % L = if c % L + a < L then c % L + a else c % L + a - L := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
        have hb' : (c % L + b) % L = if c % L + b < L then c % L + b else c % L + b - L := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
        rw [ha', hb'] at hmod1; split_ifs at hmod1 <;> omega
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
      · exact Fin.ext (by omega)
      · simp only [hi0, hj0, ↓reduceIte] at hval
        split_ifs at hval with hjo
        exact absurd hval.symm (hneq_y _)
      · simp only [hi0, hj0, ↓reduceIte] at hval
        split_ifs at hval with hio
        exact absurd hval (hneq_y _)
      · simp only [hi0, hj0, ↓reduceIte] at hval
        have hi := i.isLt; have hj := j.isLt
        by_cases hio : i.val % 2 = 1 <;> by_cases hjo : j.val % 2 = 1
        · simp only [hio, hjo, ↓reduceIte] at hval
          have heq := Fin.mk.inj (C.hx (inl.inj hval))
          have := hsub (i.val / 2) (j.val / 2) (x.val + t) (by omega) (by omega) heq
          exact Fin.ext (by omega)
        · simp only [hio, hjo, ↓reduceIte] at hval; cases hval
        · simp only [hio, hjo, ↓reduceIte] at hval; cases hval
        · simp only [hio, hjo, ↓reduceIte] at hval
          have heq := Fin.mk.inj (C.hy (inr.inj hval))
          have := hsub (i.val / 2 - 1) (j.val / 2 - 1) (x.val + t) (by omega) (by omega) heq
          exact Fin.ext (by omega)
    · intro i
      have hi := i.isLt
      have hsucc := fin_val_add_one (by omega : 2 ≤ 2 * k) i
      change B.Adj (f i).val (f (i + 1)).val
      dsimp only [f]
      by_cases hi0 : i.val = 0
      · have hi1 : (i + 1).val = 1 := by rw [hsucc, if_pos (by omega)]; omega
        simp only [hi0, hi1, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) % 2 = 1 by omega,
          show (1 : ℕ) / 2 = 0 by omega, Nat.add_zero]
        exact hx2_adj.symm
      · by_cases hilast : i.val = 2 * k - 1
        · have hi1 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
          have hio : i.val % 2 = 1 := by omega
          simp only [hi0, hio, hi1, ↓reduceIte]
          have hidx : (⟨(x.val + t + i.val / 2) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin x := by
            apply Fin.ext; dsimp only [zFin]
            have hsum : x.val + t + i.val / 2 = x.val + L := by omega
            rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (ZMod.val_lt x)]
          rw [hidx]; exact hx_adj
        · have hi1 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
          have hi1_ne0 : (i + 1).val ≠ 0 := by omega
          by_cases hio : i.val % 2 = 1
          · have hi1_even : (i + 1).val % 2 ≠ 1 := by omega
            simp only [hi0, hio, hi1_ne0, hi1_even, ↓reduceIte]
            have hdiv : (i + 1).val / 2 - 1 = i.val / 2 := by omega
            rw [hdiv]
            exact C.hxy ⟨(x.val + t + i.val / 2) % L, Nat.mod_lt _ (by omega)⟩
          · have hi1_odd : (i + 1).val % 2 = 1 := by omega
            simp only [hi0, hio, hi1_ne0, hi1_odd, ↓reduceIte]
            let idx0 : Fin L := ⟨(x.val + t + (i.val / 2 - 1)) % L, Nat.mod_lt _ (by omega)⟩
            have hstep := C.hyx idx0
            convert hstep using 3
            apply Fin.ext; dsimp only [idx0]
            have hdiv : (i + 1).val / 2 = (i.val / 2 - 1) + 1 := by omega
            rw [hdiv, Nat.mod_add_mod]; congr 1
lemma attS_forb2 {a b m d : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d)
    (v : Fin a ⊕ Fin b) (hv : ¬ inC C v)
    (hnoMid : ∀ k : ℕ, m ≤ k → k < m + d →
      ¬ (cG (2 * k) ⊑ B.induce {z | inC C z ∨ z = v})) :
    letI : NeZero (m + d) := ⟨by omega⟩
    ∀ x ∈ attS C v, x + (2 : ZMod (m + d)) ∉ attS C v := by
  letI : NeZero (m + d) := ⟨by omega⟩
  intro x hx hx2
  have hstep := attS_forb_step hm hd C v hv hnoMid x hx 2 (by omega) (by omega)
  have heq : (((x.val + 2) % (m + d) : ℕ) : ZMod (m + d)) = x + (2 : ZMod (m + d)) := by
    apply ZMod.val_injective (m + d)
    have h2 : (2 : ZMod (m + d)).val = 2 % (m + d) := by
      simpa using (ZMod.val_natCast (n := m + d) 2)
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_add, h2, Nat.add_mod_mod]
  exact hstep (heq.symm ▸ hx2)
lemma c2m_s {a b m d q : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (hq1 : 1 ≤ q) (hqm : q ≤ m - 1)
    {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d)
    {v w : Fin a ⊕ Fin b} (hsame : (v.isLeft ∧ w.isLeft) ∨ (v.isRight ∧ w.isRight))
    (P : B.Walk v w) (hP : P.IsPath) (hPlen : P.length = 2 * q)
    (hdisj : ∀ z ∈ P.support, ¬ inC C z) :
    letI : NeZero (m + d) := ⟨by omega⟩
    ∀ a₀ ∈ attS C v, ∀ b₀ ∈ attS C w,
      (a₀ - b₀).val = m - 1 - q → cG (2 * m) ⊑ B := by
  letI : NeZero (m + d) := ⟨by omega⟩
  let L := m + d
  intro a₀ ha₀ b₀ hb₀ hdiff
  let t := m - 1 - q
  have ht_lt : t < L := by omega
  have ha₀_eq : (⟨(b₀.val + t) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin a₀ := by
    apply Fin.ext; dsimp only [zFin]
    have h1 : (b₀ + (a₀ - b₀)).val = a₀.val := by rw [add_sub_cancel]
    rw [ZMod.val_add] at h1
    rw [← h1]; dsimp only [t]; rw [← hdiff]
  have hPslen : P.support.length = 2 * q + 1 := by rw [Walk.length_support, hPlen]
  have hPget : ∀ k (hk : k < 2 * q + 1), P.support[k]'(by omega) ∈ P.support :=
    fun k hk => List.getElem_mem (by omega)
  have hP0 : P.support[0]'(by omega) = v := by
    rw [← Walk.getVert_eq_support_getElem P (by omega)]; exact Walk.getVert_zero P
  have hPend : P.support[2 * q]'(by omega) = w := by
    rw [← Walk.getVert_eq_support_getElem P (by omega)]
    have := Walk.getVert_length P; rwa [hPlen] at this
  have hPadj : ∀ k (hk : k < 2 * q),
      B.Adj (P.support[k]'(by omega)) (P.support[k + 1]'(by omega)) := by
    intro k hk
    have hget1 : P.support[k]'(by omega) = P.getVert k :=
      Walk.getVert_eq_support_getElem P (by omega) |>.symm
    have hget2 : P.support[k + 1]'(by omega) = P.getVert (k + 1) :=
      Walk.getVert_eq_support_getElem P (by omega) |>.symm
    rw [hget1, hget2]
    exact P.adj_getVert_succ (by omega)
  have hPnodup : P.support.Nodup := hP.support_nodup
  have hmod_inj : ∀ r1 r2 : ℕ, r1 ≤ t → r2 ≤ t →
      (b₀.val + r1) % L = (b₀.val + r2) % L → r1 = r2 := by
    intro r1 r2 hr1 hr2 heq
    have hb := ZMod.val_lt b₀
    have h1 : (b₀.val + r1) % L = if b₀.val + r1 < L then b₀.val + r1 else b₀.val + r1 - L := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
    have h2 : (b₀.val + r2) % L = if b₀.val + r2 < L then b₀.val + r2 else b₀.val + r2 - L := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
    rw [h1, h2] at heq; split_ifs at heq <;> omega
  cases v with
  | inl u1 =>
    cases w with
    | inr w2 => simp at hsame
    | inl u2 =>
      have ha_adj : B.Adj (inl u1) (inr (C.y (zFin a₀))) := (mem_filter.mp ha₀).2
      have hb_adj : B.Adj (inl u2) (inr (C.y (zFin b₀))) := (mem_filter.mp hb₀).2
      let f : Fin (2 * m) → Fin a ⊕ Fin b := fun i =>
        if hi : i.val ≤ 2 * q then P.support[i.val]'(by omega)
        else
          let s := i.val - (2 * q + 1)
          if s % 2 = 0 then inr (C.y ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩)
          else inl (C.x ⟨(b₀.val + s / 2 + 1) % L, Nat.mod_lt _ (by omega)⟩)
      letI : NeZero (2 * m) := ⟨by omega⟩
      refine cycleGraph_of_seq (by omega) f ?_ ?_
      · intro i j hij
        have hi := i.isLt; have hj := j.isLt
        dsimp only [f] at hij
        by_cases hi1 : i.val ≤ 2 * q <;> by_cases hj1 : j.val ≤ 2 * q
        · rw [dif_pos hi1, dif_pos hj1] at hij
          exact Fin.ext ((List.Nodup.getElem_inj_iff hPnodup).mp hij)
        · rw [dif_pos hi1, dif_neg hj1] at hij
          have hmemP := hPget i.val (by omega)
          exfalso; apply hdisj _ hmemP; rw [hij]
          split_ifs
          · exact mem_image_of_mem _ (mem_univ _)
          · exact mem_image_of_mem _ (mem_univ _)
        · rw [dif_neg hi1, dif_pos hj1] at hij
          have hmemP := hPget j.val (by omega)
          exfalso; apply hdisj _ hmemP; rw [← hij]
          split_ifs
          · exact mem_image_of_mem _ (mem_univ _)
          · exact mem_image_of_mem _ (mem_univ _)
        · rw [dif_neg hi1, dif_neg hj1] at hij
          set si := i.val - (2 * q + 1); set sj := j.val - (2 * q + 1)
          by_cases hsi : si % 2 = 0 <;> by_cases hsj : sj % 2 = 0
          · simp only [hsi, hsj, ↓reduceIte] at hij
            have heq := Fin.mk.inj (C.hy (inr.inj hij))
            have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) heq
            exact Fin.ext (by omega)
          · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
          · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
          · simp only [hsi, hsj, ↓reduceIte] at hij
            have heq := Fin.mk.inj (C.hx (inl.inj hij))
            have h1 : (b₀.val + (si / 2 + 1)) % L = (b₀.val + (sj / 2 + 1)) % L := by
              convert heq using 2 <;> omega
            have := hmod_inj (si / 2 + 1) (sj / 2 + 1) (by omega) (by omega) h1
            exact Fin.ext (by omega)
      · intro i
        have hi := i.isLt
        have hsucc := fin_val_add_one (by omega : 2 ≤ 2 * m) i
        dsimp only [f]
        by_cases hi1 : i.val < 2 * q
        · have hi1' : i.val ≤ 2 * q := by omega
          have hi2 : (i + 1).val ≤ 2 * q := by rw [hsucc, if_pos (by omega)]; omega
          rw [dif_pos hi1', dif_pos hi2]
          have hval : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
          convert hPadj i.val hi1 using 2
        · by_cases hi_eq : i.val = 2 * q
          · have hi1' : i.val ≤ 2 * q := by omega
            have hi2 : (i + 1).val = 2 * q + 1 := by rw [hsucc, if_pos (by omega)]; omega
            rw [dif_pos hi1', dif_neg (by omega)]
            have hleft : P.support[i.val]'(by omega) = inl u2 := by
              convert hPend using 2
            rw [hleft]
            simp only [hi2, Nat.sub_self, show (0 : ℕ) % 2 = 0 by omega, ↓reduceIte,
              show (0 : ℕ) / 2 = 0 by omega, Nat.add_zero]
            have hb_idx : (⟨b₀.val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin b₀ :=
              Fin.ext (Nat.mod_eq_of_lt (ZMod.val_lt b₀))
            rw [hb_idx]; exact hb_adj
          · by_cases hi_last : i.val = 2 * m - 1
            · have hi2 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
              rw [dif_neg (by omega), dif_pos (by omega)]
              have hright : P.support[(i + 1).val]'(by omega) = inl u1 := by
                convert hP0 using 2
              rw [hright]
              have hs_ev : (i.val - (2 * q + 1)) % 2 = 0 := by omega
              have hs_div : (i.val - (2 * q + 1)) / 2 = t := by omega
              rw [if_pos hs_ev, hs_div, ha₀_eq]
              exact ha_adj.symm
            · have hi2 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
              rw [dif_neg (by omega), dif_neg (by omega)]
              set si := i.val - (2 * q + 1)
              have hsi1 : (i + 1).val - (2 * q + 1) = si + 1 := by omega
              rw [hsi1]
              by_cases hsev : si % 2 = 0
              · rw [if_pos hsev, if_neg (by omega)]
                let idx0 : Fin L := ⟨(b₀.val + si / 2) % L, Nat.mod_lt _ (by omega)⟩
                have hstep := C.hyx idx0
                convert hstep using 3
                apply Fin.ext; dsimp only [idx0]
                have hdiv : (si + 1) / 2 = si / 2 := by omega
                rw [hdiv, Nat.mod_add_mod]
              · rw [if_neg hsev, if_pos (by omega)]
                have hdiv : (si + 1) / 2 = si / 2 + 1 := by omega
                rw [hdiv]
                exact C.hxy ⟨(b₀.val + (si / 2 + 1)) % L, Nat.mod_lt _ (by omega)⟩
  | inr w1 =>
    cases w with
    | inl u2 => simp at hsame
    | inr w2 =>
      have ha_adj : B.Adj (inl (C.x (zFin a₀))) (inr w1) := (mem_filter.mp ha₀).2
      have hb_adj : B.Adj (inl (C.x (zFin b₀))) (inr w2) := (mem_filter.mp hb₀).2
      let f : Fin (2 * m) → Fin a ⊕ Fin b := fun i =>
        if hi : i.val ≤ 2 * q then P.support[i.val]'(by omega)
        else
          let s := i.val - (2 * q + 1)
          if s % 2 = 0 then inl (C.x ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩)
          else inr (C.y ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩)
      letI : NeZero (2 * m) := ⟨by omega⟩
      refine cycleGraph_of_seq (by omega) f ?_ ?_
      · intro i j hij
        have hi := i.isLt; have hj := j.isLt
        dsimp only [f] at hij
        by_cases hi1 : i.val ≤ 2 * q <;> by_cases hj1 : j.val ≤ 2 * q
        · rw [dif_pos hi1, dif_pos hj1] at hij
          exact Fin.ext ((List.Nodup.getElem_inj_iff hPnodup).mp hij)
        · rw [dif_pos hi1, dif_neg hj1] at hij
          have hmemP := hPget i.val (by omega)
          exfalso; apply hdisj _ hmemP; rw [hij]
          split_ifs
          · exact mem_image_of_mem _ (mem_univ _)
          · exact mem_image_of_mem _ (mem_univ _)
        · rw [dif_neg hi1, dif_pos hj1] at hij
          have hmemP := hPget j.val (by omega)
          exfalso; apply hdisj _ hmemP; rw [← hij]
          split_ifs
          · exact mem_image_of_mem _ (mem_univ _)
          · exact mem_image_of_mem _ (mem_univ _)
        · rw [dif_neg hi1, dif_neg hj1] at hij
          set si := i.val - (2 * q + 1); set sj := j.val - (2 * q + 1)
          by_cases hsi : si % 2 = 0 <;> by_cases hsj : sj % 2 = 0
          · simp only [hsi, hsj, ↓reduceIte] at hij
            have heq := Fin.mk.inj (C.hx (inl.inj hij))
            have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) heq
            exact Fin.ext (by omega)
          · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
          · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
          · simp only [hsi, hsj, ↓reduceIte] at hij
            have heq := Fin.mk.inj (C.hy (inr.inj hij))
            have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) heq
            exact Fin.ext (by omega)
      · intro i
        have hi := i.isLt
        have hsucc := fin_val_add_one (by omega : 2 ≤ 2 * m) i
        dsimp only [f]
        by_cases hi1 : i.val < 2 * q
        · have hi1' : i.val ≤ 2 * q := by omega
          have hi2 : (i + 1).val ≤ 2 * q := by rw [hsucc, if_pos (by omega)]; omega
          rw [dif_pos hi1', dif_pos hi2]
          have hval : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
          convert hPadj i.val hi1 using 2
        · by_cases hi_eq : i.val = 2 * q
          · have hi1' : i.val ≤ 2 * q := by omega
            have hi2 : (i + 1).val = 2 * q + 1 := by rw [hsucc, if_pos (by omega)]; omega
            rw [dif_pos hi1', dif_neg (by omega)]
            have hleft : P.support[i.val]'(by omega) = inr w2 := by
              convert hPend using 2
            rw [hleft]
            simp only [hi2, Nat.sub_self, show (0 : ℕ) % 2 = 0 by omega, ↓reduceIte,
              show (0 : ℕ) / 2 = 0 by omega, Nat.add_zero]
            have hb_idx : (⟨b₀.val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin b₀ :=
              Fin.ext (Nat.mod_eq_of_lt (ZMod.val_lt b₀))
            rw [hb_idx]; exact hb_adj.symm
          · by_cases hi_last : i.val = 2 * m - 1
            · have hi2 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
              rw [dif_neg (by omega), dif_pos (by omega)]
              have hright : P.support[(i + 1).val]'(by omega) = inr w1 := by
                convert hP0 using 2
              rw [hright]
              have hs_ev : (i.val - (2 * q + 1)) % 2 = 0 := by omega
              have hs_div : (i.val - (2 * q + 1)) / 2 = t := by omega
              rw [if_pos hs_ev, hs_div, ha₀_eq]
              exact ha_adj
            · have hi2 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
              rw [dif_neg (by omega), dif_neg (by omega)]
              set si := i.val - (2 * q + 1)
              have hsi1 : (i + 1).val - (2 * q + 1) = si + 1 := by omega
              rw [hsi1]
              by_cases hsev : si % 2 = 0
              · rw [if_pos hsev, if_neg (by omega)]
                have hdiv : (si + 1) / 2 = si / 2 := by omega
                rw [hdiv]
                exact C.hxy ⟨(b₀.val + si / 2) % L, Nat.mod_lt _ (by omega)⟩
              · rw [if_neg hsev, if_pos (by omega)]
                let idx0 : Fin L := ⟨(b₀.val + si / 2) % L, Nat.mod_lt _ (by omega)⟩
                have hstep := C.hyx idx0
                convert hstep using 3
                apply Fin.ext; dsimp only [idx0]
                have hdiv : (si + 1) / 2 = si / 2 + 1 := by omega
                rw [hdiv, Nat.mod_add_mod, Nat.add_assoc]
lemma c2m_o {a b m d q : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (hqm : q ≤ m - 2)
    {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d)
    {u1 : Fin a} {w2 : Fin b}
    (P : B.Walk (inl u1) (inr w2)) (hP : P.IsPath) (hPlen : P.length = 2 * q + 1)
    (hdisj : ∀ z ∈ P.support, ¬ inC C z) :
    letI : NeZero (m + d) := ⟨by omega⟩
    ∀ a₀ ∈ attS C (inl u1), ∀ b₀ ∈ attS C (inr w2),
      (a₀ - b₀).val = m - 2 - q → cG (2 * m) ⊑ B := by
  letI : NeZero (m + d) := ⟨by omega⟩
  let L := m + d
  intro a₀ ha₀ b₀ hb₀ hdiff
  let t := m - 2 - q
  have ha_adj : B.Adj (inl u1) (inr (C.y (zFin a₀))) := (mem_filter.mp ha₀).2
  have hb_adj : B.Adj (inl (C.x (zFin b₀))) (inr w2) := (mem_filter.mp hb₀).2
  have ha₀_eq : (⟨(b₀.val + t) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin a₀ := by
    apply Fin.ext; dsimp only [zFin]
    have h1 : (b₀ + (a₀ - b₀)).val = a₀.val := by rw [add_sub_cancel]
    rw [ZMod.val_add] at h1
    rw [← h1]; dsimp only [t]; rw [← hdiff]
  have hPslen : P.support.length = 2 * q + 2 := by rw [Walk.length_support, hPlen]
  have hPget : ∀ k (hk : k < 2 * q + 2), P.support[k]'(by omega) ∈ P.support :=
    fun k hk => List.getElem_mem (by omega)
  have hP0 : P.support[0]'(by omega) = inl u1 := by
    rw [← Walk.getVert_eq_support_getElem P (by omega)]; exact Walk.getVert_zero P
  have hPend : P.support[2 * q + 1]'(by omega) = inr w2 := by
    rw [← Walk.getVert_eq_support_getElem P (by omega)]
    have := Walk.getVert_length P; rwa [hPlen] at this
  have hPadj : ∀ k (hk : k < 2 * q + 1),
      B.Adj (P.support[k]'(by omega)) (P.support[k + 1]'(by omega)) := by
    intro k hk
    have hget1 : P.support[k]'(by omega) = P.getVert k :=
      (Walk.getVert_eq_support_getElem P (by omega)).symm
    have hget2 : P.support[k + 1]'(by omega) = P.getVert (k + 1) :=
      (Walk.getVert_eq_support_getElem P (by omega)).symm
    rw [hget1, hget2]; exact P.adj_getVert_succ (by omega)
  have hPnodup : P.support.Nodup := hP.support_nodup
  have hmod_inj : ∀ r1 r2 : ℕ, r1 ≤ t → r2 ≤ t →
      (b₀.val + r1) % L = (b₀.val + r2) % L → r1 = r2 := by
    intro r1 r2 hr1 hr2 heq
    have hb := ZMod.val_lt b₀
    have h1 : (b₀.val + r1) % L = if b₀.val + r1 < L then b₀.val + r1 else b₀.val + r1 - L := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
    have h2 : (b₀.val + r2) % L = if b₀.val + r2 < L then b₀.val + r2 else b₀.val + r2 - L := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
    rw [h1, h2] at heq; split_ifs at heq <;> omega
  let f : Fin (2 * m) → Fin a ⊕ Fin b := fun i =>
    if hi : i.val ≤ 2 * q + 1 then P.support[i.val]'(by omega)
    else
      let s := i.val - (2 * q + 2)
      if s % 2 = 0 then inl (C.x ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩)
      else inr (C.y ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩)
  letI : NeZero (2 * m) := ⟨by omega⟩
  refine cycleGraph_of_seq (by omega) f ?_ ?_
  · intro i j hij
    have hi := i.isLt; have hj := j.isLt
    dsimp only [f] at hij
    by_cases hi1 : i.val ≤ 2 * q + 1 <;> by_cases hj1 : j.val ≤ 2 * q + 1
    · rw [dif_pos hi1, dif_pos hj1] at hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hPnodup).mp hij)
    · rw [dif_pos hi1, dif_neg hj1] at hij
      have hmemP := hPget i.val (by omega)
      exfalso; apply hdisj _ hmemP; rw [hij]
      split_ifs
      · exact mem_image_of_mem _ (mem_univ _)
      · exact mem_image_of_mem _ (mem_univ _)
    · rw [dif_neg hi1, dif_pos hj1] at hij
      have hmemP := hPget j.val (by omega)
      exfalso; apply hdisj _ hmemP; rw [← hij]
      split_ifs
      · exact mem_image_of_mem _ (mem_univ _)
      · exact mem_image_of_mem _ (mem_univ _)
    · rw [dif_neg hi1, dif_neg hj1] at hij
      set si := i.val - (2 * q + 2); set sj := j.val - (2 * q + 2)
      by_cases hsi : si % 2 = 0 <;> by_cases hsj : sj % 2 = 0
      · simp only [hsi, hsj, ↓reduceIte] at hij
        have heq := Fin.mk.inj (C.hx (inl.inj hij))
        have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) heq
        exact Fin.ext (by omega)
      · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
      · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
      · simp only [hsi, hsj, ↓reduceIte] at hij
        have heq := Fin.mk.inj (C.hy (inr.inj hij))
        have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) heq
        exact Fin.ext (by omega)
  · intro i
    have hi := i.isLt
    have hsucc := fin_val_add_one (by omega : 2 ≤ 2 * m) i
    dsimp only [f]
    by_cases hi1 : i.val < 2 * q + 1
    · have hi1' : i.val ≤ 2 * q + 1 := by omega
      have hi2 : (i + 1).val ≤ 2 * q + 1 := by rw [hsucc, if_pos (by omega)]; omega
      rw [dif_pos hi1', dif_pos hi2]
      have hval : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
      convert hPadj i.val hi1 using 2
    · by_cases hi_eq : i.val = 2 * q + 1
      · have hi1' : i.val ≤ 2 * q + 1 := by omega
        have hi2 : (i + 1).val = 2 * q + 2 := by rw [hsucc, if_pos (by omega)]; omega
        rw [dif_pos hi1', dif_neg (by omega)]
        have hleft : P.support[i.val]'(by omega) = inr w2 := by convert hPend using 2
        rw [hleft]
        simp only [hi2, Nat.sub_self, show (0 : ℕ) % 2 = 0 by omega, ↓reduceIte,
          show (0 : ℕ) / 2 = 0 by omega, Nat.add_zero]
        have hb_idx : (⟨b₀.val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin b₀ :=
          Fin.ext (Nat.mod_eq_of_lt (ZMod.val_lt b₀))
        rw [hb_idx]; exact hb_adj.symm
      · by_cases hi_last : i.val = 2 * m - 1
        · have hi2 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
          rw [dif_neg (by omega), dif_pos (by omega)]
          have hright : P.support[(i + 1).val]'(by omega) = inl u1 := by convert hP0 using 2
          rw [hright]
          have hs_odd : (i.val - (2 * q + 2)) % 2 ≠ 0 := by omega
          have hs_div : (i.val - (2 * q + 2)) / 2 = t := by omega
          rw [if_neg hs_odd, hs_div, ha₀_eq]
          exact ha_adj.symm
        · have hi2 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
          rw [dif_neg (by omega), dif_neg (by omega)]
          set si := i.val - (2 * q + 2)
          have hsi1 : (i + 1).val - (2 * q + 2) = si + 1 := by omega
          rw [hsi1]
          by_cases hsev : si % 2 = 0
          · rw [if_pos hsev, if_neg (by omega)]
            have hdiv : (si + 1) / 2 = si / 2 := by omega
            rw [hdiv]
            exact C.hxy ⟨(b₀.val + si / 2) % L, Nat.mod_lt _ (by omega)⟩
          · rw [if_neg hsev, if_pos (by omega)]
            let idx0 : Fin L := ⟨(b₀.val + si / 2) % L, Nat.mod_lt _ (by omega)⟩
            have hstep := C.hyx idx0
            convert hstep using 3
            apply Fin.ext; dsimp only [idx0]
            have hdiv : (si + 1) / 2 = si / 2 + 1 := by omega
            rw [hdiv, Nat.mod_add_mod, Nat.add_assoc]
lemma c2m_2 {a b m d1 d2 : ℕ} (hm : 5 ≤ m) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2)
    {B : SG (Fin a ⊕ Fin b)}
    (C1 : CObj B m d1) (C2 : CObj B m d2)
    (hdisjC : ∀ z, ¬ (inC C1 z ∧ inC C2 z))
    {v w : Fin a ⊕ Fin b} (hvw : v ≠ w)
    (hsame : (v.isLeft ∧ w.isLeft) ∨ (v.isRight ∧ w.isRight))
    (hv1 : ¬ inC C1 v) (hv2 : ¬ inC C2 v)
    (hw1 : ¬ inC C1 w) (hw2 : ¬ inC C2 w) :
    letI : NeZero (m + d1) := ⟨by omega⟩
    letI : NeZero (m + d2) := ⟨by omega⟩
    ∀ a1 ∈ attS C1 v, ∀ b1 ∈ attS C1 w,
    ∀ a2 ∈ attS C2 v, ∀ b2 ∈ attS C2 w,
      (a1 - b1).val + (a2 - b2).val = m - 2 → cG (2 * m) ⊑ B := by
  letI : NeZero (m + d1) := ⟨by omega⟩
  letI : NeZero (m + d2) := ⟨by omega⟩
  let L1 := m + d1; let L2 := m + d2
  intro a1 ha1 b1 hb1 a2 ha2 b2 hb2 hsum
  let t1 := (a1 - b1).val; let t2 := (a2 - b2).val
  have build_path : ∀ (d : ℕ) (hd : 1 ≤ d) (C : CObj B m d)
      (hvC : ¬ inC C v) (hwC : ¬ inC C w),
      letI : NeZero (m + d) := ⟨by omega⟩
      ∀ a₀ ∈ attS C v, ∀ b₀ ∈ attS C w,
        (a₀ - b₀).val ≤ m - 2 →
        ∃ P : B.Walk v w, P.IsPath ∧ P.length = 2 * ((a₀ - b₀).val + 1) ∧
          ∀ z ∈ P.support, z = v ∨ z = w ∨ inC C z := by
    intro d hd C hvC hwC
    letI : NeZero (m + d) := ⟨by omega⟩
    let L := m + d
    intro a₀ ha₀ b₀ hb₀ htle
    let t := (a₀ - b₀).val
    have ha₀_eq : (⟨(b₀.val + t) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin a₀ := by
      apply Fin.ext; dsimp only [zFin]
      have h1 : (b₀ + (a₀ - b₀)).val = a₀.val := by rw [add_sub_cancel]
      rw [ZMod.val_add] at h1
      exact h1
    have hmod_inj : ∀ r1 r2 : ℕ, r1 ≤ t → r2 ≤ t →
        (b₀.val + r1) % L = (b₀.val + r2) % L → r1 = r2 := by
      intro r1 r2 hr1 hr2 heq
      have hb := ZMod.val_lt b₀
      have h1 : (b₀.val + r1) % L = if b₀.val + r1 < L then b₀.val + r1 else b₀.val + r1 - L := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
      have h2 : (b₀.val + r2) % L = if b₀.val + r2 < L then b₀.val + r2 else b₀.val + r2 - L := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
      rw [h1, h2] at heq; split_ifs at heq <;> omega
    have walk_of_seq : ∀ (n : ℕ) (g : Fin (n + 1) → Fin a ⊕ Fin b)
        (hg_inj : Function.Injective g)
        (hg_adj : ∀ k : Fin n, B.Adj (g k.castSucc) (g k.succ)),
        ∃ Q : B.Walk (g 0) (g ⟨n, by omega⟩), Q.IsPath ∧ Q.length = n ∧
          ∀ z ∈ Q.support, ∃ i : Fin (n + 1), z = g i := by
      intro n
      induction n with
      | zero =>
        intro g _ _
        refine ⟨Walk.nil, Walk.IsPath.nil, rfl, ?_⟩
        intro z hz; simp at hz; exact ⟨0, hz⟩
      | succ n ih =>
        intro g hg_inj hg_adj
        let g' : Fin (n + 1) → Fin a ⊕ Fin b := fun k => g k.succ
        have hg'_inj : Function.Injective g' := fun i j h => Fin.succ_injective _ (hg_inj h)
        have hg'_adj : ∀ k : Fin n, B.Adj (g' k.castSucc) (g' k.succ) := fun k => hg_adj k.succ
        obtain ⟨Q', hQ'p, hQ'l, hQ's⟩ := ih g' hg'_inj hg'_adj
        have hstep : B.Adj (g 0) (g' 0) := hg_adj 0
        let Q : B.Walk (g 0) (g ⟨n + 1, by omega⟩) := Walk.cons hstep Q'
        have hnotmem : g 0 ∉ Q'.support := by
          intro hm; obtain ⟨i, hi⟩ := hQ's _ hm
          exact Fin.succ_ne_zero i (hg_inj hi).symm
        refine ⟨Q, Walk.IsPath.cons hQ'p hnotmem, by simp [Q, hQ'l], ?_⟩
        intro z hz
        simp only [Q, Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact ⟨0, rfl⟩
        · obtain ⟨i, rfl⟩ := hQ's z hz'; exact ⟨i.succ, rfl⟩
    cases v with
    | inl u1 =>
      cases w with
      | inr w2 => simp at hsame
      | inl u2 =>
        have ha_adj : B.Adj (inl u1) (inr (C.y (zFin a₀))) := (mem_filter.mp ha₀).2
        have hb_adj : B.Adj (inl u2) (inr (C.y (zFin b₀))) := (mem_filter.mp hb₀).2
        let g : Fin (2 * (t + 1) + 1) → Fin a ⊕ Fin b := fun k =>
          if k.val = 0 then inl u2
          else if k.val = 2 * (t + 1) then inl u1
          else
            let s := k.val - 1
            if s % 2 = 0 then inr (C.y ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩)
            else inl (C.x ⟨(b₀.val + s / 2 + 1) % L, Nat.mod_lt _ (by omega)⟩)
        have hginj : Function.Injective g := by
          dsimp only [inC, CObj.lSet, CObj.rSet] at hvC hwC
          intro i j hij; have hi := i.isLt; have hj := j.isLt; dsimp only [g] at hij
          by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
          · exact Fin.ext (by omega)
          · simp only [hi0, hj0, ↓reduceIte] at hij
            split_ifs at hij with hje hso
            · exact absurd hij hvw.symm
            · have hmem : C.x ⟨(b₀.val + (j.val - 1) / 2 + 1) % L, Nat.mod_lt _ (by omega)⟩ ∈ C.lSet :=
                mem_image_of_mem C.x (mem_univ _)
              rw [← inl.inj hij] at hmem; exact absurd hmem hwC
          · simp only [hi0, hj0, ↓reduceIte] at hij
            split_ifs at hij with hie hso
            · exact absurd hij hvw
            · have hmem : C.x ⟨(b₀.val + (i.val - 1) / 2 + 1) % L, Nat.mod_lt _ (by omega)⟩ ∈ C.lSet :=
                mem_image_of_mem C.x (mem_univ _)
              rw [inl.inj hij] at hmem; exact absurd hmem hwC
          · simp only [hi0, hj0, ↓reduceIte] at hij
            by_cases hie : i.val = 2 * (t + 1) <;> by_cases hje : j.val = 2 * (t + 1)
            · exact Fin.ext (by omega)
            · simp only [hie, hje, ↓reduceIte] at hij
              split_ifs at hij with hso
              have hmem : C.x ⟨(b₀.val + (j.val - 1) / 2 + 1) % L, Nat.mod_lt _ (by omega)⟩ ∈ C.lSet :=
                mem_image_of_mem C.x (mem_univ _)
              rw [← inl.inj hij] at hmem; exact absurd hmem hvC
            · simp only [hie, hje, ↓reduceIte] at hij
              split_ifs at hij with hso
              have hmem : C.x ⟨(b₀.val + (i.val - 1) / 2 + 1) % L, Nat.mod_lt _ (by omega)⟩ ∈ C.lSet :=
                mem_image_of_mem C.x (mem_univ _)
              rw [inl.inj hij] at hmem; exact absurd hmem hvC
            · simp only [hie, hje, ↓reduceIte] at hij
              set si := i.val - 1; set sj := j.val - 1
              by_cases hsi : si % 2 = 0 <;> by_cases hsj : sj % 2 = 0
              · simp only [hsi, hsj, ↓reduceIte] at hij
                have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) (Fin.mk.inj (C.hy (inr.inj hij)))
                exact Fin.ext (by omega)
              · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
              · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
              · simp only [hsi, hsj, ↓reduceIte] at hij
                have heq := Fin.mk.inj (C.hx (inl.inj hij))
                have h1 : (b₀.val + (si / 2 + 1)) % L = (b₀.val + (sj / 2 + 1)) % L := by
                  convert heq using 2 <;> omega
                have := hmod_inj (si / 2 + 1) (sj / 2 + 1) (by omega) (by omega) h1
                exact Fin.ext (by omega)
        have hgadj : ∀ k : Fin (2 * (t + 1)), B.Adj (g k.castSucc) (g k.succ) := by
          intro k; have hk := k.isLt; dsimp only [g]; rw [Fin.val_castSucc, Fin.val_succ]
          by_cases hk0 : k.val = 0
          · simp only [hk0, ↓reduceIte, show (0 : ℕ) ≠ 2 * (t + 1) by omega,
              show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 * (t + 1) by omega,
              Nat.sub_self, show (0 : ℕ) % 2 = 0 by omega, show (0 : ℕ) / 2 = 0 by omega, Nat.add_zero]
            have hb_idx : (⟨b₀.val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin b₀ :=
              Fin.ext (Nat.mod_eq_of_lt (ZMod.val_lt b₀))
            rw [hb_idx]; exact hb_adj
          · by_cases hkl : k.val = 2 * t + 1
            · simp only [hk0, show k.val ≠ 2 * (t + 1) by omega, show k.val + 1 ≠ 0 by omega,
                show k.val + 1 = 2 * (t + 1) by omega, ↓reduceIte]
              have hsev : (k.val - 1) % 2 = 0 := by omega
              have hsdiv : (k.val - 1) / 2 = t := by omega
              rw [if_pos hsev, hsdiv, ha₀_eq]; exact ha_adj.symm
            · simp only [hk0, show k.val ≠ 2 * (t + 1) by omega, show k.val + 1 ≠ 0 by omega,
                show k.val + 1 ≠ 2 * (t + 1) by omega, ↓reduceIte]
              set s := k.val - 1
              have hs1 : k.val + 1 - 1 = s + 1 := by omega
              rw [hs1]
              by_cases hsev : s % 2 = 0
              · rw [if_pos hsev, if_neg (by omega)]
                let idx0 : Fin L := ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩
                have hstep := C.hyx idx0
                convert hstep using 3
                apply Fin.ext; dsimp only [idx0]
                have hdiv : (s + 1) / 2 = s / 2 := by omega
                rw [hdiv, Nat.mod_add_mod]
              · rw [if_neg hsev, if_pos (by omega)]
                have hdiv : (s + 1) / 2 = s / 2 + 1 := by omega
                rw [hdiv]; exact C.hxy ⟨(b₀.val + (s / 2 + 1)) % L, Nat.mod_lt _ (by omega)⟩
        obtain ⟨Q, hQp, hQl, hQs⟩ := walk_of_seq (2 * (t + 1)) g hginj hgadj
        have hg0 : g 0 = inl u2 := by simp [g]
        have hgend : g ⟨2 * (t + 1), by omega⟩ = inl u1 := by simp [g]
        let Q' : B.Walk (inl u2) (inl u1) := Q.copy hg0 hgend
        refine ⟨Q'.reverse, ?_, ?_, ?_⟩
        · exact Walk.IsPath.reverse (by simpa [Q'] using hQp)
        · simp [Q', hQl, Walk.length_reverse, t]
        · intro z hz
          rw [Walk.support_reverse, List.mem_reverse] at hz
          have hz' : z ∈ Q.support := by simpa [Q'] using hz
          obtain ⟨i, rfl⟩ := hQs z hz'
          dsimp only [g]
          split_ifs
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (mem_image_of_mem _ (mem_univ _)))
          · exact Or.inr (Or.inr (mem_image_of_mem _ (mem_univ _)))
    | inr w1 =>
      cases w with
      | inl u2 => simp at hsame
      | inr w2 =>
        have ha_adj : B.Adj (inl (C.x (zFin a₀))) (inr w1) := (mem_filter.mp ha₀).2
        have hb_adj : B.Adj (inl (C.x (zFin b₀))) (inr w2) := (mem_filter.mp hb₀).2
        let g : Fin (2 * (t + 1) + 1) → Fin a ⊕ Fin b := fun k =>
          if k.val = 0 then inr w2
          else if k.val = 2 * (t + 1) then inr w1
          else
            let s := k.val - 1
            if s % 2 = 0 then inl (C.x ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩)
            else inr (C.y ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩)
        have hginj : Function.Injective g := by
          dsimp only [inC, CObj.lSet, CObj.rSet] at hvC hwC
          intro i j hij; have hi := i.isLt; have hj := j.isLt; dsimp only [g] at hij
          by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
          · exact Fin.ext (by omega)
          · simp only [hi0, hj0, ↓reduceIte] at hij
            split_ifs at hij with hje hso
            · exact absurd hij hvw.symm
            · have hmem : C.y ⟨(b₀.val + (j.val - 1) / 2) % L, Nat.mod_lt _ (by omega)⟩ ∈ C.rSet :=
                mem_image_of_mem C.y (mem_univ _)
              rw [← inr.inj hij] at hmem; exact absurd hmem hwC
          · simp only [hi0, hj0, ↓reduceIte] at hij
            split_ifs at hij with hie hso
            · exact absurd hij hvw
            · have hmem : C.y ⟨(b₀.val + (i.val - 1) / 2) % L, Nat.mod_lt _ (by omega)⟩ ∈ C.rSet :=
                mem_image_of_mem C.y (mem_univ _)
              rw [inr.inj hij] at hmem; exact absurd hmem hwC
          · simp only [hi0, hj0, ↓reduceIte] at hij
            by_cases hie : i.val = 2 * (t + 1) <;> by_cases hje : j.val = 2 * (t + 1)
            · exact Fin.ext (by omega)
            · simp only [hie, hje, ↓reduceIte] at hij
              split_ifs at hij with hso
              have hmem : C.y ⟨(b₀.val + (j.val - 1) / 2) % L, Nat.mod_lt _ (by omega)⟩ ∈ C.rSet :=
                mem_image_of_mem C.y (mem_univ _)
              rw [← inr.inj hij] at hmem; exact absurd hmem hvC
            · simp only [hie, hje, ↓reduceIte] at hij
              split_ifs at hij with hso
              have hmem : C.y ⟨(b₀.val + (i.val - 1) / 2) % L, Nat.mod_lt _ (by omega)⟩ ∈ C.rSet :=
                mem_image_of_mem C.y (mem_univ _)
              rw [inr.inj hij] at hmem; exact absurd hmem hvC
            · simp only [hie, hje, ↓reduceIte] at hij
              set si := i.val - 1; set sj := j.val - 1
              by_cases hsi : si % 2 = 0 <;> by_cases hsj : sj % 2 = 0
              · simp only [hsi, hsj, ↓reduceIte] at hij
                have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) (Fin.mk.inj (C.hx (inl.inj hij)))
                exact Fin.ext (by omega)
              · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
              · simp only [hsi, hsj, ↓reduceIte] at hij; cases hij
              · simp only [hsi, hsj, ↓reduceIte] at hij
                have := hmod_inj (si / 2) (sj / 2) (by omega) (by omega) (Fin.mk.inj (C.hy (inr.inj hij)))
                exact Fin.ext (by omega)
        have hgadj : ∀ k : Fin (2 * (t + 1)), B.Adj (g k.castSucc) (g k.succ) := by
          intro k; have hk := k.isLt; dsimp only [g]; rw [Fin.val_castSucc, Fin.val_succ]
          by_cases hk0 : k.val = 0
          · simp only [hk0, ↓reduceIte, show (0 : ℕ) ≠ 2 * (t + 1) by omega,
              show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 * (t + 1) by omega,
              Nat.sub_self, show (0 : ℕ) % 2 = 0 by omega, show (0 : ℕ) / 2 = 0 by omega, Nat.add_zero]
            have hb_idx : (⟨b₀.val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = zFin b₀ :=
              Fin.ext (Nat.mod_eq_of_lt (ZMod.val_lt b₀))
            rw [hb_idx]; exact hb_adj.symm
          · by_cases hkl : k.val = 2 * t + 1
            · simp only [hk0, show k.val ≠ 2 * (t + 1) by omega, show k.val + 1 ≠ 0 by omega,
                show k.val + 1 = 2 * (t + 1) by omega, ↓reduceIte]
              have hsev : (k.val - 1) % 2 = 0 := by omega
              have hsdiv : (k.val - 1) / 2 = t := by omega
              rw [if_pos hsev, hsdiv, ha₀_eq]; exact ha_adj
            · simp only [hk0, show k.val ≠ 2 * (t + 1) by omega, show k.val + 1 ≠ 0 by omega,
                show k.val + 1 ≠ 2 * (t + 1) by omega, ↓reduceIte]
              set s := k.val - 1
              have hs1 : k.val + 1 - 1 = s + 1 := by omega
              rw [hs1]
              by_cases hsev : s % 2 = 0
              · rw [if_pos hsev, if_neg (by omega)]
                have hdiv : (s + 1) / 2 = s / 2 := by omega
                rw [hdiv]; exact C.hxy ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩
              · rw [if_neg hsev, if_pos (by omega)]
                let idx0 : Fin L := ⟨(b₀.val + s / 2) % L, Nat.mod_lt _ (by omega)⟩
                have hstep := C.hyx idx0
                convert hstep using 3
                apply Fin.ext; dsimp only [idx0]
                have hdiv : (s + 1) / 2 = s / 2 + 1 := by omega
                rw [hdiv, Nat.mod_add_mod, Nat.add_assoc]
        obtain ⟨Q, hQp, hQl, hQs⟩ := walk_of_seq (2 * (t + 1)) g hginj hgadj
        have hg0 : g 0 = inr w2 := by simp [g]
        have hgend : g ⟨2 * (t + 1), by omega⟩ = inr w1 := by simp [g]
        let Q' : B.Walk (inr w2) (inr w1) := Q.copy hg0 hgend
        refine ⟨Q'.reverse, ?_, ?_, ?_⟩
        · exact Walk.IsPath.reverse (by simpa [Q'] using hQp)
        · simp [Q', hQl, Walk.length_reverse, t]
        · intro z hz
          rw [Walk.support_reverse, List.mem_reverse] at hz
          have hz' : z ∈ Q.support := by simpa [Q'] using hz
          obtain ⟨i, rfl⟩ := hQs z hz'
          dsimp only [g]
          split_ifs
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (mem_image_of_mem _ (mem_univ _)))
          · exact Or.inr (Or.inr (mem_image_of_mem _ (mem_univ _)))
  by_cases ht1 : t1 ≤ m - 3
  · obtain ⟨P, hPp, hPl, hPs⟩ := build_path d1 hd1 C1 hv1 hw1 a1 ha1 b1 hb1 (by omega)
    have hdisj2 : ∀ z ∈ P.support, ¬ inC C2 z := by
      intro z hz hC2
      rcases hPs z hz with rfl | rfl | hC1
      · exact hv2 hC2
      · exact hw2 hC2
      · exact hdisjC z ⟨hC1, hC2⟩
    exact c2m_s hm hd2 (by omega) (by omega) C2 hsame P hPp hPl hdisj2
      a2 ha2 b2 hb2 (by omega)
  · have ht2 : t2 ≤ m - 3 := by omega
    obtain ⟨P, hPp, hPl, hPs⟩ := build_path d2 hd2 C2 hv2 hw2 a2 ha2 b2 hb2 (by omega)
    have hdisj1 : ∀ z ∈ P.support, ¬ inC C1 z := by
      intro z hz hC1
      rcases hPs z hz with rfl | rfl | hC2
      · exact hv1 hC1
      · exact hw1 hC1
      · exact hdisjC z ⟨hC1, hC2⟩
    exact c2m_s hm hd1 (by omega) (by omega) C1 hsame P hPp hPl hdisj1
      a1 ha1 b1 hb1 (by omega)
lemma bip_walk_parity {a b : ℕ} {G : SG (Fin a ⊕ Fin b)}
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) :
    ∀ {u v : Fin a ⊕ Fin b} (P : G.Walk u v),
      (P.length % 2 = 0 ↔ u.isLeft = v.isLeft) := by
  intro u v P
  induction P with
  | nil => simp
  | cons hadj P' ih =>
    rename_i u' v' w'
    have hlr := hbip _ _ hadj
    have hneq : u'.isLeft ≠ v'.isLeft := by
      cases u' <;> cases v' <;> simp at hlr ⊢
    simp only [Walk.length_cons]
    cases hu : u'.isLeft <;> cases hv : v'.isLeft <;> cases hw : w'.isLeft <;>
      simp_all <;> omega
lemma forb_pf {a b aR bR m d k ℓ : ℕ} (hm : 10 ≤ m) (hd : 1 ≤ d) (hk : 3 ≤ k)
    {B : SG (Fin a ⊕ Fin b)} (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (C : CObj B m d)
    {R : SG (Fin aR ⊕ Fin bR)}
    (fEmb : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (fEmb v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v → B.Adj (fEmb u) (fEmb v))
    (hfDC : ∀ v, ¬ inC C (fEmb v))
    {x y : Fin aR ⊕ Fin bR}
    (hpaths : ∀ j : ℕ, j < k →
      ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧
        2 ≤ P.length ∧ P.length ≤ (if x.isLeft = y.isLeft then 2 * m - 2 else 2 * m - 3)) :
    letI : NeZero (m + d) := ⟨by omega⟩
    let Sx := attS C (fEmb x)
    let Sy := attS C (fEmb y)
    let D := (Sx ×ˢ Sy).image (fun p : ZMod (m + d) × ZMod (m + d) => p.1 - p.2)
    ∃ a0 : ZMod (m + d), ∀ t : ℕ, t < k → a0 + (t : ZMod (m + d)) ∉ D := by
  letI : NeZero (m + d) := ⟨by omega⟩
  let L := m + d
  intro Sx Sy D
  have hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
    intro u v huv; have h1 := hBp _ _ (hfAdj u v huv)
    have hlu := hfS u; have hlv := hfS v
    cases hfu : fEmb u <;> cases hfv : fEmb v
    · rw [hfu, hfv] at h1; simp at h1
    · rw [hfu] at hlu; rw [hfv] at hlv; cases u <;> cases v <;> simp at hlu hlv ⊢
    · rw [hfu] at hlu; rw [hfv] at hlv; cases u <;> cases v <;> simp at hlu hlv ⊢
    · rw [hfu, hfv] at h1; simp at h1
  let mapWalk : ∀ {u v : Fin aR ⊕ Fin bR} (P : R.Walk u v),
      ∃ Q : B.Walk (fEmb u) (fEmb v), (P.IsPath → Q.IsPath) ∧ Q.length = P.length ∧
        ∀ z ∈ Q.support, ¬ inC C z := by
    intro u v P
    let hom : R →g B := ⟨fEmb, fun h => hfAdj _ _ h⟩
    refine ⟨P.map hom, fun hP => ?_, Walk.length_map hom P, ?_⟩
    · rw [Walk.isPath_def, Walk.support_map]
      exact hP.support_nodup.map fEmb.injective
    · intro z hz
      rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨w, _, rfl⟩ := hz; exact hfDC w
  obtain ⟨P0, _, hP0l, _, _⟩ := hpaths 0 (by omega)
  have hpar0' := bip_walk_parity hRb P0
  by_cases hsame : x.isLeft = y.isLeft
  · have hℓ_even : ℓ % 2 = 0 := by have := hpar0'.mpr hsame; omega
    let q0 := ℓ / 2
    have hq0_ge : 1 ≤ q0 := by
      obtain ⟨P0', _, h0l, h0ge, _⟩ := hpaths 0 (by omega); omega
    have hq_hi : q0 + (k - 1) ≤ m - 1 := by
      obtain ⟨Pk, _, hkl, _, hkle⟩ := hpaths (k - 1) (by omega)
      simp only [hsame, ↓reduceIte] at hkle; omega
    let a0 : ℕ := m - 1 - (q0 + (k - 1))
    refine ⟨(a0 : ZMod L), fun t ht hmem => ?_⟩
    obtain ⟨⟨s, r⟩, hsr, hsreq⟩ := mem_image.mp hmem
    rw [mem_product] at hsr
    let j := (k - 1) - t
    obtain ⟨Pj, hPjp, hPjl, _, _⟩ := hpaths j (by omega)
    obtain ⟨Qj, hQjp, hQjl, hQjdisj⟩ := mapWalk Pj
    have hsame_f : ((fEmb x).isLeft ∧ (fEmb y).isLeft) ∨ ((fEmb x).isRight ∧ (fEmb y).isRight) := by
      have hlu := hfS x; have hlv := hfS y
      cases hfx : fEmb x <;> cases hfy : fEmb y
      · exact Or.inl ⟨rfl, rfl⟩
      · rw [hfx] at hlu; rw [hfy] at hlv; cases hx : x <;> cases hy : y <;> simp [hx, hy] at hsame hlu hlv
      · rw [hfx] at hlu; rw [hfy] at hlv; cases hx : x <;> cases hy : y <;> simp [hx, hy] at hsame hlu hlv
      · exact Or.inr ⟨rfl, rfl⟩
    have hdiff_val : (s - r).val = m - 1 - (q0 + j) := by
      rw [hsreq]
      have hcast : ((a0 : ZMod L) + (t : ZMod L)) = ((a0 + t : ℕ) : ZMod L) := by push_cast; rfl
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
    exact hN2m (c2m_s (by omega) hd (by omega) (by omega) C hsame_f Qj (hQjp hPjp)
      (by omega) hQjdisj s hsr.1 r hsr.2 hdiff_val)
  · have hℓ_odd : ℓ % 2 = 1 := by
      have : ¬ (P0.length % 2 = 0) := fun h => hsame (hpar0'.mp h)
      omega
    let q0 := ℓ / 2
    have hq_hi : q0 + (k - 1) ≤ m - 2 := by
      obtain ⟨Pk, _, hkl, _, hkle⟩ := hpaths (k - 1) (by omega)
      simp only [hsame, ↓reduceIte] at hkle; omega
    cases hx : x with
    | inl ux =>
      cases hy : y with
      | inl uy => simp [hx, hy] at hsame
      | inr wy =>
        have hfx : (fEmb x).isLeft := by rw [hfS, hx]; rfl
        have hfy : (fEmb y).isRight := by
          have h1 := hfS y
          cases h : fEmb y with
          | inl _ => exfalso; have h2 := h1.mp (by rw [h]; rfl); rw [hy] at h2; cases h2
          | inr _ => rfl
        cases hfx_eq : fEmb x with
        | inr _ => simp [hfx_eq] at hfx
        | inl ux' =>
          cases hfy_eq : fEmb y with
          | inl _ => simp [hfy_eq] at hfy
          | inr wy' =>
            let a0 : ℕ := m - 2 - (q0 + (k - 1))
            refine ⟨(a0 : ZMod L), fun t ht hmem => ?_⟩
            obtain ⟨⟨s, r⟩, hsr, hsreq⟩ := mem_image.mp hmem
            rw [mem_product] at hsr
            let j := (k - 1) - t
            obtain ⟨Pj, hPjp, hPjl, _, _⟩ := hpaths j (by omega)
            obtain ⟨Qj, hQjp, hQjl, hQjdisj⟩ := mapWalk Pj
            let Qj' : B.Walk (inl ux') (inr wy') := Qj.copy hfx_eq hfy_eq
            have hdiff_val : (s - r).val = m - 2 - (q0 + j) := by
              rw [hsreq]
              have hcast : ((a0 : ZMod L) + (t : ZMod L)) = ((a0 + t : ℕ) : ZMod L) := by push_cast; rfl
              rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
            have hs_in : s ∈ attS C (inl ux') := by rw [← hfx_eq]; exact hsr.1
            have hr_in : r ∈ attS C (inr wy') := by rw [← hfy_eq]; exact hsr.2
            exact hN2m (c2m_o (by omega) hd (by omega) C Qj'
              (by simpa [Qj'] using hQjp hPjp) (by simp [Qj', hQjl, hPjl]; omega)
              (fun z hz => hQjdisj z (by simpa [Qj'] using hz)) s hs_in r hr_in hdiff_val)
    | inr wx =>
      cases hy : y with
      | inr wy => simp [hx, hy] at hsame
      | inl uy =>
        have hfy : (fEmb y).isLeft := by rw [hfS, hy]; rfl
        have hfx : (fEmb x).isRight := by
          have h1 := hfS x
          cases h : fEmb x with
          | inl _ => exfalso; have h2 := h1.mp (by rw [h]; rfl); rw [hx] at h2; cases h2
          | inr _ => rfl
        cases hfy_eq : fEmb y with
        | inr _ => simp [hfy_eq] at hfy
        | inl uy' =>
          cases hfx_eq : fEmb x with
          | inl _ => simp [hfx_eq] at hfx
          | inr wx' =>
            let b_hi : ℕ := m - 2 - q0
            refine ⟨-((b_hi : ℕ) : ZMod L), fun t ht hmem => ?_⟩
            obtain ⟨⟨s, r⟩, hsr, hsreq⟩ := mem_image.mp hmem
            rw [mem_product] at hsr
            obtain ⟨Pt, hPtp, hPtl, _, _⟩ := hpaths t ht
            obtain ⟨Qt, hQtp, hQtl, hQtdisj⟩ := mapWalk Pt
            let Qt' : B.Walk (inl uy') (inr wx') := (Qt.reverse).copy hfy_eq hfx_eq
            have hdiff_val : (r - s).val = m - 2 - (q0 + t) := by
              have hrs : r - s = -((s - r)) := by abel
              rw [hrs, hsreq]
              have hneg : -(-((b_hi : ℕ) : ZMod L) + (t : ZMod L)) = (((b_hi - t : ℕ) : ZMod L)) := by
                have hle : t ≤ b_hi := by omega
                rw [Nat.cast_sub hle]; abel
              rw [hneg, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
            have hr_in : r ∈ attS C (inl uy') := by rw [← hfy_eq]; exact hsr.2
            have hs_in : s ∈ attS C (inr wx') := by rw [← hfx_eq]; exact hsr.1
            exact hN2m (c2m_o (by omega) hd (by omega) C Qt'
              (by simpa [Qt'] using Walk.IsPath.reverse (hQtp hPtp))
              (by simp [Qt', hQtl, hPtl]; omega)
              (fun z hz => hQtdisj z (by
                have : z ∈ Qt.reverse.support := by simpa [Qt'] using hz
                rwa [Walk.support_reverse, List.mem_reverse] at this))
              r hr_in s hs_in hdiff_val)
def swapGraph {a b : ℕ} (G : SG (Fin a ⊕ Fin b)) : SG (Fin b ⊕ Fin a) :=
  { Adj := fun u v => G.Adj u.swap v.swap
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun _ h => h.ne rfl⟩ }
def CObj.swap {a b m d : ℕ} {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d) :
    CObj (swapGraph B) m d where
  x := C.y
  y := fun i => C.x ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by have := i.isLt; omega)⟩
  hx := C.hy
  hy := fun i j hij => by
    have h1 := Fin.mk.inj (C.hx hij)
    have hi := i.isLt; have hj := j.isLt
    have hL : 0 < m + d := by omega
    have hi' : (i.val + 1) % (m + d) = if i.val + 1 < m + d then i.val + 1 else 0 := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have h1' : i.val + 1 = m + d := by omega
        rw [h1', Nat.mod_self]
    have hj' : (j.val + 1) % (m + d) = if j.val + 1 < m + d then j.val + 1 else 0 := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have h2' : j.val + 1 = m + d := by omega
        rw [h2', Nat.mod_self]
    rw [hi', hj'] at h1; split_ifs at h1 <;> exact Fin.ext (by omega)
  hxy := fun i => C.hyx i
  hyx := fun i => C.hxy ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by have := i.isLt; omega)⟩
lemma attS_swap_card {a b m d : ℕ} [NeZero (m + d)]
    {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d) (v : Fin a ⊕ Fin b) :
    (attS C.swap v.swap).card = (attS C v).card := by
  have hL : 0 < m + d := NeZero.pos (m + d)
  cases v with
  | inl u =>
    change (attS C.swap (inr u)).card = (attS C (inl u)).card
    unfold attS
    congr 1; ext j; simp only [mem_filter, mem_univ, true_and]
    change B.Adj (inr (C.y (zFin j))) (inl u) ↔ B.Adj (inl u) (inr (C.y (zFin j)))
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  | inr w =>
    change (attS C.swap (inl w)).card = (attS C (inr w)).card
    unfold attS
    refine card_bij (fun j _ => j + (1 : ZMod (m + d))) ?_ ?_ ?_
    · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj ⊢
      have hval : zFin (j + (1 : ZMod (m + d))) = ⟨(j.val + 1) % (m + d), Nat.mod_lt _ hL⟩ := by
        apply Fin.ext; dsimp only [zFin]
        have h1 : (1 : ZMod (m + d)).val = 1 % (m + d) := by
          simpa using (ZMod.val_natCast (n := m + d) 1)
        rw [ZMod.val_add, h1, Nat.add_mod_mod]
      rw [hval]
      change B.Adj (inr w) (inl (C.x ⟨(j.val + 1) % (m + d), Nat.mod_lt _ hL⟩)) at hj
      exact hj.symm
    · intro j1 _ j2 _ heq; exact add_right_cancel heq
    · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi
      refine ⟨i - (1 : ZMod (m + d)), mem_filter.mpr ⟨mem_univ _, ?_⟩, sub_add_cancel i 1⟩
      have hval : (⟨((i - (1 : ZMod (m + d))).val + 1) % (m + d), Nat.mod_lt _ hL⟩ : Fin (m + d)) = zFin i := by
        apply Fin.ext; dsimp only [zFin]
        have h1 : (1 : ZMod (m + d)).val = 1 % (m + d) := by
          simpa using (ZMod.val_natCast (n := m + d) 1)
        have h2 : ((i - (1 : ZMod (m + d))) + (1 : ZMod (m + d))).val = i.val := by rw [sub_add_cancel]
        rw [ZMod.val_add, h1, Nat.add_mod_mod] at h2; exact h2
      change B.Adj (inr w) (inl (C.x ⟨((i - (1 : ZMod (m + d))).val + 1) % (m + d), Nat.mod_lt _ hL⟩))
      rw [hval]; exact hi.symm
lemma cfp {a b : ℕ} (G : SG (Fin a ⊕ Fin b))
    (AC : Finset (Fin a)) (YC : Finset (Fin b)) :
    (univ.filter fun p : Fin a × Fin b => G.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin a × Fin b =>
        p.1 ∈ AC ∧ p.2 ∈ YC ∧ G.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b =>
        ((p.1 ∈ AC ∧ p.2 ∉ YC) ∨ (p.1 ∉ AC ∧ p.2 ∈ YC)) ∧
          G.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b =>
        p.1 ∉ AC ∧ p.2 ∉ YC ∧ G.Adj (inl p.1) (inr p.2)).card := by
  let E := univ.filter fun p : Fin a × Fin b => G.Adj (inl p.1) (inr p.2)
  let E1 := univ.filter fun p : Fin a × Fin b =>
    p.1 ∈ AC ∧ p.2 ∈ YC ∧ G.Adj (inl p.1) (inr p.2)
  let E2 := univ.filter fun p : Fin a × Fin b =>
    ((p.1 ∈ AC ∧ p.2 ∉ YC) ∨ (p.1 ∉ AC ∧ p.2 ∈ YC)) ∧ G.Adj (inl p.1) (inr p.2)
  let E3 := univ.filter fun p : Fin a × Fin b =>
    p.1 ∉ AC ∧ p.2 ∉ YC ∧ G.Adj (inl p.1) (inr p.2)
  have h12 : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [E1, E2, mem_filter, mem_univ, true_and] at hp1 hp2
    rcases hp2.1 with ⟨_, h⟩ | ⟨h, _⟩
    · exact h hp1.2.1
    · exact h hp1.1
  have h12_3 : Disjoint (E1 ∪ E2) E3 := by
    rw [Finset.disjoint_left]; intro p hp12 hp3
    simp only [E1, E2, E3, mem_union, mem_filter, mem_univ, true_and] at hp12 hp3
    rcases hp12 with h1 | h2
    · exact hp3.1 h1.1
    · rcases h2.1 with ⟨h, _⟩ | ⟨_, h⟩
      · exact hp3.1 h
      · exact hp3.2.1 h
  have hunion : E = (E1 ∪ E2) ∪ E3 := by
    ext p; simp only [E, E1, E2, E3, mem_union, mem_filter, mem_univ, true_and]
    by_cases h1 : p.1 ∈ AC <;> by_cases h2 : p.2 ∈ YC <;> tauto
  change E.card = E1.card + E2.card + E3.card
  rw [hunion, card_union_of_disjoint h12_3, card_union_of_disjoint h12]
lemma extC {a b k : ℕ} (G : SG (Fin a ⊕ Fin b))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (AC : Finset (Fin a)) (YC : Finset (Fin b))
    (hAC : AC.card = k) (hYC : YC.card = k) :
    k ≤ a ∧ k ≤ b ∧
    ∃ (G' : SG (Fin (a - k) ⊕ Fin (b - k)))
      (f : (Fin (a - k) ⊕ Fin (b - k)) ↪ (Fin a ⊕ Fin b)),
      (∀ u v, G'.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ∧
      (∀ v, (f v).isLeft ↔ v.isLeft) ∧
      (∀ u v, G'.Adj u v ↔ G.Adj (f u) (f v)) ∧
      (∀ x : Fin (a - k), ∃ x0 : Fin a, f (inl x) = inl x0 ∧ x0 ∉ AC) ∧
      (∀ y : Fin (b - k), ∃ y0 : Fin b, f (inr y) = inr y0 ∧ y0 ∉ YC) ∧
      (∀ x0 : Fin a, x0 ∉ AC → ∃ x : Fin (a - k), f (inl x) = inl x0) ∧
      (∀ y0 : Fin b, y0 ∉ YC → ∃ y : Fin (b - k), f (inr y) = inr y0) ∧
      (univ.filter fun p : Fin (a - k) × Fin (b - k) =>
        G'.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin a × Fin b =>
        p.1 ∉ AC ∧ p.2 ∉ YC ∧ G.Adj (inl p.1) (inr p.2)).card := by
  have hka : k ≤ a := by
    calc k = AC.card := hAC.symm
      _ ≤ Fintype.card (Fin a) := card_le_univ _
      _ = a := Fintype.card_fin a
  have hkb : k ≤ b := by
    calc k = YC.card := hYC.symm
      _ ≤ Fintype.card (Fin b) := card_le_univ _
      _ = b := Fintype.card_fin b
  refine ⟨hka, hkb, ?_⟩
  have hAc : ACᶜ.card = a - k := by rw [Finset.card_compl, Fintype.card_fin, hAC]
  have hYc : YCᶜ.card = b - k := by rw [Finset.card_compl, Fintype.card_fin, hYC]
  let eA : Fin (a - k) ≃ {x : Fin a // x ∈ ACᶜ} := (ACᶜ.equivFinOfCardEq hAc).symm
  let eY : Fin (b - k) ≃ {y : Fin b // y ∈ YCᶜ} := (YCᶜ.equivFinOfCardEq hYc).symm
  let f : (Fin (a - k) ⊕ Fin (b - k)) ↪ (Fin a ⊕ Fin b) :=
    { toFun := fun | inl x => inl (eA x).1 | inr y => inr (eY y).1
      inj' := fun u v huv => by
        cases u <;> cases v
        · exact congrArg inl (eA.injective (Subtype.ext (inl.inj huv)))
        · cases huv
        · cases huv
        · exact congrArg inr (eY.injective (Subtype.ext (inr.inj huv))) }
  let G' : SG (Fin (a - k) ⊕ Fin (b - k)) :=
    { Adj := fun u v => G.Adj (f u) (f v)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  refine ⟨G', f, fun u v h => by cases u <;> cases v <;> exact hbip _ _ h,
    fun v => by cases v <;> rfl, fun _ _ => Iff.rfl,
    fun x => ⟨(eA x).1, rfl, mem_compl.mp (eA x).2⟩,
    fun y => ⟨(eY y).1, rfl, mem_compl.mp (eY y).2⟩,
    fun x0 hx0 => ⟨eA.symm ⟨x0, mem_compl.mpr hx0⟩, congrArg inl (congrArg Subtype.val (eA.apply_symm_apply _))⟩,
    fun y0 hy0 => ⟨eY.symm ⟨y0, mem_compl.mpr hy0⟩, congrArg inr (congrArg Subtype.val (eY.apply_symm_apply _))⟩, ?_⟩
  refine card_bij (fun p _ => ((eA p.1).1, (eY p.2).1)) ?_ ?_ ?_
  · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨mem_compl.mp (eA p.1).2, mem_compl.mp (eY p.2).2, hp⟩
  · intro p1 _ p2 _ heq
    exact Prod.ext (eA.injective (Subtype.ext (congrArg Prod.fst heq)))
      (eY.injective (Subtype.ext (congrArg Prod.snd heq)))
  · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq
    refine ⟨(eA.symm ⟨q.1, mem_compl.mpr hq.1⟩, eY.symm ⟨q.2, mem_compl.mpr hq.2.1⟩), ?_, ?_⟩
    · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change G.Adj (inl (eA (eA.symm ⟨q.1, mem_compl.mpr hq.1⟩)).1)
        (inr (eY (eY.symm ⟨q.2, mem_compl.mpr hq.2.1⟩)).1)
      rw [eA.apply_symm_apply, eY.apply_symm_apply]; exact hq.2.2
    · exact Prod.ext (congrArg Subtype.val (eA.apply_symm_apply _)) (congrArg Subtype.val (eY.apply_symm_apply _))
lemma sa_cr {a b aR bR m d : ℕ} [NeZero (m + d)]
    {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d)
    (f : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (AL : Finset (Fin a)) (YR : Finset (Fin b))
    (hdisjL : Disjoint AL C.lSet) (hdisjR : Disjoint YR C.rSet)
    (hAL_sub : ∀ x : Fin aR, ∃ x0 : Fin a, f (inl x) = inl x0 ∧ x0 ∈ AL)
    (hYR_sub : ∀ y : Fin bR, ∃ y0 : Fin b, f (inr y) = inr y0 ∧ y0 ∈ YR)
    (hAL_surj : ∀ x0 ∈ AL, ∃ x : Fin aR, f (inl x) = inl x0)
    (hYR_surj : ∀ y0 ∈ YR, ∃ y : Fin bR, f (inr y) = inr y0) :
    (∑ v : Fin aR ⊕ Fin bR, (attS C (f v)).card) =
      (univ.filter fun p : Fin a × Fin b =>
        ((p.1 ∈ C.lSet ∧ p.2 ∈ YR) ∨ (p.1 ∈ AL ∧ p.2 ∈ C.rSet)) ∧
          B.Adj (inl p.1) (inr p.2)).card := by
  let E1 := univ.filter fun p : Fin a × Fin b => p.1 ∈ C.lSet ∧ p.2 ∈ YR ∧ B.Adj (inl p.1) (inr p.2)
  let E2 := univ.filter fun p : Fin a × Fin b => p.1 ∈ AL ∧ p.2 ∈ C.rSet ∧ B.Adj (inl p.1) (inr p.2)
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [E1, E2, mem_filter, mem_univ, true_and] at hp1 hp2
    exact Finset.disjoint_left.mp hdisjL hp2.1 hp1.1
  have hun : (univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ C.lSet ∧ p.2 ∈ YR) ∨ (p.1 ∈ AL ∧ p.2 ∈ C.rSet)) ∧
        B.Adj (inl p.1) (inr p.2)) = E1 ∪ E2 := by
    ext p; simp only [E1, E2, mem_union, mem_filter, mem_univ, true_and]; tauto
  rw [hun, card_union_of_disjoint hdisj, Fintype.sum_sum_type]
  have hL_sum : (∑ x : Fin aR, (attS C (f (inl x))).card) = E2.card := by
    let gL : Fin aR → Fin a := fun x => choose (hAL_sub x)
    have hgL_eq : ∀ x, f (inl x) = inl (gL x) := fun x => (choose_spec (hAL_sub x)).1
    have hgL_mem : ∀ x, gL x ∈ AL := fun x => (choose_spec (hAL_sub x)).2
    have hE2_eq : E2 = univ.biUnion (fun x : Fin aR =>
        (attS C (f (inl x))).image (fun j : ZMod (m + d) => (gL x, C.y (zFin j)))) := by
      ext ⟨u, v⟩; simp only [E2, mem_filter, mem_univ, true_and, mem_biUnion, mem_image]
      constructor
      · rintro ⟨huAL, hvC, hadj⟩
        obtain ⟨x, hfx⟩ := hAL_surj u huAL
        obtain ⟨j, _, rfl⟩ := mem_image.mp hvC
        have hgx : gL x = u := inl.inj ((hgL_eq x).symm.trans hfx)
        refine ⟨x, (j.val : ZMod (m + d)), ?_, ?_⟩
        · rw [hfx]; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          have hz : zFin (j.val : ZMod (m + d)) = j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
          rw [hz]; exact hadj
        · have hz : zFin (j.val : ZMod (m + d)) = j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
          rw [hgx, hz]
      · rintro ⟨x, j, hj, hpair⟩
        rw [hgL_eq x] at hj
        have hu : gL x = u := congrArg Prod.fst hpair
        have hv : C.y (zFin j) = v := congrArg Prod.snd hpair
        subst hu; subst hv
        exact ⟨hgL_mem x, mem_image_of_mem _ (mem_univ _), (mem_filter.mp hj).2⟩
    rw [hE2_eq, card_biUnion]
    · refine sum_congr rfl fun x _ => (card_image_of_injective _ fun j1 j2 h => zFin_injective (C.hy (congrArg Prod.snd h))).symm
    · intro x1 _ x2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      obtain ⟨j1, _, rfl⟩ := mem_image.mp hp1
      obtain ⟨j2, _, h2⟩ := mem_image.mp hp2
      have hfst : gL x1 = gL x2 := (congrArg Prod.fst h2).symm
      exact hne (inl.inj (f.injective (by rw [hgL_eq x1, hgL_eq x2, hfst])))
  have hR_sum : (∑ y : Fin bR, (attS C (f (inr y))).card) = E1.card := by
    let gR : Fin bR → Fin b := fun y => choose (hYR_sub y)
    have hgR_eq : ∀ y, f (inr y) = inr (gR y) := fun y => (choose_spec (hYR_sub y)).1
    have hgR_mem : ∀ y, gR y ∈ YR := fun y => (choose_spec (hYR_sub y)).2
    have hE1_eq : E1 = univ.biUnion (fun y : Fin bR =>
        (attS C (f (inr y))).image (fun i : ZMod (m + d) => (C.x (zFin i), gR y))) := by
      ext ⟨u, v⟩; simp only [E1, mem_filter, mem_univ, true_and, mem_biUnion, mem_image]
      constructor
      · rintro ⟨huC, hvYR, hadj⟩
        obtain ⟨y, hfy⟩ := hYR_surj v hvYR
        obtain ⟨i, _, rfl⟩ := mem_image.mp huC
        have hgy : gR y = v := inr.inj ((hgR_eq y).symm.trans hfy)
        refine ⟨y, (i.val : ZMod (m + d)), ?_, ?_⟩
        · rw [hfy]; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          have hz : zFin (i.val : ZMod (m + d)) = i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
          rw [hz]; exact hadj
        · have hz : zFin (i.val : ZMod (m + d)) = i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
          rw [hgy, hz]
      · rintro ⟨y, i, hi, hpair⟩
        rw [hgR_eq y] at hi
        have hu : C.x (zFin i) = u := congrArg Prod.fst hpair
        have hv : gR y = v := congrArg Prod.snd hpair
        subst hu; subst hv
        exact ⟨mem_image_of_mem _ (mem_univ _), hgR_mem y, (mem_filter.mp hi).2⟩
    rw [hE1_eq, card_biUnion]
    · refine sum_congr rfl fun y _ => (card_image_of_injective _ fun i1 i2 h => zFin_injective (C.hx (congrArg Prod.fst h))).symm
    · intro y1 _ y2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      obtain ⟨i1, _, rfl⟩ := mem_image.mp hp1
      obtain ⟨i2, _, h2⟩ := mem_image.mp hp2
      have hsnd : gR y1 = gR y2 := (congrArg Prod.snd h2).symm
      exact hne (inr.inj (f.injective (by rw [hgR_eq y1, hgR_eq y2, hsnd])))
  omega
noncomputable def liftC {a b a' b' m d : ℕ}
    {B : SG (Fin a ⊕ Fin b)} {G' : SG (Fin a' ⊕ Fin b')}
    (f : (Fin a' ⊕ Fin b') ↪ (Fin a ⊕ Fin b))
    (hfAdj : ∀ u v, G'.Adj u v → B.Adj (f u) (f v))
    (hfL : ∀ x : Fin a', ∃ x0 : Fin a, f (inl x) = inl x0)
    (hfR : ∀ y : Fin b', ∃ y0 : Fin b, f (inr y) = inr y0)
    (C : CObj G' m d) : CObj B m d where
  x := fun i => choose (hfL (C.x i))
  y := fun j => choose (hfR (C.y j))
  hx := fun i j hij => C.hx (inl.inj (f.injective (by
    dsimp only at hij
    rw [choose_spec (hfL (C.x i)), choose_spec (hfL (C.x j)), hij])))
  hy := fun i j hij => C.hy (inr.inj (f.injective (by
    dsimp only at hij
    rw [choose_spec (hfR (C.y i)), choose_spec (hfR (C.y j)), hij])))
  hxy := fun i => by
    have h := hfAdj _ _ (C.hxy i)
    rwa [choose_spec (hfL (C.x i)), choose_spec (hfR (C.y i))] at h
  hyx := fun i => by
    have h := hfAdj _ _ (C.hyx i)
    rwa [choose_spec (hfR (C.y i)), choose_spec (hfL (C.x _))] at h
lemma ed_r2 {a b : ℕ} (B : SG (Fin a ⊕ Fin b))
    (A1 A2 : Finset (Fin a)) (Y1 Y2 : Finset (Fin b))
    (hA12 : Disjoint A1 A2) (hY12 : Disjoint Y1 Y2) :
    (univ.filter fun p : Fin a × Fin b => B.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ A1 ∧ p.2 ∈ Y1 ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ A2 ∧ p.2 ∈ Y2 ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∈ Y2) ∨ (p.1 ∈ A2 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∉ Y1 ∪ Y2) ∨ (p.1 ∉ A1 ∪ A2 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 ∧ p.2 ∉ Y1 ∪ Y2) ∨ (p.1 ∉ A1 ∪ A2 ∧ p.2 ∈ Y2)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => p.1 ∉ A1 ∪ A2 ∧ p.2 ∉ Y1 ∪ Y2 ∧ B.Adj (inl p.1) (inr p.2)).card := by
  let E := univ.filter fun p : Fin a × Fin b => B.Adj (inl p.1) (inr p.2)
  let c : Fin a × Fin b → Fin 6 := fun p =>
    if p.1 ∈ A1 ∧ p.2 ∈ Y1 then 0
    else if p.1 ∈ A2 ∧ p.2 ∈ Y2 then 1
    else if (p.1 ∈ A1 ∧ p.2 ∈ Y2) ∨ (p.1 ∈ A2 ∧ p.2 ∈ Y1) then 2
    else if (p.1 ∈ A1 ∧ p.2 ∉ Y1 ∪ Y2) ∨ (p.1 ∉ A1 ∪ A2 ∧ p.2 ∈ Y1) then 3
    else if (p.1 ∈ A2 ∧ p.2 ∉ Y1 ∪ Y2) ∨ (p.1 ∉ A1 ∪ A2 ∧ p.2 ∈ Y2) then 4
    else 5
  have hsum : E.card = ∑ i : Fin 6, (E.filter fun p => c p = i).card := by
    rw [← card_biUnion]
    · congr 1; ext p; simp [mem_biUnion]
    · intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      exact hij ((mem_filter.mp hp1).2.symm.trans (mem_filter.mp hp2).2)
  rw [hsum, Fin.sum_univ_six]
  have h0 : E.filter (fun p => c p = 0) = univ.filter (fun p => p.1 ∈ A1 ∧ p.2 ∈ Y1 ∧ B.Adj (inl p.1) (inr p.2)) := by
    ext p; simp only [E, c, mem_filter, mem_univ, true_and]
    split_ifs <;> simp_all
  have h1 : E.filter (fun p => c p = 1) = univ.filter (fun p => p.1 ∈ A2 ∧ p.2 ∈ Y2 ∧ B.Adj (inl p.1) (inr p.2)) := by
    ext p; simp only [E, c, mem_filter, mem_univ, true_and]
    have ha := Finset.disjoint_left.mp hA12; have hy := Finset.disjoint_left.mp hY12
    split_ifs <;> simp_all; all_goals tauto
  have h2 : E.filter (fun p => c p = 2) = univ.filter (fun p => ((p.1 ∈ A1 ∧ p.2 ∈ Y2) ∨ (p.1 ∈ A2 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)) := by
    ext p; simp only [E, c, mem_filter, mem_univ, true_and]
    have ha := Finset.disjoint_left.mp hA12; have hy := Finset.disjoint_left.mp hY12
    split_ifs <;> simp_all; all_goals tauto
  have h3 : E.filter (fun p => c p = 3) = univ.filter (fun p => ((p.1 ∈ A1 ∧ p.2 ∉ Y1 ∪ Y2) ∨ (p.1 ∉ A1 ∪ A2 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)) := by
    ext p; simp only [E, c, mem_filter, mem_univ, true_and, mem_union, not_or]
    have ha := Finset.disjoint_left.mp hA12; have hy := Finset.disjoint_left.mp hY12
    split_ifs <;> simp_all; all_goals tauto
  have h4 : E.filter (fun p => c p = 4) = univ.filter (fun p => ((p.1 ∈ A2 ∧ p.2 ∉ Y1 ∪ Y2) ∨ (p.1 ∉ A1 ∪ A2 ∧ p.2 ∈ Y2)) ∧ B.Adj (inl p.1) (inr p.2)) := by
    ext p; simp only [E, c, mem_filter, mem_univ, true_and, mem_union, not_or]
    have ha := Finset.disjoint_left.mp hA12; have hy := Finset.disjoint_left.mp hY12
    split_ifs <;> simp_all; all_goals tauto
  have h5 : E.filter (fun p => c p = 5) = univ.filter (fun p => p.1 ∉ A1 ∪ A2 ∧ p.2 ∉ Y1 ∪ Y2 ∧ B.Adj (inl p.1) (inr p.2)) := by
    ext p; simp only [E, c, mem_filter, mem_univ, true_and, mem_union, not_or]
    have ha := Finset.disjoint_left.mp hA12; have hy := Finset.disjoint_left.mp hY12
    split_ifs <;> simp_all; all_goals tauto
  rw [h0, h1, h2, h3, h4, h5]
lemma ed_r3 {a b : ℕ} (B : SG (Fin a ⊕ Fin b))
    (A1 A2 A3 : Finset (Fin a)) (Y1 Y2 Y3 : Finset (Fin b))
    (hA12 : Disjoint A1 A2) (hA13 : Disjoint A1 A3) (hA23 : Disjoint A2 A3)
    (hY12 : Disjoint Y1 Y2) (hY13 : Disjoint Y1 Y3) (hY23 : Disjoint Y2 Y3) :
    (univ.filter fun p : Fin a × Fin b => B.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ A1 ∧ p.2 ∈ Y1 ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ A2 ∧ p.2 ∈ Y2 ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ A3 ∧ p.2 ∈ Y3 ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∈ Y2) ∨ (p.1 ∈ A2 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∈ Y3) ∨ (p.1 ∈ A3 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 ∧ p.2 ∈ Y3) ∨ (p.1 ∈ A3 ∧ p.2 ∈ Y2)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y2)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A3 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y3)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3 ∧ B.Adj (inl p.1) (inr p.2)).card := by
  have h1 := cfp B (A1 ∪ A2 ∪ A3) (Y1 ∪ Y2 ∪ Y3)
  have hsplit_eq : ∀ (S A B' : Finset (Fin a × Fin b)),
      (∀ p, p ∈ S ↔ p ∈ A ∨ p ∈ B') → (∀ p, ¬ (p ∈ A ∧ p ∈ B')) → S.card = A.card + B'.card := by
    intro S A B' hS hD
    rw [← card_union_of_disjoint (Finset.disjoint_left.mpr fun p ha hb => hD p ⟨ha, hb⟩)]
    congr 1; ext p; simp only [mem_union, hS]
  have ha12 := Finset.disjoint_left.mp hA12; have ha13 := Finset.disjoint_left.mp hA13; have ha23 := Finset.disjoint_left.mp hA23
  have hy12 := Finset.disjoint_left.mp hY12; have hy13 := Finset.disjoint_left.mp hY13; have hy23 := Finset.disjoint_left.mp hY23
  have h_in_eq : (univ.filter fun p : Fin a × Fin b =>
      p.1 ∈ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y1 ∪ Y2 ∪ Y3 ∧ B.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ A1 ∧ p.2 ∈ Y1 ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ A2 ∧ p.2 ∈ Y2 ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => p.1 ∈ A3 ∧ p.2 ∈ Y3 ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∈ Y2) ∨ (p.1 ∈ A2 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∈ Y3) ∨ (p.1 ∈ A3 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 ∧ p.2 ∈ Y3) ∨ (p.1 ∈ A3 ∧ p.2 ∈ Y2)) ∧ B.Adj (inl p.1) (inr p.2)).card := by
    let S0 := univ.filter fun p : Fin a × Fin b => p.1 ∈ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y1 ∪ Y2 ∪ Y3 ∧ B.Adj (inl p.1) (inr p.2)
    let P1 := univ.filter fun p : Fin a × Fin b => p.1 ∈ A1 ∧ p.2 ∈ Y1 ∧ B.Adj (inl p.1) (inr p.2)
    let P2 := univ.filter fun p : Fin a × Fin b => p.1 ∈ A2 ∧ p.2 ∈ Y2 ∧ B.Adj (inl p.1) (inr p.2)
    let P3 := univ.filter fun p : Fin a × Fin b => p.1 ∈ A3 ∧ p.2 ∈ Y3 ∧ B.Adj (inl p.1) (inr p.2)
    let P12 := univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∈ Y2) ∨ (p.1 ∈ A2 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)
    let P13 := univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∈ Y3) ∨ (p.1 ∈ A3 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)
    let P23 := univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 ∧ p.2 ∈ Y3) ∨ (p.1 ∈ A3 ∧ p.2 ∈ Y2)) ∧ B.Adj (inl p.1) (inr p.2)
    have s1 := hsplit_eq S0 P1 (P2 ∪ P3 ∪ P12 ∪ P13 ∪ P23)
      (fun p => by
        simp only [S0, P1, P2, P3, P12, P13, P23, mem_union, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨(h1 | h2) | h3, (y1 | y2) | y3, hadj⟩
          · exact Or.inl ⟨h1, y1, hadj⟩
          · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨Or.inl ⟨h1, y2⟩, hadj⟩)))
          · exact Or.inr (Or.inl (Or.inr ⟨Or.inl ⟨h1, y3⟩, hadj⟩))
          · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨Or.inr ⟨h2, y1⟩, hadj⟩)))
          · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl ⟨h2, y2, hadj⟩))))
          · exact Or.inr (Or.inr ⟨Or.inl ⟨h2, y3⟩, hadj⟩)
          · exact Or.inr (Or.inl (Or.inr ⟨Or.inr ⟨h3, y1⟩, hadj⟩))
          · exact Or.inr (Or.inr ⟨Or.inr ⟨h3, y2⟩, hadj⟩)
          · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr ⟨h3, y3, hadj⟩))))
        · rintro (⟨h1, y1, hadj⟩ | ((((⟨h2, y2, hadj⟩ | ⟨h3, y3, hadj⟩) | ⟨⟨h1, y2⟩ | ⟨h2, y1⟩, hadj⟩) | ⟨⟨h1, y3⟩ | ⟨h3, y1⟩, hadj⟩) | ⟨⟨h2, y3⟩ | ⟨h3, y2⟩, hadj⟩))
          · exact ⟨Or.inl (Or.inl h1), Or.inl (Or.inl y1), hadj⟩
          · exact ⟨Or.inl (Or.inr h2), Or.inl (Or.inr y2), hadj⟩
          · exact ⟨Or.inr h3, Or.inr y3, hadj⟩
          · exact ⟨Or.inl (Or.inl h1), Or.inl (Or.inr y2), hadj⟩
          · exact ⟨Or.inl (Or.inr h2), Or.inl (Or.inl y1), hadj⟩
          · exact ⟨Or.inl (Or.inl h1), Or.inr y3, hadj⟩
          · exact ⟨Or.inr h3, Or.inl (Or.inl y1), hadj⟩
          · exact ⟨Or.inl (Or.inr h2), Or.inr y3, hadj⟩
          · exact ⟨Or.inr h3, Or.inl (Or.inr y2), hadj⟩)
      (fun p ⟨h1, hr⟩ => by
        simp only [P1, P2, P3, P12, P13, P23, mem_union, mem_filter, mem_univ, true_and] at h1 hr
        rcases hr with ((((⟨h, _⟩ | ⟨h, _⟩) | ⟨⟨_, h⟩ | ⟨h, _⟩, _⟩) | ⟨⟨_, h⟩ | ⟨h, _⟩, _⟩) | ⟨⟨h, _⟩ | ⟨h, _⟩, _⟩)
        · exact ha12 h1.1 h
        · exact ha13 h1.1 h
        · exact hy12 h1.2.1 h
        · exact ha12 h1.1 h
        · exact hy13 h1.2.1 h
        · exact ha13 h1.1 h
        · exact ha12 h1.1 h
        · exact ha13 h1.1 h)
    have s2 := hsplit_eq (P2 ∪ P3 ∪ P12 ∪ P13 ∪ P23) P2 (P3 ∪ P12 ∪ P13 ∪ P23)
      (fun p => by simp only [mem_union]; tauto)
      (fun p ⟨h1, hr⟩ => by
        simp only [P2, P3, P12, P13, P23, mem_union, mem_filter, mem_univ, true_and] at h1 hr
        rcases hr with (((⟨h, _⟩ | ⟨⟨h, _⟩ | ⟨_, h⟩, _⟩) | ⟨⟨h, _⟩ | ⟨h, _⟩, _⟩) | ⟨⟨_, h⟩ | ⟨h, _⟩, _⟩)
        · exact ha23 h1.1 h
        · exact ha12 h h1.1
        · exact hy12 h h1.2.1
        · exact ha12 h h1.1
        · exact ha23 h1.1 h
        · exact hy23 h1.2.1 h
        · exact ha23 h1.1 h)
    have s3 := hsplit_eq (P3 ∪ P12 ∪ P13 ∪ P23) P3 (P12 ∪ P13 ∪ P23)
      (fun p => by simp only [mem_union]; tauto)
      (fun p ⟨h1, hr⟩ => by
        simp only [P3, P12, P13, P23, mem_union, mem_filter, mem_univ, true_and] at h1 hr
        rcases hr with ((⟨⟨h, _⟩ | ⟨h, _⟩, _⟩ | ⟨⟨h, _⟩ | ⟨_, h⟩, _⟩) | ⟨⟨h, _⟩ | ⟨_, h⟩, _⟩)
        · exact ha13 h h1.1
        · exact ha23 h h1.1
        · exact ha13 h h1.1
        · exact hy13 h h1.2.1
        · exact ha23 h h1.1
        · exact hy23 h h1.2.1)
    have s4 := hsplit_eq (P12 ∪ P13 ∪ P23) P12 (P13 ∪ P23)
      (fun p => by simp only [mem_union]; tauto)
      (fun p ⟨hl, hr⟩ => by
        simp only [P12, P13, P23, mem_union, mem_filter, mem_univ, true_and] at hl hr
        rcases hl.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hr with ⟨⟨_, h⟩ | ⟨h, _⟩, _⟩ | ⟨⟨_, h⟩ | ⟨h, _⟩, _⟩
        · exact hy23 h2 h
        · exact ha13 h1 h
        · exact hy23 h2 h
        · exact ha13 h1 h
        · exact hy13 h2 h
        · exact ha23 h1 h
        · exact hy13 h2 h
        · exact ha23 h1 h)
    have s5 := hsplit_eq (P13 ∪ P23) P13 P23
      (fun p => by simp only [mem_union])
      (fun p ⟨hl, hr⟩ => by
        simp only [P13, P23, mem_filter, mem_univ, true_and] at hl hr
        rcases hl.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hr.1 with ⟨h, _⟩ | ⟨_, h⟩
        · exact ha12 h1 h
        · exact hy23 h h2
        · exact ha23 h h1
        · exact hy12 h2 h)
    change S0.card = P1.card + P2.card + P3.card + P12.card + P13.card + P23.card
    omega
  have h_cr_eq : (univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ A1 ∪ A2 ∪ A3 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y1 ∪ Y2 ∪ Y3)) ∧
        B.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y2)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A3 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y3)) ∧ B.Adj (inl p.1) (inr p.2)).card := by
    let C0 := univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ A1 ∪ A2 ∪ A3 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y1 ∪ Y2 ∪ Y3)) ∧ B.Adj (inl p.1) (inr p.2)
    let C1' := univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A1 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y1)) ∧ B.Adj (inl p.1) (inr p.2)
    let C2' := univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A2 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y2)) ∧ B.Adj (inl p.1) (inr p.2)
    let C3' := univ.filter fun p : Fin a × Fin b => ((p.1 ∈ A3 ∧ p.2 ∉ Y1 ∪ Y2 ∪ Y3) ∨ (p.1 ∉ A1 ∪ A2 ∪ A3 ∧ p.2 ∈ Y3)) ∧ B.Adj (inl p.1) (inr p.2)
    have t1 := hsplit_eq C0 C1' (C2' ∪ C3')
      (fun p => by
        simp only [C0, C1', C2', C3', mem_union, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨⟨ha, hy⟩ | ⟨ha, hy⟩, hadj⟩
          · rcases ha with (h1 | h2) | h3
            · exact Or.inl ⟨Or.inl ⟨h1, hy⟩, hadj⟩
            · exact Or.inr (Or.inl ⟨Or.inl ⟨h2, hy⟩, hadj⟩)
            · exact Or.inr (Or.inr ⟨Or.inl ⟨h3, hy⟩, hadj⟩)
          · rcases hy with (h1 | h2) | h3
            · exact Or.inl ⟨Or.inr ⟨ha, h1⟩, hadj⟩
            · exact Or.inr (Or.inl ⟨Or.inr ⟨ha, h2⟩, hadj⟩)
            · exact Or.inr (Or.inr ⟨Or.inr ⟨ha, h3⟩, hadj⟩)
        · rintro (⟨⟨h1, hy⟩ | ⟨ha, h1⟩, hadj⟩ | (⟨⟨h2, hy⟩ | ⟨ha, h2⟩, hadj⟩ | ⟨⟨h3, hy⟩ | ⟨ha, h3⟩, hadj⟩))
          · exact ⟨Or.inl ⟨Or.inl (Or.inl h1), hy⟩, hadj⟩
          · exact ⟨Or.inr ⟨ha, Or.inl (Or.inl h1)⟩, hadj⟩
          · exact ⟨Or.inl ⟨Or.inl (Or.inr h2), hy⟩, hadj⟩
          · exact ⟨Or.inr ⟨ha, Or.inl (Or.inr h2)⟩, hadj⟩
          · exact ⟨Or.inl ⟨Or.inr h3, hy⟩, hadj⟩
          · exact ⟨Or.inr ⟨ha, Or.inr h3⟩, hadj⟩)
      (fun p ⟨hl, hr⟩ => by
        simp only [C1', C2', C3', mem_union, mem_filter, mem_univ, true_and] at hl hr
        rcases hl.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hr with ⟨⟨h, _⟩ | ⟨_, h⟩, _⟩ | ⟨⟨h, _⟩ | ⟨_, h⟩, _⟩
        · exact ha12 h1 h
        · exact h2 (Or.inl (Or.inr h))
        · exact ha13 h1 h
        · exact h2 (Or.inr h)
        · exact h1 (Or.inl (Or.inr h))
        · exact hy12 h2 h
        · exact h1 (Or.inr h)
        · exact hy13 h2 h)
    have t2 := hsplit_eq (C2' ∪ C3') C2' C3'
      (fun p => by simp only [mem_union])
      (fun p ⟨hl, hr⟩ => by
        simp only [C2', C3', mem_filter, mem_univ, true_and] at hl hr
        rcases hl.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hr.1 with ⟨h, _⟩ | ⟨_, h⟩
        · exact ha23 h1 h
        · exact h2 (mem_union_right _ h)
        · exact h1 (mem_union_right _ h)
        · exact hy23 h2 h)
    change C0.card = C1'.card + C2'.card + C3'.card
    omega
  omega

/- Auxiliary lemmas for H1 SetupEngines -/

lemma swapGraph_bip {a b : ℕ} {G : SG (Fin a ⊕ Fin b)}
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) :
    ∀ u v, (swapGraph G).Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
  intro u v huv
  have h := hbip u.swap v.swap huv
  cases u <;> cases v <;> simpa using h

lemma swapGraph_copy {a b : ℕ} {G : SG (Fin a ⊕ Fin b)} :
    swapGraph G ⊑ G :=
  ⟨⟨⟨Sum.swap, fun h => h⟩, fun u v h => by
    change u.swap = v.swap at h
    cases u <;> cases v <;> simp_all⟩⟩

lemma attS_zmod_forb {a b m d : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d)
    (v : Fin a ⊕ Fin b) (hv : ¬ inC C v)
    (hnoMid : ∀ k : ℕ, m ≤ k → k < m + d →
      ¬ (cG (2 * k) ⊑ B.induce {z | inC C z ∨ z = v})) :
    letI : NeZero (m + d) := ⟨by omega⟩
    ∀ x ∈ attS C v, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 →
      x + (t : ZMod (m + d)) ∉ attS C v := by
  letI : NeZero (m + d) := ⟨by omega⟩
  intro x hx t ht2 htd
  have h1 := attS_forb_step hm hd C v hv hnoMid x hx t ht2 htd
  have heq : x + (t : ZMod (m + d)) = (((x.val + t) % (m + d) : ℕ) : ZMod (m + d)) := by
    rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]
  rwa [heq]

lemma attS_card_le_dCSharp {a b m d : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (hCC : CrossAndChordEngines) {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d)
    (v : Fin a ⊕ Fin b) (hv : ¬ inC C v)
    (hnoMid : ∀ k : ℕ, m ≤ k → k < m + d →
      ¬ (cG (2 * k) ⊑ B.induce {z | inC C z ∨ z = v})) :
    letI : NeZero (m + d) := ⟨by omega⟩
    (attS C v).card ≤ dCSharp m d := by
  letI : NeZero (m + d) := ⟨by omega⟩
  exact hCC.1 m d hm hd (attS C v) (attS_zmod_forb hm hd C v hv hnoMid)

lemma eC_swap_eq {a b m d : ℕ} {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d) :
    (univ.filter fun p : Fin b × Fin a =>
      p.1 ∈ C.swap.lSet ∧ p.2 ∈ C.swap.rSet ∧ (swapGraph B).Adj (inl p.1) (inr p.2)).card =
    (univ.filter fun p : Fin a × Fin b =>
      p.1 ∈ C.lSet ∧ p.2 ∈ C.rSet ∧ B.Adj (inl p.1) (inr p.2)).card := by
  have hL_eq : C.swap.lSet = C.rSet := rfl
  have hR_eq : C.swap.rSet = C.lSet := by
    ext x; simp only [CObj.rSet, CObj.lSet, CObj.swap, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩
      have hL : 0 < m + d := by have := i.isLt; omega
      let j : Fin (m + d) := ⟨(i.val + (m + d) - 1) % (m + d), Nat.mod_lt _ hL⟩
      refine ⟨j, ?_⟩
      congr 1; apply Fin.ext; dsimp only [j]
      have hi := i.isLt
      by_cases hi0 : i.val = 0
      · have h1 : (0 + (m + d) - 1) % (m + d) = m + d - 1 := by
          rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        simp only [hi0, h1]
        have h2 : m + d - 1 + 1 = m + d := by omega
        rw [h2, Nat.mod_self]
      · have h1 : (i.val + (m + d) - 1) % (m + d) = i.val - 1 := by
          have : i.val + (m + d) - 1 = (i.val - 1) + (m + d) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        have h2 : i.val - 1 + 1 = i.val := by omega
        rw [h2, Nat.mod_eq_of_lt hi]
  refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢
    rw [hL_eq] at hp; rw [hR_eq] at hp
    exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
  · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq
    refine ⟨(q.2, q.1), ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and, hL_eq, hR_eq]
    exact ⟨hq.2.1, hq.1, hq.2.2.symm⟩

lemma eC_le_validEC_left {a b m d : ℕ} {eCB : ℕ → ℕ → ℕ → ℕ}
    (hm : 5 ≤ m) (hd1 : 1 ≤ d) (hd_hi : d ≤ 2 * m - 2)
    (hVEC : ValidECBound eCB m) {B : SG (Fin a ⊕ Fin b)}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (C : CObj B m d)
    (u0 : Fin a) (hu0 : u0 ∉ C.lSet)
    (hnoMid : ∀ k : ℕ, m ≤ k → k < m + d →
      ¬ (cG (2 * k) ⊑ B.induce {z | inC C z ∨ z = inl u0})) :
    letI : NeZero (m + d) := ⟨by omega⟩
    (univ.filter fun p : Fin a × Fin b =>
      p.1 ∈ C.lSet ∧ p.2 ∈ C.rSet ∧ B.Adj (inl p.1) (inr p.2)).card ≤
    eCB m d (attS C (inl u0)).card := by
  letI : NeZero (m + d) := ⟨by omega⟩
  let L := m + d
  let fL : Fin (L + 1) → Fin a := fun i =>
    if hi : i.val < L then C.x ⟨i.val, hi⟩ else u0
  have hfL : Function.Injective fL := by
    intro i j hij
    dsimp only [fL] at hij
    by_cases hi : i.val < L <;> by_cases hj : j.val < L
    · rw [dif_pos hi, dif_pos hj] at hij
      exact Fin.ext (Fin.mk.inj (C.hx hij))
    · rw [dif_pos hi, dif_neg hj] at hij
      exact absurd (hij ▸ mem_image_of_mem C.x (mem_univ _)) hu0
    · rw [dif_neg hi, dif_pos hj] at hij
      exact absurd (hij.symm ▸ mem_image_of_mem C.x (mem_univ _)) hu0
    · exact Fin.ext (by omega)
  let G := pbB B fL C.y hfL C.hy
  have hG_bip := pbB_b B hBp fL C.y hfL C.hy
  have hG_copy : G ⊑ B.induce {z | inC C z ∨ z = inl u0} := by
    refine ⟨⟨⟨fun z => match z with
      | inl i => ⟨inl (fL i), by
          dsimp only [fL]; split_ifs with hi
          · exact Or.inl (mem_image_of_mem C.x (mem_univ _))
          · exact Or.inr rfl⟩
      | inr j => ⟨inr (C.y j), Or.inl (mem_image_of_mem C.y (mem_univ _))⟩,
      fun {u v} h => by cases u <;> cases v <;> exact h⟩, ?_⟩⟩
    intro u v huv; cases u <;> cases v
    · exact congrArg inl (hfL (inl.inj (congrArg Subtype.val huv)))
    · cases congrArg Subtype.val huv
    · cases congrArg Subtype.val huv
    · exact congrArg inr (C.hy (inr.inj (congrArg Subtype.val huv)))
  have hG_noMid : ∀ k : ℕ, m ≤ k → k < L → ¬ (cG (2 * k) ⊑ G) :=
    fun k hk1 hk2 h => hnoMid k hk1 hk2 (h.trans hG_copy)
  have hG_xy : ∀ i : Fin L, G.Adj (inl ⟨i.val, by omega⟩) (inr i) := by
    intro i
    show B.Adj (inl (fL ⟨i.val, by omega⟩)) (inr (C.y i))
    dsimp only [fL]; rw [dif_pos i.isLt]; exact C.hxy i
  have hG_yx : ∀ i : Fin L, G.Adj (inr i)
      (inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩) := by
    intro i
    show B.Adj (inr (C.y i)) (inl (fL ⟨(i.val + 1) % L, _⟩))
    have hlt := Nat.mod_lt (i.val + 1) (by omega : 0 < L)
    dsimp only [fL]; rw [dif_pos hlt]; exact C.hyx i
  have hS_eq : (univ.filter fun j : Fin L => G.Adj (inl ⟨L, by omega⟩) (inr j)).card =
      (attS C (inl u0)).card := by
    dsimp only [attS]
    refine card_bij (fun j _ => (j.val : ZMod L)) ?_ ?_ ?_
    · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj ⊢
      have hz : zFin (j.val : ZMod L) = j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
      rw [hz]
      change B.Adj (inl (fL ⟨L, by omega⟩)) (inr (C.y j)) at hj
      dsimp only [fL] at hj; rw [dif_neg (by omega)] at hj; exact hj
    · intro j1 _ j2 _ h
      have h1 := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt j1.isLt, ZMod.val_natCast_of_lt j2.isLt] at h1
      exact Fin.ext h1
    · intro z hz; simp only [mem_filter, mem_univ, true_and] at hz
      refine ⟨zFin z, mem_filter.mpr ⟨mem_univ _, ?_⟩, ZMod.natCast_zmod_val z⟩
      show B.Adj (inl (fL ⟨L, by omega⟩)) (inr (C.y (zFin z)))
      dsimp only [fL]; rw [dif_neg (by omega)]; exact hz
  have heC_eq : (univ.filter fun p : Fin a × Fin b =>
      p.1 ∈ C.lSet ∧ p.2 ∈ C.rSet ∧ B.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin L × Fin L =>
        G.Adj (inl ⟨p.1.val, by omega⟩) (inr p.2)).card := by
    symm
    refine card_bij (fun p _ => (C.x p.1, C.y p.2)) ?_ ?_ ?_
    · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢
      change B.Adj (inl (fL ⟨p.1.val, by omega⟩)) (inr (C.y p.2)) at hp
      dsimp only [fL] at hp; rw [dif_pos p.1.isLt] at hp
      exact ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _), hp⟩
    · intro p1 _ p2 _ heq
      exact Prod.ext (C.hx (congrArg Prod.fst heq)) (C.hy (congrArg Prod.snd heq))
    · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq
      obtain ⟨i, _, hi⟩ := mem_image.mp hq.1
      obtain ⟨j, _, hj⟩ := mem_image.mp hq.2.1
      refine ⟨(i, j), mem_filter.mpr ⟨mem_univ _, ?_⟩, Prod.ext hi hj⟩
      show B.Adj (inl (fL ⟨i.val, by omega⟩)) (inr (C.y j))
      dsimp only [fL]; rw [dif_pos i.isLt, hi, hj]; exact hq.2.2
  have hv := hVEC d hd1 hd_hi G hG_bip hG_xy hG_yx hG_noMid
  change (univ.filter fun p : Fin L × Fin L => G.Adj (inl ⟨p.1.val, by omega⟩) (inr p.2)).card ≤
    eCB m d (univ.filter fun j : Fin L => G.Adj (inl ⟨L, by omega⟩) (inr j)).card at hv
  rw [hS_eq] at hv
  rw [heC_eq]; exact hv

lemma eC_le_validEC_of_v {a b m d : ℕ} {eCB : ℕ → ℕ → ℕ → ℕ}
    (hm : 5 ≤ m) (hd1 : 1 ≤ d) (hd_hi : d ≤ 2 * m - 2)
    (hVEC : ValidECBound eCB m) {B : SG (Fin a ⊕ Fin b)}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (C : CObj B m d)
    (v : Fin a ⊕ Fin b) (hv : ¬ inC C v)
    (hnoMid : ∀ k : ℕ, m ≤ k → k < m + d →
      ¬ (cG (2 * k) ⊑ B.induce {z | inC C z ∨ z = v})) :
    letI : NeZero (m + d) := ⟨by omega⟩
    (univ.filter fun p : Fin a × Fin b =>
      p.1 ∈ C.lSet ∧ p.2 ∈ C.rSet ∧ B.Adj (inl p.1) (inr p.2)).card ≤
    eCB m d (attS C v).card := by
  letI : NeZero (m + d) := ⟨by omega⟩
  cases v with
  | inl u0 =>
    exact eC_le_validEC_left hm hd1 hd_hi hVEC hBp C u0 hv hnoMid
  | inr w0 =>
    have hnoMidS : ∀ k : ℕ, m ≤ k → k < m + d →
        ¬ (cG (2 * k) ⊑ (swapGraph B).induce {z | inC C.swap z ∨ z = inl w0}) := by
      intro k hk1 hk2 hcyc
      have hcopy : (swapGraph B).induce {z | inC C.swap z ∨ z = inl w0} ⊑
          B.induce {z | inC C z ∨ z = inr w0} := by
        refine ⟨⟨⟨fun ⟨z, hz⟩ => ⟨z.swap, ?_⟩, fun h => h⟩, ?_⟩⟩
        · rcases hz with h1 | rfl
          · left
            cases z with
            | inl y0 => exact h1
            | inr x0 =>
              simp only [inC, CObj.rSet, CObj.swap, mem_image, mem_univ, true_and] at h1
              obtain ⟨i, rfl⟩ := h1
              exact mem_image_of_mem C.x (mem_univ _)
          · exact Or.inr rfl
        · intro ⟨u, _⟩ ⟨w, _⟩ h
          have h1 : u.swap = w.swap := congrArg Subtype.val h
          exact Subtype.ext (by cases u <;> cases w <;> simp_all)
      exact hnoMid k hk1 hk2 (hcyc.trans hcopy)
    have h1 := eC_le_validEC_left hm hd1 hd_hi hVEC (swapGraph_bip hBp) C.swap w0 hv hnoMidS
    rw [eC_swap_eq C, show (attS C.swap (inl w0)).card = (attS C (inr w0)).card from attS_swap_card C (inr w0)] at h1
    exact h1

lemma e12_le_deg {a b m d1 d2 : ℕ} [NeZero (m + d1)]
    {B : SG (Fin a ⊕ Fin b)}
    (C1 : CObj B m d1) (C2 : CObj B m d2)
    (W1 : ℕ) (hW1 : ∀ v, inC C2 v → (attS C1 v).card ≤ W1) :
    (univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet) ∨ (p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧
        B.Adj (inl p.1) (inr p.2)).card ≤ 2 * (m + d2) * W1 := by
  let E1 := univ.filter fun p : Fin a × Fin b => p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet ∧ B.Adj (inl p.1) (inr p.2)
  let E2 := univ.filter fun p : Fin a × Fin b => p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet ∧ B.Adj (inl p.1) (inr p.2)
  have hsub : (univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet) ∨ (p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧
        B.Adj (inl p.1) (inr p.2)) ⊆ E1 ∪ E2 := by
    intro p hp; simp only [E1, E2, mem_union, mem_filter, mem_univ, true_and] at hp ⊢
    rcases hp.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2, hp.2⟩
    · exact Or.inr ⟨h1, h2, hp.2⟩
  have hE1_le : E1.card ≤ (m + d2) * W1 := by
    have hE1_sub : E1 ⊆ univ.biUnion (fun j : Fin (m + d2) =>
        (attS C1 (inr (C2.y j))).image (fun i : ZMod (m + d1) => (C1.x (zFin i), C2.y j))) := by
      intro ⟨u, v⟩ hp; simp only [E1, mem_filter, mem_univ, true_and] at hp
      obtain ⟨i, _, rfl⟩ := mem_image.mp hp.1
      obtain ⟨j, _, rfl⟩ := mem_image.mp hp.2.1
      refine mem_biUnion.mpr ⟨j, mem_univ j, mem_image.mpr ⟨(i.val : ZMod (m + d1)), ?_, ?_⟩⟩
      · simp only [attS, mem_filter, mem_univ, true_and]
        have hz : zFin (i.val : ZMod (m + d1)) = i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
        rw [hz]; exact hp.2.2
      · have hz : zFin (i.val : ZMod (m + d1)) = i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
        rw [hz]
    calc E1.card ≤ (univ.biUnion (fun j : Fin (m + d2) =>
          (attS C1 (inr (C2.y j))).image (fun i : ZMod (m + d1) => (C1.x (zFin i), C2.y j)))).card :=
          card_le_card hE1_sub
      _ ≤ ∑ j : Fin (m + d2), ((attS C1 (inr (C2.y j))).image (fun i : ZMod (m + d1) => (C1.x (zFin i), C2.y j))).card :=
          card_biUnion_le
      _ ≤ ∑ j : Fin (m + d2), (attS C1 (inr (C2.y j))).card :=
          sum_le_sum fun j _ => card_image_le
      _ ≤ ∑ _j : Fin (m + d2), W1 :=
          sum_le_sum fun j _ => hW1 (inr (C2.y j)) (mem_image_of_mem C2.y (mem_univ j))
      _ = (m + d2) * W1 := by simp
  have hE2_le : E2.card ≤ (m + d2) * W1 := by
    have hE2_sub : E2 ⊆ univ.biUnion (fun i : Fin (m + d2) =>
        (attS C1 (inl (C2.x i))).image (fun j : ZMod (m + d1) => (C2.x i, C1.y (zFin j)))) := by
      intro ⟨u, v⟩ hp; simp only [E2, mem_filter, mem_univ, true_and] at hp
      obtain ⟨i, _, rfl⟩ := mem_image.mp hp.1
      obtain ⟨j, _, rfl⟩ := mem_image.mp hp.2.1
      refine mem_biUnion.mpr ⟨i, mem_univ i, mem_image.mpr ⟨(j.val : ZMod (m + d1)), ?_, ?_⟩⟩
      · simp only [attS, mem_filter, mem_univ, true_and]
        have hz : zFin (j.val : ZMod (m + d1)) = j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
        rw [hz]; exact hp.2.2
      · have hz : zFin (j.val : ZMod (m + d1)) = j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
        rw [hz]
    calc E2.card ≤ (univ.biUnion (fun i : Fin (m + d2) =>
          (attS C1 (inl (C2.x i))).image (fun j : ZMod (m + d1) => (C2.x i, C1.y (zFin j))))).card :=
          card_le_card hE2_sub
      _ ≤ ∑ i : Fin (m + d2), ((attS C1 (inl (C2.x i))).image (fun j : ZMod (m + d1) => (C2.x i, C1.y (zFin j)))).card :=
          card_biUnion_le
      _ ≤ ∑ i : Fin (m + d2), (attS C1 (inl (C2.x i))).card :=
          sum_le_sum fun i _ => card_image_le
      _ ≤ ∑ _i : Fin (m + d2), W1 :=
          sum_le_sum fun i _ => hW1 (inl (C2.x i)) (mem_image_of_mem C2.x (mem_univ i))
      _ = (m + d2) * W1 := by simp
  have h1 := le_trans (card_le_card hsub) (card_union_le E1 E2)
  have hmul : 2 * (m + d2) * W1 = (m + d2) * W1 + (m + d2) * W1 := by ring
  rw [hmul]; omega

lemma e12_le_edgeBound {a b m d1 d2 : ℕ} {e12B : ℕ → ℕ → ℕ → ℕ}
    (hm : 10 ≤ m) (hd1 : 1 ≤ d1) (hd12 : d1 ≤ d2) (hd_hi : d1 + d2 ≤ 2 * m - 2)
    (hFE : FiniteEngines) (hCC : CrossAndChordEngines) (hVE12 : ValidE12Bound e12B m)
    {B : SG (Fin a ⊕ Fin b)}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (C1 : CObj B m d1) (C2 : CObj B m d2)
    (hdisjL : Disjoint C1.lSet C2.lSet) (hdisjR : Disjoint C1.rSet C2.rSet)
    (hnoMid1 : ∀ k : ℕ, m ≤ k → k < m + d1 →
      ¬ (cG (2 * k) ⊑ B.induce {z | inC C1 z ∨ inC C2 z}))
    (W1 W2 : ℕ)
    (hW1 : letI : NeZero (m + d1) := ⟨by omega⟩; ∀ v, inC C2 v → (attS C1 v).card ≤ W1)
    (hW2 : letI : NeZero (m + d2) := ⟨by omega⟩; ∀ v, inC C1 v → (attS C2 v).card ≤ W2) :
    (univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet) ∨ (p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧
        B.Adj (inl p.1) (inr p.2)).card ≤
    e12EdgeBound e12B m d1 d2 W1 W2 := by
  letI : NeZero (m + d1) := ⟨by omega⟩
  letI : NeZero (m + d2) := ⟨by omega⟩
  let L1 := m + d1
  let L2 := m + d2
  let fL : Fin (L1 + L2) → Fin a := fun i =>
    if h : i.val < L1 then C1.x ⟨i.val, h⟩ else C2.x ⟨i.val - L1, by have := i.isLt; omega⟩
  let fR : Fin (L1 + L2) → Fin b := fun j =>
    if h : j.val < L1 then C1.y ⟨j.val, h⟩ else C2.y ⟨j.val - L1, by have := j.isLt; omega⟩
  have hfL : Function.Injective fL := by
    intro i j hij; dsimp only [fL] at hij
    by_cases hi : i.val < L1 <;> by_cases hj : j.val < L1
    · rw [dif_pos hi, dif_pos hj] at hij; exact Fin.ext (Fin.mk.inj (C1.hx hij))
    · rw [dif_pos hi, dif_neg hj] at hij
      have h1 : C1.x ⟨i.val, hi⟩ ∈ C1.lSet := mem_image_of_mem C1.x (mem_univ _)
      rw [hij] at h1
      exact absurd (mem_image_of_mem C2.x (mem_univ _)) (Finset.disjoint_left.mp hdisjL h1)
    · rw [dif_neg hi, dif_pos hj] at hij
      have h1 : C1.x ⟨j.val, hj⟩ ∈ C1.lSet := mem_image_of_mem C1.x (mem_univ _)
      rw [← hij] at h1
      exact absurd (mem_image_of_mem C2.x (mem_univ _)) (Finset.disjoint_left.mp hdisjL h1)
    · rw [dif_neg hi, dif_neg hj] at hij
      have := Fin.mk.inj (C2.hx hij); exact Fin.ext (by omega)
  have hfR : Function.Injective fR := by
    intro i j hij; dsimp only [fR] at hij
    by_cases hi : i.val < L1 <;> by_cases hj : j.val < L1
    · rw [dif_pos hi, dif_pos hj] at hij; exact Fin.ext (Fin.mk.inj (C1.hy hij))
    · rw [dif_pos hi, dif_neg hj] at hij
      have h1 : C1.y ⟨i.val, hi⟩ ∈ C1.rSet := mem_image_of_mem C1.y (mem_univ _)
      rw [hij] at h1
      exact absurd (mem_image_of_mem C2.y (mem_univ _)) (Finset.disjoint_left.mp hdisjR h1)
    · rw [dif_neg hi, dif_pos hj] at hij
      have h1 : C1.y ⟨j.val, hj⟩ ∈ C1.rSet := mem_image_of_mem C1.y (mem_univ _)
      rw [← hij] at h1
      exact absurd (mem_image_of_mem C2.y (mem_univ _)) (Finset.disjoint_left.mp hdisjR h1)
    · rw [dif_neg hi, dif_neg hj] at hij
      have := Fin.mk.inj (C2.hy hij); exact Fin.ext (by omega)
  let G := pbB B fL fR hfL hfR
  have hG_bip := pbB_b B hBp fL fR hfL hfR
  have hG_copy : G ⊑ B.induce {z | inC C1 z ∨ inC C2 z} := by
    refine ⟨⟨⟨fun z => match z with
      | inl i => ⟨inl (fL i), by
          dsimp only [fL]; split_ifs with hi
          · exact Or.inl (mem_image_of_mem C1.x (mem_univ _))
          · exact Or.inr (mem_image_of_mem C2.x (mem_univ _))⟩
      | inr j => ⟨inr (fR j), by
          dsimp only [fR]; split_ifs with hj
          · exact Or.inl (mem_image_of_mem C1.y (mem_univ _))
          · exact Or.inr (mem_image_of_mem C2.y (mem_univ _))⟩,
      fun {u v} h => by cases u <;> cases v <;> exact h⟩, ?_⟩⟩
    intro u v huv; cases u <;> cases v
    · exact congrArg inl (hfL (inl.inj (congrArg Subtype.val huv)))
    · cases congrArg Subtype.val huv
    · cases congrArg Subtype.val huv
    · exact congrArg inr (hfR (inr.inj (congrArg Subtype.val huv)))
  have hG_noMid : ∀ k : ℕ, m ≤ k → k < L1 → ¬ (cG (2 * k) ⊑ G) :=
    fun k hk1 hk2 h => hnoMid1 k hk1 hk2 (h.trans hG_copy)
  have hC1_xy : ∀ i : Fin L1, G.Adj (inl ⟨i.val, by omega⟩) (inr ⟨i.val, by omega⟩) := fun i => by
    show B.Adj (inl (fL _)) (inr (fR _)); dsimp only [fL, fR]; rw [dif_pos i.isLt, dif_pos i.isLt]; exact C1.hxy i
  have hC1_yx : ∀ i : Fin L1, G.Adj (inr ⟨i.val, by omega⟩)
      (inl ⟨(i.val + 1) % L1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L1); omega⟩) := fun i => by
    show B.Adj (inr (fR _)) (inl (fL _)); dsimp only [fL, fR]
    rw [dif_pos i.isLt, dif_pos (Nat.mod_lt _ (by omega))]; exact C1.hyx i
  have hC2_xy : ∀ i : Fin L2, G.Adj (inl ⟨L1 + i.val, by omega⟩) (inr ⟨L1 + i.val, by omega⟩) := fun i => by
    show B.Adj (inl (fL _)) (inr (fR _)); dsimp only [fL, fR]
    rw [dif_neg (by omega), dif_neg (by omega)]
    have heq : (⟨L1 + i.val - L1, by have := i.isLt; omega⟩ : Fin L2) = i := Fin.ext (by dsimp only; omega)
    rw [heq]; exact C2.hxy i
  have hC2_yx : ∀ i : Fin L2, G.Adj (inr ⟨L1 + i.val, by omega⟩)
      (inl ⟨L1 + (i.val + 1) % L2, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩) := fun i => by
    show B.Adj (inr (fR _)) (inl (fL _)); dsimp only [fL, fR]
    rw [dif_neg (by omega), dif_neg (by omega)]
    have heq1 : (⟨L1 + i.val - L1, by have := i.isLt; omega⟩ : Fin L2) = i := Fin.ext (by dsimp only; omega)
    have heq2 : (⟨L1 + (i.val + 1) % L2 - L1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩ : Fin L2) =
        ⟨(i.val + 1) % L2, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp only; omega)
    rw [heq1, heq2]; exact C2.hyx i
  have hcard_eq : (univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet) ∨ (p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧
        B.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
        ((p.1.val < L1 ∧ L1 ≤ p.2.val) ∨ (L1 ≤ p.1.val ∧ p.2.val < L1)) ∧
          G.Adj (inl p.1) (inr p.2)).card := by
    symm
    refine card_bij (fun p _ => (fL p.1, fR p.2)) ?_ ?_ ?_
    · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢
      refine ⟨?_, hp.2⟩
      rcases hp.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; dsimp only [fL, fR]; rw [dif_pos h1, dif_neg (by omega)]
        exact ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩
      · right; dsimp only [fL, fR]; rw [dif_neg (by omega), dif_pos h2]
        exact ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩
    · intro p1 _ p2 _ heq; exact Prod.ext (hfL (congrArg Prod.fst heq)) (hfR (congrArg Prod.snd heq))
    · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq
      rcases hq.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨i, _, hi⟩ := mem_image.mp h1
        obtain ⟨j, _, hj⟩ := mem_image.mp h2
        refine ⟨(⟨i.val, by have := i.isLt; omega⟩, ⟨L1 + j.val, by have := j.isLt; omega⟩), ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and]
          refine ⟨Or.inl ⟨i.isLt, by omega⟩, ?_⟩
          show B.Adj (inl (fL _)) (inr (fR _))
          dsimp only [fL, fR]; rw [dif_pos i.isLt, dif_neg (by omega)]
          have hj' : (⟨L1 + j.val - L1, by have := j.isLt; omega⟩ : Fin L2) = j := Fin.ext (by dsimp only; omega)
          rw [hj', hi, hj]; exact hq.2
        · dsimp only [fL, fR]; rw [dif_pos i.isLt, dif_neg (by omega)]
          have hj' : (⟨L1 + j.val - L1, by have := j.isLt; omega⟩ : Fin L2) = j := Fin.ext (by dsimp only; omega)
          rw [hj']; exact Prod.ext hi hj
      · obtain ⟨i, _, hi⟩ := mem_image.mp h1
        obtain ⟨j, _, hj⟩ := mem_image.mp h2
        refine ⟨(⟨L1 + i.val, by have := i.isLt; omega⟩, ⟨j.val, by have := j.isLt; omega⟩), ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and]
          refine ⟨Or.inr ⟨by omega, j.isLt⟩, ?_⟩
          show B.Adj (inl (fL _)) (inr (fR _))
          dsimp only [fL, fR]; rw [dif_neg (by omega), dif_pos j.isLt]
          have hi' : (⟨L1 + i.val - L1, by have := i.isLt; omega⟩ : Fin L2) = i := Fin.ext (by dsimp only; omega)
          rw [hi', hi, hj]; exact hq.2
        · dsimp only [fL, fR]; rw [dif_neg (by omega), dif_pos j.isLt]
          have hi' : (⟨L1 + i.val - L1, by have := i.isLt; omega⟩ : Fin L2) = i := Fin.ext (by dsimp only; omega)
          rw [hi']; exact Prod.ext hi hj
  have hB0 : (univ.filter fun p : Fin a × Fin b =>
      ((p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet) ∨ (p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧
        B.Adj (inl p.1) (inr p.2)).card ≤ min (e12B m d1 d2) (2 * L2 * W1) := by
    apply le_min
    · rw [hcard_eq]
      exact hVE12 d1 d2 hd1 hd12 hd_hi G hG_bip hC1_xy hC1_yx hC2_xy hC2_yx hG_noMid
    · exact e12_le_deg C1 C2 W1 hW1
  unfold e12EdgeBound
  dsimp only
  by_cases heqd : d1 = d2
  · rw [if_pos heqd]
    apply le_min hB0
    apply le_min
    · have hswap_card : (univ.filter fun p : Fin a × Fin b =>
          ((p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet) ∨ (p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧
            B.Adj (inl p.1) (inr p.2)).card =
          (univ.filter fun p : Fin a × Fin b =>
            ((p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet) ∨ (p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet)) ∧
              B.Adj (inl p.1) (inr p.2)).card := by
        congr 1; ext p; simp only [mem_filter, mem_univ, true_and, or_comm]
      rw [hswap_card]
      exact e12_le_deg C2 C1 W2 hW2
    · subst heqd
      unfold eC1C2EqualW
      dsimp only
      by_cases hd1_eq : d1 = 1
      · subst hd1_eq
        rw [if_pos rfl]
        have hbase : (univ.filter fun p : Fin (L1 + L1) × Fin (L1 + L1) =>
            ((p.1.val < L1 ∧ L1 ≤ p.2.val) ∨ (L1 ≤ p.1.val ∧ p.2.val < L1)) ∧
              G.Adj (inl p.1) (inr p.2)).card ≤
            (if L1 % 4 = 0 then L1 * L1 / 2
             else if L1 % 2 = 1 then (L1 - 1) * (L1 - 1) / 2
             else (L1 - 2) * (L1 - 2) / 2) := by
          have hfe2 := hFE.2.1 m (by omega) G hG_bip hC1_xy hC1_yx hC2_xy hC2_yx (hG_noMid m (le_refl m) (by omega))
          change 2 * (univ.filter fun p : Fin (L1 + L1) × Fin (L1 + L1) =>
            ((p.1.val < L1 ∧ L1 ≤ p.2.val) ∨ (L1 ≤ p.1.val ∧ p.2.val < L1)) ∧ G.Adj (inl p.1) (inr p.2)).card ≤
            if L1 % 4 = 0 then L1 * L1 else if L1 % 2 = 1 then (L1 - 1) * (L1 - 1) else (L1 - 2) * (L1 - 2) at hfe2
          split_ifs at hfe2 ⊢ <;> omega
        rw [hcard_eq]
        by_cases hodd : (m + 1) % 2 = 1
        · rw [if_pos hodd]
          apply le_min hbase
          have hdeg1 : ∀ x : Fin L1, (univ.filter fun y : Fin L1 =>
              G.Adj (inl ⟨L1 + x.val, by omega⟩) (inr ⟨y.val, by omega⟩)).card ≤ W1 := by
            intro x
            have hle : (univ.filter fun y : Fin L1 =>
                G.Adj (inl ⟨L1 + x.val, by omega⟩) (inr ⟨y.val, by omega⟩)).card ≤
                (attS C1 (inl (C2.x x))).card := by
              refine card_le_card_of_injOn (fun y : Fin L1 => (y.val : ZMod L1)) ?_ ?_
              · intro y hy; simp only [mem_coe, mem_filter, mem_univ, true_and, attS] at hy ⊢
                have hz : zFin (y.val : ZMod L1) = y := Fin.ext (ZMod.val_natCast_of_lt y.isLt)
                rw [hz]
                change B.Adj (inl (fL ⟨L1 + x.val, by omega⟩)) (inr (fR ⟨y.val, by omega⟩)) at hy
                dsimp only [fL, fR] at hy
                rw [dif_neg (by omega), dif_pos y.isLt] at hy
                have hx' : (⟨L1 + x.val - L1, by have := x.isLt; omega⟩ : Fin L1) = x := Fin.ext (by dsimp only; omega)
                rw [hx'] at hy; exact hy
              · intro y1 _ y2 _ h
                have hv := congrArg ZMod.val h
                rw [ZMod.val_natCast_of_lt y1.isLt, ZMod.val_natCast_of_lt y2.isLt] at hv
                exact Fin.ext hv
            exact le_trans hle (hW1 (inl (C2.x x)) (mem_image_of_mem C2.x (mem_univ x)))
          have hdeg2 : ∀ y : Fin L1, (univ.filter fun x : Fin L1 =>
              G.Adj (inl ⟨L1 + x.val, by omega⟩) (inr ⟨y.val, by omega⟩)).card ≤ W2 := by
            intro y
            have hle : (univ.filter fun x : Fin L1 =>
                G.Adj (inl ⟨L1 + x.val, by omega⟩) (inr ⟨y.val, by omega⟩)).card ≤
                (attS C2 (inr (C1.y y))).card := by
              refine card_le_card_of_injOn (fun x : Fin L1 => (x.val : ZMod L1)) ?_ ?_
              · intro x hx; simp only [mem_coe, mem_filter, mem_univ, true_and, attS] at hx ⊢
                have hz : zFin (x.val : ZMod L1) = x := Fin.ext (ZMod.val_natCast_of_lt x.isLt)
                rw [hz]
                change B.Adj (inl (fL ⟨L1 + x.val, by omega⟩)) (inr (fR ⟨y.val, by omega⟩)) at hx
                dsimp only [fL, fR] at hx
                rw [dif_neg (by omega), dif_pos y.isLt] at hx
                have hx' : (⟨L1 + x.val - L1, by have := x.isLt; omega⟩ : Fin L1) = x := Fin.ext (by dsimp only; omega)
                rw [hx'] at hx; exact hx
              · intro x1 _ x2 _ h
                have hv := congrArg ZMod.val h
                rw [ZMod.val_natCast_of_lt x1.isLt, ZMod.val_natCast_of_lt x2.isLt] at hv
                exact Fin.ext hv
            exact le_trans hle (hW2 (inr (C1.y y)) (mem_image_of_mem C1.y (mem_univ y)))
          have hdeg3 : ∀ x : Fin L1, (univ.filter fun y : Fin L1 =>
              G.Adj (inl ⟨x.val, by omega⟩) (inr ⟨L1 + y.val, by omega⟩)).card ≤ W2 := by
            intro x
            have hle : (univ.filter fun y : Fin L1 =>
                G.Adj (inl ⟨x.val, by omega⟩) (inr ⟨L1 + y.val, by omega⟩)).card ≤
                (attS C2 (inl (C1.x x))).card := by
              refine card_le_card_of_injOn (fun y : Fin L1 => (y.val : ZMod L1)) ?_ ?_
              · intro y hy; simp only [mem_coe, mem_filter, mem_univ, true_and, attS] at hy ⊢
                have hz : zFin (y.val : ZMod L1) = y := Fin.ext (ZMod.val_natCast_of_lt y.isLt)
                rw [hz]
                change B.Adj (inl (fL ⟨x.val, by omega⟩)) (inr (fR ⟨L1 + y.val, by omega⟩)) at hy
                dsimp only [fL, fR] at hy
                rw [dif_pos x.isLt, dif_neg (by omega)] at hy
                have hy' : (⟨L1 + y.val - L1, by have := y.isLt; omega⟩ : Fin L1) = y := Fin.ext (by dsimp only; omega)
                rw [hy'] at hy; exact hy
              · intro y1 _ y2 _ h
                have hv := congrArg ZMod.val h
                rw [ZMod.val_natCast_of_lt y1.isLt, ZMod.val_natCast_of_lt y2.isLt] at hv
                exact Fin.ext hv
            exact le_trans hle (hW2 (inl (C1.x x)) (mem_image_of_mem C1.x (mem_univ x)))
          have hdeg4 : ∀ y : Fin L1, (univ.filter fun x : Fin L1 =>
              G.Adj (inl ⟨x.val, by omega⟩) (inr ⟨L1 + y.val, by omega⟩)).card ≤ W1 := by
            intro y
            have hle : (univ.filter fun x : Fin L1 =>
                G.Adj (inl ⟨x.val, by omega⟩) (inr ⟨L1 + y.val, by omega⟩)).card ≤
                (attS C1 (inr (C2.y y))).card := by
              refine card_le_card_of_injOn (fun x : Fin L1 => (x.val : ZMod L1)) ?_ ?_
              · intro x hx; simp only [mem_coe, mem_filter, mem_univ, true_and, attS] at hx ⊢
                have hz : zFin (x.val : ZMod L1) = x := Fin.ext (ZMod.val_natCast_of_lt x.isLt)
                rw [hz]
                change B.Adj (inl (fL ⟨x.val, by omega⟩)) (inr (fR ⟨L1 + y.val, by omega⟩)) at hx
                dsimp only [fL, fR] at hx
                rw [dif_pos x.isLt, dif_neg (by omega)] at hx
                have hy' : (⟨L1 + y.val - L1, by have := y.isLt; omega⟩ : Fin L1) = y := Fin.ext (by dsimp only; omega)
                rw [hy'] at hx; exact hx
              · intro x1 _ x2 _ h
                have hv := congrArg ZMod.val h
                rw [ZMod.val_natCast_of_lt x1.isLt, ZMod.val_natCast_of_lt x2.isLt] at hv
                exact Fin.ext hv
            exact le_trans hle (hW1 (inr (C2.y y)) (mem_image_of_mem C2.y (mem_univ y)))
          exact hCC.2.2.2.2.2.2.1 m W1 W2 (by omega) hodd G hG_bip hC1_xy hC1_yx hC2_xy hC2_yx
            (hG_noMid m (le_refl m) (by omega)) hdeg1 hdeg2 hdeg3 hdeg4
        · rw [if_neg hodd]; exact hbase
      · rw [if_neg hd1_eq, hcard_eq]
        exact hCC.2.2.2.2.2.1 m d1 (by omega) (by omega) G hG_bip hC1_xy hC1_yx hC2_xy hC2_yx hG_noMid
  · rw [if_neg heqd]; exact hB0

lemma tradeT_bound {m d k : ℕ} [NeZero (m + d)]
    (hm : 10 ≤ m) (hd : 1 ≤ d) (hk : 3 ≤ k)
    (hKn : KneserBounds) (hFE : FiniteEngines)
    (hCC : CrossAndChordEngines) (hTZ : TradeoffAndZipperEngines)
    (S T : Finset (ZMod (m + d)))
    (hS_forb : ∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod (m + d)) ∉ S)
    (hT_forb : ∀ y ∈ T, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod (m + d)) ∉ T)
    (hwin : ∃ a : ZMod (m + d), ∀ t : ℕ, t < k →
      a + (t : ZMod (m + d)) ∉ (S ×ˢ T).image (fun p => p.1 - p.2)) :
    T.card ≤ tradeT m d k S.card := by
  let L := m + d
  have hdS : S.card ≤ dCSharp m d := hCC.1 m d (by omega) hd S hS_forb
  have hdT : T.card ≤ dCSharp m d := hCC.1 m d (by omega) hd T hT_forb
  unfold tradeT
  dsimp only
  by_cases hs0 : S.card = 0
  · rw [if_pos hs0]; exact hdT
  · rw [if_neg hs0]
    have hSne : S.Nonempty := card_pos.mp (Nat.pos_of_ne_zero hs0)
    by_cases hT0 : T.card = 0
    · rw [hT0]; exact Nat.zero_le _
    · have hTne : T.Nonempty := card_pos.mp (Nat.pos_of_ne_zero hT0)
      have hkL : k < L := by
        by_contra hge
        obtain ⟨a, ha⟩ := hwin
        obtain ⟨s, hs⟩ := hSne
        obtain ⟨t0, ht0⟩ := hTne
        have hmem : s - t0 ∈ (S ×ˢ T).image (fun p => p.1 - p.2) :=
          mem_image.mpr ⟨(s, t0), mem_product.mpr ⟨hs, ht0⟩, rfl⟩
        let r : ℕ := (s - t0 - a).val
        have hr_lt : r < k := lt_of_lt_of_le (ZMod.val_lt _) (by omega)
        have heq : a + (r : ZMod L) = s - t0 := by
          dsimp only [r]; rw [ZMod.natCast_zmod_val]; abel
        exact ha r hr_lt (heq.symm ▸ hmem)
      have hnotbad : ¬ (dCSharp m d < S.card ∨ L ≤ k) := by omega
      rw [if_neg hnotbad]
      have hgap : T.card ≤ gapBound L d k S.card := by
        obtain ⟨gaps, hlen, hsum, hval, hnoadj, hTle⟩ :=
          hTZ.1 L d k (by omega) hd (by omega) hkL S T hSne hS_forb hT_forb hwin
        have hgb := gap_sum_le L d k hd (by omega) gaps (by omega) hsum hval
          (fun i hi => hnoadj i hi)
        rw [hlen] at hgb
        exact le_trans hTle hgb
      have hb0 : T.card ≤ min (dCSharp m d) (gapBound L d k S.card) := le_min hdT hgap
      have hfe := hFE.1 L d (by omega) hd S T hSne hTne hS_forb hT_forb
      let b0 := min (dCSharp m d) (gapBound L d k S.card)
      let b1 := if 2 * d + 3 ≤ k ∧ k < L then min b0 ((2 * (L + 2 * d + 3 - k)) / (d + 3) - S.card) else b0
      let b2 := if d + 2 ≤ k ∧ k ≤ 2 * d + 2 ∧ k < L then min b1 ((2 * L - (k - d) * S.card) / (d + 3)) else b1
      have hb1 : T.card ≤ b1 := by
        dsimp only [b1]
        by_cases h1 : 2 * d + 3 ≤ k ∧ k < L
        · rw [if_pos h1]
          apply le_min hb0
          have h := hfe.1 k h1.1 h1.2 hwin
          have hdiv : S.card + T.card ≤ (2 * (L + 2 * d + 3 - k)) / (d + 3) := by
            rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
            exact h
          omega
        · rw [if_neg h1]; exact hb0
      have hb2 : T.card ≤ b2 := by
        dsimp only [b2]
        by_cases h2 : d + 2 ≤ k ∧ k ≤ 2 * d + 2 ∧ k < L
        · rw [if_pos h2]
          apply le_min hb1
          have h := hfe.2.1 k h2.1 h2.2.1 h2.2.2 hwin
          rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
          omega
        · rw [if_neg h2]; exact hb1
      change T.card ≤ if d = 1 ∧ 3 ≤ k ∧ k < L ∧ 10 ≤ L then min b2 (L - k + 2 + L / (k - 1) - 2 * S.card) else b2
      by_cases h3 : d = 1 ∧ 3 ≤ k ∧ k < L ∧ 10 ≤ L
      · rw [if_pos h3]
        apply le_min hb2
        have hS2 : ∀ x ∈ S, x + (2 : ZMod L) ∉ S := fun x hx => hS_forb x hx 2 (by omega) (by omega)
        have hT2 : ∀ y ∈ T, y + (2 : ZMod L) ∉ T := fun y hy => hT_forb y hy 2 (by omega) (by omega)
        have hK := (hKn L h3.2.2.2 S T hSne hTne hS2 hT2).2.2.2 k hk hwin
        omega
      · rw [if_neg h3]; exact hb2

lemma zhWin_forb {a b aR bR m d aLen : ℕ} (hm : 10 ≤ m) (hd : 1 ≤ d) (hd7 : d ≤ 7)
    (ha3 : 3 ≤ aLen) (ham : aLen ≤ m - 1)
    {B : SG (Fin a ⊕ Fin b)}
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (C : CObj B m d)
    {R : SG (Fin aR ⊕ Fin bR)}
    (fEmb : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (fEmb v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v → B.Adj (fEmb u) (fEmb v))
    (hfDC : ∀ v, ¬ inC C (fEmb v))
    {x y : Fin aR ⊕ Fin bR} (hsame : x.isLeft = y.isLeft)
    (hpaths : ∀ j : ℕ, 1 ≤ j → j ≤ aLen → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) :
    letI : NeZero (m + d) := ⟨by omega⟩
    let Sx := attS C (fEmb x)
    let Sy := attS C (fEmb y)
    let D := (Sx ×ˢ Sy).image (fun p : ZMod (m + d) × ZMod (m + d) => p.1 - p.2)
    ∃ a0 : ZMod (m + d), ∀ t : ℕ, t < zhWin m d aLen → a0 + (t : ZMod (m + d)) ∉ D := by
  letI : NeZero (m + d) := ⟨by omega⟩
  let L := m + d
  intro Sx Sy D
  have hsame_f : ((fEmb x).isLeft ∧ (fEmb y).isLeft) ∨ ((fEmb x).isRight ∧ (fEmb y).isRight) := by
    have hlu := hfS x; have hlv := hfS y
    cases hfx : fEmb x <;> cases hfy : fEmb y
    · exact Or.inl ⟨rfl, rfl⟩
    · rw [hfx] at hlu; rw [hfy] at hlv; cases hx : x <;> cases hy : y <;> simp [hx, hy] at hsame hlu hlv
    · rw [hfx] at hlu; rw [hfy] at hlv; cases hx : x <;> cases hy : y <;> simp [hx, hy] at hsame hlu hlv
    · exact Or.inr ⟨rfl, rfl⟩
  have hsame_f' : ((fEmb y).isLeft ∧ (fEmb x).isLeft) ∨ ((fEmb y).isRight ∧ (fEmb x).isRight) :=
    hsame_f.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩)
  let mapWalk : ∀ {u v : Fin aR ⊕ Fin bR} (P : R.Walk u v),
      ∃ Q : B.Walk (fEmb u) (fEmb v), (P.IsPath → Q.IsPath) ∧ Q.length = P.length ∧
        ∀ z ∈ Q.support, ¬ inC C z := by
    intro u v P
    let hom : R →g B := ⟨fEmb, fun h => hfAdj _ _ h⟩
    refine ⟨P.map hom, fun hP => ?_, Walk.length_map hom P, ?_⟩
    · rw [Walk.isPath_def, Walk.support_map]
      exact hP.support_nodup.map fEmb.injective
    · intro z hz
      rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨w, _, rfl⟩ := hz; exact hfDC w
  have hforb_fwd : ∀ j : ℕ, 1 ≤ j → j ≤ m - 2 → j ≤ aLen → ((m - 1 - j : ℕ) : ZMod L) ∉ D := by
    intro j hj1 hjm hja hmem
    obtain ⟨⟨s, r⟩, hsr, hsreq⟩ := mem_image.mp hmem
    rw [mem_product] at hsr
    obtain ⟨Pj, hPjp, hPjl⟩ := hpaths j hj1 hja
    obtain ⟨Qj, hQjp, hQjl, hQjdisj⟩ := mapWalk Pj
    have hdv : (s - r).val = m - 1 - j := by
      rw [hsreq, ZMod.val_natCast_of_lt (by omega)]
    exact hN2m (c2m_s (by omega) hd hj1 (by omega) C hsame_f Qj (hQjp hPjp) (by omega) hQjdisj s hsr.1 r hsr.2 hdv)
  have hforb_rev : ∀ j : ℕ, 1 ≤ j → j ≤ m - 2 → j ≤ aLen → ((d + 1 + j : ℕ) : ZMod L) ∉ D := by
    intro j hj1 hjm hja hmem
    obtain ⟨⟨s, r⟩, hsr, hsreq⟩ := mem_image.mp hmem
    rw [mem_product] at hsr
    obtain ⟨Pj, hPjp, hPjl⟩ := hpaths j hj1 hja
    obtain ⟨Qj, hQjp, hQjl, hQjdisj⟩ := mapWalk Pj
    have hdv : (r - s).val = m - 1 - j := by
      have hrs : r - s = ((m - 1 - j : ℕ) : ZMod L) := by
        have h1 : r - s = -(s - r) := by abel
        rw [h1, hsreq]
        have hcast : ((m - 1 - j : ℕ) : ZMod L) + ((d + 1 + j : ℕ) : ZMod L) = 0 := by
          rw [← Nat.cast_add, show m - 1 - j + (d + 1 + j) = L by omega, ZMod.natCast_self]
        exact (eq_neg_of_add_eq_zero_left hcast).symm
      rw [hrs, ZMod.val_natCast_of_lt (by omega)]
    exact hN2m (c2m_s (by omega) hd hj1 (by omega) C hsame_f' Qj.reverse (hQjp hPjp).reverse
      (by simp [hQjl, hPjl]) (fun z hz => hQjdisj z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
      r hsr.2 s hsr.1 hdv)
  have hforb_0 : aLen = m - 1 → (0 : ZMod L) ∉ D := by
    intro hEq hmem
    obtain ⟨⟨s, r⟩, hsr, hsreq⟩ := mem_image.mp hmem
    rw [mem_product] at hsr
    have hsr_eq : s = r := sub_eq_zero.mp hsreq
    subst hsr_eq
    obtain ⟨Pm, hPmp, hPml⟩ := hpaths (m - 1) (by omega) (by omega)
    obtain ⟨Qm, hQmp, hQml, hQmdisj⟩ := mapWalk Pm
    have hQpath := hQmp hPmp
    have hQlen : Qm.length = 2 * (m - 1) := by omega
    have hQslen : Qm.support.length = 2 * m - 1 := by rw [Walk.length_support, hQlen]; omega
    -- Close Qm through the common attachment vertex on C!
    have hclose : ∃ z0 : Fin a ⊕ Fin b, inC C z0 ∧ B.Adj (fEmb x) z0 ∧ B.Adj z0 (fEmb y) := by
      rcases hsame_f with ⟨hxL, hyL⟩ | ⟨hxR, hyR⟩
      · cases hfx : fEmb x with
        | inr _ => simp [hfx] at hxL
        | inl ux =>
          cases hfy : fEmb y with
          | inr _ => simp [hfy] at hyL
          | inl uy =>
            have h1 : B.Adj (inl ux) (inr (C.y (zFin s))) := by
              have h1' : s ∈ attS C (fEmb x) := hsr.1
              rw [hfx] at h1'; exact (mem_filter.mp h1').2
            have h2 : B.Adj (inl uy) (inr (C.y (zFin s))) := by
              have h2' : s ∈ attS C (fEmb y) := hsr.2
              rw [hfy] at h2'; exact (mem_filter.mp h2').2
            exact ⟨inr (C.y (zFin s)), mem_image_of_mem C.y (mem_univ _), h1, h2.symm⟩
      · cases hfx : fEmb x with
        | inl _ => simp [hfx] at hxR
        | inr wx =>
          cases hfy : fEmb y with
          | inl _ => simp [hfy] at hyR
          | inr wy =>
            have h1 : B.Adj (inl (C.x (zFin s))) (inr wx) := by
              have h1' : s ∈ attS C (fEmb x) := hsr.1
              rw [hfx] at h1'; exact (mem_filter.mp h1').2
            have h2 : B.Adj (inl (C.x (zFin s))) (inr wy) := by
              have h2' : s ∈ attS C (fEmb y) := hsr.2
              rw [hfy] at h2'; exact (mem_filter.mp h2').2
            exact ⟨inl (C.x (zFin s)), mem_image_of_mem C.x (mem_univ _), h1.symm, h2⟩
    obtain ⟨z0, hz0C, hxz0, hz0y⟩ := hclose
    have hz0_not : z0 ∉ Qm.support := fun h => hQmdisj z0 h hz0C
    letI : NeZero (2 * m) := ⟨by omega⟩
    let fCyc : Fin (2 * m) → Fin a ⊕ Fin b := fun i =>
      if hi : i.val ≤ 2 * (m - 1) then Qm.support[i.val]'(by omega) else z0
    apply hN2m
    refine cycleGraph_of_seq (by omega) fCyc ?_ ?_
    · intro i j hij
      have hi := i.isLt; have hj := j.isLt; dsimp only [fCyc] at hij
      by_cases hi1 : i.val ≤ 2 * (m - 1) <;> by_cases hj1 : j.val ≤ 2 * (m - 1)
      · rw [dif_pos hi1, dif_pos hj1] at hij
        exact Fin.ext ((List.Nodup.getElem_inj_iff hQpath.support_nodup).mp hij)
      · rw [dif_pos hi1, dif_neg hj1] at hij
        exact absurd (hij ▸ List.getElem_mem (by omega)) hz0_not
      · rw [dif_neg hi1, dif_pos hj1] at hij
        exact absurd (hij.symm ▸ List.getElem_mem (by omega)) hz0_not
      · exact Fin.ext (by omega)
    · intro i
      have hi := i.isLt
      have hsucc := fin_val_add_one (by omega : 2 ≤ 2 * m) i
      dsimp only [fCyc]
      by_cases h1 : i.val < 2 * (m - 1)
      · have hi1 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
        rw [dif_pos (by omega), dif_pos (by omega)]
        have hg1 : Qm.support[i.val]'(by omega) = Qm.getVert i.val :=
          (Walk.getVert_eq_support_getElem Qm (by omega)).symm
        have hg2 : Qm.support[(i + 1).val]'(by omega) = Qm.getVert (i.val + 1) := by
          have := (Walk.getVert_eq_support_getElem Qm (by omega : i.val + 1 ≤ Qm.length)).symm
          convert this using 2
        rw [hg1, hg2]; exact Qm.adj_getVert_succ (by omega)
      · by_cases h2 : i.val = 2 * (m - 1)
        · have hi1 : (i + 1).val = 2 * (m - 1) + 1 := by rw [hsucc, if_pos (by omega)]; omega
          rw [dif_pos (by omega), dif_neg (by omega)]
          have hl : Qm.support[i.val]'(by omega) = fEmb y := by
            rw [← Walk.getVert_eq_support_getElem Qm (by omega), h2, ← hQlen]
            exact Walk.getVert_length Qm
          rw [hl]; exact hz0y.symm
        · have hi1 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
          rw [dif_neg (by omega), dif_pos (by omega)]
          have hr : Qm.support[(i + 1).val]'(by omega) = fEmb x := by
            rw [← Walk.getVert_eq_support_getElem Qm (by omega), hi1]
            exact Walk.getVert_zero Qm
          rw [hr]; exact hxz0.symm
  have hforb_nat : ∀ r : ℕ,
      ((m - 1 - aLen ≤ r ∧ r ≤ m - 2) ∨ (d + 2 ≤ r ∧ r ≤ d + 1 + aLen)) →
      (r : ZMod L) ∉ D := by
    intro r hr
    rcases hr with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
    · by_cases hr0 : r = 0
      · subst hr0; simpa using hforb_0 (by omega)
      · have hj : 1 ≤ m - 1 - r ∧ m - 1 - r ≤ m - 2 ∧ m - 1 - r ≤ aLen := by omega
        have h := hforb_fwd (m - 1 - r) hj.1 hj.2.1 hj.2.2
        have heq : m - 1 - (m - 1 - r) = r := by omega
        rwa [heq] at h
    · by_cases hrL : r = L
      · subst hrL
        have hEq : aLen = m - 1 := by omega
        have h0 := hforb_0 hEq
        rwa [ZMod.natCast_self]
      · have hj : 1 ≤ r - (d + 1) ∧ r - (d + 1) ≤ m - 2 ∧ r - (d + 1) ≤ aLen := by omega
        have h := hforb_rev (r - (d + 1)) hj.1 hj.2.1 hj.2.2
        have heq : d + 1 + (r - (d + 1)) = r := by omega
        rwa [heq] at h
  unfold zhWin
  dsimp only
  by_cases hmerge : m ≤ 2 * aLen + d + 3 ∧ aLen ≤ m - 1
  · rw [if_pos hmerge]
    let lo := min (d + 2) (m - 1 - aLen)
    let hi := max (m - 2) (d + 1 + aLen)
    refine ⟨(lo : ZMod L), fun t ht => ?_⟩
    have hcast : (lo : ZMod L) + (t : ZMod L) = ((lo + t : ℕ) : ZMod L) := by push_cast; rfl
    rw [hcast]
    have hlot : lo + t ≤ hi := by dsimp only [lo, hi] at ht ⊢; omega
    have hcase : (m - 1 - aLen ≤ lo + t ∧ lo + t ≤ m - 2) ∨ (d + 2 ≤ lo + t ∧ lo + t ≤ d + 1 + aLen) := by
      have hlo_ge : d + 2 ≤ lo ∨ m - 1 - aLen ≤ lo := by
        dsimp only [lo]; rcases le_total (d + 2) (m - 1 - aLen) with h | h
        · left; rw [Nat.min_eq_left h]
        · right; rw [Nat.min_eq_right h]
      have hhi_le : hi ≤ m - 2 ∨ hi ≤ d + 1 + aLen := by
        dsimp only [hi]; rcases le_total (m - 2) (d + 1 + aLen) with h | h
        · right; rw [Nat.max_eq_right h]
        · left; rw [Nat.max_eq_left h]
      by_cases h1 : lo + t ≤ m - 2
      · by_cases h2 : m - 1 - aLen ≤ lo + t
        · exact Or.inl ⟨h2, h1⟩
        · exact Or.inr ⟨by rcases hlo_ge with hlo_ge | hlo_ge <;> omega, by omega⟩
      · by_cases h2 : lo + t ≤ d + 1 + aLen
        · exact Or.inr ⟨by omega, h2⟩
        · rcases hhi_le with hhi_le | hhi_le <;> omega
    exact hforb_nat (lo + t) hcase
  · rw [if_neg hmerge]
    refine ⟨((m - 1 - aLen : ℕ) : ZMod L), fun t ht => ?_⟩
    have hcast : ((m - 1 - aLen : ℕ) : ZMod L) + (t : ZMod L) = ((m - 1 - aLen + t : ℕ) : ZMod L) := by
      push_cast; rfl
    rw [hcast]
    apply hforb_nat (m - 1 - aLen + t)
    left; omega

lemma common_nbr_bound {a b aR bR m d : ℕ} [NeZero (m + d)]
    (hm : 10 ≤ m) (hd : 1 ≤ d)
    (hFE : FiniteEngines)
    {B : SG (Fin a ⊕ Fin b)}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hmid : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cG (2 * k) ⊑ B))
    (C : CObj B m d)
    {R : SG (Fin aR ⊕ Fin bR)}
    (fEmb : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfAdj : ∀ u v, R.Adj u v → B.Adj (fEmb u) (fEmb v))
    (hfDC : ∀ v, ¬ inC C (fEmb v))
    (hCC : CrossAndChordEngines)
    {x y z : Fin aR ⊕ Fin bR} (hxy : x ≠ y) (hxz : R.Adj x z) (hzy : R.Adj y z) :
    (d = 1 → 5 * ((attS C (fEmb x)).card + (attS C (fEmb y)).card) ≤ 4 * (m + d)) ∧
    (d = 2 → 3 * ((attS C (fEmb x)).card + (attS C (fEmb y)).card) ≤ 2 * (m + d)) := by
  let L := m + d
  let Sx := attS C (fEmb x)
  let Sy := attS C (fEmb y)
  have hnm : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < L →
      ¬ (cG (2 * k') ⊑ B.induce {w | inC C w ∨ w = fEmb v}) :=
    fun v k' hk1 hk2 h => hmid k' hk1 hk2 (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩)
  have hSx_forb := attS_zmod_forb (by omega) hd C (fEmb x) (hfDC x) (hnm x)
  have hSy_forb := attS_zmod_forb (by omega) hd C (fEmb y) (hfDC y) (hnm y)
  have hfx_z := hfAdj x z hxz
  have hfz_y := (hfAdj y z hzy).symm
  have hsame : ((fEmb x).isLeft ∧ (fEmb y).isLeft) ∨ ((fEmb x).isRight ∧ (fEmb y).isRight) := by
    rcases hBp _ _ hfx_z with ⟨hl, hr⟩ | ⟨hr, hl⟩
    · rcases hBp _ _ hfz_y with ⟨hl', _⟩ | ⟨_, hl'⟩
      · cases hf : fEmb z <;> simp [hf] at hr hl'
      · exact Or.inl ⟨hl, hl'⟩
    · rcases hBp _ _ hfz_y with ⟨_, hr'⟩ | ⟨hr', _⟩
      · exact Or.inr ⟨hr, hr'⟩
      · cases hf : fEmb z <;> simp [hf] at hl hr'
  have hfx_ne_fy : fEmb x ≠ fEmb y := fun h => hxy (fEmb.injective h)
  have hfx_ne_fz : fEmb x ≠ fEmb z := hfx_z.ne
  have hfz_ne_fy : fEmb z ≠ fEmb y := hfz_y.ne
  let Pxy : B.Walk (fEmb x) (fEmb y) := Walk.cons hfx_z (Walk.cons hfz_y Walk.nil)
  have hPxy_path : Pxy.IsPath := by
    rw [Walk.isPath_def]; simp [Pxy, hfx_ne_fz, hfx_ne_fy, hfz_ne_fy]
  have hPxy_len : Pxy.length = 2 := rfl
  have hPxy_disj : ∀ w ∈ Pxy.support, ¬ inC C w := by
    intro w hw
    simp only [Pxy, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact hfDC x
    · exact hfDC z
    · exact hfDC y
  let Pyx : B.Walk (fEmb y) (fEmb x) := Pxy.reverse
  have hPyx_path : Pyx.IsPath := hPxy_path.reverse
  have hPyx_len : Pyx.length = 2 := by simp [Pyx, hPxy_len]
  have hPyx_disj : ∀ w ∈ Pyx.support, ¬ inC C w := by
    intro w hw; rw [Walk.support_reverse, List.mem_reverse] at hw; exact hPxy_disj w hw
  have hsame' : ((fEmb y).isLeft ∧ (fEmb x).isLeft) ∨ ((fEmb y).isRight ∧ (fEmb x).isRight) :=
    hsame.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩)
  -- Wait: c2m_s constructs a cycle in B using ONLY vertices of C and Pxy (which are in {inC C ∨ x ∨ y ∨ z})!
  -- Actually even simpler: run c2m_s inside B.induce {w | inC C w ∨ w = fEmb x ∨ w = fEmb y ∨ w = fEmb z}!
  -- Wait: hmidC is for any k with m <= k < m + d, and B.induce S is a subgraph of B.
  -- Notice in R2Data, for C2, `hnoMid2 : ∀ k, m ≤ k → k < m + d2 → ¬ (cG (2 * k) ⊑ B.induce {w | ¬ inC C1 w})`!
  -- So passing `B' := B.induce S` or restricting `B` to `B_sub` (which is `Fin a' ⊕ Fin b'`) works cleanly!
  -- Here `hmid` is just `∀ k, m ≤ k → k < m + d → ¬ (cG (2 * k) ⊑ B)` when we invoke `common_nbr_bound` on `B` (for C1) or on `R1` (for C2)!
  -- Let's use `hmid` directly (which is `∀ k, m ≤ k → k < m + d → ¬ (cG (2 * k) ⊑ B)`).
  have hforb_diff : ∀ m' : ℕ, m ≤ m' → m' < L →
      ∀ s ∈ Sx, ∀ r ∈ Sy, (s - r).val ≠ m' - 2 ∧ (r - s).val ≠ m' - 2 := by
    intro m' hm'1 hm'2 s hs r hr
    let d' := L - m'
    have hd'1 : 1 ≤ d' := by omega
    have hmd' : m' + d' = L := by omega
    let C' : CObj B m' d' :=
      { x := fun i => C.x (finCongr hmd' i)
        y := fun i => C.y (finCongr hmd' i)
        hx := fun i j h => (finCongr hmd').injective (C.hx h)
        hy := fun i j h => (finCongr hmd').injective (C.hy h)
        hxy := fun i => C.hxy (finCongr hmd' i)
        hyx := fun i => by
          have h := C.hyx (finCongr hmd' i)
          have heq : finCongr hmd' ⟨(i.val + 1) % (m' + d'), Nat.mod_lt _ (by omega)⟩ =
              ⟨((finCongr hmd' i).val + 1) % (m + d), Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext
            change (i.val + 1) % (m' + d') = (i.val + 1) % (m + d)
            exact congrArg ((i.val + 1) % ·) hmd'
          have h1 : B.Adj (inr (C.y (finCongr hmd' i)))
              (inl (C.x (finCongr hmd' ⟨(i.val + 1) % (m' + d'), Nat.mod_lt _ (by omega)⟩))) := by
            rw [heq]; exact h
          exact h1 }
    have hinC_eq : ∀ w, inC C' w ↔ inC C w := by
      intro w; cases w with
      | inl u =>
        simp only [inC, CObj.lSet, mem_image, mem_univ, true_and, C']
        constructor
        · rintro ⟨i, rfl⟩; exact ⟨finCongr hmd' i, rfl⟩
        · rintro ⟨i, rfl⟩; exact ⟨(finCongr hmd').symm i, by simp⟩
      | inr v =>
        simp only [inC, CObj.rSet, mem_image, mem_univ, true_and, C']
        constructor
        · rintro ⟨i, rfl⟩; exact ⟨finCongr hmd' i, rfl⟩
        · rintro ⟨i, rfl⟩; exact ⟨(finCongr hmd').symm i, by simp⟩
    letI : NeZero (m' + d') := ⟨by omega⟩
    have hmem_att : ∀ (v : Fin a ⊕ Fin b) (z : ZMod L), z ∈ attS C v →
        (z.val : ZMod (m' + d')) ∈ attS C' v := by
      intro v z hz
      have hzf : finCongr hmd' (zFin (z.val : ZMod (m' + d'))) = zFin z := by
        apply Fin.ext
        change (z.val : ZMod (m' + d')).val = z.val
        exact ZMod.val_natCast_of_lt (by have := ZMod.val_lt z; omega)
      cases v with
      | inl u =>
        simp only [attS, mem_filter, mem_univ, true_and] at hz ⊢
        change B.Adj (inl u) (inr (C.y (finCongr hmd' (zFin (z.val : ZMod (m' + d'))))))
        rw [hzf]; exact hz
      | inr w =>
        simp only [attS, mem_filter, mem_univ, true_and] at hz ⊢
        change B.Adj (inl (C.x (finCongr hmd' (zFin (z.val : ZMod (m' + d')))))) (inr w)
        rw [hzf]; exact hz
    have hval_sub : ∀ (a1 a2 : ZMod L),
        ((a1.val : ZMod (m' + d')) - (a2.val : ZMod (m' + d'))).val = (a1 - a2).val := by
      intro a1 a2
      have h1 : (a1.val : ZMod (m' + d')) - (a2.val : ZMod (m' + d')) =
          (((a1.val + L - a2.val) % (m' + d') : ℕ) : ZMod (m' + d')) := by
        have hlt1 := ZMod.val_lt a1
        have hlt2 := ZMod.val_lt a2
        rw [ZMod.natCast_mod]
        have hadd : a1.val + L - a2.val + a2.val = a1.val + (m' + d') := by omega
        have hcast : ((a1.val + L - a2.val : ℕ) : ZMod (m' + d')) + (a2.val : ZMod (m' + d')) =
            (a1.val : ZMod (m' + d')) := by
          rw [← Nat.cast_add, hadd, Nat.cast_add, ZMod.natCast_self, add_zero]
        exact (eq_sub_of_add_eq hcast).symm
      have h2 : a1 - a2 = (((a1.val + L - a2.val) % L : ℕ) : ZMod L) := by
        have hlt1 := ZMod.val_lt a1
        have hlt2 := ZMod.val_lt a2
        rw [ZMod.natCast_mod]
        have hadd : a1.val + L - a2.val + a2.val = a1.val + L := by omega
        have hcast : ((a1.val + L - a2.val : ℕ) : ZMod L) + (a2.val : ZMod L) = (a1.val : ZMod L) := by
          rw [← Nat.cast_add, hadd, Nat.cast_add, ZMod.natCast_self, add_zero]
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hcast
        exact (eq_sub_of_add_eq hcast).symm
      rw [h1, h2, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)),
          ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), hmd']
    constructor
    · intro hEq
      have hcyc := c2m_s (q := 1) (by omega) hd'1 (le_refl 1) (by omega) C' hsame Pxy hPxy_path
        (by omega) (fun w hw => (hinC_eq w).not.mpr (hPxy_disj w hw))
        (s.val : ZMod (m' + d')) (hmem_att _ s hs)
        (r.val : ZMod (m' + d')) (hmem_att _ r hr)
        (by rw [hval_sub]; omega)
      exact hmid m' hm'1 hm'2 hcyc
    · intro hEq
      have hcyc := c2m_s (q := 1) (by omega) hd'1 (le_refl 1) (by omega) C' hsame' Pyx hPyx_path
        (by omega) (fun w hw => (hinC_eq w).not.mpr (hPyx_disj w hw))
        (r.val : ZMod (m' + d')) (hmem_att _ r hr)
        (s.val : ZMod (m' + d')) (hmem_att _ s hs)
        (by rw [hval_sub]; omega)
      exact hmid m' hm'1 hm'2 hcyc
  have hneg_nat : ∀ c : ℕ, 1 ≤ c → c < L → (-(c : ZMod L)).val = L - c := by
    intro c hc1 hc
    have hcast : ((L - c : ℕ) : ZMod L) + (c : ZMod L) = 0 := by
      rw [← Nat.cast_add, show L - c + c = L by omega, ZMod.natCast_self]
    have hneg : -(c : ZMod L) = ((L - c : ℕ) : ZMod L) := (eq_neg_of_add_eq_zero_left hcast).symm
    rw [hneg, ZMod.val_natCast_of_lt (by omega)]
  have hSx_le : Sx.card ≤ dCSharp m d := hCC.1 m d (by omega) hd Sx hSx_forb
  have hSy_le : Sy.card ≤ dCSharp m d := hCC.1 m d (by omega) hd Sy hSy_forb
  change (d = 1 → 5 * (Sx.card + Sy.card) ≤ 4 * L) ∧ (d = 2 → 3 * (Sx.card + Sy.card) ≤ 2 * L)
  constructor
  · intro hd1
    by_cases hSne : Sx.Nonempty
    · by_cases hTne : Sy.Nonempty
      · have hfe := (hFE.1 L d (by omega) hd Sx Sy hSne hTne hSx_forb hSy_forb).2.2.1 hd1
        apply hfe
        · intro hmem
          obtain ⟨⟨s, r⟩, hsr, hsreq⟩ := mem_image.mp hmem
          rw [mem_product] at hsr
          have hbad := (hforb_diff m (le_refl m) (by omega) s hsr.1 r hsr.2).2
          have hval : (r - s).val = m - 2 := by
            have hrs : r - s = -((3 : ℕ) : ZMod L) := by
              have h1 : r - s = -(s - r) := by abel
              rw [h1, hsreq]; norm_num
            rw [hrs, hneg_nat 3 (by omega) (by omega)]; omega
          exact hbad hval
        · intro hmem
          obtain ⟨⟨s, r⟩, hsr, hsreq⟩ := mem_image.mp hmem
          rw [mem_product] at hsr
          have hbad := (hforb_diff m (le_refl m) (by omega) s hsr.1 r hsr.2).1
          have hval : (s - r).val = m - 2 := by
            have hsr' : s - r = -((3 : ℕ) : ZMod L) := by rw [hsreq]; norm_num
            rw [hsr', hneg_nat 3 (by omega) (by omega)]; omega
          exact hbad hval
      · rw [not_nonempty_iff_eq_empty] at hTne
        rw [hTne, card_empty, add_zero]
        unfold dCSharp at hSx_le
        dsimp only at hSx_le
        rw [if_pos hd1] at hSx_le
        split_ifs at hSx_le <;> omega
    · rw [not_nonempty_iff_eq_empty] at hSne
      rw [hSne, card_empty, zero_add]
      unfold dCSharp at hSy_le
      dsimp only at hSy_le
      rw [if_pos hd1] at hSy_le
      split_ifs at hSy_le <;> omega
  · intro hd2
    by_cases hSne : Sx.Nonempty
    · by_cases hTne : Sy.Nonempty
      · have hfe := (hFE.1 L d (by omega) hd Sx Sy hSne hTne hSx_forb hSy_forb).2.2.2 hd2
        apply hfe
        · intro hmem
          obtain ⟨⟨s, r⟩, hsr, hsreq⟩ := mem_image.mp hmem
          rw [mem_product] at hsr
          have hbad := (hforb_diff (m + 1) (by omega) (by omega) s hsr.1 r hsr.2).2
          have hval : (r - s).val = (m + 1) - 2 := by
            have hrs : r - s = -((3 : ℕ) : ZMod L) := by
              have h1 : r - s = -(s - r) := by abel
              rw [h1, hsreq]; norm_num
            rw [hrs, hneg_nat 3 (by omega) (by omega)]; omega
          exact hbad hval
        · intro hmem
          obtain ⟨⟨s, r⟩, hsr, hsreq⟩ := mem_image.mp hmem
          rw [mem_product] at hsr
          have hbad := (hforb_diff m (le_refl m) (by omega) s hsr.1 r hsr.2).2
          have hval : (r - s).val = m - 2 := by
            have hrs : r - s = -((4 : ℕ) : ZMod L) := by
              have h1 : r - s = -(s - r) := by abel
              rw [h1, hsreq]; norm_num
            rw [hrs, hneg_nat 4 (by omega) (by omega)]; omega
          exact hbad hval
        · intro hmem
          obtain ⟨⟨s, r⟩, hsr, hsreq⟩ := mem_image.mp hmem
          rw [mem_product] at hsr
          have hbad := (hforb_diff (m + 1) (by omega) (by omega) s hsr.1 r hsr.2).1
          have hval : (s - r).val = (m + 1) - 2 := by
            have hsr' : s - r = -((3 : ℕ) : ZMod L) := by rw [hsreq]; norm_num
            rw [hsr', hneg_nat 3 (by omega) (by omega)]; omega
          exact hbad hval
        · intro hmem
          obtain ⟨⟨s, r⟩, hsr, hsreq⟩ := mem_image.mp hmem
          rw [mem_product] at hsr
          have hbad := (hforb_diff m (le_refl m) (by omega) s hsr.1 r hsr.2).1
          have hval : (s - r).val = m - 2 := by
            have hsr' : s - r = -((4 : ℕ) : ZMod L) := by rw [hsreq]; norm_num
            rw [hsr', hneg_nat 4 (by omega) (by omega)]; omega
          exact hbad hval
      · rw [not_nonempty_iff_eq_empty] at hTne
        rw [hTne, card_empty, add_zero]
        unfold dCSharp at hSx_le
        dsimp only at hSx_le
        rw [if_neg (by omega), if_neg (by omega)] at hSx_le
        have hdiv : Sx.card ≤ 2 * L / 5 := le_trans hSx_le (le_of_eq (by dsimp only [L]; rw [hd2]))
        omega
    · rw [not_nonempty_iff_eq_empty] at hSne
      rw [hSne, card_empty, zero_add]
      unfold dCSharp at hSy_le
      dsimp only at hSy_le
      rw [if_neg (by omega), if_neg (by omega)] at hSy_le
      have hdiv : Sy.card ≤ 2 * L / 5 := le_trans hSy_le (le_of_eq (by dsimp only [L]; rw [hd2]))
      omega

lemma kappaWin_conflict {a b m d1 d2 : ℕ}
    (hm : 10 ≤ m) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2)
    (hTZ : TradeoffAndZipperEngines)
    {B : SG (Fin a ⊕ Fin b)}
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (C1 : CObj B m d1) (C2 : CObj B m d2)
    (hdisjC : ∀ z, ¬ (inC C1 z ∧ inC C2 z))
    {v w : Fin a ⊕ Fin b} (hvw : v ≠ w)
    (hsame : (v.isLeft ∧ w.isLeft) ∨ (v.isRight ∧ w.isRight))
    (hv1 : ¬ inC C1 v) (hv2 : ¬ inC C2 v)
    (hw1 : ¬ inC C1 w) (hw2 : ¬ inC C2 w)
    (hnm1 : ∀ z, z = v ∨ z = w → ∀ k : ℕ, m ≤ k → k < m + d1 → ¬ (cG (2 * k) ⊑ B.induce {q | inC C1 q ∨ q = z}))
    (hnm2 : ∀ z, z = v ∨ z = w → ∀ k : ℕ, m ≤ k → k < m + d2 → ¬ (cG (2 * k) ⊑ B.induce {q | inC C2 q ∨ q = z})) :
    letI : NeZero (m + d1) := ⟨by omega⟩
    letI : NeZero (m + d2) := ⟨by omega⟩
    1 ≤ (attS C1 v).card → 1 ≤ (attS C1 w).card →
    1 ≤ (attS C2 v).card → 1 ≤ (attS C2 w).card →
    kappaWin m d1 (attS C1 v).card (attS C1 w).card +
      kappaWin m d2 (attS C2 v).card (attS C2 w).card ≤ m - 3 := by
  letI : NeZero (m + d1) := ⟨by omega⟩
  letI : NeZero (m + d2) := ⟨by omega⟩
  intro hv1p hw1p hv2p hw2p
  let L1 := m + d1
  let L2 := m + d2
  let S1 := attS C1 v; let T1 := attS C1 w
  let S2 := attS C2 v; let T2 := attS C2 w
  let D1 := (S1 ×ˢ T1).image (fun p : ZMod L1 × ZMod L1 => p.1 - p.2)
  let D2 := (S2 ×ˢ T2).image (fun p : ZMod L2 × ZMod L2 => p.1 - p.2)
  have hS1ne : S1.Nonempty := card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hv1p)
  have hT1ne : T1.Nonempty := card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hw1p)
  have hS2ne : S2.Nonempty := card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hv2p)
  have hT2ne : T2.Nonempty := card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hw2p)
  have hk1 := hTZ.2.1 m d1 (by omega) hd1 S1 T1 hS1ne hT1ne
    (attS_zmod_forb (by omega) hd1 C1 v hv1 (hnm1 v (Or.inl rfl)))
    (attS_zmod_forb (by omega) hd1 C1 w hw1 (hnm1 w (Or.inr rfl)))
  have hk2 := hTZ.2.1 m d2 (by omega) hd2 S2 T2 hS2ne hT2ne
    (attS_zmod_forb (by omega) hd2 C2 v hv2 (hnm2 v (Or.inl rfl)))
    (attS_zmod_forb (by omega) hd2 C2 w hw2 (hnm2 w (Or.inr rfl)))
  let A1 : Finset ℕ := (Finset.Icc 1 (m - 3)).filter (fun r : ℕ => (r : ZMod L1) ∈ D1)
  let A2 : Finset ℕ := (Finset.Icc 1 (m - 3)).filter (fun r : ℕ => (r : ZMod L2) ∈ D2)
  have hk1' : kappaWin m d1 S1.card T1.card ≤ A1.card := by
    refine le_trans hk1 (le_of_eq ?_)
    refine card_bij (fun (z : ZMod L1) _ => z.val) ?_ ?_ ?_
    · intro z hz
      rw [mem_filter] at hz ⊢
      simp only [Finset.bind_def, Finset.mem_sup, Finset.mem_Icc] at hz
      obtain ⟨⟨r, ⟨hr1, hr2⟩, hzr⟩, hmemD⟩ := hz
      have hz_eq : z = (r : ZMod L1) := by simpa [pure] using hzr
      subst hz_eq
      have hv : (r : ZMod L1).val = r := ZMod.val_natCast_of_lt (by omega)
      rw [hv]
      exact ⟨Finset.mem_Icc.mpr ⟨hr1, hr2⟩, hmemD⟩
    · intro z1 _ z2 _ h; exact ZMod.val_injective L1 h
    · intro r hr
      rw [mem_filter, Finset.mem_Icc] at hr
      refine ⟨(r : ZMod L1), ?_, ZMod.val_natCast_of_lt (by omega)⟩
      rw [mem_filter]
      refine ⟨?_, hr.2⟩
      simp only [Finset.bind_def, Finset.mem_sup, Finset.mem_Icc]
      exact ⟨r, hr.1, by simp [pure]⟩
  have hk2' : kappaWin m d2 S2.card T2.card ≤ A2.card := by
    refine le_trans hk2 (le_of_eq ?_)
    refine card_bij (fun (z : ZMod L2) _ => z.val) ?_ ?_ ?_
    · intro z hz
      rw [mem_filter] at hz ⊢
      simp only [Finset.bind_def, Finset.mem_sup, Finset.mem_Icc] at hz
      obtain ⟨⟨r, ⟨hr1, hr2⟩, hzr⟩, hmemD⟩ := hz
      have hz_eq : z = (r : ZMod L2) := by simpa [pure] using hzr
      subst hz_eq
      have hv : (r : ZMod L2).val = r := ZMod.val_natCast_of_lt (by omega)
      rw [hv]
      exact ⟨Finset.mem_Icc.mpr ⟨hr1, hr2⟩, hmemD⟩
    · intro z1 _ z2 _ h; exact ZMod.val_injective L2 h
    · intro r hr
      rw [mem_filter, Finset.mem_Icc] at hr
      refine ⟨(r : ZMod L2), ?_, ZMod.val_natCast_of_lt (by omega)⟩
      rw [mem_filter]
      refine ⟨?_, hr.2⟩
      simp only [Finset.bind_def, Finset.mem_sup, Finset.mem_Icc]
      exact ⟨r, hr.1, by simp [pure]⟩
  let B2 : Finset ℕ := A2.image (fun r => m - 2 - r)
  have hB2_card : B2.card = A2.card := by
    refine card_image_of_injOn ?_
    intro r1 hr1 r2 hr2 heq
    rw [mem_coe, mem_filter, Finset.mem_Icc] at hr1 hr2
    dsimp only at heq
    omega
  have hB2_sub : B2 ⊆ Finset.Icc 1 (m - 3) := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
    rw [mem_filter, Finset.mem_Icc] at hr
    rw [Finset.mem_Icc]; omega
  have hdisj : Disjoint A1 B2 := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    rw [mem_filter, Finset.mem_Icc] at hr1
    obtain ⟨r2, hr2m, hr2eq⟩ := mem_image.mp hr2
    rw [mem_filter, Finset.mem_Icc] at hr2m
    obtain ⟨⟨a1, b1⟩, hab1, hdiff1⟩ := mem_image.mp hr1.2
    obtain ⟨⟨a2, b2⟩, hab2, hdiff2⟩ := mem_image.mp hr2m.2
    rw [mem_product] at hab1 hab2
    have hv1' : (a1 - b1).val = r := by rw [hdiff1, ZMod.val_natCast_of_lt (by omega)]
    have hv2' : (a2 - b2).val = r2 := by rw [hdiff2, ZMod.val_natCast_of_lt (by omega)]
    exact hN2m (c2m_2 (by omega) hd1 hd2 C1 C2 hdisjC hvw hsame hv1 hv2 hw1 hw2
      a1 hab1.1 b1 hab1.2 a2 hab2.1 b2 hab2.2 (by omega))
  have hun : A1 ∪ B2 ⊆ Finset.Icc 1 (m - 3) := union_subset (filter_subset _ _) hB2_sub
  have hcard_le : A1.card + A2.card ≤ m - 3 := by
    rw [← hB2_card, ← card_union_of_disjoint hdisj]
    calc (A1 ∪ B2).card ≤ (Finset.Icc 1 (m - 3)).card := card_le_card hun
      _ = m - 3 := by simp
  exact le_trans (Nat.add_le_add hk1' hk2') hcard_le

lemma no_cycle_of_small_right {a b k : ℕ} (hk : 2 ≤ k) (hb : b < k)
    (G : SG (Fin a ⊕ Fin b))
    (hG : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) :
    ¬ (cG (2 * k) ⊑ G) := by
  intro hcyc
  letI : NeZero k := ⟨by omega⟩
  obtain ⟨_, y, _, hy, _, _⟩ := unpC hk G hG hcyc
  have hle : k ≤ b := by
    calc k = (univ : Finset (Fin k)).card := (card_fin k).symm
      _ = (univ.image y).card := (card_image_of_injective _ hy).symm
      _ ≤ (univ : Finset (Fin b)).card := card_le_univ _
      _ = b := card_fin b
  omega

private lemma shift_and_one_eq (n k : ℕ) :
    ((n >>> k) &&& 1) = if n.testBit k then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  have hlt : n / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by omega)
  by_cases h : n / 2 ^ k % 2 = 1 <;> simp [h] <;> omega

private lemma shift_and_one_beq_one (n k : ℕ) :
    (((n >>> k) &&& 1) == 1) = n.testBit k := by
  rw [shift_and_one_eq]; cases n.testBit k <;> rfl

private lemma shift_and_one_beq_zero (n k : ℕ) :
    (((n >>> k) &&& 1) == 0) = !(n.testBit k) := by
  rw [shift_and_one_eq]; cases n.testBit k <;> rfl

private lemma one_shiftLeft_eq (k : ℕ) : (1 <<< k) = 2 ^ k := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private lemma foldl_or_bit (n : ℕ) (p : ℕ → Bool) :
    let m := (List.range n).foldl (fun acc x => if p x then acc ||| (1 <<< x) else acc) 0
    m < 2 ^ n ∧ ∀ k : ℕ, m.testBit k = (decide (k < n) && p k) := by
  induction n with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, Nat.pow_zero, Nat.zero_lt_one, Nat.zero_testBit,
      Nat.not_lt_zero, decide_false, Bool.false_and, implies_true, and_self]
  | succ n ih =>
    rcases ih with ⟨hlt, hbit⟩
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set m0 := (List.range n).foldl (fun acc x => if p x then acc ||| (1 <<< x) else acc) 0
    by_cases hp : p n = true
    · simp only [hp, ↓reduceIte]
      have hbit' : ∀ k : ℕ, (m0 ||| (1 <<< n)).testBit k = (decide (k < n + 1) && p k) := by
        intro k
        rw [Nat.testBit_or, hbit k, one_shiftLeft_eq, Nat.testBit_two_pow]
        by_cases hkn : k < n
        · have hne : n ≠ k := by omega
          have hk1 : k < n + 1 := by omega
          simp [hkn, hk1, hne]
        · by_cases hkeq : k = n
          · subst hkeq; simp [hp]
          · have h1 : ¬ (k < n + 1) := by omega
            have hne : n ≠ k := by omega
            simp [hkn, h1, hne]
      refine ⟨?_, hbit'⟩
      have hpow : 1 <<< n = 2 ^ n := one_shiftLeft_eq n
      have hle : m0 ||| 2 ^ n < 2 ^ (n + 1) := by
        apply Nat.or_lt_two_pow
        · exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
        · exact Nat.pow_lt_pow_right (by omega) (by omega)
      rw [hpow]; exact hle
    · have hpf : p n = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)), ?_⟩
      intro k
      rw [hbit k]
      by_cases hkn : k < n
      · have hk1 : k < n + 1 := by omega
        simp [hkn, hk1]
      · by_cases hkeq : k = n
        · subst hkeq; simp [hpf]
        · have h1 : ¬ (k < n + 1) := by omega
          simp [hkn, h1]

private noncomputable def maskOf (L : ℕ) [NeZero L] (A : Finset (ZMod L)) : ℕ :=
  (List.range L).foldl (fun acc (x : ℕ) => if decide ((x : ZMod L) ∈ A) then acc ||| (1 <<< x) else acc) 0

private lemma maskOf_lt (L : ℕ) [NeZero L] (A : Finset (ZMod L)) :
    maskOf L A < 1 <<< L := by
  unfold maskOf; rw [one_shiftLeft_eq]
  exact (foldl_or_bit L (fun x => decide ((x : ZMod L) ∈ A))).1

private lemma maskOf_testBit (L : ℕ) [NeZero L] (A : Finset (ZMod L)) (k : ℕ) :
    (maskOf L A).testBit k = (decide (k < L) && decide ((k : ZMod L) ∈ A)) := by
  unfold maskOf; exact (foldl_or_bit L (fun x => decide ((x : ZMod L) ∈ A))).2 k

private lemma popcntL_aux (n mask : ℕ) :
    (List.range n).foldl (fun acc x => acc + ((mask >>> x) &&& 1)) 0 =
      ((Finset.range n).filter fun x => mask.testBit x).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.range_add_one, Finset.filter_insert]
    rw [shift_and_one_eq]
    by_cases h : mask.testBit n = true
    · simp only [h, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp)]
    · have hf : mask.testBit n = false := Bool.eq_false_iff.mpr h
      simp [hf]

private lemma popcntL_maskOf (L : ℕ) [NeZero L] (A : Finset (ZMod L)) :
    popcntL L (maskOf L A) = A.card := by
  unfold popcntL
  rw [popcntL_aux]
  refine Finset.card_bij (fun x _ => (x : ZMod L)) ?_ ?_ ?_
  · intro x hx
    rw [mem_filter, Finset.mem_range] at hx
    have hb := maskOf_testBit L A x
    rw [hx.2] at hb
    simp [hx.1] at hb
    exact hb
  · intro x1 hx1 x2 hx2 heq
    rw [mem_filter, Finset.mem_range] at hx1 hx2
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hx1.1, ZMod.val_natCast_of_lt hx2.1] at hv
    exact hv
  · intro z hz
    refine ⟨z.val, ?_, ZMod.natCast_zmod_val z⟩
    rw [mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt z, ?_⟩
    rw [maskOf_testBit L A z.val]
    simp [ZMod.val_lt z, ZMod.natCast_zmod_val z, hz]

private lemma isDfreeMask_maskOf (L d : ℕ) [NeZero L] (hL : 1 ≤ L) (A : Finset (ZMod L))
    (hA : ∀ x ∈ A, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ A) :
    isDfreeMask L d (maskOf L A) = true := by
  unfold isDfreeMask
  rw [List.all_eq_true]
  intro x hx
  rw [List.mem_range] at hx
  rw [shift_and_one_beq_one, maskOf_testBit L A x]
  simp only [hx, decide_true, Bool.true_and]
  split_ifs with h_dec
  · have hxA : (x : ZMod L) ∈ A := of_decide_eq_true h_dec
    rw [List.all_eq_true]
    intro j hj
    rw [List.mem_range] at hj
    rw [shift_and_one_beq_zero, maskOf_testBit L A ((x + (j + 2)) % L)]
    have hmod : (x + (j + 2)) % L < L := Nat.mod_lt _ (by omega)
    have hnot : (((x + (j + 2)) % L : ℕ) : ZMod L) ∉ A := by
      have hcast : (((x + (j + 2)) % L : ℕ) : ZMod L) = (x : ZMod L) + ((j + 2 : ℕ) : ZMod L) := by
        rw [ZMod.natCast_mod, Nat.cast_add]
      rw [hcast]
      exact hA (x : ZMod L) hxA (j + 2) (by omega) (by omega)
    rw [decide_eq_false hnot]; simp [hmod]
  · rfl

private lemma foldl_max_ge_of_mem {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) {a : α} (ha : a ∈ l) :
    f a ≤ l.foldl (fun acc x => max acc (f x)) init := by
  have hmono : ∀ (xs : List α) (v : ℕ), v ≤ xs.foldl (fun acc x => max acc (f x)) v := by
    intro xs
    induction xs with
    | nil => intro v; exact le_refl v
    | cons x xs ih =>
      intro v
      simp only [List.foldl_cons]
      exact le_trans (Nat.le_max_left v (f x)) (ih _)
  induction l generalizing init with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | hxs
    · exact le_trans (Nat.le_max_right init (f a)) (hmono xs _)
    · exact ih (max init (f x)) hxs

private lemma bitwise_and_eq_of_testBit (a b : ℕ)
    (h : ∀ k : ℕ, a.testBit k = true → b.testBit k = true) :
    (a &&& b) = a := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  cases ha : a.testBit k
  · simp
  · simp [h k ha]

private lemma engine_exactMaxT :
    ∀ (L d : ℕ) [NeZero L], 2 ≤ L → 1 ≤ d →
      ∀ (forb : ℕ → Bool) (S T : Finset (ZMod L)),
        (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S) →
        (∀ y ∈ T, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T) →
        (∀ s ∈ S, ∀ t ∈ T, forb (s - t).val = false) →
        T.card ≤ exactMaxT L d forb S.card := by
  intro L d _ hL hd forb S T hS hT hforb
  have hshift : ∃ (S' T' : Finset (ZMod L)),
      S'.card = S.card ∧ T'.card = T.card ∧
      (S'.card = 0 ∨ (0 : ZMod L) ∈ S') ∧
      (∀ x ∈ S', ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S') ∧
      (∀ y ∈ T', ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T') ∧
      (∀ s ∈ S', ∀ t ∈ T', forb (s - t).val = false) := by
    by_cases hSne : S.Nonempty
    · obtain ⟨s0, hs0⟩ := hSne
      let S' := S.image (fun x => x - s0)
      let T' := T.image (fun y => y - s0)
      have hinj : Function.Injective (fun x : ZMod L => x - s0) := fun a b h => sub_left_inj.mp h
      refine ⟨S', T', Finset.card_image_of_injective S hinj, Finset.card_image_of_injective T hinj,
        Or.inr (mem_image.mpr ⟨s0, hs0, sub_self s0⟩), ?_, ?_, ?_⟩
      · intro x hx t ht2 htd hx2
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
        obtain ⟨b, hb, hbeq⟩ := mem_image.mp hx2
        have hba : b = a + (t : ZMod L) := by
          have : b - s0 = a + (t : ZMod L) - s0 := by rw [hbeq]; ring
          exact sub_left_inj.mp this
        exact hS a ha t ht2 htd (hba ▸ hb)
      · intro y hy t ht2 htd hy2
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
        obtain ⟨b, hb, hbeq⟩ := mem_image.mp hy2
        have hba : b = a + (t : ZMod L) := by
          have : b - s0 = a + (t : ZMod L) - s0 := by rw [hbeq]; ring
          exact sub_left_inj.mp this
        exact hT a ha t ht2 htd (hba ▸ hb)
      · intro s hs t ht
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hs
        obtain ⟨b, hb, rfl⟩ := mem_image.mp ht
        have : (a - s0) - (b - s0) = a - b := by ring
        rw [this]; exact hforb a ha b hb
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      exact ⟨S, T, rfl, rfl, Or.inl (by simp [hSne]), hS, hT, hforb⟩
  obtain ⟨S', T', hSc, hTc, h0S, hS', hT', hforb'⟩ := hshift
  let sm := maskOf L S'
  let tm := maskOf L T'
  let allDfree := (List.range (1 <<< L)).filter (fun m => isDfreeMask L d m)
  let sMasks := allDfree.filter fun m => popcntL L m == S.card && (S.card == 0 || (m &&& 1 == 1))
  have hsm_all : sm ∈ allDfree := by
    rw [List.mem_filter, List.mem_range]
    exact ⟨maskOf_lt L S', isDfreeMask_maskOf L d (by omega) S' hS'⟩
  have htm_all : tm ∈ allDfree := by
    rw [List.mem_filter, List.mem_range]
    exact ⟨maskOf_lt L T', isDfreeMask_maskOf L d (by omega) T' hT'⟩
  have hsm_mem : sm ∈ sMasks := by
    rw [List.mem_filter]
    refine ⟨hsm_all, ?_⟩
    rw [Bool.and_eq_true, beq_iff_eq, popcntL_maskOf L S']
    refine ⟨hSc, ?_⟩
    rcases h0S with h0 | h0
    · rw [Bool.or_eq_true]; left; exact beq_iff_eq.mpr (by omega)
    · rw [Bool.or_eq_true]; right
      have hbit0 := maskOf_testBit L S' 0
      have h0lt : 0 < L := by omega
      have : sm.testBit 0 = true := by
        dsimp only [sm]; rw [hbit0]; simp only [Nat.cast_zero]; rw [decide_eq_true h0]; simp [h0lt]
      have hs0 := shift_and_one_beq_one sm 0
      simpa using hs0.trans this
  unfold exactMaxT
  change T.card ≤ sMasks.foldl _ 0
  refine le_trans ?_ (foldl_max_ge_of_mem sMasks _ 0 hsm_mem)
  dsimp only
  let allowedT := (List.range L).foldl (fun acc t =>
    let ok := (List.range L).all fun s =>
      if (sm >>> s) &&& 1 == 1 then !(forb ((s + L - t) % L)) else true
    if ok then acc ||| (1 <<< t) else acc) 0
  have htm_sub : (tm &&& allowedT) == tm := by
    rw [beq_iff_eq]
    apply bitwise_and_eq_of_testBit
    intro k hk
    have htm_b := maskOf_testBit L T' k
    rw [hk] at htm_b
    have hkL : k < L := by
      by_contra h; simp [h] at htm_b
    have hkT : (k : ZMod L) ∈ T' := by
      simp only [hkL, decide_true, Bool.true_and] at htm_b; exact of_decide_eq_true htm_b.symm
    have hall_b := (foldl_or_bit L (fun t => (List.range L).all fun s =>
      if (sm >>> s) &&& 1 == 1 then !(forb ((s + L - t) % L)) else true)).2 k
    change allowedT.testBit k = true
    rw [hall_b]
    simp only [hkL, decide_true, Bool.true_and]
    rw [List.all_eq_true]
    intro s hs
    rw [List.mem_range] at hs
    rw [shift_and_one_beq_one, maskOf_testBit L S' s]
    simp only [hs, decide_true, Bool.true_and]
    split_ifs with h_dec
    · have hsS : (s : ZMod L) ∈ S' := of_decide_eq_true h_dec
      simp only [Bool.not_eq_true']
      have hval : ((s : ZMod L) - (k : ZMod L)).val = (s + L - k) % L := by
        have hcast : ((s : ZMod L) - (k : ZMod L)) = (((s + L - k) % L : ℕ) : ZMod L) := by
          rw [ZMod.natCast_mod]
          have : (s + L - k : ℕ) + k = s + L := by omega
          have h1 : (((s + L - k : ℕ) : ZMod L) + (k : ZMod L)) = (s : ZMod L) := by
            rw [← Nat.cast_add, this, Nat.cast_add, ZMod.natCast_self, add_zero]
          exact eq_sub_of_add_eq h1 |>.symm
        rw [hcast, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))]
      rw [← hval]
      exact hforb' (s : ZMod L) hsS (k : ZMod L) hkT
    · rfl
  have hge := foldl_max_ge_of_mem allDfree
    (fun tm' => if (tm' &&& allowedT) == tm' then popcntL L tm' else 0) 0 htm_all
  have hfold_eq : ∀ (xs : List ℕ) (init : ℕ),
      xs.foldl (fun b tm' => if (tm' &&& allowedT) == tm' then max b (popcntL L tm') else b) init =
      xs.foldl (fun b tm' => max b (if (tm' &&& allowedT) == tm' then popcntL L tm' else 0)) init := by
    intro xs
    induction xs with
    | nil => intro init; rfl
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons]
      by_cases hx : (x &&& allowedT) == x
      · simp only [hx, ↓reduceIte]; exact ih _
      · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.max_zero]; exact ih _
  rw [hfold_eq]
  refine le_trans ?_ hge
  dsimp only [tm]; rw [if_pos htm_sub, popcntL_maskOf L T', hTc]


private def CObj.reindex {a b m d h : ℕ} {B : SG (Fin a ⊕ Fin b)}
    (C : CObj B m d) (hh1 : 1 ≤ h) (hh2 : h < m + d) : CObj B h (m + d - h) := by
  have heq : h + (m + d - h) = m + d := by omega
  exact
    { x := fun i => C.x (finCongr heq i)
      y := fun i => C.y (finCongr heq i)
      hx := fun i j hij => (finCongr heq).injective (C.hx hij)
      hy := fun i j hij => (finCongr heq).injective (C.hy hij)
      hxy := fun i => C.hxy (finCongr heq i)
      hyx := fun i => by
        have h1 := C.hyx (finCongr heq i)
        have hf : finCongr heq ⟨(i.val + 1) % (h + (m + d - h)), Nat.mod_lt _ (by omega)⟩ =
            ⟨((finCongr heq i).val + 1) % (m + d), Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; change (i.val + 1) % (h + (m + d - h)) = (i.val + 1) % (m + d)
          exact congrArg ((i.val + 1) % ·) heq
        rwa [hf] }

private lemma inC_reindex {a b m d h : ℕ} {B : SG (Fin a ⊕ Fin b)}
    (C : CObj B m d) (hh1 : 1 ≤ h) (hh2 : h < m + d) (w : Fin a ⊕ Fin b) :
    inC (C.reindex hh1 hh2) w ↔ inC C w := by
  have heq : h + (m + d - h) = m + d := by omega
  cases w with
  | inl u =>
    simp only [inC, CObj.lSet, CObj.reindex, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨finCongr heq i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨(finCongr heq).symm i, by simp⟩
  | inr v =>
    simp only [inC, CObj.rSet, CObj.reindex, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨finCongr heq i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨(finCongr heq).symm i, by simp⟩

private lemma attS_reindex_mem {a b m d h : ℕ} (hh1 : 1 ≤ h) (hh2 : h < m + d)
    {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d) (v : Fin a ⊕ Fin b) :
    letI : NeZero (m + d) := ⟨by omega⟩
    letI : NeZero (h + (m + d - h)) := ⟨by omega⟩
    ∀ z ∈ attS C v, (z.val : ZMod (h + (m + d - h))) ∈ attS (C.reindex hh1 hh2) v := by
  letI : NeZero (m + d) := ⟨by omega⟩
  letI : NeZero (h + (m + d - h)) := ⟨by omega⟩
  have heq : h + (m + d - h) = m + d := by omega
  intro z hz
  have hzf : finCongr heq (zFin (z.val : ZMod (h + (m + d - h)))) = zFin z := by
    apply Fin.ext
    change (z.val : ZMod (h + (m + d - h))).val = z.val
    exact ZMod.val_natCast_of_lt (by have := ZMod.val_lt z; omega)
  cases v with
  | inl u =>
    simp only [attS, mem_filter, mem_univ, true_and] at hz ⊢
    change B.Adj (inl u) (inr (C.y (finCongr heq (zFin (z.val : ZMod (h + (m + d - h)))))))
    rw [hzf]; exact hz
  | inr w =>
    simp only [attS, mem_filter, mem_univ, true_and] at hz ⊢
    change B.Adj (inl (C.x (finCongr heq (zFin (z.val : ZMod (h + (m + d - h))))))) (inr w)
    rw [hzf]; exact hz

private lemma zmod_sub_val_reindex {L L' : ℕ} [NeZero L] [NeZero L'] (heq : L' = L) (a1 a2 : ZMod L) :
    ((a1.val : ZMod L') - (a2.val : ZMod L')).val = (a1 - a2).val := by
  subst heq
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

private def CObj.rev {a b m d : ℕ} (hL : 2 ≤ m + d) {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d) : CObj B m d where
  x := fun i => C.x ⟨m + d - 1 - i.val, by have := i.isLt; omega⟩
  y := fun i => C.y ⟨(2 * (m + d) - 2 - i.val) % (m + d), Nat.mod_lt _ (by omega)⟩
  hx := fun i j hij => by
    have h1 := Fin.mk.inj (C.hx hij)
    have := i.isLt; have := j.isLt; exact Fin.ext (by omega)
  hy := fun i j hij => by
    have h1 := Fin.mk.inj (C.hy hij)
    have hi := i.isLt; have hj := j.isLt
    have hm : ∀ k : ℕ, k < m + d → (2 * (m + d) - 2 - k) % (m + d) =
        if k ≤ m + d - 2 then m + d - 2 - k else m + d - 1 := by
      intro k hk
      by_cases hle : k ≤ m + d - 2
      · rw [if_pos hle]
        have : 2 * (m + d) - 2 - k = (m + d - 2 - k) + (m + d) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · rw [if_neg hle]
        have : 2 * (m + d) - 2 - k = m + d - 1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [hm i.val hi, hm j.val hj] at h1
    split_ifs at h1 <;> exact Fin.ext (by omega)
  hxy := fun i => by
    have hi := i.isLt
    have h := (C.hyx ⟨(2 * (m + d) - 2 - i.val) % (m + d), Nat.mod_lt _ (by omega)⟩).symm
    have hstep : (((2 * (m + d) - 2 - i.val) % (m + d)) + 1) % (m + d) = m + d - 1 - i.val := by
      by_cases hle : i.val ≤ m + d - 2
      · have h1 : (2 * (m + d) - 2 - i.val) % (m + d) = m + d - 2 - i.val := by
          have : 2 * (m + d) - 2 - i.val = (m + d - 2 - i.val) + (m + d) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show m + d - 2 - i.val + 1 = m + d - 1 - i.val by omega, Nat.mod_eq_of_lt (by omega)]
      · have hi_eq : i.val = m + d - 1 := by omega
        rw [hi_eq]
        have h1 : (2 * (m + d) - 2 - (m + d - 1)) % (m + d) = m + d - 1 := by
          have : 2 * (m + d) - 2 - (m + d - 1) = m + d - 1 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show m + d - 1 + 1 = m + d by omega, Nat.mod_self]; omega
    convert h using 3; exact Fin.ext hstep.symm
  hyx := fun i => by
    have hi := i.isLt
    have h := (C.hxy ⟨(2 * (m + d) - 2 - i.val) % (m + d), Nat.mod_lt _ (by omega)⟩).symm
    have hstep : m + d - 1 - (i.val + 1) % (m + d) = (2 * (m + d) - 2 - i.val) % (m + d) := by
      by_cases hle : i.val ≤ m + d - 2
      · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < m + d)]
        have h1 : (2 * (m + d) - 2 - i.val) % (m + d) = m + d - 2 - i.val := by
          have : 2 * (m + d) - 2 - i.val = (m + d - 2 - i.val) + (m + d) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]; omega
      · have hi_eq : i.val = m + d - 1 := by omega
        rw [hi_eq, show m + d - 1 + 1 = m + d by omega, Nat.mod_self, Nat.sub_zero]
        have : 2 * (m + d) - 2 - (m + d - 1) = m + d - 1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
    convert h using 3; exact Fin.ext hstep

private lemma inC_rev {a b m d : ℕ} (hL : 2 ≤ m + d) {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d)
    (w : Fin a ⊕ Fin b) : inC (C.rev hL) w ↔ inC C w := by
  cases w with
  | inl u =>
    simp only [inC, CObj.lSet, CObj.rev, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩; refine ⟨⟨m + d - 1 - i.val, by have := i.isLt; omega⟩, ?_⟩
      congr 1; apply Fin.ext; dsimp only; have := i.isLt; omega
  | inr v =>
    simp only [inC, CObj.rSet, CObj.rev, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩
      refine ⟨⟨(2 * (m + d) - 2 - i.val) % (m + d), Nat.mod_lt _ (by omega)⟩, ?_⟩
      congr 1; apply Fin.ext; dsimp only
      have hi := i.isLt
      by_cases hle : i.val ≤ m + d - 2
      · have h1 : (2 * (m + d) - 2 - i.val) % (m + d) = m + d - 2 - i.val := by
          have : 2 * (m + d) - 2 - i.val = (m + d - 2 - i.val) + (m + d) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        have : 2 * (m + d) - 2 - (m + d - 2 - i.val) = i.val + (m + d) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      · have hi_eq : i.val = m + d - 1 := by omega
        rw [hi_eq]
        have h1 : (2 * (m + d) - 2 - (m + d - 1)) % (m + d) = m + d - 1 := by
          have : 2 * (m + d) - 2 - (m + d - 1) = m + d - 1 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h1]

private lemma attS_rev_inl {a b m d : ℕ} [NeZero (m + d)] (hL : 2 ≤ m + d)
    {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d) (u : Fin a) (s : ZMod (m + d))
    (hs : s ∈ attS C (inl u)) :
    (((2 * (m + d) - 2 - s.val) % (m + d) : ℕ) : ZMod (m + d)) ∈ attS (C.rev hL) (inl u) := by
  simp only [attS, mem_filter, mem_univ, true_and] at hs ⊢
  change B.Adj (inl u) (inr (C.y ⟨(2 * (m + d) - 2 - (zFin (((2 * (m + d) - 2 - s.val) % (m + d) : ℕ) : ZMod (m + d))).val) % (m + d), _⟩))
  have hval : (zFin (((2 * (m + d) - 2 - s.val) % (m + d) : ℕ) : ZMod (m + d))).val = (2 * (m + d) - 2 - s.val) % (m + d) :=
    ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))
  have hs_lt := ZMod.val_lt s
  have hinv : (2 * (m + d) - 2 - (zFin (((2 * (m + d) - 2 - s.val) % (m + d) : ℕ) : ZMod (m + d))).val) % (m + d) = s.val := by
    rw [hval]
    by_cases hle : s.val ≤ m + d - 2
    · have h1 : (2 * (m + d) - 2 - s.val) % (m + d) = m + d - 2 - s.val := by
        have : 2 * (m + d) - 2 - s.val = (m + d - 2 - s.val) + (m + d) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have : 2 * (m + d) - 2 - (m + d - 2 - s.val) = s.val + (m + d) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hs_lt]
    · have h1 : s.val = m + d - 1 := by omega
      rw [h1]
      have h2 : (2 * (m + d) - 2 - (m + d - 1)) % (m + d) = m + d - 1 := by
        have : 2 * (m + d) - 2 - (m + d - 1) = m + d - 1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [h2, h2]
  have hfin : (⟨(2 * (m + d) - 2 - (zFin (((2 * (m + d) - 2 - s.val) % (m + d) : ℕ) : ZMod (m + d))).val) % (m + d),
      Nat.mod_lt _ (by omega)⟩ : Fin (m + d)) = zFin s := Fin.ext hinv
  rw [hfin]; exact hs

private lemma attS_rev_inr {a b m d : ℕ} [NeZero (m + d)] (hL : 2 ≤ m + d)
    {B : SG (Fin a ⊕ Fin b)} (C : CObj B m d) (w : Fin b) (t : ZMod (m + d))
    (ht : t ∈ attS C (inr w)) :
    ((m + d - 1 - t.val : ℕ) : ZMod (m + d)) ∈ attS (C.rev hL) (inr w) := by
  simp only [attS, mem_filter, mem_univ, true_and] at ht ⊢
  change B.Adj (inl (C.x ⟨m + d - 1 - (zFin ((m + d - 1 - t.val : ℕ) : ZMod (m + d))).val, _⟩)) (inr w)
  have ht_lt := ZMod.val_lt t
  have hval : (zFin ((m + d - 1 - t.val : ℕ) : ZMod (m + d))).val = m + d - 1 - t.val :=
    ZMod.val_natCast_of_lt (by omega)
  have hfin : (⟨m + d - 1 - (zFin ((m + d - 1 - t.val : ℕ) : ZMod (m + d))).val, by omega⟩ : Fin (m + d)) = zFin t := by
    apply Fin.ext; dsimp only; rw [hval]; dsimp only [zFin]; omega
  rw [hfin]; exact ht

/-- Direct 4-clique proof that any `C_{10}`-free graph on `C_{12}` has at most `16` edges. -/

private lemma forb_same_exactMaxT {a b aR bR m d : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    {B : SG (Fin a ⊕ Fin b)}
    (hnoMid : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cG (2 * k) ⊑ B))
    (C : CObj B m d) {R : SG (Fin aR ⊕ Fin bR)}
    (f : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v → B.Adj (f u) (f v))
    (hfDC : ∀ v, ¬ inC C (f v)) :
    letI : NeZero (m + d) := ⟨by omega⟩
    ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (m + d - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        (attS C (f y)).card ≤ exactMaxT (m + d) d forb (attS C (f x)).card := by
  letI : NeZero (m + d) := ⟨by omega⟩
  let L := m + d
  intro x y hxy hsame forb hforb
  have hnm : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < L → ¬ (cG (2 * k') ⊑ B.induce {q | inC C q ∨ q = f v}) :=
    fun v k' hk1 hk2 h => hnoMid k' hk1 hk2 (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩)
  refine engine_exactMaxT L d (by omega) hd forb (attS C (f x)) (attS C (f y))
    (attS_zmod_forb hm hd C (f x) (hfDC x) (hnm x))
    (attS_zmod_forb hm hd C (f y) (hfDC y) (hnm y)) ?_
  intro s hs t ht
  by_contra htf
  have htr : forb (s - t).val = true := Bool.eq_true_of_not_eq_false htf
  obtain ⟨h, hh1, hh2, j, hj1, hjr, P, hPp, hPl⟩ := hforb (s - t).val (ZMod.val_lt _) htr
  let hom : R →g B := { toFun := f, map_rel' := fun h1 => hfAdj _ _ h1 }
  let Q : B.Walk (f x) (f y) := P.map hom
  have hQp : Q.IsPath := hPp.map f.injective
  have hQl : Q.length = 2 * j := by rw [Walk.length_map, hPl]
  have hQdisj : ∀ z ∈ Q.support, ¬ inC C z := by
    intro z hz; rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨w, _, rfl⟩ := hz; exact hfDC w
  have hsame_f : ((f x).isLeft ∧ (f y).isLeft) ∨ ((f x).isRight ∧ (f y).isRight) := by
    have hlx := hfS x; have hly := hfS y
    cases hfx' : f x <;> cases hfy' : f y
    · exact Or.inl ⟨rfl, rfl⟩
    · rw [hfx'] at hlx; rw [hfy'] at hly; cases x <;> cases y <;> simp at hsame hlx hly
    · rw [hfx'] at hlx; rw [hfy'] at hly; cases x <;> cases y <;> simp at hsame hlx hly
    · exact Or.inr ⟨rfl, rfl⟩
  by_cases hr0 : (s - t).val = 0
  · -- s = t: common neighbor on C + Q gives C_{2*(j+1)} = C_{2*h}!
    have hh_eq : j + 1 = h := by omega
    have hst : s = t := sub_eq_zero.mp ((ZMod.natCast_zmod_val (s - t)).symm.trans (by rw [hr0, Nat.cast_zero]))
    subst hst
    have hex_z0 : ∃ z0 : Fin a ⊕ Fin b, inC C z0 ∧ B.Adj (f x) z0 ∧ B.Adj z0 (f y) := by
      rcases hsame_f with ⟨hxl, hyl⟩ | ⟨hxr, hyr⟩
      · cases hfx' : f x with
        | inr _ => rw [hfx'] at hxl; cases hxl
        | inl u1 => cases hfy' : f y with
          | inr _ => rw [hfy'] at hyl; cases hyl
          | inl u2 =>
            rw [hfx'] at hs; rw [hfy'] at ht
            exact ⟨inr (C.y (zFin s)), mem_image_of_mem C.y (mem_univ _), (mem_filter.mp hs).2, ((mem_filter.mp ht).2).symm⟩
      · cases hfx' : f x with
        | inl _ => rw [hfx'] at hxr; cases hxr
        | inr v1 => cases hfy' : f y with
          | inl _ => rw [hfy'] at hyr; cases hyr
          | inr v2 =>
            rw [hfx'] at hs; rw [hfy'] at ht
            exact ⟨inl (C.x (zFin s)), mem_image_of_mem C.x (mem_univ _), ((mem_filter.mp hs).2).symm, (mem_filter.mp ht).2⟩
    obtain ⟨z0, hz0_in, hxz0, hz0y⟩ := hex_z0
    have hQslen : Q.support.length = 2 * j + 1 := by rw [Walk.length_support, hQl]
    haveI : NeZero (2 * h) := ⟨by omega⟩
    let fCyc : Fin (2 * h) → Fin a ⊕ Fin b := fun i =>
      if hi : i.val < 2 * j + 1 then Q.support[i.val]'(by omega) else z0
    apply hnoMid h hh1 hh2
    refine cycleGraph_of_seq (by omega) fCyc ?_ ?_
    · intro i1 i2 hij; dsimp only [fCyc] at hij
      by_cases h1 : i1.val < 2 * j + 1 <;> by_cases h2 : i2.val < 2 * j + 1
      · rw [dif_pos h1, dif_pos h2] at hij
        exact Fin.ext (List.Nodup.getElem_inj_iff hQp.support_nodup |>.mp hij)
      · rw [dif_pos h1, dif_neg h2] at hij; exact absurd (hij ▸ List.getElem_mem (by omega)) (fun hm1 => hQdisj z0 hm1 hz0_in)
      · rw [dif_neg h1, dif_pos h2] at hij; exact absurd (hij.symm ▸ List.getElem_mem (by omega)) (fun hm1 => hQdisj z0 hm1 hz0_in)
      · exact Fin.ext (by omega)
    · intro i
      have hsucc := fin_val_add_one (by omega : 2 ≤ 2 * h) i
      dsimp only [fCyc]
      by_cases h1 : i.val < 2 * j
      · have hi1 : (i + 1).val = i.val + 1 := by rw [hsucc, if_pos (by omega)]
        rw [dif_pos (by omega), dif_pos (by omega)]
        have hg1 : Q.support[i.val]'(by omega) = Q.getVert i.val := (Walk.getVert_eq_support_getElem Q (by omega)).symm
        have hg2 : Q.support[(i + 1).val]'(by omega) = Q.getVert (i.val + 1) := by
          have := (Walk.getVert_eq_support_getElem Q (by omega : i.val + 1 ≤ Q.length)).symm; convert this using 2
        rw [hg1, hg2]; exact Q.adj_getVert_succ (by omega)
      · by_cases h2 : i.val = 2 * j
        · have hi1 : (i + 1).val = 2 * j + 1 := by rw [hsucc, if_pos (by omega)]; omega
          rw [dif_pos (by omega), dif_neg (by omega)]
          have hl : Q.support[i.val]'(by omega) = f y := by
            rw [← Walk.getVert_eq_support_getElem Q (by omega), h2, ← hQl]; exact Walk.getVert_length Q
          rw [hl]; exact hz0y.symm
        · have hi1 : (i + 1).val = 0 := by rw [hsucc, if_neg (by omega)]
          rw [dif_neg (by omega), dif_pos (by omega)]
          have hr' : Q.support[(i + 1).val]'(by omega) = f x := by
            rw [← Walk.getVert_eq_support_getElem Q (by omega), hi1]; exact Walk.getVert_zero Q
          rw [hr']; exact hxz0.symm
  · -- r > 0: reindex C to h and apply c2m_s (forward or reverse)!
    let C' := C.reindex (by omega : 1 ≤ h) hh2
    letI : NeZero (h + (m + d - h)) := ⟨by omega⟩
    have hQdisj' : ∀ z ∈ Q.support, ¬ inC C' z := fun z hz h => hQdisj z hz ((inC_reindex C (by omega) hh2 z).mp h)
    have hre : h + (m + d - h) = L := by omega
    rcases hjr with hfwd | hrev
    · exact hnoMid h hh1 hh2 (c2m_s (q := j) (by omega) (by omega) hj1 (by omega) C' hsame_f Q hQp hQl hQdisj'
        (s.val : ZMod (h + (m + d - h))) (attS_reindex_mem (by omega) hh2 C (f x) s hs)
        (t.val : ZMod (h + (m + d - h))) (attS_reindex_mem (by omega) hh2 C (f y) t ht)
        (by rw [zmod_sub_val_reindex hre s t]; omega))
    · have hts : (t - s).val = L - (s - t).val := by
        have h1 : (t - s) + (s - t) = 0 := by abel
        have h2 := congrArg ZMod.val h1; rw [ZMod.val_add, ZMod.val_zero] at h2
        have ha := ZMod.val_lt (t - s); have hb := ZMod.val_lt (s - t)
        change ((t - s).val + (s - t).val) % L = 0 at h2
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h2
        dsimp only [L] at hk ⊢
        have hpos : 0 < (s - t).val := by omega
        have hk1 : k = 1 := by
          rcases k with _ | _ | k'
          · omega
          · rfl
          · have : (m + d) * (k' + 1 + 1) ≥ 2 * (m + d) := by nlinarith
            omega
        subst hk1; omega
      have hsame_f' : ((f y).isLeft ∧ (f x).isLeft) ∨ ((f y).isRight ∧ (f x).isRight) :=
        hsame_f.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩)
      exact hnoMid h hh1 hh2 (c2m_s (q := j) (by omega) (by omega) hj1 (by omega) C' hsame_f' Q.reverse hQp.reverse
        (by simp [hQl]) (fun z hz => hQdisj' z (by rwa [Walk.support_reverse, List.mem_reverse] at hz))
        (t.val : ZMod (h + (m + d - h))) (attS_reindex_mem (by omega) hh2 C (f y) t ht)
        (s.val : ZMod (h + (m + d - h))) (attS_reindex_mem (by omega) hh2 C (f x) s hs)
        (by rw [zmod_sub_val_reindex hre t s, hts]; omega))

private lemma forb_opp_exactMaxT {a b aR bR m d : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    {B : SG (Fin a ⊕ Fin b)}
    (hnoMid : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cG (2 * k) ⊑ B))
    (C : CObj B m d) {R : SG (Fin aR ⊕ Fin bR)}
    (f : (Fin aR ⊕ Fin bR) ↪ (Fin a ⊕ Fin b))
    (hfS : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v → B.Adj (f u) (f v))
    (hfDC : ∀ v, ¬ inC C (f v)) :
    letI : NeZero (m + d) := ⟨by omega⟩
    ∀ x y, x.isLeft → y.isRight →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (m + d - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        (attS C (f y)).card ≤ exactMaxT (m + d) d forb (attS C (f x)).card ∧
        (attS C (f x)).card ≤ exactMaxT (m + d) d (fun r => forb ((m + d - r) % (m + d))) (attS C (f y)).card := by
  letI : NeZero (m + d) := ⟨by omega⟩
  let L := m + d
  intro x y hxl hyr forb hforb
  have hnm : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < L → ¬ (cG (2 * k') ⊑ B.induce {q | inC C q ∨ q = f v}) :=
    fun v k' hk1 hk2 h => hnoMid k' hk1 hk2 (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩)
  have hdisj_forb : ∀ s ∈ attS C (f x), ∀ t ∈ attS C (f y), forb (s - t).val = false := by
    intro s hs t ht
    by_contra htf
    have htr : forb (s - t).val = true := Bool.eq_true_of_not_eq_false htf
    obtain ⟨h, hh1, hh2, j, hj1, hjr, P, hPp, hPl⟩ := hforb (s - t).val (ZMod.val_lt _) htr
    have hfxl : (f x).isLeft := (hfS x).mpr hxl
    have hfyr : (f y).isRight := by cases hfy' : f y; exfalso; have := (hfS y).mp (by rw [hfy']; rfl); cases y <;> simp at this hyr; rfl
    cases hfx' : f x with
    | inr _ => rw [hfx'] at hfxl; cases hfxl
    | inl u1 => cases hfy' : f y with
      | inl _ => rw [hfy'] at hfyr; cases hfyr
      | inr w2 =>
        let hom : R →g B := { toFun := f, map_rel' := fun h1 => hfAdj _ _ h1 }
        let Q : B.Walk (inl u1) (inr w2) := (P.map hom).copy hfx' hfy'
        have hQp : Q.IsPath := by simpa [Q] using hPp.map f.injective
        have hQl : Q.length = 2 * (j - 1) + 1 := by simp [Q, hPl]; omega
        have hQdisj : ∀ z ∈ Q.support, ¬ inC C z := by
          intro z hz; have hz' : z ∈ (P.map hom).support := by simpa [Q] using hz
          rw [Walk.support_map, List.mem_map] at hz'; obtain ⟨w, _, rfl⟩ := hz'; exact hfDC w
        rw [hfx'] at hs; rw [hfy'] at ht
        let C' := C.reindex (by omega : 1 ≤ h) hh2
        letI : NeZero (h + (m + d - h)) := ⟨by omega⟩
        have hre : h + (m + d - h) = L := by omega
        have hQdisj' : ∀ z ∈ Q.support, ¬ inC C' z := fun z hz h1 => hQdisj z hz ((inC_reindex C (by omega) hh2 z).mp h1)
        rcases hjr with hfwd | ⟨hr_pos, hrev⟩
        · exact hnoMid h hh1 hh2 (c2m_o (q := j - 1) (by omega) (by omega) (by omega) C' Q hQp hQl hQdisj'
            (s.val : ZMod (h + (m + d - h))) (attS_reindex_mem (by omega) hh2 C (inl u1) s hs)
            (t.val : ZMod (h + (m + d - h))) (attS_reindex_mem (by omega) hh2 C (inr w2) t ht)
            (by rw [zmod_sub_val_reindex hre s t]; omega))
        · -- Backward arc on C': use C'.rev!
          have hL2 : 2 ≤ h + (m + d - h) := by omega
          let Cr := C'.rev hL2
          have hQdisj_r : ∀ z ∈ Q.support, ¬ inC Cr z := fun z hz h1 => hQdisj' z hz ((inC_rev hL2 C' z).mp h1)
          let s1 : ZMod (h + (m + d - h)) := (s.val : ZMod (h + (m + d - h)))
          let t1 : ZMod (h + (m + d - h)) := (t.val : ZMod (h + (m + d - h)))
          have hs1 : s1 ∈ attS C' (inl u1) := attS_reindex_mem (by omega) hh2 C (inl u1) s hs
          have ht1 : t1 ∈ attS C' (inr w2) := attS_reindex_mem (by omega) hh2 C (inr w2) t ht
          let sr : ZMod (h + (m + d - h)) := (((2 * (h + (m + d - h)) - 2 - s1.val) % (h + (m + d - h)) : ℕ) : ZMod (h + (m + d - h)))
          let tr : ZMod (h + (m + d - h)) := ((h + (m + d - h) - 1 - t1.val : ℕ) : ZMod (h + (m + d - h)))
          have hsr : sr ∈ attS Cr (inl u1) := attS_rev_inl hL2 C' u1 s1 hs1
          have htr' : tr ∈ attS Cr (inr w2) := attS_rev_inr hL2 C' w2 t1 ht1
          have hst_lt : (s - t).val < m + d := ZMod.val_lt (s - t)
          have hdiff_r : (sr - tr).val = h - 2 - (j - 1) := by
            have hs1v : s1.val = s.val := ZMod.val_natCast_of_lt (by have := ZMod.val_lt s; omega)
            have ht1v : t1.val = t.val := ZMod.val_natCast_of_lt (by have := ZMod.val_lt t; omega)
            have hst_val : (s1 - t1).val = (s - t).val := zmod_sub_val_reindex hre s t
            have hsr_eq : sr = -(s1 + (2 : ZMod (h + (m + d - h)))) := by
              dsimp only [sr]; rw [ZMod.natCast_mod]
              have hs1_lt := ZMod.val_lt s1
              have hadd : (2 * (h + (m + d - h)) - 2 - s1.val) + (s1.val + 2) = 2 * (h + (m + d - h)) := by omega
              have hcast : ((2 * (h + (m + d - h)) - 2 - s1.val : ℕ) : ZMod (h + (m + d - h))) + (s1 + 2) = 0 := by
                have : (s1 + 2 : ZMod (h + (m + d - h))) = ((s1.val + 2 : ℕ) : ZMod (h + (m + d - h))) := by
                  push_cast; rw [ZMod.natCast_zmod_val]
                rw [this, ← Nat.cast_add, hadd, Nat.cast_mul, ZMod.natCast_self, mul_zero]
              exact eq_neg_of_add_eq_zero_left hcast
            have htr_eq : tr = -(t1 + (1 : ZMod (h + (m + d - h)))) := by
              dsimp only [tr]
              have ht1_lt := ZMod.val_lt t1
              have hadd : (h + (m + d - h) - 1 - t1.val) + (t1.val + 1) = h + (m + d - h) := by omega
              have hcast : ((h + (m + d - h) - 1 - t1.val : ℕ) : ZMod (h + (m + d - h))) + (t1 + 1) = 0 := by
                have : (t1 + 1 : ZMod (h + (m + d - h))) = ((t1.val + 1 : ℕ) : ZMod (h + (m + d - h))) := by
                  push_cast; rw [ZMod.natCast_zmod_val]
                rw [this, ← Nat.cast_add, hadd, ZMod.natCast_self]
              exact eq_neg_of_add_eq_zero_left hcast
            have hsub_eq : sr - tr = ((L - (s - t).val - 1 : ℕ) : ZMod (h + (m + d - h))) := by
              rw [hsr_eq, htr_eq]
              have h1 : -(s1 + 2) - -(t1 + 1) = -((s1 - t1) + 1) := by ring
              rw [h1]
              have hst_lt : (s - t).val < L := ZMod.val_lt (s - t)
              have hadd : (L - (s - t).val - 1) + ((s1 - t1).val + 1) = h + (m + d - h) := by omega
              have hcast : ((L - (s - t).val - 1 : ℕ) : ZMod (h + (m + d - h))) + ((s1 - t1) + 1) = 0 := by
                have : ((s1 - t1) + 1 : ZMod (h + (m + d - h))) = (((s1 - t1).val + 1 : ℕ) : ZMod (h + (m + d - h))) := by
                  push_cast; rw [ZMod.natCast_zmod_val]
                rw [this, ← Nat.cast_add, hadd, ZMod.natCast_self]
              exact (eq_neg_of_add_eq_zero_left hcast).symm
            have hst_lt : (s - t).val < L := ZMod.val_lt (s - t)
            dsimp only [L] at hst_lt ⊢
            rw [hsub_eq, ZMod.val_natCast_of_lt (by omega)]; omega
          exact hnoMid h hh1 hh2 (c2m_o (q := j - 1) (by omega) (by omega) (by omega) Cr Q hQp hQl hQdisj_r sr hsr tr htr' hdiff_r)
  constructor
  · exact engine_exactMaxT L d (by omega) hd forb (attS C (f x)) (attS C (f y))
      (attS_zmod_forb hm hd C (f x) (hfDC x) (hnm x))
      (attS_zmod_forb hm hd C (f y) (hfDC y) (hnm y)) hdisj_forb
  · refine engine_exactMaxT L d (by omega) hd (fun r => forb ((L - r) % L)) (attS C (f y)) (attS C (f x))
      (attS_zmod_forb hm hd C (f y) (hfDC y) (hnm y))
      (attS_zmod_forb hm hd C (f x) (hfDC x) (hnm x)) ?_
    intro t ht s hs
    have hmod : (L - (t - s).val) % L = (s - t).val := by
      by_cases h0 : (t - s).val = 0
      · have hst : s = t := (sub_eq_zero.mp ((ZMod.natCast_zmod_val (t - s)).symm.trans (by rw [h0, Nat.cast_zero]))).symm
        subst hst; simp
      · have h1 : (t - s) + (s - t) = 0 := by abel
        have h2 := congrArg ZMod.val h1; rw [ZMod.val_add, ZMod.val_zero] at h2
        have ha := ZMod.val_lt (t - s); have hb := ZMod.val_lt (s - t)
        change ((t - s).val + (s - t).val) % L = 0 at h2
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h2
        dsimp only [L] at hk ⊢
        have hk1 : k = 1 := by
          rcases k with _ | _ | k'
          · omega
          · rfl
          · have : (m + d) * (k' + 1 + 1) ≥ 2 * (m + d) := by nlinarith
            omega
        subst hk1
        have hsub_eq : m + d - (t - s).val = (s - t).val := by omega
        rw [hsub_eq, Nat.mod_eq_of_lt hb]
    rw [hmod]; exact hdisj_forb s hs t ht


lemma build_R1 {m d1 : ℕ} {eCB : ℕ → ℕ → ℕ → ℕ}
    (hm : 10 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_hi : d1 ≤ 7)
    (hKn : KneserBounds) (hFE : FiniteEngines)
    (hCC : CrossAndChordEngines) (hTZ : TradeoffAndZipperEngines)
    (hVEC : ValidECBound eCB m)
    {B : SG (Fin (4 * m - 1) ⊕ Fin (4 * m - 2))}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (hB_noMid : ∀ k : ℕ, m ≤ k → k < m + d1 → ¬ (cG (2 * k) ⊑ B))
    (hge : (4 * m - 1) * (4 * m - 2) ≤
      3 * (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => B.Adj (inl p.1) (inr p.2)).card)
    (C1 : CObj B m d1)
    {R : SG (Fin (3 * m - 1 - d1) ⊕ Fin (3 * m - 2 - d1))}
    (f : (Fin (3 * m - 1 - d1) ⊕ Fin (3 * m - 2 - d1)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)))
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, m ≤ k → ¬ (cG (2 * k) ⊑ R))
    (hfS : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v ↔ B.Adj (f u) (f v))
    (hfLs : ∀ x : Fin (3 * m - 1 - d1), ∃ x0 : Fin (4 * m - 1), f (inl x) = inl x0 ∧ x0 ∉ C1.lSet)
    (hfRs : ∀ y : Fin (3 * m - 2 - d1), ∃ y0 : Fin (4 * m - 2), f (inr y) = inr y0 ∧ y0 ∉ C1.rSet)
    (hfLj : ∀ x0 : Fin (4 * m - 1), x0 ∉ C1.lSet → ∃ x : Fin (3 * m - 1 - d1), f (inl x) = inl x0)
    (hfRj : ∀ y0 : Fin (4 * m - 2), y0 ∉ C1.rSet → ∃ y : Fin (3 * m - 2 - d1), f (inr y) = inr y0)
    (hR_card : (univ.filter fun p : Fin (3 * m - 1 - d1) × Fin (3 * m - 2 - d1) =>
        R.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        p.1 ∉ C1.lSet ∧ p.2 ∉ C1.rSet ∧ B.Adj (inl p.1) (inr p.2)).card) :
    R1Data eCB m := by
  letI : NeZero (m + d1) := ⟨by omega⟩
  have hfDC : ∀ v, ¬ inC C1 (f v) := by
    intro v; cases v with
    | inl u => obtain ⟨x0, hfx, hx0⟩ := hfLs u; rw [hfx]; exact hx0
    | inr u => obtain ⟨y0, hfy, hy0⟩ := hfRs u; rw [hfy]; exact hy0
  have hnm : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d1 →
      ¬ (cG (2 * k') ⊑ B.induce {q | inC C1 q ∨ q = v}) :=
    fun v k' hk1 hk2 h => hB_noMid k' hk1 hk2 (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩)
  let w : Fin (3 * m - 1 - d1) ⊕ Fin (3 * m - 2 - d1) → ℕ := fun v => (attS C1 (f v)).card
  have hne : (univ : Finset (Fin (3 * m - 1 - d1) ⊕ Fin (3 * m - 2 - d1))).Nonempty :=
    ⟨inl ⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨vstar, _, hvstar_max⟩ := exists_max_image univ w hne
  let W0 := w vstar
  have hW0_le : W0 ≤ dCSharp m d1 :=
    attS_card_le_dCSharp (by omega) hd1_lo hCC C1 (f vstar) (hfDC vstar) (hnm (f vstar))
  have hw_le : ∀ v, w v ≤ W0 := fun v => hvstar_max v (mem_univ v)
  have hcross_eq : ∑ v : Fin (3 * m - 1 - d1) ⊕ Fin (3 * m - 2 - d1), w v =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C1.lSet ∧ p.2 ∉ C1.rSet) ∨ (p.1 ∉ C1.lSet ∧ p.2 ∈ C1.rSet)) ∧
          B.Adj (inl p.1) (inr p.2)).card := by
    have h1 := sa_cr C1 f C1.lSetᶜ C1.rSetᶜ
      disjoint_compl_left disjoint_compl_left
      (fun u => by obtain ⟨x0, hfx, hx0⟩ := hfLs u; exact ⟨x0, hfx, mem_compl.mpr hx0⟩)
      (fun v => by obtain ⟨y0, hfy, hy0⟩ := hfRs v; exact ⟨y0, hfy, mem_compl.mpr hy0⟩)
      (fun x0 hx0 => hfLj x0 (mem_compl.mp hx0))
      (fun y0 hy0 => hfRj y0 (mem_compl.mp hy0))
    rw [h1]; congr 1; ext p; simp [mem_compl]
  have heC_le : (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      p.1 ∈ C1.lSet ∧ p.2 ∈ C1.rSet ∧ B.Adj (inl p.1) (inr p.2)).card ≤ eCB m d1 W0 :=
    eC_le_validEC_of_v (by omega) hd1_lo (by omega) hVEC hBp C1 (f vstar) (hfDC vstar) (hnm (f vstar))
  have hpart := cfp B C1.lSet C1.rSet
  have hEdgeIneq : (4 * m - 1) * (4 * m - 2) ≤ 3 * (eCB m d1 W0 +
      (univ.filter fun p : Fin (3 * m - 1 - d1) × Fin (3 * m - 2 - d1) =>
        R.Adj (inl p.1) (inr p.2)).card + ∑ v, w v) := by
    rw [hR_card, hcross_eq]; omega
  refine ⟨d1, hd1_lo, hd1_hi, W0, hW0_le, R, w, hRb, hRf, hw_le, hEdgeIneq, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v _ k ℓ hk hpaths
    have hwin := forb_pf hm hd1_lo hk hBp hN2m C1 f hfS (fun a1 a2 h => (hfAdj a1 a2).mp h) hfDC hpaths
    exact tradeT_bound hm hd1_lo hk hKn hFE hCC hTZ (attS C1 (f u)) (attS C1 (f v))
      (attS_zmod_forb (by omega) hd1_lo C1 (f u) (hfDC u) (hnm (f u)))
      (attS_zmod_forb (by omega) hd1_lo C1 (f v) (hfDC v) (hnm (f v)))
      hwin
  · intro u v _ hsame aLen ha3 ham hpaths
    have hwin := zhWin_forb hm hd1_lo hd1_hi ha3 ham hN2m C1 f hfS (fun a1 a2 h => (hfAdj a1 a2).mp h) hfDC hsame hpaths
    have hzh3 : 3 ≤ zhWin m d1 aLen := by
      unfold zhWin; dsimp only; split_ifs <;> omega
    exact tradeT_bound hm hd1_lo hzh3 hKn hFE hCC hTZ (attS C1 (f u)) (attS C1 (f v))
      (attS_zmod_forb (by omega) hd1_lo C1 (f u) (hfDC u) (hnm (f u)))
      (attS_zmod_forb (by omega) hd1_lo C1 (f v) (hfDC v) (hnm (f v)))
      hwin
  · intro u v z huv huz hvz
    exact common_nbr_bound hm hd1_lo hFE hBp hB_noMid C1 f (fun a1 a2 h => (hfAdj a1 a2).mp h) hfDC hCC huv huz hvz
  · exact forb_same_exactMaxT (by omega) hd1_lo hB_noMid C1 f hfS (fun u v h => (hfAdj u v).mp h) hfDC
  · exact forb_opp_exactMaxT (by omega) hd1_lo hB_noMid C1 f hfS (fun u v h => (hfAdj u v).mp h) hfDC

/-! ### Part 4: Full 2-Cycle Kneser Soundness (`exactKneserFullForb`) -/

private lemma shift_and_one_eq_tb (n k : ℕ) : (((n >>> k) &&& 1) == 1) = n.testBit k := by
  rw [Nat.testBit, Nat.and_one_is_mod]; rcases Nat.mod_two_eq_zero_or_one (n >>> k) with h | h <;> simp [h]

private lemma foldl_or_bit_ms (n : ℕ) (p : ℕ → Bool) :
    (List.range n).foldl (fun acc i => if p i then acc ||| (1 <<< i) else acc) 0 < 2 ^ n ∧
    ∀ k : ℕ, ((List.range n).foldl (fun acc i => if p i then acc ||| (1 <<< i) else acc) 0).testBit k =
      (decide (k < n) && p k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set acc := (List.range n).foldl (fun acc i => if p i then acc ||| (1 <<< i) else acc) 0
    have hlt := ih.1; have htb := ih.2
    constructor
    · split_ifs
      · rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.or_lt_two_pow (lt_trans hlt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self n)))
          (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self n))
      · exact lt_trans hlt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self n))
    · intro k; split_ifs with hp
      · rw [Nat.testBit_or, htb k, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
        by_cases hkn : k < n
        · have hne : n ≠ k := by omega
          simp [hkn, Nat.lt_succ_of_lt hkn, hne]
        · by_cases heq : k = n
          · subst heq; simp [hp]
          · have h1 : ¬ (k < n + 1) := by omega
            simp [hkn, h1, show n ≠ k by omega]
      · rw [htb k]
        by_cases hkn : k < n
        · simp [hkn, Nat.lt_succ_of_lt hkn]
        · by_cases heq : k = n
          · subst heq; simp [Bool.eq_false_iff.mpr hp]
          · have h1 : ¬ (k < n + 1) := by omega
            simp [hkn, h1]

private noncomputable def zmodMask (L : ℕ) [NeZero L] (S : Finset (ZMod L)) : ℕ :=
  (List.range L).foldl (fun acc (x : ℕ) => if ((x : ZMod L) ∈ S) then acc ||| (1 <<< x) else acc) 0

private lemma zmodMask_spec (L : ℕ) [NeZero L] (S : Finset (ZMod L)) :
    zmodMask L S < 2 ^ L ∧
    ∀ k : ℕ, (zmodMask L S).testBit k = (decide (k < L) && decide ((k : ZMod L) ∈ S)) := by
  have h := foldl_or_bit_ms L (fun (x : ℕ) => decide ((x : ZMod L) ∈ S))
  have heq : zmodMask L S = (List.range L).foldl (fun acc (x : ℕ) => if decide ((x : ZMod L) ∈ S) then acc ||| (1 <<< x) else acc) 0 := by
    unfold zmodMask; congr 1; funext acc (x : ℕ); by_cases hx : (x : ZMod L) ∈ S <;> simp [hx]
  rw [heq]; exact h

private lemma popcntL_zmodMask (L : ℕ) [NeZero L] (S : Finset (ZMod L)) :
    popcntL L (zmodMask L S) = S.card := by
  have haux : ∀ n mk, (List.range n).foldl (fun acc x => acc + ((mk >>> x) &&& 1)) 0 =
      ((Finset.range n).filter fun x => mk.testBit x).card := by
    intro n mk; induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Finset.range_add_one, Finset.filter_insert]
      have hbit : ((mk >>> n) &&& 1) = if mk.testBit n then 1 else 0 := by
        rw [Nat.testBit, Nat.and_one_is_mod]; rcases Nat.mod_two_eq_zero_or_one (mk >>> n) with h | h <;> simp [h]
      rw [hbit]; by_cases h : mk.testBit n = true
      · simp only [h, ↓reduceIte]; rw [Finset.card_insert_of_notMem (by simp)]
      · have hf : mk.testBit n = false := Bool.eq_false_iff.mpr h; simp [hf]
  unfold popcntL; rw [haux]
  refine card_bij (fun x _ => (x : ZMod L)) ?_ ?_ ?_
  · intro x hx; rw [mem_filter, Finset.mem_range] at hx
    have hb := (zmodMask_spec L S).2 x; rw [hx.2] at hb; simp [hx.1] at hb; exact hb
  · intro x1 hx1 x2 hx2 h
    rw [mem_filter, Finset.mem_range] at hx1 hx2
    have h1 := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt hx1.1, ZMod.val_natCast_of_lt hx2.1] at h1
  · intro z hz
    refine ⟨z.val, mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt z), ?_⟩, ZMod.natCast_zmod_val z⟩
    rw [(zmodMask_spec L S).2 z.val]; simp [ZMod.val_lt z, hz]

private lemma isDfreeMask_zmodMask (L d : ℕ) [NeZero L] (hL : 0 < L) (S : Finset (ZMod L))
    (hforb : ∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S) :
    isDfreeMask L d (zmodMask L S) = true := by
  unfold isDfreeMask; rw [List.all_eq_true]; intro x hx; rw [List.mem_range] at hx
  rw [shift_and_one_eq_tb, (zmodMask_spec L S).2 x]
  by_cases hxS : (x : ZMod L) ∈ S
  · simp only [hx, hxS, decide_true, Bool.true_and, ↓reduceIte]
    rw [List.all_eq_true]; intro j hj; rw [List.mem_range] at hj
    have hbit : (((zmodMask L S >>> ((x + (j + 2)) % L)) &&& 1) == 0) = !((zmodMask L S).testBit ((x + (j + 2)) % L)) := by
      rw [Nat.testBit, Nat.and_one_is_mod]; rcases Nat.mod_two_eq_zero_or_one (zmodMask L S >>> ((x + (j + 2)) % L)) with h | h <;> simp [h]
    rw [hbit, (zmodMask_spec L S).2 ((x + (j + 2)) % L)]
    have hlt := Nat.mod_lt (x + (j + 2)) hL
    have hnot : (((x + (j + 2)) % L : ℕ) : ZMod L) ∉ S := by
      rw [ZMod.natCast_mod, Nat.cast_add]; exact hforb (x : ZMod L) hxS (j + 2) (by omega) (by omega)
    simp only [hlt, hnot, decide_true, decide_false, Bool.true_and, Bool.not_false]
  · simp [hx, hxS]

private lemma diffFullWinMask_testBit (L maxA : ℕ) [NeZero L] (S T : Finset (ZMod L)) (r : ℕ)
    (hr : ((diffFullWinMask L maxA (zmodMask L S) (zmodMask L T) >>> r) &&& 1 == 1) = true) :
    r < L ∧ ∃ s ∈ S, ∃ t ∈ T, (s - t).val = r ∨ (t - s).val = r := by
  rw [shift_and_one_eq_tb] at hr
  have hspec := (foldl_or_bit_ms maxA (fun r0 =>
    decide (r0 < L) && (List.range L).any fun s =>
      ((zmodMask L S >>> s) &&& 1 == 1) &&
      (((zmodMask L T >>> ((s + L - r0) % L)) &&& 1 == 1) || ((zmodMask L T >>> ((s + r0) % L)) &&& 1 == 1)))).2 r
  have heq : diffFullWinMask L maxA (zmodMask L S) (zmodMask L T) =
      (List.range maxA).foldl (fun acc r0 =>
        if (decide (r0 < L) && (List.range L).any fun s =>
          ((zmodMask L S >>> s) &&& 1 == 1) &&
          (((zmodMask L T >>> ((s + L - r0) % L)) &&& 1 == 1) || ((zmodMask L T >>> ((s + r0) % L)) &&& 1 == 1)))
        then acc ||| (1 <<< r0) else acc) 0 := by
    unfold diffFullWinMask; congr 1; funext acc r0
    by_cases h1 : r0 < L <;> simp [h1]
  rw [heq, hspec] at hr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range, Bool.or_eq_true] at hr
  rcases hr with ⟨_, hrL, s, hsL, hsS, ht1 | ht2⟩
  · rw [shift_and_one_eq_tb, (zmodMask_spec L S).2 s] at hsS; simp [hsL] at hsS
    rw [shift_and_one_eq_tb, (zmodMask_spec L T).2 ((s + L - r) % L)] at ht1
    simp only [Nat.mod_lt _ (NeZero.pos L), decide_true, Bool.true_and, decide_eq_true_eq] at ht1
    refine ⟨hrL, (s : ZMod L), hsS, (((s + L - r) % L : ℕ) : ZMod L), ht1, Or.inl ?_⟩
    rw [ZMod.natCast_mod]
    have hsub : (s : ZMod L) - ((s + L - r : ℕ) : ZMod L) = (r : ZMod L) := by
      have hadd : (s + L - r) + r = s + L := by omega
      have hcast : ((s + L - r : ℕ) : ZMod L) + (r : ZMod L) = (s : ZMod L) := by
        rw [← Nat.cast_add, hadd, Nat.cast_add, ZMod.natCast_self, add_zero]
      exact (eq_sub_of_add_eq' hcast).symm
    rw [hsub, ZMod.val_natCast_of_lt hrL]
  · rw [shift_and_one_eq_tb, (zmodMask_spec L S).2 s] at hsS; simp [hsL] at hsS
    rw [shift_and_one_eq_tb, (zmodMask_spec L T).2 ((s + r) % L)] at ht2
    simp only [Nat.mod_lt _ (NeZero.pos L), decide_true, Bool.true_and, decide_eq_true_eq] at ht2
    refine ⟨hrL, (s : ZMod L), hsS, (((s + r) % L : ℕ) : ZMod L), ht2, Or.inr ?_⟩
    rw [ZMod.natCast_mod]
    have hsub : ((s + r : ℕ) : ZMod L) - (s : ZMod L) = (r : ZMod L) := by push_cast; ring
    rw [hsub, ZMod.val_natCast_of_lt hrL]

private lemma exactKneserFullForb_sound {a b m d1 d2 : ℕ}
    (hm : 5 ≤ m) (hd1 : 1 ≤ d1) (hd12 : d1 ≤ d2)
    {B : SG (Fin a ⊕ Fin b)}
    (hB_noMid : ∀ k : ℕ, m ≤ k → k < m + d1 → ¬ (cG (2 * k) ⊑ B))
    (C1 : CObj B m d1) (C2 : CObj B m d2)
    (hdisjC : ∀ z, ¬ (inC C1 z ∧ inC C2 z))
    {v w : Fin a ⊕ Fin b} (hvw : v ≠ w)
    (hsame : (v.isLeft ∧ w.isLeft) ∨ (v.isRight ∧ w.isRight))
    (hv1 : ¬ inC C1 v) (hv2 : ¬ inC C2 v) (hw1 : ¬ inC C1 w) (hw2 : ¬ inC C2 w)
    (hnm1 : ∀ z, z = v ∨ z = w → ∀ k : ℕ, m ≤ k → k < m + d1 → ¬ (cG (2 * k) ⊑ B.induce {q | inC C1 q ∨ q = z}))
    (hnm2 : ∀ z, z = v ∨ z = w → ∀ k : ℕ, m ≤ k → k < m + d2 → ¬ (cG (2 * k) ⊑ B.induce {q | inC C2 q ∨ q = z})) :
    letI : NeZero (m + d1) := ⟨by omega⟩
    letI : NeZero (m + d2) := ⟨by omega⟩
    exactKneserFullForb m d1 d2 (attS C1 v).card (attS C1 w).card (attS C2 v).card (attS C2 w).card = false := by
  letI : NeZero (m + d1) := ⟨by omega⟩
  letI : NeZero (m + d2) := ⟨by omega⟩
  by_contra hne
  have htr : exactKneserFullForb m d1 d2 (attS C1 v).card (attS C1 w).card (attS C2 v).card (attS C2 w).card = true :=
    Bool.eq_true_of_not_eq_false hne
  unfold exactKneserFullForb at htr
  by_cases h0 : (attS C1 v).card = 0 ∨ (attS C1 w).card = 0 ∨ (attS C2 v).card = 0 ∨ (attS C2 w).card = 0
  · rw [if_pos h0] at htr; cases htr
  · rw [if_neg h0] at htr
    push_neg at h0
    rcases h0 with ⟨hp1, hq1, hp2, hq2⟩
    let L1 := m + d1; let L2 := m + d2
    obtain ⟨s1_0, hs1_0⟩ := card_pos.mp (Nat.pos_of_ne_zero hp1)
    obtain ⟨s2_0, hs2_0⟩ := card_pos.mp (Nat.pos_of_ne_zero hp2)
    let S1' : Finset (ZMod L1) := (attS C1 v).image (· - s1_0)
    let T1' : Finset (ZMod L1) := (attS C1 w).image (· - s1_0)
    let S2' : Finset (ZMod L2) := (attS C2 v).image (· - s2_0)
    let T2' : Finset (ZMod L2) := (attS C2 w).image (· - s2_0)
    have hshift_forb : ∀ (L d : ℕ) [NeZero L] (A : Finset (ZMod L)) (c : ZMod L),
        (∀ x ∈ A, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ A) →
        ∀ x ∈ A.image (· - c), ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ A.image (· - c) := by
      intro L d _ A c hf x hx t ht1 ht2 hmem
      obtain ⟨a0, ha0, rfl⟩ := mem_image.mp hx
      obtain ⟨b0, hb0, hbe⟩ := mem_image.mp hmem
      have : b0 = a0 + (t : ZMod L) := by linear_combination hbe
      subst this; exact hf a0 ha0 t ht1 ht2 hb0
    have hS1'c : S1'.card = (attS C1 v).card := card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
    have hT1'c : T1'.card = (attS C1 w).card := card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
    have hS2'c : S2'.card = (attS C2 v).card := card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
    have hT2'c : T2'.card = (attS C2 w).card := card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
    have h0S1' : (0 : ZMod L1) ∈ S1' := mem_image.mpr ⟨s1_0, hs1_0, sub_self s1_0⟩
    have h0S2' : (0 : ZMod L2) ∈ S2' := mem_image.mpr ⟨s2_0, hs2_0, sub_self s2_0⟩
    let sm1 := zmodMask L1 S1'; let tm1 := zmodMask L1 T1'
    let sm2 := zmodMask L2 S2'; let tm2 := zmodMask L2 T2'
    have hsh1 : 1 <<< L1 = 2 ^ L1 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hsh2 : 1 <<< L2 = 2 ^ L2 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hsm1_in : sm1 ∈ ((List.range (1 <<< L1)).filter fun mk => isDfreeMask L1 d1 mk).filter fun mk =>
        popcntL L1 mk == (attS C1 v).card && (mk &&& 1 == 1) := by
      simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨by rw [hsh1]; exact (zmodMask_spec L1 S1').1,
        isDfreeMask_zmodMask L1 d1 (by omega) S1' (hshift_forb L1 d1 _ s1_0 (attS_zmod_forb hm hd1 C1 v hv1 (hnm1 v (Or.inl rfl))))⟩,
        by rw [popcntL_zmodMask, hS1'c], ?_⟩
      have hb := (zmodMask_spec L1 S1').2 0
      rw [← shift_and_one_eq_tb, Nat.shiftRight_zero] at hb
      simp only [show 0 < L1 by omega, Nat.cast_zero, h0S1', decide_true, Bool.true_and] at hb
      exact beq_iff_eq.mp hb
    have htm1_in : tm1 ∈ ((List.range (1 <<< L1)).filter fun mk => isDfreeMask L1 d1 mk).filter fun mk =>
        popcntL L1 mk == (attS C1 w).card := by
      simp only [List.mem_filter, List.mem_range, beq_iff_eq]
      exact ⟨⟨by rw [hsh1]; exact (zmodMask_spec L1 T1').1,
        isDfreeMask_zmodMask L1 d1 (by omega) T1' (hshift_forb L1 d1 _ s1_0 (attS_zmod_forb hm hd1 C1 w hw1 (hnm1 w (Or.inr rfl))))⟩,
        by rw [popcntL_zmodMask, hT1'c]⟩
    have hsm2_in : sm2 ∈ ((List.range (1 <<< L2)).filter fun mk => isDfreeMask L2 d2 mk).filter fun mk =>
        popcntL L2 mk == (attS C2 v).card && (mk &&& 1 == 1) := by
      simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨by rw [hsh2]; exact (zmodMask_spec L2 S2').1,
        isDfreeMask_zmodMask L2 d2 (by omega) S2' (hshift_forb L2 d2 _ s2_0 (attS_zmod_forb hm (by omega) C2 v hv2 (hnm2 v (Or.inl rfl))))⟩,
        by rw [popcntL_zmodMask, hS2'c], ?_⟩
      have hb := (zmodMask_spec L2 S2').2 0
      rw [← shift_and_one_eq_tb, Nat.shiftRight_zero] at hb
      simp only [show 0 < L2 by omega, Nat.cast_zero, h0S2', decide_true, Bool.true_and] at hb
      exact beq_iff_eq.mp hb
    have htm2_in : tm2 ∈ ((List.range (1 <<< L2)).filter fun mk => isDfreeMask L2 d2 mk).filter fun mk =>
        popcntL L2 mk == (attS C2 w).card := by
      simp only [List.mem_filter, List.mem_range, beq_iff_eq]
      exact ⟨⟨by rw [hsh2]; exact (zmodMask_spec L2 T2').1,
        isDfreeMask_zmodMask L2 d2 (by omega) T2' (hshift_forb L2 d2 _ s2_0 (attS_zmod_forb hm (by omega) C2 w hw2 (hnm2 w (Or.inr rfl))))⟩,
        by rw [popcntL_zmodMask, hT2'c]⟩
    have hm1_in : diffFullWinMask L1 (m + d1 - 1) sm1 tm1 ∈
        ((((List.range (1 <<< L1)).filter fun mk => isDfreeMask L1 d1 mk).filter fun mk =>
            popcntL L1 mk == (attS C1 v).card && (mk &&& 1 == 1)).flatMap fun sm =>
          (((List.range (1 <<< L1)).filter fun mk => isDfreeMask L1 d1 mk).filter fun mk =>
            popcntL L1 mk == (attS C1 w).card).map fun tm => diffFullWinMask L1 (m + d1 - 1) sm tm).eraseDups := by
      rw [List.mem_eraseDups, List.mem_flatMap]
      exact ⟨sm1, hsm1_in, List.mem_map.mpr ⟨tm1, htm1_in, rfl⟩⟩
    have hm2_in : diffFullWinMask L2 (m + d1 - 1) sm2 tm2 ∈
        ((((List.range (1 <<< L2)).filter fun mk => isDfreeMask L2 d2 mk).filter fun mk =>
            popcntL L2 mk == (attS C2 v).card && (mk &&& 1 == 1)).flatMap fun sm =>
          (((List.range (1 <<< L2)).filter fun mk => isDfreeMask L2 d2 mk).filter fun mk =>
            popcntL L2 mk == (attS C2 w).card).map fun tm => diffFullWinMask L2 (m + d1 - 1) sm tm).eraseDups := by
      rw [List.mem_eraseDups, List.mem_flatMap]
      exact ⟨sm2, hsm2_in, List.mem_map.mpr ⟨tm2, htm2_in, rfl⟩⟩
    dsimp only at htr
    have hhit := List.all_eq_true.mp (List.all_eq_true.mp htr _ hm1_in) _ hm2_in
    rw [List.any_eq_true] at hhit; obtain ⟨dh, hdh, hhit2⟩ := hhit; rw [List.mem_range] at hdh
    rw [List.any_eq_true] at hhit2; obtain ⟨r1, hr1, hbits⟩ := hhit2; rw [List.mem_range] at hr1
    rw [Bool.and_eq_true] at hbits
    let h := m + dh; let r2 := h - r1 - 2
    obtain ⟨_, s1', hs1', t1', ht1', hd1_eq⟩ := diffFullWinMask_testBit L1 (m + d1 - 1) S1' T1' r1 hbits.1
    obtain ⟨_, s2', hs2', t2', ht2', hd2_eq⟩ := diffFullWinMask_testBit L2 (m + d1 - 1) S2' T2' r2 hbits.2
    obtain ⟨a1, ha1, rfl⟩ := mem_image.mp hs1'; obtain ⟨b1, hb1, rfl⟩ := mem_image.mp ht1'
    obtain ⟨a2, ha2, rfl⟩ := mem_image.mp hs2'; obtain ⟨b2, hb2, rfl⟩ := mem_image.mp ht2'
    have hsub1 : (a1 - s1_0) - (b1 - s1_0) = a1 - b1 := by ring
    have hsub1' : (b1 - s1_0) - (a1 - s1_0) = b1 - a1 := by ring
    have hsub2 : (a2 - s2_0) - (b2 - s2_0) = a2 - b2 := by ring
    have hsub2' : (b2 - s2_0) - (a2 - s2_0) = b2 - a2 := by ring
    rw [hsub1, hsub1'] at hd1_eq; rw [hsub2, hsub2'] at hd2_eq
    -- Reindex C1 and C2 to h (and reverse if needed so (a - b).val = r)!
    have hh1 : 5 ≤ h := by omega
    have hh2_1 : h < L1 := by omega
    have hh2_2 : h < L2 := by omega
    letI : NeZero (h + (L1 - h)) := ⟨by omega⟩
    letI : NeZero (h + (L2 - h)) := ⟨by omega⟩
    have hre1 : h + (L1 - h) = L1 := by omega
    have hre2 : h + (L2 - h) = L2 := by omega
    have hpick : ∀ (d : ℕ) [NeZero (m + d)] (hd : 1 ≤ d) (hh_lt : h < m + d) (C : CObj B m d)
        (a0 b0 : ZMod (m + d)) (ha0 : a0 ∈ attS C v) (hb0 : b0 ∈ attS C w) (r : ℕ)
        (hr_eq : (a0 - b0).val = r ∨ (b0 - a0).val = r),
        letI : NeZero (h + (m + d - h)) := ⟨by omega⟩
        ∃ (C' : CObj B h (m + d - h)) (a' b' : ZMod (h + (m + d - h))),
          (∀ z, inC C' z ↔ inC C z) ∧ a' ∈ attS C' v ∧ b' ∈ attS C' w ∧ (a' - b').val = r := by
      intro d _ hd hh_lt C a0 b0 ha0 hb0 r hr_eq
      letI : NeZero (h + (m + d - h)) := ⟨by omega⟩
      have hre : h + (m + d - h) = m + d := by omega
      let Ci := C.reindex (by omega : 1 ≤ h) hh_lt
      let a1' : ZMod (h + (m + d - h)) := (a0.val : ZMod (h + (m + d - h)))
      let b1' : ZMod (h + (m + d - h)) := (b0.val : ZMod (h + (m + d - h)))
      have ha1' : a1' ∈ attS Ci v := attS_reindex_mem (by omega) hh_lt C v a0 ha0
      have hb1' : b1' ∈ attS Ci w := attS_reindex_mem (by omega) hh_lt C w b0 hb0
      rcases hr_eq with hfwd | hrev
      · exact ⟨Ci, a1', b1', inC_reindex C (by omega) hh_lt, ha1', hb1', by rw [zmod_sub_val_reindex hre a0 b0]; exact hfwd⟩
      · have hL2' : 2 ≤ h + (m + d - h) := by omega
        let Cr := Ci.rev hL2'
        have hinCr : ∀ z, inC Cr z ↔ inC C z := fun z => (inC_rev hL2' Ci z).trans (inC_reindex C (by omega) hh_lt z)
        rcases hsame with ⟨hvl, hwl⟩ | ⟨hvr, hwr⟩
        · cases hv' : v with
          | inr _ => rw [hv'] at hvl; cases hvl
          | inl u1 => cases hw' : w with
            | inr _ => rw [hw'] at hwl; cases hwl
            | inl u2 =>
              rw [hv'] at ha1'; rw [hw'] at hb1'
              let ar := (((2 * (h + (m + d - h)) - 2 - a1'.val) % (h + (m + d - h)) : ℕ) : ZMod (h + (m + d - h)))
              let br := (((2 * (h + (m + d - h)) - 2 - b1'.val) % (h + (m + d - h)) : ℕ) : ZMod (h + (m + d - h)))
              have har : ar ∈ attS Cr (inl u1) := attS_rev_inl hL2' Ci u1 a1' ha1'
              have hbr : br ∈ attS Cr (inl u2) := attS_rev_inl hL2' Ci u2 b1' hb1'
              have hsub_rev : ar - br = b1' - a1' := by
                have hmk : ∀ z : ZMod (h + (m + d - h)),
                    (((2 * (h + (m + d - h)) - 2 - z.val) % (h + (m + d - h)) : ℕ) : ZMod (h + (m + d - h))) = -(z + 2) := by
                  intro z; rw [ZMod.natCast_mod]
                  have hzlt := ZMod.val_lt z
                  have hadd : (2 * (h + (m + d - h)) - 2 - z.val) + (z.val + 2) = 2 * (h + (m + d - h)) := by omega
                  have hc : ((2 * (h + (m + d - h)) - 2 - z.val : ℕ) : ZMod (h + (m + d - h))) + (z + 2) = 0 := by
                    have : (z + 2 : ZMod (h + (m + d - h))) = ((z.val + 2 : ℕ) : ZMod (h + (m + d - h))) := by
                      push_cast; rw [ZMod.natCast_zmod_val]
                    rw [this, ← Nat.cast_add, hadd, Nat.cast_mul, ZMod.natCast_self, mul_zero]
                  exact eq_neg_of_add_eq_zero_left hc
                dsimp only [ar, br]; rw [hmk a1', hmk b1']; ring
              refine ⟨Cr, ar, br, hinCr, har, hbr, ?_⟩
              rw [hsub_rev, zmod_sub_val_reindex hre b0 a0]; exact hrev
        · cases hv' : v with
          | inl _ => rw [hv'] at hvr; cases hvr
          | inr u1 => cases hw' : w with
            | inl _ => rw [hw'] at hwr; cases hwr
            | inr u2 =>
              rw [hv'] at ha1'; rw [hw'] at hb1'
              let ar := ((h + (m + d - h) - 1 - a1'.val : ℕ) : ZMod (h + (m + d - h)))
              let br := ((h + (m + d - h) - 1 - b1'.val : ℕ) : ZMod (h + (m + d - h)))
              have har : ar ∈ attS Cr (inr u1) := attS_rev_inr hL2' Ci u1 a1' ha1'
              have hbr : br ∈ attS Cr (inr u2) := attS_rev_inr hL2' Ci u2 b1' hb1'
              have hsub_rev : ar - br = b1' - a1' := by
                have hmk : ∀ z : ZMod (h + (m + d - h)),
                    ((h + (m + d - h) - 1 - z.val : ℕ) : ZMod (h + (m + d - h))) = -(z + 1) := by
                  intro z; have hzlt := ZMod.val_lt z
                  have hadd : (h + (m + d - h) - 1 - z.val) + (z.val + 1) = h + (m + d - h) := by omega
                  have hc : ((h + (m + d - h) - 1 - z.val : ℕ) : ZMod (h + (m + d - h))) + (z + 1) = 0 := by
                    have : (z + 1 : ZMod (h + (m + d - h))) = ((z.val + 1 : ℕ) : ZMod (h + (m + d - h))) := by
                      push_cast; rw [ZMod.natCast_zmod_val]
                    rw [this, ← Nat.cast_add, hadd, ZMod.natCast_self]
                  exact eq_neg_of_add_eq_zero_left hc
                dsimp only [ar, br]; rw [hmk a1', hmk b1']; ring
              refine ⟨Cr, ar, br, hinCr, har, hbr, ?_⟩
              rw [hsub_rev, zmod_sub_val_reindex hre b0 a0]; exact hrev
    obtain ⟨C1', a1', b1', h1eq, ha1', hb1', hd1'⟩ := hpick d1 hd1 hh2_1 C1 a1 b1 ha1 hb1 r1 hd1_eq
    obtain ⟨C2', a2', b2', h2eq, ha2', hb2', hd2'⟩ := hpick d2 (by omega) hh2_2 C2 a2 b2 ha2 hb2 r2 hd2_eq
    exact hB_noMid h (by omega) hh2_1 (c2m_2 hh1 (by omega) (by omega) C1' C2'
      (fun z ⟨h1, h2⟩ => hdisjC z ⟨(h1eq z).mp h1, (h2eq z).mp h2⟩)
      hvw hsame (fun h1 => hv1 ((h1eq v).mp h1)) (fun h2 => hv2 ((h2eq v).mp h2))
      (fun h1 => hw1 ((h1eq w).mp h1)) (fun h2 => hw2 ((h2eq w).mp h2))
      a1' ha1' b1' hb1' a2' ha2' b2' hb2' (by omega))



/-! ### Theorem F10 for `m = 11, d = 1, delta = 5, w >= 4`: `e(B[C]) ≤ 28` -/

private def f10ArcLen (a b d : ℕ) : ℕ :=
  if d == 0 then (b + 24 - a) % 24 else (a + 24 - b) % 24

private def f10ArcStep (a d k : ℕ) : ℕ :=
  if d == 0 then (a + k) % 24 else (a + 24 - (k % 24)) % 24

private def f10ArcVerts (a b d : ℕ) : List ℕ :=
  (List.range (f10ArcLen a b d + 1)).map (f10ArcStep a d)

private def f10CheckWit (isLeft : Bool) (w : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (p, q, mode, a, b, j, d0, d1) := w
  let A0 := 2 * p; let B0 := 2 * q + 1
  if mode == 0 then
    (p < 12) && (q < 12) && (f10ArcLen A0 B0 d0 + 1 == 22)
  else
    let A1 := if isLeft then 2 * a + 1 else 2 * a
    let B1 := if isLeft then 2 * b + 1 else 2 * b
    let l1 := f10ArcLen B0 A1 d0
    let l2 := f10ArcLen B1 A0 d1
    let v1 := f10ArcVerts B0 A1 d0
    let v2 := f10ArcVerts B1 A0 d1
    (p < 12) && (q < 12) &&
    ([0, 1, 6, 7].contains a) && ([0, 1, 6, 7].contains b) &&
    (if mode == 1 then j == 0 else [1, 6, 7, 8].contains j) &&
    (l1 + l2 + 3 + 2 * j == 22) &&
    (v1.all fun x => !v2.contains x)

private def f10WitsL_c0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(0,1,0,0,0,0,1,0), (0,2,2,1,0,8,1,1), (0,3,2,0,6,1,1,0), (0,4,1,0,6,0,1,0), (0,5,1,0,7,0,1,0), (0,6,1,1,7,0,1,0), (0,7,2,6,0,8,1,1), (0,8,2,6,0,7,1,1), (0,9,2,1,0,1,1,1), (0,10,0,0,0,0,0,0), (1,2,0,0,0,0,1,0), (1,3,1,0,1,0,0,1), (1,4,2,0,1,1,0,1), (1,5,1,1,7,0,1,0), (1,6,2,7,0,8,0,0), (1,7,2,6,0,8,1,0), (1,8,1,0,6,0,0,1), (1,9,2,0,1,6,0,1), (1,10,2,0,1,7,0,1), (1,11,0,0,0,0,0,0)]
private def f10WitsL_c1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(2,0,0,0,0,0,0,0), (2,3,0,0,0,0,1,0), (2,4,2,0,1,1,0,0), (2,5,2,6,0,7,0,0), (2,6,2,6,0,8,0,0), (2,7,1,0,6,0,0,1), (2,8,2,0,6,1,0,1), (2,9,2,0,1,6,0,0), (2,10,2,0,1,7,0,0), (2,11,2,0,1,8,0,0), (3,0,2,0,1,8,0,0), (3,1,0,0,0,0,0,0), (3,4,0,0,0,0,1,0), (3,5,2,0,1,1,0,0), (3,6,2,6,0,7,0,0), (3,7,2,0,6,1,0,1), (3,8,2,0,7,1,0,1), (3,9,2,1,7,1,0,1), (3,10,2,0,1,6,0,0), (3,11,2,0,1,7,0,0)]
private def f10WitsL_c2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(4,0,2,0,1,7,0,0), (4,1,2,0,6,6,1,1), (4,2,0,0,0,0,0,0), (4,5,0,0,0,0,1,0), (4,6,2,0,1,1,0,0), (4,7,2,1,6,1,0,1), (4,8,2,1,7,1,0,1), (4,11,2,0,1,6,0,0), (5,0,2,0,1,6,0,0), (5,1,2,0,6,7,1,1), (5,2,2,0,6,6,1,1), (5,3,0,0,0,0,0,0), (5,6,0,0,0,0,1,0), (5,7,2,0,1,1,0,0), (5,8,2,7,6,7,1,1), (5,9,2,7,6,6,1,1), (5,10,2,0,6,6,0,1), (5,11,2,0,6,7,0,1), (6,0,2,0,7,8,0,1), (6,1,2,0,6,8,1,1)]
private def f10WitsL_c3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(6,2,2,0,6,7,1,1), (6,3,2,0,6,6,1,1), (6,4,0,0,0,0,0,0), (6,7,0,0,0,0,1,0), (6,8,2,0,1,1,0,0), (6,9,2,0,6,6,0,1), (6,10,2,0,6,7,0,1), (6,11,2,0,6,8,0,1), (7,0,2,1,6,8,0,0), (7,1,2,0,6,8,1,0), (7,2,2,0,6,7,1,0), (7,3,2,0,6,6,1,0), (7,4,2,1,0,1,1,1), (7,5,0,0,0,0,0,0), (7,8,0,0,0,0,1,0), (7,9,2,0,1,1,0,0), (7,10,2,0,6,7,0,0), (7,11,2,0,6,8,0,0), (8,0,2,0,6,8,0,0), (8,1,2,0,6,7,1,0)]
private def f10WitsL_c4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(8,2,2,0,6,6,1,0), (8,3,2,0,7,6,1,0), (8,4,2,1,7,6,1,0), (8,5,2,1,0,1,1,1), (8,6,0,0,0,0,0,0), (8,9,0,0,0,0,1,0), (8,10,2,0,1,1,0,0), (8,11,2,0,6,7,0,0), (9,0,2,0,6,7,0,0), (9,1,2,0,6,6,1,0), (9,2,2,0,7,6,1,0), (9,3,2,1,7,6,1,0), (9,4,2,6,7,6,0,0), (9,5,2,6,7,7,0,0), (9,6,2,1,0,1,1,1), (9,7,0,0,0,0,0,0), (9,10,0,0,0,0,1,0), (9,11,2,0,1,1,0,0), (10,0,2,0,1,1,0,0), (10,1,2,0,7,6,1,0)]
private def f10WitsL_c5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(10,2,2,1,0,6,1,1), (10,5,2,0,6,1,1,0), (10,6,2,0,7,1,1,0), (10,7,2,1,0,1,1,1), (10,8,0,0,0,0,0,0), (10,11,0,0,0,0,1,0), (11,0,0,0,0,0,1,0), (11,1,2,1,0,8,0,1), (11,2,2,1,0,7,1,1), (11,3,2,1,0,6,1,1), (11,4,2,0,6,1,1,0), (11,5,1,0,6,0,1,0), (11,6,1,0,7,0,1,0), (11,7,2,6,0,7,1,1), (11,8,2,1,0,1,1,1), (11,9,0,0,0,0,0,0)]
private def f10WitsL : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := f10WitsL_c0 ++ f10WitsL_c1 ++ f10WitsL_c2 ++ f10WitsL_c3 ++ f10WitsL_c4 ++ f10WitsL_c5

private def f10WitsR_c0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(0,1,0,0,0,0,1,0), (0,2,2,1,0,8,1,0), (0,3,2,1,0,7,1,0), (0,4,2,1,0,6,1,0), (0,5,1,1,7,0,1,0), (0,6,2,6,1,8,1,1), (0,7,2,6,0,8,1,0), (0,8,2,6,0,7,1,0), (0,9,2,1,0,1,1,0), (0,10,0,0,0,0,0,0), (1,2,0,0,0,0,1,0), (1,3,2,0,1,1,0,0), (1,4,2,6,0,7,0,0), (1,5,2,6,0,8,0,0), (1,6,2,6,0,8,1,0), (1,7,1,0,6,0,0,1), (1,8,2,0,1,6,0,0), (1,9,2,0,1,7,0,0), (1,10,2,0,1,8,0,0), (1,11,0,0,0,0,0,0)]
private def f10WitsR_c1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(2,0,0,0,0,0,0,0), (2,3,0,0,0,0,1,0), (2,4,2,0,1,1,0,0), (2,5,2,6,0,7,0,0), (2,6,1,0,6,0,0,1), (2,7,2,0,6,1,0,1), (2,8,2,0,7,1,0,1), (2,9,2,0,1,6,0,0), (2,10,2,0,1,7,0,0), (2,11,2,0,1,8,0,0), (3,0,2,0,1,7,1,0), (3,1,0,0,0,0,0,0), (3,4,0,0,0,0,1,0), (3,5,2,0,1,1,0,0), (3,6,2,0,6,1,0,1), (3,7,2,0,7,1,0,1), (3,8,2,1,7,1,0,1), (3,10,2,0,1,6,0,0), (3,11,2,0,1,7,0,0), (4,0,2,0,1,6,1,0)]
private def f10WitsR_c2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(4,1,2,0,6,6,1,1), (4,2,0,0,0,0,0,0), (4,5,0,0,0,0,1,0), (4,6,2,0,1,1,0,0), (4,7,2,1,7,1,0,1), (4,8,2,7,6,6,1,1), (4,10,2,0,6,6,0,1), (4,11,2,0,1,6,0,0), (5,0,2,0,6,8,1,1), (5,1,2,0,6,7,1,1), (5,2,2,0,6,6,1,1), (5,3,0,0,0,0,0,0), (5,6,0,0,0,0,1,0), (5,7,2,0,1,1,0,0), (5,8,2,7,6,7,1,1), (5,9,2,0,6,6,0,1), (5,10,2,0,6,7,0,1), (5,11,2,0,6,8,0,1), (6,0,2,0,7,8,1,1), (6,1,2,0,6,8,1,0)]
private def f10WitsR_c3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(6,2,2,0,6,7,1,0), (6,3,2,0,6,6,1,0), (6,4,0,0,0,0,0,0), (6,7,0,0,0,0,1,0), (6,8,2,0,1,1,0,0), (6,9,2,0,6,7,0,0), (6,10,2,0,6,8,0,0), (6,11,2,0,7,8,0,1), (7,0,2,0,6,8,1,0), (7,1,2,0,6,7,1,0), (7,2,2,0,6,6,1,0), (7,3,2,0,7,6,1,0), (7,4,2,1,0,1,1,1), (7,5,0,0,0,0,0,0), (7,8,0,0,0,0,1,0), (7,9,2,0,1,1,0,0), (7,10,2,0,6,7,0,0), (7,11,2,0,6,8,0,0), (8,0,2,0,6,7,1,0), (8,1,2,0,6,6,1,0)]
private def f10WitsR_c4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(8,2,2,0,7,6,1,0), (8,3,2,1,7,6,1,0), (8,4,2,6,7,7,0,0), (8,5,2,1,0,1,1,1), (8,6,0,0,0,0,0,0), (8,9,0,0,0,0,1,0), (8,10,2,0,1,1,0,0), (8,11,2,0,6,7,0,0), (9,0,2,0,1,1,1,0), (9,1,2,0,7,6,1,0), (9,2,2,1,7,6,1,0), (9,4,2,6,7,6,0,0), (9,5,2,0,6,1,1,0), (9,6,2,0,7,1,1,0), (9,7,0,0,0,0,0,0), (9,10,0,0,0,0,1,0), (9,11,2,0,1,1,0,0), (10,0,1,0,1,0,1,0), (10,1,2,1,0,7,1,1), (10,2,2,1,0,6,1,1)]
private def f10WitsR_c5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(10,4,2,0,6,1,1,0), (10,5,1,0,6,0,1,0), (10,6,1,0,7,0,1,0), (10,7,2,1,0,1,1,1), (10,8,0,0,0,0,0,0), (10,11,0,0,0,0,1,0), (11,0,0,0,0,0,1,0), (11,1,2,1,0,8,1,1), (11,2,2,1,0,7,1,1), (11,3,2,0,6,1,1,0), (11,4,1,0,6,0,1,0), (11,5,1,0,7,0,1,0), (11,6,1,1,7,0,1,0), (11,7,2,6,0,7,1,1), (11,8,2,1,0,1,1,1), (11,9,0,0,0,0,0,0)]
private def f10WitsR : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := f10WitsR_c0 ++ f10WitsR_c1 ++ f10WitsR_c2 ++ f10WitsR_c3 ++ f10WitsR_c4 ++ f10WitsR_c5

private def f10AliveL : List (ℕ × ℕ) := [(4,9),(4,10),(10,3),(10,4)]
private def f10AliveR : List (ℕ × ℕ) := [(3,9),(4,9),(9,3),(10,3)]

private def f10MasksAll : List ℕ := [51,99,102,147,153,195,198,201,204,275,281,291,294,305,306,307,387,390,393,396,401,402,403,408,409,531,537,547,550,561,562,563,579,582,585,588,609,610,611,612,614,771,774,777,780,785,786,787,792,793,801,802,803,804,806,816,817,818,819,1062,1074,1094,1100,1122,1124,1126,1158,1164,1170,1176,1218,1220,1222,1224,1228,1542,1548,1554,1560,1570,1572,1574,1584,1586,1602,1604,1606,1608,1612,1632,1634,1636,1638,2073,2097,2121,2124,2145,2148,2185,2188,2193,2200,2201,2241,2244,2248,2249,2252,2313,2316,2321,2328,2329,2337,2340,2352,2353,2433,2436,2440,2441,2444,2448,2449,2456,2457,3084,3096,3108,3120,3140,3144,3148,3168,3172,3204,3208,3212,3216,3224,3264,3268,3272,3276]
private def f10Masks0 : List ℕ := [51,99,147,153,195,201,275,281,291,305,307,387,393,401,403,409,531,537,547,561,563,579,585,609,611,771,777,785,787,793,801,803,817,819,2073,2097,2121,2145,2185,2193,2201,2241,2249,2313,2321,2329,2337,2353,2433,2441,2449,2457]

private def f10CheckDfreeGe4Tree : ℕ → ℕ → Bool
  | 0, m0 => if isDfreeMask 12 1 m0 && decide (4 ≤ popcntL 12 m0) then f10MasksAll.contains m0 else true
  | k + 1, pfx => f10CheckDfreeGe4Tree k pfx && f10CheckDfreeGe4Tree k (pfx ||| (1 <<< k))

private lemma f10CheckDfreeGe4Tree_sound : ∀ (k pfx mk : ℕ),
    f10CheckDfreeGe4Tree k pfx = true →
    (∀ i < k, pfx.testBit i = false) →
    (∀ i, k ≤ i → mk.testBit i = pfx.testBit i) →
    isDfreeMask 12 1 mk = true → 4 ≤ popcntL 12 mk → mk ∈ f10MasksAll := by
  intro k; induction k with
  | zero =>
    intro pfx mk h _ hbits hdf hpop
    have heq : mk = pfx := Nat.eq_of_testBit_eq fun i => hbits i (Nat.zero_le i)
    subst heq; unfold f10CheckDfreeGe4Tree at h
    have hpre : (isDfreeMask 12 1 mk && decide (4 ≤ popcntL 12 mk)) = true := by simp [hdf, hpop]
    rw [if_pos hpre] at h; exact List.contains_iff_mem.mp h
  | succ k ih =>
    intro pfx mk h hpfx hbits hdf hpop
    unfold f10CheckDfreeGe4Tree at h; rw [Bool.and_eq_true] at h
    by_cases hbk : mk.testBit k = true
    · refine ih (pfx ||| (1 <<< k)) mk h.2 (fun i hi => ?_) (fun i hi => ?_) hdf hpop
      · rw [Nat.testBit_or, Nat.testBit_shiftLeft, hpfx i (by omega)]; simp [show ¬(k ≤ i) by omega]
      · rw [Nat.testBit_or, Nat.testBit_shiftLeft]
        by_cases hik : i = k
        · subst hik; simp [hbk]
        · have hgt : k + 1 ≤ i := by omega
          have hsub : i - k ≠ 0 := by omega
          rcases Nat.exists_eq_succ_of_ne_zero hsub with ⟨t, ht⟩
          rw [hbits i hgt, ht]; simp [Nat.testBit_succ]
    · have hbkf : mk.testBit k = false := Bool.eq_false_iff.mpr hbk
      refine ih pfx mk h.1 (fun i hi => hpfx i (by omega)) (fun i hi => ?_) hdf hpop
      by_cases hik : i = k
      · subst hik; rw [hbkf, hpfx i (by omega)]
      · exact hbits i (by omega)

private lemma f10_tree_ok : f10CheckDfreeGe4Tree 12 0 = true := by decide +kernel

private lemma f10_masks_cov (mk : ℕ) (hlt : mk < 4096) (hdf : isDfreeMask 12 1 mk = true) (hpop : 4 ≤ popcntL 12 mk) :
    mk ∈ f10MasksAll :=
  f10CheckDfreeGe4Tree_sound 12 0 mk f10_tree_ok (fun _ _ => Nat.zero_testBit _)
    (fun i hi => by
      have h2 : 4096 ≤ 2 ^ i := (show 4096 = 2 ^ 12 by decide) ▸ Nat.pow_le_pow_right (by decide) hi
      rw [Nat.zero_testBit, Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt h2)])
    hdf hpop

private lemma f10_masks0_ok : (f10MasksAll.all fun mk => if mk &&& 1 == 1 then f10Masks0.contains mk else true) = true := by decide +kernel

private lemma f10_masks0_cov (mk : ℕ) (hm : mk ∈ f10MasksAll) (h0 : (mk &&& 1 == 1) = true) : mk ∈ f10Masks0 := by
  have h := List.all_eq_true.mp f10_masks0_ok mk hm
  rw [if_pos h0] at h; exact List.contains_iff_mem.mp h

private lemma f10_unique_orbit_ok :
    (f10Masks0.all fun sm1 =>
      f10MasksAll.all fun sm2 =>
        (List.range 7).all fun idx =>
          let l0 := idx + 1
          let js := [1, l0, l0 + 1, l0 + 2]
          let ok := (List.range 12).all fun a =>
            if ((sm1 >>> a) &&& 1 == 0) then true
            else (List.range 12).all fun b =>
              if ((sm2 >>> b) &&& 1 == 0) then true
              else js.all fun q =>
                ((a + 12 - b) % 12 != 10 - q) && ((b + 12 - a) % 12 != 10 - q)
          if !ok then true
          else (l0 == 6) && (((sm1 == 195) && (sm2 == 195)) || ((sm1 == 2145) && (sm2 == 2145)))) = true := by decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
private lemma f10_witsL_ok :
    ((f10WitsL.all (f10CheckWit true)) &&
     ((List.range 12).all fun p => (List.range 12).all fun q =>
        if (q == p) || ((q + 1) % 12 == p) || f10AliveL.contains (p, q) then true
        else f10WitsL.any fun w => w.1 == p && w.2.1 == q)) = true := by decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
private lemma f10_witsR_ok :
    ((f10WitsR.all (f10CheckWit false)) &&
     ((List.range 12).all fun p => (List.range 12).all fun q =>
        if (q == p) || ((q + 1) % 12 == p) || f10AliveR.contains (p, q) then true
        else f10WitsR.any fun w => w.1 == p && w.2.1 == q)) = true := by decide +kernel

private lemma f10_c22_of_list {a b : ℕ} {B : SG (Fin a ⊕ Fin b)}
    (vs : List (Fin a ⊕ Fin b)) (hlen : vs.length = 22) (hnd : vs.Nodup)
    (hadj : ∀ i : Fin 22, B.Adj (vs[i.val]'(by omega)) (vs[(i.val + 1) % 22]'(by omega))) :
    cG 22 ⊑ B := by
  refine ⟨{
    toHom := {
      toFun := fun i : Fin 22 => vs[i.val]'(by omega)
      map_rel' := by
        intro i j hij; rw [SimpleGraph.cycleGraph_adj] at hij
        rcases hij with h1 | h2
        · have hi : i = j + 1 := by rw [← sub_add_cancel i j, h1, add_comm]
          have hiv : i.val = (j.val + 1) % 22 := by rw [hi]; simp [Fin.val_add]
          have hfeq : vs[i.val]'(by omega) = vs[(j.val + 1) % 22]'(by omega) := by congr 1
          rw [hfeq]; exact (hadj j).symm
        · have hj : j = i + 1 := by rw [← sub_add_cancel j i, h2, add_comm]
          have hjv : j.val = (i.val + 1) % 22 := by rw [hj]; simp [Fin.val_add]
          have hfeq : vs[j.val]'(by omega) = vs[(i.val + 1) % 22]'(by omega) := by congr 1
          rw [hfeq]; exact hadj i }
    injective' := fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij) }⟩

set_option maxHeartbeats 800000 in
private lemma f10_m11_d1_le_28 {a b : ℕ} {B : SG (Fin a ⊕ Fin b)}
    (hN22 : ¬ (cG 22 ⊑ B))
    (C : CObj B 11 1)
    {u1 u2 : Fin a ⊕ Fin b} (hu12 : u1 ≠ u2)
    (hsame : (u1.isLeft ∧ u2.isLeft) ∨ (u1.isRight ∧ u2.isRight))
    (hu1C : ¬ inC C u1) (hu2C : ¬ inC C u2)
    (hnm1 : ∀ k : ℕ, 11 ≤ k → k < 12 → ¬ (cG (2 * k) ⊑ B.induce {z | inC C z ∨ z = u1}))
    (hnm2 : ∀ k : ℕ, 11 ≤ k → k < 12 → ¬ (cG (2 * k) ⊑ B.induce {z | inC C z ∨ z = u2}))
    (hw1 : 4 ≤ (attS C u1).card) (hw2 : 4 ≤ (attS C u2).card)
    (hP0 : ∃ P : B.Walk u1 u2, P.IsPath ∧ P.length = 2 ∧ ∀ z ∈ P.support, ¬ inC C z)
    (hl0 : ∃ l0 : ℕ, 1 ≤ l0 ∧ l0 ≤ 7 ∧
      ∀ j : ℕ, j < 3 → ∃ P : B.Walk u1 u2, P.IsPath ∧ P.length = 2 * (l0 + j) ∧ ∀ z ∈ P.support, ¬ inC C z) :
    (univ.filter fun p : Fin 12 × Fin 12 => B.Adj (inl (C.x p.1)) (inr (C.y p.2))).card ≤ 28 := by
  letI : NeZero 12 := ⟨by omega⟩
  obtain ⟨s0, hs0⟩ := card_pos.mp (by omega : 0 < (attS C u1).card)
  let S1' : Finset (ZMod 12) := (attS C u1).image (· - s0)
  let S2' : Finset (ZMod 12) := (attS C u2).image (· - s0)
  have hS1c : S1'.card = (attS C u1).card := card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  have hS2c : S2'.card = (attS C u2).card := card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  have h0S1 : (0 : ZMod 12) ∈ S1' := mem_image.mpr ⟨s0, hs0, sub_self s0⟩
  have hsh_f : ∀ (A : Finset (ZMod 12)),
      (∀ x ∈ A, ∀ t : ℕ, 2 ≤ t → t ≤ 2 → x + (t : ZMod 12) ∉ A) →
      ∀ x ∈ A.image (· - s0), ∀ t : ℕ, 2 ≤ t → t ≤ 2 → x + (t : ZMod 12) ∉ A.image (· - s0) := by
    intro A hf x hx t ht1 ht2 hm
    obtain ⟨a0, ha0, rfl⟩ := mem_image.mp hx; obtain ⟨b0, hb0, hbe⟩ := mem_image.mp hm
    have : b0 = a0 + (t : ZMod 12) := by linear_combination hbe
    subst this; exact hf a0 ha0 t ht1 ht2 hb0
  let sm1 := zmodMask 12 S1'; let sm2 := zmodMask 12 S2'
  have hsm1_lt : sm1 < 4096 := (zmodMask_spec 12 S1').1
  have hsm2_lt : sm2 < 4096 := (zmodMask_spec 12 S2').1
  have hsm1_df : isDfreeMask 12 1 sm1 = true :=
    isDfreeMask_zmodMask 12 1 (by omega) S1' (hsh_f _ (attS_zmod_forb (by omega) (by omega) C u1 hu1C hnm1))
  have hsm2_df : isDfreeMask 12 1 sm2 = true :=
    isDfreeMask_zmodMask 12 1 (by omega) S2' (hsh_f _ (attS_zmod_forb (by omega) (by omega) C u2 hu2C hnm2))
  have hsm1_pop : 4 ≤ popcntL 12 sm1 := by rw [popcntL_zmodMask, hS1c]; exact hw1
  have hsm2_pop : 4 ≤ popcntL 12 sm2 := by rw [popcntL_zmodMask, hS2c]; exact hw2
  have hsm1_0 : (sm1 &&& 1 == 1) = true := by
    have hb := (zmodMask_spec 12 S1').2 0
    rw [← shift_and_one_eq_tb, Nat.shiftRight_zero] at hb
    simp only [show 0 < 12 by omega, Nat.cast_zero, h0S1, decide_true, Bool.true_and] at hb
    exact hb
  obtain ⟨l0, hl0_lo, hl0_hi, hPl⟩ := hl0
  have hno_diff : ∀ q ∈ [1, l0, l0 + 1, l0 + 2],
      ∀ a < 12, ((sm1 >>> a) &&& 1 == 1) = true →
      ∀ b < 12, ((sm2 >>> b) &&& 1 == 1) = true →
      (a + 12 - b) % 12 ≠ 10 - q ∧ (b + 12 - a) % 12 ≠ 10 - q := by
    intro q hq a ha hba b hb hbb
    rw [shift_and_one_eq_tb, (zmodMask_spec 12 S1').2 a] at hba
    simp only [ha, decide_true, Bool.true_and, decide_eq_true_eq] at hba
    rw [shift_and_one_eq_tb, (zmodMask_spec 12 S2').2 b] at hbb
    simp only [hb, decide_true, Bool.true_and, decide_eq_true_eq] at hbb
    obtain ⟨a0, ha0, ha_eq⟩ := mem_image.mp hba
    obtain ⟨b0, hb0, hb_eq⟩ := mem_image.mp hbb
    have hPq : 1 ≤ q ∧ q ≤ 10 ∧ ∃ P : B.Walk u1 u2, P.IsPath ∧ P.length = 2 * q ∧ ∀ z ∈ P.support, ¬ inC C z := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨by omega, by omega, hP0⟩
      · exact ⟨by omega, by omega, by simpa using hPl 0 (by omega)⟩
      · exact ⟨by omega, by omega, by simpa using hPl 1 (by omega)⟩
      · exact ⟨by omega, by omega, by simpa using hPl 2 (by omega)⟩
    rcases hPq with ⟨hq1, hqm, P, hPp, hPlen, hPdisj⟩
    have hsub1 : (a0 - b0).val = (a + 12 - b) % 12 := by
      have h1 : a0 - b0 = (a : ZMod 12) - (b : ZMod 12) := by linear_combination ha_eq - hb_eq
      rw [h1]
      have h2 : ((a : ZMod 12) - (b : ZMod 12)) = (((a + 12 - b) % 12 : ℕ) : ZMod 12) := by
        rw [ZMod.natCast_mod]
        have hadd : (a + 12 - b) + b = a + 12 := by omega
        have hc : ((a + 12 - b : ℕ) : ZMod 12) + (b : ZMod 12) = (a : ZMod 12) := by
          rw [← Nat.cast_add, hadd, Nat.cast_add, ZMod.natCast_self, add_zero]
        exact (eq_sub_of_add_eq hc).symm
      rw [h2, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))]
    have hsub2 : (b0 - a0).val = (b + 12 - a) % 12 := by
      have h1 : b0 - a0 = (b : ZMod 12) - (a : ZMod 12) := by linear_combination hb_eq - ha_eq
      rw [h1]
      have h2 : ((b : ZMod 12) - (a : ZMod 12)) = (((b + 12 - a) % 12 : ℕ) : ZMod 12) := by
        rw [ZMod.natCast_mod]
        have hadd : (b + 12 - a) + a = b + 12 := by omega
        have hc : ((b + 12 - a : ℕ) : ZMod 12) + (a : ZMod 12) = (b : ZMod 12) := by
          rw [← Nat.cast_add, hadd, Nat.cast_add, ZMod.natCast_self, add_zero]
        exact (eq_sub_of_add_eq hc).symm
      rw [h2, ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))]
    constructor
    · intro heq; exact hN22 (c2m_s (by omega) (by omega) hq1 hqm C hsame P hPp hPlen hPdisj a0 ha0 b0 hb0 (by rw [hsub1]; exact heq))
    · intro heq
      have hsame_r : (u2.isLeft ∧ u1.isLeft) ∨ (u2.isRight ∧ u1.isRight) := by
        rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inl ⟨h2, h1⟩; exact Or.inr ⟨h2, h1⟩
      exact hN22 (c2m_s (by omega) (by omega) hq1 hqm C hsame_r P.reverse hPp.reverse (by simp [hPlen])
        (fun z hz => hPdisj z (by simpa [Walk.support_reverse] using hz)) b0 hb0 a0 ha0 (by rw [hsub2]; exact heq))
  have hsm1_m0 : sm1 ∈ f10Masks0 := f10_masks0_cov sm1 (f10_masks_cov sm1 hsm1_lt hsm1_df hsm1_pop) hsm1_0
  have hsm2_m : sm2 ∈ f10MasksAll := f10_masks_cov sm2 hsm2_lt hsm2_df hsm2_pop
  have horb := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp f10_unique_orbit_ok sm1 hsm1_m0) sm2 hsm2_m) (l0 - 1) (List.mem_range.mpr (by omega))
  dsimp only at horb
  have hl0_eq' : l0 - 1 + 1 = l0 := by omega
  simp only [hl0_eq'] at horb
  have hok_true : ((List.range 12).all fun a =>
      if ((sm1 >>> a) &&& 1 == 0) then true
      else (List.range 12).all fun b =>
        if ((sm2 >>> b) &&& 1 == 0) then true
        else [1, l0, l0 + 1, l0 + 2].all fun q =>
          ((a + 12 - b) % 12 != 10 - q) && ((b + 12 - a) % 12 != 10 - q)) = true := by
    rw [List.all_eq_true]; intro a ha; rw [List.mem_range] at ha
    by_cases hba : ((sm1 >>> a) &&& 1 == 0) = true
    · rw [if_pos hba]
    · rw [if_neg hba]
      have hba1 : ((sm1 >>> a) &&& 1 == 1) = true := by
        rw [Nat.and_one_is_mod] at hba ⊢; rcases Nat.mod_two_eq_zero_or_one (sm1 >>> a) with h | h <;> simp [h] at hba ⊢
      rw [List.all_eq_true]; intro b hb; rw [List.mem_range] at hb
      by_cases hbb : ((sm2 >>> b) &&& 1 == 0) = true
      · rw [if_pos hbb]
      · rw [if_neg hbb]
        have hbb1 : ((sm2 >>> b) &&& 1 == 1) = true := by
          rw [Nat.and_one_is_mod] at hbb ⊢; rcases Nat.mod_two_eq_zero_or_one (sm2 >>> b) with h | h <;> simp [h] at hbb ⊢
        rw [List.all_eq_true]; intro q hq
        have ⟨h1, h2⟩ := hno_diff q hq a ha hba1 b hb hbb1
        simp [h1, h2]
  change (if !((List.range 12).all fun a =>
      if ((sm1 >>> a) &&& 1 == 0) then true
      else (List.range 12).all fun b =>
        if ((sm2 >>> b) &&& 1 == 0) then true
        else [1, l0, l0 + 1, l0 + 2].all fun q =>
          ((a + 12 - b) % 12 != 10 - q) && ((b + 12 - a) % 12 != 10 - q)) then true
    else (l0 == 6) && (((sm1 == 195) && (sm2 == 195)) || ((sm1 == 2145) && (sm2 == 2145)))) = true at horb
  rw [hok_true] at horb
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at horb
  obtain ⟨hl06, horb2⟩ := horb
  subst hl06
  -- Determine shift s_base so {0, 1, 6, 7} shifted by s_base lies in attS C u1 and attS C u2!
  let s_base : ℕ := if sm1 = 195 then s0.val else (s0.val + 11) % 12
  have hatt_base : ∀ r ∈ [0, 1, 6, 7],
      (((r + s_base) % 12 : ℕ) : ZMod 12) ∈ attS C u1 ∧ (((r + s_base) % 12 : ℕ) : ZMod 12) ∈ attS C u2 := by
    have hmem_of_bit : ∀ (r : ℕ) (hr : r < 12) (h1 : sm1.testBit r = true) (h2 : sm2.testBit r = true),
        (((r + s0.val) % 12 : ℕ) : ZMod 12) ∈ attS C u1 ∧ (((r + s0.val) % 12 : ℕ) : ZMod 12) ∈ attS C u2 := by
      intro r hr h1 h2
      have h1' := (zmodMask_spec 12 S1').2 r; rw [show zmodMask 12 S1' = sm1 from rfl, h1] at h1'
      simp only [hr, decide_true, Bool.true_and] at h1'
      have h2' := (zmodMask_spec 12 S2').2 r; rw [show zmodMask 12 S2' = sm2 from rfl, h2] at h2'
      simp only [hr, decide_true, Bool.true_and] at h2'
      obtain ⟨a0, ha0, hae⟩ := mem_image.mp (of_decide_eq_true h1'.symm)
      obtain ⟨b0, hb0, hbe⟩ := mem_image.mp (of_decide_eq_true h2'.symm)
      have ha_eq : a0 = (((r + s0.val) % 12 : ℕ) : ZMod 12) := by
        rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]; linear_combination hae
      have hb_eq : b0 = (((r + s0.val) % 12 : ℕ) : ZMod 12) := by
        rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]; linear_combination hbe
      exact ⟨ha_eq ▸ ha0, hb_eq ▸ hb0⟩
    intro r hr
    by_cases h195 : sm1 = 195
    · have hs_eq : s_base = s0.val := if_pos h195
      rw [hs_eq]
      have h2_195 : sm2 = 195 := by rcases horb2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact hmem_of_bit 0 (by omega) (by rw [h195]; decide) (by rw [h2_195]; decide)
      · exact hmem_of_bit 1 (by omega) (by rw [h195]; decide) (by rw [h2_195]; decide)
      · exact hmem_of_bit 6 (by omega) (by rw [h195]; decide) (by rw [h2_195]; decide)
      · exact hmem_of_bit 7 (by omega) (by rw [h195]; decide) (by rw [h2_195]; decide)
    · have hs_eq : s_base = (s0.val + 11) % 12 := if_neg h195
      rw [hs_eq]
      have h1_2145 : sm1 = 2145 := by rcases horb2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have h2_2145 : sm2 = 2145 := by rcases horb2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hmod_sh : ∀ t : ℕ, (t + (s0.val + 11) % 12) % 12 = ((t + 11) % 12 + s0.val) % 12 := fun t => by omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · rw [hmod_sh 0]; exact hmem_of_bit 11 (by omega) (by rw [h1_2145]; decide) (by rw [h2_2145]; decide)
      · rw [hmod_sh 1]; exact hmem_of_bit 0 (by omega) (by rw [h1_2145]; decide) (by rw [h2_2145]; decide)
      · rw [hmod_sh 6]; exact hmem_of_bit 5 (by omega) (by rw [h1_2145]; decide) (by rw [h2_2145]; decide)
      · rw [hmod_sh 7]; exact hmem_of_bit 6 (by omega) (by rw [h1_2145]; decide) (by rw [h2_2145]; decide)
  -- Vertex map vC : ℕ → Fin a ⊕ Fin b on shifted C_24 (0..23)
  let vC : ℕ → Fin a ⊕ Fin b := fun k =>
    if (k % 24) % 2 = 0 then inl (C.x ⟨((k % 24) / 2 + s_base) % 12, Nat.mod_lt _ (by omega)⟩)
    else inr (C.y ⟨((k % 24) / 2 + s_base) % 12, Nat.mod_lt _ (by omega)⟩)
  have hvC_inC : ∀ k, inC C (vC k) := fun k => by
    dsimp only [vC]; split_ifs
    · exact mem_image_of_mem C.x (mem_univ _)
    · exact mem_image_of_mem C.y (mem_univ _)
  have hvC_inj : ∀ {x y : ℕ}, x < 24 → y < 24 → vC x = vC y → x = y := by
    intro x y hx hy heq
    dsimp only [vC] at heq
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at heq
    by_cases h1 : x % 2 = 0 <;> by_cases h2 : y % 2 = 0
    · simp only [h1, h2, ↓reduceIte] at heq
      have := congrArg Fin.val (C.hx (inl.inj heq)); dsimp at this; omega
    · simp only [h1, h2, ↓reduceIte] at heq; cases heq
    · simp only [h1, h2, ↓reduceIte] at heq; cases heq
    · simp only [h1, h2, ↓reduceIte] at heq
      have := congrArg Fin.val (C.hy (inr.inj heq)); dsimp at this; omega
  have hvC_step : ∀ k < 24, B.Adj (vC k) (vC ((k + 1) % 24)) := by
    intro k hk
    have hk' : (k + 1) % 24 < 24 := Nat.mod_lt _ (by omega)
    dsimp only [vC]; rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk']
    by_cases he : k % 2 = 0
    · have hm : (k + 1) % 24 = k + 1 := Nat.mod_eq_of_lt (by omega)
      have ho : ¬ ((k + 1) % 24 % 2 = 0) := by rw [hm]; omega
      simp only [he, ho, ↓reduceIte]
      have hd : (k + 1) % 24 / 2 = k / 2 := by rw [hm]; omega
      rw [hd]; exact C.hxy ⟨(k / 2 + s_base) % 12, Nat.mod_lt _ (by omega)⟩
    · by_cases hlast : k = 23
      · subst hlast
        have h0 : (23 + 1) % 24 = 0 := by decide
        simp only [show ¬(23 % 2 = 0) by omega, h0, show (0 : ℕ) % 2 = 0 by omega, ↓reduceIte]
        have hi := C.hyx ⟨(23 / 2 + s_base) % 12, Nat.mod_lt _ (by omega)⟩
        have hfeq : (⟨((23 / 2 + s_base) % 12 + 1) % 12, Nat.mod_lt _ (by omega)⟩ : Fin 12) =
            ⟨(0 / 2 + s_base) % 12, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; omega)
        simpa only [hfeq] using hi
      · have hm : (k + 1) % 24 = k + 1 := Nat.mod_eq_of_lt (by omega)
        have he2 : (k + 1) % 24 % 2 = 0 := by rw [hm]; omega
        simp only [he, he2, ↓reduceIte]
        have hi := C.hyx ⟨(k / 2 + s_base) % 12, Nat.mod_lt _ (by omega)⟩
        have hfeq : (⟨((k / 2 + s_base) % 12 + 1) % 12, Nat.mod_lt _ (by omega)⟩ : Fin 12) =
            ⟨((k + 1) % 24 / 2 + s_base) % 12, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; rw [hm]; omega)
        simpa only [hfeq] using hi
  have harc_adj : ∀ a0 b0 d (k : ℕ), a0 < 24 → k < f10ArcLen a0 b0 d →
      B.Adj (vC (f10ArcStep a0 d k)) (vC (f10ArcStep a0 d (k + 1))) := by
    intro a0 b0 d k ha0 hk
    unfold f10ArcStep
    by_cases hd0 : d == 0
    · simp only [hd0, ↓reduceIte]
      have hst := hvC_step ((a0 + k) % 24) (Nat.mod_lt _ (by omega))
      have hmod : ((a0 + k) % 24 + 1) % 24 = (a0 + (k + 1)) % 24 := by omega
      rwa [hmod] at hst
    · simp only [hd0, Bool.false_eq_true, ↓reduceIte]
      have hst := (hvC_step ((a0 + 24 - (k + 1) % 24) % 24) (Nat.mod_lt _ (by omega))).symm
      have hmod : ((a0 + 24 - (k + 1) % 24) % 24 + 1) % 24 = (a0 + 24 - k % 24) % 24 := by omega
      rwa [hmod] at hst
  have harc_nd : ∀ a0 b0 d, a0 < 24 → b0 < 24 → (f10ArcVerts a0 b0 d).Nodup := by
    intro a0 b0 d ha0 hb0
    unfold f10ArcVerts
    refine List.nodup_range.map_on (fun i hi j hj hij => ?_)
    rw [List.mem_range] at hi hj
    unfold f10ArcLen at hi hj; unfold f10ArcStep at hij
    by_cases hd0 : d == 0 <;> simp only [hd0, Bool.false_eq_true, ↓reduceIte] at hi hj hij <;> omega
  have harc_0 : ∀ a0 d, a0 < 24 → f10ArcStep a0 d 0 = a0 := fun a0 d ha0 => by
    unfold f10ArcStep; split_ifs <;> omega
  have harc_end : ∀ a0 b0 d, a0 < 24 → b0 < 24 → f10ArcStep a0 d (f10ArcLen a0 b0 d) = b0 := fun a0 b0 d ha0 hb0 => by
    unfold f10ArcStep f10ArcLen; split_ifs <;> omega
  -- Helper: get external path P of length 2*j from u1 to u2 for j in [1, 6, 7, 8]
  have hgetP : ∀ j ∈ [1, 6, 7, 8], ∃ P : B.Walk u1 u2, P.IsPath ∧ P.length = 2 * j ∧ ∀ z ∈ P.support, ¬ inC C z := by
    intro j hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact hP0
    · simpa using hPl 0 (by omega)
    · simpa using hPl 1 (by omega)
    · simpa using hPl 2 (by omega)
  -- Helper: prove any witness w kills chord (p, q)!
  have hkill : ∀ (isL : Bool),
      (if isL then u1.isLeft ∧ u2.isLeft else u1.isRight ∧ u2.isRight) →
      ∀ w, f10CheckWit isL w = true →
      ¬ B.Adj (inl (C.x ⟨(w.1 + s_base) % 12, Nat.mod_lt _ (by omega)⟩))
              (inr (C.y ⟨(w.2.1 + s_base) % 12, Nat.mod_lt _ (by omega)⟩)) := by
    intro isL hside ⟨p, q, mode, a0, b0, j, d0, d1⟩ hchk hchord
    unfold f10CheckWit at hchk; dsimp only at hchk
    have hvA0 : vC (2 * p) = inl (C.x ⟨(p + s_base) % 12, Nat.mod_lt _ (by omega)⟩) := by
      dsimp only [vC]
      have hp : p < 12 := by split_ifs at hchk <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk <;> omega
      rw [Nat.mod_eq_of_lt (by omega : 2 * p < 24)]
      simp only [show (2 * p) % 2 = 0 by omega, ↓reduceIte, show 2 * p / 2 = p by omega]
    have hvB0 : vC (2 * q + 1) = inr (C.y ⟨(q + s_base) % 12, Nat.mod_lt _ (by omega)⟩) := by
      dsimp only [vC]
      have hq : q < 12 := by split_ifs at hchk <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk <;> omega
      rw [Nat.mod_eq_of_lt (by omega : 2 * q + 1 < 24)]
      simp only [show ¬((2 * q + 1) % 2 = 0) by omega, ↓reduceIte, show (2 * q + 1) / 2 = q by omega]
    by_cases hm0 : mode == 0
    · rw [if_pos hm0] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨hp, hq⟩, hlen⟩
      let vs := (f10ArcVerts (2 * p) (2 * q + 1) d0).map vC
      have hlen_v : vs.length = 22 := by simp [vs, f10ArcVerts, hlen]
      have hnd_v : vs.Nodup := by
        refine (harc_nd _ _ _ (by omega) (by omega)).map_on (fun x hx y hy hxy => ?_)
        rw [f10ArcVerts, List.mem_map] at hx hy
        obtain ⟨kx, _, rfl⟩ := hx; obtain ⟨ky, _, rfl⟩ := hy
        have hx24 : f10ArcStep (2 * p) d0 kx < 24 := by unfold f10ArcStep; split_ifs <;> exact Nat.mod_lt _ (by omega)
        have hy24 : f10ArcStep (2 * p) d0 ky < 24 := by unfold f10ArcStep; split_ifs <;> exact Nat.mod_lt _ (by omega)
        exact hvC_inj hx24 hy24 hxy
      apply hN22; refine f10_c22_of_list vs hlen_v hnd_v (fun i => ?_)
      by_cases hlast : i.val = 21
      · have h1 : vs[i.val]'(by omega) = vC (2 * q + 1) := by
          simp only [vs, f10ArcVerts, List.getElem_map, List.getElem_range]
          rw [show i.val = f10ArcLen (2 * p) (2 * q + 1) d0 by omega, harc_end _ _ _ (by omega) (by omega)]
        have h2 : vs[(i.val + 1) % 22]'(by omega) = vC (2 * p) := by
          simp only [vs, f10ArcVerts, List.getElem_map, List.getElem_range, show (i.val + 1) % 22 = 0 by omega, harc_0 (2 * p) d0 (by omega)]
        rw [h1, h2, hvA0, hvB0]; exact hchord.symm
      · have hmod : (i.val + 1) % 22 = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [vs, f10ArcVerts, List.getElem_map, List.getElem_range, hmod]
        exact harc_adj (2 * p) (2 * q + 1) d0 i.val (by omega) (by omega)
    · rw [if_neg hm0] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.contains_iff_mem] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨⟨hp, hq⟩, ha_in⟩, hb_in⟩, hj_ok⟩, hsum22⟩, hdisj_v⟩
      let A1 := if isL then 2 * a0 + 1 else 2 * a0
      let B1 := if isL then 2 * b0 + 1 else 2 * b0
      have ha12 : a0 < 12 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_in; omega
      have hb12 : b0 < 12 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_in; omega
      have hA1_24 : A1 < 24 := by dsimp only [A1]; split_ifs <;> omega
      have hB1_24 : B1 < 24 := by dsimp only [B1]; split_ifs <;> omega
      have ha_att : B.Adj (vC A1) u1 := by
        have h1 := (hatt_base a0 ha_in).1
        cases isL
        · simp only [Bool.false_eq_true, ↓reduceIte] at hside
          cases hu1' : u1 with
          | inl _ => rw [hu1'] at hside; cases hside.1
          | inr w1 =>
            rw [hu1'] at h1; dsimp only [attS] at h1; rw [Finset.mem_filter] at h1
            have h1' := h1.2; dsimp only [zFin] at h1'
            have hzv : ((((a0 + s_base) % 12 : ℕ) : ZMod 12)).val = (a0 + s_base) % 12 :=
              ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))
            have hvA : vC A1 = inl (C.x ⟨(a0 + s_base) % 12, Nat.mod_lt _ (by omega)⟩) := by
              unfold vC; dsimp only [A1]
              have hA0 : (if false = true then 2 * a0 + 1 else 2 * a0) = 2 * a0 := rfl
              simp only [show ((if false = true then 2 * a0 + 1 else 2 * a0) % 24) % 2 = 0 by rw [hA0]; omega, ↓reduceIte]
              exact congrArg inl (congrArg C.x (Fin.ext (by dsimp; rw [show 2 * a0 % 24 / 2 = a0 by omega])))
            rw [hvA]; simpa only [hzv] using h1'
        · simp only [↓reduceIte] at hside
          cases hu1' : u1 with
          | inr _ => rw [hu1'] at hside; cases hside.1
          | inl w1 =>
            rw [hu1'] at h1; dsimp only [attS] at h1; rw [Finset.mem_filter] at h1
            have h1' := h1.2; dsimp only [zFin] at h1'
            have hzv : ((((a0 + s_base) % 12 : ℕ) : ZMod 12)).val = (a0 + s_base) % 12 :=
              ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))
            have hvA : vC A1 = inr (C.y ⟨(a0 + s_base) % 12, Nat.mod_lt _ (by omega)⟩) := by
              change vC (2 * a0 + 1) = _
              unfold vC
              rw [if_neg (by omega : ¬(((2 * a0 + 1) % 24) % 2 = 0))]
              have hdiv : (2 * a0 + 1) % 24 / 2 = a0 := by omega
              exact congrArg inr (congrArg C.y (Fin.ext (by dsimp only []; rw [hdiv])))
            rw [hvA]; exact (by simpa only [hzv] using h1' : B.Adj (inl w1) _).symm
      have hb_att_of : ∀ (u : Fin a ⊕ Fin b), (u = u1 ∨ u = u2) → B.Adj u (vC B1) := by
        intro u hu
        have h1 : (((b0 + s_base) % 12 : ℕ) : ZMod 12) ∈ attS C u := by
          rcases hu with rfl | rfl; exact (hatt_base b0 hb_in).1; exact (hatt_base b0 hb_in).2
        have hus : if isL then u.isLeft else u.isRight := by
          cases isL
          · simp only [Bool.false_eq_true, ↓reduceIte] at hside ⊢
            rcases hu with rfl | rfl; exact hside.1; exact hside.2
          · simp only [↓reduceIte] at hside ⊢
            rcases hu with rfl | rfl; exact hside.1; exact hside.2
        cases isL
        · simp only [Bool.false_eq_true, ↓reduceIte] at hus
          cases hu' : u with
          | inl _ => rw [hu'] at hus; cases hus
          | inr w1 =>
            rw [hu'] at h1; dsimp only [attS] at h1; rw [Finset.mem_filter] at h1
            have h1' := h1.2; dsimp only [zFin] at h1'
            have hzv : ((((b0 + s_base) % 12 : ℕ) : ZMod 12)).val = (b0 + s_base) % 12 :=
              ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))
            have hvB : vC B1 = inl (C.x ⟨(b0 + s_base) % 12, Nat.mod_lt _ (by omega)⟩) := by
              unfold vC; dsimp only [B1]
              have hB0 : (if false = true then 2 * b0 + 1 else 2 * b0) = 2 * b0 := rfl
              simp only [show ((if false = true then 2 * b0 + 1 else 2 * b0) % 24) % 2 = 0 by rw [hB0]; omega, ↓reduceIte]
              exact congrArg inl (congrArg C.x (Fin.ext (by dsimp; rw [show 2 * b0 % 24 / 2 = b0 by omega])))
            rw [hvB]; exact (by simpa only [hzv] using h1' : B.Adj _ (inr w1)).symm
        · simp only [↓reduceIte] at hus
          cases hu' : u with
          | inr _ => rw [hu'] at hus; cases hus
          | inl w1 =>
            rw [hu'] at h1; dsimp only [attS] at h1; rw [Finset.mem_filter] at h1
            have h1' := h1.2; dsimp only [zFin] at h1'
            have hzv : ((((b0 + s_base) % 12 : ℕ) : ZMod 12)).val = (b0 + s_base) % 12 :=
              ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))
            have hvB : vC B1 = inr (C.y ⟨(b0 + s_base) % 12, Nat.mod_lt _ (by omega)⟩) := by
              change vC (2 * b0 + 1) = _
              unfold vC
              rw [if_neg (by omega : ¬(((2 * b0 + 1) % 24) % 2 = 0))]
              have hdiv : (2 * b0 + 1) % 24 / 2 = b0 := by omega
              exact congrArg inr (congrArg C.y (Fin.ext (by dsimp only []; rw [hdiv])))
            rw [hvB]; simpa only [hzv] using h1'
      -- Build external vertex list ext : List (Fin a ⊕ Fin b) of length 2*j + 1!
      have hext : ∃ ext : List (Fin a ⊕ Fin b), ∃ (_hlen : ext.length = 2 * j + 1), ext.Nodup ∧
          (∀ z ∈ ext, ¬ inC C z) ∧
          B.Adj (vC A1) (ext[0]'(by omega)) ∧
          B.Adj (ext[2 * j]'(by omega)) (vC B1) ∧
          (∀ k (hk : k < 2 * j), B.Adj (ext[k]'(by omega)) (ext[k + 1]'(by omega))) := by
        by_cases hm1 : mode = 1
        · rw [if_pos hm1, beq_iff_eq] at hj_ok; subst hj_ok
          exact ⟨[u1], rfl, List.nodup_singleton u1, fun z hz => by simp at hz; subst hz; exact hu1C,
            ha_att, hb_att_of u1 (Or.inl rfl), fun k hk => by omega⟩
        · rw [if_neg hm1, List.contains_iff_mem] at hj_ok
          obtain ⟨P, hPp, hPlen, hPdisj⟩ := hgetP j hj_ok
          have hslen : P.support.length = 2 * j + 1 := by rw [Walk.length_support, hPlen]
          refine ⟨P.support, hslen, hPp.support_nodup, hPdisj, ?_, ?_, ?_⟩
          · have h0 : P.support[0]'(by omega) = u1 := by
              rw [← Walk.getVert_eq_support_getElem P (by omega)]; exact Walk.getVert_zero P
            rw [h0]; exact ha_att
          · have he : P.support[2 * j]'(by omega) = u2 := by
              rw [← Walk.getVert_eq_support_getElem P (by omega)]
              have := Walk.getVert_length P; rwa [hPlen] at this
            rw [he]; exact hb_att_of u2 (Or.inr rfl)
          · intro k hk
            rw [← Walk.getVert_eq_support_getElem P (by omega), ← Walk.getVert_eq_support_getElem P (by omega)]
            exact P.adj_getVert_succ (by omega)
      obtain ⟨ext, hext_len, hext_nd, hext_out, hext_0, hext_end, hext_step⟩ := hext
      let l1 := f10ArcLen (2 * q + 1) A1 d0
      let l2 := f10ArcLen B1 (2 * p) d1
      have hsum22' : l1 + l2 + 3 + 2 * j = 22 := hsum22
      let v1 := (f10ArcVerts (2 * q + 1) A1 d0).map vC
      let v2 := (f10ArcVerts B1 (2 * p) d1).map vC
      let vs := v1 ++ ext ++ v2
      have hv1_len : v1.length = l1 + 1 := by simp [v1, f10ArcVerts, l1]
      have hv2_len : v2.length = l2 + 1 := by simp [v2, f10ArcVerts, l2]
      have hvs_len : vs.length = 22 := by simp [vs, hv1_len, hv2_len, hext_len]; omega
      have hnd_map : ∀ a' b' d', a' < 24 → b' < 24 → ((f10ArcVerts a' b' d').map vC).Nodup := by
        intro a' b' d' ha' hb'
        refine (harc_nd a' b' d' ha' hb').map_on (fun x hx y hy hxy => ?_)
        rw [f10ArcVerts, List.mem_map] at hx hy
        obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, rfl⟩ := hy
        exact hvC_inj (by unfold f10ArcStep; split_ifs <;> exact Nat.mod_lt _ (by omega))
                      (by unfold f10ArcStep; split_ifs <;> exact Nat.mod_lt _ (by omega)) hxy
      have hv1_v2_disj : List.Disjoint v1 v2 := by
        intro z hz1 hz2
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz1
        obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hz2
        have hx24 : x < 24 := by
          rw [f10ArcVerts, List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx
          unfold f10ArcStep; split_ifs <;> exact Nat.mod_lt _ (by omega)
        have hy24 : y < 24 := by
          rw [f10ArcVerts, List.mem_map] at hy; obtain ⟨_, _, rfl⟩ := hy
          unfold f10ArcStep; split_ifs <;> exact Nat.mod_lt _ (by omega)
        have hxy : y = x := hvC_inj hy24 hx24 hyx
        subst hxy
        have h1 := List.all_eq_true.mp hdisj_v y hx
        simp only [Bool.not_eq_true'] at h1
        have h2 := List.contains_iff_mem.mpr hy
        rw [h2] at h1; cases h1
      have hvs_nd : vs.Nodup := by
        refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hnd_map _ _ _ (by omega) hA1_24, hext_nd, fun z hz1 w hz2 hzw => ?_⟩,
          hnd_map _ _ _ hB1_24 (by omega), fun z hz1 w hz2 hzw => ?_⟩
        · subst hzw; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz1; exact hext_out (vC x) hz2 (hvC_inC x)
        · subst hzw; rcases List.mem_append.mp hz1 with h1 | h2
          · exact hv1_v2_disj h1 hz2
          · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz2; exact hext_out (vC x) h2 (hvC_inC x)
      apply hN22; refine f10_c22_of_list vs hvs_len hvs_nd (fun i => ?_)
      have hget_vs : ∀ (k : ℕ) (hk : k < 22),
          vs[k]'(by omega) =
            if h1 : k < l1 + 1 then v1[k]'(by omega)
            else if h2 : k < l1 + 1 + (2 * j + 1) then ext[k - (l1 + 1)]'(by omega)
            else v2[k - (l1 + 1 + (2 * j + 1))]'(by omega) := by
        intro k hk
        dsimp only [vs]
        by_cases h1 : k < l1 + 1
        · rw [dif_pos h1, List.getElem_append_left (by rw [List.length_append, hv1_len]; omega),
              List.getElem_append_left (by omega)]
        · rw [dif_neg h1]
          by_cases h2 : k < l1 + 1 + (2 * j + 1)
          · rw [dif_pos h2, List.getElem_append_left (by rw [List.length_append, hv1_len, hext_len]; omega),
                List.getElem_append_right (by omega)]
            congr 1; omega
          · rw [dif_neg h2, List.getElem_append_right (by rw [List.length_append, hv1_len, hext_len]; omega)]
            congr 1; rw [List.length_append, hv1_len, hext_len]
      by_cases hi1 : i.val < l1
      · have hmod : (i.val + 1) % 22 = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hget_vs i.val i.isLt, dif_pos (by omega), hget_vs ((i.val + 1) % 22) (by omega), dif_pos (by omega)]
        simp only [v1, f10ArcVerts, List.getElem_map, List.getElem_range, hmod]
        exact harc_adj (2 * q + 1) A1 d0 i.val (by omega) hi1
      · by_cases hi2 : i.val = l1
        · have hmod : (i.val + 1) % 22 = l1 + 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hidx : (i.val + 1) % 22 - (l1 + 1) = 0 := by omega
          rw [hget_vs i.val i.isLt, dif_pos (by omega), hget_vs ((i.val + 1) % 22) (by omega),
              dif_neg (by omega), dif_pos (by omega)]
          simp only [v1, f10ArcVerts, List.getElem_map, List.getElem_range, hidx]
          simp only [hi2]
          rw [harc_end (2 * q + 1) A1 d0 (by omega) hA1_24]; exact hext_0
        · by_cases hi3 : i.val < l1 + 1 + 2 * j
          · have hmod : (i.val + 1) % 22 = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hget_vs i.val i.isLt, dif_neg (by omega), dif_pos (by omega),
                hget_vs ((i.val + 1) % 22) (by omega), dif_neg (by omega), dif_pos (by omega)]
            have hst := hext_step (i.val - (l1 + 1)) (by omega)
            have hidx : (i.val + 1) % 22 - (l1 + 1) = i.val - (l1 + 1) + 1 := by omega
            simpa only [hidx] using hst
          · by_cases hi4 : i.val = l1 + 1 + 2 * j
            · have hmod : (i.val + 1) % 22 = l1 + 1 + (2 * j + 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
              rw [hget_vs i.val i.isLt, dif_neg (by omega), dif_pos (by omega),
                  hget_vs ((i.val + 1) % 22) (by omega), dif_neg (by omega), dif_neg (by omega)]
              have hidx1 : i.val - (l1 + 1) = 2 * j := by omega
              have hidx2 : (i.val + 1) % 22 - (l1 + 1 + (2 * j + 1)) = 0 := by omega
              simp only [v2, f10ArcVerts, List.getElem_map, List.getElem_range, hidx1, hidx2, harc_0 B1 d1 hB1_24]
              exact hext_end
            · by_cases hi5 : i.val < 21
              · have hmod : (i.val + 1) % 22 = i.val + 1 := Nat.mod_eq_of_lt (by omega)
                rw [hget_vs i.val i.isLt, dif_neg (by omega), dif_neg (by omega),
                    hget_vs ((i.val + 1) % 22) (by omega), dif_neg (by omega), dif_neg (by omega)]
                have hidx2 : (i.val + 1) % 22 - (l1 + 1 + (2 * j + 1)) = i.val - (l1 + 1 + (2 * j + 1)) + 1 := by omega
                simp only [v2, f10ArcVerts, List.getElem_map, List.getElem_range, hidx2]
                exact harc_adj B1 (2 * p) d1 (i.val - (l1 + 1 + (2 * j + 1))) hB1_24 (by omega)
              · have hi21 : i.val = 21 := by omega
                have hmod : (i.val + 1) % 22 = 0 := by rw [hi21]
                rw [hget_vs i.val i.isLt, dif_neg (by omega), dif_neg (by omega),
                    hget_vs ((i.val + 1) % 22) (by omega), dif_pos (by omega)]
                have hidx1 : i.val - (l1 + 1 + (2 * j + 1)) = l2 := by omega
                simp only [v1, v2, f10ArcVerts, List.getElem_map, List.getElem_range, hidx1, hmod,
                  harc_0 (2 * q + 1) d0 (by omega)]
                dsimp only [l2]
                rw [harc_end B1 (2 * p) d1 hB1_24 (by omega), hvA0, hvB0]; exact hchord
  -- Map edges of C via shift (-s_base) into the 28-element allowed set!
  let sh : Fin 12 × Fin 12 → ℕ × ℕ := fun p => ((p.1.val + 12 - s_base % 12) % 12, (p.2.val + 12 - s_base % 12) % 12)
  have hsh_inj : Function.Injective sh := fun a b hab => by
    have h1 := congrArg Prod.fst hab; have h2 := congrArg Prod.snd hab; dsimp [sh] at h1 h2
    have := a.1.isLt; have := a.2.isLt; have := b.1.isLt; have := b.2.isLt
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  rw [← card_image_of_injective _ hsh_inj]
  have hcount : ∀ (isL : Bool) (wits : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (alive : List (ℕ × ℕ)),
      (if isL then u1.isLeft ∧ u2.isLeft else u1.isRight ∧ u2.isRight) →
      alive.length = 4 →
      ((wits.all (f10CheckWit isL)) &&
       ((List.range 12).all fun p => (List.range 12).all fun q =>
          if (q == p) || ((q + 1) % 12 == p) || alive.contains (p, q) then true
          else wits.any fun w => w.1 == p && w.2.1 == q)) = true →
      ((univ.filter fun p : Fin 12 × Fin 12 => B.Adj (inl (C.x p.1)) (inr (C.y p.2))).image sh).card ≤ 28 := by
    intro isL wits alive hside hal_len hw_ok
    simp only [Bool.and_eq_true] at hw_ok
    let cycList : List (ℕ × ℕ) := (List.range 12).flatMap fun p => [(p, p), ((p + 1) % 12, p)]
    have hsub : (univ.filter fun p : Fin 12 × Fin 12 => B.Adj (inl (C.x p.1)) (inr (C.y p.2))).image sh ⊆
        (cycList ++ alive).toFinset := by
      intro x hx
      obtain ⟨⟨p0, q0⟩, hp_in, rfl⟩ := mem_image.mp hx
      have hadj := (mem_filter.mp hp_in).2
      set p := (p0.val + 12 - s_base % 12) % 12
      set q := (q0.val + 12 - s_base % 12) % 12
      have hp12 : p < 12 := Nat.mod_lt _ (by omega)
      have hq12 : q < 12 := Nat.mod_lt _ (by omega)
      have hcell := List.all_eq_true.mp (List.all_eq_true.mp hw_ok.2 p (List.mem_range.mpr hp12)) q (List.mem_range.mpr hq12)
      rw [List.mem_toFinset, List.mem_append]
      by_cases hc : ((q == p) || ((q + 1) % 12 == p) || alive.contains (p, q)) = true
      · simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
        rcases hc with (hqp0 | hqp) | hal
        · left; exact List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hq12, by show (p, q) ∈ [(q, q), ((q + 1) % 12, q)]; simp [hqp0]⟩
        · left; exact List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hq12, by show (p, q) ∈ [(q, q), ((q + 1) % 12, q)]; simp [hqp]⟩
        · right; exact hal
      · exfalso
        rw [if_neg hc] at hcell
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hcell
        obtain ⟨w, hw_mem, hwp, hwq⟩ := hcell
        have hch : B.Adj (inl (C.x ⟨(w.1 + s_base) % 12, Nat.mod_lt _ (by omega)⟩))
                         (inr (C.y ⟨(w.2.1 + s_base) % 12, Nat.mod_lt _ (by omega)⟩)) := by
          have hp_eq : (⟨(w.1 + s_base) % 12, Nat.mod_lt _ (by omega)⟩ : Fin 12) = p0 := Fin.ext (by
            have hp0lt := p0.isLt; dsimp; rw [hwp]; dsimp only [p]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hrem : (p0.val + 12 - s_base % 12 + s_base) % 12 = (p0.val + 12 - s_base % 12 + s_base % 12) % 12 := by
              rw [Nat.add_mod, Nat.add_mod (p0.val + 12 - s_base % 12) (s_base % 12), Nat.mod_mod]
            rw [hrem]; omega)
          have hq_eq : (⟨(w.2.1 + s_base) % 12, Nat.mod_lt _ (by omega)⟩ : Fin 12) = q0 := Fin.ext (by
            have hq0lt := q0.isLt; dsimp; rw [hwq]; dsimp only [q]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hrem : (q0.val + 12 - s_base % 12 + s_base) % 12 = (q0.val + 12 - s_base % 12 + s_base % 12) % 12 := by
              rw [Nat.add_mod, Nat.add_mod (q0.val + 12 - s_base % 12) (s_base % 12), Nat.mod_mod]
            rw [hrem]; omega)
          rw [hp_eq, hq_eq]; exact hadj
        exact hkill isL hside w (List.all_eq_true.mp hw_ok.1 w hw_mem) hch
    have hcard_le : (cycList ++ alive).toFinset.card ≤ 28 := by
      refine (List.toFinset_card_le _).trans ?_
      have hcl : cycList.length = 24 := by decide
      rw [List.length_append, hcl, hal_len]
    exact (card_le_card hsub).trans hcard_le
  rcases hsame with hL | hR
  · exact hcount true f10WitsL f10AliveL hL rfl f10_witsL_ok
  · exact hcount false f10WitsR f10AliveR hR rfl f10_witsR_ok


private lemma build_R2_f10_aux {m d1 d2 : ℕ} {eCB e12B : ℕ → ℕ → ℕ → ℕ}
    (hm11 : m = 11) (hd1_1 : d1 = 1) (hd2_1 : d2 = 1)
    {B : SG (Fin (4 * m - 1) ⊕ Fin (4 * m - 2))}
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (C1 : CObj B m d1) (C2 : CObj B m d2)
    {R : SG (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2))}
    (f : (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)))
    (hfS : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v ↔ B.Adj (f u) (f v))
    (hfDC1 : ∀ v, ¬ inC C1 (f v)) (hfDC2 : ∀ v, ¬ inC C2 (f v))
    (hnm1 : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d1 → ¬ (cG (2 * k') ⊑ B.induce {q | inC C1 q ∨ q = v}))
    (hnm2 : ∀ v, ¬ inC C1 v → ∀ k' : ℕ, m ≤ k' → k' < m + d2 → ¬ (cG (2 * k') ⊑ B.induce {q | inC C2 q ∨ q = v}))
    {W1 W2 : ℕ}
    (heC1_le : (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        p.1 ∈ C1.lSet ∧ p.2 ∈ C1.rSet ∧ B.Adj (inl p.1) (inr p.2)).card ≤ eCB m d1 W1)
    (heC2_le : (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        p.1 ∈ C2.lSet ∧ p.2 ∈ C2.rSet ∧ B.Adj (inl p.1) (inr p.2)).card ≤ eCB m d2 W2)
    (he12_le : (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet) ∨ (p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧
          B.Adj (inl p.1) (inr p.2)).card ≤ e12EdgeBound e12B m d1 d2 W1 W2)
    (hge : (4 * m - 1) * (4 * m - 2) ≤
      3 * (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => B.Adj (inl p.1) (inr p.2)).card)
    (hdecomp : (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => B.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => p.1 ∈ C1.lSet ∧ p.2 ∈ C1.rSet ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => p.1 ∈ C2.lSet ∧ p.2 ∈ C2.rSet ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet) ∨ (p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C1.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet) ∨ (p.1 ∉ C1.lSet ∪ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C2.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet) ∨ (p.1 ∉ C1.lSet ∪ C2.lSet ∧ p.2 ∈ C2.rSet)) ∧ B.Adj (inl p.1) (inr p.2)).card +
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        p.1 ∉ C1.lSet ∪ C2.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet ∧ B.Adj (inl p.1) (inr p.2)).card)
    (hR_card : (univ.filter fun p : Fin (2 * m - 1 - d1 - d2) × Fin (2 * m - 2 - d1 - d2) =>
        R.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        p.1 ∉ C1.lSet ∪ C2.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet ∧ B.Adj (inl p.1) (inr p.2)).card)
    (hcr1_eq : letI : NeZero (m + d1) := ⟨by omega⟩;
      ∑ v : Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2), (attS C1 (f v)).card =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C1.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet) ∨ (p.1 ∉ C1.lSet ∪ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧
          B.Adj (inl p.1) (inr p.2)).card)
    (hcr2_eq : letI : NeZero (m + d2) := ⟨by omega⟩;
      ∑ v : Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2), (attS C2 (f v)).card =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C2.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet) ∨ (p.1 ∉ C1.lSet ∪ C2.lSet ∧ p.2 ∈ C2.rSet)) ∧
          B.Adj (inl p.1) (inr p.2)).card) :
    letI : NeZero (m + d1) := ⟨by omega⟩
    letI : NeZero (m + d2) := ⟨by omega⟩
    ∃ eC1 eC2 : ℕ, eC1 ≤ eCB 11 1 W1 ∧ eC2 ≤ eCB 11 1 W2 ∧
      (4 * 11 - 1) * (4 * 11 - 2) ≤ 3 * (eC1 + eC2 + e12EdgeBound e12B 11 1 1 W1 W2 +
        (Finset.univ.filter fun p : Fin (2 * m - 1 - d1 - d2) × Fin (2 * m - 2 - d1 - d2) =>
          R.Adj (Sum.inl p.1) (Sum.inr p.2)).card + ∑ v, ((attS C1 (f v)).card + (attS C2 (f v)).card)) ∧
      ((∃ x y, x ≠ y ∧ x.isLeft = y.isLeft ∧ 4 ≤ (attS C1 (f x)).card ∧ 4 ≤ (attS C1 (f y)).card ∧
        (∃ P0 : R.Walk x y, P0.IsPath ∧ P0.length = 2) ∧
        (∃ l0 : ℕ, 1 ≤ l0 ∧ l0 ≤ 7 ∧ ∀ j : ℕ, j < 3 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j))) → eC1 ≤ 28) ∧
      ((∃ x y, x ≠ y ∧ x.isLeft = y.isLeft ∧ 4 ≤ (attS C2 (f x)).card ∧ 4 ≤ (attS C2 (f y)).card ∧
        (∃ P0 : R.Walk x y, P0.IsPath ∧ P0.length = 2) ∧
        (∃ l0 : ℕ, 1 ≤ l0 ∧ l0 ≤ 7 ∧ ∀ j : ℕ, j < 3 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j))) → eC2 ≤ 28) := by
  subst hm11; subst hd1_1; subst hd2_1
  letI : NeZero 12 := ⟨by omega⟩
  let eC1_act := (univ.filter fun p : Fin 12 × Fin 12 => B.Adj (inl (C1.x p.1)) (inr (C1.y p.2))).card
  let eC2_act := (univ.filter fun p : Fin 12 × Fin 12 => B.Adj (inl (C2.x p.1)) (inr (C2.y p.2))).card
  have heC1_eq : eC1_act = (univ.filter fun p : Fin (4 * 11 - 1) × Fin (4 * 11 - 2) =>
      p.1 ∈ C1.lSet ∧ p.2 ∈ C1.rSet ∧ B.Adj (inl p.1) (inr p.2)).card := by
    dsimp only [eC1_act]
    refine card_bij (fun p _ => (C1.x p.1, C1.y p.2)) ?_ ?_ ?_
    · intro p hp; rw [mem_filter] at hp ⊢
      exact ⟨mem_univ _, mem_image_of_mem C1.x (mem_univ p.1), mem_image_of_mem C1.y (mem_univ p.2), hp.2⟩
    · intro p1 _ p2 _ heq; exact Prod.ext (C1.hx (congrArg Prod.fst heq)) (C1.hy (congrArg Prod.snd heq))
    · intro q hq; obtain ⟨_, hx, hy, hadj⟩ := mem_filter.mp hq
      obtain ⟨i, _, hi⟩ := mem_image.mp hx; obtain ⟨j, _, hj⟩ := mem_image.mp hy
      exact ⟨(i, j), mem_filter.mpr ⟨mem_univ _, by rw [hi, hj]; exact hadj⟩, Prod.ext hi hj⟩
  have heC2_eq : eC2_act = (univ.filter fun p : Fin (4 * 11 - 1) × Fin (4 * 11 - 2) =>
      p.1 ∈ C2.lSet ∧ p.2 ∈ C2.rSet ∧ B.Adj (inl p.1) (inr p.2)).card := by
    dsimp only [eC2_act]
    refine card_bij (fun p _ => (C2.x p.1, C2.y p.2)) ?_ ?_ ?_
    · intro p hp; rw [mem_filter] at hp ⊢
      exact ⟨mem_univ _, mem_image_of_mem C2.x (mem_univ p.1), mem_image_of_mem C2.y (mem_univ p.2), hp.2⟩
    · intro p1 _ p2 _ heq; exact Prod.ext (C2.hx (congrArg Prod.fst heq)) (C2.hy (congrArg Prod.snd heq))
    · intro q hq; obtain ⟨_, hx, hy, hadj⟩ := mem_filter.mp hq
      obtain ⟨i, _, hi⟩ := mem_image.mp hx; obtain ⟨j, _, hj⟩ := mem_image.mp hy
      exact ⟨(i, j), mem_filter.mpr ⟨mem_univ _, by rw [hi, hj]; exact hadj⟩, Prod.ext hi hj⟩
  have hmapP : ∀ {x y} (P : R.Walk x y), P.IsPath →
      ∃ Q : B.Walk (f x) (f y), Q.IsPath ∧ Q.length = P.length ∧
        (∀ z ∈ Q.support, ¬ inC C1 z ∧ ¬ inC C2 z) := by
    intro x y P hPp
    let hom : R →g B := { toFun := f, map_rel' := fun h => (hfAdj _ _).mp h }
    refine ⟨P.map hom, hPp.map f.injective, by simp, fun z hz => ?_⟩
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨v, _, rfl⟩ := hz
    exact ⟨hfDC1 v, hfDC2 v⟩
  have hsame_f_of : ∀ {x y}, x.isLeft = y.isLeft → ((f x).isLeft ∧ (f y).isLeft) ∨ ((f x).isRight ∧ (f y).isRight) := by
    intro x y hsame
    have hlx := hfS x; have hly := hfS y
    cases hfx' : f x <;> cases hfy' : f y
    · exact Or.inl ⟨rfl, rfl⟩
    · rw [hfx'] at hlx; rw [hfy'] at hly; cases x <;> cases y <;> simp at hsame hlx hly
    · rw [hfx'] at hlx; rw [hfy'] at hly; cases x <;> cases y <;> simp at hsame hlx hly
    · exact Or.inr ⟨rfl, rfl⟩
  refine ⟨eC1_act, eC2_act, by rw [heC1_eq]; exact heC1_le, by rw [heC2_eq]; exact heC2_le, ?_, ?_, ?_⟩
  · rw [heC1_eq, heC2_eq, Finset.sum_add_distrib, hcr1_eq, hcr2_eq, hR_card]
    omega
  · rintro ⟨x, y, hxy, hsame, hwx, hwy, ⟨P0, hP0p, hP0l⟩, ⟨l0, hl01, hl07, hPl⟩⟩
    obtain ⟨Q0, hQ0p, hQ0l, hQ0d⟩ := hmapP P0 hP0p
    exact f10_m11_d1_le_28 hN2m C1 (fun h => hxy (f.injective h)) (hsame_f_of hsame)
      (hfDC1 x) (hfDC1 y) (hnm1 (f x)) (hnm1 (f y)) hwx hwy
      ⟨Q0, hQ0p, hQ0l.trans hP0l, fun z hz => (hQ0d z hz).1⟩
      ⟨l0, hl01, hl07, fun j hj => by
        obtain ⟨P, hPp, hPlen⟩ := hPl j hj
        obtain ⟨Q, hQp, hQl, hQd⟩ := hmapP P hPp
        exact ⟨Q, hQp, hQl.trans hPlen, fun z hz => (hQd z hz).1⟩⟩
  · rintro ⟨x, y, hxy, hsame, hwx, hwy, ⟨P0, hP0p, hP0l⟩, ⟨l0, hl01, hl07, hPl⟩⟩
    obtain ⟨Q0, hQ0p, hQ0l, hQ0d⟩ := hmapP P0 hP0p
    exact f10_m11_d1_le_28 hN2m C2 (fun h => hxy (f.injective h)) (hsame_f_of hsame)
      (hfDC2 x) (hfDC2 y) (hnm2 (f x) (hfDC1 x)) (hnm2 (f y) (hfDC1 y)) hwx hwy
      ⟨Q0, hQ0p, hQ0l.trans hP0l, fun z hz => (hQ0d z hz).2⟩
      ⟨l0, hl01, hl07, fun j hj => by
        obtain ⟨P, hPp, hPlen⟩ := hPl j hj
        obtain ⟨Q, hQp, hQl, hQd⟩ := hmapP P hPp
        exact ⟨Q, hQp, hQl.trans hPlen, fun z hz => (hQd z hz).2⟩⟩

lemma build_R2_ordered {m d1 d2 : ℕ} {eCB e12B : ℕ → ℕ → ℕ → ℕ}
    (hm : 10 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_hi : d1 ≤ 7) (hd12 : d1 ≤ d2) (hd_hi : d1 + d2 ≤ 2 * m - 2)
    (hKn : KneserBounds) (hFE : FiniteEngines)
    (hCC : CrossAndChordEngines) (hTZ : TradeoffAndZipperEngines)
    (hVEC : ValidECBound eCB m) (hVE12 : ValidE12Bound e12B m)
    {B : SG (Fin (4 * m - 1) ⊕ Fin (4 * m - 2))}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (hB_noMid : ∀ k : ℕ, m ≤ k → k < m + d1 → ¬ (cG (2 * k) ⊑ B))
    (hge : (4 * m - 1) * (4 * m - 2) ≤
      3 * (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => B.Adj (inl p.1) (inr p.2)).card)
    (C1 : CObj B m d1) (C2 : CObj B m d2)
    (hd12L : Disjoint C1.lSet C2.lSet) (hd12R : Disjoint C1.rSet C2.rSet)
    (hNM2 : ∀ k : ℕ, m ≤ k → k < m + d2 → ¬ (cG (2 * k) ⊑ B.induce {z | ¬ inC C1 z}))
    (hW1_le_W2 : letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩;
      d1 = d2 →
      ((univ.filter fun z => ¬ inC C1 z).image (fun z => (attS C1 z).card)).max.getD 0 ≤
      ((univ.filter fun z => ¬ inC C2 z).image (fun z => (attS C2 z).card)).max.getD 0)
    {R : SG (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2))}
    (f : (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)))
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, m ≤ k → ¬ (cG (2 * k) ⊑ R))
    (hfS : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v ↔ B.Adj (f u) (f v))
    (hfLs : ∀ x : Fin (2 * m - 1 - d1 - d2), ∃ x0 : Fin (4 * m - 1), f (inl x) = inl x0 ∧ x0 ∉ C1.lSet ∪ C2.lSet)
    (hfRs : ∀ y : Fin (2 * m - 2 - d1 - d2), ∃ y0 : Fin (4 * m - 2), f (inr y) = inr y0 ∧ y0 ∉ C1.rSet ∪ C2.rSet)
    (hfLj : ∀ x0 : Fin (4 * m - 1), x0 ∉ C1.lSet ∪ C2.lSet → ∃ x : Fin (2 * m - 1 - d1 - d2), f (inl x) = inl x0)
    (hfRj : ∀ y0 : Fin (4 * m - 2), y0 ∉ C1.rSet ∪ C2.rSet → ∃ y : Fin (2 * m - 2 - d1 - d2), f (inr y) = inr y0)
    (hR_card : (univ.filter fun p : Fin (2 * m - 1 - d1 - d2) × Fin (2 * m - 2 - d1 - d2) =>
        R.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        p.1 ∉ C1.lSet ∪ C2.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet ∧ B.Adj (inl p.1) (inr p.2)).card) :
    R2Data eCB e12B m := by
  letI : NeZero (m + d1) := ⟨by omega⟩
  letI : NeZero (m + d2) := ⟨by omega⟩
  have hdisjC : ∀ z, ¬ (inC C1 z ∧ inC C2 z) := by
    intro z ⟨h1, h2⟩; cases z with
    | inl u => exact Finset.disjoint_left.mp hd12L h1 h2
    | inr v => exact Finset.disjoint_left.mp hd12R h1 h2
  have hfDC1 : ∀ v, ¬ inC C1 (f v) := by
    intro v; cases v with
    | inl u => obtain ⟨x0, hfx, hx0⟩ := hfLs u; rw [hfx]; exact fun h => hx0 (mem_union_left _ h)
    | inr u => obtain ⟨y0, hfy, hy0⟩ := hfRs u; rw [hfy]; exact fun h => hy0 (mem_union_left _ h)
  have hfDC2 : ∀ v, ¬ inC C2 (f v) := by
    intro v; cases v with
    | inl u => obtain ⟨x0, hfx, hx0⟩ := hfLs u; rw [hfx]; exact fun h => hx0 (mem_union_right _ h)
    | inr u => obtain ⟨y0, hfy, hy0⟩ := hfRs u; rw [hfy]; exact fun h => hy0 (mem_union_right _ h)
  have hnm1 : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d1 →
      ¬ (cG (2 * k') ⊑ B.induce {q | inC C1 q ∨ q = v}) :=
    fun v k' hk1 hk2 h => hB_noMid k' hk1 hk2 (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩)
  have hnm2 : ∀ v, ¬ inC C1 v → ∀ k' : ℕ, m ≤ k' → k' < m + d2 →
      ¬ (cG (2 * k') ⊑ B.induce {q | inC C2 q ∨ q = v}) := by
    intro v hv1 k' hk1 hk2 h
    have hcopy : B.induce {q | inC C2 q ∨ q = v} ⊑ B.induce {q | ¬ inC C1 q} := by
      refine ⟨⟨⟨fun ⟨q, hq⟩ => ⟨q, ?_⟩, fun h1 => h1⟩, fun u w h1 => Subtype.ext (by
        have := congrArg Subtype.val h1; exact this)⟩⟩
      rcases hq with hq2 | rfl
      · exact fun hq1 => hdisjC q ⟨hq1, hq2⟩
      · exact hv1
    exact hNM2 k' hk1 hk2 (h.trans hcopy)
  -- Max over ALL vertices outside C1 (for W1), and over all vertices outside C2 (for W2)
  -- Wait: for C2, can v2* be in C1? If d1 < d2, v2* in C1 doesn't satisfy hNM2!
  -- Wait: if d1 = d2, hB_noMid gives no C_{2k} for k < m + d2 in ALL of B, so any v2* outside C2 works!
  -- And if d1 < d2, we only need W2 to bound w2 on R (since e12EdgeBound for d1 != d2 does NOT use W2!).
  -- Let's check: when d1 < d2, we maximize attS C2 over {z | ¬ inC C1 z ∧ ¬ inC C2 z} = range f (or C1^c \ C2 = range f)!
  -- Wait: what if R is empty (2m - 1 - d1 - d2 = 0)? Since d1 + d2 <= 2m - 2, 2m - 1 - d1 - d2 >= 1! So R ALWAYS has at least 1 left vertex!
  let S1_out : Finset (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)) := univ.filter fun z => ¬ inC C1 z
  have hS1_ne : S1_out.Nonempty := ⟨inl (C2.x ⟨0, by omega⟩), mem_filter.mpr ⟨mem_univ _, fun h => hdisjC _ ⟨h, mem_image_of_mem C2.x (mem_univ _)⟩⟩⟩
  obtain ⟨v1star, hv1m, hv1max⟩ := exists_max_image S1_out (fun z => (attS C1 z).card) hS1_ne
  let W1 := (attS C1 v1star).card
  have hW1_max_all : ∀ z, ¬ inC C1 z → (attS C1 z).card ≤ W1 := fun z hz => hv1max z (mem_filter.mpr ⟨mem_univ _, hz⟩)
  have hW1_le_dC : W1 ≤ dCSharp m d1 :=
    attS_card_le_dCSharp (by omega) hd1_lo hCC C1 v1star (mem_filter.mp hv1m).2 (hnm1 v1star)
  have heC1_le : (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      p.1 ∈ C1.lSet ∧ p.2 ∈ C1.rSet ∧ B.Adj (inl p.1) (inr p.2)).card ≤ eCB m d1 W1 :=
    eC_le_validEC_of_v (by omega) hd1_lo (by omega) hVEC hBp C1 v1star (mem_filter.mp hv1m).2 (hnm1 v1star)
  -- Now choose S2_out depending on whether d1 = d2!
  let S2_out : Finset (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)) :=
    if d1 = d2 then univ.filter fun z => ¬ inC C2 z
    else univ.filter fun z => ¬ inC C1 z ∧ ¬ inC C2 z
  have hS2_ne : S2_out.Nonempty := by
    have hv0 : ¬ inC C1 (f (inl ⟨0, by omega⟩)) ∧ ¬ inC C2 (f (inl ⟨0, by omega⟩)) :=
      ⟨hfDC1 _, hfDC2 _⟩
    dsimp only [S2_out]
    split_ifs
    · exact ⟨f (inl ⟨0, by omega⟩), mem_filter.mpr ⟨mem_univ _, hv0.2⟩⟩
    · exact ⟨f (inl ⟨0, by omega⟩), mem_filter.mpr ⟨mem_univ _, hv0⟩⟩
  obtain ⟨v2star, hv2m, hv2max⟩ := exists_max_image S2_out (fun z => (attS C2 z).card) hS2_ne
  let W2 := (attS C2 v2star).card
  have hv2_notC2 : ¬ inC C2 v2star := by
    dsimp only [S2_out] at hv2m; split_ifs at hv2m
    · exact (mem_filter.mp hv2m).2
    · exact (mem_filter.mp hv2m).2.2
  have hv2_nm2 : ∀ k' : ℕ, m ≤ k' → k' < m + d2 → ¬ (cG (2 * k') ⊑ B.induce {q | inC C2 q ∨ q = v2star}) := by
    intro k' hk1 hk2 h
    by_cases heq : d1 = d2
    · exact hB_noMid k' hk1 (by omega) (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩)
    · dsimp only [S2_out] at hv2m; rw [if_neg heq] at hv2m
      exact hnm2 v2star (mem_filter.mp hv2m).2.1 k' hk1 hk2 h
  have hW2_le_dC : W2 ≤ dCSharp m d2 :=
    attS_card_le_dCSharp (by omega) (by omega) hCC C2 v2star hv2_notC2 hv2_nm2
  have heC2_le : (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      p.1 ∈ C2.lSet ∧ p.2 ∈ C2.rSet ∧ B.Adj (inl p.1) (inr p.2)).card ≤ eCB m d2 W2 :=
    eC_le_validEC_of_v (by omega) (by omega) (by omega) hVEC hBp C2 v2star hv2_notC2 hv2_nm2
  have hW1_le_W2' : d1 = d2 → W1 ≤ W2 := by
    intro heq
    have h1 := hW1_le_W2 heq
    have hmax_eq : ∀ (S : Finset (Fin (4 * m - 1) ⊕ Fin (4 * m - 2))) (g : Fin (4 * m - 1) ⊕ Fin (4 * m - 2) → ℕ)
        (v : Fin (4 * m - 1) ⊕ Fin (4 * m - 2)), v ∈ S → (∀ z ∈ S, g z ≤ g v) →
        (S.image g).max.getD 0 = g v := by
      intro S g v hv hmax
      have hm_eq : (S.image g).max = some (g v) := by
        apply le_antisymm
        · exact Finset.max_le fun a ha => by obtain ⟨z, hz, rfl⟩ := mem_image.mp ha; exact WithBot.coe_le_coe.mpr (hmax z hz)
        · exact Finset.le_max (mem_image_of_mem _ hv)
      rw [hm_eq]; rfl
    have hmax1 := hmax_eq S1_out (fun z => (attS C1 z).card) v1star hv1m hv1max
    have hS2eq : S2_out = univ.filter fun z => ¬ inC C2 z := if_pos heq
    have hmax2 := hmax_eq S2_out (fun z => (attS C2 z).card) v2star hv2m hv2max
    rw [hS2eq] at hmax2
    dsimp only [S1_out, W1, W2] at hmax1 hmax2 ⊢
    omega
  have hW2_inC1 : d1 = d2 → ∀ v, inC C1 v → (attS C2 v).card ≤ W2 := by
    intro heq v hv1
    have hS2eq : S2_out = univ.filter fun z => ¬ inC C2 z := if_pos heq
    exact hv2max v (hS2eq ▸ mem_filter.mpr ⟨mem_univ _, fun hv2 => hdisjC v ⟨hv1, hv2⟩⟩)
  have he12_le : (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      ((p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet) ∨ (p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧
        B.Adj (inl p.1) (inr p.2)).card ≤ e12EdgeBound e12B m d1 d2 W1 W2 := by
    by_cases heq : d1 = d2
    · exact e12_le_edgeBound hm hd1_lo hd12 hd_hi hFE hCC hVE12 hBp C1 C2 hd12L hd12R
        (fun k hk1 hk2 h => hB_noMid k hk1 hk2 (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩))
        W1 W2 (fun v hv2 => hW1_max_all v (fun hv1 => hdisjC v ⟨hv1, hv2⟩)) (hW2_inC1 heq)
    · -- When d1 != d2, e12EdgeBound does not depend on W2, so pass W2' := m + d2 (any upper bound)
      have h1 := e12_le_edgeBound hm hd1_lo hd12 hd_hi hFE hCC hVE12 hBp C1 C2 hd12L hd12R
        (fun k hk1 hk2 h => hB_noMid k hk1 hk2 (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩))
        W1 (m + d2) (fun v hv2 => hW1_max_all v (fun hv1 => hdisjC v ⟨hv1, hv2⟩))
        (fun v _ => le_trans (card_le_univ _) (by rw [ZMod.card]))
      unfold e12EdgeBound at h1 ⊢
      dsimp only at h1 ⊢
      rw [if_neg heq] at h1 ⊢
      exact h1
  let w1 : Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2) → ℕ := fun v => (attS C1 (f v)).card
  let w2 : Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2) → ℕ := fun v => (attS C2 (f v)).card
  have hw_le : ∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2 := by
    intro v
    constructor
    · exact hW1_max_all (f v) (hfDC1 v)
    · apply hv2max (f v)
      dsimp only [S2_out]; split_ifs
      · exact mem_filter.mpr ⟨mem_univ _, hfDC2 v⟩
      · exact mem_filter.mpr ⟨mem_univ _, hfDC1 v, hfDC2 v⟩
  have hcr1_eq : ∑ v : Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2), w1 v =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C1.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet) ∨ (p.1 ∉ C1.lSet ∪ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧
          B.Adj (inl p.1) (inr p.2)).card := by
    have h1 := sa_cr C1 f (C1.lSet ∪ C2.lSet)ᶜ (C1.rSet ∪ C2.rSet)ᶜ
      (Finset.disjoint_left.mpr fun a ha hb => (mem_compl.mp ha) (mem_union_left _ hb))
      (Finset.disjoint_left.mpr fun a ha hb => (mem_compl.mp ha) (mem_union_left _ hb))
      (fun u => by obtain ⟨x0, hfx, hx0⟩ := hfLs u; exact ⟨x0, hfx, mem_compl.mpr hx0⟩)
      (fun v => by obtain ⟨y0, hfy, hy0⟩ := hfRs v; exact ⟨y0, hfy, mem_compl.mpr hy0⟩)
      (fun x0 hx0 => hfLj x0 (mem_compl.mp hx0))
      (fun y0 hy0 => hfRj y0 (mem_compl.mp hy0))
    rw [h1]; congr 1; ext p; simp [mem_compl]
  have hcr2_eq : ∑ v : Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2), w2 v =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C2.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet) ∨ (p.1 ∉ C1.lSet ∪ C2.lSet ∧ p.2 ∈ C2.rSet)) ∧
          B.Adj (inl p.1) (inr p.2)).card := by
    have h1 := sa_cr C2 f (C1.lSet ∪ C2.lSet)ᶜ (C1.rSet ∪ C2.rSet)ᶜ
      (Finset.disjoint_left.mpr fun a ha hb => (mem_compl.mp ha) (mem_union_right _ hb))
      (Finset.disjoint_left.mpr fun a ha hb => (mem_compl.mp ha) (mem_union_right _ hb))
      (fun u => by obtain ⟨x0, hfx, hx0⟩ := hfLs u; exact ⟨x0, hfx, mem_compl.mpr hx0⟩)
      (fun v => by obtain ⟨y0, hfy, hy0⟩ := hfRs v; exact ⟨y0, hfy, mem_compl.mpr hy0⟩)
      (fun x0 hx0 => hfLj x0 (mem_compl.mp hx0))
      (fun y0 hy0 => hfRj y0 (mem_compl.mp hy0))
    rw [h1]; congr 1; ext p; simp [mem_compl]
  have hdecomp := ed_r2 B C1.lSet C2.lSet C1.rSet C2.rSet hd12L hd12R
  have hEdgeIneq : (4 * m - 1) * (4 * m - 2) ≤ 3 * (eCB m d1 W1 + eCB m d2 W2 +
      e12EdgeBound e12B m d1 d2 W1 W2 +
      (univ.filter fun p : Fin (2 * m - 1 - d1 - d2) × Fin (2 * m - 2 - d1 - d2) =>
        R.Adj (inl p.1) (inr p.2)).card + ∑ v, (w1 v + w2 v)) := by
    rw [Finset.sum_add_distrib, hcr1_eq, hcr2_eq, hR_card]
    omega
  -- Common-neighbor bound for C2 needs a graph without C1 (i.e. B1 extracted from B \ C1)
  obtain ⟨_, _, B1, g1, hB1_bip, _, hg1_adj, hg1L_sub, hg1R_sub, hg1L_surj, hg1R_surj, _⟩ :=
    extC B hBp C1.lSet C1.rSet C1.lSet_card C1.rSet_card
  have hB1_noMid : ∀ k : ℕ, m ≤ k → k < m + d2 → ¬ (cG (2 * k) ⊑ B1) := by
    intro k hk1 hk2 hcyc
    have hcopy : B1 ⊑ B.induce {z | ¬ inC C1 z} := by
      refine ⟨⟨⟨fun v => ⟨g1 v, ?_⟩, fun h => (hg1_adj _ _).mp h⟩,
        fun u v h => g1.injective (congrArg Subtype.val h)⟩⟩
      cases v with
      | inl u => obtain ⟨x0, hx0, hnot⟩ := hg1L_sub u; rw [hx0]; exact hnot
      | inr v => obtain ⟨y0, hy0, hnot⟩ := hg1R_sub v; rw [hy0]; exact hnot
    exact hNM2 k hk1 hk2 (hcyc.trans hcopy)
  let invL1 : ∀ x0 : Fin (4 * m - 1), x0 ∉ C1.lSet → Fin (4 * m - 1 - (m + d1)) :=
    fun x0 hx0 => choose (hg1L_surj x0 hx0)
  let invR1 : ∀ y0 : Fin (4 * m - 2), y0 ∉ C1.rSet → Fin (4 * m - 2 - (m + d1)) :=
    fun y0 hy0 => choose (hg1R_surj y0 hy0)
  have hinvL1 : ∀ x0 (hx0 : x0 ∉ C1.lSet), g1 (inl (invL1 x0 hx0)) = inl x0 :=
    fun x0 hx0 => choose_spec (hg1L_surj x0 hx0)
  have hinvR1 : ∀ y0 (hy0 : y0 ∉ C1.rSet), g1 (inr (invR1 y0 hy0)) = inr y0 :=
    fun y0 hy0 => choose_spec (hg1R_surj y0 hy0)
  have hx2_not1 : ∀ i : Fin (m + d2), C2.x i ∉ C1.lSet :=
    fun i h => Finset.disjoint_left.mp hd12L h (mem_image_of_mem C2.x (mem_univ i))
  have hy2_not1 : ∀ j : Fin (m + d2), C2.y j ∉ C1.rSet :=
    fun j h => Finset.disjoint_left.mp hd12R h (mem_image_of_mem C2.y (mem_univ j))
  let C2_in_B1 : CObj B1 m d2 :=
    { x := fun i => invL1 (C2.x i) (hx2_not1 i)
      y := fun j => invR1 (C2.y j) (hy2_not1 j)
      hx := fun i j h => C2.hx (inl.inj (by
        have h1 := congrArg (fun u => g1 (inl u)) h
        dsimp only at h1
        rw [hinvL1 (C2.x i) (hx2_not1 i), hinvL1 (C2.x j) (hx2_not1 j)] at h1; exact h1))
      hy := fun i j h => C2.hy (inr.inj (by
        have h1 := congrArg (fun u => g1 (inr u)) h
        dsimp only at h1
        rw [hinvR1 (C2.y i) (hy2_not1 i), hinvR1 (C2.y j) (hy2_not1 j)] at h1; exact h1))
      hxy := fun i => (hg1_adj _ _).mpr (by rw [hinvL1 (C2.x i) (hx2_not1 i), hinvR1 (C2.y i) (hy2_not1 i)]; exact C2.hxy i)
      hyx := fun i => (hg1_adj _ _).mpr (by rw [hinvR1 (C2.y i) (hy2_not1 i), hinvL1 (C2.x _) (hx2_not1 _)]; exact C2.hyx i) }
  have hfx_not1 : ∀ u : Fin (2 * m - 1 - d1 - d2), choose (hfLs u) ∉ C1.lSet :=
    fun u h => (choose_spec (hfLs u)).2 (mem_union_left _ h)
  have hfy_not1 : ∀ w : Fin (2 * m - 2 - d1 - d2), choose (hfRs w) ∉ C1.rSet :=
    fun w h => (choose_spec (hfRs w)).2 (mem_union_left _ h)
  let mapB1 : (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)) →
      (Fin (4 * m - 1 - (m + d1)) ⊕ Fin (4 * m - 2 - (m + d1))) := fun v =>
    match v with
    | inl u => inl (invL1 (choose (hfLs u)) (hfx_not1 u))
    | inr w => inr (invR1 (choose (hfRs w)) (hfy_not1 w))
  have hgf0 : ∀ z, g1 (mapB1 z) = f z := by
    intro z; cases z with
    | inl a => dsimp only [mapB1]; rw [hinvL1 (choose (hfLs a)) (hfx_not1 a), ← (choose_spec (hfLs a)).1]
    | inr b => dsimp only [mapB1]; rw [hinvR1 (choose (hfRs b)) (hfy_not1 b), ← (choose_spec (hfRs b)).1]
  let f_in_B1 : (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)) ↪
      (Fin (4 * m - 1 - (m + d1)) ⊕ Fin (4 * m - 2 - (m + d1))) :=
    { toFun := mapB1
      inj' := fun u v h => f.injective (by rw [← hgf0 u, ← hgf0 v, h]) }
  have hgf : ∀ z, g1 (f_in_B1 z) = f z := hgf0
  have hfB1_adj : ∀ u v, R.Adj u v → B1.Adj (f_in_B1 u) (f_in_B1 v) := fun u v h =>
    (hg1_adj _ _).mpr (by rw [hgf u, hgf v]; exact (hfAdj u v).mp h)
  have hfB1_DC2 : ∀ v, ¬ inC C2_in_B1 (f_in_B1 v) := by
    intro v hmem; apply hfDC2 v
    cases v with
    | inl a =>
      change invL1 (choose (hfLs a)) (hfx_not1 a) ∈ C2_in_B1.lSet at hmem
      obtain ⟨i, _, hi⟩ := mem_image.mp hmem
      have h1 := congrArg (fun u => g1 (inl u)) hi
      dsimp only [C2_in_B1] at h1
      rw [hinvL1 (C2.x i) (hx2_not1 i), hinvL1 (choose (hfLs a)) (hfx_not1 a), ← (choose_spec (hfLs a)).1] at h1
      rw [← h1]; exact mem_image_of_mem C2.x (mem_univ i)
    | inr b =>
      change invR1 (choose (hfRs b)) (hfy_not1 b) ∈ C2_in_B1.rSet at hmem
      obtain ⟨j, _, hj⟩ := mem_image.mp hmem
      have h1 := congrArg (fun u => g1 (inr u)) hj
      dsimp only [C2_in_B1] at h1
      rw [hinvR1 (C2.y j) (hy2_not1 j), hinvR1 (choose (hfRs b)) (hfy_not1 b), ← (choose_spec (hfRs b)).1] at h1
      rw [← h1]; exact mem_image_of_mem C2.y (mem_univ j)
  have hatt_B1_eq : ∀ v, (attS C2_in_B1 (f_in_B1 v)).card = w2 v := by
    intro v; dsimp only [w2]
    congr 1; cases v with
    | inl a =>
      have hfa : f (inl a) = inl (choose (hfLs a)) := (choose_spec (hfLs a)).1
      have hfb1 : f_in_B1 (inl a) = inl (invL1 (choose (hfLs a)) (hfx_not1 a)) := rfl
      rw [hfa, hfb1]; ext j
      simp only [attS, mem_filter, mem_univ, true_and]
      change B1.Adj (inl (invL1 (choose (hfLs a)) (hfx_not1 a))) (inr (invR1 (C2.y (zFin j)) (hy2_not1 (zFin j)))) ↔
        B.Adj (inl (choose (hfLs a))) (inr (C2.y (zFin j)))
      rw [hg1_adj, hinvL1 (choose (hfLs a)) (hfx_not1 a), hinvR1 (C2.y (zFin j)) (hy2_not1 (zFin j))]
    | inr b =>
      have hfb : f (inr b) = inr (choose (hfRs b)) := (choose_spec (hfRs b)).1
      have hfb1 : f_in_B1 (inr b) = inr (invR1 (choose (hfRs b)) (hfy_not1 b)) := rfl
      rw [hfb, hfb1]; ext i
      simp only [attS, mem_filter, mem_univ, true_and]
      change B1.Adj (inl (invL1 (C2.x (zFin i)) (hx2_not1 (zFin i)))) (inr (invR1 (choose (hfRs b)) (hfy_not1 b))) ↔
        B.Adj (inl (C2.x (zFin i))) (inr (choose (hfRs b)))
      rw [hg1_adj, hinvL1 (C2.x (zFin i)) (hx2_not1 (zFin i)), hinvR1 (choose (hfRs b)) (hfy_not1 b)]
  refine ⟨d1, d2, hd1_lo, hd1_hi, hd12, hd_hi, W1, W2, hW1_le_dC, hW2_le_dC, hW1_le_W2',
    R, w1, w2, hRb, hRf, hw_le, hEdgeIneq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v _ k ℓ hk hpaths
    have hwin1 := forb_pf hm hd1_lo hk hBp hN2m C1 f hfS (fun a1 a2 h => (hfAdj a1 a2).mp h) hfDC1 hpaths
    have hwin2 := forb_pf hm (by omega) hk hBp hN2m C2 f hfS (fun a1 a2 h => (hfAdj a1 a2).mp h) hfDC2 hpaths
    exact ⟨tradeT_bound hm hd1_lo hk hKn hFE hCC hTZ (attS C1 (f u)) (attS C1 (f v))
        (attS_zmod_forb (by omega) hd1_lo C1 (f u) (hfDC1 u) (hnm1 (f u)))
        (attS_zmod_forb (by omega) hd1_lo C1 (f v) (hfDC1 v) (hnm1 (f v))) hwin1,
      tradeT_bound hm (by omega) hk hKn hFE hCC hTZ (attS C2 (f u)) (attS C2 (f v))
        (attS_zmod_forb (by omega) (by omega) C2 (f u) (hfDC2 u) (hnm2 (f u) (hfDC1 u)))
        (attS_zmod_forb (by omega) (by omega) C2 (f v) (hfDC2 v) (hnm2 (f v) (hfDC1 v))) hwin2⟩
  · intro u v z huv huz hvz
    have hc1 := common_nbr_bound hm hd1_lo hFE hBp hB_noMid C1 f (fun a1 a2 h => (hfAdj a1 a2).mp h) hfDC1 hCC huv huz hvz
    have hc2 := common_nbr_bound hm (by omega) hFE hB1_bip hB1_noMid C2_in_B1 f_in_B1 hfB1_adj hfB1_DC2 hCC huv huz hvz
    rw [hatt_B1_eq u, hatt_B1_eq v] at hc2
    exact ⟨hc1.1, hc1.2, hc2.1, hc2.2⟩
  · intro u v huv hsame hu1 hv1 hu2 hv2
    have hsame_f : ((f u).isLeft ∧ (f v).isLeft) ∨ ((f u).isRight ∧ (f v).isRight) := by
      have hlu := hfS u; have hlv := hfS v
      cases hfu : f u <;> cases hfv : f v
      · exact Or.inl ⟨rfl, rfl⟩
      · rw [hfu] at hlu; rw [hfv] at hlv; cases hu' : u <;> cases hv' : v <;> simp [hu', hv'] at hsame hlu hlv
      · rw [hfu] at hlu; rw [hfv] at hlv; cases hu' : u <;> cases hv' : v <;> simp [hu', hv'] at hsame hlu hlv
      · exact Or.inr ⟨rfl, rfl⟩
    exact kappaWin_conflict hm hd1_lo (by omega) hTZ hN2m C1 C2 hdisjC
      (fun h => huv (f.injective h)) hsame_f (hfDC1 u) (hfDC2 u) (hfDC1 v) (hfDC2 v)
      (fun z _ => hnm1 z)
      (fun z hz => by rcases hz with rfl | rfl; exact hnm2 (f u) (hfDC1 u); exact hnm2 (f v) (hfDC1 v))
      hu1 hv1 hu2 hv2
  · intro x y hxy hsame
    have hfB1_side : ∀ v, (f_in_B1 v).isLeft ↔ v.isLeft := fun v => by cases v <;> simp [f_in_B1, mapB1]
    refine ⟨forb_same_exactMaxT (by omega) hd1_lo hB_noMid C1 f hfS (fun u v h => (hfAdj u v).mp h) hfDC1 x y hxy hsame, ?_⟩
    intro forb hforb
    have h2 := forb_same_exactMaxT (by omega) (by omega) hB1_noMid C2_in_B1 f_in_B1 hfB1_side hfB1_adj hfB1_DC2 x y hxy hsame forb hforb
    rwa [hatt_B1_eq x, hatt_B1_eq y] at h2
  · intro x y hxl hyr
    have hfB1_side : ∀ v, (f_in_B1 v).isLeft ↔ v.isLeft := fun v => by cases v <;> simp [f_in_B1, mapB1]
    refine ⟨forb_opp_exactMaxT (by omega) hd1_lo hB_noMid C1 f hfS (fun u v h => (hfAdj u v).mp h) hfDC1 x y hxl hyr, ?_⟩
    intro forb hforb
    have h2 := forb_opp_exactMaxT (by omega) (by omega) hB1_noMid C2_in_B1 f_in_B1 hfB1_side hfB1_adj hfB1_DC2 x y hxl hyr forb hforb
    rwa [hatt_B1_eq x, hatt_B1_eq y] at h2
  · intro x y hxy hsame
    have hsame_f : ((f x).isLeft ∧ (f y).isLeft) ∨ ((f x).isRight ∧ (f y).isRight) := by
      have hlx := hfS x; have hly := hfS y
      cases hfx' : f x <;> cases hfy' : f y
      · exact Or.inl ⟨rfl, rfl⟩
      · rw [hfx'] at hlx; rw [hfy'] at hly; cases x <;> cases y <;> simp at hsame hlx hly
      · rw [hfx'] at hlx; rw [hfy'] at hly; cases x <;> cases y <;> simp at hsame hlx hly
      · exact Or.inr ⟨rfl, rfl⟩
    exact exactKneserFullForb_sound (by omega) hd1_lo hd12 hB_noMid C1 C2 hdisjC
      (fun h => hxy (f.injective h)) hsame_f (hfDC1 x) (hfDC2 x) (hfDC1 y) (hfDC2 y)
      (fun z _ => hnm1 z)
      (fun z hz => by rcases hz with rfl | rfl; exact hnm2 (f x) (hfDC1 x); exact hnm2 (f y) (hfDC1 y))
  · intro hm11 hd1_1 hd2_1
    exact build_R2_f10_aux hm11 hd1_1 hd2_1 hN2m C1 C2 f hfS hfAdj hfDC1 hfDC2 hnm1 hnm2
      heC1_le heC2_le he12_le hge hdecomp hR_card hcr1_eq hcr2_eq

lemma build_R3_ordered {m d1 d2 d3 : ℕ} {eCB e12B : ℕ → ℕ → ℕ → ℕ}
    (hm : 10 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_hi : d1 ≤ 7) (hd12 : d1 ≤ d2) (hd23 : d2 ≤ d3)
    (hd_hi : d1 + d2 + d3 ≤ m - 2)
    (hKn : KneserBounds) (hFE : FiniteEngines)
    (hCC : CrossAndChordEngines) (hTZ : TradeoffAndZipperEngines)
    (hVEC : ValidECBound eCB m) (hVE12 : ValidE12Bound e12B m)
    {B : SG (Fin (4 * m - 1) ⊕ Fin (4 * m - 2))}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (hB_noMid : ∀ k : ℕ, m ≤ k → k < m + d1 → ¬ (cG (2 * k) ⊑ B))
    (hge : (4 * m - 1) * (4 * m - 2) ≤
      3 * (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => B.Adj (inl p.1) (inr p.2)).card)
    (C1 : CObj B m d1) (C2 : CObj B m d2) (C3 : CObj B m d3)
    (hd12L : Disjoint C1.lSet C2.lSet) (hd13L : Disjoint C1.lSet C3.lSet) (hd23L : Disjoint C2.lSet C3.lSet)
    (hd12R : Disjoint C1.rSet C2.rSet) (hd13R : Disjoint C1.rSet C3.rSet) (hd23R : Disjoint C2.rSet C3.rSet)
    (hNM2 : ∀ k : ℕ, m ≤ k → k < m + d2 → ¬ (cG (2 * k) ⊑ B.induce {z | ¬ inC C1 z}))
    (hNM3 : ∀ k : ℕ, m ≤ k → k < m + d3 → ¬ (cG (2 * k) ⊑ B.induce {z | ¬ inC C1 z ∧ ¬ inC C2 z}))
    (hOrd12 : letI : NeZero (m + d1) := ⟨by omega⟩; letI : NeZero (m + d2) := ⟨by omega⟩;
      d1 = d2 →
      ((univ.filter fun z => ¬ inC C1 z).image (fun z => (attS C1 z).card)).max.getD 0 ≤
      ((univ.filter fun z => ¬ inC C2 z).image (fun z => (attS C2 z).card)).max.getD 0)
    (hOrd23 : letI : NeZero (m + d2) := ⟨by omega⟩; letI : NeZero (m + d3) := ⟨by omega⟩;
      d2 = d3 →
      ((if d1 = d2 then univ.filter fun z => ¬ inC C2 z else univ.filter fun z => ¬ inC C1 z ∧ ¬ inC C2 z).image
        (fun z => (attS C2 z).card)).max.getD 0 ≤
      ((if d1 = d3 then univ.filter fun z => ¬ inC C3 z else univ.filter fun z => ¬ inC C1 z ∧ ¬ inC C3 z).image
        (fun z => (attS C3 z).card)).max.getD 0)
    {R : SG (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3))}
    (f : (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)))
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, m ≤ k → ¬ (cG (2 * k) ⊑ R))
    (hfS : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v ↔ B.Adj (f u) (f v))
    (hfLs : ∀ x : Fin (m - 1 - d1 - d2 - d3), ∃ x0 : Fin (4 * m - 1), f (inl x) = inl x0 ∧ x0 ∉ C1.lSet ∪ C2.lSet ∪ C3.lSet)
    (hfRs : ∀ y : Fin (m - 2 - d1 - d2 - d3), ∃ y0 : Fin (4 * m - 2), f (inr y) = inr y0 ∧ y0 ∉ C1.rSet ∪ C2.rSet ∪ C3.rSet)
    (hfLj : ∀ x0 : Fin (4 * m - 1), x0 ∉ C1.lSet ∪ C2.lSet ∪ C3.lSet → ∃ x : Fin (m - 1 - d1 - d2 - d3), f (inl x) = inl x0)
    (hfRj : ∀ y0 : Fin (4 * m - 2), y0 ∉ C1.rSet ∪ C2.rSet ∪ C3.rSet → ∃ y : Fin (m - 2 - d1 - d2 - d3), f (inr y) = inr y0)
    (hR_card : (univ.filter fun p : Fin (m - 1 - d1 - d2 - d3) × Fin (m - 2 - d1 - d2 - d3) =>
        R.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        p.1 ∉ C1.lSet ∪ C2.lSet ∪ C3.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet ∪ C3.rSet ∧ B.Adj (inl p.1) (inr p.2)).card) :
    R3Data eCB e12B m := by
  letI : NeZero (m + d1) := ⟨by omega⟩
  letI : NeZero (m + d2) := ⟨by omega⟩
  letI : NeZero (m + d3) := ⟨by omega⟩
  have hdisj12 : ∀ z, ¬ (inC C1 z ∧ inC C2 z) := fun z ⟨h1, h2⟩ => by
    cases z with | inl u => exact Finset.disjoint_left.mp hd12L h1 h2 | inr v => exact Finset.disjoint_left.mp hd12R h1 h2
  have hdisj13 : ∀ z, ¬ (inC C1 z ∧ inC C3 z) := fun z ⟨h1, h2⟩ => by
    cases z with | inl u => exact Finset.disjoint_left.mp hd13L h1 h2 | inr v => exact Finset.disjoint_left.mp hd13R h1 h2
  have hdisj23 : ∀ z, ¬ (inC C2 z ∧ inC C3 z) := fun z ⟨h1, h2⟩ => by
    cases z with | inl u => exact Finset.disjoint_left.mp hd23L h1 h2 | inr v => exact Finset.disjoint_left.mp hd23R h1 h2
  have hfDC1 : ∀ v, ¬ inC C1 (f v) := fun v => by
    cases v with
    | inl u => obtain ⟨x0, hfx, hx0⟩ := hfLs u; rw [hfx]; exact fun h => hx0 (mem_union_left _ (mem_union_left _ h))
    | inr u => obtain ⟨y0, hfy, hy0⟩ := hfRs u; rw [hfy]; exact fun h => hy0 (mem_union_left _ (mem_union_left _ h))
  have hfDC2 : ∀ v, ¬ inC C2 (f v) := fun v => by
    cases v with
    | inl u => obtain ⟨x0, hfx, hx0⟩ := hfLs u; rw [hfx]; exact fun h => hx0 (mem_union_left _ (mem_union_right _ h))
    | inr u => obtain ⟨y0, hfy, hy0⟩ := hfRs u; rw [hfy]; exact fun h => hy0 (mem_union_left _ (mem_union_right _ h))
  have hfDC3 : ∀ v, ¬ inC C3 (f v) := fun v => by
    cases v with
    | inl u => obtain ⟨x0, hfx, hx0⟩ := hfLs u; rw [hfx]; exact fun h => hx0 (mem_union_right _ h)
    | inr u => obtain ⟨y0, hfy, hy0⟩ := hfRs u; rw [hfy]; exact fun h => hy0 (mem_union_right _ h)
  have hnm1 : ∀ v, ∀ k' : ℕ, m ≤ k' → k' < m + d1 → ¬ (cG (2 * k') ⊑ B.induce {q | inC C1 q ∨ q = v}) :=
    fun v k' hk1 hk2 h => hB_noMid k' hk1 hk2 (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩)
  have hnm2 : ∀ v, ¬ inC C1 v → ∀ k' : ℕ, m ≤ k' → k' < m + d2 → ¬ (cG (2 * k') ⊑ B.induce {q | inC C2 q ∨ q = v}) := by
    intro v hv1 k' hk1 hk2 h
    refine hNM2 k' hk1 hk2 (h.trans ⟨⟨⟨fun ⟨q, hq⟩ => ⟨q, ?_⟩, fun h1 => h1⟩, fun _ _ h1 => Subtype.ext (by have := congrArg Subtype.val h1; exact this)⟩⟩)
    rcases hq with hq2 | rfl; exact fun hq1 => hdisj12 q ⟨hq1, hq2⟩; exact hv1
  have hnm3 : ∀ v, ¬ inC C1 v → ¬ inC C2 v → ∀ k' : ℕ, m ≤ k' → k' < m + d3 →
      ¬ (cG (2 * k') ⊑ B.induce {q | inC C3 q ∨ q = v}) := by
    intro v hv1 hv2 k' hk1 hk2 h
    refine hNM3 k' hk1 hk2 (h.trans ⟨⟨⟨fun ⟨q, hq⟩ => ⟨q, ?_⟩, fun h1 => h1⟩, fun _ _ h1 => Subtype.ext (by have := congrArg Subtype.val h1; exact this)⟩⟩)
    rcases hq with hq3 | rfl
    · exact ⟨fun hq1 => hdisj13 q ⟨hq1, hq3⟩, fun hq2 => hdisj23 q ⟨hq2, hq3⟩⟩
    · exact ⟨hv1, hv2⟩
  -- Define S1_out, S2_out, S3_out
  let S1_out : Finset (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)) := univ.filter fun z => ¬ inC C1 z
  let S2_out : Finset (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)) :=
    if d1 = d2 then univ.filter fun z => ¬ inC C2 z
    else univ.filter fun z => ¬ inC C1 z ∧ ¬ inC C2 z
  let S3_out : Finset (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)) :=
    if d1 = d3 then univ.filter fun z => ¬ inC C3 z
    else if d2 = d3 then univ.filter fun z => ¬ inC C1 z ∧ ¬ inC C3 z
    else univ.filter fun z => ¬ inC C1 z ∧ ¬ inC C2 z ∧ ¬ inC C3 z
  have hv0 : ¬ inC C1 (f (inl ⟨0, by omega⟩)) ∧ ¬ inC C2 (f (inl ⟨0, by omega⟩)) ∧ ¬ inC C3 (f (inl ⟨0, by omega⟩)) :=
    ⟨hfDC1 _, hfDC2 _, hfDC3 _⟩
  have hS1_ne : S1_out.Nonempty := ⟨f (inl ⟨0, by omega⟩), mem_filter.mpr ⟨mem_univ _, hv0.1⟩⟩
  have hS2_ne : S2_out.Nonempty := by
    dsimp only [S2_out]; split_ifs
    · exact ⟨f (inl ⟨0, by omega⟩), mem_filter.mpr ⟨mem_univ _, hv0.2.1⟩⟩
    · exact ⟨f (inl ⟨0, by omega⟩), mem_filter.mpr ⟨mem_univ _, hv0.1, hv0.2.1⟩⟩
  have hS3_ne : S3_out.Nonempty := by
    dsimp only [S3_out]; split_ifs
    · exact ⟨f (inl ⟨0, by omega⟩), mem_filter.mpr ⟨mem_univ _, hv0.2.2⟩⟩
    · exact ⟨f (inl ⟨0, by omega⟩), mem_filter.mpr ⟨mem_univ _, hv0.1, hv0.2.2⟩⟩
    · exact ⟨f (inl ⟨0, by omega⟩), mem_filter.mpr ⟨mem_univ _, hv0⟩⟩
  obtain ⟨v1star, hv1m, hv1max⟩ := exists_max_image S1_out (fun z => (attS C1 z).card) hS1_ne
  obtain ⟨v2star, hv2m, hv2max⟩ := exists_max_image S2_out (fun z => (attS C2 z).card) hS2_ne
  obtain ⟨v3star, hv3m, hv3max⟩ := exists_max_image S3_out (fun z => (attS C3 z).card) hS3_ne
  let W1 := (attS C1 v1star).card
  let W2 := (attS C2 v2star).card
  let W3 := (attS C3 v3star).card
  have hv2_notC2 : ¬ inC C2 v2star := by
    dsimp only [S2_out] at hv2m; split_ifs at hv2m
    · exact (mem_filter.mp hv2m).2
    · exact (mem_filter.mp hv2m).2.2
  have hv3_notC3 : ¬ inC C3 v3star := by
    dsimp only [S3_out] at hv3m; split_ifs at hv3m
    · exact (mem_filter.mp hv3m).2
    · exact (mem_filter.mp hv3m).2.2
    · exact (mem_filter.mp hv3m).2.2.2
  have hv2_nm2 : ∀ k' : ℕ, m ≤ k' → k' < m + d2 → ¬ (cG (2 * k') ⊑ B.induce {q | inC C2 q ∨ q = v2star}) := by
    intro k' hk1 hk2 h
    by_cases heq : d1 = d2
    · exact hB_noMid k' hk1 (by omega) (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩)
    · dsimp only [S2_out] at hv2m; rw [if_neg heq] at hv2m
      exact hnm2 v2star (mem_filter.mp hv2m).2.1 k' hk1 hk2 h
  have hv3_nm3 : ∀ k' : ℕ, m ≤ k' → k' < m + d3 → ¬ (cG (2 * k') ⊑ B.induce {q | inC C3 q ∨ q = v3star}) := by
    intro k' hk1 hk2 h
    by_cases heq13 : d1 = d3
    · exact hB_noMid k' hk1 (by omega) (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩)
    · by_cases heq23 : d2 = d3
      · dsimp only [S3_out] at hv3m; rw [if_neg heq13, if_pos heq23] at hv3m
        have hcopy : B.induce {q | inC C3 q ∨ q = v3star} ⊑ B.induce {q | ¬ inC C1 q} := by
          refine ⟨⟨⟨fun ⟨q, hq⟩ => ⟨q, ?_⟩, fun h1 => h1⟩, fun _ _ h1 => Subtype.ext (by have := congrArg Subtype.val h1; exact this)⟩⟩
          rcases hq with hq3 | rfl; exact fun hq1 => hdisj13 q ⟨hq1, hq3⟩; exact (mem_filter.mp hv3m).2.1
        exact hNM2 k' hk1 (by omega) (h.trans hcopy)
      · dsimp only [S3_out] at hv3m; rw [if_neg heq13, if_neg heq23] at hv3m
        exact hnm3 v3star (mem_filter.mp hv3m).2.1 (mem_filter.mp hv3m).2.2.1 k' hk1 hk2 h
  have hW1_le_dC : W1 ≤ dCSharp m d1 := attS_card_le_dCSharp (by omega) hd1_lo hCC C1 v1star (mem_filter.mp hv1m).2 (hnm1 v1star)
  have hW2_le_dC : W2 ≤ dCSharp m d2 := attS_card_le_dCSharp (by omega) (by omega) hCC C2 v2star hv2_notC2 hv2_nm2
  have hW3_le_dC : W3 ≤ dCSharp m d3 := attS_card_le_dCSharp (by omega) (by omega) hCC C3 v3star hv3_notC3 hv3_nm3
  have heC1_le : (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      p.1 ∈ C1.lSet ∧ p.2 ∈ C1.rSet ∧ B.Adj (inl p.1) (inr p.2)).card ≤ eCB m d1 W1 :=
    eC_le_validEC_of_v (by omega) hd1_lo (by omega) hVEC hBp C1 v1star (mem_filter.mp hv1m).2 (hnm1 v1star)
  have heC2_le : (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      p.1 ∈ C2.lSet ∧ p.2 ∈ C2.rSet ∧ B.Adj (inl p.1) (inr p.2)).card ≤ eCB m d2 W2 :=
    eC_le_validEC_of_v (by omega) (by omega) (by omega) hVEC hBp C2 v2star hv2_notC2 hv2_nm2
  have heC3_le : (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      p.1 ∈ C3.lSet ∧ p.2 ∈ C3.rSet ∧ B.Adj (inl p.1) (inr p.2)).card ≤ eCB m d3 W3 :=
    eC_le_validEC_of_v (by omega) (by omega) (by omega) hVEC hBp C3 v3star hv3_notC3 hv3_nm3
  have hmax_eq : ∀ (S : Finset (Fin (4 * m - 1) ⊕ Fin (4 * m - 2))) (g : Fin (4 * m - 1) ⊕ Fin (4 * m - 2) → ℕ)
      (v : Fin (4 * m - 1) ⊕ Fin (4 * m - 2)), v ∈ S → (∀ z ∈ S, g z ≤ g v) →
      (S.image g).max.getD 0 = g v := by
    intro S g v hv hmax
    have hm_eq : (S.image g).max = some (g v) := by
      apply le_antisymm
      · exact Finset.max_le fun a ha => by obtain ⟨z, hz, rfl⟩ := mem_image.mp ha; exact WithBot.coe_le_coe.mpr (hmax z hz)
      · exact Finset.le_max (mem_image_of_mem _ hv)
    rw [hm_eq]; rfl
  have hW1_le_W2' : d1 = d2 → W1 ≤ W2 := by
    intro heq
    have h1 := hOrd12 heq
    have hm1 := hmax_eq S1_out (fun z => (attS C1 z).card) v1star hv1m hv1max
    have hS2eq : S2_out = univ.filter fun z => ¬ inC C2 z := if_pos heq
    have hm2 := hmax_eq S2_out (fun z => (attS C2 z).card) v2star hv2m hv2max
    rw [hS2eq] at hm2
    dsimp only [S1_out, W1, W2] at hm1 hm2 ⊢; omega
  have hW2_le_W3' : d2 = d3 → W2 ≤ W3 := by
    intro heq
    have h1 := hOrd23 heq
    have hm2 := hmax_eq S2_out (fun z => (attS C2 z).card) v2star hv2m hv2max
    have hS3eq : S3_out = if d1 = d3 then univ.filter fun z => ¬ inC C3 z else univ.filter fun z => ¬ inC C1 z ∧ ¬ inC C3 z := by
      dsimp only [S3_out]
      by_cases h13 : d1 = d3
      · rw [if_pos h13, if_pos h13]
      · rw [if_neg h13, if_pos heq, if_neg h13]
    have hm3 := hmax_eq S3_out (fun z => (attS C3 z).card) v3star hv3m hv3max
    rw [hS3eq] at hm3
    dsimp only [S2_out, W2, W3] at hm2 hm3 ⊢; omega
  -- Pairwise cross edges e12, e13, e23
  have hW1_all : ∀ z, ¬ inC C1 z → (attS C1 z).card ≤ W1 := fun z hz => hv1max z (mem_filter.mpr ⟨mem_univ _, hz⟩)
  have hW2_out1 : ∀ z, ¬ inC C1 z → ¬ inC C2 z → (attS C2 z).card ≤ W2 := fun z hz1 hz2 => by
    apply hv2max z; dsimp only [S2_out]; split_ifs
    · exact mem_filter.mpr ⟨mem_univ _, hz2⟩
    · exact mem_filter.mpr ⟨mem_univ _, hz1, hz2⟩
  have he12_le : (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      ((p.1 ∈ C1.lSet ∧ p.2 ∈ C2.rSet) ∨ (p.1 ∈ C2.lSet ∧ p.2 ∈ C1.rSet)) ∧
        B.Adj (inl p.1) (inr p.2)).card ≤ e12EdgeBound e12B m d1 d2 W1 W2 := by
    by_cases heq : d1 = d2
    · exact e12_le_edgeBound hm hd1_lo hd12 (by omega) hFE hCC hVE12 hBp C1 C2 hd12L hd12R
        (fun k hk1 hk2 h => hB_noMid k hk1 hk2 (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩))
        W1 W2 (fun v hv2 => hW1_all v (fun hv1 => hdisj12 v ⟨hv1, hv2⟩))
        (fun v hv1 => hv2max v (by dsimp only [S2_out]; rw [if_pos heq]; exact mem_filter.mpr ⟨mem_univ _, fun hv2 => hdisj12 v ⟨hv1, hv2⟩⟩))
    · have h1 := e12_le_edgeBound hm hd1_lo hd12 (by omega) hFE hCC hVE12 hBp C1 C2 hd12L hd12R
        (fun k hk1 hk2 h => hB_noMid k hk1 hk2 (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩))
        W1 (m + d2) (fun v hv2 => hW1_all v (fun hv1 => hdisj12 v ⟨hv1, hv2⟩))
        (fun v _ => le_trans (card_le_univ _) (by rw [ZMod.card]))
      unfold e12EdgeBound at h1 ⊢; dsimp only at h1 ⊢; rw [if_neg heq] at h1 ⊢; exact h1
  have he13_le : (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      ((p.1 ∈ C1.lSet ∧ p.2 ∈ C3.rSet) ∨ (p.1 ∈ C3.lSet ∧ p.2 ∈ C1.rSet)) ∧
        B.Adj (inl p.1) (inr p.2)).card ≤ e12EdgeBound e12B m d1 d3 W1 W3 := by
    by_cases heq : d1 = d3
    · exact e12_le_edgeBound hm hd1_lo (by omega) (by omega) hFE hCC hVE12 hBp C1 C3 hd13L hd13R
        (fun k hk1 hk2 h => hB_noMid k hk1 hk2 (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩))
        W1 W3 (fun v hv3 => hW1_all v (fun hv1 => hdisj13 v ⟨hv1, hv3⟩))
        (fun v hv1 => hv3max v (by dsimp only [S3_out]; rw [if_pos heq]; exact mem_filter.mpr ⟨mem_univ _, fun hv3 => hdisj13 v ⟨hv1, hv3⟩⟩))
    · have h1 := e12_le_edgeBound hm hd1_lo (by omega) (by omega) hFE hCC hVE12 hBp C1 C3 hd13L hd13R
        (fun k hk1 hk2 h => hB_noMid k hk1 hk2 (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩))
        W1 (m + d3) (fun v hv3 => hW1_all v (fun hv1 => hdisj13 v ⟨hv1, hv3⟩))
        (fun v _ => le_trans (card_le_univ _) (by rw [ZMod.card]))
      unfold e12EdgeBound at h1 ⊢; dsimp only at h1 ⊢; rw [if_neg heq] at h1 ⊢; exact h1
  have he23_le : (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
      ((p.1 ∈ C2.lSet ∧ p.2 ∈ C3.rSet) ∨ (p.1 ∈ C3.lSet ∧ p.2 ∈ C2.rSet)) ∧
        B.Adj (inl p.1) (inr p.2)).card ≤ e12EdgeBound e12B m d2 d3 W2 W3 := by
    have hnoMid23 : ∀ k : ℕ, m ≤ k → k < m + d2 → ¬ (cG (2 * k) ⊑ B.induce {z | inC C2 z ∨ inC C3 z}) := by
      intro k hk1 hk2 h
      refine hNM2 k hk1 hk2 (h.trans ⟨⟨⟨fun ⟨q, hq⟩ => ⟨q, ?_⟩, fun h1 => h1⟩, fun _ _ h1 => Subtype.ext (by have := congrArg Subtype.val h1; exact this)⟩⟩)
      rcases hq with hq2 | hq3
      · exact fun hq1 => hdisj12 q ⟨hq1, hq2⟩
      · exact fun hq1 => hdisj13 q ⟨hq1, hq3⟩
    by_cases heq : d2 = d3
    · exact e12_le_edgeBound hm (by omega) hd23 (by omega) hFE hCC hVE12 hBp C2 C3 hd23L hd23R hnoMid23
        W2 W3 (fun v hv3 => hW2_out1 v (fun hv1 => hdisj13 v ⟨hv1, hv3⟩) (fun hv2 => hdisj23 v ⟨hv2, hv3⟩))
        (fun v hv2 => hv3max v (by
          dsimp only [S3_out]
          by_cases h13 : d1 = d3
          · rw [if_pos h13]; exact mem_filter.mpr ⟨mem_univ _, fun hv3 => hdisj23 v ⟨hv2, hv3⟩⟩
          · rw [if_neg h13, if_pos heq]; exact mem_filter.mpr ⟨mem_univ _, fun hv1 => hdisj12 v ⟨hv1, hv2⟩, fun hv3 => hdisj23 v ⟨hv2, hv3⟩⟩))
    · have h1 := e12_le_edgeBound hm (by omega) hd23 (by omega) hFE hCC hVE12 hBp C2 C3 hd23L hd23R hnoMid23
        W2 (m + d3) (fun v hv3 => hW2_out1 v (fun hv1 => hdisj13 v ⟨hv1, hv3⟩) (fun hv2 => hdisj23 v ⟨hv2, hv3⟩))
        (fun v _ => le_trans (card_le_univ _) (by rw [ZMod.card]))
      unfold e12EdgeBound at h1 ⊢; dsimp only at h1 ⊢; rw [if_neg heq] at h1 ⊢; exact h1
  let w1 : Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3) → ℕ := fun v => (attS C1 (f v)).card
  let w2 : Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3) → ℕ := fun v => (attS C2 (f v)).card
  let w3 : Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3) → ℕ := fun v => (attS C3 (f v)).card
  have hw_le : ∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2 ∧ w3 v ≤ W3 := fun v =>
    ⟨hW1_all (f v) (hfDC1 v), hW2_out1 (f v) (hfDC1 v) (hfDC2 v), by
      apply hv3max (f v); dsimp only [S3_out]; split_ifs
      · exact mem_filter.mpr ⟨mem_univ _, hfDC3 v⟩
      · exact mem_filter.mpr ⟨mem_univ _, hfDC1 v, hfDC3 v⟩
      · exact mem_filter.mpr ⟨mem_univ _, hfDC1 v, hfDC2 v, hfDC3 v⟩⟩
  have hcr1_eq : ∑ v : Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3), w1 v =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C1.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet ∪ C3.rSet) ∨ (p.1 ∉ C1.lSet ∪ C2.lSet ∪ C3.lSet ∧ p.2 ∈ C1.rSet)) ∧
          B.Adj (inl p.1) (inr p.2)).card := by
    have h1 := sa_cr C1 f (C1.lSet ∪ C2.lSet ∪ C3.lSet)ᶜ (C1.rSet ∪ C2.rSet ∪ C3.rSet)ᶜ
      (Finset.disjoint_left.mpr fun a ha hb => (mem_compl.mp ha) (mem_union_left _ (mem_union_left _ hb)))
      (Finset.disjoint_left.mpr fun a ha hb => (mem_compl.mp ha) (mem_union_left _ (mem_union_left _ hb)))
      (fun u => by obtain ⟨x0, hfx, hx0⟩ := hfLs u; exact ⟨x0, hfx, mem_compl.mpr hx0⟩)
      (fun v => by obtain ⟨y0, hfy, hy0⟩ := hfRs v; exact ⟨y0, hfy, mem_compl.mpr hy0⟩)
      (fun x0 hx0 => hfLj x0 (mem_compl.mp hx0))
      (fun y0 hy0 => hfRj y0 (mem_compl.mp hy0))
    rw [h1]; congr 1; ext p; simp [mem_compl]
  have hcr2_eq : ∑ v : Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3), w2 v =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C2.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet ∪ C3.rSet) ∨ (p.1 ∉ C1.lSet ∪ C2.lSet ∪ C3.lSet ∧ p.2 ∈ C2.rSet)) ∧
          B.Adj (inl p.1) (inr p.2)).card := by
    have h1 := sa_cr C2 f (C1.lSet ∪ C2.lSet ∪ C3.lSet)ᶜ (C1.rSet ∪ C2.rSet ∪ C3.rSet)ᶜ
      (Finset.disjoint_left.mpr fun a ha hb => (mem_compl.mp ha) (mem_union_left _ (mem_union_right _ hb)))
      (Finset.disjoint_left.mpr fun a ha hb => (mem_compl.mp ha) (mem_union_left _ (mem_union_right _ hb)))
      (fun u => by obtain ⟨x0, hfx, hx0⟩ := hfLs u; exact ⟨x0, hfx, mem_compl.mpr hx0⟩)
      (fun v => by obtain ⟨y0, hfy, hy0⟩ := hfRs v; exact ⟨y0, hfy, mem_compl.mpr hy0⟩)
      (fun x0 hx0 => hfLj x0 (mem_compl.mp hx0))
      (fun y0 hy0 => hfRj y0 (mem_compl.mp hy0))
    rw [h1]; congr 1; ext p; simp [mem_compl]
  have hcr3_eq : ∑ v : Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3), w3 v =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        ((p.1 ∈ C3.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet ∪ C3.rSet) ∨ (p.1 ∉ C1.lSet ∪ C2.lSet ∪ C3.lSet ∧ p.2 ∈ C3.rSet)) ∧
          B.Adj (inl p.1) (inr p.2)).card := by
    have h1 := sa_cr C3 f (C1.lSet ∪ C2.lSet ∪ C3.lSet)ᶜ (C1.rSet ∪ C2.rSet ∪ C3.rSet)ᶜ
      (Finset.disjoint_left.mpr fun a ha hb => (mem_compl.mp ha) (mem_union_right _ hb))
      (Finset.disjoint_left.mpr fun a ha hb => (mem_compl.mp ha) (mem_union_right _ hb))
      (fun u => by obtain ⟨x0, hfx, hx0⟩ := hfLs u; exact ⟨x0, hfx, mem_compl.mpr hx0⟩)
      (fun v => by obtain ⟨y0, hfy, hy0⟩ := hfRs v; exact ⟨y0, hfy, mem_compl.mpr hy0⟩)
      (fun x0 hx0 => hfLj x0 (mem_compl.mp hx0))
      (fun y0 hy0 => hfRj y0 (mem_compl.mp hy0))
    rw [h1]; congr 1; ext p; simp [mem_compl]
  have hdecomp := ed_r3 B C1.lSet C2.lSet C3.lSet C1.rSet C2.rSet C3.rSet
    hd12L hd13L hd23L hd12R hd13R hd23R
  have hEdgeIneq : (4 * m - 1) * (4 * m - 2) ≤ 3 * (eCB m d1 W1 + eCB m d2 W2 + eCB m d3 W3 +
      e12EdgeBound e12B m d1 d2 W1 W2 + e12EdgeBound e12B m d1 d3 W1 W3 + e12EdgeBound e12B m d2 d3 W2 W3 +
      (univ.filter fun p : Fin (m - 1 - d1 - d2 - d3) × Fin (m - 2 - d1 - d2 - d3) =>
        R.Adj (inl p.1) (inr p.2)).card + ∑ v, (w1 v + w2 v + w3 v)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcr1_eq, hcr2_eq, hcr3_eq, hR_card]
    omega
  refine ⟨d1, d2, d3, hd1_lo, hd1_hi, hd12, hd23, hd_hi, W1, W2, W3,
    hW1_le_dC, hW2_le_dC, hW3_le_dC, hW1_le_W2', hW2_le_W3',
    R, w1, w2, w3, hRb, hRf, hw_le, hEdgeIneq, ?_, ?_⟩
  · intro u v _ k ℓ hk hpaths
    have hpaths' : ∀ j : ℕ, j < k → ∃ P : R.Walk u v, P.IsPath ∧ P.length = ℓ + 2 * j ∧
        2 ≤ P.length ∧ P.length ≤ (if u.isLeft = v.isLeft then 2 * m - 2 else 2 * m - 3) := by
      intro j hj; obtain ⟨P, h1, h2, h3, h4⟩ := hpaths j hj
      exact ⟨P, h1, h2, h3, by split_ifs at h4 ⊢ <;> omega⟩
    have hwin1 := forb_pf hm hd1_lo hk hBp hN2m C1 f hfS (fun a1 a2 h => (hfAdj a1 a2).mp h) hfDC1 hpaths'
    have hwin2 := forb_pf hm (by omega) hk hBp hN2m C2 f hfS (fun a1 a2 h => (hfAdj a1 a2).mp h) hfDC2 hpaths'
    have hwin3 := forb_pf hm (by omega) hk hBp hN2m C3 f hfS (fun a1 a2 h => (hfAdj a1 a2).mp h) hfDC3 hpaths'
    exact ⟨tradeT_bound hm hd1_lo hk hKn hFE hCC hTZ (attS C1 (f u)) (attS C1 (f v))
        (attS_zmod_forb (by omega) hd1_lo C1 (f u) (hfDC1 u) (hnm1 (f u)))
        (attS_zmod_forb (by omega) hd1_lo C1 (f v) (hfDC1 v) (hnm1 (f v))) hwin1,
      tradeT_bound hm (by omega) hk hKn hFE hCC hTZ (attS C2 (f u)) (attS C2 (f v))
        (attS_zmod_forb (by omega) (by omega) C2 (f u) (hfDC2 u) (hnm2 (f u) (hfDC1 u)))
        (attS_zmod_forb (by omega) (by omega) C2 (f v) (hfDC2 v) (hnm2 (f v) (hfDC1 v))) hwin2,
      tradeT_bound hm (by omega) hk hKn hFE hCC hTZ (attS C3 (f u)) (attS C3 (f v))
        (attS_zmod_forb (by omega) (by omega) C3 (f u) (hfDC3 u) (hnm3 (f u) (hfDC1 u) (hfDC2 u)))
        (attS_zmod_forb (by omega) (by omega) C3 (f v) (hfDC3 v) (hnm3 (f v) (hfDC1 v) (hfDC2 v))) hwin3⟩
  · intro u v huv hsame
    have hsame_f : ((f u).isLeft ∧ (f v).isLeft) ∨ ((f u).isRight ∧ (f v).isRight) := by
      have hlu := hfS u; have hlv := hfS v
      cases hfu : f u <;> cases hfv : f v
      · exact Or.inl ⟨rfl, rfl⟩
      · rw [hfu] at hlu; rw [hfv] at hlv; cases hu' : u <;> cases hv' : v <;> simp [hu', hv'] at hsame hlu hlv
      · rw [hfu] at hlu; rw [hfv] at hlv; cases hu' : u <;> cases hv' : v <;> simp [hu', hv'] at hsame hlu hlv
      · exact Or.inr ⟨rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · exact kappaWin_conflict hm hd1_lo (by omega) hTZ hN2m C1 C2 hdisj12
        (fun h => huv (f.injective h)) hsame_f (hfDC1 u) (hfDC2 u) (hfDC1 v) (hfDC2 v)
        (fun z _ => hnm1 z)
        (fun z hz => by rcases hz with rfl | rfl; exact hnm2 (f u) (hfDC1 u); exact hnm2 (f v) (hfDC1 v))
    · exact kappaWin_conflict hm hd1_lo (by omega) hTZ hN2m C1 C3 hdisj13
        (fun h => huv (f.injective h)) hsame_f (hfDC1 u) (hfDC3 u) (hfDC1 v) (hfDC3 v)
        (fun z _ => hnm1 z)
        (fun z hz => by rcases hz with rfl | rfl; exact hnm3 (f u) (hfDC1 u) (hfDC2 u); exact hnm3 (f v) (hfDC1 v) (hfDC2 v))
    · exact kappaWin_conflict hm (by omega) (by omega) hTZ hN2m C2 C3 hdisj23
        (fun h => huv (f.injective h)) hsame_f (hfDC2 u) (hfDC3 u) (hfDC2 v) (hfDC3 v)
        (fun z hz => by rcases hz with rfl | rfl; exact hnm2 (f u) (hfDC1 u); exact hnm2 (f v) (hfDC1 v))
        (fun z hz => by rcases hz with rfl | rfl; exact hnm3 (f u) (hfDC1 u) (hfDC2 u); exact hnm3 (f v) (hfDC1 v) (hfDC2 v))

lemma build_R2 {m d1 d2 : ℕ} {eCB e12B : ℕ → ℕ → ℕ → ℕ}
    (hm : 10 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_hi : d1 ≤ 7) (hd12 : d1 ≤ d2) (hd_hi : d1 + d2 ≤ 2 * m - 2)
    (hKn : KneserBounds) (hFE : FiniteEngines)
    (hCC : CrossAndChordEngines) (hTZ : TradeoffAndZipperEngines)
    (hVEC : ValidECBound eCB m) (hVE12 : ValidE12Bound e12B m)
    {B : SG (Fin (4 * m - 1) ⊕ Fin (4 * m - 2))}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (hB_noMid : ∀ k : ℕ, m ≤ k → k < m + d1 → ¬ (cG (2 * k) ⊑ B))
    (hge : (4 * m - 1) * (4 * m - 2) ≤
      3 * (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => B.Adj (inl p.1) (inr p.2)).card)
    (C1 : CObj B m d1) (C2 : CObj B m d2)
    (hd12L : Disjoint C1.lSet C2.lSet) (hd12R : Disjoint C1.rSet C2.rSet)
    (hNM2 : ∀ k : ℕ, m ≤ k → k < m + d2 → ¬ (cG (2 * k) ⊑ B.induce {z | ¬ inC C1 z}))
    {R : SG (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2))}
    (f : (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)))
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, m ≤ k → ¬ (cG (2 * k) ⊑ R))
    (hfS : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v ↔ B.Adj (f u) (f v))
    (hfLs : ∀ x : Fin (2 * m - 1 - d1 - d2), ∃ x0 : Fin (4 * m - 1), f (inl x) = inl x0 ∧ x0 ∉ C1.lSet ∪ C2.lSet)
    (hfRs : ∀ y : Fin (2 * m - 2 - d1 - d2), ∃ y0 : Fin (4 * m - 2), f (inr y) = inr y0 ∧ y0 ∉ C1.rSet ∪ C2.rSet)
    (hfLj : ∀ x0 : Fin (4 * m - 1), x0 ∉ C1.lSet ∪ C2.lSet → ∃ x : Fin (2 * m - 1 - d1 - d2), f (inl x) = inl x0)
    (hfRj : ∀ y0 : Fin (4 * m - 2), y0 ∉ C1.rSet ∪ C2.rSet → ∃ y : Fin (2 * m - 2 - d1 - d2), f (inr y) = inr y0)
    (hR_card : (univ.filter fun p : Fin (2 * m - 1 - d1 - d2) × Fin (2 * m - 2 - d1 - d2) =>
        R.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        p.1 ∉ C1.lSet ∪ C2.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet ∧ B.Adj (inl p.1) (inr p.2)).card) :
    R2Data eCB e12B m := by
  letI : NeZero (m + d1) := ⟨by omega⟩
  letI : NeZero (m + d2) := ⟨by omega⟩
  by_cases heq : d1 = d2
  · subst heq
    by_cases hord : ((univ.filter fun z => ¬ inC C1 z).image (fun z => (attS C1 z).card)).max.getD 0 ≤
        ((univ.filter fun z => ¬ inC C2 z).image (fun z => (attS C2 z).card)).max.getD 0
    · exact build_R2_ordered hm hd1_lo hd1_hi (le_refl d1) hd_hi hKn hFE hCC hTZ hVEC hVE12
        hBp hN2m hB_noMid hge C1 C2 hd12L hd12R hNM2 (fun _ => hord)
        f hRb hRf hfS hfAdj hfLs hfRs hfLj hfRj hR_card
    · exact build_R2_ordered hm hd1_lo hd1_hi (le_refl d1) hd_hi hKn hFE hCC hTZ hVEC hVE12
        hBp hN2m hB_noMid hge C2 C1 hd12L.symm hd12R.symm
        (fun k hk1 hk2 h => hB_noMid k hk1 hk2 (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩))
        (fun _ => by omega)
        f hRb hRf hfS hfAdj
        (fun x => by rw [union_comm]; exact hfLs x)
        (fun y => by rw [union_comm]; exact hfRs y)
        (fun x0 hx0 => hfLj x0 (by rwa [union_comm]))
        (fun y0 hy0 => hfRj y0 (by rwa [union_comm]))
        (by rw [hR_card]; congr 1; ext p; simp only [mem_filter, mem_univ, true_and, mem_union]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨by tauto, by tauto, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨by tauto, by tauto, h3⟩⟩)
  · exact build_R2_ordered hm hd1_lo hd1_hi hd12 hd_hi hKn hFE hCC hTZ hVEC hVE12
      hBp hN2m hB_noMid hge C1 C2 hd12L hd12R hNM2 (fun h => absurd h heq)
      f hRb hRf hfS hfAdj hfLs hfRs hfLj hfRj hR_card

lemma build_R3 {m d1 d2 d3 : ℕ} {eCB e12B : ℕ → ℕ → ℕ → ℕ}
    (hm : 10 ≤ m) (hd1_lo : 1 ≤ d1) (hd1_hi : d1 ≤ 7) (hd12 : d1 ≤ d2) (hd23 : d2 ≤ d3)
    (hd_hi : d1 + d2 + d3 ≤ m - 2)
    (hKn : KneserBounds) (hFE : FiniteEngines)
    (hCC : CrossAndChordEngines) (hTZ : TradeoffAndZipperEngines)
    (hVEC : ValidECBound eCB m) (hVE12 : ValidE12Bound e12B m)
    {B : SG (Fin (4 * m - 1) ⊕ Fin (4 * m - 2))}
    (hBp : ∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hN2m : ¬ (cG (2 * m) ⊑ B))
    (hB_noMid : ∀ k : ℕ, m ≤ k → k < m + d1 → ¬ (cG (2 * k) ⊑ B))
    (hge : (4 * m - 1) * (4 * m - 2) ≤
      3 * (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) => B.Adj (inl p.1) (inr p.2)).card)
    (C1 : CObj B m d1) (C2 : CObj B m d2) (C3 : CObj B m d3)
    (hd12L : Disjoint C1.lSet C2.lSet) (hd13L : Disjoint C1.lSet C3.lSet) (hd23L : Disjoint C2.lSet C3.lSet)
    (hd12R : Disjoint C1.rSet C2.rSet) (hd13R : Disjoint C1.rSet C3.rSet) (hd23R : Disjoint C2.rSet C3.rSet)
    (hNM2 : ∀ k : ℕ, m ≤ k → k < m + d2 → ¬ (cG (2 * k) ⊑ B.induce {z | ¬ inC C1 z}))
    (hNM3 : ∀ k : ℕ, m ≤ k → k < m + d3 → ¬ (cG (2 * k) ⊑ B.induce {z | ¬ inC C1 z ∧ ¬ inC C2 z}))
    {R : SG (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3))}
    (f : (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)))
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, m ≤ k → ¬ (cG (2 * k) ⊑ R))
    (hfS : ∀ v, (f v).isLeft ↔ v.isLeft)
    (hfAdj : ∀ u v, R.Adj u v ↔ B.Adj (f u) (f v))
    (hfLs : ∀ x : Fin (m - 1 - d1 - d2 - d3), ∃ x0 : Fin (4 * m - 1), f (inl x) = inl x0 ∧ x0 ∉ C1.lSet ∪ C2.lSet ∪ C3.lSet)
    (hfRs : ∀ y : Fin (m - 2 - d1 - d2 - d3), ∃ y0 : Fin (4 * m - 2), f (inr y) = inr y0 ∧ y0 ∉ C1.rSet ∪ C2.rSet ∪ C3.rSet)
    (hfLj : ∀ x0 : Fin (4 * m - 1), x0 ∉ C1.lSet ∪ C2.lSet ∪ C3.lSet → ∃ x : Fin (m - 1 - d1 - d2 - d3), f (inl x) = inl x0)
    (hfRj : ∀ y0 : Fin (4 * m - 2), y0 ∉ C1.rSet ∪ C2.rSet ∪ C3.rSet → ∃ y : Fin (m - 2 - d1 - d2 - d3), f (inr y) = inr y0)
    (hR_card : (univ.filter fun p : Fin (m - 1 - d1 - d2 - d3) × Fin (m - 2 - d1 - d2 - d3) =>
        R.Adj (inl p.1) (inr p.2)).card =
      (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
        p.1 ∉ C1.lSet ∪ C2.lSet ∪ C3.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet ∪ C3.rSet ∧ B.Adj (inl p.1) (inr p.2)).card) :
    R3Data eCB e12B m := by
  letI : NeZero (m + d1) := ⟨by omega⟩
  letI : NeZero (m + d2) := ⟨by omega⟩
  letI : NeZero (m + d3) := ⟨by omega⟩
  -- Helper to permute unions cleanly
  have hun_swap12 : ∀ {α : Type} [DecidableEq α] (A B' C : Finset α), A ∪ B' ∪ C = B' ∪ A ∪ C := fun A B' C => by
    rw [union_comm A B']
  have hun_swap23 : ∀ {α : Type} [DecidableEq α] (A B' C : Finset α), A ∪ B' ∪ C = A ∪ C ∪ B' := fun A B' C => by
    rw [union_assoc, union_comm B' C, ← union_assoc]
  by_cases h12 : d1 = d2
  · subst h12
    by_cases h23 : d1 = d3
    · subst h23
      -- All 3 equal: sort (C1, C2, C3) by their global max score M(Ci)
      let M : CObj B m d1 → ℕ := fun C => ((univ.filter fun z => ¬ inC C z).image (fun z => (attS C z).card)).max.getD 0
      -- Helper for any permutation of 3 equal-length cycles
      have hrun : ∀ (A1 A2 A3 : CObj B m d1),
          Disjoint A1.lSet A2.lSet → Disjoint A1.lSet A3.lSet → Disjoint A2.lSet A3.lSet →
          Disjoint A1.rSet A2.rSet → Disjoint A1.rSet A3.rSet → Disjoint A2.rSet A3.rSet →
          A1.lSet ∪ A2.lSet ∪ A3.lSet = C1.lSet ∪ C2.lSet ∪ C3.lSet →
          A1.rSet ∪ A2.rSet ∪ A3.rSet = C1.rSet ∪ C2.rSet ∪ C3.rSet →
          M A1 ≤ M A2 → M A2 ≤ M A3 → R3Data eCB e12B m := by
        intro A1 A2 A3 d12L d13L d23L d12R d13R d23R hUL hUR hM12 hM23
        exact build_R3_ordered hm hd1_lo hd1_hi (le_refl d1) (le_refl d1) hd_hi
          hKn hFE hCC hTZ hVEC hVE12 hBp hN2m hB_noMid hge A1 A2 A3 d12L d13L d23L d12R d13R d23R
          (fun k hk1 hk2 h => hB_noMid k hk1 hk2 (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩))
          (fun k hk1 hk2 h => hB_noMid k hk1 hk2 (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩))
          (fun _ => hM12) (fun _ => by simpa [M] using hM23)
          f hRb hRf hfS hfAdj
          (fun x => by rw [hUL]; exact hfLs x)
          (fun y => by rw [hUR]; exact hfRs y)
          (fun x0 hx0 => hfLj x0 (by rwa [← hUL]))
          (fun y0 hy0 => hfRj y0 (by rwa [← hUR]))
          (by rw [hUL, hUR]; exact hR_card)
      by_cases h12' : M C1 ≤ M C2
      · by_cases h23' : M C2 ≤ M C3
        · exact hrun C1 C2 C3 hd12L hd13L hd23L hd12R hd13R hd23R rfl rfl h12' h23'
        · by_cases h13' : M C1 ≤ M C3
          · exact hrun C1 C3 C2 hd13L hd12L hd23L.symm hd13R hd12R hd23R.symm
              (by ext x; simp only [mem_union]; constructor <;> rintro ((h|h)|h) <;> simp [h])
              (by ext x; simp only [mem_union]; constructor <;> rintro ((h|h)|h) <;> simp [h])
              h13' (by omega)
          · exact hrun C3 C1 C2 hd13L.symm hd23L.symm hd12L hd13R.symm hd23R.symm hd12R
              (by ext x; simp only [mem_union]; constructor <;> rintro ((h|h)|h) <;> simp [h])
              (by ext x; simp only [mem_union]; constructor <;> rintro ((h|h)|h) <;> simp [h])
              (by omega) h12'
      · by_cases h13' : M C1 ≤ M C3
        · exact hrun C2 C1 C3 hd12L.symm hd23L hd13L hd12R.symm hd23R hd13R
            (by ext x; simp only [mem_union]; constructor <;> rintro ((h|h)|h) <;> simp [h])
            (by ext x; simp only [mem_union]; constructor <;> rintro ((h|h)|h) <;> simp [h])
            (by omega) h13'
        · by_cases h23' : M C2 ≤ M C3
          · exact hrun C2 C3 C1 hd23L hd12L.symm hd13L.symm hd23R hd12R.symm hd13R.symm
              (by ext x; simp only [mem_union]; constructor <;> rintro ((h|h)|h) <;> simp [h])
              (by ext x; simp only [mem_union]; constructor <;> rintro ((h|h)|h) <;> simp [h])
              h23' (by omega)
          · exact hrun C3 C2 C1 hd23L.symm hd13L.symm hd12L.symm hd23R.symm hd13R.symm hd12R.symm
              (by ext x; simp only [mem_union]; constructor <;> rintro ((h|h)|h) <;> simp [h])
              (by ext x; simp only [mem_union]; constructor <;> rintro ((h|h)|h) <;> simp [h])
              (by omega) (by omega)
    · -- d1 = d2 < d3: only possibly swap C1, C2
      by_cases hord : ((univ.filter fun z => ¬ inC C1 z).image (fun z => (attS C1 z).card)).max.getD 0 ≤
          ((univ.filter fun z => ¬ inC C2 z).image (fun z => (attS C2 z).card)).max.getD 0
      · exact build_R3_ordered hm hd1_lo hd1_hi (le_refl d1) hd23 hd_hi hKn hFE hCC hTZ hVEC hVE12
          hBp hN2m hB_noMid hge C1 C2 C3 hd12L hd13L hd23L hd12R hd13R hd23R hNM2 hNM3
          (fun _ => hord) (fun h => absurd h h23)
          f hRb hRf hfS hfAdj hfLs hfRs hfLj hfRj hR_card
      · have hUL : C2.lSet ∪ C1.lSet ∪ C3.lSet = C1.lSet ∪ C2.lSet ∪ C3.lSet := hun_swap12 _ _ _
        have hUR : C2.rSet ∪ C1.rSet ∪ C3.rSet = C1.rSet ∪ C2.rSet ∪ C3.rSet := hun_swap12 _ _ _
        exact build_R3_ordered hm hd1_lo hd1_hi (le_refl d1) hd23 hd_hi hKn hFE hCC hTZ hVEC hVE12
          hBp hN2m hB_noMid hge C2 C1 C3 hd12L.symm hd23L hd13L hd12R.symm hd23R hd13R
          (fun k hk1 hk2 h => hB_noMid k hk1 hk2 (h.trans ⟨⟨⟨Subtype.val, fun h1 => h1⟩, Subtype.val_injective⟩⟩))
          (fun k hk1 hk2 h => hNM3 k hk1 hk2 (h.trans ⟨⟨⟨fun ⟨z, hz⟩ => ⟨z, hz.2, hz.1⟩, fun h1 => h1⟩, fun _ _ h1 => Subtype.ext (by have := congrArg Subtype.val h1; exact this)⟩⟩))
          (fun _ => by omega) (fun h => absurd h h23)
          f hRb hRf hfS hfAdj
          (fun x => by rw [hUL]; exact hfLs x)
          (fun y => by rw [hUR]; exact hfRs y)
          (fun x0 hx0 => hfLj x0 (by rwa [← hUL]))
          (fun y0 hy0 => hfRj y0 (by rwa [← hUR]))
          (by rw [hUL, hUR]; exact hR_card)
  · -- d1 < d2: check if d2 = d3
    by_cases h23 : d2 = d3
    · subst h23
      by_cases hord : ((univ.filter fun z => ¬ inC C1 z ∧ ¬ inC C2 z).image (fun z => (attS C2 z).card)).max.getD 0 ≤
          ((univ.filter fun z => ¬ inC C1 z ∧ ¬ inC C3 z).image (fun z => (attS C3 z).card)).max.getD 0
      · exact build_R3_ordered hm hd1_lo hd1_hi hd12 (le_refl d2) hd_hi hKn hFE hCC hTZ hVEC hVE12
          hBp hN2m hB_noMid hge C1 C2 C3 hd12L hd13L hd23L hd12R hd13R hd23R hNM2 hNM3
          (fun h => absurd h h12) (fun _ => by simpa [if_neg h12] using hord)
          f hRb hRf hfS hfAdj hfLs hfRs hfLj hfRj hR_card
      · have hUL : C1.lSet ∪ C3.lSet ∪ C2.lSet = C1.lSet ∪ C2.lSet ∪ C3.lSet := hun_swap23 _ _ _
        have hUR : C1.rSet ∪ C3.rSet ∪ C2.rSet = C1.rSet ∪ C2.rSet ∪ C3.rSet := hun_swap23 _ _ _
        exact build_R3_ordered hm hd1_lo hd1_hi hd12 (le_refl d2) hd_hi hKn hFE hCC hTZ hVEC hVE12
          hBp hN2m hB_noMid hge C1 C3 C2 hd13L hd12L hd23L.symm hd13R hd12R hd23R.symm hNM2
          (fun k hk1 hk2 h => hNM2 k hk1 hk2 (h.trans ⟨⟨⟨fun ⟨z, hz⟩ => ⟨z, hz.1⟩, fun h1 => h1⟩, fun _ _ h1 => Subtype.ext (by have := congrArg Subtype.val h1; exact this)⟩⟩))
          (fun h => absurd h h12) (fun _ => by simp only [if_neg h12]; omega)
          f hRb hRf hfS hfAdj
          (fun x => by rw [hUL]; exact hfLs x)
          (fun y => by rw [hUR]; exact hfRs y)
          (fun x0 hx0 => hfLj x0 (by rwa [← hUL]))
          (fun y0 hy0 => hfRj y0 (by rwa [← hUR]))
          (by rw [hUL, hUR]; exact hR_card)
    · exact build_R3_ordered hm hd1_lo hd1_hi hd12 hd23 hd_hi hKn hFE hCC hTZ hVEC hVE12
        hBp hN2m hB_noMid hge C1 C2 C3 hd12L hd13L hd23L hd12R hd13R hd23R hNM2 hNM3
        (fun h => absurd h h12) (fun h => absurd h h23)
        f hRb hRf hfS hfAdj hfLs hfRs hfLj hfRj hR_card

theorem setup_engines :
    ∀ (m : ℕ) (eCB e12B : ℕ → ℕ → ℕ → ℕ), 10 ≤ m →
      CycleBounds → KneserBounds → FiniteEngines → CrossAndChordEngines → TradeoffAndZipperEngines →
      ValidECBound eCB m → ValidE12Bound e12B m →
      ∀ B : SimpleGraph (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)),
        (∀ u v, B.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
        ¬ (cycleGraph (2 * m) ⊑ B) →
        (∃ d : ℕ, 1 ≤ d ∧ d ≤ 7 ∧ cycleGraph (2 * (m + d)) ⊑ B) →
        (4 * m - 1) * (4 * m - 2) ≤ 3 * (Finset.univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
          B.Adj (Sum.inl p.1) (Sum.inr p.2)).card →
        R1Data eCB m ∨ R2Data eCB e12B m ∨ R3Data eCB e12B m := by
  intro m eCB e12B hm _hCB hKn hFE hCC hTZ hVEC hVE12 B hBp hN2m hB_hasMid hge
  have hex1 : ∃ k : ℕ, m ≤ k ∧ cycleGraph (2 * k) ⊑ B := by
    obtain ⟨d, hd1, _, hcyc⟩ := hB_hasMid; exact ⟨m + d, by omega, hcyc⟩
  obtain ⟨k1, hk1_spec, hk1_min⟩ : ∃ k1 : ℕ, (m ≤ k1 ∧ cycleGraph (2 * k1) ⊑ B) ∧
      (∀ k : ℕ, m ≤ k → k < k1 → ¬ (cycleGraph (2 * k) ⊑ B)) :=
    ⟨Nat.find hex1, Nat.find_spec hex1, fun k hkm hlt hck => Nat.find_min hex1 hlt ⟨hkm, hck⟩⟩
  have hk1_gt : m < k1 := by
    by_contra hle; have heq : k1 = m := by omega
    rw [heq] at hk1_spec; exact hN2m hk1_spec.2
  have hk1_le7 : k1 ≤ m + 7 := by
    obtain ⟨d, _, hd7, hcyc⟩ := hB_hasMid
    by_contra hgt; exact hk1_min (m + d) (by omega) (by omega) hcyc
  let d1 := k1 - m
  have hd1_lo : 1 ≤ d1 := by omega
  have hd1_hi : d1 ≤ 7 := by omega
  have hmd1 : m + d1 = k1 := by omega
  letI : NeZero (m + d1) := ⟨by omega⟩
  obtain ⟨x1, y1, hx1, hy1, hxy1, hyx1⟩ := unpC (by omega : 2 ≤ m + d1) B hBp (by rw [hmd1]; exact hk1_spec.2)
  let C1 : CObj B m d1 :=
    { x := x1, y := y1, hx := hx1, hy := hy1, hxy := hxy1,
      hyx := fun i => by
        have h := hyx1 i
        have heq : i + 1 = ⟨(i.val + 1) % (m + d1), Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; rw [fin_val_add_one (by omega : 2 ≤ m + d1)]
          have hi := i.isLt; split_ifs with hlt
          · exact (Nat.mod_eq_of_lt hlt).symm
          · change 0 = (i.val + 1) % (m + d1); rw [show i.val + 1 = m + d1 by omega, Nat.mod_self]
        rwa [heq] at h }
  obtain ⟨_, _, R1, f1, hR1_bip, hf1_side, hf1_adj, hf1L_sub, hf1R_sub, hf1L_surj, hf1R_surj, hR1_card⟩ :=
    extC B hBp C1.lSet C1.rSet C1.lSet_card C1.rSet_card
  have heq_a1 : 4 * m - 1 - (m + d1) = 3 * m - 1 - d1 := by omega
  have heq_b1 : 4 * m - 2 - (m + d1) = 3 * m - 2 - d1 := by omega
  by_cases hex2 : ∃ k : ℕ, m ≤ k ∧ cycleGraph (2 * k) ⊑ R1
  · right
    obtain ⟨k2, hk2_spec, hk2_min⟩ : ∃ k2 : ℕ, (m ≤ k2 ∧ cycleGraph (2 * k2) ⊑ R1) ∧
        (∀ k : ℕ, m ≤ k → k < k2 → ¬ (cycleGraph (2 * k) ⊑ R1)) :=
      ⟨Nat.find hex2, Nat.find_spec hex2, fun k hkm hlt hck => Nat.find_min hex2 hlt ⟨hkm, hck⟩⟩
    have hR1_copy : R1 ⊑ B := ⟨⟨⟨f1, fun h => (hf1_adj _ _).mp h⟩, f1.injective⟩⟩
    have hk2_ge1 : k1 ≤ k2 := by
      by_contra hlt; exact hk1_min k2 hk2_spec.1 (by omega) (hk2_spec.2.trans hR1_copy)
    let d2 := k2 - m
    have hd12 : d1 ≤ d2 := by omega
    have hmd2 : m + d2 = k2 := by omega
    letI : NeZero (m + d2) := ⟨by omega⟩
    obtain ⟨x2, y2, hx2, hy2, hxy2, hyx2⟩ := unpC (by omega : 2 ≤ m + d2) R1 hR1_bip (by rw [hmd2]; exact hk2_spec.2)
    let C2_R1 : CObj R1 m d2 :=
      { x := x2, y := y2, hx := hx2, hy := hy2, hxy := hxy2,
        hyx := fun i => by
          have h := hyx2 i
          have heq : i + 1 = ⟨(i.val + 1) % (m + d2), Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; rw [fin_val_add_one (by omega : 2 ≤ m + d2)]
            have hi := i.isLt; split_ifs with hlt
            · exact (Nat.mod_eq_of_lt hlt).symm
            · change 0 = (i.val + 1) % (m + d2); rw [show i.val + 1 = m + d2 by omega, Nat.mod_self]
          rwa [heq] at h }
    let C2 : CObj B m d2 := liftC f1 (fun u v h => (hf1_adj u v).mp h)
      (fun x => by obtain ⟨x0, hx0, _⟩ := hf1L_sub x; exact ⟨x0, hx0⟩)
      (fun y => by obtain ⟨y0, hy0, _⟩ := hf1R_sub y; exact ⟨y0, hy0⟩) C2_R1
    have hd12L : Disjoint C1.lSet C2.lSet := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx2
      obtain ⟨x0, hfx, hx0⟩ := hf1L_sub (C2_R1.x i)
      have hspec := choose_spec (show ∃ x0, f1 (inl (C2_R1.x i)) = inl x0 from ⟨x0, hfx⟩)
      have heq : choose (show ∃ x0, f1 (inl (C2_R1.x i)) = inl x0 from ⟨x0, hfx⟩) = x0 :=
        inl.inj (hspec.symm.trans hfx)
      exact hx0 (heq ▸ hx1)
    have hd12R : Disjoint C1.rSet C2.rSet := by
      rw [Finset.disjoint_left]; intro y hy1 hy2
      obtain ⟨j, _, rfl⟩ := mem_image.mp hy2
      obtain ⟨y0, hfy, hy0⟩ := hf1R_sub (C2_R1.y j)
      have hspec := choose_spec (show ∃ y0, f1 (inr (C2_R1.y j)) = inr y0 from ⟨y0, hfy⟩)
      have heq : choose (show ∃ y0, f1 (inr (C2_R1.y j)) = inr y0 from ⟨y0, hfy⟩) = y0 :=
        inr.inj (hspec.symm.trans hfy)
      exact hy0 (heq ▸ hy1)
    have hNM2 : ∀ k : ℕ, m ≤ k → k < m + d2 → ¬ (cycleGraph (2 * k) ⊑ B.induce {z | ¬ inC C1 z}) := by
      intro k hk1 hk2 hcyc
      have hcopy : B.induce {z | ¬ inC C1 z} ⊑ R1 := by
        let g : {z : Fin (4 * m - 1) ⊕ Fin (4 * m - 2) // ¬ inC C1 z} → _ := fun ⟨z, hz⟩ =>
          match z, hz with
          | inl x0, hx0 => inl (choose (hf1L_surj x0 hx0))
          | inr y0, hy0 => inr (choose (hf1R_surj y0 hy0))
        have hfg : ∀ z : {z // ¬ inC C1 z}, f1 (g z) = z.val := by
          rintro ⟨z, hz⟩; cases z with
          | inl x0 => exact choose_spec (hf1L_surj x0 hz)
          | inr y0 => exact choose_spec (hf1R_surj y0 hz)
        refine ⟨⟨⟨g, fun {u v} h => (hf1_adj _ _).mpr (by rw [hfg u, hfg v]; exact h)⟩,
          fun u v h => Subtype.ext (by change g u = g v at h; rw [← hfg u, ← hfg v, h])⟩⟩
      exact hk2_min k hk1 (by omega) (hcyc.trans hcopy)
    have hcard_uL2 : (C1.lSet ∪ C2.lSet).card = (m + d1) + (m + d2) := by
      rw [card_union_of_disjoint hd12L, C1.lSet_card, C2.lSet_card]
    have hcard_uR2 : (C1.rSet ∪ C2.rSet).card = (m + d1) + (m + d2) := by
      rw [card_union_of_disjoint hd12R, C1.rSet_card, C2.rSet_card]
    obtain ⟨_, hkb2, R2, f2, hR2_bip, hf2_side, hf2_adj, hf2L_sub, hf2R_sub, hf2L_surj, hf2R_surj, hR2_card⟩ :=
      extC B hBp (C1.lSet ∪ C2.lSet) (C1.rSet ∪ C2.rSet) hcard_uL2 hcard_uR2
    by_cases hex3 : ∃ k : ℕ, m ≤ k ∧ cycleGraph (2 * k) ⊑ R2
    · right
      obtain ⟨k3, hk3_spec, hk3_min⟩ : ∃ k3 : ℕ, (m ≤ k3 ∧ cycleGraph (2 * k3) ⊑ R2) ∧
          (∀ k : ℕ, m ≤ k → k < k3 → ¬ (cycleGraph (2 * k) ⊑ R2)) :=
        ⟨Nat.find hex3, Nat.find_spec hex3, fun k hkm hlt hck => Nat.find_min hex3 hlt ⟨hkm, hck⟩⟩
      have hR2_to_R1 : R2 ⊑ B.induce {z | ¬ inC C1 z} := by
        refine ⟨⟨⟨fun v => ⟨f2 v, by
          cases v with
          | inl x => obtain ⟨x0, hx0, hnot⟩ := hf2L_sub x; rw [hx0]; exact fun h => hnot (mem_union_left _ h)
          | inr y => obtain ⟨y0, hy0, hnot⟩ := hf2R_sub y; rw [hy0]; exact fun h => hnot (mem_union_left _ h)⟩,
          fun h => (hf2_adj _ _).mp h⟩, fun u v h => f2.injective (congrArg Subtype.val h)⟩⟩
      have hk3_ge2 : k2 ≤ k3 := by
        by_contra hlt; exact hNM2 k3 hk3_spec.1 (by omega) (hk3_spec.2.trans hR2_to_R1)
      let d3 := k3 - m
      have hd23 : d2 ≤ d3 := by omega
      have hmd3 : m + d3 = k3 := by omega
      letI : NeZero (m + d3) := ⟨by omega⟩
      obtain ⟨x3, y3, hx3, hy3, hxy3, hyx3⟩ := unpC (by omega : 2 ≤ m + d3) R2 hR2_bip (by rw [hmd3]; exact hk3_spec.2)
      let C3_R2 : CObj R2 m d3 :=
        { x := x3, y := y3, hx := hx3, hy := hy3, hxy := hxy3,
          hyx := fun i => by
            have h := hyx3 i
            have heq : i + 1 = ⟨(i.val + 1) % (m + d3), Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; rw [fin_val_add_one (by omega : 2 ≤ m + d3)]
              have hi := i.isLt; split_ifs with hlt
              · exact (Nat.mod_eq_of_lt hlt).symm
              · change 0 = (i.val + 1) % (m + d3); rw [show i.val + 1 = m + d3 by omega, Nat.mod_self]
            rwa [heq] at h }
      let C3 : CObj B m d3 := liftC f2 (fun u v h => (hf2_adj u v).mp h)
        (fun x => by obtain ⟨x0, hx0, _⟩ := hf2L_sub x; exact ⟨x0, hx0⟩)
        (fun y => by obtain ⟨y0, hy0, _⟩ := hf2R_sub y; exact ⟨y0, hy0⟩) C3_R2
      have hd13L : Disjoint C1.lSet C3.lSet := by
        rw [Finset.disjoint_left]; intro x hx1 hx3
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx3
        obtain ⟨x0, hfx, hx0⟩ := hf2L_sub (C3_R2.x i)
        have hspec := choose_spec (show ∃ x0, f2 (inl (C3_R2.x i)) = inl x0 from ⟨x0, hfx⟩)
        have heq := inl.inj (hspec.symm.trans hfx)
        exact hx0 (mem_union_left _ (heq ▸ hx1))
      have hd13R : Disjoint C1.rSet C3.rSet := by
        rw [Finset.disjoint_left]; intro y hy1 hy3
        obtain ⟨j, _, rfl⟩ := mem_image.mp hy3
        obtain ⟨y0, hfy, hy0⟩ := hf2R_sub (C3_R2.y j)
        have hspec := choose_spec (show ∃ y0, f2 (inr (C3_R2.y j)) = inr y0 from ⟨y0, hfy⟩)
        have heq := inr.inj (hspec.symm.trans hfy)
        exact hy0 (mem_union_left _ (heq ▸ hy1))
      have hd23L : Disjoint C2.lSet C3.lSet := by
        rw [Finset.disjoint_left]; intro x hx2 hx3
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx3
        obtain ⟨x0, hfx, hx0⟩ := hf2L_sub (C3_R2.x i)
        have hspec := choose_spec (show ∃ x0, f2 (inl (C3_R2.x i)) = inl x0 from ⟨x0, hfx⟩)
        have heq := inl.inj (hspec.symm.trans hfx)
        exact hx0 (mem_union_right _ (heq ▸ hx2))
      have hd23R : Disjoint C2.rSet C3.rSet := by
        rw [Finset.disjoint_left]; intro y hy2 hy3
        obtain ⟨j, _, rfl⟩ := mem_image.mp hy3
        obtain ⟨y0, hfy, hy0⟩ := hf2R_sub (C3_R2.y j)
        have hspec := choose_spec (show ∃ y0, f2 (inr (C3_R2.y j)) = inr y0 from ⟨y0, hfy⟩)
        have heq := inr.inj (hspec.symm.trans hfy)
        exact hy0 (mem_union_right _ (heq ▸ hy2))
      have hNM3 : ∀ k : ℕ, m ≤ k → k < m + d3 →
          ¬ (cycleGraph (2 * k) ⊑ B.induce {z | ¬ inC C1 z ∧ ¬ inC C2 z}) := by
        intro k hk1 hk2 hcyc
        have hcopy : B.induce {z | ¬ inC C1 z ∧ ¬ inC C2 z} ⊑ R2 := by
          let g : {z : Fin (4 * m - 1) ⊕ Fin (4 * m - 2) // ¬ inC C1 z ∧ ¬ inC C2 z} → _ := fun ⟨z, hz⟩ =>
            match z, hz with
            | inl x0, hx0 => inl (choose (hf2L_surj x0 (fun h => by
                rcases mem_union.mp h with h1 | h2; exact hx0.1 h1; exact hx0.2 h2)))
            | inr y0, hy0 => inr (choose (hf2R_surj y0 (fun h => by
                rcases mem_union.mp h with h1 | h2; exact hy0.1 h1; exact hy0.2 h2)))
          have hfg : ∀ z : {z // ¬ inC C1 z ∧ ¬ inC C2 z}, f2 (g z) = z.val := by
            rintro ⟨z, hz⟩; cases z with
            | inl x0 => exact choose_spec (hf2L_surj x0 (fun h => by
                rcases mem_union.mp h with h1 | h2; exact hz.1 h1; exact hz.2 h2))
            | inr y0 => exact choose_spec (hf2R_surj y0 (fun h => by
                rcases mem_union.mp h with h1 | h2; exact hz.1 h1; exact hz.2 h2))
          refine ⟨⟨⟨g, fun {u v} h => (hf2_adj _ _).mpr (by rw [hfg u, hfg v]; exact h)⟩,
            fun u v h => Subtype.ext (by change g u = g v at h; rw [← hfg u, ← hfg v, h])⟩⟩
        exact hk3_min k hk1 (by omega) (hcyc.trans hcopy)
      have hcard_uL3 : (C1.lSet ∪ C2.lSet ∪ C3.lSet).card = (m + d1) + (m + d2) + (m + d3) := by
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd13L, hd23L⟩), hcard_uL2, C3.lSet_card]
      have hcard_uR3 : (C1.rSet ∪ C2.rSet ∪ C3.rSet).card = (m + d1) + (m + d2) + (m + d3) := by
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd13R, hd23R⟩), hcard_uR2, C3.rSet_card]
      obtain ⟨_, hkb3, R3, f3, hR3_bip, hf3_side, hf3_adj, hf3L_sub, hf3R_sub, hf3L_surj, hf3R_surj, hR3_card⟩ :=
        extC B hBp (C1.lSet ∪ C2.lSet ∪ C3.lSet) (C1.rSet ∪ C2.rSet ∪ C3.rSet) hcard_uL3 hcard_uR3
      have heq_a3 : 4 * m - 1 - ((m + d1) + (m + d2) + (m + d3)) = m - 1 - d1 - d2 - d3 := by omega
      have heq_b3 : 4 * m - 2 - ((m + d1) + (m + d2) + (m + d3)) = m - 2 - d1 - d2 - d3 := by omega
      let e3 : (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3)) ≃
          (Fin (4 * m - 1 - ((m + d1) + (m + d2) + (m + d3))) ⊕ Fin (4 * m - 2 - ((m + d1) + (m + d2) + (m + d3)))) :=
        Equiv.sumCongr (finCongr heq_a3.symm) (finCongr heq_b3.symm)
      let R3' : SG (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3)) :=
        { Adj := fun u v => R3.Adj (e3 u) (e3 v), symm := ⟨fun _ _ h => h.symm⟩, loopless := ⟨fun _ h => h.ne rfl⟩ }
      let f3' : (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)) :=
        e3.toEmbedding.trans f3
      have hR3'_bip : ∀ u v, R3'.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) :=
        fun u v h => by have := hR3_bip (e3 u) (e3 v) h; cases u <;> cases v <;> exact this
      have hR3'_card : (univ.filter fun p : Fin (m - 1 - d1 - d2 - d3) × Fin (m - 2 - d1 - d2 - d3) =>
          R3'.Adj (inl p.1) (inr p.2)).card =
          (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
            p.1 ∉ C1.lSet ∪ C2.lSet ∪ C3.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet ∪ C3.rSet ∧
              B.Adj (inl p.1) (inr p.2)).card := by
        rw [← hR3_card]
        refine card_bij (fun p _ => (finCongr heq_a3.symm p.1, finCongr heq_b3.symm p.2)) ?_ ?_ ?_
        · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢; exact hp
        · intro p1 _ p2 _ h
          exact Prod.ext ((finCongr heq_a3.symm).injective (congrArg Prod.fst h))
            ((finCongr heq_b3.symm).injective (congrArg Prod.snd h))
        · intro q hq; refine ⟨((finCongr heq_a3.symm).symm q.1, (finCongr heq_b3.symm).symm q.2), ?_, ?_⟩
          · simp only [mem_filter, mem_univ, true_and] at hq ⊢
            change R3.Adj (inl (finCongr heq_a3.symm ((finCongr heq_a3.symm).symm q.1)))
              (inr (finCongr heq_b3.symm ((finCongr heq_b3.symm).symm q.2)))
            rw [(finCongr heq_a3.symm).apply_symm_apply, (finCongr heq_b3.symm).apply_symm_apply]
            exact hq
          · exact Prod.ext ((finCongr heq_a3.symm).apply_symm_apply q.1) ((finCongr heq_b3.symm).apply_symm_apply q.2)
      exact build_R3 hm hd1_lo hd1_hi hd12 hd23 (by omega) hKn hFE hCC hTZ hVEC hVE12
        hBp hN2m (fun k hk1 hk2 => hk1_min k hk1 (by omega)) hge C1 C2 C3
        hd12L hd13L hd23L hd12R hd13R hd23R hNM2 hNM3 f3' hR3'_bip
        (fun k hkm => no_cycle_of_small_right (by omega) (by omega) R3' hR3'_bip)
        (fun v => by have := hf3_side (e3 v); cases v <;> exact this)
        (fun u v => hf3_adj (e3 u) (e3 v))
        (fun x => hf3L_sub (finCongr heq_a3.symm x)) (fun y => hf3R_sub (finCongr heq_b3.symm y))
        (fun x0 hx0 => by
          obtain ⟨x, hx⟩ := hf3L_surj x0 hx0
          refine ⟨(finCongr heq_a3.symm).symm x, ?_⟩
          change f3 (inl (finCongr heq_a3.symm ((finCongr heq_a3.symm).symm x))) = inl x0
          rw [(finCongr heq_a3.symm).apply_symm_apply]; exact hx)
        (fun y0 hy0 => by
          obtain ⟨y, hy⟩ := hf3R_surj y0 hy0
          refine ⟨(finCongr heq_b3.symm).symm y, ?_⟩
          change f3 (inr (finCongr heq_b3.symm ((finCongr heq_b3.symm).symm y))) = inr y0
          rw [(finCongr heq_b3.symm).apply_symm_apply]; exact hy)
        hR3'_card
    · left
      have heq_a2 : 4 * m - 1 - ((m + d1) + (m + d2)) = 2 * m - 1 - d1 - d2 := by omega
      have heq_b2 : 4 * m - 2 - ((m + d1) + (m + d2)) = 2 * m - 2 - d1 - d2 := by omega
      let e2 : (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)) ≃
          (Fin (4 * m - 1 - ((m + d1) + (m + d2))) ⊕ Fin (4 * m - 2 - ((m + d1) + (m + d2)))) :=
        Equiv.sumCongr (finCongr heq_a2.symm) (finCongr heq_b2.symm)
      let R2' : SG (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)) :=
        { Adj := fun u v => R2.Adj (e2 u) (e2 v), symm := ⟨fun _ _ h => h.symm⟩, loopless := ⟨fun _ h => h.ne rfl⟩ }
      let f2' : (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)) :=
        e2.toEmbedding.trans f2
      have hR2'_card : (univ.filter fun p : Fin (2 * m - 1 - d1 - d2) × Fin (2 * m - 2 - d1 - d2) =>
          R2'.Adj (inl p.1) (inr p.2)).card =
          (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
            p.1 ∉ C1.lSet ∪ C2.lSet ∧ p.2 ∉ C1.rSet ∪ C2.rSet ∧
              B.Adj (inl p.1) (inr p.2)).card := by
        rw [← hR2_card]
        refine card_bij (fun p _ => (finCongr heq_a2.symm p.1, finCongr heq_b2.symm p.2)) ?_ ?_ ?_
        · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢; exact hp
        · intro p1 _ p2 _ h
          exact Prod.ext ((finCongr heq_a2.symm).injective (congrArg Prod.fst h))
            ((finCongr heq_b2.symm).injective (congrArg Prod.snd h))
        · intro q hq; refine ⟨((finCongr heq_a2.symm).symm q.1, (finCongr heq_b2.symm).symm q.2), ?_, ?_⟩
          · simp only [mem_filter, mem_univ, true_and] at hq ⊢
            change R2.Adj (inl (finCongr heq_a2.symm ((finCongr heq_a2.symm).symm q.1)))
              (inr (finCongr heq_b2.symm ((finCongr heq_b2.symm).symm q.2)))
            rw [(finCongr heq_a2.symm).apply_symm_apply, (finCongr heq_b2.symm).apply_symm_apply]
            exact hq
          · exact Prod.ext ((finCongr heq_a2.symm).apply_symm_apply q.1) ((finCongr heq_b2.symm).apply_symm_apply q.2)
      exact build_R2 hm hd1_lo hd1_hi hd12 (by omega) hKn hFE hCC hTZ hVEC hVE12
        hBp hN2m (fun k hk1 hk2 => hk1_min k hk1 (by omega)) hge C1 C2 hd12L hd12R hNM2 f2'
        (fun u v h => by have := hR2_bip (e2 u) (e2 v) h; cases u <;> cases v <;> exact this)
        (fun k hkm hcyc => hex3 ⟨k, hkm, hcyc.trans ⟨⟨⟨e2, fun h => h⟩, e2.injective⟩⟩⟩)
        (fun v => by have := hf2_side (e2 v); cases v <;> exact this)
        (fun u v => hf2_adj (e2 u) (e2 v))
        (fun x => hf2L_sub (finCongr heq_a2.symm x)) (fun y => hf2R_sub (finCongr heq_b2.symm y))
        (fun x0 hx0 => by
          obtain ⟨x, hx⟩ := hf2L_surj x0 hx0
          refine ⟨(finCongr heq_a2.symm).symm x, ?_⟩
          change f2 (inl (finCongr heq_a2.symm ((finCongr heq_a2.symm).symm x))) = inl x0
          rw [(finCongr heq_a2.symm).apply_symm_apply]; exact hx)
        (fun y0 hy0 => by
          obtain ⟨y, hy⟩ := hf2R_surj y0 hy0
          refine ⟨(finCongr heq_b2.symm).symm y, ?_⟩
          change f2 (inr (finCongr heq_b2.symm ((finCongr heq_b2.symm).symm y))) = inr y0
          rw [(finCongr heq_b2.symm).apply_symm_apply]; exact hy)
        hR2'_card
  · left
    let e1 : (Fin (3 * m - 1 - d1) ⊕ Fin (3 * m - 2 - d1)) ≃
        (Fin (4 * m - 1 - (m + d1)) ⊕ Fin (4 * m - 2 - (m + d1))) :=
      Equiv.sumCongr (finCongr heq_a1.symm) (finCongr heq_b1.symm)
    let R1' : SG (Fin (3 * m - 1 - d1) ⊕ Fin (3 * m - 2 - d1)) :=
      { Adj := fun u v => R1.Adj (e1 u) (e1 v), symm := ⟨fun _ _ h => h.symm⟩, loopless := ⟨fun _ h => h.ne rfl⟩ }
    let f1' : (Fin (3 * m - 1 - d1) ⊕ Fin (3 * m - 2 - d1)) ↪ (Fin (4 * m - 1) ⊕ Fin (4 * m - 2)) :=
      e1.toEmbedding.trans f1
    have hR1'_card : (univ.filter fun p : Fin (3 * m - 1 - d1) × Fin (3 * m - 2 - d1) =>
        R1'.Adj (inl p.1) (inr p.2)).card =
        (univ.filter fun p : Fin (4 * m - 1) × Fin (4 * m - 2) =>
          p.1 ∉ C1.lSet ∧ p.2 ∉ C1.rSet ∧ B.Adj (inl p.1) (inr p.2)).card := by
      rw [← hR1_card]
      refine card_bij (fun p _ => (finCongr heq_a1.symm p.1, finCongr heq_b1.symm p.2)) ?_ ?_ ?_
      · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢; exact hp
      · intro p1 _ p2 _ h
        exact Prod.ext ((finCongr heq_a1.symm).injective (congrArg Prod.fst h))
          ((finCongr heq_b1.symm).injective (congrArg Prod.snd h))
      · intro q hq; refine ⟨((finCongr heq_a1.symm).symm q.1, (finCongr heq_b1.symm).symm q.2), ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and] at hq ⊢
          change R1.Adj (inl (finCongr heq_a1.symm ((finCongr heq_a1.symm).symm q.1)))
            (inr (finCongr heq_b1.symm ((finCongr heq_b1.symm).symm q.2)))
          rw [(finCongr heq_a1.symm).apply_symm_apply, (finCongr heq_b1.symm).apply_symm_apply]
          exact hq
        · exact Prod.ext ((finCongr heq_a1.symm).apply_symm_apply q.1) ((finCongr heq_b1.symm).apply_symm_apply q.2)
    have hR1'_bip : ∀ u v, R1'.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) :=
      fun u v h => by have := hR1_bip (e1 u) (e1 v) h; cases u <;> cases v <;> exact this
    have hR1'_noC : ∀ k, m ≤ k → ¬ (cG (2 * k) ⊑ R1') :=
      fun k hkm hcyc => hex2 ⟨k, hkm, hcyc.trans ⟨⟨⟨e1, fun h => h⟩, e1.injective⟩⟩⟩
    have hf1'_side : ∀ v, (f1' v).isLeft ↔ v.isLeft :=
      fun v => by have := hf1_side (e1 v); cases v <;> exact this
    have hf1'_adj : ∀ u v, R1'.Adj u v ↔ B.Adj (f1' u) (f1' v) :=
      fun u v => hf1_adj (e1 u) (e1 v)
    have hf1'_Lsub : ∀ x : Fin (3 * m - 1 - d1), ∃ x0 : Fin (4 * m - 1), f1' (inl x) = inl x0 ∧ x0 ∉ C1.lSet :=
      fun x => hf1L_sub (finCongr heq_a1.symm x)
    have hf1'_Rsub : ∀ y : Fin (3 * m - 2 - d1), ∃ y0 : Fin (4 * m - 2), f1' (inr y) = inr y0 ∧ y0 ∉ C1.rSet :=
      fun y => hf1R_sub (finCongr heq_b1.symm y)
    have hf1'_Lsurj : ∀ x0 : Fin (4 * m - 1), x0 ∉ C1.lSet → ∃ x : Fin (3 * m - 1 - d1), f1' (inl x) = inl x0 := by
      intro x0 hx0
      obtain ⟨x, hx⟩ := hf1L_surj x0 hx0
      refine ⟨(finCongr heq_a1.symm).symm x, ?_⟩
      change f1 (inl (finCongr heq_a1.symm ((finCongr heq_a1.symm).symm x))) = inl x0
      rw [(finCongr heq_a1.symm).apply_symm_apply]; exact hx
    have hf1'_Rsurj : ∀ y0 : Fin (4 * m - 2), y0 ∉ C1.rSet → ∃ y : Fin (3 * m - 2 - d1), f1' (inr y) = inr y0 := by
      intro y0 hy0
      obtain ⟨y, hy⟩ := hf1R_surj y0 hy0
      refine ⟨(finCongr heq_b1.symm).symm y, ?_⟩
      change f1 (inr (finCongr heq_b1.symm ((finCongr heq_b1.symm).symm y))) = inr y0
      rw [(finCongr heq_b1.symm).apply_symm_apply]; exact hy
    exact build_R1 hm hd1_lo hd1_hi hKn hFE hCC hTZ hVEC
      hBp hN2m (fun k hk1 hk2 => hk1_min k hk1 (by omega)) hge C1 f1'
      hR1'_bip hR1'_noC hf1'_side hf1'_adj hf1'_Lsub hf1'_Rsub hf1'_Lsurj hf1'_Rsurj hR1'_card

end Erdos556EvenH3R1H3R1H1

set_option maxRecDepth 4000 in
theorem OMA.solution :
    OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 :=
  Erdos556EvenH3R1H3R1H1.setup_engines
