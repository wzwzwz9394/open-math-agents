import FormalConjectures.ErdosProblems.«483»

-- Disproof of Erdos483.erdos_483
-- Credit: @yhay81
-- Pure-math proof source: Samuel Korsky, "A Super-Exponential Lower Bound for Schur Numbers",
--   https://hexagonmath.org/abs/2612.08575v1 (December 26, 2026).
--   Self-contained Lean 4.33.1 formalization from the paper's math proof only (no external Lean code).

/-!
Disproves Erdős Problem 483 (`∃ C > 0, ∀ k > 0, ∃ N < C ^ k, Forces k N`) by proving the
super-exponential lower bound `S(k)^{1/k} → ∞` via Korsky's two elementary lemmas:

1. **Binary projective-space step (`step`)**: Given a sum-free `k`-colouring of `𝔽₂^m \ {0}`
   with a designated subset of `g` colours each witnessed nonzero on some `r`-coordinate
   projection, for any `s ≥ 0` with `L = 2^{r+s}` and `M = L²`, indexing blocks by `P = 𝔽_L²`
   and using slopes in `𝔽_L` to encode nonzero `r`-bit patterns yields a sum-free colouring
   with parameters `m' = M(2m + g)`, `k' = 2Mk + 2^r L g`, `g' = 2Mg`, `r' = r + 1`.
   (To disprove `∃ C, f(k) < C^k` we only need `m_R / k_R → ∞`, so we simply iterate `R = 6q`
   times with `s = R` — avoiding `log`, `sqrt`, and block padding altogether.)
2. **Balanced base-`D` transfer (`transfer`)**: Given a sum-free `t`-colouring of `𝔽₂^m \ {0}`
   and any `h ≥ 1`, taking `B = 2^h`, `D = 3B - 1`, and balanced digits in `[-(B - 1), 2B - 1]`
   produces a sum-free `(m + h t)`-colouring of `{1, ..., D^m - 1}` (hence of length `2^{hm}`),
   contradicting `Forces K N` for `N < C^K` once `2^q ≥ C` and `R = 6q`.
-/

namespace OMA.D_Erdos483_erdos_483

open scoped BigOperators

section ZMod2Helpers

private lemma z2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma z2_ne_zero_iff_one (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> decide

private lemma z2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

private lemma z2_triple_not_all_one {a b c : ZMod 2} (h : a + b + c = 0) :
    ¬ (a = 1 ∧ b = 1 ∧ c = 1) := by
  rintro ⟨rfl, rfl, rfl⟩
  exact absurd h (by decide)

private lemma z2_third_zero {a b c : ZMod 2} (h : a + b + c = 0) (ha : a = 0) (hb : b = 0) :
    c = 0 := by
  subst ha; subst hb; simpa using h

private lemma z2_eq_of_third_zero {a b c : ZMod 2} (h : a + b + c = 0) (hc : c = 0) :
    a = b := by
  subst hc
  rw [add_zero] at h
  have ha := z2_eq_zero_or_one a
  have hb := z2_eq_zero_or_one b
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rfl

private lemma z2_one_of_two_ne {a1 a2 a3 b1 b2 b3 : ZMod 2}
    (ha : a1 + a2 + a3 = 0) (hb : b1 + b2 + b3 = 0)
    (h1 : a1 ≠ b1) (h2 : a2 ≠ b2) (hb3 : b3 = 1) : a3 = 1 := by
  rcases z2_eq_zero_or_one a1 with rfl | rfl <;>
  rcases z2_eq_zero_or_one a2 with rfl | rfl <;>
  rcases z2_eq_zero_or_one a3 with rfl | rfl <;>
  rcases z2_eq_zero_or_one b1 with rfl | rfl <;>
  rcases z2_eq_zero_or_one b2 with rfl | rfl <;>
  subst hb3 <;>
  first | rfl | exact (h1 rfl).elim | exact (h2 rfl).elim |
    exact absurd ha (by decide) | exact absurd hb (by decide)

private lemma vec_eq_of_add_zero {α : Type*} {v1 v2 v3 : α → ZMod 2}
    (h : v1 + v2 + v3 = 0) (h3 : v3 = 0) : v1 = v2 := by
  funext t
  have ht := congrFun h t
  have ht3 := congrFun h3 t
  exact z2_eq_of_third_zero ht ht3

private lemma vec_third_zero {α : Type*} {v1 v2 v3 : α → ZMod 2}
    (h : v1 + v2 + v3 = 0) (h1 : v1 = 0) (h2 : v2 = 0) : v3 = 0 := by
  funext t
  have ht := congrFun h t
  have ht1 := congrFun h1 t
  have ht2 := congrFun h2 t
  exact z2_third_zero ht ht1 ht2

end ZMod2Helpers

section BinaryStep

/-- A sum-free `k`-colouring of `𝔽₂^m \ {0}` with `g` special colours each guaranteed to
be nonzero on a specified `r`-coordinate projection. -/
structure Good (m k g r : ℕ) where
  V : Type
  finV : Fintype V
  decV : DecidableEq V
  cardV : @Fintype.card V finV = m
  C : Type
  finC : Fintype C
  decC : DecidableEq C
  cardC : @Fintype.card C finC = k
  f : (V → ZMod 2) → C
  sumFree : ∀ v1 v2 v3 : V → ZMod 2, v1 ≠ 0 → v2 ≠ 0 → v3 ≠ 0 →
    v1 + v2 + v3 = 0 → ¬ (f v1 = f v2 ∧ f v2 = f v3)
  spec : Finset C
  cardSpec : spec.card = g
  proj : ∀ a : C, a ∈ spec → Fin r → V
  hit : ∀ v : V → ZMod 2, v ≠ 0 → ∀ a : C, (ha : a ∈ spec) →
    f v = a → (fun t => v (proj a ha t)) ≠ 0

private def baseGood : Good 1 1 1 1 where
  V := Fin 1
  finV := inferInstance
  decV := inferInstance
  cardV := Fintype.card_fin 1
  C := Fin 1
  finC := inferInstance
  decC := inferInstance
  cardC := Fintype.card_fin 1
  f := fun _ => 0
  sumFree := by
    intro v1 v2 v3 h1 h2 h3 hsum _
    have hv1 : v1 0 = 1 := (z2_ne_zero_iff_one _).mp (fun hz => h1 (by funext i; fin_cases i; exact hz))
    have hv2 : v2 0 = 1 := (z2_ne_zero_iff_one _).mp (fun hz => h2 (by funext i; fin_cases i; exact hz))
    have hv3 : v3 0 = 1 := (z2_ne_zero_iff_one _).mp (fun hz => h3 (by funext i; fin_cases i; exact hz))
    exact z2_triple_not_all_one (congrFun hsum 0) ⟨hv1, hv2, hv3⟩
  spec := {0}
  cardSpec := Finset.card_singleton 0
  proj := fun _ _ _ => 0
  hit := by
    intro v hv _ _ _ h0
    apply hv
    funext i; fin_cases i
    exact congrFun h0 0

/-- Helper: strict trichotomy of three values in a linear order, placing the minimum
as the first argument up to permutation of a symmetric triple. -/
private lemma sort3_sym {α : Type*} [LinearOrder α] {β : Type*}
    (P : β → β → β → Prop)
    (hsym12 : ∀ a b c, P a b c → P b a c)
    (hsym23 : ∀ a b c, P a b c → P a c b)
    (key : β → α) (a b c : β) (h : P a b c) :
    ∃ x y z, P x y z ∧ key x ≤ key y ∧ key y ≤ key z := by
  by_cases h1 : key a ≤ key b
  · by_cases h2 : key b ≤ key c
    · exact ⟨a, b, c, h, h1, h2⟩
    · by_cases h3 : key a ≤ key c
      · exact ⟨a, c, b, hsym23 _ _ _ h, h3, le_of_not_ge h2⟩
      · exact ⟨c, a, b, hsym12 _ _ _ (hsym23 _ _ _ h), le_of_not_ge h3, h1⟩
  · have hba : key b ≤ key a := le_of_not_ge h1
    by_cases h2 : key a ≤ key c
    · exact ⟨b, a, c, hsym12 _ _ _ h, hba, h2⟩
    · by_cases h3 : key b ≤ key c
      · exact ⟨b, c, a, hsym23 _ _ _ (hsym12 _ _ _ h), h3, le_of_not_ge h2⟩
      · exact ⟨c, b, a, hsym12 _ _ _ (hsym23 _ _ _ (hsym12 _ _ _ h)), le_of_not_ge h3, hba⟩

/-- Helper: from three booleans/predicates on a symmetric triple, identify the exact count
of elements satisfying `Q`. -/
private lemma count3_cases {β : Type*} (P : β → β → β → Prop)
    (hsym12 : ∀ a b c, P a b c → P b a c)
    (hsym23 : ∀ a b c, P a b c → P a c b)
    (Q : β → Prop) (a b c : β) (h : P a b c) :
    (Q a ∧ Q b ∧ Q c) ∨
    (∃ x y z, P x y z ∧ Q x ∧ Q y ∧ ¬ Q z) ∨
    (∃ x y z, P x y z ∧ Q x ∧ ¬ Q y ∧ ¬ Q z) ∨
    (¬ Q a ∧ ¬ Q b ∧ ¬ Q c) := by
  classical
  by_cases ha : Q a <;> by_cases hb : Q b <;> by_cases hc : Q c
  · exact Or.inl ⟨ha, hb, hc⟩
  · exact Or.inr (Or.inl ⟨a, b, c, h, ha, hb, hc⟩)
  · exact Or.inr (Or.inl ⟨a, c, b, hsym23 _ _ _ h, ha, hc, hb⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a, b, c, h, ha, hb, hc⟩))
  · exact Or.inr (Or.inl ⟨b, c, a, hsym23 _ _ _ (hsym12 _ _ _ h), hb, hc, ha⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨b, a, c, hsym12 _ _ _ h, hb, ha, hc⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨c, a, b, hsym12 _ _ _ (hsym23 _ _ _ h), hc, ha, hb⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨ha, hb, hc⟩))

set_option maxHeartbeats 800000 in
private noncomputable def step {m k g r : ℕ} (G : Good m k g r) (s : ℕ) (hrs : r + s ≠ 0) :
    let L := 2 ^ (r + s)
    let M := L ^ 2
    Good (M * (2 * m + g)) (2 * M * k + 2 ^ r * L * g) (2 * M * g) (r + 1) := by
  classical
  let _ : Fintype G.V := G.finV
  let _ : DecidableEq G.V := G.decV
  let _ : Fintype G.C := G.finC
  let _ : DecidableEq G.C := G.decC
  let L := 2 ^ (r + s)
  let M := L ^ 2
  let F := GaloisField 2 (r + s)
  let _ : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = L := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card 2 (r + s) hrs
  have hcardW : Fintype.card (Fin r → ZMod 2) ≤ Fintype.card F := by
    rw [hcardF, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  let slopeInj : ∃ φ : (Fin r → ZMod 2) → F, Function.Injective φ :=
    Function.Embedding.nonempty_of_card_le hcardW |>.elim fun e => ⟨e, e.injective⟩
  let slope : (Fin r → ZMod 2) → F := Classical.choose slopeInj
  have hslope : Function.Injective slope := Classical.choose_spec slopeInj
  let P := F × F
  have hcardP : Fintype.card P = M := by
    simp [P, M, hcardF, sq]
  -- Fix an arbitrary linear order on P and lexicographic linear order on P × G.C
  let idxP : P ≃ Fin M := Fintype.equivFinOfCardEq hcardP
  let _ : LinearOrder P := LinearOrder.lift' idxP idxP.injective
  let idxC : G.C ≃ Fin k := Fintype.equivFinOfCardEq G.cardC
  have hk_pos : 0 < k := by
    rw [← G.cardC]; exact Fintype.card_pos_iff.mpr ⟨G.f 0⟩
  let rankI : (P × G.C) → ℕ := fun pa => (idxP pa.1).val * k + (idxC pa.2).val
  have hrankI_inj : Function.Injective rankI := by
    intro ⟨p1, a1⟩ ⟨p2, a2⟩ h
    dsimp [rankI] at h
    have h1 : (idxC a1).val < k := (idxC a1).isLt
    have h2 : (idxC a2).val < k := (idxC a2).isLt
    have hp : (idxP p1).val = (idxP p2).val := by nlinarith
    have ha : (idxC a1).val = (idxC a2).val := by nlinarith
    exact Prod.ext (idxP.injective (Fin.ext hp)) (idxC.injective (Fin.ext ha))
  let _ : LinearOrder (P × G.C) := LinearOrder.lift' rankI hrankI_inj
  have hlex_left : ∀ {p q : P} (a b : G.C), p < q → (p, a) < (q, b) := by
    intro p q a b hpq
    change rankI (p, a) < rankI (q, b)
    dsimp [rankI]
    have hlt : (idxP p).val < (idxP q).val := hpq
    have ha : (idxC a).val < k := (idxC a).isLt
    nlinarith
  have hlex_fst_le : ∀ {i j : P × G.C}, i ≤ j → i.1 ≤ j.1 := by
    intro ⟨p1, a1⟩ ⟨p2, a2⟩ hij
    change rankI (p1, a1) ≤ rankI (p2, a2) at hij
    dsimp [rankI] at hij
    have h2 : (idxC a2).val < k := (idxC a2).isLt
    change (idxP p1).val ≤ (idxP p2).val
    nlinarith
  let I := P × G.C
  let S := {a : G.C // a ∈ G.spec}
  have hcardS : Fintype.card S = g := by
    rw [Fintype.card_coe, G.cardSpec]
  -- Lines parametrized by (slope pattern w, intercept c)
  let Line := (Fin r → ZMod 2) × F
  let onLine (ℓ : Line) (p : P) : Prop := p.2 = slope ℓ.1 * p.1 + ℓ.2
  let lineOf (p : P) (w : Fin r → ZMod 2) : Line := (w, p.2 - slope w * p.1)
  have honLine_self : ∀ p w, onLine (lineOf p w) p := by
    intro p w; simp [onLine, lineOf]
  have hdir_unique2 : ∀ {p q : P} {w1 w2 : Fin r → ZMod 2},
      p ≠ q → onLine (lineOf p w1) q → onLine (lineOf p w2) q → w1 = w2 := by
    intro p q w1 w2 hpq h1 h2
    simp only [onLine, lineOf] at h1 h2
    have hdiff : (slope w1 - slope w2) * (q.1 - p.1) = 0 := by
      linear_combination h2 - h1
    rcases mul_eq_zero.mp hdiff with hsw | hqp
    · exact hslope (sub_eq_zero.mp hsw)
    · exfalso
      have hx : q.1 = p.1 := sub_eq_zero.mp hqp
      have hy : q.2 = p.2 := by rw [hx] at h1; simpa using h1
      exact hpq (Prod.ext hx hy).symm
  -- New coordinate space V' and color space C'
  let V' : Type := (P × G.V) ⊕ ((P × G.V) ⊕ (P × S))
  let C' : Type := (P × G.C) ⊕ ((P × G.C) ⊕ (Line × S))
  have hcardV' : Fintype.card V' = M * (2 * m + g) := by
    simp only [V', Fintype.card_sum, Fintype.card_prod, hcardP, G.cardV, hcardS]
    ring
  have hcardC' : Fintype.card C' = 2 * M * k + 2 ^ r * L * g := by
    simp only [C', Line, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun,
      ZMod.card, Fintype.card_fin, hcardP, G.cardC, hcardF, hcardS]
    ring
  -- Component accessors (all strictly linear in v!)
  let uOf (v : V' → ZMod 2) (p : P) : G.V → ZMod 2 := fun t => v (Sum.inl (p, t))
  let xOf (v : V' → ZMod 2) (p : P) : G.V → ZMod 2 := fun t => v (Sum.inr (Sum.inl (p, t)))
  let yOf (v : V' → ZMod 2) (i : I) : ZMod 2 :=
    if ha : i.2 ∈ G.spec then v (Sum.inr (Sum.inr (i.1, ⟨i.2, ha⟩))) else 0
  let pval (a : G.C) (w : G.V → ZMod 2) : Fin r → ZMod 2 :=
    if ha : a ∈ G.spec then (fun t => w (G.proj a ha t)) else 0
  have hyOf_add : ∀ v1 v2 i, yOf (v1 + v2) i = yOf v1 i + yOf v2 i := by
    intro v1 v2 i; dsimp [yOf]; split_ifs <;> rfl
  have hpval_add : ∀ a w1 w2, pval a (w1 + w2) = pval a w1 + pval a w2 := by
    intro a w1 w2; dsimp [pval]; split_ifs with ha
    · rfl
    · funext t; simp
  have hpval_zero : ∀ a, pval a 0 = 0 := by
    intro a; dsimp [pval]; split_ifs <;> rfl
  have hyOf_mem_spec : ∀ v i, yOf v i = 1 → i.2 ∈ G.spec := by
    intro v i h; dsimp [yOf] at h; split_ifs at h with ha
    · exact ha
    · simp at h
  have hpval_mem_spec : ∀ a w, pval a w ≠ 0 → a ∈ G.spec := by
    intro a w h; dsimp [pval] at h; split_ifs at h with ha
    · exact ha
    · exact (h rfl).elim
  have hpval_nz_of_nz : ∀ {a w}, pval a w ≠ 0 → w ≠ 0 := by
    intro a w h hw; subst hw; exact h (hpval_zero a)
  have hu_add : ∀ v1 v2 p, uOf (v1 + v2) p = uOf v1 p + uOf v2 p := fun _ _ _ => rfl
  have hx_add : ∀ v1 v2 p, xOf (v1 + v2) p = xOf v1 p + xOf v2 p := fun _ _ _ => rfl
  have htriple_u : ∀ {v1 v2 v3 : V' → ZMod 2}, v1 + v2 + v3 = 0 →
      ∀ p, uOf v1 p + uOf v2 p + uOf v3 p = 0 := by
    intro v1 v2 v3 h p; funext t; exact congrFun h (Sum.inl (p, t))
  have htriple_x : ∀ {v1 v2 v3 : V' → ZMod 2}, v1 + v2 + v3 = 0 →
      ∀ p, xOf v1 p + xOf v2 p + xOf v3 p = 0 := by
    intro v1 v2 v3 h p; funext t; exact congrFun h (Sum.inr (Sum.inl (p, t)))
  have htriple_y : ∀ {v1 v2 v3 : V' → ZMod 2}, v1 + v2 + v3 = 0 →
      ∀ i, yOf v1 i + yOf v2 i + yOf v3 i = 0 := by
    intro v1 v2 v3 h i
    dsimp [yOf]; split_ifs with ha
    · exact congrFun h (Sum.inr (Sum.inr (i.1, ⟨i.2, ha⟩)))
    · simp
  have htriple_p : ∀ {v1 v2 v3 : V' → ZMod 2}, v1 + v2 + v3 = 0 →
      ∀ a p, pval a (xOf v1 p) + pval a (xOf v2 p) + pval a (xOf v3 p) = 0 := by
    intro v1 v2 v3 h a p
    rw [← hpval_add, ← hpval_add, ← hx_add, ← hx_add]
    have hx0 := htriple_x h p
    change pval a (xOf v1 p + xOf v2 p + xOf v3 p) = 0
    rw [hx0, hpval_zero]
  have hnz_parts : ∀ {v : V' → ZMod 2}, v ≠ 0 →
      (∃ p, uOf v p ≠ 0) ∨ (∃ p, xOf v p ≠ 0) ∨ (∃ i, yOf v i = 1) := by
    intro v hv
    by_contra h
    push Not at h
    obtain ⟨hu0, hx0, hy0⟩ := h
    apply hv
    funext coord
    rcases coord with ⟨p, t⟩ | (⟨p, t⟩ | ⟨p, ⟨a, ha⟩⟩)
    · exact congrFun (hu0 p) t
    · exact congrFun (hx0 p) t
    · have := hy0 (p, a)
      dsimp [yOf] at this
      rw [dif_pos ha] at this
      rcases z2_eq_zero_or_one (v (Sum.inr (Sum.inr (p, ⟨a, ha⟩)))) with hz | ho
      · exact hz
      · exact (this ho).elim
  -- Coloring function
  let EarlySet (v : V' → ZMod 2) (i : I) : Finset I :=
    Finset.univ.filter fun j => j ≤ i ∧ pval j.2 (xOf v j.1) = 0 ∧ yOf v j = 1
  let lineSet (v : V' → ZMod 2) (ℓ : Line) : Finset P :=
    Finset.univ.filter fun q => onLine ℓ q ∧ xOf v q ≠ 0
  let colU (i : I) : C' := Sum.inl i
  let colX (j : I) : C' := Sum.inr (Sum.inl j)
  let colE (ℓ : Line) (a : S) : C' := Sum.inr (Sum.inr (ℓ, a))
  let uSet (v : V' → ZMod 2) : Finset P := Finset.univ.filter fun p : P => uOf v p ≠ 0
  let xSet (v : V' → ZMod 2) : Finset P := Finset.univ.filter fun p : P => xOf v p ≠ 0
  let ySet (v : V' → ZMod 2) : Finset I := Finset.univ.filter fun i : I => yOf v i = 1
  let f' (v : V' → ZMod 2) : C' :=
    if hu : (uSet v).Nonempty then
      let p := (uSet v).min' hu
      let a := G.f (uOf v p)
      let i : I := (p, a)
      let ES := EarlySet v i
      if hE : ES.Nonempty then
        colX (ES.min' hE)
      else
        let w := pval a (xOf v p)
        if hw : w = 0 then
          colU i
        else
          let ha : a ∈ G.spec := hpval_mem_spec a (xOf v p) hw
          let ℓ := lineOf p w
          let SL := lineSet v ℓ
          have hSL : SL.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, honLine_self p w, hpval_nz_of_nz hw⟩⟩
          let q := SL.max' hSL
          if hqp : q = p then
            colE ℓ ⟨a, ha⟩
          else
            let j : I := (q, G.f (xOf v q))
            if yOf v i = yOf v j then colU i else colX j
    else if hx : (xSet v).Nonempty then
      let q := (xSet v).min' hx
      colX (q, G.f (xOf v q))
    else if hy : (ySet v).Nonempty then
      colU ((ySet v).max' hy)
    else
      -- Dummy value on the zero vector (never queried by sumFree or hit)
      colU (idxP.symm ⟨0, by simp [M, L]⟩, G.f 0)
  -- Characterize the three colour classes for nonzero vectors
  have hcase_U : ∀ {v : V' → ZMod 2} {i : I}, v ≠ 0 → f' v = colU i →
      (uOf v = 0 ∧ xOf v = 0 ∧ yOf v i = 1 ∧ ∀ j : I, i < j → yOf v j = 0) ∨
      ((∀ r : P, r < i.1 → uOf v r = 0) ∧ uOf v i.1 ≠ 0 ∧ G.f (uOf v i.1) = i.2 ∧
        ((pval i.2 (xOf v i.1) = 0 ∧ yOf v i = 0) ∨
         (∃ (hw : pval i.2 (xOf v i.1) ≠ 0) (q : P),
            i.1 < q ∧
            q = (lineSet v (lineOf i.1 (pval i.2 (xOf v i.1)))).max'
              ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, honLine_self _ _, hpval_nz_of_nz hw⟩⟩ ∧
            yOf v i = yOf v (q, G.f (xOf v q))))) := by
    intro v i hv hf
    dsimp only [f'] at hf
    by_cases hu : (uSet v).Nonempty
    · rw [dif_pos hu] at hf
      set p := (uSet v).min' hu
      set a := G.f (uOf v p)
      by_cases hE : (EarlySet v (p, a)).Nonempty
      · rw [dif_pos hE] at hf; simp [colX, colU] at hf
      · rw [dif_neg hE] at hf
        by_cases hw : pval a (xOf v p) = 0
        · rw [dif_pos hw] at hf
          have hi : (p, a) = i := Sum.inl.inj hf
          have hp_eq : p = i.1 := congrArg Prod.fst hi
          have ha_eq : a = i.2 := congrArg Prod.snd hi
          right
          have hmin_mem : uOf v i.1 ≠ 0 := by
            rw [← hp_eq]; exact (Finset.mem_filter.mp (Finset.min'_mem _ hu)).2
          have hlt_zero : ∀ r : P, r < i.1 → uOf v r = 0 := by
            intro r hr; by_contra hrnz
            have hle := Finset.min'_le (uSet v) r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrnz⟩)
            rw [show (uSet v).min' hu = i.1 from hp_eq] at hle
            exact not_lt_of_ge hle hr
          have hf_eq : G.f (uOf v i.1) = i.2 := by rw [← hp_eq]; exact ha_eq
          have hw_eq : pval i.2 (xOf v i.1) = 0 := by rw [← hp_eq, ← ha_eq]; exact hw
          have hy0 : yOf v i = 0 := by
            rcases z2_eq_zero_or_one (yOf v i) with hz | ho
            · exact hz
            · exfalso; apply hE
              exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hi], hw_eq, ho⟩⟩
          exact ⟨hlt_zero, hmin_mem, hf_eq, Or.inl ⟨hw_eq, hy0⟩⟩
        · rw [dif_neg hw] at hf
          have hSL : (lineSet v (lineOf p (pval a (xOf v p)))).Nonempty :=
            ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, honLine_self _ _, hpval_nz_of_nz hw⟩⟩
          set q := (lineSet v (lineOf p (pval a (xOf v p)))).max' hSL
          by_cases hqp : q = p
          · rw [dif_pos hqp] at hf; dsimp only [colE, colU] at hf; cases hf
          · rw [dif_neg hqp] at hf
            by_cases hyij : yOf v (p, a) = yOf v (q, G.f (xOf v q))
            · rw [if_pos hyij] at hf
              have hi : (p, a) = i := Sum.inl.inj hf
              have hp_eq : p = i.1 := congrArg Prod.fst hi
              have ha_eq : a = i.2 := congrArg Prod.snd hi
              right
              have hmin_mem : uOf v i.1 ≠ 0 := by
                rw [← hp_eq]; exact (Finset.mem_filter.mp (Finset.min'_mem _ hu)).2
              have hlt_zero : ∀ r : P, r < i.1 → uOf v r = 0 := by
                intro r hr; by_contra hrnz
                have hle := Finset.min'_le (uSet v) r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrnz⟩)
                rw [show (uSet v).min' hu = i.1 from hp_eq] at hle
                exact not_lt_of_ge hle hr
              have hf_eq : G.f (uOf v i.1) = i.2 := by rw [← hp_eq]; exact ha_eq
              have hw_nz : pval i.2 (xOf v i.1) ≠ 0 := by rw [← hp_eq, ← ha_eq]; exact hw
              have hq_ge : p ≤ q :=
                Finset.le_max' _ p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, honLine_self _ _, hpval_nz_of_nz hw⟩)
              have hq_gt : i.1 < q := by rw [← hp_eq]; exact lt_of_le_of_ne hq_ge (Ne.symm hqp)
              have hyeq : yOf v i = yOf v (q, G.f (xOf v q)) := by rw [← hi]; exact hyij
              have hq_eq : q = (lineSet v (lineOf i.1 (pval i.2 (xOf v i.1)))).max'
                  ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, honLine_self _ _, hpval_nz_of_nz hw_nz⟩⟩ := by
                simp only [q, hp_eq, ha_eq]
              exact ⟨hlt_zero, hmin_mem, hf_eq, Or.inr ⟨hw_nz, q, hq_gt, hq_eq, hyeq⟩⟩
            · rw [if_neg hyij] at hf; simp [colX, colU] at hf
    · rw [dif_neg hu] at hf
      by_cases hx : (xSet v).Nonempty
      · rw [dif_pos hx] at hf; simp [colX, colU] at hf
      · rw [dif_neg hx] at hf
        by_cases hy : (ySet v).Nonempty
        · rw [dif_pos hy] at hf
          left
          have hu0 : uOf v = 0 := by
            funext p; by_contra hp; exact hu ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
          have hx0 : xOf v = 0 := by
            funext p; by_contra hp; exact hx ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
          have hi : (ySet v).max' hy = i := Sum.inl.inj hf
          have hyi : yOf v i = 1 := by
            rw [← hi]; exact (Finset.mem_filter.mp (Finset.max'_mem _ hy)).2
          have hgt0 : ∀ j : I, i < j → yOf v j = 0 := by
            intro j hj
            rcases z2_eq_zero_or_one (yOf v j) with hz | ho
            · exact hz
            · exfalso
              have hle := Finset.le_max' (ySet v) j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩)
              rw [hi] at hle
              exact not_lt_of_ge hle hj
          exact ⟨hu0, hx0, hyi, hgt0⟩
        · rw [dif_neg hy] at hf
          exfalso
          rcases hnz_parts hv with ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨j, hj⟩
          · exact hu ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
          · exact hx ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
          · exact hy ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hcase_E : ∀ {v : V' → ZMod 2} {ℓ : Line} {a : S}, f' v = colE ℓ a →
      ∃ p : P, (∀ r : P, r < p → uOf v r = 0) ∧ uOf v p ≠ 0 ∧ G.f (uOf v p) = a.1 ∧
        onLine ℓ p ∧ xOf v p ≠ 0 ∧ (∀ r : P, onLine ℓ r → p < r → xOf v r = 0) := by
    intro v ℓ a hf
    dsimp only [f'] at hf
    by_cases hu : (uSet v).Nonempty
    · rw [dif_pos hu] at hf
      set p := (uSet v).min' hu
      set c := G.f (uOf v p)
      by_cases hE : (EarlySet v (p, c)).Nonempty
      · rw [dif_pos hE] at hf; dsimp only [colX, colE] at hf; cases hf
      · rw [dif_neg hE] at hf
        by_cases hw : pval c (xOf v p) = 0
        · rw [dif_pos hw] at hf; dsimp only [colU, colE] at hf; cases hf
        · rw [dif_neg hw] at hf
          have hSL : (lineSet v (lineOf p (pval c (xOf v p)))).Nonempty :=
            ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, honLine_self _ _, hpval_nz_of_nz hw⟩⟩
          set q := (lineSet v (lineOf p (pval c (xOf v p)))).max' hSL
          by_cases hqp : q = p
          · rw [dif_pos hqp] at hf
            have hpair : (lineOf p (pval c (xOf v p)), (⟨c, hpval_mem_spec _ _ hw⟩ : S)) = (ℓ, a) :=
              Sum.inr.inj (Sum.inr.inj hf)
            have hℓ_eq : lineOf p (pval c (xOf v p)) = ℓ := congrArg Prod.fst hpair
            have ha_eq : c = a.1 := congrArg (fun z => z.2.1) hpair
            refine ⟨p, ?_, (Finset.mem_filter.mp (Finset.min'_mem _ hu)).2, ha_eq, ?_, hpval_nz_of_nz hw, ?_⟩
            · intro r hr; by_contra hrnz
              exact not_lt_of_ge (Finset.min'_le (uSet v) r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrnz⟩)) hr
            · rw [← hℓ_eq]; exact honLine_self p _
            · intro r hrℓ hpr; by_contra hrnz
              have hle := Finset.le_max' (lineSet v (lineOf p (pval c (xOf v p)))) r
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ_eq.symm ▸ hrℓ, hrnz⟩)
              rw [show (lineSet v (lineOf p (pval c (xOf v p)))).max' hSL = p from hqp] at hle
              exact not_lt_of_ge hle hpr
          · rw [dif_neg hqp] at hf
            by_cases hyij : yOf v (p, c) = yOf v (q, G.f (xOf v q))
            · rw [if_pos hyij] at hf; dsimp only [colU, colE] at hf; cases hf
            · rw [if_neg hyij] at hf; dsimp only [colX, colE] at hf; cases hf
    · rw [dif_neg hu] at hf
      by_cases hx : (xSet v).Nonempty
      · rw [dif_pos hx] at hf; dsimp only [colX, colE] at hf; cases hf
      · rw [dif_neg hx] at hf
        by_cases hy : (ySet v).Nonempty
        · rw [dif_pos hy] at hf; dsimp only [colU, colE] at hf; cases hf
        · rw [dif_neg hy] at hf; dsimp only [colU, colE] at hf; cases hf
  have hcase_X : ∀ {v : V' → ZMod 2} {j : I}, f' v = colX j →
      -- Early use
      ((∃ p : P, (∀ r : P, r < p → uOf v r = 0) ∧ uOf v p ≠ 0 ∧ j ≤ (p, G.f (uOf v p))) ∧
        pval j.2 (xOf v j.1) = 0 ∧ yOf v j = 1 ∧
        ∀ j' : I, j' < j → ¬ (pval j'.2 (xOf v j'.1) = 0 ∧ yOf v j' = 1)) ∨
      -- Branch 1: u = 0
      (uOf v = 0 ∧ xOf v j.1 ≠ 0 ∧ G.f (xOf v j.1) = j.2) ∨
      -- Late use: u ≠ 0, p < q, line hits q, y_i ≠ y_j
      (∃ p : P, (∀ r : P, r < p → uOf v r = 0) ∧ uOf v p ≠ 0 ∧ p < j.1 ∧
        let a := G.f (uOf v p)
        pval a (xOf v p) ≠ 0 ∧ onLine (lineOf p (pval a (xOf v p))) j.1 ∧
        xOf v j.1 ≠ 0 ∧ G.f (xOf v j.1) = j.2 ∧ yOf v (p, a) ≠ yOf v j) := by
    intro v j hf
    dsimp only [f'] at hf
    by_cases hu : (uSet v).Nonempty
    · rw [dif_pos hu] at hf
      set p := (uSet v).min' hu
      set a := G.f (uOf v p)
      by_cases hE : (EarlySet v (p, a)).Nonempty
      · rw [dif_pos hE] at hf
        left
        have hj : (EarlySet v (p, a)).min' hE = j := Sum.inl.inj (Sum.inr.inj hf)
        have hmem : j ∈ EarlySet v (p, a) := by rw [← hj]; exact Finset.min'_mem _ hE
        have ⟨hjle, hjp, hjy⟩ := (Finset.mem_filter.mp hmem).2
        refine ⟨⟨p, ?_, (Finset.mem_filter.mp (Finset.min'_mem _ hu)).2, hjle⟩, hjp, hjy, ?_⟩
        · intro r hr; by_contra hrnz
          exact not_lt_of_ge (Finset.min'_le (uSet v) r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrnz⟩)) hr
        · intro j' hj'lt ⟨hj'p, hj'y⟩
          have hmem' : j' ∈ EarlySet v (p, a) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (le_of_lt hj'lt) hjle, hj'p, hj'y⟩
          have hle := Finset.min'_le (EarlySet v (p, a)) j' hmem'
          rw [show (EarlySet v (p, a)).min' hE = j from hj] at hle
          exact not_lt_of_ge hle hj'lt
      · rw [dif_neg hE] at hf
        by_cases hw : pval a (xOf v p) = 0
        · rw [dif_pos hw] at hf; simp [colU, colX] at hf
        · rw [dif_neg hw] at hf
          have hSL : (lineSet v (lineOf p (pval a (xOf v p)))).Nonempty :=
            ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, honLine_self _ _, hpval_nz_of_nz hw⟩⟩
          set q := (lineSet v (lineOf p (pval a (xOf v p)))).max' hSL
          by_cases hqp : q = p
          · rw [dif_pos hqp] at hf; dsimp only [colE, colX] at hf; cases hf
          · rw [dif_neg hqp] at hf
            by_cases hyij : yOf v (p, a) = yOf v (q, G.f (xOf v q))
            · rw [if_pos hyij] at hf; dsimp only [colU, colX] at hf; cases hf
            · rw [if_neg hyij] at hf
              right; right
              have hj : (q, G.f (xOf v q)) = j := Sum.inl.inj (Sum.inr.inj hf)
              have hq_eq : q = j.1 := congrArg Prod.fst hj
              have hfq_eq : G.f (xOf v q) = j.2 := congrArg Prod.snd hj
              have hqmem := (Finset.mem_filter.mp (Finset.max'_mem _ hSL)).2
              have hq_ge : p ≤ q :=
                Finset.le_max' _ p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, honLine_self _ _, hpval_nz_of_nz hw⟩)
              have hp_lt : p < j.1 := by rw [← hq_eq]; exact lt_of_le_of_ne hq_ge (Ne.symm hqp)
              refine ⟨p, ?_, (Finset.mem_filter.mp (Finset.min'_mem _ hu)).2, hp_lt, hw, ?_, ?_, ?_, ?_⟩
              · intro r hr; by_contra hrnz
                exact not_lt_of_ge (Finset.min'_le (uSet v) r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrnz⟩)) hr
              · rw [← hq_eq]; exact hqmem.1
              · rw [← hq_eq]; exact hqmem.2
              · rw [← hq_eq]; exact hfq_eq
              · rw [← hj]; exact hyij
    · rw [dif_neg hu] at hf
      by_cases hx : (xSet v).Nonempty
      · rw [dif_pos hx] at hf
        right; left
        have hu0 : uOf v = 0 := by
          funext p; by_contra hp; exact hu ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
        have hj : ((xSet v).min' hx, G.f (xOf v ((xSet v).min' hx))) = j := Sum.inl.inj (Sum.inr.inj hf)
        have hq_eq : (xSet v).min' hx = j.1 := congrArg Prod.fst hj
        have hfq_eq : G.f (xOf v ((xSet v).min' hx)) = j.2 := congrArg Prod.snd hj
        exact ⟨hu0, hq_eq ▸ (Finset.mem_filter.mp (Finset.min'_mem _ hx)).2, hq_eq ▸ hfq_eq⟩
      · rw [dif_neg hx] at hf
        by_cases hy : (ySet v).Nonempty
        · rw [dif_pos hy] at hf; dsimp only [colU, colX] at hf; cases hf
        · rw [dif_neg hy] at hf; dsimp only [colU, colX] at hf; cases hf
  -- Special colour set and (r+1)-coordinate projections
  let specU : Finset C' := (Finset.univ ×ˢ G.spec).image fun pa => colU pa
  let specX : Finset C' := (Finset.univ ×ˢ G.spec).image fun pa => colX pa
  let spec' : Finset C' := specU ∪ specX
  have hdisj : Disjoint specU specX := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
    dsimp only [colU, colX] at heq; cases heq
  have hcardSpec' : spec'.card = 2 * M * g := by
    rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj h),
        Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj h)),
        Finset.card_product, Finset.card_univ, hcardP, G.cardSpec]
    ring
  let proj' : ∀ c : C', c ∈ spec' → Fin (r + 1) → V' := fun c =>
    Sum.rec
      (fun pa hc =>
        have ha : pa.2 ∈ G.spec := by
          rcases Finset.mem_union.mp hc with h1 | h2
          · obtain ⟨⟨_, a'⟩, hpa, heq⟩ := Finset.mem_image.mp h1
            have ha_eq : a' = pa.2 := congrArg Prod.snd (Sum.inl.inj heq)
            exact ha_eq ▸ (Finset.mem_product.mp hpa).2
          · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
            dsimp only [colX] at heq; cases heq
        Fin.cons (Sum.inr (Sum.inr (pa.1, ⟨pa.2, ha⟩))) (fun t => Sum.inl (pa.1, G.proj pa.2 ha t)))
      (Sum.rec
        (fun pa hc =>
          have ha : pa.2 ∈ G.spec := by
            rcases Finset.mem_union.mp hc with h1 | h2
            · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h1
              dsimp only [colU] at heq; cases heq
            · obtain ⟨⟨_, a'⟩, hpa, heq⟩ := Finset.mem_image.mp h2
              have ha_eq : a' = pa.2 := congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj heq))
              exact ha_eq ▸ (Finset.mem_product.mp hpa).2
          Fin.cons (Sum.inr (Sum.inr (pa.1, ⟨pa.2, ha⟩))) (fun t => Sum.inr (Sum.inl (pa.1, G.proj pa.2 ha t))))
        (fun _ hc =>
          False.elim (by
            rcases Finset.mem_union.mp hc with h1 | h2
            · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h1; dsimp only [colU] at heq; cases heq
            · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2; dsimp only [colX] at heq; cases heq)))
      c
  refine {
    V := V'
    finV := inferInstance
    decV := inferInstance
    cardV := hcardV'
    C := C'
    finC := inferInstance
    decC := inferInstance
    cardC := hcardC'
    f := f'
    sumFree := ?_
    spec := spec'
    cardSpec := hcardSpec'
    proj := proj'
    hit := ?_
  }
  · -- Sum-freeness of f'
    let Triple (c : C') (v1 v2 v3 : V' → ZMod 2) : Prop :=
      v1 ≠ 0 ∧ v2 ≠ 0 ∧ v3 ≠ 0 ∧ v1 + v2 + v3 = 0 ∧ f' v1 = c ∧ f' v2 = c ∧ f' v3 = c
    have hsym12 : ∀ c a b d, Triple c a b d → Triple c b a d := by
      intro c a b d ⟨ha, hb, hd, hsum, hfa, hfb, hfd⟩
      exact ⟨hb, ha, hd, by rw [add_comm b a]; exact hsum, hfb, hfa, hfd⟩
    have hsym23 : ∀ c a b d, Triple c a b d → Triple c a d b := by
      intro c a b d ⟨ha, hb, hd, hsum, hfa, hfb, hfd⟩
      exact ⟨ha, hd, hb, by rw [add_assoc, add_comm d b, ← add_assoc]; exact hsum, hfa, hfd, hfb⟩
    intro v1 v2 v3 hv1 hv2 hv3 hsum ⟨hf12, hf23⟩
    have htr : Triple (f' v1) v1 v2 v3 := ⟨hv1, hv2, hv3, hsum, rfl, hf12.symm, (hf12.trans hf23).symm⟩
    match hc : f' v1 with
    | Sum.inl i =>
      -- Colour U_i
      rw [hc] at htr
      let isZeroU (v : V' → ZMod 2) : Prop := uOf v = 0
      rcases count3_cases (Triple (colU i)) (hsym12 _) (hsym23 _) isZeroU v1 v2 v3 htr with
        ⟨hz1, hz2, hz3⟩ | ⟨a, b, d, hT, hz1, hz2, hnz3⟩ | ⟨a, b, d, hT, hz1, hnz2, hnz3⟩ | ⟨hnz1, hnz2, hnz3⟩
      · -- All 3 zero-u: all have y_i = 1
        have h1 := (hcase_U htr.1 htr.2.2.2.2.1).resolve_right (by rintro ⟨_, hne, _, _⟩; exact hne (congrFun hz1 i.1))
        have h2 := (hcase_U htr.2.1 htr.2.2.2.2.2.1).resolve_right (by rintro ⟨_, hne, _, _⟩; exact hne (congrFun hz2 i.1))
        have h3 := (hcase_U htr.2.2.1 htr.2.2.2.2.2.2).resolve_right (by rintro ⟨_, hne, _, _⟩; exact hne (congrFun hz3 i.1))
        exact z2_triple_not_all_one (htriple_y htr.2.2.2.1 i) ⟨h1.2.2.1, h2.2.2.1, h3.2.2.1⟩
      · -- Two zero-u force the third to be zero-u
        exact hnz3 (funext fun p => vec_third_zero (htriple_u hT.2.2.2.1 p) (congrFun hz1 p) (congrFun hz2 p))
      · -- Exactly one zero-u (a): b, d share u and x, agree on y after i, differ at i
        have ha := (hcase_U hT.1 hT.2.2.2.2.1).resolve_right (by rintro ⟨_, hne, _, _⟩; exact hne (congrFun hz1 i.1))
        have hb := (hcase_U hT.2.1 hT.2.2.2.2.2.1).resolve_left (by rintro ⟨hu0, _⟩; exact hnz2 hu0)
        have hd := (hcase_U hT.2.2.1 hT.2.2.2.2.2.2).resolve_left (by rintro ⟨hu0, _⟩; exact hnz3 hu0)
        have hxeq : ∀ p, xOf b p = xOf d p := fun p =>
          vec_eq_of_add_zero (by
            have hx := htriple_x hT.2.2.2.1 p
            rw [add_comm (xOf a p) (xOf b p), add_assoc, add_comm (xOf a p) (xOf d p), ← add_assoc] at hx
            exact hx)
            (congrFun ha.2.1 p)
        have hy_gt_eq : ∀ j : I, i < j → yOf b j = yOf d j := fun j hj =>
          z2_eq_of_third_zero (by
            have hy := htriple_y hT.2.2.2.1 j
            rw [add_comm (yOf a j) (yOf b j), add_assoc, add_comm (yOf a j) (yOf d j), ← add_assoc] at hy
            exact hy)
            (ha.2.2.2 j hj)
        have hy_i_ne : yOf b i ≠ yOf d i := by
          intro heq
          have hyi := htriple_y hT.2.2.2.1 i
          rw [heq, ha.2.2.1, add_assoc, z2_add_self, add_zero] at hyi
          exact absurd hyi (by decide)
        -- Both b, d compute the same w = pval i.2 (xOf b i.1)
        rcases hb.2.2.2 with ⟨hwb, hyb0⟩ | ⟨hwb, qb, hqb_gt, hqb_eq, hyb_eq⟩
        · rcases hd.2.2.2 with ⟨_, hyd0⟩ | ⟨hwd, _⟩
          · exact hy_i_ne (hyb0.trans hyd0.symm)
          · exact hwd (by rw [← hxeq i.1]; exact hwb)
        · rcases hd.2.2.2 with ⟨hwd, _⟩ | ⟨hwd, qd, hqd_gt, hqd_eq, hyd_eq⟩
          · exact hwb (by rw [hxeq i.1]; exact hwd)
          · have hSL_eq : lineSet b (lineOf i.1 (pval i.2 (xOf b i.1))) =
                lineSet d (lineOf i.1 (pval i.2 (xOf d i.1))) := by
              ext r; simp only [lineSet, Finset.mem_filter, Finset.mem_univ, true_and, hxeq]
            have hq_eq : qb = qd := by
              rw [hqb_eq, hqd_eq]; congr 1
            have hj_gt : i < (qd, G.f (xOf d qd)) := hlex_left i.2 _ (hq_eq ▸ hqb_gt)
            have hy_q_eq : yOf b (qb, G.f (xOf b qb)) = yOf d (qd, G.f (xOf d qd)) := by
              rw [hq_eq, hxeq qd]
              exact hy_gt_eq (qd, G.f (xOf d qd)) hj_gt
            exact hy_i_ne (hyb_eq.trans (hy_q_eq.trans hyd_eq.symm))
      · -- No zero-u: triple of colour i.2 at block i.1
        have h1 := (hcase_U htr.1 htr.2.2.2.2.1).resolve_left (by rintro ⟨hu0, _⟩; exact hnz1 hu0)
        have h2 := (hcase_U htr.2.1 htr.2.2.2.2.2.1).resolve_left (by rintro ⟨hu0, _⟩; exact hnz2 hu0)
        have h3 := (hcase_U htr.2.2.1 htr.2.2.2.2.2.2).resolve_left (by rintro ⟨hu0, _⟩; exact hnz3 hu0)
        exact G.sumFree _ _ _ h1.2.1 h2.2.1 h3.2.1 (htriple_u htr.2.2.2.1 i.1)
          ⟨h1.2.2.1.trans h2.2.2.1.symm, h2.2.2.1.trans h3.2.2.1.symm⟩
    | Sum.inr (Sum.inr ⟨ℓ, a⟩) =>
      -- Colour E_{ℓ,a}
      rw [hc] at htr
      let firstU (v : V' → ZMod 2) : P :=
        if h : (Finset.univ.filter fun p : P => uOf v p ≠ 0).Nonempty
        then (Finset.univ.filter fun p : P => uOf v p ≠ 0).min' h
        else idxP.symm ⟨0, by simp [M, L]⟩
      obtain ⟨vA, vB, vC, hT, hAB, hBC⟩ := sort3_sym (Triple (colE ℓ a)) (hsym12 _) (hsym23 _) firstU v1 v2 v3 htr
      obtain ⟨pA, hAl, hAnz, hAf, hAon, hAx, hAmax⟩ := hcase_E hT.2.2.2.2.1
      obtain ⟨pB, hBl, hBnz, hBf, hBon, hBx, hBmax⟩ := hcase_E hT.2.2.2.2.2.1
      obtain ⟨pC, hCl, hCnz, hCf, hCon, hCx, hCmax⟩ := hcase_E hT.2.2.2.2.2.2
      have hfU_eq : ∀ {v p}, (∀ r, r < p → uOf v r = 0) → uOf v p ≠ 0 → firstU v = p := by
        intro v p hlt hnz
        have hne : (Finset.univ.filter fun r : P => uOf v r ≠ 0).Nonempty :=
          ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩⟩
        simp only [firstU, dif_pos hne]
        refine le_antisymm (Finset.min'_le _ p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)) ?_
        by_contra hlt'
        have hm := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
        exact hm (hlt _ (lt_of_not_ge hlt'))
      rw [hfU_eq hAl hAnz, hfU_eq hBl hBnz] at hAB
      rw [hfU_eq hBl hBnz, hfU_eq hCl hCnz] at hBC
      rcases lt_or_eq_of_le hAB with hltAB | rfl
      · exact hAnz (vec_third_zero (by rw [add_assoc, add_comm (uOf vC pA), ← add_assoc, add_comm (uOf vB pA)]; exact htriple_u hT.2.2.2.1 pA)
          (hBl pA hltAB) (hCl pA (lt_of_lt_of_le hltAB hBC)))
      · rcases lt_or_eq_of_le hBC with hltBC | rfl
        · exact hCx (vec_third_zero (htriple_x hT.2.2.2.1 pC)
            (hAmax pC hCon hltBC) (hBmax pC hCon hltBC))
        · exact G.sumFree _ _ _ hAnz hBnz hCnz (htriple_u hT.2.2.2.1 pA)
            ⟨hAf.trans hBf.symm, hBf.trans hCf.symm⟩
    | Sum.inr (Sum.inl j) =>
      -- Colour X_j
      rw [hc] at htr
      let isEarly (v : V' → ZMod 2) : Prop :=
        (∃ p : P, (∀ r : P, r < p → uOf v r = 0) ∧ uOf v p ≠ 0 ∧ j ≤ (p, G.f (uOf v p))) ∧
          pval j.2 (xOf v j.1) = 0 ∧ yOf v j = 1 ∧
          ∀ j' : I, j' < j → ¬ (pval j'.2 (xOf v j'.1) = 0 ∧ yOf v j' = 1)
      have hnonEarly : ∀ {v}, f' v = colX j → ¬ isEarly v →
          xOf v j.1 ≠ 0 ∧ G.f (xOf v j.1) = j.2 ∧
          ((uOf v = 0) ∨ ∃ p : P, (∀ r, r < p → uOf v r = 0) ∧ uOf v p ≠ 0 ∧ p < j.1 ∧
            pval (G.f (uOf v p)) (xOf v p) ≠ 0 ∧
            onLine (lineOf p (pval (G.f (uOf v p)) (xOf v p))) j.1 ∧
            yOf v (p, G.f (uOf v p)) ≠ yOf v j) := by
        intro v hfv hne
        rcases hcase_X hfv with he | hb1 | hl
        · exact (hne he).elim
        · exact ⟨hb1.2.1, hb1.2.2, Or.inl hb1.1⟩
        · obtain ⟨p, hlt, hnz, hpq, hwp, hon, hxnz, hfx, hyne⟩ := hl
          exact ⟨hxnz, hfx, Or.inr ⟨p, hlt, hnz, hpq, hwp, hon, hyne⟩⟩
      rcases count3_cases (Triple (colX j)) (hsym12 _) (hsym23 _) isEarly v1 v2 v3 htr with
        ⟨he1, he2, he3⟩ | ⟨a, b, d, hT, he1, he2, hnd⟩ | ⟨a, b, d, hT, he1, hnb, hnd⟩ | ⟨hn1, hn2, hn3⟩
      · -- 3 early: all have y_j = 1
        exact z2_triple_not_all_one (htriple_y htr.2.2.2.1 j) ⟨he1.2.2.1, he2.2.2.1, he3.2.2.1⟩
      · -- 2 early (a, b), 1 non-early (d): pval j.2 (xOf d j.1) = 0 contradicts G.hit
        have hd := hnonEarly hT.2.2.2.2.2.2 hnd
        have hp0 : pval j.2 (xOf d j.1) = 0 :=
          vec_third_zero (htriple_p hT.2.2.2.1 j.2 j.1) he1.2.1 he2.2.1
        have hspec : j.2 ∈ G.spec := hyOf_mem_spec a j he1.2.2.1
        apply G.hit (xOf d j.1) hd.1 j.2 hspec hd.2.1
        dsimp [pval] at hp0
        rw [dif_pos hspec] at hp0
        exact hp0
      · -- 1 early (a), 2 non-early (b, d)
        have hb := hnonEarly hT.2.2.2.2.2.1 hnb
        have hd := hnonEarly hT.2.2.2.2.2.2 hnd
        obtain ⟨pa, hal, hanz, hja⟩ := he1.1
        have hqa : j.1 ≤ pa := hlex_fst_le hja
        have hu_eq_lt : ∀ r : P, r < j.1 → uOf b r = uOf d r := fun r hr =>
          vec_eq_of_add_zero (by
            have hu := htriple_u hT.2.2.2.1 r
            rw [add_comm (uOf a r) (uOf b r), add_assoc, add_comm (uOf a r) (uOf d r), ← add_assoc] at hu
            exact hu)
            (hal r (lt_of_lt_of_le hr hqa))
        rcases hb.2.2 with hbu0 | ⟨pb, hbl, hbnz, hpbq, hwb, honb, hyneb⟩
        · rcases hd.2.2 with hdu0 | ⟨pd, _, hdnz, hpdq, _⟩
          · exact hanz (vec_third_zero (by
              have hu := htriple_u hT.2.2.2.1 pa
              rw [add_comm (uOf a pa) (uOf b pa), add_assoc, add_comm (uOf a pa) (uOf d pa), ← add_assoc] at hu
              exact hu) (congrFun hbu0 pa) (congrFun hdu0 pa))
          · exact hdnz ((hu_eq_lt pd hpdq).symm.trans (congrFun hbu0 pd))
        · rcases hd.2.2 with hdu0 | ⟨pd, hdl, hdnz, hpdq, hwd, hond, hyned⟩
          · exact hbnz ((hu_eq_lt pb hpbq).trans (congrFun hdu0 pb))
          · have hp_eq : pb = pd := by
              rcases lt_trichotomy pb pd with hlt | rfl | hgt
              · exact (hbnz ((hu_eq_lt pb hpbq).trans (hdl pb hlt))).elim
              · rfl
              · exact (hdnz ((hu_eq_lt pd hpdq).symm.trans (hbl pd hgt))).elim
            subst hp_eq
            have hup_eq : uOf b pb = uOf d pb := hu_eq_lt pb hpbq
            set a0 := G.f (uOf b pb)
            have hfa_eq : G.f (uOf d pb) = a0 := by rw [← hup_eq]
            rw [hfa_eq] at hwd hond hyned
            have hw_eq : pval a0 (xOf b pb) = pval a0 (xOf d pb) :=
              hdir_unique2 (ne_of_lt hpbq) honb hond
            have hpa0 : pval a0 (xOf a pb) = 0 := by
              have hp3 := htriple_p hT.2.2.2.1 a0 pb
              rw [hw_eq] at hp3
              have hself : pval a0 (xOf d pb) + pval a0 (xOf d pb) = 0 := by
                funext t; exact z2_add_self _
              rw [add_assoc, hself, add_zero] at hp3
              exact hp3
            have hya_eq : yOf a (pb, a0) = 1 :=
              z2_one_of_two_ne
                (by
                  have hy := htriple_y hT.2.2.2.1 (pb, a0)
                  rw [add_comm (yOf a (pb, a0)) (yOf b (pb, a0)), add_assoc,
                      add_comm (yOf a (pb, a0)) (yOf d (pb, a0)), ← add_assoc] at hy
                  exact hy)
                (by
                  have hy := htriple_y hT.2.2.2.1 j
                  rw [add_comm (yOf a j) (yOf b j), add_assoc,
                      add_comm (yOf a j) (yOf d j), ← add_assoc] at hy
                  exact hy)
                hyneb hyned he1.2.2.1
            have hi_lt_j : (pb, a0) < j := hlex_left a0 j.2 hpbq
            exact he1.2.2.2 (pb, a0) hi_lt_j ⟨hpa0, hya_eq⟩
      · -- 0 early: triple of colour j.2 at block j.1
        have h1 := hnonEarly htr.2.2.2.2.1 hn1
        have h2 := hnonEarly htr.2.2.2.2.2.1 hn2
        have h3 := hnonEarly htr.2.2.2.2.2.2 hn3
        exact G.sumFree _ _ _ h1.1 h2.1 h3.1 (htriple_x htr.2.2.2.1 j.1)
          ⟨h1.2.1.trans h2.2.1.symm, h2.2.1.trans h3.2.1.symm⟩
  · -- Projection hit property
    intro v hv c hc hfv h0
    match c with
    | Sum.inl (p, a) =>
      have ha : a ∈ G.spec := by
        rcases Finset.mem_union.mp hc with h1 | h2
        · obtain ⟨⟨_, a'⟩, hpa, heq⟩ := Finset.mem_image.mp h1
          have ha' : a' = a := congrArg Prod.snd (Sum.inl.inj heq)
          exact ha' ▸ (Finset.mem_product.mp hpa).2
        · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2; simp [colX] at heq
      have hy0 : yOf v (p, a) = 0 := by
        have := congrFun h0 0
        dsimp [proj', yOf] at this ⊢
        rw [dif_pos ha]; exact this
      have hp0 : (fun t => uOf v p (G.proj a ha t)) = 0 := by
        funext t
        have := congrFun h0 t.succ
        simpa [proj', uOf] using this
      rcases hcase_U hv hfv with ⟨_, _, hy1, _⟩ | ⟨_, hunz, huf, _⟩
      · rw [hy0] at hy1; exact absurd hy1 (by decide)
      · exact G.hit (uOf v p) hunz a ha huf hp0
    | Sum.inr (Sum.inl (p, a)) =>
      have ha : a ∈ G.spec := by
        rcases Finset.mem_union.mp hc with h1 | h2
        · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h1; simp [colU] at heq
        · obtain ⟨⟨_, a'⟩, hpa, heq⟩ := Finset.mem_image.mp h2
          have ha' : a' = a := congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj heq))
          exact ha' ▸ (Finset.mem_product.mp hpa).2
      have hy0 : yOf v (p, a) = 0 := by
        have := congrFun h0 0
        dsimp [proj', yOf] at this ⊢
        rw [dif_pos ha]; exact this
      have hp0 : (fun t => xOf v p (G.proj a ha t)) = 0 := by
        funext t
        have := congrFun h0 t.succ
        simpa [proj', xOf] using this
      rcases hcase_X hfv with ⟨_, _, hy1, _⟩ | ⟨_, hxnz, hxf⟩ | ⟨_, _, _, _, _, _, hxnz, hxf, _⟩
      · rw [hy0] at hy1; exact absurd hy1 (by decide)
      · exact G.hit (xOf v p) hxnz a ha hxf hp0
      · exact G.hit (xOf v p) hxnz a ha hxf hp0
    | Sum.inr (Sum.inr _) =>
      rcases Finset.mem_union.mp hc with h1 | h2
      · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h1; simp [colU] at heq
      · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2; simp [colX] at heq
        exact nomatch heq

/-- Iterating `step` `t` times with fixed `s ≥ 1` produces a `Good m k g r` with
`2 * m = (2 + t) * g`, `2 ^ (s + 1) * k ≤ (2 ^ (s + 1) + t) * g`, `g ≥ 1`, `m ≥ 1`, `k ≥ 1`. -/
private lemma exists_good_iter (s : ℕ) (hs : 1 ≤ s) (t : ℕ) :
    ∃ m k g r : ℕ, 1 ≤ g ∧ 1 ≤ m ∧ 1 ≤ k ∧
      2 * m = (2 + t) * g ∧
      2 ^ (s + 1) * k ≤ (2 ^ (s + 1) + t) * g ∧
      Nonempty (Good m k g r) := by
  induction t with
  | zero =>
    exact ⟨1, 1, 1, 1, le_rfl, le_rfl, le_rfl, by ring, by simp, ⟨baseGood⟩⟩
  | succ t ih =>
    obtain ⟨m, k, g, r, hg, hm, hk, hmg, hkg, ⟨G⟩⟩ := ih
    let L := 2 ^ (r + s)
    let M := L ^ 2
    have hL : 1 ≤ L := Nat.one_le_pow _ _ (by omega)
    have hM : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
    have h2rL : 2 ^ s * (2 ^ r * L) = M := by
      dsimp [M, L]
      rw [sq, show r + s = s + r by omega, pow_add]
      ring
    have hk' : 1 ≤ 2 * M * k + 2 ^ r * L * g := by
      have : 1 ≤ 2 * M * k := by nlinarith
      omega
    refine ⟨M * (2 * m + g), 2 * M * k + 2 ^ r * L * g, 2 * M * g, r + 1,
      by nlinarith, by nlinarith, hk', ?_, ?_, ⟨step G s (by omega)⟩⟩
    · calc 2 * (M * (2 * m + g)) = M * (2 * (2 * m) + 2 * g) := by ring
        _ = M * (2 * ((2 + t) * g) + 2 * g) := by rw [hmg]
        _ = (2 + (t + 1)) * (2 * M * g) := by ring
    · calc 2 ^ (s + 1) * (2 * M * k + 2 ^ r * L * g)
          = 2 * M * (2 ^ (s + 1) * k) + 2 * (2 ^ s * (2 ^ r * L)) * g := by
            rw [pow_succ]; ring
        _ = 2 * M * (2 ^ (s + 1) * k) + 2 * M * g := by rw [h2rL]
        _ ≤ 2 * M * ((2 ^ (s + 1) + t) * g) + 2 * M * g := by
            gcongr
        _ = (2 ^ (s + 1) + (t + 1)) * (2 * M * g) := by ring

end BinaryStep

section Transfer

/-- Balanced base-`D` digits for `D = 3 * B - 1`, in `[-(B - 1), 2 * B - 1]`. -/
private def digit (B : ℕ) (x : ℤ) : ℕ → ℤ
  | 0 => ((x + (B - 1 : ℤ)) % (3 * B - 1 : ℤ)) - (B - 1 : ℤ)
  | i + 1 =>
    let d0 := ((x + (B - 1 : ℤ)) % (3 * B - 1 : ℤ)) - (B - 1 : ℤ)
    digit B ((x - d0) / (3 * B - 1 : ℤ)) i

private lemma digit_bounds {B : ℕ} (hB : 1 ≤ B) (x : ℤ) (i : ℕ) :
    -(B - 1 : ℤ) ≤ digit B x i ∧ digit B x i ≤ 2 * B - 1 := by
  induction i generalizing x with
  | zero =>
    have hD : (0 : ℤ) < 3 * B - 1 := by omega
    have h1 := Int.emod_nonneg (x + (B - 1 : ℤ)) hD.ne'
    have h2 := Int.emod_lt_of_pos (x + (B - 1 : ℤ)) hD
    dsimp [digit]
    omega
  | succ i ih =>
    exact ih _

private lemma digit_zero_dvd {B : ℕ} (hB : 1 ≤ B) (x : ℤ) :
    (3 * B - 1 : ℤ) ∣ x - digit B x 0 := by
  have hD : (0 : ℤ) < 3 * B - 1 := by omega
  dsimp [digit]
  have hmod : (x + (B - 1 : ℤ)) % (3 * B - 1 : ℤ) ≡ x + (B - 1 : ℤ) [ZMOD (3 * B - 1 : ℤ)] :=
    Int.mod_modEq _ _
  have h := Int.ModEq.dvd hmod.symm
  have hneg : (3 * B - 1 : ℤ) ∣ -(((x + (B - 1 : ℤ)) % (3 * B - 1 : ℤ)) - (x + (B - 1 : ℤ))) :=
    dvd_neg.mpr h
  convert hneg using 1
  ring

private lemma digit_sum_mod {B : ℕ} (hB : 1 ≤ B) (m : ℕ) (x : ℤ) :
    ((3 * B - 1 : ℤ) ^ m) ∣ x - ∑ i ∈ Finset.range m, digit B x i * (3 * B - 1 : ℤ) ^ i := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    let D : ℤ := 3 * B - 1
    let d0 := digit B x 0
    have hdvd0 : D ∣ x - d0 := digit_zero_dvd hB x
    let q := (x - d0) / D
    have hx_eq : x = d0 + D * q := by
      have := Int.mul_ediv_cancel' hdvd0
      linarith
    have hrec := ih q
    have hsum : ∑ i ∈ Finset.range (m + 1), digit B x i * D ^ i =
        d0 + D * ∑ i ∈ Finset.range m, digit B q i * D ^ i := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_zero, mul_one, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hd : digit B x (i + 1) = digit B q i := rfl
      rw [hd, pow_succ']
      ring
    change D ^ (m + 1) ∣ x - ∑ i ∈ Finset.range (m + 1), digit B x i * D ^ i
    rw [hsum, hx_eq]
    have hfact : d0 + D * q - (d0 + D * ∑ i ∈ Finset.range m, digit B q i * D ^ i) =
        D * (q - ∑ i ∈ Finset.range m, digit B q i * D ^ i) := by ring
    rw [hfact, pow_succ']
    exact mul_dvd_mul_left D hrec

/-- Balanced base-`D` transfer from `𝔽₂^m \ {0}` (with `t` colours) to `{1, ..., D^m - 1}`
(with `m + h * t` colours). -/
private lemma transfer {m t h : ℕ} (_hm : 1 ≤ m) (_ht : 1 ≤ t) (hh : 1 ≤ h)
    (f : (Fin m → ZMod 2) → Fin t)
    (hsf : ∀ v1 v2 v3 : Fin m → ZMod 2, v1 ≠ 0 → v2 ≠ 0 → v3 ≠ 0 →
      v1 + v2 + v3 = 0 → ¬ (f v1 = f v2 ∧ f v2 = f v3)) :
    ∃ χ : Fin ((3 * 2 ^ h - 1) ^ m - 1) → Fin (m + h * t), ¬ Erdos483.HasTriple χ := by
  classical
  let B : ℕ := 2 ^ h
  have hB : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
  let D : ℕ := 3 * B - 1
  have hD_pos : 0 < D := by omega
  have hD_int : (D : ℤ) = 3 * B - 1 := by omega
  let N : ℕ := D ^ m - 1
  have hDm_pos : 0 < D ^ m := Nat.pow_pos hD_pos
  -- Nonzero digit vector for every x in {1, ..., N}
  have hnz_dig : ∀ x : Fin N, ∃ i : Fin m, digit B (x.val + 1 : ℤ) i.val ≠ 0 := by
    intro x
    by_contra hall
    push Not at hall
    have hsum0 : ∑ i ∈ Finset.range m, digit B (x.val + 1 : ℤ) i * (3 * B - 1 : ℤ) ^ i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [hall ⟨i, Finset.mem_range.mp hi⟩, zero_mul]
    have hdvd := digit_sum_mod hB m (x.val + 1 : ℤ)
    rw [hsum0, sub_zero, ← hD_int] at hdvd
    have hpos : (0 : ℤ) < x.val + 1 := by omega
    have hlt : (x.val + 1 : ℤ) < (D : ℤ) ^ m := by
      have : x.val + 1 < D ^ m := by have := x.isLt; omega
      exact_mod_cast this
    have hle := Int.le_of_dvd hpos hdvd
    omega
  -- For any nonzero integer vector with |d_i| < 2^h, maximum j < h with 2^j | d_i for all i
  let maxExp (d : Fin m → ℤ) : ℕ :=
    ((Finset.range h).filter fun j => ∀ i : Fin m, ((2 : ℤ) ^ j) ∣ d i).max'
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hh, fun _ => by simp⟩⟩
  have hmaxExp_lt : ∀ d, maxExp d < h := fun d =>
    Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ _)).1
  have hmaxExp_dvd : ∀ d i, ((2 : ℤ) ^ maxExp d) ∣ d i := by
    intro d i
    have hm : maxExp d ∈ (Finset.range h).filter (fun j => ∀ i : Fin m, ((2 : ℤ) ^ j) ∣ d i) :=
      Finset.max'_mem _ _
    exact (Finset.mem_filter.mp hm).2 i
  have hmaxExp_odd : ∀ d, (∃ i : Fin m, d i ≠ 0) → (∀ i : Fin m, |d i| < (2 : ℤ) ^ h) →
      ∃ i : Fin m, ¬ (2 : ℤ) ∣ (d i / (2 : ℤ) ^ maxExp d) := by
    intro d ⟨i0, hi0⟩ hbd
    by_contra hall
    push Not at hall
    have hnext_dvd : ∀ i : Fin m, ((2 : ℤ) ^ (maxExp d + 1)) ∣ d i := by
      intro i
      have hd1 := hmaxExp_dvd d i
      have hd2 := hall i
      rw [pow_succ']
      calc (2 : ℤ) * (2 : ℤ) ^ maxExp d ∣ (2 : ℤ) ^ maxExp d * (2 : ℤ) := by rw [mul_comm]
        _ ∣ d i := by
          obtain ⟨k, hk⟩ := hd2
          have := Int.mul_ediv_cancel' hd1
          exact ⟨k, by rw [← this, hk]; ring⟩
    by_cases hlt : maxExp d + 1 < h
    · have hle : maxExp d + 1 ≤ maxExp d :=
        Finset.le_max' _ (maxExp d + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hnext_dvd⟩)
      omega
    · have hge : h ≤ maxExp d + 1 := by omega
      have hpow_le : (2 : ℤ) ^ h ≤ (2 : ℤ) ^ (maxExp d + 1) := by
        exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge
      have hdiv := hnext_dvd i0
      have hpos : (0 : ℤ) < |d i0| := abs_pos.mpr hi0
      have hdiv_abs : ((2 : ℤ) ^ (maxExp d + 1)) ∣ |d i0| := by
        rcases le_or_gt 0 (d i0) with hs | hs
        · rwa [abs_of_nonneg hs]
        · rw [abs_of_neg hs]; exact dvd_neg.mpr hdiv
      have := Int.le_of_dvd hpos hdiv_abs
      have := hbd i0
      omega
  -- Colouring into Fin m ⊕ (Fin h × Fin t)
  let colSum (x : Fin N) : Fin m ⊕ (Fin h × Fin t) :=
    let d : Fin m → ℤ := fun i => digit B (x.val + 1 : ℤ) i.val
    let big := Finset.univ.filter fun i : Fin m => (B : ℤ) ≤ d i
    if hbig : big.Nonempty then
      Sum.inl (big.min' hbig)
    else
      let j := maxExp d
      let v : Fin m → ZMod 2 := fun i => ((d i / (2 : ℤ) ^ j : ℤ) : ZMod 2)
      Sum.inr (⟨j, hmaxExp_lt d⟩, f v)
  have hcol_equiv : (Fin m ⊕ (Fin h × Fin t)) ≃ Fin (m + h * t) :=
    (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
  refine ⟨fun x => hcol_equiv (colSum x), ?_⟩
  rintro ⟨a, b, c, hsum, hab, hbc⟩
  have hab' : colSum a = colSum b := hcol_equiv.injective hab
  have hbc' : colSum b = colSum c := hcol_equiv.injective hbc
  let da : Fin m → ℤ := fun i => digit B (a.val + 1 : ℤ) i.val
  let db : Fin m → ℤ := fun i => digit B (b.val + 1 : ℤ) i.val
  let dc : Fin m → ℤ := fun i => digit B (c.val + 1 : ℤ) i.val
  have hcong : ((D : ℤ) ^ m) ∣ ∑ i ∈ Finset.range m,
      (digit B (a.val + 1 : ℤ) i + digit B (b.val + 1 : ℤ) i - digit B (c.val + 1 : ℤ) i) * (D : ℤ) ^ i := by
    have ha_mod := digit_sum_mod hB m (a.val + 1 : ℤ)
    have hb_mod := digit_sum_mod hB m (b.val + 1 : ℤ)
    have hc_mod := digit_sum_mod hB m (c.val + 1 : ℤ)
    rw [← hD_int] at ha_mod hb_mod hc_mod
    have hcomb := dvd_sub (dvd_add ha_mod hb_mod) hc_mod
    have habc : ((a.val + 1 : ℤ) + (b.val + 1 : ℤ) - (c.val + 1 : ℤ)) = 0 := by
      have : (a.val + 1 : ℤ) + (b.val + 1 : ℤ) = (c.val + 1 : ℤ) := by exact_mod_cast hsum
      omega
    have heq : ((a.val + 1 : ℤ) - ∑ i ∈ Finset.range m, digit B (a.val + 1 : ℤ) i * (D : ℤ) ^ i) +
        ((b.val + 1 : ℤ) - ∑ i ∈ Finset.range m, digit B (b.val + 1 : ℤ) i * (D : ℤ) ^ i) -
        ((c.val + 1 : ℤ) - ∑ i ∈ Finset.range m, digit B (c.val + 1 : ℤ) i * (D : ℤ) ^ i) =
        -(∑ i ∈ Finset.range m, (digit B (a.val + 1 : ℤ) i + digit B (b.val + 1 : ℤ) i - digit B (c.val + 1 : ℤ) i) * (D : ℤ) ^ i) := by
      have h1 : ∑ i ∈ Finset.range m, (digit B (a.val + 1 : ℤ) i + digit B (b.val + 1 : ℤ) i - digit B (c.val + 1 : ℤ) i) * (D : ℤ) ^ i =
          (∑ i ∈ Finset.range m, digit B (a.val + 1 : ℤ) i * (D : ℤ) ^ i) +
          (∑ i ∈ Finset.range m, digit B (b.val + 1 : ℤ) i * (D : ℤ) ^ i) -
          (∑ i ∈ Finset.range m, digit B (c.val + 1 : ℤ) i * (D : ℤ) ^ i) := by
        simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [h1]
      linarith
    rw [heq] at hcomb
    exact dvd_neg.mp hcomb
  -- Key step: if digits agree in sum for all r < k < m, then D | (da_k + db_k - dc_k)
  have hdvd_at : ∀ k : ℕ, k < m →
      (∀ r : ℕ, r < k → digit B (a.val + 1 : ℤ) r + digit B (b.val + 1 : ℤ) r - digit B (c.val + 1 : ℤ) r = 0) →
      (D : ℤ) ∣ digit B (a.val + 1 : ℤ) k + digit B (b.val + 1 : ℤ) k - digit B (c.val + 1 : ℤ) k := by
    intro k hk hprev
    let gseq (i : ℕ) : ℤ := digit B (a.val + 1 : ℤ) i + digit B (b.val + 1 : ℤ) i - digit B (c.val + 1 : ℤ) i
    have hsplit : (D : ℤ) ^ (k + 1) ∣ ∑ i ∈ Finset.range m, gseq i * (D : ℤ) ^ i :=
      dvd_trans (pow_dvd_pow (D : ℤ) hk) hcong
    have hsum_eq : ∑ i ∈ Finset.range m, gseq i * (D : ℤ) ^ i =
        gseq k * (D : ℤ) ^ k + (D : ℤ) ^ (k + 1) * ∑ i ∈ Finset.Ico (k + 1) m, gseq i * (D : ℤ) ^ (i - (k + 1)) := by
      have h1 : ∑ i ∈ Finset.range m, gseq i * (D : ℤ) ^ i =
          (∑ i ∈ Finset.range (k + 1), gseq i * (D : ℤ) ^ i) +
          (∑ i ∈ Finset.Ico (k + 1) m, gseq i * (D : ℤ) ^ i) := by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun i hi1 hi2 => by
          have := Finset.mem_range.mp hi1
          have := (Finset.mem_Ico.mp hi2).1
          omega)]
        congr 1; ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [h1, Finset.sum_range_succ]
      have h0 : ∑ i ∈ Finset.range k, gseq i * (D : ℤ) ^ i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          change (digit B (a.val + 1 : ℤ) i + digit B (b.val + 1 : ℤ) i - digit B (c.val + 1 : ℤ) i) * (D : ℤ) ^ i = 0
          rw [hprev i (Finset.mem_range.mp hi), zero_mul]
      rw [h0, zero_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : k + 1 ≤ i := (Finset.mem_Ico.mp hi).1
      rw [show (D : ℤ) ^ i = (D : ℤ) ^ (k + 1) * (D : ℤ) ^ (i - (k + 1)) by
        rw [← pow_add, Nat.add_sub_cancel' hik]]
      ring
    rw [hsum_eq] at hsplit
    have hterm : (D : ℤ) ^ (k + 1) ∣ gseq k * (D : ℤ) ^ k :=
      (dvd_add_left ⟨_, rfl⟩).mp hsplit
    rw [pow_succ'] at hterm
    have hpos : (D : ℤ) ^ k ≠ 0 := pow_ne_zero _ (by omega)
    exact (mul_dvd_mul_iff_right hpos).mp (by simpa [mul_comm] using hterm)
  -- Helper: strong induction showing digits balance at all r < k when da_r, db_r, dc_r < B
  have hbal_lt : ∀ k : ℕ, k ≤ m →
      (∀ r : ℕ, r < k →
        digit B (a.val + 1 : ℤ) r < B ∧ digit B (b.val + 1 : ℤ) r < B ∧ digit B (c.val + 1 : ℤ) r < B) →
      ∀ r : ℕ, r < k →
        digit B (a.val + 1 : ℤ) r + digit B (b.val + 1 : ℤ) r - digit B (c.val + 1 : ℤ) r = 0 := by
    intro k hk hlt r hr
    induction r using Nat.strongRecOn with
    | ind r ih =>
      have hdvd := hdvd_at r (lt_of_lt_of_le hr hk) (fun j hj => ih j hj (lt_trans hj hr))
      have ⟨ha1, _⟩ := digit_bounds hB (a.val + 1 : ℤ) r
      have ⟨hb1, _⟩ := digit_bounds hB (b.val + 1 : ℤ) r
      have ⟨hc1, _⟩ := digit_bounds hB (c.val + 1 : ℤ) r
      have ⟨ha2, hb2, hc2⟩ := hlt r hr
      have habs : |digit B (a.val + 1 : ℤ) r + digit B (b.val + 1 : ℤ) r - digit B (c.val + 1 : ℤ) r| < (D : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      by_contra hne
      have hdvd_abs : (D : ℤ) ∣ |digit B (a.val + 1 : ℤ) r + digit B (b.val + 1 : ℤ) r - digit B (c.val + 1 : ℤ) r| := by
        rcases le_or_gt 0 (digit B (a.val + 1 : ℤ) r + digit B (b.val + 1 : ℤ) r - digit B (c.val + 1 : ℤ) r) with hs | hs
        · rwa [abs_of_nonneg hs]
        · rw [abs_of_neg hs]; exact dvd_neg.mpr hdvd
      have := Int.le_of_dvd (abs_pos.mpr hne) hdvd_abs
      omega
  match hca : colSum a with
  | Sum.inl i =>
    have hcb : colSum b = Sum.inl i := hab'.symm.trans hca
    have hcc : colSum c = Sum.inl i := hbc'.symm.trans hcb
    have hbig : ∀ x : Fin N, colSum x = Sum.inl i →
        (B : ℤ) ≤ digit B (x.val + 1 : ℤ) i.val ∧
        ∀ r : ℕ, r < i.val → digit B (x.val + 1 : ℤ) r < B := by
      intro x hx
      dsimp only [colSum] at hx
      let big : Finset (Fin m) := Finset.univ.filter fun k : Fin m => (B : ℤ) ≤ digit B (x.val + 1 : ℤ) k.val
      change (if hbig : big.Nonempty then Sum.inl (big.min' hbig) else _) = Sum.inl i at hx
      by_cases hne : big.Nonempty
      · rw [dif_pos hne] at hx
        have hi_eq : big.min' hne = i := Sum.inl.inj hx
        constructor
        · rw [← hi_eq]; exact (Finset.mem_filter.mp (Finset.min'_mem big hne)).2
        · intro r hr
          by_contra hge
          have hle : big.min' hne ≤ ⟨r, lt_trans hr i.isLt⟩ :=
            Finset.min'_le big ⟨r, lt_trans hr i.isLt⟩
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩)
          rw [hi_eq] at hle
          exact not_lt_of_ge hle hr
      · rw [dif_neg hne] at hx; cases hx
    have ⟨ha_ge, ha_lt⟩ := hbig a hca
    have ⟨hb_ge, hb_lt⟩ := hbig b hcb
    have ⟨hc_ge, hc_lt⟩ := hbig c hcc
    have hprev := hbal_lt i.val (le_of_lt i.isLt) (fun r hr => ⟨ha_lt r hr, hb_lt r hr, hc_lt r hr⟩)
    have hdvd := hdvd_at i.val i.isLt hprev
    have ⟨_, ha_hi⟩ := digit_bounds hB (a.val + 1 : ℤ) i.val
    have ⟨_, hb_hi⟩ := digit_bounds hB (b.val + 1 : ℤ) i.val
    have ⟨_, hc_hi⟩ := digit_bounds hB (c.val + 1 : ℤ) i.val
    have hpos : (0 : ℤ) < digit B (a.val + 1 : ℤ) i.val + digit B (b.val + 1 : ℤ) i.val - digit B (c.val + 1 : ℤ) i.val := by omega
    have hlt : digit B (a.val + 1 : ℤ) i.val + digit B (b.val + 1 : ℤ) i.val - digit B (c.val + 1 : ℤ) i.val < (D : ℤ) := by omega
    have hle := Int.le_of_dvd hpos hdvd
    omega
  | Sum.inr ⟨j, col⟩ =>
    have hcb : colSum b = Sum.inr ⟨j, col⟩ := hab'.symm.trans hca
    have hcc : colSum c = Sum.inr ⟨j, col⟩ := hbc'.symm.trans hcb
    have hsm : ∀ x : Fin N, colSum x = Sum.inr ⟨j, col⟩ →
        let d : Fin m → ℤ := fun i => digit B (x.val + 1 : ℤ) i.val
        (∀ i : Fin m, d i < B) ∧ maxExp d = j.val ∧
        f (fun i => ((d i / (2 : ℤ) ^ j.val : ℤ) : ZMod 2)) = col := by
      intro x hx
      dsimp only [colSum] at hx
      let big : Finset (Fin m) := Finset.univ.filter fun k : Fin m => (B : ℤ) ≤ digit B (x.val + 1 : ℤ) k.val
      by_cases hne : big.Nonempty
      · rw [dif_pos hne] at hx; cases hx
      · rw [dif_neg hne] at hx
        have hp := Prod.mk.inj (Sum.inr.inj hx)
        have hj_eq : maxExp (fun i => digit B (x.val + 1 : ℤ) i.val) = j.val :=
          congrArg Fin.val hp.1
        have hf_eq := hp.2
        refine ⟨fun i => ?_, hj_eq, ?_⟩
        · by_contra hge
          exact hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩⟩
        · rw [hj_eq] at hf_eq; exact hf_eq
    have ⟨ha_lt, ha_j, ha_f⟩ := hsm a hca
    have ⟨hb_lt, hb_j, hb_f⟩ := hsm b hcb
    have ⟨hc_lt, hc_j, hc_f⟩ := hsm c hcc
    have hbal := hbal_lt m le_rfl (fun r hr => ⟨ha_lt ⟨r, hr⟩, hb_lt ⟨r, hr⟩, hc_lt ⟨r, hr⟩⟩)
    let va : Fin m → ZMod 2 := fun i => ((da i / (2 : ℤ) ^ j.val : ℤ) : ZMod 2)
    let vb : Fin m → ZMod 2 := fun i => ((db i / (2 : ℤ) ^ j.val : ℤ) : ZMod 2)
    let vc : Fin m → ZMod 2 := fun i => ((dc i / (2 : ℤ) ^ j.val : ℤ) : ZMod 2)
    have hnz_vec : ∀ (x : Fin N) (d : Fin m → ℤ),
        (∀ i, d i = digit B (x.val + 1 : ℤ) i.val) →
        (∀ i, d i < B) → maxExp d = j.val →
        (fun i => ((d i / (2 : ℤ) ^ j.val : ℤ) : ZMod 2)) ≠ 0 := by
      intro x d hd hlt hj
      have hnz_d : ∃ i : Fin m, d i ≠ 0 := by
        obtain ⟨i, hi⟩ := hnz_dig x; exact ⟨i, by rw [hd]; exact hi⟩
      have hbd : ∀ i : Fin m, |d i| < (2 : ℤ) ^ h := by
        intro i
        have ⟨h1, _⟩ := digit_bounds hB (x.val + 1 : ℤ) i.val
        have h2 := hlt i
        have hB_eq : (B : ℤ) = (2 : ℤ) ^ h := by simp [B]
        rw [hd] at h2 ⊢
        rw [hB_eq] at h1 h2
        rw [abs_lt]; constructor <;> omega
      obtain ⟨i, hi⟩ := hmaxExp_odd d hnz_d hbd
      rw [hj] at hi
      intro hz
      have hzi : ((d i / (2 : ℤ) ^ j.val : ℤ) : ZMod 2) = 0 := congrFun hz i
      exact hi ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hzi)
    have hva_nz : va ≠ 0 := hnz_vec a da (fun _ => rfl) ha_lt ha_j
    have hvb_nz : vb ≠ 0 := hnz_vec b db (fun _ => rfl) hb_lt hb_j
    have hvc_nz : vc ≠ 0 := hnz_vec c dc (fun _ => rfl) hc_lt hc_j
    have hsum_v : va + vb + vc = 0 := by
      funext i
      have hb0 := hbal i.val i.isLt
      have hda := hmaxExp_dvd da i; rw [ha_j] at hda
      have hdb := hmaxExp_dvd db i; rw [hb_j] at hdb
      have hdc := hmaxExp_dvd dc i; rw [hc_j] at hdc
      have h2ne : (2 : ℤ) ^ j.val ≠ 0 := pow_ne_zero _ (by omega)
      have heq_int : da i / (2 : ℤ) ^ j.val + db i / (2 : ℤ) ^ j.val = dc i / (2 : ℤ) ^ j.val := by
        apply mul_left_cancel₀ h2ne
        have h1 := Int.mul_ediv_cancel' hda
        have h2 := Int.mul_ediv_cancel' hdb
        have h3 := Int.mul_ediv_cancel' hdc
        dsimp [da, db, dc] at h1 h2 h3 ⊢
        linarith
      change ((da i / (2 : ℤ) ^ j.val : ℤ) : ZMod 2) +
             ((db i / (2 : ℤ) ^ j.val : ℤ) : ZMod 2) +
             ((dc i / (2 : ℤ) ^ j.val : ℤ) : ZMod 2) = 0
      rw [← Int.cast_add, heq_int]
      exact z2_add_self ((dc i / (2 : ℤ) ^ j.val : ℤ) : ZMod 2)
    exact hsf va vb vc hva_nz hvb_nz hvc_nz hsum_v ⟨ha_f.trans hb_f.symm, hb_f.trans hc_f.symm⟩

end Transfer

end OMA.D_Erdos483_erdos_483

theorem OMA.disproof : ¬ (type_of% @Erdos483.erdos_483) := by
  intro ⟨C, hC_pos, hC⟩
  -- Choose q ≥ 1 with C ≤ 2 ^ q
  obtain ⟨q0, hq0⟩ := exists_nat_gt C
  let q := max 1 q0
  have hq : 1 ≤ q := le_max_left 1 q0
  have hC_le : C ≤ (2 : ℝ) ^ q := by
    have h1 : C ≤ (q : ℝ) := le_trans hq0.le (by exact_mod_cast le_max_right 1 q0)
    have h2 : q ≤ 2 ^ q := Nat.lt_two_pow_self.le
    exact le_trans h1 (by exact_mod_cast h2)
  -- Run R = 6 * q binary steps with s = R
  let R := 6 * q
  obtain ⟨m, k, g, r, hg, hm, hk, hmg, hkg, ⟨G⟩⟩ :=
    OMA.D_Erdos483_erdos_483.exists_good_iter R (by omega) R
  have hm_eq : m = (1 + 3 * q) * g := by
    have : 2 * m = 2 * ((1 + 3 * q) * g) := by rw [hmg]; dsimp [R]; ring
    omega
  have hk_le : k ≤ 2 * g := by
    have hR_le : R ≤ 2 ^ (R + 1) := le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_right (by omega) (by omega))
    have hmul : 2 ^ (R + 1) * k ≤ 2 ^ (R + 1) * (2 * g) := by
      calc 2 ^ (R + 1) * k ≤ (2 ^ (R + 1) + R) * g := hkg
        _ ≤ (2 ^ (R + 1) + 2 ^ (R + 1)) * g := by gcongr
        _ = 2 ^ (R + 1) * (2 * g) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by omega))
  -- Transport G.f to Fin m and Fin k
  let _ : Fintype G.V := G.finV
  let _ : Fintype G.C := G.finC
  let eV : G.V ≃ Fin m := Fintype.equivFinOfCardEq G.cardV
  let eC : G.C ≃ Fin k := Fintype.equivFinOfCardEq G.cardC
  let f : (Fin m → ZMod 2) → Fin k := fun v => eC (G.f (v ∘ eV))
  have hsf : ∀ v1 v2 v3 : Fin m → ZMod 2, v1 ≠ 0 → v2 ≠ 0 → v3 ≠ 0 →
      v1 + v2 + v3 = 0 → ¬ (f v1 = f v2 ∧ f v2 = f v3) := by
    intro v1 v2 v3 h1 h2 h3 hsum ⟨hf12, hf23⟩
    have hnz : ∀ {v : Fin m → ZMod 2}, v ≠ 0 → v ∘ eV ≠ 0 := by
      intro v hv hz; apply hv; funext i
      have := congrFun hz (eV.symm i); simpa using this
    exact G.sumFree (v1 ∘ eV) (v2 ∘ eV) (v3 ∘ eV) (hnz h1) (hnz h2) (hnz h3)
      (by funext x; exact congrFun hsum (eV x))
      ⟨eC.injective hf12, eC.injective hf23⟩
  -- Apply balanced base-D transfer with h = m
  let h := m
  let K := m + h * k
  obtain ⟨χ, hχ⟩ := OMA.D_Erdos483_erdos_483.transfer hm hk hm f hsf
  have hK_pos : 0 < K := by dsimp [K]; positivity
  obtain ⟨N, hN_lt, hForces⟩ := hC K hK_pos
  -- Bound: q * K < h * m, so C^K ≤ 2^(q*K) ≤ 2^(h*m) ≤ (3*2^h - 1)^m - 1
  have hqK_le : q * K ≤ h * m := by
    have hk1 : k + 1 ≤ 3 * g := by omega
    calc q * K = q * (m * (k + 1)) := by dsimp [K, h]; ring
      _ ≤ q * (m * (3 * g)) := by gcongr
      _ = m * (3 * q * g) := by ring
      _ ≤ m * ((1 + 3 * q) * g) := by gcongr; omega
      _ = h * m := by rw [← hm_eq]
  have hpow_le : 2 ^ (h * m) ≤ (3 * 2 ^ h - 1) ^ m - 1 := by
    have h2B : 2 * 2 ^ h ≤ 3 * 2 ^ h - 1 := by
      have : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by omega)
      omega
    have hprod : 2 * 2 ^ (h * m) ≤ (3 * 2 ^ h - 1) ^ m := by
      calc 2 * 2 ^ (h * m) ≤ 2 ^ m * 2 ^ (h * m) := by
            gcongr
            exact le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hm)
        _ = (2 * 2 ^ h) ^ m := by rw [mul_pow, ← pow_mul]
        _ ≤ (3 * 2 ^ h - 1) ^ m := Nat.pow_le_pow_left h2B m
    have hpos : 1 ≤ 2 ^ (h * m) := Nat.one_le_pow _ _ (by omega)
    omega
  have hCK_le : C ^ K ≤ (((3 * 2 ^ h - 1) ^ m - 1 : ℕ) : ℝ) := by
    calc C ^ K ≤ ((2 : ℝ) ^ q) ^ K := pow_le_pow_left₀ hC_pos.le hC_le K
      _ = ((2 ^ (q * K) : ℕ) : ℝ) := by rw [← pow_mul]; push_cast; rfl
      _ ≤ ((2 ^ (h * m) : ℕ) : ℝ) := by exact_mod_cast Nat.pow_le_pow_right (by omega) hqK_le
      _ ≤ (((3 * 2 ^ h - 1) ^ m - 1 : ℕ) : ℝ) := by exact_mod_cast hpow_le
  have hN_le : N ≤ (3 * 2 ^ h - 1) ^ m - 1 := by
    have : (N : ℝ) < (((3 * 2 ^ h - 1) ^ m - 1 : ℕ) : ℝ) := lt_of_lt_of_le hN_lt hCK_le
    exact_mod_cast this.le
  -- Restrict the sum-free colouring χ to Fin N
  let χN : Fin N → Fin K := fun i => χ (Fin.castLE hN_le i)
  obtain ⟨a, b, c, habc, hab, hbc⟩ := hForces χN
  exact hχ ⟨Fin.castLE hN_le a, Fin.castLE hN_le b, Fin.castLE hN_le c, habc, hab, hbc⟩
