import OMAReductions.R_Erdos78_erdos_78_variants_li_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Step Erdos78.erdos_78.variants.li.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos78.erdos_78.variants.li.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1
-- Credit: @huurou

/-!
Splits the structured-RAM compiler leaf
Erdos78.erdos_78.variants.li.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2
into two independent compiler passes:
- H1 (input elimination): every (R+1)-register program with a read-only input
  channel (maxOp 10) compiles to an (R'+1)-register program without input
  channel (maxOp 9) that finds the input at the front of memory; the
  nonzero-ness of register 0 at the end is kept.
- H2 (register packing): every (R+1)-register program without input channel
  (maxOp 9) compiles to a 7-register program (maxOp 9) that writes the
  nonzero-ness of register 0 into memory cell 0.
-/

-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f59e27b901562c680d47c26e70b6c3d161d3b71f/reductions/Erdos78.erdos_78.variants.li.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.lean

namespace OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

open Filter
open List (replicate)

/-- Input elimination: move the read-only input channel into memory. -/
def H1 : Prop :=
  ∀ K R : ℕ, let M := ℕ → ℕ → List Bool → List ℕ → List Bool → Option (ℕ × List ℕ × List Bool)
  let InP (n mo : ℕ) (F : M) : Prop :=
    let p0 : M := fun _ f _ r m => some (f,r,m)
    let pA o d a b : M := fun c f i r m =>
      match f with
      | 0 => none
      | k+1 =>
        let x := r.getD (a%n) 0; let y := r.getD (b%n) 0; let w v := some (k, r.set (d%n) (min v c), m)
        match o with
        | 0 => w a | 1 => w (x+y) | 2 => w (x-y) | 3 => w (x*y) | 4 => w (x/y)
        | 5 => w (x%y) | 6 => w (if x≤y then 1 else 0) | 7 => w (if m.getD x false then 1 else 0)
        | 8 => some (k, r, m.set (r.getD (d%n) 0) (x≠0)) | _ => w (if i.getD x false then 1 else 0)
    let pS g1 g2 : M := fun c f i r m => (g1 c f i r m).bind fun (k,r1,m1) => g2 c k i r1 m1
    let pI q g1 g2 : M := fun c f i r m =>
      match f with
      | 0 => none
      | k+1 =>
        if r.getD (q%n) 0 = 0 then g1 c k i r m else match g2 c k i r m with | some (k'+1,r2,m2) => some (k',r2,m2) | _ => none
    let pW q gb : M := fun c f i r m =>
      ((List.range (f+1)).foldl (fun st _ => match st with
        | some (false,k+1,r,m) => if r.getD (q%n) 0 = 0 then some (true,k,r,m)
          else match gb c k i r m with | some (k'+1,r',m') => some (false,k',r',m') | _ => none
        | _ => st) (some (false,f,r,m))).bind fun (dn,k,r,m) => if dn then some (k,r,m) else none
    ∀ P : M → Prop, P p0 → (∀ o d a b, o < mo → P (pA o d a b)) →
      (∀ g1 g2, P g1 → P g2 → P (pS g1 g2)) → (∀ q g1 g2, P g1 → P g2 → P (pI q g1 g2)) →
      (∀ q gb, P gb → P (pW q gb)) → P F
  ∀ F : M, InP (R+1) 10 F → ∃ K' R' : ℕ, ∃ G : M, InP (R'+1) 9 G ∧
    ∀ᶠ w : ℕ in atTop, ∀ i : List Bool, i.length = w → ∀ rem r' m',
      F (w^K+w) (w^K+w) i (w :: replicate R 0) (replicate (w^K+w) false) = some (rem,r',m') →
      ∃ rem2 r2 m2, G (w^K'+w) (w^K'+w) [] (w :: replicate R' 0) (i ++ replicate (w^K'+w) false) = some (rem2,r2,m2) ∧
        decide (r2.getD 0 0 ≠ 0) = decide (r'.getD 0 0 ≠ 0)

/-- Register packing: compile (R+1) registers down to 7 and write the output bit to memory. -/
def H2 : Prop :=
  ∀ K R : ℕ, let M := ℕ → ℕ → List Bool → List ℕ → List Bool → Option (ℕ × List ℕ × List Bool)
  let InP (n mo : ℕ) (F : M) : Prop :=
    let p0 : M := fun _ f _ r m => some (f,r,m)
    let pA o d a b : M := fun c f i r m =>
      match f with
      | 0 => none
      | k+1 =>
        let x := r.getD (a%n) 0; let y := r.getD (b%n) 0; let w v := some (k, r.set (d%n) (min v c), m)
        match o with
        | 0 => w a | 1 => w (x+y) | 2 => w (x-y) | 3 => w (x*y) | 4 => w (x/y)
        | 5 => w (x%y) | 6 => w (if x≤y then 1 else 0) | 7 => w (if m.getD x false then 1 else 0)
        | 8 => some (k, r, m.set (r.getD (d%n) 0) (x≠0)) | _ => w (if i.getD x false then 1 else 0)
    let pS g1 g2 : M := fun c f i r m => (g1 c f i r m).bind fun (k,r1,m1) => g2 c k i r1 m1
    let pI q g1 g2 : M := fun c f i r m =>
      match f with
      | 0 => none
      | k+1 =>
        if r.getD (q%n) 0 = 0 then g1 c k i r m else match g2 c k i r m with | some (k'+1,r2,m2) => some (k',r2,m2) | _ => none
    let pW q gb : M := fun c f i r m =>
      ((List.range (f+1)).foldl (fun st _ => match st with
        | some (false,k+1,r,m) => if r.getD (q%n) 0 = 0 then some (true,k,r,m)
          else match gb c k i r m with | some (k'+1,r',m') => some (false,k',r',m') | _ => none
        | _ => st) (some (false,f,r,m))).bind fun (dn,k,r,m) => if dn then some (k,r,m) else none
    ∀ P : M → Prop, P p0 → (∀ o d a b, o < mo → P (pA o d a b)) →
      (∀ g1 g2, P g1 → P g2 → P (pS g1 g2)) → (∀ q g1 g2, P g1 → P g2 → P (pI q g1 g2)) →
      (∀ q gb, P gb → P (pW q gb)) → P F
  ∀ G : M, InP (R+1) 9 G → ∃ K' : ℕ, ∃ G' : M, InP 7 9 G' ∧
    ∀ᶠ w : ℕ in atTop, ∀ i : List Bool, i.length = w → ∀ rem r' m',
      G (w^K+w) (w^K+w) [] (w :: replicate R 0) (i ++ replicate (w^K+w) false) = some (rem,r',m') →
      ∃ remS rS mS, G' (w^K'+w) (w^K'+w) [] (w :: replicate 7 0) (i ++ replicate (w^K'+w) false) = some (remS,rS,mS) ∧
        mS.headD false = decide (r'.getD 0 0 ≠ 0)

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_variants_li_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 K R M InP F hF
  obtain ⟨K1, R1, G, hG, hQ⟩ := h1 K R F hF
  obtain ⟨K2, G', hG', hQ'⟩ := h2 K1 R1 G hG
  refine ⟨K2, G', hG', ?_⟩
  filter_upwards [hQ, hQ'] with w hw hw'
  intro i hi rem r' m' hF'
  obtain ⟨rem2, r2, m2, hG2, hd⟩ := hw i hi rem r' m' hF'
  obtain ⟨remS, rS, mS, hS, hout⟩ := hw' i hi rem2 r2 m2 hG2
  exact ⟨remS, rS, mS, hS, hout.trans hd⟩

end OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f59e27b901562c680d47c26e70b6c3d161d3b71f/proofs/Erdos78.erdos_78.variants.li.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.lean
-- Input elimination compiler: each (R+1)-register op is simulated by a short block on
-- R+6 registers (spares: cap c, width w, two temps, zero) with input moved to memory front,
-- F memory shifted by w, explicit capping min v c, and guarded writes.

open Filter
open List (replicate)

namespace OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1
abbrev M := ℕ → ℕ → List Bool → List ℕ → List Bool → Option (ℕ × List ℕ × List Bool)
def p0 : M := fun _ f _ r m => some (f,r,m)
def pA (n o d a b : ℕ) : M := fun c f i r m =>
      match f with
      | 0 => none
      | k+1 =>
        let x := r.getD (a%n) 0; let y := r.getD (b%n) 0; let w v := some (k, r.set (d%n) (min v c), m)
        match o with
        | 0 => w a | 1 => w (x+y) | 2 => w (x-y) | 3 => w (x*y) | 4 => w (x/y)
        | 5 => w (x%y) | 6 => w (if x≤y then 1 else 0) | 7 => w (if m.getD x false then 1 else 0)
        | 8 => some (k, r, m.set (r.getD (d%n) 0) (x≠0)) | _ => w (if i.getD x false then 1 else 0)
def pS (g1 g2 : M) : M := fun c f i r m => (g1 c f i r m).bind fun (k,r1,m1) => g2 c k i r1 m1
def pI (n q : ℕ) (g1 g2 : M) : M := fun c f i r m =>
      match f with
      | 0 => none
      | k+1 =>
        if r.getD (q%n) 0 = 0 then g1 c k i r m else match g2 c k i r m with | some (k'+1,r2,m2) => some (k',r2,m2) | _ => none
def stepW (n q : ℕ) (gb : M) (c : ℕ) (i : List Bool) (st : Option (Bool × ℕ × List ℕ × List Bool)) (_ : ℕ) : Option (Bool × ℕ × List ℕ × List Bool) :=
  match st with
        | some (false,k+1,r,m) => if r.getD (q%n) 0 = 0 then some (true,k,r,m)
          else match gb c k i r m with | some (k'+1,r',m') => some (false,k',r',m') | _ => none
        | _ => st
def pW (n q : ℕ) (gb : M) : M := fun c f i r m =>
      ((List.range (f+1)).foldl (stepW n q gb c i) (some (false,f,r,m))).bind fun (dn,k,r,m) => if dn then some (k,r,m) else none
def InP (n mo : ℕ) (F : M) : Prop := ∀ P : M → Prop, P p0 → (∀ o d a b, o < mo → P (pA n o d a b)) →
      (∀ g1 g2, P g1 → P g2 → P (pS g1 g2)) → (∀ q g1 g2, P g1 → P g2 → P (pI n q g1 g2)) →
      (∀ q gb, P gb → P (pW n q gb)) → P F
def Claim : Prop := ∀ K R : ℕ, ∀ F : M, InP (R+1) 10 F → ∃ K' R' : ℕ, ∃ G : M, InP (R'+1) 9 G ∧
    ∀ᶠ w : ℕ in atTop, ∀ i : List Bool, i.length = w → ∀ rem r' m',
      F (w^K+w) (w^K+w) i (w :: replicate R 0) (replicate (w^K+w) false) = some (rem,r',m') →
      ∃ rem2 r2 m2, G (w^K'+w) (w^K'+w) [] (w :: replicate R' 0) (i ++ replicate (w^K'+w) false) = some (rem2,r2,m2) ∧
        decide (r2.getD 0 0 ≠ 0) = decide (r'.getD 0 0 ≠ 0)

def Inv (n w c c' : ℕ) (i : List Bool) (r : List ℕ) (m : List Bool) (rG : List ℕ) (mG : List Bool) : Prop :=
  r.length = n ∧ rG.length = n + 5 ∧ (∀ j < n, rG.getD j 0 = r.getD j 0) ∧ (∀ j, r.getD j 0 ≤ c) ∧
  rG.getD n 0 = c ∧ rG.getD (n+1) 0 = w ∧ rG.getD (n+4) 0 = 0 ∧ m.length = c ∧
  mG = i ++ m ++ replicate (c' - c) false

def Sim (n : ℕ) (F G : M) : Prop := ∀ w i c c' k r m kG rG mG k' r' m',
  i.length = w → w + c + 1 ≤ c' → Inv n w c c' i r m rG mG → 8 * k ≤ kG →
  F c k i r m = some (k', r', m') →
  ∃ kG' rG' mG', G c' kG [] rG mG = some (kG', rG', mG') ∧ Inv n w c c' i r' m' rG' mG' ∧ 8 * k' ≤ kG'

theorem sim_p0 (n : ℕ) : Sim n p0 p0 := by
  intro w i c c' k r m kG rG mG k' r' m' _ _ hI hk hF
  simp only [p0, Option.some.injEq, Prod.mk.injEq] at hF
  obtain ⟨rfl, rfl, rfl⟩ := hF
  exact ⟨kG, rG, mG, rfl, hI, hk⟩

theorem sim_pS (n : ℕ) (F1 F2 G1 G2 : M) (h1 : Sim n F1 G1) (h2 : Sim n F2 G2) :
    Sim n (pS F1 F2) (pS G1 G2) := by
  intro w i c c' k r m kG rG mG k' r' m' hi hc hI hk hF
  simp only [pS, Option.bind_eq_some_iff] at hF
  obtain ⟨⟨k1, r1, m1⟩, hF1, hF2⟩ := hF
  obtain ⟨kG1, rG1, mG1, hG1, hI1, hk1⟩ := h1 w i c c' k r m kG rG mG k1 r1 m1 hi hc hI hk hF1
  obtain ⟨kG2, rG2, mG2, hG2, hI2, hk2⟩ := h2 w i c c' k1 r1 m1 kG1 rG1 mG1 k' r' m' hi hc hI1 hk1 hF2
  refine ⟨kG2, rG2, mG2, ?_, hI2, hk2⟩
  simp only [pS, hG1, Option.bind_some]
  exact hG2

theorem test_eq (n q : ℕ) (w c c' : ℕ) (i : List Bool) (r : List ℕ) (m : List Bool) (rG : List ℕ) (mG : List Bool)
    (hI : Inv n w c c' i r m rG mG) (hn : 0 < n) :
    rG.getD (q % n % (n + 5)) 0 = r.getD (q % n) 0 := by
  have h1 : q % n < n := Nat.mod_lt _ hn
  rw [Nat.mod_eq_of_lt (by omega : q % n < n + 5)]
  exact hI.2.2.1 _ h1

theorem sim_pI (n q : ℕ) (hn : 0 < n) (F1 F2 G1 G2 : M) (h1 : Sim n F1 G1) (h2 : Sim n F2 G2) :
    Sim n (pI n q F1 F2) (pI (n+5) (q % n) G1 G2) := by
  intro w i c c' k r m kG rG mG k' r' m' hi hc hI hk hF
  cases k with
  | zero => simp [pI] at hF
  | succ k0 =>
    obtain ⟨j, rfl⟩ : ∃ j, kG = j + 1 := ⟨kG - 1, by omega⟩
    have ht := test_eq n q w c c' i r m rG mG hI hn
    by_cases h0 : r.getD (q % n) 0 = 0
    · simp only [pI, h0, if_true] at hF
      obtain ⟨kG', rG', mG', hG, hI', hk'⟩ := h1 w i c c' k0 r m j rG mG k' r' m' hi hc hI (by omega) hF
      exact ⟨kG', rG', mG', by simp only [pI, ht, h0, if_true]; exact hG, hI', hk'⟩
    · simp only [pI, h0, if_false] at hF
      rcases hF2 : F2 c k0 i r m with _ | ⟨k2, r2, m2⟩
      · rw [hF2] at hF; simp at hF
      · rw [hF2] at hF
        cases k2 with
        | zero => simp at hF
        | succ k3 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hF
          obtain ⟨rfl, rfl, rfl⟩ := hF
          obtain ⟨kG2, rG2, mG2, hG, hI', hk'⟩ := h2 w i c c' k0 r m j rG mG (k3+1) _ _ hi hc hI (by omega) hF2
          obtain ⟨kG3, rfl⟩ : ∃ t, kG2 = t + 1 := ⟨kG2 - 1, by omega⟩
          refine ⟨kG3, rG2, mG2, ?_, hI', by omega⟩
          simp only [pI, ht, h0, if_false, hG]

def RelSt (n w c c' : ℕ) (i : List Bool) (s sG : Option (Bool × ℕ × List ℕ × List Bool)) : Prop :=
  ∀ dn k r m, s = some (dn, k, r, m) → (dn = false ∧ k = 0) ∨
    ∃ kG rG mG, sG = some (dn, kG, rG, mG) ∧ Inv n w c c' i r m rG mG ∧ 8 * k ≤ kG

theorem step_rel (n q : ℕ) (hn : 0 < n) (FB GB : M) (hB : Sim n FB GB) (w c c' : ℕ) (i : List Bool)
    (hi : i.length = w) (hc : w + c + 1 ≤ c') (s sG : Option (Bool × ℕ × List ℕ × List Bool)) (t : ℕ)
    (h : RelSt n w c c' i s sG) :
    RelSt n w c c' i (stepW n q FB c i s t) (stepW (n+5) (q % n) GB c' [] sG t) := by
  intro dn k r m hs
  rcases s with _ | ⟨dn0, k0, r0, m0⟩
  · simp [stepW] at hs
  rcases h dn0 k0 r0 m0 rfl with ⟨rfl, rfl⟩ | ⟨kG, rG, mG, rfl, hI, hk⟩
  · simp only [stepW, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl, -, -⟩ := hs
    exact Or.inl ⟨rfl, rfl⟩
  cases dn0 with
  | true =>
    simp only [stepW, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
    exact Or.inr ⟨kG, rG, mG, by simp [stepW], hI, hk⟩
  | false =>
    cases k0 with
    | zero =>
      simp only [stepW, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, -, -⟩ := hs
      exact Or.inl ⟨rfl, rfl⟩
    | succ k1 =>
      obtain ⟨j, rfl⟩ : ∃ j, kG = j + 1 := ⟨kG - 1, by omega⟩
      have ht := test_eq n q w c c' i r0 m0 rG mG hI hn
      by_cases h0 : r0.getD (q % n) 0 = 0
      · simp only [stepW, h0, if_true, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
        exact Or.inr ⟨j, rG, mG, by simp only [stepW]; rw [ht, if_pos h0], hI, by omega⟩
      · simp only [stepW, h0, if_false] at hs
        rcases hFB : FB c k1 i r0 m0 with _ | ⟨k2, r2, m2⟩
        · rw [hFB] at hs; simp at hs
        · rw [hFB] at hs
          cases k2 with
          | zero => simp at hs
          | succ k3 =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hs
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
            obtain ⟨kG2, rG2, mG2, hG, hI', hk'⟩ := hB w i c c' k1 r0 m0 j rG mG (k3+1) r2 m2 hi hc hI (by omega) hFB
            obtain ⟨kG3, rfl⟩ : ∃ t, kG2 = t + 1 := ⟨kG2 - 1, by omega⟩
            exact Or.inr ⟨kG3, rG2, mG2, by simp only [stepW]; rw [ht, if_neg h0, hG], hI', by omega⟩

theorem fold_rel (n q : ℕ) (hn : 0 < n) (FB GB : M) (hB : Sim n FB GB) (w c c' : ℕ) (i : List Bool)
    (hi : i.length = w) (hc : w + c + 1 ≤ c') (l : List ℕ) :
    ∀ s sG, RelSt n w c c' i s sG →
    RelSt n w c c' i (l.foldl (stepW n q FB c i) s) (l.foldl (stepW (n+5) (q % n) GB c' []) sG) := by
  induction l with
  | nil => intro s sG h; exact h
  | cons t l ih => intro s sG h; exact ih _ _ (step_rel n q hn FB GB hB w c c' i hi hc s sG t h)

theorem fold_done (n q : ℕ) (GB : M) (c : ℕ) (i : List Bool) (l : List ℕ) (x : ℕ × List ℕ × List Bool) :
    l.foldl (stepW n q GB c i) (some (true, x)) = some (true, x) := by
  induction l with
  | nil => rfl
  | cons t l ih => simpa [stepW] using ih

theorem sim_pW (n q : ℕ) (hn : 0 < n) (FB GB : M) (hB : Sim n FB GB) :
    Sim n (pW n q FB) (pW (n+5) (q % n) GB) := by
  intro w i c c' k r m kG rG mG k' r' m' hi hc hI hk hF
  simp only [pW] at hF
  have hrel := fold_rel n q hn FB GB hB w c c' i hi hc (List.range (k+1)) (some (false, k, r, m))
    (some (false, kG, rG, mG)) (by
      intro dn k1 r1 m1 hs
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
      exact Or.inr ⟨kG, rG, mG, rfl, hI, hk⟩)
  rcases hsF : (List.range (k+1)).foldl (stepW n q FB c i) (some (false, k, r, m)) with _ | ⟨dn, k2, r2, m2⟩
  · rw [hsF] at hF; simp at hF
  rw [hsF] at hF
  cases dn with
  | false => simp at hF
  | true =>
    simp only [Option.bind_some, if_true, Option.some.injEq, Prod.mk.injEq] at hF
    obtain ⟨rfl, rfl, rfl⟩ := hF
    rcases hrel true k2 r2 m2 hsF with ⟨h, -⟩ | ⟨kG2, rG2, mG2, hsG, hI2, hk2⟩
    · exact absurd h (by decide)
    refine ⟨kG2, rG2, mG2, ?_, hI2, hk2⟩
    have hkk : kG + 1 = (k + 1) + (kG - k) := by omega
    simp only [pW]
    rw [hkk, List.range_add, List.foldl_append, hsG, fold_done]
    simp

theorem gs (l : List ℕ) (i j v : ℕ) :
    (l.set i v).getD j 0 = if i = j ∧ i < l.length then v else l.getD j 0 := by
  by_cases h1 : i = j
  · subst h1
    by_cases h2 : i < l.length
    · simp [h2]
    · rw [List.set_eq_of_length_le (by omega)]; simp [h2]
  · simp [h1, List.getD_eq_getElem?_getD, List.getElem?_set]

def val (o a x y : ℕ) (m i : List Bool) : ℕ := match o with
  | 0 => a | 1 => x+y | 2 => x-y | 3 => x*y | 4 => x/y | 5 => x%y | 6 => if x≤y then 1 else 0
  | 7 => if m.getD x false then 1 else 0 | _ => if i.getD x false then 1 else 0

theorem evA (n o d a b c k : ℕ) (i : List Bool) (r : List ℕ) (m : List Bool) (ho : o ≠ 8) :
    pA n o d a b c (k+1) i r m =
      some (k, r.set (d % n) (min (val o a (r.getD (a % n) 0) (r.getD (b % n) 0) m i) c), m) := by
  rcases o with _ | _ | _ | _ | _ | _ | _ | _ | _ | o <;> first | rfl | exact absurd rfl ho

theorem ev8 (n d a b c k : ℕ) (i : List Bool) (r : List ℕ) (m : List Bool) :
    pA n 8 d a b c (k+1) i r m = some (k, r, m.set (r.getD (d % n) 0) (r.getD (a % n) 0 ≠ 0)) := rfl

def cap (n dd : ℕ) : M := pS (pA (n+5) 6 (n+2) dd n) (pI (n+5) (n+2) (pA (n+5) 1 dd n (n+4)) p0)

theorem cap_ok (n w c c' : ℕ) (i : List Bool) (r : List ℕ) (m : List Bool) (rG : List ℕ) (mG : List Bool)
    (hI : Inv n w c c' i r m rG mG) (hc : w + c + 1 ≤ c') (dd : ℕ) (hdd : dd < n) (v j : ℕ) :
    ∃ rG', cap n dd c' (j+3) [] (rG.set dd (min v c')) mG = some (j, rG', mG) ∧
      Inv n w c c' i (r.set dd (min v c)) m rG' mG := by
  obtain ⟨hrl, hgl, hag, hle, hC, hW, hZ, hml, hmG⟩ := hI
  have m1 : dd % (n+5) = dd := Nat.mod_eq_of_lt (by omega)
  have m2 : n % (n+5) = n := Nat.mod_eq_of_lt (by omega)
  have m3 : (n+2) % (n+5) = n+2 := Nat.mod_eq_of_lt (by omega)
  have m4 : (n+4) % (n+5) = n+4 := Nat.mod_eq_of_lt (by omega)
  by_cases hv : min v c' ≤ c
  · have hu : min v c = min v c' := by omega
    refine ⟨(rG.set dd (min v c')).set (n+2) (min 1 c'), ?_, ?_⟩
    · simp only [cap, pS, evA _ _ _ _ _ _ _ _ _ _ (by decide : (6:ℕ) ≠ 8), Option.bind_some, pI, m1, m2, m3, val]
      simp only [gs, List.length_set, hgl, hC]
      have h1 : (min 1 c') = 1 := by omega
      simp [-List.getD_eq_getElem?_getD, hv, h1, p0, hdd, show dd < n + 5 by omega, show dd ≠ n by omega]
    · refine ⟨by simp [-List.getD_eq_getElem?_getD, hrl], by simp [-List.getD_eq_getElem?_getD, hgl], ?_, ?_, ?_, ?_, ?_, hml, hmG⟩
      · intro j hj; rw [gs, gs, gs]; simp only [List.length_set, hgl, hrl, hu]
        by_cases h : dd = j
        · simp [-List.getD_eq_getElem?_getD, h, show j < n + 5 by omega, hj, show n + 2 ≠ j by omega]
        · simp [-List.getD_eq_getElem?_getD, h, show n + 2 ≠ j by omega, hag j hj]
      · intro j; rw [gs]; split_ifs
        · omega
        · exact hle j
      · rw [gs, gs]; simp [-List.getD_eq_getElem?_getD, show n + 2 ≠ n by omega, show dd ≠ n by omega, hC]
      · rw [gs, gs]; simp [-List.getD_eq_getElem?_getD, show n + 2 ≠ n + 1 by omega, show dd ≠ n + 1 by omega, hW]
      · rw [gs, gs]; simp [-List.getD_eq_getElem?_getD, show n + 2 ≠ n + 4 by omega, show dd ≠ n + 4 by omega, hZ]
  · have hu : min v c = c := by omega
    refine ⟨((rG.set dd (min v c')).set (n+2) (min 0 c')).set dd (min (c + 0) c'), ?_, ?_⟩
    · simp only [cap, pS, evA _ _ _ _ _ _ _ _ _ _ (by decide : (6:ℕ) ≠ 8), Option.bind_some, pI, m1, m2, m3, m4, val]
      simp only [gs, List.length_set, hgl, hC]
      simp [-List.getD_eq_getElem?_getD, hv, p0, hdd, show dd < n + 5 by omega, show dd ≠ n by omega, evA _ _ _ _ _ _ _ _ _ _ (by decide : (1:ℕ) ≠ 8), val, m1, m2, m4, gs, hC, hZ, show dd ≠ n + 4 by omega, show n + 2 ≠ n by omega, show n + 2 ≠ n + 4 by omega]
    · refine ⟨by simp [-List.getD_eq_getElem?_getD, hrl], by simp [-List.getD_eq_getElem?_getD, hgl], ?_, ?_, ?_, ?_, ?_, hml, hmG⟩
      · intro j hj; simp only [gs, List.length_set, hgl, hrl, hu]
        by_cases h : dd = j
        · simp [-List.getD_eq_getElem?_getD, h, show j < n + 5 by omega, hj]; omega
        · simp [-List.getD_eq_getElem?_getD, h, show n + 2 ≠ j by omega, hag j hj]
      · intro j; rw [gs]; split_ifs
        · omega
        · exact hle j
      · simp only [gs, List.length_set, hgl]; simp [-List.getD_eq_getElem?_getD, show n + 2 ≠ n by omega, show dd ≠ n by omega, hC]
      · simp only [gs, List.length_set, hgl]; simp [-List.getD_eq_getElem?_getD, show n + 2 ≠ n + 1 by omega, show dd ≠ n + 1 by omega, hW]
      · simp only [gs, List.length_set, hgl]; simp [-List.getD_eq_getElem?_getD, show n + 2 ≠ n + 4 by omega, show dd ≠ n + 4 by omega, hZ]

theorem inv_spare (n w c c' : ℕ) (i : List Bool) (r : List ℕ) (m : List Bool) (rG : List ℕ) (mG : List Bool)
    (hI : Inv n w c c' i r m rG mG) (t s : ℕ) (ht : t = n + 2 ∨ t = n + 3) :
    Inv n w c c' i r m (rG.set t s) mG := by
  obtain ⟨hrl, hgl, hag, hle, hC, hW, hZ, hml, hmG⟩ := hI
  refine ⟨hrl, by simp [hgl], ?_, hle, ?_, ?_, ?_, hml, hmG⟩
  · intro j hj; rw [gs]; rw [if_neg (by omega)]; exact hag j hj
  · rw [gs, if_neg (by omega)]; exact hC
  · rw [gs, if_neg (by omega)]; exact hW
  · rw [gs, if_neg (by omega)]; exact hZ

theorem sim_of_pre (n o d a b : ℕ) (hn : 0 < n) (ho : o ≠ 8) (pre : M) (s : ℕ) (hs : s ≤ 5)
    (hpre : ∀ w i c c' r m rG mG J, i.length = w → w + c + 1 ≤ c' → Inv n w c c' i r m rG mG →
      ∃ rG1 J', J ≤ J' ∧ Inv n w c c' i r m rG1 mG ∧
        pre c' (J + s) [] rG mG = some (J', rG1.set (d % n) (min (val o a (r.getD (a % n) 0) (r.getD (b % n) 0) m i) c'), mG)) :
    Sim n (pA n o d a b) (pS pre (cap n (d % n))) := by
  intro w i c c' k r m kG rG mG k' r' m' hi hc hI hk hF
  cases k with
  | zero => simp [pA] at hF
  | succ k0 =>
    rw [evA _ _ _ _ _ _ _ _ _ _ ho] at hF
    simp only [Option.some.injEq, Prod.mk.injEq] at hF
    obtain ⟨rfl, rfl, rfl⟩ := hF
    obtain ⟨J, rfl⟩ : ∃ J, kG = J + s := ⟨kG - s, by omega⟩
    obtain ⟨rG1, J', hJ, hI1, hp⟩ := hpre w i c c' r m rG mG J hi hc hI
    obtain ⟨J'', rfl⟩ : ∃ t, J' = t + 3 := ⟨J' - 3, by omega⟩
    obtain ⟨rG', hcap, hI'⟩ := cap_ok n w c c' i r m rG1 mG hI1 hc (d % n) (Nat.mod_lt _ hn)
      (val o a (r.getD (a % n) 0) (r.getD (b % n) 0) m i) J''
    refine ⟨J'', rG', mG, ?_, hI', by omega⟩
    simp only [pS, hp, Option.bind_some]
    exact hcap

theorem sim_arith (n o d a b : ℕ) (hn : 0 < n) (ho : o ≤ 6) :
    Sim n (pA n o d a b) (pS (pA (n+5) o (d % n) (if o = 0 then a else a % n) (b % n)) (cap n (d % n))) := by
  apply sim_of_pre n o d a b hn (by omega) _ 1 (by omega)
  intro w i c c' r m rG mG J hi hc hI
  refine ⟨rG, J, le_rfl, hI, ?_⟩
  rw [evA _ _ _ _ _ _ _ _ _ _ (by omega)]
  have hd : d % n % (n + 5) = d % n := Nat.mod_eq_of_lt (by have := Nat.mod_lt d hn; omega)
  have hb : b % n % (n + 5) = b % n := Nat.mod_eq_of_lt (by have := Nat.mod_lt b hn; omega)
  have ha : a % n % (n + 5) = a % n := Nat.mod_eq_of_lt (by have := Nat.mod_lt a hn; omega)
  have hxa := hI.2.2.1 (a % n) (Nat.mod_lt _ hn)
  have hxb := hI.2.2.1 (b % n) (Nat.mod_lt _ hn)
  rw [hd]
  rcases o with _ | _ | _ | _ | _ | _ | _ | o
  all_goals first | omega | simp only [val, if_true, if_false, ha, hb, hxa, hxb, show ¬ (1:ℕ) = 0 by decide, show ¬ (2:ℕ) = 0 by decide, show ¬ (3:ℕ) = 0 by decide, show ¬ (4:ℕ) = 0 by decide, show ¬ (5:ℕ) = 0 by decide, show ¬ (6:ℕ) = 0 by decide]

theorem mem_read (i m : List Bool) (z : ℕ) (x : ℕ) :
    (i ++ m ++ replicate z false).getD (i.length + x) false = m.getD x false := by
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  by_cases h : x < m.length
  · rw [List.getD_append _ _ _ _ h]
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    rw [List.getElem?_eq_none (by omega)]
    split_ifs <;> rfl

theorem sim_op7 (n d a b : ℕ) (hn : 0 < n) :
    Sim n (pA n 7 d a b) (pS (pS (pA (n+5) 1 (n+3) (n+1) (a % n)) (pA (n+5) 7 (d % n) (n+3) 0)) (cap n (d % n))) := by
  apply sim_of_pre n 7 d a b hn (by decide) _ 2 (by omega)
  intro w i c c' r m rG mG J hi hc hI
  have hd : d % n % (n + 5) = d % n := Nat.mod_eq_of_lt (by have := Nat.mod_lt d hn; omega)
  have ha : a % n % (n + 5) = a % n := Nat.mod_eq_of_lt (by have := Nat.mod_lt a hn; omega)
  have h3 : (n + 3) % (n + 5) = n + 3 := Nat.mod_eq_of_lt (by omega)
  have h1 : (n + 1) % (n + 5) = n + 1 := Nat.mod_eq_of_lt (by omega)
  have hxa := hI.2.2.1 (a % n) (Nat.mod_lt _ hn)
  have hle := hI.2.2.2.1 (a % n)
  have hW := hI.2.2.2.2.2.1
  have hgl := hI.2.1
  have hmG := hI.2.2.2.2.2.2.2.2
  have hcap : min (w + r.getD (a % n) 0) c' = w + r.getD (a % n) 0 := by omega
  refine ⟨rG.set (n+3) (w + r.getD (a % n) 0), J, le_rfl, inv_spare n w c c' i r m rG mG hI _ _ (Or.inr rfl), ?_⟩
  show (pS (pA (n+5) 1 (n+3) (n+1) (a % n)) (pA (n+5) 7 (d % n) (n+3) 0)) c' (J + 1 + 1) [] rG mG = _
  simp only [pS, evA _ _ _ _ _ _ _ _ _ _ (by decide : (1:ℕ) ≠ 8), evA _ _ _ _ _ _ _ _ _ _ (by decide : (7:ℕ) ≠ 8),
    Option.bind_some, val, h3, h1, ha, hd, hW, hxa, hcap]
  simp only [gs, hgl, show n + 3 < n + 5 by omega, and_self, if_true, hmG]
  rw [← hi, mem_read]

theorem sim_op9 (n d a b : ℕ) (hn : 0 < n) :
    Sim n (pA n 9 d a b) (pS (pS (pA (n+5) 6 (n+3) (n+1) (a % n)) (pI (n+5) (n+3) (pA (n+5) 7 (d % n) (a % n) 0) (pA (n+5) 0 (d % n) 0 0))) (cap n (d % n))) := by
  apply sim_of_pre n 9 d a b hn (by decide) _ 4 (by omega)
  intro w i c c' r m rG mG J hi hc hI
  have hd : d % n % (n + 5) = d % n := Nat.mod_eq_of_lt (by have := Nat.mod_lt d hn; omega)
  have ha : a % n % (n + 5) = a % n := Nat.mod_eq_of_lt (by have := Nat.mod_lt a hn; omega)
  have h3 : (n + 3) % (n + 5) = n + 3 := Nat.mod_eq_of_lt (by omega)
  have h1 : (n + 1) % (n + 5) = n + 1 := Nat.mod_eq_of_lt (by omega)
  have hxa := hI.2.2.1 (a % n) (Nat.mod_lt _ hn)
  have hW := hI.2.2.2.2.2.1
  have hgl := hI.2.1
  have hmG := hI.2.2.2.2.2.2.2.2
  have hda : ¬ (n + 3 = a % n) := by have := Nat.mod_lt a hn; omega
  by_cases hx : w ≤ r.getD (a % n) 0
  · refine ⟨rG.set (n+3) (min 1 c'), J, le_rfl, inv_spare n w c c' i r m rG mG hI _ _ (Or.inr rfl), ?_⟩
    show (pS (pA (n+5) 6 (n+3) (n+1) (a % n)) (pI (n+5) (n+3) (pA (n+5) 7 (d % n) (a % n) 0) (pA (n+5) 0 (d % n) 0 0))) c' (J + 1 + 1 + 1 + 1) [] rG mG = _
    simp only [pS, evA _ _ _ _ _ _ _ _ _ _ (by decide : (6:ℕ) ≠ 8), Option.bind_some, val, h3, h1, ha, hW, hxa, if_pos hx, pI]
    simp only [gs, hgl, show n + 3 < n + 5 by omega, and_self, if_true, show min 1 c' = 1 by omega, one_ne_zero, if_false]
    simp only [evA _ _ _ _ _ _ _ _ _ _ (by decide : (0:ℕ) ≠ 8), val, hd]
    have : i.getD (r.getD (a % n) 0) false = false := by
      exact List.getD_eq_default _ _ (by omega)
    rw [this]; rfl
  · refine ⟨rG.set (n+3) (min 0 c'), J + 1, by omega, inv_spare n w c c' i r m rG mG hI _ _ (Or.inr rfl), ?_⟩
    show (pS (pA (n+5) 6 (n+3) (n+1) (a % n)) (pI (n+5) (n+3) (pA (n+5) 7 (d % n) (a % n) 0) (pA (n+5) 0 (d % n) 0 0))) c' (J + 1 + 1 + 1 + 1) [] rG mG = _
    simp only [pS, evA _ _ _ _ _ _ _ _ _ _ (by decide : (6:ℕ) ≠ 8), Option.bind_some, val, h3, h1, ha, hW, hxa, if_neg hx, pI]
    simp only [gs, hgl, show n + 3 < n + 5 by omega, and_self, if_true, show min 0 c' = 0 by omega]
    simp only [evA _ _ _ _ _ _ _ _ _ _ (by decide : (7:ℕ) ≠ 8), val, hd, ha]
    simp only [gs, hda, false_and, if_false, hxa, hmG]
    have : (i ++ m ++ replicate (c' - c) false).getD (r.getD (a % n) 0) false = i.getD (r.getD (a % n) 0) false := by
      rw [List.append_assoc, List.getD_append _ _ _ _ (by omega)]
    rw [this]

theorem mem_write (i m : List Bool) (z : ℕ) (y : ℕ) (b : Bool) (hy : y < m.length) :
    (i ++ m ++ replicate z false).set (i.length + y) b = i ++ m.set y b ++ replicate z false := by
  rw [List.append_assoc, List.set_append_right _ _ (by omega), Nat.add_sub_cancel_left,
    List.set_append_left _ _ hy, List.append_assoc]

def blk8 (n d a : ℕ) : M := pS (pA (n+5) 6 (n+3) n (d % n))
  (pI (n+5) (n+3) (pS (pA (n+5) 1 (n+2) (n+1) (d % n)) (pA (n+5) 8 (n+2) (a % n) 0)) p0)

theorem sim_op8 (n d a b : ℕ) (hn : 0 < n) : Sim n (pA n 8 d a b) (blk8 n d a) := by
  intro w i c c' k r m kG rG mG k' r' m' hi hc hI hk hF
  cases k with
  | zero => simp [pA] at hF
  | succ k0 =>
    rw [ev8] at hF
    simp only [Option.some.injEq, Prod.mk.injEq] at hF
    obtain ⟨rfl, rfl, rfl⟩ := hF
    obtain ⟨J, rfl⟩ : ∃ J, kG = J + 1 + 1 + 1 + 1 := ⟨kG - 4, by omega⟩
    have hd : d % n % (n + 5) = d % n := Nat.mod_eq_of_lt (by have := Nat.mod_lt d hn; omega)
    have ha : a % n % (n + 5) = a % n := Nat.mod_eq_of_lt (by have := Nat.mod_lt a hn; omega)
    have h3 : (n + 3) % (n + 5) = n + 3 := Nat.mod_eq_of_lt (by omega)
    have h2 : (n + 2) % (n + 5) = n + 2 := Nat.mod_eq_of_lt (by omega)
    have h1 : (n + 1) % (n + 5) = n + 1 := Nat.mod_eq_of_lt (by omega)
    have h0 : n % (n + 5) = n := Nat.mod_eq_of_lt (by omega)
    have hxd := hI.2.2.1 (d % n) (Nat.mod_lt _ hn)
    have hxa := hI.2.2.1 (a % n) (Nat.mod_lt _ hn)
    have hle := hI.2.2.2.1 (d % n)
    obtain ⟨hrl, hgl, hag, hle', hC, hW, hZ, hml, hmG⟩ := hI
    have hdn : ¬ (n + 3 = d % n) := by have := Nat.mod_lt d hn; omega
    have hdn2 : ¬ (n + 2 = d % n) := by have := Nat.mod_lt d hn; omega
    have han2 : ¬ (n + 2 = a % n) := by have := Nat.mod_lt a hn; omega
    have han3 : ¬ (n + 3 = a % n) := by have := Nat.mod_lt a hn; omega
    by_cases hy : c ≤ r.getD (d % n) 0
    · have hyc : r.getD (d % n) 0 = c := by omega
      refine ⟨J + 1, rG.set (n+3) (min 1 c'), mG, ?_, ?_, by omega⟩
      · simp only [blk8, pS, evA _ _ _ _ _ _ _ _ _ _ (by decide : (6:ℕ) ≠ 8), Option.bind_some, val, h3, h0, hd, hC, hxd, if_pos hy, pI]
        simp only [gs, hgl, show n + 3 < n + 5 by omega, and_self, if_true, show min 1 c' = 1 by omega, one_ne_zero, if_false, p0]
      · have hm : m.set (r.getD (d % n) 0) (decide (r.getD (a % n) 0 ≠ 0)) = m :=
          List.set_eq_of_length_le (by omega)
        rw [hm]
        exact inv_spare n w c c' i r m rG mG ⟨hrl, hgl, hag, hle', hC, hW, hZ, hml, hmG⟩ _ _ (Or.inr rfl)
    · refine ⟨J, (rG.set (n+3) (min 0 c')).set (n+2) (min (w + r.getD (d % n) 0) c'),
        mG.set (w + r.getD (d % n) 0) (decide (r.getD (a % n) 0 ≠ 0)), ?_, ?_, by omega⟩
      · simp only [blk8, pS, evA _ _ _ _ _ _ _ _ _ _ (by decide : (6:ℕ) ≠ 8), Option.bind_some, val, h3, h0, hd, hC, hxd, if_neg hy, pI]
        simp only [gs, hgl, show n + 3 < n + 5 by omega, and_self, if_true, show min 0 c' = 0 by omega]
        simp only [evA _ _ _ _ _ _ _ _ _ _ (by decide : (1:ℕ) ≠ 8), val, h1, h2, hd, ev8, ha, Option.bind_some]
        simp only [gs, List.length_set, hgl, show n + 2 < n + 5 by omega, and_self, if_true, show ¬ (n + 3 = n + 1) by omega, false_and, if_false, hW, hdn, hdn2, han2, han3, hxd, hxa]
        rw [show min (w + r.getD (d % n) 0) c' = w + r.getD (d % n) 0 by omega]
      · have hI0 : Inv n w c c' i r m ((rG.set (n+3) (min 0 c')).set (n+2) (min (w + r.getD (d % n) 0) c')) mG :=
          inv_spare n w c c' i r m _ mG (inv_spare n w c c' i r m rG mG ⟨hrl, hgl, hag, hle', hC, hW, hZ, hml, hmG⟩ _ _ (Or.inr rfl)) _ _ (Or.inl rfl)
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, -, -⟩ := hI0
        refine ⟨a1, a2, a3, a4, a5, a6, a7, by simp [hml], ?_⟩
        rw [hmG, ← hi, mem_write _ _ _ _ _ (by omega)]

def blk (n o d a b : ℕ) : M :=
  if o ≤ 6 then pS (pA (n+5) o (d % n) (if o = 0 then a else a % n) (b % n)) (cap n (d % n))
  else if o = 7 then pS (pS (pA (n+5) 1 (n+3) (n+1) (a % n)) (pA (n+5) 7 (d % n) (n+3) 0)) (cap n (d % n))
  else if o = 8 then blk8 n d a
  else pS (pS (pA (n+5) 6 (n+3) (n+1) (a % n)) (pI (n+5) (n+3) (pA (n+5) 7 (d % n) (a % n) 0) (pA (n+5) 0 (d % n) 0 0))) (cap n (d % n))

theorem sim_blk (n o d a b : ℕ) (hn : 0 < n) (ho : o < 10) : Sim n (pA n o d a b) (blk n o d a b) := by
  unfold blk
  by_cases h6 : o ≤ 6
  · rw [if_pos h6]; exact sim_arith n o d a b hn h6
  rw [if_neg h6]
  by_cases h7 : o = 7
  · subst h7; rw [if_pos rfl]; exact sim_op7 n d a b hn
  rw [if_neg h7]
  by_cases h8 : o = 8
  · subst h8; rw [if_pos rfl]; exact sim_op8 n d a b hn
  rw [if_neg h8]
  obtain rfl : o = 9 := by omega
  exact sim_op9 n d a b hn

theorem inP_pS (n mo : ℕ) (g1 g2 : M) (h1 : InP n mo g1) (h2 : InP n mo g2) : InP n mo (pS g1 g2) :=
  fun P a0 aA aS aI aW => aS _ _ (h1 P a0 aA aS aI aW) (h2 P a0 aA aS aI aW)
theorem inP_pI (n mo q : ℕ) (g1 g2 : M) (h1 : InP n mo g1) (h2 : InP n mo g2) : InP n mo (pI n q g1 g2) :=
  fun P a0 aA aS aI aW => aI _ _ _ (h1 P a0 aA aS aI aW) (h2 P a0 aA aS aI aW)
theorem inP_pW (n mo q : ℕ) (g : M) (h : InP n mo g) : InP n mo (pW n q g) :=
  fun P a0 aA aS aI aW => aW _ _ (h P a0 aA aS aI aW)
theorem inP_p0 (n mo : ℕ) : InP n mo p0 := fun P a0 _ _ _ _ => a0
theorem inP_pA (n mo o d a b : ℕ) (h : o < mo) : InP n mo (pA n o d a b) := fun P _ aA _ _ _ => aA o d a b h

theorem inP_blk (n o d a b : ℕ) : InP (n+5) 9 (blk n o d a b) := by
  intro P a0 aA aS aI aW
  unfold blk cap blk8
  split_ifs <;> repeat (first | exact a0 | apply aS | apply aI | (apply aA; omega))

theorem compile (n : ℕ) (hn : 0 < n) (F : M) (hF : InP n 10 F) : ∃ G, InP (n+5) 9 G ∧ Sim n F G := by
  apply hF (fun F => ∃ G, InP (n+5) 9 G ∧ Sim n F G)
  · exact ⟨p0, inP_p0 _ _, sim_p0 n⟩
  · intro o d a b ho; exact ⟨blk n o d a b, inP_blk n o d a b, sim_blk n o d a b hn ho⟩
  · rintro g1 g2 ⟨G1, h1, s1⟩ ⟨G2, h2, s2⟩; exact ⟨pS G1 G2, inP_pS _ _ _ _ h1 h2, sim_pS n _ _ _ _ s1 s2⟩
  · rintro q g1 g2 ⟨G1, h1, s1⟩ ⟨G2, h2, s2⟩; exact ⟨pI (n+5) (q % n) G1 G2, inP_pI _ _ _ _ _ h1 h2, sim_pI n q hn _ _ _ _ s1 s2⟩
  · rintro q gb ⟨GB, h1, s1⟩; exact ⟨pW (n+5) (q % n) GB, inP_pW _ _ _ _ h1, sim_pW n q hn _ _ s1⟩

def rep (n : ℕ) : ℕ → M
  | 0 => p0
  | j+1 => pS (rep n j) (pA (n+5) 3 n n 0)

def setup (n K : ℕ) : M := pS (pA (n+5) 0 n 1 0) (pS (rep n K) (pS (pA (n+5) 1 n n 0) (pA (n+5) 1 (n+1) 0 (n+4))))

theorem rep_ok (n w c' : ℕ) (hn : 0 < n) (rG : List ℕ) (mG : List Bool) (h0 : rG.getD 0 0 = w) (hl : rG.length = n + 5) (hw : 1 ≤ w) :
    ∀ j f, w ^ j ≤ c' → rep n j c' (f + j) [] (rG.set n 1) mG = some (f, rG.set n (w ^ j), mG) := by
  intro j
  induction j with
  | zero => intro f _; simp [rep, p0]
  | succ j ih =>
    intro f hj
    have hj' : w ^ j ≤ c' := le_trans (Nat.pow_le_pow_right hw (by omega)) hj
    rw [show f + (j + 1) = (f + 1) + j by omega]
    simp only [rep, pS, ih (f+1) hj', Option.bind_some, evA _ _ _ _ _ _ _ _ _ _ (by decide : (3:ℕ) ≠ 8), val,
      Nat.mod_eq_of_lt (by omega : n < n + 5), Nat.mod_eq_of_lt (by omega : 0 < n + 5), List.set_set]
    rw [gs, gs, if_pos ⟨rfl, by omega⟩, if_neg (by omega), h0, ← pow_succ, min_eq_left hj]

theorem setup_ok (n K w c' : ℕ) (hn : 0 < n) (rG : List ℕ) (mG : List Bool) (h0 : rG.getD 0 0 = w) (hl : rG.length = n + 5)
    (h4 : rG.getD (n+4) 0 = 0) (hw : 1 ≤ w) (hc : w ^ K + w ≤ c') (f : ℕ) :
    setup n K c' (f + (K + 3)) [] rG mG = some (f, (rG.set n (w ^ K + w)).set (n+1) w, mG) := by
  have hK : ∀ t ≤ K, w ^ t ≤ c' := fun t ht => by
    have := Nat.pow_le_pow_right hw ht; omega
  rw [show f + (K + 3) = (f + 1 + 1 + K) + 1 by omega]
  simp only [setup, pS, evA _ _ _ _ _ _ _ _ _ _ (by decide : (0:ℕ) ≠ 8), Option.bind_some, val,
    Nat.mod_eq_of_lt (by omega : n < n + 5), show min 1 c' = 1 by have := hK 0 (by omega); simp at this; omega]
  rw [rep_ok n w c' hn rG mG h0 hl hw K (f + 1 + 1) (hK K le_rfl)]
  simp only [Option.bind_some, evA _ _ _ _ _ _ _ _ _ _ (by decide : (1:ℕ) ≠ 8), val,
    Nat.mod_eq_of_lt (by omega : n < n + 5), Nat.mod_eq_of_lt (by omega : 0 < n + 5),
    Nat.mod_eq_of_lt (by omega : n + 1 < n + 5), Nat.mod_eq_of_lt (by omega : n + 4 < n + 5), List.set_set]
  rw [gs, gs, if_pos ⟨rfl, by omega⟩, if_neg (by omega), h0, min_eq_left hc]
  try simp only [List.set_set]
  rw [gs, gs, if_neg (by omega), if_neg (by omega), h4, Nat.add_zero, min_eq_left (by omega), h0]
  rfl

theorem inP_rep (n j : ℕ) : InP (n+5) 9 (rep n j) := by
  induction j with
  | zero => exact inP_p0 _ _
  | succ j ih => exact inP_pS _ _ _ _ ih (inP_pA _ _ _ _ _ _ (by decide))

theorem inP_setup (n K : ℕ) : InP (n+5) 9 (setup n K) :=
  inP_pS _ _ _ _ (inP_pA _ _ _ _ _ _ (by decide)) (inP_pS _ _ _ _ (inP_rep n K)
    (inP_pS _ _ _ _ (inP_pA _ _ _ _ _ _ (by decide)) (inP_pA _ _ _ _ _ _ (by decide))))

theorem fuel_ineq (K w : ℕ) (hw : K + 12 ≤ w) : 8 * (w ^ K + w) + K + 3 ≤ w ^ (K + 2) + w := by
  have hX : 1 ≤ w ^ K := Nat.one_le_pow _ _ (by omega)
  have hpow : w ^ (K + 2) = w ^ K * (w * w) := by ring
  have hww : 7 * w + K + 11 ≤ w * w := by nlinarith
  rw [hpow]
  nlinarith [Nat.mul_le_mul_left (w ^ K) hww, Nat.mul_le_mul_right w hX, Nat.mul_le_mul_right K hX]

theorem claim : Claim := by
  intro K R F hF
  obtain ⟨G0, hG0, hsim⟩ := compile (R+1) (by omega) F hF
  refine ⟨K + 2, R + 5, pS (setup (R+1) K) G0, ?_, ?_⟩
  · rw [show R + 5 + 1 = R + 1 + 5 by omega]
    exact inP_pS _ _ _ _ (inP_setup _ _) hG0
  · filter_upwards [eventually_ge_atTop (K + 12)] with w hw
    intro i hi rem r' m' hF'
    have hfu := fuel_ineq K w hw
    have hX : 1 ≤ w ^ K := Nat.one_le_pow _ _ (by omega)
    set c := w ^ K + w with hcdef
    set c' := w ^ (K + 2) + w with hc'def
    let rG0 : List ℕ := w :: replicate (R + 5) 0
    have h0 : rG0.getD 0 0 = w := rfl
    have hl : rG0.length = R + 1 + 5 := by simp [rG0]
    have h4 : rG0.getD (R + 1 + 4) 0 = 0 := by
      simp [rG0, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    have hs := setup_ok (R+1) K w c' (by omega) rG0 (i ++ replicate c' false) h0 hl h4 (by omega) (by omega) (c' - (K+3))
    rw [show c' - (K + 3) + (K + 3) = c' by omega] at hs
    set rG1 := (rG0.set (R+1) (w ^ K + w)).set (R + 1 + 1) w
    have hInv : Inv (R+1) w c c' i (w :: replicate R 0) (replicate c false) rG1 (i ++ replicate c' false) := by
      refine ⟨by simp, by simp [rG1, hl], ?_, ?_, ?_, ?_, ?_, by simp, ?_⟩
      · intro j hj
        rw [gs, gs, if_neg (by omega), if_neg (by omega)]
        rcases j with _ | j
        · rfl
        · simp [rG0, List.getD_eq_getElem?_getD, List.getElem?_replicate]
          split_ifs <;> simp
      · intro j
        rcases j with _ | j
        · show w ≤ c; omega
        · simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
          split_ifs <;> simp
      · rw [gs, gs, if_neg (by omega), if_pos ⟨rfl, by omega⟩]
      · rw [gs, if_pos ⟨rfl, by simp [hl]⟩]
      · rw [gs, gs, if_neg (by omega), if_neg (by omega)]; exact h4
      · rw [List.append_assoc, ← List.replicate_add, Nat.add_sub_cancel' (by omega)]
    obtain ⟨kG', rG', mG', hG, hI', -⟩ := hsim w i c c' c (w :: replicate R 0) (replicate c false)
      (c' - (K+3)) rG1 (i ++ replicate c' false) rem r' m' hi (by omega) hInv (by omega) hF'
    refine ⟨kG', rG', mG', ?_, ?_⟩
    · show (pS (setup (R+1) K) G0) c' c' [] rG0 (i ++ replicate c' false) = _
      simp only [pS, hs, Option.bind_some]
      exact hG
    · rw [hI'.2.2.1 0 (by omega)]

end OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1

private theorem inputElimination : OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro K R M' InP' F hF
  exact OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1.claim K R F hF

-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f59e27b901562c680d47c26e70b6c3d161d3b71f/proofs/Erdos78.erdos_78.variants.li.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.lean
-- Base-(c+1) integer register-packing compiler from (R+1) registers down to 7 registers.

open Filter
open List (replicate)

namespace OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2

abbrev M := ℕ → ℕ → List Bool → List ℕ → List Bool → Option (ℕ × List ℕ × List Bool)

def p0 : M := fun _ f _ r m => some (f, r, m)

def pA (n o d a b : ℕ) : M := fun c f i r m =>
  match f with
  | 0 => none
  | k + 1 =>
    let x := r.getD (a % n) 0
    let y := r.getD (b % n) 0
    let w v := some (k, r.set (d % n) (min v c), m)
    match o with
    | 0 => w a | 1 => w (x + y) | 2 => w (x - y) | 3 => w (x * y) | 4 => w (x / y)
    | 5 => w (x % y) | 6 => w (if x ≤ y then 1 else 0) | 7 => w (if m.getD x false then 1 else 0)
    | 8 => some (k, r, m.set (r.getD (d % n) 0) (x ≠ 0)) | _ => w (if i.getD x false then 1 else 0)

def pS (g1 g2 : M) : M := fun c f i r m => (g1 c f i r m).bind fun (k, r1, m1) => g2 c k i r1 m1

def pI (n q : ℕ) (g1 g2 : M) : M := fun c f i r m =>
  match f with
  | 0 => none
  | k + 1 =>
    if r.getD (q % n) 0 = 0 then g1 c k i r m
    else match g2 c k i r m with | some (k' + 1, r2, m2) => some (k', r2, m2) | _ => none

def stepW (n q : ℕ) (gb : M) (c : ℕ) (i : List Bool)
    (st : Option (Bool × ℕ × List ℕ × List Bool)) (_ : ℕ) :
    Option (Bool × ℕ × List ℕ × List Bool) :=
  match st with
  | some (false, k + 1, r, m) =>
    if r.getD (q % n) 0 = 0 then some (true, k, r, m)
    else match gb c k i r m with | some (k' + 1, r', m') => some (false, k', r', m') | _ => none
  | _ => st

def pW (n q : ℕ) (gb : M) : M := fun c f i r m =>
  ((List.range (f + 1)).foldl (stepW n q gb c i) (some (false, f, r, m))).bind
    fun (dn, k, r, m) => if dn then some (k, r, m) else none

def InP (n mo : ℕ) (F : M) : Prop :=
  ∀ P : M → Prop, P p0 → (∀ o d a b, o < mo → P (pA n o d a b)) →
    (∀ g1 g2, P g1 → P g2 → P (pS g1 g2)) → (∀ q g1 g2, P g1 → P g2 → P (pI n q g1 g2)) →
    (∀ q gb, P gb → P (pW n q gb)) → P F

def Claim : Prop :=
  ∀ K R : ℕ, ∀ G : M, InP (R + 1) 9 G → ∃ K' : ℕ, ∃ G' : M, InP 7 9 G' ∧
    ∀ᶠ w : ℕ in atTop, ∀ i : List Bool, i.length = w → ∀ rem r' m',
      G (w ^ K + w) (w ^ K + w) [] (w :: replicate R 0) (i ++ replicate (w ^ K + w) false) = some (rem, r', m') →
      ∃ remS rS mS, G' (w ^ K' + w) (w ^ K' + w) [] (w :: replicate 7 0) (i ++ replicate (w ^ K' + w) false) = some (remS, rS, mS) ∧
        mS.headD false = decide (r'.getD 0 0 ≠ 0)

theorem gs (l : List ℕ) (i j v : ℕ) :
    (l.set i v).getD j 0 = if i = j ∧ i < l.length then v else l.getD j 0 := by
  by_cases h1 : i = j
  · subst h1
    by_cases h2 : i < l.length
    · simp [h2]
    · rw [List.set_eq_of_length_le (by omega)]; simp [h2]
  · simp [h1, List.getD_eq_getElem?_getD]

def val (o a x y : ℕ) (m i : List Bool) : ℕ :=
  match o with
  | 0 => a | 1 => x + y | 2 => x - y | 3 => x * y | 4 => x / y
  | 5 => x % y | 6 => if x ≤ y then 1 else 0
  | 7 => if m.getD x false then 1 else 0 | _ => if i.getD x false then 1 else 0

theorem evA (n o d a b c k : ℕ) (i : List Bool) (r : List ℕ) (m : List Bool) (ho : o ≠ 8) :
    pA n o d a b c (k + 1) i r m =
      some (k, r.set (d % n) (min (val o a (r.getD (a % n) 0) (r.getD (b % n) 0) m i) c), m) := by
  rcases o with _ | _ | _ | _ | _ | _ | _ | _ | _ | o <;> first | rfl | exact absurd rfl ho

theorem ev8 (n d a b c k : ℕ) (i : List Bool) (r : List ℕ) (m : List Bool) :
    pA n 8 d a b c (k + 1) i r m = some (k, r, m.set (r.getD (d % n) 0) (r.getD (a % n) 0 ≠ 0)) := rfl

def pack (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + B * pack B xs

theorem pack_replicate_zero (B : ℕ) : ∀ k, pack B (replicate k 0) = 0
  | 0 => rfl
  | k + 1 => by simp [replicate, pack, pack_replicate_zero B k]

theorem pack_lt (B : ℕ) : ∀ (r : List ℕ), (∀ j, r.getD j 0 < B) → pack B r < B ^ r.length
  | [], hr => by
    have h0 : 0 < B := by simpa using hr 0
    simp [pack]
  | x :: xs, hr => by
    have hx : x < B := by simpa [List.getD_cons_zero] using hr 0
    have hxs : ∀ j, xs.getD j 0 < B := fun j => by simpa [List.getD_cons_succ] using hr (j + 1)
    have ih := pack_lt B xs hxs
    have h1 : B * (pack B xs + 1) ≤ B * B ^ xs.length := Nat.mul_le_mul_left B ih
    have h2 : B * B ^ xs.length = B ^ (xs.length + 1) := by ring
    simp only [pack, List.length_cons]
    linarith

theorem pack_div_drop (B : ℕ) (hB : 0 < B) (r : List ℕ) (hr : ∀ j, r.getD j 0 < B) :
    pack B r / B = pack B (r.drop 1) := by
  cases r with
  | nil => simp [pack]
  | cons x xs =>
    have hx : x < B := by simpa [List.getD_cons_zero] using hr 0
    simp only [pack, List.drop]
    rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hx, Nat.zero_add]

theorem pack_mod (B : ℕ) (r : List ℕ) (hr : ∀ j, r.getD j 0 < B) :
    pack B r % B = r.getD 0 0 := by
  cases r with
  | nil => simp [pack]
  | cons x xs =>
    have hx : x < B := by simpa [List.getD_cons_zero] using hr 0
    simp only [pack, List.getD_cons_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem getD_drop_zero : ∀ (idx : ℕ) (r : List ℕ), (r.drop idx).getD 0 0 = r.getD idx 0
  | 0, _ => rfl
  | _ + 1, [] => by simp
  | j + 1, _ :: xs => getD_drop_zero j xs

theorem getD_drop_lt (B : ℕ) : ∀ (idx : ℕ) (r : List ℕ), (∀ j, r.getD j 0 < B) →
    ∀ j, (r.drop idx).getD j 0 < B
  | 0, _, hr, j => hr j
  | _ + 1, [], hr, _ => by simpa using hr 0
  | k + 1, _ :: xs, hr, j =>
    getD_drop_lt B k xs (fun t => by simpa [List.getD_cons_succ] using hr (t + 1)) j

theorem term_le_pack (B : ℕ) : ∀ (r : List ℕ) (i : ℕ), i < r.length →
    r.getD i 0 * B ^ i ≤ pack B r
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => by simp [pack]
  | _ :: xs, j + 1, hi => by
    have ih := term_le_pack B xs j (by simpa using hi)
    simp only [pack, List.getD_cons_succ]
    have hmul : B * (xs.getD j 0 * B ^ j) ≤ B * pack B xs := Nat.mul_le_mul_left B ih
    have heq : xs.getD j 0 * B ^ (j + 1) = B * (xs.getD j 0 * B ^ j) := by ring
    omega

theorem pack_set (B : ℕ) : ∀ (r : List ℕ) (i v : ℕ), i < r.length →
    pack B (r.set i v) + r.getD i 0 * B ^ i = pack B r + v * B ^ i
  | [], _, _, hi => by simp at hi
  | _ :: _, 0, _, _ => by simp [pack]; ring
  | _ :: xs, j + 1, v, hi => by
    have ih := pack_set B xs j v (by simpa using hi)
    have hmul : B * (pack B (xs.set j v) + xs.getD j 0 * B ^ j) =
        B * (pack B xs + v * B ^ j) := congrArg (B * ·) ih
    rw [Nat.mul_add, Nat.mul_add] at hmul
    simp only [List.set_cons_succ, pack, List.getD_cons_succ]
    have h1 : xs.getD j 0 * B ^ (j + 1) = B * (xs.getD j 0 * B ^ j) := by ring
    have h2 : v * B ^ (j + 1) = B * (v * B ^ j) := by ring
    omega

def Inv (n c c' : ℕ) (r : List ℕ) (m : List Bool) (rG : List ℕ) (mG : List Bool) : Prop :=
  r.length = n ∧ rG.length = 8 ∧ (∀ j, r.getD j 0 ≤ c) ∧
  rG.getD 0 0 = pack (c + 1) r ∧ rG.getD 1 0 = c ∧ rG.getD 2 0 = c + 1 ∧ rG.getD 3 0 = 0 ∧
  c < m.length ∧ (c + 1) ^ n ≤ c' ∧ mG = m ++ replicate (c' - c) false

theorem inv_c_lt (n c c' : ℕ) (r : List ℕ) (m : List Bool) (rG : List ℕ) (mG : List Bool)
    (hI : Inv n c c' r m rG mG) (hn : 0 < n) : c + 1 ≤ c' := by
  have h1 : (c + 1) ^ 1 ≤ (c + 1) ^ n := Nat.pow_le_pow_right (by omega) hn
  have h2 := hI.2.2.2.2.2.2.2.2.1
  simpa using le_trans h1 h2

theorem inv_pack_le (n c c' : ℕ) (r : List ℕ) (m : List Bool) (rG : List ℕ) (mG : List Bool)
    (hI : Inv n c c' r m rG mG) : pack (c + 1) r ≤ c' := by
  have hlt : pack (c + 1) r < (c + 1) ^ r.length :=
    pack_lt (c + 1) r (fun j => Nat.lt_succ_of_le (hI.2.2.1 j))
  rw [hI.1] at hlt
  exact le_trans (le_of_lt hlt) hI.2.2.2.2.2.2.2.2.1

theorem inv_spare (n c c' : ℕ) (r : List ℕ) (m : List Bool) (rG : List ℕ) (mG : List Bool)
    (hI : Inv n c c' r m rG mG) (t s : ℕ) (ht : t = 4 ∨ t = 5 ∨ t = 6) :
    Inv n c c' r m (rG.set t s) mG := by
  obtain ⟨hrl, hgl, hle, hP, hC, hB, hZ, hml, hcp, hmG⟩ := hI
  refine ⟨hrl, by simp [hgl], hle, ?_, ?_, ?_, ?_, hml, hcp, hmG⟩
  · rw [gs, if_neg (by omega)]; exact hP
  · rw [gs, if_neg (by omega)]; exact hC
  · rw [gs, if_neg (by omega)]; exact hB
  · rw [gs, if_neg (by omega)]; exact hZ

def repDiv (dst : ℕ) : ℕ → M
  | 0 => p0
  | j + 1 => pS (pA 7 4 dst dst 2) (repDiv dst j)

def getReg (dst idx : ℕ) : M :=
  pS (pA 7 1 dst 0 3) (pS (repDiv dst idx) (pA 7 5 dst dst 2))

theorem repDiv_ok (dst : ℕ) (hdst : dst = 4 ∨ dst = 5 ∨ dst = 6) (B c' : ℕ) (hB : 0 < B) :
    ∀ (idx : ℕ) (r : List ℕ) (rG : List ℕ) (mG : List Bool) (f : ℕ),
      rG.length = 8 → rG.getD 2 0 = B → (∀ j, r.getD j 0 < B) → pack B r ≤ c' →
      repDiv dst idx c' (f + idx) [] (rG.set dst (pack B r)) mG =
        some (f, rG.set dst (pack B (r.drop idx)), mG)
  | 0, r, rG, mG, f, _, _, _, _ => by simp [repDiv, p0]
  | j + 1, r, rG, mG, f, hgl, hBreg, hr, hple => by
    have hd7 : dst % 7 = dst := Nat.mod_eq_of_lt (by omega)
    have hdiv : pack B r / B = pack B (r.drop 1) := pack_div_drop B hB r hr
    have hple1 : pack B (r.drop 1) ≤ c' := by
      rw [← hdiv]; exact le_trans (Nat.div_le_self _ _) hple
    have hr1 : ∀ t, (r.drop 1).getD t 0 < B := getD_drop_lt B 1 r hr
    rw [show f + (j + 1) = (f + j) + 1 by omega]
    simp only [repDiv, pS, evA _ _ _ _ _ _ _ _ _ _ (by decide : (4 : ℕ) ≠ 8), val,
      hd7, show 2 % 7 = 2 by decide, Option.bind_some]
    rw [gs, gs, if_pos ⟨rfl, by simp [hgl]; omega⟩, if_neg (by omega), hBreg, hdiv, min_eq_left hple1, List.set_set]
    rw [repDiv_ok dst hdst B c' hB j (r.drop 1) rG mG f hgl hBreg hr1 hple1, List.drop_drop, Nat.add_comm]

theorem getReg_ok (n c c' : ℕ) (hn : 0 < n) (r : List ℕ) (m : List Bool) (rG : List ℕ) (mG : List Bool)
    (hI : Inv n c c' r m rG mG) (dst : ℕ) (hdst : dst = 4 ∨ dst = 5 ∨ dst = 6) (idx f : ℕ) :
    getReg dst idx c' (f + (idx + 2)) [] rG mG = some (f, rG.set dst (r.getD idx 0), mG) := by
  have hd7 : dst % 7 = dst := Nat.mod_eq_of_lt (by omega)
  have hcp1 : c + 1 ≤ c' := inv_c_lt n c c' r m rG mG hI hn
  have hple : pack (c + 1) r ≤ c' := inv_pack_le n c c' r m rG mG hI
  have hrlt : ∀ j, r.getD j 0 < c + 1 := fun j => Nat.lt_succ_of_le (hI.2.2.1 j)
  obtain ⟨_, hgl, hle, hP, _, hB, hZ, _, _, _⟩ := hI
  rw [show f + (idx + 2) = ((f + 1) + idx) + 1 by omega]
  simp only [getReg, pS, evA _ _ _ _ _ _ _ _ _ _ (by decide : (1 : ℕ) ≠ 8), val,
    hd7, show 0 % 7 = 0 by decide, show 3 % 7 = 3 by decide, hP, hZ, Nat.add_zero,
    min_eq_left hple, Option.bind_some]
  rw [repDiv_ok dst hdst (c + 1) c' (by omega) idx r rG mG (f + 1) hgl hB hrlt hple]
  simp only [Option.bind_some, evA _ _ _ _ _ _ _ _ _ _ (by decide : (5 : ℕ) ≠ 8), val,
    hd7, show 2 % 7 = 2 by decide, List.set_set]
  rw [gs, gs, if_pos ⟨rfl, by simp [hgl]; omega⟩, if_neg (by omega), hB,
    pack_mod (c + 1) (r.drop idx) (getD_drop_lt (c + 1) idx r hrlt),
    getD_drop_zero, min_eq_left (le_trans (hle idx) (by omega))]

def cap4 : M := pS (pA 7 2 5 1 4) (pA 7 2 4 1 5)

def repMul : ℕ → M
  | 0 => pA 7 0 6 1 0
  | j + 1 => pS (repMul j) (pA 7 3 6 6 2)

theorem repMul_ok (B c' : ℕ) (hB : 0 < B) (h1 : 1 ≤ c') :
    ∀ (idx : ℕ) (rG : List ℕ) (mG : List Bool) (f : ℕ),
      rG.length = 8 → rG.getD 2 0 = B → B ^ idx ≤ c' →
      repMul idx c' (f + (idx + 1)) [] rG mG = some (f, rG.set 6 (B ^ idx), mG)
  | 0, rG, mG, f, _, _, _ => by
    simp only [repMul, evA _ _ _ _ _ _ _ _ _ _ (by decide : (0 : ℕ) ≠ 8), val,
      show 6 % 7 = 6 by decide, pow_zero, min_eq_left h1]
  | j + 1, rG, mG, f, hgl, hBreg, hpow => by
    have hpow' : B ^ j ≤ c' := le_trans (Nat.pow_le_pow_right hB (by omega)) hpow
    rw [show f + (j + 1 + 1) = (f + 1) + (j + 1) by omega]
    simp only [repMul, pS, repMul_ok B c' hB h1 j rG mG (f + 1) hgl hBreg hpow', Option.bind_some,
      evA _ _ _ _ _ _ _ _ _ _ (by decide : (3 : ℕ) ≠ 8), val,
      show 6 % 7 = 6 by decide, show 2 % 7 = 2 by decide, List.set_set]
    rw [gs, gs, if_pos ⟨rfl, by simp [hgl]⟩, if_neg (by omega), hBreg, ← pow_succ, min_eq_left hpow]

def setReg4 (idx : ℕ) : M :=
  pS (getReg 5 idx)
    (pS (repMul idx)
      (pS (pA 7 3 5 5 6)
        (pS (pA 7 2 0 0 5)
          (pS (pA 7 3 6 4 6)
              (pA 7 1 0 0 6)))))

def capSet4 (idx : ℕ) : M := pS cap4 (setReg4 idx)

theorem capSet4_ok (n c c' : ℕ) (r : List ℕ) (m : List Bool) (rG : List ℕ) (mG : List Bool)
    (hI : Inv n c c' r m rG mG) (idx : ℕ) (hidx : idx < n) (v f : ℕ) :
    ∃ rG', capSet4 idx c' (f + (2 * idx + 9)) [] (rG.set 4 (min v c')) mG = some (f, rG', mG) ∧
      Inv n c c' (r.set idx (min v c)) m rG' mG := by
  have hn : 0 < n := by omega
  have hcp1 : c + 1 ≤ c' := inv_c_lt n c c' r m rG mG hI hn
  have hple : pack (c + 1) r ≤ c' := inv_pack_le n c c' r m rG mG hI
  set u := min v c'
  set vc := min v c
  have hvc_eq : c - (c - u) = vc := by omega
  have hvc_le : vc ≤ c := Nat.min_le_right v c
  let rG_c1 := ((rG.set 4 u).set 5 (c - u)).set 4 vc
  have hIc1 : Inv n c c' r m rG_c1 mG :=
    inv_spare n c c' r m _ mG
      (inv_spare n c c' r m _ mG
        (inv_spare n c c' r m rG mG hI 4 u (Or.inl rfl)) 5 (c - u) (Or.inr (Or.inl rfl)))
      4 vc (Or.inl rfl)
  have hcap : cap4 c' ((f + (2 * idx + 7)) + 2) [] (rG.set 4 u) mG = some (f + (2 * idx + 7), rG_c1, mG) := by
    obtain ⟨_, hgl, _, _, hC, _, _, _, _, _⟩ := hI
    rw [show (f + (2 * idx + 7)) + 2 = (f + (2 * idx + 7) + 1) + 1 by omega]
    simp only [cap4, pS, evA _ _ _ _ _ _ _ _ _ _ (by decide : (2 : ℕ) ≠ 8), val,
      show 5 % 7 = 5 by decide, show 1 % 7 = 1 by decide, show 4 % 7 = 4 by decide, Option.bind_some]
    have hc1 : (rG.set 4 u).set 5 (min ((rG.set 4 u).getD 1 0 - (rG.set 4 u).getD 4 0) c') =
        (rG.set 4 u).set 5 (c - u) := by
      rw [gs, if_neg (by omega), gs, if_pos ⟨rfl, by simp [hgl]⟩, hC, min_eq_left (by omega : c - u ≤ c')]
    rw [hc1]
    have hc2 : ((rG.set 4 u).set 5 (c - u)).set 4
        (min (((rG.set 4 u).set 5 (c - u)).getD 1 0 - ((rG.set 4 u).set 5 (c - u)).getD 5 0) c') = rG_c1 := by
      rw [gs, if_neg (by omega), gs, if_neg (by omega), gs, if_pos ⟨rfl, by simp [hgl]⟩, hC, hvc_eq,
        min_eq_left (by omega : vc ≤ c')]
    rw [hc2]
  let rG1 := rG_c1.set 5 (r.getD idx 0)
  have hget5 : getReg 5 idx c' ((f + (idx + 5)) + (idx + 2)) [] rG_c1 mG =
      some (f + (idx + 5), rG1, mG) :=
    getReg_ok n c c' hn r m rG_c1 mG hIc1 5 (Or.inr (Or.inl rfl)) idx (f + (idx + 5))
  have hI1 : Inv n c c' r m rG1 mG := inv_spare n c c' r m rG_c1 mG hIc1 5 _ (Or.inr (Or.inl rfl))
  have hpow1 : (c + 1) ^ (idx + 1) ≤ c' :=
    le_trans (Nat.pow_le_pow_right (by omega) (by omega : idx + 1 ≤ n)) hI.2.2.2.2.2.2.2.2.1
  have hpow0 : (c + 1) ^ idx ≤ c' :=
    le_trans (Nat.pow_le_pow_right (by omega) (by omega : idx ≤ idx + 1)) hpow1
  let rG2 := rG1.set 6 ((c + 1) ^ idx)
  have hmul_step : repMul idx c' ((f + 4) + (idx + 1)) [] rG1 mG =
      some (f + 4, rG2, mG) :=
    repMul_ok (c + 1) c' (by omega) (by omega) idx rG1 mG (f + 4) hI1.2.1 hI1.2.2.2.2.2.1 hpow0
  have hold_le : r.getD idx 0 * (c + 1) ^ idx ≤ c' := by
    have hle_i : r.getD idx 0 ≤ c := hI.2.2.1 idx
    have hmul : r.getD idx 0 * (c + 1) ^ idx ≤ (c + 1) * (c + 1) ^ idx :=
      Nat.mul_le_mul_right _ (by omega)
    have hpeq : (c + 1) * (c + 1) ^ idx = (c + 1) ^ (idx + 1) := by ring
    omega
  have hv_le : vc * (c + 1) ^ idx ≤ c' := by
    have hmul : vc * (c + 1) ^ idx ≤ (c + 1) * (c + 1) ^ idx :=
      Nat.mul_le_mul_right _ (by omega)
    have hpeq : (c + 1) * (c + 1) ^ idx = (c + 1) ^ (idx + 1) := by ring
    omega
  have hsub_le : pack (c + 1) r - r.getD idx 0 * (c + 1) ^ idx ≤ c' :=
    le_trans (Nat.sub_le _ _) hple
  have hset_le : ∀ j, (r.set idx vc).getD j 0 ≤ c := by
    intro j; rw [gs]; split_ifs
    · exact hvc_le
    · exact hI.2.2.1 j
  have hpack_new_le : pack (c + 1) (r.set idx vc) ≤ c' := by
    have hlt : pack (c + 1) (r.set idx vc) < (c + 1) ^ (r.set idx vc).length :=
      pack_lt (c + 1) (r.set idx vc) (fun j => Nat.lt_succ_of_le (hset_le j))
    rw [List.length_set, hI.1] at hlt
    exact le_trans (le_of_lt hlt) hI.2.2.2.2.2.2.2.2.1
  have hpack_eq : pack (c + 1) r - r.getD idx 0 * (c + 1) ^ idx + vc * (c + 1) ^ idx =
      pack (c + 1) (r.set idx vc) := by
    have h1 := pack_set (c + 1) r idx vc (by rw [hI.1]; exact hidx)
    have h2 := term_le_pack (c + 1) r idx (by rw [hI.1]; exact hidx)
    omega
  let rG3 := rG2.set 5 (r.getD idx 0 * (c + 1) ^ idx)
  let rG4 := rG3.set 0 (pack (c + 1) r - r.getD idx 0 * (c + 1) ^ idx)
  let rG5 := rG4.set 6 (vc * (c + 1) ^ idx)
  let rG6 := rG5.set 0 (pack (c + 1) (r.set idx vc))
  have hrG_c1_4 : rG_c1.getD 4 0 = vc := by
    dsimp [rG_c1]; rw [gs, if_pos ⟨rfl, by simp [hI.2.1]⟩]
  have hrG2_0 : rG2.getD 0 0 = pack (c + 1) r := by
    dsimp [rG2]; rw [gs, if_neg (by omega)]; exact hI1.2.2.2.1
  have hrG2_4 : rG2.getD 4 0 = vc := by
    dsimp [rG2, rG1]; rw [gs, if_neg (by omega), gs, if_neg (by omega)]; exact hrG_c1_4
  have hrG2_5 : rG2.getD 5 0 = r.getD idx 0 := by
    dsimp [rG2, rG1]; rw [gs, if_neg (by omega), gs, if_pos ⟨rfl, by simp [hIc1.2.1]⟩]
  have hrG2_6 : rG2.getD 6 0 = (c + 1) ^ idx := by
    dsimp [rG2]; rw [gs, if_pos ⟨rfl, by simp [hI1.2.1]⟩]
  refine ⟨rG6, ?_, ?_⟩
  · rw [show f + (2 * idx + 9) = (f + (2 * idx + 7)) + 2 by omega]
    dsimp only [capSet4, pS]
    rw [hcap]
    dsimp only [Option.bind, setReg4, pS]
    rw [show f + (2 * idx + 7) = (f + (idx + 5)) + (idx + 2) by omega, hget5]
    dsimp only [Option.bind]
    rw [show f + (idx + 5) = (f + 4) + (idx + 1) by omega, hmul_step]
    dsimp only [Option.bind]
    rw [show f + 4 = (((f + 1) + 1) + 1) + 1 by omega]
    simp only [evA _ _ _ _ _ _ _ _ _ _ (by decide : (3 : ℕ) ≠ 8),
      evA _ _ _ _ _ _ _ _ _ _ (by decide : (2 : ℕ) ≠ 8),
      evA _ _ _ _ _ _ _ _ _ _ (by decide : (1 : ℕ) ≠ 8), val,
      show 5 % 7 = 5 by decide, show 6 % 7 = 6 by decide, show 0 % 7 = 0 by decide,
      show 4 % 7 = 4 by decide]
    have hl2 : rG2.length = 8 := by simp [rG2, hI1.2.1]
    have hs1 : rG2.set 5 (min (rG2.getD 5 0 * rG2.getD 6 0) c') = rG3 := by
      rw [hrG2_5, hrG2_6, min_eq_left hold_le]
    rw [hs1]
    have hl3 : rG3.length = 8 := by simp [rG3, hl2]
    have h3_0 : rG3.getD 0 0 = pack (c + 1) r := by
      change (rG2.set 5 _).getD 0 0 = _; rw [gs, if_neg (by omega)]; exact hrG2_0
    have h3_5 : rG3.getD 5 0 = r.getD idx 0 * (c + 1) ^ idx := by
      change (rG2.set 5 _).getD 5 0 = _; rw [gs, if_pos ⟨rfl, by rw [hl2]; decide⟩]
    have hs2 : rG3.set 0 (min (rG3.getD 0 0 - rG3.getD 5 0) c') = rG4 := by
      rw [h3_0, h3_5, min_eq_left hsub_le]
    rw [hs2]
    have hl4 : rG4.length = 8 := by simp [rG4, hl3]
    have h4_4 : rG4.getD 4 0 = vc := by
      change (rG3.set 0 _).getD 4 0 = _; rw [gs, if_neg (by omega)]
      change (rG2.set 5 _).getD 4 0 = _; rw [gs, if_neg (by omega)]; exact hrG2_4
    have h4_6 : rG4.getD 6 0 = (c + 1) ^ idx := by
      change (rG3.set 0 _).getD 6 0 = _; rw [gs, if_neg (by omega)]
      change (rG2.set 5 _).getD 6 0 = _; rw [gs, if_neg (by omega)]; exact hrG2_6
    have hs3 : rG4.set 6 (min (rG4.getD 4 0 * rG4.getD 6 0) c') = rG5 := by
      rw [h4_4, h4_6, min_eq_left hv_le]
    rw [hs3]
    have hl5 : rG5.length = 8 := by simp [rG5, hl4]
    have hs4 : rG5.set 0 (min (rG5.getD 0 0 + rG5.getD 6 0) c') = rG6 := by
      dsimp [rG5, rG4]
      rw [gs, if_neg (by omega), gs, if_pos ⟨rfl, by simp [hl3]⟩, gs, if_pos ⟨rfl, by simp [hl3]⟩,
        hpack_eq, min_eq_left hpack_new_le]
    rw [hs4]
  · obtain ⟨hrl, hgl1, _, _, hC1, hB1, hZ1, hml, hcp, hmG⟩ := hI1
    have hl6 : rG6.length = 8 := by simp [rG6, rG5, rG4, rG3, rG2, hgl1]
    refine ⟨by simp [hrl], hl6, hset_le, ?_, ?_, ?_, ?_, hml, hcp, hmG⟩
    · dsimp [rG6]; rw [gs, if_pos ⟨rfl, by simp [rG5, rG4, rG3, rG2, hgl1]⟩]
    · dsimp [rG6, rG5, rG4, rG3, rG2, rG1, rG_c1]
      repeat rw [gs, if_neg (by omega)]
      exact hI.2.2.2.2.1
    · dsimp [rG6, rG5, rG4, rG3, rG2, rG1, rG_c1]
      repeat rw [gs, if_neg (by omega)]
      exact hI.2.2.2.2.2.1
    · dsimp [rG6, rG5, rG4, rG3, rG2, rG1, rG_c1]
      repeat rw [gs, if_neg (by omega)]
      exact hI.2.2.2.2.2.2.1

def L (n : ℕ) : ℕ := 4 * n + 12

theorem L_succ (n k : ℕ) : L n * (k + 1) = L n * k + (4 * n + 12) := by
  rw [Nat.mul_succ]; rfl

def Sim (n : ℕ) (F G : M) : Prop :=
  ∀ c c' k r m kG rG mG k' r' m',
    Inv n c c' r m rG mG → L n * k + 3 ≤ kG →
    F c k [] r m = some (k', r', m') →
    ∃ kG' rG' mG', G c' kG [] rG mG = some (kG', rG', mG') ∧
      Inv n c c' r' m' rG' mG' ∧ L n * k' + 3 ≤ kG'

theorem sim_p0 (n : ℕ) : Sim n p0 p0 := by
  intro c c' k r m kG rG mG k' r' m' hI hk hF
  simp only [p0, Option.some.injEq, Prod.mk.injEq] at hF
  obtain ⟨rfl, rfl, rfl⟩ := hF
  exact ⟨kG, rG, mG, rfl, hI, hk⟩

theorem sim_pS (n : ℕ) (F1 F2 G1 G2 : M) (h1 : Sim n F1 G1) (h2 : Sim n F2 G2) :
    Sim n (pS F1 F2) (pS G1 G2) := by
  intro c c' k r m kG rG mG k' r' m' hI hk hF
  simp only [pS, Option.bind_eq_some_iff] at hF
  obtain ⟨⟨k1, r1, m1⟩, hF1, hF2⟩ := hF
  obtain ⟨kG1, rG1, mG1, hG1, hI1, hk1⟩ := h1 c c' k r m kG rG mG k1 r1 m1 hI hk hF1
  obtain ⟨kG2, rG2, mG2, hG2, hI2, hk2⟩ := h2 c c' k1 r1 m1 kG1 rG1 mG1 k' r' m' hI1 hk1 hF2
  refine ⟨kG2, rG2, mG2, ?_, hI2, hk2⟩
  simp only [pS, hG1, Option.bind_some]
  exact hG2

theorem sim_pI (n q : ℕ) (hn : 0 < n) (F1 F2 G1 G2 : M) (h1 : Sim n F1 G1) (h2 : Sim n F2 G2) :
    Sim n (pI n q F1 F2) (pS (getReg 4 (q % n)) (pI 7 4 G1 G2)) := by
  intro c c' k r m kG rG mG k' r' m' hI hk hF
  cases k with
  | zero => simp [pI] at hF
  | succ k0 =>
    have hqn : q % n < n := Nat.mod_lt q hn
    rw [L_succ] at hk
    have hL : L n * k0 + 3 + ((q % n) + 3) ≤ kG := by omega
    set j := kG - ((q % n) + 3)
    have hkG_eq : kG = (j + 1) + ((q % n) + 2) := by omega
    have hj : L n * k0 + 3 ≤ j := by omega
    let rG1 := rG.set 4 (r.getD (q % n) 0)
    have hget : getReg 4 (q % n) c' ((j + 1) + ((q % n) + 2)) [] rG mG = some (j + 1, rG1, mG) :=
      getReg_ok n c c' hn r m rG mG hI 4 (Or.inl rfl) (q % n) (j + 1)
    have hI1 : Inv n c c' r m rG1 mG := inv_spare n c c' r m rG mG hI 4 _ (Or.inl rfl)
    have ht : rG1.getD (4 % 7) 0 = r.getD (q % n) 0 := by
      rw [show 4 % 7 = 4 by decide]; dsimp [rG1]; rw [gs, if_pos ⟨rfl, by rw [hI.2.1]; decide⟩]
    by_cases h0 : r.getD (q % n) 0 = 0
    · simp only [pI, h0, if_true] at hF
      obtain ⟨kG', rG', mG', hG, hI', hk'⟩ := h1 c c' k0 r m j rG1 mG k' r' m' hI1 hj hF
      refine ⟨kG', rG', mG', ?_, hI', hk'⟩
      rw [hkG_eq]
      dsimp only [pS]
      rw [hget]
      dsimp only [Option.bind, pI]
      rw [ht, if_pos h0]
      exact hG
    · simp only [pI, h0, if_false] at hF
      rcases hF2 : F2 c k0 [] r m with _ | ⟨k2, r2, m2⟩
      · rw [hF2] at hF; simp at hF
      · rw [hF2] at hF
        cases k2 with
        | zero => simp at hF
        | succ k3 =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hF
          obtain ⟨rfl, rfl, rfl⟩ := hF
          obtain ⟨kG2, rG2, mG2, hG, hI', hk'⟩ := h2 c c' k0 r m j rG1 mG (k3 + 1) _ _ hI1 hj hF2
          rw [L_succ] at hk'
          obtain ⟨kG3, rfl⟩ : ∃ t, kG2 = t + 1 := ⟨kG2 - 1, by omega⟩
          refine ⟨kG3, rG2, mG2, ?_, hI', by omega⟩
          rw [hkG_eq]
          dsimp only [pS]
          rw [hget]
          dsimp only [Option.bind, pI]
          rw [ht, if_neg h0, hG]

def RelSt (n q c c' : ℕ) (s sG : Option (Bool × ℕ × List ℕ × List Bool)) : Prop :=
  ∀ dn k r m, s = some (dn, k, r, m) →
    (dn = false ∧ k = 0) ∨
    (dn = false ∧ ∃ kG rG mG, sG = some (false, kG, rG, mG) ∧
      Inv n c c' r m rG mG ∧ rG.getD 4 0 = r.getD (q % n) 0 ∧
      L n * k + 3 ≤ kG + ((q % n) + 2)) ∨
    (dn = true ∧ ∃ kG rG mG, sG = some (true, kG, rG, mG) ∧
      Inv n c c' r m rG mG ∧ L n * k + 3 ≤ kG)

theorem step_rel (n q : ℕ) (hn : 0 < n) (FB GB : M) (hB : Sim n FB GB) (c c' : ℕ)
    (s sG : Option (Bool × ℕ × List ℕ × List Bool)) (t : ℕ)
    (h : RelSt n q c c' s sG) :
    RelSt n q c c' (stepW n q FB c [] s t)
      (stepW 7 4 (pS GB (getReg 4 (q % n))) c' [] sG t) := by
  intro dn k r m hs
  rcases s with _ | ⟨dn0, k0, r0, m0⟩
  · simp [stepW] at hs
  rcases h dn0 k0 r0 m0 rfl with ⟨rfl, rfl⟩ | ⟨rfl, kG, rG, mG, rfl, hI, h4, hk⟩ | ⟨rfl, kG, rG, mG, rfl, hI, hk⟩
  · simp only [stepW, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl, -, -⟩ := hs
    exact Or.inl ⟨rfl, rfl⟩
  · cases k0 with
    | zero =>
      simp only [stepW, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl, -, -⟩ := hs
      exact Or.inl ⟨rfl, rfl⟩
    | succ k1 =>
      have hqn : q % n < n := Nat.mod_lt q hn
      rw [L_succ] at hk
      obtain ⟨j, rfl⟩ : ∃ j, kG = j + 1 := ⟨kG - 1, by omega⟩
      have hj : L n * k1 + 3 ≤ j := by omega
      have ht : rG.getD (4 % 7) 0 = r0.getD (q % n) 0 := by simpa using h4
      by_cases h0 : r0.getD (q % n) 0 = 0
      · simp only [stepW, h0, if_true, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
        refine Or.inr (Or.inr ⟨rfl, j, rG, mG, ?_, hI, hj⟩)
        simp only [stepW, ht, h0, if_true]
      · simp only [stepW, h0, if_false] at hs
        rcases hFB : FB c k1 [] r0 m0 with _ | ⟨k2, r2, m2⟩
        · rw [hFB] at hs; simp at hs
        · rw [hFB] at hs
          cases k2 with
          | zero => simp at hs
          | succ k3 =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hs
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
            obtain ⟨kG2, rG2, mG2, hG, hI2, hk2⟩ := hB c c' k1 r0 m0 j rG mG (k3 + 1) r2 m2 hI hj hFB
            rw [L_succ] at hk2
            have hkG2_ge : (q % n) + 3 ≤ kG2 := by omega
            set kG3 := kG2 - ((q % n) + 3)
            have hkG2_eq : kG2 = (kG3 + 1) + ((q % n) + 2) := by omega
            let rG3 := rG2.set 4 (r2.getD (q % n) 0)
            have hget : getReg 4 (q % n) c' ((kG3 + 1) + ((q % n) + 2)) [] rG2 mG2 = some (kG3 + 1, rG3, mG2) :=
              getReg_ok n c c' hn r2 m2 rG2 mG2 hI2 4 (Or.inl rfl) (q % n) (kG3 + 1)
            have hI3 : Inv n c c' r2 m2 rG3 mG2 := inv_spare n c c' r2 m2 rG2 mG2 hI2 4 _ (Or.inl rfl)
            have h4' : rG3.getD 4 0 = r2.getD (q % n) 0 := by
              dsimp [rG3]; rw [gs, if_pos ⟨rfl, by rw [hI2.2.1]; decide⟩]
            refine Or.inr (Or.inl ⟨rfl, kG3, rG3, mG2, ?_, hI3, h4', by omega⟩)
            dsimp only [stepW]
            rw [ht, if_neg h0]
            dsimp only [pS]
            rw [hG]
            dsimp only [Option.bind]
            rw [hkG2_eq, hget]
  · simp only [stepW, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
    exact Or.inr (Or.inr ⟨rfl, kG, rG, mG, by simp [stepW], hI, hk⟩)

theorem fold_rel (n q : ℕ) (hn : 0 < n) (FB GB : M) (hB : Sim n FB GB) (c c' : ℕ) (l : List ℕ) :
    ∀ s sG, RelSt n q c c' s sG →
    RelSt n q c c' (l.foldl (stepW n q FB c []) s)
      (l.foldl (stepW 7 4 (pS GB (getReg 4 (q % n))) c' []) sG) := by
  induction l with
  | nil => intro s sG h; exact h
  | cons t l ih => intro s sG h; exact ih _ _ (step_rel n q hn FB GB hB c c' s sG t h)

theorem fold_done (n q : ℕ) (GB : M) (c : ℕ) (i : List Bool) (l : List ℕ) (x : ℕ × List ℕ × List Bool) :
    l.foldl (stepW n q GB c i) (some (true, x)) = some (true, x) := by
  induction l with
  | nil => rfl
  | cons _ l ih => simpa [stepW] using ih

theorem sim_pW (n q : ℕ) (hn : 0 < n) (FB GB : M) (hB : Sim n FB GB) :
    Sim n (pW n q FB) (pS (getReg 4 (q % n)) (pW 7 4 (pS GB (getReg 4 (q % n))))) := by
  intro c c' k r m kG rG mG k' r' m' hI hk hF
  cases k with
  | zero => simp [pW, stepW] at hF
  | succ k0 =>
    have hqn : q % n < n := Nat.mod_lt q hn
    have hk0_le : k0 ≤ L n * k0 := Nat.le_mul_of_pos_left k0 (by unfold L; omega)
    have hk_orig := hk
    rw [L_succ] at hk
    have hkG_ge : (k0 + 1) + ((q % n) + 2) ≤ kG := by omega
    set kG0 := kG - ((q % n) + 2)
    have hkG_eq : kG = kG0 + ((q % n) + 2) := by omega
    let rG0 := rG.set 4 (r.getD (q % n) 0)
    have hget : getReg 4 (q % n) c' (kG0 + ((q % n) + 2)) [] rG mG = some (kG0, rG0, mG) :=
      getReg_ok n c c' hn r m rG mG hI 4 (Or.inl rfl) (q % n) kG0
    have hI0 : Inv n c c' r m rG0 mG := inv_spare n c c' r m rG mG hI 4 _ (Or.inl rfl)
    have h4 : rG0.getD 4 0 = r.getD (q % n) 0 := by
      dsimp [rG0]; rw [gs, if_pos ⟨rfl, by rw [hI.2.1]; decide⟩]
    have hrel := fold_rel n q hn FB GB hB c c' (List.range (k0 + 1 + 1))
      (some (false, k0 + 1, r, m)) (some (false, kG0, rG0, mG)) (by
        intro dn1 k1 r1 m1 hs
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
        exact Or.inr (Or.inl ⟨rfl, kG0, rG0, mG, rfl, hI0, h4, by omega⟩))
    simp only [pW] at hF
    rcases hsF : (List.range (k0 + 1 + 1)).foldl (stepW n q FB c []) (some (false, k0 + 1, r, m))
      with _ | ⟨dn, k2, r2, m2⟩
    · rw [hsF] at hF; simp at hF
    rw [hsF] at hF
    cases dn with
    | false => simp at hF
    | true =>
      simp only [Option.bind_some, if_true, Option.some.injEq, Prod.mk.injEq] at hF
      obtain ⟨rfl, rfl, rfl⟩ := hF
      rcases hrel true k2 r2 m2 hsF with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, kG2, rG2, mG2, hsG, hI2, hk2⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      refine ⟨kG2, rG2, mG2, ?_, hI2, hk2⟩
      rw [hkG_eq]
      dsimp only [pS]
      rw [hget]
      dsimp only [Option.bind, pW]
      have hkk : kG0 + 1 = (k0 + 1 + 1) + (kG0 - (k0 + 1)) := by omega
      rw [hkk, List.range_add, List.foldl_append, hsG, fold_done]
      simp

theorem sim_of_pre (n o d a b : ℕ) (hn : 0 < n) (ho : o ≠ 8) (pre : M) (s : ℕ)
    (hs_le : s + (2 * (d % n) + 9) ≤ L n)
    (hpre : ∀ c c' r m rG mG J, Inv n c c' r m rG mG →
      ∃ rG1, Inv n c c' r m rG1 mG ∧
        pre c' (J + s) [] rG mG =
          some (J, rG1.set 4 (min (val o a (r.getD (a % n) 0) (r.getD (b % n) 0) m []) c'), mG)) :
    Sim n (pA n o d a b) (pS pre (capSet4 (d % n))) := by
  intro c c' k r m kG rG mG k' r' m' hI hk hF
  cases k with
  | zero => simp [pA] at hF
  | succ k0 =>
    rw [evA _ _ _ _ _ _ _ _ _ _ ho] at hF
    simp only [Option.some.injEq, Prod.mk.injEq] at hF
    obtain ⟨rfl, rfl, rfl⟩ := hF
    have hdd : d % n < n := Nat.mod_lt d hn
    rw [Nat.mul_succ] at hk
    set tot := s + (2 * (d % n) + 9)
    have htot : L n * k0 + 3 + tot ≤ kG := by omega
    set J0 := kG - tot
    have hkG_eq : kG = (J0 + (2 * (d % n) + 9)) + s := by omega
    obtain ⟨rG1, hI1, hp⟩ := hpre c c' r m rG mG (J0 + (2 * (d % n) + 9)) hI
    obtain ⟨rG', hcap, hI'⟩ := capSet4_ok n c c' r m rG1 mG hI1 (d % n) hdd
      (val o a (r.getD (a % n) 0) (r.getD (b % n) 0) m []) J0
    refine ⟨J0, rG', mG, ?_, hI', by omega⟩
    rw [hkG_eq]
    simp only [pS, hp, Option.bind_some]
    exact hcap

theorem sim_op0 (n d a b : ℕ) (hn : 0 < n) :
    Sim n (pA n 0 d a b) (pS (pA 7 0 4 a 0) (capSet4 (d % n))) := by
  have hdd : d % n < n := Nat.mod_lt d hn
  apply sim_of_pre n 0 d a b hn (by decide) _ 1 (by unfold L; omega)
  intro c c' r m rG mG J hI
  refine ⟨rG, hI, ?_⟩
  simp only [evA _ _ _ _ _ _ _ _ _ _ (by decide : (0 : ℕ) ≠ 8), val, show 4 % 7 = 4 by decide]

theorem sim_arith (n o d a b : ℕ) (hn : 0 < n) (ho1 : 1 ≤ o) (ho6 : o ≤ 6) :
    Sim n (pA n o d a b)
      (pS (pS (getReg 4 (a % n)) (pS (getReg 5 (b % n)) (pA 7 o 4 4 5))) (capSet4 (d % n))) := by
  have hdd : d % n < n := Nat.mod_lt d hn
  have haa : a % n < n := Nat.mod_lt a hn
  have hbb : b % n < n := Nat.mod_lt b hn
  apply sim_of_pre n o d a b hn (by omega) _ ((a % n) + (b % n) + 5) (by unfold L; omega)
  intro c c' r m rG mG J hI
  let rG1 := rG.set 4 (r.getD (a % n) 0)
  have hI1 : Inv n c c' r m rG1 mG := inv_spare n c c' r m rG mG hI 4 _ (Or.inl rfl)
  let rG2 := rG1.set 5 (r.getD (b % n) 0)
  have hI2 : Inv n c c' r m rG2 mG := inv_spare n c c' r m rG1 mG hI1 5 _ (Or.inr (Or.inl rfl))
  refine ⟨rG2, hI2, ?_⟩
  rw [show J + ((a % n) + (b % n) + 5) = ((J + 1) + ((b % n) + 2)) + ((a % n) + 2) by omega]
  have hg1 : getReg 4 (a % n) c' (((J + 1) + ((b % n) + 2)) + ((a % n) + 2)) [] rG mG =
      some ((J + 1) + ((b % n) + 2), rG1, mG) :=
    getReg_ok n c c' hn r m rG mG hI 4 (Or.inl rfl) (a % n) ((J + 1) + ((b % n) + 2))
  have hg2 : getReg 5 (b % n) c' ((J + 1) + ((b % n) + 2)) [] rG1 mG = some (J + 1, rG2, mG) :=
    getReg_ok n c c' hn r m rG1 mG hI1 5 (Or.inr (Or.inl rfl)) (b % n) (J + 1)
  dsimp only [pS]
  rw [hg1]
  dsimp only [Option.bind]
  rw [hg2]
  dsimp only [Option.bind]
  rw [evA _ _ _ _ _ _ _ _ _ _ (by omega : o ≠ 8),
    show 4 % 7 = 4 by decide, show 5 % 7 = 5 by decide]
  have hr4 : rG2.getD 4 0 = r.getD (a % n) 0 := by
    dsimp [rG2, rG1]; rw [gs, if_neg (by omega), gs, if_pos ⟨rfl, by rw [hI.2.1]; decide⟩]
  have hr5 : rG2.getD 5 0 = r.getD (b % n) 0 := by
    dsimp [rG2]; rw [gs, if_pos ⟨rfl, by rw [hI1.2.1]; decide⟩]
  rw [hr4, hr5]
  have hval : val o 4 (r.getD (a % n) 0) (r.getD (b % n) 0) mG [] =
      val o a (r.getD (a % n) 0) (r.getD (b % n) 0) m [] := by
    rcases o with _ | _ | _ | _ | _ | _ | _ | o <;> first | omega | rfl
  rw [hval]

theorem sim_op7 (n d a b : ℕ) (hn : 0 < n) :
    Sim n (pA n 7 d a b) (pS (pS (getReg 4 (a % n)) (pA 7 7 4 4 0)) (capSet4 (d % n))) := by
  have hdd : d % n < n := Nat.mod_lt d hn
  have haa : a % n < n := Nat.mod_lt a hn
  apply sim_of_pre n 7 d a b hn (by decide) _ ((a % n) + 3) (by unfold L; omega)
  intro c c' r m rG mG J hI
  let rG1 := rG.set 4 (r.getD (a % n) 0)
  have hI1 : Inv n c c' r m rG1 mG := inv_spare n c c' r m rG mG hI 4 _ (Or.inl rfl)
  refine ⟨rG1, hI1, ?_⟩
  rw [show J + ((a % n) + 3) = (J + 1) + ((a % n) + 2) by omega]
  simp only [pS, getReg_ok n c c' hn r m rG mG hI 4 (Or.inl rfl) (a % n) (J + 1),
    Option.bind_some, evA _ _ _ _ _ _ _ _ _ _ (by decide : (7 : ℕ) ≠ 8), val,
    show 4 % 7 = 4 by decide]
  have hr4 : rG1.getD 4 0 = r.getD (a % n) 0 := by
    dsimp [rG1]; rw [gs, if_pos ⟨rfl, by rw [hI.2.1]; decide⟩]
  have hx_lt : r.getD (a % n) 0 < m.length :=
    Nat.lt_of_le_of_lt (hI.2.2.1 (a % n)) hI.2.2.2.2.2.2.2.1
  rw [hr4, hI.2.2.2.2.2.2.2.2.2, List.getD_append _ _ _ _ hx_lt]

theorem sim_op8 (n d a b : ℕ) (hn : 0 < n) :
    Sim n (pA n 8 d a b) (pS (getReg 4 (a % n)) (pS (getReg 5 (d % n)) (pA 7 8 5 4 0))) := by
  intro c c' k r m kG rG mG k' r' m' hI hk hF
  cases k with
  | zero => simp [pA] at hF
  | succ k0 =>
    rw [ev8] at hF
    simp only [Option.some.injEq, Prod.mk.injEq] at hF
    obtain ⟨rfl, rfl, rfl⟩ := hF
    have hdd : d % n < n := Nat.mod_lt d hn
    have haa : a % n < n := Nat.mod_lt a hn
    rw [L_succ] at hk
    set s := (a % n) + (d % n) + 5
    have hs_le : L n * k0 + 3 + s ≤ kG := by omega
    set J := kG - s
    have hkG_eq : kG = ((J + 1) + ((d % n) + 2)) + ((a % n) + 2) := by omega
    let rG1 := rG.set 4 (r.getD (a % n) 0)
    have hI1 : Inv n c c' r m rG1 mG := inv_spare n c c' r m rG mG hI 4 _ (Or.inl rfl)
    let rG2 := rG1.set 5 (r.getD (d % n) 0)
    have hI2 : Inv n c c' r m rG2 mG := inv_spare n c c' r m rG1 mG hI1 5 _ (Or.inr (Or.inl rfl))
    have hg1 : getReg 4 (a % n) c' (((J + 1) + ((d % n) + 2)) + ((a % n) + 2)) [] rG mG =
        some ((J + 1) + ((d % n) + 2), rG1, mG) :=
      getReg_ok n c c' hn r m rG mG hI 4 (Or.inl rfl) (a % n) ((J + 1) + ((d % n) + 2))
    have hg2 : getReg 5 (d % n) c' ((J + 1) + ((d % n) + 2)) [] rG1 mG = some (J + 1, rG2, mG) :=
      getReg_ok n c c' hn r m rG1 mG hI1 5 (Or.inr (Or.inl rfl)) (d % n) (J + 1)
    have hr4 : rG2.getD (4 % 7) 0 = r.getD (a % n) 0 := by
      rw [show 4 % 7 = 4 by decide]; dsimp [rG2, rG1]; rw [gs, if_neg (by omega), gs, if_pos ⟨rfl, by rw [hI.2.1]; decide⟩]
    have hr5 : rG2.getD (5 % 7) 0 = r.getD (d % n) 0 := by
      rw [show 5 % 7 = 5 by decide]; dsimp [rG2]; rw [gs, if_pos ⟨rfl, by rw [hI1.2.1]; decide⟩]
    have hy_lt : r.getD (d % n) 0 < m.length :=
      Nat.lt_of_le_of_lt (hI.2.2.1 (d % n)) hI.2.2.2.2.2.2.2.1
    refine ⟨J, rG2, mG.set (r.getD (d % n) 0) (decide (r.getD (a % n) 0 ≠ 0)), ?_, ?_, by omega⟩
    · rw [hkG_eq]
      dsimp only [pS]
      rw [hg1]
      dsimp only [Option.bind]
      rw [hg2]
      dsimp only [Option.bind]
      rw [ev8, hr4, hr5]
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hI2
      refine ⟨a1, a2, a3, a4, a5, a6, a7, by simp [a8], a9, ?_⟩
      rw [a10, List.set_append_left _ _ hy_lt]

def blk (n o d a b : ℕ) : M :=
  if o = 0 then pS (pA 7 0 4 a 0) (capSet4 (d % n))
  else if o ≤ 6 then pS (pS (getReg 4 (a % n)) (pS (getReg 5 (b % n)) (pA 7 o 4 4 5))) (capSet4 (d % n))
  else if o = 7 then pS (pS (getReg 4 (a % n)) (pA 7 7 4 4 0)) (capSet4 (d % n))
  else pS (getReg 4 (a % n)) (pS (getReg 5 (d % n)) (pA 7 8 5 4 0))

theorem sim_blk (n o d a b : ℕ) (hn : 0 < n) (ho : o < 9) : Sim n (pA n o d a b) (blk n o d a b) := by
  unfold blk
  by_cases h0 : o = 0
  · subst h0; rw [if_pos rfl]; exact sim_op0 n d a b hn
  rw [if_neg h0]
  by_cases h6 : o ≤ 6
  · rw [if_pos h6]; exact sim_arith n o d a b hn (by omega) h6
  rw [if_neg h6]
  by_cases h7 : o = 7
  · subst h7; rw [if_pos rfl]; exact sim_op7 n d a b hn
  rw [if_neg h7]
  obtain rfl : o = 8 := by omega
  exact sim_op8 n d a b hn

theorem inP_p0 (n mo : ℕ) : InP n mo p0 := fun _ a0 _ _ _ _ => a0
theorem inP_pA (n mo o d a b : ℕ) (h : o < mo) : InP n mo (pA n o d a b) := fun _ _ aA _ _ _ => aA o d a b h
theorem inP_pS (n mo : ℕ) (g1 g2 : M) (h1 : InP n mo g1) (h2 : InP n mo g2) : InP n mo (pS g1 g2) :=
  fun P a0 aA aS aI aW => aS _ _ (h1 P a0 aA aS aI aW) (h2 P a0 aA aS aI aW)
theorem inP_pI (n mo q : ℕ) (g1 g2 : M) (h1 : InP n mo g1) (h2 : InP n mo g2) : InP n mo (pI n q g1 g2) :=
  fun P a0 aA aS aI aW => aI _ _ _ (h1 P a0 aA aS aI aW) (h2 P a0 aA aS aI aW)
theorem inP_pW (n mo q : ℕ) (g : M) (h : InP n mo g) : InP n mo (pW n q g) :=
  fun P a0 aA aS aI aW => aW _ _ (h P a0 aA aS aI aW)

theorem inP_repDiv (dst idx : ℕ) : InP 7 9 (repDiv dst idx) := by
  induction idx with
  | zero => exact inP_p0 _ _
  | succ _ ih => exact inP_pS _ _ _ _ (inP_pA _ _ _ _ _ _ (by decide)) ih

theorem inP_getReg (dst idx : ℕ) : InP 7 9 (getReg dst idx) :=
  inP_pS _ _ _ _ (inP_pA _ _ _ _ _ _ (by decide))
    (inP_pS _ _ _ _ (inP_repDiv dst idx) (inP_pA _ _ _ _ _ _ (by decide)))

theorem inP_repMul (idx : ℕ) : InP 7 9 (repMul idx) := by
  induction idx with
  | zero => exact inP_pA _ _ _ _ _ _ (by decide)
  | succ _ ih => exact inP_pS _ _ _ _ ih (inP_pA _ _ _ _ _ _ (by decide))

theorem inP_capSet4 (idx : ℕ) : InP 7 9 (capSet4 idx) := by
  refine inP_pS _ _ _ _ (inP_pS _ _ _ _ (inP_pA _ _ _ _ _ _ (by decide)) (inP_pA _ _ _ _ _ _ (by decide))) ?_
  exact inP_pS _ _ _ _ (inP_getReg 5 idx)
    (inP_pS _ _ _ _ (inP_repMul idx)
      (inP_pS _ _ _ _ (inP_pA _ _ _ _ _ _ (by decide))
        (inP_pS _ _ _ _ (inP_pA _ _ _ _ _ _ (by decide))
          (inP_pS _ _ _ _ (inP_pA _ _ _ _ _ _ (by decide)) (inP_pA _ _ _ _ _ _ (by decide))))))

theorem inP_blk (n o d a b : ℕ) : InP 7 9 (blk n o d a b) := by
  unfold blk
  split_ifs with h0 h6 h7
  · exact inP_pS _ _ _ _ (inP_pA _ _ _ _ _ _ (by decide)) (inP_capSet4 _)
  · exact inP_pS _ _ _ _
      (inP_pS _ _ _ _ (inP_getReg 4 _)
        (inP_pS _ _ _ _ (inP_getReg 5 _) (inP_pA _ _ _ _ _ _ (by omega))))
      (inP_capSet4 _)
  · exact inP_pS _ _ _ _
      (inP_pS _ _ _ _ (inP_getReg 4 _) (inP_pA _ _ _ _ _ _ (by decide)))
      (inP_capSet4 _)
  · exact inP_pS _ _ _ _ (inP_getReg 4 _)
      (inP_pS _ _ _ _ (inP_getReg 5 _) (inP_pA _ _ _ _ _ _ (by decide)))

theorem compile (n : ℕ) (hn : 0 < n) (G : M) (hG : InP n 9 G) : ∃ G0, InP 7 9 G0 ∧ Sim n G G0 := by
  apply hG (fun F => ∃ G0, InP 7 9 G0 ∧ Sim n F G0)
  · exact ⟨p0, inP_p0 _ _, sim_p0 n⟩
  · intro o d a b ho; exact ⟨blk n o d a b, inP_blk n o d a b, sim_blk n o d a b hn ho⟩
  · rintro g1 g2 ⟨G1, h1, s1⟩ ⟨G2, h2, s2⟩; exact ⟨pS G1 G2, inP_pS _ _ _ _ h1 h2, sim_pS n _ _ _ _ s1 s2⟩
  · rintro q g1 g2 ⟨G1, h1, s1⟩ ⟨G2, h2, s2⟩
    exact ⟨pS (getReg 4 (q % n)) (pI 7 4 G1 G2),
      inP_pS _ _ _ _ (inP_getReg 4 _) (inP_pI _ _ _ _ _ h1 h2),
      sim_pI n q hn _ _ _ _ s1 s2⟩
  · rintro q gb ⟨GB, h1, s1⟩
    exact ⟨pS (getReg 4 (q % n)) (pW 7 4 (pS GB (getReg 4 (q % n)))),
      inP_pS _ _ _ _ (inP_getReg 4 _) (inP_pW _ _ _ _ (inP_pS _ _ _ _ h1 (inP_getReg 4 _))),
      sim_pW n q hn _ _ s1⟩

def repW : ℕ → M
  | 0 => pA 7 0 1 1 0
  | j + 1 => pS (repW j) (pA 7 3 1 1 0)

def setup (K : ℕ) : M :=
  pS (repW K) (pS (pA 7 1 1 1 0) (pS (pA 7 0 4 1 0) (pA 7 1 2 1 4)))

def epilogue : M := pS (getReg 4 0) (pA 7 8 3 4 0)

theorem inP_repW (j : ℕ) : InP 7 9 (repW j) := by
  induction j with
  | zero => exact inP_pA _ _ _ _ _ _ (by decide)
  | succ _ ih => exact inP_pS _ _ _ _ ih (inP_pA _ _ _ _ _ _ (by decide))

theorem inP_setup (K : ℕ) : InP 7 9 (setup K) :=
  inP_pS _ _ _ _ (inP_repW K)
    (inP_pS _ _ _ _ (inP_pA _ _ _ _ _ _ (by decide))
      (inP_pS _ _ _ _ (inP_pA _ _ _ _ _ _ (by decide)) (inP_pA _ _ _ _ _ _ (by decide))))

theorem inP_epilogue : InP 7 9 epilogue :=
  inP_pS _ _ _ _ (inP_getReg 4 0) (inP_pA _ _ _ _ _ _ (by decide))

theorem repW_ok (w c' : ℕ) (hw : 1 ≤ w) (h1 : 1 ≤ c') (rG : List ℕ) (mG : List Bool)
    (h0 : rG.getD 0 0 = w) (hl : rG.length = 8) :
    ∀ j f, w ^ j ≤ c' → repW j c' (f + (j + 1)) [] rG mG = some (f, rG.set 1 (w ^ j), mG)
  | 0, f, _ => by
    simp only [repW, evA _ _ _ _ _ _ _ _ _ _ (by decide : (0 : ℕ) ≠ 8), val,
      show 1 % 7 = 1 by decide, pow_zero, min_eq_left h1]
  | j + 1, f, hj => by
    have hj' : w ^ j ≤ c' := le_trans (Nat.pow_le_pow_right hw (by omega)) hj
    rw [show f + (j + 1 + 1) = (f + 1) + (j + 1) by omega]
    simp only [repW, pS, repW_ok w c' hw h1 rG mG h0 hl j (f + 1) hj', Option.bind_some,
      evA _ _ _ _ _ _ _ _ _ _ (by decide : (3 : ℕ) ≠ 8), val,
      show 1 % 7 = 1 by decide, show 0 % 7 = 0 by decide, List.set_set]
    rw [gs, gs, if_pos ⟨rfl, by simp [hl]⟩, if_neg (by omega), h0, ← pow_succ, min_eq_left hj]

theorem setup_ok (K w c' : ℕ) (hw : 1 ≤ w) (hc : w ^ K + w + 1 ≤ c')
    (rG : List ℕ) (mG : List Bool) (h0 : rG.getD 0 0 = w) (hl : rG.length = 8) (f : ℕ) :
    setup K c' (f + (K + 4)) [] rG mG =
      some (f, ((rG.set 1 (w ^ K + w)).set 4 1).set 2 (w ^ K + w + 1), mG) := by
  have hwK : w ^ K ≤ c' := by omega
  rw [show f + (K + 4) = ((f + 1 + 1) + 1) + (K + 1) by omega]
  simp only [setup, pS, repW_ok w c' hw (by omega) rG mG h0 hl K ((f + 1 + 1) + 1) hwK, Option.bind_some,
    evA _ _ _ _ _ _ _ _ _ _ (by decide : (1 : ℕ) ≠ 8),
    evA _ _ _ _ _ _ _ _ _ _ (by decide : (0 : ℕ) ≠ 8), val,
    show 1 % 7 = 1 by decide, show 0 % 7 = 0 by decide, show 4 % 7 = 4 by decide,
    show 2 % 7 = 2 by decide]
  have hs1 : (rG.set 1 (w ^ K)).set 1 (min ((rG.set 1 (w ^ K)).getD 1 0 + (rG.set 1 (w ^ K)).getD 0 0) c') =
      rG.set 1 (w ^ K + w) := by
    rw [List.set_set, gs, if_pos ⟨rfl, by simp [hl]⟩, gs, if_neg (by omega), h0,
      min_eq_left (by omega : w ^ K + w ≤ c')]
  rw [hs1]
  simp only [min_eq_left (by omega : 1 ≤ c')]
  have hs2 : ((rG.set 1 (w ^ K + w)).set 4 1).set 2
      (min (((rG.set 1 (w ^ K + w)).set 4 1).getD 1 0 + ((rG.set 1 (w ^ K + w)).set 4 1).getD 4 0) c') =
      ((rG.set 1 (w ^ K + w)).set 4 1).set 2 (w ^ K + w + 1) := by
    rw [gs, if_neg (by omega), gs, if_pos ⟨rfl, by simp [hl]⟩, gs, if_pos ⟨rfl, by simp [hl]⟩,
      min_eq_left hc]
  rw [hs2]

theorem bounds_ineq (K n w : ℕ) (hn : 0 < n) (hw : L n + K + 7 ≤ w) :
    let c := w ^ K + w
    let K' := (K + 2) * n + 2
    let c' := w ^ K' + w
    (c + 1) ^ n ≤ c' ∧ L n * c + 3 + (K + 4) ≤ c' := by
  have hw3 : 3 ≤ w := by unfold L at hw; omega
  have hw1 : 1 ≤ w := by omega
  have hp1 : w ^ K ≤ w ^ (K + 1) := Nat.pow_le_pow_right hw1 (by omega)
  have hp2 : w ≤ w ^ (K + 1) := by
    simpa using Nat.pow_le_pow_right hw1 (show 1 ≤ K + 1 by omega)
  have hp3 : 1 ≤ w ^ (K + 1) := Nat.one_le_pow _ _ hw1
  have hc_le : w ^ K + w + 1 ≤ w ^ (K + 2) := by
    have hmul : 3 * w ^ (K + 1) ≤ w * w ^ (K + 1) := Nat.mul_le_mul_right _ hw3
    have hpeq : w * w ^ (K + 1) = w ^ (K + 2) := by ring
    omega
  constructor
  · have hpow : (w ^ K + w + 1) ^ n ≤ (w ^ (K + 2)) ^ n := Nat.pow_le_pow_left hc_le n
    have hpm : (w ^ (K + 2)) ^ n = w ^ ((K + 2) * n) := (pow_mul w (K + 2) n).symm
    have hK' : w ^ ((K + 2) * n) ≤ w ^ ((K + 2) * n + 2) :=
      Nat.pow_le_pow_right hw1 (by omega)
    omega
  · have hprod : (L n + K + 7) * (w ^ K + w + 1) ≤ w * w ^ (K + 2) :=
      Nat.mul_le_mul hw hc_le
    have hpeq : w * w ^ (K + 2) = w ^ (K + 3) := by ring
    have hK3 : K + 3 ≤ (K + 2) * n + 2 := by
      have : K + 2 ≤ (K + 2) * n := Nat.le_mul_of_pos_right _ hn
      omega
    have hK' : w ^ (K + 3) ≤ w ^ ((K + 2) * n + 2) := Nat.pow_le_pow_right hw1 hK3
    have hlin : L n * (w ^ K + w) + 3 + (K + 4) ≤ (L n + K + 7) * (w ^ K + w + 1) := by
      have hexp : (L n + K + 7) * (w ^ K + w + 1) =
          L n * (w ^ K + w) + L n + (K + 7) * (w ^ K + w) + (K + 7) := by ring
      omega
    omega

theorem claim : Claim := by
  intro K R G hG
  set n := R + 1
  have hn : 0 < n := by omega
  obtain ⟨G0, hG0, hsim⟩ := compile n hn G hG
  let K' := (K + 2) * n + 2
  refine ⟨K', pS (setup K) (pS G0 epilogue),
    inP_pS _ _ _ _ (inP_setup K) (inP_pS _ _ _ _ hG0 inP_epilogue), ?_⟩
  filter_upwards [eventually_ge_atTop (L n + K + 7)] with w hw
  intro i hi rem r' m' hGeval
  have hw1 : 1 ≤ w := by unfold L at hw; omega
  obtain ⟨hcap_bd, hfuel_bd⟩ := bounds_ineq K n w hn hw
  set c := w ^ K + w
  set c' := w ^ K' + w
  have hc_lt_c' : c + 1 ≤ c' := by
    have h1 : (c + 1) ^ 1 ≤ (c + 1) ^ n := Nat.pow_le_pow_right (by omega) hn
    simpa using le_trans h1 hcap_bd
  let rG0 : List ℕ := w :: replicate 7 0
  have hrG0_0 : rG0.getD 0 0 = w := rfl
  have hrG0_l : rG0.length = 8 := by simp [rG0]
  let mG0 : List Bool := i ++ replicate c' false
  have hsetup := setup_ok K w c' hw1 hc_lt_c' rG0 mG0 hrG0_0 hrG0_l (c' - (K + 4))
  rw [show c' - (K + 4) + (K + 4) = c' by omega] at hsetup
  set rG1 := ((rG0.set 1 c).set 4 1).set 2 (c + 1)
  have hInv : Inv n c c' (w :: replicate R 0) (i ++ replicate c false) rG1 mG0 := by
    refine ⟨by simp [n], by simp [rG1, hrG0_l], ?_, ?_, ?_, ?_, ?_, ?_, hcap_bd, ?_⟩
    · intro j
      rcases j with _ | j
      · show w ≤ c; omega
      · simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
        split_ifs <;> simp
    · dsimp [rG1]
      rw [gs, if_neg (by omega), gs, if_neg (by omega), gs, if_neg (by omega), hrG0_0]
      simp [pack, pack_replicate_zero]
    · dsimp [rG1]
      rw [gs, if_neg (by omega), gs, if_neg (by omega), gs, if_pos ⟨rfl, by simp [hrG0_l]⟩]
    · dsimp [rG1]
      rw [gs, if_pos ⟨rfl, by simp [hrG0_l]⟩]
    · dsimp [rG1]
      rw [gs, if_neg (by omega), gs, if_neg (by omega), gs, if_neg (by omega)]
      rfl
    · simp [hi]; omega
    · dsimp [mG0]
      rw [List.append_assoc, ← List.replicate_add, Nat.add_sub_cancel' (by omega)]
  obtain ⟨kG', rG', mG', hG0_eval, hI', hkG'⟩ :=
    hsim c c' c (w :: replicate R 0) (i ++ replicate c false)
      (c' - (K + 4)) rG1 mG0 rem r' m' hInv (by omega) hGeval
  have hkG'_ge3 : 3 ≤ kG' := by omega
  set remS := kG' - 3
  have hkG'_eq : kG' = (remS + 1) + (0 + 2) := by omega
  let rS := rG'.set 4 (r'.getD 0 0)
  have hget0 : getReg 4 0 c' ((remS + 1) + (0 + 2)) [] rG' mG' = some (remS + 1, rS, mG') :=
    getReg_ok n c c' hn r' m' rG' mG' hI' 4 (Or.inl rfl) 0 (remS + 1)
  have hrS_3 : rS.getD (3 % 7) 0 = 0 := by
    rw [show 3 % 7 = 3 by decide]; dsimp [rS]; rw [gs, if_neg (by omega)]; exact hI'.2.2.2.2.2.2.1
  have hrS_4 : rS.getD (4 % 7) 0 = r'.getD 0 0 := by
    rw [show 4 % 7 = 4 by decide]; dsimp [rS]; rw [gs, if_pos ⟨rfl, by rw [hI'.2.1]; decide⟩]
  let mS := mG'.set 0 (decide (r'.getD 0 0 ≠ 0))
  refine ⟨remS, rS, mS, ?_, ?_⟩
  · dsimp only [pS]
    rw [hsetup]
    dsimp only [Option.bind]
    rw [hG0_eval]
    dsimp only [Option.bind, epilogue, pS]
    rw [hkG'_eq, hget0]
    dsimp only [Option.bind]
    rw [ev8, hrS_3, hrS_4]
  · have hm'_len : 0 < m'.length := Nat.lt_of_le_of_lt (Nat.zero_le c) hI'.2.2.2.2.2.2.2.1
    have hmG'_len : 0 < mG'.length := by rw [hI'.2.2.2.2.2.2.2.2.2]; simp; omega
    dsimp [mS]
    cases mG' with
    | nil => simp at hmG'_len
    | cons _ _ => rfl

end OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2

private theorem registerPacking : OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro K R M' InP' G hG
  exact OMA.P_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2.claim K R G hG

-- 入力の移動後にレジスタを詰め、元のレジスタ0の判定結果をメモリ先頭に残す。
theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_li_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  exact OMA.R_Erdos78_erdos_78_variants_li_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.main inputElimination registerPacking
