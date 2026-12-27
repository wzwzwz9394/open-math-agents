import OMAReductions.R_minimum_matchsticks_for_consecutive_squares_R2_H1_R1_H3_R1

-- Credit: @S-Cassini-5895
-- Disjoint 46-pair cutoff. The circle coordinates and lower weights are
-- adapted from @yi908478-oss in PR #378133, building on @justinehler.
-- Source: https://github.com/yi908478-oss/open-math-agents/blob/c9913d89229f1f861da78383ea849a7f1c8d3c9e/proofs/minimum-matchsticks-for-consecutive-squares.R2.H1.R1.H2.lean
-- The energy accounting also appears in the inward reduction PR #379544.
-- This file is independent of that PR.
namespace OMA.R_minimum_matchsticks_for_consecutive_squares_R2_H1_R1_H3_R1_H3_R1
open Finset

/- The 46-start is represented by the smaller of x and 1-x. The four
   ranges split the computation by its measured work. The conditions
   count distinct new sites, never the multiplicity of an endpoint.

   The initial four sites and seven paid steps give at least eleven sites
   if the gap is still positive. The final charge supplies a twelfth at
   all lower levels. Above the gap all required distances have witnesses.
   The sum of old pair weights and one weight for each missing length
   bounds the required level sizes. Truncating at twelve is essential
   here because the last charge has no prescribed position.

   advance tests a second bound before recursion. When r sites are fresh
   at gap k, one may use the bound for r+1 sites after subtracting the
   drop from k to the next gap. The next site is prepaid only up to the
   next gap. The lemmas reserve, prepaid and priced justify both tests. -/

def H1 : Prop :=
  let W : ℕ → ℕ := (fun d : ℕ => (70943918724446001406892910498221459287752127790122904710147835468955275432192968970299493522536942464302034148382107270901725733682144059749708335583146458803212600014115737655261641856928878018106671255271820537257793211998657444862210423881116909889092351869739781770841221030684996755685808443252212516649109456910864796138449867946230284288 >>> (16*d)) % 65536)
  let span (x : (ZMod 144 × ZMod 144)) := (x.2 - x.1).val
  let holes (A : Finset (ZMod 144)) : Finset ℕ :=
    (Icc 1 45).filter fun k : ℕ => ∀ x ∈ A, x + (k : (ZMod 144)) ∉ A
  let gap (A : Finset (ZMod 144)) : ℕ :=
    ((Icc 1 45).filter fun k : ℕ => ∀ x ∈ A, x + (k : (ZMod 144)) ∉ A).sup id
  let oldWeight (A : Finset (ZMod 144)) : ℕ :=
    ∑ p ∈ (A ×ˢ A).filter (fun p => 1 ≤ span p ∧ span p ≤ 71), W (span p)
  let chargeFloor (A : Finset (ZMod 144)) (r : ℕ) : ℕ :=
    let e := oldWeight A
    let G := holes A
    ∑ t ∈ Icc 1 (gap A),
      let s := e + ∑ d ∈ G.filter (fun d => t ≤ d), W d
      max r (min 12 (Nat.sqrt ((s-1)/10000) + 1) - A.card)
  let finish (A : Finset (ZMod 144)) (b : ℕ) : Bool := decide (b ≤ gap A)
  let advance (f : Finset (ZMod 144) → ℕ → Bool) (A : Finset (ZMod 144)) (b : ℕ) : Bool :=
    let k := gap A
    if b ≤ k then true else if k = 0 then false else
    if b ≤ chargeFloor A 1 then true else
    (List.finRange 144).all fun a =>
      let x : (ZMod 144) := a
      let B := insert x (insert (x + (k : (ZMod 144))) A)
      let r := (B \ A).card
      decide (b ≤ chargeFloor A r) ||
      decide (b + k ≤ chargeFloor A (r+1) + gap B) ||
      f B (b - r*k)
  ∀ x : ZMod 144, x.val ≤ (1 - x).val →
    ({0, 47, x, x + 46} : Finset (ZMod 144)).card = 4 → x.val ≤ 16 →
    advance^[7] finish {0, 47, x, x + 46} 263 = true

def H2 : Prop :=
  let W : ℕ → ℕ := (fun d : ℕ => (70943918724446001406892910498221459287752127790122904710147835468955275432192968970299493522536942464302034148382107270901725733682144059749708335583146458803212600014115737655261641856928878018106671255271820537257793211998657444862210423881116909889092351869739781770841221030684996755685808443252212516649109456910864796138449867946230284288 >>> (16*d)) % 65536)
  let span (x : (ZMod 144 × ZMod 144)) := (x.2 - x.1).val
  let holes (A : Finset (ZMod 144)) : Finset ℕ :=
    (Icc 1 45).filter fun k : ℕ => ∀ x ∈ A, x + (k : (ZMod 144)) ∉ A
  let gap (A : Finset (ZMod 144)) : ℕ :=
    ((Icc 1 45).filter fun k : ℕ => ∀ x ∈ A, x + (k : (ZMod 144)) ∉ A).sup id
  let oldWeight (A : Finset (ZMod 144)) : ℕ :=
    ∑ p ∈ (A ×ˢ A).filter (fun p => 1 ≤ span p ∧ span p ≤ 71), W (span p)
  let chargeFloor (A : Finset (ZMod 144)) (r : ℕ) : ℕ :=
    let e := oldWeight A
    let G := holes A
    ∑ t ∈ Icc 1 (gap A),
      let s := e + ∑ d ∈ G.filter (fun d => t ≤ d), W d
      max r (min 12 (Nat.sqrt ((s-1)/10000) + 1) - A.card)
  let finish (A : Finset (ZMod 144)) (b : ℕ) : Bool := decide (b ≤ gap A)
  let advance (f : Finset (ZMod 144) → ℕ → Bool) (A : Finset (ZMod 144)) (b : ℕ) : Bool :=
    let k := gap A
    if b ≤ k then true else if k = 0 then false else
    if b ≤ chargeFloor A 1 then true else
    (List.finRange 144).all fun a =>
      let x : (ZMod 144) := a
      let B := insert x (insert (x + (k : (ZMod 144))) A)
      let r := (B \ A).card
      decide (b ≤ chargeFloor A r) ||
      decide (b + k ≤ chargeFloor A (r+1) + gap B) ||
      f B (b - r*k)
  ∀ x : ZMod 144, x.val ≤ (1 - x).val →
    ({0, 47, x, x + 46} : Finset (ZMod 144)).card = 4 → 16 < x.val ∧ x.val ≤ 38 →
    advance^[7] finish {0, 47, x, x + 46} 263 = true

def H3 : Prop :=
  let W : ℕ → ℕ := (fun d : ℕ => (70943918724446001406892910498221459287752127790122904710147835468955275432192968970299493522536942464302034148382107270901725733682144059749708335583146458803212600014115737655261641856928878018106671255271820537257793211998657444862210423881116909889092351869739781770841221030684996755685808443252212516649109456910864796138449867946230284288 >>> (16*d)) % 65536)
  let span (x : (ZMod 144 × ZMod 144)) := (x.2 - x.1).val
  let holes (A : Finset (ZMod 144)) : Finset ℕ :=
    (Icc 1 45).filter fun k : ℕ => ∀ x ∈ A, x + (k : (ZMod 144)) ∉ A
  let gap (A : Finset (ZMod 144)) : ℕ :=
    ((Icc 1 45).filter fun k : ℕ => ∀ x ∈ A, x + (k : (ZMod 144)) ∉ A).sup id
  let oldWeight (A : Finset (ZMod 144)) : ℕ :=
    ∑ p ∈ (A ×ˢ A).filter (fun p => 1 ≤ span p ∧ span p ≤ 71), W (span p)
  let chargeFloor (A : Finset (ZMod 144)) (r : ℕ) : ℕ :=
    let e := oldWeight A
    let G := holes A
    ∑ t ∈ Icc 1 (gap A),
      let s := e + ∑ d ∈ G.filter (fun d => t ≤ d), W d
      max r (min 12 (Nat.sqrt ((s-1)/10000) + 1) - A.card)
  let finish (A : Finset (ZMod 144)) (b : ℕ) : Bool := decide (b ≤ gap A)
  let advance (f : Finset (ZMod 144) → ℕ → Bool) (A : Finset (ZMod 144)) (b : ℕ) : Bool :=
    let k := gap A
    if b ≤ k then true else if k = 0 then false else
    if b ≤ chargeFloor A 1 then true else
    (List.finRange 144).all fun a =>
      let x : (ZMod 144) := a
      let B := insert x (insert (x + (k : (ZMod 144))) A)
      let r := (B \ A).card
      decide (b ≤ chargeFloor A r) ||
      decide (b + k ≤ chargeFloor A (r+1) + gap B) ||
      f B (b - r*k)
  ∀ x : ZMod 144, x.val ≤ (1 - x).val →
    ({0, 47, x, x + 46} : Finset (ZMod 144)).card = 4 → 38 < x.val ∧ x.val ≤ 45 →
    advance^[7] finish {0, 47, x, x + 46} 263 = true

def H4 : Prop :=
  let W : ℕ → ℕ := (fun d : ℕ => (70943918724446001406892910498221459287752127790122904710147835468955275432192968970299493522536942464302034148382107270901725733682144059749708335583146458803212600014115737655261641856928878018106671255271820537257793211998657444862210423881116909889092351869739781770841221030684996755685808443252212516649109456910864796138449867946230284288 >>> (16*d)) % 65536)
  let span (x : (ZMod 144 × ZMod 144)) := (x.2 - x.1).val
  let holes (A : Finset (ZMod 144)) : Finset ℕ :=
    (Icc 1 45).filter fun k : ℕ => ∀ x ∈ A, x + (k : (ZMod 144)) ∉ A
  let gap (A : Finset (ZMod 144)) : ℕ :=
    ((Icc 1 45).filter fun k : ℕ => ∀ x ∈ A, x + (k : (ZMod 144)) ∉ A).sup id
  let oldWeight (A : Finset (ZMod 144)) : ℕ :=
    ∑ p ∈ (A ×ˢ A).filter (fun p => 1 ≤ span p ∧ span p ≤ 71), W (span p)
  let chargeFloor (A : Finset (ZMod 144)) (r : ℕ) : ℕ :=
    let e := oldWeight A
    let G := holes A
    ∑ t ∈ Icc 1 (gap A),
      let s := e + ∑ d ∈ G.filter (fun d => t ≤ d), W d
      max r (min 12 (Nat.sqrt ((s-1)/10000) + 1) - A.card)
  let finish (A : Finset (ZMod 144)) (b : ℕ) : Bool := decide (b ≤ gap A)
  let advance (f : Finset (ZMod 144) → ℕ → Bool) (A : Finset (ZMod 144)) (b : ℕ) : Bool :=
    let k := gap A
    if b ≤ k then true else if k = 0 then false else
    if b ≤ chargeFloor A 1 then true else
    (List.finRange 144).all fun a =>
      let x : (ZMod 144) := a
      let B := insert x (insert (x + (k : (ZMod 144))) A)
      let r := (B \ A).card
      decide (b ≤ chargeFloor A r) ||
      decide (b + k ≤ chargeFloor A (r+1) + gap B) ||
      f B (b - r*k)
  ∀ x : ZMod 144, x.val ≤ (1 - x).val →
    ({0, 47, x, x + 46} : Finset (ZMod 144)).card = 4 → 45 < x.val →
    advance^[7] finish {0, 47, x, x + 46} 263 = true

set_option maxHeartbeats 4200000 in
lemma grid :
  -- Each coordinate stores its 36 values offset by 10000, in little-endian base 65536.
  let coordX (i : ℕ) : ℤ :=
    (((147193287954361562757375683714588213576310979206449116036618287916576152515714632088697619445297556528770068731460219544437733700454023194437557726768227366880987156401696 >>> (16*i)) % 65536 : ℕ) : ℤ) - 10000

  let coordY (i : ℕ) : ℤ :=
    (((41027421361725504627558729567943646625044636860734234984681075102826766632709075793782132472053644840376154061075217730033623866218767606217065341841395204168250864520603408 >>> (16*i)) % 65536 : ℕ) : ℤ) - 10000

  let W : ℕ → ℕ := (fun d : ℕ => (70943918724446001406892910498221459287752127790122904710147835468955275432192968970299493522536942464302034148382107270901725733682144059749708335583146458803212600014115737655261641856928878018106671255271820537257793211998657444862210423881116909889092351869739781770841221030684996755685808443252212516649109456910864796138449867946230284288 >>> (16*d)) % 65536)

  let wave72 (f : ℕ → ℤ) (n : ℕ) : ℤ :=
    if n % 72 < 36 then f (n % 72) else -f (n % 72 - 36)

  let kerEntry (i d : ℕ) : Prop :=
    10000 * (W d : ℤ) ≤ 2 * (100000000 -
      (wave72 coordX i * wave72 coordX (i+d) +
        wave72 coordY i * wave72 coordY (i+d)))

  ∀ (i : Fin 36) (d : Fin 72), kerEntry i.val d.val := by decide +kernel

lemma norms :
  -- Each coordinate stores its 36 values offset by 10000, in little-endian base 65536.
  let coordX (i : ℕ) : ℤ :=
    (((147193287954361562757375683714588213576310979206449116036618287916576152515714632088697619445297556528770068731460219544437733700454023194437557726768227366880987156401696 >>> (16*i)) % 65536 : ℕ) : ℤ) - 10000

  let coordY (i : ℕ) : ℤ :=
    (((41027421361725504627558729567943646625044636860734234984681075102826766632709075793782132472053644840376154061075217730033623866218767606217065341841395204168250864520603408 >>> (16*i)) % 65536 : ℕ) : ℤ) - 10000

  ∀ i : Fin 36, coordX i.val ^ 2 + coordY i.val ^ 2 ≤ 100000000 := by decide +kernel

/- The old pairs are charged with multiplicity, using a single orientation.
     For every missing distance we may charge one additional pair at each
     level where that distance is required. -/
set_option maxHeartbeats 6000000 in
lemma layerEnergy (A L : Finset (ZMod 144)) (I : Finset ℕ) (sub : A ⊆ L)
      (miss : ∀ d ∈ I, 1 ≤ d ∧ d ≤ 45 ∧ ∀ x ∈ A, x + (d : (ZMod 144)) ∉ A)
      (cov : ∀ d ∈ I, ∃ u ∈ L, u + (d : (ZMod 144)) ∈ L) :
  let W : ℕ → ℕ := (fun d : ℕ => (70943918724446001406892910498221459287752127790122904710147835468955275432192968970299493522536942464302034148382107270901725733682144059749708335583146458803212600014115737655261641856928878018106671255271820537257793211998657444862210423881116909889092351869739781770841221030684996755685808443252212516649109456910864796138449867946230284288 >>> (16*d)) % 65536)
  let span (x : (ZMod 144 × ZMod 144)) := (x.2 - x.1).val
  (∑ p ∈ (A ×ˢ A).filter (fun p => 1 ≤ span p ∧ span p ≤ 71), W (span p)) +
  (∑ d ∈ I, W d) ≤ 10000 * L.card ^ 2 := by
  intro W span
  -- Each coordinate stores its 36 values offset by 10000, in little-endian base 65536.
  let coordX (i : ℕ) : ℤ :=
    (((147193287954361562757375683714588213576310979206449116036618287916576152515714632088697619445297556528770068731460219544437733700454023194437557726768227366880987156401696 >>> (16*i)) % 65536 : ℕ) : ℤ) - 10000

  let coordY (i : ℕ) : ℤ :=
    (((41027421361725504627558729567943646625044636860734234984681075102826766632709075793782132472053644840376154061075217730033623866218767606217065341841395204168250864520603408 >>> (16*i)) % 65536 : ℕ) : ℤ) - 10000


  let wave72 (f : ℕ → ℤ) (n : ℕ) : ℤ :=
    if n % 72 < 36 then f (n % 72) else -f (n % 72 - 36)

  let vx (u : ZMod 144) : ℤ := wave72 coordX u.val

  let vy (u : ZMod 144) : ℤ := wave72 coordY u.val

  let ker (u v : ZMod 144) : ℤ :=
    100000000 - (vx u * vx v + vy u * vy v)

  have kerSymm (u v : ZMod 144) : ker u v = ker v u := by
    unfold ker
    rw [mul_comm (vx u), mul_comm (vy u)]

  have vecNorm (u : ZMod 144) : vx u ^ 2 + vy u ^ 2 ≤ 100000000 := by
    have tab : ∀ i : Fin 36, coordX i.val ^ 2 + coordY i.val ^ 2 ≤ 100000000 := norms
    dsimp only [vx, vy, wave72]
    split_ifs with h
    · exact tab ⟨u.val % 72, h⟩
    · simpa only [neg_sq] using tab ⟨u.val % 72 - 36, by omega⟩

  have kerNN (u v : ZMod 144) : 0 ≤ ker u v := by
    have hsq : 0 ≤ (vx u - vx v)^2 + (vy u - vy v)^2 := by positivity
    unfold ker
    nlinarith only [vecNorm u, vecNorm v, hsq]

  have kerUpper (A : Finset (ZMod 144)) :
      (∑ p ∈ A ×ˢ A, ker p.1 p.2) ≤ 100000000 * (A.card : ℤ)^2 := by
    have square (f : ZMod 144 → ℤ) :
        (∑ u ∈ A, ∑ v ∈ A, f u * f v) = (∑ u ∈ A, f u)^2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
    have splitSum : (∑ p ∈ A ×ˢ A, ker p.1 p.2) =
        100000000 * (A.card : ℤ)^2 - ((∑ u ∈ A, vx u)^2 + (∑ u ∈ A, vy u)^2) := by
      rw [Finset.sum_product]
      simp only [ker, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul]
      rw [square vx, square vy]
      ring
    rw [splitSum]
    exact sub_le_self _ (by positivity)

  have waveHalf (f : ℕ → ℤ) (n : ℕ) : wave72 f (n+36) = -wave72 f n := by
    dsimp only [wave72]
    split_ifs with h₁ h₂ h₃
    · omega
    · have hd : (n+36) % 72 = n % 72 - 36 := by omega
      rw [hd, neg_neg]
    · have hd : (n+36) % 72 - 36 = n % 72 := by omega
      rw [hd]
    · omega

  have waveAdd (f : ℕ → ℤ) (u : ZMod 144) (d : ℕ) (hd : d ≤ 71) :
      wave72 f (u + d).val = wave72 f (u.val % 72 + d) := by
    have hval : (u + (d : ZMod 144)).val % 72 = (u.val + d) % 72 := by
      rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega)]
      exact Nat.mod_mod_of_dvd (u.val + d) (by decide : 72 ∣ 144)
    dsimp only [wave72]
    rw [hval, Nat.mod_add_mod]

  have kerFirst (i d : ℕ) (hi : i < 36) (hd : d ≤ 71) :
      10000 * (W d : ℤ) ≤ 2 * (100000000 -
        (wave72 coordX i * wave72 coordX (i+d) +
          wave72 coordY i * wave72 coordY (i+d))) :=
    grid ⟨i,hi⟩ ⟨d,by omega⟩
  have kerBound (u : ZMod 144) (d : ℕ) (hd : d ≤ 71) :
      10000 * (W d : ℤ) ≤ 2 * ker u (u + d) := by
    have period (f : ℕ → ℤ) : wave72 f u.val = wave72 f (u.val % 72) := by
      simp [wave72]
    unfold ker vx vy
    rw [waveAdd coordX u d hd, waveAdd coordY u d hd, period coordX, period coordY]
    by_cases h : u.val % 72 < 36
    · exact kerFirst _ _ h hd
    · set r := u.val % 72 - 36
      have hr : r < 36 := by omega
      have hu : u.val % 72 = r + 36 := by omega
      have ha : r + 36 + d = r + d + 36 := by omega
      rw [hu, ha, waveHalf coordX r, waveHalf coordY r, waveHalf coordX (r+d),
        waveHalf coordY (r+d), neg_mul_neg, neg_mul_neg]
      exact kerFirst _ _ hr hd

  have span_add (u : (ZMod 144)) (d : ℕ) (h : d < 144) : span (u,u+d) = d := by
    change (u + (d : (ZMod 144)) - u).val = d
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt h]

  have noReverse (B : Finset (ZMod 144 × ZMod 144)) (h : ∀ x ∈ B, 1 ≤ span x ∧ span x ≤ 71) :
      ∀ x ∈ B, x.swap ∉ B := by
    intro x hx hy
    have lo := h x hx
    have hi := h x.swap hy
    change 1 ≤ (x.1 - x.2).val ∧ (x.1 - x.2).val ≤ 71 at hi
    have e : x.1 - x.2 = -(x.2 - x.1) := (neg_sub _ _).symm
    have ne : x.2 - x.1 ≠ 0 := by
      intro he
      have l := lo.1
      simp [span, he] at l
    let _ : NeZero (x.2 - x.1) := ⟨ne⟩
    rw [e, ZMod.val_neg_of_ne_zero] at hi
    unfold span at lo
    omega

  classical
  choose! f hf using cov
  let old := (A ×ˢ A).filter (fun p => 1 ≤ span p ∧ span p ≤ 71)
  let edge := fun d : ℕ => (f d, f d + (d : (ZMod 144)))
  have val (d : ℕ) (hd : d ∈ I) : span (edge d) = d :=
    span_add _ _ (lt_of_le_of_lt (miss d hd).2.1 (by decide))
  have inj : Set.InjOn edge ↑I := by
    intro a ha b hb e
    exact (val a ha).symm.trans ((congrArg span e).trans (val b hb))
  have sep : Disjoint old (I.image edge) := by
    rw [disjoint_left]
    intro p hp he
    obtain ⟨d,hd,rfl⟩ := mem_image.mp he
    have hh := mem_product.mp (mem_filter.mp hp).1
    exact (miss d hd).2.2 (f d) hh.1 hh.2
  let U := old ∪ I.image edge
  have orient (p : (ZMod 144 × ZMod 144)) (hp : p ∈ U) : 1 ≤ span p ∧ span p ≤ 71 := by
    rcases mem_union.mp hp with h | h
    · exact (mem_filter.mp h).2
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    rw [val d hd]
    exact ⟨(miss d hd).1, le_trans (miss d hd).2.1 (by decide)⟩
  have inside : U ⊆ L ×ˢ L := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · have hh := mem_product.mp (mem_filter.mp h).1
      exact mem_product.mpr ⟨sub hh.1,sub hh.2⟩
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    exact mem_product.mpr (hf d hd)
  let K := fun p : (ZMod 144 × ZMod 144) => ker p.1 p.2
  have both : U ∪ U.image Prod.swap ⊆ L ×ˢ L := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact inside h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    have hy' := mem_product.mp (inside hy)
    exact mem_product.mpr ⟨hy'.2,hy'.1⟩
  have dis : Disjoint U (U.image Prod.swap) := by
    rw [disjoint_left]
    intro x hx hs
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
    exact noReverse U orient y hy hx
  have rev : (∑ y ∈ U.image Prod.swap, K y) = ∑ x ∈ U, K x := by
    rw [sum_image (show Set.InjOn Prod.swap (U : Set (ZMod 144 × ZMod 144)) from
      fun _ _ _ _ e => by simpa only [Prod.swap_swap] using congrArg Prod.swap e)]
    exact sum_congr rfl fun x _ => kerSymm x.2 x.1
  have upper : (∑ x ∈ U ∪ U.image Prod.swap, K x) ≤ 100000000 * (L.card : ℤ)^2 :=
    le_trans (sum_le_sum_of_subset_of_nonneg both fun x _ _ => kerNN x.1 x.2) (kerUpper L)
  rw [sum_union dis, rev] at upper
  have lower : 10000 * (∑ x ∈ U, (W (span x) : ℤ)) ≤ 2 * (∑ x ∈ U, K x) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply sum_le_sum
    intro x hx
    have l := kerBound x.1 (span x) (orient x hx).2
    have he : x.1 + (span x : (ZMod 144)) = x.2 := by
      unfold span; rw [ZMod.natCast_zmod_val,add_sub_cancel]
    rw [he] at l
    exact l
  have final : (∑ x ∈ U, (W (span x) : ℤ)) ≤ 10000 * (L.card : ℤ)^2 := by
    linarith only [lower, upper]
  dsimp only [U] at final
  rw [sum_union sep, sum_image inj] at final
  have e : (∑ i ∈ I, (W (span (edge i)) : ℤ)) = ∑ i ∈ I, (W i : ℤ) := by
    exact sum_congr rfl fun i hi => by rw [val i hi]
  rw [e] at final
  exact_mod_cast final

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 7000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_minimum_matchsticks_for_consecutive_squares_R2_H1_R1_H3_R1.H3 := by
  let W : ℕ → ℕ := (fun d : ℕ => (70943918724446001406892910498221459287752127790122904710147835468955275432192968970299493522536942464302034148382107270901725733682144059749708335583146458803212600014115737655261641856928878018106671255271820537257793211998657444862210423881116909889092351869739781770841221030684996755685808443252212516649109456910864796138449867946230284288 >>> (16*d)) % 65536)
  let span (x : (ZMod 144 × ZMod 144)) := (x.2 - x.1).val

  have span_add (u : (ZMod 144)) (d : ℕ) (h : d < 144) : span (u,u+d) = d := by
    change (u + (d : (ZMod 144)) - u).val = d
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt h]

  have noReverse (B : Finset (ZMod 144 × ZMod 144)) (h : ∀ x ∈ B, 1 ≤ span x ∧ span x ≤ 71) :
      ∀ x ∈ B, x.swap ∉ B := by
    intro x hx hy
    have lo := h x hx
    have hi := h x.swap hy
    change 1 ≤ (x.1 - x.2).val ∧ (x.1 - x.2).val ≤ 71 at hi
    have e : x.1 - x.2 = -(x.2 - x.1) := (neg_sub _ _).symm
    have ne : x.2 - x.1 ≠ 0 := by
      intro he
      have l := lo.1
      simp [span, he] at l
    let _ : NeZero (x.2 - x.1) := ⟨ne⟩
    rw [e, ZMod.val_neg_of_ne_zero] at hi
    unfold span at lo
    omega

  let gap (A : Finset (ZMod 144)) : ℕ :=
    ((Icc 1 45).filter fun k : ℕ => ∀ x ∈ A, x + (k : (ZMod 144)) ∉ A).sup id

  have gap_le (A : Finset (ZMod 144)) : gap A ≤ 45 := by
    unfold gap
    apply Finset.sup_le
    intro i hi
    exact (mem_Icc.mp (mem_filter.mp hi).1).2
  let holes (A : Finset (ZMod 144)) : Finset ℕ :=
    (Icc 1 45).filter fun k : ℕ => ∀ x ∈ A, x + (k : (ZMod 144)) ∉ A

  let oldWeight (A : Finset (ZMod 144)) : ℕ :=
    ∑ p ∈ (A ×ˢ A).filter (fun p => 1 ≤ span p ∧ span p ≤ 71), W (span p)

  let chargeFloor (A : Finset (ZMod 144)) (r : ℕ) : ℕ :=
    let e := oldWeight A
    let G := holes A
    ∑ t ∈ Icc 1 (gap A),
      let s := e + ∑ d ∈ G.filter (fun d => t ≤ d), W d
      max r (min 12 (Nat.sqrt ((s-1)/10000) + 1) - A.card)

  have isGap (A : Finset (ZMod 144)) (h : 0 < gap A) : gap A ∈ holes A := by
    have ne : (holes A).Nonempty := by
      by_contra he
      change 0 < (holes A).sup id at h
      rw [not_nonempty_iff_eq_empty.mp he,sup_empty] at h
      exact (lt_irrefl 0) h
    obtain ⟨d,hd,eq⟩ := sup_mem_of_nonempty (f := id) ne
    change d = gap A at eq
    rwa [← eq]

  let step (f : (Finset (ZMod 144)) → ℕ) (A : (Finset (ZMod 144))) : ℕ :=
    let k := gap A
    univ.inf' univ_nonempty fun x : (ZMod 144) =>
      let B := insert x (insert (x + (k : (ZMod 144))) A)
      (B \ A).card * k + f B
  have slice (k m r : ℕ) : (∑ t ∈ Icc 1 m, if t ≤ k then r else 0) ≤ r * k := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    apply Nat.mul_le_mul_left
    have sub : ((Icc 1 m).filter fun t : ℕ => t ≤ k) ⊆ Icc 1 k := by
      intro t ht
      obtain ⟨hi,hj⟩ := mem_filter.mp ht
      exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1,hj⟩
    simpa using card_le_card sub

  have grow (A : (Finset (ZMod 144))) (hp : 0 < gap A) (x : (ZMod 144)) :
      A.card < (insert x (insert (x + (gap A : (ZMod 144))) A)).card := by
    let S := ((Icc 1 45).filter fun k : ℕ => ∀ u ∈ A, u + (k : (ZMod 144)) ∉ A)
    have hS : S.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      change 0 < S.sup id at hp
      rw [h, sup_empty] at hp
      exact (lt_irrefl 0) hp
    obtain ⟨k,hk,he⟩ := sup_mem_of_nonempty (f := id) hS
    change k = gap A at he
    subst k
    apply card_lt_card
    rw [ssubset_iff_of_subset ((subset_insert _ A).trans (subset_insert _ _))]
    by_cases hx : x ∈ A
    · exact ⟨_, mem_insert_of_mem (mem_insert_self _ _), (mem_filter.mp hk).2 x hx⟩
    · exact ⟨x, mem_insert_self _ _, hx⟩


  have extant (B : Finset (ZMod 144)) (d : ℕ) (h : gap B < d) (u : d ≤ 45) :
      ∃ x ∈ B, x + (d : (ZMod 144)) ∈ B := by
    by_contra! bad
    exact (not_le.mpr h) (le_sup (f := id)
      (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,u⟩,bad⟩))

  /- The last charge supplies one extra site on levels up to the final gap.
     At every higher level the sites are all real. -/
  have reserve (m : ℕ) (A : Finset (ZMod 144)) (q : ℕ → ℕ)
      (small : ∀ t ∈ Icc 1 m, q t ≤ 12)
      (ready : ∀ B : Finset (ZMod 144), A ⊆ B → ∀ t ∈ Icc 1 m, gap B < t → q t ≤ B.card)
      (n : ℕ) (B : Finset (ZMod 144)) (sub : A ⊆ B) (depth : 11 ≤ B.card + n) :
      (∑ t ∈ Icc 1 m, (q t - B.card)) ≤ step^[n] gap B := by
    induction n generalizing B with
    | zero =>
      change _ ≤ gap B
      refine le_trans ?_ (show (∑ t ∈ Icc 1 m, if t ≤ gap B then 1 else 0) ≤ gap B by
        simpa using slice (gap B) m 1)
      apply sum_le_sum
      intro t ht
      have hq := small t ht
      split
      · omega
      · have h := ready B sub t ht (by omega)
        omega
    | succ n ih =>
      by_cases hp : gap B = 0
      · have z : ∀ t ∈ Icc 1 m, q t - B.card = 0 := by
          intro t ht
          exact Nat.sub_eq_zero_of_le (ready B sub t ht (by have := (mem_Icc.mp ht).1; omega))
        rw [sum_eq_zero z]
        exact Nat.zero_le _
      rw [Function.iterate_succ_apply']
      unfold step
      apply le_inf'
      intro x _
      let C := insert x (insert (x + (gap B : (ZMod 144))) B)
      have bc : B ⊆ C := (subset_insert _ B).trans (subset_insert _ _)
      have more : B.card < C.card := grow B (Nat.pos_of_ne_zero hp) x
      refine le_trans ?_ (Nat.add_le_add (slice (gap B) m (C \ B).card)
        (ih C (sub.trans bc) (by omega)))
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro t ht
      split
      · rw [card_sdiff_of_subset bc]
        omega
      · have h := ready B sub t ht (by omega)
        omega

  /- Prepay the next gap. This is valid even if no step remains. -/
  have prepaid (m : ℕ) (A : Finset (ZMod 144)) (q : ℕ → ℕ)
      (small : ∀ t ∈ Icc 1 m, q t ≤ 12)
      (ready : ∀ B : Finset (ZMod 144), A ⊆ B → ∀ t ∈ Icc 1 m, gap B < t → q t ≤ B.card)
      (n : ℕ) (B : Finset (ZMod 144)) (sub : A ⊆ B) (depth : 11 ≤ B.card + n) :
      gap B + (∑ t ∈ Icc 1 m, (q t - (B.card + 1))) ≤ step^[n] gap B := by
    cases n with
    | zero =>
      have z : ∀ t ∈ Icc 1 m, q t - (B.card + 1) = 0 := by
        intro t ht
        have h := small t ht
        omega
      rw [sum_eq_zero z, Nat.add_zero]
      exact le_rfl
    | succ n =>
      by_cases hp : gap B = 0
      · rw [hp,zero_add]
        refine le_trans (sum_le_sum ?_) (reserve m A q small ready (n+1) B sub depth)
        intro t _
        omega
      rw [Function.iterate_succ_apply']
      unfold step
      apply le_inf'
      intro x _
      let C := insert x (insert (x + (gap B : (ZMod 144))) B)
      have bc : B ⊆ C := (subset_insert _ B).trans (subset_insert _ _)
      have more : B.card < C.card := grow B (Nat.pos_of_ne_zero hp) x
      let j := (C \ B).card
      have eq : j = C.card - B.card := card_sdiff_of_subset bc
      have splitCost : j * gap B = gap B + (j-1) * gap B := by
        conv => lhs; lhs; rw [show j = 1+(j-1) by omega]
        rw [add_mul,one_mul]
      change _ ≤ j * gap B + step^[n] gap C
      rw [splitCost,add_assoc]
      apply Nat.add_le_add_left
      refine le_trans ?_ (Nat.add_le_add (slice (gap B) m (j-1))
        (reserve m A q small ready n C (sub.trans bc) (by omega)))
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro t ht
      split
      · omega
      · have h := ready B sub t ht (by omega)
        omega

  have priced (A B : Finset (ZMod 144)) (n : ℕ) (sub : A ⊆ B) (depth : 11 ≤ B.card + n) :
      chargeFloor A (B \ A).card ≤ (B \ A).card * gap A + step^[n] gap B ∧
      chargeFloor A ((B \ A).card + 1) + gap B ≤ gap A + ((B \ A).card * gap A + step^[n] gap B) := by
    let r := (B \ A).card
    let q (t : ℕ) := min 12 (Nat.sqrt ((oldWeight A +
      (∑ d ∈ (holes A).filter (fun d => t ≤ d), W d) - 1)/10000) + 1)
    have ready (S : Finset (ZMod 144)) (hS : A ⊆ S) (t : ℕ) (ht : t ∈ Icc 1 (gap A))
        (hg : gap S < t) : q t ≤ S.card := by
      let I := (holes A).filter (fun d => t ≤ d)
      have cov : ∀ d ∈ I, ∃ u ∈ S, u + (d : (ZMod 144)) ∈ S := by
        intro d hd
        obtain ⟨h,h'⟩ := mem_filter.mp hd
        exact extant S d (hg.trans_le h') (mem_Icc.mp (mem_filter.mp h).1).2
      have hbound : oldWeight A + (∑ d ∈ I, W d) ≤ 10000 * S.card ^ 2 := by
        apply layerEnergy A S I hS _ cov
        intro d hd
        obtain ⟨hh,hm⟩ := mem_filter.mp (mem_filter.mp hd).1
        exact ⟨(mem_Icc.mp hh).1,(mem_Icc.mp hh).2,hm⟩
      obtain ⟨a,b⟩ := mem_Icc.mp ht
      obtain ⟨x,hx,_⟩ := cov (gap A) (mem_filter.mpr ⟨isGap A (by omega),b⟩)
      have pos : 0 < S.card := card_pos.mpr ⟨x,hx⟩
      unfold q
      apply le_trans (min_le_right _ _)
      apply Nat.sqrt_lt'.mpr
      have p : 0 < S.card ^ 2 := by positivity
      change (oldWeight A + (∑ d ∈ I, W d) - 1) / 10000 < S.card ^ 2
      omega
    have hb (j : ℕ) : (∑ _t ∈ Icc 1 (gap A), j) = j * gap A := by
      rw [sum_const,Nat.card_Icc,smul_eq_mul,mul_comm]
      simp
    have eq : r = B.card - A.card := card_sdiff_of_subset sub
    have small : ∀ i ∈ Icc 1 (gap A), q i ≤ 12 := fun i _ => min_le_left _ _
    constructor
    · refine le_trans ?_ (Nat.add_le_add (hb r).le
        (reserve (gap A) A q small ready n B sub depth))
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro t _
      change max r (q t - A.card) ≤ r + (q t - B.card)
      omega
    have hi : chargeFloor A (r+1) ≤ (r+1)*gap A +
        ∑ t ∈ Icc 1 (gap A), (q t - (B.card+1)) := by
      rw [← hb,← sum_add_distrib]
      apply sum_le_sum
      intro t _
      change max (r+1) (q t - A.card) ≤ r+1 + (q t - (B.card+1))
      omega
    have low := prepaid (gap A) A q small ready n B sub depth
    change chargeFloor A (r+1) + gap B ≤ gap A + (r * gap A + step^[n] gap B)
    rw [add_mul,one_mul] at hi
    omega

  let finish (A : Finset (ZMod 144)) (b : ℕ) : Bool := decide (b ≤ gap A)

  let advance (f : Finset (ZMod 144) → ℕ → Bool) (A : Finset (ZMod 144)) (b : ℕ) : Bool :=
    let k := gap A
    if b ≤ k then true else if k = 0 then false else
    if b ≤ chargeFloor A 1 then true else
    (List.finRange 144).all fun a =>
      let x : (ZMod 144) := a
      let B := insert x (insert (x + (k : (ZMod 144))) A)
      let r := (B \ A).card
      decide (b ≤ chargeFloor A r) ||
      decide (b + k ≤ chargeFloor A (r+1) + gap B) ||
      f B (b - r*k)

  have sound (n : ℕ) (A : Finset (ZMod 144)) (b : ℕ) (depth : 11 ≤ A.card + n)
      (ok : advance^[n] finish A b = true) : b ≤ step^[n] gap A := by
    induction n generalizing A b with
    | zero => exact of_decide_eq_true ok
    | succ n ih =>
      rw [Function.iterate_succ_apply'] at ok ⊢
      by_cases z : gap A = 0
      · by_cases small : b ≤ gap A
        · exact le_trans (small.trans z.le) (Nat.zero_le _)
        simp only [advance,if_neg small,if_pos z,Bool.false_eq_true] at ok
      unfold step
      apply le_inf'
      intro x _
      let B := insert x (insert (x + (gap A : (ZMod 144))) A)
      let r := (B \ A).card
      have sub : A ⊆ B := (subset_insert _ A).trans (subset_insert _ _)
      have more : A.card < B.card := grow A (Nat.pos_of_ne_zero z) x
      have enough : 11 ≤ B.card + n := by omega
      have fresh : 1 ≤ r := by rw [show r = B.card - A.card from card_sdiff_of_subset sub]; omega
      change b ≤ r * gap A + step^[n] gap B
      by_cases cheap : b ≤ gap A
      · have h := Nat.mul_le_mul_right (gap A) fresh
        rw [one_mul] at h
        omega
      obtain ⟨direct,shift⟩ := priced A B n sub enough
      by_cases early : b ≤ chargeFloor A 1
      · have le : chargeFloor A 1 ≤ chargeFloor A r :=
          sum_le_sum fun _ _ => max_le_max fresh le_rfl
        exact early.trans (le.trans direct)
      simp only [advance,if_neg cheap,if_neg z,if_neg early] at ok
      have h := List.all_eq_true.mp ok x (List.mem_finRange _)
      change (decide (b ≤ chargeFloor A r) ||
        decide (b + gap A ≤ chargeFloor A (r+1) + gap B) ||
        advance^[n] finish B (b - r * gap A)) = true at h
      simp only [Bool.or_eq_true,decide_eq_true_eq] at h
      rcases h with (h|h)|h
      · exact h.trans direct
      · have bound : b + gap A ≤ gap A + (r * gap A + step^[n] gap B) := h.trans shift
        omega
      · have low := ih B _ enough h
        omega
  intro a b c d x hx card
  refine sound 7 {0,47,x,x + 46} 263 (by rw [card]) ?_
  by_cases lo : x.val ≤ 16
  · exact a x hx card lo
  by_cases mid : x.val ≤ 38
  · exact b x hx card ⟨by omega,mid⟩
  by_cases hi : x.val ≤ 45
  · exact c x hx card ⟨by omega,hi⟩
  exact d x hx card (by omega)

end OMA.R_minimum_matchsticks_for_consecutive_squares_R2_H1_R1_H3_R1_H3_R1
