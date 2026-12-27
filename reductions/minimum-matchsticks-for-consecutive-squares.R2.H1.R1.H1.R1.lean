import OMAReductions.R_minimum_matchsticks_for_consecutive_squares_R2_H1_R1

-- Credit: @S-Cassini-5895
-- Inward configuration. The frequency-two integer coordinates and their
-- bounds are adapted from @yi908478-oss, PR #378133, building on @justinehler.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c9913d89229f1f861da78383ea849a7f1c8d3c9e/proofs/minimum-matchsticks-for-consecutive-squares.R2.H1.R1.H2.lean
-- The charging argument is adapted from PR #378892. No dependency on its merge.
namespace OMA.R_minimum_matchsticks_for_consecutive_squares_R2_H1_R1_H1_R1
open Finset

/- Pay 140 for the sites 0, 47 and 46. To realize 45, either
   one or two fresh endpoints cost 45 each. The remaining fees required
   are respectively 263 and 218. These are finite checks, with no height
   function variables. Each uses seven more extensions and a terminal test.

   The packed constant stores the integer weights of PR #378133 in
   little-endian base 65536. In a level set each old pair consumes weight,
   even if several pairs have the same distance. Every missing distance
   needs one further pair. This gives a lower bound on the number of new
   sites at that level. Summation yields chargeFloor. Truncating counts
   at 13 only weakens this lower bound.

   At the terminal set, if no possible center meets all missing lengths
   of at least three, a second fresh site must cost at least three.
   Both tests are sufficient conditions. Neither is assumed proved. -/

def H1 : Prop :=
  let W : ℕ → ℕ := (fun d : ℕ => (70943918724446001406892910498221459287752127790122904710147835468955275432192968970299493522536942464302034148382107270901725733682144059749708335583146458803212600014115737655261641856928878018106671255271820537257793211998657444862210423881116909889092351869739781770841221030684996755685808443252212516649109456910864796138449867946230284288 >>> (16*d)) % 65536)
  let span (x : (ZMod 144 × ZMod 144)) := (x.2 - x.1).val
  let holes (A : Finset (ZMod 144)) : Finset ℕ :=
    (Icc 1 45).filter fun k : ℕ => ∀ x ∈ A, x + (k : ZMod 144) ∉ A
  let gap (A : Finset (ZMod 144)) := (holes A).sup id
  let oldWeight (A : Finset (ZMod 144)) : ℕ :=
    ∑ p ∈ (A ×ˢ A).filter (fun p => 1 ≤ span p ∧ span p ≤ 71), W (span p)
  let chargeFloor (A : Finset (ZMod 144)) (r : ℕ) : ℕ :=
    let e := oldWeight A
    let G := holes A
    ∑ t ∈ Icc 1 (gap A),
      let s := e + ∑ d ∈ G.filter (fun d => t ≤ d), W d
      max r (min 13 (Nat.sqrt ((s-1)/10000) + 1) - A.card)
  let finish (A : Finset (ZMod 144)) (b : ℕ) : Bool :=
    decide (b ≤ gap A) ||
    (decide (b ≤ gap A + 3) &&
     (List.finRange 144).all (fun a => let x : ZMod 144 := a;
         decide (∃ d ∈ holes A, 3 ≤ d ∧ x + (d : ZMod 144) ∉ A ∧ x - (d : ZMod 144) ∉ A)))
  let advance (f : Finset (ZMod 144) → ℕ → Bool) (A : Finset (ZMod 144)) (b : ℕ) : Bool :=
    let k := gap A
    if b ≤ k then true else if k = 0 then false else
    if b ≤ chargeFloor A 1 then true else
    let paid2 := decide (b ≤ 2*k ∨ b ≤ chargeFloor A 2)
    (List.finRange 144).all fun a =>
      let x : ZMod 144 := a
      let y : ZMod 144 := x + (k : ZMod 144)
      if x ∈ A ∨ y ∈ A then f (insert x (insert y A)) (b-k)
      else paid2 || f (insert x (insert y A)) (b-2*k)
  ∀ x : (ZMod 144), x ∈ ({0,47,46} : Finset (ZMod 144)) ∨ x + 45 ∈ ({0,47,46} : Finset (ZMod 144)) →
    advance^[7] finish {x, x + 45, 0, 47, 46} 263 = true

def H2 : Prop :=
  let W : ℕ → ℕ := (fun d : ℕ => (70943918724446001406892910498221459287752127790122904710147835468955275432192968970299493522536942464302034148382107270901725733682144059749708335583146458803212600014115737655261641856928878018106671255271820537257793211998657444862210423881116909889092351869739781770841221030684996755685808443252212516649109456910864796138449867946230284288 >>> (16*d)) % 65536)
  let span (x : (ZMod 144 × ZMod 144)) := (x.2 - x.1).val
  let holes (A : Finset (ZMod 144)) : Finset ℕ :=
    (Icc 1 45).filter fun k : ℕ => ∀ x ∈ A, x + (k : ZMod 144) ∉ A
  let gap (A : Finset (ZMod 144)) := (holes A).sup id
  let oldWeight (A : Finset (ZMod 144)) : ℕ :=
    ∑ p ∈ (A ×ˢ A).filter (fun p => 1 ≤ span p ∧ span p ≤ 71), W (span p)
  let chargeFloor (A : Finset (ZMod 144)) (r : ℕ) : ℕ :=
    let e := oldWeight A
    let G := holes A
    ∑ t ∈ Icc 1 (gap A),
      let s := e + ∑ d ∈ G.filter (fun d => t ≤ d), W d
      max r (min 13 (Nat.sqrt ((s-1)/10000) + 1) - A.card)
  let finish (A : Finset (ZMod 144)) (b : ℕ) : Bool :=
    decide (b ≤ gap A) ||
    (decide (b ≤ gap A + 3) &&
     (List.finRange 144).all (fun a => let x : ZMod 144 := a;
         decide (∃ d ∈ holes A, 3 ≤ d ∧ x + (d : ZMod 144) ∉ A ∧ x - (d : ZMod 144) ∉ A)))
  let advance (f : Finset (ZMod 144) → ℕ → Bool) (A : Finset (ZMod 144)) (b : ℕ) : Bool :=
    let k := gap A
    if b ≤ k then true else if k = 0 then false else
    if b ≤ chargeFloor A 1 then true else
    let paid2 := decide (b ≤ 2*k ∨ b ≤ chargeFloor A 2)
    (List.finRange 144).all fun a =>
      let x : ZMod 144 := a
      let y : ZMod 144 := x + (k : ZMod 144)
      if x ∈ A ∨ y ∈ A then f (insert x (insert y A)) (b-k)
      else paid2 || f (insert x (insert y A)) (b-2*k)
  ∀ x : (ZMod 144), x ∉ ({0,47,46} : Finset (ZMod 144)) → x + 45 ∉ ({0,47,46} : Finset (ZMod 144)) →
    advance^[7] finish {x, x + 45, 0, 47, 46} 218 = true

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

set_option maxHeartbeats 5500000 in
theorem main : H1 → H2 → OMA.R_minimum_matchsticks_for_consecutive_squares_R2_H1_R1.H1 := by
  let W : ℕ → ℕ := (fun d : ℕ => (70943918724446001406892910498221459287752127790122904710147835468955275432192968970299493522536942464302034148382107270901725733682144059749708335583146458803212600014115737655261641856928878018106671255271820537257793211998657444862210423881116909889092351869739781770841221030684996755685808443252212516649109456910864796138449867946230284288 >>> (16*d)) % 65536)
  let span (x : (ZMod 144 × ZMod 144)) := (x.2 - x.1).val
  let gap (A : Finset (ZMod 144)) : ℕ :=
    ((Icc 1 45).filter fun k : ℕ => ∀ x ∈ A, x + (k : (ZMod 144)) ∉ A).sup id

  have gap_le (A : Finset (ZMod 144)) : gap A ≤ 45 := by
    unfold gap
    apply Finset.sup_le
    intro i hi
    exact (mem_Icc.mp (mem_filter.mp hi).1).2

  have anti {A B : Finset (ZMod 144)} (h : A ⊆ B) : gap B ≤ gap A := by
    unfold gap
    apply Finset.sup_le
    intro d hd
    obtain ⟨hi,hn⟩ := mem_filter.mp hd
    exact le_sup (f := id) (mem_filter.mpr ⟨hi, fun x hx hy => hn x (h hx) (h hy)⟩)


  let holes (A : Finset (ZMod 144)) : Finset ℕ :=
    (Icc 1 45).filter fun k : ℕ => ∀ x ∈ A, x + (k : (ZMod 144)) ∉ A

  let oldWeight (A : Finset (ZMod 144)) : ℕ :=
    ∑ p ∈ (A ×ˢ A).filter (fun p => 1 ≤ span p ∧ span p ≤ 71), W (span p)

  let chargeFloor (A : Finset (ZMod 144)) (r : ℕ) : ℕ :=
    let e := oldWeight A
    let G := holes A
    ∑ t ∈ Icc 1 (gap A),
      let s := e + ∑ d ∈ G.filter (fun d => t ≤ d), W d
      max r (min 13 (Nat.sqrt ((s-1)/10000) + 1) - A.card)

  have isGap (A : Finset (ZMod 144)) (h : 0 < gap A) : gap A ∈ holes A := by
    have ne : (holes A).Nonempty := by
      by_contra he
      change 0 < (holes A).sup id at h
      rw [not_nonempty_iff_eq_empty.mp he,sup_empty] at h
      exact (lt_irrefl 0) h
    obtain ⟨d,hd,eq⟩ := sup_mem_of_nonempty (f := id) ne
    change d = gap A at eq
    rwa [← eq]

  have floorAt (A L : Finset (ZMod 144)) (t r : ℕ) (ht : t ∈ Icc 1 (gap A))
      (sub : A ⊆ L) (enough : r ≤ (L \ A).card)
      (cov : 13 ≤ L.card ∨ ∀ d ∈ (holes A).filter (fun d => t ≤ d), ∃ u ∈ L, u + (d : (ZMod 144)) ∈ L) :
      max r (min 13 (Nat.sqrt ((oldWeight A +
        (∑ d ∈ (holes A).filter (fun d => t ≤ d), W d) - 1)/10000) + 1) - A.card) ≤
        (L \ A).card := by
    apply max_le enough
    rw [card_sdiff_of_subset sub]
    apply Nat.sub_le_sub_right
    rcases cov with many|real
    · exact le_trans (min_le_left _ _) many
    apply le_trans (min_le_right _ _)
    let I := (holes A).filter (fun d => t ≤ d)
    have hi : gap A ∈ I := by
      obtain ⟨a,b⟩ := mem_Icc.mp ht
      exact mem_filter.mpr ⟨isGap A (by omega),b⟩
    have pos : 0 < L.card := by
      obtain ⟨x,hx,_⟩ := real _ hi
      exact card_pos.mpr ⟨x,hx⟩
    have hbound : oldWeight A + (∑ d ∈ I, W d) ≤ 10000 * L.card ^ 2 := by
      apply layerEnergy A L I sub _ real
      intro d hd
      obtain ⟨hh,hm⟩ := mem_filter.mp (mem_filter.mp hd).1
      exact ⟨(mem_Icc.mp hh).1,(mem_Icc.mp hh).2,hm⟩
    apply Nat.sqrt_lt'.mpr
    have p : 0 < L.card ^ 2 := by positivity
    change (oldWeight A + (∑ d ∈ I, W d) - 1) / 10000 < L.card ^ 2
    omega

  have energyFloor (M : (ZMod 144) → ℕ) (A : Finset (ZMod 144)) (r : ℕ)
      (paid : ∀ u ∈ A, gap A ≤ M u)
      (enough : ∀ t ∈ Icc 1 (gap A), r ≤ ((univ.filter fun u => t ≤ M u) \ A).card)
      (cov : ∀ d ∈ Icc 1 45, ∃ u : (ZMod 144), d ≤ M u ∧ d ≤ M (u+d)) :
      chargeFloor A r ≤ ∑ u ∈ univ \ A, M u := by
    let L := fun t => univ.filter fun u => t ≤ M u
    have sub (t : ℕ) (ht : t ∈ Icc 1 (gap A)) : A ⊆ L t :=
      fun u hu => mem_filter.mpr ⟨mem_univ _,(mem_Icc.mp ht).2.trans (paid u hu)⟩
    have key : chargeFloor A r ≤ ∑ t ∈ Icc 1 (gap A), (L t \ A).card := by
      apply sum_le_sum
      intro t ht
      apply floorAt A (L t) t r ht (sub t ht) (enough t ht)
      right
      intro d hd
      obtain ⟨h,td⟩ := mem_filter.mp hd
      obtain ⟨x,hx,hy⟩ := cov d (mem_filter.mp h).1
      exact ⟨x,mem_filter.mpr ⟨mem_univ _,le_trans td hx⟩,
        mem_filter.mpr ⟨mem_univ _,le_trans td hy⟩⟩
    have ev (t : ℕ) : L t \ A = (univ \ A).filter (fun u => t ≤ M u) := by
      ext x
      simp [L,and_comm]
    refine le_trans key ?_
    simp_rw [ev, card_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro u _
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    have small : ((Icc 1 (gap A)).filter (fun t => t ≤ M u)) ⊆ Icc 1 (M u) := by
      exact fun t ht => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp ht).1).1,(mem_filter.mp ht).2⟩
    simpa using card_le_card small

  /- Absence of a common center at lengths at least three forces another
  payment of at least three, even when the largest gap itself is small. -/
  let finish (A : Finset (ZMod 144)) (b : ℕ) : Bool :=
    decide (b ≤ gap A) ||
    (decide (b ≤ gap A + 3) &&
     (List.finRange 144).all (fun a => let x : (ZMod 144) := a;
         decide (∃ d ∈ holes A, 3 ≤ d ∧ x + (d : (ZMod 144)) ∉ A ∧ x - (d : (ZMod 144)) ∉ A)))

  have singleOutside (M : (ZMod 144) → ℕ) (A : Finset (ZMod 144)) (d : ℕ)
      (hd : d ∈ holes A) (cov : ∀ k ∈ Icc 1 45, ∃ u : (ZMod 144), k ≤ M u ∧ k ≤ M (u+k)) :
      ∃ x ∈ univ \ A, d ≤ M x := by
    obtain ⟨hc,h⟩ := mem_filter.mp hd
    obtain ⟨x,hx,hy⟩ := cov d hc
    by_cases hx' : x ∈ A
    · exact ⟨_,mem_sdiff.mpr ⟨mem_univ _,h x hx'⟩,hy⟩
    exact ⟨x,mem_sdiff.mpr ⟨mem_univ _,hx'⟩,hx⟩

  have finishOK (M : (ZMod 144) → ℕ) (A : Finset (ZMod 144)) (b : ℕ)
      (cov : ∀ d ∈ Icc 1 45, ∃ u : (ZMod 144), d ≤ M u ∧ d ≤ M (u+d))
      (pass : finish A b = true) : b ≤ ∑ u ∈ univ \ A, M u := by
    simp only [finish, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at pass
    rcases pass with h | ⟨h,blocked⟩
    · by_cases hz : gap A = 0
      · omega
      obtain ⟨x,hx,px⟩ := singleOutside M A _ (isGap A (by omega)) cov
      exact h.trans (px.trans (single_le_sum (f := M) (fun _ _ => Nat.zero_le _) hx))
    have pos : 0 < gap A := by
      obtain ⟨d,hd,hd3,_⟩ := of_decide_eq_true (List.all_eq_true.mp blocked 0 (List.mem_finRange _))
      have le : d ≤ gap A := le_sup (f := id) hd
      omega
    obtain ⟨x,hx,px⟩ := singleOutside M A _ (isGap A pos) cov
    obtain ⟨d,hd,hd3,ha,hs⟩ := of_decide_eq_true (List.all_eq_true.mp blocked x (List.mem_finRange _))
    obtain ⟨hc,miss⟩ := mem_filter.mp hd
    have fresh : ∀ u ∈ insert x A, u + (d : (ZMod 144)) ∉ insert x A := by
      intro u hu he
      rcases mem_insert.mp hu with hux|hu
      · subst u
        rcases mem_insert.mp he with eq | hin
        · have zero : (d : (ZMod 144)) = 0 := add_left_cancel (eq.trans (add_zero _).symm)
          have k := congrArg ZMod.val zero
          have le := mem_Icc.mp hc
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at k
          omega
        exact ha hin
      rcases mem_insert.mp he with eq|hin
      · exact hs (by rw [← eq,add_sub_cancel_right]; exact hu)
      exact miss _ hu hin
    obtain ⟨y,hy,py⟩ := singleOutside M (insert x A) d (mem_filter.mpr ⟨hc,fresh⟩) cov
    obtain ⟨hyu,hyn⟩ := mem_sdiff.mp hy
    have yne : y ≠ x := fun e => hyn (mem_insert.mpr (.inl e))
    have hy' : y ∈ (univ \ A).erase x :=
      mem_erase.mpr ⟨yne,mem_sdiff.mpr ⟨hyu,fun e => hyn (mem_insert.mpr (.inr e))⟩⟩
    rw [← add_sum_erase _ _ hx]
    exact h.trans (Nat.add_le_add px ((hd3.trans py).trans
      (single_le_sum (f := M) (fun _ _ => Nat.zero_le _) hy')))

  let advance (f : Finset (ZMod 144) → ℕ → Bool) (A : Finset (ZMod 144)) (b : ℕ) : Bool :=
    let k := gap A
    if b ≤ k then true else if k = 0 then false else
    if b ≤ chargeFloor A 1 then true else
    let paid2 := decide (b ≤ 2*k ∨ b ≤ chargeFloor A 2)
    (List.finRange 144).all fun a =>
      let x : (ZMod 144) := a
      let y : (ZMod 144) := x + (k : (ZMod 144))
      if x ∈ A ∨ y ∈ A then f (insert x (insert y A)) (b-k)
      else paid2 || f (insert x (insert y A)) (b-2*k)

  have sound (M : (ZMod 144) → ℕ)
      (cov : ∀ d ∈ Icc 1 45, ∃ u : (ZMod 144), d ≤ M u ∧ d ≤ M (u+d))
      (n : ℕ) (A : Finset (ZMod 144)) (b : ℕ) (paid : ∀ u ∈ A, gap A ≤ M u)
      (ok : advance^[n] finish A b = true) : b ≤ ∑ u ∈ univ \ A, M u := by
    induction n generalizing A b with
    | zero => exact finishOK M A b cov ok
    | succ n ih =>
      rw [Function.iterate_succ_apply'] at ok
      let k := gap A
      by_cases hz : k = 0
      · have h : b ≤ k := by
          by_contra hn
          simp only [advance, if_neg (show ¬ b ≤ gap A from hn), if_pos (show gap A = 0 from hz), Bool.false_eq_true] at ok
        omega
      have hole := isGap A (Nat.pos_of_ne_zero hz)
      obtain ⟨ht,miss⟩ := mem_filter.mp hole
      obtain ⟨x,hx,hy⟩ := cov _ ht
      let y := x + (k : (ZMod 144))
      let B := insert x (insert y A)
      have sub : A ⊆ B := (subset_insert _ _).trans (subset_insert _ _)
      have payB : ∀ u ∈ B, k ≤ M u := by
        intro u hu
        simp only [B,mem_insert] at hu
        rcases hu with rfl|hu|hu
        · exact hx
        · rw [hu]; exact hy
        exact paid u hu
      have inc : 1 ≤ (B \ A).card := by
        apply card_pos.mpr
        by_cases h : x ∈ A
        · exact ⟨y,mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_self _ _),miss x h⟩⟩
        exact ⟨x,mem_sdiff.mpr ⟨mem_insert_self _ _,h⟩⟩
      have splitPay : (B \ A).card * k + (∑ u ∈ univ \ B, M u) ≤ ∑ u ∈ univ \ A, M u := by
        have price : (B \ A).card * k ≤ ∑ u ∈ B \ A, M u := by
          rw [← smul_eq_mul, ← sum_const]
          exact sum_le_sum fun u hu => payB u (mem_sdiff.mp hu).1
        have a := sum_sdiff (f := M) sub
        have c := sum_sdiff (f := M) (subset_univ A)
        have d := sum_sdiff (f := M) (subset_univ B)
        omega
      have byCount (r : ℕ) (h : r ≤ (B \ A).card) :
          chargeFloor A r ≤ ∑ u ∈ univ \ A, M u := by
        apply energyFloor M A r paid _ cov
        intro t ht'
        apply le_trans h
        apply card_le_card
        intro u hu
        obtain ⟨hu₁,hu₂⟩ := mem_sdiff.mp hu
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,
          (mem_Icc.mp ht').2.trans (payB _ hu₁)⟩,hu₂⟩
      have next (r : ℕ) (h : r ≤ (B \ A).card)
          (check : advance^[n] finish B (b - r*k) = true) :
          b ≤ ∑ u ∈ univ \ A, M u := by
        have h1 := ih B _ (fun u hu => (anti sub).trans (payB u hu)) check
        have h2 := Nat.mul_le_mul_right k h
        omega
      by_cases cheap : b ≤ k
      · have h' := Nat.mul_le_mul_right k inc
        omega
      by_cases enough : b ≤ chargeFloor A 1
      · exact enough.trans (byCount 1 inc)
      simp only [advance, if_neg (show ¬ b ≤ gap A from cheap), if_neg (show gap A ≠ 0 from hz), if_neg enough] at ok
      have seen := List.all_eq_true.mp ok x (List.mem_finRange _)
      change (if x ∈ A ∨ y ∈ A then advance^[n] finish B (b-k) else
        decide (b ≤ 2*k ∨ b ≤ chargeFloor A 2) || advance^[n] finish B (b-2*k)) = true at seen
      split at seen
      · exact next 1 inc (by simpa using seen)
      next h =>
        have neq : x ≠ y := by
          intro e
          have eq : (k : (ZMod 144)) = 0 := add_left_cancel (e.symm.trans (add_zero _).symm)
          have hl : k ≤ 45 := gap_le _
          have zv := congrArg ZMod.val eq
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at zv
          omega
        have h2 : 2 ≤ (B \ A).card := by
          have small : ({x,y} : Finset (ZMod 144)) ⊆ B \ A := by
            intro u hu
            simp only [mem_insert,mem_singleton] at hu
            rcases hu with rfl|rfl
            · exact mem_sdiff.mpr ⟨mem_insert_self _ _, fun hx' => h (.inl hx')⟩
            exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_self _ _),fun hy' => h (.inr hy')⟩
          simpa [neq] using card_le_card small
        rw [Bool.or_eq_true, decide_eq_true_eq] at seen
        rcases seen with (h₁|h₁)|h₁
        · have h' := Nat.mul_le_mul_right k h2
          omega
        · exact h₁.trans (byCount 2 h2)
        exact next 2 h2 h₁

  intro one two M m0 m47 _ m46 _ _ full
  let A : Finset (ZMod 144) := {0,47,46}
  have start : gap A = 45 := by decide +kernel
  have payment : ∀ u ∈ A, gap A ≤ M u := by
    rw [start]
    simp only [A,mem_insert,mem_singleton]
    intro u hu
    rcases hu with rfl|rfl|rfl <;> omega
  have cov : ∀ d ∈ Icc 1 45, ∃ x : (ZMod 144), d ≤ M x ∧ d ≤ M (x+d) := by
    intro d hd
    obtain ⟨lo,hi⟩ := mem_Icc.mp hd
    exact full d (mem_Icc.mpr ⟨lo,by omega⟩)
  obtain ⟨x,hx,hy⟩ := cov 45 (by decide)
  let y := x + (45 : (ZMod 144))
  have hy' : 45 ≤ M y := hy
  let B := insert x (insert y A)
  have sub : A ⊆ B := (subset_insert _ _).trans (subset_insert _ _)
  have pay : ∀ u ∈ B, 45 ≤ M u := by
    intro u hu
    rcases mem_insert.mp hu with h|h
    · exact h ▸ hx
    rcases mem_insert.mp h with h|h
    · exact h ▸ hy'
    rw [← start]; exact payment u h
  have pp : ∀ u ∈ B, gap B ≤ M u := fun u hu => (gap_le B).trans (pay u hu)
  have inc : (B \ A).card * 45 ≤ ∑ u ∈ B \ A, M u := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun u hu => pay u (mem_sdiff.mp hu).1
  have rem : 308 ≤ (∑ u ∈ univ \ B, M u) + (∑ u ∈ B \ A, M u) := by
    by_cases meet : x ∈ A ∨ y ∈ A
    · have cnt : 1 ≤ (B \ A).card := by
        have hx' : x ∈ A → y ∉ A := by
          have h := (mem_filter.mp (isGap A (by omega))).2
          rw [start] at h
          exact h x
        apply card_pos.mpr
        by_cases h : x ∈ A
        · exact ⟨y,mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_self _ _),hx' h⟩⟩
        exact ⟨x,mem_sdiff.mpr ⟨mem_insert_self _ _,h⟩⟩
      have h := sound M cov 7 B 263 pp (one x meet)
      exact le_trans (show 308 ≤ 263 + 1 * 45 by decide)
        (Nat.add_le_add h ((Nat.mul_le_mul_right _ cnt).trans inc))
    have hxn : x ∉ A := fun e => meet (.inl e)
    have hyn : y ∉ A := fun e => meet (.inr e)
    have neq : x ≠ y := by
      intro hxy
      have err : (45 : (ZMod 144)) = 0 := add_left_cancel (hxy.symm.trans (add_zero _).symm)
      exact (by decide : (45 : (ZMod 144)) ≠ 0) err
    have cnt : 2 ≤ (B \ A).card := by
      have tmp : ({x,y} : Finset (ZMod 144)) ⊆ B \ A := by
        intro u hu
        rcases mem_insert.mp hu with h|h
        · rw [h]; exact mem_sdiff.mpr ⟨mem_insert_self _ _,hxn⟩
        rw [mem_singleton.mp h]
        exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_self _ _),hyn⟩
      simpa [neq] using card_le_card tmp
    have h := sound M cov 7 B 218 pp (two x hxn hyn)
    exact le_trans (show 308 ≤ 218 + 2 * 45 by decide)
      (Nat.add_le_add h ((Nat.mul_le_mul_right _ cnt).trans inc))
  have price : 140 ≤ ∑ u ∈ A, M u := by
    rw [show A = {0,47,46} from rfl, sum_insert (by decide), sum_insert (by decide),
      sum_singleton,m0,m47]
    omega
  refine le_trans (show 448 ≤ 308+140 by decide) ((Nat.add_le_add rem price).trans ?_)
  rw [add_assoc,sum_sdiff sub,sum_sdiff (subset_univ B)]

end OMA.R_minimum_matchsticks_for_consecutive_squares_R2_H1_R1_H1_R1
