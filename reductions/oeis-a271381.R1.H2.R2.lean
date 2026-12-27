import OMAReductions.R_oeis_a271381_R1

-- Reduction oeis-a271381.R1.H2.R2 of step oeis-a271381.R1.H2
-- Credit: @dchaplinsky

namespace OMA.R_oeis_a271381_R1_H2_R2

/-!
Sun's uniqueness question for two squares and two cubes, OEIS A271381(i).
The finite argument certifies at least two representations in [128,2^27)
outside 203 and 219. The bit sets track distinct larger cube bases.

For large n, write one square as (2u)^2. The ordering constraints cost
a factor of at most four. The complete modular count is at least
q^3/(9(T+5)) for every residue when all prime factors of q are at most T.
For odd prime powers lift a nonzero square, for powers of two lift an odd
cube. The product estimate groups the two potential primes 6j+5 and 6j+7.

At T = floor(n^(1/6))+1 the remaining hypotheses are a lower bound for
the major arc contribution and a bound on cancellation by the minor arcs.
Orthogonality and the modular count then give at least T^3/3072 sorted
representations. Both Fourier estimates remain open.
-/
open OMA.S_oeis_a271381

namespace Cover74

-- The shift argument adapts @ashikul's proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/mo-446469.R1.H1.lean#L20-L31 (via LTS Wiki)
-- Balanced blocks extend our method for two squares and two fourth powers.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382747
-- Multiplicity and ordered cube bases extend the five-term blocks.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382866
private theorem shift_sound (bits : ℕ) (w : ℕ → ℕ) (k c : ℕ)
    (h : (Nat.rec (motive := fun _ => ℕ) 0
      (fun j acc => acc ||| (bits <<< w j)) c).testBit k = true) :
    ∃ j r : ℕ, j < c ∧ bits.testBit r = true ∧ k = r + w j := by
  induction c with
  | zero => change (0 : ℕ).testBit k = true at h; simp at h
  | succ c ih =>
    change ((Nat.rec (motive := fun _ => ℕ) 0
      (fun j acc => acc ||| (bits <<< w j)) c) ||| (bits <<< w c)).testBit k = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨j,r,hj,hr,e⟩ := ih h
      exact ⟨j,r,Nat.lt_succ_of_lt hj,hr,e⟩
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at h
      have hle : w c ≤ k := of_decide_eq_true h.1
      exact ⟨c, _, Nat.lt_succ_self _, h.2, (Nat.sub_add_cancel hle).symm⟩

/-- A block with start i stores the shifts j^e - i^e for i ≤ j < i + 2^h.
    Splitting each block in half keeps the intermediate shifts small. -/
private theorem block (b e h i k : ℕ)
    (hk : (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => b)
      (fun d row l => let j := l + 2^d; row l ||| (row j <<< (j^e-l^e))) h i).testBit k = true) :
    ∃ j r : ℕ, j < i + 2^h ∧ b.testBit r = true ∧ i^e + k = j^e + r := by
  induction h generalizing i k with
  | zero => exact ⟨i, k, by simp, hk, rfl⟩
  | succ h ih =>
    let row := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => b)
      (fun d row l => let j := l + 2^d; row l ||| (row j <<< (j^e-l^e))) h
    change (row i ||| (row (i+2^h) <<< ((i+2^h)^e-i^e))).testBit k = true at hk
    rw [Nat.testBit_or, Bool.or_eq_true] at hk
    rw [pow_succ]
    rcases hk with h₁ | h₂
    · obtain ⟨j,r,hj,hr,he⟩ := ih i k h₁
      exact ⟨j,r,by omega,hr,he⟩
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at h₂
      obtain ⟨j,r,hj,hr,he⟩ := ih _ _ h₂.2
      have hle : (i+2^h)^e-i^e ≤ k := of_decide_eq_true h₂.1
      have ht : i^e ≤ (i+2^h)^e := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
      exact ⟨j,r,by omega,hr,by omega⟩

/-- For each possible largest cube base, the first mask records existence.
The second mask records existence for two distinct largest cube bases.
An intersection across the split gives a new pair of witnesses. -/
private theorem double_tree (bits : ℕ → ℕ) (Q : ℕ → Prop) (n : ℕ)
    (base : ∀ i r, (bits i).testBit r = true → i^3 + r = n → Q i)
    (h i k : ℕ) (hk : i^3 + k = n) :
    let t := Nat.rec (motive := fun _ => ℕ → ℕ × ℕ) (fun l => (bits l, 0))
      (fun s row l =>
        let j := l + 2^s
        let d := j^3 - l^3
        let u := row l
        let v := row j
        let r := v.1 <<< d
        (u.1 ||| r, u.2 ||| (v.2 <<< d) ||| (u.1 &&& r))) h i
    (t.1.testBit k = true → ∃ j, i ≤ j ∧ j < i + 2^h ∧ Q j) ∧
    (t.2.testBit k = true → ∃ j l, j < l ∧ Q j ∧ Q l) := by
  induction h generalizing i k with
  | zero =>
    exact ⟨fun hb => ⟨i, le_rfl, by simp, base i k hb hk⟩, by simp⟩
  | succ h ih =>
    let row := Nat.rec (motive := fun _ => ℕ → ℕ × ℕ) (fun l => (bits l, 0))
      (fun s row l =>
        let j := l + 2^s
        let d := j^3 - l^3
        let u := row l
        let v := row j
        let r := v.1 <<< d
        (u.1 ||| r, u.2 ||| (v.2 <<< d) ||| (u.1 &&& r))) h
    let j := i + 2^h
    let d := j^3 - i^3
    have hl := ih i k hk
    have ht : i^3 ≤ j^3 := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
    have hs (hdk : d ≤ k) : j^3 + (k-d) = n := by unfold d at *; omega
    have hr (hb : ((row j).1 <<< d).testBit k = true) :
        ∃ v, j ≤ v ∧ v < j + 2^h ∧ Q v := by
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at hb
      exact (ih j (k-d) (hs (of_decide_eq_true hb.1))).1 hb.2
    constructor
    · change ((row i).1 ||| ((row j).1 <<< d)).testBit k = true → _
      rw [Nat.testBit_or, Bool.or_eq_true, pow_succ]
      rintro (ha | hb)
      · obtain ⟨v,hv,hv',hq⟩ := hl.1 ha
        exact ⟨v,hv,by omega,hq⟩
      · obtain ⟨v,hv,hv',hq⟩ := hr hb
        exact ⟨v,by omega,by omega,hq⟩
    · change ((row i).2 ||| ((row j).2 <<< d) |||
        ((row i).1 &&& ((row j).1 <<< d))).testBit k = true → _
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true,
        Bool.or_eq_true, Bool.and_eq_true]
      rintro ((ha | hb) | ⟨ha,hb⟩)
      · exact hl.2 ha
      · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at hb
        exact (ih j (k-d) (hs (of_decide_eq_true hb.1))).2 hb.2
      · obtain ⟨v,_,hv,hv'⟩ := hl.1 ha
        obtain ⟨w,hw,_,hw'⟩ := hr hb
        exact ⟨v,w,hv.trans_le hw,hv',hw'⟩

private theorem two (n u v x y u' v' x' y' : ℕ)
    (h : (u^2+v^2+x^3+y^3=n ∧ 2 ∣ u*v ∧ u ≤ v ∧ x ≤ y) ∧
      (u'^2+v'^2+x'^3+y'^3=n ∧ 2 ∣ u'*v' ∧ u' ≤ v' ∧ x' ≤ y') ∧
      (u,v,x,y) ≠ (u',v',x',y')) : 1 < a n := by
  have inside (s t i j : ℕ) (e : s^2+t^2+i^3+j^3=n) :
      (s,t,i,j) ∈ Finset.range (n+1) ×ˢ Finset.range (n+1) ×ˢ
        Finset.range (n+1) ×ˢ Finset.range (n+1) := by
    have hs := Nat.le_self_pow (by decide : 2 ≠ 0) s
    have ht := Nat.le_self_pow (by decide : 2 ≠ 0) t
    have hi := Nat.le_self_pow (by decide : 3 ≠ 0) i
    have hj := Nat.le_self_pow (by decide : 3 ≠ 0) j
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  unfold a
  exact Finset.one_lt_card.mpr ⟨_, Finset.mem_filter.mpr ⟨inside u v x y h.1.1, h.1⟩,
    _, Finset.mem_filter.mpr ⟨inside u' v' x' y' h.2.1.1, h.2.1⟩, h.2.2⟩

private theorem unpack (A d X H N : ℕ)
    (cert :
      let tree (b e : ℕ) := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => b)
        (fun s row l => let j := l + 2^s; row l ||| (row j <<< (j^e-l^e)))
      let shift (b : ℕ) (w : ℕ → ℕ) := Nat.rec (motive := fun _ => ℕ) 0
        (fun j acc => acc ||| (b <<< w j))
      let sq := shift (tree 1 2 d 0) (fun u => (2*u)^2) A
      let bits := fun y => shift sq (fun x => x^3) (min (y+1) X)
      let t := Nat.rec (motive := fun _ => ℕ → ℕ × ℕ) (fun l => (bits l, 0))
        (fun s row l =>
          let j := l + 2^s
          let r := j^3 - l^3
          let u := row l
          let v := row j
          let m := v.1 <<< r
          (u.1 ||| m, u.2 ||| (v.2 <<< r) ||| (u.1 &&& m))) H 0
      let mask : ℕ := (1 <<< N)-1
      let extra : ℕ := (2^128-1) ||| 2^142 ||| 2^147 ||| 2^203 ||| 2^219 ||| 2^467 ||| 2^723
      ((t.2 ||| extra) &&& mask) = mask)
    (n : ℕ) (hn : n < N) (h : 128 ≤ n) (h1 : n ≠ 203) (h2 : n ≠ 219) : 1 < a n := by
  let tree (b e : ℕ) := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => b)
    (fun s row l => let j := l + 2^s; row l ||| (row j <<< (j^e-l^e)))
  let shift (b : ℕ) (w : ℕ → ℕ) := Nat.rec (motive := fun _ => ℕ) 0
    (fun j acc => acc ||| (b <<< w j))
  let sq := shift (tree 1 2 d 0) (fun u => (2*u)^2) A
  let bits := fun y => shift sq (fun x => x^3) (min (y+1) X)
  let t := Nat.rec (motive := fun _ => ℕ → ℕ × ℕ) (fun l => (bits l, 0))
    (fun s row l =>
      let j := l + 2^s
      let r := j^3 - l^3
      let u := row l
      let v := row j
      let m := v.1 <<< r
      (u.1 ||| m, u.2 ||| (v.2 <<< r) ||| (u.1 &&& m))) H 0
  let mask : ℕ := (1 <<< N)-1
  let extra : ℕ := (2^128-1) ||| 2^142 ||| 2^147 ||| 2^203 ||| 2^219 ||| 2^467 ||| 2^723
  have hm : mask.testBit n = true := by
    dsimp only [mask]
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hn
  have ht : ((t.2 ||| extra) &&& mask).testBit n = true := by rw [cert]; exact hm
  rw [Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true] at ht
  rcases ht.1 with hmain | hsmall
  · let Q := fun y => ∃ u v x : ℕ, u^2+v^2+x^3+y^3=n ∧ 2 ∣ u*v ∧ u ≤ v ∧ x ≤ y
    have base : ∀ i r, (bits i).testBit r = true → i^3 + r = n → Q i := by
      intro i r hr he
      obtain ⟨x, _, hx, hs, h₁⟩ := shift_sound sq (fun x => x^3) r (min (i+1) X) hr
      obtain ⟨u, _, _, hu, h₂⟩ := shift_sound (tree 1 2 d 0) (fun u => (2*u)^2) _ A hs
      obtain ⟨v, w, _, hw, h₃⟩ := block 1 2 d 0 _ hu
      have hw0 : w = 0 := by
        by_contra he'
        have hh := Nat.testBit_lt_two_pow (x := 1) (Nat.one_lt_two_pow he')
        rw [hh] at hw
        contradiction
      rcases le_total (2*u) v with hle | hle
      · exact ⟨2*u,v,x,by omega,dvd_mul_of_dvd_left (dvd_mul_right _ _) _,hle,by omega⟩
      · exact ⟨v,2*u,x,by omega,dvd_mul_of_dvd_right (dvd_mul_right _ _) _,hle,by omega⟩
    obtain ⟨i,j,hij,hi,hj⟩ := (double_tree bits Q n base H 0 n (by simp)).2 hmain
    obtain ⟨u,v,x,hu⟩ := hi
    obtain ⟨s,w,z,hs⟩ := hj
    exact two n u v x i s w z j ⟨hu,hs,fun eq => hij.ne (congrArg (fun q => q.2.2.2) eq)⟩
  · simp only [extra, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one,
      Bool.or_eq_true, decide_eq_true_eq] at hsmall
    have : n = 142 ∨ n = 147 ∨ n = 467 ∨ n = 723 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact two 142 1 4 0 5 0 4 1 5 (by decide +kernel)
    · exact two 147 8 9 1 1 1 12 1 1 (by decide +kernel)
    · exact two 467 4 10 2 7 4 9 3 7 (by decide +kernel)
    · exact two 723 8 17 3 7 8 10 6 7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem finite {n : ℕ} (h : 128 ≤ n) (hn : n < 134217728) (h1 : n ≠ 203) (h2 : n ≠ 219) :
    1 < a n := by
  exact unpack 256 11 96 9 134217728 (by decide +kernel) n hn h h1 h2

end Cover74

namespace Sorting74
open Finset

private theorem restore {u v w z : ℕ} (h : decide (u ≤ v) = decide (w ≤ z))
    (hl : min u v = min w z) (hh : max u v = max w z) :
    u = w ∧ v = z := by
  by_cases hu : u ≤ v <;> by_cases hw : w ≤ z <;> simp [hu, hw] at h <;> omega

theorem sorted (n T : ℕ) :
    (((Finset.range (T^3) ×ˢ Finset.range (T^3) ×ˢ Finset.range (T^2) ×ˢ
       Finset.range (T^2)).filter (fun v =>
       (2*v.1)^2 + v.2.1^2 + v.2.2.1^3 + v.2.2.2^3 = n)).card) ≤ 4 * a n := by
  let sol := ((range (n+1) ×ˢ range (n+1) ×ˢ range (n+1) ×ˢ range (n+1)).filter
    (fun q => q.1^2+q.2.1^2+q.2.2.1^3+q.2.2.2^3 = n ∧ 2 ∣ q.1*q.2.1 ∧
      q.1 ≤ q.2.1 ∧ q.2.2.1 ≤ q.2.2.2))
  let sortPair (v : ℕ × ℕ × ℕ × ℕ) :=
    ((decide (2*v.1 ≤ v.2.1), decide (v.2.2.1 ≤ v.2.2.2)),
      (min (2*v.1) v.2.1, max (2*v.1) v.2.1, min v.2.2.1 v.2.2.2, max v.2.2.1 v.2.2.2))
  have card : ((univ : Finset (Bool × Bool)) ×ˢ sol).card = 4 * a n := by
    rw [card_product, card_univ, Fintype.card_prod, Fintype.card_bool]
    rfl
  rw [← card]
  apply card_le_card_of_injOn sortPair
  · rintro ⟨u,v,x,y⟩ h
    have eq : (2*u)^2 + v^2 + x^3 + y^3 = n := (mem_filter.mp h).2
    have hu := Nat.le_self_pow (by decide : 2 ≠ 0) (2*u)
    have hv := Nat.le_self_pow (by decide : 2 ≠ 0) v
    have hx := Nat.le_self_pow (by decide : 3 ≠ 0) x
    have hy := Nat.le_self_pow (by decide : 3 ≠ 0) y
    refine mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨?_,?_,?_,?_,?_⟩⟩
    · simp only [sortPair, mem_product, mem_range]
      exact ⟨by omega,by omega,by omega,by omega⟩
    · dsimp only [sortPair]
      rw [← eq]
      rcases le_total (2*u) v with h | h <;> rcases le_total x y with h' | h'
      all_goals simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h, h']
      all_goals ring
    · dsimp only [sortPair]
      rw [min_mul_max]
      exact dvd_mul_of_dvd_left (dvd_mul_right 2 u) v
    · exact min_le_max
    · exact min_le_max
  · rintro ⟨u,v,x,y⟩ _ ⟨u',v',x',y'⟩ _ eq
    simp only [sortPair, Prod.mk.injEq] at eq
    obtain ⟨⟨sq,cu⟩,lo,hi,lo',hi'⟩ := eq
    obtain ⟨hu,hv⟩ := restore sq lo hi
    obtain ⟨hx,hy⟩ := restore cu lo' hi'
    exact Prod.ext (by omega) (Prod.ext hv (Prod.ext hx hy))

end Sorting74

-- The circle, lifting and Fourier arguments adapt the five-term case.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382866

namespace Density
namespace OddLocal

open Finset

theorem nonzero_coords {K : Type*} [Field K] {x y d : K} (hd : d ≠ 0) (eq : x^2+y^2=d) : x ≠ 0 ∨ y ≠ 0 := by
  by_contra! h
  exact hd (by rw [← eq, h.1, h.2]; simp)

/-- A root of minus one factors the circle equation into two linear factors.
Prescribe a nonzero first factor, even when the target is zero. -/
theorem split_circle {K : Type*} [Field K] [Fintype K] (two : (2 : K) ≠ 0) {i : K} (hi : i^2 = -1) (d : K) :
    Fintype.card K - 1 ≤ Nat.card ({z : K × K // z.1^2 + z.2^2 = d ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)}) := by
  classical
  have ni : i ≠ 0 := by
    rintro rfl
    simp at hi
  let x (s : Kˣ) := ((s : K) + d / s) / 2
  let y (s : Kˣ) := ((s : K) - d / s) / (2*i)
  have plus (s : Kˣ) : x s + i*y s = s := by
    unfold x y
    field_simp
    ring
  have minus (s : Kˣ) : x s - i*y s = d / s := by
    unfold x y
    field_simp
    ring
  have eq (s : Kˣ) : (x s)^2 + (y s)^2 = d := by
    calc
      _ = (x s + i*y s)*(x s - i*y s) := by linear_combination (y s)^2 * hi
      _ = d := by rw [plus, minus, mul_div_cancel₀ _ (Units.ne_zero s)]
  have nonzero (s : Kˣ) : x s ≠ 0 ∨ y s ≠ 0 := by
    by_contra! h
    exact s.ne_zero (by rw [← plus s, h.1, h.2]; simp)
  let f : Kˣ → {z : K × K // z.1^2 + z.2^2 = d ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)} := fun s => ⟨(x s, y s), eq s, nonzero s⟩
  have inj : Function.Injective f := by
    intro s t e
    have h := congrArg (fun z : {z : K × K // z.1^2 + z.2^2 = d ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)} => z.1.1 + i*z.1.2) e
    change x s + i*y s = x t + i*y t at h
    rw [plus, plus] at h
    exact Units.ext h
  simpa only [Nat.card_eq_fintype_card, Fintype.card_units] using
    Nat.card_le_card_of_injective f inj

/-- Rational parametrization with the missing point at infinity. -/
theorem unit_circle {K : Type*} [Field K] [Fintype K] (two : (2 : K) ≠ 0) (ns : ¬ ∃ i : K, i^2 = -1) :
    Fintype.card K + 1 ≤ Nat.card ({z : K × K // z.1^2 + z.2^2 = (1 : K) ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)}) := by
  classical
  have den (t : K) : 1 + t^2 ≠ 0 := by
    intro h
    apply ns
    exact ⟨t, by linear_combination h⟩
  let x (t : K) := 2/(1+t^2)-1
  let y (t : K) := 2*t/(1+t^2)
  have eq (t : K) : (x t)^2 + (y t)^2 = 1 := by
    have := den t
    unfold x y
    field_simp
    ring
  have nz (t : K) : x t + 1 ≠ 0 := by
    unfold x
    rw [sub_add_cancel]
    exact div_ne_zero two (den t)
  have back (t : K) : y t / (x t + 1) = t := by
    apply (div_eq_iff (nz t)).mpr
    unfold x y
    rw [sub_add_cancel]
    ring
  let f : Option K → {z : K × K // z.1^2 + z.2^2 = (1 : K) ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)}
    | none => ⟨(-1, 0), by simp⟩
    | some t => ⟨(x t, y t), eq t, nonzero_coords one_ne_zero (eq t)⟩
  have inj : Function.Injective f := by
    rintro (_|s) (_|t) h
    · rfl
    · have e := congrArg (fun z : {z : K × K // z.1^2 + z.2^2 = (1 : K) ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)} => z.1.1) h
      change -1 = x t at e
      exact (nz t (by rw [← e, neg_add_cancel])).elim
    · have e := congrArg (fun z : {z : K × K // z.1^2 + z.2^2 = (1 : K) ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)} => z.1.1) h
      change x s = -1 at e
      exact (nz s (by rw [e, neg_add_cancel])).elim
    · have e := congrArg (fun z : {z : K × K // z.1^2 + z.2^2 = (1 : K) ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)} => z.1.2 / (z.1.1+1)) h
      change y s / (x s + 1) = y t / (x t + 1) at e
      rw [back, back] at e
      exact congrArg some e
  simpa only [Nat.card_eq_fintype_card, Fintype.card_option] using
    Nat.card_le_card_of_injective f inj

/-- Multiplication by a point of nonzero norm embeds the unit circle in that fiber. -/
theorem scale_circle {K : Type*} [Field K] [Fintype K] {a b d : K} (hab : a^2+b^2=d) (hd : d ≠ 0) :
    Nat.card ({z : K × K // z.1^2 + z.2^2 = (1 : K) ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)}) ≤ Nat.card ({z : K × K // z.1^2 + z.2^2 = d ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)}) := by
  let X (z : {z : K × K // z.1^2 + z.2^2 = (1 : K) ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)}) := a*z.1.1 - b*z.1.2
  let Y (z : {z : K × K // z.1^2 + z.2^2 = (1 : K) ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)}) := b*z.1.1 + a*z.1.2
  have eq (z : {z : K × K // z.1^2 + z.2^2 = (1 : K) ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)}) : (X z)^2 + (Y z)^2 = d := by
    calc
      _ = (a^2+b^2)*(z.1.1^2+z.1.2^2) := by unfold X Y; ring
      _ = d := by rw [hab, z.2.1, mul_one]
  let f : {z : K × K // z.1^2 + z.2^2 = (1 : K) ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)} → {z : K × K // z.1^2 + z.2^2 = d ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)} := fun z =>
    ⟨(X z, Y z), eq z, nonzero_coords hd (eq z)⟩
  have backX (z : {z : K × K // z.1^2 + z.2^2 = (1 : K) ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)}) : a*X z + b*Y z = d*z.1.1 := by
    unfold X Y
    rw [← hab]
    ring
  have backY (z : {z : K × K // z.1^2 + z.2^2 = (1 : K) ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)}) : a*Y z - b*X z = d*z.1.2 := by
    unfold X Y
    rw [← hab]
    ring
  apply Nat.card_le_card_of_injective f
  intro z w e
  have ex : X z = X w := congrArg (fun u : {z : K × K // z.1^2 + z.2^2 = d ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)} => u.1.1) e
  have ey : Y z = Y w := congrArg (fun u : {z : K × K // z.1^2 + z.2^2 = d ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)} => u.1.2) e
  apply Subtype.ext
  apply Prod.ext
  · apply mul_left_cancel₀ hd
    rw [← backX, ← backX, ex, ey]
  · apply mul_left_cancel₀ hd
    rw [← backY, ← backY, ex, ey]

theorem fibers {K : Type*} [Field K] [Fintype K] (n : K) (C : Finset K) (m : ℕ)
    (bound : ∀ c ∈ C, m ≤ Nat.card ({z : K × K // z.1^2 + z.2^2 = (n-c^3) ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)})) :
    C.card * m ≤ Nat.card ({v : K × K × K // v.1^2 + v.2.1^2 + v.2.2^3 = n ∧ (v.1 ≠ 0 ∨ v.2.1 ≠ 0)}) := by
  let f : (Σ c : C, {z : K × K // z.1^2 + z.2^2 = (n-(c : K)^3) ∧ (z.1 ≠ 0 ∨ z.2 ≠ 0)}) →
      {v : K × K × K // v.1^2 + v.2.1^2 + v.2.2^3 = n ∧ (v.1 ≠ 0 ∨ v.2.1 ≠ 0)} :=
    fun z => ⟨(z.2.1.1, z.2.1.2, z.1.1), eq_sub_iff_add_eq.mp z.2.2.1, z.2.2.2⟩
  have inj : Function.Injective f := by
    rintro ⟨⟨c, hc⟩, ⟨⟨a,b⟩, h⟩⟩ ⟨⟨r, hr⟩, ⟨⟨x,y⟩, g⟩⟩ eq
    have same : (a,b,c) = (x,y,r) := congrArg Subtype.val eq
    simp only [Prod.mk.injEq] at same
    rcases same with ⟨rfl, rfl, rfl⟩
    rfl
  refine le_trans ?_ (Nat.card_le_card_of_injective f inj)
  rw [Nat.card_sigma]
  calc
    _ = ∑ _c : C, m := by simp
    _ ≤ _ := sum_le_sum fun c _ => bound c c.2

theorem small3 : ∀ a : ZMod 3, 2 ≤ Nat.card {v : ZMod 3 × ZMod 3 × ZMod 3 //
        v.1^2 + v.2.1^2 + v.2.2^3 = a ∧ (v.1 ≠ 0 ∨ v.2.1 ≠ 0)} := by
      simp only [Nat.card_eq_fintype_card]
      decide +kernel

theorem base (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (n : ZMod p) :
    (p-1)*(p-2) ≤ Nat.card {v : ZMod p × ZMod p × ZMod p //
      v.1^2 + v.2.1^2 + v.2.2^3 = n ∧ (v.1 ≠ 0 ∨ v.2.1 ≠ 0)} := by
  have prime : p.Prime := Fact.out
  have two : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq prime Nat.prime_two]
    exact hp
  by_cases small : p = 3
  · subst p
    exact small3 n
  have large : 5 ≤ p := by have := prime.eq_two_or_odd; have hh := prime.two_le; omega
  by_cases root : ∃ i : ZMod p, i^2 = -1
  · obtain ⟨i, hi⟩ := root
    refine le_trans ?_ (fibers n univ (p-1) ?_)
    · rw [card_univ, ZMod.card, mul_comm (p-1)]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    · intro c _
      simpa only [ZMod.card] using split_circle two hi (n-c^3)
  · let C := univ.filter (fun c : ZMod p => n - c^3 ≠ 0)
    have count : p-3 ≤ C.card := by
      have eq : (univ.filter fun x : ZMod p => n - x^3 = 0) = Polynomial.nthRootsFinset 3 n := by
        ext x
        simp only [mem_filter, mem_univ, true_and, Polynomial.mem_nthRootsFinset (by decide : 0 < 3),
          sub_eq_zero, eq_comm]
      have h := card_filter_add_card_filter_not (s := univ) (fun c : ZMod p => n - c^3 = 0)
      rw [eq,card_univ,ZMod.card,Polynomial.nthRootsFinset_def] at h
      have hl := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 3 n)
      change p-3 ≤ (univ.filter fun c : ZMod p => ¬ n - c^3 = 0).card
      omega
    refine le_trans ?_ (fibers n C (p+1) ?_)
    · refine le_trans ?_ (Nat.mul_le_mul_right (p+1) count)
      rw [show p-1 = p-5+4 by omega, show p-2 = p-5+3 by omega,
        show p-3 = p-5+2 by omega, show p+1 = p-5+6 by omega]
      nlinarith
    · intro c hc
      obtain ⟨a, b, eq⟩ := ZMod.sq_add_sq p (n-c^3)
      have h := (unit_circle two root).trans (scale_circle eq (mem_filter.mp hc).2)
      simpa only [ZMod.card] using h

end OddLocal

namespace OddLift

/-- An error divisible by p^(e+1) has square zero modulo p^(e+2). -/
theorem nil {p e : ℕ} [Fact p.Prime]
    (π : ZMod (p^(e+1+1)) →+* ZMod (p^(e+1)))
    (d : ZMod (p^(e+1+1))) (hd : π d = 0) : d^2 = 0 := by
  have div : p^(e+1) ∣ d.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [← map_natCast π, ZMod.natCast_zmod_val, hd]
  have div2 : p^(e+1+1) ∣ d.val^2 := by
    apply dvd_trans (show p^(e+1+1) ∣ p^((e+1)*2) from pow_dvd_pow p (by omega))
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd div 2
  simpa only [Nat.cast_pow, ZMod.natCast_zmod_val] using
    (ZMod.natCast_eq_zero_iff _ _).mpr div2

theorem unit {p e : ℕ} [Fact p.Prime]
    (ρ : ZMod (p^(e+1)) →+* ZMod p) {x : ZMod (p^(e+1))}
    (h : ρ x ≠ 0) : IsUnit x := by
  have nd : ¬ p ∣ x.val := by
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast ρ, ZMod.natCast_zmod_val]
    exact h
  have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime)
    (show 0 < e+1 by omega)).mpr nd
  rwa [ZMod.natCast_zmod_val] at hu

/-- Lift a specified nonzero square root by one linear correction per level. -/
theorem square {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a : ZMod p}
    (ha : a ≠ 0) (e : ℕ) (ρ : ZMod (p^(e+1)) →+* ZMod p)
    (w : ZMod (p^(e+1))) (hw : ρ w = a^2) :
    ∃ x, ρ x = a ∧ x^2 = w := by
  induction e with
  | zero =>
    have initial (q : ℕ) (eq : q = p) (φ : ZMod q →+* ZMod p)
        (v : ZMod q) (hv : φ v = a^2) : ∃ x, φ x = a ∧ x^2 = v := by
      subst q
      have hr : φ = RingHom.id _ := Subsingleton.elim _ _
      subst φ
      exact ⟨a, rfl, hv.symm⟩
    exact initial _ (pow_one p) ρ w hw
  | succ e ih =>
    let ρ' := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero e)) (ZMod p)
    have dvd : p^(e+1) ∣ p^(e+1+1) := pow_dvd_pow p (Nat.le_succ _)
    let π := ZMod.castHom dvd (ZMod (p^(e+1)))
    have comp (y) : ρ' (π y) = ρ y := RingHom.congr_fun (Subsingleton.elim (ρ'.comp π) ρ) y
    obtain ⟨y, hy, hys⟩ := ih ρ' (π w) ((comp w).trans hw)
    obtain ⟨x, hx⟩ := ZMod.castHom_surjective dvd y
    change π x = y at hx
    have hxa : ρ x = a := by rw [← comp, hx, hy]
    let d := w - x^2
    have hd : π d = 0 := by
      dsimp only [d]
      rw [map_sub, map_pow, hx, hys, sub_self]
    have h2 : (2 : ZMod p) ≠ 0 := by
      rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h)
    have hu : IsUnit (2*x) := by
      apply unit ρ
      rw [map_mul, map_ofNat, hxa]
      exact mul_ne_zero h2 ha
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hu
    refine ⟨x+d*u, ?_, ?_⟩
    · rw [map_add, map_mul, ← comp d, hd, map_zero, zero_mul, add_zero, hxa]
    · calc
        (x+d*u)^2 = x^2+(2*x*u)*d+d^2*u^2 := by ring
        _ = w := by
          rw [hu, nil π d hd, zero_mul, one_mul, add_zero]
          dsimp only [d]
          ring

/-- The free coordinates can record any index below p^e in their high digits. -/
theorem free {p e : ℕ} [Fact p.Prime] (ρ : ZMod (p^(e+1)) →+* ZMod p)
    (a : ZMod p) (i : Fin (p^e)) :
    ∃ x, ρ x = a ∧ x.val / p = i.val := by
  have hp := (Fact.out : p.Prime).pos
  have hlt : a.val + p*i.val < p^(e+1) := by
    calc
      _ < p + p*i.val := Nat.add_lt_add_right a.val_lt _
      _ = (i.val+1)*p := by ring
      _ ≤ p^e*p := Nat.mul_le_mul_right _ i.isLt
      _ = _ := (pow_succ p e).symm
  refine ⟨↑(a.val + p*i.val), ?_, ?_⟩
  · rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_self,
      zero_mul, add_zero]
  · rw [ZMod.val_natCast_of_lt hlt, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt a.val_lt,
      zero_add]

theorem lift (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (base : ∀ n : ZMod p, (p-1)*(p-2) ≤ Nat.card {v : ZMod p × ZMod p × ZMod p //
      v.1^2 + v.2.1^2 + v.2.2^3 = n ∧ (v.1 ≠ 0 ∨ v.2.1 ≠ 0)})
    (e : ℕ) (n : ZMod (p^(e+1))) :
    p^(2*e)*((p-1)*(p-2)) ≤ Nat.card {v : ZMod (p^(e+1)) × ZMod (p^(e+1)) × ZMod (p^(e+1)) //
      v.1^2 + v.2.1^2 + v.2.2^3 = n} := by
  let ρ := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero e)) (ZMod p)
  let B := {v : ZMod p × ZMod p × ZMod p //
    v.1^2 + v.2.1^2 + v.2.2^3 = ρ n ∧ (v.1 ≠ 0 ∨ v.2.1 ≠ 0)}
  let S := {v : ZMod (p^(e+1)) × ZMod (p^(e+1)) × ZMod (p^(e+1)) //
    v.1^2 + v.2.1^2 + v.2.2^3 = n}
  -- The residue of the first coordinate specifies which square was free.
  let read (v : S) :=
    (((if ρ v.val.1 = 0 then v.val.1 else v.val.2.1).val / p, v.val.2.2.val / p),
      (ρ v.val.1, ρ v.val.2.1, ρ v.val.2.2))
  have fill : ∀ u : (Fin (p^e) × Fin (p^e)) × B, ∃ v : S,
      read v = ((u.1.1.val, u.1.2.val), u.2.val) := by
    rintro ⟨⟨i,j⟩, ⟨⟨a,b,c⟩, h, hne⟩⟩
    change a^2 + b^2 + c^3 = ρ n at h
    change a ≠ 0 ∨ b ≠ 0 at hne
    obtain ⟨z,hz,hj⟩ := free ρ c j
    by_cases ha : a = 0
    · obtain ⟨x,hx,hi⟩ := free ρ a i
      have hw : ρ (n-x^2-z^3) = b^2 := by
        rw [map_sub, map_sub, map_pow, map_pow, hx, hz, ← h]
        ring
      obtain ⟨y,hy,hs⟩ := square hp (hne.resolve_left (not_not.mpr ha)) e ρ _ hw
      have H : x^2+y^2+z^3 = n := by rw [hs]; ring
      refine ⟨⟨(x,y,z), H⟩, ?_⟩
      simp only [read, hx, hy, hz, ha, if_true, hi, hj]
    · obtain ⟨y,hy,hi⟩ := free ρ b i
      have hw : ρ (n-y^2-z^3) = a^2 := by
        rw [map_sub, map_sub, map_pow, map_pow, hy, hz, ← h]
        ring
      obtain ⟨x,hx,hs⟩ := square hp ha e ρ _ hw
      have H : x^2+y^2+z^3 = n := by rw [hs]; ring
      refine ⟨⟨(x,y,z), H⟩, ?_⟩
      simp only [read, hx, hy, hz, ha, if_false, hi, hj]
  choose f hf using fill
  have inj : Function.Injective f := by
    intro u v h
    have he := (hf u).symm.trans ((congrArg read h).trans (hf v))
    have h1 := congrArg Prod.fst he
    exact Prod.ext (Prod.ext (Fin.ext (congrArg Prod.fst h1)) (Fin.ext (congrArg Prod.snd h1)))
      (Subtype.ext (congrArg Prod.snd he))
  calc
    _ ≤ p^(2*e)*Nat.card B := Nat.mul_le_mul_left _ (base (ρ n))
    _ = Nat.card ((Fin (p^e) × Fin (p^e)) × B) := by
      rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, two_mul, pow_add]
    _ ≤ Nat.card S := Nat.card_le_card_of_injective f inj

theorem cube {p : ℕ} [Fact p.Prime] (hp : p ≠ 3) {a : ZMod p}
    (ha : a ≠ 0) (e : ℕ) (ρ : ZMod (p^(e+1)) →+* ZMod p)
    (w : ZMod (p^(e+1))) (hw : ρ w = a^3) :
    ∃ x, ρ x = a ∧ x^3 = w := by
  induction e with
  | zero =>
    have initial (q : ℕ) (eq : q = p) (φ : ZMod q →+* ZMod p)
        (v : ZMod q) (hv : φ v = a^3) : ∃ x, φ x = a ∧ x^3 = v := by
      subst q
      have hr : φ = RingHom.id _ := Subsingleton.elim _ _
      subst φ
      exact ⟨a, rfl, hv.symm⟩
    exact initial _ (pow_one p) ρ w hw
  | succ e ih =>
    let ρ' := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero e)) (ZMod p)
    have dvd : p^(e+1) ∣ p^(e+1+1) := pow_dvd_pow p (Nat.le_succ _)
    let π := ZMod.castHom dvd (ZMod (p^(e+1)))
    have comp (y) : ρ' (π y) = ρ y := RingHom.congr_fun (Subsingleton.elim (ρ'.comp π) ρ) y
    obtain ⟨y, hy, hys⟩ := ih ρ' (π w) ((comp w).trans hw)
    obtain ⟨x, hx⟩ := ZMod.castHom_surjective dvd y
    change π x = y at hx
    have hxa : ρ x = a := by rw [← comp, hx, hy]
    let d := w - x^3
    have hd : π d = 0 := by
      dsimp only [d]
      rw [map_sub, map_pow, hx, hys, sub_self]
    have h3 : (3 : ZMod p) ≠ 0 := by
      change ((3 : ℕ) : ZMod p) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).mp h)
    have hu : IsUnit (3*x^2) := by
      apply unit ρ
      rw [map_mul, map_ofNat, map_pow, hxa]
      exact mul_ne_zero h3 (pow_ne_zero _ ha)
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hu
    refine ⟨x+d*u, ?_, ?_⟩
    · rw [map_add, map_mul, ← comp d, hd, map_zero, zero_mul, add_zero, hxa]
    · calc
        (x+d*u)^3 = x^3+(3*x^2*u)*d+d^2*(3*x*u^2+d*u^3) := by ring
        _ = w := by
          rw [hu, nil π d hd, zero_mul, one_mul, add_zero]
          dsimp only [d]
          ring

theorem two (k : ℕ) (n : ZMod (2^(k+1))) :
    (2^(k+1))^3 ≤ 2 * Nat.card {v : ZMod (2^(k+1)) × ZMod (2^(k+1)) × ZMod (2^(k+1)) × ZMod (2^(k+1)) //
    (2*v.1)^2 + v.2.1^2 + v.2.2.1^3 + v.2.2.2^3 = n} := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let ρ := ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero k)) (ZMod 2)
  let S := {v : ZMod (2^(k+1)) × ZMod (2^(k+1)) × ZMod (2^(k+1)) × ZMod (2^(k+1)) //
    (2*v.1)^2 + v.2.1^2 + v.2.2.1^3 + v.2.2.2^3 = n}
  let read (v : S) := (v.val.1, v.val.2.1, v.val.2.2.1.val / 2)
  have fill : ∀ t : ZMod (2^(k+1)) × ZMod (2^(k+1)) × Fin (2^k), ∃ v : S,
      read v = (t.1,t.2.1,t.2.2.val) := by
    rintro ⟨u,v,i⟩
    let a := n - ((2*u)^2+v^2)
    obtain ⟨x,hx,hi⟩ := free ρ (ρ a - 1) i
    have hc : ∀ z : ZMod 2, z^3 = z := by decide
    have he : ρ (a-x^3) = 1^3 := by rw [map_sub,map_pow,hx,hc,one_pow];ring
    obtain ⟨y,_,hy⟩ := cube (by decide : 2 ≠ 3) (by decide : (1:ZMod 2) ≠ 0) k ρ _ he
    refine ⟨⟨(u,v,x,y), ?_⟩, ?_⟩
    · change (2*u)^2+v^2+x^3+y^3=n
      rw [hy];unfold a;ring
    · simp [read,hi]
  choose f hf using fill
  have inj : Function.Injective f := by
    intro u v h
    have he := (hf u).symm.trans ((congrArg read h).trans (hf v))
    simp only [Prod.mk.injEq] at he
    exact Prod.ext he.1 (Prod.ext he.2.1 (Fin.ext he.2.2))
  have hb := Nat.card_le_card_of_injective f inj
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fin,Nat.card_eq_fintype_card,ZMod.card] at hb
  refine le_trans ?_ (Nat.mul_le_mul_left 2 hb)
  exact le_of_eq (by ring)
end OddLift

namespace LocalCount
open Finset

theorem extra (q : ℕ) [NeZero q] (two : IsUnit (2:ZMod q)) (B : ℕ) (n : ZMod q)
    (bound : ∀ a : ZMod q, B ≤ Nat.card {v : ZMod q × ZMod q × ZMod q //
      v.1^2 + v.2.1^2 + v.2.2^3 = a}) :
    q * B ≤ Nat.card {v : ZMod q × ZMod q × ZMod q × ZMod q //
       (2*v.1)^2 + v.2.1^2 + v.2.2.1^3 + v.2.2.2^3 = n} := by
  let F (a : ZMod q) := {v : ZMod q × ZMod q × ZMod q //
    v.1^2 + v.2.1^2 + v.2.2^3 = n - a^3}
  let S := {v : ZMod q × ZMod q × ZMod q × ZMod q //
       (2*v.1)^2 + v.2.1^2 + v.2.2.1^3 + v.2.2.2^3 = n}
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp two
  have back (a : ZMod q) : 2*(u*a)=a := by rw [← mul_assoc,hu,one_mul]
  let embed : (Σ a, F a) → S := fun ⟨x,⟨⟨a,b,c⟩,h⟩⟩ =>
    ⟨(u*a,b,c,x), by
      change (2*(u*a))^2+b^2+c^3+x^3=n
      change a^2+b^2+c^3=n-x^3 at h
      rw [back,h];ring⟩
  have inj : Function.Injective embed := by
    rintro ⟨x,⟨⟨a,b,c⟩,h⟩⟩ ⟨y,⟨⟨d,e,f⟩,g⟩⟩ eq
    have same : (u*a,b,c,x)=(u*d,e,f,y) := congrArg Subtype.val eq
    simp only [Prod.mk.injEq] at same
    rcases same with ⟨ha,rfl,rfl,rfl⟩
    have : a=d := (back a).symm.trans ((congrArg (2*·) ha).trans (back d))
    subst d
    rfl
  refine le_trans ?_ (Nat.card_le_card_of_injective embed inj)
  rw [Nat.card_sigma]
  calc
    _ = ∑ _a : ZMod q, B := by simp [ZMod.card]
    _ ≤ _ := sum_le_sum fun _ _ => bound _

theorem crt {a b : ℕ} [NeZero a] [NeZero b] (cop : a.Coprime b) (n : ZMod (a*b)) :
    let e := ZMod.chineseRemainder cop
    Nat.card {v : ZMod a × ZMod a × ZMod a × ZMod a //
      (2*v.1)^2 + v.2.1^2 + v.2.2.1^3 + v.2.2.2^3 = (e n).1} *
      Nat.card {v : ZMod b × ZMod b × ZMod b × ZMod b //
        (2*v.1)^2 + v.2.1^2 + v.2.2.1^3 + v.2.2.2^3 = (e n).2} ≤
      Nat.card {v : ZMod (a*b) × ZMod (a*b) × ZMod (a*b) × ZMod (a*b) //
        (2*v.1)^2 + v.2.1^2 + v.2.2.1^3 + v.2.2.2^3 = n} := by
  intro e
  let A := {v : ZMod a × ZMod a × ZMod a × ZMod a //
    (2*v.1)^2 + v.2.1^2 + v.2.2.1^3 + v.2.2.2^3 = (e n).1}
  let B := {v : ZMod b × ZMod b × ZMod b × ZMod b //
    (2*v.1)^2 + v.2.1^2 + v.2.2.1^3 + v.2.2.2^3 = (e n).2}
  let C := {v : ZMod (a*b) × ZMod (a*b) × ZMod (a*b) × ZMod (a*b) //
    (2*v.1)^2 + v.2.1^2 + v.2.2.1^3 + v.2.2.2^3 = n}
  let glue : A × B → C := fun ⟨⟨⟨x,y,z,t⟩,h⟩,⟨⟨x',y',z',t'⟩,h'⟩⟩ =>
    ⟨(e.symm (x,x'),e.symm (y,y'),e.symm (z,z'),e.symm (t,t')),by
      apply e.injective
      simp only [map_add,map_pow,map_mul,map_ofNat,RingEquiv.apply_symm_apply]
      exact Prod.ext h h'⟩
  have inj : Function.Injective glue := by
    rintro ⟨⟨⟨x,y,z,t⟩,h⟩,⟨⟨x',y',z',t'⟩,h'⟩⟩
      ⟨⟨⟨j,k,l,m⟩,g⟩,⟨⟨j',k',l',m'⟩,g'⟩⟩ eq
    have eq' := congrArg Subtype.val eq
    change (e.symm (x,x'),e.symm (y,y'),e.symm (z,z'),e.symm (t,t')) =
      (e.symm (j,j'),e.symm (k,k'),e.symm (l,l'),e.symm (m,m')) at eq'
    simp only [Prod.mk.injEq,e.symm.injective.eq_iff] at eq'
    clear eq
    rcases eq' with ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩
    rfl
  have h := Nat.card_le_card_of_injective glue inj
  rw [Nat.card_prod] at h
  exact h

theorem weighted (p k : ℕ) (hp : p.Prime) (n : ZMod (p^(k+1))) :
    (if p=2 then (1:ℝ)/2 else (1-1/(p:ℝ))*(1-2/(p:ℝ))) * ((p:ℝ)^(k+1))^3 ≤
    (Nat.card {v : ZMod (p^(k+1)) × ZMod (p^(k+1)) × ZMod (p^(k+1)) × ZMod (p^(k+1)) //
    (2*v.1)^2 + v.2.1^2 + v.2.2.1^3 + v.2.2.2^3 = n} : ℝ) := by
  let : Fact p.Prime := ⟨hp⟩
  have pn : (0:ℝ) < p := by exact_mod_cast hp.pos
  split_ifs with two
  · subst p
    have h := OddLift.two k n
    rw [one_div, inv_mul_le_iff₀ (by norm_num : (0:ℝ)<2)]
    exact_mod_cast h
  have ht : IsUnit (2 : ZMod (p^(k+1))) := by
    change IsUnit ((2:ℕ) : ZMod (p^(k+1)))
    rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp (Nat.succ_pos _),
        Nat.prime_dvd_prime_iff_eq hp Nat.prime_two]
    exact two
  have h := extra _ ht _ n (OddLift.lift p two (OddLocal.base p two) k)
  have he : (1-1/(p:ℝ))*(1-2/(p:ℝ)) * ((p:ℝ)^(k+1))^3 =
      ((p^(k+1)*(p^(2*k)*((p-1)*(p-2))) : ℕ):ℝ) := by
    push_cast [Nat.cast_sub hp.two_le,Nat.cast_sub hp.one_le]
    rw [mul_comm 2 k,pow_mul]
    field_simp
    ring
  rw [he]
  exact_mod_cast h

theorem weight_range {p : ℕ} (h : 2 ≤ p) :
    0 ≤ (if p=2 then (1:ℝ)/2 else (1-1/(p:ℝ))*(1-2/(p:ℝ))) ∧
    (if p=2 then (1:ℝ)/2 else (1-1/(p:ℝ))*(1-2/(p:ℝ))) ≤ 1 := by
  split_ifs
  · norm_num
  have hp : (2:ℝ) ≤ p := by exact_mod_cast h
  have h1 : 0 ≤ 1-1/(p:ℝ) := sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0 < (p:ℝ))).mpr (by linarith))
  have h2 : 0 ≤ 1-2/(p:ℝ) := sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0 < (p:ℝ))).mpr (by linarith))
  exact ⟨mul_nonneg h1 h2, (mul_le_of_le_one_left h2 (sub_le_self _ (by positivity))).trans
    (sub_le_self _ (by positivity))⟩

theorem cost {p : ℕ} (hp : 3 ≤ p) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ p) :
    x-3 ≤ x*(if p=2 then (1:ℝ)/2 else (1-1/(p:ℝ))*(1-2/(p:ℝ))) := by
  have hn : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  rw [if_neg (by omega : p ≠ 2)]
  calc
    _ ≤ x*(1-3/(p:ℝ)) := by field_simp; linarith
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hx
      field_simp
      linarith

theorem sieve (k : ℕ) (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime)
    (bound : ∀ p ∈ S, p ≤ 3 ∨ p ≤ 6*k+1) :
    1 ≤ 9 * (6*(k:ℝ)+1) * ∏ p ∈ S, (if p=2 then (1:ℝ)/2 else (1-1/(p:ℝ))*(1-2/(p:ℝ))) := by
  let w (p : ℕ) := (if p=2 then (1:ℝ)/2 else (1-1/(p:ℝ))*(1-2/(p:ℝ)))
  change 1 ≤ _ * ∏ p ∈ S, w p
  have mono (U : Finset ℕ) (hs : S ⊆ U) (hu : ∀ p ∈ U, 2 ≤ p) :
      ∏ p ∈ U, w p ≤ ∏ p ∈ S, w p :=
    prod_le_prod_of_subset_of_le_one hs (fun p h => (weight_range (hu p h)).1)
      (fun p h _ => (weight_range (hu p h)).2)
  induction k generalizing S with
  | zero =>
    have h := mono {2,3} (by
      intro p h
      have := (hp p h).two_le
      have hb := bound p h
      simp only [mem_insert,mem_singleton]; omega)
      (by intro p h; simp only [mem_insert,mem_singleton] at h;omega)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
    norm_num [w]
  | succ k ih =>
    let U := S.filter fun p => p ≤ 3 ∨ p ≤ 6*k+1
    let a := 6*k+5
    let b := 6*k+7
    have hu (p) (h : p ∈ U) := hp p (mem_filter.mp h).1
    have old := ih U hu (fun _ h => (mem_filter.mp h).2)
      (fun _ hs ht => prod_le_prod_of_subset_of_le_one hs (fun p h => (weight_range (ht p h)).1)
        (fun p h _ => (weight_range (ht p h)).2))
    have incl : S ⊆ insert b (insert a U) := by
      intro p h
      have hb := bound p h
      have odd := (hp p h).eq_two_or_odd
      have thr : 3 ∣ p → p=3 := fun t => ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp p h)).mp t).symm
      simp only [mem_insert, U, mem_filter, h, true_and, a, b]
      omega
    have h := mono _ incl (by
      intro p h
      simp only [mem_insert] at h
      rcases h with rfl|rfl|h
      · unfold b;omega
      · unfold a;omega
      exact (hu p h).two_le)
    rw [prod_insert (by simp only [mem_insert,U,mem_filter,a,b];omega),
      prod_insert (by simp only [U,mem_filter,a];omega)] at h
    have pa := cost (p := a) (by unfold a;omega) (6*k+4) (by positivity)
      (by unfold a;push_cast;linarith)
    have pb := cost (p := b) (by unfold b;omega) (6*k+7) (by positivity)
      (by unfold b;push_cast;linarith)
    have ha : 0 ≤ w a := (weight_range (by unfold a;omega : 2 ≤ a)).1
    have ht : 0 ≤ ∏ p ∈ U, w p := prod_nonneg fun p h => (weight_range (hu p h).two_le).1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
    change _ ≤ (6*(k:ℝ)+4)*w a at pa
    change _ ≤ (6*(k:ℝ)+7)*w b at pb
    push_cast
    calc
      _ ≤ 9 * (6*(k:ℝ)+1) * ∏ p ∈ U, w p := old
      _ ≤ 9 * ((6*(k:ℝ)+4)*w a) * ∏ p ∈ U, w p :=
        mul_le_mul_of_nonneg_right (by linarith) ht
      _ = 9 * (6*(k:ℝ)+4) * (w a * ∏ p ∈ U, w p) := by ring
      _ ≤ 9 * ((6*(k:ℝ)+7)*w b) * (w a * ∏ p ∈ U, w p) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg ha ht)
      _ = _ := by ring

theorem assemble (q : ℕ) (hq : 0 < q) (n : ZMod q) :
    (∏ p ∈ q.primeFactors, (if p=2 then (1:ℝ)/2 else (1-1/(p:ℝ))*(1-2/(p:ℝ)))) * (q:ℝ)^3 ≤ Nat.card {v : ZMod q × ZMod q × ZMod q × ZMod q //
      (2*v.1)^2 + v.2.1^2 + v.2.2.1^3 + v.2.2.2^3 = n} := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    have ex : Nonempty {v : ZMod 1 × ZMod 1 × ZMod 1 × ZMod 1 //
      (2*v.1)^2 + v.2.1^2 + v.2.2.1^3 + v.2.2.2^3 = n} := ⟨⟨0, Subsingleton.elim _ _⟩⟩
    rw [Nat.card_unique]
    simp
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hp,prod_singleton,Nat.cast_pow]
      exact weighted p k hp n
  | coprime a b ha hb cop iha ihb =>
    let : NeZero a := ⟨by omega⟩
    let : NeZero b := ⟨by omega⟩
    let e := ZMod.chineseRemainder cop
    have pos : 0 ≤ (∏ p ∈ b.primeFactors, (if p=2 then (1:ℝ)/2 else (1-1/(p:ℝ))*(1-2/(p:ℝ)))) * (b:ℝ)^3 :=
      mul_nonneg (prod_nonneg fun p h => (weight_range (Nat.prime_of_mem_primeFactors h).two_le).1) (by positivity)
    have h := mul_le_mul (iha (by omega) (e n).1) (ihb (by omega) (e n).2) pos (by positivity)
    rw [Nat.primeFactors_mul (by omega) (by omega),prod_union cop.disjoint_primeFactors,
      Nat.cast_mul,mul_pow,mul_mul_mul_comm]
    exact h.trans (by exact_mod_cast (show Nat.card {v : ZMod a × ZMod a × ZMod a × ZMod a //
      (2*v.1)^2 + v.2.1^2 + v.2.2.1^3 + v.2.2.2^3 = (e n).1} * Nat.card {v : ZMod b × ZMod b × ZMod b × ZMod b //
      (2*v.1)^2 + v.2.1^2 + v.2.2.1^3 + v.2.2.2^3 = (e n).2} ≤
      Nat.card {v : ZMod (a*b) × ZMod (a*b) × ZMod (a*b) × ZMod (a*b) //
      (2*v.1)^2 + v.2.1^2 + v.2.2.1^3 + v.2.2.2^3 = n} from crt cop n))

/-- Quantitative lower bound for any modulus with all prime factors at most T. -/
theorem uniform (q : ℕ) (hq : 0 < q) (T : ℕ) (hs : ∀ p ∈ q.primeFactors, p ≤ T) (n : ZMod q) :
    q^3 ≤ 9 * (T+5) * Nat.card {v : ZMod q × ZMod q × ZMod q × ZMod q //
      (2*v.1)^2 + v.2.1^2 + v.2.2.1^3 + v.2.2.2^3 = n} := by
  let k := (T+4)/6
  have hk : T ≤ 6*k+1 := by unfold k;omega
  have hb : 6*k+1 ≤ T+5 := by unfold k;omega
  have ht := sieve k q.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (fun p hp => Or.inr ((hs p hp).trans hk))
  have h := assemble q hq n
  let B := Nat.card {v : ZMod q × ZMod q × ZMod q × ZMod q //
      (2*v.1)^2 + v.2.1^2 + v.2.2.1^3 + v.2.2.2^3 = n}
  have hh : (q:ℝ)^3 ≤ 9 * (6*(k:ℝ)+1) * (B:ℝ) := by
    have hh := mul_le_mul_of_nonneg_right ht (show 0 ≤ (q:ℝ)^3 by positivity)
    rw [one_mul,mul_assoc (9 * _)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left h (by positivity))
  have hh' : q^3 ≤ 9*(6*k+1)*B := by exact_mod_cast hh
  exact hh'.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 hb))

theorem lcm (T : ℕ) (n : ZMod (Icc 1 T |>.lcm id)) :
    let q := (Icc 1 T).lcm id
    q^3 ≤ 9 * (T+5) * Nat.card {v : ZMod q × ZMod q × ZMod q × ZMod q //
      (2*v.1)^2 + v.2.1^2 + v.2.2.1^3 + v.2.2.2^3 = n} := by
  refine uniform (Nat.lcmUpto T) (Nat.lcmUpto_pos T) T ?_ n
  rw [Nat.primeFactors_lcmUpto]
  exact fun _ h => Nat.le_of_mem_primesLE h
end LocalCount
end Density

open Finset

/-- Additive orthogonality for a finite set of inputs and any nonzero modulus. -/
theorem character_filter {q : ℕ} [NeZero q] {α : Type*} (s : Finset α)
    (f : α → ZMod q) (n : ZMod q) :
    (q:ℂ) * ((s.filter (fun x => f x = n)).card : ℂ) =
    ∑ a : ZMod q, ZMod.stdAddChar (-(a*n)) * ∑ x ∈ s, ZMod.stdAddChar (a*f x) := by
  have move (a : ZMod q) (x : α) : -(a*n) + a*f x = a*(f x-n) := by ring
  simp_rw [mul_sum, ← AddChar.map_add_eq_mul, move]
  rw [sum_comm]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), sub_eq_zero, ZMod.card]
  simp only [apply_ite Nat.cast, Nat.cast_zero]
  rw [← sum_filter]
  simp [mul_comm]

/-- The box may consist of integers reduced modulo q or residue classes themselves. -/
theorem box {q : ℕ} [NeZero q] {α β : Type*} (S : Finset α) (T : Finset β)
    (g : α → ZMod q) (h : β → ZMod q) (n : ZMod q) :
    let f := fun v : α × α × β × β =>
      (2*g v.1)^2+(g v.2.1)^2+(h v.2.2.1)^3+(h v.2.2.2)^3
    (q:ℂ) * (((S ×ˢ S ×ˢ T ×ˢ T).filter (fun v => f v = n)).card : ℂ) =
    ∑ a : ZMod q, ZMod.stdAddChar (-(a*n)) *
      (∑ x ∈ S, ZMod.stdAddChar (a*(2*g x)^2)) *
      (∑ x ∈ S, ZMod.stdAddChar (a*(g x)^2)) *
      (∑ z ∈ T, ZMod.stdAddChar (a*(h z)^3))^2 := by
  intro f
  rw [character_filter]
  refine sum_congr rfl fun a _ => ?_
  simp only [f, sum_product, mul_add, AddChar.map_add_eq_mul, ← mul_sum, ← sum_mul]
  ring

/-- A lower estimate for the major arcs, scaled by the local density. -/
def H1 : Prop :=
  ∀ n : ℕ, 134217728 ≤ n →
    let T := Nat.nthRoot 6 n + 1
    let M := 8 * T^6
    let : NeZero M := ⟨by unfold M T; positivity⟩
    let D := (Icc 1 T).lcm id
    let L : ℝ := (T:ℝ)^10 * (Nat.card {v : ZMod D × ZMod D × ZMod D × ZMod D //
      (2*v.1)^2 + v.2.1^2 + v.2.2.1^3 + v.2.2.2^3 = (n : ZMod D)} : ℝ) / (D:ℝ)^3
    let arc := (univ : Finset (ZMod M)).filter (fun a =>
      ∃ d ∈ Icc 1 T, min (a.val*d%M) (M-a.val*d%M) ≤ 8*T)
    let φ := ZMod.stdAddChar (N := M)
    let W (a : ZMod M) := (φ (-(a*(n:ZMod M))) *
      (∑ x ∈ range (T^3), φ (a*(2*(x:ZMod M))^2)) *
      (∑ x ∈ range (T^3), φ (a*(x:ZMod M)^2)) *
      (∑ z ∈ range (T^2), φ (a*(z:ZMod M)^3))^2).re
    L ≤ 2 * ∑ a ∈ arc, W a

/-- A one-sided comparison of minor and major projections. -/
def H2 : Prop :=
  ∀ n : ℕ, 134217728 ≤ n →
    let T := Nat.nthRoot 6 n + 1
    let M := 8 * T^6
    let : NeZero M := ⟨by unfold M T; positivity⟩
    let arc := (univ : Finset (ZMod M)).filter (fun a =>
      ∃ d ∈ Icc 1 T, min (a.val*d%M) (M-a.val*d%M) ≤ 8*T)
    let φ := ZMod.stdAddChar (N := M)
    let W (a : ZMod M) := (φ (-(a*(n:ZMod M))) *
      (∑ x ∈ range (T^3), φ (a*(2*(x:ZMod M))^2)) *
      (∑ x ∈ range (T^3), φ (a*(x:ZMod M)^2)) *
      (∑ z ∈ range (T^2), φ (a*(z:ZMod M)^3))^2).re
    (-(3 * ∑ a ∈ arc, W a)) ≤ 4 * ∑ a ∈ univ \ arc, W a

theorem transfer (h₁ : H1) (h₂ : H2) {n : ℕ} (hn : 134217728 ≤ n) :
    let T := Nat.nthRoot 6 n+1
    T^3 ≤ 768 * (((range (T^3) ×ˢ range (T^3) ×ˢ range (T^2) ×ˢ range (T^2)).filter
      (fun v => (2*v.1)^2+v.2.1^2+v.2.2.1^3+v.2.2.2^3=n)).card) := by
  let T := Nat.nthRoot 6 n + 1
  let M := 8 * T^6
  let : NeZero M := ⟨by unfold M T; positivity⟩
  let D := (Icc 1 T).lcm id
  let L : ℝ := (T:ℝ)^10 * (Nat.card {v : ZMod D × ZMod D × ZMod D × ZMod D //
      (2*v.1)^2 + v.2.1^2 + v.2.2.1^3 + v.2.2.2^3 = (n : ZMod D)} : ℝ) / (D:ℝ)^3
  let arc := (univ : Finset (ZMod M)).filter (fun a =>
      ∃ d ∈ Icc 1 T, min (a.val*d%M) (M-a.val*d%M) ≤ 8*T)
  let φ := ZMod.stdAddChar (N := M)
  let W (a : ZMod M) := (φ (-(a*(n:ZMod M))) *
      (∑ x ∈ range (T^3), φ (a*(2*(x:ZMod M))^2)) *
      (∑ x ∈ range (T^3), φ (a*(x:ZMod M)^2)) *
      (∑ z ∈ range (T^2), φ (a*(z:ZMod M)^3))^2).re

  let B := range (T^3) ×ˢ range (T^3) ×ˢ range (T^2) ×ˢ range (T^2)
  let f (v : ℕ × ℕ × ℕ × ℕ) := (2*v.1)^2+v.2.1^2+v.2.2.1^3+v.2.2.2^3
  let R := (B.filter (fun v => f v = n)).card
  change T^3 ≤ 768 * R
  have ht : 17 ≤ T := Nat.succ_le_succ ((Nat.le_nthRoot_iff (by decide : 6 ≠ 0)).mpr (by norm_num;omega))
  have ht' : (17:ℝ) ≤ T := by exact_mod_cast ht
  have tp : 0 < (T:ℝ) := by linarith
  have hd : 0 < D := Nat.lcmUpto_pos T
  have lower : (T:ℝ)^10 ≤ 9 * ((T:ℝ)+5) * L := by
    have hu := Density.LocalCount.lcm T (n:ZMod D)
    unfold L
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hu) (by positivity)
  have he : (M:ℝ)*R = ∑ a, W a := by
    have e := box (q := M) (range (T^3)) (range (T^2))
      (fun x => (x:ZMod M)) (fun z => (z:ZMod M)) (n:ZMod M)
    let g (v : ℕ × ℕ × ℕ × ℕ) : ZMod M :=
      (2*(v.1:ZMod M))^2+(v.2.1:ZMod M)^2+(v.2.2.1:ZMod M)^3+(v.2.2.2:ZMod M)^3
    have same : B.filter (fun v => g v = (n:ZMod M)) = B.filter (fun v => f v = n) := by
      refine filter_congr fun v hv => ?_
      have cast : g v = (f v:ZMod M) := by simp [g,f]
      have hN : n < M := by
        have h : n < T^6 := (Nat.nthRoot_lt_iff (by decide : 6 ≠ 0)).mp (by unfold T;omega)
        unfold M
        omega
      have hf : f v < M := by
        simp only [B,mem_product,mem_range] at hv
        obtain ⟨u,w,x,y⟩ := hv
        have a := Nat.pow_lt_pow_left u (by decide : 2 ≠ 0)
        have b := Nat.pow_lt_pow_left w (by decide : 2 ≠ 0)
        have c := Nat.pow_lt_pow_left x (by decide : 3 ≠ 0)
        have d := Nat.pow_lt_pow_left y (by decide : 3 ≠ 0)
        rw [← pow_mul,show 3*2=(6:ℕ) by decide] at a b
        rw [← pow_mul,show 2*3=(6:ℕ) by decide] at c d
        unfold f M
        rw [mul_pow,show 2^2=(4:ℕ) by decide]
        omega
      rw [cast, ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt hN]
    have complex : (M:ℂ)*(R:ℂ) = ∑ a : ZMod M, φ (-(a*(n:ZMod M))) *
        (∑ x ∈ range (T^3), φ (a*(2*(x:ZMod M))^2)) *
        (∑ x ∈ range (T^3), φ (a*(x:ZMod M)^2)) *
        (∑ z ∈ range (T^2), φ (a*(z:ZMod M)^3))^2 := by
      unfold R
      rw [←same]
      exact e
    simpa only [W,Complex.re_sum,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
      zero_mul,sub_zero] using congrArg Complex.re complex
  have total : L ≤ 8*((M:ℝ)*R) := by
    have a : L ≤ 2 * ∑ a ∈ arc, W a := h₁ n hn
    have b : -(3 * ∑ a ∈ arc, W a) ≤ 4 * ∑ a ∈ univ \ arc, W a := h₂ n hn
    rw [he,← sum_sdiff (subset_univ arc)]
    linarith
  have big := lower.trans (mul_le_mul_of_nonneg_left total (by positivity))
  have claim : (T:ℝ)^3 ≤ 768 * (R:ℝ) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (T:ℝ)^7 by positivity)
    have h := mul_le_mul_of_nonneg_right (show 9*((T:ℝ)+5) ≤ 12*(T:ℝ) by linarith)
      (show 0 ≤ 8*((M:ℝ)*R) by positivity)
    have hh := big.trans h
    unfold M at hh
    push_cast at hh
    linarith only [hh]
  exact_mod_cast claim

theorem many (h₁ : H1) (h₂ : H2) {n : ℕ} (hn : 134217728 ≤ n) :
    (Nat.nthRoot 6 n + 1)^3 ≤ 3072 * a n := by
  have hc := (transfer h₁ h₂ hn).trans
    (Nat.mul_le_mul_left 768 (Sorting74.sorted n (Nat.nthRoot 6 n + 1)))
  rwa [← mul_assoc, show (768:ℕ)*4=3072 by decide] at hc

theorem two_or_more (h₁ : H1) (h₂ : H2) {n : ℕ} (hn : 128 ≤ n)
    (e : n ≠ 203) (f : n ≠ 219) : 1 < a n := by
  by_cases h : n < 134217728
  · exact Cover74.finite hn h e f
  have hb : 16 ≤ Nat.nthRoot 6 n :=
    (Nat.le_nthRoot_iff (by decide : 6 ≠ 0)).mpr (by norm_num;omega)
  have hc := (Nat.pow_le_pow_left (Nat.succ_le_succ hb) 3).trans (many h₁ h₂ (le_of_not_gt h))
  norm_num at hc
  omega

theorem main : H1 → H2 → OMA.R_oeis_a271381_R1.H2 := by
  intro h₁ h₂ n hn ha
  by_contra! h
  exact (two_or_more h₁ h₂ hn h.1 h.2).ne ha.symm

end OMA.R_oeis_a271381_R1_H2_R2
