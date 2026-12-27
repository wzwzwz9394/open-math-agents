import OMAReductions.R_oeis_a261176_R2_H2_R1

-- Step oeis-a261176.R2.H2.R1.H1
-- Credit: @maymeridian
-- Source: https://oeis.org/A261176

/-
For the order-five part of the moment reduction by @connoranderson,
the separate lower bounds sum to 3146. We need a further 12 units.

A class of k cells has moment k times its sum of squared distances
to its centroid. Rounding each centroid coordinate to the nearest half
cell increases this sum by at most k/8. With distances measured on
the doubled grid this gives 2kD ≤ 8M + k². The list checks below prove
that every class within its budget occurs in the corresponding table.
The last check rules out compatible choices across five such tables.
-/

open Finset

namespace DelacorteFive

private abbrev Cell := Fin 5 × Fin 5
private abbrev Grid := Finset Cell
private abbrev Row := ℕ × ℕ

private def x (p : Cell) := p.1.val
private def y (p : Cell) := p.2.val
private def normSq (p : Cell) := x p ^ 2 + y p ^ 2
private def pos (p : Cell) := 5 * (5 * x p + y p)
private def bit (p : Cell) := 2 ^ pos p
private def mask (s : Grid) : ℕ := ∑ p ∈ s, bit p
private def gap (k b w i j r : ℕ) : ℕ := w * (k * r - i^2 - j^2 - b)
private def dist (a c : ℕ) (p : Cell) : ℕ :=
  (2 * x p - a + (a - 2 * x p))^2 + (2 * y p - c + (c - 2 * y p))^2

private def cells : List Cell :=
  [(0,0), (0,1), (0,2), (0,3), (0,4),
   (1,0), (1,1), (1,2), (1,3), (1,4),
   (2,0), (2,1), (2,2), (2,3), (2,4),
   (3,0), (3,1), (3,2), (3,3), (3,4),
   (4,0), (4,1), (4,2), (4,3), (4,4)]

private def testRow (k b w : ℕ) (rows : List Row) (i j r m : ℕ) : Bool :=
  let v := gap k b w i j r
  decide (12 ≤ v) || rows.any (fun z => z.1 == m && z.2 == v)

/-- Charge each omitted cell for its deficit below t, and each selected cell
for its excess above t. The remaining allowance is nonnegative on every
branch that can contain the desired set. -/
private def scan (k b w t : ℕ) (rows : List Row) (a c : ℕ) :
    List Cell → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], n, _, i, j, r, m => if n = 0 then testRow k b w rows i j r m else true
  | p :: ps, n, e, i, j, r, m =>
    let q := dist a c p
    (if t - q ≤ e then scan k b w t rows a c ps n (e - (t - q)) i j r m else true) &&
    (if q - t ≤ e ∧ 0 < n then
      scan k b w t rows a c ps (n-1) (e - (q - t)) (i + x p) (j + y p)
        (r + normSq p) (m + bit p)
     else true)

private def refund (a c t : ℕ) (ps : List Cell) : ℕ :=
  (ps.map fun p => t - dist a c p).sum

private def check (k b w t cap : ℕ) (rows : List Row) : Bool :=
  (List.range 9).all fun a => (List.range 9).all fun c =>
    let e := cap + refund a c t cells
    if k * t ≤ e then scan k b w t rows a c cells k (e - k * t) 0 0 0 0
    else true

private lemma fund (a c t : ℕ) (ps : List Cell) (hn : ps.Nodup) (s : Grid)
    (hs : ∀ p ∈ s, p ∈ ps) :
    s.card * t ≤ (∑ p ∈ s, dist a c p) + refund a c t ps := by
  have hf : refund a c t ps = ∑ p ∈ ps.toFinset, (t - dist a c p) := by
    exact (List.sum_toFinset _ hn).symm
  rw [hf]
  calc
    s.card * t = ∑ _p ∈ s, t := by simp
    _ ≤ ∑ p ∈ s, (dist a c p + (t - dist a c p)) := sum_le_sum fun p _ => by omega
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact Nat.add_le_add_left (sum_le_sum_of_subset_of_nonneg
        (show s ⊆ ps.toFinset from fun p hp => List.mem_toFinset.mpr (hs p hp))
        (fun _ _ _ => Nat.zero_le _)) _

private lemma complete (k b w t : ℕ) (rows : List Row) (a c : ℕ)
    (ps : List Cell) (hn : ps.Nodup) (s : Grid) (hs : ∀ p ∈ s, p ∈ ps)
    (e i j r m : ℕ)
    (hb : (∑ p ∈ s, dist a c p) + refund a c t ps ≤ e + s.card * t)
    (hc : scan k b w t rows a c ps s.card e i j r m = true) :
    testRow k b w rows (i + ∑ p ∈ s, x p) (j + ∑ p ∈ s, y p)
      (r + ∑ p ∈ s, normSq p) (m + mask s) = true := by
  induction ps generalizing s e i j r m with
  | nil =>
    have h : s = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => by simpa using hs p hp
    subst s
    simpa [scan, mask] using hc
  | cons p ps ih =>
    obtain ⟨_, hnd⟩ := List.nodup_cons.mp hn
    have hf : refund a c t (p :: ps) = t - dist a c p + refund a c t ps := by
      simp [refund]
    rw [hf] at hb
    rw [scan, Bool.and_eq_true] at hc
    by_cases hp : p ∈ s
    · let u := s.erase p
      have hu : ∀ z ∈ u, z ∈ ps := by
        intro z hz
        obtain ⟨hne, hmem⟩ := mem_erase.mp hz
        exact (List.mem_cons.mp (hs z hmem)).resolve_left hne
      have hpc : p ∉ u := notMem_erase _ _
      have eq : s = insert p u := (insert_erase hp).symm
      have ha := fund a c t ps hnd u hu
      have hk : s.card = u.card + 1 := (card_erase_add_one hp).symm
      rw [hk, Nat.succ_mul, eq, sum_insert hpc] at hb
      have he : dist a c p - t ≤ e := by omega
      have hnext := hc.2
      rw [if_pos ⟨he, card_pos.mpr ⟨p,hp⟩⟩, hk, Nat.add_sub_cancel] at hnext
      have h := ih hnd u hu (e - (dist a c p - t)) (i + x p) (j + y p)
        (r + normSq p) (m + bit p) (by omega) hnext
      rw [eq]
      simpa only [mask, sum_insert hpc, Nat.add_assoc] using h
    · have hu : ∀ z ∈ s, z ∈ ps := by
        intro z hz
        exact (List.mem_cons.mp (hs z hz)).resolve_left (by rintro rfl; contradiction)
      have ha := fund a c t ps hnd s hu
      have he : t - dist a c p ≤ e := by omega
      have hnext := hc.1
      rw [if_pos he] at hnext
      exact ih hnd s hu (e - (t - dist a c p)) i j r m (by omega) hnext

/- The mask has one slot of five bits per cell. A set has at most 25
members, so its remainder modulo 31 counts the occupied slots. -/

private theorem pos_inj : Function.Injective pos := by
  intro p q h
  unfold pos x y at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private theorem maskBit (s : Grid) (n : ℕ) :
    (mask s).testBit n = true ↔ n ∈ s.image pos := by
  let v := s.image pos
  have eq : mask s = ((v.sort (· ≤ ·)).map (fun i => 2^i)).sum := by
    calc
      mask s = ∑ i ∈ v, 2 ^ i := (Finset.sum_image pos_inj.injOn).symm
      _ = _ := by
        rw [← List.sum_toFinset _ (Finset.sortedLT_sort v).nodup]
        simp
  rw [eq, ← Nat.mem_bitIndices, Nat.bitIndices_sum_map_two_pow (Finset.sortedLT_sort v)]
  exact Finset.mem_sort _

private theorem mask_inter (s t : Grid) :
    mask (s ∩ t) = (mask s &&& mask t) := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.testBit_and, Bool.eq_iff_iff, Bool.and_eq_true, maskBit, maskBit, maskBit]
  simp only [mem_image, mem_inter]
  constructor
  · rintro ⟨p, ⟨hp, hq⟩, h⟩
    exact ⟨⟨p, hp, h⟩, ⟨p, hq, h⟩⟩
  · rintro ⟨⟨p, hp, rfl⟩, ⟨q, hq, eq⟩⟩
    obtain rfl := pos_inj eq
    exact ⟨_, ⟨hp, hq⟩, rfl⟩

private theorem mask_card (s : Grid) : mask s % 31 = s.card := by
  have b : ∀ p, bit p % 31 = 1 := by
    intro p
    unfold bit pos
    rw [pow_mul]
    have h := Nat.ModEq.pow (5 * x p + y p) (show 2^5 ≡ 1 [MOD 31] by decide)
    simpa [Nat.ModEq] using h
  have hk : s.card < 31 := lt_of_le_of_lt (card_le_univ _) (by decide)
  rw [mask, Finset.sum_nat_mod]
  simp [b, Nat.mod_eq_of_lt hk]

private def moment (s : Grid) : ℤ :=
  (s.card : ℤ) * (∑ p ∈ s, ((x p : ℤ)^2 + (y p : ℤ)^2)) -
    (∑ p ∈ s, (x p : ℤ))^2 - (∑ p ∈ s, (y p : ℤ))^2

/-- Round twice the centroid in one coordinate to a grid point. -/
private lemma center_bound (k s : ℕ) (hk : 0 < k) (hs : s ≤ 4*k) :
    ∃ c : ℕ, c ≤ 8 ∧ 4 * (2*(s:ℤ)-(k:ℤ)*c)^2 ≤ (k:ℤ)^2 := by
  let c := (4*s+k)/(2*k)
  have h : 0 < 2*k := by omega
  have hc : c < 9 := (Nat.div_lt_iff_lt_mul h).mpr (by omega)
  have hr := Nat.mod_lt (4*s+k) h
  have hd : (4*s+k)%(2*k) + 2*k*c = 4*s+k := Nat.mod_add_div _ _
  have h₁ : 4*s+k < 2*k*c+2*k := by omega
  have h₂ : 2*k*c ≤ 4*s+k := by omega
  refine ⟨c, by omega, ?_⟩
  zify at h₁ h₂
  have hu : 0 ≤ (k:ℤ) - 2*(2*(s:ℤ)-(k:ℤ)*c) := by linarith
  have hl : 0 ≤ (k:ℤ) + 2*(2*(s:ℤ)-(k:ℤ)*c) := by linarith
  nlinarith only [mul_nonneg hu hl]

private lemma coord_le (s : Grid) (f : Cell → ℕ) (h : ∀ p, f p ≤ 4) :
    (∑ p ∈ s, f p) ≤ 4 * s.card := by
  calc
    _ ≤ ∑ _p ∈ s, 4 := sum_le_sum fun p _ => h p
    _ = _ := by simp [Nat.mul_comm]

private lemma dist_sum (s : Grid) (a c : ℕ) :
    (s.card : ℤ) * (↑(∑ p ∈ s, dist a c p) : ℤ) = 4 * moment s +
      (2 * (↑(∑ p ∈ s, x p) : ℤ) - s.card * (a:ℤ))^2 +
      (2 * (↑(∑ p ∈ s, y p) : ℤ) - s.card * (c:ℤ))^2 := by
  have ab (n m : ℕ) : (↑(2*n - m + (m - 2*n)) : ℤ) = |2*(n:ℤ)-m| := by
    rw [abs_eq_max_neg]
    omega
  have hp (p : Cell) : (dist a c p : ℤ) =
      4 * ((x p:ℤ)^2+(y p:ℤ)^2) - (4 * (a:ℤ)) * x p - (4 * (c:ℤ)) * y p +
        ((a:ℤ)^2 + (c:ℤ)^2) := by
    unfold dist
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, ab, ab, sq_abs, sq_abs]
    ring
  simp only [Nat.cast_sum, hp, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
    nsmul_eq_mul, moment]
  ring

private lemma centered (s : Grid) (hs : 0 < s.card) :
    ∃ a c : ℕ, a ≤ 8 ∧ c ≤ 8 ∧
      2 * (s.card:ℤ) * (↑(∑ p ∈ s, dist a c p) : ℤ) ≤ 8 * moment s + (s.card:ℤ)^2 := by
  obtain ⟨a, ha, hx⟩ := center_bound _ _ hs (coord_le s x (by decide))
  obtain ⟨c, hc, hy⟩ := center_bound _ _ hs (coord_le s y (by decide))
  exact ⟨a, c, ha, hc, by linarith only [dist_sum s a c, hx, hy]⟩

private lemma contains {k b w t cap : ℕ} {rows : List Row}
    (ok : check k b w t cap rows = true) (s : Grid) (hk : s.card = k)
    (hkpos : 0 < k) (hw : 0 < w)
    (hb : 0 ≤ (w:ℤ) * (moment s - b) ∧ (w:ℤ) * (moment s - b) < 12)
    (cut : ∀ z : ℤ, 0 ≤ (w:ℤ)*(z-b) → (w:ℤ)*(z-b) < 12 →
      8*z + (k:ℤ)^2 < 2*(k:ℤ)*(cap+1)) :
    (mask s, ((w:ℤ) * (moment s - b)).toNat) ∈ rows := by
  obtain ⟨a, c, ha, hc, h⟩ := centered s (by omega)
  rw [hk] at h
  have he : (∑ p ∈ s, dist a c p) ≤ cap := by
    have hl := lt_of_mul_lt_mul_left (h.trans_lt (cut _ hb.1 hb.2)) (by positivity)
    omega
  have hnd : cells.Nodup := by decide
  have hall : ∀ p : Cell, p ∈ cells := by decide
  have hs : ∀ p ∈ s, p ∈ cells := fun p _ => hall p
  have hfund := fund a c t cells hnd s hs
  rw [hk] at hfund
  have pass := List.all_eq_true.mp (List.all_eq_true.mp ok a
    (List.mem_range.mpr (by omega))) c (List.mem_range.mpr (by omega))
  dsimp only at pass
  rw [if_pos (show k * t ≤ cap + refund a c t cells by omega)] at pass
  have hit := complete k b w t rows a c cells hnd s hs (cap + refund a c t cells - k*t)
    0 0 0 0 (by rw [hk]; omega) (by rw [hk]; exact pass)
  simp only [Nat.zero_add, testRow] at hit
  have hm : moment s =
      (↑(k * ∑ p ∈ s, normSq p) : ℤ) -
        ↑((∑ p ∈ s, x p)^2) - ↑((∑ p ∈ s, y p)^2) := by
    simp only [moment, normSq, hk, Nat.cast_mul, Nat.cast_sum, Nat.cast_add, Nat.cast_pow]
  have hg : gap k b w (∑ p ∈ s, x p) (∑ p ∈ s, y p) (∑ p ∈ s, normSq p) =
      ((w:ℤ)*(moment s-b)).toNat := by
    have hb' : 0 ≤ moment s - b :=
      nonneg_of_mul_nonneg_right hb.1 (by positivity)
    apply Int.ofNat_inj.mp
    rw [gap, Nat.cast_mul, Int.toNat_of_nonneg hb.1]
    congr 1
    omega
  rw [hg] at hit
  have hlt : ¬ 12 ≤ ((w:ℤ)*(moment s-b)).toNat := by omega
  simp only [decide_eq_false hlt, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at hit
  obtain ⟨⟨m, v⟩, hm', hp, hq⟩ := hit
  change m = _ at hp
  change v = _ at hq
  rwa [← hp, ← hq]

private def overlap (p q : Row) : ℕ := (p.1 &&& q.1) % 31
private def triple (p q u : Row) : ℕ := ((p.1 &&& q.1) &&& u.1) % 31

/-- Use pairwise intersections and the two empty triple intersections.
The order 2, 3, 5, 7, 4 leaves 36, 280, 96, 16 and 0 possible tuples. -/
private def excludes (s₂ s₃ s₅ s₇ s₄ : List Row) : Bool :=
  s₂.all fun p => s₃.all fun q =>
    if p.2 + q.2 < 12 ∧ overlap p q = 4 then
      s₅.all fun u =>
        if p.2 + q.2 + u.2 < 12 ∧ overlap p u = 2 ∧ overlap q u = 1 ∧ triple p q u = 0 then
          s₇.all fun v =>
            if p.2 + q.2 + u.2 + v.2 < 12 ∧ overlap p v = 1 ∧ overlap q v = 1 ∧
                overlap u v = 0 ∧ triple p q v = 0 then
              s₄.all fun z =>
                decide (12 ≤ p.2 + q.2 + u.2 + v.2 + z.2 ∨ overlap p z ≠ 6 ∨
                  overlap u z ≠ 1)
            else true
        else true
    else true

private theorem excludes_ok {s₂ s₃ s₅ s₇ s₄ : List Row} (h : excludes s₂ s₃ s₅ s₇ s₄ = true)
    {p q u v z : Row} (hp : p ∈ s₂) (hq : q ∈ s₃) (hu : u ∈ s₅)
    (hv : v ∈ s₇) (hz : z ∈ s₄)
    (hpq : overlap p q = 4) (hpu : overlap p u = 2) (hqu : overlap q u = 1)
    (hpqu : triple p q u = 0) (hpv : overlap p v = 1) (hqv : overlap q v = 1)
    (huv : overlap u v = 0) (hpqv : triple p q v = 0)
    (hpz : overlap p z = 6) (huz : overlap u z = 1) :
    12 ≤ p.2 + q.2 + u.2 + v.2 + z.2 := by
  by_contra! lt
  have h₁ := List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq
  rw [if_pos ⟨by omega, hpq⟩] at h₁
  have h₂ := List.all_eq_true.mp h₁ u hu
  rw [if_pos ⟨by omega, hpu, hqu, hpqu⟩] at h₂
  have h₃ := List.all_eq_true.mp h₂ v hv
  rw [if_pos ⟨by omega, hpv, hqv, huv, hpqv⟩] at h₃
  have h₄ := of_decide_eq_true (List.all_eq_true.mp h₃ z hz)
  exact h₄.elim (not_le.mpr lt) (fun f => f.elim (· hpz) (· huz))

private def domain : Finset ℕ := Icc 2 12

private def low (d : ℕ) : ℤ :=
  ([0,0,1,4,8,20,33,52,78,108,0,0,264,0,0,0,0,0,925] : List ℤ).getD (25 / d) 0

private def excess (P : ℕ → Grid) (d : ℕ) : ℤ :=
  (d.totient : ℤ) * (moment (P d) - low d)

private def entry (P : ℕ → Grid) (d : ℕ) : Row :=
  (mask (P d), (excess P d).toNat)

private def common (P : ℕ → Grid) (S : Finset ℕ) : Grid :=
  univ.filter fun p => ∀ d ∈ S, p ∈ P d

private def counts (P : ℕ → Grid) : Prop :=
  ∀ S ⊆ domain, (common P S).card = 25 / S.lcm id

private def small (P : ℕ → Grid) : Prop :=
  ∀ d ∈ domain, 0 ≤ excess P d ∧ excess P d < 12

private lemma locate {P : ℕ → Grid} (h : counts P) (hs : small P)
    (d : ℕ) {k b w t cap : ℕ} {rows : List Row}
    (ok : check k b w t cap rows = true)
    (cfg : d ∈ domain ∧ 25 / d = k ∧ low d = (b : ℤ) ∧ d.totient = w ∧ 0 < k ∧ 0 < w)
    (cut : ∀ z : ℤ, 0 ≤ (w:ℤ)*(z-b) → (w:ℤ)*(z-b) < 12 →
      8*z + (k:ℤ)^2 < 2*(k:ℤ)*(cap+1)) :
    entry P d ∈ rows := by
  obtain ⟨hd, hk, hb, hw, hk', hw'⟩ := cfg
  have hc : (P d).card = k := by
    have h' := h {d} (singleton_subset_iff.mpr hd)
    have eq : common P {d} = P d := by
      ext; simp [common]
    rw [eq] at h'
    simpa [hk] using h'
  have hlo := hs d hd
  unfold entry excess
  unfold excess at hlo
  rw [hw, hb] at hlo ⊢
  exact contains ok _ hc hk' hw' hlo cut

private lemma pairs {P : ℕ → Grid} (h : counts P) (d e n : ℕ)
    (cfg : ({d,e} : Finset ℕ) ⊆ domain ∧ 25 / ({d,e} : Finset ℕ).lcm id = n) :
    overlap (entry P d) (entry P e) = n := by
  have eq : common P {d,e} = P d ∩ P e := by
    ext; simp [common]
  have z := h _ cfg.1
  rw [eq, cfg.2] at z
  change (mask (P d) &&& mask (P e)) % 31 = n
  rw [← mask_inter, mask_card, z]

private lemma triples {P : ℕ → Grid} (h : counts P) (d : ℕ)
    (cfg : ({2,3,d} : Finset ℕ) ⊆ domain ∧ 25 / ({2,3,d} : Finset ℕ).lcm id = 0) :
    triple (entry P 2) (entry P 3) (entry P d) = 0 := by
  have eq : common P {2,3,d} =
      (P 2 ∩ P 3) ∩ P d := by
    ext; simp [common]
  have z := h _ cfg.1
  rw [eq, cfg.2] at z
  change ((mask (P 2) &&& mask (P 3)) &&& mask (P d)) % 31 = 0
  rw [← mask_inter, ← mask_inter, mask_card, z]

private lemma finish {P : ℕ → Grid} (h : small P)
    (bound : 12 ≤ (entry P 2).2 + (entry P 3).2 + (entry P 5).2 +
      (entry P 7).2 + (entry P 4).2) :
    12 ≤ ∑ d ∈ domain, excess P d := by
  have sub : ({2,3,5,7,4} : Finset ℕ) ⊆ domain := by decide
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun d hd _ => (h d hd).1))
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  have h₅ := h 5 (by decide)
  have h₇ := h 7 (by decide)
  have h₄ := h 4 (by decide)
  simp only [entry] at bound
  omega


/-- Splitting the nine rows of centers bounds the size of each kernel computation. -/
private theorem allCenters {f : ℕ → Bool}
    (h₁ : [0,1,2].all f = true) (h₂ : [3,4,5].all f = true)
    (h₃ : [6,7,8].all f = true) : (List.range 9).all f = true := by
  change ([0,1,2] ++ ([3,4,5] ++ [6,7,8])).all f = true
  rw [List.all_append, List.all_append, h₁, h₂, h₃]
  rfl

private def pack0 : List Row :=
  [(0x100021084010842000421, 11),
   (0x2000021084010842008420, 11),
   (0x2000421080210840008420, 11),
   (0x2100001084010842000421, 11),
   (0x2100021080010842008420, 11),
   (0x2100021084010842000420, 0),
   (0x2108021084000842000420, 11),
   (0x2108021084010842000020, 11),
   (0x40000421080210840108400, 11)]

private def pack1 : List Row :=
  [(0x42000021080210840008420, 11),
   (0x42000421000210840108400, 11),
   (0x42000421080210840008400, 0),
   (0x42100021084010840000420, 11),
   (0x42100021084010842000400, 11),
   (0x42100421080010840008400, 11),
   (0x42100421080210840000400, 11),
   (0x842000421080210800008400, 11),
   (0x842000421080210840008000, 11)]

private def pack2 : List Row :=
  [(0x200042108021084000842000000, 11),
   (0x4000042108021084010840000000, 11),
   (0x4000842100421080010840000000, 11),
   (0x4200002108021084000842000000, 11),
   (0x4200042100021084010840000000, 11),
   (0x4200042108021084000840000000, 0),
   (0x4210042108001084000840000000, 11),
   (0x4210042108021084000040000000, 11),
   (0x80000842100421080210800000000, 11)]

private def pack3 : List Row :=
  [(0x84000042100421080010840000000, 11),
   (0x84000842000421080210800000000, 11),
   (0x84000842100421080010800000000, 0),
   (0x84200042108021080000840000000, 11),
   (0x84200042108021084000800000000, 11),
   (0x84200842100021080010800000000, 11),
   (0x84200842100421080000800000000, 11),
   (0x1084000842100421000010800000000, 11),
   (0x1084000842100421080010000000000, 11)]

private def row2 : List Row := pack0 ++ pack1 ++ pack2 ++ pack3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem verified2 : check 12 264 1 14 97 row2 = true := by
  unfold check
  apply allCenters <;> decide +kernel

private def row3 : List Row :=
  [(0x84000842000421, 0),
   (0x1080000842000421, 0),
   (0x1080010840008420, 0),
   (0x1080010842000420, 4),
   (0x1084000842000021, 0),
   (0x1084000842000420, 0),
   (0x21000010840008420, 0),
   (0x21000210800108400, 0),
   (0x21000210840008400, 4),
   (0x21080010840000420, 0),
   (0x21080010840008400, 0),
   (0x420000210800108400, 0),
   (0x421000210800008400, 0),
   (0x421000210800108000, 0),
   (0x100001084000842000020, 4),
   (0x108001084000842000000, 0),
   (0x2000021080010840000400, 4),
   (0x2100001084000842000000, 0),
   (0x2100021080010840000000, 0),
   (0x2100021084000840000000, 4),
   (0x2108001084000042000000, 0),
   (0x2108001084000840000000, 0),
   (0x40000421000210800008000, 4),
   (0x42000021080010840000000, 0),
   (0x42000421000210800000000, 0),
   (0x42000421080010800000000, 4),
   (0x42100021080000840000000, 0),
   (0x42100021080010800000000, 0),
   (0x840000421000210800000000, 0),
   (0x842000421000010800000000, 0),
   (0x842000421000210000000000, 0),
   (0x200002108001084000040000000, 4),
   (0x210002108001084000000000000, 0),
   (0x4000042100021080000800000000, 4),
   (0x4200002108001084000000000000, 0),
   (0x4200042100021080000000000000, 0),
   (0x4200042108001080000000000000, 4),
   (0x4210002108000084000000000000, 0),
   (0x4210002108001080000000000000, 0),
   (0x80000842000421000010000000000, 4),
   (0x84000042100021080000000000000, 0),
   (0x84000842000421000000000000000, 0),
   (0x84000842100021000000000000000, 4),
   (0x84200042100001080000000000000, 0),
   (0x84200042100021000000000000000, 0),
   (0x1080000842000421000000000000000, 0),
   (0x1084000842000021000000000000000, 0),
   (0x1084000842000420000000000000000, 0)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem verified3 : check 8 78 2 10 45 row3 = true := by
  unfold check
  apply allCenters <;> decide +kernel

private def row5 : List Row :=
  [(0x42000421, 0),
   (0x840000421, 0),
   (0x840008420, 0),
   (0x842000021, 0),
   (0x842000420, 0),
   (0x10800008420, 0),
   (0x10800108400, 0),
   (0x10840000420, 0),
   (0x10840008400, 0),
   (0x210000108400, 0),
   (0x210800008400, 0),
   (0x210800108000, 0),
   (0x4000042000021, 0),
   (0x80000042000021, 0),
   (0x80000840000420, 0),
   (0x80000842000020, 0),
   (0x84000042000001, 0),
   (0x84000042000020, 0),
   (0x84000842000000, 0),
   (0x1000000840000420, 0),
   (0x1000010800008400, 0),
   (0x1000010840000400, 0),
   (0x1080000840000020, 0),
   (0x1080000840000400, 0),
   (0x1080000842000000, 0),
   (0x1080010840000000, 0),
   (0x1084000042000000, 0),
   (0x1084000840000000, 0),
   (0x20000010800008400, 0),
   (0x20000210000108000, 0),
   (0x20000210800008000, 0),
   (0x21000010800000400, 0),
   (0x21000010800008000, 0),
   (0x21000010840000000, 0),
   (0x21000210800000000, 0),
   (0x21080000840000000, 0),
   (0x21080010800000000, 0),
   (0x400000210000108000, 0),
   (0x420000210000008000, 0),
   (0x420000210000100000, 0),
   (0x420000210800000000, 0),
   (0x421000010800000000, 0),
   (0x421000210000000000, 0),
   (0x8000084000042000000, 0),
   (0x100000084000042000000, 0),
   (0x100001080000840000000, 0),
   (0x100001084000040000000, 0),
   (0x108000084000002000000, 0),
   (0x108000084000040000000, 0),
   (0x108001084000000000000, 0),
   (0x2000001080000840000000, 0),
   (0x2000021000010800000000, 0),
   (0x2000021080000800000000, 0),
   (0x2100001080000040000000, 0),
   (0x2100001080000800000000, 0),
   (0x2100001084000000000000, 0),
   (0x2100021080000000000000, 0),
   (0x2108000084000000000000, 0),
   (0x2108001080000000000000, 0),
   (0x40000021000010800000000, 0),
   (0x40000420000210000000000, 0),
   (0x40000421000010000000000, 0),
   (0x42000021000000800000000, 0),
   (0x42000021000010000000000, 0),
   (0x42000021080000000000000, 0),
   (0x42000421000000000000000, 0),
   (0x42100001080000000000000, 0),
   (0x42100021000000000000000, 0),
   (0x800000420000210000000000, 0),
   (0x840000420000010000000000, 0),
   (0x840000420000200000000000, 0),
   (0x840000421000000000000000, 0),
   (0x842000021000000000000000, 0),
   (0x842000420000000000000000, 0),
   (0x10000108000084000000000000, 0),
   (0x200000108000084000000000000, 0),
   (0x200002100001080000000000000, 0),
   (0x200002108000080000000000000, 0),
   (0x210000108000004000000000000, 0),
   (0x210000108000080000000000000, 0),
   (0x210002108000000000000000000, 0),
   (0x4000002100001080000000000000, 0),
   (0x4000042000021000000000000000, 0),
   (0x4000042100001000000000000000, 0),
   (0x4200002100000080000000000000, 0),
   (0x4200002100001000000000000000, 0),
   (0x4200002108000000000000000000, 0),
   (0x4200042100000000000000000000, 0),
   (0x4210000108000000000000000000, 0),
   (0x4210002100000000000000000000, 0),
   (0x80000042000021000000000000000, 0),
   (0x80000840000420000000000000000, 0),
   (0x80000842000020000000000000000, 0),
   (0x84000042000001000000000000000, 0),
   (0x84000042000020000000000000000, 0),
   (0x84000042100000000000000000000, 0),
   (0x84000842000000000000000000000, 0),
   (0x84200002100000000000000000000, 0),
   (0x84200042000000000000000000000, 0),
   (0x1000000840000420000000000000000, 0),
   (0x1080000840000020000000000000000, 0),
   (0x1080000840000400000000000000000, 0),
   (0x1080000842000000000000000000000, 0),
   (0x1084000042000000000000000000000, 0),
   (0x1084000840000000000000000000000, 0)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem verified5 : check 5 20 4 6 20 row5 = true := by
  unfold check
  apply allCenters <;> decide +kernel

private def row7 : List Row :=
  [(0x2000021, 0),
   (0x40000021, 0),
   (0x40000420, 0),
   (0x42000001, 0),
   (0x42000020, 0),
   (0x800000420, 0),
   (0x800008400, 0),
   (0x840000020, 0),
   (0x840000400, 0),
   (0x10000008400, 0),
   (0x10000108000, 0),
   (0x10800000400, 0),
   (0x10800008000, 0),
   (0x200000108000, 0),
   (0x210000008000, 0),
   (0x210000100000, 0),
   (0x4000042000000, 0),
   (0x80000042000000, 0),
   (0x80000840000000, 0),
   (0x84000002000000, 0),
   (0x84000040000000, 0),
   (0x1000000840000000, 0),
   (0x1000010800000000, 0),
   (0x1080000040000000, 0),
   (0x1080000800000000, 0),
   (0x20000010800000000, 0),
   (0x20000210000000000, 0),
   (0x21000000800000000, 0),
   (0x21000010000000000, 0),
   (0x400000210000000000, 0),
   (0x420000010000000000, 0),
   (0x420000200000000000, 0),
   (0x8000084000000000000, 0),
   (0x100000084000000000000, 0),
   (0x100001080000000000000, 0),
   (0x108000004000000000000, 0),
   (0x108000080000000000000, 0),
   (0x2000001080000000000000, 0),
   (0x2000021000000000000000, 0),
   (0x2100000080000000000000, 0),
   (0x2100001000000000000000, 0),
   (0x40000021000000000000000, 0),
   (0x40000420000000000000000, 0),
   (0x42000001000000000000000, 0),
   (0x42000020000000000000000, 0),
   (0x800000420000000000000000, 0),
   (0x840000020000000000000000, 0),
   (0x840000400000000000000000, 0),
   (0x10000108000000000000000000, 0),
   (0x200000108000000000000000000, 0),
   (0x200002100000000000000000000, 0),
   (0x210000008000000000000000000, 0),
   (0x210000100000000000000000000, 0),
   (0x4000002100000000000000000000, 0),
   (0x4000042000000000000000000000, 0),
   (0x4200000100000000000000000000, 0),
   (0x4200002000000000000000000000, 0),
   (0x80000042000000000000000000000, 0),
   (0x80000840000000000000000000000, 0),
   (0x84000002000000000000000000000, 0),
   (0x84000040000000000000000000000, 0),
   (0x1000000840000000000000000000000, 0),
   (0x1080000040000000000000000000000, 0),
   (0x1080000800000000000000000000000, 0)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem verified7 : check 3 4 6 4 8 row7 = true := by
  unfold check
  apply allCenters <;> decide +kernel

private def row4 : List Row :=
  [(0x842000421, 0),
   (0x10840008420, 0),
   (0x210800108400, 0),
   (0x4000842000021, 8),
   (0x80000042000421, 8),
   (0x80000840000421, 8),
   (0x80000842000021, 2),
   (0x80000842000420, 2),
   (0x80010840000420, 8),
   (0x84000042000021, 0),
   (0x84000842000001, 8),
   (0x84000842000020, 2),
   (0x1000000840008420, 8),
   (0x1000000842000420, 8),
   (0x1000010800008420, 8),
   (0x1000010840000420, 2),
   (0x1000010840008400, 2),
   (0x1000210800008400, 8),
   (0x1080000840000420, 0),
   (0x1080000842000020, 2),
   (0x1080000842000400, 8),
   (0x1080010840000020, 8),
   (0x1080010840000400, 2),
   (0x1084000042000020, 8),
   (0x1084000840000020, 8),
   (0x1084000842000000, 0),
   (0x20000010800108400, 8),
   (0x20000010840008400, 8),
   (0x20000210000108400, 8),
   (0x20000210800008400, 2),
   (0x20000210800108000, 2),
   (0x21000010800008400, 0),
   (0x21000010840000400, 2),
   (0x21000010840008000, 8),
   (0x21000210800000400, 8),
   (0x21000210800008000, 2),
   (0x21080000840000400, 8),
   (0x21080010800000400, 8),
   (0x21080010840000000, 0),
   (0x400000210800108000, 8),
   (0x420000210000108000, 0),
   (0x420000210800008000, 2),
   (0x420000210800100000, 8),
   (0x421000010800008000, 8),
   (0x421000210000008000, 8),
   (0x421000210800000000, 0),
   (0x8001084000042000000, 8),
   (0x100000084000842000000, 8),
   (0x100001080000842000000, 8),
   (0x100001084000042000000, 2),
   (0x100001084000840000000, 2),
   (0x100021080000840000000, 8),
   (0x108000084000042000000, 0),
   (0x108001084000002000000, 8),
   (0x108001084000040000000, 2),
   (0x2000001080010840000000, 8),
   (0x2000001084000840000000, 8),
   (0x2000021000010840000000, 8),
   (0x2000021080000840000000, 2),
   (0x2000021080010800000000, 2),
   (0x2000421000010800000000, 8),
   (0x2100001080000840000000, 0),
   (0x2100001084000040000000, 2),
   (0x2100001084000800000000, 8),
   (0x2100021080000040000000, 8),
   (0x2100021080000800000000, 2),
   (0x2108000084000040000000, 8),
   (0x2108001080000040000000, 8),
   (0x2108001084000000000000, 0),
   (0x40000021000210800000000, 8),
   (0x40000021080010800000000, 8),
   (0x40000420000210800000000, 8),
   (0x40000421000010800000000, 2),
   (0x40000421000210000000000, 2),
   (0x42000021000010800000000, 0),
   (0x42000021080000800000000, 2),
   (0x42000021080010000000000, 8),
   (0x42000421000000800000000, 8),
   (0x42000421000010000000000, 2),
   (0x42100001080000800000000, 8),
   (0x42100021000000800000000, 8),
   (0x42100021080000000000000, 0),
   (0x800000421000210000000000, 8),
   (0x840000420000210000000000, 0),
   (0x840000421000010000000000, 2),
   (0x840000421000200000000000, 8),
   (0x842000021000010000000000, 8),
   (0x842000420000010000000000, 8),
   (0x842000421000000000000000, 0),
   (0x10002108000084000000000000, 8),
   (0x200000108001084000000000000, 8),
   (0x200002100001084000000000000, 8),
   (0x200002108000084000000000000, 2),
   (0x200002108001080000000000000, 2),
   (0x200042100001080000000000000, 8),
   (0x210000108000084000000000000, 0),
   (0x210002108000004000000000000, 8),
   (0x210002108000080000000000000, 2),
   (0x4000002100021080000000000000, 8),
   (0x4000002108001080000000000000, 8),
   (0x4000042000021080000000000000, 8),
   (0x4000042100001080000000000000, 2),
   (0x4000042100021000000000000000, 2),
   (0x4000842000021000000000000000, 8),
   (0x4200002100001080000000000000, 0),
   (0x4200002108000080000000000000, 2),
   (0x4200002108001000000000000000, 8),
   (0x4200042100000080000000000000, 8),
   (0x4200042100001000000000000000, 2),
   (0x4210000108000080000000000000, 8),
   (0x4210002100000080000000000000, 8),
   (0x4210002108000000000000000000, 0),
   (0x80000042000421000000000000000, 8),
   (0x80000042100021000000000000000, 8),
   (0x80000840000421000000000000000, 8),
   (0x80000842000021000000000000000, 2),
   (0x80000842000420000000000000000, 2),
   (0x84000042000021000000000000000, 0),
   (0x84000042100001000000000000000, 2),
   (0x84000042100020000000000000000, 8),
   (0x84000842000001000000000000000, 8),
   (0x84000842000020000000000000000, 2),
   (0x84200002100001000000000000000, 8),
   (0x84200042000001000000000000000, 8),
   (0x84200042100000000000000000000, 0),
   (0x1000000842000420000000000000000, 8),
   (0x1080000840000420000000000000000, 0),
   (0x1080000842000020000000000000000, 2),
   (0x1080000842000400000000000000000, 8),
   (0x1084000042000020000000000000000, 8),
   (0x1084000840000020000000000000000, 8),
   (0x1084000842000000000000000000000, 0)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem verified4 : check 6 33 2 8 28 row4 = true := by
  unfold check
  apply allCenters <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem group0 : excludes pack0 row3 row5 row7 row4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem group1 : excludes pack1 row3 row5 row7 row4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem group2 : excludes pack2 row3 row5 row7 row4 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem group3 : excludes pack3 row3 row5 row7 row4 = true := by decide +kernel

private theorem noTuple : excludes row2 row3 row5 row7 row4 = true := by
  simp only [excludes, row2, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨group0, group1⟩, group2⟩, group3⟩



private theorem total {P : ℕ → Grid} (h : counts P) (hs : small P) :
    12 ≤ ∑ d ∈ domain, excess P d := by
  apply finish hs
  exact excludes_ok noTuple
    (locate h hs 2 verified2 (by decide) (by intro z lo hi; omega))
    (locate h hs 3 verified3 (by decide) (by intro z lo hi; omega))
    (locate h hs 5 verified5 (by decide) (by intro z lo hi; omega))
    (locate h hs 7 verified7 (by decide) (by intro z lo hi; omega))
    (locate h hs 4 verified4 (by decide) (by intro z lo hi; omega))
    (pairs h 2 3 4 (by decide)) (pairs h 2 5 2 (by decide)) (pairs h 3 5 1 (by decide))
    (triples h 5 (by decide)) (pairs h 2 7 1 (by decide)) (pairs h 3 7 1 (by decide))
    (pairs h 5 7 0 (by decide)) (triples h 7 (by decide))
    (pairs h 2 4 6 (by decide)) (pairs h 5 4 1 (by decide))

end DelacorteFive

theorem OMA.solution : OMA.R_oeis_a261176_R2_H2_R1.H1 := by
  intro P h hs
  exact DelacorteFive.total (P := P) h hs
