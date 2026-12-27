import OMAReductions.R_oeis_a397150_R1_H3_R1

open OMA.S_oeis_a397150 Filter Finset Real
open scoped Topology

private def num (i j : ℕ) := i / i.gcd j

private theorem logSum (M : ℕ) :
    ∑ k ∈ range M, (log M - log ((k : ℝ)+1)) ≤ M := by
  let f (k : ℕ) := (k : ℝ) * (1 + log M - log k)
  have aux (k : ℕ) : log M - log ((k : ℝ)+1) ≤ f (k+1) - f k := by
    unfold f
    push_cast
    by_cases h : k = 0
    · simp [h]
    have hk : (0 : ℝ) < k := by positivity
    have hh := log_le_sub_one_of_pos (show (0 : ℝ) < (k+1 : ℝ) / k by positivity)
    rw [log_div (by positivity) hk.ne'] at hh
    have hh' := mul_le_mul_of_nonneg_right hh hk.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hk.ne'] at hh'
    linarith
  refine (sum_le_sum (s := range M) (fun k _ => aux k)).trans ?_
  rw [sum_range_sub]
  simp [f]

private def triangle (m : ℕ) : Finset ((_ : ℕ) × ℕ) :=
  (range m).sigma fun i => range (i+1)

private def key (x : (_ : ℕ) × ℕ) := num (2+x.1) (1+x.2) - 1

-- For a fixed reduced numerator u, encode each fraction by its
-- common divisor and its reduced denominator. There are at most M codes.
private theorem occurrences (m k : ℕ) :
    ((triangle m).filter fun x => key x = k).card ≤ m+1 := by
  let code := fun x : (_ : ℕ) × ℕ =>
    let g := (2+x.1).gcd (1+x.2)
    (g-1, (1+x.2)/g)
  have recover (x) (hx : x ∈ (triangle m).filter fun x => key x = k) :
      2 + x.1 = (k+1)*((code x).1+1) ∧
      1 + x.2 = (code x).2*((code x).1+1) ∧
      code x ∈ range ((m+1)/(k+1)) ×ˢ range (k+1) := by
    obtain ⟨ht, he⟩ := mem_filter.mp hx
    simp only [triangle, mem_sigma, mem_range] at ht
    let i := 2+x.1
    let j := 1+x.2
    let g := i.gcd j
    have hi : 0 < i := by unfold i; omega
    have hg : 0 < g := Nat.gcd_pos_of_pos_left j hi
    have hgi : g ∣ i := Nat.gcd_dvd_left i j
    have hgj : g ∣ j := Nat.gcd_dvd_right i j
    have hnum : i / g = k+1 := by
      change i / g - 1 = k at he
      have := Nat.div_pos (Nat.le_of_dvd hi hgi) hg
      omega
    have h1 : (code x).1 + 1 = g := by change g-1+1 = g; omega
    rw [h1, ← hnum]
    refine ⟨(Nat.div_mul_cancel hgi).symm, (Nat.div_mul_cancel hgj).symm,
      mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩⟩
    · apply Nat.lt_of_succ_le
      rw [Nat.succ_eq_add_one, h1]
      apply (Nat.le_div_iff_mul_le (by omega : 0 < i / g)).mpr
      rw [Nat.mul_div_cancel' hgi]
      unfold i
      omega
    · exact (Nat.div_lt_div_right hg.ne' hgj hgi).mpr (by unfold i j; omega)
  refine (card_le_card_of_injOn code (fun x hx => (recover x hx).2.2) ?_).trans ?_
  · intro x hx y hy hxy
    obtain ⟨hx₁,hx₂,_⟩ := recover x hx
    obtain ⟨hy₁,hy₂,_⟩ := recover y hy
    rw [hxy] at hx₁ hx₂
    exact Sigma.ext (by omega) (heq_of_eq (by omega))
  · rw [card_product, card_range, card_range]
    exact Nat.div_mul_le_self _ _

private theorem loss (m : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range (i+1),
      (log (m+1 : ℝ) - log (num (2+i) (1+j)))) ≤ (m+1 : ℝ)^2 := by
  let f (k : ℕ) := log (m+1 : ℝ) - log ((k : ℝ)+1)
  have good (x) (hx : x ∈ triangle m) :
      key x ∈ range (m+1) ∧ key x + 1 = num (2+x.1) (1+x.2) := by
    simp only [triangle, mem_sigma, mem_range] at hx
    unfold key num
    have h := Nat.div_pos (Nat.le_of_dvd (show 0 < 2+x.1 by omega) (Nat.gcd_dvd_left _ (1+x.2)))
      (Nat.gcd_pos_of_pos_left (1+x.2) (by omega))
    have h' := Nat.div_le_self (2+x.1) ((2+x.1).gcd (1+x.2))
    rw [mem_range]
    omega
  rw [sum_sigma' (σ := fun _ => ℕ)]
  calc
    _ = ∑ x ∈ triangle m, f (key x) := by
      apply sum_congr rfl
      intro x hx
      simp only [f, ← (good x hx).2, Nat.cast_add, Nat.cast_one]
    _ ≤ ∑ k ∈ range (m+1), (m+1 : ℝ) * f k := by
      rw [← sum_fiberwise_of_maps_to (fun x hx => (good x hx).1) (fun x => f (key x))]
      apply sum_le_sum
      intro k hk
      have h : 0 ≤ f k := sub_nonneg.mpr (log_le_log (by positivity)
        (by exact_mod_cast (show k+1 ≤ m+1 from mem_range.mp hk)))
      refine (sum_congr rfl (g := fun _ => f k) (fun x hx =>
        congrArg f (mem_filter.mp hx).2)).le.trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast occurrences m k) h
    _ ≤ _ := by
      rw [← mul_sum, sq]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa [f] using logSum (m+1)

private noncomputable def step (v : ℝ × ℝ) (a : ℕ) := (v.1*a+v.2, v.1)
private def good (v : ℝ × ℝ) := 0 < v.1 ∧ 0 ≤ v.2 ∧ v.2 ≤ v.1

private theorem goodStep {v} (h : good v) {a} (ha : 0 < a) : good (step v a) := by
  obtain ⟨hp,hd,_⟩ := h
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  exact ⟨by unfold step; dsimp; positivity, hp.le,
    (le_mul_of_one_le_right hp.le ha').trans (le_add_of_nonneg_right hd)⟩

private theorem goodFold (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) (v) (hv : good v) :
    good (l.foldl step v) := by
  induction l generalizing v with
  | nil => exact hv
  | cons a t ih => exact ih (fun b hb => hl b (by simp [hb])) _ (goodStep hv (hl a (by simp)))

-- A whole Euclidean expansion has reduced numerator i/g and denominator j/g.
private theorem whole (f i j : ℕ) (hj : j < f) (v : ℝ × ℝ) :
    ((cfAux f i j).foldl step v).1 * (i.gcd j : ℝ) = v.1*i + v.2*j := by
  induction f generalizing i j v with
  | zero => omega
  | succ f ih =>
    by_cases h : j = 0
    · simp [h, cfAux]
    rw [cfAux, if_neg h, List.foldl_cons, Nat.gcd_comm i j, Nat.gcd_rec j i,
      Nat.gcd_comm (i%j) j, ih j (i%j) (by have := Nat.mod_lt i (Nat.pos_of_ne_zero h); omega)]
    have he : (↑(i%j) : ℝ) + j * ↑(i/j) = i := by exact_mod_cast Nat.mod_add_div i j
    simp only [step]
    linear_combination v.1 * he

private def bounds (l : List ℕ) (a b : ℝ) : Prop :=
  ∀ v, good v → good (l.foldl step v) ∧
    log v.1 + a ≤ log (l.foldl step v).1 ∧ log (l.foldl step v).1 ≤ log v.1 + b

private theorem accumulate (f : ℕ → List ℕ) (s n : ℕ) (a b : ℕ → ℝ)
    (h : ∀ i < n, bounds (f (s+i)) (a i) (b i)) :
    bounds ((List.range' s n).flatMap f) (∑ i ∈ range n, a i) (∑ i ∈ range n, b i) := by
  induction n with
  | zero => simp [bounds]
  | succ n ih =>
    intro v hv
    obtain ⟨hg,hl,hr⟩ := ih (fun i hi => h i (by omega)) v hv
    obtain ⟨hg',hl',hr'⟩ := h n (by omega) _ hg
    rw [List.range'_1_concat, List.flatMap_append, List.foldl_append, sum_range_succ, sum_range_succ]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact ⟨hg', by linarith, by linarith⟩

private theorem pos (f p q : ℕ) (h : q ≤ p) : ∀ a ∈ cfAux f p q, 0 < a := by
    induction f generalizing p q with
    | zero => simp [cfAux]
    | succ f ih =>
      by_cases hq : q = 0
      · simp [cfAux, hq]
      rw [cfAux, if_neg hq]
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Nat.div_pos h (Nat.pos_of_ne_zero hq)
      exact ih q _ (Nat.mod_lt p (Nat.pos_of_ne_zero hq)).le a ha

private theorem fracBounds (i j M : ℕ) (hi : 0 < j) (hj : j ≤ i) (hM : i ≤ M) :
    bounds (cfList i j) (log (num i j)) (log (2 * (M : ℝ))) := by
  intro v hv
  have hf := goodFold (cfList i j) (pos _ i j hj) v hv
  refine ⟨hf, ?_⟩
  have h := whole (j+1) i j (by omega) v
  let w := ((cfList i j).foldl step v).1
  change w * ↑(i.gcd j) = _ at h
  have hp := hi.trans_le hj
  have hg := Nat.gcd_pos_of_pos_left j hp
  have hn := Nat.div_pos (Nat.le_of_dvd hp (Nat.gcd_dvd_left i j)) hg
  have hn' : 0 < (num i j : ℝ) := by exact_mod_cast hn
  have hgr : (1 : ℝ) ≤ ↑(i.gcd j) := by exact_mod_cast hg
  have he : (num i j : ℝ) * ↑(i.gcd j) = i := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left i j)
  have hlo : v.1 * num i j ≤ w := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < (i.gcd j : ℝ))
    rw [mul_assoc, he, h]
    exact le_add_of_nonneg_right (mul_nonneg hv.2.1 (by positivity))
  have hhi : w ≤ v.1 * (2 * M) := by
    have hu := le_mul_of_one_le_right (show 0 ≤ w from hf.1.le) hgr
    have h₁ : v.2 * j ≤ v.1 * (M : ℝ) :=
      mul_le_mul hv.2.2 (by exact_mod_cast hj.trans hM) (by positivity) hv.1.le
    have h₂ : v.1 * i ≤ v.1 * (M : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hM) hv.1.le
    linarith
  have hm := hp.trans_le hM
  rw [← log_mul hv.1.ne' hn'.ne', ← log_mul hv.1.ne' (by positivity)]
  exact ⟨log_le_log (mul_pos hv.1 hn') hlo, log_le_log hf.1 hhi⟩

private theorem blockBounds (m : ℕ) :
    bounds (block m)
      (∑ i ∈ range m, ∑ j ∈ range (i+1), log (num (2+i) (1+j)))
      (∑ i ∈ range m, ∑ _j ∈ range (i+1), log (2 * ((m+1 : ℕ) : ℝ))) := by
  unfold block
  apply accumulate
  intro i hi
  rw [show 2+i-1 = i+1 by omega]
  apply accumulate
  intro j hj
  exact fracBounds _ _ _ (by omega) (by omega) (by omega)

private theorem longer : ∀ m, ∃ t : List ℕ, t ≠ [] ∧ block (m+1) = block m ++ t := by
  intro m
  unfold block
  rw [List.range'_1_concat, List.flatMap_append]
  refine ⟨_, ?_, rfl⟩
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [show 2 + m - 1 = m+1 by omega, List.range'_succ, List.flatMap_cons]
  simp [cfList, cfAux]

private theorem increasing : StrictMono (fun m => (block m).length) := by
  apply strictMono_nat_of_lt_succ
  intro m
  obtain ⟨t, ht, he⟩ := longer m
  simp only [he, List.length_append]
  exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr ht)

private theorem nextDigit (n : ℕ) : ∃ a : ℕ, 0 < a ∧ s (n+1) = s n ++ [a] := by
  have h : n < (block (n+1+2)).length := by
    have := increasing.id_le (n+1+2)
    dsimp at this
    omega
  refine ⟨(block (n+1+2))[n], ?_, ?_⟩
  · have mem := List.getElem_mem h
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp mem
    obtain ⟨j, hj, hj'⟩ := List.mem_flatMap.mp hi
    obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hj
    exact pos _ i _ (by omega) _ hj'
  · unfold s
    rw [List.take_succ_eq_append_getElem h]
    congr 1
    obtain ⟨t, _, ht⟩ := longer (n+2)
    rw [show n+1+2 = n+2+1 by omega, ht, List.take_append_of_le_length]
    exact le_trans (by omega : n ≤ n+2) (increasing.id_le _)

private theorem nonnegEv (l : List ℕ) : 0 ≤ ev l := by
  induction l with
  | nil => simp [ev]
  | cons a t ih =>
    cases t with
    | nil => simp [ev]
    | cons b t =>
      rw [ev] <;> first | positivity | simp

private theorem evStep (a : ℕ) (l : List ℕ) :
    (ev (0 :: a :: l) : ℝ) = 1 / ((a : ℝ) + ev (0 :: l)) := by
  cases l <;> simp [ev]

private noncomputable def cfVal (n : ℕ) (l : List ℕ) : ℝ := ev ((0 :: s n) ++ l)

-- Composing with one more reciprocal preserves unimodularity.
private theorem matrixRep (n : ℕ) : ∃ p r q d : ℤ,
    1 ≤ q ∧ 0 ≤ d ∧ (s n).foldl step (1,0) = (↑q,↑d) ∧ |p*d-r*q| = 1 ∧
    ∀ l, cfVal n l = (p + (r : ℝ) * ev (0 :: l)) / (q + (d : ℝ) * ev (0 :: l)) := by
  induction n with
  | zero =>
    refine ⟨0, 1, 1, 0, by norm_num, by norm_num, by simp [s], by norm_num, ?_⟩
    simp [cfVal, s]
  | succ n ih =>
    obtain ⟨p,r,q,d,hq,hd,hs,hdet,he⟩ := ih
    obtain ⟨a,ha,hsn⟩ := nextDigit n
    have mul : q ≤ q * a := le_mul_of_one_le_right (by omega) (by omega)
    refine ⟨p*a+r, p, q*a+d, q, by omega, by omega, ?_, ?_, ?_⟩
    · simp [hsn, List.foldl_append, hs, step]
    · rw [show (p*a+r)*q-p*(q*a+d) = -(p*d-r*q) by ring, abs_neg, hdet]
    intro l
    have step : cfVal (n+1) l = cfVal n (a :: l) := by
      simp [cfVal, hsn]
    rw [step, he, evStep]
    push_cast
    have ht : (0 : ℝ) ≤ ev (0 :: l) := by exact_mod_cast nonnegEv _
    have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hd' : (0 : ℝ) ≤ d := by exact_mod_cast hd
    field_simp
    ring

private theorem complete (m : ℕ) : s (block m).length = block m := by
  have extBlock (k : ℕ) : ∃ t, block (m+k) = block m ++ t := by
    induction k with
    | zero => exact ⟨[], by simp⟩
    | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨u, _, hu⟩ := longer (m+k)
      exact ⟨t++u, by rw [← Nat.add_assoc, hu, ht, List.append_assoc]⟩
  have h : m ≤ (block m).length + 2 := (increasing.id_le m).trans (by simp)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨t,ht⟩ := extBlock k
  unfold s
  rw [hk, ht, List.take_append_of_le_length le_rfl, List.take_length]

private noncomputable def rowDepth (m : ℕ) :=
  let n := (block m).length;
  -log |(ev (0 :: s n) : ℝ) - ev ((0 :: s n) ++ [1])|

private theorem depthEq (m : ℕ) :
    let v := (block m).foldl step (1,0)
    rowDepth m = log v.1 + log (v.1 + v.2) := by
  let n := (block m).length
  obtain ⟨p,r,q,d,hq,hd,hs,hdet,he⟩ := matrixRep n
  have hx : (ev (0 :: s n) : ℝ) = (p : ℝ) / q := by
    simpa [cfVal,ev] using he []
  have hy : (ev ((0 :: s n) ++ [1]) : ℝ) = ((p : ℝ)+r) / (q+d) := by
    simpa [cfVal,ev] using he [1]
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hd' : (0 : ℝ) ≤ d := by exact_mod_cast hd
  rw [show s n = block m from complete m] at hs
  have hdet' : |(p : ℝ)*d-r*(q : ℝ)| = 1 := by exact_mod_cast hdet
  dsimp only [rowDepth]
  rw [hs, hx, hy, show (p : ℝ) / q - (p + (r : ℝ)) / (q+d) =
    (p*d-r*(q : ℝ)) / (q * ((q : ℝ)+d)) by field_simp; ring,
    abs_div, abs_of_pos (show (0 : ℝ) < q * ((q : ℝ)+d) by positivity), hdet',
    one_div, log_inv, neg_neg, log_mul hq'.ne' (by positivity)]

private theorem triSum (m : ℕ) (c : ℝ) :
    (∑ i ∈ range m, ∑ _j ∈ range (i+1), c) = (m : ℝ) * (m+1) / 2 * c := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring

private theorem estimates (m : ℕ) :
    (m : ℝ) * (m+1) * log (m+1 : ℝ) - 2 * (m+1 : ℝ)^2 ≤ rowDepth m ∧
    rowDepth m ≤ (m : ℝ) * (m+1) * log (2 * (m+1 : ℝ)) + log 2 := by
  obtain ⟨hg,hl,hr⟩ := blockBounds m (1,0) (by norm_num [good])
  simp only [log_one, zero_add, Nat.cast_add, Nat.cast_one] at hl hr
  have h := loss m
  simp only [sum_sub_distrib] at h
  rw [triSum] at h hr
  rw [depthEq]
  let v := (block m).foldl step (1,0)
  have hq : 0 < v.1 := hg.1
  have hd : 0 ≤ v.2 := hg.2.1
  have ht := log_le_log hq (le_add_of_nonneg_right hd)
  have ht' := log_le_log (show 0 < v.1+v.2 by positivity)
    (show v.1+v.2 ≤ 2*v.1 by linarith [show v.2 ≤ v.1 from hg.2.2])
  rw [log_mul (by norm_num) hq.ne'] at ht'
  change _ ≤ log v.1 + log (v.1 + v.2) ∧ log v.1 + log (v.1 + v.2) ≤ _
  constructor <;> linarith

private theorem normalized (j : ℕ) (hj : j ≤ 1) :
    Tendsto (fun m : ℕ => rowDepth (m+j) / ((m : ℝ)^2 * log m)) atTop (𝓝 1) := by
  have ht : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun m : ℕ => log m) atTop atTop := Real.tendsto_log_atTop.comp ht
  have lower : Tendsto (fun m : ℕ => 1 - 18 / log m) atTop (𝓝 (1 : ℝ)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (18 : ℝ))).div_atTop hl)
  have upper : Tendsto (fun m : ℕ => (1 + 2 / (m : ℝ))^2 * (1 + log 6 / log m)
      + log 2 / log m) atTop (𝓝 1) := by
    have hc := tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ))
    simpa only [add_zero,one_pow,one_mul] using
      (((hc.add ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop ht)).pow 2).mul
        (hc.add ((tendsto_const_nhds (x := log 6)).div_atTop hl))).add
        ((tendsto_const_nhds (x := log 2)).div_atTop hl)
  have both : ∀ᶠ m : ℕ in atTop,
      1 - 18 / log m ≤ rowDepth (m+j) / ((m : ℝ)^2 * log m) ∧
      rowDepth (m+j) / ((m : ℝ)^2 * log m) ≤
        (1 + 2 / (m : ℝ))^2 * (1 + log 6 / log m) + log 2 / log m := by
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hj' : (j : ℝ) ≤ 1 := by exact_mod_cast hj
    have hp : (0 : ℝ) < m := by linarith
    have hlm : 0 < log m := log_pos (by linarith)
    have hden : 0 < (m : ℝ)^2 * log m := by positivity
    obtain ⟨lo,hi⟩ := estimates (m+j)
    push_cast at lo hi
    constructor
    · apply (le_div_iff₀ hden).mpr
      refine le_trans ?_ lo
      have ha : (m : ℝ)^2 * log m ≤ (m+j : ℝ) * (m+j+1) * log (m+j+1 : ℝ) := by
        rw [sq]
        gcongr <;> linarith
      have hb : (m+j+1 : ℝ)^2 ≤ (3*m : ℝ)^2 := by gcongr; linarith
      rw [sub_mul, one_mul, mul_comm ((m : ℝ)^2), ← mul_assoc, div_mul_cancel₀ _ hlm.ne']
      linarith
    · apply (div_le_iff₀ hden).mpr
      refine hi.trans ?_
      have hc : log (2 * (m+j+1 : ℝ)) ≤ log m + log 6 := by
        rw [← log_mul hp.ne' (by norm_num)]
        exact log_le_log (by positivity) (by linarith)
      have hd : (m+j : ℝ) * (m+j+1) * log (2*(m+j+1 : ℝ)) ≤
          (m+2 : ℝ)^2 * (log m + log 6) := by
        have hn : 0 ≤ log (2*(m+j+1 : ℝ)) := log_nonneg (by linarith)
        rw [sq]
        exact mul_le_mul (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)) hc hn (by positivity)
      have he : log 2 ≤ log 2 * (m : ℝ)^2 :=
        le_mul_of_one_le_right (log_nonneg (by norm_num)) (by nlinarith)
      refine (add_le_add hd he).trans (le_of_eq ?_)
      field_simp
  exact lower.squeeze' upper (both.mono fun _ h => h.1) (both.mono fun _ h => h.2)

theorem OMA.solution : OMA.R_oeis_a397150_R1_H3_R1.H4 := by
  intro j hj
  have h := (normalized j hj).div_const (log 10)
  rw [one_div] at h
  refine h.congr' (Eventually.of_forall fun m => ?_)
  exact div_right_comm (rowDepth (m+j)) _ _

