import FormalConjectures.ErdosProblems.«785»

namespace OMA.E785U
open Finset Filter
open scoped Pointwise

def dyad (k : ℕ) := 2 ^ Nat.log 2 k
def oddMod (k : ℕ) := 2 * ((k - k.sqrt - 1) / 2) + 1
def md (k : ℕ) := if k = 0 then 0 else max (dyad k) (oddMod k)
def oddProd (i : ℕ) := ∏ d ∈ (range (i ^ 2 + 1)).filter Odd, d

lemma md_pos {k : ℕ} (hk : 2 ≤ k) : 0 < md k := by
  simp only [md, if_neg (by omega : k ≠ 0)]; exact (by unfold dyad; positivity : 0 < dyad k).trans_le (le_max_left ..)

lemma md_le (k : ℕ) : md k ≤ k := by
  by_cases hk : k = 0
  · simp [md, hk]
  simp only [md, if_neg hk, max_le_iff]; exact ⟨Nat.pow_log_le_self 2 hk, by unfold oddMod; omega⟩

lemma md_le_succ (k : ℕ) : md k ≤ md (k + 1) := by
  cases k with
  | zero => simp [md]
  | succ k =>
    simp only [md, Nat.succ_ne_zero, if_false]
    refine max_le_max (Nat.pow_le_pow_right (by decide) (Nat.log_mono_right (by omega))) ?_
    unfold oddMod; have : (k + 1 + 1).sqrt ≤ (k + 1).sqrt + 1 := Nat.sqrt_succ_le_succ_sqrt (k + 1); have := Nat.sqrt_le_self (k + 1); omega

lemma prod_odd (i : ℕ) : Odd (oddProd i) :=
  prod_induction _ Odd (fun _ _ => Odd.mul) odd_one fun _ hd => (mem_filter.1 hd).2

def nextVal (i parent lower : ℕ) : ℕ :=
  let e := Nat.log 2 (i - 1) + 1
  (Nat.chineseRemainder ((prod_odd i).coprime_two_right.pow_right e) i (parent + dyad (i - 1))).val + (oddProd i * 2 ^ e) * (lower + 1)

def thresh (t : ℕ → ℕ) (k a : ℕ) := max ((k + 1) * a) (t (k * ((k + 1) * a))) + k

def seq (t : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => nextVal (k + 1) (seq t (k + 1 - dyad k)) (max ((k + 1) ^ 3 * seq t k) (thresh t k (seq t k)))
termination_by i => i
decreasing_by
  all_goals first | omega | (have : 0 < dyad k := by unfold dyad; positivity); omega

lemma seq_step (t : ℕ → ℕ) (k : ℕ) :
    max ((k + 1) ^ 3 * seq t k) (thresh t k (seq t k)) < seq t (k + 1) ∧
    seq t (k + 1) ≡ k + 1 [MOD oddProd (k + 1)] ∧
    seq t (k + 1) ≡ seq t (k + 1 - dyad k) + dyad k [MOD 2 ^ (Nat.log 2 k + 1)] := by
  rw [seq.eq_2]; unfold nextVal; simp only [Nat.add_sub_cancel]
  set q := oddProd (k + 1); set e := Nat.log 2 k + 1
  set z := Nat.chineseRemainder ((prod_odd (k + 1)).coprime_two_right.pow_right e) (k + 1) (seq t (k + 1 - dyad k) + dyad k)
  set lo := max ((k + 1) ^ 3 * seq t k) (thresh t k (seq t k))
  have hq : 0 < q := by obtain ⟨j, h⟩ := prod_odd (k + 1); change 0 < q at *; omega
  have h : lo + 1 ≤ q * 2 ^ e * (lo + 1) := Nat.le_mul_of_pos_left (lo + 1) (by positivity : 0 < q * 2 ^ e)
  exact ⟨(Nat.lt_succ_self lo).trans_le (h.trans (Nat.le_add_left ..)),
    (Nat.modEq_iff_dvd.2 (by push_cast; exact ⟨-((2 : ℤ) ^ e * (lo + 1)), by ring⟩) : z.val + (q * 2 ^ e) * (lo + 1) ≡ z.val [MOD q]).trans z.prop.1,
    (Nat.modEq_iff_dvd.2 (by push_cast; exact ⟨-((q : ℤ) * (lo + 1)), by ring⟩) : z.val + (q * 2 ^ e) * (lo + 1) ≡ z.val [MOD 2 ^ e]).trans z.prop.2⟩

def X (t : ℕ → ℕ) (k : ℕ) : ℕ := k * seq t k
def Y (t : ℕ → ℕ) (k : ℕ) : ℕ := (k + 1) * seq t k
def Bset (t : ℕ → ℕ) : Set ℕ := {b | ∃ k, 4 ≤ k ∧ md k ∣ b ∧ X t k ≤ b ∧ b < Y t (k + 1)}
def Aset (t : ℕ → ℕ) : Set ℕ := Set.range fun i : ℕ => seq t (i + 1)

lemma av_lt (t : ℕ → ℕ) (i : ℕ) : seq t i < seq t (i + 1) :=
  (Nat.le_mul_of_pos_left _ (by positivity : 0 < (i + 1) ^ 3)).trans_lt ((le_max_left ..).trans_lt (seq_step t i).1)
lemma av_mono (t : ℕ → ℕ) : StrictMono (seq t) := strictMono_nat_of_lt_succ (av_lt t)
lemma av_pos (t : ℕ → ℕ) (i : ℕ) : 0 < seq t i := by have h := (av_mono t).monotone (Nat.zero_le i); rw [seq.eq_1] at h; omega
lemma X_lt (t : ℕ → ℕ) (k : ℕ) : X t k < X t (k + 1) := by
  unfold X; have h1 := (av_lt t k).le; have h2 := av_pos t (k + 1)
  calc k * seq t k ≤ k * seq t (k + 1) := Nat.mul_le_mul_left _ h1
    _ < k * seq t (k + 1) + seq t (k + 1) := by omega
    _ = (k + 1) * seq t (k + 1) := by ring
lemma X_mono (t : ℕ → ℕ) : StrictMono (X t) := strictMono_nat_of_lt_succ (X_lt t)
lemma Y_mono (t : ℕ → ℕ) : StrictMono (Y t) := strictMono_nat_of_lt_succ fun k => by
  have := Nat.mul_le_mul_left (k + 1) (av_lt t k).le; have := av_pos t (k + 1); unfold Y; nlinarith

lemma stage (f : ℕ → ℕ) (hf : StrictMono f) {K x : ℕ} (hx : f K ≤ x) : ∃ k, K ≤ k ∧ f k ≤ x ∧ x < f (k + 1) := by
  have hKx : K ≤ x := (hf.id_le K).trans hx
  refine ⟨Nat.findGreatest (fun j => f j ≤ x) x, Nat.le_findGreatest hKx hx, Nat.findGreatest_spec (P := fun j => f j ≤ x) hKx hx, ?_⟩
  by_contra hcon
  have h1 : f (Nat.findGreatest (fun j => f j ≤ x) x + 1) ≤ x := Nat.le_of_not_lt hcon
  have h2 := Nat.le_findGreatest (P := fun j => f j ≤ x) ((hf.id_le _).trans h1) h1
  exact Nat.not_succ_le_self _ h2

lemma card_mul (m L U : ℕ) (hLU : L ≤ U) : ((Ioc L U).filter (m ∣ ·)).card + L / m = U / m := by
  have h1 := Nat.Ioc_filter_dvd_card_eq_div U m; have h2 := Nat.Ioc_filter_dvd_card_eq_div L m
  have hu : (Ioc 0 U).filter (m ∣ ·) = (Ioc 0 L).filter (m ∣ ·) ∪ (Ioc L U).filter (m ∣ ·) := by
    rw [← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le L) hLU]
  have hd : Disjoint ((Ioc 0 L).filter (m ∣ ·)) ((Ioc L U).filter (m ∣ ·)) :=
    disjoint_left.2 fun _ h1 h2 => by rw [mem_filter, mem_Ioc] at h1 h2; omega
  rw [hu, card_union_of_disjoint hd, h2] at h1; omega

lemma coverage (t : ℕ → ℕ) {k : ℕ} (hk : 4 ≤ k) (n : ℕ) : ∃ i, 1 ≤ i ∧ i ≤ k ∧ seq t i ≡ n [MOD md k] := by
  have hk0 : k ≠ 0 := by omega
  by_cases hd : oddMod k ≤ dyad k
  · have hm : md k = dyad k := by simp [md, hk0, max_eq_left hd]
    have hdc : ∀ e, ∃ i, 1 ≤ i ∧ i ≤ 2 ^ e ∧ seq t i ≡ n [MOD 2 ^ e] := fun e => by
      induction e with
      | zero => exact ⟨1, by decide, by decide, Nat.modEq_one⟩
      | succ e ih =>
        obtain ⟨i, hi, hle, he⟩ := ih; have hp : 0 < (2 : ℕ) ^ e := by positivity
        have h2 : (2 : ℕ) ^ (e + 1) = 2 * 2 ^ e := by rw [pow_succ, Nat.mul_comm]
        have hpair : seq t i ≡ n [MOD 2 * 2 ^ e] ∨ seq t i + 2 ^ e ≡ n [MOD 2 * 2 ^ e] := by
          change seq t i % (2 * 2 ^ e) = n % (2 * 2 ^ e) ∨ (seq t i + 2 ^ e) % (2 * 2 ^ e) = n % (2 * 2 ^ e)
          have dec (x : ℕ) : x % (2 * 2 ^ e) = x % 2 ^ e + 2 ^ e * ((x / 2 ^ e) % 2) := by rw [mul_comm 2, Nat.mod_mul]
          rw [dec, dec, dec, Nat.add_mod_right, Nat.add_div_right _ hp, show seq t i % 2 ^ e = n % 2 ^ e from he]
          have := Nat.mod_lt (seq t i / 2 ^ e) (by decide : 0 < 2); have := Nat.mod_lt (n / 2 ^ e) (by decide : 0 < 2)
          rcases eq_or_ne ((seq t i / 2 ^ e) % 2) ((n / 2 ^ e) % 2) with eq | ne
          · exact Or.inl (by rw [eq])
          · exact Or.inr (by rw [show (seq t i / 2 ^ e + 1) % 2 = (n / 2 ^ e) % 2 by omega])
        rcases hpair with keep | flip
        · exact ⟨i, hi, by rw [h2]; omega, by rwa [h2]⟩
        · have hsib : seq t (i + 2 ^ e) ≡ seq t i + 2 ^ e [MOD 2 ^ (e + 1)] := by
            let m := i + 2 ^ e - 1; have hl : Nat.log 2 m = e := Nat.log_eq_of_pow_le_of_lt_pow (by dsimp [m]; omega) (by rw [pow_succ]; dsimp [m]; omega)
            simpa only [show m + 1 = i + 2 ^ e by dsimp [m]; omega, dyad, hl, Nat.add_sub_cancel] using (seq_step t m).2.2
          exact ⟨i + 2 ^ e, by omega, by rw [h2]; omega, hsib.trans (by rwa [h2])⟩
    obtain ⟨i, hi, hle, he⟩ := hdc (Nat.log 2 k)
    exact ⟨i, hi, hle.trans (Nat.pow_log_le_self 2 hk0), by rwa [hm]⟩
  have hm : md k = oddMod k := by simp [md, hk0, max_eq_right (le_of_not_ge hd)]
  let m := oddMod k; have oddm : Odd m := ⟨_, rfl⟩; have ms : 0 < m := by dsimp [m, oddMod]; omega
  have hs := Nat.sqrt_lt_self (by omega : 1 < k); have size : m ≤ k - k.sqrt := by dsimp [m, oddMod]; omega
  let start := k.sqrt + 1; let i := start + (n + m - start % m) % m
  have hi : start ≤ i := Nat.le_add_right _ _
  have hr := Nat.mod_lt (n + m - start % m) ms
  have hki : i ≤ k := by have := Nat.add_lt_add_left hr start; dsimp [start] at this; omega
  have hsq : m ≤ i ^ 2 := (size.trans (Nat.sub_le ..)).trans ((Nat.lt_succ_sqrt' k).le.trans (Nat.pow_le_pow_left hi 2))
  have hdiv : m ∣ oddProd i := dvd_prod_of_mem id (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le hsq), oddm⟩)
  have hi0 : 1 ≤ i := by dsimp [start] at hi; omega
  have hseq : seq t i ≡ i [MOD m] := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0); rw [hj] at hdiv ⊢; exact (seq_step t j).2.1.of_dvd hdiv
  have hass : start % m ≤ n + m := (Nat.mod_lt _ ms).le.trans (Nat.le_add_left _ _)
  have hmod : i ≡ n [MOD m] := calc i ≡ start % m + (n + m - start % m) [MOD m] := (Nat.mod_modEq _ _).symm.add (Nat.mod_modEq _ _)
    _ = n + m := by omega
    _ ≡ n [MOD m] := Nat.add_modEq_right
  exact ⟨i, hi0, hki, by rw [hm]; exact hseq.trans hmod⟩

lemma countB_bounds (t : ℕ → ℕ) {j x : ℕ} (hj : 4 ≤ j) (h1 : X t (j + 1) ≤ x) (h2 : x < X t (j + 2)) :
    md j * (Bset t ∩ Set.Icc 1 x).ncard ≤ md j * Y t j + x + seq t (j + 1) + md (j + 1) ∧
    x ≤ md (j + 1) * (Bset t ∩ Set.Icc 1 x).ncard + X t j + 2 * md (j + 1) := by
  have hm' : 0 < md j := md_pos (by omega); have hm : 0 < md (j + 1) := md_pos (by omega); have hmm := md_le_succ j
  have hXj : j ≤ X t j := Nat.le_mul_of_pos_right _ (av_pos t j)
  have hXlt := X_lt t j; have hY1 : Y t (j + 1) = X t (j + 1) + seq t (j + 1) := by unfold X Y; ring
  have hY2 : Y t (j + 2) = X t (j + 2) + seq t (j + 2) := by unfold X Y; ring
  set c := (Bset t ∩ Set.Icc 1 x).ncard
  set F3 := (Ioc (X t (j + 1) - 1) x).filter (md (j + 1) ∣ ·)
  set q2 := x / md (j + 1); set q3 := (X t (j + 1) - 1) / md (j + 1)
  have hcard3 : F3.card + q3 = q2 := card_mul _ _ _ (by omega)
  have e1 : md (j + 1) * F3.card + md (j + 1) * q3 = md (j + 1) * q2 := by rw [← Nat.mul_add, hcard3]
  constructor
  · set F1 := Ioc 0 (Y t j); set F2 := (Ioc 0 (Y t (j + 1))).filter (md j ∣ ·)
    have hsub : Bset t ∩ Set.Icc 1 x ⊆ ((F1 ∪ F2 ∪ F3 : Finset ℕ) : Set ℕ) := by
      rintro b ⟨⟨i, hi4, hdvd, hXi, hYi⟩, hb1, hbx⟩
      have hilt : i < j + 2 := (X_mono t).lt_iff_lt.1 (by omega)
      rw [mem_coe, mem_union, mem_union]
      rcases Nat.lt_or_ge i j with hij | hij
      · left; left; rw [mem_Ioc]; have := (Y_mono t).monotone (by omega : i + 1 ≤ j); exact ⟨hb1, by omega⟩
      · rcases Nat.eq_or_lt_of_le hij with rfl | hij'
        · left; right; rw [mem_filter, mem_Ioc]; exact ⟨⟨hb1, hYi.le⟩, hdvd⟩
        · have hi : i = j + 1 := by omega
          rw [hi] at hdvd hXi; right; rw [mem_filter, mem_Ioc]; exact ⟨⟨by omega, hbx⟩, hdvd⟩
    have hc : c ≤ F1.card + F2.card + F3.card := by
      have := Set.ncard_le_ncard hsub (finite_toSet _); rw [Set.ncard_coe_finset] at this
      exact this.trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have hc1 : F1.card = Y t j := by dsimp [F1]; rw [Nat.card_Ioc]; omega
    have hc2 : F2.card = Y t (j + 1) / md j := Nat.Ioc_filter_dvd_card_eq_div _ _
    set q1 := Y t (j + 1) / md j
    have b1 : md j * q1 ≤ Y t (j + 1) := Nat.mul_div_le _ _
    have b2 : md (j + 1) * q2 ≤ x := Nat.mul_div_le _ _
    have b3 : X t (j + 1) - 1 < md (j + 1) * q3 + md (j + 1) := by have := Nat.lt_mul_div_succ (X t (j + 1) - 1) hm; rw [mul_add, mul_one] at this; exact this
    have e2 : md j * F3.card ≤ md (j + 1) * F3.card := Nat.mul_le_mul_right _ hmm
    have e3 : md j * c ≤ md j * Y t j + md j * q1 + md j * F3.card := by
      calc md j * c ≤ md j * (Y t j + q1 + F3.card) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    omega
  · set G1 := (Ioc (X t j - 1) (X t (j + 1) - 1)).filter (md j ∣ ·)
    have hsub : ((G1 ∪ F3 : Finset ℕ) : Set ℕ) ⊆ Bset t ∩ Set.Icc 1 x := fun b hb => by
      rw [mem_coe, mem_union] at hb
      rcases hb with hb | hb
      · rw [mem_filter, mem_Ioc] at hb; exact ⟨⟨j, hj, hb.2, by omega, by omega⟩, by omega, by omega⟩
      · rw [mem_filter, mem_Ioc] at hb; exact ⟨⟨j + 1, by omega, hb.2, by omega, by rw [show j + 1 + 1 = j + 2 by omega]; omega⟩, by omega, hb.1.2⟩
    have hdisj : Disjoint G1 F3 := disjoint_left.2 fun _ h1 h2 => by rw [mem_filter, mem_Ioc] at h1 h2; omega
    have hc : G1.card + F3.card ≤ c := by
      have := Set.ncard_le_ncard hsub ((Set.finite_Icc 1 x).inter_of_right _); rwa [Set.ncard_coe_finset, card_union_of_disjoint hdisj] at this
    set q4 := (X t (j + 1) - 1) / md j; set q5 := (X t j - 1) / md j
    have hcard1 : G1.card + q5 = q4 := card_mul _ _ _ (by omega)
    have b2 : x < md (j + 1) * q2 + md (j + 1) := by have := Nat.lt_mul_div_succ x hm; rw [mul_add, mul_one] at this; exact this
    have b3 : md (j + 1) * q3 ≤ X t (j + 1) - 1 := Nat.mul_div_le _ _
    have b4 : X t (j + 1) - 1 < md j * q4 + md j := by have := Nat.lt_mul_div_succ (X t (j + 1) - 1) hm'; rw [mul_add, mul_one] at this; exact this
    have b5 : md j * q5 ≤ X t j - 1 := Nat.mul_div_le _ _
    have e2 : md j * G1.card + md j * q5 = md j * q4 := by rw [← Nat.mul_add, hcard1]
    have e3 : md j * G1.card ≤ md (j + 1) * G1.card := Nat.mul_le_mul_right _ hmm
    have e4 : md (j + 1) * G1.card + md (j + 1) * F3.card ≤ md (j + 1) * c := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hc
    omega

lemma complements (t : ℕ → ℕ) : (Aset t).Infinite ∧ (Bset t).Infinite ∧ 0 ∉ Aset t ∧ 0 ∉ Bset t ∧ Erdos785.IsExactAdditiveComplement (Aset t) (Bset t) := by
  refine ⟨Set.infinite_range_of_injective fun a b h => by have := (av_mono t).injective h; omega,
    Set.infinite_of_forall_exists_gt fun N => ?_,
    fun ⟨i, hi⟩ => by have := av_pos t (i + 1); simp only [] at hi; omega,
    fun ⟨k, hk, _, hX, _⟩ => by have := Nat.le_mul_of_pos_right k (av_pos t k); unfold X at hX; omega,
    ⟨eventually_atTop.2 ⟨Y t 4, fun n hn => by
      obtain ⟨k, hk, hy, hy'⟩ := stage (Y t) (Y_mono t) hn
      obtain ⟨i, hi, hik, he⟩ := coverage t hk n
      have : Y t k = X t k + seq t k := by unfold X Y; ring
      have : seq t i ≤ seq t k := (av_mono t).monotone hik
      exact Set.mem_add.2 ⟨seq t i, ⟨i - 1, by show seq t (i - 1 + 1) = seq t i; rw [Nat.sub_add_cancel hi]⟩,
        n - seq t i, ⟨k, hk, (Nat.modEq_iff_dvd' (by omega)).1 he, by omega, by omega⟩, by omega⟩⟩, ?_⟩⟩
  · let k := N + 4; have hm : 0 < md k := md_pos (by omega)
    refine ⟨md k * (X t k / md k + 1), ⟨k, by omega, dvd_mul_right _ _, (Nat.lt_mul_div_succ _ hm).le, ?_⟩, ?_⟩
    · have : md k * (X t k / md k + 1) = md k * (X t k / md k) + md k := by ring
      have := Nat.mul_div_le (X t k) (md k); have := md_le k; have := X_lt t k
      have : Y t (k + 1) = X t (k + 1) + seq t (k + 1) := by unfold X Y; ring
      have : k + 1 ≤ seq t (k + 1) := (av_mono t).id_le (k + 1); omega
    · have := Nat.lt_mul_div_succ (X t k) hm; have : k ≤ X t k := Nat.le_mul_of_pos_right _ (av_pos t k); omega
  · rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨T, hT⟩ := exists_nat_one_div_lt hε
    refine ⟨X t ((12 * T + 16) ^ 2 + 5), fun x hx => ?_⟩
    obtain ⟨k, hk, hXk, hxk⟩ := stage (X t) (X_mono t) hx
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hj : 4 ≤ j := by omega
    have hA1 : j + 1 ≤ (Aset t ∩ Set.Icc 1 x).ncard := by
      have hsub : (((Icc 1 (j + 1)).image (seq t) : Finset ℕ) : Set ℕ) ⊆ Aset t ∩ Set.Icc 1 x := fun b hb => by
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hb; rw [mem_Icc] at hi
        have := (av_mono t).monotone hi.2; have : seq t (j + 1) ≤ X t (j + 1) := Nat.le_mul_of_pos_left _ (by omega)
        exact ⟨⟨i - 1, by show seq t (i - 1 + 1) = seq t i; rw [Nat.sub_add_cancel hi.1]⟩, av_pos t i, by omega⟩
      have h := Set.ncard_le_ncard hsub ((Set.finite_Icc 1 x).inter_of_right _)
      rw [Set.ncard_coe_finset, card_image_of_injective _ (av_mono t).injective, Nat.card_Icc] at h; omega
    have hA2 : (Aset t ∩ Set.Icc 1 x).ncard ≤ j + 2 := by
      have hsub : Aset t ∩ Set.Icc 1 x ⊆ (((Icc 1 (j + 2)).image (seq t) : Finset ℕ) : Set ℕ) := by
        rintro b ⟨⟨i, rfl⟩, -, hbx⟩; rw [mem_coe, mem_image]
        refine ⟨i + 1, mem_Icc.2 ⟨by omega, by_contra fun hcon => ?_⟩, rfl⟩
        have := (av_mono t).monotone (by omega : j + 3 ≤ i + 1)
        have h4 : (j + 3) ^ 3 * seq t (j + 2) ≤ seq t (j + 3) := (le_max_left ..).trans (seq_step t (j + 2)).1.le
        have h5 : (j + 2) * seq t (j + 2) < (j + 3) ^ 3 * seq t (j + 2) := Nat.mul_lt_mul_of_pos_right ((by omega : j + 2 < j + 3).trans_le (Nat.le_self_pow (by norm_num) _)) (av_pos t _)
        have : X t (j + 1 + 1) = (j + 2) * seq t (j + 2) := by rw [show j + 1 + 1 = j + 2 by omega]; rfl
        simp only [] at hbx; omega
      have h := Set.ncard_le_ncard hsub (finite_toSet _); rw [Set.ncard_coe_finset] at h
      have h' := card_image_le (s := Icc 1 (j + 2)) (f := seq t); rw [Nat.card_Icc] at h'; omega
    obtain ⟨hU, hL⟩ := countB_bounds t hj hXk hxk
    set cA := (Aset t ∩ Set.Icc 1 x).ncard; set c := (Bset t ∩ Set.Icc 1 x).ncard
    set α := seq t (j + 1); set P := Y t j; set m' := md j; set m := md (j + 1)
    have hm'pos : 0 < m' := md_pos (by omega); have hm'j : m' ≤ j := md_le j; have hmj : m ≤ j + 1 := md_le (j + 1)
    have hαj : j + 1 ≤ α := (av_mono t).id_le (j + 1); have hxα : (j + 1) * α ≤ x := hXk
    have hPα : (j + 1) ^ 2 * P ≤ α := by
      have : (j + 1) ^ 3 * seq t j ≤ seq t (j + 1) := (le_max_left ..).trans (seq_step t j).1.le
      calc (j + 1) ^ 2 * P = (j + 1) ^ 3 * seq t j := by dsimp [P]; unfold Y; ring
        _ ≤ α := this
    have p1 : (j + 1) * P ≤ α := (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))).trans ((by ring : (j + 1) * ((j + 1) * P) = (j + 1) ^ 2 * P).trans_le hPα)
    have p2 : m' * P ≤ α := (Nat.mul_le_mul_right _ (by omega)).trans p1
    have p3 : α ≤ (j + 1) * α := Nat.le_mul_of_pos_left _ (by omega)
    have hUp : m' * (cA * c) ≤ (j + 8) * x := by
      have s1 : m' * (cA * c) ≤ (j + 2) * (m' * P + x + α + m) := by rw [show m' * (cA * c) = cA * (m' * c) by ring]; exact Nat.mul_le_mul hA2 hU
      have s2 : (j + 2) * (m' * P + α + m) ≤ 6 * x :=
        (Nat.mul_le_mul (by omega : j + 2 ≤ 2 * (j + 1)) (by omega : m' * P + α + m ≤ 3 * α)).trans ((by ring : 2 * (j + 1) * (3 * α) = 6 * ((j + 1) * α)).trans_le (Nat.mul_le_mul_left _ hxα))
      linarith
    have hLo : (j + 1) * x ≤ (j + 1) * (cA * c) + 3 * x := by
      have s1 := Nat.mul_le_mul_left (j + 1) hL
      have t1 : (j + 1) * X t j ≤ α := (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega) : X t j ≤ P)).trans p1
      have t2 : (j + 1) * (2 * m) ≤ 2 * ((j + 1) * α) := (Nat.mul_le_mul_left _ (by omega : 2 * m ≤ 2 * α)).trans_eq (by ring)
      have s3 : (j + 1) * (m * c) ≤ (j + 1) * (cA * c) := by
        rw [show (j + 1) * (m * c) = m * ((j + 1) * c) by ring]
        exact (Nat.mul_le_mul_right _ hmj).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hA1))
      linarith
    set s := Nat.sqrt j
    have hs1 : 12 * T + 16 ≤ s := Nat.le_sqrt'.2 (by omega)
    have hs2 : s * s ≤ j := Nat.sqrt_le j
    have hms : j ≤ m' + s + 1 := by
      have : oddMod j ≤ m' := by dsimp [m', md]; rw [if_neg (by omega)]; exact le_max_right _ _
      unfold oddMod at this; omega
    have hTs : T ≤ T * s := Nat.le_mul_of_pos_right _ (by omega)
    have hss : s * (12 * T + 16) ≤ s * s := Nat.mul_le_mul_left _ hs1
    have hbig : (s + 9) * (T + 1) ≤ m' := by nlinarith
    have hjT : (j + 8) * (T + 1) ≤ m' * (T + 2) := by
      have : (j + 8) * (T + 1) ≤ (m' + (s + 9)) * (T + 1) := Nat.mul_le_mul_right _ (by omega); nlinarith
    have hj3 : 3 * (T + 1) ≤ j + 1 := by have := (Nat.le_mul_self (12 * T + 16)).trans (Nat.mul_le_mul hs1 hs1); omega
    have hlo : T * x ≤ (T + 1) * (cA * c) := Nat.le_of_mul_le_mul_left (by
      have u1 := Nat.mul_le_mul_left (T + 1) hLo; have u2 := Nat.mul_le_mul_right x hj3; nlinarith) (by omega : 0 < j + 1)
    have hhi : (T + 1) * (cA * c) ≤ (T + 2) * x := Nat.le_of_mul_le_mul_left (calc
      m' * ((T + 1) * (cA * c)) = (T + 1) * (m' * (cA * c)) := by ring
      _ ≤ (T + 1) * ((j + 8) * x) := Nat.mul_le_mul_left _ hUp
      _ = (j + 8) * (T + 1) * x := by ring
      _ ≤ m' * (T + 2) * x := Nat.mul_le_mul_right _ hjT
      _ = m' * ((T + 2) * x) := by ring) hm'pos
    unfold Erdos785.counting; set N := cA * c
    have hxpos : (0 : ℝ) < x := by exact_mod_cast (by have : j + 1 ≤ X t (j + 1) := Nat.le_mul_of_pos_right _ (av_pos t _); omega : 0 < x)
    rw [show (cA : ℝ) * c = N by push_cast [N]; ring, Real.dist_eq, div_sub_one hxpos.ne', abs_div, abs_of_pos hxpos, div_lt_iff₀ hxpos, abs_lt]
    have h1 : (T : ℝ) * x ≤ ((T : ℝ) + 1) * N := by exact_mod_cast hlo
    have h2 : ((T : ℝ) + 1) * N ≤ ((T : ℝ) + 2) * x := by exact_mod_cast hhi
    have hTpos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
    have h3 : (1 : ℝ) < ε * ((T : ℝ) + 1) := (div_lt_iff₀ hTpos).1 hT
    exact ⟨lt_of_mul_lt_mul_left (by nlinarith only [h1, h3, hxpos] : ((T : ℝ) + 1) * -(ε * x) < ((T : ℝ) + 1) * ((N : ℝ) - x)) hTpos.le,
      lt_of_mul_lt_mul_left (by nlinarith only [h2, h3, hxpos] : ((T : ℝ) + 1) * ((N : ℝ) - x) < ((T : ℝ) + 1) * (ε * x)) hTpos.le⟩

end OMA.E785U

open OMA.E785U Filter Finset in
theorem OMA.solution : type_of% @Erdos785.erdos_785.variants.ruzsa_upper_bound := fun w hw => by
  choose t ht using fun b : ℕ => eventually_atTop.1 (hw.eventually_gt_atTop (b : ℝ))
  obtain ⟨ha, hb, ha0, hb0, hex⟩ := complements t
  refine ⟨Aset t, Bset t, ha, hb, ha0, hb0, hex, frequently_atTop.2 fun N => ?_⟩
  let k : ℕ := 2 ^ (N + 2); let x := thresh t k (seq t k)
  have hNk : N ≤ k := (by omega : N ≤ N + 2).trans (Nat.lt_two_pow_self (n := N + 2)).le
  have hx : x < seq t (k + 1) := (le_max_right ..).trans_lt (seq_step t k).1
  have hA : Erdos785.counting (Aset t) x ≤ k := by
    have hsub : Aset t ∩ Set.Icc 1 x ⊆ ((Icc 1 k).image (seq t) : Finset ℕ) := by
      rintro b ⟨⟨i, rfl⟩, _, hi⟩
      exact mem_image.2 ⟨i + 1, mem_Icc.2 ⟨by omega, by have := (av_mono t).lt_iff_lt.1 (lt_of_le_of_lt hi hx); omega⟩, rfl⟩
    have h := Set.ncard_le_ncard hsub (finite_toSet _); rw [Set.ncard_coe_finset] at h; exact h.trans (card_image_le.trans (by simp))
  have hB : Erdos785.counting (Bset t) x ≤ Y t k + x / k := by
    have hm : md k = k := le_antisymm (md_le _) (by simp [k, md, dyad, Nat.log_pow])
    have hsub : Bset t ∩ Set.Icc 1 x ⊆ (↑(Ioc 0 (Y t k) ∪ (Ioc 0 x).filter (k ∣ ·)) : Set ℕ) := by
      rintro b ⟨⟨j, _, hdiv, hl, hu⟩, hb1, hx'⟩; rw [mem_coe, mem_union]
      rcases lt_trichotomy j k with ltj | rfl | gtj
      · exact Or.inl (mem_Ioc.2 ⟨hb1, hu.le.trans ((Y_mono t).monotone ltj)⟩)
      · exact Or.inr (mem_filter.2 ⟨mem_Ioc.2 ⟨hb1, hx'⟩, by simpa [hm] using hdiv⟩)
      · have : seq t (k + 1) ≤ seq t j := (av_mono t).monotone gtj
        have : seq t j ≤ X t j := Nat.le_mul_of_pos_left _ (by omega)
        omega
    have h := Set.ncard_le_ncard hsub (finite_toSet _); rw [Set.ncard_coe_finset] at h
    exact h.trans ((card_union_le _ _).trans (by simp [Nat.Ioc_filter_dvd_card_eq_div]))
  have hreal : (Erdos785.counting (Aset t) x : ℝ) * Erdos785.counting (Bset t) x ≤ (k * Y t k : ℕ) + (x : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul hA hB).trans (by rw [Nat.mul_add]; exact Nat.add_le_add_left (Nat.mul_div_le ..) _)
  exact ⟨x, hNk.trans (by dsimp [x, thresh]; omega), by linarith [ht (k * Y t k) x ((le_max_right ..).trans (Nat.le_add_right ..))]⟩
