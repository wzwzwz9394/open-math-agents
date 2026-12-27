import OMAReductions.R_arxiv_2606_27606_R1_H3_R1

-- Reduction arxiv-2606.27606.R1.H3.R1.H2.R1 of step arxiv-2606.27606.R1.H3.R1.H2
-- Credit: @flash631

/-!
For each support we need a single direction h that works for every input z.
We first take a connected component for addition, then divide out its gcd.
These operations may bring the largest index below 401.

Join i,j when both their sum and their absolute difference occur. Call an
edge long when the larger index is more than four times the smaller. If no
triangle has two long edges, h = 1 on the support works unconditionally.

H1 is an explicit estimate on full intervals. There are no unknown weights
in it. The vector u in the row test differs from the direction h. The
margin b pays for deleted indices. See the argument on paper in notes
3210416, 3210415 and 3210457 on the parent step.

H2 is needed only on the remaining supports. For each strictly positive y
one can choose a new h, and there is a single scalar inequality to check.
Here we drop positive off-diagonal entries. This allows us to use Cauchy
on a finite mixture of inputs. The separation theorem then gives one h
for all inputs in the original derivative, including inputs with zeros.
See note 3209936 for the argument.
-/

namespace OMA.R_arxiv_2606_27606_R1_H3_R1_H2_R1

open Finset OMA.R_arxiv_2606_27606_R1_H3_R1

def H1 : Prop :=
  let w (n : ℕ) : ℝ := (n : ℝ) ^ (5/3 : ℝ)
  let K : ℕ → ℕ → ℝ := fun a b =>
    (2 * (b : ℝ)^3 - (b : ℝ)^3 * w b / w (a+b) -
      (if a < b then ((b-a : ℕ) : ℝ)^3 * w b / w (b-a) else 0)) /
    (2 * (a : ℝ) * (b : ℝ)^2)
  ∀ N : ℕ, 0 < N →
    let I := Icc 1 N
    let h : ℕ → ℝ := fun j => if j ∈ I then 1 / (j : ℝ)^(2/3 : ℝ) else 0
    let u : ℕ → ℝ := fun j => h j + 1 / (N : ℝ)^(2/3 : ℝ)
    let b : ℕ → ℝ := fun i => 3/8 + (i : ℝ) / (6 * (N : ℝ)^(2/3 : ℝ))
    let M (i j : ℕ) := K i j * h j + K j i * h i - h (i+j) - h ((i-j)+(j-i))
    ∀ i ∈ I, b i * u i ≤ ∑ j ∈ I,
      (K j i * h j * u i + (if i = j then M i j else min 0 (M i j)) * u j)

def H2 : Prop :=
  let w (n : ℕ) : ℝ := (n : ℝ) ^ (5/3 : ℝ)
  let K : ℕ → ℕ → ℝ := fun a b =>
    (2 * (b : ℝ)^3 - (b : ℝ)^3 * w b / w (a+b) -
      (if a < b then ((b-a : ℕ) : ℝ)^3 * w b / w (b-a) else 0)) /
    (2 * (a : ℝ) * (b : ℝ)^2)
  ∀ J : Finset ℕ, 0 ∉ J → ∀ hne : J.Nonempty,
    let N := J.max' hne
    let I := Icc 1 N
    let rho : ℕ → ℝ := fun j => if j ∈ I then 1 / (j : ℝ)^(2/3 : ℝ) else 0
    let b : ℕ → ℝ := fun i => 3/8 + (i : ℝ) / (6 * (N : ℝ)^(2/3 : ℝ))
    (∀ I : Finset ℕ, I ⊆ J → I.Nonempty →
      (∀ i ∈ J, ∀ j ∈ J, i+j ∈ J → (i ∈ I ↔ j ∈ I) ∧ (i ∈ I ↔ i+j ∈ I)) → I = J) →
    (∀ e : ℕ, (∀ i ∈ J, e ∣ i) → e = 1) →
    (∃ i ∈ J, b i < ∑ j ∈ I \ J, K j i * rho j) →
    (∃ i ∈ J, ∃ j ∈ J, ∃ k ∈ J,
        (i+j) ∈ J ∧ ((i-j)+(j-i)) ∈ J ∧ (4*i < j ∨ 4*j < i) ∧
        (i+k) ∈ J ∧ ((i-k)+(k-i)) ∈ J ∧ (4*i < k ∨ 4*k < i) ∧
        (j+k) ∈ J ∧ ((j-k)+(k-j)) ∈ J) →
    ∀ y : ℕ → ℝ, (∀ i ∈ J, 0 < y i) → (∀ i, i ∉ J → y i = 0) →
     ∃ h : ℕ → ℝ, (∀ i : ℕ, 0 ≤ h i) ∧ (∀ i : ℕ, i ∉ J → h i = 0) ∧
      (∃ i ∈ J, 0 < h i) ∧
      let M (i j : ℕ) := K i j * h j + K j i * h i - h (i+j) - h ((i-j)+(j-i))
      0 ≤ (∑ i ∈ J, ∑ j ∈ J, (K j i * h j * y i ^ 2 +
        (if i = j then M i j else min 0 (M i j)) * y i * y j))

-- Select a minimal nonempty subset closed under all triples i+j=k in the support.
theorem of_connected (K : ℕ → ℕ → ℝ)
    (nonneg : ∀ a b : ℕ, 0 < a → 0 < b → 0 ≤ K a b)
    (conn : ∀ J : Finset ℕ, 0 ∉ J → J.Nonempty →
    (∀ I : Finset ℕ, I ⊆ J → I.Nonempty →
      (∀ i ∈ J, ∀ j ∈ J, i+j ∈ J → (i ∈ I ↔ j ∈ I) ∧ (i ∈ I ↔ i+j ∈ I)) → I = J) →
      (∃ h : ℕ → ℝ, (∀ i : ℕ, 0 ≤ h i) ∧ (∀ i : ℕ, i ∉ J → h i = 0) ∧
      (∃ i ∈ J, 0 < h i) ∧
      ∀ z : ℕ → ℝ, (∀ i : ℕ, 0 ≤ z i) → (∀ i : ℕ, i ∉ J → z i = 0) →
      0 ≤ (∑ a ∈ J, ∑ b ∈ J, (K a b * (h a * z b ^ 2 + 2 * z a * z b * h b) -
        (h a * z b * z (a+b) + z a * h b * z (a+b) + z a * z b * h (a+b))))))
    (J : Finset ℕ) (hp : 0 ∉ J) (hn : J.Nonempty) :
    ∃ h : ℕ → ℝ, (∀ i : ℕ, 0 ≤ h i) ∧ (∀ i : ℕ, i ∉ J → h i = 0) ∧
      (∃ i ∈ J, 0 < h i) ∧
      ∀ z : ℕ → ℝ, (∀ i : ℕ, 0 ≤ z i) → (∀ i : ℕ, i ∉ J → z i = 0) →
      0 ≤ (∑ a ∈ J, ∑ b ∈ J, (K a b * (h a * z b ^ 2 + 2 * z a * z b * h b) -
        (h a * z b * z (a+b) + z a * h b * z (a+b) + z a * z b * h (a+b)))) := by
  classical
  let closed (I : Finset ℕ) : Prop :=
    ∀ i ∈ J, ∀ j ∈ J, i+j ∈ J → (i ∈ I ↔ j ∈ I) ∧ (i ∈ I ↔ i+j ∈ I)
  have candidate : ∃ n, ∃ I : Finset ℕ, I.card = n ∧ I ⊆ J ∧ I.Nonempty ∧ closed I := by
    exact ⟨J.card, J, rfl, subset_rfl, hn, fun i hi j hj hs => ⟨⟨fun _ => hj, fun _ => hi⟩,
      ⟨fun _ => hs, fun _ => hi⟩⟩⟩
  obtain ⟨I, hcard, hIJ, hI, hclosed⟩ := Nat.find_spec candidate
  have connected (L : Finset ℕ) (hLI : L ⊆ I) (hL : L.Nonempty)
      (hLc : ∀ i ∈ I, ∀ j ∈ I, i+j ∈ I → (i ∈ L ↔ j ∈ L) ∧ (i ∈ L ↔ i+j ∈ L)) :
      L = I := by
    have hLJ : closed L := by
      intro i hi j hj hs
      obtain ⟨hij, his⟩ := hclosed i hi j hj hs
      by_cases hiI : i ∈ I
      · exact hLc i hiI j (hij.mp hiI) (his.mp hiI)
      · have hiL : i ∉ L := fun h => hiI (hLI h)
        have hjL : j ∉ L := fun h => hiI (hij.mpr (hLI h))
        have hsL : i+j ∉ L := fun h => hiI (his.mpr (hLI h))
        simp only [hiL, hjL, hsL, iff_self, and_self]
    have hmin : I.card ≤ L.card := by
      rw [hcard]
      exact Nat.find_min' candidate ⟨L, rfl, hLI.trans hIJ, hL, hLJ⟩
    exact eq_of_subset_of_card_le hLI hmin
  obtain ⟨h, hh, h0, ⟨i, hi, hhi⟩, good⟩ := conn I (fun h => hp (hIJ h)) hI connected
  refine ⟨h, hh, (fun i hi => h0 i (fun h => hi (hIJ h))), ⟨i, hIJ hi, hhi⟩, ?_⟩
  intro z hz z0
  let y (n : ℕ) : ℝ := if n ∈ I then z n else 0
  have hy (n : ℕ) : 0 ≤ y n := by
    by_cases hn : n ∈ I
    · simpa only [y, if_pos hn] using hz n
    · simp only [y, if_neg hn, le_refl]
  have hy0 (n : ℕ) (hn : n ∉ I) : y n = 0 := if_neg hn
  let f (u : ℕ → ℝ) (a b : ℕ) : ℝ :=
    K a b * (h a * u b ^ 2 + 2 * u a * u b * h b) -
      (h a * u b * u (a+b) + u a * h b * u (a+b) + u a * u b * h (a+b))
  have inner : 0 ≤ ∑ a ∈ I, ∑ b ∈ I, f z a b := by
    refine (good y hy hy0).trans_eq ?_
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    have hs : y (a+b) = z (a+b) := by
      by_cases hab : a+b ∈ J
      · exact if_pos ((hclosed a (hIJ ha) b (hIJ hb) hab).2.mp ha)
      · exact (hy0 _ (fun h => hab (hIJ h))).trans (z0 _ hab).symm
    exact show f y a b = f z a b by
      dsimp only [f]
      rw [show y a = z a from if_pos ha, show y b = z b from if_pos hb, hs]
  have mixed (a b : ℕ) (ha : a ∈ J) (hb : b ∈ J) (hout : a ∉ I ∨ b ∉ I) :
      0 ≤ f z a b := by
    have cancel : h a * z b * z (a+b) + z a * h b * z (a+b) +
        z a * z b * h (a+b) = 0 := by
      by_cases hs : a+b ∈ J
      · obtain ⟨hab, has⟩ := hclosed a ha b hb hs
        have haI : a ∉ I := fun h => hout.elim (fun k => k h) (fun k => k (hab.mp h))
        have hbI : b ∉ I := fun h => haI (hab.mpr h)
        have hsI : a+b ∉ I := fun h => haI (has.mpr h)
        simp [h0 a haI, h0 b hbI, h0 (a+b) hsI]
      · have hsI : a+b ∉ I := fun h => hs (hIJ h)
        simp [z0 (a+b) hs, h0 (a+b) hsI]
    have hK := nonneg a b (Nat.pos_of_ne_zero fun e => hp (e ▸ ha))
      (Nat.pos_of_ne_zero fun e => hp (e ▸ hb))
    have hha := hh a
    have hhb := hh b
    have hza := hz a
    have hzb := hz b
    dsimp only [f]
    rw [cancel, sub_zero]
    positivity
  change 0 ≤ ∑ a ∈ J, ∑ b ∈ J, f z a b
  calc
    0 ≤ ∑ a ∈ I, ∑ b ∈ I, f z a b := inner
    _ ≤ ∑ a ∈ I, ∑ b ∈ J, f z a b := sum_le_sum fun a ha =>
      sum_le_sum_of_subset_of_nonneg hIJ fun b hb hbI => mixed a b (hIJ ha) hb (Or.inr hbI)
    _ ≤ ∑ a ∈ J, ∑ b ∈ J, f z a b := sum_le_sum_of_subset_of_nonneg hIJ fun a ha haI =>
      sum_nonneg fun b hb => mixed a b ha hb (Or.inl haI)

-- Pull the support back along multiplication by its greatest common divisor.
theorem of_primitive (K : ℕ → ℕ → ℝ)
    (scale : ∀ d : ℕ, 0 < d → ∀ a b : ℕ, 0 < a → 0 < b → K (d*a) (d*b) = K a b)
    (prim : ∀ J : Finset ℕ, 0 ∉ J → J.Nonempty →
    (∀ I : Finset ℕ, I ⊆ J → I.Nonempty →
      (∀ i ∈ J, ∀ j ∈ J, i+j ∈ J → (i ∈ I ↔ j ∈ I) ∧ (i ∈ I ↔ i+j ∈ I)) → I = J) → (∀ e : ℕ, (∀ i ∈ J, e ∣ i) → e = 1) →
      (∃ h : ℕ → ℝ, (∀ i : ℕ, 0 ≤ h i) ∧ (∀ i : ℕ, i ∉ J → h i = 0) ∧
      (∃ i ∈ J, 0 < h i) ∧
      ∀ z : ℕ → ℝ, (∀ i : ℕ, 0 ≤ z i) → (∀ i : ℕ, i ∉ J → z i = 0) →
      0 ≤ (∑ a ∈ J, ∑ b ∈ J, (K a b * (h a * z b ^ 2 + 2 * z a * z b * h b) -
        (h a * z b * z (a+b) + z a * h b * z (a+b) + z a * z b * h (a+b))))))
    (J : Finset ℕ) (hp : 0 ∉ J) (hn : J.Nonempty)
    (connected : ∀ I : Finset ℕ, I ⊆ J → I.Nonempty →
      (∀ i ∈ J, ∀ j ∈ J, i+j ∈ J → (i ∈ I ↔ j ∈ I) ∧ (i ∈ I ↔ i+j ∈ I)) → I = J) :
    ∃ h : ℕ → ℝ, (∀ i : ℕ, 0 ≤ h i) ∧ (∀ i : ℕ, i ∉ J → h i = 0) ∧
      (∃ i ∈ J, 0 < h i) ∧
      ∀ z : ℕ → ℝ, (∀ i : ℕ, 0 ≤ z i) → (∀ i : ℕ, i ∉ J → z i = 0) →
      0 ≤ (∑ a ∈ J, ∑ b ∈ J, (K a b * (h a * z b ^ 2 + 2 * z a * z b * h b) -
        (h a * z b * z (a+b) + z a * h b * z (a+b) + z a * z b * h (a+b)))) := by
  let d := J.gcd id
  have hd : 0 < d := by
    refine Nat.pos_of_ne_zero ?_
    intro hd0
    obtain ⟨i, hi⟩ := hn
    have hz : i = 0 := Finset.gcd_eq_zero_iff.mp hd0 i hi
    exact hp (hz ▸ hi)
  have hdvd (i : ℕ) (hi : i ∈ J) : d ∣ i := Finset.gcd_dvd hi
  let e : ℕ ↪ ℕ := ⟨fun n => d * n, fun _ _ hn => Nat.eq_of_mul_eq_mul_left hd hn⟩
  let L := J.image (fun i => i / d)
  have hdiv (i : ℕ) (hi : i ∈ J) : e (i / d) = i := by
    change d * (i / d) = i
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel (hdvd i hi)
  have he_add (a b : ℕ) : e (a + b) = e a + e b := Nat.mul_add d a b
  have hJ : L.map e = J := by
    ext i
    constructor
    · intro hi
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hi
      obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
      rwa [hdiv b hb]
    · intro hi
      exact mem_map.mpr ⟨i / d, mem_image_of_mem _ hi, hdiv i hi⟩
  have he_mem (a : ℕ) : e a ∈ J ↔ a ∈ L := by rw [← hJ, mem_map']
  have hpL : 0 ∉ L := by
    intro h0
    have he0 : e 0 = 0 := Nat.mul_zero d
    exact hp (he0 ▸ (he_mem 0).mpr h0)
  have hnL : L.Nonempty := hn.image _
  have hprimitive (q : ℕ) (hq : ∀ a ∈ L, q ∣ a) : q = 1 := by
    have hqd : d * q ∣ d := by
      refine Finset.dvd_gcd fun i hi => ?_
      have hmul := Nat.mul_dvd_mul_left d (hq (i / d) (mem_image_of_mem _ hi))
      change d * q ∣ e (i / d) at hmul
      exact (hdiv i hi) ▸ hmul
    obtain ⟨k, hk⟩ := hqd
    have hq1 : 1 = q * k := Nat.eq_of_mul_eq_mul_left hd (by simpa [Nat.mul_assoc] using hk)
    exact Nat.dvd_one.mp ⟨k, hq1⟩
  have hconnected (I : Finset ℕ) (hIL : I ⊆ L) (hnI : I.Nonempty)
      (hc : ∀ a ∈ L, ∀ b ∈ L, a+b ∈ L →
        (a ∈ I ↔ b ∈ I) ∧ (a ∈ I ↔ a+b ∈ I)) : I = L := by
    apply map_injective e
    rw [hJ]
    refine connected (I.map e) (hJ ▸ map_subset_map.mpr hIL) hnI.map ?_
    intro i hi j hj hij
    rw [← hJ] at hi hj
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hi
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hj
    rw [← he_add] at hij ⊢
    simpa only [mem_map'] using hc a ha b hb ((he_mem (a+b)).mp hij)
  obtain ⟨h, hh, h0, ⟨a, ha, hpa⟩, hcert⟩ := prim L hpL hnL hconnected hprimitive
  let g (i : ℕ) := if i ∈ J then h (i / d) else 0
  have hg (a : ℕ) : g (e a) = h a := by
    by_cases ha : a ∈ L
    · change (if e a ∈ J then h (e a / d) else 0) = h a
      rw [if_pos ((he_mem a).mpr ha)]
      exact congrArg h (Nat.mul_div_cancel_left a hd)
    · exact (if_neg (fun he => ha ((he_mem a).mp he))).trans (h0 a ha).symm
  refine ⟨g, fun i => ?_, fun i hi => if_neg hi, ⟨e a, (he_mem a).mpr ha, ?_⟩, ?_⟩
  · by_cases hi : i ∈ J <;> simp [g, hi, hh]
  · rwa [hg]
  · intro z hz z0
    let v (a : ℕ) := z (e a)
    have hv0 (a : ℕ) (ha : a ∉ L) : v a = 0 :=
      z0 (e a) (fun he => ha ((he_mem a).mp he))
    refine (hcert v (fun a => hz (e a)) hv0).trans_eq ?_
    rw [← hJ]
    simp only [sum_map, ← he_add, hg]
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    have hap : 0 < a := Nat.pos_of_ne_zero (fun he => hpL (he ▸ ha))
    have hbp : 0 < b := Nat.pos_of_ne_zero (fun he => hpL (he ▸ hb))
    have hK : K (e a) (e b) = K a b := scale d hd a b hap hbp
    rw [hK]

lemma peng_kernel_scale :
  let w (n : ℕ) : ℝ := (n : ℝ) ^ (5/3 : ℝ)
  let K : ℕ → ℕ → ℝ := fun a b =>
    (2 * (b : ℝ)^3 - (b : ℝ)^3 * w b / w (a+b) -
      (if a < b then ((b-a : ℕ) : ℝ)^3 * w b / w (b-a) else 0)) /
    (2 * (a : ℝ) * (b : ℝ)^2)
  ∀ d : ℕ, 0 < d → ∀ a b : ℕ, 0 < a → 0 < b → K (d*a) (d*b) = K a b := by
  intro w K d hd a b _ _
  have dw : 0 < w d := by dsimp [w]; positivity
  have dp : 0 < (d : ℝ) := by exact_mod_cast hd
  have hw (i : ℕ) : w (d*i) = w d * w i := by
    dsimp only [w]
    rw [Nat.cast_mul, Real.mul_rpow dp.le (Nat.cast_nonneg _)]
  have cancel (x y z : ℝ) :
      ((d:ℝ) * x)^3 * (w d * y) / (w d * z) = (d:ℝ)^3 * (x^3 * y / z) := by
    rw [mul_pow, mul_mul_mul_comm, mul_comm ((d:ℝ)^3) (w d), mul_assoc,
        mul_div_mul_left _ _ dw.ne', mul_div_assoc]
  have diff :
      (if d*a < d*b then ((d*b-d*a : ℕ) : ℝ)^3 * w (d*b) / w (d*b-d*a) else 0) =
      (d:ℝ)^3 * (if a < b then ((b-a : ℕ) : ℝ)^3 * w b / w (b-a) else 0) := by
    simp only [Nat.mul_lt_mul_left hd, ← Nat.mul_sub]
    split
    · rw [Nat.cast_mul, hw, hw, cancel]
    · rw [mul_zero]
  dsimp only [K]
  rw [diff, ← Nat.mul_add, hw, hw, Nat.cast_mul d b, Nat.cast_mul d a, cancel]
  rw [show 2*((d:ℝ)*b)^3 = (d:ℝ)^3 * (2 * (b:ℝ)^3) by ring,
    show 2*((d:ℝ)*a)*((d:ℝ)*b)^2 = (d:ℝ)^3 * (2*(a:ℝ)*b^2) by ring,
    ← mul_sub, ← mul_sub, mul_div_mul_left _ _ (pow_ne_zero 3 dp.ne')]

-- Collect the two input slots of the convolution into an absolute difference.
lemma derivative_matrix (K : ℕ → ℕ → ℝ) (J : Finset ℕ) (hp : 0 ∉ J)
    (h z : ℕ → ℝ) (h0 : ∀ i : ℕ, i ∉ J → h i = 0) (z0 : ∀ i : ℕ, i ∉ J → z i = 0) :
    (∑ a ∈ J, ∑ b ∈ J, (K a b * (h a * z b ^ 2 + 2 * z a * z b * h b) -
        (h a * z b * z (a+b) + z a * h b * z (a+b) + z a * z b * h (a+b)))) =
      (∑ i ∈ J, ∑ j ∈ J, (K j i * h j * z i ^ 2 +
       (K i j * h j + K j i * h i - h (i+j) - h ((i-j)+(j-i))) * z i * z j)) := by
  have diag :
      (∑ a ∈ J, ∑ b ∈ J, K a b * h a * z b ^ 2) =
        ∑ i ∈ J, ∑ j ∈ J, K j i * h j * z i ^ 2 := sum_comm
  have cross :
      (∑ a ∈ J, ∑ b ∈ J, K a b * (2 * z a * z b * h b)) =
        ∑ a ∈ J, ∑ b ∈ J, (K a b * h b + K b a * h a) * z a * z b := by
    calc
      _ = (∑ a ∈ J, ∑ b ∈ J, K a b * h b * z a * z b) +
          (∑ a ∈ J, ∑ b ∈ J, K a b * h b * z a * z b) := by
        simp only [← sum_add_distrib]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
      _ = _ := by
        conv_lhs =>
          arg 2
          rw [sum_comm]
        simp only [← sum_add_distrib]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  calc
    _ = (∑ a ∈ J, ∑ b ∈ J, K a b * h a * z b ^ 2) +
        (∑ a ∈ J, ∑ b ∈ J, K a b * (2 * z a * z b * h b)) -
        (∑ a ∈ J, ∑ b ∈ J, (h a * z b * z (a+b) + z a * h b * z (a+b))) -
        (∑ a ∈ J, ∑ b ∈ J, z a * z b * h (a+b)) := by
      simp only [← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    _ = _ := by
      rw [diag, cross, rows_difference J h z h0 z0 hp]
      simp only [← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      ring

lemma derivative_axes (K : ℕ → ℕ → ℝ) (J : Finset ℕ)
    (h z : ℕ → ℝ) (h0 : ∀ i : ℕ, i ∉ J → h i = 0) :
    let e (l : J) := fun (n : ℕ) => if l.val = n then (1:ℝ) else 0
    (∑ l : J, h l * (∑ a ∈ J, ∑ b ∈ J, (K a b * (e l a * z b ^ 2 + 2 * z a * z b * e l b) -
        (e l a * z b * z (a+b) + z a * e l b * z (a+b) + z a * z b * e l (a+b))))) = (∑ a ∈ J, ∑ b ∈ J, (K a b * (h a * z b ^ 2 + 2 * z a * z b * h b) -
        (h a * z b * z (a+b) + z a * h b * z (a+b) + z a * z b * h (a+b)))) := by
  intro e
  have coord (n : ℕ) : (∑ l : J, h l * e l n) = h n := by
    by_cases hn : n ∈ J
    · rw [sum_eq_single (⟨n, hn⟩ : J)]
      · simp [e]
      · intro l _ hl
        have ne : l.val ≠ n := fun hln => hl (Subtype.ext hln)
        simp [e, ne]
      · simp
    · have ne : ∀ l : J, l.val ≠ n := fun l hl => hn (hl ▸ l.property)
      simp [e, ne, h0 n hn]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  let f := K a b * z b ^ 2 - z b * z (a+b)
  let g := K a b * (2 * z a * z b) - z a * z (a+b)
  calc
    _ = (∑ l : J, h l * e l a) * f + (∑ l : J, h l * e l b) * g -
        (∑ l : J, h l * e l (a+b)) * (z a * z b) := by
      simp only [sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun l _ => ?_
      dsimp [f, g]
      ring
    _ = _ := by
      rw [coord, coord, coord]
      dsimp [f, g]
      ring

-- Bound mixed moments by products of root mean square values.
lemma covariance_bound {m : ℕ} (w : Fin m → ℝ) (z : Fin m → ℕ → ℝ)
    (hw : ∀ a, 0 ≤ w a) (i j : ℕ) :
    ∑ a, w a * z a i * z a j ≤ Real.sqrt (∑ a, w a * z a i ^ 2) *
      Real.sqrt (∑ a, w a * z a j ^ 2) := by
  have row (i : ℕ) :
      (∑ a, (Real.sqrt (w a) * z a i) ^ 2) = ∑ a, w a * z a i ^ 2 := by
    refine sum_congr rfl fun a _ => ?_
    rw [mul_pow, Real.sq_sqrt (hw a)]
  rw [← row i, ← row j]
  refine le_trans ?_ (Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun a => Real.sqrt (w a) * z a i) (fun a => Real.sqrt (w a) * z a j))
  refine le_of_eq (sum_congr rfl fun a _ => ?_)
  calc
    _ = Real.sqrt (w a) ^ 2 * z a i * z a j := by rw [Real.sq_sqrt (hw a)]
    _ = _ := by ring

lemma pair_comparison {m : ℕ} (w : Fin m → ℝ) (z : Fin m → ℕ → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hz : ∀ a n, 0 ≤ z a n)
    (i j : ℕ) (A B : ℝ) :
    let y (n : ℕ) := Real.sqrt (∑ a, w a * z a n ^ 2)
    A * y i ^ 2 + (if i = j then B else min 0 B) * y i * y j ≤
      ∑ a, w a * (A * z a i ^ 2 + B * z a i * z a j) := by
  intro y
  have sq (n : ℕ) : y n ^ 2 = ∑ a, w a * z a n ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun a _ => mul_nonneg (hw a) (sq_nonneg _))
  have bd : (if i = j then B else min 0 B) * y i * y j ≤
      B * ∑ a, w a * z a i * z a j := by
    rw [mul_assoc]
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, ← pow_two, sq i]
      refine le_of_eq (congrArg (B * ·) (sum_congr rfl fun a _ => ?_))
      ring
    · rw [if_neg hij]
      exact (mul_le_mul_of_nonpos_left (covariance_bound w z hw i j) (min_le_left 0 B)).trans
        (mul_le_mul_of_nonneg_right (min_le_right 0 B) (sum_nonneg fun a _ =>
          mul_nonneg (mul_nonneg (hw a) (hz a i)) (hz a j)))
  refine (add_le_add (le_refl _) bd).trans_eq ?_
  rw [sq i, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => by ring

lemma mixture_comparison (K : ℕ → ℕ → ℝ) (J : Finset ℕ) (hp : 0 ∉ J)
    (h : ℕ → ℝ) (h0 : ∀ i : ℕ, i ∉ J → h i = 0)
    {m : ℕ} (w : Fin m → ℝ) (z : Fin m → ℕ → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hz : ∀ a n, 0 ≤ z a n)
    (z0 : ∀ a n, n ∉ J → z a n = 0) :
    let y (n : ℕ) := Real.sqrt (∑ a, w a * z a n ^ 2)
    let M (i j : ℕ) := K i j * h j + K j i * h i - h (i+j) - h ((i-j)+(j-i))
    (∑ i ∈ J, ∑ j ∈ J, (K j i * h j * y i ^ 2 +
        (if i = j then M i j else min 0 (M i j)) * y i * y j)) ≤
       ∑ r, w r * (∑ a ∈ J, ∑ b ∈ J, (K a b * (h a * z r b ^ 2 + 2 * z r a * z r b * h b) -
        (h a * z r b * z r (a+b) + z r a * h b * z r (a+b) + z r a * z r b * h (a+b)))) := by
  intro y M
  have decomp (r : Fin m) := derivative_matrix K J hp h (z r) h0 (z0 r)
  simp_rw [decomp, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_le_sum fun j _ => pair_comparison w z hw hz i j (K j i * h j) (M i j)

-- Separate the convex hull of the derivative vectors from the negative orthant.
theorem orthant_alternative {ι X : Type} [Fintype ι] [DecidableEq ι]
    (A : X → ι → ℝ) (zero : ∃ x, A x = 0)
    (good : ∀ v ∈ convexHull ℝ (Set.range A), ∃ i, 0 ≤ v i) :
    ∃ h : ι → ℝ, (∀ i, 0 ≤ h i) ∧ (∃ i, 0 < h i) ∧
      ∀ x, 0 ≤ ∑ i, h i * A x i := by
  let s : Set (ι → ℝ) := Set.pi Set.univ (fun _ => Set.Iio 0)
  have hs_convex : Convex ℝ s := convex_pi fun _ _ => convex_Iio _
  have hs_open : IsOpen s := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Iio
  have hdisj : Disjoint s (convexHull ℝ (Set.range A)) := by
    refine Set.disjoint_left.mpr ?_
    intro v hv hgood
    obtain ⟨i, hi⟩ := good v hgood
    exact (hv i (Set.mem_univ i)).not_ge hi
  obtain ⟨f, u, hf_s, hf_convex⟩ :=
    geometric_hahn_banach_open hs_convex hs_open (convex_convexHull ℝ _) hdisj
  obtain ⟨x₀, hx₀⟩ := zero
  have hA (x : X) : A x ∈ convexHull ℝ (Set.range A) :=
    subset_convexHull ℝ _ (Set.mem_range_self x)
  have hu_le : u ≤ 0 := by simpa [hx₀] using hf_convex (A x₀) (hA x₀)
  let d : ι → ℝ := fun _ => -1
  have hd : d ∈ s := by
    intro i hi
    change (-1 : ℝ) < 0
    exact neg_lt_zero.mpr one_pos
  have hfd : f d < 0 := (hf_s d hd).trans_le hu_le
  let h (i : ι) : ℝ := f (Pi.single i 1)
  have hf_as_sum (v : ι → ℝ) : f v = ∑ i, h i * v i := by
    calc
      f v = f (∑ i, Pi.single i (v i)) := congrArg f (LinearMap.sum_single_apply (fun _ : ι => ℝ) v).symm
      _ = ∑ i, f (Pi.single i (v i)) := map_sum f _ _
      _ = ∑ i, h i * v i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hsingle : Pi.single i (v i) = v i • Pi.single i (1 : ℝ) := by
          simpa only [smul_eq_mul, mul_one] using Pi.single_smul' i (v i) (1 : ℝ)
        rw [hsingle, map_smul, smul_eq_mul, mul_comm]
  have hh : ∀ i, 0 ≤ h i := by
    intro i
    by_contra! hi
    let t := f d / h i
    have ht : 0 < t := div_pos_of_neg_of_neg hfd hi
    have ht_s : d - t • Pi.single i (1 : ℝ) ∈ s := by
      intro j hj
      change (-1 : ℝ) - t * Pi.single (M := fun _ => ℝ) i 1 j < 0
      by_cases hij : j = i
      · subst j
        simp only [Pi.single_eq_same, mul_one]
        linarith
      · simp [Pi.single_eq_of_ne hij]
    have ht_lt := (hf_s _ ht_s).trans_le hu_le
    rw [map_sub, map_smul, smul_eq_mul] at ht_lt
    change f d - t * h i < 0 at ht_lt
    dsimp [t] at ht_lt
    rw [div_mul_cancel₀ _ (ne_of_lt hi), sub_self] at ht_lt
    exact (lt_irrefl 0) ht_lt
  have hh_pos : ∃ i, 0 < h i := by
    by_contra! hn
    have hz (i : ι) : h i = 0 := le_antisymm (hn i) (hh i)
    rw [hf_as_sum] at hfd
    simp [hz] at hfd
  have hu_ge : 0 ≤ u := by
    by_contra! hu
    let t := (u / 2) / f d
    have ht : 0 < t := div_pos_of_neg_of_neg (div_neg_of_neg_of_pos hu (by norm_num)) hfd
    have ht_s : t • d ∈ s := by
      intro i hi
      change t * (-1 : ℝ) < 0
      exact mul_neg_of_pos_of_neg ht (neg_lt_zero.mpr one_pos)
    have ht_lt := hf_s _ ht_s
    rw [map_smul, smul_eq_mul] at ht_lt
    dsimp [t] at ht_lt
    rw [div_mul_cancel₀ _ (ne_of_lt hfd)] at ht_lt
    linarith
  refine ⟨h, hh, hh_pos, fun x => ?_⟩
  rw [← hf_as_sum]
  exact hu_ge.trans (hf_convex (A x) (hA x))

theorem exists_fin_combination_of_mem_convexHull_range {ι X : Type}
    (A : X → ι → ℝ) {v : ι → ℝ} (hv : v ∈ convexHull ℝ (Set.range A)) :
    ∃ (m : ℕ) (x : Fin m → X) (w : Fin m → ℝ), (∀ a, 0 ≤ w a) ∧
      (∑ a, w a = 1) ∧ ∀ i, v i = ∑ a, w a * A (x a) i := by
  classical
  obtain ⟨α, hα, w, z, hw, hw_sum, hz, hz_sum⟩ := mem_convexHull_iff_exists_fintype.mp hv
  let : Fintype α := hα
  choose x hx using hz
  let e := (Fintype.equivFin α).symm
  refine ⟨Fintype.card α, x ∘ e, w ∘ e, fun a => hw (e a), ?_, ?_⟩
  · exact (e.sum_comp w).trans hw_sum
  · intro i
    have hi := congrFun hz_sum i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hx] at hi
    change v i = ∑ a, w (e a) * A (x (e a)) i
    exact hi.symm.trans (e.sum_comp (fun a => w a * A (x a) i)).symm

lemma test_mixtures_strict (K : ℕ → ℕ → ℝ) (J : Finset ℕ) (hp : 0 ∉ J)
    (suff : ∀ y : ℕ → ℝ, (∀ i ∈ J, 0 < y i) → (∀ i, i ∉ J → y i = 0) →
     ∃ h : ℕ → ℝ, (∀ i : ℕ, 0 ≤ h i) ∧ (∀ i : ℕ, i ∉ J → h i = 0) ∧
      (∃ i ∈ J, 0 < h i) ∧
      let M (i j : ℕ) := K i j * h j + K j i * h i - h (i+j) - h ((i-j)+(j-i))
      0 ≤ (∑ i ∈ J, ∑ j ∈ J, (K j i * h j * y i ^ 2 +
        (if i = j then M i j else min 0 (M i j)) * y i * y j)))
    {m : ℕ} (w : Fin m → ℝ) (z : Fin m → ℕ → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hz : ∀ a n, 0 ≤ z a n)
    (z0 : ∀ a n, n ∉ J → z a n = 0)
    (hpos : ∀ i ∈ J, 0 < ∑ r, w r * z r i ^ 2) :
    let e (l : J) := fun (n : ℕ) => if l.val = n then (1:ℝ) else 0
    ∃ l : J, 0 ≤ ∑ r, w r * (∑ a ∈ J, ∑ b ∈ J, (K a b * (e l a * z r b ^ 2 + 2 * z r a * z r b * e l b) -
        (e l a * z r b * z r (a+b) + z r a * e l b * z r (a+b) + z r a * z r b * e l (a+b)))) := by
  intro e
  let y (n : ℕ) := Real.sqrt (∑ a, w a * z a n ^ 2)
  have hy (n : ℕ) (hn : n ∈ J) : 0 < y n := Real.sqrt_pos.2 (hpos n hn)
  have hy0 (n : ℕ) (hn : n ∉ J) : y n = 0 := by
    simp [y, fun a => z0 a n hn]
  obtain ⟨h, hh, h0, ⟨i, hi, hit⟩, good⟩ := suff y hy hy0
  have med := good.trans (mixture_comparison K J hp h h0 w z hw hz z0)
  have axes (r : Fin m) := derivative_axes K J h (z r) h0
  let V (l : J) := ∑ r, w r * (∑ a ∈ J, ∑ b ∈ J, (K a b * (e l a * z r b ^ 2 + 2 * z r a * z r b * e l b) -
        (e l a * z r b * z r (a+b) + z r a * e l b * z r (a+b) + z r a * z r b * e l (a+b))))
  have nneg : 0 ≤ ∑ l : J, h l * V l := by
    simp only [V, mul_sum (s := (univ : Finset (Fin m)))]
    rw [sum_comm]
    refine med.trans_eq ?_
    refine sum_congr rfl fun r _ => ?_
    rw [← axes r, mul_sum]
    exact sum_congr rfl fun l _ => mul_left_comm _ _ _
  change ∃ l : J, 0 ≤ V l
  by_contra! hneg
  refine (not_lt_of_ge nneg) (sum_neg' ?_ ?_)
  · exact fun l _ => mul_nonpos_of_nonneg_of_nonpos (hh l) (hneg l).le
  · exact ⟨⟨i, hi⟩, mem_univ _, mul_neg_of_pos_of_neg hit (hneg _)⟩

-- A single positive test profile may be added to any strict counterexample.
theorem choose_once_strict (K : ℕ → ℕ → ℝ) (J : Finset ℕ) (hp : 0 ∉ J)
    (suff : ∀ y : ℕ → ℝ, (∀ i ∈ J, 0 < y i) → (∀ i, i ∉ J → y i = 0) →
     ∃ h : ℕ → ℝ, (∀ i : ℕ, 0 ≤ h i) ∧ (∀ i : ℕ, i ∉ J → h i = 0) ∧
      (∃ i ∈ J, 0 < h i) ∧
      let M (i j : ℕ) := K i j * h j + K j i * h i - h (i+j) - h ((i-j)+(j-i))
      0 ≤ (∑ i ∈ J, ∑ j ∈ J, (K j i * h j * y i ^ 2 +
        (if i = j then M i j else min 0 (M i j)) * y i * y j))) :
    ∃ h : ℕ → ℝ, (∀ i : ℕ, 0 ≤ h i) ∧ (∀ i : ℕ, i ∉ J → h i = 0) ∧
      (∃ i ∈ J, 0 < h i) ∧
      ∀ z : ℕ → ℝ, (∀ i : ℕ, 0 ≤ z i) → (∀ i : ℕ, i ∉ J → z i = 0) →
      0 ≤ (∑ a ∈ J, ∑ b ∈ J, (K a b * (h a * z b ^ 2 + 2 * z a * z b * h b) -
        (h a * z b * z (a+b) + z a * h b * z (a+b) + z a * z b * h (a+b)))) := by
  let X := {z : ℕ → ℝ // (∀ i, 0 ≤ z i) ∧ (∀ i, i ∉ J → z i = 0)}
  let e (l : J) := fun (n : ℕ) => if l.val = n then (1:ℝ) else 0
  let A (x : X) (l : J) : ℝ :=
    let z := x.val
    (∑ a ∈ J, ∑ b ∈ J, (K a b * (e l a * z b ^ 2 + 2 * z a * z b * e l b) -
        (e l a * z b * z (a+b) + z a * e l b * z (a+b) + z a * z b * e l (a+b))))
  have zero : ∃ x, A x = 0 := by
    refine ⟨⟨fun _ => 0, fun _ => le_rfl, fun _ _ => rfl⟩, ?_⟩
    funext l
    simp [A]
  have good : ∀ v ∈ convexHull ℝ (Set.range A), ∃ i, 0 ≤ v i := by
    intro v hv
    by_contra! hn
    obtain ⟨m, x, w, hw, _, hvw⟩ := exists_fin_combination_of_mem_convexHull_range A hv
    let p : X := ⟨fun i => if i ∈ J then 1 else 0,
      fun i => by by_cases hi : i ∈ J <;> simp [hi], fun i hi => if_neg hi⟩
    let c (l : J) := |A p l| / (-v l)
    have hc (l : J) : 0 ≤ c l :=
      div_nonneg (abs_nonneg _) (neg_nonneg.mpr (hn l).le)
    let d := 1 + ∑ l, c l
    have hd : 0 < d := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun l _ => hc l)
    have hneg (l : J) : A p l + d * v l < 0 := by
      have hs : c l ≤ ∑ k, c k := single_le_sum (fun k _ => hc k) (mem_univ l)
      have ht : c l < d := by dsimp only [d]; linarith only [hs]
      have hu : |A p l| < d * (-v l) := (div_lt_iff₀ (neg_pos.mpr (hn l))).mp ht
      rw [mul_neg] at hu
      linarith only [hu, le_abs_self (A p l)]
    -- A unit weight on p makes every diagonal positive. The factor d
    -- keeps the enlarged mixture negative in every coordinate.
    let w' : Fin (m+1) → ℝ := Fin.cons 1 (fun r => d * w r)
    let x' : Fin (m+1) → X := Fin.cons p x
    have hw' (r : Fin (m+1)) : 0 ≤ w' r := by
      refine Fin.cases ?_ (fun q => ?_) r
      · simp [w']
      · simpa only [w', Fin.cons_succ] using mul_nonneg hd.le (hw q)
    have hpos (i : ℕ) (hi : i ∈ J) : 0 < ∑ r, w' r * (x' r).val i ^ 2 := by
      rw [Fin.sum_univ_succ]
      simp only [w', x', Fin.cons_zero, Fin.cons_succ]
      change 0 < 1 * (if i ∈ J then (1 : ℝ) else 0) ^ 2 +
        ∑ r, (d * w r) * (x r).val i ^ 2
      rw [if_pos hi, one_pow, mul_one]
      exact add_pos_of_pos_of_nonneg zero_lt_one
        (sum_nonneg fun r _ => mul_nonneg (mul_nonneg hd.le (hw r)) (sq_nonneg _))
    obtain ⟨l, hl⟩ := test_mixtures_strict K J hp suff w' (fun r => (x' r).val) hw'
      (fun r => (x' r).property.1) (fun r => (x' r).property.2) hpos
    change 0 ≤ ∑ r, w' r * A (x' r) l at hl
    rw [Fin.sum_univ_succ] at hl
    simp only [w', x', Fin.cons_zero, Fin.cons_succ, one_mul, mul_assoc] at hl
    rw [← mul_sum, ← hvw l] at hl
    exact (not_le_of_gt (hneg l)) hl
  obtain ⟨g, hg, ⟨i, hi⟩, hgA⟩ := orthant_alternative A zero good
  let h (n : ℕ) := if hn : n ∈ J then g ⟨n, hn⟩ else 0
  have he (l : J) : h l = g l := by simp [h, l.property]
  have h0 (n : ℕ) (hn : n ∉ J) : h n = 0 := by simp [h, hn]
  refine ⟨h, ?_, h0, ⟨i, i.property, hi.trans_eq (he i).symm⟩, ?_⟩
  · intro n
    by_cases hn : n ∈ J
    · exact (hg ⟨n, hn⟩).trans_eq (he ⟨n, hn⟩).symm
    · exact le_of_eq (h0 n hn).symm
  · intro z hz z0
    have step := hgA ⟨z, hz, z0⟩
    rw [← derivative_axes K J h z h0]
    simp_rw [he]
    exact step

-- Pass from a positive row test vector u to arbitrary nonnegative inputs.
private lemma nonnegative_of_clipped_rows (J : Finset ℕ) (D M : ℕ → ℕ → ℝ)
    (hsymm : ∀ i j : ℕ, M i j = M j i)
    (u z : ℕ → ℝ) (hu : ∀ i ∈ J, 0 < u i) (hz : ∀ i, 0 ≤ z i)
    (rows : ∀ i ∈ J, 0 ≤ ∑ j ∈ J, (D i j * u i +
      (if i = j then M i j else min 0 (M i j)) * u j)) :
    0 ≤ ∑ i ∈ J, ∑ j ∈ J, (D i j * z i ^ 2 + M i j * z i * z j) := by
  let L (i j : ℕ) := if i = j then M i j else min 0 (M i j)
  have clipped :
      (∑ i ∈ J, ∑ j ∈ J, L i j * u j * (z i ^ 2 / u i)) ≤
        ∑ i ∈ J, ∑ j ∈ J, M i j * z i * z j := by
    apply rows_sum_pair_mono
    intro i hi j hj
    have hiu := hu i hi
    have hju := hu j hj
    by_cases hij : i = j
    · subst j
      simp only [L, if_pos rfl]
      apply le_of_eq
      field_simp
    · simp only [L, if_neg hij, if_neg (Ne.symm hij), ← hsymm i j]
      calc
        _ = min 0 (M i j) * (u j * (z i ^ 2 / u i) + u i * (z j ^ 2 / u j)) := by ring
        _ ≤ min 0 (M i j) * (2 * (z i * z j)) :=
          mul_le_mul_of_nonpos_left (rows_pair_bound (u i) (u j) (z i) (z j) hiu hju)
            (min_le_left _ _)
        _ ≤ M i j * (2 * (z i * z j)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _)
            (mul_nonneg (by norm_num) (mul_nonneg (hz i) (hz j)))
        _ = _ := by ring
  have weighted :
      0 ≤ ∑ i ∈ J, ∑ j ∈ J, (D i j * z i ^ 2 + L i j * u j * (z i ^ 2 / u i)) := by
    refine sum_nonneg fun i hi => ?_
    have hiu := hu i hi
    calc
      0 ≤ (∑ j ∈ J, (D i j * u i + L i j * u j)) * (z i ^ 2 / u i) :=
        mul_nonneg (rows i hi) (by positivity)
      _ = _ := by
        rw [sum_mul]
        refine sum_congr rfl fun j _ => ?_
        field_simp
  refine weighted.trans ?_
  simpa only [sum_add_distrib] using
    add_le_add (le_refl (∑ i ∈ J, ∑ j ∈ J, D i j * z i ^ 2)) clipped

-- Deleting indices costs at most their contribution to the diagonal sum.
lemma restricted_direction (K : ℕ → ℕ → ℝ) (J I : Finset ℕ) (hp : 0 ∉ J)
    (hne : J.Nonempty) (sub : J ⊆ I)
    (h u b : ℕ → ℝ) (hh : ∀ i, 0 ≤ h i) (hpos : ∀ i ∈ I, 0 < h i)
    (hu : ∀ i ∈ I, 0 < u i)
    (row : let M (i j : ℕ) := K i j * h j + K j i * h i - h (i+j) - h ((i-j)+(j-i))
      ∀ i ∈ I, b i * u i ≤ ∑ j ∈ I,
        (K j i * h j * u i + (if i = j then M i j else min 0 (M i j)) * u j))
    (holes : ∀ i ∈ J, (∑ j ∈ I \ J, K j i * h j) ≤ b i) :
    ∃ h : ℕ → ℝ, (∀ i : ℕ, 0 ≤ h i) ∧ (∀ i : ℕ, i ∉ J → h i = 0) ∧
      (∃ i ∈ J, 0 < h i) ∧
      ∀ z : ℕ → ℝ, (∀ i : ℕ, 0 ≤ z i) → (∀ i : ℕ, i ∉ J → z i = 0) →
      0 ≤ (∑ a ∈ J, ∑ b ∈ J, (K a b * (h a * z b ^ 2 + 2 * z a * z b * h b) -
        (h a * z b * z (a+b) + z a * h b * z (a+b) + z a * z b * h (a+b)))) := by
  let g (i : ℕ) := if i ∈ J then h i else 0
  have hg_in (i : ℕ) (hi : i ∈ J) : g i = h i := if_pos hi
  have hg_out (i : ℕ) (hi : i ∉ J) : g i = 0 := if_neg hi
  have hg_nonneg (i : ℕ) : 0 ≤ g i := by
    by_cases hi : i ∈ J
    · rw [hg_in i hi]
      exact hh i
    · rw [hg_out i hi]
  have hg_le (i : ℕ) : g i ≤ h i := by
    by_cases hi : i ∈ J
    · rw [hg_in i hi]
    · rw [hg_out i hi]
      exact hh i
  let M (w : ℕ → ℝ) (i j : ℕ) :=
    K i j * w j + K j i * w i - w (i+j) - w ((i-j)+(j-i))
  let L (w : ℕ → ℝ) (i j : ℕ) := if i = j then M w i j else min 0 (M w i j)
  let T (w : ℕ → ℝ) (i j : ℕ) := K j i * w j * u i + L w i j * u j
  have retained (i : ℕ) (hi : i ∈ J) (j : ℕ) (hj : j ∈ J) : T h i j ≤ T g i j := by
    have hm : M h i j ≤ M g i j := by
      dsimp only [M]
      rw [hg_in i hi, hg_in j hj]
      linarith only [hg_le (i+j), hg_le ((i-j)+(j-i))]
    have hl : L h i j ≤ L g i j := by
      by_cases hij : i = j
      · simpa only [L, if_pos hij] using hm
      · simpa only [L, if_neg hij] using min_le_min (le_refl 0) hm
    dsimp only [T]
    rw [hg_in j hj]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hl (hu j (sub hj)).le)
  have restricted_rows (i : ℕ) (hi : i ∈ J) : 0 ≤ ∑ j ∈ J, T g i j := by
    have missing : (∑ j ∈ I \ J, T h i j) ≤ b i * u i := by
      calc
        _ ≤ ∑ j ∈ I \ J, K j i * h j * u i := by
          refine sum_le_sum fun j hj => ?_
          obtain ⟨hjI, hjJ⟩ := mem_sdiff.mp hj
          have hij : i ≠ j := fun e => hjJ (e ▸ hi)
          have hl : L h i j ≤ 0 := by
            simpa only [L, if_neg hij] using min_le_left (0 : ℝ) (M h i j)
          dsimp only [T]
          exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hl (hu j hjI).le)
        _ = (∑ j ∈ I \ J, K j i * h j) * u i := by rw [sum_mul]
        _ ≤ b i * u i := mul_le_mul_of_nonneg_right (holes i hi) (hu i (sub hi)).le
    have full : b i * u i ≤ ∑ j ∈ I, T h i j := row i (sub hi)
    rw [← sum_sdiff sub] at full
    have kept : (∑ j ∈ J, T h i j) ≤ ∑ j ∈ J, T g i j := sum_le_sum (retained i hi)
    linarith only [missing, full, kept]
  have symm (i j : ℕ) : M g i j = M g j i := by
    dsimp [M]
    rw [Nat.add_comm j i, Nat.add_comm (j-i) (i-j)]
    ring
  obtain ⟨i, hi⟩ := hne
  refine ⟨g, hg_nonneg, hg_out, ⟨i, hi, (hg_in i hi).symm ▸ hpos i (sub hi)⟩, ?_⟩
  intro z hz z0
  rw [derivative_matrix K J hp g z hg_out z0]
  exact nonnegative_of_clipped_rows J (fun i j => K j i * g j) (M g) symm u z
    (fun j hj => hu j (sub hj)) hz restricted_rows

-- The quadratic bound for the graph reduces to cliques by merging nonneighbors.
private theorem quadratic_insert {α : Type*} [DecidableEq α] (C : Finset α)
    {i : α} (hi : i ∉ C) (W : α → α → ℝ) (z : α → ℝ)
    (hdiag : W i i = 0) (hsymm : ∀ j ∈ C, W j i = W i j) :
    ∑ a ∈ insert i C, ∑ b ∈ insert i C, W a b * z a * z b =
      (∑ a ∈ C, ∑ b ∈ C, W a b * z a * z b) +
        2 * z i * ∑ a ∈ C, W i a * z a := by
  simp_rw [Finset.sum_insert hi]
  simp only [hdiag, zero_mul, zero_add, Finset.sum_add_distrib]
  have hrow : (∑ a ∈ C, W i a * z i * z a) = (∑ a ∈ C, W i a * z a) * z i := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hcol : (∑ a ∈ C, W a i * z a * z i) = (∑ a ∈ C, W i a * z a) * z i := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a ha => by rw [hsymm a ha]
  rw [hrow, hcol]
  ring

theorem quadratic_le_of_clique_bounds {α : Type*} [DecidableEq α]
    (J : Finset α) (W : α → α → ℝ)
    (hdiag : ∀ i ∈ J, W i i = 0)
    (hsymm : ∀ i ∈ J, ∀ j ∈ J, W i j = W j i)
    (hclique : ∀ C ⊆ J, C.Nonempty →
      (∀ i ∈ C, ∀ j ∈ C, i ≠ j → W i j ≠ 0) →
      ∀ z : α → ℝ, (∀ i ∈ C, 0 ≤ z i) →
        ∑ i ∈ C, ∑ j ∈ C, W i j * z i * z j ≤ (∑ i ∈ C, z i) ^ 2 / 2)
    (z : α → ℝ) (hz : ∀ i ∈ J, 0 ≤ z i) :
    ∑ i ∈ J, ∑ j ∈ J, W i j * z i * z j ≤ (∑ i ∈ J, z i) ^ 2 / 2 := by
  suffices main : ∀ S ⊆ J, ∀ v : α → ℝ, (∀ i ∈ S, 0 ≤ v i) →
      ∑ i ∈ S, ∑ j ∈ S, W i j * v i * v j ≤ (∑ i ∈ S, v i) ^ 2 / 2 by
    exact main J (fun _ h => h) z hz
  intro S
  refine S.strongInductionOn ?_
  intro S ih hS v hv
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · simp
  by_cases hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≠ 0
  · exact hclique S hS hS_ne hc v hv
  push Not at hc
  obtain ⟨i, hi, j, hj, hij, hW⟩ := hc
  have merge (i j : α) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
      (hW : W i j = 0)
      (hR : (∑ a ∈ (S.erase i).erase j, W j a * v a) ≤
        ∑ a ∈ (S.erase i).erase j, W i a * v a) :
      ∑ a ∈ S, ∑ b ∈ S, W a b * v a * v b ≤ (∑ a ∈ S, v a) ^ 2 / 2 := by
    let C := (S.erase i).erase j
    have hiC : i ∉ C := by simp [C]
    have hjC : j ∉ C := by simp [C]
    have hiE : i ∈ S.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
    have hjE : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
    have he_i : insert i C = S.erase j := by
      dsimp [C]
      rw [Finset.erase_right_comm, Finset.insert_erase hiE]
    have he_j : insert j C = S.erase i := Finset.insert_erase hjE
    have hS' : insert i (insert j C) = S := he_j ▸ Finset.insert_erase hi
    have hi' : i ∉ insert j C := by simp [hij, hiC]
    have hC (k : α) (hk : k ∈ C) : k ∈ S :=
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)
    have hC' (k : α) (hk : k ∈ insert j C) : k ∈ S := by
      rw [he_j] at hk
      exact Finset.mem_of_mem_erase hk
    let u := Function.update v i (v i + v j)
    have hui : u i = v i + v j := Function.update_self i _ _
    have huC (k : α) (hk : k ∈ C) : u k = v k := by
      have hne : k ≠ i := fun he => hiC (he ▸ hk)
      exact Function.update_of_ne hne _ _
    have hu (k : α) (hk : k ∈ S.erase j) : 0 ≤ u k := by
      rw [← he_i, Finset.mem_insert] at hk
      rcases hk with hk | hk
      · rw [hk, hui]
        exact add_nonneg (hv i hi) (hv j hj)
      · rw [huC k hk]
        exact hv k (hC k hk)
    have hbound := ih (S.erase j) (Finset.erase_ssubset hj)
      (fun _ hk => hS (Finset.mem_of_mem_erase hk)) u hu
    have hsameQ : (∑ a ∈ C, ∑ b ∈ C, W a b * u a * u b) =
        ∑ a ∈ C, ∑ b ∈ C, W a b * v a * v b := by
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
      rw [huC a ha, huC b hb]
    have hsameRow : (∑ a ∈ C, W i a * u a) = ∑ a ∈ C, W i a * v a :=
      Finset.sum_congr rfl fun a ha => by rw [huC a ha]
    have hsameSum : (∑ a ∈ C, u a) = ∑ a ∈ C, v a := Finset.sum_congr rfl huC
    have hsymm_i (k : α) (hk : k ∈ C) : W k i = W i k :=
      hsymm k (hS (hC k hk)) i (hS hi)
    rw [← he_i, quadratic_insert C hiC W u (hdiag i (hS hi)) hsymm_i,
      hsameQ, hsameRow, Finset.sum_insert hiC, hui, hsameSum] at hbound
    rw [← hS', quadratic_insert (insert j C) hi' W v (hdiag i (hS hi))
        (fun k hk => hsymm k (hS (hC' k hk)) i (hS hi)),
      quadratic_insert C hjC W v (hdiag j (hS hj))
        (fun k hk => hsymm k (hS (hC k hk)) j (hS hj)),
      Finset.sum_insert hjC, hW, zero_mul, zero_add,
      Finset.sum_insert hi', Finset.sum_insert hjC]
    have hprod := mul_le_mul_of_nonneg_left hR (hv j hj)
    nlinarith only [hbound, hprod]
  rcases le_total (∑ a ∈ (S.erase i).erase j, W j a * v a)
      (∑ a ∈ (S.erase i).erase j, W i a * v a) with hR | hR
  · exact merge i j hi hj hij hW hR
  · exact merge j i hj hi hij.symm ((hsymm j (hS hj) i (hS hi)).trans hW) (by
      simpa only [Finset.erase_right_comm (s := S) (a := j) (b := i)] using hR)

theorem quadratic_le_of_unique_large_neighbor {α : Type*} [DecidableEq α]
    (C : Finset α) (W : α → α → ℝ)
    (hdiag : ∀ i ∈ C, W i i = 0)
    (hsymm : ∀ i ∈ C, ∀ j ∈ C, W i j = W j i)
    (hW : ∀ i ∈ C, ∀ j ∈ C, W i j ≤ 1)
    (hunique : ∀ i ∈ C, ∀ j ∈ C, ∀ k ∈ C, 1 / 2 < W i j → 1 / 2 < W i k → j = k)
    (z : α → ℝ) (hz : ∀ i ∈ C, 0 ≤ z i) :
    ∑ i ∈ C, ∑ j ∈ C, W i j * z i * z j ≤ (∑ i ∈ C, z i) ^ 2 / 2 := by
  let E (i j : α) := max 0 (W i j - 1 / 2)
  have hE (i j : α) : 0 ≤ E i j := le_max_left _ _
  have hEdiag (i : α) (hi : i ∈ C) : E i i = 0 := by
    dsimp [E]
    rw [hdiag i hi, max_eq_left (by norm_num)]
  have hEsymm (i : α) (hi : i ∈ C) (j : α) (hj : j ∈ C) : E i j = E j i := by
    dsimp [E]
    rw [hsymm i hi j hj]
  have hRow (i : α) (hi : i ∈ C) : (∑ j ∈ C, E i j) ≤ 1 / 2 := by
    by_cases he : ∃ j ∈ C, 1 / 2 < W i j
    · obtain ⟨j, hj, hgt⟩ := he
      rw [Finset.sum_eq_single_of_mem j hj]
      · exact max_le (by norm_num) (by linarith only [hW i hi j hj])
      · intro k hk hne
        exact max_eq_left (sub_nonpos.mpr (le_of_not_gt fun hgt' =>
          hne (hunique i hi k hk j hj hgt' hgt)))
    · push Not at he
      have hzero (j : α) (hj : j ∈ C) : E i j = 0 :=
        max_eq_left (sub_nonpos.mpr (he j hj))
      simp [Finset.sum_congr rfl hzero]
  have hterm (i : α) (hi : i ∈ C) (j : α) (hj : j ∈ C) :
      2 * (W i j * z i * z j) ≤ z i * z j - (if i = j then z i ^ 2 else 0) +
        E i j * (z i ^ 2 + z j ^ 2) := by
    by_cases hij : i = j
    · subst j
      simp [hdiag i hi, hEdiag i hi, pow_two]
    · simp only [hij, if_false, sub_zero]
      have hbase := mul_le_mul_of_nonneg_right (le_max_right 0 (W i j - 1 / 2))
        (mul_nonneg (hz i hi) (hz j hj))
      have hsq := mul_nonneg (hE i j) (sq_nonneg (z i - z j))
      change (W i j - 1 / 2) * (z i * z j) ≤ E i j * (z i * z j) at hbase
      nlinarith only [hbase, hsq]
  have hcross : (∑ i ∈ C, ∑ j ∈ C, z i * z j) = (∑ i ∈ C, z i) ^ 2 := by
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  have hdiagSum : (∑ i ∈ C, ∑ j ∈ C, if i = j then z i ^ 2 else 0) =
      ∑ i ∈ C, z i ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [hi]
  have hRowSq : (∑ i ∈ C, ∑ j ∈ C, E i j * z i ^ 2) ≤ (∑ i ∈ C, z i ^ 2) / 2 := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← Finset.sum_mul]
    simpa only [one_div, mul_comm (z i ^ 2)] using
      mul_le_mul_of_nonneg_right (hRow i hi) (sq_nonneg (z i))
  have hExcess : (∑ i ∈ C, ∑ j ∈ C, E i j * (z i ^ 2 + z j ^ 2)) ≤
      ∑ i ∈ C, z i ^ 2 := by
    simp only [mul_add, Finset.sum_add_distrib]
    have hSwap : (∑ i ∈ C, ∑ j ∈ C, E i j * z j ^ 2) =
        ∑ i ∈ C, ∑ j ∈ C, E i j * z i ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
        rw [hEsymm j hj i hi]
    rw [hSwap]
    linarith only [hRowSq]
  have hsum := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hterm i hi j hj
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  have hdouble : (∑ i ∈ C, ∑ j ∈ C, 2 * (W i j * z i * z j)) =
      2 * ∑ i ∈ C, ∑ j ∈ C, W i j * z i * z j := by
    simp_rw [Finset.mul_sum]
  rw [hdouble, hcross, hdiagSum] at hsum
  linarith only [hsum, hExcess]

-- Kernel estimates for the two possible orders of each pair.
private lemma ratio_cube (x r : ℝ) (hx : 0 ≤ x) :
    (x ^ r) ^ (3 : ℕ) = x ^ (r * 3) := by
  rw [← Real.rpow_ofNat _ 3, ← Real.rpow_mul hx]

private lemma ratio_cube_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ^ (3 : ℕ) ≤ y ^ (3 : ℕ)) : x ≤ y := by
  apply (Real.rpow_le_rpow_iff hx hy (show (0 : ℝ) < 3 by norm_num)).mp
  simpa only [Real.rpow_ofNat] using h

private lemma ratio_power_lower (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    1 + 5*t/3 + 4*t^2/9 ≤ (1+t) ^ (5/3 : ℝ) := by
  apply ratio_cube_le (by positivity) (by positivity)
  rw [ratio_cube _ _ (by positivity), show (5/3 : ℝ) * 3 = 5 by norm_num,
    Real.rpow_ofNat]
  have h6 : t^6 ≤ t^5 := by
    calc
      t^6 = t^5*t := by ring
      _ ≤ t^5*1 := mul_le_mul_of_nonneg_left ht1 (by positivity)
      _ = t^5 := mul_one _
  have h5 : t^5 ≤ t^4 := by
    calc
      t^5 = t^4*t := by ring
      _ ≤ t^4*1 := mul_le_mul_of_nonneg_left ht1 (by positivity)
      _ = t^4 := mul_one _
  nlinarith only [h6.trans h5, sq_nonneg t, pow_nonneg ht 3, pow_nonneg ht 4,
    pow_nonneg ht 5]

private lemma ratio_cube_upper (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (1-t) ^ (1/3 : ℝ) ≤ 1-t/3-t^2/9 := by
  have ht2 : t^2 ≤ t := by nlinarith only [mul_nonneg ht (sub_nonneg.mpr ht1)]
  apply ratio_cube_le (by positivity) (by linarith)
  rw [ratio_cube _ _ (sub_nonneg.mpr ht1), show (1/3 : ℝ) * 3 = 1 by norm_num,
    Real.rpow_one]
  nlinarith only [mul_nonneg (pow_nonneg ht 3) (sub_nonneg.mpr ht2),
    mul_nonneg (pow_nonneg ht 4) (sub_nonneg.mpr ht2), pow_nonneg ht 3]

private lemma ratio_right_lower (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    t - t^2/(3*(1+t)) ≤ t - t/2 * (t/(1+t)) ^ (5/3 : ℝ) := by
  have den : 0 < 1+t := by positivity
  have u : t/(1+t) ≤ 1/2 := (div_le_iff₀ den).mpr (by linarith)
  have p : (t/(1+t)) ^ (2/3 : ℝ) ≤ 2/3 := by
    refine (Real.rpow_le_rpow (by positivity) u (by norm_num)).trans ?_
    apply ratio_cube_le (by positivity) (by positivity)
    rw [ratio_cube _ _ (by norm_num), show (2/3 : ℝ) * 3 = 2 by norm_num,
      Real.rpow_ofNat]
    norm_num
  rw [show (5/3 : ℝ) = 1 + 2/3 by norm_num,
    Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num), Real.rpow_one]
  calc
    _ = t - t/2 * (t/(1+t)) * (2/3) := by field_simp [ne_of_gt den]
    _ ≤ _ := by
      rw [mul_assoc]
      gcongr

/-- Lower bounds for the two orientations of the kernel when the ratio is at most one. -/
lemma kernel_ratio_lower (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    let K := (2 - 1/(1+t) ^ (5/3 : ℝ) - (1-t) ^ (4/3 : ℝ))/(2*t)
    let L := t - t/2 * (t/(1+t)) ^ (5/3 : ℝ)
    15/(10+9*t) ≤ K ∧ t-t^2/(3*(1+t)) ≤ L ∧ 22/15 ≤ K+L := by
  dsimp only
  let P := 1 + 5*t/3 + 4*t^2/9
  let B := t-t^2/(3*(1+t))
  have ht0 : 0 ≤ t := ht.le
  have hP : 0 < P := by dsimp [P]; positivity
  have ht2 : t^2 ≤ t := by nlinarith only [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
  have hr : 1/(1+t) ^ (5/3 : ℝ) ≤ 1/P :=
    one_div_le_one_div_of_le hP (ratio_power_lower t ht0 ht1)
  have hc : (1-t) ^ (4/3 : ℝ) ≤ (1-t)*(1-t/3-t^2/9) := by
    rw [show (4/3 : ℝ) = 1+1/3 by norm_num,
      Real.rpow_add_of_nonneg (sub_nonneg.mpr ht1) (by norm_num) (by norm_num),
      Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (ratio_cube_upper t ht0 ht1) (sub_nonneg.mpr ht1)
  have hc' : (1-t) ^ (4/3 : ℝ) ≤ (1-t)*(1-t/3) :=
    hc.trans (mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg t]) (sub_nonneg.mpr ht1))
  have hK : (2-1/P-(1-t)*(1-t/3))/(2*t) ≤
      (2-1/(1+t) ^ (5/3 : ℝ)-(1-t) ^ (4/3 : ℝ))/(2*t) :=
    div_le_div_of_nonneg_right (by linarith only [hr, hc']) (by positivity)
  have hK' : (2-1/P-(1-t)*(1-t/3-t^2/9))/(2*t) ≤
      (2-1/(1+t) ^ (5/3 : ℝ)-(1-t) ^ (4/3 : ℝ))/(2*t) :=
    div_le_div_of_nonneg_right (by linarith only [hr, hc]) (by positivity)
  refine ⟨?_, ratio_right_lower t ht0 ht1, ?_⟩
  · refine le_trans ?_ hK
    have hd : 0 < 540+1386*t+1050*t^2+216*t^3 := by positivity
    have hn : 0 ≤ 9+217*t-31*t^2-36*t^3 := by
      nlinarith only [ht0, ht2, mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht1)]
    have he : (2-1/P-(1-t)*(1-t/3))/(2*t) - 15/(10+9*t) =
        t*(9+217*t-31*t^2-36*t^3)/(540+1386*t+1050*t^2+216*t^3) := by
      have hd' : 0 < 10+9*t := by positivity
      dsimp only [P]
      field_simp [ne_of_gt hP, ne_of_gt ht, ne_of_gt hd, ne_of_gt hd'] ; ring
    have hn' := div_nonneg (mul_nonneg ht0 hn) hd.le
    linarith only [he, hn']
  · refine le_trans ?_ (add_le_add hK' (ratio_right_lower t ht0 ht1))
    have hd : 0 < 810+2160*t+1710*t^2+360*t^3 := by positivity
    have hn : 0 ≤ 27-153*t+417*t^2+662*t^3+105*t^4-20*t^5 := by
      nlinarith only [sq_nonneg (20*t-4), ht0, sq_nonneg t, pow_nonneg ht0 3,
        pow_nonneg ht0 4, mul_nonneg (pow_nonneg ht0 4) (sub_nonneg.mpr ht1)]
    have he : (2-1/P-(1-t)*(1-t/3-t^2/9))/(2*t) + B - 22/15 =
        (27-153*t+417*t^2+662*t^3+105*t^4-20*t^5)/(810+2160*t+1710*t^2+360*t^3) := by
      have hd' : 0 < 1+t := by positivity
      dsimp only [P, B]
      field_simp [ne_of_gt hP, ne_of_gt ht, ne_of_gt hd, ne_of_gt hd'] ; ring
    have hn' := div_nonneg hn hd.le
    linarith only [he, hn']

lemma kernel_ratio_bounds (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    let K := (2 - 1/(1+t) ^ (5/3 : ℝ) - (1-t) ^ (4/3 : ℝ))/(2*t)
    let L := t - t/2 * (t/(1+t)) ^ (5/3 : ℝ)
    0 ≤ K ∧ 0 ≤ L ∧ 3/2 ≤ K+L+Real.sqrt (K*L) ∧
      (1/4 ≤ t → 2 ≤ K+L+Real.sqrt (K*L)) := by
  let A := (15 : ℝ)/(10+9*t)
  let B := t-t^2/(3*(1+t))
  dsimp only
  obtain ⟨hK, hL, hsum⟩ := kernel_ratio_lower t ht ht1
  have ht0 := ht.le
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hA' : (15 : ℝ)/19 ≤ A := by
    dsimp only [A]
    simpa only using (div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 15 by norm_num)
      (show 0 < 10+9*t by positivity) (show 10+9*t ≤ 19 by linarith))
  have hB' : 5*t/6 ≤ B := by
    dsimp only [B]
    have h : t^2/(3*(1+t)) ≤ t/6 := by
      apply (div_le_iff₀ (by positivity : 0 < 3*(1+t))).mpr
      nlinarith only [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
    linarith only [h]
  have hB : 0 ≤ B := (by positivity : 0 ≤ 5*t/6).trans hB'
  have hK0 := hA.trans hK
  have hL0 := hB.trans hL
  have hs := Real.sqrt_le_sqrt (mul_le_mul hK hL hB hK0)
  refine ⟨hK0, hL0, ?_, ?_⟩
  · have hAt : 3/2-27*t/20 ≤ A := by
      dsimp only [A]
      apply (le_div_iff₀ (by positivity : 0 < 10+9*t)).mpr
      nlinarith only [sq_nonneg t]
    have hAB : t/2 ≤ A*B := by
      refine le_trans ?_ (mul_le_mul hA' hB' (by positivity) hA)
      linarith only [ht0]
    have hroot : 2*t/3 ≤ Real.sqrt (A*B) := by
      have hsmall : (2*t/3)^2 ≤ A*B := by
        refine le_trans ?_ hAB
        nlinarith only [ht0, mul_nonneg ht0 (sub_nonneg.mpr ht1)]
      have hns : 0 ≤ Real.sqrt (A*B) := Real.sqrt_nonneg _
      have hsquare := Real.sq_sqrt (mul_nonneg hA hB)
      have h : (2*t/3)^2 ≤ (Real.sqrt (A*B))^2 := by rwa [hsquare]
      exact nonneg_le_nonneg_of_sq_le_sq hns (by simpa only [pow_two] using h)
    linarith only [hAt.trans hK, hB'.trans hL, hroot.trans hs, ht0]
  · intro ht4
    have hd : 0 < 63*t^2+133*t+70 := by positivity
    have he : A*B-2/7 = (4*t-1)*(13*t+20)/(63*t^2+133*t+70) := by
      have hd' : 0 < 1+t := by positivity
      have hd'' : 0 < 10+9*t := by positivity
      dsimp only [A, B]
      field_simp [ne_of_gt hd, ne_of_gt hd', ne_of_gt hd''] ; ring
    have hn : 0 ≤ (4*t-1)*(13*t+20)/(63*t^2+133*t+70) :=
      div_nonneg (mul_nonneg (by linarith only [ht4]) (by positivity)) hd.le
    have hab : 2/7 ≤ A*B := by linarith only [he, hn]
    have hroot : 8/15 ≤ Real.sqrt (A*B) := by
      apply nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg _)
      simp only [← pow_two]
      rw [Real.sq_sqrt (mul_nonneg hA hB)]
      linarith only [hab]
    linarith only [hsum, hroot.trans hs]

/-- Bounds for the literal kernel in H2. -/
lemma peng_kernel_bounds :
    let w (n : ℕ) : ℝ := (n : ℝ) ^ (5/3 : ℝ)
    let K : ℕ → ℕ → ℝ := fun (a b : ℕ) =>
      (2 * (b : ℝ)^3 - (b : ℝ)^3 * w b / w (a+b) -
        (if a < b then ((b-a : ℕ) : ℝ)^3 * w b / w (b-a) else 0)) /
      (2 * (a : ℝ) * (b : ℝ)^2)
    ∀ a b : ℕ, 0 < a → a ≤ b →
      0 ≤ K a b ∧ 0 ≤ K b a ∧
      3/2 ≤ K a b + K b a + Real.sqrt (K a b * K b a) ∧
      (b ≤ 4*a → 2 ≤ K a b + K b a + Real.sqrt (K a b * K b a)) := by
  intro w K a b ha hab
  let x : ℝ := a
  let y : ℝ := b
  let t : ℝ := x/y
  have hx : 0 < x := by dsimp only [x, y]; exact_mod_cast ha
  have hy : 0 < y := by dsimp only [x, y]; exact_mod_cast (ha.trans_le hab)
  have hxy : x ≤ y := by dsimp only [x, y]; exact_mod_cast hab
  have ht : 0 < t := div_pos hx hy
  have ht1 : t ≤ 1 := (div_le_iff₀ hy).mpr (by simpa using hxy)
  have hden : 0 < x+y := by positivity
  have hone : 0 < 1+t := by positivity
  have hleft : y/(x+y) = 1/(1+t) := by
    dsimp only [t]
    field_simp [hy.ne', hden.ne'] ; ring
  have hright : x/(x+y) = t/(1+t) := by
    dsimp only [t]
    field_simp [hy.ne', hden.ne'] ; ring
  have hdiff : (1-t) = (y-x)/y := by
    dsimp only [t]
    rw [sub_div, div_self hy.ne']
  have hdifference :
      (if a < b then ((b-a : ℕ) : ℝ)^3 * w b / w (b-a) else 0) =
        y^3 * (1-t) ^ (4/3 : ℝ) := by
    by_cases hl : a < b
    · have hlt : x < y := by dsimp only [x, y]; exact_mod_cast hl
      have hd : 0 < y-x := sub_pos.mpr hlt
      have hpow : y^3 = y ^ (5/3 : ℝ) * y ^ (4/3 : ℝ) := by
        rw [← Real.rpow_add hy, show (5/3 : ℝ) + 4/3 = 3 by norm_num, Real.rpow_ofNat]
      simp only [if_pos hl, w, Nat.cast_sub hab]
      change (y-x)^3 * y ^ (5/3 : ℝ) / (y-x) ^ (5/3 : ℝ) = y^3 * (1-t) ^ (4/3 : ℝ)
      rw [mul_comm ((y-x)^3), mul_div_assoc, ← Real.rpow_ofNat (y-x) 3,
        ← Real.rpow_sub hd, show (3 : ℝ) - 5/3 = 4/3 by norm_num,
        hdiff, Real.div_rpow hd.le hy.le, hpow]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hy (4/3 : ℝ))]
    · have heq : a = b := hab.antisymm (le_of_not_gt hl)
      have hxy' : x = y := by dsimp only [x, y]; exact_mod_cast heq
      have ht' : t = 1 := by dsimp only [t]; rw [hxy', div_self hy.ne']
      simp [if_neg hl, ht', Real.zero_rpow (by norm_num : (4/3 : ℝ) ≠ 0)]
  have hK : K a b = (2-1/(1+t) ^ (5/3 : ℝ)-(1-t) ^ (4/3 : ℝ))/(2*t) := by
    simp only [K, w, Nat.cast_add]
    change (2*y^3-y^3*y ^ (5/3 : ℝ) / (x+y) ^ (5/3 : ℝ) -
      (if a < b then ((b-a : ℕ) : ℝ)^3 * w b / w (b-a) else 0))/(2*x*y^2) = _
    rw [hdifference, mul_div_assoc, ← Real.div_rpow hy.le hden.le, hleft,
      Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) hone.le, Real.one_rpow]
    dsimp only [t]
    field_simp [hx.ne', hy.ne']
  have hL : K b a = t - t/2 * (t/(1+t)) ^ (5/3 : ℝ) := by
    simp only [K, w, Nat.cast_add]
    change (2*x^3-x^3*x ^ (5/3 : ℝ) / (y+x) ^ (5/3 : ℝ) -
      (if b < a then ((a-b : ℕ) : ℝ)^3 * w a / w (a-b) else 0))/(2*y*x^2) = _
    rw [if_neg (not_lt.mpr hab), sub_zero, add_comm y x, mul_div_assoc,
      ← Real.div_rpow hx.le hden.le, hright]
    dsimp only [t]
    field_simp [hx.ne', hy.ne']
  rw [hK, hL]
  obtain ⟨hKn, hLn, hthree, htwo⟩ := kernel_ratio_bounds t ht ht1
  refine ⟨hKn, hLn, hthree, fun hb4 => htwo ?_⟩
  have h : y ≤ 4*x := by dsimp only [x, y]; exact_mod_cast hb4
  exact (le_div_iff₀ hy).mpr (by linarith only [h])

-- For the constant direction, AM-GM leaves only a weighted graph inequality.
lemma h2_of_link_bound (J : Finset ℕ) (hp : 0 ∉ J) (hne : J.Nonempty) :
    let w (n : ℕ) : ℝ := (n : ℝ) ^ (5/3 : ℝ)
    let K : ℕ → ℕ → ℝ := fun a b =>
      (2 * (b : ℝ)^3 - (b : ℝ)^3 * w b / w (a+b) -
        (if a < b then ((b-a : ℕ) : ℝ)^3 * w b / w (b-a) else 0)) /
      (2 * (a : ℝ) * (b : ℝ)^2)
    let W (i j : ℕ) : ℝ :=
      if i = j then 0
      else if (i+j) ∈ J ∧ ((i-j)+(j-i)) ∈ J then
        if 4*i < j ∨ 4*j < i then 1 else 1/2
      else 0
    (∀ z : ℕ → ℝ, (∀ i : ℕ, 0 ≤ z i) →
      (∑ i ∈ J, ∑ j ∈ J, W i j * z i * z j) ≤ (∑ i ∈ J, z i)^2 / 2) →
    ∃ h : ℕ → ℝ, (∀ i : ℕ, 0 ≤ h i) ∧ (∀ i : ℕ, i ∉ J → h i = 0) ∧
      (∃ i ∈ J, 0 < h i) ∧
      ∀ z : ℕ → ℝ, (∀ i : ℕ, 0 ≤ z i) → (∀ i : ℕ, i ∉ J → z i = 0) →
      0 ≤ ∑ a ∈ J, ∑ b ∈ J, (K a b * (h a * z b ^ 2 + 2 * z a * z b * h b) -
        (h a * z b * z (a+b) + z a * h b * z (a+b) + z a * z b * h (a+b))) := by
  intro w K W graph
  let h (i : ℕ) : ℝ := if i ∈ J then 1 else 0
  have hone (i : ℕ) (hi : i ∈ J) : h i = 1 := if_pos hi
  have hzero (i : ℕ) (hi : i ∉ J) : h i = 0 := if_neg hi
  have hnonneg (i : ℕ) : 0 ≤ h i := by dsimp only [h]; split <;> norm_num
  obtain ⟨k, hk⟩ := hne
  refine ⟨h, hnonneg, hzero, ⟨k, hk, by rw [hone k hk]; norm_num⟩, ?_⟩
  intro z hz hzs
  let F (i j : ℕ) : ℝ := K j i * h j * z i ^ 2 +
    (K i j * h j + K j i * h i - h (i+j) - h ((i-j)+(j-i))) * z i * z j
  let G (i j : ℕ) : ℝ := (1/2 - W i j)*z i*z j
  have hW (i j : ℕ) : W j i = W i j := by
    simp only [W, eq_comm, Nat.add_comm, or_comm]
  have pair (i j : ℕ) (hi : i ∈ J) (hj : j ∈ J) (hij : i ≤ j) :
      G i j + G j i ≤ F i j + F j i := by
    have hip : 0 < i := Nat.pos_of_ne_zero (fun e => hp (e ▸ hi))
    have bounds : 0 ≤ K i j ∧ 0 ≤ K j i ∧
        3/2 ≤ K i j + K j i + Real.sqrt (K i j * K j i) ∧
        (j ≤ 4*i → 2 ≤ K i j + K j i + Real.sqrt (K i j * K j i)) :=
      peng_kernel_bounds i j hip hij
    obtain ⟨hKi, hKj, hthree, htwo⟩ := bounds
    have hc : 1/2 - W i j ≤
        K i j + K j i + Real.sqrt (K i j*K j i) - h (i+j) - h ((i-j)+(j-i)) := by
      by_cases he : (i+j) ∈ J ∧ ((i-j)+(j-i)) ∈ J
      · have hd : i ≠ j := by
          rintro rfl
          exact hp (by simpa using he.2)
        rw [hone _ he.1, hone _ he.2]
        by_cases hl : 4*i < j ∨ 4*j < i
        · simp only [W, if_neg hd, if_pos he, if_pos hl]
          linarith only [hthree]
        · simp only [W, if_neg hd, if_pos he, if_neg hl]
          have hshort : j ≤ 4*i := le_of_not_gt fun hlt => hl (Or.inl hlt)
          linarith only [htwo hshort]
      · have hw0 : W i j = 0 := by simp [W, he]
        rw [hw0]
        have hlinks : h (i+j) + h ((i-j)+(j-i)) ≤ 1 := by
          by_cases hs : i+j ∈ J
          · rw [hone _ hs, hzero _ (fun hd => he ⟨hs, hd⟩)]; norm_num
          · rw [hzero _ hs]
            dsimp only [h]; split <;> norm_num
        linarith only [hthree, hlinks]
    have ham : 2*Real.sqrt (K i j*K j i)*(z i*z j) ≤
        K j i*z i^2 + K i j*z j^2 := by
      rw [Real.sqrt_mul hKi]
      calc
        _ ≤ (Real.sqrt (K j i)*z i)^2 + (Real.sqrt (K i j)*z j)^2 := by
          nlinarith only [sq_nonneg (Real.sqrt (K j i)*z i - Real.sqrt (K i j)*z j)]
        _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hKj, Real.sq_sqrt hKi]
    have hcz := mul_le_mul_of_nonneg_right hc (mul_nonneg (hz i) (hz j))
    simp only [F, G, hW i j, Nat.add_comm j i, Nat.add_comm (j-i) (i-j), hone i hi, hone j hj]
    nlinarith only [hcz, ham]
  rw [derivative_matrix K J hp h z hzero hzs]
  change 0 ≤ ∑ i ∈ J, ∑ j ∈ J, F i j
  refine le_trans ?_ (rows_sum_pair_mono J G F fun i hi j hj => ?_)
  · have hprod : (∑ i ∈ J, z i)^2/2 = ∑ i ∈ J, ∑ j ∈ J, (1/2 : ℝ)*z i*z j := by
      calc
        _ = (1/2 : ℝ)*((∑ i ∈ J, z i)*(∑ j ∈ J, z j)) := by ring
        _ = _ := by
          simp only [sum_mul, mul_sum, mul_assoc]
          exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (z i) (z j)]
    calc
      0 ≤ (∑ i ∈ J, z i)^2/2 - (∑ i ∈ J, ∑ j ∈ J, W i j*z i*z j) :=
        sub_nonneg.mpr (graph z hz)
      _ = _ := by
        rw [hprod, ← sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by dsimp only [G]; ring
  · rcases le_total i j with hij | hji
    · exact pair i j hi hj hij
    · rw [add_comm (G i j), add_comm (F i j)]
      exact pair j i hj hi hji

-- Within a clique, the long edges are disjoint under this hypothesis.
lemma of_no_triangle (J : Finset ℕ) (hp : 0 ∉ J) (hne : J.Nonempty)
    (no : ¬ (∃ i ∈ J, ∃ j ∈ J, ∃ k ∈ J,
        (i+j) ∈ J ∧ ((i-j)+(j-i)) ∈ J ∧ (4*i < j ∨ 4*j < i) ∧
        (i+k) ∈ J ∧ ((i-k)+(k-i)) ∈ J ∧ (4*i < k ∨ 4*k < i) ∧
        (j+k) ∈ J ∧ ((j-k)+(k-j)) ∈ J)) :
    let w (n : ℕ) : ℝ := (n : ℝ) ^ (5/3 : ℝ)
    let K : ℕ → ℕ → ℝ := fun a b =>
      (2 * (b : ℝ)^3 - (b : ℝ)^3 * w b / w (a+b) -
        (if a < b then ((b-a : ℕ) : ℝ)^3 * w b / w (b-a) else 0)) /
      (2 * (a : ℝ) * (b : ℝ)^2)
    ∃ h : ℕ → ℝ, (∀ i : ℕ, 0 ≤ h i) ∧ (∀ i : ℕ, i ∉ J → h i = 0) ∧
      (∃ i ∈ J, 0 < h i) ∧
      ∀ z : ℕ → ℝ, (∀ i : ℕ, 0 ≤ z i) → (∀ i : ℕ, i ∉ J → z i = 0) →
      0 ≤ (∑ a ∈ J, ∑ b ∈ J, (K a b * (h a * z b ^ 2 + 2 * z a * z b * h b) -
        (h a * z b * z (a+b) + z a * h b * z (a+b) + z a * z b * h (a+b)))) := by
  intro w K
  apply h2_of_link_bound J hp hne
  let W (i j : ℕ) : ℝ :=
    if i = j then 0
    else if (i+j) ∈ J ∧ ((i-j)+(j-i)) ∈ J then
      if 4*i < j ∨ 4*j < i then 1 else 1/2
    else 0
  have hd (i : ℕ) : W i i = 0 := by simp [W]
  have hs (i j : ℕ) : W i j = W j i := by
    simp only [W, eq_comm, Nat.add_comm, or_comm]
  have hw (i j : ℕ) : W i j ≤ 1 := by
    dsimp only [W]
    split_ifs <;> norm_num
  have large (i j : ℕ) (h : 1/2 < W i j) :
      (i+j) ∈ J ∧ ((i-j)+(j-i)) ∈ J ∧ (4*i < j ∨ 4*j < i) := by
    dsimp only [W] at h
    split_ifs at h with h0 h1 h2 <;> norm_num at h
    exact ⟨h1.1, h1.2, h2⟩
  intro z hz
  refine quadratic_le_of_clique_bounds J W (fun i _ => hd i) (fun i _ j _ => hs i j)
    ?_ z (fun i _ => hz i)
  intro C sub _ edges
  apply quadratic_le_of_unique_large_neighbor C W (fun i _ => hd i) (fun i _ j _ => hs i j)
    (fun i _ j _ => hw i j)
  intro i hi j hj k hk hij hik
  by_contra hne'
  have h := edges j hj k hk hne'
  have hjk : (j+k) ∈ J ∧ ((j-k)+(k-j)) ∈ J := by
    by_contra bad
    simp [W, bad] at h
  obtain ⟨a,b,c⟩ := large i j hij
  obtain ⟨d,f,g⟩ := large i k hik
  exact no ⟨i,sub hi,j,sub hj,k,sub hk,a,b,c,d,f,g,hjk⟩

theorem main : H1 → H2 → OMA.R_arxiv_2606_27606_R1_H3_R1.H2 := by
  intro rows scalar
  unfold OMA.R_arxiv_2606_27606_R1_H3_R1.H2
  intro w K S hS hneS _
  have kn (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : 0 ≤ K a b := by
    rcases le_total a b with le | ge
    · exact (peng_kernel_bounds a b ha le).1
    · exact (peng_kernel_bounds b a hb ge).2.1
  refine of_connected K kn ?_ S hS hneS
  intro T hT hneT connT
  refine of_primitive K peng_kernel_scale ?_ T hT hneT connT
  intro J hp hne conn prim
  by_cases tri : ∃ i ∈ J, ∃ j ∈ J, ∃ k ∈ J,
        (i+j) ∈ J ∧ ((i-j)+(j-i)) ∈ J ∧ (4*i < j ∨ 4*j < i) ∧
        (i+k) ∈ J ∧ ((i-k)+(k-i)) ∈ J ∧ (4*i < k ∨ 4*k < i) ∧
        (j+k) ∈ J ∧ ((j-k)+(k-j)) ∈ J
  · let N := J.max' hne
    let I := Icc 1 N
    let h : ℕ → ℝ := fun j => if j ∈ I then 1 / (j : ℝ)^(2/3 : ℝ) else 0
    let u : ℕ → ℝ := fun j => h j + 1 / (N : ℝ)^(2/3 : ℝ)
    let b : ℕ → ℝ := fun i => 3/8 + (i : ℝ) / (6 * (N : ℝ)^(2/3 : ℝ))
    have sub : J ⊆ I := by
      intro i hi
      have ne : i ≠ 0 := fun e => hp (e ▸ hi)
      exact mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr ne, le_max' J i hi⟩
    have hN : 0 < N := by
      obtain ⟨i, hi⟩ := hne
      exact (mem_Icc.mp (sub hi)).1.trans (mem_Icc.mp (sub hi)).2
    by_cases gap : ∃ i ∈ J, b i < ∑ j ∈ I \ J, K j i * h j
    · exact choose_once_strict K J hp (scalar J hp hne conn prim gap tri)
    · have hh (i : ℕ) : 0 ≤ h i := by
        dsimp only [h]
        split <;> positivity
      have hpos (i : ℕ) (hi : i ∈ I) : 0 < h i := by
        have hi' : 0 < i := (mem_Icc.mp hi).1
        dsimp only [h]
        rw [if_pos hi]
        positivity
      have hu (i : ℕ) (hi : i ∈ I) : 0 < u i :=
        add_pos_of_pos_of_nonneg (hpos i hi) (by positivity)
      exact restricted_direction K J I hp hne sub h u b hh hpos hu (rows N hN)
        (fun i hi => le_of_not_gt fun e => gap ⟨i,hi,e⟩)
  · exact of_no_triangle J hp hne tri

end OMA.R_arxiv_2606_27606_R1_H3_R1_H2_R1
