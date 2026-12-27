import OMAReductions.R_Erdos425_erdos_425_parts_ii_R4_H2_R1

/-! A dyadic estimate for the rough bipartite graph. -/

open Finset Filter OMA.R_Erdos425_erdos_425_parts_ii_R4

namespace RoughBand

lemma count (i m : ℕ) :
    (((Ioc (2^i) m).filter Nat.Prime).card : ℝ) * i ≤ 2 * m := by
  have h := NL4Semi.primes_Ioc_card (2^i) m
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    show (4 : ℝ) = 2^2 by norm_num, Real.log_pow] at h
  push_cast at h
  apply le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2))
  linarith

lemma threshold (X : ℕ) (i U T z : ℝ) (hi : 0 ≤ i) (_hu : 0 ≤ U)
    (hz : 1 ≤ z) (hx : X * i ≤ 2 * U) (he : z * U ≤ 2 * T) :
    ↑⌈2*z⌉₊ * (X : ℝ) * i ≤ 12 * T := by
  have h : (⌈2*z⌉₊ : ℝ) ≤ 3*z := by linarith [Nat.ceil_lt_add_one (a := 2*z) (by linarith)]
  rw [mul_assoc]
  calc
    _ ≤ 3*z * (2*U) := mul_le_mul h hx (by positivity) (by linarith)
    _ ≤ _ := by linarith

lemma bound {S : Finset (ℕ × ℕ)} {X Y : Finset ℕ} {r : ℕ}
    (hr : 1 ≤ r) (hXY : ∀ e ∈ S, e.1 ∈ X ∧ e.2 ∈ Y)
    (hc : ∀ k, 2 ≤ k → k ≤ r → ∀ x y : Fin k → ℕ, x.Injective → y.Injective →
      (∀ i, (x i, y i) ∈ S ∧ (x (finRotate k i), y i) ∈ S) → False)
    (P W T D i : ℝ) (_hp : 1 ≤ P) (hw : 1 ≤ W) (hd : W ≤ D) (ht : D ≤ T)
    (eq : W*T = (P^2)^r) (eq' : T = W*P^2)
    (hi : 2 ≤ i) (hx : X.card * i ≤ 2 * (W*T/D)) (hy : Y.card * i ≤ 2 * (2*D)) :
    S.card * i ≤ 24 * T := by
  have hw0 : 0 < W := by linarith
  have hd0 : 0 < D := by linarith
  have ht0 : 0 < T := by linarith
  let a := ⌈2*(D/W)⌉₊
  let b := ⌈2*(T/D)⌉₊
  have ha := threshold X.card i (W*T/D) T (D/W) (by linarith) (by positivity)
    ((one_le_div hw0).2 hd) hx (by field_simp; nlinarith)
  have hb := threshold Y.card i (2*D) T (T/D) (by linarith) (by positivity)
    ((one_le_div hd0).2 ht) hy (by field_simp; linarith)
  suffices h : S.card ≤ a * X.card + b * Y.card by
    have h' : (S.card : ℝ) ≤ a * (X.card : ℝ) + b * (Y.card : ℝ) := by exact_mod_cast h
    dsimp [a,b] at h'
    linarith [mul_le_mul_of_nonneg_right h' (show 0 ≤ i by linarith)]
  by_contra! h
  obtain ⟨h₁,h₂⟩ := unbalanced_moore hr hXY hc h
  have hprod := Nat.mul_le_mul h₁ h₂
  rw [mul_comm b a, mul_mul_mul_comm, ← pow_add, ← mul_pow,
    ← pow_add, show r/2+r/2+r%2 = r by omega] at hprod
  have hnat : (a*b)^r ≤ X.card*Y.card := by
    split_ifs at hprod
    · exact hprod
    · rwa [mul_comm Y.card] at hprod
  have hab : 4*P^2 ≤ (a : ℝ)*b := by
    calc
      _ = 2*(D/W) * (2*(T/D)) := by rw [eq']; field_simp; ring
      _ ≤ _ := mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (by positivity)
  have hx' : (X.card : ℝ) ≤ W*T/D := by nlinarith [Nat.cast_nonneg (α := ℝ) X.card]
  have hy' : (Y.card : ℝ) ≤ 2*D := by nlinarith [Nat.cast_nonneg (α := ℝ) Y.card]
  apply lt_irrefl (2*(W*T))
  calc
    _ < 4^r * (W*T) := mul_lt_mul_of_pos_right
      ((show (2:ℝ) < 4^1 by norm_num).trans_le (pow_le_pow_right₀ (by norm_num) hr)) (by positivity)
    _ = (4*P^2)^r := by rw [eq, mul_pow]
    _ ≤ ((a:ℝ)*b)^r := pow_le_pow_left₀ (by positivity) hab _
    _ ≤ (X.card:ℝ)*Y.card := by exact_mod_cast hnat
    _ ≤ W*T/D * (2*D) := mul_le_mul hx' hy' (by positivity) (by positivity)
    _ = 2*(W*T) := by field_simp

end RoughBand

open RoughBand

theorem OMA.solution : OMA.R_Erdos425_erdos_425_parts_ii_R4_H2_R1.H1 := by
  intro r hr
  refine ⟨96, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 256] with n hn
  intro S hs hc
  obtain ⟨P,hp,ey,ew,en⟩ := exps r n (by omega) (by omega)
  rw [ey]
  simp only [ew] at hs
  let W := P^(r-1)
  let T := P^(r+1)
  have hw : 1 ≤ W := one_le_pow₀ hp
  have wt : W*T = (n:ℝ) := by
    dsimp [W,T]
    rw [← pow_add, show r-1+(r+1) = 2*r by omega, ← en]
  have cube : (n:ℝ) ≤ W^3 := by
    unfold W
    rw [en, ← pow_mul]
    exact pow_le_pow_right₀ hp (by omega)
  let f := fun e : ℕ × ℕ => Nat.log 2 e.2
  let L := Nat.log 2 n + 1
  have info : ∀ e ∈ S, W < (2:ℝ)^f e ∧ (2:ℝ)^f e ≤ T ∧
      2^f e < e.2 ∧ e.2 ≤ 2 * 2^f e ∧ e.2 ≤ e.1 ∧ e.1.Prime ∧ f e < L := by
    intro e he
    obtain ⟨hy,hbig,hx,hm,hn'⟩ := hs e he
    have hxy := hm.trans (Nat.minFac_le (by omega))
    have lo : 2^f e ≤ e.2 := Nat.pow_log_le_self 2 hy.ne_zero
    have hi : e.2 < 2 * 2^f e := by
      rw [mul_comm, ← pow_succ]
      exact Nat.lt_pow_succ_log_self (by norm_num) _
    have hi' : (e.2:ℝ) < 2 * 2^f e := by exact_mod_cast hi
    have hd : W < (2:ℝ)^f e := by linarith
    have h2 : 1 ≤ f e := by
      by_contra! h
      rw [show f e = 0 by omega, pow_zero] at hd
      linarith
    have hne : e.2 ≠ 2^f e := by
      intro eq
      have hdv : 2 ∣ e.2 := by rw [eq]; exact dvd_pow_self _ (by omega)
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hy).mp hdv
      have : (e.2:ℝ) = 2 := by exact_mod_cast this.symm
      linarith
    have hmul : (e.1:ℝ)*e.2 ≤ n := by exact_mod_cast hn'
    have hxl : W ≤ (e.1:ℝ) := by
      have : (e.2:ℝ) ≤ e.1 := by exact_mod_cast hxy
      linarith
    refine ⟨hd, ?_, by omega, hi.le, hxy, ?_, ?_⟩
    · apply le_of_mul_le_mul_left _ (show 0 < W by linarith)
      rw [wt]
      exact (mul_le_mul hxl (by exact_mod_cast lo) (by positivity) (by positivity)).trans hmul
    · by_contra h
      have hh := (Nat.pow_le_pow_left hm 2).trans (Nat.minFac_sq_le_self (by omega) h)
      have hh' : (e.2:ℝ)^3 ≤ n := by
        rw [pow_succ]
        exact_mod_cast (Nat.mul_le_mul_right e.2 hh).trans hn'
      exact (not_lt_of_ge (hh'.trans cube)) (pow_lt_pow_left₀ (by linarith) (by linarith) (by decide))
    · have hle : e.2 ≤ n := (Nat.le_mul_of_pos_left _ (by omega : 0 < e.1)).trans hn'
      exact Nat.lt_succ_of_le (Nat.log_mono_right hle)
  let I := S.image f
  have hI : I.card ≤ L := by
    rw [← card_range L]
    apply card_le_card
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (info e he).2.2.2.2.2.2
  have hper : ∀ i ∈ I, ((S.filter fun e => f e = i).card : ℝ) * L ≤ 96*T := by
    intro i hi
    obtain ⟨e,he,hei⟩ := mem_image.mp hi
    have hie := info e he
    rw [hei] at hie
    have hnD : n < (2:ℕ)^(i*3) := by
      rw [pow_mul]
      exact_mod_cast cube.trans_lt (pow_lt_pow_left₀ hie.1 (by linarith) (by decide))
    have hi2 : 2 ≤ i := by
      by_contra! h
      have := hnD.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (show i*3 ≤ 3 by omega))
      norm_num at this
      omega
    have hL : L ≤ 4*i := by
      have hh := (Nat.pow_log_le_self 2 (by omega : n ≠ 0)).trans_lt hnD
      have : Nat.log 2 n < i*3 := by
        by_contra! h
        exact (not_le_of_gt hh) (Nat.pow_le_pow_right (by decide) h)
      unfold L
      omega
    let B := S.filter fun e => f e = i
    let X := (Ioc (2^i) (n / 2^i)).filter Nat.Prime
    let Y := (Ioc (2^i) (2 * 2^i)).filter Nat.Prime
    have hxy : ∀ z ∈ B, z.1 ∈ X ∧ z.2 ∈ Y := by
      intro z hz
      obtain ⟨hz,hf⟩ := mem_filter.mp hz
      have hz' := info z hz
      rw [hf] at hz'
      obtain ⟨_,_,hl,hu,hle,hpr,_⟩ := hz'
      refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl.trans_le hle, ?_⟩, hpr⟩,
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu⟩, (hs z hz).1⟩⟩
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr
        ((Nat.mul_le_mul_left _ hl.le).trans (hs z hz).2.2.2.2)
    have hB : (B.card:ℝ)*i ≤ 24*T := by
      apply bound (r := r) (by omega) hxy _ P W T (2^i) i hp hw hie.1.le hie.2.1
      · rw [wt, en, pow_mul]
      · unfold W T
        rw [← pow_add, show r-1+2 = r+1 by omega]
      · exact_mod_cast hi2
      · rw [wt]
        apply (count i (n / 2^i)).trans
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply (le_div_iff₀ (by positivity)).mpr
        exact_mod_cast Nat.div_mul_le_self n (2^i)
      · simpa [Y] using count i (2 * 2^i)
      · intro k hk hkr x y hxi hyi hmem
        exact hc k hk hkr x y hxi hyi fun j =>
          ⟨(mem_filter.mp (hmem j).1).1, (mem_filter.mp (hmem j).2).1⟩
    change (B.card:ℝ)*L ≤ _
    have hl : (L:ℝ) ≤ 4*i := by exact_mod_cast hL
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) B.card)]
  change (S.card:ℝ) ≤ 96*T
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < L by unfold L; positivity)
  rw [card_eq_sum_card_fiberwise (s := S) (f := f) (t := I)
    (fun e he => mem_image_of_mem f he), Nat.cast_sum, sum_mul]
  apply (sum_le_sum hper).trans
  rw [sum_const, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hI) (by unfold T; positivity)
