import OMAReductions.R_oeis_a003016_R3_H2_R1

-- Step oeis-a003016.R3.H2.R1.H1: hypothesis H1 of reduction oeis-a003016.R3.H2.R1
-- Credit: @amp2600
-- H1 := ∃ T_conv : ℕ, ∀ t : ℕ, T_conv ≤ t →     ∀ r₁ k₁ r₂ k₂ r₃ k₃ : ℕ,       3 ≤ k₃ → k₃ < k₂ → k₂ < k₁ →       2 * k₁ ≤ r₁ → 2 * k₂ ≤ r₂ → 2 * k₃ ≤ r₃ →       r₁.choose k₁ = t → r₂.choose k₂ = t → r₃.choose k₃ = t →       ¬ ((k₁ - k₃) + (r₃ - r₁) ≤ Nat.floor ((Real.log (t : ℝ)) ^ ((1 : ℝ) / 6)))

open Finset Real

/- For adjacent solutions compare the exact one-step differences of log (n.choose k).
   The determinant of their two displacement vectors is at least one. Variation
   of the one-step differences bounds it from above and gives n ≤ 30 D^5.
   This is a discrete argument in the spirit of the local separation question
   in Matomäki–Radziwiłł–Shao–Tao–Teräväinen, arXiv:2106.03335, Section 2. -/

private noncomputable def L (n : ℕ) : ℝ := log n
private noncomputable def A (n k : ℕ) := L (n+1) - L (n+1-k)
private noncomputable def B (n k : ℕ) := L (n+1-k) - L k

private lemma lm {x y : ℕ} (hx : 0 < x) (h : x ≤ y) : L x ≤ L y :=
  Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h)

private lemma pascal_lt {x y : ℕ} (hx : 0 < x) (h : x < y) : L x < L y :=
  Real.log_lt_log (by exact_mod_cast hx) (by exact_mod_cast h)

private lemma gain {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (h : a*b = c*d) : L a + L b = L c + L d := by
  unfold L
  rw [← Real.log_mul (by positivity) (by positivity),
      ← Real.log_mul (by positivity) (by positivity), ← Nat.cast_mul, ← Nat.cast_mul, h]

private lemma Adec {n m k : ℕ} (hn : k ≤ n) (hm : n ≤ m) : A m k ≤ A n k := by
  have he : (m+1)*(n+1-k) ≤ (n+1)*(m+1-k) := by
    rw [Nat.mul_sub, Nat.mul_sub, mul_comm (m+1) (n+1)]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_right k (by omega : n+1 ≤ m+1)) _
  have h := lm (by apply Nat.mul_pos <;> omega) he
  unfold L at h
  rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity)
    (by exact_mod_cast (show n+1-k ≠ 0 by omega)), Real.log_mul (by positivity)
    (by exact_mod_cast (show m+1-k ≠ 0 by omega))] at h
  unfold A L
  linarith

private lemma horizontal {n k l : ℕ} (hl : 0 < l) (hk : l ≤ k) (hn : 2*k ≤ n) :
    ((k:ℝ)-l) * B n k ≤ L (n.choose k) - L (n.choose l) ∧
    L (n.choose k) - L (n.choose l) ≤ ((k:ℝ)-l) * B n l := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    obtain ⟨h1,h2⟩ := ih (by omega)
    have step := gain (Nat.choose_pos (by omega : k+1 ≤ n)) (by omega)
      (Nat.choose_pos (by omega : k ≤ n)) (by omega) (Nat.choose_succ_right_eq n k)
    have d : B n (k+1) ≤ B n k := sub_le_sub (lm (by omega) (by omega)) (lm (by omega) (by omega))
    have e : B n (k+1) ≤ B n l := sub_le_sub (lm (by omega) (by omega)) (lm (by omega) (by omega))
    have f := mul_le_mul_of_nonneg_left d (sub_nonneg.mpr (Nat.cast_le.mpr hk : (l:ℝ) ≤ k))
    have g : L (n.choose (k+1)) - L (n.choose k) = B n (k+1) := by
      unfold B
      rw [show n+1-(k+1) = n-k by omega]
      linarith
    push_cast
    constructor <;> linarith

private lemma vertical {n m k l : ℕ} (hl : 0 < l) (hk : l < k) (hn : 2*k ≤ n) (hm : n ≤ m) :
    ((m:ℝ)-n) * A m l ≤ L (m.choose l) - L (n.choose l) ∧
    L (m.choose l) - L (n.choose l) ≤ ((m:ℝ)-n) * A n l := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have step := gain (Nat.choose_pos (by omega : l ≤ m)) (by omega)
      (Nat.choose_pos (by omega : l ≤ m+1)) (by omega) (Nat.choose_mul_succ_eq m l)
    have d := Adec (by omega : l ≤ m) (by omega : m ≤ m+1)
    have e := Adec (by omega : l ≤ n) hm
    have f := mul_le_mul_of_nonneg_left d (sub_nonneg.mpr (Nat.cast_le.mpr hm : (n:ℝ) ≤ m))
    unfold A at *
    push_cast
    constructor <;> linarith [ih.1,ih.2]

private lemma orderRows {n m k l : ℕ} (hl : 0 < l) (hk : l < k) (hn : 2*k ≤ n)
    (he : n.choose k = m.choose l) : n < m := by
  by_contra! h
  have h1 := (horizontal hl hk.le hn).1
  have h2 : 0 < B n k := sub_pos.mpr (pascal_lt (by omega) (by omega))
  have h3 := mul_pos (sub_pos.mpr (Nat.cast_lt.mpr hk : (l:ℝ) < k)) h2
  have h4 := Nat.choose_le_choose l h
  have h5 : 0 < m.choose l := he ▸ Nat.choose_pos (by omega : k ≤ n)
  rw [he] at h1
  linarith [lm h5 h4]

private lemma pascal_slope {n m k l : ℕ} (hl : 0 < l) (hk : l < k) (hn : 2*k ≤ n)
    (hm : n < m) (he : n.choose k = m.choose l) :
    ((k:ℝ)-l) * B n k < ((m:ℝ)-n) * A n k ∧
    ((m:ℝ)-n) * A m l ≤ ((k:ℝ)-l) * B m l := by
  have h := horizontal hl hk.le hn
  have v := vertical hl hk hn hm.le
  rw [he] at h
  have d : A n l < A n k := sub_lt_sub_left (pascal_lt (by omega) (by omega)) _
  have e : B n l ≤ B m l := sub_le_sub (lm (by omega) (by omega)) le_rfl
  exact ⟨(h.1.trans v.2).trans_lt (mul_lt_mul_of_pos_left d
    (sub_pos.mpr (by exact_mod_cast hm))), (v.1.trans h.2).trans (mul_le_mul_of_nonneg_left e
    (sub_nonneg.mpr (by exact_mod_cast hk.le)))⟩

private lemma delta {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    (L y - L x) * x ≤ (y:ℝ) - x ∧ (y:ℝ) - x ≤ (L y - L x) * y := by
  have px : (0:ℝ) < x := by positivity
  have py : (0:ℝ) < y := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos py px)
  have g := Real.log_le_sub_one_of_pos (div_pos px py)
  rw [Real.log_div py.ne' px.ne', div_sub_one px.ne'] at h
  rw [Real.log_div px.ne' py.ne', div_sub_one py.ne'] at g
  unfold L
  constructor
  · exact (le_div_iff₀ px).mp h
  · linarith [(le_div_iff₀ py).mp g]

private lemma coarse {n k : ℕ} {D : ℝ} (hk : 0 < k) (hn : 2*k ≤ n)
    (hd : 0 < D) (hs : B n k ≤ D * A n k) :
    (n:ℝ) + 1 ≤ (D + 2) * k ∧ 1 ≤ (D + 2) * A n k := by
  have h := delta hk (by omega : 0 < n+1-k)
  have g := delta (by omega : 0 < n+1-k) (by omega : 0 < n+1)
  have a : 0 < A n k := sub_pos.mpr (pascal_lt (by omega) (by omega))
  have e : ((n+1-k:ℕ):ℝ) = (n:ℝ) + 1 - k := by rw [Nat.cast_sub (by omega)]; simp
  change _ ∧ _ ≤ B n k * _ at h
  change A n k * _ ≤ _ ∧ _ ≤ A n k * _ at g
  rw [e] at h g
  push_cast at g
  have p : 0 ≤ (n:ℝ) + 1 - k := by rw [← e]; positivity
  have t : (n:ℝ) + 1 ≤ (D + 2) * k := by
    linarith [h.2,mul_le_mul_of_nonneg_right hs p,mul_le_mul_of_nonneg_left g.1 hd.le]
  refine ⟨t, le_of_mul_le_mul_right ?_ (show (0:ℝ) < k by positivity)⟩
  linarith [g.2,mul_le_mul_of_nonneg_left t a.le]

private lemma variation {n m k l : ℕ} (hl : 0 < l) (hk : l < k) (hn : 2*k ≤ n) (hm : n < m) :
    (A n k - A m l) * l ≤ ((k:ℝ)-l) + ((m:ℝ)-n) ∧
    (B m l - B n k) * l ≤ 2 * (((k:ℝ)-l) + ((m:ℝ)-n)) := by
  have h := delta (by omega : 0 < n+1-k) (by omega : 0 < m+1-l)
  have p := sub_nonneg.mpr (lm (by omega : 0 < n+1-k) (by omega : n+1-k ≤ m+1-l))
  have q := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega : l ≤ n+1-k) :
    (l:ℝ) ≤ ((n+1-k:ℕ):ℝ)) p
  have z := mul_le_mul_of_nonneg_right (lm (by omega : 0 < n+1)
    (by omega : n+1 ≤ m+1)) (show 0 ≤ (l:ℝ) by positivity)
  have b := q.trans h.1
  rw [Nat.cast_sub (by omega : l ≤ m+1),Nat.cast_sub (by omega : k ≤ n+1)] at b
  push_cast at b
  unfold A B
  constructor <;> linarith [(delta hl (by omega : 0 < k)).1,(Nat.cast_le.mpr hm.le : (n:ℝ) ≤ m)]

/-- Strict separation at the middle lattice point gives a nonzero integral determinant. -/
private lemma determinant {u v w z : ℕ} {a b : ℝ} (hu : 0 < u) (hw : 0 < w)
    (ha : 0 < a) (h₁ : (v:ℝ)*a ≤ u*b) (h₂ : (w:ℝ)*b < z*a) :
    (v:ℝ)*w + 1 ≤ u*z := by
  have hp : (v:ℝ)*w < u*z := by
    apply lt_of_mul_lt_mul_right _ ha.le
    linarith [mul_le_mul_of_nonneg_right h₁ (show (0:ℝ) ≤ w by positivity),
      mul_lt_mul_of_pos_left h₂ (show (0:ℝ) < u by positivity)]
  have : v*w + 1 ≤ u*z := Nat.succ_le_of_lt (by exact_mod_cast hp)
  exact_mod_cast this

private lemma boundColumn {u v w z a b c d l D : ℝ}
    (ha : 0 < a) (hl : 0 < l) (hd : 1 ≤ D)
    (hu : 0 < u) (hw : 0 < w) (hz : 0 < z)
    (hu' : u ≤ D) (hw' : w ≤ D) (hz' : z ≤ D)
    (hdet : v*w + 1 ≤ u*z) (hs : u*b < v*a) (ht : z*c ≤ w*d)
    (he : (a-c)*l ≤ D) (hf : (d-b)*l ≤ 2*D)
    (hg : 1 ≤ (D+2)*a) : l ≤ 9 * D^4 := by
  have hD : 0 < D := by linarith
  have h1 : a ≤ (u*z)*(a-c) + (u*w)*(d-b) := by
    linarith [mul_le_mul_of_nonneg_right hdet ha.le, mul_lt_mul_of_pos_right hs hw,
      mul_le_mul_of_nonneg_left ht hu.le]
  have h2 : a*l ≤ 3*D^3 := by
    have t1 := mul_le_mul_of_nonneg_left he (mul_pos hu hz).le
    have t2 := mul_le_mul_of_nonneg_left hf (mul_pos hu hw).le
    have t3 := mul_le_mul_of_nonneg_right (mul_le_mul hu' hz' hz.le hD.le) hD.le
    have t4 := mul_le_mul_of_nonneg_right (mul_le_mul hu' hw' hw.le hD.le) hD.le
    linarith only [t1,t2,t3,t4,mul_le_mul_of_nonneg_right h1 hl.le]
  have h3 : D+2 ≤ 3*D := by linarith
  linarith only [mul_le_mul_of_nonneg_right hg hl.le,
    mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ D+2),
    mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ D^3)]

private lemma diameter_bound {r s t k i j : ℕ}
    (hj : 0 < j) (hi : j < i) (hk : i < k) (hr : 2*k ≤ r)
    (hrs : r < s) (hst : s < t) (h1 : r.choose k = s.choose i)
    (h2 : s.choose i = t.choose j) :
    (r:ℝ) ≤ 30 * (((k:ℝ)-j) + ((t:ℝ)-r))^5 := by
  let D := ((k:ℝ)-j) + ((t:ℝ)-r)
  have hki : 1 ≤ (k:ℝ)-i := by
    have : (i:ℝ) + 1 ≤ k := by exact_mod_cast hk
    linarith
  have hij : 1 ≤ (i:ℝ)-j := by
    have : (j:ℝ) + 1 ≤ i := by exact_mod_cast hi
    linarith
  have hrs' : (r:ℝ) < s := by exact_mod_cast hrs
  have hst' : (s:ℝ) < t := by exact_mod_cast hst
  have hd : 1 ≤ D := by unfold D; linarith
  have ha : 0 < A r k := sub_pos.mpr (pascal_lt (by omega) (by omega))
  have hb : 0 < B r k := sub_pos.mpr (pascal_lt (by omega) (by omega))
  have hs := pascal_slope (hj.trans hi) hk hr hrs h1
  have ht := pascal_slope hj hi (by omega) hst h2
  have hdif : (s:ℝ)-r ≤ D := by unfold D; linarith
  have hco := coarse (by omega : 0 < k) hr (by linarith : 0 < D) (by
    linarith only [hs.1, mul_le_mul_of_nonneg_right hki hb.le, mul_le_mul_of_nonneg_right hdif ha.le])
  have hdet : ((s:ℝ)-r)*((i:ℝ)-j)+1 ≤ ((k:ℝ)-i)*((t:ℝ)-s) := by
    have h' : 0 < A s i := sub_pos.mpr (pascal_lt (by omega) (by omega))
    have e := determinant (by omega : 0 < k-i) (by omega : 0 < i-j) h'
      (b := B s i) (v := s-r) (z := t-s)
    rw [Nat.cast_sub hk.le, Nat.cast_sub hi.le, Nat.cast_sub hrs.le, Nat.cast_sub hst.le] at e
    exact e hs.2 ht.1
  have hv := variation hj (hi.trans hk) hr (hrs.trans hst)
  have hcol := boundColumn ha (by positivity : 0 < (j:ℝ)) hd (by linarith) (by linarith)
    (by linarith) (by unfold D; linarith) (by unfold D; linarith) (by unfold D; linarith)
    hdet hs.1 ht.2 hv.1 hv.2 hco.2
  have h4 : D ≤ D^4 := le_self_pow₀ hd (by decide)
  have h5 : (k:ℝ) ≤ 10*D^4 := by
    have : (k:ℝ) - j ≤ D := by unfold D; linarith
    linarith only [this,hcol,h4]
  change (r:ℝ) ≤ 30 * D^5
  have h6 := mul_le_mul (show D+2 ≤ 3*D by linarith) h5 (by positivity) (by linarith)
  linarith only [hco.1,h6]

theorem OMA.solution : OMA.R_oeis_a003016_R3_H2_R1.H1 := by
  refine ⟨⌈Real.exp (31^6)⌉₊, ?_⟩
  intro t ht n k m i p j hj hi hk hn hm _ he hf hg hdiam
  have ht' : Real.exp (31^6) ≤ (t:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr ht)
  have ht0 := (Real.exp_pos _).trans_le ht'
  have hlog : (31:ℝ)^6 ≤ log t := (Real.le_log_iff_exp_le ht0).mpr ht'
  have hpos : 0 < log t := lt_of_lt_of_le (by norm_num) hlog
  let W := (log t)^((1:ℝ)/6)
  have hw : 0 < W := by unfold W; positivity
  have wp : W^6 = log t := by
    unfold W
    rw [← Real.rpow_mul_natCast hpos.le]
    norm_num
  have wbig : 30 < W := by
    by_contra! h
    have e := pow_le_pow_left₀ hw.le h 6
    linarith only [hlog,wp,e]
  have hn' := orderRows (by omega : 0 < i) hk hn (he.trans hf.symm)
  have hm' := orderRows (by omega : 0 < j) hi hm (hf.trans hg.symm)
  have b := diameter_bound (by omega : 0 < j) hi hk hn hn' hm'
    (he.trans hf.symm) (hf.trans hg.symm)
  have d : (((k-j)+(p-n):ℕ):ℝ) ≤ W :=
    (Nat.cast_le.mpr hdiam).trans (Nat.floor_le hw.le)
  rw [Nat.cast_add,Nat.cast_sub (by omega : j ≤ k),Nat.cast_sub (by omega : n ≤ p)] at d
  have d0 : 0 ≤ ((k:ℝ)-j)+((p:ℝ)-n) :=
    add_nonneg (sub_nonneg.mpr (by exact_mod_cast (hi.trans hk).le))
      (sub_nonneg.mpr (by exact_mod_cast (hn'.trans hm').le))
  have e : (t:ℝ) ≤ 2^n := by rw [← he]; exact_mod_cast Nat.choose_le_two_pow n k
  have u := Real.log_le_log ht0 e
  rw [Real.log_pow] at u
  have p5 := pow_le_pow_left₀ d0 d 5
  have tight := mul_lt_mul_of_pos_right wbig (pow_pos hw 5)
  have log2 := mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
    (show 0 ≤ (n:ℝ) by positivity)
  linarith only [wp,u,log2,b,p5,tight]
