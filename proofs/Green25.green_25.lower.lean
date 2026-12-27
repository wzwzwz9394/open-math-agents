import FormalConjectures.GreensOpenProblems.«25»

/-! A quantitative density increment using simultaneous approximation of the large spectrum. -/

open Finset Filter Asymptotics
open scoped ComplexConjugate

noncomputable section
namespace Lower25
variable {m : ℕ} [NeZero m]

def ch (r : ZMod m) (x : ℕ) := ZMod.stdAddChar ((x : ZMod m) * r)

lemma ch_add (r : ZMod m) (x y : ℕ) : ch r (x+y) = ch r x * ch r y := by
  simp [ch, add_mul, AddChar.map_add_eq_mul]

lemma ch_norm (r : ZMod m) (x : ℕ) : ‖ch r x‖ = 1 := by
  exact AddChar.norm_apply _ _

lemma ch_neg (r : ZMod m) (x : ℕ) : ch (-r) x = conj (ch r x) := by
  simp only [ch, mul_neg, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]

lemma orth {x y : ℕ} (hx : x < m) (hy : y < m) :
    ∑ r : ZMod m, ch r x * ch (-r) y = if x = y then (m : ℂ) else 0 := by
  by_cases h : x = y
  · subst y
    simp [ch, mul_neg, ← AddChar.map_add_eq_mul]
  rw [if_neg h]
  have hn : (x : ZMod m) - y ≠ 0 := by
    intro he
    have := congrArg ZMod.val (sub_eq_zero.mp he)
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, h] at this
  simp only [ch, mul_neg, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← sub_mul]
  exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m hn)

variable {ι : Type}
def ft (S : Finset ι) (f : ι → ℕ) (r : ZMod m) := ∑ x ∈ S, ch r (f x)

lemma parseval (S : Finset ι) (f : ι → ℕ) (hf : ∀ x ∈ S, f x < m) :
    ∑ r : ZMod m, ‖ft S f r‖ ^ 2 =
      ∑ x ∈ S, (m : ℝ) * #{y ∈ S | f y = f x} := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj']
  simp only [ft, map_sum, ← ch_neg, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  rw [mul_comm (m : ℂ), ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun y hy => ?_
  exact orth (hf y hy) (hf x hx)

lemma parseval_inj [DecidableEq ι] (S : Finset ι) (f : ι → ℕ) (hf : ∀ x ∈ S, f x < m)
    (hi : Function.Injective f) :
    ∑ r : ZMod m, ‖ft S f r‖ ^ 2 = (m : ℝ) * #S := by
  rw [parseval S f hf]
  simp +contextual [hi.eq_iff, filter_eq', mul_comm]

def dbl (n : ℕ) := n+n

lemma triple (E B : Finset ℕ) (he : ∀ x ∈ E, x+x < m) (hb : ∀ x ∈ B, x+x < m)
    (p : ℕ → ℕ → Prop) [DecidableRel p]
    (hp : ∀ x ∈ E, ∀ y ∈ E, (∃ z ∈ B, x+y = z+z) ↔ p x y) :
    ∑ r : ZMod m, (ft E id r)^2 * ft B dbl (-r) =
      ∑ x ∈ E, ∑ y ∈ E, if p x y then (m : ℂ) else 0 := by
  simp only [ft, sq, id_eq]
  simp only [sum_mul_sum (s := E) (t := E)]
  simp only [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  rw [sum_comm]
  have hxy : x+y < m := by have := he x hx; have := he y hy; omega
  simp_rw [← ch_add, dbl]
  by_cases h : p x y
  · obtain ⟨z,hz,hz'⟩ := (hp x hx y hy).mpr h
    rw [if_pos h, sum_eq_single_of_mem z hz]
    · rw [orth hxy (hb z hz), if_pos hz']
    · intro w hw hw'
      rw [orth hxy (hb w hw), if_neg (by omega)]
  · rw [if_neg h]
    refine sum_eq_zero fun z hz => ?_
    rw [orth hxy (hb z hz), if_neg (fun heq => h ((hp x hx y hy).mp ⟨z,hz,heq⟩))]

lemma cell (u : ℝ) (hu : |u| ≤ 1) (B : ℕ) (hB : 0 < B) :
    ∃ k : Fin (3*B), (k.val : ℝ) ≤ (u+1)*B ∧ (u+1)*B < k.val+1 := by
  have h := abs_le.mp hu
  have h0 : 0 ≤ (u+1)*B := mul_nonneg (by linarith) (by positivity)
  refine ⟨⟨⌊(u+1)*B⌋₊, (Nat.floor_lt h0).mpr ?_⟩, Nat.floor_le h0,
    Nat.lt_floor_add_one _⟩
  push_cast
  nlinarith [show (0:ℝ) < B by positivity]

lemma tri (a b c : ℂ) : ‖a-c‖ ≤ ‖a-b‖ + ‖b-c‖ := by
  simpa only [dist_eq_norm] using dist_triangle a b c

set_option maxHeartbeats 800000 in
lemma approx (S : Finset (ZMod m)) (M : ℕ) (hM : 0 < M) :
    ∃ d : ℕ, 0 < d ∧ d ≤ (30000*M)^(2*#S) ∧
      ∀ r ∈ S, ∀ i < M, ‖ch r (i*d) - 1‖ ≤ 1/4000 := by
  classical
  let B := 10000*M
  have hB : 0 < B := by unfold B; positivity
  have hu (x : ℕ) (r : S) : |(ch r.val x).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans_eq (ch_norm _ _)
  have hv (x : ℕ) (r : S) : |(ch r.val x).im| ≤ 1 :=
    (Complex.abs_im_le_norm _).trans_eq (ch_norm _ _)
  choose f hf using fun x r => cell _ (hu x r) B hB
  choose g hg using fun x r => cell _ (hv x r) B hB
  let L := (30000*M)^(2*#S)
  let F : Fin (L+1) → (S → Fin (3*B) × Fin (3*B)) := fun x r => (f x r,g x r)
  obtain ⟨x,y,hne,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by
    simp [L, B, pow_mul, sq, ← mul_assoc])
  wlog hlt : x < y generalizing x y
  · exact this y x hne.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  let d := y.val - x.val
  refine ⟨d, Nat.sub_pos_of_lt hlt, by unfold d; exact le_trans (Nat.sub_le ..) (Nat.le_of_lt_succ y.isLt), ?_⟩
  intro r hr i hi
  have h : ‖ch r d - 1‖ * B ≤ 2 := by
    rw [← one_mul ‖ch r d - 1‖, ← ch_norm r x.val, ← norm_mul, mul_sub, mul_one,
      ← ch_add, show x.val+d=y.val from Nat.add_sub_of_le hlt.le]
    obtain ⟨e1,e2⟩ := Prod.mk.inj (congrFun heq ⟨r,hr⟩)
    have a := hf x.val ⟨r,hr⟩
    have b := hg x.val ⟨r,hr⟩
    rw [e1] at a
    rw [e2] at b
    have c := hf y.val ⟨r,hr⟩
    have e := hg y.val ⟨r,hr⟩
    apply (mul_le_mul_of_nonneg_right (Complex.norm_le_abs_re_add_abs_im _) (Nat.cast_nonneg B)).trans
    rw [add_mul, Complex.sub_re, Complex.sub_im, ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) B),
      ← abs_mul, ← abs_mul]
    change _ ≤ (2:ℝ)
    apply le_trans _ (show (1:ℝ)+1 ≤ 2 by norm_num)
    exact add_le_add (abs_le.mpr (by constructor <;> linarith))
      (abs_le.mpr (by constructor <;> linarith))
  have hn (j : ℕ) : ‖ch r (j*d) - 1‖ ≤ j * ‖ch r d - 1‖ := by
    induction j with
    | zero => simp [ch, AddChar.map_zero_eq_one]
    | succ j ih =>
      rw [Nat.succ_mul, ch_add, Nat.cast_succ, add_mul, one_mul]
      apply (tri _ (ch r (j*d)) _).trans
      rw [← mul_sub_one, norm_mul, ch_norm, one_mul, add_comm]
      gcongr
  apply (hn i).trans
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) (norm_nonneg _)).trans
  unfold B at h
  push_cast at h
  linarith

def shift (d : ℕ) (v : ℕ × ℕ) := v.1 + v.2*d

lemma cap {A : Finset ℕ} (ha : ThreeAPFree (A : Set ℕ)) {M d : ℕ} (hd : 0 < d)
    (x : ℕ) : #{v ∈ A ×ˢ range M | shift d v = x} ≤ rothNumberNat M := by
  let T := {v ∈ A ×ˢ range M | shift d v = x}
  let B := T.image Prod.snd
  have hm (j) (hj : j ∈ B) : j < M ∧ ∃ a ∈ A, a+j*d=x := by
    obtain ⟨⟨a,i⟩,h,rfl⟩ := mem_image.mp hj
    obtain ⟨hp,he⟩ := mem_filter.mp h
    obtain ⟨ha',hi⟩ := mem_product.mp hp
    exact ⟨mem_range.mp hi,a,ha',he⟩
  have hB : ThreeAPFree (B : Set ℕ) := by
    intro i hi j hj k hk he
    obtain ⟨a,ha',ea⟩ := (hm _ hi).2
    obtain ⟨b,hb,eb⟩ := (hm _ hj).2
    obtain ⟨c,hc,ec⟩ := (hm _ hk).2
    have e := congrArg (· * d) he
    simp only [add_mul] at e
    have := ha ha' hb hc (by omega)
    exact Nat.eq_of_mul_eq_mul_right hd (by omega)
  apply hB.le_rothNumberNat B (fun j hj => (hm j hj).1)
  apply card_image_of_injOn
  rintro ⟨a,i⟩ hi ⟨b,j⟩ hj he
  have h1 : a+i*d=x := (mem_filter.mp hi).2
  have h2 : b+j*d=x := (mem_filter.mp hj).2
  rw [Prod.mk.injEq]
  change i = j at he
  subst j
  exact ⟨by omega,rfl⟩

lemma diff_bound (S : Finset ι) (f : ι → ℕ) (J : ℕ) (R : ℝ)
    (h : ∀ x ∈ S, f x < J) (hR : ∀ j, (#{x ∈ S | f x = j} : ℝ) ≤ R)
    (r : ZMod m) :
    ‖(R : ℂ) * ft (range J) dbl r - ft S (dbl ∘ f) r‖ ≤ R*J - #S := by
  let c (j : ℕ) := (#{x ∈ S | f x = j} : ℝ)
  have hm : ∀ x ∈ S, f x ∈ range J := fun x hx => mem_range.mpr (h x hx)
  have hc : ∑ j ∈ range J, c j = (#S : ℝ) := by
    unfold c
    norm_cast
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem hm]
  unfold ft
  rw [← sum_fiberwise_of_maps_to hm (fun x => ch r ((dbl ∘ f) x)), mul_sum, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have ht : ∑ j ∈ range J, (R - c j) = R*J - #S := by
    rw [sum_sub_distrib, hc, sum_const, card_range, nsmul_eq_mul, mul_comm]
  rw [← ht]
  refine sum_le_sum fun j hj => ?_
  have hj' : ∑ x ∈ S with f x = j, ch r ((dbl ∘ f) x) = (c j : ℂ) * ch r (dbl j) := by
    rw [sum_congr rfl (g := fun _ => ch r (dbl j)) (fun x hx => by
      rw [Function.comp_apply, (mem_filter.mp hx).2])]
    simp [c]
  rw [hj', ← sub_mul, norm_mul, ch_norm, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hR j))]

lemma smooth (A : Finset ℕ) (M d : ℕ) (r : ZMod m)
    (hr : ∀ i < M, ‖ch r (i*d) - 1‖ ≤ 1/4000) :
    ‖ft (A ×ˢ range M) (dbl ∘ shift d) (-r) - (M : ℂ)*ft A dbl (-r)‖ ≤
      (#A : ℝ)*M/2000 := by
  unfold ft
  rw [sum_product, mul_sum, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  rw [mul_div_assoc, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun x hx => ?_
  have hconst (z : ℂ) : (M:ℂ)*z = ∑ _i ∈ range M, z := by simp
  rw [hconst, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  rw [show (M:ℝ)/2000 = ∑ _i ∈ range M, (1:ℝ)/2000 by simp; ring]
  refine sum_le_sum fun i hi => ?_
  have h : ‖ch (-r) (i*d) - 1‖ ≤ 1/4000 := by
    rw [ch_neg, ← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj]
    exact hr i (mem_range.mp hi)
  simp only [Function.comp_apply, shift, dbl]
  rw [add_add_add_comm x (i*d) x (i*d), ch_add, ch_add _ (i*d), ← mul_sub_one, norm_mul, ch_norm, one_mul]
  apply (tri _ (ch (-r) (i*d)) _).trans
  rw [← mul_sub_one, norm_mul, ch_norm, one_mul]
  linarith

-- 平移后的每个点至多出现 r₃(M) 次。由 Parseval 控制大频率集合上的平方和。
set_option maxHeartbeats 800000 in
lemma mass {E : Finset ℕ} (he : ThreeAPFree (E : Set ℕ))
    {M d : ℕ} (hM : 0 < M) (hd : 0 < d)
    (hs : ∀ x ∈ E ×ˢ range M, shift d x < m) (R : ℝ)
    (hr : (rothNumberNat M : ℝ) ≤ R)
    (S : Finset (ZMod m)) (ha : ∀ r ∈ S, ∀ i < M, ‖ch r (i*d) - 1‖ ≤ 1/4000) :
    (∑ r ∈ S, ‖ft E id r‖ ^ 2) * M ≤ 4*m*R*#E := by
  have hu := parseval (E ×ˢ range M) (shift d) hs
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < M by positivity)
  calc
    _ = ∑ r ∈ S, (‖ft E id r‖ * M)^2 := by
      simp only [sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ r ∈ S, 4*‖ft (E ×ˢ range M) (shift d) r‖ ^ 2 := by
      refine sum_le_sum fun r h => ?_
      let p := ∑ i ∈ range M, ch r (i*d)
      have hp : ‖p - (M:ℂ)‖ ≤ (M:ℝ)/4000 := by
        have e : (M:ℂ) = ∑ _i ∈ range M, (1:ℂ) := by simp
        unfold p
        rw [e, ← sum_sub_distrib]
        apply (norm_sum_le _ _).trans
        apply (sum_le_sum (fun i hi => ha r h i (mem_range.mp hi))).trans
        simp; exact le_of_eq (by ring)
      have hp'' := abs_norm_sub_norm_le p (M:ℂ)
      rw [Complex.norm_natCast] at hp''
      have h1 : (M:ℝ) ≤ 2*‖p‖ := by linarith [(abs_le.mp (hp''.trans hp)).1]
      have e : ft (E ×ˢ range M) (shift d) r = ft E id r * p := by
        simp only [ft, sum_product, shift, ch_add, p, sum_mul_sum, id_eq]
      rw [e, norm_mul, show (4:ℝ) = 2^2 by norm_num, ← mul_pow, mul_left_comm]
      gcongr
    _ ≤ ∑ r : ZMod m, 4*‖ft (E ×ˢ range M) (shift d) r‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
    _ ≤ _ := by
      rw [← mul_sum, hu]
      have hcap (x : ℕ × ℕ) (hx : x ∈ E ×ˢ range M) :
          (m:ℝ)*#{y ∈ E ×ˢ range M | shift d y = shift d x} ≤ (m:ℝ)*R :=
        mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (cap he hd _)).trans hr) (by positivity)
      apply (mul_le_mul_of_nonneg_left (sum_le_sum hcap) (by norm_num : (0:ℝ) ≤ 4)).trans
      simp only [sum_const, card_product, card_range, nsmul_eq_mul, Nat.cast_mul]
      exact le_of_eq (by ring)

-- 比较区间上的常密度与集合 A 在中点变量上的 Fourier 系数。
def err (A : Finset ℕ) (J M : ℕ) (R : ℝ) (r : ZMod m) :=
  (R : ℂ) * ft (range J) dbl (-r) - (M : ℂ) * ft A dbl (-r)

set_option maxHeartbeats 800000 in
lemma energy {A : Finset ℕ} {J M : ℕ} {R : ℝ} (hA : A ⊆ range J)
    (hm : 2*J ≤ m) (hr : 0 ≤ R) (hr' : R ≤ M) :
    ∑ r : ZMod m, ‖err A J M R r‖^2 ≤ 4*(M:ℝ)^2*m*J := by
  have aux (B : Finset ℕ) (hb : B ⊆ range J) :
      ∑ r : ZMod m, ‖ft B dbl (-r)‖^2 ≤ (m:ℝ)*J := by
    rw [← Equiv.sum_comp (Equiv.neg (ZMod m))]
    simp only [Equiv.neg_apply, neg_neg]
    rw [parseval_inj B dbl (fun x hx => by have := mem_range.mp (hb hx); unfold dbl; omega)
      (by intro a b h; unfold dbl at h; omega)]
    gcongr
    simpa using card_le_card hb
  calc
    _ ≤ ∑ r : ZMod m, (2*(M:ℝ)^2*‖ft (range J) dbl (-r)‖^2 +
        2*(M:ℝ)^2*‖ft A dbl (-r)‖^2) := by
      refine sum_le_sum fun r _ => ?_
      unfold err
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr]
      apply (pow_le_pow_left₀ (by positivity) (add_le_add_left
        (mul_le_mul_of_nonneg_right hr' (norm_nonneg _)) _) 2).trans
      nlinarith only [sq_nonneg ((M:ℝ)*‖ft (range J) dbl (-r)‖ - M*‖ft A dbl (-r)‖)]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      linarith only [mul_le_mul_of_nonneg_left (aux A hA) (sq_nonneg (M:ℝ)),
        mul_le_mul_of_nonneg_left (aux _ (Subset.refl _)) (sq_nonneg (M:ℝ))]

set_option maxHeartbeats 800000 in
lemma spec_size {A : Finset ℕ} {J M N q : ℕ} {R T : ℝ}
    (hA : A ⊆ range J) (hm : 2*J ≤ m) (hm' : m ≤ 4*N) (hj : J ≤ 2*N)
    (hr : 0 ≤ R) (hr' : R ≤ M) (ht : 0 < T)
    (hl : (M:ℝ)*N ≤ 8*T*q^2) :
    #{r : ZMod m | T ≤ ‖err A J M R r‖} ≤ 2048*q^4 := by
  classical
  let S : Finset (ZMod m) := {r : ZMod m | T ≤ ‖err A J M R r‖}
  have hu : (#S : ℝ)*T^2 ≤ 2048*(q:ℝ)^4*T^2 := calc
    _ = ∑ _r ∈ S, T^2 := by simp
    _ ≤ ∑ r ∈ S, ‖err A J M R r‖^2 := sum_le_sum fun r h =>
      pow_le_pow_left₀ ht.le (mem_filter.mp h).2 _
    _ ≤ ∑ r : ZMod m, ‖err A J M R r‖^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
    _ ≤ 4*(M:ℝ)^2*m*J := energy hA hm hr hr'
    _ ≤ 4*(M:ℝ)^2*(4*N)*(2*N) := by
      exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul_left (4*M^2) hm') hj
    _ = 32*((M:ℝ)*N)^2 := by ring
    _ ≤ 32*(8*T*(q:ℝ)^2)^2 := by gcongr
    _ = _ := by ring
  exact_mod_cast le_of_mul_le_mul_right hu (by positivity : 0 < T^2)

set_option maxHeartbeats 800000 in
lemma main_term {A E : Finset ℕ} {J M : ℕ} (R : ℝ)
    (ha : ThreeAPFree (A : Set ℕ)) (hA : A ⊆ range J)
    (he : E ⊆ A) (hp : ∀ x ∈ E, ∀ y ∈ E, x%2=y%2) (hm : 2*J ≤ m) :
    ∑ r : ZMod m, (ft E id r)^2 * err A J M R r =
      ((R * (#E:ℝ)^2*m - M*#E*m : ℝ) : ℂ) := by
  have hj (x) (hx : x ∈ range J) : x+x < m := by have := mem_range.mp hx; omega
  have hx (x) (h : x ∈ E) := hj x (hA (he h))
  have h1 := triple E (range J) hx hj (fun _ _ => True) (by
    intro x hx' y hy
    have := mem_range.mp (hA (he hx'))
    have := mem_range.mp (hA (he hy))
    have := hp x hx' y hy
    exact iff_true_intro ⟨(x+y)/2,mem_range.mpr (by omega),by omega⟩)
  have h2 := triple E A hx (fun x h => hj x (hA h)) (fun x y => y = x) (by
    intro x h y h'
    constructor
    · rintro ⟨z,hz,e⟩
      exact (threeAPFree_iff_eq_right.mp ha (he h) hz (he h') e).symm
    · rintro rfl
      exact ⟨_,he h,rfl⟩)
  simp +contextual [sum_ite_eq', nsmul_eq_mul] at h1 h2
  simp only [err, mul_sub, mul_left_comm _ (R:ℂ), mul_left_comm _ (M:ℂ),
    sum_sub_distrib, ← mul_sum]
  rw [h1,h2]
  push_cast
  ring

set_option maxHeartbeats 800000 in
lemma contradiction_of_bounds {A E : Finset ℕ} {J M d : ℕ} {R : ℝ}
    (ha : ThreeAPFree (A : Set ℕ)) (hA : A ⊆ range J)
    (he : E ⊆ A) (hp : ∀ x ∈ E, ∀ y ∈ E, x%2=y%2) (hm : 2*J ≤ m)
    (hM : 0 < M) (hd : 0 < d) (hR : (rothNumberNat M : ℝ) ≤ R)
    (hs : ∀ x ∈ A ×ˢ range M, shift d x < J)
    (hbig : 4*(M:ℝ) ≤ R*#E)
    (hsmall : R*J - #A*M + #A*M/2000 ≤ (M:ℝ)*#E/16)
    (S : Finset (ZMod m)) (hS : ∀ r, r ∈ S ↔ R*#E/8 ≤ ‖err A J M R r‖)
    (hu : ∀ r ∈ S, ∀ i < M, ‖ch r (i*d) - 1‖ ≤ 1/4000) : False := by
  have hr : 0 ≤ R := (Nat.cast_nonneg _).trans hR
  have hmp : (0:ℝ) < M := by positivity
  have hep : (0:ℝ) < #E := pos_of_mul_pos_right (by linarith : 0 < R*#E) hr
  have he' (x) (hx : x ∈ E) : id x < m := by
    have := mem_range.mp (hA (he hx))
    simp only [id_eq]; omega
  have htotal := parseval_inj E id he' Function.injective_id
  have hmass := mass (E := E) (fun _ hx _ hy _ hz => ha (he hx) (he hy) (he hz))
    hM hd (m := m) (fun x hx => by
      have := hs x (product_subset_product he (Subset.refl _) hx); omega) R hR S hu
  have hdiff (r : ZMod m) (h : r ∈ S) : ‖err A J M R r‖ ≤ (M:ℝ)*#E/16 := by
    have hc := diff_bound (A ×ˢ range M) (shift d) J R hs
      (fun j => (Nat.cast_le.mpr (cap ha hd j)).trans hR) (-r)
    rw [card_product, card_range, Nat.cast_mul] at hc
    exact (tri _ _ _).trans ((add_le_add hc (smooth A M d r (hu r h))).trans hsmall)
  have hb : R*(#E:ℝ)^2*m - M*#E*m ≤ (m:ℝ)*#E*(R*#E/8) +
      (∑ r ∈ S, ‖ft E id r‖^2) * ((M:ℝ)*#E/16) := by
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← main_term R ha hA he hp hm]
    apply (norm_sum_le _ _).trans
    rw [← htotal, sum_mul, sum_mul, show S = univ.filter (· ∈ S) by ext; simp,
      sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun r _ => ?_
    rw [norm_mul, norm_pow]
    split_ifs with h
    · exact (mul_le_mul_of_nonneg_left (hdiff r h) (sq_nonneg _)).trans
        (le_add_of_nonneg_left (by positivity))
    · rw [add_zero]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge (mt (hS r).mpr h)) (sq_nonneg _)
  have hm0 : 0 < m := NeZero.pos m
  have hpos : 0 < (M:ℝ)*#E*m := by positivity
  linarith only [hb, mul_le_mul_of_nonneg_right hmass hep.le,
    mul_le_mul_of_nonneg_right hbig (show 0 ≤ (#E:ℝ)*m by positivity), hpos]

lemma parity (A : Finset ℕ) :
    ∃ E ⊆ A, #A ≤ 2*#E ∧ ∀ x ∈ E, ∀ y ∈ E, x%2=y%2 := by
  let P := fun x : ℕ => x%2=0
  have h := Finset.card_filter_add_card_filter_not (s := A) P
  by_cases b : #A ≤ 2*#(A.filter P)
  · refine ⟨_,filter_subset P A,b,fun x hx y hy => ?_⟩
    exact ((mem_filter.mp hx).2 : x%2=0).trans ((mem_filter.mp hy).2 : y%2=0).symm
  · refine ⟨_,filter_subset (fun x => ¬ P x) A,by omega, fun x hx y hy => ?_⟩
    have : x%2≠0 := (mem_filter.mp hx).2
    have : y%2≠0 := (mem_filter.mp hy).2
    omega

-- 若 A 的密度过于接近长度 M 上的上界，平滑后的中点分布就接近均匀分布。
-- 这与同奇偶性的端点在 A 中只能产生平凡三项等差数列矛盾。
set_option maxHeartbeats 800000 in
lemma increment {N M q : ℕ} {δ : ℝ} (hM : 0 < M) (hn : 4*q^2 ≤ N)
    (hsize : 1000*M*(30000*M)^(2*(2048*q^4)) ≤ N)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : 4 ≤ δ*q)
    (hR : (rothNumberNat M : ℝ) ≤ δ*M) :
    (rothNumberNat N : ℝ) ≤ 999/1000*δ*N := by
  obtain ⟨A,hA,hcard,ha⟩ := rothNumberNat_spec N
  rw [← hcard]
  by_contra! h
  obtain ⟨E,he,hec,hp⟩ := parity A
  have hec' : (#A:ℝ) ≤ 2*#E := by exact_mod_cast hec
  have hmp : (0:ℝ) < M := by positivity
  have hqp : (0:ℝ) < q := pos_of_mul_pos_right (by linarith : 0 < δ*q) hδ.le
  have hn' : 4*(q:ℝ)^2 ≤ N := by exact_mod_cast hn
  have hnp : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hn'
  have heq : (N:ℝ) ≤ (#E:ℝ)*q := by
    linarith only [mul_le_mul_of_nonneg_right hq hnp.le,
      mul_lt_mul_of_pos_right h hqp, mul_le_mul_of_nonneg_right hec' hqp.le, hnp]
  have hep : (0:ℝ) < #E := pos_of_mul_pos_left (hnp.trans_le heq) hqp.le
  let R : ℝ := δ*M
  have hr : 0 < R := by unfold R; positivity
  have hr' : R ≤ M := mul_le_of_le_one_left hmp.le hδ'
  have hrq : (M:ℝ) ≤ R*q := by unfold R; nlinarith [mul_le_mul_of_nonneg_right hq hmp.le]
  have hl : (M:ℝ)*N ≤ 8*(R*#E/8)*q^2 := by
    apply (mul_le_mul hrq heq hnp.le (by positivity)).trans
    exact le_of_eq (by ring)
  have hbig : 4*(M:ℝ) ≤ R*#E := by
    apply le_of_mul_le_mul_right _ (pow_pos hqp 2)
    linarith only [hl, mul_le_mul_of_nonneg_left hn' hmp.le]
  let J := N+N/1000
  have hj : J ≤ 2*N := by unfold J; omega
  have hj' : 1000*(J:ℝ) ≤ 1001*N := by exact_mod_cast (show 1000*J ≤ 1001*N by unfold J; omega)
  have hsmall : R*J - #A*M + #A*M/2000 ≤ (M:ℝ)*#E/16 := by
    unfold R
    linarith only [mul_le_mul_of_nonneg_left hj' (show 0 ≤ δ*M by positivity),
      mul_lt_mul_of_pos_right h hmp, mul_le_mul_of_nonneg_right hec' hmp.le,
      show 0 < (M:ℝ)*#E by positivity]
  have hAJ : A ⊆ range J := hA.trans (range_mono (by unfold J; omega))
  have hn0 : 0 < N := by exact_mod_cast hnp
  let _ : NeZero (4*N) := ⟨by positivity⟩
  let S : Finset (ZMod (4*N)) := {r | R*#E/8 ≤ ‖err A J M R r‖}
  have hS : #S ≤ 2048*q^4 :=
    spec_size (m := 4*N) hAJ (by omega) le_rfl hj hr.le hr' (by positivity) hl
  obtain ⟨d,hd,hd',hu⟩ := approx S M hM
  have hlen : 1000*M*d ≤ N := by
    apply le_trans _ hsize
    exact Nat.mul_le_mul_left _ (hd'.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hs (x) (hx : x ∈ A ×ˢ range M) : shift d x < J := by
    obtain ⟨hx,hy⟩ := mem_product.mp hx
    have := mem_range.mp (hA hx)
    have := Nat.mul_le_mul_right d (mem_range.mp hy).le
    rw [mul_assoc] at hlen
    unfold shift J
    omega
  exact contradiction_of_bounds ha hAJ he hp (by omega) hM hd hR hs hbig hsmall S
    (fun r => by simp [S,R]) hu

def exponent (t : ℕ) : ℕ := 10000000*(2^t)^4

def cutoff : ℕ → ℕ
  | 0 => 30000
  | t+1 => cutoff t ^ exponent t

lemma exponent_ge (t : ℕ) :
    2 + 2 * (2 * (2048 * (4*2^t)^4)) ≤ exponent t ∧
    4*(4*2^t)^2 ≤ exponent t ∧ 2 ≤ exponent t := by
  have h : 1 ≤ (2:ℕ)^t := Nat.one_le_pow t 2 (by decide)
  have h' : 1 ≤ ((2:ℕ)^t)^4 := one_le_pow₀ h
  have h'' : ((2:ℕ)^t)^2 ≤ (2^t)^4 := Nat.pow_le_pow_right h (by decide)
  unfold exponent
  rw [mul_pow, mul_pow]
  constructor
  · norm_num; omega
  constructor
  · norm_num; omega
  · omega

lemma cutoff_min (t : ℕ) : 30000 ≤ cutoff t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [cutoff]
    exact ih.trans (Nat.le_self_pow (by have := (exponent_ge t).2.2; omega) _)

lemma cutoff_mono : StrictMono cutoff := by
  apply strictMono_nat_of_lt_succ
  intro t
  have ht := cutoff_min t
  rw [cutoff]
  exact lt_of_eq_of_lt (pow_one _).symm
    (Nat.pow_lt_pow_right (by omega) (show 1 < exponent t from (exponent_ge t).2.2))

set_option maxHeartbeats 800000 in
lemma roth_bound (t : ℕ) {N : ℕ} (hN : cutoff t ≤ N) :
    (rothNumberNat N : ℝ) ≤ (999/1000)^t*N := by
  induction t generalizing N with
  | zero => simpa using rothNumberNat_le N
  | succ t ih =>
    rw [cutoff] at hN
    have ht := cutoff_min t
    have h1 : 1 < cutoff t := by omega
    have h2 : 4*(4*2^t)^2 ≤ N :=
      (exponent_ge t).2.1.trans ((Nat.lt_pow_self h1).le.trans hN)
    have h3 : 1000*cutoff t*(30000*cutoff t)^(2*(2048*(4*2^t)^4)) ≤ N := by
      apply le_trans _ hN
      apply le_trans _ (Nat.pow_le_pow_right h1.le (exponent_ge t).1)
      rw [pow_add, pow_mul (cutoff t) 2, sq]
      gcongr
      omega
    rw [pow_succ']
    apply increment (by omega) h2 h3 (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)) _ (ih le_rfl)
    push_cast
    have h4 : (1:ℝ) ≤ (999/1000 * 2)^t := one_le_pow₀ (by norm_num)
    rw [mul_pow] at h4
    linarith

open Real

set_option maxHeartbeats 800000 in
lemma log_bound (t : ℕ) :
    log (log (cutoff t)) ≤ 10000000*((t:ℝ)+1)^2 := by
  induction t with
  | zero =>
    rw [cutoff]
    push_cast
    have h := log_le_self (show (0:ℝ) ≤ 30000 by norm_num)
    have h' := log_le_self (log_nonneg (show (1:ℝ) ≤ 30000 by norm_num))
    norm_num
    linarith
  | succ t ih =>
    have ht := cutoff_min t
    have hl : 1 < (cutoff t : ℝ) := by exact_mod_cast (show 1 < cutoff t by omega)
    have he := (exponent_ge t).2.2
    have he' : 0 < (exponent t : ℝ) := by exact_mod_cast (show 0 < exponent t by omega)
    rw [cutoff, Nat.cast_pow, log_pow, log_mul he'.ne' (log_pos hl).ne']
    unfold exponent
    push_cast
    rw [log_mul (by norm_num) (by positivity), log_pow, log_pow]
    push_cast
    nlinarith [log_le_self (show (0:ℝ) ≤ 10000000 by norm_num),
      mul_le_mul_of_nonneg_left (log_le_self (show (0:ℝ) ≤ 2 by norm_num)) (Nat.cast_nonneg (α := ℝ) t)]

lemma locate {N t : ℕ} (h : cutoff t ≤ N) :
    ∃ u ≥ t, cutoff u ≤ N ∧ N < cutoff (u+1) := by
  have hx : ∃ i, N < cutoff (i+1) := ⟨N,cutoff_mono.le_apply⟩
  let u := Nat.find hx
  have hu : N < cutoff (u+1) := Nat.find_spec hx
  have ht := cutoff_mono.lt_iff_lt.mp (h.trans_lt hu)
  refine ⟨u,by omega,?_,hu⟩
  by_cases hz : u = 0
  · rw [hz]
    exact (cutoff_mono.monotone (Nat.zero_le _)).trans h
  have hmin := Nat.find_min hx (show u-1 < u by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ u)] at hmin
  exact le_of_not_gt hmin

-- 若 2x 不属于任何同色限制和集，则 x 不能是本色中非平凡三项等差数列的中点。
set_option maxHeartbeats 800000 in
lemma partition_bound {N k : ℕ} (hk : 1 ≤ k ∧ k ≤ N)
    (hb : 2*k*rothNumberNat (N+1) ≤ N) : Green25.Property25 k N := by
  refine ⟨hk.1,hk.2,?_⟩
  intro P hP
  let S := P.parts.biUnion Finset.restrictedSumset
  let B (a : Finset ℕ) := a.filter fun x => x+x ∉ S
  have hfree (a) (ha : a ∈ P.parts) : ThreeAPFree (B a : Set ℕ) := by
    intro x hx y hy z hz h
    by_contra hn
    have hxz : x ≠ z := by omega
    have hmem : (x,z) ∈ a.offDiag :=
      mem_offDiag.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hz).1,hxz⟩
    exact (mem_filter.mp hy).2 (mem_biUnion.mpr
      ⟨a,ha,mem_image.mpr ⟨(x,z),hmem,h⟩⟩)
  have hc (a) (ha : a ∈ P.parts) : #(B a) ≤ rothNumberNat (N+1) := by
    refine (hfree a ha).le_rothNumberNat _ (fun x hx => ?_) rfl
    exact Nat.lt_succ_of_le (mem_Icc.mp (P.le ha (mem_filter.mp hx).1)).2
  let U := P.parts.biUnion B
  have hu : #U ≤ k*rothNumberNat (N+1) := by
    apply card_biUnion_le.trans
    apply (sum_le_sum hc).trans
    simp [hP]
  let I := Icc 1 N
  have hi : U ⊆ I := by
    intro x hx
    obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
    exact P.le ha (mem_filter.mp hx).1
  have hm : #(I \ U) ≤ #S := by
    refine card_le_card_of_injOn dbl ?_ (fun x _ y _ h => by unfold dbl at h; omega)
    intro x hx
    obtain ⟨hi',hu'⟩ := mem_sdiff.mp hx
    obtain ⟨a,ha,hx⟩ := P.exists_mem hi'
    by_contra hn
    exact hu' (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hx,hn⟩⟩)
  have he := card_sdiff_add_card_eq_card hi
  have hcI : #I = N := by simp [I]
  rw [mul_assoc] at hb
  change 10*#S ≥ N
  omega

set_option maxHeartbeats 800000 in
lemma eventual_bound {k : ℕ → ℕ} {C : ℝ} (hc : 0 < C)
    (hk : ∀ᶠ N in atTop, (k N : ℝ) ≤ C * log (log N)^2) :
    ∀ᶠ N in atTop, 2*k N*rothNumberNat (N+1) ≤ N := by
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 4
    (show (0:ℝ) ≤ 999/1000 by norm_num) (by norm_num)).const_mul
      (4*C*10000000^2*3^4)
  rw [mul_zero] at ht
  obtain ⟨t,ht⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))
  filter_upwards [hk, eventually_ge_atTop (cutoff (t+1)),
    (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
      (eventually_ge_atTop (0:ℝ)), eventually_ge_atTop 2] with N hN hn hl h2
  change 0 ≤ log (log (N:ℝ)) at hl
  obtain ⟨u,hu,huN,hNu⟩ := locate hn
  have hN' : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog : log (log (N:ℝ)) ≤ 10000000*(3*(u:ℝ))^2 := by
    apply (log_le_log (log_pos hN') (log_le_log (by positivity) (Nat.cast_le.mpr hNu.le))).trans
    apply (log_bound (u+1)).trans
    push_cast
    have : (1:ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u by omega)
    gcongr
    linarith
  have hku : 4*(k N:ℝ)*(999/1000)^u ≤ 1 := by
    calc
      _ ≤ 4*(C*(10000000*(3*(u:ℝ))^2)^2)*(999/1000)^u := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (hN.trans (by gcongr)) (by norm_num)
      _ = 4*C*10000000^2*3^4*((u:ℝ)^4*(999/1000)^u) := by ring
      _ ≤ 1 := (ht u (by omega)).le
  have hroth := roth_bound u (N := N+1) (by omega)
  push_cast at hroth
  have hfin : 2*(k N:ℝ)*rothNumberNat (N+1) ≤ N := by
    linarith only [mul_le_mul_of_nonneg_left hroth (show 0 ≤ 2*(k N:ℝ) by positivity),
      mul_le_mul_of_nonneg_right hku (show 0 ≤ (N:ℝ)+1 by positivity),hN']
  exact_mod_cast hfin

end Lower25

def OMA.answer : ℕ → ℝ := fun N => Real.log (Real.log N) ^ 2

open Real

set_option maxHeartbeats 800000 in
theorem OMA.solution : Green25.green_25.lower.answer = OMA.answer →
    type_of% @Green25.green_25.lower := by
  intro h
  rw [h]
  have ht : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto Green25.bestLower atTop atTop := tendsto_log_atTop.comp ht
  refine ⟨?_,?_,?_⟩
  · apply IsLittleO.of_bound
    intro c hc
    filter_upwards [hl.eventually (eventually_ge_atTop (1/c)),
      hl.eventually (eventually_ge_atTop (0:ℝ))] with N h1 h0
    change ‖Green25.bestLower N‖ ≤ c * ‖Green25.bestLower N ^ 2‖
    rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp h1) h0]
  · have hb := (Real.isLittleO_pow_log_id_atTop (n := 2)).comp_tendsto ht
    filter_upwards [hl.eventually (eventually_ge_atTop (1:ℝ)),
      hb.bound (show (0:ℝ) < 1 by norm_num),
      ht.eventually (eventually_ge_atTop (0:ℝ))] with N h1 h2 h0
    refine ⟨one_le_pow₀ h1,?_⟩
    change ‖log (log (N:ℝ)) ^ 2‖ ≤ 1 * ‖log (N:ℝ)‖ at h2
    rw [one_mul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (sq_nonneg _)] at h2
    exact h2.trans (log_le_self (Nat.cast_nonneg N))
  · rintro k ⟨hk,hk'⟩
    obtain ⟨C,hC,hb⟩ := hk'.exists_pos
    have hb' : ∀ᶠ N in atTop, (k N : ℝ) ≤ C * log (log N)^2 := by
      filter_upwards [hb.bound] with N hn
      simpa only [OMA.answer, Real.norm_of_nonneg (sq_nonneg _), Real.norm_natCast] using hn
    filter_upwards [hk, Lower25.eventual_bound hC hb'] with N hv hbN
    exact Lower25.partition_bound hv hbN

end
