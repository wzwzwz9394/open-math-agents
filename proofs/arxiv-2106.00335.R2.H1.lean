import OMAReductions.R_arxiv_2106_00335_R2

/-! # Untwisting characters in the abelian case of Conjecture 1.5

At precision 2K, precompose a twisted cocycle with the p^K-power map.
Both the cocycle and the deviation of the action from the identity are
then divisible by p^K. The resulting map is additive, and division
by p^K gives the desired lift. Its continuity follows by descent along
the original cocycle, without assuming continuity of multiplication.
-/

-- Credit: @zebramaster

open OMA.S_arxiv_2106_00335

namespace AbelianLift

private theorem scale {p : ℕ} [Fact p.Prime] {G R : Type} [Group G] [CommRing R]
    (t c : G → R) (tm : ∀ a b, t (a*b) = t a * t b)
    (tc : ∀ a b, c (a*b) = c a + t a * c b)
    (h1 : ∀ a, (p : R) ∣ t a - 1) (h2 : p = 2 → ∀ a, (4 : R) ∣ t a - 1)
    (g : G) (j : ℕ) :
    ((p : R) ^ (j+1) ∣ t (g ^ (p ^ j)) - 1) ∧
      ∃ u : R, c (g ^ (p ^ j)) = (p : R)^j * (c g + (p : R)*u) := by
  have hp := (Fact.out : p.Prime)
  have geometric (a : G) : ∃ v : R,
      (∑ i ∈ Finset.range p, t a ^ i) = (p : R) * (1 + p * v) := by
    have h : (p : R)^2 ∣ (∑ i ∈ Finset.range p, t a ^ i) - p := by
      rcases hp.eq_two_or_odd with e | odd
      · have hfour := h2 e a
        rw [e, Finset.sum_range_succ, Finset.sum_range_one]
        norm_num
        convert hfour using 1
        ring
      · obtain ⟨b, hb⟩ := h1 a
        rw [show t a = 1 + p * b by linear_combination hb]
        simpa only [one_pow, mul_one] using
          odd_sq_dvd_geom_sum₂_sub (1 : R) b (Nat.odd_iff.mpr odd)
    obtain ⟨v, hv⟩ := h
    exact ⟨v, by linear_combination hv⟩
  have powers (a : G) (m : ℕ) (hm : 0 < m) :
      t (a ^ m) = t a ^ m ∧
      c (a ^ m) = (∑ i ∈ Finset.range m, t a ^ i) * c a := by
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | pos
      · simp
      obtain ⟨ht, hc⟩ := ih pos
      rw [pow_succ, tm, tc, ht, hc, pow_succ, Finset.sum_range_succ, add_mul]
      exact ⟨rfl, rfl⟩
  induction j with
  | zero => exact ⟨by simpa using h1 g, 0, by simp⟩
  | succ j ih =>
    obtain ⟨⟨b, hb⟩, u, hu⟩ := ih
    obtain ⟨v, hv⟩ := geometric (g ^ (p ^ j))
    obtain ⟨ht, hc⟩ := powers (g ^ (p ^ j)) p hp.pos
    rw [pow_succ p j, pow_mul, ht, hc, ← geom_sum_mul, hv, hb, hu]
    constructor
    · exact ⟨(1 + p * v) * b, by ring⟩
    · exact ⟨u + v * (c g + p * u), by ring⟩

private lemma cancel_scale {p k : ℕ} [Fact p.Prime] (a b : ZMod (p ^ (k + k)))
    (h : (p : ZMod (p ^ (k + k))) ^ k * a = (p : ZMod (p ^ (k + k))) ^ k * b) :
    ZMod.castHom (pow_dvd_pow p (show k ≤ k+k by omega)) (ZMod (p^k)) a =
      ZMod.castHom (pow_dvd_pow p (show k ≤ k+k by omega)) (ZMod (p^k)) b := by
  have hp := (Fact.out : Nat.Prime p).pos
  rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b] at h ⊢
  rw [map_natCast, map_natCast, ZMod.natCast_eq_natCast_iff]
  apply Nat.ModEq.mul_left_cancel' (c := p^k) (by positivity)
  rw [← pow_add, ← ZMod.natCast_eq_natCast_iff]
  simpa only [Nat.cast_mul, Nat.cast_pow] using h

/-- Recover an ordinary character from a twisted cocycle at twice the precision. -/
private theorem lift_character {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
    (hab : ∀ g h : G, g * h = h * g) (θ : G →* ℤ_[p]ˣ)
    (ht : IsTorsionFreeOrientation p θ) (hc : IsOneCyclotomic p θ)
    (k : ℕ) (hk : 1 ≤ k) (χ : G → ZMod p) (hχ : IsCharacter p χ) :
    ∃ x : G → ZMod (p^k), Continuous x ∧
      (∀ a b, x (a * b) = x a + x b) ∧ ∀ a, ((x a).val : ZMod p) = χ a := by
  classical
  let R := ZMod (p ^ (k + k))
  obtain ⟨f, hf, hmul, hred⟩ := hc ⊤ isClosed_univ (k+k) (by omega) (fun a => χ a.1)
    (hχ.1.comp continuous_subtype_val) (fun a b => hχ.2 a.1 b.1)
  let c : G → R := fun g => f ⟨g, Subgroup.mem_top g⟩
  let t : G → R := fun g => PadicInt.toZModPow (k+k) (θ g : ℤ_[p])
  have cc : Continuous c := hf.comp (continuous_id.subtype_mk _)
  have tm : ∀ a b, t (a*b) = t a * t b := by
    intro a b
    simp only [t, map_mul, Units.val_mul]
  have tc : ∀ a b, c (a*b) = c a + t a * c b :=
    fun a b => hmul ⟨a, Subgroup.mem_top a⟩ ⟨b, Subgroup.mem_top b⟩
  have h1 (a : G) : (p : R) ∣ t a - 1 := by
    simpa only [t, map_sub, map_natCast, map_one] using
      map_dvd (PadicInt.toZModPow (k+k)) (ht.2.1 a)
  have h2 (e : p = 2) (a : G) : (4 : R) ∣ t a - 1 := by
    simpa only [t, map_sub, map_ofNat, map_one] using
      map_dvd (PadicInt.toZModPow (k+k)) (ht.2.2 e a)
  have bounds (a : G) := scale t c tm tc h1 h2 a k
  choose u hu using fun g => (bounds g).2
  let d : G → R := fun g => c g + p * u g
  let π := ZMod.castHom (pow_dvd_pow p (show k ≤ k+k by omega)) (ZMod (p^k))
  let x : G → ZMod (p^k) := fun g => π (d g)
  have he (a : G) : (p : R)^k * d a = c (a ^ (p ^ k)) := (hu a).symm
  refine ⟨x, ?_, ?_, ?_⟩
  · have hx : Function.FactorsThrough x c := by
      intro a b h
      apply cancel_scale (p := p) (k := k)
      rw [he, he]
      suffices ∀ n : ℕ, c (a ^ n) = c (b ^ n) from this _
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ' a, tc, ih, ← tc, hab a, tc, h, ← tc, pow_succ]
    have heq : x = Function.extend c x (fun _ => 0) ∘ c :=
      funext fun a => (hx.extend_apply (fun _ => 0) a).symm
    rw [heq]
    exact (continuous_of_discreteTopology).comp cc
  · intro a b
    change π (d (a*b)) = π (d a) + π (d b)
    rw [← map_add]
    apply cancel_scale (p := p) (k := k)
    rw [he (a*b), mul_add _ (d a) (d b), he a, he b, (show Commute a b from hab a b).mul_pow, tc]
    congr 1
    apply sub_eq_zero.mp
    rw [← sub_one_mul]
    obtain ⟨v, hv⟩ := (pow_dvd_pow (p : R) (Nat.le_succ k)).trans (bounds a).1
    have hz : (p : R)^k * (p : R)^k = 0 := by
      rw [← pow_add, ← Nat.cast_pow]
      exact ZMod.natCast_self _
    rw [hv, ← he, mul_mul_mul_comm, hz, zero_mul]
  · intro a
    let ρ := ZMod.castHom (show p ∣ p^k from dvd_pow_self p (by omega)) (ZMod p)
    have rv (z : ZMod (p^k)) : (z.val : ZMod p) = ρ z := by
      rw [← map_natCast ρ, ZMod.natCast_zmod_val]
    rw [rv]
    change ρ (π (c a + p * u a)) = χ a
    rw [map_add, map_mul, map_natCast, map_add, map_mul, map_natCast,
      ZMod.natCast_self, zero_mul, add_zero]
    rw [← ZMod.natCast_zmod_val (c a), map_natCast, map_natCast]
    exact hred ⟨a, Subgroup.mem_top a⟩

-- Matrix construction and assembly criterion adapted from @SirMacke.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/07a66a1ee3534ca120f47ea2787254049e80a0d9/reductions/arxiv-2106.00335.R2.lean#L256-L551 (via LTS Wiki)
section Abelian
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- The superdiagonal matrix with entries `l`. -/
private lemma supE_pow_ne (l : Fin n → ZMod p) (m : ℕ) (i j : Fin (n + 1))
    (h : ((Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p)) ^ m) i j ≠ 0) : (j : ℕ) = i + m := by
  induction m generalizing j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply] at h
    split_ifs at h with hij
    · subst hij; simp
    · exact absurd rfl h
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 : ((Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p)) ^ m) i k ≠ 0 := left_ne_zero_of_mul hk
    have h2 : (Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p)) k j ≠ 0 := right_ne_zero_of_mul hk
    have e1 := ih k h1
    have e2 : (j : ℕ) = k + 1 := by
      by_contra hc
      exact h2 (by simp [Matrix.of_apply, hc])
    omega

private lemma supE_pow_eq_zero (l : Fin n → ZMod p) (m : ℕ) (hm : n + 1 ≤ m) : (Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p)) ^ m = 0 := by
  ext i j
  by_contra h
  have := supE_pow_ne l m i j h
  have := j.2
  simp only [Matrix.zero_apply] at *
  omega

section Tri
variable {R : Type} [CommRing R] {m : ℕ}

private lemma mul_upper {A B : Matrix (Fin m) (Fin m) R} (hA : (∀ i j, j < i → A i j = 0)) (hB : (∀ i j, j < i → B i j = 0)) :
    (∀ i j, j < i → (A * B) i j = 0) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases lt_or_ge k i with h | h
  · rw [hA i k h, zero_mul]
  · rw [hB k j (lt_of_lt_of_le hij h), mul_zero]

private lemma mul_diag {A B : Matrix (Fin m) (Fin m) R} (hA : (∀ i j, j < i → A i j = 0)) (hB : (∀ i j, j < i → B i j = 0)) (i : Fin m) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hA i k h, zero_mul]
    · rw [hB k i h, mul_zero]
  · simp

private lemma mul_super {A B : Matrix (Fin m) (Fin m) R} (hA : (∀ i j, j < i → A i j = 0)) (hB : (∀ i j, j < i → B i j = 0)) (i j : Fin m)
    (hij : (j : ℕ) = i + 1) : (A * B) i j = A i i * B i j + A i j * B j j := by
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  rw [Matrix.mul_apply, Finset.sum_eq_add i j hne]
  · intro k _ hk
    rcases lt_or_ge k i with h | h
    · rw [hA i k h, zero_mul]
    · have : j < k := by
        have h1 : k ≠ i := hk.1
        have h2 : k ≠ j := hk.2
        have h3 : (i : ℕ) < k := lt_of_le_of_ne h (fun e => h1 (Fin.ext e.symm))
        have h4 : (k : ℕ) ≠ j := fun e => h2 (Fin.ext e)
        show (j : ℕ) < k
        omega
      rw [hB k j this, mul_zero]
  · simp
  · simp

end Tri

private lemma one_add_supE_pow_period (l : Fin n → ZMod p) (K : ℕ) (hK : n + 1 ≤ p ^ K) :
    (1 + (Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p))) ^ (p ^ K) = 1 := by
  have : CharP (Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p)) p := inferInstance
  rw [add_pow_char_pow_of_commute (p := p) (n := K) (Commute.one_left ((Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p)))), one_pow, supE_pow_eq_zero l _ hK, add_zero]

private lemma upper_one_add_supE (l : Fin n → ZMod p) : (∀ i j, j < i → (1 + (Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p))) i j = 0) := by
  intro i j hij
  have h1 : i ≠ j := fun h => by rw [h] at hij; exact lt_irrefl _ hij
  have h2 : ¬ (j : ℕ) = i + 1 := by have : (j : ℕ) < i := hij; omega
  simp [Matrix.of_apply, h1, h2]

private lemma pow_props (l : Fin n → ZMod p) (x : ℕ) :
    (∀ i j, j < i → ((1 + (Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p))) ^ x) i j = 0) ∧ (∀ i, ((1 + (Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p))) ^ x) i i = 1) ∧
      ∀ (h : Fin n), ((1 + (Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p))) ^ x) h.castSucc h.succ = (x : ZMod p) * l h := by
  induction x with
  | zero =>
    refine ⟨fun i j hij => ?_, fun i => by simp, fun h => ?_⟩
    · have : i ≠ j := fun e => by rw [e] at hij; exact lt_irrefl _ hij
      simp [this]
    · have : h.castSucc ≠ h.succ := Fin.castSucc_lt_succ.ne
      simp [this]
  | succ x ih =>
    obtain ⟨hU, hD, hS⟩ := ih
    have hU1 := upper_one_add_supE l
    refine ⟨?_, fun i => ?_, fun h => ?_⟩
    · rw [pow_succ]; exact mul_upper hU hU1
    · rw [pow_succ, mul_diag hU hU1, hD]
      simp [Matrix.of_apply]
    · rw [pow_succ, mul_super hU hU1 _ _ (by simp), hD, hS]
      have h4 : h.castSucc ≠ h.succ := Fin.castSucc_lt_succ.ne
      simp [Matrix.of_apply, h4]
      ring

/-- Massey vanishing along a line: `α_h = l_h * x mod p` for an additive continuous
`x : G → ZMod (p ^ K)` with `n + 1 ≤ p ^ K`. -/
private lemma massey_of_line {G : Type} [Group G] [TopologicalSpace G] (K : ℕ) (hK : n + 1 ≤ p ^ K)
    (x : G → ZMod (p ^ K)) (hxc : Continuous x) (hxa : ∀ a b, x (a * b) = x a + x b)
    (l : Fin n → ZMod p) :
    MasseyProductVanishes p n (fun h g => l h * ((x g).val : ZMod p)) := by
  have hK0 : NeZero (p ^ K) := ⟨by have := (Fact.out : p.Prime).pos; positivity⟩
  have hper := one_add_supE_pow_period l K hK
  have hpow : ∀ a b : ℕ, (1 + (Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p))) ^ ((a + b) % p ^ K) = (1 + (Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p))) ^ a * (1 + (Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p))) ^ b := by
    intro a b
    rw [← pow_add]
    conv_rhs => rw [← Nat.mod_add_div (a + b) (p ^ K), pow_add, pow_mul, hper, one_pow, mul_one]
  let ρ : G →* Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p) :=
    { toFun := fun g => (1 + (Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p))) ^ (x g).val
      map_one' := by
        have h1 : x 1 = 0 := by
          have h2 := hxa 1 1
          simp only [mul_one] at h2
          exact left_eq_add.mp h2
        simp [h1]
      map_mul' := by
        intro a b
        show (1 + (Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p))) ^ (x (a * b)).val = _
        rw [hxa, ZMod.val_add, hpow] }
  refine ⟨ρ, fun i j => ?_, fun g i j hij => (pow_props l _).1 i j hij,
    fun g i => (pow_props l _).2.1 i, fun h g => ?_⟩
  · exact (continuous_of_discreteTopology
      (f := fun y : ZMod (p ^ K) => ((1 + (Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p))) ^ y.val) i j)).comp hxc
  · show ((1 + (Matrix.of fun (i j : Fin (n + 1)) => if h : (j : ℕ) = i + 1 then l ⟨i, by omega⟩ else (0 : ZMod p))) ^ (x g).val) h.castSucc h.succ = _
    rw [(pow_props l _).2.2 h, mul_comm]




/-- In an abelian group a vanishing cup product forces `α ∧ β = 0`. -/
private lemma cup_symm {p : ℕ} {G : Type} [Group G] [TopologicalSpace G] (hab : ∀ g h : G, g * h = h * g)
    {α β : G → ZMod p} (hc : CupProductVanishes p α β) (g h : G) : α g * β h = α h * β g := by
  obtain ⟨f, _, hf⟩ := hc
  rw [hf g h, hf h g, hab g h]
  ring

/-- Two characters with `α ∧ β = 0` and `α ≠ 0` are proportional. -/
private lemma prop_of_wedge {p : ℕ} [Fact p.Prime] {G : Type} {α β : G → ZMod p}
    (hw : ∀ g h, α g * β h = α h * β g) (g₀ : G) (hg₀ : α g₀ ≠ 0) :
    ∀ h, β h = (β g₀ / α g₀) * α h := by
  intro h
  have := hw g₀ h
  field_simp
  linear_combination this


section Split
variable {G : Type} [Group G] [TopologicalSpace G] {a b n : ℕ} (hn : n + 1 = (a + 1) + (b + 1))

private lemma eqv_symm_lt (i : Fin (n + 1)) (hi : (i : ℕ) < a + 1) :
    (finSumFinEquiv.trans (finCongr hn.symm)).symm i = Sum.inl ⟨i, hi⟩ := by
  apply (finSumFinEquiv.trans (finCongr hn.symm)).injective
  rw [Equiv.apply_symm_apply]
  ext; simp

private lemma eqv_symm_ge (i : Fin (n + 1)) (hi : a + 1 ≤ (i : ℕ)) :
    (finSumFinEquiv.trans (finCongr hn.symm)).symm i = Sum.inr ⟨i - (a + 1), by have := i.2; omega⟩ := by
  apply (finSumFinEquiv.trans (finCongr hn.symm)).injective
  rw [Equiv.apply_symm_apply]
  ext; simp; omega

private lemma massey_split (α₁ : Fin a → G → ZMod p) (α₂ : Fin b → G → ZMod p) (α : Fin n → G → ZMod p)
    (h₁ : MasseyProductVanishes p a α₁) (h₂ : MasseyProductVanishes p b α₂)
    (hlt : ∀ h : Fin n, ∀ hh : (h : ℕ) < a, α h = α₁ ⟨h, hh⟩)
    (heq : ∀ h : Fin n, (h : ℕ) = a → α h = 0)
    (hgt : ∀ h : Fin n, ∀ hh : a < (h : ℕ), α h = α₂ ⟨h - (a + 1), by have := h.2; omega⟩) :
    MasseyProductVanishes p n α := by
  obtain ⟨ρ₁, c₁, l₁, d₁, s₁⟩ := h₁
  obtain ⟨ρ₂, c₂, l₂, d₂, s₂⟩ := h₂
  let E := Matrix.reindexAlgEquiv (ZMod p) (ZMod p) (finSumFinEquiv.trans (finCongr hn.symm))
  have hE : ∀ (M : Matrix (Fin (a + 1) ⊕ Fin (b + 1)) (Fin (a + 1) ⊕ Fin (b + 1)) (ZMod p)) i j,
      E M i j = M ((finSumFinEquiv.trans (finCongr hn.symm)).symm i) ((finSumFinEquiv.trans (finCongr hn.symm)).symm j) := by
    intro M i j; simp [E, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply]
  let ρ : G →* Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p) :=
    { toFun := fun g => E (Matrix.fromBlocks (ρ₁ g) 0 0 (ρ₂ g))
      map_one' := by simp [Matrix.fromBlocks_one]
      map_mul' := by
        intro x y
        rw [← map_mul, Matrix.fromBlocks_multiply]
        simp }
  have hρ : ∀ g i j, ρ g i j =
      Matrix.fromBlocks (ρ₁ g) 0 0 (ρ₂ g) ((finSumFinEquiv.trans (finCongr hn.symm)).symm i) ((finSumFinEquiv.trans (finCongr hn.symm)).symm j) := fun g i j => hE _ i j
  refine ⟨ρ, fun i j => ?_, fun g i j hij => ?_, fun g i => ?_, fun h g => ?_⟩
  · simp only [hρ]
    rcases ((finSumFinEquiv.trans (finCongr hn.symm)).symm i) with i' | i' <;> rcases ((finSumFinEquiv.trans (finCongr hn.symm)).symm j) with j' | j'
    · exact c₁ i' j'
    · exact continuous_const
    · exact continuous_const
    · exact c₂ i' j'
  · rw [hρ]
    rcases lt_or_ge (i : ℕ) (a + 1) with hi | hi <;> rcases lt_or_ge (j : ℕ) (a + 1) with hj | hj
    · rw [eqv_symm_lt hn i hi, eqv_symm_lt hn j hj]
      exact l₁ g _ _ (by show (j : ℕ) < i; exact hij)
    · rw [eqv_symm_lt hn i hi, eqv_symm_ge hn j hj]; rfl
    · rw [eqv_symm_ge hn i hi, eqv_symm_lt hn j hj]; rfl
    · rw [eqv_symm_ge hn i hi, eqv_symm_ge hn j hj]
      exact l₂ g _ _ (by show (j : ℕ) - (a + 1) < i - (a + 1); have : (j : ℕ) < i := hij; omega)
  · rw [hρ]
    rcases lt_or_ge (i : ℕ) (a + 1) with hi | hi
    · rw [eqv_symm_lt hn i hi]; exact d₁ g _
    · rw [eqv_symm_ge hn i hi]; exact d₂ g _
  · rw [hρ]
    rcases lt_trichotomy (h : ℕ) a with hh | hh | hh
    · rw [eqv_symm_lt hn _ (by simp; omega), eqv_symm_lt hn _ (by simp; omega), hlt h hh]
      have := s₁ ⟨h, hh⟩ g
      simpa using this
    · rw [eqv_symm_lt hn _ (by simp; omega), eqv_symm_ge hn _ (by simp; omega), heq h hh]
      rfl
    · rw [eqv_symm_ge hn _ (by simp; omega), eqv_symm_ge hn _ (by simp; omega), hgt h hh]
      have := s₂ ⟨h - (a + 1), by have := h.2; omega⟩ g
      rw [Matrix.fromBlocks_apply₂₂, ← this]
      have e1 : (⟨(h.castSucc : ℕ) - (a + 1), by simp; omega⟩ : Fin (b + 1)) =
          (⟨(h : ℕ) - (a + 1), by have := h.2; omega⟩ : Fin b).castSucc := by
        apply Fin.ext; simp
      have e2 : (⟨(h.succ : ℕ) - (a + 1), by simp; omega⟩ : Fin (b + 1)) =
          (⟨(h : ℕ) - (a + 1), by have := h.2; omega⟩ : Fin b).succ := by
        apply Fin.ext; simp; omega
      rw [e1, e2]

end Split


section Assemble
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]

private lemma massey_trivial_len0 (α : Fin 0 → G → ZMod p) : MasseyProductVanishes p 0 α :=
  ⟨1, fun _ _ => continuous_const, fun g i j h => by
    have := i.2; have := j.2; exfalso; omega, fun g i => by simp, fun h => h.elim0⟩

omit [Fact p.Prime] in
private lemma massey_congr {n : ℕ} {α β : Fin n → G → ZMod p} (h : ∀ i g, α i g = β i g)
    (hα : MasseyProductVanishes p n α) : MasseyProductVanishes p n β := by
  obtain ⟨ρ, c, l, d, s⟩ := hα
  exact ⟨ρ, c, l, d, fun i g => (s i g).trans (h i g)⟩

/-- The abelian case when every character lifts additively to `ZMod (p ^ K)`. -/
private lemma massey_abelian (hab : ∀ g h : G, g * h = h * g) (K : ℕ)
    (lift : ∀ χ : G → ZMod p, IsCharacter p χ → ∃ x : G → ZMod (p ^ K), Continuous x ∧
      (∀ a b, x (a * b) = x a + x b) ∧ ∀ a, ((x a).val : ZMod p) = χ a) :
    ∀ n : ℕ, n + 1 ≤ p ^ K → ∀ α : Fin n → G → ZMod p, (∀ i, IsCharacter p (α i)) →
      (∀ i j : Fin n, j.val = i.val + 1 → CupProductVanishes p (α i) (α j)) →
      MasseyProductVanishes p n α := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hK α hα hcup
  by_cases hz : ∃ i : Fin n, ∀ g, α i g = 0
  · obtain ⟨i, hi⟩ := hz
    have hn : n + 1 = ((i : ℕ) + 1) + ((n - 1 - i) + 1) := by have := i.2; omega
    refine massey_split (a := i) (b := n - 1 - i) hn
      (fun h => α ⟨h, by have := h.2; have := i.2; omega⟩)
      (fun h => α ⟨h + (i + 1), by have := h.2; have := i.2; omega⟩) α ?_ ?_ ?_ ?_ ?_
    · refine ih i i.2 (by omega) _ (fun h => hα _) fun h j hj => hcup _ _ hj
    · refine ih (n - 1 - i) (by have := i.2; omega) (by have := i.2; omega) _ (fun h => hα _)
        fun h j hj => hcup _ _ (by simp; omega)
    · intro h hh; rfl
    · intro h hh; funext g
      rw [show h = i from Fin.ext hh]; exact hi g
    · intro h hh
      congr 1; apply Fin.ext; simp; omega
  · push Not at hz
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; exact massey_trivial_len0 α
    let i₀ : Fin n := ⟨0, hpos⟩
    obtain ⟨g₀, hg₀⟩ := hz i₀
    -- every α i is a nonzero multiple of α i₀
    have hmul : ∀ k : ℕ, ∀ hk : k < n, ∃ c : ZMod p, ∀ g, α ⟨k, hk⟩ g = c * α i₀ g := by
      intro k
      induction k with
      | zero => intro hk; exact ⟨1, fun g => by simp [i₀]⟩
      | succ k ihk =>
        intro hk
        obtain ⟨c, hc⟩ := ihk (by omega)
        obtain ⟨g₁, hg₁⟩ := hz ⟨k, by omega⟩
        have hw := cup_symm hab (hcup ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl)
        have hp := prop_of_wedge hw g₁ hg₁
        refine ⟨(α ⟨k + 1, hk⟩ g₁ / α ⟨k, by omega⟩ g₁) * c, fun g => ?_⟩
        rw [hp g, hc g]; ring
    choose c hc using hmul
    obtain ⟨x, hxc, hxa, hxv⟩ := lift (α i₀) (hα i₀)
    refine massey_congr (fun h g => ?_) (massey_of_line K hK x hxc hxa (fun h => c h h.2))
    show c h h.2 * ((x g).val : ZMod p) = α h g
    rw [hxv g, ← hc h h.2 g]

end Assemble

end Abelian

end AbelianLift

theorem OMA.solution : OMA.R_arxiv_2106_00335_R2.H1 := by
  intro p hp G _ _ hab θ _ htf hcyc n _ α hα hcup
  have hg : n + 1 ≤ p ^ (n + 1) :=
    (Nat.lt_two_pow_self (n := n+1)).le.trans (Nat.pow_le_pow_left hp.out.two_le _)
  exact AbelianLift.massey_abelian hab (n+1)
    (AbelianLift.lift_character hab θ htf hcyc (n+1) (Nat.succ_pos _)) n hg α hα hcup
