import OMAReductions.R_crooked_nonquadratic_R1_H1_R1

/-!
# Every crooked function on `𝔽₂⁴` is quadratic

Proof of `OMA.R_crooked_nonquadratic_R1_H1_R1.H1` (dimension `n = 4`).
For every nonzero `w ∈ 𝔽₂⁴`, let `f(y) = w ⬝ᵥ F(y)`. Because `F` is crooked and APN,
for every `d ≠ 0` the derivative `D_d F` is 2-to-1 onto the affine hyperplane
`{z | π(d) ⬝ᵥ z = c(d)}`. Thus `∑_y (-1)^(D_d f(y)) = 0` whenever `π(d) ≠ w`.

Fix linearly independent `a, b, x ∈ 𝔽₂⁴`, spanning the 3-dimensional subspace `V` of size 8.
We prove `∑_{y ∈ V} f(y) = 0` in `ZMod 2` for every nonzero `w`:
- **Case 1 (`∃ d ≠ 0, π(d) = w`)**: then `f(y) + f(y + d) = c(d)` for all `y`.
  - If `d ∈ V`, pairing `y` with `y + d` partitions `V` into 4 pairs, giving `4 * c(d) = 0`.
  - If `d ∉ V` and `π(a) = w`, reduce to the previous case with `d := a`.
  - If `d ∉ V` and `π(a) ≠ w`, `D_a f` is constant on the 4 cosets of `span(a, d)`, so
    `0 = ∑_y (-1)^(D_a f(y)) = 4 * ∑_{u ∈ {0, b, x, b+x}} (-1)^(D_a f(u))`, forcing
    `∑_{u ∈ {0, b, x, b+x}} D_a f(u) = 0`.
- **Case 2 (`∀ d ≠ 0, π(d) ≠ w`)**: then `f` is bent on `𝔽₂⁴`, so every Walsh coefficient
  `W_f(α)` satisfies `W_f(α)^2 = 16`, hence `W_f(α) ∈ {4, -4}`. Picking a nonzero `β ⊥ V`,
  `W_f(0) + W_f(β) = 2 * ∑_{y ∈ V} (-1)^(f(y))` is divisible by 8, so
  `8 - 2 * ∑_{y ∈ V} (f y).val ≡ 0 (mod 4)`, giving `∑_{y ∈ V} f(y) = 0` in `ZMod 2`.

Evaluating at the four standard basis vectors `w = e_i` yields
`Der F a x + Der F a (x + b) = Der F a 0 + Der F a b`.
-/

namespace OMA_crooked_h1_aux

open OMA.S_crooked_nonquadratic Finset

private abbrev V4 := Fin 4 → ZMod 2
private abbrev T3 := ZMod 2 × ZMod 2 × ZMod 2

private lemma z2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · left; rfl
  · right; rfl

private lemma z2_add_self (z : ZMod 2) : z + z = 0 := CharTwo.add_self_eq_zero z

private lemma z2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y := by
  rcases z2_cases x with rfl | rfl <;> rcases z2_cases y with rfl | rfl <;> simp_all

private lemma add_self4 (x : V4) : x + x = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (x i)

private lemma eq_of_add_eq_zero4 {x y : V4} (h : x + y = 0) : x = y := by
  calc x = x + 0 := (add_zero x).symm
    _ = x + (y + y) := by rw [add_self4]
    _ = (x + y) + y := (add_assoc x y y).symm
    _ = 0 + y := by rw [h]
    _ = y := zero_add y

private lemma add_cancel_left4 (x y : V4) : x + (x + y) = y := by
  rw [← add_assoc, add_self4, zero_add]

private lemma z2_sum_univ (g : ZMod 2 → ℤ) : (∑ t : ZMod 2, g t) = g 0 + g 1 := by
  have h : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [h, Finset.sum_pair (by decide)]

private lemma z2_sum_univ_z2 (g : ZMod 2 → ZMod 2) : (∑ t : ZMod 2, g t) = g 0 + g 1 := by
  have h : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [h, Finset.sum_pair (by decide)]

private lemma sgn_add (x y : ZMod 2) :
    (-1 : ℤ) ^ (x + y).val = (-1 : ℤ) ^ x.val * (-1 : ℤ) ^ y.val := by
  rcases z2_cases x with rfl | rfl <;> rcases z2_cases y with rfl | rfl <;> decide

private lemma sgn_eq_one_sub (x : ZMod 2) :
    (-1 : ℤ) ^ x.val = 1 - 2 * (x.val : ℤ) := by
  rcases z2_cases x with rfl | rfl <;> decide

private lemma sgn_eq_ite (x : ZMod 2) :
    (-1 : ℤ) ^ x.val = if x = 0 then 1 else -1 := by
  rcases z2_cases x with rfl | rfl <;> decide

private lemma one_add_sgn (x : ZMod 2) :
    1 + (-1 : ℤ) ^ x.val = if x = 0 then 2 else 0 := by
  rcases z2_cases x with rfl | rfl <;> decide

private lemma sgn_hyperplane_identity (p c q : ZMod 2) :
    2 * (if p = c then (-1 : ℤ) ^ q.val else 0) =
      (-1 : ℤ) ^ q.val + (-1 : ℤ) ^ c.val * (-1 : ℤ) ^ (q + p).val := by
  rcases z2_cases p with rfl | rfl <;> rcases z2_cases c with rfl | rfl <;>
    rcases z2_cases q with rfl | rfl <;> decide

private lemma sum_z2_four_eq_zero {z1 z2 z3 z4 : ZMod 2}
    (h : (-1 : ℤ) ^ z1.val + (-1 : ℤ) ^ z2.val + (-1 : ℤ) ^ z3.val + (-1 : ℤ) ^ z4.val = 0) :
    z1 + z2 + z3 + z4 = 0 := by
  rcases z2_cases z1 with rfl | rfl <;> rcases z2_cases z2 with rfl | rfl <;>
    rcases z2_cases z3 with rfl | rfl <;> rcases z2_cases z4 with rfl | rfl <;>
    first | decide | (simp only [show (1 : ZMod 2).val = 1 by decide] at h; norm_num at h)

private lemma sum_sgn_dot_eq_zero {u : V4} (hu : u ≠ 0) :
    (∑ z : V4, (-1 : ℤ) ^ (dotProduct u z).val) = 0 := by
  have hex : ∃ i : Fin 4, u i ≠ 0 := by
    by_contra h
    apply hu
    funext i
    by_contra hi
    exact h ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hex
  have hui : u i = 1 := (z2_cases (u i)).resolve_left hi
  let e : V4 := Pi.single i 1
  have hue : dotProduct u e = 1 := by
    simp [e, dotProduct_single, hui]
  have hshift :
      (∑ z : V4, (-1 : ℤ) ^ (dotProduct u z).val) =
        -(∑ z : V4, (-1 : ℤ) ^ (dotProduct u z).val) := by
    calc (∑ z : V4, (-1 : ℤ) ^ (dotProduct u z).val)
        = ∑ z : V4, (-1 : ℤ) ^ (dotProduct u (z + e)).val :=
            (Equiv.sum_comp (Equiv.addRight e)
              (fun z : V4 => (-1 : ℤ) ^ (dotProduct u z).val)).symm
      _ = ∑ z : V4, -((-1 : ℤ) ^ (dotProduct u z).val) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [dotProduct_add, hue, sgn_add]
            have h1 : (-1 : ℤ) ^ (1 : ZMod 2).val = -1 := by decide
            rw [h1, mul_neg_one]
      _ = -(∑ z : V4, (-1 : ℤ) ^ (dotProduct u z).val) :=
            Finset.sum_neg_distrib (fun z : V4 => (-1 : ℤ) ^ (dotProduct u z).val)
  omega

private lemma card_filter_dot_eq_zero {β : V4} (hβ : β ≠ 0) :
    (Finset.univ.filter (fun z : V4 => dotProduct β z = 0)).card = 8 := by
  have hs : (∑ z : V4, (-1 : ℤ) ^ (dotProduct β z).val) = 0 := sum_sgn_dot_eq_zero hβ
  have heq : (∑ z : V4, (-1 : ℤ) ^ (dotProduct β z).val) =
      ((Finset.univ.filter (fun z : V4 => dotProduct β z = 0)).card : ℤ) -
      ((Finset.univ.filter (fun z : V4 => ¬ dotProduct β z = 0)).card : ℤ) := by
    calc (∑ z : V4, (-1 : ℤ) ^ (dotProduct β z).val)
        = ∑ z : V4, (if dotProduct β z = 0 then (1 : ℤ) else -1) :=
            Finset.sum_congr rfl fun z _ => sgn_eq_ite _
      _ = ∑ z : V4, ((if dotProduct β z = 0 then (1 : ℤ) else 0) -
            (if ¬ dotProduct β z = 0 then (1 : ℤ) else 0)) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases h : dotProduct β z = 0 <;> simp [h]
      _ = (∑ z : V4, if dotProduct β z = 0 then (1 : ℤ) else 0) -
          (∑ z : V4, if ¬ dotProduct β z = 0 then (1 : ℤ) else 0) :=
            Finset.sum_sub_distrib _ _
      _ = ((Finset.univ.filter (fun z : V4 => dotProduct β z = 0)).card : ℤ) -
          ((Finset.univ.filter (fun z : V4 => ¬ dotProduct β z = 0)).card : ℤ) := by
            rw [Finset.sum_boole, Finset.sum_boole]
  have htot : (Finset.univ.filter (fun z : V4 => dotProduct β z = 0)).card +
      (Finset.univ.filter (fun z : V4 => ¬ dotProduct β z = 0)).card = 16 := by
    have hcard := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset V4)) (p := fun z : V4 => dotProduct β z = 0)
    have huniv : (Finset.univ : Finset V4).card = 16 := by decide
    omega
  omega

private lemma sum_sgn_hyperplane_eq_zero {u w : V4} (cd : ZMod 2)
    (hw : w ≠ 0) (hne : u ≠ w) :
    (∑ z : V4, if dotProduct u z = cd then (-1 : ℤ) ^ (dotProduct w z).val else 0) = 0 := by
  have hwu : w + u ≠ 0 := fun h => hne (eq_of_add_eq_zero4 h).symm
  have h2 : 2 * (∑ z : V4, if dotProduct u z = cd then (-1 : ℤ) ^ (dotProduct w z).val else 0) =
      (∑ z : V4, (-1 : ℤ) ^ (dotProduct w z).val) +
      (-1 : ℤ) ^ cd.val * (∑ z : V4, (-1 : ℤ) ^ (dotProduct (w + u) z).val) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [add_dotProduct]
    exact sgn_hyperplane_identity (dotProduct u z) cd (dotProduct w z)
  rw [sum_sgn_dot_eq_zero hw, sum_sgn_dot_eq_zero hwu] at h2
  omega

private lemma der_add_self (F : V4 → V4) (d y : V4) : Der F d (y + d) = Der F d y := by
  unfold Der
  rw [add_assoc, add_self4, add_zero, add_comm]

private lemma sum_sgn_dot_der_eq_zero
    {F : V4 → V4} {π : V4 → V4} {c : V4 → ZMod 2}
    (hπ : ∀ a : V4, a ≠ 0 → π a ≠ 0 ∧ Set.range (Der F a) = {w | dotProduct (π a) w = c a})
    (hAPN : ∀ x y z : V4, x ≠ y → x ≠ z → y ≠ z →
      F x + F y + F z + F (x + y + z) ≠ 0)
    {d w : V4} (hd : d ≠ 0) (hw : w ≠ 0) (hne : π d ≠ w) :
    (∑ y : V4, (-1 : ℤ) ^ (dotProduct w (Der F d y)).val) = 0 := by
  let H : Finset V4 := Finset.univ.filter (fun z : V4 => dotProduct (π d) z = c d)
  have hmaps : ∀ y ∈ (Finset.univ : Finset V4), Der F d y ∈ H := by
    intro y _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hmem : Der F d y ∈ Set.range (Der F d) := ⟨y, rfl⟩
    rw [(hπ d hd).2] at hmem
    exact hmem
  have hfib : (∑ y : V4, (-1 : ℤ) ^ (dotProduct w (Der F d y)).val) =
      ∑ z ∈ H, ∑ y ∈ Finset.univ.filter (fun y : V4 => Der F d y = z),
        (-1 : ℤ) ^ (dotProduct w (Der F d y)).val :=
    (Finset.sum_fiberwise_of_maps_to hmaps
      (fun y : V4 => (-1 : ℤ) ^ (dotProduct w (Der F d y)).val)).symm
  have hinner : ∀ z ∈ H,
      (∑ y ∈ Finset.univ.filter (fun y : V4 => Der F d y = z),
        (-1 : ℤ) ^ (dotProduct w (Der F d y)).val) =
      2 * (-1 : ℤ) ^ (dotProduct w z).val := by
    intro z hz
    have hzmem : z ∈ Set.range (Der F d) := by
      rw [(hπ d hd).2]
      exact (Finset.mem_filter.mp hz).2
    obtain ⟨y0, hy0⟩ := hzmem
    have hne_pair : y0 ≠ y0 + d := by
      intro h
      apply hd
      calc d = y0 + (y0 + d) := (add_cancel_left4 y0 d).symm
        _ = y0 + y0 := by rw [← h]
        _ = 0 := add_self4 y0
    have hset : Finset.univ.filter (fun y : V4 => Der F d y = z) = {y0, y0 + d} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hy
        by_contra hnot
        push Not at hnot
        have hy_ne1 : y0 ≠ y := fun h => hnot.1 h.symm
        have hy_ne2 : y0 + d ≠ y := fun h => hnot.2 h.symm
        have hzero : F y0 + F (y0 + d) + F y + F (y0 + (y0 + d) + y) = 0 := by
          have hsimp : y0 + (y0 + d) + y = y + d := by
            rw [add_cancel_left4 y0 d, add_comm]
          rw [hsimp, add_assoc]
          change Der F d y0 + Der F d y = 0
          rw [hy0, hy, add_self4]
        exact hAPN y0 (y0 + d) y hne_pair hy_ne1 hy_ne2 hzero
      · rintro (rfl | rfl)
        · exact hy0
        · rw [der_add_self, hy0]
    rw [hset, Finset.sum_pair hne_pair, der_add_self, hy0]
    ring
  rw [hfib, Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hH : (∑ z ∈ H, (-1 : ℤ) ^ (dotProduct w z).val) =
      ∑ z : V4, if dotProduct (π d) z = c d then (-1 : ℤ) ^ (dotProduct w z).val else 0 := by
    simp [H, Finset.sum_filter]
  rw [hH, sum_sgn_hyperplane_eq_zero (c d) hw hne, mul_zero]

private def vec (a b x : V4) (t : T3) : V4 :=
  t.1 • a + t.2.1 • b + t.2.2 • x

private lemma vec_add (a b x : V4) (t s : T3) :
    vec a b x t + vec a b x s = vec a b x (t.1 + s.1, t.2.1 + s.2.1, t.2.2 + s.2.2) := by
  unfold vec
  simp only [add_smul]
  abel

private lemma vec_inj {a b x : V4}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hx0 : x ≠ 0) (hxa : x ≠ a) (hxb : x ≠ b) (hxab : x ≠ a + b) :
    Function.Injective (vec a b x) := by
  intro t s hts
  have hr0 : vec a b x (t.1 + s.1, t.2.1 + s.2.1, t.2.2 + s.2.2) = 0 := by
    rw [← vec_add, hts, add_self4]
  have hr : (t.1 + s.1, t.2.1 + s.2.1, t.2.2 + s.2.2) = ((0 : ZMod 2), 0, 0) := by
    rcases t with ⟨t1, t2, t3⟩
    rcases s with ⟨s1, s2, s3⟩
    dsimp only at hr0 ⊢
    generalize h1 : t1 + s1 = r1 at hr0 ⊢
    generalize h2 : t2 + s2 = r2 at hr0 ⊢
    generalize h3 : t3 + s3 = r3 at hr0 ⊢
    unfold vec at hr0
    dsimp only at hr0
    rcases z2_cases r1 with rfl | rfl <;> rcases z2_cases r2 with rfl | rfl <;>
      rcases z2_cases r3 with rfl | rfl
    · rfl
    · simp only [zero_smul, one_smul, zero_add] at hr0
      exact False.elim (hx0 hr0)
    · simp only [zero_smul, one_smul, zero_add, add_zero] at hr0
      exact False.elim (hb hr0)
    · simp only [zero_smul, one_smul, zero_add] at hr0
      exact False.elim (hxb (eq_of_add_eq_zero4 hr0).symm)
    · simp only [zero_smul, one_smul, add_zero] at hr0
      exact False.elim (ha hr0)
    · simp only [zero_smul, one_smul, add_zero] at hr0
      exact False.elim (hxa (eq_of_add_eq_zero4 hr0).symm)
    · simp only [zero_smul, one_smul, add_zero] at hr0
      exact False.elim (hab (eq_of_add_eq_zero4 hr0))
    · simp only [one_smul] at hr0
      exact False.elim (hxab (eq_of_add_eq_zero4 hr0).symm)
  rcases t with ⟨t1, t2, t3⟩
  rcases s with ⟨s1, s2, s3⟩
  have e1 : t1 + s1 = 0 := congrArg Prod.fst hr
  have e2 : t2 + s2 = 0 := congrArg (fun p => p.2.1) hr
  have e3 : t3 + s3 = 0 := congrArg (fun p => p.2.2) hr
  exact Prod.ext (z2_eq_of_add_eq_zero e1)
    (Prod.ext (z2_eq_of_add_eq_zero e2) (z2_eq_of_add_eq_zero e3))

private lemma exists_ortho_vec (a b x : V4) :
    ∃ β : V4, β ≠ 0 ∧ dotProduct β a = 0 ∧ dotProduct β b = 0 ∧ dotProduct β x = 0 := by
  let L : V4 →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
    { toFun := fun β => ![dotProduct β a, dotProduct β b, dotProduct β x]
      map_add' := fun u v => by
        funext i
        fin_cases i <;> simp [add_dotProduct]
      map_smul' := fun r u => by
        funext i
        fin_cases i <;> simp [smul_dotProduct] }
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  have hrange : Module.finrank (ZMod 2) (LinearMap.range L) ≤ 3 := by
    simpa using Submodule.finrank_le (LinearMap.range L)
  have hdom : Module.finrank (ZMod 2) V4 = 4 := by
    simp [V4]
  have hker_pos : 0 < Module.finrank (ZMod 2) (LinearMap.ker L) := by omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hker_pos
    omega
  obtain ⟨β, hβmem, hβne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have h0 : L β = 0 := hβmem
  refine ⟨β, hβne, ?_, ?_, ?_⟩
  · simpa [L] using congrFun h0 0
  · simpa [L] using congrFun h0 1
  · simpa [L] using congrFun h0 2

private lemma sum_vec_eq_dot_third (F : V4 → V4) (w a b x : V4) :
    (∑ t : T3, dotProduct w (F (vec a b x t))) =
      dotProduct w (Der F a x + Der F a (x + b) + Der F a 0 + Der F a b) := by
  rw [Fintype.sum_prod_type, z2_sum_univ_z2]
  simp only [Fintype.sum_prod_type, z2_sum_univ_z2]
  simp only [vec, zero_smul, one_smul, zero_add, add_zero, Der, dotProduct_add]
  have h1 : F (b + x) = F (x + b) := by rw [add_comm]
  have h2 : F (a + x) = F (x + a) := by rw [add_comm]
  have h3 : F (a + b + x) = F (x + b + a) := by congr 1; abel
  have h5 : F (b + a) = F (a + b) := by rw [add_comm]
  rw [h1, h2, h3, h5]
  abel

private lemma sum_vec_eq_zero_of_period
    {g : V4 → ZMod 2} {c0 : ZMod 2} {a b x d : V4}
    (hper : ∀ y : V4, g y + g (y + d) = c0)
    (hmem : ∃ r : T3, r ≠ (0, 0, 0) ∧ vec a b x r = d) :
    (∑ t : T3, g (vec a b x t)) = 0 := by
  obtain ⟨r, hr0, hrv⟩ := hmem
  let sel : T3 → ZMod 2 := fun t =>
    if r.1 = 1 then t.1 else if r.2.1 = 1 then t.2.1 else t.2.2
  let S0 : Finset T3 := Finset.univ.filter (fun t => sel t = 0)
  let S1 : Finset T3 := Finset.univ.filter (fun t => sel t = 1)
  have hsel_add : ∀ t : T3, sel (t.1 + r.1, t.2.1 + r.2.1, t.2.2 + r.2.2) = sel t + 1 := by
    intro t
    rcases r with ⟨r1, r2, r3⟩
    rcases t with ⟨t1, t2, t3⟩
    rcases z2_cases r1 with rfl | rfl <;> rcases z2_cases r2 with rfl | rfl <;>
      rcases z2_cases r3 with rfl | rfl
    · exact False.elim (hr0 rfl)
    · simp [sel]
    · simp [sel]
    · simp [sel]
    · simp [sel]
    · simp [sel]
    · simp [sel]
    · simp [sel]
  have hsplit : (∑ t : T3, g (vec a b x t)) =
      (∑ t ∈ S0, g (vec a b x t)) + (∑ t ∈ S1, g (vec a b x t)) := by
    rw [← Finset.sum_union]
    · congr 1
      ext t
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, S0, S1]
      exact z2_cases (sel t)
    · rw [Finset.disjoint_left]
      intro t ht0 ht1
      have h0 : sel t = 0 := (Finset.mem_filter.mp ht0).2
      have h1 : sel t = 1 := (Finset.mem_filter.mp ht1).2
      rw [h0] at h1
      exact absurd h1 (by decide)
  have hbij : (∑ t ∈ S1, g (vec a b x t)) =
      ∑ t ∈ S0, g (vec a b x (t.1 + r.1, t.2.1 + r.2.1, t.2.2 + r.2.2)) := by
    refine (Finset.sum_bij (fun t _ => (t.1 + r.1, t.2.1 + r.2.1, t.2.2 + r.2.2))
      ?_ ?_ ?_ ?_).symm
    · intro t ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hsel_add, (Finset.mem_filter.mp ht).2, zero_add]
    · intro t1 _ t2 _ heq
      rcases t1 with ⟨a1, b1, c1⟩
      rcases t2 with ⟨a2, b2, c2⟩
      have h1 : a1 + r.1 = a2 + r.1 := congrArg Prod.fst heq
      have h2 : b1 + r.2.1 = b2 + r.2.1 := congrArg (fun p => p.2.1) heq
      have h3 : c1 + r.2.2 = c2 + r.2.2 := congrArg (fun p => p.2.2) heq
      exact Prod.ext (add_right_cancel h1) (Prod.ext (add_right_cancel h2) (add_right_cancel h3))
    · intro s hs
      refine ⟨(s.1 + r.1, s.2.1 + r.2.1, s.2.2 + r.2.2), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hsel_add, (Finset.mem_filter.mp hs).2, z2_add_self]
      · rcases s with ⟨a1, b1, c1⟩
        exact Prod.ext (by dsimp only; rw [add_assoc, z2_add_self, add_zero])
          (Prod.ext (by dsimp only; rw [add_assoc, z2_add_self, add_zero])
                    (by dsimp only; rw [add_assoc, z2_add_self, add_zero]))
    · intro t _
      rfl
  rw [hsplit, hbij, ← Finset.sum_add_distrib]
  have hpair : ∀ t ∈ S0,
      g (vec a b x t) + g (vec a b x (t.1 + r.1, t.2.1 + r.2.1, t.2.2 + r.2.2)) = c0 := by
    intro t _
    rw [← vec_add, hrv]
    exact hper (vec a b x t)
  rw [Finset.sum_congr rfl hpair, Finset.sum_const, nsmul_eq_mul]
  have hcard : S0.card = 4 := by
    rcases r with ⟨r1, r2, r3⟩
    rcases z2_cases r1 with rfl | rfl <;> rcases z2_cases r2 with rfl | rfl <;>
      rcases z2_cases r3 with rfl | rfl
    · exact False.elim (hr0 rfl)
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  rw [hcard]
  have h4 : ((4 : ℕ) : ZMod 2) = 0 := by decide
  rw [h4, zero_mul]

private lemma dot_third_der_eq_zero
    {F : V4 → V4} {π : V4 → V4} {c : V4 → ZMod 2}
    (hπ : ∀ a : V4, a ≠ 0 → π a ≠ 0 ∧ Set.range (Der F a) = {w | dotProduct (π a) w = c a})
    (hAPN : ∀ x y z : V4, x ≠ y → x ≠ z → y ≠ z →
      F x + F y + F z + F (x + y + z) ≠ 0)
    {w a b x : V4} (hw : w ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hx0 : x ≠ 0) (hxa : x ≠ a) (hxb : x ≠ b) (hxab : x ≠ a + b) :
    dotProduct w (Der F a x + Der F a (x + b) + Der F a 0 + Der F a b) = 0 := by
  let f : V4 → ZMod 2 := fun y => dotProduct w (F y)
  have hvinj : Function.Injective (vec a b x) := vec_inj ha hb hab hx0 hxa hxb hxab
  have htarget : (∑ t : T3, f (vec a b x t)) =
      dotProduct w (Der F a x + Der F a (x + b) + Der F a 0 + Der F a b) :=
    sum_vec_eq_dot_third F w a b x
  rw [← htarget]
  by_cases hcase : ∃ d : V4, d ≠ 0 ∧ π d = w
  · obtain ⟨d, hd, hπd⟩ := hcase
    have hper : ∀ y : V4, f y + f (y + d) = c d := by
      intro y
      have hmem : Der F d y ∈ Set.range (Der F d) := ⟨y, rfl⟩
      rw [(hπ d hd).2] at hmem
      have hd1 : dotProduct (π d) (Der F d y) = c d := hmem
      rw [hπd] at hd1
      simpa [f, Der, dotProduct_add] using hd1
    by_cases hmem : ∃ r : T3, vec a b x r = d
    · obtain ⟨r, hr⟩ := hmem
      have hr0 : r ≠ (0, 0, 0) := by
        intro h
        apply hd
        rw [← hr, h]
        simp [vec]
      exact sum_vec_eq_zero_of_period hper ⟨r, hr0, hr⟩
    · by_cases hπa : π a = w
      · have hpera : ∀ y : V4, f y + f (y + a) = c a := by
          intro y
          have hmemA : Der F a y ∈ Set.range (Der F a) := ⟨y, rfl⟩
          rw [(hπ a ha).2] at hmemA
          have ha1 : dotProduct (π a) (Der F a y) = c a := hmemA
          rw [hπa] at ha1
          simpa [f, Der, dotProduct_add] using ha1
        exact sum_vec_eq_zero_of_period hpera ⟨(1, 0, 0), by decide, by simp [vec]⟩
      · have hzero : (∑ y : V4, (-1 : ℤ) ^ (dotProduct w (Der F a y)).val) = 0 :=
          sum_sgn_dot_der_eq_zero hπ hAPN ha hw hπa
        let φ : T3 × ZMod 2 → V4 := fun p => vec a b x p.1 + p.2 • d
        have hφinj : Function.Injective φ := by
          intro p1 p2 hp
          rcases p1 with ⟨t1, s1⟩
          rcases p2 with ⟨t2, s2⟩
          by_cases hs : s1 = s2
          · subst hs
            have hv : vec a b x t1 = vec a b x t2 := add_right_cancel hp
            exact Prod.ext (hvinj hv) rfl
          · exfalso
            apply hmem
            refine ⟨(t1.1 + t2.1, t1.2.1 + t2.2.1, t1.2.2 + t2.2.2), ?_⟩
            rw [← vec_add]
            rcases z2_cases s1 with rfl | rfl <;> rcases z2_cases s2 with rfl | rfl
            · exact False.elim (hs rfl)
            · simp only [φ, zero_smul, one_smul, add_zero] at hp
              calc vec a b x t1 + vec a b x t2
                  = (vec a b x t2 + d) + vec a b x t2 := by rw [hp]
                _ = d + (vec a b x t2 + vec a b x t2) := by abel
                _ = d := by rw [add_self4, add_zero]
            · simp only [φ, zero_smul, one_smul, add_zero] at hp
              calc vec a b x t1 + vec a b x t2
                  = vec a b x t1 + (vec a b x t1 + d) := by rw [← hp]
                _ = d := add_cancel_left4 (vec a b x t1) d
            · exact False.elim (hs rfl)
        have hcard_eq : Fintype.card (T3 × ZMod 2) = Fintype.card V4 := by decide
        have hφbij : Function.Bijective φ :=
          (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφinj, hcard_eq⟩
        have hreind :
            (∑ p : T3 × ZMod 2, (-1 : ℤ) ^ (dotProduct w (Der F a (φ p))).val) = 0 :=
          (Equiv.sum_comp (Equiv.ofBijective φ hφbij)
            (fun y : V4 => (-1 : ℤ) ^ (dotProduct w (Der F a y)).val)).trans hzero
        have hinv_d : ∀ y : V4,
            dotProduct w (Der F a (y + d)) = dotProduct w (Der F a y) := by
          intro y
          have h1 : f (y + d) = f y + c d := by
            have := hper y
            calc f (y + d) = f y + (f y + f (y + d)) := by
                    rw [← add_assoc, z2_add_self, zero_add]
              _ = f y + c d := by rw [this]
          have h2 : f (y + a + d) = f (y + a) + c d := by
            have := hper (y + a)
            calc f (y + a + d) = f (y + a) + (f (y + a) + f (y + a + d)) := by
                    rw [← add_assoc, z2_add_self, zero_add]
              _ = f (y + a) + c d := by rw [this]
          unfold Der
          simp only [dotProduct_add]
          change f (y + d) + f (y + d + a) = f y + f (y + a)
          rw [add_right_comm y d a, h1, h2]
          calc f y + c d + (f (y + a) + c d)
              = (f y + f (y + a)) + (c d + c d) := by abel
            _ = f y + f (y + a) := by rw [z2_add_self, add_zero]
        have hinv_φ : ∀ (t1 t2 t3 s : ZMod 2),
            dotProduct w (Der F a (φ ((t1, t2, t3), s))) =
              dotProduct w (Der F a (vec a b x (0, t2, t3))) := by
          intro t1 t2 t3 s
          have hs_eq : dotProduct w (Der F a (φ ((t1, t2, t3), s))) =
              dotProduct w (Der F a (vec a b x (t1, t2, t3))) := by
            rcases z2_cases s with rfl | rfl
            · simp only [φ, zero_smul, add_zero]
            · simp only [φ, one_smul]
              exact hinv_d (vec a b x (t1, t2, t3))
          rw [hs_eq]
          rcases z2_cases t1 with rfl | rfl
          · rfl
          · have hv : vec a b x (1, t2, t3) = vec a b x (0, t2, t3) + a := by
              simp only [vec, zero_smul, one_smul, zero_add]
              abel
            rw [hv, der_add_self]
        rw [Fintype.sum_prod_type] at hreind
        have hsum_s : ∀ t : T3,
            (∑ s : ZMod 2, (-1 : ℤ) ^ (dotProduct w (Der F a (φ (t, s)))).val) =
              2 * (-1 : ℤ) ^ (dotProduct w (Der F a (vec a b x (0, t.2.1, t.2.2)))).val := by
          intro t
          rcases t with ⟨t1, t2, t3⟩
          rw [z2_sum_univ, hinv_φ t1 t2 t3 0, hinv_φ t1 t2 t3 1]
          ring
        have hreind2 :
            2 * (∑ t : T3,
              (-1 : ℤ) ^ (dotProduct w (Der F a (vec a b x (0, t.2.1, t.2.2)))).val) = 0 := by
          rw [Finset.mul_sum]
          rw [← Finset.sum_congr rfl (fun t _ => hsum_s t)]
          exact hreind
        have hsumT :
            (∑ t : T3,
              (-1 : ℤ) ^ (dotProduct w (Der F a (vec a b x (0, t.2.1, t.2.2)))).val) = 0 := by
          omega
        rw [Fintype.sum_prod_type, z2_sum_univ] at hsumT
        simp only [Fintype.sum_prod_type, z2_sum_univ, vec, zero_smul, one_smul,
          zero_add, add_zero] at hsumT
        have hc : b + x = x + b := add_comm b x
        rw [hc] at hsumT
        have h4sum :
            (-1 : ℤ) ^ (dotProduct w (Der F a 0)).val +
            (-1 : ℤ) ^ (dotProduct w (Der F a x)).val +
            (-1 : ℤ) ^ (dotProduct w (Der F a b)).val +
            (-1 : ℤ) ^ (dotProduct w (Der F a (x + b))).val = 0 := by
          omega
        have hz4 := sum_z2_four_eq_zero h4sum
        have hf4 :
            (∑ t : T3, f (vec a b x t)) =
              dotProduct w (Der F a 0) + dotProduct w (Der F a x) +
              dotProduct w (Der F a b) + dotProduct w (Der F a (x + b)) := by
          rw [htarget]
          simp only [dotProduct_add]
          abel
        rw [hf4, hz4]
  · push Not at hcase
    let W : V4 → ℤ := fun α => ∑ y : V4, (-1 : ℤ) ^ (dotProduct α y + f y).val
    have hW_sq : ∀ α : V4, W α ^ 2 = 16 := by
      intro α
      have hexp : W α ^ 2 =
          ∑ d : V4, (-1 : ℤ) ^ (dotProduct α d).val *
            (∑ y : V4, (-1 : ℤ) ^ (f y + f (y + d)).val) := by
        calc W α ^ 2
            = (∑ y : V4, (-1 : ℤ) ^ (dotProduct α y + f y).val) *
              (∑ z : V4, (-1 : ℤ) ^ (dotProduct α z + f z).val) := sq (W α)
          _ = ∑ y : V4, ∑ z : V4,
                (-1 : ℤ) ^ (dotProduct α y + f y).val *
                (-1 : ℤ) ^ (dotProduct α z + f z).val := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun y _ => Finset.mul_sum _ _ _
          _ = ∑ y : V4, ∑ d : V4,
                (-1 : ℤ) ^ (dotProduct α y + f y).val *
                (-1 : ℤ) ^ (dotProduct α (y + d) + f (y + d)).val := by
                refine Finset.sum_congr rfl fun y _ =>
                  (Equiv.sum_comp (Equiv.addLeft y)
                    (fun z : V4 =>
                      (-1 : ℤ) ^ (dotProduct α y + f y).val *
                      (-1 : ℤ) ^ (dotProduct α z + f z).val)).symm
          _ = ∑ y : V4, ∑ d : V4,
                (-1 : ℤ) ^ (dotProduct α d).val *
                (-1 : ℤ) ^ (f y + f (y + d)).val := by
                refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun d _ => ?_
                rw [dotProduct_add]
                simp only [sgn_add]
                have hsq1 : (-1 : ℤ) ^ (dotProduct α y).val *
                    (-1 : ℤ) ^ (dotProduct α y).val = 1 := by
                  generalize dotProduct α y = u
                  rcases z2_cases u with rfl | rfl <;> decide
                calc ((-1 : ℤ) ^ (dotProduct α y).val * (-1 : ℤ) ^ (f y).val) *
                      ((-1 : ℤ) ^ (dotProduct α y).val * (-1 : ℤ) ^ (dotProduct α d).val *
                       (-1 : ℤ) ^ (f (y + d)).val)
                    = ((-1 : ℤ) ^ (dotProduct α y).val * (-1 : ℤ) ^ (dotProduct α y).val) *
                      ((-1 : ℤ) ^ (dotProduct α d).val *
                       ((-1 : ℤ) ^ (f y).val * (-1 : ℤ) ^ (f (y + d)).val)) := by ring
                  _ = (-1 : ℤ) ^ (dotProduct α d).val *
                      ((-1 : ℤ) ^ (f y).val * (-1 : ℤ) ^ (f (y + d)).val) := by rw [hsq1, one_mul]
          _ = ∑ d : V4, ∑ y : V4,
                (-1 : ℤ) ^ (dotProduct α d).val *
                (-1 : ℤ) ^ (f y + f (y + d)).val := Finset.sum_comm
          _ = ∑ d : V4, (-1 : ℤ) ^ (dotProduct α d).val *
                (∑ y : V4, (-1 : ℤ) ^ (f y + f (y + d)).val) :=
                Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
      rw [hexp]
      rw [Finset.sum_eq_single (0 : V4)]
      · simp only [dotProduct_zero, add_zero, z2_add_self, ZMod.val_zero, pow_zero, one_mul,
          Finset.sum_const, nsmul_eq_mul, mul_one]
        decide
      · intro d _ hd
        have hfder : ∀ y : V4, f y + f (y + d) = dotProduct w (Der F d y) := by
          intro y
          simp [f, Der, dotProduct_add]
        simp_rw [hfder]
        rw [sum_sgn_dot_der_eq_zero hπ hAPN hd hw (hcase d hd), mul_zero]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
    have hW_pm : ∀ α : V4, W α = 4 ∨ W α = -4 := by
      intro α
      have hsq : W α ^ 2 = (4 : ℤ) ^ 2 := by rw [hW_sq]; norm_num
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    obtain ⟨β, hβne, hβa, hβb, hβx⟩ := exists_ortho_vec a b x
    let V : Finset V4 := Finset.univ.image (vec a b x)
    let Hβ : Finset V4 := Finset.univ.filter (fun y : V4 => dotProduct β y = 0)
    have hV_sub : V ⊆ Hβ := by
      intro y hy
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hy
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [vec, dotProduct_add, dotProduct_smul, hβa, hβb, hβx, smul_zero, add_zero]
    have hV_card : V.card = 8 := by
      rw [Finset.card_image_of_injective _ hvinj]
      decide
    have hHβ_card : Hβ.card = 8 := card_filter_dot_eq_zero hβne
    have hVH : V = Hβ := Finset.eq_of_subset_of_card_le hV_sub (by rw [hV_card, hHβ_card])
    have hsum_W : W 0 + W β = 2 * ∑ y ∈ V, (-1 : ℤ) ^ (f y).val := by
      have h1 : W 0 + W β =
          ∑ y : V4, (1 + (-1 : ℤ) ^ (dotProduct β y).val) * (-1 : ℤ) ^ (f y).val := by
        simp only [W, zero_dotProduct, zero_add, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [sgn_add]
        ring
      rw [h1, hVH]
      simp_rw [one_add_sgn]
      rw [Finset.mul_sum]
      have hite : ∀ y : V4,
          (if dotProduct β y = 0 then (2 : ℤ) else 0) * (-1 : ℤ) ^ (f y).val =
          if dotProduct β y = 0 then 2 * (-1 : ℤ) ^ (f y).val else 0 := by
        intro y
        by_cases h : dotProduct β y = 0 <;> simp [h]
      simp_rw [hite]
      simp [Hβ, Finset.sum_filter]
    have hdiv4 : (4 : ℤ) ∣ ∑ y ∈ V, (-1 : ℤ) ^ (f y).val := by
      rcases hW_pm 0 with h0 | h0 <;> rcases hW_pm β with h1 | h1 <;> rw [h0, h1] at hsum_W <;> omega
    have hval_sum : (∑ y ∈ V, (-1 : ℤ) ^ (f y).val) =
        8 - 2 * ∑ y ∈ V, ((f y).val : ℤ) := by
      calc (∑ y ∈ V, (-1 : ℤ) ^ (f y).val)
          = ∑ y ∈ V, (1 - 2 * ((f y).val : ℤ)) :=
              Finset.sum_congr rfl fun y _ => sgn_eq_one_sub _
        _ = (∑ y ∈ V, (1 : ℤ)) - 2 * ∑ y ∈ V, ((f y).val : ℤ) := by
              rw [Finset.sum_sub_distrib, Finset.mul_sum]
        _ = 8 - 2 * ∑ y ∈ V, ((f y).val : ℤ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one, hV_card]
              norm_num
    rw [hval_sum] at hdiv4
    have heven : 2 ∣ ∑ y ∈ V, (f y).val := by
      have : (2 : ℤ) ∣ ∑ y ∈ V, ((f y).val : ℤ) := by omega
      exact_mod_cast this
    have hcast_zero : (∑ y ∈ V, f y) = 0 := by
      calc (∑ y ∈ V, f y)
          = ∑ y ∈ V, (((f y).val : ℕ) : ZMod 2) :=
              Finset.sum_congr rfl fun y _ => (ZMod.natCast_zmod_val (f y)).symm
        _ = ((∑ y ∈ V, (f y).val : ℕ) : ZMod 2) := (Nat.cast_sum _ _).symm
        _ = 0 := by
              obtain ⟨m, hm⟩ := heven
              rw [hm, Nat.cast_mul]
              have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
              rw [h2, zero_mul]
    rw [← Finset.sum_image (f := f) (fun t1 _ t2 _ h => hvinj h)]
    exact hcast_zero

end OMA_crooked_h1_aux

open OMA.S_crooked_nonquadratic in
theorem OMA.solution : OMA.R_crooked_nonquadratic_R1_H1_R1.H1 := by
  intro F π c _hF0 hπ hAPN _h2der _hsum _hwalsh a b x ha hb hab hx0 hxa hxb hxab
  have hzero : Der F a x + Der F a (x + b) + Der F a 0 + Der F a b = 0 := by
    funext i
    have hsingle_ne : (Pi.single i (1 : ZMod 2) : Fin 4 → ZMod 2) ≠ 0 := by
      intro h
      have hi := congrFun h i
      simp at hi
    have hdot := OMA_crooked_h1_aux.dot_third_der_eq_zero hπ hAPN hsingle_ne
      ha hb hab hx0 hxa hxb hxab
    simpa [single_dotProduct, one_mul] using hdot
  have hstep :
      (Der F a x + Der F a (x + b)) + (Der F a 0 + Der F a b) = 0 := by
    rw [← add_assoc]
    exact hzero
  exact OMA_crooked_h1_aux.eq_of_add_eq_zero4 hstep
