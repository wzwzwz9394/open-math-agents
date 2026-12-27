import OMAStatements.S_mo_112469

open OMA.S_mo_112469

private def UniformAffine (f : Equiv.Perm ℤ) : Prop :=
  ∃ m : ℤ, 0 < m ∧ ∀ x : ℤ, ∃ a : ℤ, ∀ k : ℤ, f (x + k * m) = f x + k * a

private lemma uniform_affine_iff (f : Equiv.Perm ℤ) :
    UniformAffine f ↔ IsResidueClassWiseAffine f := by
  constructor
  · rintro ⟨m, hm, h⟩
    refine ⟨m, hm, fun r _ _ => ?_⟩
    obtain ⟨a, ha⟩ := h r
    exact ⟨a, f r, fun k => by simpa [add_comm, mul_comm] using ha k⟩
  · rintro ⟨m, hm, h⟩
    refine ⟨m, hm, fun x => ?_⟩
    let r := x % m
    let q := x / m
    have e : x = r + q * m := by
      dsimp [r, q]
      exact (Int.emod_add_ediv_mul x m).symm
    obtain ⟨a, b, hab⟩ := h r (Int.emod_nonneg _ hm.ne') (Int.emod_lt_of_pos _ hm)
    refine ⟨a, fun k => ?_⟩
    have e' : x + k * m = r + (q + k) * m := by linarith [add_mul q k m]
    rw [e', hab, e, hab]
    ring

private lemma uniform_mul (f g : Equiv.Perm ℤ) (hf : UniformAffine f)
    (hg : UniformAffine g) : UniformAffine (f * g) := by
  obtain ⟨m, hm, hf⟩ := hf
  obtain ⟨n, hn, hg⟩ := hg
  refine ⟨n * m, mul_pos hn hm, fun x => ?_⟩
  obtain ⟨a, ha⟩ := hf (g x)
  obtain ⟨b, hb⟩ := hg x
  refine ⟨b * a, fun k => ?_⟩
  change f (g (x + k * (n * m))) = f (g x) + k * (b * a)
  rw [show x + k * (n * m) = x + (k * m) * n by ring, hb,
    show k * m * b = (k * b) * m by ring, ha]
  ring

private lemma normalized_sign {r m : ℤ} (hr : 0 ≤ r) (hrm : r < m) (k : ℤ) :
    0 ≤ r + k * m ↔ 0 ≤ k := by
  have hm : 0 < m := lt_of_le_of_lt hr hrm
  constructor
  · intro h
    by_contra hn
    have hk : k ≤ -1 := by omega
    nlinarith [mul_le_mul_of_nonneg_right hk hm.le]
  · intro h
    exact add_nonneg hr (mul_nonneg h hm.le)

private lemma residue_translate {r m x t : ℤ} :
    x + t * m ∈ residueClass r m ↔ x ∈ residueClass r m := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k - t, by linarith [sub_mul k t m]⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + t, by linarith [add_mul k t m]⟩

private lemma transposition_forward (f : Equiv.Perm ℤ) (hf : IsClassTransposition f) :
    UniformAffine f ∧ (∀ x : ℤ, 0 ≤ f x ↔ 0 ≤ x) ∧ f⁻¹ = f := by
  obtain ⟨r, s, m, n, hr, hrm, hs, hsn, hd, h, hfix⟩ := hf
  have hm : 0 < m := lt_of_le_of_lt hr hrm
  have hn : 0 < n := lt_of_le_of_lt hs hsn
  refine ⟨⟨m * n, mul_pos hm hn, ?_⟩, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ residueClass r m
    · obtain ⟨j, rfl⟩ := hx
      refine ⟨n * n, fun k => ?_⟩
      rw [show r + j * m + k * (m * n) = r + (j + k * n) * m by ring,
        (h _).1, (h _).1]
      ring
    by_cases hy : x ∈ residueClass s n
    · obtain ⟨j, rfl⟩ := hy
      refine ⟨m * m, fun k => ?_⟩
      rw [show s + j * n + k * (m * n) = s + (j + k * m) * n by ring,
        (h _).2, (h _).2]
      ring
    refine ⟨m * n, fun k => ?_⟩
    rw [hfix x hx hy, hfix _ ?_ ?_]
    · rw [show x + k * (m * n) = x + (k * n) * m by ring]
      exact fun he => hx (residue_translate.mp he)
    · rw [show x + k * (m * n) = x + (k * m) * n by ring]
      exact fun he => hy (residue_translate.mp he)
  · intro x
    by_cases hx : x ∈ residueClass r m
    · obtain ⟨j, rfl⟩ := hx
      rw [(h j).1, normalized_sign hs hsn, normalized_sign hr hrm]
    by_cases hy : x ∈ residueClass s n
    · obtain ⟨j, rfl⟩ := hy
      rw [(h j).2, normalized_sign hr hrm, normalized_sign hs hsn]
    rw [hfix x hx hy]
  · ext x
    apply f.injective
    change f (f.symm x) = f (f x)
    rw [f.apply_symm_apply]
    by_cases hx : x ∈ residueClass r m
    · obtain ⟨j, rfl⟩ := hx
      rw [(h j).1, (h j).2]
    by_cases hy : x ∈ residueClass s n
    · obtain ⟨j, rfl⟩ := hy
      rw [(h j).2, (h j).1]
    rw [hfix x hx hy, hfix x hx hy]

private def GoodAffine (f : Equiv.Perm ℤ) : Prop :=
  UniformAffine f ∧ ∀ x : ℤ, 0 ≤ f x ↔ 0 ≤ x

private lemma good_mul {f g : Equiv.Perm ℤ} (hf : GoodAffine f) (hg : GoodAffine g) :
    GoodAffine (f * g) :=
  ⟨uniform_mul f g hf.1 hg.1, fun x => (hf.2 (g x)).trans (hg.2 x)⟩

private def goodAffineSubgroup : Subgroup (Equiv.Perm ℤ) where
  carrier := {f | GoodAffine f ∧ GoodAffine f⁻¹}
  one_mem' := by
    have h : GoodAffine (1 : Equiv.Perm ℤ) := by
      exact ⟨⟨1, by norm_num, fun x => ⟨1, fun k => rfl⟩⟩, fun x => Iff.rfl⟩
    simpa using And.intro h h
  mul_mem' := by
    rintro f g ⟨hf, hi⟩ ⟨hg, hj⟩
    exact ⟨good_mul hf hg, by simpa only [mul_inv_rev] using good_mul hj hi⟩
  inv_mem' := by
    rintro f ⟨hf, hi⟩
    exact ⟨hi, by simpa only [inv_inv] using hf⟩

private lemma class_transposition_group_forward {f : Equiv.Perm ℤ}
    (hf : f ∈ classTranspositionGroup) :
    IsResidueClassWiseAffine f ∧ ∀ x : ℤ, 0 ≤ f x ↔ 0 ≤ x := by
  have hs : classTranspositionGroup ≤ goodAffineSubgroup := by
    change Subgroup.closure _ ≤ _
    rw [Subgroup.closure_le]
    intro g hg
    obtain ⟨ha, hz, hi⟩ := transposition_forward g hg
    change GoodAffine g ∧ GoodAffine g⁻¹
    rw [hi]
    exact ⟨⟨ha, hz⟩, ⟨ha, hz⟩⟩
  have h : GoodAffine f := (show GoodAffine f ∧ GoodAffine f⁻¹ from hs hf).1
  exact ⟨(uniform_affine_iff f).mp h.1, h.2⟩

private lemma normalized_affine_chart {f : Equiv.Perm ℤ}
    (hf : ∀ x : ℤ, 0 ≤ f x ↔ 0 ≤ x)
    {r m a b : ℤ} (hr : 0 ≤ r) (hrm : r < m)
    (h : ∀ k : ℤ, f (r + k * m) = a * k + b) :
    0 ≤ b ∧ b < a := by
  have h₀ : 0 ≤ f (r + 0 * m) := (hf _).2 ((normalized_sign hr hrm 0).2 le_rfl)
  have h₁ : ¬ 0 ≤ f (r + (-1) * m) := fun hn =>
    (by norm_num : ¬ (0 : ℤ) ≤ -1) ((normalized_sign hr hrm (-1)).1 ((hf _).1 hn))
  rw [h] at h₀ h₁
  simp at h₀
  exact ⟨h₀, by omega⟩

private lemma residue_div {r m k : ℤ} (hm : 0 < m) :
    (r + k * m - r) / m = k := by
  rw [show r + k * m - r = k * m by ring, Int.mul_ediv_cancel _ hm.ne']

private lemma exists_class_transposition {r s m n : ℤ}
    (hr : 0 ≤ r) (hrm : r < m) (hs : 0 ≤ s) (hsn : s < n)
    (hd : Disjoint (residueClass r m) (residueClass s n)) :
    ∃ t : Equiv.Perm ℤ, t ∈ classTranspositionGroup ∧
      (∀ k : ℤ, t (r + k * m) = s + k * n ∧ t (s + k * n) = r + k * m) ∧
      (∀ x, x ∉ residueClass r m → x ∉ residueClass s n → t x = x) := by
  classical
  have hm : 0 < m := lt_of_le_of_lt hr hrm
  have hn : 0 < n := lt_of_le_of_lt hs hsn
  let T (x : ℤ) :=
    if x ∈ residueClass r m then s + (x - r) / m * n
    else if x ∈ residueClass s n then r + (x - s) / n * m else x
  have h₁ (k : ℤ) : T (r + k * m) = s + k * n := by
    have hx : r + k * m ∈ residueClass r m := ⟨k, rfl⟩
    simp only [T, if_pos hx, residue_div hm]
  have h₂ (k : ℤ) : T (s + k * n) = r + k * m := by
    have hy : s + k * n ∈ residueClass s n := ⟨k, rfl⟩
    have hx : s + k * n ∉ residueClass r m := fun hx => Set.disjoint_left.mp hd hx hy
    simp only [T, if_neg hx, if_pos hy, residue_div hn]
  have h₃ (x : ℤ) (hx : x ∉ residueClass r m) (hy : x ∉ residueClass s n) :
      T x = x := by simp [T, hx, hy]
  have hi : Function.Involutive T := by
    intro x
    by_cases hx : x ∈ residueClass r m
    · obtain ⟨k, rfl⟩ := hx
      rw [h₁, h₂]
    by_cases hy : x ∈ residueClass s n
    · obtain ⟨k, rfl⟩ := hy
      rw [h₂, h₁]
    rw [h₃ x hx hy, h₃ x hx hy]
  let t : Equiv.Perm ℤ := ⟨T, T, hi, hi⟩
  have ht : IsClassTransposition t :=
    ⟨r, s, m, n, hr, hrm, hs, hsn, hd, fun k => ⟨h₁ k, h₂ k⟩, h₃⟩
  exact ⟨t, Subgroup.subset_closure ht, fun k => ⟨h₁ k, h₂ k⟩, h₃⟩

private lemma cancel_two_copies {G : Type*} [Group G] (H : Subgroup G)
    {A B C : G} (hac : A * C⁻¹ ∈ H) (hbc : B * C⁻¹ ∈ H)
    (hdup : A * (B * C)⁻¹ ∈ H) (hcomm : Commute B C) : A ∈ H := by
  have hba : B * A⁻¹ ∈ H := by
    simpa [mul_assoc] using H.mul_mem hbc (H.inv_mem hac)
  have hc : C⁻¹ ∈ H := by
    have hh := H.mul_mem hba hdup
    have he : B * (B * C)⁻¹ = C⁻¹ := by
      rw [hcomm.eq, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
    rw [← mul_assoc, mul_assoc B, inv_mul_cancel, mul_one, he] at hh
    exact hh
  simpa [mul_assoc] using H.mul_mem hac (H.inv_mem hc)

private lemma chart_mod {r m : ℤ} (hr : 0 ≤ r) (hrm : r < m) (k : ℤ) :
    (r + k * m) % m = r := by
  rw [Int.add_emod, Int.mul_emod, Int.emod_self, mul_zero, Int.zero_emod, add_zero,
    Int.emod_emod, Int.emod_eq_of_lt hr hrm]

private lemma cover_chart {m : ℤ} (hm : 0 < m) (x : ℤ) :
    ∃ r, 0 ≤ r ∧ r < m ∧ ∃ k : ℤ, r + k * m = x :=
  ⟨x % m, Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm, x / m,
    Int.emod_add_ediv_mul x m⟩

private lemma residue_dvd {r m x : ℤ} :
    x ∈ residueClass r m ↔ m ∣ x-r := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, by ring⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by linarith⟩

private def copyFun (r m : ℤ) (f : Equiv.Perm ℤ) (x : ℤ) : ℤ :=
  if m ∣ x-r then r + f ((x-r)/m) * m else x

private lemma copyFun_on {r m : ℤ} (hm : 0 < m) (f : Equiv.Perm ℤ) (k : ℤ) :
    copyFun r m f (r + k*m) = r + f k*m := by
  have hx : r + k*m ∈ residueClass r m := ⟨k, rfl⟩
  simp only [copyFun, if_pos (residue_dvd.mp hx), residue_div hm]

private lemma copyFun_off {r m x : ℤ} (f : Equiv.Perm ℤ)
    (hx : x ∉ residueClass r m) : copyFun r m f x = x := by
  simp [copyFun, mt residue_dvd.mpr hx]

private def copy (r m : ℤ) (hm : 0 < m) (f : Equiv.Perm ℤ) : Equiv.Perm ℤ where
  toFun := copyFun r m f
  invFun := copyFun r m f.symm
  left_inv := by
    intro x
    by_cases hx : x ∈ residueClass r m
    · obtain ⟨k, rfl⟩ := hx
      rw [copyFun_on hm, copyFun_on hm, f.symm_apply_apply]
    · rw [copyFun_off f hx, copyFun_off f.symm hx]
  right_inv := by
    intro x
    by_cases hx : x ∈ residueClass r m
    · obtain ⟨k, rfl⟩ := hx
      rw [copyFun_on hm, copyFun_on hm, f.apply_symm_apply]
    · rw [copyFun_off f.symm hx, copyFun_off f hx]

private lemma copy_on {r m : ℤ} (hm : 0 < m) (f : Equiv.Perm ℤ) (k : ℤ) :
    copy r m hm f (r + k*m) = r + f k*m := copyFun_on hm f k

private lemma copy_off {r m x : ℤ} (hm : 0 < m) (f : Equiv.Perm ℤ)
    (hx : x ∉ residueClass r m) : copy r m hm f x = x := copyFun_off f hx

private lemma copy_inv {r m : ℤ} (hm : 0 < m) (f : Equiv.Perm ℤ) :
    (copy r m hm f)⁻¹ = copy r m hm f.symm := by ext x; rfl

private lemma copy_mul {r m : ℤ} (hm : 0 < m) (f g : Equiv.Perm ℤ) :
    copy r m hm (f*g) = copy r m hm f * copy r m hm g := by
  ext x
  change copy r m hm (f*g) x = copy r m hm f (copy r m hm g x)
  by_cases hx : x ∈ residueClass r m
  · obtain ⟨k, rfl⟩ := hx
    rw [copy_on, copy_on, copy_on]
    rfl
  · rw [copy_off _ g hx, copy_off _ f hx, copy_off _ (f*g) hx]

private lemma copy_mem {r m : ℤ} (hr : 0 ≤ r) (hrm : r < m) {f : Equiv.Perm ℤ}
    (hf : f ∈ classTranspositionGroup) :
    copy r m (lt_of_le_of_lt hr hrm) f ∈ classTranspositionGroup := by
  have hm := lt_of_le_of_lt hr hrm
  have emb : Function.Injective (fun x : ℤ => r + x*m) := by
    intro x y h
    exact mul_right_cancel₀ hm.ne' (by linarith : x*m = y*m)
  let F : Equiv.Perm ℤ →* Equiv.Perm ℤ :=
    { toFun := copy r m hm
      map_one' := by
        ext x
        by_cases hx : x ∈ residueClass r m
        · obtain ⟨k, rfl⟩ := hx
          exact copy_on hm 1 k
        · exact copy_off hm 1 hx
      map_mul' := copy_mul hm }
  suffices hh : classTranspositionGroup ≤ classTranspositionGroup.comap F by
    exact (show F f ∈ classTranspositionGroup from hh hf)
  change Subgroup.closure _ ≤ _
  rw [Subgroup.closure_le]
  rintro g ⟨u, v, p, q, hu, hup, hv, hvq, hd, hg, hfix⟩
  have map_chart (w d : ℤ) (k : ℤ) :
      r + w*m + k*(d*m) = r + (w+k*d)*m := by ring
  have chart_lt (w d : ℤ) (h : w < d) : r + w*m < d*m := by
    nlinarith [mul_le_mul_of_nonneg_right (show w+1 ≤ d by omega) hm.le]
  apply Subgroup.subset_closure
  change IsClassTransposition (copy r m hm g)
  refine ⟨r+u*m, r+v*m, p*m, q*m, add_nonneg hr (mul_nonneg hu hm.le),
    chart_lt u p hup, add_nonneg hr (mul_nonneg hv hm.le), chart_lt v q hvq, ?_, ?_, ?_⟩
  · refine Set.disjoint_left.mpr ?_
    rintro x ⟨i, hi⟩ ⟨j, hj⟩
    change r+u*m+i*(p*m) = x at hi
    change r+v*m+j*(q*m) = x at hj
    rw [map_chart] at hi hj
    exact Set.disjoint_left.mp hd ⟨i, rfl⟩ ⟨j, (emb (hj.trans hi.symm))⟩
  · intro k
    simp only [map_chart, copy_on, (hg k).1, (hg k).2, and_self]
  · intro x hx hy
    by_cases hz : x ∈ residueClass r m
    · obtain ⟨k, rfl⟩ := hz
      have hu' : k ∉ residueClass u p := by
        rintro ⟨i, hi⟩
        exact hx ⟨i, by dsimp; rw [map_chart, show u+i*p = k from hi]⟩
      have hv' : k ∉ residueClass v q := by
        rintro ⟨i, hi⟩
        exact hy ⟨i, by dsimp; rw [map_chart, show v+i*q = k from hi]⟩
      rw [copy_on, hfix k hu' hv']
    · exact copy_off hm g hz

private lemma assemble {ι : Type*} (s : Finset ι) (S : ι → Set ℤ)
    (F : Equiv.Perm ℤ)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (S i) (S j))
    (ht : ∀ i ∈ s, ∃ t : Equiv.Perm ℤ, t ∈ classTranspositionGroup ∧
      (∀ x ∈ S i, t x = F x) ∧ (∀ x ∉ S i, t x = x)) :
    ∃ t : Equiv.Perm ℤ, t ∈ classTranspositionGroup ∧
      (∀ x, (∃ i ∈ s, x ∈ S i) → t x = F x) ∧
      (∀ x, (∀ i ∈ s, x ∉ S i) → t x = x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Subgroup.one_mem _, by simp, fun _ _ => rfl⟩
  | @insert i s hi ih =>
    obtain ⟨u, hu, hua, hub⟩ := ht i (Finset.mem_insert_self _ _)
    obtain ⟨v, hv, hva, hvb⟩ := ih
      (fun j hj k hk => hd j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
      (fun j hj => ht j (Finset.mem_insert_of_mem hj))
    refine ⟨u*v, Subgroup.mul_mem _ hu hv, ?_, ?_⟩
    · rintro x ⟨j, hj, hx⟩
      change u (v x) = F x
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hvb x, hua x hx]
        intro k hk hkx
        exact Set.disjoint_left.mp (hd j (Finset.mem_insert_self _ _) k
          (Finset.mem_insert_of_mem hk) (fun h => hi (h ▸ hk))) hx hkx
      · have hn : x ∉ S i := fun h =>
          Set.disjoint_left.mp (hd j (Finset.mem_insert_of_mem hj) i
            (Finset.mem_insert_self _ _) (fun e => hi (e ▸ hj))) hx h
        have hnx : v x ∉ S i := by
          intro h
          have he : v (v x) = v x := hvb _ (fun k hk hkx =>
            Set.disjoint_left.mp (hd i (Finset.mem_insert_self _ _) k
              (Finset.mem_insert_of_mem hk) (fun e => hi (e ▸ hk))) h hkx)
          exact hn (v.injective he ▸ h)
        rw [hub _ hnx, hva x ⟨j, hj, hx⟩]
    · intro x hx
      change u (v x) = x
      rw [hvb x (fun j hj => hx j (Finset.mem_insert_of_mem hj)),
        hub x (hx i (Finset.mem_insert_self _ _))]

private lemma affine_data {f : Equiv.Perm ℤ} (hf : IsResidueClassWiseAffine f)
    (hz : ∀ x : ℤ, 0 ≤ f x ↔ 0 ≤ x) :
    ∃ M : ℤ, 0 < M ∧ ∃ a b : ℤ → ℤ, ∀ i, 0 ≤ i → i < M →
      (0 ≤ b i ∧ b i < a i) ∧ ∀ k : ℤ, f (i + k*M) = b i + k*a i := by
  classical
  obtain ⟨M, hM, hh⟩ := hf
  have H (i : ℤ) : ∃ a b : ℤ, 0 ≤ i → i < M →
      (0 ≤ b ∧ b < a) ∧ ∀ k : ℤ, f (i+k*M) = b+k*a := by
    by_cases hi : 0 ≤ i ∧ i < M
    · obtain ⟨a, b, hab⟩ := hh i hi.1 hi.2
      exact ⟨a, b, fun _ _ => ⟨normalized_affine_chart hz hi.1 hi.2 hab,
        fun k => by rw [hab]; ring⟩⟩
    · exact ⟨0, 0, fun h₁ h₂ => (hi ⟨h₁, h₂⟩).elim⟩
  choose a b h using H
  exact ⟨M, hM, a, b, h⟩

private lemma embed_chart (r m i d k : ℤ) :
    r+i*m+k*(d*m) = r+(i+k*d)*m := by ring

private lemma embed_lt {r m i d : ℤ} (hrm : r < m) (hm : 0 < m) (hi : i < d) :
    r+i*m < d*m := by
  nlinarith [mul_le_mul_of_nonneg_right (show i+1 ≤ d by omega) hm.le]

private lemma copy_quot {f : Equiv.Perm ℤ} {M : ℤ} (hM : 0 < M) {a b : ℤ → ℤ}
    (h : ∀ i, 0 ≤ i → i < M →
      (0 ≤ b i ∧ b i < a i) ∧ ∀ k : ℤ, f (i+k*M) = b i+k*a i)
    {r s m n : ℤ} (hr : 0 ≤ r) (hrm : r < m) (hs : 0 ≤ s) (hsn : s < n)
    (hd : Disjoint (residueClass r m) (residueClass s n)) :
    copy r m (lt_of_le_of_lt hr hrm) f *
      (copy s n (lt_of_le_of_lt hs hsn) f)⁻¹ ∈ classTranspositionGroup := by
  classical
  have hm := lt_of_le_of_lt hr hrm
  have hn := lt_of_le_of_lt hs hsn
  have rs {k : ℤ} : r+k*m ∉ residueClass s n :=
    fun hk => Set.disjoint_left.mp hd ⟨k, rfl⟩ hk
  have sr {k : ℤ} : s+k*n ∉ residueClass r m :=
    fun hk => Set.disjoint_left.mp hd hk ⟨k, rfl⟩
  obtain ⟨t, ht, ht₁, ht₂⟩ := exists_class_transposition hr hrm hs hsn hd
  let F := t * (copy r m hm f * (copy s n hn f)⁻¹)
  have Fr (k : ℤ) : F (r+k*m) = s+f k*n := by
    change t (copy r m hm f ((copy s n hn f)⁻¹ (r+k*m))) = _
    rw [copy_inv, copy_off _ _ rs, copy_on, (ht₁ _).1]
  have Fs (k : ℤ) : F (s+f k*n) = r+k*m := by
    change t (copy r m hm f ((copy s n hn f)⁻¹ (s+f k*n))) = _
    rw [copy_inv, copy_on, f.symm_apply_apply, copy_off _ _ sr, (ht₁ _).2]
  have Foff (x : ℤ) (hx : x ∉ residueClass r m) (hy : x ∉ residueClass s n) :
      F x = x := by
    change t (copy r m hm f ((copy s n hn f)⁻¹ x)) = _
    rw [copy_inv, copy_off _ _ hy, copy_off _ _ hx, ht₂ _ hx hy]
  let R (i : ℤ) := residueClass (r+i*m) (M*m)
  let S (i : ℤ) := residueClass (s+b i*n) (a i*n)
  have Rmem {i x : ℤ} (hx : x ∈ R i) :
      ∃ k : ℤ, r+(i+k*M)*m = x := by
    obtain ⟨k, hk⟩ := hx
    exact ⟨k, (embed_chart r m i M k).symm.trans hk⟩
  have Smem {i x : ℤ} (hx : x ∈ S i) :
      ∃ k : ℤ, s+(b i+k*a i)*n = x := by
    obtain ⟨k, hk⟩ := hx
    exact ⟨k, (embed_chart s n (b i) (a i) k).symm.trans hk⟩
  have Rsub (i : ℤ) : R i ⊆ residueClass r m := by
    intro x hx
    obtain ⟨k, hk⟩ := Rmem hx
    exact ⟨i+k*M, hk⟩
  have Ssub (i : ℤ) : S i ⊆ residueClass s n := by
    intro x hx
    obtain ⟨k, hk⟩ := Smem hx
    exact ⟨b i+k*a i, hk⟩
  obtain ⟨u, hu, hua, hub⟩ := assemble (Finset.Ico 0 M) (fun i => R i ∪ S i) F (by
    intro i hi j hj hij
    obtain ⟨hi₀, hiM⟩ := Finset.mem_Ico.mp hi
    obtain ⟨hj₀, hjM⟩ := Finset.mem_Ico.mp hj
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · obtain ⟨k, hk⟩ := Rmem hx
      obtain ⟨l, hl⟩ := Rmem hy
      have e : i+k*M = j+l*M := mul_right_cancel₀ hm.ne' (by linarith)
      exact hij (by rw [← chart_mod hi₀ hiM k, ← chart_mod hj₀ hjM l, e])
    · exact Set.disjoint_left.mp hd (Rsub i hx) (Ssub j hy)
    · exact Set.disjoint_left.mp hd (Rsub j hy) (Ssub i hx)
    · obtain ⟨k, hk⟩ := Smem hx
      obtain ⟨l, hl⟩ := Smem hy
      have e : b i+k*a i = b j+l*a j := mul_right_cancel₀ hn.ne' (by linarith)
      rw [← (h i hi₀ hiM).2 k, ← (h j hj₀ hjM).2 l] at e
      have eq := f.injective e
      exact hij (by rw [← chart_mod hi₀ hiM k, ← chart_mod hj₀ hjM l, eq])) (by
    intro i hi
    obtain ⟨hi₀, hiM⟩ := Finset.mem_Ico.mp hi
    obtain ⟨hb, hab⟩ := (h i hi₀ hiM).1
    obtain ⟨v, hv, hva, hvb⟩ := exists_class_transposition
      (add_nonneg hr (mul_nonneg hi₀ hm.le)) (embed_lt hrm hm hiM)
      (add_nonneg hs (mul_nonneg hb hn.le)) (embed_lt hsn hn hab)
      (Set.disjoint_left.mpr (fun _ hx hy => Set.disjoint_left.mp hd (Rsub i hx) (Ssub i hy)))
    refine ⟨v, hv, ?_, fun x hx => hvb x (fun hr' => hx (Or.inl hr')) (fun hs' => hx (Or.inr hs'))⟩
    intro x hx
    rcases hx with hx | hx
    · obtain ⟨k, rfl⟩ := hx
      dsimp
      rw [(hva k).1, embed_chart, embed_chart, Fr, (h i hi₀ hiM).2]
    · obtain ⟨k, rfl⟩ := hx
      dsimp
      rw [(hva k).2, embed_chart, embed_chart, ← (h i hi₀ hiM).2, Fs])
  have eu : u = F := by
    ext x
    by_cases hx : x ∈ residueClass r m
    · obtain ⟨k, rfl⟩ := hx
      obtain ⟨i, hi₀, hiM, l, hl⟩ := cover_chart hM k
      exact hua _ ⟨i, Finset.mem_Ico.mpr ⟨hi₀, hiM⟩,
        Or.inl ⟨l, (embed_chart r m i M l).trans (congrArg (fun z => r+z*m) hl)⟩⟩
    · by_cases hy : x ∈ residueClass s n
      · obtain ⟨k, rfl⟩ := hy
        obtain ⟨i, hi₀, hiM, l, hl⟩ := cover_chart hM (f.symm k)
        have e : b i+l*a i = k := by
          rw [← (h i hi₀ hiM).2, hl, f.apply_symm_apply]
        exact hua _ ⟨i, Finset.mem_Ico.mpr ⟨hi₀, hiM⟩,
          Or.inr ⟨l, (embed_chart s n (b i) (a i) l).trans (congrArg (fun z => s+z*n) e)⟩⟩
      · rw [Foff _ hx hy]
        exact hub _ (fun i _ hmem => hmem.elim (fun h => hx (Rsub i h)) (fun h => hy (Ssub i h)))
  rw [eu] at hu
  simpa [F, ← mul_assoc] using Subgroup.mul_mem _ (Subgroup.inv_mem _ ht) hu

private abbrev ResidueRep (m : ℤ) := {r : ℤ // 0 ≤ r ∧ r < m}

private def block (m : ℤ) (hm : 0 < m) : ℤ ≃ ResidueRep m × ℤ where
  toFun x := (⟨x%m, Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm⟩, (x-x%m)/m)
  invFun p := p.1.val+p.2*m
  left_inv x := by
    obtain ⟨r, hr, hrm, k, hk⟩ := cover_chart hm x
    subst x
    change (r+k*m)%m + ((r+k*m-(r+k*m)%m)/m)*m = _
    rw [chart_mod hr hrm, residue_div hm]
  right_inv := by
    rintro ⟨⟨r, hr, hrm⟩, k⟩
    apply Prod.ext
    · exact Subtype.ext (chart_mod hr hrm k)
    · change (r+k*m-(r+k*m)%m)/m = k
      rw [chart_mod hr hrm, residue_div hm]

private def blockPerm {m : ℤ} (hm : 0 < m) (p : Equiv.Perm (ResidueRep m)) : Equiv.Perm ℤ :=
  (block m hm).trans ((p.prodCongr (Equiv.refl ℤ)).trans (block m hm).symm)

private lemma blockPerm_on {m : ℤ} (hm : 0 < m) (p : Equiv.Perm (ResidueRep m))
    (r : ResidueRep m) (k : ℤ) :
    blockPerm hm p (r.val+k*m) = (p r).val+k*m := by
  have E : block m hm (r.val+k*m) = (r,k) := (block m hm).apply_symm_apply (r,k)
  unfold blockPerm
  exact congrArg (fun z : ResidueRep m × ℤ => (p z.1).val+z.2*m) E

private lemma conjugate_block_mem {m : ℤ} (hm : 0 < m) (g : Equiv.Perm ℤ)
    (hz : ∀ x : ℤ, 0 ≤ g x ↔ 0 ≤ x)
    (hg : ∀ r : ResidueRep m, ∃ a : ℤ, ∀ k : ℤ, g (r.val+k*m) = g r.val+k*a)
    (p : Equiv.Perm (ResidueRep m)) :
    g * blockPerm hm p * g⁻¹ ∈ classTranspositionGroup := by
  classical
  let : Fintype (ResidueRep m) := Fintype.ofFinset (Finset.Ico 0 m) (fun _ => Finset.mem_Ico)
  induction p using Equiv.Perm.swap_induction_on with
  | one =>
    have e : blockPerm hm (1 : Equiv.Perm (ResidueRep m)) = 1 := by
      ext x
      obtain ⟨r, hr, hrm, k, rfl⟩ := cover_chart hm x
      exact blockPerm_on hm 1 ⟨r, hr, hrm⟩ k
    simp [e]
  | swap_mul p u v huv ih =>
    obtain ⟨a, ha⟩ := hg u
    obtain ⟨b, hb⟩ := hg v
    have hu := normalized_affine_chart hz (a := a) (b := g u.val) u.property.1 u.property.2
      (fun k => by rw [ha]; ring)
    have hv := normalized_affine_chart hz (a := b) (b := g v.val) v.property.1 v.property.2
      (fun k => by rw [hb]; ring)
    have hd : Disjoint (residueClass (g u.val) a) (residueClass (g v.val) b) := by
      apply Set.disjoint_left.mpr
      rintro x ⟨k, hk⟩ ⟨l, hl⟩
      have e : g u.val+k*a = g v.val+l*b := hk.trans hl.symm
      rw [← ha, ← hb] at e
      have e' := g.injective e
      exact huv (Subtype.ext (by rw [← chart_mod u.property.1 u.property.2 k,
        ← chart_mod v.property.1 v.property.2 l, e']))
    obtain ⟨t, ht, ht₁, ht₂⟩ := exists_class_transposition hu.1 hu.2 hv.1 hv.2 hd
    have e : g * blockPerm hm (Equiv.swap u v * p) * g⁻¹ =
        t * (g * blockPerm hm p * g⁻¹) := by
      ext x
      obtain ⟨r, hr, hrm, k, hk⟩ := cover_chart hm (g.symm x)
      let R : ResidueRep m := ⟨r, hr, hrm⟩
      let z := p R
      change g (blockPerm hm (Equiv.swap u v * p) (g.symm x)) =
        t (g (blockPerm hm p (g.symm x)))
      rw [← hk, blockPerm_on hm _ R, blockPerm_on hm _ R]
      change g ((Equiv.swap u v z).val+k*m) = t (g (z.val+k*m))
      by_cases hz₁ : z = u
      · rw [hz₁, Equiv.swap_apply_left, ha, hb, (ht₁ k).1]
      by_cases hz₂ : z = v
      · rw [hz₂, Equiv.swap_apply_right, ha, hb, (ht₁ k).2]
      rw [Equiv.swap_apply_of_ne_of_ne hz₁ hz₂]
      symm
      apply ht₂
      · rintro ⟨j, hj⟩
        have E : g u.val+j*a = g (z.val+k*m) := hj
        rw [← ha] at E
        have E' := g.injective E
        exact hz₁ (Subtype.ext (by rw [← chart_mod z.property.1 z.property.2 k,
          ← chart_mod u.property.1 u.property.2 j, E']))
      · rintro ⟨j, hj⟩
        have E : g v.val+j*b = g (z.val+k*m) := hj
        rw [← hb] at E
        have E' := g.injective E
        exact hz₂ (Subtype.ext (by rw [← chart_mod z.property.1 z.property.2 k,
          ← chart_mod v.property.1 v.property.2 j, E']))
    rw [e]
    exact Subgroup.mul_mem _ ht ih

private lemma blockPerm_mem {m : ℤ} (hm : 0 < m) (p : Equiv.Perm (ResidueRep m)) :
    blockPerm hm p ∈ classTranspositionGroup := by
  have h := conjugate_block_mem hm 1 (fun _ => Iff.rfl) (fun _ => ⟨m, fun _ => rfl⟩) p
  simpa using h

private lemma periodic_mem {g : Equiv.Perm ℤ} {m : ℤ} (hm : 0 < m)
    (hz : ∀ x : ℤ, 0 ≤ g x ↔ 0 ≤ x)
    (hg : ∀ x k : ℤ, g (x+k*m) = g x+k*m) :
    g ∈ classTranspositionGroup := by
  have bounds (r : ResidueRep m) : 0 ≤ g r.val ∧ g r.val < m := by
    refine ⟨(hz _).2 r.property.1, ?_⟩
    have h := (hz (r.val+(-1)*m)).1
    rw [hg] at h
    have hr := r.property.2
    omega
  let T (r : ResidueRep m) : ResidueRep m := ⟨g r.val, bounds r⟩
  have hT : Function.Bijective T := by
    constructor
    · intro u v e
      exact Subtype.ext (g.injective (congrArg Subtype.val e))
    · intro y
      obtain ⟨r, hr, hrm, k, e⟩ := cover_chart hm (g.symm y.val)
      have e' : g r+k*m = y.val := by rw [← hg, e, g.apply_symm_apply]
      refine ⟨⟨r, hr, hrm⟩, Subtype.ext ?_⟩
      have hb := bounds ⟨r, hr, hrm⟩
      change g r = y.val
      rw [← chart_mod hb.1 hb.2 k, e', Int.emod_eq_of_lt y.property.1 y.property.2]
  let p := Equiv.ofBijective T hT
  have e : g = blockPerm hm p := by
    ext x
    obtain ⟨r, hr, hrm, k, rfl⟩ := cover_chart hm x
    rw [hg]
    exact (blockPerm_on hm p ⟨r, hr, hrm⟩ k).symm
  rw [e]
  exact blockPerm_mem hm p

private lemma tile_bounds {r m k n : ℤ} (hr : 0 ≤ r) (hrm : r < m) :
    (0 ≤ r+k*m ∧ r+k*m < n*m) ↔ (0 ≤ k ∧ k < n) := by
  rw [normalized_sign hr hrm]
  have h := normalized_sign hr hrm (k-n)
  rw [show r+(k-n)*m = r+k*m-n*m by ring] at h
  omega

private def tile (m n : ℤ) (hm : 0 < m) : ResidueRep (n*m) ≃ ResidueRep m × ResidueRep n where
  toFun x :=
    let p := block m hm x.val
    ⟨p.1, ⟨p.2, (tile_bounds p.1.property.1 p.1.property.2).mp
      (show 0 ≤ (block m hm).symm p ∧ (block m hm).symm p < n*m by
        dsimp [p]
        rw [(block m hm).symm_apply_apply]
        exact x.property)⟩⟩
  invFun p := ⟨p.1.val+p.2.val*m, (tile_bounds p.1.property.1 p.1.property.2).mpr p.2.property⟩
  left_inv x := Subtype.ext ((block m hm).symm_apply_apply x.val)
  right_inv p := by
    have h := (block m hm).apply_symm_apply (p.1,p.2.val)
    apply Prod.ext
    · exact congrArg (fun q : ResidueRep m × ℤ => q.1) h
    · apply Subtype.ext
      exact congrArg (fun q : ResidueRep m × ℤ => q.2) h

private def repCast {m n : ℤ} (h : m = n) : ResidueRep m ≃ ResidueRep n where
  toFun x := ⟨x.val, h ▸ x.property⟩
  invFun x := ⟨x.val, h.symm ▸ x.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private lemma shuffle {M : ℤ} (hM : 0 < M) :
    ∃ p : Equiv.Perm (ResidueRep (2*M)),
      ∀ (i : ResidueRep M) (j : ResidueRep 2) (k : ℤ),
        blockPerm (mul_pos (by norm_num) hM) p (i.val+(j.val+2*k)*M) =
          j.val+2*(i.val+k*M) := by
  let e := tile M 2 hM
  let e' : ResidueRep (2*M) ≃ ResidueRep 2 × ResidueRep M :=
    (repCast (mul_comm 2 M)).trans (tile 2 M (by norm_num))
  let p := e.trans ((Equiv.prodComm (ResidueRep M) (ResidueRep 2)).trans e'.symm)
  refine ⟨p, ?_⟩
  intro i j k
  have he : e (e.symm (i,j)) = (i,j) := e.apply_symm_apply _
  have hx : (e.symm (i,j)).val = i.val+j.val*M := rfl
  have hy : (e'.symm (j,i)).val = j.val+i.val*2 :=
    rfl
  rw [show i.val+(j.val+2*k)*M = (e.symm (i,j)).val+k*(2*M) by rw [hx]; ring,
    blockPerm_on]
  change (e'.symm (Equiv.prodComm (ResidueRep M) (ResidueRep 2) (e (e.symm (i,j))))).val+k*(2*M) = _
  rw [he]
  change (e'.symm (j,i)).val+k*(2*M) = _
  rw [hy]
  ring

private lemma copy_sign {r m : ℤ} (hr : 0 ≤ r) (hrm : r < m) {f : Equiv.Perm ℤ}
    (hz : ∀ x : ℤ, 0 ≤ f x ↔ 0 ≤ x) (x : ℤ) :
    0 ≤ copy r m (lt_of_le_of_lt hr hrm) f x ↔ 0 ≤ x := by
  by_cases hx : x ∈ residueClass r m
  · obtain ⟨k, rfl⟩ := hx
    dsimp
    rw [copy_on, normalized_sign hr hrm, normalized_sign hr hrm, hz]
  · rw [copy_off _ _ hx]

private lemma even_odd_disjoint : Disjoint (residueClass 0 2) (residueClass 1 2) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨k, hk⟩ ⟨l, hl⟩
  change 0+k*2 = x at hk
  change 1+l*2 = x at hl
  omega

private lemma double_copy {f : Equiv.Perm ℤ} {M : ℤ} (hM : 0 < M) {a b : ℤ → ℤ}
    (h : ∀ i, 0 ≤ i → i < M →
      (0 ≤ b i ∧ b i < a i) ∧ ∀ k : ℤ, f (i+k*M) = b i+k*a i)
    (hz : ∀ x : ℤ, 0 ≤ f x ↔ 0 ≤ x) :
    f * (copy 0 2 (by norm_num) f * copy 1 2 (by norm_num) f)⁻¹ ∈
      classTranspositionGroup := by
  classical
  let D := copy 0 2 (by norm_num) f * copy 1 2 (by norm_num) f
  have D_on (j : ResidueRep 2) (x : ℤ) : D (j.val+2*x) = j.val+2*f x := by
    have hj₀ := j.property.1
    have hj₂ := j.property.2
    have hd := Set.disjoint_left.mp even_odd_disjoint
    have H₀ (y : ℤ) : 0+y*2 ∉ residueClass 1 2 := fun hy => hd ⟨y, rfl⟩ hy
    have H₁ (y : ℤ) : 1+y*2 ∉ residueClass 0 2 := fun hy => hd hy ⟨y, rfl⟩
    rw [mul_comm 2 x, mul_comm 2 (f x)]
    change copy 0 2 (by norm_num) f (copy 1 2 (by norm_num) f (j.val+x*2)) = _
    rcases (show j.val = 0 ∨ j.val = 1 by omega) with e | e
    · rw [e, copy_off _ _ (H₀ x), copy_on]
    · rw [e, copy_on, copy_off _ _ (H₁ (f x))]
  obtain ⟨P, hp₁⟩ := shuffle hM
  have hm₂ : 0 < 2*M := mul_pos (by norm_num) hM
  let p := blockPerm hm₂ P
  have hp := blockPerm_mem hm₂ P
  let Q := D * p * f⁻¹
  have Q_on (i : ResidueRep M) (j : ResidueRep 2) (k : ℤ) :
      Q (b i.val+(j.val+2*k)*a i.val) = j.val+2*(b i.val+k*a i.val) := by
    have hi := (h i.val i.property.1 i.property.2).2
    change D (p (f.symm (b i.val+(j.val+2*k)*a i.val))) = _
    rw [← hi, f.symm_apply_apply, hp₁, D_on, hi]
  let L : ℤ := (Finset.Ico 0 M).prod (fun i => 2*a i)
  have hL : 0 < L := by
    apply Finset.prod_pos
    intro i hi
    have hb := (h i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2).1
    omega
  have hQ : Q ∈ classTranspositionGroup := by
    apply periodic_mem hL
    · intro x
      have hpz := (class_transposition_group_forward hp).2
      change 0 ≤ copy 0 2 (by norm_num) f (copy 1 2 (by norm_num) f (p (f.symm x))) ↔ 0 ≤ x
      rw [copy_sign (by norm_num : (0:ℤ) ≤ 0) (by norm_num : (0:ℤ) < 2) hz,
        copy_sign (by norm_num : (0:ℤ) ≤ 1) (by norm_num : (1:ℤ) < 2) hz, hpz]
      exact (hz (f.symm x)).symm.trans (by rw [f.apply_symm_apply])
    · intro x t
      obtain ⟨i, hi, hiM, l, hl⟩ := cover_chart hM (f.symm x)
      obtain ⟨j, hj, hj₂, k, hk⟩ := cover_chart (by norm_num : (0:ℤ) < 2) l
      let I : ResidueRep M := ⟨i, hi, hiM⟩
      let J : ResidueRep 2 := ⟨j, hj, hj₂⟩
      have e : b i+(j+2*k)*a i = x := by
        rw [mul_comm 2 k, hk, ← (h i hi hiM).2, hl, f.apply_symm_apply]
      have hdiv : 2*a i ∣ L :=
        Finset.dvd_prod_of_mem (fun i => 2*a i) (Finset.mem_Ico.mpr ⟨hi, hiM⟩)
      obtain ⟨d, hd⟩ := hdiv
      have e' : x+t*L = b i+(j+2*(k+t*d))*a i := by rw [← e, hd]; ring
      rw [e', Q_on I J, ← e, Q_on I J, hd]
      dsimp [I, J]
      ring
  have hconj : f * p * f⁻¹ ∈ classTranspositionGroup := by
    apply conjugate_block_mem hm₂ f hz _ P
    intro r
    obtain ⟨i, hi, hiM, j, hj⟩ := cover_chart hM r.val
    refine ⟨2*a i, fun k => ?_⟩
    rw [← hj, show i+j*M+k*(2*M) = i+(j+2*k)*M by ring,
      (h i hi hiM).2, (h i hi hiM).2]
    ring
  have hd : D * f⁻¹ ∈ classTranspositionGroup := by
    have he : D * f⁻¹ = Q * (f * p⁻¹ * f⁻¹) := by
      simp [Q, mul_assoc]
    rw [he]
    apply Subgroup.mul_mem _ hQ
    simpa [mul_inv_rev, mul_assoc] using Subgroup.inv_mem classTranspositionGroup hconj
  simpa [D, mul_inv_rev] using classTranspositionGroup.inv_mem hd

private lemma twice_copy (j : ℤ) (f : Equiv.Perm ℤ) :
    copy 0 2 (by norm_num) (copy j 2 (by norm_num) f) =
      copy (2*j) 4 (by norm_num) f := by
  ext x
  by_cases hx : x ∈ residueClass 0 2
  · obtain ⟨k, rfl⟩ := hx
    dsimp
    rw [copy_on]
    by_cases hk : k ∈ residueClass j 2
    · obtain ⟨l, rfl⟩ := hk
      dsimp
      rw [copy_on, show 0+(j+l*2)*2 = 2*j+l*4 by ring, copy_on]
      ring
    · have hnx : 0+k*2 ∉ residueClass (2*j) 4 := by
        rw [residue_dvd] at hk ⊢
        omega
      rw [copy_off _ _ hk, copy_off _ _ hnx]
  · have hn : x ∉ residueClass (2*j) 4 := by
      rw [residue_dvd] at hx ⊢
      omega
    rw [copy_off _ _ hx, copy_off _ _ hn]

private lemma copies_commute {r s m n : ℤ} (hm : 0 < m) (hn : 0 < n)
    (hd : Disjoint (residueClass r m) (residueClass s n)) (f : Equiv.Perm ℤ) :
    Commute (copy r m hm f) (copy s n hn f) := by
  ext x
  change copy r m hm f (copy s n hn f x) = copy s n hn f (copy r m hm f x)
  by_cases hx : x ∈ residueClass r m
  · obtain ⟨k, rfl⟩ := hx
    have H (k : ℤ) : r+k*m ∉ residueClass s n :=
      fun h => Set.disjoint_left.mp hd ⟨k, rfl⟩ h
    dsimp
    rw [copy_off _ _ (H k), copy_on, copy_off _ _ (H (f k))]
  · have he : copy s n hn f x ∉ residueClass r m := by
      intro hk
      by_cases hy : x ∈ residueClass s n
      · obtain ⟨k, rfl⟩ := hy
        dsimp at hk
        rw [copy_on] at hk
        exact Set.disjoint_left.mp hd hk ⟨f k, rfl⟩
      · rw [copy_off _ _ hy] at hk
        exact hx hk
    rw [copy_off _ _ he, copy_off _ _ hx]

private lemma class_transposition_group_reverse {f : Equiv.Perm ℤ}
    (hf : IsResidueClassWiseAffine f) (hz : ∀ x : ℤ, 0 ≤ f x ↔ 0 ≤ x) :
    f ∈ classTranspositionGroup := by
  obtain ⟨M, hM, a, b, hab⟩ := affine_data hf hz
  let H := classTranspositionGroup
  let A := copy 0 2 (by norm_num) f
  let Z := copy 1 2 (by norm_num) f
  let B := copy 0 4 (by norm_num) f
  let C := copy 2 4 (by norm_num) f
  have hAZ : A * Z⁻¹ ∈ H :=
    copy_quot hM hab (by norm_num) (by norm_num) (by norm_num) (by norm_num) even_odd_disjoint
  have hCZ : C * Z⁻¹ ∈ H := by
    apply copy_quot hM hab (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    apply Set.disjoint_left.mpr
    rintro x ⟨k, hk⟩ ⟨l, hl⟩
    change 2+k*4 = x at hk
    change 1+l*2 = x at hl
    omega
  have hBCd : Disjoint (residueClass 0 4) (residueClass 2 4) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨k, hk⟩ ⟨l, hl⟩
    change 0+k*4 = x at hk
    change 2+l*4 = x at hl
    omega
  have hBC : B * C⁻¹ ∈ H :=
    copy_quot hM hab (by norm_num) (by norm_num) (by norm_num) (by norm_num) hBCd
  have hAC : A * C⁻¹ ∈ H := by
    simpa [mul_assoc] using H.mul_mem hAZ (H.inv_mem hCZ)
  have hdup : f * (A * Z)⁻¹ ∈ H := double_copy hM hab hz
  have hdupA : A * (B * C)⁻¹ ∈ H := by
    have h := copy_mem (by norm_num : (0:ℤ) ≤ 0) (by norm_num : (0:ℤ) < 2) hdup
    have hi : copy 0 2 (by norm_num) ((A * Z)⁻¹) = (copy 0 2 (by norm_num) (A * Z))⁻¹ :=
      (copy_inv (r := 0) (by norm_num) (A * Z)).symm
    rw [copy_mul, hi, copy_mul, show copy 0 2 (by norm_num) A = B from twice_copy 0 f,
      show copy 0 2 (by norm_num) Z = C from twice_copy 1 f] at h
    exact h
  have hA : A ∈ H := cancel_two_copies H hAC hBC hdupA (copies_commute _ _ hBCd f)
  have hZ : Z ∈ H := by
    simpa [mul_assoc] using H.mul_mem (H.inv_mem hAZ) hA
  simpa [mul_assoc] using H.mul_mem hdup (H.mul_mem hA hZ)

theorem OMA.solution : type_of% @OMA.S_mo_112469.main := by
  intro f
  exact ⟨class_transposition_group_forward, fun h => class_transposition_group_reverse h.1 h.2⟩
