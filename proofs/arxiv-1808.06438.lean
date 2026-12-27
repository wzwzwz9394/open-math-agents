import OMAStatements.S_arxiv_1808_06438

/-! Equivalence of polymatroidal degree-d sets and revlex linear quotients. -/

open OMA.S_arxiv_1808_06438 Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_06438.main := by
  classical
  intro n d G hdeg
  constructor
  · intro hpoly r hr u hu v hv ⟨i, hi, htop⟩
    obtain ⟨j, hj, hm⟩ := hpoly u hu v hv i hi
    have hij : i ≠ j := by rintro rfl; omega
    have hji : r j < r i := by
      rcases lt_trichotomy (r j) (r i) with h | h | h
      · exact h
      · exact (hij (hr h).symm).elim
      · have := htop j h; omega
    refine ⟨j, hj, exchange v i j, hm, ⟨i, by simp [exchange, hij]; omega, fun k hk => ?_⟩,
      fun k => by dsimp [exchange]; omega⟩
    have hki : k ≠ i := by rintro rfl; exact lt_irrefl _ hk
    have hkj : k ≠ j := by rintro rfl; omega
    simp [exchange, hki, hkj]
  · intro hlin u₀ hu₀ v hv i hi₀
    let C := G.filter fun x => x i < v i ∧ ∀ l, v l < x l → v l < u₀ l
    obtain ⟨u, huC, huMin⟩ := C.exists_min_image (fun x => ∑ l, (x l - v l))
      ⟨u₀, mem_filter.mpr ⟨hu₀, hi₀, fun _ h => h⟩⟩
    obtain ⟨hu, hiu, hsub⟩ := mem_filter.mp huC
    let r : Fin n → ℕ := fun k => (if k = i then 2 * n else if v k < u k then n else 0) + k.val
    have hr : Function.Injective r := fun a b h => by
      have := a.isLt; have := b.isLt; apply Fin.ext; dsimp [r] at h; split_ifs at h <;> omega
    let F : Set (Exponents n) :=
      {x | x ∈ G ∧ x i = v i ∧ ∀ l, if v l < u l then x l ≤ u l else x l = v l}
    have htr : ∀ {a b c}, RevLexGreater r a b → RevLexGreater r b c → RevLexGreater r a c := by
      rintro a b c ⟨p, hp, hpT⟩ ⟨q, hq, hqT⟩
      rcases lt_trichotomy (r p) (r q) with h | h | h
      · exact ⟨q, (hpT q h).trans_lt hq, fun l hl => (hpT l (h.trans hl)).trans (hqT l hl)⟩
      · have := hr h; subst q; exact ⟨p, hp.trans hq, fun l hl => (hpT l hl).trans (hqT l hl)⟩
      · exact ⟨p, hp.trans_le (hqT p h).le, fun l hl => (hpT l hl).trans (hqT l (h.trans hl))⟩
    let : IsStrictOrder (Exponents n) (RevLexGreater r) :=
      { irrefl := fun _ ⟨_, h, _⟩ => lt_irrefl _ h, trans := fun _ _ _ => htr }
    have hwf : WellFounded (Subrel (RevLexGreater r) (· ∈ F)) :=
      (G.finite_toSet.subset fun _ h => h.1).wellFoundedOn
    obtain ⟨⟨w, hw, hwi, hwc⟩, _, hwMax⟩ :=
      hwf.has_min Set.univ ⟨⟨v, hv, rfl, fun l => by split_ifs <;> omega⟩, Set.mem_univ _⟩
    have huw : RevLexGreater r u w := ⟨i, by omega, fun l hl => by
      have := l.isLt; have hli : l ≠ i := by rintro rfl; exact lt_irrefl _ hl
      have : r l < r i := by dsimp [r]; simp only [if_true, if_neg hli]; split_ifs <;> omega
      omega⟩
    obtain ⟨j, hj, x, hx, ⟨k, hk, htop⟩, hxb⟩ := hlin r hr u hu w hw huw
    have hvu : v j < u j := by
      by_contra! h; have := hwc j; simp [not_lt.mpr h] at this; omega
    have hji : j ≠ i := by rintro rfl; omega
    have he : ∀ l, x l + (if l = k then 1 else 0) = w l + (if l = j then 1 else 0) := fun l =>
      (sum_eq_sum_iff_of_le (s := univ)
        (f := fun a => x a + if a = k then 1 else 0)
        (g := fun a => w a + if a = j then 1 else 0)
        (fun a _ => by have := hxb a; by_cases hak : a = k <;> (try subst a) <;> split_ifs at * <;> omega)).mp
        (by simp [sum_add_distrib, hdeg x hx, hdeg w hw]) l (mem_univ l)
    have hkj : k ≠ j := by rintro rfl; have := he k; simp at this; omega
    have hkr : r j < r k := by
      rcases lt_trichotomy (r j) (r k) with h | h | h
      · exact h
      · exact (hkj (hr h).symm).elim
      · have := htop j h; have := he j; simp [hkj.symm] at this; omega
    have hxEq : x = exchange w k j := funext fun l => by
      have := he l; have := he k; dsimp [exchange]; split_ifs at * <;> omega
    have hki : k = i := by
      by_contra hki
      have hvk : v k < u k := by
        by_contra! h; have := j.isLt; have := k.isLt
        dsimp [r] at hkr; simp [hji, hki, hvu, not_lt.mpr h] at hkr; omega
      have hxF : x ∈ F := ⟨hx, by simp [hxEq, exchange, Ne.symm hki, hji.symm, hwi], fun l => by
        have := hwc l; have := he l
        by_cases hlj : l = j <;> by_cases hlk : l = k <;> (try subst l) <;> split_ifs at * <;> omega⟩
      exact hwMax ⟨x, hxF⟩ (Set.mem_univ _) ⟨k, hk, htop⟩
    subst k
    have hle : ∀ l, x l - v l ≤ u l - v l := fun l => by
      have := hwc l; have := he l
      by_cases hlj : l = j <;> (try subst l) <;> split_ifs at * <;> omega
    have hxC : x ∈ C := mem_filter.mpr
      ⟨hx, by have := he i; simp [hji.symm, hwi] at this; omega, fun l hl => hsub l (by have := hle l; omega)⟩
    have heq : ∀ l, x l - v l = u l - v l := fun l => le_antisymm (hle l) (by
      by_contra! h
      exact not_lt_of_ge (huMin x hxC) (sum_lt_sum (fun a _ => hle a) ⟨l, mem_univ _, h⟩))
    have hvw : ∀ l, v l ≤ w l := fun l => by
      have := hwc l; have := heq l; have := he l; split_ifs at * <;> omega
    have hwv : w = v := funext fun l =>
      ((sum_eq_sum_iff_of_le (fun a _ => hvw a)).mp ((hdeg v hv).trans (hdeg w hw).symm) l (mem_univ l)).symm
    exact ⟨j, hsub j hvu, by rw [← hwv, ← hxEq]; exact hx⟩
