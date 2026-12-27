import OMAStatements.S_mo_187308

section

open OMA.S_mo_187308

namespace W187308

variable {n : ℕ} [NeZero n] {H : AddSubgroup (ZMod n)}

lemma quotEquiv {A T : Type} [AddCommGroup A] [AddCommGroup T] (Z B : AddSubgroup A) (φ : A →+ T)
    (hs : ∀ t, ∃ z ∈ Z, φ z = t) (hk : ∀ z ∈ Z, φ z = 0 ↔ z ∈ B) :
    Nonempty (Z ⧸ B.addSubgroupOf Z ≃+ T) := by
  rw [show B.addSubgroupOf Z = (φ.comp Z.subtype).ker by ext z; exact (hk z z.2).symm]
  exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective _ fun t => (hs t).elim fun z h => ⟨⟨z, h.1⟩, h.2⟩⟩

lemma quotTriv {A : Type} [AddCommGroup A] (Z B : AddSubgroup A) (h : Z ≤ B) :
    Subsingleton (Z ⧸ B.addSubgroupOf Z) :=
  QuotientAddGroup.subsingleton_iff.2 (AddSubgroup.addSubgroupOf_eq_top.2 h)

/-- Invariant functions. -/
def Inv (f : Fn H) : Prop := ∀ (g : ZMod n) c x, f ((g : ZMod n ⧸ H) + c) (g + x) = f c x

def cst (a : ℤ) : Fn H := fun _ _ => a

lemma mem_mid {k j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 2 * k) (f : Fn H) : f ∈ Ch H k j ↔ Inv f := by
  rcases j with _ | i
  · omega
  exact ⟨fun h => h.1, fun h => ⟨h, fun c x y (hy : y = 0) => by simp [hy], fun _ => by omega⟩⟩

lemma mem_zero {k : ℕ} (f : Fn H) : f ∈ Ch H k 0 ↔ ∃ a, f = cst a := by
  constructor
  · rintro ⟨h, h2, -⟩
    refine ⟨f 0 0, ?_⟩
    funext c x
    induction c using QuotientAddGroup.induction_on with
    | H g => rw [← add_sub_cancel g x, h2 _ g _ trivial]; simpa [cst] using h g 0 0
  · rintro ⟨a, rfl⟩
    exact ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun h => by omega⟩

lemma mem_high {k j : ℕ} (h : 2 * k < j) (f : Fn H) : f ∈ Ch H k j ↔ f = 0 :=
  ⟨fun hf => hf.2.2 h, fun e => e ▸ zero_mem _⟩

lemma inv_eq {f : Fn H} (h : Inv f) (c : ZMod n ⧸ H) (x : ZMod n) :
    f c x = f (c - (x : ZMod n ⧸ H)) 0 := by
  simpa using h x (c - x) 0

/-- The invariant function with prescribed values on `x = 0`. -/
def ext0 (ψ : ZMod n ⧸ H → ℤ) : Fn H := fun c x => ψ (c - (x : ZMod n ⧸ H))

lemma inv_ext0 (ψ : ZMod n ⧸ H → ℤ) : Inv (ext0 ψ : Fn H) := by
  intro g c x
  simp only [ext0, QuotientAddGroup.mk_add]
  congr 1
  abel

noncomputable instance : Fintype (ZMod n ⧸ H) := Fintype.ofFinite _

instance : One (ZMod n ⧸ H) := ⟨((1 : ZMod n) : ZMod n ⧸ H)⟩

lemma one_eq : ((1 : ZMod n) : ZMod n ⧸ H) = 1 := rfl

/-- Total mass of an invariant function. -/
noncomputable def S : Fn H →+ ℤ := AddMonoidHom.mk' (fun f => ∑ c, f c 0) fun a b => by
  simp [Finset.sum_add_distrib]

lemma S_apply (f : Fn H) : S f = ∑ c, f c 0 := rfl

lemma sum_quot (ψ : ZMod n ⧸ H → ℤ) :
    ∑ x : ZMod n, ψ (x : ZMod n ⧸ H) = Nat.card H * ∑ c, ψ c := by
  classical
  rw [← Fintype.sum_fiberwise' QuotientAddGroup.mk ψ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  congr 2
  exact (Nat.card_congr (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet H {c})).trans (by simp)

lemma norm_eq {f : Fn H} (h : Inv f) : norm H f = cst (Nat.card H * S f) := by
  funext c x
  change ∑ y, f c y = Nat.card H * ∑ c, f c 0
  induction c using QuotientAddGroup.induction_on with
  | H g =>
    rw [← sum_quot, ← Equiv.sum_comp (Equiv.subLeft g)]
    exact Finset.sum_congr rfl fun y _ => by rw [inv_eq h]; simp

lemma ind {P : ZMod n ⧸ H → Prop} (h0 : P 0) (h : ∀ c, P c → P (c + 1)) (c) : P c := by
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective g
  induction m with
  | zero => simpa using h0
  | succ m ih => rw [Nat.cast_succ]; exact h _ ih

lemma cst_of {f : Fn H} (h : Inv f) (h1 : ∀ c x, f c (x + 1) = f c x) : ∃ a, f = cst a := by
  have e : ∀ c x (m : ℕ), f c (x + m) = f c x := fun c x m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, ← add_assoc, h1, ih]
  exact (mem_zero (k := 0) f).1 ⟨h, fun c x y _ => by simpa using e c x y.val, fun h => by omega⟩

lemma cst_sh {f : Fn H} : Inv f ∧ shift H f = 0 ↔ ∃ a, f = cst a := by
  refine ⟨fun ⟨h, h0⟩ => cst_of h fun c x => by simpa [shift, sub_eq_zero] using congrFun (congrFun h0 c) (x + 1), ?_⟩
  rintro ⟨a, rfl⟩
  exact ⟨fun _ _ _ => rfl, funext fun _ => funext fun _ => sub_self a⟩

lemma cst_co {f : Fn H} : Inv f ∧ coshift H f = 0 ↔ ∃ a, f = cst a := by
  refine ⟨fun ⟨h, h0⟩ => cst_of h fun c x => .symm <| by simpa [coshift, sub_eq_zero] using congrFun (congrFun h0 c) x, ?_⟩
  rintro ⟨a, rfl⟩
  exact ⟨fun _ _ _ => rfl, funext fun _ => funext fun _ => sub_self a⟩

/-- A function of mass zero on `G/H` is a difference. -/
lemma sum_zero (ψ : ZMod n ⧸ H → ℤ) (h : ∑ c, ψ c = 0) :
    ∃ χ : ZMod n ⧸ H → ℤ, ∀ c, ψ c = χ c - χ (c - 1) := by
  classical
  let D : (ZMod n ⧸ H → ℤ) →+ (ZMod n ⧸ H → ℤ) :=
    AddMonoidHom.mk' (fun χ c => χ c - χ (c - 1)) fun a b => by
      funext c; simp only [Pi.add_apply]; ring
  have single : ∀ a, (Pi.single a 1 - Pi.single 0 1 : ZMod n ⧸ H → ℤ) ∈ D.range := by
    intro a
    induction a using ind with
    | h0 => simp
    | h a ih =>
      convert sub_mem ih ⟨Pi.single a 1, rfl⟩ using 1
      funext c
      simp only [D, AddMonoidHom.mk'_apply, Pi.sub_apply, Pi.single_apply, sub_eq_iff_eq_add]
      ring
  have e : ψ = ∑ a, ψ a • (Pi.single a 1 - Pi.single 0 1 : ZMod n ⧸ H → ℤ) := by
    funext c
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, h, zero_mul, sub_zero]
    simp [Pi.single_apply]
  obtain ⟨χ, hχ⟩ : ψ ∈ D.range := by
    rw [e]
    exact sum_mem fun a _ => zsmul_mem (single a) _
  exact ⟨χ, fun c => (congrFun hχ c).symm⟩

lemma img_sh {f : Fn H} : (∃ g, Inv g ∧ shift H g = f) ↔ Inv f ∧ S f = 0 := by
  constructor
  · rintro ⟨g, h, rfl⟩
    refine ⟨fun a c x => ?_, ?_⟩
    · change g _ (a + x) - g _ (a + x - 1) = g c x - g c (x - 1)
      rw [h, add_sub_assoc, h]
    · change ∑ c, (g c 0 - g c (0 - 1)) = 0
      rw [Finset.sum_sub_distrib, sub_eq_zero, ← Equiv.sum_comp (Equiv.addRight (1 : ZMod n ⧸ H))]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [inv_eq h c (0 - 1), QuotientAddGroup.mk_sub]
      simp [one_eq]
  · rintro ⟨h, h0⟩
    obtain ⟨χ, hχ⟩ := sum_zero (fun c => f c 0) h0
    refine ⟨ext0 (fun c => - χ (c - 1)), inv_ext0 _, ?_⟩
    funext c x
    change (- χ (c - x - 1)) - (- χ (c - ((x - 1 : ZMod n) : ZMod n ⧸ H) - 1)) = f c x
    rw [inv_eq h, hχ, QuotientAddGroup.mk_sub, one_eq]
    have : c - ((x : ZMod n ⧸ H) - 1) - 1 = c - x := by abel
    rw [this]; ring

lemma img_co {f : Fn H} : (∃ g, Inv g ∧ coshift H g = f) ↔ Inv f ∧ S f = 0 := by
  constructor
  · rintro ⟨g, h, rfl⟩
    refine ⟨fun a c x => ?_, ?_⟩
    · change g _ (a + x) - g _ (a + x + 1) = g c x - g c (x + 1)
      rw [h, add_assoc, h]
    · change ∑ c, (g c 0 - g c (0 + 1)) = 0
      rw [Finset.sum_sub_distrib, sub_eq_zero, ← Equiv.sum_comp (Equiv.subRight (1 : ZMod n ⧸ H))]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [inv_eq h c (0 + 1), zero_add, one_eq]
      simp
  · rintro ⟨h, h0⟩
    obtain ⟨χ, hχ⟩ := sum_zero (fun c => f c 0) h0
    refine ⟨ext0 χ, inv_ext0 _, ?_⟩
    funext c x
    change χ (c - x) - χ (c - ((x + 1 : ZMod n) : ZMod n ⧸ H)) = f c x
    rw [inv_eq h, hχ, QuotientAddGroup.mk_add, one_eq, sub_add_eq_sub_sub]

lemma S_surj (t : ℤ) : ∃ f : Fn H, Inv f ∧ S f = t := by
  classical
  refine ⟨ext0 (Pi.single 0 t), inv_ext0 _, ?_⟩
  rw [S_apply]
  simp [ext0]

lemma ker_norm {f : Fn H} (h : Inv f) : norm H f = 0 ↔ S f = 0 := by
  rw [norm_eq h]
  exact ⟨fun e => (mul_eq_zero.1 (congrFun (congrFun e 0) 0)).resolve_left
    (Nat.cast_ne_zero.2 Nat.card_pos.ne'), fun e => by rw [e, mul_zero]; rfl⟩

lemma up_zero : up H 0 = AddMonoidHom.id _ := rfl
lemma up_odd {j : ℕ} (h : j % 2 = 1) : up H j = coshift H := by
  rw [up, if_neg (by omega), if_pos (Nat.odd_iff.2 h)]
lemma up_even {j : ℕ} (h : j % 2 = 0) (h0 : j ≠ 0) : up H j = norm H := by
  rw [up, if_neg h0, if_neg (Nat.not_odd_iff.2 h)]
lemma down_odd {j : ℕ} (h : j % 2 = 1) : down H j = shift H := by
  rw [down, if_neg (by omega), if_pos (Nat.odd_iff.2 h)]
lemma down_even {j : ℕ} (h : j % 2 = 0) : down H j = norm H := by
  rw [down, if_neg (Nat.not_odd_iff.2 h), ite_self]

/-- Evaluation at the base point, modulo the order of `H`. -/
noncomputable def ev : Fn H →+ ZMod (Nat.card H) := AddMonoidHom.mk' (fun f => ((f 0 0 : ℤ) : ZMod _)) fun a b => by
  simp

lemma ev_cst (a : ℤ) : ev (cst a : Fn H) = a := rfl

/-- Constants modulo norms. -/
lemma cst_mod (Z B : AddSubgroup (Fn H)) (hZ : ∀ f, f ∈ Z ↔ ∃ a, f = cst a)
    (hB : ∀ f, f ∈ B ↔ ∃ g, Inv g ∧ norm H g = f) :
    Nonempty (Z ⧸ B.addSubgroupOf Z ≃+ ZMod (Nat.card H)) := by
  refine quotEquiv Z B ev ?_ ?_
  · intro t
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective t
    exact ⟨cst a, (hZ _).2 ⟨a, rfl⟩, rfl⟩
  · intro z hz
    obtain ⟨a, rfl⟩ := (hZ z).1 hz
    rw [ev_cst, ZMod.intCast_zmod_eq_zero_iff_dvd, hB]
    constructor
    · rintro ⟨b, rfl⟩
      obtain ⟨g, hg, hS⟩ := S_surj (H := H) b
      exact ⟨g, hg, by rw [norm_eq hg, hS]⟩
    · rintro ⟨g, hg, h⟩
      rw [norm_eq hg] at h
      exact ⟨S g, (congrFun (congrFun h 0) 0).symm⟩

lemma mem_cob {k i : ℕ} (h1 : 1 ≤ i) (h : i < 2 * k) (f : Fn H) :
    f ∈ coboundaries H k (i + 1) ↔ ∃ g, Inv g ∧ up H i g = f := by
  simp [coboundaries, h, mem_mid h1 h.le]

lemma mem_coc {k j : ℕ} (h1 : 1 ≤ j) (h : j < 2 * k) (f : Fn H) :
    f ∈ cocycles H k j ↔ Inv f ∧ up H j f = 0 := by
  simp [cocycles, h, mem_mid h1 h.le]

lemma mem_cyc {k i : ℕ} (h : i + 1 ≤ 2 * k) (f : Fn H) :
    f ∈ cycles H k (i + 1) ↔ Inv f ∧ down H i f = 0 := by
  simp [cycles, mem_mid (by omega) h]

lemma mem_bd {k j : ℕ} (h : j < 2 * k) (f : Fn H) :
    f ∈ boundaries H k j ↔ ∃ g, Inv g ∧ down H j g = f := by
  simp [boundaries, mem_mid (by omega) (h : j + 1 ≤ 2 * k)]

end W187308

theorem OMA.solution : type_of% @OMA.S_mo_187308.main := by
  intro n _ H k hk j
  simp only [Nat.odd_iff, Nat.even_iff]
  refine and_and_and_comm.1 ⟨?_, ?_⟩
  · rcases j with _ | i
    · refine ⟨bot_le, fun h => by omega, fun h => by omega, fun _ _ => W187308.quotTriv _ _ fun f hf => ?_⟩
      rw [cocycles, if_pos (by omega)] at hf
      exact (AddSubgroup.mem_inf.1 hf).2
    rcases lt_or_ge (2 * k) (i + 1) with hi | hi
    · refine ⟨?_, fun h => by omega, fun _ _ h => by omega, fun _ _ => W187308.quotTriv _ _ fun f hf => ?_⟩
      · rw [coboundaries, if_neg (by omega)]
        exact bot_le
      · rw [cocycles, if_neg (by omega), W187308.mem_high hi] at hf
        rw [hf]
        exact zero_mem _
    rcases hi.eq_or_lt with ht | hi
    · have hZ : ∀ f, f ∈ cocycles H k (i + 1) ↔ W187308.Inv f := fun f => by
        rw [cocycles, if_neg (by omega), W187308.mem_mid (by omega) (by omega)]
      have hB : ∀ f, f ∈ coboundaries H k (i + 1) ↔ W187308.Inv f ∧ W187308.S f = 0 := fun f => by
        rw [W187308.mem_cob (by omega) (by omega), W187308.up_odd (by omega), W187308.img_co]
      exact ⟨fun f hf => (hZ f).2 ((hB f).1 hf).1, fun _ => W187308.quotEquiv _ _ W187308.S
        (fun t => (W187308.S_surj (H := H) t).imp fun f h => ⟨(hZ f).2 h.1, h.2⟩)
        fun z hz => by rw [hB, and_iff_right ((hZ z).1 hz)], fun _ _ h => by omega, fun h => by omega⟩
    rcases Nat.mod_two_eq_zero_or_one i with he | ho
    · have hZ : ∀ f, f ∈ cocycles H k (i + 1) ↔ ∃ a, f = W187308.cst a := fun f => by
        rw [W187308.mem_coc (by omega) hi, W187308.up_odd (by omega), W187308.cst_co]
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · have hB : ∀ f, f ∈ coboundaries H k (0 + 1) ↔ ∃ a, f = W187308.cst a := fun f => by
          rw [coboundaries, if_pos (by omega), W187308.up_zero, AddSubgroup.map_id, W187308.mem_zero]
        exact ⟨fun f hf => (hZ f).2 ((hB f).1 hf), fun h => by omega, fun _ h => by omega,
          fun _ _ => W187308.quotTriv _ _ fun f hf => (hB f).2 ((hZ f).1 hf)⟩
      · have hB : ∀ f, f ∈ coboundaries H k (i + 1) ↔ ∃ g, W187308.Inv g ∧ norm H g = f :=
          fun f => by rw [W187308.mem_cob (by omega) (by omega), W187308.up_even (by omega) (by omega)]
        refine ⟨fun f hf => ?_, fun h => by omega, fun _ _ _ => W187308.cst_mod _ _ hZ hB,
          fun _ h => (h ⟨by omega, by omega, hi⟩).elim⟩
        obtain ⟨g, hg, rfl⟩ := (hB f).1 hf
        exact (hZ _).2 ⟨_, W187308.norm_eq hg⟩
    · have hZ : ∀ f, f ∈ cocycles H k (i + 1) ↔ W187308.Inv f ∧ W187308.S f = 0 := fun f => by
        rw [W187308.mem_coc (by omega) hi, W187308.up_even (by omega) (by omega),
          and_congr_right W187308.ker_norm]
      have hB : ∀ f, f ∈ coboundaries H k (i + 1) ↔ W187308.Inv f ∧ W187308.S f = 0 := fun f => by
        rw [W187308.mem_cob (by omega) (by omega), W187308.up_odd (by omega), W187308.img_co]
      exact ⟨fun f hf => (hZ f).2 ((hB f).1 hf), fun h => by omega, fun h => by omega,
        fun _ _ => W187308.quotTriv _ _ fun f hf => (hB f).2 ((hZ f).1 hf)⟩
  · have hcyc : ∀ j ≤ 2 * k, j % 2 = 0 → ∀ f, f ∈ cycles H k j ↔ ∃ a, f = W187308.cst a := by
      rintro (_ | i) hj he f
      · exact W187308.mem_zero f
      · rw [W187308.mem_cyc hj, W187308.down_odd (by omega), W187308.cst_sh]
    rcases lt_or_ge (2 * k) j with hj | hj
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      refine ⟨?_, fun h => by omega, fun _ h => by omega, fun _ _ => W187308.quotTriv _ _ fun f hf => ?_⟩
      · rintro f ⟨g, hg, rfl⟩
        rw [(W187308.mem_high (by omega) g).1 hg, map_zero]
        exact zero_mem _
      · rw [cycles, AddSubgroup.mem_inf, W187308.mem_high hj] at hf
        rw [hf.1]
        exact zero_mem _
    rcases hj.eq_or_lt with ht | hlt
    · have hZ := hcyc j hj (by omega)
      have hB : ∀ f, f ∈ boundaries H k j ↔ f = 0 := fun f => by
        rw [boundaries, AddSubgroup.mem_map]
        constructor
        · rintro ⟨g, hg, rfl⟩
          rw [(W187308.mem_high (by omega) g).1 hg, map_zero]
        · rintro rfl
          exact ⟨0, zero_mem _, map_zero _⟩
      refine ⟨fun f hf => by rw [(hB f).1 hf]; exact zero_mem _, fun _ => W187308.quotEquiv _ _
        (AddMonoidHom.mk' (fun f : Fn H => f 0 0) fun _ _ => rfl)
        (fun t => ⟨W187308.cst t, (hZ _).2 ⟨t, rfl⟩, rfl⟩) fun z hz => ?_, fun _ h => by omega,
        fun h => by omega⟩
      obtain ⟨a, rfl⟩ := (hZ z).1 hz
      rw [hB]
      exact ⟨fun h => funext fun _ => funext fun _ => h, fun h => congrFun (congrFun h 0) 0⟩
    rcases Nat.mod_two_eq_zero_or_one j with he | ho
    · have hZ := hcyc j hj he
      have hB : ∀ f, f ∈ boundaries H k j ↔ ∃ g, W187308.Inv g ∧ norm H g = f := fun f => by
        rw [W187308.mem_bd hlt, W187308.down_even he]
      refine ⟨fun f hf => ?_, fun h => by omega, fun _ _ => W187308.cst_mod _ _ hZ hB,
        fun _ h => (h ⟨he, hlt⟩).elim⟩
      obtain ⟨g, hg, rfl⟩ := (hB f).1 hf
      exact (hZ _).2 ⟨_, W187308.norm_eq hg⟩
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hZ : ∀ f, f ∈ cycles H k (i + 1) ↔ W187308.Inv f ∧ W187308.S f = 0 := fun f => by
        rw [W187308.mem_cyc hj, W187308.down_even (by omega), and_congr_right W187308.ker_norm]
      have hB : ∀ f, f ∈ boundaries H k (i + 1) ↔ W187308.Inv f ∧ W187308.S f = 0 := fun f => by
        rw [W187308.mem_bd hlt, W187308.down_odd ho, W187308.img_sh]
      exact ⟨fun f hf => (hZ f).2 ((hB f).1 hf), fun h => by omega, fun h => by omega,
        fun _ _ => W187308.quotTriv _ _ fun f hf => (hB f).2 ((hZ f).1 hf)⟩

end
