import OMAStatements.S_oeis_a337015

namespace SparseProof
open MulAction OMA.S_oeis_a337015
abbrev Pm (α : Type) := Equiv.Perm α

section
variable {G α : Type} [Group G] [MulAction G α]

def span (c : G) (L : List G) : Subgroup G :=
  Subgroup.closure (insert c {g | g ∈ L})

lemma span_cons_le (c a : G) (L : List G) : span c L ≤ span c (a :: L) := by
  apply Subgroup.closure_mono
  intro g hg
  rcases hg with h | h
  · exact Or.inl h
  · exact Or.inr (List.mem_cons_of_mem _ h)

structure Pack (H K : Subgroup G) (x : α) (c : G) where
  gens : List G
  pts : Finset α
  leH : span c gens ≤ H
  size : 2 ^ gens.length ≤ pts.card
  reach : ∀ y ∈ pts, ∃ g ∈ K, g ∈ span c gens ∧ g • x = y

lemma extend [Fintype α] (H K : Subgroup G) (x : α) (c : G) (hk : K ≤ H)
    (P : Pack H K x c) (hstab : ∀ g ∈ K, g • x = x → g ∈ span c P.gens) :
    ∃ Q : Pack H K x c, K ≤ span c Q.gens := by
  classical
  by_cases h : K ≤ span c P.gens
  · exact ⟨P, h⟩
  obtain ⟨a, ha, ha'⟩ := Set.not_subset.mp h
  let D := span c (a :: P.gens)
  have hinc : span c P.gens ≤ D := span_cons_le ..
  have had : a ∈ D := Subgroup.subset_closure (Or.inr (List.mem_cons_self ..))
  have hdh : D ≤ H := by
    apply (Subgroup.closure_le H).mpr
    intro g hg
    rcases hg with rfl | hg
    · exact P.leH (Subgroup.subset_closure (Or.inl rfl))
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hk ha
    · exact P.leH (Subgroup.subset_closure (Or.inr hg))
  let t := P.pts.map (MulAction.toPerm a : Equiv.Perm α).toEmbedding
  have hd : Disjoint P.pts t := by
    apply Finset.disjoint_left.mpr
    intro y hy hyt
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hyt
    obtain ⟨u, hu, hu', eu⟩ := P.reach z hz
    obtain ⟨v, hv, hv', ev⟩ := P.reach _ hy
    have hfix : (v⁻¹ * a * u) • x = x := by
      rw [mul_smul, mul_smul, eu, ← show v • x = a • z from ev, inv_smul_smul]
    have hm := hstab _ (K.mul_mem (K.mul_mem (K.inv_mem hv) ha) hu) hfix
    apply ha'
    simpa [mul_assoc] using (span c P.gens).mul_mem hv' ((span c P.gens).mul_mem hm ((span c P.gens).inv_mem hu'))
  let Q : Pack H K x c := {
    gens := a :: P.gens
    pts := P.pts ∪ t
    leH := hdh
    size := by rw [Finset.card_union_of_disjoint hd]; simp [t, pow_succ]; have := P.size; omega
    reach := by
      intro y hy
      rcases Finset.mem_union.mp hy with hy | hy
      · obtain ⟨u, hu, hu', rfl⟩ := P.reach _ hy
        exact ⟨u, hu, hinc hu', rfl⟩
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
        obtain ⟨u, hu, hu', rfl⟩ := P.reach _ hz
        exact ⟨a * u, K.mul_mem ha hu, D.mul_mem had (hinc hu'), mul_smul ..⟩ }
  exact extend H K x c hk Q (fun g hg he => hinc (hstab g hg he))
termination_by Fintype.card α - P.gens.length
decreasing_by
  have hs := Q.size.trans (Finset.card_le_univ Q.pts)
  have hpow : Q.gens.length < 2 ^ Q.gens.length := Nat.lt_two_pow_self
  change (a :: P.gens).length < 2 ^ (a :: P.gens).length at hpow
  change 2 ^ (a :: P.gens).length ≤ Fintype.card α at hs
  simp only [List.length_cons] at *
  omega

def chain (H : Subgroup G) (x : ℕ → α) (i : ℕ) : Subgroup G where
  carrier := {g | g ∈ H ∧ ∀ j < i, g • (x j) = x j}
  one_mem' := ⟨H.one_mem, by simp⟩
  mul_mem' := by rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩; exact ⟨H.mul_mem ha hb, fun j hj => by simp [mul_smul, ea j hj, eb j hj]⟩
  inv_mem' := by rintro a ⟨ha, ea⟩; exact ⟨H.inv_mem ha, fun j hj => by rw [← ea j hj, inv_smul_smul, ea j hj]⟩

lemma build [Fintype α] (H : Subgroup G) (c : G) (hc : c ∈ H) (x : ℕ → α) (hx : ∀ i, c • x i = x (i+1))
    (N : ℕ) (hn : ∀ g ∈ H, (∀ i < N, g • x i = x i) → g = 1) :
    ∃ L, 2 ^ L.length ≤ Fintype.card α ∧ span c L = H := by
  classical
  let K := chain H x
  let Good := fun i => ∃ P : Pack H (K i) (x i) c, K i ≤ span c P.gens
  have base : Good N := by
    let P : Pack H (K N) (x N) c := {
      gens := []
      pts := {x N}
      leH := by apply (Subgroup.closure_le H).mpr; simpa using hc
      size := by simp
      reach := by intro y hy; simp only [Finset.mem_singleton] at hy; exact ⟨1, (K N).one_mem, Subgroup.one_mem _, by simpa using hy.symm⟩ }
    refine ⟨P, fun g hg => ?_⟩
    rw [hn g hg.1 hg.2]; exact Subgroup.one_mem _
  have back : ∀ i, Good (i+1) → Good i := by
    rintro i ⟨P, hp⟩
    let S := span c P.gens
    have hcS : c ∈ S := Subgroup.subset_closure (Or.inl rfl)
    let Q : Pack H (K i) (x i) c := {
      gens := P.gens
      pts := P.pts.map (MulAction.toPerm c⁻¹ : Equiv.Perm α).toEmbedding
      leH := P.leH
      size := by simpa using P.size
      reach := by
        intro y hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
        obtain ⟨a, ha, haS, ea⟩ := P.reach z hz
        refine ⟨c⁻¹ * a * c, ⟨H.mul_mem (H.mul_mem (H.inv_mem hc) ha.1) hc, ?_⟩, S.mul_mem (S.mul_mem (S.inv_mem hcS) haS) hcS, ?_⟩
        · intro j hj
          rw [mul_smul, mul_smul, hx, ha.2 _ (by omega), ← hx, inv_smul_smul]
        · change (c⁻¹ * a * c) • x i = c⁻¹ • z
          rw [mul_smul, mul_smul, hx, ea] }
    refine extend H (K i) (x i) c (fun g hg => hg.1) Q ?_
    intro g hg eg
    apply hp
    refine ⟨hg.1, fun j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj | rfl
    · exact hg.2 _ hj
    · exact eg
  have drop : ∀ i, Good i → Good 0 := by intro i; induction i with | zero => exact id | succ i ih => exact fun h => ih (back i h)
  obtain ⟨P, hp⟩ := drop N base
  exact ⟨P.gens, P.size.trans (Finset.card_le_univ _), le_antisymm P.leH (fun g hg => hp ⟨hg, by simp⟩)⟩

end

lemma sylow_trans {G α : Type} [Group G] [MulAction G α] [IsPretransitive G α] [Finite G] [Finite α]
    {p : ℕ} [hp : Fact p.Prime] (P : Sylow p G) {k : ℕ} (hn : Nat.card α = p ^ k) :
    IsPretransitive P.toSubgroup α := by
  classical
  constructor
  intro x y
  let S := stabilizer G x
  have hs : S.index = Nat.card α := by
    have e := Nat.card_congr (orbitEquivQuotientStabilizer G x)
    rw [(isPretransitive_iff_orbit_eq_univ x).mp inferInstance, Nat.card_congr (Equiv.Set.univ _)] at e
    exact e.symm
  have hidx : S.index ∣ S.relIndex P.toSubgroup * P.toSubgroup.index := by
    rw [← Subgroup.inf_relIndex_right, Subgroup.relIndex_mul_index (inf_le_right : S ⊓ P.toSubgroup ≤ P.toSubgroup)]
    exact Subgroup.index_dvd_of_le (inf_le_left : S ⊓ P.toSubgroup ≤ S)
  have hcp : (p ^ k).Coprime P.toSubgroup.index := (hp.out.coprime_iff_not_dvd.mpr P.not_dvd_index).pow_left _
  rw [hs, hn] at hidx
  have hrel := hcp.dvd_of_dvd_mul_right hidx
  let O := orbit P.toSubgroup x
  have e := Nat.card_congr (orbitEquivQuotientStabilizer P.toSubgroup x)
  change Nat.card O = S.relIndex P.toSubgroup at e
  have : Nonempty O := ⟨⟨x, mem_orbit_self x⟩⟩
  have hle : Nat.card α ≤ Nat.card O := by
    rw [hn, e]
    exact Nat.le_of_dvd (e ▸ Nat.card_pos) hrel
  let := Fintype.ofFinite α
  let := Fintype.ofFinite O
  have hu : O = Set.univ := Set.eq_of_subset_of_card_le (Set.subset_univ _) (by simpa [← Nat.card_eq_fintype_card, Nat.card_univ] using hle)
  have hy : y ∈ O := hu ▸ Set.mem_univ y
  exact hy

lemma free_cycle {p : ℕ} (hp : p.Prime) (H : Subgroup (Pm (Fin (p ^ 2))))
    [IsPretransitive H (Fin (p ^ 2))] : ∃ c ∈ H, orderOf c = p ∧ ∀ x, c x ≠ x := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p H := default
  have := sylow_trans P (by simp : Nat.card (Fin (p ^ 2)) = p ^ 2)
  have : Nontrivial (Fin (p ^ 2)) := Fin.nontrivial_iff_two_le.mpr (by nlinarith [hp.two_le])
  have : Nontrivial P.toSubgroup := by
    obtain ⟨x, y, hne⟩ := exists_pair_ne (Fin (p ^ 2))
    obtain ⟨g, hg⟩ := exists_smul_eq P.toSubgroup x y
    exact ⟨⟨g, 1, fun e => hne (by simpa [e] using hg)⟩⟩
  have hP : IsPGroup p P.toSubgroup := P.isPGroup'
  have := hP.center_nontrivial
  have hpg : IsPGroup p (Subgroup.center P.toSubgroup) := hP.to_subgroup _
  obtain ⟨k, hk⟩ := hpg.exists_card_eq
  have hdvd : p ∣ Nat.card (Subgroup.center P.toSubgroup) := by
    cases k with
    | zero =>
      have h := Finite.one_lt_card (α := Subgroup.center P.toSubgroup)
      rw [hk, pow_zero] at h
      exact (lt_irrefl _ h).elim
    | succ k => rw [hk, pow_succ]; exact dvd_mul_left _ _
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' p hdvd
  let c : Pm (Fin (p ^ 2)) := a.val.val.val
  have eo : orderOf c = p := by
    change orderOf (H.subtype (P.toSubgroup.subtype ((Subgroup.center P.toSubgroup).subtype a))) = p
    rw [orderOf_injective _ H.subtype_injective, orderOf_injective _ P.toSubgroup.subtype_injective,
      orderOf_injective _ (Subgroup.center P.toSubgroup).subtype_injective, ha]
  refine ⟨c, a.val.val.property, eo, fun x hx => ?_⟩
  have hone : c = 1 := by
    apply Equiv.ext
    intro y
    obtain ⟨b, hb⟩ := exists_smul_eq P.toSubgroup x y
    change b.val.val x = y at hb
    have e := Subgroup.mem_center_iff.mp a.property b
    have ee : b.val.val * c = c * b.val.val := congrArg (fun g : P.toSubgroup => g.val.val) e
    change c y = y
    rw [← hb, ← Equiv.Perm.mul_apply, ← ee, Equiv.Perm.mul_apply, hx]
  simp [hone] at eo
  exact hp.ne_one eo.symm

lemma cycle_tuple {p : ℕ} (hp : p.Prime) (c : Pm (Fin (p ^ 2))) (hc : orderOf c = p)
    (hf : ∀ y, c y ≠ y) : ∃ r : Fin p → Fin (p ^ 2), ∀ y, ∃ i < p, ∃ j, (c ^ i) (r j) = y := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hu : c.support = Finset.univ := Finset.eq_univ_of_forall fun y => Equiv.Perm.mem_support.mpr (hf y)
  have ht := Equiv.Perm.cycleType_of_pow_prime_eq_one (hc ▸ pow_orderOf_eq_one c)
  have hsum := c.sum_cycleType
  rw [hu, Finset.card_univ, Fintype.card_fin, ht, Multiset.sum_replicate, nsmul_eq_mul] at hsum
  have hcard : c.cycleType.card = p := Nat.eq_of_mul_eq_mul_right hp.pos (hsum.trans (pow_two p))
  let I := {d // d ∈ c.cycleFactorsFinset}
  have hI : Fintype.card I = p := by simpa [I, Equiv.Perm.cycleType_def] using hcard
  let e := (Fintype.equivFinOfCardEq hI).symm
  have hrep (j : Fin p) : ∃ y, c.cycleOf y = (e j).val := by
    obtain ⟨y, hy⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp (e j).property).1.nonempty_support
    exact ⟨y, (Equiv.Perm.cycle_is_cycleOf hy (e j).property).symm⟩
  choose r hr using hrep
  refine ⟨r, fun y => ?_⟩
  let d : I := ⟨c.cycleOf y, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr (hf y))⟩
  let j := e.symm d
  have he : c.cycleOf (r j) = c.cycleOf y := (hr j).trans (congrArg Subtype.val (e.apply_symm_apply d))
  have hs := (Equiv.Perm.sameCycle_iff_cycleOf_eq_of_mem_support (Equiv.Perm.mem_support.mpr (hf (r j))) (Equiv.Perm.mem_support.mpr (hf y))).mpr he
  obtain ⟨i, hi, ei⟩ := hs.exists_pow_eq'
  exact ⟨i, hc ▸ hi, j, ei⟩

lemma make_code {G : Type} [Group G] (c : G) (L : List G) {b : ℕ} (hlen : L.length ≤ b) :
    ∃ f : Fin (b + 1) → G, Subgroup.closure (Set.range f) = span c L := by
  classical
  let M := c :: L
  have hlen' : M.length ≤ b + 1 := Nat.succ_le_succ hlen
  let f (i : Fin (b + 1)) := if hi : i.val < M.length then M[i.val] else c
  refine ⟨f, ?_⟩
  have hr : Set.range f = {g | g ∈ M} := by
    ext g
    constructor
    · rintro ⟨i, rfl⟩; change (if hi : i.val < M.length then M[i.val] else c) ∈ M; split
      · exact List.getElem_mem ..
      · exact List.mem_cons_self ..
    · intro hg
      obtain ⟨i, hi, ei⟩ := List.mem_iff_getElem.mp hg
      exact ⟨⟨i, hi.trans_le hlen'⟩, by simpa [f, hi] using ei⟩
  rw [hr]; unfold span; congr 1; ext g; simp [M, Set.mem_insert_iff, List.mem_cons]

lemma a_upper {p b : ℕ} (hp : p.Prime) (hb : p ^ 2 ≤ 2 ^ b) :
    a (p ^ 2) ≤ 2 ^ (b * p ^ 2 * (b * p + 1)) := by
  classical
  let n := p ^ 2
  let T := {H : Subgroup (Pm (Fin n)) // IsPretransitive H (Fin n)}
  have hgen (H : T) : ∃ f : Fin (b * p + 1) → Pm (Fin n), Subgroup.closure (Set.range f) = H.val := by
    have : IsPretransitive H.val (Fin n) := H.property
    obtain ⟨c, hc, horder, hfree⟩ := free_cycle hp H.val
    obtain ⟨r, hr⟩ := cycle_tuple hp c horder hfree
    let x (i : ℕ) (j : Fin p) := (c ^ i) (r j)
    have hx (i : ℕ) : c • x i = x (i+1) := by
      funext j
      exact (congrArg (fun d : Pm (Fin n) => d (r j)) (pow_succ' c i)).symm
    have hfix (g : Pm (Fin n)) (_ : g ∈ H.val) (h : ∀ i < p, g • x i = x i) : g = 1 := by
      apply Equiv.ext
      intro y
      obtain ⟨i, hi, j, rfl⟩ := hr y
      exact congrFun (h i hi) j
    obtain ⟨L, hL, hspan⟩ := build H.val c hc x hx p hfix
    have hpower : 2 ^ L.length ≤ 2 ^ (b * p) := calc
      _ ≤ n ^ p := by simpa using hL
      _ ≤ (2 ^ b) ^ p := Nat.pow_le_pow_left hb _
      _ = _ := (pow_mul ..).symm
    have hlen : L.length ≤ b * p := (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp hpower
    rw [← hspan]
    exact make_code c L hlen
  choose enc he using hgen
  have inj : Function.Injective enc := by
    intro A B e; apply Subtype.ext; rw [← he A, e, he B]
  have h := Fintype.card_le_of_injective enc inj
  have hh := Fintype.card_le_of_injective (fun g : Pm (Fin n) => (g : Fin n → Fin n)) (fun a b e => Equiv.ext (congrFun e))
  have hh' : Fintype.card (Pm (Fin n)) ≤ n ^ n := by simpa using hh
  change Nat.card T ≤ _
  rw [Nat.card_eq_fintype_card]
  calc
    _ ≤ _ := h
    _ = (Fintype.card (Pm (Fin n))) ^ (b * p + 1) := by simp
    _ ≤ (n ^ n) ^ (b * p + 1) := Nat.pow_le_pow_left hh' _
    _ ≤ ((2 ^ b) ^ n) ^ (b * p + 1) := Nat.pow_le_pow_left (Nat.pow_le_pow_left hb _) _
    _ = _ := by simp only [← pow_mul, mul_assoc, n]

noncomputable def graphPerm {m : ℕ} (A : Fin m → Fin m → ZMod 2) :
    Multiplicative (Fin m → ZMod 2) →* Pm ((Fin m ⊕ Fin m) × ZMod 2) := by
  let F : (Fin m → ZMod 2) → (Fin m ⊕ Fin m) → ZMod 2 := fun v => Sum.elim v (fun j => ∑ i, A j i * v i)
  have hF (u v : Fin m → ZMod 2) (i) : F (u + v) i = F u i + F v i := by
    cases i <;> simp [F, mul_add, Finset.sum_add_distrib]
  exact {
    toFun := fun v => {
      toFun := fun x => (x.1, F v.toAdd x.1 + x.2)
      invFun := fun x => (x.1, x.2 - F v.toAdd x.1)
      left_inv := by intro x; simp [add_sub_cancel_left]
      right_inv := by intro x; simp [add_sub_cancel] }
    map_one' := by ext ⟨x, t⟩ <;> cases x <;> simp [F]
    map_mul' := by intro u v; ext x <;> simp [Equiv.Perm.mul_apply, hF, add_assoc] }

lemma graph_inj (m : ℕ) : Function.Injective (fun A : Fin m → Fin m → ZMod 2 => (graphPerm A).range) := by
  classical
  intro A B h
  change (graphPerm A).range = (graphPerm B).range at h
  funext j i
  let u : Fin m → ZMod 2 := fun k => if k = i then 1 else 0
  have hm : graphPerm A (Multiplicative.ofAdd u) ∈ (graphPerm B).range := by rw [← h]; exact ⟨_, rfl⟩
  obtain ⟨v, hv⟩ := hm
  have hu : v.toAdd = u := by
    funext k
    have e := congrArg (fun f : Pm ((Fin m ⊕ Fin m) × ZMod 2) => (f (Sum.inl k, 0)).2) hv
    change v.toAdd k + 0 = u k + 0 at e
    simpa only [add_zero] using e
  have eg := congrArg (fun f : Pm ((Fin m ⊕ Fin m) × ZMod 2) => (f (Sum.inr j, 0)).2) hv
  change (∑ k, B j k * v.toAdd k) + 0 = (∑ k, A j k * u k) + 0 at eg
  simpa [hu, u, mul_ite, Finset.sum_ite_eq'] using eg.symm

lemma all_lower {m n : ℕ} (hm : 4 * m ≤ n) : 2 ^ (m * m) ≤ A005432 n := by
  classical
  let X := (Fin m ⊕ Fin m) × ZMod 2
  have hc : Fintype.card X ≤ Fintype.card (Fin n) := by
    simp [X]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  let F := Equiv.Perm.extendDomainHom (Equiv.ofInjective f f.injective)
  have hF := Equiv.Perm.extendDomainHom_injective (Equiv.ofInjective f f.injective)
  have hinj : Function.Injective (fun A : Fin m → Fin m → ZMod 2 => (graphPerm A).range.map F) :=
    (Subgroup.map_injective hF).comp (graph_inj m)
  have h := Fintype.card_le_of_injective _ hinj
  simpa [A005432, Nat.card_eq_fintype_card, pow_mul] using h

lemma a_pos (n : ℕ) : 0 < a n := by
  classical
  change 0 < Nat.card {H : Subgroup (Pm (Fin n)) // IsPretransitive H (Fin n)}
  have : Nonempty {H : Subgroup (Pm (Fin n)) // IsPretransitive H (Fin n)} :=
    ⟨⟨⊤, ⟨fun x y => ⟨⟨Equiv.swap x y, trivial⟩, Equiv.swap_apply_left x y⟩⟩⟩⟩
  exact Nat.card_pos

lemma log_ratio_lower {n f t e s : ℕ} (ht : 0 < t) (htb : t ≤ 2 ^ e)
    (hfb : 2 ^ s ≤ f) (h : e + n ≤ s) : ((n : ℝ) - 1) / 2 ≤ Real.log ((f : ℝ) / (t : ℝ)) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have ht'' : (t : ℝ) ≤ 2 ^ e := by exact_mod_cast htb
  have hf' : (2 : ℝ) ^ s ≤ f := by exact_mod_cast hfb
  have hd : (2 : ℝ) ^ n ≤ f / (t : ℝ) := by
    apply (le_div_iff₀ ht').mpr
    calc
      _ ≤ (2 : ℝ) ^ n * 2 ^ e := mul_le_mul_of_nonneg_left ht'' (by positivity)
      _ = (2 : ℝ) ^ (e + n) := by rw [pow_add, mul_comm]
      _ ≤ (2 : ℝ) ^ s := pow_le_pow_right₀ (by norm_num) h
      _ ≤ _ := hf'
  have hl := Real.log_le_log (by positivity) hd
  rw [Real.log_pow] at hl
  have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  linarith

lemma large_ratio {p b m : ℕ} (hp : p.Prime) (hb : p ^ 2 ≤ 2 ^ b) (hm : 4 * m ≤ p ^ 2)
    (he : b * p ^ 2 * (b * p + 1) + p ^ 2 ≤ m * m) :
    (((p ^ 2 : ℕ) : ℝ) - 1) / 2 ≤ Real.log ((A005432 (p ^ 2) : ℝ) / (a (p ^ 2) : ℝ)) :=
  log_ratio_lower (a_pos _) (a_upper hp hb) (all_lower hm) he

set_option maxRecDepth 10000 in
lemma prime_wit : Nat.Prime 65537 := by norm_num

end SparseProof

open SparseProof OMA.S_oeis_a337015

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a337015.main) := by
  intro h
  have hnp : ¬ Nat.Prime ((65537 : ℕ) ^ 2) := by
    intro hq
    have hd := hq.eq_one_or_self_of_dvd 65537 (by rw [pow_two]; exact dvd_mul_right _ _)
    norm_num at hd
  have hl := large_ratio (b := 34) (m := (65537 ^ 2) / 4) prime_wit (by norm_num) (by norm_num) (by norm_num)
  exact (not_lt_of_ge hl) (h.2 _ (by norm_num) hnp)
