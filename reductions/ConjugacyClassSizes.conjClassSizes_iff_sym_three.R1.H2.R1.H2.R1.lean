import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1

/-!
Choose an abelian minimal normal subgroup when one exists. Its elements
are killed by a common prime, and its order is at least three.
For a quotient class of size b, divide the sizes of all classes above it by b.
This gives a partition of the kernel order into distinct divisors of |G| / b.
Equal-sized quotient classes must use disjoint partitions. For an abelian
kernel, the partition above the identity contains 1 and uses only divisors
of the quotient order. For any lift x, the part contributed by its class
is divisible by the orbit size under conjugation by the kernel. In particular,
if x fixes only the identity in the kernel, its class fills the whole fibre.
Two such lifts with equal quotient class sizes must be conjugate in G.

The orbit and fibre counts adapt the arguments in
reductions/ConjugacyClassSizes.conjClassSizes_iff_sym_three_solvable.R2.lean.
-/

namespace OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1_H2_R1

open ConjugacyClassSizes

variable {G : Type} [Group G]

private theorem orbit_product (x : G) :
    conjClassCard (ConjClasses.mk x) * Nat.card (Subgroup.centralizer ({x} : Set G)) =
      Nat.card G := by
  rw [conjClassCard, Subgroup.nat_card_centralizer_nat_card_stabilizer,
    ← ConjAct.orbit_eq_carrier_conjClasses,
    Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (ConjAct G) x),
    ← Subgroup.card_eq_card_quotient_mul_card_subgroup]
  exact Nat.card_congr ConjAct.toConjAct.symm.toEquiv

variable [Fintype G]

private theorem size_pos (c : ConjClasses G) : 0 < conjClassCard c := by
  obtain ⟨x, rfl⟩ := c.exists_rep
  let : Nonempty (ConjClasses.mk x).carrier := ⟨⟨x, ConjClasses.mem_carrier_mk⟩⟩
  exact Nat.card_pos

private theorem identity_size : conjClassCard (ConjClasses.mk (1 : G)) = 1 := by
  have h := orbit_product (1 : G)
  have ht : Subgroup.centralizer ({1} : Set G) = ⊤ := by
    rw [Subgroup.centralizer_eq_top_iff_subset]
    simp
  rw [ht, Subgroup.card_top] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := G)) (h.trans (one_mul _).symm)

private theorem relative_card {A B : Subgroup G} (h : A ≤ B) :
    A.relIndex B * Nat.card A = Nat.card B := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := G ⧸ B))
  change B.index * _ = B.index * _
  rw [← mul_assoc, mul_comm B.index, Subgroup.relIndex_mul_index h,
    Subgroup.index_mul_card, Subgroup.index_mul_card]

private theorem ratio (N : Subgroup G) [N.Normal] (x : G) :
    ∃ d : ℕ, conjClassCard (ConjClasses.mk x) =
        conjClassCard (ConjClasses.mk (QuotientGroup.mk' N x)) * d ∧
      Nat.card N ∣ d * Nat.card (Subgroup.centralizer ({x} : Set G) ⊓ N : Subgroup G) := by
  let f := QuotientGroup.mk' N
  let C := Subgroup.centralizer ({x} : Set G)
  let D := Subgroup.centralizer ({f x} : Set (G ⧸ N))
  have h : C ≤ D.comap f := by
    intro z hz
    change f z ∈ Subgroup.centralizer ({f x} : Set (G ⧸ N))
    exact Subgroup.mem_centralizer_singleton_iff.mpr (by
      simpa only [map_mul] using congrArg f (Subgroup.mem_centralizer_singleton_iff.mp hz))
  obtain ⟨d, hd⟩ := Subgroup.card_dvd_of_le h
  have he : Nat.card (D.comap f) = Nat.card N * Nat.card D :=
    QuotientGroup.card_preimage_mk N (D : Set (G ⧸ N))
  refine ⟨d, Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := C)) ?_, ?_⟩
  · calc
      _ = Nat.card G := orbit_product x
      _ = Nat.card (G ⧸ N) * Nat.card N := Subgroup.card_eq_card_quotient_mul_card_subgroup N
      _ = conjClassCard (ConjClasses.mk (f x)) * (Nat.card N * Nat.card D) := by
        rw [← orbit_product (f x)]
        ac_rfl
      _ = conjClassCard (ConjClasses.mk (f x)) * d * Nat.card C := by
        rw [← he, hd]
        ac_rfl
  · have hl : C ⊔ N ≤ D.comap f := by
      refine sup_le h ?_
      intro z hz
      change QuotientGroup.mk' N z ∈ D
      rw [show QuotientGroup.mk' N z = 1 from (QuotientGroup.eq_one_iff z).mpr hz]
      exact D.one_mem
    have hj := relative_card (le_sup_right : N ≤ C ⊔ N)
    rw [Subgroup.relIndex_sup_right] at hj
    have hi := relative_card (inf_le_left : C ⊓ N ≤ C)
    rw [Subgroup.inf_relIndex_left] at hi
    obtain ⟨k, hk⟩ := Subgroup.card_dvd_of_le hl
    refine ⟨k, ?_⟩
    have hpos : 0 < N.relIndex C := Nat.card_pos
    apply Nat.eq_of_mul_eq_mul_left hpos
    calc
      _ = N.relIndex C * Nat.card (C ⊓ N : Subgroup G) * d := by ac_rfl
      _ = Nat.card (D.comap f) := by rw [hi, hd]
      _ = N.relIndex C * Nat.card N * k := by rw [hk, hj]
      _ = _ := by ac_rfl

private theorem scale (N : Subgroup G) [N.Normal] (c : ConjClasses G) :
    conjClassCard (ConjClasses.map (QuotientGroup.mk' N) c) ∣ conjClassCard c := by
  obtain ⟨x, rfl⟩ := c.exists_rep
  obtain ⟨d, hd, _⟩ := ratio N x
  exact ⟨d, hd⟩

private theorem fibre_sum (N : Subgroup G) [N.Normal] (q : ConjClasses (G ⧸ N))
    (s : Finset (ConjClasses G))
    (hs : ∀ c, c ∈ s ↔ ConjClasses.map (QuotientGroup.mk' N) c = q) :
    ∑ c ∈ s, conjClassCard c = Nat.card N * conjClassCard q := by
  classical
  have he : ConjClasses.mk ⁻¹' (s : Set (ConjClasses G)) =
      QuotientGroup.mk ⁻¹' q.carrier := by
    ext x
    simp only [Set.mem_preimage, Finset.mem_coe, hs, ConjClasses.mem_carrier_iff_mk_eq]
    rfl
  calc
    _ = ∑ c ∈ s, Nat.card {x : G // ConjClasses.mk x = c} := by
      simp only [conjClassCard, ConjClasses.carrier_eq_preimage_mk]
      rfl
    _ = Nat.card (ConjClasses.mk ⁻¹' (s : Set (ConjClasses G))) :=
      (Finset.card_preimage_eq_sum_card_image_eq (fun _ _ => Set.toFinite _)).symm
    _ = _ := by rw [he]; exact QuotientGroup.card_preimage_mk N q.carrier

private theorem kernel_dvd (N : Subgroup G) [N.Normal]
    (ha : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x) (c : ConjClasses G)
    (hc : ConjClasses.map (QuotientGroup.mk' N) c = ConjClasses.mk 1) :
    conjClassCard c ∣ Nat.card (G ⧸ N) := by
  obtain ⟨x, rfl⟩ := c.exists_rep
  change ConjClasses.mk (QuotientGroup.mk' N x) = ConjClasses.mk 1 at hc
  have hx : x ∈ N := (QuotientGroup.eq_one_iff x).mp
    (isConj_one_right.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hc).symm)
  have hle : N ≤ Subgroup.centralizer ({x} : Set G) := by
    intro y hy
    exact Subgroup.mem_centralizer_singleton_iff.mpr (ha y hy x hx)
  obtain ⟨d, hd⟩ := Subgroup.card_dvd_of_le hle
  refine ⟨d, Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := N)) ?_⟩
  rw [← Subgroup.card_eq_card_quotient_mul_card_subgroup N, ← orbit_product x, hd]
  ac_rfl

private theorem elementary (N : Subgroup G) [hN : N.Normal] (hn : N ≠ ⊥)
    (ha : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M ≠ ⊥ → N ≤ M) :
    ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ Nat.card N = p ^ k ∧ ∀ x ∈ N, x ^ p = 1 := by
  have hbig := (Subgroup.one_lt_card_iff_ne_bot N).mpr hn
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hbig)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N) p hd
  let M : Subgroup G :=
    { carrier := {z | z ∈ N ∧ z ^ p = 1}
      one_mem' := ⟨N.one_mem, one_pow _⟩
      mul_mem' := by
        intro a b ha' hb'
        have hc : Commute a b := ha a ha'.1 b hb'.1
        exact ⟨N.mul_mem ha'.1 hb'.1, by rw [hc.mul_pow, ha'.2, hb'.2, one_mul]⟩
      inv_mem' := by
        intro a ha'
        exact ⟨N.inv_mem ha'.1, by rw [inv_pow, ha'.2, inv_one]⟩ }
  have hM : M.Normal := by
    constructor
    intro z hz g
    refine ⟨hN.conj_mem z hz.1 g, ?_⟩
    change (MulAut.conj g z) ^ p = 1
    rw [← map_pow, hz.2, map_one]
  have hne : M ≠ ⊥ := by
    have hx' : (x : G) ∈ M :=
      ⟨x.property, by rw [← hx, ← Subgroup.orderOf_coe, pow_orderOf_eq_one]⟩
    intro h
    have h1 : x = 1 := by
      apply Subtype.ext
      change (x : G) = 1
      simpa only [h, Subgroup.mem_bot] using hx'
    exact hp.ne_one (hx.symm.trans (by rw [h1, orderOf_one]))
  have he : ∀ z ∈ N, z ^ p = 1 := fun z hz =>
    (hmin M hM (fun _ h => h.1) hne hz).2
  have hg : IsPGroup p N := by
    intro z
    exact ⟨1, by rw [pow_one]; exact Subtype.ext (he z z.property)⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hg
  refine ⟨p, k, hp, ?_, hk, he⟩
  cases k with
  | zero => simp only [pow_zero] at hk; omega
  | succ => exact Nat.succ_pos _

private theorem card_bound (N : Subgroup G) [hN : N.Normal] (hn : N ≠ ⊥)
    (hc : Subgroup.center G = ⊥) : 3 ≤ Nat.card N := by
  have hbig := (Subgroup.one_lt_card_iff_ne_bot N).mpr hn
  by_contra! h
  have htwo : Nat.card N = 2 := by omega
  apply hn
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  by_cases hx1 : x = 1
  · exact hx1
  have hz : x ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    let y : N := ⟨g * x * g⁻¹, hN.conj_mem x hx g⟩
    let z : N := ⟨x, hx⟩
    have hz1 : z ≠ 1 := fun he => hx1 (congrArg Subtype.val he)
    have hy1 : y ≠ 1 := by
      intro he
      have hy : MulAut.conj g x = 1 := congrArg Subtype.val he
      exact hx1 ((MulAut.conj g).injective (hy.trans (map_one _).symm))
    obtain ⟨_, _, hw⟩ := (Nat.card_eq_two_iff' (1 : N)).mp htwo
    have hyz : y = z := (hw y hy1).trans (hw z hz1).symm
    exact mul_inv_eq_iff_eq_mul.mp (show g * x * g⁻¹ = x from congrArg Subtype.val hyz)
  simpa only [hc, Subgroup.mem_bot] using hz

/-- The case with no nontrivial abelian normal subgroup. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], HasDistinctConjClassSizes G →
    (∀ x : G, IsConj x x⁻¹) →
    (∀ N : Subgroup G, N.Normal → (∀ x ∈ N, ∀ y ∈ N, x * y = y * x) → N = ⊥) →
    Nonempty (G ≃* Equiv.Perm (Fin 3))

/-- Minimal elementary abelian kernels with compatible partitions for the whole quotient. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], HasDistinctConjClassSizes G →
    (∀ x : G, IsConj x x⁻¹) →
    ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ → N ≠ ⊤ →
    (∀ x ∈ N, ∀ y ∈ N, x * y = y * x) →
    (∀ M : Subgroup G, M.Normal → M ≤ N → M ≠ ⊥ → N ≤ M) →
    3 ≤ Nat.card N →
    (∃ p k : ℕ, p.Prime ∧ 0 < k ∧ Nat.card N = p ^ k ∧ ∀ x ∈ N, x ^ p = 1) →
    (∀ x y : G,
      (Subgroup.centralizer ({x} : Set G) ⊓ N : Subgroup G) = ⊥ →
      (Subgroup.centralizer ({y} : Set G) ⊓ N : Subgroup G) = ⊥ →
      conjClassCard (ConjClasses.mk (QuotientGroup.mk' N x)) =
        conjClassCard (ConjClasses.mk (QuotientGroup.mk' N y)) → IsConj x y) →
    (∃ T : ConjClasses (G ⧸ N) → Finset ℕ,
      (∀ q, ∑ d ∈ T q, d = Nat.card N) ∧
      (∀ q, ∀ d ∈ T q, conjClassCard q * d ∣ Nat.card G) ∧
      1 ∈ T (ConjClasses.mk 1) ∧
      (∀ d ∈ T (ConjClasses.mk 1), d ∣ Nat.card (G ⧸ N)) ∧
      (∀ q r, ∀ d ∈ T q, ∀ e ∈ T r,
        conjClassCard q * d = conjClassCard r * e → q = r)) →
    Nonempty (G ≃* Equiv.Perm (Fin 3))

theorem main : H1 → H2 → OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1.H2 := by
  classical
  intro h₁ h₂ G _ _ _ h _ hcenter _ _ _ hnc hr
  by_cases h₀ : ∀ N : Subgroup G, N.Normal →
      (∀ x ∈ N, ∀ y ∈ N, x * y = y * x) → N = ⊥
  · exact h₁ G h hr h₀
  obtain ⟨B, hB, hb, hbne⟩ : ∃ N : Subgroup G, N.Normal ∧
      (∀ x ∈ N, ∀ y ∈ N, x * y = y * x) ∧ N ≠ ⊥ := by
    by_contra hnone
    exact h₀ fun N hN ha => Classical.byContradiction fun hn => hnone ⟨N, hN, ha, hn⟩
  let := Fintype.ofFinite (Subgroup G)
  let S₀ : Finset (Subgroup G) := Finset.univ.filter (fun M : Subgroup G => M.Normal ∧ M ≤ B ∧ M ≠ ⊥)
  have hmem (M : Subgroup G) : M ∈ S₀ ↔ M.Normal ∧ M ≤ B ∧ M ≠ ⊥ := by simp [S₀]
  obtain ⟨N, hNs, hleast⟩ := S₀.exists_min_image (fun M => Nat.card M)
    ⟨B, (hmem B).mpr ⟨hB, le_rfl, hbne⟩⟩
  obtain ⟨hN, hle, hn⟩ := (hmem N).mp hNs
  have ha : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x :=
    fun x hx y hy => hb x (hle hx) y (hle hy)
  have hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M ≠ ⊥ → N ≤ M := by
    intro M hM hl hm
    have hcard := hleast M ((hmem M).mpr ⟨hM, hl.trans hle, hm⟩)
    exact (Subgroup.eq_of_le_of_card_ge hl hcard).ge
  have ht : N ≠ ⊤ := by
    intro he
    obtain ⟨x, y, hxy⟩ := hnc
    exact hxy (ha x (by simp [he]) y (by simp [he]))
  let f : ConjClasses G → ConjClasses (G ⧸ N) := ConjClasses.map (QuotientGroup.mk' N)
  let S := fun q => Finset.univ.filter (fun c : ConjClasses G => f c = q)
  have mem (q) (c) : c ∈ S q ↔ f c = q := by simp [S]
  let t := fun c : ConjClasses G => conjClassCard c / conjClassCard (f c)
  have mul (q) (c) (hc : c ∈ S q) : conjClassCard q * t c = conjClassCard c := by
    rw [← (mem q c).mp hc, Nat.mul_comm]
    exact Nat.div_mul_cancel (scale N c)
  have full (x : G) (hx : (Subgroup.centralizer ({x} : Set G) ⊓ N : Subgroup G) = ⊥) :
      conjClassCard (ConjClasses.mk x) =
        conjClassCard (ConjClasses.mk (QuotientGroup.mk' N x)) * Nat.card N := by
    obtain ⟨d, hd, hdv⟩ := ratio N x
    rw [hx, Subgroup.card_bot, mul_one] at hdv
    let q := f (ConjClasses.mk x)
    have hm : ConjClasses.mk x ∈ S q := (mem _ _).mpr rfl
    have hle := Finset.single_le_sum (s := S q) (f := conjClassCard)
      (fun _ _ => Nat.zero_le _) hm
    rw [fibre_sum N q (S q) (mem q), hd, mul_comm (Nat.card N)] at hle
    change conjClassCard q * d ≤ conjClassCard q * Nat.card N at hle
    have hp : 0 < d := Nat.pos_of_ne_zero fun he => by
      have hz := size_pos (ConjClasses.mk x)
      rw [hd, he, mul_zero] at hz
      exact Nat.lt_irrefl _ hz
    have he := le_antisymm (Nat.le_of_mul_le_mul_left hle (size_pos q))
      (Nat.le_of_dvd hp hdv)
    exact he ▸ hd
  apply h₂ G h hr N hn ht ha hmin (card_bound N hn hcenter) (elementary N hn ha hmin)
  · intro x y hx hy he
    have heq := h (show conjClassCard (ConjClasses.mk x) = conjClassCard (ConjClasses.mk y) by
      rw [full x hx, full y hy, he])
    exact ConjClasses.mk_eq_mk_iff_isConj.mp heq
  refine ⟨fun q => (S q).image t, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    have hinj : Set.InjOn t (S q) := by
      intro c hc d hd he
      apply h
      rw [← mul q c hc, ← mul q d hd, he]
    rw [Finset.sum_image hinj]
    apply Nat.eq_of_mul_eq_mul_left (size_pos q)
    rw [Finset.mul_sum, mul_comm (conjClassCard q) (Nat.card N)]
    exact (Finset.sum_congr rfl (mul q)).trans (fibre_sum N q (S q) (mem q))
  · intro q d hd
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
    rw [mul q c hc]
    obtain ⟨x, rfl⟩ := c.exists_rep
    exact ⟨_, (orbit_product x).symm⟩
  · let c := ConjClasses.mk (1 : G)
    have hc : f c = ConjClasses.mk 1 := by
      change ConjClasses.mk (QuotientGroup.mk' N 1) = _
      rw [map_one]
    refine Finset.mem_image.mpr ⟨c, (mem _ _).mpr hc, ?_⟩
    change conjClassCard (ConjClasses.mk (1 : G)) / conjClassCard (f c) = 1
    simp only [hc, identity_size, Nat.div_one]
  · intro d hd
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
    exact dvd_trans (show t c ∣ conjClassCard c by
      exact ⟨_, (mul _ c hc).symm.trans (Nat.mul_comm _ _)⟩)
      (kernel_dvd N ha c ((mem _ c).mp hc))
  · intro q r d hd e he eq
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he
    rw [mul q c hc, mul r b hb] at eq
    exact ((mem q c).mp hc).symm.trans ((congrArg f (h eq)).trans ((mem r b).mp hb))

end OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_R1_H2_R1_H2_R1
