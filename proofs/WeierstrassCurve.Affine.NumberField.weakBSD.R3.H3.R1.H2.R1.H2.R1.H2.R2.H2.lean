import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1_H2_R1_H2_R2

namespace OMA_weakBSD_H2_aux

open scoped Classical

private def torsion {A : Type*} [AddCommGroup A] (m : ℕ) : AddSubgroup A where
  carrier := {x : A | m • x = 0}
  zero_mem' := nsmul_zero m
  add_mem' := fun {x y} hx hy => by
    change m • (x + y) = 0
    rw [nsmul_add, hx, hy, add_zero]
  neg_mem' := fun {x} hx => by
    change m • (-x) = 0
    rw [smul_neg, hx, neg_zero]

private lemma card_pow_prime_of_nsmul_eq_zero {H : Type*} [AddCommGroup H] [Finite H]
    {q : ℕ} (hq : q.Prime) (hqH : ∀ x : H, q • x = 0) :
    ∃ d : ℕ, Nat.card H = q ^ d := by
  have : Fact q.Prime := ⟨hq⟩
  let : Module (ZMod q) H :=
    { smul := fun a x => a.val • x
      one_smul := fun x => by
        change (1 : ZMod q).val • x = x
        rw [ZMod.val_one q, one_nsmul]
      mul_smul := fun a b x => by
        change (a * b).val • x = a.val • (b.val • x)
        rw [← mul_nsmul', ZMod.val_mul]
        have hdiv := Nat.div_add_mod (a.val * b.val) q
        conv_rhs => rw [← hdiv, add_nsmul, mul_nsmul, hqH, nsmul_zero, zero_add]
      smul_zero := fun a => nsmul_zero a.val
      smul_add := fun a x y => nsmul_add x y a.val
      add_smul := fun a b x => by
        change (a + b).val • x = a.val • x + b.val • x
        rw [← add_nsmul, ZMod.val_add]
        have hdiv := Nat.div_add_mod (a.val + b.val) q
        conv_rhs => rw [← hdiv, add_nsmul, mul_nsmul, hqH, nsmul_zero, zero_add]
      zero_smul := fun x => by
        change (0 : ZMod q).val • x = 0
        simp }
  let : Fintype H := Fintype.ofFinite H
  let b := Module.finBasis (ZMod q) H
  refine ⟨Module.finrank (ZMod q) H, ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_congr b.equivFun.toEquiv,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]

private lemma equiv_range_prod_ker {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) : Nonempty (G ≃ f.range × f.ker) := by
  have hsec : ∀ r : f.range, ∃ g : G, f g = r.1 := fun r => r.2
  choose sec hsec using hsec
  refine ⟨{
    toFun := fun g =>
      (⟨f g, ⟨g, rfl⟩⟩, ⟨g - sec ⟨f g, ⟨g, rfl⟩⟩, by
        change f (g - sec ⟨f g, ⟨g, rfl⟩⟩) = 0
        rw [map_sub, hsec, sub_self]⟩)
    invFun := fun p => sec p.1 + p.2.1
    left_inv := fun g => by
      dsimp only
      abel
    right_inv := fun p => by
      rcases p with ⟨r, u⟩
      have hfu : f u.1 = 0 := u.2
      have hfr : f (sec r + u.1) = r.1 := by rw [map_add, hsec, hfu, add_zero]
      apply Prod.ext
      · exact Subtype.ext hfr
      · apply Subtype.ext
        have hsub : (⟨f (sec r + u.1), ⟨sec r + u.1, rfl⟩⟩ : f.range) = r := Subtype.ext hfr
        dsimp only
        rw [hsub]
        abel
  }⟩

private lemma torsion_step {A : Type*} [AddCommGroup A] {q : ℕ} (hq : q.Prime)
    (hfin1 : Finite {x : A // q • x = 0}) :
    ∀ k : ℕ,
      let Tk := {x : A // (q ^ k) • x = 0}
      let Vk := {x : A // q • x = 0 ∧ ∃ y : A, (q ^ k) • y = x}
      Finite Tk ∧ (∃ m : ℕ, Nat.card Tk = q ^ m) ∧
        Nat.card {x : A // (q ^ (k + 1)) • x = 0} = Nat.card Tk * Nat.card Vk := by
  have hstep : ∀ k : ℕ,
      let φ : torsion (A := A) (q ^ (k + 1)) →+ torsion (A := A) q :=
        { toFun := fun x => ⟨(q ^ k) • x.1, by
            change q • ((q ^ k) • x.1) = 0
            rw [← mul_nsmul', ← pow_succ']
            exact x.2⟩
          map_zero' := Subtype.ext (nsmul_zero _)
          map_add' := fun x y => Subtype.ext (nsmul_add x.1 y.1 _) }
      Nonempty (torsion (A := A) (q ^ (k + 1)) ≃
        {x : A // q • x = 0 ∧ ∃ y : A, (q ^ k) • y = x} × {x : A // (q ^ k) • x = 0}) := by
    intro k φ
    obtain ⟨e⟩ := equiv_range_prod_ker φ
    let eR : φ.range ≃ {x : A // q • x = 0 ∧ ∃ y : A, (q ^ k) • y = x} :=
      { toFun := fun r => ⟨r.1.1, r.1.2, by
          obtain ⟨y, hy⟩ := r.2
          exact ⟨y.1, congrArg Subtype.val hy⟩⟩
        invFun := fun z => ⟨⟨z.1, z.2.1⟩, by
          obtain ⟨y, hy⟩ := z.2.2
          have hy' : (q ^ (k + 1)) • y = 0 := by
            rw [pow_succ', mul_nsmul', hy]
            exact z.2.1
          exact ⟨⟨y, hy'⟩, Subtype.ext hy⟩⟩
        left_inv := fun r => Subtype.ext (Subtype.ext rfl)
        right_inv := fun z => Subtype.ext rfl }
    let eK : φ.ker ≃ {x : A // (q ^ k) • x = 0} :=
      { toFun := fun u => ⟨u.1.1, congrArg Subtype.val u.2⟩
        invFun := fun z => ⟨⟨z.1, by
          change (q ^ (k + 1)) • z.1 = 0
          rw [pow_succ, mul_nsmul, z.2, nsmul_zero]⟩, Subtype.ext z.2⟩
        left_inv := fun u => Subtype.ext (Subtype.ext rfl)
        right_inv := fun z => Subtype.ext rfl }
    exact ⟨e.trans (Equiv.prodCongr eR eK)⟩
  have hVk_pow : ∀ k : ℕ,
      let Vk := {x : A // q • x = 0 ∧ ∃ y : A, (q ^ k) • y = x}
      Finite Vk ∧ ∃ d : ℕ, Nat.card Vk = q ^ d := by
    intro k
    let Hk : AddSubgroup A :=
      { carrier := {x : A | q • x = 0 ∧ ∃ y : A, (q ^ k) • y = x}
        zero_mem' := ⟨nsmul_zero q, ⟨0, nsmul_zero _⟩⟩
        add_mem' := fun {a b} ha hb =>
          ⟨by rw [nsmul_add, ha.1, hb.1, add_zero], by
            obtain ⟨ya, hya⟩ := ha.2
            obtain ⟨yb, hyb⟩ := hb.2
            exact ⟨ya + yb, by rw [nsmul_add, hya, hyb]⟩⟩
        neg_mem' := fun {a} ha =>
          ⟨by rw [smul_neg, ha.1, neg_zero], by
            obtain ⟨ya, hya⟩ := ha.2
            exact ⟨-ya, by rw [smul_neg, hya]⟩⟩ }
    have hfinH : Finite Hk := by
      let emb : Hk → {x : A // q • x = 0} := fun z => ⟨z.1, z.2.1⟩
      have hinj : Function.Injective emb := fun a b hab =>
        Subtype.ext (congrArg (fun u : {x : A // q • x = 0} => u.1) hab)
      exact Finite.of_injective emb hinj
    have hqH : ∀ x : Hk, q • x = 0 := fun x => Subtype.ext x.2.1
    obtain ⟨d, hd⟩ := card_pow_prime_of_nsmul_eq_zero hq hqH
    exact ⟨hfinH, d, hd⟩
  have hfin_pow : ∀ k : ℕ, Finite {x : A // (q ^ k) • x = 0} ∧
      ∃ m : ℕ, Nat.card {x : A // (q ^ k) • x = 0} = q ^ m := by
    intro k
    induction k with
    | zero =>
      have e0 : {x : A // (q ^ 0) • x = 0} ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ => ⟨0, by simp⟩
          left_inv := fun x => Subtype.ext (by
            have hx : x.1 = 0 := by simpa using x.2
            exact hx.symm)
          right_inv := fun _ => rfl }
      exact ⟨Finite.of_equiv Unit e0.symm, 0, by rw [Nat.card_congr e0, Nat.card_unique, pow_zero]⟩
    | succ k ih =>
      obtain ⟨hfk, m, hm⟩ := ih
      obtain ⟨hfV, d, hd⟩ := hVk_pow k
      obtain ⟨e⟩ := hstep k
      have eT : {x : A // (q ^ (k + 1)) • x = 0} ≃ torsion (A := A) (q ^ (k + 1)) := Equiv.refl _
      have e' := eT.trans e
      have hfin_succ : Finite {x : A // (q ^ (k + 1)) • x = 0} :=
        Finite.of_equiv _ e'.symm
      have hcard : Nat.card {x : A // (q ^ (k + 1)) • x = 0} = q ^ (m + d) := by
        rw [Nat.card_congr e', Nat.card_prod, hd, hm, mul_comm, pow_add]
      exact ⟨hfin_succ, m + d, hcard⟩
  intro k
  obtain ⟨hfk, m, hm⟩ := hfin_pow k
  obtain ⟨e⟩ := hstep k
  have eT : {x : A // (q ^ (k + 1)) • x = 0} ≃ torsion (A := A) (q ^ (k + 1)) := Equiv.refl _
  refine ⟨hfk, ⟨m, hm⟩, ?_⟩
  rw [Nat.card_congr (eT.trans e), Nat.card_prod, mul_comm]

theorem main_group (A : Type*) [AddCommGroup A] {q : ℕ} (hq : q.Prime)
    (hfin1 : Finite {x : A // q • x = 0}) :
    let V := {x : A // q • x = 0 ∧ ∀ j : ℕ, ∃ y : A, (q ^ j) • y = x}
    let L (k : ℕ) := Nat.log q (Nat.card {x : A // (q ^ k) • x = 0})
    ∃ N : ℕ, ∀ k ≥ N, L (k + 1) = L k + Nat.log q (Nat.card V) := by
  intro V L
  let : Fintype {x : A // q • x = 0} := Fintype.ofFinite _
  let S (j : ℕ) : Finset {x : A // q • x = 0} :=
    Finset.univ.filter (fun x => ∃ y : A, (q ^ j) • y = x.1)
  have hS_anti : ∀ j : ℕ, S (j + 1) ⊆ S j := by
    intro j x hx
    rw [Finset.mem_filter] at hx ⊢
    obtain ⟨_, y, hy⟩ := hx
    refine ⟨Finset.mem_univ _, q • y, ?_⟩
    rw [← mul_nsmul, mul_comm, ← pow_succ]
    exact hy
  have hS_le : ∀ {i j : ℕ}, i ≤ j → S j ⊆ S i := by
    intro i j hij
    induction hij with
    | refl => exact Finset.Subset.refl _
    | step _ ih => exact (hS_anti _).trans ih
  have hex_min : ∃ c : ℕ, ∃ j : ℕ, (S j).card = c := ⟨(S 0).card, 0, rfl⟩
  let c₀ := Nat.find hex_min
  obtain ⟨N, hN⟩ := Nat.find_spec hex_min
  have hS_eq : ∀ k ≥ N, S k = S N := by
    intro k hk
    have hsub : S k ⊆ S N := hS_le hk
    have hge : c₀ ≤ (S k).card := Nat.find_min' hex_min ⟨k, rfl⟩
    have hle : (S k).card ≤ (S N).card := Finset.card_le_card hsub
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  have hV_pow : ∃ d : ℕ, Nat.card V = q ^ d := by
    let HV : AddSubgroup A :=
      { carrier := {x : A | q • x = 0 ∧ ∀ j : ℕ, ∃ y : A, (q ^ j) • y = x}
        zero_mem' := ⟨nsmul_zero q, fun j => ⟨0, nsmul_zero _⟩⟩
        add_mem' := fun {a b} ha hb =>
          ⟨by rw [nsmul_add, ha.1, hb.1, add_zero], fun j => by
            obtain ⟨ya, hya⟩ := ha.2 j
            obtain ⟨yb, hyb⟩ := hb.2 j
            exact ⟨ya + yb, by rw [nsmul_add, hya, hyb]⟩⟩
        neg_mem' := fun {a} ha =>
          ⟨by rw [smul_neg, ha.1, neg_zero], fun j => by
            obtain ⟨ya, hya⟩ := ha.2 j
            exact ⟨-ya, by rw [smul_neg, hya]⟩⟩ }
    have hfinV : Finite HV :=
      Finite.of_injective (f := fun z : HV => (⟨z.1, z.2.1⟩ : {x : A // q • x = 0}))
        (fun _ _ h => Subtype.ext (congrArg (fun u : {x : A // q • x = 0} => u.1) h))
    obtain ⟨d, hd⟩ := card_pow_prime_of_nsmul_eq_zero (H := HV) hq (fun x => Subtype.ext x.2.1)
    exact ⟨d, hd⟩
  obtain ⟨d, hd⟩ := hV_pow
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨_, ⟨m, hm⟩, hrec⟩ := torsion_step hq hfin1 k
  have hVk_equiv_V : {x : A // q • x = 0 ∧ ∃ y : A, (q ^ k) • y = x} ≃ V :=
    { toFun := fun z => ⟨z.1, z.2.1, fun j => by
        have hmemk : (⟨z.1, z.2.1⟩ : {x : A // q • x = 0}) ∈ S k :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2.2⟩
        have hmemj : (⟨z.1, z.2.1⟩ : {x : A // q • x = 0}) ∈ S j := by
          by_cases hjk : j ≤ k
          · exact hS_le hjk hmemk
          · have hNj : S j = S N := hS_eq j (by omega)
            have hNk : S k = S N := hS_eq k hk
            rw [hNj, ← hNk]
            exact hmemk
        exact (Finset.mem_filter.mp hmemj).2⟩
      invFun := fun z => ⟨z.1, z.2.1, z.2.2 k⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  have hcardVk : Nat.card {x : A // q • x = 0 ∧ ∃ y : A, (q ^ k) • y = x} = q ^ d := by
    rw [Nat.card_congr hVk_equiv_V, hd]
  dsimp only [L]
  rw [hrec, hm, hcardVk, hd, ← pow_add,
    Nat.log_pow hq.one_lt, Nat.log_pow hq.one_lt, Nat.log_pow hq.one_lt]

end OMA_weakBSD_H2_aux

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R1_H2_R1_H2_R2.H2 := by
  intro K _ _ _ E _ q hq hfin1
  exact OMA_weakBSD_H2_aux.main_group E.tateShafarevich hq hfin1
