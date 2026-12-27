import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
import Mathlib

open private SignedWord from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1
open private evalGLetter evalG relDist Geod Thin from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
open private shortNulls from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
open OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1 (relDist_exists_word)
open OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
  (eval_eq_lift eval_append eval_inv relDist_le_word relDist_self relDist_symm relDist_triangle
    prefix_dist geod_of_word)

-- Credit: @bigdegenenergy

noncomputable section

namespace OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1

variable {A G : Type} [Group G] (X : A → G)

private theorem prefix_start (hs : Function.Surjective (evalG X)) {g : G}
    (w : SignedWord A) (hlen : w.length = relDist X 1 g) (he : evalG X w = g)
    (i : ℕ) (hi : i ≤ w.length) :
    relDist X 1 (evalG X (w.take i)) = i := by
  have hw : w.length = relDist X 1 ((1 : G) * evalG X w) := by simpa [he] using hlen
  simpa [evalG, evalGLetter] using prefix_dist X hs 1 w hw (i := 0) (j := i) (Nat.zero_le _) hi

private theorem fellow_prefix (hs : Function.Surjective (evalG X)) {δ : ℕ}
    (hthin : ∀ (a b c : G) (ab : Fin (relDist X a b + 1) → G)
      (ac : Fin (relDist X a c + 1) → G) (bc : Fin (relDist X b c + 1) → G),
      Geod (relDist X) a b ab → Geod (relDist X) a c ac → Geod (relDist X) b c bc →
      ∀ i : Fin (relDist X a b + 1),
        (∃ j : Fin (relDist X a c + 1), relDist X (ab i) (ac j) ≤ δ) ∨
        (∃ j : Fin (relDist X b c + 1), relDist X (ab i) (bc j) ≤ δ))
    {g h : G} (u w : SignedWord A) (hu : u.length = relDist X 1 g)
    (hw : w.length = relDist X 1 h) (heu : evalG X u = g) (hew : evalG X w = h)
    (hclose : relDist X g h ≤ 1) {i : ℕ} (hi : i ≤ u.length) :
    relDist X (evalG X (u.take i)) (evalG X (w.take i)) ≤ 2 * (δ + 1) := by
  obtain ⟨v, hv, hev⟩ := relDist_exists_word X hs g h
  have hgu := geod_of_word X hs u hu (by simpa using heu)
  have hgw := geod_of_word X hs w hw (by simpa using hew)
  have hgv := geod_of_word X hs v hv hev
  let p := evalG X (u.take i)
  obtain ⟨j, hj, hnear⟩ : ∃ j ≤ w.length, relDist X p (evalG X (w.take j)) ≤ δ + 1 := by
    have hit := hthin 1 g h _ _ _ hgu hgw hgv ⟨i, by omega⟩
    rcases hit with ⟨j, hj⟩ | ⟨j, hj⟩
    · refine ⟨j.val, by omega, ?_⟩
      simpa only [one_mul] using hj.trans (Nat.le_succ δ)
    · refine ⟨w.length, le_rfl, ?_⟩
      have hb := hgv.2.2 j (Fin.last _)
      rw [hgv.2.1] at hb
      have hb' : relDist X (g * evalG X (v.take j.val)) h ≤ 1 := by
        rw [hb]
        simp only [Fin.val_last]
        omega
      have ha : relDist X p (g * evalG X (v.take j.val)) ≤ δ := by
        simpa only [p, one_mul] using hj
      simpa only [List.take_length, hew] using
        (relDist_triangle X hs p (g * evalG X (v.take j.val)) h).trans (Nat.add_le_add ha hb')
  let q := evalG X (w.take j)
  have hpi : relDist X 1 p = i := prefix_start X hs u hu heu i hi
  have hqj : relDist X 1 q = j := prefix_start X hs w hw hew j hj
  have hupper := (relDist_triangle X hs 1 p q).trans (Nat.add_le_add_left hnear _)
  rw [hpi, hqj] at hupper
  have hlower := relDist_triangle X hs 1 q p
  rw [hpi, hqj, relDist_symm X hs q p] at hlower
  have hdiff := hlower.trans (Nat.add_le_add_left hnear j)
  let k := min i w.length
  have hk : k ≤ w.length := min_le_right _ _
  have ht : w.take i = w.take k := by
    dsimp [k]
    rcases le_total i w.length with hm | hm
    · rw [min_eq_left hm]
    · rw [min_eq_right hm, List.take_of_length_le hm, List.take_length]
  have hw' : w.length = relDist X 1 ((1 : G) * evalG X w) := by simpa [hew] using hw
  have hqk : relDist X q (evalG X (w.take k)) ≤ δ + 1 := by
    rcases le_total j k with h | h
    · have := prefix_dist X hs 1 w hw' h hk
      simp only [one_mul] at this
      rw [this]
      dsimp [k] at h ⊢
      omega
    · have := prefix_dist X hs 1 w hw' h hj
      simp only [one_mul] at this
      rw [relDist_symm X hs q, show q = evalG X (w.take j) from rfl, this]
      dsimp [k] at h ⊢
      omega
  rw [ht]
  change relDist X p q ≤ δ + 1 at hnear
  exact (relDist_triangle X hs p q _).trans (by omega)


private abbrev BaseQuotient (B : ℕ) :=
  FreeGroup A ⧸ Subgroup.normalClosure (shortNulls X B)

private def baseWord (B : ℕ) (w : SignedWord A) : BaseQuotient X B :=
  QuotientGroup.mk' _ (FreeGroup.mk w)

private theorem baseWord_nil (B : ℕ) : baseWord X B [] = 1 := rfl

private theorem baseWord_append (B : ℕ) (u v : SignedWord A) :
    baseWord X B (u ++ v) = baseWord X B u * baseWord X B v := by
  simp only [baseWord, ← FreeGroup.mul_mk, map_mul]

private theorem short_equal (B : ℕ) (u v : SignedWord A)
    (hlen : u.length + v.length ≤ B) (he : evalG X u = evalG X v) :
    baseWord X B u = baseWord X B v := by
  have h : baseWord X B (u ++ FreeGroup.invRev v) = 1 := by
    apply (QuotientGroup.eq_one_iff _).2
    apply Subgroup.subset_normalClosure
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · simpa [FreeGroup.invRev] using hlen
    · rw [eval_append, eval_inv, he, mul_inv_cancel]
  rw [baseWord_append, show baseWord X B (FreeGroup.invRev v) = (baseWord X B v)⁻¹ by
    simp only [baseWord, ← FreeGroup.inv_mk, map_inv]] at h
  exact mul_inv_eq_one.mp h

private theorem compare_prefixes (D B : ℕ) (u w : SignedWord A) (c : ℕ → SignedWord A)
    (hc : ∀ i ≤ u.length, evalG X (u.take i) * evalG X (c i) = evalG X (w.take i))
    (hlen : ∀ i ≤ u.length, (c i).length ≤ D) (hB : 2 * (D + 1) ≤ B) :
    ∀ i ≤ u.length, baseWord X B (u.take i) * baseWord X B (c i) =
      baseWord X B (w.take i) := by
  intro i
  induction i with
  | zero =>
    intro _
    have h := hc 0 (Nat.zero_le _)
    simp only [List.take_zero, evalG, List.map_nil, List.prod_nil, one_mul] at h
    have hcb : (c 0).length ≤ B := (hlen 0 (Nat.zero_le _)).trans (by omega)
    have h' := short_equal X B (c 0) [] (by simpa using hcb) (by simpa [evalG] using h)
    simpa only [List.take_zero, baseWord_nil, one_mul] using h'.trans (baseWord_nil X B)
  | succ i ih =>
    intro hi
    let a := u[i]?.toList
    let b := w[i]?.toList
    have hau : u.take (i + 1) = u.take i ++ a := List.take_add_one
    have hbw : w.take (i + 1) = w.take i ++ b := List.take_add_one
    have h₀ := hc i (by omega)
    have h₁ := hc (i + 1) hi
    rw [hau, hbw, eval_append, eval_append, ← h₀, mul_assoc, mul_assoc] at h₁
    have hstep := mul_left_cancel h₁
    have ha : a.length ≤ 1 := by dsimp [a]; cases u[i]? <;> simp
    have hb : b.length ≤ 1 := by dsimp [b]; cases w[i]? <;> simp
    have hci := hlen i (by omega)
    have hci' := hlen (i + 1) hi
    have hloop := short_equal X B (a ++ c (i + 1)) (c i ++ b)
      (by simp only [List.length_append]; omega)
      (by simpa only [eval_append] using hstep)
    rw [baseWord_append, baseWord_append] at hloop
    rw [hau, hbw, baseWord_append, baseWord_append, mul_assoc, hloop,
      ← mul_assoc, ih (by omega)]

private theorem adjacent_baseWord (hs : Function.Surjective (evalG X)) {δ : ℕ}
    (hthin : ∀ (a b c : G) (ab : Fin (relDist X a b + 1) → G)
      (ac : Fin (relDist X a c + 1) → G) (bc : Fin (relDist X b c + 1) → G),
      Geod (relDist X) a b ab → Geod (relDist X) a c ac → Geod (relDist X) b c bc →
      ∀ i : Fin (relDist X a b + 1),
        (∃ j : Fin (relDist X a c + 1), relDist X (ab i) (ac j) ≤ δ) ∨
        (∃ j : Fin (relDist X b c + 1), relDist X (ab i) (bc j) ≤ δ))
    (B : ℕ) (hB : 2 * (2 * (δ + 1) + 1) ≤ B)
    {g h : G} (u w : SignedWord A) (letter : A × Bool)
    (hu : u.length = relDist X 1 g) (hw : w.length = relDist X 1 h)
    (heu : evalG X u = g) (hew : evalG X w = h)
    (hgh : g * evalG X [letter] = h) :
    baseWord X B u * baseWord X B [letter] = baseWord X B w := by
  have hclose : relDist X g h ≤ 1 := relDist_le_word X [letter] hgh
  have hent (i : ℕ) :
      ∃ v : SignedWord A, v.length = relDist X (evalG X (u.take i)) (evalG X (w.take i)) ∧
        evalG X (u.take i) * evalG X v = evalG X (w.take i) :=
    relDist_exists_word X hs _ _
  choose c hsize hc using hent
  have hbnd (i : ℕ) (hi : i ≤ u.length) : (c i).length ≤ 2 * (δ + 1) := by
    rw [hsize]
    exact fellow_prefix X hs hthin u w hu hw heu hew hclose hi
  have hprefix := compare_prefixes X _ B u w c (fun i _ => hc i) hbnd hB
    u.length le_rfl
  have htail : (w.drop u.length).length ≤ 1 := by
    have ht := relDist_triangle X hs 1 g h
    rw [← hu, ← hw] at ht
    rw [List.length_drop]
    omega
  have hlast : baseWord X B (c u.length) * baseWord X B (w.drop u.length) =
      baseWord X B [letter] := by
    rw [← baseWord_append]
    apply short_equal
    · have := hbnd u.length le_rfl
      simp only [List.length_append, List.length_singleton]
      omega
    · apply mul_left_cancel (a := g)
      have hce := hc u.length
      rw [List.take_length, heu] at hce
      rw [hgh, eval_append, ← mul_assoc, hce, ← eval_append, List.take_append_drop, hew]
  rw [List.take_length] at hprefix
  rw [← hlast, ← mul_assoc, hprefix, ← baseWord_append, List.take_append_drop]

private theorem thin_bounded_relations (hs : Function.Surjective (evalG X)) (ht : Thin X) :
    ∃ B : ℕ, (FreeGroup.lift X).ker = Subgroup.normalClosure (shortNulls X B) := by
  obtain ⟨δ, hthin⟩ := ht
  let B := 2 * (2 * (δ + 1) + 1)
  refine ⟨B, le_antisymm ?_ (Subgroup.normalClosure_le_normal ?_)⟩
  · have hd (g : G) : ∃ w : SignedWord A, w.length = relDist X 1 g ∧ evalG X w = g := by
      obtain ⟨w, hl, he⟩ := relDist_exists_word X hs 1 g
      exact ⟨w, hl, by simpa using he⟩
    choose w hw hew using hd
    have hone : w 1 = [] := List.length_eq_zero_iff.mp ((hw 1).trans (relDist_self X 1))
    have hrep (l : SignedWord A) : baseWord X B l = baseWord X B (w (evalG X l)) := by
      induction l using List.reverseRecOn with
      | nil => simp [evalG, hone]
      | append_singleton l a ih =>
        rw [baseWord_append, ih, eval_append]
        exact adjacent_baseWord X hs hthin B le_rfl _ _ a (hw _) (hw _) (hew _) (hew _) rfl
    intro z hz
    obtain ⟨l, rfl⟩ := Quot.exists_rep z
    change FreeGroup.lift X (FreeGroup.mk l) = 1 at hz
    rw [← eval_eq_lift] at hz
    apply (QuotientGroup.eq_one_iff _).mp
    change baseWord X B l = 1
    rw [hrep, hz, hone, baseWord_nil]
  · rintro _ ⟨l, ⟨_, hl⟩, rfl⟩
    exact (eval_eq_lift X l).symm.trans hl


end OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro A G inst X hs ht
  exact OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1.thin_bounded_relations X hs ht
