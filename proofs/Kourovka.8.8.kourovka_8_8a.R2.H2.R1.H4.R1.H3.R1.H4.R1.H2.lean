import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1
import Mathlib

/-! Derive shortening by replacing a boundary arc and bounding the new area. -/

open private word area SignedWord invWord cyclicWords conjugateProduct UsesRelators
  Shortening ShorteningFor RelativeQuasigeodesic
  from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1
open private HalfGeodesic HasOverlap
  from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1

-- Credit: @bigdegenenergy

namespace OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H2

open OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1

private theorem word_append {W A : Type} [Group W] (a : A → W)
    (l m : SignedWord A) : word a (l ++ m) = word a l * word a m := by
  simp [word, List.prod_append]

private theorem word_inv {W A : Type} [Group W] (a : A → W)
    (l : SignedWord A) : word a (invWord l) = (word a l)⁻¹ := by
  simp only [word, List.prod_inv_reverse, invWord, List.map_map, List.map_reverse]
  congr 2
  apply List.map_congr_left
  rintro ⟨i, sign⟩ _
  cases sign <;> simp [Function.comp_def]

private theorem length_cyclic {A : Type} {r s : SignedWord A}
    (hs : s ∈ cyclicWords r) : s.length = r.length := by
  obtain ⟨u, v, hr | hr, rfl⟩ := hs
  · rw [← hr, List.length_append, List.length_append, Nat.add_comm]
  · have he := congrArg List.length hr
    simp [invWord] at he
    simpa [List.length_append, Nat.add_comm] using he

private theorem cyclic_factor {W A : Type} [Group W] (a : A → W)
    {r s : SignedWord A} (hs : s ∈ cyclicWords r) :
    ∃ c z : W, (z = word a r ∨ z = (word a r)⁻¹) ∧ word a s = c * z * c⁻¹ := by
  obtain ⟨u, v, hr | hr, rfl⟩ := hs
  · refine ⟨(word a u)⁻¹, word a r, Or.inl rfl, ?_⟩
    rw [← hr, word_append, word_append]
    group
  · refine ⟨(word a u)⁻¹, (word a r)⁻¹, Or.inr rfl, ?_⟩
    rw [← word_inv a r, ← hr, word_append, word_append]
    group

private theorem product_append {W : Type} [Group W] (L M : List (W × W)) :
    conjugateProduct (L ++ M) = conjugateProduct L * conjugateProduct M := by
  simp [conjugateProduct, List.prod_append]

private theorem product_single {W : Type} [Group W] (c r : W) :
    conjugateProduct [(c, r)] = c * r * c⁻¹ := by
  simp [conjugateProduct]

private theorem product_conj {W : Type} [Group W] (z : W) (L : List (W × W)) :
    conjugateProduct (L.map fun (u, r) => (z * u, r)) = z * conjugateProduct L * z⁻¹ := by
  induction L with
  | nil => simp [conjugateProduct]
  | cons head L ih =>
    rcases head with ⟨u, r⟩
    rw [List.map_cons]
    change (z * u * r * (z * u)⁻¹) * conjugateProduct (L.map fun (u, r) => (z * u, r)) =
      z * ((u * r * u⁻¹) * conjugateProduct L) * z⁻¹
    rw [ih]
    group

private theorem product_null {W K : Type} [Group W] [Group K] (f : W →* K)
    {R : Set W} (hR : ∀ r ∈ R, f r = 1) {L : List (W × W)}
    (hL : UsesRelators R L) : f (conjugateProduct L) = 1 := by
  induction L with
  | nil => simp [conjugateProduct]
  | cons head tail ih =>
    obtain ⟨u, r⟩ := head
    have hr : f r = 1 := by
      rcases hL (u, r) (List.mem_cons_self ..) with h | h
      · exact hR r h
      · simpa using hR r⁻¹ h
    have ht := ih (fun z hz => hL z (List.mem_cons_of_mem _ hz))
    change f (u * r * u⁻¹ * conjugateProduct tail) = 1
    simp [hr, ht]

private theorem residual_null {W K A : Type} [Group W] [Group K]
    (f : W →* K) (a : A → W) {R : Set W} (hR : ∀ r ∈ R, f r = 1)
    {l l' : SignedWord A} {L : List (W × W)} {c : W}
    (hl : f (word a l) = 1) (hL : UsesRelators R L)
    (he : word a l = conjugateProduct L * (c * word a l' * c⁻¹)) :
    f (word a l') = 1 := by
  have h := congrArg f he
  simp only [hl, map_mul, map_inv, product_null f hR hL, one_mul] at h
  have hc := congrArg (fun u : K => (f c)⁻¹ * u * f c) h.symm
  simpa [mul_assoc] using hc

private theorem overlap_lengths {s u v a b ε : ℕ}
    (hs : 100 * (ε + 1) ≤ s + u) (hu : 10 * u ≤ s + u)
    (ha : a ≤ ε) (hb : b ≤ ε) (hv : s ≤ 3 * (v + a + b + 2)) :
    1 < v ∧ 2 * (a + u + b) ≤ v ∧ v + s + a + b ≤ 6 * v := by
  omega

private theorem main_algebra : H2 := by
  intro W G A instW instG p a r ε harea hlen hgeo hover
  obtain ⟨R₀, B, _, hfin, hrel, hfill⟩ := harea
  let C := 12 * B + 2
  let R := insert (word a r) R₀
  let f := (QuotientGroup.mk' (Subgroup.normalClosure {p (word a r)})).comp p
  have hR : ∀ z ∈ R, f z = 1 := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact (QuotientGroup.eq_one_iff _).mpr
        (Subgroup.subset_normalClosure (Set.mem_singleton _))
    · change QuotientGroup.mk (p z) = 1
      rw [hrel z hz, QuotientGroup.mk_one]
  have liftUses {L : List (W × W)} (hL : UsesRelators R₀ L) : UsesRelators R L := by
    intro q hq
    rcases hL q hq with h | h
    · exact Or.inl (Set.mem_insert_of_mem _ h)
    · exact Or.inr (Set.mem_insert_of_mem _ h)
  refine ⟨R, C, hfin.insert _, hR, fun l hl => ⟨?_, ?_⟩⟩
  · intro hp
    obtain ⟨L, hL, huses, he⟩ := hfill l hp
    have hBC : B ≤ C := by dsimp [C]; omega
    exact ⟨L, hL.trans (Nat.mul_le_mul_right _ hBC), liftUses huses, he⟩
  · intro hne
    have hl' : f (word a l) = 1 := hl
    have finish (l' : SignedWord A) (L : List (W × W)) (c : W)
        (htwo : 1 < l.length) (hlt : l'.length < l.length)
        (hcost : L.length ≤ C * (l.length - l'.length)) (hL : UsesRelators R L)
        (he : word a l = conjugateProduct L * (c * word a l' * c⁻¹)) :
        1 < l.length ∧ ∃ (l' : SignedWord A) (L : List (W × W)) (c : W),
          l'.length < l.length ∧ f (word a l') = 1 ∧
          L.length + C * l'.length ≤ C * l.length ∧ UsesRelators R L ∧
          word a l = conjugateProduct L * (c * word a l' * c⁻¹) := by
      refine ⟨htwo, l', L, c, hlt, residual_null f a hR hl' hL he, ?_, hL, he⟩
      calc
        L.length + C * l'.length ≤ C * (l.length - l'.length) + C * l'.length :=
          Nat.add_le_add_right hcost _
        _ = C * l.length := by rw [← Nat.mul_add, Nat.sub_add_cancel hlt.le]
    by_cases hhalf : HalfGeodesic (fun w => p (word a w)) l
    · obtain ⟨pre, suffix, front, rest, s, arc, rem, u, v, hl0, hl1, hs, hs0,
        hrem, hu, hv, heval⟩ :=
        hover l hhalf hne ((QuotientGroup.eq_one_iff _).mp hl')
      change p (word a front) = p (word a u) * p (word a arc) * p (word a v) at heval
      have hArc := hgeo s hs [] arc rem (invWord u ++ front ++ invWord v)
        (by simpa using hs0) (by
          simp only [word_append, word_inv, map_mul, map_inv]
          rw [heval]
          group)
      have hsr := length_cyclic hs
      have hsl : s.length = arc.length + rem.length := by rw [hs0, List.length_append]
      simp only [List.length_append, invWord, List.length_map, List.length_reverse] at hArc
      obtain ⟨hfront, hreplace, hpatch⟩ :=
        overlap_lengths (s := arc.length) (u := rem.length) (v := front.length)
          (by omega) (by omega) hu hv (by omega)
      let correction := front ++ invWord (u ++ arc ++ v)
      have hCorrection : p (word a correction) = 1 := by
        simp only [correction, word_append, word_inv, map_mul, map_inv]
        rw [heval]
        group
      obtain ⟨M, hM, hMU, hME⟩ := hfill correction hCorrection
      obtain ⟨c₀, z, hz, hsz⟩ := cyclic_factor a hs
      change word a correction = conjugateProduct M at hME
      let replaced := u ++ invWord rem ++ v ++ rest
      let c := word a pre
      let L₀ := M ++ [(word a u * c₀, z)]
      let L := L₀.map fun (v, r) => (c * v, r)
      have hboundary : l.length = front.length + rest.length := by
        have h0 := congrArg List.length hl0
        have h1 := congrArg List.length hl1
        simp only [List.length_append] at h0 h1
        omega
      have hreplaced : replaced.length = u.length + rem.length + v.length + rest.length := by
        simp [replaced, invWord, Nat.add_assoc]
      have hM' : M.length ≤ B * (6 * front.length) := by
        apply hM.trans
        apply Nat.mul_le_mul_left
        simp only [correction, invWord, List.length_append, List.length_map, List.length_reverse]
        omega
      have hL : UsesRelators R L := by
        intro q hq
        obtain ⟨⟨g, z'⟩, hmem, rfl⟩ := List.mem_map.mp hq
        rcases List.mem_append.mp hmem with hm | hm
        · exact liftUses hMU (g, z') hm
        · have he : (g, z') = (word a u * c₀, z) := List.mem_singleton.mp hm
          cases he
          rcases hz with hz | hz
          · exact Or.inl (hz ▸ Set.mem_insert _ _)
          · exact Or.inr (by rw [hz, inv_inv]; exact Set.mem_insert _ _)
      refine finish replaced L c (by omega) (by omega) ?_ hL ?_
      · have hsavings : front.length ≤ 2 * (l.length - replaced.length) := by omega
        calc
          L.length = M.length + 1 := by simp [L, L₀]
          _ ≤ B * (6 * front.length) + 1 := Nat.add_le_add_right hM' _
          _ ≤ (6 * B + 1) * front.length := by
            rw [Nat.add_mul]
            simp only [one_mul]
            rw [← Nat.mul_assoc, Nat.mul_comm B 6]
            omega
          _ ≤ (6 * B + 1) * (2 * (l.length - replaced.length)) :=
            Nat.mul_le_mul_left _ hsavings
          _ = C * (l.length - replaced.length) := by dsimp [C]; ring
      · have hrot : word a l = c * word a (front ++ rest) * c⁻¹ := by
          rw [← hl1, ← hl0, word_append, word_append]
          dsimp [c]
          group
        have hstep : word a (front ++ rest) = conjugateProduct L₀ * word a replaced := by
          simp only [L₀, product_append, product_single, ← hME]
          rw [show (word a u * c₀) * z * (word a u * c₀)⁻¹ =
              word a u * word a s * (word a u)⁻¹ by rw [hsz]; group, hs0]
          simp only [correction, replaced, word_append, word_inv]
          group
        rw [hrot, hstep]
        show c * (conjugateProduct L₀ * word a replaced) * c⁻¹ =
          conjugateProduct (L₀.map fun (v, r) => (c * v, r)) *
            (c * word a replaced * c⁻¹)
        rw [product_conj]
        group
    · unfold HalfGeodesic at hhalf
      push Not at hhalf
      obtain ⟨pre, front, rest, q, he, hsame, hshort⟩ := hhalf
      let correction := front ++ invWord q
      have hCorrection : p (word a correction) = 1 := by
        simp only [correction, word_append, word_inv, map_mul, map_inv]
        rw [hsame, mul_inv_cancel]
      obtain ⟨M, hM, hMU, hME⟩ := hfill correction hCorrection
      change word a correction = conjugateProduct M at hME
      let replaced := pre ++ q ++ rest
      let c := word a pre
      let L := M.map fun (v, r) => (c * v, r)
      have hboundary : l.length = pre.length + front.length + rest.length := by
        simp [he, Nat.add_assoc]
      have hreplaced : replaced.length = pre.length + q.length + rest.length := by
        simp [replaced, Nat.add_assoc]
      have htwo : 1 < l.length := by
        by_contra! hle
        have hpre : pre = [] := List.length_eq_zero_iff.mp (by omega)
        have hrest : rest = [] := List.length_eq_zero_iff.mp (by omega)
        have hq : q = [] := List.length_eq_zero_iff.mp (by omega)
        apply hne
        simpa [he, hpre, hrest, hq, word] using hsame
      have hL : UsesRelators R L := by
        intro z hz
        obtain ⟨⟨g, z'⟩, hmem, rfl⟩ := List.mem_map.mp hz
        exact liftUses hMU (g, z') hmem
      refine finish replaced L 1 htwo (by omega) ?_ hL ?_
      · have hdelta : correction.length ≤ 3 * (l.length - replaced.length) := by
          simp only [correction, invWord, List.length_append, List.length_map, List.length_reverse]
          omega
        calc
          L.length = M.length := by simp [L]
          _ ≤ B * correction.length := hM
          _ ≤ B * (3 * (l.length - replaced.length)) := Nat.mul_le_mul_left _ hdelta
          _ = (B * 3) * (l.length - replaced.length) := by ring
          _ ≤ C * (l.length - replaced.length) :=
            Nat.mul_le_mul_right _ (by dsimp [C]; omega)
      · simp only [L, product_conj, ← hME, correction, he, replaced, c, word_append, word_inv,
          inv_one, one_mul, mul_one]
        group

end OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1.H2 :=
  OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H2.main_algebra
