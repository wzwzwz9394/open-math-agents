import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
import Mathlib

open private SignedWord from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1
open private evalGLetter evalG relDist Geod Thin from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
open private StablePaths indexGap from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
open OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1 (relDist_exists_word)
open OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1
  (eval_eq_lift eval_append eval_inv relDist_le_word relDist_self relDist_symm relDist_triangle
    prefix_dist geod_of_word)

-- Credit: @bigdegenenergy

noncomputable section

namespace OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2

variable {A G : Type} [Group G] (X : A → G)

private def ThinAt (δ : ℕ) : Prop :=
  ∀ (a b c : G) (ab : Fin (relDist X a b + 1) → G)
    (ac : Fin (relDist X a c + 1) → G) (bc : Fin (relDist X b c + 1) → G),
    Geod (relDist X) a b ab → Geod (relDist X) a c ac → Geod (relDist X) b c bc →
    ∀ i : Fin (relDist X a b + 1),
      (∃ j : Fin (relDist X a c + 1), relDist X (ab i) (ac j) ≤ δ) ∨
      (∃ j : Fin (relDist X b c + 1), relDist X (ab i) (bc j) ≤ δ)

private theorem geod_exists (hs : Function.Surjective (evalG X)) (x y : G) :
    ∃ p, Geod (relDist X) x y p := by
  obtain ⟨w, hl, he⟩ := relDist_exists_word X hs x y
  exact ⟨_, geod_of_word X hs w hl he⟩

private theorem geo_left {x y : G} {p : Fin (relDist X x y + 1) → G}
    (hp : Geod (relDist X) x y p) (i : Fin (relDist X x y + 1)) :
    relDist X x (p i) = i.val := by
  calc
    _ = relDist X (p 0) (p i) := congrArg (fun z => relDist X z (p i)) hp.1.symm
    _ = _ := by rw [hp.2.2]; simp

private theorem geo_right {x y : G} {p : Fin (relDist X x y + 1) → G}
    (hp : Geod (relDist X) x y p) (i : Fin (relDist X x y + 1)) :
    relDist X (p i) y = relDist X x y - i.val := by
  calc
    _ = relDist X (p i) (p (Fin.last _)) := congrArg (relDist X (p i)) hp.2.1.symm
    _ = _ := by rw [hp.2.2]; simp only [Fin.val_last]; omega

private theorem geo_trim {x y : G} {p : Fin (relDist X x y + 1) → G}
    (hp : Geod (relDist X) x y p) (i j : Fin (relDist X x y + 1))
    (hij : i.val ≤ j.val) :
    ∃ q, Geod (relDist X) (p i) (p j) q ∧ ∀ k, ∃ z, q k = p z := by
  have hlen : relDist X (p i) (p j) = j.val - i.val := by
    rw [hp.2.2]
    omega
  let idx (k : Fin (relDist X (p i) (p j) + 1)) :
      Fin (relDist X x y + 1) := ⟨i.val + k.val, by omega⟩
  refine ⟨fun k => p (idx k), ⟨?_, ?_, ?_⟩, fun k => ⟨idx k, rfl⟩⟩
  · exact congrArg p (Fin.ext (by simp [idx]))
  · apply congrArg p
    apply Fin.ext
    simp only [idx, Fin.val_last]
    omega
  · intro k l
    rw [hp.2.2]
    simp only [idx]
    omega

private theorem close_radial (hs : Function.Surjective (evalG X)) {δ : ℕ}
    {x a t : G} {p : Fin (relDist X a x + 1) → G}
    (hp : Geod (relDist X) a x p) (i : Fin (relDist X a x + 1))
    (hmin : relDist X x a ≤ relDist X x t) (hnear : relDist X t (p i) ≤ 2 * δ) :
    relDist X a t ≤ 4 * δ := by
  have h₁ := relDist_triangle X hs x (p i) t
  have h₂ := relDist_triangle X hs a (p i) t
  have h₃ := geo_left X hp i
  have h₄ := geo_right X hp i
  have h₅ := relDist_symm X hs x a
  have h₆ := relDist_symm X hs x (p i)
  have h₇ := relDist_symm X hs (p i) t
  have hi : i.val ≤ relDist X a x := by omega
  omega

private theorem projection_gap_aux (hs : Function.Surjective (evalG X))
    {δ : ℕ} (ht : ThinAt X δ)
    {x y a b : G} {ab : Fin (relDist X a b + 1) → G} (hab : Geod (relDist X) a b ab)
    (ha : ∀ i, relDist X x a ≤ relDist X x (ab i))
    (hb : ∀ i, relDist X y b ≤ relDist X y (ab i))
    (hfar : relDist X y x + 2 * δ < relDist X y b) :
    relDist X a b ≤ 8 * δ + 1 := by
  by_contra! h
  let i : Fin (relDist X a b + 1) := ⟨4 * δ + 1, by omega⟩
  have hleft : relDist X a (ab i) = 4 * δ + 1 := geo_left X hab i
  have hright : relDist X (ab i) b = relDist X a b - (4 * δ + 1) := geo_right X hab i
  obtain ⟨ax, hax⟩ := geod_exists X hs a x
  obtain ⟨ay, hay⟩ := geod_exists X hs a y
  obtain ⟨by', hby⟩ := geod_exists X hs b y
  obtain ⟨yx, hyx⟩ := geod_exists X hs y x
  have nearB (j) (hj : relDist X (ab i) (by' j) ≤ 2 * δ) : False := by
    have := close_radial X hs hby j (hb i) hj
    have := relDist_symm X hs b (ab i)
    omega
  rcases ht a b y ab ay by' hab hay hby i with ⟨j, hj⟩ | ⟨j, hj⟩
  · rcases ht a y x ay ax yx hay hax hyx j with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hnear : relDist X (ab i) (ax k) ≤ 2 * δ := by
        have := relDist_triangle X hs (ab i) (ay j) (ax k)
        omega
      have := close_radial X hs hax k (ha i) hnear
      omega
    · have h₁ := relDist_triangle X hs (ab i) (ay j) (yx k)
      have h₂ := relDist_triangle X hs y (yx k) (ab i)
      have h₃ := geo_left X hyx k
      have h₄ := relDist_symm X hs (yx k) (ab i)
      have h₅ := hb i
      have hk' : k.val ≤ relDist X y x := by omega
      omega
  · exact nearB j (by omega)

private theorem projection_gap (hs : Function.Surjective (evalG X))
    {δ : ℕ} (ht : ThinAt X δ)
    {a b : G} {q : Fin (relDist X a b + 1) → G} (hq : Geod (relDist X) a b q)
    {x y : G} (i j : Fin (relDist X a b + 1))
    (hi : ∀ k, relDist X x (q i) ≤ relDist X x (q k))
    (hj : ∀ k, relDist X y (q j) ≤ relDist X y (q k))
    (hfarx : relDist X x y + 2 * δ < relDist X x (q i))
    (hfary : relDist X y x + 2 * δ < relDist X y (q j)) :
    relDist X (q i) (q j) ≤ 8 * δ + 1 := by
  have aux (x y : G) (i j : Fin (relDist X a b + 1)) (hij : i.val ≤ j.val)
      (hi : ∀ k, relDist X x (q i) ≤ relDist X x (q k))
      (hj : ∀ k, relDist X y (q j) ≤ relDist X y (q k))
      (hfar : relDist X y x + 2 * δ < relDist X y (q j)) :
      relDist X (q i) (q j) ≤ 8 * δ + 1 := by
    obtain ⟨p, hp, he⟩ := geo_trim X hq i j hij
    apply projection_gap_aux X hs ht hp _ _ hfar
    · intro k
      obtain ⟨z, hz⟩ := he k
      rw [hz]
      exact hi z
    · intro k
      obtain ⟨z, hz⟩ := he k
      rw [hz]
      exact hj z
  rcases le_total i.val j.val with h | h
  · exact aux x y i j h hi hj hfary
  · rw [relDist_symm X hs]
    exact aux y x j i h hj hi hfarx


set_option maxHeartbeats 800000 in
private theorem thin_stable_paths (hs : Function.Surjective (evalG X)) (ht : Thin X) :
    StablePaths X := by
  classical
  obtain ⟨δ, hthin⟩ := ht
  let D := 8 * δ + 1
  let S := 4 * D
  let R := S + 2 * δ + 1
  let H := 30 * R + 24
  have hD : D = 8 * δ + 1 := rfl
  have hS : S = 4 * D := rfl
  have hR : R = S + 2 * δ + 1 := rfl
  have hH : H = 30 * R + 24 := rfl
  refine ⟨3 * H + 1, fun n p q hLip hQuasi hq => ?_⟩
  have hmin (i : ℕ) : ∃ j, ∀ k, relDist X (p i) (q j) ≤ relDist X (p i) (q k) := by
    obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
      (fun j => relDist X (p i) (q j)) Finset.univ_nonempty
    exact ⟨j, fun k => hj k (Finset.mem_univ k)⟩
  choose π hπ using hmin
  let height (i : ℕ) := relDist X (p i) (q (π i))
  have hheight (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
      height i ≤ indexGap i j + height j :=
    (hπ i (π j)).trans ((relDist_triangle X hs _ _ _).trans
      (Nat.add_le_add_right (hLip i j hi hj) _))
  have zero₀ : height 0 = 0 := by
    have h := hπ 0 0
    rw [hq.1, relDist_self] at h
    exact Nat.eq_zero_of_le_zero h
  have zeroₙ : height n = 0 := by
    have h := hπ n (Fin.last _)
    rw [hq.2.1, relDist_self] at h
    exact Nat.eq_zero_of_le_zero h
  have chunk (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) (hij : i ≤ j)
      (hstep : j - i ≤ S) (hfi : R ≤ height i) (hfj : R ≤ height j) :
      relDist X (q (π i)) (q (π j)) ≤ D := by
    have hp := hLip i j hi hj
    dsimp only [indexGap] at hp
    have hp' : relDist X (p i) (p j) ≤ S := by omega
    refine projection_gap X hs hthin hq (π i) (π j) (hπ i) (hπ j) ?_ ?_
    · change relDist X (p i) (p j) + 2 * δ < height i
      omega
    · change relDist X (p j) (p i) + 2 * δ < height j
      rw [relDist_symm X hs (p j) (p i)]
      omega
  have walk (L i : ℕ) (hi : i + L ≤ n)
      (hout : ∀ j, i ≤ j → j ≤ i + L → R ≤ height j) :
      4 * relDist X (q (π i)) (q (π (i + L))) ≤ L + 4 * D := by
    induction L using Nat.strong_induction_on generalizing i with
    | h L ih =>
      by_cases hLS : L ≤ S
      · have h := chunk i (i + L) (by omega) hi (by omega) (by omega)
          (hout i le_rfl (by omega)) (hout (i + L) (by omega) le_rfl)
        omega
      · have h := chunk i (i + S) (by omega) (by omega) (by omega) (by omega)
          (hout i le_rfl (by omega)) (hout (i + S) (by omega) (by omega))
        have ht' : i + S + (L - S) = i + L := by omega
        have htail := ih (L - S) (by omega) (i + S) (by omega)
          (fun j hji hjL => hout j (by omega) (by omega))
        rw [ht'] at htail
        have htri := relDist_triangle X hs (q (π i)) (q (π (i + S))) (q (π (i + L)))
        omega
  have hnear (t : ℕ) (htn : t ≤ n) : height t ≤ H := by
    by_cases htR : height t ≤ R
    · omega
    let i := Nat.findGreatest (fun j => height j ≤ R) t
    have hi : i ≤ t := Nat.findGreatest_le _
    have hiR : height i ≤ R :=
      Nat.findGreatest_spec (P := fun j => height j ≤ R) (Nat.zero_le t) (by rw [zero₀]; omega)
    have hex : ∃ j, t ≤ j ∧ j ≤ n ∧ height j ≤ R :=
      ⟨n, htn, le_rfl, by rw [zeroₙ]; omega⟩
    let j := Nat.find hex
    have hspec : t ≤ j ∧ j ≤ n ∧ height j ≤ R := Nat.find_spec hex
    obtain ⟨hjt, hjn, hjR⟩ := hspec
    have hit' : i < t := by
      by_contra! h
      have hit : i = t := le_antisymm hi h
      exact htR (hit ▸ hiR)
    have hjt' : t < j := by
      by_contra! h
      have hjt'' : j = t := le_antisymm h hjt
      exact htR (hjt'' ▸ hjR)
    have hbetween (k : ℕ) (hik : i < k) (hkj : k < j) : R < height k := by
      by_contra! h
      rcases le_total k t with hkt | htk
      · have := Nat.le_findGreatest (P := fun z => height z ≤ R) hkt h
        omega
      · have := Nat.find_min' hex ⟨htk, by omega, h⟩
        omega
    have hiR' : R ≤ height i := by
      have h := hbetween (i + 1) (by omega) (by omega)
      have h' := hheight (i + 1) i (by omega) (by omega)
      dsimp only [indexGap] at h'
      omega
    have hjR' : R ≤ height j := by
      have h := hbetween (j - 1) (by omega) (by omega)
      have h' := hheight (j - 1) j (by omega) hjn
      dsimp only [indexGap] at h'
      omega
    have hij' : i + (j - i) = j := by omega
    have hproj := walk (j - i) i (by omega) (fun k hki hkj => by
      rcases eq_or_lt_of_le hki with rfl | hki
      · exact hiR'
      rcases eq_or_lt_of_le (hkj.trans_eq hij') with rfl | hkj
      · exact hjR'
      exact (hbetween k hki hkj).le)
    rw [hij'] at hproj
    have hb₁ := relDist_triangle X hs (p i) (q (π i)) (p j)
    have hb₂ := relDist_triangle X hs (q (π i)) (q (π j)) (p j)
    have hb₃ := relDist_symm X hs (q (π j)) (p j)
    change relDist X (p i) (p j) ≤ height i + _ at hb₁
    rw [hb₃] at hb₂
    change relDist X (q (π i)) (p j) ≤ _ + height j at hb₂
    have hQ := hQuasi i j (by omega) hjn
    have hT := hheight t i htn (by omega)
    dsimp only [indexGap] at hQ hT
    omega
  constructor
  · exact fun i hi => ⟨π i, (hnear i hi).trans (by omega)⟩
  · intro k
    have hf : (π n).val = relDist X (p 0) (p n) := by
      have hh := geo_right X hq (π n)
      rw [relDist_symm X hs (q (π n)) (p n)] at hh
      change height n = _ at hh
      have : (π n).val ≤ relDist X (p 0) (p n) := by omega
      omega
    have hπ₀ : (π 0).val = 0 := by
      have hh := geo_left X hq (π 0)
      change height 0 = _ at hh
      omega
    have hex : ∃ i, i ≤ n ∧ k.val ≤ (π i).val := ⟨n, le_rfl, by omega⟩
    let i := Nat.find hex
    have hspec : i ≤ n ∧ k.val ≤ (π i).val := Nat.find_spec hex
    obtain ⟨hin, hik⟩ := hspec
    have hdist : relDist X (q k) (q (π i)) ≤ 2 * H + 1 := by
      by_cases h0 : i = 0
      · have hh : (π i).val = 0 := by simpa only [h0] using hπ₀
        rw [hq.2.2]
        omega
      have hprev : (π (i - 1)).val < k.val := by
        by_contra! h
        have hmin : i ≤ i - 1 := Nat.find_min' hex ⟨by omega, h⟩
        omega
      have h₁ := relDist_triangle X hs (q (π (i - 1))) (p (i - 1)) (q (π i))
      have h₂ := relDist_triangle X hs (p (i - 1)) (p i) (q (π i))
      have h₃ := hLip (i - 1) i (by omega) hin
      have h₄ := hnear (i - 1) (by omega)
      have h₅ := hnear i hin
      rw [relDist_symm X hs (q (π (i - 1))) (p (i - 1))] at h₁
      change relDist X (q (π (i - 1))) (q (π i)) ≤ height (i - 1) + _ at h₁
      change relDist X (p (i - 1)) (q (π i)) ≤ _ + height i at h₂
      rw [hq.2.2] at h₁ ⊢
      dsimp only [indexGap] at h₃
      omega
    refine ⟨i, hin, (relDist_triangle X hs (q k) (q (π i)) (p i)).trans ?_⟩
    rw [relDist_symm X hs (q (π i)) (p i)]
    change relDist X (q k) (q (π i)) + height i ≤ 3 * H + 1
    have := hnear i hin
    omega


end OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro A G inst X hs ht
  exact OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2.thin_stable_paths X hs ht
