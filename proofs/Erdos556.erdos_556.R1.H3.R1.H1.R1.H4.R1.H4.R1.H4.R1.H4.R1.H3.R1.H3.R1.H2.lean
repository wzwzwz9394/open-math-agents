import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1

/-!
# Proof of `Erdos556.erdos_556.R1.H3.R1.H1.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H3.R1.H2`

Unified Bridge-Arc Recipe & Chord-Kill Engine (`SingleCycleChordKillMicro`) covering:
1. `singleVertexCKVal` (`5 <= m <= 9`, `d ∈ {1, 2}`): 18 pairwise entries + 2 unit-kill orbits
   (`SV(6,1,2)` and `SV(7,1,2)`), with fallback to `eCSharp m d`.
2. `edgeCKVal` (`5 <= m <= 8`, `d = 1`): all 13 exact external-edge chord-kill entries
   (including 4 impossible `= 0` entries), with fallback to `eCSharp m 1`.
3. `crossGhlmCKVal` (`6 <= m <= 9`, `delta ∈ {3, 4}`, `d = 1`): all 9 exact cross-GHLM
   chord-kill entries across all valid `l0`, with fallback to `eCSharp m 1`.
-/

namespace Erdos556EvenH4R1H3R1H3R1H2

open SimpleGraph Finset
open scoped Classical

/- ### Section 1: Core Cycle Embedding & `C_{2L}` Path Verification -/

private lemma fin_sub_one_eq_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (u v : Fin n)
    (h : u - v = (1 : Fin n)) : v = u - 1 := by
  have h1 : (v : Fin n) = u - (u - v) := by abel
  rw [h1, h]

private lemma fin_sub_one_eq_add_one' {n : ℕ} [NeZero n] (hn : 2 ≤ n) (u v : Fin n)
    (h : v - u = (1 : Fin n)) : v = u + 1 := by
  have h1 : (v : Fin n) = u + (v - u) := by abel
  rw [h1, h]

private lemma cycleGraph_of_seq {V : Type*} {G : SimpleGraph V} {k : ℕ} [NeZero (2 * k)] (hk : 2 ≤ k)
    (f : Fin (2 * k) → V) (hinj : Function.Injective f)
    (hstep : ∀ i : Fin (2 * k), G.Adj (f i) (f (i + 1))) :
    cycleGraph (2 * k) ⊑ G := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 * k = n + 2 := ⟨2 * k - 2, by omega⟩
  let e : Fin (n + 2) ≃ Fin (2 * k) := finCongr hn.symm
  let g : Fin (n + 2) → V := fun i => f (e i)
  have hg_inj : Function.Injective g := hinj.comp e.injective
  have hg_step : ∀ i : Fin (n + 2), G.Adj (g i) (g (i + 1)) := by
    intro i
    have he1 : e (i + 1) = e i + 1 := by
      apply Fin.ext
      have h1 : (i + 1).val = (i.val + 1) % (n + 2) := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n + 2)]
      have h2 : (e i + 1).val = ((e i).val + 1) % (2 * k) := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * k)]
      simp only [e, finCongr_apply, Fin.val_cast] at h2 ⊢
      rw [h1, h2, hn]
    dsimp only [g]; rw [he1]; exact hstep (e i)
  have hcopy : cycleGraph (n + 2) ⊑ G := by
    refine ⟨⟨⟨g, ?_⟩, hg_inj⟩⟩
    intro u v huv
    rw [SimpleGraph.cycleGraph_adj] at huv
    rcases huv with h | h
    · have hu : u = v + 1 := fin_sub_one_eq_add_one' (by omega : 2 ≤ n + 2) v u h
      rw [hu]; exact (hg_step v).symm
    · have hv : v = u + 1 := fin_sub_one_eq_add_one' (by omega : 2 ≤ n + 2) u v h
      rw [hv]; exact hg_step u
  rwa [hn]

private def noDupNat : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && noDupNat xs

private lemma noDupNat_nodup (l : List ℕ) (h : noDupNat l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [noDupNat, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
    intro hmem
    have : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [this] at h; cases h.1

private def vertC (L u : ℕ) (hu : u < 2 * L) : Fin L ⊕ Fin L :=
  if u % 2 = 0 then Sum.inl ⟨u / 2, by omega⟩ else Sum.inr ⟨u / 2, by omega⟩

private lemma vertC_inj (L u1 u2 : ℕ) (h1 : u1 < 2 * L) (h2 : u2 < 2 * L)
    (heq : vertC L u1 h1 = vertC L u2 h2) : u1 = u2 := by
  unfold vertC at heq
  split_ifs at heq <;> simp at heq <;> omega

private lemma vertC_inl (L x : ℕ) (hx : x < L) :
    vertC L (2 * x) (by omega) = Sum.inl ⟨x, hx⟩ := by
  unfold vertC
  have h1 : (2 * x) % 2 = 0 := by omega
  have h2 : (2 * x) / 2 = x := by omega
  simp [h1, h2]

private lemma vertC_inr (L y : ℕ) (hy : y < L) :
    vertC L (2 * y + 1) (by omega) = Sum.inr ⟨y, hy⟩ := by
  unfold vertC
  have h1 : ¬ ((2 * y + 1) % 2 = 0) := by omega
  have h2 : (2 * y + 1) / 2 = y := by omega
  simp [h1, h2]

private def isStepC (twoL : ℕ) (chords : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  ((u + 1) % twoL == v) || ((v + 1) % twoL == u) ||
  chords.any fun c => (c.1 == u && c.2 == v) || (c.1 == v && c.2 == u)

private def validClosedC (twoL len : ℕ) (chords : List (ℕ × ℕ)) (vs : List ℕ) : Bool :=
  vs.length == len &&
  vs.all (fun u => u < twoL) &&
  noDupNat vs &&
  (List.range len).all fun i =>
    isStepC twoL chords (vs.getD i 0) (vs.getD ((i + 1) % len) 0)

private def validPathC (twoL len s e : ℕ) (chords : List (ℕ × ℕ)) (vs : List ℕ) : Bool :=
  vs.length == len + 1 &&
  vs.head? == some s &&
  vs.getLast? == some e &&
  vs.all (fun u => u < twoL) &&
  noDupNat vs &&
  (List.range len).all fun i =>
    isStepC twoL chords (vs.getD i 0) (vs.getD (i + 1) 0)

private lemma isStepC_adj {V : Type*} {L : ℕ} (hL : 2 ≤ L)
    (G : SimpleGraph V) (emb : Fin L ⊕ Fin L → V)
    (hc1 : ∀ i : Fin L, G.Adj (emb (Sum.inl i)) (emb (Sum.inr i)))
    (hc2 : ∀ i : Fin L, G.Adj (emb (Sum.inr i)) (emb (Sum.inl ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)))
    (chords : List (ℕ × ℕ))
    (hch : ∀ c ∈ chords, ∃ (h1 : c.1 < 2 * L) (h2 : c.2 < 2 * L),
      G.Adj (emb (vertC L c.1 h1)) (emb (vertC L c.2 h2)))
    (u v : ℕ) (hu : u < 2 * L) (hv : v < 2 * L)
    (hstep : isStepC (2 * L) chords u v = true) :
    G.Adj (emb (vertC L u hu)) (emb (vertC L v hv)) := by
  have hdir : ∀ a b : ℕ, (ha : a < 2 * L) → (hb : b < 2 * L) → (a + 1) % (2 * L) = b →
      G.Adj (emb (vertC L a ha)) (emb (vertC L b hb)) := by
    intro a b ha hb hab
    unfold vertC
    by_cases he : a % 2 = 0
    · have hb_eq : b = a + 1 := by
        have hlt : a + 1 < 2 * L := by omega
        rw [Nat.mod_eq_of_lt hlt] at hab; exact hab.symm
      have hbo : ¬ (b % 2 = 0) := by omega
      have hdiv : b / 2 = a / 2 := by omega
      simp only [he, ↓reduceIte, hbo]
      simpa only [hdiv] using hc1 ⟨a / 2, by omega⟩
    · have hbe : b % 2 = 0 := by
        by_cases hlast : a + 1 < 2 * L
        · rw [Nat.mod_eq_of_lt hlast] at hab; omega
        · have : a + 1 = 2 * L := by omega
          rw [this, Nat.mod_self] at hab; omega
      have hdiv : b / 2 = (a / 2 + 1) % L := by
        by_cases hlast : a + 1 < 2 * L
        · rw [Nat.mod_eq_of_lt hlast] at hab
          have : a / 2 + 1 < L := by omega
          rw [Nat.mod_eq_of_lt this]; omega
        · have : a + 1 = 2 * L := by omega
          rw [this, Nat.mod_self] at hab
          have : a / 2 + 1 = L := by omega
          rw [this, Nat.mod_self]; omega
      simp only [he, ↓reduceIte, hbe]
      simpa only [hdiv] using hc2 ⟨a / 2, by omega⟩
  unfold isStepC at hstep
  simp only [Bool.or_eq_true, beq_iff_eq] at hstep
  rcases hstep with (hab | hba) | hex
  · exact hdir u v hu hv hab
  · exact (hdir v u hv hu hba).symm
  · rw [List.any_eq_true] at hex
    obtain ⟨c, hcmem, hmatch⟩ := hex
    obtain ⟨hc1', hc2', headj⟩ := hch c hcmem
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · convert headj using 1 <;> simp only [h1, h2]
    · convert headj.symm using 1 <;> simp only [h1, h2]

private lemma validClosedC_sound {V : Type*} {k L : ℕ} (hk : 2 ≤ k) (hL : 2 ≤ L)
    (G : SimpleGraph V) (emb : Fin L ⊕ Fin L → V) (hemb : Function.Injective emb)
    (hc1 : ∀ i : Fin L, G.Adj (emb (Sum.inl i)) (emb (Sum.inr i)))
    (hc2 : ∀ i : Fin L, G.Adj (emb (Sum.inr i)) (emb (Sum.inl ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)))
    (chords : List (ℕ × ℕ))
    (hch : ∀ c ∈ chords, ∃ (h1 : c.1 < 2 * L) (h2 : c.2 < 2 * L),
      G.Adj (emb (vertC L c.1 h1)) (emb (vertC L c.2 h2)))
    (vs : List ℕ) (hv : validClosedC (2 * L) (2 * k) chords vs = true) :
    cycleGraph (2 * k) ⊑ G := by
  unfold validClosedC at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  rcases hv with ⟨⟨⟨hlen, hall⟩, hnd⟩, hsteps⟩
  rw [List.all_eq_true] at hall hsteps
  have hnodup : vs.Nodup := noDupNat_nodup vs hnd
  have hget_lt : ∀ i : Fin (2 * k), vs.getD i.val 0 < 2 * L := by
    intro i; have hi : i.val < vs.length := by omega
    rw [List.getD_eq_getElem _ _ hi]
    exact decide_eq_true_eq.mp (hall _ (List.getElem_mem hi))
  haveI : NeZero (2 * k) := ⟨by omega⟩
  refine cycleGraph_of_seq hk (fun i : Fin (2 * k) => emb (vertC L (vs.getD i.val 0) (hget_lt i))) ?_ ?_
  · intro i j hij
    have hvc := hemb hij
    have heq := vertC_inj L _ _ (hget_lt i) (hget_lt j) hvc
    have hi : i.val < vs.length := by omega
    have hj : j.val < vs.length := by omega
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at heq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq)
  · intro i
    have hs := hsteps i.val (List.mem_range.mpr i.isLt)
    have hsucc : (i + 1).val = (i.val + 1) % (2 * k) := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * k)]
    have hgn : vs.getD (i + 1).val 0 = vs.getD ((i.val + 1) % (2 * k)) 0 := by rw [hsucc]
    exact isStepC_adj hL G emb hc1 hc2 chords hch _ _ (hget_lt i) (hget_lt (i + 1)) (by rwa [hgn])

private lemma validPathC_sound_one_ext {V : Type*} {k L s e : ℕ} (hk : 2 ≤ k) (hL : 2 ≤ L)
    (hs_lt : s < 2 * L) (he_lt : e < 2 * L)
    (G : SimpleGraph V) (emb : Fin L ⊕ Fin L → V) (hemb : Function.Injective emb)
    (hc1 : ∀ i : Fin L, G.Adj (emb (Sum.inl i)) (emb (Sum.inr i)))
    (hc2 : ∀ i : Fin L, G.Adj (emb (Sum.inr i)) (emb (Sum.inl ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)))
    (chords : List (ℕ × ℕ))
    (hch : ∀ c ∈ chords, ∃ (h1 : c.1 < 2 * L) (h2 : c.2 < 2 * L),
      G.Adj (emb (vertC L c.1 h1)) (emb (vertC L c.2 h2)))
    (u_ext : V) (hu_out : ∀ z, emb z ≠ u_ext)
    (h_us : G.Adj u_ext (emb (vertC L s hs_lt)))
    (h_ue : G.Adj u_ext (emb (vertC L e he_lt)))
    (vs : List ℕ) (hv : validPathC (2 * L) (2 * k - 2) s e chords vs = true) :
    cycleGraph (2 * k) ⊑ G := by
  unfold validPathC at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨hlen, hhead⟩, hlast⟩, hall⟩, hnd⟩, hsteps⟩
  rw [List.all_eq_true] at hall hsteps
  have hnodup : vs.Nodup := noDupNat_nodup vs hnd
  have hget_lt : ∀ j : ℕ, j < 2 * k - 1 → vs.getD j 0 < 2 * L := by
    intro j hj; have hjl : j < vs.length := by omega
    rw [List.getD_eq_getElem _ _ hjl]
    exact decide_eq_true_eq.mp (hall _ (List.getElem_mem hjl))
  have hvs0 : vs.getD 0 0 = s := by
    cases vs with
    | nil => simp at hlen
    | cons a tl => simp at hhead; simp [hhead]
  have hvslast : vs.getD (2 * k - 2) 0 = e := by
    have hne : vs ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen
    rw [List.getLast?_eq_some_getLast hne] at hlast
    have hgl : vs.getLast hne = e := Option.some.inj hlast
    rw [List.getLast_eq_getElem] at hgl
    have hi : 2 * k - 2 < vs.length := by omega
    rw [List.getD_eq_getElem _ _ hi]
    convert hgl using 2; omega
  let f : Fin (2 * k) → V := fun i =>
    if h0 : i.val = 0 then u_ext
    else emb (vertC L (vs.getD (i.val - 1) 0) (hget_lt (i.val - 1) (by omega)))
  haveI : NeZero (2 * k) := ⟨by omega⟩
  refine cycleGraph_of_seq hk f ?_ ?_
  · intro i j hij
    dsimp only [f] at hij
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · exact Fin.ext (by omega)
    · simp only [hi0, hj0, ↓reduceDIte] at hij
      exact False.elim (hu_out _ hij.symm)
    · simp only [hi0, hj0, ↓reduceDIte] at hij
      exact False.elim (hu_out _ hij)
    · simp only [hi0, hj0, ↓reduceDIte] at hij
      have hvc := hemb hij
      have heq := vertC_inj L _ _ _ _ hvc
      have hi' : i.val - 1 < vs.length := by omega
      have hj' : j.val - 1 < vs.length := by omega
      rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at heq
      have hsub := (List.Nodup.getElem_inj_iff hnodup).mp heq
      exact Fin.ext (by omega)
  · intro i
    have hsucc : (i + 1).val = (i.val + 1) % (2 * k) := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * k)]
    by_cases hi0 : i.val = 0
    · have h1v : (i + 1).val = 1 := by rw [hsucc, hi0]; exact Nat.mod_eq_of_lt (by omega)
      have h1ne : (i + 1).val ≠ 0 := by omega
      dsimp only [f]
      simp only [hi0, h1ne, ↓reduceDIte, h1v, Nat.sub_self]
      have hvc : vertC L (vs.getD 0 0) (hget_lt 0 (by omega)) = vertC L s hs_lt := by
        simp only [hvs0]
      rw [hvc]; exact h_us
    · by_cases hlast_i : i.val = 2 * k - 1
      · have h0v : (i + 1).val = 0 := by
          rw [hsucc, hlast_i]
          have : 2 * k - 1 + 1 = 2 * k := by omega
          rw [this, Nat.mod_self]
        dsimp only [f]
        simp only [hi0, h0v, ↓reduceDIte]
        have hsub : i.val - 1 = 2 * k - 2 := by omega
        have hvc : vertC L (vs.getD (i.val - 1) 0) (hget_lt (i.val - 1) (by omega)) = vertC L e he_lt := by
          simp only [hsub, hvslast]
        rw [hvc]; exact h_ue.symm
      · have h1v : (i + 1).val = i.val + 1 := by
          rw [hsucc]; exact Nat.mod_eq_of_lt (by omega)
        have h1ne : (i + 1).val ≠ 0 := by omega
        dsimp only [f]
        simp only [hi0, h1ne, ↓reduceDIte]
        have hsub1 : (i + 1).val - 1 = (i.val - 1) + 1 := by omega
        have hs := hsteps (i.val - 1) (List.mem_range.mpr (by omega))
        exact isStepC_adj hL G emb hc1 hc2 chords hch _ _
          (hget_lt (i.val - 1) (by omega)) (hget_lt ((i + 1).val - 1) (by omega)) (by rwa [hsub1])

private lemma validPathC_sound_rl {V : Type*} {k L ell s e : ℕ} (hk : 2 ≤ k) (hL : 2 ≤ L)
    (hell : 1 ≤ ell) (hneed : 1 ≤ 2 * k - (2 * ell + 1))
    (hs_lt : s < 2 * L) (he_lt : e < 2 * L)
    (G : SimpleGraph V) (emb : Fin L ⊕ Fin L → V) (hemb : Function.Injective emb)
    (hc1 : ∀ i : Fin L, G.Adj (emb (Sum.inl i)) (emb (Sum.inr i)))
    (hc2 : ∀ i : Fin L, G.Adj (emb (Sum.inr i)) (emb (Sum.inl ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)))
    (chords : List (ℕ × ℕ))
    (hch : ∀ c ∈ chords, ∃ (h1 : c.1 < 2 * L) (h2 : c.2 < 2 * L),
      G.Adj (emb (vertC L c.1 h1)) (emb (vertC L c.2 h2)))
    (u_ext v_ext : V) (P : G.Walk u_ext v_ext)
    (hP_path : P.IsPath) (hP_len : P.length = 2 * ell - 1)
    (hP_out : ∀ z ∈ P.support, ∀ w, emb w ≠ z)
    (h_us : G.Adj u_ext (emb (vertC L s hs_lt)))
    (h_ve : G.Adj (emb (vertC L e he_lt)) v_ext)
    (vs : List ℕ) (hv : validPathC (2 * L) (2 * k - (2 * ell + 1)) s e chords vs = true) :
    cycleGraph (2 * k) ⊑ G := by
  unfold validPathC at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨hlen, hhead⟩, hlast⟩, hall⟩, hnd⟩, hsteps⟩
  rw [List.all_eq_true] at hall hsteps
  have hnodup : vs.Nodup := noDupNat_nodup vs hnd
  let M := 2 * k - 2 * ell
  have hM_len : vs.length = M := by omega
  have hM_ge2 : 2 ≤ M := by omega
  have hget_lt : ∀ j : ℕ, j < M → vs.getD j 0 < 2 * L := by
    intro j hj; have hjl : j < vs.length := by omega
    rw [List.getD_eq_getElem _ _ hjl]
    exact decide_eq_true_eq.mp (hall _ (List.getElem_mem hjl))
  have hvs0 : vs.getD 0 0 = s := by
    cases vs with
    | nil => simp at hM_len; omega
    | cons a tl => simp at hhead; simp [hhead]
  have hvslast : vs.getD (M - 1) 0 = e := by
    have hne : vs ≠ [] := by
      intro h; rw [h] at hM_len; simp at hM_len; omega
    rw [List.getLast?_eq_some_getLast hne] at hlast
    have hgl : vs.getLast hne = e := Option.some.inj hlast
    rw [List.getLast_eq_getElem] at hgl
    have hi : M - 1 < vs.length := by omega
    rw [List.getD_eq_getElem _ _ hi]
    convert hgl using 2; omega
  let Q : G.Walk v_ext u_ext := P.reverse
  have hQ_len : Q.length = 2 * ell - 1 := by simp [Q, hP_len]
  have hQ_sup_len : Q.support.length = 2 * ell := by
    rw [SimpleGraph.Walk.length_support, hQ_len]; omega
  have hQ_nodup : Q.support.Nodup := by
    rw [SimpleGraph.Walk.support_reverse]
    exact List.nodup_reverse.mpr hP_path.support_nodup
  have hQ_out : ∀ z ∈ Q.support, ∀ w, emb w ≠ z := by
    intro z hz
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
    exact hP_out z hz
  let f : Fin (2 * k) → V := fun i =>
    if hi : i.val < M then emb (vertC L (vs.getD i.val 0) (hget_lt i.val hi))
    else Q.getVert (i.val - M)
  have hQ_gv_mem : ∀ j : ℕ, j < 2 * ell → Q.getVert j ∈ Q.support := by
    intro j _
    exact SimpleGraph.Walk.getVert_mem_support Q j
  have hQ_gv_inj : ∀ j1 j2 : ℕ, j1 < 2 * ell → j2 < 2 * ell →
      Q.getVert j1 = Q.getVert j2 → j1 = j2 := by
    intro j1 j2 hj1 hj2 heq
    have h1 : Q.getVert j1 = Q.support[j1]'(by omega) := by
      rw [SimpleGraph.Walk.getVert_eq_support_getElem Q (by omega)]
    have h2 : Q.getVert j2 = Q.support[j2]'(by omega) := by
      rw [SimpleGraph.Walk.getVert_eq_support_getElem Q (by omega)]
    rw [h1, h2] at heq
    exact (List.Nodup.getElem_inj_iff hQ_nodup).mp heq
  haveI : NeZero (2 * k) := ⟨by omega⟩
  refine cycleGraph_of_seq hk f ?_ ?_
  · intro i j hij
    dsimp only [f] at hij
    by_cases hi : i.val < M <;> by_cases hj : j.val < M
    · simp only [hi, hj, ↓reduceDIte] at hij
      have hvc := hemb hij
      have heq := vertC_inj L _ _ _ _ hvc
      have hi' : i.val < vs.length := by omega
      have hj' : j.val < vs.length := by omega
      rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at heq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq)
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact False.elim (hQ_out _ (hQ_gv_mem (j.val - M) (by omega)) _ hij)
    · simp only [hi, hj, ↓reduceDIte] at hij
      exact False.elim (hQ_out _ (hQ_gv_mem (i.val - M) (by omega)) _ hij.symm)
    · simp only [hi, hj, ↓reduceDIte] at hij
      have hsub := hQ_gv_inj (i.val - M) (j.val - M) (by omega) (by omega) hij
      exact Fin.ext (by omega)
  · intro i
    have hsucc : (i + 1).val = (i.val + 1) % (2 * k) := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * k)]
    by_cases h1 : i.val + 1 < M
    · have hi : i.val < M := by omega
      have h1v : (i + 1).val = i.val + 1 := by rw [hsucc]; exact Nat.mod_eq_of_lt (by omega)
      have hi1 : (i + 1).val < M := by omega
      dsimp only [f]; simp only [hi, hi1, ↓reduceDIte]
      have hget1 : vs.getD (i + 1).val 0 = vs.getD (i.val + 1) 0 := by rw [h1v]
      have hvc : vertC L (vs.getD (i + 1).val 0) (hget_lt (i + 1).val hi1) =
          vertC L (vs.getD (i.val + 1) 0) (hget_lt (i.val + 1) h1) := by
        simp only [hget1]
      rw [hvc]
      have hs := hsteps i.val (List.mem_range.mpr (by omega))
      exact isStepC_adj hL G emb hc1 hc2 chords hch _ _ (hget_lt i.val hi) (hget_lt (i.val + 1) h1) hs
    · by_cases h2 : i.val = M - 1
      · have hi : i.val < M := by omega
        have h1v : (i + 1).val = M := by rw [hsucc, h2]; rw [show M - 1 + 1 = M by omega]; exact Nat.mod_eq_of_lt (by omega)
        have hi1 : ¬ ((i + 1).val < M) := by omega
        dsimp only [f]; simp only [hi, hi1, ↓reduceDIte]
        have hq0 : Q.getVert ((i + 1).val - M) = v_ext := by
          rw [h1v, Nat.sub_self, SimpleGraph.Walk.getVert_zero]
        rw [hq0]
        have hvc : vertC L (vs.getD i.val 0) (hget_lt i.val hi) = vertC L e he_lt := by
          simp only [h2, hvslast]
        rw [hvc]; exact h_ve
      · by_cases h3 : i.val = 2 * k - 1
        · have hi : ¬ (i.val < M) := by omega
          have h0v : (i + 1).val = 0 := by
            rw [hsucc, h3, show 2 * k - 1 + 1 = 2 * k by omega, Nat.mod_self]
          have hi1 : (i + 1).val < M := by omega
          dsimp only [f]; simp only [hi, hi1, ↓reduceDIte]
          have hql : i.val - M = Q.length := by dsimp only [M]; rw [hQ_len]; omega
          rw [hql, SimpleGraph.Walk.getVert_length]
          have hvc : vertC L (vs.getD (i + 1).val 0) (hget_lt (i + 1).val hi1) = vertC L s hs_lt := by
            simp only [h0v, hvs0]
          rw [hvc]; exact h_us
        · have hi : ¬ (i.val < M) := by omega
          have h1v : (i + 1).val = i.val + 1 := by rw [hsucc]; exact Nat.mod_eq_of_lt (by omega)
          have hi1 : ¬ ((i + 1).val < M) := by omega
          dsimp only [f]; simp only [hi, hi1, ↓reduceDIte]
          have hsub : (i + 1).val - M = (i.val - M) + 1 := by omega
          rw [hsub]
          exact Q.adj_getVert_succ (by dsimp only [M]; rw [hQ_len]; omega)

/- ### Section 2: Bitpacked Arc-Recipe Decoder & Zero-Chord RL Checker -/

private def arcAux (twoL step e : ℕ) : ℕ → ℕ → List ℕ
  | 0, cur => [cur]
  | fuel + 1, cur =>
    if cur == e then [cur]
    else cur :: arcAux twoL step e fuel ((cur + step) % twoL)

private def arcC (twoL s e : ℕ) (rev : Bool) : List ℕ :=
  arcAux twoL (if rev then twoL - 1 else 1) e twoL s

private def buildPathC (twoL : ℕ) (chords : List (ℕ × ℕ)) (s e mode dirs : ℕ) : List ℕ :=
  let nch := mode &&& 3
  let idx := (mode >>> 2) &&& 1
  let o1 := ((mode >>> 3) &&& 1) == 1
  let o2 := ((mode >>> 4) &&& 1) == 1
  let d1 := (dirs &&& 1) == 1
  let d2 := ((dirs >>> 1) &&& 1) == 1
  let d3 := ((dirs >>> 2) &&& 1) == 1
  if nch == 0 then arcC twoL s e d1
  else if nch == 1 then
    if idx < chords.length then
      let c := chords.getD idx (0, 0)
      let p := if o1 then (c.2, c.1) else c
      arcC twoL s p.1 d1 ++ arcC twoL p.2 e d2
    else []
  else
    if 2 ≤ chords.length then
      let c1 := if idx == 1 then chords.getD 1 (0, 0) else chords.getD 0 (0, 0)
      let c2 := if idx == 1 then chords.getD 0 (0, 0) else chords.getD 1 (0, 0)
      let p1 := if o1 then (c1.2, c1.1) else c1
      let p2 := if o2 then (c2.2, c2.1) else c2
      arcC twoL s p1.1 d1 ++ arcC twoL p1.2 p2.1 d2 ++ arcC twoL p2.2 e d3
    else []

private def buildClosedC (twoL : ℕ) (chords : List (ℕ × ℕ)) (mode dirs : ℕ) : List ℕ :=
  let nch := mode &&& 3
  let idx := (mode >>> 2) &&& 1
  let o1 := ((mode >>> 3) &&& 1) == 1
  let o2 := ((mode >>> 4) &&& 1) == 1
  let d1 := (dirs &&& 1) == 1
  let d2 := ((dirs >>> 1) &&& 1) == 1
  if nch == 1 then
    if idx < chords.length then
      let c := chords.getD idx (0, 0)
      let p := if o1 then (c.2, c.1) else c
      arcC twoL p.1 p.2 d1
    else []
  else if nch == 2 then
    if 2 ≤ chords.length then
      let c1 := chords.getD 0 (0, 0)
      let c2 := chords.getD 1 (0, 0)
      let p1 := if o1 then (c1.2, c1.1) else c1
      let p2 := if o2 then (c2.2, c2.1) else c2
      arcC twoL p1.2 p2.1 d1 ++ arcC twoL p2.2 p1.1 d2
    else []
  else []

private def checkRecipe (m d : ℕ) (S T E_ell : List ℕ) (chords : List (ℕ × ℕ)) (r : ℕ) : Bool :=
  let twoL := 2 * (m + d)
  let kind := r &&& 3
  let dk := (r >>> 2) &&& 1
  let e1 := (r >>> 3) &&& 15
  let e2 := (r >>> 7) &&& 15
  let ell := (r >>> 11) &&& 15
  let mode := (r >>> 15) &&& 31
  let dirs := (r >>> 20) &&& 7
  if !(dk < d) then false
  else
    let k := m + dk
    if kind == 0 then
      validClosedC twoL (2 * k) chords (buildClosedC twoL chords mode dirs)
    else if kind == 1 then
      decide (e1 ≠ e2) && S.contains e1 && S.contains e2 &&
      validPathC twoL (2 * k - 2) (2 * e1 + 1) (2 * e2 + 1) chords
        (buildPathC twoL chords (2 * e1 + 1) (2 * e2 + 1) mode dirs)
    else if kind == 2 then
      decide (e1 ≠ e2) && T.contains e1 && T.contains e2 &&
      validPathC twoL (2 * k - 2) (2 * e1) (2 * e2) chords
        (buildPathC twoL chords (2 * e1) (2 * e2) mode dirs)
    else
      S.contains e1 && T.contains e2 && E_ell.contains ell &&
      decide (1 ≤ ell) && decide (1 ≤ 2 * k - (2 * ell + 1)) &&
      validPathC twoL (2 * k - (2 * ell + 1)) (2 * e1 + 1) (2 * e2) chords
        (buildPathC twoL chords (2 * e1 + 1) (2 * e2) mode dirs)

private def hasZeroChordRL (m d : ℕ) (S T E_ell : List ℕ) : Bool :=
  let twoL := 2 * (m + d)
  S.any fun y => T.any fun x => E_ell.any fun ell =>
    (List.range d).any fun dk =>
      let k := m + dk
      decide (1 ≤ ell) && decide (1 ≤ 2 * k - (2 * ell + 1)) &&
      (validPathC twoL (2 * k - (2 * ell + 1)) (2 * y + 1) (2 * x) [] (arcC twoL (2 * y + 1) (2 * x) false) ||
       validPathC twoL (2 * k - (2 * ell + 1)) (2 * y + 1) (2 * x) [] (arcC twoL (2 * y + 1) (2 * x) true))

private lemma checkRecipe_sound {V : Type*} {m d : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (G : SimpleGraph V) (emb : Fin (m + d) ⊕ Fin (m + d) → V) (hemb : Function.Injective emb)
    (hc1 : ∀ i : Fin (m + d), G.Adj (emb (Sum.inl i)) (emb (Sum.inr i)))
    (hc2 : ∀ i : Fin (m + d), G.Adj (emb (Sum.inr i))
      (emb (Sum.inl ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by omega)⟩)))
    (hno : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cycleGraph (2 * k) ⊑ G))
    (S T E_ell : List ℕ)
    (hS : ∀ y ∈ S, ∃ (hy : y < m + d), ∃ u : V, (∀ w, emb w ≠ u) ∧ G.Adj u (emb (Sum.inr ⟨y, hy⟩)))
    (hS_same : ∀ y1 ∈ S, ∀ y2 ∈ S, ∃ (h1 : y1 < m + d) (h2 : y2 < m + d) (u : V),
      (∀ w, emb w ≠ u) ∧ G.Adj u (emb (Sum.inr ⟨y1, h1⟩)) ∧ G.Adj u (emb (Sum.inr ⟨y2, h2⟩)))
    (hT_same : ∀ x1 ∈ T, ∀ x2 ∈ T, ∃ (h1 : x1 < m + d) (h2 : x2 < m + d) (v : V),
      (∀ w, emb w ≠ v) ∧ G.Adj v (emb (Sum.inl ⟨x1, h1⟩)) ∧ G.Adj v (emb (Sum.inl ⟨x2, h2⟩)))
    (hRL : ∀ y ∈ S, ∀ x ∈ T, ∀ ell ∈ E_ell,
      ∃ (hy : y < m + d) (hx : x < m + d) (u v : V) (P : G.Walk u v),
        P.IsPath ∧ P.length = 2 * ell - 1 ∧ (∀ z ∈ P.support, ∀ w, emb w ≠ z) ∧
        G.Adj u (emb (Sum.inr ⟨y, hy⟩)) ∧ G.Adj (emb (Sum.inl ⟨x, hx⟩)) v)
    (chords : List (ℕ × ℕ))
    (hch : ∀ c ∈ chords, ∃ (h1 : c.1 < 2 * (m + d)) (h2 : c.2 < 2 * (m + d)),
      G.Adj (emb (vertC (m + d) c.1 h1)) (emb (vertC (m + d) c.2 h2)))
    (r : ℕ) (hr : checkRecipe m d S T E_ell chords r = true) : False := by
  have _ := hS
  simp only [checkRecipe] at hr
  set kind := r &&& 3
  set dk := (r >>> 2) &&& 1
  set e1 := (r >>> 3) &&& 15
  set e2 := (r >>> 7) &&& 15
  set ell := (r >>> 11) &&& 15
  set mode := (r >>> 15) &&& 31
  set dirs := (r >>> 20) &&& 7
  by_cases hdk : dk < d
  · simp only [hdk, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr
    by_cases hk0 : (kind == 0) = true
    · simp only [hk0, ↓reduceIte] at hr
      exact hno (m + dk) (by omega) (by omega)
        (validClosedC_sound (by omega) (by omega) G emb hemb hc1 hc2 chords hch _ hr)
    · simp only [hk0, ↓reduceIte] at hr
      by_cases hk1 : (kind == 1) = true
      · simp only [hk1, ↓reduceIte] at hr
        cases hcond : (decide (e1 ≠ e2) && S.contains e1 && S.contains e2)
        · rw [hcond] at hr; simp at hr
        · rw [hcond] at hr
          have hvp : validPathC (2 * (m + d)) (2 * (m + dk) - 2) (2 * e1 + 1) (2 * e2 + 1) chords
              (buildPathC (2 * (m + d)) chords (2 * e1 + 1) (2 * e2 + 1) mode dirs) = true := by
            simpa using hr
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          rcases hcond with ⟨⟨_, he1S⟩, he2S⟩
          obtain ⟨h1, h2, u, hout, ha1, ha2⟩ := hS_same e1 (List.contains_iff_mem.mp he1S) e2 (List.contains_iff_mem.mp he2S)
          have hv1 : vertC (m + d) (2 * e1 + 1) (by omega) = Sum.inr ⟨e1, h1⟩ := vertC_inr (m + d) e1 h1
          have hv2 : vertC (m + d) (2 * e2 + 1) (by omega) = Sum.inr ⟨e2, h2⟩ := vertC_inr (m + d) e2 h2
          exact hno (m + dk) (by omega) (by omega)
            (validPathC_sound_one_ext (by omega) (by omega) (by omega) (by omega) G emb hemb hc1 hc2 chords hch
              u hout (by rwa [hv1]) (by rwa [hv2]) _ hvp)
      · simp only [hk1, ↓reduceIte] at hr
        by_cases hk2 : (kind == 2) = true
        · simp only [hk2, ↓reduceIte] at hr
          cases hcond : (decide (e1 ≠ e2) && T.contains e1 && T.contains e2)
          · rw [hcond] at hr; simp at hr
          · rw [hcond] at hr
            have hvp : validPathC (2 * (m + d)) (2 * (m + dk) - 2) (2 * e1) (2 * e2) chords
                (buildPathC (2 * (m + d)) chords (2 * e1) (2 * e2) mode dirs) = true := by
              simpa using hr
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            rcases hcond with ⟨⟨_, he1T⟩, he2T⟩
            obtain ⟨h1, h2, v, hout, ha1, ha2⟩ := hT_same e1 (List.contains_iff_mem.mp he1T) e2 (List.contains_iff_mem.mp he2T)
            have hv1 : vertC (m + d) (2 * e1) (by omega) = Sum.inl ⟨e1, h1⟩ := vertC_inl (m + d) e1 h1
            have hv2 : vertC (m + d) (2 * e2) (by omega) = Sum.inl ⟨e2, h2⟩ := vertC_inl (m + d) e2 h2
            exact hno (m + dk) (by omega) (by omega)
              (validPathC_sound_one_ext (by omega) (by omega) (by omega) (by omega) G emb hemb hc1 hc2 chords hch
                v hout (by rwa [hv1]) (by rwa [hv2]) _ hvp)
        · simp only [hk2, ↓reduceIte] at hr
          cases hcond : (S.contains e1 && T.contains e2 && E_ell.contains ell && decide (1 ≤ ell) && decide (1 ≤ 2 * (m + dk) - (2 * ell + 1)))
          · rw [hcond] at hr; simp at hr
          · rw [hcond] at hr
            have hvp : validPathC (2 * (m + d)) (2 * (m + dk) - (2 * ell + 1)) (2 * e1 + 1) (2 * e2) chords
                (buildPathC (2 * (m + d)) chords (2 * e1 + 1) (2 * e2) mode dirs) = true := by
              simpa using hr
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            rcases hcond with ⟨⟨⟨⟨he1S, he2T⟩, hellE⟩, hell1⟩, hneed⟩
            obtain ⟨hy, hx, u, v, P, hPp, hPl, hPout, hau, hav⟩ :=
              hRL e1 (List.contains_iff_mem.mp he1S) e2 (List.contains_iff_mem.mp he2T) ell (List.contains_iff_mem.mp hellE)
            have hv1 : vertC (m + d) (2 * e1 + 1) (by omega) = Sum.inr ⟨e1, hy⟩ := vertC_inr (m + d) e1 hy
            have hv2 : vertC (m + d) (2 * e2) (by omega) = Sum.inl ⟨e2, hx⟩ := vertC_inl (m + d) e2 hx
            exact hno (m + dk) (by omega) (by omega)
              (validPathC_sound_rl (by omega) (by omega) hell1 hneed (by omega) (by omega) G emb hemb hc1 hc2 chords hch
                u v P hPp hPl hPout (by rwa [hv1]) (by rwa [hv2]) _ hvp)
  · simp only [hdk, decide_false, Bool.not_false, ↓reduceIte] at hr; cases hr

private lemma hasZeroChordRL_sound {V : Type*} {m d : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (G : SimpleGraph V) (emb : Fin (m + d) ⊕ Fin (m + d) → V) (hemb : Function.Injective emb)
    (hc1 : ∀ i : Fin (m + d), G.Adj (emb (Sum.inl i)) (emb (Sum.inr i)))
    (hc2 : ∀ i : Fin (m + d), G.Adj (emb (Sum.inr i))
      (emb (Sum.inl ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by omega)⟩)))
    (hno : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cycleGraph (2 * k) ⊑ G))
    (S T E_ell : List ℕ)
    (hRL : ∀ y ∈ S, ∀ x ∈ T, ∀ ell ∈ E_ell,
      ∃ (hy : y < m + d) (hx : x < m + d) (u v : V) (P : G.Walk u v),
        P.IsPath ∧ P.length = 2 * ell - 1 ∧ (∀ z ∈ P.support, ∀ w, emb w ≠ z) ∧
        G.Adj u (emb (Sum.inr ⟨y, hy⟩)) ∧ G.Adj (emb (Sum.inl ⟨x, hx⟩)) v)
    (h0 : hasZeroChordRL m d S T E_ell = true) : False := by
  unfold hasZeroChordRL at h0
  rw [List.any_eq_true] at h0; obtain ⟨y, hyS, h0⟩ := h0
  rw [List.any_eq_true] at h0; obtain ⟨x, hxT, h0⟩ := h0
  rw [List.any_eq_true] at h0; obtain ⟨ell, hellE, h0⟩ := h0
  rw [List.any_eq_true] at h0; obtain ⟨dk, hdk, h0⟩ := h0
  rw [List.mem_range] at hdk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h0
  rcases h0 with ⟨⟨hell1, hneed⟩, hvp | hvp⟩ <;> {
    obtain ⟨hy, hx, u, v, P, hPp, hPl, hPout, hau, hav⟩ := hRL y hyS x hxT ell hellE
    have hv1 : vertC (m + d) (2 * y + 1) (by omega) = Sum.inr ⟨y, hy⟩ := vertC_inr (m + d) y hy
    have hv2 : vertC (m + d) (2 * x) (by omega) = Sum.inl ⟨x, hx⟩ := vertC_inl (m + d) x hx
    exact hno (m + dk) (by omega) (by omega)
      (validPathC_sound_rl (by omega) (by omega) hell1 hneed (by omega) (by omega) G emb hemb hc1 hc2 []
        (fun _ hc => by cases hc) u v P hPp hPl hPout (by rwa [hv1]) (by rwa [hv2]) _ hvp)
  }

/- ### Section 3: Universal `PTree` & Orbit Certification -/

private def allChords (L : ℕ) : List (ℕ × ℕ) :=
  (List.range L).flatMap fun a =>
    ((List.range L).filter fun b => b != a && (b + 1) % L != a).map fun b => (2 * a, 2 * b + 1)

private def isAdjBit (adj : List ℕ) (i j : ℕ) : Bool :=
  ((adj.getD i 0 >>> j) &&& 1) == 1

private inductive PTree
  | sz : PTree
  | cl : List (List ℕ) → PTree
  | br : ℕ → PTree → PTree → PTree
  deriving DecidableEq

private def isOrbPairBad (c0_adj : List ℕ) (surv : List ℕ) (orb_pwits : List (ℕ × ℕ × ℕ)) (i j : ℕ) : Bool :=
  isAdjBit c0_adj (surv.getD i 0) (surv.getD j 0) ||
  orb_pwits.any fun t => (t.1 == i && t.2.1 == j) || (t.1 == j && t.2.1 == i)

private def checkPTree (bound : ℕ) (c0_adj : List ℕ) (surv : List ℕ) (orb_pwits : List (ℕ × ℕ × ℕ))
    (picked : ℕ) (cand : List ℕ) : PTree → Bool
  | PTree.sz => decide (picked + cand.length ≤ bound)
  | PTree.cl cs =>
      decide (picked + cs.length ≤ bound) &&
      cand.all (fun v => cs.any fun cl => cl.contains v) &&
      cs.all (fun cl => cl.all fun a => cl.all fun b =>
        if a < b then isOrbPairBad c0_adj surv orb_pwits a b else true)
  | PTree.br v t1 t2 =>
      checkPTree bound c0_adj surv orb_pwits (picked + 1)
        (cand.filter fun u => u != v && !(isOrbPairBad c0_adj surv orb_pwits v u)) t1 &&
      checkPTree bound c0_adj surv orb_pwits picked
        (cand.filter fun u => u != v) t2

private lemma checkPTree_sound {bound : ℕ} (c0_adj surv : List ℕ) (orb_pwits : List (ℕ × ℕ × ℕ))
    (P : ℕ → Prop)
    (hpair_no : ∀ i j : ℕ, i < surv.length → j < surv.length →
      isOrbPairBad c0_adj surv orb_pwits i j = true → ¬ (P i ∧ P j))
    (t : PTree) :
    ∀ (picked : ℕ) (cand : List ℕ) (Act : Finset ℕ),
      (∀ i ∈ Act, i ∈ cand ∧ i < surv.length ∧ P i) →
      checkPTree bound c0_adj surv orb_pwits picked cand t = true →
      picked + Act.card ≤ bound := by
  induction t with
  | sz =>
    intro picked cand Act hAct hchk
    simp only [checkPTree, decide_eq_true_eq] at hchk
    have hsub : Act ⊆ cand.toFinset := fun i hi => List.mem_toFinset.mpr (hAct i hi).1
    have hle : Act.card ≤ cand.length := (Finset.card_le_card hsub).trans (List.toFinset_card_le cand)
    omega
  | cl cs =>
    intro picked cand Act hAct hchk
    simp only [checkPTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hsz, hcov⟩, hcl_ok⟩
    have hA_le : Act.card ≤ cs.length := by
      have hex : ∀ i ∈ Act, ∃ c : Fin cs.length, (cs[c.val]).contains i = true := by
        intro i hi
        have h1 := (List.all_eq_true.mp hcov) i (hAct i hi).1
        rw [List.any_eq_true] at h1
        obtain ⟨cl, hclm, hcont⟩ := h1
        obtain ⟨c, hc⟩ := List.mem_iff_get.mp hclm
        simp only [List.get_eq_getElem] at hc
        exact ⟨c, by simpa [hc] using hcont⟩
      choose f hf using hex
      by_cases hcs0 : cs.length = 0
      · have hA0 : Act = ∅ := by
          by_contra hne
          obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          have := (f i hi).isLt; omega
        rw [hA0]; simp
      · have hinj : Set.InjOn (fun i => if h : i ∈ Act then f i h else ⟨0, by omega⟩) (Act : Set ℕ) := by
          intro a ha b hb heq
          rw [Finset.mem_coe] at ha hb
          simp only [ha, hb, ↓reduceDIte] at heq
          by_contra hne
          have hca := hf a ha; have hcb := hf b hb; rw [← heq] at hcb
          have hcl_mem : cs[(f a ha).val] ∈ cs := List.getElem_mem _
          have hcl_pair := (List.all_eq_true.mp hcl_ok) _ hcl_mem
          have hal : a ∈ cs[(f a ha).val] := List.contains_iff_mem.mp hca
          have hbl : b ∈ cs[(f a ha).val] := List.contains_iff_mem.mp hcb
          rcases Nat.lt_or_gt_of_ne hne with hab | hba
          · have hp := (List.all_eq_true.mp ((List.all_eq_true.mp hcl_pair) a hal)) b hbl
            simp only [hab, ↓reduceIte] at hp
            exact hpair_no a b (hAct a ha).2.1 (hAct b hb).2.1 hp ⟨(hAct a ha).2.2, (hAct b hb).2.2⟩
          · have hp := (List.all_eq_true.mp ((List.all_eq_true.mp hcl_pair) b hbl)) a hal
            simp only [hba, ↓reduceIte] at hp
            exact hpair_no b a (hAct b hb).2.1 (hAct a ha).2.1 hp ⟨(hAct b hb).2.2, (hAct a ha).2.2⟩
        have hle := Finset.card_le_card_of_injOn
          (fun i => if h : i ∈ Act then f i h else ⟨0, by omega⟩)
          (fun i _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
        simpa only [Finset.card_univ, Fintype.card_fin] using hle
    omega
  | br v t1 t2 ih1 ih2 =>
    intro picked cand Act hAct hchk
    simp only [checkPTree, Bool.and_eq_true] at hchk
    by_cases hv : v ∈ Act
    · have h1 := ih1 (picked + 1) (cand.filter fun u => u != v && !(isOrbPairBad c0_adj surv orb_pwits v u)) (Act.erase v)
        (fun i hi => by
          rw [mem_erase] at hi
          refine ⟨List.mem_filter.mpr ⟨(hAct i hi.2).1, ?_⟩, (hAct i hi.2).2⟩
          rw [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', Bool.eq_false_iff]
          exact ⟨hi.1, fun hb => hpair_no v i (hAct v hv).2.1 (hAct i hi.2).2.1 hb ⟨(hAct v hv).2.2, (hAct i hi.2).2.2⟩⟩)
        hchk.1
      rw [Finset.card_erase_of_mem hv] at h1
      have hpos : 1 ≤ Act.card := Finset.card_pos.mpr ⟨v, hv⟩
      omega
    · refine ih2 picked (cand.filter fun u => u != v) Act ?_ hchk.2
      intro i hi
      exact ⟨List.mem_filter.mpr ⟨(hAct i hi).1, bne_iff_ne.mpr (fun h => hv (h ▸ hi))⟩, (hAct i hi).2⟩

private structure OrbitCert where
  sMask : ℕ
  tMask : ℕ
  surv : List ℕ
  kill1 : List (ℕ × ℕ)
  orb_pwits : List (ℕ × ℕ × ℕ)
  tree : PTree

private def maskToList (L mk : ℕ) : List ℕ :=
  (List.range L).filter fun i => ((mk >>> i) &&& 1) == 1

private def checkOrbitCert (m d tgt : ℕ) (E_ell : List ℕ)
    (c0_bad1 : List (ℕ × ℕ)) (c0_adj : List ℕ) (o : OrbitCert) : Bool :=
  let L := m + d
  let ac := allChords L
  let S := maskToList L o.sMask
  let T := maskToList L o.tMask
  (List.range ac.length).all (fun idx =>
    o.surv.contains idx || c0_bad1.any (fun p => p.1 == idx) || o.kill1.any (fun p => p.1 == idx)) &&
  o.surv.all (fun idx => idx < ac.length) &&
  o.kill1.all (fun p => p.1 < ac.length && checkRecipe m d S T E_ell [ac.getD p.1 (0, 0)] p.2) &&
  o.orb_pwits.all (fun t =>
    t.1 < o.surv.length && t.2.1 < o.surv.length &&
    checkRecipe m d S T E_ell [ac.getD (o.surv.getD t.1 0) (0, 0), ac.getD (o.surv.getD t.2.1 0) (0, 0)] t.2.2) &&
  checkPTree (tgt - 2 * L) c0_adj o.surv o.orb_pwits 0 (List.range o.surv.length) o.tree

private lemma allChords_spec (L : ℕ) (hL : 2 ≤ L) :
    (∀ c ∈ allChords L, c.1 < 2 * L ∧ c.2 < 2 * L ∧ c.1 % 2 = 0 ∧ c.2 % 2 = 1) ∧
    (∀ a b : Fin L, b.val ≠ a.val → (b.val + 1) % L ≠ a.val →
      (2 * a.val, 2 * b.val + 1) ∈ allChords L) := by
  constructor
  · intro c hc
    unfold allChords at hc
    rw [List.mem_flatMap] at hc; obtain ⟨a, ha, hc⟩ := hc
    rw [List.mem_map] at hc; obtain ⟨b, hb, rfl⟩ := hc
    rw [List.mem_range] at ha; rw [List.mem_filter, List.mem_range] at hb
    exact ⟨by omega, by omega, by omega, by omega⟩
  · intro a b h1 h2
    unfold allChords
    rw [List.mem_flatMap]
    refine ⟨a.val, List.mem_range.mpr a.isLt, List.mem_map.mpr ⟨b.val, ?_, rfl⟩⟩
    rw [List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne, bne_iff_ne]
    exact ⟨b.isLt, h1, h2⟩

private lemma orbitCert_sound {V : Type*} {m d tgt : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (h2L : 2 * (m + d) ≤ tgt)
    (c0_bad1 : List (ℕ × ℕ)) (c0_bad2 : List (ℕ × ℕ × ℕ)) (c0_adj : List ℕ)
    (hc0_1 : c0_bad1.all (fun p => p.1 < (allChords (m + d)).length &&
      checkRecipe m d [] [] [] [(allChords (m + d)).getD p.1 (0, 0)] p.2) = true)
    (hc0_2 : c0_bad2.all (fun t => t.1 < (allChords (m + d)).length && t.2.1 < (allChords (m + d)).length &&
      checkRecipe m d [] [] [] [(allChords (m + d)).getD t.1 (0, 0), (allChords (m + d)).getD t.2.1 (0, 0)] t.2.2) = true)
    (hc0_adj : (List.range (allChords (m + d)).length).all (fun i =>
      (List.range (allChords (m + d)).length).all fun j =>
        if isAdjBit c0_adj i j then
          c0_bad2.any fun t => (t.1 == i && t.2.1 == j) || (t.1 == j && t.2.1 == i)
        else true) = true)
    (E_ell : List ℕ) (o : OrbitCert)
    (ho : checkOrbitCert m d tgt E_ell c0_bad1 c0_adj o = true)
    (G : SimpleGraph V) (emb : Fin (m + d) ⊕ Fin (m + d) → V) (hemb : Function.Injective emb)
    (hc1 : ∀ i : Fin (m + d), G.Adj (emb (Sum.inl i)) (emb (Sum.inr i)))
    (hc2 : ∀ i : Fin (m + d), G.Adj (emb (Sum.inr i))
      (emb (Sum.inl ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by omega)⟩)))
    (hno : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cycleGraph (2 * k) ⊑ G))
    (hS_same : ∀ y1 ∈ maskToList (m + d) o.sMask, ∀ y2 ∈ maskToList (m + d) o.sMask,
      ∃ (h1 : y1 < m + d) (h2 : y2 < m + d) (u : V),
        (∀ w, emb w ≠ u) ∧ G.Adj u (emb (Sum.inr ⟨y1, h1⟩)) ∧ G.Adj u (emb (Sum.inr ⟨y2, h2⟩)))
    (hT_same : ∀ x1 ∈ maskToList (m + d) o.tMask, ∀ x2 ∈ maskToList (m + d) o.tMask,
      ∃ (h1 : x1 < m + d) (h2 : x2 < m + d) (v : V),
        (∀ w, emb w ≠ v) ∧ G.Adj v (emb (Sum.inl ⟨x1, h1⟩)) ∧ G.Adj v (emb (Sum.inl ⟨x2, h2⟩)))
    (hRL : ∀ y ∈ maskToList (m + d) o.sMask, ∀ x ∈ maskToList (m + d) o.tMask, ∀ ell ∈ E_ell,
      ∃ (hy : y < m + d) (hx : x < m + d) (u v : V) (P : G.Walk u v),
        P.IsPath ∧ P.length = 2 * ell - 1 ∧ (∀ z ∈ P.support, ∀ w, emb w ≠ z) ∧
        G.Adj u (emb (Sum.inr ⟨y, hy⟩)) ∧ G.Adj (emb (Sum.inl ⟨x, hx⟩)) v) :
    (Finset.univ.filter fun p : Fin (m + d) × Fin (m + d) =>
      G.Adj (emb (Sum.inl p.1)) (emb (Sum.inr p.2))).card ≤ tgt := by
  let L := m + d
  let ac := allChords L
  let S := maskToList L o.sMask
  let T := maskToList L o.tMask
  have hS_single : ∀ y ∈ S, ∃ (hy : y < L), ∃ u : V, (∀ w, emb w ≠ u) ∧ G.Adj u (emb (Sum.inr ⟨y, hy⟩)) := by
    intro y hy; obtain ⟨h1, _, u, hout, ha1, _⟩ := hS_same y hy y hy; exact ⟨h1, u, hout, ha1⟩
  have hch_lt : ∀ idx : ℕ, idx < ac.length →
      (ac.getD idx (0, 0)).1 < 2 * L ∧ (ac.getD idx (0, 0)).2 < 2 * L ∧
      (ac.getD idx (0, 0)).1 % 2 = 0 ∧ (ac.getD idx (0, 0)).2 % 2 = 1 := by
    intro idx hi
    rw [List.getD_eq_getElem _ _ hi]
    exact (allChords_spec L (by omega)).1 _ (List.getElem_mem hi)
  have hch_adj_equiv : ∀ (idx : ℕ) (hi : idx < ac.length),
      G.Adj (emb (vertC L (ac.getD idx (0, 0)).1 (hch_lt idx hi).1))
            (emb (vertC L (ac.getD idx (0, 0)).2 (hch_lt idx hi).2.1)) ↔
      G.Adj (emb (Sum.inl ⟨(ac.getD idx (0, 0)).1 / 2, by have := (hch_lt idx hi).1; omega⟩))
            (emb (Sum.inr ⟨(ac.getD idx (0, 0)).2 / 2, by have := (hch_lt idx hi).2.1; omega⟩)) := by
    intro idx hi
    have hlt := hch_lt idx hi
    have hv1 : vertC L (ac.getD idx (0, 0)).1 hlt.1 = Sum.inl ⟨(ac.getD idx (0, 0)).1 / 2, by have := hlt.1; omega⟩ := by
      unfold vertC; simp only [hlt.2.2.1, ↓reduceIte]
    have hv2 : vertC L (ac.getD idx (0, 0)).2 hlt.2.1 = Sum.inr ⟨(ac.getD idx (0, 0)).2 / 2, by have := hlt.2.1; omega⟩ := by
      unfold vertC
      have hne : ¬ ((ac.getD idx (0, 0)).2 % 2 = 0) := by have := hlt.2.2.2; omega
      simp only [hne, ↓reduceIte]
    rw [hv1, hv2]
  unfold checkOrbitCert at ho
  dsimp only at ho
  simp only [Bool.and_eq_true] at ho
  rcases ho with ⟨⟨⟨⟨hcov, hsurv_lt⟩, hk1_ok⟩, hpw_ok⟩, hpt_ok⟩
  have hsurv_idx_lt : ∀ i : ℕ, i < o.surv.length → o.surv.getD i 0 < ac.length := by
    intro i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact decide_eq_true_eq.mp ((List.all_eq_true.mp hsurv_lt) _ (List.getElem_mem hi))
  -- Predicate P i: surviving chord i is present in G
  let P : ℕ → Prop := fun i => ∃ (hi : i < o.surv.length),
    let idx := o.surv.getD i 0
    have hidx : idx < ac.length := hsurv_idx_lt i hi
    G.Adj (emb (vertC L (ac.getD idx (0, 0)).1 (hch_lt idx hidx).1))
          (emb (vertC L (ac.getD idx (0, 0)).2 (hch_lt idx hidx).2.1))
  have hpair_no : ∀ i j : ℕ, i < o.surv.length → j < o.surv.length →
      isOrbPairBad c0_adj o.surv o.orb_pwits i j = true → ¬ (P i ∧ P j) := by
    intro i j hi hj hbad ⟨⟨_, hai⟩, ⟨_, haj⟩⟩
    unfold isOrbPairBad at hbad
    rw [Bool.or_eq_true] at hbad
    rcases hbad with hc0b | horbb
    · have hi' := hsurv_idx_lt i hi; have hj' := hsurv_idx_lt j hj
      have h1 := (List.all_eq_true.mp ((List.all_eq_true.mp hc0_adj) (o.surv.getD i 0) (List.mem_range.mpr hi')))
        (o.surv.getD j 0) (List.mem_range.mpr hj')
      simp only [hc0b, ↓reduceIte, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
      obtain ⟨t, htmem, hteq⟩ := h1
      have hw := (List.all_eq_true.mp hc0_2) t htmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      refine checkRecipe_sound hm hd G emb hemb hc1 hc2 hno [] [] []
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
        _ ?_ t.2.2 hw.2
      intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> rcases hteq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · rw [h1']; exact ⟨(hch_lt _ hi').1, (hch_lt _ hi').2.1, hai⟩
      · rw [h1']; exact ⟨(hch_lt _ hj').1, (hch_lt _ hj').2.1, haj⟩
      · rw [h2']; exact ⟨(hch_lt _ hj').1, (hch_lt _ hj').2.1, haj⟩
      · rw [h2']; exact ⟨(hch_lt _ hi').1, (hch_lt _ hi').2.1, hai⟩
    · rw [List.any_eq_true] at horbb
      obtain ⟨t, htmem, hteq⟩ := horbb
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hteq
      have hw := (List.all_eq_true.mp hpw_ok) t htmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      refine checkRecipe_sound hm hd G emb hemb hc1 hc2 hno S T E_ell hS_single hS_same hT_same hRL
        _ ?_ t.2.2 hw.2
      intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> rcases hteq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · rw [h1']; exact ⟨(hch_lt _ (hsurv_idx_lt i hi)).1, (hch_lt _ (hsurv_idx_lt i hi)).2.1, hai⟩
      · rw [h1']; exact ⟨(hch_lt _ (hsurv_idx_lt j hj)).1, (hch_lt _ (hsurv_idx_lt j hj)).2.1, haj⟩
      · rw [h2']; exact ⟨(hch_lt _ (hsurv_idx_lt j hj)).1, (hch_lt _ (hsurv_idx_lt j hj)).2.1, haj⟩
      · rw [h2']; exact ⟨(hch_lt _ (hsurv_idx_lt i hi)).1, (hch_lt _ (hsurv_idx_lt i hi)).2.1, hai⟩
  let Act : Finset ℕ := (Finset.range o.surv.length).filter fun i => P i
  have hAct_le : Act.card ≤ tgt - 2 * L := by
    have h := checkPTree_sound c0_adj o.surv o.orb_pwits P hpair_no o.tree 0 (List.range o.surv.length) Act
      (fun i hi => by
        rw [mem_filter, Finset.mem_range] at hi
        exact ⟨List.mem_range.mpr hi.1, hi.1, hi.2⟩) hpt_ok
    omega
  -- Split E(C) into <= 2*L cycle edges + non-cycle chords <= Act.card!
  let AllE := Finset.univ.filter fun p : Fin L × Fin L => G.Adj (emb (Sum.inl p.1)) (emb (Sum.inr p.2))
  let CycE := AllE.filter fun p => p.2.val = p.1.val ∨ (p.2.val + 1) % L = p.1.val
  let ChE := AllE.filter fun p => ¬ (p.2.val = p.1.val ∨ (p.2.val + 1) % L = p.1.val)
  have hCyc_le : CycE.card ≤ 2 * L := by
    have hsub : CycE ⊆ (Finset.univ.image fun i : Fin L => (i, i)) ∪
        (Finset.univ.image fun i : Fin L => (⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩, i)) := by
      intro p hp; rw [mem_filter] at hp; rw [mem_union, mem_image, mem_image]
      rcases hp.2 with h | h
      · left; exact ⟨p.1, mem_univ _, Prod.ext rfl (Fin.ext h.symm)⟩
      · right; exact ⟨p.2, mem_univ _, Prod.ext (Fin.ext h) rfl⟩
    calc CycE.card ≤ _ := Finset.card_le_card hsub
      _ ≤ _ + _ := Finset.card_union_le _ _
      _ ≤ L + L := Nat.add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp))
      _ = 2 * L := by omega
  have hsum : AllE.card = CycE.card + ChE.card := by
    have hu : CycE ∪ ChE = AllE := by ext p; simp only [CycE, ChE, mem_union, mem_filter]; tauto
    have hd' : Disjoint CycE ChE := by
      rw [Finset.disjoint_left]; intro p h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
    rw [← hu, Finset.card_union_of_disjoint hd']
  have hCh_le : ChE.card ≤ Act.card := by
    have hex : ∀ p ∈ ChE, ∃ i ∈ Act, ac.getD (o.surv.getD i 0) (0, 0) = (2 * p.1.val, 2 * p.2.val + 1) := by
      intro p hp
      rw [mem_filter, mem_filter] at hp
      rcases hp with ⟨⟨_, hadj⟩, hnotc⟩
      push Not at hnotc
      have hmem_ac : (2 * p.1.val, 2 * p.2.val + 1) ∈ ac := (allChords_spec L (by omega)).2 p.1 p.2 hnotc.1 hnotc.2
      obtain ⟨⟨idx, hidx⟩, hidx_eq⟩ := List.mem_iff_get.mp hmem_ac
      simp only [List.get_eq_getElem] at hidx_eq
      have hget_idx : ac.getD idx (0, 0) = (2 * p.1.val, 2 * p.2.val + 1) := by
        rw [List.getD_eq_getElem _ _ hidx]; exact hidx_eq
      have hadj_vc : G.Adj (emb (vertC L (ac.getD idx (0, 0)).1 (hch_lt idx hidx).1))
                           (emb (vertC L (ac.getD idx (0, 0)).2 (hch_lt idx hidx).2.1)) := by
        rw [hch_adj_equiv idx hidx]
        have h1 : (ac.getD idx (0, 0)).1 / 2 = p.1.val := by rw [hget_idx]; omega
        have h2 : (ac.getD idx (0, 0)).2 / 2 = p.2.val := by rw [hget_idx]; omega
        simpa only [h1, h2] using hadj
      have hcov_i := (List.all_eq_true.mp hcov) idx (List.mem_range.mpr hidx)
      simp only [Bool.or_eq_true] at hcov_i
      rcases hcov_i with (hinsurv | hinc0) | hink1
      · obtain ⟨⟨i, hi⟩, hi_eq⟩ := List.mem_iff_get.mp (List.contains_iff_mem.mp hinsurv)
        simp only [List.get_eq_getElem] at hi_eq
        have hget_s : o.surv.getD i 0 = idx := by rw [List.getD_eq_getElem _ _ hi]; exact hi_eq
        refine ⟨i, mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, ?_⟩, by rw [hget_s, hget_idx]⟩
        simpa only [hget_s] using hadj_vc
      · rw [List.any_eq_true] at hinc0
        obtain ⟨q, hqm, hqeq⟩ := hinc0; rw [beq_iff_eq] at hqeq
        have hw := (List.all_eq_true.mp hc0_1) q hqm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        exact False.elim (checkRecipe_sound hm hd G emb hemb hc1 hc2 hno [] [] []
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
          _ (fun c hc => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
            rw [hqeq]; exact ⟨(hch_lt idx hidx).1, (hch_lt idx hidx).2.1, hadj_vc⟩) q.2 hw.2)
      · rw [List.any_eq_true] at hink1
        obtain ⟨q, hqm, hqeq⟩ := hink1; rw [beq_iff_eq] at hqeq
        have hw := (List.all_eq_true.mp hk1_ok) q hqm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        exact False.elim (checkRecipe_sound hm hd G emb hemb hc1 hc2 hno S T E_ell hS_single hS_same hT_same hRL
          _ (fun c hc => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
            rw [hqeq]; exact ⟨(hch_lt idx hidx).1, (hch_lt idx hidx).2.1, hadj_vc⟩) q.2 hw.2)
    choose f hfA hfeq using hex
    refine Finset.card_le_card_of_injOn (fun p => if h : p ∈ ChE then f p h else 0) ?_ ?_
    · intro p hp; rw [Finset.mem_coe] at hp ⊢; simp only [hp, ↓reduceDIte]; exact hfA p hp
    · intro p1 hp1 p2 hp2 heq
      rw [Finset.mem_coe] at hp1 hp2; simp only [hp1, hp2, ↓reduceDIte] at heq
      have h1 := hfeq p1 hp1; have h2 := hfeq p2 hp2; rw [heq] at h1
      have hpair := h1.symm.trans h2
      have hf1 := congrArg Prod.fst hpair; have hf2 := congrArg Prod.snd hpair
      dsimp only at hf1 hf2
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  change AllE.card ≤ tgt
  omega

/- ### Section 4: Unit-Kill Tree (`UKTree`) for `SV(6,1,2)` and `SV(7,1,2)` -/

private def vertSingle (L u : ℕ) (hu : u < 2 * L + 1) : Fin (L + 1) ⊕ Fin L :=
  if h : u < 2 * L then
    if u % 2 = 0 then Sum.inl ⟨u / 2, by omega⟩ else Sum.inr ⟨u / 2, by omega⟩
  else Sum.inl ⟨L, by omega⟩

private lemma vertSingle_inj (L u1 u2 : ℕ) (h1 : u1 < 2 * L + 1) (h2 : u2 < 2 * L + 1)
    (heq : vertSingle L u1 h1 = vertSingle L u2 h2) : u1 = u2 := by
  unfold vertSingle at heq
  split_ifs at heq <;> simp at heq <;> omega

private def isStepSingle (L : ℕ) (S : List ℕ) (chords : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  (u < 2 * L && v < 2 * L && (((u + 1) % (2 * L) == v) || ((v + 1) % (2 * L) == u))) ||
  (u == 2 * L && S.any fun y => v == 2 * y + 1) ||
  (v == 2 * L && S.any fun y => u == 2 * y + 1) ||
  chords.any fun c => (c.1 == u && c.2 == v) || (c.1 == v && c.2 == u)

private def validSingleWit (m L : ℕ) (S : List ℕ) (chords : List (ℕ × ℕ)) (vs : List ℕ) : Bool :=
  vs.length == 2 * m &&
  vs.all (fun u => u < 2 * L + 1) &&
  noDupNat vs &&
  (List.range (2 * m)).all fun i =>
    isStepSingle L S chords (vs.getD i 0) (vs.getD ((i + 1) % (2 * m)) 0)

private lemma validSingleWit_sound {m L : ℕ} (hm : 5 ≤ m) (hL : 2 ≤ L)
    (G : SimpleGraph (Fin (L + 1) ⊕ Fin L))
    (hc1 : ∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i))
    (hc2 : ∀ i : Fin L, G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩))
    (S : List ℕ)
    (hS : ∀ y ∈ S, ∃ (hy : y < L), G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr ⟨y, hy⟩))
    (chords : List (ℕ × ℕ))
    (hch : ∀ c ∈ chords, ∃ (h1 : c.1 < 2 * L) (h2 : c.2 < 2 * L),
      G.Adj (vertSingle L c.1 (by omega)) (vertSingle L c.2 (by omega)))
    (vs : List ℕ) (hv : validSingleWit m L S chords vs = true) :
    cycleGraph (2 * m) ⊑ G := by
  unfold validSingleWit at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  rcases hv with ⟨⟨⟨hlen, hall⟩, hnd⟩, hsteps⟩
  rw [List.all_eq_true] at hall hsteps
  have hnodup : vs.Nodup := noDupNat_nodup vs hnd
  have hget_lt : ∀ i : Fin (2 * m), vs.getD i.val 0 < 2 * L + 1 := by
    intro i; have hi : i.val < vs.length := by omega
    rw [List.getD_eq_getElem _ _ hi]
    exact decide_eq_true_eq.mp (hall _ (List.getElem_mem hi))
  have hdir : ∀ a b : ℕ, (ha : a < 2 * L) → (hb : b < 2 * L) → (a + 1) % (2 * L) = b →
      G.Adj (vertSingle L a (by omega)) (vertSingle L b (by omega)) := by
    intro a b ha hb hab
    unfold vertSingle; simp only [ha, hb, ↓reduceDIte]
    by_cases he : a % 2 = 0
    · have hb_eq : b = a + 1 := by rw [Nat.mod_eq_of_lt (by omega)] at hab; exact hab.symm
      have hbo : ¬ (b % 2 = 0) := by omega
      have hdiv : b / 2 = a / 2 := by omega
      simp only [he, ↓reduceIte, hbo]; simpa only [hdiv] using hc1 ⟨a / 2, by omega⟩
    · have hbe : b % 2 = 0 := by
        by_cases hlast : a + 1 < 2 * L
        · rw [Nat.mod_eq_of_lt hlast] at hab; omega
        · have h2 : a + 1 = 2 * L := by omega
          rw [h2, Nat.mod_self] at hab; omega
      have hdiv : b / 2 = (a / 2 + 1) % L := by
        by_cases hlast : a + 1 < 2 * L
        · rw [Nat.mod_eq_of_lt hlast] at hab; rw [Nat.mod_eq_of_lt (by omega : a / 2 + 1 < L)]; omega
        · have h2 : a + 1 = 2 * L := by omega
          rw [h2, Nat.mod_self] at hab
          have h3 : a / 2 + 1 = L := by omega
          rw [h3, Nat.mod_self]; omega
      simp only [he, ↓reduceIte, hbe]; simpa only [hdiv] using hc2 ⟨a / 2, by omega⟩
  haveI : NeZero (2 * m) := ⟨by omega⟩
  refine cycleGraph_of_seq (by omega) (fun i : Fin (2 * m) => vertSingle L (vs.getD i.val 0) (hget_lt i)) ?_ ?_
  · intro i j hij
    have heq := vertSingle_inj L _ _ (hget_lt i) (hget_lt j) hij
    have hi : i.val < vs.length := by omega
    have hj : j.val < vs.length := by omega
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at heq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq)
  · intro i
    have hs := hsteps i.val (List.mem_range.mpr i.isLt)
    have hsucc : (i + 1).val = (i.val + 1) % (2 * m) := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]
    have hgn : vs.getD (i + 1).val 0 = vs.getD ((i.val + 1) % (2 * m)) 0 := by rw [hsucc]
    rw [← hgn] at hs
    unfold isStepSingle at hs
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
    rcases hs with (((⟨⟨hu1, hv1⟩, hab | hba⟩ | ⟨hu2L, hvy⟩) | ⟨hv2L, huy⟩) | hex)
    · exact hdir _ _ hu1 hv1 hab
    · exact (hdir _ _ hv1 hu1 hba).symm
    · rw [List.any_eq_true] at hvy; obtain ⟨y, hyS, hvy⟩ := hvy; rw [beq_iff_eq] at hvy
      obtain ⟨hy, hadj⟩ := hS y hyS
      have h1 : vertSingle L (vs.getD i.val 0) (hget_lt i) = Sum.inl ⟨L, by omega⟩ := by
        unfold vertSingle
        have hna : ¬ (vs.getD i.val 0 < 2 * L) := by omega
        simp only [hna, ↓reduceDIte]
      have h2 : vertSingle L (vs.getD (i + 1).val 0) (hget_lt (i + 1)) = Sum.inr ⟨y, hy⟩ := by
        unfold vertSingle
        have hlt : vs.getD (i + 1).val 0 < 2 * L := by omega
        have ho : ¬ (vs.getD (i + 1).val 0 % 2 = 0) := by omega
        have hd' : vs.getD (i + 1).val 0 / 2 = y := by omega
        simp only [hlt, ↓reduceDIte, ho, ↓reduceIte, hd']
      rw [h1, h2]; exact hadj
    · rw [List.any_eq_true] at huy; obtain ⟨y, hyS, huy⟩ := huy; rw [beq_iff_eq] at huy
      obtain ⟨hy, hadj⟩ := hS y hyS
      have h1 : vertSingle L (vs.getD (i + 1).val 0) (hget_lt (i + 1)) = Sum.inl ⟨L, by omega⟩ := by
        unfold vertSingle
        have hna : ¬ (vs.getD (i + 1).val 0 < 2 * L) := by omega
        simp only [hna, ↓reduceDIte]
      have h2 : vertSingle L (vs.getD i.val 0) (hget_lt i) = Sum.inr ⟨y, hy⟩ := by
        unfold vertSingle
        have hlt : vs.getD i.val 0 < 2 * L := by omega
        have ho : ¬ (vs.getD i.val 0 % 2 = 0) := by omega
        have hd' : vs.getD i.val 0 / 2 = y := by omega
        simp only [hlt, ↓reduceDIte, ho, ↓reduceIte, hd']
      rw [h1, h2]; exact hadj.symm
    · rw [List.any_eq_true] at hex; obtain ⟨c, hcm, hmatch⟩ := hex
      obtain ⟨hc1', hc2', headj⟩ := hch c hcm
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmatch
      rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · convert headj using 1 <;> simp only [h1, h2]
      · convert headj.symm using 1 <;> simp only [h1, h2]

private inductive UKTree
  | sz : UKTree
  | cl : List (List ℕ) → UKTree
  | kl : List (ℕ × List ℕ) → UKTree → UKTree
  | br : ℕ → UKTree → UKTree → UKTree
  deriving DecidableEq

private def checkUKTree (m L bound : ℕ) (S : List ℕ) (c0_adj surv : List ℕ)
    (orb_pwits : List (ℕ × ℕ × ℕ)) (picked cand : List ℕ) : UKTree → Bool
  | UKTree.sz => decide (picked.length + cand.length ≤ bound)
  | UKTree.cl cs =>
      decide (picked.length + cs.length ≤ bound) &&
      cand.all (fun v => cs.any fun cl => cl.contains v) &&
      cs.all (fun cl => cl.all fun a => cl.all fun b =>
        if a < b then isOrbPairBad c0_adj surv orb_pwits a b else true)
  | UKTree.kl ks sub =>
      let ac := allChords L
      let baseCh := picked.map fun i => ac.getD (surv.getD i 0) (0, 0)
      ks.all (fun kw => validSingleWit m L S (ac.getD (surv.getD kw.1 0) (0, 0) :: baseCh) kw.2) &&
      let kids := ks.map Prod.fst
      checkUKTree m L bound S c0_adj surv orb_pwits picked (cand.filter fun u => !(kids.contains u)) sub
  | UKTree.br v t1 t2 =>
      checkUKTree m L bound S c0_adj surv orb_pwits (v :: picked)
        (cand.filter fun u => u != v && !(isOrbPairBad c0_adj surv orb_pwits v u)) t1 &&
      checkUKTree m L bound S c0_adj surv orb_pwits picked
        (cand.filter fun u => u != v) t2

private lemma checkUKTree_sound {m L bound : ℕ} (hm : 5 ≤ m) (hL : 2 ≤ L)
    (S c0_adj surv : List ℕ) (orb_pwits : List (ℕ × ℕ × ℕ))
    (G : SimpleGraph (Fin (L + 1) ⊕ Fin L))
    (hc1 : ∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i))
    (hc2 : ∀ i : Fin L, G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩))
    (hno2m : ¬ (cycleGraph (2 * m) ⊑ G))
    (hS : ∀ y ∈ S, ∃ (hy : y < L), G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr ⟨y, hy⟩))
    (hsurv_lt : ∀ i : ℕ, i < surv.length → surv.getD i 0 < (allChords L).length)
    (P : ℕ → Prop)
    (hP_adj : ∀ i : ℕ, (hi : i < surv.length) → P i →
      let c := (allChords L).getD (surv.getD i 0) (0, 0)
      ∃ (h1 : c.1 < 2 * L) (h2 : c.2 < 2 * L),
        G.Adj (vertSingle L c.1 (by omega)) (vertSingle L c.2 (by omega)))
    (hpair_no : ∀ i j : ℕ, i < surv.length → j < surv.length →
      isOrbPairBad c0_adj surv orb_pwits i j = true → ¬ (P i ∧ P j))
    (t : UKTree) :
    ∀ (picked cand : List ℕ) (Act : Finset ℕ),
      (∀ i ∈ picked, i < surv.length ∧ P i) →
      (∀ i ∈ Act, i ∈ cand ∧ i < surv.length ∧ P i) →
      checkUKTree m L bound S c0_adj surv orb_pwits picked cand t = true →
      picked.length + Act.card ≤ bound := by
  induction t with
  | sz =>
    intro picked cand Act _ hAct hchk
    simp only [checkUKTree, decide_eq_true_eq] at hchk
    have hsub : Act ⊆ cand.toFinset := fun i hi => List.mem_toFinset.mpr (hAct i hi).1
    have hle : Act.card ≤ cand.length := (Finset.card_le_card hsub).trans (List.toFinset_card_le cand)
    omega
  | cl cs =>
    intro picked cand Act _ hAct hchk
    simp only [checkUKTree, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hsz, hcov⟩, hcl_ok⟩
    have hA_le : Act.card ≤ cs.length := by
      have hex : ∀ i ∈ Act, ∃ c : Fin cs.length, (cs[c.val]).contains i = true := by
        intro i hi
        have h1 := (List.all_eq_true.mp hcov) i (hAct i hi).1
        rw [List.any_eq_true] at h1
        obtain ⟨cl, hclm, hcont⟩ := h1
        obtain ⟨c, hc⟩ := List.mem_iff_get.mp hclm
        simp only [List.get_eq_getElem] at hc
        exact ⟨c, by simpa [hc] using hcont⟩
      choose f hf using hex
      by_cases hcs0 : cs.length = 0
      · have hA0 : Act = ∅ := by
          by_contra hne
          obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          have := (f i hi).isLt; omega
        rw [hA0]; simp
      · have hinj : Set.InjOn (fun i => if h : i ∈ Act then f i h else ⟨0, by omega⟩) (Act : Set ℕ) := by
          intro a ha b hb heq
          rw [Finset.mem_coe] at ha hb
          simp only [ha, hb, ↓reduceDIte] at heq
          by_contra hne
          have hca := hf a ha; have hcb := hf b hb; rw [← heq] at hcb
          have hcl_mem : cs[(f a ha).val] ∈ cs := List.getElem_mem _
          have hcl_pair := (List.all_eq_true.mp hcl_ok) _ hcl_mem
          have hal : a ∈ cs[(f a ha).val] := List.contains_iff_mem.mp hca
          have hbl : b ∈ cs[(f a ha).val] := List.contains_iff_mem.mp hcb
          rcases Nat.lt_or_gt_of_ne hne with hab | hba
          · have hp := (List.all_eq_true.mp ((List.all_eq_true.mp hcl_pair) a hal)) b hbl
            simp only [hab, ↓reduceIte] at hp
            exact hpair_no a b (hAct a ha).2.1 (hAct b hb).2.1 hp ⟨(hAct a ha).2.2, (hAct b hb).2.2⟩
          · have hp := (List.all_eq_true.mp ((List.all_eq_true.mp hcl_pair) b hbl)) a hal
            simp only [hba, ↓reduceIte] at hp
            exact hpair_no b a (hAct b hb).2.1 (hAct a ha).2.1 hp ⟨(hAct b hb).2.2, (hAct a ha).2.2⟩
        have hle := Finset.card_le_card_of_injOn
          (fun i => if h : i ∈ Act then f i h else ⟨0, by omega⟩)
          (fun i _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
        simpa only [Finset.card_univ, Fintype.card_fin] using hle
    omega
  | kl ks sub ih =>
    intro picked cand Act hpicked hAct hchk
    simp only [checkUKTree, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hkw_all, hsub_chk⟩
    refine ih picked (cand.filter fun u => !((ks.map Prod.fst).contains u)) Act hpicked ?_ hsub_chk
    intro i hi
    refine ⟨List.mem_filter.mpr ⟨(hAct i hi).1, ?_⟩, (hAct i hi).2⟩
    simp only [Bool.not_eq_true', Bool.eq_false_iff]
    intro hcont
    have hmf : i ∈ ks.map Prod.fst := List.contains_iff_mem.mp hcont
    rw [List.mem_map] at hmf
    obtain ⟨kw, hkwm, rfl⟩ := hmf
    have hwit := (List.all_eq_true.mp hkw_all) kw hkwm
    apply hno2m
    refine validSingleWit_sound hm hL G hc1 hc2 S hS _ ?_ kw.2 hwit
    intro c hc
    simp only [List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | ⟨j, hjm, rfl⟩
    · exact hP_adj kw.1 (hAct kw.1 hi).2.1 (hAct kw.1 hi).2.2
    · exact hP_adj j (hpicked j hjm).1 (hpicked j hjm).2
  | br v t1 t2 ih1 ih2 =>
    intro picked cand Act hpicked hAct hchk
    simp only [checkUKTree, Bool.and_eq_true] at hchk
    by_cases hv : v ∈ Act
    · have h1 := ih1 (v :: picked) (cand.filter fun u => u != v && !(isOrbPairBad c0_adj surv orb_pwits v u)) (Act.erase v)
        (fun i hi => by
          rcases List.mem_cons.mp hi with hiv | hip
          · rw [hiv]; exact (hAct v hv).2
          · exact hpicked i hip)
        (fun i hi => by
          rw [mem_erase] at hi
          refine ⟨List.mem_filter.mpr ⟨(hAct i hi.2).1, ?_⟩, (hAct i hi.2).2⟩
          rw [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', Bool.eq_false_iff]
          exact ⟨hi.1, fun hb => hpair_no v i (hAct v hv).2.1 (hAct i hi.2).2.1 hb ⟨(hAct v hv).2.2, (hAct i hi.2).2.2⟩⟩)
        hchk.1
      rw [List.length_cons, Finset.card_erase_of_mem hv] at h1
      have hpos : 1 ≤ Act.card := Finset.card_pos.mpr ⟨v, hv⟩
      omega
    · refine ih2 picked (cand.filter fun u => u != v) Act hpicked ?_ hchk.2
      intro i hi
      exact ⟨List.mem_filter.mpr ⟨(hAct i hi).1, bne_iff_ne.mpr (fun h => hv (h ▸ hi))⟩, (hAct i hi).2⟩

/- ### Section 5: Masks, Rotations & Left-Right Swap -/

private def isDfreeMask (L d mask : ℕ) : Bool :=
  (List.range L).all fun x =>
    if (mask >>> x) &&& 1 == 1 then
      (List.range d).all fun j => ((mask >>> ((x + (j + 2)) % L)) &&& 1) == 0
    else true

private def popcntL (L mask : ℕ) : ℕ :=
  (List.range L).foldl (fun acc x => acc + ((mask >>> x) &&& 1)) 0

private def rotMask (L r mk : ℕ) : ℕ :=
  (List.range L).foldl (fun acc i =>
    if ((mk >>> ((i + r) % L)) &&& 1) == 1 then acc ||| (1 <<< i) else acc) 0

private def isCanonRotMask (L mk : ℕ) : Bool :=
  (List.range L).all fun r => mk ≤ rotMask L r mk

private def filterRange2D (A B : ℕ) (p : ℕ → Bool) : List ℕ :=
  (List.range A).flatMap fun a =>
    ((List.range B).filter fun b => p (B * a + b)).map fun b => B * a + b

private lemma mem_filterRange2D {A B x : ℕ} (hB : 0 < B) (p : ℕ → Bool) :
    x ∈ filterRange2D A B p ↔ x < A * B ∧ p x = true := by
  unfold filterRange2D
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hx⟩
    rw [List.mem_range] at ha
    rw [List.mem_map] at hx; obtain ⟨b, hb, rfl⟩ := hx
    rw [List.mem_filter, List.mem_range] at hb
    refine ⟨?_, hb.2⟩
    have h1 : B * a + b < B * (a + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have hmul : B * (a + 1) ≤ B * A := Nat.mul_le_mul_left B (by omega)
    rw [Nat.mul_comm B A] at hmul; omega
  · rintro ⟨hx, hpx⟩
    refine ⟨x / B, List.mem_range.mpr ?_, List.mem_map.mpr ⟨x % B, ?_, by have := Nat.div_add_mod x B; omega⟩⟩
    · rw [Nat.div_lt_iff_lt_mul hB]; exact hx
    · rw [List.mem_filter, List.mem_range]
      have heq : B * (x / B) + x % B = x := Nat.div_add_mod x B
      exact ⟨Nat.mod_lt x hB, by rwa [heq]⟩

private lemma shift_and_one_eq (m x : ℕ) :
    (m >>> x) &&& 1 = if m.testBit x then 1 else 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  cases k with
  | zero => cases m.testBit x <;> simp [Nat.testBit_zero]
  | succ k => cases m.testBit x <;> simp [Nat.testBit_succ]

private lemma shift_and_one_beq_one (m x : ℕ) :
    (((m >>> x) &&& 1) == 1) = m.testBit x := by
  rw [shift_and_one_eq]; cases m.testBit x <;> rfl

private lemma shift_and_one_beq_zero (m x : ℕ) :
    (((m >>> x) &&& 1) == 0) = !(m.testBit x) := by
  rw [shift_and_one_eq]; cases m.testBit x <;> rfl

private lemma foldl_or_bit (n : ℕ) (p : ℕ → Bool) :
    let res := (List.range n).foldl (fun acc x => if p x then acc ||| (1 <<< x) else acc) 0
    res < 2 ^ n ∧ ∀ k : ℕ, res.testBit k = (decide (k < n) && p k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    dsimp only at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set prev := (List.range n).foldl (fun acc x => if p x then acc ||| (1 <<< x) else acc) 0
    obtain ⟨hlt, hbit⟩ := ih
    have hpow : 1 <<< n = 2 ^ n := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    by_cases hpn : p n = true
    · simp only [hpn, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · have hlt1 : prev < 2 ^ (n + 1) := lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
        have hlt2 : 1 <<< n < 2 ^ (n + 1) := by rw [hpow, Nat.pow_succ]; omega
        exact Nat.or_lt_two_pow hlt1 hlt2
      · intro k
        rw [Nat.testBit_or, hbit k, hpow, Nat.testBit_two_pow]
        by_cases hkn : k < n
        · have hk1 : k < n + 1 := by omega
          have hne : n ≠ k := by omega
          simp [hkn, hk1, hne]
        · by_cases hkeq : k = n
          · subst hkeq; simp [hpn]
          · have h1 : ¬ (k < n + 1) := by omega
            have hne : n ≠ k := by omega
            simp [hkn, h1, hne]
    · have hpf : p n = false := Bool.eq_false_iff.mpr hpn
      simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)), ?_⟩
      intro k; rw [hbit k]
      by_cases hkn : k < n
      · have hk1 : k < n + 1 := by omega
        simp [hkn, hk1]
      · by_cases hkeq : k = n
        · subst hkeq; simp [hpf]
        · have h1 : ¬ (k < n + 1) := by omega
          simp [hkn, h1]

private noncomputable def maskOfFin (L : ℕ) (A : Finset (Fin L)) : ℕ :=
  (List.range L).foldl (fun acc (x : ℕ) => if h : x < L then if ⟨x, h⟩ ∈ A then acc ||| (1 <<< x) else acc else acc) 0

private lemma maskOfFin_spec (L : ℕ) (A : Finset (Fin L)) :
    maskOfFin L A < 2 ^ L ∧
    ∀ k : ℕ, (maskOfFin L A).testBit k = (decide (k < L) && decide (∃ hk : k < L, ⟨k, hk⟩ ∈ A)) := by
  have h := foldl_or_bit L (fun x => decide (∃ hx : x < L, ⟨x, hx⟩ ∈ A))
  have heq : maskOfFin L A = (List.range L).foldl (fun acc x =>
      if decide (∃ hx : x < L, ⟨x, hx⟩ ∈ A) then acc ||| (1 <<< x) else acc) 0 := by
    unfold maskOfFin
    congr 1; funext acc x
    by_cases hx : x < L
    · by_cases hmem : ⟨x, hx⟩ ∈ A
      · simp [hx, hmem]
      · simp [hx, hmem]
    · simp [hx]
  rw [heq]; exact h

private lemma popcntL_aux (n mask : ℕ) :
    (List.range n).foldl (fun acc x => acc + ((mask >>> x) &&& 1)) 0 =
      ((Finset.range n).filter fun x => mask.testBit x).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.range_add_one, Finset.filter_insert, shift_and_one_eq]
    by_cases h : mask.testBit n = true
    · simp only [h, ↓reduceIte]; rw [Finset.card_insert_of_notMem (by simp)]
    · have hf : mask.testBit n = false := Bool.eq_false_iff.mpr h; simp [hf]

private lemma popcntL_maskOfFin (L : ℕ) (A : Finset (Fin L)) :
    popcntL L (maskOfFin L A) = A.card := by
  unfold popcntL; rw [popcntL_aux]
  refine Finset.card_bij (fun x hx => ⟨x, Finset.mem_range.mp (mem_filter.mp hx).1⟩) ?_ ?_ ?_
  · intro x hx; rw [mem_filter, Finset.mem_range] at hx
    have hb := (maskOfFin_spec L A).2 x
    rw [hx.2] at hb; simp [hx.1] at hb; exact hb
  · intro x1 _ x2 _ heq; exact congrArg Fin.val heq
  · intro z hz; refine ⟨z.val, mem_filter.mpr ⟨Finset.mem_range.mpr z.isLt, ?_⟩, rfl⟩
    rw [(maskOfFin_spec L A).2 z.val]; simp [z.isLt, hz]

private lemma mem_maskToList_maskOfFin (L : ℕ) (A : Finset (Fin L)) (x : ℕ) :
    x ∈ maskToList L (maskOfFin L A) ↔ ∃ hx : x < L, ⟨x, hx⟩ ∈ A := by
  unfold maskToList
  rw [List.mem_filter, List.mem_range, shift_and_one_beq_one, (maskOfFin_spec L A).2 x]
  by_cases hx : x < L
  · simp [hx]
  · simp [hx]

private lemma isDfreeMask_of_no_rr {V : Type*} {m d : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (G : SimpleGraph V) (emb : Fin (m + d) ⊕ Fin (m + d) → V) (hemb : Function.Injective emb)
    (hc1 : ∀ i : Fin (m + d), G.Adj (emb (Sum.inl i)) (emb (Sum.inr i)))
    (hc2 : ∀ i : Fin (m + d), G.Adj (emb (Sum.inr i))
      (emb (Sum.inl ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by omega)⟩)))
    (hno : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cycleGraph (2 * k) ⊑ G))
    (u_ext : V) (hu_out : ∀ w, emb w ≠ u_ext)
    (S : Finset (Fin (m + d))) (hS : ∀ y ∈ S, G.Adj u_ext (emb (Sum.inr y))) :
    isDfreeMask (m + d) d (maskOfFin (m + d) S) = true := by
  let L := m + d
  unfold isDfreeMask
  rw [List.all_eq_true]; intro x hx; rw [List.mem_range] at hx
  have hxL : x < L := hx
  rw [shift_and_one_beq_one, (maskOfFin_spec L S).2 x]
  have hbitx : (decide (x < L) && decide (∃ h : x < L, ⟨x, h⟩ ∈ S)) = decide ((⟨x, hxL⟩ : Fin L) ∈ S) := by
    by_cases h : (⟨x, hxL⟩ : Fin L) ∈ S
    · have hex : ∃ h' : x < L, ⟨x, h'⟩ ∈ S := ⟨hxL, h⟩
      rw [decide_eq_true hxL, decide_eq_true hex, decide_eq_true h]; rfl
    · have hnex : ¬ (∃ h' : x < L, ⟨x, h'⟩ ∈ S) := fun ⟨_, h'⟩ => h h'
      rw [decide_eq_true hxL, decide_eq_false hnex, decide_eq_false h]; rfl
  rw [hbitx]
  by_cases hxS : (⟨x, hxL⟩ : Fin L) ∈ S
  · simp only [hxS, decide_true, ↓reduceIte]
    rw [List.all_eq_true]; intro j hj; rw [List.mem_range] at hj
    have hmod : (x + (j + 2)) % L < L := Nat.mod_lt _ (by omega)
    rw [shift_and_one_beq_zero, (maskOfFin_spec L S).2 ((x + (j + 2)) % L)]
    simp only [hmod, decide_true, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not]
    rintro ⟨_, hyS⟩
    -- Build C_{2*(L - (j + 1))} using u_ext + long arc from 2*y+1 to 2*x+1!
    let k := L - (j + 1)
    have hk_ge : m ≤ k := by omega
    have hk_lt : k < L := by omega
    let y : Fin L := ⟨(x + (j + 2)) % L, hmod⟩
    -- Walk around C_{2L} from (2*y+1) forwards (+1) to (2*x+1): length is 2*(L - (j + 2)) = 2*k - 2!
    let len := 2 * k - 2
    let f : Fin (2 * k) → V := fun i =>
      if h0 : i.val = 0 then u_ext
      else emb (vertC L ((2 * y.val + 1 + (i.val - 1)) % (2 * L)) (Nat.mod_lt _ (by omega)))
    apply hno k hk_ge hk_lt
    haveI : NeZero (2 * k) := ⟨by omega⟩
    refine cycleGraph_of_seq (by omega) f ?_ ?_
    · intro a b hab
      dsimp only [f] at hab
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
      · exact Fin.ext (by omega)
      · simp only [ha0, hb0, ↓reduceDIte] at hab; exact False.elim (hu_out _ hab.symm)
      · simp only [ha0, hb0, ↓reduceDIte] at hab; exact False.elim (hu_out _ hab)
      · simp only [ha0, hb0, ↓reduceDIte] at hab
        have hvc := hemb hab
        have heq := vertC_inj L _ _ _ _ hvc
        have hlt1 : a.val - 1 < 2 * L := by omega
        have hlt2 : b.val - 1 < 2 * L := by omega
        have hcancel : ∀ u v : ℕ, u < 2 * L → v < 2 * L →
            (2 * y.val + 1 + u) % (2 * L) = (2 * y.val + 1 + v) % (2 * L) → u = v := by
          intro u v hu hv h
          have h2y : 2 * y.val + 1 < 2 * L := by have := y.isLt; omega
          by_cases h1 : 2 * y.val + 1 + u < 2 * L <;> by_cases h2 : 2 * y.val + 1 + v < 2 * L
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at h; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
        have := hcancel (a.val - 1) (b.val - 1) hlt1 hlt2 heq
        exact Fin.ext (by omega)
    · intro i
      have hsucc : (i + 1).val = (i.val + 1) % (2 * k) := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * k)]
      by_cases hi0 : i.val = 0
      · have h1v : (i + 1).val = 1 := by rw [hsucc, hi0]; exact Nat.mod_eq_of_lt (by omega)
        have h1ne : (i + 1).val ≠ 0 := by omega
        dsimp only [f]; simp only [hi0, h1ne, ↓reduceDIte, h1v, Nat.sub_self, Nat.add_zero]
        have hm1 : (2 * y.val + 1) % (2 * L) = 2 * y.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hvy : vertC L ((2 * y.val + 1) % (2 * L)) (Nat.mod_lt _ (by omega)) = Sum.inr y := by
          simpa only [hm1] using vertC_inr L y.val y.isLt
        rw [hvy]; exact hS y hyS
      · by_cases hlast : i.val = 2 * k - 1
        · have h0v : (i + 1).val = 0 := by
            rw [hsucc, hlast, show 2 * k - 1 + 1 = 2 * k by omega, Nat.mod_self]
          dsimp only [f]; simp only [hi0, h0v, ↓reduceDIte]
          have hmod_end : (2 * y.val + 1 + (i.val - 1)) % (2 * L) = 2 * x + 1 := by
            have hy_eq : 2 * y.val = (2 * x + 2 * (j + 2)) % (2 * L) := by
              dsimp only [y]; rw [← Nat.mul_mod_mul_left]; congr 1; omega
            have h1 : (2 * y.val + 1 + (i.val - 1)) % (2 * L) =
                (2 * x + 2 * (j + 2) + 1 + (2 * k - 2)) % (2 * L) := by
              rw [hy_eq, hlast]
              have hsub : 2 * k - 1 - 1 = 2 * k - 2 := by omega
              rw [hsub]; simp only [Nat.add_mod, Nat.mod_mod]
            rw [h1]
            have h2 : 2 * x + 2 * (j + 2) + 1 + (2 * k - 2) = (2 * x + 1) + 2 * L := by omega
            rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hvx : vertC L ((2 * y.val + 1 + (i.val - 1)) % (2 * L)) (Nat.mod_lt _ (by omega)) = Sum.inr ⟨x, hx⟩ := by
            simpa only [hmod_end] using vertC_inr L x hx
          rw [hvx]; exact (hS ⟨x, hx⟩ hxS).symm
        · have h1v : (i + 1).val = i.val + 1 := by rw [hsucc]; exact Nat.mod_eq_of_lt (by omega)
          have h1ne : (i + 1).val ≠ 0 := by omega
          dsimp only [f]; simp only [hi0, h1ne, ↓reduceDIte, h1v]
          have hstep_mod : ((2 * y.val + 1 + (i.val - 1)) % (2 * L) + 1) % (2 * L) =
              (2 * y.val + 1 + (i.val + 1 - 1)) % (2 * L) := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
          exact isStepC_adj (by omega) G emb hc1 hc2 [] (fun _ h => by cases h) _ _
            (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
            (by unfold isStepC; rw [Bool.or_eq_true, Bool.or_eq_true]; left; left; rw [beq_iff_eq]; exact hstep_mod)
  · simp only [hxS, decide_false, Bool.false_eq_true, ↓reduceIte]

private lemma isDfreeMask_of_no_ll {V : Type*} {m d : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (G : SimpleGraph V) (emb : Fin (m + d) ⊕ Fin (m + d) → V) (hemb : Function.Injective emb)
    (hc1 : ∀ i : Fin (m + d), G.Adj (emb (Sum.inl i)) (emb (Sum.inr i)))
    (hc2 : ∀ i : Fin (m + d), G.Adj (emb (Sum.inr i))
      (emb (Sum.inl ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by omega)⟩)))
    (hno : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cycleGraph (2 * k) ⊑ G))
    (v_ext : V) (hv_out : ∀ w, emb w ≠ v_ext)
    (T : Finset (Fin (m + d))) (hT : ∀ x ∈ T, G.Adj (emb (Sum.inl x)) v_ext) :
    isDfreeMask (m + d) d (maskOfFin (m + d) T) = true := by
  -- Swap Left and Right via emb' (inl i) = emb (inr (L-1-i)), emb' (inr j) = emb (inl (L-1-j))!
  let L := m + d
  let rev : Fin L → Fin L := fun i => ⟨L - 1 - i.val, by omega⟩
  have hrev_inv : ∀ i : Fin L, rev (rev i) = i := fun i => Fin.ext (by dsimp [rev]; omega)
  let emb' : Fin L ⊕ Fin L → V := fun w => match w with
    | Sum.inl i => emb (Sum.inr (rev i))
    | Sum.inr j => emb (Sum.inl (rev j))
  have hemb' : Function.Injective emb' := by
    intro a b h
    cases a <;> cases b <;> dsimp only [emb'] at h <;> have h1 := hemb h <;> simp at h1
    · exact congrArg Sum.inl (by have := congrArg rev h1; rwa [hrev_inv, hrev_inv] at this)
    · exact congrArg Sum.inr (by have := congrArg rev h1; rwa [hrev_inv, hrev_inv] at this)
  have hc1' : ∀ i : Fin L, G.Adj (emb' (Sum.inl i)) (emb' (Sum.inr i)) := fun i => (hc1 (rev i)).symm
  have hc2' : ∀ i : Fin L, G.Adj (emb' (Sum.inr i)) (emb' (Sum.inl ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) := by
    intro i
    dsimp only [emb', rev]
    have hstep : (L - 1 - (i.val + 1) % L + 1) % (m + d) = L - 1 - i.val := by
      change (L - 1 - (i.val + 1) % L + 1) % L = L - 1 - i.val
      by_cases hlast : i.val + 1 < L
      · rw [Nat.mod_eq_of_lt hlast]
        have : L - 1 - (i.val + 1) + 1 = L - 1 - i.val := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      · have hiL : i.val + 1 = L := by omega
        rw [hiL, Nat.mod_self, Nat.sub_zero]
        have : L - 1 + 1 = L := by omega
        rw [this, Nat.mod_self]; omega
    have h := (hc2 ⟨L - 1 - (i.val + 1) % L, by omega⟩).symm
    simpa only [hstep] using h
  have hv_out' : ∀ w, emb' w ≠ v_ext := fun w => by cases w <;> exact hv_out _
  let T' : Finset (Fin L) := T.image rev
  have hT'_adj : ∀ y ∈ T', G.Adj v_ext (emb' (Sum.inr y)) := by
    intro y hy; rw [mem_image] at hy; obtain ⟨x, hxT, rfl⟩ := hy
    dsimp only [emb']; rw [hrev_inv]; exact (hT x hxT).symm
  have hdf' := isDfreeMask_of_no_rr hm hd G emb' hemb' hc1' hc2' hno v_ext hv_out' T' hT'_adj
  -- Reversing T back to T preserves {2..d+1}-freeness!
  unfold isDfreeMask at hdf' ⊢
  rw [List.all_eq_true] at hdf' ⊢
  intro x hx; rw [List.mem_range] at hx
  have hxL : x < L := hx
  rw [shift_and_one_beq_one, (maskOfFin_spec L T).2 x]
  have hbitx : (decide (x < L) && decide (∃ h : x < L, ⟨x, h⟩ ∈ T)) = decide ((⟨x, hxL⟩ : Fin L) ∈ T) := by
    by_cases h : (⟨x, hxL⟩ : Fin L) ∈ T
    · have hex : ∃ h' : x < L, ⟨x, h'⟩ ∈ T := ⟨hxL, h⟩
      rw [decide_eq_true hxL, decide_eq_true hex, decide_eq_true h]; rfl
    · have hnex : ¬ (∃ h' : x < L, ⟨x, h'⟩ ∈ T) := fun ⟨_, h'⟩ => h h'
      rw [decide_eq_true hxL, decide_eq_false hnex, decide_eq_false h]; rfl
  rw [hbitx]
  by_cases hxT : (⟨x, hxL⟩ : Fin L) ∈ T
  · simp only [hxT, decide_true, ↓reduceIte]
    rw [List.all_eq_true]; intro j hj; rw [List.mem_range] at hj
    have hmod : (x + (j + 2)) % L < L := Nat.mod_lt _ (by omega)
    rw [shift_and_one_beq_zero, (maskOfFin_spec L T).2 ((x + (j + 2)) % L)]
    simp only [hmod, decide_true, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not]
    rintro ⟨_, hyT⟩
    -- In T', rev y and rev x differ by j + 2!
    let y0 := (x + (j + 2)) % L
    have hy0_lt : y0 < L := hmod
    have hry : L - 1 - y0 < L := by omega
    have hrx : L - 1 - x < L := by omega
    have hmem_ry : (⟨L - 1 - y0, hry⟩ : Fin L) ∈ T' :=
      mem_image.mpr ⟨⟨y0, hy0_lt⟩, hyT, rfl⟩
    have hmem_rx : (⟨L - 1 - x, hrx⟩ : Fin L) ∈ T' :=
      mem_image.mpr ⟨⟨x, hx⟩, hxT, rfl⟩
    have h1 := hdf' (L - 1 - y0) (List.mem_range.mpr hry)
    rw [shift_and_one_beq_one, (maskOfFin_spec L T').2 (L - 1 - y0)] at h1
    have hex' : ∃ h : L - 1 - y0 < L, ⟨L - 1 - y0, h⟩ ∈ T' := ⟨hry, hmem_ry⟩
    rw [decide_eq_true hry, decide_eq_true hex'] at h1
    simp only [Bool.true_and, ↓reduceIte] at h1
    have h2 := (List.all_eq_true.mp h1) j (List.mem_range.mpr hj)
    rw [shift_and_one_beq_zero, (maskOfFin_spec L T').2 ((L - 1 - y0 + (j + 2)) % L)] at h2
    have hsum_eq : (L - 1 - y0 + (j + 2)) % L = L - 1 - x := by
      dsimp only [y0]
      by_cases hlt : x + (j + 2) < L
      · rw [Nat.mod_eq_of_lt hlt]
        have : L - 1 - (x + (j + 2)) + (j + 2) = L - 1 - x := by omega
        rw [this, Nat.mod_eq_of_lt hrx]
      · have hsub : (x + (j + 2)) % L = x + (j + 2) - L :=
          (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
        rw [hsub]
        have : L - 1 - (x + (j + 2) - L) + (j + 2) = (L - 1 - x) + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hrx]
    rw [hsum_eq] at h2
    have hex2 : ∃ h : L - 1 - x < L, ⟨L - 1 - x, h⟩ ∈ T' := ⟨hrx, hmem_rx⟩
    rw [decide_eq_true hrx, decide_eq_true hex2] at h2
    simp at h2
  · simp only [hxT, decide_false, Bool.false_eq_true, ↓reduceIte]

private lemma exists_canon_rot (L : ℕ) (hL : 0 < L) (mk : ℕ) :
    ∃ r : ℕ, r < L ∧ isCanonRotMask L (rotMask L r mk) = true := by
  have hne : ((Finset.range L).image (fun r => rotMask L r mk)).Nonempty :=
    ⟨rotMask L 0 mk, mem_image.mpr ⟨0, Finset.mem_range.mpr hL, rfl⟩⟩
  obtain ⟨m0, hm0_mem, hm0_min⟩ := Finset.exists_min_image _ id hne
  rw [mem_image] at hm0_mem
  obtain ⟨r, hr, hrm⟩ := hm0_mem
  rw [Finset.mem_range] at hr
  refine ⟨r, hr, ?_⟩
  unfold isCanonRotMask
  rw [List.all_eq_true]; intro s hs; rw [List.mem_range] at hs
  rw [decide_eq_true_eq]
  have hcomp : rotMask L s (rotMask L r mk) = rotMask L ((s + r) % L) mk := by
    apply Nat.eq_of_testBit_eq; intro k
    unfold rotMask
    have hb1 := (foldl_or_bit L (fun i =>
      (((foldl_or_bit L (fun j => ((mk >>> ((j + r) % L)) &&& 1) == 1) |> fun _ =>
        (List.range L).foldl (fun acc j => if (((mk >>> ((j + r) % L)) &&& 1) == 1) then acc ||| (1 <<< j) else acc) 0)
        >>> ((i + s) % L)) &&& 1) == 1)).2 k
    have hb_inner := (foldl_or_bit L (fun j => ((mk >>> ((j + r) % L)) &&& 1) == 1)).2
    have hb_lhs := (foldl_or_bit L (fun i =>
      ((((List.range L).foldl (fun acc j => if (((mk >>> ((j + r) % L)) &&& 1) == 1) then acc ||| (1 <<< j) else acc) 0)
        >>> ((i + s) % L)) &&& 1) == 1)).2 k
    have hb_rhs := (foldl_or_bit L (fun i => ((mk >>> ((i + (s + r) % L) % L)) &&& 1) == 1)).2 k
    rw [hb_lhs, hb_rhs]
    by_cases hk : k < L
    · simp only [hk, decide_true, Bool.true_and]
      rw [shift_and_one_beq_one, hb_inner ((k + s) % L)]
      have hks := Nat.mod_lt (k + s) hL
      simp only [hks, decide_true, Bool.true_and]
      have hmod : ((k + s) % L + r) % L = (k + (s + r) % L) % L := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [Nat.add_mod k ((s + r) % L), Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      rw [hmod]
    · simp [hk]
  rw [hcomp, hrm]
  exact hm0_min (rotMask L ((s + r) % L) mk) (mem_image.mpr ⟨(s + r) % L, Finset.mem_range.mpr (Nat.mod_lt _ hL), rfl⟩)

private lemma rotMask_maskOfFin (L r : ℕ) (hL : 0 < L) (A : Finset (Fin L)) :
    rotMask L r (maskOfFin L A) =
      maskOfFin L (Finset.univ.filter fun i : Fin L => ⟨(i.val + r) % L, Nat.mod_lt _ hL⟩ ∈ A) := by
  apply Nat.eq_of_testBit_eq; intro k
  unfold rotMask
  rw [(foldl_or_bit L _).2 k, (maskOfFin_spec L _).2 k]
  by_cases hk : k < L
  · simp only [hk, decide_true, Bool.true_and]
    rw [shift_and_one_beq_one, (maskOfFin_spec L A).2 ((k + r) % L)]
    have hkr := Nat.mod_lt (k + r) hL
    simp only [hkr, decide_true, Bool.true_and]
    by_cases hmem : (⟨(k + r) % L, hkr⟩ : Fin L) ∈ A
    · have h1 : ∃ h : (k + r) % L < L, ⟨(k + r) % L, h⟩ ∈ A := ⟨hkr, hmem⟩
      have h2 : ∃ h : k < L, (⟨k, h⟩ : Fin L) ∈ Finset.univ.filter (fun i : Fin L => ⟨(i.val + r) % L, Nat.mod_lt _ hL⟩ ∈ A) :=
        ⟨hk, mem_filter.mpr ⟨mem_univ _, hmem⟩⟩
      simp [h1, h2]
    · have h1 : ¬ (∃ h : (k + r) % L < L, ⟨(k + r) % L, h⟩ ∈ A) := fun ⟨_, h⟩ => hmem h
      have h2 : ¬ (∃ h : k < L, (⟨k, h⟩ : Fin L) ∈ Finset.univ.filter (fun i : Fin L => ⟨(i.val + r) % L, Nat.mod_lt _ hL⟩ ∈ A)) :=
        fun ⟨_, h⟩ => hmem (mem_filter.mp h).2
      simp [h1, h2]
  · simp [hk]

/- ### Section 6: Universal Entry-Level Certification Theorem -/

private def checkEntryOrbs (m d tgt wA wY : ℕ) (E_ell : List ℕ)
    (c0_bad1 : List (ℕ × ℕ)) (c0_adj : List ℕ) (orbs : List OrbitCert) : Bool :=
  let L := m + d
  let sList := filterRange2D (1 <<< (L - 6)) 64 fun mk =>
    isDfreeMask L d mk && (popcntL L mk == wA) && isCanonRotMask L mk
  let tList := if wY == 0 then [0] else filterRange2D (1 <<< (L - 6)) 64 fun mk =>
    isDfreeMask L d mk && (popcntL L mk == wY)
  sList.all (fun sm => tList.all fun tm =>
    hasZeroChordRL m d (maskToList L sm) (maskToList L tm) E_ell ||
    orbs.any fun o => o.sMask == sm && o.tMask == tm) &&
  orbs.all (fun o => checkOrbitCert m d tgt E_ell c0_bad1 c0_adj o)

private lemma checkEntryOrbs_of_parts (m d tgt wA wY : ℕ) (E_ell : List ℕ)
    (c0_bad1 : List (ℕ × ℕ)) (c0_adj : List ℕ) (orbs : List OrbitCert)
    (hcov : ((filterRange2D (1 <<< (m + d - 6)) 64 fun mk =>
        isDfreeMask (m + d) d mk && (popcntL (m + d) mk == wA) && isCanonRotMask (m + d) mk).all
      fun sm => (if wY == 0 then [0] else filterRange2D (1 <<< (m + d - 6)) 64 fun mk =>
        isDfreeMask (m + d) d mk && (popcntL (m + d) mk == wY)).all fun tm =>
      hasZeroChordRL m d (maskToList (m + d) sm) (maskToList (m + d) tm) E_ell ||
      orbs.any fun o => o.sMask == sm && o.tMask == tm) = true)
    (hall : ∀ o ∈ orbs, checkOrbitCert m d tgt E_ell c0_bad1 c0_adj o = true) :
    checkEntryOrbs m d tgt wA wY E_ell c0_bad1 c0_adj orbs = true := by
  unfold checkEntryOrbs; dsimp only; rw [Bool.and_eq_true]; exact ⟨hcov, List.all_eq_true.mpr hall⟩

private lemma entryOrbs_sound {V : Type*} {m d tgt wA wY : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (hL11 : m + d ≤ 11) (h2L : 2 * (m + d) ≤ tgt)
    (c0_bad1 : List (ℕ × ℕ)) (c0_bad2 : List (ℕ × ℕ × ℕ)) (c0_adj : List ℕ)
    (hc0_1 : c0_bad1.all (fun p => p.1 < (allChords (m + d)).length &&
      checkRecipe m d [] [] [] [(allChords (m + d)).getD p.1 (0, 0)] p.2) = true)
    (hc0_2 : c0_bad2.all (fun t => t.1 < (allChords (m + d)).length && t.2.1 < (allChords (m + d)).length &&
      checkRecipe m d [] [] [] [(allChords (m + d)).getD t.1 (0, 0), (allChords (m + d)).getD t.2.1 (0, 0)] t.2.2) = true)
    (hc0_adj : (List.range (allChords (m + d)).length).all (fun i =>
      (List.range (allChords (m + d)).length).all fun j =>
        if isAdjBit c0_adj i j then
          c0_bad2.any fun t => (t.1 == i && t.2.1 == j) || (t.1 == j && t.2.1 == i)
        else true) = true)
    (E_ell : List ℕ) (orbs : List OrbitCert)
    (hchk : checkEntryOrbs m d tgt wA wY E_ell c0_bad1 c0_adj orbs = true)
    (G : SimpleGraph V) (emb : Fin (m + d) ⊕ Fin (m + d) → V) (hemb : Function.Injective emb)
    (hc1 : ∀ i : Fin (m + d), G.Adj (emb (Sum.inl i)) (emb (Sum.inr i)))
    (hc2 : ∀ i : Fin (m + d), G.Adj (emb (Sum.inr i))
      (emb (Sum.inl ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by omega)⟩)))
    (hno : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cycleGraph (2 * k) ⊑ G))
    (u_ext v_ext : V) (hu_out : ∀ w, emb w ≠ u_ext) (hv_out : ∀ w, emb w ≠ v_ext)
    (S T : Finset (Fin (m + d))) (hSc : S.card = wA) (hTc : T.card = wY)
    (hS : ∀ y ∈ S, G.Adj u_ext (emb (Sum.inr y)))
    (hT : ∀ x ∈ T, G.Adj (emb (Sum.inl x)) v_ext)
    (hP : ∀ ell ∈ E_ell, ∃ P : G.Walk u_ext v_ext, P.IsPath ∧ P.length = 2 * ell - 1 ∧
      ∀ z ∈ P.support, ∀ w, emb w ≠ z) :
    (Finset.univ.filter fun p : Fin (m + d) × Fin (m + d) =>
      G.Adj (emb (Sum.inl p.1)) (emb (Sum.inr p.2))).card ≤ tgt := by
  let L := m + d
  have hL0 : 0 < L := by omega
  -- Rotate emb by r so that S' has canonical mask!
  obtain ⟨r, hr, hcan⟩ := exists_canon_rot L hL0 (maskOfFin L S)
  let rotF : Fin L → Fin L := fun i => ⟨(i.val + r) % L, Nat.mod_lt _ hL0⟩
  have hrot_inj : Function.Injective rotF := by
    intro a b h
    have hv := congrArg Fin.val h; dsimp only [rotF] at hv
    have ha := a.isLt; have hb := b.isLt
    apply Fin.ext
    by_cases h1 : a.val + r < L <;> by_cases h2 : b.val + r < L
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hrot_bij : Function.Bijective rotF := Finite.injective_iff_bijective.mp hrot_inj
  let emb' : Fin L ⊕ Fin L → V := fun w => match w with
    | Sum.inl i => emb (Sum.inl (rotF i))
    | Sum.inr j => emb (Sum.inr (rotF j))
  have hemb' : Function.Injective emb' := by
    intro a b h
    cases a <;> cases b <;> dsimp only [emb'] at h <;> have h1 := hemb h <;> simp at h1
    · exact congrArg Sum.inl (hrot_inj h1)
    · exact congrArg Sum.inr (hrot_inj h1)
  have hc1' : ∀ i : Fin L, G.Adj (emb' (Sum.inl i)) (emb' (Sum.inr i)) := fun i => hc1 (rotF i)
  have hc2' : ∀ i : Fin L, G.Adj (emb' (Sum.inr i))
      (emb' (Sum.inl ⟨(i.val + 1) % L, Nat.mod_lt _ hL0⟩)) := by
    intro i; dsimp only [emb', rotF]
    have hmod : ((i.val + 1) % L + r) % L = ((i.val + r) % L + 1) % L := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.add_mod ((i.val + r) % L) 1, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    simpa only [hmod] using hc2 (rotF i)
  have hu_out' : ∀ w, emb' w ≠ u_ext := fun w => by cases w <;> exact hu_out _
  have hv_out' : ∀ w, emb' w ≠ v_ext := fun w => by cases w <;> exact hv_out _
  have hP' : ∀ ell ∈ E_ell, ∃ P : G.Walk u_ext v_ext, P.IsPath ∧ P.length = 2 * ell - 1 ∧
      ∀ z ∈ P.support, ∀ w, emb' w ≠ z := by
    intro ell hell; obtain ⟨P, hp1, hp2, hp3⟩ := hP ell hell
    exact ⟨P, hp1, hp2, fun z hz w => by cases w <;> exact hp3 z hz _⟩
  let S' : Finset (Fin L) := Finset.univ.filter fun i : Fin L => rotF i ∈ S
  let T' : Finset (Fin L) := Finset.univ.filter fun i : Fin L => rotF i ∈ T
  have hS'_card : S'.card = wA := by
    rw [← hSc]
    refine Finset.card_bij (fun i _ => rotF i) ?_ ?_ ?_
    · intro i hi; exact (mem_filter.mp hi).2
    · intro a _ b _ h; exact hrot_inj h
    · intro y hy; obtain ⟨i, hi⟩ := hrot_bij.2 y
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, by rwa [hi]⟩, hi⟩
  have hT'_card : T'.card = wY := by
    rw [← hTc]
    refine Finset.card_bij (fun i _ => rotF i) ?_ ?_ ?_
    · intro i hi; exact (mem_filter.mp hi).2
    · intro a _ b _ h; exact hrot_inj h
    · intro y hy; obtain ⟨i, hi⟩ := hrot_bij.2 y
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, by rwa [hi]⟩, hi⟩
  have hS'_adj : ∀ y ∈ S', G.Adj u_ext (emb' (Sum.inr y)) := fun y hy => hS (rotF y) (mem_filter.mp hy).2
  have hT'_adj : ∀ x ∈ T', G.Adj (emb' (Sum.inl x)) v_ext := fun x hx => hT (rotF x) (mem_filter.mp hx).2
  have hE_eq : (Finset.univ.filter fun p : Fin L × Fin L => G.Adj (emb (Sum.inl p.1)) (emb (Sum.inr p.2))).card =
      (Finset.univ.filter fun p : Fin L × Fin L => G.Adj (emb' (Sum.inl p.1)) (emb' (Sum.inr p.2))).card := by
    symm
    refine Finset.card_bij (fun p _ => (rotF p.1, rotF p.2)) ?_ ?_ ?_
    · intro p hp; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
    · intro p1 _ p2 _ h; exact Prod.ext (hrot_inj (congrArg Prod.fst h)) (hrot_inj (congrArg Prod.snd h))
    · intro q hq; obtain ⟨a, ha⟩ := hrot_bij.2 q.1; obtain ⟨b, hb⟩ := hrot_bij.2 q.2
      refine ⟨(a, b), mem_filter.mpr ⟨mem_univ _, ?_⟩, Prod.ext ha hb⟩
      dsimp only [emb']; rw [ha, hb]; exact (mem_filter.mp hq).2
  rw [hE_eq]
  -- Now sm = maskOfFin L S' and tm = maskOfFin L T' are in sList and tList!
  let sm := maskOfFin L S'
  let tm := maskOfFin L T'
  have hsm_rot : sm = rotMask L r (maskOfFin L S) := (rotMask_maskOfFin L r hL0 S).symm
  have hsm_can : isCanonRotMask L sm = true := by rw [hsm_rot]; exact hcan
  have hsm_df : isDfreeMask L d sm = true := isDfreeMask_of_no_rr hm hd G emb' hemb' hc1' hc2' hno u_ext hu_out' S' hS'_adj
  have htm_df : isDfreeMask L d tm = true := isDfreeMask_of_no_ll hm hd G emb' hemb' hc1' hc2' hno v_ext hv_out' T' hT'_adj
  have hpowL : (1 <<< (L - 6)) * 64 = 2 ^ L := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, show (64 : ℕ) = 2 ^ 6 by norm_num, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have hsm_lt : sm < 2 ^ L := (maskOfFin_spec L S').1
  have htm_lt : tm < 2 ^ L := (maskOfFin_spec L T').1
  unfold checkEntryOrbs at hchk
  dsimp only at hchk
  rw [Bool.and_eq_true] at hchk
  rcases hchk with ⟨hcov, horbs_ok⟩
  have hsm_in : sm ∈ filterRange2D (1 <<< (L - 6)) 64 (fun mk =>
      isDfreeMask L d mk && (popcntL L mk == wA) && isCanonRotMask L mk) := by
    rw [mem_filterRange2D (by omega), hpowL]
    refine ⟨hsm_lt, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨hsm_df, by rw [popcntL_maskOfFin, hS'_card]⟩, hsm_can⟩
  have htm_in : tm ∈ (if wY == 0 then [0] else filterRange2D (1 <<< (L - 6)) 64 fun mk =>
      isDfreeMask L d mk && (popcntL L mk == wY)) := by
    by_cases hwY0 : wY = 0
    · simp only [hwY0, beq_self_eq_true, ↓reduceIte, List.mem_singleton]
      have hTe : T' = ∅ := Finset.card_eq_zero.mp (hT'_card.trans hwY0)
      apply Nat.eq_of_testBit_eq; intro k
      rw [(maskOfFin_spec L T').2 k, hTe]; simp
    · simp only [beq_eq_false_iff_ne.mpr hwY0, Bool.false_eq_true, ↓reduceIte]
      rw [mem_filterRange2D (by omega), hpowL]
      refine ⟨htm_lt, ?_⟩
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨htm_df, by rw [popcntL_maskOfFin, hT'_card]⟩
  have hres := (List.all_eq_true.mp ((List.all_eq_true.mp hcov) sm hsm_in)) tm htm_in
  rw [Bool.or_eq_true] at hres
  have hRL_all : ∀ y ∈ maskToList L sm, ∀ x ∈ maskToList L tm, ∀ ell ∈ E_ell,
      ∃ (hy : y < L) (hx : x < L) (u v : V) (P : G.Walk u v),
        P.IsPath ∧ P.length = 2 * ell - 1 ∧ (∀ z ∈ P.support, ∀ w, emb' w ≠ z) ∧
        G.Adj u (emb' (Sum.inr ⟨y, hy⟩)) ∧ G.Adj (emb' (Sum.inl ⟨x, hx⟩)) v := by
    intro y hy x hx ell hell
    rw [mem_maskToList_maskOfFin] at hy hx
    obtain ⟨hyL, hyS'⟩ := hy; obtain ⟨hxL, hxT'⟩ := hx
    obtain ⟨P, hPp, hPl, hPout⟩ := hP' ell hell
    exact ⟨hyL, hxL, u_ext, v_ext, P, hPp, hPl, hPout, hS'_adj _ hyS', hT'_adj _ hxT'⟩
  rcases hres with hdead | hfound
  · exact False.elim (hasZeroChordRL_sound hm hd G emb' hemb' hc1' hc2' hno _ _ E_ell hRL_all hdead)
  · rw [List.any_eq_true] at hfound
    obtain ⟨o, hom, hoeq⟩ := hfound
    simp only [Bool.and_eq_true, beq_iff_eq] at hoeq
    have ho_ok := (List.all_eq_true.mp horbs_ok) o hom
    have hS_same' : ∀ y1 ∈ maskToList L o.sMask, ∀ y2 ∈ maskToList L o.sMask,
        ∃ (h1 : y1 < L) (h2 : y2 < L) (u : V),
          (∀ w, emb' w ≠ u) ∧ G.Adj u (emb' (Sum.inr ⟨y1, h1⟩)) ∧ G.Adj u (emb' (Sum.inr ⟨y2, h2⟩)) := by
      intro y1 hy1 y2 hy2
      rw [hoeq.1, mem_maskToList_maskOfFin] at hy1 hy2
      exact ⟨hy1.1, hy2.1, u_ext, hu_out', hS'_adj _ hy1.2, hS'_adj _ hy2.2⟩
    have hT_same' : ∀ x1 ∈ maskToList L o.tMask, ∀ x2 ∈ maskToList L o.tMask,
        ∃ (h1 : x1 < L) (h2 : x2 < L) (v : V),
          (∀ w, emb' w ≠ v) ∧ G.Adj v (emb' (Sum.inl ⟨x1, h1⟩)) ∧ G.Adj v (emb' (Sum.inl ⟨x2, h2⟩)) := by
      intro x1 hx1 x2 hx2
      rw [hoeq.2, mem_maskToList_maskOfFin] at hx1 hx2
      exact ⟨hx1.1, hx2.1, v_ext, hv_out', (hT'_adj _ hx1.2).symm, (hT'_adj _ hx2.2).symm⟩
    have hRL' : ∀ y ∈ maskToList L o.sMask, ∀ x ∈ maskToList L o.tMask, ∀ ell ∈ E_ell,
        ∃ (hy : y < L) (hx : x < L) (u v : V) (P : G.Walk u v),
          P.IsPath ∧ P.length = 2 * ell - 1 ∧ (∀ z ∈ P.support, ∀ w, emb' w ≠ z) ∧
          G.Adj u (emb' (Sum.inr ⟨y, hy⟩)) ∧ G.Adj (emb' (Sum.inl ⟨x, hx⟩)) v := by
      intro y hy x hx ell hell; rw [hoeq.1] at hy; rw [hoeq.2] at hx
      exact hRL_all y hy x hx ell hell
    exact orbitCert_sound hm hd h2L c0_bad1 c0_bad2 c0_adj hc0_1 hc0_2 hc0_adj E_ell o ho_ok
      G emb' hemb' hc1' hc2' hno hS_same' hT_same' hRL'

private def checkEntryDead (m d wA wY : ℕ) (E_ell : List ℕ) : Bool :=
  let L := m + d
  let sList := filterRange2D (1 <<< (L - 6)) 64 fun mk =>
    isDfreeMask L d mk && (popcntL L mk == wA) && isCanonRotMask L mk
  let tList := filterRange2D (1 <<< (L - 6)) 64 fun mk =>
    isDfreeMask L d mk && (popcntL L mk == wY)
  sList.all fun sm => tList.all fun tm =>
    hasZeroChordRL m d (maskToList L sm) (maskToList L tm) E_ell

private lemma entryDead_sound {V : Type*} {m d wA wY : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (hL11 : m + d ≤ 11) (E_ell : List ℕ)
    (hchk : checkEntryDead m d wA wY E_ell = true)
    (G : SimpleGraph V) (emb : Fin (m + d) ⊕ Fin (m + d) → V) (hemb : Function.Injective emb)
    (hc1 : ∀ i : Fin (m + d), G.Adj (emb (Sum.inl i)) (emb (Sum.inr i)))
    (hc2 : ∀ i : Fin (m + d), G.Adj (emb (Sum.inr i))
      (emb (Sum.inl ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by omega)⟩)))
    (hno : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cycleGraph (2 * k) ⊑ G))
    (u_ext v_ext : V) (hu_out : ∀ w, emb w ≠ u_ext) (hv_out : ∀ w, emb w ≠ v_ext)
    (S T : Finset (Fin (m + d))) (hSc : S.card = wA) (hTc : T.card = wY)
    (hS : ∀ y ∈ S, G.Adj u_ext (emb (Sum.inr y)))
    (hT : ∀ x ∈ T, G.Adj (emb (Sum.inl x)) v_ext)
    (hP : ∀ ell ∈ E_ell, ∃ P : G.Walk u_ext v_ext, P.IsPath ∧ P.length = 2 * ell - 1 ∧
      ∀ z ∈ P.support, ∀ w, emb w ≠ z) : False := by
  let L := m + d
  have hL0 : 0 < L := by omega
  obtain ⟨r, hr, hcan⟩ := exists_canon_rot L hL0 (maskOfFin L S)
  let rotF : Fin L → Fin L := fun i => ⟨(i.val + r) % L, Nat.mod_lt _ hL0⟩
  have hrot_inj : Function.Injective rotF := by
    intro a b h; have hv := congrArg Fin.val h; dsimp only [rotF] at hv
    have ha := a.isLt; have hb := b.isLt
    apply Fin.ext
    by_cases h1 : a.val + r < L <;> by_cases h2 : b.val + r < L
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hrot_bij : Function.Bijective rotF := Finite.injective_iff_bijective.mp hrot_inj
  let emb' : Fin L ⊕ Fin L → V := fun w => match w with
    | Sum.inl i => emb (Sum.inl (rotF i))
    | Sum.inr j => emb (Sum.inr (rotF j))
  have hemb' : Function.Injective emb' := by
    intro a b h
    cases a <;> cases b <;> dsimp only [emb'] at h <;> have h1 := hemb h <;> simp at h1
    · exact congrArg Sum.inl (hrot_inj h1)
    · exact congrArg Sum.inr (hrot_inj h1)
  have hc1' : ∀ i : Fin L, G.Adj (emb' (Sum.inl i)) (emb' (Sum.inr i)) := fun i => hc1 (rotF i)
  have hc2' : ∀ i : Fin L, G.Adj (emb' (Sum.inr i))
      (emb' (Sum.inl ⟨(i.val + 1) % L, Nat.mod_lt _ hL0⟩)) := by
    intro i; dsimp only [emb', rotF]
    have hmod : ((i.val + 1) % L + r) % L = ((i.val + r) % L + 1) % L := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.add_mod ((i.val + r) % L) 1, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    simpa only [hmod] using hc2 (rotF i)
  have hu_out' : ∀ w, emb' w ≠ u_ext := fun w => by cases w <;> exact hu_out _
  have hv_out' : ∀ w, emb' w ≠ v_ext := fun w => by cases w <;> exact hv_out _
  let S' : Finset (Fin L) := Finset.univ.filter fun i : Fin L => rotF i ∈ S
  let T' : Finset (Fin L) := Finset.univ.filter fun i : Fin L => rotF i ∈ T
  have hS'_card : S'.card = wA := by
    rw [← hSc]; refine Finset.card_bij (fun i _ => rotF i) (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ _ h => hrot_inj h) (fun y hy => by obtain ⟨i, hi⟩ := hrot_bij.2 y; exact ⟨i, mem_filter.mpr ⟨mem_univ _, by rwa [hi]⟩, hi⟩)
  have hT'_card : T'.card = wY := by
    rw [← hTc]; refine Finset.card_bij (fun i _ => rotF i) (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ _ h => hrot_inj h) (fun y hy => by obtain ⟨i, hi⟩ := hrot_bij.2 y; exact ⟨i, mem_filter.mpr ⟨mem_univ _, by rwa [hi]⟩, hi⟩)
  have hS'_adj : ∀ y ∈ S', G.Adj u_ext (emb' (Sum.inr y)) := fun y hy => hS (rotF y) (mem_filter.mp hy).2
  have hT'_adj : ∀ x ∈ T', G.Adj (emb' (Sum.inl x)) v_ext := fun x hx => hT (rotF x) (mem_filter.mp hx).2
  let sm := maskOfFin L S'
  let tm := maskOfFin L T'
  have hsm_can : isCanonRotMask L sm = true := by
    dsimp only [sm, S', rotF]; rw [← rotMask_maskOfFin L r hL0 S]; exact hcan
  have hsm_df : isDfreeMask L d sm = true := isDfreeMask_of_no_rr hm hd G emb' hemb' hc1' hc2' hno u_ext hu_out' S' hS'_adj
  have htm_df : isDfreeMask L d tm = true := isDfreeMask_of_no_ll hm hd G emb' hemb' hc1' hc2' hno v_ext hv_out' T' hT'_adj
  have hpowL : (1 <<< (L - 6)) * 64 = 2 ^ L := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, show (64 : ℕ) = 2 ^ 6 by norm_num, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have hsm_in : sm ∈ filterRange2D (1 <<< (L - 6)) 64 (fun mk =>
      isDfreeMask L d mk && (popcntL L mk == wA) && isCanonRotMask L mk) := by
    rw [mem_filterRange2D (by omega), hpowL]
    refine ⟨(maskOfFin_spec L S').1, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨hsm_df, by rw [popcntL_maskOfFin, hS'_card]⟩, hsm_can⟩
  have htm_in : tm ∈ filterRange2D (1 <<< (L - 6)) 64 (fun mk =>
      isDfreeMask L d mk && (popcntL L mk == wY)) := by
    rw [mem_filterRange2D (by omega), hpowL]
    refine ⟨(maskOfFin_spec L T').1, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨htm_df, by rw [popcntL_maskOfFin, hT'_card]⟩
  unfold checkEntryDead at hchk; dsimp only at hchk
  have hdead := (List.all_eq_true.mp ((List.all_eq_true.mp hchk) sm hsm_in)) tm htm_in
  refine hasZeroChordRL_sound hm hd G emb' hemb' hc1' hc2' hno _ _ E_ell ?_ hdead
  intro y hy x hx ell hell
  rw [mem_maskToList_maskOfFin] at hy hx
  obtain ⟨P, hPp, hPl, hPout⟩ := hP ell hell
  exact ⟨hy.1, hx.1, u_ext, v_ext, P, hPp, hPl, fun z hz w => by cases w <;> exact hPout z hz _, hS'_adj _ hy.2, hT'_adj _ hx.2⟩

private lemma sv_entry_sound {m d tgt W0 : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (hL11 : m + d ≤ 11) (h2L : 2 * (m + d) ≤ tgt)
    (c0_bad1 : List (ℕ × ℕ)) (c0_bad2 : List (ℕ × ℕ × ℕ)) (c0_adj : List ℕ)
    (hc0_1 : c0_bad1.all (fun p => p.1 < (allChords (m + d)).length &&
      checkRecipe m d [] [] [] [(allChords (m + d)).getD p.1 (0, 0)] p.2) = true)
    (hc0_2 : c0_bad2.all (fun t => t.1 < (allChords (m + d)).length && t.2.1 < (allChords (m + d)).length &&
      checkRecipe m d [] [] [] [(allChords (m + d)).getD t.1 (0, 0), (allChords (m + d)).getD t.2.1 (0, 0)] t.2.2) = true)
    (hc0_adj : (List.range (allChords (m + d)).length).all (fun i =>
      (List.range (allChords (m + d)).length).all fun j =>
        if isAdjBit c0_adj i j then
          c0_bad2.any fun t => (t.1 == i && t.2.1 == j) || (t.1 == j && t.2.1 == i)
        else true) = true)
    (orbs : List OrbitCert)
    (hchk : checkEntryOrbs m d tgt W0 0 [] c0_bad1 c0_adj orbs = true)
    (G : SimpleGraph (Fin (m + d + 1) ⊕ Fin (m + d)))
    (hc1 : ∀ i : Fin (m + d), G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i))
    (hc2 : ∀ i : Fin (m + d), G.Adj (Sum.inr i)
      (Sum.inl ⟨(i.val + 1) % (m + d), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + d); omega⟩))
    (hno : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cycleGraph (2 * k) ⊑ G))
    (hW0 : (Finset.univ.filter fun j : Fin (m + d) => G.Adj (Sum.inl ⟨m + d, by omega⟩) (Sum.inr j)).card = W0) :
    (Finset.univ.filter fun p : Fin (m + d) × Fin (m + d) =>
      G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card ≤ tgt := by
  let L := m + d
  let emb : Fin L ⊕ Fin L → Fin (L + 1) ⊕ Fin L :=
    Sum.map (fun i => ⟨i.val, by omega⟩) id
  have hemb : Function.Injective emb := by
    intro a b h; cases a <;> cases b <;> simp [emb] at h
    · exact congrArg Sum.inl (Fin.ext h)
    · exact congrArg Sum.inr h
  exact entryOrbs_sound hm hd hL11 h2L c0_bad1 c0_bad2 c0_adj hc0_1 hc0_2 hc0_adj [] orbs hchk
    G emb hemb hc1 hc2 hno
    (Sum.inl ⟨L, by omega⟩) (Sum.inl ⟨L, by omega⟩)
    (fun w h => by cases w with | inl i => simp [emb] at h; omega | inr j => cases h)
    (fun w h => by cases w with | inl i => simp [emb] at h; omega | inr j => cases h)
    (Finset.univ.filter fun j : Fin L => G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr j)) ∅
    hW0 (by simp)
    (fun y hy => (mem_filter.mp hy).2)
    (fun _ h => by cases h)
    (fun _ h => by cases h)

/- ### Section 7: Unit-Kill Orbit Soundness (`SV(6,1,2)` & `SV(7,1,2)`) -/

private structure UKOrbitCert where
  sMask : ℕ
  surv : List ℕ
  kill1 : List (ℕ × ℕ)
  orb_pwits : List (ℕ × ℕ × ℕ)
  tree : UKTree

private def checkUKOrbitCert (m tgt : ℕ) (c0_bad1 : List (ℕ × ℕ)) (c0_adj : List ℕ) (u : UKOrbitCert) : Bool :=
  let L := m + 1
  let ac := allChords L
  let S := maskToList L u.sMask
  (List.range ac.length).all (fun idx =>
    u.surv.contains idx || c0_bad1.any (fun p => p.1 == idx) || u.kill1.any (fun p => p.1 == idx)) &&
  u.surv.all (fun idx => idx < ac.length) &&
  u.kill1.all (fun p => p.1 < ac.length && checkRecipe m 1 S [] [] [ac.getD p.1 (0, 0)] p.2) &&
  u.orb_pwits.all (fun t =>
    t.1 < u.surv.length && t.2.1 < u.surv.length &&
    checkRecipe m 1 S [] [] [ac.getD (u.surv.getD t.1 0) (0, 0), ac.getD (u.surv.getD t.2.1 0) (0, 0)] t.2.2) &&
  checkUKTree m L (tgt - 2 * L) S c0_adj u.surv u.orb_pwits [] (List.range u.surv.length) u.tree

private lemma ukOrbitCert_sound {m tgt : ℕ} (hm : 5 ≤ m) (h2L : 2 * (m + 1) ≤ tgt)
    (c0_bad1 : List (ℕ × ℕ)) (c0_bad2 : List (ℕ × ℕ × ℕ)) (c0_adj : List ℕ)
    (hc0_1 : c0_bad1.all (fun p => p.1 < (allChords (m + 1)).length &&
      checkRecipe m 1 [] [] [] [(allChords (m + 1)).getD p.1 (0, 0)] p.2) = true)
    (hc0_2 : c0_bad2.all (fun t => t.1 < (allChords (m + 1)).length && t.2.1 < (allChords (m + 1)).length &&
      checkRecipe m 1 [] [] [] [(allChords (m + 1)).getD t.1 (0, 0), (allChords (m + 1)).getD t.2.1 (0, 0)] t.2.2) = true)
    (hc0_adj : (List.range (allChords (m + 1)).length).all (fun i =>
      (List.range (allChords (m + 1)).length).all fun j =>
        if isAdjBit c0_adj i j then
          c0_bad2.any fun t => (t.1 == i && t.2.1 == j) || (t.1 == j && t.2.1 == i)
        else true) = true)
    (uk : UKOrbitCert)
    (huk_ok : checkUKOrbitCert m tgt c0_bad1 c0_adj uk = true)
    (G' : SimpleGraph (Fin (m + 1 + 1) ⊕ Fin (m + 1)))
    (hc1' : ∀ i : Fin (m + 1), G'.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i))
    (hc2' : ∀ i : Fin (m + 1), G'.Adj (Sum.inr i)
      (Sum.inl ⟨(i.val + 1) % (m + 1), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + 1); omega⟩))
    (hno2m' : ¬ (cycleGraph (2 * m) ⊑ G'))
    (hSL_adj : ∀ y ∈ maskToList (m + 1) uk.sMask,
      ∃ (hy : y < m + 1), G'.Adj (Sum.inl ⟨m + 1, by omega⟩) (Sum.inr ⟨y, hy⟩)) :
    (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) =>
      G'.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card ≤ tgt := by
  let L := m + 1
  let emb : Fin L ⊕ Fin L → Fin (L + 1) ⊕ Fin L := Sum.map (fun i => ⟨i.val, by omega⟩) id
  have hemb : Function.Injective emb := by
    intro a b h; cases a <;> cases b <;> simp [emb] at h
    · exact congrArg Sum.inl (Fin.ext h)
    · exact congrArg Sum.inr h
  have hu_out : ∀ w, emb w ≠ Sum.inl ⟨L, by omega⟩ := fun w h => by
    cases w with | inl i => simp [emb] at h; omega | inr j => cases h
  have hno' : ∀ k : ℕ, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G') := by
    intro k hk1 hk2
    have hkm : k = m := by omega
    subst hkm; exact hno2m'
  let ac := allChords L
  let SL := maskToList L uk.sMask
  have hSL_same : ∀ y1 ∈ SL, ∀ y2 ∈ SL, ∃ (h1 : y1 < L) (h2 : y2 < L) (u : Fin (L + 1) ⊕ Fin L),
      (∀ w, emb w ≠ u) ∧ G'.Adj u (emb (Sum.inr ⟨y1, h1⟩)) ∧ G'.Adj u (emb (Sum.inr ⟨y2, h2⟩)) := by
    intro y1 hy1 y2 hy2
    obtain ⟨h1, ha1⟩ := hSL_adj y1 hy1; obtain ⟨h2, ha2⟩ := hSL_adj y2 hy2
    exact ⟨h1, h2, Sum.inl ⟨L, by omega⟩, hu_out, ha1, ha2⟩
  have hSL_single : ∀ y ∈ SL, ∃ (hy : y < L), ∃ u : Fin (L + 1) ⊕ Fin L,
      (∀ w, emb w ≠ u) ∧ G'.Adj u (emb (Sum.inr ⟨y, hy⟩)) := by
    intro y hy; obtain ⟨h1, ha1⟩ := hSL_adj y hy; exact ⟨h1, Sum.inl ⟨L, by omega⟩, hu_out, ha1⟩
  have hch_lt : ∀ idx : ℕ, idx < ac.length →
      (ac.getD idx (0, 0)).1 < 2 * L ∧ (ac.getD idx (0, 0)).2 < 2 * L ∧
      (ac.getD idx (0, 0)).1 % 2 = 0 ∧ (ac.getD idx (0, 0)).2 % 2 = 1 := by
    intro idx hi; rw [List.getD_eq_getElem _ _ hi]
    exact (allChords_spec L (by omega)).1 _ (List.getElem_mem hi)
  have hvs_eq : ∀ (u : ℕ) (hu : u < 2 * L), vertSingle L u (by omega) = emb (vertC L u hu) := by
    intro u hu; unfold vertSingle vertC; simp only [hu, ↓reduceDIte]
    split_ifs <;> rfl
  unfold checkUKOrbitCert at huk_ok; dsimp only at huk_ok
  simp only [Bool.and_eq_true] at huk_ok
  rcases huk_ok with ⟨⟨⟨⟨hcov_ch, hsurv_lt⟩, hk1_ok⟩, hpw_ok⟩, huk_tree⟩
  have hsurv_idx_lt : ∀ i : ℕ, i < uk.surv.length → uk.surv.getD i 0 < ac.length := by
    intro i hi; rw [List.getD_eq_getElem _ _ hi]
    exact decide_eq_true_eq.mp ((List.all_eq_true.mp hsurv_lt) _ (List.getElem_mem hi))
  let P : ℕ → Prop := fun i => ∃ (hi : i < uk.surv.length),
    let idx := uk.surv.getD i 0
    have hidx : idx < ac.length := hsurv_idx_lt i hi
    G'.Adj (emb (vertC L (ac.getD idx (0, 0)).1 (hch_lt idx hidx).1))
           (emb (vertC L (ac.getD idx (0, 0)).2 (hch_lt idx hidx).2.1))
  have hpair_no : ∀ i j : ℕ, i < uk.surv.length → j < uk.surv.length →
      isOrbPairBad c0_adj uk.surv uk.orb_pwits i j = true → ¬ (P i ∧ P j) := by
    intro i j hi hj hbad hPij
    obtain ⟨⟨_, hai⟩, ⟨_, haj⟩⟩ := hPij
    unfold isOrbPairBad at hbad; rw [Bool.or_eq_true] at hbad
    rcases hbad with hc0b | horbb
    · have hi' := hsurv_idx_lt i hi; have hj' := hsurv_idx_lt j hj
      have h1 := (List.all_eq_true.mp ((List.all_eq_true.mp hc0_adj) (uk.surv.getD i 0) (List.mem_range.mpr hi')))
        (uk.surv.getD j 0) (List.mem_range.mpr hj')
      simp only [hc0b, ↓reduceIte, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
      obtain ⟨t, htm, hteq⟩ := h1
      have hw := (List.all_eq_true.mp hc0_2) t htm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      refine checkRecipe_sound hm (by omega) G' emb hemb hc1' hc2' hno' [] [] []
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
        _ ?_ t.2.2 hw.2
      intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> rcases hteq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · rw [h1']; exact ⟨(hch_lt _ hi').1, (hch_lt _ hi').2.1, hai⟩
      · rw [h1']; exact ⟨(hch_lt _ hj').1, (hch_lt _ hj').2.1, haj⟩
      · rw [h2']; exact ⟨(hch_lt _ hj').1, (hch_lt _ hj').2.1, haj⟩
      · rw [h2']; exact ⟨(hch_lt _ hi').1, (hch_lt _ hi').2.1, hai⟩
    · rw [List.any_eq_true] at horbb; obtain ⟨t, htm, hteq⟩ := horbb
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hteq
      have hw := (List.all_eq_true.mp hpw_ok) t htm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      refine checkRecipe_sound hm (by omega) G' emb hemb hc1' hc2' hno' SL [] []
        hSL_single hSL_same (fun _ h => by cases h) (fun _ _ _ h => by cases h) _ ?_ t.2.2 hw.2
      intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> rcases hteq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · rw [h1']; exact ⟨(hch_lt _ (hsurv_idx_lt i hi)).1, (hch_lt _ (hsurv_idx_lt i hi)).2.1, hai⟩
      · rw [h1']; exact ⟨(hch_lt _ (hsurv_idx_lt j hj)).1, (hch_lt _ (hsurv_idx_lt j hj)).2.1, haj⟩
      · rw [h2']; exact ⟨(hch_lt _ (hsurv_idx_lt j hj)).1, (hch_lt _ (hsurv_idx_lt j hj)).2.1, haj⟩
      · rw [h2']; exact ⟨(hch_lt _ (hsurv_idx_lt i hi)).1, (hch_lt _ (hsurv_idx_lt i hi)).2.1, hai⟩
  let Act : Finset ℕ := (Finset.range uk.surv.length).filter fun i => P i
  have hAct_le : Act.card ≤ tgt - 2 * L := by
    have h := checkUKTree_sound hm (by omega) SL c0_adj uk.surv uk.orb_pwits G' hc1' hc2' hno2m' hSL_adj
      hsurv_idx_lt P
      (fun i hi hPi => by
        obtain ⟨_, hadj⟩ := hPi
        have hidx := hsurv_idx_lt i hi
        refine ⟨(hch_lt _ hidx).1, (hch_lt _ hidx).2.1, ?_⟩
        rw [hvs_eq _ (hch_lt _ hidx).1, hvs_eq _ (hch_lt _ hidx).2.1]; exact hadj)
      hpair_no uk.tree [] (List.range uk.surv.length) Act (fun _ h => by cases h)
      (fun i hi => by rw [mem_filter, Finset.mem_range] at hi; exact ⟨List.mem_range.mpr hi.1, hi.1, hi.2⟩)
      huk_tree
    simp at h; omega
  let AllE := Finset.univ.filter fun p : Fin L × Fin L => G'.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)
  let CycE := AllE.filter fun p => p.2.val = p.1.val ∨ (p.2.val + 1) % L = p.1.val
  let ChE := AllE.filter fun p => ¬ (p.2.val = p.1.val ∨ (p.2.val + 1) % L = p.1.val)
  have hCyc_le : CycE.card ≤ 2 * L := by
    have hsub : CycE ⊆ (Finset.univ.image fun i : Fin L => (i, i)) ∪
        (Finset.univ.image fun i : Fin L => (⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩, i)) := by
      intro p hp; rw [mem_filter] at hp; rw [mem_union, mem_image, mem_image]
      rcases hp.2 with h | h
      · left; exact ⟨p.1, mem_univ _, Prod.ext rfl (Fin.ext h.symm)⟩
      · right; exact ⟨p.2, mem_univ _, Prod.ext (Fin.ext h) rfl⟩
    calc CycE.card ≤ _ := Finset.card_le_card hsub
      _ ≤ _ + _ := Finset.card_union_le _ _
      _ ≤ L + L := Nat.add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp))
      _ = 2 * L := by omega
  have hsum : AllE.card = CycE.card + ChE.card := by
    have hu : CycE ∪ ChE = AllE := by ext p; simp only [CycE, ChE, mem_union, mem_filter]; tauto
    have hd' : Disjoint CycE ChE := by
      rw [Finset.disjoint_left]; intro p h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
    rw [← hu, Finset.card_union_of_disjoint hd']
  have hCh_le : ChE.card ≤ Act.card := by
    have hex : ∀ p ∈ ChE, ∃ i ∈ Act, ac.getD (uk.surv.getD i 0) (0, 0) = (2 * p.1.val, 2 * p.2.val + 1) := by
      intro p hp; rw [mem_filter, mem_filter] at hp
      rcases hp with ⟨⟨_, hadj⟩, hnotc⟩; push Not at hnotc
      have hmem_ac : (2 * p.1.val, 2 * p.2.val + 1) ∈ ac := (allChords_spec L (by omega)).2 p.1 p.2 hnotc.1 hnotc.2
      obtain ⟨⟨idx, hidx⟩, hidx_eq⟩ := List.mem_iff_get.mp hmem_ac
      simp only [List.get_eq_getElem] at hidx_eq
      have hget_idx : ac.getD idx (0, 0) = (2 * p.1.val, 2 * p.2.val + 1) := by
        rw [List.getD_eq_getElem _ _ hidx]; exact hidx_eq
      have hadj_vc : G'.Adj (emb (vertC L (ac.getD idx (0, 0)).1 (hch_lt idx hidx).1))
                            (emb (vertC L (ac.getD idx (0, 0)).2 (hch_lt idx hidx).2.1)) := by
        have h1 : vertC L (ac.getD idx (0, 0)).1 (hch_lt idx hidx).1 = Sum.inl p.1 := by
          simpa only [hget_idx] using vertC_inl L p.1.val p.1.isLt
        have h2 : vertC L (ac.getD idx (0, 0)).2 (hch_lt idx hidx).2.1 = Sum.inr p.2 := by
          simpa only [hget_idx] using vertC_inr L p.2.val p.2.isLt
        rw [h1, h2]; exact hadj
      have hcov_i := (List.all_eq_true.mp hcov_ch) idx (List.mem_range.mpr hidx)
      simp only [Bool.or_eq_true] at hcov_i
      rcases hcov_i with (hinsurv | hinc0) | hink1
      · obtain ⟨⟨i, hi⟩, hi_eq⟩ := List.mem_iff_get.mp (List.contains_iff_mem.mp hinsurv)
        simp only [List.get_eq_getElem] at hi_eq
        have hget_s : uk.surv.getD i 0 = idx := by rw [List.getD_eq_getElem _ _ hi]; exact hi_eq
        refine ⟨i, mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, ?_⟩, by rw [hget_s, hget_idx]⟩
        simpa only [hget_s] using hadj_vc
      · rw [List.any_eq_true] at hinc0; obtain ⟨q, hqm, hqeq⟩ := hinc0; rw [beq_iff_eq] at hqeq
        have hw := (List.all_eq_true.mp hc0_1) q hqm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        exact False.elim (checkRecipe_sound hm (by omega) G' emb hemb hc1' hc2' hno' [] [] []
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
          _ (fun c hc => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
            rw [hqeq]; exact ⟨(hch_lt idx hidx).1, (hch_lt idx hidx).2.1, hadj_vc⟩) q.2 hw.2)
      · rw [List.any_eq_true] at hink1; obtain ⟨q, hqm, hqeq⟩ := hink1; rw [beq_iff_eq] at hqeq
        have hw := (List.all_eq_true.mp hk1_ok) q hqm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        exact False.elim (checkRecipe_sound hm (by omega) G' emb hemb hc1' hc2' hno' SL [] []
          hSL_single hSL_same (fun _ h => by cases h) (fun _ _ _ h => by cases h)
          _ (fun c hc => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
            rw [hqeq]; exact ⟨(hch_lt idx hidx).1, (hch_lt idx hidx).2.1, hadj_vc⟩) q.2 hw.2)
    choose f hfA hfeq using hex
    refine Finset.card_le_card_of_injOn (fun p => if h : p ∈ ChE then f p h else 0) ?_ ?_
    · intro p hp; rw [Finset.mem_coe] at hp ⊢; simp only [hp, ↓reduceDIte]; exact hfA p hp
    · intro p1 hp1 p2 hp2 heq
      rw [Finset.mem_coe] at hp1 hp2; simp only [hp1, hp2, ↓reduceDIte] at heq
      have h1 := hfeq p1 hp1; have h2 := hfeq p2 hp2; rw [heq] at h1
      have hpair := h1.symm.trans h2
      have hf1 := congrArg Prod.fst hpair; have hf2 := congrArg Prod.snd hpair
      dsimp only at hf1 hf2; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  change AllE.card ≤ tgt
  omega

private lemma sv_mixed_sound {m tgt W0 : ℕ} (hm : 5 ≤ m) (hL11 : m + 1 ≤ 11) (h2L : 2 * (m + 1) ≤ tgt)
    (c0_bad1 : List (ℕ × ℕ)) (c0_bad2 : List (ℕ × ℕ × ℕ)) (c0_adj : List ℕ)
    (hc0_1 : c0_bad1.all (fun p => p.1 < (allChords (m + 1)).length &&
      checkRecipe m 1 [] [] [] [(allChords (m + 1)).getD p.1 (0, 0)] p.2) = true)
    (hc0_2 : c0_bad2.all (fun t => t.1 < (allChords (m + 1)).length && t.2.1 < (allChords (m + 1)).length &&
      checkRecipe m 1 [] [] [] [(allChords (m + 1)).getD t.1 (0, 0), (allChords (m + 1)).getD t.2.1 (0, 0)] t.2.2) = true)
    (hc0_adj : (List.range (allChords (m + 1)).length).all (fun i =>
      (List.range (allChords (m + 1)).length).all fun j =>
        if isAdjBit c0_adj i j then
          c0_bad2.any fun t => (t.1 == i && t.2.1 == j) || (t.1 == j && t.2.1 == i)
        else true) = true)
    (orbs : List OrbitCert) (uk : UKOrbitCert)
    (hcov : (filterRange2D (1 <<< (m + 1 - 6)) 64 fun mk =>
      isDfreeMask (m + 1) 1 mk && (popcntL (m + 1) mk == W0) && isCanonRotMask (m + 1) mk).all
        (fun sm => sm == uk.sMask || orbs.any fun o => o.sMask == sm && o.tMask == 0) = true)
    (horbs_ok : orbs.all (fun o => checkOrbitCert m 1 tgt [] c0_bad1 c0_adj o) = true)
    (huk_ok : checkUKOrbitCert m tgt c0_bad1 c0_adj uk = true)
    (G : SimpleGraph (Fin (m + 1 + 1) ⊕ Fin (m + 1)))
    (hc1 : ∀ i : Fin (m + 1), G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i))
    (hc2 : ∀ i : Fin (m + 1), G.Adj (Sum.inr i)
      (Sum.inl ⟨(i.val + 1) % (m + 1), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + 1); omega⟩))
    (hno2m : ¬ (cycleGraph (2 * m) ⊑ G))
    (hW0 : (Finset.univ.filter fun j : Fin (m + 1) => G.Adj (Sum.inl ⟨m + 1, by omega⟩) (Sum.inr j)).card = W0) :
    (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) =>
      G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card ≤ tgt := by
  let L := m + 1
  have hL0 : 0 < L := by omega
  let S : Finset (Fin L) := Finset.univ.filter fun j : Fin L => G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr j)
  obtain ⟨r, hr, hcan⟩ := exists_canon_rot L hL0 (maskOfFin L S)
  let rotF : Fin L → Fin L := fun i => ⟨(i.val + r) % L, Nat.mod_lt _ hL0⟩
  have hrot_inj : Function.Injective rotF := by
    intro a b h; have hv := congrArg Fin.val h; dsimp only [rotF] at hv
    have ha := a.isLt; have hb := b.isLt
    apply Fin.ext
    by_cases h1 : a.val + r < L <;> by_cases h2 : b.val + r < L
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hrot_bij : Function.Bijective rotF := Finite.injective_iff_bijective.mp hrot_inj
  let rotL1 : Fin (L + 1) → Fin (L + 1) := fun i =>
    if h : i.val < L then ⟨(i.val + r) % L, by have := Nat.mod_lt (i.val + r) hL0; omega⟩ else ⟨L, by omega⟩
  have hrotL1_inj : Function.Injective rotL1 := by
    intro a b h; have hv := congrArg Fin.val h; dsimp only [rotL1] at hv
    by_cases ha : a.val < L <;> by_cases hb : b.val < L
    · simp only [ha, hb, ↓reduceDIte] at hv
      have hrf : rotF ⟨a.val, ha⟩ = rotF ⟨b.val, hb⟩ := Fin.ext hv
      have hval : a.val = b.val := congrArg (@Fin.val L) (hrot_inj hrf)
      exact Fin.ext hval
    · simp only [ha, hb, ↓reduceDIte] at hv; have := Nat.mod_lt (a.val + r) hL0; omega
    · simp only [ha, hb, ↓reduceDIte] at hv; have := Nat.mod_lt (b.val + r) hL0; omega
    · exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
  let G' : SimpleGraph (Fin (L + 1) ⊕ Fin L) := G.comap (Sum.map rotL1 rotF)
  have hmap_inj : Function.Injective (Sum.map rotL1 rotF) := by
    intro a b h; cases a <;> cases b <;> simp at h
    · exact congrArg Sum.inl (hrotL1_inj h)
    · exact congrArg Sum.inr (hrot_inj h)
  have hno2m' : ¬ (cycleGraph (2 * m) ⊑ G') := by
    intro ⟨c⟩; exact hno2m ⟨⟨⟨(Sum.map rotL1 rotF) ∘ c.toHom, fun h => c.toHom.map_rel h⟩, hmap_inj.comp c.injective⟩⟩
  have hno' : ∀ k : ℕ, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G') := by
    intro k hk1 hk2
    have hkm : k = m := by omega
    subst hkm; exact hno2m'
  have hc1' : ∀ i : Fin L, G'.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i) := by
    intro i; change G.Adj (rotL1 ⟨i.val, by omega⟩ |> Sum.inl) (Sum.inr (rotF i))
    dsimp only [rotL1]; simp only [i.isLt, ↓reduceDIte]; exact hc1 (rotF i)
  have hc2' : ∀ i : Fin L, G'.Adj (Sum.inr i)
      (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) hL0; omega⟩) := by
    intro i; change G.Adj (Sum.inr (rotF i)) (Sum.inl (rotL1 ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) hL0; omega⟩))
    dsimp only [rotL1]; have h1 := Nat.mod_lt (i.val + 1) hL0
    simp only [h1, ↓reduceDIte]
    have hmod : ((i.val + 1) % L + r) % L = ((i.val + r) % L + 1) % L := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.add_mod ((i.val + r) % L) 1, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    simpa only [hmod] using hc2 (rotF i)
  have hE_eq : (Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card =
      (Finset.univ.filter fun p : Fin L × Fin L => G'.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card := by
    symm
    refine Finset.card_bij (fun p _ => (rotF p.1, rotF p.2)) ?_ ?_ ?_
    · intro p hp; rw [mem_filter] at hp ⊢; refine ⟨mem_univ _, ?_⟩
      have hadj : G.Adj (Sum.inl (rotL1 ⟨p.1.val, by omega⟩)) (Sum.inr (rotF p.2)) := hp.2
      dsimp only [rotL1] at hadj; simp only [p.1.isLt, ↓reduceDIte] at hadj; exact hadj
    · intro p1 _ p2 _ h; exact Prod.ext (hrot_inj (congrArg Prod.fst h)) (hrot_inj (congrArg Prod.snd h))
    · intro q hq; obtain ⟨a, ha⟩ := hrot_bij.2 q.1; obtain ⟨b, hb⟩ := hrot_bij.2 q.2
      refine ⟨(a, b), mem_filter.mpr ⟨mem_univ _, ?_⟩, Prod.ext ha hb⟩
      change G.Adj (Sum.inl (rotL1 ⟨a.val, by omega⟩)) (Sum.inr (rotF b))
      have hrl : rotL1 ⟨a.val, by omega⟩ = ⟨q.1.val, by omega⟩ := by
        apply Fin.ext; dsimp only [rotL1]; simp only [a.isLt, ↓reduceDIte]
        exact congrArg Fin.val ha
      rw [hrl, hb]; exact (mem_filter.mp hq).2
  rw [hE_eq]
  let emb : Fin L ⊕ Fin L → Fin (L + 1) ⊕ Fin L := Sum.map (fun i => ⟨i.val, by omega⟩) id
  have hemb : Function.Injective emb := by
    intro a b h; cases a <;> cases b <;> simp [emb] at h
    · exact congrArg Sum.inl (Fin.ext h)
    · exact congrArg Sum.inr h
  have hu_out : ∀ w, emb w ≠ Sum.inl ⟨L, by omega⟩ := fun w h => by
    cases w with | inl i => simp [emb] at h; omega | inr j => cases h
  let S' : Finset (Fin L) := Finset.univ.filter fun i : Fin L => rotF i ∈ S
  have hS'_adj : ∀ y ∈ S', G'.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr y) := by
    intro y hy
    change G.Adj (Sum.inl (rotL1 ⟨L, by omega⟩)) (Sum.inr (rotF y))
    dsimp only [rotL1]
    have hge : ¬ (L < L) := by omega
    simp only [hge, ↓reduceDIte]
    exact (mem_filter.mp (mem_filter.mp hy).2).2
  have hS'_card : S'.card = W0 := by
    rw [← hW0]
    refine Finset.card_bij (fun i _ => rotF i) (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ _ h => hrot_inj h)
      (fun y hy => by obtain ⟨i, hi⟩ := hrot_bij.2 y; exact ⟨i, mem_filter.mpr ⟨mem_univ _, by rwa [hi]⟩, hi⟩)
  let sm := maskOfFin L S'
  have hsm_can : isCanonRotMask L sm = true := by
    dsimp only [sm, S', rotF]; rw [← rotMask_maskOfFin L r hL0 S]; exact hcan
  have hsm_df : isDfreeMask L 1 sm = true := isDfreeMask_of_no_rr hm (by omega) G' emb hemb hc1' hc2' hno'
    (Sum.inl ⟨L, by omega⟩) hu_out S' hS'_adj
  have hpowL : (1 <<< (L - 6)) * 64 = 2 ^ L := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, show (64 : ℕ) = 2 ^ 6 by norm_num, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have hsm_in : sm ∈ filterRange2D (1 <<< (L - 6)) 64 (fun mk =>
      isDfreeMask L 1 mk && (popcntL L mk == W0) && isCanonRotMask L mk) := by
    rw [mem_filterRange2D (by omega), hpowL]
    refine ⟨(maskOfFin_spec L S').1, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨hsm_df, by rw [popcntL_maskOfFin, hS'_card]⟩, hsm_can⟩
  have hres := (List.all_eq_true.mp hcov) sm hsm_in
  rw [Bool.or_eq_true, beq_iff_eq] at hres
  rcases hres with hsm_uk | hfound
  · refine ukOrbitCert_sound hm h2L c0_bad1 c0_bad2 c0_adj hc0_1 hc0_2 hc0_adj uk huk_ok G' hc1' hc2' hno2m' ?_
    intro y hy; rw [← hsm_uk, mem_maskToList_maskOfFin] at hy
    exact ⟨hy.1, hS'_adj _ hy.2⟩
  · rw [List.any_eq_true] at hfound; obtain ⟨o, hom, hoeq⟩ := hfound
    simp only [Bool.and_eq_true, beq_iff_eq] at hoeq
    have ho_ok := (List.all_eq_true.mp horbs_ok) o hom
    have hS_same' : ∀ y1 ∈ maskToList L o.sMask, ∀ y2 ∈ maskToList L o.sMask,
        ∃ (h1 : y1 < L) (h2 : y2 < L) (u : Fin (L + 1) ⊕ Fin L),
          (∀ w, emb w ≠ u) ∧ G'.Adj u (emb (Sum.inr ⟨y1, h1⟩)) ∧ G'.Adj u (emb (Sum.inr ⟨y2, h2⟩)) := by
      intro y1 hy1 y2 hy2; rw [hoeq.1, mem_maskToList_maskOfFin] at hy1 hy2
      exact ⟨hy1.1, hy2.1, Sum.inl ⟨L, by omega⟩, hu_out, hS'_adj _ hy1.2, hS'_adj _ hy2.2⟩
    have hT_empty : maskToList L o.tMask = [] := by rw [hoeq.2]; unfold maskToList; simp
    exact orbitCert_sound hm (by omega) h2L c0_bad1 c0_bad2 c0_adj hc0_1 hc0_2 hc0_adj [] o ho_ok
      G' emb hemb hc1' hc2' hno' hS_same'
      (fun _ h => by rw [hT_empty] at h; cases h)
      (fun _ _ _ _ _ h => by cases h)

/- ### Section 8: Universal `edgeCK` & `crossGhlm` Symmetry Wrapper (WLOG `wA <= wY`) -/

private lemma cross_symm_reduce {m a b : ℕ} (hm : 5 ≤ m)
    (G : SimpleGraph (Fin (m + 1 + a) ⊕ Fin (m + 1 + b)))
    (hc1 : ∀ i : Fin (m + 1), G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩))
    (hc2 : ∀ i : Fin (m + 1), G.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % (m + 1), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + 1); omega⟩))
    (hno : ¬ (cycleGraph (2 * m) ⊑ G))
    (u : Fin a) (v : Fin b) (E_ell : List ℕ)
    (hP : ∀ ell ∈ E_ell, ∃ P : G.Walk (Sum.inl ⟨m + 1 + u.val, by omega⟩) (Sum.inr ⟨m + 1 + v.val, by omega⟩),
      P.IsPath ∧ P.length = 2 * ell - 1 ∧
      ∀ z ∈ P.support, match z with | Sum.inl i => m + 1 ≤ i.val | Sum.inr j => m + 1 ≤ j.val) :
    let L := m + 1
    let wA := (Finset.univ.filter fun j : Fin L => G.Adj (Sum.inl ⟨L + u.val, by omega⟩) (Sum.inr ⟨j.val, by omega⟩)).card
    let wY := (Finset.univ.filter fun i : Fin L => G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨L + v.val, by omega⟩)).card
    ∃ (V : Type) (G' : SimpleGraph V) (emb : Fin L ⊕ Fin L → V) (u' v' : V) (S' T' : Finset (Fin L)),
      Function.Injective emb ∧
      (∀ i : Fin L, G'.Adj (emb (Sum.inl i)) (emb (Sum.inr i))) ∧
      (∀ i : Fin L, G'.Adj (emb (Sum.inr i)) (emb (Sum.inl ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩))) ∧
      (∀ k : ℕ, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G')) ∧
      (∀ w, emb w ≠ u') ∧ (∀ w, emb w ≠ v') ∧
      S'.card = min wA wY ∧ T'.card = max wA wY ∧
      (∀ y ∈ S', G'.Adj u' (emb (Sum.inr y))) ∧
      (∀ x ∈ T', G'.Adj (emb (Sum.inl x)) v') ∧
      (∀ ell ∈ E_ell, ∃ P : G'.Walk u' v', P.IsPath ∧ P.length = 2 * ell - 1 ∧ ∀ z ∈ P.support, ∀ w, emb w ≠ z) ∧
      (Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr ⟨p.2.val, by omega⟩)).card =
      (Finset.univ.filter fun p : Fin L × Fin L => G'.Adj (emb (Sum.inl p.1)) (emb (Sum.inr p.2))).card := by
  let L := m + 1
  let S := Finset.univ.filter fun j : Fin L => G.Adj (Sum.inl ⟨L + u.val, by omega⟩) (Sum.inr ⟨j.val, by omega⟩)
  let T := Finset.univ.filter fun i : Fin L => G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨L + v.val, by omega⟩)
  by_cases hle : S.card ≤ T.card
  · let emb : Fin L ⊕ Fin L → Fin (L + a) ⊕ Fin (L + b) :=
      Sum.map (fun i => ⟨i.val, by omega⟩) (fun j => ⟨j.val, by omega⟩)
    refine ⟨Fin (L + a) ⊕ Fin (L + b), G, emb, Sum.inl ⟨L + u.val, by omega⟩, Sum.inr ⟨L + v.val, by omega⟩,
      S, T, ?_, hc1, hc2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · intro x y h; cases x <;> cases y <;> simp [emb] at h
      · exact congrArg Sum.inl (Fin.ext h)
      · exact congrArg Sum.inr (Fin.ext h)
    · intro k hk1 hk2
      have hkm : k = m := by omega
      subst hkm; exact hno
    · intro w h; cases w with | inl i => simp [emb] at h; omega | inr j => cases h
    · intro w h; cases w with | inl i => cases h | inr j => simp [emb] at h; omega
    · exact (Nat.min_eq_left hle).symm
    · exact (Nat.max_eq_right hle).symm
    · intro y hy; exact (mem_filter.mp hy).2
    · intro x hx; exact (mem_filter.mp hx).2
    · intro ell hell; obtain ⟨P, h1, h2, h3⟩ := hP ell hell
      refine ⟨P, h1, h2, fun z hz w hw => ?_⟩
      have hz' := h3 z hz
      cases w with
      | inl i => rw [← hw] at hz'; dsimp [emb] at hz'; omega
      | inr j => rw [← hw] at hz'; dsimp [emb] at hz'; omega
  · -- Swap Left and Right via rev (i -> L - 1 - i) on C_{2L} and swap u' = inr (L+v), v' = inl (L+u)!
    let rev : Fin L → Fin L := fun i => ⟨L - 1 - i.val, by omega⟩
    have hrev_inv : ∀ i : Fin L, rev (rev i) = i := fun i => Fin.ext (by dsimp [rev]; omega)
    have hrev_val : ∀ i : Fin L, (rev (rev i)).val = i.val := fun i => congrArg Fin.val (hrev_inv i)
    let emb : Fin L ⊕ Fin L → Fin (L + a) ⊕ Fin (L + b) := fun w => match w with
      | Sum.inl i => Sum.inr ⟨(rev i).val, by omega⟩
      | Sum.inr j => Sum.inl ⟨(rev j).val, by omega⟩
    let S' : Finset (Fin L) := T.image rev
    let T' : Finset (Fin L) := S.image rev
    have hrev_inj : Function.Injective rev := fun a b h => by
      have := congrArg rev h; rwa [hrev_inv, hrev_inv] at this
    have hTS_le : T.card ≤ S.card := by omega
    refine ⟨Fin (L + a) ⊕ Fin (L + b), G, emb, Sum.inr ⟨L + v.val, by omega⟩, Sum.inl ⟨L + u.val, by omega⟩,
      S', T', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y h; cases x <;> cases y <;> simp [emb] at h
      · exact congrArg Sum.inl (hrev_inj (Fin.ext h))
      · exact congrArg Sum.inr (hrev_inj (Fin.ext h))
    · intro i; exact (hc1 (rev i)).symm
    · intro i
      dsimp only [emb, rev]
      have hstep : (L - 1 - (i.val + 1) % L + 1) % (m + 1) = L - 1 - i.val := by
        change (L - 1 - (i.val + 1) % L + 1) % L = L - 1 - i.val
        by_cases hlast : i.val + 1 < L
        · rw [Nat.mod_eq_of_lt hlast]
          have : L - 1 - (i.val + 1) + 1 = L - 1 - i.val := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        · have hiL : i.val + 1 = L := by omega
          rw [hiL, Nat.mod_self, Nat.sub_zero]
          have : L - 1 + 1 = L := by omega
          rw [this, Nat.mod_self]; omega
      have h := (hc2 ⟨L - 1 - (i.val + 1) % L, by omega⟩).symm
      simpa only [hstep] using h
    · intro k hk1 hk2
      have hkm : k = m := by omega
      subst hkm; exact hno
    · intro w h; cases w with | inl i => simp [emb] at h; omega | inr j => cases h
    · intro w h; cases w with | inl i => cases h | inr j => simp [emb] at h; omega
    · rw [Finset.card_image_of_injective T hrev_inj]; exact (Nat.min_eq_right hTS_le).symm
    · rw [Finset.card_image_of_injective S hrev_inj]; exact (Nat.max_eq_left hTS_le).symm
    · intro y hy; rw [mem_image] at hy; obtain ⟨x, hxT, rfl⟩ := hy
      dsimp only [emb]; simp only [hrev_val]; exact (mem_filter.mp hxT).2.symm
    · intro x hx; rw [mem_image] at hx; obtain ⟨y, hyS, rfl⟩ := hx
      dsimp only [emb]; simp only [hrev_val]; exact (mem_filter.mp hyS).2.symm
    · intro ell hell; obtain ⟨P, h1, h2, h3⟩ := hP ell hell
      refine ⟨P.reverse, h1.reverse, by simp [h2], fun z hz w hw => ?_⟩
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
      have hz' := h3 z hz
      cases w with
      | inl i => rw [← hw] at hz'; dsimp [emb] at hz'; omega
      | inr j => rw [← hw] at hz'; dsimp [emb] at hz'; omega
    · refine Finset.card_bij (fun p _ => (rev p.2, rev p.1)) ?_ ?_ ?_
      · intro p hp; rw [mem_filter] at hp ⊢; refine ⟨mem_univ _, ?_⟩
        dsimp only [emb]; simp only [hrev_val]; exact hp.2.symm
      · intro p1 _ p2 _ h
        exact Prod.ext (hrev_inj (congrArg Prod.snd h)) (hrev_inj (congrArg Prod.fst h))
      · intro q hq; rw [mem_filter] at hq
        refine ⟨(rev q.2, rev q.1), mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp [hrev_inv]⟩
        exact hq.2.symm

/- ### Section 9: Shared Pure-`C_{2L}` (`C0`) Tables & Soundness Lemmas -/

private def adjRowFromPairs (i : ℕ) (ps : List (ℕ × ℕ × ℕ)) : ℕ :=
  ps.foldl (fun acc t =>
    if t.1 == i then acc ||| (1 <<< t.2.1)
    else if t.2.1 == i then acc ||| (1 <<< t.1)
    else acc) 0

private lemma testBit_adjRowFromPairs_aux (i j : ℕ) :
    ∀ (ps : List (ℕ × ℕ × ℕ)) (acc : ℕ),
      (ps.foldl (fun a t =>
        if t.1 == i then a ||| (1 <<< t.2.1)
        else if t.2.1 == i then a ||| (1 <<< t.1)
        else a) acc).testBit j = true →
      acc.testBit j = true ∨ ∃ t ∈ ps, (t.1 = i ∧ t.2.1 = j) ∨ (t.1 = j ∧ t.2.1 = i)
  | [], acc, h => Or.inl h
  | t :: ps, acc, h => by
    simp only [List.foldl_cons] at h
    rcases testBit_adjRowFromPairs_aux i j ps _ h with h1 | ⟨u, hum, hu⟩
    · split_ifs at h1 with hti ht2
      · rw [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at h1
        rcases h1 with ha | heq
        · exact Or.inl ha
        · rw [beq_iff_eq] at hti; rw [decide_eq_true_eq] at heq
          exact Or.inr ⟨t, List.mem_cons_self, Or.inl ⟨hti, heq⟩⟩
      · rw [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at h1
        rcases h1 with ha | heq
        · exact Or.inl ha
        · rw [beq_iff_eq] at ht2; rw [decide_eq_true_eq] at heq
          exact Or.inr ⟨t, List.mem_cons_self, Or.inr ⟨heq, ht2⟩⟩
      · exact Or.inl h1
    · exact Or.inr ⟨u, List.mem_cons_of_mem _ hum, hu⟩

private def adjRowFromChunks (i : ℕ) (chs : List (List (ℕ × ℕ × ℕ))) : ℕ :=
  chs.foldl (fun acc ch => acc ||| adjRowFromPairs i ch) 0

private lemma testBit_adjRowFromChunks_aux (i j : ℕ) :
    ∀ (chs : List (List (ℕ × ℕ × ℕ))) (acc : ℕ),
      (chs.foldl (fun a ch => a ||| adjRowFromPairs i ch) acc).testBit j = true →
      acc.testBit j = true ∨ ∃ ch ∈ chs, ∃ t ∈ ch, (t.1 = i ∧ t.2.1 = j) ∨ (t.1 = j ∧ t.2.1 = i)
  | [], acc, h => Or.inl h
  | ch :: chs, acc, h => by
    simp only [List.foldl_cons] at h
    rcases testBit_adjRowFromChunks_aux i j chs _ h with h1 | ⟨c, hcm, t, htm, ht⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at h1
      rcases h1 with ha | hp
      · exact Or.inl ha
      · rcases testBit_adjRowFromPairs_aux i j ch 0 hp with h0 | ⟨t, htm, ht⟩
        · simp at h0
        · exact Or.inr ⟨ch, List.mem_cons_self, t, htm, ht⟩
    · exact Or.inr ⟨c, List.mem_cons_of_mem _ hcm, t, htm, ht⟩

private lemma c0_okadj_of_rows (n : ℕ) (adj : List ℕ) (chs : List (List (ℕ × ℕ × ℕ)))
    (hrows : (List.range n).all (fun i => adj.getD i 0 == adjRowFromChunks i chs) = true) :
    (List.range n).all (fun i =>
      (List.range n).all fun j =>
        if isAdjBit adj i j then
          chs.flatten.any fun t => (t.1 == i && t.2.1 == j) || (t.1 == j && t.2.1 == i)
        else true) = true := by
  rw [List.all_eq_true]; intro i hi
  rw [List.all_eq_true]; intro j _
  split_ifs with hbit
  · unfold isAdjBit at hbit
    rw [shift_and_one_beq_one] at hbit
    have hrow := beq_iff_eq.mp ((List.all_eq_true.mp hrows) i hi)
    rw [hrow] at hbit
    rcases testBit_adjRowFromChunks_aux i j chs 0 hbit with h0 | ⟨ch, hchm, t, htm, ht⟩
    · simp at h0
    · rw [List.any_eq_true]
      refine ⟨t, List.mem_flatten.mpr ⟨ch, hchm, htm⟩, ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact ht
  · rfl

private def c0_b1_5_1 : List (ℕ × ℕ) := [(0,1081344),(3,32768),(4,1081344),(7,32768),(8,32768),(9,1081344),(13,32768),(14,1081344),(18,32768),(19,1081344),(20,1081344),(23,32768)]
private def c0_b2_5_1_c0 : List (ℕ × ℕ × ℕ) := [(1,5,1114112),(1,10,2686976),(1,16,1638400),(1,21,2162688),(2,6,1114112),(2,11,2686976),(2,17,1638400),(2,22,2162688),(5,10,1114112),(5,15,2686976),(5,21,1638400),(6,11,1114112),(6,12,2686976),(6,22,1638400),(10,15,1114112),(10,16,2686976),(11,12,1114112),(11,17,2686976),(12,17,1114112),(12,22,2686976),(15,16,1114112),(15,21,2686976),(16,21,1114112),(17,22,1114112)]
private def c0_b2_5_1_chunks : List (List (ℕ × ℕ × ℕ)) := [c0_b2_5_1_c0]
private def c0_b2_5_1 : List (ℕ × ℕ × ℕ) := c0_b2_5_1_chunks.flatten
private def c0_adj_5_1 : List ℕ := [0,2163744,4327488,0,0,2130946,4200452,0,0,0,98338,135236,4327488,0,0,2163744,2130946,4200452,0,0,0,98338,135236,0]
private lemma c0_ok1_5_1 :
    c0_b1_5_1.all (fun p => p.1 < (allChords (5 + 1)).length &&
      checkRecipe 5 1 [] [] [] [(allChords (5 + 1)).getD p.1 (0, 0)] p.2) = true := by decide

private lemma c0_ok2_5_1 :
    c0_b2_5_1.all (fun t => t.1 < (allChords (5 + 1)).length && t.2.1 < (allChords (5 + 1)).length &&
      checkRecipe 5 1 [] [] [] [(allChords (5 + 1)).getD t.1 (0, 0), (allChords (5 + 1)).getD t.2.1 (0, 0)] t.2.2) = true := by
  have hch : c0_b2_5_1_chunks.all (fun ch => ch.all fun t =>
      t.1 < (allChords (5 + 1)).length && t.2.1 < (allChords (5 + 1)).length &&
      checkRecipe 5 1 [] [] [] [(allChords (5 + 1)).getD t.1 (0, 0), (allChords (5 + 1)).getD t.2.1 (0, 0)] t.2.2) = true := by decide
  rw [List.all_eq_true]; intro t ht; rw [c0_b2_5_1, List.mem_flatten] at ht
  obtain ⟨ch, hchm, htch⟩ := ht
  exact (List.all_eq_true.mp ((List.all_eq_true.mp hch) ch hchm)) t htch

private lemma c0_okadj_5_1 :
    (List.range (allChords (5 + 1)).length).all (fun i =>
      (List.range (allChords (5 + 1)).length).all fun j =>
        if isAdjBit c0_adj_5_1 i j then
          c0_b2_5_1.any fun t => (t.1 == i && t.2.1 == j) || (t.1 == j && t.2.1 == i)
        else true) = true :=
  c0_okadj_of_rows (allChords (5 + 1)).length c0_adj_5_1 c0_b2_5_1_chunks (by decide)

private def c0_b1_6_1 : List (ℕ × ℕ) := [(0,1081344),(4,32768),(5,1081344),(9,32768),(10,32768),(11,1081344),(16,32768),(17,1081344),(22,32768),(23,1081344),(28,32768),(29,1081344),(30,1081344),(34,32768)]
private def c0_b2_6_1_c0 : List (ℕ × ℕ × ℕ) := [(1,6,1114112),(1,13,2686976),(1,20,1638400),(1,31,2162688),(2,7,1114112),(2,14,2686976),(2,18,2686976),(2,21,1638400),(2,25,1638400),(2,32,2162688),(3,8,1114112),(3,19,2686976),(3,26,1638400),(3,33,2162688),(6,12,1114112),(6,19,2686976),(6,26,1638400),(7,13,1114112),(7,15,2686976),(7,24,2686976),(7,27,1638400),(7,31,1638400),(8,14,1114112),(8,20,2686976),(8,32,1638400),(12,18,1114112),(12,20,2686976),(12,32,1638400),(13,19,1114112),(13,21,2686976),(13,25,2686976),(13,33,1638400),(14,15,1114112),(14,26,2686976),(15,21,1114112),(15,32,2686976),(18,24,1114112),(18,26,2686976),(19,20,1114112),(19,27,2686976),(19,31,2686976),(20,26,1114112),(20,33,2686976),(21,27,1114112),(24,25,1114112),(24,32,2686976),(25,31,1114112),(26,32,1114112),(27,33,1114112)]
private def c0_b2_6_1_chunks : List (List (ℕ × ℕ × ℕ)) := [c0_b2_6_1_c0]
private def c0_b2_6_1 : List (ℕ × ℕ × ℕ) := c0_b2_6_1_chunks.flatten
private def c0_adj_6_1 : List ℕ := [0,2148540480,4330897536,8657568000,0,0,67637250,2298519556,4296032264,0,0,0,4296278080,8626110594,67141892,4297080960,0,0,83890180,2282758216,8657572098,134258692,0,0,4328784000,2164269060,4296294472,8592556160,0,0,0,34078850,83923204,135274504,0]
private lemma c0_ok1_6_1 :
    c0_b1_6_1.all (fun p => p.1 < (allChords (6 + 1)).length &&
      checkRecipe 6 1 [] [] [] [(allChords (6 + 1)).getD p.1 (0, 0)] p.2) = true := by decide

private lemma c0_ok2_6_1 :
    c0_b2_6_1.all (fun t => t.1 < (allChords (6 + 1)).length && t.2.1 < (allChords (6 + 1)).length &&
      checkRecipe 6 1 [] [] [] [(allChords (6 + 1)).getD t.1 (0, 0), (allChords (6 + 1)).getD t.2.1 (0, 0)] t.2.2) = true := by
  have hch : c0_b2_6_1_chunks.all (fun ch => ch.all fun t =>
      t.1 < (allChords (6 + 1)).length && t.2.1 < (allChords (6 + 1)).length &&
      checkRecipe 6 1 [] [] [] [(allChords (6 + 1)).getD t.1 (0, 0), (allChords (6 + 1)).getD t.2.1 (0, 0)] t.2.2) = true := by decide
  rw [List.all_eq_true]; intro t ht; rw [c0_b2_6_1, List.mem_flatten] at ht
  obtain ⟨ch, hchm, htch⟩ := ht
  exact (List.all_eq_true.mp ((List.all_eq_true.mp hch) ch hchm)) t htch

private lemma c0_okadj_6_1 :
    (List.range (allChords (6 + 1)).length).all (fun i =>
      (List.range (allChords (6 + 1)).length).all fun j =>
        if isAdjBit c0_adj_6_1 i j then
          c0_b2_6_1.any fun t => (t.1 == i && t.2.1 == j) || (t.1 == j && t.2.1 == i)
        else true) = true :=
  c0_okadj_of_rows (allChords (6 + 1)).length c0_adj_6_1 c0_b2_6_1_chunks (by decide)

private def c0_b1_6_2 : List (ℕ × ℕ) := [(0,1081348),(1,1081344),(4,32768),(5,32772),(6,1081348),(7,1081344),(10,32768),(11,32772),(12,32772),(13,1081348),(14,1081344),(17,32768),(18,32768),(19,32772),(20,1081348),(21,1081344),(25,32768),(26,32772),(27,1081348),(28,1081344),(32,32768),(33,32772),(34,1081348),(35,1081344),(36,1081344),(39,32768),(40,32772),(41,1081348),(42,1081348),(43,1081344),(46,32768),(47,32772)]
private def c0_b2_6_2_c0 : List (ℕ × ℕ × ℕ) := [(2,8,1114116),(2,9,1114112),(2,16,2686976),(2,22,2686980),(2,30,1638404),(2,31,1638400),(2,38,2162688),(2,44,2162692),(3,9,1114116),(3,15,1114112),(3,22,2686976),(3,23,2686980),(3,31,1638404),(3,37,1638400),(3,44,2162688),(3,45,2162692),(8,15,1114116),(8,16,1114112),(8,23,2686976),(8,29,2686980),(8,37,1638404),(8,38,1638400),(8,45,2162688),(9,16,1114116),(9,22,1114112),(9,24,2686980),(9,29,2686976),(9,38,1638404),(9,44,1638400),(15,22,1114116),(15,23,1114112),(15,24,2686976),(15,30,2686980),(15,44,1638404),(15,45,1638400),(16,23,1114116),(16,29,1114112),(16,30,2686976),(16,31,2686980),(16,45,1638404),(22,24,1114112),(22,29,1114116),(22,31,2686976),(22,37,2686980),(23,24,1114116),(23,30,1114112),(23,37,2686976),(23,38,2686980),(24,31,1114116),(24,37,1114112),(24,44,2686976),(24,45,2686980),(29,30,1114116),(29,31,1114112),(29,38,2686976),(29,44,2686980),(30,37,1114116),(30,38,1114112),(30,45,2686976),(31,38,1114116),(31,44,1114112),(37,44,1114116),(37,45,1114112),(38,45,1114116)]
private def c0_b2_6_2_chunks : List (List (ℕ × ℕ × ℕ)) := [c0_b2_6_2_c0]
private def c0_b2_6_2 : List (ℕ × ℕ × ℕ) := c0_b2_6_2_chunks.flatten
private def c0_adj_6_2 : List ℕ := [0,0,17870289437440,52916157186560,0,0,0,0,35597234307076,17867621859340,0,0,0,0,0,52777661235464,35188138574596,0,0,0,0,0,140140118540,413407478024,52916157186560,0,0,0,0,17870289437440,35597234307076,17867621859340,0,0,0,0,0,52777661235464,35188138574596,0,0,0,0,0,140140118540,413407478024,0,0]
private lemma c0_ok1_6_2 :
    c0_b1_6_2.all (fun p => p.1 < (allChords (6 + 2)).length &&
      checkRecipe 6 2 [] [] [] [(allChords (6 + 2)).getD p.1 (0, 0)] p.2) = true := by decide

private lemma c0_ok2_6_2 :
    c0_b2_6_2.all (fun t => t.1 < (allChords (6 + 2)).length && t.2.1 < (allChords (6 + 2)).length &&
      checkRecipe 6 2 [] [] [] [(allChords (6 + 2)).getD t.1 (0, 0), (allChords (6 + 2)).getD t.2.1 (0, 0)] t.2.2) = true := by
  have hch : c0_b2_6_2_chunks.all (fun ch => ch.all fun t =>
      t.1 < (allChords (6 + 2)).length && t.2.1 < (allChords (6 + 2)).length &&
      checkRecipe 6 2 [] [] [] [(allChords (6 + 2)).getD t.1 (0, 0), (allChords (6 + 2)).getD t.2.1 (0, 0)] t.2.2) = true := by decide
  rw [List.all_eq_true]; intro t ht; rw [c0_b2_6_2, List.mem_flatten] at ht
  obtain ⟨ch, hchm, htch⟩ := ht
  exact (List.all_eq_true.mp ((List.all_eq_true.mp hch) ch hchm)) t htch

private lemma c0_okadj_6_2 :
    (List.range (allChords (6 + 2)).length).all (fun i =>
      (List.range (allChords (6 + 2)).length).all fun j =>
        if isAdjBit c0_adj_6_2 i j then
          c0_b2_6_2.any fun t => (t.1 == i && t.2.1 == j) || (t.1 == j && t.2.1 == i)
        else true) = true :=
  c0_okadj_of_rows (allChords (6 + 2)).length c0_adj_6_2 c0_b2_6_2_chunks (by decide)

private def c0_b1_7_1 : List (ℕ × ℕ) := [(0,1081344),(5,32768),(6,1081344),(11,32768),(12,32768),(13,1081344),(19,32768),(20,1081344),(26,32768),(27,1081344),(33,32768),(34,1081344),(40,32768),(41,1081344),(42,1081344),(47,32768)]
private def c0_b2_7_1_c0 : List (ℕ × ℕ × ℕ) := [(1,7,1114112),(1,16,2686976),(1,24,1638400),(1,43,2162688),(2,8,1114112),(2,17,2686976),(2,22,2686976),(2,25,1638400),(2,30,1638400),(2,44,2162688),(3,9,1114112),(3,23,2686976),(3,28,2686976),(3,31,1638400),(3,36,1638400),(3,45,2162688),(4,10,1114112),(4,29,2686976),(4,37,1638400),(4,46,2162688),(7,14,1114112),(7,23,2686976),(7,31,1638400),(8,15,1114112),(8,18,2686976),(8,29,2686976),(8,32,1638400),(8,37,1638400),(9,16,1114112),(9,24,2686976),(9,35,2686976),(9,38,1638400),(9,43,1638400),(10,17,1114112),(10,30,2686976),(10,44,1638400),(14,21,1114112),(14,24,2686976),(14,38,1638400),(15,22,1114112),(15,25,2686976),(15,30,2686976),(15,39,1638400),(15,44,1638400),(16,23,1114112),(16,31,2686976),(16,36,2686976),(16,45,1638400),(17,18,1114112),(17,37,2686976),(18,25,1114112),(18,44,2686976),(21,28,1114112),(21,31,2686976),(21,45,1638400),(22,29,1114112),(22,32,2686976),(22,37,2686976),(22,46,1638400),(23,24,1114112),(23,38,2686976),(23,43,2686976),(24,31,1114112),(24,45,2686976),(25,32,1114112),(28,35,1114112),(28,38,2686976),(29,30,1114112),(29,39,2686976),(29,44,2686976),(30,37,1114112),(30,46,2686976),(31,38,1114112),(32,39,1114112),(35,36,1114112)]
private def c0_b2_7_1_c1 : List (ℕ × ℕ × ℕ) := [(35,45,2686976),(36,43,1114112),(37,44,1114112),(38,45,1114112),(39,46,1114112)]
private def c0_b2_7_1_chunks : List (List (ℕ × ℕ × ℕ)) := [c0_b2_7_1_c0, c0_b2_7_1_c1]
private def c0_b2_7_1 : List (ℕ × ℕ × ℕ) := c0_b2_7_1_chunks.flatten
private def c0_adj_7_1 : List ℕ := [0,8796109865088,17593297666304,35255515873792,70506720003072,0,0,2155888642,142271086596,9105347510280,17593259917328,0,0,0,274896781440,18143053349120,35255247438338,137439216644,17592219730176,0,0,35186788024320,70511015002116,9070987772040,35186527977986,4295262212,0,0,309239742472,18143019794704,70506720035844,274896846984,549793562880,0,0,35253360001536,8830452826120,17593264111888,35186796413440,70373576048640,0,0,0,68727865858,137976120324,309256585224,550833750032,0]
private lemma c0_ok1_7_1 :
    c0_b1_7_1.all (fun p => p.1 < (allChords (7 + 1)).length &&
      checkRecipe 7 1 [] [] [] [(allChords (7 + 1)).getD p.1 (0, 0)] p.2) = true := by decide

private lemma c0_ok2_7_1 :
    c0_b2_7_1.all (fun t => t.1 < (allChords (7 + 1)).length && t.2.1 < (allChords (7 + 1)).length &&
      checkRecipe 7 1 [] [] [] [(allChords (7 + 1)).getD t.1 (0, 0), (allChords (7 + 1)).getD t.2.1 (0, 0)] t.2.2) = true := by
  have hch : c0_b2_7_1_chunks.all (fun ch => ch.all fun t =>
      t.1 < (allChords (7 + 1)).length && t.2.1 < (allChords (7 + 1)).length &&
      checkRecipe 7 1 [] [] [] [(allChords (7 + 1)).getD t.1 (0, 0), (allChords (7 + 1)).getD t.2.1 (0, 0)] t.2.2) = true := by decide
  rw [List.all_eq_true]; intro t ht; rw [c0_b2_7_1, List.mem_flatten] at ht
  obtain ⟨ch, hchm, htch⟩ := ht
  exact (List.all_eq_true.mp ((List.all_eq_true.mp hch) ch hchm)) t htch

private lemma c0_okadj_7_1 :
    (List.range (allChords (7 + 1)).length).all (fun i =>
      (List.range (allChords (7 + 1)).length).all fun j =>
        if isAdjBit c0_adj_7_1 i j then
          c0_b2_7_1.any fun t => (t.1 == i && t.2.1 == j) || (t.1 == j && t.2.1 == i)
        else true) = true :=
  c0_okadj_of_rows (allChords (7 + 1)).length c0_adj_7_1 c0_b2_7_1_chunks (by decide)

private def c0_b1_7_2 : List (ℕ × ℕ) := [(0,1081348),(1,1081344),(5,32768),(6,32772),(7,1081348),(8,1081344),(12,32768),(13,32772),(14,32772),(15,1081348),(16,1081344),(20,32768),(21,32768),(22,32772),(23,1081348),(24,1081344),(29,32768),(30,32772),(31,1081348),(32,1081344),(37,32768),(38,32772),(39,1081348),(40,1081344),(45,32768),(46,32772),(47,1081348),(48,1081344),(49,1081344),(53,32768),(54,32772),(55,1081348),(56,1081348),(57,1081344),(61,32768),(62,32772)]
private def c0_b2_7_2_c0 : List (ℕ × ℕ × ℕ) := [(2,9,1114116),(2,10,1114112),(2,19,2686976),(2,25,2686976),(2,26,2686980),(2,35,1638404),(2,36,1638400),(2,42,1638400),(2,51,2162688),(2,58,2162692),(3,10,1114116),(3,11,1114112),(3,17,1114112),(3,26,2686976),(3,27,2686980),(3,33,2686980),(3,36,1638404),(3,42,1638404),(3,43,1638400),(3,52,2162688),(3,58,2162688),(3,59,2162692),(4,11,1114116),(4,18,1114112),(4,27,2686976),(4,33,2686976),(4,34,2686980),(4,43,1638404),(4,44,1638400),(4,50,1638400),(4,59,2162688),(4,60,2162692),(9,17,1114116),(9,18,1114112),(9,27,2686976),(9,33,2686976),(9,34,2686980),(9,43,1638404),(9,44,1638400),(9,50,1638400),(9,59,2162688),(10,18,1114116),(10,19,1114112),(10,25,1114112),(10,28,2686980),(10,34,2686976),(10,41,2686980),(10,44,1638404),(10,50,1638404),(10,51,1638400),(10,60,2162688),(11,19,1114116),(11,26,1114112),(11,28,2686976),(11,35,2686980),(11,41,2686976),(11,51,1638404),(11,52,1638400),(11,58,1638400),(17,25,1114116),(17,26,1114112),(17,28,2686976),(17,35,2686980),(17,41,2686976),(17,51,1638404),(17,52,1638400),(17,58,1638400),(18,26,1114116),(18,27,1114112),(18,33,1114112),(18,35,2686976),(18,36,2686980),(18,42,2686980),(18,52,1638404),(18,58,1638404)]
private def c0_b2_7_2_c1 : List (ℕ × ℕ × ℕ) := [(18,59,1638400),(19,27,1114116),(19,34,1114112),(19,36,2686976),(19,42,2686976),(19,43,2686980),(19,59,1638404),(19,60,1638400),(25,33,1114116),(25,34,1114112),(25,36,2686976),(25,42,2686976),(25,43,2686980),(25,59,1638404),(25,60,1638400),(26,28,1114112),(26,34,1114116),(26,41,1114112),(26,43,2686976),(26,44,2686980),(26,50,2686980),(26,60,1638404),(27,28,1114116),(27,35,1114112),(27,44,2686976),(27,50,2686976),(27,51,2686980),(28,36,1114116),(28,43,1114112),(28,52,2686976),(28,58,2686976),(28,59,2686980),(33,35,1114112),(33,41,1114116),(33,44,2686976),(33,50,2686976),(33,51,2686980),(34,35,1114116),(34,36,1114112),(34,42,1114112),(34,51,2686976),(34,52,2686980),(34,58,2686980),(35,43,1114116),(35,44,1114112),(35,50,1114112),(35,59,2686976),(35,60,2686980),(36,44,1114116),(36,51,1114112),(36,60,2686976),(41,42,1114116),(41,43,1114112),(41,52,2686976),(41,58,2686976),(41,59,2686980),(42,50,1114116),(42,51,1114112),(42,60,2686976),(43,51,1114116),(43,52,1114112),(43,58,1114112),(44,52,1114116),(44,59,1114112),(50,58,1114116),(50,59,1114112),(51,59,1114116),(51,60,1114112),(52,60,1114116)]
private def c0_b2_7_2_chunks : List (List (ℕ × ℕ × ℕ)) := [c0_b2_7_2_c0, c0_b2_7_2_c1]
private def c0_b2_7_2 : List (ℕ × ℕ × ℕ) := c0_b2_7_2_chunks.flatten
private def c0_adj_7_2 : List ℕ := [0,0,290486677192312320,869207999732911104,1730534571000465408,0,0,0,0,577613066393747460,1156319013019320332,294988009311830040,0,0,0,0,0,294988009344860680,869199237999494672,1729395537083370500,0,0,0,0,0,1729395545539216388,1154076009264711692,3395326535533080,869203593096465408,0,0,0,0,3397525323383320,294990276819682832,1730534571000596484,1155190914089222156,0,0,0,0,869207930879216640,1156301420564840460,294988009345384984,580964463801271824,0,0,0,0,0,864695569652647440,1729395545673436164,1152950109357869064,0,0,0,0,0,1136912471820300,3397525592343064,6759900667970576,0,0]
private lemma c0_ok1_7_2 :
    c0_b1_7_2.all (fun p => p.1 < (allChords (7 + 2)).length &&
      checkRecipe 7 2 [] [] [] [(allChords (7 + 2)).getD p.1 (0, 0)] p.2) = true := by decide

private lemma c0_ok2_7_2 :
    c0_b2_7_2.all (fun t => t.1 < (allChords (7 + 2)).length && t.2.1 < (allChords (7 + 2)).length &&
      checkRecipe 7 2 [] [] [] [(allChords (7 + 2)).getD t.1 (0, 0), (allChords (7 + 2)).getD t.2.1 (0, 0)] t.2.2) = true := by
  have hch : c0_b2_7_2_chunks.all (fun ch => ch.all fun t =>
      t.1 < (allChords (7 + 2)).length && t.2.1 < (allChords (7 + 2)).length &&
      checkRecipe 7 2 [] [] [] [(allChords (7 + 2)).getD t.1 (0, 0), (allChords (7 + 2)).getD t.2.1 (0, 0)] t.2.2) = true := by decide
  rw [List.all_eq_true]; intro t ht; rw [c0_b2_7_2, List.mem_flatten] at ht
  obtain ⟨ch, hchm, htch⟩ := ht
  exact (List.all_eq_true.mp ((List.all_eq_true.mp hch) ch hchm)) t htch

private lemma c0_okadj_7_2 :
    (List.range (allChords (7 + 2)).length).all (fun i =>
      (List.range (allChords (7 + 2)).length).all fun j =>
        if isAdjBit c0_adj_7_2 i j then
          c0_b2_7_2.any fun t => (t.1 == i && t.2.1 == j) || (t.1 == j && t.2.1 == i)
        else true) = true :=
  c0_okadj_of_rows (allChords (7 + 2)).length c0_adj_7_2 c0_b2_7_2_chunks (by decide)

private def c0_b1_8_1 : List (ℕ × ℕ) := [(0,1081344),(6,32768),(7,1081344),(13,32768),(14,32768),(15,1081344),(22,32768),(23,1081344),(30,32768),(31,1081344),(38,32768),(39,1081344),(46,32768),(47,1081344),(54,32768),(55,1081344),(56,1081344),(62,32768)]
private def c0_b2_8_1_c0 : List (ℕ × ℕ × ℕ) := [(1,8,1114112),(1,19,2686976),(1,28,1638400),(1,57,2162688),(2,9,1114112),(2,20,2686976),(2,26,2686976),(2,29,1638400),(2,35,1638400),(2,58,2162688),(3,10,1114112),(3,27,2686976),(3,33,2686976),(3,36,1638400),(3,42,1638400),(3,59,2162688),(4,11,1114112),(4,34,2686976),(4,40,2686976),(4,43,1638400),(4,49,1638400),(4,60,2162688),(5,12,1114112),(5,41,2686976),(5,50,1638400),(5,61,2162688),(8,16,1114112),(8,27,2686976),(8,36,1638400),(9,17,1114112),(9,21,2686976),(9,34,2686976),(9,37,1638400),(9,43,1638400),(10,18,1114112),(10,28,2686976),(10,41,2686976),(10,44,1638400),(10,50,1638400),(11,19,1114112),(11,35,2686976),(11,48,2686976),(11,51,1638400),(11,57,1638400),(12,20,1114112),(12,42,2686976),(12,58,1638400),(16,24,1114112),(16,28,2686976),(16,44,1638400),(17,25,1114112),(17,29,2686976),(17,35,2686976),(17,45,1638400),(17,51,1638400),(18,26,1114112),(18,36,2686976),(18,42,2686976),(18,52,1638400),(18,58,1638400),(19,27,1114112),(19,43,2686976),(19,49,2686976),(19,59,1638400),(20,21,1114112),(20,50,2686976),(21,29,1114112),(21,58,2686976),(24,32,1114112),(24,36,2686976),(24,52,1638400),(25,33,1114112),(25,37,2686976),(25,43,2686976),(25,53,1638400)]
private def c0_b2_8_1_c1 : List (ℕ × ℕ × ℕ) := [(25,59,1638400),(26,34,1114112),(26,44,2686976),(26,50,2686976),(26,60,1638400),(27,28,1114112),(27,51,2686976),(27,57,2686976),(28,36,1114112),(28,59,2686976),(29,37,1114112),(32,40,1114112),(32,44,2686976),(32,60,1638400),(33,41,1114112),(33,45,2686976),(33,51,2686976),(33,61,1638400),(34,35,1114112),(34,52,2686976),(34,58,2686976),(35,43,1114112),(35,60,2686976),(36,44,1114112),(37,45,1114112),(40,48,1114112),(40,52,2686976),(41,42,1114112),(41,53,2686976),(41,59,2686976),(42,50,1114112),(42,61,2686976),(43,51,1114112),(44,52,1114112),(45,53,1114112),(48,49,1114112),(48,60,2686976),(49,57,1114112),(50,58,1114112),(51,59,1114112),(52,60,1114112),(53,61,1114112)]
private def c0_b2_8_1_chunks : List (List (ℕ × ℕ × ℕ)) := [c0_b2_8_1_c0, c0_b2_8_1_c1]
private def c0_b2_8_1 : List (ℕ × ℕ × ℕ) := c0_b2_8_1_chunks.flatten
private def c0_adj_8_1 : List ℕ := [0,144115188344815872,288230411116478976,576465227793564672,1153494367344789504,2306971108143796224,0,0,68853760002,8950714073092,1145691384840200,146648497226514448,288234774199271456,0,0,0,17592471257344,2287019115938304,292738442612179968,577032498484086786,1125899908943876,288230376689631744,0,0,4503672641880064,585476893680205824,1154065013879865348,146366988158501128,576460821157184514,137441181700,0,0,1152940196321296384,2308132192456278024,292734010205930000,1152930317879871492,17592471519496,35184942514688,0,0,4785078899048464,585472358194611232,2306971108144058376,2251834207502864,4503672708989952,9007345283760128,0,0,1153485554071898112,144396663053090832,288234774266381344,576469557120731136,1152940213501427712,2305880392642592768,0,0,0,562950087641090,1125917089075204,2253999139454984,4785113325895696,9011605891186720,0]
private lemma c0_ok1_8_1 :
    c0_b1_8_1.all (fun p => p.1 < (allChords (8 + 1)).length &&
      checkRecipe 8 1 [] [] [] [(allChords (8 + 1)).getD p.1 (0, 0)] p.2) = true := by decide

private lemma c0_ok2_8_1 :
    c0_b2_8_1.all (fun t => t.1 < (allChords (8 + 1)).length && t.2.1 < (allChords (8 + 1)).length &&
      checkRecipe 8 1 [] [] [] [(allChords (8 + 1)).getD t.1 (0, 0), (allChords (8 + 1)).getD t.2.1 (0, 0)] t.2.2) = true := by
  have hch : c0_b2_8_1_chunks.all (fun ch => ch.all fun t =>
      t.1 < (allChords (8 + 1)).length && t.2.1 < (allChords (8 + 1)).length &&
      checkRecipe 8 1 [] [] [] [(allChords (8 + 1)).getD t.1 (0, 0), (allChords (8 + 1)).getD t.2.1 (0, 0)] t.2.2) = true := by decide
  rw [List.all_eq_true]; intro t ht; rw [c0_b2_8_1, List.mem_flatten] at ht
  obtain ⟨ch, hchm, htch⟩ := ht
  exact (List.all_eq_true.mp ((List.all_eq_true.mp hch) ch hchm)) t htch

private lemma c0_okadj_8_1 :
    (List.range (allChords (8 + 1)).length).all (fun i =>
      (List.range (allChords (8 + 1)).length).all fun j =>
        if isAdjBit c0_adj_8_1 i j then
          c0_b2_8_1.any fun t => (t.1 == i && t.2.1 == j) || (t.1 == j && t.2.1 == i)
        else true) = true :=
  c0_okadj_of_rows (allChords (8 + 1)).length c0_adj_8_1 c0_b2_8_1_chunks (by decide)

private def c0_b1_8_2 : List (ℕ × ℕ) := [(0,1081348),(1,1081344),(6,32768),(7,32772),(8,1081348),(9,1081344),(14,32768),(15,32772),(16,32772),(17,1081348),(18,1081344),(23,32768),(24,32768),(25,32772),(26,1081348),(27,1081344),(33,32768),(34,32772),(35,1081348),(36,1081344),(42,32768),(43,32772),(44,1081348),(45,1081344),(51,32768),(52,32772),(53,1081348),(54,1081344),(60,32768),(61,32772),(62,1081348),(63,1081344),(64,1081344),(69,32768),(70,32772),(71,1081348),(72,1081348),(73,1081344),(78,32768),(79,32772)]
private def c0_b2_8_2_c0 : List (ℕ × ℕ × ℕ) := [(2,10,1114116),(2,11,1114112),(2,22,2686976),(2,29,2686976),(2,30,2686980),(2,40,1638404),(2,41,1638400),(2,48,1638400),(2,66,2162688),(2,74,2162692),(3,11,1114116),(3,12,1114112),(3,19,1114112),(3,30,2686976),(3,31,2686980),(3,37,2686976),(3,38,2686980),(3,41,1638404),(3,48,1638404),(3,49,1638400),(3,56,1638400),(3,67,2162688),(3,74,2162688),(3,75,2162692),(4,12,1114116),(4,13,1114112),(4,20,1114112),(4,31,2686976),(4,38,2686976),(4,39,2686980),(4,46,2686980),(4,49,1638404),(4,50,1638400),(4,56,1638404),(4,57,1638400),(4,68,2162688),(4,75,2162688),(4,76,2162692),(5,13,1114116),(5,21,1114112),(5,39,2686976),(5,46,2686976),(5,47,2686980),(5,57,1638404),(5,58,1638400),(5,65,1638400),(5,76,2162688),(5,77,2162692),(10,19,1114116),(10,20,1114112),(10,31,2686976),(10,38,2686976),(10,39,2686980),(10,49,1638404),(10,50,1638400),(10,57,1638400),(10,75,2162688),(11,20,1114116),(11,21,1114112),(11,28,1114112),(11,32,2686980),(11,39,2686976),(11,46,2686976),(11,47,2686980),(11,50,1638404),(11,57,1638404),(11,58,1638400),(11,65,1638400),(11,76,2162688),(12,21,1114116),(12,22,1114112),(12,29,1114112),(12,32,2686976),(12,40,2686980),(12,47,2686976)]
private def c0_b2_8_2_c1 : List (ℕ × ℕ × ℕ) := [(12,55,2686980),(12,58,1638404),(12,59,1638400),(12,65,1638404),(12,66,1638400),(12,77,2162688),(13,22,1114116),(13,30,1114112),(13,40,2686976),(13,48,2686980),(13,55,2686976),(13,66,1638404),(13,67,1638400),(13,74,1638400),(19,28,1114116),(19,29,1114112),(19,32,2686976),(19,40,2686980),(19,47,2686976),(19,58,1638404),(19,59,1638400),(19,66,1638400),(20,29,1114116),(20,30,1114112),(20,37,1114112),(20,40,2686976),(20,41,2686980),(20,48,2686980),(20,55,2686976),(20,59,1638404),(20,66,1638404),(20,67,1638400),(20,74,1638400),(21,30,1114116),(21,31,1114112),(21,38,1114112),(21,41,2686976),(21,48,2686976),(21,49,2686980),(21,56,2686980),(21,67,1638404),(21,68,1638400),(21,74,1638404),(21,75,1638400),(22,31,1114116),(22,39,1114112),(22,49,2686976),(22,56,2686976),(22,57,2686980),(22,75,1638404),(22,76,1638400),(28,37,1114116),(28,38,1114112),(28,41,2686976),(28,48,2686976),(28,49,2686980),(28,67,1638404),(28,68,1638400),(28,75,1638400),(29,38,1114116),(29,39,1114112),(29,46,1114112),(29,49,2686976),(29,50,2686980),(29,56,2686976),(29,57,2686980),(29,68,1638404),(29,75,1638404),(29,76,1638400),(30,32,1114112),(30,39,1114116),(30,47,1114112),(30,50,2686976),(30,57,2686976),(30,58,2686980)]
private def c0_b2_8_2_c2 : List (ℕ × ℕ × ℕ) := [(30,65,2686980),(30,76,1638404),(30,77,1638400),(31,32,1114116),(31,40,1114112),(31,58,2686976),(31,65,2686976),(31,66,2686980),(32,41,1114116),(32,49,1114112),(32,67,2686976),(32,74,2686976),(32,75,2686980),(37,46,1114116),(37,47,1114112),(37,50,2686976),(37,57,2686976),(37,58,2686980),(37,76,1638404),(37,77,1638400),(38,40,1114112),(38,47,1114116),(38,55,1114112),(38,58,2686976),(38,59,2686980),(38,65,2686976),(38,66,2686980),(38,77,1638404),(39,40,1114116),(39,41,1114112),(39,48,1114112),(39,59,2686976),(39,66,2686976),(39,67,2686980),(39,74,2686980),(40,49,1114116),(40,50,1114112),(40,57,1114112),(40,68,2686976),(40,75,2686976),(40,76,2686980),(41,50,1114116),(41,58,1114112),(41,76,2686976),(46,48,1114112),(46,55,1114116),(46,59,2686976),(46,66,2686976),(46,67,2686980),(47,48,1114116),(47,49,1114112),(47,56,1114112),(47,67,2686976),(47,68,2686980),(47,74,2686976),(47,75,2686980),(48,57,1114116),(48,58,1114112),(48,65,1114112),(48,76,2686976),(48,77,2686980),(49,58,1114116),(49,59,1114112),(49,66,1114112),(49,77,2686976),(50,59,1114116),(50,67,1114112),(55,56,1114116),(55,57,1114112),(55,68,2686976),(55,75,2686976),(55,76,2686980),(56,65,1114116),(56,66,1114112),(56,77,2686976)]
private def c0_b2_8_2_c3 : List (ℕ × ℕ × ℕ) := [(57,66,1114116),(57,67,1114112),(57,74,1114112),(58,67,1114116),(58,68,1114112),(58,75,1114112),(59,68,1114116),(59,76,1114112),(65,74,1114116),(65,75,1114112),(66,75,1114116),(66,76,1114112),(67,76,1114116),(67,77,1114112),(68,77,1114116)]
private def c0_b2_8_2_chunks : List (List (ℕ × ℕ × ℕ)) := [c0_b2_8_2_c0, c0_b2_8_2_c1, c0_b2_8_2_c2, c0_b2_8_2_c3]
private def c0_b2_8_2 : List (ℕ × ℕ × ℕ) := c0_b2_8_2_chunks.flatten
private def c0_adj_8_2 : List ℕ := [0,0,18963253192548545465344,56816044651658948909056,113632161426878338445312,226710917223110607380480,0,0,0,0,37779077667821880606724,75595190897186431827980,151227308778038216359960,19110863171735680712752,0,0,0,0,0,74651809265393599496,19111439634824979024912,57111192556700862257184,113337012325155455643652,0,0,0,0,0,38221654567762461722624,113632161426876191477764,226710918278646066061324,110968695922221909016,56815972312177617410048,0,0,0,0,226674024860313606684680,151227308778034185634840,19111403605890525301808,113632089298915556864004,75558153082744704335884,0,0,0,0,221973700046789543984,57111192554637130995744,226710917223110876864524,151190379261094046729240,148150416779564289040,0,0,0,0,113632159737476574883840,151226444085805954629656,19110863171873656540208,38221654567765682952224,75853013391136915984384,0,0,0,0,0,56668470133782856341536,113337012395799079301124,226674024860867659571208,151116628313591928324112,0,0,0,0,0,37037744627037249548,111004865457534534680,221973703346402363440,442794760201387905056,0,0]
private lemma c0_ok1_8_2 :
    c0_b1_8_2.all (fun p => p.1 < (allChords (8 + 2)).length &&
      checkRecipe 8 2 [] [] [] [(allChords (8 + 2)).getD p.1 (0, 0)] p.2) = true := by decide

private lemma c0_ok2_8_2 :
    c0_b2_8_2.all (fun t => t.1 < (allChords (8 + 2)).length && t.2.1 < (allChords (8 + 2)).length &&
      checkRecipe 8 2 [] [] [] [(allChords (8 + 2)).getD t.1 (0, 0), (allChords (8 + 2)).getD t.2.1 (0, 0)] t.2.2) = true := by
  have hch : c0_b2_8_2_chunks.all (fun ch => ch.all fun t =>
      t.1 < (allChords (8 + 2)).length && t.2.1 < (allChords (8 + 2)).length &&
      checkRecipe 8 2 [] [] [] [(allChords (8 + 2)).getD t.1 (0, 0), (allChords (8 + 2)).getD t.2.1 (0, 0)] t.2.2) = true := by decide
  rw [List.all_eq_true]; intro t ht; rw [c0_b2_8_2, List.mem_flatten] at ht
  obtain ⟨ch, hchm, htch⟩ := ht
  exact (List.all_eq_true.mp ((List.all_eq_true.mp hch) ch hchm)) t htch

private lemma c0_okadj_8_2 :
    (List.range (allChords (8 + 2)).length).all (fun i =>
      (List.range (allChords (8 + 2)).length).all fun j =>
        if isAdjBit c0_adj_8_2 i j then
          c0_b2_8_2.any fun t => (t.1 == i && t.2.1 == j) || (t.1 == j && t.2.1 == i)
        else true) = true :=
  c0_okadj_of_rows (allChords (8 + 2)).length c0_adj_8_2 c0_b2_8_2_chunks (by decide)

private def c0_b1_9_1 : List (ℕ × ℕ) := [(0,1081344),(7,32768),(8,1081344),(15,32768),(16,32768),(17,1081344),(25,32768),(26,1081344),(34,32768),(35,1081344),(43,32768),(44,1081344),(52,32768),(53,1081344),(61,32768),(62,1081344),(70,32768),(71,1081344),(72,1081344),(79,32768)]
private def c0_b2_9_1_c0 : List (ℕ × ℕ × ℕ) := [(1,9,1114112),(1,22,2686976),(1,32,1638400),(1,73,2162688),(2,10,1114112),(2,23,2686976),(2,30,2686976),(2,33,1638400),(2,40,1638400),(2,74,2162688),(3,11,1114112),(3,31,2686976),(3,38,2686976),(3,41,1638400),(3,48,1638400),(3,75,2162688),(4,12,1114112),(4,39,2686976),(4,46,2686976),(4,49,1638400),(4,56,1638400),(4,76,2162688),(5,13,1114112),(5,47,2686976),(5,54,2686976),(5,57,1638400),(5,64,1638400),(5,77,2162688),(6,14,1114112),(6,55,2686976),(6,65,1638400),(6,78,2162688),(9,18,1114112),(9,31,2686976),(9,41,1638400),(10,19,1114112),(10,24,2686976),(10,39,2686976),(10,42,1638400),(10,49,1638400),(11,20,1114112),(11,32,2686976),(11,47,2686976),(11,50,1638400),(11,57,1638400),(12,21,1114112),(12,40,2686976),(12,55,2686976),(12,58,1638400),(12,65,1638400),(13,22,1114112),(13,48,2686976),(13,63,2686976),(13,66,1638400),(13,73,1638400),(14,23,1114112),(14,56,2686976),(14,74,1638400),(18,27,1114112),(18,32,2686976),(18,50,1638400),(19,28,1114112),(19,33,2686976),(19,40,2686976),(19,51,1638400),(19,58,1638400),(20,29,1114112),(20,41,2686976),(20,48,2686976),(20,59,1638400),(20,66,1638400),(21,30,1114112),(21,49,2686976),(21,56,2686976),(21,67,1638400)]
private def c0_b2_9_1_c1 : List (ℕ × ℕ × ℕ) := [(21,74,1638400),(22,31,1114112),(22,57,2686976),(22,64,2686976),(22,75,1638400),(23,24,1114112),(23,65,2686976),(24,33,1114112),(24,74,2686976),(27,36,1114112),(27,41,2686976),(27,59,1638400),(28,37,1114112),(28,42,2686976),(28,49,2686976),(28,60,1638400),(28,67,1638400),(29,38,1114112),(29,50,2686976),(29,57,2686976),(29,68,1638400),(29,75,1638400),(30,39,1114112),(30,58,2686976),(30,65,2686976),(30,76,1638400),(31,32,1114112),(31,66,2686976),(31,73,2686976),(32,41,1114112),(32,75,2686976),(33,42,1114112),(36,45,1114112),(36,50,2686976),(36,68,1638400),(37,46,1114112),(37,51,2686976),(37,58,2686976),(37,69,1638400),(37,76,1638400),(38,47,1114112),(38,59,2686976),(38,66,2686976),(38,77,1638400),(39,40,1114112),(39,67,2686976),(39,74,2686976),(40,49,1114112),(40,76,2686976),(41,50,1114112),(42,51,1114112),(45,54,1114112),(45,59,2686976),(45,77,1638400),(46,55,1114112),(46,60,2686976),(46,67,2686976),(46,78,1638400),(47,48,1114112),(47,68,2686976),(47,75,2686976),(48,57,1114112),(48,77,2686976),(49,58,1114112),(50,59,1114112),(51,60,1114112),(54,63,1114112),(54,68,2686976),(55,56,1114112),(55,69,2686976),(55,76,2686976),(56,65,1114112),(56,78,2686976),(57,66,1114112),(58,67,1114112)]
private def c0_b2_9_1_c2 : List (ℕ × ℕ × ℕ) := [(59,68,1114112),(60,69,1114112),(63,64,1114112),(63,77,2686976),(64,73,1114112),(65,74,1114112),(66,75,1114112),(67,76,1114112),(68,77,1114112),(69,78,1114112)]
private def c0_b2_9_1_chunks : List (List (ℕ × ℕ × ℕ)) := [c0_b2_9_1_c0, c0_b2_9_1_c1, c0_b2_9_1_c2]
private def c0_b2_9_1 : List (ℕ × ℕ × ℕ) := c0_b2_9_1_chunks.flatten
private def c0_adj_9_1 : List ℕ := [0,9444732965743589589504,18889465932587764548608,37778932146908187068416,75557936417376814764032,151134336466226430091264,302268384420601731760128,0,0,2201171001346,567897773047812,145381829767069704,37217748420103503888,9527743595545964314656,18889537989072627171392,0,0,0,1125904336028160,290483284335395840,74363720721678469120,19037112504613322362880,37797522722221094608898,36893488147435896836,18889465931487179179008,0,0,576463020046417920,148727441579722670080,38074225009499376189440,75595045444987652145156,9518519942038427795976,37778931865158332712962,4398063812612,0,0,295149066263765975040,76148450088818007080960,151190091029613813694472,19037039885168842638352,75557864289414033182724,1125904337076744,2251808672056320,0,0,151116321927048179220480,302380217806686034853904,38074080049886369155104,151115871707754212106248,288231475933873168,576463020583290880,1152926040092835840,0,0,304371312400579690528,76148231664235811180608,302268384420601733857296,73787257770355984416,147574515678143057920,295149066538644930560,590298132527531950080,0,0,151134192210300865880064,9453956337776149397536,18889537989073700917312,37779075978422264012800,75558152027209245655040,151116322067786204446720,302232643854096358440960,0,0,0,18446744075857043458,36893488697193807876,73787117037162594312,147609982624719699984,304371594150434308128,590367938321487757376,0]
private lemma c0_ok1_9_1 :
    c0_b1_9_1.all (fun p => p.1 < (allChords (9 + 1)).length &&
      checkRecipe 9 1 [] [] [] [(allChords (9 + 1)).getD p.1 (0, 0)] p.2) = true := by decide

private lemma c0_ok2_9_1 :
    c0_b2_9_1.all (fun t => t.1 < (allChords (9 + 1)).length && t.2.1 < (allChords (9 + 1)).length &&
      checkRecipe 9 1 [] [] [] [(allChords (9 + 1)).getD t.1 (0, 0), (allChords (9 + 1)).getD t.2.1 (0, 0)] t.2.2) = true := by
  have hch : c0_b2_9_1_chunks.all (fun ch => ch.all fun t =>
      t.1 < (allChords (9 + 1)).length && t.2.1 < (allChords (9 + 1)).length &&
      checkRecipe 9 1 [] [] [] [(allChords (9 + 1)).getD t.1 (0, 0), (allChords (9 + 1)).getD t.2.1 (0, 0)] t.2.2) = true := by decide
  rw [List.all_eq_true]; intro t ht; rw [c0_b2_9_1, List.mem_flatten] at ht
  obtain ⟨ch, hchm, htch⟩ := ht
  exact (List.all_eq_true.mp ((List.all_eq_true.mp hch) ch hchm)) t htch

private lemma c0_okadj_9_1 :
    (List.range (allChords (9 + 1)).length).all (fun i =>
      (List.range (allChords (9 + 1)).length).all fun j =>
        if isAdjBit c0_adj_9_1 i j then
          c0_b2_9_1.any fun t => (t.1 == i && t.2.1 == j) || (t.1 == j && t.2.1 == i)
        else true) = true :=
  c0_okadj_of_rows (allChords (9 + 1)).length c0_adj_9_1 c0_b2_9_1_chunks (by decide)

private def c0_b1_9_2 : List (ℕ × ℕ) := [(0,1081348),(1,1081344),(7,32768),(8,32772),(9,1081348),(10,1081344),(16,32768),(17,32772),(18,32772),(19,1081348),(20,1081344),(26,32768),(27,32768),(28,32772),(29,1081348),(30,1081344),(37,32768),(38,32772),(39,1081348),(40,1081344),(47,32768),(48,32772),(49,1081348),(50,1081344),(57,32768),(58,32772),(59,1081348),(60,1081344),(67,32768),(68,32772),(69,1081348),(70,1081344),(77,32768),(78,32772),(79,1081348),(80,1081344),(81,1081344),(87,32768),(88,32772),(89,1081348),(90,1081348),(91,1081344),(97,32768),(98,32772)]
private def c0_b2_9_2_c0 : List (ℕ × ℕ × ℕ) := [(2,11,1114116),(2,12,1114112),(2,25,2686976),(2,33,2686976),(2,34,2686980),(2,45,1638404),(2,46,1638400),(2,54,1638400),(2,83,2162688),(2,92,2162692),(3,12,1114116),(3,13,1114112),(3,21,1114112),(3,34,2686976),(3,35,2686980),(3,42,2686976),(3,43,2686980),(3,46,1638404),(3,54,1638404),(3,55,1638400),(3,63,1638400),(3,84,2162688),(3,92,2162688),(3,93,2162692),(4,13,1114116),(4,14,1114112),(4,22,1114112),(4,35,2686976),(4,43,2686976),(4,44,2686980),(4,51,2686976),(4,52,2686980),(4,55,1638404),(4,56,1638400),(4,63,1638404),(4,64,1638400),(4,72,1638400),(4,85,2162688),(4,93,2162688),(4,94,2162692),(5,14,1114116),(5,15,1114112),(5,23,1114112),(5,44,2686976),(5,52,2686976),(5,53,2686980),(5,61,2686980),(5,64,1638404),(5,65,1638400),(5,72,1638404),(5,73,1638400),(5,86,2162688),(5,94,2162688),(5,95,2162692),(6,15,1114116),(6,24,1114112),(6,53,2686976),(6,61,2686976),(6,62,2686980),(6,73,1638404),(6,74,1638400),(6,82,1638400),(6,95,2162688),(6,96,2162692),(11,21,1114116),(11,22,1114112),(11,35,2686976),(11,43,2686976),(11,44,2686980),(11,55,1638404),(11,56,1638400),(11,64,1638400),(11,93,2162688),(12,22,1114116),(12,23,1114112)]
private def c0_b2_9_2_c1 : List (ℕ × ℕ × ℕ) := [(12,31,1114112),(12,36,2686980),(12,44,2686976),(12,52,2686976),(12,53,2686980),(12,56,1638404),(12,64,1638404),(12,65,1638400),(12,73,1638400),(12,94,2162688),(13,23,1114116),(13,24,1114112),(13,32,1114112),(13,36,2686976),(13,45,2686980),(13,53,2686976),(13,61,2686976),(13,62,2686980),(13,65,1638404),(13,66,1638400),(13,73,1638404),(13,74,1638400),(13,82,1638400),(13,95,2162688),(14,24,1114116),(14,25,1114112),(14,33,1114112),(14,45,2686976),(14,54,2686980),(14,62,2686976),(14,71,2686980),(14,74,1638404),(14,75,1638400),(14,82,1638404),(14,83,1638400),(14,96,2162688),(15,25,1114116),(15,34,1114112),(15,54,2686976),(15,63,2686980),(15,71,2686976),(15,83,1638404),(15,84,1638400),(15,92,1638400),(21,31,1114116),(21,32,1114112),(21,36,2686976),(21,45,2686980),(21,53,2686976),(21,65,1638404),(21,66,1638400),(21,74,1638400),(22,32,1114116),(22,33,1114112),(22,41,1114112),(22,45,2686976),(22,46,2686980),(22,54,2686980),(22,62,2686976),(22,66,1638404),(22,74,1638404),(22,75,1638400),(22,83,1638400),(23,33,1114116),(23,34,1114112),(23,42,1114112),(23,46,2686976),(23,54,2686976),(23,55,2686980),(23,63,2686980),(23,71,2686976),(23,75,1638404),(23,76,1638400),(23,83,1638404),(23,84,1638400)]
private def c0_b2_9_2_c2 : List (ℕ × ℕ × ℕ) := [(23,92,1638400),(24,34,1114116),(24,35,1114112),(24,43,1114112),(24,55,2686976),(24,63,2686976),(24,64,2686980),(24,72,2686980),(24,84,1638404),(24,85,1638400),(24,92,1638404),(24,93,1638400),(25,35,1114116),(25,44,1114112),(25,64,2686976),(25,72,2686976),(25,73,2686980),(25,93,1638404),(25,94,1638400),(31,41,1114116),(31,42,1114112),(31,46,2686976),(31,54,2686976),(31,55,2686980),(31,75,1638404),(31,76,1638400),(31,84,1638400),(32,42,1114116),(32,43,1114112),(32,51,1114112),(32,55,2686976),(32,56,2686980),(32,63,2686976),(32,64,2686980),(32,76,1638404),(32,84,1638404),(32,85,1638400),(32,93,1638400),(33,43,1114116),(33,44,1114112),(33,52,1114112),(33,56,2686976),(33,64,2686976),(33,65,2686980),(33,72,2686976),(33,73,2686980),(33,85,1638404),(33,86,1638400),(33,93,1638404),(33,94,1638400),(34,36,1114112),(34,44,1114116),(34,53,1114112),(34,65,2686976),(34,73,2686976),(34,74,2686980),(34,82,2686980),(34,94,1638404),(34,95,1638400),(35,36,1114116),(35,45,1114112),(35,74,2686976),(35,82,2686976),(35,83,2686980),(36,46,1114116),(36,55,1114112),(36,84,2686976),(36,92,2686976),(36,93,2686980),(41,51,1114116),(41,52,1114112),(41,56,2686976),(41,64,2686976),(41,65,2686980),(41,85,1638404)]
private def c0_b2_9_2_c3 : List (ℕ × ℕ × ℕ) := [(41,86,1638400),(41,94,1638400),(42,52,1114116),(42,53,1114112),(42,61,1114112),(42,65,2686976),(42,66,2686980),(42,73,2686976),(42,74,2686980),(42,86,1638404),(42,94,1638404),(42,95,1638400),(43,45,1114112),(43,53,1114116),(43,62,1114112),(43,66,2686976),(43,74,2686976),(43,75,2686980),(43,82,2686976),(43,83,2686980),(43,95,1638404),(43,96,1638400),(44,45,1114116),(44,46,1114112),(44,54,1114112),(44,75,2686976),(44,83,2686976),(44,84,2686980),(44,92,2686980),(45,55,1114116),(45,56,1114112),(45,64,1114112),(45,85,2686976),(45,93,2686976),(45,94,2686980),(46,56,1114116),(46,65,1114112),(46,94,2686976),(51,61,1114116),(51,62,1114112),(51,66,2686976),(51,74,2686976),(51,75,2686980),(51,95,1638404),(51,96,1638400),(52,54,1114112),(52,62,1114116),(52,71,1114112),(52,75,2686976),(52,76,2686980),(52,83,2686976),(52,84,2686980),(52,96,1638404),(53,54,1114116),(53,55,1114112),(53,63,1114112),(53,76,2686976),(53,84,2686976),(53,85,2686980),(53,92,2686976),(53,93,2686980),(54,64,1114116),(54,65,1114112),(54,73,1114112),(54,86,2686976),(54,94,2686976),(54,95,2686980),(55,65,1114116),(55,66,1114112),(55,74,1114112),(55,95,2686976),(56,66,1114116),(56,75,1114112),(61,63,1114112),(61,71,1114116)]
private def c0_b2_9_2_c4 : List (ℕ × ℕ × ℕ) := [(61,76,2686976),(61,84,2686976),(61,85,2686980),(62,63,1114116),(62,64,1114112),(62,72,1114112),(62,85,2686976),(62,86,2686980),(62,93,2686976),(62,94,2686980),(63,73,1114116),(63,74,1114112),(63,82,1114112),(63,95,2686976),(63,96,2686980),(64,74,1114116),(64,75,1114112),(64,83,1114112),(64,96,2686976),(65,75,1114116),(65,76,1114112),(65,84,1114112),(66,76,1114116),(66,85,1114112),(71,72,1114116),(71,73,1114112),(71,86,2686976),(71,94,2686976),(71,95,2686980),(72,82,1114116),(72,83,1114112),(72,96,2686976),(73,83,1114116),(73,84,1114112),(73,92,1114112),(74,84,1114116),(74,85,1114112),(74,93,1114112),(75,85,1114116),(75,86,1114112),(75,94,1114112),(76,86,1114116),(76,95,1114112),(82,92,1114116),(82,93,1114112),(83,93,1114116),(83,94,1114112),(84,94,1114116),(84,95,1114112),(85,95,1114116),(85,96,1114112),(86,96,1114116)]
private def c0_b2_9_2_chunks : List (List (ℕ × ℕ × ℕ)) := [c0_b2_9_2_c0, c0_b2_9_2_c1, c0_b2_9_2_c2, c0_b2_9_2_c3, c0_b2_9_2_c4]
private def c0_b2_9_2 : List (ℕ × ℕ × ℕ) := c0_b2_9_2_chunks.flatten
private def c0_adj_9_2 : List ℕ := [0,0,4961431563716558110423259136,14874623293815896212393439232,29749251319228261924520091648,59498507362912641692693741568,118847107815800398351798665216,0,0,0,0,9903520332837899086604533764,19807050128724868414790696972,39618945412216560457906913304,79242728658310484624154820656,4980776747236900087189733472,0,0,0,0,0,19000155438379626924040,9728153371495945939720208,4980890084068592531040907296,14913313660838702124036546624,29710575128395336906770006020,0,0,0,0,0,19456149963543099624919040,9961624339268737809483046912,29826632044048399410372034564,59425985960078121937332633612,14525999301342281819228184,14874623284574496582889648128,0,0,0,0,19923097562668134015917096960,59498521585352304937014394888,118856807628037381085949069336,4980812155762255134380267568,29749246587631651618581143556,19807040665531647802908606476,0,0,0,0,118842300520498808351856001040,79257292436543626022641209392,14913384477907219857203540064,59498502638240315815986511884,39614100257287607176424065048,37852718947017024346128,0,0,0,0,58106367614097784246902880,29826622571575494174098612288,118847107815800398356102021144,79237890593848786875951618096,19456149963543125394731040,38761184201745432930426880,0,0,0,0,59498507307563384680124301312,79242671989894640605530685488,4980776747236904493826191456,9961548781332954352661323840,19923097562668160404204568576,39691452622587323320757125120,0,0,0,0,0,14855285203014427052922134592,29710575128399849302502981636,59421150259110010035917324296,118842300520507850744089542672,79228278216872874922448257056,0,0,0,0,0,4845148020449116174712844,14526003922035512386258968,29054364415668085103530032,58106367668149793048240224,116061628726367576515428416,0,0]
private lemma c0_ok1_9_2 :
    c0_b1_9_2.all (fun p => p.1 < (allChords (9 + 2)).length &&
      checkRecipe 9 2 [] [] [] [(allChords (9 + 2)).getD p.1 (0, 0)] p.2) = true := by decide

private lemma c0_ok2_9_2 :
    c0_b2_9_2.all (fun t => t.1 < (allChords (9 + 2)).length && t.2.1 < (allChords (9 + 2)).length &&
      checkRecipe 9 2 [] [] [] [(allChords (9 + 2)).getD t.1 (0, 0), (allChords (9 + 2)).getD t.2.1 (0, 0)] t.2.2) = true := by
  have hch : c0_b2_9_2_chunks.all (fun ch => ch.all fun t =>
      t.1 < (allChords (9 + 2)).length && t.2.1 < (allChords (9 + 2)).length &&
      checkRecipe 9 2 [] [] [] [(allChords (9 + 2)).getD t.1 (0, 0), (allChords (9 + 2)).getD t.2.1 (0, 0)] t.2.2) = true := by decide
  rw [List.all_eq_true]; intro t ht; rw [c0_b2_9_2, List.mem_flatten] at ht
  obtain ⟨ch, hchm, htch⟩ := ht
  exact (List.all_eq_true.mp ((List.all_eq_true.mp hch) ch hchm)) t htch

private lemma c0_okadj_9_2 :
    (List.range (allChords (9 + 2)).length).all (fun i =>
      (List.range (allChords (9 + 2)).length).all fun j =>
        if isAdjBit c0_adj_9_2 i j then
          c0_b2_9_2.any fun t => (t.1 == i && t.2.1 == j) || (t.1 == j && t.2.1 == i)
        else true) = true :=
  c0_okadj_of_rows (allChords (9 + 2)).length c0_adj_9_2 c0_b2_9_2_chunks (by decide)

/- ### Section 10: Single-Vertex Chord-Kill Certificates (`20` entries) -/

private def orbs_sv_6_1_2 : List OrbitCert := [
  ⟨9, 0, [1,2,3,6,7,13,15,19,20,21,24,25,27,31,33], [(8,1343873),(12,1343873),(14,2130305),(18,2130305),(26,1081729),(32,2392449)], [(0,7,5308801),(1,12,459137),(2,5,4391297),(4,9,6095233),(6,13,7143809)], PTree.cl [[1,4,9,12],[0,3,7],[6,13],[8,14],[2,5],[10,11]]⟩
]
private def uk_surv_sv_6_1_2 : List ℕ := [1,2,3,7,12,13,14,15,18,19,20,21,24,25,26,27,31,32,33]
private def uk_kill1_sv_6_1_2 : List (ℕ × ℕ) := [(6,1343617),(8,2130049)]
private def uk_pwits_sv_6_1_2 : List (ℕ × ℕ × ℕ) := [(0,3,4391041),(3,6,2031745),(3,8,2031745),(3,9,4784257),(3,17,1769601),(3,18,4259969)]
private def uk_tree_sv_6_1_2_l : UKTree := UKTree.cl [[11],[13],[2,14],[4,10]]
private lemma ok_uk_tree_sv_6_1_2_l : checkUKTree 6 7 6 [0,1] c0_adj_6_1 uk_surv_sv_6_1_2 uk_pwits_sv_6_1_2 [3] [2,4,10,11,13,14] uk_tree_sv_6_1_2_l = true := by decide
private def uk_tree_sv_6_1_2_r_l : UKTree := UKTree.br 9 (UKTree.kl [(4,[4,9,10,11,12,13,6,7,0,1,2,3])] (UKTree.br 0 (UKTree.br 7 (UKTree.br 12 (UKTree.kl [(14,[10,3,2,1,0,5,6,7,8,13,12,11])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz)) (UKTree.sz))) (UKTree.br 10 (UKTree.kl [(15,[10,5,4,3,2,1,8,7,0,13,12,11]),(16,[12,3,4,5,6,7,0,1,8,9,10,11])] (UKTree.sz)) (UKTree.br 18 (UKTree.br 0 (UKTree.kl [(4,[4,9,10,11,12,7,6,5,0,1,2,3])] (UKTree.sz)) (UKTree.br 4 (UKTree.kl [(7,[6,1,2,3,4,9,10,11,12,13,0,7]),(12,[8,13,0,1,2,3,4,9,10,11,12,7]),(14,[10,3,2,1,0,13,12,7,6,5,4,9]),(16,[12,3,2,1,0,7,6,5,4,9,10,11])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 0 (UKTree.br 2 (UKTree.br 4 (UKTree.kl [(7,[6,1,2,3,4,9,10,11,12,13,0,5]),(12,[8,13,12,11,10,9,4,3,2,1,0,7])] (UKTree.sz)) (UKTree.sz)) (UKTree.br 4 (UKTree.kl [(7,[6,1,2,3,4,9,10,11,12,13,0,5]),(12,[8,13,12,11,10,9,4,3,2,1,0,7]),(14,[10,3,4,9,8,7,6,5,0,13,12,11])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 2 (UKTree.br 4 (UKTree.kl [(7,[6,1,2,3,4,9,10,11,12,13,0,7]),(12,[8,13,12,11,10,9,4,3,2,1,0,7]),(16,[12,3,2,1,0,7,6,5,4,9,10,11])] (UKTree.sz)) (UKTree.br 5 (UKTree.kl [(7,[6,1,2,3,4,11,12,13,0,9,8,7]),(15,[10,5,6,7,8,9,0,1,2,3,4,11]),(16,[12,3,2,1,0,9,8,7,6,5,4,11])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 4 (UKTree.kl [(7,[6,1,2,3,4,9,10,11,12,13,0,7]),(12,[8,13,12,11,10,9,4,3,2,1,0,7]),(16,[12,3,2,1,0,7,6,5,4,9,10,11])] (UKTree.sz)) (UKTree.br 5 (UKTree.br 7 (UKTree.kl [(12,[8,13,0,7,6,1,2,3,4,11,10,9]),(14,[10,3,4,11,12,13,0,1,6,7,8,9]),(15,[10,5,4,3,2,1,6,7,0,13,12,11]),(16,[12,3,4,5,6,1,0,7,8,9,10,11])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz)))))))
private lemma ok_uk_tree_sv_6_1_2_r_l : checkUKTree 6 7 6 [0,1] c0_adj_6_1 uk_surv_sv_6_1_2 uk_pwits_sv_6_1_2 [1] [0,2,4,5,7,9,10,12,14,15,16,18] uk_tree_sv_6_1_2_r_l = true := by decide
private def uk_tree_sv_6_1_2_r_r : UKTree := UKTree.br 5 (UKTree.br 14 (UKTree.kl [(7,[6,1,0,13,12,11,4,3,10,9,8,7]),(12,[8,13,0,1,2,3,10,11,4,5,6,7])] (UKTree.sz)) (UKTree.br 4 (UKTree.br 6 (UKTree.br 2 (UKTree.kl [(15,[10,5,6,7,8,9,0,1,2,3,4,11]),(16,[12,3,2,1,0,9,8,7,6,5,4,11])] (UKTree.sz)) (UKTree.sz)) (UKTree.br 2 (UKTree.kl [(7,[6,1,2,3,4,11,12,13,0,9,8,7]),(15,[10,5,6,7,8,9,0,1,2,3,4,11]),(16,[12,3,2,1,0,9,8,7,6,5,4,11])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 7 (UKTree.kl [(2,[0,9,8,7,6,1,2,3,4,11,12,13]),(15,[10,5,4,11,12,13,0,1,6,7,8,9]),(16,[12,3,4,11,10,9,8,7,6,1,0,13])] (UKTree.sz)) (UKTree.br 12 (UKTree.kl [(15,[10,5,6,7,8,13,0,1,2,3,4,11]),(16,[12,3,2,1,0,13,8,7,6,5,4,11])] (UKTree.sz)) (UKTree.br 2 (UKTree.kl [(15,[10,5,6,7,8,9,0,1,2,3,4,11]),(16,[12,3,2,1,0,9,8,7,6,5,4,11]),(17,[12,5,6,7,8,9,0,1,2,3,4,11])] (UKTree.sz)) (UKTree.br 6 (UKTree.br 8 (UKTree.br 10 (UKTree.kl [(15,[10,5,6,7,8,1,2,3,4,13,12,11]),(16,[12,3,2,1,8,9,10,11,6,5,4,13]),(17,[12,5,6,11,10,9,8,1,2,3,4,13])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz)) (UKTree.sz))))))) (UKTree.br 10 (UKTree.br 7 (UKTree.cl [[2],[15],[8,12],[13,16]]) (UKTree.br 12 (UKTree.cl [[2],[6],[16],[11,15]]) (UKTree.br 11 (UKTree.br 13 (UKTree.kl [(6,[4,13,12,11,10,1,2,3,8,7,6,5]),(8,[6,11,12,13,0,1,10,9,8,3,4,5])] (UKTree.sz)) (UKTree.br 2 (UKTree.kl [(6,[4,13,12,11,10,9,0,1,8,7,6,5]),(8,[6,11,12,13,0,9,8,1,2,3,4,5]),(16,[12,3,4,5,6,7,8,1,0,9,10,11]),(17,[12,5,6,7,8,3,2,1,0,9,10,11])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 13 (UKTree.br 2 (UKTree.kl [(6,[4,13,12,11,10,1,0,9,8,7,6,5]),(8,[6,11,12,13,0,9,8,1,2,3,4,5]),(15,[10,5,4,3,2,1,8,9,0,13,12,11])] (UKTree.sz)) (UKTree.sz)) (UKTree.br 2 (UKTree.kl [(6,[4,13,12,11,10,9,0,1,8,7,6,5]),(8,[6,11,12,13,0,9,8,1,2,3,4,5]),(15,[10,5,4,3,2,1,8,9,0,13,12,11]),(16,[12,3,4,5,6,7,8,1,0,9,10,11])] (UKTree.sz)) (UKTree.sz)))))) (UKTree.br 14 (UKTree.br 15 (UKTree.cl [[4],[7],[0,16],[12,13]]) (UKTree.br 16 (UKTree.cl [[4],[12],[18],[7,11]]) (UKTree.br 7 (UKTree.kl [(4,[4,9,8,7,6,1,0,13,12,11,10,3]),(18,[12,7,8,9,10,3,4,5,6,1,0,13])] (UKTree.sz)) (UKTree.br 12 (UKTree.kl [(0,[0,5,6,7,8,13,12,11,10,3,2,1]),(4,[4,9,10,3,2,1,0,13,8,7,6,5])] (UKTree.sz)) (UKTree.br 0 (UKTree.kl [(4,[4,9,8,7,6,5,0,13,12,11,10,3])] (UKTree.sz)) (UKTree.sz)))))) (UKTree.br 7 (UKTree.cl [[0,16],[4,8],[12,13],[2,9],[15,18]]) (UKTree.br 9 (UKTree.br 12 (UKTree.br 0 (UKTree.kl [(4,[4,9,10,11,12,13,6,5,0,1,2,3]),(11,[8,3,2,1,0,5,6,13,12,11,10,9])] (UKTree.sz)) (UKTree.sz)) (UKTree.br 4 (UKTree.kl [(0,[0,5,6,13,12,11,10,9,4,3,2,1]),(13,[10,1,2,3,4,9,8,7,6,13,12,11]),(18,[12,7,6,13,0,1,2,3,4,9,10,11])] (UKTree.sz)) (UKTree.br 0 (UKTree.kl [(11,[8,3,2,1,0,5,6,13,12,11,10,9]),(13,[10,1,2,3,4,5,0,13,6,7,8,9])] (UKTree.sz)) (UKTree.br 6 (UKTree.br 8 (UKTree.kl [(11,[8,3,2,1,0,13,4,5,6,11,10,9]),(13,[10,1,2,3,4,13,12,11,6,7,8,9])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz))))) (UKTree.br 12 (UKTree.cl [[4],[6],[0,16],[2,18],[11,15]]) (UKTree.br 4 (UKTree.cl [[6],[0,16],[13],[2,18],[11,15]]) (UKTree.br 15 (UKTree.br 16 (UKTree.sz) (UKTree.br 0 (UKTree.br 2 (UKTree.kl [(8,[6,11,10,5,4,3,2,1,0,9,8,7])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz))) (UKTree.br 16 (UKTree.cl [[6],[8],[11],[17],[2,18]]) (UKTree.br 2 (UKTree.br 0 (UKTree.br 6 (UKTree.kl [(8,[6,11,12,13,4,3,2,1,0,9,8,7]),(11,[8,3,2,1,0,5,4,13,12,11,10,9]),(13,[10,1,0,9,8,7,6,5,4,13,12,11]),(17,[12,5,6,7,8,9,0,1,2,3,4,13])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz)) (UKTree.br 0 (UKTree.br 6 (UKTree.kl [(11,[8,3,2,1,0,5,4,13,12,11,10,9]),(13,[10,1,2,3,4,13,0,5,6,7,8,9])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz)))))))))))
private lemma ok_uk_tree_sv_6_1_2_r_r : checkUKTree 6 7 6 [0,1] c0_adj_6_1 uk_surv_sv_6_1_2 uk_pwits_sv_6_1_2 [] [0,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] uk_tree_sv_6_1_2_r_r = true := by decide
private def uk_tree_sv_6_1_2_r : UKTree := UKTree.br 1 uk_tree_sv_6_1_2_r_l uk_tree_sv_6_1_2_r_r
private lemma ok_uk_tree_sv_6_1_2_r : checkUKTree 6 7 6 [0,1] c0_adj_6_1 uk_surv_sv_6_1_2 uk_pwits_sv_6_1_2 [] [0,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] uk_tree_sv_6_1_2_r = true := by
  unfold uk_tree_sv_6_1_2_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] : List ℕ).filter fun u => u != 1 && !(isOrbPairBad c0_adj_6_1 uk_surv_sv_6_1_2 uk_pwits_sv_6_1_2 1 u)) = [0,2,4,5,7,9,10,12,14,15,16,18] := by decide
  have h2 : (([0,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] : List ℕ).filter fun u => u != 1) = [0,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_6_1_2_r_l, ok_uk_tree_sv_6_1_2_r_r⟩
private def uk_tree_sv_6_1_2 : UKTree := UKTree.br 3 uk_tree_sv_6_1_2_l uk_tree_sv_6_1_2_r
private lemma ok_uk_tree_sv_6_1_2 : checkUKTree 6 7 6 [0,1] c0_adj_6_1 uk_surv_sv_6_1_2 uk_pwits_sv_6_1_2 [] [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] uk_tree_sv_6_1_2 = true := by
  unfold uk_tree_sv_6_1_2 checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] : List ℕ).filter fun u => u != 3 && !(isOrbPairBad c0_adj_6_1 uk_surv_sv_6_1_2 uk_pwits_sv_6_1_2 3 u)) = [2,4,10,11,13,14] := by decide
  have h2 : (([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] : List ℕ).filter fun u => u != 3) = [0,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_6_1_2_l, ok_uk_tree_sv_6_1_2_r⟩
private def uk_sv_6_1_2 : UKOrbitCert := ⟨3, uk_surv_sv_6_1_2, uk_kill1_sv_6_1_2, uk_pwits_sv_6_1_2, uk_tree_sv_6_1_2⟩
private lemma ok_cov_sv_6_1_2 :
    (filterRange2D (1 <<< (6 + 1 - 6)) 64 fun mk =>
      isDfreeMask (6 + 1) 1 mk && (popcntL (6 + 1) mk == 2) && isCanonRotMask (6 + 1) mk).all
        (fun sm => sm == uk_sv_6_1_2.sMask || orbs_sv_6_1_2.any fun o => o.sMask == sm && o.tMask == 0) = true := by decide

private lemma ok_orbs_sv_6_1_2 :
    orbs_sv_6_1_2.all (fun o => checkOrbitCert 6 1 20 [] c0_b1_6_1 c0_adj_6_1 o) = true := by decide

private lemma ok_uk_sv_6_1_2 :
    checkUKOrbitCert 6 20 c0_b1_6_1 c0_adj_6_1 uk_sv_6_1_2 = true := by
  unfold checkUKOrbitCert uk_sv_6_1_2
  dsimp only
  simp only [Bool.and_eq_true]
  have hpre : ((List.range (allChords (6 + 1)).length).all (fun idx =>
      uk_surv_sv_6_1_2.contains idx || c0_b1_6_1.any (fun p => p.1 == idx) || uk_kill1_sv_6_1_2.any (fun p => p.1 == idx)) &&
      uk_surv_sv_6_1_2.all (fun idx => idx < (allChords (6 + 1)).length) &&
      uk_kill1_sv_6_1_2.all (fun p => p.1 < (allChords (6 + 1)).length && checkRecipe 6 1 (maskToList (6 + 1) 3) [] [] [(allChords (6 + 1)).getD p.1 (0, 0)] p.2) &&
      uk_pwits_sv_6_1_2.all (fun t =>
        t.1 < uk_surv_sv_6_1_2.length && t.2.1 < uk_surv_sv_6_1_2.length &&
        checkRecipe 6 1 (maskToList (6 + 1) 3) [] [] [(allChords (6 + 1)).getD (uk_surv_sv_6_1_2.getD t.1 0) (0, 0), (allChords (6 + 1)).getD (uk_surv_sv_6_1_2.getD t.2.1 0) (0, 0)] t.2.2)) = true := by decide
  simp only [Bool.and_eq_true] at hpre
  have hS_eq : maskToList (6 + 1) 3 = [0,1] := by decide
  have hR_eq : List.range uk_surv_sv_6_1_2.length = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] := by decide
  refine ⟨hpre, ?_⟩
  rw [hS_eq, hR_eq]
  exact ok_uk_tree_sv_6_1_2

private def orbs_sv_6_1_3 : List OrbitCert := [
  ⟨19, 0, [3,7,12,20,21,25,26], [(1,2392577),(2,2392585),(6,1343617),(8,2130049),(13,1344001),(14,1344009),(15,2130441),(18,1344009),(19,2130433),(24,2130441),(27,1081857),(31,1081857),(32,1081865),(33,2392577)], [], PTree.cl [[1],[4],[5],[0,6],[2,3]]⟩
]
private lemma ok_sv_6_1_3 : checkEntryOrbs 6 1 19 3 0 [] c0_b1_6_1 c0_adj_6_1 orbs_sv_6_1_3 = true := by decide

private def orbs_sv_6_2_2 : List OrbitCert := [
  ⟨3, 0, [2,3,15,16,22,23,24,29,30,31,37,38,44,45], [(8,1343617),(9,2130049)], [], PTree.br 8 (PTree.cl [[1,4,9],[6,12]]) (PTree.br 9 (PTree.cl [[2,5],[10,13]]) (PTree.br 1 (PTree.cl [[6],[0,3],[7,11]]) (PTree.br 6 (PTree.cl [[0,3],[7,11]]) (PTree.br 0 (PTree.cl [[7],[2,5],[10,13]]) (PTree.br 2 (PTree.cl [[10],[3,7],[11]]) (PTree.cl [[4,7],[10,12],[3,5],[11,13]]))))))⟩,
  ⟨17, 0, [2,3,8,9,24,29,30,31], [(15,1344005),(16,1344001),(22,2130433),(23,2130437),(37,1081861),(38,1081857),(44,2392577),(45,2392581)], [(1,5,197121),(3,7,2163201)], PTree.cl [[1,3,5,7],[0,2],[4],[6]]⟩
]
private lemma ok_sv_6_2_2 : checkEntryOrbs 6 2 20 2 0 [] c0_b1_6_2 c0_adj_6_2 orbs_sv_6_2_2 = true := by decide

private def orbs_sv_7_1_2 : List OrbitCert := [
  ⟨9, 0, [1,2,3,4,7,8,10,15,16,18,21,23,24,25,28,29,30,32,35,36,37,38,39,43,45,46], [(9,1343873),(14,1343873),(17,2130305),(22,2130305),(31,1081729),(44,2392449)], [(0,5,196993),(0,6,7405953),(0,7,196993),(0,9,7274881),(0,10,2949505),(0,11,5308801),(1,10,196993),(1,17,459137),(2,6,1638785),(2,7,4391297),(2,21,4653441),(2,23,1114497),(3,8,4391297),(3,11,4391297),(4,10,3604865),(4,13,3342721),(4,17,3342721),(5,13,6095233),(5,14,2032001),(5,21,7537025),(5,23,65921),(6,7,5570945),(6,9,6750593),(6,12,983425),(6,13,2163073),(6,17,6095233),(6,18,2032001),(6,20,6095233),(6,23,7537025),(7,14,2032001),(7,17,6095233),(7,18,4784513),(7,20,5439873),(7,21,7537025),(8,10,5570945),(8,13,983425),(8,15,2032001),(8,20,8192385),(8,21,6095233),(8,23,5439873),(8,25,1769857),(9,23,7143809),(10,13,8192385),(10,15,4784513),(10,17,8192385),(10,21,5439873),(10,23,5439873),(10,25,4260225),(11,13,983425),(11,17,983425),(11,20,8192385),(12,23,328065),(15,17,5177729),(17,20,5964161),(17,25,4522369),(18,21,5177729),(18,23,1376641),(20,25,1245569),(21,23,5964161)], PTree.br 6 (PTree.br 10 (PTree.sz) (PTree.cl [[1,5],[4,11],[14,21],[8,19],[24],[15,22],[25]])) (PTree.br 8 (PTree.cl [[12],[4,17],[5,9],[1,16],[7,22],[2,14],[18]]) (PTree.br 5 (PTree.cl [[16,25],[22],[3,11],[4,10],[12,24],[2,19],[18]]) (PTree.br 10 (PTree.cl [[9],[11,12],[3,20],[7,16],[22],[2,19],[18]]) (PTree.br 7 (PTree.cl [[1],[4,11],[9,23],[19],[12,24],[3,15],[25]]) (PTree.br 11 (PTree.cl [[9],[1,16],[14,18],[19],[24],[15,22],[25]]) (PTree.br 17 (PTree.cl [[3],[16],[0,9,23],[12,24],[2,19],[14,18,21]]) (PTree.br 23 (PTree.cl [[14],[24],[4,13],[1,16],[15,22],[3,20,25]]) (PTree.br 2 (PTree.cl [[18],[0,12],[4,13],[9],[1,16],[15,22],[3,20,25]]) (PTree.cl [[18,19],[14,21],[12,24],[0,4],[9,13],[1,16],[15,22],[3,20,25]])))))))))⟩,
  ⟨17, 0, [2,3,4,7,8,9,14,16,17,18,21,22,24,25,29,30,31,35,36,38,39,43,44,46], [(1,2392577),(10,1344001),(15,1344001),(23,2130433),(28,2130433),(32,1081857),(37,1081857),(45,2392577)], [(0,16,459265),(0,19,459265),(0,21,7930369),(1,10,197121),(2,11,4391425),(3,19,3342849),(4,20,3342849),(5,8,590337),(5,11,7799297),(5,14,7799297),(7,17,2032129),(8,12,6750721),(10,22,3080705),(13,20,3867137),(13,22,7143937),(15,21,328193),(16,22,328193)], PTree.br 0 (PTree.cl [[9],[3,6],[5,12],[2,14],[20,23],[1,10],[7,17,18]]) (PTree.br 5 (PTree.cl [[18],[2,23],[15],[3,6],[4,9],[13,20],[10,16,22]]) (PTree.cl [[1,10,16],[4,14,20],[3,6,19],[8,12],[9,13,22],[7,17,18],[15,21],[2,11,23]]))⟩
]
private def uk_surv_sv_7_1_2 : List ℕ := [1,2,3,4,8,9,14,15,16,17,18,21,22,23,24,25,28,29,30,31,32,35,36,37,38,39,43,44,45,46]
private def uk_kill1_sv_7_1_2 : List (ℕ × ℕ) := [(7,1343617),(10,2130049)]
private def uk_pwits_sv_7_1_2 : List (ℕ × ℕ × ℕ) := [(0,4,4391041),(1,5,4391041),(4,8,2031745),(4,11,2031745),(4,13,4784257),(4,16,4784257),(4,24,1769601),(4,28,4259969),(5,9,2031745),(5,12,2031745),(5,17,4784257),(5,25,1769601),(5,27,1769601),(5,29,4259969)]
private def uk_tree_sv_7_1_2_l : UKTree := UKTree.br 5 (UKTree.sz) (UKTree.br 29 (UKTree.br 22 (UKTree.cl [[9],[15],[27],[6,14],[19]]) (UKTree.br 14 (UKTree.kl [(9,[4,15,14,13,12,11,10,9,2,1,8,7,6,5]),(26,[14,3,4,5,6,7,8,1,2,9,10,11,12,13]),(27,[14,5,6,7,8,1,16,3,2,9,10,11,12,13])] (UKTree.sz)) (UKTree.br 2 (UKTree.br 6 (UKTree.br 9 (UKTree.kl [(15,[8,3,2,9,10,11,12,13,14,15,4,5,6,7]),(27,[14,5,4,15,0,1,16,3,2,9,10,11,12,13])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz)) (UKTree.br 6 (UKTree.br 9 (UKTree.kl [(15,[8,3,2,9,10,11,12,13,14,15,4,5,6,7]),(19,[10,3,2,9,8,7,6,5,4,15,14,13,12,11]),(27,[14,5,4,15,0,1,16,3,2,9,10,11,12,13])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz))))) (UKTree.br 22 (UKTree.kl [(9,[4,15,14,13,12,1,16,3,2,9,8,7,6,5]),(12,[6,13,14,15,0,1,12,11,10,9,2,3,4,5])] (UKTree.br 14 (UKTree.sz) (UKTree.br 3 (UKTree.kl [(25,[12,7,6,5,4,3,2,9,10,11,0,15,14,13]),(27,[14,5,6,7,8,9,2,3,16,1,0,11,12,13])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 14 (UKTree.kl [(9,[4,15,14,13,12,11,10,9,2,1,8,7,6,5]),(25,[12,7,6,5,4,3,2,9,8,1,0,15,14,13]),(26,[14,3,4,5,6,7,8,1,2,9,10,11,12,13]),(27,[14,5,6,7,8,1,16,3,2,9,10,11,12,13])] (UKTree.sz)) (UKTree.br 2 (UKTree.kl [(25,[12,7,6,5,4,3,16,1,2,9,0,15,14,13])] (UKTree.br 3 (UKTree.kl [(9,[4,15,14,13,12,11,0,1,2,9,8,7,6,5]),(12,[6,13,14,15,0,11,10,9,2,1,16,3,4,5]),(26,[14,3,4,5,6,7,8,9,2,1,0,11,12,13]),(27,[14,5,6,7,8,9,2,3,16,1,0,11,12,13])] (UKTree.sz)) (UKTree.br 6 (UKTree.br 9 (UKTree.kl [(12,[6,13,12,11,10,9,2,3,16,1,0,15,4,5]),(15,[8,3,2,9,10,11,12,13,14,15,4,5,6,7]),(18,[10,1,0,9,8,7,6,5,4,15,14,13,12,11]),(27,[14,5,4,15,0,1,16,3,2,9,10,11,12,13])] (UKTree.sz)) (UKTree.br 12 (UKTree.kl [(21,[10,15,0,1,2,3,4,9,8,7,6,13,12,11]),(26,[14,3,4,5,6,13,12,11,10,9,2,1,0,15]),(27,[14,5,6,13,12,11,10,9,2,3,16,1,0,15])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 9 (UKTree.kl [(12,[6,13,12,11,10,9,2,3,16,1,0,15,4,5]),(15,[8,3,2,9,10,11,12,13,14,15,4,5,6,7]),(18,[10,1,0,9,8,7,6,5,4,15,14,13,12,11]),(27,[14,5,4,15,0,1,16,3,2,9,10,11,12,13])] (UKTree.sz)) (UKTree.sz))))) (UKTree.br 3 (UKTree.kl [(9,[4,15,14,13,12,11,0,1,2,9,8,7,6,5]),(12,[6,13,14,15,0,11,10,9,2,1,16,3,4,5]),(25,[12,7,6,5,4,3,2,9,10,11,0,15,14,13]),(26,[14,3,4,5,6,7,8,9,2,1,0,11,12,13]),(27,[14,5,6,7,8,9,2,3,16,1,0,11,12,13])] (UKTree.sz)) (UKTree.br 6 (UKTree.kl [(25,[12,7,6,5,4,9,2,3,16,1,0,15,14,13])] (UKTree.br 9 (UKTree.kl [(12,[6,13,12,11,10,9,2,3,16,1,0,15,4,5]),(15,[8,3,2,9,10,11,12,13,14,15,4,5,6,7]),(18,[10,1,2,9,8,7,6,5,4,15,14,13,12,11]),(19,[10,3,2,9,8,7,6,5,4,15,14,13,12,11]),(27,[14,5,4,15,0,1,16,3,2,9,10,11,12,13])] (UKTree.sz)) (UKTree.br 12 (UKTree.kl [(21,[10,15,0,1,2,3,4,9,8,7,6,13,12,11]),(26,[14,3,4,5,6,13,12,11,10,9,2,1,0,15]),(27,[14,5,6,13,12,11,10,9,2,3,16,1,0,15])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 9 (UKTree.kl [(12,[6,13,12,11,10,9,2,3,16,1,0,15,4,5]),(15,[8,3,2,9,10,11,12,13,14,15,4,5,6,7]),(18,[10,1,2,9,8,7,6,5,4,15,14,13,12,11]),(19,[10,3,2,9,8,7,6,5,4,15,14,13,12,11]),(25,[12,7,6,5,4,15,0,1,16,3,2,9,10,11]),(27,[14,5,4,15,0,1,16,3,2,9,10,11,12,13])] (UKTree.sz)) (UKTree.br 12 (UKTree.kl [(21,[10,15,0,1,16,3,2,9,8,7,6,13,12,11]),(25,[12,7,6,13,14,15,0,1,16,3,2,9,10,11]),(26,[14,3,4,5,6,13,12,11,10,9,2,1,0,15]),(27,[14,5,6,13,12,11,10,9,2,3,16,1,0,15])] (UKTree.sz)) (UKTree.sz)))))))))
private lemma ok_uk_tree_sv_7_1_2_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [4] [2,3,5,6,9,12,14,15,18,19,21,22,25,26,27,29] uk_tree_sv_7_1_2_l = true := by decide
private def uk_tree_sv_7_1_2_r_l : UKTree := UKTree.br 11 (UKTree.br 15 (UKTree.cl [[0],[13],[22],[3,23],[18]]) (UKTree.br 18 (UKTree.kl [(0,[0,5,6,7,8,9,10,1,2,11,12,13,14,15]),(13,[6,15,14,13,12,11,2,3,16,1,10,9,8,7])] (UKTree.sz)) (UKTree.br 3 (UKTree.br 0 (UKTree.kl [(13,[6,15,0,5,4,3,16,1,2,11,10,9,8,7]),(22,[12,1,2,11,10,9,8,7,6,5,0,15,14,13])] (UKTree.sz)) (UKTree.sz)) (UKTree.br 0 (UKTree.kl [(13,[6,15,0,5,4,3,16,1,2,11,10,9,8,7]),(22,[12,1,2,11,10,9,8,7,6,5,0,15,14,13]),(23,[12,3,2,11,10,9,8,7,6,5,0,15,14,13])] (UKTree.sz)) (UKTree.sz))))) (UKTree.br 15 (UKTree.kl [(0,[0,5,6,7,8,3,16,1,2,11,12,13,14,15]),(28,[14,7,6,5,4,3,8,9,10,11,2,1,0,15])] (UKTree.br 23 (UKTree.sz) (UKTree.br 3 (UKTree.kl [(16,[8,13,14,15,0,11,2,1,16,3,4,5,6,7])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 18 (UKTree.kl [(0,[0,5,6,7,8,9,10,1,2,11,12,13,14,15]),(13,[6,15,14,13,12,11,2,3,16,1,10,9,8,7]),(16,[8,13,14,15,0,1,10,11,2,3,4,5,6,7])] (UKTree.br 3 (UKTree.br 6 (UKTree.kl [(10,[6,1,0,15,14,13,12,11,2,3,4,9,8,7]),(28,[14,7,6,5,4,9,10,1,16,3,2,11,0,15])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz))) (UKTree.br 3 (UKTree.kl [(16,[8,13,14,15,0,11,2,1,16,3,4,5,6,7])] (UKTree.br 0 (UKTree.kl [(6,[4,9,8,7,6,5,0,15,14,13,12,11,2,3]),(13,[6,15,0,5,4,3,16,1,2,11,10,9,8,7]),(19,[10,3,2,11,12,13,14,15,0,5,6,7,8,9]),(22,[12,1,2,11,10,9,8,7,6,5,0,15,14,13]),(28,[14,7,8,9,10,11,2,1,16,3,4,5,0,15])] (UKTree.sz)) (UKTree.br 6 (UKTree.kl [(10,[6,1,0,15,14,13,12,11,2,3,4,9,8,7]),(13,[6,15,14,13,12,11,0,1,2,3,4,9,8,7]),(28,[14,7,6,5,4,9,10,11,2,3,16,1,0,15])] (UKTree.sz)) (UKTree.br 7 (UKTree.br 10 (UKTree.kl [(19,[10,3,2,11,12,13,14,15,0,1,6,7,8,9]),(20,[10,5,4,11,12,13,14,15,0,1,6,7,8,9]),(28,[14,7,8,9,10,11,2,3,4,5,6,1,0,15])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz))))) (UKTree.br 0 (UKTree.kl [(6,[4,9,8,7,6,5,0,15,14,13,12,11,2,3]),(13,[6,15,0,5,4,3,16,1,2,11,10,9,8,7]),(16,[8,13,14,15,0,5,4,3,16,1,2,11,10,9]),(19,[10,3,2,11,12,13,14,15,0,5,6,7,8,9]),(22,[12,1,2,11,10,9,8,7,6,5,0,15,14,13]),(23,[12,3,2,11,10,9,8,7,6,5,0,15,14,13]),(28,[14,7,8,9,10,11,2,1,16,3,4,5,0,15])] (UKTree.sz)) (UKTree.br 6 (UKTree.kl [(10,[6,1,0,15,14,13,12,11,2,3,4,9,8,7]),(13,[6,15,14,13,12,11,2,1,16,3,4,9,8,7]),(16,[8,13,14,15,0,1,2,11,10,9,4,5,6,7]),(28,[14,7,6,5,4,9,10,11,2,3,16,1,0,15])] (UKTree.sz)) (UKTree.br 7 (UKTree.kl [(16,[8,13,14,15,0,1,16,3,2,11,4,5,6,7])] (UKTree.br 10 (UKTree.kl [(19,[10,3,2,11,12,13,14,15,0,1,6,7,8,9]),(20,[10,5,4,11,12,13,14,15,0,1,6,7,8,9]),(23,[12,3,2,11,10,9,8,7,6,1,0,15,14,13]),(28,[14,7,8,9,10,11,2,3,4,5,6,1,0,15])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 10 (UKTree.kl [(16,[8,13,14,15,0,1,6,5,4,3,2,11,10,9]),(19,[10,3,2,11,12,13,14,15,0,1,6,7,8,9]),(23,[12,3,2,11,10,9,8,7,6,1,0,15,14,13]),(28,[14,7,8,9,10,11,2,3,4,5,6,1,0,15])] (UKTree.sz)) (UKTree.sz))))))))
private lemma ok_uk_tree_sv_7_1_2_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [5] [0,3,6,7,10,11,13,15,16,18,19,20,22,23,28] uk_tree_sv_7_1_2_r_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_l_l : UKTree := UKTree.kl [(3,[0,11,10,9,8,7,14,13,6,5,4,3,2,1]),(6,[4,9,10,11,12,13,6,7,14,15,0,1,2,3]),(15,[8,3,2,1,0,15,14,7,6,13,12,11,10,9]),(22,[12,1,2,3,4,5,6,13,14,7,8,9,10,11])] (UKTree.br 10 (UKTree.br 26 (UKTree.sz) (UKTree.br 0 (UKTree.kl [(18,[10,1,2,3,4,5,0,15,14,7,6,13,12,11])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 26 (UKTree.br 9 (UKTree.kl [(19,[10,3,2,1,0,15,4,5,6,7,14,13,12,11])] (UKTree.sz)) (UKTree.sz)) (UKTree.br 0 (UKTree.kl [(18,[10,1,2,3,4,5,0,15,14,7,6,13,12,11])] (UKTree.br 9 (UKTree.kl [(19,[10,3,2,1,0,5,4,15,14,7,6,13,12,11])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 9 (UKTree.kl [(19,[10,3,2,1,0,15,4,5,6,7,14,13,12,11])] (UKTree.sz)) (UKTree.sz)))))
private lemma ok_uk_tree_sv_7_1_2_r_r_l_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [28,12] [0,3,6,9,10,13,15,16,18,19,22,25,26,27] uk_tree_sv_7_1_2_r_r_l_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_l_r_l : UKTree := UKTree.br 10 (UKTree.br 11 (UKTree.br 21 (UKTree.kl [(25,[12,7,8,9,10,15,0,1,2,3,4,5,6,11])] (UKTree.sz)) (UKTree.br 0 (UKTree.kl [(18,[10,1,2,3,4,5,0,15,14,13,6,7,8,9]),(22,[12,1,2,3,4,5,0,15,6,7,8,9,10,11])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 21 (UKTree.kl [(6,[4,9,8,7,6,13,12,11,10,15,0,1,2,3]),(25,[12,7,8,9,10,15,0,1,2,3,4,5,6,13])] (UKTree.sz)) (UKTree.br 0 (UKTree.kl [(6,[4,9,10,11,12,13,14,15,0,5,6,1,2,3]),(18,[10,1,2,3,4,5,0,15,14,13,6,7,8,9]),(22,[12,1,2,3,4,5,0,15,6,7,8,9,10,11])] (UKTree.sz)) (UKTree.br 3 (UKTree.kl [(6,[4,9,8,7,6,15,14,13,12,11,0,1,2,3]),(16,[8,13,14,15,6,5,4,3,2,1,0,11,10,9]),(19,[10,3,2,1,0,11,12,13,14,15,6,7,8,9]),(25,[12,7,8,9,10,11,0,1,2,3,4,5,6,13])] (UKTree.sz)) (UKTree.br 6 (UKTree.kl [(16,[8,13,12,11,10,9,4,3,2,1,0,15,6,7]),(18,[10,1,2,3,4,9,8,7,6,15,14,13,12,11]),(19,[10,3,4,9,8,7,6,1,0,15,14,13,12,11]),(25,[12,7,6,13,14,15,0,1,2,3,4,9,10,11])] (UKTree.sz)) (UKTree.sz)))))) (UKTree.br 11 (UKTree.br 21 (UKTree.kl [(25,[12,7,8,9,10,15,0,1,2,3,4,5,6,11]),(27,[14,5,4,3,2,1,0,15,10,9,8,7,6,13])] (UKTree.br 0 (UKTree.kl [(15,[8,3,2,1,0,5,6,11,12,13,14,15,10,9]),(18,[10,1,2,3,4,5,0,15,14,13,6,7,8,9])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 0 (UKTree.kl [(15,[8,3,2,1,0,5,6,15,14,13,12,11,10,9]),(18,[10,1,2,3,4,5,0,15,14,13,6,7,8,9]),(22,[12,1,2,3,4,5,0,15,6,7,8,9,10,11])] (UKTree.sz)) (UKTree.br 3 (UKTree.kl [(9,[4,15,14,13,6,7,8,9,10,11,0,1,2,3]),(25,[12,7,8,9,10,11,0,1,2,3,4,5,6,13]),(27,[14,5,4,3,2,1,0,11,10,9,8,7,6,13])] (UKTree.sz)) (UKTree.br 9 (UKTree.kl [(15,[8,3,2,1,0,15,4,5,6,13,12,11,10,9]),(18,[10,1,2,3,4,15,14,13,12,11,6,7,8,9]),(22,[12,1,2,3,4,15,14,13,6,7,8,9,10,11])] (UKTree.sz)) (UKTree.sz))))) (UKTree.br 21 (UKTree.kl [(6,[4,9,8,7,6,13,12,11,10,15,0,1,2,3]),(25,[12,7,8,9,10,15,0,1,2,3,4,5,6,13]),(27,[14,5,4,3,2,1,0,15,10,9,8,7,6,13])] (UKTree.br 0 (UKTree.kl [(15,[8,3,2,1,0,5,6,15,14,13,12,11,10,9]),(18,[10,1,2,3,4,5,0,15,14,13,6,7,8,9])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 0 (UKTree.kl [(6,[4,9,10,11,12,13,14,15,6,5,0,1,2,3]),(15,[8,3,2,1,0,5,6,15,14,13,12,11,10,9]),(18,[10,1,2,3,4,5,0,15,14,13,6,7,8,9]),(22,[12,1,2,3,4,5,0,15,6,7,8,9,10,11])] (UKTree.br 3 (UKTree.kl [(9,[4,15,14,13,6,7,8,9,10,11,0,1,2,3]),(16,[8,13,14,15,6,5,4,3,2,1,0,11,10,9]),(19,[10,3,2,1,0,11,12,13,14,15,6,7,8,9]),(25,[12,7,8,9,10,11,0,1,2,3,4,5,6,13]),(27,[14,5,4,3,2,1,0,11,10,9,8,7,6,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 3 (UKTree.kl [(6,[4,9,8,7,6,15,14,13,12,11,0,1,2,3]),(9,[4,15,14,13,6,7,8,9,10,11,0,1,2,3]),(16,[8,13,14,15,6,5,4,3,2,1,0,11,10,9]),(19,[10,3,2,1,0,11,12,13,14,15,6,7,8,9]),(25,[12,7,8,9,10,11,0,1,2,3,4,5,6,13]),(27,[14,5,4,3,2,1,0,11,10,9,8,7,6,13])] (UKTree.sz)) (UKTree.br 6 (UKTree.kl [(16,[8,13,12,11,10,9,4,3,2,1,0,15,6,7]),(18,[10,1,2,3,4,9,8,7,6,15,14,13,12,11]),(25,[12,7,6,13,14,15,0,1,2,3,4,9,10,11]),(27,[14,5,6,13,12,11,10,9,4,3,2,1,0,15])] (UKTree.sz)) (UKTree.br 9 (UKTree.kl [(15,[8,3,2,1,0,15,4,5,6,13,12,11,10,9]),(22,[12,1,2,3,4,15,14,13,6,7,8,9,10,11])] (UKTree.sz)) (UKTree.br 15 (UKTree.kl [(22,[12,1,0,15,14,13,6,5,4,3,8,9,10,11]),(25,[12,7,6,13,14,15,0,1,2,3,8,9,10,11]),(27,[14,5,6,13,12,11,10,9,8,3,2,1,0,15])] (UKTree.sz)) (UKTree.sz))))))))
private lemma ok_uk_tree_sv_7_1_2_r_r_l_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [13,12] [0,3,6,9,10,11,15,16,18,19,21,22,25,27] uk_tree_sv_7_1_2_r_r_l_r_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_l_r_r_l : UKTree := UKTree.br 10 (UKTree.kl [(6,[4,9,8,7,6,1,0,15,14,13,12,11,10,3]),(25,[12,7,8,9,10,3,4,5,6,1,0,15,14,13])] (UKTree.cl [[3],[18],[0,26],[16,21],[22]])) (UKTree.br 21 (UKTree.kl [(6,[4,9,8,7,6,13,12,11,10,15,0,1,2,3]),(25,[12,7,8,9,10,15,0,1,2,3,4,5,6,13]),(27,[14,5,4,3,2,1,0,15,10,9,8,7,6,13])] (UKTree.cl [[3],[9],[15],[18],[0,26]])) (UKTree.br 26 (UKTree.br 3 (UKTree.kl [(9,[4,15,0,11,12,13,14,3,10,9,8,7,6,5]),(18,[10,1,0,11,12,13,14,3,4,5,6,7,8,9]),(25,[12,7,8,9,10,3,4,5,6,13,14,15,0,11]),(27,[14,5,4,3,2,1,0,11,10,9,8,7,6,13])] (UKTree.sz)) (UKTree.br 6 (UKTree.kl [(9,[4,15,0,1,2,3,10,11,12,13,6,7,8,9]),(16,[8,13,14,15,0,1,2,3,10,9,4,5,6,7]),(18,[10,1,0,15,14,3,4,9,8,7,6,13,12,11]),(25,[12,7,6,5,4,9,10,3,2,1,0,15,14,13]),(27,[14,5,6,13,12,11,10,9,4,3,2,1,0,15])] (UKTree.sz)) (UKTree.br 9 (UKTree.kl [(15,[8,3,2,1,0,15,4,5,6,13,12,11,10,9]),(16,[8,13,12,11,10,3,2,1,0,15,4,5,6,7]),(25,[12,7,8,9,10,3,2,1,0,15,4,5,6,13]),(27,[14,5,4,15,0,1,2,3,10,9,8,7,6,13])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 0 (UKTree.kl [(6,[4,9,8,7,6,5,0,15,14,13,12,11,10,3]),(9,[4,15,14,13,6,7,8,9,10,3,2,1,0,5]),(18,[10,1,2,3,4,5,0,15,14,13,6,7,8,9]),(22,[12,1,2,3,10,9,8,7,6,5,0,15,14,13])] (UKTree.sz)) (UKTree.br 3 (UKTree.kl [(9,[4,15,14,13,6,7,8,9,10,11,0,1,2,3]),(22,[12,1,2,3,10,9,8,7,6,13,14,15,0,11]),(25,[12,7,8,9,10,3,4,5,6,13,14,15,0,11]),(27,[14,5,4,3,2,1,0,11,10,9,8,7,6,13])] (UKTree.sz)) (UKTree.br 6 (UKTree.kl [(9,[4,15,0,1,2,3,10,11,12,13,6,7,8,9]),(16,[8,13,14,15,0,1,2,3,10,9,4,5,6,7]),(22,[12,1,0,15,14,13,6,7,8,9,4,3,10,11]),(25,[12,7,6,5,4,9,10,3,2,1,0,15,14,13]),(27,[14,5,6,13,12,11,10,9,4,3,2,1,0,15])] (UKTree.sz)) (UKTree.br 9 (UKTree.kl [(15,[8,3,2,1,0,15,4,5,6,13,12,11,10,9]),(16,[8,13,12,11,10,3,2,1,0,15,4,5,6,7]),(22,[12,1,2,3,4,15,14,13,6,7,8,9,10,11]),(25,[12,7,8,9,10,3,2,1,0,15,4,5,6,13]),(27,[14,5,4,15,0,1,2,3,10,9,8,7,6,13])] (UKTree.sz)) (UKTree.sz)))))))
private lemma ok_uk_tree_sv_7_1_2_r_r_l_r_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [19,12] [0,3,6,9,10,15,16,18,21,22,25,26,27] uk_tree_sv_7_1_2_r_r_l_r_r_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_l_r_r_r_l : UKTree := UKTree.br 0 (UKTree.kl [(6,[4,9,10,11,12,13,8,7,6,5,0,1,2,3]),(18,[10,1,2,3,4,5,0,15,14,13,6,7,8,9]),(22,[12,1,2,3,4,5,0,15,14,13,8,9,10,11])] (UKTree.cl [[3],[25],[9,10],[15],[27]])) (UKTree.br 10 (UKTree.br 22 (UKTree.cl [[3],[18],[25],[6,14]]) (UKTree.br 6 (UKTree.kl [(3,[0,11,10,9,4,3,2,1,6,7,8,13,14,15]),(25,[12,7,6,13,14,15,0,1,2,3,4,9,10,11]),(26,[14,3,4,9,10,11,12,13,8,7,6,1,0,15])] (UKTree.sz)) (UKTree.br 3 (UKTree.kl [(8,[4,13,14,15,0,11,10,9,8,7,6,1,2,3]),(14,[8,1,2,3,4,5,6,13,14,15,0,11,10,9]),(18,[10,1,2,3,4,5,6,7,8,13,14,15,0,11]),(25,[12,7,6,5,4,3,2,1,0,11,10,9,8,13])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 22 (UKTree.kl [(3,[0,11,12,1,2,3,4,5,6,7,8,13,14,15]),(6,[4,9,10,11,12,1,0,15,14,13,8,7,6,5]),(9,[4,15,14,13,6,7,8,9,10,11,12,1,2,3]),(15,[8,3,4,5,6,13,14,15,0,1,12,11,10,9]),(27,[14,5,4,3,2,1,12,11,10,9,8,7,6,13])] (UKTree.sz)) (UKTree.br 6 (UKTree.kl [(25,[12,7,6,13,14,15,0,1,2,3,4,9,10,11]),(27,[14,5,6,13,12,11,10,9,4,3,2,1,0,15])] (UKTree.br 3 (UKTree.kl [(9,[4,15,14,13,6,7,8,9,10,11,0,1,2,3]),(18,[10,1,2,3,4,5,6,7,8,13,14,15,0,11]),(26,[14,3,2,1,0,11,10,9,4,5,6,7,8,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 3 (UKTree.kl [(9,[4,15,14,13,6,7,8,9,10,11,0,1,2,3]),(14,[8,1,2,3,4,5,6,13,14,15,0,11,10,9]),(18,[10,1,2,3,4,5,6,7,8,13,14,15,0,11]),(25,[12,7,6,5,4,3,2,1,0,11,10,9,8,13]),(27,[14,5,4,3,2,1,0,11,10,9,8,7,6,13])] (UKTree.sz)) (UKTree.br 8 (UKTree.br 9 (UKTree.kl [(15,[8,3,2,1,0,15,4,5,6,13,12,11,10,9])] (UKTree.br 14 (UKTree.kl [(25,[12,7,6,5,4,13,14,15,0,1,8,9,10,11]),(26,[14,3,2,1,8,9,10,11,12,13,6,5,4,15]),(27,[14,5,6,13,12,11,10,9,8,1,2,3,4,15])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 14 (UKTree.kl [(25,[12,7,6,5,4,13,14,15,0,1,8,9,10,11]),(26,[14,3,4,5,6,13,12,11,10,9,8,1,0,15])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 9 (UKTree.kl [(15,[8,3,2,1,0,15,4,5,6,13,12,11,10,9])] (UKTree.sz)) (UKTree.sz)))))))
private lemma ok_uk_tree_sv_7_1_2_r_r_l_r_r_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [16,12] [0,3,6,8,9,10,14,15,18,22,25,26,27] uk_tree_sv_7_1_2_r_r_l_r_r_r_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_l_r_r_r_r_l : UKTree := UKTree.kl [(9,[4,15,14,13,6,7,8,9,10,11,12,1,2,3]),(15,[8,3,4,5,6,13,14,15,0,1,12,11,10,9]),(27,[14,5,4,3,2,1,12,11,10,9,8,7,6,13])] (UKTree.br 6 (UKTree.sz) (UKTree.br 0 (UKTree.kl [(3,[0,11,10,9,8,7,6,13,12,1,2,3,4,5]),(18,[10,1,2,3,4,5,0,15,14,13,6,7,8,9])] (UKTree.sz)) (UKTree.br 3 (UKTree.kl [(14,[8,1,2,3,4,5,6,13,14,15,0,11,10,9]),(24,[12,5,4,3,2,1,0,11,10,9,8,7,6,13]),(25,[12,7,8,9,10,11,0,1,2,3,4,5,6,13])] (UKTree.sz)) (UKTree.sz))))
private lemma ok_uk_tree_sv_7_1_2_r_r_l_r_r_r_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [22,12] [0,3,6,9,10,11,14,15,18,24,25,27] uk_tree_sv_7_1_2_r_r_l_r_r_r_r_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r_l : UKTree := UKTree.kl [(18,[10,1,2,3,4,5,0,15,14,13,6,7,8,9])] (UKTree.br 10 (UKTree.kl [(6,[4,9,10,11,12,13,14,15,0,5,6,1,2,3])] (UKTree.br 2 (UKTree.kl [(24,[12,5,4,3,2,1,6,7,8,9,0,15,14,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 6 (UKTree.kl [(15,[8,3,2,1,0,5,4,9,10,11,12,13,6,7]),(21,[10,15,0,1,2,3,4,9,8,7,6,13,12,11]),(25,[12,7,6,13,14,15,0,1,2,3,4,9,10,11]),(27,[14,5,6,13,12,11,10,9,4,3,2,1,0,15])] (UKTree.sz)) (UKTree.br 2 (UKTree.br 3 (UKTree.kl [(9,[4,15,14,13,6,7,8,9,10,11,0,1,2,3]),(24,[12,5,4,3,2,1,0,11,10,9,8,7,6,13]),(25,[12,7,8,9,10,11,0,1,2,3,4,5,6,13]),(27,[14,5,4,3,2,1,0,11,10,9,8,7,6,13])] (UKTree.sz)) (UKTree.br 9 (UKTree.kl [(11,[6,11,12,13,14,15,4,3,2,1,0,9,8,7]),(15,[8,3,2,1,0,5,4,15,14,13,12,11,10,9]),(21,[10,15,4,3,2,1,0,9,8,7,6,13,12,11]),(24,[12,5,6,7,8,9,0,1,2,3,4,15,14,13]),(25,[12,7,6,13,14,15,4,3,2,1,0,9,10,11]),(27,[14,5,6,13,12,11,10,9,0,1,2,3,4,15])] (UKTree.sz)) (UKTree.br 11 (UKTree.kl [(21,[10,15,14,13,12,11,6,5,4,3,2,1,0,9]),(27,[14,5,4,3,2,1,0,9,8,7,6,11,12,13])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 3 (UKTree.kl [(9,[4,15,14,13,6,7,8,9,10,11,0,1,2,3]),(24,[12,5,4,3,2,1,0,11,10,9,8,7,6,13]),(25,[12,7,8,9,10,11,0,1,2,3,4,5,6,13]),(27,[14,5,4,3,2,1,0,11,10,9,8,7,6,13])] (UKTree.sz)) (UKTree.br 9 (UKTree.kl [(15,[8,3,2,1,0,5,4,15,14,13,12,11,10,9])] (UKTree.sz)) (UKTree.sz))))))
private lemma ok_uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [0,12] [2,3,6,9,10,11,15,18,21,24,25,27] uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r_r_l : UKTree := UKTree.kl [(21,[10,15,0,1,2,3,4,9,8,7,6,13,12,11]),(25,[12,7,6,13,14,15,0,1,2,3,4,9,10,11]),(27,[14,5,6,13,12,11,10,9,4,3,2,1,0,15])] (UKTree.br 10 (UKTree.sz) (UKTree.br 2 (UKTree.br 3 (UKTree.kl [(9,[4,15,14,13,6,7,8,9,10,11,0,1,2,3]),(18,[10,1,2,3,4,9,8,7,6,13,14,15,0,11])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz)))
private lemma ok_uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [6,12] [2,3,8,9,10,15,18,21,25,26,27] uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r_r_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r_r_r_l : UKTree := UKTree.br 2 (UKTree.kl [(24,[12,5,4,3,2,1,6,7,8,9,0,15,14,13])] (UKTree.br 3 (UKTree.kl [(8,[4,13,14,15,0,11,10,9,8,7,6,1,2,3]),(14,[8,1,2,3,4,5,6,13,14,15,0,11,10,9]),(25,[12,7,8,9,10,11,0,1,2,3,4,5,6,13])] (UKTree.sz)) (UKTree.br 8 (UKTree.kl [(21,[10,15,0,9,8,7,6,1,2,3,4,13,12,11]),(25,[12,7,6,1,2,3,4,13,14,15,0,9,10,11]),(26,[14,3,2,1,6,5,4,13,12,11,10,9,0,15])] (UKTree.sz)) (UKTree.br 11 (UKTree.kl [(14,[8,1,2,3,4,5,6,11,12,13,14,15,0,9]),(18,[10,1,2,3,4,5,6,11,12,13,14,15,0,9]),(21,[10,15,14,13,12,11,6,5,4,3,2,1,0,9])] (UKTree.sz)) (UKTree.sz))))) (UKTree.br 3 (UKTree.kl [(8,[4,13,14,15,0,11,10,9,8,7,6,1,2,3]),(14,[8,1,2,3,4,5,6,13,14,15,0,11,10,9]),(24,[12,5,4,3,2,1,0,11,10,9,8,7,6,13]),(25,[12,7,8,9,10,11,0,1,2,3,4,5,6,13])] (UKTree.sz)) (UKTree.br 8 (UKTree.kl [(24,[12,5,4,13,14,15,0,1,6,7,8,9,10,11]),(26,[14,3,4,13,12,11,10,9,8,7,6,1,0,15])] (UKTree.sz)) (UKTree.br 11 (UKTree.br 14 (UKTree.kl [(21,[10,15,14,13,12,11,6,5,4,3,2,1,8,9]),(26,[14,3,4,5,6,13,12,11,10,9,8,1,0,15])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz))))
private lemma ok_uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r_r_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [10,12] [2,3,8,11,14,18,21,24,25,26] uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r_r_r_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r_r_r_r : UKTree := UKTree.br 2 (UKTree.br 3 (UKTree.kl [(9,[4,15,14,13,6,7,8,9,10,11,0,1,2,3]),(14,[8,1,2,3,4,5,6,13,14,15,0,11,10,9]),(24,[12,5,4,3,2,1,0,11,10,9,8,7,6,13]),(25,[12,7,8,9,10,11,0,1,2,3,4,5,6,13]),(27,[14,5,4,3,2,1,0,11,10,9,8,7,6,13])] (UKTree.br 8 (UKTree.kl [(15,[8,3,2,1,0,9,10,11,12,13,4,5,6,7]),(26,[14,3,2,1,0,11,10,9,8,7,6,5,4,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 8 (UKTree.kl [(15,[8,3,2,1,0,9,10,11,12,13,4,5,6,7])] (UKTree.br 9 (UKTree.kl [(11,[6,11,12,13,14,15,4,3,2,1,0,9,8,7]),(14,[8,1,0,9,10,11,12,13,14,15,4,5,6,7]),(18,[10,1,0,9,8,7,6,5,4,15,14,13,12,11]),(21,[10,15,4,3,2,1,0,9,8,7,6,13,12,11]),(24,[12,5,6,7,8,9,0,1,2,3,4,15,14,13]),(25,[12,7,6,13,14,15,4,3,2,1,0,9,10,11]),(26,[14,3,2,1,0,9,10,11,12,13,6,5,4,15]),(27,[14,5,6,13,12,11,10,9,0,1,2,3,4,15])] (UKTree.sz)) (UKTree.br 11 (UKTree.kl [(14,[8,1,2,3,4,5,6,11,12,13,14,15,0,9]),(18,[10,1,2,3,4,5,6,11,12,13,14,15,0,9]),(21,[10,15,0,1,2,3,4,13,12,11,6,7,8,9]),(27,[14,5,4,3,2,1,0,9,8,7,6,11,12,13])] (UKTree.sz)) (UKTree.br 14 (UKTree.kl [(21,[10,15,0,9,8,1,2,3,4,5,6,13,12,11]),(25,[12,7,6,5,4,3,2,1,8,9,0,15,14,13]),(26,[14,3,2,1,8,7,6,13,12,11,10,9,0,15])] (UKTree.sz)) (UKTree.br 18 (UKTree.kl [(25,[12,7,6,5,4,3,2,1,10,9,0,15,14,13]),(26,[14,3,2,1,10,11,12,13,6,7,8,9,0,15])] (UKTree.sz)) (UKTree.sz)))))) (UKTree.br 9 (UKTree.kl [(11,[6,11,12,13,14,15,4,3,2,1,0,9,8,7]),(14,[8,1,0,9,10,11,12,13,14,15,4,5,6,7]),(15,[8,3,2,1,0,15,4,5,6,13,12,11,10,9]),(18,[10,1,0,9,8,7,6,5,4,15,14,13,12,11]),(21,[10,15,4,3,2,1,0,9,8,7,6,13,12,11]),(24,[12,5,6,7,8,9,0,1,2,3,4,15,14,13]),(25,[12,7,6,13,14,15,4,3,2,1,0,9,10,11]),(26,[14,3,2,1,0,9,10,11,12,13,6,5,4,15]),(27,[14,5,6,13,12,11,10,9,0,1,2,3,4,15])] (UKTree.sz)) (UKTree.br 11 (UKTree.kl [(14,[8,1,2,3,4,5,6,11,12,13,14,15,0,9]),(18,[10,1,2,3,4,5,6,11,12,13,14,15,0,9]),(21,[10,15,14,13,12,11,6,5,4,3,2,1,0,9]),(27,[14,5,4,3,2,1,0,9,8,7,6,11,12,13])] (UKTree.sz)) (UKTree.br 14 (UKTree.kl [(21,[10,15,0,9,8,1,2,3,4,5,6,13,12,11]),(25,[12,7,6,5,4,3,2,1,8,9,0,15,14,13]),(26,[14,3,2,1,8,7,6,13,12,11,10,9,0,15])] (UKTree.sz)) (UKTree.br 15 (UKTree.kl [(24,[12,5,4,3,8,7,6,13,14,15,0,9,10,11]),(25,[12,7,6,13,14,15,0,1,2,3,8,9,10,11]),(27,[14,5,4,3,8,7,6,13,12,11,10,9,0,15])] (UKTree.sz)) (UKTree.sz))))))) (UKTree.br 3 (UKTree.kl [(9,[4,15,14,13,6,7,8,9,10,11,0,1,2,3]),(14,[8,1,2,3,4,5,6,13,14,15,0,11,10,9]),(24,[12,5,4,3,2,1,0,11,10,9,8,7,6,13]),(25,[12,7,8,9,10,11,0,1,2,3,4,5,6,13]),(27,[14,5,4,3,2,1,0,11,10,9,8,7,6,13])] (UKTree.sz)) (UKTree.br 8 (UKTree.br 9 (UKTree.kl [(15,[8,3,2,1,0,15,4,5,6,13,12,11,10,9])] (UKTree.br 11 (UKTree.kl [(18,[10,1,2,3,4,15,14,13,12,11,6,7,8,9]),(21,[10,15,0,1,2,3,4,13,12,11,6,7,8,9])] (UKTree.br 14 (UKTree.kl [(24,[12,5,6,11,10,9,8,1,2,3,4,15,14,13]),(25,[12,7,6,5,4,13,14,15,0,1,8,9,10,11]),(26,[14,3,2,1,8,9,10,11,12,13,6,5,4,15]),(27,[14,5,6,13,12,11,10,9,8,1,2,3,4,15])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 14 (UKTree.kl [(24,[12,5,6,13,14,15,4,3,2,1,8,9,10,11]),(25,[12,7,6,5,4,13,14,15,0,1,8,9,10,11]),(26,[14,3,2,1,8,9,10,11,12,13,6,5,4,15]),(27,[14,5,6,13,12,11,10,9,8,1,2,3,4,15])] (UKTree.sz)) (UKTree.br 18 (UKTree.kl [(24,[12,5,6,7,8,9,10,1,2,3,4,15,14,13])] (UKTree.sz)) (UKTree.sz))))) (UKTree.br 11 (UKTree.kl [(15,[8,3,2,1,0,15,14,13,4,5,6,11,10,9]),(21,[10,15,0,1,2,3,4,13,12,11,6,7,8,9])] (UKTree.br 14 (UKTree.kl [(25,[12,7,6,5,4,13,14,15,0,1,8,9,10,11]),(26,[14,3,4,5,6,13,12,11,10,9,8,1,0,15])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 14 (UKTree.kl [(25,[12,7,6,5,4,13,14,15,0,1,8,9,10,11]),(26,[14,3,4,5,6,13,12,11,10,9,8,1,0,15])] (UKTree.sz)) (UKTree.br 15 (UKTree.kl [(21,[10,15,0,1,2,3,8,7,6,5,4,13,12,11]),(24,[12,5,4,13,14,15,0,1,2,3,8,9,10,11]),(25,[12,7,6,13,14,15,0,1,2,3,8,9,10,11]),(27,[14,5,4,13,12,11,10,9,8,3,2,1,0,15])] (UKTree.sz)) (UKTree.sz))))) (UKTree.br 9 (UKTree.kl [(15,[8,3,2,1,0,15,4,5,6,13,12,11,10,9])] (UKTree.br 11 (UKTree.kl [(18,[10,1,2,3,4,15,14,13,12,11,6,7,8,9])] (UKTree.br 14 (UKTree.kl [(21,[10,15,14,13,12,11,6,5,4,3,2,1,8,9]),(24,[12,5,6,11,10,9,8,1,2,3,4,15,14,13]),(25,[12,7,6,11,10,9,8,1,2,3,4,15,14,13]),(26,[14,3,2,1,8,9,10,11,12,13,6,5,4,15]),(27,[14,5,6,13,12,11,10,9,8,1,2,3,4,15])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 14 (UKTree.kl [(24,[12,5,6,13,14,15,4,3,2,1,8,9,10,11]),(25,[12,7,6,13,14,15,4,3,2,1,8,9,10,11]),(26,[14,3,2,1,8,9,10,11,12,13,6,5,4,15]),(27,[14,5,6,13,12,11,10,9,8,1,2,3,4,15])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 11 (UKTree.br 14 (UKTree.kl [(21,[10,15,14,13,12,11,6,5,4,3,2,1,8,9]),(26,[14,3,4,5,6,13,12,11,10,9,8,1,0,15])] (UKTree.sz)) (UKTree.br 15 (UKTree.kl [(18,[10,1,0,15,14,13,12,11,6,5,4,3,8,9]),(24,[12,5,6,11,10,9,8,3,2,1,0,15,14,13]),(25,[12,7,6,11,10,9,8,3,2,1,0,15,14,13]),(27,[14,5,6,13,12,11,10,9,8,3,2,1,0,15])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 14 (UKTree.kl [(26,[14,3,4,5,6,13,12,11,10,9,8,1,0,15])] (UKTree.sz)) (UKTree.sz))))))
private lemma ok_uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r_r_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [12] [2,3,8,9,11,14,15,18,21,24,25,26,27] uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r_r_r_r = true := by decide
private def uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r_r_r : UKTree := UKTree.br 10 uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r_r_r_l uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r_r_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [12] [2,3,8,9,10,11,14,15,18,21,24,25,26,27] uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r_r_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r_r_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([2,3,8,9,10,11,14,15,18,21,24,25,26,27] : List ℕ).filter fun u => u != 10 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 10 u)) = [2,3,8,11,14,18,21,24,25,26] := by decide
  have h2 : (([2,3,8,9,10,11,14,15,18,21,24,25,26,27] : List ℕ).filter fun u => u != 10) = [2,3,8,9,11,14,15,18,21,24,25,26,27] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r_r_r_l, ok_uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r_r_r_r⟩
private def uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r_r : UKTree := UKTree.br 6 uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r_r_l uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [12] [2,3,6,8,9,10,11,14,15,18,21,24,25,26,27] uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([2,3,6,8,9,10,11,14,15,18,21,24,25,26,27] : List ℕ).filter fun u => u != 6 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 6 u)) = [2,3,8,9,10,15,18,21,25,26,27] := by decide
  have h2 : (([2,3,6,8,9,10,11,14,15,18,21,24,25,26,27] : List ℕ).filter fun u => u != 6) = [2,3,8,9,10,11,14,15,18,21,24,25,26,27] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r_r_l, ok_uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r_r_r⟩
private def uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r : UKTree := UKTree.br 0 uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r_l uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [12] [0,2,3,6,8,9,10,11,14,15,18,21,24,25,26,27] uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,2,3,6,8,9,10,11,14,15,18,21,24,25,26,27] : List ℕ).filter fun u => u != 0 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 0 u)) = [2,3,6,9,10,11,15,18,21,24,25,27] := by decide
  have h2 : (([0,2,3,6,8,9,10,11,14,15,18,21,24,25,26,27] : List ℕ).filter fun u => u != 0) = [2,3,6,8,9,10,11,14,15,18,21,24,25,26,27] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r_l, ok_uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r_r⟩
private def uk_tree_sv_7_1_2_r_r_l_r_r_r_r : UKTree := UKTree.br 22 uk_tree_sv_7_1_2_r_r_l_r_r_r_r_l uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_l_r_r_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [12] [0,2,3,6,8,9,10,11,14,15,18,21,22,24,25,26,27] uk_tree_sv_7_1_2_r_r_l_r_r_r_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_l_r_r_r_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,2,3,6,8,9,10,11,14,15,18,21,22,24,25,26,27] : List ℕ).filter fun u => u != 22 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 22 u)) = [0,3,6,9,10,11,14,15,18,24,25,27] := by decide
  have h2 : (([0,2,3,6,8,9,10,11,14,15,18,21,22,24,25,26,27] : List ℕ).filter fun u => u != 22) = [0,2,3,6,8,9,10,11,14,15,18,21,24,25,26,27] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_l_r_r_r_r_l, ok_uk_tree_sv_7_1_2_r_r_l_r_r_r_r_r⟩
private def uk_tree_sv_7_1_2_r_r_l_r_r_r : UKTree := UKTree.br 16 uk_tree_sv_7_1_2_r_r_l_r_r_r_l uk_tree_sv_7_1_2_r_r_l_r_r_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_l_r_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [12] [0,2,3,6,8,9,10,11,14,15,16,18,21,22,24,25,26,27] uk_tree_sv_7_1_2_r_r_l_r_r_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_l_r_r_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,2,3,6,8,9,10,11,14,15,16,18,21,22,24,25,26,27] : List ℕ).filter fun u => u != 16 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 16 u)) = [0,3,6,8,9,10,14,15,18,22,25,26,27] := by decide
  have h2 : (([0,2,3,6,8,9,10,11,14,15,16,18,21,22,24,25,26,27] : List ℕ).filter fun u => u != 16) = [0,2,3,6,8,9,10,11,14,15,18,21,22,24,25,26,27] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_l_r_r_r_l, ok_uk_tree_sv_7_1_2_r_r_l_r_r_r_r⟩
private def uk_tree_sv_7_1_2_r_r_l_r_r : UKTree := UKTree.br 19 uk_tree_sv_7_1_2_r_r_l_r_r_l uk_tree_sv_7_1_2_r_r_l_r_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_l_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [12] [0,2,3,6,8,9,10,11,14,15,16,18,19,21,22,24,25,26,27] uk_tree_sv_7_1_2_r_r_l_r_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_l_r_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,2,3,6,8,9,10,11,14,15,16,18,19,21,22,24,25,26,27] : List ℕ).filter fun u => u != 19 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 19 u)) = [0,3,6,9,10,15,16,18,21,22,25,26,27] := by decide
  have h2 : (([0,2,3,6,8,9,10,11,14,15,16,18,19,21,22,24,25,26,27] : List ℕ).filter fun u => u != 19) = [0,2,3,6,8,9,10,11,14,15,16,18,21,22,24,25,26,27] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_l_r_r_l, ok_uk_tree_sv_7_1_2_r_r_l_r_r_r⟩
private def uk_tree_sv_7_1_2_r_r_l_r : UKTree := UKTree.br 13 uk_tree_sv_7_1_2_r_r_l_r_l uk_tree_sv_7_1_2_r_r_l_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_l_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [12] [0,2,3,6,8,9,10,11,13,14,15,16,18,19,21,22,24,25,26,27] uk_tree_sv_7_1_2_r_r_l_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_l_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,2,3,6,8,9,10,11,13,14,15,16,18,19,21,22,24,25,26,27] : List ℕ).filter fun u => u != 13 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 13 u)) = [0,3,6,9,10,11,15,16,18,19,21,22,25,27] := by decide
  have h2 : (([0,2,3,6,8,9,10,11,13,14,15,16,18,19,21,22,24,25,26,27] : List ℕ).filter fun u => u != 13) = [0,2,3,6,8,9,10,11,14,15,16,18,19,21,22,24,25,26,27] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_l_r_l, ok_uk_tree_sv_7_1_2_r_r_l_r_r⟩
private def uk_tree_sv_7_1_2_r_r_l : UKTree := UKTree.br 28 uk_tree_sv_7_1_2_r_r_l_l uk_tree_sv_7_1_2_r_r_l_r
private lemma ok_uk_tree_sv_7_1_2_r_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [12] [0,2,3,6,8,9,10,11,13,14,15,16,18,19,21,22,24,25,26,27,28] uk_tree_sv_7_1_2_r_r_l = true := by
  unfold uk_tree_sv_7_1_2_r_r_l checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,2,3,6,8,9,10,11,13,14,15,16,18,19,21,22,24,25,26,27,28] : List ℕ).filter fun u => u != 28 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 28 u)) = [0,3,6,9,10,13,15,16,18,19,22,25,26,27] := by decide
  have h2 : (([0,2,3,6,8,9,10,11,13,14,15,16,18,19,21,22,24,25,26,27,28] : List ℕ).filter fun u => u != 28) = [0,2,3,6,8,9,10,11,13,14,15,16,18,19,21,22,24,25,26,27] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_l_l, ok_uk_tree_sv_7_1_2_r_r_l_r⟩
private def uk_tree_sv_7_1_2_r_r_r_l_l : UKTree := UKTree.br 10 (UKTree.br 26 (UKTree.kl [(3,[0,11,12,13,14,3,4,5,6,7,8,9,10,1]),(16,[8,13,12,11,10,1,0,15,14,3,4,5,6,7])] (UKTree.sz)) (UKTree.br 20 (UKTree.kl [(3,[0,11,12,13,14,7,8,9,10,5,4,3,2,1]),(6,[4,9,8,7,6,1,0,15,14,13,12,11,10,5]),(13,[6,15,0,1,2,3,4,5,10,11,12,13,14,7]),(16,[8,13,12,11,10,5,4,3,2,1,0,15,14,7])] (UKTree.sz)) (UKTree.br 0 (UKTree.kl [(3,[0,11,12,13,14,7,8,9,10,1,2,3,4,5]),(6,[4,9,8,7,6,1,10,11,12,13,14,15,0,5]),(13,[6,15,0,5,4,3,2,1,10,11,12,13,14,7]),(16,[8,13,12,11,10,1,2,3,4,5,0,15,14,7]),(22,[12,1,2,3,4,5,0,15,14,7,8,9,10,11]),(25,[12,7,8,9,10,1,2,3,4,5,0,15,14,13])] (UKTree.sz)) (UKTree.br 3 (UKTree.kl [(13,[6,15,14,7,8,9,10,11,0,1,2,3,4,5]),(16,[8,13,14,7,6,5,4,3,2,1,0,11,10,9]),(19,[10,3,4,5,6,1,0,11,12,13,14,7,8,9]),(25,[12,7,6,5,4,3,2,1,10,11,0,15,14,13])] (UKTree.sz)) (UKTree.br 6 (UKTree.kl [(13,[6,15,0,1,2,3,4,9,10,11,12,13,14,7]),(16,[8,13,12,11,10,1,0,15,14,7,6,5,4,9]),(19,[10,3,2,1,6,5,4,9,8,7,14,13,12,11])] (UKTree.sz)) (UKTree.sz)))))) (UKTree.br 26 (UKTree.kl [(3,[0,11,12,13,14,3,4,5,6,7,8,9,10,1]),(16,[8,13,12,11,10,1,0,15,14,3,4,5,6,7])] (UKTree.br 20 (UKTree.sz) (UKTree.br 6 (UKTree.kl [(15,[8,3,2,1,10,11,12,13,14,7,6,5,4,9]),(27,[14,5,6,7,8,9,4,3,2,1,10,11,12,13])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 20 (UKTree.kl [(3,[0,11,12,13,14,7,8,9,10,5,4,3,2,1]),(13,[6,15,0,1,2,3,4,5,10,11,12,13,14,7]),(16,[8,13,12,11,10,5,4,3,2,1,0,15,14,7])] (UKTree.br 0 (UKTree.kl [(6,[4,9,8,7,14,13,12,11,10,5,0,1,2,3]),(9,[4,15,0,5,6,7,14,13,12,11,10,1,2,3]),(22,[12,1,2,3,4,5,0,15,14,7,8,9,10,11])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 0 (UKTree.kl [(3,[0,11,12,13,14,7,8,9,10,1,2,3,4,5]),(6,[4,9,10,11,12,13,14,7,6,5,0,1,2,3]),(9,[4,15,0,5,6,7,14,13,12,11,10,1,2,3]),(13,[6,15,0,5,4,3,2,1,10,11,12,13,14,7]),(15,[8,3,2,1,0,5,6,7,14,13,12,11,10,9]),(16,[8,13,12,11,10,1,2,3,4,5,0,15,14,7]),(22,[12,1,2,3,4,5,0,15,14,7,8,9,10,11]),(25,[12,7,8,9,10,1,2,3,4,5,0,15,14,13])] (UKTree.sz)) (UKTree.br 3 (UKTree.kl [(9,[4,15,0,11,12,13,14,7,8,9,10,1,2,3]),(13,[6,15,14,7,8,9,10,11,0,1,2,3,4,5]),(15,[8,3,4,5,6,7,14,13,12,11,0,1,10,9]),(16,[8,13,14,7,6,5,4,3,2,1,0,11,10,9]),(25,[12,7,6,5,4,3,2,1,10,11,0,15,14,13])] (UKTree.sz)) (UKTree.br 6 (UKTree.kl [(13,[6,15,0,1,2,3,4,9,10,11,12,13,14,7]),(15,[8,3,2,1,10,11,12,13,14,7,6,5,4,9]),(16,[8,13,12,11,10,1,0,15,14,7,6,5,4,9]),(27,[14,5,6,7,8,9,4,3,2,1,10,11,12,13])] (UKTree.sz)) (UKTree.br 9 (UKTree.kl [(15,[8,3,2,1,10,11,12,13,14,15,4,5,6,7]),(19,[10,3,2,1,0,15,4,5,6,7,14,13,12,11])] (UKTree.sz)) (UKTree.br 13 (UKTree.kl [(15,[8,3,2,1,0,15,6,7,14,13,12,11,10,9]),(16,[8,13,12,11,10,1,2,3,4,5,6,15,14,7]),(22,[12,1,2,3,4,5,6,15,14,7,8,9,10,11]),(25,[12,7,8,9,10,1,2,3,4,5,6,15,14,13])] (UKTree.sz)) (UKTree.sz))))))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_l_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [18,28] [0,3,6,9,10,13,15,16,19,20,22,25,26,27] uk_tree_sv_7_1_2_r_r_r_l_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_l_r_l : UKTree := UKTree.br 26 (UKTree.br 20 (UKTree.kl [(3,[0,11,12,13,14,7,8,9,10,5,4,3,2,1]),(16,[8,13,12,11,10,5,4,3,2,1,0,15,14,7])] (UKTree.sz)) (UKTree.br 29 (UKTree.br 6 (UKTree.kl [(16,[8,13,12,11,10,9,4,3,2,1,0,15,14,7])] (UKTree.sz)) (UKTree.sz)) (UKTree.br 3 (UKTree.kl [(6,[4,9,8,7,6,5,14,13,12,11,0,1,2,3]),(9,[4,15,14,3,2,1,0,11,10,9,8,7,6,5]),(16,[8,13,14,7,6,5,4,3,2,1,0,11,10,9]),(19,[10,3,2,1,0,11,12,13,14,5,6,7,8,9]),(25,[12,7,8,9,10,11,0,1,2,3,4,5,14,13])] (UKTree.sz)) (UKTree.br 6 (UKTree.kl [(16,[8,13,12,11,10,9,4,3,2,1,0,15,14,7]),(25,[12,7,6,5,14,15,0,1,2,3,4,9,10,11])] (UKTree.sz)) (UKTree.sz))))) (UKTree.br 20 (UKTree.kl [(3,[0,11,12,13,14,7,8,9,10,5,4,3,2,1]),(13,[6,15,0,1,2,3,4,5,10,11,12,13,14,7]),(16,[8,13,12,11,10,5,4,3,2,1,0,15,14,7])] (UKTree.br 0 (UKTree.kl [(6,[4,9,8,7,14,13,12,11,10,5,0,1,2,3]),(22,[12,1,2,3,4,5,0,15,14,7,8,9,10,11])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 29 (UKTree.br 0 (UKTree.kl [(6,[4,9,10,11,12,13,14,7,6,5,0,1,2,3]),(15,[8,3,2,1,0,5,6,7,14,13,12,11,10,9]),(19,[10,3,2,1,0,5,6,7,8,9,14,13,12,11]),(22,[12,1,2,3,4,5,0,15,14,7,8,9,10,11])] (UKTree.sz)) (UKTree.br 6 (UKTree.kl [(13,[6,15,0,1,2,3,4,9,10,11,12,13,14,5]),(16,[8,13,12,11,10,9,4,3,2,1,0,15,14,7])] (UKTree.sz)) (UKTree.br 9 (UKTree.kl [(15,[8,3,2,1,0,15,4,5,14,13,12,11,10,9]),(19,[10,3,2,1,0,15,4,5,6,7,14,13,12,11]),(22,[12,1,2,3,4,15,14,5,6,7,8,9,10,11])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 0 (UKTree.kl [(6,[4,9,10,11,12,13,14,7,6,5,0,1,2,3]),(15,[8,3,2,1,0,5,6,7,14,13,12,11,10,9]),(22,[12,1,2,3,4,5,0,15,14,7,8,9,10,11])] (UKTree.br 3 (UKTree.kl [(9,[4,15,14,5,6,7,8,9,10,11,0,1,2,3]),(13,[6,15,14,5,4,3,2,1,0,11,10,9,8,7]),(16,[8,13,14,7,6,5,4,3,2,1,0,11,10,9]),(19,[10,3,2,1,0,11,12,13,14,5,6,7,8,9]),(25,[12,7,8,9,10,11,0,1,2,3,4,5,14,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 3 (UKTree.kl [(6,[4,9,8,7,6,5,14,13,12,11,0,1,2,3]),(9,[4,15,14,5,6,7,8,9,10,11,0,1,2,3]),(13,[6,15,14,5,4,3,2,1,0,11,10,9,8,7]),(16,[8,13,14,7,6,5,4,3,2,1,0,11,10,9]),(19,[10,3,2,1,0,11,12,13,14,5,6,7,8,9]),(25,[12,7,8,9,10,11,0,1,2,3,4,5,14,13])] (UKTree.sz)) (UKTree.br 6 (UKTree.kl [(13,[6,15,0,1,2,3,4,9,10,11,12,13,14,5]),(16,[8,13,12,11,10,9,4,3,2,1,0,15,14,7]),(25,[12,7,6,5,14,15,0,1,2,3,4,9,10,11])] (UKTree.sz)) (UKTree.br 9 (UKTree.kl [(15,[8,3,2,1,0,15,4,5,14,13,12,11,10,9]),(19,[10,3,2,1,0,15,4,5,6,7,14,13,12,11]),(22,[12,1,2,3,4,15,14,5,6,7,8,9,10,11])] (UKTree.sz)) (UKTree.sz)))))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_l_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [27,28] [0,3,6,9,13,15,16,19,20,22,25,26,29] uk_tree_sv_7_1_2_r_r_r_l_r_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_l_r_r_l : UKTree := UKTree.kl [(0,[0,5,6,7,14,13,12,11,10,9,8,3,2,1]),(13,[6,15,0,1,2,3,8,9,10,11,12,13,14,7]),(22,[12,1,0,15,14,7,6,5,4,3,8,9,10,11])] (UKTree.br 3 (UKTree.kl [(6,[4,9,8,3,2,1,0,11,12,13,14,7,6,5]),(9,[4,15,14,13,12,11,0,1,2,3,8,7,6,5]),(16,[8,13,14,7,6,5,4,3,2,1,0,11,10,9]),(25,[12,7,6,5,4,3,8,9,10,11,0,15,14,13])] (UKTree.sz)) (UKTree.br 25 (UKTree.cl [[6],[16],[19],[26],[9,23]]) (UKTree.br 9 (UKTree.kl [(6,[4,9,10,11,12,13,14,7,8,3,2,1,0,15]),(19,[10,3,2,1,0,15,4,5,6,7,14,13,12,11])] (UKTree.sz)) (UKTree.br 6 (UKTree.kl [(16,[8,13,12,11,10,9,4,3,2,1,0,15,14,7]),(17,[8,15,0,1,2,3,4,9,10,11,12,13,14,7]),(23,[12,3,2,1,0,15,14,7,6,5,4,9,10,11])] (UKTree.sz)) (UKTree.sz)))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_l_r_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [15,28] [0,3,6,9,13,16,17,19,22,23,25,26,29] uk_tree_sv_7_1_2_r_r_r_l_r_r_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_l_r_r_r_l : UKTree := UKTree.br 9 (UKTree.kl [(3,[0,11,10,9,8,7,12,13,14,15,4,3,2,1]),(19,[10,3,2,1,0,15,4,5,6,7,14,13,12,11])] (UKTree.cl [[6],[16],[0,26],[13],[22]])) (UKTree.br 26 (UKTree.br 3 (UKTree.kl [(6,[4,9,10,11,0,1,2,3,14,13,12,7,6,5]),(10,[6,1,0,11,10,9,8,7,12,13,14,3,4,5]),(16,[8,13,12,7,6,5,4,3,2,1,0,11,10,9])] (UKTree.sz)) (UKTree.br 1 (UKTree.kl [(6,[4,9,10,11,12,13,14,3,2,1,0,7,6,5]),(10,[6,1,0,7,8,9,10,11,12,13,14,3,4,5])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 3 (UKTree.kl [(13,[6,15,14,7,8,9,10,11,0,1,2,3,4,5]),(16,[8,13,12,7,6,5,4,3,2,1,0,11,10,9])] (UKTree.br 0 (UKTree.kl [(6,[4,9,10,11,12,13,14,7,6,5,0,1,2,3]),(22,[12,1,2,3,4,5,0,11,10,9,8,7,14,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 0 (UKTree.kl [(6,[4,9,10,11,12,13,14,7,6,5,0,1,2,3]),(22,[12,1,2,3,4,5,0,15,14,7,8,9,10,11])] (UKTree.br 1 (UKTree.br 10 (UKTree.kl [(19,[10,3,2,1,6,5,0,15,14,13,12,7,8,9]),(23,[12,3,2,1,6,5,0,15,14,7,8,9,10,11])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz))) (UKTree.br 1 (UKTree.br 6 (UKTree.kl [(10,[6,1,2,3,4,9,10,11,12,13,14,15,0,7]),(13,[6,15,0,1,2,3,4,9,10,11,12,13,14,7]),(16,[8,13,12,11,10,9,4,3,2,1,0,15,14,7]),(19,[10,3,2,1,0,15,14,13,12,7,6,5,4,9]),(23,[12,3,2,1,0,15,14,7,6,5,4,9,10,11])] (UKTree.sz)) (UKTree.br 10 (UKTree.kl [(19,[10,3,4,5,6,1,0,15,14,13,12,7,8,9]),(23,[12,3,4,5,6,1,0,15,14,7,8,9,10,11])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 6 (UKTree.kl [(13,[6,15,0,1,2,3,4,9,10,11,12,13,14,7]),(16,[8,13,12,11,10,9,4,3,2,1,0,15,14,7]),(19,[10,3,2,1,0,15,14,13,12,7,6,5,4,9]),(23,[12,3,2,1,0,15,14,7,6,5,4,9,10,11])] (UKTree.sz)) (UKTree.sz))))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_l_r_r_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [25,28] [0,1,3,6,9,10,13,16,19,22,23,26] uk_tree_sv_7_1_2_r_r_r_l_r_r_r_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r_l : UKTree := UKTree.kl [(13,[6,15,14,7,8,9,10,11,0,1,2,3,4,5]),(16,[8,13,14,7,6,5,4,3,2,1,0,11,10,9]),(20,[10,5,4,3,2,1,0,11,12,13,14,7,8,9])] (UKTree.br 9 (UKTree.cl [[6],[7],[19],[0,26],[22]]) (UKTree.br 26 (UKTree.sz) (UKTree.br 0 (UKTree.kl [(6,[4,9,10,11,12,13,14,7,6,5,0,1,2,3]),(22,[12,1,2,3,4,5,0,11,10,9,8,7,14,13])] (UKTree.sz)) (UKTree.sz))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [3,28] [0,1,6,7,9,10,13,16,19,20,22,26] uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r_r_l : UKTree := UKTree.kl [(19,[10,3,2,1,0,15,4,5,6,7,14,13,12,11])] (UKTree.br 26 (UKTree.br 6 (UKTree.kl [(16,[8,13,12,11,10,9,4,3,2,1,0,15,14,7]),(17,[8,15,0,1,2,3,4,9,10,11,12,13,14,7])] (UKTree.sz)) (UKTree.sz)) (UKTree.br 0 (UKTree.kl [(6,[4,9,10,11,12,13,14,7,6,5,0,1,2,3]),(22,[12,1,2,3,4,5,0,15,14,7,8,9,10,11])] (UKTree.br 7 (UKTree.kl [(13,[6,15,14,7,8,9,10,11,4,3,2,1,0,5]),(16,[8,13,14,7,6,5,0,1,2,3,4,11,10,9]),(17,[8,15,14,7,6,5,0,1,2,3,4,11,10,9]),(20,[10,5,0,1,2,3,4,11,12,13,14,7,8,9]),(29,[14,9,8,7,6,5,0,1,2,3,4,11,12,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 6 (UKTree.kl [(13,[6,15,0,1,2,3,4,9,10,11,12,13,14,7]),(16,[8,13,12,11,10,9,4,3,2,1,0,15,14,7]),(17,[8,15,0,1,2,3,4,9,10,11,12,13,14,7])] (UKTree.sz)) (UKTree.br 7 (UKTree.br 13 (UKTree.kl [(16,[8,13,14,7,6,15,0,1,2,3,4,11,10,9]),(20,[10,5,4,3,2,1,0,15,6,7,14,13,12,11]),(22,[12,1,0,15,6,5,4,11,10,9,8,7,14,13]),(29,[14,9,8,7,6,15,0,1,2,3,4,11,12,13])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz)))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [9,28] [0,6,7,13,16,17,19,20,22,26,29] uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r_r_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r_r_r_l : UKTree := UKTree.br 1 (UKTree.kl [(6,[4,9,10,11,12,13,14,3,2,1,0,7,6,5]),(10,[6,1,0,7,8,9,10,11,12,13,14,3,4,5]),(17,[8,15,0,7,6,5,4,3,14,13,12,11,10,9])] (UKTree.br 7 (UKTree.kl [(16,[8,13,14,3,2,1,0,7,6,5,4,11,10,9]),(20,[10,5,4,11,12,13,14,3,2,1,0,7,8,9])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 6 (UKTree.kl [(16,[8,13,12,11,10,9,4,3,2,1,0,15,14,7]),(17,[8,15,0,1,2,3,4,9,10,11,12,13,14,7]),(23,[12,3,2,1,0,15,14,7,6,5,4,9,10,11])] (UKTree.sz)) (UKTree.br 7 (UKTree.kl [(17,[8,15,0,1,2,3,14,7,6,5,4,11,10,9])] (UKTree.br 10 (UKTree.kl [(19,[10,3,2,1,6,5,4,11,12,13,14,7,8,9]),(20,[10,5,4,11,12,13,14,3,2,1,6,7,8,9]),(23,[12,3,2,1,6,5,4,11,10,9,8,7,14,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 10 (UKTree.kl [(17,[8,15,0,1,6,5,4,3,14,13,12,11,10,9]),(23,[12,3,4,5,6,1,0,15,14,7,8,9,10,11])] (UKTree.sz)) (UKTree.sz))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r_r_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [26,28] [1,6,7,10,16,17,19,20,23,29] uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r_r_r_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r_r_r_r : UKTree := UKTree.br 0 (UKTree.kl [(6,[4,9,10,11,12,13,14,7,6,5,0,1,2,3]),(22,[12,1,2,3,4,5,0,15,14,7,8,9,10,11])] (UKTree.br 1 (UKTree.br 7 (UKTree.kl [(10,[6,1,2,3,4,11,10,9,8,7,14,15,0,5]),(13,[6,15,14,7,8,9,10,11,4,3,2,1,0,5]),(16,[8,13,14,7,6,5,0,1,2,3,4,11,10,9]),(17,[8,15,14,7,6,5,0,1,2,3,4,11,10,9]),(19,[10,3,2,1,0,5,4,11,12,13,14,7,8,9]),(20,[10,5,0,1,2,3,4,11,12,13,14,7,8,9]),(23,[12,3,2,1,0,5,4,11,10,9,8,7,14,13]),(29,[14,9,8,7,6,5,0,1,2,3,4,11,12,13])] (UKTree.sz)) (UKTree.br 10 (UKTree.kl [(20,[10,5,4,3,2,1,6,7,0,15,14,13,12,11]),(23,[12,3,2,1,6,5,0,15,14,7,8,9,10,11])] (UKTree.br 13 (UKTree.br 16 (UKTree.kl [(19,[10,3,2,1,0,5,6,15,14,7,8,13,12,11])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz))) (UKTree.br 13 (UKTree.kl [(20,[10,5,4,3,2,1,0,7,6,15,14,13,12,11]),(23,[12,3,2,1,0,5,6,15,14,7,8,9,10,11])] (UKTree.sz)) (UKTree.br 16 (UKTree.kl [(20,[10,5,4,3,2,1,0,15,14,7,8,13,12,11]),(23,[12,3,2,1,0,5,6,7,14,13,8,9,10,11])] (UKTree.sz)) (UKTree.sz))))) (UKTree.br 7 (UKTree.kl [(10,[6,1,2,3,4,11,10,9,8,7,14,15,0,5]),(13,[6,15,14,7,8,9,10,11,4,3,2,1,0,5]),(16,[8,13,14,7,6,5,0,1,2,3,4,11,10,9]),(17,[8,15,14,7,6,5,0,1,2,3,4,11,10,9]),(19,[10,3,2,1,0,5,4,11,12,13,14,7,8,9]),(20,[10,5,0,1,2,3,4,11,12,13,14,7,8,9]),(23,[12,3,2,1,0,5,4,11,10,9,8,7,14,13]),(29,[14,9,8,7,6,5,0,1,2,3,4,11,12,13])] (UKTree.sz)) (UKTree.br 10 (UKTree.kl [(23,[12,3,2,1,6,5,0,15,14,7,8,9,10,11])] (UKTree.br 13 (UKTree.kl [(20,[10,5,4,3,2,1,0,15,6,7,14,13,12,11])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 13 (UKTree.kl [(20,[10,5,4,3,2,1,0,15,6,7,14,13,12,11]),(23,[12,3,2,1,0,5,6,15,14,7,8,9,10,11])] (UKTree.sz)) (UKTree.sz)))))) (UKTree.br 1 (UKTree.br 6 (UKTree.kl [(10,[6,1,2,3,4,9,10,11,12,13,14,15,0,7]),(13,[6,15,0,1,2,3,4,9,10,11,12,13,14,7]),(16,[8,13,12,11,10,9,4,3,2,1,0,15,14,7]),(17,[8,15,0,1,2,3,4,9,10,11,12,13,14,7]),(23,[12,3,2,1,0,15,14,7,6,5,4,9,10,11])] (UKTree.sz)) (UKTree.br 7 (UKTree.kl [(22,[12,1,2,3,4,11,10,9,8,7,0,15,14,13])] (UKTree.br 10 (UKTree.kl [(16,[8,13,14,15,0,7,6,1,2,3,4,11,10,9]),(19,[10,3,2,1,6,5,4,11,12,13,14,7,8,9]),(20,[10,5,4,3,2,1,6,7,0,15,14,13,12,11]),(23,[12,3,2,1,6,5,4,11,10,9,8,7,14,13])] (UKTree.sz)) (UKTree.br 13 (UKTree.kl [(16,[8,13,14,7,6,15,0,1,2,3,4,11,10,9]),(20,[10,5,4,3,2,1,0,7,6,15,14,13,12,11]),(29,[14,9,8,7,6,15,0,1,2,3,4,11,12,13])] (UKTree.sz)) (UKTree.br 16 (UKTree.kl [(19,[10,3,2,1,0,7,6,5,4,11,12,13,8,9]),(20,[10,5,4,3,2,1,0,15,14,7,8,13,12,11]),(23,[12,3,2,1,0,7,6,5,4,11,10,9,8,13])] (UKTree.sz)) (UKTree.sz))))) (UKTree.br 10 (UKTree.kl [(20,[10,5,4,3,2,1,6,7,0,15,14,13,12,11]),(23,[12,3,4,5,6,1,0,15,14,7,8,9,10,11])] (UKTree.br 13 (UKTree.kl [(22,[12,1,2,3,4,5,6,15,0,7,8,9,10,11])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 13 (UKTree.kl [(20,[10,5,4,3,2,1,0,7,6,15,14,13,12,11]),(22,[12,1,2,3,4,5,6,15,0,7,8,9,10,11])] (UKTree.sz)) (UKTree.br 16 (UKTree.kl [(20,[10,5,4,3,2,1,0,15,14,7,8,13,12,11]),(22,[12,1,2,3,4,5,6,7,14,13,8,9,10,11]),(23,[12,3,4,5,6,7,0,15,14,13,8,9,10,11])] (UKTree.sz)) (UKTree.sz)))))) (UKTree.br 6 (UKTree.kl [(13,[6,15,0,1,2,3,4,9,10,11,12,13,14,7]),(16,[8,13,12,11,10,9,4,3,2,1,0,15,14,7]),(17,[8,15,0,1,2,3,4,9,10,11,12,13,14,7]),(23,[12,3,2,1,0,15,14,7,6,5,4,9,10,11])] (UKTree.sz)) (UKTree.br 7 (UKTree.br 10 (UKTree.kl [(19,[10,3,2,1,6,5,4,11,12,13,14,7,8,9]),(20,[10,5,4,11,12,13,14,15,0,1,6,7,8,9]),(23,[12,3,2,1,6,5,4,11,10,9,8,7,14,13])] (UKTree.sz)) (UKTree.br 13 (UKTree.kl [(16,[8,13,14,7,6,15,0,1,2,3,4,11,10,9]),(20,[10,5,4,3,2,1,0,15,6,7,14,13,12,11]),(22,[12,1,0,15,6,5,4,11,10,9,8,7,14,13]),(29,[14,9,8,7,6,15,0,1,2,3,4,11,12,13])] (UKTree.sz)) (UKTree.br 16 (UKTree.kl [(19,[10,3,2,1,0,15,14,13,8,7,6,5,4,11]),(20,[10,5,4,3,2,1,0,15,14,7,8,13,12,11]),(22,[12,1,0,15,14,7,6,5,4,11,10,9,8,13]),(23,[12,3,2,1,0,15,14,13,8,7,6,5,4,11])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 10 (UKTree.kl [(23,[12,3,4,5,6,1,0,15,14,7,8,9,10,11])] (UKTree.br 13 (UKTree.kl [(20,[10,5,4,3,2,1,0,15,6,7,14,13,12,11]),(22,[12,1,2,3,4,5,6,15,14,7,8,9,10,11])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 13 (UKTree.kl [(20,[10,5,4,3,2,1,0,15,6,7,14,13,12,11]),(22,[12,1,2,3,4,5,6,15,14,7,8,9,10,11])] (UKTree.sz)) (UKTree.sz))))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r_r_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [28] [0,1,6,7,10,13,16,17,19,20,22,23,29] uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r_r_r_r = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r_r_r : UKTree := UKTree.br 26 uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r_r_r_l uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r_r_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [28] [0,1,6,7,10,13,16,17,19,20,22,23,26,29] uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r_r_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r_r_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,1,6,7,10,13,16,17,19,20,22,23,26,29] : List ℕ).filter fun u => u != 26 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 26 u)) = [1,6,7,10,16,17,19,20,23,29] := by decide
  have h2 : (([0,1,6,7,10,13,16,17,19,20,22,23,26,29] : List ℕ).filter fun u => u != 26) = [0,1,6,7,10,13,16,17,19,20,22,23,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r_r_r_l, ok_uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r_r_r_r⟩
private def uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r_r : UKTree := UKTree.br 9 uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r_r_l uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [28] [0,1,6,7,9,10,13,16,17,19,20,22,23,26,29] uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,1,6,7,9,10,13,16,17,19,20,22,23,26,29] : List ℕ).filter fun u => u != 9 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 9 u)) = [0,6,7,13,16,17,19,20,22,26,29] := by decide
  have h2 : (([0,1,6,7,9,10,13,16,17,19,20,22,23,26,29] : List ℕ).filter fun u => u != 9) = [0,1,6,7,10,13,16,17,19,20,22,23,26,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r_r_l, ok_uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r_r_r⟩
private def uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r : UKTree := UKTree.br 3 uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r_l uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [28] [0,1,3,6,7,9,10,13,16,17,19,20,22,23,26,29] uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,1,3,6,7,9,10,13,16,17,19,20,22,23,26,29] : List ℕ).filter fun u => u != 3 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 3 u)) = [0,1,6,7,9,10,13,16,19,20,22,26] := by decide
  have h2 : (([0,1,3,6,7,9,10,13,16,17,19,20,22,23,26,29] : List ℕ).filter fun u => u != 3) = [0,1,6,7,9,10,13,16,17,19,20,22,23,26,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r_l, ok_uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r_r⟩
private def uk_tree_sv_7_1_2_r_r_r_l_r_r_r : UKTree := UKTree.br 25 uk_tree_sv_7_1_2_r_r_r_l_r_r_r_l uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_l_r_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [28] [0,1,3,6,7,9,10,13,16,17,19,20,22,23,25,26,29] uk_tree_sv_7_1_2_r_r_r_l_r_r_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_l_r_r_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,1,3,6,7,9,10,13,16,17,19,20,22,23,25,26,29] : List ℕ).filter fun u => u != 25 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 25 u)) = [0,1,3,6,9,10,13,16,19,22,23,26] := by decide
  have h2 : (([0,1,3,6,7,9,10,13,16,17,19,20,22,23,25,26,29] : List ℕ).filter fun u => u != 25) = [0,1,3,6,7,9,10,13,16,17,19,20,22,23,26,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_l_r_r_r_l, ok_uk_tree_sv_7_1_2_r_r_r_l_r_r_r_r⟩
private def uk_tree_sv_7_1_2_r_r_r_l_r_r : UKTree := UKTree.br 15 uk_tree_sv_7_1_2_r_r_r_l_r_r_l uk_tree_sv_7_1_2_r_r_r_l_r_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_l_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [28] [0,1,3,6,7,9,10,13,15,16,17,19,20,22,23,25,26,29] uk_tree_sv_7_1_2_r_r_r_l_r_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_l_r_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,1,3,6,7,9,10,13,15,16,17,19,20,22,23,25,26,29] : List ℕ).filter fun u => u != 15 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 15 u)) = [0,3,6,9,13,16,17,19,22,23,25,26,29] := by decide
  have h2 : (([0,1,3,6,7,9,10,13,15,16,17,19,20,22,23,25,26,29] : List ℕ).filter fun u => u != 15) = [0,1,3,6,7,9,10,13,16,17,19,20,22,23,25,26,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_l_r_r_l, ok_uk_tree_sv_7_1_2_r_r_r_l_r_r_r⟩
private def uk_tree_sv_7_1_2_r_r_r_l_r : UKTree := UKTree.br 27 uk_tree_sv_7_1_2_r_r_r_l_r_l uk_tree_sv_7_1_2_r_r_r_l_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_l_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [28] [0,1,3,6,7,9,10,13,15,16,17,19,20,22,23,25,26,27,29] uk_tree_sv_7_1_2_r_r_r_l_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_l_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,1,3,6,7,9,10,13,15,16,17,19,20,22,23,25,26,27,29] : List ℕ).filter fun u => u != 27 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 27 u)) = [0,3,6,9,13,15,16,19,20,22,25,26,29] := by decide
  have h2 : (([0,1,3,6,7,9,10,13,15,16,17,19,20,22,23,25,26,27,29] : List ℕ).filter fun u => u != 27) = [0,1,3,6,7,9,10,13,15,16,17,19,20,22,23,25,26,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_l_r_l, ok_uk_tree_sv_7_1_2_r_r_r_l_r_r⟩
private def uk_tree_sv_7_1_2_r_r_r_l : UKTree := UKTree.br 18 uk_tree_sv_7_1_2_r_r_r_l_l uk_tree_sv_7_1_2_r_r_r_l_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [28] [0,1,3,6,7,9,10,13,15,16,17,18,19,20,22,23,25,26,27,29] uk_tree_sv_7_1_2_r_r_r_l = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_l checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,1,3,6,7,9,10,13,15,16,17,18,19,20,22,23,25,26,27,29] : List ℕ).filter fun u => u != 18 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 18 u)) = [0,3,6,9,10,13,15,16,19,20,22,25,26,27] := by decide
  have h2 : (([0,1,3,6,7,9,10,13,15,16,17,18,19,20,22,23,25,26,27,29] : List ℕ).filter fun u => u != 18) = [0,1,3,6,7,9,10,13,15,16,17,19,20,22,23,25,26,27,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_l_l, ok_uk_tree_sv_7_1_2_r_r_r_l_r⟩
private def uk_tree_sv_7_1_2_r_r_r_r_l_l : UKTree := UKTree.kl [(6,[4,9,8,7,6,15,14,13,12,11,10,1,2,3]),(25,[12,7,8,9,10,1,2,3,4,5,6,15,14,13])] (UKTree.br 10 (UKTree.br 11 (UKTree.cl [[0],[3],[20],[21,22]]) (UKTree.br 21 (UKTree.sz) (UKTree.br 0 (UKTree.kl [(16,[8,13,12,11,10,1,2,3,4,5,0,15,6,7]),(22,[12,1,2,3,4,5,0,15,6,7,8,9,10,11])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 11 (UKTree.kl [(9,[4,15,14,13,12,11,6,7,8,9,10,1,2,3]),(15,[8,3,4,5,6,11,12,13,14,15,0,1,10,9]),(27,[14,5,4,3,2,1,10,9,8,7,6,11,12,13])] (UKTree.sz)) (UKTree.br 21 (UKTree.br 15 (UKTree.kl [(0,[0,5,4,3,8,7,6,15,14,13,12,11,10,1]),(3,[0,11,12,13,14,15,6,5,4,3,8,9,10,1]),(9,[4,15,14,13,12,11,10,1,2,3,8,7,6,5]),(27,[14,5,4,3,8,7,6,15,0,1,10,11,12,13])] (UKTree.sz)) (UKTree.br 0 (UKTree.br 3 (UKTree.kl [(9,[4,15,14,13,12,11,0,1,10,9,8,7,6,5]),(19,[10,3,2,1,0,11,12,13,14,15,6,7,8,9]),(27,[14,5,4,3,2,1,0,11,10,9,8,7,6,15])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz))) (UKTree.br 15 (UKTree.kl [(0,[0,5,4,3,8,7,6,15,14,13,12,11,10,1]),(3,[0,11,12,13,14,15,6,5,4,3,8,9,10,1]),(9,[4,15,14,13,12,11,10,1,2,3,8,7,6,5]),(27,[14,5,4,3,8,7,6,15,0,1,10,11,12,13])] (UKTree.sz)) (UKTree.br 0 (UKTree.kl [(16,[8,13,12,11,10,1,2,3,4,5,0,15,6,7]),(22,[12,1,2,3,4,5,0,15,6,7,8,9,10,11])] (UKTree.sz)) (UKTree.br 3 (UKTree.kl [(9,[4,15,14,13,12,11,0,1,10,9,8,7,6,5]),(16,[8,13,12,11,0,15,6,5,4,3,2,1,10,9]),(19,[10,3,2,1,0,11,12,13,14,15,6,7,8,9]),(27,[14,5,4,3,2,1,0,11,10,9,8,7,6,15])] (UKTree.sz)) (UKTree.sz)))))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_l_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [18,13] [0,3,6,9,10,11,15,16,19,20,21,22,25,27] uk_tree_sv_7_1_2_r_r_r_r_l_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_r_l_r_l : UKTree := UKTree.kl [(3,[0,11,10,9,8,7,6,15,14,5,4,3,2,1]),(6,[4,9,10,11,12,13,14,5,6,15,0,1,2,3]),(15,[8,3,2,1,0,15,6,5,14,13,12,11,10,9]),(22,[12,1,2,3,4,5,14,15,6,7,8,9,10,11])] (UKTree.cl [[0],[9],[11,19],[16,21],[20,25],[29]])
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_l_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [27,13] [0,3,6,9,11,15,16,19,20,21,22,25,29] uk_tree_sv_7_1_2_r_r_r_r_l_r_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_r_l_r_r_l : UKTree := UKTree.kl [(0,[0,5,6,15,14,13,12,11,10,9,8,3,2,1])] (UKTree.br 3 (UKTree.kl [(6,[4,9,8,3,2,1,0,11,12,13,14,15,6,5]),(9,[4,15,14,13,12,11,0,1,2,3,8,7,6,5]),(16,[8,13,14,15,6,5,4,3,2,1,0,11,10,9]),(19,[10,3,2,1,0,11,12,13,14,15,6,7,8,9]),(22,[12,1,0,11,10,9,8,3,4,5,6,15,14,13]),(25,[12,7,6,5,4,3,8,9,10,11,0,15,14,13])] (UKTree.sz)) (UKTree.br 11 (UKTree.cl [[9,23],[17,25],[29],[21,22]]) (UKTree.br 21 (UKTree.cl [[6],[19],[9,23],[17,25],[29]]) (UKTree.br 25 (UKTree.cl [[6],[16],[19],[22],[9,23]]) (UKTree.br 9 (UKTree.br 6 (UKTree.kl [(16,[8,13,12,11,10,9,4,3,2,1,0,15,6,7])] (UKTree.sz)) (UKTree.sz)) (UKTree.br 6 (UKTree.kl [(16,[8,13,12,11,10,9,4,3,2,1,0,15,6,7])] (UKTree.sz)) (UKTree.sz)))))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_l_r_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [15,13] [0,3,6,9,11,16,17,19,21,22,23,25,29] uk_tree_sv_7_1_2_r_r_r_r_l_r_r_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r_l : UKTree := UKTree.br 9 (UKTree.kl [(3,[0,11,10,9,8,7,12,13,14,15,4,3,2,1])] (UKTree.cl [[0],[6,11],[19],[16,21],[22]])) (UKTree.br 11 (UKTree.cl [[0],[1],[10],[3,23],[21,22]]) (UKTree.br 21 (UKTree.kl [(3,[0,11,10,15,14,13,12,7,6,5,4,3,2,1])] (UKTree.br 0 (UKTree.kl [(6,[4,9,8,7,12,11,10,15,6,5,0,1,2,3]),(19,[10,3,2,1,0,5,6,15,14,13,12,7,8,9]),(23,[12,3,2,1,0,5,6,7,8,9,10,15,14,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 3 (UKTree.kl [(6,[4,9,8,7,6,15,14,13,12,11,0,1,2,3]),(16,[8,13,12,7,6,5,4,3,2,1,0,11,10,9]),(19,[10,3,2,1,0,11,12,13,14,15,6,7,8,9]),(22,[12,1,2,3,4,5,6,15,0,11,10,9,8,7])] (UKTree.sz)) (UKTree.br 0 (UKTree.kl [(6,[4,9,8,7,12,13,14,15,6,5,0,1,2,3]),(19,[10,3,2,1,0,5,6,15,14,13,12,7,8,9]),(22,[12,1,2,3,4,5,0,15,6,7,8,9,10,11])] (UKTree.sz)) (UKTree.br 1 (UKTree.kl [(6,[4,9,10,11,12,13,14,15,6,7,0,1,2,3]),(22,[12,1,2,3,4,5,6,15,0,7,8,9,10,11])] (UKTree.sz)) (UKTree.sz))))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [25,13] [0,1,3,6,9,10,11,16,19,21,22,23] uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r_r_l : UKTree := UKTree.kl [(6,[4,9,8,7,6,15,14,13,12,11,0,1,2,3]),(16,[8,13,14,15,6,5,4,3,2,1,0,11,10,9]),(19,[10,3,2,1,0,11,12,13,14,15,6,7,8,9])] (UKTree.br 9 (UKTree.cl [[0],[7],[11],[20],[21,22]]) (UKTree.br 21 (UKTree.br 0 (UKTree.br 1 (UKTree.kl [(7,[4,11,12,13,14,15,10,9,8,7,0,1,2,3]),(20,[10,5,4,3,2,1,0,7,6,15,14,13,12,11])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz)) (UKTree.br 0 (UKTree.kl [(22,[12,1,2,3,4,5,0,15,6,7,8,9,10,11])] (UKTree.sz)) (UKTree.sz))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [3,13] [0,1,6,7,9,10,11,16,19,20,21,22] uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r_r_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r_r_r_l : UKTree := UKTree.br 11 (UKTree.br 21 (UKTree.kl [(29,[14,9,10,15,0,1,2,3,4,5,6,11,12,13])] (UKTree.sz)) (UKTree.br 0 (UKTree.kl [(22,[12,1,2,3,4,5,0,15,6,7,8,9,10,11])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 21 (UKTree.br 0 (UKTree.kl [(6,[4,9,10,11,12,13,14,15,6,5,0,1,2,3])] (UKTree.br 7 (UKTree.kl [(17,[8,15,14,13,12,11,4,3,2,1,0,5,6,7]),(19,[10,3,4,11,12,13,14,15,0,5,6,7,8,9]),(29,[14,9,8,7,6,5,0,1,2,3,4,11,10,15])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 6 (UKTree.br 7 (UKTree.kl [(29,[14,9,8,7,6,15,0,1,2,3,4,11,12,13])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz))) (UKTree.br 0 (UKTree.kl [(6,[4,9,10,11,12,13,14,15,6,5,0,1,2,3]),(22,[12,1,2,3,4,5,0,15,6,7,8,9,10,11])] (UKTree.br 7 (UKTree.kl [(16,[8,13,14,15,6,5,0,1,2,3,4,11,10,9]),(17,[8,15,14,13,12,11,4,3,2,1,0,5,6,7]),(19,[10,3,4,11,12,13,14,15,0,5,6,7,8,9]),(29,[14,9,8,7,6,5,0,1,2,3,4,11,12,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 6 (UKTree.kl [(16,[8,13,12,11,10,9,4,3,2,1,0,15,6,7])] (UKTree.br 7 (UKTree.kl [(22,[12,1,2,3,4,11,10,9,8,7,6,15,14,13]),(29,[14,9,8,7,6,15,0,1,2,3,4,11,12,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 7 (UKTree.kl [(22,[12,1,2,3,4,11,10,9,8,7,6,15,14,13]),(29,[14,9,8,7,6,15,0,1,2,3,4,11,12,13])] (UKTree.sz)) (UKTree.sz)))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r_r_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [9,13] [0,6,7,11,16,17,19,20,21,22,29] uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r_r_r_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r_r_r_r : UKTree := UKTree.br 11 (UKTree.br 21 (UKTree.kl [(29,[14,9,10,15,0,1,2,3,4,5,6,11,12,13])] (UKTree.br 0 (UKTree.kl [(23,[12,3,2,1,0,5,6,7,8,9,10,15,14,13])] (UKTree.br 1 (UKTree.kl [(7,[4,11,12,13,14,15,10,9,8,7,0,1,2,3]),(17,[8,15,14,13,12,11,6,5,4,3,2,1,0,7]),(20,[10,5,4,3,2,1,0,7,6,11,12,13,14,15])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 1 (UKTree.kl [(7,[4,11,12,13,14,15,10,9,8,7,0,1,2,3]),(17,[8,15,14,13,12,11,6,5,4,3,2,1,0,7]),(20,[10,5,4,3,2,1,0,7,6,11,12,13,14,15]),(23,[12,3,2,1,0,7,8,9,10,11,6,15,14,13])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 0 (UKTree.kl [(22,[12,1,2,3,4,5,0,15,6,7,8,9,10,11])] (UKTree.br 1 (UKTree.kl [(17,[8,15,14,13,12,11,6,5,4,3,2,1,0,7]),(20,[10,5,4,3,2,1,0,7,6,15,14,13,12,11]),(23,[12,3,2,1,0,7,8,9,10,11,6,15,14,13]),(29,[14,9,8,7,0,1,2,3,4,5,6,11,12,13])] (UKTree.sz)) (UKTree.br 7 (UKTree.kl [(17,[8,15,14,13,12,11,4,3,2,1,0,5,6,7]),(23,[12,3,4,11,10,9,8,7,6,5,0,15,14,13]),(29,[14,9,8,7,6,5,0,1,2,3,4,11,12,13])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 1 (UKTree.kl [(17,[8,15,14,13,12,11,6,5,4,3,2,1,0,7]),(20,[10,5,4,3,2,1,0,7,6,15,14,13,12,11]),(22,[12,1,2,3,4,5,6,15,0,7,8,9,10,11]),(23,[12,3,2,1,0,7,8,9,10,11,6,15,14,13]),(29,[14,9,8,7,0,1,2,3,4,5,6,11,12,13])] (UKTree.sz)) (UKTree.br 7 (UKTree.kl [(22,[12,1,2,3,4,11,10,9,8,7,6,15,14,13]),(29,[14,9,8,7,6,15,0,1,2,3,4,11,12,13])] (UKTree.sz)) (UKTree.sz))))) (UKTree.br 21 (UKTree.br 0 (UKTree.kl [(6,[4,9,10,11,12,13,14,15,6,5,0,1,2,3]),(23,[12,3,2,1,0,5,6,7,8,9,10,15,14,13])] (UKTree.br 1 (UKTree.kl [(7,[4,11,12,13,14,15,10,9,8,7,0,1,2,3]),(20,[10,5,4,3,2,1,0,7,6,15,14,13,12,11])] (UKTree.sz)) (UKTree.br 7 (UKTree.kl [(10,[6,1,0,5,4,11,12,13,14,15,10,9,8,7]),(17,[8,15,14,13,12,11,4,3,2,1,0,5,6,7]),(19,[10,3,4,11,12,13,14,15,0,5,6,7,8,9]),(29,[14,9,8,7,6,5,0,1,2,3,4,11,10,15])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 1 (UKTree.kl [(6,[4,9,10,11,12,13,14,15,6,7,0,1,2,3]),(7,[4,11,12,13,14,15,10,9,8,7,0,1,2,3]),(20,[10,5,4,3,2,1,0,7,6,15,14,13,12,11])] (UKTree.sz)) (UKTree.br 6 (UKTree.br 7 (UKTree.kl [(10,[6,1,2,3,4,11,12,13,14,15,10,9,8,7]),(23,[12,3,2,1,0,15,10,9,8,7,6,5,4,11]),(29,[14,9,8,7,6,15,0,1,2,3,4,11,12,13])] (UKTree.sz)) (UKTree.br 10 (UKTree.kl [(17,[8,15,14,13,12,11,10,9,4,3,2,1,6,7]),(19,[10,3,4,9,8,7,6,1,0,15,14,13,12,11]),(20,[10,5,4,9,8,7,6,1,0,15,14,13,12,11])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 7 (UKTree.kl [(10,[6,1,2,3,4,11,12,13,14,15,10,9,8,7]),(23,[12,3,2,1,0,15,10,9,8,7,6,5,4,11]),(29,[14,9,8,7,6,15,0,1,2,3,4,11,12,13])] (UKTree.sz)) (UKTree.sz))))) (UKTree.br 0 (UKTree.kl [(6,[4,9,10,11,12,13,14,15,6,5,0,1,2,3]),(22,[12,1,2,3,4,5,0,15,6,7,8,9,10,11])] (UKTree.br 1 (UKTree.kl [(20,[10,5,4,3,2,1,0,7,6,15,14,13,12,11])] (UKTree.br 7 (UKTree.kl [(16,[8,13,14,15,6,5,0,1,2,3,4,11,10,9]),(17,[8,15,14,13,12,11,4,3,2,1,0,5,6,7]),(19,[10,3,4,11,12,13,14,15,0,5,6,7,8,9]),(23,[12,3,4,11,10,9,8,7,0,5,6,15,14,13]),(29,[14,9,8,7,6,5,0,1,2,3,4,11,12,13])] (UKTree.sz)) (UKTree.br 10 (UKTree.br 16 (UKTree.kl [(23,[12,3,2,1,0,5,6,15,14,13,8,9,10,11])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz)))) (UKTree.br 7 (UKTree.kl [(16,[8,13,14,15,6,5,0,1,2,3,4,11,10,9]),(17,[8,15,14,13,12,11,4,3,2,1,0,5,6,7]),(19,[10,3,4,11,12,13,14,15,0,5,6,7,8,9]),(23,[12,3,4,11,10,9,8,7,6,5,0,15,14,13]),(29,[14,9,8,7,6,5,0,1,2,3,4,11,12,13])] (UKTree.sz)) (UKTree.br 10 (UKTree.br 16 (UKTree.kl [(20,[10,5,4,3,2,1,0,15,6,7,8,13,12,11]),(23,[12,3,2,1,0,5,6,15,14,13,8,9,10,11])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz))))) (UKTree.br 1 (UKTree.kl [(6,[4,9,10,11,12,13,14,15,6,7,0,1,2,3]),(20,[10,5,4,3,2,1,0,7,6,15,14,13,12,11]),(22,[12,1,2,3,4,5,6,15,0,7,8,9,10,11])] (UKTree.br 7 (UKTree.kl [(16,[8,13,14,15,6,7,0,1,2,3,4,11,10,9]),(29,[14,9,8,7,6,15,0,1,2,3,4,11,12,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 6 (UKTree.kl [(16,[8,13,12,11,10,9,4,3,2,1,0,15,6,7])] (UKTree.br 7 (UKTree.kl [(22,[12,1,2,3,4,11,10,9,8,7,6,15,14,13]),(29,[14,9,8,7,6,15,0,1,2,3,4,11,12,13])] (UKTree.sz)) (UKTree.br 10 (UKTree.kl [(17,[8,15,14,13,12,11,10,9,4,3,2,1,6,7]),(19,[10,3,4,9,8,7,6,1,0,15,14,13,12,11]),(20,[10,5,4,9,8,7,6,1,0,15,14,13,12,11])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 7 (UKTree.kl [(22,[12,1,2,3,4,11,10,9,8,7,6,15,14,13]),(29,[14,9,8,7,6,15,0,1,2,3,4,11,12,13])] (UKTree.sz)) (UKTree.br 10 (UKTree.br 16 (UKTree.kl [(20,[10,5,4,3,2,1,0,15,6,7,8,13,12,11]),(22,[12,1,2,3,4,5,6,15,14,13,8,9,10,11]),(23,[12,3,4,5,6,1,0,15,14,13,8,9,10,11])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz)))))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r_r_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [13] [0,1,6,7,10,11,16,17,19,20,21,22,23,29] uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r_r_r_r = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r_r_r : UKTree := UKTree.br 9 uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r_r_r_l uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r_r_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [13] [0,1,6,7,9,10,11,16,17,19,20,21,22,23,29] uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r_r_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r_r_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,1,6,7,9,10,11,16,17,19,20,21,22,23,29] : List ℕ).filter fun u => u != 9 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 9 u)) = [0,6,7,11,16,17,19,20,21,22,29] := by decide
  have h2 : (([0,1,6,7,9,10,11,16,17,19,20,21,22,23,29] : List ℕ).filter fun u => u != 9) = [0,1,6,7,10,11,16,17,19,20,21,22,23,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r_r_r_l, ok_uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r_r_r_r⟩
private def uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r_r : UKTree := UKTree.br 3 uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r_r_l uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [13] [0,1,3,6,7,9,10,11,16,17,19,20,21,22,23,29] uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,1,3,6,7,9,10,11,16,17,19,20,21,22,23,29] : List ℕ).filter fun u => u != 3 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 3 u)) = [0,1,6,7,9,10,11,16,19,20,21,22] := by decide
  have h2 : (([0,1,3,6,7,9,10,11,16,17,19,20,21,22,23,29] : List ℕ).filter fun u => u != 3) = [0,1,6,7,9,10,11,16,17,19,20,21,22,23,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r_r_l, ok_uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r_r_r⟩
private def uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r : UKTree := UKTree.br 25 uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r_l uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [13] [0,1,3,6,7,9,10,11,16,17,19,20,21,22,23,25,29] uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,1,3,6,7,9,10,11,16,17,19,20,21,22,23,25,29] : List ℕ).filter fun u => u != 25 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 25 u)) = [0,1,3,6,9,10,11,16,19,21,22,23] := by decide
  have h2 : (([0,1,3,6,7,9,10,11,16,17,19,20,21,22,23,25,29] : List ℕ).filter fun u => u != 25) = [0,1,3,6,7,9,10,11,16,17,19,20,21,22,23,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r_l, ok_uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r_r⟩
private def uk_tree_sv_7_1_2_r_r_r_r_l_r_r : UKTree := UKTree.br 15 uk_tree_sv_7_1_2_r_r_r_r_l_r_r_l uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_l_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [13] [0,1,3,6,7,9,10,11,15,16,17,19,20,21,22,23,25,29] uk_tree_sv_7_1_2_r_r_r_r_l_r_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_r_l_r_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,1,3,6,7,9,10,11,15,16,17,19,20,21,22,23,25,29] : List ℕ).filter fun u => u != 15 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 15 u)) = [0,3,6,9,11,16,17,19,21,22,23,25,29] := by decide
  have h2 : (([0,1,3,6,7,9,10,11,15,16,17,19,20,21,22,23,25,29] : List ℕ).filter fun u => u != 15) = [0,1,3,6,7,9,10,11,16,17,19,20,21,22,23,25,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_r_l_r_r_l, ok_uk_tree_sv_7_1_2_r_r_r_r_l_r_r_r⟩
private def uk_tree_sv_7_1_2_r_r_r_r_l_r : UKTree := UKTree.br 27 uk_tree_sv_7_1_2_r_r_r_r_l_r_l uk_tree_sv_7_1_2_r_r_r_r_l_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_l_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [13] [0,1,3,6,7,9,10,11,15,16,17,19,20,21,22,23,25,27,29] uk_tree_sv_7_1_2_r_r_r_r_l_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_r_l_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,1,3,6,7,9,10,11,15,16,17,19,20,21,22,23,25,27,29] : List ℕ).filter fun u => u != 27 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 27 u)) = [0,3,6,9,11,15,16,19,20,21,22,25,29] := by decide
  have h2 : (([0,1,3,6,7,9,10,11,15,16,17,19,20,21,22,23,25,27,29] : List ℕ).filter fun u => u != 27) = [0,1,3,6,7,9,10,11,15,16,17,19,20,21,22,23,25,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_r_l_r_l, ok_uk_tree_sv_7_1_2_r_r_r_r_l_r_r⟩
private def uk_tree_sv_7_1_2_r_r_r_r_l : UKTree := UKTree.br 18 uk_tree_sv_7_1_2_r_r_r_r_l_l uk_tree_sv_7_1_2_r_r_r_r_l_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [13] [0,1,3,6,7,9,10,11,15,16,17,18,19,20,21,22,23,25,27,29] uk_tree_sv_7_1_2_r_r_r_r_l = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_r_l checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,1,3,6,7,9,10,11,15,16,17,18,19,20,21,22,23,25,27,29] : List ℕ).filter fun u => u != 18 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 18 u)) = [0,3,6,9,10,11,15,16,19,20,21,22,25,27] := by decide
  have h2 : (([0,1,3,6,7,9,10,11,15,16,17,18,19,20,21,22,23,25,27,29] : List ℕ).filter fun u => u != 18) = [0,1,3,6,7,9,10,11,15,16,17,19,20,21,22,23,25,27,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_r_l_l, ok_uk_tree_sv_7_1_2_r_r_r_r_l_r⟩
private def uk_tree_sv_7_1_2_r_r_r_r_r_l_l : UKTree := UKTree.br 10 (UKTree.kl [(6,[4,9,8,7,6,1,0,15,14,13,12,11,10,3]),(25,[12,7,8,9,10,3,4,5,6,1,0,15,14,13])] (UKTree.cl [[3],[20],[0,26],[16,21],[22]])) (UKTree.br 20 (UKTree.br 21 (UKTree.br 0 (UKTree.kl [(6,[4,9,8,7,6,5,0,15,14,13,12,11,10,3])] (UKTree.sz)) (UKTree.br 3 (UKTree.kl [(9,[4,15,14,13,12,11,0,1,10,9,8,7,6,5]),(26,[14,3,4,5,6,7,8,9,10,1,0,11,12,13]),(27,[14,5,6,7,8,9,10,3,2,1,0,11,12,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 26 (UKTree.kl [(3,[0,11,12,13,14,3,4,5,6,7,8,9,10,1]),(16,[8,13,12,11,10,1,0,15,14,3,4,5,6,7])] (UKTree.sz)) (UKTree.br 0 (UKTree.kl [(6,[4,9,8,7,6,5,0,15,14,13,12,11,10,3]),(22,[12,1,2,3,10,9,8,7,6,5,0,15,14,13])] (UKTree.sz)) (UKTree.br 3 (UKTree.kl [(9,[4,15,14,13,12,11,0,1,10,9,8,7,6,5]),(16,[8,13,14,15,0,11,10,1,2,3,4,5,6,7]),(27,[14,5,6,7,8,9,10,3,2,1,0,11,12,13])] (UKTree.sz)) (UKTree.sz))))) (UKTree.br 21 (UKTree.br 0 (UKTree.kl [(6,[4,9,8,7,6,5,0,15,14,13,12,11,10,3]),(15,[8,3,2,1,10,11,12,13,14,15,0,5,6,7]),(25,[12,7,8,9,10,1,2,3,4,5,0,15,14,13])] (UKTree.sz)) (UKTree.br 3 (UKTree.kl [(9,[4,15,14,13,12,11,0,1,10,9,8,7,6,5]),(25,[12,7,6,5,4,3,2,1,0,11,10,15,14,13]),(26,[14,3,4,5,6,7,8,9,10,1,0,11,12,13]),(27,[14,5,6,7,8,9,10,3,2,1,0,11,12,13])] (UKTree.sz)) (UKTree.br 6 (UKTree.kl [(25,[12,7,6,5,4,9,10,3,2,1,0,15,14,13]),(27,[14,5,6,7,8,9,4,3,2,1,10,11,12,13])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 26 (UKTree.kl [(3,[0,11,12,13,14,3,4,5,6,7,8,9,10,1]),(16,[8,13,12,11,10,1,0,15,14,3,4,5,6,7])] (UKTree.sz)) (UKTree.br 0 (UKTree.kl [(6,[4,9,8,7,6,5,0,15,14,13,12,11,10,3]),(15,[8,3,2,1,10,11,12,13,14,15,0,5,6,7]),(22,[12,1,2,3,10,9,8,7,6,5,0,15,14,13]),(25,[12,7,8,9,10,1,2,3,4,5,0,15,14,13])] (UKTree.sz)) (UKTree.br 3 (UKTree.kl [(9,[4,15,14,13,12,11,0,1,10,9,8,7,6,5]),(16,[8,13,14,15,0,11,10,1,2,3,4,5,6,7]),(25,[12,7,6,5,4,3,2,1,10,11,0,15,14,13]),(27,[14,5,6,7,8,9,10,3,2,1,0,11,12,13])] (UKTree.sz)) (UKTree.br 6 (UKTree.kl [(16,[8,13,14,15,0,1,2,3,10,9,4,5,6,7]),(25,[12,7,6,5,4,9,10,3,2,1,0,15,14,13]),(27,[14,5,6,7,8,9,4,3,2,1,10,11,12,13])] (UKTree.sz)) (UKTree.sz)))))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_l_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [19,18] [0,3,6,9,10,15,16,20,21,22,25,26,27] uk_tree_sv_7_1_2_r_r_r_r_r_l_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_r_r_l_r_l : UKTree := UKTree.kl [(3,[0,11,10,1,2,3,4,5,6,7,8,13,14,15]),(26,[14,3,4,5,6,7,8,13,12,11,10,1,0,15])] (UKTree.br 10 (UKTree.cl [[6,14],[0,8],[22],[20,25]]) (UKTree.br 0 (UKTree.kl [(6,[4,9,10,11,12,13,8,7,6,5,0,1,2,3]),(9,[4,15,0,5,6,7,8,13,12,11,10,1,2,3]),(15,[8,3,2,1,10,11,12,13,14,15,0,5,6,7]),(22,[12,1,2,3,4,5,0,15,14,13,8,9,10,11]),(25,[12,7,8,9,10,1,2,3,4,5,0,15,14,13])] (UKTree.sz)) (UKTree.cl [[9],[27],[6,14],[8,22],[15,20],[25]])))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_l_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [16,18] [0,3,6,8,9,10,14,15,20,22,25,26,27] uk_tree_sv_7_1_2_r_r_r_r_r_l_r_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_r_r_l_r_r_l : UKTree := UKTree.br 6 (UKTree.kl [(0,[0,5,6,7,8,9,4,3,2,1,12,13,14,15]),(27,[14,5,6,7,8,9,4,3,2,1,10,11,12,13])] (UKTree.cl [[3],[9,10],[15,20],[25]])) (UKTree.br 10 (UKTree.cl [[3],[11],[24],[0,14],[20,25]]) (UKTree.br 20 (UKTree.br 0 (UKTree.kl [(9,[4,15,0,5,6,7,8,9,10,11,12,1,2,3])] (UKTree.sz)) (UKTree.br 3 (UKTree.kl [(9,[4,15,14,13,12,1,0,11,10,9,8,7,6,5])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 0 (UKTree.kl [(9,[4,15,0,5,6,7,8,9,10,11,12,1,2,3]),(15,[8,3,2,1,10,11,12,13,14,15,0,5,6,7]),(25,[12,7,8,9,10,1,2,3,4,5,0,15,14,13])] (UKTree.sz)) (UKTree.br 3 (UKTree.kl [(9,[4,15,14,13,12,1,0,11,10,9,8,7,6,5]),(25,[12,7,6,5,4,3,2,1,10,11,0,15,14,13])] (UKTree.sz)) (UKTree.br 9 (UKTree.kl [(11,[6,11,12,13,14,15,4,3,2,1,10,9,8,7]),(15,[8,3,2,1,10,11,12,13,14,15,4,5,6,7]),(24,[12,5,6,7,8,9,10,1,2,3,4,15,14,13]),(27,[14,5,6,7,8,9,10,11,12,1,2,3,4,15])] (UKTree.sz)) (UKTree.sz))))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_l_r_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [22,18] [0,3,6,9,10,11,14,15,20,24,25,27] uk_tree_sv_7_1_2_r_r_r_r_r_l_r_r_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_r_r_l_r_r_r_l : UKTree := UKTree.kl [(15,[8,3,2,1,10,11,12,13,14,15,0,5,6,7]),(25,[12,7,8,9,10,1,2,3,4,5,0,15,14,13])] (UKTree.br 6 (UKTree.kl [(9,[4,15,14,13,12,11,10,1,0,5,6,7,8,9]),(10,[6,1,2,3,4,9,10,11,12,13,14,15,0,5]),(27,[14,5,6,7,8,9,4,3,2,1,10,11,12,13])] (UKTree.sz)) (UKTree.br 10 (UKTree.br 2 (UKTree.kl [(11,[6,11,12,13,14,15,0,9,10,1,2,3,4,5]),(24,[12,5,4,3,2,1,6,7,8,9,0,15,14,13])] (UKTree.sz)) (UKTree.sz)) (UKTree.br 2 (UKTree.kl [(9,[4,15,14,13,12,11,10,1,0,9,8,7,6,5]),(11,[6,11,12,13,14,15,0,9,10,1,2,3,4,5])] (UKTree.sz)) (UKTree.br 3 (UKTree.kl [(9,[4,15,14,13,12,11,0,1,10,9,8,7,6,5])] (UKTree.sz)) (UKTree.sz)))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_l_r_r_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [0,18] [2,3,6,9,10,11,15,20,21,24,25,27] uk_tree_sv_7_1_2_r_r_r_r_r_l_r_r_r_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_r_r_l_r_r_r_r : UKTree := UKTree.br 6 (UKTree.kl [(27,[14,5,6,7,8,9,4,3,2,1,10,11,12,13])] (UKTree.br 10 (UKTree.kl [(20,[10,5,4,9,8,7,6,1,0,15,14,13,12,11])] (UKTree.br 2 (UKTree.kl [(25,[12,7,6,5,4,3,2,1,10,9,0,15,14,13]),(26,[14,3,4,5,6,7,8,9,0,1,10,11,12,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 20 (UKTree.br 2 (UKTree.kl [(8,[4,13,12,11,10,5,6,7,8,9,0,1,2,3]),(9,[4,15,14,13,12,11,10,1,0,9,8,7,6,5]),(26,[14,3,2,1,0,9,8,7,6,5,10,11,12,13])] (UKTree.sz)) (UKTree.sz)) (UKTree.br 2 (UKTree.kl [(9,[4,15,14,13,12,11,10,1,0,9,8,7,6,5]),(25,[12,7,6,5,4,3,2,1,10,9,0,15,14,13]),(26,[14,3,4,5,6,7,8,9,0,1,10,11,12,13])] (UKTree.sz)) (UKTree.br 3 (UKTree.kl [(9,[4,15,14,13,12,11,0,1,10,9,8,7,6,5]),(25,[12,7,6,5,4,3,2,1,10,11,0,15,14,13]),(26,[14,3,4,5,6,7,8,9,10,1,0,11,12,13])] (UKTree.sz)) (UKTree.sz)))))) (UKTree.br 10 (UKTree.br 20 (UKTree.br 2 (UKTree.kl [(8,[4,13,12,11,10,5,6,7,8,9,0,1,2,3]),(11,[6,11,12,13,14,15,0,9,10,1,2,3,4,5]),(14,[8,1,2,3,4,5,10,11,12,13,14,15,0,9]),(24,[12,5,4,3,2,1,6,7,8,9,0,15,14,13]),(26,[14,3,2,1,0,9,8,7,6,5,10,11,12,13])] (UKTree.sz)) (UKTree.br 3 (UKTree.kl [(8,[4,13,14,15,0,11,10,9,8,7,6,1,2,3]),(26,[14,3,4,5,6,7,8,9,10,1,0,11,12,13])] (UKTree.sz)) (UKTree.br 8 (UKTree.kl [(24,[12,5,4,13,14,15,0,1,6,7,8,9,10,11]),(26,[14,3,4,13,12,11,10,9,8,7,6,1,0,15])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 2 (UKTree.kl [(11,[6,11,12,13,14,15,0,9,10,1,2,3,4,5]),(24,[12,5,4,3,2,1,6,7,8,9,0,15,14,13]),(25,[12,7,6,5,4,3,2,1,10,9,0,15,14,13]),(26,[14,3,4,5,6,7,8,9,0,1,10,11,12,13])] (UKTree.sz)) (UKTree.br 3 (UKTree.kl [(8,[4,13,14,15,0,11,10,9,8,7,6,1,2,3]),(25,[12,7,6,5,4,3,2,1,10,11,0,15,14,13]),(26,[14,3,4,5,6,7,8,9,10,1,0,11,12,13])] (UKTree.sz)) (UKTree.br 8 (UKTree.kl [(24,[12,5,4,13,14,15,0,1,6,7,8,9,10,11]),(26,[14,3,4,13,12,11,10,9,8,7,6,1,0,15])] (UKTree.sz)) (UKTree.sz))))) (UKTree.br 20 (UKTree.br 2 (UKTree.kl [(8,[4,13,12,11,10,5,6,7,8,9,0,1,2,3]),(9,[4,15,14,13,12,11,10,1,0,9,8,7,6,5]),(11,[6,11,12,13,14,15,0,9,10,1,2,3,4,5]),(14,[8,1,2,3,4,5,10,11,12,13,14,15,0,9]),(26,[14,3,2,1,0,9,8,7,6,5,10,11,12,13])] (UKTree.sz)) (UKTree.br 3 (UKTree.kl [(9,[4,15,14,13,12,11,0,1,10,9,8,7,6,5]),(26,[14,3,4,5,6,7,8,9,10,1,0,11,12,13])] (UKTree.br 8 (UKTree.kl [(11,[6,11,0,15,14,13,4,3,2,1,10,9,8,7]),(14,[8,1,2,3,4,13,14,15,0,11,10,5,6,7]),(24,[12,5,6,7,8,9,10,11,0,1,2,3,4,13]),(27,[14,5,6,7,8,9,10,11,0,1,2,3,4,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 8 (UKTree.br 9 (UKTree.kl [(11,[6,11,12,13,14,15,4,3,2,1,10,9,8,7]),(14,[8,1,2,3,4,15,14,13,12,11,10,5,6,7]),(24,[12,5,6,7,8,9,10,1,2,3,4,15,14,13])] (UKTree.sz)) (UKTree.br 11 (UKTree.kl [(21,[10,15,0,1,2,3,4,13,12,11,6,7,8,9]),(24,[12,5,4,13,14,15,0,1,10,9,8,7,6,11]),(26,[14,3,4,13,12,11,6,7,8,9,10,1,0,15]),(27,[14,5,4,3,2,1,10,9,8,7,6,11,12,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 9 (UKTree.kl [(11,[6,11,12,13,14,15,4,3,2,1,10,9,8,7]),(14,[8,1,2,3,4,15,14,13,12,11,10,5,6,7]),(24,[12,5,6,7,8,9,10,1,2,3,4,15,14,13])] (UKTree.sz)) (UKTree.sz))))) (UKTree.br 2 (UKTree.kl [(9,[4,15,14,13,12,11,10,1,0,9,8,7,6,5]),(11,[6,11,12,13,14,15,0,9,10,1,2,3,4,5]),(25,[12,7,6,5,4,3,2,1,10,9,0,15,14,13]),(26,[14,3,4,5,6,7,8,9,0,1,10,11,12,13])] (UKTree.br 3 (UKTree.br 8 (UKTree.kl [(15,[8,3,2,1,0,9,10,11,12,13,4,5,6,7]),(24,[12,5,6,7,8,9,0,11,10,1,2,3,4,13]),(27,[14,5,6,7,8,9,0,11,10,1,2,3,4,13])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz))) (UKTree.br 3 (UKTree.kl [(9,[4,15,14,13,12,11,0,1,10,9,8,7,6,5]),(25,[12,7,6,5,4,3,2,1,10,11,0,15,14,13]),(26,[14,3,4,5,6,7,8,9,10,1,0,11,12,13])] (UKTree.br 8 (UKTree.kl [(11,[6,11,0,15,14,13,4,3,2,1,10,9,8,7]),(15,[8,3,2,1,10,11,0,15,14,13,4,5,6,7]),(24,[12,5,6,7,8,9,10,11,0,1,2,3,4,13]),(27,[14,5,6,7,8,9,10,11,0,1,2,3,4,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 8 (UKTree.br 9 (UKTree.kl [(11,[6,11,12,13,14,15,4,3,2,1,10,9,8,7]),(15,[8,3,2,1,10,11,12,13,14,15,4,5,6,7]),(24,[12,5,6,7,8,9,10,1,2,3,4,15,14,13])] (UKTree.sz)) (UKTree.br 11 (UKTree.kl [(15,[8,3,2,1,0,15,14,13,4,5,6,11,10,9]),(21,[10,15,0,1,2,3,4,13,12,11,6,7,8,9]),(24,[12,5,4,13,14,15,0,1,10,9,8,7,6,11]),(25,[12,7,8,9,10,1,0,15,14,13,4,5,6,11]),(26,[14,3,4,13,12,11,6,7,8,9,10,1,0,15]),(27,[14,5,4,3,2,1,10,9,8,7,6,11,12,13])] (UKTree.sz)) (UKTree.br 14 (UKTree.kl [(25,[12,7,6,5,4,13,14,15,0,1,8,9,10,11])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 9 (UKTree.kl [(11,[6,11,12,13,14,15,4,3,2,1,10,9,8,7]),(15,[8,3,2,1,10,11,12,13,14,15,4,5,6,7]),(24,[12,5,6,7,8,9,10,1,2,3,4,15,14,13])] (UKTree.sz)) (UKTree.br 11 (UKTree.kl [(15,[8,3,4,5,6,11,12,13,14,15,0,1,10,9]),(27,[14,5,4,3,2,1,10,9,8,7,6,11,12,13])] (UKTree.sz)) (UKTree.sz))))))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_l_r_r_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [18] [2,3,6,8,9,10,11,14,15,20,21,24,25,26,27] uk_tree_sv_7_1_2_r_r_r_r_r_l_r_r_r_r = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_r_r_l_r_r_r : UKTree := UKTree.br 0 uk_tree_sv_7_1_2_r_r_r_r_r_l_r_r_r_l uk_tree_sv_7_1_2_r_r_r_r_r_l_r_r_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_l_r_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [18] [0,2,3,6,8,9,10,11,14,15,20,21,24,25,26,27] uk_tree_sv_7_1_2_r_r_r_r_r_l_r_r_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_r_r_l_r_r_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,2,3,6,8,9,10,11,14,15,20,21,24,25,26,27] : List ℕ).filter fun u => u != 0 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 0 u)) = [2,3,6,9,10,11,15,20,21,24,25,27] := by decide
  have h2 : (([0,2,3,6,8,9,10,11,14,15,20,21,24,25,26,27] : List ℕ).filter fun u => u != 0) = [2,3,6,8,9,10,11,14,15,20,21,24,25,26,27] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_r_r_l_r_r_r_l, ok_uk_tree_sv_7_1_2_r_r_r_r_r_l_r_r_r_r⟩
private def uk_tree_sv_7_1_2_r_r_r_r_r_l_r_r : UKTree := UKTree.br 22 uk_tree_sv_7_1_2_r_r_r_r_r_l_r_r_l uk_tree_sv_7_1_2_r_r_r_r_r_l_r_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_l_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [18] [0,2,3,6,8,9,10,11,14,15,20,21,22,24,25,26,27] uk_tree_sv_7_1_2_r_r_r_r_r_l_r_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_r_r_l_r_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,2,3,6,8,9,10,11,14,15,20,21,22,24,25,26,27] : List ℕ).filter fun u => u != 22 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 22 u)) = [0,3,6,9,10,11,14,15,20,24,25,27] := by decide
  have h2 : (([0,2,3,6,8,9,10,11,14,15,20,21,22,24,25,26,27] : List ℕ).filter fun u => u != 22) = [0,2,3,6,8,9,10,11,14,15,20,21,24,25,26,27] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_r_r_l_r_r_l, ok_uk_tree_sv_7_1_2_r_r_r_r_r_l_r_r_r⟩
private def uk_tree_sv_7_1_2_r_r_r_r_r_l_r : UKTree := UKTree.br 16 uk_tree_sv_7_1_2_r_r_r_r_r_l_r_l uk_tree_sv_7_1_2_r_r_r_r_r_l_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_l_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [18] [0,2,3,6,8,9,10,11,14,15,16,20,21,22,24,25,26,27] uk_tree_sv_7_1_2_r_r_r_r_r_l_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_r_r_l_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,2,3,6,8,9,10,11,14,15,16,20,21,22,24,25,26,27] : List ℕ).filter fun u => u != 16 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 16 u)) = [0,3,6,8,9,10,14,15,20,22,25,26,27] := by decide
  have h2 : (([0,2,3,6,8,9,10,11,14,15,16,20,21,22,24,25,26,27] : List ℕ).filter fun u => u != 16) = [0,2,3,6,8,9,10,11,14,15,20,21,22,24,25,26,27] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_r_r_l_r_l, ok_uk_tree_sv_7_1_2_r_r_r_r_r_l_r_r⟩
private def uk_tree_sv_7_1_2_r_r_r_r_r_l : UKTree := UKTree.br 19 uk_tree_sv_7_1_2_r_r_r_r_r_l_l uk_tree_sv_7_1_2_r_r_r_r_r_l_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [18] [0,2,3,6,8,9,10,11,14,15,16,19,20,21,22,24,25,26,27] uk_tree_sv_7_1_2_r_r_r_r_r_l = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_r_r_l checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,2,3,6,8,9,10,11,14,15,16,19,20,21,22,24,25,26,27] : List ℕ).filter fun u => u != 19 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 19 u)) = [0,3,6,9,10,15,16,20,21,22,25,26,27] := by decide
  have h2 : (([0,2,3,6,8,9,10,11,14,15,16,19,20,21,22,24,25,26,27] : List ℕ).filter fun u => u != 19) = [0,2,3,6,8,9,10,11,14,15,16,20,21,22,24,25,26,27] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_r_r_l_l, ok_uk_tree_sv_7_1_2_r_r_r_r_r_l_r⟩
private def uk_tree_sv_7_1_2_r_r_r_r_r_r_l_l : UKTree := UKTree.kl [(3,[0,11,12,13,14,5,6,7,8,9,10,3,2,1]),(16,[8,13,12,11,10,3,2,1,0,15,14,5,6,7])] (UKTree.cl [[6],[9],[0,26],[15,20],[21,22],[25,29]])
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_l_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [27,19] [0,3,6,9,15,16,20,21,22,25,26,29] uk_tree_sv_7_1_2_r_r_r_r_r_r_l_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_r_r_r_l_r_l : UKTree := UKTree.br 3 (UKTree.kl [(9,[4,15,14,13,12,11,0,1,2,3,8,7,6,5]),(25,[12,7,6,5,4,3,8,9,10,11,0,15,14,13])] (UKTree.cl [[6],[0,26],[16,21],[22]])) (UKTree.br 21 (UKTree.cl [[6],[0,26],[9,23],[17,25],[29]]) (UKTree.br 25 (UKTree.cl [[6],[16],[0,26],[22],[9,23]]) (UKTree.br 26 (UKTree.cl [[6],[16],[17],[29],[9,23]]) (UKTree.br 9 (UKTree.kl [(0,[0,5,4,15,14,13,12,11,10,9,8,3,2,1]),(16,[8,13,12,11,10,3,2,1,0,15,4,5,6,7]),(22,[12,1,2,3,10,9,8,7,6,5,4,15,14,13])] (UKTree.sz)) (UKTree.br 0 (UKTree.kl [(6,[4,9,8,7,6,5,0,15,14,13,12,11,10,3]),(17,[8,15,14,13,12,11,10,3,2,1,0,5,6,7]),(22,[12,1,2,3,10,9,8,7,6,5,0,15,14,13]),(29,[14,9,8,7,6,5,0,1,2,3,10,11,12,13])] (UKTree.sz)) (UKTree.sz))))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_l_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [15,19] [0,3,6,9,16,17,21,22,23,25,26,29] uk_tree_sv_7_1_2_r_r_r_r_r_r_l_r_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_r_r_r_l_r_r : UKTree := UKTree.br 25 (UKTree.kl [(6,[4,9,10,3,2,1,0,15,14,13,12,7,6,5]),(10,[6,1,0,15,14,13,12,7,8,9,10,3,4,5])] (UKTree.cl [[0,26],[1,9],[3,23],[16,21],[22]])) (UKTree.br 3 (UKTree.br 9 (UKTree.kl [(0,[0,5,6,7,8,9,10,3,4,15,14,13,12,11]),(16,[8,13,12,11,10,3,2,1,0,15,4,5,6,7]),(22,[12,1,0,11,10,9,8,7,6,5,4,15,14,13]),(26,[14,3,2,1,0,11,10,9,8,7,6,5,4,15])] (UKTree.sz)) (UKTree.br 21 (UKTree.kl [(26,[14,3,4,5,6,7,8,9,10,15,0,11,12,13])] (UKTree.br 0 (UKTree.kl [(6,[4,9,8,7,6,5,0,11,12,13,14,15,10,3]),(7,[4,11,12,13,14,15,0,5,6,7,8,9,10,3])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 26 (UKTree.br 1 (UKTree.kl [(6,[4,9,10,11,12,13,14,3,2,1,0,7,6,5]),(10,[6,1,0,7,8,9,10,11,12,13,14,3,4,5])] (UKTree.sz)) (UKTree.sz)) (UKTree.br 0 (UKTree.kl [(6,[4,9,8,7,6,5,0,15,14,13,12,11,10,3]),(7,[4,11,12,13,14,15,0,5,6,7,8,9,10,3]),(22,[12,1,2,3,10,9,8,7,6,5,0,15,14,13])] (UKTree.sz)) (UKTree.br 1 (UKTree.br 6 (UKTree.kl [(10,[6,1,0,15,14,13,12,11,10,3,4,9,8,7]),(16,[8,13,12,11,0,1,2,3,10,9,4,5,6,7]),(22,[12,1,2,3,10,9,4,5,6,7,0,15,14,13])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz)))))) (UKTree.br 9 (UKTree.kl [(16,[8,13,12,11,10,3,2,1,0,15,4,5,6,7]),(22,[12,1,2,3,10,9,8,7,6,5,4,15,14,13])] (UKTree.br 0 (UKTree.kl [(6,[4,9,8,7,6,5,0,15,14,13,12,11,10,3]),(7,[4,11,12,13,14,15,0,5,6,7,8,9,10,3]),(17,[8,15,14,13,12,11,10,3,2,1,0,5,6,7]),(29,[14,9,8,7,6,5,0,1,2,3,10,11,12,13])] (UKTree.sz)) (UKTree.br 6 (UKTree.br 7 (UKTree.kl [(29,[14,9,8,7,6,5,4,11,10,3,2,1,0,15])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz)))) (UKTree.br 21 (UKTree.br 0 (UKTree.kl [(6,[4,9,8,7,6,5,0,15,14,13,12,11,10,3]),(7,[4,11,12,13,14,15,0,5,6,7,8,9,10,3]),(17,[8,15,14,13,12,11,10,3,2,1,0,5,6,7]),(23,[12,3,2,1,0,5,6,7,8,9,10,15,14,13]),(29,[14,9,8,7,6,5,0,1,2,3,10,11,12,13])] (UKTree.sz)) (UKTree.br 1 (UKTree.kl [(7,[4,11,12,13,14,15,10,3,2,1,0,7,6,5])] (UKTree.br 6 (UKTree.kl [(10,[6,1,0,15,14,13,12,11,10,3,4,9,8,7]),(17,[8,15,14,13,12,11,10,9,4,3,2,1,0,7]),(23,[12,3,2,1,0,7,6,5,4,9,10,15,14,13]),(26,[14,3,2,1,0,7,6,5,4,9,10,11,12,13]),(29,[14,9,4,5,6,7,0,1,2,3,10,11,12,13])] (UKTree.sz)) (UKTree.br 10 (UKTree.kl [(17,[8,15,14,13,12,11,10,3,4,5,6,1,0,7]),(20,[10,5,4,3,2,1,6,7,0,15,14,13,12,11]),(23,[12,3,4,5,6,1,0,7,8,9,10,15,14,13]),(26,[14,3,4,5,6,1,0,7,8,9,10,11,12,13]),(29,[14,9,8,7,0,1,6,5,4,3,10,11,12,13])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 6 (UKTree.kl [(10,[6,1,0,15,14,13,12,11,10,3,4,9,8,7])] (UKTree.br 7 (UKTree.kl [(23,[12,3,2,1,0,15,10,9,8,7,6,5,4,11]),(29,[14,9,8,7,6,5,4,11,10,3,2,1,0,15])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 7 (UKTree.kl [(10,[6,1,0,15,14,13,12,11,4,3,10,9,8,7]),(23,[12,3,2,1,0,15,10,9,8,7,6,5,4,11]),(29,[14,9,8,7,6,5,4,11,10,3,2,1,0,15])] (UKTree.sz)) (UKTree.sz))))) (UKTree.br 26 (UKTree.br 1 (UKTree.kl [(6,[4,9,10,11,12,13,14,3,2,1,0,7,6,5]),(10,[6,1,0,7,8,9,10,11,12,13,14,3,4,5]),(17,[8,15,0,7,6,5,4,3,14,13,12,11,10,9])] (UKTree.sz)) (UKTree.br 6 (UKTree.kl [(10,[6,1,0,15,14,13,12,11,10,3,4,9,8,7]),(16,[8,13,14,15,0,1,2,3,10,9,4,5,6,7])] (UKTree.sz)) (UKTree.br 7 (UKTree.kl [(10,[6,1,0,15,14,13,12,11,4,3,10,9,8,7]),(16,[8,13,14,15,0,1,2,3,10,11,4,5,6,7]),(17,[8,15,0,1,2,3,14,13,12,11,4,5,6,7]),(29,[14,9,8,7,6,5,4,11,10,3,2,1,0,15])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 0 (UKTree.kl [(6,[4,9,8,7,6,5,0,15,14,13,12,11,10,3]),(7,[4,11,12,13,14,15,0,5,6,7,8,9,10,3]),(17,[8,15,14,13,12,11,10,3,2,1,0,5,6,7]),(22,[12,1,2,3,10,9,8,7,6,5,0,15,14,13]),(29,[14,9,8,7,6,5,0,1,2,3,10,11,12,13])] (UKTree.sz)) (UKTree.br 1 (UKTree.br 6 (UKTree.kl [(10,[6,1,0,15,14,13,12,11,10,3,4,9,8,7]),(16,[8,13,12,11,10,3,2,1,0,7,6,5,4,9]),(17,[8,15,14,13,12,11,10,9,4,3,2,1,0,7]),(22,[12,1,2,3,10,9,4,5,6,7,0,15,14,13]),(29,[14,9,4,5,6,7,0,1,2,3,10,11,12,13])] (UKTree.sz)) (UKTree.br 7 (UKTree.kl [(10,[6,1,0,15,14,13,12,11,4,3,10,9,8,7]),(16,[8,13,12,11,4,5,6,7,0,1,2,3,10,9]),(22,[12,1,2,3,4,11,10,9,8,7,0,15,14,13]),(29,[14,9,8,7,6,5,4,11,10,3,2,1,0,15])] (UKTree.sz)) (UKTree.br 10 (UKTree.kl [(17,[8,15,14,13,12,11,10,3,4,5,6,1,0,7]),(20,[10,5,4,3,2,1,6,7,0,15,14,13,12,11]),(22,[12,1,6,5,4,3,10,9,8,7,0,15,14,13]),(29,[14,9,8,7,0,1,6,5,4,3,10,11,12,13])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 6 (UKTree.kl [(10,[6,1,0,15,14,13,12,11,10,3,4,9,8,7]),(16,[8,13,14,15,0,1,2,3,10,9,4,5,6,7])] (UKTree.sz)) (UKTree.br 7 (UKTree.kl [(10,[6,1,0,15,14,13,12,11,4,3,10,9,8,7]),(16,[8,13,14,15,0,1,2,3,10,11,4,5,6,7]),(29,[14,9,8,7,6,5,4,11,10,3,2,1,0,15])] (UKTree.sz)) (UKTree.sz)))))))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_l_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [19] [0,1,3,6,7,9,10,16,17,20,21,22,23,25,26,29] uk_tree_sv_7_1_2_r_r_r_r_r_r_l_r_r = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_r_r_r_l_r : UKTree := UKTree.br 15 uk_tree_sv_7_1_2_r_r_r_r_r_r_l_r_l uk_tree_sv_7_1_2_r_r_r_r_r_r_l_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_l_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [19] [0,1,3,6,7,9,10,15,16,17,20,21,22,23,25,26,29] uk_tree_sv_7_1_2_r_r_r_r_r_r_l_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_r_r_r_l_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,1,3,6,7,9,10,15,16,17,20,21,22,23,25,26,29] : List ℕ).filter fun u => u != 15 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 15 u)) = [0,3,6,9,16,17,21,22,23,25,26,29] := by decide
  have h2 : (([0,1,3,6,7,9,10,15,16,17,20,21,22,23,25,26,29] : List ℕ).filter fun u => u != 15) = [0,1,3,6,7,9,10,16,17,20,21,22,23,25,26,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_l_r_l, ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_l_r_r⟩
private def uk_tree_sv_7_1_2_r_r_r_r_r_r_l : UKTree := UKTree.br 27 uk_tree_sv_7_1_2_r_r_r_r_r_r_l_l uk_tree_sv_7_1_2_r_r_r_r_r_r_l_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [19] [0,1,3,6,7,9,10,15,16,17,20,21,22,23,25,26,27,29] uk_tree_sv_7_1_2_r_r_r_r_r_r_l = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_r_r_r_l checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,1,3,6,7,9,10,15,16,17,20,21,22,23,25,26,27,29] : List ℕ).filter fun u => u != 27 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 27 u)) = [0,3,6,9,15,16,20,21,22,25,26,29] := by decide
  have h2 : (([0,1,3,6,7,9,10,15,16,17,20,21,22,23,25,26,27,29] : List ℕ).filter fun u => u != 27) = [0,1,3,6,7,9,10,15,16,17,20,21,22,23,25,26,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_l_l, ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_l_r⟩
private def uk_tree_sv_7_1_2_r_r_r_r_r_r_r_l : UKTree := UKTree.br 16 (UKTree.br 0 (UKTree.kl [(6,[4,9,10,11,12,13,8,7,6,5,0,1,2,3]),(22,[12,1,2,3,4,5,0,15,14,13,8,9,10,11])] (UKTree.cl [[9],[3,29],[15,20],[25]])) (UKTree.br 20 (UKTree.cl [[9],[3,29],[6,14],[8,22],[26]]) (UKTree.br 22 (UKTree.cl [[9],[15],[3,29],[25],[6,14]]) (UKTree.br 29 (UKTree.cl [[8],[9],[15],[26],[6,14]]) (UKTree.br 6 (UKTree.kl [(3,[0,11,12,13,14,5,6,7,8,9,4,3,2,1]),(15,[8,3,2,1,0,15,14,5,4,9,10,11,12,13]),(25,[12,7,6,5,14,15,0,1,2,3,4,9,8,13])] (UKTree.sz)) (UKTree.br 3 (UKTree.kl [(8,[4,13,14,5,6,7,8,9,10,11,0,1,2,3]),(9,[4,15,14,5,6,7,8,9,10,11,0,1,2,3]),(25,[12,7,6,5,4,3,2,1,0,11,10,9,8,13])] (UKTree.sz)) (UKTree.sz))))))) (UKTree.br 22 (UKTree.kl [(9,[4,15,14,5,6,7,8,9,10,11,12,1,2,3])] (UKTree.cl [[0,14],[3,29],[6,11],[24],[15,20],[25]])) (UKTree.br 0 (UKTree.br 6 (UKTree.kl [(3,[0,11,12,13,14,5,6,7,8,9,4,3,2,1]),(15,[8,3,4,9,10,11,12,13,14,15,0,5,6,7]),(25,[12,7,6,5,14,15,0,1,2,3,4,9,10,11])] (UKTree.sz)) (UKTree.br 20 (UKTree.br 3 (UKTree.kl [(9,[4,15,14,5,6,7,8,9,10,11,0,1,2,3])] (UKTree.sz)) (UKTree.br 2 (UKTree.kl [(11,[6,11,12,13,14,5,4,3,2,1,0,9,8,7])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 29 (UKTree.br 2 (UKTree.kl [(11,[6,11,12,13,14,5,4,3,2,1,0,9,8,7]),(15,[8,3,2,1,0,9,10,11,12,13,14,5,6,7])] (UKTree.sz)) (UKTree.sz)) (UKTree.br 2 (UKTree.kl [(11,[6,11,12,13,14,5,4,3,2,1,0,9,8,7]),(15,[8,3,2,1,0,9,10,11,12,13,14,5,6,7])] (UKTree.sz)) (UKTree.br 3 (UKTree.kl [(9,[4,15,14,5,6,7,8,9,10,11,0,1,2,3]),(25,[12,7,8,9,10,11,0,1,2,3,4,5,14,13])] (UKTree.sz)) (UKTree.sz)))))) (UKTree.br 6 (UKTree.kl [(3,[0,11,12,13,14,5,6,7,8,9,4,3,2,1]),(25,[12,7,6,5,14,15,0,1,2,3,4,9,10,11])] (UKTree.br 15 (UKTree.kl [(2,[0,9,10,11,12,13,14,5,6,7,8,3,2,1]),(8,[4,13,12,11,10,9,8,3,2,1,0,15,14,5]),(9,[4,15,0,1,2,3,8,9,10,11,12,13,14,5]),(21,[10,15,0,1,2,3,8,7,6,5,14,13,12,11])] (UKTree.sz)) (UKTree.br 2 (UKTree.br 8 (UKTree.kl [(20,[10,5,6,7,8,9,0,1,2,3,4,13,12,11]),(21,[10,15,0,1,2,3,4,13,14,5,6,7,8,9])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz)))) (UKTree.br 20 (UKTree.br 3 (UKTree.kl [(8,[4,13,14,5,6,7,8,9,10,11,0,1,2,3]),(9,[4,15,14,5,6,7,8,9,10,11,0,1,2,3])] (UKTree.br 2 (UKTree.kl [(11,[6,11,12,13,14,5,4,3,2,1,0,9,8,7]),(14,[8,1,2,3,4,5,10,11,12,13,14,15,0,9]),(26,[14,3,2,1,0,9,8,7,6,5,10,11,12,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 2 (UKTree.kl [(8,[4,13,12,11,10,5,6,7,8,9,0,1,2,3]),(11,[6,11,12,13,14,5,4,3,2,1,0,9,8,7]),(14,[8,1,2,3,4,5,10,11,12,13,14,15,0,9]),(26,[14,3,2,1,0,9,8,7,6,5,10,11,12,13])] (UKTree.sz)) (UKTree.br 8 (UKTree.kl [(21,[10,15,0,1,2,3,4,13,14,5,6,7,8,9])] (UKTree.br 9 (UKTree.kl [(14,[8,1,2,3,4,15,14,13,12,11,10,5,6,7])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 9 (UKTree.kl [(14,[8,1,2,3,4,15,14,13,12,11,10,5,6,7])] (UKTree.sz)) (UKTree.sz))))) (UKTree.br 29 (UKTree.br 2 (UKTree.kl [(11,[6,11,12,13,14,5,4,3,2,1,0,9,8,7]),(15,[8,3,2,1,0,9,10,11,12,13,14,5,6,7])] (UKTree.br 8 (UKTree.kl [(14,[8,1,0,15,14,9,10,11,12,13,4,5,6,7]),(21,[10,15,0,1,2,3,4,13,14,5,6,7,8,9]),(24,[12,5,6,7,8,9,14,15,0,1,2,3,4,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 8 (UKTree.kl [(11,[6,11,12,13,4,3,2,1,0,15,14,9,8,7]),(14,[8,1,0,15,14,9,10,11,12,13,4,5,6,7]),(15,[8,3,2,1,0,15,14,5,4,13,12,11,10,9]),(21,[10,15,0,1,2,3,4,13,14,5,6,7,8,9]),(24,[12,5,6,7,8,9,14,15,0,1,2,3,4,13])] (UKTree.sz)) (UKTree.br 9 (UKTree.kl [(15,[8,3,2,1,0,15,4,5,14,13,12,11,10,9])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 2 (UKTree.kl [(11,[6,11,12,13,14,5,4,3,2,1,0,9,8,7]),(15,[8,3,2,1,0,9,10,11,12,13,14,5,6,7])] (UKTree.br 3 (UKTree.kl [(8,[4,13,14,5,6,7,8,9,10,11,0,1,2,3]),(9,[4,15,14,5,6,7,8,9,10,11,0,1,2,3]),(25,[12,7,8,9,10,11,0,1,2,3,4,5,14,13])] (UKTree.sz)) (UKTree.br 8 (UKTree.kl [(21,[10,15,0,1,2,3,4,13,14,5,6,7,8,9]),(25,[12,7,6,5,14,13,4,3,2,1,0,9,10,11])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 3 (UKTree.kl [(8,[4,13,14,5,6,7,8,9,10,11,0,1,2,3]),(9,[4,15,14,5,6,7,8,9,10,11,0,1,2,3]),(25,[12,7,8,9,10,11,0,1,2,3,4,5,14,13])] (UKTree.sz)) (UKTree.br 8 (UKTree.kl [(15,[8,3,2,1,0,15,14,5,4,13,12,11,10,9]),(21,[10,15,0,1,2,3,4,13,14,5,6,7,8,9])] (UKTree.sz)) (UKTree.br 9 (UKTree.kl [(15,[8,3,2,1,0,15,4,5,14,13,12,11,10,9])] (UKTree.sz)) (UKTree.sz))))))))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [27] [0,2,3,6,8,9,11,14,15,16,20,21,22,24,25,26,29] uk_tree_sv_7_1_2_r_r_r_r_r_r_r_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_l : UKTree := UKTree.br 16 (UKTree.cl [[6,14],[9,23],[0,8],[22,26],[3,17],[25,29]]) (UKTree.br 22 (UKTree.cl [[0,14],[9,23],[6,11],[24],[3,17],[25,29]]) (UKTree.br 0 (UKTree.kl [(6,[4,9,10,11,12,13,14,15,0,5,6,7,8,3]),(9,[4,15,14,13,12,11,10,9,8,3,2,1,0,5])] (UKTree.br 3 (UKTree.sz) (UKTree.br 25 (UKTree.sz) (UKTree.br 2 (UKTree.br 11 (UKTree.kl [(17,[8,15,14,13,12,11,6,5,4,3,2,1,0,9]),(21,[10,15,14,13,12,11,6,5,0,1,2,3,8,9]),(24,[12,5,4,3,8,7,6,11,10,9,0,15,14,13])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz))))) (UKTree.br 3 (UKTree.kl [(9,[4,15,14,13,12,11,0,1,2,3,8,7,6,5]),(25,[12,7,6,5,4,3,8,9,10,11,0,15,14,13])] (UKTree.br 6 (UKTree.sz) (UKTree.br 2 (UKTree.kl [(8,[4,13,12,11,10,9,0,1,2,3,8,7,6,5])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 6 (UKTree.kl [(25,[12,7,6,5,4,9,8,3,2,1,0,15,14,13])] (UKTree.br 9 (UKTree.br 2 (UKTree.kl [(8,[4,13,12,11,10,9,0,1,2,3,8,7,6,5]),(26,[14,3,8,7,6,5,4,15,0,9,10,11,12,13])] (UKTree.sz)) (UKTree.sz)) (UKTree.br 2 (UKTree.kl [(8,[4,13,12,11,10,9,0,1,2,3,8,7,6,5])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 25 (UKTree.kl [(9,[4,15,0,1,2,3,8,9,10,11,12,7,6,5]),(11,[6,11,10,9,8,3,2,1,0,15,14,13,12,7])] (UKTree.br 2 (UKTree.kl [(8,[4,13,12,11,10,9,0,1,2,3,8,7,6,5]),(14,[8,1,2,3,4,5,6,7,12,13,14,15,0,9]),(21,[10,15,14,13,12,7,6,5,4,3,2,1,0,9])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 9 (UKTree.br 2 (UKTree.kl [(8,[4,13,12,11,10,9,0,1,2,3,8,7,6,5]),(11,[6,11,12,13,14,15,4,3,2,1,0,9,8,7]),(14,[8,1,0,9,10,11,12,13,14,15,4,5,6,7]),(24,[12,5,6,7,8,9,0,1,2,3,4,15,14,13]),(26,[14,3,8,7,6,5,4,15,0,9,10,11,12,13])] (UKTree.sz)) (UKTree.br 8 (UKTree.kl [(11,[6,11,10,9,8,3,2,1,0,15,14,13,4,5]),(21,[10,15,0,1,2,3,8,7,6,5,4,13,12,11]),(24,[12,5,4,13,14,15,0,1,2,3,8,9,10,11])] (UKTree.sz)) (UKTree.br 11 (UKTree.kl [(24,[12,5,6,11,10,9,8,3,2,1,0,15,14,13]),(29,[14,9,8,3,2,1,0,15,4,5,6,11,12,13])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 2 (UKTree.kl [(8,[4,13,12,11,10,9,0,1,2,3,8,7,6,5])] (UKTree.br 11 (UKTree.kl [(14,[8,1,2,3,4,5,6,11,12,13,14,15,0,9]),(17,[8,15,14,13,12,11,6,5,4,3,2,1,0,9]),(21,[10,15,14,13,12,11,6,5,4,3,2,1,0,9]),(24,[12,5,4,3,8,7,6,11,10,9,0,15,14,13])] (UKTree.sz)) (UKTree.br 14 (UKTree.kl [(26,[14,3,4,5,6,7,8,1,0,9,10,11,12,13])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 8 (UKTree.kl [(11,[6,11,10,9,8,3,2,1,0,15,14,13,4,5]),(21,[10,15,0,1,2,3,8,7,6,5,4,13,12,11]),(24,[12,5,4,13,14,15,0,1,2,3,8,9,10,11])] (UKTree.sz)) (UKTree.br 11 (UKTree.kl [(24,[12,5,6,11,10,9,8,3,2,1,0,15,14,13])] (UKTree.sz)) (UKTree.sz))))))))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [15] [0,2,3,6,8,9,11,14,16,17,21,22,23,24,25,26,29] uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_l : UKTree := UKTree.br 25 (UKTree.cl [[1,9],[10],[3,23],[6,14],[0,8],[22,26]]) (UKTree.br 0 (UKTree.kl [(6,[4,9,10,11,12,13,8,7,6,5,0,1,2,3]),(22,[12,1,2,3,4,5,0,15,14,13,8,9,10,11])] (UKTree.br 3 (UKTree.sz) (UKTree.br 9 (UKTree.sz) (UKTree.br 1 (UKTree.kl [(23,[12,3,4,5,6,7,0,15,14,13,8,9,10,11])] (UKTree.sz)) (UKTree.sz))))) (UKTree.br 3 (UKTree.kl [(22,[12,1,2,3,4,5,6,7,8,13,14,15,0,11])] (UKTree.br 9 (UKTree.cl [[7],[8],[20],[26],[6,14]]) (UKTree.br 6 (UKTree.kl [(10,[6,1,2,3,4,9,10,11,0,15,14,13,8,7]),(20,[10,5,6,7,8,13,12,11,0,1,2,3,4,9]),(26,[14,3,2,1,0,11,10,9,4,5,6,7,8,13])] (UKTree.sz)) (UKTree.br 1 (UKTree.br 7 (UKTree.kl [(10,[6,1,2,3,4,11,10,9,8,13,14,15,0,7]),(20,[10,5,6,7,0,1,2,3,4,11,12,13,8,9]),(26,[14,3,2,1,0,7,6,5,4,11,10,9,8,13])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz))))) (UKTree.br 9 (UKTree.br 22 (UKTree.cl [[7],[17],[20],[29],[6,14]]) (UKTree.br 6 (UKTree.kl [(20,[10,5,6,7,8,13,14,15,0,1,2,3,4,9])] (UKTree.sz)) (UKTree.br 7 (UKTree.kl [(20,[10,5,6,7,8,13,14,15,0,1,2,3,4,11])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 22 (UKTree.kl [(6,[4,9,10,11,12,1,0,15,14,13,8,7,6,5]),(29,[14,9,10,11,12,1,2,3,4,5,6,7,8,13])] (UKTree.br 1 (UKTree.kl [(7,[4,11,10,9,8,7,0,15,14,13,12,1,2,3]),(17,[8,15,0,7,6,5,4,3,2,1,12,11,10,9]),(20,[10,5,4,3,2,1,12,13,14,15,0,7,8,9]),(23,[12,3,4,5,6,7,0,15,14,13,8,9,10,11])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 6 (UKTree.kl [(20,[10,5,6,7,8,13,14,15,0,1,2,3,4,9])] (UKTree.br 1 (UKTree.kl [(10,[6,1,2,3,4,9,10,11,12,13,14,15,0,7]),(17,[8,15,14,13,12,11,10,9,4,3,2,1,0,7]),(23,[12,3,4,5,6,7,0,15,14,13,8,9,10,11]),(26,[14,3,2,1,0,7,6,5,4,9,10,11,12,13])] (UKTree.sz)) (UKTree.br 7 (UKTree.kl [(23,[12,3,2,1,0,15,14,13,8,7,6,5,4,11])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 1 (UKTree.kl [(23,[12,3,4,5,6,7,0,15,14,13,8,9,10,11])] (UKTree.br 7 (UKTree.kl [(10,[6,1,2,3,4,11,10,9,8,13,14,15,0,7]),(20,[10,5,6,7,0,1,2,3,4,11,12,13,8,9]),(26,[14,3,2,1,0,7,6,5,4,11,10,9,8,13])] (UKTree.sz)) (UKTree.br 8 (UKTree.br 10 (UKTree.kl [(17,[8,15,0,7,6,1,2,3,4,13,12,11,10,9]),(20,[10,5,4,3,2,1,6,7,0,15,14,13,8,9]),(26,[14,3,4,5,6,1,0,7,8,9,10,11,12,13]),(29,[14,9,10,11,12,13,4,3,2,1,6,7,0,15])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz)))) (UKTree.br 7 (UKTree.kl [(20,[10,5,6,7,8,13,14,15,0,1,2,3,4,11]),(23,[12,3,2,1,0,15,14,13,8,7,6,5,4,11])] (UKTree.sz)) (UKTree.br 8 (UKTree.br 10 (UKTree.kl [(23,[12,3,4,5,6,1,0,15,14,13,8,9,10,11]),(26,[14,3,4,13,12,11,10,9,8,7,6,1,0,15])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz)))))))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [16] [0,1,3,6,7,8,9,10,14,17,20,22,23,25,26,29] uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_l : UKTree := UKTree.br 25 (UKTree.cl [[0,14],[1,9],[10],[3,23],[6,11],[24]]) (UKTree.br 3 (UKTree.kl [(9,[4,15,14,13,12,1,0,11,10,9,8,7,6,5])] (UKTree.br 6 (UKTree.sz) (UKTree.br 0 (UKTree.br 1 (UKTree.kl [(7,[4,11,10,9,8,7,0,15,14,13,12,1,2,3]),(20,[10,5,4,3,2,1,12,13,14,15,0,7,8,9])] (UKTree.sz)) (UKTree.sz)) (UKTree.br 1 (UKTree.kl [(7,[4,11,10,9,8,7,0,15,14,13,12,1,2,3]),(20,[10,5,4,3,2,1,12,13,14,15,0,7,8,9])] (UKTree.sz)) (UKTree.sz))))) (UKTree.br 6 (UKTree.kl [(0,[0,5,6,7,8,9,4,3,2,1,12,13,14,15])] (UKTree.br 9 (UKTree.sz) (UKTree.br 1 (UKTree.kl [(7,[4,11,10,9,8,7,0,15,14,13,12,1,2,3]),(10,[6,1,2,3,4,9,10,11,12,13,14,15,0,7]),(17,[8,15,0,7,6,5,4,3,2,1,12,11,10,9]),(20,[10,5,4,3,2,1,12,13,14,15,0,7,8,9]),(29,[14,9,10,11,12,1,2,3,4,5,6,7,0,15])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 9 (UKTree.kl [(0,[0,5,6,7,8,9,10,11,12,1,2,3,4,15])] (UKTree.br 7 (UKTree.br 11 (UKTree.kl [(17,[8,15,14,13,12,1,2,3,4,5,6,11,10,9])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz))) (UKTree.br 0 (UKTree.br 1 (UKTree.kl [(7,[4,11,10,9,8,7,0,15,14,13,12,1,2,3]),(17,[8,15,0,7,6,5,4,3,2,1,12,11,10,9]),(20,[10,5,4,3,2,1,12,13,14,15,0,7,8,9]),(29,[14,9,10,11,12,1,2,3,4,5,6,7,0,15])] (UKTree.sz)) (UKTree.br 7 (UKTree.kl [(10,[6,1,12,13,14,15,0,5,4,11,10,9,8,7]),(17,[8,15,14,13,12,11,4,3,2,1,0,5,6,7]),(23,[12,3,4,11,10,9,8,7,6,5,0,15,14,13]),(29,[14,9,8,7,6,5,0,1,2,3,4,11,12,13])] (UKTree.sz)) (UKTree.br 10 (UKTree.br 11 (UKTree.kl [(17,[8,15,14,13,12,1,2,3,4,5,6,11,10,9]),(29,[14,9,8,7,6,11,12,1,2,3,4,5,0,15])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz)))) (UKTree.br 1 (UKTree.kl [(7,[4,11,10,9,8,7,0,15,14,13,12,1,2,3]),(17,[8,15,0,7,6,5,4,3,2,1,12,11,10,9]),(20,[10,5,4,3,2,1,12,13,14,15,0,7,8,9]),(29,[14,9,10,11,12,1,2,3,4,5,6,7,0,15])] (UKTree.sz)) (UKTree.br 7 (UKTree.br 10 (UKTree.kl [(20,[10,5,4,11,12,13,14,15,0,1,6,7,8,9]),(23,[12,3,4,11,10,9,8,7,6,1,0,15,14,13]),(24,[12,5,4,11,10,9,8,7,6,1,0,15,14,13])] (UKTree.sz)) (UKTree.br 11 (UKTree.kl [(17,[8,15,14,13,12,1,2,3,4,5,6,11,10,9])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 10 (UKTree.br 11 (UKTree.kl [(17,[8,15,14,13,12,1,2,3,4,5,6,11,10,9])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz))))))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [22] [0,1,3,6,7,9,10,11,14,17,20,23,24,25,29] uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_l : UKTree := UKTree.br 0 (UKTree.br 9 (UKTree.cl [[2],[3],[21],[6,11],[24]]) (UKTree.br 6 (UKTree.cl [[1],[2],[10],[21],[3,23]]) (UKTree.br 3 (UKTree.kl [(21,[10,15,14,13,12,7,6,5,4,3,2,1,0,11])] (UKTree.sz)) (UKTree.br 1 (UKTree.br 2 (UKTree.kl [(21,[10,15,14,13,12,7,6,5,4,3,2,1,0,9])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz))))) (UKTree.br 6 (UKTree.br 9 (UKTree.sz) (UKTree.br 3 (UKTree.kl [(10,[6,1,2,3,4,9,10,11,0,15,14,13,12,7]),(21,[10,15,14,13,12,7,6,5,4,3,2,1,0,11]),(26,[14,3,2,1,0,11,10,9,4,5,6,7,12,13])] (UKTree.sz)) (UKTree.br 1 (UKTree.kl [(10,[6,1,2,3,4,9,10,11,12,13,14,15,0,7]),(26,[14,3,2,1,0,7,6,5,4,9,10,11,12,13])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 9 (UKTree.kl [(3,[0,11,10,9,8,7,12,13,14,15,4,3,2,1])] (UKTree.br 2 (UKTree.kl [(11,[6,11,10,9,0,1,2,3,4,15,14,13,12,7]),(14,[8,1,0,9,10,11,12,13,14,15,4,5,6,7]),(21,[10,15,14,13,12,7,6,5,4,3,2,1,0,9]),(24,[12,5,6,7,8,9,0,1,2,3,4,15,14,13]),(26,[14,3,2,1,0,9,10,11,12,7,6,5,4,15])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 3 (UKTree.kl [(21,[10,15,14,13,12,7,6,5,4,3,2,1,0,11])] (UKTree.br 1 (UKTree.br 2 (UKTree.kl [(14,[8,1,2,3,4,5,6,7,12,13,14,15,0,9])] (UKTree.br 8 (UKTree.kl [(10,[6,1,2,3,4,13,14,15,0,9,10,11,12,7]),(24,[12,5,6,7,8,9,10,11,0,1,2,3,4,13]),(26,[14,3,2,1,0,9,10,11,12,7,6,5,4,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 8 (UKTree.kl [(10,[6,1,2,3,4,13,14,15,0,11,10,9,8,7]),(14,[8,1,0,15,14,13,4,5,6,7,12,11,10,9]),(24,[12,5,6,7,8,9,10,11,0,1,2,3,4,13]),(26,[14,3,2,1,0,11,10,9,8,7,6,5,4,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 2 (UKTree.kl [(14,[8,1,2,3,4,5,6,7,12,13,14,15,0,9])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 1 (UKTree.br 2 (UKTree.kl [(14,[8,1,2,3,4,5,6,7,12,13,14,15,0,9]),(21,[10,15,14,13,12,7,6,5,4,3,2,1,0,9])] (UKTree.br 8 (UKTree.kl [(10,[6,1,2,3,4,13,14,15,0,9,10,11,12,7]),(26,[14,3,2,1,0,9,10,11,12,7,6,5,4,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 8 (UKTree.kl [(14,[8,1,0,15,14,13,4,5,6,7,12,11,10,9])] (UKTree.br 10 (UKTree.kl [(11,[6,11,10,9,8,7,0,15,14,13,4,3,2,1]),(23,[12,3,4,13,14,15,0,1,6,7,8,9,10,11]),(24,[12,5,4,13,14,15,0,1,6,7,8,9,10,11]),(26,[14,3,4,5,6,1,0,7,8,9,10,11,12,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 10 (UKTree.kl [(26,[14,3,4,5,6,1,0,7,8,9,10,11,12,13])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 2 (UKTree.kl [(14,[8,1,2,3,4,5,6,7,12,13,14,15,0,9]),(21,[10,15,14,13,12,7,6,5,4,3,2,1,0,9])] (UKTree.sz)) (UKTree.br 8 (UKTree.kl [(14,[8,1,0,15,14,13,4,5,6,7,12,11,10,9])] (UKTree.sz)) (UKTree.sz)))))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [25] [0,1,2,3,6,8,9,10,11,14,21,23,24,26] uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_l_l : UKTree := UKTree.br 6 (UKTree.kl [(10,[6,1,2,3,4,9,10,11,12,13,14,15,0,5])] (UKTree.cl [[2],[7],[20],[21],[1,9]])) (UKTree.br 9 (UKTree.br 2 (UKTree.kl [(11,[6,11,12,13,14,15,4,3,2,1,0,9,8,7]),(24,[12,5,6,7,8,9,0,1,2,3,4,15,14,13])] (UKTree.sz)) (UKTree.sz)) (UKTree.br 1 (UKTree.br 2 (UKTree.br 7 (UKTree.kl [(10,[6,1,2,3,4,11,12,13,14,15,0,9,8,7]),(21,[10,15,14,13,12,11,4,3,2,1,0,7,8,9])] (UKTree.sz)) (UKTree.br 10 (UKTree.kl [(20,[10,5,4,3,2,1,6,7,0,15,14,13,12,11]),(24,[12,5,4,3,2,1,6,7,8,9,0,15,14,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 7 (UKTree.kl [(21,[10,15,14,13,12,11,4,3,2,1,0,7,8,9])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 2 (UKTree.br 7 (UKTree.kl [(10,[6,1,2,3,4,11,12,13,14,15,0,9,8,7])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_l_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [3,0] [1,2,6,7,9,10,11,20,21,24] uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_l_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_l_r : UKTree := UKTree.br 9 (UKTree.br 6 (UKTree.br 2 (UKTree.br 7 (UKTree.kl [(17,[8,15,14,13,12,11,4,3,2,1,0,5,6,7]),(29,[14,9,8,7,6,5,0,1,2,3,4,11,12,13])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz)) (UKTree.br 2 (UKTree.kl [(11,[6,11,12,13,14,15,4,3,2,1,0,9,8,7]),(24,[12,5,6,7,8,9,0,1,2,3,4,15,14,13])] (UKTree.sz)) (UKTree.br 7 (UKTree.kl [(17,[8,15,14,13,12,11,4,3,2,1,0,5,6,7]),(29,[14,9,8,7,6,5,0,1,2,3,4,11,12,13])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 6 (UKTree.kl [(10,[6,1,2,3,4,9,10,11,12,13,14,15,0,5])] (UKTree.br 1 (UKTree.kl [(17,[8,15,14,13,12,11,10,9,4,3,2,1,0,7])] (UKTree.br 2 (UKTree.br 7 (UKTree.kl [(21,[10,15,14,13,12,11,4,3,2,1,0,7,8,9]),(23,[12,3,4,11,10,9,8,7,6,5,0,15,14,13]),(29,[14,9,8,7,6,5,0,1,2,3,4,11,12,13])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz))) (UKTree.br 2 (UKTree.br 7 (UKTree.kl [(17,[8,15,14,13,12,11,4,3,2,1,0,5,6,7]),(23,[12,3,4,11,10,9,8,7,6,5,0,15,14,13]),(29,[14,9,8,7,6,5,0,1,2,3,4,11,12,13])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz)))) (UKTree.br 1 (UKTree.br 2 (UKTree.br 7 (UKTree.kl [(10,[6,1,2,3,4,11,12,13,14,15,0,9,8,7]),(17,[8,15,14,13,12,11,4,3,2,1,0,5,6,7]),(21,[10,15,14,13,12,11,4,3,2,1,0,7,8,9]),(23,[12,3,4,11,10,9,8,7,6,5,0,15,14,13]),(29,[14,9,8,7,6,5,0,1,2,3,4,11,12,13])] (UKTree.sz)) (UKTree.br 10 (UKTree.kl [(20,[10,5,4,3,2,1,6,7,0,15,14,13,12,11]),(24,[12,5,4,3,2,1,6,7,8,9,0,15,14,13])] (UKTree.br 11 (UKTree.kl [(17,[8,15,14,13,12,11,6,1,2,3,4,5,0,7]),(21,[10,15,14,13,12,11,6,1,2,3,4,5,0,9]),(23,[12,3,2,1,6,11,10,9,8,7,0,15,14,13]),(29,[14,9,8,7,0,1,2,3,4,5,6,11,12,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 11 (UKTree.kl [(17,[8,15,14,13,12,11,6,5,4,3,2,1,0,7]),(21,[10,15,14,13,12,11,6,5,4,3,2,1,0,9]),(23,[12,3,4,5,6,11,10,9,8,7,0,15,14,13]),(29,[14,9,8,7,0,1,2,3,4,5,6,11,12,13])] (UKTree.sz)) (UKTree.br 17 (UKTree.kl [(20,[10,5,4,3,2,1,0,7,8,15,14,13,12,11])] (UKTree.sz)) (UKTree.sz))))) (UKTree.br 7 (UKTree.kl [(17,[8,15,14,13,12,11,4,3,2,1,0,5,6,7]),(21,[10,15,14,13,12,11,4,3,2,1,0,7,8,9]),(23,[12,3,4,11,10,9,8,7,6,5,0,15,14,13]),(29,[14,9,8,7,6,5,0,1,2,3,4,11,12,13])] (UKTree.sz)) (UKTree.br 10 (UKTree.kl [(20,[10,5,4,3,2,1,6,7,0,15,14,13,12,11])] (UKTree.br 11 (UKTree.kl [(17,[8,15,14,13,12,11,6,1,2,3,4,5,0,7]),(23,[12,3,2,1,6,11,10,9,8,7,0,15,14,13]),(29,[14,9,8,7,0,1,2,3,4,5,6,11,12,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 11 (UKTree.kl [(17,[8,15,14,13,12,11,6,5,4,3,2,1,0,7]),(23,[12,3,4,5,6,11,10,9,8,7,0,15,14,13]),(29,[14,9,8,7,0,1,2,3,4,5,6,11,12,13])] (UKTree.sz)) (UKTree.sz))))) (UKTree.br 2 (UKTree.br 7 (UKTree.kl [(10,[6,1,2,3,4,11,12,13,14,15,0,9,8,7]),(17,[8,15,14,13,12,11,4,3,2,1,0,5,6,7]),(23,[12,3,4,11,10,9,8,7,6,5,0,15,14,13]),(29,[14,9,8,7,6,5,0,1,2,3,4,11,12,13])] (UKTree.sz)) (UKTree.br 10 (UKTree.kl [(24,[12,5,4,3,2,1,6,7,8,9,0,15,14,13])] (UKTree.br 11 (UKTree.kl [(17,[8,15,14,13,12,11,6,1,2,3,4,5,0,9]),(20,[10,5,4,3,2,1,6,11,12,13,14,15,0,9]),(21,[10,15,14,13,12,11,6,1,2,3,4,5,0,9])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 11 (UKTree.kl [(17,[8,15,14,13,12,11,6,5,4,3,2,1,0,9]),(21,[10,15,14,13,12,11,6,5,4,3,2,1,0,9])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 7 (UKTree.kl [(17,[8,15,14,13,12,11,4,3,2,1,0,5,6,7]),(23,[12,3,4,11,10,9,8,7,6,5,0,15,14,13]),(29,[14,9,8,7,6,5,0,1,2,3,4,11,12,13])] (UKTree.sz)) (UKTree.br 10 (UKTree.br 11 (UKTree.br 17 (UKTree.kl [(20,[10,5,4,3,2,1,6,7,8,15,14,13,12,11]),(23,[12,3,2,1,0,5,6,11,10,9,8,15,14,13]),(24,[12,5,4,3,2,1,6,11,10,9,8,15,14,13]),(29,[14,9,8,15,0,1,2,3,4,5,6,11,12,13])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz)) (UKTree.sz))))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_l_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [0] [1,2,6,7,9,10,11,17,20,21,23,24,29] uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_l_r = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_l : UKTree := UKTree.br 3 uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_l_l uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_l_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [0] [1,2,3,6,7,9,10,11,17,20,21,23,24,29] uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_l = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_l checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([1,2,3,6,7,9,10,11,17,20,21,23,24,29] : List ℕ).filter fun u => u != 3 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 3 u)) = [1,2,6,7,9,10,11,20,21,24] := by decide
  have h2 : (([1,2,3,6,7,9,10,11,17,20,21,23,24,29] : List ℕ).filter fun u => u != 3) = [1,2,6,7,9,10,11,17,20,21,23,24,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_l_l, ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_l_r⟩
private def uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_l : UKTree := UKTree.br 6 (UKTree.br 9 (UKTree.kl [(26,[14,3,2,1,0,11,10,9,8,7,6,5,4,15])] (UKTree.sz)) (UKTree.br 1 (UKTree.kl [(10,[6,1,2,3,4,9,10,11,12,13,14,15,0,7]),(26,[14,3,2,1,0,7,6,5,4,9,10,11,12,13])] (UKTree.sz)) (UKTree.br 2 (UKTree.br 7 (UKTree.kl [(10,[6,1,2,3,4,11,12,13,14,15,0,9,8,7]),(26,[14,3,2,1,0,9,8,7,6,5,4,11,12,13])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz)))) (UKTree.br 9 (UKTree.kl [(26,[14,3,2,1,0,11,10,9,8,7,6,5,4,15])] (UKTree.br 2 (UKTree.kl [(11,[6,11,12,13,14,15,4,3,2,1,0,9,8,7]),(14,[8,1,0,9,10,11,12,13,14,15,4,5,6,7]),(24,[12,5,6,7,8,9,0,1,2,3,4,15,14,13])] (UKTree.sz)) (UKTree.br 7 (UKTree.br 8 (UKTree.kl [(24,[12,5,6,7,8,9,10,11,0,1,2,3,4,13])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz)))) (UKTree.br 1 (UKTree.br 2 (UKTree.br 7 (UKTree.kl [(10,[6,1,2,3,4,11,12,13,14,15,0,9,8,7]),(21,[10,15,14,13,12,11,4,3,2,1,0,7,8,9]),(26,[14,3,2,1,0,9,8,7,6,5,4,11,12,13])] (UKTree.br 8 (UKTree.kl [(20,[10,5,6,7,8,9,0,1,2,3,4,13,12,11]),(24,[12,5,6,7,8,9,10,11,0,1,2,3,4,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 8 (UKTree.kl [(10,[6,1,2,3,4,13,14,15,0,11,10,9,8,7]),(20,[10,5,6,7,8,9,0,1,2,3,4,13,12,11]),(24,[12,5,6,7,8,9,10,11,0,1,2,3,4,13]),(26,[14,3,2,1,0,11,10,9,8,7,6,5,4,13])] (UKTree.sz)) (UKTree.br 10 (UKTree.kl [(20,[10,5,4,3,2,1,6,7,0,15,14,13,12,11]),(24,[12,5,4,3,2,1,6,7,8,9,0,15,14,13]),(26,[14,3,4,5,6,1,0,7,8,9,10,11,12,13])] (UKTree.sz)) (UKTree.br 11 (UKTree.kl [(14,[8,1,2,3,4,5,6,11,12,13,14,15,0,7]),(21,[10,15,14,13,12,11,6,5,4,3,2,1,0,9])] (UKTree.sz)) (UKTree.sz))))) (UKTree.br 7 (UKTree.kl [(21,[10,15,14,13,12,11,4,3,2,1,0,7,8,9])] (UKTree.br 8 (UKTree.kl [(10,[6,1,2,3,4,13,14,15,0,11,10,9,8,7]),(24,[12,5,6,7,8,9,10,11,0,1,2,3,4,13]),(26,[14,3,2,1,0,11,10,9,8,7,6,5,4,13])] (UKTree.sz)) (UKTree.br 10 (UKTree.kl [(20,[10,5,4,3,2,1,6,7,0,15,14,13,12,11]),(24,[12,5,4,11,10,9,8,7,6,1,0,15,14,13]),(26,[14,3,2,1,6,5,4,11,10,9,8,7,0,15])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 8 (UKTree.kl [(10,[6,1,2,3,4,13,14,15,0,11,10,9,8,7]),(24,[12,5,6,7,8,9,10,11,0,1,2,3,4,13]),(26,[14,3,2,1,0,11,10,9,8,7,6,5,4,13])] (UKTree.sz)) (UKTree.br 10 (UKTree.kl [(20,[10,5,4,3,2,1,6,7,0,15,14,13,12,11]),(26,[14,3,4,5,6,1,0,7,8,9,10,11,12,13])] (UKTree.sz)) (UKTree.sz))))) (UKTree.br 2 (UKTree.br 7 (UKTree.kl [(10,[6,1,2,3,4,11,12,13,14,15,0,9,8,7]),(26,[14,3,2,1,0,9,8,7,6,5,4,11,12,13])] (UKTree.br 8 (UKTree.kl [(20,[10,5,6,7,8,9,0,1,2,3,4,13,12,11]),(24,[12,5,6,7,8,9,10,11,0,1,2,3,4,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 8 (UKTree.kl [(10,[6,1,2,3,4,13,14,15,0,11,10,9,8,7]),(20,[10,5,6,7,8,9,0,1,2,3,4,13,12,11]),(24,[12,5,6,7,8,9,10,11,0,1,2,3,4,13]),(26,[14,3,2,1,0,11,10,9,8,7,6,5,4,13])] (UKTree.sz)) (UKTree.br 10 (UKTree.kl [(24,[12,5,4,3,2,1,6,7,8,9,0,15,14,13])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 7 (UKTree.br 8 (UKTree.kl [(10,[6,1,2,3,4,13,14,15,0,11,10,9,8,7]),(24,[12,5,6,7,8,9,10,11,0,1,2,3,4,13]),(26,[14,3,2,1,0,11,10,9,8,7,6,5,4,13])] (UKTree.sz)) (UKTree.br 10 (UKTree.kl [(20,[10,5,4,11,12,13,14,15,0,1,6,7,8,9]),(21,[10,15,14,13,12,11,4,3,2,1,6,7,8,9]),(24,[12,5,4,11,10,9,8,7,6,1,0,15,14,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 8 (UKTree.kl [(10,[6,1,2,3,4,13,14,15,0,11,10,9,8,7]),(24,[12,5,6,7,8,9,10,11,0,1,2,3,4,13]),(26,[14,3,2,1,0,11,10,9,8,7,6,5,4,13])] (UKTree.sz)) (UKTree.sz))))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [3] [1,2,6,7,8,9,10,11,14,20,21,24,26] uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_l : UKTree := UKTree.br 9 (UKTree.br 2 (UKTree.br 7 (UKTree.kl [(26,[14,3,2,1,0,9,8,7,6,5,4,11,12,13])] (UKTree.br 8 (UKTree.kl [(20,[10,5,6,7,8,9,0,1,2,3,4,13,12,11])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 8 (UKTree.kl [(20,[10,5,6,7,8,9,0,1,2,3,4,13,12,11])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 7 (UKTree.br 8 (UKTree.br 17 (UKTree.kl [(20,[10,5,6,7,8,15,0,1,2,3,4,13,12,11]),(26,[14,3,2,1,0,15,8,7,6,5,4,11,12,13])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz)) (UKTree.sz))) (UKTree.br 1 (UKTree.kl [(10,[6,1,2,3,4,9,10,11,12,13,14,15,0,7]),(17,[8,15,14,13,12,11,10,9,4,3,2,1,0,7]),(26,[14,3,2,1,0,7,6,5,4,9,10,11,12,13])] (UKTree.br 2 (UKTree.br 7 (UKTree.kl [(21,[10,15,14,13,12,11,4,3,2,1,0,7,8,9])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz))) (UKTree.br 2 (UKTree.br 7 (UKTree.kl [(10,[6,1,2,3,4,11,12,13,14,15,0,9,8,7]),(26,[14,3,2,1,0,9,8,7,6,5,4,11,12,13])] (UKTree.br 8 (UKTree.kl [(20,[10,5,6,7,8,9,0,1,2,3,4,13,12,11])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 8 (UKTree.kl [(20,[10,5,6,7,8,9,0,1,2,3,4,13,12,11])] (UKTree.br 10 (UKTree.kl [(17,[8,15,0,9,10,11,12,13,4,3,2,1,6,7]),(21,[10,15,0,9,8,7,6,1,2,3,4,13,12,11]),(23,[12,3,2,1,6,5,4,13,14,15,0,9,10,11]),(26,[14,3,2,1,6,5,4,13,12,11,10,9,0,15])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 10 (UKTree.kl [(17,[8,15,14,13,12,11,10,9,4,3,2,1,6,7]),(20,[10,5,4,9,8,7,6,1,0,15,14,13,12,11])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 7 (UKTree.br 8 (UKTree.br 10 (UKTree.kl [(17,[8,15,14,13,12,11,10,9,4,3,2,1,6,7]),(20,[10,5,4,9,8,7,6,1,0,15,14,13,12,11]),(21,[10,15,14,13,12,11,4,3,2,1,6,7,8,9]),(23,[12,3,4,11,10,9,8,7,6,1,0,15,14,13]),(26,[14,3,4,13,12,11,10,9,8,7,6,1,0,15])] (UKTree.sz)) (UKTree.br 17 (UKTree.kl [(20,[10,5,6,7,8,15,0,1,2,3,4,13,12,11]),(23,[12,3,2,1,0,15,8,7,6,5,4,9,10,11]),(26,[14,3,2,1,0,15,8,7,6,5,4,11,12,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 10 (UKTree.kl [(17,[8,15,14,13,12,11,10,9,4,3,2,1,6,7]),(20,[10,5,4,9,8,7,6,1,0,15,14,13,12,11]),(21,[10,15,14,13,12,11,4,3,2,1,6,7,8,9]),(23,[12,3,4,11,10,9,8,7,6,1,0,15,14,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 8 (UKTree.br 10 (UKTree.kl [(17,[8,15,14,13,12,11,10,9,4,3,2,1,6,7]),(20,[10,5,4,9,8,7,6,1,0,15,14,13,12,11]),(23,[12,3,4,13,14,15,0,1,6,7,8,9,10,11]),(26,[14,3,4,13,12,11,10,9,8,7,6,1,0,15])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz)))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [6] [1,2,7,8,9,10,17,20,21,23,26,29] uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_l : UKTree := UKTree.br 2 (UKTree.kl [(11,[6,11,12,13,14,15,4,3,2,1,0,9,8,7]),(14,[8,1,0,9,10,11,12,13,14,15,4,5,6,7]),(24,[12,5,6,7,8,9,0,1,2,3,4,15,14,13])] (UKTree.br 7 (UKTree.kl [(26,[14,3,2,1,0,9,8,7,6,5,4,11,12,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 7 (UKTree.br 8 (UKTree.br 11 (UKTree.kl [(21,[10,15,0,1,2,3,4,13,12,11,6,7,8,9]),(29,[14,9,8,7,6,11,12,13,4,3,2,1,0,15])] (UKTree.br 14 (UKTree.kl [(20,[10,5,6,7,8,1,2,3,4,15,14,13,12,11]),(24,[12,5,6,11,10,9,8,1,2,3,4,15,14,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 14 (UKTree.kl [(20,[10,5,6,7,8,1,2,3,4,15,14,13,12,11]),(29,[14,9,10,11,12,13,4,5,6,7,8,1,0,15])] (UKTree.sz)) (UKTree.br 17 (UKTree.kl [(20,[10,5,6,7,8,15,0,1,2,3,4,13,12,11]),(26,[14,3,2,1,0,15,8,7,6,5,4,11,12,13])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 11 (UKTree.br 14 (UKTree.kl [(20,[10,5,6,7,8,1,2,3,4,15,14,13,12,11]),(21,[10,15,14,13,12,11,6,5,4,3,2,1,8,9]),(24,[12,5,6,11,10,9,8,1,2,3,4,15,14,13])] (UKTree.sz)) (UKTree.br 17 (UKTree.kl [(26,[14,3,2,1,0,15,8,7,6,5,4,11,12,13]),(29,[14,9,8,15,0,1,2,3,4,5,6,11,12,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 14 (UKTree.kl [(20,[10,5,6,7,8,1,2,3,4,15,14,13,12,11])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 8 (UKTree.br 11 (UKTree.kl [(21,[10,15,0,1,2,3,4,13,12,11,6,7,8,9]),(29,[14,9,8,7,6,11,12,13,4,3,2,1,0,15])] (UKTree.sz)) (UKTree.br 14 (UKTree.kl [(20,[10,5,6,7,8,1,2,3,4,15,14,13,12,11]),(29,[14,9,10,11,12,13,4,5,6,7,8,1,0,15])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 11 (UKTree.br 14 (UKTree.kl [(20,[10,5,6,7,8,1,2,3,4,15,14,13,12,11]),(21,[10,15,14,13,12,11,6,5,4,3,2,1,8,9]),(24,[12,5,6,11,10,9,8,1,2,3,4,15,14,13])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [9] [2,7,8,11,14,17,20,21,24,26,29] uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_l_l : UKTree := UKTree.br 7 (UKTree.kl [(10,[6,1,2,3,4,11,12,13,14,15,0,9,8,7]),(21,[10,15,14,13,12,11,4,3,2,1,0,7,8,9]),(26,[14,3,2,1,0,9,8,7,6,5,4,11,12,13])] (UKTree.br 8 (UKTree.kl [(20,[10,5,6,7,8,9,0,1,2,3,4,13,12,11])] (UKTree.br 11 (UKTree.kl [(14,[8,1,2,3,4,5,6,11,12,13,14,15,0,7]),(17,[8,15,14,13,4,3,2,1,0,7,6,11,10,9]),(23,[12,3,2,1,0,7,8,9,10,11,6,5,4,13]),(24,[12,5,6,11,10,9,8,7,0,1,2,3,4,13]),(29,[14,9,8,7,0,1,2,3,4,5,6,11,12,13])] (UKTree.sz)) (UKTree.br 14 (UKTree.kl [(29,[14,9,10,11,12,13,4,3,2,1,8,7,0,15])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 11 (UKTree.kl [(14,[8,1,2,3,4,5,6,11,12,13,14,15,0,7]),(17,[8,15,14,13,12,11,6,5,4,3,2,1,0,7]),(23,[12,3,4,5,6,11,10,9,8,7,0,15,14,13]),(29,[14,9,8,7,0,1,2,3,4,5,6,11,12,13])] (UKTree.sz)) (UKTree.br 14 (UKTree.kl [(20,[10,5,4,3,2,1,8,7,0,15,14,13,12,11])] (UKTree.sz)) (UKTree.sz))))) (UKTree.br 8 (UKTree.kl [(20,[10,5,6,7,8,9,0,1,2,3,4,13,12,11])] (UKTree.br 10 (UKTree.kl [(11,[6,11,10,9,8,7,0,15,14,13,4,3,2,1]),(17,[8,15,0,7,6,1,2,3,4,13,12,11,10,9]),(21,[10,15,0,9,8,7,6,1,2,3,4,13,12,11]),(23,[12,3,2,1,6,5,4,13,14,15,0,9,10,11]),(24,[12,5,4,3,2,1,6,7,8,9,0,15,14,13]),(26,[14,3,2,1,6,5,4,13,12,11,10,9,0,15]),(29,[14,9,10,11,12,13,4,3,2,1,6,7,0,15])] (UKTree.sz)) (UKTree.br 11 (UKTree.kl [(14,[8,1,2,3,4,5,6,11,12,13,14,15,0,7]),(17,[8,15,14,13,4,3,2,1,0,7,6,11,10,9]),(21,[10,15,0,1,2,3,4,13,12,11,6,7,8,9]),(23,[12,3,2,1,0,7,8,9,10,11,6,5,4,13]),(24,[12,5,6,11,10,9,8,7,0,1,2,3,4,13]),(26,[14,3,2,1,0,7,8,9,10,11,6,5,4,13]),(29,[14,9,8,7,0,1,2,3,4,5,6,11,12,13])] (UKTree.sz)) (UKTree.br 14 (UKTree.kl [(26,[14,3,4,5,6,7,0,1,8,9,10,11,12,13]),(29,[14,9,10,11,12,13,4,3,2,1,8,7,0,15])] (UKTree.sz)) (UKTree.br 17 (UKTree.kl [(26,[14,3,4,5,6,7,0,15,8,9,10,11,12,13]),(29,[14,9,10,11,12,13,4,3,2,1,0,7,8,15])] (UKTree.sz)) (UKTree.sz)))))) (UKTree.br 10 (UKTree.kl [(20,[10,5,4,3,2,1,6,7,0,15,14,13,12,11]),(24,[12,5,4,3,2,1,6,7,8,9,0,15,14,13]),(26,[14,3,4,5,6,1,0,7,8,9,10,11,12,13])] (UKTree.br 11 (UKTree.kl [(14,[8,1,2,3,4,5,6,11,12,13,14,15,0,7]),(17,[8,15,14,13,12,11,6,5,4,3,2,1,0,7]),(21,[10,15,14,13,12,11,6,5,4,3,2,1,0,9]),(23,[12,3,2,1,6,11,10,9,8,7,0,15,14,13]),(29,[14,9,8,7,0,1,2,3,4,5,6,11,12,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 11 (UKTree.kl [(14,[8,1,2,3,4,5,6,11,12,13,14,15,0,7]),(17,[8,15,14,13,12,11,6,5,4,3,2,1,0,7]),(21,[10,15,14,13,12,11,6,5,4,3,2,1,0,9]),(23,[12,3,4,5,6,11,10,9,8,7,0,15,14,13]),(29,[14,9,8,7,0,1,2,3,4,5,6,11,12,13])] (UKTree.sz)) (UKTree.br 14 (UKTree.kl [(20,[10,5,4,3,2,1,8,7,0,15,14,13,12,11]),(26,[14,3,4,5,6,7,0,1,8,9,10,11,12,13])] (UKTree.sz)) (UKTree.br 17 (UKTree.kl [(20,[10,5,4,3,2,1,0,7,8,15,14,13,12,11]),(26,[14,3,4,5,6,7,0,15,8,9,10,11,12,13])] (UKTree.sz)) (UKTree.sz))))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_l_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [2,1] [7,8,10,11,14,17,20,21,23,24,26,29] uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_l_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_l_r : UKTree := UKTree.br 7 (UKTree.kl [(21,[10,15,14,13,12,11,4,3,2,1,0,7,8,9])] (UKTree.br 8 (UKTree.br 10 (UKTree.kl [(11,[6,11,10,9,8,7,0,15,14,13,4,3,2,1]),(17,[8,15,0,7,6,1,2,3,4,13,12,11,10,9]),(20,[10,5,4,3,2,1,6,7,0,15,14,13,12,11]),(23,[12,3,4,11,10,9,8,7,6,1,0,15,14,13]),(24,[12,5,4,11,10,9,8,7,6,1,0,15,14,13]),(26,[14,3,2,1,6,5,4,11,10,9,8,7,0,15]),(29,[14,9,10,11,12,13,4,3,2,1,6,7,0,15])] (UKTree.sz)) (UKTree.br 11 (UKTree.kl [(14,[8,1,2,3,4,5,6,11,12,13,14,15,0,7]),(17,[8,15,14,13,4,3,2,1,0,7,6,11,10,9]),(20,[10,5,6,11,12,13,4,3,2,1,0,7,8,9]),(23,[12,3,2,1,0,7,8,9,10,11,6,5,4,13]),(24,[12,5,6,11,10,9,8,7,0,1,2,3,4,13]),(26,[14,3,2,1,0,7,8,9,10,11,6,5,4,13]),(29,[14,9,8,7,0,1,2,3,4,5,6,11,12,13])] (UKTree.sz)) (UKTree.br 14 (UKTree.kl [(20,[10,5,4,3,2,1,8,7,0,15,14,13,12,11]),(26,[14,3,2,1,8,9,10,11,4,5,6,7,0,15]),(29,[14,9,10,11,12,13,4,3,2,1,8,7,0,15])] (UKTree.sz)) (UKTree.br 17 (UKTree.kl [(20,[10,5,4,3,2,1,0,7,8,15,14,13,12,11]),(26,[14,3,2,1,0,7,6,5,4,11,10,9,8,15]),(29,[14,9,10,11,12,13,4,3,2,1,0,7,8,15])] (UKTree.sz)) (UKTree.sz))))) (UKTree.br 10 (UKTree.kl [(20,[10,5,4,3,2,1,6,7,0,15,14,13,12,11]),(23,[12,3,4,11,10,9,8,7,6,1,0,15,14,13]),(24,[12,5,4,11,10,9,8,7,6,1,0,15,14,13]),(26,[14,3,2,1,6,5,4,11,10,9,8,7,0,15])] (UKTree.sz)) (UKTree.br 11 (UKTree.kl [(14,[8,1,2,3,4,5,6,11,12,13,14,15,0,7]),(17,[8,15,14,13,12,11,6,5,4,3,2,1,0,7]),(23,[12,3,4,5,6,11,10,9,8,7,0,15,14,13]),(29,[14,9,8,7,0,1,2,3,4,5,6,11,12,13])] (UKTree.sz)) (UKTree.br 14 (UKTree.kl [(20,[10,5,4,3,2,1,8,7,0,15,14,13,12,11]),(26,[14,3,2,1,8,9,10,11,4,5,6,7,0,15])] (UKTree.sz)) (UKTree.sz)))))) (UKTree.br 8 (UKTree.br 10 (UKTree.kl [(11,[6,11,10,9,8,7,0,15,14,13,4,3,2,1]),(17,[8,15,0,7,6,1,2,3,4,13,12,11,10,9]),(20,[10,5,4,3,2,1,6,7,0,15,14,13,12,11]),(23,[12,3,4,13,14,15,0,1,6,7,8,9,10,11]),(24,[12,5,4,13,14,15,0,1,6,7,8,9,10,11]),(26,[14,3,4,5,6,1,0,7,8,9,10,11,12,13]),(29,[14,9,10,11,12,13,4,3,2,1,6,7,0,15])] (UKTree.sz)) (UKTree.br 11 (UKTree.kl [(14,[8,1,2,3,4,5,6,11,12,13,14,15,0,7]),(17,[8,15,14,13,4,3,2,1,0,7,6,11,10,9]),(20,[10,5,6,11,12,13,4,3,2,1,0,7,8,9]),(21,[10,15,0,1,2,3,4,13,12,11,6,7,8,9]),(23,[12,3,2,1,0,7,8,9,10,11,6,5,4,13]),(24,[12,5,6,11,10,9,8,7,0,1,2,3,4,13]),(26,[14,3,2,1,0,7,8,9,10,11,6,5,4,13]),(29,[14,9,8,7,0,1,2,3,4,5,6,11,12,13])] (UKTree.sz)) (UKTree.br 14 (UKTree.kl [(20,[10,5,4,3,2,1,8,7,0,15,14,13,12,11]),(26,[14,3,4,5,6,7,0,1,8,9,10,11,12,13]),(29,[14,9,10,11,12,13,4,3,2,1,8,7,0,15])] (UKTree.sz)) (UKTree.br 17 (UKTree.kl [(20,[10,5,4,3,2,1,0,7,8,15,14,13,12,11]),(26,[14,3,4,5,6,7,0,15,8,9,10,11,12,13]),(29,[14,9,10,11,12,13,4,3,2,1,0,7,8,15])] (UKTree.sz)) (UKTree.sz))))) (UKTree.br 10 (UKTree.kl [(20,[10,5,4,3,2,1,6,7,0,15,14,13,12,11]),(26,[14,3,4,5,6,1,0,7,8,9,10,11,12,13])] (UKTree.br 11 (UKTree.kl [(14,[8,1,2,3,4,5,6,11,12,13,14,15,0,7]),(17,[8,15,14,13,12,11,6,5,4,3,2,1,0,7]),(23,[12,3,2,1,6,11,10,9,8,7,0,15,14,13]),(29,[14,9,8,7,0,1,2,3,4,5,6,11,12,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 11 (UKTree.kl [(14,[8,1,2,3,4,5,6,11,12,13,14,15,0,7]),(17,[8,15,14,13,12,11,6,5,4,3,2,1,0,7]),(23,[12,3,4,5,6,11,10,9,8,7,0,15,14,13]),(29,[14,9,8,7,0,1,2,3,4,5,6,11,12,13])] (UKTree.sz)) (UKTree.br 14 (UKTree.kl [(20,[10,5,4,3,2,1,8,7,0,15,14,13,12,11]),(26,[14,3,4,5,6,7,0,1,8,9,10,11,12,13])] (UKTree.sz)) (UKTree.sz)))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_l_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [1] [7,8,10,11,14,17,20,21,23,24,26,29] uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_l_r = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_l : UKTree := UKTree.br 2 uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_l_l uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_l_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [1] [2,7,8,10,11,14,17,20,21,23,24,26,29] uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_l = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_l checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([2,7,8,10,11,14,17,20,21,23,24,26,29] : List ℕ).filter fun u => u != 2 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 2 u)) = [7,8,10,11,14,17,20,21,23,24,26,29] := by decide
  have h2 : (([2,7,8,10,11,14,17,20,21,23,24,26,29] : List ℕ).filter fun u => u != 2) = [7,8,10,11,14,17,20,21,23,24,26,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_l_l, ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_l_r⟩
private def uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_l : UKTree := UKTree.br 7 (UKTree.kl [(10,[6,1,2,3,4,11,12,13,14,15,0,9,8,7]),(26,[14,3,2,1,0,9,8,7,6,5,4,11,12,13])] (UKTree.br 8 (UKTree.kl [(20,[10,5,6,7,8,9,0,1,2,3,4,13,12,11])] (UKTree.br 11 (UKTree.kl [(14,[8,1,2,3,4,5,6,11,12,13,14,15,0,9]),(17,[8,15,14,13,4,3,2,1,0,9,10,11,6,7]),(21,[10,15,0,1,2,3,4,13,12,11,6,7,8,9]),(29,[14,9,8,7,6,11,12,13,4,3,2,1,0,15])] (UKTree.sz)) (UKTree.br 14 (UKTree.kl [(21,[10,15,14,13,12,11,4,5,6,7,8,1,0,9]),(29,[14,9,10,11,12,13,4,5,6,7,8,1,0,15])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 11 (UKTree.kl [(14,[8,1,2,3,4,5,6,11,12,13,14,15,0,9]),(17,[8,15,14,13,12,11,6,5,4,3,2,1,0,9]),(21,[10,15,14,13,12,11,6,5,4,3,2,1,0,9])] (UKTree.sz)) (UKTree.br 14 (UKTree.kl [(20,[10,5,4,3,2,1,8,9,0,15,14,13,12,11]),(21,[10,15,14,13,12,11,4,5,6,7,8,1,0,9])] (UKTree.sz)) (UKTree.sz))))) (UKTree.br 8 (UKTree.kl [(20,[10,5,6,7,8,9,0,1,2,3,4,13,12,11])] (UKTree.br 10 (UKTree.kl [(17,[8,15,0,9,10,11,12,13,4,3,2,1,6,7]),(21,[10,15,0,9,8,7,6,1,2,3,4,13,12,11]),(23,[12,3,2,1,6,5,4,13,14,15,0,9,10,11]),(24,[12,5,4,3,2,1,6,7,8,9,0,15,14,13]),(26,[14,3,2,1,6,5,4,13,12,11,10,9,0,15])] (UKTree.sz)) (UKTree.br 11 (UKTree.kl [(14,[8,1,2,3,4,5,6,11,12,13,14,15,0,9]),(17,[8,15,14,13,4,3,2,1,0,9,10,11,6,7]),(21,[10,15,0,1,2,3,4,13,12,11,6,7,8,9]),(29,[14,9,8,7,6,11,12,13,4,3,2,1,0,15])] (UKTree.sz)) (UKTree.br 14 (UKTree.kl [(26,[14,3,4,5,6,7,8,1,0,9,10,11,12,13]),(29,[14,9,10,11,12,13,4,5,6,7,8,1,0,15])] (UKTree.sz)) (UKTree.sz))))) (UKTree.br 10 (UKTree.kl [(24,[12,5,4,3,2,1,6,7,8,9,0,15,14,13])] (UKTree.br 11 (UKTree.kl [(14,[8,1,2,3,4,5,6,11,12,13,14,15,0,9]),(17,[8,15,14,13,12,11,6,5,4,3,2,1,0,9]),(20,[10,5,4,3,2,1,6,11,12,13,14,15,0,9]),(21,[10,15,14,13,12,11,6,5,4,3,2,1,0,9])] (UKTree.sz)) (UKTree.br 14 (UKTree.kl [(20,[10,5,4,3,2,1,8,9,0,15,14,13,12,11]),(26,[14,3,4,5,6,7,8,1,0,9,10,11,12,13])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 11 (UKTree.kl [(14,[8,1,2,3,4,5,6,11,12,13,14,15,0,9]),(17,[8,15,14,13,12,11,6,5,4,3,2,1,0,9]),(21,[10,15,14,13,12,11,6,5,4,3,2,1,0,9])] (UKTree.sz)) (UKTree.br 14 (UKTree.kl [(20,[10,5,4,3,2,1,8,9,0,15,14,13,12,11]),(26,[14,3,4,5,6,7,8,1,0,9,10,11,12,13])] (UKTree.sz)) (UKTree.sz)))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_l : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [2] [7,8,10,11,14,17,20,21,23,24,26,29] uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_l = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r : UKTree := UKTree.br 7 (UKTree.br 8 (UKTree.br 10 (UKTree.kl [(20,[10,5,4,11,12,13,14,15,0,1,6,7,8,9]),(21,[10,15,14,13,12,11,4,3,2,1,6,7,8,9]),(23,[12,3,4,11,10,9,8,7,6,1,0,15,14,13]),(24,[12,5,4,11,10,9,8,7,6,1,0,15,14,13]),(26,[14,3,4,13,12,11,10,9,8,7,6,1,0,15])] (UKTree.sz)) (UKTree.br 11 (UKTree.kl [(21,[10,15,0,1,2,3,4,13,12,11,6,7,8,9]),(29,[14,9,8,7,6,11,12,13,4,3,2,1,0,15])] (UKTree.br 14 (UKTree.kl [(23,[12,3,4,5,6,11,10,9,8,1,0,15,14,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 14 (UKTree.kl [(29,[14,9,10,11,12,13,4,5,6,7,8,1,0,15])] (UKTree.br 17 (UKTree.kl [(20,[10,5,6,7,8,15,0,1,2,3,4,13,12,11]),(26,[14,3,2,1,0,15,8,7,6,5,4,11,12,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 17 (UKTree.kl [(20,[10,5,6,7,8,15,0,1,2,3,4,13,12,11]),(26,[14,3,2,1,0,15,8,7,6,5,4,11,12,13])] (UKTree.sz)) (UKTree.sz))))) (UKTree.br 10 (UKTree.kl [(20,[10,5,4,11,12,13,14,15,0,1,6,7,8,9]),(21,[10,15,14,13,12,11,4,3,2,1,6,7,8,9]),(23,[12,3,4,11,10,9,8,7,6,1,0,15,14,13]),(24,[12,5,4,11,10,9,8,7,6,1,0,15,14,13])] (UKTree.sz)) (UKTree.br 11 (UKTree.br 14 (UKTree.kl [(21,[10,15,14,13,12,11,6,5,4,3,2,1,8,9]),(23,[12,3,4,5,6,11,10,9,8,1,0,15,14,13])] (UKTree.sz)) (UKTree.br 17 (UKTree.kl [(26,[14,3,2,1,0,15,8,7,6,5,4,11,12,13]),(29,[14,9,8,15,0,1,2,3,4,5,6,11,12,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 14 (UKTree.br 17 (UKTree.kl [(26,[14,3,2,1,0,15,8,7,6,5,4,11,12,13])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz))))) (UKTree.br 8 (UKTree.br 10 (UKTree.kl [(23,[12,3,4,13,14,15,0,1,6,7,8,9,10,11]),(24,[12,5,4,13,14,15,0,1,6,7,8,9,10,11]),(26,[14,3,4,13,12,11,10,9,8,7,6,1,0,15])] (UKTree.sz)) (UKTree.br 11 (UKTree.kl [(21,[10,15,0,1,2,3,4,13,12,11,6,7,8,9]),(29,[14,9,8,7,6,11,12,13,4,3,2,1,0,15])] (UKTree.sz)) (UKTree.br 14 (UKTree.kl [(29,[14,9,10,11,12,13,4,5,6,7,8,1,0,15])] (UKTree.sz)) (UKTree.sz)))) (UKTree.br 10 (UKTree.br 11 (UKTree.br 14 (UKTree.kl [(21,[10,15,14,13,12,11,6,5,4,3,2,1,8,9]),(23,[12,3,4,5,6,11,10,9,8,1,0,15,14,13])] (UKTree.sz)) (UKTree.br 17 (UKTree.kl [(20,[10,5,4,3,2,1,6,7,8,15,14,13,12,11]),(24,[12,5,4,3,2,1,6,11,10,9,8,15,14,13]),(26,[14,3,4,5,6,1,0,15,8,9,10,11,12,13]),(29,[14,9,8,15,0,1,2,3,4,5,6,11,12,13])] (UKTree.sz)) (UKTree.sz))) (UKTree.br 14 (UKTree.br 17 (UKTree.kl [(20,[10,5,4,3,2,1,6,7,8,15,14,13,12,11]),(26,[14,3,4,5,6,1,0,15,8,9,10,11,12,13])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz))) (UKTree.br 11 (UKTree.br 14 (UKTree.kl [(21,[10,15,14,13,12,11,6,5,4,3,2,1,8,9]),(23,[12,3,4,5,6,11,10,9,8,1,0,15,14,13])] (UKTree.sz)) (UKTree.sz)) (UKTree.sz))))
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [] [7,8,10,11,14,17,20,21,23,24,26,29] uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r = true := by decide
private def uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r : UKTree := UKTree.br 2 uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_l uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [] [2,7,8,10,11,14,17,20,21,23,24,26,29] uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([2,7,8,10,11,14,17,20,21,23,24,26,29] : List ℕ).filter fun u => u != 2 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 2 u)) = [7,8,10,11,14,17,20,21,23,24,26,29] := by decide
  have h2 : (([2,7,8,10,11,14,17,20,21,23,24,26,29] : List ℕ).filter fun u => u != 2) = [7,8,10,11,14,17,20,21,23,24,26,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_l, ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r⟩
private def uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r : UKTree := UKTree.br 1 uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_l uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [] [1,2,7,8,10,11,14,17,20,21,23,24,26,29] uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([1,2,7,8,10,11,14,17,20,21,23,24,26,29] : List ℕ).filter fun u => u != 1 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 1 u)) = [2,7,8,10,11,14,17,20,21,23,24,26,29] := by decide
  have h2 : (([1,2,7,8,10,11,14,17,20,21,23,24,26,29] : List ℕ).filter fun u => u != 1) = [2,7,8,10,11,14,17,20,21,23,24,26,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_l, ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r⟩
private def uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r : UKTree := UKTree.br 9 uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_l uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [] [1,2,7,8,9,10,11,14,17,20,21,23,24,26,29] uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([1,2,7,8,9,10,11,14,17,20,21,23,24,26,29] : List ℕ).filter fun u => u != 9 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 9 u)) = [2,7,8,11,14,17,20,21,24,26,29] := by decide
  have h2 : (([1,2,7,8,9,10,11,14,17,20,21,23,24,26,29] : List ℕ).filter fun u => u != 9) = [1,2,7,8,10,11,14,17,20,21,23,24,26,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_l, ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r⟩
private def uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r : UKTree := UKTree.br 6 uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_l uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [] [1,2,6,7,8,9,10,11,14,17,20,21,23,24,26,29] uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([1,2,6,7,8,9,10,11,14,17,20,21,23,24,26,29] : List ℕ).filter fun u => u != 6 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 6 u)) = [1,2,7,8,9,10,17,20,21,23,26,29] := by decide
  have h2 : (([1,2,6,7,8,9,10,11,14,17,20,21,23,24,26,29] : List ℕ).filter fun u => u != 6) = [1,2,7,8,9,10,11,14,17,20,21,23,24,26,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_l, ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r_r⟩
private def uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r : UKTree := UKTree.br 3 uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_l uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [] [1,2,3,6,7,8,9,10,11,14,17,20,21,23,24,26,29] uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([1,2,3,6,7,8,9,10,11,14,17,20,21,23,24,26,29] : List ℕ).filter fun u => u != 3 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 3 u)) = [1,2,6,7,8,9,10,11,14,20,21,24,26] := by decide
  have h2 : (([1,2,3,6,7,8,9,10,11,14,17,20,21,23,24,26,29] : List ℕ).filter fun u => u != 3) = [1,2,6,7,8,9,10,11,14,17,20,21,23,24,26,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_l, ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r_r⟩
private def uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r : UKTree := UKTree.br 0 uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_l uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [] [0,1,2,3,6,7,8,9,10,11,14,17,20,21,23,24,26,29] uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,1,2,3,6,7,8,9,10,11,14,17,20,21,23,24,26,29] : List ℕ).filter fun u => u != 0 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 0 u)) = [1,2,3,6,7,9,10,11,17,20,21,23,24,29] := by decide
  have h2 : (([0,1,2,3,6,7,8,9,10,11,14,17,20,21,23,24,26,29] : List ℕ).filter fun u => u != 0) = [1,2,3,6,7,8,9,10,11,14,17,20,21,23,24,26,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_l, ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r_r⟩
private def uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r : UKTree := UKTree.br 25 uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_l uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [] [0,1,2,3,6,7,8,9,10,11,14,17,20,21,23,24,25,26,29] uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,1,2,3,6,7,8,9,10,11,14,17,20,21,23,24,25,26,29] : List ℕ).filter fun u => u != 25 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 25 u)) = [0,1,2,3,6,8,9,10,11,14,21,23,24,26] := by decide
  have h2 : (([0,1,2,3,6,7,8,9,10,11,14,17,20,21,23,24,25,26,29] : List ℕ).filter fun u => u != 25) = [0,1,2,3,6,7,8,9,10,11,14,17,20,21,23,24,26,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_l, ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r_r⟩
private def uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r : UKTree := UKTree.br 22 uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_l uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [] [0,1,2,3,6,7,8,9,10,11,14,17,20,21,22,23,24,25,26,29] uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,1,2,3,6,7,8,9,10,11,14,17,20,21,22,23,24,25,26,29] : List ℕ).filter fun u => u != 22 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 22 u)) = [0,1,3,6,7,9,10,11,14,17,20,23,24,25,29] := by decide
  have h2 : (([0,1,2,3,6,7,8,9,10,11,14,17,20,21,22,23,24,25,26,29] : List ℕ).filter fun u => u != 22) = [0,1,2,3,6,7,8,9,10,11,14,17,20,21,23,24,25,26,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_l, ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r_r⟩
private def uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r : UKTree := UKTree.br 16 uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_l uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [] [0,1,2,3,6,7,8,9,10,11,14,16,17,20,21,22,23,24,25,26,29] uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,1,2,3,6,7,8,9,10,11,14,16,17,20,21,22,23,24,25,26,29] : List ℕ).filter fun u => u != 16 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 16 u)) = [0,1,3,6,7,8,9,10,14,17,20,22,23,25,26,29] := by decide
  have h2 : (([0,1,2,3,6,7,8,9,10,11,14,16,17,20,21,22,23,24,25,26,29] : List ℕ).filter fun u => u != 16) = [0,1,2,3,6,7,8,9,10,11,14,17,20,21,22,23,24,25,26,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_l, ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r_r⟩
private def uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r : UKTree := UKTree.br 15 uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_l uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [] [0,1,2,3,6,7,8,9,10,11,14,15,16,17,20,21,22,23,24,25,26,29] uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,1,2,3,6,7,8,9,10,11,14,15,16,17,20,21,22,23,24,25,26,29] : List ℕ).filter fun u => u != 15 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 15 u)) = [0,2,3,6,8,9,11,14,16,17,21,22,23,24,25,26,29] := by decide
  have h2 : (([0,1,2,3,6,7,8,9,10,11,14,15,16,17,20,21,22,23,24,25,26,29] : List ℕ).filter fun u => u != 15) = [0,1,2,3,6,7,8,9,10,11,14,16,17,20,21,22,23,24,25,26,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_l, ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r_r⟩
private def uk_tree_sv_7_1_2_r_r_r_r_r_r_r : UKTree := UKTree.br 27 uk_tree_sv_7_1_2_r_r_r_r_r_r_r_l uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [] [0,1,2,3,6,7,8,9,10,11,14,15,16,17,20,21,22,23,24,25,26,27,29] uk_tree_sv_7_1_2_r_r_r_r_r_r_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_r_r_r_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,1,2,3,6,7,8,9,10,11,14,15,16,17,20,21,22,23,24,25,26,27,29] : List ℕ).filter fun u => u != 27 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 27 u)) = [0,2,3,6,8,9,11,14,15,16,20,21,22,24,25,26,29] := by decide
  have h2 : (([0,1,2,3,6,7,8,9,10,11,14,15,16,17,20,21,22,23,24,25,26,27,29] : List ℕ).filter fun u => u != 27) = [0,1,2,3,6,7,8,9,10,11,14,15,16,17,20,21,22,23,24,25,26,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_l, ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r_r⟩
private def uk_tree_sv_7_1_2_r_r_r_r_r_r : UKTree := UKTree.br 19 uk_tree_sv_7_1_2_r_r_r_r_r_r_l uk_tree_sv_7_1_2_r_r_r_r_r_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [] [0,1,2,3,6,7,8,9,10,11,14,15,16,17,19,20,21,22,23,24,25,26,27,29] uk_tree_sv_7_1_2_r_r_r_r_r_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_r_r_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,1,2,3,6,7,8,9,10,11,14,15,16,17,19,20,21,22,23,24,25,26,27,29] : List ℕ).filter fun u => u != 19 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 19 u)) = [0,1,3,6,7,9,10,15,16,17,20,21,22,23,25,26,27,29] := by decide
  have h2 : (([0,1,2,3,6,7,8,9,10,11,14,15,16,17,19,20,21,22,23,24,25,26,27,29] : List ℕ).filter fun u => u != 19) = [0,1,2,3,6,7,8,9,10,11,14,15,16,17,20,21,22,23,24,25,26,27,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_l, ok_uk_tree_sv_7_1_2_r_r_r_r_r_r_r⟩
private def uk_tree_sv_7_1_2_r_r_r_r_r : UKTree := UKTree.br 18 uk_tree_sv_7_1_2_r_r_r_r_r_l uk_tree_sv_7_1_2_r_r_r_r_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [] [0,1,2,3,6,7,8,9,10,11,14,15,16,17,18,19,20,21,22,23,24,25,26,27,29] uk_tree_sv_7_1_2_r_r_r_r_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_r_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,1,2,3,6,7,8,9,10,11,14,15,16,17,18,19,20,21,22,23,24,25,26,27,29] : List ℕ).filter fun u => u != 18 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 18 u)) = [0,2,3,6,8,9,10,11,14,15,16,19,20,21,22,24,25,26,27] := by decide
  have h2 : (([0,1,2,3,6,7,8,9,10,11,14,15,16,17,18,19,20,21,22,23,24,25,26,27,29] : List ℕ).filter fun u => u != 18) = [0,1,2,3,6,7,8,9,10,11,14,15,16,17,19,20,21,22,23,24,25,26,27,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_r_r_l, ok_uk_tree_sv_7_1_2_r_r_r_r_r_r⟩
private def uk_tree_sv_7_1_2_r_r_r_r : UKTree := UKTree.br 13 uk_tree_sv_7_1_2_r_r_r_r_l uk_tree_sv_7_1_2_r_r_r_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [] [0,1,2,3,6,7,8,9,10,11,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,29] uk_tree_sv_7_1_2_r_r_r_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_r_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,1,2,3,6,7,8,9,10,11,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,29] : List ℕ).filter fun u => u != 13 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 13 u)) = [0,1,3,6,7,9,10,11,15,16,17,18,19,20,21,22,23,25,27,29] := by decide
  have h2 : (([0,1,2,3,6,7,8,9,10,11,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,29] : List ℕ).filter fun u => u != 13) = [0,1,2,3,6,7,8,9,10,11,14,15,16,17,18,19,20,21,22,23,24,25,26,27,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_r_l, ok_uk_tree_sv_7_1_2_r_r_r_r_r⟩
private def uk_tree_sv_7_1_2_r_r_r : UKTree := UKTree.br 28 uk_tree_sv_7_1_2_r_r_r_l uk_tree_sv_7_1_2_r_r_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [] [0,1,2,3,6,7,8,9,10,11,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] uk_tree_sv_7_1_2_r_r_r = true := by
  unfold uk_tree_sv_7_1_2_r_r_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,1,2,3,6,7,8,9,10,11,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] : List ℕ).filter fun u => u != 28 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 28 u)) = [0,1,3,6,7,9,10,13,15,16,17,18,19,20,22,23,25,26,27,29] := by decide
  have h2 : (([0,1,2,3,6,7,8,9,10,11,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] : List ℕ).filter fun u => u != 28) = [0,1,2,3,6,7,8,9,10,11,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_r_l, ok_uk_tree_sv_7_1_2_r_r_r_r⟩
private def uk_tree_sv_7_1_2_r_r : UKTree := UKTree.br 12 uk_tree_sv_7_1_2_r_r_l uk_tree_sv_7_1_2_r_r_r
private lemma ok_uk_tree_sv_7_1_2_r_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [] [0,1,2,3,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] uk_tree_sv_7_1_2_r_r = true := by
  unfold uk_tree_sv_7_1_2_r_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,1,2,3,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] : List ℕ).filter fun u => u != 12 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 12 u)) = [0,2,3,6,8,9,10,11,13,14,15,16,18,19,21,22,24,25,26,27,28] := by decide
  have h2 : (([0,1,2,3,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] : List ℕ).filter fun u => u != 12) = [0,1,2,3,6,7,8,9,10,11,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_r_l, ok_uk_tree_sv_7_1_2_r_r_r⟩
private def uk_tree_sv_7_1_2_r : UKTree := UKTree.br 5 uk_tree_sv_7_1_2_r_l uk_tree_sv_7_1_2_r_r
private lemma ok_uk_tree_sv_7_1_2_r : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [] [0,1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] uk_tree_sv_7_1_2_r = true := by
  unfold uk_tree_sv_7_1_2_r checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] : List ℕ).filter fun u => u != 5 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 5 u)) = [0,3,6,7,10,11,13,15,16,18,19,20,22,23,28] := by decide
  have h2 : (([0,1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] : List ℕ).filter fun u => u != 5) = [0,1,2,3,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_r_l, ok_uk_tree_sv_7_1_2_r_r⟩
private def uk_tree_sv_7_1_2 : UKTree := UKTree.br 4 uk_tree_sv_7_1_2_l uk_tree_sv_7_1_2_r
private lemma ok_uk_tree_sv_7_1_2 : checkUKTree 7 8 8 [0,1] c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 [] [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] uk_tree_sv_7_1_2 = true := by
  unfold uk_tree_sv_7_1_2 checkUKTree
  rw [Bool.and_eq_true]
  have h1 : (([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] : List ℕ).filter fun u => u != 4 && !(isOrbPairBad c0_adj_7_1 uk_surv_sv_7_1_2 uk_pwits_sv_7_1_2 4 u)) = [2,3,5,6,9,12,14,15,18,19,21,22,25,26,27,29] := by decide
  have h2 : (([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] : List ℕ).filter fun u => u != 4) = [0,1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] := by decide
  rw [h1, h2]
  exact ⟨ok_uk_tree_sv_7_1_2_l, ok_uk_tree_sv_7_1_2_r⟩
private def uk_sv_7_1_2 : UKOrbitCert := ⟨3, uk_surv_sv_7_1_2, uk_kill1_sv_7_1_2, uk_pwits_sv_7_1_2, uk_tree_sv_7_1_2⟩
private lemma ok_cov_sv_7_1_2 :
    (filterRange2D (1 <<< (7 + 1 - 6)) 64 fun mk =>
      isDfreeMask (7 + 1) 1 mk && (popcntL (7 + 1) mk == 2) && isCanonRotMask (7 + 1) mk).all
        (fun sm => sm == uk_sv_7_1_2.sMask || orbs_sv_7_1_2.any fun o => o.sMask == sm && o.tMask == 0) = true := by decide

private lemma ok_orbs_sv_7_1_2 :
    orbs_sv_7_1_2.all (fun o => checkOrbitCert 7 1 24 [] c0_b1_7_1 c0_adj_7_1 o) = true := by decide

private lemma ok_uk_sv_7_1_2 :
    checkUKOrbitCert 7 24 c0_b1_7_1 c0_adj_7_1 uk_sv_7_1_2 = true := by
  unfold checkUKOrbitCert uk_sv_7_1_2
  dsimp only
  simp only [Bool.and_eq_true]
  have hpre : ((List.range (allChords (7 + 1)).length).all (fun idx =>
      uk_surv_sv_7_1_2.contains idx || c0_b1_7_1.any (fun p => p.1 == idx) || uk_kill1_sv_7_1_2.any (fun p => p.1 == idx)) &&
      uk_surv_sv_7_1_2.all (fun idx => idx < (allChords (7 + 1)).length) &&
      uk_kill1_sv_7_1_2.all (fun p => p.1 < (allChords (7 + 1)).length && checkRecipe 7 1 (maskToList (7 + 1) 3) [] [] [(allChords (7 + 1)).getD p.1 (0, 0)] p.2) &&
      uk_pwits_sv_7_1_2.all (fun t =>
        t.1 < uk_surv_sv_7_1_2.length && t.2.1 < uk_surv_sv_7_1_2.length &&
        checkRecipe 7 1 (maskToList (7 + 1) 3) [] [] [(allChords (7 + 1)).getD (uk_surv_sv_7_1_2.getD t.1 0) (0, 0), (allChords (7 + 1)).getD (uk_surv_sv_7_1_2.getD t.2.1 0) (0, 0)] t.2.2)) = true := by decide
  simp only [Bool.and_eq_true] at hpre
  have hS_eq : maskToList (7 + 1) 3 = [0,1] := by decide
  have hR_eq : List.range uk_surv_sv_7_1_2.length = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29] := by decide
  refine ⟨hpre, ?_⟩
  rw [hS_eq, hR_eq]
  exact ok_uk_tree_sv_7_1_2

private def orbs_sv_7_1_3 : List OrbitCert := [
  ⟨19, 0, [3,4,8,9,14,17,22,24,25,30,31,35,36,39,43,44,46], [(1,2392577),(2,2392585),(7,1343617),(10,2130049),(15,1344001),(16,1344009),(18,2130441),(21,1344009),(23,2130433),(28,2130433),(29,2130441),(32,1081857),(37,1081857),(38,1081865),(45,2392577)], [(1,6,4391425),(2,13,3342849),(5,8,6750729),(5,15,6095369),(8,15,7143937),(9,14,328193)], PTree.cl [[2,13],[4,7],[5,8,15],[0,10],[9,14],[1,6,16],[3,11],[12]]⟩,
  ⟨25, 0, [2,3,4,7,8,16,18,21,24,29,30,35,36,38,39,43,46], [(1,2392577),(9,1343873),(10,1344001),(14,1343873),(15,1344001),(17,2130305),(22,2130305),(23,2130433),(25,2130457),(28,2130433),(31,1081729),(32,1081857),(37,1081857),(44,2392449),(45,2392577)], [(3,7,3604865),(3,13,3342849),(5,11,2032129),(5,14,6095361),(7,13,5439873),(8,15,328065),(11,14,5177857)], PTree.cl [[8,15],[4,6],[3,7,13],[0,10],[1,12],[5,11,14],[2,9],[16]]⟩
]
private lemma ok_sv_7_1_3 : checkEntryOrbs 7 1 24 3 0 [] c0_b1_7_1 c0_adj_7_1 orbs_sv_7_1_3 = true := by decide

private def orbs_sv_7_1_4 : List OrbitCert := [
  ⟨51, 0, [4,8,9,14,25,30,31,36], [(1,2392577),(2,2392705),(3,2392713),(7,1343617),(10,2130049),(15,1344001),(16,1344129),(17,1344137),(18,2130441),(21,1344009),(22,1344137),(23,2130433),(24,2130569),(28,2130433),(29,2130561),(32,1081857),(35,2130569),(37,1081857),(38,1081985),(39,1081993),(43,1081985),(44,1081993),(45,2392577),(46,2392705)], [], PTree.sz⟩
]
private lemma ok_sv_7_1_4 : checkEntryOrbs 7 1 24 4 0 [] c0_b1_7_1 c0_adj_7_1 orbs_sv_7_1_4 = true := by decide

private def orbs_sv_7_2_2 : List OrbitCert := [
  ⟨3, 0, [2,3,4,10,17,18,19,25,26,27,28,33,34,35,36,41,42,43,44,50,51,52,58,59,60], [(9,1343617),(11,2130049)], [], PTree.cl [[0,3,6],[7,12,14],[16,20,24],[2,5,9],[11,13,18],[8,19],[1,23],[4,10,21],[15,17,22]]⟩,
  ⟨17, 0, [2,3,4,9,10,19,25,28,34,35,36,41,42,51,60], [(11,1344005),(17,1344005),(18,1344001),(26,2130433),(27,2130437),(33,2130437),(43,1081861),(44,1081857),(50,1081857),(52,2392577),(58,2392577),(59,2392581)], [(0,8,5308929),(1,6,197121),(2,13,4653569),(4,10,6095361),(5,7,6750721)], PTree.cl [[1,4,6,10],[0,3,8],[5,7],[9,14],[2,13],[11,12]]⟩
]
private lemma ok_sv_7_2_2 : checkEntryOrbs 7 2 27 2 0 [] c0_b1_7_2 c0_adj_7_2 orbs_sv_7_2_2 = true := by decide

private def orbs_sv_7_2_3 : List OrbitCert := [
  ⟨35, 0, [4,10,17,35,36,42,43], [(2,2392713),(3,2392717),(9,1343617),(11,2130049),(18,1344133),(19,1344129),(25,1344129),(26,1344137),(27,2130561),(28,2130573),(33,2130561),(34,2130569),(41,2130573),(44,1081989),(50,1081989),(51,1081985),(52,1081993),(58,1081993),(59,2392705),(60,2392713)], [], PTree.cl [[1],[4],[5],[0,6],[2,3]]⟩
]
private lemma ok_sv_7_2_3 : checkEntryOrbs 7 2 23 3 0 [] c0_b1_7_2 c0_adj_7_2 orbs_sv_7_2_3 = true := by decide

private def orbs_sv_8_1_2 : List OrbitCert := [
  ⟨3, 0, [1,2,3,4,5,9,10,11,16,17,18,19,20,21,24,25,26,27,28,29,32,33,34,35,36,37,40,41,42,43,44,45,48,49,50,51,52,53,57,58,59,60,61], [(8,1343617),(12,2130049)], [(0,5,4391041),(1,6,4391041),(2,7,4391041),(5,7,5701761),(5,10,2031745),(5,14,2031745),(5,17,4784257),(5,21,4784257),(5,30,1769601),(5,40,4259969),(6,11,2031745),(6,15,2031745),(6,22,4784257),(6,26,4784257),(6,31,1769601),(6,35,1769601),(6,41,4259969),(7,12,2031745),(7,16,2031745),(7,27,4784257),(7,36,1769601),(7,39,1769601),(7,42,4259969)], PTree.br 5 (PTree.cl [[19],[8,18],[12,34],[39],[16,41],[23],[20,26],[36],[3,33],[32],[38],[6,11],[35],[15,37],[31],[2,24],[4,27],[28,42]]) (PTree.br 6 (PTree.cl [[40],[0,38],[17],[4,42],[21],[28],[37],[8,14],[20],[24],[7,16],[36],[12,13],[39],[19,25],[9,23],[3,29],[32,33]]) (PTree.br 7 (PTree.cl [[22],[33],[0,18],[17],[1,19],[13],[4,34],[20,26],[41],[10,28],[15,29],[40],[9,31],[21],[25],[37],[8,14],[24,30]]) (PTree.br 15 (PTree.cl [[31],[17,35],[2,24],[0,11],[8,18],[33,38],[14,20],[1,19],[12,13],[22,23],[3,26],[32,41],[4,27],[28,42],[16,30],[34,39],[10,36]]) (PTree.br 16 (PTree.cl [[12,13],[39],[4,27],[8,14],[20,26],[36],[32,33],[3,29],[9,23],[19,25],[2,24],[28,42],[31,37],[21,35],[0,38],[11,17],[18,40]]) (PTree.cl [[19,25],[12,13],[1,23],[9,31],[27,37],[4,34],[10,39],[3,22],[2,28],[21,42],[11,29],[0,18],[35,40],[17,38],[32,33],[8,14],[24,30],[20,26],[36,41]])))))⟩,
  ⟨9, 0, [1,2,3,4,5,8,9,11,12,17,18,19,21,24,25,27,28,29,32,33,34,35,37,40,41,42,43,44,45,48,49,50,51,52,53,57,59,60,61], [(10,1343873),(16,1343873),(20,2130305),(26,2130305),(36,1081729),(58,2392449)], [(0,13,2949505),(4,11,4391297),(5,13,3604865),(6,17,6095233),(7,20,2032001),(8,12,6750593),(8,35,7537025),(9,22,6095233),(10,27,6095233),(11,31,8192385),(12,35,7143809),(14,24,4784513),(19,26,1376641)], PTree.cl [[9,22,28],[1,6,17],[0,5,13],[8,12,35],[15,16],[18,23],[3,30],[4,11,31],[7,20,21],[29,37],[10,27,33],[2,25],[14,24,36],[19,26,32],[34,38]]⟩,
  ⟨17, 0, [2,3,4,5,8,9,10,12,16,18,19,20,21,24,25,26,28,29,32,34,35,36,40,41,42,44,45,48,49,50,51,52,53,57,58,60,61], [(1,2392577),(11,1344001),(17,1344001),(27,2130433),(33,2130433),(37,1081857),(43,1081857),(59,2392577)], [(2,33,1114625),(3,15,4391425),(4,25,3342849),(5,13,3604993),(7,16,6750721),(10,21,983553),(11,16,6750721),(13,19,590337),(14,29,5440001),(17,34,7143937),(18,30,5440001),(22,30,1376769),(23,26,5177857),(27,31,5177857)], PTree.cl [[4,8,25],[12,17,34],[2,28,33],[7,11,16],[0,20],[18,22,30],[5,13,19],[27,31,35],[10,21],[1,6],[14,29],[3,15],[9,24],[23,26,32],[36]]⟩
]
private lemma ok_sv_8_1_2 : checkEntryOrbs 8 1 37 2 0 [] c0_b1_8_1 c0_adj_8_1 orbs_sv_8_1_2 = true := by decide

private def orbs_sv_8_1_3 : List OrbitCert := [
  ⟨19, 0, [3,4,5,9,10,16,19,20,25,26,28,29,32,35,36,40,41,42,45,48,49,50,51,52,53,57,58,60,61], [(1,2392577),(2,2392585),(8,1343617),(11,1344001),(12,2130049),(17,1344001),(18,1344009),(21,2130441),(24,1344009),(27,2130433),(33,2130433),(34,2130441),(37,1081857),(43,1081857),(44,1081865),(59,2392577)], [(2,22,4653569),(3,12,3604993),(3,18,3342849),(6,11,6750721),(6,26,7537161),(7,14,983561),(11,26,7143937),(12,18,8192521),(13,25,328193),(16,21,1376769),(19,23,5177857),(22,28,1245705)], PTree.cl [[3,12,18],[5,10],[0,4],[6,11,26],[7,14],[13,25],[1,20],[8,24],[15,19,23],[9,27],[16,17,21],[2,22,28]]⟩,
  ⟨35, 0, [1,4,5,9,10,11,16,17,20,21,24,26,27,29,32,33,35,36,37,42,43,48,49,52,53,57,58,59,61], [(2,2392705),(3,2392713),(8,1343617),(12,2130049),(18,1344129),(19,1344137),(25,1344137),(28,2130569),(34,2130561),(40,2130561),(41,2130569),(44,1081985),(45,1081993),(50,1081985),(51,1081993),(60,2392705)], [(0,11,2949761),(0,14,2949761),(1,14,197249),(2,15,4391553),(2,24,4653705),(2,26,1114761),(3,23,3342977),(4,14,3605121),(4,24,3342977),(5,11,2031745),(6,14,3605121),(6,23,3342985),(7,14,3605129),(8,13,6750849),(9,14,2687625),(12,14,2687617),(12,17,6750849),(14,16,590473),(14,17,3998337),(14,18,3998345),(14,19,4784777),(14,20,8192641),(14,21,4784769),(14,27,3080833),(15,22,4784777),(15,25,5440129),(16,26,8192649),(18,27,7144065),(19,25,328321),(20,26,328321),(24,26,5964425)], PTree.br 14 (PTree.cl [[5,11],[8,13],[15,22,25],[3,23],[2,24,26],[28]]) (PTree.cl [[4,24],[1,5],[3,7],[6,10,23],[0,11],[8,9,13],[12,17],[18,27],[16,20,26],[21,22],[19,25],[2,15,28]])⟩,
  ⟨25, 0, [2,3,4,5,8,9,12,18,19,21,24,25,28,34,35,40,41,42,44,45,48,49,50,51,52,53,57,60,61], [(1,2392577),(10,1343873),(11,1344001),(16,1343873),(17,1344001),(20,2130305),(26,2130305),(27,2130433),(29,2130457),(32,1344025),(33,2130433),(36,1081729),(37,1081857),(43,1081857),(58,2392449),(59,2392577)], [(0,11,197121),(3,8,4391297),(4,10,3604865),(4,18,3342849),(6,12,983425),(6,26,7537025),(7,19,6095361),(7,25,1769857),(8,16,2032129),(8,22,8192385),(10,18,5439873),(12,26,328065),(15,23,1376769),(16,22,1376769),(20,23,5177729)], PTree.cl [[6,12,26],[5,9],[4,10,18],[0,11],[1,17],[13,14],[2,21],[7,19,25],[3,8,16,22],[28],[15,20,23],[24,27]]⟩,
  ⟨73, 0, [1,2,4,5,8,9,11,12,18,21,24,25,27,28,29,32,33,35,42,44,45,48,49,50,52,53,59], [(3,2392833),(10,1343873),(16,1343873),(17,2392857),(19,1344257),(20,2130305),(26,2130305),(34,1344281),(36,1081729),(37,2130713),(40,1344281),(41,2130689),(43,2130713),(51,1082113),(57,1082113),(58,2392449),(60,1082137),(61,2392833)], [(0,10,2949505),(1,12,197377),(4,10,3604865),(5,14,6095233),(7,23,6095233),(12,17,4391705),(13,19,7799577),(15,21,3605273),(15,25,3343129),(19,26,7144193),(21,25,983809)], PTree.cl [[3,7,23],[0,4,10],[5,9,14],[1,12,17],[13,19,26],[15,21,25],[2,6],[11,16],[20],[22],[8,18],[24]]⟩
]
private lemma ok_sv_8_1_3 : checkEntryOrbs 8 1 30 3 0 [] c0_b1_8_1 c0_adj_8_1 orbs_sv_8_1_3 = true := by decide

private def orbs_sv_8_1_4 : List OrbitCert := [
  ⟨51, 0, [4,5,9,10,16,20,26,29,32,35,36,42,48,49,52,53,57,58,61], [(1,2392577),(2,2392705),(3,2392713),(8,1343617),(11,1344001),(12,2130049),(17,1344001),(18,1344129),(19,1344137),(21,2130441),(24,1344009),(25,1344137),(27,2130433),(28,2130569),(33,2130433),(34,2130561),(37,1081857),(40,2130561),(41,2130569),(43,1081857),(44,1081985),(45,1081993),(50,1081985),(51,1081993),(59,2392577),(60,2392705)], [(1,6,4391425),(2,16,6881921),(3,15,3342977),(4,8,3605121),(4,14,3342985),(4,17,6881921),(5,7,6750849),(8,14,5440009),(8,17,5440009),(14,17,5964297)], PTree.cl [[4,8,14,17],[5,7],[2,16],[3,15],[9],[10],[0,13],[11,18],[1,6],[12]]⟩
]
private lemma ok_sv_8_1_4 : checkEntryOrbs 8 1 28 4 0 [] c0_b1_8_1 c0_adj_8_1 orbs_sv_8_1_4 = true := by decide

private def orbs_sv_8_2_2 : List OrbitCert := [
  ⟨3, 0, [2,3,4,5,11,12,19,20,21,22,28,29,30,31,32,37,38,39,40,41,46,47,48,49,50,55,56,57,58,59,65,66,67,68,74,75,76,77], [(10,1343617),(13,2130049)], [(0,5,4391041),(4,9,2031745),(4,11,2031745),(4,13,4784257),(4,16,4784257),(4,29,1769601),(4,31,1769601),(4,33,4259969),(4,35,4259969),(5,12,2031745),(5,15,2031745),(5,17,4784257),(5,20,4784257),(5,32,1769601),(5,34,1769601),(5,36,4259969)], PTree.br 4 (PTree.cl [[19],[3,37],[22],[6,18],[5,12],[15],[32],[34],[2,23],[25,26]]) (PTree.br 5 (PTree.sz) (PTree.br 11 (PTree.cl [[25],[29],[2,13],[9],[18],[31],[10,15],[12,14],[1,19],[3,28],[22,30],[32,37],[8,34],[21]]) (PTree.br 12 (PTree.cl [[34],[3,20],[10,15],[19],[22],[32],[6,18],[2,13],[25,33],[16,29],[9,23],[26,31],[35]]) (PTree.br 22 (PTree.cl [[3],[15,24],[14,19],[32],[34],[6,18],[2,13],[25,33],[16,29],[9,23],[26,31],[35]]) (PTree.br 32 (PTree.cl [[15],[3,30],[0,19],[34],[6,18],[2,13],[25,33],[16,29],[9,23],[26,31],[35]]) (PTree.br 2 (PTree.cl [[25],[0,9],[6,18],[29],[31],[10,15],[3,37],[21,34],[30],[1,19],[8],[14],[28]]) (PTree.br 18 (PTree.cl [[9,26],[20,25],[29],[31],[10,15],[3,37],[21,34],[30],[1,19],[8],[14],[28]]) (PTree.cl [[15,24],[0,9],[3,20],[25,27],[19,36],[7,29],[17,31],[16,37],[6,10],[8,33],[1,26],[13,14],[21,23],[28,35],[30,34]]))))))))⟩,
  ⟨17, 0, [2,3,4,5,10,11,21,22,28,29,32,39,40,41,46,47,48,55,56,58,59,65,66,68,76,77], [(12,1344005),(13,1344001),(19,1344005),(20,1344001),(30,2130433),(31,2130437),(37,2130433),(38,2130437),(49,1081861),(50,1081857),(57,1081857),(67,2392577),(74,2392577),(75,2392581)], [(0,8,197125),(0,11,5308929),(2,9,4391425),(2,19,4653569),(3,22,4653569),(4,8,3604993),(4,13,3342849),(5,7,590337),(6,15,2032129),(6,22,7537153),(7,10,6750721),(7,21,8192513),(8,11,590337),(9,19,8192513),(10,21,7143937),(14,19,1376769),(15,22,1376769),(17,20,5177861)], PTree.cl [[0,4,8,11,13],[5,7,10,21],[12,23],[1,16],[3,6,15,22],[18,25],[2,9,14,19],[17,20,24]]⟩,
  ⟨33, 0, [3,4,5,10,11,12,19,22,29,30,32,37,40,41,47,48,49,55,56,59,66,67,74,77], [(2,2392709),(13,1344133),(20,1344133),(21,1344129),(28,1344129),(31,2130561),(38,2130561),(39,2130565),(46,2130565),(50,1081989),(57,1081989),(58,1081985),(65,1081985),(68,2392705),(75,2392705),(76,2392709)], [(0,19,459397),(1,11,197249),(2,21,4653697),(3,8,3605121),(4,19,3342977),(5,11,7799429),(7,12,6750849),(9,13,6750849),(15,22,328321),(17,20,1376897)], PTree.cl [[1,5,11],[0,4,19],[7,12,16],[14,15,22],[2,21,23],[3,6,8],[9,10,13],[17,18,20]]⟩
]
private lemma ok_sv_8_2_2 : checkEntryOrbs 8 2 35 2 0 [] c0_b1_8_2 c0_adj_8_2 orbs_sv_8_2_2 = true := by decide

private def orbs_sv_8_2_3 : List OrbitCert := [
  ⟨35, 0, [4,5,11,12,19,30,37,40,41,48,49,55,56,67,74,77], [(2,2392713),(3,2392717),(10,1343617),(13,2130049),(20,1344133),(21,1344129),(22,1344137),(28,1344129),(29,1344137),(31,2130561),(32,2130573),(38,2130561),(39,2130569),(46,2130569),(47,2130573),(50,1081989),(57,1081989),(58,1081985),(59,1081993),(65,1081985),(66,1081993),(68,2392705),(75,2392705),(76,2392713)], [(1,13,4653697),(2,6,3605121),(5,8,6750849),(5,14,5440137),(8,14,7144073)], PTree.cl [[2,6],[4,7],[5,8,14],[9,15],[1,13],[0,10],[3,11],[12]]⟩,
  ⟨49, 0, [3,4,5,10,11,22,29,32,40,47,48,55,56,59,66,77], [(2,2392709),(12,1344005),(13,1344001),(19,1344005),(20,1344001),(21,1344129),(28,1344129),(30,2130433),(31,2130561),(37,2130433),(38,2130561),(39,2130565),(41,2130593),(46,1344161),(49,1081861),(50,1081857),(57,1081857),(58,1081985),(65,1081985),(67,2392577),(68,2392705),(74,2392577),(75,2392705),(76,2392709)], [(3,6,3605121),(3,13,3342849),(5,8,983553),(6,13,6095361),(11,14,1376897)], PTree.cl [[5,8],[4,7],[3,6,13],[1,12],[0,10],[11,14],[2,9],[15]]⟩
]
private lemma ok_sv_8_2_3 : checkEntryOrbs 8 2 28 3 0 [] c0_b1_8_2 c0_adj_8_2 orbs_sv_8_2_3 = true := by decide

private def orbs_sv_8_2_4 : List OrbitCert := [
  ⟨99, 0, [5,11,12,19,41,48,49,56], [(2,2392833),(3,2392841),(4,2392845),(10,1343617),(13,2130049),(20,1344133),(21,1344129),(22,1344257),(28,1344129),(29,1344257),(30,1344265),(31,2130561),(32,2130697),(37,1344265),(38,2130561),(39,2130689),(40,2130701),(46,2130689),(47,2130697),(50,2130729),(55,1344297),(57,1081989),(58,1081985),(59,1082113),(65,1081985),(66,1082113),(67,1082121),(68,2392705),(74,1082121),(75,2392705),(76,2392833),(77,2392841)], [], PTree.sz⟩
]
private lemma ok_sv_8_2_4 : checkEntryOrbs 8 2 28 4 0 [] c0_b1_8_2 c0_adj_8_2 orbs_sv_8_2_4 = true := by decide

private def orb_sv_9_1_2_0 : OrbitCert := ⟨3, 0, [1,2,3,4,5,6,10,11,12,13,18,19,20,21,22,23,24,27,28,29,30,31,32,33,36,37,38,39,40,41,42,45,46,47,48,49,50,51,54,55,56,57,58,59,60,63,64,65,66,67,68,69,73,74,75,76,77,78], [(9,1343617),(14,2130049)], [(0,6,4391041),(1,7,4391041),(2,8,4391041),(3,9,4391041),(6,8,5701761),(6,12,2031745),(6,17,2031745),(6,21,4784257),(6,26,4784257),(6,36,1769601),(6,54,4259969),(7,9,5701761),(7,13,2031745),(7,18,2031745),(7,27,4784257),(7,32,4784257),(7,37,1769601),(7,42,1769601),(7,55,4259969),(8,14,2031745),(8,19,2031745),(8,33,4784257),(8,38,4784257),(8,43,1769601),(8,48,1769601),(8,56,4259969),(9,15,2031745),(9,20,2031745),(9,39,4784257),(9,49,1769601),(9,53,1769601),(9,57,4259969)], PTree.br 7 (PTree.cl [[49],[10,17],[29],[20,47],[15,16],[53],[25,51],[44],[34,56],[4,38],[45,46],[5,39],[40,57],[3,8],[11,23],[28,35],[6,30],[0,14],[21,52],[24,31],[26,43],[48,54],[19,50]]) (PTree.br 8 (PTree.cl [[26],[5,57],[40],[24,31],[50],[18,35],[22,54],[0,52],[21],[10,17],[29,36],[12,34],[4,41],[45,46],[11,23],[30,37],[15,16],[1,20],[9,49],[27,53],[25,55],[32,44],[51]]) (PTree.br 6 (PTree.cl [[23],[10,22],[28,55],[2,29],[9,15],[41,48],[14,46],[52],[19,50],[24,31],[43],[3,32],[4,33],[34,56],[38,45],[25,37],[18,44],[20,42],[13,49],[47,53],[5,39],[40,57],[51]]) (PTree.br 9 (PTree.cl [[46],[0,22],[5,47],[16,23],[1,28],[27],[2,21],[13,40],[19,41],[33,54],[25,55],[32,44],[51],[10,17],[12,29],[26,43],[24,36],[18,30],[35,42],[11,37],[31,38],[50,56]]) (PTree.br 18 (PTree.br 19 (PTree.cl [[37],[20,42],[21,48],[2,29],[10,17],[0,22],[14,46],[52],[24,31],[43],[13,40],[1,23],[15,16],[27,28],[47,53],[3,32],[39,55],[5,57],[51],[4,33],[34,56],[38,45]]) (PTree.br 20 (PTree.cl [[28],[37],[15,16],[23],[53],[3,32],[5,39],[40,57],[51],[0,14],[21,52],[4,46],[34,41],[38,45],[2,26],[33,50],[31,56],[17,24],[10,22],[48,54],[12,29],[36,43]]) (PTree.br 43 (PTree.cl [[24],[37],[42],[10,22],[2,29],[0,14],[13,40],[21,48],[46,52],[33,54],[1,23],[15,16],[27,28],[47,53],[3,32],[39,55],[5,57],[51],[34,41],[4,38],[45,56]]) (PTree.br 56 (PTree.cl [[37],[38],[42],[33,54],[2,21],[12,29],[41,48],[13,40],[0,14],[10,22],[17,24],[36],[46,52],[1,23],[15,16],[27,28],[47,53],[3,32],[39,55],[5,57],[51]]) (PTree.cl [[37],[42],[13,40],[1,23],[15,16],[27,28],[47,53],[3,32],[39,55],[5,57],[51],[24,31],[10,17],[29,36],[12,34],[38,45],[33,50],[4,41],[2,26],[14,46],[0,22],[21,52],[48,54]]))))) (PTree.br 19 (PTree.br 20 (PTree.cl [[15,16],[53],[21,48],[32,49],[2,29],[3,35],[11,28],[23,30],[5,39],[40,57],[10,17],[0,22],[14,46],[52],[24,31],[43],[25,37],[44,51],[4,33],[34,56],[38,45]]) (PTree.br 32 (PTree.cl [[51],[5,47],[13,40],[21,48],[28,55],[27,53],[35,42],[1,15],[16,23],[11,37],[30],[2,29],[10,17],[0,22],[14,46],[52],[24,31],[43],[4,33],[34,56],[38,45]]) (PTree.cl [[21,48],[2,29],[10,17],[0,22],[14,46],[52],[24,31],[43],[23,30],[15,16],[1,28],[11,37],[44,51],[25,42],[4,33],[34,56],[38,45],[3,35],[27,49],[39,55],[5,47],[13,53],[40,57]]))) (PTree.br 20 (PTree.cl [[15,16],[53],[32,49],[3,35],[11,28],[23,30],[5,39],[40,57],[25,37],[44,51],[0,14],[21,52],[4,46],[34,41],[38,45],[2,26],[33,50],[31,56],[17,24],[10,22],[48,54],[12,29],[36,43]]) (PTree.br 32 (PTree.cl [[51],[5,47],[13,40],[28,55],[27,53],[35,42],[1,15],[16,23],[11,37],[30],[0,14],[21,52],[4,46],[34,41],[38,45],[2,26],[33,50],[31,56],[17,24],[10,22],[48,54],[12,29],[36,43]]) (PTree.br 43 (PTree.cl [[24],[10,22],[2,29],[0,14],[21,48],[46,52],[33,54],[23,30],[15,16],[1,28],[11,37],[44,51],[25,42],[34,41],[4,38],[45,56],[3,35],[27,49],[39,55],[5,47],[13,53],[40,57]]) (PTree.br 56 (PTree.cl [[38],[33,54],[2,21],[12,29],[41,48],[0,14],[10,22],[17,24],[36],[46,52],[23,30],[15,16],[1,28],[11,37],[44,51],[25,42],[3,35],[27,49],[39,55],[5,47],[13,53],[40,57]]) (PTree.cl [[23,30],[15,16],[1,28],[11,37],[44,51],[25,42],[24,31],[10,17],[29,36],[12,34],[3,35],[27,49],[39,55],[5,47],[13,53],[40,57],[38,45],[33,50],[4,41],[2,26],[14,46],[0,22],[21,52],[48,54]]))))))))))⟩
private lemma ok_orb_sv_9_1_2_0 : checkOrbitCert 9 1 44 [] c0_b1_9_1 c0_adj_9_1 orb_sv_9_1_2_0 = true := by decide
private def orb_sv_9_1_2_1 : OrbitCert := ⟨9, 0, [1,2,3,4,5,6,9,10,12,13,14,19,20,21,22,24,27,28,29,31,32,33,36,37,38,39,40,42,45,46,47,48,49,50,51,54,55,56,57,58,59,60,63,64,65,66,67,68,69,73,75,76,77,78], [(11,1343873),(18,1343873),(23,2130305),(30,2130305),(41,1081729),(74,2392449)], [(0,16,2949505),(6,16,3604865),(7,21,6095233),(8,38,7537025),(8,47,1769857),(9,44,7537025),(9,51,1769857),(10,15,6750593),(10,49,7537025),(11,27,6095233),(12,33,6095233),(13,38,8192385),(13,47,1769857),(14,18,5570945),(14,45,6095233),(15,49,7143809),(17,35,4784513),(18,45,5439873),(38,47,1245569),(44,51,1245569)], PTree.cl [[11,27,34],[1,7,21],[0,6,16],[10,15,49],[19,20],[22,28],[4,43],[17,35],[2,24],[12,33,40],[30,31],[42,52],[29,41],[14,18,45,50],[5,36],[8,13,38,47],[25,26],[39,46],[3,32],[23,48],[37,53],[9,44,51]]⟩
private lemma ok_orb_sv_9_1_2_1 : checkOrbitCert 9 1 44 [] c0_b1_9_1 c0_adj_9_1 orb_sv_9_1_2_1 = true := by decide
private def orb_sv_9_1_2_2 : OrbitCert := ⟨17, 0, [2,3,4,5,6,9,10,11,13,14,18,20,21,22,23,24,27,28,29,30,32,33,36,37,39,40,41,45,46,47,48,50,51,54,55,56,57,58,59,60,63,64,65,66,67,68,69,73,74,76,77,78], [(1,2392577),(12,1344001),(19,1344001),(31,2130433),(38,2130433),(42,1081857),(49,1081857),(75,2392577)], [(0,9,7406081),(1,32,459265),(2,47,1114625),(4,24,4391425),(5,31,3342849),(6,16,3604993),(6,22,3604993),(7,14,590337),(8,50,1769985),(9,25,983553),(13,44,6095361),(14,20,6750721),(21,48,7143937),(23,43,5440001),(24,42,8192513),(26,32,8061441),(28,43,1376769),(36,44,8061441)], PTree.cl [[5,10,31],[15,21,48],[17,39],[3,41],[6,16,22],[1,26,32],[7,14,20],[0,9,25],[11,18],[27,33],[8,40,50],[29,30],[38,45],[19,37],[4,24,42],[13,36,44],[23,28,43],[12,35],[46,51],[2,47],[34,49]]⟩
private lemma ok_orb_sv_9_1_2_2 : checkOrbitCert 9 1 44 [] c0_b1_9_1 c0_adj_9_1 orb_sv_9_1_2_2 = true := by decide
private def orb_sv_9_1_2_3 : OrbitCert := ⟨33, 0, [1,3,4,5,6,9,10,11,12,14,18,19,21,22,23,24,27,28,29,30,31,32,33,36,37,38,40,41,42,45,47,48,49,51,54,55,56,58,59,60,63,64,65,66,67,68,69,73,74,75,77,78], [(2,2392705),(13,1344129),(20,1344129),(39,2130561),(46,2130561),(50,1081985),(57,1081985),(76,2392705)], [(0,30,5309057),(0,31,459393),(1,29,2949761),(2,33,459393),(3,47,1114753),(4,44,4653697),(6,14,6357633),(7,29,3605121),(8,33,6095489),(9,26,6750849),(9,32,2163329),(10,23,3605121),(13,45,6095489),(17,22,3998337),(19,28,6750849),(20,27,6750849),(34,43,1376897),(35,39,5177985)], PTree.cl [[6,14,15],[10,16,23],[3,41,47],[35,39,46],[2,8,33],[1,7,29],[11,17,22],[19,28],[9,26,32],[24,37],[4,44],[0,30,31],[5,20,27],[21,49],[13,45],[18,25],[38],[34,43],[40,50],[12,36],[42,48],[51]]⟩
private lemma ok_orb_sv_9_1_2_3 : checkOrbitCert 9 1 44 [] c0_b1_9_1 c0_adj_9_1 orb_sv_9_1_2_3 = true := by decide
private def orbs_sv_9_1_2 : List OrbitCert := [orb_sv_9_1_2_0, orb_sv_9_1_2_1, orb_sv_9_1_2_2, orb_sv_9_1_2_3]
private lemma ok_sv_9_1_2 : checkEntryOrbs 9 1 44 2 0 [] c0_b1_9_1 c0_adj_9_1 orbs_sv_9_1_2 = true := by
  refine checkEntryOrbs_of_parts 9 1 44 2 0 [] c0_b1_9_1 c0_adj_9_1 orbs_sv_9_1_2 (by decide) ?_
  intro o ho; simp only [orbs_sv_9_1_2, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl
  · exact ok_orb_sv_9_1_2_0
  · exact ok_orb_sv_9_1_2_1
  · exact ok_orb_sv_9_1_2_2
  · exact ok_orb_sv_9_1_2_3

private def orb_sv_9_1_3_0 : OrbitCert := ⟨19, 0, [3,4,5,6,10,11,13,18,21,22,23,28,29,30,32,33,36,37,40,41,45,46,47,48,51,54,55,56,57,58,59,60,63,64,65,66,67,68,69,73,74,76,77,78], [(1,2392577),(2,2392585),(9,1343617),(12,1344001),(14,2130049),(19,1344001),(20,1344009),(24,2130441),(27,1344009),(31,2130433),(38,2130433),(39,2130441),(42,1081857),(49,1081857),(50,1081865),(75,2392577)], [(0,16,197121),(0,24,459265),(1,6,4391041),(1,9,1638921),(1,16,4391433),(1,17,4391425),(1,24,4653577),(1,30,4653569),(1,39,1114625),(2,10,1638921),(2,12,4391425),(2,17,4391433),(2,30,4653577),(2,36,4653569),(3,13,4391425),(3,35,4653569),(3,36,4653577),(4,16,3604993),(4,24,3342849),(5,6,5701761),(5,8,2031745),(5,10,590337),(5,11,2031745),(5,17,7799297),(5,20,2032129),(5,21,4784257),(5,24,1769601),(5,29,1769601),(5,30,7537153),(5,39,66049),(5,41,4259969),(6,10,2031745),(6,11,5571073),(6,13,2031745),(6,22,2032129),(6,24,6095361),(6,25,2032129),(6,26,4784257),(6,29,6095361),(6,36,1769601),(6,40,1769601),(6,42,1769985),(6,43,4259969),(7,16,3605001),(7,24,3342857),(8,11,5571081),(8,16,5571073),(8,21,2032129),(8,22,2032137),(8,24,6095369),(8,25,2032137),(8,29,6095369),(8,30,6095361),(8,35,7537161),(8,38,1769985),(8,42,1769993),(9,12,5571081),(9,14,7799305),(9,15,6750721),(9,16,5571081),(9,17,5571073),(9,18,2032137),(9,19,983553),(9,22,2032129),(9,26,2032137),(9,30,6095369),(9,35,6095369),(9,36,6095361),(9,40,7537161),(9,42,1769985),(9,43,1769993),(10,13,5571081),(10,15,6750729),(10,17,5571081),(10,23,2032137),(10,36,6095369),(10,40,6095369),(11,20,2032137),(11,23,4784649),(11,24,6095369),(11,28,5440001),(11,29,5440009),(11,30,7537161),(12,16,5571081),(12,21,2032137),(12,27,4784649),(12,29,8192521),(12,30,6095369),(12,32,4784641),(12,34,5440001),(12,35,5440009),(12,36,7537161),(12,38,1769993),(13,17,5571081),(13,22,2032137),(13,33,4784649),(13,35,8192521),(13,36,6095369),(13,39,5440001),(13,40,5440009),(13,42,1769993),(14,24,983561),(14,39,7143937),(15,24,3867137),(15,40,7143937),(16,18,4784649),(16,19,8192513),(16,22,4784641),(16,24,8192521),(16,25,4784641),(16,26,4784649),(16,29,5440001),(16,30,5440009),(16,34,5440001),(16,35,5440009),(16,42,4260353),(17,23,4784649),(17,26,4784641),(17,30,8192521),(17,32,4784649),(17,35,5440001),(17,36,5440009),(17,39,5440001),(17,40,5440009),(17,43,4260353),(18,24,5177865),(18,39,328193),(19,24,8061441),(20,29,1376769),(21,28,1376769),(22,24,5177857),(22,40,1376769),(23,30,5177865),(24,28,5964289),(24,29,5964297),(24,42,4522497),(25,34,1376769),(26,30,5177857),(27,36,5177865),(28,36,8061441),(29,38,1245705),(30,34,5964289),(30,35,5964297),(30,43,4522497),(32,36,5177857),(34,42,1245697),(35,42,1245705),(36,39,5964289),(36,40,5964297)], PTree.br 17 (PTree.cl [[15],[31],[33],[3,34],[4,16],[18],[0,19],[7,14],[12,28],[8,27],[20,25],[6,22],[37,42]]) (PTree.br 6 (PTree.cl [[15],[33],[3,34],[4,16],[0,19],[7,14],[18,41],[20,30],[12,37],[8,27],[21,28],[31,38]]) (PTree.br 16 (PTree.cl [[10,15,40],[5,14,39],[11,23,28],[2,33],[32,36],[27,43],[3,13],[41],[21,31],[38]]) (PTree.br 9 (PTree.cl [[4,24],[7],[25,32],[37],[0,5],[13,39],[41],[3,34],[8,27],[2,10],[11,23],[20,29],[21,31],[38]]) (PTree.br 24 (PTree.cl [[20,25],[10,23],[12,30,37],[2,33],[32,36],[26,38],[13,39],[41],[34,40],[27,43],[3,35],[21]]) (PTree.br 36 (PTree.cl [[4],[15],[18],[33],[1,30],[7,14],[0,19],[26,38],[31],[43],[5,20],[22,23],[25,34],[35,42],[37]]) (PTree.br 5 (PTree.cl [[4],[7],[15,40],[18],[19],[1,27],[23,42],[31,38],[3,26],[43],[12,37],[2,25],[32,33],[13,34],[35]]) (PTree.br 8 (PTree.cl [[4],[20],[31],[7,14],[10,15],[0,19],[23,28],[12,37],[2,33],[32],[3,34],[43],[1,39],[18,41],[26]]) (PTree.br 12 (PTree.cl [[4],[7,14],[20,25],[11,31],[3,43],[0,19],[10,15,40],[1,39],[18,41],[26],[13,33],[22,23],[42]]) (PTree.br 13 (PTree.cl [[4],[15],[18],[7,14],[0,19],[25,32],[30,37],[2,28],[11,20],[23],[1,21],[31,38],[26,27],[43]]) (PTree.br 30 (PTree.cl [[3],[4],[27],[0,19],[7,14],[22,40],[10,15],[25,32],[42],[33,39],[18,41],[21,28],[29,38],[31]]) (PTree.cl [[4],[7,14],[0,19],[10,15,40],[18,39],[2,33],[25,32],[22,37],[1,41],[11,20,29],[23,28],[21,31],[3,35],[34,42],[26,27],[38,43]])))))))))))⟩
private lemma ok_orb_sv_9_1_3_0 : checkOrbitCert 9 1 36 [] c0_b1_9_1 c0_adj_9_1 orb_sv_9_1_3_0 = true := by decide
private def orb_sv_9_1_3_1 : OrbitCert := ⟨35, 0, [1,4,5,6,10,11,12,18,19,22,23,24,27,29,30,31,33,36,37,38,40,41,42,45,48,49,54,55,56,59,60,63,64,65,66,67,68,69,73,74,75,77,78], [(2,2392705),(3,2392713),(9,1343617),(13,1344129),(14,2130049),(20,1344129),(21,1344137),(28,1344137),(32,2130569),(39,2130561),(46,2130561),(47,2130569),(50,1081985),(51,1081993),(57,1081985),(58,1081993),(76,2392705)], [(0,6,197249),(0,13,2949761),(0,16,7275137),(0,17,2949761),(0,28,1507977),(1,17,197249),(1,23,197249),(1,30,459393),(2,9,1639049),(2,10,1639041),(2,15,1639049),(2,23,4391561),(2,30,4653705),(2,39,1114761),(3,10,1639049),(3,19,4391553),(3,35,4653697),(4,6,5701761),(4,10,6357633),(4,12,2031745),(4,23,2949769),(4,29,3342977),(4,38,6881921),(5,17,3605121),(5,23,3605121),(5,30,3342977),(6,9,2031745),(6,10,590465),(6,11,1639049),(6,13,2031745),(6,18,7799425),(6,26,4784257),(6,29,1769601),(6,34,1769601),(6,36,7537281),(6,38,66177),(6,41,4259969),(7,11,6357641),(7,17,3605121),(7,29,3342985),(7,39,6881921),(8,17,3605129),(8,23,3605129),(8,30,3342985),(9,18,5571209),(9,20,7799433),(9,21,6750849),(9,23,5571201),(9,24,2032265),(9,25,983681),(9,27,2032257),(9,30,6095497),(9,31,2032265),(9,35,6095497),(9,36,6095489),(9,42,1770113),(10,16,6750849),(10,19,5571209),(10,20,6750849),(10,21,6750857),(10,23,5571209),(10,24,983681),(10,25,983689),(10,28,2032265),(10,36,6095497),(10,40,6095497),(11,17,2687625),(11,21,6750857),(13,26,2032265),(13,30,6095497),(14,22,6750849),(14,23,5571209),(14,36,6095497),(14,42,1770121),(15,17,2687617),(15,20,7799433),(15,21,6750849),(17,20,590473),(17,21,3998337),(17,22,3998345),(17,24,4784777),(17,25,8192641),(17,27,4784769),(17,40,3080833),(18,28,4784777),(19,32,4784777),(20,30,983689),(20,38,7144065),(21,30,3867265),(21,39,7144065),(22,30,3867273),(23,24,4784777),(23,25,8192641),(23,27,4784769),(23,31,4784777),(23,34,5440129),(23,35,5440137),(23,38,5440129),(23,39,5440137),(23,42,4260481),(24,30,5177993),(25,30,8061569),(26,35,1376905),(27,30,5177985),(27,34,1376905),(27,39,1376897),(27,40,1376905),(30,33,5964417),(30,34,5964425),(30,42,4522625),(31,36,5177985),(31,39,1376905),(33,42,1245825)], PTree.br 23 (PTree.cl [[19,32],[3,33],[7,12],[18,37],[0,28],[11,16],[15,21],[6,20],[13,36],[22,30],[40]]) (PTree.br 6 (PTree.cl [[28,42],[14,22],[8,16],[3,35],[30,37],[5,17],[40],[7,12],[19,32],[31,39],[2,15],[21],[24],[25]]) (PTree.br 9 (PTree.cl [[37],[5,17],[1,28],[19,41],[13,26],[34],[4,38],[8,16],[14,22],[3,10,33],[7,12,29],[11,39]]) (PTree.br 17 (PTree.cl [[14,33,42],[10,16],[18,28],[30,37],[3,19],[13,26],[34],[35],[4,29],[2,39],[31,41],[32,38]]) (PTree.br 30 (PTree.cl [[14,36],[26,31],[3,35],[19,41],[32,38],[7,11,39],[4,12,29],[15],[18,28],[0,16],[10,40]]) (PTree.br 10 (PTree.cl [[1],[5],[8],[26,35],[0,13],[31,41],[32,38],[7,12,29],[27,39],[14,22],[15,34],[18,37],[42]]) (PTree.cl [[5],[1,25],[3,35],[4,8],[7,12,29],[11,21,39],[0,16],[15,20,38],[24,41],[14,22],[2,32],[13,19],[27,34,40],[26,31,36],[18,37],[28,33,42]]))))))⟩
private lemma ok_orb_sv_9_1_3_1 : checkOrbitCert 9 1 36 [] c0_b1_9_1 c0_adj_9_1 orb_sv_9_1_3_1 = true := by decide
private def orb_sv_9_1_3_2 : OrbitCert := ⟨25, 0, [2,3,4,5,6,9,10,13,14,20,21,22,24,27,28,29,32,37,39,40,45,46,47,48,50,51,54,55,56,57,58,59,60,63,64,65,66,67,68,69,73,76,77,78], [(1,2392577),(11,1343873),(12,1344001),(18,1343873),(19,1344001),(23,2130305),(30,2130305),(31,2130433),(33,2130457),(36,1344025),(38,2130433),(41,1081729),(42,1081857),(49,1081857),(74,2392449),(75,2392577)], [(0,8,7406081),(0,14,197121),(0,24,459265),(0,40,7930369),(1,8,1638785),(1,14,4391297),(1,40,1114497),(2,8,1638913),(2,9,4391297),(2,14,4391425),(2,15,4391297),(2,17,4391425),(2,24,4653569),(2,30,4653441),(2,31,4653569),(2,40,1114625),(3,10,4391297),(3,15,4391425),(3,18,1638937),(4,11,4391297),(4,18,4391425),(4,36,4653569),(5,13,3604865),(5,14,3604993),(5,24,3342849),(5,40,6881793),(6,14,7799169),(6,25,3342849),(6,40,65921),(7,9,5570945),(7,13,5570945),(7,14,5571073),(7,18,2032001),(7,21,2032001),(7,22,2032129),(7,24,6095233),(7,25,6095361),(7,26,2032129),(7,29,6095233),(7,30,6095361),(7,35,7537025),(7,39,1769857),(7,41,1769857),(7,42,1769985),(8,10,5570945),(8,12,6750593),(8,14,5570945),(8,15,5571073),(8,16,983425),(8,19,983553),(8,22,2032001),(8,27,2032129),(8,30,6095233),(8,31,6095361),(8,35,6095233),(8,36,6095361),(8,40,7537025),(8,42,1769857),(8,43,1769985),(9,13,5570945),(9,17,2032001),(9,20,2032129),(9,24,6095233),(9,25,6095361),(9,27,4784513),(9,29,5439873),(9,30,7537025),(9,32,1769857),(10,14,5570945),(10,21,2032129),(10,29,8192385),(10,30,6095233),(10,31,6095361),(10,33,4784513),(10,35,5439873),(10,36,7537025),(10,38,1769857),(10,39,1769985),(11,15,5570945),(11,17,5571073),(11,18,2032001),(11,35,8192385),(11,37,6095361),(11,40,5439873),(11,41,1769857),(12,40,7143809),(13,17,4391449),(13,18,4784513),(13,21,4784513),(13,24,5439873),(13,29,5439873),(13,41,4260225),(14,22,4784513),(14,24,8192385),(14,26,4784513),(14,27,4784641),(14,29,5440001),(14,30,5439873),(14,35,5439873),(14,42,4260225),(15,18,4391449),(15,27,4784513),(15,30,8192385),(15,33,4784641),(15,35,5440001),(15,36,5439873),(15,40,5439873),(15,43,4260225),(16,40,328065),(17,18,5702169),(17,22,2032153),(17,24,4784665),(17,26,2032153),(17,27,4784641),(17,29,4784665),(17,36,5440001),(17,40,5440001),(17,42,1770009),(17,43,4260353),(18,23,2032153),(18,25,983553),(18,35,1376641),(18,36,4784665),(18,40,4784665),(19,40,328193),(20,29,1376641),(20,30,1376769),(21,29,1376769),(21,35,1376641),(22,25,5177857),(22,35,1376769),(22,40,1376641),(24,29,5964161),(25,29,5964289),(25,42,4522497),(26,35,1376769),(27,40,1376769),(29,37,8061441),(29,38,1245569),(29,39,1245697),(30,35,5964161),(31,35,5964289),(31,43,4522497),(33,36,5177729),(33,37,5177857),(35,41,1245569),(35,42,1245697),(36,40,5964161),(37,40,5964289)], PTree.br 7 (PTree.cl [[5],[32],[34],[1,8],[16],[6,12],[0,19],[20,31],[10,37],[15,38],[2,17],[4,27],[28,43]]) (PTree.br 8 (PTree.cl [[5,13,24],[6,18,25],[9,23,29],[20,26],[38],[3,34],[33,37],[11,17,41],[21,32],[39]]) (PTree.br 17 (PTree.cl [[5],[16],[32],[1,23],[4,35],[6,12],[0,19],[20,31],[10,28],[15,38],[3,34],[33,37]]) (PTree.br 14 (PTree.cl [[12,40],[16],[28,43],[39],[18,19],[9,23],[25],[20,31],[15,38],[3,34],[33,36],[4,11],[13,21],[41]]) (PTree.br 40 (PTree.cl [[4,35],[13,41],[10,28],[26,33],[3,29],[21,32],[39,43],[9,23],[25,42],[24,31],[38],[20,30]]) (PTree.br 29 (PTree.br 35 (PTree.sz) (PTree.br 2 (PTree.cl [[1],[5],[16],[22],[32],[6,12],[0,19],[26,33],[34],[42],[4,27],[43]]) (PTree.cl [[1],[5],[16],[22],[32],[6,12],[0,19],[4,18],[26,33],[34],[42],[27,41],[28,43],[30],[31]]))) (PTree.br 15 (PTree.cl [[4],[16],[34],[5,13],[6,12],[0,19],[20,26],[10,28],[31],[32,39],[21,37],[41],[1,23],[22,25],[42]]) (PTree.br 18 (PTree.cl [[12],[16],[0,24],[1],[5],[22,38],[33,34],[20,26],[42],[27,41],[10,28],[21,32],[39,43],[9,30],[31]]) (PTree.br 9 (PTree.cl [[1],[5],[16],[6,12],[0,19],[10,39],[28,35],[4,11],[37,41],[21,43],[3,22],[33,34],[26,38],[42]]) (PTree.br 10 (PTree.cl [[16],[6,12],[20,26],[25,32],[11,34],[4,43],[27,41],[2,24],[5,13],[0,19],[1,23],[22],[42]]) (PTree.br 35 (PTree.cl [[16],[20],[38],[2,24],[5,13],[6,12],[0,19],[1,23],[25,32],[27,39],[43],[3,34],[33,36],[37]]) (PTree.cl [[16],[6,12],[5,13,24],[0,19],[1,23],[22,25],[21,32],[27,39],[2,28],[11,37,41],[4,36],[3,34],[20,30],[31,43],[26,33],[38,42]])))))))))))⟩
private lemma ok_orb_sv_9_1_3_2 : checkOrbitCert 9 1 36 [] c0_b1_9_1 c0_adj_9_1 orb_sv_9_1_3_2 = true := by decide
private def orb_sv_9_1_3_3 : OrbitCert := ⟨73, 0, [1,2,4,5,6,9,10,12,13,20,22,24,27,28,29,31,32,33,36,37,39,40,46,48,50,51,55,56,57,59,60,63,64,66,67,69,73,75,76,78], [(3,2392833),(11,1343873),(14,1344257),(18,1343873),(19,2392857),(21,1344257),(23,2130305),(30,2130305),(38,1344281),(41,1081729),(42,2130713),(45,1344281),(47,2130689),(49,2130713),(54,2130689),(58,1082113),(65,1082113),(68,1082137),(74,2392449),(77,2392833)], [(0,6,196993),(0,11,7274881),(1,12,196993),(2,25,7275265),(3,33,4653441),(4,10,4391297),(6,36,65921),(8,28,6095233),(11,36,7143809),(12,17,8192385),(14,20,590593),(14,22,4391705),(16,24,7799577),(18,30,3343129),(18,35,3343129),(20,22,5571353),(21,26,5571353),(24,37,7144193),(25,38,7144193)], PTree.cl [[0,6,11,36],[16,24,37],[18,30,35],[13,19],[3,8,28,33],[1,12,17],[5,15],[2,25,38],[9,23],[29],[7,21,26],[27,39],[4,10],[14,20,22],[34],[31,32]]⟩
private lemma ok_orb_sv_9_1_3_3 : checkOrbitCert 9 1 36 [] c0_b1_9_1 c0_adj_9_1 orb_sv_9_1_3_3 = true := by decide
private def orb_sv_9_1_3_4 : OrbitCert := ⟨49, 0, [3,4,5,6,9,10,11,14,18,21,22,23,24,27,28,29,30,32,33,36,37,40,41,47,48,51,54,55,56,58,59,60,63,64,65,66,67,68,69,73,74,77,78], [(1,2392577),(2,2392705),(12,1344001),(13,1344129),(19,1344001),(20,1344129),(31,2130433),(38,2130433),(39,2130561),(42,1081857),(45,1344161),(46,2130561),(49,1081857),(50,1081985),(57,1081985),(75,2392577),(76,2392705)], [(0,7,7406209),(0,11,7406209),(0,14,197249),(0,19,197121),(0,20,197249),(0,39,7930497),(1,7,1638913),(1,11,1638913),(1,14,4391425),(1,19,197249),(1,20,4391425),(1,30,4653569),(1,31,459393),(1,39,1114625),(2,7,1639041),(2,11,1639041),(2,20,4391553),(2,29,4653569),(2,30,4653697),(2,36,4653569),(2,39,1114753),(3,16,4391425),(3,23,4391553),(3,35,4653569),(4,11,6357505),(4,14,3604993),(4,15,3605121),(4,29,3342977),(4,39,6881793),(5,11,6357633),(5,13,3604993),(5,19,3604993),(5,20,3605121),(5,30,3342977),(5,39,6881921),(6,11,590337),(6,14,7799297),(6,19,3605121),(6,20,7799297),(6,39,66049),(7,15,5571073),(7,17,6750721),(7,19,5571073),(7,20,5571201),(7,21,983553),(7,22,2163201),(7,24,983681),(7,27,2032129),(7,30,6095361),(7,31,6095489),(7,32,2032257),(7,35,6095361),(7,36,6095489),(7,42,1769985),(8,19,3605121),(8,25,3342977),(9,19,5571073),(9,22,1639073),(9,26,2032257),(9,38,1769985),(10,18,6750721),(10,20,5571073),(10,22,983553),(10,23,2032129),(10,41,1769985),(11,13,2687489),(11,14,2687617),(11,17,6750721),(11,18,6750849),(11,21,983553),(11,24,983681),(11,25,2163329),(11,29,2163329),(12,22,4391585),(13,23,4784641),(14,22,1639073),(15,32,4784641),(15,34,5440001),(16,23,4391585),(16,25,2163329),(16,39,5440001),(17,39,7143937),(18,40,7143937),(19,22,8192513),(19,23,4784641),(19,26,4784641),(19,27,4784769),(19,29,5440001),(19,34,5440001),(19,41,4260353),(20,23,4391585),(20,27,4784641),(20,32,4784769),(20,34,5440129),(20,35,5440001),(20,39,5440001),(20,42,4260353),(21,39,328193),(22,23,5571233),(22,25,8061441),(22,29,2032289),(22,31,3867265),(22,40,328193),(23,25,5177857),(23,28,2032289),(23,31,983681),(23,34,1376769),(23,36,4784801),(23,40,1376769),(24,39,328321),(26,34,1376769),(26,35,1376897),(27,39,1376769),(27,40,1376897),(32,36,5177857),(32,37,5177985),(32,39,1376897),(34,41,1245697),(36,39,5964289),(37,39,5964417)], PTree.br 7 (PTree.cl [[9,38],[5,12],[26,34],[4,29],[8,13],[6,14],[10,18],[33,39],[16,23,25],[37,41]]) (PTree.br 20 (PTree.cl [[33],[11,21],[24,41],[9,28],[3,16],[36],[22,31],[8,17],[4,15],[12,18,40],[13,19],[26,37],[30]]) (PTree.br 11 (PTree.cl [[8,19],[15,32,37],[10,41],[33,39],[9,26],[3,35],[16,23],[36],[22,31],[27,40],[28,42],[30],[38]]) (PTree.br 23 (PTree.cl [[21,39],[8,17],[4,29],[15,32],[33],[41],[26,35],[0,14],[1,30],[5,12],[18],[9,38],[27],[42]]) (PTree.br 39 (PTree.cl [[15,34],[3,35],[9,19,26],[28,42],[22,29],[31,38],[10,18],[12,40],[14],[13,30],[8,25],[41]]) (PTree.br 19 (PTree.cl [[17],[21],[24],[28,42],[3,35],[16,25],[31,38],[4,14],[12,18,40],[2,30],[15,32],[10,33],[36]]) (PTree.br 22 (PTree.cl [[8],[21],[5,30],[6],[18],[1,28],[24,41],[3,16,34],[27,38],[42],[26,35],[2,33],[32,36],[15,37]]) (PTree.cl [[21],[6,17],[0,24],[3,35],[12,18,40],[4,8],[5,13,30],[2,29,36],[10,33],[1,14,31],[16,25],[15,32,37],[34,41],[9,26],[27,28],[38,42]])))))))⟩
private lemma ok_orb_sv_9_1_3_4 : checkOrbitCert 9 1 36 [] c0_b1_9_1 c0_adj_9_1 orb_sv_9_1_3_4 = true := by decide
private def orbs_sv_9_1_3 : List OrbitCert := [orb_sv_9_1_3_0, orb_sv_9_1_3_1, orb_sv_9_1_3_2, orb_sv_9_1_3_3, orb_sv_9_1_3_4]
private lemma ok_sv_9_1_3 : checkEntryOrbs 9 1 36 3 0 [] c0_b1_9_1 c0_adj_9_1 orbs_sv_9_1_3 = true := by
  refine checkEntryOrbs_of_parts 9 1 36 3 0 [] c0_b1_9_1 c0_adj_9_1 orbs_sv_9_1_3 (by decide) ?_
  intro o ho; simp only [orbs_sv_9_1_3, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl
  · exact ok_orb_sv_9_1_3_0
  · exact ok_orb_sv_9_1_3_1
  · exact ok_orb_sv_9_1_3_2
  · exact ok_orb_sv_9_1_3_3
  · exact ok_orb_sv_9_1_3_4

private def orb_sv_9_1_4_0 : OrbitCert := ⟨51, 0, [4,5,6,10,11,18,22,23,29,30,33,36,37,40,41,48,54,55,56,59,60,63,64,65,66,67,68,69,73,74,77,78], [(1,2392577),(2,2392705),(3,2392713),(9,1343617),(12,1344001),(13,1344129),(14,2130049),(19,1344001),(20,1344129),(21,1344137),(24,2130441),(27,1344009),(28,1344137),(31,2130433),(32,2130569),(38,2130433),(39,2130561),(42,1081857),(45,1344161),(46,2130561),(47,2130569),(49,1081857),(50,1081985),(51,1081993),(57,1081985),(58,1081993),(75,2392577),(76,2392705)], [(2,9,4391425),(2,26,4653705),(3,7,6357633),(4,20,3342977),(5,12,3605129),(5,19,3342985),(6,10,6750721),(6,29,7537161),(8,27,1769993),(9,26,6095497),(10,29,7143937),(11,14,8192513),(12,19,8192521),(13,28,328193),(16,25,1376905),(17,23,1376897),(21,25,5177857),(24,31,1245833)], PTree.cl [[5,12,19],[3,7],[6,10,29],[11,14],[4,20],[13,28],[0,18],[15,30],[1,22],[8,27],[16,21,25],[2,9,26],[17,23],[24,31]]⟩
private lemma ok_orb_sv_9_1_4_0 : checkOrbitCert 9 1 34 [] c0_b1_9_1 c0_adj_9_1 orb_sv_9_1_4_0 = true := by decide
private def orb_sv_9_1_4_1 : OrbitCert := ⟨147, 0, [3,6,10,13,18,21,29,32,33,36,37,40,41,45,46,56,57,59,60,64,65,68,69,76], [(1,2392577),(2,2392585),(4,2392961),(5,2392969),(9,1343617),(11,2392969),(12,1344001),(14,2130049),(19,1344001),(20,1344009),(22,1344385),(23,1344393),(24,2130441),(27,1344009),(28,2392993),(30,1344393),(31,2130433),(38,2130433),(39,2130441),(42,1081857),(47,1344417),(48,2130825),(49,1081857),(50,1081865),(51,2130849),(54,1344417),(55,2130817),(58,2130849),(63,2130825),(66,1082241),(67,1082249),(73,1082241),(74,1082249),(75,2392577),(77,1082273),(78,2392961)], [(2,9,3604993),(3,22,3343233),(8,17,4391841)], PTree.cl [[2,9],[3,22],[1,20],[4,7],[8,17],[13],[11,23],[10,14],[18],[19],[0,12],[5,15],[6,16],[21]]⟩
private lemma ok_orb_sv_9_1_4_1 : checkOrbitCert 9 1 34 [] c0_b1_9_1 c0_adj_9_1 orb_sv_9_1_4_1 = true := by decide
private def orb_sv_9_1_4_2 : OrbitCert := ⟨99, 0, [1,5,6,11,12,18,19,23,24,27,30,31,33,36,37,38,41,42,45,48,49,56,60,63,64,67,68,69,73,74,75,78], [(2,2392705),(3,2392833),(4,2392841),(9,1343617),(10,2392841),(13,1344129),(14,2130049),(20,1344129),(21,1344257),(22,1344265),(28,1344137),(29,1344265),(32,2130569),(39,2130561),(40,2130697),(46,2130561),(47,2130689),(50,1081985),(51,1081993),(54,2130689),(55,2130697),(57,1081985),(58,1082113),(59,1082121),(65,1082113),(66,1082121),(76,2392705),(77,2392833)], [(0,16,7275265),(0,22,2425601),(1,27,459521),(1,29,1114761),(2,11,1639177),(2,25,4653697),(3,18,3605121),(3,28,6882049),(4,26,7537281),(5,13,3605121),(6,8,6357769),(7,15,5571209),(7,24,2032393),(10,23,2032393),(11,25,2163457),(14,17,3998473),(14,30,3080961),(15,24,4784777),(16,22,3867265),(17,30,7144065),(18,28,5440129),(27,29,5964553)], PTree.cl [[5,9,13],[14,17,30],[6,8,12],[2,11,25],[7,15,24],[0,16,22],[3,18,28],[4,26],[1,27,29],[19],[20],[21,31],[10,23]]⟩
private lemma ok_orb_sv_9_1_4_2 : checkOrbitCert 9 1 34 [] c0_b1_9_1 c0_adj_9_1 orb_sv_9_1_4_2 = true := by decide
private def orbs_sv_9_1_4 : List OrbitCert := [orb_sv_9_1_4_0, orb_sv_9_1_4_1, orb_sv_9_1_4_2]
private lemma ok_sv_9_1_4 : checkEntryOrbs 9 1 34 4 0 [] c0_b1_9_1 c0_adj_9_1 orbs_sv_9_1_4 = true := by
  refine checkEntryOrbs_of_parts 9 1 34 4 0 [] c0_b1_9_1 c0_adj_9_1 orbs_sv_9_1_4 (by decide) ?_
  intro o ho; simp only [orbs_sv_9_1_4, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · exact ok_orb_sv_9_1_4_0
  · exact ok_orb_sv_9_1_4_1
  · exact ok_orb_sv_9_1_4_2

private def orb_sv_9_2_2_0 : OrbitCert := ⟨3, 0, [2,3,4,5,6,12,13,14,21,22,23,24,25,31,32,33,34,35,36,41,42,43,44,45,46,51,52,53,54,55,56,61,62,63,64,65,66,71,72,73,74,75,76,82,83,84,85,86,92,93,94,95,96], [(11,1343617),(15,2130049)], [(0,6,4391041),(1,7,4391041),(5,7,5701765),(5,11,2031745),(5,14,2031745),(5,17,4784257),(5,21,4784257),(5,25,4784257),(5,36,1769601),(5,40,1769601),(5,46,4259969),(5,49,4259969),(6,12,2031745),(6,15,2031745),(6,19,2031745),(6,22,4784257),(6,26,4784257),(6,41,1769601),(6,44,1769601),(6,47,4259969),(6,50,4259969),(7,16,2031745),(7,20,2031745),(7,27,4784257),(7,31,4784257),(7,42,1769601),(7,45,1769601),(7,48,1769601),(7,51,4259969)], PTree.br 6 (PTree.cl [[4,52],[33],[8,13],[29],[7,16],[20],[42],[45],[48],[5,17],[21],[25],[46],[49],[24,30],[9,28],[3,34],[37,38]]) (PTree.br 5 (PTree.cl [[24],[8,23],[12,38],[44],[15,47],[19],[41],[28,51],[3,31],[20],[37],[42],[45],[16,43],[48],[2,29],[4,32],[33,52]]) (PTree.br 7 (PTree.cl [[38],[0,24],[22],[4,39],[17,18],[19,26],[47],[50],[14,34],[49],[9,36],[21],[25],[30],[46],[10,33],[8,13],[29,35]]) (PTree.br 15 (PTree.cl [[12,17],[44],[13,19],[25,41],[2,29],[8,23],[1,24],[27,28],[3,31],[37,51],[4,32],[33,52],[20,36],[14,42],[16,40],[43,48],[11,45],[18]]) (PTree.br 45 (PTree.cl [[8,23],[0,16],[43,48],[4,32],[20,36],[2,29],[33,52],[42,47],[37,38],[3,34],[9,28],[24,30],[12,17],[44,49],[21,41],[19,25],[46]]) (PTree.br 2 (PTree.cl [[0,12],[8,23],[14,20],[36,42],[4,32],[16,40],[11,48],[43],[18,24],[1,28],[3,27],[31,37],[51],[39,44],[10,41],[13,19],[35],[47,52]]) (PTree.br 20 (PTree.cl [[42],[37,38],[3,22],[8,18],[11,29],[0,16],[43,48],[4,32],[33,52],[9,24],[28,34],[12,17],[19,25],[23,30],[41,46],[21,44],[49]]) (PTree.br 28 (PTree.cl [[3,31],[37,38],[12,17],[18,24],[14,42],[21,44],[11,48],[16,40],[8,23],[29,36],[19,30],[25,41],[32,46],[43,49],[4,52],[33]]) (PTree.br 16 (PTree.cl [[48],[4,31],[12,17],[9,24],[14,33],[8,13],[23,29],[32,49],[19,30],[25,36],[26,42],[37,38],[3,34],[21,44],[41,46],[47,52]]) (PTree.br 21 (PTree.cl [[4,31],[19,25],[46],[9,24],[30],[0,12],[17,18],[49],[3,34],[22,48],[37,38],[50],[26,42],[47],[33,39],[10,29],[8,13],[35]]) (PTree.br 3 (PTree.cl [[37],[0,12],[13,42],[9,44],[19,25],[30,41],[1,24],[8,36],[11,48],[17,18],[23,29],[14,33],[4,43],[46,52],[32,49],[40]]) (PTree.br 29 (PTree.cl [[8],[12,17],[0,24],[19,30],[9,32],[43,49],[22,48],[4,31],[25,41],[46,52],[33,39],[34,44],[37,38],[50],[26,42],[47]]) (PTree.br 33 (PTree.cl [[4],[19,25],[12,38],[17,18],[0,48],[23,49],[34,41],[36,46],[24,30],[9,44],[22],[37,50],[26,42],[47],[8,13],[35]]) (PTree.br 41 (PTree.cl [[19],[8,36],[14,42],[4,31],[37,51],[38,52],[32,49],[27,48],[11,17],[40],[43],[1,24],[18],[0,23],[12,39],[44]]) (PTree.br 44 (PTree.cl [[12],[4,43],[11,46],[8,23],[25,40],[32,47],[52],[1,24],[18,48],[27,42],[13,19],[35],[14,30],[36],[31,37],[51]]) (PTree.cl [[0,12],[22,23],[4,39],[10,24],[8,13],[19,35],[14,30],[32,50],[9,36],[1,17],[18,48],[38,43],[11,34],[27,49],[25,40],[26,37],[31,42],[47,52],[46,51]])))))))))))))))⟩
private lemma ok_orb_sv_9_2_2_0 : checkOrbitCert 9 2 41 [] c0_b1_9_2 c0_adj_9_2 orb_sv_9_2_2_0 = true := by decide
private def orb_sv_9_2_2_1 : OrbitCert := ⟨17, 0, [2,3,4,5,6,11,12,15,23,24,25,31,32,33,36,41,44,45,46,51,52,53,54,61,62,63,65,66,71,72,73,74,75,76,82,83,85,86,94,95,96], [(13,1344005),(14,1344001),(21,1344005),(22,1344001),(34,2130433),(35,2130437),(42,2130433),(43,2130437),(55,1081861),(56,1081857),(64,1081857),(84,2392577),(92,2392577),(93,2392581)], [(0,11,197125),(0,15,2949633),(1,27,459265),(2,32,4653569),(3,13,4391425),(4,35,4653569),(5,11,3604993),(5,15,3604993),(5,18,3342849),(6,27,7537157),(7,14,6750721),(7,34,7537153),(8,20,2032129),(8,30,5440001),(9,21,2032129),(9,35,7537153),(10,14,6750721),(10,34,8192513),(12,26,8192513),(14,34,7143937),(15,18,8192513),(20,30,1376773),(21,35,1376769)], PTree.cl [[0,5,11,15,18],[1,6,27],[7,10,14,34],[16,17],[8,20,22,30],[12,26,33],[2,19,32],[3,13,38],[4,9,21,35],[23,25],[28,39],[24,29],[31,36],[37,40]]⟩
private lemma ok_orb_sv_9_2_2_1 : checkOrbitCert 9 2 41 [] c0_b1_9_2 c0_adj_9_2 orb_sv_9_2_2_1 = true := by decide
private def orb_sv_9_2_2_2 : OrbitCert := ⟨33, 0, [3,4,5,6,11,12,13,21,24,25,32,33,34,36,41,42,45,46,53,54,55,61,62,63,66,71,72,74,75,76,82,83,84,86,92,95,96], [(2,2392709),(14,1344133),(15,1344129),(22,1344133),(23,1344129),(31,1344129),(35,2130561),(43,2130561),(44,2130565),(51,2130561),(52,2130565),(56,1081989),(64,1081989),(65,1081985),(73,1081985),(85,2392705),(93,2392705),(94,2392709)], [(0,10,197249),(1,14,197249),(2,28,4653697),(3,11,4391553),(4,15,3605121),(4,30,6881921),(5,24,3342977),(5,29,3342977),(6,14,7799429),(9,16,6750849),(9,20,983685),(11,21,2032257),(15,30,5440133),(17,34,7144069),(18,24,983681),(22,31,1376897)], PTree.cl [[5,18,24,29],[1,6,14],[3,11,21],[9,16,20],[0,7,10],[4,15,30],[19,33],[12,27],[13,17,34],[8,32],[2,28],[25,26],[23,35],[22,31],[36]]⟩
private lemma ok_orb_sv_9_2_2_2 : checkOrbitCert 9 2 41 [] c0_b1_9_2 c0_adj_9_2 orb_sv_9_2_2_2 = true := by decide
private def orbs_sv_9_2_2 : List OrbitCert := [orb_sv_9_2_2_0, orb_sv_9_2_2_1, orb_sv_9_2_2_2]
private lemma ok_sv_9_2_2 : checkEntryOrbs 9 2 41 2 0 [] c0_b1_9_2 c0_adj_9_2 orbs_sv_9_2_2 = true := by
  refine checkEntryOrbs_of_parts 9 2 41 2 0 [] c0_b1_9_2 c0_adj_9_2 orbs_sv_9_2_2 (by decide) ?_
  intro o ho; simp only [orbs_sv_9_2_2, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · exact ok_orb_sv_9_2_2_0
  · exact ok_orb_sv_9_2_2_1
  · exact ok_orb_sv_9_2_2_2

private def orb_sv_9_2_3_0 : OrbitCert := ⟨35, 0, [4,5,6,12,13,21,25,33,34,41,42,45,46,54,55,61,62,63,71,72,75,76,82,83,84,86,92,95,96], [(2,2392713),(3,2392717),(11,1343617),(14,1344133),(15,2130049),(22,1344133),(23,1344129),(24,1344137),(31,1344129),(32,1344137),(35,2130561),(36,2130573),(43,2130561),(44,2130569),(51,2130561),(52,2130569),(53,2130573),(56,1081989),(64,1081989),(65,1081985),(66,1081993),(73,1081985),(74,1081993),(85,2392705),(93,2392705),(94,2392713)], [(0,9,197249),(0,21,459393),(1,6,1639041),(1,9,4391561),(1,10,4391553),(1,20,4653697),(1,21,4653705),(1,22,1114753),(1,23,1114761),(2,6,1639049),(2,10,4391561),(2,21,4653709),(2,24,4653697),(3,9,3605121),(3,21,3342977),(4,6,2031745),(4,7,2031745),(4,9,2031745),(4,10,7799425),(4,21,7537285),(4,23,1769601),(5,9,3605129),(5,21,3342985),(6,7,5571209),(6,9,5571209),(6,10,5571201),(6,11,6750849),(6,12,6750857),(6,13,983681),(6,14,983689),(6,16,2032261),(6,17,2032265),(6,18,2032257),(6,20,6095497),(6,21,6095489),(6,23,6095497),(6,24,6095489),(6,26,7537289),(6,28,1770117),(7,9,5571209),(7,16,2032265),(7,21,6095489),(7,22,5440129),(7,23,5440137),(8,10,5571209),(8,12,6750849),(8,21,6095497),(8,23,8192649),(8,26,5440137),(9,11,590473),(9,12,3998337),(9,13,4784777),(9,14,8192641),(9,16,4784769),(9,17,4784781),(9,18,4784777),(9,20,5440137),(9,21,7537289),(9,22,5440129),(9,23,5440137),(9,28,4260481),(10,17,4784777),(10,18,4784769),(10,19,4784781),(10,20,8192649),(10,21,6095497),(10,22,5440133),(10,23,5440129),(10,24,5440137),(10,26,5440137),(11,21,983689),(11,22,7144065),(11,23,8192649),(12,21,3867265),(12,23,7144065),(12,26,7144073),(13,21,5177993),(13,22,328321),(13,23,1376905),(14,21,8061569),(14,23,328321),(15,20,1376905),(15,23,1376901),(16,21,5177985),(16,22,1376901),(16,23,1376897),(17,21,5177997),(18,21,5177993),(18,22,1376897),(18,23,1376905),(20,22,5964417),(20,23,5964425),(21,22,5964421),(21,23,5964417),(21,24,5964425),(21,26,5964425),(21,28,4522625),(22,28,1245829),(23,28,1245825),(24,28,1245833)], PTree.br 21 (PTree.sz) (PTree.br 6 (PTree.sz) (PTree.br 9 (PTree.sz) (PTree.br 10 (PTree.cl [[3],[12],[13],[0,14],[5,11],[7,16],[28]]) (PTree.br 22 (PTree.cl [[3],[5],[25],[0,14],[12,23],[15,24],[27]]) (PTree.br 23 (PTree.sz) (PTree.cl [[3],[5,11],[8,12,26],[13,25],[0,14],[1,15,20],[18,19],[4,7,16],[17,27],[2,24,28]]))))))⟩
private lemma ok_orb_sv_9_2_3_0 : checkOrbitCert 9 2 32 [] c0_b1_9_2 c0_adj_9_2 orb_sv_9_2_3_0 = true := by decide
private def orb_sv_9_2_3_1 : OrbitCert := ⟨67, 0, [5,6,12,13,14,21,22,31,34,35,42,43,46,51,54,55,56,63,64,71,72,76,84,85,92,93,96], [(2,2392833),(3,2392841),(4,2392845),(11,1343617),(15,2130049),(23,1344261),(24,1344257),(25,1344265),(32,1344257),(33,1344265),(36,2130697),(41,1344265),(44,2130689),(45,2130701),(52,2130689),(53,2130697),(61,2130697),(62,2130701),(65,1082117),(66,1082113),(73,1082117),(74,1082113),(75,1082121),(82,1082113),(83,1082121),(86,2392833),(94,2392833),(95,2392841)], [(0,13,197377),(0,21,459521),(1,8,1639177),(1,9,1639169),(1,10,4391681),(1,13,4391689),(1,21,4653833),(1,23,4653825),(1,24,1114881),(1,25,1114889),(2,4,5701765),(2,9,4784257),(2,10,3605249),(2,11,4784257),(2,13,4784257),(2,21,3343109),(2,23,4259969),(2,24,6882049),(2,25,4259969),(3,13,3605249),(3,21,3343105),(4,8,2031745),(4,9,590593),(4,10,2031745),(4,13,7799557),(4,21,1769601),(4,22,1769601),(4,23,7537409),(4,24,1769601),(5,8,6357761),(5,9,6357769),(5,10,3605257),(5,13,3605249),(5,21,3343105),(5,23,3343113),(5,24,6882057),(5,25,6882049),(6,13,3605257),(6,21,3343113),(8,13,5571337),(8,14,7799561),(8,15,6750977),(8,16,6750985),(8,17,2032393),(8,18,983809),(8,19,2032385),(8,23,6095625),(9,10,2687745),(9,12,6750977),(9,14,6750977),(9,15,6750985),(9,16,6750989),(9,17,983809),(9,18,983817),(9,20,2032393),(9,21,2163457),(9,22,2163457),(10,12,3998465),(10,20,4784905),(10,25,3080961),(11,16,6750977),(11,19,2032393),(11,21,2163457),(11,24,5440265),(12,21,3867397),(12,23,3867393),(12,24,7144193),(13,14,590601),(13,15,3998465),(13,16,3998473),(13,17,4784905),(13,18,8192769),(13,19,4784897),(13,20,4784909),(13,22,5440265),(13,24,5440265),(14,21,983817),(14,24,7144193),(14,25,8192777),(15,21,3867393),(15,24,7144201),(15,25,7144193),(16,21,3867401),(16,22,7144193),(16,25,7144201),(17,21,5178121),(17,24,328449),(17,25,1377033),(18,21,8061697),(18,24,328457),(18,25,328449),(19,21,5178113),(19,22,1377033),(19,24,1377029),(19,25,1377025),(20,23,5178121),(20,24,1377033),(21,25,2556673),(23,24,5964553)], PTree.br 13 (PTree.sz) (PTree.br 21 (PTree.sz) (PTree.br 9 (PTree.cl [[0],[3],[6],[7],[19,25],[8,23],[11,24],[26]]) (PTree.br 24 (PTree.cl [[0],[3],[6],[26],[8,16],[7,22],[10,25]]) (PTree.br 8 (PTree.cl [[3],[0,20],[7,22],[11,26],[2,6],[10,12],[25]]) (PTree.br 25 (PTree.cl [[3],[6,12],[7,22],[11,26],[0,4],[20,23]]) (PTree.br 2 (PTree.cl [[3],[5],[12],[14],[15],[0,20],[1,26],[17],[19,22]]) (PTree.br 4 (PTree.cl [[1],[3],[17],[18],[20],[5,7],[15],[6,12],[11,16]]) (PTree.br 7 (PTree.cl [[3],[6],[11,16],[17,26],[1,23],[0,18],[19,20]]) (PTree.br 26 (PTree.cl [[0],[3],[15],[5,10],[6,14],[12,16],[19,22]]) (PTree.br 10 (PTree.cl [[3],[15],[17],[23],[0,18],[6,14],[11,16],[19,22]]) (PTree.br 23 (PTree.cl [[3],[15],[17],[0,18],[6,14],[11,16],[19,22]]) (PTree.br 16 (PTree.cl [[1],[3],[5],[15],[17],[6,14],[0,18],[19,20]]) (PTree.cl [[1],[3],[5],[15],[17],[11,19],[22],[6,12],[14,18],[0,20]])))))))))))))⟩
private lemma ok_orb_sv_9_2_3_1 : checkOrbitCert 9 2 32 [] c0_b1_9_2 c0_adj_9_2 orb_sv_9_2_3_1 = true := by decide
private def orb_sv_9_2_3_2 : OrbitCert := ⟨49, 0, [3,4,5,6,11,12,24,25,32,33,36,41,45,53,54,61,62,63,66,71,72,74,75,76,82,83,86,95,96], [(2,2392709),(13,1344005),(14,1344001),(15,1344129),(21,1344005),(22,1344001),(23,1344129),(31,1344129),(34,2130433),(35,2130561),(42,2130433),(43,2130561),(44,2130565),(46,2130593),(51,2130561),(52,2130565),(55,1081861),(56,1081857),(64,1081857),(65,1081985),(73,1081985),(84,2392577),(85,2392705),(92,2392577),(93,2392705),(94,2392709)], [(0,7,7406209),(0,11,197121),(0,24,7930497),(1,7,1638913),(1,11,197249),(1,24,1114625),(2,7,1639041),(2,9,4391425),(2,11,4391557),(2,23,4653701),(2,24,1114753),(3,9,4391553),(3,22,4653701),(3,25,4653569),(4,7,6357633),(4,8,3605121),(4,11,3604993),(4,18,3342849),(4,24,6881921),(5,7,590337),(5,11,3605121),(5,24,66049),(6,8,5571073),(6,11,5571201),(6,13,2032129),(6,15,2032129),(6,16,2032257),(6,18,6095361),(6,21,6095361),(6,22,6095489),(6,23,6095493),(6,24,5440001),(6,25,7537153),(6,26,1769989),(6,27,1769985),(6,28,1770113),(7,9,5571073),(7,10,6750721),(7,11,5571073),(7,12,983553),(7,13,4391585),(7,14,983681),(7,16,2032129),(7,19,2032257),(7,22,6095361),(7,23,6095489),(7,24,8192513),(7,25,6095361),(7,27,1769989),(7,28,1769985),(8,18,6095361),(8,24,5440001),(9,11,5571073),(9,13,4391585),(9,22,6095361),(9,24,5440129),(9,25,5440001),(10,24,7143937),(11,13,4784641),(11,15,4784641),(11,16,4784769),(11,18,8192513),(11,19,4784773),(11,21,5440129),(11,22,5440001),(11,24,5440129),(11,25,5440001),(11,27,4260353),(11,28,4260481),(12,24,328193),(13,22,4784801),(13,24,1376773),(13,25,1376769),(14,24,328321),(15,21,1376897),(15,24,1376773),(16,24,1376769),(18,24,5964289),(19,21,5177857),(19,24,1376897),(21,24,5964289),(22,24,5964417),(22,25,5964289),(23,24,5964421),(24,27,1245701),(24,28,1245697)], PTree.br 24 (PTree.sz) (PTree.br 7 (PTree.sz) (PTree.br 11 (PTree.sz) (PTree.br 6 (PTree.cl [[1],[4],[12],[2,9],[19],[5,10],[0,14]]) (PTree.cl [[12],[5,10],[4,8,18],[0,14],[1,17],[2,23,27],[3,9,13,22,25],[15,19,21],[16,20],[26,28]]))))⟩
private lemma ok_orb_sv_9_2_3_2 : checkOrbitCert 9 2 32 [] c0_b1_9_2 c0_adj_9_2 orb_sv_9_2_3_2 = true := by decide
private def orbs_sv_9_2_3 : List OrbitCert := [orb_sv_9_2_3_0, orb_sv_9_2_3_1, orb_sv_9_2_3_2]
private lemma ok_sv_9_2_3 : checkEntryOrbs 9 2 32 3 0 [] c0_b1_9_2 c0_adj_9_2 orbs_sv_9_2_3 = true := by
  refine checkEntryOrbs_of_parts 9 2 32 3 0 [] c0_b1_9_2 c0_adj_9_2 orbs_sv_9_2_3 (by decide) ?_
  intro o ho; simp only [orbs_sv_9_2_3, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · exact ok_orb_sv_9_2_3_0
  · exact ok_orb_sv_9_2_3_1
  · exact ok_orb_sv_9_2_3_2

private def orbs_sv_9_2_4 : List OrbitCert := [
  ⟨99, 0, [5,6,12,13,21,34,42,46,54,55,63,71,72,76,84,92,96], [(2,2392833),(3,2392841),(4,2392845),(11,1343617),(14,1344133),(15,2130049),(22,1344133),(23,1344129),(24,1344257),(25,1344265),(31,1344129),(32,1344257),(33,1344265),(35,2130561),(36,2130697),(41,1344265),(43,2130561),(44,2130689),(45,2130701),(51,2130561),(52,2130689),(53,2130697),(56,2130729),(61,2130697),(62,2130701),(64,1081989),(65,1081985),(66,1082113),(73,1081985),(74,1082113),(75,1082121),(82,1082113),(83,1082121),(85,2392705),(86,2392833),(93,2392705),(94,2392833),(95,2392841)], [(1,14,4653697),(2,6,3605249),(2,13,3342977),(2,15,6882049),(4,5,6357761),(6,13,6095497),(6,15,5440137),(13,15,5964425)], PTree.cl [[2,6,13,15],[3],[4,5],[7],[8],[9],[0,12],[10,16],[1,14],[11]]⟩
]
private lemma ok_sv_9_2_4 : checkEntryOrbs 9 2 32 4 0 [] c0_b1_9_2 c0_adj_9_2 orbs_sv_9_2_4 = true := by decide

/- ### Section 11: Edge Chord-Kill Certificates (`13` entries) -/

private def orbs_ed_5_2_2 : List OrbitCert := [
  ⟨3, 3, [1,11,21], [(2,296963),(5,1343617),(6,2130049),(10,34819),(12,1081474),(15,34819),(16,2392194),(17,296963),(22,296963)], [], PTree.cl [[1],[0,2]]⟩,
  ⟨3, 6, [1,11,12], [(2,3180675),(5,1343617),(6,2130049),(10,3442819),(15,3442819),(16,2394243),(17,1081610),(21,2392330),(22,3180675)], [], PTree.cl [[0],[1,2]]⟩,
  ⟨9, 36, [], [(1,1084035),(2,1082002),(5,2392722),(6,2132227),(10,1343873),(11,2130305),(12,1344146),(15,2132611),(16,2130578),(17,1083651),(21,1081729),(22,2392449)], [], PTree.sz⟩
]
private lemma ok_ed_5_2_2 : checkEntryOrbs 5 1 14 2 2 [1] c0_b1_5_1 c0_adj_5_1 orbs_ed_5_2_2 = true := by decide

private def orbs_ed_6_1_3 : List OrbitCert := [
  ⟨1, 19, [2,7,20], [(1,2392586),(3,296963),(6,34819),(8,1344002),(12,1344002),(13,1344010),(14,2130434),(15,1081474),(18,2130434),(19,2130442),(21,296963),(24,34819),(25,2392194),(26,1081858),(27,1081866),(31,1081866),(32,2392578),(33,2392586)], [], PTree.cl [[2],[0,1]]⟩
]
private lemma ok_ed_6_1_3 : checkEntryOrbs 6 1 16 1 3 [1] c0_b1_6_1 c0_adj_6_1 orbs_ed_6_1_3 = true := by decide

private lemma ok_ed_6_2_3 : checkEntryDead 6 1 2 3 [1] = true := by decide

private lemma ok_ed_6_3_3 : checkEntryDead 6 1 3 3 [1] = true := by decide

private def orbs_ed_7_1_3 : List OrbitCert := [
  ⟨1, 19, [2,3,8,16,24,29,30,38,43], [(1,2392586),(4,296963),(7,34819),(9,1344002),(10,1346051),(14,1344002),(15,1344010),(17,2130434),(18,1081474),(21,34819),(22,2130434),(23,2130442),(25,296963),(28,34819),(31,1081858),(32,1081866),(35,34819),(36,2392194),(37,1081866),(39,2392578),(44,2392578),(45,2392586),(46,296963)], [(1,3,1638922),(1,7,4655619),(1,8,66050),(3,7,6095370),(3,8,5440010),(7,8,5964298)], PTree.cl [[4],[1,3,7,8],[0,2],[5,6]]⟩,
  ⟨1, 35, [3,8,9,17,22,24,30,31,44], [(1,2394755),(2,2392714),(4,296963),(7,34819),(10,1344130),(14,34819),(15,1344130),(16,1344138),(18,1081474),(21,1344138),(23,2130562),(25,296963),(28,2130562),(29,2130570),(32,296963),(35,34819),(36,2392194),(37,1081986),(38,1081994),(39,296963),(43,1081994),(45,2392706),(46,2392714)], [(1,3,6357642),(1,4,3607171),(1,8,6881922),(3,4,2687618),(3,8,2163330),(4,8,3080834)], PTree.cl [[6],[1,3,4,8],[0,2],[5,7]]⟩,
  ⟨1, 49, [2,3,8,24,29,30], [(1,2394755),(4,296963),(7,34819),(9,1344002),(10,1344130),(14,1344002),(15,1344130),(16,1346179),(17,2130434),(18,296963),(21,34819),(22,2130434),(23,2130562),(25,296963),(28,2130562),(31,1081858),(32,296963),(35,34819),(36,1081858),(37,1081986),(38,1084035),(39,2392578),(43,1084035),(44,2392578),(45,2392706),(46,1082018)], [(1,4,199299)], PTree.cl [[3],[1,4],[0,2],[5]]⟩,
  ⟨1, 145, [2,24,29,43,45], [(1,1084291),(3,2395011),(4,1082274),(7,34819),(8,1082274),(9,1344002),(10,1346051),(14,1344002),(15,1346051),(16,2392994),(17,2130434),(18,296963),(21,2392994),(22,2130434),(23,1346435),(25,296963),(28,34819),(30,1344418),(31,1081858),(32,296963),(35,2130818),(36,1081858),(37,1083907),(38,2130850),(39,2392578),(44,2392578),(46,296963)], [], PTree.sz⟩,
  ⟨1, 38, [9,15,17,30,31], [(1,2394755),(2,2392714),(3,2392722),(4,3180675),(7,2392722),(8,1345795),(10,2132227),(14,3442819),(16,1344138),(18,2130570),(21,1344138),(22,1344146),(23,2132611),(24,2130578),(25,1081610),(28,3442819),(29,2130570),(32,3180675),(35,3442819),(36,2394243),(37,2394371),(38,1081994),(39,1082002),(43,2392330),(44,1082002),(45,2394755),(46,2392714)], [], PTree.sz⟩,
  ⟨1, 50, [3,8,9,24,30,31], [(1,2392586),(2,2392714),(4,3180675),(7,1345667),(10,1346051),(14,2392738),(15,1344010),(16,1344138),(17,2132483),(18,2130570),(21,1344138),(22,2132483),(23,2130442),(25,3180675),(28,3442819),(29,2130570),(32,1081866),(35,3442819),(36,2394243),(37,1081866),(38,1081994),(39,3180675),(43,1081994),(44,2394627),(45,2392586),(46,2392714)], [(1,5,7539203)], PTree.cl [[4],[1,5],[0,2],[3]]⟩
]
private lemma ok_ed_7_1_3 : checkEntryOrbs 7 1 21 1 3 [1] c0_b1_7_1 c0_adj_7_1 orbs_ed_7_1_3 = true := by decide

private def orbs_ed_7_2_3 : List OrbitCert := [
  ⟨3, 35, [3,8,30,31], [(1,2394755),(2,2392714),(4,296963),(7,1343617),(9,2394123),(10,2130049),(14,34819),(15,1344130),(16,1344138),(17,1346187),(18,1081474),(21,1344138),(22,1346187),(23,2130562),(24,1345547),(25,296963),(28,2130562),(29,2130570),(32,296963),(35,34819),(36,2392194),(37,1081986),(38,1081994),(39,296963),(43,1081994),(44,1084043),(45,2392706),(46,2392714)], [], PTree.sz⟩,
  ⟨3, 38, [9,15,30,31], [(1,2394755),(2,2392714),(3,2392722),(4,3180675),(7,1343617),(8,1345795),(10,2130049),(14,3442819),(16,1344138),(17,1346187),(18,2130570),(21,1344138),(22,1344146),(23,2132611),(24,2130578),(25,1081610),(28,3442819),(29,2130570),(32,3180675),(35,3442819),(36,2394243),(37,2394371),(38,1081994),(39,1082002),(43,2392330),(44,1082002),(45,2394755),(46,2392714)], [], PTree.sz⟩,
  ⟨9, 49, [2,3,24,30], [(1,2394755),(4,296963),(7,34819),(8,2394779),(9,1343873),(10,1344130),(14,1343873),(15,1344130),(16,1346179),(17,2130305),(18,296963),(21,34819),(22,2130305),(23,2130562),(25,296963),(28,2130562),(29,1346203),(31,1081729),(32,296963),(35,34819),(36,1081858),(37,1081986),(38,1084035),(39,2392578),(43,1084035),(44,2392449),(45,2392706),(46,1082018)], [], PTree.sz⟩,
  ⟨9, 145, [2,24,29,45], [(1,1084291),(3,2395011),(4,1082274),(7,34819),(8,1082274),(9,1343873),(10,1346051),(14,1343873),(15,1346051),(16,2392994),(17,2130305),(18,296963),(21,2392994),(22,2130305),(23,1346435),(25,296963),(28,34819),(30,1344418),(31,1081729),(32,296963),(35,2130818),(36,1081858),(37,1083907),(38,2130850),(39,2392578),(43,2131995),(44,2392449),(46,296963)], [], PTree.sz⟩,
  ⟨17, 19, [2,3,8,24,29,30], [(1,2392577),(4,296963),(7,34819),(9,1344002),(10,1344001),(14,1344002),(15,1344001),(16,1083555),(17,2130434),(18,1081474),(21,34819),(22,2130434),(23,2130433),(25,296963),(28,2130433),(31,1081858),(32,1081857),(35,34819),(36,2392194),(37,1081857),(38,1345699),(39,2392578),(43,1345699),(44,2392578),(45,2392577),(46,296963)], [(0,3,67747)], PTree.cl [[1],[0,3],[2,4],[5]]⟩,
  ⟨17, 35, [3,8,9,24,30,31], [(1,2392577),(2,2392714),(4,296963),(7,34819),(10,1344001),(14,34819),(15,1344001),(16,1344138),(17,2394147),(18,1081474),(21,1344138),(22,2394147),(23,2130433),(25,296963),(28,2130433),(29,2130570),(32,1081857),(35,34819),(36,2392194),(37,1081857),(38,1081994),(39,296963),(43,1081994),(44,2132003),(45,2392577),(46,2392714)], [(2,4,7407651)], PTree.cl [[1],[2,4],[0,5],[3]]⟩,
  ⟨17, 49, [2,3,8,24,29,30], [(1,2392577),(4,296963),(7,34819),(9,1344002),(10,1344001),(14,1344002),(15,1344001),(16,1346179),(17,2130434),(18,296963),(21,34819),(22,2130434),(23,2130433),(25,296963),(28,2130433),(31,1081858),(32,1081857),(35,34819),(36,1081858),(37,1081857),(38,1084035),(39,2392578),(43,1084035),(44,2392578),(45,2392577),(46,1082018)], [(1,4,199299)], PTree.cl [[3],[1,4],[0,2],[5]]⟩,
  ⟨17, 50, [3,8,9,24,30,31], [(1,2392577),(2,2392714),(4,3180675),(7,1345667),(10,1344001),(14,2392738),(15,1344001),(16,1344138),(17,2132483),(18,2130570),(21,1344138),(22,2132483),(23,2130433),(25,3180675),(28,2130433),(29,2130570),(32,1081857),(35,3442819),(36,2394243),(37,1081857),(38,1081994),(39,3180675),(43,1081994),(44,2394627),(45,2392577),(46,2392714)], [(1,5,7539203)], PTree.cl [[4],[1,5],[0,2],[3]]⟩
]
private lemma ok_ed_7_2_3 : checkEntryOrbs 7 1 20 2 3 [1] c0_b1_7_1 c0_adj_7_1 orbs_ed_7_2_3 = true := by decide

private def orbs_ed_7_3_3 : List OrbitCert := [
  ⟨19, 35, [3,8,30,31], [(1,2392577),(2,2392585),(4,296963),(7,1343617),(9,2394123),(10,2130049),(14,34819),(15,1344001),(16,1344009),(17,1346187),(18,2130441),(21,1344009),(22,1346187),(23,2130433),(24,1345547),(25,296963),(28,2130433),(29,2130441),(32,1081857),(35,34819),(36,2392194),(37,1081857),(38,1081865),(39,296963),(43,1081994),(44,1084043),(45,2392577),(46,2392714)], [], PTree.cl [[1],[2],[0,3]]⟩,
  ⟨25, 49, [2,3,24,30], [(1,2392577),(4,296963),(7,34819),(8,2394779),(9,1343873),(10,1344001),(14,1343873),(15,1344001),(16,1346179),(17,2130305),(18,296963),(21,34819),(22,2130305),(23,2130433),(25,2130457),(28,2130433),(29,1346203),(31,1081729),(32,1081857),(35,34819),(36,1081858),(37,1081857),(38,1084035),(39,2392578),(43,1084035),(44,2392449),(45,2392577),(46,1082018)], [], PTree.cl [[1],[2],[0,3]]⟩
]
private lemma ok_ed_7_3_3 : checkEntryOrbs 7 1 19 3 3 [1] c0_b1_7_1 c0_adj_7_1 orbs_ed_7_3_3 = true := by decide

private def orbs_ed_7_1_4 : List OrbitCert := [
  ⟨1, 51, [3,8,24,30], [(1,2392586),(2,2392714),(4,296963),(7,34819),(9,1344002),(10,1344130),(14,1344002),(15,1344130),(16,1344138),(17,2130434),(18,1081474),(21,1344138),(22,2130434),(23,2130562),(25,296963),(28,2130562),(29,2130570),(31,1081858),(32,1081866),(35,34819),(36,2392194),(37,1081986),(38,1081994),(39,2392578),(43,1081994),(44,2392578),(45,2392706),(46,2392714)], [], PTree.sz⟩
]
private lemma ok_ed_7_1_4 : checkEntryOrbs 7 1 20 1 4 [1] c0_b1_7_1 c0_adj_7_1 orbs_ed_7_1_4 = true := by decide

private def orbs_ed_7_2_4 : List OrbitCert := [
  ⟨17, 51, [3,8,24,30], [(1,2392577),(2,2392714),(4,296963),(7,34819),(9,1344002),(10,1344001),(14,1344002),(15,1344001),(16,1344138),(17,2130434),(18,1081474),(21,1344138),(22,2130434),(23,2130433),(25,296963),(28,2130433),(29,2130570),(31,1081858),(32,1081857),(35,34819),(36,2392194),(37,1081857),(38,1081994),(39,2392578),(43,1081994),(44,2392578),(45,2392577),(46,2392714)], [], PTree.sz⟩
]
private lemma ok_ed_7_2_4 : checkEntryOrbs 7 1 20 2 4 [1] c0_b1_7_1 c0_adj_7_1 orbs_ed_7_2_4 = true := by decide

private lemma ok_ed_7_3_4 : checkEntryDead 7 1 3 4 [1] = true := by decide

private lemma ok_ed_7_4_4 : checkEntryDead 7 1 4 4 [1] = true := by decide

private def orbs_ed_8_3_4 : List OrbitCert := [
  ⟨19, 99, [4,9,10,35,36,42], [(1,2392577),(2,2392585),(3,2392842),(5,296963),(8,1343617),(11,1344001),(12,2130049),(16,34819),(17,1344001),(18,1344009),(19,1344266),(20,1346315),(21,2130441),(24,1344009),(25,1344266),(26,1346315),(27,2130433),(28,2130698),(29,296963),(32,34819),(33,2130433),(34,2130441),(37,1081857),(40,2130690),(41,2130698),(43,1081857),(44,1081865),(45,296963),(48,34819),(49,2392194),(50,1082114),(51,1082122),(52,1084171),(53,2392706),(57,1082122),(58,1084171),(59,2392577),(60,2392834),(61,2392842)], [], PTree.sz⟩,
  ⟨35, 99, [4,9,10,35,36,42], [(1,2394755),(2,2392705),(3,2392713),(5,296963),(8,1343617),(11,1344130),(12,2130049),(16,34819),(17,1344130),(18,1344129),(19,1344137),(20,1346315),(21,1081474),(24,1344138),(25,1344137),(26,1346315),(27,2130562),(28,2130569),(29,296963),(32,34819),(33,2130562),(34,2130561),(37,296963),(40,2130561),(41,2130569),(43,1081986),(44,1081985),(45,1081993),(48,34819),(49,2392194),(50,1081985),(51,1081993),(52,1084171),(53,2392706),(57,1082122),(58,1084171),(59,2392706),(60,2392705),(61,2392842)], [], PTree.sz⟩,
  ⟨35, 102, [10,11,17,36,42,43], [(1,2394755),(2,2392705),(3,2392713),(4,2392850),(5,3180675),(8,1343617),(9,2392850),(12,2130049),(16,3442819),(18,1344129),(19,1344137),(20,1346315),(21,2130570),(24,1344138),(25,1344137),(26,1344274),(27,2132611),(28,2130569),(29,1081610),(32,1344274),(33,2132611),(34,2130561),(35,2130706),(37,3180675),(40,2130561),(41,2130569),(44,1081985),(45,1081993),(48,3442819),(49,2394243),(50,1081985),(51,1081993),(52,1082130),(53,3180675),(57,2392330),(58,1082130),(59,2394755),(60,2392705),(61,2392842)], [], PTree.sz⟩,
  ⟨25, 305, [2,3,28,34,41,60], [(1,2392577),(4,1082402),(5,1082410),(8,34819),(9,1082402),(10,1343873),(11,1344001),(12,1346179),(16,1343873),(17,1344001),(18,1346179),(19,2393122),(20,2130305),(21,296963),(24,34819),(25,2393122),(26,2130305),(27,2130433),(29,2130457),(32,1344025),(33,2130433),(35,1344546),(36,1081729),(37,1081857),(40,34819),(42,1081858),(43,1081857),(44,1084035),(45,2130978),(48,2130946),(49,1081986),(50,1084035),(51,2130978),(52,2392578),(53,2392706),(57,2131995),(58,2392449),(59,2392577),(61,296963)], [], PTree.sz⟩
]
private lemma ok_ed_8_3_4 : checkEntryOrbs 8 1 24 3 4 [1] c0_b1_8_1 c0_adj_8_1 orbs_ed_8_3_4 = true := by decide

private def orbs_ed_8_4_4 : List OrbitCert := [
  ⟨51, 99, [4,9,10,35,36,42], [(1,2392577),(2,2392705),(3,2392713),(5,296963),(8,1343617),(11,1344001),(12,2130049),(16,34819),(17,1344001),(18,1344129),(19,1344137),(20,1346315),(21,2130441),(24,1344009),(25,1344137),(26,1346315),(27,2130433),(28,2130569),(29,296963),(32,34819),(33,2130433),(34,2130561),(37,1081857),(40,2130561),(41,2130569),(43,1081857),(44,1081985),(45,1081993),(48,34819),(49,2392194),(50,1081985),(51,1081993),(52,1084171),(53,2392706),(57,1082122),(58,1084171),(59,2392577),(60,2392705),(61,2392842)], [], PTree.sz⟩
]
private lemma ok_ed_8_4_4 : checkEntryOrbs 8 1 24 4 4 [1] c0_b1_8_1 c0_adj_8_1 orbs_ed_8_4_4 = true := by decide

/- ### Section 12: Cross-GHLM Chord-Kill Certificates (`9` entries) -/

private def orbs_cg_6_3_1_2_l2 : List OrbitCert := [
  ⟨1, 3, [], [(1,301059),(2,299011),(3,296963),(6,34819),(7,36867),(8,38915),(12,34819),(13,36867),(14,38915),(15,1081474),(18,34819),(19,36867),(20,299011),(21,296963),(24,34819),(25,2392194),(26,299011),(27,296963),(31,301059),(32,299011),(33,296963)], [], PTree.sz⟩,
  ⟨1, 65, [], [(1,1084163),(2,2394883),(3,296963),(6,34819),(7,36867),(8,38915),(12,34819),(13,36867),(14,1344258),(15,296963),(18,34819),(19,1346307),(20,299011),(21,296963),(24,2130690),(25,301059),(26,299011),(27,296963),(31,301059),(32,299011),(33,296963)], [], PTree.sz⟩,
  ⟨1, 6, [], [(1,3184771),(2,3182723),(3,3180675),(6,1345667),(7,1345795),(8,2132227),(12,3442819),(13,3444867),(14,3446915),(15,2398339),(18,3442819),(19,3444867),(20,2396291),(21,1081610),(24,3442819),(25,2394243),(26,2394371),(27,3180675),(31,2392330),(32,3182723),(33,3180675)], [], PTree.sz⟩,
  ⟨1, 68, [], [(1,1084163),(2,1082130),(3,3182851),(6,37635),(7,2392850),(8,2132227),(12,1347843),(13,1349891),(14,2136835),(15,1344274),(18,3444995),(19,1346307),(20,2398467),(21,2130706),(24,1344274),(25,2130706),(26,2394371),(27,3182851),(31,1087747),(32,3184899),(33,3182851)], [], PTree.sz⟩
]
private lemma ok_cg_6_3_1_2_l2 : checkEntryOrbs 6 1 17 1 2 [1,2,3] c0_b1_6_1 c0_adj_6_1 orbs_cg_6_3_1_2_l2 = true := by decide

private def orbs_cg_6_3_1_2_l3 : List OrbitCert := [
  ⟨1, 3, [2,7,13,19,20,26,32], [(1,301059),(3,296963),(6,34819),(8,38915),(12,34819),(14,38915),(15,1081474),(18,34819),(21,296963),(24,34819),(25,2392194),(27,296963),(31,301059),(33,296963)], [(2,4,1376386)], PTree.cl [[2,3,4],[5,6],[0,1]]⟩,
  ⟨1, 17, [20], [(1,301059),(2,1090051),(3,296963),(6,34819),(7,2138627),(8,1344002),(12,1344002),(13,1346051),(14,2130434),(15,296963),(18,2130434),(19,1350147),(21,296963),(24,34819),(25,301059),(26,1081858),(27,296963),(31,1083907),(32,2392578),(33,296963)], [], PTree.sz⟩,
  ⟨1, 18, [20], [(1,2392586),(2,1090051),(3,3180675),(6,1345667),(7,2138627),(8,1349763),(12,3442819),(13,1344010),(14,2132483),(15,2398339),(18,3442819),(19,2130442),(21,3180675),(24,3442819),(25,2394243),(26,2398723),(27,1081866),(31,1081866),(32,2394627),(33,2392586)], [], PTree.sz⟩
]
private lemma ok_cg_6_3_1_2_l3 : checkEntryOrbs 6 1 17 1 2 [1,3,4] c0_b1_6_1 c0_adj_6_1 orbs_cg_6_3_1_2_l3 = true := by decide

private lemma ok_cg_6_3_1_2_l4 : checkEntryDead 6 1 1 2 [1,4,5] = true := by decide

private def orbs_cg_6_3_2_2_l2 : List OrbitCert := [
  ⟨3, 3, [], [(1,301059),(2,299011),(3,296963),(6,1343617),(7,2394123),(8,2130049),(12,34819),(13,36867),(14,38915),(15,1081474),(18,34819),(19,36867),(20,1345547),(21,296963),(24,34819),(25,2392194),(26,299011),(27,296963),(31,301059),(32,299011),(33,296963)], [], PTree.sz⟩,
  ⟨3, 6, [], [(1,3184771),(2,3182723),(3,3180675),(6,1343617),(7,1345795),(8,2130049),(12,3442819),(13,3444867),(14,3446915),(15,2398339),(18,3442819),(19,3444867),(20,2396291),(21,1081610),(24,3442819),(25,2394243),(26,2394371),(27,3180675),(31,2392330),(32,3182723),(33,3180675)], [], PTree.sz⟩
]
private lemma ok_cg_6_3_2_2_l2 : checkEntryOrbs 6 1 14 2 2 [1,2,3] c0_b1_6_1 c0_adj_6_1 orbs_cg_6_3_2_2_l2 = true := by decide

private def orbs_cg_6_3_2_2_l3 : List OrbitCert := [
  ⟨9, 17, [], [(1,3443227),(2,1090051),(3,296963),(6,34819),(7,2398235),(8,1343873),(12,1343873),(13,1346051),(14,2130305),(15,296963),(18,2130305),(19,1350147),(20,2138139),(21,296963),(24,34819),(25,3443227),(26,1081729),(27,296963),(31,1083907),(32,2392449),(33,296963)], [], PTree.sz⟩
]
private lemma ok_cg_6_3_2_2_l3 : checkEntryOrbs 6 1 14 2 2 [1,3,4] c0_b1_6_1 c0_adj_6_1 orbs_cg_6_3_2_2_l3 = true := by decide

private lemma ok_cg_6_3_2_2_l4 : checkEntryDead 6 1 2 2 [1,4,5] = true := by decide

private def orbs_cg_7_4_1_2_l2 : List OrbitCert := [
  ⟨1, 3, [], [(1,303107),(2,301059),(3,299011),(4,296963),(7,34819),(8,36867),(9,38915),(10,40963),(14,34819),(15,36867),(16,38915),(17,40963),(18,1081474),(21,34819),(22,36867),(23,38915),(24,299011),(25,296963),(28,34819),(29,36867),(30,2396291),(31,299011),(32,296963),(35,34819),(36,2392194),(37,301059),(38,299011),(39,296963),(43,303107),(44,301059),(45,299011),(46,296963)], [], PTree.sz⟩,
  ⟨1, 129, [], [(1,1084291),(2,1086339),(3,2395011),(4,296963),(7,34819),(8,36867),(9,38915),(10,40963),(14,34819),(15,36867),(16,38915),(17,1344386),(18,296963),(21,34819),(22,36867),(23,1346435),(24,299011),(25,296963),(28,34819),(29,36867),(30,301059),(31,299011),(32,296963),(35,2130818),(36,303107),(37,301059),(38,299011),(39,296963),(43,303107),(44,301059),(45,299011),(46,296963)], [], PTree.sz⟩,
  ⟨1, 6, [], [(1,3186819),(2,3184771),(3,3182723),(4,3180675),(7,1345667),(8,1345795),(9,2134275),(10,2132227),(14,3442819),(15,3444867),(16,3446915),(17,3448963),(18,2400387),(21,3442819),(22,3444867),(23,3446915),(24,2398339),(25,1081610),(28,3442819),(29,3444867),(30,2396291),(31,3182723),(32,3180675),(35,3442819),(36,2394243),(37,2394371),(38,3182723),(39,3180675),(43,2392330),(44,3184771),(45,3182723),(46,3180675)], [], PTree.sz⟩,
  ⟨1, 132, [], [(1,1084291),(2,1082258),(3,2395011),(4,3182851),(7,37763),(8,1345795),(9,2392978),(10,2132227),(14,1347843),(15,1349891),(16,1351939),(17,2139011),(18,1344402),(21,3444995),(22,3447043),(23,1346435),(24,301955),(25,1083651),(28,3444995),(29,1344402),(30,2398467),(31,2130834),(32,3182851),(35,2132867),(36,2130834),(37,2394371),(38,3184899),(39,3182851),(43,1089795),(44,3186947),(45,3184899),(46,3182851)], [], PTree.sz⟩
]
private lemma ok_cg_7_4_1_2_l2 : checkEntryOrbs 7 1 20 1 2 [1,2,3,4] c0_b1_7_1 c0_adj_7_1 orbs_cg_7_4_1_2_l2 = true := by decide

private def orbs_cg_7_4_1_2_l3 : List OrbitCert := [
  ⟨1, 3, [3,8,15,22,29,31,38,45], [(1,303107),(2,301059),(4,296963),(7,34819),(9,38915),(10,40963),(14,34819),(16,38915),(17,40963),(18,1081474),(21,34819),(23,38915),(24,2398339),(25,296963),(28,34819),(30,301059),(32,296963),(35,34819),(36,2392194),(37,301059),(39,296963),(43,303107),(44,301059),(46,296963)], [(0,1,731139),(0,2,2824195),(1,7,2693123),(2,7,2689027),(3,5,2557955),(4,5,2562051)], PTree.cl [[0,1,2,7],[3,4,5],[6]]⟩
]
private lemma ok_cg_7_4_1_2_l3 : checkEntryOrbs 7 1 20 1 2 [1,3,4,5] c0_b1_7_1 c0_adj_7_1 orbs_cg_7_4_1_2_l3 = true := by decide

private def orbs_cg_7_4_1_2_l4 : List OrbitCert := [
  ⟨1, 48, [], [(1,2394755),(2,1090179),(3,3189251),(4,3187203),(7,41603),(8,2140675),(9,2138627),(10,1346051),(14,2392738),(15,1346051),(16,1346179),(17,2132483),(18,303747),(21,1346179),(22,2132483),(23,2132611),(24,305795),(25,303747),(28,2132611),(29,1352323),(30,2402819),(31,2400771),(32,1083907),(35,3449347),(36,2400771),(37,1083907),(38,1084035),(39,2394627),(43,1084035),(44,2394627),(45,2394755),(46,1082018)], [], PTree.sz⟩
]
private lemma ok_cg_7_4_1_2_l4 : checkEntryOrbs 7 1 20 1 2 [1,4,5,6] c0_b1_7_1 c0_adj_7_1 orbs_cg_7_4_1_2_l4 = true := by decide

private def orbs_cg_7_4_2_2_l2 : List OrbitCert := [
  ⟨3, 3, [], [(1,303107),(2,301059),(3,299011),(4,296963),(7,1343617),(8,36867),(9,2394123),(10,2130049),(14,34819),(15,36867),(16,38915),(17,40963),(18,1081474),(21,34819),(22,36867),(23,38915),(24,1345547),(25,296963),(28,34819),(29,36867),(30,2396291),(31,299011),(32,296963),(35,34819),(36,2392194),(37,301059),(38,299011),(39,296963),(43,303107),(44,301059),(45,299011),(46,296963)], [], PTree.sz⟩,
  ⟨3, 6, [], [(1,3186819),(2,3184771),(3,3182723),(4,3180675),(7,1343617),(8,1345795),(9,2134275),(10,2130049),(14,3442819),(15,3444867),(16,3446915),(17,3448963),(18,2400387),(21,3442819),(22,3444867),(23,3446915),(24,2398339),(25,1081610),(28,3442819),(29,3444867),(30,2396291),(31,3182723),(32,3180675),(35,3442819),(36,2394243),(37,2394371),(38,3182723),(39,3180675),(43,2392330),(44,3184771),(45,3182723),(46,3180675)], [], PTree.sz⟩
]
private lemma ok_cg_7_4_2_2_l2 : checkEntryOrbs 7 1 16 2 2 [1,2,3,4] c0_b1_7_1 c0_adj_7_1 orbs_cg_7_4_2_2_l2 = true := by decide

private lemma ok_cg_7_4_2_2_l3 : checkEntryDead 7 1 2 2 [1,3,4,5] = true := by decide

private lemma ok_cg_7_4_2_2_l4 : checkEntryDead 7 1 2 2 [1,4,5,6] = true := by decide

private def orbs_cg_8_4_1_2_l2 : List OrbitCert := [
  ⟨1, 3, [1,12,20,57], [(2,303107),(3,301059),(4,299011),(5,296963),(8,34819),(9,36867),(10,38915),(11,40963),(16,34819),(17,36867),(18,38915),(19,40963),(21,1081474),(24,34819),(25,36867),(26,38915),(27,40963),(28,299011),(29,296963),(32,34819),(33,36867),(34,38915),(35,301059),(36,299011),(37,296963),(40,34819),(41,36867),(42,2396291),(43,301059),(44,299011),(45,296963),(48,34819),(49,2392194),(50,303107),(51,301059),(52,299011),(53,296963),(58,303107),(59,301059),(60,299011),(61,296963)], [], PTree.sz⟩,
  ⟨1, 257, [12,49,57], [(1,1084419),(2,1086467),(3,2397187),(4,2395139),(5,296963),(8,34819),(9,36867),(10,38915),(11,40963),(16,34819),(17,36867),(18,38915),(19,40963),(20,1344514),(21,296963),(24,34819),(25,36867),(26,38915),(27,1346563),(28,299011),(29,296963),(32,34819),(33,36867),(34,1348611),(35,301059),(36,299011),(37,296963),(40,34819),(41,36867),(42,303107),(43,301059),(44,299011),(45,296963),(48,2130946),(50,303107),(51,301059),(52,299011),(53,296963),(58,303107),(59,301059),(60,299011),(61,296963)], [], PTree.sz⟩,
  ⟨1, 6, [1,20,21], [(2,3186819),(3,3184771),(4,3182723),(5,3180675),(8,1345667),(9,1345795),(10,1347843),(11,2134275),(12,2132227),(16,3442819),(17,3444867),(18,3446915),(19,3448963),(24,3442819),(25,3444867),(26,3446915),(27,3448963),(28,2400387),(29,1081610),(32,3442819),(33,3444867),(34,3446915),(35,2398339),(36,3182723),(37,3180675),(40,3442819),(41,3444867),(42,2396291),(43,2396419),(44,3182723),(45,3180675),(48,3442819),(49,2394243),(50,2394371),(51,3184771),(52,3182723),(53,3180675),(57,2392330),(58,3186819),(59,3184771),(60,3182723),(61,3180675)], [], PTree.sz⟩,
  ⟨1, 260, [19,20,57,58], [(1,1084419),(2,1082386),(3,2397187),(4,2395139),(5,3182851),(8,37891),(9,1345795),(10,1347843),(11,2393106),(12,2132227),(16,1347843),(17,1349891),(18,1351939),(21,1344530),(24,3444995),(25,3447043),(26,3449091),(27,1346563),(28,302083),(29,1083651),(32,3444995),(33,3447043),(34,1344530),(35,2400515),(36,1085699),(37,3182851),(40,3444995),(41,2135043),(42,2398467),(43,2130962),(44,3184899),(45,3182851),(48,2132995),(49,2130962),(50,2394371),(51,3186947),(52,3184899),(53,3182851),(59,3186947),(60,3184899),(61,3182851)], [], PTree.sz⟩
]
private lemma ok_cg_8_4_1_2_l2 : checkEntryOrbs 8 1 25 1 2 [1,2,3,4] c0_b1_8_1 c0_adj_8_1 orbs_cg_8_4_1_2_l2 = true := by decide

private def orbs_cg_8_4_1_2_l3 : List OrbitCert := [
  ⟨1, 3, [4,9,17,25,33,36,41,44,52,60], [(1,305155),(2,303107),(3,301059),(5,296963),(8,34819),(10,38915),(11,40963),(12,43011),(16,34819),(18,38915),(19,40963),(20,43011),(21,1081474),(24,34819),(26,38915),(27,40963),(28,2400387),(29,296963),(32,34819),(34,38915),(35,301059),(37,296963),(40,34819),(42,303107),(43,301059),(45,296963),(48,34819),(49,2392194),(50,303107),(51,301059),(53,296963),(57,305155),(58,303107),(59,301059),(61,296963)], [(0,3,2824195),(0,4,2820099),(0,5,993283),(1,6,75779),(1,7,2689027),(1,8,2693123),(2,9,2693123),(3,5,2557955),(4,5,2562051),(6,7,2562051),(6,8,2557955)], PTree.cl [[0,3,4,5],[1,6,7,8],[2,9]]⟩,
  ⟨1, 257, [], [(1,1084419),(2,2399235),(3,301059),(4,2395139),(5,296963),(8,34819),(9,39939),(10,38915),(11,40963),(12,43011),(16,34819),(17,39939),(18,38915),(19,40963),(20,1344514),(21,296963),(24,34819),(25,39939),(26,38915),(27,1346563),(28,302083),(29,296963),(32,34819),(33,39939),(34,38915),(35,301059),(36,302083),(37,296963),(40,34819),(41,1350659),(42,303107),(43,301059),(44,302083),(45,296963),(48,2130946),(49,305155),(50,303107),(51,301059),(52,302083),(53,296963),(57,305155),(58,303107),(59,301059),(60,302083),(61,296963)], [], PTree.sz⟩,
  ⟨1, 6, [], [(1,3188867),(2,3186819),(3,3184771),(4,3184899),(5,3180675),(8,1345667),(9,1345795),(10,1349763),(11,1349891),(12,2132227),(16,3442819),(17,1349891),(18,3446915),(19,3448963),(20,3451011),(21,2402435),(24,3442819),(25,3447043),(26,3446915),(27,3448963),(28,2400387),(29,1081610),(32,3442819),(33,3447043),(34,3446915),(35,2398339),(36,2398467),(37,3180675),(40,3442819),(41,3447043),(42,2398467),(43,3184771),(44,3184899),(45,3180675),(48,3442819),(49,2394243),(50,2394371),(51,3184771),(52,3184899),(53,3180675),(57,2392330),(58,3186819),(59,3184771),(60,3184899),(61,3180675)], [], PTree.sz⟩,
  ⟨1, 260, [16,24,32,37,40,45,53,61], [(1,1084419),(2,1082386),(3,1088515),(4,2395139),(5,1092611),(8,2140419),(9,1345795),(10,2136323),(11,2393106),(12,2132227),(17,1349891),(18,1351939),(19,1353987),(20,2141187),(21,1344530),(25,3447043),(26,3449091),(27,1346563),(28,302083),(29,1083651),(33,3447043),(34,1344530),(35,2400515),(36,2398467),(41,3447043),(42,2398467),(43,2130962),(44,3184899),(48,2132995),(49,2130962),(50,2394371),(51,3186947),(52,3184899),(57,1091843),(58,3188995),(59,3186947),(60,3184899)], [(0,2,2038019),(0,4,4137219),(1,4,6232323),(3,6,5445891),(3,7,7545091),(5,7,5445891)], PTree.cl [[0,1,2,4],[3,5,6,7]]⟩
]
private lemma ok_cg_8_4_1_2_l3 : checkEntryOrbs 8 1 25 1 2 [1,3,4,5] c0_b1_8_1 c0_adj_8_1 orbs_cg_8_4_1_2_l3 = true := by decide

private def orbs_cg_8_4_1_2_l4 : List OrbitCert := [
  ⟨1, 3, [3,4,9,10,17,18,25,26,33,34,35,36,41,43,44,51,52,59,60], [(1,305155),(2,303107),(5,296963),(8,34819),(11,40963),(12,43011),(16,34819),(19,40963),(20,43011),(21,1081474),(24,34819),(27,40963),(28,2400387),(29,296963),(32,34819),(37,296963),(40,34819),(42,303107),(45,296963),(48,34819),(49,2392194),(50,303107),(53,296963),(57,305155),(58,303107),(61,296963)], [(0,4,2826243),(0,7,2820099),(1,2,731139),(1,5,2826243),(1,8,2820099),(1,10,995331),(2,5,2164739),(2,8,2170883),(2,10,3092611),(3,6,2164739),(3,9,2170883),(4,7,2164739),(5,8,2164739),(5,10,1376386),(6,9,2164739),(8,10,5177474),(11,15,2951171),(11,18,2957315),(12,13,2564099),(12,16,2557955),(13,16,2951171),(14,17,2951171),(15,18,2951171)], PTree.cl [[3,6,9],[11,15,18],[0,4,7],[12,13,16],[1,2,5,8,10],[14,17]]⟩,
  ⟨1, 33, [25,26,35,51,52], [(1,2394755),(2,303107),(3,1094275),(4,3191427),(5,296963),(8,34819),(9,45699),(10,2142851),(11,1344130),(12,1346179),(16,34819),(17,1344130),(18,1346179),(19,40963),(20,43011),(21,296963),(24,34819),(27,2130562),(28,307843),(29,296963),(32,34819),(33,2130562),(34,1354371),(36,307843),(37,296963),(40,34819),(41,1356419),(42,303107),(43,1081986),(44,1084035),(45,296963),(48,34819),(49,1081986),(50,1084035),(53,2392706),(57,305155),(58,303107),(59,2392706),(60,1092227),(61,296963)], [], PTree.sz⟩,
  ⟨1, 34, [25,26,35,51,52], [(1,2394755),(2,2392714),(3,1094275),(4,3191427),(5,3180675),(8,1345667),(9,45699),(10,2142851),(11,1351811),(12,1346179),(16,3442819),(17,2140803),(18,1344138),(19,3448963),(20,3451011),(21,2130570),(24,1344138),(27,2132611),(28,2400387),(29,3180675),(32,3442819),(33,2132611),(34,2130570),(36,307843),(37,3180675),(40,3442819),(41,1356419),(42,2404995),(43,2402947),(44,1081994),(45,3180675),(48,3442819),(49,2394243),(50,1081994),(53,3180675),(57,3188867),(58,3186819),(59,2394755),(60,2392714),(61,3180675)], [], PTree.sz⟩
]
private lemma ok_cg_8_4_1_2_l4 : checkEntryOrbs 8 1 25 1 2 [1,4,5,6] c0_b1_8_1 c0_adj_8_1 orbs_cg_8_4_1_2_l4 = true := by decide

private def orbs_cg_8_4_1_2_l5 : List OrbitCert := [
  ⟨1, 48, [19,25,32,45,51,57], [(1,2394755),(2,1092227),(3,3191299),(4,3189251),(5,3189379),(8,43651),(9,2142723),(10,2140675),(11,1346051),(12,1346179),(16,2392738),(17,1346051),(18,1346179),(20,2132483),(21,305795),(24,1346179),(26,2132483),(27,2132611),(28,307843),(29,305795),(33,2132611),(34,1354371),(35,2404867),(36,2402819),(37,1083907),(40,1354371),(41,3451395),(42,2402819),(43,1083907),(44,1084035),(48,3451523),(49,2402947),(50,1084035),(52,2394627),(53,1082018),(58,2394627),(59,2394755),(60,3189251),(61,3189379)], [], PTree.sz⟩,
  ⟨1, 96, [20,26,32,45,52,58], [(1,2394755),(2,2394883),(3,1092355),(4,3191427),(5,3189379),(8,43651),(9,43779),(10,2142851),(11,2140803),(12,1346179),(16,43651),(17,2140803),(18,1346179),(19,1346307),(21,305795),(24,2392874),(25,1346307),(27,2132611),(28,305923),(29,305795),(33,2132611),(34,2132739),(35,307971),(36,305923),(37,305795),(40,2132739),(41,1354499),(42,2404995),(43,2402947),(44,1084035),(48,3451523),(49,2402947),(50,1084035),(51,1084163),(53,2394755),(57,1084163),(59,2394755),(60,2394883),(61,1082154)], [], PTree.sz⟩
]
private lemma ok_cg_8_4_1_2_l5 : checkEntryOrbs 8 1 25 1 2 [1,5,6,7] c0_b1_8_1 c0_adj_8_1 orbs_cg_8_4_1_2_l5 = true := by decide

private def orbs_cg_8_4_2_2_l2 : List OrbitCert := [
  ⟨3, 3, [1,20,57], [(2,303107),(3,301059),(4,299011),(5,296963),(8,1343617),(9,36867),(10,2396171),(11,2394123),(12,2130049),(16,34819),(17,36867),(18,38915),(19,40963),(21,1081474),(24,34819),(25,36867),(26,38915),(27,40963),(28,1345547),(29,296963),(32,34819),(33,36867),(34,38915),(35,1347595),(36,299011),(37,296963),(40,34819),(41,36867),(42,2396291),(43,301059),(44,299011),(45,296963),(48,34819),(49,2392194),(50,303107),(51,301059),(52,299011),(53,296963),(58,303107),(59,301059),(60,299011),(61,296963)], [], PTree.cl [[1],[0,2]]⟩,
  ⟨3, 6, [1,20,21], [(2,3186819),(3,3184771),(4,3182723),(5,3180675),(8,1343617),(9,1345795),(10,1347843),(11,2134275),(12,2130049),(16,3442819),(17,3444867),(18,3446915),(19,3448963),(24,3442819),(25,3444867),(26,3446915),(27,3448963),(28,2400387),(29,1081610),(32,3442819),(33,3444867),(34,3446915),(35,2398339),(36,3182723),(37,3180675),(40,3442819),(41,3444867),(42,2396291),(43,2396419),(44,3182723),(45,3180675),(48,3442819),(49,2394243),(50,2394371),(51,3184771),(52,3182723),(53,3180675),(57,2392330),(58,3186819),(59,3184771),(60,3182723),(61,3180675)], [], PTree.cl [[0],[1,2]]⟩
]
private lemma ok_cg_8_4_2_2_l2 : checkEntryOrbs 8 1 20 2 2 [1,2,3,4] c0_b1_8_1 c0_adj_8_1 orbs_cg_8_4_2_2_l2 = true := by decide

private def orbs_cg_8_4_2_2_l3 : List OrbitCert := [
  ⟨3, 3, [], [(1,305155),(2,303107),(3,301059),(4,301067),(5,296963),(8,1343617),(9,2398219),(10,38915),(11,2394123),(12,2130049),(16,34819),(17,38923),(18,38915),(19,40963),(20,43011),(21,1081474),(24,34819),(25,38923),(26,38915),(27,40963),(28,1345547),(29,296963),(32,34819),(33,38923),(34,38915),(35,301059),(36,301067),(37,296963),(40,34819),(41,38923),(42,1349643),(43,301059),(44,301067),(45,296963),(48,34819),(49,2392194),(50,303107),(51,301059),(52,301067),(53,296963),(57,305155),(58,303107),(59,301059),(60,301067),(61,296963)], [], PTree.sz⟩,
  ⟨3, 6, [], [(1,3188867),(2,3186819),(3,3184771),(4,3184899),(5,3180675),(8,1343617),(9,1345795),(10,1349763),(11,1349891),(12,2130049),(16,3442819),(17,1349891),(18,3446915),(19,3448963),(20,3451011),(21,2402435),(24,3442819),(25,3447043),(26,3446915),(27,3448963),(28,2400387),(29,1081610),(32,3442819),(33,3447043),(34,3446915),(35,2398339),(36,2398467),(37,3180675),(40,3442819),(41,3447043),(42,2398467),(43,3184771),(44,3184899),(45,3180675),(48,3442819),(49,2394243),(50,2394371),(51,3184771),(52,3184899),(53,3180675),(57,2392330),(58,3186819),(59,3184771),(60,3184899),(61,3180675)], [], PTree.sz⟩
]
private lemma ok_cg_8_4_2_2_l3 : checkEntryOrbs 8 1 20 2 2 [1,3,4,5] c0_b1_8_1 c0_adj_8_1 orbs_cg_8_4_2_2_l3 = true := by decide

private def orbs_cg_8_4_2_2_l4 : List OrbitCert := [
  ⟨17, 33, [51], [(1,2392577),(2,303107),(3,1094275),(4,3191427),(5,296963),(8,34819),(9,45699),(10,2402339),(11,1344001),(12,1346179),(16,34819),(17,1344001),(18,1346179),(19,40963),(20,2394147),(21,296963),(24,34819),(25,3187363),(26,2394147),(27,2130433),(28,307843),(29,296963),(32,34819),(33,2130433),(34,1354371),(35,2142243),(36,1352355),(37,1081857),(40,34819),(41,1356419),(42,303107),(43,1081857),(44,1084035),(45,296963),(48,34819),(49,1081986),(50,1084035),(52,2132003),(53,2392706),(57,3443363),(58,2132003),(59,2392577),(60,2400931),(61,296963)], [], PTree.sz⟩
]
private lemma ok_cg_8_4_2_2_l4 : checkEntryOrbs 8 1 20 2 2 [1,4,5,6] c0_b1_8_1 c0_adj_8_1 orbs_cg_8_4_2_2_l4 = true := by decide

private def orbs_cg_8_4_2_2_l5 : List OrbitCert := [
  ⟨3, 96, [], [(1,2394755),(2,2394883),(3,2394891),(4,3189387),(5,3189379),(8,1343617),(9,43779),(10,2142851),(11,2140803),(12,2130049),(16,43651),(17,2140803),(18,1346179),(19,1346307),(20,1346315),(21,2132619),(24,2392874),(25,1346307),(26,1346315),(27,2132611),(28,2132747),(29,305795),(32,1346315),(33,2132611),(34,2132739),(35,1354507),(36,305923),(37,305795),(40,2132739),(41,2132747),(42,3451531),(43,2402947),(44,1084035),(45,1084043),(48,3451523),(49,2402947),(50,1084035),(51,1084163),(52,1084171),(53,2394755),(57,1084163),(58,1084171),(59,2394755),(60,2394883),(61,1082154)], [], PTree.sz⟩
]
private lemma ok_cg_8_4_2_2_l5 : checkEntryOrbs 8 1 20 2 2 [1,5,6,7] c0_b1_8_1 c0_adj_8_1 orbs_cg_8_4_2_2_l5 = true := by decide

private lemma ok_cg_8_4_1_3_l2 : checkEntryDead 8 1 1 3 [1,2,3,4] = true := by decide

private lemma ok_cg_8_4_1_3_l3 : checkEntryDead 8 1 1 3 [1,3,4,5] = true := by decide

private def orbs_cg_8_4_1_3_l4 : List OrbitCert := [
  ⟨1, 35, [25,26,35,51,52], [(1,2394755),(2,2392714),(3,1094275),(4,3191427),(5,296963),(8,34819),(9,45699),(10,2142851),(11,1344130),(12,1346179),(16,34819),(17,1344130),(18,1344138),(19,40963),(20,43011),(21,1081474),(24,1344138),(27,2130562),(28,2400387),(29,296963),(32,34819),(33,2130562),(34,2130570),(36,307843),(37,296963),(40,34819),(41,1356419),(42,303107),(43,1081986),(44,1081994),(45,296963),(48,34819),(49,2392194),(50,1081994),(53,2392706),(57,305155),(58,303107),(59,2392706),(60,2392714),(61,296963)], [], PTree.sz⟩
]
private lemma ok_cg_8_4_1_3_l4 : checkEntryOrbs 8 1 23 1 3 [1,4,5,6] c0_b1_8_1 c0_adj_8_1 orbs_cg_8_4_1_3_l4 = true := by decide

private lemma ok_cg_8_4_1_3_l5 : checkEntryDead 8 1 1 3 [1,5,6,7] = true := by decide

private lemma ok_cg_9_4_1_4_l2 : checkEntryDead 9 1 1 4 [1,2,3,4] = true := by decide

private lemma ok_cg_9_4_1_4_l3 : checkEntryDead 9 1 1 4 [1,3,4,5] = true := by decide

private lemma ok_cg_9_4_1_4_l4 : checkEntryDead 9 1 1 4 [1,4,5,6] = true := by decide

private def orbs_cg_9_4_1_4_l5 : List OrbitCert := [
  ⟨1, 99, [29,30,37,59,66,67], [(1,2394755),(2,2392714),(3,2392842),(4,3193475),(5,3191427),(6,296963),(9,34819),(10,45827),(11,2144899),(12,1344130),(13,1344258),(14,1346307),(18,34819),(19,1344130),(20,1344258),(21,1344266),(22,43011),(23,45059),(24,1081474),(27,1344138),(28,1344266),(31,2130562),(32,2130698),(33,296963),(36,34819),(38,2130562),(39,2130690),(40,310019),(41,307971),(42,296963),(45,34819),(46,2130690),(47,2130698),(48,2407043),(49,1081986),(50,1081994),(51,296963),(54,34819),(55,3453571),(56,1081986),(57,1082114),(58,1082122),(60,296963),(63,34819),(64,2392194),(65,1082122),(68,2392706),(69,2392834),(73,307203),(74,305155),(75,2392706),(76,2392834),(77,2392842),(78,296963)], [], PTree.sz⟩
]
private lemma ok_cg_9_4_1_4_l5 : checkEntryOrbs 9 1 26 1 4 [1,5,6,7] c0_b1_9_1 c0_adj_9_1 orbs_cg_9_4_1_4_l5 = true := by decide

private lemma ok_cg_9_4_1_4_l6 : checkEntryDead 9 1 1 4 [1,6,7,8] = true := by decide

private lemma ok_cg_9_4_2_4_l2 : checkEntryDead 9 1 2 4 [1,2,3,4] = true := by decide

private lemma ok_cg_9_4_2_4_l3 : checkEntryDead 9 1 2 4 [1,3,4,5] = true := by decide

private lemma ok_cg_9_4_2_4_l4 : checkEntryDead 9 1 2 4 [1,4,5,6] = true := by decide

private def orbs_cg_9_4_2_4_l5 : List OrbitCert := [
  ⟨33, 99, [29,30,66,67], [(1,2394755),(2,2392705),(3,2392842),(4,3193475),(5,3191427),(6,296963),(9,34819),(10,45827),(11,2144899),(12,1344130),(13,1344129),(14,1346307),(18,34819),(19,1344130),(20,1344129),(21,1344266),(22,43011),(23,297643),(24,1081474),(27,1344138),(28,1344266),(31,2130562),(32,2130698),(33,296963),(36,34819),(37,305835),(38,2130562),(39,2130561),(40,310019),(41,307971),(42,296963),(45,34819),(46,2130561),(47,2130698),(48,2407043),(49,1081986),(50,1081985),(51,296963),(54,34819),(55,3453571),(56,1081986),(57,1081985),(58,1082122),(59,43691),(60,296963),(63,34819),(64,2392194),(65,1082122),(68,2392706),(69,2392834),(73,35499),(74,305155),(75,2392706),(76,2392705),(77,2392842),(78,296963)], [], PTree.sz⟩
]
private lemma ok_cg_9_4_2_4_l5 : checkEntryOrbs 9 1 24 2 4 [1,5,6,7] c0_b1_9_1 c0_adj_9_1 orbs_cg_9_4_2_4_l5 = true := by decide

private lemma ok_cg_9_4_2_4_l6 : checkEntryDead 9 1 2 4 [1,6,7,8] = true := by decide

/- ### Section 13: Final Assembly (`singleVertexCK`, `edgeCK`, `crossGhlmCK`) -/

private lemma fallback_eCSharp_single (hcc : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1)
    {m d : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin (m + d + 1) ⊕ Fin (m + d)))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hc1 : ∀ i : Fin (m + d), G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i))
    (hc2 : ∀ i : Fin (m + d), G.Adj (Sum.inr i)
      (Sum.inl ⟨(i.val + 1) % (m + d), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + d); omega⟩))
    (hno : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cycleGraph (2 * k) ⊑ G)) :
    (Finset.univ.filter fun p : Fin (m + d) × Fin (m + d) =>
      G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card ≤
      (if m - 2 ≤ d then 2 * (m + d) else 2 * (m + d) + (m - 2 - d) * ((m + d) / ((d + 3) / 2))) := by
  let L := m + d
  let emb : Fin L ⊕ Fin L → Fin (L + 1) ⊕ Fin L := Sum.map (fun i => ⟨i.val, by omega⟩) id
  have hemb : Function.Injective emb := by
    intro a b h; cases a <;> cases b <;> simp [emb] at h
    · exact congrArg Sum.inl (Fin.ext h)
    · exact congrArg Sum.inr h
  let G0 : SimpleGraph (Fin L ⊕ Fin L) := G.comap emb
  have hno0 : ∀ k : ℕ, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G0) := by
    intro k hk1 hk2 ⟨c⟩
    exact hno k hk1 hk2 ⟨⟨⟨emb ∘ c.toHom, fun h => c.toHom.map_rel h⟩, hemb.comp c.injective⟩⟩
  exact hcc.2.1 m d hm hd G0
    (fun u v h => by cases u <;> cases v <;> exact hbip _ _ h) hc1 hc2 hno0

private lemma fallback_eCSharp_ab (hcc : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1)
    {m a b : ℕ} (hm : 5 ≤ m)
    (G : SimpleGraph (Fin (m + 1 + a) ⊕ Fin (m + 1 + b)))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hc1 : ∀ i : Fin (m + 1), G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩))
    (hc2 : ∀ i : Fin (m + 1), G.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % (m + 1), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + 1); omega⟩))
    (hno : ¬ (cycleGraph (2 * m) ⊑ G)) :
    (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) =>
      G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr ⟨p.2.val, by omega⟩)).card ≤
      (if m - 2 ≤ 1 then 2 * (m + 1) else 2 * (m + 1) + (m - 2 - 1) * ((m + 1) / ((1 + 3) / 2))) := by
  let L := m + 1
  let emb : Fin L ⊕ Fin L → Fin (L + a) ⊕ Fin (L + b) :=
    Sum.map (fun i => ⟨i.val, by omega⟩) (fun j => ⟨j.val, by omega⟩)
  have hemb : Function.Injective emb := by
    intro x y h; cases x <;> cases y <;> simp [emb] at h
    · exact congrArg Sum.inl (Fin.ext h)
    · exact congrArg Sum.inr (Fin.ext h)
  let G0 : SimpleGraph (Fin L ⊕ Fin L) := G.comap emb
  have hno0 : ∀ k : ℕ, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G0) := by
    intro k hk1 hk2 ⟨c⟩
    have hkm : k = m := by omega
    subst hkm
    exact hno ⟨⟨⟨emb ∘ c.toHom, fun h => c.toHom.map_rel h⟩, hemb.comp c.injective⟩⟩
  exact hcc.2.1 m 1 hm (by omega) G0
    (fun u v h => by cases u <;> cases v <;> exact hbip _ _ h) hc1 hc2 hno0

private def eCSharp' (m d : ℕ) : ℕ :=
  let L := m + d
  if m - 2 ≤ d then 2 * L
  else 2 * L + (m - 2 - d) * (L / ((d + 3) / 2))

private def svVal (m d W0 : ℕ) : ℕ :=
  match m, d, W0 with
  | 6, 1, 2 => 20 | 6, 1, 3 => 19 | 6, 2, 2 => 20
  | 7, 1, 2 => 24 | 7, 1, 3 => 24 | 7, 1, 4 => 24 | 7, 2, 2 => 27 | 7, 2, 3 => 23
  | 8, 1, 2 => 37 | 8, 1, 3 => 30 | 8, 1, 4 => 28 | 8, 2, 2 => 35 | 8, 2, 3 => 28 | 8, 2, 4 => 28
  | 9, 1, 2 => 44 | 9, 1, 3 => 36 | 9, 1, 4 => 34 | 9, 2, 2 => 41 | 9, 2, 3 => 32 | 9, 2, 4 => 32
  | _, _, _ => eCSharp' m d

private def edVal (m wA wY : ℕ) : ℕ :=
  let lo := min wA wY
  let hi := max wA wY
  match m, lo, hi with
  | 5, 2, 2 => 14 | 6, 1, 3 => 16 | 6, 2, 3 => 0 | 6, 3, 3 => 0
  | 7, 1, 3 => 21 | 7, 2, 3 => 20 | 7, 3, 3 => 19
  | 7, 1, 4 => 20 | 7, 2, 4 => 20 | 7, 3, 4 => 0 | 7, 4, 4 => 0
  | 8, 3, 4 => 24 | 8, 4, 4 => 24
  | _, _, _ => eCSharp' m 1

private def cgVal (m delta wA wY : ℕ) : ℕ :=
  let lo := min wA wY
  let hi := max wA wY
  match m, delta, lo, hi with
  | 6, 3, 1, 2 => 17 | 6, 3, 2, 2 => 14
  | 7, 4, 1, 2 => 20 | 7, 4, 2, 2 => 16
  | 8, 4, 1, 2 => 25 | 8, 4, 2, 2 => 20 | 8, 4, 1, 3 => 23
  | 9, 4, 1, 4 => 26 | 9, 4, 2, 4 => 24
  | _, _, _, _ => eCSharp' m 1

private lemma engine_singleVertexCK
    (hcc : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1) :
    ∀ (m d : ℕ) (_hm : 5 ≤ m) (_hm9 : m ≤ 9) (_hd : d = 1 ∨ d = 2),
      let L := m + d
      ∀ G : SimpleGraph (Fin (L + 1) ⊕ Fin L),
        (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
        (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i)) →
        (∀ i : Fin L, G.Adj (Sum.inr i)
          (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
        (∀ k : ℕ, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G)) →
        let W0 := (Finset.univ.filter fun j : Fin L => G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr j)).card
        (Finset.univ.filter fun p : Fin L × Fin L =>
          G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card ≤ svVal m d W0 := by
  intro m d hm hm9 hd
  dsimp only
  intro G hbip hc1 hc2 hno
  unfold svVal
  generalize hW0_eq : (Finset.univ.filter fun j : Fin (m + d) => G.Adj (Sum.inl ⟨m + d, by omega⟩) (Sum.inr j)).card = W0
  have hm_cases : m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl | rfl <;> rcases hd with rfl | rfl

  · exact fallback_eCSharp_single hcc (by omega) (by omega) G hbip hc1 hc2 hno
  · exact fallback_eCSharp_single hcc (by omega) (by omega) G hbip hc1 hc2 hno
  ·
    by_cases hW0 : W0 = 2
    · subst hW0; exact sv_mixed_sound (by omega) (by omega) (by omega) c0_b1_6_1 c0_b2_6_1 c0_adj_6_1 c0_ok1_6_1 c0_ok2_6_1 c0_okadj_6_1 orbs_sv_6_1_2 uk_sv_6_1_2 ok_cov_sv_6_1_2 ok_orbs_sv_6_1_2 ok_uk_sv_6_1_2 G hc1 hc2 (hno 6 (by omega) (by omega)) hW0_eq
    ·
        by_cases hW1 : W0 = 3
        · subst hW1; exact sv_entry_sound (by omega) (by omega) (by omega) (by omega) c0_b1_6_1 c0_b2_6_1 c0_adj_6_1 c0_ok1_6_1 c0_ok2_6_1 c0_okadj_6_1 orbs_sv_6_1_3 ok_sv_6_1_3 G hc1 hc2 hno hW0_eq
        ·
            split <;> first | (exfalso; omega) | exact fallback_eCSharp_single hcc (by omega) (by omega) G hbip hc1 hc2 hno
  ·
    by_cases hW0 : W0 = 2
    · subst hW0; exact sv_entry_sound (by omega) (by omega) (by omega) (by omega) c0_b1_6_2 c0_b2_6_2 c0_adj_6_2 c0_ok1_6_2 c0_ok2_6_2 c0_okadj_6_2 orbs_sv_6_2_2 ok_sv_6_2_2 G hc1 hc2 hno hW0_eq
    ·
        split <;> first | (exfalso; omega) | exact fallback_eCSharp_single hcc (by omega) (by omega) G hbip hc1 hc2 hno
  ·
    by_cases hW0 : W0 = 2
    · subst hW0; exact sv_mixed_sound (by omega) (by omega) (by omega) c0_b1_7_1 c0_b2_7_1 c0_adj_7_1 c0_ok1_7_1 c0_ok2_7_1 c0_okadj_7_1 orbs_sv_7_1_2 uk_sv_7_1_2 ok_cov_sv_7_1_2 ok_orbs_sv_7_1_2 ok_uk_sv_7_1_2 G hc1 hc2 (hno 7 (by omega) (by omega)) hW0_eq
    ·
        by_cases hW1 : W0 = 3
        · subst hW1; exact sv_entry_sound (by omega) (by omega) (by omega) (by omega) c0_b1_7_1 c0_b2_7_1 c0_adj_7_1 c0_ok1_7_1 c0_ok2_7_1 c0_okadj_7_1 orbs_sv_7_1_3 ok_sv_7_1_3 G hc1 hc2 hno hW0_eq
        ·
            by_cases hW2 : W0 = 4
            · subst hW2; exact sv_entry_sound (by omega) (by omega) (by omega) (by omega) c0_b1_7_1 c0_b2_7_1 c0_adj_7_1 c0_ok1_7_1 c0_ok2_7_1 c0_okadj_7_1 orbs_sv_7_1_4 ok_sv_7_1_4 G hc1 hc2 hno hW0_eq
            ·
                split <;> first | (exfalso; omega) | exact fallback_eCSharp_single hcc (by omega) (by omega) G hbip hc1 hc2 hno
  ·
    by_cases hW0 : W0 = 2
    · subst hW0; exact sv_entry_sound (by omega) (by omega) (by omega) (by omega) c0_b1_7_2 c0_b2_7_2 c0_adj_7_2 c0_ok1_7_2 c0_ok2_7_2 c0_okadj_7_2 orbs_sv_7_2_2 ok_sv_7_2_2 G hc1 hc2 hno hW0_eq
    ·
        by_cases hW1 : W0 = 3
        · subst hW1; exact sv_entry_sound (by omega) (by omega) (by omega) (by omega) c0_b1_7_2 c0_b2_7_2 c0_adj_7_2 c0_ok1_7_2 c0_ok2_7_2 c0_okadj_7_2 orbs_sv_7_2_3 ok_sv_7_2_3 G hc1 hc2 hno hW0_eq
        ·
            split <;> first | (exfalso; omega) | exact fallback_eCSharp_single hcc (by omega) (by omega) G hbip hc1 hc2 hno
  ·
    by_cases hW0 : W0 = 2
    · subst hW0; exact sv_entry_sound (by omega) (by omega) (by omega) (by omega) c0_b1_8_1 c0_b2_8_1 c0_adj_8_1 c0_ok1_8_1 c0_ok2_8_1 c0_okadj_8_1 orbs_sv_8_1_2 ok_sv_8_1_2 G hc1 hc2 hno hW0_eq
    ·
        by_cases hW1 : W0 = 3
        · subst hW1; exact sv_entry_sound (by omega) (by omega) (by omega) (by omega) c0_b1_8_1 c0_b2_8_1 c0_adj_8_1 c0_ok1_8_1 c0_ok2_8_1 c0_okadj_8_1 orbs_sv_8_1_3 ok_sv_8_1_3 G hc1 hc2 hno hW0_eq
        ·
            by_cases hW2 : W0 = 4
            · subst hW2; exact sv_entry_sound (by omega) (by omega) (by omega) (by omega) c0_b1_8_1 c0_b2_8_1 c0_adj_8_1 c0_ok1_8_1 c0_ok2_8_1 c0_okadj_8_1 orbs_sv_8_1_4 ok_sv_8_1_4 G hc1 hc2 hno hW0_eq
            ·
                split <;> first | (exfalso; omega) | exact fallback_eCSharp_single hcc (by omega) (by omega) G hbip hc1 hc2 hno
  ·
    by_cases hW0 : W0 = 2
    · subst hW0; exact sv_entry_sound (by omega) (by omega) (by omega) (by omega) c0_b1_8_2 c0_b2_8_2 c0_adj_8_2 c0_ok1_8_2 c0_ok2_8_2 c0_okadj_8_2 orbs_sv_8_2_2 ok_sv_8_2_2 G hc1 hc2 hno hW0_eq
    ·
        by_cases hW1 : W0 = 3
        · subst hW1; exact sv_entry_sound (by omega) (by omega) (by omega) (by omega) c0_b1_8_2 c0_b2_8_2 c0_adj_8_2 c0_ok1_8_2 c0_ok2_8_2 c0_okadj_8_2 orbs_sv_8_2_3 ok_sv_8_2_3 G hc1 hc2 hno hW0_eq
        ·
            by_cases hW2 : W0 = 4
            · subst hW2; exact sv_entry_sound (by omega) (by omega) (by omega) (by omega) c0_b1_8_2 c0_b2_8_2 c0_adj_8_2 c0_ok1_8_2 c0_ok2_8_2 c0_okadj_8_2 orbs_sv_8_2_4 ok_sv_8_2_4 G hc1 hc2 hno hW0_eq
            ·
                split <;> first | (exfalso; omega) | exact fallback_eCSharp_single hcc (by omega) (by omega) G hbip hc1 hc2 hno
  ·
    by_cases hW0 : W0 = 2
    · subst hW0; exact sv_entry_sound (by omega) (by omega) (by omega) (by omega) c0_b1_9_1 c0_b2_9_1 c0_adj_9_1 c0_ok1_9_1 c0_ok2_9_1 c0_okadj_9_1 orbs_sv_9_1_2 ok_sv_9_1_2 G hc1 hc2 hno hW0_eq
    ·
        by_cases hW1 : W0 = 3
        · subst hW1; exact sv_entry_sound (by omega) (by omega) (by omega) (by omega) c0_b1_9_1 c0_b2_9_1 c0_adj_9_1 c0_ok1_9_1 c0_ok2_9_1 c0_okadj_9_1 orbs_sv_9_1_3 ok_sv_9_1_3 G hc1 hc2 hno hW0_eq
        ·
            by_cases hW2 : W0 = 4
            · subst hW2; exact sv_entry_sound (by omega) (by omega) (by omega) (by omega) c0_b1_9_1 c0_b2_9_1 c0_adj_9_1 c0_ok1_9_1 c0_ok2_9_1 c0_okadj_9_1 orbs_sv_9_1_4 ok_sv_9_1_4 G hc1 hc2 hno hW0_eq
            ·
                split <;> first | (exfalso; omega) | exact fallback_eCSharp_single hcc (by omega) (by omega) G hbip hc1 hc2 hno
  ·
    by_cases hW0 : W0 = 2
    · subst hW0; exact sv_entry_sound (by omega) (by omega) (by omega) (by omega) c0_b1_9_2 c0_b2_9_2 c0_adj_9_2 c0_ok1_9_2 c0_ok2_9_2 c0_okadj_9_2 orbs_sv_9_2_2 ok_sv_9_2_2 G hc1 hc2 hno hW0_eq
    ·
        by_cases hW1 : W0 = 3
        · subst hW1; exact sv_entry_sound (by omega) (by omega) (by omega) (by omega) c0_b1_9_2 c0_b2_9_2 c0_adj_9_2 c0_ok1_9_2 c0_ok2_9_2 c0_okadj_9_2 orbs_sv_9_2_3 ok_sv_9_2_3 G hc1 hc2 hno hW0_eq
        ·
            by_cases hW2 : W0 = 4
            · subst hW2; exact sv_entry_sound (by omega) (by omega) (by omega) (by omega) c0_b1_9_2 c0_b2_9_2 c0_adj_9_2 c0_ok1_9_2 c0_ok2_9_2 c0_okadj_9_2 orbs_sv_9_2_4 ok_sv_9_2_4 G hc1 hc2 hno hW0_eq
            ·
                split <;> first | (exfalso; omega) | exact fallback_eCSharp_single hcc (by omega) (by omega) G hbip hc1 hc2 hno

private lemma engine_edgeCK
    (hcc : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1) :
    ∀ (m : ℕ) (_hm : 5 ≤ m) (_hm8 : m ≤ 8),
      let L := m + 1
      ∀ G : SimpleGraph (Fin (L + 1) ⊕ Fin (L + 1)),
        (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
        (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
        (∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
          (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
        G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr ⟨L, by omega⟩) →
        ¬ (cycleGraph (2 * m) ⊑ G) →
        let wA := (Finset.univ.filter fun j : Fin L =>
          G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr ⟨j.val, by omega⟩)).card
        let wY := (Finset.univ.filter fun i : Fin L =>
          G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨L, by omega⟩)).card
        (edVal m wA wY = 0 → False) ∧
        (Finset.univ.filter fun p : Fin L × Fin L =>
          G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr ⟨p.2.val, by omega⟩)).card ≤ edVal m wA wY := by
  intro m hm hm8
  dsimp only
  intro G hbip hc1 hc2 huv hno
  obtain ⟨V, G', emb, u', v', S', T', hemb, hc1', hc2', hno', hu_out, hv_out, hSc, hTc, hS', hT', hP', hE_eq⟩ :=
    cross_symm_reduce hm G hc1 hc2 hno (⟨0, by omega⟩ : Fin 1) (⟨0, by omega⟩ : Fin 1) [1] (by
      intro ell hell; simp at hell; subst hell
      refine ⟨SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil, ?_, rfl, ?_⟩
      · simp [SimpleGraph.Walk.isPath_def]
      · intro z hz; simp at hz; rcases hz with rfl | rfl <;> dsimp <;> omega)
  dsimp only at hSc hTc hE_eq
  unfold edVal; dsimp only
  generalize hlo_eq : min (Finset.univ.filter fun j : Fin (m + 1) => G.Adj (Sum.inl ⟨m + 1, by omega⟩) (Sum.inr ⟨j.val, by omega⟩)).card
                (Finset.univ.filter fun i : Fin (m + 1) => G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨m + 1, by omega⟩)).card = lo
  generalize hhi_eq : max (Finset.univ.filter fun j : Fin (m + 1) => G.Adj (Sum.inl ⟨m + 1, by omega⟩) (Sum.inr ⟨j.val, by omega⟩)).card
                (Finset.univ.filter fun i : Fin (m + 1) => G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨m + 1, by omega⟩)).card = hi
  rw [hlo_eq] at hSc; rw [hhi_eq] at hTc
  have hm_cases : m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl

  ·
    by_cases hC0 : lo = 2 ∧ hi = 2
    · rcases hC0 with ⟨rfl, rfl⟩; exact ⟨by simp, by rw [hE_eq]; exact entryOrbs_sound (by omega) (by omega) (by omega) (by omega) c0_b1_5_1 c0_b2_5_1 c0_adj_5_1 c0_ok1_5_1 c0_ok2_5_1 c0_okadj_5_1 [1] orbs_ed_5_2_2 ok_ed_5_2_2 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' hP'⟩
    ·
        split <;> first | (exfalso; omega) | exact ⟨by intro h; dsimp [eCSharp'] at h; omega, fallback_eCSharp_ab hcc (by omega) G hbip hc1 hc2 hno⟩
  ·
    by_cases hC0 : lo = 1 ∧ hi = 3
    · rcases hC0 with ⟨rfl, rfl⟩; exact ⟨by simp, by rw [hE_eq]; exact entryOrbs_sound (by omega) (by omega) (by omega) (by omega) c0_b1_6_1 c0_b2_6_1 c0_adj_6_1 c0_ok1_6_1 c0_ok2_6_1 c0_okadj_6_1 [1] orbs_ed_6_1_3 ok_ed_6_1_3 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' hP'⟩
    ·
        by_cases hC1 : lo = 2 ∧ hi = 3
        · rcases hC1 with ⟨rfl, rfl⟩; exact False.elim (entryDead_sound (by omega) (by omega) (by omega) [1] ok_ed_6_2_3 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' hP')
        ·
            by_cases hC2 : lo = 3 ∧ hi = 3
            · rcases hC2 with ⟨rfl, rfl⟩; exact False.elim (entryDead_sound (by omega) (by omega) (by omega) [1] ok_ed_6_3_3 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' hP')
            ·
                split <;> first | (exfalso; omega) | exact ⟨by intro h; dsimp [eCSharp'] at h; omega, fallback_eCSharp_ab hcc (by omega) G hbip hc1 hc2 hno⟩
  ·
    by_cases hC0 : lo = 1 ∧ hi = 3
    · rcases hC0 with ⟨rfl, rfl⟩; exact ⟨by simp, by rw [hE_eq]; exact entryOrbs_sound (by omega) (by omega) (by omega) (by omega) c0_b1_7_1 c0_b2_7_1 c0_adj_7_1 c0_ok1_7_1 c0_ok2_7_1 c0_okadj_7_1 [1] orbs_ed_7_1_3 ok_ed_7_1_3 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' hP'⟩
    ·
        by_cases hC1 : lo = 2 ∧ hi = 3
        · rcases hC1 with ⟨rfl, rfl⟩; exact ⟨by simp, by rw [hE_eq]; exact entryOrbs_sound (by omega) (by omega) (by omega) (by omega) c0_b1_7_1 c0_b2_7_1 c0_adj_7_1 c0_ok1_7_1 c0_ok2_7_1 c0_okadj_7_1 [1] orbs_ed_7_2_3 ok_ed_7_2_3 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' hP'⟩
        ·
            by_cases hC2 : lo = 3 ∧ hi = 3
            · rcases hC2 with ⟨rfl, rfl⟩; exact ⟨by simp, by rw [hE_eq]; exact entryOrbs_sound (by omega) (by omega) (by omega) (by omega) c0_b1_7_1 c0_b2_7_1 c0_adj_7_1 c0_ok1_7_1 c0_ok2_7_1 c0_okadj_7_1 [1] orbs_ed_7_3_3 ok_ed_7_3_3 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' hP'⟩
            ·
                by_cases hC3 : lo = 1 ∧ hi = 4
                · rcases hC3 with ⟨rfl, rfl⟩; exact ⟨by simp, by rw [hE_eq]; exact entryOrbs_sound (by omega) (by omega) (by omega) (by omega) c0_b1_7_1 c0_b2_7_1 c0_adj_7_1 c0_ok1_7_1 c0_ok2_7_1 c0_okadj_7_1 [1] orbs_ed_7_1_4 ok_ed_7_1_4 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' hP'⟩
                ·
                    by_cases hC4 : lo = 2 ∧ hi = 4
                    · rcases hC4 with ⟨rfl, rfl⟩; exact ⟨by simp, by rw [hE_eq]; exact entryOrbs_sound (by omega) (by omega) (by omega) (by omega) c0_b1_7_1 c0_b2_7_1 c0_adj_7_1 c0_ok1_7_1 c0_ok2_7_1 c0_okadj_7_1 [1] orbs_ed_7_2_4 ok_ed_7_2_4 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' hP'⟩
                    ·
                        by_cases hC5 : lo = 3 ∧ hi = 4
                        · rcases hC5 with ⟨rfl, rfl⟩; exact False.elim (entryDead_sound (by omega) (by omega) (by omega) [1] ok_ed_7_3_4 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' hP')
                        ·
                            by_cases hC6 : lo = 4 ∧ hi = 4
                            · rcases hC6 with ⟨rfl, rfl⟩; exact False.elim (entryDead_sound (by omega) (by omega) (by omega) [1] ok_ed_7_4_4 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' hP')
                            ·
                                split <;> first | (exfalso; omega) | exact ⟨by intro h; dsimp [eCSharp'] at h; omega, fallback_eCSharp_ab hcc (by omega) G hbip hc1 hc2 hno⟩
  ·
    by_cases hC0 : lo = 3 ∧ hi = 4
    · rcases hC0 with ⟨rfl, rfl⟩; exact ⟨by simp, by rw [hE_eq]; exact entryOrbs_sound (by omega) (by omega) (by omega) (by omega) c0_b1_8_1 c0_b2_8_1 c0_adj_8_1 c0_ok1_8_1 c0_ok2_8_1 c0_okadj_8_1 [1] orbs_ed_8_3_4 ok_ed_8_3_4 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' hP'⟩
    ·
        by_cases hC1 : lo = 4 ∧ hi = 4
        · rcases hC1 with ⟨rfl, rfl⟩; exact ⟨by simp, by rw [hE_eq]; exact entryOrbs_sound (by omega) (by omega) (by omega) (by omega) c0_b1_8_1 c0_b2_8_1 c0_adj_8_1 c0_ok1_8_1 c0_ok2_8_1 c0_okadj_8_1 [1] orbs_ed_8_4_4 ok_ed_8_4_4 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' hP'⟩
        ·
            split <;> first | (exfalso; omega) | exact ⟨by intro h; dsimp [eCSharp'] at h; omega, fallback_eCSharp_ab hcc (by omega) G hbip hc1 hc2 hno⟩

private lemma map_induce_walk {V : Type*} {G : SimpleGraph V} {s : Set V}
    {x y : s} (P : (G.induce s).Walk x y) (hP : P.IsPath) :
    ∃ Q : G.Walk x.val y.val, Q.IsPath ∧ Q.length = P.length ∧ ∀ z ∈ Q.support, z ∈ s := by
  let hom : G.induce s →g G := { toFun := Subtype.val, map_rel' := id }
  refine ⟨P.map hom, hP.map Subtype.val_injective, SimpleGraph.Walk.length_map hom P, fun z hz => ?_⟩
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
  obtain ⟨w, _, rfl⟩ := hz
  exact w.property

private lemma engine_crossGhlmCK
    (hcc : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1) :
    ∀ (m delta a b : ℕ) (_hm : 6 ≤ m) (_hm9 : m ≤ 9) (_hd3 : 3 ≤ delta) (_hd4 : delta ≤ 4),
      let L := m + 1
      ∀ G : SimpleGraph (Fin (L + a) ⊕ Fin (L + b)),
        (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
        (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
        (∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
          (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
        ¬ (cycleGraph (2 * m) ⊑ G) →
        ∀ (u : Fin a) (v : Fin b) (l0 : ℕ),
          G.Adj (Sum.inl ⟨L + u.val, by omega⟩) (Sum.inr ⟨L + v.val, by omega⟩) →
          2 ≤ l0 → l0 + delta - 2 ≤ m - 1 →
          (∀ ell : ℕ, l0 ≤ ell → ell ≤ l0 + delta - 2 →
            ∃ P : (G.induce {z : Fin (L + a) ⊕ Fin (L + b) |
              match z with | Sum.inl i => L ≤ i.val | Sum.inr j => L ≤ j.val}).Walk
                ⟨Sum.inl ⟨L + u.val, by omega⟩, by simp⟩
                ⟨Sum.inr ⟨L + v.val, by omega⟩, by simp⟩,
              P.IsPath ∧ P.length = 2 * ell - 1) →
          let wA := (Finset.univ.filter fun j : Fin L =>
            G.Adj (Sum.inl ⟨L + u.val, by omega⟩) (Sum.inr ⟨j.val, by omega⟩)).card
          let wY := (Finset.univ.filter fun i : Fin L =>
            G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨L + v.val, by omega⟩)).card
          (Finset.univ.filter fun p : Fin L × Fin L =>
            G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr ⟨p.2.val, by omega⟩)).card ≤
            cgVal m delta wA wY := by
  intro m delta a b hm hm9 hd3 hd4
  dsimp only
  intro G hbip hc1 hc2 hno u v l0 huv hl0_lo hl0_hi hpaths
  let E_ell : List ℕ := 1 :: (List.range (delta - 1)).map (fun j => l0 + j)
  have hP_all : ∀ ell ∈ E_ell,
      ∃ P : G.Walk (Sum.inl ⟨m + 1 + u.val, by omega⟩) (Sum.inr ⟨m + 1 + v.val, by omega⟩),
        P.IsPath ∧ P.length = 2 * ell - 1 ∧
        ∀ z ∈ P.support, match z with | Sum.inl i => m + 1 ≤ i.val | Sum.inr j => m + 1 ≤ j.val := by
    intro ell hell
    dsimp only [E_ell] at hell
    rw [List.mem_cons, List.mem_map] at hell
    rcases hell with rfl | ⟨j, hj, rfl⟩
    · refine ⟨SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil, ?_, rfl, ?_⟩
      · simp [SimpleGraph.Walk.isPath_def]
      · intro z hz; simp at hz; rcases hz with rfl | rfl <;> dsimp <;> omega
    · rw [List.mem_range] at hj
      obtain ⟨P0, hP0_path, hP0_len⟩ := hpaths (l0 + j) (by omega) (by omega)
      obtain ⟨Q, hQp, hQl, hQs⟩ := map_induce_walk P0 hP0_path
      exact ⟨Q, hQp, hQl.trans hP0_len, fun z hz => by have h := hQs z hz; cases z <;> exact h⟩
  obtain ⟨V, G', emb, u', v', S', T', hemb, hc1', hc2', hno', hu_out, hv_out, hSc, hTc, hS', hT', hP', hE_eq⟩ :=
    cross_symm_reduce (by omega) G hc1 hc2 hno u v E_ell hP_all
  unfold cgVal; dsimp only
  generalize hlo_eq : min (Finset.univ.filter fun j : Fin (m + 1) => G.Adj (Sum.inl ⟨m + 1 + u.val, by omega⟩) (Sum.inr ⟨j.val, by omega⟩)).card
                (Finset.univ.filter fun i : Fin (m + 1) => G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨m + 1 + v.val, by omega⟩)).card = lo
  generalize hhi_eq : max (Finset.univ.filter fun j : Fin (m + 1) => G.Adj (Sum.inl ⟨m + 1 + u.val, by omega⟩) (Sum.inr ⟨j.val, by omega⟩)).card
                (Finset.univ.filter fun i : Fin (m + 1) => G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨m + 1 + v.val, by omega⟩)).card = hi
  rw [hlo_eq] at hSc; rw [hhi_eq] at hTc
  have hm_cases : m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
  have hd_cases : delta = 3 ∨ delta = 4 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl <;> rcases hd_cases with rfl | rfl

  ·
    by_cases hC0 : lo = 1 ∧ hi = 2
    · rcases hC0 with ⟨rfl, rfl⟩
      have hl0_cases : l0 = 2 ∨ l0 = 3 ∨ l0 = 4 := by omega
      rcases hl0_cases with rfl | rfl | rfl
      · rw [hE_eq]; exact entryOrbs_sound (by omega) (by omega) (by omega) (by omega) c0_b1_6_1 c0_b2_6_1 c0_adj_6_1 c0_ok1_6_1 c0_ok2_6_1 c0_okadj_6_1 [1,2,3] orbs_cg_6_3_1_2_l2 ok_cg_6_3_1_2_l2 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,2,3]).symm ▸ hell))
      · rw [hE_eq]; exact entryOrbs_sound (by omega) (by omega) (by omega) (by omega) c0_b1_6_1 c0_b2_6_1 c0_adj_6_1 c0_ok1_6_1 c0_ok2_6_1 c0_okadj_6_1 [1,3,4] orbs_cg_6_3_1_2_l3 ok_cg_6_3_1_2_l3 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,3,4]).symm ▸ hell))
      · exact False.elim (entryDead_sound (by omega) (by omega) (by omega) [1,4,5] ok_cg_6_3_1_2_l4 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,4,5]).symm ▸ hell)))
    ·
        by_cases hC1 : lo = 2 ∧ hi = 2
        · rcases hC1 with ⟨rfl, rfl⟩
          have hl0_cases : l0 = 2 ∨ l0 = 3 ∨ l0 = 4 := by omega
          rcases hl0_cases with rfl | rfl | rfl
          · rw [hE_eq]; exact entryOrbs_sound (by omega) (by omega) (by omega) (by omega) c0_b1_6_1 c0_b2_6_1 c0_adj_6_1 c0_ok1_6_1 c0_ok2_6_1 c0_okadj_6_1 [1,2,3] orbs_cg_6_3_2_2_l2 ok_cg_6_3_2_2_l2 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,2,3]).symm ▸ hell))
          · rw [hE_eq]; exact entryOrbs_sound (by omega) (by omega) (by omega) (by omega) c0_b1_6_1 c0_b2_6_1 c0_adj_6_1 c0_ok1_6_1 c0_ok2_6_1 c0_okadj_6_1 [1,3,4] orbs_cg_6_3_2_2_l3 ok_cg_6_3_2_2_l3 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,3,4]).symm ▸ hell))
          · exact False.elim (entryDead_sound (by omega) (by omega) (by omega) [1,4,5] ok_cg_6_3_2_2_l4 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,4,5]).symm ▸ hell)))
        ·
            split <;> first | (exfalso; omega) | exact fallback_eCSharp_ab hcc (by omega) G hbip hc1 hc2 hno
  · exact fallback_eCSharp_ab hcc (by omega) G hbip hc1 hc2 hno
  · exact fallback_eCSharp_ab hcc (by omega) G hbip hc1 hc2 hno
  ·
    by_cases hC0 : lo = 1 ∧ hi = 2
    · rcases hC0 with ⟨rfl, rfl⟩
      have hl0_cases : l0 = 2 ∨ l0 = 3 ∨ l0 = 4 := by omega
      rcases hl0_cases with rfl | rfl | rfl
      · rw [hE_eq]; exact entryOrbs_sound (by omega) (by omega) (by omega) (by omega) c0_b1_7_1 c0_b2_7_1 c0_adj_7_1 c0_ok1_7_1 c0_ok2_7_1 c0_okadj_7_1 [1,2,3,4] orbs_cg_7_4_1_2_l2 ok_cg_7_4_1_2_l2 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,2,3,4]).symm ▸ hell))
      · rw [hE_eq]; exact entryOrbs_sound (by omega) (by omega) (by omega) (by omega) c0_b1_7_1 c0_b2_7_1 c0_adj_7_1 c0_ok1_7_1 c0_ok2_7_1 c0_okadj_7_1 [1,3,4,5] orbs_cg_7_4_1_2_l3 ok_cg_7_4_1_2_l3 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,3,4,5]).symm ▸ hell))
      · rw [hE_eq]; exact entryOrbs_sound (by omega) (by omega) (by omega) (by omega) c0_b1_7_1 c0_b2_7_1 c0_adj_7_1 c0_ok1_7_1 c0_ok2_7_1 c0_okadj_7_1 [1,4,5,6] orbs_cg_7_4_1_2_l4 ok_cg_7_4_1_2_l4 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,4,5,6]).symm ▸ hell))
    ·
        by_cases hC1 : lo = 2 ∧ hi = 2
        · rcases hC1 with ⟨rfl, rfl⟩
          have hl0_cases : l0 = 2 ∨ l0 = 3 ∨ l0 = 4 := by omega
          rcases hl0_cases with rfl | rfl | rfl
          · rw [hE_eq]; exact entryOrbs_sound (by omega) (by omega) (by omega) (by omega) c0_b1_7_1 c0_b2_7_1 c0_adj_7_1 c0_ok1_7_1 c0_ok2_7_1 c0_okadj_7_1 [1,2,3,4] orbs_cg_7_4_2_2_l2 ok_cg_7_4_2_2_l2 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,2,3,4]).symm ▸ hell))
          · exact False.elim (entryDead_sound (by omega) (by omega) (by omega) [1,3,4,5] ok_cg_7_4_2_2_l3 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,3,4,5]).symm ▸ hell)))
          · exact False.elim (entryDead_sound (by omega) (by omega) (by omega) [1,4,5,6] ok_cg_7_4_2_2_l4 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,4,5,6]).symm ▸ hell)))
        ·
            split <;> first | (exfalso; omega) | exact fallback_eCSharp_ab hcc (by omega) G hbip hc1 hc2 hno
  · exact fallback_eCSharp_ab hcc (by omega) G hbip hc1 hc2 hno
  ·
    by_cases hC0 : lo = 1 ∧ hi = 2
    · rcases hC0 with ⟨rfl, rfl⟩
      have hl0_cases : l0 = 2 ∨ l0 = 3 ∨ l0 = 4 ∨ l0 = 5 := by omega
      rcases hl0_cases with rfl | rfl | rfl | rfl
      · rw [hE_eq]; exact entryOrbs_sound (by omega) (by omega) (by omega) (by omega) c0_b1_8_1 c0_b2_8_1 c0_adj_8_1 c0_ok1_8_1 c0_ok2_8_1 c0_okadj_8_1 [1,2,3,4] orbs_cg_8_4_1_2_l2 ok_cg_8_4_1_2_l2 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,2,3,4]).symm ▸ hell))
      · rw [hE_eq]; exact entryOrbs_sound (by omega) (by omega) (by omega) (by omega) c0_b1_8_1 c0_b2_8_1 c0_adj_8_1 c0_ok1_8_1 c0_ok2_8_1 c0_okadj_8_1 [1,3,4,5] orbs_cg_8_4_1_2_l3 ok_cg_8_4_1_2_l3 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,3,4,5]).symm ▸ hell))
      · rw [hE_eq]; exact entryOrbs_sound (by omega) (by omega) (by omega) (by omega) c0_b1_8_1 c0_b2_8_1 c0_adj_8_1 c0_ok1_8_1 c0_ok2_8_1 c0_okadj_8_1 [1,4,5,6] orbs_cg_8_4_1_2_l4 ok_cg_8_4_1_2_l4 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,4,5,6]).symm ▸ hell))
      · rw [hE_eq]; exact entryOrbs_sound (by omega) (by omega) (by omega) (by omega) c0_b1_8_1 c0_b2_8_1 c0_adj_8_1 c0_ok1_8_1 c0_ok2_8_1 c0_okadj_8_1 [1,5,6,7] orbs_cg_8_4_1_2_l5 ok_cg_8_4_1_2_l5 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,5,6,7]).symm ▸ hell))
    ·
        by_cases hC1 : lo = 2 ∧ hi = 2
        · rcases hC1 with ⟨rfl, rfl⟩
          have hl0_cases : l0 = 2 ∨ l0 = 3 ∨ l0 = 4 ∨ l0 = 5 := by omega
          rcases hl0_cases with rfl | rfl | rfl | rfl
          · rw [hE_eq]; exact entryOrbs_sound (by omega) (by omega) (by omega) (by omega) c0_b1_8_1 c0_b2_8_1 c0_adj_8_1 c0_ok1_8_1 c0_ok2_8_1 c0_okadj_8_1 [1,2,3,4] orbs_cg_8_4_2_2_l2 ok_cg_8_4_2_2_l2 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,2,3,4]).symm ▸ hell))
          · rw [hE_eq]; exact entryOrbs_sound (by omega) (by omega) (by omega) (by omega) c0_b1_8_1 c0_b2_8_1 c0_adj_8_1 c0_ok1_8_1 c0_ok2_8_1 c0_okadj_8_1 [1,3,4,5] orbs_cg_8_4_2_2_l3 ok_cg_8_4_2_2_l3 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,3,4,5]).symm ▸ hell))
          · rw [hE_eq]; exact entryOrbs_sound (by omega) (by omega) (by omega) (by omega) c0_b1_8_1 c0_b2_8_1 c0_adj_8_1 c0_ok1_8_1 c0_ok2_8_1 c0_okadj_8_1 [1,4,5,6] orbs_cg_8_4_2_2_l4 ok_cg_8_4_2_2_l4 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,4,5,6]).symm ▸ hell))
          · rw [hE_eq]; exact entryOrbs_sound (by omega) (by omega) (by omega) (by omega) c0_b1_8_1 c0_b2_8_1 c0_adj_8_1 c0_ok1_8_1 c0_ok2_8_1 c0_okadj_8_1 [1,5,6,7] orbs_cg_8_4_2_2_l5 ok_cg_8_4_2_2_l5 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,5,6,7]).symm ▸ hell))
        ·
            by_cases hC2 : lo = 1 ∧ hi = 3
            · rcases hC2 with ⟨rfl, rfl⟩
              have hl0_cases : l0 = 2 ∨ l0 = 3 ∨ l0 = 4 ∨ l0 = 5 := by omega
              rcases hl0_cases with rfl | rfl | rfl | rfl
              · exact False.elim (entryDead_sound (by omega) (by omega) (by omega) [1,2,3,4] ok_cg_8_4_1_3_l2 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,2,3,4]).symm ▸ hell)))
              · exact False.elim (entryDead_sound (by omega) (by omega) (by omega) [1,3,4,5] ok_cg_8_4_1_3_l3 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,3,4,5]).symm ▸ hell)))
              · rw [hE_eq]; exact entryOrbs_sound (by omega) (by omega) (by omega) (by omega) c0_b1_8_1 c0_b2_8_1 c0_adj_8_1 c0_ok1_8_1 c0_ok2_8_1 c0_okadj_8_1 [1,4,5,6] orbs_cg_8_4_1_3_l4 ok_cg_8_4_1_3_l4 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,4,5,6]).symm ▸ hell))
              · exact False.elim (entryDead_sound (by omega) (by omega) (by omega) [1,5,6,7] ok_cg_8_4_1_3_l5 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,5,6,7]).symm ▸ hell)))
            ·
                split <;> first | (exfalso; omega) | exact fallback_eCSharp_ab hcc (by omega) G hbip hc1 hc2 hno
  · exact fallback_eCSharp_ab hcc (by omega) G hbip hc1 hc2 hno
  ·
    by_cases hC0 : lo = 1 ∧ hi = 4
    · rcases hC0 with ⟨rfl, rfl⟩
      have hl0_cases : l0 = 2 ∨ l0 = 3 ∨ l0 = 4 ∨ l0 = 5 ∨ l0 = 6 := by omega
      rcases hl0_cases with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (entryDead_sound (by omega) (by omega) (by omega) [1,2,3,4] ok_cg_9_4_1_4_l2 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,2,3,4]).symm ▸ hell)))
      · exact False.elim (entryDead_sound (by omega) (by omega) (by omega) [1,3,4,5] ok_cg_9_4_1_4_l3 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,3,4,5]).symm ▸ hell)))
      · exact False.elim (entryDead_sound (by omega) (by omega) (by omega) [1,4,5,6] ok_cg_9_4_1_4_l4 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,4,5,6]).symm ▸ hell)))
      · rw [hE_eq]; exact entryOrbs_sound (by omega) (by omega) (by omega) (by omega) c0_b1_9_1 c0_b2_9_1 c0_adj_9_1 c0_ok1_9_1 c0_ok2_9_1 c0_okadj_9_1 [1,5,6,7] orbs_cg_9_4_1_4_l5 ok_cg_9_4_1_4_l5 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,5,6,7]).symm ▸ hell))
      · exact False.elim (entryDead_sound (by omega) (by omega) (by omega) [1,6,7,8] ok_cg_9_4_1_4_l6 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,6,7,8]).symm ▸ hell)))
    ·
        by_cases hC1 : lo = 2 ∧ hi = 4
        · rcases hC1 with ⟨rfl, rfl⟩
          have hl0_cases : l0 = 2 ∨ l0 = 3 ∨ l0 = 4 ∨ l0 = 5 ∨ l0 = 6 := by omega
          rcases hl0_cases with rfl | rfl | rfl | rfl | rfl
          · exact False.elim (entryDead_sound (by omega) (by omega) (by omega) [1,2,3,4] ok_cg_9_4_2_4_l2 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,2,3,4]).symm ▸ hell)))
          · exact False.elim (entryDead_sound (by omega) (by omega) (by omega) [1,3,4,5] ok_cg_9_4_2_4_l3 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,3,4,5]).symm ▸ hell)))
          · exact False.elim (entryDead_sound (by omega) (by omega) (by omega) [1,4,5,6] ok_cg_9_4_2_4_l4 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,4,5,6]).symm ▸ hell)))
          · rw [hE_eq]; exact entryOrbs_sound (by omega) (by omega) (by omega) (by omega) c0_b1_9_1 c0_b2_9_1 c0_adj_9_1 c0_ok1_9_1 c0_ok2_9_1 c0_okadj_9_1 [1,5,6,7] orbs_cg_9_4_2_4_l5 ok_cg_9_4_2_4_l5 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,5,6,7]).symm ▸ hell))
          · exact False.elim (entryDead_sound (by omega) (by omega) (by omega) [1,6,7,8] ok_cg_9_4_2_4_l6 G' emb hemb hc1' hc2' hno' u' v' hu_out hv_out S' T' hSc hTc hS' hT' (by intro ell hell; exact hP' ell ((by decide : E_ell = [1,6,7,8]).symm ▸ hell)))
        ·
            split <;> first | (exfalso; omega) | exact fallback_eCSharp_ab hcc (by omega) G hbip hc1 hc2 hno

end Erdos556EvenH4R1H3R1H3R1H2

theorem OMA.solution :
    OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro hcc
  exact ⟨Erdos556EvenH4R1H3R1H3R1H2.engine_singleVertexCK hcc,
   Erdos556EvenH4R1H3R1H3R1H2.engine_edgeCK hcc,
   Erdos556EvenH4R1H3R1H3R1H2.engine_crossGhlmCK hcc⟩
