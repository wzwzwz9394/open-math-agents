import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set Topology
open scoped BigOperators Classical

namespace OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1_H1

private abbrev IsInteriorVertex {m : ℕ} (S : Finset (Finset (Fin m))) (v : Fin m) : Prop :=
  ∃ (d : ℕ) (_ : 3 ≤ d) (cyc : Fin d → Fin m),
    Function.Injective cyc ∧ (∀ k, cyc k ≠ v) ∧
    (∀ t : Finset (Fin m), (t ∈ S ∧ v ∈ t) ↔
      ∃ k : Fin d, t = {v, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩})

private abbrev oneSkeleton {m : ℕ} (S : Finset (Finset (Fin m))) : SimpleGraph (Fin m) where
  Adj u v := u ≠ v ∧ ∃ t ∈ S, u ∈ t ∧ v ∈ t
  symm := ⟨fun _ _ ⟨hne, t, ht, hu, hv⟩ => ⟨hne.symm, t, ht, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private abbrev IsSphereTriangulation (m : ℕ) (S : Finset (Finset (Fin m))) : Prop :=
  (∀ t ∈ S, t.card = 3) ∧
  (∀ v : Fin m, IsInteriorVertex S v) ∧
  (oneSkeleton S).Connected ∧
  S.card + 4 = 2 * m
private abbrev vA (M : ℕ) : Fin (M + 3) := ⟨M, by omega⟩
private abbrev vB (M : ℕ) : Fin (M + 3) := ⟨M + 1, by omega⟩
private abbrev vC (M : ℕ) : Fin (M + 3) := ⟨M + 2, by omega⟩
private abbrev outerTri (M : ℕ) : Finset (Fin (M + 3)) := {vA M, vB M, vC M}

private abbrev topBdry {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    Fin (m + 2 * k' + extra + k') :=
  if h0 : i.val = 0 then ⟨u.val, by omega⟩
  else if hk : i.val = k' + 1 then ⟨v.val, by omega⟩
  else ⟨m + (i.val - 1), by omega⟩

private abbrev botBdry {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    Fin (m + 2 * k' + extra + k') :=
  if h0 : i.val = 0 then ⟨u.val, by omega⟩
  else if hk : i.val = k' + 1 then ⟨v.val, by omega⟩
  else ⟨m + k' + (i.val - 1), by omega⟩

private abbrev polyVert {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    Fin (m + 2 * k' + extra + k') :=
  if h0 : i.val = 0 then ⟨u.val, by omega⟩
  else if hk : i.val = k' + 1 then ⟨v.val, by omega⟩
  else ⟨m + 2 * k' + extra + (i.val - 1), by omega⟩

private abbrev incM (m k' extra : ℕ) : Fin ((m + 2 * k' + extra + k')) ↪ Fin ((m + 2 * k' + extra + k') + 3) :=
  Fin.castLEEmb (Nat.le_add_right _ 3)

private abbrev cu₀ {m k' extra : ℕ} (u : Fin m) : Fin ((m + 2 * k' + extra + k') + 3) := ⟨u.val, by omega⟩
private abbrev cv₀ {m k' extra : ℕ} (v : Fin m) : Fin ((m + 2 * k' + extra + k') + 3) := ⟨v.val, by omega⟩
private abbrev cL₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) : Fin ((m + 2 * k' + extra + k') + 3) :=
  incM m k' extra (topBdry (extra := extra) u v i)
private abbrev cR₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) : Fin ((m + 2 * k' + extra + k') + 3) :=
  incM m k' extra (botBdry (extra := extra) u v i)
private abbrev cQ₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) : Fin ((m + 2 * k' + extra + k') + 3) :=
  incM m k' extra (polyVert (extra := extra) u v i)

private abbrev cTopA₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin k') : Finset (Fin ((m + 2 * k' + extra + k') + 3)) :=
  {cQ₀ (extra := extra) u v ⟨i.val, by omega⟩, cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩,
   cL₀ (extra := extra) u v ⟨i.val + 1, by omega⟩}
private abbrev cTopB₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin k') : Finset (Fin ((m + 2 * k' + extra + k') + 3)) :=
  {cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩, cL₀ (extra := extra) u v ⟨i.val + 2, by omega⟩,
   cL₀ (extra := extra) u v ⟨i.val + 1, by omega⟩}
private abbrev cBotC₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin k') : Finset (Fin ((m + 2 * k' + extra + k') + 3)) :=
  {cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩, cQ₀ (extra := extra) u v ⟨i.val, by omega⟩,
   cR₀ (extra := extra) u v ⟨i.val + 1, by omega⟩}
private abbrev cBotD₀ {m k' extra : ℕ} (u v : Fin m) (i : Fin k') : Finset (Fin ((m + 2 * k' + extra + k') + 3)) :=
  {cQ₀ (extra := extra) u v ⟨i.val + 1, by omega⟩, cR₀ (extra := extra) u v ⟨i.val + 1, by omega⟩,
   cR₀ (extra := extra) u v ⟨i.val + 2, by omega⟩}

private def cTinTop {m k' extra : ℕ} (u v : Fin m) : Finset (Finset (Fin ((m + 2 * k' + extra + k') + 3))) :=
  (Finset.univ.image (cTopA₀ (extra := extra) u v)) ∪ (Finset.univ.image (cTopB₀ (extra := extra) u v))
private def cTinBot {m k' extra : ℕ} (u v : Fin m) : Finset (Finset (Fin ((m + 2 * k' + extra + k') + 3))) :=
  (Finset.univ.image (cBotC₀ (extra := extra) u v)) ∪ (Finset.univ.image (cBotD₀ (extra := extra) u v))
private def cTin {m k' extra : ℕ} (u v : Fin m) : Finset (Finset (Fin ((m + 2 * k' + extra + k') + 3))) :=
  cTinTop (extra := extra) u v ∪ cTinBot (extra := extra) u v

private lemma cQ₀_val {m k' extra : ℕ} (u v : Fin m) (i : Fin (k' + 2)) :
    (cQ₀ (extra := extra) u v i).val =
      if i.val = 0 then u.val else if i.val = k' + 1 then v.val else (m + 2 * k' + extra) + (i.val - 1) := by
  simp only [cQ₀, incM, polyVert, Fin.castLEEmb_apply, Fin.val_castLE]
  split_ifs <;> rfl

private abbrev OldN (m k extra : ℕ) := (m + 2 * k + extra + k) + 3
private abbrev NewN (m k extra : ℕ) := (m + 2 * k + extra + 5)

private abbrev retainedOld {m k extra : ℕ} (w : Fin (OldN m k extra)) : Prop :=
  w.val < (m + 2 * k + extra) ∨ (m + 2 * k + extra + k) ≤ w.val

private abbrev retainedNew {m k extra : ℕ} (z : Fin (NewN m k extra)) : Prop :=
  z.val < (m + 2 * k + extra) + 3

private abbrev nextIdx {d : ℕ} (i : Fin d) : Fin d :=
  ⟨(i.val + 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private theorem next_rotate {d : ℕ} (hd : 3 ≤ d) (i : Fin d) :
    nextIdx i = finRotate d i := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  apply Fin.ext
  rw [finRotate_succ_apply, Fin.add_def]
  change (i.val + 1) % (n + 1) = (i.val + (1 : Fin (n + 1)).val) % (n + 1)
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n + 1)]

private theorem next_all {d : ℕ} (a : Fin d) (P : Fin d → Prop)
    (ha : P a) (hs : ∀ i, P i → P (nextIdx i)) (i : Fin d) : P i := by
  have hd := Nat.zero_lt_of_lt a.isLt
  let atStep (n : ℕ) : Fin d := ⟨(a.val + n) % d, Nat.mod_lt _ hd⟩
  have hStep (n : ℕ) : P (atStep n) := by
    induction n with
    | zero =>
      have he : atStep 0 = a := Fin.ext (by simp [atStep, Nat.mod_eq_of_lt a.isLt])
      exact he.symm ▸ ha
    | succ n ih =>
      have he : nextIdx (atStep n) = atStep (n + 1) := by
        apply Fin.ext
        change (((a.val + n) % d) + 1) % d = (a.val + (n + 1)) % d
        rw [Nat.mod_add_mod, Nat.add_assoc]
      exact he ▸ hs _ ih
  have he : atStep (i.val + d - a.val) = i := by
    apply Fin.ext
    change (a.val + (i.val + d - a.val)) % d = i.val
    have heq : a.val + (i.val + d - a.val) = i.val + d := by
      have := a.isLt
      omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  exact he ▸ hStep _

private theorem cycleSaturates {m : ℕ} {S F : Finset (Finset (Fin m))}
    {w : Fin m} (hw : IsInteriorVertex S w) (hFS : F ⊆ S) {W : Set (Fin m)}
    (hnW : w ∉ W) (hW : W.Nonempty)
    (hpair : ∀ y ∈ W, ∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ a ≠ y ∧ b ≠ y ∧
      ({w, y, a} : Finset _) ∈ F ∧ ({w, y, b} : Finset _) ∈ F) :
    ∀ f ∈ S, w ∈ f → f ∈ F := by
  obtain ⟨d, hd, c, hc, hcw, hf⟩ := hw
  let f (i : Fin d) : Finset (Fin m) := {w, c i, c (nextIdx i)}
  have through (i : Fin d) (t : Finset (Fin m)) (ht : t ∈ S) (hw' : w ∈ t)
      (hi : c i ∈ t) : t = f i ∨ t = f ((finRotate d).symm i) := by
    obtain ⟨j, rfl⟩ := (hf t).mp ⟨ht, hw'⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h | h | h
    · exact (hcw i h).elim
    · have he := hc h
      subst j
      exact Or.inl rfl
    · have he : i = nextIdx j := hc h
      rw [next_rotate hd] at he
      have he' := congrArg (finRotate d).symm he
      simp only [Equiv.symm_apply_apply] at he'
      subst j
      exact Or.inr rfl
  have step (i : Fin d) (hi : c i ∈ W) : f i ∈ F ∧ c (nextIdx i) ∈ W := by
    obtain ⟨a, ha, b, hb, hab, hay, hby, hfa, hfb⟩ := hpair _ hi
    let tA : Finset (Fin m) := {w, c i, a}
    let tB : Finset (Fin m) := {w, c i, b}
    have hne : tA ≠ tB := by
      intro he
      have hmem : a ∈ tB := he ▸ (by simp [tA])
      change a ∈ ({w, c i, b} : Finset _) at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.elim (fun he => hnW (he ▸ ha)) (fun he => he.elim hay hab)
    have hA := through i tA (hFS hfa) (by simp [tA]) (by simp [tA])
    have hB := through i tB (hFS hfb) (by simp [tB]) (by simp [tB])
    have hEq : f i = tA ∨ f i = tB := by
      rcases hA with hA | hA
      · exact Or.inl hA.symm
      rcases hB with hB | hB
      · exact Or.inr hB.symm
      exact (hne (hA.trans hB.symm)).elim
    have hset : (↑(f i) : Set (Fin m)) ⊆ insert w W := by
      intro z hz
      rcases hEq with hh | hh
      · rw [hh] at hz
        change z ∈ ({w, c i, a} : Finset _) at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr hi
        · exact Or.inr ha
      · rw [hh] at hz
        change z ∈ ({w, c i, b} : Finset _) at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr hi
        · exact Or.inr hb
    have hmem : c (nextIdx i) ∈ insert w W := hset (by simp [f])
    exact ⟨hEq.elim (fun h => h.symm ▸ hfa) (fun h => h.symm ▸ hfb),
      (Set.mem_insert_iff.mp hmem).resolve_left (hcw _)⟩
  obtain ⟨y, hy⟩ := hW
  obtain ⟨a, ha, b, hb, hab, hay, hby, hfa, hfb⟩ := hpair _ hy
  obtain ⟨i, hi⟩ := (hf {w, y, a}).mp ⟨hFS hfa, by simp⟩
  have hy' : y ∈ ({w, c i, c (nextIdx i)} : Finset _) := by
    change {w, y, a} = f i at hi
    change y ∈ f i
    rw [← hi]
    simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy' 
  have seed : ∃ j, c j ∈ W := by
    rcases hy' with rfl | h | h
    · exact (hnW hy).elim
    · exact ⟨i, h ▸ hy⟩
    · exact ⟨nextIdx i, h ▸ hy⟩
  obtain ⟨j, hj⟩ := seed
  intro t ht hwt
  obtain ⟨i, rfl⟩ := (hf t).mp ⟨ht, hwt⟩
  exact (step i (next_all j (fun i => c i ∈ W) hj (fun i hi => (step i hi).2) i)).1

set_option maxHeartbeats 1200000 in
private theorem strip_link {m k extra : ℕ} {u v : Fin m} (huv : u ≠ v)
    {S : Finset (Finset (Fin (OldN m k extra)))}
    (hS : ∀ w, IsInteriorVertex S w)
    (hsub : cTin (k' := k) (extra := extra) u v ⊆ S)
    (j : Fin k) (f : Finset (Fin (OldN m k extra)))
    (hf : f ∈ S)
    (hQ : cQ₀ (k' := k) (extra := extra) u v ⟨j.val + 1, by omega⟩ ∈ f) :
    f ∈ cTin (k' := k) (extra := extra) u v := by
  let p := cQ₀ (k' := k) (extra := extra) u v ⟨j.val, by omega⟩
  let q := cQ₀ (k' := k) (extra := extra) u v ⟨j.val + 1, by omega⟩
  let a := cL₀ (k' := k) (extra := extra) u v ⟨j.val + 1, by omega⟩
  let b := cL₀ (k' := k) (extra := extra) u v ⟨j.val + 2, by omega⟩
  let c := cR₀ (k' := k) (extra := extra) u v ⟨j.val + 1, by omega⟩
  let d := cR₀ (k' := k) (extra := extra) u v ⟨j.val + 2, by omega⟩
  let F := cTin (k' := k) (extra := extra) u v
  have hj := j.isLt
  have hu := u.isLt
  have hv := v.isLt
  have huv' : u.val ≠ v.val := fun he => huv (Fin.ext he)
  have hq : q.val = m + 2 * k + extra + j.val := by
    change (cQ₀ (k' := k) (extra := extra) u v ⟨j.val + 1, _⟩).val = _
    rw [cQ₀_val]
    simp only [Fin.val_mk, if_neg (show j.val + 1 ≠ 0 by omega),
      if_neg (show j.val + 1 ≠ k + 1 by omega), Nat.add_sub_cancel]
  have ha : a.val = m + j.val := by
    change (topBdry (extra := extra) u v ⟨j.val + 1, _⟩).val = _
    simp only [topBdry, Fin.val_mk, dif_neg (show j.val + 1 ≠ 0 by omega),
      dif_neg (show j.val + 1 ≠ k + 1 by omega)] <;> omega
  have hc : c.val = m + k + j.val := by
    change (botBdry (extra := extra) u v ⟨j.val + 1, _⟩).val = _
    simp only [botBdry, Fin.val_mk, dif_neg (show j.val + 1 ≠ 0 by omega),
      dif_neg (show j.val + 1 ≠ k + 1 by omega)] <;> omega
  have hp : p.val = if j.val = 0 then u.val else m + 2 * k + extra + (j.val - 1) := by
    rw [show p.val = _ from cQ₀_val u v _]
    by_cases h : j.val = 0
    · simp [h]
    · simp [h, show j.val ≠ k + 1 by omega]
  have fpa : ({q, p, a} : Finset _) ∈ F := by
    have h : cTopA₀ (extra := extra) u v j ∈ F :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    change ({p, q, a} : Finset _) ∈ F at h
    simpa only [Finset.insert_comm p q] using h
  have fab : ({q, a, b} : Finset _) ∈ F := by
    have h : cTopB₀ (extra := extra) u v j ∈ F :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    change ({q, b, a} : Finset _) ∈ F at h
    simpa only [Finset.pair_comm b a] using h
  have fpc : ({q, p, c} : Finset _) ∈ F :=
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have fcd : ({q, c, d} : Finset _) ∈ F :=
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  by_cases hlast : j.val + 1 = k
  · have hb : b.val = v.val := by
      change (topBdry (extra := extra) u v ⟨j.val + 2, _⟩).val = _
      simp only [topBdry, Fin.val_mk, dif_neg (show j.val + 2 ≠ 0 by omega),
        dif_pos (show j.val + 2 = k + 1 by omega)]
    have hd : d.val = v.val := by
      change (botBdry (extra := extra) u v ⟨j.val + 2, _⟩).val = _
      simp only [botBdry, Fin.val_mk, dif_neg (show j.val + 2 ≠ 0 by omega),
        dif_pos (show j.val + 2 = k + 1 by omega)]
    have he : d = b := Fin.ext (hd.trans hb.symm)
    rw [he] at fcd
    let W : Set (Fin (OldN m k extra)) := {p, a, b, c}
    have distinct4 (x y : Fin (OldN m k extra)) (h : x.val ≠ y.val) : x ≠ y :=
      fun heq => h (congrArg Fin.val heq)
    have hn : q ∉ W := by
      simp only [W, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨distinct4 _ _ ?_, distinct4 _ _ ?_, distinct4 _ _ ?_, distinct4 _ _ ?_⟩
      all_goals by_cases h : j.val = 0 <;> simp only [hp, h, if_true, if_false, hq, ha, hb, hc] <;> omega
    refine cycleSaturates (hS q) hsub hn ⟨p, by simp [W]⟩ ?_ f hf hQ
    intro y hy
    simp only [W, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · refine ⟨a, by simp [W], c, by simp [W], ?_, ?_, ?_, ?_, ?_⟩
      · apply distinct4; by_cases h : j.val = 0 <;> simp only [hp, h, if_true, if_false, ha, hb, hc] <;> omega
      · apply distinct4; by_cases h : j.val = 0 <;> simp only [hp, h, if_true, if_false, ha, hb, hc] <;> omega
      · apply distinct4; by_cases h : j.val = 0 <;> simp only [hp, h, if_true, if_false, ha, hb, hc] <;> omega
      · first | assumption | rw [Finset.pair_comm]; exact fpa
      · first | assumption | rw [Finset.pair_comm]; exact fpc
    · refine ⟨p, by simp [W], b, by simp [W], ?_, ?_, ?_, ?_, ?_⟩
      · apply distinct4; by_cases h : j.val = 0 <;> simp only [hp, h, if_true, if_false, ha, hb, hc] <;> omega
      · apply distinct4; by_cases h : j.val = 0 <;> simp only [hp, h, if_true, if_false, ha, hb, hc] <;> omega
      · apply distinct4; by_cases h : j.val = 0 <;> simp only [hp, h, if_true, if_false, ha, hb, hc] <;> omega
      · first | assumption | rw [Finset.pair_comm]; exact fpa
      · first | assumption | rw [Finset.pair_comm]; exact fab
    · refine ⟨a, by simp [W], c, by simp [W], ?_, ?_, ?_, ?_, ?_⟩
      · apply distinct4; by_cases h : j.val = 0 <;> simp only [hp, h, if_true, if_false, ha, hb, hc] <;> omega
      · apply distinct4; by_cases h : j.val = 0 <;> simp only [hp, h, if_true, if_false, ha, hb, hc] <;> omega
      · apply distinct4; by_cases h : j.val = 0 <;> simp only [hp, h, if_true, if_false, ha, hb, hc] <;> omega
      · first | assumption | rw [Finset.pair_comm]; exact fab
      · first | assumption | rw [Finset.pair_comm]; exact fcd
    · refine ⟨b, by simp [W], p, by simp [W], ?_, ?_, ?_, ?_, ?_⟩
      · apply distinct4; by_cases h : j.val = 0 <;> simp only [hp, h, if_true, if_false, ha, hb, hc] <;> omega
      · apply distinct4; by_cases h : j.val = 0 <;> simp only [hp, h, if_true, if_false, ha, hb, hc] <;> omega
      · apply distinct4; by_cases h : j.val = 0 <;> simp only [hp, h, if_true, if_false, ha, hb, hc] <;> omega
      · first | assumption | rw [Finset.pair_comm]; exact fcd
      · first | assumption | rw [Finset.pair_comm]; exact fpc
  · let e := cQ₀ (k' := k) (extra := extra) u v ⟨j.val + 2, by omega⟩
    have hb : b.val = m + j.val + 1 := by
      change (topBdry (extra := extra) u v ⟨j.val + 2, _⟩).val = _
      simp only [topBdry, Fin.val_mk, dif_neg (show j.val + 2 ≠ 0 by omega),
        dif_neg (show j.val + 2 ≠ k + 1 by omega)]
      omega
    have hd : d.val = m + k + j.val + 1 := by
      change (botBdry (extra := extra) u v ⟨j.val + 2, _⟩).val = _
      simp only [botBdry, Fin.val_mk, dif_neg (show j.val + 2 ≠ 0 by omega),
        dif_neg (show j.val + 2 ≠ k + 1 by omega)]
      omega
    have he : e.val = m + 2 * k + extra + j.val + 1 := by
      change (cQ₀ (k' := k) (extra := extra) u v ⟨j.val + 2, _⟩).val = _
      rw [cQ₀_val]
      simp only [Fin.val_mk, if_neg (show j.val + 2 ≠ 0 by omega),
        if_neg (show j.val + 2 ≠ k + 1 by omega)]
      omega
    have feb : ({q, e, b} : Finset _) ∈ F := by
      let i : Fin k := ⟨j.val + 1, by omega⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem (cTopA₀ (extra := extra) u v) (Finset.mem_univ i)))
    have fed : ({q, e, d} : Finset _) ∈ F := by
      let i : Fin k := ⟨j.val + 1, by omega⟩
      have h : cBotC₀ (extra := extra) u v i ∈ F :=
        Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      change ({e, q, d} : Finset _) ∈ F at h
      simpa only [Finset.insert_comm e q] using h
    let W : Set (Fin (OldN m k extra)) := {p, a, b, e, d, c}
    have distinct6 (x y : Fin (OldN m k extra)) (h : x.val ≠ y.val) : x ≠ y :=
      fun heq => h (congrArg Fin.val heq)
    have hn : q ∉ W := by
      simp only [W, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨distinct6 _ _ ?_, distinct6 _ _ ?_, distinct6 _ _ ?_, distinct6 _ _ ?_,
        distinct6 _ _ ?_, distinct6 _ _ ?_⟩
      all_goals by_cases h : j.val = 0 <;>
        simp only [hp, h, if_true, if_false, hq, ha, hb, hc, hd, he] <;> omega
    refine cycleSaturates (hS q) hsub hn ⟨p, by simp [W]⟩ ?_ f hf hQ
    intro y hy
    simp only [W, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨a, by simp [W], c, by simp [W], ?_, ?_, ?_, ?_, ?_⟩
      · apply distinct6; by_cases h : j.val = 0 <;> simp only [hp, h, if_true, if_false, ha, hb, hc, hd, he] <;> omega
      · apply distinct6; by_cases h : j.val = 0 <;> simp only [hp, h, if_true, if_false, ha, hb, hc, hd, he] <;> omega
      · apply distinct6; by_cases h : j.val = 0 <;> simp only [hp, h, if_true, if_false, ha, hb, hc, hd, he] <;> omega
      · first | assumption | rw [Finset.pair_comm]; exact fpa
      · first | assumption | rw [Finset.pair_comm]; exact fpc
    · refine ⟨p, by simp [W], b, by simp [W], ?_, ?_, ?_, ?_, ?_⟩
      · apply distinct6; by_cases h : j.val = 0 <;> simp only [hp, h, if_true, if_false, ha, hb, hc, hd, he] <;> omega
      · apply distinct6; by_cases h : j.val = 0 <;> simp only [hp, h, if_true, if_false, ha, hb, hc, hd, he] <;> omega
      · apply distinct6; by_cases h : j.val = 0 <;> simp only [hp, h, if_true, if_false, ha, hb, hc, hd, he] <;> omega
      · first | assumption | rw [Finset.pair_comm]; exact fpa
      · first | assumption | rw [Finset.pair_comm]; exact fab
    · refine ⟨a, by simp [W], e, by simp [W], ?_, ?_, ?_, ?_, ?_⟩
      · apply distinct6; by_cases h : j.val = 0 <;> simp only [hp, h, if_true, if_false, ha, hb, hc, hd, he] <;> omega
      · apply distinct6; by_cases h : j.val = 0 <;> simp only [hp, h, if_true, if_false, ha, hb, hc, hd, he] <;> omega
      · apply distinct6; by_cases h : j.val = 0 <;> simp only [hp, h, if_true, if_false, ha, hb, hc, hd, he] <;> omega
      · first | assumption | rw [Finset.pair_comm]; exact fab
      · first | assumption | rw [Finset.pair_comm]; exact feb
    · refine ⟨b, by simp [W], d, by simp [W], ?_, ?_, ?_, ?_, ?_⟩
      · apply distinct6; by_cases h : j.val = 0 <;> simp only [hp, h, if_true, if_false, ha, hb, hc, hd, he] <;> omega
      · apply distinct6; by_cases h : j.val = 0 <;> simp only [hp, h, if_true, if_false, ha, hb, hc, hd, he] <;> omega
      · apply distinct6; by_cases h : j.val = 0 <;> simp only [hp, h, if_true, if_false, ha, hb, hc, hd, he] <;> omega
      · first | assumption | rw [Finset.pair_comm]; exact feb
      · first | assumption | rw [Finset.pair_comm]; exact fed
    · refine ⟨e, by simp [W], c, by simp [W], ?_, ?_, ?_, ?_, ?_⟩
      · apply distinct6; by_cases h : j.val = 0 <;> simp only [hp, h, if_true, if_false, ha, hb, hc, hd, he] <;> omega
      · apply distinct6; by_cases h : j.val = 0 <;> simp only [hp, h, if_true, if_false, ha, hb, hc, hd, he] <;> omega
      · apply distinct6; by_cases h : j.val = 0 <;> simp only [hp, h, if_true, if_false, ha, hb, hc, hd, he] <;> omega
      · first | assumption | rw [Finset.pair_comm]; exact fed
      · first | assumption | rw [Finset.pair_comm]; exact fcd
    · refine ⟨d, by simp [W], p, by simp [W], ?_, ?_, ?_, ?_, ?_⟩
      · apply distinct6; by_cases h : j.val = 0 <;> simp only [hp, h, if_true, if_false, ha, hb, hc, hd, he] <;> omega
      · apply distinct6; by_cases h : j.val = 0 <;> simp only [hp, h, if_true, if_false, ha, hb, hc, hd, he] <;> omega
      · apply distinct6; by_cases h : j.val = 0 <;> simp only [hp, h, if_true, if_false, ha, hb, hc, hd, he] <;> omega
      · first | assumption | rw [Finset.pair_comm]; exact fcd
      · first | assumption | rw [Finset.pair_comm]; exact fpc


theorem link_step : OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1.H1 := by
  intro m k extra hk u v huv T hTin hsphere f hf w hw
  by_contra hn
  push Not at hn
  let j : Fin k := ⟨w.val - (m + 2 * k + extra), by omega⟩
  have hQ : cQ₀ (k' := k) (extra := extra) u v ⟨j.val + 1, by omega⟩ = w := by
    apply Fin.ext
    rw [cQ₀_val]
    simp only [show j.val + 1 ≠ 0 by omega, show j.val + 1 ≠ k + 1 by have := j.isLt; omega,
      if_false, Nat.add_sub_cancel]
    dsimp [j]
    omega
  exact (Finset.mem_sdiff.mp hf).2 (strip_link huv hsphere.2.1
    (fun t ht => Finset.mem_insert_of_mem (hTin ht)) j f
    (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hf).1) (hQ.symm ▸ hw))

end OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1_H1

theorem OMA.solution : OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1.H1 :=
  OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H4_R1_H1.link_step
