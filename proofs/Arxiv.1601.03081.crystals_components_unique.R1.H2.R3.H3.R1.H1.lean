import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3_H3_R1
import Mathlib

/-! Kernel certificates for distinct recurrence products through one billion. -/

-- Credit: @bigdegenenergy

namespace OMA.P_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3_H3_R1_H1


private def row (r i : ℕ) : ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ × ℕ) (r+4, r^2+5*r+5)
    (fun _ p => (p.1+p.2, p.2+r*(p.1+p.2)+2)) i

private def value (r i : ℕ) : ℕ :=
  (2*(row r i).1-1)*(2*((row r i).1+(row r i).2)-1)

private def product (p : ℕ × ℕ) : ℕ := value p.1 p.2

private theorem param_mono (i : ℕ) : Monotone (fun r => value r i) :=
  (OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3.value_param_lt i).monotone

private theorem index_mono (r : ℕ) : Monotone (value r) :=
  (OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3.value_index_lt r).monotone

private def inBound (r i : ℕ) : Bool := decide (value r i ≤ 1000000000)

private def candidates : List (ℕ × ℕ) :=
  (List.range 640).flatMap fun r =>
    ((List.range 128).takeWhile (inBound r)).map fun i => (r,i)

private def bucket (k : ℕ) : List (ℕ × ℕ) :=
  candidates.filter fun p => product p % 37 == k

private theorem mem_prefix {r i : ℕ} (hi : value r i ≤ 1000000000)
    {l : List ℕ} (hs : l.Pairwise (· ≤ ·)) (hm : i ∈ l) :
    i ∈ l.takeWhile (inBound r) := by
  induction l with
  | nil => simp at hm
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp hs
    have hai : a ≤ i := by
      rcases List.mem_cons.mp hm with rfl | hm
      · exact le_rfl
      · exact ha i hm
    have hb : inBound r a = true := decide_eq_true ((index_mono r hai).trans hi)
    rw [List.takeWhile_cons_of_pos hb]
    rcases List.mem_cons.mp hm with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hl hm)

private theorem param_cutoff : 1000000000 < value 640 0 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem index_cutoff : 1000000000 < value 0 128 := by decide +kernel

private theorem mem_candidates {r i : ℕ} (h : value r i ≤ 1000000000) :
    (r,i) ∈ candidates := by
  have hr : r < 640 := by
    by_contra! hge
    have hm : value 640 0 ≤ value r i :=
      (param_mono 0 hge).trans (index_mono r (Nat.zero_le i))
    exact (not_lt_of_ge (hm.trans h)) param_cutoff
  have hi : i < 128 := by
    by_contra! hge
    have hm : value 0 128 ≤ value r i :=
      (param_mono 128 (Nat.zero_le r)).trans (index_mono r hge)
    exact (not_lt_of_ge (hm.trans h)) index_cutoff
  apply List.mem_flatMap.mpr
  refine ⟨r, List.mem_range.mpr hr, List.mem_map.mpr ⟨i, ?_, rfl⟩⟩
  exact mem_prefix h (List.pairwise_lt_range.imp (fun hl => Nat.le_of_lt hl))
    (List.mem_range.mpr hi)

set_option maxRecDepth 8192 in
private theorem check_0 : ((bucket 0).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_1 : ((bucket 1).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_2 : ((bucket 2).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_3 : ((bucket 3).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_4 : ((bucket 4).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_5 : ((bucket 5).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_6 : ((bucket 6).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_7 : ((bucket 7).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_8 : ((bucket 8).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_9 : ((bucket 9).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_10 : ((bucket 10).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_11 : ((bucket 11).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_12 : ((bucket 12).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_13 : ((bucket 13).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_14 : ((bucket 14).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_15 : ((bucket 15).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_16 : ((bucket 16).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_17 : ((bucket 17).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_18 : ((bucket 18).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_19 : ((bucket 19).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_20 : ((bucket 20).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_21 : ((bucket 21).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_22 : ((bucket 22).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_23 : ((bucket 23).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_24 : ((bucket 24).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_25 : ((bucket 25).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_26 : ((bucket 26).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_27 : ((bucket 27).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_28 : ((bucket 28).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_29 : ((bucket 29).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_30 : ((bucket 30).map product).Nodup := by decide +kernel

set_option maxRecDepth 8192 in
private theorem check_31 : ((bucket 31).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_32 : ((bucket 32).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_33 : ((bucket 33).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_34 : ((bucket 34).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_35 : ((bucket 35).map product).Nodup := by decide +kernel
set_option maxRecDepth 8192 in
private theorem check_36 : ((bucket 36).map product).Nodup := by decide +kernel

set_option maxRecDepth 8192 in
private theorem check_bucket {k : ℕ} (hk : k < 37) : ((bucket k).map product).Nodup := by
  interval_cases k
  · exact check_0
  · exact check_1
  · exact check_2
  · exact check_3
  · exact check_4
  · exact check_5
  · exact check_6
  · exact check_7
  · exact check_8
  · exact check_9
  · exact check_10
  · exact check_11
  · exact check_12
  · exact check_13
  · exact check_14
  · exact check_15
  · exact check_16
  · exact check_17
  · exact check_18
  · exact check_19
  · exact check_20
  · exact check_21
  · exact check_22
  · exact check_23
  · exact check_24
  · exact check_25
  · exact check_26
  · exact check_27
  · exact check_28
  · exact check_29
  · exact check_30
  · exact check_31
  · exact check_32
  · exact check_33
  · exact check_34
  · exact check_35
  · exact check_36

theorem bounded_separation {r s i j : ℕ}
    (hrs : r < s) (hb : value r i ≤ 1000000000) (he : value r i = value s j) : False := by
  let k := value r i % 37
  have hcheck := check_bucket (k := k) (Nat.mod_lt _ (by decide))
  have h₁ : (r,i) ∈ bucket k := by
    apply List.mem_filter.mpr
    exact ⟨mem_candidates hb, beq_self_eq_true _⟩
  have h₂ : (s,j) ∈ bucket k := by
    apply List.mem_filter.mpr
    exact ⟨mem_candidates (he ▸ hb), by simp [product,k,he]⟩
  have hpair := List.inj_on_of_nodup_map hcheck h₁ h₂ he
  exact hrs.ne (congrArg Prod.fst hpair)

end OMA.P_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3_H3_R1_H1

theorem OMA.solution : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3_H3_R1.H1 := by
  intro r s i j hrs hb he
  exact OMA.P_Arxiv_1601_03081_crystals_components_unique_R1_H2_R3_H3_R1_H1.bounded_separation
    hrs hb he
