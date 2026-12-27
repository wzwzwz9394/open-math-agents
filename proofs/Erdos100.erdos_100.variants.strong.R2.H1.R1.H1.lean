import OMAReductions.R_Erdos100_erdos_100_variants_strong_R2_H1_R1

open scoped EuclideanGeometry

private theorem closePair (n : ℕ) (hn : 10000 ≤ n) (B : Finset ℝ²)
    (hb : n < 4 * B.card) (hd : Metric.diam (B : Set ℝ²) ≤ (n : ℝ)) :
    ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ dist x y < ((8 * Nat.sqrt n : ℕ) : ℝ) := by
  let k := Nat.sqrt n
  let m := k / 2
  have hk : 100 ≤ k := Nat.le_sqrt.mpr hn
  have hm : k ≤ 2 * m + 1 := by unfold m; omega
  have width : 2 * n < m * (5 * k) := by
    have hu : n < (k + 1) * (k + 1) := Nat.lt_succ_sqrt n
    nlinarith [Nat.mul_le_mul_right k hm, Nat.mul_le_mul_right k hk]
  have hw : 2 * (n : ℝ) < (m : ℝ) * (5 * k) := by exact_mod_cast width
  have hp : 0 < (5 : ℝ) * k := by positivity
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  let z := fun (x : ℝ²) (i : Fin 2) => x i - a i + (n : ℝ)
  let c := fun (x : ℝ²) (i : Fin 2) => ⌊z x i / (5 * k)⌋₊
  have bounds (x : ℝ²) (hx : x ∈ B) (i : Fin 2) :
      0 ≤ z x i ∧ z x i ≤ 2 * n := by
    have h : dist x a ≤ (n : ℝ) :=
      (Metric.dist_le_diam_of_mem B.finite_toSet.isBounded hx ha).trans hd
    have h' := (PiLp.dist_apply_le x a i).trans h
    rw [Real.dist_eq, abs_le] at h'
    unfold z
    constructor <;> linarith
  have small (x : ℝ²) (hx : x ∈ B) (i : Fin 2) : c x i ∈ Finset.range m := by
    obtain ⟨l,u⟩ := bounds x hx i
    exact Finset.mem_range.mpr ((Nat.floor_lt (div_nonneg l hp.le)).mpr
      ((div_lt_iff₀ hp).mpr (u.trans_lt hw)))
  let T := Finset.range m ×ˢ Finset.range m
  have count : T.card < B.card := by
    simp only [T, Finset.card_product, Finset.card_range]
    have h : 2 * m ≤ k := by unfold m; omega
    have hs : k * k ≤ n := Nat.sqrt_le n
    nlinarith [Nat.mul_self_le_mul_self h]
  have maps : Set.MapsTo (fun x => (c x 0, c x 1)) (B : Set ℝ²) T :=
    fun x hx => Finset.mem_product.mpr ⟨small x hx 0, small x hx 1⟩
  obtain ⟨x,hx,y,hy,ne,eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to count maps
  refine ⟨x,hx,y,hy,ne,?_⟩
  have interval (p : ℝ²) (h : p ∈ B) (i : Fin 2) :
      (c p i : ℝ) * (5 * k) ≤ z p i ∧ z p i < (c p i + 1 : ℝ) * (5 * k) :=
    ⟨(le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (bounds p h i).1 hp.le)),
      (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)⟩
  have sq (i : Fin 2) (e : c x i = c y i) : dist (x i) (y i) ^ 2 < (5 * (k : ℝ)) ^ 2 := by
    have u := interval x hx i
    rw [e] at u
    have v := interval y hy i
    apply pow_lt_pow_left₀ _ dist_nonneg (by decide)
    rw [Real.dist_eq, abs_lt]
    unfold z at u v
    constructor <;> linarith
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Nat.cast_mul, Nat.cast_ofNat]
  change _ < 8 * (k : ℝ)
  apply (Real.sqrt_lt (by positivity) (by positivity)).mpr
  nlinarith [sq 0 (congrArg Prod.fst eq), sq 1 (congrArg Prod.snd eq)]

theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_strong_R2_H1_R1.H1 := by
  classical
  intro n hn B hb hd
  suffices aux : ∀ S : Finset ℝ², S ⊆ B →
      ∃ P : Finset (ℝ² × ℝ²), 4 * S.card ≤ n + 8 * P.card ∧
        (∀ e ∈ P, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2 ∧
          dist e.1 e.2 < ((8 * Nat.sqrt n : ℕ) : ℝ)) ∧
        ∀ e ∈ P, ∀ f ∈ P, e ≠ f → Disjoint ({e.1, e.2} : Set ℝ²) {f.1, f.2} by
    obtain ⟨P,h,rest⟩ := aux B (by exact Finset.Subset.refl _)
    exact ⟨P, by omega, rest⟩
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro sub
    by_cases h : 4 * S.card ≤ n
    · exact ⟨∅, by simp [h]⟩
    have ds := (Metric.diam_mono (Finset.coe_subset.mpr sub) B.finite_toSet.isBounded).trans hd
    obtain ⟨x,hx,y,hy,ne,d⟩ := closePair n hn S (by omega) ds
    let U := (S.erase x).erase y
    have us : U ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have xu : x ∉ U := by simp [U]
    have yu : y ∉ U := by simp [U]
    obtain ⟨P,size,edges,matchP⟩ := ih U ⟨us, fun hs => xu (hs hx)⟩ (us.trans sub)
    have fresh : (x,y) ∉ P := fun he => xu (edges _ he).1
    have dis (e : ℝ² × ℝ²) (he : e ∈ P) :
        Disjoint ({x,y} : Set ℝ²) {e.1,e.2} := by
      obtain ⟨a,b,_⟩ := edges e he
      rw [Set.disjoint_left]
      intro p hp hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> contradiction
    refine ⟨insert (x,y) P, ?_, ?_, ?_⟩
    · have hy' := Finset.mem_erase.mpr ⟨ne.symm,hy⟩
      rw [Finset.card_insert_of_notMem fresh]
      unfold U at size
      rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hx] at size
      omega
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact ⟨hx,hy,ne,d⟩
      obtain ⟨a,b,c⟩ := edges e he
      exact ⟨us a,us b,c⟩
    · intro e he f hf nef
      rcases Finset.mem_insert.mp he with rfl | he <;>
        rcases Finset.mem_insert.mp hf with rfl | hf
      · exact False.elim (nef rfl)
      · exact dis f hf
      · exact (dis e he).symm
      · exact matchP e he f hf nef
