import OMAStatements.S_mo_219466

namespace MO219466Proof

open Finset OMA.S_mo_219466
open scoped symmDiff

/-! ### Part 1: Binary encoding and simplicial order -/

private lemma sum_pow_two_range (m : ℕ) : ∑ i ∈ range m, 2 ^ i = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]
    omega

private lemma sum_pow_two_fin (n : ℕ) : ∑ i : Fin n, 2 ^ (i : ℕ) = 2 ^ n - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) n, sum_pow_two_range]

private lemma binaryCode_le (x : Vertex n) : binaryCode x ≤ 2 ^ n - 1 := by
  rw [← sum_pow_two_fin n]
  exact sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

private lemma binaryCode_lt (x : Vertex n) : binaryCode x < 2 ^ n := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 := binaryCode_le x
  omega

private lemma binaryCode_add_compl (x : Vertex n) :
    binaryCode x + binaryCode xᶜ = 2 ^ n - 1 := by
  unfold binaryCode
  rw [← sum_union disjoint_compl_right, union_compl, sum_pow_two_fin]

private lemma binaryCode_lt_pow_of_lt {n : ℕ} (x : Vertex n) (m : ℕ)
    (hx : ∀ i ∈ x, (i : ℕ) < m) : binaryCode x < 2 ^ m := by
  have hsub : x.image Fin.val ⊆ range m := by
    intro t ht
    rcases mem_image.mp ht with ⟨i, hi, rfl⟩
    exact mem_range.mpr (hx i hi)
  have heq : binaryCode x = ∑ t ∈ x.image Fin.val, 2 ^ t := by
    unfold binaryCode
    rw [sum_image (fun a _ b _ hab => Fin.ext hab)]
  have hle : ∑ t ∈ x.image Fin.val, 2 ^ t ≤ ∑ t ∈ range m, 2 ^ t :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  rw [sum_pow_two_range] at hle
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  omega

private lemma pow_dvd_binaryCode_of_ge {n : ℕ} (x : Vertex n) (m : ℕ)
    (hx : ∀ i ∈ x, m ≤ (i : ℕ)) : 2 ^ m ∣ binaryCode x := by
  unfold binaryCode
  exact dvd_sum (fun i hi => Nat.pow_dvd_pow 2 (hx i hi))

private lemma binaryCode_lt_of_max_diff {n : ℕ} {u v : Vertex n} (m : Fin n)
    (hmu : m ∈ u) (hmv : m ∉ v) (hhi : ∀ j : Fin n, m < j → (j ∈ u ↔ j ∈ v)) :
    binaryCode v < binaryCode u := by
  have hsplit : ∀ w : Vertex n,
      binaryCode w = binaryCode (w.filter (fun j => m < j)) + binaryCode (w.filter (fun j => ¬ m < j)) := by
    intro w
    unfold binaryCode
    exact (sum_filter_add_sum_filter_not w (fun j => m < j) _).symm
  have hhi_eq : u.filter (fun j => m < j) = v.filter (fun j => m < j) := by
    ext j
    simp only [mem_filter]
    exact ⟨fun ⟨hj, hmj⟩ => ⟨(hhi j hmj).mp hj, hmj⟩, fun ⟨hj, hmj⟩ => ⟨(hhi j hmj).mpr hj, hmj⟩⟩
  have hlo_v : binaryCode (v.filter (fun j => ¬ m < j)) < 2 ^ (m : ℕ) := by
    apply binaryCode_lt_pow_of_lt
    intro j hj
    rcases mem_filter.mp hj with ⟨hjv, hle⟩
    have hne : j ≠ m := fun h => hmv (h ▸ hjv)
    have hle' : (j : ℕ) ≤ (m : ℕ) := Nat.le_of_not_lt hle
    have hne' : (j : ℕ) ≠ (m : ℕ) := fun h => hne (Fin.ext h)
    omega
  have hlo_u : 2 ^ (m : ℕ) ≤ binaryCode (u.filter (fun j => ¬ m < j)) := by
    unfold binaryCode
    exact single_le_sum (f := fun j : Fin n => 2 ^ (j : ℕ)) (fun _ _ => Nat.zero_le _)
      (mem_filter.mpr ⟨hmu, lt_irrefl m⟩)
  rw [hsplit u, hsplit v, hhi_eq]
  omega

private lemma binaryCode_injective {n : ℕ} : Function.Injective (@binaryCode n) := by
  intro u v huv
  by_contra hne
  have hsd : (symmDiff u v).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hemp
    exact hne (symmDiff_eq_bot.mp hemp)
  set m := (symmDiff u v).max' hsd
  have hm : m ∈ symmDiff u v := max'_mem _ hsd
  have hhi : ∀ j : Fin n, m < j → (j ∈ u ↔ j ∈ v) := by
    intro j hmj
    have hj : j ∉ symmDiff u v := fun h => not_le_of_gt hmj (le_max' _ j h)
    rw [mem_symmDiff] at hj
    tauto
  rcases mem_symmDiff.mp hm with ⟨hmu, hmv⟩ | ⟨hmv, hmu⟩
  · have := binaryCode_lt_of_max_diff m hmu hmv hhi
    omega
  · have := binaryCode_lt_of_max_diff m hmv hmu (fun j hmj => (hhi j hmj).symm)
    omega

private lemma binaryCode_lt_iff_max_diff {n : ℕ} {u v : Vertex n} (hne : u ≠ v) :
    binaryCode v < binaryCode u ↔
      ∃ m : Fin n, m ∈ u ∧ m ∉ v ∧ ∀ j : Fin n, m < j → (j ∈ u ↔ j ∈ v) := by
  constructor
  · intro hlt
    have hsd : (symmDiff u v).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro hemp
      exact hne (symmDiff_eq_bot.mp hemp)
    set m := (symmDiff u v).max' hsd
    have hm : m ∈ symmDiff u v := max'_mem _ hsd
    have hhi : ∀ j : Fin n, m < j → (j ∈ u ↔ j ∈ v) := by
      intro j hmj
      have hj : j ∉ symmDiff u v := fun h => not_le_of_gt hmj (le_max' _ j h)
      rw [mem_symmDiff] at hj
      tauto
    rcases mem_symmDiff.mp hm with ⟨hmu, hmv⟩ | ⟨hmv, hmu⟩
    · exact ⟨m, hmu, hmv, hhi⟩
    · have hbad := binaryCode_lt_of_max_diff m hmv hmu (fun j hmj => (hhi j hmj).symm)
      omega
  · rintro ⟨m, hmu, hmv, hhi⟩
    exact binaryCode_lt_of_max_diff m hmu hmv hhi

private lemma binaryCode_map_orderEmb_lt_iff {n m : ℕ} (f : Fin n ↪o Fin m) (u v : Vertex n) :
    binaryCode (v.map f.toEmbedding) < binaryCode (u.map f.toEmbedding) ↔
      binaryCode v < binaryCode u := by
  by_cases huv : u = v
  · subst huv; simp
  have hmap_ne : u.map f.toEmbedding ≠ v.map f.toEmbedding := by
    intro h
    exact huv (Finset.map_injective f.toEmbedding h)
  rw [binaryCode_lt_iff_max_diff hmap_ne, binaryCode_lt_iff_max_diff huv]
  constructor
  · rintro ⟨k, hku, hkv, hhi⟩
    rcases mem_map.mp hku with ⟨a, hau, rfl⟩
    refine ⟨a, hau, fun hav => hkv (mem_map.mpr ⟨a, hav, rfl⟩), fun j haj => ?_⟩
    have hfj : f a < f j := f.strictMono haj
    have hiff := hhi (f j) hfj
    simp only [mem_map, RelEmbedding.coe_toEmbedding] at hiff
    constructor
    · intro hju
      rcases hiff.mp ⟨j, hju, rfl⟩ with ⟨j', hj'v, heq⟩
      exact (f.injective heq) ▸ hj'v
    · intro hjv
      rcases hiff.mpr ⟨j, hjv, rfl⟩ with ⟨j', hj'u, heq⟩
      exact (f.injective heq) ▸ hj'u
  · rintro ⟨a, hau, hav, hhi⟩
    refine ⟨f a, mem_map.mpr ⟨a, hau, rfl⟩, ?_, ?_⟩
    · intro h
      rcases mem_map.mp h with ⟨b, hbv, heq⟩
      exact hav ((f.injective heq) ▸ hbv)
    · intro k hfak
      simp only [mem_map, RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨j, hju, rfl⟩
        exact ⟨j, (hhi j (f.lt_iff_lt.mp hfak)).mp hju, rfl⟩
      · rintro ⟨j, hjv, rfl⟩
        exact ⟨j, (hhi j (f.lt_iff_lt.mp hfak)).mpr hjv, rfl⟩

/-! ### Part 2: Simplicial strict order, rank, initial segments, and antipodal duality -/

private def sLT {n : ℕ} (x y : Vertex n) : Prop :=
  comesBeforeOrEq x y ∧ ¬ comesBeforeOrEq y x

private lemma sLT_iff {n : ℕ} (x y : Vertex n) :
    sLT x y ↔ x.card < y.card ∨ (x.card = y.card ∧ binaryCode y < binaryCode x) := by
  unfold sLT comesBeforeOrEq
  constructor
  · intro ⟨h1, h2⟩
    rcases h1 with hlt | ⟨heq, hle⟩
    · exact Or.inl hlt
    · right
      refine ⟨heq, ?_⟩
      by_contra hge
      exact h2 (Or.inr ⟨heq.symm, Nat.le_of_not_lt hge⟩)
  · intro h
    rcases h with hlt | ⟨heq, hlt⟩
    · exact ⟨Or.inl hlt, fun h2 => by rcases h2 with h2 | ⟨h2, _⟩ <;> omega⟩
    · exact ⟨Or.inr ⟨heq, Nat.le_of_lt hlt⟩, fun h2 => by rcases h2 with h2 | ⟨_, h2⟩ <;> omega⟩

private lemma sLT_irrefl {n : ℕ} (x : Vertex n) : ¬ sLT x x := by
  rw [sLT_iff]
  omega

private lemma sLT_trans {n : ℕ} {x y z : Vertex n} (hxy : sLT x y) (hyz : sLT y z) :
    sLT x z := by
  rw [sLT_iff] at hxy hyz ⊢
  rcases hxy with h1 | ⟨h1, h1'⟩ <;> rcases hyz with h2 | ⟨h2, h2'⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, lt_trans h2' h1'⟩

private lemma sLT_trichotomous {n : ℕ} (x y : Vertex n) : sLT x y ∨ x = y ∨ sLT y x := by
  by_cases hcard : x.card < y.card
  · exact Or.inl ((sLT_iff x y).mpr (Or.inl hcard))
  by_cases hcard' : y.card < x.card
  · exact Or.inr (Or.inr ((sLT_iff y x).mpr (Or.inl hcard')))
  have heq : x.card = y.card := by omega
  by_cases hbc : binaryCode y < binaryCode x
  · exact Or.inl ((sLT_iff x y).mpr (Or.inr ⟨heq, hbc⟩))
  by_cases hbc' : binaryCode x < binaryCode y
  · exact Or.inr (Or.inr ((sLT_iff y x).mpr (Or.inr ⟨heq.symm, hbc'⟩)))
  exact Or.inr (Or.inl (binaryCode_injective (by omega)))

private lemma comesBeforeOrEq_iff {n : ℕ} (x y : Vertex n) :
    comesBeforeOrEq x y ↔ sLT x y ∨ x = y := by
  rw [sLT_iff]
  unfold comesBeforeOrEq
  constructor
  · intro h
    rcases h with hlt | ⟨heq, hle⟩
    · exact Or.inl (Or.inl hlt)
    · by_cases hbc : binaryCode y < binaryCode x
      · exact Or.inl (Or.inr ⟨heq, hbc⟩)
      · exact Or.inr (binaryCode_injective (by omega))
  · rintro (h | rfl)
    · rcases h with hlt | ⟨heq, hlt⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, Nat.le_of_lt hlt⟩
    · exact Or.inr ⟨rfl, le_rfl⟩

open Classical in
private noncomputable def rank {n : ℕ} (x : Vertex n) : ℕ :=
  (Finset.univ.filter (fun y => sLT y x)).card

private lemma mem_initial_iff {n l : ℕ} {x : Vertex n} :
    x ∈ initial n l ↔ rank x < l := by
  classical
  unfold initial rank
  rw [mem_filter]
  simp only [mem_univ, true_and]
  have h : (Finset.univ.filter (fun y => comesBeforeOrEq y x ∧ ¬ comesBeforeOrEq x y)) =
      (Finset.univ.filter (fun y => sLT y x)) := by
    ext y
    rw [mem_filter, mem_filter]
    rfl
  rw [h]

private lemma rank_lt_rank_of_sLT {n : ℕ} {x y : Vertex n} (hxy : sLT x y) :
    rank x < rank y := by
  classical
  unfold rank
  apply card_lt_card
  rw [ssubset_iff_subset_ne]
  refine ⟨fun z hz => ?_, fun heq => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hz ⊢
    exact sLT_trans hz hxy
  · have hx : x ∈ univ.filter (fun z => sLT z y) := by simp [hxy]
    rw [← heq] at hx
    simp only [mem_filter, mem_univ, true_and] at hx
    exact sLT_irrefl x hx

private lemma rank_lt_rank_iff {n : ℕ} (x y : Vertex n) : rank x < rank y ↔ sLT x y := by
  constructor
  · intro h
    rcases sLT_trichotomous x y with hxy | rfl | hyx
    · exact hxy
    · exact absurd h (lt_irrefl _)
    · exact absurd (rank_lt_rank_of_sLT hyx) (not_lt_of_gt h)
  · exact rank_lt_rank_of_sLT

private lemma rank_injective {n : ℕ} : Function.Injective (@rank n) := by
  intro x y hxy
  rcases sLT_trichotomous x y with h | h | h
  · exact absurd (rank_lt_rank_of_sLT h) (by omega)
  · exact h
  · exact absurd (rank_lt_rank_of_sLT h) (by omega)

private lemma card_vertex_univ (n : ℕ) : (Finset.univ : Finset (Vertex n)).card = 2 ^ n := by
  simp [Fintype.card_finset, Fintype.card_fin]

private lemma rank_lt_two_pow {n : ℕ} (x : Vertex n) : rank x < 2 ^ n := by
  classical
  rw [← card_vertex_univ n]
  unfold rank
  apply card_lt_card
  rw [ssubset_iff_subset_ne]
  refine ⟨subset_univ _, fun heq => ?_⟩
  have hx : x ∈ univ.filter (fun y => sLT y x) := by rw [heq]; exact mem_univ x
  simp only [mem_filter, mem_univ, true_and] at hx
  exact sLT_irrefl x hx

private lemma image_rank_univ (n : ℕ) :
    (Finset.univ : Finset (Vertex n)).image rank = range (2 ^ n) := by
  apply eq_of_subset_of_card_le
  · intro k hk
    rcases mem_image.mp hk with ⟨x, _, rfl⟩
    exact mem_range.mpr (rank_lt_two_pow x)
  · rw [card_image_of_injective _ rank_injective, card_vertex_univ, card_range]

private lemma exists_rank_eq {n k : ℕ} (hk : k < 2 ^ n) : ∃ x : Vertex n, rank x = k := by
  have hk' : k ∈ (Finset.univ : Finset (Vertex n)).image rank := by
    rw [image_rank_univ]
    exact mem_range.mpr hk
  rcases mem_image.mp hk' with ⟨x, _, hx⟩
  exact ⟨x, hx⟩

private lemma card_initial {n l : ℕ} (hl : l ≤ 2 ^ n) : (initial n l).card = l := by
  have himg : (initial n l).image rank = range l := by
    ext k
    simp only [mem_image, mem_initial_iff, mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hk
      rcases exists_rank_eq (lt_of_lt_of_le hk hl) with ⟨x, hx⟩
      exact ⟨x, hx.symm ▸ hk, hx⟩
  rw [← card_image_of_injective (initial n l) rank_injective, himg, card_range]

private lemma initial_mono {n a b : ℕ} (hab : a ≤ b) : initial n a ⊆ initial n b := by
  intro x hx
  rw [mem_initial_iff] at hx ⊢
  omega

private lemma initial_downClosed {n l : ℕ} {x y : Vertex n}
    (hxy : sLT x y) (hy : y ∈ initial n l) : x ∈ initial n l := by
  rw [mem_initial_iff] at hy ⊢
  exact lt_trans (rank_lt_rank_of_sLT hxy) hy

private lemma finset_nat_eq_range_of_downClosed (S : Finset ℕ)
    (hdown : ∀ a b, a < b → b ∈ S → a ∈ S) : S = range S.card := by
  apply eq_of_subset_of_card_le
  · intro k hk
    rw [mem_range]
    have hsub : range (k + 1) ⊆ S := by
      intro j hj
      rw [mem_range] at hj
      by_cases hjk : j = k
      · exact hjk ▸ hk
      · exact hdown j k (by omega) hk
    have hle := card_le_card hsub
    rw [card_range] at hle
    omega
  · rw [card_range]

private lemma eq_initial_of_downClosed {n : ℕ} (A : Finset (Vertex n))
    (hdown : ∀ x y, sLT x y → y ∈ A → x ∈ A) : A = initial n A.card := by
  have hS : A.image rank = range A.card := by
    rw [← card_image_of_injective A rank_injective]
    apply finset_nat_eq_range_of_downClosed
    intro a b hab hb
    rcases mem_image.mp hb with ⟨y, hyA, rfl⟩
    rcases exists_rank_eq (lt_trans hab (rank_lt_two_pow y)) with ⟨x, rfl⟩
    exact mem_image.mpr ⟨x, hdown x y ((rank_lt_rank_iff x y).mp hab) hyA, rfl⟩
  ext x
  rw [mem_initial_iff, ← mem_range, ← hS, mem_image]
  constructor
  · intro hx; exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hyA, hyx⟩; exact (rank_injective hyx) ▸ hyA

private lemma card_compl_vertex {n : ℕ} (x : Vertex n) : xᶜ.card = n - x.card := by
  rw [Finset.card_compl, Fintype.card_fin]

private lemma card_le_n {n : ℕ} (x : Vertex n) : x.card ≤ n := by
  simpa [Fintype.card_fin] using Finset.card_le_univ x

private lemma sLT_compl_iff {n : ℕ} (x y : Vertex n) : sLT xᶜ yᶜ ↔ sLT y x := by
  rw [sLT_iff, sLT_iff, card_compl_vertex, card_compl_vertex]
  have hx := card_le_n x
  have hy := card_le_n y
  have hbcx := binaryCode_add_compl x
  have hbcy := binaryCode_add_compl y
  constructor
  · rintro (hlt | ⟨heq, hbc⟩)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, by omega⟩
  · rintro (hlt | ⟨heq, hbc⟩)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, by omega⟩

private lemma rank_add_rank_compl {n : ℕ} (x : Vertex n) :
    rank x + rank xᶜ = 2 ^ n - 1 := by
  classical
  set A := (Finset.univ : Finset (Vertex n)).filter (fun y => sLT y x)
  set B := (Finset.univ : Finset (Vertex n)).filter (fun y => sLT x y)
  have hB : B.card = rank xᶜ := by
    unfold rank
    have hbij : B.image (fun y : Vertex n => yᶜ) =
        (Finset.univ : Finset (Vertex n)).filter (fun y => sLT y xᶜ) := by
      ext z
      simp only [mem_image, mem_filter, mem_univ, true_and, B]
      constructor
      · rintro ⟨y, hxy, rfl⟩
        have := (sLT_compl_iff y x).mpr hxy
        exact this
      · intro hzx
        refine ⟨zᶜ, ?_, compl_compl z⟩
        exact (sLT_compl_iff zᶜ x).mp (by simpa using hzx)
    rw [← hbij, card_image_of_injective B (fun a b hab => by simpa using congrArg compl hab)]
  have hdisjAB : Disjoint A B := by
    rw [disjoint_left]
    intro y hyA hyB
    simp only [mem_filter, mem_univ, true_and, A, B] at hyA hyB
    exact sLT_irrefl y (sLT_trans hyA hyB)
  have hxnot : x ∉ A ∪ B := by
    simp only [mem_union, mem_filter, mem_univ, true_and, A, B]
    exact fun h => h.elim (sLT_irrefl x) (sLT_irrefl x)
  have hunion : insert x (A ∪ B) = Finset.univ := by
    ext y
    simp only [mem_insert, mem_union, mem_filter, mem_univ, true_and, iff_true, A, B]
    rcases sLT_trichotomous y x with h | rfl | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr h)
  have hcard : (insert x (A ∪ B)).card = 2 ^ n := by
    rw [hunion, card_vertex_univ]
  rw [card_insert_of_notMem hxnot, card_union_of_disjoint hdisjAB, hB] at hcard
  have hA : A.card = rank x := rfl
  omega

private lemma mem_initial_compl_iff {n l : ℕ} (hl : l ≤ 2 ^ n) (x : Vertex n) :
    xᶜ ∈ initial n (2 ^ n - l) ↔ x ∉ initial n l := by
  rw [mem_initial_iff, mem_initial_iff]
  have h1 := rank_add_rank_compl x
  have h2 := rank_lt_two_pow x
  have h3 := rank_lt_two_pow xᶜ
  omega

/-! ### Part 3: Hamming distance, balls `B1` and `Br`, and downward-closure of `B1 (initial n l)` -/

private lemma hDist_self {n : ℕ} (x : Vertex n) : hDist x x = 0 := by
  simp [hDist]

private lemma hDist_comm {n : ℕ} (x y : Vertex n) : hDist x y = hDist y x := by
  simp [hDist, symmDiff_comm]

private lemma hDist_eq_zero {n : ℕ} (x y : Vertex n) : hDist x y = 0 ↔ x = y := by
  simp [hDist]

private lemma hDist_le_n {n : ℕ} (x y : Vertex n) : hDist x y ≤ n := by
  simpa [hDist, Fintype.card_fin] using Finset.card_le_univ (symmDiff x y)

private lemma symmDiff_compl_right {n : ℕ} (x y : Vertex n) :
    symmDiff x yᶜ = (symmDiff x y)ᶜ := by
  ext i
  simp only [mem_symmDiff, mem_compl]
  tauto

private lemma hDist_compl_right {n : ℕ} (x y : Vertex n) :
    hDist x yᶜ = n - hDist x y := by
  unfold hDist
  rw [symmDiff_compl_right, Finset.card_compl, Fintype.card_fin]

private lemma hDist_triangle {n : ℕ} (x y z : Vertex n) :
    hDist x z ≤ hDist x y + hDist y z := by
  unfold hDist
  have hsub : symmDiff x z ⊆ symmDiff x y ∪ symmDiff y z := by
    intro i hi
    simp only [mem_union, mem_symmDiff] at hi ⊢
    by_cases hiy : i ∈ y <;> tauto
  exact le_trans (card_le_card hsub) (card_union_le _ _)

private lemma hDist_insert_self {n : ℕ} (x : Vertex n) (i : Fin n) (hi : i ∉ x) :
    hDist x (insert i x) = 1 := by
  have hsd : symmDiff x (insert i x) = {i} := by
    ext j
    simp only [mem_symmDiff, mem_insert, mem_singleton]
    by_cases hji : j = i
    · subst hji; simp [hi]
    · simp [hji]
  simp [hDist, hsd]

private lemma hDist_erase_self {n : ℕ} (x : Vertex n) (i : Fin n) (hi : i ∈ x) :
    hDist x (x.erase i) = 1 := by
  have hsd : symmDiff x (x.erase i) = {i} := by
    ext j
    simp only [mem_symmDiff, mem_erase, mem_singleton]
    by_cases hji : j = i
    · subst hji; simp [hi]
    · simp [hji]
  simp [hDist, hsd]

private lemma hDist_le_one_iff {n : ℕ} (x y : Vertex n) :
    hDist x y ≤ 1 ↔ x = y ∨ (∃ i ∉ x, y = insert i x) ∨ (∃ i ∈ x, y = x.erase i) := by
  constructor
  · intro h
    by_cases h0 : hDist x y = 0
    · exact Or.inl ((hDist_eq_zero x y).mp h0)
    · have h1 : (symmDiff x y).card = 1 := by unfold hDist at h h0; omega
      rcases card_eq_one.mp h1 with ⟨i, hi⟩
      have himem : i ∈ symmDiff x y := by rw [hi]; simp
      rcases mem_symmDiff.mp himem with ⟨hix, hiy⟩ | ⟨hiy, hix⟩
      · right; right
        refine ⟨i, hix, ?_⟩
        ext j
        have hj : j ∈ symmDiff x y ↔ j = i := by rw [hi]; simp
        rw [mem_symmDiff] at hj
        simp only [mem_erase]
        by_cases hji : j = i
        · subst hji; simp [hiy]
        · tauto
      · right; left
        refine ⟨i, hix, ?_⟩
        ext j
        have hj : j ∈ symmDiff x y ↔ j = i := by rw [hi]; simp
        rw [mem_symmDiff] at hj
        simp only [mem_insert]
        by_cases hji : j = i
        · subst hji; simp [hiy]
        · tauto
  · rintro (rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · simp [hDist_self]
    · rw [hDist_insert_self x i hi]
    · rw [hDist_erase_self x i hi]

private def B1 {n : ℕ} (A : Finset (Vertex n)) : Finset (Vertex n) :=
  Finset.univ.filter fun x => ∃ y ∈ A, hDist y x ≤ 1

private def Br {n : ℕ} (r : ℕ) (A : Finset (Vertex n)) : Finset (Vertex n) :=
  Finset.univ.filter fun x => ∃ y ∈ A, hDist y x ≤ r

private lemma mem_B1_iff {n : ℕ} {A : Finset (Vertex n)} {x : Vertex n} :
    x ∈ B1 A ↔ ∃ y ∈ A, hDist y x ≤ 1 := by
  simp [B1]

private lemma mem_Br_iff {n : ℕ} {r : ℕ} {A : Finset (Vertex n)} {x : Vertex n} :
    x ∈ Br r A ↔ ∃ y ∈ A, hDist y x ≤ r := by
  simp [Br]

private lemma subset_B1 {n : ℕ} (A : Finset (Vertex n)) : A ⊆ B1 A := by
  intro x hx
  exact mem_B1_iff.mpr ⟨x, hx, by simp [hDist_self]⟩

private lemma B1_mono {n : ℕ} {A B : Finset (Vertex n)} (h : A ⊆ B) : B1 A ⊆ B1 B := by
  intro x hx
  rcases mem_B1_iff.mp hx with ⟨y, hy, hd⟩
  exact mem_B1_iff.mpr ⟨y, h hy, hd⟩

private lemma Br_zero {n : ℕ} (A : Finset (Vertex n)) : Br 0 A = A := by
  ext x
  simp only [mem_Br_iff, Nat.le_zero, hDist_eq_zero]
  exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

private lemma Br_succ {n : ℕ} (r : ℕ) (A : Finset (Vertex n)) :
    Br (r + 1) A = B1 (Br r A) := by
  ext x
  rw [mem_Br_iff, mem_B1_iff]
  constructor
  · rintro ⟨y, hy, hd⟩
    by_cases hle : hDist y x ≤ r
    · exact ⟨x, mem_Br_iff.mpr ⟨y, hy, hle⟩, by simp [hDist_self]⟩
    · have heq : (symmDiff y x).card = r + 1 := by unfold hDist at hd hle; omega
      have hne : (symmDiff y x).Nonempty := card_pos.mp (by omega)
      rcases hne with ⟨i, hi⟩
      set w := symmDiff x {i}
      have hwx : hDist w x = 1 := by
        have hsd : symmDiff w x = {i} := by
          ext j
          simp only [w, mem_symmDiff, mem_singleton]
          tauto
        simp [hDist, hsd]
      have hyw : symmDiff y w = (symmDiff y x).erase i := by
        ext j
        simp only [w, mem_symmDiff, mem_erase, mem_singleton]
        by_cases hji : j = i
        · subst hji
          rw [mem_symmDiff] at hi
          tauto
        · tauto
      have hdyw : hDist y w = r := by
        unfold hDist
        rw [hyw, card_erase_of_mem hi, heq]
        omega
      exact ⟨w, mem_Br_iff.mpr ⟨y, hy, le_of_eq hdyw⟩, le_of_eq hwx⟩
  · rintro ⟨w, hw, hwx⟩
    rcases mem_Br_iff.mp hw with ⟨y, hy, hyw⟩
    exact ⟨y, hy, le_trans (hDist_triangle y w x) (Nat.add_le_add hyw hwx)⟩

private lemma binaryCode_le_erase_min {n : ℕ} {a z : Vertex n} {i : Fin n}
    (hia : i ∉ a) (hcard : z.card = a.card + 1)
    (hbc : binaryCode (insert i a) < binaryCode z) (hz : z.Nonempty) :
    binaryCode a ≤ binaryCode (z.erase (z.min' hz)) := by
  set m := z.min' hz
  have hm : m ∈ z := min'_mem z hz
  have hbc_z : binaryCode z = 2 ^ (m : ℕ) + binaryCode (z.erase m) := by
    unfold binaryCode
    exact (add_sum_erase z (fun j : Fin n => 2 ^ (j : ℕ)) hm).symm
  have hbc_ia : binaryCode (insert i a) = 2 ^ (i : ℕ) + binaryCode a := by
    unfold binaryCode
    exact sum_insert hia
  have hpos_i : 1 ≤ 2 ^ (i : ℕ) := Nat.one_le_two_pow
  set a_hi := a.filter (fun j => m < j)
  set a_lo := a.filter (fun j => ¬ m < j)
  have hsplit_a : binaryCode a = binaryCode a_hi + binaryCode a_lo := by
    unfold binaryCode a_hi a_lo
    exact (sum_filter_add_sum_filter_not a (fun j => m < j) _).symm
  have hdvd_a : 2 ^ ((m : ℕ) + 1) ∣ binaryCode a_hi := by
    apply pow_dvd_binaryCode_of_ge
    intro j hj
    exact Nat.succ_le_of_lt (mem_filter.mp hj).2
  have hdvd_z : 2 ^ ((m : ℕ) + 1) ∣ binaryCode (z.erase m) := by
    apply pow_dvd_binaryCode_of_ge
    intro j hj
    rcases mem_erase.mp hj with ⟨hjm, hjz⟩
    have hle : (m : ℕ) ≤ (j : ℕ) := min'_le z j hjz
    have hne : (j : ℕ) ≠ (m : ℕ) := fun h => hjm (Fin.ext h)
    omega
  have hlo_lt : binaryCode a_lo < 2 ^ ((m : ℕ) + 1) := by
    apply binaryCode_lt_pow_of_lt
    intro j hj
    have hle : ¬ m < j := (mem_filter.mp hj).2
    have hle' : (j : ℕ) ≤ (m : ℕ) := Nat.le_of_not_lt hle
    omega
  rcases hdvd_a with ⟨k1, hk1⟩
  rcases hdvd_z with ⟨k2, hk2⟩
  have hpow_pos : 0 < 2 ^ ((m : ℕ) + 1) := Nat.two_pow_pos _
  have hstep : binaryCode a_hi < 2 ^ ((m : ℕ) + 1) + binaryCode (z.erase m) := by
    have h2 : 2 ^ (m : ℕ) < 2 ^ ((m : ℕ) + 1) := by
      rw [pow_succ]; have : 1 ≤ 2 ^ (m : ℕ) := Nat.one_le_two_pow; omega
    omega
  have hk_le : k1 ≤ k2 := by
    by_contra hgt
    have hk_ge : k2 + 1 ≤ k1 := by omega
    have hmul : 2 ^ ((m : ℕ) + 1) * (k2 + 1) ≤ 2 ^ ((m : ℕ) + 1) * k1 :=
      Nat.mul_le_mul_left _ hk_ge
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  by_cases hlt : k1 < k2
  · have hge : k1 + 1 ≤ k2 := by omega
    have hmul : 2 ^ ((m : ℕ) + 1) * (k1 + 1) ≤ 2 ^ ((m : ℕ) + 1) * k2 :=
      Nat.mul_le_mul_left _ hge
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  · have heqk : k1 = k2 := by omega
    have heq_bc : binaryCode a_hi = binaryCode (z.erase m) := by rw [hk1, hk2, heqk]
    have heq_set : a_hi = z.erase m := binaryCode_injective heq_bc
    have hcard_hi : a_hi.card = a.card := by
      rw [heq_set, card_erase_of_mem hm, hcard]; omega
    have ha_eq : a_hi = a := eq_of_subset_of_card_le (filter_subset _ a) (le_of_eq hcard_hi.symm)
    rw [← ha_eq, heq_bc]

private lemma B1_initial_downClosed (n l : ℕ) :
    ∀ x y : Vertex n, sLT x y → y ∈ B1 (initial n l) → x ∈ B1 (initial n l) := by
  intro z y hzy hy
  rcases mem_B1_iff.mp hy with ⟨a, ha, hday⟩
  rcases (hDist_le_one_iff a y).mp hday with rfl | ⟨i, hia, rfl⟩ | ⟨i, hia, rfl⟩
  · exact subset_B1 _ (initial_downClosed hzy ha)
  · rw [sLT_iff] at hzy
    have hcard_y : (insert i a).card = a.card + 1 := card_insert_of_notMem hia
    rcases hzy with hlt | ⟨heq, hbc⟩
    · by_cases hlt' : z.card < a.card
      · exact subset_B1 _ (initial_downClosed ((sLT_iff z a).mpr (Or.inl hlt')) ha)
      · have hzeq : z.card = a.card := by omega
        by_cases hz0 : z.card = 0
        · have hz_emp : z = ∅ := card_eq_zero.mp hz0
          have ha_emp : a = ∅ := card_eq_zero.mp (by omega)
          exact subset_B1 _ (by rw [hz_emp, ← ha_emp]; exact ha)
        · have hzne : z.Nonempty := card_pos.mp (by omega)
          rcases hzne with ⟨j, hjz⟩
          have hjcard : (z.erase j).card < a.card := by
            rw [card_erase_of_mem hjz]; omega
          have hmem : z.erase j ∈ initial n l :=
            initial_downClosed ((sLT_iff _ _).mpr (Or.inl hjcard)) ha
          exact mem_B1_iff.mpr ⟨z.erase j, hmem, by rw [hDist_comm, hDist_erase_self z j hjz]⟩
    · have hzne : z.Nonempty := card_pos.mp (by omega)
      set m := z.min' hzne
      have hm : m ∈ z := min'_mem z hzne
      have hcard_zm : (z.erase m).card = a.card := by rw [card_erase_of_mem hm]; omega
      have hbc_le : binaryCode a ≤ binaryCode (z.erase m) :=
        binaryCode_le_erase_min hia (by omega) hbc hzne
      have hcb : comesBeforeOrEq (z.erase m) a := Or.inr ⟨hcard_zm, hbc_le⟩
      have hmem : z.erase m ∈ initial n l := by
        rcases (comesBeforeOrEq_iff (z.erase m) a).mp hcb with hlt' | heq'
        · exact initial_downClosed hlt' ha
        · exact heq' ▸ ha
      exact mem_B1_iff.mpr ⟨z.erase m, hmem, by rw [hDist_comm, hDist_erase_self z m hm]⟩
  · have hya : sLT (a.erase i) a :=
      (sLT_iff _ _).mpr (Or.inl (card_erase_lt_of_mem hia))
    exact subset_B1 _ (initial_downClosed (sLT_trans hzy hya) ha)

private lemma B1_initial_eq_initial (n l : ℕ) :
    B1 (initial n l) = initial n (B1 (initial n l)).card :=
  eq_initial_of_downClosed _ (B1_initial_downClosed n l)

private lemma Br_initial_downClosed (n r l : ℕ) :
    ∀ x y : Vertex n, sLT x y → y ∈ Br r (initial n l) → x ∈ Br r (initial n l) := by
  induction r with
  | zero =>
    rw [Br_zero]
    exact fun x y hxy hy => initial_downClosed hxy hy
  | succ r ih =>
    rw [Br_succ, eq_initial_of_downClosed (Br r (initial n l)) ih]
    exact B1_initial_downClosed n _

/-! ### Part 4: Codimension-1 compression and Harper's theorem for `B1` -/

private def embed0 {n : ℕ} (i : Fin (n + 1)) (u : Vertex n) : Vertex (n + 1) :=
  u.map (Fin.succAboveOrderEmb i).toEmbedding

private def embed1 {n : ℕ} (i : Fin (n + 1)) (u : Vertex n) : Vertex (n + 1) :=
  insert i (embed0 i u)

private def proj {n : ℕ} (i : Fin (n + 1)) (x : Vertex (n + 1)) : Vertex n :=
  Finset.univ.filter (fun j : Fin n => i.succAbove j ∈ x)

private lemma notMem_embed0 {n : ℕ} (i : Fin (n + 1)) (u : Vertex n) :
    i ∉ embed0 i u := by
  simp only [embed0, mem_map, RelEmbedding.coe_toEmbedding, Fin.succAboveOrderEmb_apply]
  rintro ⟨j, _, hj⟩
  exact Fin.succAbove_ne i j hj

private lemma mem_embed1 {n : ℕ} (i : Fin (n + 1)) (u : Vertex n) :
    i ∈ embed1 i u :=
  mem_insert_self i _

private lemma embed0_injective {n : ℕ} (i : Fin (n + 1)) :
    Function.Injective (@embed0 n i) :=
  Finset.map_injective _

private lemma embed1_injective {n : ℕ} (i : Fin (n + 1)) :
    Function.Injective (@embed1 n i) := by
  intro u v huv
  apply embed0_injective i
  have h1 : (embed1 i u).erase i = embed0 i u := erase_insert (notMem_embed0 i u)
  have h2 : (embed1 i v).erase i = embed0 i v := erase_insert (notMem_embed0 i v)
  rw [← h1, ← h2, huv]

private lemma embed0_ne_embed1 {n : ℕ} (i : Fin (n + 1)) (u v : Vertex n) :
    embed0 i u ≠ embed1 i v := by
  intro h
  have : i ∈ embed0 i u := h ▸ mem_embed1 i v
  exact notMem_embed0 i u this

private lemma proj_embed0 {n : ℕ} (i : Fin (n + 1)) (u : Vertex n) :
    proj i (embed0 i u) = u := by
  ext j
  simp only [proj, embed0, mem_filter, mem_univ, true_and, mem_map,
    RelEmbedding.coe_toEmbedding, Fin.succAboveOrderEmb_apply]
  constructor
  · rintro ⟨k, hku, hkj⟩
    exact (Fin.succAbove_right_injective hkj) ▸ hku
  · intro hju; exact ⟨j, hju, rfl⟩

private lemma proj_embed1 {n : ℕ} (i : Fin (n + 1)) (u : Vertex n) :
    proj i (embed1 i u) = u := by
  ext j
  simp only [proj, embed1, embed0, mem_filter, mem_univ, true_and, mem_insert, mem_map,
    RelEmbedding.coe_toEmbedding, Fin.succAboveOrderEmb_apply]
  constructor
  · rintro (hji | ⟨k, hku, hkj⟩)
    · exact absurd hji (Fin.succAbove_ne i j)
    · exact (Fin.succAbove_right_injective hkj) ▸ hku
  · intro hju; exact Or.inr ⟨j, hju, rfl⟩

private lemma embed0_proj_of_notMem {n : ℕ} {i : Fin (n + 1)} {x : Vertex (n + 1)} (hi : i ∉ x) :
    embed0 i (proj i x) = x := by
  ext k
  simp only [embed0, proj, mem_map, mem_filter, mem_univ, true_and,
    RelEmbedding.coe_toEmbedding, Fin.succAboveOrderEmb_apply]
  constructor
  · rintro ⟨j, hjx, rfl⟩; exact hjx
  · intro hkx
    have hki : k ≠ i := fun h => hi (h ▸ hkx)
    rcases Fin.exists_succAbove_eq hki with ⟨j, rfl⟩
    exact ⟨j, hkx, rfl⟩

private lemma embed1_proj_of_mem {n : ℕ} {i : Fin (n + 1)} {x : Vertex (n + 1)} (hi : i ∈ x) :
    embed1 i (proj i x) = x := by
  have h0 : embed0 i (proj i (x.erase i)) = x.erase i :=
    embed0_proj_of_notMem (notMem_erase i x)
  have hproj : proj i (x.erase i) = proj i x := by
    ext j
    simp [proj]
  rw [embed1, ← hproj, h0, insert_erase hi]

private lemma card_embed0 {n : ℕ} (i : Fin (n + 1)) (u : Vertex n) :
    (embed0 i u).card = u.card :=
  card_map _

private lemma card_embed1 {n : ℕ} (i : Fin (n + 1)) (u : Vertex n) :
    (embed1 i u).card = u.card + 1 := by
  rw [embed1, card_insert_of_notMem (notMem_embed0 i u), card_embed0]

private lemma sLT_embed0_iff {n : ℕ} (i : Fin (n + 1)) (u v : Vertex n) :
    sLT (embed0 i u) (embed0 i v) ↔ sLT u v := by
  rw [sLT_iff, sLT_iff, card_embed0, card_embed0, embed0, embed0, binaryCode_map_orderEmb_lt_iff]

private lemma sLT_embed1_iff {n : ℕ} (i : Fin (n + 1)) (u v : Vertex n) :
    sLT (embed1 i u) (embed1 i v) ↔ sLT u v := by
  rw [sLT_iff, sLT_iff, card_embed1, card_embed1]
  have hbc : ∀ w : Vertex n, binaryCode (embed1 i w) = 2 ^ (i : ℕ) + binaryCode (embed0 i w) := by
    intro w
    unfold binaryCode embed1
    exact sum_insert (notMem_embed0 i w)
  rw [hbc u, hbc v]
  have hiff := binaryCode_map_orderEmb_lt_iff (Fin.succAboveOrderEmb i) u v
  unfold embed0
  constructor
  · rintro (hlt | ⟨heq, hlt⟩)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, hiff.mp (by omega)⟩
  · rintro (hlt | ⟨heq, hlt⟩)
    · exact Or.inl (by omega)
    · have := hiff.mpr hlt
      exact Or.inr ⟨by omega, by omega⟩

private lemma hDist_embed0_embed0 {n : ℕ} (i : Fin (n + 1)) (u v : Vertex n) :
    hDist (embed0 i u) (embed0 i v) = hDist u v := by
  have hsd : symmDiff (embed0 i u) (embed0 i v) = embed0 i (symmDiff u v) := by
    ext k
    simp only [embed0, mem_symmDiff, mem_map, RelEmbedding.coe_toEmbedding,
      Fin.succAboveOrderEmb_apply]
    constructor
    · rintro (⟨⟨j, hju, rfl⟩, hnv⟩ | ⟨⟨j, hjv, rfl⟩, hnu⟩)
      · exact ⟨j, Or.inl ⟨hju, fun hjv => hnv ⟨j, hjv, rfl⟩⟩, rfl⟩
      · exact ⟨j, Or.inr ⟨hjv, fun hju => hnu ⟨j, hju, rfl⟩⟩, rfl⟩
    · rintro ⟨j, (⟨hju, hjv⟩ | ⟨hjv, hju⟩), rfl⟩
      · left
        refine ⟨⟨j, hju, rfl⟩, ?_⟩
        rintro ⟨k, hkv, hkj⟩
        exact hjv ((Fin.succAbove_right_injective hkj) ▸ hkv)
      · right
        refine ⟨⟨j, hjv, rfl⟩, ?_⟩
        rintro ⟨k, hku, hkj⟩
        exact hju ((Fin.succAbove_right_injective hkj) ▸ hku)
  unfold hDist
  rw [hsd, card_embed0]

private lemma hDist_embed1_embed1 {n : ℕ} (i : Fin (n + 1)) (u v : Vertex n) :
    hDist (embed1 i u) (embed1 i v) = hDist u v := by
  have hsd : symmDiff (embed1 i u) (embed1 i v) = symmDiff (embed0 i u) (embed0 i v) := by
    ext k
    simp only [embed1, mem_symmDiff, mem_insert]
    by_cases hki : k = i
    · subst hki; simp [notMem_embed0]
    · simp [hki]
  unfold hDist
  rw [hsd]
  exact hDist_embed0_embed0 i u v

private lemma hDist_embed0_embed1 {n : ℕ} (i : Fin (n + 1)) (u v : Vertex n) :
    hDist (embed0 i u) (embed1 i v) = hDist u v + 1 := by
  have hsd : symmDiff (embed0 i u) (embed1 i v) = insert i (symmDiff (embed0 i u) (embed0 i v)) := by
    ext k
    simp only [embed1, mem_symmDiff, mem_insert]
    by_cases hki : k = i
    · subst hki; simp [notMem_embed0]
    · simp [hki]
  have hnot : i ∉ symmDiff (embed0 i u) (embed0 i v) := by
    simp [mem_symmDiff, notMem_embed0]
  unfold hDist
  rw [hsd, card_insert_of_notMem hnot]
  exact congrArg (· + 1) (hDist_embed0_embed0 i u v)

private def slice0 {n : ℕ} (i : Fin (n + 1)) (A : Finset (Vertex (n + 1))) : Finset (Vertex n) :=
  (A.filter (fun x => i ∉ x)).image (proj i)

private def slice1 {n : ℕ} (i : Fin (n + 1)) (A : Finset (Vertex (n + 1))) : Finset (Vertex n) :=
  (A.filter (fun x => i ∈ x)).image (proj i)

private lemma mem_slice0_iff {n : ℕ} (i : Fin (n + 1)) (A : Finset (Vertex (n + 1))) (u : Vertex n) :
    u ∈ slice0 i A ↔ embed0 i u ∈ A := by
  simp only [slice0, mem_image, mem_filter]
  constructor
  · rintro ⟨x, ⟨hxA, hix⟩, rfl⟩
    rwa [embed0_proj_of_notMem hix]
  · intro hu
    exact ⟨embed0 i u, ⟨hu, notMem_embed0 i u⟩, proj_embed0 i u⟩

private lemma mem_slice1_iff {n : ℕ} (i : Fin (n + 1)) (A : Finset (Vertex (n + 1))) (u : Vertex n) :
    u ∈ slice1 i A ↔ embed1 i u ∈ A := by
  simp only [slice1, mem_image, mem_filter]
  constructor
  · rintro ⟨x, ⟨hxA, hix⟩, rfl⟩
    rwa [embed1_proj_of_mem hix]
  · intro hu
    exact ⟨embed1 i u, ⟨hu, mem_embed1 i u⟩, proj_embed1 i u⟩

private lemma disjoint_image_embed {n : ℕ} (i : Fin (n + 1)) (S0 S1 : Finset (Vertex n)) :
    Disjoint (S0.image (embed0 i)) (S1.image (embed1 i)) := by
  rw [disjoint_left]
  intro x hx0 hx1
  rcases mem_image.mp hx0 with ⟨u, _, rfl⟩
  rcases mem_image.mp hx1 with ⟨v, _, hv⟩
  exact embed0_ne_embed1 i u v hv.symm

private lemma eq_union_slices {n : ℕ} (i : Fin (n + 1)) (A : Finset (Vertex (n + 1))) :
    A = (slice0 i A).image (embed0 i) ∪ (slice1 i A).image (embed1 i) := by
  ext x
  simp only [mem_union, mem_image, mem_slice0_iff, mem_slice1_iff]
  constructor
  · intro hx
    by_cases hi : i ∈ x
    · exact Or.inr ⟨proj i x, by rwa [embed1_proj_of_mem hi], embed1_proj_of_mem hi⟩
    · exact Or.inl ⟨proj i x, by rwa [embed0_proj_of_notMem hi], embed0_proj_of_notMem hi⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> exact hu

private lemma card_eq_add_slices {n : ℕ} (i : Fin (n + 1)) (A : Finset (Vertex (n + 1))) :
    A.card = (slice0 i A).card + (slice1 i A).card := by
  conv_lhs => rw [eq_union_slices i A]
  rw [card_union_of_disjoint (disjoint_image_embed i _ _),
    card_image_of_injective _ (embed0_injective i),
    card_image_of_injective _ (embed1_injective i)]

private lemma slice0_union_embed {n : ℕ} (i : Fin (n + 1)) (S0 S1 : Finset (Vertex n)) :
    slice0 i (S0.image (embed0 i) ∪ S1.image (embed1 i)) = S0 := by
  ext u
  rw [mem_slice0_iff, mem_union, mem_image, mem_image]
  constructor
  · rintro (⟨v, hv, heq⟩ | ⟨v, _, heq⟩)
    · exact (embed0_injective i heq) ▸ hv
    · exact absurd heq.symm (embed0_ne_embed1 i u v)
  · intro hu; exact Or.inl ⟨u, hu, rfl⟩

private lemma slice1_union_embed {n : ℕ} (i : Fin (n + 1)) (S0 S1 : Finset (Vertex n)) :
    slice1 i (S0.image (embed0 i) ∪ S1.image (embed1 i)) = S1 := by
  ext u
  rw [mem_slice1_iff, mem_union, mem_image, mem_image]
  constructor
  · rintro (⟨v, _, heq⟩ | ⟨v, hv, heq⟩)
    · exact absurd heq (embed0_ne_embed1 i v u)
    · exact (embed1_injective i heq) ▸ hv
  · intro hu; exact Or.inr ⟨u, hu, rfl⟩

private lemma slice0_B1 {n : ℕ} (i : Fin (n + 1)) (A : Finset (Vertex (n + 1))) :
    slice0 i (B1 A) = B1 (slice0 i A) ∪ slice1 i A := by
  ext u
  rw [mem_slice0_iff, mem_B1_iff, mem_union, mem_B1_iff, mem_slice1_iff]
  constructor
  · rintro ⟨y, hyA, hd⟩
    by_cases hi : i ∈ y
    · right
      have hy : y = embed1 i (proj i y) := (embed1_proj_of_mem hi).symm
      rw [hy, hDist_comm, hDist_embed0_embed1] at hd
      have heq : u = proj i y := (hDist_eq_zero u (proj i y)).mp (by omega)
      rw [heq, ← hy]
      exact hyA
    · left
      have hy : y = embed0 i (proj i y) := (embed0_proj_of_notMem hi).symm
      rw [hy, hDist_embed0_embed0] at hd
      exact ⟨proj i y, (mem_slice0_iff i A _).mpr (hy ▸ hyA), hd⟩
  · rintro (⟨v, hv, hd⟩ | hu1)
    · exact ⟨embed0 i v, (mem_slice0_iff i A v).mp hv, by rw [hDist_embed0_embed0]; exact hd⟩
    · exact ⟨embed1 i u, hu1, by rw [hDist_comm, hDist_embed0_embed1, hDist_self]⟩

private lemma slice1_B1 {n : ℕ} (i : Fin (n + 1)) (A : Finset (Vertex (n + 1))) :
    slice1 i (B1 A) = B1 (slice1 i A) ∪ slice0 i A := by
  ext u
  rw [mem_slice1_iff, mem_B1_iff, mem_union, mem_B1_iff, mem_slice0_iff]
  constructor
  · rintro ⟨y, hyA, hd⟩
    by_cases hi : i ∈ y
    · left
      have hy : y = embed1 i (proj i y) := (embed1_proj_of_mem hi).symm
      rw [hy, hDist_embed1_embed1] at hd
      exact ⟨proj i y, (mem_slice1_iff i A _).mpr (hy ▸ hyA), hd⟩
    · right
      have hy : y = embed0 i (proj i y) := (embed0_proj_of_notMem hi).symm
      rw [hy, hDist_embed0_embed1] at hd
      have heq : proj i y = u := (hDist_eq_zero (proj i y) u).mp (by omega)
      rw [← heq, ← hy]
      exact hyA
  · rintro (⟨v, hv, hd⟩ | hu0)
    · exact ⟨embed1 i v, (mem_slice1_iff i A v).mp hv, by rw [hDist_embed1_embed1]; exact hd⟩
    · exact ⟨embed0 i u, hu0, by rw [hDist_embed0_embed1, hDist_self]⟩

open Classical in
private noncomputable def compress {n : ℕ} (i : Fin (n + 1))
    (A : Finset (Vertex (n + 1))) : Finset (Vertex (n + 1)) :=
  (initial n (max (slice0 i A).card (slice1 i A).card)).image (embed0 i) ∪
    (initial n (min (slice0 i A).card (slice1 i A).card)).image (embed1 i)

private lemma card_slice_le_two_pow {n : ℕ} (S : Finset (Vertex n)) : S.card ≤ 2 ^ n := by
  rw [← card_vertex_univ n]
  exact card_le_univ S

private lemma card_compress {n : ℕ} (i : Fin (n + 1)) (A : Finset (Vertex (n + 1))) :
    (compress i A).card = A.card := by
  classical
  rw [card_eq_add_slices i (compress i A), card_eq_add_slices i A]
  unfold compress
  rw [slice0_union_embed, slice1_union_embed]
  have h0 := card_slice_le_two_pow (slice0 i A)
  have h1 := card_slice_le_two_pow (slice1 i A)
  rw [card_initial (max_le h0 h1), card_initial (le_trans (min_le_left _ _) h0)]
  omega

private lemma card_union_initial_eq_max (n a b : ℕ) (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n) :
    (initial n a ∪ initial n b).card = max a b := by
  by_cases hab : a ≤ b
  · rw [union_eq_right.mpr (initial_mono hab), card_initial hb, max_eq_right hab]
  · have hba : b ≤ a := by omega
    rw [union_eq_left.mpr (initial_mono hba), card_initial ha, max_eq_left hba]

private lemma card_B1_compress_le {n : ℕ}
    (ih : ∀ B : Finset (Vertex n), (B1 (initial n B.card)).card ≤ (B1 B).card)
    (i : Fin (n + 1)) (A : Finset (Vertex (n + 1))) :
    (B1 (compress i A)).card ≤ (B1 A).card := by
  classical
  set s0 := (slice0 i A).card
  set s1 := (slice1 i A).card
  set c0 := max s0 s1
  set c1 := min s0 s1
  have hs0 : s0 ≤ 2 ^ n := card_slice_le_two_pow (slice0 i A)
  have hs1 : s1 ≤ 2 ^ n := card_slice_le_two_pow (slice1 i A)
  have hc0 : c0 ≤ 2 ^ n := max_le hs0 hs1
  have hc1_le_c0 : c1 ≤ c0 := le_trans (min_le_left s0 s1) (le_max_left s0 s1)
  have h_sl0 : slice0 i (compress i A) = initial n c0 := slice0_union_embed i _ _
  have h_sl1 : slice1 i (compress i A) = initial n c1 := slice1_union_embed i _ _
  rw [card_eq_add_slices i (B1 (compress i A)), card_eq_add_slices i (B1 A),
    slice0_B1, slice1_B1, slice0_B1, slice1_B1, h_sl0, h_sl1]
  have hterm0 : (B1 (initial n c0) ∪ initial n c1).card = (B1 (initial n c0)).card := by
    rw [union_eq_left.mpr (subset_trans (initial_mono hc1_le_c0) (subset_B1 _))]
  have hterm1 : (B1 (initial n c1) ∪ initial n c0).card = max (B1 (initial n c1)).card c0 := by
    conv_lhs => rw [B1_initial_eq_initial n c1]
    exact card_union_initial_eq_max n _ c0 (card_slice_le_two_pow _) hc0
  rw [hterm0, hterm1]
  by_cases hle : s1 ≤ s0
  · have hc0_eq : c0 = s0 := max_eq_left hle
    have hc1_eq : c1 = s1 := min_eq_right hle
    rw [hc0_eq, hc1_eq]
    have hA0 : (B1 (initial n s0)).card ≤ (B1 (slice0 i A) ∪ slice1 i A).card :=
      le_trans (ih (slice0 i A)) (card_le_card subset_union_left)
    have hA1a : (B1 (initial n s1)).card ≤ (B1 (slice1 i A) ∪ slice0 i A).card :=
      le_trans (ih (slice1 i A)) (card_le_card subset_union_left)
    have hA1b : s0 ≤ (B1 (slice1 i A) ∪ slice0 i A).card :=
      card_le_card subset_union_right
    have hA1 : max (B1 (initial n s1)).card s0 ≤ (B1 (slice1 i A) ∪ slice0 i A).card :=
      max_le hA1a hA1b
    omega
  · have hlt : s0 ≤ s1 := by omega
    have hc0_eq : c0 = s1 := max_eq_right hlt
    have hc1_eq : c1 = s0 := min_eq_left hlt
    rw [hc0_eq, hc1_eq]
    have hA0 : (B1 (initial n s1)).card ≤ (B1 (slice1 i A) ∪ slice0 i A).card :=
      le_trans (ih (slice1 i A)) (card_le_card subset_union_left)
    have hA1a : (B1 (initial n s0)).card ≤ (B1 (slice0 i A) ∪ slice1 i A).card :=
      le_trans (ih (slice0 i A)) (card_le_card subset_union_left)
    have hA1b : s1 ≤ (B1 (slice0 i A) ∪ slice1 i A).card :=
      card_le_card subset_union_right
    have hA1 : max (B1 (initial n s0)).card s1 ≤ (B1 (slice0 i A) ∪ slice1 i A).card :=
      max_le hA1a hA1b
    omega

open Classical in
private noncomputable def weight {n : ℕ} (A : Finset (Vertex n)) : ℕ :=
  ∑ x ∈ A, rank x

private lemma sum_rank_initial_le {n : ℕ} (f : Vertex n → Vertex (n + 1))
    (hf : ∀ u v, sLT u v → sLT (f u) (f v)) (S : Finset (Vertex n)) :
    (∑ u ∈ initial n S.card, rank (f u) ≤ ∑ u ∈ S, rank (f u)) ∧
      (S ≠ initial n S.card → ∑ u ∈ initial n S.card, rank (f u) < ∑ u ∈ S, rank (f u)) := by
  classical
  set I := initial n S.card
  have hIcard : I.card = S.card := card_initial (card_slice_le_two_pow S)
  have hsplitI : ∑ u ∈ I, rank (f u) =
      (∑ u ∈ I ∩ S, rank (f u)) + ∑ u ∈ I \ S, rank (f u) := by
    have hun : I ∩ S ∪ I \ S = I := by ext u; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    have hdj : Disjoint (I ∩ S) (I \ S) :=
      disjoint_left.mpr fun u hu1 hu2 => (mem_sdiff.mp hu2).2 (mem_inter.mp hu1).2
    rw [← sum_union hdj, hun]
  have hsplitS : ∑ u ∈ S, rank (f u) =
      (∑ u ∈ I ∩ S, rank (f u)) + ∑ u ∈ S \ I, rank (f u) := by
    have hun : I ∩ S ∪ S \ I = S := by ext u; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    have hdj : Disjoint (I ∩ S) (S \ I) :=
      disjoint_left.mpr fun u hu1 hu2 => (mem_sdiff.mp hu2).2 (mem_inter.mp hu1).1
    rw [← sum_union hdj, hun]
  have hcard_diff : (I \ S).card = (S \ I).card := by
    have h1 := card_sdiff_add_card_inter I S
    have h2 := card_sdiff_add_card_inter S I
    rw [inter_comm] at h2
    omega
  by_cases hne : (S \ I).Nonempty
  · rcases exists_min_image (S \ I) (fun v => rank (f v)) hne with ⟨v0, hv0, hv0min⟩
    have hlt_all : ∀ u ∈ I \ S, rank (f u) + 1 ≤ rank (f v0) := by
      intro u hu
      have huI : rank u < S.card := mem_initial_iff.mp (mem_sdiff.mp hu).1
      have hvI : ¬ rank v0 < S.card := fun h => (mem_sdiff.mp hv0).2 (mem_initial_iff.mpr h)
      have huv : sLT u v0 := (rank_lt_rank_iff u v0).mp (by omega)
      have hfu : rank (f u) < rank (f v0) := rank_lt_rank_of_sLT (hf u v0 huv)
      omega
    have hsum_I : ∑ u ∈ I \ S, (rank (f u) + 1) ≤ ∑ _u ∈ I \ S, rank (f v0) :=
      sum_le_sum hlt_all
    rw [sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one] at hsum_I
    have hsum_S : ∑ _v ∈ S \ I, rank (f v0) ≤ ∑ v ∈ S \ I, rank (f v) :=
      sum_le_sum (fun v hv => hv0min v hv)
    rw [sum_const, smul_eq_mul] at hsum_S
    rw [hcard_diff] at hsum_I
    have hpos : 0 < (S \ I).card := card_pos.mpr hne
    have hstrict : ∑ u ∈ I, rank (f u) < ∑ u ∈ S, rank (f u) := by omega
    exact ⟨le_of_lt hstrict, fun _ => hstrict⟩
  · rw [not_nonempty_iff_eq_empty] at hne
    have hne' : I \ S = ∅ := card_eq_zero.mp (by rw [hcard_diff, hne]; simp)
    have hEq : S = I := by
      rw [sdiff_eq_empty_iff_subset] at hne hne'
      exact Subset.antisymm hne hne'
    rw [hEq]
    exact ⟨le_rfl, fun h => absurd rfl h⟩

private lemma weight_compress_lt {n : ℕ} (i : Fin (n + 1)) (A : Finset (Vertex (n + 1)))
    (hne : compress i A ≠ A) : weight (compress i A) < weight A := by
  classical
  set S0 := slice0 i A
  set S1 := slice1 i A
  have hwt : ∀ B : Finset (Vertex (n + 1)),
      weight B = (∑ u ∈ slice0 i B, rank (embed0 i u)) + ∑ u ∈ slice1 i B, rank (embed1 i u) := by
    intro B
    unfold weight
    conv_lhs => rw [eq_union_slices i B]
    rw [sum_union (disjoint_image_embed i _ _),
      sum_image (fun a _ b _ h => embed0_injective i h),
      sum_image (fun a _ b _ h => embed1_injective i h)]
  have hwtA : weight A = (∑ u ∈ S0, rank (embed0 i u)) + ∑ u ∈ S1, rank (embed1 i u) := hwt A
  have hwtC := hwt (compress i A)
  have hsl0 : slice0 i (compress i A) = initial n (max S0.card S1.card) :=
    slice0_union_embed i _ _
  have hsl1 : slice1 i (compress i A) = initial n (min S0.card S1.card) :=
    slice1_union_embed i _ _
  rw [hsl0, hsl1] at hwtC
  have h0 := sum_rank_initial_le (embed0 i) (fun u v h => (sLT_embed0_iff i u v).mpr h) S0
  have h1 := sum_rank_initial_le (embed1 i) (fun u v h => (sLT_embed1_iff i u v).mpr h) S1
  by_cases hle : S1.card ≤ S0.card
  · rw [max_eq_left hle, min_eq_right hle] at hwtC
    by_cases h0eq : S0 = initial n S0.card
    · by_cases h1eq : S1 = initial n S1.card
      · exfalso
        apply hne
        conv_rhs => rw [eq_union_slices i A]
        unfold compress
        change (initial n (max S0.card S1.card)).image (embed0 i) ∪
            (initial n (min S0.card S1.card)).image (embed1 i) =
          S0.image (embed0 i) ∪ S1.image (embed1 i)
        rw [max_eq_left hle, min_eq_right hle, ← h0eq, ← h1eq]
      · have := h1.2 h1eq; omega
    · have := h0.2 h0eq; omega
  · have hlt : S0.card < S1.card := by omega
    rw [max_eq_right (le_of_lt hlt), min_eq_left (le_of_lt hlt)] at hwtC
    set I0 := initial n S0.card
    set I1 := initial n S1.card
    have hsub : I0 ⊆ I1 := initial_mono (le_of_lt hlt)
    set D := I1 \ I0
    have hDne : D.Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hsub,
        card_initial (card_slice_le_two_pow S1), card_initial (card_slice_le_two_pow S0)]
      omega
    have hD_lt : ∀ u ∈ D, rank (embed0 i u) < rank (embed1 i u) := by
      intro u _
      apply rank_lt_rank_of_sLT
      rw [sLT_iff, card_embed0, card_embed1]
      exact Or.inl (Nat.lt_succ_self _)
    have hsumD : ∑ u ∈ D, rank (embed0 i u) < ∑ u ∈ D, rank (embed1 i u) :=
      sum_lt_sum_of_nonempty hDne hD_lt
    have hI1_0 : ∑ u ∈ I1, rank (embed0 i u) =
        (∑ u ∈ I0, rank (embed0 i u)) + ∑ u ∈ D, rank (embed0 i u) := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hsub]
    have hI1_1 : ∑ u ∈ I1, rank (embed1 i u) =
        (∑ u ∈ I0, rank (embed1 i u)) + ∑ u ∈ D, rank (embed1 i u) := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hsub]
    omega

private lemma exists_fully_compressed {n : ℕ}
    (ih : ∀ B : Finset (Vertex n), (B1 (initial n B.card)).card ≤ (B1 B).card)
    (A : Finset (Vertex (n + 1))) :
    ∃ A' : Finset (Vertex (n + 1)),
      A'.card = A.card ∧ (B1 A').card ≤ (B1 A).card ∧ ∀ i : Fin (n + 1), compress i A' = A' := by
  classical
  suffices ∀ w : ℕ, ∀ A : Finset (Vertex (n + 1)), weight A ≤ w →
      ∃ A' : Finset (Vertex (n + 1)),
        A'.card = A.card ∧ (B1 A').card ≤ (B1 A).card ∧ ∀ i : Fin (n + 1), compress i A' = A' by
    exact this (weight A) A le_rfl
  intro w
  induction w with
  | zero =>
    intro A hA
    refine ⟨A, rfl, le_rfl, fun i => ?_⟩
    by_contra hne
    have := weight_compress_lt i A hne
    omega
  | succ w ihw =>
    intro A hA
    by_cases hcomp : ∀ i : Fin (n + 1), compress i A = A
    · exact ⟨A, rfl, le_rfl, hcomp⟩
    · push Not at hcomp
      rcases hcomp with ⟨i, hi⟩
      have hw : weight (compress i A) ≤ w := by
        have := weight_compress_lt i A hi
        omega
      rcases ihw (compress i A) hw with ⟨A', hcard, hB1, hfc⟩
      exact ⟨A', hcard.trans (card_compress i A),
        le_trans hB1 (card_B1_compress_le ih i A), hfc⟩

private lemma same_slice_downClosed {n : ℕ} {i : Fin (n + 1)} {A : Finset (Vertex (n + 1))}
    (hcomp : compress i A = A) {u v : Vertex (n + 1)}
    (huv : sLT u v) (hv : v ∈ A) (hsame : i ∈ u ↔ i ∈ v) : u ∈ A := by
  classical
  have hsl0 : slice0 i A = initial n (max (slice0 i A).card (slice1 i A).card) := by
    conv_lhs => rw [← hcomp]
    exact slice0_union_embed i _ _
  have hsl1 : slice1 i A = initial n (min (slice0 i A).card (slice1 i A).card) := by
    conv_lhs => rw [← hcomp]
    exact slice1_union_embed i _ _
  by_cases hi : i ∈ v
  · have hiu : i ∈ u := hsame.mpr hi
    have hu_eq : embed1 i (proj i u) = u := embed1_proj_of_mem hiu
    have hv_eq : embed1 i (proj i v) = v := embed1_proj_of_mem hi
    have hlt_p : sLT (proj i u) (proj i v) :=
      (sLT_embed1_iff i _ _).mp (by rwa [hu_eq, hv_eq])
    have hpv : proj i v ∈ slice1 i A := (mem_slice1_iff i A _).mpr (by rwa [hv_eq])
    rw [hsl1] at hpv
    have hpu : proj i u ∈ slice1 i A := by rw [hsl1]; exact initial_downClosed hlt_p hpv
    rw [← hu_eq]
    exact (mem_slice1_iff i A _).mp hpu
  · have hiu : i ∉ u := fun h => hi (hsame.mp h)
    have hu_eq : embed0 i (proj i u) = u := embed0_proj_of_notMem hiu
    have hv_eq : embed0 i (proj i v) = v := embed0_proj_of_notMem hi
    have hlt_p : sLT (proj i u) (proj i v) :=
      (sLT_embed0_iff i _ _).mp (by rwa [hu_eq, hv_eq])
    have hpv : proj i v ∈ slice0 i A := (mem_slice0_iff i A _).mpr (by rwa [hv_eq])
    rw [hsl0] at hpv
    have hpu : proj i u ∈ slice0 i A := by rw [hsl0]; exact initial_downClosed hlt_p hpv
    rw [← hu_eq]
    exact (mem_slice0_iff i A _).mp hpu

private lemma card_B1_initial_le_of_fully_compressed {n : ℕ} (A : Finset (Vertex (n + 1)))
    (hcomp : ∀ i : Fin (n + 1), compress i A = A) :
    (B1 (initial (n + 1) A.card)).card ≤ (B1 A).card := by
  classical
  by_cases hdown : ∀ u v : Vertex (n + 1), sLT u v → v ∈ A → u ∈ A
  · rw [← eq_initial_of_downClosed A hdown]
  · push Not at hdown
    rcases hdown with ⟨u0, v0, huv0, hv0A, hu0nA⟩
    have hcomp_ne : (Finset.univ \ A).Nonempty := ⟨u0, mem_sdiff.mpr ⟨mem_univ _, hu0nA⟩⟩
    have hAne : A.Nonempty := ⟨v0, hv0A⟩
    rcases exists_min_image (Finset.univ \ A) rank hcomp_ne with ⟨x, hx_sdiff, hx_min⟩
    rcases exists_max_image A rank hAne with ⟨y, hyA, hy_max⟩
    have hxnA : x ∉ A := (mem_sdiff.mp hx_sdiff).2
    have hlt_below : ∀ z, sLT z x → z ∈ A := by
      intro z hzx
      by_contra hznA
      have hle := hx_min z (mem_sdiff.mpr ⟨mem_univ _, hznA⟩)
      have hlt := rank_lt_rank_of_sLT hzx
      omega
    have hlt_above : ∀ z, sLT y z → z ∉ A := by
      intro z hyz hzA
      have hle := hy_max z hzA
      have hlt := rank_lt_rank_of_sLT hyz
      omega
    have hxy : sLT x y := by
      have h1 : rank x ≤ rank u0 := hx_min u0 (mem_sdiff.mpr ⟨mem_univ _, hu0nA⟩)
      have h2 : rank u0 < rank v0 := rank_lt_rank_of_sLT huv0
      have h3 : rank v0 ≤ rank y := hy_max v0 hv0A
      exact (rank_lt_rank_iff x y).mp (by omega)
    have hy_eq : y = xᶜ := by
      ext i
      rw [mem_compl]
      constructor
      · intro hiy hix
        exact hxnA (same_slice_downClosed (hcomp i) hxy hyA ⟨fun _ => hiy, fun _ => hix⟩)
      · intro hnix
        by_contra hniy
        exact hxnA (same_slice_downClosed (hcomp i) hxy hyA ⟨fun h => absurd h hnix, fun h => absurd h hniy⟩)
    have hno_between : ∀ w : Vertex (n + 1), ¬ (sLT x w ∧ sLT w y) := by
      rintro w ⟨hxw, hwy⟩
      by_cases hwA : w ∈ A
      · have hne : w ≠ y := fun h => sLT_irrefl y (h ▸ hwy)
        have hex : ∃ i : Fin (n + 1), i ∈ x ↔ i ∈ w := by
          by_contra hall
          push Not at hall
          apply hne
          rw [hy_eq]
          ext i
          rw [mem_compl]
          have := hall i
          tauto
        rcases hex with ⟨i, hi⟩
        exact hxnA (same_slice_downClosed (hcomp i) hxw hwA hi)
      · have hne : w ≠ x := fun h => sLT_irrefl x (h ▸ hxw)
        have hex : ∃ i : Fin (n + 1), i ∈ w ↔ i ∈ y := by
          by_contra hall
          push Not at hall
          apply hne
          ext i
          have := hall i
          have hiy : i ∈ y ↔ i ∉ x := by rw [hy_eq, mem_compl]
          tauto
        rcases hex with ⟨i, hi⟩
        exact hwA (same_slice_downClosed (hcomp i) hwy hyA hi)
    have hrank_succ : rank y = rank x + 1 := by
      have hlt : rank x < rank y := rank_lt_rank_of_sLT hxy
      by_contra hne
      have hlt2 : rank x + 1 < rank y := by omega
      rcases exists_rank_eq (lt_trans hlt2 (rank_lt_two_pow y)) with ⟨w, hw⟩
      exact hno_between w ⟨(rank_lt_rank_iff x w).mp (by omega), (rank_lt_rank_iff w y).mp (by omega)⟩
    have hrank_sum := rank_add_rank_compl x
    rw [← hy_eq] at hrank_sum
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hpow2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
    have hrx : rank x = 2 ^ n - 1 := by omega
    have hry : rank y = 2 ^ n := by omega
    set I := initial (n + 1) (2 ^ n)
    have hA_eq : A = insert y (I.erase x) := by
      ext z
      simp only [mem_insert, mem_erase, mem_initial_iff, I]
      constructor
      · intro hzA
        by_cases hzy : z = y
        · exact Or.inl hzy
        · right
          have hle : rank z ≤ rank y := hy_max z hzA
          have hne_rk : rank z ≠ rank y := fun h => hzy (rank_injective h)
          have hzx : z ≠ x := fun h => hxnA (h ▸ hzA)
          exact ⟨hzx, by omega⟩
      · rintro (rfl | ⟨hzx, hrz⟩)
        · exact hyA
        · have hne_rk : rank z ≠ rank x := fun h => hzx (rank_injective h)
          exact hlt_below z ((rank_lt_rank_iff z x).mp (by omega))
    have hI_card : I.card = 2 ^ n := card_initial (by omega)
    have hxI : x ∈ I := mem_initial_iff.mpr (by omega)
    have hyI : y ∉ I := by rw [mem_initial_iff]; omega
    have hA_card : A.card = 2 ^ n := by
      rw [hA_eq, card_insert_of_notMem (fun h => hyI (mem_erase.mp h).2),
        card_erase_of_mem hxI, hI_card]
      omega
    rw [hA_card]
    -- Show B1 I ⊆ B1 A
    apply card_le_card
    by_cases hn0 : n = 0
    · subst hn0
      intro z _
      refine mem_B1_iff.mpr ⟨y, hyA, ?_⟩
      exact hDist_le_n y z
    · by_cases hn1 : n = 1
      · subst hn1
        have hrx' : rank x = 1 := by omega
        have hry' : rank y = 2 := by omega
        have hemp_rk : rank (∅ : Vertex 2) = 0 := by
          classical
          unfold rank
          rw [card_eq_zero, filter_eq_empty_iff]
          intro z _
          rw [sLT_iff]
          rintro (hlt | ⟨heq, hbc⟩)
          · simp at hlt
          · rw [card_empty, card_eq_zero] at heq
            subst heq
            omega
        have hempA : (∅ : Vertex 2) ∈ A :=
          hlt_below ∅ ((rank_lt_rank_iff ∅ x).mp (by omega))
        have hx_ne : x ≠ ∅ := fun h => by rw [h, hemp_rk] at hrx'; omega
        have hy_ne : y ≠ ∅ := fun h => by rw [h, hemp_rk] at hry'; omega
        have hx_card : x.card = 1 := by
          have h1 : 0 < x.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hx_ne)
          have h2 : 0 < y.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hy_ne)
          have h3 : y.card = 2 - x.card := by rw [hy_eq, card_compl_vertex]
          have h4 := card_le_n x
          omega
        intro z _
        by_cases hzc : z.card ≤ 1
        · refine mem_B1_iff.mpr ⟨∅, hempA, ?_⟩
          have hsd : symmDiff (∅ : Vertex 2) z = z := by ext k; simp [mem_symmDiff]
          have : hDist (∅ : Vertex 2) z = z.card := by unfold hDist; rw [hsd]
          omega
        · have hz2 : z.card = 2 := by have := card_le_n z; omega
          have hzu : z = Finset.univ := eq_univ_of_card z (by simpa [Fintype.card_fin] using hz2)
          refine mem_B1_iff.mpr ⟨y, hyA, ?_⟩
          have hsd : symmDiff y Finset.univ = yᶜ := by
            ext k; simp [mem_symmDiff, mem_compl]
          rw [hzu]
          unfold hDist
          rw [hsd, hy_eq, compl_compl, hx_card]
      · have hn2 : 2 ≤ n := by omega
        -- Prove 0 ∈ x when n ≥ 2 (dim ≥ 3)
        have h0x : (0 : Fin (n + 1)) ∈ x := by
          by_contra h0nx
          have hemp_rk : rank (∅ : Vertex (n + 1)) = 0 := by
            classical
            unfold rank
            rw [card_eq_zero, filter_eq_empty_iff]
            intro z _
            rw [sLT_iff]
            rintro (hlt | ⟨heq, hbc⟩)
            · simp at hlt
            · rw [card_empty, card_eq_zero] at heq
              subst heq
              omega
          have h2n4 : 4 ≤ 2 ^ n := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn2
          have hx_ne : x.Nonempty := by
            rw [nonempty_iff_ne_empty]
            intro h
            rw [h, hemp_rk] at hrx
            omega
          set k := x.min' hx_ne
          have hkx : k ∈ x := min'_mem x hx_ne
          have hk0 : (0 : Fin (n + 1)) < k := by
            have hne : k ≠ 0 := fun h => h0nx (h ▸ hkx)
            exact Fin.pos_of_ne_zero hne
          set u := insert (0 : Fin (n + 1)) (x.erase k)
          have h0n_xk : (0 : Fin (n + 1)) ∉ x.erase k := fun h => h0nx (mem_erase.mp h).2
          have hu_card : u.card = x.card := by
            rw [card_insert_of_notMem h0n_xk, card_erase_of_mem hkx]
            have := card_pos.mpr hx_ne
            omega
          have hu_bc : binaryCode u < binaryCode x := by
            have h1 : binaryCode u = 1 + binaryCode (x.erase k) := by
              unfold binaryCode u
              rw [sum_insert h0n_xk]
              simp
            have h2 : binaryCode x = 2 ^ (k : ℕ) + binaryCode (x.erase k) := by
              unfold binaryCode
              exact (add_sum_erase x (fun j : Fin (n + 1) => 2 ^ (j : ℕ)) hkx).symm
            have hpowk : 2 ≤ 2 ^ (k : ℕ) := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ (k : ℕ) := Nat.pow_le_pow_right (by norm_num) hk0
            omega
          have hxu : sLT x u := (sLT_iff x u).mpr (Or.inr ⟨hu_card.symm, hu_bc⟩)
          have huy : sLT u y := by
            have hxy' := (sLT_iff x y).mp hxy
            rcases hxy' with hcard_lt | ⟨hcard_eq, hbc_lt⟩
            · exact (sLT_iff u y).mpr (Or.inl (by omega))
            · have hycard : y.card = n + 1 - x.card := by rw [hy_eq, card_compl_vertex]
              have hxle := card_le_n x
              have hx_ge2 : 2 ≤ x.card := by omega
              set L : Fin (n + 1) := Fin.last n
              have hLx : L ∈ x := by
                by_contra hLnx
                have hLy : L ∈ y := by rw [hy_eq, mem_compl]; exact hLnx
                have hx_lt : binaryCode x < 2 ^ n := by
                  apply binaryCode_lt_pow_of_lt
                  intro j hj
                  have hne : j ≠ L := fun h => hLnx (h ▸ hj)
                  have hjlt : (j : ℕ) < n + 1 := j.isLt
                  have hne' : (j : ℕ) ≠ n := fun h => hne (Fin.ext h)
                  omega
                have hy_ge : 2 ^ n ≤ binaryCode y := by
                  unfold binaryCode
                  have := single_le_sum (f := fun j : Fin (n + 1) => 2 ^ (j : ℕ))
                    (fun _ _ => Nat.zero_le _) hLy
                  simpa [L] using this
                omega
              have hk_ne_L : k ≠ L := by
                intro hkL
                have hsub : x ⊆ {L} := by
                  intro j hj
                  rw [mem_singleton]
                  have hle : L ≤ j := hkL ▸ min'_le x j hj
                  exact Fin.le_antisymm (Fin.le_last j) hle
                have := card_le_card hsub
                simp at this
                omega
              have hLu : L ∈ u := mem_insert_of_mem (mem_erase.mpr ⟨hk_ne_L.symm, hLx⟩)
              have hu_ge : 2 ^ n ≤ binaryCode u := by
                unfold binaryCode
                have := single_le_sum (f := fun j : Fin (n + 1) => 2 ^ (j : ℕ))
                  (fun _ _ => Nat.zero_le _) hLu
                simpa [L] using this
              have hLny : L ∉ y := by rw [hy_eq, mem_compl]; exact not_not.mpr hLx
              have hy_lt : binaryCode y < 2 ^ n := by
                apply binaryCode_lt_pow_of_lt
                intro j hj
                have hne : j ≠ L := fun h => hLny (h ▸ hj)
                have hjlt : (j : ℕ) < n + 1 := j.isLt
                have hne' : (j : ℕ) ≠ n := fun h => hne (Fin.ext h)
                omega
              exact (sLT_iff u y).mpr (Or.inr ⟨by omega, by omega⟩)
          exact hno_between u ⟨hxu, huy⟩
        -- Now prove B1 I ⊆ B1 A using 0 ∈ x
        intro z hz
        rcases mem_B1_iff.mp hz with ⟨w, hwI, hdwz⟩
        by_cases hwx : w = x
        · subst hwx
          rcases (hDist_le_one_iff w z).mp hdwz with rfl | ⟨j, hjw, rfl⟩ | ⟨j, hjw, rfl⟩
          · have he0 : w.erase 0 ∈ A :=
              hlt_below (w.erase 0) ((sLT_iff _ _).mpr (Or.inl (card_erase_lt_of_mem h0x)))
            exact mem_B1_iff.mpr ⟨w.erase 0, he0, by rw [hDist_comm, hDist_erase_self w 0 h0x]⟩
          · set q := insert j (w.erase 0)
            have hj_ne0 : j ≠ 0 := fun h => hjw (h ▸ h0x)
            have hj_pos : 0 < (j : ℕ) := Fin.pos_of_ne_zero hj_ne0
            have hjn_w0 : j ∉ w.erase 0 := fun h => hjw (mem_erase.mp h).2
            have hq_card : q.card = w.card := by
              rw [card_insert_of_notMem hjn_w0, card_erase_of_mem h0x]
              have := card_pos.mpr ⟨0, h0x⟩
              omega
            have hq_bc : binaryCode w < binaryCode q := by
              have h1 : binaryCode q = 2 ^ (j : ℕ) + binaryCode (w.erase 0) := by
                unfold binaryCode q
                exact sum_insert hjn_w0
              have h2 : binaryCode w = 1 + binaryCode (w.erase 0) := by
                unfold binaryCode
                rw [← add_sum_erase w (fun t : Fin (n + 1) => 2 ^ (t : ℕ)) h0x]
                simp
              have hpowj : 2 ≤ 2 ^ (j : ℕ) := by
                calc 2 = 2 ^ 1 := by norm_num
                  _ ≤ 2 ^ (j : ℕ) := Nat.pow_le_pow_right (by norm_num) hj_pos
              omega
            have hqA : q ∈ A :=
              hlt_below q ((sLT_iff q w).mpr (Or.inr ⟨hq_card, hq_bc⟩))
            have h0nq : (0 : Fin (n + 1)) ∉ q := by
              simp [q, hj_ne0.symm]
            have hqz : insert 0 q = insert j w := by
              ext t
              simp only [q, mem_insert, mem_erase]
              by_cases ht0 : t = 0
              · subst ht0; simp [h0x]
              · simp [ht0]
            exact mem_B1_iff.mpr ⟨q, hqA, by rw [← hqz, hDist_insert_self q 0 h0nq]⟩
          · have hzA : w.erase j ∈ A :=
              hlt_below (w.erase j) ((sLT_iff _ _).mpr (Or.inl (card_erase_lt_of_mem hjw)))
            exact subset_B1 A hzA
        · have hwA : w ∈ A := by
            rw [hA_eq]
            exact mem_insert_of_mem (mem_erase.mpr ⟨hwx, hwI⟩)
          exact mem_B1_iff.mpr ⟨w, hwA, hdwz⟩

private lemma harper_B1 (n : ℕ) :
    ∀ A : Finset (Vertex n), (B1 (initial n A.card)).card ≤ (B1 A).card := by
  induction n with
  | zero =>
    intro A
    have hdown : ∀ x y : Vertex 0, sLT x y → y ∈ A → x ∈ A := by
      intro x y hxy _
      have hxy_eq : x = y := Subsingleton.elim x y
      exact absurd (hxy_eq ▸ hxy) (sLT_irrefl y)
    rw [← eq_initial_of_downClosed A hdown]
  | succ n ih =>
    intro A
    rcases exists_fully_compressed ih A with ⟨A', hcard, hB1, hcomp⟩
    calc (B1 (initial (n + 1) A.card)).card
        = (B1 (initial (n + 1) A'.card)).card := by rw [hcard]
      _ ≤ (B1 A').card := card_B1_initial_le_of_fully_compressed A' hcomp
      _ ≤ (B1 A).card := hB1

private lemma harper_Br (n r : ℕ) :
    ∀ A : Finset (Vertex n), (Br r (initial n A.card)).card ≤ (Br r A).card := by
  induction r with
  | zero =>
    intro A
    rw [Br_zero, Br_zero, card_initial (card_slice_le_two_pow A)]
  | succ r ih =>
    intro A
    rw [Br_succ, Br_succ]
    have hle : (Br r (initial n A.card)).card ≤ (Br r A).card := ih A
    have heq : Br r (initial n A.card) = initial n (Br r (initial n A.card)).card :=
      eq_initial_of_downClosed _ (Br_initial_downClosed n r A.card)
    calc (B1 (Br r (initial n A.card))).card
        = (B1 (initial n (Br r (initial n A.card)).card)).card := by conv_lhs => rw [heq]
      _ ≤ (B1 (initial n (Br r A).card)).card := card_le_card (B1_mono (initial_mono hle))
      _ ≤ (B1 (Br r A)).card := harper_B1 n (Br r A)

/-! ### Part 5: Main theorem via antipodal duality -/

private lemma card_commonOutside_eq {n k r : ℕ} (hkr : r + k + 1 = n)
    (G : Finset (Vertex n)) :
    (Finset.univ.filter (fun x : Vertex n => ∀ y ∈ G, hDist y x ≤ k)).card =
      2 ^ n - (Br r G).card := by
  classical
  set C := Finset.univ.filter (fun x : Vertex n => ∀ y ∈ G, hDist y x ≤ k)
  have hC_eq : C = (Finset.univ \ Br r G).image (fun x : Vertex n => xᶜ) := by
    ext x
    simp only [C, mem_filter, mem_univ, true_and, mem_image, mem_sdiff, mem_Br_iff]
    constructor
    · intro hx
      refine ⟨xᶜ, ?_, compl_compl x⟩
      rintro ⟨y, hyG, hdy⟩
      have h1 := hx y hyG
      have h2 := hDist_compl_right y x
      have h3 := hDist_le_n y x
      omega
    · rintro ⟨z, hz, rfl⟩ y hyG
      by_contra hgt
      apply hz
      refine ⟨y, hyG, ?_⟩
      have h2 := hDist_compl_right y z
      have h3 := hDist_le_n y z
      have h4 : hDist y zᶜ = n - hDist y z := h2
      omega
  rw [hC_eq, card_image_of_injective _ (fun a b hab => by simpa using congrArg compl hab),
    card_sdiff_of_subset (subset_univ _), card_vertex_univ]

private lemma main_proof : ∀ (n k l : ℕ), 2 ≤ l → l ≤ 2 ^ (n - 1) → ∀ F : Finset (Vertex n),
    F.card = l → admissible k F →
    (initial n l).card = l ∧ admissible k (initial n l) ∧
      (commonOutside k F).card ≤ (commonOutside k (initial n l)).card := by
  intro n k l hl2 hln F hFcard hFadm
  have hl_le : l ≤ 2 ^ n :=
    le_trans hln (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n 1))
  have hIcard : (initial n l).card = l := card_initial hl_le
  refine ⟨hIcard, ?_⟩
  by_cases hn1 : n ≤ 1
  · have hsub : n - 1 = 0 := by omega
    rw [hsub] at hln
    norm_num at hln
    omega
  by_cases hk0 : k = 0
  · subst hk0
    have hcard1 : F.card ≤ 1 := by
      rw [card_le_one]
      intro x hx y hy
      exact (hDist_eq_zero x y).mp (Nat.le_zero.mp (hFadm x hx y hy))
    omega
  by_cases hkn : n ≤ k
  · have hadmI : admissible k (initial n l) :=
      fun x _ y _ => le_trans (hDist_le_n x y) hkn
    have hco : ∀ G : Finset (Vertex n), commonOutside k G = Finset.univ \ G := by
      intro G
      classical
      unfold commonOutside
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and, iff_true]
      intro y _
      exact le_trans (hDist_le_n y x) hkn
    refine ⟨hadmI, ?_⟩
    rw [hco F, hco (initial n l), card_sdiff_of_subset (subset_univ _),
      card_sdiff_of_subset (subset_univ _), hFcard, hIcard]
  · have hkn_lt : k < n := by omega
    set r := n - 1 - k
    have hkr : r + k + 1 = n := by omega
    have hsub_F : F ⊆ Finset.univ.filter (fun x : Vertex n => ∀ y ∈ F, hDist y x ≤ k) := by
      intro x hx
      simp only [mem_filter, mem_univ, true_and]
      intro y hy
      exact hFadm y hy x hx
    have hCF : (Finset.univ.filter (fun x : Vertex n => ∀ y ∈ F, hDist y x ≤ k)).card =
        2 ^ n - (Br r F).card := card_commonOutside_eq hkr F
    have hCI : (Finset.univ.filter (fun x : Vertex n => ∀ y ∈ initial n l, hDist y x ≤ k)).card =
        2 ^ n - (Br r (initial n l)).card := card_commonOutside_eq hkr (initial n l)
    have hBrF_le : (Br r F).card ≤ 2 ^ n - l := by
      have h1 : F.card ≤ 2 ^ n - (Br r F).card := by
        rw [← hCF]
        exact card_le_card hsub_F
      have h2 : (Br r F).card ≤ 2 ^ n := card_slice_le_two_pow _
      omega
    have hharper : (Br r (initial n l)).card ≤ (Br r F).card := by
      rw [← hFcard]
      exact harper_Br n r F
    have hBrI_sub : Br r (initial n l) ⊆ initial n (2 ^ n - l) := by
      rw [eq_initial_of_downClosed _ (Br_initial_downClosed n r l)]
      exact initial_mono (le_trans hharper hBrF_le)
    have hsub_I : initial n l ⊆
        Finset.univ.filter (fun x : Vertex n => ∀ y ∈ initial n l, hDist y x ≤ k) := by
      intro x hxI
      simp only [mem_filter, mem_univ, true_and]
      intro y hyI
      have hxc : xᶜ ∉ initial n (2 ^ n - l) := fun h => ((mem_initial_compl_iff hl_le x).mp h) hxI
      have hxc_not_Br : xᶜ ∉ Br r (initial n l) := fun h => hxc (hBrI_sub h)
      by_contra hgt
      apply hxc_not_Br
      refine mem_Br_iff.mpr ⟨y, hyI, ?_⟩
      have h2 := hDist_compl_right y x
      have h3 := hDist_le_n y x
      omega
    have hadmI : admissible k (initial n l) := by
      intro x hx y hy
      exact (mem_filter.mp (hsub_I hy)).2 x hx
    refine ⟨hadmI, ?_⟩
    classical
    unfold commonOutside
    rw [card_sdiff_of_subset hsub_F, card_sdiff_of_subset hsub_I, hCF, hCI, hFcard, hIcard]
    omega

end MO219466Proof

theorem OMA.solution : type_of% @OMA.S_mo_219466.main :=
  MO219466Proof.main_proof
