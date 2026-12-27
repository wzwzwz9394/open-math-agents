import OMAStatements.S_mo_114515

open Set
open scoped ENat BigOperators
open OMA.S_mo_114515

variable {d : ℕ}

private theorem smul_injective (p : ℤ) (hp : p ≠ 0) :
    Function.Injective (fun x : ZVec d => p • x) := by
  intro x y he
  ext i
  have h := congrFun he i
  change p * x i = p * y i at h
  exact mul_left_cancel₀ hp h

private theorem smul_divisible (p : ℤ) (x : ZVec d) : Divisible p (p • x) := by
  intro i
  exact dvd_mul_right p (x i)

private theorem divisible_iff_smul (p : ℤ) (x : ZVec d) :
    Divisible p x ↔ ∃ y : ZVec d, x = p • y := by
  constructor
  · intro hx
    choose y hy using hx
    exact ⟨y, funext hy⟩
  · rintro ⟨y,rfl⟩
    exact smul_divisible _ _

private theorem square_smul (Q : QuadraticForm ℤ (ZVec d)) (p : ℤ) (x : ZVec d) :
    Q (p • x) = p^2 * Q x := by rw [Q.map_smul, pow_two, smul_eq_mul]

private theorem two_terms (Q : QuadraticForm ℤ (ZVec d)) (p a : ℤ) (y v : ZVec d) :
    Q (p • y + a • v) =
      p^2 * Q y + a^2 * Q v + p*a*QuadraticMap.polar Q y v := by
  rw [QuadraticMap.map_add (Q : ZVec d → ℤ), square_smul, square_smul, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_right, smul_eq_mul, smul_eq_mul]
  ring

private theorem scalar_divisible_of_sum (p a : ℤ) (hp : Prime p) (v y : ZVec d)
    (hv : ¬ Divisible p v) (hs : Divisible p (p • y + a • v)) : p ∣ a := by
  by_contra hpa
  apply hv
  intro i
  have hh : p ∣ (p * y i + a * v i) := hs i
  have hh' : p ∣ a * v i := by
    simpa using dvd_sub hh (dvd_mul_right p (y i))
  exact (hp.dvd_mul.mp hh').resolve_left hpa

private theorem polar_div_of_nonline (Q : QuadraticForm ℤ (ZVec d)) (p a n : ℤ)
    (hp : Prime p) (hpa : ¬p ∣ a) (y v : ZVec d)
    (hv : p^2 ∣ Q v) (hs : Q (p • y + a • v) = p^2*n) :
    p ∣ QuadraticMap.polar Q y v := by
  obtain ⟨b,hb⟩ := hv
  rw [two_terms, hb] at hs
  have he : p * (a * QuadraticMap.polar Q y v) =
      p * (p * (n - Q y - a^2*b)) := by linear_combination hs
  have hm : p ∣ a * QuadraticMap.polar Q y v :=
    ⟨_, mul_left_cancel₀ hp.ne_zero he⟩
  exact (hp.dvd_mul.mp hm).resolve_left hpa

private theorem hypershell_of_divisible (Q : QuadraticForm ℤ (ZVec d)) (p n : ℤ)
    (hp : Prime p) (v : ZVec d) (hv : ¬ Divisible p v) (hvQ : p^2 ∣ Q v)
    (x : ZVec d) (hx : x ∈ NeighborShell Q p v n) (hxD : Divisible p x) :
    x ∈ (fun y => p • y) '' Hypershell Q p v n := by
  obtain ⟨hq,a,y,hxy,hy⟩ := hx
  obtain ⟨b,hb⟩ := scalar_divisible_of_sum p a hp v y hv (hxy ▸ hxD)
  have hx' : x = p • (y+b • v) := by rw [hxy, hb, smul_add, smul_smul]
  refine ⟨y+b • v, ⟨?_,?_⟩,hx'.symm⟩
  · rw [hx', square_smul] at hq
    exact mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero) hq
  · rw [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_self]
    have hv' : p ∣ Q v := by
      obtain ⟨c,hc⟩ := hvQ
      exact ⟨p*c, by rw [hc]; ring⟩
    obtain ⟨c,hc⟩ := hv'
    refine dvd_add hy ⟨b*(2*c),?_⟩
    rw [hc]
    simp only [two_smul, smul_eq_mul]
    ring

private theorem coefficient (Q : QuadraticForm ℤ (ZVec d)) (p n : ℤ) (v : ZVec d)
    (hp : Prime p) (hv : ¬ Divisible p v) (hvQ : p^2 ∣ Q v) :
    (NeighborShell Q p v n).encard =
      (Hypershell Q p v n).encard + (LineShell Q p v n).encard := by
  let A := (fun y : ZVec d => p • y) '' Hypershell Q p v n
  let B := LineShell Q p v n
  have he : NeighborShell Q p v n = A ∪ B := by
    ext x
    change x ∈ NeighborShell Q p v n ↔ x ∈ A ∨ x ∈ B
    constructor
    · intro hx
      by_cases hD : Divisible p x
      · exact Or.inl (hypershell_of_divisible Q p n hp v hv hvQ x hx hD)
      · obtain ⟨hq,a,y,hx',_⟩ := hx
        exact Or.inr ⟨hq,hD,a,y,hx'⟩
    · rintro (⟨y,hy,rfl⟩ | ⟨hq,hD,a,y,hxy⟩)
      · obtain ⟨hq, hy⟩ := hy
        exact ⟨by rw [square_smul,hq], 0,y, by simp, hy⟩
      · have hpa : ¬ p ∣ a := by
          rintro ⟨b,hb⟩
          apply hD
          rw [hxy,hb,← smul_smul,← smul_add]
          exact smul_divisible _ _
        exact ⟨hq,a,y,hxy,polar_div_of_nonline Q p a n hp hpa y v hvQ (hxy ▸ hq)⟩
  have hdj : Disjoint A B := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨y,_,rfl⟩ hy
    exact hy.2.1 (smul_divisible p y)
  rw [he, Set.encard_union_eq hdj]
  rw [(smul_injective p hp.ne_zero).encard_image]

private theorem disjoint_finite_iUnion {I A : Type} [DecidableEq I]
    (D : Finset I) (S : I → Set A)
    (h : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (S i) (S j)) :
    (⋃ i ∈ D, S i).encard = ∑ i ∈ D, (S i).encard := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert i D hi ih =>
    have he : (⋃ j ∈ insert i D, S j) = S i ∪ (⋃ j ∈ D, S j) := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union]
      aesop
    have hd : Disjoint (S i) (⋃ j ∈ D, S j) := by
      apply Set.disjoint_left.mpr
      intro a hx hy
      simp only [Set.mem_iUnion] at hy
      obtain ⟨j,hj,ha⟩ := hy
      apply (Set.disjoint_left.mp (h i (Finset.mem_insert_self _ _) j
        (Finset.mem_insert_of_mem hj) (by intro eq; apply hi; rwa [eq]))) hx ha
    rw [he, encard_union_eq hd, Finset.sum_insert hi, ih]
    intro a ha b hb hab
    exact h a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab

private theorem aggregate (Q : QuadraticForm ℤ (ZVec d)) (p n : ℤ) (D : Finset (ZVec d))
    (hp : Prime p) (hD : Directions Q p D) :
      (∑ v ∈ D, (NeighborShell Q p v n).encard) + (Shell Q n).encard =
        (∑ v ∈ D, (Hypershell Q p v n).encard) + (Shell Q (p^2*n)).encard := by
  classical
  let A := (fun y : ZVec d => p • y) '' Shell Q n
  let U := ⋃ v ∈ D, LineShell Q p v n
  have he : Shell Q (p^2*n) = A ∪ U := by
    ext x
    change Q x = p^2*n ↔ x ∈ A ∨ x ∈ U
    constructor
    · intro hx
      by_cases hDiv : Divisible p x
      · have ⟨y,hy⟩ := (divisible_iff_smul p x).mp hDiv
        rw [hy, square_smul] at hx
        exact Or.inl ⟨y, mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero) hx, hy.symm⟩
      · have hq : p ∣ Q x := ⟨p*n, by rw [hx]; ring⟩
        obtain ⟨v, hv, _⟩ := hD.2 x hDiv hq
        exact Or.inr (Set.mem_iUnion.mpr ⟨v,Set.mem_iUnion.mpr ⟨hv.1,hx,hv.2⟩⟩)
    · rintro (⟨y,hy,rfl⟩ | hx)
      · change Q y = n at hy
        rw [square_smul, hy]
      · simp only [U, Set.mem_iUnion] at hx
        obtain ⟨v,_,hv⟩ := hx
        exact hv.1
  have hdis : Disjoint A U := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨y,_,rfl⟩ hx
    simp only [U, Set.mem_iUnion] at hx
    obtain ⟨v,_,hv⟩ := hx
    exact hv.2.1 (smul_divisible p y)
  have hUc : U.encard = ∑ v ∈ D, (LineShell Q p v n).encard := by
    apply disjoint_finite_iUnion
    intro v hv w hw hvw
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hpQ : p ∣ Q x := ⟨p*n, by rw [hx.1]; ring⟩
    obtain ⟨a, _, hu⟩ := hD.2 x hx.2.1 hpQ
    exact hvw ((hu _ ⟨hv,hx.2⟩).trans (hu _ ⟨hw,hy.2⟩).symm)
  have hAc : A.encard = (Shell Q n).encard :=
    (smul_injective p hp.ne_zero).encard_image _
  have hSum : (∑ v ∈ D, (NeighborShell Q p v n).encard) =
      ∑ v ∈ D, ((Hypershell Q p v n).encard + (LineShell Q p v n).encard) := by
    apply Finset.sum_congr rfl
    intro v hv
    exact coefficient Q p n v hp (hD.1 v hv).1 (hD.1 v hv).2
  rw [hSum, Finset.sum_add_distrib, he, Set.encard_union_eq hdis, hAc, hUc]
  ac_rfl

theorem OMA.solution : type_of% @OMA.S_mo_114515.main :=
  ⟨fun _ => coefficient, fun _ => aggregate⟩
