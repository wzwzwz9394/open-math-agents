import OMAReductions.R_oeis_a322051_R1

-- Reduction oeis-a322051.R1.H2.R1 of step oeis-a322051.R1.H2
-- Credit: @thematthewdunlop-cpu

/-!
The sole global question is whether the first column is one from row 4 on.
Every extremal cell is forced. Combined with divisibility by eight, H1
therefore locates the new cells. H2 describes which nearby sites can accept
a new birth. Its set F need agree with vacancies only next to the tip
or another site of F. This cuts away enclosed pockets. Neither law
involves counts at the first mismatch.

H3 is the local propagation and collision lemma. A knight changes x-y by
at most three. Two adjacent tips first have overlapping regions at J steps.
Each birth in the smaller configuration has a unique parent, but the larger
one can also realize a birth lost to a collision in the smaller one.
One omitted point suffices since nonzero birth layers have size divisible
by eight, proved below. H4 records the exceptional initial observations.
The same hypotheses also prove the companion prefix step. The lemma
lengths shows that H1 is then equivalent to the entire formula for a.
-/

namespace OMA.R_oeis_a322051_R1_H2_R1

open Finset OMA.S_oeis_a322051

/-- A single observation in each row, independent of the agreement length. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → row n 0 = 1

/-- A common set of accessible sites, tested only next to potential parents. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    let T : ℕ := 2^n
    let J : ℕ := (T+2)/3
    ∀ d ∈ knight, ∃ F : (ℤ × ℤ) → Prop, ∀ z : ℤ × ℤ,
      |z.1| ≤ 2*(J : ℤ) → |z.2| ≤ 2*(J : ℤ) → |z.1|+|z.2| ≤ 3*(J : ℤ) →
      (∃ a ∈ knight, z+a = 0 ∨ F (z+a)) →
      (F z ↔ ¬(T • d + z ∈ gen (T-1) ∨ ∃ r ∈ nbrs (T • d + z), r ∈ gen (T-1))) ∧
      (F z ↔ ¬((2*T) • d + z ∈ gen (2*T-1) ∨ ∃ r ∈ nbrs ((2*T) • d + z), r ∈ gen (2*T-1)))

/-- Transport into the next birth layer misses at least one point. -/
def H3 : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    let T : ℕ := 2^n
    let J : ℕ := (T+2)/3
    (gen T \ gen (T-1)) = knight.image (fun d => T • d) →
    (gen (2*T) \ gen (2*T-1)) = knight.image (fun d => (2*T) • d) →
    (∀ d ∈ knight, ∃ F : (ℤ × ℤ) → Prop, ∀ z : ℤ × ℤ,
      |z.1| ≤ 2*(J : ℤ) → |z.2| ≤ 2*(J : ℤ) → |z.1|+|z.2| ≤ 3*(J : ℤ) →
      (∃ a ∈ knight, z+a = 0 ∨ F (z+a)) →
      (F z ↔ ¬(T • d + z ∈ gen (T-1) ∨ ∃ r ∈ nbrs (T • d + z), r ∈ gen (T-1))) ∧
      (F z ↔ ¬((2*T) • d + z ∈ gen (2*T-1) ∨ ∃ r ∈ nbrs ((2*T) • d + z), r ∈ gen (2*T-1)))) →
    (∀ j < J, row n j = row (n+1) j) ∧
    let S := gen (T+J) \ gen (T+J-1)
    let L := gen (2*T+J) \ gen (2*T+J-1)
    ∃ f : (ℤ × ℤ) → (ℤ × ℤ), Set.InjOn f S ∧ S.image f ⊂ L

/-- Initial comparisons before the uniform first-contact argument. -/
def H4 : Prop :=
  (∀ n j : ℕ, n < 4 → j < (if n = 3 then 4 else (2^n+2)/3) → row n j = row (n+1) j) ∧
  row 4 0 = 1 ∧ b 4 = 5 ∧ b 6 = 7 ∧ b 7 = 3 ∧ b 11 = 6 ∧ b 13 = 5 ∧ b 21 = 8


lemma knight_diff {p q : ℤ × ℤ} : q ∈ nbrs p ↔ q-p ∈ knight := by
  rw [nbrs, mem_image]
  constructor
  · rintro ⟨d, hd, rfl⟩
    rwa [add_sub_cancel_left]
  · intro h
    exact ⟨q-p, h, add_sub_cancel _ _⟩

lemma knight_rev {p q : ℤ × ℤ} (h : q ∈ nbrs p) : p ∈ nbrs q := by
  rw [knight_diff] at h ⊢
  have neg : ∀ d ∈ knight, -d ∈ knight := by decide
  rw [← neg_sub]
  exact neg _ h

lemma gen_step (t : ℕ) : gen t ⊆ gen (t+1) := by
  rw [gen]
  exact subset_union_left

lemma birth_iff {t : ℕ} {p : ℤ × ℤ} :
    p ∈ gen (t+1) \ gen t ↔
      p ∉ gen t ∧ ∃! q, q ∈ nbrs p ∧ q ∈ gen t := by
  rw [gen, mem_sdiff, mem_union, mem_filter, card_eq_one_iff_existsUnique]
  simp only [mem_filter, mem_biUnion]
  constructor
  · rintro ⟨hp|⟨_, h⟩, hn⟩
    · exact (hn hp).elim
    · exact h
  · rintro ⟨hp, h⟩
    obtain ⟨q, hq, hq'⟩ := h.exists
    exact ⟨Or.inr ⟨⟨q, hq', knight_rev hq⟩, hp, h⟩, hp⟩

section

variable {σ : (ℤ × ℤ) → (ℤ × ℤ)}
  (hi : Function.Involutive σ) (h0 : σ 0 = 0)
  (hm : ∀ p q, q ∈ nbrs p → σ q ∈ nbrs (σ p))

include hi h0 hm in
lemma reflect_gen (t : ℕ) (p : ℤ × ℤ) (hp : p ∈ gen t) : σ p ∈ gen t := by
  induction t generalizing p with
  | zero =>
    rw [gen, mem_singleton] at hp ⊢
    rw [hp]
    exact h0
  | succ t ih =>
    by_cases he : p ∈ gen t
    · exact gen_step t (ih p he)
    obtain ⟨_, q, ⟨hq, hqt⟩, hu⟩ := birth_iff.mp (mem_sdiff.mpr ⟨hp, he⟩)
    refine (mem_sdiff.mp ((birth_iff (t := t) (p := σ p)).mpr ⟨?_, σ q,
      ⟨hm _ _ hq, ih _ hqt⟩, ?_⟩)).1
    · intro h
      exact he (hi p ▸ ih _ h)
    · rintro z ⟨hz, hzt⟩
      have e := hu (σ z) ⟨by simpa only [hi p] using hm _ _ hz, ih _ hzt⟩
      exact (hi z).symm.trans (congrArg σ e)

include hi h0 hm in
private lemma reflect_birth {t : ℕ} {p : ℤ × ℤ} (h : p ∈ gen (t+1) \ gen t) :
    σ p ∈ gen (t+1) \ gen t := by
  have r := reflect_gen hi h0 hm
  obtain ⟨hp, hn⟩ := mem_sdiff.mp h
  exact mem_sdiff.mpr ⟨r _ _ hp, fun hs => hn (hi p ▸ r _ _ hs)⟩

include hi h0 hm in
private lemma reflect_free
    (hs : ∀ p, σ p = p → ∀ q ∈ nbrs p, σ q ≠ q)
    {t : ℕ} {p : ℤ × ℤ} (h : p ∈ gen (t+1) \ gen t) : σ p ≠ p := by
  intro he
  obtain ⟨_, q, ⟨hq, hqt⟩, hu⟩ := birth_iff.mp h
  exact hs _ he _ hq (hu _ ⟨he ▸ hm _ _ hq, reflect_gen hi h0 hm _ _ hqt⟩)

end

/-- A reflection exchanging two sides bisects a finite set without fixed points. -/
private lemma bisection {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P]
    (σ : α → α) (hi : Function.Involutive σ)
    (hr : ∀ x ∈ s, σ x ∈ s ∧ (P (σ x) ↔ ¬ P x)) :
    s.card = 2 * (s.filter P).card := by
  have h : (s.filter P).card = (s.filter fun x => ¬ P x).card := by
    refine card_nbij' σ σ ?_ ?_ (fun x _ => hi x) (fun x _ => hi x)
    · intro x hx
      obtain ⟨hs, hp⟩ := mem_filter.mp hx
      obtain ⟨hm, he⟩ := hr _ hs
      exact mem_filter.mpr ⟨hm, fun h => (he.mp h) hp⟩
    · intro x hx
      obtain ⟨hs, hp⟩ := mem_filter.mp hx
      obtain ⟨hm, he⟩ := hr _ hs
      exact mem_filter.mpr ⟨hm, he.mpr hp⟩
  have h' := card_filter_add_card_filter_not (s := s) P
  omega

private lemma symmetry (t : ℕ) (σ : (ℤ × ℤ) → (ℤ × ℤ))
    (hi : Function.Involutive σ) (h0 : σ 0 = 0)
    (ha : ∀ p q, σ (p+q) = σ p + σ q)
    (hk : ∀ d ∈ knight, σ d ∈ knight ∧ σ d ≠ d) :
    ∀ p ∈ gen (t+1) \ gen t, σ p ∈ gen (t+1) \ gen t ∧ σ p ≠ p := by
  have hm : ∀ p q, q ∈ nbrs p → σ q ∈ nbrs (σ p) := by
    intro p q h
    obtain ⟨d, hd, rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨σ d, (hk _ hd).1, (ha _ _).symm⟩
  have hs : ∀ p, σ p = p → ∀ q ∈ nbrs p, σ q ≠ q := by
    intro p he q h
    obtain ⟨d, hd, rfl⟩ := mem_image.mp h
    rw [ha, he]
    exact fun e => (hk _ hd).2 (add_left_cancel e)
  exact fun _ h => ⟨reflect_birth hi h0 hm h, reflect_free hi h0 hm hs h⟩

lemma orbit_size (t : ℕ) : 8 ∣ (gen (t+1) \ gen t).card := by
  let S := gen (t+1) \ gen t
  let A := S.filter fun p => 0 < p.1
  let B := A.filter fun p => 0 < p.2
  let C := B.filter fun p => p.2 < p.1
  have h₁ : S.card = 2 * A.card := by
    let σ := fun p : ℤ × ℤ => (-p.1, p.2)
    have hi : Function.Involutive σ := by rintro ⟨x,y⟩; simp [σ]
    have hs := symmetry t σ hi (by simp [σ]) (by
      rintro ⟨x,y⟩ ⟨u,v⟩
      apply Prod.ext <;> simp [σ]
      omega) (by decide)
    apply bisection S (fun p => 0 < p.1) σ hi
    rintro ⟨x,y⟩ h
    obtain ⟨hm, hn⟩ := hs _ h
    refine ⟨hm, ?_⟩
    have hn' : -x ≠ x := by
      intro h
      apply hn
      exact Prod.ext h rfl
    change 0 < -x ↔ ¬ 0 < x
    omega
  have h₂ : A.card = 2 * B.card := by
    let σ := fun p : ℤ × ℤ => (p.1, -p.2)
    have hi : Function.Involutive σ := by rintro ⟨x,y⟩; simp [σ]
    have hs := symmetry t σ hi (by simp [σ]) (by
      rintro ⟨x,y⟩ ⟨u,v⟩
      apply Prod.ext <;> simp [σ]
      omega) (by decide)
    apply bisection A (fun p => 0 < p.2) σ hi
    rintro ⟨x,y⟩ h
    obtain ⟨h, hx⟩ := mem_filter.mp h
    obtain ⟨hm, hn⟩ := hs _ h
    refine ⟨mem_filter.mpr ⟨hm,hx⟩, ?_⟩
    have hn' : -y ≠ y := by
      intro h
      apply hn
      exact Prod.ext rfl h
    change 0 < -y ↔ ¬ 0 < y
    omega
  have h₃ : B.card = 2 * C.card := by
    have hi : Function.Involutive (Prod.swap : (ℤ × ℤ) → (ℤ × ℤ)) := fun _ => rfl
    have hs := symmetry t Prod.swap hi rfl (fun _ _ => rfl) (by decide)
    apply bisection B (fun p => p.2 < p.1) Prod.swap hi
    rintro ⟨x,y⟩ h
    obtain ⟨h, hy⟩ := mem_filter.mp h
    obtain ⟨h, hx⟩ := mem_filter.mp h
    obtain ⟨hm, hn⟩ := hs _ h
    refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hm,hy⟩,hx⟩, ?_⟩
    simp only [Prod.swap_prod_mk, ne_eq, Prod.mk.injEq] at hn ⊢
    omega
  exact ⟨C.card, by change S.card = _; omega⟩

lemma birth_count {t : ℕ} (ht : 0 < t) :
    b (t+1) = (gen t \ gen (t-1)).card / 8 := by
  have h : gen (t-1) ⊆ gen t := by
    simpa only [Nat.sub_add_cancel ht] using gen_step (t-1)
  rw [card_sdiff_of_subset h, b, Nat.add_sub_cancel,
    show t+1-2 = t-1 by omega]

/-- In each knight direction d the score p ↦ d·p can increase by five
only along d. The extreme path is therefore always present. -/
lemma tip_forced {d : ℤ × ℤ} (hd : d ∈ knight) (t : ℕ) :
    (t+1) • d ∈ gen (t+1) \ gen t := by
  let score (p : ℤ × ℤ) := d.1*p.1 + d.2*p.2
  have plus (p q : ℤ × ℤ) : score (p+q) = score p + score q := by
    simp only [score,Prod.fst_add,Prod.snd_add,mul_add]
    ring
  have geom : ∀ a ∈ knight, a.1*a.1 + a.2*a.2 = 5 ∧
      ∀ b ∈ knight, a.1*b.1 + a.2*b.2 ≤ 5 ∧
      (a.1*b.1 + a.2*b.2 = 5 → b = a) := by decide
  have top : score d = 5 := (geom d hd).1
  have bound (k : ℕ) (p : ℤ × ℤ) (hp : p ∈ gen k) :
      score p ≤ 5*(k : ℤ) := by
    induction k generalizing p with
    | zero =>
      rw [gen,mem_singleton] at hp
      simp [hp,score]
    | succ k ih =>
      rw [gen,mem_union] at hp
      rcases hp with hh|hh
      · have := ih p hh
        omega
      obtain ⟨q,hq,he⟩ := mem_biUnion.mp (mem_filter.mp hh).1
      obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      have hq' := ih q hq
      have hle : score a ≤ 5 := ((geom d hd).2 a ha).1
      change score (q+a) ≤ _
      rw [plus]
      omega
  have actual (k : ℕ) : score (k • d) = 5*(k : ℤ) := by
    induction k with
    | zero => simp [score]
    | succ k ih => rw [succ_nsmul,plus,top,ih]; omega
  induction t with
  | zero =>
    rw [Nat.zero_add,one_smul]
    apply birth_iff.mpr
    have h := actual 1
    rw [one_smul] at h
    refine ⟨fun hp => ?_,0,⟨knight_rev ?_,by rw [gen,mem_singleton]; rfl⟩,?_⟩
    · have := bound 0 d hp
      omega
    · rw [knight_diff,sub_zero]
      exact hd
    · intro p hp
      have hp' := hp.2
      rw [gen, mem_singleton] at hp'
      exact hp'
  | succ t ih =>
    have h := actual (t+1+1)
    apply birth_iff.mpr
    refine ⟨fun hp => ?_,(t+1) • d,⟨knight_rev ?_,(mem_sdiff.mp ih).1⟩,?_⟩
    · have := bound (t+1) _ hp
      omega
    · rw [knight_diff,succ_nsmul _ (t+1),add_sub_cancel_left]
      exact hd
    · rintro q ⟨hq,hg⟩
      have ha := knight_diff.mp (knight_rev hq)
      let a := (t+1+1) • d - q
      have eq : q+a = (t+1+1) • d := add_sub_cancel _ _
      have hb := bound (t+1) q hg
      have hs : score a ≤ 5 := ((geom d hd).2 a ha).1
      have e := plus q a
      rw [eq] at e
      have had : a = d := ((geom d hd).2 a ha).2 (by change score a = 5; omega)
      rw [had,succ_nsmul _ (t+1)] at eq
      exact add_right_cancel eq

/-- A single scalar observation characterizes the whole birth layer. -/
lemma one_iff_tips (t : ℕ) (ht : 0 < t) :
    b (t+1) = 1 ↔ gen t \ gen (t-1) = knight.image (fun d => t • d) := by
  have images : (knight.image (fun d => t • d)).card = 8 := by
    rw [card_image_of_injOn]
    · decide
    · intro p _ q _ he
      have h : (t : ℤ) ≠ 0 := by omega
      apply Prod.ext
      · apply mul_left_cancel₀ h
        simpa only [Prod.smul_fst,Int.nsmul_eq_mul] using congrArg Prod.fst he
      · apply mul_left_cancel₀ h
        simpa only [Prod.smul_snd,Int.nsmul_eq_mul] using congrArg Prod.snd he
  rw [birth_count ht]
  constructor
  · intro h
    have hd := orbit_size (t-1)
    rw [Nat.sub_add_cancel ht] at hd
    symm
    refine eq_of_subset_of_card_le ?_ (by omega)
    intro p hp
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
    have hh := tip_forced hd (t-1)
    rwa [Nat.sub_add_cancel ht] at hh
  · intro h
    rw [h,images]

private lemma strict_count {a b : ℕ} (h : a < b) (hb : 8 ∣ b) : a / 8 < b / 8 := by
  omega

lemma layer (first : H1) (n : ℕ) (hn : 4 ≤ n) :
    gen (2^n) \ gen (2^n-1) = knight.image (fun d => (2^n : ℕ) • d) := by
  have h := first n hn
  rw [row,Nat.add_zero,one_iff_tips (2^n) (pow_pos (by decide : 0 < (2 : ℕ)) n)] at h
  exact h

/-- The same four ingredients also give agreement at every earlier column. -/
lemma initial_agreement (first : H1) (masks : H2) (transport : H3) (small : H4) :
    OMA.R_oeis_a322051_R1.H1 := by
  intro n j hj
  by_cases hn : 4 ≤ n
  · rw [if_neg (by omega : n ≠ 3)] at hj
    have next := layer first (n+1) (by omega)
    rw [pow_succ'] at next
    exact (transport n hn (layer first n hn) next (masks n hn)).1 j hj
  exact small.1 n j (by omega) hj

lemma mismatch : H1 → H2 → H3 → H4 → OMA.R_oeis_a322051_R1.H2 := by
  intro first masks transport small n
  by_cases hn : 4 ≤ n
  · have hT : 0 < 2^n := pow_pos (by decide) _
    have next := layer first (n+1) (by omega)
    rw [pow_succ'] at next
    obtain ⟨f, hf, hs⟩ := (transport n hn (layer first n hn) next (masks n hn)).2
    have hcard := card_lt_card hs
    rw [card_image_of_injOn hf] at hcard
    dsimp only
    rw [if_neg (by omega : n ≠ 3)]
    intro _
    apply ne_of_lt
    let J := (2^n+2)/3
    change b (2^n+1+J) < b (2^(n+1)+1+J)
    rw [pow_succ', Nat.add_right_comm (2^n) 1 J,
      Nat.add_right_comm (2*2^n) 1 J, birth_count (by omega : 0 < 2^n + J),
      birth_count (by omega : 0 < 2*2^n + J)]
    apply strict_count hcard
    simpa only [Nat.sub_add_cancel (show 1 ≤ 2*2^n + J by omega)] using
      orbit_size (2*2^n + J - 1)
  · obtain ⟨h4,h6,h7,h11,h13,h21⟩ := small.2.2
    have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    dsimp only
    rcases cases with rfl|rfl|rfl|rfl
    · intro h
      exact (Nat.lt_irrefl 1 h).elim
    · intro _
      change b 4 ≠ b 6
      rw [h4,h6]
      decide
    · intro _
      change b 7 ≠ b 11
      rw [h7,h11]
      decide
    · intro _
      change b 13 ≠ b 21
      rw [h13,h21]
      decide

/-- The first column alone determines the predicted agreement lengths,
given the two local laws and the initial calculation. -/
lemma lengths (masks : H2) (transport : H3) (small : H4) :
    H1 ↔ ∀ n : ℕ, a n = if n = 3 then 4 else (2^n+2)/3 := by
  constructor
  · intro first
    let v (n : ℕ) := if n = 3 then 4 else (2^n+2)/3
    have hv (n : ℕ) : v n = if n = 3 then 4 else (2^n+2)/3 := rfl
    have step (n : ℕ) (h : v n < 2^n) : v n < v (n+1) := by
      cases n with
      | zero => norm_num [v] at h
      | succ n => exact OMA.R_oeis_a322051_R1.cutoff_increases v hv _ (by omega)
    exact OMA.R_oeis_a322051_R1.cutoff_eq v
      (OMA.R_oeis_a322051_R1.cutoff_monotone v hv)
      (OMA.R_oeis_a322051_R1.cutoff_le_width v hv) step
      (initial_agreement first masks transport small) (mismatch first masks transport small)
  · classical
    intro h
    have same (n : ℕ) : row n 0 = limSeq 0 := by
      have pos : 0 < a n := by
        rw [h]
        split
        · decide
        · have := Nat.two_pow_pos n
          omega
      exact (Nat.findGreatest_spec (P := fun m => ∀ j < m, row n j = limSeq j)
        (Nat.zero_le (2^n)) (by simp)) 0 pos
    intro n _
    rw [same n,← same 4]
    exact small.2.1

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a322051_R1.H2 :=
  mismatch

end OMA.R_oeis_a322051_R1_H2_R1
