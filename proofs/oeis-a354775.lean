import OMAStatements.S_oeis_a354775

open OMA.S_oeis_a354775
namespace OMA

abbrev pw (b : ℕ) : ℕ := 2^b
abbrev pp (b c : ℕ) : ℕ := pw b + pw c
abbrev bs (v : ℕ) : Finset ℕ := Finset.equivBitIndices v
abbrev num (F : Finset ℕ) : ℕ := Finset.equivBitIndices.symm F
@[simp] theorem bs_pw (b : ℕ) : bs (pw b) = {b} := by simp
@[simp] theorem num_pair {b c : ℕ} (ne : b ≠ c) : num {b,c} = pp b c := by simp [Finset.sum_insert, ne]
theorem bs_pp {b c : ℕ} (ne : b ≠ c) : bs (pp b c) = {b,c} := by
  rw [← num_pair ne]; exact Equiv.apply_symm_apply _ _
theorem bmem (v b : ℕ) : b ∈ bs v ↔ v.testBit b = true := by simp

theorem plen (n : ℕ) : (prefixList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prefixList]; simp [ih]
theorem pstep (n : ℕ) : prefixList (n+1) = prefixList n ++ [a n] := by
  unfold a
  rw [prefixList]
  simp [List.getD_eq_getElem?_getD, plen]
theorem pgen (n : ℕ) : prefixList n = (List.range n).map a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pstep, ih, List.range_succ, List.map_append]; rfl

def old (n v : ℕ) : Prop := ∃ i < n, a i = v
def free (n b : ℕ) : Prop := ∀ i, (n+1)/2 ≤ i → i < n → b ∉ bs (a i)
theorem common (u v : ℕ) : u &&& v = 0 ↔ ∀ b ∈ bs u, b ∉ bs v := by
  simp only [bmem]
  constructor
  · intro h b hu hv
    have hh := congrArg (fun w => Nat.testBit w b) h
    simp [Nat.testBit_and, hu, hv] at hh
  · intro h
    apply Nat.eq_of_testBit_eq
    intro b
    simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff]
    cases hu : u.testBit b <;> cases hv : v.testBit b <;> simp_all

theorem adm (n v : ℕ) : Admissible (prefixList n) v ↔ ¬old n v ∧ ∀ b ∈ bs v, free n b := by
  unfold Admissible old free
  simp only [pgen, List.length_map, List.length_range, List.mem_map, List.mem_range,
    List.mem_drop_iff_getElem, common, List.getElem_map, List.getElem_range]
  constructor
  · rintro ⟨h,g⟩
    exact ⟨h, fun b hb i hi ht => g (a i) ⟨i-(n+1)/2, by omega, by congr 1; omega⟩ b hb⟩
  · rintro ⟨h,g⟩
    refine ⟨h, ?_⟩
    rintro x ⟨j,hj,rfl⟩ b hb
    exact g b hb _ (by omega) (by omega)

theorem greedy (n : ℕ) : (¬old n (a n) ∧ ∀ b ∈ bs (a n), free n b) ∧
    ∀ v, ¬old n v → (∀ b ∈ bs v, free n b) → a n ≤ v := by
  suffices h : Admissible (prefixList n) (a n) ∧ ∀ v, Admissible (prefixList n) v → a n ≤ v by
    simpa only [adm, and_imp] using h
  unfold a
  rw [prefixList]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [plen]), plen,
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  exact ⟨Nat.find_spec _, fun _ h => Nat.find_min' _ h⟩

theorem a_zero : a 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply (greedy 0).2 0
  · simp [old]
  · simp

theorem old_list (n v : ℕ) : old n v ↔ v ∈ prefixList n := by simp [old, pgen]
theorem old_mono {n m v : ℕ} (h : n ≤ m) (hv : old n v) : old m v := by
  obtain ⟨i,hi,he⟩ := hv
  exact ⟨i, by omega, he⟩

structure Stage (n r : ℕ) (F : Finset ℕ) : Prop where
  bound : ∀ i < n, ∀ b ∈ bs (a i), b < r
  single : ∀ b < r, old n (pw b)
  spec : ∀ b, b ∈ F ↔ b < r ∧ free n b

theorem oddfree (m b : ℕ) : free (2*m+2) b ↔ free (2*m+1) b ∧ b ∉ bs (a (2*m+1)) := by
  unfold free
  constructor
  · intro h; exact ⟨fun i hi ht => h i (by omega) (by omega), h _ (by omega) (by omega)⟩
  · rintro ⟨h,hn⟩ i hi ht
    by_cases he : i = 2*m+1
    · rwa [he]
    · exact h i (by omega) (by omega)

theorem evenfree (m b : ℕ) : free (2*m+3) b ↔
    (free (2*m+2) b ∧ b ∉ bs (a (2*m+2))) ∨ b ∈ bs (a (m+1)) := by
  unfold free
  constructor
  · intro h
    by_cases hb : b ∈ bs (a (m+1))
    · exact Or.inr hb
    · exact Or.inl ⟨fun i hi ht => by
        by_cases he : i = m+1
        · rwa [he]
        · exact h i (by omega) (by omega), h _ (by omega) (by omega)⟩
  · rintro (⟨h,hn⟩ | hb) i hi ht
    · by_cases he : i = 2*m+2
      · rwa [he]
      · exact h i (by omega) (by omega)
    · intro hh
      exact (greedy i).1.2 b hh _ (by omega) (by omega) hb

theorem Stage.update {n r q : ℕ} {F G : Finset ℕ} (s : Stage n r F)
    (hr : r ≤ q) (hb : ∀ b ∈ bs (a n), b < q)
    (hs : ∀ b, r ≤ b → b < q → a n = pw b)
    (hg : ∀ b, b ∈ G ↔ b < q ∧ free (n+1) b) : Stage (n+1) q G := by
  refine ⟨?_,?_,hg⟩
  · intro i hi b hbi
    by_cases he : i = n
    · subst i; exact hb b hbi
    · exact lt_of_lt_of_le (s.bound i (by omega) b hbi) hr
  · intro b h
    by_cases he : b < r
    · exact old_mono (by omega) (s.single b he)
    · exact ⟨n, by omega, hs b (by omega) h⟩

theorem Stage.choose {n r v : ℕ} {F : Finset ℕ} (s : Stage n r F)
    (hv : v ≤ pw r) (hn : ¬old n v) (hf : ∀ b ∈ bs v, free n b)
    (hmin : ∀ T ⊆ F, num T < v → old n (num T)) : a n = v := by
  refine le_antisymm ((greedy n).2 v hn hf) ?_
  by_contra! hlt
  let T := bs (a n)
  have hT : num T = a n := Equiv.symm_apply_apply _ _
  have hs : T ⊆ F := by
    intro b hb
    have hb' : pw b ≤ a n := Nat.two_pow_le_of_mem_bitIndices (by simpa [T] using hb)
    have hbr : b < r := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (lt_of_le_of_lt hb' (lt_of_lt_of_le hlt hv))
    exact (s.spec b).mpr ⟨hbr, (greedy n).1.2 b hb⟩
  exact (greedy n).1.1 (by simpa only [hT] using hmin T hs (by rwa [hT]))

theorem Stage.choosePw {n r : ℕ} {F : Finset ℕ} (s : Stage n r F)
    (hmin : ∀ T ⊆ F, old n (num T)) : a n = pw r := by
  apply s.choose le_rfl
  · rintro ⟨i,hi,he⟩
    have hh := s.bound i hi r (by simp [he])
    omega
  · intro b hb i hi ht hb'
    have hbr := s.bound i ht b hb'
    simp at hb; omega
  · exact fun T ht _ => hmin T ht

theorem Stage.chooseSub {n r : ℕ} {F T : Finset ℕ} (s : Stage n r F) (ht : T ⊆ F)
    (hn : ¬old n (num T)) (hmin : ∀ U ⊆ F, num U < num T → old n (num U)) : a n = num T := by
  have hmem (b : ℕ) (hb : b ∈ bs (num T)) : b ∈ F := ht (by simpa only [Equiv.apply_symm_apply] using hb)
  apply s.choose _ hn (fun b hb => ((s.spec b).mp (hmem b hb)).2) hmin
  apply le_of_lt
  apply Nat.lt_pow_two_of_testBit
  intro b hb
  cases he : (num T).testBit b
  · rfl
  · have := ((s.spec b).mp (hmem b ((bmem _ _).mpr he))).1
    omega

theorem beforeSingle {s b i : ℕ} (h : a s = pw b) (hi : i < s) : b ∉ bs (a i) := by
  intro hb
  have hn : ¬old s (pw b) := by simpa only [h] using (greedy s).1.1
  have hl : pw b ≤ a i := Nat.two_pow_le_of_mem_bitIndices (by simpa using hb)
  have hu : a i ≤ pw b := (greedy i).2 _ (fun ho => hn (old_mono (by omega) ho)) (by
    intro x hx
    simp at hx
    subst x
    exact (greedy i).1.2 _ hb)
  exact hn ⟨i,hi,le_antisymm hu hl⟩

def clean (n b : ℕ) : Prop := ∀ i < n, b ∈ bs (a i) → a i = pw b

theorem releaseNew {s b : ℕ} (h : a s = pw b) : clean (2*s+1) b := by
  intro i hi hb
  rcases lt_trichotomy i s with hlt | rfl | hgt
  · exact False.elim (beforeSingle h hlt hb)
  · exact h
  · exact False.elim ((greedy i).1.2 _ hb s (by omega) (by omega) (by simp [h]))

theorem clean.fresh {n b c : ℕ} (h : clean n c) (ne : b ≠ c) : ¬old n (pp b c) := by
  rintro ⟨i,hi,he⟩
  have hf := h i hi (by simp [he, bs_pp ne])
  rw [he] at hf
  change pw b + pw c = pw c at hf
  have hh : 0 < pw b := by positivity
  omega

theorem fresh {s b d : ℕ} (h : a s = pw b) (hne : d ≠ b) : ¬old (2*s+1) (pp d b) := (releaseNew h).fresh hne

theorem clean.extend {n b u : ℕ} (h : clean n b) (he : a n = pw u) : clean (n+1) b := by
  intro i hi hb
  by_cases hh : i = n
  · subst i
    simp [he] at hb
    rwa [hb]
  · exact h i (by omega) hb

theorem clean.after {s b c d : ℕ} (h : clean s c) (he : a s = pp b c) (hd : d ≠ b) (hc : d ≠ c) (hb : b ≠ c) : ¬old (2*s+1) (pp d c) := by
  rintro ⟨i,hi,hh⟩
  rcases lt_trichotomy i s with hlt | rfl | hgt
  · exact h.fresh hc ⟨i,hlt,hh⟩
  · rw [he] at hh
    exact hd ((pow_right_injective₀ (by decide : 0 < (2:ℕ)) (by decide)) (Nat.add_right_cancel hh.symm))
  · exact (greedy i).1.2 c (by simp [hh, bs_pp hc]) s (by omega) (by omega) (by simp [he, bs_pp hb])

abbrev Ready (m r : ℕ) (F : Finset ℕ) := Stage (2*m+1) r F

theorem Stage.oddPw {m r : ℕ} {F : Finset ℕ} (s : Ready m r F) (h : a (2*m+1) = pw r) : Stage (2*m+2) (r+1) F := by
  apply s.update (by omega) (by simp [h]) (by intro b h₁ h₂; rw [h, show b = r by omega])
  intro b
  rw [s.spec, oddfree, h, bs_pw]
  simp only [Finset.mem_singleton]
  constructor
  · rintro ⟨hb,hf⟩; exact ⟨by omega,hf,by omega⟩
  · rintro ⟨hb,hf,hn⟩; exact ⟨by omega,hf⟩

theorem Stage.oddSub {m r : ℕ} {F T : Finset ℕ} (s : Ready m r F) (h : a (2*m+1) = num T) (ht : T ⊆ F) : Stage (2*m+2) r (F \ T) := by
  have he : bs (a (2*m+1)) = T := by rw [h]; exact Equiv.apply_symm_apply _ _
  apply s.update le_rfl (fun b hb => ((s.spec b).mp (ht (he ▸ hb))).1) (by omega)
  intro b
  rw [Finset.mem_sdiff, s.spec, oddfree, he]
  tauto

theorem Stage.evenPw {m r : ℕ} {F Q : Finset ℕ} (s : Stage (2*m+2) r F) (h : a (2*m+2) = pw r) (hq : bs (a (m+1)) = Q) : Ready (m+1) (r+1) (F ∪ Q) := by
  change Stage (2*(m+1)+1) (r+1) (F ∪ Q)
  rw [show 2*(m+1)+1 = 2*m+3 by omega]
  apply s.update (by omega) (by simp [h]) (by intro b h₁ h₂; rw [h, show b = r by omega])
  intro b
  rw [Finset.mem_union, s.spec, evenfree, h, bs_pw, hq, Finset.mem_singleton]
  have hh : b ∈ Q → b < r := fun hb => s.bound _ (by omega) _ (hq ▸ hb)
  constructor
  · rintro (⟨hb,hf⟩ | hb)
    · exact ⟨by omega, Or.inl ⟨hf, by omega⟩⟩
    · exact ⟨by have := hh hb; omega, Or.inr hb⟩
  · rintro ⟨hb, h' | h'⟩
    · exact Or.inl ⟨by have := h'.2; omega, h'.1⟩
    · exact Or.inr h'

theorem subsets3 (x y z : ℕ) (T : Finset ℕ) (h : T ⊆ {x,y,z}) :
  T = ∅ ∨ T = {z} ∨ T = {y} ∨ T = {y,z} ∨ T = {x} ∨ T = {x,z} ∨ T = {x,y} ∨ T = {x,y,z} := by
  have ht : T ∈ ({x,y,z} : Finset ℕ).powerset := Finset.mem_powerset.mpr h
  simp [Finset.powerset_insert] at ht
  rcases ht with (h | h) | (h | h) | ⟨U, ((h | h) | h | h), rfl⟩ <;> subst_vars <;> simp

theorem subsets2 (x y : ℕ) (T : Finset ℕ) (h : T ⊆ {x,y}) : T = ∅ ∨ T = {x} ∨ T = {y} ∨ T = {x,y} := by
  have ht : T ∈ ({x,y} : Finset ℕ).powerset := Finset.mem_powerset.mpr h
  simp [Finset.powerset_insert] at ht
  tauto

theorem allSmall {n r : ℕ} {F T : Finset ℕ} (hn : 0 < n) (s : Stage n r F) (ht : T ⊆ F)
   (h : T.card ≤ 1) : old n (num T) := by
  rcases Nat.eq_zero_or_pos T.card with h0 | hp
  · rw [Finset.card_eq_zero.mp h0]; exact ⟨0,hn,by simpa using a_zero⟩
  · obtain ⟨b,rfl⟩ := Finset.card_eq_one.mp (by omega : T.card = 1)
    simpa using s.single b ((s.spec b).mp (ht (by simp))).1

theorem allPair {n r x y : ℕ} (hn : 0 < n) (s : Stage n r {x,y}) (hxy : old n (pp x y)) (T : Finset ℕ) (ht : T ⊆ {x,y}) : old n (num T) := by
  rcases subsets2 x y T ht with rfl | rfl | rfl | rfl
  all_goals first | exact allSmall hn s ht (by simp) | skip
  by_cases h : x = y
  · subst y; exact allSmall hn s ht (by simp)
  · rwa [num_pair h]

theorem minTriple {n r x y z : ℕ} (hn : 0 < n) (s : Stage n r {x,y,z})
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (ho : old n (pp x y))
    (ho2 : pp x z ≤ pp y z ∨ old n (pp y z)) (T : Finset ℕ) (ht : T ⊆ {x,y,z})
    (hl : num T < pp x z) : old n (num T) := by
  rcases subsets3 x y z T ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact allSmall hn s ht (by simp) | skip
  · rw [num_pair hyz] at hl ⊢
    exact ho2.resolve_left (by omega)
  · rw [num_pair hxz] at hl; omega
  · rwa [num_pair hxy]
  · have hval : pp x z ≤ num {x,y,z} := by
      rw [← num_pair hxz]
      simp only [Finset.equivBitIndices_symm_apply]
      apply Finset.sum_le_sum_of_subset
      intro b hb
      simp at hb ⊢
      tauto
    omega

theorem stepPowers {m r : ℕ} {F Q : Finset ℕ} (s : Ready m r F)
    (ho : ∀ T ⊆ F, old (2*m+1) (num T)) (hq : bs (a (m+1)) = Q) :
    a (2*m+1) = pw r ∧ a (2*m+2) = pw (r+1) ∧ Ready (m+1) (r+2) (F ∪ Q) := by
  have h1 := s.choosePw ho
  have s1 := s.oddPw h1
  have h2 := s1.choosePw (fun T ht => old_mono (by omega) (ho T ht))
  exact ⟨h1,h2,s1.evenPw h2 hq⟩

theorem stepSub {m r : ℕ} {F T Q : Finset ℕ} (s : Ready m r F) (ht : T ⊆ F)
    (hn : ¬old (2*m+1) (num T)) (hm : ∀ U ⊆ F, num U < num T → old (2*m+1) (num U))
    (hc : (F \ T).card ≤ 1) (hq : bs (a (m+1)) = Q) :
    a (2*m+1) = num T ∧ a (2*m+2) = pw r ∧ Ready (m+1) (r+1) ((F \ T) ∪ Q) := by
  have h1 := s.chooseSub ht hn hm
  have s1 := s.oddSub h1 ht
  have h2 := s1.choosePw (fun U hu => allSmall (by omega) s1 hu (le_trans (Finset.card_le_card hu) hc))
  exact ⟨h1,h2,s1.evenPw h2 hq⟩

theorem stepPair {m r x y : ℕ} {Q : Finset ℕ} (s : Ready m r {x,y}) (hne : x ≠ y)
    (hn : ¬old (2*m+1) (pp x y)) (hq : bs (a (m+1)) = Q) :
    a (2*m+1) = pp x y ∧ a (2*m+2) = pw r ∧ Ready (m+1) (r+1) Q := by
  have hh : ∀ U ⊆ {x,y}, num U < num {x,y} → old (2*m+1) (num U) := by
    intro U hu hl
    rcases subsets2 x y U hu with rfl | rfl | rfl | rfl
    all_goals first | exact allSmall (by omega) s hu (by simp) | omega
  have h := stepSub s (T := {x,y}) (by rfl) (by rwa [num_pair hne]) hh (by simp) hq
  simpa [num_pair hne] using h

theorem stepTriple {m r x y z : ℕ} {Q : Finset ℕ} (s : Ready m r {x,y,z})
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (ho : old (2*m+1) (pp x y))
    (ho2 : pp x z ≤ pp y z ∨ old (2*m+1) (pp y z)) (hn : ¬old (2*m+1) (pp x z))
    (hq : bs (a (m+1)) = Q) : a (2*m+1) = pp x z ∧ a (2*m+2) = pw r ∧ Ready (m+1) (r+1) ({y} ∪ Q) := by
  have hdiff : ({x,y,z} : Finset ℕ) \ {x,z} = {y} := by
    ext b
    simp
    omega
  have hh : ∀ U ⊆ {x,y,z}, num U < num {x,z} → old (2*m+1) (num U) := by
    rw [num_pair hxz]
    exact minTriple (by omega) s hxy hxz hyz ho ho2
  have h := stepSub s (T := {x,z}) (by intro b hb; simp at hb ⊢; tauto)
    (by rwa [num_pair hxz]) hh (by simp [hdiff]) hq
  simpa [num_pair hxz, hdiff] using h

theorem tripleOrd {m r x y z : ℕ} {Q : Finset ℕ} (s : Ready m r {x,y,z})
    (hxy : x < y) (hyz : y < z) (ho : old (2*m+1) (pp x y))
    (hn : ¬old (2*m+1) (pp x z)) (hq : bs (a (m+1)) = Q) :
    a (2*m+1) = pp x z ∧ a (2*m+2) = pw r ∧ Ready (m+1) (r+1) ({y} ∪ Q) :=
  stepTriple s (by omega) (by omega) (by omega) ho
    (Or.inl (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hxy.le) _)) hn hq

structure Read6 (t b c d e j : ℕ) : Prop where
  one : a (t+1) = pp b c
  two : a (t+2) = pw j
  three : a (t+3) = pw (j+1)
  four : a (t+4) = pw (j+2)
  five : a (t+5) = pp d e
  six : a (t+6) = pw (j+3)

structure ReadE (t f g h i j : ℕ) : Prop where
  one : a (t+1) = pp f g
  two : a (t+2) = pw j
  three : a (t+3) = pp h i
  four : a (t+4) = pw (j+1)
  five : a (t+5) = pw (j+2)
  six : a (t+6) = pw (j+3)

set_option maxHeartbeats 2000000 in
theorem feed6 {t b c d e j r p q : ℕ} (input : Read6 t b c d e j)
    (hb : b < c) (hc : c < j) (hd : d < e) (he : e < j+2)
    (S : Ready t r {p,q}) (hp : p ≠ q) (HN : ¬old (2*t+1) (pp p q)) :
    Read6 (2*t) p q b j r ∧ Read6 (2*t+6) c (j+1) d (j+2) (r+4) ∧
    Ready (t+6) (r+8) {e,j+3} ∧ ¬old (2*(t+6)+1) (pp e (j+3)) := by
  obtain ⟨a1,a2,s1⟩ := stepPair S hp HN (input.one ▸ bs_pp (by omega : b ≠ c))
  have ho : old (2*(t+1)+1) (pp b c) := ⟨t+1,by omega,input.one⟩
  obtain ⟨a3,a4,s2⟩ := stepPowers s1 (allPair (by omega) s1 ho) (input.two ▸ bs_pw j)
  have s2' : Ready (t+2) (r+3) {b,c,j} := by
    convert s2 using 1
    ext x; simp
  obtain ⟨a5,a6,s3⟩ := tripleOrd s2' hb hc (old_mono (by omega) ho)
    (fresh input.two (by omega)) (input.three ▸ bs_pw (j+1))
  have s3' : Ready (t+3) (r+4) {c,j+1} := by simpa [Finset.singleton_union] using s3
  obtain ⟨a7,a8,s4⟩ := stepPair s3' (by omega) (fresh input.three (by omega)) (input.four ▸ bs_pw (j+2))
  obtain ⟨a9,a10,s5⟩ := stepPowers s4 (fun T ht => allSmall (by omega) s4 ht
    (le_trans (Finset.card_le_card ht) (by simp))) (input.five ▸ bs_pp (by omega : d ≠ e))
  have s5' : Ready (t+5) (r+7) {d,e,j+2} := by
    convert s5 using 1
    ext x; simp; tauto
  have hcl : clean (2*(t+5)+1) (j+2) := by
    have hh := ((releaseNew input.four).extend a9).extend a10
    simpa only [Nat.mul_add, Nat.add_assoc] using hh
  obtain ⟨a11,a12,s6⟩ := tripleOrd s5' hd he ⟨t+5,by omega,input.five⟩
    (hcl.fresh (by omega)) (input.six ▸ bs_pw (j+3))
  refine ⟨⟨a1,a2,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩,?_,fresh input.six (by omega)⟩
  · simpa only [Nat.mul_add, Nat.add_assoc] using a3
  · simpa only [Nat.mul_add, Nat.add_assoc] using a4
  · simpa only [Nat.mul_add, Nat.add_assoc] using a5
  · simpa only [Nat.mul_add, Nat.add_assoc] using a6
  · simpa only [Nat.mul_add, Nat.add_assoc] using a7
  · simpa only [Nat.mul_add, Nat.add_assoc] using a8
  · simpa only [Nat.mul_add, Nat.add_assoc] using a9
  · simpa only [Nat.mul_add, Nat.add_assoc] using a10
  · simpa only [Nat.mul_add, Nat.add_assoc] using a11
  · simpa only [Nat.mul_add, Nat.add_assoc] using a12
  · simpa [Finset.singleton_union] using s6

set_option maxHeartbeats 2000000 in
theorem feedE {t f g h i j r p q : ℕ} (input : ReadE t f g h i j)
    (hfg : f < g) (hgi : g < i) (hhi : h < i) (hij : i < j+1) (hgh : g ≠ h)
    (anc : old (t+3) (pp g h)) (cl : clean (t+3) i)
    (S : Ready t r {p,q}) (hp : p ≠ q) (HN : ¬old (2*t+1) (pp p q)) :
    Read6 (2*t) p q f j r ∧ ReadE (2*t+6) g i h (j+1) (r+4) ∧
    old (2*t+9) (pp i h) ∧ clean (2*t+9) (j+1) ∧
    Ready (t+6) (r+8) {j+2,j+3} ∧ ¬old (2*(t+6)+1) (pp (j+2) (j+3)) := by
  obtain ⟨a1,a2,s1⟩ := stepPair S hp HN (input.one ▸ bs_pp (by omega : f ≠ g))
  have ho : old (2*(t+1)+1) (pp f g) := ⟨t+1,by omega,input.one⟩
  obtain ⟨a3,a4,s2⟩ := stepPowers s1 (allPair (by omega) s1 ho) (input.two ▸ bs_pw j)
  have s2' : Ready (t+2) (r+3) {f,g,j} := by
    convert s2 using 1
    ext x; simp
  obtain ⟨a5,a6,s3⟩ := tripleOrd s2' hfg (by omega) (old_mono (by omega) ho)
    (fresh input.two (by omega)) (input.three ▸ bs_pp (by omega : h ≠ i))
  have s3' : Ready (t+3) (r+4) {g,h,i} := by
    convert s3 using 1
    ext x; simp; tauto
  obtain ⟨a7,a8,s4⟩ := stepTriple s3' hgh (by omega) (by omega)
    (old_mono (by omega) anc) (Or.inr ⟨t+3,by omega,input.three⟩)
    (cl.after input.three hgh (by omega) (by omega)) (input.four ▸ bs_pw (j+1))
  have s4' : Ready (t+4) (r+5) {h,j+1} := by simpa [Finset.singleton_union] using s4
  obtain ⟨a9,a10,s5⟩ := stepPair s4' (by omega) (fresh input.four (by omega)) (input.five ▸ bs_pw (j+2))
  obtain ⟨a11,a12,s6⟩ := stepPowers s5 (fun T ht => allSmall (by omega) s5 ht (le_trans (Finset.card_le_card ht) (by simp))) (input.six ▸ bs_pw (j+3))
  refine ⟨⟨a1,a2,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩,⟨t+3,by omega,by simpa [add_comm] using input.three⟩,
    ?_,?_,fresh input.six (by omega)⟩
  · simpa only [Nat.mul_add, Nat.add_assoc] using a3
  · simpa only [Nat.mul_add, Nat.add_assoc] using a4
  · simpa only [Nat.mul_add, Nat.add_assoc] using a5
  · simpa only [Nat.mul_add, Nat.add_assoc] using a6
  · simpa only [Nat.mul_add, Nat.add_assoc] using a7
  · simpa only [Nat.mul_add, Nat.add_assoc] using a8
  · simpa only [Nat.mul_add, Nat.add_assoc] using a9
  · simpa only [Nat.mul_add, Nat.add_assoc] using a10
  · simpa only [Nat.mul_add, Nat.add_assoc] using a11
  · simpa only [Nat.mul_add, Nat.add_assoc] using a12
  · simpa only [Nat.mul_add, Nat.add_assoc] using releaseNew input.four
  · simpa [Finset.singleton_union] using s6

def on (k : ℕ) : Prop := ∃ j : ℕ, k = 2^j ∨ k = 3*2^j

theorem on_even (k : ℕ) : on (2*k) ↔ on k := by
  constructor
  · rintro ⟨j,h | h⟩
    all_goals cases j with
    | zero => norm_num at h <;> omega
    | succ j => rw [pow_succ] at h; exact ⟨j, by omega⟩
  · rintro ⟨j,rfl | rfl⟩ <;> exact ⟨j+1, by rw [pow_succ]; omega⟩

theorem on_not_odd (k : ℕ) (hk : 2 ≤ k) : ¬on (2*k+1) := by
  rintro ⟨j,h | h⟩
  all_goals cases j with
  | zero => norm_num at h <;> omega
  | succ j => rw [pow_succ] at h; omega

def Low (k b : ℕ) : Prop := (on k ∧ b = 4*k) ∨ (¬on k ∧ b = 2*k)
theorem Low.bound {k b : ℕ} (h : Low k b) : b ≤ 4*k := by rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> omega

def Head (k : ℕ) : Prop := ∃ b, Low k b ∧ Ready (6*k) (8*k+2) {b,4*k+1} ∧ ¬old (12*k+1) (pp b (4*k+1))

inductive Tail (k : ℕ) : Prop
  | regular (he : ¬on (k+1)) (h : ℕ) (hh : h < 4*k+3)
      (v : Read6 (12*k+6) (2*k+1) (4*k+3) h (4*k+4) (8*k+6)) : Tail k
  | special (he : on (k+1)) (f g h : ℕ) (hfg : f < g) (hgb : g ≤ 4*k+1)
      (hh : h < 4*k+2) (hgh : g ≠ h) (hc : k < 8 ∨ f+1 ≠ g)
      (anc : old (12*k+9) (pp g h)) (cl : clean (12*k+9) (4*k+3))
      (v : ReadE (12*k+6) f g h (4*k+3) (8*k+6)) : Tail k

def Block (k : ℕ) : Prop := ∃ b d, Low k b ∧ d < 4*k+1 ∧ Read6 (12*k) b (4*k+1) d (4*k+2) (8*k+2) ∧ Tail k

set_option maxHeartbeats 3000000 in
theorem advance {m : ℕ} (hm : 4 ≤ m) (B : Block m) (H : Head (2*m)) :
    Block (2*m) ∧ Block (2*m+1) ∧ Head (2*m+2) := by
  obtain ⟨b,d,hb,hd,read,tl⟩ := B
  obtain ⟨p,hp,st,nov⟩ := H
  have hb' := hb.bound
  have hp' := hp.bound
  have h₀ : Ready (12*m) (8*(2*m)+2) {p,4*(2*m)+1} := by convert st using 1 <;> omega
  obtain ⟨A,B,st',nov'⟩ := feed6 read (by omega) (by omega) (by omega) (by omega)
    h₀ (by omega) (by convert nov using 2 <;> omega)
  have firstBlock : Block (2*m) := by
    refine ⟨p,b,hp,by omega,?_,Tail.regular (on_not_odd m (by omega)) d (by omega) ?_⟩
    · convert A using 1 <;> omega
    · convert B using 1 <;> omega
  refine ⟨firstBlock,?_⟩
  have lo : Low (2*m+1) (4*m+2) := Or.inr ⟨on_not_odd m (by omega), by omega⟩
  cases tl with
  | regular hend h hh readH =>
    obtain ⟨C,D,st'',nov''⟩ := feed6 readH (by omega) (by omega) (by omega) (by omega) st' (by omega) nov'
    have he : ¬on (2*m+1+1) := by simpa only [show 2*m+1+1 = 2*(m+1) by omega, on_even] using hend
    refine ⟨⟨4*m+2,2*m+1,lo,by omega,?_,Tail.regular he h (by omega) ?_⟩,
      ⟨4*m+4, Or.inr ⟨he, by omega⟩,?_,?_⟩⟩
    · convert C using 1 <;> omega
    · convert D using 1 <;> omega
    · convert st'' using 1 <;> try omega
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    · convert nov'' using 3 <;> omega
  | special hend f g h hfg hgb hh hgh hc anc cl readE =>
    obtain ⟨C,D,anc',cl',st'',nov''⟩ := feedE readE hfg (by omega) (by omega) (by omega) hgh
      (by convert anc using 1 <;> omega) (by convert cl using 1 <;> omega) st' (by omega) nov'
    have he : on (2*m+1+1) := by simpa only [show 2*m+1+1 = 2*(m+1) by omega, on_even] using hend
    refine ⟨⟨4*m+2,f,lo,by omega,?_,Tail.special he g (4*m+3) h (by omega) (by omega) (by omega)
      (by omega) (Or.inr (by omega)) ?_ ?_ ?_⟩,⟨8*m+8, Or.inl ⟨he, by omega⟩,?_,?_⟩⟩
    · convert C using 1 <;> omega
    · convert anc' using 1 <;> omega
    · convert cl' using 1 <;> omega
    · convert D using 1 <;> omega
    · convert st'' using 1 <;> try omega
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    · convert nov'' using 3 <;> omega

def dataA : List ℕ := [0, pw 0, pw 1, pw 2, pw 3, pp 0 1, pw 4, pw 5, pw 6, pp 2 3, pw 7, pw 8, pw 9, pp 0 4, pw 10, pp 1 5, pw 11, pw 12, pw 13, pp 2 6, pw 14, pp 3 7, pw 15, pw 16, pw 17,
  pp 8 9, pw 18, pw 19, pw 20, pp 0 10, pw 21, pp 1 4, pw 22, pp 5 11, pw 23, pw 24, pw 25,
  pp 12 13, pw 26, pw 27, pw 28, pp 2 14, pw 29, pp 3 6, pw 30, pp 7 15, pw 31, pw 32, pw 33,
  pp 16 17, pw 34, pw 35, pw 36, pp 8 18, pw 37, pp 9 19, pw 38, pw 39, pw 40, pp 0 20, pw 41,
  pp 10 21, pw 42, pw 43, pw 44, pp 1 22, pw 45, pp 4 5, pw 46, pp 11 23, pw 47, pw 48, pw 49,
  pp 24 25, pw 50, pw 51, pw 52, pp 12 26, pw 53, pp 13 27, pw 54, pw 55, pw 56, pp 2 28, pw 57,
  pp 14 29, pw 58, pw 59, pw 60, pp 3 30, pw 61, pp 6 7, pw 62, pp 15 31, pw 63, pw 64, pw 65]

def cand (n : ℕ) : Finset ℕ :=
  let l := dataA.take n
  let v := dataA.getD n 0
  (Finset.range (v.log2+1)).filter fun b => (l.drop ((n+1)/2)).all fun x => !x.testBit b

def cert (n : ℕ) : Prop :=
  Admissible (dataA.take n) (dataA.getD n 0) ∧
    ∀ T ∈ (cand n).powerset, num T < dataA.getD n 0 → num T ∈ dataA.take n
instance (n : ℕ) : Decidable (cert n) := by unfold cert; infer_instance
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem dataCert : ∀ i : Fin 97, cert i := by decide +kernel

theorem free_list (n b : ℕ) :
    free n b ↔ ((prefixList n).drop ((n+1)/2)).all (fun x => !x.testBit b) = true := by
  simp only [free, pgen, List.all_eq_true, List.mem_drop_iff_getElem, List.length_map,
    List.length_range, List.getElem_map, List.getElem_range, Bool.not_eq_true', bmem]
  constructor
  · rintro h x ⟨j,hj,rfl⟩
    simpa using h ((n+1)/2+j) (by omega) (by omega)
  · intro h i hi hj
    have he : (n+1)/2 + (i-(n+1)/2) = i := by omega
    have hh := h (a i) ⟨i-(n+1)/2, by omega, congrArg a he⟩
    simpa using hh

set_option maxHeartbeats 1000000 in
theorem pdata (n : ℕ) (hn : n ≤ 97) : prefixList n = dataA.take n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ih' := ih (by omega)
    obtain ⟨h1,h2⟩ := dataCert ⟨n,by omega⟩
    change Admissible (dataA.take n) (dataA.getD n 0) at h1
    have ha := (adm n _).mp (ih' ▸ h1)
    have he : a n = dataA.getD n 0 := by
      refine le_antisymm ((greedy n).2 _ ha.1 ha.2) ?_
      by_contra! hlt
      let T := bs (a n)
      have hnT : num T = a n := Equiv.symm_apply_apply _ _
      have hs : T ⊆ cand n := by
        intro b hb
        have hnB : pw b ≤ a n := Nat.two_pow_le_of_mem_bitIndices (by simpa [T] using hb)
        simp only [cand, Finset.mem_filter, Finset.mem_range]
        refine ⟨(Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
          (lt_of_le_of_lt hnB (hlt.trans Nat.lt_log2_self)), ?_⟩
        rw [← ih']
        exact (free_list n b).mp ((greedy n).1.2 b hb)
      have hx := h2 T (Finset.mem_powerset.mpr hs) (by rwa [hnT])
      rw [hnT, ← ih'] at hx
      exact (greedy n).1.1 ((old_list n _).mpr hx)
    rw [pstep, ih', he, List.take_succ_eq_append_getElem (show n < dataA.length by change n < 97; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show n < dataA.length by change n < 97; omega)]

theorem dataEq {n : ℕ} (hn : n < 97) : a n = dataA.getD n 0 := by
  unfold a
  rw [pdata _ (by omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show n < n+1 by omega)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem dataStage : Stage 97 66 {32,33} := by
  have he : prefixList 97 = dataA := pdata 97 (by omega)
  have hB : ∀ i : Fin 97, dataA.getD i 0 < pw 66 := by decide +kernel
  have hS : ∀ b : Fin 66, pw b ∈ dataA := by decide +kernel
  have hF : ∀ b : Fin 66, (b.val = 32 ∨ b.val = 33) ↔ ((dataA.drop 49).all (fun x => !x.testBit b)) = true := by decide +kernel
  refine ⟨?_,?_,?_⟩
  · intro i hi b hb
    rw [dataEq hi] at hb
    have hu : pw b ≤ dataA.getD i 0 := Nat.two_pow_le_of_mem_bitIndices (by simpa using hb)
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (hu.trans_lt (hB ⟨i,hi⟩))
  · intro b hb
    rw [old_list, he]
    exact hS ⟨b,hb⟩
  · intro b
    rw [free_list, he]
    by_cases hb : b < 66
    · simpa [hb] using hF ⟨b,hb⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, hb, false_and, iff_false]
      omega

set_option maxHeartbeats 2000000 in
theorem initialBlock (k : ℕ) (h : 4 ≤ k) (hl : k < 8) : Block k := by
  interval_cases k
  · refine ⟨16,8,Or.inl ⟨⟨2,Or.inl rfl⟩,rfl⟩,by decide,?_,Tail.regular (on_not_odd 2 (by decide)) 0 (by decide) ?_⟩
    all_goals constructor <;> rw [dataEq (by omega)] <;> rfl
  · refine ⟨10,1,Or.inr ⟨on_not_odd 2 (by decide),rfl⟩,by decide,?_,
      Tail.special ⟨1,Or.inr rfl⟩ 4 5 11 (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide)) ?_ ?_ ?_⟩
    · constructor <;> rw [dataEq (by omega)] <;> rfl
    · exact ⟨33,by decide,dataEq (n := 33) (by decide)⟩
    · exact releaseNew (dataEq (n := 34) (by decide))
    · constructor <;> rw [dataEq (by omega)] <;> rfl
  · refine ⟨24,12,Or.inl ⟨⟨1,Or.inr rfl⟩,rfl⟩,by decide,?_,Tail.regular (on_not_odd 3 (by decide)) 2 (by decide) ?_⟩
    all_goals constructor <;> rw [dataEq (by omega)] <;> rfl
  · refine ⟨14,3,Or.inr ⟨on_not_odd 3 (by decide),rfl⟩,by decide,?_,
      Tail.special ⟨3,Or.inl rfl⟩ 6 7 15 (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide)) ?_ ?_ ?_⟩
    · constructor <;> rw [dataEq (by omega)] <;> rfl
    · exact ⟨45,by decide,dataEq (n := 45) (by decide)⟩
    · exact releaseNew (dataEq (n := 46) (by decide))
    · constructor <;> rw [dataEq (by omega)] <;> rfl

theorem initialHead : Head 8 :=
  ⟨32,Or.inl ⟨⟨3,Or.inl rfl⟩,rfl⟩,dataStage,fresh (dataEq (n := 48) (by decide)) (by decide)⟩

theorem grow (s : ℕ) : (∀ k, 4 ≤ k → k < 2*(s+4) → Block k) ∧ Head (2*(s+4)) := by
  induction s with
  | zero => exact ⟨initialBlock,initialHead⟩
  | succ s ih =>
    obtain ⟨r1,r2,hd⟩ := advance (m := s+4) (by omega) (ih.1 (s+4) (by omega) (by omega)) ih.2
    refine ⟨?_,by convert hd using 1 <;> omega⟩
    intro k hk hl
    by_cases he : k < 2*(s+4)
    · exact ih.1 k hk he
    · have hh : k = 2*(s+4) ∨ k = 2*(s+4)+1 := by omega
      rcases hh with rfl | rfl
      · exact r1
      · exact r2

theorem blocks {k : ℕ} (hk : 4 ≤ k) : Block k := (grow k).1 k hk (by omega)

def Conseq (v : ℕ) : Prop := ∃ x, v = pp x (x+1)

theorem conseq_pair {x y : ℕ} (h : x < y) : Conseq (pp x y) ↔ y = x+1 := by
  constructor
  · rintro ⟨k,hk⟩
    have hs := congrArg bs hk
    rw [bs_pp (by omega : x ≠ y), bs_pp (by omega : k ≠ k+1)] at hs
    have hx : x ∈ ({k,k+1} : Finset ℕ) := hs ▸ (by simp : x ∈ ({x,y} : Finset ℕ))
    have hy : y ∈ ({k,k+1} : Finset ℕ) := hs ▸ (by simp : y ∈ ({x,y} : Finset ℕ))
    simp at hx hy
    omega
  · rintro rfl; exact ⟨x,rfl⟩

@[simp] theorem conseq_pw (x : ℕ) : ¬Conseq (pw x) := by
  rintro ⟨k,h⟩
  have hs := congrArg bs h
  rw [bs_pw, bs_pp (by omega : k ≠ k+1)] at hs
  have h₁ : k ∈ ({x} : Finset ℕ) := hs.symm ▸ (by simp : k ∈ ({k,k+1} : Finset ℕ))
  have h₂ : k+1 ∈ ({x} : Finset ℕ) := hs.symm ▸ (by simp : k+1 ∈ ({k,k+1} : Finset ℕ))
  simp at h₁ h₂
  omega

set_option maxHeartbeats 2000000 in
theorem blockTerms {k l : ℕ} (hk : 8 ≤ k) (hl : l < 12) : IsTerm (12*k+(l+1)) ↔ l = 0 ∧ on k := by
  obtain ⟨b,d,hb,hd,r,tl⟩ := blocks (by omega : 4 ≤ k)
  have hb' := hb.bound
  have front : Conseq (a (12*k+1)) ↔ on k := by
    rw [r.one, conseq_pair (by omega)]
    rcases hb with ⟨h,rfl⟩ | ⟨h,rfl⟩
    · simp [h]
    · simp [h]; omega
  have second : ¬Conseq (a (12*k+5)) := by rw [r.five, conseq_pair (by omega)]; omega
  change Conseq (a (12*k+(l+1))) ↔ _
  cases tl with
  | regular _ h hh v =>
    have h3 : ¬Conseq (a (12*k+7)) := by
      rw [show 12*k+7 = 12*k+6+1 by omega, v.one, conseq_pair (by omega)]; omega
    have h4 : ¬Conseq (a (12*k+11)) := by
      rw [show 12*k+11 = 12*k+6+5 by omega, v.five, conseq_pair (by omega)]; omega
    have v2 := v.two; have v3 := v.three; have v4 := v.four; have v6 := v.six
    simp only [Nat.add_assoc] at v2 v3 v4 v6
    interval_cases l <;> simp [front, second, h3, h4, r.two, r.three, r.four, r.six, v2, v3, v4, v6]
  | special _ f g h hfg _ hh _ hc _ _ v =>
    have h3 : ¬Conseq (a (12*k+7)) := by
      rw [show 12*k+7 = 12*k+6+1 by omega, v.one, conseq_pair hfg]; omega
    have h4 : ¬Conseq (a (12*k+9)) := by
      rw [show 12*k+9 = 12*k+6+3 by omega, v.three, conseq_pair (by omega)]; omega
    have v2 := v.two; have v4 := v.four; have v5 := v.five; have v6 := v.six
    simp only [Nat.add_assoc] at v2 v4 v5 v6
    interval_cases l <;> simp [front, second, h3, h4, r.two, r.three, r.four, r.six, v2, v4, v5, v6]

def early : List ℕ := [5,9,25,37,49,67,73,91]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem earlyTerms {n : ℕ} (hn : n < 97) : IsTerm n ↔ n ∈ early := by
  have hB : ∀ i : Fin 97, dataA.getD i 0 < pw 66 := by decide +kernel
  have hE : ∀ i : Fin 97, (∃ k : Fin 66, dataA.getD i 0 = pp k (k.val+1)) ↔ i.val ∈ early := by decide +kernel
  change Conseq (a n) ↔ _
  rw [dataEq hn, ← hE ⟨n,hn⟩]
  constructor
  · rintro ⟨k,hk⟩
    have hx : pw k ≤ dataA.getD n 0 := by rw [hk]; exact Nat.le_add_right _ _
    have hb := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (hx.trans_lt (hB ⟨n,hn⟩))
    exact ⟨⟨k,hb⟩,hk⟩
  · rintro ⟨k,hk⟩; exact ⟨k,hk⟩

theorem on_large {k : ℕ} (h : 8 ≤ k) : on k ↔ ∃ j, k = 8*2^j ∨ k = 12*2^j := by
  constructor
  · rintro ⟨j,hj | hj⟩
    · have h3 : 3 ≤ j := by
        by_contra! hu
        interval_cases j <;> norm_num at hj <;> omega
      refine ⟨j-3, Or.inl ?_⟩
      rw [show j = 3+(j-3) by omega, pow_add] at hj
      exact hj
    · have h2 : 2 ≤ j := by
        by_contra! hu
        interval_cases j <;> norm_num at hj <;> omega
      refine ⟨j-2, Or.inr ?_⟩
      rw [show j = 2+(j-2) by omega, pow_add] at hj
      simpa [← Nat.mul_assoc] using hj
  · rintro ⟨j,rfl | rfl⟩
    · exact ⟨3+j, Or.inl (by rw [pow_add]; rfl)⟩
    · exact ⟨2+j, Or.inr (by rw [pow_add, ← Nat.mul_assoc]; rfl)⟩

theorem allTerms (n : ℕ) : IsTerm n ↔ n ∈ early ∨ ∃ j : ℕ, n = 96*2^j+1 ∨ n = 144*2^j+1 := by
  by_cases hn : n < 97
  · rw [earlyTerms hn]
    have hf : ¬∃ j : ℕ, n = 96*2^j+1 ∨ n = 144*2^j+1 := by
      rintro ⟨j,h | h⟩ <;> have hp : 0 < (2:ℕ)^j := by positivity
      all_goals omega
    simp [hf]
  · have hne : n ∉ early := by simp [early]; omega
    rw [or_iff_right hne]
    let k := (n-1)/12
    let l := (n-1)%12
    have hk : 8 ≤ k := by dsimp [k]; omega
    have hl : l < 12 := by dsimp [l]; omega
    have he : n = 12*k+(l+1) := by dsimp [k,l]; omega
    rw [he, blockTerms hk hl, on_large hk]
    constructor
    · rintro ⟨hz,j,h | h⟩ <;> exact ⟨j, by omega⟩
    · rintro ⟨j,h | h⟩ <;> exact ⟨by omega, j, by omega⟩

def idx (n : ℕ) : ℕ :=
  if n < 8 then early.getD n 0 else
    (if (n-8)%2=0 then 96 else 144) * 2^((n-8)/2) + 1

theorem idxdiff (j : ℕ) : idx (9+j) = idx (8+j) + 48*2^(j/2) := by
  unfold idx
  rw [if_neg (show ¬9+j<8 by omega), if_neg (show ¬8+j<8 by omega),
    show 9+j-8 = j+1 by omega, show 8+j-8 = j by omega]
  by_cases h : j % 2 = 0
  · rw [if_pos h, if_neg (show ¬(j+1)%2=0 by omega), show (j+1)/2 = j/2 by omega]
    ring
  · rw [if_neg h, if_pos (show (j+1)%2=0 by omega), show (j+1)/2 = j/2+1 by omega, pow_succ]
    ring

theorem idxmono : StrictMono idx := by
  apply strictMono_nat_of_lt_succ
  intro i
  by_cases h : i < 8
  · interval_cases i <;> decide
  · have he := idxdiff (i-8)
    rw [show 9+(i-8)=i+1 by omega, show 8+(i-8)=i by omega] at he
    rw [he]
    have : 0 < 48*2^((i-8)/2) := by positivity
    omega

theorem idxrange (n : ℕ) : (∃ i, idx i = n) ↔ n ∈ early ∨ ∃ j : ℕ, n = 96*2^j+1 ∨ n = 144*2^j+1 := by
  constructor
  · rintro ⟨i,rfl⟩
    by_cases hi : i < 8
    · left; interval_cases i <;> decide
    · right
      unfold idx
      rw [if_neg hi]
      split <;> exact ⟨_, by tauto⟩
  · rintro (he | ⟨j,h | h⟩)
    · simp [early] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩ | exact ⟨4,rfl⟩ | exact ⟨5,rfl⟩ | exact ⟨6,rfl⟩ | exact ⟨7,rfl⟩
    · refine ⟨8+2*j,?_⟩
      rw [idx, if_neg (by omega), show 8+2*j-8 = 2*j by omega, if_pos (by omega), show 2*j/2=j by omega, h]
    · refine ⟨9+2*j,?_⟩
      rw [idx, if_neg (by omega), show 9+2*j-8 = 2*j+1 by omega, if_neg (by omega), show (2*j+1)/2=j by omega, h]

theorem nth_unique {f : ℕ → ℕ} {p : ℕ → Prop} (hf : StrictMono f) (hr : Set.range f = Set.ofPred p) :
    Nat.nth p = f := by
  have hi : (Set.ofPred p).Infinite := hr ▸ Set.infinite_range_of_injective hf.injective
  have hg := Nat.nth_strictMono hi
  have hrg := Nat.range_nth_of_infinite hi
  funext i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have e1 : ∃ j, f j = Nat.nth p i := by
      rw [← Set.mem_range, hr, ← hrg]
      exact ⟨i,rfl⟩
    have e2 : ∃ k, Nat.nth p k = f i := by
      rw [← Set.mem_range, hrg, ← hr]
      exact ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := e1
    obtain ⟨k,hk⟩ := e2
    have hj' : i ≤ j := by
      by_contra! h
      have := hg h
      rw [ih j h, ← hj] at this
      omega
    have hk' : i ≤ k := by
      by_contra! h
      have := hf h
      rw [← ih k h, hk] at this
      omega
    exact le_antisymm (by simpa only [hk] using hg.monotone hk') (by simpa only [hj] using hf.monotone hj')
end OMA

theorem OMA.solution : type_of% @OMA.S_oeis_a354775.main := by
  have h : Nat.nth IsTerm = OMA.idx := OMA.nth_unique OMA.idxmono (by
    ext n
    exact (OMA.idxrange n).trans (OMA.allTerms n).symm)
  intro j
  rw [h]
  exact OMA.idxdiff j
