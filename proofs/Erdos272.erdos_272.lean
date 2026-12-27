import FormalConjectures.ErdosProblems.«272»

/-!
# Erdős 272 的有限转移公式

每一步读一个位置的成员向量。两行的公共位置只能形成一个等差数列的前缀，
所以一旦公差失配就可以永久丢弃该状态。转移在有限集上取并，所有产生同一
状态的历史只处理一次。终态只检查非空和区分标志。这里给出精确递推值，
没有假定 Szabó 下界处处取等。
-/

open Finset

namespace APTransfer

/-- 逐点扫描时，每一对下标只保留公共位置和是否已经分离的标志。
对角线固定为空，故状态不存储各行本身。 -/
abbrev State (k : ℕ) := Fin k → Fin k → Finset ℕ × Bool

def regular (s : Finset ℕ) : Bool :=
  decide (s = ∅ ∨ ∃ a ∈ s, ∃ b ∈ s,
    s = (range s.card).image fun i => a + i * (b - a))

def advance {k : ℕ} (x : ℕ) (q : State k) (v : Finset (Fin k)) : State k :=
  fun i j =>
    (if i ≠ j ∧ i ∈ v ∧ j ∈ v then insert x (q i j).1 else (q i j).1,
     (q i j).2 || !(decide (i ∈ v ↔ j ∈ v)))

def layers (k : ℕ) : ℕ → Finset (State k)
  | 0 => {fun _ _ => (∅, false)}
  | n+1 =>
    ((layers k n).biUnion fun q => univ.image (advance (n+1) q)).filter
      fun r => ∀ i j, regular (r i j).1 = true

def accepts (n k : ℕ) : Bool :=
  decide (∃ q ∈ layers k n, ∀ i j, i ≠ j →
    (q i j).1 ≠ ∅ ∧ (q i j).2 = true)

abbrev Good (s : Finset ℕ) := ∃ l > 0, (s : Set ℕ).IsAPOfLength l

lemma good_iff (s : Finset ℕ) :
    Good s ↔ 0 < #s ∧ ∃ a d : ℕ, s = (range #s).image (fun i => a + i * d) := by
  constructor
  · rintro ⟨l, hl, a, d, hc, he⟩
    have e : (#s : ℕ∞) = l := by simpa using hc
    rw [← e] at hl he
    refine ⟨by exact_mod_cast hl, a, d, ?_⟩
    ext x
    change x ∈ (s : Set ℕ) ↔ _
    rw [he]
    simp
  · rintro ⟨hp, a, d, he⟩
    refine ⟨#s, by exact_mod_cast hp, a, d, by simp, ?_⟩
    ext x
    simp only [mem_coe]
    conv => lhs; rw [he]
    simp

lemma regular_iff (s : Finset ℕ) : regular s = true ↔ s = ∅ ∨ Good s := by
  rw [regular, decide_eq_true_eq, good_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨a, ha, b, _, he⟩
    exact ⟨card_pos.mpr ⟨a, ha⟩, a, b-a, he⟩
  · rintro ⟨hp, a, d, he⟩
    have ha : a ∈ s := by
      rw [he]
      exact mem_image.mpr ⟨0, mem_range.mpr hp, by simp⟩
    by_cases h : 1 < #s
    · have hb : a + d ∈ s := by
        rw [he]
        exact mem_image.mpr ⟨1, mem_range.mpr h, by simp⟩
      exact ⟨a, ha, a+d, hb, by simpa using he⟩
    · refine ⟨a, ha, a, ha, ?_⟩
      have hc : #s = 1 := by omega
      simpa [hc] using he

lemma good_ne {s : Finset ℕ} (h : Good s) : s ≠ ∅ :=
  card_pos.mp ((good_iff s).mp h).1 |>.ne_empty

lemma drop_last {s : Finset ℕ} {x : ℕ} (hx : ∀ y ∈ s, y < x)
    (h : Good (insert x s)) : s = ∅ ∨ Good s := by
  by_cases hs : s = ∅
  · exact .inl hs
  right
  obtain ⟨_, a, d, he⟩ := (good_iff _).mp h
  have hn : x ∉ s := fun hm => lt_irrefl _ (hx x hm)
  rw [card_insert_of_notMem hn] at he
  have htop : a + #s * d = x := by
    have hm : a + #s * d ∈ insert x s := by
      rw [he]
      exact mem_image.mpr ⟨#s, mem_range.mpr (by omega), rfl⟩
    have hx' : x ∈ (range (#s + 1)).image (fun i => a + i * d) :=
      he ▸ mem_insert_self _ _
    obtain ⟨i, hi, hi'⟩ := mem_image.mp hx'
    have hl : x ≤ a + #s * d := hi' ▸ Nat.add_le_add_left (Nat.mul_le_mul_right d
      (Nat.le_of_lt_succ (mem_range.mp hi))) a
    exact (mem_insert.mp hm).resolve_right fun hz => (hx _ hz).not_ge hl
  have hne : d ≠ 0 := by
    intro hd
    obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    have hm := he ▸ (mem_insert_of_mem hy : y ∈ insert x s)
    obtain ⟨i, _, hi⟩ := mem_image.mp hm
    simp [hd] at hi htop
    exact (hx _ hy).ne (hi.symm.trans htop)
  refine (good_iff _).mpr ⟨card_pos.mpr (nonempty_iff_ne_empty.mpr hs), a, d, ?_⟩
  ext y
  constructor
  · intro hy
    have hm := he ▸ (mem_insert_of_mem hy : y ∈ insert x s)
    obtain ⟨i, hi, hi'⟩ := mem_image.mp hm
    refine mem_image.mpr ⟨i, mem_range.mpr ?_, hi'⟩
    have : i ≠ #s := fun h => (hx _ hy).ne (hi'.symm.trans (by rw [h, htop]))
    simp only [mem_range] at hi
    omega
  · intro hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    have hm : a + i * d ∈ insert x s := by
      rw [he]
      exact mem_image.mpr ⟨i, mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi)), rfl⟩
    exact (mem_insert.mp hm).resolve_left (ne_of_lt (htop ▸ Nat.add_lt_add_left
      (Nat.mul_lt_mul_of_pos_right (mem_range.mp hi) (Nat.pos_of_ne_zero hne)) a))


variable {k n : ℕ}

def profile (f : Fin k → Finset ℕ) : State k := fun i j =>
  (if i = j then ∅ else f i ∩ f j, decide (f i ≠ f j))

def addPoint (n : ℕ) (f : Fin k → Finset ℕ) (v : Finset (Fin k)) :=
  fun i => if i ∈ v then insert (n+1) (f i) else f i

def Bounded (n : ℕ) (f : Fin k → Finset ℕ) := ∀ i, f i ⊆ Icc 1 n

lemma fresh {f : Fin k → Finset ℕ} (h : Bounded n f) (i : Fin k) :
    n+1 ∉ f i := fun hm => (Nat.not_succ_le_self n) (mem_Icc.mp (h i hm)).2

lemma advance_eq {f : Fin k → Finset ℕ} (h : Bounded n f) (v : Finset (Fin k)) :
    advance (n+1) (profile f) v = profile (addPoint n f v) := by
  funext i j
  have hi := fresh h i
  have hj := fresh h j
  apply Prod.ext
  · ext x
    simp only [profile, advance, addPoint]
    split_ifs <;> simp only [mem_insert, mem_inter, notMem_empty] <;> grind
  · have he : addPoint n f v i = addPoint n f v j ↔
        f i = f j ∧ (i ∈ v ↔ j ∈ v) := by
      simp only [addPoint]
      have hin : insert (n+1) (f i) = insert (n+1) (f j) → f i = f j := by
        intro heq
        simpa [hi, hj] using congrArg (fun z : Finset ℕ => z.erase (n+1)) heq
      have h1 : insert (n+1) (f i) ≠ f j := fun e => hj (e ▸ mem_insert_self _ _)
      have h2 : f i ≠ insert (n+1) (f j) := fun e => hi (e.symm ▸ mem_insert_self _ _)
      split_ifs <;> grind
    simp [advance, profile, he]

lemma add_bounded {f : Fin k → Finset ℕ} (h : Bounded n f) (v : Finset (Fin k)) :
    Bounded (n+1) (addPoint n f v) := by
  intro i y hy
  have hb : ∀ z ∈ f i, 1 ≤ z ∧ z ≤ n := fun _ hz => mem_Icc.mp (h i hz)
  simp only [addPoint] at hy
  rw [mem_Icc]
  split_ifs at hy <;> grind

lemma sound {q : State k} (hq : q ∈ layers k n) :
    ∃ f, Bounded n f ∧ q = profile f ∧ ∀ i j, regular (q i j).1 = true := by
  induction n generalizing q with
  | zero =>
    simp only [layers, mem_singleton] at hq
    subst q
    exact ⟨fun _ => ∅, fun _ => empty_subset _, by funext i j; simp [profile],
      fun _ _ => (regular_iff _).mpr (.inl rfl)⟩
  | succ n ih =>
    rw [layers, mem_filter, mem_biUnion] at hq
    obtain ⟨⟨p, hp, hm⟩, hr⟩ := hq
    obtain ⟨v, _, rfl⟩ := mem_image.mp hm
    obtain ⟨f, hf, rfl, _⟩ := ih hp
    exact ⟨addPoint n f v, add_bounded hf v, advance_eq hf v, hr⟩

lemma peel {f : Fin k → Finset ℕ} (hf : Bounded (n+1) f)
    (hr : ∀ i j, regular (profile f i j).1 = true) :
    ∃ g v, Bounded n g ∧ f = addPoint n g v ∧ ∀ i j, regular (profile g i j).1 = true := by
  let g := fun i => (f i).erase (n+1)
  let v := univ.filter fun i => n+1 ∈ f i
  have hg : Bounded n g := by
    intro i x hx
    obtain ⟨h1, h2⟩ := mem_erase.mp hx
    have := mem_Icc.mp (hf i h2)
    rw [mem_Icc]
    omega
  have he : f = addPoint n g v := by
    funext i
    by_cases hi : n+1 ∈ f i
    · simp [addPoint, v, g, hi]
    · simp [addPoint, v, g, hi]
  have ep : profile f = advance (n+1) (profile g) v := by
    rw [advance_eq hg, ← he]
  refine ⟨g, v, hg, he, ?_⟩
  intro i j
  have hp := hr i j
  rw [ep] at hp
  simp only [advance] at hp
  split_ifs at hp with h
  · rw [regular_iff] at hp ⊢
    rcases hp with h0 | h0
    · simp at h0
    apply drop_last _ h0
    intro y hy
    simp only [profile, if_neg h.1, mem_inter] at hy
    exact Nat.lt_succ_of_le (mem_Icc.mp (hg i hy.1)).2
  · exact hp

lemma complete {f : Fin k → Finset ℕ} (hf : Bounded n f)
    (hr : ∀ i j, regular (profile f i j).1 = true) : profile f ∈ layers k n := by
  induction n generalizing f with
  | zero =>
    have he : ∀ i, f i = ∅ := fun i => by simpa using hf i
    rw [layers, mem_singleton]
    funext i j
    simp [profile, he]
  | succ n ih =>
    obtain ⟨g, v, hg, he, hp⟩ := peel hf hr
    rw [layers, mem_filter]
    refine ⟨mem_biUnion.mpr ⟨profile g, ih hg hp, mem_image.mpr ⟨v, mem_univ _, ?_⟩⟩, hr⟩
    rw [advance_eq hg, ← he]

lemma accepts_iff : accepts n k = true ↔
    ∃ A, Erdos272.IsArithInterSet n A ∧ #A = k := by
  rw [accepts, decide_eq_true_eq]
  constructor
  · rintro ⟨q, hq, ha⟩
    obtain ⟨f, hf, rfl, hr⟩ := sound hq
    have hinj : Function.Injective f := by
      intro i j he
      by_contra h
      have h' := (ha i j h).2
      simp [profile, he] at h'
    refine ⟨univ.image f, ⟨?_, ?_⟩, by rw [card_image_of_injective _ hinj]; simp⟩
    · intro s hs
      obtain ⟨i, _, rfl⟩ := mem_image.mp hs
      exact mem_powerset.mpr (hf i)
    · intro s hs t ht hne
      obtain ⟨i, _, rfl⟩ := mem_image.mp hs
      obtain ⟨j, _, rfl⟩ := mem_image.mp ht
      have hij : i ≠ j := fun e => hne (congrArg f e)
      have hg := ((regular_iff _).mp (hr i j)).resolve_left (ha i j hij).1
      simpa only [profile, if_neg hij] using hg
  · rintro ⟨A, ⟨hsub, hpair⟩, rfl⟩
    let e := A.equivFin.symm
    let f := fun i => (e i).val
    have hf : Bounded n f := fun i => mem_powerset.mp (hsub (e i).property)
    have hi : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
    have hg : ∀ i j, i ≠ j → Good (f i ∩ f j) :=
      fun i j hij => hpair (e i).property (e j).property (hi.ne hij)
    refine ⟨profile f, complete hf ?_, ?_⟩
    · intro i j
      rw [regular_iff]
      by_cases h : i = j
      · simp [profile, h]
      · exact Or.inr (by simpa only [profile, if_neg h] using hg i j h)
    · intro i j h
      simp only [profile, if_neg h, decide_eq_true_eq]
      exact ⟨good_ne (hg i j h), hi.ne h⟩

lemma count_eq (n b : ℕ) (hb : ∀ A, Erdos272.IsArithInterSet n A → #A ≤ b) :
    Erdos272.maxArithInterCard n =
      #((range b).filter fun i => accepts n (i+1) = true) := by
  let sizes := {m : ℕ | ∃ A, Erdos272.IsArithInterSet n A ∧ #A = m}
  have hsub : sizes ⊆ Set.Iic b := by
    rintro _ ⟨A, hA, rfl⟩
    exact hb A hA
  have hn : sizes.Nonempty := ⟨0, ∅, ⟨empty_subset _, by simp⟩, rfl⟩
  have hm := hn.csSup_mem ((Set.finite_Iic b).subset hsub)
  have he : ((range b).filter fun i => accepts n (i+1) = true) = range (sSup sizes) := by
    ext i
    rw [mem_filter, mem_range, mem_range, accepts_iff]
    constructor
    · rintro ⟨_, hi⟩
      exact Nat.lt_of_succ_le (le_csSup (bddAbove_Iic.mono hsub) (show i+1 ∈ sizes from hi))
    · intro hi
      refine ⟨hi.trans_le (hsub hm), ?_⟩
      obtain ⟨A, hA, ha⟩ := hm
      obtain ⟨B, hB, heq⟩ := exists_subset_card_eq (show i+1 ≤ #A by omega)
      exact ⟨B, ⟨hB.trans hA.1, hA.2.mono (show (B : Set (Finset ℕ)) ⊆ A from hB)⟩, heq⟩
  rw [he, card_range]
  unfold Erdos272.maxArithInterCard
  congr 1
  ext i
  simp [sizes, eq_comm]

/-- 所有可用前缀都能用首项、第二项和长度编码。 -/
def codes (n : ℕ) : Finset (Finset ℕ) :=
  let r := range (n+1)
  (r ×ˢ r ×ˢ r).image fun p =>
    (range p.2.2).image fun i => p.1 + i * (p.2.1 - p.1)

lemma mem_codes {s : Finset ℕ} (hs : s ⊆ Icc 1 n) (hr : regular s = true) :
    s ∈ codes n := by
  rw [regular, decide_eq_true_eq] at hr
  apply mem_image.mpr
  rcases hr with rfl | ⟨a, ha, b, hb, he⟩
  · exact ⟨(0, 0, 0), by simp, by simp⟩
  · have hc : #s ≤ n := by simpa using card_le_card hs
    refine ⟨(a, b, #s), ?_, he.symm⟩
    simp only [mem_product, mem_range_succ_iff]
    exact ⟨(mem_Icc.mp (hs ha)).2, (mem_Icc.mp (hs hb)).2, hc⟩

lemma codes_bound (n : ℕ) : #(codes n) ≤ (n+1)^3 := by
  unfold codes
  refine card_image_le.trans ?_
  simp only [card_product, card_range]
  exact le_of_eq (by ring)

def cutoff (n : ℕ) := 1 + ∑ m ∈ range n, #(codes m)

/-- 只有同时出现两种后继的前缀才增加行数。这样的前缀恰是两行在
上一层的交集，所以必须能用该层的三元组编码。 -/
lemma row_bound {f : Fin k → Finset ℕ} (hf : Bounded n f)
    (hr : ∀ i j, regular (profile f i j).1 = true) :
    #(univ.image f) ≤ cutoff n := by
  induction n generalizing f with
  | zero =>
    have he : ∀ i, f i = ∅ := fun i => by simpa using hf i
    have hs : univ.image f ⊆ ({∅} : Finset (Finset ℕ)) := by
      intro s h
      obtain ⟨i, _, rfl⟩ := mem_image.mp h
      simp [he]
    simpa [cutoff] using card_le_card hs
  | succ n ih =>
    obtain ⟨g, v, hg, rfl, hp⟩ := peel hf hr
    let L := (univ \ v).image g
    let R := v.image g
    have hs : univ.image (addPoint n g v) ⊆ L ∪ R.image (insert (n+1)) := by
      intro s h
      obtain ⟨i, _, rfl⟩ := mem_image.mp h
      by_cases hi : i ∈ v
      · rw [addPoint, if_pos hi]
        exact mem_union_right _ (mem_image.mpr ⟨g i, mem_image_of_mem g hi, rfl⟩)
      · rw [addPoint, if_neg hi]
        exact mem_union_left _ (mem_image_of_mem g (mem_sdiff.mpr ⟨mem_univ _, hi⟩))
    have hu : L ∪ R ⊆ univ.image g := by
      apply union_subset
      · exact image_mono g (subset_univ (univ \ v))
      · exact image_mono g (subset_univ v)
    have hc : L ∩ R ⊆ codes n := by
      intro s h
      obtain ⟨h1, h2⟩ := mem_inter.mp h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h1
      obtain ⟨j, hj, he⟩ := mem_image.mp h2
      have hij : i ≠ j := fun e => (mem_sdiff.mp hi).2 (e.symm ▸ hj)
      apply mem_codes (hg i)
      simpa [profile, hij, he] using hp i j
    calc
      _ ≤ #L + #(R.image (insert (n+1))) := (card_le_card hs).trans (card_union_le _ _)
      _ ≤ #L + #R := Nat.add_le_add_left card_image_le _
      _ = #(L ∪ R) + #(L ∩ R) := (card_union_add_card_inter L R).symm
      _ ≤ cutoff n + #(codes n) :=
        Nat.add_le_add ((card_le_card hu).trans (ih hg hp)) (card_le_card hc)
      _ = cutoff (n+1) := by simp [cutoff, sum_range_succ, add_assoc]

lemma size_bound (A : Finset (Finset ℕ)) (h : Erdos272.IsArithInterSet n A) :
    #A ≤ min (2^n) (cutoff n) := by
  refine le_min (by simpa using card_le_card h.1) ?_
  have hp := accepts_iff.mpr (show ∃ B, Erdos272.IsArithInterSet n B ∧ #B = #A from ⟨A, h, rfl⟩)
  rw [accepts, decide_eq_true_eq] at hp
  obtain ⟨q, hq, ha⟩ := hp
  obtain ⟨f, hf, rfl, hr⟩ := sound hq
  have hinj : Function.Injective f := by
    intro i j he
    by_contra hne
    have h' := (ha i j hne).2
    simp [profile, he] at h'
  simpa [card_image_of_injective _ hinj] using row_bound hf hr

end APTransfer

/-- 对每个行数做布尔转移，求存在可接受终态的正行数个数。 -/
def OMA.answer : ℕ → ℕ := fun n =>
  #((range (min (2^n) (APTransfer.cutoff n))).filter fun i =>
      APTransfer.accepts n (i+1) = true)

theorem OMA.solution : Erdos272.erdos_272.answer = OMA.answer → type_of% @Erdos272.erdos_272 := by
  intro h
  rw [h]
  intro n _
  exact APTransfer.count_eq n _ APTransfer.size_bound

