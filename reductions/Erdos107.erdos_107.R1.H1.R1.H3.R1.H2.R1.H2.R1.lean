import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H3_R1_H2_R1

-- Reduction Erdos107.erdos_107.R1.H1.R1.H3.R1.H2.R1.H2.R1 of step Erdos107.erdos_107.R1.H1.R1.H3.R1.H2.R1.H2
-- Credit: @winsid96

/-!
# Growing sets that avoid complementary chains

For each pair a < b of positive indices assign an integer F(a,b).
Every cup with these endpoints has size at most F(a,b), and every
cap has size at most r+3-F(a,b). Call a pair of such chains tight
if both bounds are attained.

Two chains with common endpoints and opposite signs form a polygon.
Conversely, split a polygon at its leftmost and rightmost points.
Its two chains intersect in exactly two points. Thus, if neither
target exists, we can take F to be the longest cup length, and an
(r+1)-gon exists in S exactly when S contains a tight pair.

An r-cup in a tight-pair-free set A has no point of A above its
chord between the endpoints. Among all points above this chord,
any two give opposite signs on the outer triples. Otherwise a
four-point cap would violate the complementary bound.

The remaining questions ask for some set of size m+1 avoiding all
tight pairs, given one of size m containing an r-cup. The larger
set may differ from A at many points. H1 handles short caps. H2
handles a cap of size r+1 whose chord has no point below it in
its interval.

Source: https://www.erdosproblems.com/107
-/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R1_H2_R1_H2_R1

open Finset

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/Erdos107.erdos_107.R2.H2.R1.H2.R1.lean#L65-L77 (via LTS Wiki)
private lemma between_pos_iff {u v w a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (heq : c * v = a * u + b * w) (hsame : 0 < u ↔ 0 < w) : 0 < u ↔ 0 < v := by
  by_cases hu : 0 < u
  · have hw : 0 < w := hsame.mp hu
    have hv : 0 < v := by
      by_contra! hv
      linarith [mul_nonpos_of_nonneg_of_nonpos hc.le hv, mul_pos ha hu, mul_pos hb hw]
    exact iff_of_true hu hv
  · have hw : w ≤ 0 := le_of_not_gt fun hw => hu (hsame.mpr hw)
    have hv : ¬ 0 < v := fun hv =>
      by linarith [mul_pos hc hv, mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt hu),
        mul_nonpos_of_nonneg_of_nonpos hb.le hw]
    exact iff_of_false hu hv

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/Erdos107.erdos_107.R2.H2.R1.H2.R1.lean#L79-L98 (via LTS Wiki)
private lemma signotope_four_real (p q r s : ℝ × ℝ)
    (hpq : p.1 < q.1) (hqr : q.1 < r.1) (hrs : r.1 < s.1) :
    let d1 := (q.1 - p.1) * (r.2 - q.2) - (q.2 - p.2) * (r.1 - q.1)
    let d2 := (q.1 - p.1) * (s.2 - q.2) - (q.2 - p.2) * (s.1 - q.1)
    let d3 := (r.1 - p.1) * (s.2 - r.2) - (r.2 - p.2) * (s.1 - r.1)
    let d4 := (r.1 - q.1) * (s.2 - r.2) - (r.2 - q.2) * (s.1 - r.1)
    ((0 < d1 ↔ 0 < d3) → (0 < d1 ↔ 0 < d2)) ∧
    ((0 < d1 ↔ 0 < d4) → (0 < d1 ↔ 0 < d2)) ∧
    ((0 < d1 ↔ 0 < d4) → (0 < d1 ↔ 0 < d3)) ∧
    ((0 < d2 ↔ 0 < d4) → (0 < d2 ↔ 0 < d3)) := by
  dsimp only
  refine ⟨
    between_pos_iff (a := s.1 - p.1) (b := q.1 - p.1) (c := r.1 - p.1)
      (by linarith) (by linarith) (by linarith) (by ring),
    between_pos_iff (a := s.1 - q.1) (b := q.1 - p.1) (c := r.1 - q.1)
      (by linarith) (by linarith) (by linarith) (by ring),
    between_pos_iff (a := s.1 - r.1) (b := r.1 - p.1) (c := r.1 - q.1)
      (by linarith) (by linarith) (by linarith) (by ring),
    between_pos_iff (a := s.1 - r.1) (b := s.1 - p.1) (c := s.1 - q.1)
      (by linarith) (by linarith) (by linarith) (by ring)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/Erdos107.erdos_107.R1.H1.R1.H2.R2.lean#L39-L45 (via LTS Wiki)
private lemma packet_of_signotope {A B C D : Prop} [Decidable A] [Decidable B]
    [Decidable C] [Decidable D]
    (h : ((A ↔ C) → (A ↔ B)) ∧ ((A ↔ D) → (A ↔ B)) ∧ ((A ↔ D) → (A ↔ C)) ∧ ((B ↔ D) → (B ↔ C))) :
    (decide A = decide B ∧ decide B = decide C) ∨
    (decide A = decide B ∧ decide C = decide D) ∨
    (decide B = decide C ∧ decide C = decide D) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hD : D <;> simp_all

variable {N : ℕ} [NeZero N] {g : Fin N → Fin N → Fin N → Bool}

lemma packet (h : (∃ X Y : Fin N → ℝ,
      (∀ i j, 0 < i → i < j → X i < X j) ∧
      ∀ a b c, 0 < a → a < b → b < c →
        let delta := (X b-X a)*(Y c-Y a)-(Y b-Y a)*(X c-X a)
        delta ≠ 0 ∧ g a b c = decide (0 < delta))) :
    ∀ a b c d, 0 < a → a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d) := by
  obtain ⟨X,Y,mono,det⟩ := h
  have turn (i j k : Fin N) (hi : 0 < i) (ij : i < j) (jk : j < k) :
      g i j k = decide (0 < (X j-X i)*(Y k-Y j)-(Y j-Y i)*(X k-X j)) := by
    rw [(det i j k hi ij jk).2]
    have e : (X j-X i)*(Y k-Y i)-(Y j-Y i)*(X k-X i) =
        (X j-X i)*(Y k-Y j)-(Y j-Y i)*(X k-X j) := by ring
    rw [e]
  intro a b c d oa ab bc cd
  rw [turn a b c oa ab bc,turn a b d oa ab (bc.trans cd),
    turn a c d oa (ab.trans bc) cd,turn b c d (oa.trans ab) bc cd]
  exact packet_of_signotope (signotope_four_real (X a,Y a) (X b,Y b) (X c,Y c) (X d,Y d)
    (mono _ _ oa ab) (mono _ _ (oa.trans ab) bc) (mono _ _ ((oa.trans ab).trans bc) cd))

lemma packet_middle (hp : ∀ a b c d, 0 < a → a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d))
    {a b c d : Fin N} (oa : 0 < a) (ab : a < b) (bc : b < c) (cd : c < d)
    (diff : g a b d ≠ g a c d) : g a b c = g a b d ∧ g b c d = g a c d := by
  rcases hp a b c d oa ab bc cd with h|h|h
  · exact (diff h.2).elim
  · exact ⟨h.1,h.2.symm⟩
  · exact (diff h.1).elim

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.lean#L187-L286 (via LTS Wiki)
-- Adapted to any number of points, using the full ordered polygon criterion.
theorem joined (hp : ∀ a b c d, 0 < a → a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d))
    {a b : Fin N} (oa : 0 < a) (hab : a < b) (U L : Finset (Fin N))
    (haU : a ∈ U) (hbU : b ∈ U) (haL : a ∈ L) (hbL : b ∈ L)
    (hbndU : ∀ x ∈ U, a ≤ x ∧ x ≤ b) (hbndL : ∀ x ∈ L, a ≤ x ∧ x ≤ b)
    (hU : ∀ p ∈ U, ∀ q ∈ U, ∀ r ∈ U, p < q → q < r → g p q r = true)
    (hL : ∀ p ∈ L, ∀ q ∈ L, ∀ r ∈ L, p < q → q < r → g p q r = false) :
    (U ∪ L).card + 2 = U.card + L.card ∧ 0 ∉ U ∪ L ∧
    (∀ i ∈ U ∪ L, ∀ j ∈ U ∪ L, ∀ k ∈ U ∪ L, ∀ l ∈ U ∪ L,
      i < j → j < k → k < l → g i j k = g i j l ∧ g i k l = g j k l) := by
  have hinter : U ∩ L = {a, b} := by
    ext p
    simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hpU, hpL⟩
      by_contra hne
      push Not at hne
      have hpa : a < p := lt_of_le_of_ne (hbndU p hpU).1 (Ne.symm hne.1)
      have hpb : p < b := lt_of_le_of_ne (hbndU p hpU).2 hne.2
      have ht : g a p b = true := hU a haU p hpU b hbU hpa hpb
      have hf : g a p b = false := hL a haL p hpL b hbL hpa hpb
      exact Bool.noConfusion (ht.symm.trans hf)
    · rintro (rfl | rfl)
      · exact ⟨haU, haL⟩
      · exact ⟨hbU, hbL⟩
  have hcard : (U ∪ L).card + 2 = U.card + L.card := by
    have h1 := card_union_add_card_inter U L
    rw [hinter, card_pair hab.ne] at h1
    exact h1
  have hlo : ∀ x ∈ U ∪ L, a ≤ x := by
    intro x hx
    rcases mem_union.mp hx with hxU | hxL
    · exact (hbndU x hxU).1
    · exact (hbndL x hxL).1
  have hhi : ∀ x ∈ U ∪ L, x ≤ b := by
    intro x hx
    rcases mem_union.mp hx with hxU | hxL
    · exact (hbndU x hxU).2
    · exact (hbndL x hxL).2
  have hpair : ∀ p ∈ U ∪ L, ∀ q ∈ U ∪ L, a < p → p < q → q < b →
      g a p q = g a p b ∧ g p q b = g a q b := by
    intro p hp' q hq' hap hpq hqb
    rcases mem_union.mp hp' with hpU | hpL <;> rcases mem_union.mp hq' with hqU | hqL
    · rw [hU a haU p hpU q hqU hap hpq, hU a haU p hpU b hbU hap (hpq.trans hqb),
          hU p hpU q hqU b hbU hpq hqb, hU a haU q hqU b hbU (hap.trans hpq) hqb]
      exact ⟨rfl, rfl⟩
    · have h1 : g a p b = true := hU a haU p hpU b hbU hap (hpq.trans hqb)
      have h2 : g a q b = false := hL a haL q hqL b hbL (hap.trans hpq) hqb
      obtain ⟨r1, r2⟩ := packet_middle hp oa hap hpq hqb (by rw [h1,h2];decide)
      exact ⟨r1, r2⟩
    · have h1 : g a p b = false := hL a haL p hpL b hbL hap (hpq.trans hqb)
      have h2 : g a q b = true := hU a haU q hqU b hbU (hap.trans hpq) hqb
      obtain ⟨r1, r2⟩ := packet_middle hp oa hap hpq hqb (by rw [h1,h2];decide)
      exact ⟨r1, r2⟩
    · rw [hL a haL p hpL q hqL hap hpq, hL a haL p hpL b hbL hap (hpq.trans hqb),
          hL p hpL q hqL b hbL hpq hqb, hL a haL q hqL b hbL (hap.trans hpq) hqb]
      exact ⟨rfl, rfl⟩
  have mid (x : Fin N) (hx : x ∈ U ∪ L) (y : Fin N) (hy : y ∈ U ∪ L)
      (z : Fin N) (hz : z ∈ U ∪ L) (xy : x < y) (yz : y < z) : g x y z = g a y b := by
    rcases (hlo x hx).eq_or_lt with rfl|ax
    · rcases (hhi z hz).eq_or_lt with rfl|zb
      · rfl
      · exact (hpair y hy z hz xy yz zb).1
    rcases (hhi z hz).eq_or_lt with rfl|zb
    · exact (hpair x hx y hy ax xy yz).2
    obtain ⟨axy,xyb⟩ := hpair x hx y hy ax xy (yz.trans zb)
    obtain ⟨axz,xzb⟩ := hpair x hx z hz ax (xy.trans yz) zb
    obtain ⟨ayz,yzb⟩ := hpair y hy z hz (ax.trans xy) yz zb
    by_cases first : g a x b = g a y b
    · by_cases last : g a y b = g a z b
      · have same (u : Fin N) (hu : u ∈ U ∪ L) (au : a < u) (ub : u < b)
            (e : g a u b = g a y b) :
            (g a y b = true → u ∈ U) ∧ (g a y b = false → u ∈ L) := by
          rcases mem_union.mp hu with h|h
          · exact ⟨fun _ => h,fun f => by simp [hU a haU u h b hbU au ub,f] at e⟩
          · exact ⟨fun f => by simp [hL a haL u h b hbL au ub,f] at e, fun _ => h⟩
        have X := same x hx ax ((xy.trans yz).trans zb) first
        have Y := same y hy (ax.trans xy) (yz.trans zb) rfl
        have Z := same z hz (ax.trans (xy.trans yz)) zb last.symm
        cases e : g a y b with
        | false => exact hL x (X.2 e) y (Y.2 e) z (Z.2 e) xy yz
        | true => exact hU x (X.1 e) y (Y.1 e) z (Z.1 e) xy yz
      · exact (packet_middle hp (oa.trans ax) xy yz zb (by rwa [xyb,xzb])).1.trans xyb
    · exact (packet_middle hp oa ax xy yz (by rwa [axz,ayz])).2.trans ayz
  refine ⟨hcard,fun hz => oa.not_ge (hlo 0 hz),?_⟩
  intro i hi j hj k hk l hl ij jk kl
  rw [mid i hi j hj k hk ij jk,mid i hi j hj l hl ij (jk.trans kl),
    mid i hi k hk l hl (ij.trans jk) kl,mid j hj k hk l hl jk kl]
  exact ⟨rfl,rfl⟩

end

section

variable {N : ℕ} [NeZero N] {g : Fin N → Fin N → Fin N → Bool}

/-- The two sides of a polygon are determined by the signs at its extremes. -/
lemma split_sides {T : Finset (Fin N)} (away : 0 ∉ T) (many : 2 ≤ T.card)
    (h : ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, ∀ l ∈ T, i < j → j < k → k < l →
        g i j k = g i j l ∧ g i k l = g j k l) :
    let chain (s : Bool) (a b : Fin N) (T : Finset (Fin N)) : Prop :=
      a ∈ T ∧ b ∈ T ∧ (∀ x ∈ T, a ≤ x ∧ x ≤ b) ∧
      ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i < j → j < k → g i j k = s
    ∃ a b, 0 < a ∧ a < b ∧ ∃ U L, chain true a b U ∧ chain false a b L ∧
      U ∪ L = T ∧ U.card + L.card = T.card + 2 := by
  intro chain
  have ne : T.Nonempty := card_pos.mp (by omega)
  let a := T.min' ne
  let b := T.max' ne
  have ha : a ∈ T := min'_mem T ne
  have hb : b ∈ T := max'_mem T ne
  have low (i) (hi : i ∈ T) : a ≤ i := min'_le T i hi
  have high (i) (hi : i ∈ T) : i ≤ b := le_max' T i hi
  have ab : a < b := by
    by_contra! ba
    have small : T ⊆ {a} := by
      intro x hx
      exact mem_singleton.mpr ((high x hx).trans ba |>.antisymm (low x hx))
    have := card_le_card small
    rw [card_singleton] at this
    omega
  have mid (i) (hi : i ∈ T) (j) (hj : j ∈ T) (k) (hk : k ∈ T)
      (ij : i < j) (jk : j < k) : g i j k = g a j b := by
    have e : g i j k = g a j k := by
      rcases (low i hi).eq_or_lt with rfl|ai
      · rfl
      · exact (h a ha i hi j hj k hk ai ij jk).2.symm
    rw [e]
    rcases (high k hk).eq_or_lt with rfl|kb
    · rfl
    · exact (h a ha j hj k hk b hb ((low i hi).trans_lt ij) jk kb).1
  let side (s : Bool) := T.filter fun j => j = a ∨ j = b ∨ g a j b = s
  have valid (s) : chain s a b (side s) := by
    refine ⟨mem_filter.mpr ⟨ha,.inl rfl⟩,mem_filter.mpr ⟨hb,.inr (.inl rfl)⟩,?_,?_⟩
    · intro x hx
      have m := (mem_filter.mp hx).1
      exact ⟨low x m, high x m⟩
    · intro i hi j hj k hk ij jk
      obtain ⟨li,_⟩ := mem_filter.mp hi
      obtain ⟨lj,eq⟩ := mem_filter.mp hj
      obtain ⟨lk,_⟩ := mem_filter.mp hk
      exact (mid i li j lj k lk ij jk).trans
        ((eq.resolve_left ((low i li).trans_lt ij).ne').resolve_left (jk.trans_le (high k lk)).ne)
  have union : side true ∪ side false = T := by
    ext j
    cases e : g a j b <;> simp [side,e] <;> intro hj _ <;> exact hj
  have inter : side true ∩ side false = {a,b} := by
    ext j
    simp only [side,mem_inter,mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨⟨_,x⟩,⟨_,y⟩⟩
      rcases x with rfl|rfl|v
      · exact .inl rfl
      · exact .inr rfl
      · simpa [v] using y
    · rintro (rfl|rfl) <;> simp [ha,hb]
  have count := card_union_add_card_inter (side true) (side false)
  rw [union,inter,card_pair ab.ne] at count
  exact ⟨a,b,Fin.pos_iff_ne_zero.mpr (fun e => away (e ▸ ha)),ab,
    _,_,valid true,valid false,union,count.symm⟩

end

section

variable {N : ℕ} [NeZero N] {g : Fin N → Fin N → Fin N → Bool}

lemma budget {r : ℕ} (hp : ∀ a b c d, 0 < a → a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d)) :
    let chain (s : Bool) (a b : Fin N) (T : Finset (Fin N)) : Prop :=
      a ∈ T ∧ b ∈ T ∧ (∀ x ∈ T, a ≤ x ∧ x ≤ b) ∧
      ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i < j → j < k → g i j k = s
    let poly (T : Finset (Fin N)) : Prop :=
      ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, ∀ l ∈ T, i < j → j < k → k < l →
        g i j k = g i j l ∧ g i k l = g j k l
    let cup (T : Finset (Fin N)) : Prop :=
      ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i < j → j < k → g i j k = true
    let fits (F : Fin N → Fin N → ℕ) : Prop :=
      ∀ a b, 0 < a → a < b → 2 ≤ F a b ∧ F a b ≤ r ∧
        (∀ U, chain true a b U → U.card ≤ F a b) ∧
        (∀ L, chain false a b L → L.card + F a b ≤ r + 3)
    ¬ ((∃ T : Finset (Fin N), 0 ∉ T ∧ T.card = r+2 ∧ poly T) ∨
      (∃ T : Finset (Fin N), 0 ∉ T ∧ T.card = r+1 ∧ cup T)) →
    ∃ F, fits F := by
  classical
  intro chain poly cup fits no
  have make (a b : Fin N) : ∃ z : ℕ, 0 < a → a < b → 2 ≤ z ∧ z ≤ r ∧
      (∀ U, chain true a b U → U.card ≤ z) ∧
      (∀ L, chain false a b L → L.card + z ≤ r + 3) := by
    by_cases ha : 0 < a
    case neg => exact ⟨0,fun e => (ha e).elim⟩
    by_cases ab : a < b
    case neg => exact ⟨0,fun _ e => (ab e).elim⟩
    let all := univ.filter (chain true a b)
    have pair : chain true a b {a,b} := by
      refine ⟨by simp,by simp,?_,?_⟩
      · simp [ab.le]
      · intro i hi j hj k hk ij jk
        simp only [mem_insert,mem_singleton] at hi hj hk
        rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> rcases hk with rfl|rfl <;> omega
    have hpair : ({a,b} : Finset _) ∈ all := mem_filter.mpr ⟨mem_univ _,pair⟩
    obtain ⟨U,hU,best⟩ := exists_max_image all card ⟨_,hpair⟩
    obtain ⟨au,bu,spanU,up⟩ := (mem_filter.mp hU).2
    refine ⟨U.card,fun _ _ => ⟨?_,?_,?_,?_⟩⟩
    · simpa [card_pair ab.ne] using best _ hpair
    · by_contra! many
      obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (show r+1 ≤ U.card by omega)
      apply no
      exact .inr ⟨T,fun z => ha.not_ge (spanU 0 (sub z)).1,sz,
        fun i hi j hj k hk => up i (sub hi) j (sub hj) k (sub hk)⟩
    · exact fun V hV => best _ (mem_filter.mpr ⟨mem_univ _,hV⟩)
    · rintro L ⟨al,bl,spanL,down⟩
      obtain ⟨count,away,convex⟩ := joined hp ha ab U L au bu al bl spanU spanL up down
      by_contra! large
      obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (show r+2 ≤ (U ∪ L).card by omega)
      apply no
      exact .inl ⟨T,fun z => away (sub z),sz,fun i hi j hj k hk l hl =>
        convex i (sub hi) j (sub hj) k (sub hk) l (sub hl)⟩
  exact ⟨fun a b => (make a b).choose,fun a b => (make a b).choose_spec⟩

lemma tight_iff {r : ℕ} (hr : 1 ≤ r) (hp : ∀ a b c d, 0 < a → a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d)) :
    let chain (s : Bool) (a b : Fin N) (T : Finset (Fin N)) : Prop :=
      a ∈ T ∧ b ∈ T ∧ (∀ x ∈ T, a ≤ x ∧ x ≤ b) ∧
      ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i < j → j < k → g i j k = s
    let poly (T : Finset (Fin N)) : Prop :=
      ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, ∀ l ∈ T, i < j → j < k → k < l →
        g i j k = g i j l ∧ g i k l = g j k l
    let fits (F : Fin N → Fin N → ℕ) : Prop :=
      ∀ a b, 0 < a → a < b → 2 ≤ F a b ∧ F a b ≤ r ∧
        (∀ U, chain true a b U → U.card ≤ F a b) ∧
        (∀ L, chain false a b L → L.card + F a b ≤ r + 3)
    let tight (F : Fin N → Fin N → ℕ) (S : Finset (Fin N)) : Prop :=
      ∃ a b, 0 < a ∧ a < b ∧ ∃ U ⊆ S, ∃ L ⊆ S,
        chain true a b U ∧ chain false a b L ∧ U.card = F a b ∧ L.card + F a b = r+3
    ∀ F, fits F → ∀ S, 0 ∉ S →
      (tight F S ↔ ∃ T ⊆ S, T.card = r+1 ∧ poly T) := by
  intro chain poly fits tight F hF S away
  constructor
  · rintro ⟨a,b,ha,ab,U,su,L,sl,⟨au,bu,spanU,up⟩,⟨al,bl,spanL,down⟩,cu,cl⟩
    obtain ⟨count,_,convex⟩ := joined hp ha ab U L au bu al bl spanU spanL up down
    exact ⟨U ∪ L,union_subset su sl,by omega,convex⟩
  · rintro ⟨T,sub,cardT,convex⟩
    obtain ⟨a,b,ha,ab,U,L,up,down,eq,count⟩ := split_sides (fun z => away (sub z))
      (by omega) convex
    rw [← eq] at sub
    obtain ⟨_,_,cupLe,capLe⟩ := hF a b ha ab
    have := cupLe U up
    have := capLe L down
    exact ⟨a,b,ha,ab,U,subset_trans subset_union_left sub,L,
      subset_trans subset_union_right sub,up,down,by omega,by omega⟩

end

section

variable {N : ℕ} {g : Fin N → Fin N → Fin N → Bool}

lemma three_chain {a x b : Fin N} (ax : a < x) (xb : x < b) (s : Bool)
    (h : g a x b = s) :
    let chain (s : Bool) (a b : Fin N) (T : Finset (Fin N)) : Prop :=
      a ∈ T ∧ b ∈ T ∧ (∀ x ∈ T, a ≤ x ∧ x ≤ b) ∧
      ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i < j → j < k → g i j k = s
    chain s a b {a,x,b} ∧ ({a,x,b} : Finset _).card = 3 := by
  intro chain
  have ab := ax.trans xb
  refine ⟨⟨by simp,by simp,?_,?_⟩,?_⟩
  · simp [ax.le, xb.le, ab.le]
  · intro i hi j hj k hk ij jk
    simp only [mem_insert,mem_singleton] at hi hj hk
    have ii : i = a := by omega
    have jj : j = x := by omega
    have kk : k = b := by omega
    rw [ii,jj,kk,h]
  · simp [ax.ne,ab.ne,xb.ne]

lemma four_chain {a x y b : Fin N} (ax : a < x) (xy : x < y) (yb : y < b)
    (t : g a x y = false) (u : g a x b = false)
    (v : g a y b = false) (w : g x y b = false) :
    let chain (s : Bool) (a b : Fin N) (T : Finset (Fin N)) : Prop :=
      a ∈ T ∧ b ∈ T ∧ (∀ x ∈ T, a ≤ x ∧ x ≤ b) ∧
      ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i < j → j < k → g i j k = s
    chain false a b {a,x,y,b} ∧ ({a,x,y,b} : Finset _).card = 4 := by
  intro chain
  have ay := ax.trans xy
  have xb := xy.trans yb
  have ab := ay.trans yb
  refine ⟨⟨by simp,by simp,?_,?_⟩,?_⟩
  · simp [ax.le, ay.le, xb.le, yb.le, ab.le]
  · intro i hi j hj k hk ij jk
    simp only [mem_insert,mem_singleton] at hi hj hk
    have order : (i = a ∧ j = x ∧ k = y) ∨ (i = a ∧ j = x ∧ k = b) ∨
        (i = a ∧ j = y ∧ k = b) ∨ (i = x ∧ j = y ∧ k = b) := by omega
    rcases order with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> assumption
  · simp [ax.ne,ay.ne,ab.ne,xy.ne,xb.ne,yb.ne]

variable [NeZero N]

lemma nested_of_fits {r : ℕ} (hp : ∀ a b c d, 0 < a → a < b → b < c → c < d →
      (g a b c = g a b d ∧ g a b d = g a c d) ∨
      (g a b c = g a b d ∧ g a c d = g b c d) ∨
      (g a b d = g a c d ∧ g a c d = g b c d)) :
    let chain (s : Bool) (a b : Fin N) (T : Finset (Fin N)) : Prop :=
      a ∈ T ∧ b ∈ T ∧ (∀ x ∈ T, a ≤ x ∧ x ≤ b) ∧
      ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i < j → j < k → g i j k = s
    let fits (F : Fin N → Fin N → ℕ) : Prop :=
      ∀ a b, 0 < a → a < b → 2 ≤ F a b ∧ F a b ≤ r ∧
        (∀ U, chain true a b U → U.card ≤ F a b) ∧
        (∀ L, chain false a b L → L.card + F a b ≤ r + 3)
    let nested (F : Fin N → Fin N → ℕ) : Prop :=
      ∀ a b, 0 < a → a < b → F a b = r →
        ∀ x y, a < x → x < y → y < b → g a x b = false → g a y b = false →
          g a x y ≠ g x y b
    ∀ F, fits F → nested F := by
  intro chain fits nested F valid a b oa ab budgetEq x y ax xy yb hx hy same
  have top : g a x y = false := by
    rcases hp a x y b oa ax xy yb with h|h|h
    · exact h.1.trans hx
    · exact h.1.trans hx
    · exact same.trans (h.2.symm.trans hy)
  obtain ⟨cap,count⟩ := four_chain ax xy yb top hx hy (same.symm.trans top)
  have := (valid a b oa ab).2.2.2 _ cap
  omega

lemma cap_alternative {r : ℕ} :
    let chain (s : Bool) (a b : Fin N) (T : Finset (Fin N)) : Prop :=
      a ∈ T ∧ b ∈ T ∧ (∀ x ∈ T, a ≤ x ∧ x ≤ b) ∧
      ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i < j → j < k → g i j k = s
    let fits (F : Fin N → Fin N → ℕ) : Prop :=
      ∀ a b, 0 < a → a < b → 2 ≤ F a b ∧ F a b ≤ r ∧
        (∀ U, chain true a b U → U.card ≤ F a b) ∧
        (∀ L, chain false a b L → L.card + F a b ≤ r + 3)
    let short : Prop :=
      ∀ a b, 0 < a → a < b → ∀ L, chain false a b L → L.card ≤ r
    let exposed (F : Fin N → Fin N → ℕ) : Prop :=
      ∃ a b, 0 < a ∧ a < b ∧ F a b = 2 ∧
        (∃ L, L.card = r+1 ∧ chain false a b L) ∧
        ∀ x, a < x → x < b → g a x b = false
    ∀ F, fits F → short ∨ exposed F := by
  intro chain fits short exposed F valid
  by_cases sh : short
  · exact .inl sh
  unfold short at sh
  push Not at sh
  obtain ⟨a,b,oa,ab,L,cap,big⟩ := sh
  obtain ⟨low,_,up,down⟩ := valid a b oa ab
  have := down L cap
  refine .inr ⟨a,b,oa,ab,by omega,⟨L,by omega,cap⟩,?_⟩
  intro x ax xb
  cases e : g a x b with
  | false => rfl
  | true =>
    obtain ⟨cup,count⟩ := three_chain ax xb true e
    have := up _ cup
    omega

lemma anchor {r : ℕ} (hr : 6 ≤ r) :
    let chain (s : Bool) (a b : Fin N) (T : Finset (Fin N)) : Prop :=
      a ∈ T ∧ b ∈ T ∧ (∀ x ∈ T, a ≤ x ∧ x ≤ b) ∧
      ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i < j → j < k → g i j k = s
    let fits (F : Fin N → Fin N → ℕ) : Prop :=
      ∀ a b, 0 < a → a < b → 2 ≤ F a b ∧ F a b ≤ r ∧
        (∀ U, chain true a b U → U.card ≤ F a b) ∧
        (∀ L, chain false a b L → L.card + F a b ≤ r + 3)
    let tight (F : Fin N → Fin N → ℕ) (S : Finset (Fin N)) : Prop :=
      ∃ a b, 0 < a ∧ a < b ∧ ∃ U ⊆ S, ∃ L ⊆ S,
        chain true a b U ∧ chain false a b L ∧ U.card = F a b ∧ L.card + F a b = r+3
    let anchored (F : Fin N → Fin N → ℕ) (A : Finset (Fin N)) : Prop :=
      ∃ a b, 0 < a ∧ a < b ∧ F a b = r ∧
        (∃ U ⊆ A, U.card = r ∧ chain true a b U) ∧
        ∀ x ∈ A, a < x → x < b → g a x b = true
    let cup (T : Finset (Fin N)) : Prop :=
      ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i < j → j < k → g i j k = true
    ∀ F, fits F → ∀ A, 0 ∉ A → ¬tight F A →
      (∃ P ⊆ A, P.card = r ∧ cup P) → anchored F A := by
  intro chain fits tight anchored cup F valid A away free
  rintro ⟨U,sub,cr,up⟩
  have ne : U.Nonempty := card_pos.mp (by omega)
  let a := U.min' ne
  let b := U.max' ne
  have ha : a ∈ U := min'_mem U ne
  have hb : b ∈ U := max'_mem U ne
  have low (i) (hi : i ∈ U) : a ≤ i := min'_le U i hi
  have high (i) (hi : i ∈ U) : i ≤ b := le_max' U i hi
  have ab : a < b := by
    by_contra! ba
    have small : U ⊆ {a} := by
      intro x hx
      exact mem_singleton.mpr (((high x hx).trans ba).antisymm (low x hx))
    have := card_le_card small
    rw [card_singleton] at this
    omega
  have oa := Fin.pos_iff_ne_zero.mpr (show a ≠ 0 from fun e => away (sub (e ▸ ha)))
  have chainU : chain true a b U := ⟨ha,hb,fun i hi => ⟨low i hi,high i hi⟩,up⟩
  obtain ⟨_,le,upper,_⟩ := valid a b oa ab
  have eq := le.antisymm (cr ▸ upper U chainU : r ≤ F a b)
  refine ⟨a,b,oa,ab,eq,⟨U,sub,cr,chainU⟩,?_⟩
  intro x hx ax xb
  cases e : g a x b with
  | true => rfl
  | false =>
    obtain ⟨cap,count⟩ := three_chain ax xb false e
    have sub' : ({a,x,b} : Finset _) ⊆ A := by
      intro y hy
      simp only [mem_insert,mem_singleton] at hy
      exact hy.elim (fun e => e.symm ▸ sub ha)
        (fun h => h.elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ sub hb))
    exact (free ⟨a,b,oa,ab,U,sub,_,sub',chainU,cap,cr.trans eq.symm,by omega⟩).elim

end

section

/-- Every cap has length at most r. -/
def H1 : Prop :=
  ∀ r : ℕ, 6 ≤ r →
  let N := 2^r + 1
  let m := 2^(r-1)
  ∀ g : Fin N → Fin N → Fin N → Bool,
    (∃ X Y : Fin N → ℝ,
      (∀ i j, 0 < i → i < j → X i < X j) ∧
      ∀ a b c, 0 < a → a < b → b < c →
        let delta := (X b-X a)*(Y c-Y a)-(Y b-Y a)*(X c-X a)
        delta ≠ 0 ∧ g a b c = decide (0 < delta)) →
    let chain (s : Bool) (a b : Fin N) (T : Finset (Fin N)) : Prop :=
      a ∈ T ∧ b ∈ T ∧ (∀ x ∈ T, a ≤ x ∧ x ≤ b) ∧
      ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i < j → j < k → g i j k = s
    let fits (F : Fin N → Fin N → ℕ) : Prop :=
      ∀ a b, 0 < a → a < b → 2 ≤ F a b ∧ F a b ≤ r ∧
        (∀ U, chain true a b U → U.card ≤ F a b) ∧
        (∀ L, chain false a b L → L.card + F a b ≤ r + 3)
    let tight (F : Fin N → Fin N → ℕ) (S : Finset (Fin N)) : Prop :=
      ∃ a b, 0 < a ∧ a < b ∧ ∃ U ⊆ S, ∃ L ⊆ S,
        chain true a b U ∧ chain false a b L ∧ U.card = F a b ∧ L.card + F a b = r+3
    let nested (F : Fin N → Fin N → ℕ) : Prop :=
      ∀ a b, 0 < a → a < b → F a b = r →
        ∀ x y, a < x → x < y → y < b → g a x b = false → g a y b = false →
          g a x y ≠ g x y b
    let anchored (F : Fin N → Fin N → ℕ) (A : Finset (Fin N)) : Prop :=
      ∃ a b, 0 < a ∧ a < b ∧ F a b = r ∧
        (∃ U ⊆ A, U.card = r ∧ chain true a b U) ∧
        ∀ x ∈ A, a < x → x < b → g a x b = true
    let short : Prop :=
      ∀ a b, 0 < a → a < b → ∀ L, chain false a b L → L.card ≤ r
    ∀ F, fits F → nested F → short →
    ∀ A, 0 ∉ A → A.card = m → ¬tight F A → anchored F A →
      ∃ S : Finset (Fin N), 0 ∉ S ∧ S.card = m+1 ∧ ¬tight F S

/-- A cap of length r+1 lies over an exposed chord of budget two. -/
def H2 : Prop :=
  ∀ r : ℕ, 6 ≤ r →
  let N := 2^r + 1
  let m := 2^(r-1)
  ∀ g : Fin N → Fin N → Fin N → Bool,
    (∃ X Y : Fin N → ℝ,
      (∀ i j, 0 < i → i < j → X i < X j) ∧
      ∀ a b c, 0 < a → a < b → b < c →
        let delta := (X b-X a)*(Y c-Y a)-(Y b-Y a)*(X c-X a)
        delta ≠ 0 ∧ g a b c = decide (0 < delta)) →
    let chain (s : Bool) (a b : Fin N) (T : Finset (Fin N)) : Prop :=
      a ∈ T ∧ b ∈ T ∧ (∀ x ∈ T, a ≤ x ∧ x ≤ b) ∧
      ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i < j → j < k → g i j k = s
    let fits (F : Fin N → Fin N → ℕ) : Prop :=
      ∀ a b, 0 < a → a < b → 2 ≤ F a b ∧ F a b ≤ r ∧
        (∀ U, chain true a b U → U.card ≤ F a b) ∧
        (∀ L, chain false a b L → L.card + F a b ≤ r + 3)
    let tight (F : Fin N → Fin N → ℕ) (S : Finset (Fin N)) : Prop :=
      ∃ a b, 0 < a ∧ a < b ∧ ∃ U ⊆ S, ∃ L ⊆ S,
        chain true a b U ∧ chain false a b L ∧ U.card = F a b ∧ L.card + F a b = r+3
    let nested (F : Fin N → Fin N → ℕ) : Prop :=
      ∀ a b, 0 < a → a < b → F a b = r →
        ∀ x y, a < x → x < y → y < b → g a x b = false → g a y b = false →
          g a x y ≠ g x y b
    let anchored (F : Fin N → Fin N → ℕ) (A : Finset (Fin N)) : Prop :=
      ∃ a b, 0 < a ∧ a < b ∧ F a b = r ∧
        (∃ U ⊆ A, U.card = r ∧ chain true a b U) ∧
        ∀ x ∈ A, a < x → x < b → g a x b = true
    let exposed (F : Fin N → Fin N → ℕ) : Prop :=
      ∃ a b, 0 < a ∧ a < b ∧ F a b = 2 ∧
        (∃ L, L.card = r+1 ∧ chain false a b L) ∧
        ∀ x, a < x → x < b → g a x b = false
    ∀ F, fits F → nested F → exposed F →
    ∀ A, 0 ∉ A → A.card = m → ¬tight F A → anchored F A →
      ∃ S : Finset (Fin N), 0 ∉ S ∧ S.card = m+1 ∧ ¬tight F S

theorem main : H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro small big r hr N m C polygon cup g real hereditary bad _
  obtain ⟨A,away,sz,deficient,chainA,_⟩ := bad
  by_contra no
  have hp := packet real
  obtain ⟨F,valid⟩ := budget (r := r) hp no
  have iffA := tight_iff (r := r) (by omega) hp F valid A away
  have free := mt iffA.mp deficient
  have mark := anchor hr F valid A away free chainA
  have nest := nested_of_fits (r := r) hp F valid
  rcases cap_alternative (r := r) (g := g) F valid with short|exposed
  · obtain ⟨S,zero,size,avoid⟩ := small r hr g real F valid nest short A away sz free mark
    exact avoid ((tight_iff (r := r) (by omega) hp F valid S zero).mpr (hereditary S zero size))
  · obtain ⟨S,zero,size,avoid⟩ := big r hr g real F valid nest exposed A away sz free mark
    exact avoid ((tight_iff (r := r) (by omega) hp F valid S zero).mpr (hereditary S zero size))

end

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R1_H2_R1_H2_R1
