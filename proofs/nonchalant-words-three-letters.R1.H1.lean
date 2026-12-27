import OMAReductions.R_nonchalant_words_three_letters_R1

-- Step nonchalant-words-three-letters.R1.H1
-- Credit: @a458312
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/355680
-- Credit: @cenyejinxi (previous shortening)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/357621
-- Credit: @winsid96 (interval packing and the stronger bound)

/-!
A cut at i creates a square of period p. Removing the inserted letter
leaves X Y X c Y or X c Y X Y. Record where the other c occurs, the
direction of the match and the lengths of X and Y.

At scale m put r = ⌊m/4⌋. For periods m through m+r one side has length
at least 2r. Cuts with the same direction and long side are more than
r apart, since closer cuts would force equal overlapping blocks or a
period-one square. Give each cut r+1 consecutive positions, numbering
from the end opposite its match. The match needs room for m letters
and the long side for another 2r. Shift past the latter when it
precedes the cut. Each class then uses only |w|+1-m-r positions,
strengthening the additive constant from 128 to 148.
-/

namespace Ternary
open OMA.S_nonchalant_words_three_letters

abbrev W := List (Fin 3)

variable {w : W} {c : Fin 3} {S : Finset ℕ} {n u v i j a b x y k m t p r s : ℕ}

def Square (w : W) (a p : ℕ) : Prop :=
  0 < p ∧ a+2*p ≤ w.length ∧ ∀ t < p, w[a+t]? = w[a+p+t]?

def Blk (w : W) (u v k : ℕ) : Prop :=
  ∀ s t, u ≤ s ∧ s < u+k ∧ s+v = t+u → w[s]? = w[t]?

lemma eq_blocks :
    (w.drop a).take p = (w.drop (a+p)).take p ↔ ∀ t < p, w[a+t]? = w[a+p+t]? := by
  rw [List.ext_getElem?_iff]
  refine forall_congr' fun t => ?_
  by_cases ht : t < p <;> simp [ht]

lemma test_iff : squareFree w ↔ ∀ a p, ¬Square w a p := by
  simp only [squareFree, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq, List.mem_tails]
  constructor
  · rintro h a p ⟨hp,he,e⟩
    apply h _ (List.drop_suffix a w) (p-1) (by simp; omega)
    rw [show p-1+1=p by omega, List.drop_drop]
    exact eq_blocks.2 e
  · intro h s hs i hi e
    have := hs.length_le
    rw [List.suffix_iff_eq_drop.1 hs, List.drop_drop] at e
    exact h _ (i+1) ⟨by omega, by omega, eq_blocks.1 e⟩

lemma near_equal (h : squareFree w)
    (hb : u+k ≤ w.length ∧ v+k ≤ w.length ∧ v ≤ u+k ∧ u ≤ v+k) (e : Blk w u v k) : u = v := by
  by_contra n
  rcases lt_or_gt_of_ne n with l | l
  · exact test_iff.1 h u (v-u) ⟨by omega, by omega, fun t ht => e _ _ (by omega)⟩
  · exact test_iff.1 h v (u-v) ⟨by omega, by omega, fun t ht => (e _ _ (by omega)).symm⟩

def put (w : W) (i : ℕ) (c : Fin 3) := w.take i ++ (c :: w.drop i)

lemma size_put (hi : i ≤ w.length) : (put w i c).length = w.length + 1 := by
  simp [put]; omega

lemma getp (hi : i ≤ w.length) (h : t < i ∧ s = t ∨ i < t ∧ t = s+1) :
    (put w i c)[t]? = w[s]? := by
  unfold put
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt h]
  · rw [List.getElem?_append_right (by simp; omega), List.length_take_of_le hi,
      Nat.sub_add_comm (by omega), List.getElem?_cons_succ, List.getElem?_drop,
      Nat.add_sub_cancel' (by omega)]

lemma at_put (hi : i ≤ w.length) (h : t = i) : (put w i c)[t]? = some c := by
  subst h
  unfold put
  rw [List.getElem?_append_right (by simp)]
  simp [hi]

lemma through_cut (hs : squareFree w) (hi : i ≤ w.length)
    (sq : Square (put w i c) a p) : a ≤ i ∧ i < a+2*p := by
  obtain ⟨hp,he,E⟩ := sq
  rw [size_put hi] at he
  constructor <;> by_contra! h <;>
    exact test_iff.1 hs (a - min 1 (a+2*p-i)) p ⟨hp, by omega, fun t ht =>
      (getp hi (by omega)).symm.trans ((E t ht).trans (getp hi (by omega)))⟩

lemma avoid_neighbors (hi : i ≤ w.length) (tiny : ∀ a, ¬Square (put w i c) a 1) :
    (0 < i → some c ≠ w[i-1]?) ∧ (i < w.length → some c ≠ w[i]?) :=
  ⟨fun l h => tiny (i-1) ⟨by omega, by rw [size_put hi]; omega, fun t ht =>
      (getp hi (by omega)).trans (h.symm.trans (at_put hi (by omega)).symm)⟩,
   fun l h => tiny i ⟨by omega, by rw [size_put hi]; omega, fun t ht =>
      (at_put hi (by omega)).trans (h.trans (getp hi (by omega)).symm)⟩⟩

structure Mark (w : W) (i : ℕ) where
  (p j x y : ℕ)
  forward : Bool
  hb : x+y+1=p ∧ x ≤ i ∧ x ≤ j ∧ i+y ≤ w.length ∧ j+1+y ≤ w.length ∧ 2*p ≤ w.length+1
  offset : if forward then j+1=i+p else j+p=i
  avoid : (0 < i → w[j]? ≠ w[i-1]?) ∧ (i < w.length → w[j]? ≠ w[i]?)
  left : Blk w (i-x) (j-x) x
  right : Blk w i (j+1) y

lemma mark (hs : squareFree w) (hm : 4 ≤ m) (hi : i ≤ w.length)
    (no : ¬squareFree (put w i c))
    (ok : ∀ a p : ℕ, 0 < p → p < m → a ≤ i → i < a+2*p → a+2*p ≤ (put w i c).length →
      ∃ t < p, (put w i c)[a+t]? ≠ (put w i c)[a+p+t]?) :
    ∃ u : Mark w i, m ≤ u.p := by
  have clean (a p) (hp : p < m) (sq : Square (put w i c) a p) : False := by
    obtain ⟨t,ht,neq⟩ := (through_cut hs hi sq).elim (ok a p sq.1 hp) sq.2.1
    exact neq (sq.2.2 t ht)
  have diff {j : ℕ} (h : w[j]? = some c) :
      (0 < i → w[j]? ≠ w[i-1]?) ∧ (i < w.length → w[j]? ≠ w[i]?) := by
    rw [h]
    exact avoid_neighbors hi fun a => clean a 1 (by omega)
  rw [test_iff] at no
  push Not at no
  obtain ⟨a,p,sq⟩ := no
  have pm := le_of_not_gt fun h => clean a p h sq
  obtain ⟨hl,hr⟩ := through_cut hs hi sq
  obtain ⟨hp,he,E⟩ := sq
  rw [size_put hi] at he
  by_cases h : i < a+p
  · exact ⟨⟨p,i+p-1,i-a,a+p-i-1,true,by omega,by simp; omega,
      diff ((getp hi (by omega)).symm.trans ((E (i-a) (by omega)).symm.trans (at_put hi (by omega)))),
      fun s t h => (getp hi (by omega)).symm.trans ((E (s-a) (by omega)).trans (getp hi (by omega))),
      fun s t h => (getp hi (by omega)).symm.trans
        ((E (s+1-a) (by omega)).trans (getp hi (by omega)))⟩,pm⟩
  · exact ⟨⟨p,i-p,i-(a+p),a+2*p-i-1,false,by omega,by simp; omega,
      diff ((getp hi (by omega)).symm.trans ((E (i-p-a) (by omega)).trans (at_put hi (by omega)))),
      fun s t h => (getp hi (by omega)).symm.trans
        ((E (s-p-a) (by omega)).symm.trans (getp hi (by omega))),
      fun s t h => (getp hi (by omega)).symm.trans
        ((E (s+1-p-a) (by omega)).symm.trans (getp hi (by omega)))⟩,pm⟩

def slot (u : Mark w i) (r x : ℕ) : Bool × Bool × ℕ :=
  let pos := if u.forward then i else w.length-i
  let right := decide (2*r ≤ u.y)
  (u.forward, right, (if u.forward = right then pos else pos-2*r) + x)

lemma disjoint (hs : squareFree w) (u : Mark w i) (v : Mark w a)
    (hu : m ≤ u.p ∧ u.p ≤ m + m/4) (hv : m ≤ v.p ∧ v.p ≤ m + m/4)
    (lt : i < a) (hx : x ≤ m/4) (hy : y ≤ m/4)
    (e : slot u (m/4) x = slot v (m/4) y) : False := by
  simp only [slot, Prod.mk.injEq] at e
  obtain ⟨dir,side,pos⟩ := e
  have := u.hb
  have := v.hb
  have d : a ≤ i+m/4 ∧ i+v.j ≤ u.j+a+m/4 ∧ u.j+a ≤ i+v.j+m/4 := by
    have l := u.offset
    have k := v.offset
    rw [← dir] at k
    simp only [← dir, ← side] at pos
    by_cases h : 2*(m/4) ≤ u.y <;> cases f : u.forward <;>
      simp [f,h] at l k pos side <;> omega
  by_cases h : 2*(m/4) ≤ u.y
  · simp [h] at side
    have := near_equal (u := u.j+1+(a-i)) (v := v.j+1) (k := m/4) hs (by omega)
      fun s t h => (u.right (s+i-(u.j+1)) _ (by omega)).symm.trans (v.right _ _ (by omega))
    exact v.avoid.1 (by omega) (u.right _ _ (by omega)).symm
  · simp [h] at side
    have := near_equal (u := u.j-m/4) (v := v.j-(a-i)-m/4) (k := m/4) hs (by omega)
      fun s t h => (u.left (s+i-u.j) _ (by omega)).symm.trans (v.left _ _ (by omega))
    exact u.avoid.2 (by omega) (v.left _ _ (by omega)).symm

open Finset

lemma scale (hs : squareFree w) (len : 2*m ≤ w.length+1)
    (all : ∀ i ∈ S, ∃ u : Mark w i, m ≤ u.p ∧ u.p ≤ m + m/4) :
    m*(S.card+20) ≤ 16*(w.length+1) := by
  choose u hu using fun i : S => all i i.2
  have bound := card_le_card_of_injOn
    (s := S.attach ×ˢ range (m/4+1))
    (t := univ ×ˢ univ ×ˢ range (w.length+1-m-m/4))
    (fun z => slot (u z.1) (m/4) z.2) (by
      rintro ⟨i,x⟩ h
      have := hu i
      have := (u i).hb
      have off := (u i).offset
      simp [slot] at h ⊢
      by_cases h : 2*(m/4) ≤ (u i).y <;> cases f : (u i).forward <;>
        simp [f,h] at off ⊢ <;> omega) (by
      rintro ⟨i,x⟩ hi ⟨a,y⟩ ha e
      simp at hi ha
      change slot (u i) (m/4) x = slot (u a) (m/4) y at e
      rcases lt_trichotomy i.val a.val with l|l|l
      · exact (disjoint hs _ _ (hu i) (hu a) l (by omega) (by omega) e).elim
      · obtain rfl := Subtype.ext l
        simp [slot] at e
        simp [e]
      · exact (disjoint hs _ _ (hu a) (hu i) l (by omega) (by omega) e.symm).elim)
  simp at bound
  -- For more than twelve cuts, use the slack in m ≤ 4(r+1)
  -- on the excess only. This keeps the rounding loss independent of m.
  rcases le_total S.card 12 with h | h
  · linarith [Nat.mul_le_mul_left m h]
  · obtain ⟨s, he⟩ := Nat.exists_eq_add_of_le h
    rw [he] at bound ⊢
    linarith [Nat.mul_le_mul_right s (by omega : m ≤ 4*(m/4+1)),
      show (w.length+1-m-m/4)+m+(m/4) = w.length+1 by omega,
      show m ≤ 4*(m/4)+3 by omega]

theorem packed {S : Finset ℕ} {m : ℕ} (hs : squareFree w) (ne : S.Nonempty)
    (all : ∀ i ∈ S, ∃ u : Mark w i, m ≤ u.p) :
    2*m ≤ w.length+1 ∧ m*(S.card+148) ≤ 80*(w.length+1) := by
  classical
  have len : 2*m ≤ w.length+1 := by
    obtain ⟨u,h⟩ := all _ ne.choose_spec
    have := u.hb
    omega
  refine ⟨len, ?_⟩
  let band := fun i => ∃ u : Mark w i, m ≤ u.p ∧ u.p ≤ m + m/4
  have small := scale hs len (S := S.filter band) fun i hi => (mem_filter.1 hi).2
  rw [← card_filter_add_card_filter_not band]
  rcases (S.filter (¬band ·)).eq_empty_or_nonempty with h | h
  · rw [h, card_empty]
    linarith
  · have large := (packed (m := m+m/4+1) hs h fun i hi => by
      obtain ⟨mem,out⟩ := mem_filter.1 hi
      obtain ⟨u,lo⟩ := all i mem
      exact ⟨u, by have := show ¬u.p ≤ m+m/4 from fun le => out ⟨u,lo,le⟩; omega⟩).2
    linarith [Nat.mul_le_mul_right ((S.filter (¬band ·)).card+148)
      (by omega : 5*m ≤ 4*(m+m/4+1))]
termination_by w.length+1-m
decreasing_by omega

end Ternary

theorem OMA.solution : OMA.R_nonchalant_words_three_letters_R1.H1 := by
  intro w m S hs hm ne all
  have h := Ternary.packed (m := m) hs ne fun i hi => by
    obtain ⟨le,c,no,ok⟩ := all i hi
    exact Ternary.mark hs hm le no ok
  exact ⟨h.1, (Nat.mul_le_mul_left m (by omega : S.card+128 ≤ S.card+148)).trans h.2⟩
