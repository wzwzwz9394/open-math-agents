import OMAReductions.R_Erdos626_erdos_626_variants_h_odd_conjecture_R2_H2_R1
/-! Equal-length walk layers yield independent sets. Each block of colors reduces the size bound from (d+1)^p to d^p. -/

open SimpleGraph Finset

namespace OddBound
variable {V : Type} {G : SimpleGraph V}

lemma shortPath {n : ℕ}
    (h : ∀ x (w : G.Walk x x), w.length < n → w.length % 2 = 0)
    {x y : V} (p : G.Walk x y) (hp : p.length < n) :
    ∃ q : G.Walk x y, q.IsPath ∧ q.length ≤ p.length ∧ q.length % 2 = p.length % 2 := by
  induction p with
  | nil => exact ⟨.nil, by simp⟩
  | @cons a b c e p ih =>
    rw [Walk.length_cons] at hp ⊢
    obtain ⟨q,hq,l,r⟩ := ih (by omega)
    by_cases ha : a ∈ q.support
    · obtain ⟨u,v,rfl⟩ := Walk.mem_support_iff_exists_append.mp ha
      rw [Walk.length_append] at l r
      have z := h a (.cons e u) (by rw [Walk.length_cons]; omega)
      rw [Walk.length_cons] at z
      exact ⟨v, hq.of_append_right, by omega, by omega⟩
    · exact ⟨.cons e q, hq.cons ha, by simp only [Walk.length_cons]; omega,
        by simp only [Walk.length_cons]; omega⟩

lemma evenWalk {x : V} (p : G.Walk x x) (hp : (p.length : ℕ∞) < G.egirth) :
    p.length % 2 = 0 := by
  by_contra he
  classical
  let P := fun n : ℕ => ∃ (a : V) (w : G.Walk a a), w.length = n ∧ n % 2 ≠ 0
  have ex : ∃ n, P n := ⟨_,x,p,rfl,he⟩
  have small := (Nat.find_min' ex (show P p.length from ⟨x,p,rfl,he⟩))
  have h (a : V) (w : G.Walk a a) (hw : w.length < Nat.find ex) : w.length % 2 = 0 :=
    Classical.byContradiction fun hn => Nat.find_min ex hw ⟨a,w,rfl,hn⟩
  obtain ⟨a,w,l,o⟩ := Nat.find_spec ex
  cases w with
  | nil => simp at l; omega
  | cons e w =>
    rw [Walk.length_cons] at l
    obtain ⟨q,hq,b,r⟩ := shortPath h w (by omega)
    have ne := e.ne
    have pos : q.length ≠ 0 := fun z => ne (Walk.eq_of_length_eq_zero z).symm
    have cyc : (Walk.cons e q).IsCycle := by
      rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.length_cons]
      exact ⟨by simpa using hq, by omega⟩
    apply hp.not_ge
    refine (egirth_le_length cyc).trans ?_
    rw [Walk.length_cons]
    exact_mod_cast (by omega : q.length + 1 ≤ p.length)

def Indep (G : SimpleGraph V) (s : Finset V) :=
  ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y

lemma large {r d : ℕ} (hg : ((2*r+1 : ℕ) : ℕ∞) < G.egirth) (hd : 0 < d)
    (s : Finset V) (hs : s.card ≤ d^(r+1)) :
    ∃ a ⊆ s, Indep G a ∧ s.card ≤ a.card * (2*d) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e | ⟨x,hx⟩
    · subst s; exact ⟨∅, by simp [Indep]⟩
    let S := fun i : ℕ => s.filter fun y => ∃ w : G.Walk x y, w.length = i
    have sub (i : ℕ) : S i ⊆ s := filter_subset _ _
    have step : ∃ i ≤ r, 0 < (S i).card ∧ (S (i+1)).card ≤ (S i).card*d := by
      by_contra! hn
      have growth (i : ℕ) (hi : i ≤ r) : d^i ≤ (S i).card := by
        induction i with
        | zero => exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,.nil,rfl⟩⟩
        | succ i ih =>
          have b := ih (by omega)
          rw [pow_succ]
          exact (Nat.mul_le_mul_right d b).trans (hn i (by omega)
            (lt_of_lt_of_le (by positivity) b)).le
      have b := growth r le_rfl
      have z := (card_le_card (sub (r+1))).trans hs
      rw [pow_succ] at z
      exact (hn r le_rfl (lt_of_lt_of_le (by positivity) b)).not_ge
        (z.trans (Nat.mul_le_mul_right d b))
    obtain ⟨i,hi,pi,bi⟩ := step
    let u := S i ∪ S (i+1)
    have us : u ⊆ s := union_subset (sub _) (sub _)
    have up : 0 < u.card := pi.trans_le (card_le_card subset_union_left)
    have eq := card_sdiff_add_card_eq_card us
    have ss : s \ u ⊂ s := (ssubset_iff_of_subset sdiff_subset).mpr (by
      obtain ⟨y,hy⟩ := card_pos.mp up
      exact ⟨y, us hy, by simp [hy]⟩)
    obtain ⟨a,ha,ia,ba⟩ := ih _ ss (by omega)
    have sep (y : V) (hy : y ∈ S i) (z : V) (hz : z ∈ a) (e : G.Adj y z) : False := by
      obtain ⟨_,w,l⟩ := mem_filter.mp hy
      exact (mem_sdiff.mp (ha hz)).2 (mem_union_right _ (mem_filter.mpr
        ⟨(mem_sdiff.mp (ha hz)).1,w.concat e,by simp [l]⟩))
    refine ⟨S i ∪ a, union_subset (sub _) (ha.trans sdiff_subset), ?_, ?_⟩
    · intro y hy z hz e
      rcases mem_union.mp hy with hy|hy <;> rcases mem_union.mp hz with hz|hz
      · obtain ⟨_,v,l⟩ := mem_filter.mp hy
        obtain ⟨_,w,j⟩ := mem_filter.mp hz
        have h := evenWalk ((v.concat e).append w.reverse) (lt_of_le_of_lt (by
          simp only [Walk.length_append, Walk.length_reverse, Walk.length_concat,l,j]
          exact_mod_cast (by omega : i+1+i ≤ 2*r+1)) hg)
        simp only [Walk.length_append, Walk.length_reverse, Walk.length_concat,l,j] at h
        omega
      · exact sep y hy z hz e
      · exact sep z hz y hy e.symm
      · exact ia y hy z hz e
    · rw [card_union_of_disjoint (show Disjoint (S i) a from disjoint_left.mpr
        fun _ hy hz => (mem_sdiff.mp (ha hz)).2 (mem_union_left _ hy)), add_mul]
      have bu : u.card ≤ (S i).card + (S (i+1)).card := card_union_le _ _
      have := Nat.le_mul_of_pos_right (S i).card hd
      rw [← mul_assoc, mul_comm _ 2, mul_assoc]
      omega

def Paint (G : SimpleGraph V) (s : Finset V) (n : ℕ) :=
  ∃ f : V → ℕ, (∀ x ∈ s, f x < n) ∧ ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → f x ≠ f y

lemma gap (d p : ℕ) :
    (d+1)^p*(d+1) ≤ d^p*(d+1) + p*(d+1)^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    have h := Nat.mul_le_mul_right (d+1) ih
    have b := Nat.mul_le_mul_right (d+1) (Nat.pow_le_pow_left (Nat.le_succ d) p)
    rw [pow_succ, pow_succ]
    nlinarith only [h,b]

def cost (p : ℕ) := 2*p*2^p

lemma paint {r : ℕ} (hg : ((2*r+1 : ℕ) : ℕ∞) < G.egirth)
    (d : ℕ) (s : Finset V) (hs : s.card ≤ d^(r+1)) :
    Paint G s (cost (r+1)*d) := by
  classical
  induction d generalizing s with
  | zero =>
    simp at hs
    subst s
    exact ⟨fun _ => 0, by simp⟩
  | succ d ih =>
    by_cases hd : d = 0
    · subst d
      simp at hs
      refine ⟨fun _ => 0, fun _ _ => by unfold cost; positivity, ?_⟩
      exact fun _ hx _ hy e => (e.ne (card_le_one.mp hs _ hx _ hy)).elim
    let p := r+1
    let D := d+1
    have dp : 0 < D := Nat.succ_pos _
    have aux (j : ℕ) (u : Finset V) (hu : u.card ≤ D^p)
        (cap : u.card*(2*D) ≤ d^p*(2*D) + j*d^p) :
        Paint G u (cost p*d+j) := by
      induction j generalizing u with
      | zero =>
        simp only [zero_mul,add_zero] at cap ⊢
        exact ih u (Nat.le_of_mul_le_mul_right cap (by positivity))
      | succ j rec =>
        obtain ⟨a,ha,ia,ba⟩ := large hg dp u hu
        have eq := card_sdiff_add_card_eq_card ha
        have rem : (u \ a).card*(2*D) ≤ d^p*(2*D) + j*d^p := by
          rw [add_mul,one_mul] at cap
          have H := congrArg (fun n : ℕ => n*(2*D)) eq
          rw [add_mul] at H
          by_cases b : u.card ≤ d^p
          · have := Nat.mul_le_mul_right (2*D) b
            omega
          · omega
        obtain ⟨f,hf,vf⟩ := rec _ (by omega) rem
        refine ⟨fun x => if x ∈ a then cost p*d+j else f x, ?_, ?_⟩
        · intro x hx
          dsimp only
          split
          · omega
          · rename_i h
            have := hf x (mem_sdiff.mpr ⟨hx,h⟩)
            omega
        · intro x hx y hy e
          dsimp only
          split <;> split
          · exact (ia x ‹x ∈ a› y ‹y ∈ a› e).elim
          · exact (hf y (mem_sdiff.mpr ⟨hy,‹y ∉ a›⟩)).ne'
          · exact (hf x (mem_sdiff.mpr ⟨hx,‹x ∉ a›⟩)).ne
          · exact vf x (mem_sdiff.mpr ⟨hx,‹x ∉ a›⟩) y (mem_sdiff.mpr ⟨hy,‹y ∉ a›⟩) e
    rw [Nat.mul_succ]
    apply aux _ s hs
    have b : D^p ≤ 2^p*d^p := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by unfold D; omega) _
    calc
      _ ≤ D^p*(2*D) := Nat.mul_le_mul_right _ hs
      _ ≤ d^p*(2*D) + 2*p*D^p := by
        have h : D^p*D ≤ d^p*D + p*D^p := gap d p
        nlinarith only [h]
      _ ≤ _ := by unfold cost; rw [mul_assoc (2*p)]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ b) _

end OddBound

open OddBound

theorem OMA.solution : OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R2_H2_R1.H2 := by
  rintro m ⟨r,rfl⟩ _ k _
  let p := r+1
  have pp : 0 < p := Nat.succ_pos _
  refine ⟨(cost p * 2)^(2*p) + 1, ?_⟩
  intro t ht G hg
  have tp : 0 < t := by omega
  have ex : ∃ d : ℕ, t^k ≤ d^p := ⟨_,Nat.le_self_pow pp.ne' (t^k)⟩
  have up := Nat.find_spec ex
  obtain ⟨d,he⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find ex ≠ 0 by
    intro e
    rw [e,zero_pow pp.ne'] at up
    exact (show 0 < t^k by positivity).not_ge up)
  rw [he] at up
  have low : d^p ≤ t^k := (lt_of_not_ge (Nat.find_min ex (by omega : d < Nat.find ex))).le
  obtain ⟨f,hf,vf⟩ := paint hg (d+1) univ (by simpa using up)
  refine ⟨cost p * (d+1), ⟨Coloring.mk (fun x => ⟨f x,hf x (mem_univ _)⟩)
    (fun {x y} e h => vf x (mem_univ _) y (mem_univ _) e (congrArg Fin.val h))⟩, ?_⟩
  have b : (max d 1)^p ≤ t^k := by
    rcases le_total d 1 with h|h
    · rw [max_eq_right h,one_pow]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    · rw [max_eq_left h]; exact low
  rw [show 2*r+1+1 = 2*p by unfold p; omega]
  calc
    _ ≤ (cost p * 2 * max d 1)^(2*p) := by
      rw [mul_assoc (cost p)]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _
    _ ≤ _ := by
      rw [mul_pow, mul_comm 2 p, pow_mul (max d 1), pow_succ t (2*k),
        mul_comm 2 k, pow_mul t k, mul_comm _ t]
      exact Nat.mul_le_mul (by rw [mul_comm p 2]; omega) (Nat.pow_le_pow_left b _)
