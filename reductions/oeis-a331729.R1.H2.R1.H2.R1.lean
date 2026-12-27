import OMAReductions.R_oeis_a331729_R1_H2_R1

-- Credit: @rongou
/-!
Let h>s>t>z be the four largest terms of the old Ulam sequence. Write q for
the next term and d=q−h. If the following term is at least 2h, every integer
strictly between q and 2h has zero or multiple representations.

Above s+t, a representation must use either q or h as its larger summand.
Thus the old sequence has exactly the same membership at x and x+d whenever
s+t < q+x < 2h. In the band t+z < m ≤ s+t, there are three possible larger
summands. Exactly one old complement among m−q, m−h and m−s would already
give a solution. These tests use only the old terms.

The forced translations and the uniqueness of each old Ulam number also
give q+3 < s+t and confine the new gap to the two regimes below.
-/
namespace OMA.R_oeis_a331729_R1_H2_R1_H2_R1
open OMA.S_oeis_a331729 OMA.R_oeis_a331729_R1

private lemma descending_terms (k : ℕ) : (terms k).Pairwise (· > ·) := by
  obtain ⟨_,_,_,h,ord,_,_⟩ := terms_shape k
  rwa [h]

private lemma below_next (k : ℕ) {v : ℕ} (hv : v ∈ terms k) : v < next (terms k) := by
  obtain ⟨h,s,r,hl,ord,pos,_⟩ := terms_shape k
  rw [hl] at hv ⊢
  have big := (next_spec h s r ord pos).1
  rcases List.mem_cons.mp hv with rfl | hv
  · exact big
  · exact lt_trans (List.rel_of_pairwise_cons ord hv) big

/-- Each Ulam term retains its unique representation by distinct smaller terms
even when more terms have been appended to the sequence. -/
lemma unique_old (k m a b c e : ℕ) (hm : m ∈ terms k) (ha : a ∈ terms k) (hb : b ∈ terms k)
    (hc : c ∈ terms k) (he : e ∈ terms k) (ap : 0 < a) (cp : 0 < c)
    (ab : a < b) (ce : c < e) (f : a + b = m) (g : c + e = m) : a = c := by
  induction k with
  | zero => simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at *; omega
  | succ k ih =>
    change m ∈ next (terms k) :: terms k at hm
    rcases List.mem_cons.mp hm with eq | old
    · obtain ⟨h,s,r,hl,ord,pos,_⟩ := terms_shape k
      have v := (Nat.sInf_mem ⟨_,cand_mem h s r ord pos⟩).2
      change (((h::s::r).toFinset ×ˢ (h::s::r).toFinset).filter
        fun p => p.1 < p.2 ∧ p.1 + p.2 = next (h::s::r)).card = 1 at v
      rw [← hl,← eq] at v
      obtain ⟨w,hw⟩ := Finset.card_eq_one.mp v
      have member (x : ℕ) (hx : x ∈ terms (k + 1)) (lt : x < m) : x ∈ terms k := by
        rcases List.mem_cons.mp hx with hh | hh
        · omega
        · exact hh
      have rep (x y : ℕ) (hx : x ∈ terms k) (hy : y ∈ terms k) (xy : x < y) (sm : x + y = m) : (x,y) = w := by
        apply Finset.mem_singleton.mp
        rw [← hw]
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hx,
          List.mem_toFinset.mpr hy⟩,xy,sm⟩
      exact congrArg Prod.fst ((rep a b (member a ha (by omega)) (member b hb (by omega)) ab f).trans
        (rep c e (member c hc (by omega)) (member e he (by omega)) ce g).symm)
    · have nextbig := below_next k old
      have member (x : ℕ) (hx : x ∈ terms (k + 1)) (lt : x < m) : x ∈ terms k := by
        rcases List.mem_cons.mp hx with hh | hh
        · omega
        · exact hh
      exact ih old (member a ha (by omega)) (member b hb (by omega))
        (member c hc (by omega)) (member e he (by omega))

/-- A translated additive triple cannot also consist of Ulam numbers unless
the translation makes one of the purported representations repeat a summand. -/
lemma forbid_triple {k a b d : ℕ} (ap : 0 < a) (ab : a < b) (dp : 0 < d) (dif : d ≠ b - a)
    (ha : a ∈ terms k) (hb : b ∈ terms k) (had : a + d ∈ terms k) (hbd : b + d ∈ terms k)
    (hc : a + b + d ∈ terms k) : False := by
  by_cases small : b < a + d
  · have := unique_old k (a + b + d) a (b + d) b (a + d) hc ha hbd hb had ap (by omega)
      (by omega) small (by omega) (by omega)
    omega
  · have := unique_old k (a + b + d) a (b + d) (a + d) b hc ha hbd had hb ap (by omega)
      (by omega) (by omega) (by omega) (by omega)
    omega

private lemma top_three {h s t : ℕ} {r : List ℕ} (ord : (h::s::t::r).Pairwise (· > ·))
    (v : ℕ) (hv : v ∈ h::s::t::r) : v = h ∨ v = s ∨ v ≤ t := by
  simp only [List.mem_cons] at hv
  rcases hv with e | e | e | hr
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · omega
  · have := List.rel_of_pairwise_cons (List.pairwise_cons.mp (List.pairwise_cons.mp ord).2).2 hr
    omega

/-- If the next term after q skips q + x, the old list must already have contained
a representation of q + x. Otherwise (x,q) becomes its unique representation. -/
lemma forced_pair (l : List ℕ) {q x N : ℕ} (hq : ∀ v ∈ l, v < q) (hx : x ∈ l)
    (pos : 0 < x) (sm : q + x < N) (bad : N ≤ next (q::l)) :
    ∃ u ∈ l, ∃ v ∈ l, u < v ∧ u + v = q + x := by
  by_contra! no
  have bound : next (q::l) ≤ q + x := by
    apply Nat.sInf_le
    refine ⟨by simp; omega, Finset.card_eq_one.mpr ⟨(x,q),?_⟩⟩
    ext ⟨u,v⟩
    simp only [Finset.mem_filter,Finset.mem_product,List.mem_toFinset,Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hu,hv⟩,lt,eq⟩
      rcases List.mem_cons.mp hv with eqv | hv
      · omega
      rcases List.mem_cons.mp hu with equ | hu
      · have := hq v hv; omega
      · exact False.elim (no u hu v hv lt eq)
    · rintro ⟨rfl,rfl⟩
      exact ⟨⟨List.mem_cons_of_mem _ hx,List.mem_cons_self⟩,hq _ hx,by omega⟩
  omega

/-- Above s + t every old representation contains h. A failed candidate q + x
therefore forces x + (q−h) to have been a term already. -/
lemma translate {h s t q x : ℕ} {r : List ℕ} (ord : (h::s::t::r).Pairwise (· > ·))
    (hq : ∀ v ∈ h::s::t::r, v < q) (hx : x ∈ h::s::t::r) (pos : 0 < x)
    (above : s + t < q + x) (below : q + x < 2 * h) (bad : 2 * h ≤ next (q::h::s::t::r)) :
    x + (q - h) ∈ h::s::t::r := by
  have hs := List.rel_of_pairwise_cons ord List.mem_cons_self
  have st := List.rel_of_pairwise_cons (List.pairwise_cons.mp ord).2 List.mem_cons_self
  have hq0 := hq h List.mem_cons_self
  obtain ⟨u,hu,v,hv,uv,eq⟩ := forced_pair _ hq hx pos below bad
  have vh : v = h := by
    rcases top_three ord v hv with e | e | e <;> rcases top_three ord u hu with f | f | f <;> omega
  rwa [show x + (q - h) = u by omega]

/-- In the part of (q,2h) above s + t a sum can only use one of the two largest
terms, h or q. A skipped interval therefore enforces both directions of a translation. -/
lemma periodic_end {h s t q x : ℕ} {r : List ℕ} (ord : (h::s::t::r).Pairwise (· > ·))
    (hq : ∀ v ∈ h::s::t::r, v < q) (pos : 0 < x) (above : s + t < q + x) (below : q + x < 2 * h)
    (bad : 2 * h ≤ next (q::h::s::t::r)) :
    x ∈ h::s::t::r ↔ x + (q - h) ∈ h::s::t::r := by
  refine ⟨fun hx => translate ord hq hx pos above below bad, ?_⟩
  intro mem
  by_contra miss
  have hs := List.rel_of_pairwise_cons ord List.mem_cons_self
  have st := List.rel_of_pairwise_cons (List.pairwise_cons.mp ord).2 List.mem_cons_self
  have qh := hq h List.mem_cons_self
  have bound : next (q::h::s::t::r) ≤ q + x := by
    apply OMA.R_oeis_a331729_R1_H2_R1.survives _ _ q hq (by omega) _ (by simpa using miss)
    change (((h::s::t::r).toFinset ×ˢ (h::s::t::r).toFinset).filter
      fun p => p.1 < p.2 ∧ p.1 + p.2 = q + x).card = 1
    refine Finset.card_eq_one.mpr ⟨(x + (q - h),h),?_⟩
    ext ⟨u,v⟩
    simp only [Finset.mem_filter,Finset.mem_product,List.mem_toFinset,Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hu,hv⟩,uv,eq⟩
      rcases top_three ord u hu with e | e | e <;> rcases top_three ord v hv with f | f | f <;> omega
    · rintro ⟨rfl,rfl⟩
      exact ⟨⟨mem,List.mem_cons_self⟩,by omega,by omega⟩
  omega

private lemma small_mem {k x : ℕ} (hk : 4 ≤ k) (hx : x ∈ ([1,2,3,4,6,8]:List ℕ)) :
    x ∈ terms k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction j with
  | zero =>
    have eq : terms 4 = [8,6,4,3,2,1] := by
      change next (terms 3) :: terms 3 = _
      rw [terms3, next64321]
    rw [eq]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
    tauto
  | succ j ih => exact List.mem_cons_of_mem _ ih

/-- Three Ulam terms above 4 cannot lie in an interval of length four. -/
private lemma wide_top {k h s t : ℕ} {r : List ℕ} (hk : 18 ≤ k)
    (hl : terms (k + 1) = h::s::t::r) : t + 4 < h := by
  have tail := (List.cons.inj hl).2
  change terms k = s::t::r at tail
  have hp := descending_terms (k + 1)
  rw [hl] at hp
  have hs := List.rel_of_pairwise_cons hp List.mem_cons_self
  have st := List.rel_of_pairwise_cons (List.pairwise_cons.mp hp).2 List.mem_cons_self
  have len := terms_length k
  rw [tail] at len
  simp at len
  have ht := u_ge (k + 1) (by omega)
  rw [(u_head k s t r tail (by omega)).2] at ht
  by_contra! narrow
  have small (j : ℕ) (lo : 0 < j) (hi : j ≤ 4) : j ∈ terms (k + 1) := by
    apply small_mem (by omega)
    simp
    omega
  have eq := unique_old (k + 1) h (h - s) s (h - t) t
    (by simp [hl]) (small _ (by omega) (by omega)) (by simp [hl])
    (small _ (by omega) (by omega)) (by simp [hl])
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  omega

/-- A failure of the two - term bound confines the recent gaps to two regimes and
forces exact periodicity on the part of the old set determined by the two top summands. -/
lemma obstruction {k h s t q : ℕ} {r : List ℕ} (hk : 18 ≤ k)
    (hl : terms (k + 1) = h::s::t::r) (heq : q = next (terms (k + 1))) (strict : q < h + t)
    (bad : 2 * h ≤ next (terms (k + 2))) :
    h - s ≤ q - h ∧ (q - h = s - t ∨ h - t ≤ q - h) ∧ q + 3 < s + t ∧
      (∀ x : ℕ, 0 < x → s + t < q + x → q + x < 2 * h → (x ∈ terms (k + 1) ↔ x + (q - h) ∈ terms (k + 1))) := by
  let d := q - h
  have allbelow (v : ℕ) (hv : v ∈ terms (k + 1)) : v < q := heq ▸ below_next _ hv
  have ord := descending_terms (k + 1)
  rw [hl] at ord
  have hs : s < h := List.rel_of_pairwise_cons ord List.mem_cons_self
  have st : t < s := List.rel_of_pairwise_cons (List.pairwise_cons.mp ord).2 List.mem_cons_self
  have wide := wide_top hk hl
  have qh := allbelow h (by simp [hl])
  have eqd : q = h + d := by dsimp [d]; omega
  have cand (x : ℕ) (pos : 0 < x) (loe : s + t < q + x) (hie : q + x < 2 * h) :
      x ∈ terms (k + 1) ↔ x + d ∈ terms (k + 1) := by
    have orig : terms (k + 2) = q::h::s::t::r := by
      change next (terms (k + 1))::terms (k + 1) = _
      rw [← heq,hl]
    rw [hl]
    apply periodic_end ord _ pos loe hie (orig ▸ bad)
    intro v hv
    apply allbelow
    rwa [hl]
  have classify (v : ℕ) (hv : v ∈ terms (k + 1)) := top_three ord v (hl ▸ hv)
  have lm : s - d ∈ terms (k + 1) := by
    apply (cand (s - d) (by omega) (by omega) (by omega)).mpr
    rw [show s - d + d = s by omega,hl]; simp
  have gap_t : s - t ≤ d := by have := classify _ lm; omega
  have gap_s : h - s ≤ d := by
    by_contra! e
    have sm := (cand s (by omega) (by omega) (by omega)).mp (by simp [hl])
    have := classify _ sm
    omega
  have either : d = s - t ∨ h - t ≤ d := by
    by_contra! contra
    have tm := (cand t (by omega) (by omega) (by omega)).mp (by simp [hl])
    have := classify _ tm
    omega
  have dp : 2 ≤ d := by omega
  refine ⟨gap_s,either,?_,cand⟩
  by_contra! upper
  let seeds : List ℕ := [1,2,3,4,6,8]
  have block (a b c i j : ℕ) (data : a ∈ seeds ∧ b ∈ seeds ∧ c ∈ seeds ∧ i ∈ seeds ∧ j ∈ seeds ∧
        0 < a ∧ 0 < i ∧ 0 < j ∧ i ≠ j ∧ i + a = c ∧ j + b = c ∧ a < b ∧ b < c)
      (lo : s + t < q + a) (hi : q + c < 2 * h) (left : i < a + d) (right : j < b + d) : False := by
    obtain ⟨ma,mb,mc,mi,mj,ap,ip,jp,ne,ic,jc,ab,bc⟩ := data
    have mem (v : ℕ) (hv : v ∈ seeds) : v ∈ terms (k + 1) := small_mem (by omega) hv
    have eff (v : ℕ) (mv : v ∈ seeds) (v1 : a ≤ v) (v2 : v ≤ c) : v + d ∈ terms (k + 1) :=
      (cand v (by omega) (by omega) (by omega)).mp (mem v mv)
    apply ne
    exact unique_old (k + 1) (c + d) i (a + d) j (b + d)
      (eff c mc (by omega) le_rfl) (mem i mi) (eff a ma le_rfl (by omega))
      (mem j mj) (eff b mb (by omega) (by omega)) ip jp left right (by omega) (by omega)
  rcases (show s + t ≤ q ∨ s + t = q + 1 ∨ s + t = q + 2 ∨ s + t = q + 3 by omega) with e | e | e | e
  · have first : 1 ∈ terms (k + 1) := small_mem (by omega) (by decide)
    have second : 2 ∈ terms (k + 1) := small_mem (by omega) (by decide)
    have third : 1 + 2 ∈ terms (k + 1) := small_mem (by omega) (by decide)
    exact forbid_triple (d:=d) (by decide : 0 < 1) (by decide : 1 < 2)
      (by omega) (by omega) first second
      ((cand 1 (by omega) (by omega) (by omega)).mp first)
      ((cand 2 (by omega) (by omega) (by omega)).mp second)
      ((cand (1 + 2) (by omega) (by omega) (by omega)).mp third)
  · exact block 2 3 4 2 1 (by decide) (by omega) (by omega) (by omega) (by omega)
  · exact block 3 4 6 3 2 (by decide) (by omega) (by omega) (by omega) (by omega)
  · exact block 4 6 8 4 2 (by decide) (by omega) (by omega) (by omega) (by omega)

/-- In the next lower band, each representation uses one of q,h,s as its larger
summand. The count of their admissible complements cannot be one. -/
lemma middle_obstruction {k h s t z q : ℕ} {r : List ℕ}
    (hl : terms (k + 1) = h::s::t::z::r) (heq : q = next (terms (k + 1)))
    (bad : 2 * h ≤ next (terms (k + 2))) (m : ℕ) (qm : q < m)
    (low : t + z < m) (high : m ≤ s + t) :
    ([q,h,s].filter (fun v => (terms (k + 1)).contains (m - v))).length ≠ 1 := by
  let l := terms (k + 1)
  have nxt : terms (k + 2) = q::l := by change next l :: l = q::l; rw [heq]
  have ord := descending_terms (k + 1)
  rw [hl] at ord
  have hs := List.rel_of_pairwise_cons ord List.mem_cons_self
  have rest := (List.pairwise_cons.mp ord).2
  have st := List.rel_of_pairwise_cons rest List.mem_cons_self
  have rest₂ := (List.pairwise_cons.mp rest).2
  have tz := List.rel_of_pairwise_cons rest₂ List.mem_cons_self
  have qh := below_next (k + 1) (show h ∈ terms (k + 1) by simp [hl])
  rw [← heq] at qh
  have classify (v : ℕ) (hv : v ∈ q::l) : v = q ∨ v = h ∨ v = s ∨ v = t ∨ v ≤ z := by
    change v ∈ q::terms (k + 1) at hv
    rw [hl] at hv
    simp only [List.mem_cons] at hv
    rcases hv with e | e | e | e | e | ev
    · omega
    · omega
    · omega
    · omega
    · omega
    · have := List.rel_of_pairwise_cons (List.pairwise_cons.mp rest₂).2 ev; omega
  intro count
  obtain ⟨v,hv⟩ := List.length_eq_one_iff.mp count
  have key (a : ℕ) : a ∈ ([q,h,s]:List ℕ) ∧ m - a ∈ l ↔ a = v := by
    change a ∈ [q,h,s] ∧ m - a ∈ terms (k + 1) ↔ a = v
    simpa only [List.mem_filter,List.contains_iff_mem,List.mem_singleton] using
      (show a ∈ ([q,h,s].filter (fun w => (terms (k + 1)).contains (m - w))) ↔ a ∈ [v] by rw [hv])
  obtain ⟨vin,comp⟩ := (key v).mpr rfl
  have casesv : v = q ∨ v = h ∨ v = s := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using vin
  have vbound : s ≤ v ∧ v ≤ q := by omega
  have vm : v ∈ q::l := by
    change v ∈ q::terms (k + 1)
    rcases casesv with e | e | e <;> simp [e,hl]
  have candidate : next (q::l) ≤ m := by
    apply Nat.sInf_le
    refine ⟨by simpa only [List.headD_cons] using qm, Finset.card_eq_one.mpr ⟨(m - v,v),?_⟩⟩
    ext ⟨a,b⟩
    simp only [Finset.mem_filter,Finset.mem_product,List.mem_toFinset,Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha,hb⟩,ab,sm⟩
      have bigger : b = q ∨ b = h ∨ b = s := by
        rcases classify b hb with e | e | e | e | e <;>
          rcases classify a ha with f | f | f | f | f <;> omega
      have al : a ∈ l := by
        rcases List.mem_cons.mp ha with eq | mem
        · omega
        · exact mem
      have be : b = v := (key b).mp ⟨by simpa only [List.mem_cons,List.not_mem_nil,or_false] using bigger,
        by rwa [show m - b = a by omega]⟩
      exact ⟨by omega,be⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨⟨List.mem_cons_of_mem _ comp,vm⟩,by omega,by omega⟩
  rw [nxt] at bad
  omega

/-- The next gap repeats the gap from t to s and is at least the most recent gap. -/
def H1 : Prop := ∀ k h s t z r, 18 ≤ k → terms (k + 1) = h :: s :: t :: z :: r →
  let l := terms (k + 1)
  let q := next l
  let d := q - h
  q < h + t → q + 3 < s + t → h - s ≤ d → d = s - t →
  (∀ x : ℕ, 0 < x → s + t < q + x → q + x < 2 * h → (x ∈ l ↔ x + d ∈ l)) →
  (∀ m : ℕ, q < m → t + z < m → m ≤ s + t →
    ([q,h,s].filter (fun v => l.contains (m - v))).length ≠ 1) →
  next (terms (k + 2)) < 2 * h

/-- The next gap is at least the sum of the two most recent gaps. -/
def H2 : Prop := ∀ k h s t z r, 18 ≤ k → terms (k + 1) = h :: s :: t :: z :: r →
  let l := terms (k + 1)
  let q := next l
  let d := q - h
  q < h + t → q + 3 < s + t → h - t ≤ d →
  (∀ x : ℕ, 0 < x → s + t < q + x → q + x < 2 * h → (x ∈ l ↔ x + d ∈ l)) →
  (∀ m : ℕ, q < m → t + z < m → m ≤ s + t →
    ([q,h,s].filter (fun v => l.contains (m - v))).length ≠ 1) →
  next (terms (k + 2)) < 2 * h

theorem main : H1 → H2 → OMA.R_oeis_a331729_R1_H2_R1.H2 := by
  intro one two k h s t r hk hl
  dsimp only
  intro strict _ _
  let q := next (terms (k + 1))
  change q < h + t at strict
  by_contra! bad
  obtain ⟨gs,branch,upper,period⟩ := obstruction hk hl (rfl : q = next (terms (k + 1))) strict bad
  cases r with
  | nil =>
    have len := terms_length (k + 1)
    rw [hl] at len
    simp at len
    omega
  | cons z r =>
    have table := middle_obstruction hl (rfl : q = next (terms (k + 1))) bad
    rcases branch with repeatGap | longGap
    · have := one k h s t z r hk hl strict upper gs repeatGap period table
      omega
    · have := two k h s t z r hk hl strict upper longGap period table
      omega

end OMA.R_oeis_a331729_R1_H2_R1_H2_R1
