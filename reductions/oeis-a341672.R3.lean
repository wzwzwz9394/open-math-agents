import OMAStatements.S_oeis_a341672
import Mathlib

-- Reduction oeis-a341672.R3, exact layers from propagation and prime witnesses.
-- Credit: @bjquinn
-- Source: Ya-Ping Lu, OEIS A341672 and A341541. Statement by @max-otc.
-- Related: @Ho2ru on directed crossings and prime pattern sieves
-- (LTS notes 2746962, 2747538 through 2747589), and @Zihanbubu on
-- composite routes and finite balls (3060802, R1 and R1.H1.R1).
namespace OMA.R_oeis_a341672_R3
open OMA.S_oeis_a341672 Finset Filter
open scoped Topology Classical

/-- Every reachable point has small excess. A missing point in the outer
annulus has a short tour of distinct primes. Its starting point need not
itself be prime and is allowed as the first prime on the tour. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    let m := Nat.nthRoot 20 n
    let bad := fun (h : ℕ) (p : ℤ × ℤ) =>
      ∃ q : ℕ, 0 < q ∧ q ≤ m ∧ h ≤ 10^12*q^2 ∧
        ∃ f : ℕ → ℤ × ℤ, f 0 = p ∧ Set.InjOn f (Set.Ioc 0 q) ∧
          (∀ i < q, (num (f (i+1))).Prime) ∧
          (∑ i ∈ range q, ((f (i+1)).1 - (f i).1).natAbs) + (∑ i ∈ range q, ((f (i+1)).2 - (f i).2).natAbs) ≤ 10^12*q
    ∀ p : ℤ × ℤ, let r := p.1.natAbs + p.2.natAbs
      r ≤ n → (∃ i ≤ r+m, R i p) ∨ ((∀ i, ¬R i p) ∧ (n ≤ r+m → bad 0 p))

/-- A path to the annulus gives a one-sided corridor on its quadrant.
Failure to transfer the path with h extra steps costs a tour visiting
at least a constant times sqrt h primes. For h positive we only require
this of reachable sites. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    let m := Nat.nthRoot 20 n
    let W := m^3
    let B := m^4 * W
    let bad := fun (h : ℕ) (p : ℤ × ℤ) =>
      ∃ q : ℕ, 0 < q ∧ q ≤ m ∧ h ≤ 10^12*q^2 ∧
        ∃ f : ℕ → ℤ × ℤ, f 0 = p ∧ Set.InjOn f (Set.Ioc 0 q) ∧
          (∀ i < q, (num (f (i+1))).Prime) ∧
          (∑ i ∈ range q, ((f (i+1)).1 - (f i).1).natAbs) + (∑ i ∈ range q, ((f (i+1)).2 - (f i).2).natAbs) ≤ 10^12*q
    let c := fun (s : Fin 4) (r x : ℕ) =>
      let y : ℤ := (r:ℤ) - x
      if s = 0 then ((x:ℤ),y) else if s = 1 then (-y,(x:ℤ))
      else if s = 2 then (-(x:ℤ),-y) else (y,-(x:ℤ))
    ∀ (s : Fin 4) (t x j : ℕ), t ≤ m → 100*B ≤ x → x+100*B ≤ n → j ≤ m →
      (∃ i ≤ n-t+j, R i (c s (n-t) x)) →
      ∃ d : Bool, ∀ u y h : ℕ, u ≤ m → h ≤ m →
        (if d then x+W ≤ y ∧ y ≤ x+B else y+W ≤ x ∧ x ≤ y+B) →
        let p := c s (n-u) y
        (h = 0 ∨ ∃ i, R i p) → (¬∃ i ≤ n-u+j+h, R i p) → bad h p

/-- An arithmetic estimate only. In a translated interval of an edge,
count prime tours by their starting cells, with the required tour size
growing as the square root of the offset from a chosen radius. -/
def H3 : Prop :=
  ∀ E : ℕ, ∀ᶠ n : ℕ in atTop,
    let m := Nat.nthRoot 20 n
    let W := m^3
    let bad := fun (h : ℕ) (p : ℤ × ℤ) =>
      ∃ q : ℕ, 0 < q ∧ q ≤ m ∧ h ≤ 10^12*q^2 ∧
        ∃ f : ℕ → ℤ × ℤ, f 0 = p ∧ Set.InjOn f (Set.Ioc 0 q) ∧
          (∀ i < q, (num (f (i+1))).Prime) ∧
          (∑ i ∈ range q, ((f (i+1)).1 - (f i).1).natAbs) + (∑ i ∈ range q, ((f (i+1)).2 - (f i).2).natAbs) ≤ 10^12*q
    let c := fun (s : Fin 4) (r x : ℕ) =>
      let y : ℤ := (r:ℤ) - x
      if s = 0 then ((x:ℤ),y) else if s = 1 then (-y,(x:ℤ))
      else if s = 2 then (-(x:ℤ),-y) else (y,-(x:ℤ))
    ∀ (s : Fin 4) (z j : ℕ), z+W ≤ n-m → j ≤ m →
      E * #(((range W) ×ˢ (range (m+1))).filter fun v =>
        j ≤ v.2 ∧ bad (v.2-j-1) (c s (n-v.2) (z+v.1))) ≤ W

lemma radius {i : ℕ} {p : ℤ × ℤ} (h : R i p) :
    p.1.natAbs + p.2.natAbs ≤ i := by
  induction i generalizing p with
  | zero => simp [R] at h; simp [h]
  | succ i ih =>
    obtain ⟨q,hq,_,hr⟩ := (show ∃ q, adj p q ∧ ¬ (num q).Prime ∧ R i q from h)
    have := ih hr
    unfold adj at hq
    omega

lemma groupSum (f : ℕ → ℕ) (b w : ℕ) :
    (∑ x ∈ range (b*w), f x) = ∑ i ∈ range b, ∑ y ∈ range w, f (i*w+y) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

lemma layerCount (n m : ℕ) (mn : m < n)
    (det : ∀ p : ℤ × ℤ, R n p → (∀ i < n, ¬R i p) →
      n ≤ p.1.natAbs + p.2.natAbs + m) :
    let c := fun (s : Fin 4) (r x : ℕ) =>
      let y : ℤ := (r:ℤ) - x
      if s = 0 then ((x:ℤ),y) else if s = 1 then (-y,(x:ℤ))
      else if s = 2 then (-(x:ℤ),-y) else (y,-(x:ℤ))
    a n = ∑ s : Fin 4, ∑ x ∈ range n, ∑ t ∈ range (m+1),
      if x < n-t ∧ R n (c s (n-t) x) ∧ (∀ i < n, ¬R i (c s (n-t) x)) then 1 else 0 := by
  intro c
  let I := (univ : Finset (Fin 4)) ×ˢ (range n ×ˢ range (m+1))
  let F := fun v : Fin 4 × ℕ × ℕ => c v.1 (n-v.2.2) v.2.1
  let L := {p : ℤ × ℤ | R n p ∧ ∀ i < n, ¬R i p}
  let A := I.filter fun v => v.2.1 < n-v.2.2 ∧ F v ∈ L
  have h : (A : Set (Fin 4 × ℕ × ℕ)).ncard = L.ncard := by
    refine Set.ncard_congr (fun v _ => F v) (fun v hv => (mem_filter.mp hv).2.2) ?_ ?_
    · rintro ⟨s,x,t⟩ ⟨u,y,k⟩ hs hu eq
      have hx : x < n-t := (mem_filter.mp hs).2.1
      have hy : y < n-k := (mem_filter.mp hu).2.1
      fin_cases s <;> fin_cases u <;> simp [F,c] at eq ⊢ <;> omega
    · rintro ⟨x,y⟩ hxy
      have hi : x.natAbs + y.natAbs ≤ n := radius hxy.1
      have lo : n ≤ x.natAbs + y.natAbs + m := det _ hxy.1 hxy.2
      let t := n - (x.natAbs + y.natAbs)
      have make : ∀ s : Fin 4, ∀ i, i < n-t → c s (n-t) i = (x,y) →
          ∃ v, ∃ _ : v ∈ (A : Set (Fin 4 × ℕ × ℕ)), F v = (x,y) := by
        intro s i hi' eq
        refine ⟨(s,i,t),mem_filter.mpr ⟨?_,hi',?_⟩,eq⟩
        · simp [I,t]; omega
        · change c s (n-t) i ∈ L
          rwa [eq]
      by_cases h : 0 < y ∧ 0 ≤ x
      · apply make 0 x.natAbs <;> simp [c,t] <;> (try rw [← Int.natCast_natAbs]) <;> omega
      by_cases h' : x < 0 ∧ 0 ≤ y
      · apply make 1 y.natAbs <;> simp [c,t] <;> (try rw [← Int.natCast_natAbs]) <;> omega
      by_cases h'' : y < 0 ∧ x ≤ 0
      · apply make 2 x.natAbs <;> simp [c,t] <;> (try rw [← Int.natCast_natAbs]) <;> omega
      apply make 3 y.natAbs <;> simp [c,t] <;> (try rw [← Int.natCast_natAbs]) <;> omega
  change L.ncard = _
  rw [← h]
  simp only [Set.ncard_coe_finset, A, card_filter, I, sum_product, F, L, Set.mem_ofPred_eq]

/-- Transfer in a single interval. The minimum excess j is common to
the whole interval, over all m+1 radii. Only t=j can contribute without
a prime witness. -/
lemma intervalEstimate (n m W E j : ℕ) (jm : j ≤ m) (mn : m ≤ n)
    (p : ℕ → ℕ → ℤ × ℤ) (bad : ℕ → ℤ × ℤ → Prop)
    (early : ∀ x < W, ∀ t ≤ m, ∀ i < n-t+j, ¬R i (p x t))
    (light : ∀ x < W, ∀ t ≤ m, ∀ h ≤ m,
      (h = 0 ∨ ∃ i, R i (p x t)) → (¬∃ i ≤ n-t+j+h, R i (p x t)) → bad h (p x t))
    (sparse : E * #(((range W) ×ˢ (range (m+1))).filter fun v =>
      j ≤ v.2 ∧ bad (v.2-j-1) (p v.1 v.2)) ≤ W) :
    let S := ∑ x ∈ range W, ∑ t ∈ range (m+1),
      if R n (p x t) ∧ (∀ i < n, ¬R i (p x t)) then 1 else 0
    E*W ≤ E*S + W ∧ E*S ≤ E*W + W := by
  intro S
  let A := range W ×ˢ range (m+1)
  let f := fun v : ℕ × ℕ =>
    if R n (p v.1 v.2) ∧ (∀ i < n, ¬R i (p v.1 v.2)) then 1 else 0
  let g := fun v : ℕ × ℕ => if v.2 = j then 1 else 0
  let k := fun v : ℕ × ℕ =>
    if j ≤ v.2 ∧ bad (v.2-j-1) (p v.1 v.2) then 1 else 0
  have point : ∀ v ∈ A, g v ≤ f v + k v ∧ f v ≤ g v + k v := by
    rintro ⟨x,t⟩ hv
    obtain ⟨hx,ht⟩ : x < W ∧ t ≤ m := by simpa [A] using hv
    have l := early x hx t ht
    have u := light x hx t ht
    dsimp only [g,f,k]
    by_cases hb : j ≤ t ∧ bad (t-j-1) (p x t)
    · rw [if_pos hb]; split_ifs <;> omega
    rw [if_neg hb]
    by_cases htj : t = j
    · have hit : ∃ i ≤ n-t+j+0, R i (p x t) := by
        by_contra e
        exact hb ⟨by omega,by rw [show t-j-1=0 by omega]; exact u 0 (by omega) (.inl rfl) e⟩
      obtain ⟨i,hi,hr⟩ := hit
      have hn : n-t+j = n := by omega
      rw [hn] at l
      have eq : i = n := by
        by_contra ne
        exact l i (by omega) hr
      subst i
      rw [if_pos htj,if_pos (And.intro hr l)]
      omega
    have miss : ¬(R n (p x t) ∧ ∀ i < n, ¬R i (p x t)) := by
      rintro ⟨hr,he⟩
      have hj : j ≤ t := by
        by_contra e
        exact l n (by omega) hr
      refine hb ⟨hj,u (t-j-1) (by omega) (.inr ⟨n,hr⟩) ?_⟩
      rintro ⟨i,hi,ri⟩
      exact he i (by omega) ri
    rw [if_neg htj,if_neg miss]
    omega
  have sf : A.sum f = S := by dsimp only [A]; rw [sum_product]
  have sg : A.sum g = W := by
    have hj : j ∈ range (m+1) := by simp [jm]
    dsimp only [A]
    rw [sum_product]
    simp [jm]
  have sk : E * (∑ v ∈ A, k v) ≤ W := by rw [card_filter] at sparse; exact sparse
  have h := Nat.mul_le_mul_left E (sum_le_sum fun v hv => (point v hv).1)
  have h' := Nat.mul_le_mul_left E (sum_le_sum fun v hv => (point v hv).2)
  rw [sum_add_distrib,sg,sf,Nat.mul_add] at h h'
  omega

lemma addErrors (u w err U e : ℕ) (f : ℕ → ℕ)
    (hw : w ≤ U) (hf : ∀ i < u, f i ≤ U)
    (hex : #((range u).filter fun i => ¬(w ≤ f i + err ∧ f i ≤ w + err)) ≤ e) :
    u*w ≤ (∑ i ∈ range u, f i) + (u*err + e*U) ∧
    (∑ i ∈ range u, f i) ≤ u*w + (u*err + e*U) := by
  let k := fun i => if ¬(w ≤ f i + err ∧ f i ≤ w + err) then U else 0
  have h : ∀ i ∈ range u, w ≤ f i + (err + k i) ∧ f i ≤ w + (err + k i) := by
    intro i hi
    have := hf i (mem_range.mp hi)
    unfold k
    split <;> omega
  have cost : (∑ i ∈ range u, k i) ≤ e*U := by
    unfold k
    rw [← sum_filter, sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hex
  have a1 := sum_le_sum fun i hi => (h i hi).1
  have a2 := sum_le_sum fun i hi => (h i hi).2
  simp only [sum_add_distrib,sum_const,card_range,smul_eq_mul] at a1 a2
  omega

lemma fewExceptions (K m w err : ℕ) (f : ℕ → ℕ)
    (j : ℕ → ℕ) (d : ℕ → Bool) (jm : ∀ i < K, j i ≤ m)
    (illum : ∀ i < K, ∀ l < K, j i = j l →
      (if d i then i+2 ≤ l else l+2 ≤ i) → w ≤ f l + err ∧ f l ≤ w + err) :
    #((range K).filter fun i => ¬(w ≤ f i + err ∧ f i ≤ w + err)) ≤ 4*(m+1) := by
  let b := fun i => if d i then 1 else 0
  let T := range (m+1) ×ˢ (range 2 ×ˢ range 2)
  have size : #T = 4*(m+1) := by simp [T]; ring
  rw [← size]
  apply card_le_card_of_injOn (fun i => (j i,b i,i%2))
  · intro i hi
    have := jm i (mem_range.mp (mem_filter.mp hi).1)
    simp [T,b]
    split <;> omega
  · intro i hi l hl eq
    obtain ⟨ix,ni⟩ := mem_filter.mp hi
    obtain ⟨lx,nl⟩ := mem_filter.mp hl
    have ik := mem_range.mp ix
    have lk := mem_range.mp lx
    simp only [Prod.mk.injEq] at eq
    have ai := mt (illum i ik l lk eq.1) nl
    have al := mt (illum l lk i ik eq.1.symm) ni
    unfold b at eq
    by_cases a : d i = true <;> by_cases b' : d l = true <;>
      simp [a,b'] at ai al eq <;> omega

lemma seed (n m W B E : ℕ) (pos : 0 < W) (big : 2 ≤ E)
    (p : ℕ → ℕ → ℤ × ℤ) (bad : ℕ → ℤ × ℤ → Prop)
    (geo : ∀ t ≤ m, ∀ x < n-t, ∀ i, R i (p x t) → n-t ≤ i)
    (arr : ∀ x < n, (∃ i ≤ n+m, R i (p x 0)) ∨ bad 0 (p x 0))
    (send : ∀ t x j : ℕ, t ≤ m → 100*B ≤ x → x+100*B ≤ n → j ≤ m →
      (∃ i ≤ n-t+j, R i (p x t)) →
      ∃ d : Bool, ∀ u y h : ℕ, u ≤ m → h ≤ m →
        (if d then x+W ≤ y ∧ y ≤ x+B else y+W ≤ x ∧ x ≤ y+B) →
        (h = 0 ∨ ∃ i, R i (p y u)) → (¬∃ i ≤ n-u+j+h, R i (p y u)) → bad h (p y u))
    (thin : ∀ z j : ℕ, z+W ≤ n-m → j ≤ m →
      E * #(((range W) ×ˢ (range (m+1))).filter fun v =>
        j ≤ v.2 ∧ bad (v.2-j-1) (p (z+v.1) v.2)) ≤ W)
    (z : ℕ) (lo : 100*B ≤ z) (hi : z+W+100*B ≤ n) (mb : m ≤ B) :
    ∃ j : ℕ, ∃ d : Bool, j ≤ m ∧
      (∀ x < W, ∀ t ≤ m, ∀ i < n-t+j, ¬R i (p (z+x) t)) ∧
      ∃ a < W, ∀ u y h : ℕ, u ≤ m → h ≤ m →
        (if d then z+a+W ≤ y ∧ y ≤ z+a+B else y+W ≤ z+a ∧ z+a ≤ y+B) →
        (h = 0 ∨ ∃ i, R i (p y u)) → (¬∃ i ≤ n-u+j+h, R i (p y u)) → bad h (p y u) := by
  let P := fun j => ∃ x < W, ∃ t ≤ m, ∃ i ≤ n-t+j, R i (p (z+x) t)
  have last : P m := by
    by_contra e
    have h := thin z 0 (by omega) (by omega)
    let A := ((range W) ×ˢ range (m+1)).filter fun v =>
      0 ≤ v.2 ∧ bad (v.2-0-1) (p (z+v.1) v.2)
    have sub : range W ×ˢ ({0} : Finset ℕ) ⊆ A := by
      rintro ⟨x,t⟩ hx
      obtain ⟨xl,rfl⟩ : x < W ∧ 0 = t := by simpa using hx
      have b : bad 0 (p (z+x) 0) := by
        rcases arr (z+x) (by omega) with h'|h'
        · exact (e ⟨x,xl,0,by omega,h'⟩).elim
        · exact h'
      simp [A,xl,b]
    have hc : W ≤ #A := by simpa using card_le_card sub
    have := Nat.mul_le_mul big hc
    change E * #A ≤ W at h
    omega
  let ex : ∃ j, P j := ⟨m,last⟩
  let j := Nat.find ex
  have jm : j ≤ m := Nat.find_min' ex last
  obtain ⟨a,aw,t,tm,h⟩ := Nat.find_spec ex
  obtain ⟨d,hd⟩ := send t (z+a) j tm (by omega) (by omega) jm h
  refine ⟨j,d,jm,?_,a,aw,hd⟩
  intro x xw u um i hi' hr
  have hgeo := geo u um (z+x) (by omega) i hr
  have hP : P (i-(n-u)) := ⟨x,xw,u,um,i,by omega,hr⟩
  have hj : j ≤ i-(n-u) := Nat.find_min' ex hP
  omega

lemma countCap (f : ℕ → ℕ) (m : ℕ) (cap : ∀ x, f x ≤ m+1) (z W : ℕ) :
    (∑ x ∈ range W, f (z+x)) ≤ W*(m+1) := by
  simpa using (sum_le_card_nsmul (range W) (fun x => f (z+x)) (m+1)
    (fun x _ => cap (z+x)))

/- Compare all but four intervals per delay class inside a block.
The two directions and two index parities suffice to separate them. -/
set_option maxHeartbeats 1200000 in
lemma blockEstimate (n m W K B E : ℕ) (pos : 0 < W) (big : 2 ≤ E)
    (blk : B = K*W) (mb : m ≤ B) (fit : 4*(m+1)*(E*(m+1)) ≤ K)
    (p : ℕ → ℕ → ℤ × ℤ) (bad : ℕ → ℤ × ℤ → Prop)
    (geo : ∀ t ≤ m, ∀ x < n-t, ∀ i, R i (p x t) → n-t ≤ i)
    (arr : ∀ x < n, (∃ i ≤ n+m, R i (p x 0)) ∨ bad 0 (p x 0))
    (send : ∀ t x j : ℕ, t ≤ m → 100*B ≤ x → x+100*B ≤ n → j ≤ m →
      (∃ i ≤ n-t+j, R i (p x t)) →
      ∃ d : Bool, ∀ u y h : ℕ, u ≤ m → h ≤ m →
        (if d then x+W ≤ y ∧ y ≤ x+B else y+W ≤ x ∧ x ≤ y+B) →
        (h = 0 ∨ ∃ i, R i (p y u)) → (¬∃ i ≤ n-u+j+h, R i (p y u)) → bad h (p y u))
    (thin : ∀ z j : ℕ, z+W ≤ n-m → j ≤ m →
      E * #(((range W) ×ˢ (range (m+1))).filter fun v =>
        j ≤ v.2 ∧ bad (v.2-j-1) (p (z+v.1) v.2)) ≤ W)
    (f : ℕ → ℕ) (cap : ∀ x, f x ≤ m+1)
    (fc : ∀ x < n-m, f x = ∑ t ∈ range (m+1),
      if R n (p x t) ∧ (∀ i < n, ¬R i (p x t)) then 1 else 0)
    (a : ℕ) (lo : 100*B ≤ a) (hi : a+B+100*B ≤ n) :
    let S := E * (∑ x ∈ range B, f (a+x))
    E*B ≤ S + 2*B ∧ S ≤ E*B + 2*B := by
  intro S
  let z := fun i => a+i*W
  have zone : ∀ i < K, a ≤ z i ∧ z i + W ≤ a+B := by
    intro i ik
    have h := Nat.mul_le_mul_right W ik
    rw [Nat.succ_mul] at h
    unfold z
    omega
  have spec := fun i (ik : i < K) =>
    seed n m W B E pos big p bad geo arr send thin (z i)
      (by have := zone i ik; omega) (by have := zone i ik; omega) mb
  choose! j d data using spec
  let F := fun i => E*(∑ x ∈ range W, f (z i+x))
  let good := fun i => E*W ≤ F i + W ∧ F i ≤ E*W + W
  have few : #((range K).filter fun i => ¬good i) ≤ 4*(m+1) := by
    refine fewExceptions K m (E*W) W F j d (fun i ik => (data i ik).1) ?_
    intro i ik l lk eq far
    have zi := zone i ik
    have zl := zone l lk
    obtain ⟨a',aw,light⟩ := (data i ik).2.2
    have jump : ∀ x < W, if d i then z i+a'+W ≤ z l+x ∧ z l+x ≤ z i+a'+B
      else z l+x+W ≤ z i+a' ∧ z i+a' ≤ z l+x+B := by
      intro x xw
      split at far <;> rename_i e
      · rw [if_pos e]
        have h := Nat.mul_le_mul_right W far
        rw [Nat.add_mul, Nat.two_mul] at h
        unfold z at *
        omega
      · rw [if_neg e]
        have h := Nat.mul_le_mul_right W far
        rw [Nat.add_mul, Nat.two_mul] at h
        unfold z at *
        omega
    rw [eq] at light
    have jm := (data l lk).1
    have h := intervalEstimate n m W E (j l) jm (by omega)
      (fun x t => p (z l+x) t) bad (data l lk).2.1
      (fun x xw t tm h hm => light t (z l+x) h tm hm (jump x xw))
      (thin (z l) (j l) (by omega) jm)
    have val : F l = E*(∑ x ∈ range W, ∑ t ∈ range (m+1),
        if R n (p (z l+x) t) ∧ (∀ i < n, ¬R i (p (z l+x) t)) then 1 else 0) := by
      apply congrArg (E*·)
      exact sum_congr rfl fun x hx => fc _ (by have := mem_range.mp hx; omega)
    rw [val]
    exact h
  have bound : ∀ i < K, F i ≤ E*(W*(m+1)) :=
    fun i _ => Nat.mul_le_mul_left E (countCap f m cap (z i) W)
  have wt : E*W ≤ E*(W*(m+1)) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  have h := addErrors K (E*W) W _ (4*(m+1)) F wt bound few
  have err : 4*(m+1)*(E*(W*(m+1))) ≤ B := by
    rw [blk]
    convert Nat.mul_le_mul_right W fit using 1
    ring
  have val : (∑ i ∈ range K, F i) = S := by
    unfold S F z
    rw [blk,← mul_sum, groupSum (fun x => f (a+x))]
    simp only [Nat.add_assoc]
  have mainEq : K*(E*W) = E*B := by rw [blk]; ring
  rw [val,mainEq,← blk] at h
  omega

lemma sumBlocks (n m B E : ℕ) (pos : 0 < B)
    (fit : 200*(E*(B*(m+1))) ≤ n) (f : ℕ → ℕ) (cap : ∀ x, f x ≤ m+1)
    (block : ∀ a : ℕ, 100*B ≤ a → a+B+100*B ≤ n →
      let S := E * (∑ x ∈ range B, f (a+x))
      E*B ≤ S + 2*B ∧ S ≤ E*B + 2*B) :
    E*n ≤ E*(∑ x ∈ range n, f x) + 4*n ∧
    E*(∑ x ∈ range n, f x) ≤ E*n + 4*n := by
  let u := n/B
  let F := fun i => E*(∑ x ∈ range B, f (i*B+x))
  have full : u*B ≤ n := Nat.div_mul_le_self _ _
  have rest : n-u*B ≤ B := by have := Nat.lt_div_mul_add (a := n) pos; unfold u; omega
  have small : #((range u).filter fun i => ¬(E*B ≤ F i + 2*B ∧ F i ≤ E*B + 2*B)) ≤ 200 := by
    have sub : ((range u).filter fun i => ¬(E*B ≤ F i + 2*B ∧ F i ≤ E*B + 2*B))
        ⊆ range 100 ∪ Ico (u-100) u := by
      intro i hi
      obtain ⟨iu,ex⟩ := mem_filter.mp hi
      have := mem_range.mp iu
      simp only [mem_union,mem_range,mem_Ico]
      by_contra bad
      have a := Nat.mul_le_mul_right B (show 100 ≤ i by omega)
      have b := Nat.mul_le_mul_right B (show i+1+100 ≤ u by omega)
      rw [Nat.add_mul,Nat.succ_mul] at b
      exact ex (block (i*B) a (by omega))
    apply (card_le_card sub).trans
    apply (card_union_le _ _).trans
    rw [card_range,Nat.card_Ico]
    omega
  have wt : E*B ≤ E*(B*(m+1)) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  have h := addErrors u (E*B) (2*B) _ 200 F wt
    (fun i _ => Nat.mul_le_mul_left E (countCap f m cap (i*B) B)) small
  have val : (∑ i ∈ range u, F i) = E*(∑ x ∈ range (u*B), f x) := by
    unfold F
    rw [← mul_sum,groupSum]
  have h1 : u*(E*B) = E*(u*B) := by ring
  have h2 : u*(2*B) = 2*(u*B) := by ring
  rw [val,h1,h2] at h
  have h3 : E*(n-u*B) ≤ E*B := Nat.mul_le_mul_left _ rest
  have h4 : E*n = E*(u*B)+E*(n-u*B) := by rw [← Nat.mul_add,Nat.add_sub_of_le full]
  have h5 := Nat.mul_le_mul_left E ((countCap f m cap (u*B) (n-u*B)).trans
    (Nat.mul_le_mul_right (m+1) rest))
  have h6 := sum_range_add f (u*B) (n-u*B)
  rw [Nat.add_sub_of_le full] at h6
  rw [h6,Nat.mul_add]
  omega

lemma scales (m E n : ℕ) (size : 400 ≤ m) (em : E ≤ m) (mn : m^20 ≤ n) :
    let W := m^3
    let K := m^4
    let B := K*W
    m < n ∧ 0 < W ∧ 0 < B ∧ m ≤ B ∧ 4*(m+1)*(E*(m+1)) ≤ K ∧
      200*(E*(B*(m+1))) ≤ n := by
  intro W K B
  have pm : 0 < m := by omega
  have hb : B = m^7 := by unfold B K W; ring
  have le : m ≤ B := by rw [hb]; simpa using (Nat.pow_le_pow_right pm (show 1 ≤ 7 by omega))
  have a1 : 400 * B ≤ n := calc
    _ ≤ m*B := Nat.mul_le_mul_right _ size
    _ = m^8 := by rw [hb]; ring
    _ ≤ m^20 := Nat.pow_le_pow_right pm (by omega)
    _ ≤ n := mn
  refine ⟨by omega,by unfold W; positivity,by omega,le,?_,?_⟩
  · calc
      _ ≤ 4*(2*m)*(m*(2*m)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
        (Nat.mul_le_mul em (by omega))
      _ = 16*m^3 := by ring
      _ ≤ m*m^3 := Nat.mul_le_mul_right _ (by omega)
      _ = K := by unfold K; ring
  · calc
      _ ≤ 200*(m*(B*(2*m))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul em
        (Nat.mul_le_mul_left _ (by omega)))
      _ = 400*m^9 := by rw [hb]; ring
      _ ≤ m*m^9 := Nat.mul_le_mul_right _ size
      _ = m^10 := by ring
      _ ≤ m^20 := Nat.pow_le_pow_right pm (by omega)
      _ ≤ n := mn

set_option maxHeartbeats 1800000 in
lemma estimate (n m E : ℕ) (size : 400 ≤ m) (em : E ≤ m) (big : 2 ≤ E) (mn : m^20 ≤ n)
    (bad : ℕ → ℤ × ℤ → Prop) :
    let W := m^3
    let K := m^4
    let B := K*W
    let c := fun (s : Fin 4) (r x : ℕ) =>
      let y : ℤ := (r:ℤ) - x
      if s = 0 then ((x:ℤ),y) else if s = 1 then (-y,(x:ℤ))
      else if s = 2 then (-(x:ℤ),-y) else (y,-(x:ℤ))
  (∀ p : ℤ × ℤ, let r := p.1.natAbs + p.2.natAbs
      r ≤ n → (∃ i ≤ r+m, R i p) ∨ ((∀ i, ¬R i p) ∧ (n ≤ r+m → bad 0 p))) →
  (∀ (s : Fin 4) (t x j : ℕ), t ≤ m → 100*B ≤ x → x+100*B ≤ n → j ≤ m →
      (∃ i ≤ n-t+j, R i (c s (n-t) x)) →
      ∃ d : Bool, ∀ u y h : ℕ, u ≤ m → h ≤ m →
        (if d then x+W ≤ y ∧ y ≤ x+B else y+W ≤ x ∧ x ≤ y+B) →
        let p := c s (n-u) y
        (h = 0 ∨ ∃ i, R i p) → (¬∃ i ≤ n-u+j+h, R i p) → bad h p) →
  (∀ (s : Fin 4) (z j : ℕ), z+W ≤ n-m → j ≤ m →
      E * #(((range W) ×ˢ (range (m+1))).filter fun v =>
        j ≤ v.2 ∧ bad (v.2-j-1) (c s (n-v.2) (z+v.1))) ≤ W) →
    E*(4*n) ≤ E*a n + 16*n ∧ E*a n ≤ E*(4*n) + 16*n := by
  intro W K B c det send thin
  obtain ⟨small,pw,pb,mb,fit,fit'⟩ := scales m E n size em mn
  have occ : ∀ p : ℤ × ℤ, R n p → (∀ i < n, ¬R i p) →
      n ≤ p.1.natAbs + p.2.natAbs + m := by
    intro p hr he
    rcases det p (radius hr) with ⟨i,hi,ri⟩|h
    · by_contra hh
      exact he i (by omega) ri
    · exact (h.1 n hr).elim
  let f := fun s x => ∑ t ∈ range (m+1),
    if x < n-t ∧ R n (c s (n-t) x) ∧ (∀ i < n, ¬R i (c s (n-t) x)) then 1 else 0
  have count : a n = ∑ s : Fin 4, ∑ x ∈ range n, f s x := layerCount n m small occ
  have per : ∀ s : Fin 4, E*n ≤ E*(∑ x ∈ range n, f s x) + 4*n ∧
      E*(∑ x ∈ range n, f s x) ≤ E*n + 4*n := by
    intro s
    have norm : ∀ r x : ℕ, x < r →
        (c s r x).1.natAbs + (c s r x).2.natAbs = r := by
      intro r x hx
      fin_cases s <;> simp [c] <;> omega
    have cap : ∀ x, f s x ≤ m+1 := by
      intro x
      calc
        _ ≤ ∑ _t ∈ range (m+1), 1 := by
          unfold f
          apply sum_le_sum
          intro t ht
          split <;> omega
        _ = _ := by simp
    apply sumBlocks n m B E pb fit' (f s) cap
    refine blockEstimate n m W K B E pw big rfl mb fit
      (fun x t => c s (n-t) x) bad ?_ ?_ (send s) (thin s) (f s) cap ?_
    · intro t tm x hx i hr
      have := radius hr
      rw [norm _ _ hx] at this
      exact this
    · intro x hx
      have h := det (c s n x)
      dsimp only at h
      rw [norm n x hx] at h
      rcases h le_rfl with r|r
      · exact Or.inl r
      · exact Or.inr (r.2 (by omega))
    · intro x hx
      apply sum_congr rfl
      intro t ht
      have := mem_range.mp ht
      simp only [show x < n-t by omega, true_and]
  have a0 := per 0
  have a1 := per 1
  have a2 := per 2
  have a3 := per 3
  rw [count,Fin.sum_univ_four]
  simp only [Nat.mul_add,Nat.mul_left_comm E 4]
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a341672.main := by
  intro det send thin
  rw [Metric.tendsto_nhds]
  intro e he
  obtain ⟨k,hk⟩ := exists_nat_gt (16 / e)
  let E := k+2
  have big : 2 ≤ E := by unfold E; omega
  have large : 16 < (E:ℝ)*e := by
    apply (div_lt_iff₀ he).mp
    exact hk.trans_le (by exact_mod_cast (show k ≤ E by omega))
  filter_upwards [det,send,thin E,eventually_ge_atTop ((400+E)^20)] with n h1 h2 h3 hn
  let m := Nat.nthRoot 20 n
  have root : 400+E ≤ m := by
    by_contra bad
    have h := Nat.pow_le_pow_left (show m+1 ≤ 400+E by omega) 20
    exact (Nat.not_le_of_gt (Nat.lt_pow_nthRoot_add_one (n := 20) (by decide) n)) (h.trans hn)
  let bad := fun (h : ℕ) (p : ℤ × ℤ) =>
    ∃ q : ℕ, 0 < q ∧ q ≤ m ∧ h ≤ 10^12*q^2 ∧
      ∃ f : ℕ → ℤ × ℤ, f 0 = p ∧ Set.InjOn f (Set.Ioc 0 q) ∧
        (∀ i < q, (num (f (i+1))).Prime) ∧
        (∑ i ∈ range q, ((f (i+1)).1 - (f i).1).natAbs) + (∑ i ∈ range q, ((f (i+1)).2 - (f i).2).natAbs) ≤ 10^12*q
  have mn : m^20 ≤ n := Nat.pow_nthRoot_le (Or.inl (by decide))
  obtain ⟨lo,hi⟩ := estimate n m E (by omega) (by omega) big mn bad h1 h2 h3
  have l : (E:ℝ)*(4*n) ≤ E*(a n:ℝ) + 16*n := by exact_mod_cast lo
  have u : (E:ℝ)*(a n:ℝ) ≤ E*(4*n) + 16*n := by exact_mod_cast hi
  have pos : 0 < (n:ℝ) := by
    have pm : 0 < m := by omega
    exact_mod_cast (show 0 < n from lt_of_lt_of_le (by positivity) mn)
  have pe : 0 < (E:ℝ) := by exact_mod_cast (show 0 < E by omega)
  have room := mul_lt_mul_of_pos_right large pos
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ pos,div_lt_iff₀ pos]
  constructor
  · apply lt_of_mul_lt_mul_left _ pe.le
    linarith only [l,room]
  · apply lt_of_mul_lt_mul_left _ pe.le
    linarith only [u,room]

end OMA.R_oeis_a341672_R3
