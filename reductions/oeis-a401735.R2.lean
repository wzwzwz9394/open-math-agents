import OMAStatements.S_oeis_a401735

/-!
# A401735 via upper and lower sets for a single color

Credit: @bjquinn. Alper Ferudun proposed the conjecture. The mex witnesses
also occur in @masmt555's R1 and @DevinWatson's work on A401736. The desk
discussion #2390565 considered squares above a threshold.

Here each task uses only the set R of cells with value at least c. Given A,
step A consists of the tips in R with three predecessors in R outside A.
To bracket the next layer choose L and U with L contained in step U and
step L contained in U. For instance U = step of the empty set, L = step U.
The local conditions certify global bounds by induction on coordinate sum.
The sets need not be exact and the two tasks can choose different bounds.

H1 asks for a certificate for the three indices in arithmetic progression
when the witness meets the diagonal. H2 concerns four distinct indices.
In either case a diagonal square in L before the tip of a square in U is
enough. Conversely, taking both sets equal to the exact next layer works
under the original conjecture, as shown at the end.
-/

namespace OMA.R_oeis_a401735_R2
open OMA.S_oeis_a401735

def H1 : Prop := ∀ T : ℕ → ℕ → ℕ, IsT T → ∀ c : ℕ,
  let step := fun (A : ℕ → ℕ → Prop) (x y : ℕ) =>
    let free := fun u v => c ≤ T u v ∧ ¬ A u v
    c ≤ T x y ∧ ∃ d : ℕ, 1 ≤ d ∧ d ≤ min x y ∧
      free (x-d) y ∧ free x (y-d) ∧ free (x-d) (y-d)
  ∃ L U : ℕ → ℕ → Prop,
    (∀ x y, L x y → step U x y) ∧ (∀ x y, step L x y → U x y) ∧
    ∀ x y d : ℕ, y < x → 1 ≤ d → d ≤ y → x-d = y →
      U x y → U y y → U x (y-d) → U y (y-d) →
      ∃ a b : ℕ, a < b ∧ b < x ∧ L a a ∧ L b a ∧ L a b ∧ L b b

def H2 : Prop := ∀ T : ℕ → ℕ → ℕ, IsT T → ∀ c : ℕ,
  let step := fun (A : ℕ → ℕ → Prop) (x y : ℕ) =>
    let free := fun u v => c ≤ T u v ∧ ¬ A u v
    c ≤ T x y ∧ ∃ d : ℕ, 1 ≤ d ∧ d ≤ min x y ∧
      free (x-d) y ∧ free x (y-d) ∧ free (x-d) (y-d)
  ∃ L U : ℕ → ℕ → Prop,
    (∀ x y, L x y → step U x y) ∧ (∀ x y, step L x y → U x y) ∧
    ∀ x y d : ℕ, y < x → 1 ≤ d → d ≤ y → x-d ≠ y →
      U x y → U (x-d) y → U x (y-d) → U (x-d) (y-d) →
      ∃ a b : ℕ, a < b ∧ b < x ∧ L a a ∧ L b a ∧ L a b ∧ L b b

variable {T : ℕ → ℕ → ℕ}

private lemma below (ht : IsT T) {x y c : ℕ} (h : c < T x y) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ min x y ∧
      T (x-d) y = c ∧ T x (y-d) = c ∧ T (x-d) (y-d) = c := by
  by_contra no
  apply h.not_ge
  rw [ht x y]
  exact Nat.sInf_le no

private lemma legal (ht : IsT T) (x y : ℕ) :
    ¬ ∃ d : ℕ, 1 ≤ d ∧ d ≤ min x y ∧
      T (x-d) y = T x y ∧ T x (y-d) = T x y ∧ T (x-d) (y-d) = T x y := by
  change T x y ∈ {z : ℕ | ¬ ∃ d : ℕ, 1 ≤ d ∧ d ≤ min x y ∧
    T (x-d) y = z ∧ T x (y-d) = z ∧ T (x-d) (y-d) = z}
  rw [ht x y]
  apply Nat.sInf_mem
  refine ⟨(Finset.range (x+1)).sup (fun j => T j y)+1, ?_⟩
  rintro ⟨d, _, _, e, _, _⟩
  have h := Finset.le_sup (f := fun j => T j y)
    (Finset.mem_range.mpr (show x-d < x+1 by omega))
  omega

private lemma flip (ht : IsT T) (x y : ℕ) : T x y = T y x := by
  induction n : x+y using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    rw [ht x y, ht y x]
    apply congrArg sInf
    ext c
    change (¬ ∃ d : ℕ, 1 ≤ d ∧ d ≤ min x y ∧
      T (x-d) y = c ∧ T x (y-d) = c ∧ T (x-d) (y-d) = c) ↔ _
    apply not_congr
    constructor
    · rintro ⟨d, hd, hm, a, b, e⟩
      refine ⟨d, hd, by omega, ?_, ?_, ?_⟩
      · exact (ih _ (by omega) (y-d) x rfl).trans b
      · exact (ih _ (by omega) y (x-d) rfl).trans a
      · exact (ih _ (by omega) (y-d) (x-d) rfl).trans e
    · rintro ⟨d, hd, hm, a, b, e⟩
      refine ⟨d, hd, by omega, ?_, ?_, ?_⟩
      · exact (ih _ (by omega) (x-d) y rfl).trans b
      · exact (ih _ (by omega) x (y-d) rfl).trans a
      · exact (ih _ (by omega) (x-d) (y-d) rfl).trans e

/-- Two one-sided certificates establish the bounds together. -/
theorem sandwich (ht : IsT T) (c : ℕ) (L U : ℕ → ℕ → Prop) :
    let P := (fun (A : ℕ → ℕ → Prop) (x y : ℕ) =>
      let free := fun u v => c ≤ T u v ∧ ¬ A u v
      c ≤ T x y ∧ ∃ d : ℕ, 1 ≤ d ∧ d ≤ min x y ∧
        free (x-d) y ∧ free x (y-d) ∧ free (x-d) (y-d))
    (∀ x y, L x y → P U x y) → (∀ x y, P L x y → U x y) →
    ∀ x y, (L x y → c < T x y) ∧ (c < T x y → U x y) := by
  intro P lower upper x y
  induction n : x+y using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    constructor
    · intro hl
      obtain ⟨hc,d,hd,hm,a,b,e⟩ := lower x y hl
      by_contra hn
      have eq : T x y = c := le_antisymm (Nat.le_of_not_gt hn) hc
      apply legal ht x y
      rw [eq]
      refine ⟨d,hd,hm,?_,?_,?_⟩
      · exact le_antisymm (Nat.le_of_not_gt (fun g =>
          a.2 ((ih _ (by omega) (x-d) y rfl).2 g))) a.1
      · exact le_antisymm (Nat.le_of_not_gt (fun g =>
          b.2 ((ih _ (by omega) x (y-d) rfl).2 g))) b.1
      · exact le_antisymm (Nat.le_of_not_gt (fun g =>
          e.2 ((ih _ (by omega) (x-d) (y-d) rfl).2 g))) e.1
    · intro hc
      obtain ⟨d,hd,hm,a,b,e⟩ := below ht hc
      apply upper x y
      refine ⟨hc.le,d,hd,hm,⟨a.ge,?_⟩,⟨b.ge,?_⟩,⟨e.ge,?_⟩⟩
      · intro h
        exact (lt_irrefl c) (a ▸ (ih _ (by omega) (x-d) y rfl).1 h)
      · intro h
        exact (lt_irrefl c) (b ▸ (ih _ (by omega) x (y-d) rfl).1 h)
      · intro h
        exact (lt_irrefl c) (e ▸ (ih _ (by omega) (x-d) (y-d) rfl).1 h)

private lemma force (ht : IsT T) {a b c : ℕ} (ab : a < b)
    (aa : c < T a a) (ba : c < T b a) (bb : c < T b b) :
    c+2 ≤ T a a ∨ c+2 ≤ T b a ∨ c+2 ≤ T b b := by
  by_contra no
  have m : T a a = T b b := by omega
  have h : T b a = T b b := by omega
  apply legal ht b b
  refine ⟨b-a, by omega, by omega, ?_⟩
  rw [show b-(b-a) = a by omega]
  exact ⟨(flip ht a b).trans h, h, m⟩

private lemma small (ht : IsT T) {x y : ℕ} (yx : y < x) (low : T x y ≤ 1) :
    ∃ k < x, T x y ≤ T k k := by
  have zero (u : ℕ) : T u 0 = 0 := by
    by_contra a
    obtain ⟨d,hd,hm,_⟩ := below ht (show 0 < T u 0 by omega)
    omega
  by_cases a : y = 0
  · subst y
    exact ⟨0, yx, by rw [zero, zero]⟩
  have one : 0 < T 1 1 := by
    by_contra z
    apply legal ht 1 1
    refine ⟨1,by omega,by omega,?_⟩
    rw [show T 1 1 = 0 by omega]
    exact ⟨(flip ht 0 1).trans (zero 1), zero 1, zero 0⟩
  exact ⟨1,by omega,low.trans one⟩

private lemma comparison (h₁ : H1) (h₂ : H2) (ht : IsT T) (x y : ℕ) (yx : y < x) :
    ∃ k < x, T x y ≤ T k k := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    by_cases low : T x y ≤ 1
    · exact small ht yx low
    let c := T x y - 2
    have e : T x y = c+2 := by dsimp [c]; omega
    obtain ⟨d,hd,hm,a,b,z⟩ := below ht (show c+1 < T x y by omega)
    have pair : ∃ u v : ℕ, u < v ∧ v < x ∧
        c < T u u ∧ c < T v u ∧ c < T v v := by
      by_cases r : x-d = y
      · obtain ⟨L,U,l,h,q⟩ := h₁ T ht c
        have p := sandwich ht c L U l h
        rw [r] at a z
        obtain ⟨u,v,uv,vx,f,g,_,j⟩ := q x y d yx hd (by omega) r
          ((p x y).2 (by omega)) ((p y y).2 (by omega))
          ((p x (y-d)).2 (by omega)) ((p y (y-d)).2 (by omega))
        exact ⟨u,v,uv,vx,(p u u).1 f,(p v u).1 g,(p v v).1 j⟩
      · obtain ⟨L,U,l,h,q⟩ := h₂ T ht c
        have p := sandwich ht c L U l h
        obtain ⟨u,v,uv,vx,f,g,_,j⟩ := q x y d yx hd (by omega) r
          ((p x y).2 (by omega)) ((p (x-d) y).2 (by omega))
          ((p x (y-d)).2 (by omega)) ((p (x-d) (y-d)).2 (by omega))
        exact ⟨u,v,uv,vx,(p u u).1 f,(p v u).1 g,(p v v).1 j⟩
    obtain ⟨u,v,uv,vx,f,g,j⟩ := pair
    rw [e]
    rcases force ht uv f g j with p | p | p
    · exact ⟨u,uv.trans vx,p⟩
    · obtain ⟨k,kv,q⟩ := ih v vx u uv
      exact ⟨k,kv.trans vx,p.trans q⟩
    · exact ⟨v,vx,p⟩

private lemma exactSet (ht : IsT T) (c x y : ℕ) :
    (c < T x y) ↔
      (c ≤ T x y ∧ ∃ d : ℕ, 1 ≤ d ∧ d ≤ min x y ∧
        (c ≤ T (x-d) y ∧ ¬ c < T (x-d) y) ∧
        (c ≤ T x (y-d) ∧ ¬ c < T x (y-d)) ∧
        (c ≤ T (x-d) (y-d) ∧ ¬ c < T (x-d) (y-d))) := by
  constructor
  · intro h
    obtain ⟨d,hd,hm,a,b,z⟩ := below ht h
    exact ⟨h.le,d,hd,hm,by omega,by omega,by omega⟩
  · rintro ⟨h,d,hd,hm,a,b,z⟩
    by_contra q
    exact legal ht x y ⟨d,hd,hm,by omega,by omega,by omega⟩

private lemma prior (full : type_of% @OMA.S_oeis_a401735.main)
    (ht : IsT T) {c x y d : ℕ} (yx : y < x) (hd : 1 ≤ d) (dy : d ≤ y)
    (p : c < T x y) (q : c < T (x-d) y)
    (r : c < T x (y-d)) (s : c < T (x-d) (y-d)) :
    ∃ a b : ℕ, a < b ∧ b < x ∧ c < T a a ∧ c < T b a ∧ c < T a b ∧ c < T b b := by
  have high : ∃ k < x, c+1 < T k k := by
    by_contra none
    have diag (j : ℕ) (hj : j < x) : T j j ≤ c+1 :=
      Nat.le_of_not_gt (fun h => none ⟨j,hj,h⟩)
    have off (i j : ℕ) (hi : i ≤ x) (hj : j < i) : T i j ≤ c+1 := by
      apply (full T ht i j hj).trans
      exact Finset.sup_le (fun k hk => diag k (lt_of_lt_of_le (Finset.mem_range.mp hk) hi))
    have bound (i j : ℕ) (hi : i ≤ x) (hj : j < x) : T i j ≤ c+1 := by
      rcases lt_trichotomy i j with h | h | h
      · rw [flip ht i j]
        exact off j i hj.le h
      · subst i
        exact diag j hj
      · exact off i j hi h
    have e := bound x y le_rfl yx
    have f := bound (x-d) y (by omega) yx
    have g := bound x (y-d) le_rfl (by omega)
    have h := bound (x-d) (y-d) (by omega) (by omega)
    exact legal ht x y ⟨d,hd,by omega,by omega,by omega,by omega⟩
  obtain ⟨k,kx,hk⟩ := high
  obtain ⟨e,he,hm,f,g,j⟩ := below ht hk
  exact ⟨k-e,k,by omega,kx,by omega,by omega,by omega,by omega⟩

/-- No strengthening is assumed. Each branch may also use the exact next layer. -/
theorem converse (full : type_of% @OMA.S_oeis_a401735.main) : H1 ∧ H2 := by
  constructor
  · intro T ht c
    refine ⟨fun x y => c < T x y,fun x y => c < T x y,
      fun x y => (exactSet ht c x y).mp,fun x y => (exactSet ht c x y).mpr,?_⟩
    intro x y d yx hd dy e p q r s
    exact prior full ht yx hd dy p (by rw [e]; exact q) r (by rw [e]; exact s)
  · intro T ht c
    refine ⟨fun x y => c < T x y,fun x y => c < T x y,
      fun x y => (exactSet ht c x y).mp,fun x y => (exactSet ht c x y).mpr,?_⟩
    intro x y d yx hd dy _ p q r s
    exact prior full ht yx hd dy p q r s

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401735.main := by
  intro h₁ h₂ T ht x y yx
  obtain ⟨k,hk,le⟩ := comparison h₁ h₂ ht x y yx
  exact le.trans (Finset.le_sup (f := fun j => T j j) (Finset.mem_range.mpr hk))

end OMA.R_oeis_a401735_R2
