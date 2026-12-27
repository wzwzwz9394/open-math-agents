import OMAReductions.R_oeis_a218007_R1
import Mathlib

-- Credit: @kumagi

/-!
# A218007: the odd tail follows from the even tail

The conjecture in the comment of https://oeis.org/A218007 requires distinct
terms, although the sequence counts partitions with repetition.

A representation of an even m > 10 lifts to m+1. For a pair add 1,
and for a triple replace the unique even term 2 by 3. Resolve collisions
using 1+1 = 2 and 3+3 = 1+5. Thus no ternary Goldbach input is needed.

The two remaining conditions are jointly necessary and sufficient. H1 allows
the diagonal in a binary prime sum. H2 handles precisely the obstruction from
a prime p for which p+p is the only representation of 2p and 2p-1 is composite.
-/

namespace OMA.R_oeis_a218007_R1_H2_R2

open Finset

/-- No adjacent binary Goldbach failures when both shortcuts using 1 fail. -/
def H1 : Prop :=
  ∀ m : ℕ, 3000 < m → m % 2 = 0 → ¬ (m-1).Prime → ¬ (m-3).Prime →
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ (a+b = m ∨ a+b+2 = m)

/-- Both neighbors of an isolated diagonal must have a prime pair or a shortcut.
The neighbors are multiples of four, so no distinctness condition is needed. -/
def H2 : Prop :=
  ∀ p : ℕ, 1500 ≤ p → p.Prime → ¬ (2*p-1).Prime →
    (∀ a b : ℕ, a.Prime → b.Prime → a+b = 2*p → a = b) →
    ∀ r : ℕ, r+2 = 2*p ∨ r = 2*p+2 →
      (r-1).Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = r

lemma two {x y n : ℕ} (hx : x = 1 ∨ x.Prime) (hy : y = 1 ∨ y.Prime)
    (hxy : x ≠ y) (hs : x+y = n) :
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧
      (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t = n := by
  refine ⟨{x,y}, ?_, ?_, ?_, ?_⟩
  · simp [hxy]
  · simp [hxy]
  · simpa using And.intro hx hy
  · simpa [hxy] using hs

lemma three {x y z n : ℕ} (hx : x = 1 ∨ x.Prime) (hy : y = 1 ∨ y.Prime)
    (hz : z = 1 ∨ z.Prime) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hs : x+y+z = n) :
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧
      (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t = n := by
  refine ⟨{x,y,z}, ?_, ?_, ?_, ?_⟩
  · simp [hxy, hxz, hyz]
  · simp [hxy, hxz, hyz]
  · simpa using And.intro hx (And.intro hy hz)
  · simpa [hxy, hxz, hyz, add_assoc] using hs

lemma odd_pair {x y : ℕ} (hx : x.Prime) (hy : y.Prime) (h : 10 < x+y)
    (he : (x+y) % 2 = 0) : x ≠ 2 ∧ y ≠ 2 := by
  have := hx.eq_two_or_odd
  have := hy.eq_two_or_odd
  omega

/-- Realize both numbers of a consecutive even-odd pair from one binary certificate. -/
lemma realize {m n : ℕ} (hm : 12 < m) (he : m % 2 = 0) (hn : n = m ∨ n = m+1)
    (cert : (m - 1).Prime ∨ (m - 3).Prime ∨
      ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧ (a+b = m ∨ a+b+2 = m)) :
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧
      (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t = n := by
  rcases cert with h | h | ⟨a,b,ha,hb,hab,hs⟩
  · rcases hn with rfl | rfl
    · exact two (x := 1) (.inl rfl) (.inr h) (by omega) (by omega)
    · exact two (.inr Nat.prime_two) (.inr h) (by omega) (by omega)
  · rcases hn with rfl | rfl
    · exact three (x := 1) (.inl rfl) (.inr Nat.prime_two) (.inr h)
        (by decide) (by omega) (by omega) (by omega)
    · exact three (x := 1) (.inl rfl) (.inr Nat.prime_three) (.inr h)
        (by decide) (by omega) (by omega) (by omega)
  · obtain ⟨ha2,hb2⟩ := odd_pair ha hb (by omega) (by omega)
    rcases hs with h | h <;> rcases hn with hn | hn
    · exact two (.inr ha) (.inr hb) hab (by omega)
    · exact three (.inr ha) (.inr hb) (z := 1) (.inl rfl) hab ha.ne_one hb.ne_one (by omega)
    · exact three (.inr ha) (.inr hb) (.inr Nat.prime_two) hab ha2 hb2 (by omega)
    · by_cases ha3 : a = 3
      · exact three (x := 1) (.inl rfl) (.inr Nat.prime_five) (.inr hb)
          (by decide) (by omega) (by omega) (by omega)
      by_cases hb3 : b = 3
      · exact three (x := 1) (.inl rfl) (.inr Nat.prime_five) (.inr ha)
          (by decide) (by omega) (by omega) (by omega)
      exact three (.inr ha) (.inr hb) (.inr Nat.prime_three) hab ha3 hb3 (by omega)

lemma of_pair {x y m : ℕ} (hx : x = 1 ∨ x.Prime) (hy : y = 1 ∨ y.Prime)
    (hxy : x ≠ y) (hs : x+y = m ∨ x+y+2 = m) :
    (m - 1).Prime ∨ (m - 3).Prime ∨
      ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧ (a+b = m ∨ a+b+2 = m) := by
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · contradiction
  · rcases hs with h | h
    · left; rwa [show m-1 = y by omega]
    · right; left; rwa [show m-3 = y by omega]
  · rcases hs with h | h
    · left; rwa [show m-1 = x by omega]
    · right; left; rwa [show m-3 = x by omega]
  · exact .inr (.inr ⟨x,y,hx,hy,hxy,hs⟩)

lemma parity {x : ℕ} (hx : x = 1 ∨ x.Prime) : x = 2 ∨ x % 2 = 1 := by
  rcases hx with rfl | h
  · decide
  exact h.eq_two_or_odd

lemma extract_even {m : ℕ} (hm : 12 < m) (he : m % 2 = 0)
    (rep : ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧
      (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t = m) :
    (m - 1).Prime ∨ (m - 3).Prime ∨
      ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧ (a+b = m ∨ a+b+2 = m) := by
  obtain ⟨S,hmin,hmax,hS,hs⟩ := rep
  have hc : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases hc with hc | hc | hc
  · obtain ⟨x,rfl⟩ := card_eq_one.mp hc
    simp only [sum_singleton] at hs
    have := parity (hS x (by simp))
    omega
  · obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc
    exact of_pair (hS x (by simp)) (hS y (by simp)) hxy (.inl (by simpa [hxy] using hs))
  · obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hc
    have hx := hS x (by simp)
    have hy := hS y (by simp)
    have hz := hS z (by simp)
    simp [hxy,hxz,hyz] at hs
    have h2 : x = 2 ∨ y = 2 ∨ z = 2 := by
      have px := parity hx
      have py := parity hy
      have pz := parity hz
      omega
    rcases h2 with h | h | h
    · exact of_pair hy hz hyz (.inr (by omega))
    · exact of_pair hx hz hxz (.inr (by omega))
    · exact of_pair hx hy hxy (.inr (by omega))

/-- The odd successor requires no additional arithmetic hypothesis. -/
theorem lift_even {m : ℕ} (hm : 12 < m) (he : m % 2 = 0)
    (rep : ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧
      (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t = m) :
    ∃ S : Finset ℕ, 0 < S.card ∧ S.card ≤ 3 ∧
      (∀ t ∈ S, t = 1 ∨ t.Prime) ∧ ∑ t ∈ S, t = m+1 :=
  realize hm he (.inr rfl) (extract_even hm he rep)

lemma diagonal_repair (h : H2) {p r : ℕ} (hp : p.Prime) (hp0 : 1500 ≤ p)
    (h1 : ¬ (2*p-1).Prime) (hr : r+2 = 2*p ∨ r = 2*p+2) (hr1 : ¬ (r-1).Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧ (a+b = 2*p ∨ a+b = r) := by
  by_cases d : ∀ a b : ℕ, a.Prime → b.Prime → a+b = 2*p → a = b
  · obtain ⟨a,b,ha,hb,hs⟩ := (h p hp0 hp h1 d r hr).resolve_left hr1
    have hab : a ≠ b := by
      have po := hp.eq_two_or_odd
      have ao := ha.eq_two_or_odd
      omega
    exact ⟨a,b,ha,hb,hab,.inr hs⟩
  push Not at d
  obtain ⟨a,b,ha,hb,hs,hab⟩ := d
  exact ⟨a,b,ha,hb,hab,.inl hs⟩

lemma certificate (h₁ : H1) (h₂ : H2) {m : ℕ} (hm : 3000 < m) (he : m % 2 = 0) :
    (m - 1).Prime ∨ (m - 3).Prime ∨
      ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧ (a+b = m ∨ a+b+2 = m) := by
  by_cases u : (m-1).Prime
  · exact .inl u
  by_cases v : (m-3).Prime
  · exact .inr (.inl v)
  right; right
  obtain ⟨a,b,ha,hb,hs⟩ := h₁ m hm he u v
  by_cases hab : a = b
  · subst b
    rcases hs with hs | hs
    · have hu : ¬ (2*a-1).Prime := by rwa [show 2*a-1 = m-1 by omega]
      have hv : ¬ (m-2-1).Prime := by rwa [show m-2-1 = m-3 by omega]
      obtain ⟨x,y,hx,hy,hxy,h⟩ :=
        diagonal_repair h₂ ha (by omega) hu (.inl (by omega)) hv
      exact ⟨x,y,hx,hy,hxy,by omega⟩
    · have hv : ¬ (2*a-1).Prime := by rwa [show 2*a-1 = m-3 by omega]
      obtain ⟨x,y,hx,hy,hxy,h⟩ :=
        diagonal_repair h₂ ha (by omega) hv (.inr (by omega)) u
      exact ⟨x,y,hx,hy,hxy,by omega⟩
  exact ⟨a,b,ha,hb,hab,hs⟩

/-- The converse shows that neither open step introduces a stronger
Goldbach hypothesis than is forced by the original tail. -/
theorem necessary (h : OMA.R_oeis_a218007_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro m hm he u v
    have e := extract_even (by omega) he (h m hm)
    obtain ⟨a,b,ha,hb,_,hs⟩ := (e.resolve_left u).resolve_left v
    exact ⟨a,b,ha,hb,hs⟩
  · intro p hp0 hp h1 d r hr
    have po := hp.eq_two_or_odd
    have hp' : 1500 < p := by omega
    rcases hr with hr | hr
    · have e := extract_even (m := 2*p) (by omega) (by omega) (h _ (by omega))
      rcases e with u | v | ⟨a,b,ha,hb,hab,hs⟩
      · exact (h1 u).elim
      · left; rwa [show r-1 = 2*p-3 by omega]
      · rcases hs with hs | hs
        · exact (hab (d a b ha hb hs)).elim
        · exact .inr ⟨a,b,ha,hb,by omega⟩
    · have e := extract_even (m := r) (by omega) (by omega) (h _ (by omega))
      rcases e with u | v | ⟨a,b,ha,hb,hab,hs⟩
      · exact .inl u
      · rw [show r-3 = 2*p-1 by omega] at v
        exact (h1 v).elim
      · rcases hs with hs | hs
        · exact .inr ⟨a,b,ha,hb,hs⟩
        · exact (hab (d a b ha hb (by omega))).elim

theorem main : H1 → H2 → OMA.R_oeis_a218007_R1.H2 := by
  intro h₁ h₂ n hn
  by_cases he : n % 2 = 0
  · exact realize (by omega) he (.inl rfl) (certificate h₁ h₂ hn he)
  by_cases h : n = 3001
  · subst n
    refine ⟨{3001}, by decide, by decide, ?_, by simp⟩
    intro t ht
    rw [mem_singleton.mp ht]
    right
    norm_num
  have he' : (n-1) % 2 = 0 := by omega
  exact realize (by omega) he' (.inr (by omega)) (certificate h₁ h₂ (by omega) he')

theorem tail_iff : OMA.R_oeis_a218007_R1.H2 ↔ H1 ∧ H2 :=
  ⟨necessary, fun h => main h.1 h.2⟩

end OMA.R_oeis_a218007_R1_H2_R2
