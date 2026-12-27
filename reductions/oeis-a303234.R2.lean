import OMAStatements.S_oeis_a303234
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A cube-root sieve for OEIS A303234

Zhi-Wei Sun's conjecture, https://oeis.org/A303234.
Credit: @micmor624
The conversion to two squares was noted by @perturbedmuffin on the problem.
We isolate all obstructions that survive sieving up to the cube root.
The first part supplies an elementary proof of Fermat's theorem using the
involution of Don Zagier, A One-Sentence Proof That Every Prime p ≡ 1 (mod 4)
Is a Sum of Two Squares, American Mathematical Monthly 97 (1990), p. 144.
-/

namespace OMA.R_oeis_a303234_R2
open Finset OMA.S_oeis_a303234

private theorem paired {α : Type} (s : Finset α) (f : α → α)
    (hf : ∀ x ∈ s, f x ∈ s ∧ f (f x) = x ∧ f x ≠ x) : s.card % 2 = 0 := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨x,hx⟩ := hs
      obtain ⟨hy,hi,hne⟩ := hf x hx
      have hm : f x ∈ s.erase x := mem_erase.mpr ⟨hne, hy⟩
      have h := ih ((s.erase x).erase (f x))
        (lt_trans (erase_ssubset hm) (erase_ssubset hx)) (by
        intro z hz
        simp only [mem_erase] at hz ⊢
        obtain ⟨ha,hb,hc⟩ := hf z hz.2.2
        refine ⟨⟨?_,?_,ha⟩, hb, hc⟩
        · intro e
          rw [e, hi] at hb
          exact hz.2.1 hb.symm
        · intro e
          rw [e] at hb
          exact hz.1 hb.symm)
      have hp := card_pos.mpr ⟨_,hm⟩
      rw [card_erase_of_mem hm, card_erase_of_mem hx] at h
      rw [card_erase_of_mem hx] at hp
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

private theorem special {p x y z : ℕ} (hp : Nat.Prime p)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (he : x^2 + 4*y*z = p) :
    x + z ≠ y ∧ x ≠ 2*y ∧ (x = y → x = 1 ∧ z = p / 4) := by
  refine ⟨?_,?_,?_⟩
  · intro hh
    subst y
    exact Nat.not_prime_of_mul_eq (a:=x+2*z) (b:=x+2*z) (by rw [← he]; ring)
      (by omega) (by omega) hp
  · intro hh
    subst x
    exact Nat.not_prime_of_mul_eq (a:=4) (b:=y*y+y*z) (by rw [← he]; ring)
      (by decide) (by nlinarith) hp
  · intro h
    subst y
    have ex : x = 1 := by
      by_contra hn
      exact Nat.not_prime_of_mul_eq (a:=x) (b:=x+4*z) (by rw [← he]; ring)
        hn (by omega) hp
    subst x
    norm_num at he
    omega

set_option maxHeartbeats 1200000 in
theorem fermat {p : ℕ} (hp : Nat.Prime p) (h4 : p%4 = 1) :
    ∃ a b : ℕ, p = a^2 + b^2 := by
  let s := ((range (p+1)) ×ˢ ((range (p+1)) ×ˢ (range (p+1)))).filter
    fun t => 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.1^2 + 4*t.2.1*t.2.2 = p
  have hs (x y z : ℕ) : (x,y,z) ∈ s ↔ 0 < x ∧ 0 < y ∧ 0 < z ∧ x^2 + 4*y*z = p := by
    simp only [s, mem_filter, mem_product, mem_range]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain ⟨hx,hy,hz,he⟩ := h
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  let f : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun ⟨x,y,z⟩ =>
    if x+z < y then (x+2*z,z,y-(x+z))
    else if x < 2*y then (2*y-x,y,x+z-y)
    else (x-2*y,x+z-y,y)
  let e : ℕ × ℕ × ℕ := (1,1,p/4)
  have he : e ∈ s := by
    apply (hs 1 1 _).mpr
    have := hp.two_le
    norm_num
    omega
  have hf : ∀ t ∈ s, f t ∈ s ∧ f (f t) = t ∧ (f t = t → t = e) := by
    rintro ⟨x,y,z⟩ ht
    obtain ⟨hx,hy,hz,ht⟩ := (hs _ _ _).mp ht
    obtain ⟨hxy,hx2,hfix⟩ := special hp hx hy hz ht
    by_cases hl : x+z < y
    · simp only [f, if_pos hl, hs, if_neg (show ¬x+2*z+(y-(x+z)) < z by omega),
        if_neg (show ¬x+2*z < 2*z by omega), Prod.mk.injEq]
      refine ⟨⟨by omega,by omega,by omega,?_⟩, by simp only [and_true]; omega, ?_⟩
      · have H : y = y-(x+z)+x+z := by omega
        nlinarith [congrArg (fun v : ℕ => v*z) H]
      · rintro ⟨ee,_⟩
        omega
    by_cases hm : x < 2*y
    · simp only [f, if_neg hl, if_pos hm, hs,
        if_neg (show ¬2*y-x+(x+z-y) < y by omega),
        if_pos (show 2*y-x < 2*y by omega), Prod.mk.injEq]
      refine ⟨⟨by omega,by omega,by omega,?_⟩, by simp only [true_and]; omega, ?_⟩
      · have H : x+z-y+y = x+z := by omega
        have K : 2*y-x+x = 2*y := by omega
        nlinarith [congrArg (fun v : ℕ => v*y) H, congrArg (fun v : ℕ => v^2) K,
          congrArg (fun v : ℕ => v*x) K]
      · intro h
        have hx' : x = y := by omega
        obtain ⟨h1,h2⟩ := hfix hx'
        simp only [e, Prod.mk.injEq]
        omega
    · simp only [f, if_neg hl, if_neg hm, hs,
        if_pos (show x-2*y+y < x+z-y by omega), Prod.mk.injEq]
      refine ⟨⟨by omega,by omega,by omega,?_⟩, by simp only [true_and]; omega, ?_⟩
      · have H : x+z-y+y = x+z := by omega
        have K : x-2*y+2*y = x := by omega
        nlinarith [congrArg (fun v : ℕ => v*y) H, congrArg (fun v : ℕ => v^2) K,
          congrArg (fun v : ℕ => v*y) K]
      · rintro ⟨ee,_⟩
        omega
  have hefix : f e = e := by
    have := hp.two_le
    simp only [f,e, if_neg (show ¬1+p/4 < 1 by omega), if_pos (show 1 < 2*1 by decide),
      Prod.mk.injEq]
    simp only [true_and]; omega
  have hev := paired (s.erase e) f (by
    intro t h
    obtain ⟨hne,ht⟩ := mem_erase.mp h
    obtain ⟨hf1,hf2,hf3⟩ := hf t ht
    refine ⟨mem_erase.mpr ⟨?_,hf1⟩,hf2, fun h => hne (hf3 h)⟩
    intro et
    rw [et, hefix] at hf2
    exact hne hf2.symm)
  rw [card_erase_of_mem he] at hev
  by_contra h
  have hev' := paired s (fun ⟨x,y,z⟩ => (x,z,y)) (by
    rintro ⟨x,y,z⟩ ht
    obtain ⟨hx,hy,hz,he⟩ := (hs _ _ _).mp ht
    refine ⟨(hs _ _ _).mpr ⟨hx,hz,hy,by nlinarith⟩,rfl,?_⟩
    intro fz
    have : z = y := congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) fz
    subst z
    exact h ⟨x, 2*y, by nlinarith⟩)
  have := card_pos.mpr ⟨_,he⟩
  omega

private theorem norm_mul {m n a b c d : ℕ} (hx : m = a^2+b^2) (hy : n = c^2+d^2) :
    ∃ r s : ℕ, m*n = r^2+s^2 := by
  rw [hx,hy]
  rcases Nat.le_total (a*c) (b*d) with h | h
  · refine ⟨b*d-a*c,a*d+b*c,?_⟩
    have h' : b*d-a*c+a*c = b*d := by omega
    nlinarith [congrArg (fun x : ℕ => x^2) h', congrArg (fun x : ℕ => x*(a*c)) h']
  · refine ⟨a*c-b*d,a*d+b*c,?_⟩
    have h' : a*c-b*d+b*d = a*c := by omega
    nlinarith [congrArg (fun x : ℕ => x^2) h', congrArg (fun x : ℕ => x*(b*d)) h']

private theorem norm_of_clean (n : ℕ) (hn : 0 < n)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n → p%4 ≠ 3) : ∃ a b : ℕ, n = a^2+b^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 1
    · exact ⟨1,0,by omega⟩
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    have hm := hs p hp hd
    obtain ⟨m, rfl⟩ := hd
    have hpos : 0 < m := Nat.pos_of_mul_pos_left hn
    have hlt : m < p*m := by nlinarith [hp.two_le]
    obtain ⟨x,y,hxy⟩ := ih m hlt hpos (fun q hq hqm => hs q hq (dvd_mul_of_dvd_right hqm _))
    rcases hp.eq_two_or_odd with h2 | ho
    · subst p
      exact norm_mul (a:=1) (b:=1) (by decide) hxy
    · obtain ⟨a,b,hab⟩ := fermat hp (by omega)
      exact norm_mul hab hxy

private theorem inert_of_bad {t : ℕ} (ht : 0 < t)
    (h : ¬∃ x y : ℕ, t=x^2+y^2) : ∃ p : ℕ, p.Prime ∧ p%4=3 ∧ p ∣ t := by
  by_contra h'
  exact h (norm_of_clean t ht (fun p hp hd hm => h' ⟨p,hp,hm,hd⟩))

private theorem inert_of_three {t : ℕ} (ht : t%4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p%4=3 ∧ p ∣ t := by
  apply inert_of_bad (by omega)
  rintro ⟨x,y,rfl⟩
  rw [Nat.add_mod, pow_two, pow_two, Nat.mul_mod, Nat.mul_mod y y] at ht
  have sq (a : ℕ) : a%4 * (a%4) %4 = 0 ∨ a%4 * (a%4) %4 = 1 := by
    rcases show a%4 = 0 ∨ a%4 = 1 ∨ a%4 = 2 ∨ a%4 = 3 by omega with h|h|h|h <;>
      rw [h] <;> decide
  have := sq x
  have := sq y
  omega

/-- Among the shifts that pass the cube-root sieve, the only
possible obstructions have two different large inert prime divisors. -/
theorem large_pair {t : ℕ} (ht : t%4 = 1)
    (hs : ∀ p : ℕ, p.Prime → p%4=3 → p ∣ t → t < p^3)
    (hb : ¬∃ x y : ℕ, t = x^2+y^2) :
    ∃ p q c : ℕ, p.Prime ∧ q.Prime ∧ p%4=3 ∧ q%4=3 ∧ p < q ∧
      t = p*q*c ∧ t < p^3 ∧ c < p ∧
      (∀ r : ℕ, r.Prime → r ∣ c → r%4 ≠ 3) := by
  obtain ⟨p,hp,hpm,u,hu⟩ := inert_of_bad (by omega : 0<t) hb
  have hum : u%4 = 3 := by
    rw [hu, Nat.mul_mod, hpm] at ht
    omega
  obtain ⟨q,hq,hqm,c,hc⟩ := inert_of_three hum
  have htc : t = p*q*c := by rw [hu,hc,mul_assoc]
  have hpa := hs p hp hpm ⟨u,hu⟩
  have hqa := hs q hq hqm ⟨p*c,by rw [htc]; ring⟩
  have hcpz : 0 < c := by
    by_contra h'
    have : c=0 := by omega
    simp [this] at htc
    omega
  have hcb : c^3 < t := by
    rcases Nat.le_total p q with h | h
    · have hcp : c < p := by
        by_contra h'
        have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl p) h) (Nat.le_of_not_gt h')
        rw [htc, pow_succ, pow_two] at hpa
        omega
      rw [htc, pow_succ, pow_two]
      exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hcp hcpz) (Nat.mul_le_mul_left _ (hcp.le.trans h))) hcpz
    · have hcq : c < q := by
        by_contra h'
        have := Nat.mul_le_mul (Nat.mul_le_mul h (Nat.le_refl q)) (Nat.le_of_not_gt h')
        rw [htc, pow_succ, pow_two] at hqa
        omega
      rw [htc, pow_succ, pow_two]
      exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (hcq.trans_le h) hcpz) (Nat.mul_le_mul_left _ hcq.le)) hcpz
  have hclean : ∀ r : ℕ, r.Prime → r ∣ c → r%4 ≠ 3 := by
    intro r hr hd hm
    have hrt := hs r hr hm (htc.symm ▸ dvd_mul_of_dvd_right hd (p*q))
    have hrc : r ≤ c := Nat.le_of_dvd hcpz hd
    have := Nat.pow_le_pow_left hrc 3
    omega
  have hcp : c < p := by
    by_contra h'
    have := Nat.pow_le_pow_left (Nat.le_of_not_gt h') 3
    omega
  have hcq : c < q := by
    by_contra h'
    have := Nat.pow_le_pow_left (Nat.le_of_not_gt h') 3
    omega
  rcases lt_trichotomy p q with h | h | h
  · exact ⟨p,q,c,hp,hq,hpm,hqm,h,htc,hpa,hcp,hclean⟩
  · subst q
    obtain ⟨x,y,hn⟩ := norm_of_clean c
      hcpz hclean
    exact (hb ⟨p*x,p*y,by rw [htc, hn];ring⟩).elim
  · exact ⟨q,p,c,hq,hp,hqm,hpm,h,by rwa [mul_comm q p],hqa,hcq,hclean⟩

private theorem triangular_of_norm_le {m x y : ℕ} (h : 4*m+1=x^2+y^2)
    (hxy : y ≤ x) : ∃ a b : ℕ, a*(a+1)/2 + b*(b+1)/2 = m := by
  have odd : (x+y)%2=1 := by
    have hsum : (x+y)^2 = 4*m+1+2*(x*y) := by nlinarith
    by_contra hn
    have e : x+y=2*((x+y)/2) := by omega
    rw [e, mul_pow] at hsum
    norm_num at hsum
    omega
  let a := (x+y)/2
  let b := (x-y)/2
  have hx : x=a+b+1 := by unfold a b; omega
  have hy : y+b=a := by unfold a b; omega
  have he : 2*m=a*(a+1)+b*(b+1) := by
    rw [hx] at h
    nlinarith [congrArg (fun t : ℕ => t^2) hy, congrArg (fun t : ℕ => t*b) hy]
  have ev (u : ℕ) : u*(u+1)%2 = 0 := by
    rw [Nat.mul_mod]
    rcases show u%2=0 ∨ u%2=1 by omega with e|e
    · rw [e]; simp
    · rw [show (u+1)%2=0 by omega]; simp
  have := ev a
  have := ev b
  exact ⟨a,b,by omega⟩

private theorem triangular_of_norm {m x y : ℕ} (h : 4*m+1=x^2+y^2) :
    ∃ a b : ℕ, a*(a+1)/2 + b*(b+1)/2 = m := by
  rcases le_total y x with e|e
  · exact triangular_of_norm_le h e
  · rw [add_comm (x^2) (y^2)] at h
    exact triangular_of_norm_le h e

open scoped Classical

/-- Lower bound on the number of distinct shifts surviving the small inert primes.
The sieve discards all multiples, including those divisible by a prime square. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n →
    Nat.log2 n ≤ ((range (n+1)).filter fun m =>
      (∃ i j : ℕ, m + 2^i + 2^j = n) ∧
      ∀ p : ℕ, p.Prime → p%4 = 3 → p ∣ 4*m+1 → 4*m+1 < p^3).card

/-- A relative upper bound for the large pair count. The cofactor c has
only split primes. The exceptional count itself has no trial division
against small inert primes of the full candidate. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n →
    3 * ((range (n+1)).filter fun m =>
      (∃ i j : ℕ, m + 2^i + 2^j = n) ∧
      ∃ p q c : ℕ, p.Prime ∧ q.Prime ∧ p%4=3 ∧ q%4=3 ∧ p < q ∧
        4*m+1 = p*q*c ∧ 4*m+1 < p^3 ∧ c < p ∧
        (∀ r : ℕ, r.Prime → r ∣ c → r%4 ≠ 3)).card ≤
    2 * ((range (n+1)).filter fun m =>
      (∃ i j : ℕ, m + 2^i + 2^j = n) ∧
      ∀ p : ℕ, p.Prime → p%4 = 3 → p ∣ 4*m+1 → 4*m+1 < p^3).card

/-- The sieve bounds would actually give at least ceil(log2(n)/3)
different shifts that are sums of two triangular numbers. -/
theorem quantitative (h1 : H1) (h2 : H2) (n : ℕ) (hn : 1 < n) :
    Nat.log2 n ≤ 3 * ((range (n+1)).filter fun m =>
      (∃ i j : ℕ, m + 2^i + 2^j = n) ∧
      ∃ a b : ℕ, a*(a+1)/2 + b*(b+1)/2 = m).card := by
  let S := (range (n+1)).filter fun m =>
    (∃ i j : ℕ, m + 2^i + 2^j = n) ∧
    ∀ p : ℕ, p.Prime → p%4 = 3 → p ∣ 4*m+1 → 4*m+1 < p^3
  let B := (range (n+1)).filter fun m =>
    (∃ i j : ℕ, m + 2^i + 2^j = n) ∧
    ∃ p q c : ℕ, p.Prime ∧ q.Prime ∧ p%4=3 ∧ q%4=3 ∧ p < q ∧
      4*m+1 = p*q*c ∧ 4*m+1 < p^3 ∧ c < p ∧
      (∀ r : ℕ, r.Prime → r ∣ c → r%4 ≠ 3)
  let G := (range (n+1)).filter fun m =>
    (∃ i j : ℕ, m + 2^i + 2^j = n) ∧
    ∃ a b : ℕ, a*(a+1)/2 + b*(b+1)/2 = m
  have hs : S ⊆ G ∪ B := by
    intro m h
    obtain ⟨hm,ha,hp⟩ := mem_filter.mp h
    apply mem_union.mpr
    by_cases he : ∃ x y : ℕ, 4*m+1 = x^2+y^2
    · obtain ⟨x,y,hxy⟩ := he
      exact Or.inl (mem_filter.mpr ⟨hm,ha,triangular_of_norm hxy⟩)
    · exact Or.inr (mem_filter.mpr ⟨hm,ha,large_pair (by omega) hp he⟩)
  have hg : S.card ≤ G.card + B.card := (card_le_card hs).trans (card_union_le _ _)
  have hu : 3 * B.card ≤ 2 * S.card := h2 n hn
  have hl : Nat.log2 n ≤ S.card := h1 n hn
  change Nat.log2 n ≤ 3 * G.card
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a303234.main := by
  intro h1 h2 n hn
  have h := quantitative h1 h2 n hn
  have hl : 0 < Nat.log2 n := by
    rw [Nat.log2_def]
    split <;> omega
  obtain ⟨m,hm⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (lt_of_lt_of_le hl h))
  obtain ⟨_,⟨i,j,hij⟩,a,b,hab⟩ := mem_filter.mp hm
  exact ⟨_,_,⟨a,i,rfl⟩,⟨b,j,rfl⟩,by omega⟩

end OMA.R_oeis_a303234_R2
