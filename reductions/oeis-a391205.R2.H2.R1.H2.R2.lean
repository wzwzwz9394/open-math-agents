import OMAReductions.R_oeis_a391205_R2_H2_R1

-- Credit: @artifint-eu
-- This refinement removes all bases with exactly four nonzero digits.
-- It builds on the A391205 statement and the sparse-digit reductions.

namespace OMA.R_oeis_a391205_R2_H2_R1_H2_R2
open OMA.S_oeis_a391205

private theorem shift (n s k : ℕ) :
    7 ∈ Nat.digits 10 ((n*10^s)^k) ↔ 7 ∈ Nat.digits 10 (n^k) := by
  rw [Nat.mul_comm n]
  exact OMA.R_oeis_a391205_R2.shift n s k

set_option maxRecDepth 8192 in
private theorem exceptionalFour :
    7 ∈ Nat.digits 10 (9980001^8) ∧
    ∀ k : ℕ, k < 8 → 7 ∉ Nat.digits 10 (9980001^k) := by
  constructor
  · decide +kernel
  · intro j hj
    interval_cases j <;> decide +kernel

private theorem peel {l : List ℕ} (h : (∀ d ∈ l, d ≤ 9 ∧ d ≠ 7)) {k : ℕ} (hn : ((l).filter (fun d => d != 0)).length = k+1) :
    ∃ (d r : ℕ) (u : List ℕ), (1 ≤ d ∧ d ≤ 9 ∧ d ≠ 7) ∧ (∀ d ∈ u, d ≤ 9 ∧ d ≠ 7) ∧ ((u).filter (fun d => d != 0)).length = k ∧
      Nat.ofDigits 10 l = 10^r * (d+10*Nat.ofDigits 10 u) := by
  induction l with
  | nil => simp at hn
  | cons d l ih =>
    have ht : (∀ d ∈ l, d ≤ 9 ∧ d ≠ 7) := fun x hx => h _ (List.mem_cons_of_mem _ hx)
    by_cases hz : d = 0
    · subst d
      have hh : ((l).filter (fun d => d != 0)).length = k+1 := by simpa using hn
      obtain ⟨e,r,u,he,hu,hc,hm⟩ := ih ht hh
      refine ⟨e,r+1,u,he,hu,hc,?_⟩
      rw [Nat.ofDigits_cons,hm,pow_succ];ring
    · refine ⟨d,0,l,⟨by omega,h d (by simp)⟩,ht,?_,?_⟩
      · simpa [hz] using hn
      · simp [Nat.ofDigits_cons]

private theorem empty_value (l : List ℕ) (h : ((l).filter (fun d => d != 0)).length = 0) : Nat.ofDigits 10 l = 0 := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    by_cases hd : d = 0
    · subst d
      have he := ih (by simpa using h)
      simp [Nat.ofDigits_cons,he]
    · simp [hd] at h

private theorem repr_four (n : ℕ) (h : (((Nat.digits 10 n)).filter (fun d => d != 0)).length = 4)
    (miss : 7 ∉ Nat.digits 10 n) :
    ∃ a b c d x y z s, (1 ≤ a ∧ a ≤ 9 ∧ a ≠ 7) ∧ (1 ≤ b ∧ b ≤ 9 ∧ b ≠ 7) ∧ (1 ≤ c ∧ c ≤ 9 ∧ c ≠ 7) ∧ (1 ≤ d ∧ d ≤ 9 ∧ d ≠ 7) ∧
      1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ n = (d + 10^x * (c + 10^y * (b + 10^z * a))) * 10^s := by
  have hh : (∀ d ∈ Nat.digits 10 n, d ≤ 9 ∧ d ≠ 7) := by
    intro d hd
    exact ⟨Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 10) hd),
      fun e => miss (e ▸ hd)⟩
  obtain ⟨d,s,t,hd,ht,h3,h4v⟩ := peel hh (k := 3) h
  obtain ⟨c,x,u,hc,hu,h2,h3v⟩ := peel ht (k := 2) h3
  obtain ⟨b,y,v,hb,hv,h1,h2v⟩ := peel hu (k := 1) h2
  obtain ⟨a,z,w,ha,_,h0,h1v⟩ := peel hv (k := 0) h1
  refine ⟨a,b,c,d,x+1,y+1,z+1,s,ha,hb,hc,hd,by omega,by omega,by omega,?_⟩
  rw [Nat.ofDigits_digits, h3v,h2v,h1v,empty_value w h0] at h4v
  rw [h4v,pow_succ,pow_succ,pow_succ]
  ring

private lemma index_le {n k : ℕ} (h : 7 ∈ Nat.digits 10 (n^k)) : 1 ≤ a n ∧ a n ≤ k := by
  classical
  have hw : ∃ j : ℕ, 7 ∈ Nat.digits 10 (n^j) := ⟨k, h⟩
  have hb : Nat.find hw ≤ k := Nat.find_min' hw h
  have hn : Nat.find hw ≠ 0 := by
    intro he
    have := Nat.find_spec hw
    rw [he, pow_zero] at this
    exact (by decide : 7 ∉ Nat.digits 10 1) this
  unfold a
  rw [dif_pos hw]
  omega

private theorem index_eight (s : ℕ) : a (9980001 * 10^s) = 8 := by
  classical
  have h := (shift 9980001 s 8).mpr exceptionalFour.1
  have hw : ∃ j : ℕ, 7 ∈ Nat.digits 10 ((9980001*10^s)^j) := ⟨8,h⟩
  have up : Nat.find hw ≤ 8 := Nat.find_min' hw h
  have lo : 8 ≤ Nat.find hw := by
    by_contra! hlt
    exact exceptionalFour.2 _ hlt ((shift _ _ _).mp (Nat.find_spec hw))
  unfold a
  rw [dif_pos hw]
  omega

private theorem conclude {n : ℕ}
    (g : n = 9980001 ∨ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 7 ∧ 7 ∈ Nat.digits 10 (n^k)) (s : ℕ) :
    let m := n * 10^s
    a m ≤ 8 ∧ (a m = 8 ↔ ∃ j : ℕ, m = 9980001 * 10^j) ∧
    ((¬ ∃ j : ℕ, m = 9980001 * 10^j) → 1 ≤ a m ∧ a m ≤ 7) := by
  dsimp only
  have eq8 : (∃ j : ℕ, n*10^s = 9980001*10^j) → a (n*10^s) = 8 := by
    rintro ⟨j,h⟩
    rw [h, index_eight]
  rcases g with rfl | ⟨k, _, hk, h⟩
  · have hs : ∃ j : ℕ, 9980001*10^s = 9980001*10^j := ⟨s,rfl⟩
    rw [index_eight]
    exact ⟨by decide, iff_of_true rfl hs, fun hn => False.elim (hn hs)⟩
  · have := index_le ((shift n s k).mpr h)
    exact ⟨by omega, ⟨fun h8 => by omega, eq8⟩, fun _ => by omega⟩

def H1 : Prop :=
  ∀ p b c d x y z : ℕ, (1 ≤ p ∧ p ≤ 9 ∧ p ≠ 7) → (1 ≤ b ∧ b ≤ 9 ∧ b ≠ 7) →
    (1 ≤ c ∧ c ≤ 9 ∧ c ≠ 7) → (1 ≤ d ∧ d ≤ 9 ∧ d ≠ 7) → p = 1 →
    1 ≤ x → 1 ≤ y → 1 ≤ z →
    let n := d + 10^x * (c + 10^y * (b + 10^z * p))
    n = 9980001 ∨ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 7 ∧ 7 ∈ Nat.digits 10 (n^k)

def H2 : Prop :=
  ∀ p b c d x y z : ℕ, (1 ≤ p ∧ p ≤ 9 ∧ p ≠ 7) → (1 ≤ b ∧ b ≤ 9 ∧ b ≠ 7) →
    (1 ≤ c ∧ c ≤ 9 ∧ c ≠ 7) → (1 ≤ d ∧ d ≤ 9 ∧ d ≠ 7) → 2 ≤ p → p ≤ 3 →
    1 ≤ x → 1 ≤ y → 1 ≤ z →
    let n := d + 10^x * (c + 10^y * (b + 10^z * p))
    n = 9980001 ∨ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 7 ∧ 7 ∈ Nat.digits 10 (n^k)

def H3 : Prop :=
  ∀ p b c d x y z : ℕ, (1 ≤ p ∧ p ≤ 9 ∧ p ≠ 7) → (1 ≤ b ∧ b ≤ 9 ∧ b ≠ 7) →
    (1 ≤ c ∧ c ≤ 9 ∧ c ≠ 7) → (1 ≤ d ∧ d ≤ 9 ∧ d ≠ 7) → 4 ≤ p →
    1 ≤ x → 1 ≤ y → 1 ≤ z →
    let n := d + 10^x * (c + 10^y * (b + 10^z * p))
    n = 9980001 ∨ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 7 ∧ 7 ∈ Nat.digits 10 (n^k)

def H4 : Prop :=
  ∀ m : ℕ, 10 ≤ m → m % 10 ≠ 0 →
    (¬ ∃ a b d : ℕ, a ∈ Finset.Icc 1 9 ∧ b ∈ Finset.Icc 1 9 ∧
      0 < d ∧ m = a * 10 ^ d + b) →
    (¬ ∃ a b c p g : ℕ, a ∈ Finset.Icc 1 9 ∧ b ∈ Finset.Icc 1 9 ∧ c ∈ Finset.Icc 1 9 ∧
      0 < p ∧ 0 < g ∧ m = a * 10 ^ (p + g) + b * 10 ^ p + c) →
    (∀ x j : ℕ, 3 ≤ x → x < m → x % 10 ≠ 0 → m % 10 ^ j = x → 10 ^ j ≤ x ^ 14) →
    (∀ x j r : ℕ, 3 ≤ x → x < m → x % 10 ≠ 0 → r < 10 ^ j →
      m = x * 10 ^ j + r → 10 ^ j ≤ 14 * r * (x + 1) ^ 13) →
    (¬ ∃ a b c d p q r : ℕ,
      a ∈ Finset.Icc 1 9 ∧ b ∈ Finset.Icc 1 9 ∧ c ∈ Finset.Icc 1 9 ∧ d ∈ Finset.Icc 1 9 ∧
      0 < p ∧ p < q ∧ q < r ∧ m = a * 10 ^ r + b * 10 ^ q + c * 10 ^ p + d ∧
      ∀ i j l i' j' l' : ℕ, i + j + l ≤ 7 → i' + j' + l' ≤ 7 →
        (i ≠ i' ∨ j ≠ j' ∨ l ≠ l') →
        i*r + j*q + l*p + 11 ≤ i'*r + j'*q + l'*p ∨
        i'*r + j'*q + l'*p + 11 ≤ i*r + j*q + l*p) →
    ((Nat.digits 10 m).filter (fun d => d != 0)).length ≠ 4 →
    ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m ^ k)

theorem classification (h1 : H1) (h2 : H2) (h3 : H3) (n : ℕ)
    (hn : ((Nat.digits 10 n).filter (fun d => d != 0)).length = 4) :
    (1 ≤ a n ∧ a n ≤ 8) ∧ (a n = 8 ↔ ∃ s : ℕ, n = 9980001 * 10^s) ∧
    ((¬ ∃ s : ℕ, n = 9980001 * 10^s) → 1 ≤ a n ∧ a n ≤ 7) := by
  suffices hh : a n ≤ 8 ∧ (a n = 8 ↔ ∃ s : ℕ, n = 9980001 * 10^s) ∧
      ((¬ ∃ s : ℕ, n = 9980001 * 10^s) → 1 ≤ a n ∧ a n ≤ 7) by
    refine ⟨⟨?_, hh.1⟩, hh.2⟩
    by_cases hz : ∃ s : ℕ, n = 9980001 * 10^s
    · rw [hh.2.1.mpr hz]
      decide
    · exact (hh.2.2 hz).1
  by_cases hit : 7 ∈ Nat.digits 10 n
  · exact (by
      simpa using conclude (n := n) (Or.inr ⟨1,by decide,by decide,by simpa using hit⟩) 0)
  obtain ⟨p,b,c,d,x,y,z,s,hp,hb,hc,hd,hx,hy,hz,rfl⟩ := repr_four n hn hit
  apply conclude
  by_cases h : p = 1
  · exact h1 p b c d x y z hp hb hc hd h hx hy hz
  by_cases hu : p ≤ 3
  · exact h2 p b c d x y z hp hb hc hd (by omega) hu hx hy hz
  · exact h3 p b c d x y z hp hb hc hd (by omega) hx hy hz

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a391205_R2_H2_R1.H2 := by
  intro h1 h2 h3 rest m hm last two three trailing leading separated
  by_cases hn : ((Nat.digits 10 m).filter (fun d => d != 0)).length = 4
  · have ⟨hl, hu⟩ := (classification h1 h2 h3 m hn).1
    classical
    by_cases hw : ∃ k : ℕ, 7 ∈ Nat.digits 10 (m^k)
    · unfold a at hu
      rw [dif_pos hw] at hu
      exact ⟨Nat.find hw, by omega, Nat.find_spec hw⟩
    · unfold a at hl
      rw [dif_neg hw] at hl
      omega
  · exact rest m hm last two three trailing leading separated hn

end OMA.R_oeis_a391205_R2_H2_R1_H2_R2
