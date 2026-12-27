import OMAReductions.R_Erdos7_erdos_7_R3

namespace OMA.R_Erdos7_erdos_7_R3_H1_R1

/-- Finite polychromatic coloring problem. Each core n has two marks a n and b n
on the cyclic board of length N, repeated every n positions. Erase all positions
hit by any first mark. At every surviving position the cores hitting it with
their second mark must display every color from 2 through p-1.
For p = 3 the coloring disappears and two marks per core suffice. -/
def H1 : Prop :=
  ∃ (p N : ℕ) (S : Finset ℕ) (a b color : ℕ → ℤ),
    p.Prime ∧ 3 ≤ p ∧ 0 < N ∧
    (∀ n ∈ S, 1 < n ∧ Odd n ∧ Squarefree n ∧ ¬ p ∣ n ∧ n ∣ N) ∧
    ∀ x : ℤ, 0 ≤ x → x < N →
      (∀ n ∈ S, ¬ (n : ℤ) ∣ x - a n) →
      ∀ i : ℤ, 2 ≤ i → i < p →
        ∃ n ∈ S, color n = i ∧ (n : ℤ) ∣ x - b n

/-- CRT for a single colored mark, with preservation of admissible moduli. -/
def H2 : Prop :=
  ∀ p n : ℕ, p.Prime → 3 ≤ p → 1 < n → Odd n → Squarefree n → ¬ p ∣ n →
    Odd (p*n) ∧ Squarefree (p*n) ∧
    ∀ i b : ℤ, ∃ r : ℤ, ∀ z : ℤ, (p : ℤ) ∣ z - i → (n : ℤ) ∣ z - b →
      ((p*n : ℕ) : ℤ) ∣ z - r

theorem main : H1 → H2 → OMA.R_Erdos7_erdos_7_R3.H1 := by
  rintro ⟨p, N, S, a, b, color, hp, hp3, hN, hs, board⟩ crt
  have liftMark (n : ℕ) (hn : n ∈ S) := by
    obtain ⟨h, o, s, d, _⟩ := hs n hn
    exact crt p n hp hp3 h o s d
  have reps (n : ℕ) : ∃ r : ℤ, ∀ z : ℤ, n ∈ S → (p : ℤ) ∣ z - color n →
      (n : ℤ) ∣ z - b n → ((p*n : ℕ) : ℤ) ∣ z - r := by
    by_cases h : n ∈ S
    · obtain ⟨r, hr⟩ := (liftMark n h).2.2 (color n) (b n)
      exact ⟨r, fun z _ => hr z⟩
    · exact ⟨0, fun _ hh => (h hh).elim⟩
  choose r hr using reps
  let F : Finset (ℕ × ℤ) := {(p,0), (p,1)} ∪
    (S.image (fun n => (n, a n)) ∪ S.image (fun n => (p*n, r n)))
  have mem (c : ℕ × ℤ) : c ∈ F ↔ c = (p,0) ∨ c = (p,1) ∨
      (∃ n ∈ S, (n, a n) = c) ∨ ∃ n ∈ S, (p*n, r n) = c := by
    simp [F, or_assoc]
  have ne (n : ℕ) (hn : n ∈ S) : n ≠ p := by
    exact fun e => (hs n hn).2.2.2.1 (e ▸ dvd_refl p)
  have big (n : ℕ) (hn : n ∈ S) : p < p*n := by
    simpa using Nat.mul_lt_mul_of_pos_left (hs n hn).1 hp.pos
  have special (c : ℕ × ℤ) (hc : c ∈ F) (e : c.1 = p) :
      c = (p,0) ∨ c = (p,1) := by
    rcases (mem c).mp hc with h|h|⟨n,hn,rfl⟩|⟨n,hn,rfl⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact (ne n hn e).elim
    · exact (big n hn).ne' e |>.elim
  refine ⟨p, F, hp, hp3, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    have pp : (0 : ℤ) < p := by omega
    have np : (0 : ℤ) < N := by omega
    have dz (m : ℤ) : m ∣ z - z % m := by
      exact ⟨z / m, by linear_combination -Int.emod_add_mul_ediv z m⟩
    have lo := Int.emod_nonneg z pp.ne'
    by_cases e0 : z % p = 0
    · exact ⟨(p,0), (mem _).mpr (.inl rfl), e0 ▸ dz p⟩
    by_cases e1 : z % p = 1
    · exact ⟨(p,1), (mem _).mpr (.inr (.inl rfl)), e1 ▸ dz p⟩
    have transfer (n : ℕ) (hn : n ∈ S) (v : ℤ) (h : (n : ℤ) ∣ z % N - v) :
        (n : ℤ) ∣ z - v := by
      have d : (n : ℤ) ∣ N := by exact_mod_cast (hs n hn).2.2.2.2
      simpa using dvd_add (d.trans (dz N)) h
    by_cases ha : ∃ n ∈ S, (n : ℤ) ∣ z % N - a n
    · obtain ⟨n, hn, h⟩ := ha
      exact ⟨(n,a n), (mem _).mpr (.inr (.inr (.inl ⟨n,hn,rfl⟩))), transfer n hn _ h⟩
    obtain ⟨n, hn, e, h⟩ := board (z % N) (Int.emod_nonneg _ np.ne')
      (Int.emod_lt_of_pos _ np) (fun n hn h => ha ⟨n,hn,h⟩) (z % p)
      (by omega) (Int.emod_lt_of_pos _ pp)
    exact ⟨(p*n,r n), (mem _).mpr (.inr (.inr (.inr ⟨n,hn,rfl⟩))),
      hr n z hn (by rw [e]; exact dz p) (transfer n hn _ h)⟩
  · have ok : 1 < p ∧ Odd p ∧ Squarefree p :=
      ⟨hp.one_lt, hp.odd_of_ne_two (by omega), hp.squarefree⟩
    intro c hc
    rcases (mem c).mp hc with rfl|rfl|⟨n,hn,rfl⟩|⟨n,hn,rfl⟩
    · exact ok
    · exact ok
    · exact ⟨(hs n hn).1, (hs n hn).2.1, (hs n hn).2.2.1⟩
    · exact ⟨hp.one_lt.trans (big n hn), (liftMark n hn).1, (liftMark n hn).2.1⟩
  · have eq : (F.filter fun c => c.1 = p) = {(p,0), (p,1)} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h => special c h.1 h.2, ?_⟩
      rintro (rfl|rfl) <;> simp [F]
    rw [eq]
    simp
  · intro c hc d hd ec ed hne
    have nd : ¬ (p : ℤ) ∣ 1 := by
      intro h
      have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) h
      omega
    rcases special c hc ec with rfl|rfl <;> rcases special d hd ed with rfl|rfl <;>
      first | exact (hne rfl).elim | simpa only [zero_sub, sub_zero, dvd_neg] using nd
  · have uniqueCore (c : ℕ × ℤ) (hc : c ∈ F) (e : c.1 ≠ p) :
        (∃ n ∈ S, (n, a n) = c) ∨ ∃ n ∈ S, (p*n, r n) = c := by
      rcases (mem c).mp hc with rfl|rfl|h
      · exact (e rfl).elim
      · exact (e rfl).elim
      · exact h
    intro c hc d hd eq e
    rcases uniqueCore c hc e with ⟨n,hn,rfl⟩|⟨n,hn,rfl⟩ <;>
      rcases uniqueCore d hd (eq ▸ e) with ⟨m,hm,rfl⟩|⟨m,hm,rfl⟩ <;> dsimp at eq
    · rw [eq]
    · exact ((hs n hn).2.2.2.1 ⟨m,eq⟩).elim
    · exact ((hs m hm).2.2.2.1 ⟨n,eq.symm⟩).elim
    · rw [Nat.eq_of_mul_eq_mul_left hp.pos eq]

end OMA.R_Erdos7_erdos_7_R3_H1_R1
