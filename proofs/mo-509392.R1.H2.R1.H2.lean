import OMAReductions.R_mo_509392_R1_H2_R1

-- Credit: @bigdegenenergy
open OMA.S_mo_509392 OMA.R_mo_509392_R1_H2_R1

namespace OMA.P_mo_509392_R1_H2_R1_H2

private def orient (n r c : ℕ) : ℕ :=
  if r % 2 = 0 then c else n - 1 - c

private theorem orient_lt {n r c : ℕ} (hc : c < n) : orient n r c < n := by
  unfold orient
  split <;> omega

private theorem orient_invol {n r c : ℕ} (hc : c < n) :
    orient n r (orient n r c) = c := by
  by_cases h : r % 2 = 0
  · simp [orient, h]
  · simp only [orient, if_neg h]
    omega

private def cellAt (n k : ℕ) : Cell :=
  (k / n, orient n (k / n) (k % n))

private def snake (h n : ℕ) : List Cell :=
  List.ofFn (fun i : Fin (h*n) => cellAt n i)

private theorem snake_len (h n : ℕ) : (snake h n).length = h*n := by
  simp [snake]

private theorem get_snake {h n k : ℕ} (hk : k < (snake h n).length) :
    (snake h n)[k] = cellAt n k := by
  simp [snake]

private theorem cellAt_row {n r c : ℕ} (hn : 0 < n) (hc : c < n) :
    cellAt n (n*r+c) = (r, orient n r c) := by
  simp [cellAt, Nat.mul_add_div hn, Nat.mod_eq_of_lt hc, Nat.div_eq_of_lt hc]

private theorem cellAt_adj {n k : ℕ} (hn : 0 < n) :
    adjacent (cellAt n k) (cellAt n (k+1)) := by
  let r := k / n
  let c := k % n
  have hc : c < n := Nat.mod_lt _ hn
  have hk : n*r+c = k := Nat.div_add_mod _ _
  by_cases h : c+1 < n
  · rw [← hk, cellAt_row hn hc, Nat.add_assoc, cellAt_row hn h]
    simp only [adjacent, true_and, orient]
    split <;> omega
  · have hstep : n*r+c+1 = n*(r+1)+0 := by
      rw [Nat.mul_succ]
      omega
    rw [← hk, cellAt_row hn hc, hstep, cellAt_row hn hn]
    right
    simp only [true_or, and_true, orient]
    by_cases he : r % 2 = 0
    · have ho : (r+1) % 2 ≠ 0 := by omega
      simp only [if_pos he, if_neg ho]
      omega
    · have ho : (r+1) % 2 = 0 := by omega
      simp only [if_neg he, if_pos ho]
      omega

private theorem snake_on {h n : ℕ} {p : Cell} (hp : p ∈ snake h n) : p.1 < h ∧ p.2 < n := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  have hi : (i : ℕ) < h*n := i.isLt
  have hn : 0 < n := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hi
  exact ⟨(Nat.div_lt_iff_lt_mul hn).mpr (by simpa only [Nat.mul_comm] using hi), orient_lt (Nat.mod_lt _ hn)⟩

private theorem snake_nodup (h n : ℕ) : (snake h n).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro i j hij
  apply Fin.ext
  have ha : (i : ℕ) / n = (j : ℕ) / n := congrArg Prod.fst hij
  have hb : orient n ((i : ℕ) / n) ((i : ℕ) % n) =
      orient n ((j : ℕ) / n) ((j : ℕ) % n) := congrArg Prod.snd hij
  have hn : 0 < n := by
    have hi : (i : ℕ) < h*n := i.isLt
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hi
  rw [ha] at hb
  have hc := congrArg (orient n ((j : ℕ) / n)) hb
  rw [orient_invol (Nat.mod_lt _ hn), orient_invol (Nat.mod_lt _ hn)] at hc
  rw [← Nat.div_add_mod (i : ℕ) n, ← Nat.div_add_mod (j : ℕ) n, ha, hc]

private theorem pair_infix {h n k : ℕ} (hk : k+1 < (snake h n).length) :
    [cellAt n k, cellAt n (k+1)] <:+: snake h n := by
  apply List.infix_iff_getElem?.mpr
  refine ⟨k, by simp; omega, ?_⟩
  intro i hi
  have hcases : i = 0 ∨ i = 1 := by simp at hi; omega
  rcases hcases with rfl | rfl
  · rw [Nat.zero_add, List.getElem?_eq_getElem (by omega), get_snake]
    rfl
  · have hj : 1+k < (snake h n).length := by omega
    rw [List.getElem?_eq_getElem hj, get_snake, Nat.add_comm 1 k]
    rfl

private theorem row_edge {h n r a b : ℕ} (hr : r < h) (ha : a < n) (hb : b < n)
    (hab : a+1 = b) : usesEdge (r,a) (r,b) (snake h n) := by
  have hn : 0 < n := by omega
  have hbound : ∀ c, c < n → n*r+c < (snake h n).length := by
    intro c hc
    rw [snake_len, Nat.mul_comm h n]
    have hmul := Nat.mul_le_mul_left n (show r+1 ≤ h by omega)
    rw [Nat.mul_succ] at hmul
    omega
  by_cases he : r % 2 = 0
  · left
    have hk : n*r+a+1 < (snake h n).length := by
      rw [Nat.add_assoc, hab]
      exact hbound _ hb
    have hh := pair_infix hk
    rw [cellAt_row hn ha, Nat.add_assoc, hab, cellAt_row hn hb] at hh
    simpa [orient, he] using hh
  · right
    have hs : n*r+(n-1-b)+1 = n*r+(n-1-a) := by omega
    have hh := pair_infix (k := n*r+(n-1-b)) (by rw [hs]; exact hbound _ (by omega))
    rw [cellAt_row hn (show n-1-b < n by omega), hs,
      cellAt_row hn (show n-1-a < n by omega)] at hh
    have h₁ : orient n r (n-1-b) = b := by simp [orient, he]; omega
    have h₂ : orient n r (n-1-a) = a := by simp [orient, he]; omega
    simpa [h₁, h₂] using hh

private def shift (r c : ℕ) (p : Cell) : Cell := (r + p.1, c + p.2)

private theorem shift_inj (r c : ℕ) : Function.Injective (shift r c) := by
  intro p q he
  apply Prod.ext
  · have hp := congrArg Prod.fst he
    change r + p.1 = r + q.1 at hp
    omega
  · have hp := congrArg Prod.snd he
    change c + p.2 = c + q.2 at hp
    omega

private theorem shift_adj (r c : ℕ) {p q : Cell} (ha : adjacent p q) :
    adjacent (shift r c p) (shift r c q) := by
  simp only [adjacent, shift] at *
  rcases ha with ⟨he, hp | hp⟩ | ⟨he, hp | hp⟩ <;> omega

private theorem map_uses {p q : Cell} {l : List Cell} (f : Cell → Cell)
    (he : usesEdge p q l) : usesEdge (f p) (f q) (l.map f) := by
  rcases he with e | e
  · exact Or.inl (e.map f)
  · exact Or.inr (e.map f)

private def RowRectangle (n : ℕ) (m : Cell → Cell) : Prop :=
  ∃ r c h w : ℕ, r + h ≤ n ∧ c + w ≤ n ∧ n^2 ≤ 16 * (h * w) ∧
    ∀ p : Cell, r ≤ p.1 → p.1 < r + h → c ≤ p.2 → p.2 < c + w →
      (m p).1 = p.1 ∧ c ≤ (m p).2 ∧ (m p).2 < c + w

private theorem row_rectangle {n : ℕ} {m : Cell → Cell} (hm : packing n m)
    (hx : RowRectangle n m) :
    ∃ l : List Cell, respectingPath n m l ∧ n^2 ≤ 16 * l.length := by
  obtain ⟨r, c, h, w, hr, hc, hlen, hor⟩ := hx
  have board {p : Cell} (hp : p ∈ snake h w) : onBoard n (shift r c p) := by
    obtain ⟨hp₁, hp₂⟩ := snake_on hp
    exact ⟨by change r + p.1 < n; omega, by change c + p.2 < n; omega⟩
  have chain : (snake h w).IsChain adjacent := by
    rw [List.isChain_iff_getElem]
    intro k hk
    rw [get_snake, get_snake]
    apply cellAt_adj
    by_contra! hz
    simp [snake_len, Nat.eq_zero_of_le_zero hz] at hk
  refine ⟨(snake h w).map (shift r c), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact board hq
  · exact (snake_nodup h w).map (shift_inj r c)
  · exact List.isChain_map_of_isChain (shift r c) (fun _ _ => shift_adj r c) chain
  · intro p hp hne
    obtain ⟨⟨i,j⟩, hq, rfl⟩ := List.mem_map.mp hp
    have ha := (hm _ (board hq)).2.2.resolve_left hne
    obtain ⟨hi, hj⟩ := snake_on hq
    change i < h at hi
    change j < w at hj
    obtain ⟨hs, hlo, hhi⟩ := hor (shift r c (i,j))
      (by simp [shift]) (by simp [shift, hi]) (by simp [shift]) (by simp [shift, hj])
    generalize hq' : m (shift r c (i,j)) = q at ha hs hlo hhi ⊢
    obtain ⟨s,b⟩ := q
    change s = r + i at hs
    change c ≤ b at hlo
    change b < c + w at hhi
    subst s
    obtain ⟨hb₁, hb₂⟩ : b - c < w ∧ c + (b - c) = b := ⟨by omega, by omega⟩
    have ha' : j + 1 = b - c ∨ b - c + 1 = j := by
      simp [adjacent, shift] at ha
      omega
    have edge : usesEdge (i,j) (i,b-c) (snake h w) := by
      rcases ha' with e | e
      · exact row_edge hi hj hb₁ e
      · exact (row_edge hi hb₁ hj e).symm
    simpa [shift, hb₂] using map_uses (shift r c) edge
  · simpa [snake_len] using hlen

private theorem swapped_board {n : ℕ} {p : Cell} (hp : onBoard n p) :
    onBoard n p.swap := ⟨hp.2, hp.1⟩

private theorem swapped_adj {p q : Cell} (ha : adjacent p q) :
    adjacent p.swap q.swap := ha.symm

theorem large_rectangle : H2 := by
  intro n m hm hx
  obtain ⟨b, hx⟩ := hx
  cases b
  · exact row_rectangle hm (by simpa [RowRectangle] using hx)
  · let t : Cell → Cell := fun p => (m p.swap).swap
    have ht : packing n t := by
      intro p hp
      obtain ⟨hb, hi, ha⟩ := hm p.swap (swapped_board hp)
      refine ⟨swapped_board hb, ?_, ?_⟩
      · simpa [t] using congrArg Prod.swap hi
      · rcases ha with he | he
        · exact Or.inl (by simpa [t] using congrArg Prod.swap he)
        · exact Or.inr (swapped_adj he)
    obtain ⟨l, ⟨hb, hd, ha, hu⟩, hlen⟩ := row_rectangle ht (by simpa [RowRectangle, t] using hx)
    refine ⟨l.map Prod.swap, ⟨?_, ?_, ?_, ?_⟩, by simpa using hlen⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact swapped_board (hb q hq)
    · exact hd.map (fun _ _ h => by simpa using congrArg Prod.swap h)
    · exact List.isChain_map_of_isChain Prod.swap (fun _ _ => swapped_adj) ha
    · intro p hp hne
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      have hqn : t q ≠ q := by
        intro he
        exact hne (by simpa [t] using congrArg Prod.swap he)
      simpa [t] using map_uses Prod.swap (hu q hq hqn)

end OMA.P_mo_509392_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_509392_R1_H2_R1.H2 :=
  OMA.P_mo_509392_R1_H2_R1_H2.large_rectangle
