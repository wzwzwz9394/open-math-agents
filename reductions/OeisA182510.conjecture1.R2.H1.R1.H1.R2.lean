import OMAReductions.R_OeisA182510_conjecture1_R2_H1_R1

/-!
# Dyadic XOR boundaries via two low digit choices and a reflection

The 64-entry displacement table is due to @para1lel (PR #356625).
We keep the actual first residue and truncate the shifted XOR mask
to two bits in L. The full three-bit walk is T. The local weight
definitions follow @parton69 in the parent at
5fc1564fb9c6c66bc8e52e615435dfc149d585aa.

H1 asks for normalized transfer, including the physical first residue.
H2 isolates low digit flips and the midpoint law. The reason to expect
the latter is that shifting the second seed by four toggles the top bit
at indices not divisible by three, exactly those seen at the endpoint.
For H3 evaluate only a single three-bit trajectory, chosen using L.
The two possible lifts have opposite errors around L. A difference
of squares tests both. No claim of proving these children is made.

Credit: @TheBeems
-/

namespace OMA.R_OeisA182510_conjecture1_R2_H1_R1_H1_R2
open OeisA182510

private lemma prune (L T : ℤ → ℤ)
    (flip : (L 1 - L 0) % 4 = 2)
    (lift₂ : ∀ i : ℤ, 0 ≤ i → i < 2 → (L (i+2)-L i) % 8 = 4)
    (mirror : ∀ i : ℤ, 0 ≤ i → i < 4 →
      T i % 8 = L i % 8 ∧ T i + T (i+4) = 2*L i)
    (gap : let b : ℤ := if L 0 % 4 = 0 then 0 else 1
           let t := if L b % 8 = 0 then b else b+2
           L t ^ 2 ≠ (T t - L t) ^ 2)
    (s : ℤ) (hs : 0 ≤ s) (ht : s < 8) : T s ≠ 0 := by
  intro hz
  let i := s % 4
  have hi : 0 ≤ i := by unfold i; omega
  have hi' : i < 4 := by unfold i; omega
  obtain ⟨res,mid⟩ := mirror i hi hi'
  have zero : T i = 0 ∨ T (i+4) = 0 := by
    rcases (show s = i ∨ s = i+4 by unfold i; omega) with h|h
    · left; rwa [← h]
    · right; rwa [← h]
  have div : L i % 8 = 0 := by omega
  let b : ℤ := if L 0 % 4 = 0 then 0 else 1
  have hb : b = 0 ∨ b = 1 := by unfold b; split <;> simp
  have first : i = b ∨ i = b+2 := by
    have e := lift₂ 0 (by decide) (by decide)
    have o := lift₂ 1 (by decide) (by decide)
    have cases4 : i = 0 ∨ i = 1 ∨ i = 0+2 ∨ i = 1+2 := by omega
    unfold b
    rcases cases4 with h|h|h|h <;> rw [h] at div ⊢ <;> split <;> omega
  have second : (if L b % 8 = 0 then b else b+2) = i := by
    have h := lift₂ b (by omega) (by omega)
    rcases first with h'|h' <;> rw [h'] at div ⊢ <;> split <;> omega
  change L (if L b % 8 = 0 then b else b+2) ^ 2 ≠
    (T (if L b % 8 = 0 then b else b+2) - L (if L b % 8 = 0 then b else b+2)) ^ 2 at gap
  rw [second] at gap
  apply gap
  rcases zero with h|h
  · rw [h]; ring
  · have h' : T i = 2*L i := by omega
    rw [h']; ring

/-- Transfer to one of eight second seeds, with first seed fixed. -/
def H1 : Prop := ∀ k : ℕ, 16 ≤ k →
  let contribution (x y : ℤ) (l : ℕ) : ℤ :=
    if y.testBit l then (if x.testBit l then -1 else 1) else 0
  let period (l : ℕ) : ℕ := 3*2^(l+1)
  let response (i : ℕ) : ℤ :=
    match i%6 with
    | 1 | 2 => 1
    | 4 | 5 => -1
    | _ => 0
  let phase (offset i : ℕ) : ℤ := response ((offset+6-i%6)%6)
  let weighted (offset l i : ℕ) : ℤ := phase offset i * contribution (a i) (i+1:ℕ) l
  let bitSum (offset n l : ℕ) : ℤ := ∑ i ∈ Finset.range n, weighted offset l i
  let W (offset k : ℕ) : ℤ :=
    (∑ l ∈ Finset.range k, bitSum offset (period l) l) + 2*bitSum offset (3*2^k) k +
      4*bitSum offset (3*2^k) (k+1)
  let P : ℕ := 3*2^k
  let M : ℤ := 2^k
  let A := a P / M
  let r := A % 8
  let u (j : ℕ) := a (j+1)/M
  let F (x y : ℤ) := Int.xor x y - x
  let row (d s : ℤ) :=
    let step (j : ℕ) (p : ℤ × ℤ) :=
      let v := ((j+2 : ℕ) : ℤ)/M
      (p.2, p.2-p.1 + (F ((u j + p.2) % d) ((v+3) % d) - F (u j % 8) v))
    2*A + ((Nat.rec (motive := fun _ => ℤ × ℤ) (r,s) step P).1 - r)
  ∃ s : ℤ, 0 ≤ s ∧ s < 8 ∧ W 0 (k+1) = row 8 s

/-- Two low-bit flips and a reflection about the truncated walk. -/
def H2 : Prop := ∀ k : ℕ, 16 ≤ k →
  let P : ℕ := 3*2^k
  let M : ℤ := 2^k
  let A := a P / M
  let r := A % 8
  let u (j : ℕ) := a (j+1)/M
  let F (x y : ℤ) := Int.xor x y - x
  let row (d s : ℤ) :=
    let step (j : ℕ) (p : ℤ × ℤ) :=
      let v := ((j+2 : ℕ) : ℤ)/M
      (p.2, p.2-p.1 + (F ((u j + p.2) % d) ((v+3) % d) - F (u j % 8) v))
    2*A + ((Nat.rec (motive := fun _ => ℤ × ℤ) (r,s) step P).1 - r)
  let L := row 4
  let T := row 8
  (L 1 - L 0) % 4 = 2 ∧
  (∀ i : ℤ, 0 ≤ i → i < 2 → (L (i+2)-L i) % 8 = 4) ∧
  (∀ i : ℤ, 0 ≤ i → i < 4 →
    T i % 8 = L i % 8 ∧ T i + T (i+4) = 2*L i)

/-- The selected low endpoint and its high-bit error have unequal magnitudes. -/
def H3 : Prop := ∀ k : ℕ, 16 ≤ k →
  let P : ℕ := 3*2^k
  let M : ℤ := 2^k
  let A := a P / M
  let r := A % 8
  let u (j : ℕ) := a (j+1)/M
  let F (x y : ℤ) := Int.xor x y - x
  let row (d s : ℤ) :=
    let step (j : ℕ) (p : ℤ × ℤ) :=
      let v := ((j+2 : ℕ) : ℤ)/M
      (p.2, p.2-p.1 + (F ((u j + p.2) % d) ((v+3) % d) - F (u j % 8) v))
    2*A + ((Nat.rec (motive := fun _ => ℤ × ℤ) (r,s) step P).1 - r)
  let L := row 4
  let T := row 8
  let b : ℤ := if L 0 % 4 = 0 then 0 else 1
  let t := if L b % 8 = 0 then b else b+2
  L t ^ 2 ≠ (T t - L t) ^ 2

theorem main : H1 → H2 → H3 → OMA.R_OeisA182510_conjecture1_R2_H1_R1.H1 := by
  intro transfer laws sep m hm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hk : 16 ≤ k := by omega
  let contribution (x y : ℤ) (l : ℕ) : ℤ :=
    if y.testBit l then (if x.testBit l then -1 else 1) else 0
  let period (l : ℕ) : ℕ := 3*2^(l+1)
  let response (i : ℕ) : ℤ :=
    match i%6 with
    | 1 | 2 => 1
    | 4 | 5 => -1
    | _ => 0
  let phase (offset i : ℕ) : ℤ := response ((offset+6-i%6)%6)
  let weighted (offset l i : ℕ) : ℤ := phase offset i * contribution (a i) (i+1:ℕ) l
  let bitSum (offset n l : ℕ) : ℤ := ∑ i ∈ Finset.range n, weighted offset l i
  let W (offset k : ℕ) : ℤ :=
    (∑ l ∈ Finset.range k, bitSum offset (period l) l) + 2*bitSum offset (3*2^k) k +
      4*bitSum offset (3*2^k) (k+1)
  let P : ℕ := 3*2^k
  let M : ℤ := 2^k
  let A := a P / M
  let r := A % 8
  let u (j : ℕ) := a (j+1)/M
  let F (x y : ℤ) := Int.xor x y - x
  let row (d s : ℤ) :=
    let step (j : ℕ) (p : ℤ × ℤ) :=
      let v := ((j+2 : ℕ) : ℤ)/M
      (p.2, p.2-p.1 + (F ((u j + p.2) % d) ((v+3) % d) - F (u j % 8) v))
    2*A + ((Nat.rec (motive := fun _ => ℤ × ℤ) (r,s) step P).1 - r)
  obtain ⟨s,hs,ht,h⟩ := transfer k hk
  obtain ⟨flip,lift₂,mirror⟩ := laws k hk
  change W 0 (k+1) ≠ 0
  change W 0 (k+1) = row 8 s at h
  rw [h]
  exact prune (row 4) (row 8) flip lift₂ mirror (sep k hk) s hs ht

end OMA.R_OeisA182510_conjecture1_R2_H1_R1_H1_R2
