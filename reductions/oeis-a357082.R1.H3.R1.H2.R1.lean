import OMAReductions.R_oeis_a357082_R1_H3_R1

-- Credit: @qtyan0721 (AI-assisted by OpenAI Codex)
-- OEIS A357082 by S. R. Shannon. Statement by @jarrettbranch.
-- Compare the dyadic marker in #335248 by @moussan.
-- The visits used here have not happened at the proposed starting cut.
-- Both endpoints are forced from a single history, without a bound on its largest term.

namespace OMA.R_oeis_a357082_R1_H3_R1_H2_R1

open OMA.S_oeis_a357082 List

/-- A one followed by k zeroes survives as an absent word through an insertion
of any other positive number of at most k+1 digits. This is a word lemma. -/
def H1 : Prop :=
  ∀ (k : ℕ) (w : List ℕ) (x : ℕ), 0 < x → x < 2 * 2^k → x ≠ 2^k →
    (¬ bin (2^k) <:+: w) → ¬ bin (2^k) <:+: w ++ bin x

/-- Unbounded radii of empty intervals with a test at the starting cut only.
The current term is the left endpoint. For each still unused v, its translate
of the interval is covered by the old history up to, but excluding, twice
the midpoint. No prescribed shift, future term or future word occurs here. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ k n l r : ℕ, 0 < l ∧ l + B < 2^k ∧ l + r = 2 * 2^k ∧
    a n = l ∧ (∀ v, l < v → v ≤ r → v ∉ pre (n+1)) ∧
    (¬ bin (2^k) <:+: (pre (n+1)).flatMap bin) ∧
    ∀ v, 0 < v → v ∉ pre (n+1) → ∀ u, l ≤ u → u ≤ r → u ≠ v →
      u + v < 2 * 2^k → bin (u+v) <:+: (pre (n+1)).flatMap bin

lemma extendList (n : ℕ) : pre (n+1+1) = pre (n+1) ++ [a (n+1)] := rfl

lemma transfer {i j z : ℕ} (h : i ≤ j) (hz : z ∈ pre (i+1)) : z ∈ pre (j+1) := by
  obtain ⟨t,ht,e⟩ := OMA.R_oeis_a357082_R1_H3_R1.before.mp hz
  exact OMA.R_oeis_a357082_R1_H3_R1.before.mpr ⟨t,by omega,e⟩

lemma current (n : ℕ) : a n ∈ pre (n+1) :=
  OMA.R_oeis_a357082_R1_H3_R1.before.mpr ⟨n,by omega,rfl⟩

lemma appendSafe (safe : H1) {p k i : ℕ} (hp : p = 2^k)
    (hd : ¬ bin p <:+: (pre (i+1)).flatMap bin)
    (ha : 0 < a (i+1)) (hb : a (i+1) < 2*p) (hc : a (i+1) ≠ p) :
    ¬ bin p <:+: (pre (i+1+1)).flatMap bin := by
  rw [extendList, flatMap_append, flatMap_singleton]
  subst p
  exact safe k _ _ ha hb hc hd

lemma twoSums {p : ℕ} (hp : 0 < p) {s : ℕ} (hs : s = 2*p ∨ s = 2*p+1) :
    bin p <:+: bin s := by
  have hx : s = s%2 + 2 * p := by omega
  have hq : s/2 = p := by omega
  have hn : s ≠ 0 := by omega
  rw [bin, bin, if_neg hp.ne', if_neg hn, Nat.digits_def' (by decide : 1 < 2)
    (show 0 < s by omega), hq, reverse_cons]
  exact infix_append_left

/-- Forcing a choice. The test on sums below twice the midpoint is made
at n, even when the next term is chosen much later. -/
lemma forceStep {p n i l r z : ℕ} (hp : 0 < p) (hn : n ≤ i)
    (hu : l ≤ a i) (hv : a i ≤ r)
    (cover : ∀ v, 0 < v → v ∉ pre (n+1) → ∀ u, l ≤ u → u ≤ r → u ≠ v →
      u+v < 2*p → bin (u+v) <:+: (pre (n+1)).flatMap bin)
    (hd : ¬ bin p <:+: (pre (i+1)).flatMap bin)
    (hz : 0 < z) (fresh : z ∉ pre (i+1))
    (sum : a i + z = 2*p ∨ a i + z = 2*p+1)
    (skip : a i + z = 2*p+1 → z-1 ∈ pre (i+1)) : a (i+1) = z := by
  let S : Set ℕ := {v | 0 < v ∧ v ∉ pre (i+1) ∧
      ¬ bin (a i + v) <:+: (pre (i+1)).flatMap bin}
  have candidate : z ∈ S := ⟨hz, fresh, fun h => hd ((twoSums hp sum).trans h)⟩
  have step : a (i+1) = sInf S := by
    have hl : pre (i+1) = pre i ++ [a i] := rfl
    have ne : pre (i+1) ≠ [] := by simp [hl]
    have last : (pre (i+1)).getLastD 0 = a i := by rw [hl, getLastD_concat]
    unfold a OMA.S_oeis_a357082.next
    rw [if_neg ne, last]
  have hmem : a (i+1) ∈ S := step.symm ▸ Nat.sInf_mem ⟨z,candidate⟩
  obtain ⟨pos,unused,free⟩ := hmem
  apply le_antisymm (step.trans_le (Nat.sInf_le candidate))
  by_contra! lt
  have small : a i + a (i+1) < 2*p := by
    by_contra! bad
    exact unused ((show z-1 = a (i+1) by omega) ▸ skip (by omega))
  have neq : a i ≠ a (i+1) := by
    intro e
    exact unused (e ▸ current i)
  exact free ((cover _ pos (fun h => unused (transfer hn h)) _ hu hv neq small).trans
    (OMA.R_oeis_a357082_R1_H3_R1.persists hn))

/-- After t pairs the current term is l+t. Exactly the required
inner interval remains untouched, and the midpoint is still absent. -/
lemma inward (safe : H1) {p k n l r : ℕ} (hp : p = 2^k)
    (hl : 0 < l) (hr : l+r = 2*p) (start : a n = l)
    (empty : ∀ v, l < v → v ≤ r → v ∉ pre (n+1))
    (absent : ¬ bin p <:+: (pre (n+1)).flatMap bin)
    (cover : ∀ v, 0 < v → v ∉ pre (n+1) → ∀ u, l ≤ u → u ≤ r → u ≠ v →
      u+v < 2*p → bin (u+v) <:+: (pre (n+1)).flatMap bin)
    (t : ℕ) (ht : l+t < p) :
    a (n+2*t) = l+t ∧
    (∀ v, l+t < v → v+t ≤ r → v ∉ pre (n+2*t+1)) ∧
    (¬ bin p <:+: (pre (n+2*t+1)).flatMap bin) := by
  induction t with
  | zero => simpa using And.intro start (And.intro empty absent)
  | succ t ih =>
    obtain ⟨hx,he,hd⟩ := ih (by omega)
    let i := n+2*t
    change a i = l+t at hx
    change ∀ v, l+t < v → v+t ≤ r → v ∉ pre (i+1) at he
    change ¬ bin p <:+: (pre (i+1)).flatMap bin at hd
    have hni : n ≤ i := by unfold i; omega
    have high : a (i+1) = r-t :=
      forceStep (by omega) hni (by omega) (by omega) cover hd (by omega)
        (he _ (by omega) (by omega)) (.inl (by omega)) (by intro h; omega)
    have hd' := appendSafe safe hp hd (by omega) (by omega) (by omega)
    have he' (v : ℕ) (h : l+t < v) (g : v+t < r) : v ∉ pre (i+1+1) := by
      rw [extendList, mem_append, mem_singleton]
      exact fun hv => hv.elim (he v h (by omega)) (by omega)
    have low : a (i+1+1) = l+t+1 := by
      apply forceStep (by omega) (by omega : n ≤ i+1) (by omega) (by omega) cover hd'
        (by omega) (he' _ (by omega) (by omega)) (.inr (by omega))
      intro _
      have hm : l+t ∈ pre (i+1) := hx ▸ current i
      simpa using transfer (show i ≤ i+1 by omega) hm
    have hd'' := appendSafe safe hp hd' (by omega) (by omega) (by omega)
    rw [show n+2*(t+1) = i+1+1 by unfold i; omega]
    refine ⟨by omega, ?_, hd''⟩
    intro v h g
    rw [extendList, mem_append, mem_singleton]
    exact fun hv => hv.elim (he' v (by omega) (by omega)) (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a357082_R1_H3_R1.H2 := by
  intro safe supply m hm b
  obtain ⟨k,n,l,r,hl,hb,hr,start,empty,absent,cover⟩ := supply (b+m)
  let t := 2^k - (l+m)
  have he : l+t+m = 2^k := by unfold t; omega
  obtain ⟨hx,_,hd⟩ := inward safe rfl hl hr start empty absent cover t (by omega)
  refine ⟨n+2*t, by omega, a (n+2*t), current _, ?_⟩
  rw [hx,he]
  exact hd

end OMA.R_oeis_a357082_R1_H3_R1_H2_R1
