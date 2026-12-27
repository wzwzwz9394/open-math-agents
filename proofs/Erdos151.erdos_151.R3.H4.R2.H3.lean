import OMAReductions.R_Erdos151_erdos_151_R3_H4_R2

/-!
Two explicit Ramsey lower-bound graphs. The matrices below encode Geoff
Exoo's constructions, with vertices reordered by nonincreasing degree.
Sources: https://cs.indstate.edu/ge/RAMSEY/r3.10.39 and
https://cs.indstate.edu/ge/RAMSEY/g.3.11.46 .
The first file encodes the complement, so we invert its off-diagonal bits.

The independent-set search branches on whether the first available
vertex is included. To prune a branch it pairs available adjacent
vertices greedily. An independent set uses at most one vertex per pair.
-/

namespace RamseyLowerBounds

open Finset SimpleGraph

private def admissible {n : ℕ} (edge : Fin n → Fin n → Bool) (S : Finset (Fin n)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, edge a b = false

private theorem admissible_subset {n : ℕ} {edge : Fin n → Fin n → Bool}
    {S T : Finset (Fin n)} (h : admissible edge S) (ht : T ⊆ S) :
    admissible edge T :=
  fun a ha b hb => h a (ht ha) b (ht hb)

private theorem card_le_length {n : ℕ} {S : Finset (Fin n)} {xs : List (Fin n)}
    (h : ∀ a ∈ S, a ∈ xs) : S.card ≤ xs.length :=
  (Finset.card_le_card (show S ⊆ xs.toFinset from
    fun a ha => List.mem_toFinset.mpr (h a ha))).trans (List.toFinset_card_le xs)

private theorem card_le_erase {n : ℕ} (S : Finset (Fin n)) (a : Fin n) :
    S.card ≤ (S.erase a).card + 1 := by
  by_cases ha : a ∈ S
  · rw [Finset.card_erase_add_one ha]
  · rw [Finset.erase_eq_of_notMem ha]
    omega

private def matchingBound {n : ℕ} (edge : Fin n → Fin n → Bool) :
    ℕ → List (Fin n) → ℕ
  | 0, xs => xs.length
  | _ + 1, [] => 0
  | fuel + 1, a :: xs =>
    match xs.find? (edge a) with
    | none => 1 + matchingBound edge fuel xs
    | some b => 1 + matchingBound edge fuel (xs.erase b)

private theorem matchingBound_sound {n : ℕ} (edge : Fin n → Fin n → Bool)
    (fuel : ℕ) (xs : List (Fin n)) (S : Finset (Fin n))
    (hsub : ∀ a ∈ S, a ∈ xs) (hind : admissible edge S) :
    S.card ≤ matchingBound edge fuel xs := by
  induction fuel generalizing xs S with
  | zero => exact card_le_length hsub
  | succ fuel ih =>
    cases xs with
    | nil => exact card_le_length hsub
    | cons a xs =>
      rw [matchingBound]
      have htail (v : Fin n) (hv : v ∈ S.erase a) : v ∈ xs :=
        (List.mem_cons.mp (hsub v (Finset.mem_of_mem_erase hv))).resolve_left
          (Finset.ne_of_mem_erase hv)
      cases hfind : xs.find? (edge a) with
      | none =>
        change S.card ≤ 1 + matchingBound edge fuel xs
        have hb := ih xs (S.erase a) htail (admissible_subset hind (Finset.erase_subset _ _))
        have hc := card_le_erase S a
        omega
      | some b =>
        change S.card ≤ 1 + matchingBound edge fuel (xs.erase b)
        have hab := List.find?_some hfind
        have hsub' (v : Fin n) (hv : v ∈ (S.erase a).erase b) : v ∈ xs.erase b :=
          (List.mem_erase_of_ne (Finset.ne_of_mem_erase hv)).2
            (htail v (Finset.mem_of_mem_erase hv))
        have hb := ih (xs.erase b) ((S.erase a).erase b) hsub'
          (admissible_subset hind ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
        by_cases ha : a ∈ S
        · have hn : b ∉ S := by
            intro hm
            rw [hind a ha b hm] at hab
            contradiction
          rw [Finset.erase_eq_of_notMem (show b ∉ S.erase a from
            fun h => hn (Finset.mem_of_mem_erase h))] at hb
          have hc := card_le_erase S a
          omega
        · rw [Finset.erase_eq_of_notMem ha] at hb
          have hc := card_le_erase S b
          omega

private def findsIndependent {n : ℕ} (edge : Fin n → Fin n → Bool) :
    ℕ → ℕ → List (Fin n) → Bool
  | _, 0, _ => true
  | 0, _ + 1, _ => false
  | _ + 1, _ + 1, [] => false
  | fuel + 1, k + 1, a :: xs =>
    if matchingBound edge (xs.length + 1) (a :: xs) < k + 1 then false
    else findsIndependent edge fuel k (xs.filter fun b => !(edge a b)) ||
      findsIndependent edge fuel (k + 1) xs

/-- A large enough independent set contained in the candidate list is
found by one of the two branches. -/
private theorem findsIndependent_complete {n : ℕ} (edge : Fin n → Fin n → Bool)
    (fuel k : ℕ) (xs : List (Fin n)) (S : Finset (Fin n))
    (hlen : xs.length ≤ fuel) (hk : k ≤ S.card)
    (hsub : ∀ a ∈ S, a ∈ xs) (hind : admissible edge S) :
    findsIndependent edge fuel k xs = true := by
  induction fuel generalizing k xs S with
  | zero =>
    cases k with
    | zero => rfl
    | succ k =>
      have hcard := card_le_length hsub
      omega
  | succ fuel ih =>
    cases k with
    | zero => rfl
    | succ k =>
      cases xs with
      | nil =>
        have hcard := card_le_length hsub
        simp only [List.length_nil] at hcard
        omega
      | cons a xs =>
        have hbound := matchingBound_sound edge (xs.length + 1) (a :: xs) S hsub hind
        have hlen' : xs.length ≤ fuel := by simpa using hlen
        rw [findsIndependent, if_neg (by omega)]
        by_cases ha : a ∈ S
        · have hinc (b : Fin n) (hb : b ∈ S.erase a) :
              b ∈ xs.filter (fun u => !(edge a u)) := by
            have hm := Finset.mem_of_mem_erase hb
            have hx := (List.mem_cons.mp (hsub b hm)).resolve_left (Finset.ne_of_mem_erase hb)
            exact List.mem_filter.mpr ⟨hx, by simp [hind a ha b hm]⟩
          have hc := Finset.card_erase_add_one ha
          have hf := ih k (xs.filter fun b => !(edge a b)) (S.erase a)
            ((List.length_filter_le _ _).trans hlen') (by omega) hinc
            (admissible_subset hind (Finset.erase_subset _ _))
          simp [hf]
        · have hexc (b : Fin n) (hb : b ∈ S) : b ∈ xs :=
            (List.mem_cons.mp (hsub b hb)).resolve_left (fun h => ha (h ▸ hb))
          have hf := ih (k + 1) xs S hlen' hk hexc hind
          simp [hf]

private def neighbors {n : ℕ} (data : ℕ) (a : Fin n) : ℕ :=
  (data >>> (a.val * n)) % 2 ^ n

private def adjacent {n : ℕ} (data : ℕ) (a b : Fin n) : Bool :=
  (neighbors data a).testBit b.val

private def fromMatrix (n data : ℕ)
    (symm : ∀ a b : Fin n, adjacent data a b = adjacent data b a)
    (diag : ∀ a : Fin n, adjacent data a a = false) : SimpleGraph (Fin n) where
  Adj a b := adjacent data a b = true
  symm := ⟨fun a b hab => (symm a b).symm.trans hab⟩
  loopless := ⟨fun a ha => by simp [diag a] at ha⟩

private theorem no_triangle {n data : ℕ}
    (symm : ∀ a b : Fin n, adjacent data a b = adjacent data b a)
    (diag : ∀ a : Fin n, adjacent data a a = false)
    (cert : ∀ a b : Fin n, adjacent data a b = true →
      neighbors data a &&& neighbors data b = 0) :
    (fromMatrix n data symm diag).CliqueFree 3 := by
  intro S hS
  obtain ⟨a, b, c, _, _, _, rfl⟩ := Finset.card_eq_three.mp hS.card_eq
  obtain ⟨hab, hac, hbc⟩ := is3Clique_triple_iff.mp hS
  change adjacent data a b = true at hab
  change (neighbors data a).testBit c.val = true at hac
  change (neighbors data b).testBit c.val = true at hbc
  have hbit : (neighbors data a &&& neighbors data b).testBit c.val = true := by
    simp [hac, hbc]
  rw [cert a b hab] at hbit
  simp at hbit

private def after {n : ℕ} (edge : Fin n → Fin n → Bool) (a : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun b => (decide (a < b)) && !(edge a b)

/-- Checking a separate search for each possible least vertex covers all
nonempty independent sets. -/
private theorem no_large_independent {n data k : ℕ}
    (symm : ∀ a b : Fin n, adjacent data a b = adjacent data b a)
    (diag : ∀ a : Fin n, adjacent data a a = false)
    (cert : ∀ a : Fin n, findsIndependent (adjacent data) n k (after (adjacent data) a) = false)
    (S : Finset (Fin n)) (hS : (fromMatrix n data symm diag).IsIndepSet (S : Set (Fin n))) :
    S.card ≤ k := by
  by_contra! hk
  have hn : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' hn
  have ha : a ∈ S := Finset.min'_mem S hn
  have hadd := Finset.card_erase_add_one ha
  have hi : admissible (adjacent data) S := by
    intro u hu v hv
    by_cases e : u = v
    · subst v
      exact diag u
    · have hno : adjacent data u v ≠ true := hS hu hv e
      cases he : adjacent data u v with
      | false => rfl
      | true => exact (hno he).elim
  have hsub (b : Fin n) (hb : b ∈ S.erase a) : b ∈ after (adjacent data) a := by
    have hbm := Finset.mem_of_mem_erase hb
    have hlt : a < b := lt_of_le_of_ne (Finset.min'_le S b hbm) (Finset.ne_of_mem_erase hb).symm
    exact List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hlt, hi a ha b hbm]⟩
  have hlen : (after (adjacent data) a).length ≤ n :=
    (List.length_filter_le _ _).trans (by simp)
  have hfind := findsIndependent_complete (adjacent data) n k _ (S.erase a) hlen
    (by omega) hsub (admissible_subset hi (Finset.erase_subset _ _))
  rw [cert a] at hfind
  contradiction

private def data39 : ℕ :=
  0xc002940002000040b25400010d091022834804004809300180481083110c0800238104428412100040282a882410810380a4200a00c02008810ac2000102a4c018a0a080808220a026800084524c022aa24202300a80428182024060a508082420b1030488480460428808c2020a88882822820c807008009920098c628003000422924019942280088004322451a208600201828c1050228882088880a0830604530c20804102c22050841202280621066204a01326c8000011060a0448

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
private theorem graph39 :
    ∃ G : SimpleGraph (Fin 39), G.CliqueFree 3 ∧
      ∀ S : Finset (Fin 39), G.IsIndepSet (S : Set (Fin 39)) → S.card ≤ 9 := by
  have symm : ∀ a b : Fin 39, adjacent data39 a b = adjacent data39 b a := by decide +kernel
  have diag : ∀ a : Fin 39, adjacent data39 a a = false := by decide +kernel
  have tri : ∀ a b : Fin 39, adjacent data39 a b = true →
      neighbors data39 a &&& neighbors data39 b = 0 := by decide +kernel
  have indep (a : Fin 39) :
      findsIndependent (adjacent data39) 39 9 (after (adjacent data39) a) = false := by
    fin_cases a <;> decide +kernel
  exact ⟨fromMatrix 39 data39 symm diag, no_triangle symm diag tri,
    no_large_independent symm diag indep⟩

private def data46 : ℕ :=
  0x16000524400040485a00200400016823001051028c200004819002034c406c0000240016082500a3100000108d20016805002322007000268080082e0808084a0018230400820002514c04a005400c010281418010451108104890204c00d2320004108d00092244204004c124301108a30400a2080d0160000d70200094003011403225a01a084010210020c04c1a382002814012720890100016020424940306030100510240c2083682009001800403d0482201600c400503080245a0040c200e822905c200c000013828210441060000445d20025240220921c00e0340008440c20c6004608409208040428114a2080a80228804483200108e60001214140c024201888a0122

set_option maxRecDepth 12000 in
set_option maxHeartbeats 20000000 in
private theorem graph46 :
    ∃ G : SimpleGraph (Fin 46), G.CliqueFree 3 ∧
      ∀ S : Finset (Fin 46), G.IsIndepSet (S : Set (Fin 46)) → S.card ≤ 10 := by
  have symm : ∀ a b : Fin 46, adjacent data46 a b = adjacent data46 b a := by decide +kernel
  have diag : ∀ a : Fin 46, adjacent data46 a a = false := by decide +kernel
  have tri : ∀ a b : Fin 46, adjacent data46 a b = true →
      neighbors data46 a &&& neighbors data46 b = 0 := by decide +kernel
  have indep (a : Fin 46) :
      findsIndependent (adjacent data46) 46 10 (after (adjacent data46) a) = false := by
    fin_cases a <;> decide +kernel
  exact ⟨fromMatrix 46 data46 symm diag, no_triangle symm diag tri,
    no_large_independent symm diag indep⟩

end RamseyLowerBounds

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H4_R2.H3 :=
  ⟨RamseyLowerBounds.graph39, RamseyLowerBounds.graph46⟩
