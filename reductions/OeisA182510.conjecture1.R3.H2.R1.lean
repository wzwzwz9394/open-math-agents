import OMAReductions.R_OeisA182510_conjecture1_R3

/-!
# A182510. A descent for the first new zero of the signed XOR recurrence

Credit: @billylubanski with Codex (GPT-6). The parent R3 by @Interne52105110
gives 50 candidate classes modulo 196608. The bit split and the parity
calculation use the method of @marcusbuffett's R1, from which cast_xor
is taken. Related dyadic calculations appear in R2 by @MrSeizy and
the boundary certificates of @parton69 in R2.H1.R1.

The first step here uses exact equality. Put b = a(n+1) and suppose
a(n+3) = v. Reversing two steps gives
  a(n) = (b XOR (n+2)) - ((b+v) XOR (n+3)).
If b and b+v are in the same 32-block and the masks are also in one
32-block, the high parts cancel, even for negative inputs. A 96-period
table supplies the needed low digits. Chaining the exact jumps for
eight patterns leaves only 16 of R3's classes for a FIRST new zero.

Let P = 3145728 = 3 * 2^20. The 40-bit replay proves nonvanishing from
55 through P, records the two final registers and checks the possible
indices at all hits modulo 2^20. Each chunk uses kernel reduction.
The starting registers at P imply, by an induction on the recurrence,
that a shift by P toggles bit 20 precisely for n divisible by three,
preserving all lower bits. Thus in phase zero the value at a hit selects
the possible half of the double period. In the other phases bit 20 is
preserved and a hit with bit 20 set can be excluded forever.

The three remaining infinite problems are split by n modulo three.
Measured over 2P the obligations are 14, 8 and 12 residues respectively,
compared with 1600 at the start. These are necessary locations for
a first counterexample. They need not all be attainable.
-/

namespace ZeroReturn
open OeisA182510

theorem splitBits (k : ℕ) (x y s t : ℤ)
    (hx : 0 ≤ x) (hX : x < 2^k) (hy : 0 ≤ y) (hY : y < 2^k) :
    Int.xor (x + 2^k * s) (y + 2^k * t) = Int.xor x y + 2^k * Int.xor s t := by
  induction k generalizing x y with
  | zero =>
    simp only [pow_zero] at hX hY
    have : x = 0 := by omega
    have : y = 0 := by omega
    subst x y
    simp [show Int.xor 0 0 = 0 by decide]
  | succ k ih =>
    induction x using Int.bitCasesOn with
    | h b x =>
      induction y using Int.bitCasesOn with
      | h c y =>
        have lift (d : Bool) (u v : ℤ) :
            Int.bit d u + 2^(k+1) * v = Int.bit d (u + 2^k * v) := by
          simp only [Int.bit_val, pow_succ]
          ring
        rw [lift, lift, Int.lxor_bit, Int.lxor_bit]
        simp only [Int.bit_val, pow_succ] at hx hX hy hY
        have lu : 0 ≤ x ∧ x < 2^k := by cases b <;> simp at hx hX <;> omega
        have lv : 0 ≤ y ∧ y < 2^k := by cases c <;> simp at hy hY <;> omega
        rw [ih x y lu.1 lu.2 lv.1 lv.2]
        exact (lift _ _ _).symm

theorem xor_cancel (x y : ℤ) : Int.xor (Int.xor x y) y = x := by
  cases x <;> cases y <;> simp [Int.xor]

theorem low32 (x y : ℤ) :
    Int.xor x y % 32 = Int.xor (x % 32) (y % 32) % 32 := by
  have h : Int.xor (x%32 + 32*(x/32)) (y%32 + 32*(y/32)) =
      Int.xor (x%32) (y%32) + 32 * Int.xor (x/32) (y/32) :=
    splitBits 5 _ _ _ _ (by omega) (by norm_num; omega) (by omega) (by norm_num; omega)
  rw [Int.emod_add_mul_ediv, Int.emod_add_mul_ediv] at h
  rw [h]
  omega

/-- Two consecutive masks share all their high bits. The equal high parts cancel. -/
theorem pair_difference (b u t : ℤ)
    (hm : t%32 ≠ 0) (hlo : 0 ≤ b%32 + u) (hhi : b%32 + u < 32) :
    Int.xor b (t-1) - Int.xor (b+u) t =
      Int.xor (b%32) (t%32-1) - Int.xor (b%32+u) (t%32) := by
  have l := splitBits 5 (b%32) (t%32-1) (b/32) (t/32)
    (by omega) (by norm_num; omega) (by omega) (by norm_num; omega)
  have r := splitBits 5 (b%32+u) (t%32) (b/32) (t/32)
    hlo (by norm_num; omega) (by omega) (by norm_num; omega)
  norm_num only [show (2:ℤ)^5 = 32 by decide] at l r
  rw [show b%32+32*(b/32) = b by omega, show t%32-1+32*(t/32) = t-1 by omega] at l
  rw [show b%32+u+32*(b/32) = b+u by omega, Int.emod_add_mul_ediv] at r
  rw [l, r]
  omega

/-- Certified modulo-32 orbit. The index in the two masks is reduced modulo 32 too. -/
theorem phase_table (f : ℕ → ℤ)
    (h0 : f 0 = 0) (h1 : f 1 = 1)
    (ht : ∀ j : Fin 96,
      f ((j.val+2)%96) =
        (Int.xor (f ((j.val+1)%96)) (((j.val:ℤ)+2)%32) - f j.val)%32)
    (n : ℕ) : a n % 32 = f (n%96) := by
  induction n using Nat.twoStepInduction with
  | zero => exact h0.symm
  | one => exact h1.symm
  | more n h h' =>
    have e := ht ⟨n%96, by omega⟩
    dsimp only at e
    rw [show (n%96+1)%96 = (n+1)%96 by omega,
        show (n%96+2)%96 = (n+2)%96 by omega,
        show ((↑(n%96):ℤ)+2)%32 = ((n:ℤ)+2)%32 by omega] at e
    rw [a, e]
    have s := low32 (a (n+1)) ((n:ℤ)+2)
    rw [h'] at s
    omega

/-- Work backwards by three terms whenever adding the target v to the
middle term stays in the same 32-block. The difference is then exact. -/
theorem back_three (n : ℕ) (u v b : ℤ) (hb : a (n+1) % 32 = b)
    (hm : ((n:ℤ)+3)%32 ≠ 0) (hl : 0 ≤ b+v) (hh : b+v < 32)
    (hu : Int.xor b (((n:ℤ)+3)%32-1) - Int.xor (b+v) (((n:ℤ)+3)%32) = u)
    (hz : a (n+3) = v) : a n = u := by
  have h1 : a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n := by rw [a]
  have h2 : Int.xor (a (n+2)) ((n:ℤ)+3) = a (n+1) + v := by
    rw [show n+3 = n+1+2 by omega, a] at hz
    rw [show n+1+1 = n+2 by omega] at hz
    push_cast at hz
    rw [show (n:ℤ)+1+2 = (n:ℤ)+3 by omega] at hz
    omega
  have he := congrArg (fun x => Int.xor x ((n:ℤ)+3)) h2
  rw [xor_cancel] at he
  have hd := pair_difference (a (n+1)) v ((n:ℤ)+3) hm (by omega) (by omega)
  rw [show (n:ℤ)+3-1 = (n:ℤ)+2 by omega, hb, hu] at hd
  omega

set_option maxRecDepth 4096 in
/-- Eight residue patterns allow a backward jump of six or twelve terms. -/
theorem previous (n : ℕ) :
    (n%96 ∈ ([0,36,42,48,84] : List ℕ) → a (n+6) = 0 → a n = 0) ∧
    (n%96 ∈ ([11,83,95] : List ℕ) → a (n+12) = 0 → a n = 0) := by
  let f : ℕ → ℤ := fun i =>
    ([0, 1, 3, 31, 24, 30, 0, 9, 1, 31, 20, 0, 24, 21, 3, 23, 4, 30, 8, 29, 1, 23, 0, 0,
      24, 1, 3, 23, 8, 30, 24, 9, 17, 7, 20, 16, 0, 21, 19, 31, 4, 14, 0, 29, 17, 31, 0, 16,
      0, 1, 19, 31, 24, 14, 0, 9, 17, 31, 20, 16, 24, 21, 19, 23, 4, 14, 8, 29, 17, 23, 0, 16,
      24, 1, 19, 23, 8, 14, 24, 9, 1, 7, 20, 0, 0, 21, 3, 31, 4, 30, 0, 29, 1, 31, 0, 0] : List ℤ)[i]?.getD 0
  have orbit := phase_table f (by unfold f; decide) (by unfold f; decide) (by unfold f; decide +kernel)
  let ok : ℕ → ℕ → ℤ → ℤ → Bool := fun r j u v =>
    let b := f ((r+j+1)%96)
    let x := ((r:ℤ)+j+3)%32
    decide (x ≠ 0 ∧ 0 ≤ b+v ∧ b+v < 32 ∧
      Int.xor b (x-1) - Int.xor (b+v) x = u)
  have step (j : ℕ) (u v : ℤ) (h : ok (n%96) j u v = true) :
      a (n+j+3) = v → a (n+j) = u := by
    unfold ok at h
    dsimp only at h
    have hh := of_decide_eq_true h
    rw [show (n%96+j+1)%96 = (n+j+1)%96 by omega,
        show ((↑(n%96):ℤ)+↑j+3)%32 = ((↑(n+j):ℤ)+3)%32 by omega] at hh
    exact back_three (n+j) u v _ (orbit _) hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
  constructor
  · intro hm hz
    have cases6 : ∀ r ∈ ([0,36,42,48,84] : List ℕ),
        ok r 0 0 (-1) = true ∧ ok r 3 (-1) 0 = true := by
      unfold ok f
      decide +kernel
    obtain ⟨h0, h3⟩ := cases6 _ hm
    exact step 0 0 (-1) h0 (step 3 (-1) 0 h3 hz)
  · intro hm hz
    have cases12 : ∀ r ∈ ([11,83,95] : List ℕ),
        ok r 0 0 3 = true ∧ ok r 3 3 (-2) = true ∧
        ok r 6 (-2) 1 = true ∧ ok r 9 1 0 = true := by
      unfold ok f
      decide +kernel
    obtain ⟨h0,h3,h6,h9⟩ := cases12 _ hm
    exact step 0 0 3 h0 (step 3 3 (-2) h3 (step 6 (-2) 1 h6 (step 9 1 0 h9 hz)))

end ZeroReturn

namespace XorRefined
open OeisA182510

private theorem cast_xor (w : ℕ) (x : ℤ) (y : ℕ) :
    BitVec.ofInt w (Int.xor x y) = BitVec.ofInt w x ^^^ BitVec.ofNat w y := by
  cases x <;> simp [Int.xor, BitVec.not_xor_left]

private theorem advance (accept : ℕ → ℕ → Bool) {n x y : ℕ}
    (h : (BitVec.ofInt 40 (a n)).toNat = x ∧ (BitVec.ofInt 40 (a (n+1))).toNat = y ∧
    ∀ j : ℕ, 55 ≤ j → j ≤ n →
      a j ≠ 0 ∧ ((BitVec.ofInt 40 (a j)).toNat % 1048576 = 0 →
        accept j (BitVec.ofInt 40 (a j)).toNat = true)) (m u v : ℕ) (hle : n ≤ m)
    (hc :
      Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
        (fun x y => Nat.beq x u && Nat.beq y v)
        (fun j f x y => Nat.casesOn (motive := fun _ => Bool) y false fun t =>
          let tail := f t.succ (Nat.mod (Nat.add (Nat.sub 1099511627776 x) (Nat.xor t.succ (Nat.sub (m+1) j))) 1099511627776)
          Nat.casesOn (motive := fun _ => Bool) (Nat.mod t.succ 1048576)
            (accept (Nat.sub m j) t.succ && tail) (fun _ => tail)) (m-n) x y = true) :
    (BitVec.ofInt 40 (a m)).toNat = u ∧ (BitVec.ofInt 40 (a (m+1))).toNat = v ∧
    ∀ j : ℕ, 55 ≤ j → j ≤ m →
      a j ≠ 0 ∧ ((BitVec.ofInt 40 (a j)).toNat % 1048576 = 0 →
        accept j (BitVec.ofInt 40 (a j)).toNat = true) := by
  let read40 (x : ℤ) : ℕ := (BitVec.ofInt 40 x).toNat
  have read_next (n : ℕ) :
      read40 (a (n + 2)) =
        (1099511627776 - read40 (a n) + (read40 (a (n + 1)) ^^^ (n + 2))) % 1099511627776 := by
    unfold read40
    rw [a, show (n : ℤ) + 2 = ((n + 2 : ℕ) : ℤ) by omega, sub_eq_add_neg,
      BitVec.ofInt_add, BitVec.ofInt_neg, ← sub_eq_add_neg, BitVec.toNat_sub, cast_xor,
      BitVec.toNat_xor, BitVec.toNat_ofNat]
    change _ = (2^40 - _ + ((BitVec.ofInt 40 (a (n+1))).toNat ^^^ (n+2))) % 2^40
    rw [← Nat.add_mod_mod (2^40 - (BitVec.ofInt 40 (a n)).toNat)
          ((BitVec.ofInt 40 (a (n+1))).toNat ^^^ (n+2)) (2^40),
        Nat.xor_mod_two_pow, Nat.mod_eq_of_lt (BitVec.isLt _)]

  let sweep (last k u v : ℕ) : ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
      (fun x y => Nat.beq x u && Nat.beq y v)
      (fun j f x y => Nat.casesOn (motive := fun _ => Bool) y false fun t =>
        let tail := f t.succ (Nat.mod (Nat.add (Nat.sub 1099511627776 x) (Nat.xor t.succ (Nat.sub last j))) 1099511627776)
        Nat.casesOn (motive := fun _ => Bool) (Nat.mod t.succ 1048576)
          (accept (Nat.sub (last-1) j) t.succ && tail) (fun _ => tail)) k

  have sweep_step {last x y k u v : ℕ} (h : sweep last (k+1) u v x y = true) :
      y ≠ 0 ∧ (y%1048576 = 0 → accept (last-1-k) y = true) ∧ sweep last k u v y
        ((1099511627776 - x + (y ^^^ (last - k))) % 1099511627776) = true := by
    cases y with
    | zero => exact False.elim (Bool.false_ne_true h)
    | succ t =>
      change (Nat.casesOn (motive := fun _ => Bool) (t.succ%1048576)
        (accept (last-1-k) t.succ && sweep last k u v t.succ
          ((1099511627776 - x + (t.succ ^^^ (last - k))) % 1099511627776))
        (fun _ => sweep last k u v t.succ
          ((1099511627776 - x + (t.succ ^^^ (last - k))) % 1099511627776))) = true at h
      refine ⟨Nat.succ_ne_zero _, ?_⟩
      cases hm : t.succ%1048576 with
      | zero =>
        rw [hm] at h
        exact ⟨fun _ => (Bool.and_eq_true _ _).mp h |>.1, (Bool.and_eq_true _ _).mp h |>.2⟩
      | succ k' =>
        rw [hm] at h
        exact ⟨by omega,h⟩

  have interval (k n u v : ℕ)
      (h : sweep (n+1+k) k u v (read40 (a n)) (read40 (a (n+1))) = true) :
      read40 (a (n+k)) = u ∧ read40 (a (n+k+1)) = v ∧
      ∀ j : ℕ, n < j → j ≤ n+k →
      a j ≠ 0 ∧ ((BitVec.ofInt 40 (a j)).toNat % 1048576 = 0 →
        accept j (BitVec.ofInt 40 (a j)).toNat = true) := by
    induction k generalizing n with
    | zero =>
      change (Nat.beq (read40 (a n)) u && Nat.beq (read40 (a (n+1))) v) = true at h
      rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h
      exact ⟨h.1, h.2, by omega⟩
    | succ k ih =>
      obtain ⟨hne, acc, ht⟩ := sweep_step h
      rw [show n+1+(k+1)-k = n+2 by omega, ← read_next,
        show n+1+(k+1) = n+1+1+k by omega] at ht
      obtain ⟨hu,hv,hz⟩ := ih (n+1) ht
      rw [show n + k.succ = n+1+k by omega]
      refine ⟨hu,hv,?_⟩
      intro j hj hlt
      by_cases he : j = n+1
      · subst j
        rw [show n+1+(k+1)-1-k = n+1 by omega] at acc
        refine ⟨?_,acc⟩
        intro heq
        rw [heq] at hne
        exact hne rfl
      · exact hz j (by omega) hlt
  change read40 (a n) = x ∧ read40 (a (n+1)) = y ∧ _ at h
  change sweep (m+1) (m-n) u v x y = true at hc
  rw [← h.1, ← h.2.1, show m+1 = n+1+(m-n) by omega] at hc
  have hin := interval (m-n) n u v hc
  rw [show n + (m-n) = m by omega] at hin
  refine ⟨hin.1,hin.2.1,?_⟩
  intro j hj hlt
  by_cases he : j ≤ n
  · exact h.2.2 j hj he
  · exact hin.2.2 j (by omega) hlt


set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
/-- Each chunk tests the next residue before shifting the pair. -/
theorem sieve :
    (BitVec.ofInt 40 (a 3145728)).toNat = 17296261120 ∧
    (BitVec.ofInt 40 (a (3145728+1))).toNat = 2071986177 ∧
    ∀ j : ℕ, 55 ≤ j → j ≤ 3145728 →
      a j ≠ 0 ∧ ((BitVec.ofInt 40 (a j)).toNat % 1048576 = 0 →
        decide (j%196608 ∈ ([0, 36, 33024, 36851, 49139, 86003, 98291, 98302, 99060, 135155, 147443, 171300, 184307, 196595, 196596, 196606] : List ℕ) →
      (j%3=0 → (j + 3*((BitVec.ofInt 40 (a j)).toNat%2097152)) % 6291456 ∈ ([0, 36, 1179684, 1966068, 1966080, 2359332, 3375360, 3538980, 4161792, 5505012, 5505024, 5898228, 5898240, 6291444] : List ℕ)) ∧
      ((j%3≠0 ∧ (BitVec.ofInt 40 (a j)).toNat%2097152 = 0) → j%3145728 ∈ ([983038, 1572862, 2555902, 3145726] : List ℕ) ∨
        j%3145728 ∈ ([49139, 380915, 933875, 1413107, 1622003, 3145715] : List ℕ))) = true) := by
  let accept (j y : ℕ) := decide (j%196608 ∈ ([0, 36, 33024, 36851, 49139, 86003, 98291, 98302, 99060, 135155, 147443, 171300, 184307, 196595, 196596, 196606] : List ℕ) →
      (j%3=0 → (j + 3*(y%2097152)) % 6291456 ∈ ([0, 36, 1179684, 1966068, 1966080, 2359332, 3375360, 3538980, 4161792, 5505012, 5505024, 5898228, 5898240, 6291444] : List ℕ)) ∧
      ((j%3≠0 ∧ y%2097152 = 0) → j%3145728 ∈ ([983038, 1572862, 2555902, 3145726] : List ℕ) ∨
        j%3145728 ∈ ([49139, 380915, 933875, 1413107, 1622003, 3145715] : List ℕ)))
  have add := @advance (fun j y => decide (j%196608 ∈ ([0, 36, 33024, 36851, 49139, 86003, 98291, 98302, 99060, 135155, 147443, 171300, 184307, 196595, 196596, 196606] : List ℕ) →
      (j%3=0 → (j + 3*(y%2097152)) % 6291456 ∈ ([0, 36, 1179684, 1966068, 1966080, 2359332, 3375360, 3538980, 4161792, 5505012, 5505024, 5898228, 5898240, 6291444] : List ℕ)) ∧
      ((j%3≠0 ∧ y%2097152 = 0) → j%3145728 ∈ ([983038, 1572862, 2555902, 3145726] : List ℕ) ∨
        j%3145728 ∈ ([49139, 380915, 933875, 1413107, 1622003, 3145715] : List ℕ))))
  have b0 : (BitVec.ofInt 40 (a 54)).toNat = 0 ∧
      (BitVec.ofInt 40 (a (54+1))).toNat = 73 ∧
      ∀ j : ℕ, 55 ≤ j → j ≤ 54 →
        a j ≠ 0 ∧ ((BitVec.ofInt 40 (a j)).toNat % 1048576 = 0 →
          accept j (BitVec.ofInt 40 (a j)).toNat = true) :=
    ⟨by decide +kernel, by decide +kernel, by omega⟩
  have b1 := add b0 65536 21916036 36719694 (by decide)
    (by decide +kernel)
  have b2 := add b1 131072 1967697 1099445796135 (by decide)
    (by decide +kernel)
  have b3 := add b2 196608 125698048 165150721 (by decide)
    (by decide +kernel)
  have b4 := add b3 262144 1099394345348 1099401481294 (by decide)
    (by decide +kernel)
  have b5 := add b4 327680 501679697 1099101863207 (by decide)
    (by decide +kernel)
  have b6 := add b5 393216 458752000 980156417 (by decide)
    (by decide +kernel)
  have b7 := add b6 458752 1098151258500 1098874244174 (by decide)
    (by decide +kernel)
  have b8 := add b7 524288 705955409 1098741415207 (by decide)
    (by decide +kernel)
  have b9 := add b8 589824 262799360 2025324545 (by decide)
    (by decide +kernel)
  have b10 := add b9 655360 1098030147972 1098421718094 (by decide)
    (by decide +kernel)
  have b11 := add b10 720896 1476724305 171932967 (by decide)
    (by decide +kernel)
  have b12 := add b11 786432 1099190239232 968359937 (by decide)
    (by decide +kernel)
  have b13 := add b12 851968 1098546309508 1099002825806 (by decide)
    (by decide +kernel)
  have b14 := add b13 917504 597296721 1098983374119 (by decide)
    (by decide +kernel)
  have b15 := add b14 983040 138280960 970981377 (by decide)
    (by decide +kernel)
  have b16 := add b15 1048576 1098406062468 1098728033358 (by decide)
    (by decide +kernel)
  have b17 := add b16 1114112 3644524113 1096864726311 (by decide)
    (by decide +kernel)
  have b18 := add b17 1179648 3735552000 6462111745 (by decide)
    (by decide +kernel)
  have b19 := add b18 1245184 1093216135556 1096990215246 (by decide)
    (by decide +kernel)
  have b20 := add b19 1310720 5353506385 1096600747303 (by decide)
    (by decide +kernel)
  have b21 := add b20 1376256 2005008384 5629280257 (by decide)
    (by decide +kernel)
  have b22 := add b21 1441792 1094495922564 1096131890254 (by decide)
    (by decide +kernel)
  have b23 := add b22 1507328 2953905745 1097637788967 (by decide)
    (by decide +kernel)
  have b24 := add b23 1572864 304611328 4290772993 (by decide)
    (by decide +kernel)
  have b25 := add b24 1638400 1093980285316 1094657789006 (by decide)
    (by decide +kernel)
  have b26 := add b25 1703936 5413668433 1097950002471 (by decide)
    (by decide +kernel)
  have b27 := add b26 1769472 2032533504 7226261505 (by decide)
    (by decide +kernel)
  have b28 := add b27 1835008 1092184336772 1093674159182 (by decide)
    (by decide +kernel)
  have b29 := add b28 1900544 5731976785 1097716170023 (by decide)
    (by decide +kernel)
  have b30 := add b29 1966080 2113929216 7505444865 (by decide)
    (by decide +kernel)
  have b31 := add b30 2031616 1092051691908 1094147263566 (by decide)
    (by decide +kernel)
  have b32 := add b31 2097152 6093538897 1097514056999 (by decide)
    (by decide +kernel)
  have b33 := add b32 2162688 10291904512 18302369793 (by decide)
    (by decide +kernel)
  have b34 := add b33 2228224 1084496177540 4812524622 (by decide)
    (by decide +kernel)
  have b35 := add b34 2293760 1091804923473 1077842246951 (by decide)
    (by decide +kernel)
  have b36 := add b35 2359296 15624830976 9419882497 (by decide)
    (by decide +kernel)
  have b37 := add b36 2424832 1094494611844 4932258894 (by decide)
    (by decide +kernel)
  have b38 := add b37 2490368 1091801056849 1089128332583 (by decide)
    (by decide +kernel)
  have b39 := add b38 2555904 11507466240 3883925505 (by decide)
    (by decide +kernel)
  have b40 := add b39 2621440 1096365533572 2971356238 (by decide)
    (by decide +kernel)
  have b41 := add b40 2686976 1095979697745 1092559797543 (by decide)
    (by decide +kernel)
  have b42 := add b41 2752512 8272216064 3500933121 (by decide)
    (by decide +kernel)
  have b43 := add b42 2818048 1095388785028 5506485326 (by decide)
    (by decide +kernel)
  have b44 := add b43 2883584 1091122497105 1087787990311 (by decide)
    (by decide +kernel)
  have b45 := add b44 2949120 12522749952 1072168961 (by decide)
    (by decide +kernel)
  have b46 := add b45 3014656 1099218708868 11935763534 (by decide)
    (by decide +kernel)
  have b47 := add b46 3080192 1086539761233 1084888677671 (by decide)
    (by decide +kernel)
  have b48 := add b47 3145728 17296261120 2071986177 (by decide)
    (by decide +kernel)
  exact b48

/-- The carry into bit 20 is determined. Only the zeroth of the three
phases toggles this bit on shifting by 3 * 2^20. -/
theorem phase_shift (p : ℕ) (hp : p = 3145728)
    (h0 : (BitVec.ofInt 40 (a p)).toNat = 17296261120)
    (h1 : (BitVec.ofInt 40 (a (p+1))).toNat = 2071986177)
    (n : ℕ) :
    (a (n+p) - a n) % 2097152 = if n%3 = 0 then 1048576 else 0 := by
  have parity (x y : ℤ) : Int.xor x y % 2 = (x+y) % 2 := by
    induction x using Int.bitCasesOn with
    | h b x =>
      induction y using Int.bitCasesOn with
      | h c y =>
        rw [Int.lxor_bit]
        cases b <;> cases c <;> simp [Int.bit_val]
        omega
  have split20 (x y : ℤ) :
      Int.xor x y = Int.xor (x%1048576) (y%1048576) +
        1048576 * Int.xor (x/1048576) (y/1048576) := by
    have h := ZeroReturn.splitBits 20 (x%1048576) (y%1048576) (x/1048576) (y/1048576)
      (by omega) (by norm_num; omega) (by omega) (by norm_num; omega)
    norm_num only [show (2:ℤ)^20 = 1048576 by decide] at h
    rw [Int.emod_add_mul_ediv, Int.emod_add_mul_ediv] at h
    exact h
  have carry (x y z : ℤ) (hx : z % 1048576 = x % 1048576) :
      (Int.xor z (y+3145728) - Int.xor x y) % 2097152 =
        (z-x+1048576) % 2097152 := by
    rw [split20 z, split20 x, hx,
        show (y+3145728)%1048576 = y%1048576 by omega]
    have h := parity (z/1048576) ((y+3145728)/1048576)
    have h' := parity (x/1048576) (y/1048576)
    omega
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [BitVec.toNat_ofInt] at h0
    change (a p % 1099511627776).toNat = 17296261120 at h0
    rw [Nat.zero_add]
    change (a p - 0) % 2097152 = 1048576
    omega
  | one =>
    rw [BitVec.toNat_ofInt] at h1
    change (a (p+1) % 1099511627776).toNat = 2071986177 at h1
    rw [show 1+p = p+1 by omega]
    change (a (p+1) - 1) % 2097152 = 0
    omega
  | more n hn hn' =>
    have hz : a (n+1+p) % 1048576 = a (n+1) % 1048576 := by
      split at hn' <;> omega
    have hc := carry _ ((n:ℤ)+2) _ hz
    have hrec : a (n+2+p) =
        Int.xor (a (n+1+p)) ((n:ℤ)+2+3145728) - a (n+p) := by
      rw [show n+2+p = n+p+2 by omega, a,
          show n+p+1 = n+1+p by omega,
          show (↑(n+p):ℤ)+2 = n+2+3145728 by omega]
    rw [hrec, show a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n by rw [a]]
    split at hn <;> split at hn' <;> split <;> omega

/-- If the value changes by half the modulus, the adjusted index is
unchanged modulo twice the block length. -/
private theorem adjust (m : ℕ) (x y : ℤ) (hm : 3145728 < m)
    (h : (x-y) % 2097152 = 1048576) :
    (m+3*(x % 2097152).toNat) % 6291456 =
    ((m-3145728)+3*(y % 2097152).toNat) % 6291456 := by
  omega

private theorem keep (x y : ℤ) (h : (x-y) % 2097152 = 0)
    (hx : (x % 2097152).toNat = 0) : (y % 2097152).toNat = 0 := by
  omega

/-- The residue determined by a partial block is unchanged on adding P.
For phase zero the high bit selects which half of 2P can contain a zero. -/
theorem locate (n : ℕ)
    (hr : n%196608 ∈ ([0, 36, 33024, 36851, 49139, 86003, 98291, 98302, 99060, 135155, 147443, 171300, 184307, 196595, 196596, 196606] : List ℕ))
    (hz : a n % 1048576 = 0) :
    (n%3 = 0 → (n + 3*(a n % 2097152).toNat) % 6291456 ∈
      ([0, 36, 1179684, 1966068, 1966080, 2359332, 3375360, 3538980, 4161792, 5505012, 5505024, 5898228, 5898240, 6291444] : List ℕ)) ∧
    ((n%3 ≠ 0 ∧ (a n % 2097152).toNat = 0) →
      n%3145728 ∈ ([983038, 1572862, 2555902, 3145726] : List ℕ) ∨
      n%3145728 ∈ ([49139, 380915, 933875, 1413107, 1622003, 3145715] : List ℕ)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hb : n ≤ 3145728
    · by_cases hl : 55 ≤ n
      · have low : (BitVec.ofInt 40 (a n)).toNat % 1048576 = 0 := by
          rw [BitVec.toNat_ofInt]
          change (a n % 1099511627776).toNat % 1048576 = 0
          omega
        have mid : (BitVec.ofInt 40 (a n)).toNat % 2097152 = (a n % 2097152).toNat := by
          rw [BitVec.toNat_ofInt]
          change (a n % 1099511627776).toNat % 2097152 = _
          omega
        have h := (of_decide_eq_true ((sieve.2.2 n hl hb).2 low)) hr
        rw [mid] at h
        exact h
      · have short : ∀ r ∈ ([0, 36, 33024, 36851, 49139, 86003, 98291, 98302, 99060, 135155, 147443, 171300, 184307, 196595, 196596, 196606] : List ℕ),
            r < 55 → r = 0 ∨ r = 36 := by decide +kernel
        rw [Nat.mod_eq_of_lt (by omega : n < 196608)] at hr
        rcases short _ hr (by omega) with rfl | rfl <;> decide +kernel
    · have h := phase_shift 3145728 rfl sieve.1 sieve.2.1 (n-3145728)
      rw [show n-3145728+3145728 = n by omega] at h
      have hz' : a (n-3145728) % 1048576 = 0 := by split at h <;> omega
      have hi := ih (n-3145728) (by omega)
        (by rw [show (n-3145728)%196608 = n%196608 by omega]; exact hr) hz'
      constructor
      · intro he
        rw [if_pos (by omega)] at h
        rw [adjust n _ _ (by omega) h]
        exact hi.1 (by omega)
      · rintro ⟨he,hm⟩
        rw [if_neg (by omega)] at h
        rw [show n%3145728 = (n-3145728)%3145728 by omega]
        exact hi.2 ⟨by omega, keep _ _ h hm⟩

end XorRefined

namespace OMA.R_OeisA182510_conjecture1_R3_H2_R1

open OeisA182510

/-- Phase zero. The high bit distinguishes the two half-periods. -/
def H1 : Prop :=
  ∀ n : ℕ, 3145728 < n → n%6291456 ∈
    ([0, 36, 1179684, 1966068, 1966080, 2359332, 3375360, 3538980,
      4161792, 5505012, 5505024, 5898228, 5898240, 6291444] : List ℕ) → a n ≠ 0

/-- Phase one. Each residue is two places before a multiple of 196608. -/
def H2 : Prop :=
  ∀ n : ℕ, 3145728 < n → n%3145728 ∈
    ([983038, 1572862, 2555902, 3145726] : List ℕ) → a n ≠ 0

/-- Phase two. Each residue is thirteen places before a multiple of 12288. -/
def H3 : Prop :=
  ∀ n : ℕ, 3145728 < n → n%3145728 ∈
    ([49139, 380915, 933875, 1413107, 1622003, 3145715] : List ℕ) → a n ≠ 0

set_option maxRecDepth 4096 in
theorem main : H1 → H2 → H3 → OMA.R_OeisA182510_conjecture1_R3.H2 := by
  intro h1 h2 h3
  let rs : List ℕ :=
    [0, 6, 11, 23, 36, 42, 48, 54, 33024, 33030,
     36851, 36863, 36875, 36887, 49139, 49151, 49163, 49175, 86003, 86015,
     86027, 86039, 98291, 98302, 98303, 98315, 98327, 99060, 99066, 135155,
     135167, 135179, 135191, 147443, 147455, 147467, 147479, 171300, 171306, 171312,
     171318, 184307, 184319, 184331, 184343, 196595, 196596, 196602, 196606, 196607]
  change ∀ n : ℕ, 55 ≤ n → n % 196608 ∈ rs → a n ≠ 0
  have cover : ∀ r ∈ rs,
      r ∈ ([0, 36, 33024, 36851, 49139, 86003, 98291, 98302, 99060, 135155, 147443, 171300, 184307, 196595, 196596, 196606] : List ℕ) ∨
      ((r + 196602) % 196608 ∈ rs ∧
        (r + 196602) % 96 ∈ ([0,36,42,48,84] : List ℕ)) ∨
      ((r + 196596) % 196608 ∈ rs ∧
        (r + 196596) % 96 ∈ ([11,83,95] : List ℕ)) := by
    unfold rs
    decide +kernel
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hr hz
    by_cases hs : n ≤ 3145728
    · exact (XorRefined.sieve.2.2 n hn hs).1 hz
    rcases cover _ hr with h | ⟨hm,hk⟩ | ⟨hm,hk⟩
    · have loc := XorRefined.locate n h (by rw [hz]; decide)
      rw [hz] at loc
      by_cases hzero : n%3 = 0
      · have hres := loc.1 hzero
        rw [show n + 3*((0:ℤ)%2097152).toNat = n by omega] at hres
        exact h1 n (by omega) hres hz
      · rcases loc.2 ⟨hzero, by decide⟩ with hres | hres
        · exact h2 n (by omega) hres hz
        · exact h3 n (by omega) hres hz
    · rw [show (n%196608+196602)%196608 = (n-6)%196608 by omega] at hm
      rw [show (n%196608+196602)%96 = (n-6)%96 by omega] at hk
      have z := (ZeroReturn.previous (n-6)).1 hk
      rw [show n-6+6 = n by omega] at z
      exact ih (n-6) (by omega) (by omega) hm (z hz)
    · rw [show (n%196608+196596)%196608 = (n-12)%196608 by omega] at hm
      rw [show (n%196608+196596)%96 = (n-12)%96 by omega] at hk
      have z := (ZeroReturn.previous (n-12)).2 hk
      rw [show n-12+12 = n by omega] at z
      exact ih (n-12) (by omega) (by omega) hm (z hz)

end OMA.R_OeisA182510_conjecture1_R3_H2_R1
