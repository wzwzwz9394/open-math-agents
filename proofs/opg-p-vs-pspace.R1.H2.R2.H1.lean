import OMAReductions.R_opg_p_vs_pspace_R1_H2_R2

/-!
# Polynomial-Time Deinterleaving Referee (`opg-p-vs-pspace.R1.H2.R2.H1`)

Proves `OMA.R_opg_p_vs_pspace_R1_H2_R2.H1`: for every polynomial-time `W : ℕ → Bool`,
there exists a polynomial-time `V : ℕ → Bool` such that on any interleaved bit string
of equal-length lists `u, t`, `V (Nat.pair x (bitsVal (interleave u t))) = W (Nat.pair x (bitsVal t))`.

Construction:
* Define `deinterleave : ℕ → ℕ` keeping the even bit positions `0, 2, 4, …`, and
  `g n := let (x, r) := Nat.unpair n; Nat.pair x (deinterleave r)`.
* Prove a general polynomial-time composition lemma `tmComp` for `Turing.TM2ComputableInPolyTime`
  over a finite intermediate alphabet (bounding intermediate output length via `maxPushes`).
* Build an explicit 10-stack `FinTM2` computing `g` in `O(|encodeNat n|^2)` steps using
  LSB-first binary stacks: binary square root (computing `(s, n - s^2)` directly),
  `Nat.unpair`, even-bit extraction, `Nat.pair` (via Horner multiplication), and trailing-zero stripping.
* Take `V := W ∘ g`.
-/

open Computability Turing Turing.TM2 Turing.TM2.Stmt StateTransition

namespace OMA.P_opg_p_vs_pspace_R1_H2_R2_H1

/-! ### Part 1: Pure arithmetic and binary encoding lemmas -/

/-- Extract the bits at even positions `0, 2, 4, …` of `n`. -/
def deinterleave : ℕ → ℕ
  | n => if n = 0 then 0 else n % 2 + 2 * deinterleave (n / 4)
decreasing_by omega

lemma deinterleave_zero : deinterleave 0 = 0 := by simp [deinterleave]

lemma deinterleave_step (n : ℕ) :
    deinterleave n = n % 2 + 2 * deinterleave (n / 4) := by
  by_cases h : n = 0
  · subst h; simp [deinterleave_zero]
  · conv_lhs => rw [deinterleave]
    simp [h]

lemma deinterleave_le (n : ℕ) : deinterleave n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [deinterleave_step]
    by_cases h : n < 4
    · have hd : n / 4 = 0 := Nat.div_eq_of_lt h
      rw [hd, deinterleave_zero]; omega
    · have := ih (n / 4) (by omega)
      omega

lemma deinterleave_add_pow4 (m q r : ℕ) (hr : r < 4 ^ m) :
    deinterleave (q * 4 ^ m + r) = deinterleave q * 2 ^ m + deinterleave r := by
  induction m generalizing r with
  | zero =>
    simp only [pow_zero] at hr ⊢
    have : r = 0 := by omega
    subst this; simp [deinterleave_zero]
  | succ m ih =>
    have h4 : 4 ^ (m + 1) = 4 * 4 ^ m := by ring
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    rw [deinterleave_step (q * 4 ^ (m + 1) + r), deinterleave_step r, h4, h2]
    have hmod : (q * (4 * 4 ^ m) + r) % 2 = r % 2 := by
      have : q * (4 * 4 ^ m) = 2 * (2 * q * 4 ^ m) := by ring
      rw [this]; omega
    have hdiv : (q * (4 * 4 ^ m) + r) / 4 = q * 4 ^ m + r / 4 := by
      have : q * (4 * 4 ^ m) = 4 * (q * 4 ^ m) := by ring
      rw [this, Nat.mul_add_div (by omega)]
    rw [hmod, hdiv, ih (r / 4) (by rw [h4] at hr; omega)]
    ring

lemma bitsVal_lt_pow (t : List Bool) : OMA.S_opg_p_vs_pspace.bitsVal t < 2 ^ t.length := by
  induction t with
  | nil => simp [OMA.S_opg_p_vs_pspace.bitsVal]
  | cons b bs ih =>
    simp only [OMA.S_opg_p_vs_pspace.bitsVal, List.length_cons, pow_succ]
    split <;> omega

lemma deinterleave_bitsVal (u t : List Bool) (h : u.length = t.length) :
    deinterleave (OMA.S_opg_p_vs_pspace.bitsVal (List.zipWith (fun a b => [a, b]) u t).flatten) =
      OMA.S_opg_p_vs_pspace.bitsVal t := by
  induction u generalizing t with
  | nil =>
    cases t with
    | nil => simp [deinterleave_zero, OMA.S_opg_p_vs_pspace.bitsVal]
    | cons _ _ => simp at h
  | cons a u' ih =>
    cases t with
    | nil => simp at h
    | cons b t' =>
      have h' : u'.length = t'.length := by simpa using h
      simp only [List.zipWith_cons_cons, List.flatten_cons, List.cons_append, List.nil_append]
      set zs := (List.zipWith (fun a b => [a, b]) u' t').flatten
      have hzlen : zs.length = 2 * t'.length := by
        simp only [zs]
        clear zs ih h
        induction u' generalizing t' with
        | nil => cases t' <;> simp at h' ⊢
        | cons x xs ihx =>
          cases t' with
          | nil => simp at h'
          | cons y ys =>
            have hy := ihx ys (by simpa using h')
            simp only [List.zipWith_cons_cons, List.flatten_cons, List.cons_append,
              List.nil_append, List.length_cons, hy]
            omega
      have hr : OMA.S_opg_p_vs_pspace.bitsVal zs < 4 ^ t'.length := by
        have hlt := bitsVal_lt_pow zs
        rw [hzlen, pow_mul] at hlt
        simpa using hlt
      have hbv : OMA.S_opg_p_vs_pspace.bitsVal (a :: b :: zs) =
          (2 * a.toNat + b.toNat) * 4 ^ t'.length + OMA.S_opg_p_vs_pspace.bitsVal zs := by
        simp only [OMA.S_opg_p_vs_pspace.bitsVal, List.length_cons, hzlen]
        have hp : 2 ^ (2 * t'.length) = 4 ^ t'.length := by rw [pow_mul]; norm_num
        have hp1 : 2 ^ (2 * t'.length + 1) = 2 * 4 ^ t'.length := by rw [pow_succ, hp]; ring
        rw [hp, hp1]
        cases a <;> cases b <;> simp <;> ring
      rw [hbv, deinterleave_add_pow4 t'.length (2 * a.toNat + b.toNat) _ hr, ih t' h']
      have hd : deinterleave (2 * a.toNat + b.toNat) = b.toNat := by
        cases a <;> cases b <;> (rw [deinterleave_step]; simp [deinterleave_zero])
      rw [hd]
      simp only [OMA.S_opg_p_vs_pspace.bitsVal]
      cases b <;> simp <;> ring

/-- The pure preprocessing map computed by our polynomial-time TM2. -/
def gFun (n : ℕ) : ℕ :=
  Nat.pair (Nat.unpair n).1 (deinterleave (Nat.unpair n).2)

lemma gFun_pair_interleave (x : ℕ) (u t : List Bool) (h : u.length = t.length) :
    gFun (Nat.pair x (OMA.S_opg_p_vs_pspace.bitsVal
      (List.zipWith (fun a b => [a, b]) u t).flatten)) =
    Nat.pair x (OMA.S_opg_p_vs_pspace.bitsVal t) := by
  simp only [gFun, Nat.unpair_pair, deinterleave_bitsVal u t h]

/-- Value of an LSB-first bit list (allowing trailing `false`s). -/
def val : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * val bs

@[simp] lemma val_nil : val [] = 0 := rfl
@[simp] lemma val_cons (b : Bool) (bs : List Bool) : val (b :: bs) = b.toNat + 2 * val bs := rfl

lemma val_append (l₁ l₂ : List Bool) : val (l₁ ++ l₂) = val l₁ + 2 ^ l₁.length * val l₂ := by
  induction l₁ with
  | nil => simp
  | cons b bs ih =>
    simp only [List.cons_append, val_cons, ih, List.length_cons, pow_succ]
    ring

lemma val_append_false (l : List Bool) : val (l ++ [false]) = val l := by
  simp [val_append]

lemma val_lt_pow (l : List Bool) : val l < 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    simp only [val_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

lemma val_encodePosNum (p : PosNum) : val (encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => simp [encodePosNum]
  | bit0 p ih =>
    rw [encodePosNum, val_cons, ih, PosNum.cast_bit0]
    simp; omega
  | bit1 p ih =>
    rw [encodePosNum, val_cons, ih, PosNum.cast_bit1]
    simp; omega

lemma val_encodeNat (n : ℕ) : val (encodeNat n) = n := by
  rw [show encodeNat n = encodeNum (Num.ofNat' n) from rfl]
  cases hn : (Num.ofNat' n) with
  | zero =>
    have : n = 0 := by
      have := congrArg (fun x : Num => (x : ℕ)) hn
      simpa using this
    subst this; rfl
  | pos p =>
    have : n = (p : ℕ) := by
      have := congrArg (fun x : Num => (x : ℕ)) hn
      simpa using this
    subst this
    exact val_encodePosNum p

/-- Drop leading `false` bits from an MSB-first bit list. -/
def dropLeadingFalse : List Bool → List Bool
  | false :: bs => dropLeadingFalse bs
  | l => l

lemma dropLeadingFalse_length_le (l : List Bool) : (dropLeadingFalse l).length ≤ l.length := by
  induction l with
  | nil => simp [dropLeadingFalse]
  | cons b bs ih =>
    cases b with
    | false => simpa [dropLeadingFalse] using le_trans ih (Nat.le_succ _)
    | true => simp [dropLeadingFalse]

lemma val_dropLeadingFalse_reverse (l : List Bool) :
    val (dropLeadingFalse l).reverse = val l.reverse := by
  induction l with
  | nil => simp [dropLeadingFalse]
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [dropLeadingFalse, List.reverse_cons, val_append_false, ih]
    | true =>
      simp [dropLeadingFalse]

lemma head_true_reverse_encodePosNum (p : PosNum) :
    ∀ b bs, (encodePosNum p).reverse = b :: bs → b = true := by
  induction p with
  | one => intro b bs h; simp [encodePosNum] at h; exact h.1
  | bit0 p ih =>
    intro b bs h
    simp only [encodePosNum, List.reverse_cons] at h
    cases hr : (encodePosNum p).reverse with
    | nil =>
      have := congrArg List.length hr
      simp only [List.length_reverse, List.length_nil] at this
      exact absurd (List.eq_nil_of_length_eq_zero this) (encodePosNum_nonempty p)
    | cons h0 t0 =>
      rw [hr] at h
      simp only [List.cons_append, List.cons.injEq] at h
      rw [← h.1]; exact ih h0 t0 hr
  | bit1 p ih =>
    intro b bs h
    simp only [encodePosNum, List.reverse_cons] at h
    cases hr : (encodePosNum p).reverse with
    | nil =>
      have := congrArg List.length hr
      simp only [List.length_reverse, List.length_nil] at this
      exact absurd (List.eq_nil_of_length_eq_zero this) (encodePosNum_nonempty p)
    | cons h0 t0 =>
      rw [hr] at h
      simp only [List.cons_append, List.cons.injEq] at h
      rw [← h.1]; exact ih h0 t0 hr

lemma head_true_reverse_encodeNat (n : ℕ) :
    ∀ b bs, (encodeNat n).reverse = b :: bs → b = true := by
  rw [show encodeNat n = encodeNum (Num.ofNat' n) from rfl]
  cases Num.ofNat' n with
  | zero => intro b bs h; simp [encodeNum] at h
  | pos p => exact head_true_reverse_encodePosNum p

lemma val_inj_ntf : ∀ (m₁ m₂ : List Bool),
    (∀ b bs, m₁ = b :: bs → b = true) →
    (∀ b bs, m₂ = b :: bs → b = true) →
    val m₁.reverse = val m₂.reverse → m₁ = m₂ := by
  intro m₁
  induction m₁ using List.reverseRecOn with
  | nil =>
    intro m₂ _ hm₂ hv
    cases m₂ with
    | nil => rfl
    | cons b bs =>
      have hb : b = true := hm₂ b bs rfl
      subst hb
      have hpos : 0 < val (true :: bs).reverse := by
        simp only [List.reverse_cons, val_append, val_cons, val_nil, List.length_reverse, Bool.toNat_true]
        have := Nat.two_pow_pos bs.length
        omega
      simp only [List.reverse_nil, val_nil] at hv
      omega
  | append_singleton xs x ih =>
    intro m₂ hm₁ hm₂ hv
    have hx_rev : (xs ++ [x]).reverse = x :: xs.reverse := by simp
    cases m₂ using List.reverseRecOn with
    | nil =>
      cases xs with
      | nil =>
        have : x = true := hm₁ x [] rfl
        subst this; simp at hv
      | cons b bs =>
        have hb : b = true := hm₁ b (bs ++ [x]) rfl
        subst hb
        have hpos : 0 < val (true :: (bs ++ [x])).reverse := by
          simp only [List.reverse_cons, val_append, val_cons, val_nil, List.length_reverse, Bool.toNat_true]
          have := Nat.two_pow_pos (bs ++ [x]).length
          omega
        have hv0 : val (true :: (bs ++ [x])).reverse = 0 := by simpa [hx_rev] using hv
        omega
    | append_singleton ys y _ =>
      have hy_rev : (ys ++ [y]).reverse = y :: ys.reverse := by simp
      rw [hx_rev, hy_rev, val_cons, val_cons] at hv
      have hxy : x = y := by cases x <;> cases y <;> simp at hv ⊢ <;> omega
      subst hxy
      have hval' : val xs.reverse = val ys.reverse := by omega
      have hxs : ∀ b bs, xs = b :: bs → b = true := by
        intro b bs h; exact hm₁ b (bs ++ [x]) (by simp [h])
      have hys : ∀ b bs, ys = b :: bs → b = true := by
        intro b bs h; exact hm₂ b (bs ++ [x]) (by simp [h])
      exact congrArg (· ++ [x]) (ih ys hxs hys hval')

lemma encodeNat_val_of_dropLeadingFalse (l : List Bool) :
    encodeNat (val (dropLeadingFalse l).reverse) = (dropLeadingFalse l).reverse := by
  have hd : ∀ b bs, dropLeadingFalse l = b :: bs → b = true := by
    induction l with
    | nil => intro b bs heq; simp [dropLeadingFalse] at heq
    | cons b bs ih =>
      cases b with
      | false => simpa [dropLeadingFalse] using ih
      | true => intro b' bs' heq; simp [dropLeadingFalse] at heq; exact heq.1
  have hrev := val_inj_ntf (encodeNat (val (dropLeadingFalse l).reverse)).reverse
    (dropLeadingFalse l) (head_true_reverse_encodeNat _) hd
    (by simp [val_encodeNat])
  have := congrArg List.reverse hrev
  simpa using this

lemma encodeNat_val_eq_strip (l : List Bool) :
    encodeNat (val l) = (dropLeadingFalse l.reverse).reverse := by
  have := encodeNat_val_of_dropLeadingFalse l.reverse
  rwa [val_dropLeadingFalse_reverse, List.reverse_reverse] at this

def deintList : List Bool → List Bool
  | [] => []
  | [b] => [b]
  | b₀ :: _ :: rest => b₀ :: deintList rest

lemma deintList_length_le (l : List Bool) : (deintList l).length ≤ l.length := by
  induction l using deintList.induct with
  | case1 => simp [deintList]
  | case2 b => simp [deintList]
  | case3 b₀ b₁ rest ih =>
    simp only [deintList, List.length_cons]; omega

lemma val_deintList (l : List Bool) : val (deintList l) = deinterleave (val l) := by
  induction l using deintList.induct with
  | case1 => simp [deintList, deinterleave_zero]
  | case2 b =>
    simp only [deintList, val_cons, val_nil]
    cases b <;> (rw [deinterleave_step]; simp [deinterleave_zero])
  | case3 b₀ b₁ rest ih =>
    simp only [deintList, val_cons, ih]
    rw [deinterleave_step (b₀.toNat + 2 * (b₁.toNat + 2 * val rest))]
    have hmod : (b₀.toNat + 2 * (b₁.toNat + 2 * val rest)) % 2 = b₀.toNat := by
      cases b₀ <;> cases b₁ <;> simp [Bool.toNat_false, Bool.toNat_true] <;> omega
    have hdiv : (b₀.toNat + 2 * (b₁.toNat + 2 * val rest)) / 4 = val rest := by
      cases b₀ <;> cases b₁ <;> simp [Bool.toNat_false, Bool.toNat_true] <;> omega
    rw [hmod, hdiv]

/-- Horner multiplication over an MSB-first bit list `bs`. -/
def mulHorner (a : ℕ) : List Bool → ℕ → ℕ
  | [], acc => acc
  | b :: bs, acc => mulHorner a bs (2 * acc + if b then a else 0)

lemma mulHorner_eq (a : ℕ) (bs : List Bool) (acc : ℕ) :
    mulHorner a bs acc = acc * 2 ^ bs.length + a * val bs.reverse := by
  induction bs generalizing acc with
  | nil => simp [mulHorner]
  | cons b bs ih =>
    simp only [mulHorner, ih, List.length_cons, List.reverse_cons, val_append,
      val_cons, val_nil, List.length_reverse, pow_succ]
    cases b <;> simp <;> ring

/-- Binary square root step over an even-length MSB-first bit list. -/
def sqrtPairs : List Bool → ℕ × ℕ → ℕ × ℕ
  | [], qr => qr
  | b₁ :: b₀ :: rest, (q, r) =>
    let r' := 4 * r + 2 * b₁.toNat + b₀.toNat
    let t := 4 * q + 1
    if r' < t then sqrtPairs rest (2 * q, r') else sqrtPairs rest (2 * q + 1, r' - t)
  | [_], qr => qr

lemma sqrtPairs_spec : ∀ (bs : List Bool) (q r m : ℕ),
    bs.length % 2 = 0 → r = m - q * q → q * q ≤ m → m < (q + 1) * (q + 1) →
    sqrtPairs bs (q, r) =
      (Nat.sqrt (m * 2 ^ bs.length + val bs.reverse),
       (m * 2 ^ bs.length + val bs.reverse) -
         Nat.sqrt (m * 2 ^ bs.length + val bs.reverse) *
           Nat.sqrt (m * 2 ^ bs.length + val bs.reverse)) := by
  intro bs
  induction hn : bs.length using Nat.strongRecOn generalizing bs with
  | ind n ih =>
    intro q r m hev hr hlo hhi
    match bs with
    | [] =>
      have hn0 : n = 0 := hn.symm
      subst hn0
      have hsq : Nat.sqrt m = q :=
        le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr hhi)) (Nat.le_sqrt.mpr hlo)
      simp [sqrtPairs, hsq, hr]
    | [_] => simp [← hn] at hev
    | b₁ :: b₀ :: rest =>
      have hev' : rest.length % 2 = 0 := by simp [← hn] at hev; omega
      have hlt_len : rest.length < n := by simp at hn; omega
      set m' := 4 * m + 2 * b₁.toNat + b₀.toNat
      have htot : m * 2 ^ n + val (b₁ :: b₀ :: rest).reverse =
          m' * 2 ^ rest.length + val rest.reverse := by
        rw [← hn]
        simp only [List.length_cons, List.length_nil, List.reverse_cons, val_append, val_cons, val_nil,
          List.length_reverse, List.length_append, pow_zero, pow_succ, m']
        ring
      rw [htot]
      simp only [sqrtPairs]
      have hr' : 4 * r + 2 * b₁.toNat + b₀.toNat = m' - (2 * q) * (2 * q) := by
        have hadd : r + q * q = m := by omega
        have : 4 * r + 2 * b₁.toNat + b₀.toNat + (2 * q) * (2 * q) = m' := by
          calc 4 * r + 2 * b₁.toNat + b₀.toNat + (2 * q) * (2 * q)
              = 4 * (r + q * q) + 2 * b₁.toNat + b₀.toNat := by ring
            _ = 4 * m + 2 * b₁.toNat + b₀.toNat := by rw [hadd]
        omega
      have hm'_def : m' = 4 * m + 2 * b₁.toNat + b₀.toNat := rfl
      have hm'_lo : (2 * q) * (2 * q) ≤ m' := by rw [hm'_def]; nlinarith
      have hm'_hi : m' < (2 * q + 2) * (2 * q + 2) := by
        have hb1 : b₁.toNat ≤ 1 := by cases b₁ <;> decide
        have hb0 : b₀.toNat ≤ 1 := by cases b₀ <;> decide
        rw [hm'_def]; nlinarith
      split_ifs with hlt
      · have hsq1 : (2 * q + 1) * (2 * q + 1) = (2 * q) * (2 * q) + (4 * q + 1) := by ring
        exact ih rest.length hlt_len rest rfl (2 * q) (4 * r + 2 * b₁.toNat + b₀.toNat) m'
          hev' hr' hm'_lo (by omega)
      · have hge : 4 * q + 1 ≤ 4 * r + 2 * b₁.toNat + b₀.toNat := by omega
        have hsq1 : (2 * q + 1) * (2 * q + 1) = (2 * q) * (2 * q) + (4 * q + 1) := by ring
        have hm'_lo' : (2 * q + 1) * (2 * q + 1) ≤ m' := by omega
        have hr'' : 4 * r + 2 * b₁.toNat + b₀.toNat - (4 * q + 1) =
            m' - (2 * q + 1) * (2 * q + 1) := by omega
        exact ih rest.length hlt_len rest rfl (2 * q + 1) _ m' hev' hr'' hm'_lo' hm'_hi

/-! ### Part 2: General polynomial-time composition of `FinTM2` machines -/

/-- Upper bound on the number of `push` operations executed on any single path of `q`. -/
def maxPushes {K : Type} {Γ : K → Type} {Λ σ : Type} : Stmt Γ Λ σ → ℕ
  | push _ _ q => maxPushes q + 1
  | peek _ _ q => maxPushes q
  | pop _ _ q => maxPushes q
  | load _ q => maxPushes q
  | branch _ q₁ q₂ => max (maxPushes q₁) (maxPushes q₂)
  | goto _ => 0
  | halt => 0

lemma stepAux_len_le {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((stepAux q v S).stk k).length ≤ (S k).length + maxPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
    have h := ih v (Function.update S k' (f v :: S k'))
    simp only [stepAux, maxPushes] at h ⊢
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_cons] at h; omega
    · simp only [Function.update_of_ne hk] at h; omega
  | peek k' f q ih => exact ih (f v (S k').head?) S
  | pop k' f q ih =>
    have h := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    simp only [stepAux, maxPushes] at h ⊢
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self] at h
      have ht : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
      omega
    · simp only [Function.update_of_ne hk] at h; omega
  | load f q ih => exact ih (f v) S
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [stepAux, maxPushes]
    cases p v
    · exact le_trans (ih₂ v S) (by omega)
    · exact le_trans (ih₁ v S) (by omega)
  | goto _ => simp [stepAux, maxPushes]
  | halt => simp [stepAux, maxPushes]

def tmMaxPush (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup (fun l : tm.Λ => maxPushes (tm.m l))

lemma step_len_le (tm : FinTM2) (c c' : tm.Cfg) (h : tm.step c = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + tmMaxPush tm := by
  letI := tm.kDecidableEq
  cases c with
  | mk l v S =>
    cases l with
    | none => simp [FinTM2.step, TM2.step] at h
    | some l₀ =>
      simp only [FinTM2.step, TM2.step] at h
      have heq : stepAux (tm.m l₀) v S = c' := Option.some.inj h
      subst heq
      have h1 := stepAux_len_le (tm.m l₀) v S k
      have h2 : maxPushes (tm.m l₀) ≤ tmMaxPush tm := by
        unfold tmMaxPush
        letI := tm.ΛFin
        exact Finset.le_sup (f := fun l : tm.Λ => maxPushes (tm.m l)) (Finset.mem_univ l₀)
      exact le_trans h1 (Nat.add_le_add_left h2 _)

lemma evals_len_le (tm : FinTM2) (s : ℕ) (c c' : tm.Cfg)
    (h : (flip bind tm.step)^[s] (some c) = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + s * tmMaxPush tm := by
  induction s generalizing c with
  | zero => simp at h; subst h; simp
  | succ s ih =>
    rw [Function.iterate_succ_apply] at h
    have hb : flip bind tm.step (some c) = tm.step c := rfl
    rw [hb] at h
    cases hs : tm.step c with
    | none =>
      rw [hs] at h
      have : ∀ t, (flip bind tm.step)^[t] none = none := by
        intro t; induction t with | zero => rfl | succ t iht => rw [Function.iterate_succ_apply]; exact iht
      rw [this s] at h; cases h
    | some c₁ =>
      rw [hs] at h
      have h1 := step_len_le tm c c₁ hs k
      have h2 := ih c₁ h
      calc (c'.stk k).length ≤ (c₁.stk k).length + s * tmMaxPush tm := h2
        _ ≤ (c.stk k).length + tmMaxPush tm + s * tmMaxPush tm := by omega
        _ = (c.stk k).length + (s + 1) * tmMaxPush tm := by ring

lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [Polynomial.eval_add]; exact Nat.add_le_add ihp ihq
  | monomial n c => simp only [Polynomial.eval_monomial]; exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

section Comp

variable {α β γ αΓ βΓ γΓ : Type}
variable {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
variable {f₁ : α → β} {f₂ : β → γ}

abbrev compK (tm₁ tm₂ : FinTM2) : Type := tm₁.K ⊕ tm₂.K ⊕ Unit
abbrev compΛ (tm₁ tm₂ : FinTM2) := tm₁.Λ ⊕ tm₂.Λ ⊕ Fin 2
abbrev compσ (tm₁ tm₂ : FinTM2) (βΓ : Type) := (tm₁.σ × tm₂.σ) × Option βΓ

abbrev compΓ (tm₁ tm₂ : FinTM2) (βΓ : Type) : compK tm₁ tm₂ → Type
  | Sum.inl k => tm₁.Γ k
  | Sum.inr (Sum.inl k) => tm₂.Γ k
  | Sum.inr (Sum.inr ()) => βΓ

def liftStmt₁ (tm₁ tm₂ : FinTM2) (βΓ : Type) :
    Stmt tm₁.Γ tm₁.Λ tm₁.σ → Stmt (compΓ tm₁ tm₂ βΓ) (compΛ tm₁ tm₂) (compσ tm₁ tm₂ βΓ)
  | push k f q => push (Sum.inl k) (fun v => f v.1.1) (liftStmt₁ tm₁ tm₂ βΓ q)
  | peek k f q => peek (Sum.inl k) (fun v o => ((f v.1.1 o, v.1.2), v.2)) (liftStmt₁ tm₁ tm₂ βΓ q)
  | pop k f q => pop (Sum.inl k) (fun v o => ((f v.1.1 o, v.1.2), v.2)) (liftStmt₁ tm₁ tm₂ βΓ q)
  | load f q => load (fun v => ((f v.1.1, v.1.2), v.2)) (liftStmt₁ tm₁ tm₂ βΓ q)
  | branch p q₁ q₂ => branch (fun v => p v.1.1) (liftStmt₁ tm₁ tm₂ βΓ q₁) (liftStmt₁ tm₁ tm₂ βΓ q₂)
  | goto l => goto (fun v => Sum.inl (l v.1.1))
  | halt => goto (fun _ => Sum.inr (Sum.inr 0))

def liftStmt₂ (tm₁ tm₂ : FinTM2) (βΓ : Type) :
    Stmt tm₂.Γ tm₂.Λ tm₂.σ → Stmt (compΓ tm₁ tm₂ βΓ) (compΛ tm₁ tm₂) (compσ tm₁ tm₂ βΓ)
  | push k f q => push (Sum.inr (Sum.inl k)) (fun v => f v.1.2) (liftStmt₂ tm₁ tm₂ βΓ q)
  | peek k f q => peek (Sum.inr (Sum.inl k)) (fun v o => ((v.1.1, f v.1.2 o), v.2)) (liftStmt₂ tm₁ tm₂ βΓ q)
  | pop k f q => pop (Sum.inr (Sum.inl k)) (fun v o => ((v.1.1, f v.1.2 o), v.2)) (liftStmt₂ tm₁ tm₂ βΓ q)
  | load f q => load (fun v => ((v.1.1, f v.1.2), v.2)) (liftStmt₂ tm₁ tm₂ βΓ q)
  | branch p q₁ q₂ => branch (fun v => p v.1.2) (liftStmt₂ tm₁ tm₂ βΓ q₁) (liftStmt₂ tm₁ tm₂ βΓ q₂)
  | goto l => goto (fun v => Sum.inr (Sum.inl (l v.1.2)))
  | halt => halt

def compStk (tm₁ tm₂ : FinTM2) (βΓ : Type) (S₁ : ∀ k, List (tm₁.Γ k))
    (S₂ : ∀ k, List (tm₂.Γ k)) (tmp : List βΓ) : ∀ k : compK tm₁ tm₂, List (compΓ tm₁ tm₂ βΓ k)
  | Sum.inl k => S₁ k
  | Sum.inr (Sum.inl k) => S₂ k
  | Sum.inr (Sum.inr ()) => tmp

def compTMDec (tm₁ tm₂ : FinTM2) : DecidableEq (compK tm₁ tm₂) :=
  letI := tm₁.kDecidableEq; letI := tm₂.kDecidableEq
  inferInstanceAs (DecidableEq (tm₁.K ⊕ tm₂.K ⊕ Unit))

lemma comp_upd_inl (tm₁ tm₂ : FinTM2) (βΓ : Type) (S₁ : ∀ k, List (tm₁.Γ k))
    (S₂ : ∀ k, List (tm₂.Γ k)) (tmp : List βΓ) (k : tm₁.K) (v : List (tm₁.Γ k)) :
    @Function.update (compK tm₁ tm₂) (fun x => List (compΓ tm₁ tm₂ βΓ x)) (compTMDec tm₁ tm₂)
      (compStk tm₁ tm₂ βΓ S₁ S₂ tmp) (Sum.inl k) v =
    compStk tm₁ tm₂ βΓ (@Function.update tm₁.K (fun x => List (tm₁.Γ x)) tm₁.kDecidableEq S₁ k v) S₂ tmp := by
  funext x
  cases x with
  | inl k' =>
    dsimp only [Function.update, compStk]
    by_cases hk : k' = k
    · subst hk; simp only [dif_pos]
    · have hne : (Sum.inl k' : compK tm₁ tm₂) ≠ Sum.inl k := fun e => hk (Sum.inl.inj e)
      simp only [dif_neg hk, dif_neg hne]
  | inr x' =>
    cases x' with
    | inl k' =>
      dsimp only [Function.update, compStk]
      exact dif_neg (show (Sum.inr (Sum.inl k') : compK tm₁ tm₂) ≠ Sum.inl k from fun e => nomatch e)
    | inr u =>
      cases u; dsimp only [Function.update, compStk]
      exact dif_neg (show (Sum.inr (Sum.inr ()) : compK tm₁ tm₂) ≠ Sum.inl k from fun e => nomatch e)

lemma comp_upd_inr_inl (tm₁ tm₂ : FinTM2) (βΓ : Type) (S₁ : ∀ k, List (tm₁.Γ k))
    (S₂ : ∀ k, List (tm₂.Γ k)) (tmp : List βΓ) (k : tm₂.K) (v : List (tm₂.Γ k)) :
    @Function.update (compK tm₁ tm₂) (fun x => List (compΓ tm₁ tm₂ βΓ x)) (compTMDec tm₁ tm₂)
      (compStk tm₁ tm₂ βΓ S₁ S₂ tmp) (Sum.inr (Sum.inl k)) v =
    compStk tm₁ tm₂ βΓ S₁ (@Function.update tm₂.K (fun x => List (tm₂.Γ x)) tm₂.kDecidableEq S₂ k v) tmp := by
  funext x
  cases x with
  | inl k' =>
    dsimp only [Function.update, compStk]
    exact dif_neg (show (Sum.inl k' : compK tm₁ tm₂) ≠ Sum.inr (Sum.inl k) from fun e => nomatch e)
  | inr x' =>
    cases x' with
    | inl k' =>
      dsimp only [Function.update, compStk]
      by_cases hk : k' = k
      · subst hk; simp only [dif_pos]
      · have hne : (Sum.inr (Sum.inl k') : compK tm₁ tm₂) ≠ Sum.inr (Sum.inl k) :=
          fun e => hk (Sum.inl.inj (Sum.inr.inj e))
        simp only [dif_neg hk, dif_neg hne]
    | inr u =>
      cases u; dsimp only [Function.update, compStk]
      exact dif_neg (show (Sum.inr (Sum.inr ()) : compK tm₁ tm₂) ≠ Sum.inr (Sum.inl k) from fun e => nomatch e)

lemma comp_upd_inr_inr (tm₁ tm₂ : FinTM2) (βΓ : Type) (S₁ : ∀ k, List (tm₁.Γ k))
    (S₂ : ∀ k, List (tm₂.Γ k)) (tmp : List βΓ) (v : List βΓ) :
    @Function.update (compK tm₁ tm₂) (fun x => List (compΓ tm₁ tm₂ βΓ x)) (compTMDec tm₁ tm₂)
      (compStk tm₁ tm₂ βΓ S₁ S₂ tmp) (Sum.inr (Sum.inr ())) v =
    compStk tm₁ tm₂ βΓ S₁ S₂ v := by
  funext x
  cases x with
  | inl k' =>
    dsimp only [Function.update, compStk]
    exact dif_neg (show (Sum.inl k' : compK tm₁ tm₂) ≠ Sum.inr (Sum.inr ()) from fun e => nomatch e)
  | inr x' =>
    cases x' with
    | inl k' =>
      dsimp only [Function.update, compStk]
      exact dif_neg (show (Sum.inr (Sum.inl k') : compK tm₁ tm₂) ≠ Sum.inr (Sum.inr ()) from fun e => nomatch e)
    | inr u =>
      cases u; dsimp only [Function.update, compStk]
      simp only [dif_pos]

def compTM [Fintype βΓ] [Inhabited βΓ]
    (h₁ : TM2ComputableInPolyTime ea eb f₁) (h₂ : TM2ComputableInPolyTime eb ec f₂) : FinTM2 where
  K := compK h₁.tm h₂.tm
  kDecidableEq := compTMDec h₁.tm h₂.tm
  kFin := by
    letI := h₁.tm.kFin; letI := h₂.tm.kFin
    unfold compK; infer_instance
  k₀ := Sum.inl h₁.tm.k₀
  k₁ := Sum.inr (Sum.inl h₂.tm.k₁)
  Γ := compΓ h₁.tm h₂.tm βΓ
  Λ := compΛ h₁.tm h₂.tm
  main := Sum.inl h₁.tm.main
  ΛFin := by
    letI := h₁.tm.ΛFin; letI := h₂.tm.ΛFin
    unfold compΛ; infer_instance
  σ := compσ h₁.tm h₂.tm βΓ
  initialState := ((h₁.tm.initialState, h₂.tm.initialState), none)
  σFin := by
    letI := h₁.tm.σFin; letI := h₂.tm.σFin
    unfold compσ; infer_instance
  Γk₀Fin := h₁.tm.Γk₀Fin
  m
    | Sum.inl l₁ => liftStmt₁ h₁.tm h₂.tm βΓ (h₁.tm.m l₁)
    | Sum.inr (Sum.inl l₂) => liftStmt₂ h₁.tm h₂.tm βΓ (h₂.tm.m l₂)
    | Sum.inr (Sum.inr 0) =>
      pop (Sum.inl h₁.tm.k₁) (fun v o => (v.1, o.map h₁.outputAlphabet))
        (branch (fun v => v.2.isSome)
          (push (Sum.inr (Sum.inr ())) (fun v => v.2.getD default)
            (goto (fun _ => Sum.inr (Sum.inr 0))))
          (goto (fun _ => Sum.inr (Sum.inr 1))))
    | Sum.inr (Sum.inr 1) =>
      pop (Sum.inr (Sum.inr ())) (fun v o => (v.1, o))
        (branch (fun v => v.2.isSome)
          (push (Sum.inr (Sum.inl h₂.tm.k₀)) (fun v => h₂.inputAlphabet.invFun (v.2.getD default))
            (goto (fun _ => Sum.inr (Sum.inr 1))))
          (load (fun _ => ((h₁.tm.initialState, h₂.tm.initialState), none))
            (goto (fun _ => Sum.inr (Sum.inl h₂.tm.main)))))

lemma liftStmt₁_stepAux [Fintype βΓ] [Inhabited βΓ]
    (h₁ : TM2ComputableInPolyTime ea eb f₁) (h₂ : TM2ComputableInPolyTime eb ec f₂)
    (q : Stmt h₁.tm.Γ h₁.tm.Λ h₁.tm.σ) (v₁ : h₁.tm.σ) (v₂ : h₂.tm.σ) (o : Option βΓ)
    (S₁ : ∀ k, List (h₁.tm.Γ k)) (S₂ : ∀ k, List (h₂.tm.Γ k)) (tmp : List βΓ) :
    @stepAux (compK h₁.tm h₂.tm) (compΓ h₁.tm h₂.tm βΓ) (compΛ h₁.tm h₂.tm) (compσ h₁.tm h₂.tm βΓ)
      (compTMDec h₁.tm h₂.tm) (liftStmt₁ h₁.tm h₂.tm βΓ q) ((v₁, v₂), o)
      (compStk h₁.tm h₂.tm βΓ S₁ S₂ tmp) =
      let c := @stepAux h₁.tm.K h₁.tm.Γ h₁.tm.Λ h₁.tm.σ h₁.tm.kDecidableEq q v₁ S₁
      ⟨match c.l with | some l₁ => some (Sum.inl l₁) | none => some (Sum.inr (Sum.inr 0)),
       ((c.var, v₂), o), compStk h₁.tm h₂.tm βΓ c.stk S₂ tmp⟩ := by
  letI d1 : DecidableEq h₁.tm.K := h₁.tm.kDecidableEq
  letI d2 : DecidableEq h₂.tm.K := h₂.tm.kDecidableEq
  letI dc : DecidableEq (compK h₁.tm h₂.tm) := compTMDec h₁.tm h₂.tm
  induction q generalizing v₁ S₁ with
  | push k f q ih =>
    have hupd := comp_upd_inl h₁.tm h₂.tm βΓ S₁ S₂ tmp k (f v₁ :: S₁ k)
    change @stepAux _ _ _ _ dc (liftStmt₁ h₁.tm h₂.tm βΓ q) ((v₁, v₂), o)
        (@Function.update _ _ dc (compStk h₁.tm h₂.tm βΓ S₁ S₂ tmp) (Sum.inl k) (f v₁ :: S₁ k)) = _
    rw [Subsingleton.elim dc (compTMDec h₁.tm h₂.tm), hupd]
    exact ih v₁ (@Function.update _ _ d1 S₁ k (f v₁ :: S₁ k))
  | peek k f q ih => exact ih (f v₁ (S₁ k).head?) S₁
  | pop k f q ih =>
    have hupd := comp_upd_inl h₁.tm h₂.tm βΓ S₁ S₂ tmp k (S₁ k).tail
    change @stepAux _ _ _ _ dc (liftStmt₁ h₁.tm h₂.tm βΓ q) ((f v₁ (S₁ k).head?, v₂), o)
        (@Function.update _ _ dc (compStk h₁.tm h₂.tm βΓ S₁ S₂ tmp) (Sum.inl k) (S₁ k).tail) = _
    rw [Subsingleton.elim dc (compTMDec h₁.tm h₂.tm), hupd]
    exact ih (f v₁ (S₁ k).head?) (@Function.update _ _ d1 S₁ k (S₁ k).tail)
  | load f q ih => exact ih (f v₁) S₁
  | branch p q₁ q₂ ih₁ ih₂ =>
    show cond (p v₁) _ _ = _
    cases hp : p v₁
    · simpa [stepAux, hp] using ih₂ v₁ S₁
    · simpa [stepAux, hp] using ih₁ v₁ S₁
  | goto l => rfl
  | halt => rfl

lemma liftStmt₂_stepAux [Fintype βΓ] [Inhabited βΓ]
    (h₁ : TM2ComputableInPolyTime ea eb f₁) (h₂ : TM2ComputableInPolyTime eb ec f₂)
    (q : Stmt h₂.tm.Γ h₂.tm.Λ h₂.tm.σ) (v₁ : h₁.tm.σ) (v₂ : h₂.tm.σ) (o : Option βΓ)
    (S₁ : ∀ k, List (h₁.tm.Γ k)) (S₂ : ∀ k, List (h₂.tm.Γ k)) (tmp : List βΓ) :
    @stepAux (compK h₁.tm h₂.tm) (compΓ h₁.tm h₂.tm βΓ) (compΛ h₁.tm h₂.tm) (compσ h₁.tm h₂.tm βΓ)
      (compTMDec h₁.tm h₂.tm) (liftStmt₂ h₁.tm h₂.tm βΓ q) ((v₁, v₂), o)
      (compStk h₁.tm h₂.tm βΓ S₁ S₂ tmp) =
      let c := @stepAux h₂.tm.K h₂.tm.Γ h₂.tm.Λ h₂.tm.σ h₂.tm.kDecidableEq q v₂ S₂
      ⟨Option.map Sum.inr (Option.map Sum.inl c.l),
       ((v₁, c.var), o), compStk h₁.tm h₂.tm βΓ S₁ c.stk tmp⟩ := by
  letI d1 : DecidableEq h₁.tm.K := h₁.tm.kDecidableEq
  letI d2 : DecidableEq h₂.tm.K := h₂.tm.kDecidableEq
  letI dc : DecidableEq (compK h₁.tm h₂.tm) := compTMDec h₁.tm h₂.tm
  induction q generalizing v₂ S₂ with
  | push k f q ih =>
    have hupd := comp_upd_inr_inl h₁.tm h₂.tm βΓ S₁ S₂ tmp k (f v₂ :: S₂ k)
    change @stepAux _ _ _ _ dc (liftStmt₂ h₁.tm h₂.tm βΓ q) ((v₁, v₂), o)
        (@Function.update _ _ dc (compStk h₁.tm h₂.tm βΓ S₁ S₂ tmp) (Sum.inr (Sum.inl k)) (f v₂ :: S₂ k)) = _
    rw [Subsingleton.elim dc (compTMDec h₁.tm h₂.tm), hupd]
    exact ih v₂ (@Function.update _ _ d2 S₂ k (f v₂ :: S₂ k))
  | peek k f q ih => exact ih (f v₂ (S₂ k).head?) S₂
  | pop k f q ih =>
    have hupd := comp_upd_inr_inl h₁.tm h₂.tm βΓ S₁ S₂ tmp k (S₂ k).tail
    change @stepAux _ _ _ _ dc (liftStmt₂ h₁.tm h₂.tm βΓ q) ((v₁, f v₂ (S₂ k).head?), o)
        (@Function.update _ _ dc (compStk h₁.tm h₂.tm βΓ S₁ S₂ tmp) (Sum.inr (Sum.inl k)) (S₂ k).tail) = _
    rw [Subsingleton.elim dc (compTMDec h₁.tm h₂.tm), hupd]
    exact ih (f v₂ (S₂ k).head?) (@Function.update _ _ d2 S₂ k (S₂ k).tail)
  | load f q ih => exact ih (f v₂) S₂
  | branch p q₁ q₂ ih₁ ih₂ =>
    show cond (p v₂) _ _ = _
    cases hp : p v₂
    · simpa [stepAux, hp] using ih₂ v₂ S₂
    · simpa [stepAux, hp] using ih₁ v₂ S₂
  | goto l => rfl
  | halt => rfl

/-- Polynomial-time composition of two `TM2ComputableInPolyTime` machines over a finite `βΓ`. -/
noncomputable def tmComp [Fintype βΓ] [Inhabited βΓ]
    (h₁ : TM2ComputableInPolyTime ea eb f₁) (h₂ : TM2ComputableInPolyTime eb ec f₂) :
    TM2ComputableInPolyTime ea ec (f₂ ∘ f₁) := by
  let M := compTM h₁ h₂
  let pMid : Polynomial ℕ := Polynomial.X + Polynomial.C (tmMaxPush h₁.tm) * h₁.time
  refine ⟨⟨M, h₁.inputAlphabet, h₂.outputAlphabet⟩,
    h₁.time + (pMid + 1) + (pMid + 1) + h₂.time.comp pMid, ?_⟩
  intro a
  letI := h₁.tm.kDecidableEq
  letI := h₂.tm.kDecidableEq
  letI := M.kDecidableEq
  have ho₁ := h₁.outputsFun a
  have ho₂ := h₂.outputsFun (f₁ a)
  simp only [TM2OutputsInTime, Option.map_some] at ho₁ ho₂ ⊢
  let emp₁ : ∀ k, List (h₁.tm.Γ k) := fun _ => []
  let emp₂ : ∀ k, List (h₂.tm.Γ k) := fun _ => []
  -- Bound intermediate output length
  have hmid_len : (eb (f₁ a)).length ≤ pMid.eval (ea a).length := by
    have hrun := evals_len_le h₁.tm ho₁.steps (initList h₁.tm (List.map h₁.inputAlphabet.invFun (ea a)))
      (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (eb (f₁ a)))) ho₁.evals_in_steps h₁.tm.k₁
    have hinit_le : ((initList h₁.tm (List.map h₁.inputAlphabet.invFun (ea a))).stk h₁.tm.k₁).length ≤
        (ea a).length := by
      simp only [initList]
      split_ifs with hk
      · have hlen_mpr : ∀ {K : Type} {Γ : K → Type} {x y : K} (h : x = y) (l : List (Γ y)),
            (Eq.mpr (by subst h; rfl : List (Γ x) = List (Γ y)) l).length = l.length := by
          rintro K Γ x _ rfl l; rfl
        exact le_of_eq ((hlen_mpr hk (List.map h₁.inputAlphabet.invFun (ea a))).trans (List.length_map _))
      · simp
    have hhalt_len : ((haltList h₁.tm (List.map h₁.outputAlphabet.invFun (eb (f₁ a)))).stk h₁.tm.k₁).length =
        (eb (f₁ a)).length := by
      simp [haltList]
    rw [hhalt_len] at hrun
    have ht : ho₁.steps ≤ h₁.time.eval (ea a).length := ho₁.steps_le_m
    simp only [pMid, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
    calc (eb (f₁ a)).length
        ≤ ((initList h₁.tm _).stk h₁.tm.k₁).length + ho₁.steps * tmMaxPush h₁.tm := hrun
      _ ≤ (ea a).length + h₁.time.eval (ea a).length * tmMaxPush h₁.tm :=
          Nat.add_le_add hinit_le (Nat.mul_le_mul_right _ ht)
      _ = (ea a).length + tmMaxPush h₁.tm * h₁.time.eval (ea a).length := by ring
  -- Phase 1 simulation
  let emb₁ : h₁.tm.Cfg → M.Cfg := fun c =>
    ⟨match c.l with | some l₁ => some (Sum.inl l₁) | none => some (Sum.inr (Sum.inr 0)),
     ((c.var, h₂.tm.initialState), none), compStk h₁.tm h₂.tm βΓ c.stk emp₂ []⟩
  have hsim₁ : ∀ s c,
      (flip bind h₁.tm.step)^[s] (some c) =
        some (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (eb (f₁ a)))) →
      (flip bind M.step)^[s] (some (emb₁ c)) =
        some (emb₁ (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (eb (f₁ a))))) := by
    intro s
    induction s with
    | zero => intro c hc; simp at hc ⊢; subst hc; rfl
    | succ s ih =>
      intro c hc
      rw [Function.iterate_succ_apply] at hc ⊢
      change (flip bind h₁.tm.step)^[s] (h₁.tm.step c) = _ at hc
      change (flip bind M.step)^[s] (M.step (emb₁ c)) = _
      cases c with
      | mk l v S =>
        cases l with
        | none =>
          change (flip bind h₁.tm.step)^[s] none = _ at hc
          have : ∀ t, (flip bind h₁.tm.step)^[t] none = none := by
            intro t; induction t with | zero => rfl | succ t iht => rw [Function.iterate_succ_apply]; exact iht
          rw [this s] at hc; cases hc
        | some l₁ =>
          have hstep : M.step (emb₁ ⟨some l₁, v, S⟩) =
              some (emb₁ (@stepAux h₁.tm.K h₁.tm.Γ h₁.tm.Λ h₁.tm.σ h₁.tm.kDecidableEq (h₁.tm.m l₁) v S)) :=
            congrArg some (liftStmt₁_stepAux h₁ h₂ (h₁.tm.m l₁) v h₂.tm.initialState none S emp₂ [])
          rw [hstep]
          exact ih _ hc
  have hinit_eq : initList M (List.map h₁.inputAlphabet.invFun (ea a)) =
      emb₁ (initList h₁.tm (List.map h₁.inputAlphabet.invFun (ea a))) := by
    simp only [initList, emb₁]
    congr 1
    funext x; cases x with
    | inl k =>
      dsimp only [compStk, M, compTM]
      by_cases hk : k = h₁.tm.k₀
      · subst hk; simp only [↓reduceDIte]
      · have hne : (Sum.inl k : compK h₁.tm h₂.tm) ≠ Sum.inl h₁.tm.k₀ := fun e => hk (Sum.inl.inj e); simp only [hk, hne, ↓reduceDIte]
    | inr x' =>
      cases x' with
      | inl k' => dsimp only [compStk, M, compTM]; exact dif_neg (show (Sum.inr (Sum.inl k') : compK h₁.tm h₂.tm) ≠ Sum.inl h₁.tm.k₀ from fun e => nomatch e)
      | inr u => cases u; dsimp only [compStk, M, compTM]; exact dif_neg (show (Sum.inr (Sum.inr ()) : compK h₁.tm h₂.tm) ≠ Sum.inl h₁.tm.k₀ from fun e => nomatch e)
  have hp1 : EvalsToInTime M.step (initList M (List.map h₁.inputAlphabet.invFun (ea a)))
      (some (emb₁ (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (eb (f₁ a))))))
      (h₁.time.eval (ea a).length) := by
    refine ⟨⟨ho₁.steps, ?_⟩, ho₁.steps_le_m⟩
    rw [hinit_eq]
    exact hsim₁ ho₁.steps _ ho₁.evals_in_steps
  -- Phase 0: drain h1.k1 to tmp reversing and applying outputAlphabet
  have hdrain₀ : ∀ (s : List (h₁.tm.Γ h₁.tm.k₁)) (tmp : List βΓ) (v₁ : h₁.tm.σ) (o : Option βΓ),
      let S₁ := Function.update emp₁ h₁.tm.k₁ s
      EvalsToInTime M.step
        ⟨some (Sum.inr (Sum.inr 0)), ((v₁, h₂.tm.initialState), o), compStk h₁.tm h₂.tm βΓ S₁ emp₂ tmp⟩
        (some ⟨some (Sum.inr (Sum.inr 1)), ((v₁, h₂.tm.initialState), none),
          compStk h₁.tm h₂.tm βΓ emp₁ emp₂ ((s.map h₁.outputAlphabet).reverse ++ tmp)⟩)
        (s.length + 1) := by
    intro s
    induction s with
    | nil =>
      intro tmp v₁ o
      refine ⟨⟨1, ?_⟩, le_rfl⟩
      have hemp : Function.update emp₁ h₁.tm.k₁ [] = emp₁ := by
        funext k; by_cases hk : k = h₁.tm.k₁ <;> simp [hk, emp₁]
      rw [hemp, Function.iterate_one]
      change some (@stepAux _ _ _ _ (compTMDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 0))) _ _) = _
      simp only [M, compTM, stepAux, compStk, emp₁, List.head?_nil,
        Option.map_none, Option.isSome_none, cond_false, List.tail_nil]
      rw [comp_upd_inl]
      have hemp0 : @Function.update h₁.tm.K (fun k => List (h₁.tm.Γ k)) h₁.tm.kDecidableEq emp₁ h₁.tm.k₁ [] = emp₁ := by
        funext k; dsimp only [Function.update, emp₁]; by_cases hk : k = h₁.tm.k₁ <;> [subst hk; skip] <;> simp [dif_pos, dif_neg, *]
      rw [hemp0]; simp only [List.map_nil, List.reverse_nil, List.nil_append]; rfl
    | cons x xs ih =>
      intro tmp v₁ o
      have hstep : M.step
          ⟨some (Sum.inr (Sum.inr 0)), ((v₁, h₂.tm.initialState), o),
            compStk h₁.tm h₂.tm βΓ (Function.update emp₁ h₁.tm.k₁ (x :: xs)) emp₂ tmp⟩ =
          some ⟨some (Sum.inr (Sum.inr 0)), ((v₁, h₂.tm.initialState), some (h₁.outputAlphabet x)),
            compStk h₁.tm h₂.tm βΓ (Function.update emp₁ h₁.tm.k₁ xs) emp₂ (h₁.outputAlphabet x :: tmp)⟩ := by
        show some (stepAux (M.m (Sum.inr (Sum.inr 0))) _ _) = _
        have h1u := comp_upd_inl h₁.tm h₂.tm βΓ (Function.update emp₁ h₁.tm.k₁ (x :: xs)) emp₂ tmp h₁.tm.k₁ xs
        have h1i : @Function.update h₁.tm.K (fun k => List (h₁.tm.Γ k)) h₁.tm.kDecidableEq
            (Function.update emp₁ h₁.tm.k₁ (x :: xs)) h₁.tm.k₁ xs = Function.update emp₁ h₁.tm.k₁ xs := by
          funext k; dsimp only [Function.update]; by_cases hk : k = h₁.tm.k₁ <;> [subst hk; skip] <;> simp [dif_pos, dif_neg, *]
        rw [h1i] at h1u
        have h2u := comp_upd_inr_inr h₁.tm h₂.tm βΓ (Function.update emp₁ h₁.tm.k₁ xs) emp₂ tmp (h₁.outputAlphabet x :: tmp)
        have hhd : compStk h₁.tm h₂.tm βΓ (Function.update emp₁ h₁.tm.k₁ (x :: xs)) emp₂ tmp
            (Sum.inl h₁.tm.k₁) = x :: xs := by
          exact Function.update_self h₁.tm.k₁ (x :: xs) emp₁
        change some (@stepAux _ _ _ _ (compTMDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 0))) _ _) = _
        simp only [M, compTM, stepAux, hhd, List.head?_cons, Option.map_some, Option.isSome_some,
          cond_true, Option.getD_some, List.tail_cons]
        rw [h1u]
        change some _ = _
        have htmp : compStk h₁.tm h₂.tm βΓ (Function.update emp₁ h₁.tm.k₁ xs) emp₂ tmp (Sum.inr (Sum.inr ())) = tmp := rfl
        simp only [htmp, h2u]
        exact congrArg (fun S => some ({ l := some (Sum.inr (Sum.inr 0)), var := ((v₁, h₂.tm.initialState), some (h₁.outputAlphabet x)), stk := S } : M.Cfg))
          (by funext k; cases k <;> simp [compStk, Function.update] <;> split_ifs <;> rfl)
      have hs1 : EvalsToInTime M.step
          ⟨some (Sum.inr (Sum.inr 0)), ((v₁, h₂.tm.initialState), o),
            compStk h₁.tm h₂.tm βΓ (Function.update emp₁ h₁.tm.k₁ (x :: xs)) emp₂ tmp⟩
          (some _) 1 := ⟨⟨1, by rw [Function.iterate_one]; exact hstep⟩, le_rfl⟩
      have hs2 := ih (h₁.outputAlphabet x :: tmp) v₁ (some (h₁.outputAlphabet x))
      have ht := EvalsToInTime.trans M.step 1 (xs.length + 1) _ _ _ hs1 hs2
      simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append] at ht ⊢
      exact ⟨ht.toEvalsTo, by have := ht.steps_le_m; simp only [List.length_cons]; omega⟩
  -- Phase 1: drain tmp to h2.k0 reversing and applying h2.inputAlphabet.invFun
  have hdrain₁ : ∀ (tmp : List βΓ) (dst : List (h₂.tm.Γ h₂.tm.k₀)) (v₁ : h₁.tm.σ) (o : Option βΓ),
      let S₂ := Function.update emp₂ h₂.tm.k₀ dst
      EvalsToInTime M.step
        ⟨some (Sum.inr (Sum.inr 1)), ((v₁, h₂.tm.initialState), o), compStk h₁.tm h₂.tm βΓ emp₁ S₂ tmp⟩
        (some ⟨some (Sum.inr (Sum.inl h₂.tm.main)), ((h₁.tm.initialState, h₂.tm.initialState), none),
          compStk h₁.tm h₂.tm βΓ emp₁
            (Function.update emp₂ h₂.tm.k₀ ((tmp.map h₂.inputAlphabet.invFun).reverse ++ dst)) []⟩)
        (tmp.length + 1) := by
    intro tmp
    induction tmp with
    | nil =>
      intro dst v₁ o
      refine ⟨⟨1, ?_⟩, le_rfl⟩
      rw [Function.iterate_one]
      dsimp only [flip, Option.bind_some]
      change some (@stepAux _ _ _ _ (compTMDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 1))) _ _) = _
      simp only [M, compTM, stepAux, compStk, List.head?_nil,
        Option.isSome_none, cond_false, List.tail_nil]
      rw [comp_upd_inr_inr]; simp only [List.map_nil, List.reverse_nil, List.nil_append]; rfl
    | cons b bs ih =>
      intro dst v₁ o
      have hstep : M.step
          ⟨some (Sum.inr (Sum.inr 1)), ((v₁, h₂.tm.initialState), o),
            compStk h₁.tm h₂.tm βΓ emp₁ (Function.update emp₂ h₂.tm.k₀ dst) (b :: bs)⟩ =
          some ⟨some (Sum.inr (Sum.inr 1)), ((v₁, h₂.tm.initialState), some b),
            compStk h₁.tm h₂.tm βΓ emp₁
              (Function.update emp₂ h₂.tm.k₀ (h₂.inputAlphabet.invFun b :: dst)) bs⟩ := by
        show some (stepAux (M.m (Sum.inr (Sum.inr 1))) _ _) = _
        have h1u := comp_upd_inr_inr h₁.tm h₂.tm βΓ emp₁ (Function.update emp₂ h₂.tm.k₀ dst) (b :: bs) bs
        have h2u := comp_upd_inr_inl h₁.tm h₂.tm βΓ emp₁ (Function.update emp₂ h₂.tm.k₀ dst) bs h₂.tm.k₀ (h₂.inputAlphabet.invFun b :: dst)
        have h2i : @Function.update h₂.tm.K (fun k => List (h₂.tm.Γ k)) h₂.tm.kDecidableEq
            (Function.update emp₂ h₂.tm.k₀ dst) h₂.tm.k₀ (h₂.inputAlphabet.invFun b :: dst) =
            Function.update emp₂ h₂.tm.k₀ (h₂.inputAlphabet.invFun b :: dst) := by
          funext k; dsimp only [Function.update]; by_cases hk : k = h₂.tm.k₀ <;> [subst hk; skip] <;> simp [dif_pos, dif_neg, *]
        rw [h2i] at h2u
        have hdst : compStk h₁.tm h₂.tm βΓ emp₁ (Function.update emp₂ h₂.tm.k₀ dst) bs (Sum.inr (Sum.inl h₂.tm.k₀)) = dst := by
          exact Function.update_self h₂.tm.k₀ dst emp₂
        change some (@stepAux _ _ _ _ (compTMDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 1))) _ _) = _
        have htmp : compStk h₁.tm h₂.tm βΓ emp₁ (Function.update emp₂ h₂.tm.k₀ dst) (b :: bs) (Sum.inr (Sum.inr ())) = b :: bs := rfl
        simp only [M, compTM, stepAux, htmp, List.head?_cons, Option.isSome_some,
          cond_true, Option.getD_some, List.tail_cons]
        rw [h1u, hdst, h2u]
        exact congrArg (fun S => some ({ l := some (Sum.inr (Sum.inr 1)), var := ((v₁, h₂.tm.initialState), some b), stk := S } : M.Cfg))
          (by funext k; cases k <;> simp [compStk, Function.update] <;> split_ifs <;> rfl)
      have hs1 : EvalsToInTime M.step
          ⟨some (Sum.inr (Sum.inr 1)), ((v₁, h₂.tm.initialState), o),
            compStk h₁.tm h₂.tm βΓ emp₁ (Function.update emp₂ h₂.tm.k₀ dst) (b :: bs)⟩
          (some _) 1 := ⟨⟨1, by rw [Function.iterate_one]; exact hstep⟩, le_rfl⟩
      have hs2 := ih (h₂.inputAlphabet.invFun b :: dst) v₁ (some b)
      have ht := EvalsToInTime.trans M.step 1 (bs.length + 1) _ _ _ hs1 hs2
      simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append] at ht ⊢
      exact ⟨ht.toEvalsTo, by have := ht.steps_le_m; simp only [List.length_cons]; omega⟩
  -- Phase 2 simulation
  let emb₂ : h₂.tm.Cfg → M.Cfg := fun c =>
    ⟨Option.map Sum.inr (Option.map Sum.inl c.l),
     ((h₁.tm.initialState, c.var), none), compStk h₁.tm h₂.tm βΓ emp₁ c.stk []⟩
  have hsim₂ : ∀ s c,
      (flip bind h₂.tm.step)^[s] (some c) =
        some (haltList h₂.tm (List.map h₂.outputAlphabet.invFun (ec (f₂ (f₁ a))))) →
      (flip bind M.step)^[s] (some (emb₂ c)) =
        some (emb₂ (haltList h₂.tm (List.map h₂.outputAlphabet.invFun (ec (f₂ (f₁ a)))))) := by
    intro s
    induction s with
    | zero => intro c hc; simp at hc ⊢; subst hc; rfl
    | succ s ih =>
      intro c hc
      rw [Function.iterate_succ_apply] at hc ⊢
      change (flip bind h₂.tm.step)^[s] (h₂.tm.step c) = _ at hc
      change (flip bind M.step)^[s] (M.step (emb₂ c)) = _
      cases c with
      | mk l v S =>
        cases l with
        | none =>
          change (flip bind h₂.tm.step)^[s] none = _ at hc
          have : ∀ t, (flip bind h₂.tm.step)^[t] none = none := by
            intro t; induction t with | zero => rfl | succ t iht => rw [Function.iterate_succ_apply]; exact iht
          rw [this s] at hc; cases hc
        | some l₂ =>
          have hstep : M.step (emb₂ ⟨some l₂, v, S⟩) =
              some (emb₂ (@stepAux h₂.tm.K h₂.tm.Γ h₂.tm.Λ h₂.tm.σ h₂.tm.kDecidableEq (h₂.tm.m l₂) v S)) :=
            congrArg some (liftStmt₂_stepAux h₁ h₂ (h₂.tm.m l₂) h₁.tm.initialState v none emp₁ S [])
          rw [hstep]
          exact ih _ hc
  -- Chain all 4 phases
  have hp0_eq : emb₁ (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (eb (f₁ a)))) =
      ⟨some (Sum.inr (Sum.inr 0)), ((h₁.tm.initialState, h₂.tm.initialState), none),
        compStk h₁.tm h₂.tm βΓ
          (Function.update emp₁ h₁.tm.k₁ (List.map h₁.outputAlphabet.invFun (eb (f₁ a)))) emp₂ []⟩ := by
    simp only [emb₁, haltList]
    congr 1
    funext k; cases k with
    | inl k' =>
      dsimp only [compStk, Function.update, emp₁]
      by_cases hk : k' = h₁.tm.k₁
      · subst hk; simp only [dif_pos, eq_mpr_eq_cast, cast_eq]
      · simp only [dif_neg hk]
    | inr k' => cases k' <;> rfl
  have hmid_map : List.map h₁.outputAlphabet (List.map h₁.outputAlphabet.invFun (eb (f₁ a))) = eb (f₁ a) := by
    simp [Function.comp_def]
  have hp0 := hdrain₀ (List.map h₁.outputAlphabet.invFun (eb (f₁ a))) [] h₁.tm.initialState none
  dsimp only at hp0
  rw [← hp0_eq] at hp0
  simp only [hmid_map, List.append_nil, List.length_map] at hp0
  have hp1_tr := hdrain₁ (eb (f₁ a)).reverse [] h₁.tm.initialState none
  have hemp₂_upd : Function.update emp₂ h₂.tm.k₀ [] = emp₂ := by
    funext k; by_cases hk : k = h₂.tm.k₀ <;> simp [hk, emp₂]
  rw [hemp₂_upd] at hp1_tr
  simp only [List.map_reverse, List.reverse_reverse, List.append_nil, List.length_reverse] at hp1_tr
  have hmid_eq : (⟨some (Sum.inr (Sum.inl h₂.tm.main)), ((h₁.tm.initialState, h₂.tm.initialState), none),
      compStk h₁.tm h₂.tm βΓ emp₁
        (Function.update emp₂ h₂.tm.k₀ (List.map h₂.inputAlphabet.invFun (eb (f₁ a)))) []⟩ : M.Cfg) =
      emb₂ (initList h₂.tm (List.map h₂.inputAlphabet.invFun (eb (f₁ a)))) := by
    simp only [emb₂, initList]
    congr 1
    funext k; cases k with
    | inl _ => rfl
    | inr k' =>
      cases k' with
      | inl k'' =>
        dsimp only [compStk, Function.update, emp₂]
        by_cases hk : k'' = h₂.tm.k₀
        · subst hk; simp only [dif_pos, eq_mpr_eq_cast, cast_eq]
        · simp only [dif_neg hk]
      | inr _ => rfl
  rw [hmid_eq] at hp1_tr
  have hp2 : EvalsToInTime M.step
      (emb₂ (initList h₂.tm (List.map h₂.inputAlphabet.invFun (eb (f₁ a)))))
      (some (emb₂ (haltList h₂.tm (List.map h₂.outputAlphabet.invFun (ec (f₂ (f₁ a)))))))
      (h₂.time.eval (eb (f₁ a)).length) :=
    ⟨⟨ho₂.steps, hsim₂ ho₂.steps _ ho₂.evals_in_steps⟩, ho₂.steps_le_m⟩
  have hhalt_eq : emb₂ (haltList h₂.tm (List.map h₂.outputAlphabet.invFun (ec (f₂ (f₁ a))))) =
      haltList M (List.map h₂.outputAlphabet.invFun (ec (f₂ (f₁ a)))) := by
    simp only [emb₂, haltList]
    congr 1
    funext k; cases k with
    | inl k' =>
      dsimp only [compStk, M, compTM, emp₁]
      simp only [reduceCtorEq, ↓reduceDIte]
    | inr k' =>
      cases k' with
      | inl k'' =>
        dsimp only [compStk, M, compTM]
        by_cases hk : k'' = h₂.tm.k₁
        · subst hk; simp only [↓reduceDIte]
        · have hne : (Sum.inr (Sum.inl k'') : compK h₁.tm h₂.tm) ≠ Sum.inr (Sum.inl h₂.tm.k₁) := fun e => hk (Sum.inl.inj (Sum.inr.inj e)); simp only [hk, hne, ↓reduceDIte]
      | inr u =>
        cases u; dsimp only [compStk, M, compTM]
        simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceDIte]
  rw [hhalt_eq] at hp2
  have hc0 := EvalsToInTime.trans M.step _ _ _ _ _ hp1 hp0
  have hc1 := EvalsToInTime.trans M.step _ _ _ _ _ hc0 hp1_tr
  have hc2 := EvalsToInTime.trans M.step _ _ _ _ _ hc1 hp2
  have htime_le : h₂.time.eval (eb (f₁ a)).length +
      ((eb (f₁ a)).length + 1 + ((eb (f₁ a)).length + 1 + h₁.time.eval (ea a).length)) ≤
      (h₁.time + (pMid + 1) + (pMid + 1) + h₂.time.comp pMid).eval (ea a).length := by
    have hpm := poly_eval_mono h₂.time hmid_len
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_comp]
    omega
  exact ⟨hc2.toEvalsTo, le_trans hc2.steps_le_m htime_le⟩

end Comp

/-! ### Part 3: Concrete 10-stack `FinTM2` computing `gFun` in `O(L^2)` steps -/

inductive Stk
  | sIn   -- k₀: input n (LSB-first)
  | sRev  -- MSB-first working stack (for sqrt and mul)
  | sQ    -- sqrt quotient
  | sR    -- sqrt remainder
  | sX    -- unpair.1 / max
  | sY    -- unpair.2 / min
  | sT    -- temp 1 (4q+1, or reverse-buffer)
  | sU    -- temp 2 (reverse-buffer)
  | sOut  -- k₁: final output
  deriving DecidableEq

instance : Fintype Stk :=
  Fintype.ofEquiv (Fin 9)
    { toFun := fun i => match i.val with
        | 0 => Stk.sIn | 1 => Stk.sRev | 2 => Stk.sQ | 3 => Stk.sR
        | 4 => Stk.sX | 5 => Stk.sY | 6 => Stk.sT | 7 => Stk.sU | _ => Stk.sOut
      invFun := fun
        | Stk.sIn => 0 | Stk.sRev => 1 | Stk.sQ => 2 | Stk.sR => 3
        | Stk.sX => 4 | Stk.sY => 5 | Stk.sT => 6 | Stk.sU => 7 | Stk.sOut => 8
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun x => by cases x <;> rfl }

structure Reg where
  b1 : Bool := false     -- parity / cmp result (l₁ < l₂)
  b2 : Bool := false     -- carry / borrow
  b3 : Bool := false     -- is_lt saved for pair
  o1 : Option Bool := none
  o2 : Option Bool := none
  deriving DecidableEq, Fintype

/-- Program labels of `gTM`. -/
inductive Lab
  -- Phase 1: reverse sIn -> sRev counting parity; if odd push leading false
  | initRev
  -- Phase 2: binary sqrt on sRev (even length) producing (sQ, sR)
  | sqrtPop
  | sqrtMkT1        -- drain sQ -> sU
  | sqrtMkT2        -- drain sU -> sQ, sT; then push false, true onto sT
  | sqrtCmp         -- cmp sR < sT -> b1
  | sqrtCmpRestR    -- restore sT? No: sR saved in sU, sT saved in sX! Wait: reuse sX, sY (both empty in sqrt)!
  | sqrtCmpRestT
  | sqrtBranch      -- if b1 (r' < t): push false to sQ, clear sT; else sub sR - sT
  | sqrtSub
  | sqrtSubRestR
  | sqrtSubRestT
  | sqrtClrT
  -- Phase 3: unpair (sQ = s, sR = r) -> (sX, sY)
  | unpCmp          -- cmp sR < sQ -> b1 (saves sR in sU, sQ in sT)
  | unpCmpRestR
  | unpCmpRestQ
  | unpBranch       -- if b1 (r < s): copy sR->sX, sQ->sY; else sub sR - sQ, copy sQ->sX, sR->sY
  | unpSub
  | unpSubRestR
  | unpSubRestQ
  | unpMov1a        -- r < s: sR -> sT
  | unpMov1b        -- sT -> sX
  | unpMov1c        -- sQ -> sT
  | unpMov1d        -- sT -> sY
  | unpMov2a        -- r >= s: sQ -> sT
  | unpMov2b        -- sT -> sX
  | unpMov2c        -- sR -> sT
  | unpMov2d        -- sT -> sY
  -- Phase 4: deinterleave sY (even bits) via sU
  | deintPop
  | deintRest
  -- Phase 5: pair (sX, sY) -> sOut
  | pairCmp         -- cmp sX < sY -> b1 (saves sX in sT, sY in sU)
  | pairCmpRestX
  | pairCmpRestY
  | pairSaveCmp     -- b3 := b1; if b1 swap sX, sY
  | swap1           -- sX -> sT
  | swap2           -- sY -> sU
  | swap3           -- sT -> sY
  | swap4           -- sU -> sX
  -- Copy sX reversed to sRev while keeping sX intact
  | copyX1          -- sX -> sT
  | copyX2          -- sT -> sX, sU
  | copyX3          -- sU -> sRev
  -- Horner mul: sOut := sX * val sRev.reverse
  | mulLoop
  | mulAdd
  | mulAddRestOut
  | mulAddRestX
  -- Add sY to sOut
  | addY
  | addYRestOut
  | addYRestY
  -- If ¬ b3, also add sX to sOut
  | addXBranch
  | addX
  | addXRestOut
  | addXRestX
  -- Phase 6: clear sX, sY; strip trailing false from sOut
  | clrX
  | clrY
  | strip1          -- sOut -> sU
  | strip2          -- drop leading false from sU
  | strip3          -- sU -> sOut; load default; halt
  deriving DecidableEq

instance : Fintype Lab :=
  Fintype.ofEquiv (Fin 56)
    { toFun := fun i => match i.val with
        | 0 => Lab.initRev
        | 1 => Lab.sqrtPop
        | 2 => Lab.sqrtMkT1
        | 3 => Lab.sqrtMkT2
        | 4 => Lab.sqrtCmp
        | 5 => Lab.sqrtCmpRestR
        | 6 => Lab.sqrtCmpRestT
        | 7 => Lab.sqrtBranch
        | 8 => Lab.sqrtSub
        | 9 => Lab.sqrtSubRestR
        | 10 => Lab.sqrtSubRestT
        | 11 => Lab.sqrtClrT
        | 12 => Lab.unpCmp
        | 13 => Lab.unpCmpRestR
        | 14 => Lab.unpCmpRestQ
        | 15 => Lab.unpBranch
        | 16 => Lab.unpSub
        | 17 => Lab.unpSubRestR
        | 18 => Lab.unpSubRestQ
        | 19 => Lab.unpMov1a
        | 20 => Lab.unpMov1b
        | 21 => Lab.unpMov1c
        | 22 => Lab.unpMov1d
        | 23 => Lab.unpMov2a
        | 24 => Lab.unpMov2b
        | 25 => Lab.unpMov2c
        | 26 => Lab.unpMov2d
        | 27 => Lab.deintPop
        | 28 => Lab.deintRest
        | 29 => Lab.pairCmp
        | 30 => Lab.pairCmpRestX
        | 31 => Lab.pairCmpRestY
        | 32 => Lab.pairSaveCmp
        | 33 => Lab.swap1
        | 34 => Lab.swap2
        | 35 => Lab.swap3
        | 36 => Lab.swap4
        | 37 => Lab.copyX1
        | 38 => Lab.copyX2
        | 39 => Lab.copyX3
        | 40 => Lab.mulLoop
        | 41 => Lab.mulAdd
        | 42 => Lab.mulAddRestOut
        | 43 => Lab.mulAddRestX
        | 44 => Lab.addY
        | 45 => Lab.addYRestOut
        | 46 => Lab.addYRestY
        | 47 => Lab.addXBranch
        | 48 => Lab.addX
        | 49 => Lab.addXRestOut
        | 50 => Lab.addXRestX
        | 51 => Lab.clrX
        | 52 => Lab.clrY
        | 53 => Lab.strip1
        | 54 => Lab.strip2
        | _ => Lab.strip3
      invFun := fun
        | Lab.initRev => 0
        | Lab.sqrtPop => 1
        | Lab.sqrtMkT1 => 2
        | Lab.sqrtMkT2 => 3
        | Lab.sqrtCmp => 4
        | Lab.sqrtCmpRestR => 5
        | Lab.sqrtCmpRestT => 6
        | Lab.sqrtBranch => 7
        | Lab.sqrtSub => 8
        | Lab.sqrtSubRestR => 9
        | Lab.sqrtSubRestT => 10
        | Lab.sqrtClrT => 11
        | Lab.unpCmp => 12
        | Lab.unpCmpRestR => 13
        | Lab.unpCmpRestQ => 14
        | Lab.unpBranch => 15
        | Lab.unpSub => 16
        | Lab.unpSubRestR => 17
        | Lab.unpSubRestQ => 18
        | Lab.unpMov1a => 19
        | Lab.unpMov1b => 20
        | Lab.unpMov1c => 21
        | Lab.unpMov1d => 22
        | Lab.unpMov2a => 23
        | Lab.unpMov2b => 24
        | Lab.unpMov2c => 25
        | Lab.unpMov2d => 26
        | Lab.deintPop => 27
        | Lab.deintRest => 28
        | Lab.pairCmp => 29
        | Lab.pairCmpRestX => 30
        | Lab.pairCmpRestY => 31
        | Lab.pairSaveCmp => 32
        | Lab.swap1 => 33
        | Lab.swap2 => 34
        | Lab.swap3 => 35
        | Lab.swap4 => 36
        | Lab.copyX1 => 37
        | Lab.copyX2 => 38
        | Lab.copyX3 => 39
        | Lab.mulLoop => 40
        | Lab.mulAdd => 41
        | Lab.mulAddRestOut => 42
        | Lab.mulAddRestX => 43
        | Lab.addY => 44
        | Lab.addYRestOut => 45
        | Lab.addYRestY => 46
        | Lab.addXBranch => 47
        | Lab.addX => 48
        | Lab.addXRestOut => 49
        | Lab.addXRestX => 50
        | Lab.clrX => 51
        | Lab.clrY => 52
        | Lab.strip1 => 53
        | Lab.strip2 => 54
        | Lab.strip3 => 55
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun x => by cases x <;> rfl }

abbrev GStmt := Stmt (fun _ : Stk => Bool) Lab Reg
abbrev GCfg := Cfg (fun _ : Stk => Bool) Lab Reg

/-- Reusable 1-step statement: drain `src` onto `dst` (reversing), then jump to `ret`. -/
def revStmt (src dst : Stk) (loop ret : Lab) : GStmt :=
  pop src (fun v o => { v with o1 := o })
    (branch (fun v => v.o1.isSome)
      (push dst (fun v => v.o1.getD false) (goto (fun _ => loop)))
      (goto (fun _ => ret)))

/-- Drain `src` onto both `dst1` and `dst2`, then jump to `ret`. -/
def copy2Stmt (src dst1 dst2 : Stk) (loop ret : Lab) : GStmt :=
  pop src (fun v o => { v with o1 := o })
    (branch (fun v => v.o1.isSome)
      (push dst1 (fun v => v.o1.getD false)
        (push dst2 (fun v => v.o1.getD false) (goto (fun _ => loop))))
      (goto (fun _ => ret)))

/-- Clear `src`, then jump to `ret`. -/
def clearStmt (src : Stk) (loop ret : Lab) : GStmt :=
  pop src (fun v o => { v with o1 := o })
    (branch (fun v => v.o1.isSome)
      (goto (fun _ => loop))
      (goto (fun _ => ret)))

/-- Compare LSB-first `s1` < `s2` saving popped elements to `t1`, `t2`; result in `b1`. -/
def cmpStmt (s1 s2 t1 t2 : Stk) (loop ret : Lab) : GStmt :=
  pop s1 (fun v o => { v with o1 := o })
    (pop s2 (fun v o => { v with o2 := o })
      (branch (fun v => v.o1.isSome || v.o2.isSome)
        (load (fun v =>
            let d1 := v.o1.getD false
            let d2 := v.o2.getD false
            let nb1 := if d1 == d2 then v.b1 else d2
            { v with b1 := nb1 })
          (branch (fun v => v.o1.isSome)
            (push t1 (fun v => v.o1.getD false)
              (branch (fun v => v.o2.isSome)
                (push t2 (fun v => v.o2.getD false) (goto (fun _ => loop)))
                (goto (fun _ => loop))))
            (branch (fun v => v.o2.isSome)
              (push t2 (fun v => v.o2.getD false) (goto (fun _ => loop)))
              (goto (fun _ => loop)))))
        (goto (fun _ => ret))))

/-- Subtract LSB-first `s1 - s2` with borrow in `b2`; reversed diff in `t1`, saved `s2` in `t2`. -/
def subStmt (s1 s2 t1 t2 : Stk) (loop ret : Lab) : GStmt :=
  pop s1 (fun v o => { v with o1 := o })
    (pop s2 (fun v o => { v with o2 := o })
      (branch (fun v => v.o1.isSome || v.o2.isSome)
        (load (fun v =>
            let d1 := (v.o1.getD false).toNat
            let d2 := (v.o2.getD false).toNat
            let br := v.b2.toNat
            let out := decide ((d1 + 2 - d2 - br) % 2 = 1)
            let nbr := decide (d1 < d2 + br)
            { v with b1 := out, b2 := nbr })
          (push t1 (fun v => v.b1)
            (branch (fun v => v.o2.isSome)
              (push t2 (fun v => v.o2.getD false) (goto (fun _ => loop)))
              (goto (fun _ => loop)))))
        (goto (fun _ => ret))))

/-- Add LSB-first `s1 + s2` with carry in `b2`; reversed sum in `t1`, saved `s2` in `t2`. -/
def addStmt (s1 s2 t1 t2 : Stk) (loop ret : Lab) : GStmt :=
  pop s1 (fun v o => { v with o1 := o })
    (pop s2 (fun v o => { v with o2 := o })
      (branch (fun v => v.o1.isSome || v.o2.isSome)
        (load (fun v =>
            let d1 := (v.o1.getD false).toNat
            let d2 := (v.o2.getD false).toNat
            let c := v.b2.toNat
            let sum := d1 + d2 + c
            { v with b1 := decide (sum % 2 = 1), b2 := decide (2 ≤ sum) })
          (push t1 (fun v => v.b1)
            (branch (fun v => v.o2.isSome)
              (push t2 (fun v => v.o2.getD false) (goto (fun _ => loop)))
              (goto (fun _ => loop)))))
        (branch (fun v => v.b2)
          (push t1 (fun _ => true)
            (load (fun v => { v with b2 := false }) (goto (fun _ => ret))))
          (goto (fun _ => ret)))))

def gProg : Lab → GStmt
  | Lab.initRev =>
    pop Stk.sIn (fun v o => { v with o1 := o })
      (branch (fun v => v.o1.isSome)
        (push Stk.sRev (fun v => v.o1.getD false)
          (load (fun v => { v with b1 := !v.b1 }) (goto (fun _ => Lab.initRev))))
        (branch (fun v => v.b1)
          (push Stk.sRev (fun _ => false)
            (load (fun v => { v with b1 := false }) (goto (fun _ => Lab.sqrtPop))))
          (goto (fun _ => Lab.sqrtPop))))
  | Lab.sqrtPop =>
    pop Stk.sRev (fun v o => { v with o1 := o })
      (branch (fun v => v.o1.isSome)
        (pop Stk.sRev (fun v o => { v with o2 := o })
          (push Stk.sR (fun v => v.o1.getD false)
            (push Stk.sR (fun v => v.o2.getD false)
              (goto (fun _ => Lab.sqrtMkT1)))))
        (load (fun v => { v with b1 := false }) (goto (fun _ => Lab.unpCmp))))
  | Lab.sqrtMkT1 => revStmt Stk.sQ Stk.sU Lab.sqrtMkT1 Lab.sqrtMkT2
  | Lab.sqrtMkT2 =>
    pop Stk.sU (fun v o => { v with o1 := o })
      (branch (fun v => v.o1.isSome)
        (push Stk.sQ (fun v => v.o1.getD false)
          (push Stk.sT (fun v => v.o1.getD false) (goto (fun _ => Lab.sqrtMkT2))))
        (push Stk.sT (fun _ => false)
          (push Stk.sT (fun _ => true)
            (load (fun v => { v with b1 := false }) (goto (fun _ => Lab.sqrtCmp))))))
  | Lab.sqrtCmp => cmpStmt Stk.sR Stk.sT Stk.sU Stk.sX Lab.sqrtCmp Lab.sqrtCmpRestR
  | Lab.sqrtCmpRestR => revStmt Stk.sU Stk.sR Lab.sqrtCmpRestR Lab.sqrtCmpRestT
  | Lab.sqrtCmpRestT => revStmt Stk.sX Stk.sT Lab.sqrtCmpRestT Lab.sqrtBranch
  | Lab.sqrtBranch =>
    branch (fun v => v.b1)
      (push Stk.sQ (fun _ => false) (goto (fun _ => Lab.sqrtClrT)))
      (load (fun v => { v with b2 := false }) (goto (fun _ => Lab.sqrtSub)))
  | Lab.sqrtSub => subStmt Stk.sR Stk.sT Stk.sU Stk.sX Lab.sqrtSub Lab.sqrtSubRestR
  | Lab.sqrtSubRestR => revStmt Stk.sU Stk.sR Lab.sqrtSubRestR Lab.sqrtSubRestT
  | Lab.sqrtSubRestT =>
    pop Stk.sX (fun v o => { v with o1 := o })
      (branch (fun v => v.o1.isSome)
        (goto (fun _ => Lab.sqrtSubRestT))
        (push Stk.sQ (fun _ => true)
          (load (fun v => { v with b2 := false }) (goto (fun _ => Lab.sqrtClrT)))))
  | Lab.sqrtClrT => clearStmt Stk.sT Lab.sqrtClrT Lab.sqrtPop
  | Lab.unpCmp => cmpStmt Stk.sR Stk.sQ Stk.sU Stk.sT Lab.unpCmp Lab.unpCmpRestR
  | Lab.unpCmpRestR => revStmt Stk.sU Stk.sR Lab.unpCmpRestR Lab.unpCmpRestQ
  | Lab.unpCmpRestQ => revStmt Stk.sT Stk.sQ Lab.unpCmpRestQ Lab.unpBranch
  | Lab.unpBranch =>
    branch (fun v => v.b1)
      (goto (fun _ => Lab.unpMov1a))
      (load (fun v => { v with b2 := false }) (goto (fun _ => Lab.unpSub)))
  | Lab.unpSub => subStmt Stk.sR Stk.sQ Stk.sU Stk.sT Lab.unpSub Lab.unpSubRestR
  | Lab.unpSubRestR => revStmt Stk.sU Stk.sR Lab.unpSubRestR Lab.unpSubRestQ
  | Lab.unpSubRestQ => revStmt Stk.sT Stk.sQ Lab.unpSubRestQ Lab.unpMov2a
  | Lab.unpMov1a => revStmt Stk.sR Stk.sT Lab.unpMov1a Lab.unpMov1b
  | Lab.unpMov1b => revStmt Stk.sT Stk.sX Lab.unpMov1b Lab.unpMov1c
  | Lab.unpMov1c => revStmt Stk.sQ Stk.sT Lab.unpMov1c Lab.unpMov1d
  | Lab.unpMov1d => revStmt Stk.sT Stk.sY Lab.unpMov1d Lab.deintPop
  | Lab.unpMov2a => revStmt Stk.sQ Stk.sT Lab.unpMov2a Lab.unpMov2b
  | Lab.unpMov2b => revStmt Stk.sT Stk.sX Lab.unpMov2b Lab.unpMov2c
  | Lab.unpMov2c => revStmt Stk.sR Stk.sT Lab.unpMov2c Lab.unpMov2d
  | Lab.unpMov2d => revStmt Stk.sT Stk.sY Lab.unpMov2d Lab.deintPop
  | Lab.deintPop =>
    pop Stk.sY (fun v o => { v with o1 := o })
      (branch (fun v => v.o1.isSome)
        (pop Stk.sY (fun v _ => v)
          (push Stk.sU (fun v => v.o1.getD false) (goto (fun _ => Lab.deintPop))))
        (load (fun v => { v with b1 := false }) (goto (fun _ => Lab.deintRest))))
  | Lab.deintRest => revStmt Stk.sU Stk.sY Lab.deintRest Lab.pairCmp
  | Lab.pairCmp => cmpStmt Stk.sX Stk.sY Stk.sT Stk.sU Lab.pairCmp Lab.pairCmpRestX
  | Lab.pairCmpRestX => revStmt Stk.sT Stk.sX Lab.pairCmpRestX Lab.pairCmpRestY
  | Lab.pairCmpRestY => revStmt Stk.sU Stk.sY Lab.pairCmpRestY Lab.pairSaveCmp
  | Lab.pairSaveCmp =>
    load (fun v => { v with b3 := v.b1, b1 := false })
      (branch (fun v => v.b3)
        (goto (fun _ => Lab.swap1))
        (goto (fun _ => Lab.copyX1)))
  | Lab.swap1 => revStmt Stk.sX Stk.sT Lab.swap1 Lab.swap2
  | Lab.swap2 => revStmt Stk.sY Stk.sU Lab.swap2 Lab.swap3
  | Lab.swap3 => revStmt Stk.sT Stk.sY Lab.swap3 Lab.swap4
  | Lab.swap4 => revStmt Stk.sU Stk.sX Lab.swap4 Lab.copyX1
  | Lab.copyX1 => revStmt Stk.sX Stk.sT Lab.copyX1 Lab.copyX2
  | Lab.copyX2 => copy2Stmt Stk.sT Stk.sX Stk.sU Lab.copyX2 Lab.copyX3
  | Lab.copyX3 => revStmt Stk.sU Stk.sRev Lab.copyX3 Lab.mulLoop
  | Lab.mulLoop =>
    pop Stk.sRev (fun v o => { v with o1 := o })
      (branch (fun v => v.o1.isSome)
        (push Stk.sOut (fun _ => false)
          (branch (fun v => v.o1.getD false)
            (load (fun v => { v with b2 := false }) (goto (fun _ => Lab.mulAdd)))
            (goto (fun _ => Lab.mulLoop))))
        (load (fun v => { v with b2 := false }) (goto (fun _ => Lab.addY))))
  | Lab.mulAdd => addStmt Stk.sOut Stk.sX Stk.sT Stk.sU Lab.mulAdd Lab.mulAddRestOut
  | Lab.mulAddRestOut => revStmt Stk.sT Stk.sOut Lab.mulAddRestOut Lab.mulAddRestX
  | Lab.mulAddRestX => revStmt Stk.sU Stk.sX Lab.mulAddRestX Lab.mulLoop
  | Lab.addY => addStmt Stk.sOut Stk.sY Stk.sT Stk.sU Lab.addY Lab.addYRestOut
  | Lab.addYRestOut => revStmt Stk.sT Stk.sOut Lab.addYRestOut Lab.addYRestY
  | Lab.addYRestY => revStmt Stk.sU Stk.sY Lab.addYRestY Lab.addXBranch
  | Lab.addXBranch =>
    branch (fun v => v.b3)
      (goto (fun _ => Lab.clrX))
      (load (fun v => { v with b2 := false }) (goto (fun _ => Lab.addX)))
  | Lab.addX => addStmt Stk.sOut Stk.sX Stk.sT Stk.sU Lab.addX Lab.addXRestOut
  | Lab.addXRestOut => revStmt Stk.sT Stk.sOut Lab.addXRestOut Lab.addXRestX
  | Lab.addXRestX => revStmt Stk.sU Stk.sX Lab.addXRestX Lab.clrX
  | Lab.clrX => clearStmt Stk.sX Lab.clrX Lab.clrY
  | Lab.clrY => clearStmt Stk.sY Lab.clrY Lab.strip1
  | Lab.strip1 => revStmt Stk.sOut Stk.sU Lab.strip1 Lab.strip2
  | Lab.strip2 =>
    pop Stk.sU (fun v o => { v with o1 := o })
      (branch (fun v => v.o1 == some false)
        (goto (fun _ => Lab.strip2))
        (branch (fun v => v.o1.isSome)
          (push Stk.sOut (fun v => v.o1.getD false) (goto (fun _ => Lab.strip3)))
          (goto (fun _ => Lab.strip3))))
  | Lab.strip3 =>
    pop Stk.sU (fun v o => { v with o1 := o })
      (branch (fun v => v.o1.isSome)
        (push Stk.sOut (fun v => v.o1.getD false) (goto (fun _ => Lab.strip3)))
        (load (fun _ => {}) halt))

abbrev gTM : FinTM2 where
  K := Stk
  kDecidableEq := inferInstance
  k₀ := Stk.sIn
  k₁ := Stk.sOut
  Γ _ := Bool
  Λ := Lab
  main := Lab.initRev
  σ := Reg
  initialState := {}
  m := gProg

lemma gStep_eq (l : Lab) (v : Reg) (S : Stk → List Bool) :
    gTM.step ⟨some l, v, S⟩ = some (stepAux (gProg l) v S) := rfl

/-! ### Part 4: Generic subroutine execution lemmas for `gTM` -/

abbrev ReachesT (c c' : gTM.Cfg) (m : ℕ) : Prop :=
  Nonempty (EvalsToInTime gTM.step c (some c') m)

lemma eval_one (c c' : gTM.Cfg) (h : gTM.step c = some c') : ReachesT c c' 1 :=
  ⟨⟨⟨1, by rw [Function.iterate_one]; exact h⟩, le_rfl⟩⟩

lemma eval_one_le (c c' : gTM.Cfg) (m : ℕ) (hm : 1 ≤ m) (h : gTM.step c = some c') : ReachesT c c' m := by
  obtain ⟨e⟩ := eval_one c c' h
  exact ⟨⟨e.toEvalsTo, le_trans e.steps_le_m hm⟩⟩

private lemma stk_upd_eq {d : DecidableEq Stk} (S : Stk → List Bool) (a b : Stk) (v : List Bool) :
    @Function.update Stk (fun _ => List Bool) d S a v b = if b = a then v else S b := by
  rw [Subsingleton.elim d inferInstance]
  exact Function.update_apply S a v b

private lemma stk_upd_congr (S₁ S₂ : Stk → List Bool) (h : ∀ k : Stk, S₁ k = S₂ k) : S₁ = S₂ :=
  funext h

private lemma reaches_congr_end {c₁ : gTM.Cfg} {l : Option Lab} {v₁ v₂ : Reg}
    {S₁ S₂ : Stk → List Bool} {m : ℕ}
    (h : ReachesT c₁ ⟨l, v₁, S₁⟩ m) (hv : v₁ = v₂) (hS : ∀ k : Stk, S₁ k = S₂ k) :
    ReachesT c₁ ⟨l, v₂, S₂⟩ m := by
  subst hv
  have : S₁ = S₂ := funext hS
  rwa [this] at h

lemma eval_chain {c₁ c₂ c₃ : gTM.Cfg} {m₁ m₂ m : ℕ}
    (h₁ : ReachesT c₁ c₂ m₁) (h₂ : ReachesT c₂ c₃ m₂) (hm : m₂ + m₁ ≤ m) :
    ReachesT c₁ c₃ m := by
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂⟩ := h₂
  have et := EvalsToInTime.trans gTM.step m₁ m₂ c₁ c₂ (some c₃) e₁ e₂
  exact ⟨⟨et.toEvalsTo, le_trans et.steps_le_m hm⟩⟩

/-- Generic `revStmt` execution: drains `src` onto `dst` reversed in `|src| + 1` steps. -/
lemma run_rev (src dst : Stk) (loop ret : Lab) (hne : src ≠ dst)
    (hm : gProg loop = revStmt src dst loop ret)
    (v : Reg) (S : Stk → List Bool) :
    ReachesT ⟨some loop, v, S⟩
      ⟨some ret, { v with o1 := none },
        Function.update (Function.update S src []) dst ((S src).reverse ++ S dst)⟩
      ((S src).length + 1) := by
  generalize hs : S src = xs
  induction xs generalizing v S with
  | nil =>
    apply eval_one; rw [gStep_eq, hm]; simp only [
      revStmt, stepAux, hs, List.head?_nil, Option.isSome_none, cond_false, List.reverse_nil,
      List.nil_append]
    congr 2; funext k; simp only [stk_upd_eq]; split_ifs <;> subst_vars <;> simp_all
  | cons x xs ih =>
    have hstep : gTM.step ⟨some loop, v, S⟩ =
        some ⟨some loop, { v with o1 := some x },
          Function.update (Function.update S src xs) dst (x :: S dst)⟩ := by
      rw [gStep_eq, hm]; simp only [revStmt, stepAux, hs, List.head?_cons,
        Option.isSome_some, cond_true, Option.getD_some, List.tail_cons]
      congr 2; funext k; simp only [stk_upd_eq]; split_ifs <;> subst_vars <;> simp_all
    have hrest := ih { v with o1 := some x }
      (Function.update (Function.update S src xs) dst (x :: S dst))
      (by simp [stk_upd_eq, hne])
    have hlen : xs.length + 1 + 1 ≤ (S src).length + 1 := by rw [hs]; simp
    have hc : ReachesT ⟨some loop, v, S⟩
        ⟨some ret, { v with o1 := none },
          Function.update (Function.update (Function.update (Function.update S src xs) dst (x :: S dst)) src [])
            dst (xs.reverse ++ x :: S dst)⟩
        ((S src).length + 1) :=
      eval_chain (eval_one _ _ hstep) (by simpa [stk_upd_eq, hne] using hrest) hlen
    have hS : Function.update (Function.update (Function.update (Function.update S src xs) dst (x :: S dst)) src [])
        dst (xs.reverse ++ x :: S dst) =
        Function.update (Function.update S src []) dst ((S src).reverse ++ S dst) := by
      funext k; simp only [stk_upd_eq, hs]; split_ifs <;> simp_all
    rwa [hS, hs] at hc

/-- Generic `copy2Stmt` execution: drains `src` onto `dst1` and `dst2` reversed. -/
lemma run_copy2 (src dst1 dst2 : Stk) (loop ret : Lab)
    (h1 : src ≠ dst1) (h2 : src ≠ dst2) (h12 : dst1 ≠ dst2)
    (hm : gProg loop = copy2Stmt src dst1 dst2 loop ret)
    (v : Reg) (S : Stk → List Bool) :
    ReachesT ⟨some loop, v, S⟩
      ⟨some ret, { v with o1 := none },
        Function.update (Function.update (Function.update S src [])
          dst1 ((S src).reverse ++ S dst1)) dst2 ((S src).reverse ++ S dst2)⟩
      ((S src).length + 1) := by
  generalize hs : S src = xs
  induction xs generalizing v S with
  | nil =>
    apply eval_one; rw [gStep_eq, hm]; simp only [
      copy2Stmt, stepAux, hs, List.head?_nil, Option.isSome_none, cond_false, List.reverse_nil,
      List.nil_append]
    congr 2; funext k; simp only [stk_upd_eq]; split_ifs <;> subst_vars <;> simp_all
  | cons x xs ih =>
    let S' := Function.update (Function.update (Function.update S src xs)
      dst1 (x :: S dst1)) dst2 (x :: S dst2)
    have hstep : gTM.step ⟨some loop, v, S⟩ =
        some ⟨some loop, { v with o1 := some x }, S'⟩ := by
      rw [gStep_eq, hm]; simp only [copy2Stmt, stepAux, hs, List.head?_cons,
        Option.isSome_some, cond_true, Option.getD_some, List.tail_cons, S']
      congr 2; funext k; simp only [stk_upd_eq]; split_ifs <;> subst_vars <;> simp_all
    have hrest := ih { v with o1 := some x } S'
      (by simp [S', stk_upd_eq, h1, h2])
    have hlen : xs.length + 1 + 1 ≤ (S src).length + 1 := by rw [hs]; simp
    have hc : ReachesT ⟨some loop, v, S⟩
        ⟨some ret, { v with o1 := none },
          Function.update (Function.update (Function.update S' src [])
            dst1 (xs.reverse ++ S' dst1)) dst2 (xs.reverse ++ S' dst2)⟩
        ((S src).length + 1) :=
      eval_chain (eval_one _ _ hstep) (by simpa [S', stk_upd_eq, h1, h2] using hrest) hlen
    have hS : Function.update (Function.update (Function.update S' src [])
        dst1 (xs.reverse ++ S' dst1)) dst2 (xs.reverse ++ S' dst2) =
        Function.update (Function.update (Function.update S src [])
          dst1 ((S src).reverse ++ S dst1)) dst2 ((S src).reverse ++ S dst2) := by
      funext k; simp only [hs]
      by_cases hd2 : k = dst2
      · subst hd2; simp [S', stk_upd_eq]
      · by_cases hd1 : k = dst1
        · subst hd1; simp [S', stk_upd_eq, h12]
        · by_cases hsr : k = src
          · subst hsr; simp [S', stk_upd_eq, h2, h1]
          · simp [S', stk_upd_eq, hd2, hd1, hsr]
    rwa [hS, hs] at hc

/-- Generic `clearStmt` execution: clears `src` in `|src| + 1` steps. -/
lemma run_clear (src : Stk) (loop ret : Lab)
    (hm : gProg loop = clearStmt src loop ret)
    (v : Reg) (S : Stk → List Bool) :
    ReachesT ⟨some loop, v, S⟩
      ⟨some ret, { v with o1 := none }, Function.update S src []⟩
      ((S src).length + 1) := by
  generalize hs : S src = xs
  induction xs generalizing v S with
  | nil =>
    apply eval_one; rw [gStep_eq, hm]; simp only [
      clearStmt, stepAux, hs, List.head?_nil, Option.isSome_none, cond_false]
    congr 2
  | cons x xs ih =>
    have hstep : gTM.step ⟨some loop, v, S⟩ =
        some ⟨some loop, { v with o1 := some x }, Function.update S src xs⟩ := by
      rw [gStep_eq, hm]; simp only [clearStmt, stepAux, hs, List.head?_cons,
        Option.isSome_some, cond_true, List.tail_cons]
      congr 2
    have hrest := ih { v with o1 := some x } (Function.update S src xs) (by simp [stk_upd_eq])
    have hlen : xs.length + 1 + 1 ≤ (S src).length + 1 := by rw [hs]; simp
    have hc : ReachesT ⟨some loop, v, S⟩
        ⟨some ret, { v with o1 := none }, Function.update (Function.update S src xs) src []⟩
        ((S src).length + 1) :=
      eval_chain (eval_one _ _ hstep) (by simpa [stk_upd_eq] using hrest) hlen
    have hS : Function.update (Function.update S src xs) src [] = Function.update S src [] := by
      funext k; simp only [stk_upd_eq]; split_ifs <;> rfl
    rwa [hS, hs] at hc

/-- Bit-level comparison step on `(val l₁, val l₂)`. -/
def cmpAux : List Bool → List Bool → Bool → Bool
  | [], [], b => b
  | [], d2 :: t2, b => cmpAux [] t2 (if false == d2 then b else d2)
  | d1 :: t1, [], b => cmpAux t1 [] (if d1 == false then b else false)
  | d1 :: t1, d2 :: t2, b => cmpAux t1 t2 (if d1 == d2 then b else d2)

lemma cmpAux_spec (l₁ l₂ : List Bool) (b : Bool) :
    cmpAux l₁ l₂ b = true ↔ (val l₁ < val l₂ ∨ (val l₁ = val l₂ ∧ b = true)) := by
  induction n : max l₁.length l₂.length generalizing l₁ l₂ b with
  | zero =>
    have h1 : l₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : l₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h1; subst h2; simp [cmpAux]
  | succ k ih =>
    cases l₁ <;> cases l₂
    · simp at n
    · rename_i d2 t2
      have hk : max ([] : List Bool).length t2.length = k := by simp only [List.length_nil, List.length_cons] at n ⊢; omega
      simp only [cmpAux, val_nil, val_cons]
      rw [ih [] t2 (if false == d2 then b else d2) hk]
      cases d2
      · simp [Bool.toNat_false, eq_comm]
      · simp [Bool.toNat_true]; omega
    · rename_i d1 t1
      have hk : max t1.length ([] : List Bool).length = k := by simp only [List.length_nil, List.length_cons] at n ⊢; omega
      simp only [cmpAux, val_nil, val_cons]
      rw [ih t1 [] (if d1 == false then b else false) hk]
      cases d1 <;> simp [Bool.toNat_false, Bool.toNat_true] <;> constructor <;> intro h <;> first | exact Or.inl (by omega) | exact Or.inr ⟨by omega, by simp_all⟩ | (rcases h with h | ⟨h1, h2⟩ <;> omega)
    · rename_i d1 t1 d2 t2
      have hk : max t1.length t2.length = k := by simp at n; omega
      simp only [cmpAux, val_cons]
      rw [ih t1 t2 (if d1 == d2 then b else d2) hk]
      cases d1 <;> cases d2 <;> simp <;> constructor <;> intro h <;> first | exact Or.inl (by omega) | exact Or.inr ⟨by omega, by simp_all⟩ | (rcases h with h | ⟨h1, h2⟩ <;> omega)

lemma run_cmp (s1 s2 t1 t2 : Stk) (loop ret : Lab)
    (hs12 : s1 ≠ s2) (hs1t1 : s1 ≠ t1) (hs1t2 : s1 ≠ t2)
    (hs2t1 : s2 ≠ t1) (hs2t2 : s2 ≠ t2) (ht12 : t1 ≠ t2)
    (hm : gProg loop = cmpStmt s1 s2 t1 t2 loop ret)
    (v : Reg) (S : Stk → List Bool) :
    ReachesT ⟨some loop, v, S⟩
      ⟨some ret, { v with b1 := cmpAux (S s1) (S s2) v.b1, o1 := none, o2 := none },
        Function.update (Function.update (Function.update (Function.update S s1 []) s2 [])
          t1 ((S s1).reverse ++ S t1)) t2 ((S s2).reverse ++ S t2)⟩
      (max (S s1).length (S s2).length + 1) := by
  generalize hn : max (S s1).length (S s2).length = n
  induction n generalizing v S with
  | zero =>
    have h1 : S s1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : S s2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    apply eval_one; rw [gStep_eq, hm]; simp only [
      cmpStmt, stepAux, h1, stk_upd_eq, hs12.symm, if_false, h2, List.head?_nil, Option.isSome_none,
      Bool.false_or, cond_false, cmpAux, List.reverse_nil, List.nil_append]
    congr 2; funext k; simp only [stk_upd_eq]; split_ifs <;> subst_vars <;> simp_all
  | succ k ih =>
    have hne : (S s1).head?.isSome || (S s2).head?.isSome = true := by
      cases ha : S s1 <;> cases hb : S s2
      · simp [ha, hb] at hn
      · simp
      · simp
      · simp
    let o1 := (S s1).head?
    let o2 := (S s2).head?
    let nb1 := if o1.getD false == o2.getD false then v.b1 else o2.getD false
    let S₁ := Function.update (Function.update S s1 (S s1).tail) s2 (S s2).tail
    let S₂ := o1.elim S₁ (fun b => Function.update S₁ t1 (b :: S₁ t1))
    let S₃ := o2.elim S₂ (fun b => Function.update S₂ t2 (b :: S₂ t2))
    have hstep : gTM.step ⟨some loop, v, S⟩ =
        some ⟨some loop, { v with b1 := nb1, o1 := o1, o2 := o2 }, S₃⟩ := by
      rw [gStep_eq, hm]
      cases ha : S s1 <;> cases hb : S s2
      · simp [ha, hb] at hn
      all_goals
        simp only [cmpStmt, stepAux, o1, o2, nb1, S₁, S₂, S₃, Option.elim, stk_upd_eq, hs12.symm, if_false,
          List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons,
          Option.isSome_none, Option.isSome_some, Option.getD_none, Option.getD_some,
          Bool.false_or, Bool.true_or, Bool.or_true, cond_true, cond_false, ha, hb]
        congr 2
    have hS3_s1 : S₃ s1 = (S s1).tail := by
      have h : S₃ s1 = if s1 = t2 then o2.elim (S₁ t2) (fun c => c :: S₁ t2) else if s1 = t1 then o1.elim (S₁ t1) (fun d => d :: S₁ t1) else S₁ s1 := by
        dsimp only [S₃, S₂]; cases h1 : o1 <;> cases h2 : o2 <;> simp [Option.elim, stk_upd_eq, ht12, ht12.symm, hs1t2, hs1t1]
      rw [h, if_neg hs1t2, if_neg hs1t1]; simp [S₁, stk_upd_eq, hs12]
    have hS3_s2 : S₃ s2 = (S s2).tail := by
      have h : S₃ s2 = if s2 = t2 then o2.elim (S₁ t2) (fun c => c :: S₁ t2) else if s2 = t1 then o1.elim (S₁ t1) (fun d => d :: S₁ t1) else S₁ s2 := by
        dsimp only [S₃, S₂]; cases h1 : o1 <;> cases h2 : o2 <;> simp [Option.elim, stk_upd_eq, ht12, ht12.symm, hs2t2, hs2t1]
      rw [h, if_neg hs2t2, if_neg hs2t1]; simp [S₁, stk_upd_eq]
    have hS3_app : ∀ (f : Stk → List Bool) (a b : Option Bool) (x : Stk),
        b.elim (a.elim f (fun d => Function.update f t1 (d :: f t1)))
          (fun c => Function.update (a.elim f (fun d => Function.update f t1 (d :: f t1))) t2
            (c :: (a.elim f (fun d => Function.update f t1 (d :: f t1))) t2)) x =
        if x = t2 then b.elim (f t2) (fun c => c :: f t2)
        else if x = t1 then a.elim (f t1) (fun d => d :: f t1)
        else f x := by
      intro f a b x; cases a <;> cases b <;> simp [stk_upd_eq, ht12, ht12.symm] <;> split_ifs <;> simp_all
    have hS3_t1 : S₃ t1 = o1.elim (S t1) (fun b => b :: S t1) := by
      have h := hS3_app S₁ o1 o2 t1
      have hf1 : S₁ t1 = S t1 := by simp [S₁, stk_upd_eq, hs2t1.symm, hs1t1.symm]
      change (o2.elim _ _ : Stk → List Bool) t1 = _
      rw [h, if_neg ht12, if_pos rfl, hf1]
    have hS3_t2 : S₃ t2 = o2.elim (S t2) (fun b => b :: S t2) := by
      have h := hS3_app S₁ o1 o2 t2
      have hf2 : S₁ t2 = S t2 := by simp [S₁, stk_upd_eq, hs2t2.symm, hs1t2.symm]
      change (o2.elim _ _ : Stk → List Bool) t2 = _
      rw [h, if_pos rfl, hf2]
    have hmax : max (S₃ s1).length (S₃ s2).length = k := by
      rw [hS3_s1, hS3_s2]
      cases ha : S s1 <;> cases hb : S s2 <;> simp [ha, hb] at hn ⊢ <;> omega
    have hrest := ih { v with b1 := nb1, o1 := o1, o2 := o2 } S₃ hmax
    have hc := eval_chain (eval_one _ _ hstep) hrest (Nat.le_refl _)
    have hcmp_eq : cmpAux (S₃ s1) (S₃ s2) nb1 = cmpAux (S s1) (S s2) v.b1 := by
      rw [hS3_s1, hS3_s2]
      cases ha : S s1 <;> cases hb : S s2 <;> simp [cmpAux, o1, o2, nb1, ha, hb]
    have hstk_eq : ∀ x : Stk,
        Function.update (Function.update (Function.update (Function.update S₃ s1 []) s2 [])
          t1 ((S₃ s1).reverse ++ S₃ t1)) t2 ((S₃ s2).reverse ++ S₃ t2) x =
        Function.update (Function.update (Function.update (Function.update S s1 []) s2 [])
          t1 ((S s1).reverse ++ S t1)) t2 ((S s2).reverse ++ S t2) x := by
      intro x
      by_cases hx1 : x = t2
      · subst hx1; simp only [stk_upd_eq, if_true, hS3_s2, hS3_t2]
        cases hb : S s2 <;> simp [o2, hb, List.reverse_cons, List.append_assoc]
      · by_cases hx2 : x = t1
        · subst hx2; simp only [stk_upd_eq, ht12, if_false, if_true, hS3_s1, hS3_t1]
          cases ha : S s1 <;> simp [o1, ha, List.reverse_cons, List.append_assoc]
        · by_cases hx3 : x = s2
          · subst hx3; simp [stk_upd_eq, hs2t2, hs2t1]
          · by_cases hx4 : x = s1
            · subst hx4; simp [stk_upd_eq, hs1t2, hs1t1, hs12]
            · simp only [stk_upd_eq, hx1, hx2, hx3, hx4, if_false]
              have h := hS3_app S₁ o1 o2 x
              change (o2.elim _ _ : Stk → List Bool) x = _
              rw [h, if_neg hx1, if_neg hx2]
              simp [S₁, stk_upd_eq, hx3, hx4]
    exact reaches_congr_end hc (by dsimp only; rw [hcmp_eq]) hstk_eq

/-- Bit-level subtraction accumulator (produces reversed diff list). -/
def subRev : List Bool → List Bool → Bool → List Bool → List Bool
  | [], [], _, acc => acc
  | [], d2 :: t2, br, acc =>
    subRev [] t2 (decide (0 < d2.toNat + br.toNat)) (decide ((2 - d2.toNat - br.toNat) % 2 = 1) :: acc)
  | d1 :: t1, [], br, acc =>
    subRev t1 [] (decide (d1.toNat < br.toNat)) (decide ((d1.toNat + 2 - br.toNat) % 2 = 1) :: acc)
  | d1 :: t1, d2 :: t2, br, acc =>
    subRev t1 t2 (decide (d1.toNat < d2.toNat + br.toNat))
      (decide ((d1.toNat + 2 - d2.toNat - br.toNat) % 2 = 1) :: acc)

lemma subRev_spec (l₁ l₂ acc : List Bool) (br : Bool)
    (h : val l₂ + br.toNat ≤ val l₁) :
    val (subRev l₁ l₂ br acc).reverse =
      val acc.reverse + 2 ^ acc.length * (val l₁ - val l₂ - br.toNat) ∧
    (subRev l₁ l₂ br acc).length = acc.length + max l₁.length l₂.length := by
  induction n : max l₁.length l₂.length generalizing l₁ l₂ acc br with
  | zero =>
    have h1 : l₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : l₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h1; subst h2
    have hbr : br = false := by cases br <;> simp at h ⊢
    subst hbr; simp [subRev]
  | succ k ih =>
    have hstep : ∀ d1 d2 : Bool, ∀ t1 t2 : List Bool,
        max t1.length t2.length = k →
        val (d2 :: t2) + br.toNat ≤ val (d1 :: t1) →
        val (subRev t1 t2 (decide (d1.toNat < d2.toNat + br.toNat))
          (decide ((d1.toNat + 2 - d2.toNat - br.toNat) % 2 = 1) :: acc)).reverse =
          val acc.reverse + 2 ^ acc.length * (val (d1 :: t1) - val (d2 :: t2) - br.toNat) ∧
        (subRev t1 t2 (decide (d1.toNat < d2.toNat + br.toNat))
          (decide ((d1.toNat + 2 - d2.toNat - br.toNat) % 2 = 1) :: acc)).length = acc.length + (k + 1) := by
      intro d1 d2 t1 t2 hk hle
      have hle' : val t2 + (decide (d1.toNat < d2.toNat + br.toNat)).toNat ≤ val t1 := by
        cases d1 <;> cases d2 <;> cases br <;> simp at hle ⊢ <;> omega
      obtain ⟨hv, hl⟩ := ih t1 t2 (decide ((d1.toNat + 2 - d2.toNat - br.toNat) % 2 = 1) :: acc)
        (decide (d1.toNat < d2.toNat + br.toNat)) hle' hk
      refine ⟨?_, by simp at hl; omega⟩
      rw [hv]
      simp only [List.reverse_cons, val_append, val_cons, val_nil, List.length_reverse,
        List.length_cons, pow_succ]
      have hbit : (decide ((d1.toNat + 2 - d2.toNat - br.toNat) % 2 = 1)).toNat +
          2 * (val t1 - val t2 - (decide (d1.toNat < d2.toNat + br.toNat)).toNat) =
          val (d1 :: t1) - val (d2 :: t2) - br.toNat := by
        cases d1 <;> cases d2 <;> cases br <;> simp at hle ⊢ <;> omega
      calc val acc.reverse + 2 ^ acc.length *
              (decide ((d1.toNat + 2 - d2.toNat - br.toNat) % 2 = 1)).toNat +
            2 ^ acc.length * 2 * (val t1 - val t2 - (decide (d1.toNat < d2.toNat + br.toNat)).toNat)
          = val acc.reverse + 2 ^ acc.length *
              ((decide ((d1.toNat + 2 - d2.toNat - br.toNat) % 2 = 1)).toNat +
                2 * (val t1 - val t2 - (decide (d1.toNat < d2.toNat + br.toNat)).toNat)) := by ring
        _ = val acc.reverse + 2 ^ acc.length * (val (d1 :: t1) - val (d2 :: t2) - br.toNat) := by rw [hbit]
    cases ha : l₁ <;> cases hb : l₂
    · simp [ha, hb] at n
    · rename_i d2 t2; subst ha; subst hb
      have hk : max ([] : List Bool).length t2.length = k := by simp at n ⊢; omega
      simpa [subRev] using hstep false d2 [] t2 hk (by simpa using h)
    · rename_i d1 t1; subst ha; subst hb
      have hk : max t1.length ([] : List Bool).length = k := by simp at n ⊢; omega
      simpa [subRev] using hstep d1 false t1 [] hk (by simpa using h)
    · rename_i d1 t1 d2 t2; subst ha; subst hb
      have hk : max t1.length t2.length = k := by simp at n; omega
      simpa [subRev] using hstep d1 d2 t1 t2 hk h

lemma run_sub (s1 s2 t1 t2 : Stk) (loop ret : Lab)
    (hs12 : s1 ≠ s2) (hs1t1 : s1 ≠ t1) (hs1t2 : s1 ≠ t2)
    (hs2t1 : s2 ≠ t1) (hs2t2 : s2 ≠ t2) (ht12 : t1 ≠ t2)
    (hm : gProg loop = subStmt s1 s2 t1 t2 loop ret)
    (v : Reg) (S : Stk → List Bool) :
    ∃ v' : Reg,
      v'.b3 = v.b3 ∧
      ReachesT ⟨some loop, v, S⟩
        ⟨some ret, v',
          Function.update (Function.update (Function.update (Function.update S s1 []) s2 [])
            t1 (subRev (S s1) (S s2) v.b2 (S t1))) t2 ((S s2).reverse ++ S t2)⟩
        (max (S s1).length (S s2).length + 1) := by
  generalize hn : max (S s1).length (S s2).length = n
  induction n generalizing v S with
  | zero =>
    have h1 : S s1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : S s2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    refine ⟨{ v with o1 := none, o2 := none }, rfl, eval_one _ _ ?_⟩
    rw [gStep_eq, hm]; simp only [
      subStmt, stepAux, h1, stk_upd_eq, hs12.symm, if_false, h2, List.head?_nil, Option.isSome_none,
      Bool.false_or, cond_false, subRev, List.reverse_nil, List.nil_append]
    congr 2; funext k; simp only [stk_upd_eq]; split_ifs <;> subst_vars <;> simp_all
  | succ k ih =>
    let o1 := (S s1).head?
    let o2 := (S s2).head?
    let d1 := (o1.getD false).toNat
    let d2 := (o2.getD false).toNat
    let out := decide ((d1 + 2 - d2 - v.b2.toNat) % 2 = 1)
    let nbr := decide (d1 < d2 + v.b2.toNat)
    let S₁ := Function.update (Function.update S s1 (S s1).tail) s2 (S s2).tail
    let S₂ := Function.update S₁ t1 (out :: S₁ t1)
    let S₃ := match o2 with | some b => Function.update S₂ t2 (b :: S₂ t2) | none => S₂
    let v1 : Reg := { v with o1 := o1, o2 := o2, b1 := out, b2 := nbr }
    have hstep : gTM.step ⟨some loop, v, S⟩ = some ⟨some loop, v1, S₃⟩ := by
      rw [gStep_eq, hm]
      cases ha : S s1 <;> cases hb : S s2
      · simp [ha, hb] at hn
      all_goals
        simp only [subStmt, stepAux, o1, o2, d1, d2, out, nbr, v1, S₁, S₂, S₃,
          stk_upd_eq, hs12.symm, if_false, ha, hb,
          List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons,
          Option.isSome_none, Option.isSome_some, Option.getD_none, Option.getD_some,
          Bool.false_or, Bool.true_or, Bool.or_true, cond_true, cond_false]
        congr 2
    have hS3_s1 : S₃ s1 = (S s1).tail := by
      dsimp only [S₃, S₂, S₁]; cases o2 <;> simp [stk_upd_eq, hs1t2, hs1t1, hs12]
    have hS3_s2 : S₃ s2 = (S s2).tail := by
      dsimp only [S₃, S₂, S₁]; cases o2 <;> simp [stk_upd_eq, hs2t2, hs2t1]
    have hS3_t1 : S₃ t1 = out :: S t1 := by
      dsimp only [S₃, S₂, S₁]; cases o2 <;> simp [stk_upd_eq, ht12, hs2t1.symm, hs1t1.symm]
    have hS3_t2 : S₃ t2 = (match o2 with | some b => b :: S t2 | none => S t2) := by
      dsimp only [S₃, S₂, S₁]; cases o2 <;> simp [stk_upd_eq, ht12.symm, hs2t2.symm, hs1t2.symm]
    have hmax : max (S₃ s1).length (S₃ s2).length = k := by
      rw [hS3_s1, hS3_s2]
      cases ha : S s1 <;> cases hb : S s2 <;> simp [ha, hb] at hn ⊢ <;> omega
    obtain ⟨v', hb3, hrest⟩ := ih v1 S₃ hmax
    have hc := eval_chain (eval_one _ _ hstep) hrest (Nat.le_refl _)
    have hsub_eq : subRev (S₃ s1) (S₃ s2) nbr (S₃ t1) = subRev (S s1) (S s2) v.b2 (S t1) := by
      rw [hS3_s1, hS3_s2, hS3_t1]
      cases ha : S s1 <;> cases hb : S s2
      · simp [ha, hb] at hn
      · rename_i b2 t2; cases hv : v.b2 <;> cases b2 <;> simp [subRev, o1, o2, d1, d2, out, nbr, ha, hb, hv]
      · rename_i b1 t1; cases hv : v.b2 <;> cases b1 <;> simp [subRev, o1, o2, d1, d2, out, nbr, ha, hb, hv]
      · rename_i b1 t1 b2 t2; cases hv : v.b2 <;> cases b1 <;> cases b2 <;> simp [subRev, o1, o2, d1, d2, out, nbr, ha, hb, hv]
    have hstk_eq : ∀ x : Stk,
        Function.update (Function.update (Function.update (Function.update S₃ s1 []) s2 [])
          t1 (subRev (S₃ s1) (S₃ s2) nbr (S₃ t1))) t2 ((S₃ s2).reverse ++ S₃ t2) x =
        Function.update (Function.update (Function.update (Function.update S s1 []) s2 [])
          t1 (subRev (S s1) (S s2) v.b2 (S t1))) t2 ((S s2).reverse ++ S t2) x := by
      intro x
      by_cases hx1 : x = t2
      · subst hx1; simp only [stk_upd_eq, if_true, hS3_s2, hS3_t2]
        cases hb : S s2 <;> simp [o2, hb]
      · by_cases hx2 : x = t1
        · subst hx2; simp only [stk_upd_eq, ht12, if_false, if_true, hsub_eq]
        · by_cases hx3 : x = s2
          · subst hx3; simp [stk_upd_eq, hs2t2, hs2t1]
          · by_cases hx4 : x = s1
            · subst hx4; simp [stk_upd_eq, hs1t2, hs1t1, hs12]
            · simp only [stk_upd_eq, hx1, hx2, hx3, hx4, if_false]
              dsimp only [S₃, S₂, S₁, o2]
              cases S s2 <;> simp [stk_upd_eq, hx1, hx2, hx3, hx4]
    exact ⟨v', hb3, reaches_congr_end hc rfl hstk_eq⟩

/-- Bit-level addition accumulator (produces reversed sum list). -/
def addRev : List Bool → List Bool → Bool → List Bool → List Bool
  | [], [], false, acc => acc
  | [], [], true, acc => true :: acc
  | [], d2 :: t2, c, acc =>
    addRev [] t2 (decide (2 ≤ d2.toNat + c.toNat)) (decide ((d2.toNat + c.toNat) % 2 = 1) :: acc)
  | d1 :: t1, [], c, acc =>
    addRev t1 [] (decide (2 ≤ d1.toNat + c.toNat)) (decide ((d1.toNat + c.toNat) % 2 = 1) :: acc)
  | d1 :: t1, d2 :: t2, c, acc =>
    addRev t1 t2 (decide (2 ≤ d1.toNat + d2.toNat + c.toNat))
      (decide ((d1.toNat + d2.toNat + c.toNat) % 2 = 1) :: acc)

lemma addRev_spec (l₁ l₂ acc : List Bool) (c : Bool) :
    val (addRev l₁ l₂ c acc).reverse =
      val acc.reverse + 2 ^ acc.length * (val l₁ + val l₂ + c.toNat) ∧
    (addRev l₁ l₂ c acc).length ≤ acc.length + max l₁.length l₂.length + 1 := by
  induction n : max l₁.length l₂.length generalizing l₁ l₂ acc c with
  | zero =>
    have h1 : l₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : l₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h1; subst h2
    cases c <;> simp [addRev, val_append]
  | succ k ih =>
    have hstep : ∀ d1 d2 : Bool, ∀ t1 t2 : List Bool,
        max t1.length t2.length = k →
        val (addRev t1 t2 (decide (2 ≤ d1.toNat + d2.toNat + c.toNat))
          (decide ((d1.toNat + d2.toNat + c.toNat) % 2 = 1) :: acc)).reverse =
          val acc.reverse + 2 ^ acc.length * (val (d1 :: t1) + val (d2 :: t2) + c.toNat) ∧
        (addRev t1 t2 (decide (2 ≤ d1.toNat + d2.toNat + c.toNat))
          (decide ((d1.toNat + d2.toNat + c.toNat) % 2 = 1) :: acc)).length ≤ acc.length + (k + 1) + 1 := by
      intro d1 d2 t1 t2 hk
      obtain ⟨hv, hl⟩ := ih t1 t2 (decide ((d1.toNat + d2.toNat + c.toNat) % 2 = 1) :: acc)
        (decide (2 ≤ d1.toNat + d2.toNat + c.toNat)) hk
      refine ⟨?_, by simp at hl; omega⟩
      rw [hv]
      simp only [List.reverse_cons, val_append, val_cons, val_nil, List.length_reverse,
        List.length_cons, pow_succ]
      have hbit : (decide ((d1.toNat + d2.toNat + c.toNat) % 2 = 1)).toNat +
          2 * (decide (2 ≤ d1.toNat + d2.toNat + c.toNat)).toNat =
          d1.toNat + d2.toNat + c.toNat := by
        cases d1 <;> cases d2 <;> cases c <;> decide
      have hsum : (decide ((d1.toNat + d2.toNat + c.toNat) % 2 = 1)).toNat +
          2 * (val t1 + val t2 + (decide (2 ≤ d1.toNat + d2.toNat + c.toNat)).toNat) =
          val (d1 :: t1) + val (d2 :: t2) + c.toNat := by
        simp only [val_cons]; linarith
      calc val acc.reverse + 2 ^ acc.length *
              (decide ((d1.toNat + d2.toNat + c.toNat) % 2 = 1)).toNat +
            2 ^ acc.length * 2 * (val t1 + val t2 + (decide (2 ≤ d1.toNat + d2.toNat + c.toNat)).toNat)
          = val acc.reverse + 2 ^ acc.length *
              ((decide ((d1.toNat + d2.toNat + c.toNat) % 2 = 1)).toNat +
                2 * (val t1 + val t2 + (decide (2 ≤ d1.toNat + d2.toNat + c.toNat)).toNat)) := by ring
        _ = val acc.reverse + 2 ^ acc.length * (val (d1 :: t1) + val (d2 :: t2) + c.toNat) := by rw [hsum]
    cases ha : l₁ <;> cases hb : l₂
    · simp [ha, hb] at n
    · rename_i d2 t2; subst ha; subst hb
      have hk : max ([] : List Bool).length t2.length = k := by simp at n ⊢; omega
      simpa [addRev] using hstep false d2 [] t2 hk
    · rename_i d1 t1; subst ha; subst hb
      have hk : max t1.length ([] : List Bool).length = k := by simp at n ⊢; omega
      simpa [addRev] using hstep d1 false t1 [] hk
    · rename_i d1 t1 d2 t2; subst ha; subst hb
      have hk : max t1.length t2.length = k := by simp at n; omega
      simpa [addRev] using hstep d1 d2 t1 t2 hk

lemma run_add (s1 s2 t1 t2 : Stk) (loop ret : Lab)
    (hs12 : s1 ≠ s2) (hs1t1 : s1 ≠ t1) (hs1t2 : s1 ≠ t2)
    (hs2t1 : s2 ≠ t1) (hs2t2 : s2 ≠ t2) (ht12 : t1 ≠ t2)
    (hm : gProg loop = addStmt s1 s2 t1 t2 loop ret)
    (v : Reg) (S : Stk → List Bool) :
    ∃ v' : Reg,
      v'.b3 = v.b3 ∧
      ReachesT ⟨some loop, v, S⟩
        ⟨some ret, v',
          Function.update (Function.update (Function.update (Function.update S s1 []) s2 [])
            t1 (addRev (S s1) (S s2) v.b2 (S t1))) t2 ((S s2).reverse ++ S t2)⟩
        (max (S s1).length (S s2).length + 1) := by
  generalize hn : max (S s1).length (S s2).length = n
  induction n generalizing v S with
  | zero =>
    have h1 : S s1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : S s2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    cases hc : v.b2
    · refine ⟨{ v with o1 := none, o2 := none }, rfl, eval_one _ _ ?_⟩
      rw [gStep_eq, hm]; simp only [
        addStmt, stepAux, h1, stk_upd_eq, hs12.symm, if_false, h2, hc, List.head?_nil, Option.isSome_none, Bool.false_or, cond_false,
        addRev, List.reverse_nil, List.nil_append]
      congr 2; funext k; simp only [stk_upd_eq]; split_ifs <;> subst_vars <;> simp_all
    · refine ⟨{ v with o1 := none, o2 := none, b2 := false }, rfl, eval_one _ _ ?_⟩
      rw [gStep_eq, hm]; simp only [
        addStmt, stepAux, h1, stk_upd_eq, hs12.symm, if_false, h2, hc, List.head?_nil, Option.isSome_none, Bool.false_or, cond_false,
        cond_true, addRev, List.reverse_nil, List.nil_append]
      congr 2; funext k; simp only [stk_upd_eq]; split_ifs <;> subst_vars <;> simp_all
  | succ k ih =>
    let o1 := (S s1).head?
    let o2 := (S s2).head?
    let s := (o1.getD false).toNat + (o2.getD false).toNat + v.b2.toNat
    let out := decide (s % 2 = 1)
    let nc := decide (2 ≤ s)
    let S₁ := Function.update (Function.update S s1 (S s1).tail) s2 (S s2).tail
    let S₂ := Function.update S₁ t1 (out :: S₁ t1)
    let S₃ := match o2 with | some b => Function.update S₂ t2 (b :: S₂ t2) | none => S₂
    let v1 : Reg := { v with o1 := o1, o2 := o2, b1 := out, b2 := nc }
    have hstep : gTM.step ⟨some loop, v, S⟩ = some ⟨some loop, v1, S₃⟩ := by
      rw [gStep_eq, hm]
      cases ha : S s1 <;> cases hb : S s2
      · simp [ha, hb] at hn
      all_goals
        simp only [addStmt, stepAux, o1, o2, s, out, nc, v1, S₁, S₂, S₃,
          stk_upd_eq, hs12.symm, if_false, ha, hb,
          List.head?_nil, List.head?_cons, List.tail_nil, List.tail_cons,
          Option.isSome_none, Option.isSome_some, Option.getD_none, Option.getD_some,
          Bool.false_or, Bool.true_or, Bool.or_true, cond_true, cond_false]
        congr 2
    have hS3_s1 : S₃ s1 = (S s1).tail := by
      dsimp only [S₃, S₂, S₁]; cases o2 <;> simp [stk_upd_eq, hs1t2, hs1t1, hs12]
    have hS3_s2 : S₃ s2 = (S s2).tail := by
      dsimp only [S₃, S₂, S₁]; cases o2 <;> simp [stk_upd_eq, hs2t2, hs2t1]
    have hS3_t1 : S₃ t1 = out :: S t1 := by
      dsimp only [S₃, S₂, S₁]; cases o2 <;> simp [stk_upd_eq, ht12, hs2t1.symm, hs1t1.symm]
    have hS3_t2 : S₃ t2 = (match o2 with | some b => b :: S t2 | none => S t2) := by
      dsimp only [S₃, S₂, S₁]; cases o2 <;> simp [stk_upd_eq, ht12.symm, hs2t2.symm, hs1t2.symm]
    have hmax : max (S₃ s1).length (S₃ s2).length = k := by
      rw [hS3_s1, hS3_s2]
      cases ha : S s1 <;> cases hb : S s2 <;> simp [ha, hb] at hn ⊢ <;> omega
    obtain ⟨v', hb3, hrest⟩ := ih v1 S₃ hmax
    have hc := eval_chain (eval_one _ _ hstep) hrest (Nat.le_refl _)
    have hadd_eq : addRev (S₃ s1) (S₃ s2) nc (S₃ t1) = addRev (S s1) (S s2) v.b2 (S t1) := by
      rw [hS3_s1, hS3_s2, hS3_t1]
      cases ha : S s1 <;> cases hb : S s2
      · simp [ha, hb] at hn
      · rename_i b2 t2; cases hv : v.b2 <;> cases b2 <;> simp [addRev, o1, o2, s, out, nc, ha, hb, hv]
      · rename_i b1 t1; cases hv : v.b2 <;> cases b1 <;> simp [addRev, o1, o2, s, out, nc, ha, hb, hv]
      · rename_i b1 t1 b2 t2; cases hv : v.b2 <;> cases b1 <;> cases b2 <;> simp [addRev, o1, o2, s, out, nc, ha, hb, hv]
    have hstk_eq : ∀ x : Stk,
        Function.update (Function.update (Function.update (Function.update S₃ s1 []) s2 [])
          t1 (addRev (S₃ s1) (S₃ s2) nc (S₃ t1))) t2 ((S₃ s2).reverse ++ S₃ t2) x =
        Function.update (Function.update (Function.update (Function.update S s1 []) s2 [])
          t1 (addRev (S s1) (S s2) v.b2 (S t1))) t2 ((S s2).reverse ++ S t2) x := by
      intro x
      by_cases hx1 : x = t2
      · subst hx1; simp only [stk_upd_eq, if_true, hS3_s2, hS3_t2]
        cases hb : S s2 <;> simp [o2, hb]
      · by_cases hx2 : x = t1
        · subst hx2; simp only [stk_upd_eq, ht12, if_false, if_true, hadd_eq]
        · by_cases hx3 : x = s2
          · subst hx3; simp [stk_upd_eq, hs2t2, hs2t1]
          · by_cases hx4 : x = s1
            · subst hx4; simp [stk_upd_eq, hs1t2, hs1t1, hs12]
            · simp only [stk_upd_eq, hx1, hx2, hx3, hx4, if_false]
              dsimp only [S₃, S₂, S₁, o2]
              cases S s2 <;> simp [stk_upd_eq, hx1, hx2, hx3, hx4]
    exact ⟨v', hb3, reaches_congr_end hc rfl hstk_eq⟩

/-- Helper to build a stack function explicitly. -/
def mkS (sIn sRev sQ sR sX sY sT sU sOut : List Bool) : Stk → List Bool
  | Stk.sIn => sIn | Stk.sRev => sRev | Stk.sQ => sQ | Stk.sR => sR
  | Stk.sX => sX | Stk.sY => sY | Stk.sT => sT | Stk.sU => sU | Stk.sOut => sOut

/-! ### Part 5: Phase-by-phase verification of `gTM` -/

lemma phase_initRev (xs rev : List Bool) (p : Bool) (v : Reg) (hb : v.b1 = p) :
    ReachesT
      ⟨some Lab.initRev, v, mkS xs rev [] [] [] [] [] [] []⟩
      ⟨some Lab.sqrtPop, { v with b1 := false, o1 := none },
        mkS [] (if xor p (xs.length % 2 == 1) then false :: (xs.reverse ++ rev)
                else xs.reverse ++ rev) [] [] [] [] [] [] []⟩
      (xs.length + 1) := by
  induction xs generalizing rev p v with
  | nil =>
    cases p
    · apply eval_one; rw [gStep_eq]; simp only [gProg, stepAux, mkS, hb, List.head?_nil, Option.isSome_none, cond_false, List.length_nil, Nat.zero_mod, beq_iff_eq, List.reverse_nil, List.nil_append]; congr 2; funext k; cases k <;> simp [mkS]
    · apply eval_one; rw [gStep_eq]; simp only [gProg,
        stepAux, mkS, hb, List.head?_nil, Option.isSome_none, cond_false, cond_true,
        List.length_nil, Nat.zero_mod, beq_iff_eq, List.reverse_nil, List.nil_append]
      congr 2; funext k; cases k <;> simp [mkS]
  | cons x xs ih =>
    have hstep : gTM.step ⟨some Lab.initRev, v, mkS (x :: xs) rev [] [] [] [] [] [] []⟩ =
        some ⟨some Lab.initRev, { v with b1 := !p, o1 := some x },
          mkS xs (x :: rev) [] [] [] [] [] [] []⟩ := by
      rw [gStep_eq]; simp only [gProg, stepAux, mkS, hb, List.head?_cons,
        Option.isSome_some, cond_true, Option.getD_some, List.tail_cons]
      congr 2; funext k; cases k <;> simp [mkS]
    have hrest := ih (x :: rev) (!p) { v with b1 := !p, o1 := some x } rfl
    have hc := eval_chain (eval_one _ _ hstep) hrest (show (xs.length + 1) + 1 ≤ (x :: xs).length + 1 by simp)
    have hpar : xor (!p) (xs.length % 2 == 1) = xor p ((x :: xs).length % 2 == 1) := by
      have hm : xs.length % 2 = 0 ∨ xs.length % 2 = 1 := by omega
      rcases hm with hm | hm <;> cases p <;> simp [hm, List.length_cons, Nat.add_mod]
    have hrev : xs.reverse ++ (x :: rev) = (x :: xs).reverse ++ rev := by simp
    simpa only [hpar, hrev] using hc

lemma phase_sqrt_iter (b1 b0 : Bool) (rest q r : List Bool) (v : Reg) :
    let r1 := b0 :: b1 :: r
    let t := true :: false :: q
    let q' := (decide (val t ≤ val r1)) :: q
    let r' := if val r1 < val t then r1 else (subRev r1 t false []).reverse
    ∃ v' : Reg,
      ReachesT
        ⟨some Lab.sqrtPop, v, mkS [] (b1 :: b0 :: rest) q r [] [] [] [] []⟩
        ⟨some Lab.sqrtPop, v', mkS [] rest q' r' [] [] [] [] []⟩
        (8 * (q.length + r.length) + 30) := by
  dsimp only
  set r1 := b0 :: b1 :: r
  set t := true :: false :: q
  -- Step 1: sqrtPop -> sqrtMkT1
  have h1 : gTM.step ⟨some Lab.sqrtPop, v, mkS [] (b1 :: b0 :: rest) q r [] [] [] [] []⟩ =
      some ⟨some Lab.sqrtMkT1, { v with o1 := some b1, o2 := some b0 },
        mkS [] rest q r1 [] [] [] [] []⟩ := by
    rw [gStep_eq]; simp only [gProg, stepAux, mkS, List.head?_cons,
      Option.isSome_some, cond_true, Option.getD_some, List.tail_cons]
    congr 2; funext k; cases k <;> simp [mkS, r1]
  -- Step 2: sqrtMkT1 (q -> sU) -> sqrtMkT2
  have h2 := run_rev Stk.sQ Stk.sU Lab.sqrtMkT1 Lab.sqrtMkT2 (by decide) rfl
    { v with o1 := some b1, o2 := some b0 } (mkS [] rest q r1 [] [] [] [] [])
  have h2_eq : Function.update (Function.update (mkS [] rest q r1 [] [] [] [] []) Stk.sQ [])
      Stk.sU ((mkS [] rest q r1 [] [] [] [] [] Stk.sQ).reverse ++ []) =
      mkS [] rest [] r1 [] [] [] q.reverse [] := by
    funext k; cases k <;> simp [mkS]
  simp only [mkS, List.append_nil] at h2
  have h2' : ReachesT ⟨some Lab.sqrtMkT1, { v with o1 := some b1, o2 := some b0 }, mkS [] rest q r1 [] [] [] [] []⟩
      ⟨some Lab.sqrtMkT2, { v with o1 := none, o2 := some b0 }, mkS [] rest [] r1 [] [] [] q.reverse []⟩ (q.length + 1) := by
    exact reaches_congr_end h2 rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
  -- Step 3: sqrtMkT2 (sU -> sQ, sT) -> push false, true onto sT -> sqrtCmp
  have h3 : ∀ (us qs ts : List Bool) (w : Reg),
      ReachesT ⟨some Lab.sqrtMkT2, w, mkS [] rest qs r1 [] [] ts us []⟩
        ⟨some Lab.sqrtCmp, { w with b1 := false, o1 := none },
          mkS [] rest (us.reverse ++ qs) r1 [] [] (true :: false :: (us.reverse ++ ts)) [] []⟩
        (us.length + 1) := by
    intro us
    induction us with
    | nil =>
      intro qs ts w
      apply eval_one; rw [gStep_eq]; simp only [gProg,
        stepAux, mkS, List.head?_nil, Option.isSome_none, cond_false, List.reverse_nil,
        List.nil_append]
      congr 2; funext k; cases k <;> simp [mkS]
    | cons u us ih =>
      intro qs ts w
      have hs : gTM.step ⟨some Lab.sqrtMkT2, w, mkS [] rest qs r1 [] [] ts (u :: us) []⟩ =
          some ⟨some Lab.sqrtMkT2, { w with o1 := some u },
            mkS [] rest (u :: qs) r1 [] [] (u :: ts) us []⟩ := by
        rw [gStep_eq]; simp only [gProg, stepAux, mkS, List.head?_cons,
          Option.isSome_some, cond_true, Option.getD_some, List.tail_cons]
        congr 2; funext k; cases k <;> simp [mkS]
      have hr := ih (u :: qs) (u :: ts) { w with o1 := some u }
      have hc := eval_chain (eval_one _ _ hs) hr (show (us.length + 1) + 1 ≤ (u :: us).length + 1 by simp)
      simpa using hc
  have h3' := h3 q.reverse [] [] { v with o1 := none, o2 := some b0 }
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h3'
  -- Step 4: sqrtCmp (r1 vs t, saving r1 in sU, t in sX)
  have h4 := run_cmp Stk.sR Stk.sT Stk.sU Stk.sX Lab.sqrtCmp Lab.sqrtCmpRestR
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    { v with b1 := false, o1 := none, o2 := some b0 } (mkS [] rest q r1 [] [] t [] [])
  have h4_eq : Function.update (Function.update (Function.update (Function.update
      (mkS [] rest q r1 [] [] t [] []) Stk.sR []) Stk.sT []) Stk.sU (r1.reverse ++ []))
      Stk.sX (t.reverse ++ []) = mkS [] rest q [] t.reverse [] [] r1.reverse [] := by
    funext k; cases k <;> simp [mkS]
  have hcmp_val : cmpAux r1 t false = decide (val r1 < val t) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, cmpAux_spec]; simp
  simp only [mkS, hcmp_val] at h4
  -- Step 5: restore sR and sT
  set w4 : Reg := { v with b1 := decide (val r1 < val t), o1 := none, o2 := none }
  have h5 := run_rev Stk.sU Stk.sR Lab.sqrtCmpRestR Lab.sqrtCmpRestT (by decide) rfl
    w4 (mkS [] rest q [] t.reverse [] [] r1.reverse [])
  have h5_eq : Function.update (Function.update (mkS [] rest q [] t.reverse [] [] r1.reverse [])
      Stk.sU []) Stk.sR (r1.reverse.reverse ++ []) = mkS [] rest q r1 t.reverse [] [] [] [] := by
    funext k; cases k <;> simp [mkS]
  have h6 := run_rev Stk.sX Stk.sT Lab.sqrtCmpRestT Lab.sqrtBranch (by decide) rfl
    { w4 with o1 := none } (mkS [] rest q r1 t.reverse [] [] [] [])
  have h6_eq : Function.update (Function.update (mkS [] rest q r1 t.reverse [] [] [] [])
      Stk.sX []) Stk.sT (t.reverse.reverse ++ []) = mkS [] rest q r1 [] [] t [] [] := by
    funext k; cases k <;> simp [mkS]
  -- Chain steps 1..6
  have hc12 := eval_chain (eval_one _ _ h1) h2' (le_refl (q.length + 1 + 1))
  have hc13 := eval_chain hc12 h3' (le_refl (q.length + 1 + (q.length + 1 + 1)))
  have h4' : ReachesT ⟨some Lab.sqrtCmp, { v with b1 := false, o1 := none, o2 := some b0 }, mkS [] rest q r1 [] [] t [] []⟩
      ⟨some Lab.sqrtCmpRestR, w4, mkS [] rest q [] t.reverse [] [] r1.reverse []⟩ (max r1.length t.length + 1) := by
    exact reaches_congr_end h4 (by simp [w4, hcmp_val]) (fun k => by cases k <;> simp [mkS, stk_upd_eq])
  have hc14 := eval_chain hc13 h4' (le_refl _)
  have h5' : ReachesT ⟨some Lab.sqrtCmpRestR, w4, mkS [] rest q [] t.reverse [] [] r1.reverse []⟩
      ⟨some Lab.sqrtCmpRestT, { w4 with o1 := none }, mkS [] rest q r1 t.reverse [] [] [] []⟩ (r1.reverse.length + 1) := by
    exact reaches_congr_end h5 rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
  have hc15 := eval_chain hc14 h5' (le_refl _)
  have h6' : ReachesT ⟨some Lab.sqrtCmpRestT, { w4 with o1 := none }, mkS [] rest q r1 t.reverse [] [] [] []⟩
      ⟨some Lab.sqrtBranch, { w4 with o1 := none }, mkS [] rest q r1 [] [] t [] []⟩ (t.reverse.length + 1) := by
    exact reaches_congr_end h6 rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
  have hc16 := eval_chain hc15 h6' (le_refl _)
  have hlen_r1 : r1.length = r.length + 2 := rfl
  have hlen_t : t.length = q.length + 2 := rfl
  by_cases hlt : val r1 < val t
  · -- Branch true: push false to sQ, clear sT
    have hb : gTM.step ⟨some Lab.sqrtBranch, { w4 with o1 := none },
        mkS [] rest q r1 [] [] t [] []⟩ =
        some ⟨some Lab.sqrtClrT, { w4 with o1 := none },
          mkS [] rest (false :: q) r1 [] [] t [] []⟩ := by
      rw [gStep_eq]; simp only [gProg, stepAux, mkS, w4, hlt, decide_true, cond_true]
      congr 2; funext k; cases k <;> simp [mkS]
    have hclr := run_clear Stk.sT Lab.sqrtClrT Lab.sqrtPop rfl
      { w4 with o1 := none } (mkS [] rest (false :: q) r1 [] [] t [] [])
    have hclr_eq : Function.update (mkS [] rest (false :: q) r1 [] [] t [] []) Stk.sT [] =
        mkS [] rest (false :: q) r1 [] [] [] [] [] := by
      funext k; cases k <;> simp [mkS]
    have hclr' : ReachesT ⟨some Lab.sqrtClrT, { w4 with o1 := none }, mkS [] rest (false :: q) r1 [] [] t [] []⟩
        ⟨some Lab.sqrtPop, { w4 with o1 := none }, mkS [] rest (false :: q) r1 [] [] [] [] []⟩ (t.length + 1) :=
      reaches_congr_end hclr rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
    have hfin : ReachesT ⟨some Lab.sqrtPop, v, mkS [] (b1 :: b0 :: rest) q r [] [] [] [] []⟩
        ⟨some Lab.sqrtPop, { w4 with o1 := none }, mkS [] rest (false :: q) r1 [] [] [] [] []⟩
        (8 * (q.length + r.length) + 30) :=
      eval_chain (eval_chain hc16 (eval_one _ _ hb) (le_refl _)) hclr' (by simp [r1, t]; omega)
    have hd : decide (val t ≤ val r1) = false := decide_eq_false (by omega)
    exact ⟨_, by simpa [hlt, hd] using hfin⟩
  · -- Branch false: sub sR - sT -> restore sR, clear sX, push true to sQ, clear sT
    have hle : val t ≤ val r1 := by omega
    have hb : gTM.step ⟨some Lab.sqrtBranch, { w4 with o1 := none },
        mkS [] rest q r1 [] [] t [] []⟩ =
        some ⟨some Lab.sqrtSub, { w4 with o1 := none, b2 := false },
          mkS [] rest q r1 [] [] t [] []⟩ := by
      rw [gStep_eq]; simp only [gProg, stepAux, mkS, w4, hlt, decide_false, cond_false]; rfl
    obtain ⟨vs, _, hsub⟩ := run_sub Stk.sR Stk.sT Stk.sU Stk.sX Lab.sqrtSub Lab.sqrtSubRestR
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      { w4 with o1 := none, b2 := false } (mkS [] rest q r1 [] [] t [] [])
    have hsub_eq : Function.update (Function.update (Function.update (Function.update
        (mkS [] rest q r1 [] [] t [] []) Stk.sR []) Stk.sT []) Stk.sU (subRev r1 t false []))
        Stk.sX (t.reverse ++ []) =
        mkS [] rest q [] t.reverse [] [] (subRev r1 t false []) [] := by
      funext k; cases k <;> simp [mkS]
    have hsr := run_rev Stk.sU Stk.sR Lab.sqrtSubRestR Lab.sqrtSubRestT (by decide) rfl
      vs (mkS [] rest q [] t.reverse [] [] (subRev r1 t false []) [])
    have hsr_eq : Function.update (Function.update
        (mkS [] rest q [] t.reverse [] [] (subRev r1 t false []) []) Stk.sU [])
        Stk.sR ((subRev r1 t false []).reverse ++ []) =
        mkS [] rest q (subRev r1 t false []).reverse t.reverse [] [] [] [] := by
      funext k; cases k <;> simp [mkS]
    have hcx : ∀ (xs : List Bool) (w : Reg),
        ReachesT
          ⟨some Lab.sqrtSubRestT, w,
            mkS [] rest q (subRev r1 t false []).reverse xs [] [] [] []⟩
          ⟨some Lab.sqrtClrT, { w with o1 := none, b2 := false },
            mkS [] rest (true :: q) (subRev r1 t false []).reverse [] [] [] [] []⟩
          (xs.length + 1) := by
      intro xs
      induction xs with
      | nil =>
        intro w; apply eval_one; rw [gStep_eq]; simp only [gProg,
          stepAux, mkS, List.head?_nil, Option.isSome_none, cond_false]
        congr 2; funext k; cases k <;> simp [mkS]
      | cons x xs ih =>
        intro w
        have hs : gTM.step ⟨some Lab.sqrtSubRestT, w,
            mkS [] rest q (subRev r1 t false []).reverse (x :: xs) [] [] [] []⟩ =
            some ⟨some Lab.sqrtSubRestT, { w with o1 := some x },
              mkS [] rest q (subRev r1 t false []).reverse xs [] [] [] []⟩ := by
          rw [gStep_eq]; simp only [gProg, stepAux, mkS, List.head?_cons,
            Option.isSome_some, cond_true, List.tail_cons]
          congr 2; funext k; cases k <;> simp [mkS]
        exact eval_chain (eval_one _ _ hs) (ih _) (show (xs.length + 1) + 1 ≤ (x :: xs).length + 1 by simp)
    have hcx' := hcx t.reverse { vs with o1 := none }
    have hclr := run_clear Stk.sT Lab.sqrtClrT Lab.sqrtPop rfl
      { vs with o1 := none, b2 := false }
      (mkS [] rest (true :: q) (subRev r1 t false []).reverse [] [] [] [] [])
    have hclr_eq : Function.update
        (mkS [] rest (true :: q) (subRev r1 t false []).reverse [] [] [] [] []) Stk.sT [] =
        mkS [] rest (true :: q) (subRev r1 t false []).reverse [] [] [] [] [] := by
      funext k; cases k <;> simp [mkS]
    have hsub_len : (subRev r1 t false []).length = max r1.length t.length := by
      have := (subRev_spec r1 t [] false (by simpa using hle)).2; simpa using this
    have hcA := eval_chain hc16 (eval_one _ _ hb) (le_refl _)
    have hsub' : ReachesT ⟨some Lab.sqrtSub, { w4 with o1 := none, b2 := false }, mkS [] rest q r1 [] [] t [] []⟩
        ⟨some Lab.sqrtSubRestR, vs, mkS [] rest q [] t.reverse [] [] (subRev r1 t false []) []⟩ (max r1.length t.length + 1) :=
      reaches_congr_end hsub rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
    have hsr' : ReachesT ⟨some Lab.sqrtSubRestR, vs, mkS [] rest q [] t.reverse [] [] (subRev r1 t false []) []⟩
        ⟨some Lab.sqrtSubRestT, { vs with o1 := none }, mkS [] rest q (subRev r1 t false []).reverse t.reverse [] [] [] []⟩ ((subRev r1 t false []).length + 1) :=
      reaches_congr_end hsr rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
    have hclr' : ReachesT ⟨some Lab.sqrtClrT, { vs with o1 := none, b2 := false }, mkS [] rest (true :: q) (subRev r1 t false []).reverse [] [] [] [] []⟩
        ⟨some Lab.sqrtPop, { vs with o1 := none, b2 := false }, mkS [] rest (true :: q) (subRev r1 t false []).reverse [] [] [] [] []⟩ (1) :=
      reaches_congr_end hclr rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
    have hcB := eval_chain hcA hsub' (le_refl _)
    have hcC := eval_chain hcB hsr' (le_refl _)
    have hcD := eval_chain hcC hcx' (le_refl _)
    have hfin : ReachesT ⟨some Lab.sqrtPop, v, mkS [] (b1 :: b0 :: rest) q r [] [] [] [] []⟩
        ⟨some Lab.sqrtPop, { vs with o1 := none, b2 := false }, mkS [] rest (true :: q) (subRev r1 t false []).reverse [] [] [] [] []⟩
        (8 * (q.length + r.length) + 30) :=
      eval_chain hcD hclr' (by simp [r1, t, hsub_len]; omega)
    have hd : decide (val t ≤ val r1) = true := decide_eq_true hle
    exact ⟨_, by simpa [hlt, hd] using hfin⟩

lemma phase_sqrt_all (bs q r : List Bool) (m : ℕ) (v : Reg)
    (hev : bs.length % 2 = 0)
    (hr : val r = m - val q * val q)
    (hlo : val q * val q ≤ m)
    (hhi : m < (val q + 1) * (val q + 1)) :
    let n := m * 2 ^ bs.length + val bs.reverse
    ∃ (q' r' : List Bool) (v' : Reg),
      val q' = Nat.sqrt n ∧
      val r' = n - val q' * val q' ∧
      q'.length ≤ q.length + bs.length ∧
      r'.length ≤ max q.length r.length + bs.length ∧
      v'.b1 = false ∧
      ReachesT
        ⟨some Lab.sqrtPop, v, mkS [] bs q r [] [] [] [] []⟩
        ⟨some Lab.unpCmp, v', mkS [] [] q' r' [] [] [] [] []⟩
        (10 * bs.length * (max q.length r.length + bs.length + 2) + 1) := by
  induction hn : bs.length using Nat.strongRecOn generalizing bs q r m v with
  | ind n ih =>
    match bs with
    | [] =>
      have hn0 : n = 0 := hn.symm
      subst hn0
      refine ⟨q, r, { v with b1 := false, o1 := none }, ?_, ?_, by simp, by simp, rfl,
        eval_one_le _ _ _ (by omega) (by rw [gStep_eq]; simp [gProg, stepAux, mkS]; congr 2; funext k; cases k <;> simp [mkS])⟩
      · simp only [pow_zero, mul_one, List.reverse_nil, val_nil, add_zero]
        exact (le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr hhi)) (Nat.le_sqrt.mpr hlo)).symm
      · simp only [pow_zero, mul_one, List.reverse_nil, val_nil, add_zero, hr]
    | [_] => simp [← hn] at hev
    | b₁ :: b₀ :: rest =>
      have hev' : rest.length % 2 = 0 := by simp [← hn] at hev; omega
      have hlt_len : rest.length < n := by simp at hn; omega
      obtain ⟨w, hiter⟩ := phase_sqrt_iter b₁ b₀ rest q r v
      set r1 := b₀ :: b₁ :: r
      set t := true :: false :: q
      set q1 := decide (val t ≤ val r1) :: q
      set r' := if val r1 < val t then r1 else (subRev r1 t false []).reverse
      set m' := 4 * m + 2 * b₁.toNat + b₀.toNat
      have hm'_def : m' = 4 * m + 2 * b₁.toNat + b₀.toNat := rfl
      have hr1_val : val r1 = 4 * val r + 2 * b₁.toNat + b₀.toNat := by
        simp only [r1, val_cons]; ring
      have ht_val : val t = 4 * val q + 1 := by simp only [t, val_cons, Bool.toNat_true, Bool.toNat_false]; ring
      have hm'_lo : (2 * val q) * (2 * val q) ≤ m' := by rw [hm'_def]; nlinarith
      have hm'_hi : m' < (2 * val q + 2) * (2 * val q + 2) := by
        have hb1 : b₁.toNat ≤ 1 := by cases b₁ <;> decide
        have hb0 : b₀.toNat ≤ 1 := by cases b₀ <;> decide
        rw [hm'_def]; nlinarith
      have hr1_eq : val r1 = m' - (2 * val q) * (2 * val q) := by
        rw [hr1_val, hm'_def]
        have hadd : val r + val q * val q = m := by omega
        have : 4 * val r + 2 * b₁.toNat + b₀.toNat + 2 * val q * (2 * val q) = 4 * m + 2 * b₁.toNat + b₀.toNat := by
          calc 4 * val r + 2 * b₁.toNat + b₀.toNat + 2 * val q * (2 * val q)
              = 4 * (val r + val q * val q) + 2 * b₁.toNat + b₀.toNat := by ring
            _ = 4 * m + 2 * b₁.toNat + b₀.toNat := by rw [hadd]
        omega
      have hinv_q1 : val q1 * val q1 ≤ m' ∧ m' < (val q1 + 1) * (val q1 + 1) ∧
          val r' = m' - val q1 * val q1 := by
        by_cases hlt : val r1 < val t
        · have hd : decide (val t ≤ val r1) = false := decide_eq_false (by omega)
          have hq1v : val q1 = 2 * val q := by simp [q1, hd]
          have hsq1 : (2 * val q + 1) * (2 * val q + 1) = (2 * val q) * (2 * val q) + (4 * val q + 1) := by ring
          have hlt' : val r1 < 4 * val q + 1 := by rwa [ht_val] at hlt
          refine ⟨by rw [hq1v]; exact hm'_lo, by rw [hq1v]; omega, ?_⟩
          rw [show r' = r1 from if_pos hlt, hr1_eq, hq1v]
        · have hle : val t ≤ val r1 := by omega
          have hd : decide (val t ≤ val r1) = true := decide_eq_true hle
          have hq1v : val q1 = 2 * val q + 1 := by simp [q1, hd]; ring
          have hsubv := (subRev_spec r1 t [] false (by simpa using hle)).1
          simp only [List.reverse_nil, val_nil, List.length_nil, pow_zero, one_mul, zero_add,
            Bool.toNat_false, Nat.sub_zero] at hsubv
          have hsq1 : (2 * val q + 1) * (2 * val q + 1) = (2 * val q) * (2 * val q) + (4 * val q + 1) := by ring
          refine ⟨by rw [hq1v]; omega, by rw [hq1v]; exact hm'_hi, ?_⟩
          rw [show r' = (subRev r1 t false []).reverse from if_neg hlt, hsubv, hq1v, hr1_eq, ht_val]
          have hsq1' : (2 * val q + 1) * (2 * val q + 1) = 2 * val q * (2 * val q) + (4 * val q + 1) := by ring
          rw [hsq1', Nat.sub_sub]
      obtain ⟨q', r'', v', hqv, hrv, hql, hrl, hb1, hrest⟩ :=
        ih rest.length hlt_len rest q1 r' m' w hev' hinv_q1.2.2 hinv_q1.1 hinv_q1.2.1 rfl
      have htot : m * 2 ^ n + val (b₁ :: b₀ :: rest).reverse =
          m' * 2 ^ rest.length + val rest.reverse := by
        rw [← hn]
        simp only [List.length_cons, List.length_nil, List.reverse_cons, val_append, val_cons,
          val_nil, List.length_reverse, List.length_append, pow_succ, m']
        ring
      have hq1_len : q1.length = q.length + 1 := rfl
      have hr'_len : r'.length ≤ max (r.length + 2) (q.length + 2) := by
        by_cases hlt : val r1 < val t
        · simp only [r', hlt, ↓reduceIte]; show r.length + 2 ≤ _; omega
        · have hle : val t ≤ val r1 := by omega
          have hs := (subRev_spec r1 t [] false (by simpa using hle)).2
          simp only [List.length_nil, zero_add] at hs
          simp only [r', hlt, ↓reduceIte, List.length_reverse, hs]; show max (r.length + 2) (q.length + 2) ≤ _; omega
      have htime : 10 * rest.length * (max q1.length r'.length + rest.length + 2) + 1 +
          (8 * (q.length + r.length) + 30) ≤
          10 * n * (max q.length r.length + n + 2) + 1 := by
        set N := max q.length r.length + n + 2
        have hbl : n = rest.length + 2 := by simp at hn; omega
        have hN1 : max q1.length r'.length + rest.length + 2 ≤ N := by omega
        have hN2 : 8 * (q.length + r.length) + 30 ≤ 20 * N := by omega
        calc 10 * rest.length * (max q1.length r'.length + rest.length + 2) + 1 +
                (8 * (q.length + r.length) + 30)
            ≤ 10 * rest.length * N + 1 + 20 * N :=
              Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hN1) 1) hN2
          _ = 10 * (rest.length + 2) * N + 1 := by ring
          _ = 10 * n * N + 1 := by rw [← hbl]
      exact ⟨q', r'', v', by rwa [htot], by rwa [htot], by simp [← hn] at hql ⊢; omega,
        by have hq1b : q1.length = q.length + 1 := rfl
           simp only [← hn, List.length_cons] at hrl ⊢; omega, hb1, eval_chain hiter hrest htime⟩

lemma phase_unpair (q r : List Bool) (v : Reg) (hb1 : v.b1 = false) :
    ∃ (x y : List Bool) (v' : Reg),
      val x = (if val r < val q then val r else val q) ∧
      val y = (if val r < val q then val q else val r - val q) ∧
      x.length ≤ max q.length r.length ∧
      y.length ≤ max q.length r.length ∧
      ReachesT
        ⟨some Lab.unpCmp, v, mkS [] [] q r [] [] [] [] []⟩
        ⟨some Lab.deintPop, v', mkS [] [] [] [] x y [] [] []⟩
        (12 * (max q.length r.length + 1)) := by
  have h1 := run_cmp Stk.sR Stk.sQ Stk.sU Stk.sT Lab.unpCmp Lab.unpCmpRestR
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    v (mkS [] [] q r [] [] [] [] [])
  have h1_eq : Function.update (Function.update (Function.update (Function.update
      (mkS [] [] q r [] [] [] [] []) Stk.sR []) Stk.sQ []) Stk.sU (r.reverse ++ []))
      Stk.sT (q.reverse ++ []) = mkS [] [] [] [] [] [] q.reverse r.reverse [] := by
    funext k; cases k <;> simp [mkS]
  have hcmp_v : cmpAux r q v.b1 = decide (val r < val q) := by
    rw [hb1, Bool.eq_iff_iff, decide_eq_true_iff, cmpAux_spec]; simp
  set w1 : Reg := { v with b1 := decide (val r < val q), o1 := none, o2 := none }
  have h2 := run_rev Stk.sU Stk.sR Lab.unpCmpRestR Lab.unpCmpRestQ (by decide) rfl
    w1 (mkS [] [] [] [] [] [] q.reverse r.reverse [])
  have h2_eq : Function.update (Function.update (mkS [] [] [] [] [] [] q.reverse r.reverse [])
      Stk.sU []) Stk.sR (r.reverse.reverse ++ []) = mkS [] [] [] r [] [] q.reverse [] [] := by
    funext k; cases k <;> simp [mkS]
  have h3 := run_rev Stk.sT Stk.sQ Lab.unpCmpRestQ Lab.unpBranch (by decide) rfl
    { w1 with o1 := none } (mkS [] [] [] r [] [] q.reverse [] [])
  have h3_eq : Function.update (Function.update (mkS [] [] [] r [] [] q.reverse [] [])
      Stk.sT []) Stk.sQ (q.reverse.reverse ++ []) = mkS [] [] q r [] [] [] [] [] := by
    funext k; cases k <;> simp [mkS]
  have h1' : ReachesT ⟨some Lab.unpCmp, v, mkS [] [] q r [] [] [] [] []⟩
      ⟨some Lab.unpCmpRestR, w1, mkS [] [] [] [] [] [] q.reverse r.reverse []⟩ (max r.length q.length + 1) := by
    exact reaches_congr_end h1 (by simp [w1, mkS, hcmp_v]) (fun k => by cases k <;> simp [mkS, stk_upd_eq])
  have h2' : ReachesT ⟨some Lab.unpCmpRestR, w1, mkS [] [] [] [] [] [] q.reverse r.reverse []⟩
      ⟨some Lab.unpCmpRestQ, { w1 with o1 := none }, mkS [] [] [] r [] [] q.reverse [] []⟩ (r.reverse.length + 1) := by
    exact reaches_congr_end h2 rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
  have h3' : ReachesT ⟨some Lab.unpCmpRestQ, { w1 with o1 := none }, mkS [] [] [] r [] [] q.reverse [] []⟩
      ⟨some Lab.unpBranch, { w1 with o1 := none }, mkS [] [] q r [] [] [] [] []⟩ (q.reverse.length + 1) := by
    exact reaches_congr_end h3 rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
  have hc13 := eval_chain (eval_chain h1' h2' (le_refl _)) h3' (le_refl _)
  by_cases hlt : val r < val q
  · have hb : gTM.step ⟨some Lab.unpBranch, { w1 with o1 := none }, mkS [] [] q r [] [] [] [] []⟩ =
        some ⟨some Lab.unpMov1a, { w1 with o1 := none }, mkS [] [] q r [] [] [] [] []⟩ := by
      rw [gStep_eq]; simp [gProg, stepAux, w1, hlt]
      exact congrArg (fun S => some ({ l := some Lab.unpMov1a, var := { b1 := true, b2 := v.b2, b3 := v.b3 }, stk := S } : gTM.Cfg))
        (by funext k; cases k <;> simp [mkS])
    have hm1 := run_rev Stk.sR Stk.sT Lab.unpMov1a Lab.unpMov1b (by decide) rfl
      { w1 with o1 := none } (mkS [] [] q r [] [] [] [] [])
    have hm1e : Function.update (Function.update (mkS [] [] q r [] [] [] [] []) Stk.sR [])
        Stk.sT (r.reverse ++ []) = mkS [] [] q [] [] [] r.reverse [] [] := by
      funext k; cases k <;> simp [mkS]
    have hm2 := run_rev Stk.sT Stk.sX Lab.unpMov1b Lab.unpMov1c (by decide) rfl
      { w1 with o1 := none } (mkS [] [] q [] [] [] r.reverse [] [])
    have hm2e : Function.update (Function.update (mkS [] [] q [] [] [] r.reverse [] []) Stk.sT [])
        Stk.sX (r.reverse.reverse ++ []) = mkS [] [] q [] r [] [] [] [] := by
      funext k; cases k <;> simp [mkS]
    have hm3 := run_rev Stk.sQ Stk.sT Lab.unpMov1c Lab.unpMov1d (by decide) rfl
      { w1 with o1 := none } (mkS [] [] q [] r [] [] [] [])
    have hm3e : Function.update (Function.update (mkS [] [] q [] r [] [] [] []) Stk.sQ [])
        Stk.sT (q.reverse ++ []) = mkS [] [] [] [] r [] q.reverse [] [] := by
      funext k; cases k <;> simp [mkS]
    have hm4 := run_rev Stk.sT Stk.sY Lab.unpMov1d Lab.deintPop (by decide) rfl
      { w1 with o1 := none } (mkS [] [] [] [] r [] q.reverse [] [])
    have hm4e : Function.update (Function.update (mkS [] [] [] [] r [] q.reverse [] []) Stk.sT [])
        Stk.sY (q.reverse.reverse ++ []) = mkS [] [] [] [] r q [] [] [] := by
      funext k; cases k <;> simp [mkS]
    have hm1' : ReachesT ⟨some Lab.unpMov1a, { w1 with o1 := none }, mkS [] [] q r [] [] [] [] []⟩
        ⟨some Lab.unpMov1b, { w1 with o1 := none }, mkS [] [] q [] [] [] r.reverse [] []⟩ (r.length + 1) :=
      reaches_congr_end hm1 rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
    have hm2' : ReachesT ⟨some Lab.unpMov1b, { w1 with o1 := none }, mkS [] [] q [] [] [] r.reverse [] []⟩
        ⟨some Lab.unpMov1c, { w1 with o1 := none }, mkS [] [] q [] r [] [] [] []⟩ (r.reverse.length + 1) :=
      reaches_congr_end hm2 rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
    have hm3' : ReachesT ⟨some Lab.unpMov1c, { w1 with o1 := none }, mkS [] [] q [] r [] [] [] []⟩
        ⟨some Lab.unpMov1d, { w1 with o1 := none }, mkS [] [] [] [] r [] q.reverse [] []⟩ (q.length + 1) :=
      reaches_congr_end hm3 rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
    have hm4' : ReachesT ⟨some Lab.unpMov1d, { w1 with o1 := none }, mkS [] [] [] [] r [] q.reverse [] []⟩
        ⟨some Lab.deintPop, { w1 with o1 := none }, mkS [] [] [] [] r q [] [] []⟩ (q.reverse.length + 1) :=
      reaches_congr_end hm4 rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
    have hfin : ReachesT ⟨some Lab.unpCmp, v, mkS [] [] q r [] [] [] [] []⟩
        ⟨some Lab.deintPop, { w1 with o1 := none }, mkS [] [] [] [] r q [] [] []⟩ (12 * (max q.length r.length + 1)) :=
      eval_chain (eval_chain (eval_chain (eval_chain (eval_chain hc13 (eval_one _ _ hb) (le_refl _))
        hm1' (le_refl _)) hm2' (le_refl _)) hm3' (le_refl _)) hm4' (by simp; omega)
    refine ⟨r, q, { w1 with o1 := none }, by simp [hlt], by simp [hlt], by omega, by omega, hfin⟩
  · have hle : val q ≤ val r := by omega
    have hb : gTM.step ⟨some Lab.unpBranch, { w1 with o1 := none }, mkS [] [] q r [] [] [] [] []⟩ =
        some ⟨some Lab.unpSub, { w1 with o1 := none, b2 := false }, mkS [] [] q r [] [] [] [] []⟩ := by
      rw [gStep_eq]; simp [gProg, stepAux, w1, hlt]
      exact congrArg (fun S => some ({ l := some Lab.unpSub, var := { b3 := v.b3 }, stk := S } : gTM.Cfg))
        (by funext k; cases k <;> simp [mkS])
    obtain ⟨vs, _, hsub⟩ := run_sub Stk.sR Stk.sQ Stk.sU Stk.sT Lab.unpSub Lab.unpSubRestR
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      { w1 with o1 := none, b2 := false } (mkS [] [] q r [] [] [] [] [])
    set d := (subRev r q false []).reverse
    have hse : Function.update (Function.update (Function.update (Function.update
        (mkS [] [] q r [] [] [] [] []) Stk.sR []) Stk.sQ []) Stk.sU (subRev r q false []))
        Stk.sT (q.reverse ++ []) = mkS [] [] [] [] [] [] q.reverse d.reverse [] := by
      funext k; cases k <;> simp [mkS, d]
    have hsr1 := run_rev Stk.sU Stk.sR Lab.unpSubRestR Lab.unpSubRestQ (by decide) rfl
      vs (mkS [] [] [] [] [] [] q.reverse d.reverse [])
    have hsr1e : Function.update (Function.update (mkS [] [] [] [] [] [] q.reverse d.reverse [])
        Stk.sU []) Stk.sR (d.reverse.reverse ++ []) = mkS [] [] [] d [] [] q.reverse [] [] := by
      funext k; cases k <;> simp [mkS]
    have hsr2 := run_rev Stk.sT Stk.sQ Lab.unpSubRestQ Lab.unpMov2a (by decide) rfl
      { vs with o1 := none } (mkS [] [] [] d [] [] q.reverse [] [])
    have hsr2e : Function.update (Function.update (mkS [] [] [] d [] [] q.reverse [] [])
        Stk.sT []) Stk.sQ (q.reverse.reverse ++ []) = mkS [] [] q d [] [] [] [] [] := by
      funext k; cases k <;> simp [mkS]
    have hm1 := run_rev Stk.sQ Stk.sT Lab.unpMov2a Lab.unpMov2b (by decide) rfl
      { vs with o1 := none } (mkS [] [] q d [] [] [] [] [])
    have hm1e : Function.update (Function.update (mkS [] [] q d [] [] [] [] []) Stk.sQ [])
        Stk.sT (q.reverse ++ []) = mkS [] [] [] d [] [] q.reverse [] [] := by
      funext k; cases k <;> simp [mkS]
    have hm2 := run_rev Stk.sT Stk.sX Lab.unpMov2b Lab.unpMov2c (by decide) rfl
      { vs with o1 := none } (mkS [] [] [] d [] [] q.reverse [] [])
    have hm2e : Function.update (Function.update (mkS [] [] [] d [] [] q.reverse [] []) Stk.sT [])
        Stk.sX (q.reverse.reverse ++ []) = mkS [] [] [] d q [] [] [] [] := by
      funext k; cases k <;> simp [mkS]
    have hm3 := run_rev Stk.sR Stk.sT Lab.unpMov2c Lab.unpMov2d (by decide) rfl
      { vs with o1 := none } (mkS [] [] [] d q [] [] [] [])
    have hm3e : Function.update (Function.update (mkS [] [] [] d q [] [] [] []) Stk.sR [])
        Stk.sT (d.reverse ++ []) = mkS [] [] [] [] q [] d.reverse [] [] := by
      funext k; cases k <;> simp [mkS]
    have hm4 := run_rev Stk.sT Stk.sY Lab.unpMov2d Lab.deintPop (by decide) rfl
      { vs with o1 := none } (mkS [] [] [] [] q [] d.reverse [] [])
    have hm4e : Function.update (Function.update (mkS [] [] [] [] q [] d.reverse [] []) Stk.sT [])
        Stk.sY (d.reverse.reverse ++ []) = mkS [] [] [] [] q d [] [] [] := by
      funext k; cases k <;> simp [mkS]
    have hspec := subRev_spec r q [] false (by simpa using hle)
    simp only [List.reverse_nil, val_nil, List.length_nil, pow_zero, one_mul, zero_add,
      Bool.toNat_false, Nat.sub_zero] at hspec
    have hd_len : d.length = max r.length q.length := by simp [d, hspec.2]
    have hsub' : ReachesT ⟨some Lab.unpSub, { w1 with o1 := none, b2 := false }, mkS [] [] q r [] [] [] [] []⟩
        ⟨some Lab.unpSubRestR, vs, mkS [] [] [] [] [] [] q.reverse d.reverse []⟩ (max r.length q.length + 1) :=
      reaches_congr_end hsub rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq, d])
    have hsr1' : ReachesT ⟨some Lab.unpSubRestR, vs, mkS [] [] [] [] [] [] q.reverse d.reverse []⟩
        ⟨some Lab.unpSubRestQ, { vs with o1 := none }, mkS [] [] [] d [] [] q.reverse [] []⟩ (d.reverse.length + 1) :=
      reaches_congr_end hsr1 rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
    have hsr2' : ReachesT ⟨some Lab.unpSubRestQ, { vs with o1 := none }, mkS [] [] [] d [] [] q.reverse [] []⟩
        ⟨some Lab.unpMov2a, { vs with o1 := none }, mkS [] [] q d [] [] [] [] []⟩ (q.reverse.length + 1) :=
      reaches_congr_end hsr2 rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
    have hm1' : ReachesT ⟨some Lab.unpMov2a, { vs with o1 := none }, mkS [] [] q d [] [] [] [] []⟩
        ⟨some Lab.unpMov2b, { vs with o1 := none }, mkS [] [] [] d [] [] q.reverse [] []⟩ (q.length + 1) :=
      reaches_congr_end hm1 rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
    have hm2' : ReachesT ⟨some Lab.unpMov2b, { vs with o1 := none }, mkS [] [] [] d [] [] q.reverse [] []⟩
        ⟨some Lab.unpMov2c, { vs with o1 := none }, mkS [] [] [] d q [] [] [] []⟩ (q.reverse.length + 1) :=
      reaches_congr_end hm2 rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
    have hm3' : ReachesT ⟨some Lab.unpMov2c, { vs with o1 := none }, mkS [] [] [] d q [] [] [] []⟩
        ⟨some Lab.unpMov2d, { vs with o1 := none }, mkS [] [] [] [] q [] d.reverse [] []⟩ (d.length + 1) :=
      reaches_congr_end hm3 rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
    have hm4' : ReachesT ⟨some Lab.unpMov2d, { vs with o1 := none }, mkS [] [] [] [] q [] d.reverse [] []⟩
        ⟨some Lab.deintPop, { vs with o1 := none }, mkS [] [] [] [] q d [] [] []⟩ (d.reverse.length + 1) :=
      reaches_congr_end hm4 rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
    have hfin : ReachesT ⟨some Lab.unpCmp, v, mkS [] [] q r [] [] [] [] []⟩
        ⟨some Lab.deintPop, { vs with o1 := none }, mkS [] [] [] [] q d [] [] []⟩ (12 * (max q.length r.length + 1)) :=
      eval_chain (eval_chain (eval_chain (eval_chain (eval_chain
        (eval_chain (eval_chain (eval_chain hc13 (eval_one _ _ hb) (le_refl _))
          hsub' (le_refl _)) hsr1' (le_refl _)) hsr2' (le_refl _))
          hm1' (le_refl _)) hm2' (le_refl _)) hm3' (le_refl _)) hm4' (by simp [hd_len]; omega)
    exact ⟨q, d, { vs with o1 := none }, by simp [hlt], by simp [hlt, d, hspec.1],
      by omega, by omega, hfin⟩

lemma phase_deintPop (x y u : List Bool) (v : Reg) :
    ReachesT
      ⟨some Lab.deintPop, v, mkS [] [] [] [] x y [] u []⟩
      ⟨some Lab.deintRest, { v with b1 := false, o1 := none },
        mkS [] [] [] [] x [] [] ((deintList y).reverse ++ u) []⟩
      (y.length + 1) := by
  induction y using deintList.induct generalizing u v with
  | case1 =>
    apply eval_one; rw [gStep_eq]; simp only [gProg,
      stepAux, mkS, List.head?_nil, Option.isSome_none, cond_false, deintList, List.reverse_nil,
      List.nil_append]
    congr 2; funext k; cases k <;> simp [mkS]
  | case2 b =>
    have h1 : gTM.step ⟨some Lab.deintPop, v, mkS [] [] [] [] x [b] [] u []⟩ =
        some ⟨some Lab.deintPop, { v with o1 := some b }, mkS [] [] [] [] x [] [] (b :: u) []⟩ := by
      rw [gStep_eq]; simp only [gProg, stepAux, mkS, List.head?_cons,
        Option.isSome_some, cond_true, Option.getD_some, List.tail_cons, List.head?_nil,
        List.tail_nil]
      congr 2; funext k; cases k <;> simp [mkS]
    have h2 : gTM.step ⟨some Lab.deintPop, { v with o1 := some b },
        mkS [] [] [] [] x [] [] (b :: u) []⟩ =
        some ⟨some Lab.deintRest, { v with b1 := false, o1 := none }, mkS [] [] [] [] x [] [] (b :: u) []⟩ := by
      rw [gStep_eq]; simp only [gProg, stepAux, mkS, List.head?_nil,
        Option.isSome_none, cond_false]
      congr 2; funext k; cases k <;> simp [mkS]
    exact eval_chain (eval_one _ _ h1) (eval_one _ _ h2) (by simp)
  | case3 b₀ b₁ rest ih =>
    have h1 : gTM.step ⟨some Lab.deintPop, v, mkS [] [] [] [] x (b₀ :: b₁ :: rest) [] u []⟩ =
        some ⟨some Lab.deintPop, { v with o1 := some b₀ },
          mkS [] [] [] [] x rest [] (b₀ :: u) []⟩ := by
      rw [gStep_eq]; simp only [gProg, stepAux, mkS, List.head?_cons,
        Option.isSome_some, cond_true, Option.getD_some, List.tail_cons]
      congr 2; funext k; cases k <;> simp [mkS]
    have hr := ih (b₀ :: u) { v with o1 := some b₀ }
    simpa [deintList, List.append_assoc] using eval_chain (eval_one _ _ h1) hr (show (rest.length + 1) + 1 ≤ (b₀ :: b₁ :: rest).length + 1 by simp)

lemma phase_deint (x y : List Bool) (v : Reg) :
    ∃ v' : Reg,
      v'.b1 = false ∧
      ReachesT
        ⟨some Lab.deintPop, v, mkS [] [] [] [] x y [] [] []⟩
        ⟨some Lab.pairCmp, v', mkS [] [] [] [] x (deintList y) [] [] []⟩
        (2 * y.length + 2) := by
  have h1 := phase_deintPop x y [] v
  simp only [List.append_nil] at h1
  have h2 := run_rev Stk.sU Stk.sY Lab.deintRest Lab.pairCmp (by decide) rfl
    { v with b1 := false, o1 := none } (mkS [] [] [] [] x [] [] (deintList y).reverse [])
  have h2e : Function.update (Function.update (mkS [] [] [] [] x [] [] (deintList y).reverse [])
      Stk.sU []) Stk.sY ((deintList y).reverse.reverse ++ []) =
      mkS [] [] [] [] x (deintList y) [] [] [] := by
    funext k; cases k <;> simp [mkS]
  have hl := deintList_length_le y
  have h2c : ReachesT ⟨some Lab.deintRest, { v with b1 := false, o1 := none }, mkS [] [] [] [] x [] [] (deintList y).reverse []⟩ ⟨some Lab.pairCmp, { v with b1 := false, o1 := none }, mkS [] [] [] [] x (deintList y) [] [] []⟩ ((deintList y).reverse.length + 1) := by exact reaches_congr_end h2 rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
  exact ⟨{ v with b1 := false, o1 := none }, rfl, eval_chain h1 h2c (by simp; omega)⟩

lemma phase_addY (x y out : List Bool) (v : Reg) (hb2 : v.b2 = false) :
    ∃ (out' : List Bool) (v' : Reg),
      v'.b3 = v.b3 ∧
      val out' = val out + val y ∧
      out'.length ≤ max out.length y.length + 1 ∧
      ReachesT
        ⟨some Lab.addY, v, mkS [] [] [] [] x y [] [] out⟩
        ⟨some Lab.addXBranch, v', mkS [] [] [] [] x y [] [] out'⟩
        (4 * (max out.length y.length + 2)) := by
  obtain ⟨vs, hb3, hadd⟩ := run_add Stk.sOut Stk.sY Stk.sT Stk.sU Lab.addY Lab.addYRestOut
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    v (mkS [] [] [] [] x y [] [] out)
  set s := (addRev out y false []).reverse
  have he : Function.update (Function.update (Function.update (Function.update
      (mkS [] [] [] [] x y [] [] out) Stk.sOut []) Stk.sY []) Stk.sT (addRev out y v.b2 []))
      Stk.sU (y.reverse ++ []) = mkS [] [] [] [] x [] s.reverse y.reverse [] := by
    funext k; cases k <;> simp [mkS, hb2, s]
  have hr1 := run_rev Stk.sT Stk.sOut Lab.addYRestOut Lab.addYRestY (by decide) rfl
    vs (mkS [] [] [] [] x [] s.reverse y.reverse [])
  have hr1e : Function.update (Function.update (mkS [] [] [] [] x [] s.reverse y.reverse [])
      Stk.sT []) Stk.sOut (s.reverse.reverse ++ []) = mkS [] [] [] [] x [] [] y.reverse s := by
    funext k; cases k <;> simp [mkS]
  have hr2 := run_rev Stk.sU Stk.sY Lab.addYRestY Lab.addXBranch (by decide) rfl
    { vs with o1 := none } (mkS [] [] [] [] x [] [] y.reverse s)
  have hr2e : Function.update (Function.update (mkS [] [] [] [] x [] [] y.reverse s)
      Stk.sU []) Stk.sY (y.reverse.reverse ++ []) = mkS [] [] [] [] x y [] [] s := by
    funext k; cases k <;> simp [mkS]
  have hsp := addRev_spec out y [] false
  simp only [List.reverse_nil, val_nil, List.length_nil, pow_zero, one_mul, zero_add,
    Bool.toNat_false, add_zero] at hsp
  have hslen : s.length ≤ max out.length y.length + 1 := by simp [s]; exact hsp.2
  have hadd' : ReachesT ⟨some Lab.addY, v, mkS [] [] [] [] x y [] [] out⟩
      ⟨some Lab.addYRestOut, vs, mkS [] [] [] [] x [] s.reverse y.reverse []⟩ (max out.length y.length + 1) := by
    exact reaches_congr_end hadd rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq, hb2, s])
  have hr1' : ReachesT ⟨some Lab.addYRestOut, vs, mkS [] [] [] [] x [] s.reverse y.reverse []⟩
      ⟨some Lab.addYRestY, { vs with o1 := none }, mkS [] [] [] [] x [] [] y.reverse s⟩ (s.reverse.length + 1) := by
    exact reaches_congr_end hr1 rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
  have hr2' : ReachesT ⟨some Lab.addYRestY, { vs with o1 := none }, mkS [] [] [] [] x [] [] y.reverse s⟩
      ⟨some Lab.addXBranch, { vs with o1 := none }, mkS [] [] [] [] x y [] [] s⟩ (y.reverse.length + 1) := by
    exact reaches_congr_end hr2 rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
  have hc : ReachesT ⟨some Lab.addY, v, mkS [] [] [] [] x y [] [] out⟩
      ⟨some Lab.addXBranch, { vs with o1 := none }, mkS [] [] [] [] x y [] [] s⟩ (4 * (max out.length y.length + 2)) :=
    eval_chain (eval_chain hadd' hr1' (le_refl _)) hr2' (by simp [s] at hslen ⊢; omega)
  exact ⟨s, { vs with o1 := none }, hb3, hsp.1, hslen, hc⟩

lemma phase_addX (x y out : List Bool) (v : Reg) (hb2 : v.b2 = false) :
    ∃ (out' : List Bool) (v' : Reg),
      val out' = val out + val x ∧
      out'.length ≤ max out.length x.length + 1 ∧
      ReachesT
        ⟨some Lab.addX, v, mkS [] [] [] [] x y [] [] out⟩
        ⟨some Lab.clrX, v', mkS [] [] [] [] x y [] [] out'⟩
        (4 * (max out.length x.length + 2)) := by
  obtain ⟨vs, _, hadd⟩ := run_add Stk.sOut Stk.sX Stk.sT Stk.sU Lab.addX Lab.addXRestOut
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    v (mkS [] [] [] [] x y [] [] out)
  set s := (addRev out x false []).reverse
  have he : Function.update (Function.update (Function.update (Function.update
      (mkS [] [] [] [] x y [] [] out) Stk.sOut []) Stk.sX []) Stk.sT (addRev out x v.b2 []))
      Stk.sU (x.reverse ++ []) = mkS [] [] [] [] [] y s.reverse x.reverse [] := by
    funext k; cases k <;> simp [mkS, hb2, s]
  have hr1 := run_rev Stk.sT Stk.sOut Lab.addXRestOut Lab.addXRestX (by decide) rfl
    vs (mkS [] [] [] [] [] y s.reverse x.reverse [])
  have hr1e : Function.update (Function.update (mkS [] [] [] [] [] y s.reverse x.reverse [])
      Stk.sT []) Stk.sOut (s.reverse.reverse ++ []) = mkS [] [] [] [] [] y [] x.reverse s := by
    funext k; cases k <;> simp [mkS]
  have hr2 := run_rev Stk.sU Stk.sX Lab.addXRestX Lab.clrX (by decide) rfl
    { vs with o1 := none } (mkS [] [] [] [] [] y [] x.reverse s)
  have hr2e : Function.update (Function.update (mkS [] [] [] [] [] y [] x.reverse s)
      Stk.sU []) Stk.sX (x.reverse.reverse ++ []) = mkS [] [] [] [] x y [] [] s := by
    funext k; cases k <;> simp [mkS]
  have hsp := addRev_spec out x [] false
  simp only [List.reverse_nil, val_nil, List.length_nil, pow_zero, one_mul, zero_add,
    Bool.toNat_false, add_zero] at hsp
  have hslen : s.length ≤ max out.length x.length + 1 := by simp [s]; exact hsp.2
  have hadd' : ReachesT ⟨some Lab.addX, v, mkS [] [] [] [] x y [] [] out⟩
      ⟨some Lab.addXRestOut, vs, mkS [] [] [] [] [] y s.reverse x.reverse []⟩ (max out.length x.length + 1) := by
    exact reaches_congr_end hadd rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq, hb2, s])
  have hr1' : ReachesT ⟨some Lab.addXRestOut, vs, mkS [] [] [] [] [] y s.reverse x.reverse []⟩
      ⟨some Lab.addXRestX, { vs with o1 := none }, mkS [] [] [] [] [] y [] x.reverse s⟩ (s.reverse.length + 1) := by
    exact reaches_congr_end hr1 rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
  have hr2' : ReachesT ⟨some Lab.addXRestX, { vs with o1 := none }, mkS [] [] [] [] [] y [] x.reverse s⟩
      ⟨some Lab.clrX, { vs with o1 := none }, mkS [] [] [] [] x y [] [] s⟩ (x.reverse.length + 1) := by
    exact reaches_congr_end hr2 rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
  have hc : ReachesT ⟨some Lab.addX, v, mkS [] [] [] [] x y [] [] out⟩
      ⟨some Lab.clrX, { vs with o1 := none }, mkS [] [] [] [] x y [] [] s⟩ (4 * (max out.length x.length + 2)) :=
    eval_chain (eval_chain hadd' hr1' (le_refl _)) hr2' (by simp [s] at hslen ⊢; omega)
  exact ⟨s, { vs with o1 := none }, hsp.1, hslen, hc⟩

lemma phase_mulLoop (rev x y out : List Bool) (v : Reg) :
    ∃ (out' : List Bool) (v' : Reg),
      v'.b3 = v.b3 ∧
      v'.b2 = false ∧
      val out' = mulHorner (val x) rev (val out) ∧
      out'.length ≤ max out.length x.length + 2 * rev.length ∧
      ReachesT
        ⟨some Lab.mulLoop, v, mkS [] rev [] [] x y [] [] out⟩
        ⟨some Lab.addY, v', mkS [] [] [] [] x y [] [] out'⟩
        (4 * rev.length * (max out.length x.length + 2 * rev.length + 4) + 1) := by
  induction rev generalizing out v with
  | nil =>
    refine ⟨out, { v with o1 := none, b2 := false }, rfl, rfl, rfl, by omega,
      eval_one_le _ _ _ (by omega) (by rw [gStep_eq]; simp [gProg, stepAux, mkS]; congr 2; funext k; cases k <;> simp [mkS])⟩
  | cons b bs ih =>
    have hb_step : gTM.step ⟨some Lab.mulLoop, v, mkS [] (b :: bs) [] [] x y [] [] out⟩ =
        some ⟨some (if b then Lab.mulAdd else Lab.mulLoop),
          if b then { v with o1 := some b, b2 := false } else { v with o1 := some b },
          mkS [] bs [] [] x y [] [] (false :: out)⟩ := by
      cases b <;>
        (rw [gStep_eq]; simp only [gProg, stepAux, mkS, List.head?_cons,
          Option.isSome_some, cond_true, Option.getD_some, List.tail_cons, cond_false,
          ↓reduceIte, Bool.false_eq_true]; congr 2; funext k; cases k <;> simp [mkS])
    cases b with
    | false =>
      obtain ⟨out', v', hb3, hb2, hv, hl, hr⟩ := ih (false :: out) { v with o1 := some false }
      have hv' : val out' = mulHorner (val x) (false :: bs) (val out) := by
        simpa [mulHorner, val_cons] using hv
      have htime : 4 * bs.length * (max (false :: out).length x.length + 2 * bs.length + 4) + 1 + 1 ≤
          4 * (false :: bs).length * (max out.length x.length + 2 * (false :: bs).length + 4) + 1 := by
        set N := max out.length x.length + 2 * (false :: bs).length + 4
        have hN1 : max (false :: out).length x.length + 2 * bs.length + 4 ≤ N := by
          simp only [List.length_cons, N]; omega
        have hbl : (false :: bs).length = bs.length + 1 := rfl
        rw [hbl]
        calc 4 * bs.length * (max (false :: out).length x.length + 2 * bs.length + 4) + 1 + 1
            ≤ 4 * bs.length * N + 1 + 4 * N := by
              have h1 := Nat.mul_le_mul_left (4 * bs.length) hN1
              omega
          _ = 4 * (bs.length + 1) * N + 1 := by ring
      exact ⟨out', v', hb3, hb2, hv', by simp only [List.length_cons] at hl ⊢; omega,
        eval_chain (eval_one _ _ (by simpa using hb_step)) hr htime⟩
    | true =>
      obtain ⟨vs, hb3a, hadd⟩ := run_add Stk.sOut Stk.sX Stk.sT Stk.sU Lab.mulAdd Lab.mulAddRestOut
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
        { v with o1 := some true, b2 := false } (mkS [] bs [] [] x y [] [] (false :: out))
      set s := (addRev (false :: out) x false []).reverse
      have he : Function.update (Function.update (Function.update (Function.update
          (mkS [] bs [] [] x y [] [] (false :: out)) Stk.sOut []) Stk.sX [])
          Stk.sT (addRev (false :: out) x false [])) Stk.sU (x.reverse ++ []) =
          mkS [] bs [] [] [] y s.reverse x.reverse [] := by
        funext k; cases k <;> simp [mkS, s]
      have hr1 := run_rev Stk.sT Stk.sOut Lab.mulAddRestOut Lab.mulAddRestX (by decide) rfl
        vs (mkS [] bs [] [] [] y s.reverse x.reverse [])
      have hr1e : Function.update (Function.update (mkS [] bs [] [] [] y s.reverse x.reverse [])
          Stk.sT []) Stk.sOut (s.reverse.reverse ++ []) = mkS [] bs [] [] [] y [] x.reverse s := by
        funext k; cases k <;> simp [mkS]
      have hr2 := run_rev Stk.sU Stk.sX Lab.mulAddRestX Lab.mulLoop (by decide) rfl
        { vs with o1 := none } (mkS [] bs [] [] [] y [] x.reverse s)
      have hr2e : Function.update (Function.update (mkS [] bs [] [] [] y [] x.reverse s)
          Stk.sU []) Stk.sX (x.reverse.reverse ++ []) = mkS [] bs [] [] x y [] [] s := by
        funext k; cases k <;> simp [mkS]
      have hsp := addRev_spec (false :: out) x [] false
      simp only [List.reverse_nil, val_nil, List.length_nil, pow_zero, one_mul, zero_add,
        Bool.toNat_false, add_zero] at hsp
      have hslen : s.length ≤ max (out.length + 1) x.length + 1 := by
        simp only [s, List.length_reverse]; simpa [List.length_cons] using hsp.2
      have hadd' : ReachesT ⟨some Lab.mulAdd, { v with o1 := some true, b2 := false }, mkS [] bs [] [] x y [] [] (false :: out)⟩
          ⟨some Lab.mulAddRestOut, vs, mkS [] bs [] [] [] y s.reverse x.reverse []⟩ (max (false :: out).length x.length + 1) :=
        reaches_congr_end hadd rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq, s])
      have hr1' : ReachesT ⟨some Lab.mulAddRestOut, vs, mkS [] bs [] [] [] y s.reverse x.reverse []⟩
          ⟨some Lab.mulAddRestX, { vs with o1 := none }, mkS [] bs [] [] [] y [] x.reverse s⟩ (s.reverse.length + 1) :=
        reaches_congr_end hr1 rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
      have hr2' : ReachesT ⟨some Lab.mulAddRestX, { vs with o1 := none }, mkS [] bs [] [] [] y [] x.reverse s⟩
          ⟨some Lab.mulLoop, { vs with o1 := none }, mkS [] bs [] [] x y [] [] s⟩ (x.reverse.length + 1) :=
        reaches_congr_end hr2 rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
      have hc_iter : ReachesT ⟨some Lab.mulLoop, v, mkS [] (true :: bs) [] [] x y [] [] out⟩
          ⟨some Lab.mulLoop, { vs with o1 := none }, mkS [] bs [] [] x y [] [] s⟩
          (x.length + 1 + (s.length + 1 + (max (false :: out).length x.length + 1 + 1))) :=
        eval_chain (eval_chain (eval_chain (eval_one _ _ hb_step)
          hadd' (le_refl _)) hr1' (le_refl _)) hr2' (by simp)
      obtain ⟨out', v', hb3, hb2, hv, hl, hr⟩ := ih s { vs with o1 := none }
      have hv' : val out' = mulHorner (val x) (true :: bs) (val out) := by
        rw [hv, hsp.1]; simp [mulHorner, val_cons]
      have hlen' : out'.length ≤ max out.length x.length + 2 * (true :: bs).length := by
        simp only [List.length_cons]; omega
      have htime : 4 * bs.length * (max s.length x.length + 2 * bs.length + 4) + 1 +
          (x.length + 1 + (s.length + 1 + (max (false :: out).length x.length + 1 + 1))) ≤
          4 * (true :: bs).length * (max out.length x.length + 2 * (true :: bs).length + 4) + 1 := by
        set N := max out.length x.length + 2 * (true :: bs).length + 4
        have hN1 : max s.length x.length + 2 * bs.length + 4 ≤ N := by
          simp only [List.length_cons, N]; omega
        have hN2 : x.length + 1 + (s.length + 1 + (max (false :: out).length x.length + 1 + 1)) ≤
            4 * N := by
          simp only [List.length_cons, N]; omega
        have hbl : (true :: bs).length = bs.length + 1 := rfl
        rw [hbl]
        calc 4 * bs.length * (max s.length x.length + 2 * bs.length + 4) + 1 +
                (x.length + 1 + (s.length + 1 + (max (false :: out).length x.length + 1 + 1)))
            ≤ 4 * bs.length * N + 1 + 4 * N :=
              Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hN1) 1) hN2
          _ = 4 * (bs.length + 1) * N + 1 := by ring
      exact ⟨out', v', by rw [hb3, hb3a], hb2, hv', hlen', eval_chain hc_iter hr (by simp only [List.length_reverse] at *; exact htime)⟩

lemma phase_strip (xs : List Bool) (v : Reg) :
    ReachesT
      ⟨some Lab.strip1, v, mkS [] [] [] [] [] [] [] [] xs⟩
      ⟨none, {}, mkS [] [] [] [] [] [] [] [] (encodeNat (val xs))⟩
      (4 * xs.length + 5) := by
  have h1 := run_rev Stk.sOut Stk.sU Lab.strip1 Lab.strip2 (by decide) rfl
    v (mkS [] [] [] [] [] [] [] [] xs)
  have h1e : Function.update (Function.update (mkS [] [] [] [] [] [] [] [] xs) Stk.sOut [])
      Stk.sU (xs.reverse ++ []) = mkS [] [] [] [] [] [] [] xs.reverse [] := by
    funext k; cases k <;> simp [mkS]
  have h3 : ∀ (us os : List Bool) (w : Reg),
      ReachesT ⟨some Lab.strip3, w, mkS [] [] [] [] [] [] [] us os⟩
        ⟨none, {}, mkS [] [] [] [] [] [] [] [] (us.reverse ++ os)⟩
        (us.length + 1) := by
    intro us
    induction us with
    | nil =>
      intro os w; apply eval_one; rw [gStep_eq]; simp [gProg, stepAux, mkS]; congr 2; funext k; cases k <;> simp [mkS]
    | cons u us ih =>
      intro os w
      have hs : gTM.step ⟨some Lab.strip3, w, mkS [] [] [] [] [] [] [] (u :: us) os⟩ =
          some ⟨some Lab.strip3, { w with o1 := some u },
            mkS [] [] [] [] [] [] [] us (u :: os)⟩ := by
        rw [gStep_eq]; simp only [gProg, stepAux, mkS, List.head?_cons,
          Option.isSome_some, cond_true, Option.getD_some, List.tail_cons]
        congr 2; funext k; cases k <;> simp [mkS]
      simpa [List.append_assoc] using eval_chain (eval_one _ _ hs) (ih (u :: os) _) (show (us.length + 1) + 1 ≤ (u :: us).length + 1 by simp)
  have h2 : ∀ (us : List Bool) (w : Reg),
      ReachesT ⟨some Lab.strip2, w, mkS [] [] [] [] [] [] [] us []⟩
        ⟨none, {}, mkS [] [] [] [] [] [] [] [] (dropLeadingFalse us).reverse⟩
        (2 * us.length + 2) := by
    intro us
    induction us with
    | nil =>
      intro w
      have hs : gTM.step ⟨some Lab.strip2, w, mkS [] [] [] [] [] [] [] [] []⟩ =
          some ⟨some Lab.strip3, { w with o1 := none }, mkS [] [] [] [] [] [] [] [] []⟩ := by
        rw [gStep_eq]; simp only [gProg, stepAux, mkS, List.head?_nil, Option.isSome_none, cond_false]
        have hf : ((none : Option Bool) == some false) = false := rfl
        rw [hf]; simp only [cond_false]
        congr 2; funext k; cases k <;> simp [mkS, stk_upd_eq]
      have ht := h3 [] [] { w with o1 := none }
      simpa [dropLeadingFalse] using eval_chain (eval_one _ _ hs) ht (show (0 + 1) + 1 ≤ 2 * 0 + 2 by omega)
    | cons u us ih =>
      intro w
      cases u with
      | false =>
        have hs : gTM.step ⟨some Lab.strip2, w, mkS [] [] [] [] [] [] [] (false :: us) []⟩ =
            some ⟨some Lab.strip2, { w with o1 := some false },
              mkS [] [] [] [] [] [] [] us []⟩ := by
          rw [gStep_eq]; simp only [gProg, stepAux, mkS, List.head?_cons,
            beq_self_eq_true, cond_true, List.tail_cons]
          congr 2; funext k; cases k <;> simp [mkS]
        simpa [dropLeadingFalse] using eval_chain (eval_one _ _ hs) (ih _) (show (2 * us.length + 2) + 1 ≤ 2 * (false :: us).length + 2 by simp; try omega)
      | true =>
        have hs : gTM.step ⟨some Lab.strip2, w, mkS [] [] [] [] [] [] [] (true :: us) []⟩ =
            some ⟨some Lab.strip3, { w with o1 := some true },
              mkS [] [] [] [] [] [] [] us [true]⟩ := by
          rw [gStep_eq]; simp only [gProg, stepAux, mkS, List.head?_cons,
            Option.isSome_some, Option.getD_some, List.tail_cons]
          have hf : ((some true : Option Bool) == some false) = false := rfl
          rw [hf]; simp only [cond_false, cond_true]
          congr 2; funext k; cases k <;> simp [mkS, stk_upd_eq]
        have ht := h3 us [true] { w with o1 := some true }
        simpa [dropLeadingFalse] using eval_chain (eval_one _ _ hs) ht (show (us.length + 1) + 1 ≤ 2 * (true :: us).length + 2 by simp; omega)
  have h1' : ReachesT ⟨some Lab.strip1, v, mkS [] [] [] [] [] [] [] [] xs⟩
      ⟨some Lab.strip2, { v with o1 := none }, mkS [] [] [] [] [] [] [] xs.reverse []⟩ (xs.length + 1) :=
    reaches_congr_end h1 rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
  have hc : ReachesT ⟨some Lab.strip1, v, mkS [] [] [] [] [] [] [] [] xs⟩
      ⟨none, {}, mkS [] [] [] [] [] [] [] [] (dropLeadingFalse xs.reverse).reverse⟩ (4 * xs.length + 5) :=
    eval_chain h1' (h2 xs.reverse { v with o1 := none }) (by simp; omega)
  rwa [← encodeNat_val_eq_strip xs] at hc

lemma phase_copyX_to_halt (isLt : Bool) (a b : List Bool) (v : Reg) (hb3 : v.b3 = isLt) :
    ReachesT
      ⟨some Lab.copyX1, v, mkS [] [] [] [] a b [] [] []⟩
      ⟨none, {}, mkS [] [] [] [] [] [] [] []
        (encodeNat (if isLt then val a * val a + val b else val a * val a + val a + val b))⟩
      (30 * (max a.length b.length + 3) ^ 2 + 40) := by
  set M := max a.length b.length
  have hc1 := run_rev Stk.sX Stk.sT Lab.copyX1 Lab.copyX2 (by decide) rfl
    v (mkS [] [] [] [] a b [] [] [])
  have hc1e : Function.update (Function.update (mkS [] [] [] [] a b [] [] []) Stk.sX [])
      Stk.sT (a.reverse ++ []) = mkS [] [] [] [] [] b a.reverse [] [] := by
    funext k; cases k <;> simp [mkS]
  have hc2 := run_copy2 Stk.sT Stk.sX Stk.sU Lab.copyX2 Lab.copyX3
    (by decide) (by decide) (by decide) rfl
    { v with o1 := none } (mkS [] [] [] [] [] b a.reverse [] [])
  have hc2e : Function.update (Function.update (Function.update
      (mkS [] [] [] [] [] b a.reverse [] []) Stk.sT [])
      Stk.sX (a.reverse.reverse ++ [])) Stk.sU (a.reverse.reverse ++ []) =
      mkS [] [] [] [] a b [] a [] := by
    funext k; cases k <;> simp [mkS]
  have hc3 := run_rev Stk.sU Stk.sRev Lab.copyX3 Lab.mulLoop (by decide) rfl
    { v with o1 := none } (mkS [] [] [] [] a b [] a [])
  have hc3e : Function.update (Function.update (mkS [] [] [] [] a b [] a []) Stk.sU [])
      Stk.sRev (a.reverse ++ []) = mkS [] a.reverse [] [] a b [] [] [] := by
    funext k; cases k <;> simp [mkS]
  obtain ⟨out1, v1, hv1b3, hv1b2, hv1val, hv1len, hmul⟩ := phase_mulLoop a.reverse a b [] { v with o1 := none }
  have hv1val' : val out1 = val a * val a := by
    rw [hv1val, val_nil, mulHorner_eq]; simp
  have hv1len' : out1.length ≤ 3 * M := by
    simp only [List.length_nil, List.length_reverse] at hv1len; omega
  obtain ⟨out2, v2, hv2b3, hv2val, hv2len, haddY⟩ := phase_addY a b out1 v1 hv1b2
  have hv2val' : val out2 = val a * val a + val b := by rw [hv2val, hv1val']
  have hv2len' : out2.length ≤ 3 * M + 1 := by omega
  have hv2b3' : v2.b3 = isLt := by rw [hv2b3, hv1b3, hb3]
  have hc1' : ReachesT ⟨some Lab.copyX1, v, mkS [] [] [] [] a b [] [] []⟩
      ⟨some Lab.copyX2, { v with o1 := none }, mkS [] [] [] [] [] b a.reverse [] []⟩ (a.length + 1) :=
    reaches_congr_end hc1 rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
  have hc2' : ReachesT ⟨some Lab.copyX2, { v with o1 := none }, mkS [] [] [] [] [] b a.reverse [] []⟩
      ⟨some Lab.copyX3, { v with o1 := none }, mkS [] [] [] [] a b [] a []⟩ (a.reverse.length + 1) :=
    reaches_congr_end hc2 rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
  have hc3' : ReachesT ⟨some Lab.copyX3, { v with o1 := none }, mkS [] [] [] [] a b [] a []⟩
      ⟨some Lab.mulLoop, { v with o1 := none }, mkS [] a.reverse [] [] a b [] [] []⟩ (a.length + 1) :=
    reaches_congr_end hc3 rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
  have hcopy_mul_y : ReachesT ⟨some Lab.copyX1, v, mkS [] [] [] [] a b [] [] []⟩
      ⟨some Lab.addXBranch, v2, mkS [] [] [] [] a b [] [] out2⟩
      (4 * M * (3 * M + 4) + 15 * M + 15) :=
    eval_chain (eval_chain (eval_chain (eval_chain hc1' hc2' (le_refl _))
      hc3' (le_refl _)) hmul (show 4 * a.reverse.length * (max ([] : List Bool).length a.length + 2 * a.reverse.length + 4) + 1 + _ ≤ 4 * M * (3 * M + 4) + 3 * M + 5 by
        simp only [List.length_nil, List.length_reverse]
        have h1 : a.length ≤ M := le_max_left _ _
        have h2 : max 0 a.length + 2 * a.length + 4 ≤ 3 * M + 4 := by omega
        have h3 : 4 * a.length * (max 0 a.length + 2 * a.length + 4) ≤ 4 * M * (3 * M + 4) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 h1) h2
        omega))
      haddY (by omega)
  have hfin_from_clrX : ∀ (o : List Bool) (w : Reg), o.length ≤ 3 * M + 2 →
      ReachesT ⟨some Lab.clrX, w, mkS [] [] [] [] a b [] [] o⟩
        ⟨none, {}, mkS [] [] [] [] [] [] [] [] (encodeNat (val o))⟩
        (16 * M + 20) := by
    intro o w ho
    have hx := run_clear Stk.sX Lab.clrX Lab.clrY rfl w (mkS [] [] [] [] a b [] [] o)
    have hxe : Function.update (mkS [] [] [] [] a b [] [] o) Stk.sX [] =
        mkS [] [] [] [] [] b [] [] o := by
      funext k; cases k <;> simp [mkS]
    have hy := run_clear Stk.sY Lab.clrY Lab.strip1 rfl { w with o1 := none }
      (mkS [] [] [] [] [] b [] [] o)
    have hye : Function.update (mkS [] [] [] [] [] b [] [] o) Stk.sY [] =
        mkS [] [] [] [] [] [] [] [] o := by
      funext k; cases k <;> simp [mkS]
    have hs := phase_strip o { w with o1 := none }
    have hx' : ReachesT ⟨some Lab.clrX, w, mkS [] [] [] [] a b [] [] o⟩
        ⟨some Lab.clrY, { w with o1 := none }, mkS [] [] [] [] [] b [] [] o⟩ (a.length + 1) :=
      reaches_congr_end hx rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
    have hy' : ReachesT ⟨some Lab.clrY, { w with o1 := none }, mkS [] [] [] [] [] b [] [] o⟩
        ⟨some Lab.strip1, { w with o1 := none }, mkS [] [] [] [] [] [] [] [] o⟩ (b.length + 1) :=
      reaches_congr_end hy rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
    exact eval_chain (eval_chain hx' hy' (le_refl _)) hs (by omega)
  cases isLt with
  | true =>
    have hb : gTM.step ⟨some Lab.addXBranch, v2, mkS [] [] [] [] a b [] [] out2⟩ =
        some ⟨some Lab.clrX, v2, mkS [] [] [] [] a b [] [] out2⟩ := by
      rw [gStep_eq]; simp [gProg, stepAux, hv2b3']; rfl
    have hclr := hfin_from_clrX out2 v2 (by omega)
    rw [hv2val'] at hclr
    have htot : ReachesT ⟨some Lab.copyX1, v, mkS [] [] [] [] a b [] [] []⟩
        ⟨none, {}, mkS [] [] [] [] [] [] [] [] (encodeNat (val a * val a + val b))⟩
        (30 * (M + 3) ^ 2 + 40) :=
      eval_chain (eval_chain hcopy_mul_y (eval_one _ _ hb) (le_refl _)) hclr (by
        have h1 : 4 * M * (3 * M + 4) = 12 * (M * M) + 16 * M := by ring
        have h2 : (M + 3) ^ 2 = M * M + 6 * M + 9 := by ring
        rw [h1, h2]; omega)
    simpa using htot
  | false =>
    have hb : gTM.step ⟨some Lab.addXBranch, v2, mkS [] [] [] [] a b [] [] out2⟩ =
        some ⟨some Lab.addX, { v2 with b2 := false }, mkS [] [] [] [] a b [] [] out2⟩ := by
      rw [gStep_eq]; simp [gProg, stepAux, hv2b3']; rfl
    obtain ⟨out3, v3, hv3val, hv3len, haddX⟩ := phase_addX a b out2 { v2 with b2 := false } rfl
    have hv3val' : val out3 = val a * val a + val a + val b := by rw [hv3val, hv2val']; ring
    have hv3len' : out3.length ≤ 3 * M + 2 := by omega
    have hclr := hfin_from_clrX out3 v3 hv3len'
    rw [hv3val'] at hclr
    have htot : ReachesT ⟨some Lab.copyX1, v, mkS [] [] [] [] a b [] [] []⟩
        ⟨none, {}, mkS [] [] [] [] [] [] [] [] (encodeNat (val a * val a + val a + val b))⟩
        (30 * (M + 3) ^ 2 + 40) :=
      eval_chain (eval_chain (eval_chain hcopy_mul_y (eval_one _ _ hb) (le_refl _))
        haddX (le_refl _)) hclr (by
          have h1 : 4 * M * (3 * M + 4) = 12 * (M * M) + 16 * M := by ring
          have h2 : (M + 3) ^ 2 = M * M + 6 * M + 9 := by ring
          rw [h1, h2]; omega)
    simpa using htot

lemma phase_pair_to_halt (x y : List Bool) (v : Reg) (hb1 : v.b1 = false) :
    ReachesT
      ⟨some Lab.pairCmp, v, mkS [] [] [] [] x y [] [] []⟩
      ⟨none, {}, mkS [] [] [] [] [] [] [] [] (encodeNat (Nat.pair (val x) (val y)))⟩
      (40 * (max x.length y.length + 3) ^ 2 + 100) := by
  set M := max x.length y.length
  have h1 := run_cmp Stk.sX Stk.sY Stk.sT Stk.sU Lab.pairCmp Lab.pairCmpRestX
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    v (mkS [] [] [] [] x y [] [] [])
  have h1e : Function.update (Function.update (Function.update (Function.update
      (mkS [] [] [] [] x y [] [] []) Stk.sX []) Stk.sY []) Stk.sT (x.reverse ++ []))
      Stk.sU (y.reverse ++ []) = mkS [] [] [] [] [] [] x.reverse y.reverse [] := by
    funext k; cases k <;> simp [mkS]
  have hcmpv : cmpAux x y v.b1 = decide (val x < val y) := by
    rw [hb1, Bool.eq_iff_iff, decide_eq_true_iff, cmpAux_spec]; simp
  set w1 : Reg := { v with b1 := decide (val x < val y), o1 := none, o2 := none }
  have h2 := run_rev Stk.sT Stk.sX Lab.pairCmpRestX Lab.pairCmpRestY (by decide) rfl
    w1 (mkS [] [] [] [] [] [] x.reverse y.reverse [])
  have h2e : Function.update (Function.update (mkS [] [] [] [] [] [] x.reverse y.reverse [])
      Stk.sT []) Stk.sX (x.reverse.reverse ++ []) = mkS [] [] [] [] x [] [] y.reverse [] := by
    funext k; cases k <;> simp [mkS]
  have h3 := run_rev Stk.sU Stk.sY Lab.pairCmpRestY Lab.pairSaveCmp (by decide) rfl
    { w1 with o1 := none } (mkS [] [] [] [] x [] [] y.reverse [])
  have h3e : Function.update (Function.update (mkS [] [] [] [] x [] [] y.reverse [])
      Stk.sU []) Stk.sY (y.reverse.reverse ++ []) = mkS [] [] [] [] x y [] [] [] := by
    funext k; cases k <;> simp [mkS]
  have h1' : ReachesT ⟨some Lab.pairCmp, v, mkS [] [] [] [] x y [] [] []⟩
      ⟨some Lab.pairCmpRestX, w1, mkS [] [] [] [] [] [] x.reverse y.reverse []⟩ (max x.length y.length + 1) :=
    reaches_congr_end h1 (by simp [w1, mkS, hcmpv]) (fun k => by cases k <;> simp [mkS, stk_upd_eq])
  have h2' : ReachesT ⟨some Lab.pairCmpRestX, w1, mkS [] [] [] [] [] [] x.reverse y.reverse []⟩
      ⟨some Lab.pairCmpRestY, { w1 with o1 := none }, mkS [] [] [] [] x [] [] y.reverse []⟩ (x.reverse.length + 1) :=
    reaches_congr_end h2 rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
  have h3' : ReachesT ⟨some Lab.pairCmpRestY, { w1 with o1 := none }, mkS [] [] [] [] x [] [] y.reverse []⟩
      ⟨some Lab.pairSaveCmp, { w1 with o1 := none }, mkS [] [] [] [] x y [] [] []⟩ (y.reverse.length + 1) :=
    reaches_congr_end h3 rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
  have hc13 := eval_chain (eval_chain h1' h2' (le_refl _)) h3' (le_refl _)
  by_cases hlt : val x < val y
  · have hb : gTM.step ⟨some Lab.pairSaveCmp, { w1 with o1 := none },
        mkS [] [] [] [] x y [] [] []⟩ =
        some ⟨some Lab.swap1, { w1 with b3 := true, b1 := false, o1 := none },
          mkS [] [] [] [] x y [] [] []⟩ := by
      rw [gStep_eq]; simp [gProg, stepAux, w1, hlt]
      exact congrArg (fun S => some ({ l := some Lab.swap1, var := { w1 with b3 := true, b1 := false, o1 := none }, stk := S } : gTM.Cfg))
        (by funext k; cases k <;> simp [mkS])
    set ws : Reg := { w1 with b3 := true, b1 := false, o1 := none }
    have hs1 := run_rev Stk.sX Stk.sT Lab.swap1 Lab.swap2 (by decide) rfl
      ws (mkS [] [] [] [] x y [] [] [])
    have hs1e : Function.update (Function.update (mkS [] [] [] [] x y [] [] []) Stk.sX [])
        Stk.sT (x.reverse ++ []) = mkS [] [] [] [] [] y x.reverse [] [] := by
      funext k; cases k <;> simp [mkS]
    have hs2 := run_rev Stk.sY Stk.sU Lab.swap2 Lab.swap3 (by decide) rfl
      ws (mkS [] [] [] [] [] y x.reverse [] [])
    have hs2e : Function.update (Function.update (mkS [] [] [] [] [] y x.reverse [] []) Stk.sY [])
        Stk.sU (y.reverse ++ []) = mkS [] [] [] [] [] [] x.reverse y.reverse [] := by
      funext k; cases k <;> simp [mkS]
    have hs3 := run_rev Stk.sT Stk.sY Lab.swap3 Lab.swap4 (by decide) rfl
      ws (mkS [] [] [] [] [] [] x.reverse y.reverse [])
    have hs3e : Function.update (Function.update (mkS [] [] [] [] [] [] x.reverse y.reverse [])
        Stk.sT []) Stk.sY (x.reverse.reverse ++ []) = mkS [] [] [] [] [] x [] y.reverse [] := by
      funext k; cases k <;> simp [mkS]
    have hs4 := run_rev Stk.sU Stk.sX Lab.swap4 Lab.copyX1 (by decide) rfl
      ws (mkS [] [] [] [] [] x [] y.reverse [])
    have hs4e : Function.update (Function.update (mkS [] [] [] [] [] x [] y.reverse [])
        Stk.sU []) Stk.sX (y.reverse.reverse ++ []) = mkS [] [] [] [] y x [] [] [] := by
      funext k; cases k <;> simp [mkS]
    have hs1' : ReachesT ⟨some Lab.swap1, ws, mkS [] [] [] [] x y [] [] []⟩
        ⟨some Lab.swap2, ws, mkS [] [] [] [] [] y x.reverse [] []⟩ (x.length + 1) :=
      reaches_congr_end hs1 rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
    have hs2' : ReachesT ⟨some Lab.swap2, ws, mkS [] [] [] [] [] y x.reverse [] []⟩
        ⟨some Lab.swap3, ws, mkS [] [] [] [] [] [] x.reverse y.reverse []⟩ (y.length + 1) :=
      reaches_congr_end hs2 rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
    have hs3' : ReachesT ⟨some Lab.swap3, ws, mkS [] [] [] [] [] [] x.reverse y.reverse []⟩
        ⟨some Lab.swap4, ws, mkS [] [] [] [] [] x [] y.reverse []⟩ (x.reverse.length + 1) :=
      reaches_congr_end hs3 rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
    have hs4' : ReachesT ⟨some Lab.swap4, ws, mkS [] [] [] [] [] x [] y.reverse []⟩
        ⟨some Lab.copyX1, ws, mkS [] [] [] [] y x [] [] []⟩ (y.reverse.length + 1) :=
      reaches_congr_end hs4 rfl (fun k => by cases k <;> simp [mkS, stk_upd_eq])
    have hsw := eval_chain (eval_chain (eval_chain (eval_chain (eval_chain hc13 (eval_one _ _ hb) (le_refl _))
      hs1' (le_refl _)) hs2' (le_refl _)) hs3' (le_refl _)) hs4' (show _ ≤ 7 * M + 10 by simp; omega)
    have hrest := phase_copyX_to_halt true y x ws rfl
    have hpair : Nat.pair (val x) (val y) = val y * val y + val x := by simp [Nat.pair, hlt]
    have hmax : max y.length x.length = M := max_comm _ _
    rw [hmax] at hrest
    have htot := eval_chain hsw hrest (show (30 * (M + 3) ^ 2 + 40) + (7 * M + 10) ≤ 40 * (M + 3) ^ 2 + 100 by
      have : 7 * M ≤ 10 * (M * M) + 60 * M + 90 := by have := Nat.zero_le (M * M); omega
      have hsq : (M + 3) ^ 2 = M * M + 6 * M + 9 := by ring
      rw [hsq]; omega)
    simpa [hpair] using htot
  · have hb : gTM.step ⟨some Lab.pairSaveCmp, { w1 with o1 := none },
        mkS [] [] [] [] x y [] [] []⟩ =
        some ⟨some Lab.copyX1, { w1 with b3 := false, b1 := false, o1 := none },
          mkS [] [] [] [] x y [] [] []⟩ := by
      rw [gStep_eq]; simp [gProg, stepAux, w1, hlt]
      exact congrArg (fun S => some ({ l := some Lab.copyX1, var := { w1 with b3 := false, b1 := false, o1 := none }, stk := S } : gTM.Cfg))
        (by funext k; cases k <;> simp [mkS])
    have hrest := phase_copyX_to_halt false x y { w1 with b3 := false, b1 := false, o1 := none } rfl
    have hpair : Nat.pair (val x) (val y) = val x * val x + val x + val y := by simp [Nat.pair, hlt]
    have hc14 := eval_chain hc13 (eval_one _ _ hb) (show 1 + _ ≤ 3 * M + 5 by simp; omega)
    have htot := eval_chain hc14 hrest (show (30 * (M + 3) ^ 2 + 40) + (3 * M + 5) ≤ 40 * (M + 3) ^ 2 + 100 by
      have : 3 * M ≤ 10 * (M * M) + 60 * M + 90 := by have := Nat.zero_le (M * M); omega
      have hsq : (M + 3) ^ 2 = M * M + 6 * M + 9 := by ring
      rw [hsq]; omega)
    simpa [hpair] using htot

/-! ### Part 6: Polynomial-time computability of `gFun` and proof of `H1` -/

noncomputable def gTimePoly : Polynomial ℕ :=
  Polynomial.C 400 * (Polynomial.X + Polynomial.C 6) ^ 2 + Polynomial.C 400

noncomputable def gComputableInPolyTime :
    TM2ComputableInPolyTime encodingNatBool.encode encodingNatBool.encode gFun where
  tm := gTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := gTimePoly
  outputsFun n := by
    simp only [TM2OutputsInTime, Option.map_some, Equiv.invFun_as_coe, Equiv.refl_symm, Equiv.coe_refl, List.map_id]
    set inp := encodeNat n
    set L := inp.length
    change EvalsToInTime gTM.step (initList gTM inp) (some (haltList gTM (encodeNat (gFun n)))) (gTimePoly.eval L)
    have hinit : initList gTM inp = ⟨some Lab.initRev, {}, mkS inp [] [] [] [] [] [] [] []⟩ := by
      dsimp only [initList, gTM]; congr 1; funext k; cases k <;> simp [mkS]
    have hhalt : haltList gTM (encodeNat (gFun n)) =
        ⟨none, {}, mkS [] [] [] [] [] [] [] [] (encodeNat (gFun n))⟩ := by
      dsimp only [haltList, gTM]; congr 1; funext k; cases k <;> simp [mkS]
    rw [hinit, hhalt]
    refine Classical.choice ?_
    -- Phase 1: initRev
    have hp1 := phase_initRev inp [] false {} rfl
    set bs := if xor false (inp.length % 2 == 1) then false :: (inp.reverse ++ []) else inp.reverse ++ []
    have hbs_even : bs.length % 2 = 0 := by
      by_cases h : inp.length % 2 = 1
      · simp [bs, h]; omega
      · simp [bs, h]; omega
    have hbs_val : val bs.reverse = n := by
      by_cases h : inp.length % 2 = 1
      · simp only [bs, h, beq_self_eq_true, Bool.false_xor, ↓reduceIte, List.append_nil,
          List.reverse_cons, List.reverse_reverse, val_append_false, inp, val_encodeNat]
      · have h0 : (inp.length % 2 == 1) = false := by simp; omega
        simp only [bs, h0, Bool.false_xor, Bool.false_eq_true, ↓reduceIte, List.append_nil,
          List.reverse_reverse, inp, val_encodeNat]
    have hbs_len : bs.length ≤ L + 1 := by
      by_cases h : inp.length % 2 = 1 <;> simp [bs, h, L]
    -- Phase 2: sqrt
    obtain ⟨q, r, v2, hqv, hrv, hql, hrl, hv2b1, hp2⟩ :=
      phase_sqrt_all bs [] [] 0 { b1 := false, o1 := none } hbs_even (by simp) (by simp) (by simp)
    simp only [zero_mul, zero_add, hbs_val] at hqv hrv
    -- Phase 3: unpair
    obtain ⟨x, y, v3, hxv, hyv, hxl, hyl, hp3⟩ := phase_unpair q r v2 hv2b1
    -- Phase 4: deinterleave
    obtain ⟨v4, hv4b1, hp4⟩ := phase_deint x y v3
    -- Phase 5+6: pair + cleanup + strip
    have hp5 := phase_pair_to_halt x (deintList y) v4 hv4b1
    have hres : Nat.pair (val x) (val (deintList y)) = gFun n := by
      rw [val_deintList, hxv, hyv]
      simp only [gFun, Nat.unpair, hqv, hrv]
      split_ifs <;> rfl
    rw [hres] at hp5
    have hmax_qr : max q.length r.length ≤ 2 * L + 2 := by
      simp only [List.length_nil, zero_add, Nat.max_self] at hql hrl; omega
    have hmax_xy : max x.length y.length ≤ 2 * L + 2 := by omega
    have hmax_xdy : max x.length (deintList y).length ≤ 2 * L + 2 := by
      have := deintList_length_le y; omega
    have hc12 := eval_chain hp1 hp2 (le_refl _)
    have hc13 := eval_chain hc12 hp3 (le_refl _)
    have hc14 := eval_chain hc13 hp4 (le_refl _)
    exact eval_chain hc14 hp5 (by
      simp only [gTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, List.length_nil, zero_add, Nat.max_self]
      have h1 : bs.length ≤ L + 1 := hbs_len
      have h2 : max x.length y.length ≤ 2 * L + 2 := hmax_xy
      have h3 : max x.length (deintList y).length ≤ 2 * L + 2 := hmax_xdy
      have hsq1 : (L + 6) ^ 2 = L * L + 12 * L + 36 := by ring
      have hsq2 : (max x.length (deintList y).length + 3) ^ 2 ≤ (2 * L + 5) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have hsq3 : (2 * L + 5) ^ 2 = 4 * (L * L) + 20 * L + 25 := by ring
      have hp2b : 10 * bs.length * (bs.length + 2) ≤ 10 * (L + 1) * (L + 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 10 h1) (by omega)
      have hp2e : 10 * (L + 1) * (L + 3) = 10 * (L * L) + 40 * L + 30 := by ring
      rw [hsq1]; omega)

end OMA.P_opg_p_vs_pspace_R1_H2_R2_H1

theorem OMA.solution : OMA.R_opg_p_vs_pspace_R1_H2_R2.H1 := by
  intro W ⟨hW⟩
  refine ⟨W ∘ OMA.P_opg_p_vs_pspace_R1_H2_R2_H1.gFun,
    ⟨OMA.P_opg_p_vs_pspace_R1_H2_R2_H1.tmComp
      OMA.P_opg_p_vs_pspace_R1_H2_R2_H1.gComputableInPolyTime hW⟩, ?_⟩
  intro x u t hlen
  simp only [Function.comp_apply, OMA.P_opg_p_vs_pspace_R1_H2_R2_H1.gFun_pair_interleave x u t hlen]
