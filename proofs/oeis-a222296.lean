import OMAStatements.S_oeis_a222296

namespace FastTree
abbrev Q (a : ℕ) := 2^a-1
abbrev M := Q 60
abbrev T : ℕ := 92400
abbrev U : ℕ := 2^111
abbrev B : ℕ := 2^110 * Q 60 * Q 14 * Q 19 * Q 31 * Q 107
abbrev wt (n : ℕ) := (Nat.digits 2 n).count 1
lemma wt_step (n : ℕ) : wt n = wt (n / 2) + n % 2 := by
  by_cases hn : n = 0
  · simp [hn, wt]
  · unfold wt
    rw [Nat.digits_eq_cons_digits_div (by decide) hn, List.count_cons]
    by_cases h : n % 2 = 1
    · simp [h]
    · have : n % 2 = 0 := by omega
      simp [this]
lemma wt_succ_le (n : ℕ) : wt (n+1) ≤ wt n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [wt_step (n+1), wt_step n]
    by_cases e : n % 2 = 0
    · rw [show (n+1)/2 = n/2 by omega]; omega
    · rw [show (n+1)/2 = n/2+1 by omega]; have hh := ih (n/2) (by omega); omega
lemma wt_add_le (a b : ℕ) : wt (a+b) ≤ wt a + wt b := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases ha : a = 0
    · simp [ha, wt]
    have hh := ih (a/2) (by omega) (b/2)
    have hc := wt_succ_le (a/2+b/2)
    rw [wt_step (a+b)]
    conv_rhs => rw [wt_step a, wt_step b]
    by_cases e : a%2+b%2 < 2
    · rw [show (a+b)/2 = a/2+b/2 by omega]; omega
    · rw [show (a+b)/2 = a/2+b/2+1 by omega]; omega
lemma wt_blocks (p n : ℕ) : wt n = wt (n/2^p) + wt (n%2^p) := by
  induction p generalizing n with
  | zero => simp [wt, Nat.mod_one]
  | succ p ih =>
    rw [wt_step n, ih (n/2), wt_step (n%2^(p+1))]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mod_mul, Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.div_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2))]
    simp [Nat.add_assoc]
lemma rep (p n : ℕ) (hp : 1 < 2^p) (hn : 0 < n) : ∃ z, 0 < z ∧ z < 2^p ∧ z ≡ n [MOD Q p] ∧ wt z ≤ wt n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 2^p
    · exact ⟨n, hn, hsmall, Nat.ModEq.refl _, le_rfl⟩
    let q := n/2^p
    let r := n%2^p
    have hq : 0 < q := Nat.div_pos (by omega) (by omega)
    have he : r + 2^p*q = n := Nat.mod_add_div _ _
    have hm : (2^p-1)*q + q = 2^p*q := by rw [← Nat.succ_mul]; congr 1; omega
    have hmpos : 0 < (2^p-1)*q := Nat.mul_pos (by omega) hq
    obtain ⟨z, hz, hz', hc, hw⟩ := ih (q+r) (by omega) (by omega)
    refine ⟨z, hz, hz', hc.trans ?_, hw.trans ?_⟩
    · have heq : n = (q+r)+q*(2^p-1) := by rw [Nat.mul_comm q]; omega
      rw [heq, Nat.ModEq, Nat.add_mul_mod_self_right]
    · rw [wt_blocks p n]; exact wt_add_le q r

def res (f x m : ℕ) := (f%m+2*m-(x%m)-1)%m+1
lemma res_le (f x m : ℕ) (hm : 0 < m) : res f x m ≤ m := Nat.succ_le_of_lt (Nat.mod_lt _ hm)
lemma res_eq (z x f m : ℕ) (hm : 0 < m) (hz : 0 < z) (hz' : z ≤ m) (h : z+x ≡ f [MOD m]) : res f x m = z := by
  have hx := Nat.mod_lt x hm
  let v := f%m + 2*m - x%m - 1
  have hv : v + (x%m+1) = f%m+2*m := by dsimp [v]; omega
  have he : v ≡ z-1 [MOD m] := by
    apply Nat.ModEq.add_right_cancel (show x%m+1 ≡ x+1 [MOD m] from (Nat.mod_modEq x m).add_right 1)
    rw [hv, show z-1+(x+1) = z+x by omega]
    exact (show f%m+2*m ≡ f [MOD m] by simp [Nat.ModEq]).trans h.symm
  change v % m + 1 = z
  rw [show v%m = (z-1)%m from he, Nat.mod_eq_of_lt (by omega : z-1 < m)]; omega
lemma wt_hi (b f : ℕ) : wt (f - f%2^b) = wt (f/2^b) := by
  have he := Nat.mod_add_div f (2^b)
  have heq : f-f%2^b = 2^b*(f/2^b) := by omega
  rw [heq, wt_blocks b (2^b*(f/2^b))]; simp [wt]
lemma modularBound (b p f : ℕ) (hp : 1 < 2^p) (hf : 2^b ≤ f) : wt (f%2^b) + wt (res f (f%2^b) (Q p)) ≤ wt f := by
  let x := f%2^b
  have hx : x < f := lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) hf
  obtain ⟨z,hz,hz',hc,hw⟩ := rep p (f-x) hp (by omega)
  have he := res_eq z x f (Q p) (by dsimp [Q]; omega) hz (by dsimp [Q]; omega) (by have hh := hc.add_right x; rwa [Nat.sub_add_cancel hx.le] at hh)
  change wt x + wt (res f x _) ≤ wt f
  rw [he, wt_blocks b f, ← wt_hi]
  dsimp only [x] at hw ⊢
  omega

def sm (l : ℕ) (f : ℕ → ℕ) := ((List.range l).map f).sum
lemma sm_succ (l : ℕ) (f : ℕ → ℕ) : sm (l+1) f = sm l f + f l := by simp [sm, List.range_succ]
lemma bitsSum (l n : ℕ) : wt n = wt (n/2^l) + sm l (fun j => n/2^j%2) := by
  induction l with
  | zero => simp [sm]
  | succ l ih =>
    rw [sm_succ, pow_succ, ← Nat.div_div_eq_div_mul]
    have h := wt_step (n/2^l); omega
lemma byteSum (l z : ℕ) : z ≡ z/256^l + sm l (fun j => z/256^j%256) [MOD 255] := by
  induction l with
  | zero => simp [sm, Nat.ModEq]
  | succ l ih =>
    apply ih.trans
    rw [sm_succ, pow_succ, ← Nat.div_div_eq_div_mul]
    let q := z/256^l
    have he := Nat.mod_add_div q 256
    have hc : 256*(q/256) ≡ 1*(q/256) [MOD 255] := (show 256 ≡ 1 [MOD 255] by decide).mul_right _
    have hh := (hc.add_left (q%256)).add_right (sm l (fun j => z/256^j%256))
    simpa only [Nat.one_mul, he, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hh
abbrev C : ℕ := (2^888-1)/(2^111-1)
abbrev A : ℕ := (2^888-1)/255
def w (n : ℕ) := ((n*C) &&& A)%255
lemma copies (k : Fin 8) (n : ℕ) (hn : n < U) : n*C / 2^(111*k.val) % U = n := by
  let a := 2^(111*k.val)
  have ha : (U-1)*(C%a) < a ∧ (C/a)%U = 1 := by dsimp [a]; revert k; decide +kernel
  have hsmall : n*(C%a) < a := lt_of_le_of_lt (Nat.mul_le_mul_right _ (show n ≤ U-1 by omega)) ha.1
  have e : n*C = n*(C%a) + a*(n*(C/a)) := by
    calc
      _ = n*(C%a + a*(C/a)) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  change _ / a % U = _
  rw [e, Nat.add_mul_div_left _ _ (by positivity : 0 < 2^(111*k.val)), Nat.div_eq_of_lt hsmall, Nat.zero_add, Nat.mul_mod, ha.2, Nat.mod_eq_of_lt hn]
  simp [Nat.mod_eq_of_lt hn]
lemma byte (n : ℕ) (hn : n < U) (j : Fin 111) : ((n*C)&&&A)/256^j.val%256 = n/2^(8*j.val%111)%2 := by
  have hm : ∀ j : Fin 111, A/256^j.val%256 = 1 := by decide +kernel
  let k : Fin 8 := ⟨8*j.val/111, by have := j.isLt; omega⟩
  let e := 8*j.val%111
  have he : 8*j.val = 111*k.val+e := by dsimp [e,k]; omega
  have hpow : 2^(e+1) ∣ U := Nat.pow_dvd_pow 2 (by dsimp [e]; omega)
  have hmod (v : ℕ) : v%U/2^e%2 = v/2^e%2 := by
    have hd (t : ℕ) : t/2^e%2 = t%(2^e*2)/2^e := by rw [Nat.mod_mul, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity))]; simp
    rw [hd, hd v, ← pow_succ, Nat.mod_mod_of_dvd _ hpow]
  have hp : 256^j.val = 2^(8*j.val) := by rw [pow_mul]; rfl
  rw [hp, Nat.and_div_two_pow, show (256 : ℕ) = 2^8 by decide, Nat.and_mod_two_pow]
  rw [← hp, show A/256^j.val%2^8 = 1 from hm j, Nat.and_one_is_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^8), hp]
  change n*C/2^(8*j.val)%2 = n/2^e%2
  conv_lhs => rw [he, pow_add, ← Nat.div_div_eq_div_mul, ← hmod, copies k n hn]
set_option maxRecDepth 10000 in
lemma w_le (n : ℕ) (hn : n < U) : w n ≤ wt n := by
  let z := (n*C)&&&A
  have hz : z < 256^111 := lt_of_le_of_lt Nat.and_le_right (by decide +kernel : A < 256^111)
  have hh := byteSum 111 z
  rw [Nat.div_eq_of_lt hz, Nat.zero_add] at hh
  have hb := bitsSum 111 n
  rw [Nat.div_eq_of_lt hn, show wt 0 = 0 by decide, Nat.zero_add] at hb
  have perm : ((List.range 111).map (fun j => 8*j%111)).Perm (List.range 111) := by decide +kernel
  have hsum := (perm.map (fun i => n/2^i%2)).sum_eq
  have he : sm 111 (fun j => z/256^j%256) = sm 111 (fun j => n/2^j%2) := by
    unfold sm
    rw [← hsum, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    exact byte n hn ⟨j,List.mem_range.mp hj⟩
  rw [he, ← hb] at hh
  exact hh.trans_le (Nat.mod_le _ _)

def P : ℕ → ℕ × ℕ
 | 0 => (1,0)
 | n+1 => ((P n).2,(P n).1 + (P n).2)
lemma pFib (n : ℕ) : (P n).2 = Nat.fib n ∧ (P n).1+(P n).2 = Nat.fib (n+1) := by
  induction n with
  | zero => decide
  | succ n ih => simpa [P, Nat.fib_add_two, ih.1, ih.2] using ih.2

def comb (u v : ℕ × ℕ) : ℕ × ℕ := (u.1*v.1+u.2*v.2, u.1*v.2+u.2*v.1+u.2*v.2)
def red (m : ℕ) (u : ℕ × ℕ) := (u.1%m,u.2%m)
def plusF (m : ℕ) (u v : ℕ × ℕ) := red m (comb u v)
def pm (m i : ℕ) := red m (P i)
lemma combP (i j : ℕ) : comb (P i) (P j) = P (i+j) := by
  induction j with
  | zero => simp [P, comb]
  | succ j ih =>
    change comb (P i) ((P j).2, (P j).1+(P j).2) = ((P (i+j)).2,(P (i+j)).1+(P (i+j)).2)
    rw [← ih]
    apply Prod.ext <;> dsimp [comb] <;> ring
lemma plusPm (m i j : ℕ) : plusF m (pm m i) (pm m j) = pm m (i+j) := by
  unfold pm
  rw [← combP]
  apply Prod.ext <;> dsimp [plusF, comb, red]
  · apply Nat.ModEq.add <;> apply Nat.ModEq.mul <;> exact Nat.mod_modEq _ _
  · apply Nat.ModEq.add
    · apply Nat.ModEq.add <;> apply Nat.ModEq.mul <;> exact Nat.mod_modEq _ _
    · apply Nat.ModEq.mul <;> exact Nat.mod_modEq _ _

def fibF : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _ => (1,0)
  | t+1, i, m =>
    let u := fibF t (i/2) m
    let v := plusF m u u
    if i%2 = 0 then v else (v.2,(v.1+v.2)%m)
lemma fibF_ok (t i m : ℕ) (hm : 1 < m) (hi : i < 2^t) : fibF t i m = pm m i := by
  induction t generalizing i with
  | zero =>
    have : i = 0 := by simpa using hi
    simp [this, fibF, pm, P, red, Nat.mod_eq_of_lt hm]
  | succ t ih =>
    rw [pow_succ] at hi
    simp only [fibF, ih (i/2) (by omega), plusPm]
    split_ifs with h
    · congr 1; omega
    · have e : i = i/2 + i/2 + 1 := by omega
      conv_rhs => rw [e]
      simp [pm, P, red, Nat.add_mod]
lemma periodEq (t m : ℕ) (h : pm m t = pm m 0) (k : ℕ) : pm m k = pm m (k%t) := by
  by_cases ht : t = 0
  · simp [ht]
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < t
    · rw [Nat.mod_eq_of_lt hk]
    · have hs : k = t+(k-t) := by omega
      conv_lhs => rw [hs, ← plusPm, h, plusPm, Nat.zero_add]
      rw [ih (k-t) (by omega)]
      conv_rhs => rw [hs, Nat.add_mod_left]

abbrev s (b : ℕ) := T * 2^(b-5)
def ps (b : ℕ) : List ℕ := [60,14] ++ (if 21 ≤ b then [19] else []) ++ (if 33 ≤ b then [31] else []) ++ (if 109 ≤ b then [107] else [])
def feasible (f b : ℕ) : Bool :=
  let x := f%2^b
  let l := w x
  decide (l ≤ 13) && (ps b).all (fun p => l + w (res f x (Q p)) ≤ 13)
def cert (b m : ℕ) : Bool := decide (1 < m ∧ m ∣ B) && fibF (b+17) (s b) m == (1,0)
def periodData (b : ℕ) : Bool := decide (s b < 2^(b+17) ∧ 2^b < U) && cert b (2^b) && (ps b).all (fun p => decide (1 < 2^p ∧ 2^p ≤ U) && cert b (Q p))
lemma table : ∀ v : Fin 97, periodData (v.val+13) = true := by decide +kernel
lemma recover (k i b m : ℕ) (hk : k ≡ i [MOD s b]) (hs : s b < 2^(b+17)) (h : cert b m = true) : (pm B i).2 % m = Nat.fib k % m := by
  simp only [cert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hper : pm m (s b) = pm m 0 := by
    rw [← fibF_ok _ _ _ h.1.1 hs, h.2]; simp [pm, red, P, Nat.mod_eq_of_lt h.1.1]
  have eqp := (periodEq _ _ hper i).trans ((congrArg (pm m) hk.symm).trans (periodEq _ _ hper k).symm)
  change (P i).2%B%m = _
  rw [Nat.mod_mod_of_dvd _ h.1.2, ← (pFib k).1]
  exact congrArg Prod.snd eqp
lemma survive (k i b : ℕ) (hk : k ≡ i [MOD s b]) (hb : 13 ≤ b) (hb' : b ≤ 109) (hlarge : 2^109 ≤ Nat.fib k) (hw : wt (Nat.fib k) ≤ 13) : feasible (pm B i).2 b = true := by
  have hh := table ⟨b-13,by omega⟩
  change periodData (b-13+13) = true at hh
  rw [Nat.sub_add_cancel hb] at hh
  simp only [periodData, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hh
  have hx := recover k i b (2^b) hk hh.1.1.1 hh.1.2
  let f := Nat.fib k
  let x := f%2^b
  have hxl : w x ≤ wt x := w_le _ (lt_trans (Nat.mod_lt _ (by positivity)) hh.1.1.2)
  have hf : 2^b ≤ f := le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hb') hlarge
  have hwx := modularBound b 60 f (by decide) hf
  simp only [feasible, hx, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  change w x ≤ 13 ∧ ∀ p ∈ ps b, w x + w (res (pm B i).2 x (Q p)) ≤ 13
  change wt x + wt (res f x (Q 60)) ≤ wt f at hwx
  change wt f ≤ 13 at hw
  refine ⟨by omega, ?_⟩
  intro p hp
  obtain ⟨⟨hpp,hpU⟩,hcert⟩ := hh.2 p hp
  have hmod := recover k i b _ hk hh.1.1.1 hcert
  have eqres : res (pm B i).2 x (Q p) = res f x (Q p) := by simp only [res, hmod,f]
  rw [eqres]
  have hz : res f x (Q p) < U := lt_of_le_of_lt (res_le f x (Q p) (by unfold Q; omega)) (by unfold Q; omega)
  have hres := w_le _ hz
  have hbnd := modularBound b p f hpp hf
  change wt x + wt (res f x (Q p)) ≤ wt f at hbnd
  omega

def walk (u d : ℕ × ℕ) (b : ℕ) (fuel : ℕ) : Bool :=
  if !feasible u.2 b then true else
    match fuel with
    | 0 => false
    | t+1 =>
      let d' := plusF B d d
      walk u d' (b+1) t && walk (plusF B u d) d' (b+1) t
lemma walk_fail (k : ℕ) (h : ∀ i b, k ≡ i [MOD s b] → 13 ≤ b → b ≤ 109 → feasible (pm B i).2 b = true) (i b t q : ℕ) (hk : k = i+s b*q) (hb : 13 ≤ b) (ht : b+t ≤ 109) : walk (pm B i) (pm B (s b)) b t = false := by
  have hmod : k ≡ i [MOD s b] := by rw [hk, Nat.ModEq, Nat.add_mul_mod_self_left]
  induction t generalizing i b q with
  | zero => simp [walk, h _ _ hmod hb (by omega)]
  | succ t ih =>
    have hs : s (b+1) = s b + s b := by
      unfold s
      rw [show b+1-5 = (b-5)+1 by omega, pow_succ]; ring
    simp only [walk, h _ _ hmod hb (by omega), Bool.not_true, Bool.false_eq_true, if_false, plusPm, ← hs]
    have he := Nat.mod_add_div q 2
    by_cases hq : q%2=0
    · have hkk : k = i+s (b+1)*(q/2) := by
        conv_lhs => rw [hk, show q = 2*(q/2) by omega]
        rw [hs]; ring
      rw [ih i (b+1) (q/2) hkk (by omega) (by omega) (by rw [hkk, Nat.ModEq,Nat.add_mul_mod_self_left])]; rfl
    · have hkk : k = i+s b+s (b+1)*(q/2) := by
        conv_lhs => rw [hk, show q = 2*(q/2)+1 by omega]
        rw [hs]; ring
      rw [ih (i+s b) (b+1) (q/2) hkk (by omega) (by omega) (by rw [hkk, Nat.ModEq,Nat.add_mul_mod_self_left])]; simp

def roots : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,38,39,47,48,46208,46216,46224,46232,46248,92353,92361,92365,92367,92369,92371,92373,92375,92377,92379,92381,92383,92385,92387,92389,92391,92393,92395,92397,92399]
def incl (r : ℕ) := (List.range 65).any (fun i => roots.getD i 0 == r)
def scan (i : ℕ) (u : ℕ × ℕ) : ℕ → Bool
  | 0 => true
  | t+1 => (decide (13 < w (res u.2 0 M)) || incl i) && scan (i+1) (u.2,(u.1+u.2)%M) t
lemma scan_sound (r i t : ℕ) (hr : i ≤ r) (hr' : r < i+t) (hs : scan i (pm M i) t = true) (hw : w (res (pm M r).2 0 M) ≤ 13) : incl r = true := by
  induction t generalizing i with
  | zero => omega
  | succ t ih =>
    simp only [scan, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs
    by_cases h : r=i
    · subst i; exact hs.1.resolve_left (by omega)
    · apply ih (i+1) (by omega) (by omega)
      have e : pm M (i+1) = ((pm M i).2,((pm M i).1+(pm M i).2)%M) := by simp [pm, red, P, Nat.add_mod]
      rw [e]; exact hs.2
set_option maxHeartbeats 10000000 in
lemma scan_cert : ∀ q : Fin 231, scan (q.val*400) (fibF 17 (q.val*400) M) 400 = true := by
  intro q
  fin_cases q <;> as_aux_lemma => decide +kernel
lemma root_found (r : ℕ) (hr : r < T) (hw : w (res (pm M r).2 0 M) ≤ 13) : ∃ i : Fin 65, roots.getD i.val 0 = r := by
  have hs := scan_cert ⟨r/400,by change r < 92400 at hr; omega⟩
  change scan (r/400*400) (fibF 17 (r/400*400) M) 400 = true at hs
  change r < 92400 at hr
  rw [fibF_ok _ _ _ (by decide) (by norm_num; omega)] at hs
  have hh := scan_sound r _ _ (by omega) (by omega) hs hw
  simp only [incl, List.any_eq_true, List.mem_range, beq_iff_eq] at hh
  obtain ⟨i,hi,he⟩ := hh
  exact ⟨⟨i,hi⟩,he⟩

def slice (r j : ℕ) := walk (fibF 25 (r+T*j) B) (fibF 25 (T*256) B) 13 96
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
lemma allRoots : ∀ i : Fin 65, ∀ h j : Fin 16, slice (roots.getD i.val 0) (h.val*16+j.val) = true := by
  intro i
  fin_cases i <;> intro h <;> fin_cases h <;> as_aux_lemma => decide +kernel

lemma tail (k : ℕ) (hlarge : 2^109 ≤ Nat.fib k) : 13 < wt (Nat.fib k) := by
  by_contra! hw
  let r := k%T
  let j := (k/T)%256
  have hr : r < 92400 := Nat.mod_lt _ (by decide)
  have hj : j < 256 := Nat.mod_lt _ (by decide)
  have hmod : (pm M r).2 = Nat.fib k % M := by
    rw [← (pFib k).1]
    exact congrArg Prod.snd (periodEq T M (by rw [← fibF_ok 17 T M (by decide) (by decide)]; decide +kernel) k).symm
  have hbnd := modularBound 0 60 (Nat.fib k) (by decide) (by norm_num; omega)
  simp only [pow_zero,Nat.mod_one,show wt 0 = 0 by decide,zero_add] at hbnd
  have hw' : w (res (pm M r).2 0 M) ≤ 13 := by
    rw [hmod, show res (Nat.fib k % M) 0 M = res (Nat.fib k) 0 M by simp [res]]
    exact (w_le _ (lt_of_le_of_lt (res_le _ _ M (by decide)) (by decide : M < U))).trans (hbnd.trans hw)
  obtain ⟨i,hi⟩ := root_found r hr hw'
  have he : k = r+T*j+s 13*(k/T/256) := by change k = k%92400+92400*(k/92400%256)+23654400*(k/92400/256); omega
  have bad := walk_fail k (fun a b h h' h'' => survive k a b h h' h'' hlarge hw) _ _ 96 _ he (by decide) (by decide)
  have good := allRoots i ⟨j/16,by omega⟩ ⟨j%16,by omega⟩
  change slice (roots.getD i.val 0) (j/16*16+j%16) = true at good
  rw [hi, show j/16*16+j%16 = j by omega] at good
  unfold slice at good
  rw [fibF_ok _ _ _ (by decide) (by change r+92400*j < 33554432; omega),fibF_ok _ _ _ (by decide) (by decide)] at good
  change walk (pm B (r+T*j)) (pm B (s 13)) 13 96 = true at good
  simp [bad] at good

def rows (w f : ℕ) : Prop :=
  (w = 3 ↔ f ∈ [13, 21]) ∧ (w = 4 ↔ f ∈ [89, 610, 2584]) ∧
  (w = 5 ↔ f ∈ [55, 233, 4181]) ∧ (w = 6 ↔ f ∈ [377, 10946, 46368, 75025]) ∧
  (w = 7 ↔ f ∈ [1597]) ∧ (w = 8 ↔ f ∈ [987, 6765, 17711, 832040]) ∧
  (w = 9 ↔ f ∈ [121393, 2178309]) ∧ (w = 10 ↔ f ∈ [39088169]) ∧
  (w = 11 ↔ f ∈ [28657, 196418, 317811, 1346269, 9227465]) ∧
  (w = 12 ↔ f ∈ [514229, 5702887, 14930352, 63245986, 4807526976]) ∧ (w = 13 ↔ f ∈ [3524578, 2971215073])
instance (w f : ℕ) : Decidable (rows w f) := by unfold rows; infer_instance

def cnt : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, n => cnt t (n/2) + n%2
lemma cnt_ok (t n : ℕ) (h : n < 2^t) : wt n = cnt t n := by
  induction t generalizing n with
  | zero => have he : n = 0 := by simpa using h
            simp [he, wt, cnt]
  | succ t ih => rw [wt_step, cnt, ih]; rw [pow_succ] at h; omega
set_option maxHeartbeats 1000000 in
lemma initial : ∀ k : Fin 164, rows (cnt 120 (Nat.fib k.val)) (Nat.fib k.val) := by decide +kernel

lemma classify (k : ℕ) : rows (wt (Nat.fib k)) (Nat.fib k) := by
  by_cases hk : k < 164
  · have hf := Nat.fib_mono (show k ≤ 163 by omega)
    norm_num at hf
    rw [cnt_ok 120 _ (by norm_num; omega)]
    exact initial ⟨k,hk⟩
  · have hf := Nat.fib_mono (show 164 ≤ k by omega)
    norm_num at hf
    have hw := tail k (by norm_num; omega)
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false]
    omega

lemma wt_sum (n : ℕ) : (Nat.digits 2 n).sum = wt n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, wt]
    · rw [wt_step, Nat.digits_eq_cons_digits_div (by decide) hn, List.sum_cons, ih (n/2) (by omega), Nat.add_comm]

lemma row_eq (n : ℕ) (S : Set ℕ)
    (h : ∀ k, wt (Nat.fib k) = n ↔ Nat.fib k ∈ S)
    (hs : ∀ m ∈ S, ∃ k, Nat.fib k = m) : OMA.S_oeis_a222296.row n = S := by
  ext m
  change ((∃ k, Nat.fib k = m) ∧ (Nat.digits 2 m).sum = n) ↔ m ∈ S
  rw [wt_sum]
  constructor
  · rintro ⟨⟨k,rfl⟩,hw⟩
    exact (h k).mp hw
  · intro hm
    obtain ⟨k,rfl⟩ := hs m hm
    exact ⟨⟨k,rfl⟩, (h k).mpr hm⟩

lemma occurs (m : ℕ) (h : m ∈ (List.range 49).map Nat.fib) : ∃ k, Nat.fib k = m := by
  obtain ⟨k, _, hk⟩ := List.mem_map.mp h
  exact ⟨k,hk⟩
end FastTree

open FastTree

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a222296.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply row_eq
  all_goals first
    | intro k
      have h := classify k
      simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases h with ⟨h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩
      assumption
    | intro m hm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      repeat' (first | subst m | rcases hm with hm | hm)
      all_goals (apply occurs; decide +kernel)
