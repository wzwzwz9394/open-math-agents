import OMAReductions.R_mo_319036_R1

/-!
# Odd prime powers via nilpotent roots and nonsingular congruence classes

Exponent supplied as part of the input, as in @UlteriorAI's #112032 for
Dominic van der Zypen's question https://mathoverflow.net/questions/319036.

We extend the scaled Fitting construction in #377530 (square case, @kumagi).
On the nilpotent side only exponents up to n need bounds. On the other
side we remove the support constraint entirely. Write E + F = dI for the
scaled projections. For a root X supported on F, pad it as W = 2d X + E.
The padded target is nonsingular. Every Z with Z^p = W^p commutes with E:
commute Z with arbitrarily high powers W^(pk), cancel d^(pk-1), and the
commutator with E is divisible by arbitrarily high powers of 2. This does
not need an eigenvalue bound. A prescribed congruence modulo 2d³ allows
compression and gluing over the integers, even on a nonsplit lattice.

H1 and H2 are still open here. All searches and the implication from
these two bounds are formalized, including the variable exponent.

The arithmetic and box-search lemmas through powerSearch are reused from
@marksbuild's mo-319036.R1.H1.R1, primeTest from mo-319036.R1.H2.R1 and
computable_height from the parent, Apache-2.0.
-/
-- Credit: @kumagi (generalized Fitting reduction, padding, compression and gluing)
-- Credit: @marksbuild
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/112032 (UlteriorAI, parent reduction, via LTS Wiki)

namespace OMA.R_mo_319036_R1_H2_R2

section
open Matrix Encodable

variable {α β : Type} [Primcodable α] [Primcodable β] {n : ℕ}

theorem separateSigns {f : α → ℤ} :
    Primrec f ↔ ∃ u v : α → ℕ, Primrec u ∧ Primrec v ∧ ∀ x, f x = (u x : ℤ) - v x := by
  constructor
  · intro hf
    let a (x : α) := encode (f x)
    have ha : Primrec a := Primrec.encode.comp hf
    have hc := Primrec.eq.comp (Primrec.nat_mod.comp ha (.const 2)) (.const 0)
    have hh := Primrec.nat_div.comp ha (.const 2)
    refine ⟨_,_, Primrec.ite hc hh (.const 0),
      Primrec.ite hc (.const 0) (Primrec.nat_add.comp hh (.const 1)), ?_⟩
    intro x
    have aux (z : ℤ) :
        z = ↑(if encode z % 2 = 0 then encode z / 2 else 0 : ℕ) -
          ↑(if encode z % 2 = 0 then 0 else encode z / 2 + 1 : ℕ) := by
      cases z with
      | ofNat m =>
        change (m : ℤ) = ↑(if 2*m%2=0 then 2*m/2 else 0 : ℕ) -
          ↑(if 2*m%2=0 then 0 else 2*m/2+1 : ℕ)
        split_ifs <;> omega
      | negSucc m =>
        change Int.negSucc m = ↑(if (2*m+1)%2=0 then (2*m+1)/2 else 0 : ℕ) -
          ↑(if (2*m+1)%2=0 then 0 else (2*m+1)/2+1 : ℕ)
        split_ifs <;> omega
    exact aux (f x)
  · rintro ⟨u,v,hu,hv,he⟩
    apply Primrec.encode_iff.mp
    apply (Primrec.ite (Primrec.nat_le.comp hv hu)
      (Primrec.nat_mul.comp (.const 2) (Primrec.nat_sub.comp hu hv))
      (Primrec.nat_sub.comp (Primrec.nat_mul.comp (.const 2) (Primrec.nat_sub.comp hv hu))
        (.const 1))).of_eq
    intro x
    have h := he x
    cases hf : f x with
    | ofNat m =>
      rw [hf] at h
      change (m : ℤ) = (u x : ℤ) - v x at h
      change _ = 2*m
      split <;> omega
    | negSucc m =>
      change _ = 2*m+1
      split <;> omega

theorem signedAdd {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x + g x) := by
  obtain ⟨a,b,ha,hb,h⟩ := separateSigns.mp hf
  obtain ⟨c,d,hc,hd,k⟩ := separateSigns.mp hg
  refine separateSigns.mpr ⟨_,_,Primrec.nat_add.comp ha hc,Primrec.nat_add.comp hb hd,?_⟩
  intro x
  rw [h, k]
  push_cast
  ring

theorem signedMul {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x * g x) := by
  obtain ⟨a,b,ha,hb,h⟩ := separateSigns.mp hf
  obtain ⟨c,d,hc,hd,k⟩ := separateSigns.mp hg
  refine separateSigns.mpr ⟨_,_,
    Primrec.nat_add.comp (Primrec.nat_mul.comp ha hc) (Primrec.nat_mul.comp hb hd),
    Primrec.nat_add.comp (Primrec.nat_mul.comp ha hd) (Primrec.nat_mul.comp hb hc),?_⟩
  intro x
  rw [h, k]
  push_cast
  ring

theorem coordinatewise {f : α → Fin n → β} (h : ∀ i, Primrec (fun x => f x i)) : Primrec f :=
  Primrec.fin_curry.mpr (Primrec₂.swap (Primrec.fin_curry₁.mpr h))

theorem evalTwo {f : α → Fin n → Fin n → β} (h : Primrec f) (i j : Fin n) :
    Primrec (fun x => f x i j) :=
  Primrec.fin_app.comp (Primrec.fin_app.comp h (.const i)) (.const j)

theorem primMatrixMul {f g : α → Fin n → Fin n → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x i j => (Matrix.of (f x) * Matrix.of (g x)) i j) := by
  apply coordinatewise
  intro i
  apply coordinatewise
  intro j
  simp only [Matrix.mul_apply, Matrix.of_apply]
  have hs (s : Finset (Fin n)) : Primrec (fun x => ∑ k ∈ s, f x i k * g x k j) := by
    induction s using Finset.induction_on with
    | empty => simpa using Primrec.const (α := α) (0 : ℤ)
    | insert k s hk ih =>
      simpa only [Finset.sum_insert hk] using
        signedAdd (signedMul (evalTwo hf i k) (evalTwo hg k j)) ih
  exact hs Finset.univ

theorem primMatrixPow {f : α → Fin n → Fin n → ℤ} {k : α → ℕ}
    (hf : Primrec f) (hk : Primrec k) :
    Primrec (fun x i j => (Matrix.of (f x) ^ k x) i j) := by
  let step (x : α) (a : Fin n → Fin n → ℤ) (i j : Fin n) :=
    (Matrix.of a * Matrix.of (f x)) i j
  have hc : Primrec₂ step := (primMatrixMul Primrec.snd (hf.comp Primrec.fst)).to₂
  let u := fun (i j : Fin n) => (1 : Matrix (Fin n) (Fin n) ℤ) i j
  apply (Primrec.nat_iterate hk (.const u) hc).of_eq
  intro x
  generalize k x = m
  induction m with
  | zero => simp [u]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    rfl

end

section
open Matrix
variable {α : Type} [Primcodable α] {n : ℕ}

theorem finiteInterval {Q : ℤ → α → Prop} (hq : PrimrecRel Q)
    {b : α → ℕ} (hb : Primrec b) :
    PrimrecPred (fun x => ∃ z : ℤ, z.natAbs ≤ b x ∧ Q z x) := by
  let R (u : ℕ) (x : α) := Q (↑u - (b x : ℤ)) x
  have hr : PrimrecRel R := hq.comp
    (separateSigns.mpr ⟨_,_, Primrec.fst, hb.comp Primrec.snd, fun _ => rfl⟩) Primrec.snd
  have hl := hr.exists_mem_list.comp
    (Primrec.list_range.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) hb)
      (.const 1))) Primrec.id
  apply hl.of_eq
  intro x
  simp only [R,List.mem_range,id_eq]
  constructor
  · rintro ⟨u,hu,h⟩
    exact ⟨_,by omega,h⟩
  · rintro ⟨z,hz,h⟩
    refine ⟨(z + (b x : ℤ)).toNat,by omega,?_⟩
    rwa [show (((z + (b x : ℤ)).toNat : ℤ) - b x) = z by omega]

/-- Search one new entry at a time, keeping unused positions zero. -/
theorem finiteBox (s : Finset (Fin n × Fin n)) {b : α → ℕ} (hb : Primrec b)
    {P : (Fin n → Fin n → ℤ) → α → Prop} (hp : PrimrecRel P) :
    PrimrecPred (fun x => ∃ f : Fin n → Fin n → ℤ,
      (∀ i j, (f i j).natAbs ≤ b x ∧ ((i,j) ∉ s → f i j = 0)) ∧ P f x) := by
  induction s using Finset.induction_on generalizing α with
  | empty =>
    apply (hp.comp (.const 0) Primrec.id).of_eq
    intro x
    constructor
    · exact fun h => ⟨0, by simp,h⟩
    · rintro ⟨f,hf,h⟩
      have hz : f = 0 := funext fun i => funext fun j => (hf i j).2 (by simp)
      rwa [hz] at h
  | @insert p s _ ih =>
    let changeAt (z : ℤ) (f : Fin n → Fin n → ℤ) (i j : Fin n) :=
      if (i,j) = p then z else f i j
    let Q (f : Fin n → Fin n → ℤ) (t : ℤ × α) := P (changeAt t.1 f) t.2
    have hc : Primrec (fun w : (Fin n → Fin n → ℤ) × (ℤ × α) => changeAt w.2.1 w.1) := by
      apply coordinatewise
      intro i
      apply coordinatewise
      intro j
      by_cases h : (i,j) = p
      · simpa only [changeAt,if_pos h] using
          (show Primrec (fun w : (Fin n → Fin n → ℤ) × (ℤ × α) => w.2.1) from
            Primrec.fst.comp Primrec.snd)
      · simpa only [changeAt,if_neg h] using
          (evalTwo (Primrec.fst (β := ℤ × α)) i j)
    have hq : PrimrecRel Q := hp.comp hc (Primrec.snd.comp Primrec.snd)
    have hs := ih (hb.comp (Primrec.snd (α := ℤ))) hq
    have hsr : PrimrecRel (fun z x => ∃ f : Fin n → Fin n → ℤ,
        (∀ i j, (f i j).natAbs ≤ b x ∧ ((i,j) ∉ s → f i j = 0)) ∧ Q f (z,x)) := hs
    apply (finiteInterval hsr hb).of_eq
    intro x
    constructor
    · rintro ⟨z,hz,f,hf,h⟩
      refine ⟨changeAt z f,?_,h⟩
      intro i j
      by_cases e : (i,j) = p
      · simp [changeAt,e,hz]
      · simp only [changeAt,if_neg e]
        exact ⟨(hf i j).1,fun h => (hf i j).2 (fun h' => h (Finset.mem_insert_of_mem h'))⟩
    · rintro ⟨f,hf,h⟩
      refine ⟨f p.1 p.2,(hf _ _).1,changeAt 0 f,?_,?_⟩
      · intro i j
        by_cases e : (i,j) = p
        · simp [changeAt,e]
        · simp only [changeAt,if_neg e]
          exact ⟨(hf i j).1, fun h => (hf i j).2 (by simp [e,h])⟩
      · have he : changeAt (f p.1 p.2) (changeAt 0 f) = f := by
          funext i j
          by_cases e : (i,j) = p
          · subst p
            simp [changeAt]
          · simp [changeAt,e]
        dsimp only [Q]
        rwa [he]

/-- Exponent and search radius both part of the input. -/
theorem powerSearch {M : α → Fin n → Fin n → ℤ} {b k : α → ℕ}
    (hm : Primrec M) (hb : Primrec b) (hk : Primrec k) :
    PrimrecPred (fun x => ∃ A : Matrix (Fin n) (Fin n) ℤ,
        A ^ k x = Matrix.of (M x) ∧ ∀ i j, (A i j).natAbs ≤ b x) := by
  let P (f : Fin n → Fin n → ℤ) (x : α) := Matrix.of f ^ k x = Matrix.of (M x)
  have hp : PrimrecRel P := by
    exact (Primrec.eq (α := Fin n → Fin n → ℤ)).comp (primMatrixPow (Primrec.fst (α := Fin n → Fin n → ℤ)) (hk.comp Primrec.snd)) (hm.comp Primrec.snd)
  apply (finiteBox Finset.univ hb hp).of_eq
  intro x
  simp only [Finset.mem_univ, not_true_eq_false, false_implies, and_true, P]
  constructor
  · rintro ⟨f,hf,h⟩
    exact ⟨Matrix.of f,h,hf⟩
  · rintro ⟨A,h,hA⟩
    exact ⟨fun i j => A i j,hA,h⟩

end

theorem primeTest : PrimrecPred Nat.Prime := by
  let R (d m : ℕ) := m % d = 0 → d = 1
  have hr : PrimrecRel R := by
    apply PrimrecRel.of_eq (r:=fun d m : ℕ => ¬m%d = 0 ∨ d = 1) (((Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd Primrec.fst)
      (.const 0)).not).or (Primrec.eq.comp Primrec.fst (.const 1)))
    intro d m
    simp only [R]; tauto
  refine ((Primrec.nat_le.comp (.const 2) Primrec.id).and
    (hr.forall_mem_list.comp Primrec.list_range Primrec.id)).of_eq ?_
  intro m
  simp only [Nat.prime_def_lt,List.mem_range,R,id_eq,Nat.dvd_iff_mod_eq_zero]

theorem computable_height (n : ℕ) :
    ∃ H : (Fin n → Fin n → ℤ) → ℕ, Computable H ∧ ∀ M i j, (M i j).natAbs ≤ H M := by
  let a (i j : Fin n) (M : Fin n → Fin n → ℤ) := Encodable.encode (M i j)
  have ha (i j : Fin n) : Computable (a i j) := Computable.encode.comp
    (Computable.fin_app.comp (Computable.fin_app.comp Computable.id (Computable.const i))
      (Computable.const j))
  have hsum {ι : Type} (s : Finset ι) (f : ι → (Fin n → Fin n → ℤ) → ℕ)
      (hf : ∀ i, Computable (f i)) : Computable (fun M => ∑ i ∈ s, f i M) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (Computable.const (α := Fin n → Fin n → ℤ) 0)
    | insert i s hi ih => simpa [hi] using Primrec.nat_add.to_comp.comp (hf i) ih
  refine ⟨fun M => ∑ i, ∑ j, a i j M, hsum _ _ (fun i => hsum _ _ (ha i)), ?_⟩
  intro M i j
  have habs (x : ℤ) : x.natAbs ≤ Encodable.encode x := by
    cases x with
    | ofNat m => change m ≤ 2 * m; omega
    | negSucc m => change m + 1 ≤ 2 * m + 1; omega
  exact (habs (M i j)).trans <| (Finset.single_le_sum (f := fun u => a i u M)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans <| Finset.single_le_sum
    (f := fun v => ∑ u, a v u M) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)



def H1 : Prop := ∀ n : ℕ, 0 < n →
  ∃ b : ℕ × ℤ × (Fin n → Fin n → ℤ) × (Fin n → Fin n → ℤ) → ℕ, Computable b ∧
  ∀ (q : ℕ) (d : ℤ) (P T : Matrix (Fin n) (Fin n) ℤ), 0 < q → q ≤ n → (q = n ∨ 2 < q ∧ q.Prime) → d ≠ 0 → P * P = d • P →
    IsNilpotent T →
    ∀ X : Matrix (Fin n) (Fin n) ℤ, X ^ q = T → P * X = d • X → X * P = d • X →
    ∃ Y : Matrix (Fin n) (Fin n) ℤ, Y ^ q = T ∧ P * Y = d • Y ∧ Y * P = d • Y ∧
      (∃ Z : Matrix (Fin n) (Fin n) ℤ, Y = X + d • Z) ∧
      ∀ i j, (Y i j).natAbs ≤ b (q,d,fun i j => P i j,fun i j => T i j)

def H2 : Prop := ∀ n : ℕ, 0 < n →
  ∃ b : ℕ × ℤ × (Fin n → Fin n → ℤ) → ℕ, Computable b ∧
  ∀ (p : ℕ) (r : ℤ) (C : Matrix (Fin n) (Fin n) ℤ), 2 < p → p.Prime → r ≠ 0 → C.det ≠ 0 →
    ∀ W : Matrix (Fin n) (Fin n) ℤ, W ^ p = C →
    ∃ Z : Matrix (Fin n) (Fin n) ℤ, Z ^ p = C ∧
      (∃ U : Matrix (Fin n) (Fin n) ℤ, Z = W + r • U) ∧
      ∀ i j, (Z i j).natAbs ≤ b (p,r,fun i j => C i j)

variable {n : ℕ}
open Polynomial


theorem fitting_cert (M : Matrix (Fin n) (Fin n) ℤ) :
    ∃ (k : ℕ) (d : ℤ) (G : Matrix (Fin n) (Fin n) ℤ), d ≠ 0 ∧ M * G = G * M ∧
      M ^ (k+1) * (d • 1 - M ^ (k+1) * G) = 0 := by
  obtain ⟨p,hp,hn⟩ := M.charpoly.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    M.charpoly_monic.ne_zero 0
  simp only [map_zero,sub_zero] at hp hn
  let k := M.charpoly.rootMultiplicity 0
  let a := p.coeff 0
  have ha : a ≠ 0 := fun h => hn (X_dvd_iff.mpr h)
  let V := aeval M (-p.divX)
  have cm : Commute M V := by
    simpa only [aeval_X] using (Commute.all X (-p.divX)).map (aeval M)
  have hp0 := M.aeval_self_charpoly
  rw [hp,map_mul,map_pow,aeval_X] at hp0
  have pe : aeval M p = a • 1 - M * V := by
    have h := congrArg (aeval M) p.X_mul_divX_add
    rw [map_add,map_mul,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one] at h
    simp only [V,map_neg,mul_neg,sub_neg_eq_add,a]
    rw [add_comm]
    exact h.symm
  rw [pe,mul_sub,mul_smul_comm,mul_one,sub_eq_zero] at hp0
  change a • M ^ k = M ^ k * (M * V) at hp0
  have recu (r : ℕ) : M ^ k * (M * V) ^ r = a ^ r • M ^ k := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ,← mul_assoc,ih,smul_mul_assoc,← hp0,smul_smul,pow_succ]
  refine ⟨k,a^(k+1),V^(k+1),pow_ne_zero _ ha,(cm.pow_right _).eq,?_⟩
  rw [mul_sub,mul_smul_comm,mul_one,← cm.mul_pow,pow_succ' M k,mul_assoc,recu,mul_smul_comm,sub_self]

theorem scaled_pow (E : Matrix (Fin n) (Fin n) ℤ) {d : ℤ}
    (ee : E * E = d • E) (p : ℕ) : E ^ (p+1) = d ^ p • E := by
  induction p with
  | zero => simp
  | succ p ih => rw [pow_succ E,ih,smul_mul_assoc,ee,smul_smul,pow_succ]

theorem orth_pow (X Y : Matrix (Fin n) (Fin n) ℤ) (xy : X * Y = 0) (yx : Y * X = 0)
    (p : ℕ) (hp : 0 < p) : (X+Y)^p = X^p + Y^p := by
  induction p with
  | zero => omega
  | succ p ih =>
    cases p with
    | zero => simp
    | succ p =>
      have h := ih (Nat.succ_pos _)
      rw [pow_succ,h,add_mul,mul_add,mul_add,pow_succ X p,pow_succ Y p,
        mul_assoc (X^p) X Y,mul_assoc (Y^p) Y X,xy,yx,mul_zero,mul_zero,add_zero,zero_add]
      simp only [pow_succ]


set_option maxHeartbeats 700000 in
theorem corner_data (M : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) (d : ℤ)
    (G : Matrix (Fin n) (Fin n) ℤ) (p : ℕ) (hp : 0 < p) (hd : d ≠ 0) (hg : M * G = G * M)
    (hc : M ^ (k+1) * (d • 1 - M ^ (k+1) * G) = 0) :
    let F := M ^ (k+1) * G
    let E := d • 1 - F
    E * E = d • E ∧ F * F = d • F ∧ E * F = 0 ∧ F * E = 0 ∧
    IsNilpotent (M * E ^ p) ∧ (∃ B : Matrix (Fin n) (Fin n) ℤ, ∃ c : ℤ,
      c ≠ 0 ∧ M * F ^ p * B = c • F) ∧
    ∀ A : Matrix (Fin n) (Fin n) ℤ, Commute M A → Commute A E ∧ Commute A F := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  let N := M ^ (k+1)
  let F := N * G
  let E := d • (1 : Matrix (Fin n) (Fin n) ℤ) - F
  change N * E = 0 at hc
  have cg : Commute M G := hg
  have cf : Commute M F := ((Commute.refl M).pow_right _).mul_right cg
  have ce : Commute M E := ((Commute.one_right M).smul_right d).sub_right cf
  have en : E * N = 0 := (ce.symm.pow_right _).eq.trans hc
  have ef : E * F = 0 := by rw [show F = N * G from rfl,← mul_assoc,en,zero_mul]
  have fe : F * E = 0 := by
    rw [show F = G * N from (cg.pow_left _).eq,mul_assoc,hc,mul_zero]
  have ff : F * F = d • F := by
    have h := ef
    unfold E at h
    rw [sub_mul,smul_mul_assoc,one_mul,sub_eq_zero] at h
    exact h.symm
  have ee : E * E = d • E := by
    calc
      E * E = (d • (1 : Matrix (Fin n) (Fin n) ℤ) - F) * E := rfl
      _ = _ := by rw [sub_mul,smul_mul_assoc,one_mul,fe,sub_zero]
  refine ⟨ee,ff,ef,fe,⟨k+1,?_⟩,⟨M ^ k * G,d^(p+1),pow_ne_zero _ hd,?_⟩,?_⟩
  · change (M * E ^ (p+1)) ^ (k+1) = 0
    rw [(ce.pow_right _).mul_pow,pow_right_comm,scaled_pow E ee k,
      _root_.smul_pow,mul_smul_comm,pow_succ' E,← mul_assoc,hc,zero_mul,smul_zero]
  · change M * F ^ (p+1) * (M ^ k * G) = d ^ (p+1) • F
    rw [scaled_pow F ff,mul_smul_comm,cf.eq,smul_mul_assoc,mul_assoc,← mul_assoc M,
      ← pow_succ',show M ^ (k+1) * G = F from rfl,ff,smul_smul,pow_succ]
  · intro A ca
    have l : E * A * F = 0 := by
      rw [show F = N * G from rfl,← mul_assoc, mul_assoc E A N,
        (ca.symm.pow_right (k+1)).eq,← mul_assoc,en,zero_mul,zero_mul]
    have r : F * A * E = 0 := by
      rw [show F = G * N from (cg.pow_left _).eq,mul_assoc G,
        (ca.pow_left (k+1)).eq,mul_assoc,mul_assoc,hc,mul_zero,mul_zero]
    have af : Commute A F := by
      change A * F = F * A
      apply (smul_right_inj hd).mp
      unfold E at l r
      rw [sub_mul,smul_mul_assoc,one_mul,sub_mul,smul_mul_assoc,sub_eq_zero] at l
      rw [mul_sub,mul_smul_comm,mul_one,sub_eq_zero] at r
      exact l.trans r.symm
    exact ⟨((Commute.one_right A).smul_right d).sub_right af,af⟩


theorem mixed_zero (d : ℤ) (hd : d ≠ 0) {E F X Y : Matrix (Fin n) (Fin n) ℤ}
    (h : E * F = 0) (hx : X * E = d • X) (hy : F * Y = d • Y) : X * Y = 0 := by
  have e : (d * d) • (X * Y) = 0 := by
    rw [← smul_smul,← smul_mul_assoc,← hx,← mul_smul_comm,← hy,← mul_assoc,
      mul_assoc X E F,h,mul_zero,zero_mul]
  exact (smul_right_inj (mul_ne_zero hd hd)).mp (e.trans (smul_zero _).symm)

theorem divided_bound (d : ℤ) (hd : d ≠ 0) (x y z : ℤ) (h : d*z = x+y) :
    z.natAbs ≤ x.natAbs + y.natAbs := by
  apply le_trans _ (Int.natAbs_add_le x y)
  rw [← h,Int.natAbs_mul]
  exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hd)

theorem glue (p : ℕ) (hp : 0 < p) (d : ℤ) (hd : d ≠ 0) (A E F X Y : Matrix (Fin n) (Fin n) ℤ)
    (sum : E + F = d • 1) (ef : E * F = 0) (fe : F * E = 0)
    (xx : X ^ p = A ^ p * E ^ p) (yy : Y ^ p = A ^ p * F ^ p)
    (ex : E * X = d • X) (xe : X * E = d • X)
    (fy : F * Y = d • Y) (yf : Y * F = d • Y)
    (u : ∃ U, X = A * E + d • U) (v : ∃ V, Y = A * F + d • V) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ, B ^ p = A ^ p ∧
      ∀ i j, (B i j).natAbs ≤ (X i j).natAbs + (Y i j).natAbs := by
  obtain ⟨U,hu⟩ := u
  obtain ⟨V,hv⟩ := v
  let B := A + (U + V)
  have h : d • B = X + Y := by
    rw [hu,hv,add_add_add_comm,← mul_add,sum,mul_smul_comm,mul_one,← smul_add,← smul_add]
  refine ⟨B,?_,fun i j => divided_bound d hd _ _ _ (congrArg (fun Z => Z i j) h)⟩
  have zeroXY := mixed_zero d hd ef xe fy
  have zeroYX := mixed_zero d hd fe yf ex
  apply (smul_right_inj (pow_ne_zero p hd)).mp
  rw [← _root_.smul_pow,h,orth_pow X Y zeroXY zeroYX p hp,xx,yy,
    ← mul_add,← orth_pow E F ef fe p hp,sum,_root_.smul_pow,one_pow,mul_smul_comm,mul_one]


theorem nil_bound {X : Matrix (Fin n) (Fin n) ℤ} (h : IsNilpotent X) : X ^ n = 0 := by
  have hc := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero
  have ht := X.aeval_self_charpoly
  rw [sub_eq_zero.mp hc,map_pow,aeval_X,Fintype.card_fin] at ht
  exact ht

theorem two_descent (z : ℤ) (h : ∀ k : ℕ, (2:ℤ)^k ∣ z) : z = 0 := by
  by_contra ne
  have he := Int.natAbs_le_of_dvd_ne_zero (h z.natAbs) ne
  rw [Int.natAbs_pow] at he
  exact (Nat.not_le_of_lt Nat.lt_two_pow_self) he

/-- The padding projection is an integral limit of scaled high powers. -/
theorem pad_comm {d : ℤ} {p : ℕ} (hd : d ≠ 0) (hp : 0 < p)
    {E X Z : Matrix (Fin n) (Fin n) ℤ} (ee : E * E = d • E)
    (ex : E * X = 0) (xe : X * E = 0)
    (hz : Z ^ p = ((2*d) • X + E) ^ p) : Commute Z E := by
  have ze (k : ℕ) : ∃ V : Matrix (Fin n) (Fin n) ℤ,
      Z * E - E * Z = (2:ℤ)^k • V := by
    let W := (2*d) • X + E
    have zw : Commute Z (W ^ p) := by
      change Commute Z (((2*d) • X + E) ^ p)
      rw [← hz]
      exact (Commute.refl Z).pow_right p
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hp (Nat.succ_pos k)).ne'
    have le : k ≤ r+1 := by
      change k ≤ Nat.succ r
      rw [← hr]
      exact (Nat.le_succ k).trans (Nat.le_mul_of_pos_left _ hp)
    have H := (zw.pow_right (k+1)).eq
    rw [← pow_mul,hr] at H
    unfold W at H
    rw [orth_pow _ _ (by rw [smul_mul_assoc,xe,smul_zero])
      (by rw [mul_smul_comm,ex,smul_zero]) _ (Nat.succ_pos _),scaled_pow E ee,
      _root_.smul_pow,mul_pow,pow_succ d, mul_add,add_mul,mul_smul_comm,
      mul_smul_comm,smul_mul_assoc,smul_mul_assoc] at H
    refine ⟨((2:ℤ)^(r+1-k)*d) • (X^(r+1) * Z - Z * X^(r+1)),?_⟩
    apply (smul_right_inj (pow_ne_zero r hd)).mp
    rw [smul_smul,smul_smul,mul_assoc (d^r),← mul_assoc ((2:ℤ)^k),← pow_add,Nat.add_sub_of_le le,
      show d^r * (2^(r+1)*d) = 2^(r+1)*(d^r*d) by ring,smul_sub,smul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm, H, add_comm])
  change Z * E = E * Z
  apply sub_eq_zero.mp
  ext i j
  apply two_descent
  intro k
  obtain ⟨V,hV⟩ := ze k
  exact ⟨V i j,by rw [hV];rfl⟩

theorem pad_det {d a c : ℤ} (hd : d ≠ 0) (ha : a ≠ 0) (hc : c ≠ 0)
    {E F X B : Matrix (Fin n) (Fin n) ℤ} (sum : E + F = d • 1) (ee : E * E = d • E)
    (ef : E * F = 0) (xe : X * E = 0) (xf : X * F = d • X) (xb : X * B = c • F) :
    (a • X + E).det ≠ 0 := by
  have h : (a • X + E) * (F * B + (a*c) • E) = (a*c*d*d) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    rw [add_mul,mul_add,mul_add,smul_mul_assoc,← mul_assoc X,xf,smul_mul_assoc,xb,
      mul_smul_comm,smul_mul_assoc,xe,smul_zero,smul_zero,← mul_assoc E,ef,zero_mul,
      mul_smul_comm,ee,zero_add,add_zero,smul_smul,smul_smul,smul_smul,
      show a * d * c = a*c*d by ring,← smul_add,add_comm F,sum,smul_smul]
  have e := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_smul,Matrix.det_one,mul_one] at e
  intro hz
  rw [hz,zero_mul] at e
  exact (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hc) hd) hd)) e.symm


theorem product_height {Z F : Matrix (Fin n) (Fin n) ℤ} {b h : ℕ}
    (bz : ∀ i j, (Z i j).natAbs ≤ b) (hf : ∀ i j, (F i j).natAbs ≤ h) (i j : Fin n) :
    ((Z * F) i j).natAbs ≤ n * (b*h) := by
  rw [Matrix.mul_apply]
  apply (Int.natAbs_sum_le _ _).trans
  simpa using Finset.sum_le_card_nsmul Finset.univ (fun k => (Z i k * F k j).natAbs)
    (b*h) (fun k _ => by rw [Int.natAbs_mul]; exact Nat.mul_le_mul (bz i k) (hf k j))

set_option maxHeartbeats 800000 in
theorem compress {d : ℤ} {p b h : ℕ} (hd : d ≠ 0) (hp : 0 < p)
    {E F X Z : Matrix (Fin n) (Fin n) ℤ} (sum : E + F = d • 1) (ee : E * E = d • E)
    (ff : F * F = d • F) (ef : E * F = 0) (ex : E * X = 0) (xe : X * E = 0)
    (xf : X * F = d • X)
    (hz : Z ^ p = ((2*d) • X + E) ^ p)
    (res : ∃ U : Matrix (Fin n) (Fin n) ℤ, Z = (2*d) • X + E + (2*d*d*d) • U)
    (bz : ∀ i j, (Z i j).natAbs ≤ b) (hf : ∀ i j, (F i j).natAbs ≤ h) :
    ∃ Y : Matrix (Fin n) (Fin n) ℤ, Y ^ p = X ^ p ∧ F * Y = d • Y ∧ Y * F = d • Y ∧
      (∃ V : Matrix (Fin n) (Fin n) ℤ, Y = X + d • V) ∧
      ∀ i j, (Y i j).natAbs ≤ n * (b*h) := by
  let W := (2*d) • X + E
  let m := 2*d*d
  have hm : m ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) hd) hd
  have ze := pad_comm hd hp ee ex xe hz
  have zf : Commute Z F := by
    rw [show F = d • 1 - E from eq_sub_of_add_eq (by rw [add_comm,sum])]
    exact ((Commute.one_right Z).smul_right d).sub_right ze
  have wf : W * F = m • X := by
    unfold W m
    rw [add_mul,smul_mul_assoc,xf,ef,add_zero,smul_smul]
  have cw : Commute W F := by
    have we : Commute W E := by
      change ((2*d) • X + E) * E = E * ((2*d) • X + E)
      rw [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,xe,ex]
    rw [show F = d • 1 - E from eq_sub_of_add_eq (by rw [add_comm,sum])]
    exact ((Commute.one_right W).smul_right d).sub_right we
  obtain ⟨U,hu⟩ := res
  let Y := X + d • (U * F)
  have eq : m • Y = Z * F := by
    rw [hu,add_mul,wf,smul_mul_assoc]
    unfold Y m
    rw [smul_add,smul_smul]
  refine ⟨Y,?_,?_,?_,⟨U * F,rfl⟩,?_⟩
  · apply (smul_right_inj (pow_ne_zero p hm)).mp
    rw [← _root_.smul_pow,← _root_.smul_pow,eq,← wf,zf.mul_pow,cw.mul_pow,hz]
  · apply (smul_right_inj hm).mp
    rw [← mul_smul_comm,smul_comm m d,eq,← mul_assoc,zf.symm.eq,mul_assoc,ff,mul_smul_comm]
  · apply (smul_right_inj hm).mp
    rw [← smul_mul_assoc,smul_comm m d,eq,mul_assoc,ff,mul_smul_comm]
  · intro i j
    have e : m * Y i j = (Z * F) i j := congrArg (fun A => A i j) eq
    apply le_trans _ (product_height bz hf i j)
    rw [← e,Int.natAbs_mul]
    exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hm)


theorem cut_power {p : ℕ} {X T : Matrix (Fin n) (Fin n) ℤ} (ht : IsNilpotent T)
     : X ^ min n p = T ↔ X ^ p = T := by
  rcases le_total p n with h|h
  · rw [min_eq_right h]
  rw [min_eq_left h]
  constructor
  · intro he
    have hnil : IsNilpotent X := by
      obtain ⟨k,hk⟩ := ht
      exact ⟨n*k,by rw [pow_mul,he,hk]⟩
    exact (pow_eq_zero_of_le h (nil_bound hnil)).trans ((nil_bound hnil).symm.trans he)
  · intro he
    have hnil : IsNilpotent X := by
      obtain ⟨k,hk⟩ := ht
      exact ⟨p*k,by rw [pow_mul,he,hk]⟩
    exact (nil_bound hnil).trans ((pow_eq_zero_of_le h (nil_bound hnil)).symm.trans he)

theorem lift_pad {d : ℤ} {p : ℕ} (hd : d ≠ 0) (hp : 0 < p)
    {E F X T : Matrix (Fin n) (Fin n) ℤ} (sum : E + F = d • 1) (ee : E * E = d • E)
    (ef : E * F = 0) (ex : E * X = 0) (xe : X * E = 0)
    (xf : X * F = d • X) (xt : X ^ p = T)
    (inv : ∃ B : Matrix (Fin n) (Fin n) ℤ, ∃ c : ℤ, c ≠ 0 ∧ T * B = c • F) :
    let W := (2*d) • X + E
    let C := ((2*d) • (1 : Matrix (Fin n) (Fin n) ℤ)) ^ p * T + E ^ p
    W ^ p = C ∧ C.det ≠ 0 := by
  obtain ⟨B,c,hc,hb⟩ := inv
  have det : ((2*d) • X + E).det ≠ 0 := by
    apply pad_det (B := X^(p-1) * B) hd (mul_ne_zero (by decide) hd) hc sum ee ef xe xf
    rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel hp,xt,hb]
  dsimp only
  have eq : ((2*d) • X + E) ^ p = ((2*d) • (1 : Matrix (Fin n) (Fin n) ℤ)) ^ p * T + E ^ p := by
    rw [orth_pow _ _ (by rw [smul_mul_assoc,xe,smul_zero])
      (by rw [mul_smul_comm,ex,smul_zero]) _ hp,_root_.smul_pow,
      _root_.smul_pow,one_pow,xt,smul_mul_assoc,one_mul]
  refine ⟨eq,?_⟩
  rw [← eq,Matrix.det_pow]
  exact pow_ne_zero _ det

theorem restrict_root {p : ℕ} {A P M : Matrix (Fin n) (Fin n) ℤ} {d : ℤ}
    (ha : A ^ p = M) (hp : P * P = d • P) (h : Commute A P) :
    (A * P) ^ p = M * P ^ p ∧ P * (A * P) = d • (A * P) ∧
      A * P * P = d • (A * P) := by
  rw [h.mul_pow,ha,← mul_assoc P,h.symm.eq,mul_assoc,hp,mul_smul_comm]
  simp



section
variable {α β : Type} [Primcodable α] [Primcodable β]

theorem chooseCode [Inhabited β] {P : α → β → Prop}
    (test : PrimrecPred (fun z : α × β => P z.1 z.2)) (existsCode : ∀ a, ∃ b, P a b) :
    ∃ f : α → β, Computable f ∧ ∀ a, P a (f a) := by
  classical
  let D (k : ℕ) : β := (Encodable.decode k).getD default
  have pd : Primrec D := Primrec.option_getD_default.comp Primrec.decode
  let Q (a : α) (k : ℕ) := P a (D k)
  have ok (a : α) : ∃ k, Q a k := by
    obtain ⟨b,hb⟩ := existsCode a
    exact ⟨Encodable.encode b,by simpa [Q,D] using hb⟩
  have pt : PrimrecPred (fun p : α × ℕ => Q p.1 p.2) :=
    test.comp (Primrec.fst.pair (pd.comp Primrec.snd))
  exact ⟨_,pd.to_comp.comp (Computable.find pt.decide.to_comp.computablePred ok),fun a => Nat.find_spec (ok a)⟩

theorem scaleTest {d : α → ℤ} (hd : Primrec d) :
    Primrec (fun x i j => (d x • (1 : Matrix (Fin n) (Fin n) ℤ)) i j) := by
  exact coordinatewise fun i => coordinatewise fun j =>
    signedMul hd (.const ((1 : Matrix (Fin n) (Fin n) ℤ) i j))

theorem sumTest {f g : α → Fin n → Fin n → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x i j => f x i j + g x i j) :=
  coordinatewise fun i => coordinatewise fun j => signedAdd (evalTwo hf i j) (evalTwo hg i j)

theorem subTest {f g : α → Fin n → Fin n → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x i j => f x i j - g x i j) := by
  apply coordinatewise
  intro i
  apply coordinatewise
  intro j
  simpa [sub_eq_add_neg] using signedAdd (evalTwo hf i j) (signedMul (.const (-1 : ℤ)) (evalTwo hg i j))

theorem testEq {f g : α → Fin n → Fin n → ℤ} (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred (fun x => Matrix.of (f x) = Matrix.of (g x)) :=
  (Primrec.eq (α := Fin n → Fin n → ℤ)).comp hf hg

end

theorem getCert (n : ℕ) :
    ∃ f : (Fin n → Fin n → ℤ) → ℕ × ℤ × (Fin n → Fin n → ℤ), Computable f ∧
      ∀ m, let M := Matrix.of m
           let k := (f m).1
           let d := (f m).2.1
           let G := Matrix.of (f m).2.2
           d ≠ 0 ∧ M * G = G * M ∧ M ^ (k+1) * (d • 1 - M ^ (k+1) * G) = 0 := by
  let R (m : Fin n → Fin n → ℤ) (t : ℕ × ℤ × (Fin n → Fin n → ℤ)) :=
    let M := Matrix.of m
    let G := Matrix.of t.2.2
    let N := M ^ (t.1+1)
    t.2.1 ≠ 0 ∧ M * G = G * M ∧ N * (t.2.1 • 1 - N * G) = 0
  apply chooseCode (P := R)
  · let T := (Fin n → Fin n → ℤ) × ℕ × ℤ × (Fin n → Fin n → ℤ)
    have hm : Primrec (fun t : T => t.1) := .fst
    have hg : Primrec (fun t : T => t.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have hd : Primrec (fun t : T => t.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hk : Primrec (fun t : T => t.2.1+1) := Primrec.succ.comp (Primrec.fst.comp Primrec.snd)
    have hn := primMatrixPow hm hk
    have he := subTest (scaleTest hd) (primMatrixMul hn hg)
    exact ((Primrec.eq.comp hd (.const 0)).not).and
      ((testEq (primMatrixMul hm hg) (primMatrixMul hg hm)).and
        (testEq (primMatrixMul hn he) (.const 0)))
  · intro m
    obtain ⟨k,d,G,h⟩ := fitting_cert (Matrix.of m)
    exact ⟨(k,d,fun i j => G i j),h⟩


set_option maxHeartbeats 1300000 in
theorem main : H1 → H2 → OMA.R_mo_319036_R1.H2 := by
  classical
  intro nil inv n hn
  obtain ⟨b,hb,bsmall⟩ := nil n hn
  obtain ⟨c,hc,csmall⟩ := inv n hn
  obtain ⟨f,hf,cert⟩ := getCert n
  obtain ⟨H,hH,high⟩ := computable_height n
  let T := ((Fin n → Fin n → ℤ) × ℕ) × ℕ × ℤ × (Fin n → Fin n → ℤ)
  let D (t : T) := t.2.2.1
  let P (t : T) := t.1.2
  let M (t : T) := Matrix.of t.1.1
  let F (t : T) := M t ^ (t.2.1+1) * Matrix.of t.2.2.2
  let E (t : T) := D t • (1 : Matrix (Fin n) (Fin n) ℤ) - F t
  let N (t : T) := M t * E t ^ P t
  let J (t : T) := M t * F t ^ P t
  let C (t : T) := ((2*D t) • (1 : Matrix (Fin n) (Fin n) ℤ)) ^ P t * J t + E t ^ P t
  let R (t : T) := 2*D t*D t*D t
  let B (t : T) := b (min n (P t),D t,fun i j => E t i j,fun i j => N t i j)
  let K (t : T) := c (P t,R t,fun i j => C t i j)
  let L (t : T) := B t + n * (K t * H (fun i j => F t i j))
  have hl : Computable L := by
    have hm : Primrec (fun t : T => t.1.1) := Primrec.fst.comp Primrec.fst
    have hp : Primrec P := Primrec.snd.comp Primrec.fst
    have hg : Primrec (fun t : T => t.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have hd : Primrec D := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hk : Primrec (fun t : T => t.2.1+1) := Primrec.succ.comp (Primrec.fst.comp Primrec.snd)
    have pf : Primrec (fun t i j => F t i j) := primMatrixMul (primMatrixPow hm hk) hg
    have pe : Primrec (fun t i j => E t i j) := subTest (scaleTest hd) pf
    have pn := primMatrixMul hm (primMatrixPow pe hp)
    have pj := primMatrixMul hm (primMatrixPow pf hp)
    have ha := signedMul (.const (2:ℤ)) hd
    have hr : Primrec R := signedMul (signedMul ha hd) hd
    have pc : Primrec (fun t i j => C t i j) :=
      sumTest (primMatrixMul (primMatrixPow (scaleTest ha) hp) pj) (primMatrixPow pe hp)
    have cb : Computable B := hb.comp ((Primrec.nat_min.comp (.const n) hp).pair
      (hd.pair (pe.pair pn))).to_comp
    have ck : Computable K := hc.comp (hp.pair (hr.pair pc)).to_comp
    exact Primrec.nat_add.to_comp.comp cb (Primrec.nat_mul.to_comp.comp (.const n)
      (Primrec.nat_mul.to_comp.comp ck (hH.comp pf.to_comp)))
  have bound := hl.comp (Computable.id.pair (hf.comp Computable.fst))
  have hm : Primrec (fun t : ((Fin n → Fin n → ℤ) × ℕ) × ℕ => t.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hp : Primrec (fun t : ((Fin n → Fin n → ℤ) × ℕ) × ℕ => t.1.2) :=
    Primrec.snd.comp Primrec.fst
  have test := (Primrec.nat_lt.comp (.const 2) hp).and
    ((primeTest.comp hp).and (powerSearch hm Primrec.snd hp))
  apply (test.decide.to_comp.comp (Computable.id.pair bound)).computablePred.of_eq
  rintro ⟨m,p⟩
  constructor
  · rintro ⟨lt,pr,A,hA,_⟩
    exact ⟨lt,pr,A,hA⟩
  rintro ⟨lt,pr,A,hA⟩
  let t : T := ((m,p),f m)
  have pos : 0 < p := pr.pos
  obtain ⟨nz,cg,kill⟩ := cert m
  obtain ⟨ee,ff,ef,fe,nt,it,comm⟩ := corner_data (M t) t.2.1 (D t) (Matrix.of t.2.2.2)
    p pos nz cg kill
  have ma : Commute (M t) A := by
    change Commute (Matrix.of m) A
    rw [← hA]
    exact (Commute.refl A).pow_left p
  obtain ⟨ae,af⟩ := comm A ma
  obtain ⟨te,el,er⟩ := restrict_root hA ee ae
  obtain ⟨tf,fl,fr⟩ := restrict_root hA ff af
  have sm : E t + F t = D t • 1 := sub_add_cancel _ _
  have qok : min n p = n ∨ 2 < min n p ∧ (min n p).Prime := by
    rcases le_total n p with h|h
    · exact Or.inl (min_eq_left h)
    · rw [min_eq_right h]
      exact Or.inr ⟨lt,pr⟩
  obtain ⟨X,xq,ex,xe,ux,bx⟩ := bsmall (min n p) (D t) (E t) (N t) (lt_min hn pos)
    (min_le_left _ _) qok nz ee nt (A * E t) ((cut_power nt).mpr te) el er
  have xx : X ^ p = N t := (cut_power nt).mp xq
  have left : E t * (A * F t) = 0 := by rw [← mul_assoc,ae.symm.eq,mul_assoc,ef,mul_zero]
  have right : A * F t * E t = 0 := by rw [mul_assoc,fe,mul_zero]
  obtain ⟨wc,det⟩ := lift_pad nz pos sm ee ef left right fr tf it
  have rn : R t ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) nz) nz) nz
  obtain ⟨Z,zc,res,bz⟩ := csmall p (R t) (C t) lt pr rn det _ wc
  obtain ⟨Y,yy,fy,yf,vy,cy⟩ := compress nz pos sm ee ff ef left right fr
    (zc.trans wc.symm) res bz (high (fun i j => F t i j))
  obtain ⟨V,vv,vh⟩ := glue p pos (D t) nz A (E t) (F t) X Y sm ef fe
    (by rw [hA]; exact xx) (by rw [hA,yy]; exact tf) ex xe fy yf ux vy
  exact ⟨lt,pr,V,vv.trans hA,fun i j => (vh i j).trans (Nat.add_le_add (bx i j) (cy i j))⟩

end OMA.R_mo_319036_R1_H2_R2
