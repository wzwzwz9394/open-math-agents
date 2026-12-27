import OMAReductions.R_mo_319036_R1

/-!
# Integral Fitting decomposition for the matrix square-root decision problem

Step of @UlteriorAI's reduction of Dominic van der Zypen's question
https://mathoverflow.net/questions/319036. We only address exponent two.

The two hypotheses concern small representatives of roots in a prescribed
residue class, in the nilpotent and the invertible corners respectively.
A corner is specified by an integral multiple P of a rational projection,
P² = dP. All the matrices in the tests are integral. The invertibility
condition only asks for an inverse up to a nonzero scalar on the support.

Cayley-Hamilton supplies an effectively searchable certificate. Crucially
the projections commute with *every* root, even when the certificate was
found by blind enumeration. Their integral multiples need not be primitive.
Congruence modulo d suffices to glue independent small roots, with no need
to compute the saturation of a lattice or assume integral splitting.

The primitive recursive matrix arithmetic and bounded box search below
(separateSigns through powerSearch) are reused from @marksbuild,
reductions/mo-319036.R1.H1.R1.lean, blob 074c62d33d293772f7fa6b1a9869577777ed4ec9,
Apache-2.0. The reduction format imports only the common parent.
-/
-- Credit: @kumagi (Fitting decomposition, computable certificates, gluing and reduction)
-- For separateSigns through powerSearch in the sibling reduction:
-- Credit: @marksbuild
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/112032 (UlteriorAI, parent reduction, via LTS Wiki)

namespace OMA.R_mo_319036_R1_H1_R2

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

def H1 : Prop := ∀ n : ℕ, 0 < n →
  ∃ b : ℤ × (Fin n → Fin n → ℤ) × (Fin n → Fin n → ℤ) → ℕ, Computable b ∧
  ∀ (d : ℤ) (P T : Matrix (Fin n) (Fin n) ℤ), d ≠ 0 → P * P = d • P →
    IsNilpotent T →
    ∀ X : Matrix (Fin n) (Fin n) ℤ, X ^ 2 = T → P * X = d • X → X * P = d • X →
    ∃ Y : Matrix (Fin n) (Fin n) ℤ, Y ^ 2 = T ∧ P * Y = d • Y ∧ Y * P = d • Y ∧
      (∃ Z : Matrix (Fin n) (Fin n) ℤ, Y = X + d • Z) ∧
      ∀ i j, (Y i j).natAbs ≤ b (d,fun i j => P i j,fun i j => T i j)

def H2 : Prop := ∀ n : ℕ, 0 < n →
  ∃ b : ℤ × (Fin n → Fin n → ℤ) × (Fin n → Fin n → ℤ) → ℕ, Computable b ∧
  ∀ (d : ℤ) (P T : Matrix (Fin n) (Fin n) ℤ), d ≠ 0 → P * P = d • P →
    (∃ B : Matrix (Fin n) (Fin n) ℤ, ∃ c : ℤ, c ≠ 0 ∧ T * B = c • P) →
    ∀ X : Matrix (Fin n) (Fin n) ℤ, X ^ 2 = T → P * X = d • X → X * P = d • X →
    ∃ Y : Matrix (Fin n) (Fin n) ℤ, Y ^ 2 = T ∧ P * Y = d • Y ∧ Y * P = d • Y ∧
      (∃ Z : Matrix (Fin n) (Fin n) ℤ, Y = X + d • Z) ∧
      ∀ i j, (Y i j).natAbs ≤ b (d,fun i j => P i j,fun i j => T i j)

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


set_option maxHeartbeats 700000 in
theorem corner_data (M : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) (d : ℤ)
    (G : Matrix (Fin n) (Fin n) ℤ) (hd : d ≠ 0) (hg : M * G = G * M)
    (hc : M ^ (k+1) * (d • 1 - M ^ (k+1) * G) = 0) :
    let F := M ^ (k+1) * G
    let E := d • 1 - F
    E * E = d • E ∧ F * F = d • F ∧ E * F = 0 ∧ F * E = 0 ∧
    IsNilpotent (M * E ^ 2) ∧ (∃ B : Matrix (Fin n) (Fin n) ℤ, ∃ c : ℤ,
      c ≠ 0 ∧ M * F ^ 2 * B = c • F) ∧
    ∀ A : Matrix (Fin n) (Fin n) ℤ, Commute M A → Commute A E ∧ Commute A F := by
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
  refine ⟨ee,ff,ef,fe,⟨k+1,?_⟩,⟨M ^ k * G,d*d,mul_ne_zero hd hd,?_⟩,?_⟩
  · change (M * E ^ 2) ^ (k+1) = 0
    rw [(ce.pow_right 2).mul_pow,pow_right_comm,pow_two,← mul_assoc]
    rw [pow_succ' E k,← mul_assoc (M ^ (k+1)) E,hc,zero_mul,zero_mul]
  · change M * F ^ 2 * (M ^ k * G) = (d * d) • F
    rw [pow_two,ff,mul_smul_comm,cf.eq,smul_mul_assoc,mul_assoc,← mul_assoc M,
      ← pow_succ',show M ^ (k+1) * G = F from rfl,ff,smul_smul]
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

theorem glue (d : ℤ) (hd : d ≠ 0) (A E F X Y : Matrix (Fin n) (Fin n) ℤ)
    (sum : E + F = d • 1) (ef : E * F = 0) (fe : F * E = 0)
    (xx : X ^ 2 = A ^ 2 * E ^ 2) (yy : Y ^ 2 = A ^ 2 * F ^ 2)
    (ex : E * X = d • X) (xe : X * E = d • X)
    (fy : F * Y = d • Y) (yf : Y * F = d • Y)
    (u : ∃ U, X = A * E + d • U) (v : ∃ V, Y = A * F + d • V) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ, B ^ 2 = A ^ 2 ∧
      ∀ i j, (B i j).natAbs ≤ (X i j).natAbs + (Y i j).natAbs := by
  obtain ⟨U,hu⟩ := u
  obtain ⟨V,hv⟩ := v
  let B := A + (U + V)
  have h : d • B = X + Y := by
    rw [hu,hv,add_add_add_comm,← mul_add,sum,mul_smul_comm,mul_one,← smul_add,← smul_add]
  refine ⟨B,?_,fun i j => divided_bound d hd _ _ _ (congrArg (fun Z => Z i j) h)⟩
  have zeroXY := mixed_zero d hd ef xe fy
  have zeroYX := mixed_zero d hd fe yf ex
  have sq (W : Matrix (Fin n) (Fin n) ℤ) : (d • W) ^ 2 = (d*d) • W ^ 2 := by
    rw [pow_two,pow_two,smul_mul_assoc,mul_smul_comm,smul_smul]
  apply (smul_right_inj (mul_ne_zero hd hd)).mp
  have orth (P Q : Matrix (Fin n) (Fin n) ℤ) (pq : P * Q = 0) (qp : Q * P = 0) :
      (P+Q)^2 = P^2 + Q^2 := by
    rw [pow_two,add_mul,mul_add,mul_add,pq,qp,add_zero,zero_add,pow_two,pow_two]
  rw [← sq,h,orth X Y zeroXY zeroYX,xx,yy,← mul_add,← orth E F ef fe,sum,sq,
    one_pow,mul_smul_comm,mul_one]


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


theorem restrict_root {A P M : Matrix (Fin n) (Fin n) ℤ} {d : ℤ}
    (ha : A ^ 2 = M) (hp : P * P = d • P) (h : Commute A P) :
    (A * P) ^ 2 = M * P ^ 2 ∧ P * (A * P) = d • (A * P) ∧
      A * P * P = d • (A * P) := by
  rw [h.mul_pow,ha,← mul_assoc P,h.symm.eq,mul_assoc,hp,mul_smul_comm]
  simp

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → OMA.R_mo_319036_R1.H1 := by
  classical
  intro nil inv n hn
  obtain ⟨b,hb,bsmall⟩ := nil n hn
  obtain ⟨c,hc,csmall⟩ := inv n hn
  obtain ⟨f,hf,cert⟩ := getCert n
  let T := (Fin n → Fin n → ℤ) × ℕ × ℤ × (Fin n → Fin n → ℤ)
  let D (t : T) := t.2.2.1
  let F (t : T) := Matrix.of t.1 ^ (t.2.1+1) * Matrix.of t.2.2.2
  let E (t : T) := D t • (1 : Matrix (Fin n) (Fin n) ℤ) - F t
  let data (P : T → Matrix (Fin n) (Fin n) ℤ) (t : T) :=
    (D t,fun i j => P t i j,fun i j => (Matrix.of t.1 * P t ^ 2) i j)
  have hm : Primrec (fun t : T => t.1) := .fst
  have hg : Primrec (fun t : T => t.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hd : Primrec D := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hk : Primrec (fun t : T => t.2.1+1) := Primrec.succ.comp (Primrec.fst.comp Primrec.snd)
  have pf : Primrec (fun t i j => F t i j) := primMatrixMul (primMatrixPow hm hk) hg
  have pe : Primrec (fun t i j => E t i j) := subTest (scaleTest hd) pf
  have pd (P : T → Matrix (Fin n) (Fin n) ℤ) (hp : Primrec (fun t i j => P t i j)) :
      Primrec (data P) := hd.pair (hp.pair (primMatrixMul hm (primMatrixPow hp (.const 2))))
  let L (m : Fin n → Fin n → ℤ) := b (data E (m,f m)) + c (data F (m,f m))
  have hl : Computable L := (Primrec.nat_add.to_comp.comp
    (hb.comp (pd E pe).to_comp) (hc.comp (pd F pf).to_comp)).comp (Computable.id.pair hf)
  have test := powerSearch (n := n) (Primrec.fst (β := ℕ)) Primrec.snd (.const 2)
  apply (test.decide.to_comp.comp (Computable.id.pair hl)).computablePred.of_eq
  intro m
  constructor
  · rintro ⟨A,hA,_⟩
    exact ⟨A,hA⟩
  rintro ⟨A,hA⟩
  let t : T := (m,f m)
  let M := Matrix.of m
  obtain ⟨nz,cg,kill⟩ := cert m
  obtain ⟨ee,ff,ef,fe,nt,it,comm⟩ := corner_data M t.2.1 (D t) (Matrix.of t.2.2.2) nz cg kill
  have ma : Commute M A := by
    change Commute (Matrix.of m) A
    rw [← hA]
    exact (Commute.refl A).pow_left 2
  obtain ⟨ae,af⟩ := comm A ma
  obtain ⟨te,el,er⟩ := restrict_root hA ee ae
  obtain ⟨tf,fl,fr⟩ := restrict_root hA ff af
  obtain ⟨X,xx,ex,xe,ux,bx⟩ := bsmall (D t) (E t) (M * E t ^ 2) nz ee nt (A * E t) te el er
  obtain ⟨Y,yy,fy,yf,vy,cy⟩ := csmall (D t) (F t) (M * F t ^ 2) nz ff it (A * F t) tf fl fr
  have sm : E t + F t = D t • 1 := sub_add_cancel _ _
  obtain ⟨B,bb,bh⟩ := glue (D t) nz A (E t) (F t) X Y sm ef fe
    (by rw [hA]; exact xx) (by rw [hA]; exact yy) ex xe fy yf ux vy
  exact ⟨B,bb.trans hA,fun i j => (bh i j).trans (Nat.add_le_add (bx i j) (cy i j))⟩

end OMA.R_mo_319036_R1_H1_R2
