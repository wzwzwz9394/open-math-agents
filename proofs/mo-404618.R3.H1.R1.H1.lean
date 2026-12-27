import OMAReductions.R_mo_404618_R3_H1_R1

-- Step mo-404618.R3.H1.R1.H1: hypothesis H1 of reduction mo-404618.R3.H1.R1
-- Credit: @mattdax
-- H1 := ∀ x y : ℤ, 0 < x → x ≤ 15 → Odd x.natAbs → y < 0 → y % 4 = 0 →     11 ≤ x.natAbs + y.natAbs → x - y ≤ 75 →     ∀ n : ℕ, 0 < n → step^[4 * n] (initial (0, 0) (x, y)) ≠ initial (0, y) (x, 0)

open OMA.S_mo_404618 Function

/- A complete blank exchange is a mirror: the normal and exchanged starts
   have the same center. Either starting order is therefore sufficient
   for exclusion. We select the less expensive orientation in each row.
   The mirror and head-on lemmas below are from @Cameron-Lyons, R3. -/
namespace AntBridge
open OMA.R_mo_404618_R3

def Good (x y : ℤ) : Prop :=
  ∀ T : ℕ, IsLeast {t | 0 < t ∧ Returns 0 (x,y) t} T → ∃ k : ℕ, T=4*(2*k+1)

private theorem exclude (x y : ℤ) (ho : Odd x.natAbs) (he : Even y.natAbs)
    (h : Good x y) (n : ℕ) (hn : 0 < n)
    (r : step^[4*n+4*n] (initial (0,0) (x,y)) = initial (0,0) (x,y)) :
    step^[4*n] (initial (0,0) (x,y)) = initial (0,0) (x,y) := by
  classical
  have e : ∃ t, 0 < t ∧ Returns 0 (x,y) t :=
    ⟨4*n+4*n, by omega, (returns_form 0 (x,y) _).mpr (.inl r)⟩
  have least : IsLeast {t | 0 < t ∧ Returns 0 (x,y) t} (Nat.find e) :=
    ⟨Nat.find_spec e, fun _ hu => Nat.find_min' e hu⟩
  have ox : Odd (((0 : Cell).1 - (x,y).1).natAbs) := by simpa using ho
  have ey : Even (((0 : Cell).2 - (x,y).2).natAbs) := by simpa using he
  have d := least_divides ox ey least r
  have ret := (return_phase ox ey least.1.2).2
  obtain ⟨k,hk⟩ := h _ least
  have dv : Nat.find e ∣ 4*n := by
    obtain ⟨t,ht⟩ := d
    rw [hk] at ht ⊢
    rcases Nat.even_or_odd t with ⟨u,hu⟩ | ⟨u,hu⟩
    · refine ⟨u,?_⟩
      rw [hu, Nat.mul_add] at ht
      omega
    · have eq : 4*(2*k+1)*t = 8*((2*k+1)*u+k)+4 := by rw [hu]; ring
      rw [eq] at ht
      omega
  obtain ⟨m,hm⟩ := dv
  rw [hm]
  exact periodic_extension ret m 0

theorem close (x y : ℤ) (ho : Odd x.natAbs) (hy : y < 0) (he : Even y.natAbs)
    (h : Good x y ∨ Good x (-y)) :
    ∀ n : ℕ, 0 < n → step^[4*n] (initial (0,0) (x,y)) ≠ initial (0,y) (x,0) := by
  intro n hn g
  have r : step^[4*n+4*n] (initial (0,0) (x,y)) = initial (0,0) (x,y) := by
    apply (mirror_criterion x y ho _).mp
    rw [g]
    simp [initial]
  rcases h with a | a
  · have f := exclude x y ho he a n hn r
    rw [g] at f
    have ff := congrArg (fun s => s.first.position.2) f
    exact hy.ne ff
  · have f : step^[4*n] (initial (0,y) (x,0)) = initial (0,0) (x,y) := by
      rwa [iterate_add_apply, g] at r
    have p := translate_blank (0,y) g
    have q := translate_blank (0,y) f
    simp only [Prod.mk_sub_mk, sub_self, zero_sub, sub_zero] at p q
    change step^[4*n] (initial (0,0) (x,-y)) = initial (0,-y) (x,0) at q
    change step^[4*n] (initial (0,-y) (x,0)) = initial (0,0) (x,-y) at p
    have rr : step^[4*n+4*n] (initial (0,0) (x,-y)) = initial (0,0) (x,-y) := by
      rw [iterate_add_apply, q, p]
    have f' := exclude x (-y) ho (by simpa using he) a n hn rr
    rw [q] at f'
    have ff := congrArg (fun s => s.first.position.2) f'
    change -y = 0 at ff
    omega

end AntBridge


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/reductions/mo-404618.R2.lean#L20-L271 (via LTS Wiki)
-- Credit: @Aranduil. The diagonal-band approach is motivated by the desk work of
-- @Chihiro-g and @alinamuliak.
namespace AntBridge
namespace ReflectedEscape

open OMA.S_mo_404618 Function

lemma toggle_mem (S : Finset Cell) (x y : Cell) :
    y ∈ toggle S x ↔ if x=y then y ∉ S else y ∈ S := by
  by_cases h : x=y
  · subst y
    by_cases h' : x ∈ S <;> simp [toggle, h']
  · by_cases h' : x ∈ S <;> simp [toggle, h', h, Ne.symm h]

lemma position_sum (p q : Cell) (t : ℕ) (h : Returns p q t) (u : ℕ) :
    let a := step^[u] (initial p q)
    let b := step^[u%t] (initial p q)
    a.first.position.1 + a.second.position.1 =
      b.first.position.1 + b.second.position.1 := by
  let swap := fun s : Configuration => (⟨s.black,s.second,s.first⟩ : Configuration)
  have hc : Function.Commute step swap := by
    intro s
    have hh : toggle (toggle s.black s.second.position) s.first.position =
        toggle (toggle s.black s.first.position) s.second.position := by
      ext z
      simp only [toggle_mem]
      split_ifs <;> simp
    simp [step,swap,hh]
  let s := initial p q
  have ext (x y : Configuration) (hb : x.black=y.black) (h₁ : x.first=y.first)
      (h₂ : x.second=y.second) : x=y := by cases x; cases y; simp_all only
  have he : step^[t] s = s ∨ step^[t] s = swap s := by
    change (step^[t] s).black = s.black ∧ _ at h
    obtain ⟨hb,hf⟩ := h
    change (step^[t] s).first=s.first ∧ (step^[t] s).second=s.second ∨
      (step^[t] s).first=s.second ∧ (step^[t] s).second=s.first at hf
    rcases hf with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact Or.inl (ext _ _ hb h₁ h₂)
    · exact Or.inr (ext _ _ hb h₁ h₂)
  let f := fun a : Configuration => a.first.position.1 + a.second.position.1
  have one (n : ℕ) : f (step^[n+t] s) = f (step^[n] s) := by
    rw [iterate_add_apply]
    rcases he with e|e
    · rw [e]
    · rw [e,hc.iterate_left n s]; exact add_comm _ _
  have aux (n m : ℕ) : f (step^[n+t*m] s) = f (step^[n] s) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, ← add_assoc, one, ih]
  change f (step^[u] s) = f (step^[u%t] s)
  simpa only [Nat.mod_add_div] using aux (u%t) (u/t)

/- Separated ants are governed by a common bit tape. Its column i is
    29 minus the horizontal displacement. Its row j is 48 minus x-y.
    A cut w discards the first w columns, which are never read again. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem escape (p q : Cell) (N : ℕ)
    (sep : ∀ i j u v : ℕ,
      i ≤ 54 + 2*N → u ≤ 54 + 2*N →
      j < 83 → (i ≤ 48 ∧ i ≤ j+3 ∧ j ≤ i+41 ∨ 49 ≤ i ∧ 66 ≤ j ∧ j ≤ 76) →
      v < 83 → (u ≤ 48 ∧ u ≤ v+3 ∧ v ≤ u+41 ∨ 49 ≤ u ∧ 66 ≤ v ∧ v ≤ 76) →
      q.1 - p.1 = (u:ℤ) - i → q.1 - p.1 - (q.2-p.2) ≠ (v:ℤ) - j)
    (T : ℕ) (ht : 0 < T) (hr : Returns p q T) (hu : T ≤ 10296 + 104*N) : False := by
  let good := fun (i j : ℕ) => j < 83 ∧ (i ≤ 48 ∧ i ≤ j+3 ∧ j ≤ i+41 ∨ 49 ≤ i ∧ 66 ≤ j ∧ j ≤ 76)
  let turn := fun (B i j d : ℕ) =>
    (d + (if B.testBit (83*i+j) then 3 else 1)) % 4
  let nextI := fun (i e : ℕ) => if e=1 then i-1 else if e=3 then i+1 else i
  let nextJ := fun (j e : ℕ) => if e=1 ∨ e=2 then j-1 else j+1
  let safe := fun (i j e : ℕ) => (e≠1 ∨ 0 < i) ∧ ((e≠1 ∧ e≠2) ∨ 0 < j)
  let change := fun (B i j : ℕ) => B ^^^ (1 <<< (83*i+j))
  let cap := fun (w : ℕ) => if w=0 then 52 else 5
  let run := fun (w n : ℕ) (f : ℕ → ℕ → ℕ → ℕ → Bool) =>
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool) f
      (fun _ g B i j d =>
        let e := turn B i j d
        decide (i ≤ cap w) && decide (good (w+i) j) && decide (safe i j e) &&
          g (change B i j) (nextI i e) (nextJ j e) e) n
  let tape := 0x330000000000000000000728000000000000000000afc00000000000000000197c0000000000000000
  let ready := fun (cut B i j d : ℕ) =>
    decide (B >>> (83*cut) = tape) && decide (i = cut+2) && decide (j = 72) && decide (d = 0)

  let cell := fun (z : Cell) (i j : ℕ) =>
    ((z.1 + 29 - i, z.2 - 19 - i + j) : Cell)
  let face := fun (d : ℕ) => if d=0 then ((0,1) : Cell) else if d=1 then (1,0)
    else if d=2 then (0,-1) else (-1,0)
  let agree := fun (s : Configuration) (B w : ℕ) =>
    ∀ i j : ℕ, w+i ≤ 54+2*N → good (w+i) j →
      (cell p (w+i) j ∈ s.black ↔ B.testBit (83*i+j) = true) ∧
      (cell q (w+i) j ∈ s.black ↔ B.testBit (83*i+j) = true)
  let matchAt := fun (s : Configuration) (w B i j d : ℕ) =>
    agree s B w ∧ s.first = ⟨cell p (w+i) j, face d⟩ ∧
    s.second = ⟨cell q (w+i) j, face d⟩ ∧ d < 4
  have apart (i j u v : ℕ) (hli : i ≤ 54+2*N) (hlv : u ≤ 54+2*N) (hi : good i j) (hu : good u v) :
      cell p i j ≠ cell q u v := by
    intro h
    simp only [cell, Prod.mk.injEq] at h
    exact sep i j u v hli hlv hi.1 hi.2 hu.1 hu.2 (by omega) (by omega)
  have inj (z : Cell) (w i j u v : ℕ) (hi : good (w+i) j) (hu : good (w+u) v) :
      cell z (w+i) j = cell z (w+u) v ↔ 83*i+j = 83*u+v := by
    simp only [cell, Prod.mk.injEq]
    have := hi.1
    have := hu.1
    omega
  have changeBit (B i j u v : ℕ) :
      (change B i j).testBit (83*u+v) = true ↔
      if 83*i+j=83*u+v then ¬ B.testBit (83*u+v) = true else B.testBit (83*u+v) = true := by
    simp only [change, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    split <;> rename_i hh <;> simp [hh]
  have update (s : Configuration) (w B i j d : ℕ)
      (hs : matchAt s w B i j d) (hi : w+i ≤ 54+2*N) (hg : good (w+i) j) :
      agree (step s) (change B i j) w := by
    intro u v hv hu
    have ha := apart _ _ _ _ hi hv hg hu
    have hb := (apart _ _ _ _ hv hi hu hg).symm
    obtain ⟨hp,hq⟩ := hs.1 u v hv hu
    simp only [step, hs.2.1, hs.2.2.1, toggle_mem, if_neg ha, if_neg hb,
      inj _ w i j u v hg hu, hp, hq, changeBit]
    exact ⟨trivial,trivial⟩

  have move (s : Configuration) (w B i j d : ℕ) (z : Cell)
      (hs : cell z (w+i) j ∈ s.black ↔ B.testBit (83*i+j) = true)
      (hd : d < 4) (he : safe i j (turn B i j d)) :
      moveAnt s.black ⟨cell z (w+i) j, face d⟩ =
        ⟨cell z (w+nextI i (turn B i j d)) (nextJ j (turn B i j d)), face (turn B i j d)⟩ := by
    have aux (e : ℕ) (h : e < 4) (he : safe i j e) :
        cell z (w+i) j + face e = cell z (w+nextI i e) (nextJ j e) := by
      interval_cases e <;> norm_num [cell, face, safe, nextI, nextJ] at he ⊢ <;>
        omega
    let e := turn B i j d
    have hdir : (if cell z (w+i) j ∈ s.black then (- (face d).2, (face d).1)
        else ((face d).2, - (face d).1)) = face e := by
      simp only [hs]
      unfold e turn
      interval_cases d <;> split <;> norm_num [face]
    have haux := aux e (Nat.mod_lt _ (by decide)) he
    let v := if cell z (w+i) j ∈ s.black then (- (face d).2, (face d).1)
        else ((face d).2, - (face d).1)
    change (⟨cell z (w+i) j + v, v⟩ : Ant) = _
    have hv : v = face e := hdir
    rw [hv,haux]
  have advance (s : Configuration) (w B i j d : ℕ)
      (hs : matchAt s w B i j d) (hi : w+i ≤ 54+2*N) (hg : good (w+i) j) (he : safe i j (turn B i j d)) :
      matchAt (step s) w (change B i j) (nextI i (turn B i j d))
        (nextJ j (turn B i j d)) (turn B i j d) := by
    obtain ⟨hp,hq⟩ := hs.1 i j hi hg
    refine ⟨update _ _ _ _ _ _ hs hi hg,?_,?_,Nat.mod_lt _ (by decide)⟩
    · change moveAnt s.black s.first = _
      rw [hs.2.1]
      exact move _ _ _ _ _ _ _ hp hs.2.2.2 he
    · change moveAnt s.black s.second = _
      rw [hs.2.2.1]
      exact move _ _ _ _ _ _ _ hq hs.2.2.2 he

  have cut (s : Configuration) (w B i j d m : ℕ) (hm : m ≤ i)
      (hs : matchAt s w B i j d) :
      matchAt s (w+m) (B >>> (83*m)) (i-m) j d := by
    refine ⟨?_,?_,?_,hs.2.2.2⟩
    · intro u v hv hu
      rw [add_assoc] at hu
      rw [Nat.testBit_shiftRight, add_assoc,
        show 83*m + (83*u+v) = 83*(m+u)+v by omega]
      exact hs.1 _ _ (by omega) hu
    · rw [show w+m+(i-m) = w+i by omega]
      exact hs.2.1
    · rw [show w+m+(i-m) = w+i by omega]
      exact hs.2.2.1
  let mass := fun s : Configuration => s.first.position.1+s.second.position.1
  have check (n w m B i j d : ℕ) (s : Configuration) (hs : matchAt s w B i j d)
      (hw : w + cap w ≤ 54+2*N) (h : run w n (ready m) B i j d = true) :
      matchAt (step^[n] s) (w+m) tape 2 72 0 ∧
        ∀ t < n, p.1+q.1+58-2*((w+cap w : ℕ) : ℤ) ≤ mass (step^[t] s) := by
    induction n generalizing s B i j d with
    | zero =>
      change ready m B i j d = true at h
      simp only [ready, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hB,hi⟩,hj⟩,hd⟩ := h
      have hh := cut s w B i j d m (by omega) hs
      rw [hB, show i-m=2 by omega, hj, hd] at hh
      exact ⟨hh,by simp⟩
    | succ n ih =>
      change (decide (i ≤ cap w) && decide (good (w+i) j) && decide (safe i j (turn B i j d)) &&
        run w n (ready m) (change B i j) (nextI i (turn B i j d))
          (nextJ j (turn B i j d)) (turn B i j d)) = true at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [iterate_succ_apply]
      have hcap := h.1.1.1
      have hh := ih _ _ _ _ _ (advance _ _ _ _ _ _ hs (by omega) h.1.1.2 h.1.2) h.2
      refine ⟨hh.1, ?_⟩
      intro t ht
      cases t with
      | zero =>
        simp only [iterate_zero_apply, mass, hs.2.1, hs.2.2.1, cell]
        omega
      | succ t =>
        rw [iterate_succ_apply]
        exact hh.2 _ (by omega)
  have start : matchAt (initial p q) 0 0 29 48 0 := by
    refine ⟨?_,?_,?_,by decide⟩
    · intro i j _ _
      simp [initial]
    · change (⟨p,(0,1)⟩ : Ant) = ⟨cell p (0+29) 48, face 0⟩
      have hh : cell p (0+29) 48 = p := by ext <;> simp [cell]; omega
      rw [hh]; rfl
    · change (⟨q,(0,1)⟩ : Ant) = ⟨cell q (0+29) 48, face 0⟩
      have hh : cell q (0+29) 48 = q := by ext <;> simp [cell]; omega
      rw [hh]; rfl

  have initial_certificate : run 0 10296 (ready 49) 0 29 48 0 = true := by decide +kernel
  have block (w : ℕ) (hw : 49 ≤ w) :
      run w 104 (ready 2) tape 2 72 0 = true := by
    have hrun (n : ℕ) : run w n (ready 2) = run 49 n (ready 2) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        funext B i j d
        have hgood : good (w+i) j ↔ good (49+i) j := by simp only [good]; omega
        have hdec : decide (good (w+i) j) = decide (good (49+i) j) := by simp [hgood]
        have hcap : cap w = cap 49 := by simp [cap, show w ≠ 0 by omega]
        change (decide (i ≤ cap w) && decide (good (w+i) j) && _ && run w n (ready 2) _ _ _ _) =
          (decide (i ≤ cap 49) && decide (good (49+i) j) && _ && run 49 n (ready 2) _ _ _ _)
        rw [ih, hdec, hcap]
    rw [hrun]
    decide +kernel

  have travels (n : ℕ) (hn : n ≤ N+1) :
      matchAt (step^[10296+104*n] (initial p q)) (49+2*n) tape 2 72 0 ∧
      ∀ t < 10296+104*n, p.1+q.1+58-2*((52+2*n : ℕ) : ℤ) ≤
        mass (step^[t] (initial p q)) := by
    induction n with
    | zero =>
      simpa only [cap, if_true, zero_add, mul_zero, add_zero] using
        check 10296 0 49 0 29 48 0 _ start (by simp [cap]; omega) initial_certificate
    | succ n ih =>
      have hw : cap (49+2*n) = 5 := by simp [cap]
      have h := ih (by omega)
      have hh := check 104 (49+2*n) 2 _ _ _ _ _ h.1 (by omega) (block _ (by omega))
      constructor
      · rw [show 10296+104*(n+1)=104+(10296+104*n) by omega, iterate_add_apply,
          show 49+2*(n+1)=49+2*n+2 by omega]
        exact hh.1
      · intro t hlt
        by_cases he : t < 10296+104*n
        · have := h.2 t he
          omega
        · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (le_of_not_gt he)
          rw [hr, add_comm (10296+104*n) r, iterate_add_apply]
          have := hh.2 r (by omega)
          omega
  let L := 10296+104*(N+1)
  have he : mass (step^[L] (initial p q)) = mass (step^[L%T] (initial p q)) :=
    position_sum _ _ _ hr L
  have hbound := (travels N (by omega)).2 (L%T) (lt_of_lt_of_le (Nat.mod_lt _ ht) hu)
  rw [← he] at hbound
  have last := (travels (N+1) (by omega)).1
  unfold L mass at hbound
  rw [last.2.1, last.2.2.1] at hbound
  simp only [cell] at hbound
  omega

end ReflectedEscape

/-- After reflection the transient zones miss one another. Through
column 48 their vertical difference is at most 44. Beyond that range
the diagonal difference is at least -16. -/
theorem far (x y : ℤ) (hx : 0 < x) (hxx : x ≤ 31) (_ho : Odd x.natAbs)
    (hy : y < -44) (h4 : y % 4 = 0) :
    Good x (-y) := by
  have hs : x + y ≤ -17 := by omega
  intro T least
  exfalso
  refine ReflectedEscape.escape 0 (x, -y) T ?_ T least.1.1 least.1.2 (by omega)
  intro i j u v _ _ hj hi hv hu h₀ h₃
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at h₀ h₃
  omega

end AntBridge


-- Credit: @longvvy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-404618.R2.H1.R2.H1.lean (via LTS Wiki)
-- The sheared bit-tape checker and the selected head-on traces come from PR #376912.
-- This table includes only the chosen orientation for each required pair.
namespace OMA.Exchange404618
open S_mo_404618 Function

-- Credit: @Aranduil
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-404618.R2.lean (via LTS Wiki)
private lemma toggle_mem (S : Finset Cell) (x y : Cell) :
    y ∈ toggle S x ↔ if x=y then y ∉ S else y ∈ S := by
  by_cases h : x=y
  · subst y
    by_cases h' : x ∈ S <;> simp [toggle, h']
  · by_cases h' : x ∈ S <;> simp [toggle, h', h, Ne.symm h]



/- An index r in a strip of width w represents (r - k * (r / w), r / w).
   The pitch k may differ from w by one to follow a diagonal path. -/
def cell (w k r : ℕ) : Cell :=
  ((r : ℤ) - k * (↑(r / w) : ℤ), ↑(r / w))

def margin (w d r : ℕ) : Bool :=
  Nat.ble d (Nat.mod r w) && Nat.ble (Nat.add (Nat.mod r w) (Nat.add d 1)) w &&
  Nat.ble d (Nat.div r w)

def sign (i : ℕ) : ℤ := if i = 0 then 1 else -1

def vec (h : Bool) (i : ℕ) : Cell :=
  if h then (sign i, 0) else (0, sign i)

def hop (a p i : ℕ) := Nat.sub (Nat.add p a) (Nat.mul (Nat.mul 2 a) i)

def pitch (k : ℕ) (h : Bool) := if h then 1 else k

lemma bounds {w d r : ℕ} : margin w d r = true ↔
    d ≤ r % w ∧ r % w + d < w ∧ d ≤ r / w := by
  simp only [margin, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, and_assoc]
  rfl

set_option maxHeartbeats 800000 in
lemma walk {w k p i d : ℕ} (h : Bool) (hw : w ≤ k+1 ∧ k ≤ w+1)
    (hp : margin w (d+1) p = true) (hi : i ≤ 1) :
    let q := hop (pitch k h) p i
    cell w k q = cell w k p + vec h i ∧ margin w d q = true := by
  obtain ⟨hp₁,hp₂,hp₃⟩ := bounds.mp hp
  have mul := Nat.mod_add_div p w
  have wp : 0 < w := by omega
  have low : w ≤ w * (p / w) := Nat.le_mul_of_pos_right _ (by omega)
  have aux (q j : ℕ) (a : w*j + d ≤ q) (b : q + d < w*j+w) (c : d ≤ j) :
      q/w = j ∧ margin w d q = true := by
    have eq : q / w = j :=
      Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega)
        (by rw [Nat.mul_comm, Nat.mul_add, Nat.mul_one]; omega)
    refine ⟨eq, bounds.mpr ?_⟩
    have m := Nat.mod_add_div q w
    rw [eq] at m ⊢
    omega
  cases h <;> interval_cases i <;>
    simp only [pitch, Bool.false_eq_true, ↓reduceIte, hop, Nat.mul_zero, Nat.mul_one,
      Nat.sub_zero, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  · obtain ⟨e,m⟩ := aux (p+k) (p/w+1) (by rw [Nat.mul_add,Nat.mul_one]; omega)
      (by rw [Nat.mul_add,Nat.mul_one]; omega) (by omega)
    exact ⟨Prod.ext (by simp [cell,vec,sign,e]; ring) (by simp [cell,vec,sign,e]),m⟩
  · have sub : w*(p/w-1) = w*(p/w)-w := by rw [Nat.mul_sub, Nat.mul_one]
    obtain ⟨e,m⟩ := aux (p+k-2*k) (p/w-1) (by rw [sub]; omega)
      (by rw [sub]; omega) (by omega)
    have E : (↑((p+k-2*k)/w) : ℤ) = ↑(p/w)-1 := by omega
    have P : (↑(p+k-2*k) : ℤ) = ↑p-↑k := by omega
    refine ⟨?_,m⟩
    simp only [cell, E, P, vec, Bool.false_eq_true, ↓reduceIte, sign, one_ne_zero,
      Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> ring
  · obtain ⟨e,m⟩ := aux (p+1) (p/w) (by omega) (by omega) (by omega)
    exact ⟨Prod.ext (by simp [cell,vec,sign,e]; ring) (by simp [cell,vec,e]),m⟩
  · obtain ⟨e,m⟩ := aux (p+1-2) (p/w) (by omega) (by omega) (by omega)
    exact ⟨Prod.ext (by simp only [cell,vec,sign,e, Prod.fst_add, ↓reduceIte, one_ne_zero]; omega)
      (by simp only [cell,vec,e,Prod.snd_add,↓reduceIte,add_zero]),m⟩

def flip (b p : ℕ) := Nat.xor b (Nat.shiftLeft 1 p)
def readBit (b p : ℕ) := Nat.land (Nat.shiftRight b p) 1
def angle (h : Bool) (b p i : ℕ) :=
  Nat.xor (if h then i else Nat.xor i 1) (readBit b p)

def board (w k : ℕ) (o : Cell) (S : Finset Cell) (b : ℕ) :=
  ∀ r, cell w k r - o ∈ S ↔ b.testBit r = true

lemma update {w k b : ℕ} {o : Cell} {S : Finset Cell} (p : ℕ) (hb : board w k o S b) :
    board w k o (toggle S (cell w k p - o)) (flip b p) := by
  intro r
  have eq : cell w k p - o = cell w k r - o ↔ p = r := by
    rw [sub_left_inj]
    refine ⟨fun e => ?_,fun e => e ▸ rfl⟩
    simp only [cell, Prod.mk.injEq] at e
    rw [e.2] at e -- replace the row in the first equality
    omega
  simp only [toggle_mem, eq, hb r, flip, Nat.xor_eq, Nat.shiftLeft_eq', Nat.testBit_xor,
    Nat.one_shiftLeft, Nat.testBit_two_pow]
  by_cases h : p = r <;> simp [h]

lemma bit_value (b p : ℕ) : readBit b p = if b.testBit p then 1 else 0 := by
  have h := Nat.testBit_zero (b >>> p)
  rw [Nat.testBit_shiftRight, Nat.add_zero] at h
  simp only [readBit, Nat.land_eq, Nat.shiftRight_eq', Nat.and_one_is_mod, h, decide_eq_true_eq]
  have := Nat.mod_lt (b >>> p) (by decide : 0 < 2)
  split <;> omega

lemma drive {w k p b i d : ℕ} {o : Cell} {S : Finset Cell} (h : Bool)
    (hw : w ≤ k+1 ∧ k ≤ w+1) (hb : board w k o S b)
    (hp : margin w (d+1) p = true) (hi : i ≤ 1) :
    let u := angle h b p i
    let x := hop (pitch k h) p u
    moveAnt S ⟨cell w k p - o, vec (!h) i⟩ = ⟨cell w k x - o, vec h u⟩ ∧
    margin w d x = true ∧ u ≤ 1 := by
  let u := angle h b p i
  have hu : u ≤ 1 := by
    unfold u angle
    rw [bit_value]
    cases h <;> interval_cases i <;> cases b.testBit p <;> decide
  obtain ⟨e,m⟩ := walk h hw hp hu
  refine ⟨?_,m,hu⟩
  have turn : (if cell w k p - o ∈ S then (-(vec (!h) i).2, (vec (!h) i).1)
      else ((vec (!h) i).2, -(vec (!h) i).1)) = vec h u := by
    simp only [hb p, u, angle, bit_value]
    cases h <;> interval_cases i <;> cases b.testBit p <;> decide
  let a := if cell w k p - o ∈ S then (-(vec (!h) i).2, (vec (!h) i).1)
      else ((vec (!h) i).2, -(vec (!h) i).1)
  change (⟨cell w k p - o + a,a⟩ : Ant) = ⟨cell w k (hop (pitch k h) p u) - o,vec h u⟩
  rw [show a = vec h u from turn,e,sub_add_eq_add_sub]

def Rep (w k : ℕ) (o : Cell) (h : Bool) (s : Configuration) (b p q i j : ℕ) :=
  board w k o s.black b ∧
  s.first = ⟨cell w k p - o, vec (!h) i⟩ ∧ s.second = ⟨cell w k q - o, vec (!h) j⟩ ∧
  i ≤ 1 ∧ j ≤ 1

abbrev Test := ℕ → ℕ → ℕ → ℕ → ℕ → Bool

def once (k : ℕ) (h : Bool) (f : Test) : Test := fun b p q i j =>
  let u := angle h b p i
  let v := angle h b q j
  f (flip (flip b p) q) (hop (pitch k h) p u) (hop (pitch k h) q v) u v

lemma advance {w k p q b i j d : ℕ} {o : Cell} {s : Configuration} {h : Bool}
    (hw : w ≤ k+1 ∧ k ≤ w+1) (hs : Rep w k o h s b p q i j)
    (hp : margin w (d+1) p = true) (hq : margin w (d+1) q = true) :
    let u := angle h b p i
    let v := angle h b q j
    let x := hop (pitch k h) p u
    let y := hop (pitch k h) q v
    Rep w k o (!h) (step s) (flip (flip b p) q) x y u v ∧
    margin w d x = true ∧ margin w d y = true := by
  obtain ⟨hb,ha,hc,hi,hj⟩ := hs
  obtain ⟨ea,ma,ia⟩ := drive h hw hb hp hi
  obtain ⟨ec,mc,ic⟩ := drive h hw hb hq hj
  simp only [Rep,step,ha,hc,Bool.not_not]
  exact ⟨⟨update q (update p hb),ea,ec,ia,ic⟩,ma,mc⟩

def pairs (k n : ℕ) (f : Test) : Test :=
  Nat.rec (motive := fun _ => Test) f
    (fun _ g b p q i j =>
      let u := Nat.xor i (Nat.land (Nat.shiftRight b p) 1)
      let v := Nat.xor j (Nat.land (Nat.shiftRight b q) 1)
      let s := Nat.xor (Nat.xor b (Nat.shiftLeft 1 p)) (Nat.shiftLeft 1 q)
      let x := Nat.sub (Nat.add p 1) (Nat.mul 2 u)
      let y := Nat.sub (Nat.add q 1) (Nat.mul 2 v)
      let a := Nat.xor (Nat.xor u 1) (Nat.land (Nat.shiftRight s x) 1)
      let c := Nat.xor (Nat.xor v 1) (Nat.land (Nat.shiftRight s y) 1)
      let t := Nat.xor (Nat.xor s (Nat.shiftLeft 1 x)) (Nat.shiftLeft 1 y)
      g t (Nat.sub (Nat.add x k) (Nat.mul (Nat.mul 2 k) a))
        (Nat.sub (Nat.add y k) (Nat.mul (Nat.mul 2 k) c)) a c) n

lemma pairs_ok {w k : ℕ} {o : Cell} (hw : w ≤ k+1 ∧ k ≤ w+1)
    (n : ℕ) (f : Test) (s : Configuration) (b p q i j : ℕ)
    (hs : Rep w k o true s b p q i j)
    (hp : margin w (2*n) p = true) (hq : margin w (2*n) q = true)
    (ht : pairs k n f b p q i j = true) :
    ∃ B P Q I J, Rep w k o true (step^[2*n] s) B P Q I J ∧ f B P Q I J = true := by
  induction n generalizing s b p q i j with
  | zero => exact ⟨b,p,q,i,j,hs,ht⟩
  | succ n ih =>
    rw [Nat.mul_succ] at hp hq ⊢
    obtain ⟨ha,pa,qa⟩ := advance hw hs hp hq
    obtain ⟨hb,pb,qb⟩ := advance hw ha pa qa
    rw [iterate_succ_apply,iterate_succ_apply]
    exact ih _ _ _ _ _ _ hb pb qb ht

/- A single margin check suffices for twelve moves. The remainder is
   checked separately so that an endpoint need not be padded in time. -/
def guardRun (w k n : ℕ) (f : Test) : Test := fun b p q i j =>
  margin w (2*n) p && margin w (2*n) q && pairs k n f b p q i j

def chunks (w k n : ℕ) (f : Test) : Test :=
  Nat.rec (motive := fun _ => Test) f (fun _ g => guardRun w k 6 g) n

lemma chunks_ok {w k : ℕ} {o : Cell} (hw : w ≤ k+1 ∧ k ≤ w+1)
    (n : ℕ) (f : Test) (s : Configuration) (b p q i j : ℕ)
    (hs : Rep w k o true s b p q i j) (ht : chunks w k n f b p q i j = true) :
    ∃ B P Q I J, Rep w k o true (step^[12*n] s) B P Q I J ∧ f B P Q I J = true := by
  induction n generalizing s b p q i j with
  | zero => exact ⟨b,p,q,i,j,hs,ht⟩
  | succ n ih =>
    change guardRun w k 6 (chunks w k n f) b p q i j = true at ht
    simp only [guardRun, Bool.and_eq_true] at ht
    obtain ⟨B,P,Q,I,J,hB,hf⟩ := pairs_ok hw 6 (chunks w k n f) s b p q i j hs
      ht.1.1 ht.1.2 ht.2
    rw [Nat.mul_succ,iterate_add_apply]
    exact ih _ B P Q I J hB hf

def exchange (s : Configuration) : Prop :=
  s.first = ⟨s.second.position - s.second.direction,-s.second.direction⟩

def finish (w k : ℕ) : Test := fun b p q i j =>
  margin w 1 p && margin w 1 q &&
    once k true (fun _ x y u v =>
      decide (cell w k x = cell w k y - vec true v ∧ vec true u = -vec true v)) b p q i j

def run (w k n : ℕ) : Test :=
  chunks w k (n/6) (guardRun w k (n%6) (finish w k))

lemma run_ok {w k : ℕ} {o : Cell} (hw : w ≤ k+1 ∧ k ≤ w+1)
    (n : ℕ) (s : Configuration) (b p q i j : ℕ)
    (hs : Rep w k o true s b p q i j) (ht : run w k n b p q i j = true) :
    exchange (step^[2*n+1] s) := by
  obtain ⟨B,P,Q,I,J,hB,hf⟩ := chunks_ok hw (n/6) (guardRun w k (n%6) (finish w k))
    s b p q i j hs ht
  simp only [guardRun,Bool.and_eq_true] at hf
  obtain ⟨b',p',q',i',j',hs',he⟩ := pairs_ok hw (n%6) (finish w k) _ B P Q I J hB
    hf.1.1 hf.1.2 hf.2
  simp only [finish, Bool.and_eq_true] at he
  obtain ⟨⟨_,ha,hc,_,_⟩,_,_⟩ := advance (d := 0) hw hs' he.1.1 he.1.2
  have eq := he.2
  simp only [once,decide_eq_true_eq] at eq
  rw [iterate_succ_apply',show 2*n = 2*(n%6)+12*(n/6) by omega,iterate_add_apply]
  simp only [exchange,ha,hc,Bool.not_not,eq.1,eq.2,sub_right_comm _ o]

/- A common path before the two trails intersect. Store 56 rows of 80
   bits in the shared certificates. Widen each row to the requested pitch
   before translating the two copies. -/
def spread (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, b => (b % 2^80) ||| (spread k n (b >>> 80) <<< k)

def slot (k p : ℕ) := p%80 + k*(p/80)

lemma spread_bit {k : ℕ} (_hk : 80 ≤ k) (n b r : ℕ) :
    (spread k n b).testBit r = true ↔
      ∃ p < 80*n, slot k p = r ∧ b.testBit p = true := by
  induction n generalizing b r with
  | zero => simp [spread]
  | succ n ih =>
    simp only [spread, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih, Nat.testBit_shiftRight]
    have small (p : ℕ) (h : p < 80) : slot k p = p := by
      simp [slot,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h]
    have large (p : ℕ) : slot k (80+p) = slot k p + k := by
      unfold slot
      rw [show (80+p)%80 = p%80 by omega,show (80+p)/80 = p/80+1 by omega,
        Nat.mul_add,Nat.mul_one,add_assoc]
    constructor
    · rintro (⟨a,c⟩|⟨a,p,t,u,v⟩)
      · exact ⟨r,by omega,small _ a,c⟩
      · exact ⟨80+p,by omega,by rw [large]; omega,v⟩
    · rintro ⟨p,hp,e,t⟩
      by_cases h : p < 80
      · rw [small p h] at e
        subst r
        exact Or.inl ⟨h,t⟩
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
        rw [large] at e
        exact Or.inr ⟨by omega,j,by omega,by omega,t⟩

def layer (k a b : ℕ) := spread k 56 b <<< a
def addr (k a p : ℕ) := a + slot k p

lemma layer_bit {k : ℕ} (hk : 80 ≤ k) (a b r : ℕ) :
    (layer k a b).testBit r = true ↔
      ∃ p < 4480, addr k a p = r ∧ b.testBit p = true := by
  simp only [layer,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,spread_bit hk,addr]
  constructor
  · rintro ⟨h,p,g,e,t⟩
    exact ⟨p,g,by omega,t⟩
  · rintro ⟨p,g,e,t⟩
    exact ⟨by omega,p,g,by omega,t⟩

lemma addr_inj {k a p q : ℕ} (hk : 80 ≤ k) (he : addr k a p = addr k a q) : p = q := by
  unfold addr slot at he
  have aux (r s : ℕ) (h : r/80 < s/80) : k*(r/80)+80 ≤ k*(s/80) := by
    have hh := Nat.mul_le_mul_left k h
    rw [Nat.mul_succ] at hh
    omega
  rcases lt_trichotomy (p/80) (q/80) with h|h|h
  · have := aux p q h
    omega
  · rw [h] at he
    omega
  · have := aux q p h
    omega

lemma layer_zero {k : ℕ} (hk : 80 ≤ k) (a : ℕ) : layer k a 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Bool.eq_iff_iff]
  simp [layer_bit hk]

lemma layer_read {k : ℕ} (hk : 80 ≤ k) (a b p : ℕ) (hp : p < 4480) :
    (layer k a b).testBit (addr k a p) = b.testBit p := by
  rw [Bool.eq_iff_iff,layer_bit hk]
  exact ⟨fun ⟨_,_,he,ht⟩ => addr_inj hk he ▸ ht,fun h => ⟨p,hp,rfl,h⟩⟩

lemma layer_flip {k : ℕ} (hk : 80 ≤ k) (a b p : ℕ) (hp : p < 4480) :
    layer k a (flip b p) = flip (layer k a b) (addr k a p) := by
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases h : addr k a p = r
  · subst r
    rw [layer_read hk _ _ _ hp]
    simp only [flip,Nat.xor_eq,Nat.shiftLeft_eq',Nat.testBit_xor,Nat.one_shiftLeft,
      Nat.testBit_two_pow,layer_read hk _ _ _ hp,decide_true]
  · rw [Bool.eq_iff_iff]
    simp only [flip,Nat.xor_eq,Nat.shiftLeft_eq',Nat.testBit_xor,Nat.one_shiftLeft,
      Nat.testBit_two_pow,h,decide_false,Bool.xor_false,layer_bit hk]
    apply exists_congr
    intro u
    apply and_congr_right
    intro _
    apply and_congr_right
    intro hu
    have ne : p ≠ u := by rintro rfl; contradiction
    simp [ne]

def fits (w k a : ℕ) : Prop :=
  w ≤ a ∧ (k < w → 56 ≤ a%w) ∧ a%w + 72 + (if w < k then 56 else 0) ≤ w

instance (w k a : ℕ) : Decidable (fits w k a) := by unfold fits; infer_instance

def room (p : ℕ) : Bool :=
  decide (p < 4480 ∧ 1 ≤ p/80 ∧ 1 ≤ p%80 ∧ p%80 ≤ 70)

set_option maxHeartbeats 1000000 in
lemma place {w k a p : ℕ} (hw : w ≤ k+1 ∧ k ≤ w+1) (ha : fits w k a)
    (hp : room p = true) : margin w 1 (addr k a p) = true := by
  simp only [room,decide_eq_true_eq] at hp
  unfold fits at ha
  have ha' := Nat.mod_add_div a w
  have hw' : 0 < w := by omega
  have X : w*(a/w+p/80)+1 ≤ addr k a p ∧ addr k a p + 1 < w*(a/w+p/80)+w := by
    rw [Nat.mul_add]
    unfold addr slot
    rcases lt_trichotomy k w with h|h|h
    · have e : k*(p/80) + p/80 = w*(p/80) := by
        rw [← Nat.succ_mul,show k.succ = w by omega]
      omega
    · rw [h]; omega
    · rw [if_pos h] at ha
      have e : k*(p/80) = w*(p/80) + p/80 := by
        rw [← Nat.succ_mul,show w.succ = k by omega]
      omega
  have e : addr k a p / w = a/w+p/80 :=
    Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega)
      (by rw [Nat.mul_comm,Nat.mul_add,Nat.mul_one]; omega)
  have hh := Nat.mod_add_div (addr k a p) w
  rw [e] at hh
  rw [bounds,e]
  refine ⟨by omega,by omega,?_⟩
  exact le_trans hp.2.1 (Nat.le_add_left _ _)

lemma addr_hop {k p i : ℕ} (a : ℕ) (h : Bool) (hp : room p = true) (hi : i ≤ 1) :
    addr k a (hop (pitch 80 h) p i) = hop (pitch k h) (addr k a p) i := by
  simp only [room,decide_eq_true_eq] at hp
  unfold addr slot
  cases h <;> interval_cases i <;>
    simp only [pitch,Bool.false_eq_true,↓reduceIte,hop,Nat.mul_zero,Nat.mul_one,
      Nat.sub_zero,Nat.add_eq,Nat.mul_eq,Nat.sub_eq]
  · rw [show (p+80)/80 = p/80+1 by omega,Nat.mul_add,Nat.mul_one]
    omega
  · have eq : k*((p+80-2*80)/80)+k = k*(p/80) := by
      rw [← Nat.mul_succ,show ((p+80-2*80)/80).succ = p/80 by omega]
    omega
  · rw [show (p+1)/80 = p/80 by omega]
    omega
  · rw [show (p+1-2)/80 = p/80 by omega]
    omega

def mark (v p : ℕ) := v ||| (1 <<< p)
def duo (k a c b : ℕ) := layer k a b ^^^ layer k c b

lemma duo_flip {k : ℕ} (hk : 80 ≤ k) (a c b p : ℕ) (hp : p < 4480) :
    duo k a c (flip b p) = flip (flip (duo k a c b) (addr k a p)) (addr k c p) := by
  unfold duo
  rw [layer_flip hk _ _ _ hp,layer_flip hk _ _ _ hp]
  simp only [flip,Nat.xor_eq, Nat.xor_assoc, Nat.xor_left_comm, Nat.xor_comm]

def apart (k a c v : ℕ) := layer k a v &&& layer k c v = 0

lemma apart_iff {k a c v : ℕ} : apart k a c v ↔
    ∀ r, (layer k a v).testBit r = true → (layer k c v).testBit r = false := by
  constructor
  · intro h r hr
    unfold apart at h
    have e := congrArg (fun b : ℕ => b.testBit r) h
    simpa [hr] using e
  · intro h
    apply Nat.eq_of_testBit_eq
    intro r
    cases e : (layer k a v).testBit r
    · simp [e]
    · simp [e,h r e]

def covers (v b : ℕ) := ∀ r, b.testBit r = true → v.testBit r = true

lemma lift_covers {k v b : ℕ} (hk : 80 ≤ k) (a : ℕ) (hv : covers v b) :
    covers (layer k a v) (layer k a b) := by
  intro r
  rw [layer_bit hk,layer_bit hk]
  exact fun ⟨p,h,e,t⟩ => ⟨p,h,e,hv p t⟩

lemma mark_old (v p : ℕ) : covers (mark v p) v := by
  intro r h
  simp [mark,h]

lemma mark_new (v p : ℕ) : (mark v p).testBit p = true := by
  simp [mark,Nat.one_shiftLeft]

lemma duo_angle {k a c v b p : ℕ} (hk : 80 ≤ k) (hv : covers v b)
    (hp : p < 4480) (hd : apart k a c (mark v p)) (h : Bool) (i : ℕ) :
    angle h (duo k a c b) (addr k a p) i = angle h b p i ∧
    angle h (duo k a c b) (addr k c p) i = angle h b p i := by
  have sub : covers (mark v p) b := fun r t => mark_old v p r (hv r t)
  have ha (u : ℕ) : (layer k u (mark v p)).testBit (addr k u p) = true := by
    rw [layer_read hk _ _ _ hp,mark_new]
  have left : (layer k c b).testBit (addr k a p) = false := by
    apply Bool.eq_false_iff.mpr
    intro e
    have E := lift_covers hk c sub _ e
    rw [apart_iff.mp hd _ (ha a)] at E
    contradiction
  have right : (layer k a b).testBit (addr k c p) = false := by
    apply Bool.eq_false_iff.mpr
    intro e
    have E := ha c
    rw [apart_iff.mp hd _ (lift_covers hk a sub _ e)] at E
    contradiction
  simp only [angle, bit_value, duo, Nat.testBit_xor,left,right,layer_read hk _ _ _ hp,
    Bool.xor_false,Bool.false_xor,and_self]

def start (w k p q : ℕ) := initial (0,0) (cell w k q - cell w k p)

lemma beginAt (w k p q : ℕ) : Rep w k (cell w k p) true (start w k p q) 0 p q 0 0 := by
  refine ⟨?_,?_,rfl,by decide,by decide⟩
  · intro r
    simp [start,initial]
  · rw [sub_self]
    rfl

def Joint (n : ℕ) (h : Bool) (v b p i : ℕ) :=
  covers v b ∧ i ≤ 1 ∧
  ∀ w k a c, 80 ≤ k → w ≤ k+1 ∧ k ≤ w+1 → fits w k a → fits w k c → apart k a c v →
    Rep w k (cell w k (addr k a 2040)) h
      (step^[n] (start w k (addr k a 2040) (addr k c 2040)))
      (duo k a c b) (addr k a p) (addr k c p) i i

lemma seed : Joint 0 true 0 0 2040 0 := by
  refine ⟨fun _ e => e,by decide,?_⟩
  intro w k a c hk _ _ _ _
  simp only [duo,layer_zero hk,Nat.zero_xor,iterate_zero_apply]
  exact beginAt _ _ _ _

lemma together {n v b p i : ℕ} {h : Bool} (hs : Joint n h v b p i)
    (hr : room p = true) :
    Joint (n+1) (!h) (mark v p) (flip b p) (hop (pitch 80 h) p (angle h b p i))
      (angle h b p i) := by
  obtain ⟨hv,hi,hs⟩ := hs
  have hp : p < 4480 := (of_decide_eq_true (show decide
      (p < 4480 ∧ 1 ≤ p/80 ∧ 1 ≤ p%80 ∧ p%80 ≤ 70) = true from hr)).1
  have hu : angle h b p i ≤ 1 := by
    unfold angle
    rw [bit_value]
    cases h <;> interval_cases i <;> cases b.testBit p <;> decide
  refine ⟨?_,hu,?_⟩
  · intro r t
    by_cases e : p = r
    · subst r; exact mark_new _ _
    · simp [flip,Nat.one_shiftLeft,e] at t
      exact mark_old _ _ _ (hv r t)
  intro w k a c hk hw ha hc hd
  have old : apart k a c v := by
    apply apart_iff.mpr
    intro r e
    apply Bool.eq_false_iff.mpr
    intro t
    have E := lift_covers hk c (mark_old v p) r t
    rw [apart_iff.mp hd r (lift_covers hk a (mark_old v p) r e)] at E
    contradiction
  obtain ⟨ua,uc⟩ := duo_angle hk hv hp hd h i
  have A := (advance (d := 0) hw (hs w k a c hk hw ha hc old)
    (place hw ha hr) (place hw hc hr)).1
  rw [ua,uc] at A
  rw [iterate_succ_apply',duo_flip hk _ _ _ _ hp,addr_hop a h hr hu,addr_hop c h hr hu]
  exact A

abbrev Trail := ℕ → ℕ → ℕ → ℕ → Bool

def single (h : Bool) (f : Trail) : Trail := fun v b p i =>
  let u := angle h b p i
  room p && f (mark v p) (flip b p) (hop (pitch 80 h) p u) u

def tracePath (m : ℕ) (f : Trail) : Trail :=
  Nat.rec (motive := fun _ => Trail) f (fun _ g => single true (single false g)) m

lemma replay (m n v b p i : ℕ) (f : Trail) (hs : Joint (2*n) true v b p i)
    (ht : tracePath m f v b p i = true) :
    ∃ V B P I, Joint (2*(n+m)) true V B P I ∧ f V B P I = true := by
  induction m generalizing n v b p i with
  | zero => exact ⟨v,b,p,i,hs,ht⟩
  | succ m ih =>
    change single true (single false (tracePath m f)) v b p i = true at ht
    simp only [single,Bool.and_eq_true] at ht
    have hh := together (together hs ht.1) ht.2.1
    rw [show n+m.succ = n+1+m by omega]
    rw [show 2*n+1+1 = 2*(n+1) by omega] at hh
    exact ih (n+1) _ _ _ _ hh ht.2.2

structure Stamp where
  n : ℕ
  seen : ℕ
  bits : ℕ
  pos : ℕ
  dir : ℕ

def Ready (r : Stamp) := Joint (2*r.n) true r.seen r.bits r.pos r.dir

def follow (r t : Stamp) : Bool :=
  decide (r.n ≤ t.n) && tracePath (t.n-r.n)
    (fun v b p i => decide (v = t.seen ∧ b = t.bits ∧ p = t.pos ∧ i = t.dir))
    r.seen r.bits r.pos r.dir

lemma extend {r : Stamp} (hr : Ready r) (t : Stamp) (h : follow r t = true) : Ready t := by
  simp only [follow,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨V,B,P,I,hh,hf⟩ := replay _ _ _ _ _ _ _ hr h.2
  obtain ⟨hv,hb,hp,hi⟩ := of_decide_eq_true hf
  rw [hv,hb,hp,hi] at hh
  rw [Nat.add_sub_of_le h.1] at hh
  exact hh

/- A certificate may be split at any twelve-step boundary. Each link
   compares all five state components, including every board bit. -/
def Good (w k n b p q i j : ℕ) : Prop :=
  ∀ o s, Rep w k o true s b p q i j → exchange (step^[2*n+1] s)

lemma lastPart (w k n b p q i j : ℕ)
    (h : (decide (w ≤ k+1 ∧ k ≤ w+1) && run w k n b p q i j) = true) :
    Good w k n b p q i j := by
  intro o s hs
  rw [Bool.and_eq_true] at h
  obtain ⟨hw,ht⟩ := h
  exact run_ok (of_decide_eq_true hw) _ _ _ _ _ _ _ hs ht

def cut (w k m b p q i j B P Q I J : ℕ) : Bool :=
  decide (w ≤ k+1 ∧ k ≤ w+1) &&
    chunks w k m (fun r x y u v => decide (r = B ∧ x = P ∧ y = Q ∧ u = I ∧ v = J)) b p q i j

lemma link {w k n B P Q I J : ℕ} (m b p q i j : ℕ)
    (tail : Good w k n B P Q I J) (h : cut w k m b p q i j B P Q I J = true) :
    Good w k (n+6*m) b p q i j := by
  intro o s hs
  simp only [cut, Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨r,x,y,u,v,ht,he⟩ := chunks_ok h.1 m _ s b p q i j hs h.2
  obtain ⟨er,ex,ey,eu,ev⟩ := of_decide_eq_true he
  rw [er,ex,ey,eu,ev] at ht
  rw [show 2*(n+6*m)+1 = 2*n+1+12*m by omega,iterate_add_apply]
  exact tail o _ ht

def offset (i : ℕ) : Cell := (↑(2*(i/45)+1), (↑(2*(i%45)) : ℤ)-44)

def Hit (i : ℕ) := ∃ m : ℕ, m ≤ 70347 ∧ exchange (step^[m] (initial (0,0) (offset i)))

def verify (z w k a c n : ℕ) (r : Stamp) : Bool :=
  decide (80 ≤ k ∧ w ≤ k+1 ∧ k ≤ w+1 ∧ fits w k a ∧ fits w k c ∧
    cell w k (addr k c 2040) - cell w k (addr k a 2040) = offset z ∧
    layer k a r.seen &&& layer k c r.seen = 0 ∧ 2*n+1+2*r.n ≤ 70347)

lemma certify {r : Stamp} (hr : Ready r) (z w k a c n : ℕ)
    (h : verify z w k a c n r = true)
    (hg : Good w k n (duo k a c r.bits) (addr k a r.pos) (addr k c r.pos) r.dir r.dir) :
    Hit z := by
  unfold verify at h
  obtain ⟨hk,hw,hw',ha,hc,he,hd,hn⟩ := of_decide_eq_true h
  have hs := hr.2.2 w k a c hk ⟨hw,hw'⟩ ha hc hd
  refine ⟨_,hn,?_⟩
  rw [iterate_add_apply,← he]
  exact hg _ _ hs

def Covered (mask : ℕ) := ∀ i : ℕ, mask.testBit i = true → Hit i

lemma one {i : ℕ} (h : Hit i) : Covered (1 <<< i) := by
  intro j hj
  simp only [Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at hj
  exact hj ▸ h

lemma union {a b : ℕ} (ha : Covered a) (hb : Covered b) : Covered (a ||| b) := by
  intro i e
  rw [Nat.testBit_or,Bool.or_eq_true] at e
  exact e.elim (ha i) (hb i)

def trial (r : Stamp) (z w k a c n : ℕ) : Bool :=
  verify z w k a c n r &&
    run w k n (duo k a c r.bits) (addr k a r.pos) (addr k c r.pos) r.dir r.dir

lemma check {r : Stamp} (hr : Ready r) (z w k a c n : ℕ)
    (h : trial r z w k a c n = true) : Hit z := by
  simp only [trial,Bool.and_eq_true] at h
  apply certify hr z w k a c n h.1
  intro o s hs
  have hv := h.1
  unfold verify at hv
  obtain ⟨_,hw,hw',_⟩ := of_decide_eq_true hv
  exact run_ok ⟨hw,hw'⟩ _ _ _ _ _ _ _ hs h.2

/- Between blocks on long narrow trails, many bytes of the board are
   zero. Each 16-bit record supplies a shift and a byte for the low end. -/
def unpack (n code : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ f t => Nat.lor (Nat.shiftLeft (f (Nat.shiftRight t 16))
      (Nat.land (Nat.shiftRight t 8) 255)) (Nat.land t 255)) n code

-- Shared single-ant checkpoints at multiples of 200 moves.
def s0 : Stamp := ⟨0,0,0,2040,0⟩
lemma r0 : Ready s0 := seed

def s200 : Stamp :=
  ⟨100,
   0x3c0000000000000000007e000000000000000000ff000000000000000000ff000000000000000000fe000000000000000001fe000000000000000001fe000000000000000000ff00000000000000000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x3c0000000000000000004200000000000000000087000000000000000000ff00000000000000000096000000000000000001a2000000000000000001dc0000000000000000008700000000000000000078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   1876, 0⟩
set_option maxHeartbeats 1000000 in
lemma r200 : Ready s200 := extend r0 s200 (by decide +kernel)

def s400 : Stamp :=
  ⟨200,
   0xc3000000000000000001c7800000000000000003ffc00000000000000003ffc00000000000000001ff000000000000000001ff000000000000000000fe000000000000000001fe000000000000000001ff000000000000000007ff800000000000000007ff800000000000000003c70000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc300000000000000000184800000000000000002c1c000000000000000023f400000000000000001e000000000000000000123000000000000000000ca0000000000000000019200000000000000000009000000000000000005f880000000000000000706800000000000000002430000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2044, 1⟩
set_option maxHeartbeats 1000000 in
lemma r400 : Ready s400 := extend r200 s400 (by decide +kernel)

def s600 : Stamp :=
  ⟨300,
   0x3000000000000000000070000000000000000000fc300000000000000000fc7800000000000000007ffc0000000000000001fffc0000000000000001fff00000000000000001fff00000000000000001fff00000000000000000fff000000000000000007ff000000000000000007ff800000000000000007ff800000000000000003c70000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x3000000000000000000060000000000000000000b430000000000000000090480000000000000000541c000000000000000142f40000000000000001c10000000000000000010d600000000000000001019000000000000000009c90000000000000000060c000000000000000005e080000000000000000706800000000000000002430000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2366, 0⟩
set_option maxHeartbeats 1000000 in
lemma r600 : Ready s600 := extend r400 s600 (by decide +kernel)

def s800 : Stamp :=
  ⟨400,
   0x180000000000000000033cc00000000000000007fde0000000000000000ff7f0000000000000000ffff00000000000000007ffc0000000000000001fffc0000000000000001fff80000000000000001fff00000000000000001fff00000000000000000fff000000000000000007ff000000000000000007ff800000000000000007ff800000000000000003c70000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x1800000000000000000324c00000000000000007c920000000000000000b8470000000000000000f8fd00000000000000004380000000000000000168fc0000000000000001c42800000000000000010d000000000000000001019000000000000000009f90000000000000000060c000000000000000005e080000000000000000706800000000000000002430000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2198, 0⟩
set_option maxHeartbeats 1000000 in
lemma r800 : Ready s800 := extend r600 s800 (by decide +kernel)

def s1000 : Stamp :=
  ⟨500,
   0x180000000000000000033cc0000000000000007ffde0000000000000007ff7f0000000000000007ffff000000000000000ffffc000000000000000ffffc000000000000000ffff8000000000000000ffff0000000000000000ffff0000000000000000ffff00000000000000007fff000000000000000037ff800000000000000007ff800000000000000003c70000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x1800000000000000000324c0000000000000005bc9200000000000000073847000000000000000478fd0000000000000009b38000000000000000086e3c000000000000000881f80000000000000009c6500000000000000008b99000000000000000081f900000000000000004e0c000000000000000035e080000000000000000706800000000000000002430000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2528, 1⟩
set_option maxHeartbeats 1000000 in
lemma r1000 : Ready s1000 := extend r800 s1000 (by decide +kernel)

def s1200 : Stamp :=
  ⟨600,
   0x3cc000000000000000007ff80000000000000000fffcc000000000000000fffde0000000000000007ff7f0000000000000007ffff000000000000000ffffc000000000000000ffffc000000000000000ffff8000000000000000ffff0000000000000000ffff0000000000000000ffff80000000000000007fff800000000000000037ff800000000000000007ff800000000000000003c70000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x3cc000000000000000004ff800000000000000008cf4c00000000000000084d9200000000000000047947000000000000000435fd000000000000000981c000000000000000086c7c00000000000000088a780000000000000009c9300000000000000008bf5000000000000000081fb80000000000000004e0d800000000000000035e080000000000000000706800000000000000002430000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   1876, 1⟩
set_option maxHeartbeats 1000000 in
lemma r1200 : Ready s1200 := extend r1000 s1200 (by decide +kernel)

def s1400 : Stamp :=
  ⟨700,
   0xc0000000000000000001c0000000000000000003fcc00000000000000003fff8000000000000000ffffcc00000000000000ffffde000000000000007fff7f000000000000007fffff000000000000007ffffc000000000000000ffffc000000000000000ffff8000000000000000ffff0000000000000000ffff0000000000000000ffff80000000000000007fff800000000000000037ff800000000000000007ff800000000000000003cf0000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc00000000000000000018000000000000000000294c00000000000000000c7f800000000000000086cf4c00000000000000944d9200000000000000207947000000000000003835fd000000000000007181c000000000000000046c7c00000000000000048a78000000000000000ac930000000000000000c3f50000000000000000a6f8800000000000000050fe80000000000000003409800000000000000007128000000000000000024f0000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2694, 0⟩
set_option maxHeartbeats 1000000 in
lemma r1400 : Ready s1400 := extend r1200 s1400 (by decide +kernel)

def s1600 : Stamp :=
  ⟨800,
   0x67e00000000000000000fff3c000000000000001ffffe000000000000001ffdff000000000000001fffff000000000000001ffffcc00000000000000ffffde000000000000007fff7f000000000000007fffff000000000000007ffffc000000000000000ffffc000000000000000ffff8000000000000000ffff0000000000000000ffff0000000000000000ffff80000000000000007fff800000000000000037ff800000000000000007ff800000000000000003cf0000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x67e00000000000000000f813c000000000000001603c2000000000000001095070000000000000010760500000000000000106034c00000000000000944d9200000000000000207947000000000000003835fd000000000000007181c000000000000000046c7c00000000000000048a78000000000000000ac930000000000000000c3f50000000000000000a6f8800000000000000050fe80000000000000003409800000000000000007128000000000000000024f0000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2678, 1⟩
set_option maxHeartbeats 1000000 in
lemma r1600 : Ready s1600 := extend r1400 s1600 (by decide +kernel)

def s1800 : Stamp :=
  ⟨900,
   0xc300000000000000067fe7800000000000000fffffc00000000000001fffffc00000000000001ffdff000000000000001fffff000000000000001ffffec00000000000000ffffde000000000000007fffff000000000000007fffff000000000000007ffffe000000000000000ffffc000000000000000ffff8000000000000000ffff0000000000000000ffff0000000000000000ffff80000000000000007fff800000000000000037ff800000000000000007ff800000000000000003cf0000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc300000000000000067fe4800000000000000f80c1c00000000000001602b3400000000000001095a80000000000000010750f00000000000000106aeac0000000000000094f392000000000000002048c7000000000000003834ff0000000000000071818200000000000000046f7c00000000000000048a78000000000000000ac9f0000000000000000c3f50000000000000000a6f8800000000000000050fe80000000000000003409800000000000000007128000000000000000024f0000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2358, 0⟩
set_option maxHeartbeats 1000000 in
lemma r1800 : Ready s1800 := extend r1600 s1800 (by decide +kernel)

def s2000 : Stamp :=
  ⟨1000,
   0xc300000000000000067fe7800000000000000fffffc00000000000001fffffc00000000000001ffdff000000000000001fffff000000000000001ffffec00000000000000ffffde000000000000007fffff000000000000007fffff000000000000007ffffe00000000000001fffffc00000000000001fffff800000000000000fffff0000000000000007ffff000000000000001fffff800000000000001fffff800000000000000f37ff800000000000000607ff800000000000000003cf0000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc300000000000000067fe4800000000000000f80c1c00000000000001602b3400000000000001095a80000000000000010750f00000000000000106aeac0000000000000094f392000000000000002048c70000000000000038343f000000000000001c0d82000000000000017332bc00000000000001f211b80000000000000084b370000000000000000c0f50000000000000014c6f8800000000000001c10fe80000000000000093409800000000000000607128000000000000000024f0000000000000000018600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2052, 1⟩
set_option maxHeartbeats 1000000 in
lemma r2000 : Ready s2000 := extend r1800 s2000 (by decide +kernel)

def s2200 : Stamp :=
  ⟨1100,
   0xc300000000000000067fe7800000000000000fffffc00000000000001fffffc00000000000001ffdff000000000000001fffff000000000000001ffffec00000000000000ffffde000000000000007fffff000000000000007fffff000000000000007ffffe00000000000001fffffc0000000000000dfffff80000000000000ffffff000000000000007fffff000000000000003fffff800000000000001fffff800000000000001fb7ff800000000000003fc7ff800000000000003fc3cf000000000000001f8186000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc300000000000000067fe4800000000000000f80c1c00000000000001602b3400000000000001095a80000000000000010750f00000000000000106aeac0000000000000094f392000000000000002048c70000000000000038343f000000000000001c0d82000000000000017332bc0000000000000c1211b80000000000000facb37000000000000004a40f5000000000000003ac6f8800000000000001010fe80000000000000123409800000000000003cc712800000000000003b424f00000000000000108186000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2218, 0⟩
set_option maxHeartbeats 1000000 in
lemma r2200 : Ready s2200 := extend r2000 s2200 (by decide +kernel)

def s2400 : Stamp :=
  ⟨1200,
   0x3000c300000000000000777fe780000000000000ffffffc0000000000000ffffffc0000000000000fffdff00000000000000ffffff00000000000000fffffec0000000000000fffffde00000000000007ffffff00000000000007ffffff0000000000000ffffffe0000000000000ffffffc0000000000000ffffff80000000000000ffffff000000000000007fffff000000000000003fffff800000000000001fffff800000000000001fb7ff800000000000003fc7ff800000000000003fc3cf000000000000001f8186000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x3000c300000000000000657fe480000000000000b5c0c1c00000000000008842b3400000000000008695a80000000000000080750f00000000000000806aeac00000000000009a4f392000000000000040048c700000000000004d8343f000000000000086c0d82000000000000087332bc000000000000089211b800000000000009acb37000000000000004a40f5000000000000003ac6f8800000000000001010fe80000000000000123409800000000000003cc712800000000000003b424f00000000000000108186000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   3172, 0⟩
set_option maxHeartbeats 1000000 in
lemma r2400 : Ready s2400 := extend r2200 s2400 (by decide +kernel)

def s2600 : Stamp :=
  ⟨1300,
   0x180000000000000000033c0c30000000000000077ffe780000000000000ffffffc0000000000000ffffffc0000000000000ffffff00000000000000ffffff00000000000000fffffec0000000000000ffffffe00000000000007ffffff00000000000007ffffff0000000000000ffffffe0000000000000ffffffc0000000000000ffffff80000000000000ffffff000000000000007fffff000000000000003fffff800000000000001fffff800000000000001fb7ff800000000000003fc7ff800000000000003fc3cf000000000000001f8186000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x180000000000000000033c0c3000000000000006580e480000000000000b57f41c00000000000008b4003400000000000008693a8000000000000008075a300000000000000806b06c00000000000009a4f97a00000000000004005c8f00000000000004d83d9f000000000000086c0d82000000000000087332bc000000000000089211b800000000000009acb37000000000000004a40f5000000000000003ac6f8800000000000001010fe80000000000000123409800000000000003cc712800000000000003b424f00000000000000108186000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2686, 1⟩
set_option maxHeartbeats 1000000 in
lemma r2600 : Ready s2600 := extend r2400 s2600 (by decide +kernel)

def s2800 : Stamp :=
  ⟨1400,
   0x300000000000000001fff80000000000000033fffb0000000000000077ffef80000000000000ffffffc0000000000000ffffffc0000000000000ffffff00000000000000ffffff00000000000000fffffec0000000000000ffffffe00000000000007ffffff00000000000007ffffff0000000000000ffffffe0000000000000ffffffc0000000000000ffffff80000000000000ffffff000000000000007fffff000000000000003fffff800000000000001fffff800000000000001fb7ff800000000000003fc7ff800000000000003fc3cf000000000000001f8186000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x300000000000000001ffc8000000000000003383130000000000000065030280000000000000b4c04bc00000000000008ad8d7400000000000008665a4000000000000008019b700000000000000806b2ec00000000000009a49bfa00000000000004005dcf00000000000004d83d5f000000000000086c0e82000000000000087334bc000000000000089211b800000000000009acb37000000000000004a40f5000000000000003ac6f8800000000000001010fe80000000000000123409800000000000003cc712800000000000003b424f00000000000000108186000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2202, 1⟩
set_option maxHeartbeats 1000000 in
lemma r2800 : Ready s2800 := extend r2600 s2800 (by decide +kernel)

def s3000 : Stamp :=
  ⟨1500,
   0x300000000000000001fff80000000000000033fffb0000000000000077ffef80000000000000ffffffc0000000000000ffffffc0000000000000ffffff00000000000000ffffff00000000000000fffffec0000000000000ffffffe00000000000007ffffff00000000000007ffffff0000000000000ffffffe0000000000000ffffffc0000000000000ffffffc0000000000000ffffffe00000000000007fffff600000000000003fffff800000000000001fffff800000000000001fb7ff800000000000003fc7ff800000000000003fc3cf000000000000001f8186000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x300000000000000001ffc8000000000000003383130000000000000065030280000000000000b4c04bc00000000000008ade17400000000000008666c4000000000000008017570000000000000080644ec00000000000009a4a7fa0000000000000400224f00000000000004d9335f000000000000086dd27200000000000008738aec000000000000089274e400000000000009acbf0e00000000000004a40f5600000000000003ac6f8800000000000001010fe80000000000000123409800000000000003cc712800000000000003b424f00000000000000108186000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2034, 1⟩
set_option maxHeartbeats 1000000 in
lemma r3000 : Ready s3000 := extend r2800 s3000 (by decide +kernel)

def s3200 : Stamp :=
  ⟨1600,
   0x300000000000000001fff80000000000000033fffb0000000000000077ffef80000000000000ffffffc0000000000000ffffffc0000000000000ffffff00000000000000ffffff00000000000000fffffec0000000000000ffffffe00000000000007ffffff00000000000007ffffff0000000000000ffffffe0000000000000ffffffc0000000000000ffffffc0000000000000ffffffe00000000000007fffffe00000000000003fffff800000000000001fffffc00000000000001fb7ffc00000000000003fc7ffc00000000000003fc3ffe00000000000001f81ffe00000000000000f007dc00000000000000000618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x300000000000000001ffc8000000000000003383130000000000000065030280000000000000b4c04bc00000000000008ade17400000000000008666c4000000000000008017570000000000000080644ec00000000000009a4a7fa0000000000000400224f00000000000004d9335f000000000000086dd27200000000000008738aec000000000000089274e400000000000009acbf0e00000000000004a4094200000000000003ac669000000000000001010b1c00000000000001234cc400000000000003cc7fc400000000000003b426320000000000000108167a00000000000000f003cc00000000000000000618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   1558, 1⟩
set_option maxHeartbeats 1000000 in
lemma r3200 : Ready s3200 := extend r3000 s3200 (by decide +kernel)

def s3400 : Stamp :=
  ⟨1700,
   0x300000000000000001fff80000000000000033fffb0000000000000077ffef80000000000000ffffffc0000000000000ffffffc0000000000000ffffff00000000000000ffffff00000000000000fffffec0000000000000ffffffe00000000000007ffffff00000000000007ffffff0000000000000ffffffe0000000000000ffffffc0000000000000ffffffc0000000000000ffffffe00000000000007fffffe00000000000003fffff800000000000001fffffc00000000000001fb7ffc00000000000003fc7ffc00000000000003fc3ffe00000000000001f81ffe00000000000000f007dc00000000000000000618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x300000000000000001ffc8000000000000003383130000000000000065030280000000000000b4c34bc00000000000008ade1740000000000000866b4400000000000000801e9700000000000000806e8ec00000000000009a4cbfa0000000000000402a44f00000000000004dbc15f000000000000086d00720000000000000873f4ec0000000000000892d8e400000000000009acdf0e00000000000004a4414200000000000003ac82900000000000000101125c00000000000001234b2400000000000003cc7ca400000000000003b425f2000000000000010815ba00000000000000f0024c00000000000000000618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2204, 1⟩
set_option maxHeartbeats 1000000 in
lemma r3400 : Ready s3400 := extend r3200 s3400 (by decide +kernel)

def s3600 : Stamp :=
  ⟨1800,
   0x300000000000000001fff80000000000000033fffb0000000000000077ffef80000000000000ffffffc0000000000000ffffffc0000000000000ffffff00000000000000ffffff00000000000000fffffec0000000000000ffffffe00000000000007ffffff00000000000007ffffff0000000000000ffffffe0000000000000ffffffc0000000000000ffffffc0000000000000ffffffe00000000000007fffffe00000000000003fffff800000000000001fffffc00000000000001fffffc00000000000003fffffc00000000000003fffffe00000000000001ff9ffe00000000000000f007dc00000000000000000618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x300000000000000001ffc8000000000000003383130000000000000065030280000000000000b4c34bc00000000000008ade1740000000000000866b4400000000000000801e9700000000000000806e8ec00000000000009a4cbfa0000000000000402a44f00000000000004dbc15f000000000000086d00720000000000000873f4ec0000000000000886e8e4000000000000099ace0e000000000000049200420000000000000372129000000000000000a7325c00000000000000d00b2400000000000003013ca400000000000003ad65f2000000000000010395ba00000000000000f0024c00000000000000000618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2054, 0⟩
set_option maxHeartbeats 1000000 in
lemma r3600 : Ready s3600 := extend r3400 s3600 (by decide +kernel)

def s3800 : Stamp :=
  ⟨1900,
   0x300000000000000001fff80000000000000033fffb0000000000000077ffef80000000000000ffffffc0000000000000ffffffc0000000000000ffffff00000000000000ffffff00000000000000fffffec0000000000000ffffffe00000000000007ffffff00000000000007ffffff0000000000000ffffffe0000000000000ffffffc0000000000000ffffffc0000000000000ffffffe00000000000007fffffe0000000000001ffffff80000000000001ffffffc0000000000001ffffffc0000000000001ffffffc0000000000001ffffffe0000000000001fff9ffe0000000000000ff007dc00000000000006000618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x300000000000000001ffc8000000000000003383130000000000000065030280000000000000b4c34bc00000000000008ade1740000000000000866b4400000000000000801e9700000000000000806e8ec00000000000009a4cbfa00000000000004c2a44f00000000000005fbc15f0000000000000bcd00720000000000000bd3f4ec00000000000009a6e8e40000000000000f9ace0e00000000000000120042000000000000103212900000000000001c47325c00000000000013780b2400000000000010c93ca4000000000000110d65f2000000000000106395ba00000000000009f0024c00000000000006000618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2056, 0⟩
set_option maxHeartbeats 1000000 in
lemma r3800 : Ready s3800 := extend r3600 s3800 (by decide +kernel)

def s4000 : Stamp :=
  ⟨2000,
   0xc0003000000000000001d9fff800000000000003fbfffb00000000000003ffffef80000000000001ffffffc0000000000000ffffffc0000000000000ffffff00000000000000ffffff00000000000000fffffec0000000000000ffffffe0000000000003fffffff0000000000003fffffff0000000000001ffffffe0000000000000ffffffc0000000000000ffffffc0000000000001ffffffe0000000000003ffffffe0000000000003ffffff80000000000001ffffffc0000000000001ffffffc0000000000001ffffffc0000000000001ffffffe0000000000001fff9ffe0000000000000ff007dc00000000000006000618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc000300000000000000199ffc800000000000002cb8313000000000000024903028000000000000140c34bc000000000000062de1740000000000000466b4400000000000000401e9700000000000000406e8ec00000000000005a4cbfa0000000000002cc2a44f00000000000039fbc15f00000000000013cd00720000000000000713f4ec00000000000005a6e8e4000000000000143ace0e0000000000003d520042000000000000379212900000000000001407325c00000000000019780b2400000000000016093ca4000000000000110d65f2000000000000106395ba00000000000009f0024c00000000000006000618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   3176, 1⟩
set_option maxHeartbeats 1000000 in
lemma r4000 : Ready s4000 := extend r3800 s4000 (by decide +kernel)

def s4200 : Stamp :=
  ⟨2100,
   0xcc003000000000000001ddfff800000000000003fffffb00000000000003ffffef80000000000001ffffffc0000000000000ffffffc0000000000000ffffff00000000000000ffffff00000000000000fffffec0000000000000ffffffe0000000000003fffffff0000000000003fffffff0000000000001ffffffe0000000000000ffffffc0000000000000ffffffc0000000000001ffffffe0000000000003ffffffe0000000000003ffffff80000000000001ffffffc0000000000001ffffffc0000000000001ffffffc0000000000001ffffffe0000000000001fff9ffe0000000000000ff00fdc00000000000006000618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcc00300000000000000199ffc800000000000002cd8313000000000000024b83028000000000000159434bc000000000000060527740000000000000450b440000000000000040fa7f00000000000000407956c00000000000005a4a6ba0000000000002cc2bc8f00000000000039fa419f00000000000013cd00b20000000000000713f56c00000000000005a6e874000000000000143acf1e0000000000003d5202c2000000000000379214900000000000001407345c00000000000019785b24000000000000160972a4000000000000110d65f2000000000000106395ba00000000000009f00e4c00000000000006000618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   1724, 1⟩
set_option maxHeartbeats 1000000 in
lemma r4200 : Ready s4200 := extend r4000 s4200 (by decide +kernel)

def s4400 : Stamp :=
  ⟨2200,
   0xcc003000000000000001ddfff800000000000003fffffb00000000000003ffffef80000000000001ffffffc0000000000000ffffffc0000000000000ffffff00000000000000ffffff00000000000000fffffec0000000000000ffffffe0000000000003fffffff0000000000003fffffff0000000000001ffffffe0000000000000ffffffc0000000000000ffffffc0000000000001ffffffe0000000000003ffffffe0000000000003ffffff80000000000001ffffffc0000000000001ffffffc0000000000001ffffffc0000000000001ffffffe0000000000001ffffffe0000000000000fffffdc0000000000000607fe180000000000000003f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcc00300000000000000199ffc800000000000002cd8313000000000000024b83028000000000000159434bc000000000000060527740000000000000450b440000000000000040fa7f00000000000000407956c00000000000005a4a6ba0000000000002cc2bc8f00000000000039fa419f00000000000013cd00b20000000000000713f56c00000000000005a68874000000000000143ac31e0000000000003d52b0c20000000000003790409000000000000014055a5c0000000000001978c724000000000000160982a4000000000000116199f2000000000000109801ba0000000000000860064c00000000000006040e180000000000000003f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   1576, 0⟩
set_option maxHeartbeats 1000000 in
lemma r4400 : Ready s4400 := extend r4200 s4400 (by decide +kernel)

def s4600 : Stamp :=
  ⟨2300,
   0xcc003000000000000001ddfff800000000000003fffffb00000000000003ffffef80000000000001ffffffc0000000000000ffffffc0000000000000ffffff00000000000000ffffff00000000000000fffffec0000000000000ffffffe0000000000003fffffff0000000000003fffffff0000000000001ffffffe0000000000000ffffffc0000000000000ffffffc0000000000001ffffffe0000000000003ffffffe0000000000003ffffff80000000000001ffffffc0000000000001ffffffc0000000000001ffffffc0000000000001ffffffe0000000000001ffffffe0000000000000fffffdc00000000000006fffe1800000000000007fff80000000000000007fff80000000000000003ff0000000000000000019e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcc00300000000000000199ffc800000000000002cd8313000000000000024b83028000000000000159434bc000000000000060527740000000000000450b440000000000000040fa7f00000000000000407956c00000000000005a4a6ba0000000000002cc2bc8f00000000000039fa419f00000000000013cd00b20000000000000713f56c00000000000005a68874000000000000143ac31e0000000000003d52b0c20000000000003790409000000000000014055a5c0000000000001978c724000000000000160982a4000000000000116799f2000000000000122101ba0000000000000b23864c000000000000069c8e180000000000000598f8000000000000000700080000000000000002610000000000000000019e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   1416, 0⟩
set_option maxHeartbeats 1000000 in
lemma r4600 : Ready s4600 := extend r4400 s4600 (by decide +kernel)

def s4800 : Stamp :=
  ⟨2400,
   0xcc003000000000000001ddfff800000000000003fffffb00000000000003ffffef80000000000001ffffffc0000000000000ffffffc0000000000000ffffff00000000000000ffffff00000000000000fffffec0000000000000ffffffe0000000000003fffffff0000000000003fffffff0000000000001ffffffe0000000000000ffffffc0000000000000ffffffc0000000000001ffffffe0000000000003ffffffe0000000000003ffffff80000000000001ffffffc0000000000001ffffffc0000000000001ffffffc0000000000001ffffffe0000000000001ffffffe0000000000007fffffdc0000000000007ffffe180000000000007ffff8000000000000007ffff8000000000000003fff0000000000000000199e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcc00300000000000000199ffc800000000000002cd8313000000000000024b83028000000000000159434bc000000000000060527740000000000000444b4400000000000000412a7f00000000000000410956c0000000000000586a6ba0000000000002c8fbc8f0000000000003999419f000000000000138300b2000000000000072ff56c00000000000005c68874000000000000145ac31e0000000000003d62b0c20000000000003450409000000000000013855a5c0000000000001578c7240000000000000e0982a4000000000000096799f20000000000000a2101ba0000000000005223864c000000000000719c8e180000000000004198f8000000000000004000080000000000000026610000000000000000199e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2532, 0⟩
set_option maxHeartbeats 1000000 in
lemma r4800 : Ready s4800 := extend r4600 s4800 (by decide +kernel)

def s5000 : Stamp :=
  ⟨2500,
   0xcc003000000000000001ddfff800000000000003fffffb00000000000003ffffef80000000000001ffffffc0000000000000ffffffc0000000000000ffffff00000000000000ffffff00000000000000fffffec0000000000000ffffffe0000000000003fffffff0000000000003fffffff0000000000001ffffffe0000000000000ffffffc0000000000000ffffffc0000000000001ffffffe0000000000003ffffffe0000000000003ffffff80000000000001ffffffc0000000000001ffffffc0000000000001ffffffc0000000000001ffffffe0000000000001ffffffe0000000000007fffffdc0000000000007fffff180000000000007fffff000000000000007ffff8000000000000003fff0c00000000000000199e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcc00300000000000000199ffc800000000000002cd8313000000000000024b83028000000000000159434bc000000000000060527740000000000000444b4400000000000000412a7f00000000000000410956c0000000000000586a6ba0000000000002cb83c8f00000000000039bde19f0000000000001227a0b20000000000000448756c00000000000003068874000000000000125ac31e0000000000003b62b0c20000000000003250409000000000000011055a5c0000000000001588c7240000000000000e7182a4000000000000096299f20000000000000a28f1ba00000000000052343e4c00000000000071aa3f1800000000000041a491000000000000004019900000000000000026610c00000000000000199e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   1242, 0⟩
set_option maxHeartbeats 1000000 in
lemma r5000 : Ready s5000 := extend r4800 s5000 (by decide +kernel)

def s5200 : Stamp :=
  ⟨2600,
   0xcc003000000000000001ddfff800000000000003fffffb00000000000003ffffef80000000000001ffffffc0000000000000ffffffc0000000000000ffffff00000000000000ffffff00000000000000fffffec0000000000000ffffffe0000000000003fffffff0000000000003fffffff0000000000001ffffffe0000000000000ffffffc0000000000000ffffffc0000000000001ffffffe0000000000003ffffffe0000000000003ffffff80000000000001ffffffc0000000000001ffffffc0000000000001ffffffc0000000000001ffffffe0000000000001ffffffe0000000000007fffffdc0000000000007fffff180000000000007fffff000000000000007ffffc00000000000001fffffc00000000000001fffff800000000000000ff71f0000000000000007e618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcc00300000000000000199ffc800000000000002cd8313000000000000024b83028000000000000159434bc000000000000060527740000000000000444b4400000000000000412a7f00000000000000410956c0000000000000586a6ba0000000000002cb83c8f00000000000039bde19f0000000000001227a0b20000000000000448756c00000000000003068874000000000000125ac31e0000000000003b62b0c20000000000003250409000000000000011055a5c0000000000001588c7240000000000000e7182a4000000000000096299f20000000000000a28f1ba00000000000052343e4c00000000000011aa9f1800000000000041a4790000000000000010193c0000000000000138cf1400000000000001e26188000000000000008b30f0000000000000004e618000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   940, 1⟩
set_option maxHeartbeats 1000000 in
lemma r5200 : Ready s5200 := extend r5000 s5200 (by decide +kernel)

def s5400 : Stamp :=
  ⟨2700,
   0xcc003000000000000001ddfff800000000000003fffffb00000000000003ffffef80000000000001ffffffc0000000000000ffffffc0000000000000ffffff00000000000000ffffff00000000000000fffffec0000000000000ffffffe0000000000003fffffff0000000000003fffffff0000000000001ffffffe0000000000000ffffffc0000000000000ffffffc0000000000001ffffffe0000000000003ffffffe0000000000003ffffff80000000000001ffffffc0000000000001ffffffc000000000000fffffffc000000000001fffffffe000000000003fffffffe000000000003ffffffdc000000000003ffffff18000000000003ffffff00000000000003fffffc00000000000003fffffc00000000000001fffff800000000000001ff71f000000000000003ff618000000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcc00300000000000000199ffc800000000000002cd8313000000000000024b83028000000000000159434bc000000000000060527740000000000000444b4400000000000000412a7f00000000000000410956c0000000000000586a6ba0000000000002cb83c8f00000000000039bde19f0000000000001227a0b20000000000000448756c00000000000003068874000000000000125ac31e0000000000003b62b0c20000000000003250409000000000000011055a5c0000000000001588c724000000000000fe7182a40000000000012f6299f20000000000022928f1ba00000000000211343e4c00000000000237aa9f1800000000000261a4790000000000000230193c0000000000000238cf1400000000000001426188000000000000010b30f000000000000003876180000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   1420, 1⟩
set_option maxHeartbeats 1000000 in
lemma r5400 : Ready s5400 := extend r5200 s5400 (by decide +kernel)

def s5600 : Stamp :=
  ⟨2800,
   0xcc003000000000000001ddfff800000000000003fffffb00000000000003ffffef80000000000001ffffffc0000000000000ffffffc0000000000000ffffff00000000000000ffffff00000000000000fffffec0000000000000ffffffe0000000000003fffffff0000000000003fffffff0000000000001ffffffe0000000000007ffffffc000000000000effffffc000000000000fffffffe0000000000007ffffffe000000000001fffffff8000000000003fffffffc000000000007dffffffc000000000007fffffffc000000000003fffffffe000000000003fffffffe000000000003ffffffdc000000000003ffffff18000000000003ffffff00000000000003fffffc00000000000003fffffc00000000000001fffff800000000000001ff71f000000000000003ff618000000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcc0030000000000000019903c800000000000002cefd13000000000000024f05028000000000000166434bc000000000000074527740000000000000244b44000000000000002d2a7f00000000000000210956c0000000000000386a6ba0000000000002ab83c8f00000000000035bde19f0000000000000a27a0b20000000000005448756c000000000000a3068874000000000000825ac31e0000000000004f62b0c2000000000001c650409000000000000261055a5c0000000000045588c7240000000000047e7182a4000000000002ef6299f20000000000024928f1ba00000000000299343e4c0000000000024faa9f1800000000000261a4790000000000000230193c0000000000000238cf1400000000000001426188000000000000010b30f000000000000003876180000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   3006, 1⟩
set_option maxHeartbeats 1000000 in
lemma r5600 : Ready s5600 := extend r5400 s5600 (by decide +kernel)

def s5800 : Stamp :=
  ⟨2900,
   0xcc033c00000000000001ddfffe00000000000003ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffc0000000000000ffffffb0000000000000fffffff8000000000000fffffffc000000000000fffffffc000000000003fffffff8000000000003fffffff0000000000001fffffff0000000000007fffffff800000000000efffffff800000000000fffffffe0000000000007ffffffe000000000001fffffff8000000000003fffffffc000000000007dffffffc000000000007fffffffc000000000003fffffffe000000000003fffffffe000000000003ffffffdc000000000003ffffff18000000000003ffffff00000000000003fffffc00000000000003fffffc00000000000001fffff800000000000001ff71f000000000000003ff618000000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcc033c0000000000000199042e00000000000002cefdcd000000000000024f03348000000000000166434dc0000000000000745273c0000000000000244b40b00000000000002d2a7bc8000000000000210f571c000000000000386a6a7c000000000002ab83ca080000000000035bde1bb0000000000000a27a0b10000000000005448756b800000000000a3068876800000000000825ac3180000000000004f62b0c2000000000001c650409000000000000261055a5c0000000000045588c7240000000000047e7182a4000000000002ef6299f20000000000024928f1ba00000000000299343e4c0000000000024faa9f1800000000000261a4790000000000000230193c0000000000000238cf1400000000000001426188000000000000010b30f000000000000003876180000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2194, 0⟩
set_option maxHeartbeats 1000000 in
lemma r5800 : Ready s5800 := extend r5600 s5800 (by decide +kernel)

def s6000 : Stamp :=
  ⟨3000,
   0xcc033c00000000000001ddfffe00000000000003ffffff00000000000003ffffff80000000000001ffffffc0000000000000ffffffc0000000000000ffffffb0000000000000fffffff8000000000000fffffffc000000000000fffffffc000000000003fffffff8000000000003fffffff0000000000001fffffff0000000000007fffffff800000000000efffffffc00000000000ffffffffe000000000007fffffffe00000000001ffffffffe00000000003ffffffffe00000000007dfffffffc00000000007ffffffff800000000003fffffffe000000000003fffffffe000000000003ffffffdc000000000003ffffff18000000000003ffffff00000000000003fffffc00000000000003fffffc00000000000001fffff800000000000001ff71f000000000000003ff618000000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcc033c0000000000000199042e00000000000002cefdcd000000000000024f03348000000000000166434dc0000000000000745273c0000000000000244b40b00000000000002d2a7bc8000000000000210f571c000000000000386a6a7c000000000002ab83ca080000000000035bde1bb0000000000000a27a0bd0000000000005448756b800000000000a3068b6e400000000000825ac4eb2000000000004f62b012200000000001c65040a820000000000261055a452000000000045588c7084000000000047e718290800000000002ef6299f80000000000024928f1ba00000000000299343e4c0000000000024faa9f1800000000000261a4790000000000000230193c0000000000000238cf1400000000000001426188000000000000010b30f000000000000003876180000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2042, 1⟩
set_option maxHeartbeats 1000000 in
lemma r6000 : Ready s6000 := extend r5800 s6000 (by decide +kernel)

def s6200 : Stamp :=
  ⟨3100,
   0xcc033c00000000000001ddfffe00000000000003ffffff00000000000003ffffff80000000000001ffffffcc000000000000ffffffde000000000000ffffffff000000000000ffffffff000000000000fffffffc000000000000fffffffc000000000003fffffffc000000000003fffffffe000000000001fffffffe000000000007fffffffc00000000000efffffffc00000000000ffffffffe000000000007fffffffe00000000001ffffffffe00000000003ffffffffe00000000007dfffffffc00000000007ffffffff800000000003fffffffe000000000003fffffffe000000000003ffffffdc000000000003ffffff18000000000003ffffff00000000000003fffffc00000000000003fffffc00000000000001fffff800000000000001ff71f000000000000003ff618000000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcc033c0000000000000199042e00000000000002cefdcd000000000000024f03348000000000000166434dcc00000000000074527012000000000000244b4ac70000000000002d2bf67d000000000000210ec38000000000000038695aec000000000002ab81ea040000000000035bdc3bae000000000000a27913fe0000000000054486e60c00000000000a30686e5c00000000000825ac1ed2000000000004f62b517200000000001c65045ad20000000000261055f492000000000045588c6904000000000047e718260800000000002ef6299980000000000024928f1ba00000000000299343e4c0000000000024faa9f1800000000000261a4790000000000000230193c0000000000000238cf1400000000000001426188000000000000010b30f000000000000003876180000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2684, 1⟩
set_option maxHeartbeats 1000000 in
lemma r6200 : Ready s6200 := extend r6000 s6200 (by decide +kernel)

def s6400 : Stamp :=
  ⟨3200,
   0xcc033c00000000000001ddfffe00000000000003ffffff00000000000003ffffffe0000000000001ffffffec000000000000fffffffe000000000000ffffffff000000000000ffffffff000000000000fffffffe000000000000fffffffc000000000003fffffffc000000000003fffffffe000000000001fffffffe000000000007fffffffc00000000000efffffffc00000000000ffffffffe000000000007fffffffe00000000001ffffffffe00000000003ffffffffe00000000007dfffffffc00000000007ffffffff800000000003fffffffe000000000003fffffffe000000000003ffffffdc000000000003ffffff18000000000003ffffff00000000000003fffffc00000000000003fffffc00000000000001fffff800000000000001ff71f000000000000003ff618000000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcc033c0000000000000199042e00000000000002cefdcd000000000000024f0304e00000000000016643344c000000000000745257fa000000000000244b220f0000000000002d2b97bf000000000000210f1ee20000000000003869668c000000000002ab812a040000000000035bdc3bae000000000000a27913fe0000000000054486e00c00000000000a30686e5c00000000000825ac1ed2000000000004f62b517200000000001c65045ad20000000000261055f492000000000045588c6904000000000047e718260800000000002ef6299980000000000024928f1ba00000000000299343e4c0000000000024faa9f1800000000000261a4790000000000000230193c0000000000000238cf1400000000000001426188000000000000010b30f000000000000003876180000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2842, 1⟩
set_option maxHeartbeats 1000000 in
lemma r6400 : Ready s6400 := extend r6200 s6400 (by decide +kernel)

def s6600 : Stamp :=
  ⟨3300,
   0xcc033c00000000000001ddfffe00000000000003ffffff03000000000003ffffffe7800000000001ffffffefc00000000000ffffffffc00000000000ffffffff000000000000ffffffff000000000000fffffffe000000000000fffffffc000000000003fffffffc000000000003fffffffe000000000001fffffffe000000000007fffffffc00000000000efffffffc00000000000ffffffffe000000000007fffffffe00000000001ffffffffe00000000003ffffffffe00000000007dfffffffc00000000007ffffffff800000000003fffffffe000000000003fffffffe000000000003ffffffdc000000000003ffffff18000000000003ffffff00000000000003fffffc00000000000003fffffc00000000000001fffff800000000000001ff71f000000000000003ff618000000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcc033c0000000000000199042e00000000000002cefc4d030000000000024f01e4e48000000000016642d449c0000000000074544fd0400000000000244c9ebe0000000000002d20e8670000000000002104f2220000000000003869908c000000000002ab812b840000000000035bdf3bae000000000000a27913fe0000000000054486e00c00000000000a30686e5c00000000000825ac1ed2000000000004f62b517200000000001c65045ad20000000000261055f492000000000045588c6904000000000047e718260800000000002ef6299980000000000024928f1ba00000000000299343e4c0000000000024faa9f1800000000000261a4790000000000000230193c0000000000000238cf1400000000000001426188000000000000010b30f000000000000003876180000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2828, 1⟩
set_option maxHeartbeats 1000000 in
lemma r6600 : Ready s6600 := extend r6400 s6600 (by decide +kernel)

def s6800 : Stamp :=
  ⟨3400,
   0xcc033c00000000000001ddfffe00000000000003ffffff33000000000003fffffff7800000000001ffffffffc00000000000ffffffffc00000000000ffffffff800000000000ffffffff000000000000fffffffe000000000000fffffffc000000000003fffffffc000000000003fffffffe000000000001fffffffe000000000007fffffffc00000000000efffffffc00000000000ffffffffe000000000007fffffffe00000000001ffffffffe00000000003ffffffffe00000000007dfffffffc00000000007ffffffff800000000003fffffffe000000000003fffffffe000000000003ffffffdc000000000003ffffff18000000000003ffffff00000000000003fffffc00000000000003fffffc00000000000001fffff800000000000001ff71f000000000000003ff618000000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcc033c0000000000000199042e00000000000002cefc4d330000000000024f01e4e48000000000016642d3d1c0000000000074544017c00000000000244c97b08000000000002d20ed070000000000002104f7220000000000003869958c000000000002ab812d840000000000035bdf3dae000000000000a27917f60000000000054486f60400000000000a3068795c00000000000825a07dd2000000000004f6274f7200000000001c6503d6d200000000002610550492000000000045588f6904000000000047e718260800000000002ef6299980000000000024928f1ba00000000000299343e4c0000000000024faa9f1800000000000261a4790000000000000230193c0000000000000238cf1400000000000001426188000000000000010b30f000000000000003876180000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2046, 1⟩
set_option maxHeartbeats 1000000 in
lemma r6800 : Ready s6800 := extend r6600 s6800 (by decide +kernel)

def s7000 : Stamp :=
  ⟨3500,
   0xcc033c00000000000001ddfffe00000000000003ffffff33000000000003fffffff7800000000001ffffffffc00000000000ffffffffc00000000000ffffffff800000000001ffffffff000000000003fffffffe000000000007fffffffc000000000007fffffffc000000000003fffffffe000000000001fffffffe000000000007fffffffc00000000000efffffffc00000000000ffffffffe000000000007fffffffe00000000001ffffffffe00000000003ffffffffe00000000007dfffffffc00000000007ffffffff800000000003fffffffe000000000003fffffffe000000000003ffffffdc000000000003ffffff18000000000003ffffff00000000000003fffffc00000000000003fffffc00000000000001fffff800000000000001ff71f000000000000003ff618000000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcc033c0000000000000199042e00000000000002cefc4d330000000000024f01e4e48000000000016642d3d1c0000000000074544017c00000000000244c97b0800000000001ad20ed070000000000026d04f722000000000004b869958c000000000004cb812d84000000000002ebdf3dae000000000000646117f60000000000052ef2f60400000000000a3bc0795c0000000000081a747dd2000000000004d23f4f7200000000001c770fd6d200000000002616550492000000000045648f6904000000000047ff18260800000000002ef6299980000000000024928f1ba00000000000299343e4c0000000000024faa9f1800000000000261a4790000000000000230193c0000000000000238cf1400000000000001426188000000000000010b30f000000000000003876180000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2216, 0⟩
set_option maxHeartbeats 1000000 in
lemma r7000 : Ready s7000 := extend r6800 s7000 (by decide +kernel)

def s7200 : Stamp :=
  ⟨3600,
   0x60000000000000000000f0000000000000000061f0000000000000000ce1f3c00000000000001fffffe00000000000003ffffff33000000000003fffffff7800000000001ffffffffc00000000000ffffffffc00000000000ffffffff800000000001ffffffff000000000003fffffffe000000000007fffffffc000000000007fffffffc000000000003fffffffe000000000001fffffffe000000000007fffffffc00000000000efffffffc00000000000ffffffffe000000000007fffffffe00000000001ffffffffe00000000003ffffffffe00000000007dfffffffc00000000007ffffffff800000000003fffffffe000000000003fffffffe000000000003ffffffdc000000000003ffffff18000000000003ffffff00000000000003fffffc00000000000003fffffc00000000000001fffff800000000000001ff71f000000000000003ff618000000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x600000000000000000009000000000000000006120000000000000000cc123c00000000000001c60b2e00000000000002af024d330000000000022ffde4e4800000000001be42d3d1c0000000000084544017c00000000000744c97b08000000000019d20ed070000000000025d04f7220000000000041869958c00000000000443812d84000000000002f3df3dae000000000000546117f60000000000051ef2f60400000000000a13c0795c00000000000832747dd2000000000004d23f4f7200000000001c770fd6d200000000002616550492000000000045648f6904000000000047ff18260800000000002ef6299980000000000024928f1ba00000000000299343e4c0000000000024faa9f1800000000000261a4790000000000000230193c0000000000000238cf1400000000000001426188000000000000010b30f000000000000003876180000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   3324, 0⟩
set_option maxHeartbeats 1000000 in
lemma r7200 : Ready s7200 := extend r7000 s7200 (by decide +kernel)

def s7400 : Stamp :=
  ⟨3700,
   0x7fe00000000000000000fff00000000000000061fff80000000000000ce1fff80000000000001ffffff18000000000003ffffff3b000000000003ffffffff800000000001ffffffffc00000000000ffffffffc00000000000ffffffffc00000000001ffffffffe00000000003fffffffee00000000007fffffffdc00000000007fffffffc000000000003fffffffe000000000001fffffffe000000000007fffffffc00000000000efffffffc00000000000ffffffffe000000000007fffffffe00000000001ffffffffe00000000003ffffffffe00000000007dfffffffc00000000007ffffffff800000000003fffffffe000000000003fffffffe000000000003ffffffdc000000000003ffffff18000000000003ffffff00000000000003fffffc00000000000003fffffc00000000000001fffff800000000000001ff71f000000000000003ff618000000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7fe000000000000000008010000000000000006100380000000000000cc10cf80000000000001c60d7118000000000002af0795330000000000022fff68de800000000001be42d43bc00000000000845443d8c00000000000744c97b64000000000019d20ed062000000000025d04f722a000000000041869958d40000000000443812d84000000000002f3df3dae000000000000546117f60000000000051ef2f60400000000000a13c0795c00000000000832747dd2000000000004d23f4f7200000000001c770fd6d200000000002616550492000000000045648f6904000000000047ff18260800000000002ef6299980000000000024928f1ba00000000000299343e4c0000000000024faa9f1800000000000261a4790000000000000230193c0000000000000238cf1400000000000001426188000000000000010b30f000000000000003876180000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2508, 1⟩
set_option maxHeartbeats 1000000 in
lemma r7400 : Ready s7400 := extend r7200 s7400 (by decide +kernel)

def s7600 : Stamp :=
  ⟨3800,
   0x7ff80000000000000000fff80000000000000061fff80000000000000ce1fff80000000000001ffffff98000000000003ffffffbb000000000003ffffffff800000000001ffffffffc00000000000ffffffffc00000000000ffffffffc00000000001ffffffffe00000000003ffffffffe00000000007ffffffffc00000000007ffffffff800000000003fffffffe000000000001fffffffe000000000007fffffffc00000000000efffffffc00000000000ffffffffe000000000007fffffffe00000000001ffffffffe00000000003ffffffffe00000000007dfffffffc00000000007ffffffff800000000003fffffffe000000000003fffffffe000000000003ffffffdc000000000003ffffff18000000000003ffffff00000000000003fffffc00000000000003fffffc00000000000001fffff800000000000001ff71f000000000000003ff618000000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0x7ff800000000000000008010000000000000006101000000000000000cc10df00000000000001c60d7398000000000002af0794b30000000000022fff6c5e800000000001be42dbfbc00000000000845449bec00000000000744c9e514000000000019d20dd3f2000000000025d04ef47a000000000041869bd8ac000000000044381359b800000000002f3df29b600000000000054611a1a0000000000051ef2f9f400000000000a13c07f5c00000000000832747dd2000000000004d23f4f7200000000001c770fd6d200000000002616550492000000000045648f6904000000000047ff18260800000000002ef6299980000000000024928f1ba00000000000299343e4c0000000000024faa9f1800000000000261a4790000000000000230193c0000000000000238cf1400000000000001426188000000000000010b30f000000000000003876180000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   3476, 0⟩
set_option maxHeartbeats 1000000 in
lemma r7600 : Ready s7600 := extend r7400 s7600 (by decide +kernel)

def s7800 : Stamp :=
  ⟨3900,
   0xc00000000000000007ffe0000000000000000ffff0000000000000061ffff0000000000000ce1fffe0000000000001ffffffd8000000000003fffffffb000000000003ffffffff800000000001ffffffffc00000000000ffffffffc00000000000ffffffffc00000000001ffffffffe00000000003ffffffffe00000000007ffffffffc00000000007ffffffff800000000003fffffffe000000000001ffffffff000000000007ffffffff00000000000efffffffc00000000000ffffffffe000000000007fffffffe00000000001ffffffffe00000000003ffffffffe00000000007dfffffffc00000000007ffffffff800000000003fffffffe000000000003fffffffe000000000003ffffffdc000000000003ffffff18000000000003ffffff00000000000003fffffc00000000000003fffffc00000000000001fffff800000000000001ff71f000000000000003ff618000000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc00000000000000007ff200000000000000008001000000000000006101050000000000000cc10dee0000000000001c60d7358000000000002af0795f30000000000022fff6cfe800000000001be42db5bc000000000008454476ec00000000000744c8d814000000000019d20c85b2000000000025d04e5a3a000000000041869be8ac0000000000443813683800000000002f3df2a1a00000000000054611b6f0000000000051ef2f9f100000000000a13c07f5c00000000000832747dd2000000000004d23f4f7200000000001c770fd6d200000000002616550492000000000045648f6904000000000047ff18260800000000002ef6299980000000000024928f1ba00000000000299343e4c0000000000024faa9f1800000000000261a4790000000000000230193c0000000000000238cf1400000000000001426188000000000000010b30f000000000000003876180000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2350, 0⟩
set_option maxHeartbeats 1000000 in
lemma r7800 : Ready s7800 := extend r7600 s7800 (by decide +kernel)

def s8000 : Stamp :=
  ⟨4000,
   0xc00000000000000007ffe0000000000000000ffff0000000000000061ffff0000000000000ce1fffe0000000000001ffffffd8000000000003fffffffb000000000003ffffffff800000000001ffffffffc00000000000ffffffffc00000000000ffffffffc00000000001ffffffffe00000000003ffffffffe00000000007ffffffffc00000000007ffffffff800000000003fffffffe000000000001ffffffff000000000007ffffffff80000000000effffffff80000000000ffffffffe000000000007fffffffec0000000001fffffffffe0000000003ffffffffff0000000007dfffffffff0000000007ffffffffff0000000003ffffffffff0000000003fffffffffe0000000003ffffffdccc0000000003ffffff18000000000003ffffff00000000000003fffffc00000000000003fffffc00000000000001fffff800000000000001ff71f000000000000003ff618000000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc00000000000000007ff200000000000000008001000000000000006101050000000000000cc10dee0000000000001c60d7358000000000002af0795f30000000000022fff6cfe800000000001be42db5bc000000000008454476ec00000000000744c8d814000000000019d20c85b2000000000025d04e5a3a000000000041869be8ac0000000000443813683800000000002f3df2a1a00000000000054611b690000000000051ef2f9f380000000000a13c07f5880000000000832747dd4000000000004d23f4f74c0000000001c770fd6d520000000002616550484100000000045648f6914100000000047ff18261210000000002ef6299990d00000000024928f1bb3e000000000299343e4ccc00000000024faa9f1800000000000261a4790000000000000230193c0000000000000238cf1400000000000001426188000000000000010b30f000000000000003876180000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   1552, 1⟩
set_option maxHeartbeats 1000000 in
lemma r8000 : Ready s8000 := extend r7800 s8000 (by decide +kernel)

def s8200 : Stamp :=
  ⟨4100,
   0xc00000000000000007ffe0000000000000000ffff0000000000000061ffff0000000000000ce1fffe0000000000001ffffffd8000000000003fffffffb000000000003ffffffff800000000001ffffffffc00000000000ffffffffc00000000000ffffffffc00000000001ffffffffe00000000003ffffffffe00000000007ffffffffc00000000007ffffffff800000000003fffffffe000000000001ffffffff000000000007ffffffff80000000000effffffff80000000000ffffffffe000000000007fffffffec0000000001fffffffffe0000000003ffffffffff0000000007dfffffffff0000000007ffffffffff0000000003ffffffffff0000000003fffffffffe0000000003ffffffdccc0000000003ffffff18000000000003ffffff00000000000003fffffc00000000000003fffffc00000000000001fffff800000000000001ff71f000000000000003ff618000000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc00000000000000007ff200000000000000008001000000000000006101050000000000000cc10dee0000000000001c60d7358000000000002af0795f30000000000022fff6cfe800000000001be42db5bc000000000008454476ec00000000000744c8d814000000000019d20c85b2000000000025d04e5a3a000000000041869be8ac0000000000443813683800000000002f3df2a1a00000000000054611b690000000000051ef2f9f380000000000a13c07f5880000000000832744dd4000000000004d23f3774c0000000001c770fd6d520000000002616557c84100000000045648c6f14100000000047ff1ab1d210000000002ef6275c38d000000000249284fbcbe000000000299356a4ccc00000000024fabfb1800000000000261a4310000000000000230190c0000000000000238cf1400000000000001426188000000000000010b30f000000000000003876180000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   1718, 0⟩
set_option maxHeartbeats 1000000 in
lemma r8200 : Ready s8200 := extend r8000 s8200 (by decide +kernel)

def s8400 : Stamp :=
  ⟨4200,
   0xc00000000000000007ffe0000000000000000ffff0000000000000061ffff0000000000000ce1fffe0000000000001ffffffd8000000000003fffffffb000000000003ffffffff800000000001ffffffffc00000000000ffffffffc00000000000ffffffffc00000000001ffffffffe00000000003ffffffffe00000000007ffffffffc00000000007ffffffff800000000003fffffffe000000000001ffffffff000000000007ffffffff80000000000effffffff80000000000ffffffffe000000000007fffffffec0000000001fffffffffe0000000003ffffffffff0000000007dfffffffff0000000007ffffffffff0000000003ffffffffff0000000003fffffffffe0000000003fffffffecc0000000003ffffff1f000000000003ffffff1f000000000003fffffc1e000000000003fffffc0c000000000001fffff800000000000001ff71f000000000000003ff618000000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc00000000000000007ff200000000000000008001000000000000006101050000000000000cc10dee0000000000001c60d7358000000000002af0795f30000000000022fff6cfe800000000001be42db5bc000000000008454476ec00000000000744c8d814000000000019d20c9db2000000000025d04e363a000000000041869bd4ac0000000000443813a43800000000002f3df335a00000000000054611ae90000000000051ef2f8b380000000000a13c07f9880000000000832744cf4000000000004d23f3634c0000000001c770fd6fd20000000002616557d7c100000000045648c6fb4100000000047ff1aa5e210000000002ef6274918d000000000249284f8cbe000000000299356a2acc00000000024fabfb0900000000000261a4310900000000000230190c1200000000000238cf140c000000000001426188000000000000010b30f000000000000003876180000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   2360, 1⟩
set_option maxHeartbeats 1000000 in
lemma r8400 : Ready s8400 := extend r8200 s8400 (by decide +kernel)

def s8600 : Stamp :=
  ⟨4300,
   0xc00000000000000007ffe0000000000000000ffff0000000000000061ffff0000000000000ce1fffe0000000000001ffffffd8000000000003fffffffb000000000003ffffffff800000000001ffffffffc00000000000ffffffffc00000000000ffffffffc00000000001ffffffffe00000000003ffffffffe00000000007ffffffffc00000000007ffffffff800000000003fffffffe000000000001ffffffff000000000007ffffffff80000000000effffffff80000000000ffffffffe000000000007fffffffec0000000001fffffffffe0000000003ffffffffff0000000007dfffffffff0000000007ffffffffff0000000003ffffffffff0000000003fffffffffe0000000003fffffffecc0000000003ffffff1f000000000003ffffff9f000000000003ffffff9e000000000003ffffff8c000000000001ffffff80000000000001ff71f700000000000003ff618600000000000003ff000000000000000001f8000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc00000000000000007ff200000000000000008001000000000000006101050000000000000cc10dee0000000000001c60d7358000000000002af0795f30000000000022fff6cfe800000000001be42db5bc000000000008454476ec00000000000744c8d814000000000019d20c9db2000000000025d04e363a000000000041869bd4ac0000000000443813a43800000000002f3df335a00000000000054606ae90000000000051ef018b380000000000a13cbff98800000000008327fccf4000000000004d23bb634c0000000001c770ad6fd20000000002616507d7c100000000045648a6fb4100000000047ff1be5e210000000002ef6278918d00000000024928458cbe000000000299356c2acc00000000024fabfd09000000000002618d808900000000000230e640920000000000023899808c00000000000143e1e6800000000000010b30f300000000000003876186000000000000038100000000000000000108000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   1256, 0⟩
set_option maxHeartbeats 1000000 in
lemma r8600 : Ready s8600 := extend r8400 s8600 (by decide +kernel)

def s8800 : Stamp :=
  ⟨4400,
   0xc00000000000000007ffe0000000000000000ffff0000000000000061ffff0000000000000ce1fffe0000000000001ffffffd8000000000003fffffffb000000000003ffffffff800000000001ffffffffc00000000000ffffffffc00000000000ffffffffc00000000001ffffffffe00000000003ffffffffe00000000007ffffffffc00000000007ffffffff800000000003fffffffe000000000001ffffffff000000000007ffffffff80000000000effffffff80000000000ffffffffe000000000007fffffffec0000000001fffffffffe0000000003ffffffffff0000000007dfffffffff0000000007ffffffffff0000000003ffffffffff0000000003fffffffffe0000000003fffffffecc0000000003ffffff1f000000000003ffffff9f000000000003ffffff9e000000000003ffffff8c000000000003ffffff80000000000003ff71f700000000000003ff618600000000000003ff00000000000000000ff800000000000000000ff8000000000000000007f80000000000000000037000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc00000000000000007ff200000000000000008001000000000000006101050000000000000cc10dee0000000000001c60d7358000000000002af0795f30000000000022fff6cfe800000000001be42db5bc000000000008454476ec00000000000744c8d814000000000019d20c9db2000000000025d04e363a000000000041869bd4ac0000000000443813a43800000000002f3df335a00000000000054606ae90000000000051ef018b380000000000a13cbff98800000000008327fccf4000000000004d23bb634c0000000001c770ad6fd20000000002616507d7c100000000045648a6fb4100000000047ff1be5e210000000002ef6278918d00000000024928458cbe000000000299356c2acc000000000279abfd09000000000002648d80890000000000022c664092000000000000ce19808c0000000000025be1e6800000000000032b30f30000000000000017618600000000000001c100000000000000000a3000000000000000000f50000000000000000005e80000000000000000033000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
   620, 1⟩
set_option maxHeartbeats 1000000 in
lemma r8800 : Ready s8800 := extend r8600 s8800 (by decide +kernel)

def s9000 : Stamp :=
  ⟨4500,
   0xc00000000000000007ffe0000000000000000ffff0000000000000061ffff0000000000000ce1fffe0000000000001ffffffd8000000000003fffffffb000000000003ffffffff800000000001ffffffffc00000000000ffffffffc00000000000ffffffffc00000000001ffffffffe00000000003ffffffffe00000000007ffffffffc00000000007ffffffff800000000003fffffffe000000000001ffffffff000000000007ffffffff80000000000effffffff80000000000ffffffffe000000000007fffffffec0000000001fffffffffe0000000003ffffffffff0000000007dfffffffff0000000007ffffffffff0000000003ffffffffff0000000003fffffffffe0000000003fffffffecc0000000003ffffff1f000000000003ffffff9f000000000003ffffff9e000000000003ffffff8c000000000003ffffff80000000000007ff71f70000000000000fff61860000000000000fff00000000000000000ff800000000000000000ff800000000000000003ffc00000000000000003ffe00000000000000001e7e00000000000000000c1c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc00000000000000007ff200000000000000008001000000000000006101050000000000000cc10dee0000000000001c60d7358000000000002af0795f30000000000022fff6cfe800000000001be42db5bc000000000008454476ec00000000000744c8d814000000000019d20c9db2000000000025d04e363a000000000041869bd4ac0000000000443813a43800000000002f3df335a00000000000054606ae90000000000051ef018b380000000000a13cbff98800000000008327fccf4000000000004d23bb634c0000000001c770ad6fd20000000002616507d7c100000000045648a6fb4100000000047ff1be5e210000000002ef6278918d00000000024928458cbe000000000299356c2acc000000000279abfd09000000000001648d8089000000000001ec664092000000000000a219808c000000000003dde1e680000000000004ad30f30000000000000fb761860000000000000f2d00000000000000000db00000000000000000003000000000000000002f34000000000000000039d20000000000000000125a00000000000000000c0c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   1424, 0⟩
set_option maxHeartbeats 1000000 in
lemma r9000 : Ready s9000 := extend r8800 s9000 (by decide +kernel)

def s9200 : Stamp :=
  ⟨4600,
   0xc00000000000000007ffe0000000000000000ffff0000000000000061ffff0000000000000ce1fffe0000000000001ffffffd8000000000003fffffffb000000000003ffffffff800000000001ffffffffc00000000006ffffffffc0000000000effffffffc0000000001fffffffffe0000000001fffffffffe0000000000fffffffffc00000000037ffffffff80000000007ffffffffe0000000000f9ffffffff0000000000ffffffffff80000000007effffffff80000000007ffffffffe0000000000fffffffffec000000000ffffffffffe0000000007ffffffffff0000000007dfffffffff0000000007ffffffffff0000000003ffffffffff0000000003fffffffffe0000000003fffffffecc0000000003ffffff1f000000000003ffffff9f000000000003ffffff9e000000000003ffffff8c000000000003ffffff80000000000007ff71f70000000000000fff61860000000000000fff00000000000000000ff800000000000000000ff800000000000000003ffc00000000000000003ffe00000000000000001e7e00000000000000000c1c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   0xc00000000000000007ff200000000000000008001000000000000006101050000000000000cc10dee0000000000001c60d7358000000000002af0795f30000000000022fff6cfe800000000001be42db5bc000000000068454476ec0000000000c144c8d814000000000166d20c9db200000000011ed04e363a000000000082469bd4ac000000000325b813a43800000000046f3df335a00000000008854606ae90000000000811ef018b380000000004213cbff98800000000064327fccf40000000000bcd23bb634c0000000008c770ad6fd20000000004616507d7c100000000049648a6fb4100000000063ff1be5e2100000000006f6278918d00000000014928458cbe000000000199356c2acc000000000179abfd09000000000001648d8089000000000001ec664092000000000003a219808c000000000003dde1e680000000000004ad30f30000000000000fb761860000000000000f2d00000000000000000db00000000000000000003000000000000000002f34000000000000000039d20000000000000000125a00000000000000000c0c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   2694, 0⟩
set_option maxHeartbeats 1000000 in
lemma r9200 : Ready s9200 := extend r9000 s9200 (by decide +kernel)

def s9400 : Stamp :=
  ⟨4700,
   0x180000000000000000003800c0000000000000007fffe0000000000000007ffff0000000000000067ffff0000000000000cedfffe0000000000001ffffffd8000000000003fffffffb000000000003ffffffff800000000001ffffffffc00000000006ffffffffc0000000000effffffffc0000000001fffffffffe0000000001fffffffffe0000000000fffffffffc00000000037ffffffff80000000007ffffffffe0000000000f9ffffffff0000000000ffffffffff80000000007effffffff80000000007ffffffffe0000000000fffffffffec000000000ffffffffffe0000000007ffffffffff0000000007dfffffffff0000000007ffffffffff0000000003ffffffffff0000000003fffffffffe0000000003fffffffecc0000000003ffffff1f000000000003ffffff9f000000000003ffffff9e000000000003ffffff8c000000000003ffffff80000000000007ff71f70000000000000fff61860000000000000fff00000000000000000ff800000000000000000ff800000000000000003ffc00000000000000003ffe00000000000000001e7e00000000000000000c1c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   0x180000000000000000003000c00000000000000053ffa000000000000000780090000000000000064c1050000000000000ccc8dee0000000000001c7057358000000000002ae2795f30000000000022ebf6cfe800000000001bbe2db5bc000000000068794476ec0000000000c160c8d814000000000166e20c9db200000000011ec84e363a000000000082769bd4ac000000000325b813a43800000000046f3df335a00000000008854606ae90000000000811ef018b380000000004213cbff98800000000064327fccf40000000000bcd23bb634c0000000008c770ad6fd20000000004616507d7c100000000049648a6fb4100000000063ff1be5e2100000000006f6278918d00000000014928458cbe000000000199356c2acc000000000179abfd09000000000001648d8089000000000001ec664092000000000003a219808c000000000003dde1e680000000000004ad30f30000000000000fb761860000000000000f2d00000000000000000db00000000000000000003000000000000000002f34000000000000000039d20000000000000000125a00000000000000000c0c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   3330, 1⟩
set_option maxHeartbeats 1000000 in
lemma r9400 : Ready s9400 := extend r9200 s9400 (by decide +kernel)

def s9600 : Stamp :=
  ⟨4800,
   0xcfff0000000000000001dfffe000000000000003ffffe000000000000003ffffe00000000000000ffffff00000000000000ffffff0000000000000cfffffe0000000000001ffffffd8000000000003fffffffb000000000003ffffffff800000000001ffffffffc00000000006ffffffffc0000000000effffffffc0000000001fffffffffe0000000001fffffffffe0000000000fffffffffc00000000037ffffffff80000000007ffffffffe0000000000f9ffffffff0000000000ffffffffff80000000007effffffff80000000007ffffffffe0000000000fffffffffec000000000ffffffffffe0000000007ffffffffff0000000007dfffffffff0000000007ffffffffff0000000003ffffffffff0000000003fffffffffe0000000003fffffffecc0000000003ffffff1f000000000003ffffff9f000000000003ffffff9e000000000003ffffff8c000000000003ffffff80000000000007ff71f70000000000000fff61860000000000000fff00000000000000000ff800000000000000000ff800000000000000003ffc00000000000000003ffe00000000000000001e7e00000000000000000c1c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcfff00000000000000019003e000000000000002c00320000000000000021200e0000000000000080e00900000000000000e6c1050000000000000cd28dee0000000000001c7057358000000000002ae2795f30000000000022ebf6cfe800000000001bbe2db5bc000000000068794476ec0000000000c160c8d814000000000166e20c9db200000000011ec84e363a000000000082769bd4ac000000000325b813a43800000000046f3df335a00000000008854606ae90000000000811ef018b380000000004213cbff98800000000064327fccf40000000000bcd23bb634c0000000008c770ad6fd20000000004616507d7c100000000049648a6fb4100000000063ff1be5e2100000000006f6278918d00000000014928458cbe000000000199356c2acc000000000179abfd09000000000001648d8089000000000001ec664092000000000003a219808c000000000003dde1e680000000000004ad30f30000000000000fb761860000000000000f2d00000000000000000db00000000000000000003000000000000000002f34000000000000000039d20000000000000000125a00000000000000000c0c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   3634, 1⟩
set_option maxHeartbeats 1000000 in
lemma r9600 : Ready s9600 := extend r9400 s9600 (by decide +kernel)

def s9800 : Stamp :=
  ⟨4900,
   0xcfff3000000000000001dffff800000000000003fffffc00000000000003fffffc0000000000000ffffffcc000000000000fffffffe00000000000cffffffff00000000001ffffffdff00000000003fffffffff00000000003fffffffff00000000001ffffffffe00000000006ffffffffc0000000000effffffffc0000000001fffffffffe0000000001fffffffffe0000000000fffffffffc00000000037ffffffff80000000007ffffffffe0000000000f9ffffffff0000000000ffffffffff80000000007effffffff80000000007ffffffffe0000000000fffffffffec000000000ffffffffffe0000000007ffffffffff0000000007dfffffffff0000000007ffffffffff0000000003ffffffffff0000000003fffffffffe0000000003fffffffecc0000000003ffffff1f000000000003ffffff9f000000000003ffffff9e000000000003ffffff8c000000000003ffffff80000000000007ff71f70000000000000fff61860000000000000fff00000000000000000ff800000000000000000ff800000000000000003ffc00000000000000003ffe00000000000000001e7e00000000000000000c1c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcfff30000000000000019003c800000000000002c0031c00000000000002120094000000000000080e00acc000000000000e6c1044a00000000000cd28dece900000000001c705734e100000000002ae2795f27000000000022ebf6cf5f00000000001bbe2db5620000000000687944768c0000000000c160c8d814000000000166e20c9db200000000011ec84e363a000000000082769bd4ac000000000325b813a43800000000046f3df335a00000000008854606ae90000000000811ef018b380000000004213cbff98800000000064327fccf40000000000bcd23bb634c0000000008c770ad6fd20000000004616507d7c100000000049648a6fb4100000000063ff1be5e2100000000006f6278918d00000000014928458cbe000000000199356c2acc000000000179abfd09000000000001648d8089000000000001ec664092000000000003a219808c000000000003dde1e680000000000004ad30f30000000000000fb761860000000000000f2d00000000000000000db00000000000000000003000000000000000002f34000000000000000039d20000000000000000125a00000000000000000c0c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   3308, 1⟩
set_option maxHeartbeats 1000000 in
lemma r9800 : Ready s9800 := extend r9600 s9800 (by decide +kernel)

def s10000 : Stamp :=
  ⟨5000,
   0xcfff3000000000000001dffff800000000000003fffffc00000000000003fffffc0000000000000ffffffcc000000000000ffffffff80000000000cffffffff80000000001ffffffdff80000000003fffffffffc0000000003fffffffffe0000000001fffffffffe0000000006fffffffff8000000000efffffffffc000000001ffffffffffc000000001ffffffffff0000000000ffffffffff80000000037fffffffff8000000007ffffffffe7000000000f9ffffffff6000000000ffffffffff80000000007effffffff80000000007ffffffffe0000000000fffffffffec000000000ffffffffffe0000000007ffffffffff0000000007dfffffffff0000000007ffffffffff0000000003ffffffffff0000000003fffffffffe0000000003fffffffecc0000000003ffffff1f000000000003ffffff9f000000000003ffffff9e000000000003ffffff8c000000000003ffffff80000000000007ff71f70000000000000fff61860000000000000fff00000000000000000ff800000000000000000ff800000000000000003ffc00000000000000003ffe00000000000000001e7e00000000000000000c1c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcfff30000000000000019003c800000000000002c0031c00000000000002120094000000000000080e00acc000000000000e6c1044b80000000000cd28dece500000000001c705734dd00000000002ae2795f10400000000022ebf6cf46e0000000001bbe2db56ba000000000687944768a0000000000c160c8d803c00000000166e20c9dab40000000011ec84e3635000000000082769bd4a7800000000325b813a43680000000046f3df335a30000000008854606ae96000000000811ef018b380000000004213cbff98800000000064327fccf40000000000bcd23bb634c0000000008c770ad6fd20000000004616507d7c100000000049648a6fb4100000000063ff1be5e2100000000006f6278918d00000000014928458cbe000000000199356c2acc000000000179abfd09000000000001648d8089000000000001ec664092000000000003a219808c000000000003dde1e680000000000004ad30f30000000000000fb761860000000000000f2d00000000000000000db00000000000000000003000000000000000002f34000000000000000039d20000000000000000125a00000000000000000c0c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   2824, 0⟩
set_option maxHeartbeats 1000000 in
lemma r10000 : Ready s10000 := extend r9800 s10000 (by decide +kernel)

def s10200 : Stamp :=
  ⟨5100,
   0xcfff3000000000000001dffff800000000000003fffffc00000000000003fffffc0000000000000ffffffcc000000000000ffffffff80000000000cffffffff80000000001ffffffdff80000000003fffffffffc0000000003fffffffffe0000000001fffffffffe0000000006fffffffff8000000000efffffffffc000000001ffffffffffe000000001fffffffffff000000000fffffffffff8000000037ffffffffff800000007ffffffffe7fc0000000f9ffffffff7f00000000ffffffffffbf800000007effffffff9f800000007ffffffffe0f00000000fffffffffec600000000ffffffffffe0000000007ffffffffff0000000007dfffffffff0000000007ffffffffff0000000003ffffffffff0000000003fffffffffe0000000003fffffffecc0000000003ffffff1f000000000003ffffff9f000000000003ffffff9e000000000003ffffff8c000000000003ffffff80000000000007ff71f70000000000000fff61860000000000000fff00000000000000000ff800000000000000000ff800000000000000003ffc00000000000000003ffe00000000000000001e7e00000000000000000c1c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcfff30000000000000019003c800000000000002c0031c00000000000002120094000000000000080e00acc000000000000e6c1044b80000000000cd28dece500000000001c705734dd00000000002ae2795f10400000000022ebf6cf46e0000000001bbe2db56ba000000000687944768a0000000000c160c8d802400000000166e20c9da8e0000000011ec84e3633900000000082769bd4a2380000000325b813a434c0000000046f3df335a09c00000008854606ae95500000000811ef018b3b7800000004213cbff98968000000064327fccf40f00000000bcd23bb634c6000000008c770ad6fd20000000004616507d7c100000000049648a6fb4100000000063ff1be5e2100000000006f6278918d00000000014928458cbe000000000199356c2acc000000000179abfd09000000000001648d8089000000000001ec664092000000000003a219808c000000000003dde1e680000000000004ad30f30000000000000fb761860000000000000f2d00000000000000000db00000000000000000003000000000000000002f34000000000000000039d20000000000000000125a00000000000000000c0c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   2498, 0⟩
set_option maxHeartbeats 1000000 in
lemma r10200 : Ready s10200 := extend r10000 s10200 (by decide +kernel)

def s10400 : Stamp :=
  ⟨5200,
   0xcfff3000000000000001dffff800000000000003fffffc00000000000003fffffc0000000000000ffffffcc000000000000ffffffff80000000000cffffffff80000000001ffffffdff80000000003fffffffffc0000000003fffffffffe0000000001fffffffffe0000000006fffffffff8000000000efffffffffc000000001ffffffffffe000000001fffffffffff000000000fffffffffff8000000037ffffffffffc00000007ffffffffe7fe0000000f9ffffffff7ff0000000ffffffffffbff80000007effffffff9ff80000007ffffffffe0ff0000000fffffffffec7f0000000ffffffffffe3f80000007ffffffffff1f80000007dfffffffff0f00000007ffffffffff0600000003ffffffffff0000000003fffffffffe0000000003fffffffecc0000000003ffffff1f000000000003ffffff9f000000000003ffffff9e000000000003ffffff8c000000000003ffffff80000000000007ff71f70000000000000fff61860000000000000fff00000000000000000ff800000000000000000ff800000000000000003ffc00000000000000003ffe00000000000000001e7e00000000000000000c1c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcfff30000000000000019003c800000000000002c0031c00000000000002120094000000000000080e00acc000000000000e6c1044b80000000000cd28dece500000000001c705734dd00000000002ae2795f10400000000022ebf6cf46e0000000001bbe2db56ba000000000687944768a0000000000c160c8d802400000000166e20c9da8e0000000011ec84e3633900000000082769bd4a2380000000325b813a434e4000000046f3df335a08e00000008854606ae95390000000811ef018b3b2380000004213cbff9894d800000064327fccf40ca0000000bcd23bb634c5600000008c770ad6fd23780000004616507d7c116800000049648a6fb410f000000063ff1be5e2106000000006f6278918d00000000014928458cbe000000000199356c2acc000000000179abfd09000000000001648d8089000000000001ec664092000000000003a219808c000000000003dde1e680000000000004ad30f30000000000000fb761860000000000000f2d00000000000000000db00000000000000000003000000000000000002f34000000000000000039d20000000000000000125a00000000000000000c0c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   2016, 0⟩
set_option maxHeartbeats 1000000 in
lemma r10400 : Ready s10400 := extend r10200 s10400 (by decide +kernel)

def s10600 : Stamp :=
  ⟨5300,
   0xcfff3000000000000001dffff800000000000003fffffc00000000000003fffffc0000000000000ffffffcc000000000000ffffffff80000000000cffffffff80000000001ffffffdff80000000003fffffffffc0000000003fffffffffe0000000001fffffffffe0000000006fffffffff8000000000efffffffffc000000001ffffffffffe000000001fffffffffff000000000fffffffffff8000000037ffffffffffc00000007ffffffffe7fe0000000f9ffffffff7ff0000000ffffffffffbff80000007effffffff9ffc0000007ffffffffe0ffe000000fffffffffec7ff000000ffffffffffe3ff8000007ffffffffff1ff8000007dfffffffff0ff0000007ffffffffff07f0000003ffffffffff03f8000003fffffffffe01f8000003fffffffecc00f0000003ffffff1f000060000003ffffff9f000000000003ffffff9e000000000003ffffff8c000000000003ffffff80000000000007ff71f70000000000000fff61860000000000000fff00000000000000000ff800000000000000000ff800000000000000003ffc00000000000000003ffe00000000000000001e7e00000000000000000c1c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcfff30000000000000019003c800000000000002c0031c00000000000002120094000000000000080e00acc000000000000e6c1044b80000000000cd28dece500000000001c705734dd00000000002ae2795f10400000000022ebf6cf46e0000000001bbe2db56ba000000000687944768a0000000000c160c8d802400000000166e20c9da8e0000000011ec84e3633900000000082769bd4a2380000000325b813a434e4000000046f3df335a08e00000008854606ae95390000000811ef018b3b2380000004213cbff9894e400000064327fccf40c8e000000bcd23bb634c5390000008c770ad6fd23238000004616507d7c114b80000049648a6fb410c900000063ff1be5e2105500000006f6278918d03480000014928458cbe016800000199356c2acc00f000000179abfd09000060000001648d8089000000000001ec664092000000000003a219808c000000000003dde1e680000000000004ad30f30000000000000fb761860000000000000f2d00000000000000000db00000000000000000003000000000000000002f34000000000000000039d20000000000000000125a00000000000000000c0c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   1854, 1⟩
set_option maxHeartbeats 1000000 in
lemma r10600 : Ready s10600 := extend r10400 s10600 (by decide +kernel)

def s10800 : Stamp :=
  ⟨5400,
   0xcfff3000000000000001dffff800000000000003fffffc00000000000003fffffc0000000000000ffffffcc000000000000ffffffff80000000000cffffffff80000000001ffffffdff80000000003fffffffffc0000000003fffffffffe0000000001fffffffffe0000000006fffffffff8000000000efffffffffc000000001ffffffffffe000000001fffffffffff000000000fffffffffff8000000037ffffffffffc00000007ffffffffe7fe0000000f9ffffffff7ff0000000ffffffffffbff80000007effffffff9ffc0000007ffffffffe0ffe000000fffffffffec7ff000000ffffffffffe3ff8000007ffffffffff1ffc000007dfffffffff0ffe000007ffffffffff07ff000003ffffffffff03ff800003fffffffffe01ff800003fffffffecc00ff000003ffffff1f00007f000003ffffff9f00003f800003ffffff9e00001f800003ffffff8c00000f000003ffffff80000006000007ff71f70000000000000fff61860000000000000fff00000000000000000ff800000000000000000ff800000000000000003ffc00000000000000003ffe00000000000000001e7e00000000000000000c1c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcfff30000000000000019003c800000000000002c0031c00000000000002120094000000000000080e00acc000000000000e6c1044b80000000000cd28dece500000000001c705734dd00000000002ae2795f10400000000022ebf6cf46e0000000001bbe2db56ba000000000687944768a0000000000c160c8d802400000000166e20c9da8e0000000011ec84e3633900000000082769bd4a2380000000325b813a434e4000000046f3df335a08e00000008854606ae95390000000811ef018b3b2380000004213cbff9894e400000064327fccf40c8e000000bcd23bb634c5390000008c770ad6fd23238000004616507d7c114e40000049648a6fb410c8e0000063ff1be5e2105390000006f6278918d032f8000014928458cbe015380000199356c2acc00d100000179abfd09000059000001648d8089000034800001ec664092000016800003a219808c00000f000003dde1e680000006000004ad30f30000000000000fb761860000000000000f2d00000000000000000db00000000000000000003000000000000000002f34000000000000000039d20000000000000000125a00000000000000000c0c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   1370, 0⟩
set_option maxHeartbeats 1000000 in
lemma r10800 : Ready s10800 := extend r10600 s10800 (by decide +kernel)

def s11000 : Stamp :=
  ⟨5500,
   0xcfff3000000000000001dffff800000000000003fffffc00000000000003fffffc0000000000000ffffffcc000000000000ffffffff80000000000cffffffff80000000001ffffffdff80000000003fffffffffc0000000003fffffffffe0000000001fffffffffe0000000006fffffffff8000000000efffffffffc000000001ffffffffffe000000001fffffffffff000000000fffffffffff8000000037ffffffffffc00000007ffffffffe7fe0000000f9ffffffff7ff0000000ffffffffffbff80000007effffffff9ffc0000007ffffffffe0ffe000000fffffffffec7ff000000ffffffffffe3ff8000007ffffffffff1ffc000007dfffffffff0ffe000007ffffffffff07ff000003ffffffffff03ff800003fffffffffe01ffc00003fffffffecc00ffe00003ffffff1f00007ff00003ffffff9f00003ff80003ffffff9e00001ff80003ffffff8c00000ff00003ffffff80000007f00007ff71f700000003f8000fff618600000001f8000fff00000000000070000ff800000000000060000ff800000000000000003ffc00000000000000003ffe00000000000000001e7e00000000000000000c1c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   0xcfff30000000000000019003c800000000000002c0031c00000000000002120094000000000000080e00acc000000000000e6c1044b80000000000cd28dece500000000001c705734dd00000000002ae2795f10400000000022ebf6cf46e0000000001bbe2db56ba000000000687944768a0000000000c160c8d802400000000166e20c9da8e0000000011ec84e3633900000000082769bd4a2380000000325b813a434e4000000046f3df335a08e00000008854606ae95390000000811ef018b3b2380000004213cbff9894e400000064327fccf40c8e000000bcd23bb634c5390000008c770ad6fd23238000004616507d7c114e40000049648a6fb410c8e0000063ff1be5e2105390000006f6278918d03238000014928458cbe014e40000199356c2acc00c8e0000179abfd09000053900001648d8089000032f80001ec664092000015380003a219808c00000d100003dde1e680000005900004ad30f30000000388000fb761860000000168000f2d00000000000030000db00000000000006000003000000000000000002f34000000000000000039d20000000000000000125a00000000000000000c0c0000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000,
   886, 1⟩
set_option maxHeartbeats 1000000 in
lemma r11000 : Ready s11000 := extend r10800 s11000 (by decide +kernel)

-- Packed intermediate boards for splitting the longest runs.
def b12_1 := unpack 552 0x39803fd00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff3399f997b1910309a38d0109ef8f03095f8f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f0508b18e0309478f7d08b18e2109478f4108b18f2108478e1d09b18d0d0a858a0109b387330c1f08857b030ac90d4780030abd081b0b5f80bd08ab08ff095d7d2309c908210a317d19092f09fb09157f0709fd087d08b17b0b0cb30837086b7d2b0917093d0ad97d4d0b0f0817087d780108430c5309597b010c9108650abb7b070cd309d909c77a070911145b7a010a21084f0be783f108ff088b08ad80010893082309f57f0109d108a5093d7f0109f109b90819831908270d918503085b0a51850109e709298605094908318a110911913f0af389010803099d8805089109890f037d810c2d103f08c36b010c0908e3128d08c95d030f070bf9098d08810987080761f3080108a70dc1094108e709e5590109c10dbb08050a930a1f0a515c010a970b4d0a3708070c390bf962af08c10d6d08750a4308c508115a0108190ea70d9509250afb08755e3f0853097b089b081508f7087f088d5b030889094308f5080708c708cd09df6215084f08e10b010a77083f0a015e010b6108a308f30d570ae9089f61090895086308e708f109ab0e5f6039084d0a2f08870a370a5109615b0108e108450915095f08110a0908e35d05086108dd0b7d08b30a8d0a0108575a090a3509cf087908790ad908d508bd5c0f084f08c30a55089108f70b9d085f55030aed085f089908fb085108bb09d1096353030957083f08d709bf09b9095b08150ac1530b093309a90a010841085708f3086909b9541108bd087f084709ab089b085108430b295101081d087b082108c508430b29098b0b1953010861085f08a308dd0b0f09f308db082d581508af0a2108cb0b070a05089f09a757090a3d0969085f1031085b0e615709089109490c9f09010805086508895701080908670f750a050d050a4957050af708990961081f0881080b0da35c71082d0a2f0a910813097109156349092b0a8f0a9d0c530a1f6103098b081711c50da7096d698b08650f0109070833081b672308f71621133f66190857160f13036c4b2b03620109f19003088d979397335500ff00ff00ff00ff00ff00ff00ff00
def b274_1 := unpack 1044 0x3c90fc92dc94bc935c953c1030865c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813670308ff50010ae55c1908ff0901540708135a19090f0a0308d34a010ae5570b0b090a010b274a070813597908410d0b091148010ae5571708ed088108a108c14a070813530b085f09c109b7094149010ae551070aeb092308b709d74c070813510709610aa70825085f4b010ae54e0109b7086f088908ab0ab348070813541908cb092708c70c4946010ae54f05080509fd09c7080f0847480708134a0109a90b2b090909b1082547010ae5490108b70947089509c108f34e0708134d03085b08b708b108b3087d4a010ae54b05091f0873084d09e308854c0708134d330ba10c9908eb08ab4b010ae548110871082d0aeb09e308e54e070813471d08bb099f080508590a594d010ae547110833084b09b7096508a35007081344010b3708a3082f093108474f010ae5471509750ab30ce1093d520708134533087b08d3098108ed084551010ae53f01088b090909fd0a790a1f54070813420509d50827090709f3084752010ae5410508e50a3d09d1082f0845550708133c0108010a610823083309a358010ae53b0109450869098709b9095b5a0708134ab50925094b096f5a010ae53c15089b08b709f90a4508295a07081338050c2d096d08b1080f0a3158010ae53b45086f09bb08cb08850a855b0708133501083f093308af0a0f0ca75b010ae539250961086308ed08b308075f070813361108bf0827085708c3083361010ae535130d5308510e03690708133019082b09e908e776010ae52b0308010d05095b780708132c1709450b1309e176010ae52d4708070b6d0871790708132d43088309b1088179010ae52a0709fd08f1091f7d070813260508bf08f30ad57f010ae51703115508a308f9085f810708130d330a090a0108c30bab0b0380010ae50dff0a210a030a0b088f0a118871083109cd08e1090109c10afd08e30833832708290915088508410a7b08dd09930a2980070a4d090908070d27082d0989086308c7810908cb0b4f08270a0908830a0f085f082f81070813089f0c4b0a1f0809088309e508bf80010ae5084f0a2d0825088909950b43095582070b93087d09bd08c70f05088d0b2d840908cb081109b7097b09f108a5084508b3897108350a1f08af0b4f086f09a3088b850108390ea509050adb0843097d085f89070be908e90c8d0951086108f108d78701097709c309ff0cd9086d085b09d18b07097b08d309ad089d08e5088d0bb38a010a0b084b0a91092509b5092b09e98c0d096f08c30951088d0ae109c1087988010a89094d0a370a15089b093f086d88010947083f09b7086908830c5909e18a0108730aaf08290b4f09fb0e518c0108070a47080d0929087108010ab38c070bcb080708cd09e9081308eb087d90730a0f08fb0a39089b080d0a3f8d01080f089d0b6d083d0825080b08639339088508c10801080109870b03920108d9084b08bb0a37099da0030b23099309b70a19a30708bb0ae10ab709e3a40708990b570aa90aa59d01080309df0a9108ed08a7a00b0937096508550d3fa6830a3b09bbaf010833094f08c9b5330ac30969bf2f0ac1bf7309c1bd090bb1c035081dbf03089fc793c3037800ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b274_2 := unpack 1503 0x2bc977c94dc9bbc1030895c10708d3bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813bf010ae5c1070813670308ff50010ae55c1908ff0901540708135a1909090a0308d34a010ae5570b0a350b010b274a070813560f0aa10e0b091148010ae5560b08df098108a108c14a070813530b09b708c109b7094149010ae5543908fb082308b709d74c070813510709750aa70825085f4b010ae54e0109bb086f088908ab0ab34807081351030bbb092708c70c4946010ae54f0508bd09fd09c7080f0847480708134a0109bd0b2b090909b1082547010ae54a03086b08e7089509c108f34e07081353d70a3708bd08b3087d4a010ae54b0509190883085309e308854c07081349030831085f0bbd08eb08ab4b010ae5440108170bf708dd0ce308e54e070813471d08bb086709fd08590a594d010ae547110833095309c9086508a35007081344010b3709af085d083108474f010ae5450509fd080d08910821093d52070813441908cf09eb085f092d084551010ae53f01088f0bb109e508110a1f54070813441508b309d108f708d3084752010ae5420b08c9084708770acf0845550708133c01090b08c50993082709a358010ae53b0108270a7d08f709a1095b5a070813420508b5093d094b096f5a010ae53c1508ab08cd09190a4508295a07081338050a1309050ad1080f0a3158010ae535010b8509bd0b4b08850a855b0708133501096909730845090f0ca75b010ae534010abd0c17085d08b308075f07081332010b8d082509fb08e3083361010ae5340908bd0cf708c1080369070813327108950861092974010ae52e110a9309f309397707081328010947084f0823080776010ae52b11081f0ddd08e9790708132d43088309ad08cb79010ae5280108df08bf09d7087f78070813270b087f08e7089f0a4176010ae5170312ab084708f508490887780708130d330a090c070cc509b9083f08c577010ae50dff0a210a03090508c70b7108238071083109cd08e10c0b0c4f08d308b108857f2708290a2b09150d8f09f709a7089308f17c070a4d090908070d27082d0989095b0b817d0908cb0b4f08270a0908830eed08f908757d070813089f0c4b0a1f09130a01092f082d82270aa908e108990ab10aa50ac50b2183070b93087d09e108c7132d0889089185270ab1081308f30b630bcb0cfb0801867108350a7309d70a6708af0b1b0ab1810108390a0108eb0adb09d708db08f30a178407081d095709a109c508fd0853089509e78301097709c10903097b0b5d0b310ac5850108cf087708a3081909b1093108f509f786010d5908970be108fd08ff082f0a058803099b083d0a130ae908750975084b8c090a41088909eb08910a9b088f0817880108230da108b7083d090d08cf0a858d17095708f708f908c108d308e309318a010a1d08dd081b0aa70a53083f08e18b070bcb0967086308b509dd08e9080d8f730ddf08070859096709070a758a010b7d082108af094b089909dd08678e070d0508b9088d09f109490b538f01081908490807093f096d085f08518f010825087b083308b3081f083d0907920f08db083309170ac9096f0a99930f08cf0d59080908cd082508d18f0108ad0b5d0a5908730ddb086994650bfb089108bb098708d9083d8f070d91089f09e70a9f084b08c3900709f7099908550bc5097109c39205080308210b730a9308cda48708210909098d09c39b0509010fcd08ef0ce39a0108c10d2d0ccd0801a001080f0c45099f0881aa79080f0cd1098fb2790a350813b70108e70a75bf010985c72dc7031500ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b274_3 := unpack 1806 0x3cb33c50b0813bc010d19c2370b13bdbf0c79b81709a90803b71308c70817b9350d95b80508670badb30109570bf9b4010a570a8bbc930c17b70309970873c0470881be090a47c135089fc1230815c11d08f3c01f09cbc11308abc00b0973c011094bc1110833bf0f0a2bc01309e3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010defc123081fbc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813bc010de5c1230813670308ff4d010de55c1908ff0901542308135a1909090a0308d347010de5570b0a350b010b274a230813560f0aa10e0b091145010de5560b08df098108a108c14a230813530b09b708c109b7094146010de5543908fb082308b709d74c230813510709750aa70825085f48010de54e0109bb086f088908ab0ab34823081351030bbb092708c70c4943010de54f0508bd09fd09c7080f0847482308134a0109bd0b2b090909b1082544010de54a03086b08e7089509c108f34e23081353d70a3708bd08b3087d47010de54b0509190883085309e308854c23081349030831085f0bbd08eb08ab48010de5440108170bf708dd0ce308e54e230813471d08bb086709fd08590a594a010de547110833095309c9086508a35023081344010b3709af085d083108474c010de5450509fd080d08910821093d52230813441908cf09eb085f092d08454e010de53f01088f0bb109e508110a1f54230813441508b309d108f708d308474f010de5420b08c9084708770acf0845552308133c01090b08c50993082709a355010de53b0108270a7d08f709a1095b5a230813420508b5093d094b096f57010de53c1508ab08cd09190a4508295a23081338050a1309050ad1080f0a3155010de535010b8509bd0b4b08850a855b2308133501096909730845090f0ca758010de534010abd0c17085d08b308075f23081332010b8d082509fb08e308335e010de5340908bd0cf708c1080369230813327108950861092971010de52e110a9309f309397723081328010947084f0823080773010de52b11081f0ddd08e9792308132d43088309ad08cb76010de5280108df08bf09d7087f78230813270b087f08e7089f0a4173010de5170312ab084708f508490887782308130d330a090c070cc509b9083f08c574010de50dff0a210a03090508c70b71082377010931083109cd08e10c0b0c4f08d308b108857701080708290a2b09150d8f09f709a7089308f17c230a4d090908070d27082d0989095b0b817d4108cb0b4f08270a0908830eed08f908757d230813089f0c4b0a1f09130a01092f082d7a0108070aa908e108990ab10aa50ac50b2183230b93087d09e108c7132d088908917d0108070ab1081308f30b630bcb0cfb08017d01093108350a7309d70a6708af0b1b0ab17e010b390a0108eb0adb09d708db08f30a178423081d095709a109c508fd0853089509e780010c7709c10903097b0b5d0b310ac582010bcf087708a3081909b1093108f509f78301080f085908970be108fd08ff082f0a058811093b083d0a130ae908750975084b8e9b08c1088909eb08910a9b088f081786010a370da108b7083d090d08cf0a858d81095708f708f908c108d308e309318c23081d08dd081b0aa70a53083f08e18c250acb0967086308b509dd08e9080d8f830ddf08070859096709070a758d1f087d082108af094b089909dd08678f190c0508b9088d09f109490b53979908490807093f096d085f08519799087b083308b3081f083d090790050a1b083309170ac9096f0a998f07095508bf0859080908cd082508d1925d083d08430a5908730ddb08698b010a450a73085108bb098708d9083d8c01080108bf081509e70a9f084b08c38d01092109dd0b150bc5097109c38f070a3d0a390a730a9308cd9b5509a108130909098d09c39b23088f08d508cd08ef0ce39f9f0887084d0ccd0801a361083709dd099f0881a00108c10aef0cd1098fa201082108f90a350813aec3090108e70a75bf010985c72dc7031500ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b274_4 := unpack 1804 0x3fc981c0010907bf010907ba030d81c09308a5be430bf7b60108010877b7010a6508f7ba2108910851b3010a150c21b3010b510a11b3010add0bb9b725080109c5b7250883082db40108310905b801093109f9b70108070a11bc230c01b801080708a9c03909b1b805088f0991b80f08510951b91d08cf0811b5010ac30a51b6170b0f0811b3070b030b51b101080308070811b63f08230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b57c0830889bf23080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080bbc010de3c123080b670308ff4d010de35c1908ff09015423080b5a1909090a0308d347010de3570b0a350b010b274a23080b560f0aa10e0b091145010de3560b08df098108a108c14a23080b530b09b708c109b7094146010de3543908fb082308b709d74c23080b510709750aa70825085f48010de34e0109bb086f088908ab0ab34823080b51030bbb092708c70c4943010de34f0508bd09fd09c7080f08474823080b4a0109bd0b2b090909b1082544010de34a03086b08e7089509c108f34e23080b53d70a3708bd08b3087d47010de34b0509190883085309e308854c23080b49030831085f0bbd08eb08ab48010de3440108170bf708dd0ce308e54e23080b471d08bb086709fd08590a594a010de347110833095309c9086508a35023080b44010b3709af085d083108474c010de3450509fd080d08910821093d5223080b441908cf09eb085f092d08454e010de33f01088f0bb109e508110a1f5423080b441508b309d108f708d308474f010de3420b08c9084708770acf08455523080b3c01090b08c50993082709a355010de33b0108270a7d08f709a1095b5a23080b420508b5093d094b096f57010de33c1508ab08cd09190a4508295a23080b38050a1309050ad1080f0a3155010de335010b8509bd0b4b08850a855b23080b3501096909730845090f0ca758010de334010abd0c17085d08b308075f23080b32010b8d082509fb08e308335e010de3340908bd0cf708c108036923080b327108950861092971010de32e110a9309f309397723080b28010947084f0823080773010de32b11081f0ddd08e97923080b2d43088309ad08cb76010de3280108df08bf09d7087f7823080b270b087f08e7089f0a4173010de3170312ab084708f5084908877823080b0d330a090c070cc509b9083f08c574010de30dff0a210a03090508c70b7108237c230cb109cd08e10c0b0c4f08d308b108857701080708190a2b09150d8f09f709a7089308f17c230a2d090908070d27082d0989095b0b817d4108c70b4f08270a0908830eed08f908757d23080b089f0c4b0a1f09130a01092f082d7a0108070a6908e108690ab10aa50ac50b2183230b53087d09bd08c7132d088908917d0108070a71092b08730a6f0bcb0cfb080182230ccd0a1f08af0b4f08af0b1b0ab1844108df0ba50d650a3708db08f30a178423080708bd08210ae109810853089509e7878308870b6f08fb08c508670b310ac582010a65083d083509f9082b08710a1509f7882108f3084b08250c090ac1083f0a05892308db100d098b0b73099d084b880308670a1b09bb0ae90ca3089d0897870508b3088f0f7308fd08ff0a3308f58603087708570811084f08c509fb08e1085d88070a7f087108eb099f093b08450b6f870108a908cb0c39099108f10a1108478a01089f0a190a1f08df089b0d7108e58b0b081f09bf094b096b088b0991098591d30cc108430861090d09d30821943b0bc109b10bcf084d0bb194030b1f093b095b09ef0e1b993d08ed083d095b08bb088b08d39507089b08bd0aef0875082f093d910109050a75091b08bd099d094999b108b1085f0b5d088f0bcf94010a1f08d108b70839a7010833084b0a510821ac330aff0ab30831b62f09510809b303089d0c8fb709097bc36b08f1c00f09c9c00b08cdbf0308f3c733a800ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b274_5 := unpack 2107 0x3fc981c0010907bf010907ba030d81c09308a5be430bf7b60108010877b7010a6508f7ba2108910851b3010a150c21b3010b510a11b3010add0bb9b725080109c5b7250883082db40108310905b801093109f9b70108070a11bc230c01b801080708a9c03909b1b805088f0991b80f08510951b91d08cf0811b5010ac30a51b6170b0f0811b3070b030b51b101080308070811b63f08230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51b90108070811be230b51640308ff4d010807081156030b01090154230b5154030b010b0308d3470108070811562d08010b010b274a230b51530f0bfd0d0b09114501080708115417084d088108a108c14a230b51500b087b09c109b709414601080708114e070ac3092308b709d74c230b514e0709a10aa708e5085f4801080708114b0109d7086f088908ab0ab348230b514e050ae508890ac70c494301080708114b030b1508fb0827080f084748230b51470109090b2b093909b1082544010807081146010817082308c70ac108f34e230b51490b08ad08db093108b3087d4701080708114501094308ef0bad09e308854c230b5146050ac5090f081908eb08ab480108070811493709250d7b09e308e54e230b51440308bb0995082d08590a594a010807081144090833084109d7096508a350230b5140010c3708930983083108474c01080708114203099d0853084f0861093d52230b513f0508cf0be3087109ed08454e01080708113e0708010849083d0ae90a1f54230b513c010a3f08b70a030a7308474f01080708113e0508250a4309d7082f084555230b512e330d01088708e10873083309a35501080708112ef9128b08af0ad709b9095b5a230b51250109c71005083b0a15094b096f5701080708112403098d0801086108e50d790a4508295a230b5125171457088f099d08b1080f0a315501080708112003095f0e21090909e908cb08850a855b230b511f0508b10b01082f082709c70a0f0ca75801080708111c0309470f09084908a10bed08b308075f230b511b0508b10c010a6f0a67081708c308335e01080708111803094711130c27099d0e0369230b51170508b10b030a9508b70977740108070811140309470b0308010d13093978230b51136508b10e1709450c8b0891730108070811103f09471147080709250a7179230b510f5908b11343088309c908817601080708110b090a47120709fd08fd091f7d230b510a3509b1100508bf08f30ad57c0108070b8908f3093b115508a308f9085f7c010a61098d088909290a0108c30bab0b03848308890d9708a10a030a0b088f0a117f010a61085108bd0861090109c10afd08e308337b01080709150889088508410a7b08dd09930a2980230a09094b08070d27082d0989086308c77b010df509170ba70a0908830a0f085f082f85e50879088d084b0a1f0809088309e508bf7c05088f084d0839082d0825088909950b4309557c0f08510953087d09bd08c70f05088d0b2d7c07087308c7081109b7097b09f108a5084508b37c010ac30bcd0a1f08af0b4f086f09a3088b7f17090308df0ba509050adb0843097d085f7e070b030b3d08e90c8d0951086108f108d77c0108030de108c309ff0cd9086d085b09d1833f0823095308d309ad089d08e5088d0bb38c2108f3084b0a91092509b5092b09e98d8f086f08c30951088d0ae109c108798a1b0839094d0a370a15089b093f086d880b09cf083f09b7086908830c5909e18a1b08bb0aaf08290b4f09fb0e518a070a7f0a47080d0929087108010ab3870108a908cb080708cd09e9081308eb087d8801089f0a0f08fb0a39089b080d0a3f8d05088f089d0b6d083d0825080b08639369088508c10801080109870b03920108d9084b08bb0a37099da0030b23099309b70a19a30708bb0ae10ab709e3a40708990b570aa90aa59d01080309df0a9108ed08a7a00b0937096508550d3fa6830a3b09bbaf010833094f08c9b5330ac30969bf2f0ac1bf7309c1bd090bb1c035081dbf03089fc793c3037800ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def b323_1 := unpack 732 0x3b02bae77ae4daebba6030895a60708d3a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5a6070813a4010ae5610f45070813612143010ae558010907450708134f03091b088744010ae54d0f091908a14807081348010bc30a8547010ae548050bf30a7149070813470708930d3148010ae5484f0a4b09194b070813310f116308e5085708c94a010ae531210ac30a9f0b5909654d0708132a010b49095d088f092909494c010ae52f4508131065081b08dd4f0708132f5f0e3308030a7308f14d010ae5280109570abf08a30b8d08515007081327030861081b0cf50841091950010ae5260508b30a37085108050ac75407081323030a850923086b09a3087955010ae5230b09cf0a5d08c108ad0941570708131f030a8f08f1087f080b0dc556010ae51a07081b081308670a7b080908155a0708131b37092f090f08090a4f09455c010ae51817080b098108d7087308ef086b5d07081313010a6508e30a4308a9090708555c010ae512010a190d930921096508876307081311010ab10b09081109790b2162010ae5179d0aa70859088508c1082d650708131549084f093f085708930a8964010ae50d0308470a79097108f908150817660708130b030969081b0b79081508a10acd63010ae50e59088909710827094f090308c9640308890881094b099d08c50c590bfd08cd692709530aa10b47087f0a1d0b4108336c71083f0b250833096d0ef30e33680108390af70c8f0d8389710bc10a51083308398301097309670c5f0dc78507092509370cab088786010afb086b0bf50bdf88070a2709b90c4b08818501083508eb080f089b0941881109c70c89082d0881871f098508610df508d984030881098308010887089588130ec708250ea18a1908bd08590839081f90050cc70a3909ef9225096d0a7f085d88030c4b0815088f094787030a0909570aaf09858a2d08bf0841095508798d4908fb08fb099d08d78b1508b30a4d080d08458a0309ed08b111e78b17086d08c11127890509790a190e038f2708c309c99d4708af08a59c21080d08e39d11081708819b0308f30a819c0508eb08b19d07081708d39c01094909819d03082308b5a40f08e7ac33c400ff00ff00ff00ff00ff00ff00ff00ff00

/- Combine the singleton masks by a balanced tree of unions. Every leaf
   has its own kernel computation. In check, the arguments after the shared
   checkpoint are the index, width, pitch, two shifts and number of pairs
   of moves. The final move is horizontal. -/
set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 50000 in
lemma complete : Covered 0x2200a88aa005540500150020a02828a800005015550000200a8aa80045500011500a02008a82001040011450 :=
  (union
    (union
    (union
    (union
    (union
    (union
    (one (check r8800 4 93 93 4185 838 3590 (by decide +kernel)))
    (one (check r5200 6 80 80 2880 321 187 (by decide +kernel))))
    (union
    (one (check r3000 10 80 80 2000 81 656 (by decide +kernel)))
    (one ((
                      have g12_1 : Good 151 152 7960 b12_1 7036 23345 1 1 :=
                        lastPart _ _ _ _ _ _ _ _ (by decide +kernel)
                      have g12_0 : Good 151 152 18520 (duo 152 5610 2571 s1600.bits) (addr 152 5610 s1600.pos) (addr 152 2571 s1600.pos) s1600.dir s1600.dir :=
                        link 1760 _ _ _ _ _ g12_1 (by decide +kernel)
                      certify r1600 12 151 152 5610 2571 18520 (by decide +kernel) g12_0)))))
    (union
    (union
    (one (check r200 16 80 80 1040 81 100 (by decide +kernel)))
    (one (check r1400 30 80 80 80 1361 188 (by decide +kernel))))
    (union
    (one (check r5000 36 82 82 738 3035 3550 (by decide +kernel)))
    (union
    (one (check r8600 49 171 170 12881 6764 3770 (by decide +kernel)))
    (one (check r4000 55 112 112 3472 787 2861 (by decide +kernel)))))))
    (union
    (union
    (union
    (one (check r2000 57 92 92 1932 95 976 (by decide +kernel)))
    (one (check r1400 59 80 80 1360 83 129 (by decide +kernel))))
    (union
    (one (check r0 63 80 80 720 83 90 (by decide +kernel)))
    (one (check r400 73 80 80 80 1043 558 (by decide +kernel)))))
    (union
    (union
    (one (check r4400 81 80 80 80 2323 157 (by decide +kernel)))
    (one (check r8400 83 85 85 765 3488 933 (by decide +kernel))))
    (union
    (one (check r9400 92 132 132 6513 1238 1718 (by decide +kernel)))
    (union
    (one (check r8800 94 94 94 4230 851 2461 (by decide +kernel)))
    (one (check r5200 96 86 86 3096 349 5646 (by decide +kernel))))))))
    (union
    (union
    (union
    (union
    (one (check r4200 100 82 82 2050 87 242 (by decide +kernel)))
    (one (check r200 116 80 80 80 725 16 (by decide +kernel))))
    (union
    (one (check r200 118 80 80 80 1045 130 (by decide +kernel)))
    (one (check r1000 120 80 80 80 1365 243 (by decide +kernel)))))
    (union
    (union
    (one (check r1600 122 80 80 80 1685 695 (by decide +kernel)))
    (one (check r4400 126 80 80 80 2325 147 (by decide +kernel))))
    (union
    (one (check r8600 139 91 91 4459 1190 5230 (by decide +kernel)))
    (union
    (one (check r5200 141 86 86 3096 351 139 (by decide +kernel)))
    (one (check r5000 143 85 85 2720 347 170 (by decide +kernel)))))))
    (union
    (union
    (union
    (one (check r4200 145 84 84 2352 343 4898 (by decide +kernel)))
    (one (check r1600 147 80 80 1680 87 768 (by decide +kernel))))
    (union
    (one (check r200 151 80 80 1040 87 123 (by decide +kernel)))
    (one (check r200 153 80 80 720 87 606 (by decide +kernel)))))
    (union
    (union
    (one (check r0 155 80 80 400 87 86 (by decide +kernel)))
    (one (check r1200 165 80 80 80 1367 94 (by decide +kernel))))
    (union
    (one (check r8600 184 104 104 4680 945 4219 (by decide +kernel)))
    (union
    (one (check r5200 186 106 106 5406 2023 2409 (by decide +kernel)))
    (one (check r4400 188 168 168 6216 1521 3980 (by decide +kernel)))))))))
    (union
    (union
    (union
    (union
    (union
    (one (check r4200 190 86 86 2150 95 244 (by decide +kernel)))
    (one (check r2000 192 106 106 2226 115 3975 (by decide +kernel))))
    (union
    (one (check r1600 194 81 81 1377 90 263 (by decide +kernel)))
    (one (check r600 196 81 81 1053 90 378 (by decide +kernel)))))
    (union
    (union
    (one (check r200 204 81 81 81 414 753 (by decide +kernel)))
    (one (check r200 206 81 81 81 738 62 (by decide +kernel))))
    (union
    (one (check r9200 227 183 182 18173 10904 3412 (by decide +kernel)))
    (union
    (one (check r8600 229 97 97 4369 888 8733 (by decide +kernel)))
    (one (check r5200 231 100 100 3900 711 753 (by decide +kernel)))))))
    (union
    (union
    (union
    (one (check r4400 235 88 88 2200 99 388 (by decide +kernel)))
    (one (check r2000 237 93 93 1953 104 1086 (by decide +kernel))))
    (union
    (one (check r200 243 83 83 747 94 138 (by decide +kernel)))
    (one (check r400 245 83 83 415 94 675 (by decide +kernel)))))
    (union
    (union
    (one (check r800 253 83 83 83 1090 244 (by decide +kernel)))
    (one (check r1000 255 83 83 83 1422 3054 (by decide +kernel))))
    (union
    (one (check r5000 261 90 90 360 2891 2356 (by decide +kernel)))
    (union
    (one (check r8800 272 102 102 4998 931 1031 (by decide +kernel)))
    (one ((
                      have g274_5 : Good 201 200 3753 b274_5 15142 13985 0 1 :=
                        lastPart _ _ _ _ _ _ _ _ (by decide +kernel)
                      have g274_4 : Good 201 200 7353 b274_4 7964 126185 1 0 :=
                        link 600 _ _ _ _ _ g274_5 (by decide +kernel)
                      have g274_3 : Good 201 200 10953 b274_3 133820 108501 1 1 :=
                        link 600 _ _ _ _ _ g274_4 (by decide +kernel)
                      have g274_2 : Good 201 200 15033 b274_2 107696 5195 0 0 :=
                        link 680 _ _ _ _ _ g274_3 (by decide +kernel)
                      have g274_1 : Good 201 200 20313 b274_1 66292 19559 0 0 :=
                        link 880 _ _ _ _ _ g274_2 (by decide +kernel)
                      have g274_0 : Good 201 200 30873 (duo 200 10106 2919 s8600.bits) (addr 200 10106 s8600.pos) (addr 200 2919 s8600.pos) s8600.dir s8600.dir :=
                        link 1760 _ _ _ _ _ g274_1 (by decide +kernel)
                      certify r8600 274 201 200 10106 2919 30873 (by decide +kernel) g274_0))))))))
    (union
    (union
    (union
    (union
    (one (check r5200 276 94 94 3666 671 273 (by decide +kernel)))
    (one (check r600 288 85 85 765 98 164 (by decide +kernel))))
    (union
    (one (check r400 290 85 85 425 98 229 (by decide +kernel)))
    (one (check r800 298 85 85 85 1118 630 (by decide +kernel)))))
    (union
    (union
    (one (check r1200 300 85 85 85 1458 359 (by decide +kernel)))
    (one (check r2200 302 85 85 85 1798 434 (by decide +kernel))))
    (union
    (one (check r4000 304 87 87 87 2188 171 (by decide +kernel)))
    (union
    (one (check r5000 306 92 92 368 2957 2132 (by decide +kernel)))
    (one (check r8800 317 187 186 23431 16006 4288 (by decide +kernel)))))))
    (union
    (union
    (union
    (one (check r7000 319 94 94 3760 391 2410 (by decide +kernel)))
    (one (check r5200 321 96 96 3744 687 274 (by decide +kernel))))
    (union
    (one ((
                      have g323_1 : Good 174 173 4217 b323_1 43981 10174 1 0 :=
                        lastPart _ _ _ _ _ _ _ _ (by decide +kernel)
                      have g323_0 : Good 174 173 11657 (duo 173 6494 1665 s4400.bits) (addr 173 6494 s4400.pos) (addr 173 1665 s4400.pos) s4400.dir s4400.dir :=
                        link 1240 _ _ _ _ _ g323_1 (by decide +kernel)
                      certify r4400 323 174 173 6494 1665 11657 (by decide +kernel) g323_0)))
    (one (check r2000 327 87 87 1827 102 219 (by decide +kernel)))))
    (union
    (union
    (one (check r1600 331 87 87 1131 102 268 (by decide +kernel)))
    (one (check r800 333 87 87 783 102 103 (by decide +kernel))))
    (union
    (one (check r600 335 87 87 435 102 262 (by decide +kernel)))
    (union
    (one (check r1200 345 88 88 88 1511 1799 (by decide +kernel)))
    (one (check r4200 349 149 149 1393 4984 5710 (by decide +kernel))))))))))

end OMA.Exchange404618

namespace AntBridge
open OMA.R_mo_404618_R3 OMA.Exchange404618

theorem meet (i : ℕ) (h : (0x2200a88aa005540500150020a02828a800005015550000200a8aa80045500011500a02008a82001040011450:ℕ).testBit i = true) :
    AntBridge.Good (↑(2*(i/45)+1)) ((↑(2*(i%45)) : ℤ)-44) := by
  intro T least
  obtain ⟨m,_,hm⟩ := complete i h
  have ho : Odd (((0 : Cell).1 - (offset i).1).natAbs) := by
    refine ⟨i/45, ?_⟩
    dsimp [offset]
    omega
  have he : Even (((0 : Cell).2 - (offset i).2).natAbs) := by
    apply Nat.even_iff.mpr
    dsimp [offset]
    omega
  have e := (meet_mod ho he least (m := m) hm).1
  exact ⟨T/8, by omega⟩

end AntBridge


-- Selected travelling-quadrant certificates from the proof of mo-404618.R2.H1.R2.H2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-404618.R2.H1.R2.H2.lean (via LTS Wiki)
-- Credit: @longvvy

open OMA.S_mo_404618 Function

namespace FiniteEscape

-- The toggle rule from mo-404618.R2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-404618.R2.lean#L20-L26 (via LTS Wiki)
-- Credit: @Aranduil
lemma toggle_mem (S : Finset Cell) (x y : Cell) :
    y ∈ toggle S x ↔ if x=y then y ∉ S else y ∈ S := by
  by_cases h : x=y
  · subst y
    by_cases h' : x ∈ S <;> simp [toggle, h']
  · by_cases h' : x ∈ S <;> simp [toggle, h', h, Ne.symm h]

-- Rows have width w. A northward move adds v to the address.
-- Permitting a shear of one column keeps long diagonal paths compact.
structure Grid where
  v : ℕ
  w : ℕ
  h : ℕ
  X : ℤ
  Y : ℤ

def Grid.ok (g : Grid) := 1 ≤ g.v ∧ g.v ≤ g.w+1 ∧ g.w ≤ g.v+1 ∧ 10 ≤ g.w ∧ 10 ≤ g.h

def Grid.row (g : Grid) (z : Cell) := g.Y + z.2
def Grid.col (g : Grid) (z : Cell) := g.X + z.1 + ((g.v:ℤ)-g.w)*z.2
def Grid.addr (g : Grid) (z : Cell) := g.X + g.w*g.Y + z.1 + g.v*z.2
def Grid.idx (g : Grid) (z : Cell) := (g.addr z).toNat
def Grid.fits (g : Grid) (z : Cell) (m : ℤ) :=
  m ≤ g.row z ∧ g.row z + m < g.h ∧ m ≤ g.col z ∧ g.col z + m < g.w

def Grid.holds (g : Grid) (S : Finset Cell) (b : ℕ) :=
  (∀ z ∈ S, g.fits z 4) ∧
  ∀ z, g.fits z 0 → (z ∈ S ↔ b.testBit (g.idx z) = true)

def low (k : ℕ) := (1 <<< k) - 1

lemma low_bit (k i : ℕ) : (low k).testBit i = decide (i < k) := by
  rw [low, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]

def rows (w d h : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun _ t => d ||| (t <<< w)) h

lemma rows_bit (w d h j i : ℕ) (hd : ∀ a ≥ w, d.testBit a = false)
    (hj : j < h) (hi : i < w) :
    (rows w d h).testBit (w*j+i) = d.testBit i := by
  induction h generalizing j with
  | zero => omega
  | succ h ih =>
    change (d ||| (rows w d h <<< w)).testBit _ = _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases j with
    | zero => simp [Nat.not_le.mpr hi]
    | succ j =>
      rw [Nat.mul_succ, hd _ (by omega), decide_eq_true (by omega : w*j+w+i ≥ w),
        show w*j+w+i-w = w*j+i by omega, ih j (by omega)]
      simp

def Grid.safe (g : Grid) :=
  rows g.w ((low (g.w-8)) <<< 4) (g.h-8) <<< (g.w*4)

variable {g : Grid}

lemma split_addr (g : Grid) (z : Cell) : g.addr z = g.w*g.row z + g.col z := by
  unfold Grid.addr Grid.row Grid.col
  ring

lemma index_eq {z : Cell} (hz : g.fits z 0) :
    g.idx z = g.w*(g.row z).toNat + (g.col z).toNat ∧ (g.idx z:ℤ) = g.addr z := by
  have e : ((g.w*(g.row z).toNat + (g.col z).toNat : ℕ) : ℤ) = g.addr z := by
    rw [split_addr, Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hz.1,
      Int.toNat_of_nonneg hz.2.2.1]
  unfold Grid.idx
  omega

lemma unique_idx {p q : Cell} (hp : g.fits p 0) (hq : g.fits q 0)
    (h : g.idx p = g.idx q) : p = q := by
  have he := (index_eq hp).1.symm.trans (h.trans (index_eq hq).1)
  have hw := hp.2.2.1
  have cp : (g.col p).toNat < g.w := by have := hp.2.2.2; omega
  have cq : (g.col q).toNat < g.w := by have := hq.2.2.2; omega
  have er := congrArg (fun n => n / g.w) he
  simp only [Nat.add_comm (g.w * _), Nat.add_mul_div_left _ _ (by omega : 0 < g.w),
    Nat.div_eq_of_lt cp, Nat.div_eq_of_lt cq] at er
  have ep := (index_eq hp).2
  have eq := (index_eq hq).2
  have rp := hp.1
  have rq := hq.1
  unfold Grid.row at er rp rq
  have ey : p.2 = q.2 := by omega
  unfold Grid.addr at ep eq
  rw [ey] at ep
  exact Prod.ext (by omega) ey

lemma relax {z : Cell} (h : g.fits z 4) : g.fits z 0 := by
  unfold Grid.fits at *
  omega

lemma safe_sound (hg : g.ok) {z : Cell} (hz : g.fits z 0)
    (h : g.safe.testBit (g.idx z) = true) : g.fits z 4 := by
  have hw := hg.2.2.2.1
  have hh := hg.2.2.2.2
  rw [Grid.safe, (index_eq hz).1, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq] at h
  let i := (g.col z).toNat
  let j := (g.row z).toNat
  have hi : i < g.w := by unfold i; have := hz.2.2.2; omega
  have hj : 4 ≤ j := by
    by_contra! H
    have := Nat.mul_le_mul_left g.w (show j+1 ≤ 4 by omega)
    rw [Nat.mul_succ] at this
    change g.w*4 ≤ g.w*j+i ∧ _ at h
    omega
  have hd : ∀ a ≥ g.w, (low (g.w-8) <<< 4).testBit a = false := by
    intro a ha
    rw [Nat.testBit_shiftLeft, low_bit, decide_eq_false (by omega : ¬ a-4 < g.w-8)]
    simp
  have r := h.2
  change (rows _ _ _).testBit (g.w*j+i-g.w*4) = true at r
  rw [show g.w*j+i-g.w*4 = g.w*(j-4)+i by
    rw [Nat.mul_sub]; have := Nat.mul_le_mul_left g.w hj; omega] at r
  have jt : j-4 < g.h-8 := by
    by_contra! hn
    have aux : ∀ n k, n ≤ k → (rows g.w (low (g.w-8) <<< 4) n).testBit (g.w*k+i) = false := by
      intro n
      induction n with
      | zero => intro k _; exact Nat.zero_testBit _
      | succ n ih =>
        rintro (_|k) hk
        · omega
        change (_ ||| (rows _ _ n <<< g.w)).testBit _ = false
        rw [Nat.testBit_or, Nat.mul_succ, hd _ (by omega), Nat.testBit_shiftLeft,
          show g.w*k+g.w+i-g.w = g.w*k+i by omega, ih _ (by omega)]
        simp
    rw [aux _ _ hn] at r
    contradiction
  rw [rows_bit _ _ _ _ _ hd jt hi, Nat.testBit_shiftLeft, low_bit] at r
  simp only [Bool.and_eq_true, decide_eq_true_eq] at r
  unfold i j at *
  unfold Grid.fits at *
  omega

lemma inside_move (hg : g.ok) {p d : Cell} (hp : g.fits p 4)
    (hx : d.1.natAbs ≤ 2) (hy : d.2.natAbs ≤ 2) : g.fits (p+d) 0 := by
  have dxy : ((g.v:ℤ)-g.w)*d.2 = 0 ∨ ((g.v:ℤ)-g.w)*d.2 = d.2 ∨
      ((g.v:ℤ)-g.w)*d.2 = -d.2 := by
    unfold Grid.ok at hg
    rcases (show (g.v:ℤ)-g.w = 0 ∨ (g.v:ℤ)-g.w = 1 ∨ (g.v:ℤ)-g.w = -1 by omega)
      with e | e | e <;> simp [e]
  simp only [Grid.fits, Grid.row, Grid.col, Prod.fst_add, Prod.snd_add, mul_add] at hp ⊢
  omega

lemma toggle_sound {S : Finset Cell} {b : ℕ} (hb : g.holds S b)
    {p : Cell} (hp : g.fits p 4) :
    g.holds (toggle S p) (b ^^^ (1 <<< g.idx p)) := by
  constructor
  · intro z hz
    rw [toggle_mem] at hz
    split at hz
    · subst z; exact hp
    · exact hb.1 z hz
  · intro z hz
    rw [toggle_mem, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases h : p = z
    · subst z; simp [hb.2 p (relax hp)]
    · have hn : g.idx p ≠ g.idx z := fun e => h (unique_idx (relax hp) hz e)
      simp [h, hn, hb.2 z hz]

end FiniteEscape

namespace FiniteEscape

abbrev Cont := ℕ → ℕ → ℕ → ℕ → ℕ → Bool

def face (c u : ℕ) : Cell :=
  if c = 0 then (0, if u = 0 then 1 else -1)
  else (if u = 0 then 1 else -1, 0)

def pose (g : Grid) (a : Ant) (c x u : ℕ) :=
  g.fits a.position 0 ∧ g.idx a.position = x ∧ a.direction = face c u ∧ u ≤ 1

def state (g : Grid) (s : Configuration) (c b x y u v : ℕ) :=
  g.holds s.black b ∧ pose g s.first c x u ∧ pose g s.second c y v

def sign (b i u c : ℕ) := Nat.xor (Nat.xor u c) (Nat.land 1 (Nat.shiftRight b i))
def shift (x t u : ℕ) := Nat.sub (Nat.add x t) (Nat.mul (Nat.add t t) u)
def stride (g : Grid) (c : ℕ) := if c = 0 then 1 else g.v

lemma bit_val (b i : ℕ) : 1 &&& (b >>> i) = if b.testBit i then 1 else 0 := by
  have h : (b >>> i).testBit 0 = b.testBit i := by rw [Nat.testBit_shiftRight, Nat.add_zero]
  rw [Nat.one_and_eq_mod_two, ← h, Nat.testBit_zero]
  simp only [decide_eq_true_eq]
  split <;> omega

lemma legal_eq (a e x y : ℕ) :
    Nat.beq (Nat.land (Nat.land 1 (Nat.shiftRight a x)) (Nat.shiftRight e y)) 1 = true ↔
      a.testBit x = true ∧ e.testBit y = true := by
  rw [Nat.beq_eq]
  change (1 &&& (a >>> x) &&& (e >>> y)) = 1 ↔ _
  rw [bit_val]
  cases a.testBit x <;> simp only [Bool.false_eq_true, if_false, if_true,
    Nat.zero_and, bit_val] <;> cases e.testBit y <;> decide

variable {g : Grid} {s : Configuration} {S : Finset Cell} {c b x y u v : ℕ}

lemma advance (hg : g.ok) (hc : c ≤ 1) (hb : g.holds S b)
    {a : Ant} (ha : pose g a c x u) (hs : g.safe.testBit x = true)
    (i t : ℕ) (he : t.testBit i = b.testBit x) :
    pose g (moveAnt S a) (1-c) (shift x (stride g c) (sign t i u c)) (sign t i u c) := by
  obtain ⟨ha,rfl,hd,hu⟩ := ha
  have hp := safe_sound hg ha hs
  have e := hb.2 _ ha
  let d := sign t i u c
  have rot : moveAnt S a = ⟨a.position + face (1-c) d, face (1-c) d⟩ ∧ d ≤ 1 := by
    have ed : d = (u ^^^ c ^^^ (if b.testBit (g.idx a.position) then 1 else 0)) := by
      change u ^^^ c ^^^ (1 &&& (t >>> i)) = _
      rw [bit_val, he]
    rw [ed]
    rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;>
      rcases (show u = 0 ∨ u = 1 by omega) with rfl|rfl <;>
      cases he' : b.testBit (g.idx a.position) <;>
      simp [moveAnt, hd, e, he', face, Prod.ext_iff]
  rw [rot.1]
  have hmove : g.fits (a.position + face (1-c) d) 0 := by
    apply inside_move hg hp <;> unfold face <;> split_ifs <;> decide
  refine ⟨hmove, ?_, rfl, rot.2⟩
  change g.idx (a.position + face (1-c) d) = shift _ _ d
  have h₁ := (index_eq hmove).2
  have h₂ := (index_eq ha).2
  have hd' := rot.2
  change _ = (_ + stride g c - (stride g c + stride g c)*d)
  rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;>
    rcases (show d = 0 ∨ d = 1 by omega) with h|h <;>
    simp [h, stride, face, Grid.addr, mul_add] at h₁ h₂ ⊢ <;> omega

lemma actual (hg : g.ok) (hc : c ≤ 1) (h : state g s c b x y u v)
    (hx : g.safe.testBit x = true) (hy : g.safe.testBit y = true)
    (t i j : ℕ) (hi : t.testBit i = b.testBit x) (hj : t.testBit j = b.testBit y) :
    let m := sign t i u c
    let n := sign t j v c
    state g (step s) (1-c) (b ^^^ ((1 <<< x) ^^^ (1 <<< y)))
      (shift x (stride g c) m) (shift y (stride g c) n) m n := by
  refine ⟨?_, advance hg hc h.1 h.2.1 hx i t hi, advance hg hc h.1 h.2.2 hy j t hj⟩
  rw [← Nat.xor_assoc, ← h.2.1.2.1, ← h.2.2.2.1]
  rw [← h.2.1.2.1] at hx
  rw [← h.2.2.2.1] at hy
  exact toggle_sound (toggle_sound h.1 (safe_sound hg h.2.1.1 hx)) (safe_sound hg h.2.2.1 hy)

def act (a e t c : ℕ) (f : Cont) : Cont := fun b x y u v =>
  let m := Nat.xor (Nat.xor u c) (Nat.land 1 (Nat.shiftRight b x))
  let n := Nat.xor (Nat.xor v c) (Nat.land 1 (Nat.shiftRight b y))
  Nat.beq (Nat.land (Nat.land 1 (Nat.shiftRight a x)) (Nat.shiftRight e y)) 1 &&
    f (Nat.xor b (Nat.xor (Nat.shiftLeft 1 x) (Nat.shiftLeft 1 y)))
      (Nat.sub (Nat.add x t) (Nat.mul (Nat.add t t) m))
      (Nat.sub (Nat.add y t) (Nat.mul (Nat.add t t) n)) m n

lemma act_sound (hg : g.ok) (hc : c ≤ 1) (h : state g s c b x y u v) {f : Cont}
    (ok : act g.safe g.safe (stride g c) c f b x y u v = true) :
    ∃ B X Y U V, state g (step s) (1-c) B X Y U V ∧ f B X Y U V = true := by
  rw [act, Bool.and_eq_true, legal_eq] at ok
  exact ⟨_,_,_,_,_,actual hg hc h ok.1.1 ok.1.2 b x y rfl rfl,ok.2⟩

end FiniteEscape

namespace FiniteEscape

-- Splice two intervals together. The lower interval has offset l, the
-- upper one offset h. They may be contiguous, in which case l = h.
structure Window where
  l : ℕ
  h : ℕ
  k : ℕ

namespace Window

variable (s : Window)

def load (b : ℕ) :=
  ((b >>> s.l) &&& low s.k) ||| (((b >>> (s.h+s.k)) &&& low s.k) <<< s.k)

def spread (b : ℕ) :=
  ((b &&& low s.k) <<< s.l) ^^^ ((b >>> s.k) <<< (s.h+s.k))

def save (b t : ℕ) := b ^^^ s.spread (s.load b ^^^ t)

def dst (i : ℕ) := (if i < s.k then s.l else s.h) + i

def permit (g : Grid) (o : ℕ) :=
  let f := low (if o = s.h then s.k+s.k else s.k)
  let a := if o = s.l then g.v else max g.v s.k
  (s.load g.safe &&& f) >>> a <<< a

lemma load_bit (b i : ℕ) (hi : i < s.k+s.k) :
    (s.load b).testBit i = b.testBit (s.dst i) := by
  simp only [load, Nat.testBit_or, Nat.testBit_and, low_bit, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, dst]
  split
  · rename_i h
    simp [h, Nat.not_le.mpr h]
  · rename_i h
    simp [h, Nat.le_of_not_lt h, show i-s.k < s.k by omega,
      show s.h+s.k+(i-s.k) = s.h+i by omega]

lemma allowed {g : Grid} {o i : ℕ} (_ho : o = s.l ∨ o = s.h)
    (h : (s.permit g o).testBit i = true) :
    g.v ≤ i ∧ i < s.k+s.k ∧ s.dst i = o+i ∧ g.safe.testBit (o+i) = true := by
  simp only [permit, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_and,
    low_bit, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.add_sub_of_le h.1] at h
  have a := h.1
  have b := h.2.2
  suffices g.v ≤ i ∧ i < s.k+s.k ∧ s.dst i = o+i by
    rw [load_bit _ _ _ this.2.1, this.2.2] at h
    exact ⟨this.1,this.2.1,this.2.2,h.2.1⟩
  unfold dst
  split_ifs at a b ⊢ <;> omega

lemma spread_bit (hs : s.l ≤ s.h) (v i : ℕ) :
    (s.spread v).testBit (s.dst i) = v.testBit i := by
  simp only [spread, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_and, low_bit, dst]
  split
  · rename_i hi
    simp [hi, show ¬ s.l+i ≥ s.h+s.k by omega]
  · have hl : s.h+i-s.l ≥ s.k := by omega
    simp [Nat.not_lt.mpr hl, show s.h+i ≥ s.h+s.k by omega,
      show s.k+(s.h+i-(s.h+s.k)) = i by omega]

lemma read (hs : s.l ≤ s.h) (b t i : ℕ) (hi : i < s.k+s.k) :
    (s.save b t).testBit (s.dst i) = t.testBit i := by
  rw [save, Nat.testBit_xor, spread_bit _ hs, Nat.testBit_xor, load_bit _ _ _ hi]
  cases b.testBit (s.dst i) <;> cases t.testBit i <;> decide

lemma spread_xor (b t : ℕ) : s.spread (b ^^^ t) = s.spread b ^^^ s.spread t := by
  unfold spread
  rw [Nat.and_xor_distrib_right, Nat.shiftRight_xor_distrib,
    Nat.shiftLeft_xor_distrib, Nat.shiftLeft_xor_distrib]
  simp only [Nat.xor_assoc]
  rw [← Nat.xor_assoc ((t &&& low s.k) <<< s.l), Nat.xor_comm ((t &&& low s.k) <<< s.l),
    Nat.xor_assoc]

lemma spread_one (i : ℕ) : s.spread (1 <<< i) = 1 <<< s.dst i := by
  have a : (1 <<< i) &&& low s.k = if i < s.k then (1 <<< i) else 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases h : i = j
    · subst j; split <;> simp_all [Nat.one_shiftLeft,low_bit]
    · split <;> simp [Nat.one_shiftLeft,h]
  have b : (1 : ℕ) <<< i >>> s.k = if i < s.k then 0 else 1 <<< (i-s.k) := by
    apply Nat.eq_of_testBit_eq
    intro j
    split
    · simp [Nat.one_shiftLeft,Nat.testBit_shiftRight, show i ≠ s.k+j by omega]
    · simp only [Nat.one_shiftLeft,Nat.testBit_shiftRight,Nat.testBit_two_pow,decide_eq_decide]
      omega
  rw [spread, a, b, dst]
  split
  · simp [← Nat.shiftLeft_add, Nat.add_comm i s.l]
  · simp [← Nat.shiftLeft_add, show i-s.k+(s.h+s.k) = s.h+i by omega]

lemma write (b t i j : ℕ) :
    s.save b (t ^^^ ((1 <<< i) ^^^ (1 <<< j))) =
    s.save b t ^^^ ((1 <<< s.dst i) ^^^ (1 <<< s.dst j)) := by
  rw [save, ← Nat.xor_assoc, spread_xor, spread_xor _ (1 <<< i), spread_one, spread_one,
    ← Nat.xor_assoc]
  rfl

lemma restore (b : ℕ) : s.save b (s.load b) = b := by
  simp [save, spread]

end Window

end FiniteEscape

namespace FiniteEscape

-- A local address always stands for that address plus a constant
-- offset. The guard tests both that interpretation and the global margin.
def run (v a e n : ℕ) (f : Cont) : Cont :=
  Nat.rec (motive := fun _ => Cont) f
    (fun _ k => act a e 1 0 (act a e v 1 k)) n

def windowAt (r x y : ℕ) :=
  let l := Nat.sub (min x y) r
  let h := max l (Nat.sub (max x y) (Nat.mul 3 r))
  Window.mk l h (Nat.add r r)

def block (g : Grid) (r n : ℕ) (f : Cont) : Cont := fun b x y u v =>
  let s := windowAt r x y
  let a := if x ≤ y then s.l else s.h
  let e := if x ≤ y then s.h else s.l
  run g.v (s.permit g a) (s.permit g e) n
    (fun t i j => f (s.save b t) (a+i) (e+j)) (s.load b) (x-a) (y-e) u v

def travel (g : Grid) (r m : ℕ) (f : Cont) : Cont :=
  Nat.rec (motive := fun _ => Cont) (block g r (m%128/2) f)
    (fun _ k => block g r 64 k) (m/128)

variable {g : Grid} {w : Window} {s : Configuration} {b a e t c i j x y u v : ℕ} {f : Cont}

lemma shift_add (o i d k : ℕ) (hd : d ≤ 1) (hk : k ≤ i) :
    shift (o+i) k d = o + shift i k d := by
  change o+i+k-(k+k)*d = o+(i+k-(k+k)*d)
  rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl <;> simp <;> omega

lemma local_step (hg : g.ok) (hw : w.l ≤ w.h)
    (ha : a = w.l ∨ a = w.h) (he : e = w.l ∨ e = w.h)
    (hc : c ≤ 1) (h : state g s c (w.save b t) (a+i) (e+j) u v)
    (ok : act (w.permit g a) (w.permit g e) (stride g c) c f t i j u v = true) :
    ∃ T I J U V, state g (step s) (1-c) (w.save b T) (a+I) (e+J) U V ∧ f T I J U V = true := by
  rw [act, Bool.and_eq_true, legal_eq] at ok
  obtain ⟨ia,ib,ic,id⟩ := w.allowed ha ok.1.1
  obtain ⟨ja,jb,jc,jd⟩ := w.allowed he ok.1.2
  have ri := w.read hw b t i ib
  have rj := w.read hw b t j jb
  rw [ic] at ri
  rw [jc] at rj
  have z := actual hg hc h id jd t i j ri.symm rj.symm
  dsimp only at z
  have hle : stride g c ≤ g.v := by unfold stride; split; exact hg.1; exact le_rfl
  have hi := shift_add a i _ _ z.2.1.2.2.2 (hle.trans ia)
  have hj := shift_add e j _ _ z.2.2.2.2.2 (hle.trans ja)
  rw [hi,hj] at z
  refine ⟨_,_,_,_,_,?_,ok.2⟩
  change state _ _ _ (w.save b (t ^^^ ((1 <<< i) ^^^ (1 <<< j)))) _ _ _ _
  rw [Window.write,ic,jc]
  exact z

lemma run_sound (hg : g.ok) (hw : w.l ≤ w.h)
    (ha : a = w.l ∨ a = w.h) (he : e = w.l ∨ e = w.h)
    (h : state g s 0 (w.save b t) (a+i) (e+j) u v)
    (n : ℕ) (ok : run g.v (w.permit g a) (w.permit g e) n f t i j u v = true) :
    ∃ T I J U V, state g (step^[2*n] s) 0 (w.save b T) (a+I) (e+J) U V ∧ f T I J U V = true := by
  induction n generalizing t i j u v s with
  | zero => exact ⟨_,_,_,_,_,h,ok⟩
  | succ n ih =>
    let k := run g.v (w.permit g a) (w.permit g e) n f
    change act _ _ 1 0 (act (w.permit g a) (w.permit g e) g.v 1 k) _ _ _ _ _ = true at ok
    obtain ⟨_,_,_,_,_,h₁,e₁⟩ := local_step hg hw ha he (by decide : 0 ≤ 1) h ok
    obtain ⟨_,_,_,_,_,h₂,e₂⟩ := local_step hg hw ha he (by decide : 1 ≤ 1) h₁ e₁
    rw [Nat.mul_succ, iterate_add_apply]
    exact ih h₂ e₂

lemma block_sound (hg : g.ok) (h : state g s 0 b x y u v)
    (r n : ℕ) (ok : block g r n f b x y u v = true) :
    ∃ B X Y U V, state g (step^[2*n] s) 0 B X Y U V ∧ f B X Y U V = true := by
  let z := windowAt r x y
  let l := if x ≤ y then z.l else z.h
  let k := if x ≤ y then z.h else z.l
  have hl : l = z.l ∨ l = z.h := by unfold l; split <;> simp
  have hk : k = z.l ∨ k = z.h := by unfold k; split <;> simp
  have hw : z.l ≤ z.h := le_max_left _ _
  have bounds : l ≤ x ∧ k ≤ y := by
    simp only [l,k,z,windowAt,Nat.sub_eq,Nat.mul_eq]
    split <;> omega
  have start : state g s 0 (z.save b (z.load b)) (l+(x-l)) (k+(y-k)) u v := by
    rwa [Window.restore, Nat.add_sub_of_le bounds.1,Nat.add_sub_of_le bounds.2]
  obtain ⟨T,I,J,U,V,p,q⟩ := run_sound hg hw hl hk start n
    (f := fun t i j => f (z.save b t) (l+i) (k+j)) ok
  exact ⟨_,_,_,_,_,p,q⟩

lemma travel_sound (hg : g.ok) (h : state g s 0 b x y u v)
    (r m : ℕ) (ok : travel g r m f b x y u v = true) :
    ∃ B X Y U V, state g (step^[2*(m/2)] s) 0 B X Y U V ∧ f B X Y U V = true := by
  unfold travel at ok
  rw [show 2*(m/2) = 2*(m%128/2)+128*(m/128) by omega]
  generalize m/128 = n at ok ⊢
  induction n generalizing s b x y u v with
  | zero => simpa using block_sound hg h r (m%128/2) ok
  | succ n ih =>
    let k := Nat.rec (motive := fun _ => Cont) (block g r (m%128/2) f)
      (fun _ t => block g r 64 t) n
    obtain ⟨_,_,_,_,_,h',ok'⟩ := block_sound hg h r 64 (f := k) ok
    rw [Nat.mul_succ, ← Nat.add_assoc, iterate_add_apply]
    exact ih h' ok'

end FiniteEscape

namespace FiniteEscape

-- Before the two visited sets intersect, both ants follow translates
-- of one walk. W is a certificate of the addresses read on this walk.
structure Seed where
  v : ℕ
  n : ℕ
  W : ℕ
  B : ℕ
  z : ℕ
  u : ℕ

def base (v : ℕ) := 32 + v*32

abbrev Solo := ℕ → ℕ → ℕ → Bool

def single (a : Seed) (t c : ℕ) (f : Solo) : Solo := fun b x u =>
  let m := sign b x u c
  Nat.beq (Nat.land 1 (Nat.shiftRight a.W x)) 1 && Nat.ble a.v x &&
    f (b ^^^ (1 <<< x)) (shift x t m) m

lemma marked (w i : ℕ) :
    Nat.beq (Nat.land 1 (Nat.shiftRight w i)) 1 = true ↔ w.testBit i = true := by
  rw [Nat.beq_eq]
  change 1 &&& (w >>> i) = 1 ↔ _
  rw [bit_val]
  cases w.testBit i <;> decide

def walk (a : Seed) (n : ℕ) : Solo :=
  Nat.rec (motive := fun _ => Solo)
    (fun b x u => decide (b = a.B ∧ x = a.z ∧ u = a.u))
    (fun _ f => single a 1 0 (single a a.v 1 f)) n

def Seed.check (a : Seed) := walk a a.n 0 (base a.v) 0

def both (l r b : ℕ) := (b <<< l) ^^^ (b <<< r)

abbrev apart (g : Grid) (a : Seed) (l r : ℕ) :=
  a.v = g.v ∧ ((a.W <<< l) &&& (a.W <<< r)) = 0 ∧
  ((a.W <<< l) &&& g.safe) = (a.W <<< l) ∧ ((a.W <<< r) &&& g.safe) = (a.W <<< r)

def sub (b w : ℕ) := ∀ i, b.testBit i = true → w.testBit i = true

variable {g : Grid} {a : Seed} {l r b i u c : ℕ} {s : Configuration}

lemma copy_bit (l r w b i : ℕ) (hw : w.testBit i = true) (hb : sub b w)
    (hd : ((w <<< l) &&& (w <<< r)) = 0)
    (hs : ((w <<< l) &&& g.safe) = (w <<< l)) :
    g.safe.testBit (l+i) = true ∧ (both l r b).testBit (l+i) = b.testBit i := by
  have z := congrArg (fun d : ℕ => d.testBit (l+i)) hd
  have y := congrArg (fun d : ℕ => d.testBit (l+i)) hs
  have wi : (w <<< l).testBit (l+i) = true := by simp [Nat.testBit_shiftLeft, hw]
  simp only [Nat.testBit_and,wi,Bool.true_and,Nat.zero_testBit] at z y
  have hz : (b <<< r).testBit (l+i) = false := by
    rw [Nat.testBit_shiftLeft] at z ⊢
    cases h : b.testBit (l+i-r)
    · simp
    · rwa [hb _ h] at z
  rw [both,Nat.testBit_xor,hz]
  simp [y, Nat.testBit_shiftLeft]

lemma one_copy (hg : g.ok) (ha : apart g a l r)
    (hc : c ≤ 1) (h : state g s c (both l r b) (l+i) (r+i) u u)
    (hb : sub b a.W) (hw : a.W.testBit i = true) (hi : a.v ≤ i) :
    let m := sign b i u c
    let j := shift i (stride g c) m
    state g (step s) (1-c) (both l r (b ^^^ (1 <<< i))) (l+j) (r+j) m m ∧
      sub (b ^^^ (1 <<< i)) a.W := by
  obtain ⟨hv,hd,hl,hr⟩ := ha
  obtain ⟨el,bl⟩ := copy_bit l r _ _ _ hw hb hd hl
  obtain ⟨er,br⟩ := copy_bit r l _ _ _ hw hb ((Nat.and_comm _ _).trans hd) hr
  rw [both,Nat.xor_comm, ← both] at br
  have z := actual hg hc h el er b i i bl.symm br.symm
  dsimp only at z
  have ht : stride g c ≤ i := by
    unfold stride; have := hg.1; split <;> omega
  rw [shift_add l i _ _ z.2.1.2.2.2 ht, shift_add r i _ _ z.2.2.2.2.2 ht] at z
  constructor
  · have e : both l r (b ^^^ (1 <<< i)) = both l r b ^^^ ((1 <<< (l+i)) ^^^ (1 <<< (r+i))) := by
      unfold both
      rw [Nat.shiftLeft_xor_distrib,Nat.shiftLeft_xor_distrib,← Nat.shiftLeft_add,
        ← Nat.shiftLeft_add, Nat.add_comm i l,Nat.add_comm i r]
      simp only [Nat.xor_assoc]
      rw [← Nat.xor_assoc (1 <<< (l+i)),Nat.xor_comm (1 <<< (l+i)),Nat.xor_assoc]
    rw [e]
    exact z
  · intro k hk
    by_cases hki : i = k
    · exact hki ▸ hw
    · apply hb
      simpa [Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow,hki] using hk

lemma walk_sound (hg : g.ok) (ha : apart g a l r)
    (h : state g s 0 (both l r b) (l+i) (r+i) u u) (hb : sub b a.W)
    (n : ℕ) (ok : walk a n b i u = true) :
    state g (step^[2*n] s) 0 (both l r a.B) (l+a.z) (r+a.z) a.u a.u := by
  induction n generalizing s b i u with
  | zero =>
    change decide (b = a.B ∧ i = a.z ∧ u = a.u) = true at ok
    obtain ⟨rfl,rfl,rfl⟩ := of_decide_eq_true ok
    exact h
  | succ n ih =>
    change single a 1 0 (single a a.v 1 (walk a n)) b i u = true at ok
    simp only [single,Bool.and_eq_true,marked,Nat.ble_eq] at ok
    obtain ⟨⟨hi,hj⟩,⟨hk,hm⟩,hn⟩ := ok
    obtain ⟨h₁,b₁⟩ := one_copy hg ha (by decide : 0 ≤ 1) h hb hi hj
    obtain ⟨h₂,b₂⟩ := one_copy hg ha (by decide : 1 ≤ 1) h₁ b₁ hk hm
    rw [show stride g (1-0) = a.v from ha.1.symm] at h₂
    rw [Nat.mul_succ,iterate_add_apply]
    exact ih h₂ b₂ hn

end FiniteEscape

namespace FiniteEscape

abbrev front (d p z : Cell) :=
  d.1*p.1 ≤ d.1*z.1 ∧ d.2*p.2 ≤ d.2*z.2

def agrees (s t : Configuration) (d p : Cell) :=
  (∀ z ∈ s.black, front d p z → z+d ∈ t.black) ∧
  (∀ z ∈ t.black, front d p (z-d) → z-d ∈ s.black)

abbrev speed (d : Cell) := d.1.natAbs = 2 ∧ d.2.natAbs = 2

-- Align both boards with a common margin to avoid negative shifts.
-- The horizontal part of the cut depends on the row in a sheared grid.
def diff (g : Grid) (b t : ℕ) (d : Cell) :=
  (b <<< (2*g.v+2)) ^^^
    (t <<< ((2*g.v+2:ℤ) - (d.1 + g.v*d.2)).toNat)

def line (g : Grid) (D : ℕ) (d p : Cell) (j : ℕ) : Bool :=
  let y := (j:ℤ)-g.Y
  let k := g.X + p.1 + ((g.v:ℤ)-g.w)*y
  let b := (D >>> (2*g.v+2+g.w*j)) &&& low g.w
  if d.2*p.2 ≤ d.2*y then
    if 0 < d.1 then decide (b >>> k.toNat = 0)
    else decide (b &&& low (k+1).toNat = 0)
  else true

def every (n : ℕ) (f : ℕ → Bool) :=
  Nat.rec (motive := fun _ => Bool) true (fun j k => f j && k) n

lemma every_spec {n : ℕ} {f : ℕ → Bool} (h : every n f = true) :
    ∀ j < n, f j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (f n && every n f) = true at h
    rw [Bool.and_eq_true] at h
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · exact h.1
    · exact ih h.2 j lt

def compareAt (g : Grid) (b t : ℕ) (d p : Cell) :=
  every g.h (line g (diff g b t d) d p)

variable {g : Grid} {s t : Configuration} {b f : ℕ} {d p z : Cell}

lemma row_clear {B : ℕ} {k : ℤ} {i : ℕ} (hd : speed d) (hf : d.1*k ≤ d.1*(i:ℤ))
    (h : (if 0 < d.1 then decide (B >>> k.toNat = 0)
        else decide (B &&& low (k+1).toNat = 0)) = true) : B.testBit i = false := by
  have dx : d.1 = 2 ∨ d.1 = -2 := by have := hd.1; omega
  split at h
  · have hh : k.toNat ≤ i := by rcases dx with e|e <;> rw [e] at hf <;> omega
    have a := congrArg (fun n : ℕ => n.testBit (i-k.toNat)) (of_decide_eq_true h)
    rwa [Nat.testBit_shiftRight, Nat.add_sub_of_le hh, Nat.zero_testBit] at a
  · have hh : i < (k+1).toNat := by rcases dx with e|e <;> rw [e] at hf <;> omega
    have a := congrArg (fun n : ℕ => n.testBit i) (of_decide_eq_true h)
    rwa [Nat.testBit_and,low_bit,decide_eq_true hh,Bool.and_true,Nat.zero_testBit] at a

lemma same_bit (hd : speed d) (ok : compareAt g b f d p = true)
    (hz : g.fits z 0) (hz' : g.fits (z+d) 0) (hf : front d p z) :
    b.testBit (g.idx z) = f.testBit (g.idx (z+d)) := by
  have hi : (g.col z).toNat < g.w := by have := hz.2.2.2; have := hz.2.2.1; omega
  have hj : (g.row z).toNat < g.h := by have := hz.1; have := hz.2.1; omega
  have hl := every_spec ok _ hj
  dsimp only [line] at hl
  rw [show ((g.row z).toNat:ℤ)-g.Y = z.2 by
        rw [Int.toNat_of_nonneg hz.1,Grid.row]; omega, if_pos hf.2] at hl
  have hc : d.1*(g.X+p.1+((g.v:ℤ)-g.w)*z.2) ≤ d.1*((g.col z).toNat:ℤ) := by
    rw [Int.toNat_of_nonneg hz.2.2.1,Grid.col]
    linarith only [hf.1]
  have h := row_clear hd hc hl
  rw [Nat.testBit_and,low_bit,decide_eq_true hi,Bool.and_true,Nat.testBit_shiftRight,
    Nat.add_assoc (2*g.v+2),← (index_eq hz).1,diff,Nat.testBit_xor,
    Nat.testBit_shiftLeft,Nat.testBit_shiftLeft] at h
  have delta : (g.idx (z+d):ℤ) = g.idx z + (d.1 + g.v*d.2) := by
    rw [(index_eq hz').2,(index_eq hz).2]
    simp only [Grid.addr,Prod.fst_add,Prod.snd_add]
    ring
  have dx := hd.1
  have dy := hd.2
  have hp : d.1 + g.v*d.2 ≤ (2*g.v+2:ℤ) := by
    rcases (show d.2 = 2 ∨ d.2 = -2 by omega) with e|e <;> rw [e] <;> omega
  let a := ((2*g.v+2:ℤ)-(d.1+g.v*d.2)).toNat
  have eq : 2*g.v+2+g.idx z = a + g.idx (z+d) := by unfold a; omega
  rw [decide_eq_true (by omega : 2*g.v+2+g.idx z ≥ 2*g.v+2), Bool.true_and,
    Nat.add_sub_cancel_left,eq,decide_eq_true (by omega : a+g.idx (z+d) ≥ a),
    Bool.true_and,Nat.add_sub_cancel_left] at h
  cases e : b.testBit (g.idx z) <;> cases e' : f.testBit (g.idx (z+d)) <;> simp [e,e'] at h <;> rfl

lemma agree_sound (hg : g.ok) (hs : g.holds s.black b) (ht : g.holds t.black f)
    (hd : speed d) (h : compareAt g b f d p = true) : agrees s t d p := by
  constructor
  · intro z hz hf
    have a := relax (hs.1 z hz)
    have e := inside_move hg (hs.1 z hz) hd.1.le hd.2.le
    exact (ht.2 _ e).2 ((same_bit hd h a e hf).symm.trans ((hs.2 z a).1 hz))
  · intro z hz hf
    have e := ht.1 z hz
    have a : g.fits (z-d) 0 := by
      rw [sub_eq_add_neg]
      apply inside_move hg e <;> simp [hd.1,hd.2]
    have u : g.fits (z-d+d) 0 := by simpa using relax e
    apply (hs.2 _ a).2
    rw [same_bit hd h a u hf, sub_add_cancel]
    exact (ht.2 _ (relax e)).1 hz

end FiniteEscape

namespace FiniteEscape

def decode (g : Grid) (i : ℕ) : Cell :=
  let y := (i / g.w : ℕ) - (g.Y:ℤ)
  ((i % g.w : ℕ) - g.X - ((g.v:ℤ)-g.w)*y,y)

def ant (g : Grid) (c i u : ℕ) : Ant := ⟨decode g i,face c u⟩

variable {g : Grid} {s : Configuration} {c b x y u v : ℕ}

lemma pose_eq {a : Ant} (h : pose g a c x u) : ant g c x u = a := by
  obtain ⟨ha,rfl,hd,_⟩ := h
  have hi : (g.col a.position).toNat < g.w := by
    have := ha.2.2.1; have := ha.2.2.2; omega
  have q := (index_eq ha).1
  rw [Nat.add_comm] at q
  have z : decode g (g.idx a.position) = a.position := by
    dsimp only [decode]
    rw [q,Nat.add_mul_div_left _ _ (by omega : 0 < g.w),
      Nat.div_eq_of_lt hi,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,zero_add,
      Int.toNat_of_nonneg ha.1,Int.toNat_of_nonneg ha.2.2.1,Grid.col,Grid.row]
    exact Prod.ext (by dsimp; ring) (by dsimp; ring)
  rw [ant,z,← hd]

structure Cut where
  a : Cell
  b : Cell
  p : Cell
  q : Cell

abbrev Cut.ok (d : Cut) :=
  d.p.1.natAbs ≤ 1215 ∧ d.p.2.natAbs ≤ 1215 ∧ d.q.1.natAbs ≤ 1215 ∧ d.q.2.natAbs ≤ 1215 ∧
  speed d.a ∧ speed d.b ∧
  (d.a = d.b ∨ (d.a.1 = -d.b.1 ∧ d.a.1*d.q.1 < d.a.1*d.p.1) ∨
    (d.a.2 = -d.b.2 ∧ d.a.2*d.q.2 < d.a.2*d.p.2))

abbrev EndTest := ℕ → Cont

def follow (g : Grid) (d : Cut) (f : EndTest) (n : ℕ) : EndTest :=
  Nat.rec (motive := fun _ => EndTest) f (fun _ k c b x y u v =>
    decide (front d.a d.p (decode g x) ∧ front d.b d.q (decode g y)) &&
    act g.safe g.safe (stride g c) c (k (1-c)) b x y u v) n

def stays (d : Cut) (s : Configuration) (n : ℕ) :=
  ∀ i : ℕ, i < n → front d.a d.p (step^[i] s).first.position ∧
    front d.b d.q (step^[i] s).second.position

lemma follow_sound (hg : g.ok) (hc : c ≤ 1) (h : state g s c b x y u v)
    (d : Cut) (f : EndTest) (n : ℕ) (ok : follow g d f n c b x y u v = true) :
    stays d s n ∧ ∃ C B X Y U V, state g (step^[n] s) C B X Y U V ∧ f C B X Y U V = true := by
  induction n generalizing s c b x y u v with
  | zero => exact ⟨fun i hi => (Nat.not_lt_zero i hi).elim,_,_,_,_,_,_,h,ok⟩
  | succ n ih =>
    change (decide (front d.a d.p (decode g x) ∧ front d.b d.q (decode g y)) &&
      act g.safe g.safe (stride g c) c (follow g d f n (1-c)) b x y u v) = true at ok
    rw [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨_,_,_,_,_,h₁,h₂⟩ := act_sound hg hc h ok.2
    obtain ⟨hs,he⟩ := ih (by omega : 1-c ≤ 1) h₁ h₂
    rw [iterate_succ_apply]
    refine ⟨?_,he⟩
    intro i hi
    cases i with
    | zero =>
      change front _ _ s.first.position ∧ front _ _ s.second.position
      rw [← pose_eq h.2.1, ← pose_eq h.2.2]
      exact ok.1
    | succ i => rw [iterate_succ_apply]; exact hs i (by omega)

def moved (a : Ant) (d : Cell) : Ant := ⟨a.position+d,a.direction⟩

def close (g : Grid) (d : Cut) : EndTest := fun c b x y u v =>
  follow g d (fun C B X Y U V =>
    decide (ant g C X U = moved (ant g c x u) d.a ∧
      ant g C Y V = moved (ant g c y v) d.b) &&
    compareAt g b B d.a d.p && compareAt g b B d.b d.q) 104 c b x y u v

def success (s : Configuration) (d : Cut) :=
  let t := step^[104] s
  stays d s 104 ∧ t.first = moved s.first d.a ∧ t.second = moved s.second d.b ∧
  agrees s t d.a d.p ∧ agrees s t d.b d.q

lemma close_sound (hg : g.ok) (h : state g s c b x y u v)
    (hc : c ≤ 1) (d : Cut) (hd : d.ok) (ok : close g d c b x y u v = true) :
    success s d := by
  unfold close at ok
  obtain ⟨hs,_,_,_,_,_,_,ht,e⟩ := follow_sound hg hc h d _ 104 ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, pose_eq ht.2.1, pose_eq ht.2.2,
    pose_eq h.2.1, pose_eq h.2.2] at e
  exact ⟨hs,e.1.1.1,e.1.1.2,agree_sound hg h.1 ht.1 hd.2.2.2.2.1 e.1.2,
    agree_sound hg h.1 ht.1 hd.2.2.2.2.2.1 e.2⟩

def point (i : ℕ) : Cell := ((2*(i/45)+1:ℕ), (2*(i%45):ℕ) - (44:ℤ))

structure Trial where
  i : ℕ
  g : Grid
  l : ℕ
  r : ℕ
  radius : ℕ
  m : ℕ
  d : Cut

def tailTest (g : Grid) (d : Cut) (m : ℕ) : Cont :=
  if m%2 = 0 then close g d 0 else act g.safe g.safe 1 0 (close g d 1)

def startOK (a : Seed) (t : Trial) : Prop :=
  let z := point t.i
  t.g.ok ∧ t.g.fits (0,0) 0 ∧ t.g.fits z 0 ∧
    t.g.idx (0,0) = t.l+base a.v ∧ t.g.idx z = t.r+base a.v ∧
    apart t.g a t.l t.r ∧ 2*a.n+t.m ≤ 72904 ∧ t.d.ok

def solved (z : Cell) :=
  ∃ N : ℕ, N ≤ 72904 ∧ ∃ d : Cut, d.ok ∧ success (step^[N] (initial (0,0) z)) d

lemma tail_sound (hg : g.ok) (h : state g s 0 b x y u v) (d : Cut) (hd : d.ok)
    (m : ℕ) (ok : tailTest g d m b x y u v = true) : success (step^[m%2] s) d := by
  unfold tailTest at ok
  split at ok
  · rename_i he
    rw [he]
    exact close_sound hg h (by decide) d hd ok
  · rw [show m%2 = 1 by omega]
    obtain ⟨_,_,_,_,_,h',e⟩ := act_sound hg (by decide : 0 ≤ 1) h ok
    exact close_sound hg h' (by decide) d hd e

def covers (bits : ℕ) := ∀ i, bits.testBit i = true → solved (point i)

-- Checkpoints split the longest runs across separate kernel reductions.
-- The complete board and both poses must match at each boundary.
structure Snapshot where
  b : ℕ
  x : ℕ
  y : ℕ
  u : ℕ
  v : ℕ

def Snapshot.atState (z : Snapshot) (g : Grid) (s : Configuration) :=
  state g s 0 z.b z.x z.y z.u z.v

def Snapshot.check (z : Snapshot) : Cont := fun b x y u v =>
  decide (b = z.b ∧ x = z.x ∧ y = z.y ∧ u = z.u ∧ v = z.v)

def Snapshot.go (z : Snapshot) (t : Trial) (n : ℕ) (f : Cont) :=
  travel t.g t.radius n f z.b z.x z.y z.u z.v

def initialSnap (a : Seed) (t : Trial) : Snapshot :=
  ⟨both t.l t.r a.B,t.l+a.z,t.r+a.z,a.u,a.u⟩

def origin (t : Trial) := initial (0,0) (point t.i)

lemma begin_walk (a : Seed) (t : Trial) (ha : a.check = true) (ok : startOK a t) :
    (initialSnap a t).atState t.g (step^[2*a.n] (origin t)) := by
  obtain ⟨hg,h₁,h₂,e₁,e₂,ap,_⟩ := ok
  have start : state t.g (origin t) 0 (both t.l t.r 0)
      (t.l+base a.v) (t.r+base a.v) 0 0 := by
    refine ⟨?_,⟨h₁,e₁,rfl,by decide⟩,⟨h₂,e₂,rfl,by decide⟩⟩
    simp [Grid.holds,origin,initial,both]
  exact walk_sound hg ap start (by simp [sub]) a.n ha

lemma link {t : Trial} {z : Snapshot} {n j : ℕ} (w : Snapshot)
    (hg : t.g.ok) (h : z.atState t.g (step^[j] (origin t)))
    (ok : z.go t (2*n) w.check = true) :
    w.atState t.g (step^[2*n+j] (origin t)) := by
  obtain ⟨B,X,Y,U,V,p,q⟩ := travel_sound hg h t.radius (2*n) (f := w.check) ok
  simp only [Snapshot.check,decide_eq_true_eq] at q
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := q
  rw [iterate_add_apply]
  simpa only [Snapshot.atState,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using p

def ready (a : Seed) (t : Trial) : Bool :=
  letI : Decidable (startOK a t) := by
    unfold startOK Grid.ok Grid.fits
    infer_instance
  decide (startOK a t)

lemma ready_sound {a : Seed} {t : Trial} (h : ready a t = true) : startOK a t := by
  simpa only [ready,decide_eq_true_eq] using h

lemma finish {a : Seed} {t : Trial} {z : Snapshot} {j : ℕ}
    (m : ℕ) (h : startOK a t) (hz : z.atState t.g (step^[j] (origin t)))
    (he : m+j = 2*a.n+t.m)
    (ok : z.go t m (tailTest t.g t.d m) = true) : covers (1 <<< t.i) := by
  intro i hi
  rw [Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at hi
  subst i
  obtain ⟨hg,_,_,_,_,_,bnd,hd⟩ := h
  obtain ⟨_,_,_,_,_,p,q⟩ := travel_sound hg hz t.radius m (f := tailTest t.g t.d m) ok
  refine ⟨_,bnd,t.d,hd,?_⟩
  rw [← he,show m+j = m%2+(2*(m/2)+j) by omega,iterate_add_apply,iterate_add_apply]
  exact tail_sound hg p t.d hd m q

lemma leaf (a : Seed) (t : Trial) (ha : a.check = true)
    (ok : (ready a t &&
      (initialSnap a t).go t t.m (tailTest t.g t.d t.m)) = true) : covers (1 <<< t.i) := by
  rw [Bool.and_eq_true] at ok
  have h := ready_sound ok.1
  exact finish t.m h (begin_walk a t ha h) (Nat.add_comm _ _) ok.2


lemma join {m n : ℕ} (hm : covers m) (hn : covers n) : covers (m ||| n) := by
  intro i hi
  rw [Nat.testBit_or,Bool.or_eq_true] at hi
  exact hi.elim (hm i) (hn i)

end FiniteEscape

namespace FiniteEscape

-- Most significant block first, 2048 bits apiece.
def pieces (xs : List ℕ) := xs.foldl (fun b i => Nat.lor (Nat.shiftLeft b 2048) i) 0

def s160_8960 : Seed := ⟨160, 4480,
  (pieces [0xc0000000000000000000000000000000000007f,
    0xfe000000000000000000000000000000000000ffff000000000000000000000000000000000061ffff000000000000000000000000000000000ce1fffe000000000000000000000000000000001ffffffd800000000000000000000000000000003fffffffb00000000000000000000000000000003ffffffff80000000000000000000000000000001ffffffffc0000000000000000000000000000000ffffffffc0000000000000000000000000000000ffffffffc0000000000000000000000000000001ffffffffe0000000000000000000000000000003ffffffffe0000000000000000000000000000007ffffffffc0000000000000000000000000000,
    0x7ffffffff80000000000000000000000000000003fffffffe00000000000000000000000000000001ffffffff00000000000000000000000000000007ffffffff8000000000000000000000000000000effffffff8000000000000000000000000000000ffffffffe00000000000000000000000000000007fffffffec000000000000000000000000000001fffffffffe000000000000000000000000000003ffffffffff000000000000000000000000000007dfffffffff000000000000000000000000000007ffffffffff000000000000000000000000000003ffffffffff000000000000000000000000000003fffffffffe00000000000000000000,
    0x3fffffffecc000000000000000000000000000003ffffff1f00000000000000000000000000000003ffffff9f00000000000000000000000000000003ffffff9e00000000000000000000000000000003ffffff8c00000000000000000000000000000003ffffff8000000000000000000000000000000007ff71f7000000000000000000000000000000000fff6186000000000000000000000000000000000fff0000000000000000000000000000000000000ff80000000000000000000000000000000000000ff80000000000000000000000000000000000003ffc0000000000000000000000000000000000003ffe00000000000000000000,
    0x1e7e0000000000000000000000000000000000000c1c00000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]),
  (pieces [0xc0000000000000000000000000000000000007f,
    0xf200000000000000000000000000000000000080010000000000000000000000000000000000610105000000000000000000000000000000000cc10dee000000000000000000000000000000001c60d735800000000000000000000000000000002af0795f3000000000000000000000000000000022fff6cfe80000000000000000000000000000001be42db5bc00000000000000000000000000000008454476ec0000000000000000000000000000000744c8d81400000000000000000000000000000019d20c9db200000000000000000000000000000025d04e363a00000000000000000000000000000041869bd4ac0000000000000000000000000000,
    0x443813a4380000000000000000000000000000002f3df335a0000000000000000000000000000000054606ae9000000000000000000000000000000051ef018b38000000000000000000000000000000a13cbff9880000000000000000000000000000008327fccf400000000000000000000000000000004d23bb634c000000000000000000000000000001c770ad6fd2000000000000000000000000000002616507d7c10000000000000000000000000000045648a6fb410000000000000000000000000000047ff1be5e21000000000000000000000000000002ef6278918d0000000000000000000000000000024928458cbe00000000000000000000,
    0x299356c2acc00000000000000000000000000000279abfd0900000000000000000000000000000002648d8089000000000000000000000000000000022c66409200000000000000000000000000000000ce19808c000000000000000000000000000000025be1e680000000000000000000000000000000049b30f3000000000000000000000000000000000fb76186000000000000000000000000000000000f210000000000000000000000000000000000000db000000000000000000000000000000000000000300000000000000000000000000000000000002f3400000000000000000000000000000000000039d200000000000000000000,
    0x125a0000000000000000000000000000000000000c0c00000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]), 3252, 0⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
lemma s160_8960_ok : s160_8960.check = true := by decide +kernel

def s160_10176 : Seed := ⟨160, 5088,
  (pieces [0xcfff300000000000000000000000000000000001dffff80000000000000000000000000000000003fffffc0000000000000000000000000000000003fff,
    0xffc000000000000000000000000000000000ffffffcc00000000000000000000000000000000ffffffff8000000000000000000000000000000cffffffff8000000000000000000000000000001ffffffdff8000000000000000000000000000003fffffffffc000000000000000000000000000003fffffffffe000000000000000000000000000001fffffffffe000000000000000000000000000006fffffffff800000000000000000000000000000efffffffffc00000000000000000000000000001ffffffffffe00000000000000000000000000001fffffffffff00000000000000000000000000000fffffffffff800000000000000000000000000,
    0x37ffffffffff80000000000000000000000000007ffffffffe7f0000000000000000000000000000f9ffffffff7f0000000000000000000000000000ffffffffffbf80000000000000000000000000007effffffff9f80000000000000000000000000007ffffffffe0f0000000000000000000000000000fffffffffec60000000000000000000000000000ffffffffffe000000000000000000000000000007ffffffffff000000000000000000000000000007dfffffffff000000000000000000000000000007ffffffffff000000000000000000000000000003ffffffffff000000000000000000000000000003fffffffffe00000000000000000000,
    0x3fffffffecc000000000000000000000000000003ffffff1f00000000000000000000000000000003ffffff9f00000000000000000000000000000003ffffff9e00000000000000000000000000000003ffffff8c00000000000000000000000000000003ffffff8000000000000000000000000000000007ff71f7000000000000000000000000000000000fff6186000000000000000000000000000000000fff0000000000000000000000000000000000000ff80000000000000000000000000000000000000ff80000000000000000000000000000000000003ffc0000000000000000000000000000000000003ffe00000000000000000000,
    0x1e7e0000000000000000000000000000000000000c1c00000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]),
  (pieces [0xcfff3000000000000000000000000000000000019003c80000000000000000000000000000000002c0031c0000000000000000000000000000000002120,
    0x9400000000000000000000000000000000080e00acc00000000000000000000000000000000e6c1044b8000000000000000000000000000000cd28dece50000000000000000000000000000001c705734dd0000000000000000000000000000002ae2795f1040000000000000000000000000000022ebf6cf46e000000000000000000000000000001bbe2db56ba00000000000000000000000000000687944768a000000000000000000000000000000c160c8d80240000000000000000000000000000166e20c9da8e000000000000000000000000000011ec84e363390000000000000000000000000000082769bd4a2f800000000000000000000000000,
    0x325b813a4353800000000000000000000000000046f3df335a1100000000000000000000000000008854606ae9590000000000000000000000000000811ef018b3b480000000000000000000000000004213cbff9896800000000000000000000000000064327fccf40f0000000000000000000000000000bcd23bb634c600000000000000000000000000008c770ad6fd2000000000000000000000000000004616507d7c10000000000000000000000000000049648a6fb410000000000000000000000000000063ff1be5e210000000000000000000000000000006f6278918d0000000000000000000000000000014928458cbe00000000000000000000,
    0x199356c2acc00000000000000000000000000000179abfd0900000000000000000000000000000001648d808900000000000000000000000000000001ec66409200000000000000000000000000000003a219808c00000000000000000000000000000003dde1e68000000000000000000000000000000004ad30f3000000000000000000000000000000000fb76186000000000000000000000000000000000f2d0000000000000000000000000000000000000db000000000000000000000000000000000000000300000000000000000000000000000000000002f3400000000000000000000000000000000000039d200000000000000000000,
    0x125a0000000000000000000000000000000000000c0c00000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]), 5774, 0⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 20000000 in
lemma s160_10176_ok : s160_10176.check = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 600000000 in
lemma table : covers 0x8000000000040000000000200000000005000000000028000000000040000000000a00000000005 := by
  -- (1,-44), N = 10285
  have c0 : covers (1 <<< 0) :=
    leaf s160_10176 ⟨0, ⟨160,160,108,30,80⟩, 7678, 639, 1280, 109,
      ⟨(-2,-2), (-2,-2), (-19,5), (-18,-39)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (1,-40), N = 10285
  have c2 : covers (1 <<< 2) :=
    leaf s160_10176 ⟨2, ⟨160,160,104,30,76⟩, 7038, 639, 1280, 109,
      ⟨(-2,-2), (-2,-2), (-19,5), (-18,-35)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (3,-44), N = 10181
  have c45 : covers (1 <<< 45) :=
    leaf s160_10176 ⟨45, ⟨160,160,108,28,80⟩, 7676, 639, 480, 5,
      ⟨(-2,-2), (-2,-2), (-17,7), (-14,-37)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (3,-40), N = 10181
  have c47 : covers (1 <<< 47) :=
    leaf s160_10176 ⟨47, ⟨160,160,104,28,76⟩, 7036, 639, 480, 5,
      ⟨(-2,-2), (-2,-2), (-17,7), (-14,-33)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (5,-44), N = 10181
  have c90 : covers (1 <<< 90) :=
    leaf s160_10176 ⟨90, ⟨160,160,108,28,80⟩, 7676, 641, 480, 5,
      ⟨(-2,-2), (-2,-2), (-17,7), (-12,-37)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (7,-44), N = 10181
  have c135 : covers (1 <<< 135) :=
    leaf s160_10176 ⟨135, ⟨160,160,108,28,80⟩, 7676, 643, 480, 5,
      ⟨(-2,-2), (-2,-2), (-17,7), (-10,-37)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (7,-40), N = 13705
  have c137 : covers (1 <<< 137) :=
    leaf s160_8960 ⟨137, ⟨160,160,104,96,76⟩, 7104, 711, 3040, 4745,
      ⟨(-2,-2), (-2,-2), (-84,-61), (-10,-33)⟩⟩ s160_8960_ok (by decide +kernel)

  -- (9,-44), N = 12105
  have c180 : covers (1 <<< 180) :=
    leaf s160_8960 ⟨180, ⟨160,160,108,66,80⟩, 7714, 683, 2400, 3145,
      ⟨(-2,-2), (-2,-2), (-54,-31), (-8,-37)⟩⟩ s160_8960_ok (by decide +kernel)

  -- (9,-40), N = 35807
  have c182 : covers (1 <<< 182) :=
    leaf s160_8960 ⟨182, ⟨160,161,517,39,489⟩, 73616, 67225, 3360, 26847,
      ⟨(2,2), (-2,-2), (30,-44), (-503,-475)⟩⟩ s160_8960_ok (by decide +kernel)

  -- (11,-44), N = 10181
  have c225 : covers (1 <<< 225) :=
    leaf s160_10176 ⟨225, ⟨160,160,108,28,80⟩, 7676, 647, 480, 5,
      ⟨(-2,-2), (-2,-2), (-17,7), (-6,-37)⟩⟩ s160_10176_ok (by decide +kernel)

  -- (13,-44), N = 18978
  have c270 : covers (1 <<< 270) :=
    leaf s160_8960 ⟨270, ⟨160,161,203,39,175⟩, 23062, 16035, 3840, 10018,
      ⟨(-2,-2), (-2,-2), (-186,-163), (27,-67)⟩⟩ s160_8960_ok (by decide +kernel)

  -- (15,-44), N = 12121
  have c315 : covers (1 <<< 315) :=
    leaf s160_8960 ⟨315, ⟨160,160,108,66,80⟩, 7714, 689, 3200, 3161,
      ⟨(-2,-2), (-2,-2), (-54,-31), (-2,-37)⟩⟩ s160_8960_ok (by decide +kernel)

  exact (join (join (join c0 (join c2 c45)) (join c47 (join c90 c135))) (join (join c137 (join c180 c182)) (join c225 (join c270 c315))))

-- Period doubling and drift from mo-404618.R2.H1.R2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-404618.R2.H1.R2.lean#L1253-L1317 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-404618.R2.H1.R2.lean#L1561-L1708 (via LTS Wiki)
-- Credit: @kumagi
theorem conf_eq {s t : Configuration} (hb : s.black = t.black)
    (hf : s.first = t.first) (hs : s.second = t.second) : s = t := by
  cases s
  cases t
  simp_all

theorem toggle_flip (B : Finset Cell) (p q : Cell) :
    decide (q ∈ toggle B p) = (decide (p = q) ^^ decide (q ∈ B)) := by
  by_cases h : p = q
  · subst q
    by_cases e : p ∈ B <;> simp [toggle,e]
  · have hx := Ne.symm h
    by_cases e : p ∈ B <;> simp [toggle,e,h,hx]

theorem toggle_comm (B : Finset Cell) (p q : Cell) :
    toggle (toggle B p) q = toggle (toggle B q) p := by
  apply Finset.ext
  intro r
  rw [← decide_eq_decide, toggle_flip,toggle_flip,toggle_flip,toggle_flip,Bool.xor_left_comm]

theorem swap_iterate (t : ℕ) (s : Configuration) :
    step^[t] ⟨s.black,s.second,s.first⟩ =
    ⟨(step^[t] s).black,(step^[t] s).second,(step^[t] s).first⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    exact conf_eq (toggle_comm _ _ _) rfl rfl

theorem returns_form (p q : Cell) (t : ℕ) :
    Returns p q t ↔ step^[t] (initial p q) = initial p q ∨
      step^[t] (initial p q) = initial q p := by
  constructor
  · rintro ⟨hb,h⟩
    rcases h with ⟨hf,hs⟩|⟨hf,hs⟩
    · exact Or.inl (conf_eq hb hf hs)
    · exact Or.inr (conf_eq hb hf hs)
  · intro h
    unfold Returns
    dsimp only
    rcases h with h|h
    · rw [h]
      exact ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
    · rw [h]
      exact ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩

theorem twice {p q : Cell} {t : ℕ} (h : Returns p q t) :
    step^[t+t] (initial p q) = initial p q := by
  rw [Function.iterate_add_apply]
  rcases (returns_form p q t).mp h with h|h
  · rw [h,h]
  · rw [h]
    have e := swap_iterate t (initial p q)
    rw [h] at e
    exact e

theorem periodic_extension {s : Configuration} {T : ℕ} (h : step^[T] s = s)
    (m t : ℕ) : step^[T*m+t] s = step^[t] s := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show T*m.succ+t = T*m+t+T by rw [Nat.mul_succ]; omega,
      Function.iterate_add_apply, h, ih]

lemma shifted_move (s t : Finset Cell) (u v : Ant) (d : Cell)
    (e : v = ⟨u.position + d, u.direction⟩)
    (h : u.position + d ∈ t ↔ u.position ∈ s) :
    moveAnt t v = ⟨(moveAnt s u).position + d, (moveAnt s u).direction⟩ := by
  subst v
  rcases u with ⟨p,⟨x,y⟩⟩
  change p + d ∈ t ↔ p ∈ s at h
  by_cases k : p ∈ s <;> simp [moveAnt, h, k, Prod.ext_iff] <;> constructor <;> ring

lemma shifted_toggles (s t : Finset Cell) (x y z a b : Cell)
    (h : z + a ∈ t ↔ z ∈ s)
    (hy : y + b = z + a ↔ y = z) :
    z + a ∈ toggle (toggle t (x+a)) (y+b) ↔ z ∈ toggle (toggle s x) y := by
  simp only [toggle_mem, hy, add_left_inj, h]

/-- Propagate the two local board comparisons simultaneously. Positions outside
the forward regions are unconstrained, including all debris behind the ants. -/
lemma repeat_block (s : Configuration) (L : ℕ) (a b : Cell) (U V : Cell → Prop)
    (ua : ∀ z, U z → U (z+a)) (vb : ∀ z, V z → V (z+b))
    (sep : a = b ∨ ∀ z, U z → V z → False)
    (path : ∀ i < L, U (step^[i] s).first.position ∧ V (step^[i] s).second.position)
    (fa : (step^[L] s).first = ⟨s.first.position + a, s.first.direction⟩)
    (fb : (step^[L] s).second = ⟨s.second.position + b, s.second.direction⟩)
    (ca : ∀ z, U z → (z+a ∈ (step^[L] s).black ↔ z ∈ s.black))
    (cb : ∀ z, V z → (z+b ∈ (step^[L] s).black ↔ z ∈ s.black)) (m : ℕ) :
    (step^[L*m] s).first.position = s.first.position + m • a := by
  let matchAt := fun (n : ℕ) (r t : Configuration) =>
    t.first = ⟨r.first.position + n • a, r.first.direction⟩ ∧
    t.second = ⟨r.second.position + n • b, r.second.direction⟩ ∧
    (∀ z, U z → (z+n • a ∈ t.black ↔ z ∈ r.black)) ∧
    (∀ z, V z → (z+n • b ∈ t.black ↔ z ∈ r.black))
  have advance (W : Cell → Prop) (d : Cell) (cl : ∀ z, W z → W (z+d))
      (z : Cell) (h : W z) (n : ℕ) : W (z+n • d) := by
    induction n with
    | zero => simpa
    | succ n ih => rw [succ_nsmul, ← add_assoc]; exact cl _ ih
  have pair (n : ℕ) (x y : Cell) (hx : U x) (hy : V y) :
      x+n • a = y+n • b ↔ x = y := by
    rcases sep with eq | disj
    · rw [eq, add_left_inj]
    constructor
    · intro e
      exact (disj _ (advance U a ua x hx n) (e.symm ▸ advance V b vb y hy n)).elim
    · rintro rfl
      exact (disj x hx hy).elim
  have sameStep (n : ℕ) (r t : Configuration) (h : matchAt n r t)
      (x : U r.first.position) (y : V r.second.position) :
      matchAt n (step r) (step t) := by
    obtain ⟨f,g,c,d⟩ := h
    refine ⟨shifted_move _ _ _ _ _ f (c _ x), shifted_move _ _ _ _ _ g (d _ y), ?_, ?_⟩
    · intro z hz
      simp only [step,f,g]
      apply shifted_toggles _ _ _ _ _ _ _ (c z hz)
      rw [eq_comm, pair _ _ _ hz y, eq_comm]
    · intro z hz
      simp only [step,f,g,toggle_mem, add_left_inj,
        pair n _ _ x hz, d z hz]
  have all (n : ℕ) : matchAt n s (step^[L*n] s) := by
    induction n with
    | zero => simp [matchAt]
    | succ n ih =>
      have block (i : ℕ) (hi : i ≤ L) :
          matchAt n (step^[i] s) (step^[i] (step^[L*n] s)) := by
        induction i with
        | zero => exact ih
        | succ i ih' =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply' step i]
          exact sameStep _ _ _ (ih' (by omega)) (path i hi).1 (path i hi).2
      obtain ⟨f,g,c,d⟩ := block L le_rfl
      rw [Nat.mul_succ, Nat.add_comm (L*n) L, Function.iterate_add_apply]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [f,fa,succ_nsmul, add_comm (n • a), ← add_assoc]
      · rw [g,fb,succ_nsmul, add_comm (n • b), ← add_assoc]
      · intro z hz
        rw [succ_nsmul, add_comm (n • a), ← add_assoc, c _ (ua _ hz), ca _ hz]
      · intro z hz
        rw [succ_nsmul, add_comm (n • b), ← add_assoc, d _ (vb _ hz), cb _ hz]
  exact congrArg Ant.position (all m).1

lemma board_agrees (s t : Finset Cell) (d : Cell) (U : Cell → Prop)
    (hc : (∀ z ∈ s, U z → z+d ∈ t) ∧ (∀ z ∈ t, U (z-d) → z-d ∈ s)) :
    ∀ z, U z → (z+d ∈ t ↔ z ∈ s) := by
  intro z hz
  constructor
  · intro hit
    have back := hc.2 (z+d) hit
    rw [add_sub_cancel_right] at back
    exact back hz
  · exact fun h => hc.1 z h hz

lemma drift_ne (x a : Cell) (m : ℕ) (hm : 0 < m) (ha : a.1.natAbs = 2) :
    x ≠ x + m • a := by
  intro shift
  have dx := congrArg Prod.fst shift
  change x.1 = x.1 + m • a.1 at dx
  rw [nsmul_eq_mul] at dx
  have hn : (m : ℤ) * a.1 = 0 := by omega
  rcases mul_eq_zero.mp hn with e | e <;> omega

/-- After a return, the labelled positions repeat after at most twice as many steps.
A certified translation of a forward quadrant contradicts this periodicity. -/
lemma good_of_solved (x y : ℤ) (u : solved (x,y)) : AntBridge.Good x y := by
  intro T least
  obtain ⟨N,_,⟨a,b,p,q⟩,⟨_,_,_,_,⟨xa,_⟩,_,sep⟩,path,fa,fb,ca,cb⟩ := u
  dsimp only at xa sep
  let s := step^[N] (initial (0,0) (x,y))
  have cl (d c z : Cell) (hz : front d c z) : front d c (z+d) := by
    simp only [front, Prod.fst_add, Prod.snd_add] at *
    constructor
    · nlinarith [sq_nonneg d.1,hz.1]
    · nlinarith [sq_nonneg d.2,hz.2]
  have dis : a = b ∨ ∀ z, front a p z → front b q z → False := by
    rcases sep with eq | ⟨u,v⟩ | ⟨u,v⟩
    · exact Or.inl eq
    · right
      intro z hz hw
      rw [u] at v
      have h1 := hz.1
      rw [u] at h1
      linarith [hw.1]
    · right
      intro z hz hw
      rw [u] at v
      have h2 := hz.2
      rw [u] at h2
      linarith [hw.2]
  have shift := repeat_block s 104 a b (front a p) (front b q) (cl a p) (cl b q)
    dis path fa fb (board_agrees s.black (step^[104] s).black a (front a p) ca)
    (board_agrees s.black (step^[104] s).black b (front b q) cb) (T + T)
  have ret := twice least.1.2
  have rep : step^[104*(T+T)] s = s := by
    unfold s
    rw [← Function.iterate_add_apply, Nat.mul_comm]
    exact periodic_extension ret 104 N
  rw [rep] at shift
  exact (drift_ne _ a (T+T) (Nat.add_pos_left least.1.1 _) xa shift).elim

end FiniteEscape

theorem AntBridge.escape (i : ℕ) (h : (0x8000000000040000000000200000000005000000000028000000000040000000000a00000000005 : ℕ).testBit i = true) :
    AntBridge.Good (↑(2*(i/45)+1 : ℕ)) ((↑(2*(i%45) : ℕ) : ℤ)-44) :=
  FiniteEscape.good_of_solved _ _ (FiniteEscape.table i h)


namespace AntBridge

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
private theorem routing :
    ∀ i : Fin 1080, 1 ≤ 2*(i.val / 45)+1 → 2*(i.val / 45)+1 ≤ 15 →
      i.val % 45 < 22 → (i.val % 45)%2 = 0 →
      11 + 2*(i.val%45) ≤ 2*(i.val/45)+1+44 →
      2*(i.val/45)+1+44 ≤ 75 + 2*(i.val%45) →
      (0x2200a88aa005540500150020a02828a800005015550000200a8aa80045500011500a02008a82001040011450 : ℕ).testBit i.val = true ∨
      (0x2200a88aa005540500150020a02828a800005015550000200a8aa80045500011500a02008a82001040011450 : ℕ).testBit (45*(i.val/45)+44-i.val%45) = true ∨
      (0x8000000000040000000000200000000005000000000028000000000040000000000a00000000005 : ℕ).testBit i.val = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem route (x y : ℤ) (hx : 1 ≤ x) (hxx : x ≤ 15)
    (ho : Odd x.natAbs) (hl : -44 ≤ y) (hy : y < 0) (h4 : y % 4 = 0)
    (hd : 11 ≤ x.natAbs + y.natAbs) (hmax : x - y ≤ 75) :
    Good x y ∨ Good x (-y) := by
  obtain ⟨k,hk⟩ := ho
  let i := 45 * (x.toNat / 2) + (y+44).toNat / 2
  have hi : i < 1080 := by unfold i; omega
  have hx0 : i/45 = x.toNat/2 := by unfold i; omega
  have hy0 : i%45 = (y+44).toNat/2 := by unfold i; omega
  have ax : (↑(2*(i/45)+1 : ℕ) : ℤ) = x := by omega
  have ay : (↑(2*(i%45) : ℕ) : ℤ) - 44 = y := by omega
  have r := routing ⟨i,hi⟩ (by dsimp; omega) (by dsimp; omega)
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  rcases r with m | m | m
  · have hit := meet i m
    rw [ax,ay] at hit
    exact .inl hit
  · let j := 45*(i/45)+44-i%45
    have hit := meet j m
    have bx : (↑(2*(j/45)+1 : ℕ) : ℤ) = x := by unfold j; omega
    have by' : (↑(2*(j%45) : ℕ) : ℤ) - 44 = -y := by unfold j; omega
    rw [bx,by'] at hit
    exact .inr hit
  · have esc := escape i m
    rw [ax,ay] at esc
    exact .inl esc

end AntBridge

theorem OMA.solution : OMA.R_mo_404618_R3_H1_R1.H1 := by
  intro x y hx hxx ho hy h4 hd hmax
  apply AntBridge.close x y ho hy (by apply Nat.even_iff.mpr; omega)
  by_cases hl : -44 ≤ y
  · exact AntBridge.route x y (by omega) hxx ho hl hy h4 hd hmax
  · exact .inr (AntBridge.far x y (by omega) (by omega) ho (by omega) h4)
