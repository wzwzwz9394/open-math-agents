import OMAReductions.R_mo_509392_R1_H2_R1_H1_R1

-- Credit: @bigdegenenergy
-- The layer construction and its splice are due to @mariebks.
open OMA.S_mo_509392 OMA.R_mo_509392_R1_H2_R1_H1_R1

namespace OMA.P_mo_509392_R1_H2_R1_H1_R1_H2

private def Black (p : Cell) : Prop := (p.1 + p.2) % 2 = 0

private def Directed (m : Cell → Cell) (p q : Cell) : Prop :=
  adjacent p q ∧ (Black p → m p = q) ∧ (¬ Black q → m q = p)

private theorem splitLast {M : Finset Cell} (l : List Cell)
    (h : ∃ v ∈ l, v ∈ M) :
    ∃ (pre post : List Cell) (v : Cell), l = pre ++ v :: post ∧
      v ∈ M ∧ ∀ w ∈ post, w ∉ M := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases hs : ∃ v ∈ l, v ∈ M
    · obtain ⟨pre,post,v,hv,hm,hno⟩ := ih hs
      exact ⟨a :: pre,post,v,congrArg (List.cons a) hv,hm,hno⟩
    · obtain ⟨v,hv,hm⟩ := h
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨[],l,v,rfl,hm,fun w hw hwM => hs ⟨w,hw,hwM⟩⟩
      · exact (hs ⟨v,hv,hm⟩).elim

private theorem spanCycle {m : Cell → Cell} {C L T : Set Cell} (hCL : C ⊆ L)
    (x : Cell) (t : List Cell) (ht : (x :: t).IsChain (Directed m))
    (htd : (x :: t).Nodup) (hmem : ∀ v, v ∈ x :: t ↔ v ∈ C)
    (M : Finset Cell) (hM : M.Nonempty) (hMC : ∀ v ∈ M, v ∈ C)
    (hlink : ∀ v ∈ M, ∃ b y, y ∈ T ∧ (v :: (b ++ [y])).IsChain (Directed m) ∧
      b.Nodup ∧ ∀ w ∈ b, w ∈ L ∧ w ∉ C) :
    ∃ (p : List Cell) (y : Cell), y ∈ T ∧ p.head? = some x ∧
      (p ++ [y]).IsChain (Directed m) ∧ p.Nodup ∧ M.card ≤ p.length ∧
      ∀ v ∈ p, v ∈ L := by
  obtain ⟨u,hu⟩ := hM
  obtain ⟨a,q,v,hv,hvM,hq⟩ := splitLast (x :: t) ⟨u,(hmem u).mpr (hMC u hu),hu⟩
  obtain ⟨b,y,hy,hvb,hbd,hb⟩ := hlink v hvM
  have hsplit : x :: t = (a ++ [v]) ++ q := by simpa using hv
  have ha : (a ++ [v]).Nodup := by rw [hsplit] at htd; exact htd.of_append_left
  have haC : ∀ w ∈ a ++ [v], w ∈ C := by
    intro w hw
    exact (hmem w).mp (hsplit.symm ▸ List.mem_append_left _ hw)
  have hcard : M.card ≤ (a ++ [v]).length := by
    let F : Finset Cell := ⟨a ++ [v], ha⟩
    apply Finset.card_le_card (t := F)
    intro w hw
    have hw' := (hmem w).mpr (hMC w hw)
    rw [hsplit] at hw'
    exact (List.mem_append.mp hw').resolve_right (fun h => hq w h hw)
  refine ⟨(a ++ [v]) ++ b,y,hy,?_,?_,ha.append hbd ?_,?_,?_⟩
  · cases a <;> exact congrArg List.head? hv.symm
  · rw [hv] at ht
    rw [List.append_assoc, List.append_assoc]
    exact List.isChain_split.mpr ⟨(List.isChain_split.mp ht).1,hvb⟩
  · rw [List.disjoint_left]
    exact fun w hw hb' => (hb w hb').2 (haC w hw)
  · exact hcard.trans (by simp)
  · intro w hw
    exact (List.mem_append.mp hw).elim (fun h => hCL (haC w h)) (fun h => (hb w h).1)

private theorem assembleChain {m : Cell → Cell} {h k : ℕ}
    {cycle band : ℕ → Set Cell} {s : Cell} (hs : s ∈ cycle 0) (hk : 0 < k)
    (hc : ∀ i ≤ h, cycle i ⊆ band i)
    (hd : ∀ i j, i < j → j ≤ h → Disjoint (band i) (band j))
    (rotate : ∀ i < h, ∀ x ∈ cycle i, ∃ t : List Cell,
      (x :: t).IsChain (Directed m) ∧ (x :: t).Nodup ∧ ∀ v, v ∈ x :: t ↔ v ∈ cycle i)
    (ports : ∀ i < h, ∃ M : Finset Cell, k ≤ M.card ∧ (∀ x ∈ M, x ∈ cycle i) ∧
      ∀ x ∈ M, ∃ (b : List Cell) (y : Cell), y ∈ cycle (i+1) ∧
        (x :: (b ++ [y])).IsChain (Directed m) ∧ b.Nodup ∧
        ∀ v ∈ b, v ∈ band i ∧ v ∉ cycle i) :
    ∃ (p : List Cell) (y : Cell), y ∈ cycle h ∧
      (p ++ [y]).head? = some s ∧ (p ++ [y]).IsChain (Directed m) ∧ p.Nodup ∧
      h*k ≤ p.length ∧ ∀ v ∈ p, ∃ j < h, v ∈ band j := by
  have go : ∀ i ≤ h, ∃ (p : List Cell) (y : Cell), y ∈ cycle i ∧
      (p ++ [y]).head? = some s ∧ (p ++ [y]).IsChain (Directed m) ∧ p.Nodup ∧
      i*k ≤ p.length ∧ ∀ v ∈ p, ∃ j < i, v ∈ band j := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨[],s,hs,rfl,List.isChain_singleton _,List.nodup_nil,by simp,by simp⟩
    | succ i ih =>
      intro hi
      have hil : i < h := hi
      obtain ⟨p,x,hx,hhead,hpc,hpd,hpl,hpm⟩ := ih hil.le
      obtain ⟨l,hl,hld,hlm⟩ := rotate i hil x hx
      obtain ⟨M,hMk,hMC,hlink⟩ := ports i hil
      obtain ⟨q,y,hy,hqhead,hqc,hqd,hql,hqm⟩ :=
        spanCycle (hc i hil.le) x l hl hld hlm M
          (Finset.card_pos.mp (hk.trans_le hMk)) hMC hlink
      have hdis : p.Disjoint q := by
        rw [List.disjoint_left]
        intro w hw₁ hw₂
        obtain ⟨j,hj,hwj⟩ := hpm w hw₁
        exact Set.disjoint_left.mp (hd j i hj hil.le) hwj (hqm w hw₂)
      refine ⟨p ++ q,y,hy,?_,?_,hpd.append hqd hdis,?_,?_⟩
      · simpa [List.append_assoc, hqhead] using hhead
      · obtain ⟨q',rfl⟩ := List.head?_eq_some_iff.mp hqhead
        rw [List.append_assoc]
        exact List.isChain_split.mpr ⟨hpc,hqc⟩
      · rw [Nat.succ_mul, List.length_append]
        exact Nat.add_le_add hpl (hMk.trans hql)
      · intro w hw
        rcases List.mem_append.mp hw with hw | hw
        · obtain ⟨j,hj,hjw⟩ := hpm w hw
          exact ⟨j,by omega,hjw⟩
        · exact ⟨i,by omega,hqm w hw⟩
  exact go h le_rfl

private theorem chainRespects {n : ℕ} {m : Cell → Cell} {l : List Cell}
    {s z : Cell} (hb : Black s) (hw : ¬ Black z)
    (hfirst : l.head? = some s) (hlast : l.getLast? = some z)
    (hc : l.IsChain (Directed m)) (hn : l.Nodup) (hboard : ∀ v ∈ l, onBoard n v) :
    respectingPath n m l := by
  refine ⟨hboard,hn,hc.imp (fun _ _ h => h.1),?_⟩
  intro v hv _
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hv
  by_cases hblack : Black v
  · cases b with
    | nil =>
      have h : v = z := by simpa using hlast
      exact (hw (h ▸ hblack)).elim
    | cons w b =>
      have he := (List.isChain_cons_cons.mp hc.right_of_append).1
      exact Or.inl ⟨a,b,by simp [he.2.1 hblack]⟩
  · by_cases ha : a = []
    · subst a
      exact (hblack ((Option.some.inj hfirst).symm ▸ hb)).elim
    · let w := a.getLast ha
      have he := hc.rel_getLast_head_of_append ha (by simp)
      right
      rw [show m v = w from he.2.2 hblack]
      exact ⟨a.dropLast,b,by
        have eq : a.dropLast ++ [w] = a := List.dropLast_append_getLast ha
        calc
          _ = (a.dropLast ++ [w]) ++ v :: b := by simp
          _ = _ := by rw [eq]⟩

theorem finish : H2 := by
  intro n m E cert
  obtain ⟨h,k,cycle,band,s,hh,hk,hk₀,hs,hsb,hsub,hclean,hdis,hrot,hports,hend⟩ := cert
  obtain ⟨p,y,hy,hhead,hchain,hn,hlen,hprev⟩ :=
    assembleChain hs hk₀ hsub hdis hrot hports
  have hscore : n^2 ≤ 80000 * p.length := by
    rw [pow_two]
    refine (Nat.mul_le_mul hh hk).trans ?_
    rw [mul_mul_mul_comm]
    exact Nat.mul_le_mul_left 80000 hlen
  let clean (v : Cell) := onBoard n v ∧ v ∉ E
  have prevClean : ∀ v ∈ p, clean v := by
    intro v hv
    obtain ⟨j,hj,hvj⟩ := hprev v hv
    exact hclean j hj.le v hvj
  have finalClean : ∀ v ∈ cycle h, clean v :=
    fun v hv => hclean h le_rfl v (hsub h le_rfl hv)
  have fresh : ∀ v ∈ cycle h, v ∉ p := by
    intro v hv hvp
    obtain ⟨j,hj,hvj⟩ := hprev v hvp
    exact Set.disjoint_left.mp (hdis j h hj le_rfl) hvj (hsub h le_rfl hv)
  have use (t : List Cell) (z : Cell) (hwhite : ¬ Black z)
      (hf : t.head? = some s) (hl : t.getLast? = some z)
      (hc : t.IsChain (Directed m)) (hd : t.Nodup)
      (hc' : ∀ v ∈ t, clean v) (hsize : p.length ≤ t.length) :
      ∃ l : List Cell, respectingPath n m l ∧ (∀ v ∈ l, v ∉ E) ∧ n^2 ≤ 80000*l.length :=
    ⟨t,chainRespects hsb hwhite hf hl hc hd (fun v hv => (hc' v hv).1),
      fun v hv => (hc' v hv).2,hscore.trans (Nat.mul_le_mul_left _ hsize)⟩
  have hpy : ∀ v ∈ p ++ [y], clean v := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact prevClean v hv
    · exact (List.mem_singleton.mp hv).symm ▸ finalClean y hy
  have hpynd : (p ++ [y]).Nodup := hn.append (List.nodup_singleton y) (by
    rw [List.disjoint_left]
    intro v hv hvy
    exact fresh y hy ((List.mem_singleton.mp hvy) ▸ hv))
  by_cases hyb : Black y
  · obtain ⟨z,hz,hyz,hzw⟩ := hend y hy hyb
    apply use ((p ++ [y]) ++ [z]) z hzw
    · rw [List.head?_append, hhead]
      rfl
    · simp
    · rw [List.append_assoc]
      exact List.isChain_split.mpr ⟨hchain,List.isChain_pair.mpr hyz⟩
    · apply hpynd.append (List.nodup_singleton z)
      rw [List.disjoint_left]
      intro v hv hvz
      have heq := List.mem_singleton.mp hvz
      subst v
      rcases List.mem_append.mp hv with h | h
      · exact fresh z hz h
      · exact hzw ((List.mem_singleton.mp h).symm ▸ hyb)
    · intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact hpy v hv
      · exact (List.mem_singleton.mp hv).symm ▸ finalClean z hz
    · simp
  · exact use (p ++ [y]) y hyb hhead (by simp) hchain hpynd hpy (by simp)

end OMA.P_mo_509392_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_509392_R1_H2_R1_H1_R1.H2 :=
  OMA.P_mo_509392_R1_H2_R1_H1_R1_H2.finish
