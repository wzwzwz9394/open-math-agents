import OMAReductions.R_oeis_a331729_R1_H2_R1

-- Credit: @rongou
/-!
Suppose the next Ulam number q equals h+t, where h,s,t are the three largest
old terms. The only sum of two distinct old terms above q is h+s.
Thus at least one of q+1 and q+2 is uniquely represented after q is added.
Three consecutive old terms above 2 are impossible because the third would
have the two representations s+1 and t+2.
-/
open OMA.S_oeis_a331729 OMA.R_oeis_a331729_R1

private lemma seeds_mem (k : ℕ) : 1 ∈ terms k ∧ 2 ∈ terms k := by
  induction k with
  | zero => decide
  | succ k ih => exact ⟨List.mem_cons_of_mem _ ih.1, List.mem_cons_of_mem _ ih.2⟩

private lemma gap_third {k h s t : ℕ} {r : List ℕ} (hk : 18 ≤ k)
    (hl : terms (k+1) = h :: s :: t :: r) : t+2 < h := by
  have tail := (List.cons.inj hl).2
  change terms k = s :: t :: r at tail
  have hh := (List.cons.inj hl).1
  change next (terms k) = h at hh
  obtain ⟨x,y,z,eq,ord,_,_⟩ := terms_shape k
  rw [← eq, tail] at ord
  have hst : t < s := List.rel_of_pairwise_cons ord List.mem_cons_self
  have hr : r.length = k := by
    have len := terms_length k
    rw [tail] at len
    simp at len
    omega
  have ht := u_ge (k+1) (by omega)
  rw [(u_head k s t r tail hr).2] at ht
  have nonempty := cand_mem s t r ord (by omega)
  have un := (Nat.sInf_mem ⟨_,nonempty⟩).2
  change (((s::t::r).toFinset ×ˢ (s::t::r).toFinset).filter
    fun p => p.1 < p.2 ∧ p.1+p.2 = next (s::t::r)).card = 1 at un
  rw [← tail,hh] at un
  have sh := (next_spec s t r ord (by omega)).1
  rw [← tail,hh] at sh
  by_contra! hg
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp un
  have hit (a b : ℕ) (ha : a ∈ terms k) (hb : b ∈ terms k) (hlt : a < b) (sum : a+b=h) :
      (a,b) = w := by
    apply Finset.mem_singleton.mp
    rw [← hw]
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨List.mem_toFinset.mpr ha,List.mem_toFinset.mpr hb⟩,hlt,sum⟩
  have f := hit 1 s (seeds_mem k).1 (by simp [tail]) (by omega) (by omega)
  have g := hit 2 t (seeds_mem k).2 (by simp [tail]) (by omega) (by omega)
  exact (by decide : (1:ℕ) ≠ 2) (congrArg Prod.fst (f.trans g.symm))

private lemma high_candidate {h s t a : ℕ} {r : List ℕ}
    (ord : (h::s::t::r).Pairwise (· > ·)) (apos : 0<a)
    (ha : a ∈ h::s::t::r) (atop : a < h+t) (gap : h+t+a ≠ h+s) :
    next ((h+t)::h::s::t::r) ≤ h+t+a := by
  have hs : s < h := List.rel_of_pairwise_cons ord List.mem_cons_self
  have rest := (List.pairwise_cons.mp ord).2
  have st : t < s := List.rel_of_pairwise_cons rest List.mem_cons_self
  have endord := (List.pairwise_cons.mp rest).2
  have bound (v : ℕ) (hv : v ∈ h::s::t::r) : v=h ∨ v=s ∨ v≤t := by
    simp only [List.mem_cons] at hv
    rcases hv with e | e | e | hr
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · omega
    · have := List.rel_of_pairwise_cons endord hr
      omega
  apply Nat.sInf_le
  refine ⟨by simp; omega, Finset.card_eq_one.mpr ⟨(a,h+t),?_⟩⟩
  ext ⟨x,y⟩
  simp only [Finset.mem_filter,Finset.mem_product,List.mem_toFinset,Finset.mem_singleton,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hx,hy⟩,xy,sum⟩
    rcases List.mem_cons.mp hy with hy | hy
    · omega
    rcases List.mem_cons.mp hx with hx | hx
    · rcases bound y hy with e | e | e <;> omega
    · rcases bound x hx with e | e | e <;> rcases bound y hy with f | f | f <;> omega
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨List.mem_cons_of_mem _ ha,List.mem_cons_self⟩,atop,by omega⟩

theorem OMA.solution : OMA.R_oeis_a331729_R1_H2_R1.H1 := by
  intro k h s t r hk hl
  dsimp only
  intro hit _
  change next (terms (k+1)) = h+t at hit
  have eq : terms (k+2) = (h+t) :: h :: s :: t :: r := by
    change next (terms (k+1)) :: terms (k+1) = _
    rw [hit,hl]
  rw [eq]
  obtain ⟨x,y,z,hz,ord,_,_⟩ := terms_shape (k+1)
  rw [← hz,hl] at ord
  have ht := gap_third hk hl
  obtain ⟨one,two⟩ := seeds_mem (k+1)
  rw [hl] at one two
  by_cases conflict : h+t+1 = h+s
  · have := high_candidate ord (by decide : 0<2) two (by omega) (by omega)
    omega
  · have := high_candidate ord (by decide : 0<1) one (by omega) conflict
    omega
