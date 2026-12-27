import OMAReductions.R_touching_close_packed_atoms_share_four_neighbours_R1
import Mathlib

/-!
# The three-contact case reduced to one shell and one witness

By @yizhizhangxiu with Codex. Based on the supplied four-neighbours
derivation, sections 3 and 4. The closest exclusive contact to the
bisector is taken across BOTH shells. After orienting the centres,
keep only this witness on the second shell. Write r = x . u for an
axial coordinate on the first shell and t = -v . u on the other.
The transverse dot product is bounded by (1-r)(1-t).
The two ranges distinguish whether the private contacts of the first
shell must all lie in its outward closed hemisphere.
-/

namespace OMA.R_touching_close_packed_atoms_share_four_neighbours_R1_H4_R1

private lemma closest {P Q : Set (EuclideanSpace ℝ (Fin 3))} {b : (EuclideanSpace ℝ (Fin 3))}
    (np : P.ncard = 12) (nc : (P ∩ Q).ncard = 3) :
    ∃ y ∈ P, y ≠ b ∧ y ∉ Q ∧ ∀ x ∈ P, x ≠ b → x ∉ Q → dist y b ≤ dist x b := by
  classical
  let U := {x ∈ P | x ≠ b ∧ x ∉ Q}
  have fp := Set.finite_of_ncard_pos (show 0 < P.ncard by omega)
  have fu : U.Finite := fp.subset (fun _ h => h.1)
  have ne : U.Nonempty := by
    by_contra no
    have sub : P ⊆ insert b (P ∩ Q) := by
      intro x hx
      by_cases xb : x = b
      · exact Or.inl xb
      exact Or.inr ⟨hx,by by_contra nq; exact no ⟨x,hx,xb,nq⟩⟩
    have bound := Set.ncard_le_ncard sub ((fp.inter_of_left Q).insert b)
    have := Set.ncard_insert_le b (P ∩ Q)
    omega
  obtain ⟨z,hz⟩ := ne
  obtain ⟨y,hy,low⟩ := Finset.exists_min_image fu.toFinset (fun x => dist x b)
    ⟨z,fu.mem_toFinset.mpr hz⟩
  have h : y ∈ U := fu.mem_toFinset.mp hy
  exact ⟨y,h.1,h.2.1,h.2.2,fun x hx xb nq => low x (fu.mem_toFinset.mpr ⟨hx,xb,nq⟩)⟩

private lemma axis {x u : (EuclideanSpace ℝ (Fin 3))} (xx : ‖x‖ = 1) (uu : ‖u‖ = 1) :
    ‖x - u‖ ^ 2 = 2 - 2 * inner ℝ x u := by
  rw [norm_sub_sq_real,xx,uu]
  ring

private lemma crossBound {x u v : (EuclideanSpace ℝ (Fin 3))}
    (xx : ‖x‖ = 1) (uu : ‖u‖ = 1) (vv : ‖v‖ = 1) (sep : 1 ≤ ‖x - (u+v)‖) :
    inner ℝ x v - inner ℝ x u * inner ℝ v u ≤
      (1 - inner ℝ x u) * (1 + inner ℝ v u) := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) sep 2
  rw [norm_sub_sq_real,norm_add_sq_real,xx,uu,vv,inner_add_right,real_inner_comm v u] at h
  linarith only [h]

def H1 : Prop :=
  ∀ (u v : (EuclideanSpace ℝ (Fin 3))) (S : Set (EuclideanSpace ℝ (Fin 3))),
    ‖u‖ = 1 → ‖v‖ = 1 →  -inner ℝ v u ≤ 0 →
    S.ncard = 11 → {x ∈ S | inner ℝ x u = 1/2}.ncard = 3 →
    (∀ x ∈ S, ∀ z ∈ S, x ≠ z → inner ℝ x z ≤ 1/2) →
    (∀ x ∈ S, ‖x‖ = 1 ∧ inner ℝ x u ≤ 1/2 ∧
      (inner ℝ x u ≠ 1/2 → inner ℝ x u ≤ -inner ℝ v u) ∧
      inner ℝ x v - inner ℝ x u * inner ℝ v u ≤
        (1-inner ℝ x u)*(1+inner ℝ v u)) → False

def H2 : Prop :=
  ∀ (u v : (EuclideanSpace ℝ (Fin 3))) (S : Set (EuclideanSpace ℝ (Fin 3))),
    ‖u‖ = 1 → ‖v‖ = 1 → 0 < -inner ℝ v u → -inner ℝ v u < 1/2 →
    S.ncard = 11 → {x ∈ S | inner ℝ x u = 1/2}.ncard = 3 →
    (∀ x ∈ S, ∀ z ∈ S, x ≠ z → inner ℝ x z ≤ 1/2) →
    (∀ x ∈ S, ‖x‖ = 1 ∧ inner ℝ x u ≤ 1/2 ∧
      (inner ℝ x u ≠ 1/2 → inner ℝ x u ≤ -inner ℝ v u) ∧
      inner ℝ x v - inner ℝ x u * inner ℝ v u ≤
        (1-inner ℝ x u)*(1+inner ℝ v u)) → False

theorem main : H1 → H2 → OMA.R_touching_close_packed_atoms_share_four_neighbours_R1.H4 := by
  intro h1 h2 u P Q hu up oq sp sq back full sep np nq nc
  have oriented
      {a b y : (EuclideanSpace ℝ (Fin 3))} {P Q : Set (EuclideanSpace ℝ (Fin 3))}
      (ab : dist b a = 1) (bp : b ∈ P) (np : P.ncard = 12) (nc : (P ∩ Q).ncard = 3)
      (sp : ∀ p ∈ P, dist p a = 1) (sq : ∀ q ∈ Q, dist q b = 1)
      (full : ∀ p ∈ P, dist p b = 1 → p ∈ Q)
      (back : ∀ q ∈ Q, dist q a = 1 → q ∈ P)
      (sep : ∀ p ∈ P ∪ Q, ∀ q ∈ P ∪ Q, p ≠ q → 1 ≤ dist p q)
      (yq : y ∈ Q) (ya : y ≠ a) (yp : y ∉ P) (ap : a ∈ Q)
      (least : ∀ p ∈ P, p ≠ b → p ∉ Q → dist y a ≤ dist p b) : False := by
    classical
    let u := b - a
    let v := y - b
    let T := fun p : (EuclideanSpace ℝ (Fin 3)) => p - a
    let W := P \ {b}
    let S := T '' W
    have inj : Function.Injective T := fun _ _ h => by unfold T at h; exact sub_left_inj.mp h
    have uu : ‖u‖ = 1 := by unfold u; rw [← dist_eq_norm]; exact ab
    have vv : ‖v‖ = 1 := by unfold v; rw [← dist_eq_norm]; exact sq y yq
    have nv : dist y a ^ 2 = 2 + 2 * inner ℝ v u := by
      have e : y - a = v + u := (sub_add_sub_cancel y b a).symm
      rw [dist_eq_norm,e,norm_add_sq_real,vv,uu]
      ring
    have yt : 1 < dist y a :=
      lt_of_le_of_ne (sep y (Or.inr yq) a (Or.inr ap) ya)
        (fun e => yp (back y yq e.symm))
    have tv : -inner ℝ v u < 1/2 := by nlinarith only [nv,yt]
    have nS : S.ncard = 11 := by
      have fp := Set.finite_of_ncard_pos (show 0 < P.ncard by omega)
      unfold S W
      rw [Set.ncard_image_of_injective _ inj]
      have := Set.ncard_sdiff_singleton_add_one bp fp
      omega
    have ux (p) (hp : p ∈ P) : ‖T p‖ = 1 := by
      unfold T
      rw [← dist_eq_norm,sp p hp]
    have ex (p) (hp : p ∈ P) :
        dist p b ^ 2 = 2 - 2 * inner ℝ (T p) u := by
      rw [← axis (ux p hp) uu,dist_eq_norm]
      unfold T u
      rw [sub_sub_sub_cancel_right]
    have shared (p) (hp : p ∈ P) : inner ℝ (T p) u = 1/2 ↔ p ∈ Q := by
      have h := ex p hp
      constructor
      · intro eq
        apply full p hp
        nlinarith only [h,eq,(show 0 ≤ dist p b from dist_nonneg)]
      intro pq
      rw [sq p pq] at h
      linarith
    have nC : {x ∈ S | inner ℝ x u = 1/2}.ncard = 3 := by
      have e : {x ∈ S | inner ℝ x u = 1/2} = T '' (P ∩ Q) := by
        ext x
        constructor
        · rintro ⟨⟨p,hp,rfl⟩,h⟩
          exact ⟨p,⟨hp.1,(shared p hp.1).mp h⟩,rfl⟩
        rintro ⟨p,⟨hp,pq⟩,rfl⟩
        have nb : p ≠ b := by
          intro eq
          have := sq p pq
          simp [eq] at this
        exact ⟨⟨p,⟨hp,nb⟩,rfl⟩,(shared p hp).mpr pq⟩
      rw [e,Set.ncard_image_of_injective _ inj,nc]
    have pairs : ∀ x ∈ S, ∀ z ∈ S, x ≠ z → inner ℝ x z ≤ 1/2 := by
      rintro _ ⟨p,hp,rfl⟩ _ ⟨r,hr,rfl⟩ neq
      have h := sep p (Or.inl hp.1) r (Or.inl hr.1) (fun eq => neq (congrArg T eq))
      have e := axis (ux p hp.1) (ux r hr.1)
      have eq : T p - T r = p - r := sub_sub_sub_cancel_right _ _ _
      rw [eq,← dist_eq_norm] at e
      nlinarith only [h,e]
    have rows : ∀ x ∈ S, ‖x‖ = 1 ∧ inner ℝ x u ≤ 1/2 ∧
        (inner ℝ x u ≠ 1/2 → inner ℝ x u ≤ -inner ℝ v u) ∧
        inner ℝ x v - inner ℝ x u * inner ℝ v u ≤
          (1-inner ℝ x u)*(1+inner ℝ v u) := by
      rintro _ ⟨p,hp,rfl⟩
      have nb : p ≠ b := hp.2
      have ep := ex p hp.1
      have h := sep p (Or.inl hp.1) b (Or.inl bp) nb
      refine ⟨ux p hp.1,by nlinarith only [ep,h],?_,?_⟩
      · intro ne
        have le := least p hp.1 nb (fun hq => ne ((shared p hp.1).mpr hq))
        nlinarith only [ep,nv,pow_le_pow_left₀ dist_nonneg le 2]
      apply crossBound (ux p hp.1) uu vv
      have e : T p - (u+v) = p-y := by unfold T u v; abel
      rw [e,← dist_eq_norm]
      exact sep p (Or.inl hp.1) y (Or.inr yq) (fun eq => yp (eq ▸ hp.1))
    rcases le_or_gt (-inner ℝ v u) 0 with l|l
    · exact h1 u v S uu vv l nS nC pairs rows
    exact h2 u v S uu vv l tv nS nC pairs rows
  have ab : dist u 0 = 1 := by simpa using hu
  have pa (p) (hp : p ∈ P) : dist p 0 = 1 := by simpa using sp p hp
  have qa (x) (hx : x ∈ Q) (e : dist x 0 = 1) : x ∈ P := back x hx (by simpa using e)
  have cn : (Q ∩ P).ncard = 3 := by rw [Set.inter_comm,nc]
  obtain ⟨y,yq,ya,yp,ly⟩ := closest (b := 0) nq cn
  obtain ⟨x,xp,xb,xq,lx⟩ := closest (b := u) np nc
  rcases le_total (dist y 0) (dist x u) with l|l
  · exact oriented ab up np nc pa sq full qa sep yq ya yp oq
      (fun p hp nb pq => l.trans (lx p hp nb pq))
  have rev : ∀ p ∈ Q ∪ P, ∀ q ∈ Q ∪ P, p ≠ q → 1 ≤ dist p q := by
    rw [Set.union_comm]
    exact sep
  exact oriented (a := u) (b := 0) (by rw [dist_comm,ab]) oq nq cn sq pa qa full rev xp xb xq up
    (fun p hp nb pq => l.trans (ly p hp nb pq))

end OMA.R_touching_close_packed_atoms_share_four_neighbours_R1_H4_R1

