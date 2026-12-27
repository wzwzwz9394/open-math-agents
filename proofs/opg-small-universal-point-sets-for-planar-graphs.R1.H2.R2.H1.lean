import OMAReductions.R_opg_small_universal_point_sets_for_planar_graphs_R1_H2_R2
import Mathlib
-- Proof of opg-small-universal-point-sets-for-planar-graphs.R1.H2.R2.H1
-- Credit: @yhay81
namespace OPGUps.Enc
open SimpleGraph
def decodeStep (st : ℕ × List ℕ × List ℕ × List (ℕ × ℕ)) (tok : Fin 6) :
 ℕ × List ℕ × List ℕ × List (ℕ × ℕ) :=
 let (nextV,vStack,cStack,edges) := st
 match tok.val with
 | 0 =>
   let p := vStack.headD 0
   (nextV + 1,nextV :: vStack,cStack,(p,nextV) :: edges)
 | 1 => (nextV,vStack.tail,cStack,edges)
 | 2 => (nextV,vStack,vStack.headD 0 :: cStack,edges)
 | 3 =>
   let u := cStack.headD 0
   let v := vStack.headD 0
   (nextV,vStack,cStack.tail,(u,v) :: edges)
 | 4 => (nextV + 1,[nextV],cStack,edges)
 | _ => st
def decodeEdges (toks : List (Fin 6)) : List (ℕ × ℕ) :=
 (toks.foldl decodeStep (0,[],[],[])).2.2.2
def decodeGraph (n : ℕ) (toks : List (Fin 6)) : SimpleGraph (Fin n) :=
 SimpleGraph.fromRel fun a b => (a.val,b.val) ∈ decodeEdges toks
lemma foldl_decodeStep_pad (k : ℕ) (st : ℕ × List ℕ × List ℕ × List (ℕ × ℕ)) :
 (List.replicate k (5 : Fin 6)).foldl decodeStep st = st := by
 induction k generalizing st with
 | zero => rfl
 | succ k ih => exact ih st
theorem card_codes_le (n : ℕ) :
 Fintype.card (Fin (7 * n) → Fin 6) ≤ (2 ^ n) ^ 24 := by
 rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,← pow_mul]
 by_cases hn : n = 0
 · subst hn;norm_num
 · calc 6 ^ (7 * n) ≤ 8 ^ (7 * n) := Nat.pow_le_pow_left (by decide) _
    _ = (2 ^ 3) ^ (7 * n) := by norm_num
    _ = 2 ^ (21 * n) := by rw [← pow_mul];congr 1;ring
    _ ≤ 2 ^ (n * 24) := Nat.pow_le_pow_right (by decide) (by omega)
theorem card_le_of_codes {n : ℕ} (F : Finset (SimpleGraph (Fin n)))
 (hnoniso : ∀ G ∈ F,∀ H ∈ F,Nonempty (G ≃g H) → G = H)
 (hcode : ∀ G ∈ F,∃ c : Fin (7 * n) → Fin 6,Nonempty (G ≃g decodeGraph n (List.ofFn c))) :
 F.card ≤ (2 ^ n) ^ 24 := by
 classical
 have h1 : ∀ G : {G // G ∈ F},∃ c : Fin (7 * n) → Fin 6,Nonempty (G.1 ≃g decodeGraph n (List.ofFn c)) :=
  fun G => hcode G.1 G.2
 choose f hf using h1
 have hinj : Function.Injective f := by
  intro ⟨G,hG⟩ ⟨H,hH⟩ heq
  ext1
  obtain ⟨e1⟩ := hf ⟨G,hG⟩
  obtain ⟨e2⟩ := hf ⟨H,hH⟩
  rw [heq] at e1
  exact hnoniso G hG H hH ⟨e1.trans e2.symm⟩
 have hc := Fintype.card_le_of_injective f hinj
 rw [Fintype.card_coe] at hc
 exact hc.trans (card_codes_le n)
def sameOrbit {α : Type} (φ : Equiv.Perm α) (a b : α) : Prop :=
 ∃ k : ℕ,(φ ^ k) a = b
lemma sameOrbit_refl {α : Type} (φ : Equiv.Perm α) (a : α) : sameOrbit φ a a :=
 ⟨0,rfl⟩
lemma sameOrbit_trans {α : Type} (φ : Equiv.Perm α) {a b c : α}
 (h1 : sameOrbit φ a b) (h2 : sameOrbit φ b c) : sameOrbit φ a c := by
 obtain ⟨j,rfl⟩ := h1;obtain ⟨k,rfl⟩ := h2
 exact ⟨k + j,by rw [pow_add];rfl⟩
lemma sameOrbit_symm {α : Type} [Finite α] (φ : Equiv.Perm α) {a b : α}
 (h : sameOrbit φ a b) : sameOrbit φ b a := by
 obtain ⟨k,rfl⟩ := h
 have hord : 0 < orderOf φ := orderOf_pos φ
 have hper : ∀ m : ℕ,(φ ^ (m * orderOf φ)) a = a := by
  intro m;rw [mul_comm,pow_mul,pow_orderOf_eq_one,one_pow];rfl
 let m := k / orderOf φ + 1
 have hle : k ≤ m * orderOf φ := by
  have := Nat.lt_div_mul_add hord (a := k)
  dsimp [m];nlinarith [Nat.div_mul_le_self k (orderOf φ)]
 refine ⟨m * orderOf φ - k,?_⟩
 rw [← Equiv.Perm.mul_apply,← pow_add,Nat.sub_add_cancel hle]
 exact hper m
def orbitSetoid {α : Type} [Finite α] (φ : Equiv.Perm α) : Setoid α where
 r := sameOrbit φ
 iseqv := ⟨sameOrbit_refl φ,sameOrbit_symm φ,sameOrbit_trans φ⟩
noncomputable def orbitCount {α : Type} [Fintype α] (φ : Equiv.Perm α) : ℕ :=
 Nat.card (Quotient (orbitSetoid φ))
open scoped Classical in
noncomputable def orbitFinset {α : Type} [Fintype α] (φ : Equiv.Perm α) (a : α) :
 Finset α :=
 Finset.univ.filter fun b => ∃ k : ℕ,(φ ^ k) a = b
open scoped Classical in
lemma card_eq_sum_orbit_sizes {α : Type} [Fintype α] (φ : Equiv.Perm α) :
 Fintype.card α = ∑ q : Quotient (orbitSetoid φ),(Finset.univ.filter fun x => Quotient.mk _ x = q).card := by
 have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset α))
  (t := (Finset.univ : Finset (Quotient (orbitSetoid φ))))
  (f := fun x => Quotient.mk (orbitSetoid φ) x) (fun _ _ => Finset.mem_univ _)
 simpa using this
open scoped Classical in
lemma mem_fiber_iff_sameOrbit {α : Type} [Fintype α] (φ : Equiv.Perm α)
 (a x : α) :
 x ∈ Finset.univ.filter (fun y => Quotient.mk (orbitSetoid φ) y = Quotient.mk _ a) ↔
 sameOrbit φ a x := by
 simp only [Finset.mem_filter,Finset.mem_univ,true_and,Quotient.eq]
 exact ⟨sameOrbit_symm φ,sameOrbit_symm φ⟩
def splitPerm {α : Type} [DecidableEq α] (φ' : Equiv.Perm α) (x z : α) (hxz : x ≠ z) :
 Equiv.Perm (α ⊕ Bool) where
 toFun
  | Sum.inl y =>
    if y = x then Sum.inr false
    else if y = z then Sum.inr true
    else Sum.inl (φ' y)
  | Sum.inr false => Sum.inl (φ' z)
  | Sum.inr true => Sum.inl (φ' x)
 invFun
  | Sum.inl y =>
    let u := φ'.symm y
    if u = z then Sum.inr false
    else if u = x then Sum.inr true
    else Sum.inl u
  | Sum.inr false => Sum.inl x
  | Sum.inr true => Sum.inl z
 left_inv := by
  intro w;cases w with
  | inl y =>
    by_cases hyx : y = x
    · subst hyx;simp
    · by_cases hyz : y = z
      · subst hyz;simp [hyx]
      · simp [hyx,hyz]
  | inr b => cases b<;>simp [hxz]
 right_inv := by
  intro w;cases w with
  | inl y =>
    by_cases hz : φ'.symm y = z
    · simp [hz];rw [← hz,Equiv.apply_symm_apply]
    · by_cases hx : φ'.symm y = x
      · simp [hx,hxz];rw [← hx,Equiv.apply_symm_apply]
      · simp [hz,hx]
  | inr b => cases b<;>simp [hxz.symm]
noncomputable def hitTime {α : Type} [Finite α] (φ : Equiv.Perm α) (a b : α)
 (h : sameOrbit φ a b) : ℕ :=
 letI := Classical.decPred (fun k => (φ ^ k) a = b)
 Nat.find h
lemma hitTime_spec {α : Type} [Finite α] (φ : Equiv.Perm α) (a b : α) (h : sameOrbit φ a b) :
 (φ ^ hitTime φ a b h) a = b := by
 letI := Classical.decPred (fun k => (φ ^ k) a = b)
 exact Nat.find_spec h
lemma hitTime_min {α : Type} [Finite α] (φ : Equiv.Perm α) (a b : α) (h : sameOrbit φ a b)
 {k : ℕ} (hk : k < hitTime φ a b h) : (φ ^ k) a ≠ b := by
 letI := Classical.decPred (fun k => (φ ^ k) a = b)
 exact Nat.find_min h hk
lemma splitPerm_pow_eq {α : Type} [DecidableEq α] (φ' : Equiv.Perm α) (x z : α) (hxz : x ≠ z)
 (a : α) (k : ℕ) (hno : ∀ j < k,(φ' ^ j) a ≠ x ∧ (φ' ^ j) a ≠ z) :
 ((splitPerm φ' x z hxz) ^ k) (Sum.inl a) = Sum.inl ((φ' ^ k) a) := by
 induction k with
 | zero => rfl
 | succ k ih =>
   rw [pow_succ',Equiv.Perm.mul_apply,ih (fun j hj => hno j (by omega)),pow_succ',Equiv.Perm.mul_apply]
   obtain ⟨hx,hz⟩ := hno k (by omega)
   simp [splitPerm,hx,hz]
theorem orbitCount_splitPerm {α : Type} [Fintype α] [DecidableEq α]
 (φ' : Equiv.Perm α) (x z : α) (hxz : x ≠ z) (hsame : sameOrbit φ' x z) :
 orbitCount (splitPerm φ' x z hxz) = orbitCount φ' + 1 := by
 classical
 let φ := splitPerm φ' x z hxz
 have hxz_pos : 0 < hitTime φ' x z hsame := by
  by_contra h0;push_neg at h0
  have := hitTime_spec φ' x z hsame
  rw [Nat.le_zero.mp h0] at this;exact hxz this
 have hz_from_fx : sameOrbit φ' (φ' x) z := by
  refine ⟨hitTime φ' x z hsame - 1,?_⟩
  have := hitTime_spec φ' x z hsame
  rw [← Equiv.Perm.mul_apply,← pow_succ,Nat.sub_add_cancel hxz_pos]
  exact this
 have hx_from_fz : sameOrbit φ' (φ' z) x := by
  have hzx := sameOrbit_symm φ' hsame
  have hpos : 0 < hitTime φ' z x hzx := by
   by_contra h0;push_neg at h0
   have := hitTime_spec φ' z x hzx
   rw [Nat.le_zero.mp h0] at this;exact hxz.symm this
  refine ⟨hitTime φ' z x hzx - 1,?_⟩
  have := hitTime_spec φ' z x hzx
  rw [← Equiv.Perm.mul_apply,← pow_succ,Nat.sub_add_cancel hpos]
  exact this
 set t1 := hitTime φ' (φ' x) z hz_from_fx
 set t2 := hitTime φ' (φ' z) x hx_from_fz
 have hno1 : ∀ j < t1,(φ' ^ j) (φ' x) ≠ x ∧ (φ' ^ j) (φ' x) ≠ z := by
  intro j hj
  refine ⟨?_,hitTime_min φ' (φ' x) z hz_from_fx hj⟩
  intro heq
  have hstep : (φ' ^ (j + 1)) x = x := by rw [pow_succ,Equiv.Perm.mul_apply];exact heq
  have hz_eq : (φ' ^ (hitTime φ' x z hsame - (j + 1))) x = z := by
   have hle : j + 1 < hitTime φ' x z hsame := by
    have ht1_le : t1 ≤ hitTime φ' x z hsame - 1 := by
     letI := Classical.decPred (fun k => (φ' ^ k) (φ' x) = z)
     apply Nat.find_min' hz_from_fx
     rw [← Equiv.Perm.mul_apply,← pow_succ,Nat.sub_add_cancel hxz_pos]
     exact hitTime_spec φ' x z hsame
    omega
   have hs := hitTime_spec φ' x z hsame
   rw [← Nat.sub_add_cancel hle.le,pow_add,Equiv.Perm.mul_apply,hstep] at hs
   exact hs
  exact hitTime_min φ' x z hsame (by omega : hitTime φ' x z hsame - (j + 1) < hitTime φ' x z hsame) hz_eq
 have hzx := sameOrbit_symm φ' hsame
 have hzx_pos : 0 < hitTime φ' z x hzx := by
  by_contra h0;push_neg at h0
  have := hitTime_spec φ' z x hzx
  rw [Nat.le_zero.mp h0] at this;exact hxz.symm this
 have hno2 : ∀ j < t2,(φ' ^ j) (φ' z) ≠ x ∧ (φ' ^ j) (φ' z) ≠ z := by
  intro j hj
  refine ⟨hitTime_min φ' (φ' z) x hx_from_fz hj,?_⟩
  intro heq
  have hstep : (φ' ^ (j + 1)) z = z := by rw [pow_succ,Equiv.Perm.mul_apply];exact heq
  have hle : j + 1 < hitTime φ' z x hzx := by
   have ht2_le : t2 ≤ hitTime φ' z x hzx - 1 := by
    letI := Classical.decPred (fun k => (φ' ^ k) (φ' z) = x)
    apply Nat.find_min' hx_from_fz
    rw [← Equiv.Perm.mul_apply,← pow_succ,Nat.sub_add_cancel hzx_pos]
    exact hitTime_spec φ' z x hzx
   omega
  have hx_eq : (φ' ^ (hitTime φ' z x hzx - (j + 1))) z = x := by
   have hs := hitTime_spec φ' z x hzx
   rw [← Nat.sub_add_cancel hle.le,pow_add,Equiv.Perm.mul_apply,hstep] at hs
   exact hs
  exact hitTime_min φ' z x hzx (by omega) hx_eq
 let ST : Set (α ⊕ Bool) :=
  {Sum.inr true} ∪ {w | ∃ j ≤ t1,w = Sum.inl ((φ' ^ j) (φ' x))}
 let SF : Set (α ⊕ Bool) :=
  {Sum.inr false} ∪ {w | ∃ j ≤ t2,w = Sum.inl ((φ' ^ j) (φ' z))}
 have hST_closed : ∀ w ∈ ST,φ w ∈ ST := by
  rintro w (rfl | ⟨j,hj,rfl⟩)
  · exact Or.inr ⟨0,Nat.zero_le _,rfl⟩
  · by_cases hjeq : j = t1
    · subst hjeq
      rw [hitTime_spec φ' (φ' x) z hz_from_fx]
      have : φ (Sum.inl z) = Sum.inr true := by simp [φ,splitPerm,hxz.symm]
      exact this ▸ Or.inl rfl
    · have hjlt : j < t1 := lt_of_le_of_ne hj hjeq
      obtain ⟨hnx,hnz⟩ := hno1 j hjlt
      have : φ (Sum.inl ((φ' ^ j) (φ' x))) = Sum.inl ((φ' ^ (j + 1)) (φ' x)) := by
       simp [φ,splitPerm,hnx,hnz,pow_succ']
      exact this ▸ Or.inr ⟨j + 1,by omega,rfl⟩
 have hSF_closed : ∀ w ∈ SF,φ w ∈ SF := by
  rintro w (rfl | ⟨j,hj,rfl⟩)
  · exact Or.inr ⟨0,Nat.zero_le _,rfl⟩
  · by_cases hjeq : j = t2
    · subst hjeq
      rw [hitTime_spec φ' (φ' z) x hx_from_fz]
      have : φ (Sum.inl x) = Sum.inr false := by simp [φ,splitPerm]
      exact this ▸ Or.inl rfl
    · have hjlt : j < t2 := lt_of_le_of_ne hj hjeq
      obtain ⟨hnx,hnz⟩ := hno2 j hjlt
      have : φ (Sum.inl ((φ' ^ j) (φ' z))) = Sum.inl ((φ' ^ (j + 1)) (φ' z)) := by
       simp [φ,splitPerm,hnx,hnz,pow_succ']
      exact this ▸ Or.inr ⟨j + 1,by omega,rfl⟩
 have hST_orb : ∀ w ∈ ST,sameOrbit φ (Sum.inr true) w := by
  rintro w (rfl | ⟨j,hj,rfl⟩)
  · exact sameOrbit_refl _ _
  · refine ⟨j + 1,?_⟩
    rw [pow_succ,Equiv.Perm.mul_apply]
    change (φ ^ j) (Sum.inl (φ' x)) = Sum.inl ((φ' ^ j) (φ' x))
    exact splitPerm_pow_eq φ' x z hxz (φ' x) j (fun m hm => hno1 m (by omega))
 have hSF_orb : ∀ w ∈ SF,sameOrbit φ (Sum.inr false) w := by
  rintro w (rfl | ⟨j,hj,rfl⟩)
  · exact sameOrbit_refl _ _
  · refine ⟨j + 1,?_⟩
    rw [pow_succ,Equiv.Perm.mul_apply]
    change (φ ^ j) (Sum.inl (φ' z)) = Sum.inl ((φ' ^ j) (φ' z))
    exact splitPerm_pow_eq φ' x z hxz (φ' z) j (fun m hm => hno2 m (by omega))
 have hnot_TF : Sum.inr false ∉ ST := by
  rintro (h | ⟨_,_,h⟩)<;>simp at h
 have hnot_same_TF : ¬ sameOrbit φ (Sum.inr true) (Sum.inr false) := by
  rintro ⟨k,hk⟩
  have hmem : ∀ m,(φ ^ m) (Sum.inr true) ∈ ST := by
   intro m;induction m with
   | zero => exact Or.inl rfl
   | succ m ih => rw [pow_succ',Equiv.Perm.mul_apply];exact hST_closed _ ih
  exact hnot_TF (hk ▸ hmem k)
 have hcover_x : ∀ y : α,sameOrbit φ' x y → Sum.inl y ∈ ST ∨ Sum.inl y ∈ SF := by
  intro y hy
  have hsub_ind : ∀ m : ℕ,Sum.inl ((φ' ^ m) (φ' x)) ∈ ST ∨ Sum.inl ((φ' ^ m) (φ' x)) ∈ SF := by
   intro m
   induction m with
   | zero => exact Or.inl (Or.inr ⟨0,Nat.zero_le _,rfl⟩)
   | succ m ih =>
     rw [pow_succ',Equiv.Perm.mul_apply]
     set u := (φ' ^ m) (φ' x)
     rcases ih with hT | hF
     · rcases hT with h | ⟨j,hj,heq⟩
       · simp at h
       · simp only [Sum.inl.injEq] at heq
         by_cases hje : j = t1
         · subst hje;rw [heq,hitTime_spec φ' (φ' x) z hz_from_fx]
           exact Or.inr (Or.inr ⟨0,Nat.zero_le _,rfl⟩)
         · exact Or.inl (Or.inr ⟨j + 1,by omega,by rw [heq,pow_succ',Equiv.Perm.mul_apply]⟩)
     · rcases hF with h | ⟨j,hj,heq⟩
       · simp at h
       · simp only [Sum.inl.injEq] at heq
         by_cases hje : j = t2
         · subst hje;rw [heq,hitTime_spec φ' (φ' z) x hx_from_fz]
           exact Or.inl (Or.inr ⟨0,Nat.zero_le _,rfl⟩)
         · exact Or.inr (Or.inr ⟨j + 1,by omega,by rw [heq,pow_succ',Equiv.Perm.mul_apply]⟩)
  obtain ⟨k,rfl⟩ := hy
  cases k with
  | zero =>
    exact Or.inr (Or.inr ⟨t2,le_rfl,by rw [hitTime_spec φ' (φ' z) x hx_from_fz];rfl⟩)
  | succ m =>
    rw [pow_succ,Equiv.Perm.mul_apply]
    exact hsub_ind m
 let toQ : Option (Quotient (orbitSetoid φ')) → Quotient (orbitSetoid φ)
  | none => Quotient.mk _ (Sum.inr false)
  | some q =>
    if hq : q = Quotient.mk _ x then Quotient.mk _ (Sum.inr true)
    else Quotient.mk _ (Sum.inl (Quotient.out q))
 have hother_orb : ∀ a b : α,¬ sameOrbit φ' x a → (sameOrbit φ' a b ↔ sameOrbit φ (Sum.inl a) (Sum.inl b)) := by
  intro a b hna
  constructor
  · rintro ⟨k,rfl⟩
    refine ⟨k,splitPerm_pow_eq φ' x z hxz a k fun j _ => ⟨?_,?_⟩⟩
    · intro h;exact hna (sameOrbit_symm φ' ⟨j,h⟩)
    · intro h;exact hna (sameOrbit_trans φ' hsame (sameOrbit_symm φ' ⟨j,h⟩))
  · rintro ⟨k,hk⟩
    have hpow : ∀ m : ℕ,(φ ^ m) (Sum.inl a) = Sum.inl ((φ' ^ m) a) := fun m =>
     splitPerm_pow_eq φ' x z hxz a m fun j _ =>
      ⟨fun h => hna (sameOrbit_symm φ' ⟨j,h⟩),
       fun h => hna (sameOrbit_trans φ' hsame (sameOrbit_symm φ' ⟨j,h⟩))⟩
    rw [hpow k] at hk
    exact ⟨k,Sum.inl.inj hk⟩
 have hother_not_inr : ∀ a : α,¬ sameOrbit φ' x a → ∀ b : Bool,¬ sameOrbit φ (Sum.inl a) (Sum.inr b) := by
  intro a hna b ⟨k,hk⟩
  have hpow : (φ ^ k) (Sum.inl a) = Sum.inl ((φ' ^ k) a) :=
   splitPerm_pow_eq φ' x z hxz a k fun j _ =>
    ⟨fun h => hna (sameOrbit_symm φ' ⟨j,h⟩),
     fun h => hna (sameOrbit_trans φ' hsame (sameOrbit_symm φ' ⟨j,h⟩))⟩
  rw [hpow] at hk;cases hk
 have hbij : Function.Bijective toQ := by
  constructor
  · intro u v huv
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some q =>
        simp only [toQ] at huv
        split_ifs at huv with hq
        · exact (hnot_same_TF (sameOrbit_symm φ (Quotient.eq.mp huv))).elim
        · have hna : ¬ sameOrbit φ' x (Quotient.out q) := by
           intro h;apply hq;rw [← Quotient.out_eq q];exact Quotient.sound (sameOrbit_symm φ' h)
          exact (hother_not_inr _ hna false (sameOrbit_symm φ (Quotient.eq.mp huv))).elim
    | some q1 =>
      cases v with
      | none =>
        simp only [toQ] at huv
        split_ifs at huv with hq1
        · exact (hnot_same_TF (Quotient.eq.mp huv)).elim
        · have hna : ¬ sameOrbit φ' x (Quotient.out q1) := by
           intro h;apply hq1;rw [← Quotient.out_eq q1];exact Quotient.sound (sameOrbit_symm φ' h)
          exact (hother_not_inr _ hna false (Quotient.eq.mp huv)).elim
      | some q2 =>
        simp only [toQ] at huv
        by_cases h1 : q1 = Quotient.mk _ x<;>by_cases h2 : q2 = Quotient.mk _ x
        · rw [h1,h2]
        · simp only [dif_pos h1,dif_neg h2] at huv
          have hna2 : ¬ sameOrbit φ' x (Quotient.out q2) := by
           intro h;apply h2;rw [← Quotient.out_eq q2];exact Quotient.sound (sameOrbit_symm φ' h)
          exact (hother_not_inr _ hna2 true (sameOrbit_symm φ (Quotient.eq.mp huv))).elim
        · simp only [dif_neg h1,dif_pos h2] at huv
          have hna1 : ¬ sameOrbit φ' x (Quotient.out q1) := by
           intro h;apply h1;rw [← Quotient.out_eq q1];exact Quotient.sound (sameOrbit_symm φ' h)
          exact (hother_not_inr _ hna1 true (Quotient.eq.mp huv)).elim
        · simp only [dif_neg h1,dif_neg h2] at huv
          have hna1 : ¬ sameOrbit φ' x (Quotient.out q1) := by
           intro h;apply h1;rw [← Quotient.out_eq q1];exact Quotient.sound (sameOrbit_symm φ' h)
          have hso := (hother_orb _ _ hna1).mpr (Quotient.eq.mp huv)
          congr 1;rw [← Quotient.out_eq q1,← Quotient.out_eq q2]
          exact Quotient.sound hso
  · intro r
    refine Quotient.inductionOn r fun w => ?_
    cases w with
    | inr b =>
      cases b
      · exact ⟨none,rfl⟩
      · exact ⟨some (Quotient.mk _ x),by simp [toQ]⟩
    | inl y =>
      by_cases hy : sameOrbit φ' x y
      · rcases hcover_x y hy with hT | hF
        · exact ⟨some (Quotient.mk _ x),by simp [toQ];exact Quotient.sound (hST_orb _ hT)⟩
        · exact ⟨none,Quotient.sound (hSF_orb _ hF)⟩
      · refine ⟨some (Quotient.mk _ y),?_⟩
        have hne : Quotient.mk (orbitSetoid φ') y ≠ Quotient.mk _ x := by
         intro h;exact hy (sameOrbit_symm φ' (Quotient.eq.mp h))
        simp only [toQ,dif_neg hne]
        have hna : ¬ sameOrbit φ' x (Quotient.out (Quotient.mk (orbitSetoid φ') y)) := by
         intro h
         have hqy := Quotient.eq.mp (Quotient.out_eq (Quotient.mk (orbitSetoid φ') y))
         exact hy (sameOrbit_trans φ' h hqy)
        have hqy : sameOrbit φ' (Quotient.out (Quotient.mk (orbitSetoid φ') y)) y :=
         Quotient.eq.mp (Quotient.out_eq (Quotient.mk (orbitSetoid φ') y))
        exact Quotient.sound ((hother_orb _ _ hna).mp hqy)
 unfold orbitCount
 have := Nat.card_eq_of_bijective toQ hbij
 rw [← this,Nat.card_eq_fintype_card,Fintype.card_option,← Nat.card_eq_fintype_card]
end OPGUps.Enc
namespace OPGUps.Enc
open SimpleGraph
open scoped Classical
abbrev PDart {V : Type} (G : SimpleGraph V) := {p : V × V // G.Adj p.1 p.2}
def PDart.rev {V : Type} {G : SimpleGraph V} (d : PDart G) : PDart G :=
 ⟨(d.1.2,d.1.1),d.2.symm⟩
@[simp] lemma PDart.rev_rev {V : Type} {G : SimpleGraph V} (d : PDart G) :
 d.rev.rev = d := by ext<;>rfl
lemma PDart.rev_ne {V : Type} {G : SimpleGraph V} (d : PDart G) : d.rev ≠ d := by
 intro h;exact d.2.ne (congrArg (fun x : PDart G => x.1.1) h).symm
def NonCrossing {α : Type} [DecidableEq α] (rev : α → α) (L : List α) : Prop :=
 L.Nodup ∧ (∀ x ∈ L,rev x ∈ L) ∧ (∀ x ∈ L,rev (rev x) = x) ∧ (∀ x ∈ L,rev x ≠ x) ∧
 ∀ i j k l (hi : i < L.length) (hj : j < L.length) (hk : k < L.length) (hl : l < L.length),
  i < j → j < k → k < l →
  ¬ (L[k] = rev L[i] ∧ L[l] = rev L[j])
lemma nonCrossing_exists_adj {α : Type} [DecidableEq α] {rev : α → α} {L : List α}
 (hnc : NonCrossing rev L) (hne : L ≠ []) :
 ∃ i : ℕ,∃ hi : i + 1 < L.length,L[i + 1] = rev L[i] := by
 have hcl : ∃ j : ℕ,∃ hj : j < L.length,L.idxOf (rev L[j]) < j := by
  have h0 : 0 < L.length := List.length_pos_iff.mpr hne
  have hmem : rev L[0] ∈ L := hnc.2.1 _ (List.getElem_mem h0)
  set j := L.idxOf (rev L[0])
  have hj : j < L.length := List.idxOf_lt_length_of_mem hmem
  have hlj : L[j] = rev L[0] := List.getElem_idxOf hj
  have hpos : 0 < j := by
   by_contra h
   have hj0 : j = 0 := by omega
   simp only [hj0] at hlj
   exact hnc.2.2.2.1 _ (List.getElem_mem h0) hlj.symm
  refine ⟨j,hj,?_⟩
  rw [hlj,hnc.2.2.1 _ (List.getElem_mem h0),List.Nodup.idxOf_getElem hnc.1 0 h0]
  exact hpos
 let j := Nat.find hcl
 obtain ⟨hj,hlt⟩ := Nat.find_spec hcl
 have hmin : ∀ k (hk : k < L.length),k < j → ¬ (L.idxOf (rev L[k]) < k) := fun k hk hkj h =>
  Nat.find_min hcl hkj ⟨hk,h⟩
 set i := L.idxOf (rev L[j])
 have hi : i < L.length := lt_trans hlt hj
 have hli : L[i] = rev L[j] := List.getElem_idxOf hi
 have hlj : L[j] = rev L[i] := by rw [hli,hnc.2.2.1 _ (List.getElem_mem hj)]
 have hij : i + 1 = j := by
  by_contra hne'
  have hlt2 : i + 1 < j := by omega
  have h1 : i + 1 < L.length := lt_trans hlt2 hj
  have hnot : ¬ (L.idxOf (rev L[i + 1]) < i + 1) := hmin (i + 1) h1 hlt2
  set l := L.idxOf (rev L[i + 1])
  have hl : l < L.length := List.idxOf_lt_length_of_mem (hnc.2.1 _ (List.getElem_mem h1))
  have hll : L[l] = rev L[i + 1] := List.getElem_idxOf hl
  have hl_ge : i + 1 ≤ l := Nat.le_of_not_lt hnot
  have hl_ne_i1 : l ≠ i + 1 := fun heq => by
   simp only [heq] at hll;exact hnc.2.2.2.1 _ (List.getElem_mem h1) hll.symm
  have hl_ne_j : l ≠ j := fun heq => by
   simp only [heq,hlj] at hll
   have hinj : L[i + 1] = L[i] := by
    have := congrArg rev hll
    rw [hnc.2.2.1 _ (List.getElem_mem h1),hnc.2.2.1 _ (List.getElem_mem hi)] at this
    exact this.symm
   have := (List.Nodup.getElem_inj_iff hnc.1).mp hinj;omega
  have hl_gt_j : j < l := by
   by_contra hle
   have hrev_l : rev L[l] = L[i + 1] := by rw [hll,hnc.2.2.1 _ (List.getElem_mem h1)]
   have := hmin l hl (by omega)
   rw [hrev_l,List.Nodup.idxOf_getElem hnc.1 (i + 1) h1] at this;omega
  exact hnc.2.2.2.2 i (i + 1) j l hi h1 hj hl (by omega) hlt2 hl_gt_j ⟨hlj,hll⟩
 exact ⟨i,by omega,by
  have hEq : L[i + 1]'(by omega) = L[j]'hj := by congr 1
  rw [hEq];exact hlj⟩
lemma nonCrossing_erasePair {α : Type} [DecidableEq α] {rev : α → α} {L : List α}
 (hnc : NonCrossing rev L) {i : ℕ} (hi : i + 1 < L.length) (hmatch : L[i + 1] = rev L[i]) :
 NonCrossing rev (L.take i ++ L.drop (i + 2)) := by
 let L' := L.take i ++ L.drop (i + 2)
 have hget : ∀ k (hk : k < L'.length),L'[k] = L[if k < i then k else k + 2]'(by
  have hlen : L'.length = L.length - 2 := by
   simp [L',List.length_append,List.length_take,List.length_drop];omega
  split_ifs<;>omega) := by
  intro k hk
  by_cases hki : k < i
  · simp only [L',if_pos hki]
    rw [List.getElem_append_left (by simp [List.length_take];omega),List.getElem_take]
  · simp only [L',if_neg hki]
    rw [List.getElem_append_right (by simp [List.length_take];omega),List.getElem_drop]
    congr 1;simp [List.length_take];omega
 have hidx_mono : ∀ a b,(if a < i then a else a + 2) < (if b < i then b else b + 2) ↔ a < b := by
  intro a b;split_ifs<;>omega
 have hmem_map : ∀ x ∈ L',x ∈ L := fun x hx => by
  rw [List.mem_iff_getElem] at hx;obtain ⟨k,hk,rfl⟩ := hx;rw [hget k hk];exact List.getElem_mem _
 have hnot_pair : ∀ x ∈ L',x ≠ L[i] ∧ x ≠ L[i + 1] := fun x hx => by
  rw [List.mem_iff_getElem] at hx;obtain ⟨k,hk,rfl⟩ := hx;rw [hget k hk]
  constructor<;>intro heq<;>{
   have := (List.Nodup.getElem_inj_iff hnc.1).mp heq;split_ifs at this<;>omega }
 have hmem_back : ∀ x ∈ L,x ≠ L[i] → x ≠ L[i + 1] → x ∈ L' := fun x hx hne1 hne2 => by
  rw [List.mem_iff_getElem] at hx;obtain ⟨m,hm,rfl⟩ := hx
  have hm1 : m ≠ i := fun h => hne1 (by simp [h])
  have hm2 : m ≠ i + 1 := fun h => hne2 (by simp [h])
  have hlen : L'.length = L.length - 2 := by
   simp [L',List.length_append,List.length_take,List.length_drop];omega
  by_cases hmi : m < i
  · have : L'[m]'(by omega) = L[m]'hm := by rw [hget m (by omega)];simp [hmi]
    rw [← this];exact List.getElem_mem _
  · have : L'[m - 2]'(by omega) = L[m]'hm := by
     rw [hget (m - 2) (by omega)];simp [show ¬(m - 2 < i) by omega];congr 1;omega
    rw [← this];exact List.getElem_mem _
 refine ⟨?_,?_,?_,?_,?_⟩
 · rw [List.nodup_iff_injective_getElem]
   intro ⟨a,ha⟩ ⟨b,hb⟩ hab
   simp only [Fin.mk.injEq];change L'[a]'ha = L'[b]'hb at hab
   rw [hget a ha,hget b hb] at hab
   have := (List.Nodup.getElem_inj_iff hnc.1).mp hab;split_ifs at this<;>omega
 · intro x hx
   obtain ⟨hn1,hn2⟩ := hnot_pair x hx
   refine hmem_back (rev x) (hnc.2.1 x (hmem_map x hx)) ?_ ?_
   · intro h;apply hn2;rw [hmatch,← h,hnc.2.2.1 x (hmem_map x hx)]
   · intro h;apply hn1;have := congrArg rev h
     rw [hnc.2.2.1 x (hmem_map x hx),hmatch,hnc.2.2.1 _ (List.getElem_mem (by omega))] at this
     exact this
 · intro x hx;exact hnc.2.2.1 x (hmem_map x hx)
 · intro x hx;exact hnc.2.2.2.1 x (hmem_map x hx)
 · intro a b c d ha hb hc hd hab hbc hcd hbad
   rw [hget a ha,hget b hb,hget c hc,hget d hd] at hbad
   exact hnc.2.2.2.2 _ _ _ _ _ _ _ _
    ((hidx_mono a b).mpr hab) ((hidx_mono b c).mpr hbc) ((hidx_mono c d).mpr hcd) hbad
lemma orbitCount_conj {α β : Type} [Fintype α] [Fintype β]
 (ψ : Equiv.Perm α) (φ : Equiv.Perm β) (e : α ≃ β) (h : ∀ w,e (ψ w) = φ (e w)) :
 orbitCount ψ = orbitCount φ := by
 have hpow : ∀ k w,e ((ψ ^ k) w) = (φ ^ k) (e w) := by
  intro k w;induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,h,ih,pow_succ',Equiv.Perm.mul_apply]
 have hiff : ∀ a b,sameOrbit ψ a b ↔ sameOrbit φ (e a) (e b) := fun a b =>
  ⟨fun ⟨k,hk⟩ => ⟨k,by rw [← hpow,hk]⟩,
   fun ⟨k,hk⟩ => ⟨k,e.injective (by rw [hpow,hk])⟩⟩
 let qEquiv : Quotient (orbitSetoid ψ) ≃ Quotient (orbitSetoid φ) := {
  toFun := Quotient.lift (fun a => Quotient.mk _ (e a)) (fun a b hab => Quotient.sound ((hiff a b).mp hab))
  invFun := Quotient.lift (fun b => Quotient.mk _ (e.symm b)) (fun a b hab => Quotient.sound (by
   exact (hiff _ _).mpr (by rw [e.apply_symm_apply,e.apply_symm_apply];exact hab)))
  left_inv := fun q => Quotient.inductionOn q fun a => by simp
  right_inv := fun q => Quotient.inductionOn q fun b => by simp
 }
 unfold orbitCount
 exact Nat.card_congr qEquiv
lemma split_of_adj_filter {α : Type} (p : α → Bool) (L : List α) (ci : ℕ)
 (hci : ci + 1 < (L.filter p).length) :
 ∃ A B C : List α,
  L = A ++ [(L.filter p)[ci]'(by omega)] ++ B ++ [(L.filter p)[ci + 1]'hci] ++ C ∧
  (∀ x ∈ B,p x = false) ∧
  (A ++ B ++ C).filter p = (L.filter p).take ci ++ (L.filter p).drop (ci + 2) := by
 induction L generalizing ci with
 | nil => simp at hci
 | cons x xs ih =>
   by_cases hp : p x = true
   · have hfl : (x :: xs).filter p = x :: xs.filter p := by simp [hp]
     cases ci with
     | zero =>
       simp only [hfl,List.getElem_cons_zero,List.getElem_cons_succ] at hci ⊢
       have hpos : 0 < (xs.filter p).length := by simp only [List.length_cons] at hci;omega
       have hsplit : ∀ ys : List α,∀ hys : 0 < (ys.filter p).length,
        ∃ B C,ys = B ++ [(ys.filter p)[0]'hys] ++ C ∧
         (∀ y ∈ B,p y = false) ∧ C.filter p = (ys.filter p).drop 1 := by
        intro ys hys
        induction ys with
        | nil => simp at hys
        | cons y yr ihy =>
          by_cases hpy : p y = true
          · exact ⟨[],yr,by simp [hpy],by simp,by simp [hpy]⟩
          · have hpf : p y = false := Bool.eq_false_iff.mpr hpy
            have hfl_yr : (y :: yr).filter p = yr.filter p := List.filter_cons_of_neg (by simp [hpf])
            have hys' : 0 < (yr.filter p).length := by rwa [hfl_yr] at hys
            obtain ⟨B,C,hyr,hB,hC⟩ := ihy hys'
            refine ⟨y :: B,C,?_,
             fun z hz => by rcases List.mem_cons.mp hz with rfl | hb<;>[exact hpf;exact hB z hb],
             by rw [hfl_yr];exact hC⟩
            have h0 : ((y :: yr).filter p)[0]'hys = (yr.filter p)[0]'hys' := by
             simp only [hfl_yr]
            rw [h0]
            conv_lhs => rw [hyr]
            simp only [List.cons_append]
       obtain ⟨B,C,hxs,hB,hC⟩ := hsplit xs hpos
       refine ⟨[],B,C,?_,hB,?_⟩
       · conv_lhs => rw [hxs]
         simp only [List.nil_append,List.cons_append,List.append_assoc]
       · simp only [List.nil_append,List.filter_append]
         have hBf : B.filter p = [] := List.filter_eq_nil_iff.mpr (fun z hz => by simp [hB z hz])
         rw [hBf,List.nil_append,hC];rfl
     | succ k =>
       obtain ⟨A,B,C,hxs,hB,hC⟩ := ih k (by simpa [hfl] using hci)
       refine ⟨x :: A,B,C,by simpa [hfl,List.append_assoc] using congrArg (x :: ·) hxs,hB,?_⟩
       simp only [hfl,List.cons_append,List.filter_cons_of_pos hp,List.take_succ_cons,List.drop_succ_cons]
       exact congrArg (x :: ·) hC
   · have hpf : p x = false := Bool.eq_false_iff.mpr hp
     have hfl : (x :: xs).filter p = xs.filter p := by simp [hpf]
     obtain ⟨A,B,C,hxs,hB,hC⟩ := ih ci (by simpa [hfl] using hci)
     refine ⟨x :: A,B,C,by simpa [hfl,List.append_assoc] using congrArg (x :: ·) hxs,hB,?_⟩
     simp only [hfl,List.cons_append,List.filter_cons_of_neg hp]
     exact hC
def nextOf {α : Type} [DecidableEq α] (M : List α) (x : α) : α :=
 if h : x ∈ M then M[(M.idxOf x + 1) % M.length]'(Nat.mod_lt _ (List.length_pos_of_mem h)) else x
lemma cyclic_next_erase_two {α : Type} [DecidableEq α]
 (A B C : List α) (d e : α) (hB : B ≠ []) (hAC : A ≠ [] ∨ C ≠ [])
 (hnodup : (A ++ [d] ++ B ++ [e] ++ C).Nodup) :
 let L := A ++ [d] ++ B ++ [e] ++ C
 let L' := A ++ B ++ C
 let pa : α := if hA : A ≠ [] then A.getLast hA else C.getLast (hAC.resolve_left hA)
 let t1 : α := B.head hB
 let tl : α := B.getLast hB
 L'.Nodup ∧ pa ∈ L' ∧ tl ∈ L' ∧ pa ≠ tl ∧
 nextOf L pa = d ∧ nextOf L d = t1 ∧ nextOf L tl = e ∧
 nextOf L e = nextOf L' tl ∧ nextOf L' pa = t1 ∧
 (∀ y ∈ L',y ≠ pa → y ≠ tl → nextOf L y = nextOf L' y) ∧
 (∀ k (hk : k + 1 < B.length),nextOf L' B[k] = B[k + 1]) := by
 intro L L' pa t1 tl
 have hL_len : L.length = A.length + 1 + B.length + 1 + C.length := by simp [L];omega
 have hL'_len : L'.length = A.length + B.length + C.length := by simp [L'];omega
 have hBpos : 0 < B.length := List.length_pos_iff.mpr hB
 have hnd' : L'.Nodup := by
  have h1 := List.nodup_append.mp hnodup
  have h2 := List.nodup_append.mp h1.1
  have h3 := List.nodup_append.mp h2.1
  have h4 := List.nodup_append.mp h3.1
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨h4.1,h3.2.1,?_⟩,h1.2.1,?_⟩
  · intro a ha b hb;exact h3.2.2 a (by simp [ha]) b hb
  · intro a ha c hc;rcases List.mem_append.mp ha with hA | hB'
    · exact h1.2.2 a (by simp [hA]) c hc
    · exact h1.2.2 a (by simp [hB']) c hc
 have hL_get : ∀ i (hi : i < L.length),
  L[i] = if h1 : i < A.length then A[i]
   else if h2 : i = A.length then d
   else if h3 : i < A.length + 1 + B.length then B[i - (A.length + 1)]'(by omega)
   else if h4 : i = A.length + 1 + B.length then e
   else C[i - (A.length + 1 + B.length + 1)]'(by omega) := by
  intro i hi;dsimp [L]
  by_cases h1 : i < A.length
  · simp only [dif_pos h1]
    rw [List.getElem_append_left (by simp;omega),List.getElem_append_left (by simp;omega),
     List.getElem_append_left (by simp;omega),List.getElem_append_left h1]
  · simp only [dif_neg h1]
    by_cases h2 : i = A.length
    · subst h2;simp only [if_pos rfl]
      rw [List.getElem_append_left (by simp),List.getElem_append_left (by simp),
       List.getElem_append_left (by simp),List.getElem_append_right (le_refl _)];simp
    · rw [if_neg h2]
      by_cases h3 : i < A.length + 1 + B.length
      · simp only [dif_pos h3]
        rw [List.getElem_append_left (by simp;omega),List.getElem_append_left (by simp;omega),
         List.getElem_append_right (by simp;omega)];simp [List.length_append]
      · simp only [dif_neg h3]
        by_cases h4 : i = A.length + 1 + B.length
        · subst h4;simp only [dif_pos rfl]
          rw [List.getElem_append_left (by simp;omega),List.getElem_append_right (by simp;omega)]
          simp [List.length_append]
        · simp only [dif_neg h4]
          rw [List.getElem_append_right (by simp;omega)]
          congr 1;simp [List.length_append];omega
 have hL'_get : ∀ i (hi : i < L'.length),
  L'[i] = if h1 : i < A.length then A[i]
   else if h2 : i < A.length + B.length then B[i - A.length]'(by omega)
   else C[i - (A.length + B.length)]'(by omega) := by
  intro i hi;dsimp [L']
  by_cases h1 : i < A.length
  · simp only [dif_pos h1]
    rw [List.getElem_append_left (by simp;omega),List.getElem_append_left h1]
  · simp only [dif_neg h1]
    by_cases h2 : i < A.length + B.length
    · simp only [dif_pos h2]
      rw [List.getElem_append_left (by simp;omega),List.getElem_append_right (by omega)]
    · rw [dif_neg h2]
      rw [List.getElem_append_right (by simp;omega)]
      congr 1;simp [List.length_append]
 have hL_at : ∀ i (hi : i < L.length),nextOf L L[i] = L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
  intro i hi;simp only [nextOf,dif_pos (List.getElem_mem hi)]
  congr 1;rw [List.Nodup.idxOf_getElem hnodup i hi]
 have hL'_at : ∀ i (hi : i < L'.length),nextOf L' L'[i] = L'[(i + 1) % L'.length]'(Nat.mod_lt _ (by omega)) := by
  intro i hi;simp only [nextOf,dif_pos (List.getElem_mem hi)]
  congr 1;rw [List.Nodup.idxOf_getElem hnd' i hi]
 have hd_eq : L[A.length]'(by omega) = d := by rw [hL_get];simp
 have he_eq : L[A.length + 1 + B.length]'(by omega) = e := by
  rw [hL_get,dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos rfl]
 have ht1_L : L[A.length + 1]'(by omega) = t1 := by
  rw [hL_get,dif_neg (by omega),dif_neg (by omega),dif_pos (by omega)]
  simp [t1,List.head_eq_getElem_zero]
 have ht1_L' : L'[A.length]'(by omega) = t1 := by
  rw [hL'_get,dif_neg (by omega),dif_pos (by omega)]
  simp [t1,List.head_eq_getElem_zero]
 have htl_L : L[A.length + B.length]'(by omega) = tl := by
  rw [hL_get,dif_neg (by omega),dif_neg (by omega),dif_pos (by omega)]
  simp [tl,List.getLast_eq_getElem];congr 1;omega
 have htl_L' : L'[A.length + B.length - 1]'(by omega) = tl := by
  rw [hL'_get,dif_neg (by omega),dif_pos (by omega)]
  simp [tl,List.getLast_eq_getElem];congr 1;omega
 have hpa_idx : ∃ iL iL' : ℕ,∃ (hiL : iL < L.length) (hiL' : iL' < L'.length),
  L[iL]'hiL = pa ∧ L'[iL']'hiL' = pa ∧
  (iL + 1) % L.length = A.length ∧ (iL' + 1) % L'.length = A.length ∧
  iL' ≠ A.length + B.length - 1 := by
  by_cases hA : A ≠ []
  · have hAp : 0 < A.length := List.length_pos_iff.mpr hA
    refine ⟨A.length - 1,A.length - 1,by omega,by omega,?_,?_,?_,?_,by omega⟩
    · rw [hL_get,dif_pos (by omega)];simp [pa,hA,List.getLast_eq_getElem]
    · rw [hL'_get,dif_pos (by omega)];simp [pa,hA,List.getLast_eq_getElem]
    · rw [show A.length - 1 + 1 = A.length by omega,Nat.mod_eq_of_lt (by omega)]
    · rw [show A.length - 1 + 1 = A.length by omega,Nat.mod_eq_of_lt (by omega)]
  · have hC : C ≠ [] := hAC.resolve_left hA
    have hAl : A.length = 0 := by simp [not_not.mp hA]
    have hCp : 0 < C.length := List.length_pos_iff.mpr hC
    refine ⟨L.length - 1,L'.length - 1,by omega,by omega,?_,?_,?_,?_,by omega⟩
    · rw [hL_get,dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
      simp only [pa,dif_neg hA,List.getLast_eq_getElem]
      simp only [show L.length - 1 - (A.length + 1 + B.length + 1) = C.length - 1 by omega]
    · rw [hL'_get,dif_neg (by omega),dif_neg (by omega)]
      simp only [pa,dif_neg hA,List.getLast_eq_getElem]
      congr 1;omega
    · rw [show L.length - 1 + 1 = L.length by omega,Nat.mod_self,hAl]
    · rw [show L'.length - 1 + 1 = L'.length by omega,Nat.mod_self,hAl]
 obtain ⟨iL,iL',hiL,hiL',hpa_L,hpa_L',hpa_nL,hpa_nL',hpa_netl⟩ := hpa_idx
 refine ⟨hnd',hpa_L' ▸ List.getElem_mem hiL',htl_L' ▸ List.getElem_mem _,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · intro heq;rw [← hpa_L',← htl_L'] at heq
   exact hpa_netl ((List.Nodup.getElem_inj_iff hnd').mp heq)
 · rw [← hpa_L,hL_at];simp only [hpa_nL];exact hd_eq
 · rw [← hd_eq,hL_at];simp only [Nat.mod_eq_of_lt (show A.length + 1 < L.length by omega)];exact ht1_L
 · rw [← htl_L,hL_at];simp only [Nat.mod_eq_of_lt (show A.length + B.length + 1 < L.length by omega)]
   exact (by congr 1;omega : L[A.length + B.length + 1]'(by omega) = L[A.length + 1 + B.length]'(by omega)).trans he_eq
 · rw [← he_eq,hL_at,← htl_L',hL'_at]
   by_cases hC : C ≠ []
   · have hCp : 0 < C.length := List.length_pos_iff.mpr hC
     simp only [Nat.mod_eq_of_lt (show A.length + 1 + B.length + 1 < L.length by omega),
      show A.length + B.length - 1 + 1 = A.length + B.length by omega,
      Nat.mod_eq_of_lt (show A.length + B.length < L'.length by omega)]
     rw [hL_get,hL'_get,
      dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),
      dif_neg (by omega),dif_neg (by omega)]
     congr 1;omega
   · have hCl : C.length = 0 := by simp [not_not.mp hC]
     have hAp : 0 < A.length := List.length_pos_iff.mpr (hAC.resolve_right hC)
     simp only [show A.length + 1 + B.length + 1 = L.length by omega,Nat.mod_self,
      show A.length + B.length - 1 + 1 = L'.length by omega]
     rw [hL_get,hL'_get,dif_pos hAp,dif_pos hAp]
 · rw [← hpa_L',hL'_at];simp only [hpa_nL'];exact ht1_L'
 · intro y hy hyp hytl
   rw [List.mem_iff_getElem] at hy;obtain ⟨k,hk,rfl⟩ := hy
   have hkne_pa : k ≠ iL' := fun h => hyp (by rw [← hpa_L'];congr 1)
   have hkne_tl : k ≠ A.length + B.length - 1 := fun h => hytl (by rw [← htl_L'];congr 1)
   rw [hL'_at]
   by_cases h1 : k < A.length
   · have hk1 : k + 1 < A.length := by
      by_contra hge
      have hA_ne : A ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hkeq : k = A.length - 1 := by omega
      apply hyp;rw [hL'_get,dif_pos h1];simp [pa,hA_ne,List.getLast_eq_getElem,hkeq]
     have heq_y : L[k]'(by omega) = L'[k]'hk := by rw [hL_get,dif_pos h1,hL'_get,dif_pos h1]
     rw [← heq_y,hL_at]
     simp only [Nat.mod_eq_of_lt (show k + 1 < L.length by omega),Nat.mod_eq_of_lt (show k + 1 < L'.length by omega)]
     rw [hL_get,dif_pos hk1,hL'_get,dif_pos hk1]
   · by_cases h2 : k < A.length + B.length
     · have hk1 : k + 1 < A.length + B.length := by omega
       have heq_y : L[k + 1]'(by omega) = L'[k]'hk := by
        rw [hL_get,dif_neg (by omega),dif_neg (by omega),dif_pos (by omega),
         hL'_get,dif_neg h1,dif_pos h2];congr 1;omega
       rw [← heq_y,hL_at]
       simp only [Nat.mod_eq_of_lt (show k + 1 + 1 < L.length by omega),Nat.mod_eq_of_lt (show k + 1 < L'.length by omega)]
       rw [hL_get,dif_neg (by omega),dif_neg (by omega),dif_pos (by omega),
        hL'_get,dif_neg (by omega),dif_pos hk1];congr 1;omega
     · have hC : C ≠ [] := List.ne_nil_of_length_pos (by omega)
       have heq_y : L[k + 2]'(by omega) = L'[k]'hk := by
        rw [hL_get,dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),
         hL'_get,dif_neg h1,dif_neg h2];congr 1;omega
       by_cases hk_last : k + 1 < L'.length
       · rw [← heq_y,hL_at]
         simp only [Nat.mod_eq_of_lt (show k + 2 + 1 < L.length by omega),Nat.mod_eq_of_lt hk_last]
         rw [hL_get,dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),
          hL'_get,dif_neg (by omega),dif_neg (by omega)];congr 1;omega
       · have hkeq : k = L'.length - 1 := by omega
         have hA : A ≠ [] := by
          intro hAe;apply hyp
          rw [hL'_get,dif_neg h1,dif_neg h2];simp [pa,hAe,List.getLast_eq_getElem,hkeq]
          congr 1;simp [hAe] at hL'_len;omega
         have hAp : 0 < A.length := List.length_pos_iff.mpr hA
         rw [← heq_y,hL_at]
         simp only [show k + 2 + 1 = L.length by omega,Nat.mod_self,
          show k + 1 = L'.length by omega]
         rw [hL_get,dif_pos hAp,hL'_get,dif_pos hAp]
 · intro k hk
   have hidx : A.length + k < L'.length := by omega
   have hBk : L'[A.length + k]'hidx = B[k]'(by omega) := by
    rw [hL'_get,dif_neg (by omega),dif_pos (by omega)];simp
   rw [← hBk,hL'_at]
   simp only [Nat.mod_eq_of_lt (show A.length + k + 1 < L'.length by omega)]
   rw [hL'_get,dif_neg (by omega),dif_pos (by omega)];simp [add_assoc]
end OPGUps.Enc
namespace OPGUps.Enc
open SimpleGraph
open scoped Classical
lemma nextOf_any {α : Type} {d1 d2 : DecidableEq α} (M : List α) (x : α) :
 @nextOf α d1 M x = @nextOf α d2 M x := by
 have h : d1 = d2 := Subsingleton.elim d1 d2
 subst h;rfl
lemma nextOf_fst_eq {V : Type} {H : SimpleGraph V} {d1 d2 : DecidableEq (PDart H)}
 {M : List (PDart H)} {x : PDart H} {v : V}
 (h : (@nextOf (PDart H) d1 M x).1.1 = v) :
 (@nextOf (PDart H) d2 M x).1.1 = v := by
 rw [nextOf_any (d1 := d2) (d2 := d1)];exact h
lemma nextOf_at {α : Type} {d : DecidableEq α} {M : List α} (hnd : M.Nodup)
 {i : ℕ} (hi : i < M.length) {x y : α} (hx : M[i]'hi = x)
 (hy : M[(i + 1) % M.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)) = y) :
 @nextOf α d M x = y := by
 have hmem : x ∈ M := hx ▸ List.getElem_mem hi
 have hidx : @List.idxOf α (@instBEqOfDecidableEq α d) x M = i := by
  have h := @List.Nodup.idxOf_getElem α (@instBEqOfDecidableEq α d) _ M hnd i hi
  exact (congrArg (fun z => @List.idxOf α (@instBEqOfDecidableEq α d) z M) hx.symm).trans h
 unfold nextOf
 rw [dif_pos hmem]
 have hpos : 0 < M.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
 have hget : M[(@List.idxOf α (@instBEqOfDecidableEq α d) x M + 1) % M.length]'(Nat.mod_lt _ hpos) =
  M[(i + 1) % M.length]'(Nat.mod_lt _ hpos) := by
  congr 1;rw [hidx]
 exact hget.trans hy
lemma even_length_of_fpf_invol {α : Type} [DecidableEq α] {rev : α → α} {L : List α}
 (hnc : NonCrossing rev L) : Even L.length := by
 induction hn : L.length using Nat.strong_induction_on generalizing L with
 | _ len ih =>
   by_cases hne : L = []
   · subst hne;simp at hn;exact ⟨0,by simp [← hn]⟩
   obtain ⟨i,hi,hmatch⟩ := nonCrossing_exists_adj hnc hne
   let L' := L.take i ++ L.drop (i + 2)
   have hlen' : L'.length = L.length - 2 := by
    simp [L',List.length_append,List.length_take,List.length_drop];omega
   have hlt : L'.length < len := by rw [← hn];omega
   obtain ⟨k,hk⟩ := ih L'.length hlt (nonCrossing_erasePair hnc hi hmatch) rfl
   exact ⟨k + 1,by omega⟩
def nextOfPerm {α : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup) :
 Equiv.Perm {x // x ∈ L} where
 toFun x := ⟨nextOf L x.1,by
  unfold nextOf;rw [dif_pos x.2];exact List.getElem_mem _⟩
 invFun x := ⟨L[(L.idxOf x.1 + L.length - 1) % L.length]'(Nat.mod_lt _ (List.length_pos_of_mem x.2)),
  List.getElem_mem _⟩
 left_inv x := by
  apply Subtype.ext
  have hpos : 0 < L.length := List.length_pos_of_mem x.2
  have hidx : L.idxOf x.1 < L.length := List.idxOf_lt_length_of_mem x.2
  change L[(L.idxOf (nextOf L x.1) + L.length - 1) % L.length]'(Nat.mod_lt _ hpos) = x.1
  have hnx : nextOf L x.1 = L[(L.idxOf x.1 + 1) % L.length]'(Nat.mod_lt _ hpos) := by
   unfold nextOf;rw [dif_pos x.2]
  rw [hnx,List.Nodup.idxOf_getElem hnd]
  have heq : ((L.idxOf x.1 + 1) % L.length + L.length - 1) % L.length = L.idxOf x.1 := by
   by_cases hlast : L.idxOf x.1 + 1 < L.length
   · rw [Nat.mod_eq_of_lt hlast,show L.idxOf x.1 + 1 + L.length - 1 = L.idxOf x.1 + L.length by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt hidx]
   · have : L.idxOf x.1 + 1 = L.length := by omega
     rw [this,Nat.mod_self,zero_add,Nat.mod_eq_of_lt (by omega)];omega
  simp only [heq]
  exact List.getElem_idxOf hidx
 right_inv x := by
  apply Subtype.ext
  have hpos : 0 < L.length := List.length_pos_of_mem x.2
  have hidx : L.idxOf x.1 < L.length := List.idxOf_lt_length_of_mem x.2
  change nextOf L (L[(L.idxOf x.1 + L.length - 1) % L.length]'(Nat.mod_lt _ hpos)) = x.1
  simp only [nextOf,dif_pos (List.getElem_mem _)]
  have hidx_eq : L.idxOf (L[(L.idxOf x.1 + L.length - 1) % L.length]'(Nat.mod_lt _ hpos)) =
   (L.idxOf x.1 + L.length - 1) % L.length := List.Nodup.idxOf_getElem hnd _ _
  have heq : ((L.idxOf x.1 + L.length - 1) % L.length + 1) % L.length = L.idxOf x.1 := by
   by_cases h0 : L.idxOf x.1 = 0
   · rw [h0,zero_add]
     have h1 : (L.length - 1) % L.length = L.length - 1 := Nat.mod_eq_of_lt (by omega)
     rw [h1,show L.length - 1 + 1 = L.length by omega,Nat.mod_self]
   · have : L.idxOf x.1 + L.length - 1 = (L.idxOf x.1 - 1) + L.length := by omega
     have h1 : (L.idxOf x.1 - 1) % L.length = L.idxOf x.1 - 1 := Nat.mod_eq_of_lt (by omega)
     rw [this,Nat.add_mod_right,h1,
      show L.idxOf x.1 - 1 + 1 = L.idxOf x.1 by omega,Nat.mod_eq_of_lt hidx]
  simp only [hidx_eq,heq]
  exact List.getElem_idxOf hidx
def faceEnd {V : Type} {H : SimpleGraph V} (isT : PDart H → Bool) (y : PDart H) : PDart H :=
 if isT y then y else y.rev
lemma faceEnd_invol {V : Type} {H : SimpleGraph V} (isT : PDart H → Bool)
 (hrev_isT : ∀ d,isT d.rev = isT d) (y : PDart H) :
 faceEnd isT (faceEnd isT y) = y := by
 unfold faceEnd
 by_cases h : isT y = true
 · simp [h]
 · have hf : isT y = false := Bool.eq_false_iff.mpr h
   simp [hf,hrev_isT]
noncomputable def facePerm {V : Type} {H : SimpleGraph V} (L : List (PDart H)) (isT : PDart H → Bool)
 (hnd : L.Nodup) (hrev_L : ∀ d ∈ L,d.rev ∈ L) (hrev_isT : ∀ d,isT d.rev = isT d) :
 Equiv.Perm {y // y ∈ L} :=
 let endPerm : Equiv.Perm {y // y ∈ L} := {
  toFun := fun y => ⟨faceEnd isT y.1,by
   unfold faceEnd;split_ifs;exact y.2;exact hrev_L y.1 y.2⟩
  invFun := fun y => ⟨faceEnd isT y.1,by
   unfold faceEnd;split_ifs;exact y.2;exact hrev_L y.1 y.2⟩
  left_inv := fun y => Subtype.ext (faceEnd_invol isT hrev_isT y.1)
  right_inv := fun y => Subtype.ext (faceEnd_invol isT hrev_isT y.1)
 }
 endPerm.trans (nextOfPerm L hnd)
noncomputable def rotPerm {V : Type} {H : SimpleGraph V} (L : List (PDart H)) (isT : PDart H → Bool)
 (hnd : L.Nodup) (hrev_L : ∀ d ∈ L,d.rev ∈ L) (hrev_isT : ∀ d,isT d.rev = isT d) :
 Equiv.Perm {y // y ∈ L} :=
 let endPerm : Equiv.Perm {y // y ∈ L} := {
  toFun := fun y => ⟨if isT y.1 then y.1.rev else y.1,by
   split_ifs;exact hrev_L y.1 y.2;exact y.2⟩
  invFun := fun y => ⟨if isT y.1 then y.1.rev else y.1,by
   split_ifs;exact hrev_L y.1 y.2;exact y.2⟩
  left_inv := fun y => Subtype.ext (by
   by_cases h : isT y.1 = true
   · simp [h,hrev_isT]
   · have hf : isT y.1 = false := Bool.eq_false_iff.mpr h;simp [hf])
  right_inv := fun y => Subtype.ext (by
   by_cases h : isT y.1 = true
   · simp [h,hrev_isT]
   · have hf : isT y.1 = false := Bool.eq_false_iff.mpr h;simp [hf])
 }
 endPerm.trans (nextOfPerm L hnd)
lemma facePerm_eq_rotPerm_rev {V : Type} {H : SimpleGraph V} (L : List (PDart H)) (isT : PDart H → Bool)
 (hnd : L.Nodup) (hrev_L : ∀ d ∈ L,d.rev ∈ L) (hrev_isT : ∀ d,isT d.rev = isT d)
 (y : {y // y ∈ L}) :
 (facePerm L isT hnd hrev_L hrev_isT y).1 =
  (rotPerm L isT hnd hrev_L hrev_isT ⟨y.1.rev,hrev_L y.1 y.2⟩).1 := by
 change nextOf L (if isT y.1 then y.1 else y.1.rev) =
  nextOf L (if isT y.1.rev then y.1.rev.rev else y.1.rev)
 rw [hrev_isT,PDart.rev_rev]
theorem orbitCount_face_of_nc {V : Type} [DecidableEq V] {H : SimpleGraph V}
 (isT : PDart H → Bool) (hrev_isT : ∀ d,isT d.rev = isT d)
 (L : List (PDart H)) (hnd : L.Nodup) (hrev_L : ∀ d ∈ L,d.rev ∈ L)
 (hsrc_next : ∀ x ∈ L,(nextOf L x).1.1 = if isT x then x.1.2 else x.1.1)
 (hT_ne : L.filter isT ≠ [])
 (hnc : NonCrossing PDart.rev (L.filter fun d => !isT d)) :
 orbitCount (facePerm L isT hnd hrev_L hrev_isT) = 1 + (L.filter fun d => !isT d).length / 2 := by
 induction hm : (L.filter fun d => !isT d).length using Nat.strong_induction_on generalizing L with
 | _ mlen ih =>
   set M := L.filter (fun d => !isT d)
   by_cases hM_empty : M = []
   ·
    have hallT : ∀ x ∈ L,isT x = true := by
     intro x hx
     by_contra h
     have hf : isT x = false := Bool.eq_false_iff.mpr h
     have hmem : x ∈ M := List.mem_filter.mpr ⟨hx,by simp [hf]⟩
     simp [hM_empty] at hmem
    have hL_ne : L ≠ [] := by intro h;simp [h] at hT_ne
    have hL_pos : 0 < L.length := List.length_pos_iff.mpr hL_ne
    let φ := facePerm L isT hnd hrev_L hrev_isT
    have hpow : ∀ k (x : {y // y ∈ L}),(φ ^ k) x =
     ⟨L[(L.idxOf x.1 + k) % L.length]'(Nat.mod_lt _ hL_pos),List.getElem_mem _⟩ := by
     intro k x
     induction k with
     | zero =>
       apply Subtype.ext
       simp only [pow_zero,Equiv.Perm.one_apply,add_zero,
        Nat.mod_eq_of_lt (List.idxOf_lt_length_of_mem x.2)]
       exact (List.getElem_idxOf (List.idxOf_lt_length_of_mem x.2)).symm
     | succ k ihk =>
       apply Subtype.ext
       rw [pow_succ',Equiv.Perm.mul_apply,ihk]
       dsimp only [φ,facePerm,nextOfPerm,Equiv.trans_apply,Equiv.coe_fn_mk]
       rw [show faceEnd isT (L[(L.idxOf x.1 + k) % L.length]'(Nat.mod_lt _ hL_pos)) = L[(L.idxOf x.1 + k) % L.length]'(Nat.mod_lt _ hL_pos) by
        unfold faceEnd;rw [if_pos (hallT _ (List.getElem_mem _))]]
       have hlt := Nat.mod_lt (L.idxOf x.1 + k) hL_pos
       refine nextOf_at hnd hlt rfl ?_
       congr 1;rw [Nat.mod_add_mod,add_assoc]
    have h1 : Nonempty (Quotient (orbitSetoid φ)) :=
     ⟨Quotient.mk _ ⟨L[0]'hL_pos,List.getElem_mem _⟩⟩
    have hsub : Subsingleton (Quotient (orbitSetoid φ)) := by
     refine ⟨fun q1 q2 => Quotient.inductionOn₂ q1 q2 fun a b => Quotient.sound ?_⟩
     refine ⟨(L.idxOf b.1 + L.length - L.idxOf a.1) % L.length,?_⟩
     apply Subtype.ext
     rw [congrArg Subtype.val (hpow _ a)]
     have ha : L.idxOf a.1 < L.length := List.idxOf_lt_length_of_mem a.2
     have hb : L.idxOf b.1 < L.length := List.idxOf_lt_length_of_mem b.2
     have heq : (L.idxOf a.1 + (L.idxOf b.1 + L.length - L.idxOf a.1) % L.length) % L.length = L.idxOf b.1 := by
      rw [Nat.add_mod,Nat.mod_mod,← Nat.add_mod]
      have : L.idxOf a.1 + (L.idxOf b.1 + L.length - L.idxOf a.1) = L.idxOf b.1 + L.length := by omega
      rw [this,Nat.add_mod_right,Nat.mod_eq_of_lt hb]
     simp only [heq]
     exact List.getElem_idxOf hb
    have hcard1 : orbitCount φ = 1 := by
     unfold orbitCount;exact Nat.card_unique
    rw [hcard1,← hm,hM_empty];simp
   ·
    obtain ⟨ci,hci,hmatch⟩ := nonCrossing_exists_adj hnc hM_empty
    obtain ⟨A,B,C,hL_eq,hB_T,hM'⟩ := split_of_adj_filter (fun d => !isT d) L ci hci
    set d := M[ci]'(by omega)
    set e := M[ci + 1]'hci
    have hd_chord : isT d = false := by
     have hm' := (List.mem_filter.mp (List.getElem_mem (by omega) : d ∈ M)).2
     simpa using hm'
    have he_eq : e = d.rev := hmatch
    have he_chord : isT e = false := by rw [he_eq,hrev_isT,hd_chord]
    have hB_isT : ∀ x ∈ B,isT x = true := fun x hx => by
     have := hB_T x hx;simpa using this
    let L' := A ++ B ++ C
    have hnd_L : (A ++ [d] ++ B ++ [e] ++ C).Nodup := hL_eq ▸ hnd
    have hB_ne : B ≠ [] := by
     intro hBe
     have hnx : nextOf (A ++ [d] ++ B ++ [e] ++ C) d = e := by
      have hpos : A.length < (A ++ [d] ++ B ++ [e] ++ C).length := by simp
      have hpos1 : A.length + 1 < (A ++ [d] ++ B ++ [e] ++ C).length := by simp [hBe]
      have hd_at : (A ++ [d] ++ B ++ [e] ++ C)[A.length]'hpos = d := by
       rw [List.getElem_append_left (by simp),List.getElem_append_left (by simp),
        List.getElem_append_left (by simp),List.getElem_append_right (le_refl _)];simp
      have he_at : (A ++ [d] ++ B ++ [e] ++ C)[A.length + 1]'hpos1 = e := by
       rw [List.getElem_append_left (by simp [hBe]),List.getElem_append_right (by simp [hBe])]
       simp [hBe]
      refine nextOf_at hnd_L hpos hd_at ?_
      have hmod : (A.length + 1) % (A ++ [d] ++ B ++ [e] ++ C).length = A.length + 1 := Nat.mod_eq_of_lt hpos1
      exact (by congr 1 : (A ++ [d] ++ B ++ [e] ++ C)[(A.length + 1) % (A ++ [d] ++ B ++ [e] ++ C).length]'(Nat.mod_lt _ (by omega)) =
       (A ++ [d] ++ B ++ [e] ++ C)[A.length + 1]'hpos1).trans he_at
     have hs := hsrc_next d (by rw [hL_eq];simp)
     rw [hL_eq,hnx,if_neg (by simp [hd_chord]),he_eq] at hs
     exact d.2.ne hs.symm
    have hAC : A ≠ [] ∨ C ≠ [] := by
     by_contra hboth
     push Not at hboth
     obtain ⟨hAe,hCe⟩ := hboth
     have hL_len : (A ++ [d] ++ B ++ [e] ++ C).length = B.length + 2 := by simp [hAe,hCe]
     have hnx : nextOf (A ++ [d] ++ B ++ [e] ++ C) e = d := by
      have h0 : 0 < (A ++ [d] ++ B ++ [e] ++ C).length := by omega
      have hlast : B.length + 1 < (A ++ [d] ++ B ++ [e] ++ C).length := by omega
      have he_at : (A ++ [d] ++ B ++ [e] ++ C)[B.length + 1]'hlast = e := by
       simp [hAe,hCe,List.getElem_append_right]
      have hd_at : (A ++ [d] ++ B ++ [e] ++ C)[0]'h0 = d := by simp [hAe,hCe]
      refine nextOf_at hnd_L hlast he_at ?_
      have hlen_mod : (B.length + 1 + 1) % (A ++ [d] ++ B ++ [e] ++ C).length = 0 := by
       rw [show B.length + 1 + 1 = (A ++ [d] ++ B ++ [e] ++ C).length by omega,Nat.mod_self]
      exact (by congr 1 : (A ++ [d] ++ B ++ [e] ++ C)[(B.length + 1 + 1) % (A ++ [d] ++ B ++ [e] ++ C).length]'(Nat.mod_lt _ h0) =
       (A ++ [d] ++ B ++ [e] ++ C)[0]'h0).trans hd_at
     have hs := hsrc_next e (by rw [hL_eq];simp)
     rw [hL_eq,hnx,if_neg (by simp [he_chord]),he_eq] at hs
     exact d.2.ne hs
    have hc := cyclic_next_erase_two A B C d e hB_ne hAC hnd_L
    dsimp only at hc
    set pa := if hA : A ≠ [] then A.getLast hA else C.getLast (hAC.resolve_left hA)
    set t1 := B.head hB_ne
    set tl := B.getLast hB_ne
    obtain ⟨hnd',hpa_mem',htl_mem',hpa_netl,hnx_pa,hnx_d,hnx_tl,hnx_e,hnx'_pa,hnx_other,hB_step⟩ := hc
    rw [← hL_eq] at hnx_pa hnx_d hnx_tl hnx_e hnx_other
    have hmem_sub : ∀ y ∈ L',y ∈ L := fun y hy => by
     rw [hL_eq]
     rcases List.mem_append.mp hy with hAB | hC
     · rcases List.mem_append.mp hAB with hA | hB'
       · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hA)))
       · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hB'))
     · exact List.mem_append_right _ hC
    have hmem_or : ∀ y ∈ L,y = d ∨ y = e ∨ y ∈ L' := fun y hy => by
     rw [hL_eq] at hy
     rcases List.mem_append.mp hy with h1 | hC
     · rcases List.mem_append.mp h1 with h2 | he
       · rcases List.mem_append.mp h2 with h3 | hB'
         · rcases List.mem_append.mp h3 with hA | hd
           · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_append_left _ hA)))
           · exact Or.inl (List.mem_singleton.mp hd)
         · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_append_right _ hB')))
       · exact Or.inr (Or.inl (List.mem_singleton.mp he))
     · exact Or.inr (Or.inr (List.mem_append_right _ hC))
    have hd_not_L' : d ∉ L' := by
     intro hdm
     have hnd_eq := hnd_L
     have h1 := List.nodup_append.mp hnd_eq
     have h2 := List.nodup_append.mp h1.1
     have h3 := List.nodup_append.mp h2.1
     have h4 := List.nodup_append.mp h3.1
     rcases List.mem_append.mp hdm with hAB | hC
     · rcases List.mem_append.mp hAB with hA | hB'
       · exact h4.2.2 d hA d (List.mem_singleton_self _) rfl
       · exact h3.2.2 d (by simp) d hB' rfl
     · exact h1.2.2 d (by simp) d hC rfl
    have he_not_L' : e ∉ L' := by
     intro hem
     have hnd_eq := hnd_L
     have h1 := List.nodup_append.mp hnd_eq
     have h2 := List.nodup_append.mp h1.1
     have h3 := List.nodup_append.mp h2.1
     rcases List.mem_append.mp hem with hAB | hC
     · exact h2.2.2 e (by
        rcases List.mem_append.mp hAB with hA | hB'
        · simp [hA]
        · simp [hB']) e (List.mem_singleton_self _) rfl
     · exact h1.2.2 e (by simp) e hC rfl
    have hrev_L' : ∀ y ∈ L',y.rev ∈ L' := fun y hy => by
     rcases hmem_or y.rev (hrev_L y (hmem_sub y hy)) with hd' | he' | hL''
     · exfalso;apply he_not_L'
       have := congrArg PDart.rev hd';rw [PDart.rev_rev] at this
       rw [he_eq,← this];exact hy
     · exfalso;apply hd_not_L'
       have := congrArg PDart.rev he';rw [PDart.rev_rev,he_eq,PDart.rev_rev] at this
       rw [← this];exact hy
     · exact hL''
    have htl_isT : isT tl = true := hB_isT tl (List.getLast_mem hB_ne)
    have hsrc_next' : ∀ y ∈ L',(nextOf L' y).1.1 = if isT y then y.1.2 else y.1.1 := by
     intro y hy
     by_cases hyp : y = pa
     · subst hyp;rw [hnx'_pa,← hnx_d]
       have h1 := hsrc_next d (by rw [hL_eq];simp)
       have h2 := hsrc_next pa (hmem_sub pa hpa_mem')
       rw [hnx_pa] at h2
       rw [if_neg (by simp [hd_chord])] at h1
       exact h1.trans h2
     · by_cases hytl : y = tl
       · subst hytl;rw [← hnx_e]
         have h1 := hsrc_next e (by rw [hL_eq];simp)
         have h2 := hsrc_next tl (hmem_sub tl htl_mem')
         rw [hnx_tl] at h2
         rw [if_neg (by simp [he_chord])] at h1
         exact h1.trans h2
       · rw [← hnx_other y hy hyp hytl];exact hsrc_next y (hmem_sub y hy)
    have hT_ne' : L'.filter isT ≠ [] := by
     intro he
     have htl_in : tl ∈ L'.filter isT := List.mem_filter.mpr ⟨htl_mem',htl_isT⟩
     simp [he] at htl_in
    have hnc' : NonCrossing PDart.rev (L'.filter fun y => !isT y) := by
     rw [hM'];exact nonCrossing_erasePair hnc hci hmatch
    have hm_lt : (L'.filter fun y => !isT y).length < mlen := by
     rw [← hm,hM']
     have hci' : ci + 1 < (L.filter fun d => !isT d).length := hci
     change ((L.filter fun d => !isT d).take ci ++ (L.filter fun d => !isT d).drop (ci + 2)).length <
      (L.filter fun d => !isT d).length
     rw [List.length_append,List.length_take,List.length_drop,Nat.min_eq_left (by omega)];omega
    have ih_eq := ih (L'.filter fun y => !isT y).length hm_lt L' hnd' hrev_L' hsrc_next' hT_ne' hnc' rfl
    have hM_len_eq : (L'.filter fun y => !isT y).length = M.length - 2 := by
     rw [hM']
     have hci' : ci + 1 < (L.filter fun d => !isT d).length := hci
     change ((L.filter fun d => !isT d).take ci ++ (L.filter fun d => !isT d).drop (ci + 2)).length =
      (L.filter fun d => !isT d).length - 2
     rw [List.length_append,List.length_take,List.length_drop,Nat.min_eq_left (by omega)];omega
    have hM_even : Even M.length := even_length_of_fpf_invol hnc
    let φ := facePerm L isT hnd hrev_L hrev_isT
    let φ' := facePerm L' isT hnd' hrev_L' hrev_isT
    let x : {y // y ∈ L'} := ⟨faceEnd isT pa,by
     unfold faceEnd;split_ifs;exact hpa_mem';exact hrev_L' pa hpa_mem'⟩
    let z : {y // y ∈ L'} := ⟨tl,htl_mem'⟩
    have hxz : x ≠ z := by
     intro heq
     have hv : faceEnd isT pa = tl := congrArg Subtype.val heq
     by_cases hp : isT pa = true
     · unfold faceEnd at hv;rw [if_pos hp] at hv;exact hpa_netl hv
     · have hf : isT pa = false := Bool.eq_false_iff.mpr hp
       unfold faceEnd at hv;rw [if_neg hp] at hv
       have := congrArg isT hv;rw [hrev_isT,hf,htl_isT] at this;exact absurd this (by decide)
    have hsame_xz : sameOrbit φ' x z := by
     refine ⟨B.length,?_⟩
     have hstep : ∀ k (hk : k < B.length),
      (φ' ^ (k + 1)) x = ⟨B[k]'hk,List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem hk))⟩ := by
      intro k hk
      induction k with
      | zero =>
        apply Subtype.ext
        rw [pow_one]
        dsimp only [φ',x,facePerm,nextOfPerm,Equiv.trans_apply,Equiv.coe_fn_mk]
        rw [faceEnd_invol isT hrev_isT]
        exact (nextOf_any L' pa).trans (hnx'_pa.trans (List.head_eq_getElem_zero hB_ne))
      | succ k ihk =>
        apply Subtype.ext
        rw [pow_succ',Equiv.Perm.mul_apply,ihk (by omega)]
        dsimp only [φ',facePerm,nextOfPerm,Equiv.trans_apply,Equiv.coe_fn_mk]
        rw [show faceEnd isT B[k] = B[k] by
         unfold faceEnd;rw [if_pos (hB_isT _ (List.getElem_mem (by omega)))]]
        convert hB_step k hk
     have hBpos : 0 < B.length := List.length_pos_iff.mpr hB_ne
     have := hstep (B.length - 1) (by omega)
     rw [Nat.sub_add_cancel hBpos] at this
     rw [this];apply Subtype.ext
     exact (List.getLast_eq_getElem hB_ne).symm
    have hd_mem_L : d ∈ L := by rw [hL_eq];simp
    have he_mem_L : e ∈ L := by rw [hL_eq];simp
    have hde : d ≠ e := by rw [he_eq];exact (PDart.rev_ne d).symm
    let emb : {y // y ∈ L'} ⊕ Bool ≃ {y // y ∈ L} := {
     toFun := fun
      | Sum.inl y => ⟨y.1,hmem_sub y.1 y.2⟩
      | Sum.inr false => ⟨d,hd_mem_L⟩
      | Sum.inr true => ⟨e,he_mem_L⟩
     invFun := fun y =>
      if h1 : y.1 = d then Sum.inr false
      else if h2 : y.1 = e then Sum.inr true
      else Sum.inl ⟨y.1,by rcases hmem_or y.1 y.2 with hd' | he' | hL''<;>[exact absurd hd' h1;exact absurd he' h2;exact hL'']⟩
     left_inv := fun w => by
      cases w with
      | inl y =>
        have h1 : y.1 ≠ d := fun h => hd_not_L' (h ▸ y.2)
        have h2 : y.1 ≠ e := fun h => he_not_L' (h ▸ y.2)
        simp [h1,h2]
      | inr b => cases b<;>simp [hde.symm]
     right_inv := fun y => by
      by_cases h1 : y.1 = d
      · apply Subtype.ext;simp [h1]
      · by_cases h2 : y.1 = e
        · apply Subtype.ext;simp [h2,hde.symm]
        · apply Subtype.ext;simp [h1,h2]
    }
    have hconj : ∀ w,emb (splitPerm φ' x z hxz w) = φ (emb w) := by
     intro w
     cases w with
     | inl y =>
       by_cases hyx : y = x
       · subst hyx;apply Subtype.ext
         simp only [splitPerm,Equiv.coe_fn_mk,emb,φ,facePerm,nextOfPerm,Equiv.trans_apply]
         dsimp only [x]
         rw [faceEnd_invol isT hrev_isT]
         exact ((nextOf_any L pa).trans hnx_pa).symm
       · by_cases hyz : y = z
         · subst hyz;apply Subtype.ext
           simp only [splitPerm,Equiv.coe_fn_mk,if_neg hyx,emb,φ,facePerm,nextOfPerm,Equiv.trans_apply]
           dsimp only [z]
           rw [show faceEnd isT tl = tl by unfold faceEnd;rw [if_pos htl_isT]]
           exact ((nextOf_any L tl).trans hnx_tl).symm
         · apply Subtype.ext
           simp only [splitPerm,Equiv.coe_fn_mk,if_neg hyx,if_neg hyz,emb,φ,φ',facePerm,nextOfPerm,Equiv.trans_apply]
           have hfe_mem : faceEnd isT y.1 ∈ L' := by
            unfold faceEnd;split_ifs;exact y.2;exact hrev_L' y.1 y.2
           have hfe_pa : faceEnd isT y.1 ≠ pa := fun h => hyx (Subtype.ext (by
            have := congrArg (faceEnd isT) h;rwa [faceEnd_invol isT hrev_isT] at this))
           have hfe_tl : faceEnd isT y.1 ≠ tl := fun h => hyz (Subtype.ext (by
            have := congrArg (faceEnd isT) h;rwa [faceEnd_invol isT hrev_isT,
             show faceEnd isT tl = tl by unfold faceEnd;rw [if_pos htl_isT]] at this))
           convert (hnx_other _ hfe_mem hfe_pa hfe_tl).symm
     | inr b =>
       cases b
       · apply Subtype.ext
         simp only [splitPerm,Equiv.coe_fn_mk,emb,φ,φ',facePerm,nextOfPerm,Equiv.trans_apply]
         dsimp only [z]
         rw [show faceEnd isT tl = tl by unfold faceEnd;rw [if_pos htl_isT],
          show faceEnd isT d = e by unfold faceEnd;rw [if_neg (by simp [hd_chord]),he_eq]]
         exact ((nextOf_any L e).trans (hnx_e.trans (nextOf_any L' tl))).symm
       · apply Subtype.ext
         simp only [splitPerm,Equiv.coe_fn_mk,emb,φ,φ',facePerm,nextOfPerm,Equiv.trans_apply]
         dsimp only [x]
         rw [faceEnd_invol isT hrev_isT,
          show faceEnd isT e = d by unfold faceEnd;rw [if_neg (by simp [he_chord]),he_eq,PDart.rev_rev]]
         exact ((nextOf_any L' pa).trans hnx'_pa).trans ((nextOf_any L d).trans hnx_d).symm
    have hcnt : orbitCount φ = orbitCount φ' + 1 := by
     rw [← orbitCount_conj (splitPerm φ' x z hxz) φ emb hconj]
     exact orbitCount_splitPerm φ' x z hxz hsame_xz
    rw [hcnt,ih_eq]
    obtain ⟨k,hk⟩ := hM_even
    have hpos : 2 ≤ M.length := by omega
    omega
lemma card_PDart_eq_two_mul {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) :
 Fintype.card (PDart H) = 2 * H.edgeFinset.card := by
 have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (PDart H)))
  (t := H.edgeFinset) (f := fun d : PDart H => s(d.1.1,d.1.2))
  (fun d _ => SimpleGraph.mem_edgeFinset.mpr d.2)
 rw [Finset.card_univ] at h
 rw [h]
 have hfib : ∀ e ∈ H.edgeFinset,
  (Finset.univ.filter fun d : PDart H => s(d.1.1,d.1.2) = e).card = 2 := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    have huv : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    have hset : (Finset.univ.filter fun d : PDart H => s(d.1.1,d.1.2) = s(u,v)) =
     {⟨(u,v),huv⟩,⟨(v,u),huv.symm⟩} := by
     ext d
     simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
      Finset.mem_singleton,Sym2.eq,Sym2.rel_iff',Prod.swap_prod_mk,Subtype.ext_iff,Prod.ext_iff]
    rw [hset,Finset.card_pair]
    intro heq;exact huv.ne (congrArg (fun x : PDart H => x.1.1) heq)
 rw [Finset.sum_congr rfl hfib,Finset.sum_const,smul_eq_mul,mul_comm]
theorem edge_bound_of_nc {m : ℕ} {H : SimpleGraph (Fin m)} (hm : 1 ≤ m)
 (hconn : H.Connected)
 (isT : PDart H → Bool) (hrev_isT : ∀ d,isT d.rev = isT d)
 (L : List (PDart H)) (hnd : L.Nodup) (hmem_all : ∀ d : PDart H,d ∈ L)
 (hsrc_next : ∀ x ∈ L,(nextOf L x).1.1 = if isT x then x.1.2 else x.1.1)
 (hT_len : (L.filter isT).length = 2 * (m - 1))
 (hnc : NonCrossing PDart.rev (L.filter fun d => !isT d))
 (hrot_trans : ∀ d1 d2 : PDart H,d1.1.1 = d2.1.1 →
  ∃ k : ℕ,(rotPerm L isT hnd (fun d _ => hmem_all d.rev) hrev_isT ^ k) ⟨d1,hmem_all d1⟩ = ⟨d2,hmem_all d2⟩) :
 H.edgeFinset.card ≤ 3 * m := by
 have hL_card : L.length = 2 * H.edgeFinset.card := by
  have : L.toFinset = Finset.univ := by ext d;simp [hmem_all d]
  rw [← List.toFinset_card_of_nodup hnd,this,Finset.card_univ,card_PDart_eq_two_mul]
 by_cases hm3 : m < 3
 · have h2 := card_PDart_eq_two_mul H
   have hle : Fintype.card (PDart H) ≤ Fintype.card (Fin m × Fin m) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
   rw [Fintype.card_prod,Fintype.card_fin] at hle
   interval_cases m<;>norm_num at hle<;>omega
 have hm_ge3 : 3 ≤ m := by omega
 have hT_ne : L.filter isT ≠ [] := by
  intro h;simp [h] at hT_len;omega
 have hrev_L : ∀ d ∈ L,d.rev ∈ L := fun d _ => hmem_all d.rev
 let φ := facePerm L isT hnd hrev_L hrev_isT
 let σ := rotPerm L isT hnd hrev_L hrev_isT
 have horb := orbitCount_face_of_nc isT hrev_isT L hnd hrev_L hsrc_next hT_ne hnc
 have hsrc_φ : ∀ d : {y // y ∈ L},(φ d).1.1.1 = d.1.1.2 := by
  intro d
  dsimp only [φ,facePerm,nextOfPerm,Equiv.trans_apply,Equiv.coe_fn_mk]
  have hfm : faceEnd isT d.1 ∈ L := by unfold faceEnd;split_ifs;exact d.2;exact hrev_L _ d.2
  rw [nextOf_fst_eq (hsrc_next (faceEnd isT d.1) hfm)]
  unfold faceEnd
  by_cases h : isT d.1 = true
  · simp [h]
  · rw [if_neg h,hrev_isT,if_neg h];rfl
 have hfib_ge3 : ∀ q : Quotient (orbitSetoid φ),
  3 ≤ (Finset.univ.filter fun x => Quotient.mk _ x = q).card := by
  intro q
  refine Quotient.inductionOn q fun d => ?_
  let S := Finset.univ.filter fun x => Quotient.mk (orbitSetoid φ) x = Quotient.mk _ d
  have hmem0 : d ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have hmem1 : φ d ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
   Quotient.sound (sameOrbit_symm φ ⟨1,by simp⟩)⟩
  have hmem2 : (φ ^ 2) d ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
   Quotient.sound (sameOrbit_symm φ ⟨2,by simp⟩)⟩
  have hne01 : d ≠ φ d := by
   intro h;have := congrArg (fun x : {y // y ∈ L} => x.1.1.1) h
   rw [hsrc_φ d] at this;exact d.1.2.ne this
  have hne12 : φ d ≠ (φ ^ 2) d := by
   intro h;have := congrArg (fun x : {y // y ∈ L} => x.1.1.1) h
   rw [show (φ ^ 2) d = φ (φ d) by rw [sq];rfl,hsrc_φ (φ d)] at this
   exact (φ d).1.2.ne this
  have hne02 : d ≠ (φ ^ 2) d := by
   intro h
   have h1 : (φ d).1.1.1 = d.1.1.2 := hsrc_φ d
   have h2 : (φ d).1.1.2 = d.1.1.1 := by
    rw [← hsrc_φ (φ d),show φ (φ d) = (φ ^ 2) d by rw [sq];rfl,← h]
   have hrev1 : (φ d).1 = d.1.rev := Subtype.ext (Prod.ext h1 h2)
   have hfix_r : σ ⟨d.1.rev,hrev_L d.1 d.2⟩ = ⟨d.1.rev,hrev_L d.1 d.2⟩ := by
    apply Subtype.ext
    rw [← facePerm_eq_rotPerm_rev L isT hnd hrev_L hrev_isT d,hrev1]
   have hfix_d : σ d = d := by
    apply Subtype.ext
    have hstep := facePerm_eq_rotPerm_rev L isT hnd hrev_L hrev_isT (φ d)
    have h2d : (φ (φ d)).1 = d.1 := by rw [show φ (φ d) = (φ ^ 2) d by rw [sq];rfl,← h]
    have hr2 : (⟨(φ d).1.rev,hrev_L _ (φ d).2⟩ : {y // y ∈ L}) = d := by
     apply Subtype.ext;dsimp only;rw [hrev1,PDart.rev_rev]
    rw [hr2] at hstep;exact hstep.symm.trans h2d
   have honly : ∀ a b : Fin m,H.Adj a b → (a = d.1.1.1 ∨ a = d.1.1.2) → b = d.1.1.1 ∨ b = d.1.1.2 := by
    intro a b hab ha
    rcases ha with rfl | rfl
    · obtain ⟨k,hk⟩ := hrot_trans d.1 ⟨(d.1.1.1,b),hab⟩ rfl
      have hpow : ∀ j : ℕ,(σ ^ j) d = d := by
       intro j;induction j with
       | zero => rfl
       | succ j ih => rw [pow_succ',Equiv.Perm.mul_apply,ih,hfix_d]
      rw [hpow k] at hk
      exact Or.inr (congrArg (fun x : {y // y ∈ L} => x.1.1.2) hk).symm
    · obtain ⟨k,hk⟩ := hrot_trans d.1.rev ⟨(d.1.1.2,b),hab⟩ rfl
      have hpow : ∀ j : ℕ,(σ ^ j) ⟨d.1.rev,hrev_L d.1 d.2⟩ = ⟨d.1.rev,hrev_L d.1 d.2⟩ := by
       intro j;induction j with
       | zero => rfl
       | succ j ih => rw [pow_succ',Equiv.Perm.mul_apply,ih,hfix_r]
      rw [hpow k] at hk
      exact Or.inl (congrArg (fun x : {y // y ∈ L} => x.1.1.2) hk).symm
   have hpair_lt : ({d.1.1.1,d.1.1.2} : Finset (Fin m)).card < (Finset.univ : Finset (Fin m)).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt (Finset.card_le_two) (by omega)
   obtain ⟨w,_,hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hpair_lt
   have hnot : w ≠ d.1.1.1 ∧ w ≠ d.1.1.2 := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hw;exact hw
   have hreach : ∀ {x y : Fin m},H.Walk x y → (x = d.1.1.1 ∨ x = d.1.1.2) → y = d.1.1.1 ∨ y = d.1.1.2 := by
    intro x y p hx;induction p with
    | nil => exact hx
    | cons hadj _ ih => exact ih (honly _ _ hadj hx)
   obtain ⟨p⟩ := hconn.preconnected d.1.1.1 w
   rcases hreach p (Or.inl rfl) with rfl | rfl<;>[exact hnot.1 rfl;exact hnot.2 rfl]
  have hsub3 : ({d,φ d,(φ ^ 2) d} : Finset {y // y ∈ L}) ⊆ S := by
   intro y hy;simp only [Finset.mem_insert,Finset.mem_singleton] at hy
   rcases hy with rfl | rfl | rfl<;>assumption
  have hcard3 : ({d,φ d,(φ ^ 2) d} : Finset {y // y ∈ L}).card = 3 := by
   rw [Finset.card_insert_of_notMem (by simp [hne01,hne02]),
    Finset.card_insert_of_notMem (by simp [hne12]),Finset.card_singleton]
  exact hcard3 ▸ Finset.card_le_card hsub3
 have hsum := card_eq_sum_orbit_sizes φ
 have h3le : 3 * orbitCount φ ≤ L.length := by
  calc 3 * orbitCount φ
      = 3 * (Finset.univ : Finset (Quotient (orbitSetoid φ))).card := by
         unfold orbitCount;rw [Nat.card_eq_fintype_card,Finset.card_univ]
    _ = ∑ _q : Quotient (orbitSetoid φ),3 := by
       rw [Finset.sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ q : Quotient (orbitSetoid φ),(Finset.univ.filter fun x => Quotient.mk _ x = q).card :=
       Finset.sum_le_sum fun q _ => hfib_ge3 q
    _ = Fintype.card {y // y ∈ L} := hsum.symm
    _ = L.length := by rw [Fintype.card_of_subtype L.toFinset (by simp),List.toFinset_card_of_nodup hnd]
 have hM_len : (L.filter fun d => !isT d).length = L.length - 2 * (m - 1) := by
  have hpart : ∀ ls : List (PDart H),(ls.filter isT).length + (ls.filter fun d => !isT d).length = ls.length := by
   intro ls;induction ls with
   | nil => simp
   | cons a ar ih =>
     cases h : isT a<;>simp [h]<;>omega
  have := hpart L
  omega
 have hM_even := even_length_of_fpf_invol hnc
 obtain ⟨k,hk⟩ := hM_even
 have hdiv : (L.filter fun d => !isT d).length / 2 = k := by omega
 have horb' : orbitCount φ = 1 + k := by convert horb.trans (by rw [hdiv])
 rw [horb'] at h3le
 omega
def runChords (xs : List (Bool × ℕ)) (st : List ℕ) (acc : List (ℕ × ℕ)) :
 List ℕ × List (ℕ × ℕ) :=
 match xs with
 | [] => (st,acc)
 | (false,u) :: rest => runChords rest (u :: st) acc
 | (true,v) :: rest => runChords rest st.tail ((st.headD 0,v) :: acc)
lemma runChords_append (xs ys : List (Bool × ℕ)) (st : List ℕ) (acc : List (ℕ × ℕ)) :
 runChords (xs ++ ys) st acc =
  runChords ys (runChords xs st acc).1 (runChords xs st acc).2 := by
 induction xs generalizing st acc with
 | nil => rfl
 | cons x rest ih =>
   cases x with
   | mk b u => cases b<;>exact ih _ _
lemma runChords_acc (xs : List (Bool × ℕ)) (st : List ℕ) (acc : List (ℕ × ℕ)) :
 runChords xs st acc =
  ((runChords xs st []).1,(runChords xs st []).2 ++ acc) := by
 induction xs generalizing st acc with
 | nil => simp [runChords]
 | cons x rest ih =>
   cases x with
   | mk b u =>
     cases b
     · exact ih _ _
     · dsimp only [runChords]
       rw [ih st.tail ((st.headD 0,u) :: acc),ih st.tail [(st.headD 0,u)]]
       simp [List.append_assoc]
lemma runChords_acc_eq_mem (xs : List (Bool × ℕ)) (st : List ℕ) (acc1 acc2 : List (ℕ × ℕ))
 (hmem : ∀ p,p ∈ acc1 ↔ p ∈ acc2) :
 (runChords xs st acc1).1 = (runChords xs st acc2).1 ∧
 ∀ p,p ∈ (runChords xs st acc1).2 ↔ p ∈ (runChords xs st acc2).2 := by
 rw [runChords_acc xs st acc1,runChords_acc xs st acc2]
 exact ⟨rfl,fun p => by simp [List.mem_append,hmem p]⟩
theorem nonCrossing_stack_correct {V : Type} [DecidableEq V] {G : SimpleGraph V}
 (L : List (PDart G)) (hnc : NonCrossing PDart.rev L) (num : V → ℕ)
 (st : List ℕ) (acc : List (ℕ × ℕ)) :
 let xs : List (Bool × ℕ) :=
  L.mapIdx fun i d => (decide (L.idxOf d.rev < i),num d.1.1)
 let res := runChords xs st acc
 res.1 = st ∧
 (∀ p ∈ res.2,p ∈ acc ∨ ∃ d ∈ L,p = (num d.1.1,num d.1.2) ∨ p = (num d.1.2,num d.1.1)) ∧
 (∀ p ∈ acc,p ∈ res.2) ∧
 (∀ d ∈ L,(num d.1.1,num d.1.2) ∈ res.2 ∨ (num d.1.2,num d.1.1) ∈ res.2) := by
 induction hn : L.length using Nat.strong_induction_on generalizing L st acc with
 | _ len ih =>
   by_cases hne : L = []
   · subst hne;simp [runChords]
   obtain ⟨i,hi,hmatch⟩ := nonCrossing_exists_adj hnc hne
   let L' := L.take i ++ L.drop (i + 2)
   have hlen_lt : L'.length < len := by
    rw [← hn];simp [L',List.length_append,List.length_take,List.length_drop];omega
   have hnc' := nonCrossing_erasePair hnc hi hmatch
   let mkTag (M : List (PDart G)) : List (Bool × ℕ) :=
    M.mapIdx fun k d => (decide (M.idxOf d.rev < k),num d.1.1)
   have hrev_i : L[i].rev = L[i + 1] := hmatch.symm
   have hrev_i1 : L[i + 1].rev = L[i] := by rw [hmatch,PDart.rev_rev]
   have htag_i : decide (L.idxOf L[i].rev < i) = false := by
    rw [hrev_i,List.Nodup.idxOf_getElem hnc.1 (i + 1) hi];simp
   have htag_i1 : decide (L.idxOf L[i + 1].rev < i + 1) = true := by
    rw [hrev_i1,List.Nodup.idxOf_getElem hnc.1 i (by omega)];simp
   have hidx_cmp : ∀ (k : ℕ) (hk : k < L'.length),
    decide (L'.idxOf L'[k].rev < k) =
    decide (L.idxOf (L[if k < i then k else k + 2]'(by
     have hlen' : L'.length = L.length - 2 := by
      simp [L',List.length_append,List.length_take,List.length_drop];omega
     split_ifs<;>omega)).rev < (if k < i then k else k + 2)) := by
    intro k hk
    have hlen' : L'.length = L.length - 2 := by
     simp [L',List.length_append,List.length_take,List.length_drop];omega
    have hget' : ∀ m (hm : m < L'.length),
     L'[m] = L[if m < i then m else m + 2]'(by split_ifs<;>omega) := by
     intro m hm
     by_cases hmi : m < i
     · simp only [if_pos hmi]
       rw [List.getElem_append_left (by simp [List.length_take];omega),List.getElem_take]
     · simp only [if_neg hmi]
       rw [List.getElem_append_right (by simp [List.length_take];omega),List.getElem_drop]
       congr 1;simp [List.length_take];omega
    set a := if k < i then k else k + 2
    have ha : a < L.length := by dsimp [a];split_ifs<;>omega
    set m := L'.idxOf L'[k].rev
    have hm : m < L'.length := List.idxOf_lt_length_of_mem (hnc'.2.1 _ (List.getElem_mem hk))
    have hlm : L'[m] = L'[k].rev := List.getElem_idxOf hm
    set b := if m < i then m else m + 2
    have hb : b < L.length := by dsimp [b];split_ifs<;>omega
    have heq_rev : L[b] = L[a].rev := by
     rw [hget' m hm,hget' k hk] at hlm;exact hlm
    have hb_idx : L.idxOf L[a].rev = b := by
     rw [← heq_rev,List.Nodup.idxOf_getElem hnc.1 b hb]
    rw [hb_idx];simp only [decide_eq_decide];dsimp [a,b];split_ifs<;>omega
   have hrun_eq :
    (runChords (mkTag L) st acc).1 =
     (runChords (mkTag L') st ((num L[i].1.1,num L[i].1.2) :: acc)).1 ∧
    ∀ p,p ∈ (runChords (mkTag L) st acc).2 ↔
     p ∈ (runChords (mkTag L') st ((num L[i].1.1,num L[i].1.2) :: acc)).2 := by
    have hmk_split : mkTag L =
     (mkTag L').take i ++ [(false,num L[i].1.1),(true,num L[i + 1].1.1)] ++
     (mkTag L').drop i := by
     apply List.ext_getElem
     · simp [mkTag,L',List.length_append,List.length_take,List.length_drop];omega
     · intro k hk1 hk2
       simp only [mkTag,List.getElem_mapIdx]
       have hlen' : L'.length = L.length - 2 := by
        simp [L',List.length_append,List.length_take,List.length_drop];omega
       have htk_len : ((mkTag L').take i).length = i := by
        rw [List.length_take];simp only [mkTag,List.length_mapIdx];omega
       by_cases hki : k < i
       · rw [List.getElem_append_left (by rw [List.length_append,htk_len];omega),
          List.getElem_append_left (by rw [htk_len];omega),List.getElem_take]
         simp only [List.getElem_mapIdx]
         have hkl' : k < L'.length := by omega
         have hlk : L'[k] = L[k] := by
          rw [List.getElem_append_left (by simp [List.length_take];omega),List.getElem_take]
         have htag := hidx_cmp k hkl'
         simp only [if_pos hki] at htag
         exact Prod.ext htag.symm (by rw [hlk])
       · by_cases hke1 : k = i
         · subst hke1
           rw [List.getElem_append_left (by rw [List.length_append,htk_len];simp),
            List.getElem_append_right (by rw [htk_len])]
           have hget0 : ∀ (idx : ℕ) (hidx : idx < 2),idx = 0 →
            [(false,num L[k].1.1),(true,num L[k + 1].1.1)][idx]'hidx = (false,num L[k].1.1) := by
            rintro _ _ rfl;rfl
           rw [hget0 _ _ (by rw [htk_len];omega)]
           exact Prod.ext htag_i rfl
         · by_cases hke2 : k = i + 1
           · subst hke2
             rw [List.getElem_append_left (by rw [List.length_append,htk_len];simp),
              List.getElem_append_right (by rw [htk_len];omega)]
             have hget1 : ∀ (idx : ℕ) (hidx : idx < 2),idx = 1 →
              [(false,num L[i].1.1),(true,num L[i + 1].1.1)][idx]'hidx = (true,num L[i + 1].1.1) := by
              rintro _ _ rfl;rfl
             rw [hget1 _ _ (by rw [htk_len];omega)]
             exact Prod.ext htag_i1 rfl
           · rw [List.getElem_append_right (by rw [List.length_append,htk_len];simp;omega),
              List.getElem_drop]
             have hlen_l : ((mkTag L').take i ++ [(false,num L[i].1.1),(true,num L[i + 1].1.1)]).length = i + 2 := by
              rw [List.length_append,htk_len];simp
             have hidx_eq : i + (k - ((mkTag L').take i ++ [(false,num L[i].1.1),(true,num L[i + 1].1.1)]).length) = k - 2 := by
              rw [hlen_l];omega
             simp only [hidx_eq,mkTag,List.getElem_mapIdx]
             have hk_lt : k < L.length := by
              simp only [mkTag,List.length_mapIdx] at hk1;exact hk1
             have hkl' : k - 2 < L'.length := by omega
             have hlk : L'[k - 2] = L[k] := by
              rw [List.getElem_append_right (by simp [List.length_take];omega),List.getElem_drop]
              congr 1;simp [List.length_take];omega
             have htag := hidx_cmp (k - 2) hkl'
             have hnot : ¬ (k - 2 < i) := by omega
             simp only [if_neg hnot,show k - 2 + 2 = k by omega] at htag
             exact Prod.ext htag.symm (by rw [hlk])
    have hmid : runChords ([(false,num L[i].1.1),(true,num L[i + 1].1.1)])
     (runChords ((mkTag L').take i) st acc).1
     (runChords ((mkTag L').take i) st acc).2 =
     ((runChords ((mkTag L').take i) st acc).1,
      (num L[i].1.1,num L[i].1.2) :: (runChords ((mkTag L').take i) st acc).2) := by
     simp [runChords,hmatch,PDart.rev]
    rw [hmk_split,runChords_append,runChords_append,hmid]
    have hacc1 := runChords_acc_eq_mem ((mkTag L').drop i)
     (runChords ((mkTag L').take i) st acc).1
     ((num L[i].1.1,num L[i].1.2) :: (runChords ((mkTag L').take i) st acc).2)
     ((runChords ((mkTag L').take i) st ((num L[i].1.1,num L[i].1.2) :: acc)).2)
     (fun p => by
      rw [runChords_acc ((mkTag L').take i) st acc,
       runChords_acc ((mkTag L').take i) st ((num L[i].1.1,num L[i].1.2) :: acc)]
      rw [List.mem_cons,List.mem_append,List.mem_append,List.mem_cons]
      tauto)
    have hst_eq : (runChords ((mkTag L').take i) st acc).1 =
     (runChords ((mkTag L').take i) st ((num L[i].1.1,num L[i].1.2) :: acc)).1 := by
     rw [runChords_acc ((mkTag L').take i) st acc,
      runChords_acc ((mkTag L').take i) st ((num L[i].1.1,num L[i].1.2) :: acc)]
    have hsplit_rc : runChords (mkTag L') st ((num L[i].1.1,num L[i].1.2) :: acc) =
     runChords ((mkTag L').drop i)
      (runChords ((mkTag L').take i) st ((num L[i].1.1,num L[i].1.2) :: acc)).1
      (runChords ((mkTag L').take i) st ((num L[i].1.1,num L[i].1.2) :: acc)).2 := by
     have h := runChords_append ((mkTag L').take i) ((mkTag L').drop i) st
      ((num L[i].1.1,num L[i].1.2) :: acc)
     rwa [List.take_append_drop] at h
    rw [hsplit_rc,← hst_eq]
    exact hacc1
   obtain ⟨ih1,ih2,ih3,ih4⟩ := ih L'.length hlen_lt L' hnc' st
    ((num L[i].1.1,num L[i].1.2) :: acc) rfl
   have hmem_L : ∀ x ∈ L,x = L[i] ∨ x = L[i + 1] ∨ x ∈ L' := by
    intro x hx
    by_cases h1 : x = L[i];· exact Or.inl h1
    by_cases h2 : x = L[i + 1];· exact Or.inr (Or.inl h2)
    refine Or.inr (Or.inr ?_)
    rw [List.mem_iff_getElem] at hx;obtain ⟨m,hm,rfl⟩ := hx
    have hm1 : m ≠ i := fun h => h1 (by simp [h])
    have hm2 : m ≠ i + 1 := fun h => h2 (by simp [h])
    have hlen' : L'.length = L.length - 2 := by
     simp [L',List.length_append,List.length_take,List.length_drop];omega
    by_cases hmi : m < i
    · have : L'[m]'(by omega) = L[m] := by
       rw [List.getElem_append_left (by simp [List.length_take];omega),List.getElem_take]
      rw [← this];exact List.getElem_mem _
    · have : L'[m - 2]'(by omega) = L[m] := by
       rw [List.getElem_append_right (by simp [List.length_take];omega),List.getElem_drop]
       congr 1;simp [List.length_take];omega
      rw [← this];exact List.getElem_mem _
   have hmem_sub : ∀ x ∈ L',x ∈ L := fun x hx => by
    rcases List.mem_append.mp hx with h | h<;>[exact List.mem_of_mem_take h;exact List.mem_of_mem_drop h]
   refine ⟨hrun_eq.1.trans ih1,?_,?_,?_⟩
   · intro p hp
     rcases ih2 p ((hrun_eq.2 p).mp hp) with h | ⟨d,hd,hpd⟩
     · rcases List.mem_cons.mp h with rfl | ha
       · exact Or.inr ⟨L[i],List.getElem_mem (by omega),Or.inl rfl⟩
       · exact Or.inl ha
     · exact Or.inr ⟨d,hmem_sub d hd,hpd⟩
   · intro p hp;exact (hrun_eq.2 p).mpr (ih3 p (List.mem_cons_of_mem _ hp))
   · intro d hd
     rcases hmem_L d hd with rfl | rfl | hd'
     · exact Or.inl ((hrun_eq.2 _).mpr (ih3 _ (List.mem_cons_self ..)))
     · refine Or.inr ((hrun_eq.2 _).mpr (ih3 _ ?_))
       rw [hmatch];simp only [PDart.rev]
       exact List.mem_cons_self (a := (num L[i].1.1,num L[i].1.2)) (l := acc)
     · rcases ih4 d hd' with h | h<;>[exact Or.inl ((hrun_eq.2 _).mpr h);exact Or.inr ((hrun_eq.2 _).mpr h)]
end OPGUps.Enc
namespace OPGUps.Enc
open SimpleGraph
open scoped Classical
lemma nonCrossing_rotate_one {α : Type} [DecidableEq α] {rev : α → α} {L : List α}
 (hnc : NonCrossing rev L) : NonCrossing rev (L.rotate 1) := by
 cases L with
 | nil => simpa using hnc
 | cons a xs =>
   have hrot : (a :: xs).rotate 1 = xs ++ [a] := by simp [List.rotate_cons_succ]
   rw [hrot]
   have hmem : ∀ x,x ∈ xs ++ [a] ↔ x ∈ a :: xs := fun x => by simp [or_comm]
   have hlen : (xs ++ [a]).length = (a :: xs).length := by simp
   refine ⟨?_,?_,?_,?_,?_⟩
   · have hnd := hnc.1
     rw [List.nodup_cons] at hnd
     exact List.nodup_append.mpr ⟨hnd.2,List.nodup_singleton a,fun x hx y hy heq => by
      rw [List.mem_singleton.mp hy] at heq;exact hnd.1 (heq ▸ hx)⟩
   · intro x hx;exact (hmem _).mpr (hnc.2.1 x ((hmem x).mp hx))
   · intro x hx;exact hnc.2.2.1 x ((hmem x).mp hx)
   · intro x hx;exact hnc.2.2.2.1 x ((hmem x).mp hx)
   · intro i j k l hi hj hk hl hij hjk hkl hbad
     have hget : ∀ m (hm : m < xs.length),(xs ++ [a])[m]'(by simp;omega) = (a :: xs)[m + 1]'(by simp;omega) := by
      intro m hm;simp [List.getElem_append_left hm]
     by_cases hlast : l < xs.length
     · rw [hget i (by omega),hget j (by omega),hget k (by omega),hget l hlast] at hbad
       exact hnc.2.2.2.2 (i + 1) (j + 1) (k + 1) (l + 1) (by simp;omega) (by simp;omega)
        (by simp;omega) (by simp;omega) (by omega) (by omega) (by omega) hbad
     · have hle : l = xs.length := by simp at hl;omega
       subst hle
       have hgl : (xs ++ [a])[xs.length]'hl = a := by simp
       rw [hget i (by omega),hget j (by omega),hget k (by omega),hgl] at hbad
       have h0 : (a :: xs)[0]'(by simp) = a := rfl
       have hrev0 : (a :: xs)[j + 1]'(by simp;omega) = rev ((a :: xs)[0]'(by simp)) := by
        have := congrArg rev hbad.2
        rw [hnc.2.2.1 _ (by rw [← hget j (by omega)];exact (hmem _).mp (List.getElem_mem _))] at this
        simpa [h0] using this.symm
       exact hnc.2.2.2.2 0 (i + 1) (j + 1) (k + 1) (by simp) (by simp;omega)
        (by simp;omega) (by simp;omega) (by omega) (by omega) (by omega) ⟨hrev0,hbad.1⟩
lemma nonCrossing_rotate {α : Type} [DecidableEq α] {rev : α → α} {L : List α}
 (hnc : NonCrossing rev L) (k : ℕ) : NonCrossing rev (L.rotate k) := by
 induction k generalizing L with
 | zero => simpa using hnc
 | succ k ih =>
   rw [show k + 1 = 1 + k by omega,← List.rotate_rotate]
   exact ih (nonCrossing_rotate_one hnc)
lemma filter_rotate_exists {α : Type} (p : α → Bool) (L : List α) (k : ℕ) :
 ∃ r : ℕ,(L.rotate k).filter p = (L.filter p).rotate r := by
 induction k generalizing L with
 | zero => exact ⟨0,by simp⟩
 | succ k ih =>
   cases L with
   | nil => exact ⟨0,by simp⟩
   | cons a xs =>
     rw [show k + 1 = 1 + k by omega,← List.rotate_rotate,List.rotate_cons_succ,List.rotate_zero]
     obtain ⟨r,hr⟩ := ih (xs ++ [a])
     rw [hr]
     by_cases hp : p a = true
     · refine ⟨1 + r,?_⟩
       rw [← List.rotate_rotate]
       congr 1
       simp [hp,List.rotate_cons_succ]
     · refine ⟨r,?_⟩
       have hf : p a = false := Bool.eq_false_iff.mpr hp
       simp [hf]
lemma nextOf_rotate_one {α : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup) (x : α) :
 nextOf (L.rotate 1) x = nextOf L x := by
 cases L with
 | nil => simp [nextOf]
 | cons a xs =>
   have hrot : (a :: xs).rotate 1 = xs ++ [a] := by simp [List.rotate_cons_succ]
   rw [hrot]
   have hnd' : (xs ++ [a]).Nodup := by
    have := List.nodup_cons.mp hnd
    exact List.nodup_append.mpr ⟨this.2,List.nodup_singleton a,fun u hu v hv h => by
     rw [List.mem_singleton.mp hv] at h;exact this.1 (h ▸ hu)⟩
   have hmem : x ∈ xs ++ [a] ↔ x ∈ a :: xs := by simp [or_comm]
   by_cases hx : x ∈ a :: xs
   · unfold nextOf
     rw [dif_pos (hmem.mpr hx),dif_pos hx]
     have hpos : 0 < (a :: xs).length := by simp
     have hpos' : 0 < (xs ++ [a]).length := by simp
     rcases List.mem_cons.mp hx with rfl | hxs
     · have hi1 : (xs ++ [x]).idxOf x = xs.length := by
        have := List.Nodup.idxOf_getElem hnd' xs.length (by simp)
        simpa using this
       have hi2 : (x :: xs).idxOf x = 0 := List.idxOf_cons_self ..
       simp only [hi1,hi2,List.length_append,List.length_cons]
       cases xs with
       | nil => simp
       | cons b bs => simp
     · have hi_xs : xs.idxOf x < xs.length := List.idxOf_lt_length_of_mem hxs
       have hxa : x ≠ a := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hxs)
       have hi1 : (xs ++ [a]).idxOf x = xs.idxOf x := by
        have := List.Nodup.idxOf_getElem hnd' (xs.idxOf x) (by simp;omega)
        rw [List.getElem_append_left hi_xs,List.getElem_idxOf hi_xs] at this
        exact this
       have hi2 : (a :: xs).idxOf x = xs.idxOf x + 1 := List.idxOf_cons_ne _ hxa.symm
       simp only [hi1,hi2,List.length_append,List.length_cons,List.length_nil,zero_add]
       by_cases hlast : xs.idxOf x + 1 < xs.length
       · have hm1 : (xs.idxOf x + 1) % (xs.length + 1) = xs.idxOf x + 1 := Nat.mod_eq_of_lt (by omega)
         have hm2 : (xs.idxOf x + 1 + 1) % (xs.length + 1) = xs.idxOf x + 2 := Nat.mod_eq_of_lt (by omega)
         simp only [hm1,hm2,List.getElem_append_left hlast,List.getElem_cons_succ]
       · have heq : xs.idxOf x + 1 = xs.length := by omega
         have hm1 : (xs.idxOf x + 1) % (xs.length + 1) = xs.length := by rw [heq,Nat.mod_eq_of_lt (by omega)]
         have hm2 : (xs.idxOf x + 1 + 1) % (xs.length + 1) = 0 := by rw [heq,Nat.mod_self]
         simp only [hm1,hm2,List.getElem_append_right (le_refl xs.length),Nat.sub_self,
          List.getElem_cons_zero]
   · unfold nextOf;rw [dif_neg (fun h => hx (hmem.mp h)),dif_neg hx]
lemma nextOf_rotate {α : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup) (k : ℕ) (x : α) :
 nextOf (L.rotate k) x = nextOf L x := by
 induction k generalizing L with
 | zero => simp
 | succ k ih =>
   rw [show k + 1 = 1 + k by omega,← List.rotate_rotate]
   have hnd1 : (L.rotate 1).Nodup := List.nodup_rotate.mpr hnd
   exact (ih (L.rotate 1) hnd1).trans (nextOf_rotate_one L hnd x)
def treeStep (st : ℕ × List ℕ × List (ℕ × ℕ)) (tok : Fin 6) : ℕ × List ℕ × List (ℕ × ℕ) :=
 match tok.val with
 | 0 => (st.1 + 1,st.1 :: st.2.1,(st.2.1.headD 0,st.1) :: st.2.2)
 | 1 => (st.1,st.2.1.tail,st.2.2)
 | _ => st
lemma treeStep_acc (xs : List (Fin 6)) (nv : ℕ) (vs : List ℕ) (acc : List (ℕ × ℕ)) :
 let res := xs.foldl treeStep (nv,vs,acc)
 let res0 := xs.foldl treeStep (nv,vs,[])
 res.1 = res0.1 ∧ res.2.1 = res0.2.1 ∧ res.2.2 = res0.2.2 ++ acc := by
 induction xs generalizing nv vs acc with
 | nil => simp
 | cons x rest ih =>
   dsimp only [List.foldl_cons]
   have hstep : ∃ (nv' : ℕ) (vs' : List ℕ) (ne : List (ℕ × ℕ)),
    treeStep (nv,vs,acc) x = (nv',vs',ne ++ acc) ∧
    treeStep (nv,vs,[]) x = (nv',vs',ne) := by
    unfold treeStep
    match h : x.val with
    | 0 => exact ⟨nv + 1,nv :: vs,[(vs.headD 0,nv)],by simp,by simp⟩
    | 1 => exact ⟨nv,vs.tail,[],by simp,by simp⟩
    | _ + 2 => exact ⟨nv,vs,[],by simp,by simp⟩
   obtain ⟨nv',vs',ne,h1,h2⟩ := hstep
   rw [h1,h2]
   obtain ⟨a1,a2,a3⟩ := ih nv' vs' (ne ++ acc)
   obtain ⟨b1,b2,b3⟩ := ih nv' vs' ne
   exact ⟨a1.trans b1.symm,a2.trans b2.symm,by rw [a3,b3,List.append_assoc]⟩
lemma foldl_decodeStep_split {α : Type}
 (L : List α) (isT : α → Bool) (isClose : α → Bool) (src : α → ℕ) (tokT : α → Fin 6)
 (htokT : ∀ a ∈ L,isT a = true → tokT a = 0 ∨ tokT a = 1)
 (t0 : ℕ × List ℕ × List (ℕ × ℕ)) (c0 : List ℕ) (e0 : List (ℕ × ℕ))
 (hsrc : ∀ (P Q : List α) (a : α),L = P ++ a :: Q → isT a = false →
  (((P.filter isT).map tokT).foldl treeStep t0).2.1.headD 0 = src a) :
 let tokOf (a : α) : Fin 6 := if isT a then tokT a else if isClose a then 3 else 2
 let res := (L.map tokOf).foldl decodeStep (t0.1,t0.2.1,c0,e0)
 let tres0 := ((L.filter isT).map tokT).foldl treeStep (t0.1,t0.2.1,[])
 let cres := runChords ((L.filter fun a => !isT a).map fun a => (isClose a,src a)) c0 []
 res.1 = tres0.1 ∧ res.2.1 = tres0.2.1 ∧ res.2.2.1 = cres.1 ∧
 (∀ p,p ∈ res.2.2.2 ↔ p ∈ e0 ∨ p ∈ tres0.2.2 ∨ p ∈ cres.2) := by
 induction L generalizing t0 c0 e0 with
 | nil =>
   simp [runChords]
 | cons a rest ih =>
   intro tokOf
   by_cases ha : isT a = true
   · have hta := htokT a (List.mem_cons_self ..) ha
     have hsrc' : ∀ (P Q : List α) (b : α),rest = P ++ b :: Q → isT b = false →
      (((P.filter isT).map tokT).foldl treeStep (treeStep t0 (tokT a))).2.1.headD 0 = src b := by
      intro P Q b hrest hb
      have := hsrc (a :: P) Q b (by simp [hrest]) hb
      simpa [ha] using this
     have hstep : ∃ (ne : List (ℕ × ℕ)),
      decodeStep (t0.1,t0.2.1,c0,e0) (tokT a) =
       ((treeStep t0 (tokT a)).1,(treeStep t0 (tokT a)).2.1,c0,ne ++ e0) ∧
      treeStep (t0.1,t0.2.1,[]) (tokT a) =
       ((treeStep t0 (tokT a)).1,(treeStep t0 (tokT a)).2.1,ne) := by
      rcases hta with h0 | h1
      · rw [h0];exact ⟨[(t0.2.1.headD 0,t0.1)],by simp [decodeStep,treeStep],by simp [treeStep]⟩
      · rw [h1];exact ⟨[],by simp [decodeStep,treeStep],by simp [treeStep]⟩
     obtain ⟨ne,hdec,htr0⟩ := hstep
     have hrest_res := ih (fun x hx => htokT x (List.mem_cons_of_mem _ hx))
      (treeStep t0 (tokT a)) c0 (ne ++ e0) hsrc'
     dsimp only [tokOf]
     rw [List.map_cons,List.foldl_cons,if_pos ha,hdec]
     have hfn : (a :: rest).filter (fun b => !isT b) = rest.filter (fun b => !isT b) :=
      List.filter_cons_of_neg (by simp [ha])
     simp only [List.filter_cons_of_pos ha,hfn,List.map_cons,List.foldl_cons,htr0]
     obtain ⟨r1,r2,r3,r4⟩ := hrest_res
     obtain ⟨ta1,ta2,ta3⟩ := treeStep_acc ((rest.filter isT).map tokT)
      (treeStep t0 (tokT a)).1 (treeStep t0 (tokT a)).2.1 ne
     refine ⟨r1.trans ta1.symm,r2.trans ta2.symm,r3,fun p => ?_⟩
     rw [r4 p,ta3]
     simp only [List.mem_append]
     tauto
   · have hf : isT a = false := Bool.eq_false_iff.mpr ha
     have hhd : t0.2.1.headD 0 = src a := by simpa using hsrc [] rest a rfl hf
     have hsrc' : ∀ (P Q : List α) (b : α),rest = P ++ b :: Q → isT b = false →
      (((P.filter isT).map tokT).foldl treeStep t0).2.1.headD 0 = src b := by
      intro P Q b hrest hb
      have := hsrc (a :: P) Q b (by simp [hrest]) hb
      simpa [hf] using this
     dsimp only [tokOf]
     rw [List.map_cons,List.foldl_cons,if_neg ha]
     have hft : (a :: rest).filter (fun b => !isT b) = a :: rest.filter (fun b => !isT b) :=
      List.filter_cons_of_pos (by simp [hf])
     simp only [List.filter_cons_of_neg ha,hft,List.map_cons]
     cases hcl : isClose a
     · simp only [Bool.false_eq_true,↓reduceIte,runChords]
       have hdec : decodeStep (t0.1,t0.2.1,c0,e0) 2 = (t0.1,t0.2.1,src a :: c0,e0) := by
        unfold decodeStep;dsimp only;rw [hhd];rfl
       rw [hdec]
       exact ih (fun x hx => htokT x (List.mem_cons_of_mem _ hx)) t0 (src a :: c0) e0 hsrc'
     · simp only [↓reduceIte,runChords]
       have hdec : decodeStep (t0.1,t0.2.1,c0,e0) 3 =
        (t0.1,t0.2.1,c0.tail,(c0.headD 0,src a) :: e0) := by
        unfold decodeStep;dsimp only;rw [hhd];rfl
       rw [hdec]
       have hrest_res := ih (fun x hx => htokT x (List.mem_cons_of_mem _ hx))
        t0 c0.tail ((c0.headD 0,src a) :: e0) hsrc'
       obtain ⟨r1,r2,r3,r4⟩ := hrest_res
       refine ⟨r1,r2,r3.trans (congrArg Prod.fst (runChords_acc
        ((rest.filter fun a => !isT a).map fun a => (isClose a,src a))
        c0.tail [(c0.headD 0,src a)])).symm,fun p => ?_⟩
       rw [r4 p,runChords_acc ((rest.filter fun a => !isT a).map fun a => (isClose a,src a))
        c0.tail [(c0.headD 0,src a)]]
       simp only [List.mem_cons,List.mem_append]
       tauto
def vertsOf {V : Type} [DecidableEq V] {H : SimpleGraph V} (P : List (PDart H)) : Finset V :=
 (P.flatMap fun d => [d.1.1,d.1.2]).toFinset
lemma edges_eqRec {V : Type} {T : SimpleGraph V} {a b c : V} (h : b = c) (w : T.Walk a b) :
 (h ▸ w).edges = w.edges := by
 subst h;rfl
lemma walk_of_dartList {V : Type} {H T : SimpleGraph V}
 (P : List (PDart H)) (hsubT : ∀ d ∈ P,T.Adj d.1.1 d.1.2)
 (hchain : ∀ i (hi : i + 1 < P.length),(P[i + 1]'hi).1.1 = (P[i]'(by omega)).1.2)
 (u : V) (hhead : ∀ (hne : P ≠ []),(P[0]'(List.length_pos_iff.mpr hne)).1.1 = u)
 (k : ℕ) (hk : k ≤ P.length) :
 ∃ p : T.Walk u (if h : k = 0 then u else (P[k - 1]'(by omega)).1.2),
  ∀ e ∈ p.edges,∃ d ∈ P.take k,e = s(d.1.1,d.1.2) := by
 induction k with
 | zero => exact ⟨.nil,by simp⟩
 | succ k ih =>
   obtain ⟨p,hp⟩ := ih (by omega)
   have hk_lt : k < P.length := by omega
   have hprev : (if h : k = 0 then u else (P[k - 1]'(by omega)).1.2) = (P[k]'hk_lt).1.1 := by
    split_ifs with h0
    · subst h0;exact (hhead (List.ne_nil_of_length_pos (by omega))).symm
    · have hk1 : k - 1 + 1 = k := by omega
      have := (hchain (k - 1) (by omega)).symm
      simpa only [hk1] using this
   have hadj : T.Adj (P[k]'hk_lt).1.1 (P[k]'hk_lt).1.2 := hsubT (P[k]'hk_lt) (List.getElem_mem hk_lt)
   let p' : T.Walk u (P[k]'hk_lt).1.2 := (p.copy rfl hprev).concat hadj
   refine ⟨p',fun e he => ?_⟩
   have he' : e ∈ (p.copy rfl hprev).edges ++ [s((P[k]'hk_lt).1.1,(P[k]'hk_lt).1.2)] := by
    rw [← List.concat_eq_append,← SimpleGraph.Walk.edges_concat (p.copy rfl hprev) hadj];exact he
   rw [SimpleGraph.Walk.edges_copy,List.mem_append,List.mem_singleton] at he'
   rcases he' with hp' | rfl
   · obtain ⟨d,hd,rfl⟩ := hp e hp'
     refine ⟨d,?_,rfl⟩
     rw [List.take_succ_eq_append_getElem hk_lt]
     exact List.mem_append_left _ hd
   · refine ⟨P[k]'hk_lt,?_,rfl⟩
     rw [List.take_succ_eq_append_getElem hk_lt]
     exact List.mem_append_right _ (List.mem_singleton_self _)
lemma tree_split_disjoint {V : Type} [DecidableEq V] {H T : SimpleGraph V}
 (hacyc : T.IsAcyclic) (u c : V) (huc : T.Adj u c)
 (P1 P2 : List (PDart H))
 (hsub1 : ∀ x ∈ P1,T.Adj x.1.1 x.1.2) (hsub2 : ∀ x ∈ P2,T.Adj x.1.1 x.1.2)
 (hno1 : ∀ x ∈ P1,s(x.1.1,x.1.2) ≠ s(u,c))
 (hno2 : ∀ x ∈ P2,s(x.1.1,x.1.2) ≠ s(u,c))
 (hchain1 : ∀ i (hi : i + 1 < P1.length),(P1[i + 1]'hi).1.1 = (P1[i]'(by omega)).1.2)
 (hchain2 : ∀ i (hi : i + 1 < P2.length),(P2[i + 1]'hi).1.1 = (P2[i]'(by omega)).1.2)
 (hhead1 : ∀ (hne : P1 ≠ []),(P1[0]'(List.length_pos_iff.mpr hne)).1.1 = c)
 (hhead2 : ∀ (hne : P2 ≠ []),(P2[0]'(List.length_pos_iff.mpr hne)).1.1 = u) :
 u ∉ vertsOf P1 ∧ c ∉ vertsOf P2 ∧ Disjoint (vertsOf P1) (vertsOf P2) := by
 have hreach_avoid : ∀ (P : List (PDart H)) (s w : V),
  (∀ x ∈ P,T.Adj x.1.1 x.1.2) →
  (∀ x ∈ P,s(x.1.1,x.1.2) ≠ s(u,c)) →
  (∀ i (hi : i + 1 < P.length),(P[i + 1]'hi).1.1 = (P[i]'(by omega)).1.2) →
  (∀ (hne : P ≠ []),(P[0]'(List.length_pos_iff.mpr hne)).1.1 = s) →
  w ∈ vertsOf P →
  ∃ p : T.Walk s w,s(u,c) ∉ p.edges := by
  intro P s w hsub hno hch hhd hw
  simp only [vertsOf,List.mem_toFinset,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at hw
  obtain ⟨x,hx,hxw⟩ := hw
  rw [List.mem_iff_getElem] at hx;obtain ⟨i,hi,rfl⟩ := hx
  rcases hxw with rfl | rfl
  · obtain ⟨p,hp⟩ := walk_of_dartList P hsub hch s hhd i (by omega)
    have heq : (if h : i = 0 then s else (P[i - 1]'(by omega)).1.2) = (P[i]'hi).1.1 := by
     split_ifs with h0
     · subst h0;exact (hhd (List.ne_nil_of_length_pos hi)).symm
     · have hk1 : i - 1 + 1 = i := by omega
       have := (hch (i - 1) (by omega)).symm
       simpa only [hk1] using this
    refine ⟨p.copy rfl heq,fun hbad => ?_⟩
    rw [SimpleGraph.Walk.edges_copy] at hbad
    obtain ⟨d,hd,hde⟩ := hp _ hbad
    exact hno d (List.mem_of_mem_take hd) hde.symm
  · obtain ⟨p,hp⟩ := walk_of_dartList P hsub hch s hhd (i + 1) (by omega)
    have hif : (if h : i + 1 = 0 then s else (P[i + 1 - 1]'(by omega)).1.2) = (P[i]'hi).1.2 := by
     simp
    refine ⟨p.copy rfl hif,fun hbad => ?_⟩
    rw [SimpleGraph.Walk.edges_copy] at hbad
    obtain ⟨d,hd,hde⟩ := hp _ hbad
    exact hno d (List.mem_of_mem_take hd) hde.symm
 have hcontra : ∀ (p : T.Walk c u),s(u,c) ∉ p.edges → False := by
  intro p hp
  let q := p.toPath
  have hnot : s(u,c) ∉ q.1.edges := fun h => hp (SimpleGraph.Walk.edges_toPath_subset_edges p h)
  have hcyc : (SimpleGraph.Walk.cons huc q.1).IsCycle :=
   (SimpleGraph.Walk.cons_isCycle_iff q.1 huc).mpr ⟨q.2,hnot⟩
  exact hacyc (SimpleGraph.Walk.cons huc q.1) hcyc
 refine ⟨?_,?_,?_⟩
 · intro hu
   obtain ⟨p,hp⟩ := hreach_avoid P1 c u hsub1 hno1 hchain1 hhead1 hu
   exact hcontra p hp
 · intro hc
   obtain ⟨p,hp⟩ := hreach_avoid P2 u c hsub2 hno2 hchain2 hhead2 hc
   exact hcontra p.reverse (by simpa [SimpleGraph.Walk.edges_reverse] using hp)
 · rw [Finset.disjoint_left]
   intro w hw1 hw2
   obtain ⟨p1,hp1⟩ := hreach_avoid P1 c w hsub1 hno1 hchain1 hhead1 hw1
   obtain ⟨p2,hp2⟩ := hreach_avoid P2 u w hsub2 hno2 hchain2 hhead2 hw2
   exact hcontra (p1.append p2.reverse) (by
    rw [SimpleGraph.Walk.edges_append,List.mem_append,SimpleGraph.Walk.edges_reverse,List.mem_reverse]
    exact not_or.mpr ⟨hp1,hp2⟩)
theorem treeWalk_decode {V : Type} [DecidableEq V] {H T : SimpleGraph V}
 (hacyc : T.IsAcyclic) (u : V) (P : List (PDart H))
 (hsubT : ∀ d ∈ P,T.Adj d.1.1 d.1.2)
 (hnd : P.Nodup) (hrev : ∀ d ∈ P,d.rev ∈ P) (hnc : NonCrossing PDart.rev P)
 (hchain : ∀ i (hi : i + 1 < P.length),(P[i + 1]'hi).1.1 = (P[i]'(by omega)).1.2)
 (hhead : ∀ (hne : P ≠ []),(P[0]'(List.length_pos_iff.mpr hne)).1.1 = u)
 (hlast : ∀ (hne : P ≠ []),(P[P.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) one_pos)).1.2 = u)
 (tagT : PDart H → Fin 6)
 (htag : ∀ d ∈ P,tagT d = if P.idxOf d < P.idxOf d.rev then 0 else 1)
 (nextV : ℕ) (rest : List ℕ) (num0 : ℕ) (hnum0 : num0 < nextV) (e0 : List (ℕ × ℕ)) :
 let tres := (P.map tagT).foldl treeStep (nextV,num0 :: rest,e0)
 ∃ num : V → ℕ,
  num u = num0 ∧
  tres.1 = nextV + ((vertsOf P).erase u).card ∧
  tres.2.1 = num0 :: rest ∧
  (∀ v ∈ (vertsOf P).erase u,nextV ≤ num v ∧ num v < tres.1) ∧
  (∀ v ∈ insert u (vertsOf P),∀ w ∈ insert u (vertsOf P),num v = num w → v = w) ∧
  (∀ nv,nextV ≤ nv → nv < tres.1 → ∃ v ∈ (vertsOf P).erase u,num v = nv) ∧
  (∀ k (hk : k ≤ P.length),
   ((P.take k).map tagT).foldl treeStep (nextV,num0 :: rest,e0) |>.2.1.headD 0 =
   num (if h : k = 0 then u else (P[k - 1]'(by omega)).1.2)) ∧
  (∀ p,p ∈ tres.2.2 → p ∈ e0 ∨ ∃ d ∈ P,p = (num d.1.1,num d.1.2) ∨ p = (num d.1.2,num d.1.1)) ∧
  (∀ p ∈ e0,p ∈ tres.2.2) ∧
  (∀ d ∈ P,(num d.1.1,num d.1.2) ∈ tres.2.2 ∨ (num d.1.2,num d.1.1) ∈ tres.2.2) := by
 by_cases hP_empty : P = []
 · subst hP_empty
   refine ⟨fun _ => num0,rfl,by simp [vertsOf],rfl,by simp [vertsOf],?_,?_,?_,by simp,by simp,by simp⟩
   · intro v hv w hw _
     simp [vertsOf] at hv hw;rw [hv,hw]
   · intro nv h1 h2;simp [vertsOf] at h2;omega
   · intro k hk;simp at hk;subst hk;simp
 ·
  have hPpos : 0 < P.length := List.length_pos_iff.mpr hP_empty
  set d := P[0]'hPpos
  have hd_mem : d ∈ P := List.getElem_mem hPpos
  have hrev_mem : d.rev ∈ P := hrev d hd_mem
  set j := P.idxOf d.rev
  have hj_lt : j < P.length := List.idxOf_lt_length_of_mem hrev_mem
  have hPj : P[j]'hj_lt = d.rev := List.getElem_idxOf hj_lt
  have hj_pos : 0 < j := by
   by_contra h0;have hj0 : j = 0 := by omega
   have hP0 : P[0]'hPpos = d.rev := by simpa only [hj0] using hPj
   exact PDart.rev_ne d hP0.symm
  let P1 := (P.drop 1).take (j - 1)
  let P2 := P.drop (j + 1)
  have hP1_len : P1.length = j - 1 := by simp [P1,List.length_take,List.length_drop];omega
  have hP2_len : P2.length = P.length - (j + 1) := by simp [P2,List.length_drop]
  have hP_split : P = [d] ++ P1 ++ [d.rev] ++ P2 := by
   apply List.ext_getElem
   · simp [hP1_len,hP2_len];omega
   · intro i hi1 hi2
     by_cases h0 : i = 0
     · subst h0;simp [d]
     · by_cases h1 : i < j
       · rw [List.getElem_append_left (by simp [hP1_len];omega),
          List.getElem_append_left (by simp [hP1_len];omega),
          List.getElem_append_right (by simp;omega)]
         simp only [List.length_singleton,P1,List.getElem_take,List.getElem_drop]
         congr 1;omega
       · by_cases h2 : i = j
         · subst h2
           rw [List.getElem_append_left (by simp [hP1_len];omega),
            List.getElem_append_right (by simp [hP1_len];omega)]
           simp [hP1_len,hPj]
         · rw [List.getElem_append_right (by simp [hP1_len];omega)]
           simp only [List.length_append,List.length_singleton,hP1_len,P2,List.getElem_drop]
           congr 1;omega
  have hP1_get : ∀ i (hi : i < P1.length),P1[i]'hi = P[i + 1]'(by omega) := fun i hi => by
   simp only [P1,List.getElem_take,List.getElem_drop];congr 1;omega
  have hP2_get : ∀ i (hi : i < P2.length),P2[i]'hi = P[j + 1 + i]'(by omega) := fun i hi => by
   simp only [P2,List.getElem_drop]
  have hnd_sp := hP_split ▸ hnd
  have hnd1 : P1.Nodup := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd_sp).1).1).2.1
  have hnd2 : P2.Nodup := (List.nodup_append.mp hnd_sp).2.1
  have hmem1 : ∀ x ∈ P1,x ∈ P := fun x hx => by rw [hP_split];simp [hx]
  have hmem2 : ∀ x ∈ P2,x ∈ P := fun x hx => by rw [hP_split];simp [hx]
  have hno_de1 : ∀ x ∈ P1,x ≠ d ∧ x ≠ d.rev := fun x hx => by
   have ha := List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd_sp).1).1
   have hb := List.nodup_append.mp (List.nodup_append.mp hnd_sp).1
   exact ⟨fun h => ha.2.2 d (by simp) x hx h.symm,fun h => hb.2.2 x (by simp [hx]) d.rev (by simp) h⟩
  have hno_de2 : ∀ x ∈ P2,x ≠ d ∧ x ≠ d.rev := fun x hx => by
   have hc := List.nodup_append.mp hnd_sp
   exact ⟨fun h => hc.2.2 d (by simp) x hx h.symm,fun h => hc.2.2 d.rev (by simp) x hx h.symm⟩
  have hrev1 : ∀ x ∈ P1,x.rev ∈ P1 := fun x hx => by
   have hrm := hrev x (hmem1 x hx)
   obtain ⟨hn1,hn2⟩ := hno_de1 x hx
   have hr_ne_d : x.rev ≠ d := fun h => hn2 (by have := congrArg PDart.rev h;simpa using this)
   have hr_ne_dr : x.rev ≠ d.rev := fun h => hn1 (by have := congrArg PDart.rev h;simpa using this)
   rw [hP_split] at hrm
   simp only [List.mem_append,List.mem_singleton] at hrm
   rcases hrm with (((hd_eq | h1) | hdr_eq) | h2)
   · exact absurd hd_eq hr_ne_d
   · exact h1
   · exact absurd hdr_eq hr_ne_dr
   · exfalso
     rw [List.mem_iff_getElem] at hx h2
     obtain ⟨a,ha,rfl⟩ := hx
     obtain ⟨b,hb,hbe⟩ := h2
     have hP_a : P[a + 1]'(by omega) = P1[a]'ha := (hP1_get a ha).symm
     have hP_b : P[j + 1 + b]'(by omega) = P2[b]'hb := (hP2_get b hb).symm
     exact hnc.2.2.2.2 0 (a + 1) j (j + 1 + b) hPpos (by omega) hj_lt (by omega)
      (by omega) (by omega) (by omega) ⟨hPj,by rw [hP_a,hP_b,hbe]⟩
  have hrev2 : ∀ x ∈ P2,x.rev ∈ P2 := fun x hx => by
   have hrm := hrev x (hmem2 x hx)
   obtain ⟨hn1,hn2⟩ := hno_de2 x hx
   have hr_ne_d : x.rev ≠ d := fun h => hn2 (by have := congrArg PDart.rev h;simpa using this)
   have hr_ne_dr : x.rev ≠ d.rev := fun h => hn1 (by have := congrArg PDart.rev h;simpa using this)
   rw [hP_split] at hrm
   simp only [List.mem_append,List.mem_singleton] at hrm
   rcases hrm with (((hd_eq | h1) | hdr_eq) | h2)
   · exact absurd hd_eq hr_ne_d
   · exfalso;exact hn1 (by
      have := hrev1 x.rev h1;rw [PDart.rev_rev] at this
      exact ((List.nodup_append.mp hnd_sp).2.2 x (by simp [this]) x hx rfl).elim)
   · exact absurd hdr_eq hr_ne_dr
   · exact h2
  set c := d.1.2
  have hdu : d.1.1 = u := hhead hP_empty
  have huc : T.Adj u c := hdu ▸ hsubT d hd_mem
  have hno_edge1 : ∀ x ∈ P1,s(x.1.1,x.1.2) ≠ s(u,c) := fun x hx heq => by
   simp only [Sym2.eq,Sym2.rel_iff',Prod.mk.injEq,Prod.swap_prod_mk] at heq
   obtain ⟨hn1,hn2⟩ := hno_de1 x hx
   rcases heq with ⟨h1,h2⟩ | ⟨h1,h2⟩
   · exact hn1 (Subtype.ext (Prod.ext (h1.trans hdu.symm) h2))
   · exact hn2 (Subtype.ext (Prod.ext h1 (h2.trans hdu.symm)))
  have hno_edge2 : ∀ x ∈ P2,s(x.1.1,x.1.2) ≠ s(u,c) := fun x hx heq => by
   simp only [Sym2.eq,Sym2.rel_iff',Prod.mk.injEq,Prod.swap_prod_mk] at heq
   obtain ⟨hn1,hn2⟩ := hno_de2 x hx
   rcases heq with ⟨h1,h2⟩ | ⟨h1,h2⟩
   · exact hn1 (Subtype.ext (Prod.ext (h1.trans hdu.symm) h2))
   · exact hn2 (Subtype.ext (Prod.ext h1 (h2.trans hdu.symm)))
  have hch1 : ∀ i (hi : i + 1 < P1.length),(P1[i + 1]'hi).1.1 = (P1[i]'(by omega)).1.2 := fun i hi => by
   rw [hP1_get (i + 1) hi,hP1_get i (by omega)];exact hchain (i + 1) (by omega)
  have hch2 : ∀ i (hi : i + 1 < P2.length),(P2[i + 1]'hi).1.1 = (P2[i]'(by omega)).1.2 := fun i hi => by
   rw [hP2_get (i + 1) hi,hP2_get i (by omega)];exact hchain (j + 1 + i) (by omega)
  have hhd1 : ∀ (hne : P1 ≠ []),(P1[0]'(List.length_pos_iff.mpr hne)).1.1 = c := fun hne => by
   rw [hP1_get 0 (List.length_pos_iff.mpr hne)];exact hchain 0 (by omega)
  have hhd2 : ∀ (hne : P2 ≠ []),(P2[0]'(List.length_pos_iff.mpr hne)).1.1 = u := fun hne => by
   rw [hP2_get 0 (List.length_pos_iff.mpr hne)]
   have := hchain j (by have := List.length_pos_iff.mpr hne;omega)
   rw [hPj] at this;exact this.trans hdu
  have hls1 : ∀ (hne : P1 ≠ []),(P1[P1.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) one_pos)).1.2 = c := by
   intro hne
   have hp1 := List.length_pos_iff.mpr hne
   rw [hP1_get (P1.length - 1) (by omega)]
   have hch := hchain (P1.length - 1 + 1) (by omega)
   have hjj : P1.length - 1 + 1 + 1 = j := by omega
   simp only [hjj,hPj] at hch
   exact hch.symm
  have hls2 : ∀ (hne : P2 ≠ []),(P2[P2.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) one_pos)).1.2 = u := by
   intro hne
   have hp2 := List.length_pos_iff.mpr hne
   rw [hP2_get (P2.length - 1) (by omega)]
   have hjlast : j + 1 + (P2.length - 1) = P.length - 1 := by omega
   simpa only [hjlast] using hlast hP_empty
  obtain ⟨hu_not1,hc_not2,hdisj12⟩ := tree_split_disjoint hacyc u c huc P1 P2
   (fun x hx => hsubT x (hmem1 x hx)) (fun x hx => hsubT x (hmem2 x hx))
   hno_edge1 hno_edge2 hch1 hch2 hhd1 hhd2
  have hnc1 : NonCrossing PDart.rev P1 := by
   refine ⟨hnd1,hrev1,fun x _ => PDart.rev_rev x,fun x _ => PDart.rev_ne x,?_⟩
   intro a b c' d' ha hb hc hd hab hbc hcd hbad
   rw [hP1_get a ha,hP1_get b hb,hP1_get c' hc,hP1_get d' hd] at hbad
   exact hnc.2.2.2.2 (a + 1) (b + 1) (c' + 1) (d' + 1) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hbad
  have hnc2 : NonCrossing PDart.rev P2 := by
   refine ⟨hnd2,hrev2,fun x _ => PDart.rev_rev x,fun x _ => PDart.rev_ne x,?_⟩
   intro a b c' d' ha hb hc hd hab hbc hcd hbad
   rw [hP2_get a ha,hP2_get b hb,hP2_get c' hc,hP2_get d' hd] at hbad
   exact hnc.2.2.2.2 (j + 1 + a) (j + 1 + b) (j + 1 + c') (j + 1 + d') (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hbad
  have htag_d : tagT d = 0 := by
   rw [htag d hd_mem,List.Nodup.idxOf_getElem hnd 0 hPpos,if_pos hj_pos]
  have htag_dr : tagT d.rev = 1 := by
   rw [htag d.rev hrev_mem,PDart.rev_rev,List.Nodup.idxOf_getElem hnd 0 hPpos]
   have hidx_j : P.idxOf d.rev = j := by rw [← hPj];exact List.Nodup.idxOf_getElem hnd j hj_lt
   rw [hidx_j];simp
  have htag1 : ∀ x ∈ P1,tagT x = if P1.idxOf x < P1.idxOf x.rev then 0 else 1 := by
   intro x hx
   rw [htag x (hmem1 x hx)]
   have hidx_eq : ∀ y ∈ P1,P.idxOf y = P1.idxOf y + 1 := fun y hy => by
    have hyi : P1.idxOf y < P1.length := List.idxOf_lt_length_of_mem hy
    have := List.Nodup.idxOf_getElem hnd (P1.idxOf y + 1) (by omega)
    rw [← hP1_get (P1.idxOf y) hyi,List.getElem_idxOf hyi] at this
    exact this
   rw [hidx_eq x hx,hidx_eq x.rev (hrev1 x hx)]
   simp
  have htag2 : ∀ x ∈ P2,tagT x = if P2.idxOf x < P2.idxOf x.rev then 0 else 1 := by
   intro x hx
   rw [htag x (hmem2 x hx)]
   have hidx_eq : ∀ y ∈ P2,P.idxOf y = j + 1 + P2.idxOf y := fun y hy => by
    have hyi : P2.idxOf y < P2.length := List.idxOf_lt_length_of_mem hy
    have := List.Nodup.idxOf_getElem hnd (j + 1 + P2.idxOf y) (by omega)
    rw [← hP2_get (P2.idxOf y) hyi,List.getElem_idxOf hyi] at this
    exact this
   rw [hidx_eq x hx,hidx_eq x.rev (hrev2 x hx)]
   simp
  have hlen1_lt : P1.length < P.length := by omega
  have hlen2_lt : P2.length < P.length := by omega
  obtain ⟨num1,h1_c,h1_nv,h1_vs,h1_rng,h1_inj,h1_surj,h1_pref,h1_e_sub,h1_e_sup,h1_e_mem⟩ :=
   treeWalk_decode hacyc c P1 (fun x hx => hsubT x (hmem1 x hx)) hnd1 hrev1 hnc1 hch1 hhd1 hls1
    tagT htag1 (nextV + 1) (num0 :: rest) nextV (Nat.lt_succ_self _) ((num0,nextV) :: e0)
  set nv1 := ((P1.map tagT).foldl treeStep (nextV + 1,nextV :: num0 :: rest,(num0,nextV) :: e0)).1
  set e1 := ((P1.map tagT).foldl treeStep (nextV + 1,nextV :: num0 :: rest,(num0,nextV) :: e0)).2.2
  have hnv1_ge : nextV + 1 ≤ nv1 := by omega
  obtain ⟨num2,h2_u,h2_nv,h2_vs,h2_rng,h2_inj,h2_surj,h2_pref,h2_e_sub,h2_e_sup,h2_e_mem⟩ :=
   treeWalk_decode hacyc u P2 (fun x hx => hsubT x (hmem2 x hx)) hnd2 hrev2 hnc2 hch2 hhd2 hls2
    tagT htag2 nv1 rest num0 (by omega) e1
  set S1 := insert c (vertsOf P1)
  set S2 := (vertsOf P2).erase u
  let num : V → ℕ := fun v => if v ∈ S1 then num1 v else num2 v
  have h_u_not_S1 : u ∉ S1 := by
   simp only [S1,Finset.mem_insert,not_or];exact ⟨huc.ne,hu_not1⟩
  have h_S1_S2 : Disjoint S1 S2 := by
   rw [Finset.disjoint_left]
   intro w hw1 hw2
   have hw2' : w ∈ vertsOf P2 := Finset.mem_of_mem_erase hw2
   rcases Finset.mem_insert.mp hw1 with rfl | h1
   · exact hc_not2 hw2'
   · exact Finset.disjoint_left.mp hdisj12 h1 hw2'
  have hV_eq : (vertsOf P).erase u = S1 ∪ S2 := by
   ext w
   simp only [vertsOf,hP_split,List.flatMap_append,List.flatMap_singleton,List.flatMap_nil,
    List.toFinset_append,Finset.mem_erase,Finset.mem_union,List.mem_toFinset,List.mem_cons,
    List.not_mem_nil,or_false,S1,S2,Finset.mem_insert,PDart.rev,hdu]
   constructor
   · rintro ⟨hwu,(((rfl | rfl) | h1) | (rfl | rfl)) | h2⟩
     · exact absurd rfl hwu
     · exact Or.inl (Or.inl rfl)
     · exact Or.inl (Or.inr h1)
     · exact Or.inl (Or.inl rfl)
     · exact absurd rfl hwu
     · exact Or.inr ⟨hwu,h2⟩
   · rintro ((rfl | h1) | ⟨hwu,h2⟩)
     · exact ⟨huc.ne.symm,Or.inl (Or.inl (Or.inl (Or.inr rfl)))⟩
     · exact ⟨fun h => hu_not1 (by simpa [vertsOf,h] using h1),Or.inl (Or.inl (Or.inr h1))⟩
     · exact ⟨hwu,Or.inr h2⟩
  have hfold_eq : (P.map tagT).foldl treeStep (nextV,num0 :: rest,e0) =
   (P2.map tagT).foldl treeStep (nv1,num0 :: rest,e1) := by
   rw [hP_split,List.map_append,List.map_append,List.map_append,
    List.foldl_append,List.foldl_append,List.foldl_append]
   simp only [List.map_singleton,List.foldl_cons,List.foldl_nil,htag_d,htag_dr]
   have hs0 : treeStep (nextV,num0 :: rest,e0) 0 =
    (nextV + 1,nextV :: num0 :: rest,(num0,nextV) :: e0) := rfl
   rw [hs0]
   have hst1 : (P1.map tagT).foldl treeStep (nextV + 1,nextV :: num0 :: rest,(num0,nextV) :: e0) =
    (nv1,nextV :: num0 :: rest,e1) := by
    exact Prod.ext rfl (Prod.ext h1_vs rfl)
   rw [hst1]
   rfl
  have hS1_card : S1.card = ((vertsOf P1).erase c).card + 1 := by
   have : S1 = insert c ((vertsOf P1).erase c) := by ext w;simp [S1];tauto
   rw [this,Finset.card_insert_of_notMem (Finset.notMem_erase c _)]
  have hnum_on_S1 : ∀ v ∈ S1,num v = num1 v := fun v hv => by
   dsimp only [num];split_ifs;rfl
  have hnum_on_S2 : ∀ v ∈ insert u (vertsOf P2),num v = num2 v := fun v hv => by
   have hnot : v ∉ S1 := by
    rcases Finset.mem_insert.mp hv with rfl | hv2
    · exact h_u_not_S1
    · exact fun h1 => Finset.disjoint_left.mp h_S1_S2 h1 (Finset.mem_erase.mpr ⟨fun he => h_u_not_S1 (he ▸ h1),hv2⟩)
   dsimp only [num];split_ifs;rfl
  have hmem_v1 : ∀ {x : PDart H} {M : List (PDart H)},x ∈ M → x.1.1 ∈ vertsOf M := fun {x M} hx => by
   simp only [vertsOf,List.mem_toFinset,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
   exact ⟨x,hx,Or.inl rfl⟩
  have hmem_v2 : ∀ {x : PDart H} {M : List (PDart H)},x ∈ M → x.1.2 ∈ vertsOf M := fun {x M} hx => by
   simp only [vertsOf,List.mem_toFinset,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
   exact ⟨x,hx,Or.inr rfl⟩
  have hc_S1 : c ∈ S1 := Finset.mem_insert_self _ _
  have hu_S2 : u ∈ insert u (vertsOf P2) := Finset.mem_insert_self _ _
  refine ⟨num,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hnum_on_S2 u hu_S2];exact h2_u
  · rw [hfold_eq,h2_nv,h1_nv,hV_eq,Finset.card_union_of_disjoint h_S1_S2,hS1_card];omega
  · rw [hfold_eq,h2_vs]
  · intro v hv
    rw [hV_eq,Finset.mem_union] at hv
    rw [hfold_eq]
    rcases hv with h1 | h2
    · rw [hnum_on_S1 v h1]
      rcases Finset.mem_insert.mp h1 with rfl | h1'
      · rw [h1_c];omega
      · by_cases hvc : v = c
        · subst hvc;rw [h1_c];omega
        · have := h1_rng v (Finset.mem_erase.mpr ⟨hvc,h1'⟩);omega
    · rw [hnum_on_S2 v (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase h2))]
      have := h2_rng v h2;omega
  · intro v hv w hw hvw
    have hsplit_mem : ∀ x ∈ insert u (vertsOf P),x ∈ S1 ∨ x ∈ insert u (vertsOf P2) := fun x hx => by
     by_cases hxu : x = u
     · exact Or.inr (hxu ▸ Finset.mem_insert_self _ _)
     · have hx' : x ∈ (vertsOf P).erase u := Finset.mem_erase.mpr ⟨hxu,(Finset.mem_insert.mp hx).resolve_left hxu⟩
       rw [hV_eq,Finset.mem_union] at hx'
       rcases hx' with h1 | h2
       · exact Or.inl h1
       · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase h2))
    rcases hsplit_mem v hv with hv1 | hv2<;>rcases hsplit_mem w hw with hw1 | hw2
    · rw [hnum_on_S1 v hv1,hnum_on_S1 w hw1] at hvw
      exact h1_inj v hv1 w hw1 hvw
    · exfalso
      rw [hnum_on_S1 v hv1,hnum_on_S2 w hw2] at hvw
      have hlt_nv1 : num1 v < nv1 := by
       by_cases hvc : v = c
       · subst hvc;rw [h1_c];omega
       · exact (h1_rng v (Finset.mem_erase.mpr ⟨hvc,(Finset.mem_insert.mp hv1).resolve_left hvc⟩)).2
      have hge_nv1 : nv1 ≤ num2 w ∨ w = u := by
       by_cases hwu : w = u;· exact Or.inr hwu
       exact Or.inl (h2_rng w (Finset.mem_erase.mpr ⟨hwu,(Finset.mem_insert.mp hw2).resolve_left hwu⟩)).1
      rcases hge_nv1 with hge | rfl
      · omega
      · rw [h2_u] at hvw
        have hge_next : nextV ≤ num1 v := by
         by_cases hvc : v = c
         · subst hvc;rw [h1_c]
         · exact le_trans (Nat.le_succ _) (h1_rng v (Finset.mem_erase.mpr ⟨hvc,(Finset.mem_insert.mp hv1).resolve_left hvc⟩)).1
        omega
    · exfalso
      rw [hnum_on_S2 v hv2,hnum_on_S1 w hw1] at hvw
      have hlt_nv1 : num1 w < nv1 := by
       by_cases hwc : w = c
       · subst hwc;rw [h1_c];omega
       · exact (h1_rng w (Finset.mem_erase.mpr ⟨hwc,(Finset.mem_insert.mp hw1).resolve_left hwc⟩)).2
      have hge_nv1 : nv1 ≤ num2 v ∨ v = u := by
       by_cases hvu : v = u;· exact Or.inr hvu
       exact Or.inl (h2_rng v (Finset.mem_erase.mpr ⟨hvu,(Finset.mem_insert.mp hv2).resolve_left hvu⟩)).1
      rcases hge_nv1 with hge | rfl
      · omega
      · rw [h2_u] at hvw
        have hge_next : nextV ≤ num1 w := by
         by_cases hwc : w = c
         · subst hwc;rw [h1_c]
         · exact le_trans (Nat.le_succ _) (h1_rng w (Finset.mem_erase.mpr ⟨hwc,(Finset.mem_insert.mp hw1).resolve_left hwc⟩)).1
        omega
    · rw [hnum_on_S2 v hv2,hnum_on_S2 w hw2] at hvw
      exact h2_inj v hv2 w hw2 hvw
  · intro nv h1 h2
    rw [hfold_eq] at h2
    by_cases hlt1 : nv < nv1
    · by_cases heq : nv = nextV
      · exact ⟨c,by rw [hV_eq];exact Finset.mem_union_left _ hc_S1,
         by rw [hnum_on_S1 c hc_S1,h1_c,heq]⟩
      · obtain ⟨v,hv,hvn⟩ := h1_surj nv (by omega) hlt1
        have hv1 : v ∈ S1 := Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hv)
        exact ⟨v,by rw [hV_eq];exact Finset.mem_union_left _ hv1,by rw [hnum_on_S1 v hv1,hvn]⟩
    · obtain ⟨v,hv,hvn⟩ := h2_surj nv (by omega) h2
      exact ⟨v,by rw [hV_eq];exact Finset.mem_union_right _ hv,
       by rw [hnum_on_S2 v (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hv)),hvn]⟩
  · intro k hk
    by_cases h0 : k = 0
    · subst h0;simp only [List.take_zero,List.map_nil,List.foldl_nil,List.headD_cons,↓reduceDIte]
      rw [hnum_on_S2 u hu_S2,h2_u]
    · by_cases h1 : k = 1
      · subst h1
        have htk : P.take 1 = [d] := by rw [hP_split];rfl
        rw [htk];simp only [List.map_singleton,List.foldl_cons,List.foldl_nil,htag_d,
         treeStep,List.headD_cons,one_ne_zero,↓reduceDIte,Nat.sub_self]
        change nextV = num c
        rw [hnum_on_S1 c hc_S1,h1_c]
      · by_cases hk1 : k ≤ 1 + P1.length
        · have htk : P.take k = [d] ++ P1.take (k - 1) := by
           rw [hP_split,show [d] ++ P1 ++ [d.rev] ++ P2 = [d] ++ (P1 ++ ([d.rev] ++ P2)) by simp [List.append_assoc]]
           rw [List.take_append,List.take_append]
           rw [List.take_of_length_le (show [d].length ≤ k by simp;omega)]
           simp [show k - 1 ≤ P1.length by omega]
          rw [htk,List.map_append,List.foldl_append]
          simp only [List.map_singleton,List.foldl_cons,List.foldl_nil,htag_d]
          rw [show treeStep (nextV,num0 :: rest,e0) 0 = (nextV + 1,nextV :: num0 :: rest,(num0,nextV) :: e0) from rfl]
          rw [h1_pref (k - 1) (by omega),dif_neg h0]
          have hmem_v : (if h : k - 1 = 0 then c else (P1[k - 1 - 1]'(by omega)).1.2) = (P[k - 1]'(by omega)).1.2 := by
           split_ifs with hkm
           · have : k - 1 = 0 := hkm;omega
           · rw [hP1_get (k - 1 - 1) (by omega)]
             have hix : k - 1 - 1 + 1 = k - 1 := by omega
             simp only [hix]
          rw [hmem_v]
          have hin : (P[k - 1]'(by omega)).1.2 ∈ S1 := by
           have hmemP1 : P1[k - 1 - 1]'(by omega) ∈ P1 := List.getElem_mem _
           have heq_d : P[k - 1]'(by omega) = P1[k - 1 - 1]'(by omega) := by
            rw [hP1_get (k - 1 - 1) (by omega)]
            have hix : k - 1 - 1 + 1 = k - 1 := by omega
            simp only [hix]
           rw [heq_d]
           exact Finset.mem_insert_of_mem (hmem_v2 hmemP1)
          rw [hnum_on_S1 _ hin]
        · by_cases hk2 : k = 2 + P1.length
          · subst hk2
            have htk : P.take (2 + P1.length) = [d] ++ P1 ++ [d.rev] := by
             rw [hP_split,show [d] ++ P1 ++ [d.rev] ++ P2 = ([d] ++ P1 ++ [d.rev]) ++ P2 by simp [List.append_assoc]]
             rw [List.take_append_of_le_length (by simp;omega)]
             exact List.take_of_length_le (by simp;omega)
            rw [htk,List.map_append,List.map_append,List.foldl_append,List.foldl_append]
            simp only [List.map_singleton,List.foldl_cons,List.foldl_nil,htag_d,htag_dr]
            rw [show treeStep (nextV,num0 :: rest,e0) 0 = (nextV + 1,nextV :: num0 :: rest,(num0,nextV) :: e0) from rfl]
            have hst1 : (P1.map tagT).foldl treeStep (nextV + 1,nextV :: num0 :: rest,(num0,nextV) :: e0) =
             (nv1,nextV :: num0 :: rest,e1) := Prod.ext rfl (Prod.ext h1_vs rfl)
            rw [hst1,show treeStep (nv1,nextV :: num0 :: rest,e1) 1 = (nv1,num0 :: rest,e1) from rfl]
            have hPk : P[2 + P1.length - 1]'(by omega) = d.rev := by
             have hix : 2 + P1.length - 1 = j := by omega
             simpa only [hix] using hPj
            simp only [dif_neg h0,hPk,PDart.rev,hdu,List.headD_cons]
            rw [hnum_on_S2 u hu_S2,h2_u]
          · have htk : P.take k = [d] ++ P1 ++ [d.rev] ++ P2.take (k - (2 + P1.length)) := by
             rw [hP_split,show [d] ++ P1 ++ [d.rev] ++ P2 = ([d] ++ P1 ++ [d.rev]) ++ P2 by simp [List.append_assoc]]
             rw [List.take_append]
             have hlen_l : ([d] ++ P1 ++ [d.rev]).length = 2 + P1.length := by simp;omega
             rw [List.take_of_length_le (by omega),hlen_l]
            rw [htk,List.map_append,List.map_append,List.map_append,
             List.foldl_append,List.foldl_append,List.foldl_append]
            simp only [List.map_singleton,List.foldl_cons,List.foldl_nil,htag_d,htag_dr]
            rw [show treeStep (nextV,num0 :: rest,e0) 0 = (nextV + 1,nextV :: num0 :: rest,(num0,nextV) :: e0) from rfl]
            have hst1 : (P1.map tagT).foldl treeStep (nextV + 1,nextV :: num0 :: rest,(num0,nextV) :: e0) =
             (nv1,nextV :: num0 :: rest,e1) := Prod.ext rfl (Prod.ext h1_vs rfl)
            rw [hst1,show treeStep (nv1,nextV :: num0 :: rest,e1) 1 = (nv1,num0 :: rest,e1) from rfl]
            rw [h2_pref (k - (2 + P1.length)) (by omega),dif_neg h0]
            have hmem_v : (if h : k - (2 + P1.length) = 0 then u else (P2[k - (2 + P1.length) - 1]'(by omega)).1.2) =
             (P[k - 1]'(by omega)).1.2 := by
             split_ifs with hkm
             · omega
             · rw [hP2_get (k - (2 + P1.length) - 1) (by omega)]
               have hix : j + 1 + (k - (2 + P1.length) - 1) = k - 1 := by omega
               simp only [hix]
            rw [hmem_v]
            have hmemP2 : P2[k - (2 + P1.length) - 1]'(by omega) ∈ P2 := List.getElem_mem _
            have heq_d : P[k - 1]'(by omega) = P2[k - (2 + P1.length) - 1]'(by omega) := by
             rw [hP2_get (k - (2 + P1.length) - 1) (by omega)]
             have hix : j + 1 + (k - (2 + P1.length) - 1) = k - 1 := by omega
             simp only [hix]
            have hin : (P[k - 1]'(by omega)).1.2 ∈ insert u (vertsOf P2) :=
             Finset.mem_insert_of_mem (by rw [heq_d];exact hmem_v2 hmemP2)
            rw [hnum_on_S2 _ hin]
  · intro p hp
    rw [hfold_eq] at hp
    have hnum_d : (num d.1.1,num d.1.2) = (num0,nextV) :=
     Prod.ext (by rw [hdu,hnum_on_S2 u hu_S2,h2_u])
      (by rw [hnum_on_S1 c hc_S1,h1_c])
    have h1_e : ∀ x ∈ P1,(num1 x.1.1,num1 x.1.2) = (num x.1.1,num x.1.2) ∧
     (num1 x.1.2,num1 x.1.1) = (num x.1.2,num x.1.1) := fun x hx =>
     ⟨Prod.ext (hnum_on_S1 _ (Finset.mem_insert_of_mem (hmem_v1 hx))).symm
      (hnum_on_S1 _ (Finset.mem_insert_of_mem (hmem_v2 hx))).symm,
      Prod.ext (hnum_on_S1 _ (Finset.mem_insert_of_mem (hmem_v2 hx))).symm
       (hnum_on_S1 _ (Finset.mem_insert_of_mem (hmem_v1 hx))).symm⟩
    have h2_e : ∀ x ∈ P2,(num2 x.1.1,num2 x.1.2) = (num x.1.1,num x.1.2) ∧
     (num2 x.1.2,num2 x.1.1) = (num x.1.2,num x.1.1) := fun x hx =>
     ⟨Prod.ext (hnum_on_S2 _ (Finset.mem_insert_of_mem (hmem_v1 hx))).symm
      (hnum_on_S2 _ (Finset.mem_insert_of_mem (hmem_v2 hx))).symm,
      Prod.ext (hnum_on_S2 _ (Finset.mem_insert_of_mem (hmem_v2 hx))).symm
       (hnum_on_S2 _ (Finset.mem_insert_of_mem (hmem_v1 hx))).symm⟩
    rcases h2_e_sub p hp with hp1 | ⟨x,hx,rfl | rfl⟩
    · rcases h1_e_sub p hp1 with hp0 | ⟨x,hx,rfl | rfl⟩
      · rcases List.mem_cons.mp hp0 with rfl | he0'
        · exact Or.inr ⟨d,hd_mem,Or.inl hnum_d.symm⟩
        · exact Or.inl he0'
      · exact Or.inr ⟨x,hmem1 x hx,Or.inl (h1_e x hx).1⟩
      · exact Or.inr ⟨x,hmem1 x hx,Or.inr (h1_e x hx).2⟩
    · exact Or.inr ⟨x,hmem2 x hx,Or.inl (h2_e x hx).1⟩
    · exact Or.inr ⟨x,hmem2 x hx,Or.inr (h2_e x hx).2⟩
  · intro p hp
    rw [hfold_eq]
    exact h2_e_sup p (h1_e_sup p (List.mem_cons_of_mem _ hp))
  · intro x hx
    rw [hfold_eq]
    have hnum_d : (num d.1.1,num d.1.2) = (num0,nextV) :=
     Prod.ext (by rw [hdu,hnum_on_S2 u hu_S2,h2_u])
      (by rw [hnum_on_S1 c hc_S1,h1_c])
    have h1_e : ∀ y ∈ P1,(num1 y.1.1,num1 y.1.2) = (num y.1.1,num y.1.2) ∧
     (num1 y.1.2,num1 y.1.1) = (num y.1.2,num y.1.1) := fun y hy =>
     ⟨Prod.ext (hnum_on_S1 _ (Finset.mem_insert_of_mem (hmem_v1 hy))).symm
      (hnum_on_S1 _ (Finset.mem_insert_of_mem (hmem_v2 hy))).symm,
      Prod.ext (hnum_on_S1 _ (Finset.mem_insert_of_mem (hmem_v2 hy))).symm
       (hnum_on_S1 _ (Finset.mem_insert_of_mem (hmem_v1 hy))).symm⟩
    have h2_e : ∀ y ∈ P2,(num2 y.1.1,num2 y.1.2) = (num y.1.1,num y.1.2) ∧
     (num2 y.1.2,num2 y.1.1) = (num y.1.2,num y.1.1) := fun y hy =>
     ⟨Prod.ext (hnum_on_S2 _ (Finset.mem_insert_of_mem (hmem_v1 hy))).symm
      (hnum_on_S2 _ (Finset.mem_insert_of_mem (hmem_v2 hy))).symm,
      Prod.ext (hnum_on_S2 _ (Finset.mem_insert_of_mem (hmem_v2 hy))).symm
       (hnum_on_S2 _ (Finset.mem_insert_of_mem (hmem_v1 hy))).symm⟩
    rw [hP_split] at hx
    simp only [List.mem_append,List.mem_singleton] at hx
    rcases hx with (((rfl | h1) | rfl) | h2)
    · exact Or.inl (h2_e_sup _ (h1_e_sup _ (hnum_d ▸ List.mem_cons_self ..)))
    · rcases h1_e_mem x h1 with hm | hm
      · exact Or.inl (h2_e_sup _ ((h1_e x h1).1 ▸ hm))
      · exact Or.inr (h2_e_sup _ ((h1_e x h1).2 ▸ hm))
    · have hnum_dr : (num d.rev.1.2,num d.rev.1.1) = (num0,nextV) := hnum_d
      exact Or.inr (h2_e_sup _ (h1_e_sup _ (hnum_dr ▸ List.mem_cons_self ..)))
    · rcases h2_e_mem x h2 with hm | hm
      · exact Or.inl ((h2_e x h2).1 ▸ hm)
      · exact Or.inr ((h2_e x h2).2 ▸ hm)
termination_by P.length
decreasing_by all_goals omega
end OPGUps.Enc
namespace OPGUps.Enc
open SimpleGraph
open scoped Classical
lemma next_tree_src_eq {V : Type} [DecidableEq V] {H : SimpleGraph V}
 (isT : PDart H → Bool) (L : List (PDart H)) (hnd : L.Nodup)
 (hsrc_next : ∀ x ∈ L,(nextOf L x).1.1 = if isT x then x.1.2 else x.1.1)
 (P B Q : List (PDart H)) (a b : PDart H)
 (hL : L = P ++ [a] ++ B ++ [b] ++ Q) (hB : ∀ x ∈ B,isT x = false) :
 b.1.1 = if isT a then a.1.2 else a.1.1 := by
 have hL_len : L.length = P.length + 1 + B.length + 1 + Q.length := by rw [hL];simp;omega
 have hget_B : ∀ k (hk : k < B.length),L[P.length + 1 + k]'(by omega) = B[k]'hk := fun k hk => by
  have : (P ++ [a] ++ B ++ [b] ++ Q)[P.length + 1 + k]'(by simp;omega) = B[k]'hk := by
   rw [List.getElem_append_left (by simp;omega),List.getElem_append_left (by simp;omega),
    List.getElem_append_right (by simp)]
   simp [List.length_append]
  simpa [hL] using this
 have hget_a : L[P.length]'(by omega) = a := by
  calc L[P.length]'(by omega)
      = (P ++ [a] ++ B ++ [b] ++ Q)[P.length]'(by simp) := by congr 1
    _ = (P ++ [a] ++ B ++ [b])[P.length]'(by simp) := List.getElem_append_left (by simp)
    _ = (P ++ [a] ++ B)[P.length]'(by simp) := List.getElem_append_left (by simp)
    _ = (P ++ [a])[P.length]'(by simp) := List.getElem_append_left (by simp)
    _ = [a][P.length - P.length]'(by simp) := List.getElem_append_right (le_refl _)
    _ = a := by simp
 have hget_b : L[P.length + 1 + B.length]'(by omega) = b := by
  have : (P ++ [a] ++ B ++ [b] ++ Q)[P.length + 1 + B.length]'(by simp;omega) = b := by
   rw [List.getElem_append_left (by simp;omega),List.getElem_append_right (by simp;omega)]
   simp [List.length_append]
  simpa [hL] using this
 have hstep_at : ∀ i (hi : i + 1 < L.length),L[i + 1].1.1 = if isT L[i] then L[i].1.2 else L[i].1.1 := by
  intro i hi
  have hnx : nextOf L (L[i]'(by omega)) = L[i + 1]'hi :=
   nextOf_at hnd (by omega) rfl (by
    have hm : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt hi
    congr 1)
  rw [← hnx];exact hsrc_next _ (List.getElem_mem (by omega))
 have hB_const : ∀ k (hk : k ≤ B.length),
  (L[P.length + 1 + k]'(by omega)).1.1 = if isT a then a.1.2 else a.1.1 := by
  intro k hk
  induction k with
  | zero =>
    have := hstep_at P.length (by omega)
    simpa [hget_a] using this
  | succ k ih =>
    have hst := hstep_at (P.length + 1 + k) (by omega)
    have hBk : isT (L[P.length + 1 + k]'(by omega)) = false := by
     rw [hget_B k (by omega)];exact hB _ (List.getElem_mem (by omega))
    simp only [show P.length + 1 + (k + 1) = P.length + 1 + k + 1 by omega,hst,hBk,
     Bool.false_eq_true,↓reduceIte]
    exact ih (by omega)
 have := hB_const B.length le_rfl
 rwa [hget_b] at this
theorem encode_component_of_nc {m : ℕ} {H : SimpleGraph (Fin m)} (hm : 1 ≤ m)
 (hconn : H.Connected)
 (T : SimpleGraph (Fin m)) (hT_le : T ≤ H) (hT_acyc : T.IsAcyclic) (hT_conn : T.Connected)
 (isT : PDart H → Bool) (hisT : ∀ d,isT d = decide (T.Adj d.1.1 d.1.2))
 (L : List (PDart H)) (hnd : L.Nodup) (hmem_all : ∀ d : PDart H,d ∈ L)
 (hsrc_next : ∀ x ∈ L,(nextOf L x).1.1 = if isT x then x.1.2 else x.1.1)
 (hT_len : (L.filter isT).length = 2 * (m - 1))
 (hT_nc : NonCrossing PDart.rev (L.filter isT))
 (hM_nc : NonCrossing PDart.rev (L.filter fun d => !isT d))
 (hrot_trans : ∀ d1 d2 : PDart H,d1.1.1 = d2.1.1 →
  ∃ k : ℕ,(rotPerm L isT hnd (fun d _ => hmem_all d.rev) (by
   intro d;simp [hisT,PDart.rev,adj_comm]) ^ k) ⟨d1,hmem_all d1⟩ = ⟨d2,hmem_all d2⟩)
 (next0 : ℕ) (v0 : List ℕ) (ePrev : List (ℕ × ℕ)) :
 ∃ (toks : List (Fin 6)) (num : Fin m → ℕ) (eOut : List (ℕ × ℕ)),
  toks.length ≤ 7 * m ∧
  toks.foldl decodeStep (next0,v0,[],ePrev) = (next0 + m,[next0],[],eOut) ∧
  (∀ v : Fin m,next0 ≤ num v ∧ num v < next0 + m) ∧
  Function.Injective num ∧
  (∀ nv,next0 ≤ nv → nv < next0 + m → ∃ v : Fin m,num v = nv) ∧
  (∀ p ∈ ePrev,p ∈ eOut) ∧
  (∀ p ∈ eOut,p ∈ ePrev ∨ ∃ u v : Fin m,H.Adj u v ∧ (p = (num u,num v) ∨ p = (num v,num u))) ∧
  (∀ u v : Fin m,H.Adj u v → (num u,num v) ∈ eOut ∨ (num v,num u) ∈ eOut) := by
 have hrev_isT : ∀ d : PDart H,isT d.rev = isT d := by
  intro d;simp [hisT,PDart.rev,adj_comm]
 by_cases hm1 : m = 1
 · subst hm1
   refine ⟨[4],fun _ => next0,ePrev,by decide,rfl,
    fun _ => ⟨le_rfl,Nat.lt_succ_self _⟩,
    fun a b _ => Subsingleton.elim a b,
    fun nv h1 h2 => ⟨⟨0,by decide⟩,by dsimp only;omega⟩,
    fun p hp => hp,
    fun p hp => Or.inl hp,
    fun u v huv => absurd (Subsingleton.elim u v) huv.ne⟩
 have hm2 : 2 ≤ m := by omega
 have hedge_bd : H.edgeFinset.card ≤ 3 * m :=
  edge_bound_of_nc hm hconn isT hrev_isT L hnd hmem_all hsrc_next hT_len hM_nc hrot_trans
 have hT_ne : L.filter isT ≠ [] := by intro h;simp [h] at hT_len;omega
 have hexT : ∃ k : ℕ,∃ hk : k < L.length,isT L[k] = true := by
  have h0 := List.head_mem hT_ne
  have hfl := List.mem_filter.mp h0
  rw [List.mem_iff_getElem] at hfl
  obtain ⟨k,hk,heq⟩ := hfl.1
  exact ⟨k,hk,by rw [heq];exact hfl.2⟩
 obtain ⟨rotK,hrotK,hT_rot0⟩ := hexT
 let L0 := L.rotate rotK
 have hL0_len : L0.length = L.length := List.length_rotate L rotK
 have hnd0 : L0.Nodup := List.nodup_rotate.mpr hnd
 have hmem_all0 : ∀ d : PDart H,d ∈ L0 := fun d => List.mem_rotate.mpr (hmem_all d)
 have hsrc_next0 : ∀ x ∈ L0,(nextOf L0 x).1.1 = if isT x then x.1.2 else x.1.1 := by
  intro x hx;rw [nextOf_rotate L hnd rotK x];exact hsrc_next x (List.mem_rotate.mp hx)
 have hL0_pos : 0 < L0.length := by rw [hL0_len];omega
 have hL0_0_T : isT L0[0] = true := by
  have : L0[0] = L[rotK] := by
   simp [L0,List.getElem_rotate,Nat.mod_eq_of_lt hrotK]
  rw [this];exact hT_rot0
 obtain ⟨rT,hrT⟩ := filter_rotate_exists isT L rotK
 obtain ⟨rM,hrM⟩ := filter_rotate_exists (fun d => !isT d) L rotK
 let LT := L0.filter isT
 let M := L0.filter (fun d => !isT d)
 have hLT_nc : NonCrossing PDart.rev LT := by
  change NonCrossing PDart.rev ((L.rotate rotK).filter isT)
  rw [hrT];exact nonCrossing_rotate hT_nc rT
 have hM_nc0 : NonCrossing PDart.rev M := by
  change NonCrossing PDart.rev ((L.rotate rotK).filter fun d => !isT d)
  rw [hrM];exact nonCrossing_rotate hM_nc rM
 have hLT_nd : LT.Nodup := hnd0.filter isT
 have hLT_ne : LT ≠ [] := by
  intro h
  have : L0[0] ∈ LT := List.mem_filter.mpr ⟨List.getElem_mem hL0_pos,hL0_0_T⟩
  simp [h] at this
 have hLT_pos : 0 < LT.length := List.length_pos_iff.mpr hLT_ne
 have hLT_subT : ∀ d ∈ LT,T.Adj d.1.1 d.1.2 := fun d hd => by
  have := (List.mem_filter.mp hd).2;simpa [hisT] using this
 have hLT_rev : ∀ d ∈ LT,d.rev ∈ LT := fun d hd =>
  List.mem_filter.mpr ⟨hmem_all0 d.rev,by rw [hrev_isT];exact (List.mem_filter.mp hd).2⟩
 have hLT_chain : ∀ i (hi : i + 1 < LT.length),LT[i + 1].1.1 = LT[i].1.2 := by
  intro i hi
  obtain ⟨A,B,C,hsp,hB,_⟩ := split_of_adj_filter isT L0 i hi
  have hsp' : L0 = A ++ [LT[i]'(by omega)] ++ B ++ [LT[i + 1]'hi] ++ C := hsp
  have h := next_tree_src_eq isT L0 hnd0 hsrc_next0 A B C LT[i] LT[i + 1] hsp' hB
  have hi_lt : i < LT.length := by omega
  have hti : isT (LT[i]'hi_lt) = true := (List.mem_filter.mp (List.getElem_mem hi_lt)).2
  rwa [if_pos hti] at h
 have hLT_last : (LT[LT.length - 1]'(Nat.sub_lt hLT_pos one_pos)).1.2 = (LT[0]'hLT_pos).1.1 := by
  have hlast_mem : LT[LT.length - 1] ∈ L0 := (List.mem_filter.mp (List.getElem_mem _)).1
  set idx := L0.idxOf LT[LT.length - 1]
  have hidx : idx < L0.length := List.idxOf_lt_length_of_mem hlast_mem
  have hget_last : L0[idx] = LT[LT.length - 1] := List.getElem_idxOf hidx
  have hB_after : ∀ k (hk : idx + 1 + k < L0.length),isT L0[idx + 1 + k] = false := by
   intro k hk
   by_contra htr
   have hT' : isT L0[idx + 1 + k] = true := by cases h : isT L0[idx + 1 + k];exact absurd h htr;rfl
   have hsp_idx : L0 = L0.take (idx + 1) ++ L0.drop (idx + 1) := (List.take_append_drop _ _).symm
   have hdrop_ne : (L0.drop (idx + 1)).filter isT ≠ [] := by
    intro he
    have hmem_drop : L0[idx + 1 + k] ∈ L0.drop (idx + 1) := by
     have h := List.getElem_mem (l := L0.drop (idx + 1)) (n := k) (by rw [List.length_drop];omega)
     rwa [List.getElem_drop] at h
    have : L0[idx + 1 + k] ∈ (L0.drop (idx + 1)).filter isT := List.mem_filter.mpr ⟨hmem_drop,hT'⟩
    simp [he] at this
   have hlen_lt : ((L0.take (idx + 1)).filter isT).length < LT.length := by
    have hLT_eq : LT.length = ((L0.take (idx + 1)).filter isT).length + ((L0.drop (idx + 1)).filter isT).length := by
     change (L0.filter isT).length = _
     conv_lhs => rw [hsp_idx]
     rw [List.filter_append,List.length_append]
    have := List.length_pos_iff.mpr hdrop_ne;omega
   have htake_eq : L0.take (idx + 1) = L0.take idx ++ [LT[LT.length - 1]] := by
    rw [List.take_add_one,List.getElem?_eq_getElem hidx];simp [hget_last]
   have hTlast : isT LT[LT.length - 1] = true := (List.mem_filter.mp (List.getElem_mem _)).2
   have hlast_in_fl : ((L0.take (idx + 1)).filter isT).length =
    ((L0.take idx).filter isT).length + 1 := by
    rw [htake_eq,List.filter_append];simp [hTlast]
   have hidx_fl : LT[((L0.take idx).filter isT).length]'(by omega) = LT[LT.length - 1] := by
    have heq_f : LT = (L0.take idx).filter isT ++ [LT[LT.length - 1]] ++ (L0.drop (idx + 1)).filter isT := by
     change L0.filter isT = _
     conv_lhs => rw [hsp_idx,htake_eq]
     simp [List.filter_append,hTlast]
    have hlen_l : ((L0.take idx).filter isT).length < ((L0.take idx).filter isT ++ [LT[LT.length - 1]]).length := by simp
    calc LT[((L0.take idx).filter isT).length]'(by omega)
        = ((L0.take idx).filter isT ++ [LT[LT.length - 1]] ++ (L0.drop (idx + 1)).filter isT)[((L0.take idx).filter isT).length]'(by rw [← heq_f];omega) := by
           congr 1
      _ = ((L0.take idx).filter isT ++ [LT[LT.length - 1]])[((L0.take idx).filter isT).length]'hlen_l :=
         List.getElem_append_left hlen_l
      _ = [LT[LT.length - 1]][((L0.take idx).filter isT).length - ((L0.take idx).filter isT).length]'(by simp) :=
         List.getElem_append_right (le_refl _)
      _ = LT[LT.length - 1] := by simp
   have := (List.Nodup.getElem_inj_iff hLT_nd).mp hidx_fl
   omega
  have hstep_at : ∀ i (hi : i < L0.length),(L0[(i + 1) % L0.length]'(Nat.mod_lt _ hL0_pos)).1.1 =
   if isT (L0[i]'hi) then (L0[i]'hi).1.2 else (L0[i]'hi).1.1 := by
   intro i hi
   have hnx : nextOf L0 (L0[i]'hi) = L0[(i + 1) % L0.length]'(Nat.mod_lt _ hL0_pos) :=
    nextOf_at hnd0 hi rfl rfl
   rw [← hnx];exact hsrc_next0 _ (List.getElem_mem hi)
  have hTlast : isT (LT[LT.length - 1]'(Nat.sub_lt hLT_pos one_pos)) = true :=
   (List.mem_filter.mp (List.getElem_mem _)).2
  have hchain_tail : ∀ k (hk : idx + 1 + k < L0.length),
   (L0[idx + 1 + k]'hk).1.1 = LT[LT.length - 1].1.2 := by
   intro k hk
   induction k with
   | zero =>
     have := hstep_at idx hidx
     simp only [Nat.mod_eq_of_lt (show idx + 1 < L0.length by omega),hget_last,
      hTlast,↓reduceIte] at this
     exact this
   | succ k ih =>
     have := hstep_at (idx + 1 + k) (by omega)
     simp only [Nat.mod_eq_of_lt (show idx + 1 + k + 1 < L0.length by omega),
      hB_after k (by omega),Bool.false_eq_true,↓reduceIte] at this
     exact this.trans (ih (by omega))
  have hL0_0_eq_LT0 : L0[0]'hL0_pos = LT[0]'hLT_pos := by
   obtain ⟨x,xs,hxs⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hL0_pos)
   have hxT : isT x = true := by simpa [hxs] using hL0_0_T
   have hLT_cons : LT = x :: xs.filter isT := by
    change L0.filter isT = _;rw [hxs,List.filter_cons_of_pos hxT]
   simp [hxs,hLT_cons]
  by_cases hlast_eq : idx + 1 = L0.length
  · have := hstep_at idx hidx
    simp only [hlast_eq,Nat.mod_self,hget_last,hL0_0_eq_LT0,hTlast,↓reduceIte] at this
    exact this.symm
  · have hrem : idx + 1 + (L0.length - 1 - (idx + 1)) = L0.length - 1 := by omega
    have h1 := hchain_tail (L0.length - 1 - (idx + 1)) (by omega)
    have h2 := hstep_at (L0.length - 1) (by omega)
    have hBf : isT (L0[L0.length - 1]'(by omega)) = false := by
     have := hB_after (L0.length - 1 - (idx + 1)) (by omega)
     simp only [hrem] at this;exact this
    simp only [show L0.length - 1 + 1 = L0.length by omega,Nat.mod_self,hL0_0_eq_LT0,
     hBf,Bool.false_eq_true,↓reduceIte] at h2
    simp only [hrem] at h1
    exact (h2.trans h1).symm
 have hverts_all : vertsOf LT = Finset.univ := by
  ext v;simp only [Finset.mem_univ,iff_true,vertsOf,List.mem_toFinset,List.mem_flatMap,
   List.mem_cons,List.not_mem_nil,or_false]
  have hother : ∃ w : Fin m,w ≠ v := by
   by_cases h0 : (⟨0,by omega⟩ : Fin m) = v
   · exact ⟨⟨1,by omega⟩,fun h => by have := congrArg Fin.val (h.trans h0.symm);dsimp at this;omega⟩
   · exact ⟨⟨0,by omega⟩,h0⟩
  obtain ⟨w,hw⟩ := hother
  obtain ⟨p⟩ := hT_conn.preconnected v w
  cases p with
  | nil => exact absurd rfl hw
  | @cons _ b _ hvb _ =>
    let d : PDart H := ⟨(v,b),hT_le hvb⟩
    exact ⟨d,List.mem_filter.mpr ⟨hmem_all0 d,by simp [hisT,d,hvb]⟩,Or.inl rfl⟩
 set root := LT[0].1.1
 let tagT : PDart H → Fin 6 := fun d => if LT.idxOf d < LT.idxOf d.rev then 0 else 1
 obtain ⟨num,hnum_root,htnv,htvs,htrng,htinj,htsurj,htpref,hte_sub,_,hte_mem⟩ :=
  treeWalk_decode hT_acyc root LT hLT_subT hLT_nd hLT_rev hLT_nc hLT_chain
   (fun _ => rfl) (fun _ => hLT_last) tagT (fun _ _ => rfl)
   (next0 + 1) [] next0 (Nat.lt_succ_self _) []
 have hcard_erase : ((vertsOf LT).erase root).card = m - 1 := by
  rw [hverts_all,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
 have htnv_eq : ((LT.map tagT).foldl treeStep (next0 + 1,[next0],[])).1 = next0 + m := by
  rw [htnv,hcard_erase];omega
 let isClose : PDart H → Bool := fun d => decide (M.idxOf d.rev < M.idxOf d)
 have hsrc_split : ∀ (P Q : List (PDart H)) (a : PDart H),L0 = P ++ a :: Q → isT a = false →
  (((P.filter isT).map tagT).foldl treeStep (next0 + 1,[next0],[])).2.1.headD 0 = num a.1.1 := by
  intro P Q a hsp ha
  have hP_ne : P ≠ [] := by
   intro hPe;subst hPe
   have : L0[0] = a := by simp [hsp]
   rw [this] at hL0_0_T;simp [ha] at hL0_0_T
  have hP_T_eq : P.filter isT = LT.take (P.filter isT).length := by
   change P.filter isT = (L0.filter isT).take (P.filter isT).length
   rw [hsp,List.filter_append,List.filter_cons_of_neg (by simp [ha])]
   simp
  have hP_T_ne : P.filter isT ≠ [] := by
   intro hPe
   have h0T : L0[0] ∈ P.filter isT := by
    refine List.mem_filter.mpr ⟨?_,hL0_0_T⟩
    have hPl : 0 < P.length := List.length_pos_iff.mpr hP_ne
    have : L0[0] = P[0] := by simp [hsp,List.getElem_append_left hPl]
    rw [this];exact List.getElem_mem hPl
   simp [hPe] at h0T
  set k := (P.filter isT).length
  have hk_pos : 0 < k := List.length_pos_iff.mpr hP_T_ne
  have hk_le : k ≤ LT.length := by
   change (P.filter isT).length ≤ (L0.filter isT).length
   rw [hsp,List.filter_append,List.length_append];omega
  rw [hP_T_eq,htpref k hk_le,dif_neg (by omega)]
  congr 1
  have hlast_T_mem : LT[k - 1]'(by omega) ∈ P := by
   have hmem_take : LT[k - 1]'(by omega) ∈ LT.take k := by
    rw [List.mem_iff_getElem]
    exact ⟨k - 1,by rw [List.length_take];omega,List.getElem_take⟩
   exact (List.mem_filter.mp (hP_T_eq ▸ hmem_take)).1
  rw [List.mem_iff_getElem] at hlast_T_mem
  obtain ⟨pos,hpos,hP_pos⟩ := hlast_T_mem
  let A := P.take pos
  let B := P.drop (pos + 1)
  have hP_split : P = A ++ [LT[k - 1]'(by omega)] ++ B := by
   simp only [A,B,← hP_pos]
   rw [List.append_assoc,List.singleton_append,← List.drop_eq_getElem_cons hpos,List.take_append_drop]
  have hB_F : ∀ x ∈ B,isT x = false := by
   intro x hx
   by_contra htr
   have hxT : isT x = true := by cases h : isT x;exact absurd h htr;rfl
   have hT_k : isT (LT[k - 1]'(by omega)) = true := (List.mem_filter.mp (List.getElem_mem _)).2
   have hfl_eq : P.filter isT = A.filter isT ++ [LT[k - 1]'(by omega)] ++ B.filter isT := by
    conv_lhs => rw [hP_split]
    rw [List.filter_append,List.filter_append,List.filter_singleton,hT_k];rfl
   have hsub_len : (A.filter isT).length + 1 + (B.filter isT).length = k := by
    have := congrArg List.length hfl_eq
    rw [List.length_append,List.length_append,List.length_singleton] at this
    exact this.symm
   have hx_in_B : x ∈ B.filter isT := List.mem_filter.mpr ⟨hx,hxT⟩
   have hB_pos : 0 < (B.filter isT).length := List.length_pos_iff.mpr (List.ne_nil_of_mem hx_in_B)
   have hidx_eq : LT[(A.filter isT).length]'(by omega) = LT[k - 1]'(by omega) := by
    have hlen_l : (A.filter isT).length < (A.filter isT ++ [LT[k - 1]'(by omega)]).length := by simp
    have h1 : (P.filter isT)[(A.filter isT).length]'(by omega) = LT[k - 1]'(by omega) := by
     calc (P.filter isT)[(A.filter isT).length]'(by omega)
         = (A.filter isT ++ [LT[k - 1]'(by omega)] ++ B.filter isT)[(A.filter isT).length]'(by rw [← hfl_eq];omega) := by congr 1
       _ = (A.filter isT ++ [LT[k - 1]'(by omega)])[(A.filter isT).length]'hlen_l := List.getElem_append_left hlen_l
       _ = [LT[k - 1]'(by omega)][(A.filter isT).length - (A.filter isT).length]'(by simp) := List.getElem_append_right (le_refl _)
       _ = LT[k - 1]'(by omega) := by simp
    simp only [hP_T_eq,List.getElem_take] at h1
    exact h1
   have := (List.Nodup.getElem_inj_iff hLT_nd).mp hidx_eq
   omega
  have hL0_sp : L0 = A ++ [LT[k - 1]'(by omega)] ++ B ++ [a] ++ Q := by
   simp only [hsp,hP_split,List.append_assoc];rfl
  have hnx := next_tree_src_eq isT L0 hnd0 hsrc_next0 A B Q (LT[k - 1]'(by omega)) a hL0_sp hB_F
  rw [if_pos (List.mem_filter.mp (List.getElem_mem _)).2] at hnx
  exact hnx.symm
 let tokOf : PDart H → Fin 6 := fun d => if isT d then tagT d else if isClose d then 3 else 2
 have htokT_01 : ∀ d ∈ L0,isT d = true → tagT d = 0 ∨ tagT d = 1 := fun d _ _ => by
  dsimp [tagT];split_ifs<;>[exact Or.inl rfl;exact Or.inr rfl]
 have hsplit := foldl_decodeStep_split L0 isT isClose (fun d => num d.1.1) tagT htokT_01
  (next0 + 1,[next0],[]) [] ePrev hsrc_split
 have hmapIdx_eq : (M.map fun d => (isClose d,num d.1.1)) =
  M.mapIdx (fun i d => (decide (M.idxOf d.rev < i),num d.1.1)) := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_map,List.getElem_mapIdx,isClose]
    have hM_nd : M.Nodup := hnd0.filter (fun d => !isT d)
    rw [List.Nodup.idxOf_getElem hM_nd i (by simpa using hi1)]
 have hnc_res := nonCrossing_stack_correct M hM_nc0 num [] []
 rw [← hmapIdx_eq] at hnc_res
 obtain ⟨hnc_st,hnc_sub,_,hnc_mem⟩ := hnc_res
 obtain ⟨hr1,hr2,hr3,hr4⟩ := hsplit
 set eOut := ((L0.map tokOf).foldl decodeStep (next0 + 1,[next0],[],ePrev)).2.2.2
 have hfinal : ((4 :: L0.map tokOf).foldl decodeStep (next0,v0,[],ePrev)) =
  (next0 + m,[next0],[],eOut) := by
  dsimp only [List.foldl_cons]
  have h4 : decodeStep (next0,v0,[],ePrev) 4 = (next0 + 1,[next0],[],ePrev) := rfl
  rw [h4]
  exact Prod.ext (hr1.trans htnv_eq) (Prod.ext (hr2.trans htvs) (Prod.ext (hr3.trans hnc_st) rfl))
 refine ⟨4 :: L0.map tokOf,num,eOut,?_,hfinal,?_,?_,?_,?_,?_,?_⟩
 · simp only [List.length_cons,List.length_map,hL0_len]
   have hLc : L.length = 2 * H.edgeFinset.card := by
    have : L.toFinset = Finset.univ := by ext d;simp [hmem_all d]
    rw [← List.toFinset_card_of_nodup hnd,this,Finset.card_univ,card_PDart_eq_two_mul]
   omega
 · intro v
   by_cases hvr : v = root
   · subst hvr;rw [hnum_root];omega
   · have := htrng v (Finset.mem_erase.mpr ⟨hvr,by rw [hverts_all];exact Finset.mem_univ _⟩)
     rw [htnv_eq] at this;omega
 · intro v w hvw
   exact htinj v (by rw [hverts_all];simp) w (by rw [hverts_all];simp) hvw
 · intro nv h1 h2
   by_cases hr : nv = next0
   · exact ⟨root,by rw [hnum_root,hr]⟩
   · obtain ⟨v,_,hv⟩ := htsurj nv (by omega) (by rw [htnv_eq];omega)
     exact ⟨v,hv⟩
 · intro p hp;exact (hr4 p).mpr (Or.inl hp)
 · intro p hp
   rcases (hr4 p).mp hp with hp0 | hpt | hpc
   · exact Or.inl hp0
   · rcases hte_sub p hpt with hf | ⟨d,_,hd⟩
     · simp at hf
     · exact Or.inr ⟨d.1.1,d.1.2,d.2,hd⟩
   · rcases hnc_sub p hpc with hf | ⟨d,_,hd⟩
     · simp at hf
     · exact Or.inr ⟨d.1.1,d.1.2,d.2,hd⟩
 · intro u v huv
   let d : PDart H := ⟨(u,v),huv⟩
   by_cases hdT : isT d = true
   · rcases hte_mem d (List.mem_filter.mpr ⟨hmem_all0 d,hdT⟩) with h1 | h2
     · exact Or.inl ((hr4 _).mpr (Or.inr (Or.inl h1)))
     · exact Or.inr ((hr4 _).mpr (Or.inr (Or.inl h2)))
   · have hdF : (!isT d) = true := by simp [Bool.eq_false_iff.mpr hdT]
     rcases hnc_mem d (List.mem_filter.mpr ⟨hmem_all0 d,hdF⟩) with h1 | h2
     · exact Or.inl ((hr4 _).mpr (Or.inr (Or.inr h1)))
     · exact Or.inr ((hr4 _).mpr (Or.inr (Or.inr h2)))
theorem encode_graph_of_components {n : ℕ} (G : SimpleGraph (Fin n))
 (hcomp : ∀ (m : ℕ) (H : SimpleGraph (Fin m)),1 ≤ m → H.Connected →
  (∃ ι : Fin m ↪ Fin n,∀ a b,H.Adj a b ↔ G.Adj (ι a) (ι b)) →
  ∃ (T : SimpleGraph (Fin m)) (isT : PDart H → Bool) (L : List (PDart H))
   (hnd : L.Nodup) (hmem_all : ∀ d : PDart H,d ∈ L)
   (hisT : ∀ d,isT d = decide (T.Adj d.1.1 d.1.2)),
   T ≤ H ∧ T.IsAcyclic ∧ T.Connected ∧
   (∀ x ∈ L,(nextOf L x).1.1 = if isT x then x.1.2 else x.1.1) ∧
   (L.filter isT).length = 2 * (m - 1) ∧
   NonCrossing PDart.rev (L.filter isT) ∧
   NonCrossing PDart.rev (L.filter fun d => !isT d) ∧
   (∀ d1 d2 : PDart H,d1.1.1 = d2.1.1 →
    ∃ k : ℕ,(rotPerm L isT hnd (fun d _ => hmem_all d.rev) (by
     intro d;simp [hisT,PDart.rev,adj_comm]) ^ k) ⟨d1,hmem_all d1⟩ = ⟨d2,hmem_all d2⟩)) :
 ∃ c : Fin (7 * n) → Fin 6,Nonempty (G ≃g decodeGraph n (List.ofFn c)) := by
 let compSet (C : G.ConnectedComponent) : Finset (Fin n) :=
  Finset.univ.filter fun v => G.connectedComponentMk v = C
 let compList := (Finset.univ : Finset G.ConnectedComponent).toList
 have hcomp_nd : compList.Nodup := Finset.nodup_toList _
 have hcomp_mem : ∀ C : G.ConnectedComponent,C ∈ compList := fun C =>
  Finset.mem_toList.mpr (Finset.mem_univ C)
 have hbuild : ∀ (cs : List G.ConnectedComponent),cs.Nodup →
  ∀ (next0 : ℕ) (v0 : List ℕ) (ePrev : List (ℕ × ℕ)),
  ∃ (toks : List (Fin 6)) (num : Fin n → ℕ) (vOut : List ℕ) (eOut : List (ℕ × ℕ)),
   toks.length ≤ 7 * (cs.map fun C => (compSet C).card).sum ∧
   toks.foldl decodeStep (next0,v0,[],ePrev) =
    (next0 + (cs.map fun C => (compSet C).card).sum,vOut,[],eOut) ∧
   (∀ v : Fin n,G.connectedComponentMk v ∈ cs →
    next0 ≤ num v ∧ num v < next0 + (cs.map fun C => (compSet C).card).sum) ∧
   (∀ v w : Fin n,G.connectedComponentMk v ∈ cs → G.connectedComponentMk w ∈ cs →
    num v = num w → v = w) ∧
   (∀ p ∈ ePrev,p ∈ eOut) ∧
   (∀ p ∈ eOut,p ∈ ePrev ∨ ∃ u v : Fin n,
    G.connectedComponentMk u ∈ cs ∧ G.Adj u v ∧ (p = (num u,num v) ∨ p = (num v,num u))) ∧
   (∀ u v : Fin n,G.connectedComponentMk u ∈ cs → G.Adj u v →
    (num u,num v) ∈ eOut ∨ (num v,num u) ∈ eOut) := by
  intro cs hnd_cs
  induction cs with
  | nil =>
    intro next0 v0 ePrev
    exact ⟨[],fun _ => next0,v0,ePrev,by simp,by simp,by simp,by simp,
     fun p hp => hp,fun p hp => Or.inl hp,by simp⟩
  | cons C rest ih =>
    intro next0 v0 ePrev
    have hC_not : C ∉ rest := (List.nodup_cons.mp hnd_cs).1
    have hnd_r : rest.Nodup := (List.nodup_cons.mp hnd_cs).2
    let S := compSet C
    let m := S.card
    have hm : 1 ≤ m := by
     obtain ⟨v,hv⟩ := C.exists_rep
     exact Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
    let eqS : Fin m ≃ {v : Fin n // v ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let ι : Fin m ↪ Fin n := eqS.toEmbedding.trans (Function.Embedding.subtype _)
    let H : SimpleGraph (Fin m) := G.comap ι
    have hH_conn : H.Connected := by
     have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
     refine ⟨fun a b => ?_⟩
     have hma : G.connectedComponentMk (ι a) = C := (Finset.mem_filter.mp (eqS a).2).2
     have hmb : G.connectedComponentMk (ι b) = C := (Finset.mem_filter.mp (eqS b).2).2
     obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hma.trans hmb.symm)
     have hpull : ∀ {x y : Fin n} (q : G.Walk x y),G.connectedComponentMk x = C →
      ∀ (hx : x ∈ S) (hy : y ∈ S),H.Reachable (eqS.symm ⟨x,hx⟩) (eqS.symm ⟨y,hy⟩) := by
      intro x y q hxC hx hy
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x z y hxz qr ihq =>
        have hzC : G.connectedComponentMk z = C :=
         (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hxz.symm)).trans hxC
        have hz : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hzC⟩
        have hadj : H.Adj (eqS.symm ⟨x,hx⟩) (eqS.symm ⟨z,hz⟩) := by
         change G.Adj (ι (eqS.symm ⟨x,hx⟩)) (ι (eqS.symm ⟨z,hz⟩))
         simpa [ι] using hxz
        exact hadj.reachable.trans (ihq hzC hz hy)
     have := hpull p hma (eqS a).2 (eqS b).2
     simpa [ι] using this
    obtain ⟨T,isT,L,hnd,hmem_all,hisT,hT_le,hT_acyc,hT_conn,hsrc_next,hT_len,hT_nc,hM_nc,hrot_trans⟩ :=
     hcomp m H hm hH_conn ⟨ι,fun _ _ => Iff.rfl⟩
    obtain ⟨tokC,numC,eMid,hlenC,hfoldC,hrngC,hinjC,_,heC_sup,heC_sub,heC_mem⟩ :=
     encode_component_of_nc hm hH_conn T hT_le hT_acyc hT_conn isT hisT L hnd hmem_all
      hsrc_next hT_len hT_nc hM_nc hrot_trans next0 v0 ePrev
    obtain ⟨tokR,numR,vOut,eOut,hlenR,hfoldR,hrngR,hinjR,heR_sup,heR_sub,heR_mem⟩ :=
     ih hnd_r (next0 + m) [next0] eMid
    let num : Fin n → ℕ := fun v =>
     if hv : v ∈ S then numC (eqS.symm ⟨v,hv⟩) else numR v
    refine ⟨tokC ++ tokR,num,vOut,eOut,?_,?_,?_,?_,?_,?_,?_⟩
    · dsimp only [m,S] at hlenC
      rw [List.length_append,List.map_cons,List.sum_cons];omega
    · rw [List.foldl_append,hfoldC,hfoldR]
      exact Prod.ext (by rw [List.map_cons,List.sum_cons];dsimp only [m,S];omega) rfl
    · intro v hv
      simp only [List.mem_cons] at hv
      by_cases hvs : v ∈ S
      · dsimp only [num];rw [dif_pos hvs]
        have := hrngC (eqS.symm ⟨v,hvs⟩);dsimp only [m,S] at this
        rw [List.map_cons,List.sum_cons];omega
      · dsimp only [num];rw [dif_neg hvs]
        have hvr : G.connectedComponentMk v ∈ rest := hv.resolve_left (fun h => hvs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
        have := hrngR v hvr;dsimp only [m,S] at this
        rw [List.map_cons,List.sum_cons];omega
    · intro v w hv hw hvw
      simp only [List.mem_cons] at hv hw
      by_cases hvs : v ∈ S<;>by_cases hws : w ∈ S
      · dsimp only [num] at hvw;rw [dif_pos hvs,dif_pos hws] at hvw
        have := eqS.symm.injective (hinjC hvw)
        exact congrArg Subtype.val this
      · exfalso;dsimp only [num] at hvw;rw [dif_pos hvs,dif_neg hws] at hvw
        have hwr : G.connectedComponentMk w ∈ rest := hw.resolve_left (fun h => hws (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
        have := hrngC (eqS.symm ⟨v,hvs⟩);have := hrngR w hwr;omega
      · exfalso;dsimp only [num] at hvw;rw [dif_neg hvs,dif_pos hws] at hvw
        have hvr : G.connectedComponentMk v ∈ rest := hv.resolve_left (fun h => hvs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
        have := hrngR v hvr;have := hrngC (eqS.symm ⟨w,hws⟩);omega
      · dsimp only [num] at hvw;rw [dif_neg hvs,dif_neg hws] at hvw
        exact hinjR v w (hv.resolve_left (fun h => hvs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))
         (hw.resolve_left (fun h => hws (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))) hvw
    · intro p hp;exact heR_sup p (heC_sup p hp)
    · intro p hp
      rcases heR_sub p hp with hpm | ⟨u,v,hur,huv,hpuv⟩
      · rcases heC_sub p hpm with hp0 | ⟨a,b,hab,hpab⟩
        · exact Or.inl hp0
        · have haS : ι a ∈ S := (eqS a).2
          have hbS : ι b ∈ S := (eqS b).2
          have hma : G.connectedComponentMk (ι a) = C := (Finset.mem_filter.mp haS).2
          refine Or.inr ⟨ι a,ι b,by rw [hma];exact List.mem_cons_self ..,hab,?_⟩
          have hna : num (ι a) = numC a := by dsimp only [num];rw [dif_pos haS];simp [ι]
          have hnb : num (ι b) = numC b := by dsimp only [num];rw [dif_pos hbS];simp [ι]
          rwa [hna,hnb]
      · have hu_notS : u ∉ S := fun h => hC_not ((Finset.mem_filter.mp h).2 ▸ hur)
        have hv_notS : v ∉ S := fun h => hC_not (((SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable huv)).trans (Finset.mem_filter.mp h).2) ▸ hur)
        refine Or.inr ⟨u,v,List.mem_cons_of_mem _ hur,huv,?_⟩
        dsimp only [num];rwa [dif_neg hu_notS,dif_neg hv_notS]
    · intro u v hu huv
      simp only [List.mem_cons] at hu
      by_cases huS : u ∈ S
      · have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
         (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable huv.symm)).trans (Finset.mem_filter.mp huS).2⟩
        have hab : H.Adj (eqS.symm ⟨u,huS⟩) (eqS.symm ⟨v,hvS⟩) := by
         change G.Adj (ι (eqS.symm ⟨u,huS⟩)) (ι (eqS.symm ⟨v,hvS⟩));simpa [ι] using huv
        rcases heC_mem _ _ hab with h1 | h2
        · exact Or.inl (heR_sup _ (by simpa [num,huS,hvS] using h1))
        · exact Or.inr (heR_sup _ (by simpa [num,huS,hvS] using h2))
      · have hur : G.connectedComponentMk u ∈ rest := hu.resolve_left (fun h => huS (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
        have hvS : v ∉ S := fun h => huS (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
         (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable huv)).trans (Finset.mem_filter.mp h).2⟩)
        simpa [num,huS,hvS] using heR_mem u v hur huv
 have hsum_n : (compList.map fun C => (compSet C).card).sum = n := by
  have h1 : (compList.map fun C => (compSet C).card).sum = ∑ C ∈ compList.toFinset,(compSet C).card :=
   (List.sum_toFinset (fun C => (compSet C).card) hcomp_nd).symm
  rw [h1,show compList.toFinset = Finset.univ by ext C;simp [hcomp_mem C]]
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
   (t := (Finset.univ : Finset G.ConnectedComponent)) (f := G.connectedComponentMk)
   (fun _ _ => Finset.mem_univ _)
  simpa [compSet] using h.symm
 obtain ⟨toks,num,_,eOut,hlen,hfold,hrng,hinj,_,he_sub,he_mem⟩ :=
  hbuild compList hcomp_nd 0 [] []
 rw [hsum_n] at hlen hfold hrng
 let padded := toks ++ List.replicate (7 * n - toks.length) (5 : Fin 6)
 have hpad_len : padded.length = 7 * n := by simp [padded];omega
 let code : Fin (7 * n) → Fin 6 := fun i => padded[i.val]'(by rw [hpad_len];exact i.isLt)
 have hofFn : List.ofFn code = padded := List.ext_getElem (by simp [hpad_len]) (fun i hi1 hi2 => by simp [code])
 have he_eq : decodeEdges (List.ofFn code) = eOut := by
  rw [hofFn];unfold decodeEdges;dsimp [padded]
  rw [List.foldl_append,hfold,foldl_decodeStep_pad]
 let isoFun : Fin n → Fin n := fun v => ⟨num v,by have := hrng v (hcomp_mem _);omega⟩
 have hiso_inj : Function.Injective isoFun := fun v w h =>
  hinj v w (hcomp_mem _) (hcomp_mem _) (congrArg Fin.val h)
 let iso : Fin n ≃ Fin n := Equiv.ofBijective isoFun (Finite.injective_iff_bijective.mp hiso_inj)
 refine ⟨code,⟨⟨iso,fun {u v} => ?_⟩⟩⟩
 change (decodeGraph n (List.ofFn code)).Adj (iso u) (iso v) ↔ G.Adj u v
 unfold decodeGraph
 rw [SimpleGraph.fromRel_adj,he_eq]
 constructor
 · rintro ⟨hne,h1 | h2⟩
   · rcases he_sub _ h1 with hf | ⟨a,b,_,hab,heq⟩
     · simp at hf
     · rcases heq with heq | heq
       · have ha : a = u := hinj a u (hcomp_mem _) (hcomp_mem _) (congrArg Prod.fst heq).symm
         have hb : b = v := hinj b v (hcomp_mem _) (hcomp_mem _) (congrArg Prod.snd heq).symm
         rwa [← ha,← hb]
       · have ha : a = v := hinj a v (hcomp_mem _) (hcomp_mem _) (congrArg Prod.snd heq).symm
         have hb : b = u := hinj b u (hcomp_mem _) (hcomp_mem _) (congrArg Prod.fst heq).symm
         exact (ha ▸ hb ▸ hab).symm
   · rcases he_sub _ h2 with hf | ⟨a,b,_,hab,heq⟩
     · simp at hf
     · rcases heq with heq | heq
       · have ha : a = v := hinj a v (hcomp_mem _) (hcomp_mem _) (congrArg Prod.fst heq).symm
         have hb : b = u := hinj b u (hcomp_mem _) (hcomp_mem _) (congrArg Prod.snd heq).symm
         exact (ha ▸ hb ▸ hab).symm
       · have ha : a = u := hinj a u (hcomp_mem _) (hcomp_mem _) (congrArg Prod.snd heq).symm
         have hb : b = v := hinj b v (hcomp_mem _) (hcomp_mem _) (congrArg Prod.fst heq).symm
         rwa [← ha,← hb]
 · intro huv
   exact ⟨fun h => huv.ne (iso.injective h),he_mem u v (hcomp_mem _) huv⟩
end OPGUps.Enc
namespace OPGUps.Geom
abbrev Pt := ℝ × ℝ
noncomputable def crossUp (p a b : Pt) : Bool :=
 decide (a.2 ≤ p.2 ∧ p.2 < b.2 ∧ (p.1 - a.1) * (b.2 - a.2) < (p.2 - a.2) * (b.1 - a.1))
noncomputable def crossSeg (p a b : Pt) : ZMod 2 :=
 (if crossUp p a b then 1 else 0) + (if crossUp p b a then 1 else 0)
def cycleSegs : List Pt → List (Pt × Pt)
 | [] => []
 | a :: rest => go a a rest
where
 go (first cur : Pt) : List Pt → List (Pt × Pt)
  | [] => [(cur,first)]
  | nxt :: rest => (cur,nxt) :: go first nxt rest
def onSeg (p a b : Pt) : Prop :=
 p ∈ segment ℝ a b
noncomputable def wind (γ : List Pt) (p : Pt) : ZMod 2 :=
 ((cycleSegs γ).map fun s => crossSeg p s.1 s.2).sum
lemma crossSeg_symm (p a b : Pt) : crossSeg p a b = crossSeg p b a := by
 unfold crossSeg;ring
lemma crossUp_iff_of_not_onSeg {p a b : Pt} (hnot : ¬ onSeg p a b) (hab : a.2 < b.2)
 (h1 : a.2 ≤ p.2) (h2 : p.2 < b.2) :
 (p.1 - a.1) * (b.2 - a.2) ≠ (p.2 - a.2) * (b.1 - a.1) := by
 intro heq
 apply hnot
 refine ⟨1 - (p.2 - a.2) / (b.2 - a.2),(p.2 - a.2) / (b.2 - a.2),?_,?_,by ring,?_⟩
 · have hd : 0 < b.2 - a.2 := sub_pos.mpr hab
   rw [sub_nonneg,div_le_one hd];linarith
 · exact div_nonneg (sub_nonneg.mpr h1) (sub_pos.mpr hab).le
 · have hd : b.2 - a.2 ≠ 0 := (sub_pos.mpr hab).ne'
   ext<;>dsimp<;>field_simp<;>linarith
noncomputable def crossUpAt (p a b : Pt) : ZMod 2 :=
 if a.2 ≤ p.2 ∧ p.2 < b.2 ∧ (p.1 - a.1) * (b.2 - a.2) < (p.2 - a.2) * (b.1 - a.1)
 then 1 else 0
lemma crossSeg_eq_sum (p a b : Pt) : crossSeg p a b = crossUpAt p a b + crossUpAt p b a := by
 unfold crossSeg crossUpAt crossUp
 simp [decide_eq_true_eq]
lemma crossSeg_const_away {p q a b : Pt} (hpa : a.2 ≠ p.2) (hpb : b.2 ≠ p.2)
 (hy_a : |q.2 - p.2| < |a.2 - p.2|) (hy_b : |q.2 - p.2| < |b.2 - p.2|)
 (hseg : ∀ t : ℝ,0 ≤ t → t ≤ 1 → ¬ onSeg ((1 - t) • p + t • q) a b) :
 crossSeg q a b = crossSeg p a b := by
 have same_lt : ∀ x : ℝ,x ≠ p.2 → |q.2 - p.2| < |x - p.2| →
  (x ≤ q.2 ↔ x ≤ p.2) ∧ (q.2 < x ↔ p.2 < x) := by
  intro x hx hlt
  have := abs_lt.mp hlt
  constructor<;>rcases lt_or_gt_of_ne hx with h | h
  · rw [abs_of_neg (sub_neg.mpr h)] at this;constructor<;>intro<;>linarith
  · rw [abs_of_pos (sub_pos.mpr h)] at this;constructor<;>intro<;>linarith
  · rw [abs_of_neg (sub_neg.mpr h)] at this;constructor<;>intro<;>linarith
  · rw [abs_of_pos (sub_pos.mpr h)] at this;constructor<;>intro<;>linarith
 have ha := same_lt a.2 hpa hy_a
 have hb := same_lt b.2 hpb hy_b
 have aux : ∀ u v : Pt,
  (u.2 ≤ q.2 ↔ u.2 ≤ p.2) → (q.2 < v.2 ↔ p.2 < v.2) →
  (∀ t : ℝ,0 ≤ t → t ≤ 1 → ¬ onSeg ((1 - t) • p + t • q) u v) →
  crossUpAt q u v = crossUpAt p u v := by
  intro u v hu hv hno
  unfold crossUpAt
  by_cases hcond : u.2 ≤ p.2 ∧ p.2 < v.2
  · have hcondq : u.2 ≤ q.2 ∧ q.2 < v.2 := ⟨hu.mpr hcond.1,hv.mpr hcond.2⟩
    have hdet_ne : ∀ t : ℝ,0 ≤ t → t ≤ 1 →
     (((1 - t) • p + t • q).1 - u.1) * (v.2 - u.2) -
     (((1 - t) • p + t • q).2 - u.2) * (v.1 - u.1) ≠ 0 := by
     intro t ht0 ht1 hzero
     have hr1 : u.2 ≤ ((1 - t) • p + t • q).2 := by
      change u.2 ≤ (1 - t) * p.2 + t * q.2
      nlinarith [hcond.1,hcondq.1]
     have hr2 : ((1 - t) • p + t • q).2 < v.2 := by
      change (1 - t) * p.2 + t * q.2 < v.2
      have h1 : (1 - t) * (v.2 - p.2) ≥ 0 := mul_nonneg (by linarith) (by linarith [hcond.2])
      have h2 : t * (v.2 - q.2) ≥ 0 := mul_nonneg ht0 (by linarith [hcondq.2])
      by_cases h0 : t = 0
      · subst h0;linarith [hcond.2]
      · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
        nlinarith [mul_pos htp (sub_pos.mpr hcondq.2)]
     exact crossUp_iff_of_not_onSeg (hno t ht0 ht1) (lt_of_le_of_lt hcond.1 hcond.2) hr1 hr2
      (sub_eq_zero.mp hzero)
    let f : ℝ → ℝ := fun t =>
     (((1 - t) • p + t • q).1 - u.1) * (v.2 - u.2) -
     (((1 - t) • p + t • q).2 - u.2) * (v.1 - u.1)
    have hcont : ContinuousOn f (Set.Icc 0 1) := by
     dsimp [f];fun_prop
    have h0 : f 0 = (p.1 - u.1) * (v.2 - u.2) - (p.2 - u.2) * (v.1 - u.1) := by
     simp [f]
    have h1 : f 1 = (q.1 - u.1) * (v.2 - u.2) - (q.2 - u.2) * (v.1 - u.1) := by
     simp [f]
    have hsame_sign : f 1 < 0 ↔ f 0 < 0 := by
     constructor<;>intro hneg<;>by_contra hpos
     · have hge : 0 ≤ f 0 := le_of_not_gt hpos
       have hmem : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := ⟨hneg.le,hge⟩
       obtain ⟨t,ht,hft⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
       exact hdet_ne t ht.1 ht.2 hft
     · have hge : 0 ≤ f 1 := le_of_not_gt hpos
       have hmem : (0 : ℝ) ∈ Set.Icc (f 0) (f 1) := ⟨hneg.le,hge⟩
       obtain ⟨t,ht,hft⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
       exact hdet_ne t ht.1 ht.2 hft
    simp only [hcondq,hcond,true_and]
    have : ((q.1 - u.1) * (v.2 - u.2) < (q.2 - u.2) * (v.1 - u.1)) ↔
     ((p.1 - u.1) * (v.2 - u.2) < (p.2 - u.2) * (v.1 - u.1)) := by
     rw [h0,h1] at hsame_sign
     exact ⟨fun h => sub_neg.mp (hsame_sign.mp (sub_neg.mpr h)),
      fun h => sub_neg.mp (hsame_sign.mpr (sub_neg.mpr h))⟩
    simp [this]
  · have hcondq : ¬ (u.2 ≤ q.2 ∧ q.2 < v.2) := by
     intro hc;exact hcond ⟨hu.mp hc.1,hv.mp hc.2⟩
    rw [if_neg (fun h => hcondq ⟨h.1,h.2.1⟩),if_neg (fun h => hcond ⟨h.1,h.2.1⟩)]
 rw [crossSeg_eq_sum,crossSeg_eq_sum,
  aux a b ha.1 hb.2 hseg,
  aux b a hb.1 ha.2 (fun t h0 h1 h => hseg t h0 h1 (by rw [onSeg,segment_symm] at h;exact h))]
lemma wind_local_const_nonhoriz {γ : List Pt} (hlen : 2 ≤ γ.length)
 (hnh : ∀ s ∈ cycleSegs γ,s.1.2 ≠ s.2.2)
 {p : Pt} (hnot : ∀ s ∈ cycleSegs γ,¬ onSeg p s.1 s.2) :
 ∃ ε : ℝ,0 < ε ∧ ∀ q : Pt,|q.1 - p.1| < ε → |q.2 - p.2| < ε → wind γ q = wind γ p := by
 classical
 have hdist_seg : ∀ s ∈ cycleSegs γ,∃ δ : ℝ,0 < δ ∧
  ∀ q : Pt,|q.1 - p.1| < δ → |q.2 - p.2| < δ →
  ∀ t : ℝ,0 ≤ t → t ≤ 1 → ¬ onSeg ((1 - t) • p + t • q) s.1 s.2 := by
  intro s hs
  have hcl : IsClosed (segment ℝ s.1 s.2) := by
   have : segment ℝ s.1 s.2 = (fun t : ℝ => (1 - t) • s.1 + t • s.2) '' Set.Icc 0 1 := by
    ext x;constructor
    · rintro ⟨a,b,ha,hb,hab,rfl⟩
      exact ⟨b,⟨hb,by linarith⟩,by dsimp only;rw [show 1 - b = a by linarith]⟩
    · rintro ⟨t,⟨ht0,ht1⟩,rfl⟩
      exact ⟨1 - t,t,by linarith,ht0,by ring,rfl⟩
   rw [this];exact (isCompact_Icc.image (by fun_prop)).isClosed
  have hmem : p ∈ (segment ℝ s.1 s.2)ᶜ := hnot s hs
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl p hmem
  refine ⟨δ / 2,by linarith,fun q hq1 hq2 t ht0 ht1 hon => ?_⟩
  apply hball _ hon
  rw [Metric.mem_ball,Prod.dist_eq]
  have hd1 : |((1 - t) • p + t • q).1 - p.1| ≤ |q.1 - p.1| := by
   have : ((1 - t) • p + t • q).1 - p.1 = t * (q.1 - p.1) := by dsimp;ring
   rw [this,abs_mul,abs_of_nonneg ht0]
   nlinarith [abs_nonneg (q.1 - p.1)]
  have hd2 : |((1 - t) • p + t • q).2 - p.2| ≤ |q.2 - p.2| := by
   have : ((1 - t) • p + t • q).2 - p.2 = t * (q.2 - p.2) := by dsimp;ring
   rw [this,abs_mul,abs_of_nonneg ht0]
   nlinarith [abs_nonneg (q.2 - p.2)]
  exact max_lt (by rw [Real.dist_eq];linarith) (by rw [Real.dist_eq];linarith)
 let halfContrib (p q a b : Pt) : ZMod 2 :=
  if a.2 = p.2 then
   (if p.1 < a.1 ∧ a.2 < b.2 then 1 else 0) +
   (if p.1 < a.1 ∧ q.2 < a.2 then 1 else 0)
  else 0
 have hvertex_eq : ∀ s ∈ cycleSegs γ,∃ δ : ℝ,0 < δ ∧
  ∀ q : Pt,|q.1 - p.1| < δ → |q.2 - p.2| < δ →
  crossSeg q s.1 s.2 - crossSeg p s.1 s.2 =
  (if s.1.2 = p.2 ∧ p.1 < s.1.1 ∧ q.2 < p.2 then (1 : ZMod 2) else 0) +
  (if s.2.2 = p.2 ∧ p.1 < s.2.1 ∧ q.2 < p.2 then (1 : ZMod 2) else 0) := by
  intro s hs
  obtain ⟨δs,hδs,hno⟩ := hdist_seg s hs
  have hnh_s : s.1.2 ≠ s.2.2 := hnh s hs
  have hpt_ne : ∀ a : Pt,a = s.1 ∨ a = s.2 → a ≠ p := by
   intro a ha heq
   subst heq
   apply hnot s hs
   rcases ha with rfl | rfl
   · exact left_mem_segment ℝ _ _
   · exact right_mem_segment ℝ _ _
  have hdiff : ∀ a b : Pt,a ≠ p → b ≠ p → a.2 ≠ b.2 →
   ∃ δ : ℝ,0 < δ ∧ ∀ q : Pt,|q.1 - p.1| < δ → |q.2 - p.2| < δ →
   (a.2 = p.2 → crossUpAt q a b - crossUpAt p a b =
    if p.1 < a.1 ∧ a.2 < b.2 ∧ q.2 < p.2 then 1 else 0) ∧
   (a.2 = p.2 → crossUpAt q b a - crossUpAt p b a =
    if p.1 < a.1 ∧ b.2 < a.2 ∧ q.2 < p.2 then 1 else 0) := by
   intro a b ha hb hab
   by_cases hay : a.2 = p.2
   · have hax : a.1 ≠ p.1 := fun h => ha (Prod.ext h hay)
     have hax_pos : 0 < |a.1 - p.1| := abs_pos.mpr (sub_ne_zero.mpr hax)
     have hby_pos : 0 < |b.2 - a.2| := abs_pos.mpr (sub_ne_zero.mpr hab.symm)
     let slope : ℝ := |b.1 - a.1| / |b.2 - a.2|
     let δ : ℝ := min (|b.2 - a.2| / 2) (|a.1 - p.1| / (2 * (slope + 1)))
     have hδ : 0 < δ := by positivity
     refine ⟨δ,hδ,fun q hq1 hq2 => ?_⟩
     have hq2' : |q.2 - a.2| < |b.2 - a.2| := calc
      |q.2 - a.2| = |q.2 - p.2| := by rw [hay]
      _ < δ := hq2
      _ ≤ |b.2 - a.2| / 2 := min_le_left _ _
      _ < |b.2 - a.2| := by linarith
     have hterm_bd : |q.2 - a.2| * |b.1 - a.1| < |a.1 - p.1| * |b.2 - a.2| / 2 := by
      have h1 : |q.2 - a.2| < |a.1 - p.1| / (2 * (slope + 1)) := by
       rw [hay];exact lt_of_lt_of_le hq2 (min_le_right _ _)
      have hs_nn : 0 ≤ slope := by positivity
      have h2 : |q.2 - a.2| * (slope + 1) < |a.1 - p.1| / 2 := by
       have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (slope + 1))).mp h1
       linarith
      have h3 : |q.2 - a.2| * slope < |a.1 - p.1| / 2 := by nlinarith [abs_nonneg (q.2 - a.2)]
      have h4 : |q.2 - a.2| * |b.1 - a.1| = |q.2 - a.2| * slope * |b.2 - a.2| := by
       dsimp [slope];field_simp
      rw [h4];nlinarith
     have hq1_bd : |q.1 - p.1| * |b.2 - a.2| < |a.1 - p.1| * |b.2 - a.2| / 2 := by
      have h1 : |q.1 - p.1| < |a.1 - p.1| / (2 * (slope + 1)) :=
       lt_of_lt_of_le hq1 (min_le_right _ _)
      have hs_nn : 0 ≤ slope := by positivity
      have h2 : |q.1 - p.1| < |a.1 - p.1| / 2 := by
       have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (slope + 1))).mp h1
       nlinarith [abs_nonneg (q.1 - p.1)]
      nlinarith
     have hside : ∀ (hba : a.2 < b.2),
      ((q.1 - a.1) * (b.2 - a.2) < (q.2 - a.2) * (b.1 - a.1)) ↔ p.1 < a.1 := by
      intro hba
      have hpos : 0 < b.2 - a.2 := sub_pos.mpr hba
      rw [abs_of_pos hpos] at hterm_bd hq1_bd
      have hrew : (q.1 - a.1) * (b.2 - a.2) - (q.2 - a.2) * (b.1 - a.1) =
       (p.1 - a.1) * (b.2 - a.2) + (q.1 - p.1) * (b.2 - a.2) - (q.2 - a.2) * (b.1 - a.1) := by ring
      have he1 := (abs_lt.mp (show |(q.1 - p.1) * (b.2 - a.2)| < |a.1 - p.1| * (b.2 - a.2) / 2 by
       rw [abs_mul,abs_of_pos hpos];exact hq1_bd)).1
      have he2 := (abs_lt.mp (show |(q.1 - p.1) * (b.2 - a.2)| < |a.1 - p.1| * (b.2 - a.2) / 2 by
       rw [abs_mul,abs_of_pos hpos];exact hq1_bd)).2
      have hf1 := (abs_lt.mp (show |(q.2 - a.2) * (b.1 - a.1)| < |a.1 - p.1| * (b.2 - a.2) / 2 by
       rw [abs_mul];exact hterm_bd)).1
      have hf2 := (abs_lt.mp (show |(q.2 - a.2) * (b.1 - a.1)| < |a.1 - p.1| * (b.2 - a.2) / 2 by
       rw [abs_mul];exact hterm_bd)).2
      rcases lt_or_gt_of_ne hax with hlt | hgt
      · rw [abs_of_neg (sub_neg.mpr hlt)] at he1 he2 hf1 hf2
        constructor<;>intro<;>nlinarith
      · rw [abs_of_pos (sub_pos.mpr hgt)] at he1 he2 hf1 hf2
        constructor<;>intro<;>nlinarith
     have hside' : ∀ (hba : b.2 < a.2),
      ((q.1 - b.1) * (a.2 - b.2) < (q.2 - b.2) * (a.1 - b.1)) ↔ p.1 < a.1 := by
      intro hba
      have hpos : 0 < a.2 - b.2 := sub_pos.mpr hba
      have hrew : (q.1 - b.1) * (a.2 - b.2) - (q.2 - b.2) * (a.1 - b.1) =
       (p.1 - a.1) * (a.2 - b.2) + (q.1 - p.1) * (a.2 - b.2) + (q.2 - a.2) * (b.1 - a.1) := by ring
      rw [abs_of_neg (sub_neg.mpr hba)] at hterm_bd hq1_bd
      have he := abs_lt.mp (show |(q.1 - p.1) * (a.2 - b.2)| < |a.1 - p.1| * (a.2 - b.2) / 2 by
       rw [abs_mul,abs_of_pos hpos];linarith)
      have hf := abs_lt.mp (show |(q.2 - a.2) * (b.1 - a.1)| < |a.1 - p.1| * (a.2 - b.2) / 2 by
       rw [abs_mul];linarith)
      rcases lt_or_gt_of_ne hax with hlt | hgt
      · rw [abs_of_neg (sub_neg.mpr hlt)] at he hf
        constructor<;>intro<;>nlinarith
      · rw [abs_of_pos (sub_pos.mpr hgt)] at he hf
        constructor<;>intro<;>nlinarith
     constructor
     · intro _
       rcases lt_or_gt_of_ne hab with hlt | hgt
       · unfold crossUpAt
         have hqb : q.2 < b.2 := by
          have := (abs_lt.mp hq2').2
          rw [abs_of_pos (sub_pos.mpr hlt)] at this;linarith
         have hpa : a.2 ≤ p.2 ∧ p.2 < b.2 := ⟨hay.le,hay ▸ hlt⟩
         simp only [hqb,hpa.1,hpa.2,le_rfl,true_and,and_true,hay,hside hlt]
         by_cases hx : p.1 < a.1<;>by_cases hy : q.2 < p.2
         · rw [if_neg (fun h => not_le.mpr hy h.1),
            if_pos (by nlinarith : (p.1 - a.1) * (b.2 - p.2) < (p.2 - p.2) * (b.1 - a.1)),
            if_pos ⟨hx,hy⟩];decide
         · rw [if_pos ⟨not_lt.mp hy,by rw [← hay];exact (hside hlt).mpr hx⟩,
            if_pos (by nlinarith : (p.1 - a.1) * (b.2 - p.2) < (p.2 - p.2) * (b.1 - a.1)),
            if_neg (fun h => hy h.2)];simp
         · rw [if_neg (fun h => not_le.mpr hy h.1),
            if_neg (fun h => hx (by nlinarith)),
            if_neg (fun h => hx h.1)];simp
         · rw [if_neg (fun h => hx ((hside hlt).mp (by rw [hay];exact h.2))),
            if_neg (fun h => hx (by nlinarith)),
            if_neg (fun h => hx h.1)];simp
       · unfold crossUpAt
         have h1 : ¬ (p.2 < b.2) := by linarith
         have h2 : ¬ (q.2 < b.2) := by
          have := (abs_lt.mp hq2').1
          rw [abs_of_neg (sub_neg.mpr hgt)] at this;linarith
         simp [h1,h2,show ¬ (a.2 < b.2) by linarith]
     · intro _
       rcases lt_or_gt_of_ne hab with hlt | hgt
       · unfold crossUpAt
         have h1 : ¬ (p.2 < a.2) := by linarith
         have h2 : ¬ (b.2 ≤ q.2) := by
          have := (abs_lt.mp hq2').2
          rw [abs_of_pos (sub_pos.mpr hlt)] at this;linarith
         have h3 : ¬ (b.2 ≤ p.2) := by linarith
         simp [h1,h2,h3,show ¬ (b.2 < a.2) by linarith]
       · unfold crossUpAt
         have hbq : b.2 ≤ q.2 := by
          have := (abs_lt.mp hq2').1
          rw [abs_of_neg (sub_neg.mpr hgt)] at this;linarith
         have hbp : b.2 ≤ p.2 := by linarith
         have hnotp : ¬ (p.2 < a.2) := by linarith
         simp only [hbq,hbp,hay,true_and,false_and,and_false,lt_irrefl,if_false,sub_zero]
         have hsd : ((q.1 - b.1) * (p.2 - b.2) < (q.2 - b.2) * (a.1 - b.1)) ↔ p.1 < a.1 := by
          have := hside' hgt;rwa [hay] at this
         by_cases hx : p.1 < a.1<;>by_cases hy : q.2 < p.2 <;>
          simp [hx,hy,hsd,show b.2 < p.2 by linarith]
   · exact ⟨1,one_pos,fun _ _ _ => ⟨fun h => (hay h).elim,fun h => (hay h).elim⟩⟩
  obtain ⟨δ1,hδ1,hd1⟩ := hdiff s.1 s.2 (hpt_ne s.1 (Or.inl rfl)) (hpt_ne s.2 (Or.inr rfl)) hnh_s
  obtain ⟨δ2,hδ2,hd2⟩ := hdiff s.2 s.1 (hpt_ne s.2 (Or.inr rfl)) (hpt_ne s.1 (Or.inl rfl)) hnh_s.symm
  by_cases h1 : s.1.2 = p.2
  · have h2 : s.2.2 ≠ p.2 := fun h => hnh_s (h1.trans h.symm)
    refine ⟨δ1,hδ1,fun q hq1 hq2 => ?_⟩
    obtain ⟨ha,hb⟩ := hd1 q hq1 hq2
    rw [crossSeg_eq_sum,crossSeg_eq_sum]
    have heq : crossUpAt q s.1 s.2 + crossUpAt q s.2 s.1 - (crossUpAt p s.1 s.2 + crossUpAt p s.2 s.1) =
     (crossUpAt q s.1 s.2 - crossUpAt p s.1 s.2) + (crossUpAt q s.2 s.1 - crossUpAt p s.2 s.1) := by ring
    rw [heq,ha h1,hb h1,if_neg (by tauto : ¬ (s.2.2 = p.2 ∧ p.1 < s.2.1 ∧ q.2 < p.2)),add_zero]
    rcases lt_or_gt_of_ne (h1 ▸ hnh_s : p.2 ≠ s.2.2) with hlt | hgt
    · simp [h1,hlt,show ¬ (s.2.2 < p.2) by linarith]
    · simp [h1,hgt,show ¬ (p.2 < s.2.2) by linarith]
  · by_cases h2 : s.2.2 = p.2
    · refine ⟨δ2,hδ2,fun q hq1 hq2 => ?_⟩
      obtain ⟨ha,hb⟩ := hd2 q hq1 hq2
      rw [crossSeg_eq_sum,crossSeg_eq_sum]
      have heq : crossUpAt q s.1 s.2 + crossUpAt q s.2 s.1 - (crossUpAt p s.1 s.2 + crossUpAt p s.2 s.1) =
       (crossUpAt q s.2 s.1 - crossUpAt p s.2 s.1) + (crossUpAt q s.1 s.2 - crossUpAt p s.1 s.2) := by ring
      rw [heq,ha h2,hb h2,if_neg (by tauto : ¬ (s.1.2 = p.2 ∧ p.1 < s.1.1 ∧ q.2 < p.2)),zero_add]
      rcases lt_or_gt_of_ne (h2 ▸ hnh_s.symm : p.2 ≠ s.1.2) with hlt | hgt
      · simp [h2,hlt,show ¬ (s.1.2 < p.2) by linarith]
      · simp [h2,hgt,show ¬ (p.2 < s.1.2) by linarith]
    · let δ := min δs (min |s.1.2 - p.2| |s.2.2 - p.2|)
      have hδ : 0 < δ := by
       refine lt_min hδs (lt_min ?_ ?_)<;>exact abs_pos.mpr (sub_ne_zero.mpr (by assumption))
      refine ⟨δ,hδ,fun q hq1 hq2 => ?_⟩
      have hcs := crossSeg_const_away h1 h2
       (lt_of_lt_of_le hq2 ((min_le_right _ _).trans (min_le_left _ _)))
       (lt_of_lt_of_le hq2 ((min_le_right _ _).trans (min_le_right _ _)))
       (hno q (lt_of_lt_of_le hq1 (min_le_left _ _)) (lt_of_lt_of_le hq2 (min_le_left _ _)))
      rw [hcs,sub_self]
      simp [h1,h2]
 choose δf hδf_pos hδf_eq using fun s : {s // s ∈ cycleSegs γ} => hvertex_eq s.1 s.2
 have hne_segs : (cycleSegs γ).attach.toFinset.Nonempty := by
  cases γ with
  | nil => simp at hlen
  | cons a rest =>
    cases rest with
    | nil => exact ⟨⟨(a,a),by simp [cycleSegs,cycleSegs.go]⟩,by simp⟩
    | cons b rs => exact ⟨⟨(a,b),by simp [cycleSegs,cycleSegs.go]⟩,by simp⟩
 let ε := ((cycleSegs γ).attach.toFinset).inf' hne_segs (fun s => δf s)
 have hε_pos : 0 < ε := by
  rw [Finset.lt_inf'_iff];intro s _;exact hδf_pos s
 refine ⟨ε,hε_pos,fun q hq1 hq2 => ?_⟩
 have hsub : wind γ q - wind γ p =
  ((cycleSegs γ).map fun s =>
   (if s.1.2 = p.2 ∧ p.1 < s.1.1 ∧ q.2 < p.2 then (1 : ZMod 2) else 0) +
   (if s.2.2 = p.2 ∧ p.1 < s.2.1 ∧ q.2 < p.2 then (1 : ZMod 2) else 0)).sum := by
  unfold wind
  have hdiff_sum : ∀ (l : List (Pt × Pt)) (f g : Pt × Pt → ZMod 2),
   (l.map f).sum - (l.map g).sum = (l.map fun s => f s - g s).sum := by
   intro l f g;induction l with
   | nil => simp
   | cons x xs ih => simp only [List.map_cons,List.sum_cons];rw [← ih];ring
  rw [hdiff_sum]
  congr 1
  apply List.map_congr_left
  intro s hs
  have hle : ε ≤ δf ⟨s,hs⟩ := Finset.inf'_le _ (List.mem_toFinset.mpr (List.mem_attach _ ⟨s,hs⟩))
  exact hδf_eq ⟨s,hs⟩ q (lt_of_lt_of_le hq1 hle) (lt_of_lt_of_le hq2 hle)
 have hcyc_zero : ∀ (φ : Pt → ZMod 2) (l : List Pt),
  ((cycleSegs l).map fun s => φ s.1 + φ s.2).sum = 0 := by
  intro φ l
  have hgo : ∀ (first cur : Pt) (rest : List Pt),
   ((cycleSegs.go first cur rest).map fun s => φ s.1 + φ s.2).sum =
   φ cur + φ first + 2 * (rest.map φ).sum := by
   intro first cur rest
   induction rest generalizing cur with
   | nil => simp [cycleSegs.go]
   | cons nxt rs ih => simp [cycleSegs.go,ih];ring
  cases l with
  | nil => simp [cycleSegs]
  | cons a rest =>
    change ((cycleSegs.go a a rest).map fun s => φ s.1 + φ s.2).sum = 0
    rw [hgo]
    have h2 : (2 : ZMod 2) = 0 := by decide
    calc φ a + φ a + 2 * (rest.map φ).sum
        = 2 * φ a + 2 * (rest.map φ).sum := by ring
      _ = 0 := by rw [h2];ring
 rw [← sub_eq_zero,hsub]
 exact hcyc_zero (fun a => if a.2 = p.2 ∧ p.1 < a.1 ∧ q.2 < p.2 then (1 : ZMod 2) else 0) γ
end OPGUps.Geom
namespace OPGUps.Geom
open scoped Real
lemma wind_const_on_curve {γ : List Pt} (hlen : 2 ≤ γ.length)
 (hnh : ∀ s ∈ cycleSegs γ,s.1.2 ≠ s.2.2)
 (c : ℝ → Pt) (hc : ContinuousOn c (Set.Icc 0 1))
 (havoid : ∀ t ∈ Set.Icc (0 : ℝ) 1,∀ s ∈ cycleSegs γ,¬ onSeg (c t) s.1 s.2) :
 wind γ (c 0) = wind γ (c 1) := by
 let A : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | wind γ (c t) = wind γ (c 0)}
 have hloc : ∀ t ∈ Set.Icc (0 : ℝ) 1,∃ U ∈ nhdsWithin t (Set.Icc 0 1),
  ∀ s ∈ U,wind γ (c s) = wind γ (c t) := by
  intro t ht
  obtain ⟨ε,hε,hball⟩ := wind_local_const_nonhoriz hlen hnh (havoid t ht)
  have hcont : ContinuousWithinAt c (Set.Icc 0 1) t := hc t ht
  have hmem : {q : Pt | |q.1 - (c t).1| < ε ∧ |q.2 - (c t).2| < ε} ∈ nhds (c t) := by
   refine Filter.inter_mem ?_ ?_
   · exact (isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const).mem_nhds (by simpa using hε)
   · exact (isOpen_lt (continuous_abs.comp (continuous_snd.sub continuous_const)) continuous_const).mem_nhds (by simpa using hε)
  exact ⟨c ⁻¹' {q : Pt | |q.1 - (c t).1| < ε ∧ |q.2 - (c t).2| < ε},hcont hmem,
   fun s hs => hball (c s) hs.1 hs.2⟩
 have hopenA : ∀ t ∈ A,∃ U ∈ nhdsWithin t (Set.Icc 0 1),U ∩ Set.Icc 0 1 ⊆ A := by
  intro t ht
  obtain ⟨U,hU,hEq⟩ := hloc t ht.1
  exact ⟨U,hU,fun s hs => ⟨hs.2,(hEq s hs.1).trans ht.2⟩⟩
 have hopenB : ∀ t ∈ Set.Icc (0 : ℝ) 1 \ A,∃ U ∈ nhdsWithin t (Set.Icc 0 1),
  U ∩ Set.Icc 0 1 ⊆ Set.Icc 0 1 \ A := by
  intro t ht
  obtain ⟨U,hU,hEq⟩ := hloc t ht.1
  exact ⟨U,hU,fun s hs => ⟨hs.2,fun hmem => ht.2 ⟨ht.1,(hEq s hs.1).symm.trans hmem.2⟩⟩⟩
 have hconn : IsPreconnected (Set.Icc (0 : ℝ) 1) := isPreconnected_Icc
 by_contra hne
 have h1 : (1 : ℝ) ∈ Set.Icc 0 1 \ A := ⟨by norm_num,fun h => hne h.2.symm⟩
 have h0 : (0 : ℝ) ∈ A := ⟨by norm_num,rfl⟩
 let _ := (inferInstance : TopologicalSpace (Set.Icc (0 : ℝ) 1))
 have hclopen : IsClopen {x : Set.Icc (0 : ℝ) 1 | wind γ (c x.1) = wind γ (c 0)} := by
  constructor
  · rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨U,hU,hsub⟩ := hopenB x.1 ⟨x.2,fun h => hx h.2⟩
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
    rw [nhds_subtype_eq_comap]
    exact Filter.mem_comap.mpr ⟨Metric.ball x.1 δ,Metric.ball_mem_nhds x.1 hδ,
     fun y hy heq => (hsub ⟨hball ⟨hy,y.2⟩,y.2⟩).2 ⟨y.2,heq⟩⟩
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨U,hU,hsub⟩ := hopenA x.1 ⟨x.2,hx⟩
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
    rw [nhds_subtype_eq_comap]
    exact Filter.mem_comap.mpr ⟨Metric.ball x.1 δ,Metric.ball_mem_nhds x.1 hδ,
     fun y hy => (hsub ⟨hball ⟨hy,y.2⟩,y.2⟩).2⟩
 have hall := isClopen_iff.mp hclopen
 rcases hall with hempty | huniv
 · have : (⟨0,by norm_num⟩ : Set.Icc (0 : ℝ) 1) ∈ (∅ : Set _) := hempty ▸ h0.2
   exact this
 · have : (⟨1,by norm_num⟩ : Set.Icc (0 : ℝ) 1) ∈ {x : Set.Icc (0 : ℝ) 1 | wind γ (c x.1) = wind γ (c 0)} :=
    huniv ▸ Set.mem_univ _
   exact hne this.symm
lemma crossSeg_horiz_same {a b m : Pt} (hnh : a.2 ≠ b.2) (hnot : ¬ onSeg m a b) :
 ∃ δ : ℝ,0 < δ ∧ ∀ ε : ℝ,0 < ε → ε < δ →
  crossSeg (m.1 - ε,m.2) a b = crossSeg (m.1 + ε,m.2) a b := by
 have aux : ∀ u v : Pt,u.2 < v.2 → ¬ onSeg m u v →
  ∃ δ : ℝ,0 < δ ∧ ∀ ε : ℝ,0 < ε → ε < δ →
   crossUpAt (m.1 - ε,m.2) u v = crossUpAt (m.1 + ε,m.2) u v := by
  intro u v huv hno
  by_cases hc : u.2 ≤ m.2 ∧ m.2 < v.2
  · have hne := crossUp_iff_of_not_onSeg hno huv hc.1 hc.2
    have hpos : 0 < v.2 - u.2 := sub_pos.mpr huv
    set gap := |(m.1 - u.1) * (v.2 - u.2) - (m.2 - u.2) * (v.1 - u.1)|
    have hgap : 0 < gap := abs_pos.mpr (sub_ne_zero.mpr hne)
    refine ⟨gap / (2 * (v.2 - u.2)),by positivity,fun ε hε hlt => ?_⟩
    have hbd : ε * (v.2 - u.2) < gap := by
     have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (v.2 - u.2))).mp hlt
     linarith
    unfold crossUpAt
    simp only [hc.1,hc.2,true_and]
    have hl : (m.1 - ε - u.1) * (v.2 - u.2) - (m.2 - u.2) * (v.1 - u.1) =
     ((m.1 - u.1) * (v.2 - u.2) - (m.2 - u.2) * (v.1 - u.1)) - ε * (v.2 - u.2) := by ring
    have hr : (m.1 + ε - u.1) * (v.2 - u.2) - (m.2 - u.2) * (v.1 - u.1) =
     ((m.1 - u.1) * (v.2 - u.2) - (m.2 - u.2) * (v.1 - u.1)) + ε * (v.2 - u.2) := by ring
    have hiff : ((m.1 - ε - u.1) * (v.2 - u.2) < (m.2 - u.2) * (v.1 - u.1)) ↔
     ((m.1 + ε - u.1) * (v.2 - u.2) < (m.2 - u.2) * (v.1 - u.1)) := by
     rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne) with hneg | hgt
     · rw [show gap = -((m.1 - u.1) * (v.2 - u.2) - (m.2 - u.2) * (v.1 - u.1)) from abs_of_neg hneg] at hbd
       constructor<;>intro<;>nlinarith
     · rw [show gap = (m.1 - u.1) * (v.2 - u.2) - (m.2 - u.2) * (v.1 - u.1) from abs_of_pos hgt] at hbd
       constructor<;>intro<;>nlinarith
    simp [hiff]
  · exact ⟨1,one_pos,fun ε _ _ => by
     unfold crossUpAt
     by_cases h1 : u.2 ≤ m.2
     · have h2 : ¬ m.2 < v.2 := fun h2 => hc ⟨h1,h2⟩
       simp [h2]
     · simp [h1]⟩
 rcases lt_or_gt_of_ne hnh with hlt | hgt
 · obtain ⟨δ,hδ,h⟩ := aux a b hlt hnot
   refine ⟨δ,hδ,fun ε h1 h2 => ?_⟩
   rw [crossSeg_eq_sum,crossSeg_eq_sum,h ε h1 h2]
   have h0 : ∀ p : Pt,p.2 = m.2 → crossUpAt p b a = 0 := fun p hp => by
    unfold crossUpAt;simp only [hp];split_ifs with hc<;>[linarith [hc.1,hc.2.1];rfl]
   rw [h0 (m.1 - ε,m.2) rfl,h0 (m.1 + ε,m.2) rfl]
 · obtain ⟨δ,hδ,h⟩ := aux b a hgt (by simpa [onSeg,segment_symm] using hnot)
   refine ⟨δ,hδ,fun ε h1 h2 => ?_⟩
   rw [crossSeg_eq_sum,crossSeg_eq_sum,h ε h1 h2]
   have h0 : ∀ p : Pt,p.2 = m.2 → crossUpAt p a b = 0 := fun p hp => by
    unfold crossUpAt;simp only [hp];split_ifs with hc<;>[linarith [hc.1,hc.2.1];rfl]
   rw [h0 (m.1 - ε,m.2) rfl,h0 (m.1 + ε,m.2) rfl]
lemma crossSeg_horiz_flip {a b : Pt} (hnh : a.2 ≠ b.2) {ε : ℝ} (hε : 0 < ε) :
 let m : Pt := ((a.1 + b.1) / 2,(a.2 + b.2) / 2)
 crossSeg (m.1 - ε,m.2) a b - crossSeg (m.1 + ε,m.2) a b = 1 := by
 intro m
 have aux : ∀ u v : Pt,u.2 < v.2 →
  let m0 : Pt := ((u.1 + v.1) / 2,(u.2 + v.2) / 2)
  crossUpAt (m0.1 - ε,m0.2) u v - crossUpAt (m0.1 + ε,m0.2) u v = 1 ∧
  crossUpAt (m0.1 - ε,m0.2) v u = 0 ∧ crossUpAt (m0.1 + ε,m0.2) v u = 0 := by
  intro u v huv m0
  have hd : 0 < v.2 - u.2 := sub_pos.mpr huv
  have h1 : u.2 ≤ m0.2 := by dsimp [m0];linarith
  have h2 : m0.2 < v.2 := by dsimp [m0];linarith
  have hleft : (m0.1 - ε - u.1) * (v.2 - u.2) < (m0.2 - u.2) * (v.1 - u.1) := by
   dsimp [m0];nlinarith
  have hright : ¬ ((m0.1 + ε - u.1) * (v.2 - u.2) < (m0.2 - u.2) * (v.1 - u.1)) := by
   dsimp [m0];nlinarith
  refine ⟨?_,?_,?_⟩
  · unfold crossUpAt;simp [h1,h2,hleft,hright]
  · unfold crossUpAt;split_ifs with hc<;>[linarith [hc.1,hc.2.1];rfl]
  · unfold crossUpAt;split_ifs with hc<;>[linarith [hc.1,hc.2.1];rfl]
 rcases lt_or_gt_of_ne hnh with hlt | hgt
 · obtain ⟨hdiff,h0l,h0r⟩ := aux a b hlt
   rw [crossSeg_eq_sum,crossSeg_eq_sum,h0l,h0r,add_zero,add_zero]
   exact hdiff
 · have hm : m = ((b.1 + a.1) / 2,(b.2 + a.2) / 2) := by ext<;>dsimp [m]<;>ring
   rw [hm,crossSeg_symm _ a b,crossSeg_symm _ a b]
   obtain ⟨hdiff,h0l,h0r⟩ := aux b a hgt
   rw [crossSeg_eq_sum,crossSeg_eq_sum,h0l,h0r,add_zero,add_zero]
   exact hdiff
lemma wind_jump_midpoint {γ : List Pt}
 (hnh : ∀ s ∈ cycleSegs γ,s.1.2 ≠ s.2.2)
 {s0 : Pt × Pt} (hs0 : s0 ∈ cycleSegs γ)
 (huniq : (cycleSegs γ).count s0 = 1)
 (hno_other : ∀ s ∈ cycleSegs γ,s ≠ s0 →
  ¬ onSeg ((s0.1.1 + s0.2.1) / 2,(s0.1.2 + s0.2.2) / 2) s.1 s.2) :
 let m : Pt := ((s0.1.1 + s0.2.1) / 2,(s0.1.2 + s0.2.2) / 2)
 ∃ δ : ℝ,0 < δ ∧ ∀ ε : ℝ,0 < ε → ε < δ →
  wind γ (m.1 - ε,m.2) ≠ wind γ (m.1 + ε,m.2) := by
 classical
 intro m
 have hchoice : ∀ s : {s // s ∈ cycleSegs γ},∃ δ : ℝ,0 < δ ∧
  (s.1 ≠ s0 → ∀ ε : ℝ,0 < ε → ε < δ →
   crossSeg (m.1 - ε,m.2) s.1.1 s.1.2 = crossSeg (m.1 + ε,m.2) s.1.1 s.1.2) := by
  intro ⟨s,hs⟩
  by_cases heq : s = s0
  · exact ⟨1,one_pos,fun h => (h heq).elim⟩
  · obtain ⟨δ,hδ,h⟩ := crossSeg_horiz_same (hnh s hs) (hno_other s hs heq)
    exact ⟨δ,hδ,fun _ => h⟩
 choose δf hδf_pos hδf using hchoice
 have hne : (cycleSegs γ).attach.toFinset.Nonempty :=
  ⟨⟨s0,hs0⟩,List.mem_toFinset.mpr (List.mem_attach _ ⟨s0,hs0⟩)⟩
 let δ := (cycleSegs γ).attach.toFinset.inf' hne δf
 have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun s _ => hδf_pos s
 refine ⟨δ,hδ,fun ε hε hlt heq => ?_⟩
 have hsub : wind γ (m.1 - ε,m.2) - wind γ (m.1 + ε,m.2) = 1 := by
  unfold wind
  have hdiff_sum : ∀ (l : List (Pt × Pt)) (f g : Pt × Pt → ZMod 2),
   (l.map f).sum - (l.map g).sum = (l.map fun s => f s - g s).sum := by
   intro l f g;induction l with
   | nil => simp
   | cons x xs ih => simp only [List.map_cons,List.sum_cons];rw [← ih];ring
  rw [hdiff_sum]
  have hterm : ∀ l : List (Pt × Pt),(∀ s ∈ l,s ∈ cycleSegs γ) →
   (l.map fun s => crossSeg (m.1 - ε,m.2) s.1 s.2 - crossSeg (m.1 + ε,m.2) s.1 s.2).sum =
   (l.count s0 : ZMod 2) := by
   intro l hl
   induction l with
   | nil => simp
   | cons s rs ih =>
     have hs := hl s (List.mem_cons_self ..)
     have ihr := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
     simp only [List.map_cons,List.sum_cons,ihr,List.count_cons]
     by_cases hss : s = s0
     · subst hss
       rw [crossSeg_horiz_flip (hnh s hs) hε]
       simp [add_comm]
     · have hle : δ ≤ δf ⟨s,hs⟩ := Finset.inf'_le _ (List.mem_toFinset.mpr (List.mem_attach _ ⟨s,hs⟩))
       rw [hδf ⟨s,hs⟩ hss ε hε (lt_of_lt_of_le hlt hle),sub_self,zero_add]
       simp [beq_iff_eq,hss]
  rw [hterm _ (fun _ h => h),huniq]
  norm_num
 rw [heq,sub_self] at hsub
 exact zero_ne_one hsub
def shear (lam : ℝ) (p : Pt) : Pt := (p.1,p.2 - lam * p.1)
def unshear (lam : ℝ) (p : Pt) : Pt := (p.1,p.2 + lam * p.1)
lemma shear_continuous (lam : ℝ) : Continuous (shear lam) := by
 unfold shear;fun_prop
lemma unshear_shear (lam : ℝ) (p : Pt) : unshear lam (shear lam p) = p := by
 ext<;>simp [shear,unshear]
lemma shear_unshear (lam : ℝ) (p : Pt) : shear lam (unshear lam p) = p := by
 ext<;>simp [shear,unshear]
lemma shear_injective (lam : ℝ) : Function.Injective (shear lam) :=
 Function.LeftInverse.injective (unshear_shear lam)
lemma shear_onSeg (lam : ℝ) {p a b : Pt} :
 onSeg (shear lam p) (shear lam a) (shear lam b) ↔ onSeg p a b := by
 constructor
 · rintro ⟨s,t,hs,ht,hst,heq⟩
   refine ⟨s,t,hs,ht,hst,?_⟩
   have := congrArg (unshear lam) heq
   rw [unshear_shear] at this
   convert this using 1
   ext<;>simp [shear,unshear]<;>ring
 · rintro ⟨s,t,hs,ht,hst,heq⟩
   refine ⟨s,t,hs,ht,hst,?_⟩
   have := congrArg (shear lam) heq
   convert this using 1
   ext<;>simp [shear]<;>ring
lemma shear_cycleSegs (lam : ℝ) (γ : List Pt) :
 cycleSegs (γ.map (shear lam)) = (cycleSegs γ).map fun s => (shear lam s.1,shear lam s.2) := by
 have hgo : ∀ (first cur : Pt) (rest : List Pt),
  cycleSegs.go (shear lam first) (shear lam cur) (rest.map (shear lam)) =
  (cycleSegs.go first cur rest).map fun s => (shear lam s.1,shear lam s.2) := by
  intro first cur rest
  induction rest generalizing cur with
  | nil => rfl
  | cons nxt rs ih => simp [cycleSegs.go,ih]
 cases γ with
 | nil => rfl
 | cons a rest => exact hgo a a rest
lemma exists_shear_nonhoriz (segs : List (Pt × Pt)) (hne : ∀ s ∈ segs,s.1 ≠ s.2) :
 ∃ lam : ℝ,∀ s ∈ segs,(shear lam s.1).2 ≠ (shear lam s.2).2 := by
 classical
 let bad : Finset ℝ := segs.toFinset.filter (fun s => s.1.1 ≠ s.2.1) |>.image
  (fun s => (s.2.2 - s.1.2) / (s.2.1 - s.1.1))
 obtain ⟨lam,hlam⟩ := Infinite.exists_notMem_finset bad
 refine ⟨lam,fun s hs heq => ?_⟩
 simp only [shear] at heq
 by_cases hx : s.1.1 = s.2.1
 · have hy : s.1.2 = s.2.2 := by rw [hx] at heq;linarith
   exact hne s hs (Prod.ext hx hy)
 · apply hlam
   refine Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hs,hx⟩,?_⟩
   have hd : s.2.1 - s.1.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
   field_simp
   linarith
def det2 (u v : Pt) : ℝ := u.1 * v.2 - u.2 * v.1
lemma det2_shear (lam : ℝ) (u v : Pt) :
 det2 (shear lam u) (shear lam v) = det2 u v := by
 simp [det2,shear];ring
def rightNorm (v : Pt) : Pt := (v.2,-v.1)
lemma det2_rightNorm (v : Pt) : det2 v (rightNorm v) = -(v.1 ^ 2 + v.2 ^ 2) := by
 simp [det2,rightNorm];ring
lemma wind_jump_sides {γ : List Pt} {lam : ℝ}
 (hnh : ∀ s ∈ cycleSegs γ,(shear lam s.1).2 ≠ (shear lam s.2).2)
 {s0 : Pt × Pt} (hs0 : s0 ∈ cycleSegs γ)
 (huniq : (cycleSegs γ).count s0 = 1)
 (hno_other : ∀ s ∈ cycleSegs γ,s ≠ s0 →
  ¬ onSeg ((s0.1.1 + s0.2.1) / 2,(s0.1.2 + s0.2.2) / 2) s.1 s.2) :
 let m : Pt := ((s0.1.1 + s0.2.1) / 2,(s0.1.2 + s0.2.2) / 2)
 let nR : Pt := rightNorm (s0.2.1 - s0.1.1,s0.2.2 - s0.1.2)
 ∃ δ : ℝ,0 < δ ∧ ∀ ε : ℝ,0 < ε → ε < δ →
  wind (γ.map (shear lam)) (shear lam (m.1 + ε * nR.1,m.2 + ε * nR.2)) ≠
  wind (γ.map (shear lam)) (shear lam (m.1 - ε * nR.1,m.2 - ε * nR.2)) := by
 intro m nR
 set γ' := γ.map (shear lam)
 set s0' : Pt × Pt := (shear lam s0.1,shear lam s0.2)
 have hlen' : 2 ≤ γ'.length := by
  cases γ with
  | nil => simp [cycleSegs] at hs0
  | cons a rest =>
    cases rest with
    | nil =>
      simp [cycleSegs,cycleSegs.go] at hs0
      subst hs0
      exact absurd rfl (hnh (a,a) (by simp [cycleSegs,cycleSegs.go]))
    | cons b rs => simp [γ']
 have hnh' : ∀ s ∈ cycleSegs γ',s.1.2 ≠ s.2.2 := by
  intro s hs
  rw [shear_cycleSegs,List.mem_map] at hs
  obtain ⟨t,ht,rfl⟩ := hs
  exact hnh t ht
 have hs0' : s0' ∈ cycleSegs γ' := by
  rw [shear_cycleSegs]
  exact List.mem_map.mpr ⟨s0,hs0,rfl⟩
 have hinj_seg : Function.Injective (fun s : Pt × Pt => (shear lam s.1,shear lam s.2)) := by
  intro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (shear_injective lam h.1) (shear_injective lam h.2)
 have huniq' : (cycleSegs γ').count s0' = 1 := by
  rw [shear_cycleSegs]
  change ((cycleSegs γ).map (fun s : Pt × Pt => (shear lam s.1,shear lam s.2))).count
   ((fun s : Pt × Pt => (shear lam s.1,shear lam s.2)) s0) = 1
  rw [List.count_map_of_injective _ _ hinj_seg]
  exact huniq
 set m' : Pt := ((s0'.1.1 + s0'.2.1) / 2,(s0'.1.2 + s0'.2.2) / 2)
 have hm_eq : m' = shear lam m := by ext<;>simp [m',m,s0',shear]<;>ring
 have hno_other' : ∀ s ∈ cycleSegs γ',s ≠ s0' → ¬ onSeg m' s.1 s.2 := by
  intro s hs hne hon
  rw [shear_cycleSegs,List.mem_map] at hs
  obtain ⟨t,ht,rfl⟩ := hs
  have htne : t ≠ s0 := fun h => hne (by simp [h,s0'])
  rw [hm_eq,shear_onSeg] at hon
  exact hno_other t ht htne hon
 obtain ⟨δh,hδh,hjump⟩ := wind_jump_midpoint hnh' hs0' huniq' hno_other'
 have hdist_other : ∀ s ∈ cycleSegs γ',s ≠ s0' → ∃ d : ℝ,0 < d ∧
  ∀ q : Pt,‖q - m'‖ < d → ¬ onSeg q s.1 s.2 := by
  intro s hs hne
  have hcl : IsClosed (segment ℝ s.1 s.2) := by
   have : segment ℝ s.1 s.2 = (fun t : ℝ => (1 - t) • s.1 + t • s.2) '' Set.Icc 0 1 := by
    ext x;constructor
    · rintro ⟨a,b,ha,hb,hab,rfl⟩
      exact ⟨b,⟨hb,by linarith⟩,by dsimp only;rw [show 1 - b = a by linarith]⟩
    · rintro ⟨t,⟨ht0,ht1⟩,rfl⟩
      exact ⟨1 - t,t,by linarith,ht0,by ring,rfl⟩
   rw [this];exact (isCompact_Icc.image (by fun_prop)).isClosed
  obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl m' (hno_other' s hs hne)
  exact ⟨d,hd,fun q hq => hball (by simpa [Metric.mem_ball,dist_eq_norm] using hq)⟩
 let dMin : ℝ := min δh (if hne' : ((cycleSegs γ').attach.filter fun s => s.1 ≠ s0').toFinset.Nonempty
  then ((cycleSegs γ').attach.filter fun s => s.1 ≠ s0').toFinset.inf' hne' (fun s =>
   if h : s.1 = s0' then 1 else Classical.choose (hdist_other s.1 s.2 h))
  else 1)
 have hdMin_pos : 0 < dMin := by
  apply lt_min hδh
  split_ifs with hne'
  · rw [Finset.lt_inf'_iff];intro s _
    split_ifs with h
    · exact one_pos
    · exact (Classical.choose_spec (hdist_other s.1 s.2 h)).1
  · exact one_pos
 have hball_avoid : ∀ q : Pt,‖q - m'‖ < dMin → ∀ s ∈ cycleSegs γ',s ≠ s0' → ¬ onSeg q s.1 s.2 := by
  intro q hq s hs hne
  have hne' : ((cycleSegs γ').attach.filter fun s => s.1 ≠ s0').toFinset.Nonempty :=
   ⟨⟨s,hs⟩,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_attach _ ⟨s,hs⟩,decide_eq_true hne⟩)⟩
  have hle : dMin ≤ Classical.choose (hdist_other s hs hne) := by
   refine (min_le_right _ _).trans ?_
   rw [dif_pos hne']
   have := Finset.inf'_le
    (s := ((cycleSegs γ').attach.filter fun s => s.1 ≠ s0').toFinset)
    (f := fun x : {x // x ∈ cycleSegs γ'} =>
     if h : x.1 = s0' then 1 else Classical.choose (hdist_other x.1 x.2 h))
    (b := ⟨s,hs⟩)
    (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_attach _ ⟨s,hs⟩,decide_eq_true hne⟩))
   dsimp only at this
   rw [dif_neg hne] at this
   exact this
  exact (Classical.choose_spec (hdist_other s hs hne)).2 q (lt_of_lt_of_le hq hle)
 have hs0'_nh : s0'.1.2 ≠ s0'.2.2 := hnh' s0' hs0'
 set v' : Pt := (s0'.2.1 - s0'.1.1,s0'.2.2 - s0'.1.2)
 have hdet_connect : ∀ p q : Pt,‖p - m'‖ < dMin → ‖q - m'‖ < dMin →
  (det2 v' (p - s0'.1) < 0 ∧ det2 v' (q - s0'.1) < 0 ∨
   0 < det2 v' (p - s0'.1) ∧ 0 < det2 v' (q - s0'.1)) →
  wind γ' p = wind γ' q := by
  intro p q hp hq hsame
  have hcw : wind γ' ((1 - (0 : ℝ)) • p + (0 : ℝ) • q) = wind γ' ((1 - (1 : ℝ)) • p + (1 : ℝ) • q) :=
   wind_const_on_curve hlen' hnh' (fun t => (1 - t) • p + t • q) (by fun_prop) (by
    intro t ht s hs hon
    have hmem_ball : ‖((1 - t) • p + t • q) - m'‖ < dMin := by
     have : ((1 - t) • p + t • q) - m' = (1 - t) • (p - m') + t • (q - m') := by
      ext<;>simp<;>ring
     rw [this]
     calc ‖(1 - t) • (p - m') + t • (q - m')‖
         ≤ ‖(1 - t) • (p - m')‖ + ‖t • (q - m')‖ := norm_add_le _ _
       _ = (1 - t) * ‖p - m'‖ + t * ‖q - m'‖ := by
          rw [norm_smul,norm_smul,Real.norm_of_nonneg (by linarith [ht.2]),Real.norm_of_nonneg ht.1]
       _ < (1 - t) * dMin + t * dMin := by
          by_cases h0 : t = 0
          · subst h0;simpa using hp
          · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
            have h1 : (1 - t) * ‖p - m'‖ ≤ (1 - t) * dMin :=
             mul_le_mul_of_nonneg_left hp.le (by linarith [ht.2])
            have h2 : t * ‖q - m'‖ < t * dMin := mul_lt_mul_of_pos_left hq htpos
            linarith
       _ = dMin := by ring
    by_cases hss : s = s0'
    · subst hss
      obtain ⟨a,b,ha,hb,hab,heq⟩ := hon
      have hdet0 : det2 v' (((1 - t) • p + t • q) - s0'.1) = 0 := by
       rw [← heq]
       have : (a • s0'.1 + b • s0'.2) - s0'.1 = b • v' := by
        ext<;>dsimp [v']<;>rw [show a = 1 - b by linarith]<;>ring
       rw [this];simp [det2];ring
      have hlin : det2 v' (((1 - t) • p + t • q) - s0'.1) =
       (1 - t) * det2 v' (p - s0'.1) + t * det2 v' (q - s0'.1) := by
       simp [det2];ring
      rw [hlin] at hdet0
      rcases hsame with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · have : (1 - t) * det2 v' (p - s0'.1) + t * det2 v' (q - s0'.1) < 0 := by
         by_cases h0 : t = 0
         · subst h0;linarith
         · have : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0);nlinarith [ht.2]
        linarith
      · have : 0 < (1 - t) * det2 v' (p - s0'.1) + t * det2 v' (q - s0'.1) := by
         by_cases h0 : t = 0
         · subst h0;linarith
         · have : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0);nlinarith [ht.2]
        linarith
    · exact hball_avoid _ hmem_ball s hs hss hon)
  simpa using hcw
 set η : ℝ := dMin / 2
 have hη_pos : 0 < η := by dsimp [η];linarith
 have hη_lt : η < δh := by
  have hd_le : dMin ≤ δh := min_le_left _ _
  dsimp [η];linarith [hdMin_pos]
 set nR' : Pt := shear lam nR
 have hdet_nR : det2 v' nR' < 0 := by
  have h1 : v' = shear lam (s0.2.1 - s0.1.1,s0.2.2 - s0.1.2) := by
   ext<;>simp [v',s0',shear]<;>ring
  rw [h1,det2_shear,det2_rightNorm]
  have hne0 : s0.1 ≠ s0.2 := by
   intro h;apply hs0'_nh;simp [s0',h]
  by_contra hge
  have h0 : (s0.2.1 - s0.1.1) ^ 2 + (s0.2.2 - s0.1.2) ^ 2 ≤ 0 := by linarith
  have hx : s0.2.1 - s0.1.1 = 0 := by nlinarith [sq_nonneg (s0.2.1 - s0.1.1),sq_nonneg (s0.2.2 - s0.1.2)]
  have hy : s0.2.2 - s0.1.2 = 0 := by nlinarith [sq_nonneg (s0.2.1 - s0.1.1),sq_nonneg (s0.2.2 - s0.1.2)]
  exact hne0 (Prod.ext (by linarith) (by linarith))
 refine ⟨dMin / (‖nR'‖ + 1),by positivity,fun ε hε hlt => ?_⟩
 have hnorm_eps : ε * ‖nR'‖ < dMin := by
  have := (lt_div_iff₀ (by positivity : (0 : ℝ) < ‖nR'‖ + 1)).mp hlt
  nlinarith [norm_nonneg nR']
 have hp_pos_eq : shear lam (m.1 + ε * nR.1,m.2 + ε * nR.2) = m' + ε • nR' := by
  ext<;>simp [hm_eq,shear,nR']<;>ring
 have hp_neg_eq : shear lam (m.1 - ε * nR.1,m.2 - ε * nR.2) = m' - ε • nR' := by
  ext<;>simp [hm_eq,shear,nR']<;>ring
 have hbp : ‖(m' + ε • nR') - m'‖ < dMin := by
  simpa [norm_smul,Real.norm_of_nonneg hε.le] using hnorm_eps
 have hbn : ‖(m' - ε • nR') - m'‖ < dMin := by
  simpa [norm_smul,Real.norm_of_nonneg hε.le] using hnorm_eps
 have hbl : ‖(m'.1 - η,m'.2) - m'‖ < dMin := by
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,Real.norm_eq_abs,
   show m'.1 - η - m'.1 = -η by ring,abs_neg,abs_of_pos hη_pos,sub_self,abs_zero]
  exact max_lt (by dsimp [η];linarith) hdMin_pos
 have hbr : ‖(m'.1 + η,m'.2) - m'‖ < dMin := by
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,Real.norm_eq_abs,
   show m'.1 + η - m'.1 = η by ring,abs_of_pos hη_pos,sub_self,abs_zero]
  exact max_lt (by dsimp [η];linarith) hdMin_pos
 have hdet_m : det2 v' (m' - s0'.1) = 0 := by simp [det2,m',v'];ring
 have hdp : det2 v' ((m' + ε • nR') - s0'.1) < 0 := by
  have : det2 v' ((m' + ε • nR') - s0'.1) = det2 v' (m' - s0'.1) + ε * det2 v' nR' := by
   simp [det2];ring
  rw [this,hdet_m,zero_add];exact mul_neg_of_pos_of_neg hε hdet_nR
 have hdn : 0 < det2 v' ((m' - ε • nR') - s0'.1) := by
  have : det2 v' ((m' - ε • nR') - s0'.1) = det2 v' (m' - s0'.1) - ε * det2 v' nR' := by
   simp [det2];ring
  rw [this,hdet_m,zero_sub];linarith [mul_neg_of_pos_of_neg hε hdet_nR]
 have hdl : det2 v' ((m'.1 - η,m'.2) - s0'.1) = η * v'.2 := by
  have : det2 v' ((m'.1 - η,m'.2) - s0'.1) = det2 v' (m' - s0'.1) + η * v'.2 := by
   simp [det2];ring
  linarith [this,hdet_m]
 have hdr : det2 v' ((m'.1 + η,m'.2) - s0'.1) = -η * v'.2 := by
  have : det2 v' ((m'.1 + η,m'.2) - s0'.1) = det2 v' (m' - s0'.1) - η * v'.2 := by
   simp [det2];ring
  linarith [this,hdet_m]
 rw [hp_pos_eq,hp_neg_eq]
 rcases lt_or_gt_of_ne (sub_ne_zero.mpr hs0'_nh.symm : v'.2 ≠ 0) with hv | hv
 · have h1 : wind γ' (m' + ε • nR') = wind γ' (m'.1 - η,m'.2) :=
    hdet_connect _ _ hbp hbl (Or.inl ⟨hdp,by rw [hdl];exact mul_neg_of_pos_of_neg hη_pos hv⟩)
   have h2 : wind γ' (m' - ε • nR') = wind γ' (m'.1 + η,m'.2) :=
    hdet_connect _ _ hbn hbr (Or.inr ⟨hdn,by rw [hdr];nlinarith⟩)
   rw [h1,h2]
   exact hjump η hη_pos hη_lt
 · have h1 : wind γ' (m' + ε • nR') = wind γ' (m'.1 + η,m'.2) :=
    hdet_connect _ _ hbp hbr (Or.inl ⟨hdp,by rw [hdr];nlinarith⟩)
   have h2 : wind γ' (m' - ε • nR') = wind γ' (m'.1 - η,m'.2) :=
    hdet_connect _ _ hbn hbl (Or.inr ⟨hdn,by rw [hdl];exact mul_pos hη_pos hv⟩)
   rw [h1,h2]
   exact (hjump η hη_pos hη_lt).symm
end OPGUps.Geom
namespace OPGUps.Geom
open scoped Real
def toC (p : Pt) : ℂ := ⟨p.1,p.2⟩
def fromC (z : ℂ) : Pt := (z.re,z.im)
@[simp] lemma fromC_toC (p : Pt) : fromC (toC p) = p := rfl
@[simp] lemma toC_fromC (z : ℂ) : toC (fromC z) = z := by apply Complex.ext<;>rfl
lemma toC_add (p q : Pt) : toC (p + q) = toC p + toC q := by apply Complex.ext<;>rfl
lemma toC_sub (p q : Pt) : toC (p - q) = toC p - toC q := by apply Complex.ext<;>rfl
lemma toC_smul (r : ℝ) (p : Pt) : toC (r • p) = (r : ℂ) * toC p := by apply Complex.ext<;>simp [toC]
lemma fromC_continuous : Continuous fromC := by unfold fromC;fun_prop
lemma toC_continuous : Continuous toC := by
 have : toC = fun p : Pt => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
  funext p;apply Complex.ext<;>simp [toC]
 rw [this];fun_prop
noncomputable def eNorm (p : Pt) : ℝ := ‖toC p‖
lemma eNorm_eq_sqrt (p : Pt) : eNorm p = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
 simp [eNorm,toC,Complex.norm_def,Complex.normSq_apply,sq]
lemma eNorm_pos_iff {p : Pt} : 0 < eNorm p ↔ p ≠ 0 := by
 simp [eNorm,norm_pos_iff,show toC p = 0 ↔ p = 0 from ⟨fun h => by rw [← fromC_toC p,h];rfl,fun h => by subst h;rfl⟩]
lemma det2_eq_im_mul_conj (u v : Pt) : det2 u v = (toC v * starRingEnd ℂ (toC u)).im := by
 simp [det2,toC,Complex.mul_im];ring
noncomputable def unitC (p : Pt) : ℂ := toC p / (eNorm p : ℂ)
lemma norm_unitC {p : Pt} (hp : p ≠ 0) : ‖unitC p‖ = 1 := by
 have hn : 0 < eNorm p := eNorm_pos_iff.mpr hp
 change ‖toC p / (eNorm p : ℂ)‖ = 1
 rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hn.le]
 exact div_self hn.ne'
noncomputable def ccwAngle (u v : ℂ) : ℝ :=
 let a := Complex.arg (v / u)
 if 0 < a then a else a + 2 * Real.pi
lemma ccwAngle_pos (u v : ℂ) : 0 < ccwAngle u v := by
 unfold ccwAngle;dsimp only
 have h := Complex.neg_pi_lt_arg (v / u)
 split_ifs with ha
 · exact ha
 · linarith
lemma ccwAngle_le_two_pi (u v : ℂ) : ccwAngle u v ≤ 2 * Real.pi := by
 unfold ccwAngle;dsimp only
 have h := Complex.arg_le_pi (v / u)
 split_ifs with ha
 · linarith [Real.pi_pos]
 · linarith
lemma ccwAngle_lt_two_pi {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) :
 ccwAngle u v < 2 * Real.pi := by
 have hu0 : u ≠ 0 := by intro h;simp [h] at hu
 have hne : v / u ≠ 1 := fun h => huv ((div_eq_one_iff_eq hu0).mp h).symm
 have ha0 : Complex.arg (v / u) ≠ 0 := by
  intro h0
  have him : (v / u).im = 0 := (Complex.arg_eq_zero_iff.mp h0).2
  have hre_nn : 0 ≤ (v / u).re := (Complex.arg_eq_zero_iff.mp h0).1
  have hnorm : ‖v / u‖ = 1 := by rw [norm_div,hv,hu,div_one]
  exact hne (by
   have hr : (v / u).re = 1 := by
    have := Complex.normSq_apply (v / u)
    rw [Complex.normSq_eq_norm_sq,hnorm,him] at this
    nlinarith
   apply Complex.ext<;>assumption)
 unfold ccwAngle;dsimp only
 have h := Complex.arg_le_pi (v / u)
 split_ifs with ha
 · linarith [Real.pi_pos]
 · linarith [lt_of_le_of_ne (le_of_not_gt ha) ha0]
lemma arg_exp_mul_I_of_mem_Ioc {x : ℝ} (h1 : -Real.pi < x) (h2 : x ≤ Real.pi) :
 Complex.arg (Complex.exp (↑x * Complex.I)) = x := by
 set z : ℂ := Complex.exp (↑x * Complex.I)
 set y : ℝ := Complex.arg z
 have hzn : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I x
 have hz_eq : Complex.exp (↑y * Complex.I) = Complex.exp (↑x * Complex.I) := by
  have := Complex.norm_mul_exp_arg_mul_I z
  rwa [hzn,Complex.ofReal_one,one_mul] at this
 have hexp1 : Complex.exp (↑(y - x) * Complex.I) = 1 := by
  rw [show (↑(y - x) : ℂ) * Complex.I = ↑y * Complex.I - ↑x * Complex.I by push_cast;ring,
   Complex.exp_sub,hz_eq,div_self (Complex.exp_ne_zero _)]
 obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp hexp1
 have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
 have hyx_c : ((y - x : ℝ) : ℂ) = ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) := by
  have : ((y - x : ℝ) : ℂ) * Complex.I = ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I := by
   rw [Complex.ofReal_sub];push_cast at hk ⊢;linear_combination hk
  exact mul_right_cancel₀ hI this
 have hyx : y - x = 2 * Real.pi * (k : ℝ) := by exact_mod_cast hyx_c
 have hy1 : -Real.pi < y := Complex.neg_pi_lt_arg z
 have hy2 : y ≤ Real.pi := Complex.arg_le_pi z
 have hk_lt : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
 have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
 have hk0 : k = 0 := by
  have h1' : k < 1 := by exact_mod_cast hk_lt
  have h2' : -1 < k := by exact_mod_cast hk_gt
  omega
 simp [hk0] at hyx
 linarith
lemma exp_mul_not_ray {u w : ℂ} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) {t : ℝ}
 (ht0 : 0 < t) (ht1 : t < ccwAngle u w) (s : ℝ) (hs : 0 ≤ s) :
 u * Complex.exp (↑t * Complex.I) ≠ (s : ℂ) * w := by
 intro heq
 have hn1 : ‖u * Complex.exp (↑t * Complex.I)‖ = 1 := by
  rw [norm_mul,hu,Complex.norm_exp_ofReal_mul_I,one_mul]
 have hs1 : s = 1 := by
  have := congrArg (‖·‖) heq
  rw [hn1,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs,hw,mul_one] at this
  exact this.symm
 rw [hs1,Complex.ofReal_one,one_mul] at heq
 have hdiv : Complex.exp (↑t * Complex.I) = w / u := by
  have hu0 : u ≠ 0 := by intro h;simp [h] at hu
  rw [eq_div_iff hu0,mul_comm];exact heq
 have harg := Complex.arg_exp_mul_I t
 have ht2 : t < 2 * Real.pi := lt_of_lt_of_le ht1 (ccwAngle_le_two_pi u w)
 have hdiv_arg : Complex.arg (w / u) = Complex.arg (Complex.exp (↑t * Complex.I)) :=
  congrArg Complex.arg hdiv.symm
 by_cases hpi : t ≤ Real.pi
 · have harg_eq : Complex.arg (Complex.exp (↑t * Complex.I)) = t :=
    arg_exp_mul_I_of_mem_Ioc (by linarith [Real.pi_pos]) hpi
   have ha : Complex.arg (w / u) = t := hdiv_arg.trans harg_eq
   unfold ccwAngle at ht1
   rw [ha,if_pos ht0] at ht1
   linarith
 · have hpi' : Real.pi < t := lt_of_not_ge hpi
   have harg_eq : Complex.arg (Complex.exp (↑t * Complex.I)) = t - 2 * Real.pi := by
    have h1 : Complex.exp (↑t * Complex.I) = Complex.exp (↑(t - 2 * Real.pi) * Complex.I) := by
     rw [show (↑(t - 2 * Real.pi) : ℂ) * Complex.I = ↑t * Complex.I - 2 * Real.pi * Complex.I by push_cast;ring,
      Complex.exp_sub,Complex.exp_two_pi_mul_I,div_one]
    rw [h1]
    exact arg_exp_mul_I_of_mem_Ioc (by linarith) (by linarith)
   have ha : Complex.arg (w / u) = t - 2 * Real.pi := hdiv_arg.trans harg_eq
   unfold ccwAngle at ht1
   rw [ha,if_neg (by linarith)] at ht1
   linarith
lemma wind_const_on_circle_arc {γ : List Pt} {lam : ℝ}
 (hlen : 2 ≤ γ.length)
 (hnh : ∀ s ∈ cycleSegs γ,(shear lam s.1).2 ≠ (shear lam s.2).2)
 (c : Pt) (ρ : ℝ) (hρ : 0 < ρ) (u : ℂ) (hu : ‖u‖ = 1)
 {t1 t2 : ℝ} (ht : t1 ≤ t2)
 (havoid : ∀ t : ℝ,t1 ≤ t → t ≤ t2 →
  ∀ s ∈ cycleSegs γ,¬ onSeg (fromC (toC c + (ρ : ℂ) * (u * Complex.exp (↑t * Complex.I)))) s.1 s.2) :
 wind (γ.map (shear lam)) (shear lam (fromC (toC c + (ρ : ℂ) * (u * Complex.exp (↑t1 * Complex.I))))) =
 wind (γ.map (shear lam)) (shear lam (fromC (toC c + (ρ : ℂ) * (u * Complex.exp (↑t2 * Complex.I))))) := by
 let curve : ℝ → Pt := fun α =>
  shear lam (fromC (toC c + (ρ : ℂ) * (u * Complex.exp (↑((1 - α) * t1 + α * t2) * Complex.I))))
 have hlen' : 2 ≤ (γ.map (shear lam)).length := by simpa using hlen
 have hnh' : ∀ s ∈ cycleSegs (γ.map (shear lam)),s.1.2 ≠ s.2.2 := by
  intro s hs;rw [shear_cycleSegs,List.mem_map] at hs
  obtain ⟨t,ht,rfl⟩ := hs;exact hnh t ht
 have hcont : ContinuousOn curve (Set.Icc 0 1) := by
  apply Continuous.continuousOn
  unfold curve
  exact (shear_continuous lam).comp (fromC_continuous.comp (by fun_prop))
 have hav : ∀ α ∈ Set.Icc (0 : ℝ) 1,∀ s ∈ cycleSegs (γ.map (shear lam)),¬ onSeg (curve α) s.1 s.2 := by
  intro α hα s hs hon
  rw [shear_cycleSegs,List.mem_map] at hs
  obtain ⟨sg,hsg,rfl⟩ := hs
  rw [show curve α = shear lam _ from rfl,shear_onSeg] at hon
  have h1 : t1 ≤ (1 - α) * t1 + α * t2 := by nlinarith [hα.1,hα.2]
  have h2 : (1 - α) * t1 + α * t2 ≤ t2 := by nlinarith [hα.1,hα.2]
  exact havoid _ h1 h2 sg hsg hon
 have := wind_const_on_curve hlen' hnh' curve hcont hav
 simpa [curve] using this
lemma wind_const_on_seg {γ : List Pt} {lam : ℝ}
 (hlen : 2 ≤ γ.length)
 (hnh : ∀ s ∈ cycleSegs γ,(shear lam s.1).2 ≠ (shear lam s.2).2)
 {p q : Pt} (havoid : ∀ t : ℝ,0 ≤ t → t ≤ 1 →
  ∀ s ∈ cycleSegs γ,¬ onSeg ((1 - t) • p + t • q) s.1 s.2) :
 wind (γ.map (shear lam)) (shear lam p) = wind (γ.map (shear lam)) (shear lam q) := by
 let curve : ℝ → Pt := fun t => shear lam ((1 - t) • p + t • q)
 have hlen' : 2 ≤ (γ.map (shear lam)).length := by simpa using hlen
 have hnh' : ∀ s ∈ cycleSegs (γ.map (shear lam)),s.1.2 ≠ s.2.2 := by
  intro s hs;rw [shear_cycleSegs,List.mem_map] at hs
  obtain ⟨t,ht,rfl⟩ := hs;exact hnh t ht
 have hcont : ContinuousOn curve (Set.Icc 0 1) :=
  ((shear_continuous lam).comp (by fun_prop)).continuousOn
 have hav : ∀ t ∈ Set.Icc (0 : ℝ) 1,∀ s ∈ cycleSegs (γ.map (shear lam)),¬ onSeg (curve t) s.1 s.2 := by
  intro t ht s hs hon
  rw [shear_cycleSegs,List.mem_map] at hs
  obtain ⟨sg,hsg,rfl⟩ := hs
  rw [show curve t = shear lam _ from rfl,shear_onSeg] at hon
  exact havoid t ht.1 ht.2 sg hsg hon
 have := wind_const_on_curve hlen' hnh' curve hcont hav
 simpa [curve] using this
end OPGUps.Geom
namespace OPGUps.PL
open OPGUps.Geom
open scoped Classical
def pathSegs : List Pt → List (Pt × Pt)
 | [] => []
 | [_] => []
 | a :: b :: rest => (a,b) :: pathSegs (b :: rest)
lemma pathSegs_length (L : List Pt) : (pathSegs L).length = L.length - 1 := by
 induction L with
 | nil => rfl
 | cons a rest ih =>
   cases rest with
   | nil => rfl
   | cons b rs => simp [pathSegs,ih]
lemma pathSegs_getElem (L : List Pt) (i : ℕ) (hi : i < (pathSegs L).length) :
 (pathSegs L)[i] = (L[i]'(by rw [pathSegs_length] at hi;omega),
  L[i + 1]'(by rw [pathSegs_length] at hi;omega)) := by
 induction L generalizing i with
 | nil => simp [pathSegs] at hi
 | cons a rest ih =>
   cases rest with
   | nil => simp [pathSegs] at hi
   | cons b rs =>
     cases i with
     | zero => rfl
     | succ k => exact ih k (by simpa [pathSegs] using hi)
lemma pathSegs_reverse (L : List Pt) :
 pathSegs L.reverse = (pathSegs L).reverse.map Prod.swap := by
 induction L with
 | nil => rfl
 | cons a rest ih =>
   cases rest with
   | nil => rfl
   | cons b rs =>
     have hsnoc : ∀ (M : List Pt) (x y : Pt),
      pathSegs (M ++ [x,y]) = pathSegs (M ++ [x]) ++ [(x,y)] := by
      intro M x y
      induction M with
      | nil => simp [pathSegs]
      | cons u us ihu =>
        cases us with
        | nil => simp [pathSegs]
        | cons v vs =>
          simpa only [List.cons_append,pathSegs] using congrArg ((u,v) :: ·) ihu
     rw [List.reverse_cons,show (b :: rs).reverse ++ [a] = rs.reverse ++ [b,a] by simp [List.append_assoc]]
     rw [hsnoc,← List.reverse_cons,ih]
     simp [pathSegs]
def pathSet (L : List Pt) : Set Pt :=
 ⋃ s ∈ pathSegs L,segment ℝ s.1 s.2
lemma pathSet_isCompact (L : List Pt) : IsCompact (pathSet L) := by
 unfold pathSet
 have hfin : (↑(pathSegs L).toFinset : Set (Pt × Pt)).Finite := Finset.finite_toSet _
 have heq : (⋃ s ∈ pathSegs L,segment ℝ s.1 s.2) =
  ⋃ s ∈ (pathSegs L).toFinset,segment ℝ s.1 s.2 := by
  ext x;simp
 rw [heq]
 apply Set.Finite.isCompact_biUnion hfin
 intro s _
 have : segment ℝ s.1 s.2 = (fun t : ℝ => (1 - t) • s.1 + t • s.2) '' Set.Icc 0 1 := by
  ext x;constructor
  · rintro ⟨a,b,ha,hb,hab,rfl⟩
    exact ⟨b,⟨hb,by linarith⟩,by dsimp only;rw [show 1 - b = a by linarith]⟩
  · rintro ⟨t,⟨ht0,ht1⟩,rfl⟩
    exact ⟨1 - t,t,by linarith,ht0,by ring,rfl⟩
 rw [this];exact isCompact_Icc.image (by fun_prop)
lemma pathSet_isClosed (L : List Pt) : IsClosed (pathSet L) :=
 (pathSet_isCompact L).isClosed
def IsSimplePath (L : List Pt) : Prop :=
 2 ≤ L.length ∧
 (∀ i (hi : i < (pathSegs L).length),(pathSegs L)[i].1 ≠ (pathSegs L)[i].2) ∧
 (∀ i j (hi : i < (pathSegs L).length) (hj : j < (pathSegs L).length),i < j →
  ∀ x,onSeg x (pathSegs L)[i].1 (pathSegs L)[i].2 →
   onSeg x (pathSegs L)[j].1 (pathSegs L)[j].2 →
   j = i + 1 ∧ x = (pathSegs L)[i].2)
lemma isSimplePath_reverse {L : List Pt} (h : IsSimplePath L) : IsSimplePath L.reverse := by
 obtain ⟨hl,hne,hint⟩ := h
 refine ⟨by simpa using hl,?_,?_⟩
 · intro i hi
   simp only [pathSegs_reverse,List.getElem_map,List.getElem_reverse,Prod.fst_swap,Prod.snd_swap]
   exact (hne _ (by rw [pathSegs_reverse,List.length_map,List.length_reverse] at hi;omega)).symm
 · intro i j hi hj hij x hxi hxj
   have hlen : (pathSegs L.reverse).length = (pathSegs L).length := by
    rw [pathSegs_reverse,List.length_map,List.length_reverse]
   simp only [pathSegs_reverse,List.getElem_map,List.getElem_reverse,Prod.fst_swap,Prod.snd_swap] at hxi hxj
   set i' := (pathSegs L).length - 1 - j
   set j' := (pathSegs L).length - 1 - i
   have hxi' : onSeg x (pathSegs L)[j'].1 (pathSegs L)[j'].2 := by
    simpa [onSeg,segment_symm,j'] using hxi
   have hxj' : onSeg x (pathSegs L)[i'].1 (pathSegs L)[i'].2 := by
    simpa [onSeg,segment_symm,i'] using hxj
   have ⟨hji,hx⟩ := hint i' j' (by omega) (by omega) (by omega) x hxj' hxi'
   refine ⟨by omega,?_⟩
   simp only [pathSegs_reverse,List.getElem_map,List.getElem_reverse,Prod.snd_swap]
   rw [pathSegs_getElem L i' (by omega)] at hx
   rw [pathSegs_getElem L j' (by omega)]
   have hidx : i' + 1 = j' := hji.symm
   have hplen : (pathSegs L).length = L.length - 1 := pathSegs_length L
   have heq : L[i' + 1]'(by omega) = L[j']'(by omega) := by
    congr 1
   simpa [hx] using heq
lemma onSeg_sub_of_mem {a b x y : Pt} (hx : onSeg x a b) (hy : onSeg y a b) :
 segment ℝ x y ⊆ segment ℝ a b :=
 (convex_segment a b).segment_subset hx hy
theorem shortcut_simple (L : List Pt) (a b : Pt)
 (hhd : L.head? = some a) (htl : L.getLast? = some b) (hab : a ≠ b) :
 ∃ L' : List Pt,IsSimplePath L' ∧
  L'.head? = some a ∧ L'.getLast? = some b ∧
  (∀ s ∈ pathSegs L',∃ s0 ∈ pathSegs L,segment ℝ s.1 s.2 ⊆ segment ℝ s0.1 s0.2) := by
 induction hn : L.length using Nat.strong_induction_on generalizing L a with
 | _ len ih =>
   cases L with
   | nil => simp at hhd
   | cons u rest =>
     simp only [List.head?_cons,Option.some.injEq] at hhd
     subst u
     cases rest with
     | nil =>
       simp at htl
       exact (hab htl).elim
     | cons v rs =>
       by_cases huv : a = v
       · subst v
         have htl' : (a :: rs).getLast? = some b := by simpa using htl
         obtain ⟨L',hs',hh',ht',hsub'⟩ := ih (a :: rs).length (by rw [← hn];simp) (a :: rs) a rfl htl' hab rfl
         exact ⟨L',hs',hh',ht',fun s hs => by
          obtain ⟨s0,hs0,hinc⟩ := hsub' s hs
          exact ⟨s0,List.mem_cons_of_mem _ hs0,hinc⟩⟩
       · by_cases hvb : v = b
         · subst v
           refine ⟨[a,b],⟨by simp,?_,?_⟩,rfl,rfl,?_⟩
           · intro i hi;simp [pathSegs] at hi;subst hi;exact huv
           · intro i j hi hj hij;simp [pathSegs] at hi hj;omega
           · intro s hs;simp [pathSegs] at hs;subst hs
             exact ⟨(a,b),by simp [pathSegs],Set.Subset.rfl⟩
         · have htl' : (v :: rs).getLast? = some b := by simpa using htl
           obtain ⟨M,hM,hMhd,hMtl,hMsub⟩ :=
            ih (v :: rs).length (by rw [← hn];simp) (v :: rs) v rfl htl' hvb rfl
           have hMlen : 2 ≤ M.length := hM.1
           have hMpos : 0 < (pathSegs M).length := by rw [pathSegs_length];omega
           let T : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | (1 - t) • a + t • v ∈ pathSet M}
           have h1_mem : (1 : ℝ) ∈ T := by
            refine ⟨by norm_num,?_⟩
            simp only [sub_self,zero_smul,one_smul,zero_add]
            have h0 : (pathSegs M)[0].1 = v := by
             rw [pathSegs_getElem M 0 hMpos]
             cases M with
             | nil => simp at hMlen
             | cons x xs => simp at hMhd;exact hMhd
            exact Set.mem_biUnion (List.getElem_mem hMpos) (h0 ▸ left_mem_segment ℝ _ _)
           have hT_closed : IsClosed T :=
            isClosed_Icc.inter ((pathSet_isClosed M).preimage (by fun_prop))
           have hT_bdd : BddBelow T := ⟨0,fun _ h => h.1.1⟩
           let tstar := sInf T
           have htstar_mem : tstar ∈ T := hT_closed.csInf_mem ⟨1,h1_mem⟩ hT_bdd
           have htstar_0 : 0 ≤ tstar := htstar_mem.1.1
           have htstar_1 : tstar ≤ 1 := htstar_mem.1.2
           let x : Pt := (1 - tstar) • a + tstar • v
           have hx_mem : x ∈ pathSet M := htstar_mem.2
           have hx_seg : ∃ j : ℕ,∃ hj : j < (pathSegs M).length,onSeg x (pathSegs M)[j].1 (pathSegs M)[j].2 := by
            obtain ⟨s,hs,hxs⟩ := Set.mem_iUnion₂.mp hx_mem
            rw [List.mem_iff_getElem] at hs
            obtain ⟨j,hj,rfl⟩ := hs
            exact ⟨j,hj,hxs⟩
           let js : Finset ℕ := (Finset.range (pathSegs M).length).filter fun j =>
            if hj : j < (pathSegs M).length then onSeg x (pathSegs M)[j].1 (pathSegs M)[j].2 else False
           have hjs_ne : js.Nonempty := by
            obtain ⟨j,hj,hxj⟩ := hx_seg
            exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,by simp [hj,hxj]⟩⟩
           let jmax := js.max' hjs_ne
           have hjmax_mem := Finset.mem_filter.mp (Finset.max'_mem js hjs_ne)
           have hjmax : jmax < (pathSegs M).length := Finset.mem_range.mp hjmax_mem.1
           have hx_jmax : onSeg x (pathSegs M)[jmax].1 (pathSegs M)[jmax].2 := by
            have h := hjmax_mem.2;rw [dif_pos hjmax] at h;exact h
           have hx_not_later : ∀ k (hk : k < (pathSegs M).length),jmax < k →
            ¬ onSeg x (pathSegs M)[k].1 (pathSegs M)[k].2 := by
            intro k hk hgt hxk
            have hmem : k ∈ js := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk,by simp [hk,hxk]⟩
            exact not_lt_of_ge (Finset.le_max' js k hmem) hgt
           have hmin : ∀ t : ℝ,0 ≤ t → t < tstar → (1 - t) • a + t • v ∉ pathSet M := by
            intro t h0 hlt hm
            have hle := csInf_le hT_bdd ⟨⟨h0,le_trans hlt.le htstar_1⟩,hm⟩
            linarith
           have hM_into : ∀ s ∈ pathSegs M,∃ s0 ∈ pathSegs (a :: v :: rs),
            segment ℝ s.1 s.2 ⊆ segment ℝ s0.1 s0.2 := by
            intro s hs
            obtain ⟨s0,hs0,hinc⟩ := hMsub s hs
            exact ⟨s0,List.mem_cons_of_mem _ hs0,hinc⟩
           have hax_sub : segment ℝ a x ⊆ segment ℝ a v :=
            onSeg_sub_of_mem (left_mem_segment ℝ a v) ⟨1 - tstar,tstar,by linarith,htstar_0,by ring,rfl⟩
           have hseg_tail : ∀ k (hk : k < (pathSegs (M.drop (jmax + 1))).length),
            (pathSegs (M.drop (jmax + 1)))[k] = (pathSegs M)[jmax + 1 + k]'(by
             rw [pathSegs_length,List.length_drop] at hk;rw [pathSegs_length];omega) := by
            intro k hk
            rw [pathSegs_getElem _ k hk,pathSegs_getElem M _ (by
             rw [pathSegs_length,List.length_drop] at hk;rw [pathSegs_length];omega)]
            simp [List.getElem_drop,add_assoc]
           have htail_len : 1 ≤ (M.drop (jmax + 1)).length := by
            rw [List.length_drop];rw [pathSegs_length] at hjmax;omega
           have htail_last : (M.drop (jmax + 1)).getLast? = some b := by
            rw [List.getLast?_drop,if_neg (by rw [pathSegs_length] at hjmax;omega),hMtl]
           have hx_sub_jmax : segment ℝ x (pathSegs M)[jmax].2 ⊆
            segment ℝ (pathSegs M)[jmax].1 (pathSegs M)[jmax].2 :=
            onSeg_sub_of_mem hx_jmax (right_mem_segment ℝ _ _)
           have hdisj_ax_M : ∀ y ∈ segment ℝ a x,y ≠ x → y ∉ pathSet M := by
            intro y hy hne
            obtain ⟨p,q,hp,hq,hpq,rfl⟩ := hy
            have hq1 : q < 1 := by
             by_contra hge
             apply hne;simp [show q = 1 by linarith,show p = 0 by linarith]
            have ht_eq : p • a + q • x = (1 - q * tstar) • a + (q * tstar) • v := by
             dsimp [x];ext<;>simp<;>rw [show p = 1 - q by linarith]<;>ring
            rw [ht_eq]
            have hlt : q * tstar < tstar := by
             by_cases ht0 : tstar = 0
             · exfalso;apply hne;dsimp [x];rw [ht0]
               ext<;>simp<;>rw [show p = 1 - q by linarith]<;>ring
             · have htp : 0 < tstar := lt_of_le_of_ne htstar_0 (Ne.symm ht0)
               nlinarith
            exact hmin (q * tstar) (mul_nonneg hq htstar_0) hlt
           by_cases hxa : x = a
           ·
            by_cases hxeq : x = (pathSegs M)[jmax].2
            · let L' := M.drop (jmax + 1)
              have hhd_L' : L'.head? = some a := by
               have hne_d : L' ≠ [] := List.ne_nil_of_length_pos (by dsimp [L'];omega)
               rw [List.head?_eq_some_head hne_d]
               have : L'[0]'(by dsimp [L'];omega) = a := by
                simp only [L',List.getElem_drop,add_zero]
                rw [pathSegs_getElem M jmax hjmax] at hxeq
                exact hxeq.symm.trans hxa
               simpa [List.head_eq_getElem_zero] using this
              have hL'_len : 2 ≤ L'.length := by
               by_contra hlt
               have h1 : L'.length = 1 := by dsimp [L'] at hlt ⊢;omega
               have hne_d : L' ≠ [] := List.ne_nil_of_length_pos (by omega)
               have hlast : L'.getLast? = some b := htail_last
               rw [List.getLast?_eq_some_getLast hne_d] at hlast
               rw [List.head?_eq_some_head hne_d] at hhd_L'
               simp only [Option.some.injEq] at hlast hhd_L'
               have heq : L'.head hne_d = L'.getLast hne_d := by
                rw [List.head_eq_getElem_zero,List.getLast_eq_getElem]
                congr 1;omega
               exact hab (hhd_L'.symm.trans (heq.trans hlast))
              refine ⟨L',⟨hL'_len,?_,?_⟩,hhd_L',htail_last,?_⟩
              · intro i hi;simp only [L'] at hi ⊢;rw [hseg_tail i hi];exact hM.2.1 _ _
              · intro i j hi hj hij y hyi hyj
                simp only [L'] at hi hj hyi hyj ⊢
                have hti := hseg_tail i hi;have htj := hseg_tail j hj
                rw [hti] at hyi ⊢;rw [htj] at hyj
                have hlen_d : (pathSegs (M.drop (jmax + 1))).length = (pathSegs M).length - (jmax + 1) := by
                 rw [pathSegs_length,List.length_drop,pathSegs_length];omega
                have hi' : jmax + 1 + i < (pathSegs M).length := by omega
                have hj' : jmax + 1 + j < (pathSegs M).length := by omega
                have hres := hM.2.2 (jmax + 1 + i) (jmax + 1 + j) hi' hj' (by omega) y hyi hyj
                exact ⟨by linarith [hres.1],hres.2⟩
              · intro s hs;rw [List.mem_iff_getElem] at hs;obtain ⟨i,hi,rfl⟩ := hs
                simp only [L'] at hi ⊢;rw [hseg_tail i hi];exact hM_into _ (List.getElem_mem _)
            · let L' := a :: M.drop (jmax + 1)
              have hL'_segs : pathSegs L' = (a,(pathSegs M)[jmax].2) :: pathSegs (M.drop (jmax + 1)) := by
               have hne_d : M.drop (jmax + 1) ≠ [] := List.ne_nil_of_length_pos (by omega)
               obtain ⟨w,ws,hw⟩ := List.exists_cons_of_ne_nil hne_d
               have hweq : w = (pathSegs M)[jmax].2 := by
                have h0 : (M.drop (jmax + 1))[0]'(by omega) = w := by simp [hw]
                rw [List.getElem_drop] at h0
                rw [pathSegs_getElem M jmax hjmax];exact h0.symm
               simp [L',hw,pathSegs,hweq]
              refine ⟨L',⟨by dsimp [L'];omega,?_,?_⟩,rfl,?_,?_⟩
              · intro i hi;simp only [hL'_segs] at hi ⊢
                cases i with
                | zero => exact fun h => hxeq (hxa.trans h)
                | succ k => simp only [List.getElem_cons_succ];rw [hseg_tail k (by simpa using hi)];exact hM.2.1 _ _
              · intro i j hi hj hij y hyi hyj
                simp only [hL'_segs] at hi hj hyi hyj ⊢
                cases i with
                | zero =>
                  cases j with
                  | zero => omega
                  | succ k =>
                    simp only [List.getElem_cons_zero,List.getElem_cons_succ] at hyi hyj ⊢
                    rw [hseg_tail k (by simpa using hj)] at hyj
                    have hyi' : onSeg y (pathSegs M)[jmax].1 (pathSegs M)[jmax].2 :=
                     hx_sub_jmax (hxa ▸ hyi)
                    have ⟨hk,hy⟩ := hM.2.2 jmax (jmax + 1 + k) hjmax _ (by omega) y hyi' hyj
                    exact ⟨by omega,hy⟩
                | succ i' =>
                  cases j with
                  | zero => omega
                  | succ j' =>
                    simp only [List.getElem_cons_succ] at hyi hyj ⊢
                    have hti := hseg_tail i' (by simpa using hi);have htj := hseg_tail j' (by simpa using hj)
                    rw [hti] at hyi ⊢;rw [htj] at hyj
                    simp only [List.length_cons] at hi hj
                    have hlen_d : (pathSegs (M.drop (jmax + 1))).length = (pathSegs M).length - (jmax + 1) := by
                     rw [pathSegs_length,List.length_drop,pathSegs_length];omega
                    have hi' : jmax + 1 + i' < (pathSegs M).length := by omega
                    have hj' : jmax + 1 + j' < (pathSegs M).length := by omega
                    have hres := hM.2.2 (jmax + 1 + i') (jmax + 1 + j') hi' hj' (by omega) y hyi hyj
                    exact ⟨by omega,hres.2⟩
              · simp [L',List.getLast?_cons_of_ne_nil,List.ne_nil_of_length_pos (by omega : 0 < (M.drop (jmax + 1)).length),htail_last]
              · intro s hs;rw [hL'_segs] at hs
                rcases List.mem_cons.mp hs with rfl | hs'
                · obtain ⟨s0,hs0,hinc⟩ := hM_into (pathSegs M)[jmax] (List.getElem_mem hjmax)
                  exact ⟨s0,hs0,(hxa ▸ hx_sub_jmax).trans hinc⟩
                · rw [List.mem_iff_getElem] at hs';obtain ⟨i,hi,rfl⟩ := hs'
                  rw [hseg_tail i hi];exact hM_into _ (List.getElem_mem _)
           · by_cases hxeq : x = (pathSegs M)[jmax].2
             · let L' := a :: M.drop (jmax + 1)
               have hL'_segs : pathSegs L' = (a,x) :: pathSegs (M.drop (jmax + 1)) := by
                have hne_d : M.drop (jmax + 1) ≠ [] := List.ne_nil_of_length_pos (by omega)
                obtain ⟨w,ws,hw⟩ := List.exists_cons_of_ne_nil hne_d
                have hweq : w = x := by
                 have h0 : (M.drop (jmax + 1))[0]'(by omega) = w := by simp [hw]
                 rw [List.getElem_drop] at h0
                 rw [hxeq,pathSegs_getElem M jmax hjmax];exact h0.symm
                simp [L',hw,pathSegs,hweq]
               refine ⟨L',⟨by dsimp [L'];omega,?_,?_⟩,rfl,?_,?_⟩
               · intro i hi;simp only [hL'_segs] at hi ⊢
                 cases i with
                 | zero => exact Ne.symm hxa
                 | succ k => simp only [List.getElem_cons_succ];rw [hseg_tail k (by simpa using hi)];exact hM.2.1 _ _
               · intro i j hi hj hij y hyi hyj
                 simp only [hL'_segs] at hi hj hyi hyj ⊢
                 cases i with
                 | zero =>
                   cases j with
                   | zero => omega
                   | succ k =>
                     simp only [List.getElem_cons_zero,List.getElem_cons_succ] at hyi hyj ⊢
                     rw [hseg_tail k (by simpa using hj)] at hyj
                     have hy_eq : y = x := by
                      by_contra hne
                      exact hdisj_ax_M y hyi hne (Set.mem_biUnion (List.getElem_mem _) hyj)
                     subst hy_eq
                     by_cases hk0 : k = 0
                     · exact ⟨by omega,rfl⟩
                     · exact (hx_not_later (jmax + 1 + k) _ (by omega) hyj).elim
                 | succ i' =>
                   cases j with
                   | zero => omega
                   | succ j' =>
                     simp only [List.getElem_cons_succ] at hyi hyj ⊢
                     have hti := hseg_tail i' (by simpa using hi);have htj := hseg_tail j' (by simpa using hj)
                     rw [hti] at hyi ⊢;rw [htj] at hyj
                     simp only [List.length_cons] at hi hj
                     have hlen_d : (pathSegs (M.drop (jmax + 1))).length = (pathSegs M).length - (jmax + 1) := by
                      rw [pathSegs_length,List.length_drop,pathSegs_length];omega
                     have hi' : jmax + 1 + i' < (pathSegs M).length := by omega
                     have hj' : jmax + 1 + j' < (pathSegs M).length := by omega
                     have hres := hM.2.2 (jmax + 1 + i') (jmax + 1 + j') hi' hj' (by omega) y hyi hyj
                     exact ⟨by omega,hres.2⟩
               · simp [L',List.getLast?_cons_of_ne_nil,List.ne_nil_of_length_pos (by omega : 0 < (M.drop (jmax + 1)).length),htail_last]
               · intro s hs;rw [hL'_segs] at hs
                 rcases List.mem_cons.mp hs with rfl | hs'
                 · exact ⟨(a,v),by simp [pathSegs],hax_sub⟩
                 · rw [List.mem_iff_getElem] at hs';obtain ⟨i,hi,rfl⟩ := hs'
                   rw [hseg_tail i hi];exact hM_into _ (List.getElem_mem _)
             · let L' := a :: x :: M.drop (jmax + 1)
               have hL'_segs : pathSegs L' = (a,x) :: (x,(pathSegs M)[jmax].2) :: pathSegs (M.drop (jmax + 1)) := by
                have hne_d : M.drop (jmax + 1) ≠ [] := List.ne_nil_of_length_pos (by omega)
                obtain ⟨w,ws,hw⟩ := List.exists_cons_of_ne_nil hne_d
                have hweq : w = (pathSegs M)[jmax].2 := by
                 have h0 : (M.drop (jmax + 1))[0]'(by omega) = w := by simp [hw]
                 rw [List.getElem_drop] at h0
                 rw [pathSegs_getElem M jmax hjmax];exact h0.symm
                simp [L',hw,pathSegs,hweq]
               refine ⟨L',⟨by dsimp [L'];omega,?_,?_⟩,rfl,?_,?_⟩
               · intro i hi;simp only [hL'_segs] at hi ⊢
                 cases i with
                 | zero => exact Ne.symm hxa
                 | succ k =>
                   cases k with
                   | zero => exact hxeq
                   | succ m => simp only [List.getElem_cons_succ];rw [hseg_tail m (by simpa using hi)];exact hM.2.1 _ _
               · intro i j hi hj hij y hyi hyj
                 simp only [hL'_segs] at hi hj hyi hyj ⊢
                 cases i with
                 | zero =>
                   cases j with
                   | zero => omega
                   | succ k =>
                     cases k with
                     | zero =>
                       simp only [List.getElem_cons_zero,List.getElem_cons_succ] at hyi hyj ⊢
                       have hy_eq : y = x := by
                        by_contra hne
                        exact hdisj_ax_M y hyi hne (Set.mem_biUnion (List.getElem_mem hjmax) (hx_sub_jmax hyj))
                       exact ⟨trivial,hy_eq⟩
                     | succ m =>
                       simp only [List.getElem_cons_zero,List.getElem_cons_succ] at hyi hyj ⊢
                       rw [hseg_tail m (by simpa using hj)] at hyj
                       have hy_eq : y = x := by
                        by_contra hne
                        exact hdisj_ax_M y hyi hne (Set.mem_biUnion (List.getElem_mem _) hyj)
                       subst hy_eq
                       exact (hx_not_later (jmax + 1 + m) _ (by omega) hyj).elim
                 | succ i' =>
                   cases j with
                   | zero => omega
                   | succ j' =>
                     cases i' with
                     | zero =>
                       cases j' with
                       | zero => omega
                       | succ m =>
                         simp only [List.getElem_cons_succ,List.getElem_cons_zero] at hyi hyj ⊢
                         rw [hseg_tail m (by simpa using hj)] at hyj
                         have ⟨h1,h2⟩ := hM.2.2 jmax (jmax + 1 + m) hjmax _ (by omega) y (hx_sub_jmax hyi) hyj
                         exact ⟨by omega,h2⟩
                     | succ i'' =>
                       cases j' with
                       | zero => omega
                       | succ j'' =>
                         simp only [List.getElem_cons_succ] at hyi hyj ⊢
                         have hti := hseg_tail i'' (by simpa using hi);have htj := hseg_tail j'' (by simpa using hj)
                         rw [hti] at hyi ⊢;rw [htj] at hyj
                         simp only [List.length_cons] at hi hj
                         have hlen_d : (pathSegs (M.drop (jmax + 1))).length = (pathSegs M).length - (jmax + 1) := by
                          rw [pathSegs_length,List.length_drop,pathSegs_length];omega
                         have hi' : jmax + 1 + i'' < (pathSegs M).length := by omega
                         have hj' : jmax + 1 + j'' < (pathSegs M).length := by omega
                         have hres := hM.2.2 (jmax + 1 + i'') (jmax + 1 + j'') hi' hj' (by omega) y hyi hyj
                         exact ⟨by omega,hres.2⟩
               · simp [L',List.getLast?_cons_of_ne_nil,List.ne_nil_of_length_pos (by omega : 0 < (M.drop (jmax + 1)).length),htail_last]
               · intro s hs;rw [hL'_segs] at hs
                 rcases List.mem_cons.mp hs with rfl | hs1
                 · exact ⟨(a,v),by simp [pathSegs],hax_sub⟩
                 · rcases List.mem_cons.mp hs1 with rfl | hs2
                   · obtain ⟨s0,hs0,hinc⟩ := hM_into (pathSegs M)[jmax] (List.getElem_mem hjmax)
                     exact ⟨s0,hs0,hx_sub_jmax.trans hinc⟩
                   · rw [List.mem_iff_getElem] at hs2;obtain ⟨i,hi,rfl⟩ := hs2
                     rw [hseg_tail i hi];exact hM_into _ (List.getElem_mem _)
end OPGUps.PL
namespace OPGUps.PL
open OPGUps.Geom SimpleGraph
open scoped Real
abbrev PDart {V : Type} (G : SimpleGraph V) := {p : V × V // G.Adj p.1 p.2}
def PDart.rev {V : Type} {G : SimpleGraph V} (d : PDart G) : PDart G :=
 ⟨(d.1.2,d.1.1),d.2.symm⟩
@[simp] lemma PDart.rev_rev {V : Type} {G : SimpleGraph V} (d : PDart G) :
 d.rev.rev = d := by ext<;>rfl
lemma PDart.rev_ne {V : Type} {G : SimpleGraph V} (d : PDart G) : d.rev ≠ d := by
 intro h;exact d.2.ne (congrArg (fun x : PDart G => x.1.1) h).symm
lemma eNorm_add_le (p q : Pt) : eNorm (p + q) ≤ eNorm p + eNorm q := by
 unfold eNorm;rw [toC_add];exact norm_add_le _ _
lemma eNorm_sub_comm (p q : Pt) : eNorm (p - q) = eNorm (q - p) := by
 unfold eNorm;rw [toC_sub,toC_sub,norm_sub_rev]
lemma eNorm_smul_nonneg {t : ℝ} (ht : 0 ≤ t) (p : Pt) : eNorm (t • p) = t * eNorm p := by
 unfold eNorm;rw [toC_smul,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht]
lemma eNorm_dist_seg_le {a b x : Pt} (hx : onSeg x a b) :
 eNorm (x - a) ≤ eNorm (b - a) := by
 obtain ⟨s,t,hs,ht,hst,rfl⟩ := hx
 have heq : (s • a + t • b) - a = t • (b - a) := by
  ext<;>simp<;>rw [show s = 1 - t by linarith]<;>ring
 rw [heq,eNorm_smul_nonneg ht]
 nlinarith [show 0 ≤ eNorm (b - a) from norm_nonneg _]
lemma eNorm_pos_of_ne {p q : Pt} (h : p ≠ q) : 0 < eNorm (p - q) :=
 eNorm_pos_iff.mpr (sub_ne_zero.mpr h)
lemma eNorm_continuous : Continuous eNorm :=
 continuous_norm.comp toC_continuous
lemma exists_min_dist_compact {A B : Set Pt} (hA : IsCompact A) (hB : IsCompact B)
 (hAn : A.Nonempty) (hBn : B.Nonempty) (hdisj : Disjoint A B) :
 ∃ δ : ℝ,0 < δ ∧ ∀ a ∈ A,∀ b ∈ B,δ ≤ eNorm (a - b) := by
 have hcomp : IsCompact (A ×ˢ B) := hA.prod hB
 have hne : (A ×ˢ B).Nonempty := hAn.prod hBn
 have hcont : ContinuousOn (fun p : Pt × Pt => eNorm (p.1 - p.2)) (A ×ˢ B) :=
  (eNorm_continuous.comp (continuous_fst.sub continuous_snd)).continuousOn
 obtain ⟨⟨a0,b0⟩,⟨ha0,hb0⟩,hmin⟩ := hcomp.exists_isMinOn hne hcont
 have hne0 : a0 ≠ b0 := fun h => Set.disjoint_left.mp hdisj ha0 (h ▸ hb0)
 exact ⟨eNorm (a0 - b0),eNorm_pos_of_ne hne0,fun a ha b hb => hmin (Set.mk_mem_prod ha hb)⟩
lemma subdivide_curve {f : ℝ → Pt} {tA tB ε : ℝ} (hab : tA < tB) (hε : 0 < ε)
 (hcont : ContinuousOn f (Set.Icc tA tB)) :
 ∃ L : List Pt,
  2 ≤ L.length ∧ L.head? = some (f tA) ∧ L.getLast? = some (f tB) ∧
  (∀ p ∈ L,∃ t ∈ Set.Icc tA tB,p = f t) ∧
  (∀ s ∈ pathSegs L,eNorm (s.2 - s.1) < ε ∧
   ∀ x,onSeg x s.1 s.2 → ∃ t ∈ Set.Icc tA tB,eNorm (x - f t) < ε) := by
 have huc : UniformContinuousOn f (Set.Icc tA tB) :=
  isCompact_Icc.uniformContinuousOn_of_continuous hcont
 rw [Metric.uniformContinuousOn_iff] at huc
 obtain ⟨δ,hδ,hstep⟩ := huc (ε / 2) (by linarith)
 obtain ⟨N,hN⟩ := exists_nat_gt ((tB - tA) / δ)
 have hNpos : 0 < N := by
  by_contra h0;push_neg at h0
  have : (N : ℝ) = 0 := by exact_mod_cast Nat.le_zero.mp h0
  have : 0 < (tB - tA) / δ := div_pos (sub_pos.mpr hab) hδ
  linarith
 let ts : ℕ → ℝ := fun k => tA + (k : ℝ) / (N : ℝ) * (tB - tA)
 have hts_mem : ∀ k ≤ N,ts k ∈ Set.Icc tA tB := by
  intro k hk
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hNpos
  have hkr : (k : ℝ) ≤ N := by exact_mod_cast hk
  constructor
  · dsimp [ts];have : 0 ≤ (k : ℝ) / N * (tB - tA) := mul_nonneg (by positivity) (sub_nonneg.mpr hab.le);linarith
  · dsimp [ts];have : (k : ℝ) / N ≤ 1 := (div_le_one hNr).mpr hkr;nlinarith
 let L : List Pt := (List.range (N + 1)).map fun k => f (ts k)
 have hLlen : L.length = N + 1 := by simp [L]
 have hhd : L.head? = some (f tA) := by
  have : L ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [List.head?_eq_some_head this,List.head_eq_getElem_zero]
  simp [L,ts]
 have htl : L.getLast? = some (f tB) := by
  have hne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [List.getLast?_eq_some_getLast hne,List.getLast_eq_getElem]
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
  simp [L,ts,hNr]
 have hverts : ∀ p ∈ L,∃ t ∈ Set.Icc tA tB,p = f t := by
  intro p hp
  rw [List.mem_iff_getElem] at hp
  obtain ⟨k,hk,rfl⟩ := hp
  rw [hLlen] at hk
  exact ⟨ts k,hts_mem k (by omega),by simp [L]⟩
 have hsegs : ∀ s ∈ pathSegs L,eNorm (s.2 - s.1) < ε ∧
  ∀ x,onSeg x s.1 s.2 → ∃ t ∈ Set.Icc tA tB,eNorm (x - f t) < ε := by
  intro s hs
  rw [List.mem_iff_getElem] at hs
  obtain ⟨k,hk,rfl⟩ := hs
  rw [pathSegs_getElem L k hk]
  rw [pathSegs_length,hLlen] at hk
  have hkN : k + 1 ≤ N := by omega
  have hts1 := hts_mem k (by omega)
  have hts2 := hts_mem (k + 1) hkN
  have hgap : dist (ts k) (ts (k + 1)) < δ := by
   have hNr : 0 < (N : ℝ) := by exact_mod_cast hNpos
   have heq : ts (k + 1) - ts k = (tB - tA) / N := by dsimp [ts];push_cast;field_simp;ring
   rw [Real.dist_eq,abs_sub_comm,heq,abs_of_pos (div_pos (sub_pos.mpr hab) hNr)]
   rw [div_lt_iff₀ hδ] at hN;rw [div_lt_iff₀ hNr];linarith
  have hd : dist (f (ts k)) (f (ts (k + 1))) < ε / 2 := hstep _ hts1 _ hts2 hgap
  have henorm_lt : eNorm (f (ts (k + 1)) - f (ts k)) < ε := by
   have hd1 : |((f (ts (k + 1))).1 - (f (ts k)).1)| < ε / 2 := by
    rw [Prod.dist_eq] at hd
    have := lt_of_le_of_lt (le_max_left _ _) hd
    rw [Real.dist_eq,abs_sub_comm] at this;exact this
   have hd2 : |((f (ts (k + 1))).2 - (f (ts k)).2)| < ε / 2 := by
    rw [Prod.dist_eq] at hd
    have := lt_of_le_of_lt (le_max_right _ _) hd
    rw [Real.dist_eq,abs_sub_comm] at this;exact this
   rw [eNorm_eq_sqrt]
   have hsq : ((f (ts (k + 1))).1 - (f (ts k)).1) ^ 2 +
    ((f (ts (k + 1))).2 - (f (ts k)).2) ^ 2 < ε ^ 2 := by
    nlinarith [sq_abs ((f (ts (k + 1))).1 - (f (ts k)).1),
     sq_abs ((f (ts (k + 1))).2 - (f (ts k)).2),
     abs_nonneg ((f (ts (k + 1))).1 - (f (ts k)).1),
     abs_nonneg ((f (ts (k + 1))).2 - (f (ts k)).2)]
   calc Real.sqrt (((f (ts (k + 1))).1 - (f (ts k)).1) ^ 2 +
        ((f (ts (k + 1))).2 - (f (ts k)).2) ^ 2)
       < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq
     _ = ε := Real.sqrt_sq hε.le
  have hs1 : L[k]'(by omega) = f (ts k) := by simp [L]
  have hs2 : L[k + 1]'(by omega) = f (ts (k + 1)) := by simp [L]
  rw [hs1,hs2]
  refine ⟨henorm_lt,fun x hx => ⟨ts k,hts1,lt_of_le_of_lt (eNorm_dist_seg_le hx) henorm_lt⟩⟩
 exact ⟨L,by omega,hhd,htl,hverts,hsegs⟩
structure PLDrawing {n : ℕ} (G : SimpleGraph (Fin n)) where
 pos : Fin n → Pt
 pos_inj : Function.Injective pos
 r : ℝ
 r_pos : 0 < r
 ball_disj : ∀ u v : Fin n,u ≠ v → 2 * r < eNorm (pos u - pos v)
 poly : PDart G → List Pt
 rayPt : PDart G → Pt
 ray_norm : ∀ d : PDart G,eNorm (rayPt d - pos d.1.1) = r
 ray_inj : ∀ d1 d2 : PDart G,d1.1.1 = d2.1.1 → d1 ≠ d2 → rayPt d1 ≠ rayPt d2
 poly_rev : ∀ d : PDart G,poly d.rev = (poly d).reverse
 poly_simple : ∀ d : PDart G,IsSimplePath (poly d)
 poly_head : ∀ d : PDart G,(poly d).head? = some (pos d.1.1)
 poly_last : ∀ d : PDart G,(poly d).getLast? = some (pos d.1.2)
 poly_len : ∀ d : PDart G,3 ≤ (poly d).length
 poly_first : ∀ d : PDart G,∃ h : 0 < (pathSegs (poly d)).length,
  segment ℝ (pathSegs (poly d))[0].1 (pathSegs (poly d))[0].2 ⊆ segment ℝ (pos d.1.1) (rayPt d) ∧
  r / 2 ≤ eNorm ((pathSegs (poly d))[0].2 - pos d.1.1)
 poly_mid_out : ∀ d : PDart G,∀ i (hi : i < (pathSegs (poly d)).length),
  1 ≤ i → i + 1 < (pathSegs (poly d)).length →
  ∀ u : Fin n,∀ x,onSeg x (pathSegs (poly d))[i].1 (pathSegs (poly d))[i].2 →
   r / 2 < eNorm (x - pos u)
 poly_disj : ∀ d1 d2 : PDart G,d1 ≠ d2 → d1 ≠ d2.rev →
  ∀ x,x ∈ pathSet (poly d1) → x ∈ pathSet (poly d2) →
   ∃ u : Fin n,x = pos u ∧ (u = d1.1.1 ∨ u = d1.1.2) ∧ (u = d2.1.1 ∨ u = d2.1.2)
 poly_avoid_vtx : ∀ d : PDart G,∀ u : Fin n,u ≠ d.1.1 → u ≠ d.1.2 →
  pos u ∉ pathSet (poly d)
lemma exit_enter_times {f : unitInterval → Pt} (hf : Continuous f)
 {c1 c2 : Pt} {r : ℝ} (hr : 0 < r)
 (h0 : f 0 = c1) (h1 : f 1 = c2) (hfar : 2 * r < eNorm (c1 - c2)) :
 ∃ tA tB : ℝ,0 < tA ∧ tA < tB ∧ tB < 1 ∧
  ∃ (htA : tA ∈ Set.Icc (0 : ℝ) 1) (htB : tB ∈ Set.Icc (0 : ℝ) 1),
   eNorm (f ⟨tA,htA⟩ - c1) = r ∧
   eNorm (f ⟨tB,htB⟩ - c2) = r ∧
   (∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1),tA ≤ t → t ≤ tB →
    r ≤ eNorm (f ⟨t,ht⟩ - c1) ∧ r ≤ eNorm (f ⟨t,ht⟩ - c2)) ∧
   (∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1),tA < t → r < eNorm (f ⟨t,ht⟩ - c1)) := by
 let g : ℝ → Pt := fun t => f (Set.projIcc (0 : ℝ) 1 (by norm_num) t)
 have hg : Continuous g := hf.comp continuous_projIcc
 have hg_eq : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1),g t = f ⟨t,ht⟩ := by
  intro t ht;simp [g,Set.projIcc_of_mem _ ht]
 have h0f : f ⟨0,by norm_num⟩ = c1 := h0
 have h1f : f ⟨1,by norm_num⟩ = c2 := h1
 let S1 : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | eNorm (g t - c1) ≤ r}
 have hS1_ne : S1.Nonempty := ⟨0,by norm_num,by rw [hg_eq 0 (by norm_num),h0f,sub_self,eNorm_eq_sqrt];simp [hr.le]⟩
 have hS1_cl : IsClosed S1 := isClosed_Icc.inter (isClosed_le (eNorm_continuous.comp (hg.sub continuous_const)) continuous_const)
 have hS1_bd : BddAbove S1 := ⟨1,fun _ h => h.1.2⟩
 let tA := sSup S1
 have htA_mem : tA ∈ S1 := hS1_cl.csSup_mem hS1_ne hS1_bd
 have htA_pos : 0 < tA := by
  by_contra hle;push Not at hle
  have h0' : tA = 0 := le_antisymm hle htA_mem.1.1
  have hopen : IsOpen {t : ℝ | eNorm (g t - c1) < r} :=
   isOpen_lt (eNorm_continuous.comp (hg.sub continuous_const)) continuous_const
  have hmem0 : (0 : ℝ) ∈ {t : ℝ | eNorm (g t - c1) < r} := by
   change eNorm (g 0 - c1) < r;rw [hg_eq 0 (by norm_num),h0f,sub_self,eNorm_eq_sqrt];simp [hr]
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hopen 0 hmem0
  set t' := min (δ / 2) (1 / 2)
  have ht'_S1 : t' ∈ S1 := ⟨⟨by positivity,by linarith [min_le_right (δ / 2) (1 / 2)]⟩,
   le_of_lt (hball (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity)];linarith [min_le_left (δ / 2) (1 / 2)]))⟩
  have := le_csSup hS1_bd ht'_S1
  linarith [show 0 < t' by positivity]
 have htA_lt1 : tA < 1 := by
  rcases htA_mem.1.2.eq_or_lt with h1eq | hlt
  · have := htA_mem.2;rw [h1eq,hg_eq 1 (by norm_num),h1f,eNorm_sub_comm] at this;linarith
  · exact hlt
 have hgt_c1 : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1),tA < t → r < eNorm (f ⟨t,ht⟩ - c1) := by
  intro t ht hlt;by_contra hle;push_neg at hle
  have := le_csSup hS1_bd ⟨ht,by rwa [hg_eq t ht]⟩;linarith
 have heq_c1 : eNorm (f ⟨tA,htA_mem.1⟩ - c1) = r := by
  apply le_antisymm (by rw [← hg_eq tA htA_mem.1];exact htA_mem.2)
  by_contra hlt;push_neg at hlt
  have hopen : IsOpen {t : ℝ | eNorm (g t - c1) < r} :=
   isOpen_lt (eNorm_continuous.comp (hg.sub continuous_const)) continuous_const
  have hm : tA ∈ {t : ℝ | eNorm (g t - c1) < r} := by
   change eNorm (g tA - c1) < r;rwa [hg_eq tA htA_mem.1]
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hopen tA hm
  set t' := tA + min (δ / 2) ((1 - tA) / 2)
  have hmp : 0 < min (δ / 2) ((1 - tA) / 2) := lt_min (by linarith) (by linarith)
  have ht'_Icc : t' ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [htA_pos],
   by linarith [min_le_right (δ / 2) ((1 - tA) / 2)]⟩
  have ht'_lt : eNorm (f ⟨t',ht'_Icc⟩ - c1) < r := by
   rw [← hg_eq t' ht'_Icc];apply hball
   rw [Metric.mem_ball,Real.dist_eq,show t' - tA = min (δ / 2) ((1 - tA) / 2) by dsimp [t'];ring,
    abs_of_pos hmp];linarith [min_le_left (δ / 2) ((1 - tA) / 2)]
  linarith [hgt_c1 t' ht'_Icc (by linarith [lt_min (by linarith : 0 < δ / 2) (by linarith : 0 < (1 - tA) / 2)])]
 let S2 : Set ℝ := {t ∈ Set.Icc tA 1 | eNorm (g t - c2) ≤ r}
 have hS2_ne : S2.Nonempty := ⟨1,⟨htA_lt1.le,le_rfl⟩,by rw [hg_eq 1 (by norm_num),h1f,sub_self,eNorm_eq_sqrt];simp [hr.le]⟩
 have hS2_cl : IsClosed S2 := isClosed_Icc.inter (isClosed_le (eNorm_continuous.comp (hg.sub continuous_const)) continuous_const)
 have hS2_bd : BddBelow S2 := ⟨tA,fun _ h => h.1.1⟩
 let tB := sInf S2
 have htB_mem : tB ∈ S2 := hS2_cl.csInf_mem hS2_ne hS2_bd
 have htB_Icc : tB ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans htA_pos.le htB_mem.1.1,htB_mem.1.2⟩
 have htA_lt_tB : tA < tB := by
  rcases htB_mem.1.1.eq_or_lt with heq | hlt
  · have h1' := htB_mem.2;rw [← heq,hg_eq tA htA_mem.1] at h1'
    have htri : eNorm (c1 - c2) ≤ eNorm (f ⟨tA,htA_mem.1⟩ - c1) + eNorm (f ⟨tA,htA_mem.1⟩ - c2) := by
     have := eNorm_add_le (c1 - f ⟨tA,htA_mem.1⟩) (f ⟨tA,htA_mem.1⟩ - c2)
     rw [show (c1 - f ⟨tA,htA_mem.1⟩) + (f ⟨tA,htA_mem.1⟩ - c2) = c1 - c2 by abel,
      eNorm_sub_comm c1 (f ⟨tA,htA_mem.1⟩)] at this;exact this
    linarith
  · exact hlt
 have htB_lt1 : tB < 1 := by
  by_contra hge;push_neg at hge
  have h1eq : tB = 1 := le_antisymm htB_mem.1.2 hge
  have hopen : IsOpen {t : ℝ | eNorm (g t - c2) < r} :=
   isOpen_lt (eNorm_continuous.comp (hg.sub continuous_const)) continuous_const
  have hmem1 : (1 : ℝ) ∈ {t : ℝ | eNorm (g t - c2) < r} := by
   change eNorm (g 1 - c2) < r;rw [hg_eq 1 (by norm_num),h1f,sub_self,eNorm_eq_sqrt];simp [hr]
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hopen 1 hmem1
  set t' := 1 - min (δ / 2) ((1 - tA) / 2)
  have ht'_S2 : t' ∈ S2 := ⟨⟨by linarith [min_le_right (δ / 2) ((1 - tA) / 2)],by linarith [show 0 < min (δ / 2) ((1 - tA) / 2) by positivity]⟩,
   le_of_lt (hball (by rw [Metric.mem_ball,Real.dist_eq,show t' - 1 = -min (δ / 2) ((1 - tA) / 2) by dsimp [t'];ring,
    abs_neg,abs_of_pos (by positivity)];linarith [min_le_left (δ / 2) ((1 - tA) / 2)]))⟩
  have := csInf_le hS2_bd ht'_S2
  linarith [show 0 < min (δ / 2) ((1 - tA) / 2) by positivity]
 have heq_c2 : eNorm (f ⟨tB,htB_Icc⟩ - c2) = r := by
  apply le_antisymm (by rw [← hg_eq tB htB_Icc];exact htB_mem.2)
  by_contra hlt;push_neg at hlt
  have hopen : IsOpen {t : ℝ | eNorm (g t - c2) < r} :=
   isOpen_lt (eNorm_continuous.comp (hg.sub continuous_const)) continuous_const
  have hm : tB ∈ {t : ℝ | eNorm (g t - c2) < r} := by
   change eNorm (g tB - c2) < r;rwa [hg_eq tB htB_Icc]
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hopen tB hm
  set t' := tB - min (δ / 2) ((tB - tA) / 2)
  have ht'_S2 : t' ∈ S2 := ⟨⟨by linarith [min_le_right (δ / 2) ((tB - tA) / 2)],by linarith [show 0 < min (δ / 2) ((tB - tA) / 2) by positivity]⟩,
   le_of_lt (hball (by rw [Metric.mem_ball,Real.dist_eq,show t' - tB = -min (δ / 2) ((tB - tA) / 2) by dsimp [t'];ring,
    abs_neg,abs_of_pos (by positivity)];linarith [min_le_left (δ / 2) ((tB - tA) / 2)]))⟩
  have := csInf_le hS2_bd ht'_S2
  linarith [show 0 < min (δ / 2) ((tB - tA) / 2) by positivity]
 refine ⟨tA,tB,htA_pos,htA_lt_tB,htB_lt1,htA_mem.1,htB_Icc,heq_c1,heq_c2,?_,hgt_c1⟩
 intro t ht h1' h2'
 refine ⟨?_,?_⟩
 · rcases h1'.eq_or_lt with rfl | hlt
   · exact heq_c1.ge
   · exact (hgt_c1 t ht hlt).le
 · rcases h2'.eq_or_lt with rfl | hlt
   · exact heq_c2.ge
   · by_contra hbad;push_neg at hbad
     have := csInf_le hS2_bd ⟨⟨h1',ht.2⟩,by rw [hg_eq t ht];exact hbad.le⟩
     linarith
end OPGUps.PL
namespace OPGUps.PL
open OPGUps.Geom SimpleGraph
open scoped Real Classical
lemma eNorm_le_two_dist (p q : Pt) : eNorm (p - q) ≤ 2 * dist p q := by
 rw [eNorm_eq_sqrt,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
 set a := |p.1 - q.1|
 set b := |p.2 - q.2|
 have ha : 0 ≤ a := abs_nonneg _
 have hb : 0 ≤ b := abs_nonneg _
 have h1 : (p.1 - q.1) ^ 2 = a ^ 2 := (sq_abs _).symm
 have h2 : (p.2 - q.2) ^ 2 = b ^ 2 := (sq_abs _).symm
 rw [Prod.fst_sub,Prod.snd_sub,h1,h2]
 have hm1 : a ≤ max a b := le_max_left _ _
 have hm2 : b ≤ max a b := le_max_right _ _
 have hsq : a ^ 2 + b ^ 2 ≤ (2 * max a b) ^ 2 := by nlinarith
 calc Real.sqrt (a ^ 2 + b ^ 2)
     ≤ Real.sqrt ((2 * max a b) ^ 2) := Real.sqrt_le_sqrt hsq
   _ = 2 * max a b := Real.sqrt_sq (by positivity)
lemma seg_outside_ball {a b c : Pt} {r : ℝ} (ha : r ≤ eNorm (a - c)) (hstep : eNorm (b - a) < r / 2)
 {x : Pt} (hx : onSeg x a b) : r / 2 < eNorm (x - c) := by
 have hd : eNorm (x - a) ≤ eNorm (b - a) := eNorm_dist_seg_le hx
 have htri : eNorm (a - c) ≤ eNorm (x - a) + eNorm (x - c) := by
  have := eNorm_add_le (a - x) (x - c)
  rw [show (a - x) + (x - c) = a - c by abel,eNorm_sub_comm a x] at this;exact this
 linarith
lemma attach_radial_head {c q b : Pt} {r : ℝ} (hr : 0 < r)
 (hq : eNorm (q - c) = r) (hb_far : r < eNorm (b - c))
 (M : List Pt) (hM : IsSimplePath M)
 (hM_hd : M.head? = some q) (hM_tl : M.getLast? = some b)
 (hM_out : ∀ s ∈ pathSegs M,∀ x,onSeg x s.1 s.2 → r / 2 < eNorm (x - c)) :
 ∃ L : List Pt,IsSimplePath L ∧ L.head? = some c ∧ L.getLast? = some b ∧
  3 ≤ L.length ∧
  (∃ h : 0 < (pathSegs L).length,
   segment ℝ (pathSegs L)[0].1 (pathSegs L)[0].2 ⊆ segment ℝ c q ∧
   r / 2 < eNorm ((pathSegs L)[0].2 - c)) ∧
  (∀ i (hi : i < (pathSegs L).length),1 ≤ i →
   ∃ s0 ∈ pathSegs M,segment ℝ (pathSegs L)[i].1 (pathSegs L)[i].2 ⊆ segment ℝ s0.1 s0.2) := by
 have hMpos : 0 < (pathSegs M).length := by rw [pathSegs_length];have := hM.1;omega
 let T : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | (1 - t) • c + t • q ∈ pathSet M}
 have h1_mem : (1 : ℝ) ∈ T := by
  refine ⟨by norm_num,?_⟩
  simp only [sub_self,zero_smul,one_smul,zero_add]
  have h0 : (pathSegs M)[0].1 = q := by
   rw [pathSegs_getElem M 0 hMpos]
   cases M with | nil => have := hM.1;simp at this | cons x xs => simp at hM_hd;exact hM_hd
  exact Set.mem_biUnion (List.getElem_mem hMpos) (h0 ▸ left_mem_segment ℝ _ _)
 have hT_cl : IsClosed T := isClosed_Icc.inter ((pathSet_isClosed M).preimage (by fun_prop))
 have hT_bd : BddBelow T := ⟨0,fun _ h => h.1.1⟩
 let tstar := sInf T
 have htstar_mem : tstar ∈ T := hT_cl.csInf_mem ⟨1,h1_mem⟩ hT_bd
 let x : Pt := (1 - tstar) • c + tstar • q
 have hx_M : x ∈ pathSet M := htstar_mem.2
 have hx_far : r / 2 < eNorm (x - c) := by
  obtain ⟨s,hs,hxs⟩ := Set.mem_iUnion₂.mp hx_M
  exact hM_out s hs x hxs
 have hxc : x ≠ c := by
  intro h;rw [h,sub_self,eNorm_eq_sqrt] at hx_far;simp at hx_far;linarith
 have hcx_sub : segment ℝ c x ⊆ segment ℝ c q :=
  onSeg_sub_of_mem (left_mem_segment ℝ c q)
   ⟨1 - tstar,tstar,by linarith [htstar_mem.1.2],htstar_mem.1.1,by ring,rfl⟩
 let js : Finset ℕ := (Finset.range (pathSegs M).length).filter fun j =>
  if hj : j < (pathSegs M).length then onSeg x (pathSegs M)[j].1 (pathSegs M)[j].2 else False
 have hjs_ne : js.Nonempty := by
  obtain ⟨s,hs,hxs⟩ := Set.mem_iUnion₂.mp hx_M
  rw [List.mem_iff_getElem] at hs;obtain ⟨j,hj,rfl⟩ := hs
  exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,by rw [dif_pos hj];exact hxs⟩⟩
 let jmax := js.max' hjs_ne
 have hjmax_mem := Finset.mem_filter.mp (Finset.max'_mem js hjs_ne)
 have hjmax : jmax < (pathSegs M).length := Finset.mem_range.mp hjmax_mem.1
 have hx_jmax : onSeg x (pathSegs M)[jmax].1 (pathSegs M)[jmax].2 := by
  have h := hjmax_mem.2;rw [dif_pos hjmax] at h;exact h
 have hx_not_later : ∀ k (hk : k < (pathSegs M).length),jmax < k →
  ¬ onSeg x (pathSegs M)[k].1 (pathSegs M)[k].2 := by
  intro k hk hgt hxk
  exact not_lt_of_ge (Finset.le_max' js k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk,by simp [hk,hxk]⟩)) hgt
 have hdisj_cx_M : ∀ y ∈ segment ℝ c x,y ≠ x → y ∉ pathSet M := by
  intro y hy hne hm
  obtain ⟨u,v,hu,hv,huv,rfl⟩ := hy
  have hlt : v * tstar < tstar := by
   have hv1 : v < 1 := by
    by_contra hge
    have hv_eq : v = 1 := by linarith
    have hu_eq : u = 0 := by linarith
    exact hne (by simp [hu_eq,hv_eq])
   have htpos : 0 < tstar := by
    by_contra h0;push_neg at h0
    have : tstar = 0 := le_antisymm h0 htstar_mem.1.1
    apply hxc;simp [x,this]
   nlinarith
  have heq : u • c + v • x = (1 - v * tstar) • c + (v * tstar) • q := by
   dsimp [x];ext<;>simp<;>rw [show u = 1 - v by linarith]<;>ring
  have := csInf_le hT_bd ⟨⟨mul_nonneg hv htstar_mem.1.1,le_trans hlt.le htstar_mem.1.2⟩,heq ▸ hm⟩
  linarith
 have hseg_tail : ∀ k (hk : k < (pathSegs (M.drop (jmax + 1))).length),
  (pathSegs (M.drop (jmax + 1)))[k] = (pathSegs M)[jmax + 1 + k]'(by
   rw [pathSegs_length,List.length_drop] at hk;rw [pathSegs_length];omega) := by
  intro k hk
  rw [pathSegs_getElem _ k hk,pathSegs_getElem M _ (by
   rw [pathSegs_length,List.length_drop] at hk;rw [pathSegs_length];omega)]
  simp [List.getElem_drop,add_assoc]
 have htail_len : 1 ≤ (M.drop (jmax + 1)).length := by
  rw [List.length_drop];rw [pathSegs_length] at hjmax;omega
 have htail_last : (M.drop (jmax + 1)).getLast? = some b := by
  rw [List.getLast?_drop,if_neg (by rw [pathSegs_length] at hjmax;omega),hM_tl]
 have hx_sub_jmax : segment ℝ x (pathSegs M)[jmax].2 ⊆ segment ℝ (pathSegs M)[jmax].1 (pathSegs M)[jmax].2 :=
  onSeg_sub_of_mem hx_jmax (right_mem_segment ℝ _ _)
 by_cases hxeq : x = (pathSegs M)[jmax].2
 · let L := c :: M.drop (jmax + 1)
   have hL_segs : pathSegs L = (c,x) :: pathSegs (M.drop (jmax + 1)) := by
    have hne_d : M.drop (jmax + 1) ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨w,ws,hw⟩ := List.exists_cons_of_ne_nil hne_d
    have hweq : w = x := by
     have h0 : (M.drop (jmax + 1))[0]'(by omega) = w := by simp [hw]
     rw [List.getElem_drop] at h0;rw [hxeq,pathSegs_getElem M jmax hjmax];exact h0.symm
    simp [L,hw,pathSegs,hweq]
   have hlen_L : 2 ≤ L.length := by dsimp [L];omega
   refine ⟨L,⟨hlen_L,?_,?_⟩,rfl,?_,?_,⟨by rw [hL_segs];simp,?_,?_⟩,?_⟩
   · intro i hi;simp only [hL_segs] at hi ⊢
     cases i with
     | zero => exact hxc.symm
     | succ k => simp only [List.getElem_cons_succ];rw [hseg_tail k (by simpa using hi)];exact hM.2.1 _ _
   · intro i j hi hj hij y hyi hyj
     simp only [hL_segs] at hi hj hyi hyj ⊢
     cases i with
     | zero =>
       cases j with
       | zero => omega
       | succ k =>
         simp only [List.getElem_cons_zero,List.getElem_cons_succ] at hyi hyj ⊢
         rw [hseg_tail k (by simpa using hj)] at hyj
         have hy_eq : y = x := by
          by_contra hne;exact hdisj_cx_M y hyi hne (Set.mem_biUnion (List.getElem_mem _) hyj)
         subst hy_eq
         by_cases hk0 : k = 0
         · exact ⟨by omega,rfl⟩
         · exact (hx_not_later (jmax + 1 + k) _ (by omega) hyj).elim
     | succ i' =>
       cases j with
       | zero => omega
       | succ j' =>
         simp only [List.getElem_cons_succ] at hyi hyj ⊢
         have hti := hseg_tail i' (by simpa using hi);have htj := hseg_tail j' (by simpa using hj)
         rw [hti] at hyi ⊢;rw [htj] at hyj
         have hlen_d : (pathSegs (M.drop (jmax + 1))).length = (pathSegs M).length - (jmax + 1) := by
          rw [pathSegs_length,List.length_drop,pathSegs_length];omega
         simp only [List.length_cons] at hi hj
         have hi' : jmax + 1 + i' < (pathSegs M).length := by omega
         have hj' : jmax + 1 + j' < (pathSegs M).length := by omega
         have hres := hM.2.2 (jmax + 1 + i') (jmax + 1 + j') hi' hj' (by omega) y hyi hyj
         exact ⟨by omega,hres.2⟩
   · simp [L,List.getLast?_cons_of_ne_nil,List.ne_nil_of_length_pos (by omega : 0 < (M.drop (jmax + 1)).length),htail_last]
   · by_contra hlt3
     have hdrop_len : (M.drop (jmax + 1)).length = 1 := by dsimp [L] at hlt3;omega
     have hne_d : M.drop (jmax + 1) ≠ [] := List.ne_nil_of_length_pos (by omega)
     have h0 : (M.drop (jmax + 1))[0]'(by omega) = x := by
      rw [List.getElem_drop,hxeq,pathSegs_getElem M jmax hjmax]
     have hlast_eq : (M.drop (jmax + 1)).getLast hne_d = x := by
      rw [List.getLast_eq_getElem];convert h0 using 2;omega
     have hxb : x = b := by
      rw [List.getLast?_eq_some_getLast hne_d,hlast_eq] at htail_last
      exact Option.some.inj htail_last
     have hxr : eNorm (x - c) ≤ r := by
      have := eNorm_dist_seg_le (hcx_sub (right_mem_segment ℝ c x))
      linarith
     rw [hxb] at hxr;linarith
   · simpa [hL_segs] using hcx_sub
   · simpa [hL_segs] using hx_far
   · intro i hi hi1;simp only [hL_segs] at hi ⊢
     cases i with
     | zero => omega
     | succ k =>
       simp only [List.getElem_cons_succ]
       rw [hseg_tail k (by simpa using hi)]
       have hlen_d : (pathSegs (M.drop (jmax + 1))).length = (pathSegs M).length - (jmax + 1) := by
        rw [pathSegs_length,List.length_drop,pathSegs_length];omega
       simp only [List.length_cons] at hi
       exact ⟨(pathSegs M)[jmax + 1 + k]'(by omega),List.getElem_mem _,Set.Subset.rfl⟩
 · let L := c :: x :: M.drop (jmax + 1)
   have hL_segs : pathSegs L = (c,x) :: (x,(pathSegs M)[jmax].2) :: pathSegs (M.drop (jmax + 1)) := by
    have hne_d : M.drop (jmax + 1) ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨w,ws,hw⟩ := List.exists_cons_of_ne_nil hne_d
    have hweq : w = (pathSegs M)[jmax].2 := by
     have h0 : (M.drop (jmax + 1))[0]'(by omega) = w := by simp [hw]
     rw [List.getElem_drop] at h0;rw [pathSegs_getElem M jmax hjmax];exact h0.symm
    simp [L,hw,pathSegs,hweq]
   refine ⟨L,⟨by dsimp [L];omega,?_,?_⟩,rfl,?_,by dsimp [L];omega,
    ⟨by rw [hL_segs];simp,by simpa [hL_segs] using hcx_sub,by simpa [hL_segs] using hx_far⟩,?_⟩
   · intro i hi;simp only [hL_segs] at hi ⊢
     cases i with
     | zero => exact hxc.symm
     | succ k =>
       cases k with
       | zero => exact hxeq
       | succ m => simp only [List.getElem_cons_succ];rw [hseg_tail m (by simpa using hi)];exact hM.2.1 _ _
   · intro i j hi hj hij y hyi hyj
     simp only [hL_segs] at hi hj hyi hyj ⊢
     cases i with
     | zero =>
       cases j with
       | zero => omega
       | succ k =>
         cases k with
         | zero =>
           simp only [List.getElem_cons_zero,List.getElem_cons_succ] at hyi hyj ⊢
           have hy_eq : y = x := by
            by_contra hne
            exact hdisj_cx_M y hyi hne (Set.mem_biUnion (List.getElem_mem hjmax) (hx_sub_jmax hyj))
           exact ⟨trivial,hy_eq⟩
         | succ m =>
           simp only [List.getElem_cons_zero,List.getElem_cons_succ] at hyi hyj ⊢
           rw [hseg_tail m (by simpa using hj)] at hyj
           have hy_eq : y = x := by
            by_contra hne;exact hdisj_cx_M y hyi hne (Set.mem_biUnion (List.getElem_mem _) hyj)
           subst hy_eq;exact (hx_not_later (jmax + 1 + m) _ (by omega) hyj).elim
     | succ i' =>
       cases j with
       | zero => omega
       | succ j' =>
         cases i' with
         | zero =>
           cases j' with
           | zero => omega
           | succ m =>
             simp only [List.getElem_cons_succ,List.getElem_cons_zero] at hyi hyj ⊢
             rw [hseg_tail m (by simpa using hj)] at hyj
             have ⟨h1,h2⟩ := hM.2.2 jmax (jmax + 1 + m) hjmax _ (by omega) y (hx_sub_jmax hyi) hyj
             exact ⟨by omega,h2⟩
         | succ i'' =>
           cases j' with
           | zero => omega
           | succ j'' =>
             simp only [List.getElem_cons_succ] at hyi hyj ⊢
             have hti := hseg_tail i'' (by simpa using hi);have htj := hseg_tail j'' (by simpa using hj)
             rw [hti] at hyi ⊢;rw [htj] at hyj
             have hlen_d : (pathSegs (M.drop (jmax + 1))).length = (pathSegs M).length - (jmax + 1) := by
              rw [pathSegs_length,List.length_drop,pathSegs_length];omega
             simp only [List.length_cons] at hi hj
             have hi' : jmax + 1 + i'' < (pathSegs M).length := by omega
             have hj' : jmax + 1 + j'' < (pathSegs M).length := by omega
             have hres := hM.2.2 (jmax + 1 + i'') (jmax + 1 + j'') hi' hj' (by omega) y hyi hyj
             exact ⟨by omega,hres.2⟩
   · simp [L,List.getLast?_cons_of_ne_nil,List.ne_nil_of_length_pos (by omega : 0 < (M.drop (jmax + 1)).length),htail_last]
   · intro i hi hi1;simp only [hL_segs] at hi ⊢
     cases i with
     | zero => omega
     | succ k =>
       cases k with
       | zero => exact ⟨(pathSegs M)[jmax],List.getElem_mem hjmax,hx_sub_jmax⟩
       | succ m =>
         simp only [List.getElem_cons_succ]
         rw [hseg_tail m (by simpa using hi)]
         have hlen_d : (pathSegs (M.drop (jmax + 1))).length = (pathSegs M).length - (jmax + 1) := by
          rw [pathSegs_length,List.length_drop,pathSegs_length];omega
         simp only [List.length_cons] at hi
         exact ⟨(pathSegs M)[jmax + 1 + m]'(by omega),List.getElem_mem _,Set.Subset.rfl⟩
end OPGUps.PL
namespace OPGUps.PL
open OPGUps.Geom SimpleGraph OMA.S_opg_small_universal_point_sets_for_planar_graphs
open scoped Real Classical
lemma attach_radial_head_keep_last {c q b : Pt} {r : ℝ} (hr : 0 < r)
 (hq : eNorm (q - c) = r) (hb_far : r < eNorm (b - c))
 (M : List Pt) (hM : IsSimplePath M)
 (hM_hd : M.head? = some q) (hM_tl : M.getLast? = some b)
 (hM_out : ∀ s ∈ pathSegs M,∀ x,onSeg x s.1 s.2 → r / 2 < eNorm (x - c))
 (hlast_far : ∃ hl : 0 < (pathSegs M).length,
  ∀ x,onSeg x (pathSegs M)[(pathSegs M).length - 1].1 (pathSegs M)[(pathSegs M).length - 1].2 →
   r < eNorm (x - c)) :
 ∃ L : List Pt,IsSimplePath L ∧ L.head? = some c ∧ L.getLast? = some b ∧
  3 ≤ L.length ∧
  (∃ h : 0 < (pathSegs L).length,
   segment ℝ (pathSegs L)[0].1 (pathSegs L)[0].2 ⊆ segment ℝ c q ∧
   r / 2 < eNorm ((pathSegs L)[0].2 - c)) ∧
  (∃ h : 0 < (pathSegs L).length,
   (pathSegs L)[(pathSegs L).length - 1] = (pathSegs M)[(pathSegs M).length - 1]'(by have := hlast_far.1;omega)) ∧
  (∀ i (hi : i < (pathSegs L).length),1 ≤ i → i + 1 < (pathSegs L).length →
   ∃ (j : ℕ) (hj : j < (pathSegs M).length),j + 1 < (pathSegs M).length ∧
    segment ℝ (pathSegs L)[i].1 (pathSegs L)[i].2 ⊆ segment ℝ (pathSegs M)[j].1 (pathSegs M)[j].2) := by
 obtain ⟨hlM,hlast_out⟩ := hlast_far
 let T : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | (1 - t) • c + t • q ∈ pathSet M}
 have h1_mem : (1 : ℝ) ∈ T := by
  refine ⟨by norm_num,?_⟩
  simp only [sub_self,zero_smul,one_smul,zero_add]
  have h0 : (pathSegs M)[0].1 = q := by
   rw [pathSegs_getElem M 0 hlM]
   cases M with | nil => have := hM.1;simp at this | cons x xs => simp at hM_hd;exact hM_hd
  exact Set.mem_biUnion (List.getElem_mem hlM) (h0 ▸ left_mem_segment ℝ _ _)
 have hT_cl : IsClosed T := isClosed_Icc.inter ((pathSet_isClosed M).preimage (by fun_prop))
 have hT_bd : BddBelow T := ⟨0,fun _ h => h.1.1⟩
 let tstar := sInf T
 have htstar_mem : tstar ∈ T := hT_cl.csInf_mem ⟨1,h1_mem⟩ hT_bd
 let x : Pt := (1 - tstar) • c + tstar • q
 have hx_M : x ∈ pathSet M := htstar_mem.2
 have hx_far : r / 2 < eNorm (x - c) := by
  obtain ⟨s,hs,hxs⟩ := Set.mem_iUnion₂.mp hx_M;exact hM_out s hs x hxs
 have hx_le : eNorm (x - c) ≤ r := by
  have hxcq : onSeg x c q := ⟨1 - tstar,tstar,by linarith [htstar_mem.1.2],htstar_mem.1.1,by ring,rfl⟩
  linarith [eNorm_dist_seg_le hxcq]
 have hxc : x ≠ c := by
  intro h;rw [h,sub_self,eNorm_eq_sqrt] at hx_far;simp at hx_far;linarith
 have hcx_sub : segment ℝ c x ⊆ segment ℝ c q :=
  onSeg_sub_of_mem (left_mem_segment ℝ c q)
   ⟨1 - tstar,tstar,by linarith [htstar_mem.1.2],htstar_mem.1.1,by ring,rfl⟩
 let js : Finset ℕ := (Finset.range (pathSegs M).length).filter fun j =>
  if hj : j < (pathSegs M).length then onSeg x (pathSegs M)[j].1 (pathSegs M)[j].2 else False
 have hjs_ne : js.Nonempty := by
  obtain ⟨s,hs,hxs⟩ := Set.mem_iUnion₂.mp hx_M
  rw [List.mem_iff_getElem] at hs;obtain ⟨j,hj,rfl⟩ := hs
  exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,by rw [dif_pos hj];exact hxs⟩⟩
 let jmax := js.max' hjs_ne
 have hjmax_mem := Finset.mem_filter.mp (Finset.max'_mem js hjs_ne)
 have hjmax : jmax < (pathSegs M).length := Finset.mem_range.mp hjmax_mem.1
 have hx_jmax : onSeg x (pathSegs M)[jmax].1 (pathSegs M)[jmax].2 := by
  have h := hjmax_mem.2;rw [dif_pos hjmax] at h;exact h
 have hjmax_lt_last : jmax < (pathSegs M).length - 1 := by
  by_contra hge
  have heq : jmax = (pathSegs M).length - 1 := by omega
  have hlast_eq : (pathSegs M)[jmax] = (pathSegs M)[(pathSegs M).length - 1] := by
   congr 1
  rw [hlast_eq] at hx_jmax
  linarith [hlast_out x hx_jmax]
 have hx_not_later : ∀ k (hk : k < (pathSegs M).length),jmax < k →
  ¬ onSeg x (pathSegs M)[k].1 (pathSegs M)[k].2 := fun k hk hgt hxk =>
  not_lt_of_ge (Finset.le_max' js k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk,by simp [hk,hxk]⟩)) hgt
 have hdisj_cx_M : ∀ y ∈ segment ℝ c x,y ≠ x → y ∉ pathSet M := by
  intro y hy hne hm
  obtain ⟨u,v,hu,hv,huv,rfl⟩ := hy
  have hlt : v * tstar < tstar := by
   have hv1 : v < 1 := by
    by_contra hge;exact hne (by simp [show v = 1 by linarith,show u = 0 by linarith])
   have htpos : 0 < tstar := by
    by_contra h0;push Not at h0
    apply hxc;simp [x,le_antisymm h0 htstar_mem.1.1]
   nlinarith
  have heq : u • c + v • x = (1 - v * tstar) • c + (v * tstar) • q := by
   dsimp [x];ext<;>simp<;>rw [show u = 1 - v by linarith]<;>ring
  linarith [csInf_le hT_bd ⟨⟨mul_nonneg hv htstar_mem.1.1,le_trans hlt.le htstar_mem.1.2⟩,heq ▸ hm⟩]
 have hseg_tail : ∀ k (hk : k < (pathSegs (M.drop (jmax + 1))).length),
  (pathSegs (M.drop (jmax + 1)))[k] = (pathSegs M)[jmax + 1 + k]'(by
   rw [pathSegs_length,List.length_drop] at hk;rw [pathSegs_length];omega) := by
  intro k hk
  rw [pathSegs_getElem _ k hk,pathSegs_getElem M _ (by
   rw [pathSegs_length,List.length_drop] at hk;rw [pathSegs_length];omega)]
  simp [List.getElem_drop,add_assoc]
 have htail_len : 2 ≤ (M.drop (jmax + 1)).length := by
  rw [List.length_drop];rw [pathSegs_length] at hjmax_lt_last;omega
 have htail_last : (M.drop (jmax + 1)).getLast? = some b := by
  rw [List.getLast?_drop,if_neg (by rw [pathSegs_length] at hjmax_lt_last;omega),hM_tl]
 have hx_sub_jmax : segment ℝ x (pathSegs M)[jmax].2 ⊆ segment ℝ (pathSegs M)[jmax].1 (pathSegs M)[jmax].2 :=
  onSeg_sub_of_mem hx_jmax (right_mem_segment ℝ _ _)
 by_cases hxeq : x = (pathSegs M)[jmax].2
 · let L := c :: M.drop (jmax + 1)
   have hL_segs : pathSegs L = (c,x) :: pathSegs (M.drop (jmax + 1)) := by
    have hne_d : M.drop (jmax + 1) ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨w,ws,hw⟩ := List.exists_cons_of_ne_nil hne_d
    have hweq : w = x := by
     have h0 : (M.drop (jmax + 1))[0]'(by omega) = w := by simp [hw]
     rw [List.getElem_drop] at h0;rw [hxeq,pathSegs_getElem M jmax hjmax];exact h0.symm
    simp [L,hw,pathSegs,hweq]
   have hL_slen : (pathSegs L).length = (pathSegs (M.drop (jmax + 1))).length + 1 := by
    rw [hL_segs];simp
   have htail_slen : (pathSegs (M.drop (jmax + 1))).length = (pathSegs M).length - (jmax + 1) := by
    rw [pathSegs_length,List.length_drop,pathSegs_length];omega
   refine ⟨L,⟨by dsimp [L];omega,?_,?_⟩,rfl,
    by simp [L,List.getLast?_cons_of_ne_nil,List.ne_nil_of_length_pos (by omega : 0 < (M.drop (jmax + 1)).length),htail_last],
    by dsimp [L];omega,
    ⟨by omega,by simpa [hL_segs] using hcx_sub,by simpa [hL_segs] using hx_far⟩,
    ⟨by omega,?_⟩,?_⟩
   · intro i hi;simp only [hL_segs] at hi ⊢
     cases i with
     | zero => exact hxc.symm
     | succ k => simp only [List.getElem_cons_succ];rw [hseg_tail k (by simpa using hi)];exact hM.2.1 _ _
   · intro i j hi hj hij y hyi hyj
     simp only [hL_segs] at hi hj hyi hyj ⊢
     cases i with
     | zero =>
       cases j with
       | zero => omega
       | succ k =>
         simp only [List.getElem_cons_zero,List.getElem_cons_succ] at hyi hyj ⊢
         rw [hseg_tail k (by simpa using hj)] at hyj
         have hy_eq : y = x := by
          by_contra hne;exact hdisj_cx_M y hyi hne (Set.mem_biUnion (List.getElem_mem _) hyj)
         subst hy_eq
         by_cases hk0 : k = 0
         · exact ⟨by omega,rfl⟩
         · exact (hx_not_later (jmax + 1 + k) _ (by omega) hyj).elim
     | succ i' =>
       cases j with
       | zero => omega
       | succ j' =>
         simp only [List.getElem_cons_succ] at hyi hyj ⊢
         have hti := hseg_tail i' (by simpa using hi);have htj := hseg_tail j' (by simpa using hj)
         rw [hti] at hyi ⊢;rw [htj] at hyj
         simp only [List.length_cons] at hi hj
         have hi' : jmax + 1 + i' < (pathSegs M).length := by omega
         have hj' : jmax + 1 + j' < (pathSegs M).length := by omega
         have hres := hM.2.2 (jmax + 1 + i') (jmax + 1 + j') hi' hj' (by omega) y hyi hyj
         exact ⟨by omega,hres.2⟩
   · have hk : ((c,x) :: pathSegs (M.drop (jmax + 1))).length - 1 = ((pathSegs M).length - (jmax + 2)) + 1 := by
      simp only [List.length_cons,htail_slen];omega
     simp only [hL_segs]
     simp only [hk,List.getElem_cons_succ]
     rw [hseg_tail _ (by rw [htail_slen];omega)]
     congr 1;omega
   · intro i hi hi1 hilt;simp only [hL_segs] at hi hilt ⊢
     cases i with
     | zero => omega
     | succ k =>
       simp only [List.getElem_cons_succ]
       have hk' : k < (pathSegs (M.drop (jmax + 1))).length := by simpa [hL_segs] using hi
       rw [hseg_tail k hk']
       simp only [List.length_cons] at hilt
       exact ⟨jmax + 1 + k,by omega,by omega,Set.Subset.rfl⟩
 · let L := c :: x :: M.drop (jmax + 1)
   have hL_segs : pathSegs L = (c,x) :: (x,(pathSegs M)[jmax].2) :: pathSegs (M.drop (jmax + 1)) := by
    have hne_d : M.drop (jmax + 1) ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨w,ws,hw⟩ := List.exists_cons_of_ne_nil hne_d
    have hweq : w = (pathSegs M)[jmax].2 := by
     have h0 : (M.drop (jmax + 1))[0]'(by omega) = w := by simp [hw]
     rw [List.getElem_drop] at h0;rw [pathSegs_getElem M jmax hjmax];exact h0.symm
    simp [L,hw,pathSegs,hweq]
   have hL_slen : (pathSegs L).length = (pathSegs (M.drop (jmax + 1))).length + 2 := by
    rw [hL_segs];simp
   have htail_slen : (pathSegs (M.drop (jmax + 1))).length = (pathSegs M).length - (jmax + 1) := by
    rw [pathSegs_length,List.length_drop,pathSegs_length];omega
   refine ⟨L,⟨by dsimp [L];omega,?_,?_⟩,rfl,
    by simp [L,List.getLast?_cons_of_ne_nil,List.ne_nil_of_length_pos (by omega : 0 < (M.drop (jmax + 1)).length),htail_last],
    by dsimp [L];omega,
    ⟨by omega,by simpa [hL_segs] using hcx_sub,by simpa [hL_segs] using hx_far⟩,
    ⟨by omega,?_⟩,?_⟩
   · intro i hi;simp only [hL_segs] at hi ⊢
     cases i with
     | zero => exact hxc.symm
     | succ k =>
       cases k with
       | zero => exact hxeq
       | succ m => simp only [List.getElem_cons_succ];rw [hseg_tail m (by simpa using hi)];exact hM.2.1 _ _
   · intro i j hi hj hij y hyi hyj
     simp only [hL_segs] at hi hj hyi hyj ⊢
     cases i with
     | zero =>
       cases j with
       | zero => omega
       | succ k =>
         cases k with
         | zero =>
           simp only [List.getElem_cons_zero,List.getElem_cons_succ] at hyi hyj ⊢
           have hy_eq : y = x := by
            by_contra hne
            exact hdisj_cx_M y hyi hne (Set.mem_biUnion (List.getElem_mem hjmax) (hx_sub_jmax hyj))
           exact ⟨trivial,hy_eq⟩
         | succ m =>
           simp only [List.getElem_cons_zero,List.getElem_cons_succ] at hyi hyj ⊢
           rw [hseg_tail m (by simpa using hj)] at hyj
           have hy_eq : y = x := by
            by_contra hne;exact hdisj_cx_M y hyi hne (Set.mem_biUnion (List.getElem_mem _) hyj)
           subst hy_eq;exact (hx_not_later (jmax + 1 + m) _ (by omega) hyj).elim
     | succ i' =>
       cases j with
       | zero => omega
       | succ j' =>
         cases i' with
         | zero =>
           cases j' with
           | zero => omega
           | succ m =>
             simp only [List.getElem_cons_succ,List.getElem_cons_zero] at hyi hyj ⊢
             rw [hseg_tail m (by simpa using hj)] at hyj
             have hm' : jmax + 1 + m < (pathSegs M).length := by omega
             have hres := hM.2.2 jmax (jmax + 1 + m) hjmax hm' (by omega) y (hx_sub_jmax hyi) hyj
             exact ⟨by omega,hres.2⟩
         | succ i'' =>
           cases j' with
           | zero => omega
           | succ j'' =>
             simp only [List.getElem_cons_succ] at hyi hyj ⊢
             have hti := hseg_tail i'' (by simpa using hi);have htj := hseg_tail j'' (by simpa using hj)
             rw [hti] at hyi ⊢;rw [htj] at hyj
             simp only [List.length_cons] at hi hj
             have hi' : jmax + 1 + i'' < (pathSegs M).length := by omega
             have hj' : jmax + 1 + j'' < (pathSegs M).length := by omega
             have hres := hM.2.2 (jmax + 1 + i'') (jmax + 1 + j'') hi' hj' (by omega) y hyi hyj
             exact ⟨by omega,hres.2⟩
   · have hk : ((c,x) :: (x,(pathSegs M)[jmax].2) :: pathSegs (M.drop (jmax + 1))).length - 1 = ((pathSegs M).length - (jmax + 2)) + 2 := by
      simp only [List.length_cons,htail_slen];omega
     simp only [hL_segs]
     simp only [hk,List.getElem_cons_succ]
     rw [hseg_tail _ (by rw [htail_slen];omega)]
     congr 1;omega
   · intro i hi hi1 hilt;simp only [hL_segs] at hi hilt ⊢
     cases i with
     | zero => omega
     | succ k =>
       cases k with
       | zero => exact ⟨jmax,hjmax,by omega,hx_sub_jmax⟩
       | succ m =>
         simp only [List.getElem_cons_succ]
         have hm' : m < (pathSegs (M.drop (jmax + 1))).length := by simpa [hL_segs] using hi
         rw [hseg_tail m hm']
         simp only [List.length_cons] at hilt
         exact ⟨jmax + 1 + m,by omega,by omega,Set.Subset.rfl⟩
theorem plDrawing_of_isPlanar {n : ℕ} (G : SimpleGraph (Fin n)) (hp : IsPlanar G) :
 Nonempty (PLDrawing G) := by
 obtain ⟨pos,arc,hpos_inj,harc_inj,harc_end,harc_vtx,harc_disj⟩ := hp
 have horient : ∀ e : G.edgeSet,∃ (d : PDart G),s(d.1.1,d.1.2) = e.1 ∧ d.1.1 < d.1.2 := by
  intro ⟨e,he⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    have hadj : G.Adj u v := he
    rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
    · exact ⟨⟨(u,v),hadj⟩,rfl,hlt⟩
    · exact ⟨⟨(v,u),hadj.symm⟩,Sym2.eq_swap,hgt⟩
 have hd_arc : ∀ d : PDart G,d.1.1 < d.1.2 →
  ∃ f : C(unitInterval,Pt),Function.Injective f ∧ f 0 = pos d.1.1 ∧ f 1 = pos d.1.2 ∧
   Set.range f = Set.range (arc ⟨s(d.1.1,d.1.2),d.2⟩) ∧
   (∀ t : unitInterval,(t : ℝ) ∈ Set.Ioo 0 1 → ∃ t' : unitInterval,(t' : ℝ) ∈ Set.Ioo 0 1 ∧
    f t = arc ⟨s(d.1.1,d.1.2),d.2⟩ t') := by
  intro d _
  set e : G.edgeSet := ⟨s(d.1.1,d.1.2),d.2⟩
  have he := harc_end e
  change s(pos d.1.1,pos d.1.2) = s(arc e 0,arc e 1) at he
  rcases Sym2.eq_iff.mp he with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · exact ⟨arc e,harc_inj e,h0.symm,h1.symm,rfl,fun t ht => ⟨t,ht,rfl⟩⟩
  · let revU : C(unitInterval,unitInterval) :=
     ⟨fun t => ⟨1 - (t : ℝ),⟨by linarith [t.2.2],by linarith [t.2.1]⟩⟩,by
      apply Continuous.subtype_mk;fun_prop⟩
    let f : C(unitInterval,Pt) := (arc e).comp revU
    have hrev_inj : Function.Injective revU := fun a b h => by
     ext;have := congrArg Subtype.val h;dsimp [revU] at this;linarith
    refine ⟨f,(harc_inj e).comp hrev_inj,?_,?_,?_,?_⟩
    · change arc e (revU 0) = pos d.1.1
      have hr0 : revU 0 = 1 := by ext;change (1 : ℝ) - 0 = 1;norm_num
      rw [hr0];exact h0.symm
    · change arc e (revU 1) = pos d.1.2
      have hr1 : revU 1 = 0 := by ext;change (1 : ℝ) - 1 = 0;norm_num
      rw [hr1];exact h1.symm
    · ext x;constructor
      · rintro ⟨t,rfl⟩;exact ⟨revU t,rfl⟩
      · rintro ⟨t,rfl⟩;exact ⟨revU t,by simp [f,revU,show (⟨1 - (1 - (t : ℝ)),_⟩ : unitInterval) = t by ext;dsimp;ring]⟩
    · intro t ht
      refine ⟨revU t,⟨by dsimp [revU];linarith [ht.2],by dsimp [revU];linarith [ht.1]⟩,rfl⟩
 choose fArc hf_inj hf0 hf1 hf_range hf_ioo using fun d : {d : PDart G // d.1.1 < d.1.2} => hd_arc d.1 d.2
 let vtxPairs := ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2)
 let nonIncPairs := ((Finset.univ : Finset (Fin n × {d : PDart G // d.1.1 < d.1.2})).filter
  fun p => p.1 ≠ p.2.1.1.1 ∧ p.1 ≠ p.2.1.1.2)
 have hnonInc_pos : ∀ p ∈ nonIncPairs,∃ ρ : ℝ,0 < ρ ∧ ∀ t : unitInterval,ρ < eNorm (fArc p.2 t - pos p.1) := by
  intro ⟨u,d⟩ hm
  obtain ⟨_,h1,h2⟩ := Finset.mem_filter.mp hm
  have hcomp : IsCompact (Set.range (fArc d)) := isCompact_range (fArc d).continuous
  have hnot : pos u ∉ Set.range (fArc d) := by
   rintro ⟨t,ht⟩
   by_cases h0 : (t : ℝ) = 0
   · have : t = 0 := by ext;exact h0
     rw [this,hf0] at ht;exact h1 (hpos_inj ht.symm)
   · by_cases h1' : (t : ℝ) = 1
     · have : t = 1 := by ext;exact h1'
       rw [this,hf1] at ht;exact h2 (hpos_inj ht.symm)
     · obtain ⟨t',ht',hteq⟩ := hf_ioo d t ⟨lt_of_le_of_ne t.2.1 (Ne.symm h0),lt_of_le_of_ne t.2.2 h1'⟩
       exact harc_vtx _ t' ht' u (hteq.symm.trans ht)
  obtain ⟨ρ,hρ,hmin⟩ := exists_min_dist_compact hcomp isCompact_singleton
   ⟨fArc d 0,Set.mem_range_self _⟩ (Set.singleton_nonempty _)
   (Set.disjoint_singleton_right.mpr hnot)
  exact ⟨ρ / 2,by linarith,fun t => lt_of_lt_of_le (by linarith) (hmin _ (Set.mem_range_self t) _ (Set.mem_singleton _))⟩
 let r1 : ℝ := if h : vtxPairs.Nonempty then
  (vtxPairs.inf' h fun p => eNorm (pos p.1 - pos p.2)) / 3 else 1
 let r : ℝ := min r1 (if h : nonIncPairs.Nonempty then
  nonIncPairs.inf' h (fun p => if hm : p ∈ nonIncPairs then Classical.choose (hnonInc_pos p hm) else 1) else 1)
 have hr_pos : 0 < r := by
  apply lt_min
  · dsimp [r1];split_ifs with h
    · have : 0 < vtxPairs.inf' h fun p => eNorm (pos p.1 - pos p.2) :=
       (Finset.lt_inf'_iff h).mpr fun p hp => eNorm_pos_of_ne (fun he => (Finset.mem_filter.mp hp).2 (hpos_inj he))
      linarith
    · exact one_pos
  · split_ifs with h
    · rw [Finset.lt_inf'_iff];intro p hp;rw [dif_pos hp];exact (Classical.choose_spec (hnonInc_pos p hp)).1
    · exact one_pos
 have hball_disj : ∀ u v : Fin n,u ≠ v → 2 * r < eNorm (pos u - pos v) := by
  intro u v huv
  have hm : (u,v) ∈ vtxPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _,huv⟩
  have hne : vtxPairs.Nonempty := ⟨(u,v),hm⟩
  have hle : r ≤ r1 := min_le_left _ _
  have hinf : vtxPairs.inf' hne (fun p => eNorm (pos p.1 - pos p.2)) ≤ eNorm (pos u - pos v) :=
   Finset.inf'_le _ hm
  have hr1_eq : r1 = (vtxPairs.inf' hne fun p => eNorm (pos p.1 - pos p.2)) / 3 := dif_pos hne
  have hpos_inf : 0 < vtxPairs.inf' hne (fun p => eNorm (pos p.1 - pos p.2)) :=
   (Finset.lt_inf'_iff hne).mpr fun p hp => eNorm_pos_of_ne (fun he => (Finset.mem_filter.mp hp).2 (hpos_inj he))
  linarith
 have hnoninc_far : ∀ (u : Fin n) (d : {d : PDart G // d.1.1 < d.1.2}),
  u ≠ d.1.1.1 → u ≠ d.1.1.2 → ∀ t : unitInterval,r < eNorm (fArc d t - pos u) := by
  intro u d h1 h2 t
  have hm : (u,d) ∈ nonIncPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1,h2⟩
  have hne : nonIncPairs.Nonempty := ⟨(u,d),hm⟩
  have hle : r ≤ Classical.choose (hnonInc_pos (u,d) hm) := by
   refine (min_le_right _ _).trans ?_
   rw [dif_pos hne]
   have hinf := Finset.inf'_le (s := nonIncPairs)
    (f := fun p => if hm' : p ∈ nonIncPairs then Classical.choose (hnonInc_pos p hm') else 1) hm
   dsimp only at hinf
   rw [dif_pos hm] at hinf
   exact hinf
  exact lt_of_le_of_lt hle ((Classical.choose_spec (hnonInc_pos (u,d) hm)).2 t)
 have hexit : ∀ d : {d : PDart G // d.1.1 < d.1.2},
  ∃ tA tB : ℝ,0 < tA ∧ tA < tB ∧ tB < 1 ∧
   ∃ (htA : tA ∈ Set.Icc (0 : ℝ) 1) (htB : tB ∈ Set.Icc (0 : ℝ) 1),
    eNorm (fArc d ⟨tA,htA⟩ - pos d.1.1.1) = r ∧
    eNorm (fArc d ⟨tB,htB⟩ - pos d.1.1.2) = r ∧
    (∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1),tA ≤ t → t ≤ tB →
     ∀ u : Fin n,r ≤ eNorm (fArc d ⟨t,ht⟩ - pos u)) := by
  intro d
  obtain ⟨tA,tB,h0,h1,h2,htA,htB,hA,hB,hmid,_⟩ :=
   exit_enter_times (fArc d).continuous hr_pos (hf0 d) (hf1 d) (hball_disj _ _ d.1.2.ne)
  refine ⟨tA,tB,h0,h1,h2,htA,htB,hA,hB,fun t ht hta htb u => ?_⟩
  by_cases hu1 : u = d.1.1.1
  · subst hu1;exact (hmid t ht hta htb).1
  · by_cases hu2 : u = d.1.1.2
    · subst hu2;exact (hmid t ht hta htb).2
    · exact (hnoninc_far u d hu1 hu2 ⟨t,ht⟩).le
 choose tA tB htA_pos htAB htB_lt htA_mem htB_mem hA_eq hB_eq hK_out using hexit
 let qA (d : {d : PDart G // d.1.1 < d.1.2}) : Pt := fArc d ⟨tA d,htA_mem d⟩
 let qB (d : {d : PDart G // d.1.1 < d.1.2}) : Pt := fArc d ⟨tB d,htB_mem d⟩
 let K (d : {d : PDart G // d.1.1 < d.1.2}) : Set Pt :=
  (fun t => fArc d (Set.projIcc (0 : ℝ) 1 (by norm_num) t)) '' Set.Icc (tA d) (tB d)
 have hK_comp : ∀ d,IsCompact (K d) := fun d => isCompact_Icc.image ((fArc d).continuous.comp continuous_projIcc)
 have hK_ne : ∀ d,(K d).Nonempty := fun d => ⟨qA d,tA d,⟨le_rfl,(htAB d).le⟩,by simp [qA,Set.projIcc_of_mem _ (htA_mem d)]⟩
 have hK_sub_ioo : ∀ d x,x ∈ K d → ∃ t : unitInterval,(t : ℝ) ∈ Set.Ioo 0 1 ∧ x = fArc d t := by
  intro d x ⟨t,ht,hx⟩
  have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (htA_pos d).le ht.1,le_trans ht.2 (htB_lt d).le⟩
  exact ⟨⟨t,ht01⟩,⟨lt_of_lt_of_le (htA_pos d) ht.1,lt_of_le_of_lt ht.2 (htB_lt d)⟩,
   by simpa [Set.projIcc_of_mem _ ht01] using hx.symm⟩
 have hK_disj_K : ∀ d1 d2 : {d : PDart G // d.1.1 < d.1.2},d1 ≠ d2 → Disjoint (K d1) (K d2) := by
  intro d1 d2 hne
  refine Set.disjoint_left.mpr fun x h1 h2 => ?_
  obtain ⟨t1,ht1,rfl⟩ := hK_sub_ioo d1 x h1
  obtain ⟨t2,ht2,heq⟩ := hK_sub_ioo d2 _ h2
  obtain ⟨s1,hs1,hfe1⟩ := hf_ioo d1 t1 ht1
  obtain ⟨s2,hs2,hfe2⟩ := hf_ioo d2 t2 ht2
  have he_ne : (⟨s(d1.1.1.1,d1.1.1.2),d1.1.2⟩ : G.edgeSet) ≠ ⟨s(d2.1.1.1,d2.1.1.2),d2.1.2⟩ := by
   intro h;apply hne
   have := congrArg Subtype.val h
   rcases Sym2.eq_iff.mp this with ⟨a,b⟩ | ⟨a,b⟩
   · exact Subtype.ext (Subtype.ext (Prod.ext a b))
   · exfalso;have := d1.2;have := d2.2;omega
  exact harc_disj _ _ he_ne s1 s2 hs1 hs2 (hfe1.symm.trans (heq.trans hfe2))
 have hq_inj : ∀ d1 d2 : {d : PDart G // d.1.1 < d.1.2},d1 ≠ d2 →
  qA d1 ≠ qA d2 ∧ qA d1 ≠ qB d2 ∧ qB d1 ≠ qB d2 := by
  intro d1 d2 hne
  have hdisj := hK_disj_K d1 d2 hne
  have hA1 : qA d1 ∈ K d1 := ⟨tA d1,⟨le_rfl,(htAB d1).le⟩,by simp [qA,Set.projIcc_of_mem _ (htA_mem d1)]⟩
  have hB1 : qB d1 ∈ K d1 := ⟨tB d1,⟨(htAB d1).le,le_rfl⟩,by simp [qB,Set.projIcc_of_mem _ (htB_mem d1)]⟩
  have hA2 : qA d2 ∈ K d2 := ⟨tA d2,⟨le_rfl,(htAB d2).le⟩,by simp [qA,Set.projIcc_of_mem _ (htA_mem d2)]⟩
  have hB2 : qB d2 ∈ K d2 := ⟨tB d2,⟨(htAB d2).le,le_rfl⟩,by simp [qB,Set.projIcc_of_mem _ (htB_mem d2)]⟩
  exact ⟨fun h => Set.disjoint_left.mp hdisj hA1 (h ▸ hA2),
   fun h => Set.disjoint_left.mp hdisj hA1 (h ▸ hB2),
   fun h => Set.disjoint_left.mp hdisj hB1 (h ▸ hB2)⟩
 have hqA_ne_qB : ∀ d,qA d ≠ qB d := fun d h => by
  have := hball_disj _ _ d.1.2.ne
  have h1 : eNorm (qA d - pos d.1.1.1) = r := hA_eq d
  have h2 : eNorm (qB d - pos d.1.1.2) = r := hB_eq d
  rw [h] at h1
  have := eNorm_add_le (pos d.1.1.1 - qB d) (qB d - pos d.1.1.2)
  rw [show (pos d.1.1.1 - qB d) + (qB d - pos d.1.1.2) = pos d.1.1.1 - pos d.1.1.2 by abel,
   eNorm_sub_comm (pos d.1.1.1) (qB d)] at this
  linarith
 have hrad_disj_K : ∀ (d1 d2 : {d : PDart G // d.1.1 < d.1.2}) (u : Fin n) (q : Pt),
  d1 ≠ d2 → eNorm (q - pos u) = r → q ∈ K d2 → Disjoint (K d1) (segment ℝ (pos u) q) := by
  intro d1 d2 u q hne hq hqK
  refine Set.disjoint_left.mpr fun x hxK hxseg => ?_
  obtain ⟨t,ht,hxt⟩ := hxK
  have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (htA_pos d1).le ht.1,le_trans ht.2 (htB_lt d1).le⟩
  have hx_ge : r ≤ eNorm (x - pos u) := by
   rw [← hxt];dsimp only;rw [Set.projIcc_of_mem _ ht01];exact hK_out d1 t ht01 ht.1 ht.2 u
  obtain ⟨a,b,ha,hb,hab,heq⟩ := hxseg
  have hxb : eNorm (x - pos u) = b * r := by
   rw [← heq,show a • pos u + b • q - pos u = b • (q - pos u) by ext<;>simp<;>rw [show a = 1 - b by linarith]<;>ring,
    eNorm_smul_nonneg hb,hq]
  have hb1 : b = 1 := by nlinarith
  have hx_q : x = q := by rw [← heq,hb1,show a = 0 by linarith];simp
  exact Set.disjoint_left.mp (hK_disj_K d1 d2 hne) ⟨t,ht,hxt⟩ (hx_q ▸ hqK)
 have hpair_gap : ∀ d1 d2 : {d : PDart G // d.1.1 < d.1.2},d1 ≠ d2 →
  ∃ δ : ℝ,0 < δ ∧
   (∀ x ∈ K d1,∀ y ∈ K d2,δ ≤ eNorm (x - y)) ∧
   (∀ x ∈ K d1,∀ y ∈ segment ℝ (pos d2.1.1.1) (qA d2),δ ≤ eNorm (x - y)) ∧
   (∀ x ∈ K d1,∀ y ∈ segment ℝ (pos d2.1.1.2) (qB d2),δ ≤ eNorm (x - y)) := by
  intro d1 d2 hne
  have hseg_comp : ∀ a b : Pt,IsCompact (segment ℝ a b) := fun a b => by
   have : segment ℝ a b = (fun t : ℝ => (1 - t) • a + t • b) '' Set.Icc 0 1 := by
    ext x;constructor
    · rintro ⟨u,v,hu,hv,huv,rfl⟩
      exact ⟨v,⟨hv,by linarith⟩,by dsimp only;rw [show 1 - v = u by linarith]⟩
    · rintro ⟨t,⟨h0,h1⟩,rfl⟩;exact ⟨1 - t,t,by linarith,h0,by ring,rfl⟩
   rw [this];exact isCompact_Icc.image (by fun_prop)
  have hA2 : qA d2 ∈ K d2 := ⟨tA d2,⟨le_rfl,(htAB d2).le⟩,by simp [qA,Set.projIcc_of_mem _ (htA_mem d2)]⟩
  have hB2 : qB d2 ∈ K d2 := ⟨tB d2,⟨(htAB d2).le,le_rfl⟩,by simp [qB,Set.projIcc_of_mem _ (htB_mem d2)]⟩
  obtain ⟨δ1,hδ1,h1⟩ := exists_min_dist_compact (hK_comp d1) (hK_comp d2) (hK_ne d1) (hK_ne d2) (hK_disj_K d1 d2 hne)
  obtain ⟨δ2,hδ2,h2⟩ := exists_min_dist_compact (hK_comp d1) (hseg_comp _ _) (hK_ne d1) ⟨_,left_mem_segment ℝ _ _⟩
   (hrad_disj_K d1 d2 _ _ hne (hA_eq d2) hA2)
  obtain ⟨δ3,hδ3,h3⟩ := exists_min_dist_compact (hK_comp d1) (hseg_comp _ _) (hK_ne d1) ⟨_,left_mem_segment ℝ _ _⟩
   (hrad_disj_K d1 d2 _ _ hne (hB_eq d2) hB2)
  exact ⟨min δ1 (min δ2 δ3),lt_min hδ1 (lt_min hδ2 hδ3),
   fun x hx y hy => (min_le_left _ _).trans (h1 x hx y hy),
   fun x hx y hy => ((min_le_right _ _).trans (min_le_left _ _)).trans (h2 x hx y hy),
   fun x hx y hy => ((min_le_right _ _).trans (min_le_right _ _)).trans (h3 x hx y hy)⟩
 let dPairs := (Finset.univ : Finset ({d : PDart G // d.1.1 < d.1.2} × {d : PDart G // d.1.1 < d.1.2})).filter fun p => p.1 ≠ p.2
 let δAll : ℝ := min (r / 4) (if h : dPairs.Nonempty then
  (dPairs.inf' h fun p => if hp : p.1 ≠ p.2 then Classical.choose (hpair_gap p.1 p.2 hp) else 1) / 3 else r / 4)
 have hδAll_pos : 0 < δAll := by
  apply lt_min (by linarith)
  split_ifs with h
  · have : 0 < dPairs.inf' h fun p => if hp : p.1 ≠ p.2 then Classical.choose (hpair_gap p.1 p.2 hp) else 1 :=
     (Finset.lt_inf'_iff h).mpr fun p hp => by
      have hne := (Finset.mem_filter.mp hp).2
      rw [dif_pos hne];exact (Classical.choose_spec (hpair_gap p.1 p.2 hne)).1
    linarith
  · linarith
 have hδ_lt_r : δAll < r / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
 have hδ_gap : ∀ d1 d2,d1 ≠ d2 →
  (∀ x ∈ K d1,∀ y ∈ K d2,3 * δAll ≤ eNorm (x - y)) ∧
  (∀ x ∈ K d1,∀ y ∈ segment ℝ (pos d2.1.1.1) (qA d2),3 * δAll ≤ eNorm (x - y)) ∧
  (∀ x ∈ K d1,∀ y ∈ segment ℝ (pos d2.1.1.2) (qB d2),3 * δAll ≤ eNorm (x - y)) := by
  intro d1 d2 hne
  have hm : (d1,d2) ∈ dPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩
  have hne' : dPairs.Nonempty := ⟨(d1,d2),hm⟩
  have hle : 3 * δAll ≤ Classical.choose (hpair_gap d1 d2 hne) := by
   have h1 : δAll ≤ (dPairs.inf' hne' fun p => if hp : p.1 ≠ p.2 then Classical.choose (hpair_gap p.1 p.2 hp) else 1) / 3 :=
    (min_le_right _ _).trans_eq (dif_pos hne')
   have h2 := Finset.inf'_le (s := dPairs)
    (f := fun p => if hp : p.1 ≠ p.2 then Classical.choose (hpair_gap p.1 p.2 hp) else 1) hm
   dsimp only at h2;rw [dif_pos hne] at h2;linarith
  obtain ⟨_,g1,g2,g3⟩ := Classical.choose_spec (hpair_gap d1 d2 hne)
  exact ⟨fun x hx y hy => hle.trans (g1 x hx y hy),
   fun x hx y hy => hle.trans (g2 x hx y hy),
   fun x hx y hy => hle.trans (g3 x hx y hy)⟩
 have hbuild_canon : ∀ d : {d : PDart G // d.1.1 < d.1.2},
  ∃ L : List Pt,IsSimplePath L ∧ 3 ≤ L.length ∧
   L.head? = some (pos d.1.1.1) ∧ L.getLast? = some (pos d.1.1.2) ∧
   (∃ h : 0 < (pathSegs L).length,
    segment ℝ (pathSegs L)[0].1 (pathSegs L)[0].2 ⊆ segment ℝ (pos d.1.1.1) (qA d) ∧
    r / 2 < eNorm ((pathSegs L)[0].2 - pos d.1.1.1)) ∧
   (∃ h : 0 < (pathSegs L).length,
    segment ℝ (pathSegs L)[(pathSegs L).length - 1].1 (pathSegs L)[(pathSegs L).length - 1].2 ⊆
     segment ℝ (qB d) (pos d.1.1.2) ∧
    r / 2 < eNorm ((pathSegs L)[(pathSegs L).length - 1].1 - pos d.1.1.2)) ∧
   (∀ i (hi : i < (pathSegs L).length),1 ≤ i → i + 1 < (pathSegs L).length →
    ∀ x,onSeg x (pathSegs L)[i].1 (pathSegs L)[i].2 →
     (∃ y ∈ K d,eNorm (x - y) < δAll) ∧ ∀ u : Fin n,r / 2 < eNorm (x - pos u)) := by
  intro d
  let g : ℝ → Pt := fun t => fArc d (Set.projIcc (0 : ℝ) 1 (by norm_num) t)
  have hcont : ContinuousOn g (Set.Icc (tA d) (tB d)) := ((fArc d).continuous.comp continuous_projIcc).continuousOn
  obtain ⟨sub,hsub_len,hsub_hd,hsub_tl,hsub_v,hsub_s⟩ := subdivide_curve (htAB d) hδAll_pos hcont
  have hgA : g (tA d) = qA d := by simp [g,qA,Set.projIcc_of_mem _ (htA_mem d)]
  have hgB : g (tB d) = qB d := by simp [g,qB,Set.projIcc_of_mem _ (htB_mem d)]
  rw [hgA] at hsub_hd;rw [hgB] at hsub_tl
  obtain ⟨M0,hM0,hM0_hd,hM0_tl,hM0_sub⟩ := shortcut_simple sub (qA d) (qB d) hsub_hd hsub_tl (hqA_ne_qB d)
  have hM0_prop : ∀ s ∈ pathSegs M0,∀ x,onSeg x s.1 s.2 →
   (∃ y ∈ K d,eNorm (x - y) < δAll) ∧ ∀ u : Fin n,r / 2 < eNorm (x - pos u) := by
   intro s hs x hx
   obtain ⟨s0,hs0,hinc⟩ := hM0_sub s hs
   obtain ⟨hstep,hnear⟩ := hsub_s s0 hs0
   obtain ⟨t,ht,hdt⟩ := hnear x (hinc hx)
   refine ⟨⟨g t,⟨t,ht,rfl⟩,hdt⟩,fun u => ?_⟩
   have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (htA_pos d).le ht.1,le_trans ht.2 (htB_lt d).le⟩
   have hge : r ≤ eNorm (g t - pos u) := by
    dsimp [g];rw [Set.projIcc_of_mem _ ht01];exact hK_out d t ht01 ht.1 ht.2 u
   have htri : eNorm (g t - pos u) ≤ eNorm (x - g t) + eNorm (x - pos u) := by
    have := eNorm_add_le (g t - x) (x - pos u)
    rw [show (g t - x) + (x - pos u) = g t - pos u by abel,eNorm_sub_comm (g t) x] at this;exact this
   linarith
  have hqA_far_B : r < eNorm (qA d - pos d.1.1.2) := by
   have htri := eNorm_add_le (pos d.1.1.2 - qA d) (qA d - pos d.1.1.1)
   rw [show (pos d.1.1.2 - qA d) + (qA d - pos d.1.1.1) = pos d.1.1.2 - pos d.1.1.1 by abel,
    eNorm_sub_comm (pos d.1.1.2) (qA d)] at htri
   linarith [hball_disj _ _ d.1.2.ne.symm,hA_eq d]
  obtain ⟨M1r,hM1r,hM1r_hd,hM1r_tl,hM1r_len,⟨hM1r_0,hM1r_sub0,hM1r_far0⟩,hM1r_rest⟩ :=
   attach_radial_head hr_pos (hB_eq d) hqA_far_B M0.reverse (isSimplePath_reverse hM0)
    (by rw [List.head?_reverse,hM0_tl]) (by rw [List.getLast?_reverse,hM0_hd])
    (fun s hs x hx => by
     rw [pathSegs_reverse,List.mem_map] at hs
     obtain ⟨t,ht,rfl⟩ := hs
     rw [List.mem_reverse] at ht
     exact (hM0_prop t ht x (by rwa [onSeg,segment_symm] at hx)).2 _)
  let M1 := M1r.reverse
  have hM1_simple : IsSimplePath M1 := isSimplePath_reverse hM1r
  have hM1_hd : M1.head? = some (qA d) := by rw [List.head?_reverse,hM1r_tl]
  have hM1_tl : M1.getLast? = some (pos d.1.1.2) := by rw [List.getLast?_reverse,hM1r_hd]
  have hM1_slen : (pathSegs M1).length = (pathSegs M1r).length := by
   simp [M1,pathSegs_reverse]
  have hM1_last : (pathSegs M1)[(pathSegs M1).length - 1]'(by rw [hM1_slen];omega) =
   ((pathSegs M1r)[0].2,(pathSegs M1r)[0].1) := by
   simp only [M1,pathSegs_reverse,List.getElem_map,List.getElem_reverse,List.length_map,
    List.length_reverse,Nat.sub_self];rfl
  have hM1_last_sub : segment ℝ (pathSegs M1)[(pathSegs M1).length - 1].1
   (pathSegs M1)[(pathSegs M1).length - 1].2 ⊆ segment ℝ (qB d) (pos d.1.1.2) := by
   rw [hM1_last,segment_symm,segment_symm ℝ (qB d)]
   exact hM1r_sub0
  have hM1_last_far : ∀ x,onSeg x (pathSegs M1)[(pathSegs M1).length - 1].1
   (pathSegs M1)[(pathSegs M1).length - 1].2 → r < eNorm (x - pos d.1.1.1) := by
   intro x hx
   have hxb : eNorm (x - pos d.1.1.2) ≤ r := by
    have hx' : onSeg x (pos d.1.1.2) (qB d) := by
     rw [onSeg,segment_symm];exact hM1_last_sub hx
    linarith [eNorm_dist_seg_le hx',hB_eq d]
   have htri := eNorm_add_le (pos d.1.1.1 - x) (x - pos d.1.1.2)
   rw [show (pos d.1.1.1 - x) + (x - pos d.1.1.2) = pos d.1.1.1 - pos d.1.1.2 by abel,
    eNorm_sub_comm (pos d.1.1.1) x] at htri
   linarith [hball_disj _ _ d.1.2.ne]
  have hM1_init_sub : ∀ i (hi : i < (pathSegs M1).length),i + 1 < (pathSegs M1).length →
   ∃ s0 ∈ pathSegs M0,segment ℝ (pathSegs M1)[i].1 (pathSegs M1)[i].2 ⊆ segment ℝ s0.1 s0.2 := by
   intro i hi hlt
   have hrev_idx : (pathSegs M1r).length - 1 - i < (pathSegs M1r).length := by omega
   have h1 : 1 ≤ (pathSegs M1r).length - 1 - i := by omega
   obtain ⟨s0,hs0,hinc⟩ := hM1r_rest _ hrev_idx h1
   rw [pathSegs_reverse,List.mem_map] at hs0
   obtain ⟨t,ht,rfl⟩ := hs0
   rw [List.mem_reverse] at ht
   refine ⟨t,ht,?_⟩
   simp only [M1,pathSegs_reverse,List.getElem_map,List.getElem_reverse]
   rw [segment_symm]
   simpa [segment_symm] using hinc
  obtain ⟨L,hL,hL_hd,hL_tl,hL_len,⟨hL_0,hL_sub0,hL_far0⟩,⟨hL_lpos,hL_last_eq⟩,hL_mid⟩ :=
   attach_radial_head_keep_last hr_pos (hA_eq d) (lt_trans (by linarith) (hball_disj _ _ d.1.2.ne.symm))
    M1 hM1_simple hM1_hd hM1_tl
    (fun s hs x hx => by
     rw [List.mem_iff_getElem] at hs;obtain ⟨i,hi,rfl⟩ := hs
     by_cases hlt : i + 1 < (pathSegs M1).length
     · obtain ⟨s0,hs0,hinc⟩ := hM1_init_sub i hi hlt
       exact (hM0_prop s0 hs0 x (hinc hx)).2 _
     · have heq : i = (pathSegs M1).length - 1 := by omega
       have hlast_eq : (pathSegs M1)[i] = (pathSegs M1)[(pathSegs M1).length - 1] := by congr 1
       rw [hlast_eq] at hx;linarith [hM1_last_far x hx])
    ⟨by rw [hM1_slen];omega,hM1_last_far⟩
  refine ⟨L,hL,hL_len,hL_hd,hL_tl,⟨hL_0,hL_sub0,hL_far0⟩,
   ⟨hL_lpos,by rw [hL_last_eq];exact hM1_last_sub,by rw [hL_last_eq,hM1_last];exact hM1r_far0⟩,?_⟩
  intro i hi hi1 hilt x hx
  obtain ⟨j,hj,hjl,hinc1⟩ := hL_mid i hi hi1 hilt
  obtain ⟨s0,hs0,hinc0⟩ := hM1_init_sub j hj hjl
  exact hM0_prop s0 hs0 x (hinc0 (hinc1 hx))
 choose Lc hLc_simp hLc_len hLc_hd hLc_tl hLc_f hLc_l hLc_mid using hbuild_canon
 let poly : PDart G → List Pt := fun d =>
  if h : d.1.1 < d.1.2 then Lc ⟨d,h⟩ else (Lc ⟨d.rev,lt_of_le_of_ne (le_of_not_gt h) d.2.ne.symm⟩).reverse
 let rayPt : PDart G → Pt := fun d =>
  if h : d.1.1 < d.1.2 then qA ⟨d,h⟩ else qB ⟨d.rev,lt_of_le_of_ne (le_of_not_gt h) d.2.ne.symm⟩
 have hPL : PLDrawing G := {
  pos := pos
  pos_inj := hpos_inj
  r := r
  r_pos := hr_pos
  ball_disj := hball_disj
  poly := poly
  rayPt := rayPt
  ray_norm := by
   intro d;dsimp [rayPt];split_ifs with h
   · exact hA_eq ⟨d,h⟩
   · exact hB_eq ⟨d.rev,lt_of_le_of_ne (le_of_not_gt h) d.2.ne.symm⟩
  ray_inj := by
   intro d1 d2 hsrc hne
   have hne_c : ∀ (c1 c2 : {d : PDart G // d.1.1 < d.1.2}),c1 ≠ c2 →
    qA c1 ≠ qA c2 ∧ qA c1 ≠ qB c2 ∧ qB c1 ≠ qB c2 := hq_inj
   dsimp [rayPt]
   by_cases h1 : d1.1.1 < d1.1.2<;>by_cases h2 : d2.1.1 < d2.1.2 <;>
    simp only [h1,h2,dite_true,dite_false]
   · exact (hne_c ⟨d1,h1⟩ ⟨d2,h2⟩ (fun h => hne (congrArg Subtype.val h))).1
   · by_cases he : d1 = d2.rev
     · subst he;exact hqA_ne_qB ⟨d2.rev,h1⟩
     · exact (hne_c ⟨d1,h1⟩ ⟨d2.rev,_⟩ (fun h => he (congrArg Subtype.val h))).2.1
   · by_cases he : d2 = d1.rev
     · subst he;exact (hqA_ne_qB ⟨d1.rev,h2⟩).symm
     · exact (hne_c ⟨d2,h2⟩ ⟨d1.rev,_⟩ (fun h => he (congrArg Subtype.val h))).2.1.symm
   · exact (hne_c ⟨d1.rev,_⟩ ⟨d2.rev,_⟩ (fun h => hne (by
      have := congrArg PDart.rev (congrArg Subtype.val h);simpa using this))).2.2
  poly_rev := by
   intro d;dsimp [poly]
   by_cases h : d.1.1 < d.1.2
   · have hr : ¬ (d.rev.1.1 < d.rev.1.2) := by change ¬ (d.1.2 < d.1.1);omega
     simp [h,hr]
   · have hr : d.rev.1.1 < d.rev.1.2 := by change d.1.2 < d.1.1;have := d.2.ne;omega
     simp [h,hr]
  poly_simple := by
   intro d;dsimp [poly];split_ifs with h
   · exact hLc_simp ⟨d,h⟩
   · exact isSimplePath_reverse (hLc_simp ⟨d.rev,_⟩)
  poly_head := by
   intro d;dsimp [poly];split_ifs with h
   · exact hLc_hd ⟨d,h⟩
   · rw [List.head?_reverse];exact hLc_tl ⟨d.rev,_⟩
  poly_last := by
   intro d;dsimp [poly];split_ifs with h
   · exact hLc_tl ⟨d,h⟩
   · rw [List.getLast?_reverse];exact hLc_hd ⟨d.rev,_⟩
  poly_len := by
   intro d;dsimp [poly];split_ifs with h
   · exact hLc_len ⟨d,h⟩
   · simpa using hLc_len ⟨d.rev,_⟩
  poly_first := by
   intro d;dsimp [poly,rayPt];split_ifs with h
   · obtain ⟨hl,hs,hf⟩ := hLc_f ⟨d,h⟩;exact ⟨hl,hs,hf.le⟩
   · obtain ⟨hl,hs,hf⟩ := hLc_l ⟨d.rev,_⟩
     refine ⟨by rw [pathSegs_reverse,List.length_map,List.length_reverse];exact hl,?_,?_⟩
     · simp only [pathSegs_reverse,List.getElem_map,List.getElem_reverse,Nat.sub_zero]
       rw [segment_symm,segment_symm ℝ (pos d.1.1)]
       exact hs
     · simp only [pathSegs_reverse,List.getElem_map,List.getElem_reverse,Nat.sub_zero]
       exact hf.le
  poly_mid_out := by
   intro d i hi hi1 hilt u x hx
   by_cases h : d.1.1 < d.1.2
   · simp only [poly,h,dite_true] at hi hilt hx
     exact (hLc_mid ⟨d,h⟩ i hi hi1 hilt x hx).2 u
   · have hr : d.rev.1.1 < d.rev.1.2 := lt_of_le_of_ne (le_of_not_gt h) d.2.ne.symm
     simp only [poly,h,dite_false,pathSegs_reverse,List.length_map,List.length_reverse] at hi hilt hx
     simp only [List.getElem_map,List.getElem_reverse] at hx
     have hx' : onSeg x (pathSegs (Lc ⟨d.rev,hr⟩))[(pathSegs (Lc ⟨d.rev,hr⟩)).length - 1 - i].1
      (pathSegs (Lc ⟨d.rev,hr⟩))[(pathSegs (Lc ⟨d.rev,hr⟩)).length - 1 - i].2 := by
      unfold onSeg at hx ⊢;rw [segment_symm];exact hx
     exact (hLc_mid ⟨d.rev,hr⟩ _ (by omega) (by omega) (by omega) x hx').2 u
  poly_disj := by
   intro d1 d2 hne hner x hx1 hx2
   have hrad_meet : ∀ (u1 u2 : Fin n) (q1 q2 : Pt),
    eNorm (q1 - pos u1) = r → eNorm (q2 - pos u2) = r → (u1 = u2 → q1 ≠ q2) →
    onSeg x (pos u1) q1 → onSeg x (pos u2) q2 → x = pos u1 ∧ u1 = u2 := by
    intro u1 u2 q1 q2 hq1 hq2 hqne hs1 hs2
    have h1 : eNorm (x - pos u1) ≤ r := hq1 ▸ eNorm_dist_seg_le hs1
    have h2 : eNorm (x - pos u2) ≤ r := hq2 ▸ eNorm_dist_seg_le hs2
    have hu : u1 = u2 := by
     by_contra hnu
     have htri := eNorm_add_le (pos u1 - x) (x - pos u2)
     rw [show (pos u1 - x) + (x - pos u2) = pos u1 - pos u2 by abel,
      eNorm_sub_comm (pos u1) x] at htri
     linarith [hball_disj u1 u2 hnu]
    subst hu
    obtain ⟨a1,b1,ha1,hb1,hab1,he1⟩ := hs1
    obtain ⟨a2,b2,ha2,hb2,hab2,he2⟩ := hs2
    have hsub1 : x - pos u1 = b1 • (q1 - pos u1) := by
     rw [← he1];ext<;>simp<;>rw [show a1 = 1 - b1 by linarith]<;>ring
    have hsub2 : x - pos u1 = b2 • (q2 - pos u1) := by
     rw [← he2];ext<;>simp<;>rw [show a2 = 1 - b2 by linarith]<;>ring
    have hb_eq : b1 = b2 := by
     have := congrArg eNorm (hsub1.symm.trans hsub2)
     rw [eNorm_smul_nonneg hb1,eNorm_smul_nonneg hb2,hq1,hq2] at this
     nlinarith
    by_cases hb0 : b1 = 0
    · rw [hb0,zero_smul] at hsub1
      exact ⟨sub_eq_zero.mp hsub1,rfl⟩
    · exfalso;apply hqne rfl
      have heq_sm : b1 • (q1 - pos u1) = b1 • (q2 - pos u1) := by
       rw [← hsub1,hb_eq,hsub2]
      have hdiff := congrArg (fun p : Pt => (b1⁻¹) • p) heq_sm
      simp [hb0] at hdiff
      exact hdiff
   have hdecomp : ∀ (d : PDart G) (p : Pt),p ∈ pathSet (poly d) →
    let c : {e : PDart G // e.1.1 < e.1.2} :=
     if h : d.1.1 < d.1.2 then ⟨d,h⟩ else ⟨d.rev,lt_of_le_of_ne (le_of_not_gt h) d.2.ne.symm⟩
    onSeg p (pos c.1.1.1) (qA c) ∨ onSeg p (pos c.1.1.2) (qB c) ∨
    (∃ y ∈ K c,eNorm (p - y) < δAll) := by
    intro d p hp c
    have hpc : p ∈ pathSet (Lc c) := by
     dsimp [poly] at hp;dsimp [c]
     split_ifs at hp ⊢ with h
     · exact hp
     · obtain ⟨s,hs,hps⟩ := Set.mem_iUnion₂.mp hp
       rw [pathSegs_reverse,List.mem_map] at hs
       obtain ⟨t,ht,rfl⟩ := hs;rw [List.mem_reverse] at ht
       exact Set.mem_biUnion ht (by rwa [segment_symm] at hps)
    obtain ⟨s,hs,hps⟩ := Set.mem_iUnion₂.mp hpc
    rw [List.mem_iff_getElem] at hs;obtain ⟨i,hi,rfl⟩ := hs
    by_cases h0 : i = 0
    · subst h0;obtain ⟨_,hsub,_⟩ := hLc_f c;exact Or.inl (hsub hps)
    · by_cases hl : i = (pathSegs (Lc c)).length - 1
      · subst hl
        obtain ⟨_,hsub,_⟩ := hLc_l c
        have hps' := hsub hps
        rw [segment_symm] at hps'
        exact Or.inr (Or.inl hps')
      · exact Or.inr (Or.inr (hLc_mid c i hi (by omega) (by omega) p hps).1)
   let c1 : {e : PDart G // e.1.1 < e.1.2} :=
    if h : d1.1.1 < d1.1.2 then ⟨d1,h⟩ else ⟨d1.rev,lt_of_le_of_ne (le_of_not_gt h) d1.2.ne.symm⟩
   let c2 : {e : PDart G // e.1.1 < e.1.2} :=
    if h : d2.1.1 < d2.1.2 then ⟨d2,h⟩ else ⟨d2.rev,lt_of_le_of_ne (le_of_not_gt h) d2.2.ne.symm⟩
   have hc_ne : c1 ≠ c2 := by
    intro heq;have hv := congrArg Subtype.val heq
    dsimp [c1,c2] at hv;split_ifs at hv
    · exact hne hv
    · exact hner hv
    · exact hner (by have := congrArg PDart.rev hv;simpa using this)
    · exact hne (PDart.rev_rev d1 ▸ PDart.rev_rev d2 ▸ congrArg PDart.rev hv)
   have hv1 : ∀ u,(u = c1.1.1.1 ∨ u = c1.1.1.2) → (u = d1.1.1 ∨ u = d1.1.2) := by
    intro u hu;dsimp [c1] at hu;split_ifs at hu
    · exact hu
    · exact hu.symm
   have hv2 : ∀ u,(u = c2.1.1.1 ∨ u = c2.1.1.2) → (u = d2.1.1 ∨ u = d2.1.2) := by
    intro u hu;dsimp [c2] at hu;split_ifs at hu
    · exact hu
    · exact hu.symm
   have hd1' : onSeg x (pos c1.1.1.1) (qA c1) ∨ onSeg x (pos c1.1.1.2) (qB c1) ∨
    (∃ y ∈ K c1,eNorm (x - y) < δAll) := hdecomp d1 x hx1
   have hd2' : onSeg x (pos c2.1.1.1) (qA c2) ∨ onSeg x (pos c2.1.1.2) (qB c2) ∨
    (∃ y ∈ K c2,eNorm (x - y) < δAll) := hdecomp d2 x hx2
   obtain ⟨gK,gA,gB⟩ := hδ_gap c1 c2 hc_ne
   obtain ⟨gK',gA',gB'⟩ := hδ_gap c2 c1 hc_ne.symm
   rcases hd1' with h1A | h1B | ⟨y1,hy1,hd1⟩ <;>
    rcases hd2' with h2A | h2B | ⟨y2,hy2,hd2⟩
   · obtain ⟨hx,hu⟩ := hrad_meet _ _ _ _ (hA_eq c1) (hA_eq c2) (fun _ => (hq_inj c1 c2 hc_ne).1) h1A h2A
     exact ⟨c1.1.1.1,hx,hv1 _ (Or.inl rfl),hv2 _ (Or.inl hu)⟩
   · obtain ⟨hx,hu⟩ := hrad_meet _ _ _ _ (hA_eq c1) (hB_eq c2) (fun _ => (hq_inj c1 c2 hc_ne).2.1) h1A h2B
     exact ⟨c1.1.1.1,hx,hv1 _ (Or.inl rfl),hv2 _ (Or.inr hu)⟩
   · exfalso;linarith [gA' y2 hy2 x h1A,eNorm_sub_comm y2 x]
   · obtain ⟨hx,hu⟩ := hrad_meet _ _ _ _ (hB_eq c1) (hA_eq c2) (fun _ => (hq_inj c2 c1 hc_ne.symm).2.1.symm) h1B h2A
     exact ⟨c1.1.1.2,hx,hv1 _ (Or.inr rfl),hv2 _ (Or.inl hu)⟩
   · obtain ⟨hx,hu⟩ := hrad_meet _ _ _ _ (hB_eq c1) (hB_eq c2) (fun _ => (hq_inj c1 c2 hc_ne).2.2) h1B h2B
     exact ⟨c1.1.1.2,hx,hv1 _ (Or.inr rfl),hv2 _ (Or.inr hu)⟩
   · exfalso;linarith [gB' y2 hy2 x h1B,eNorm_sub_comm y2 x]
   · exfalso;linarith [gA y1 hy1 x h2A,eNorm_sub_comm y1 x]
   · exfalso;linarith [gB y1 hy1 x h2B,eNorm_sub_comm y1 x]
   · exfalso
     have htri := eNorm_add_le (y1 - x) (x - y2)
     rw [show (y1 - x) + (x - y2) = y1 - y2 by abel,eNorm_sub_comm y1 x] at htri
     linarith [gK y1 hy1 y2 hy2]
  poly_avoid_vtx := by
   intro d u h1 h2 hx
   let c : {e : PDart G // e.1.1 < e.1.2} :=
    if h : d.1.1 < d.1.2 then ⟨d,h⟩ else ⟨d.rev,lt_of_le_of_ne (le_of_not_gt h) d.2.ne.symm⟩
   have hu1 : u ≠ c.1.1.1 := by dsimp [c];split_ifs<;>assumption
   have hu2 : u ≠ c.1.1.2 := by dsimp [c];split_ifs<;>assumption
   have hpc : pos u ∈ pathSet (Lc c) := by
    dsimp [poly] at hx;dsimp [c]
    split_ifs at hx ⊢ with h
    · exact hx
    · obtain ⟨s,hs,hps⟩ := Set.mem_iUnion₂.mp hx
      rw [pathSegs_reverse,List.mem_map] at hs
      obtain ⟨t,ht,rfl⟩ := hs;rw [List.mem_reverse] at ht
      exact Set.mem_biUnion ht (by rwa [segment_symm] at hps)
   obtain ⟨s,hs,hps⟩ := Set.mem_iUnion₂.mp hpc
   rw [List.mem_iff_getElem] at hs;obtain ⟨i,hi,rfl⟩ := hs
   by_cases h0 : i = 0
   · subst h0
     obtain ⟨_,hsub,_⟩ := hLc_f c
     have := eNorm_dist_seg_le (hsub hps)
     linarith [hA_eq c,hball_disj u c.1.1.1 hu1]
   · by_cases hl : i = (pathSegs (Lc c)).length - 1
     · subst hl
       obtain ⟨_,hsub,_⟩ := hLc_l c
       have hs' := hsub hps;rw [segment_symm] at hs'
       have := eNorm_dist_seg_le hs'
       linarith [hB_eq c,hball_disj u c.1.1.2 hu2]
     · have := (hLc_mid c i hi (by omega) (by omega) (pos u) hps).2 u
       rw [sub_self,eNorm_eq_sqrt] at this;simp at this;linarith
 }
 exact ⟨hPL⟩
end OPGUps.PL
namespace OPGUps.PL
open OPGUps.Geom SimpleGraph
open scoped Real
noncomputable def dartDir {n : ℕ} {G : SimpleGraph (Fin n)} (D : PLDrawing G) (d : PDart G) : ℂ :=
 unitC (D.rayPt d - D.pos d.1.1)
lemma norm_dartDir {n : ℕ} {G : SimpleGraph (Fin n)} (D : PLDrawing G) (d : PDart G) :
 ‖dartDir D d‖ = 1 := by
 apply norm_unitC
 intro h
 have := D.ray_norm d
 rw [h] at this;rw [eNorm_eq_sqrt] at this;simp at this;linarith [D.r_pos]
lemma dartDir_inj {n : ℕ} {G : SimpleGraph (Fin n)} (D : PLDrawing G)
 {d1 d2 : PDart G} (hsrc : d1.1.1 = d2.1.1) (hne : d1 ≠ d2) :
 dartDir D d1 ≠ dartDir D d2 := by
 intro heq
 apply D.ray_inj d1 d2 hsrc hne
 unfold dartDir unitC at heq
 rw [D.ray_norm d1,D.ray_norm d2] at heq
 have hr : ((D.r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast D.r_pos.ne'
 have ht := (div_left_inj' hr).mp heq
 rw [hsrc] at ht
 have : D.rayPt d1 - D.pos d2.1.1 = D.rayPt d2 - D.pos d2.1.1 := by
  rw [← fromC_toC (D.rayPt d1 - D.pos d2.1.1),← fromC_toC (D.rayPt d2 - D.pos d2.1.1),ht]
 exact sub_left_inj.mp this
noncomputable def nearPt {n : ℕ} {G : SimpleGraph (Fin n)} (D : PLDrawing G)
 (d : PDart G) (θ : ℝ) : Pt :=
 fromC (toC (D.pos d.1.1) + ((D.r / 4 : ℝ) : ℂ) * (dartDir D d * Complex.exp (↑θ * Complex.I)))
lemma seg_dist_pos {a b p : Pt} (h : ¬ onSeg p a b) :
 ∃ δ : ℝ,0 < δ ∧ ∀ x,onSeg x a b → δ ≤ eNorm (p - x) := by
 have hcomp : IsCompact (segment ℝ a b) := by
  have : segment ℝ a b = (fun t : ℝ => (1 - t) • a + t • b) '' Set.Icc 0 1 := by
   ext x;constructor
   · rintro ⟨u,v,hu,hv,huv,rfl⟩
     exact ⟨v,⟨hv,by linarith⟩,by dsimp only;rw [show 1 - v = u by linarith]⟩
   · rintro ⟨t,⟨h0,h1⟩,rfl⟩;exact ⟨1 - t,t,by linarith,h0,by ring,rfl⟩
  rw [this];exact isCompact_Icc.image (by fun_prop)
 exact exists_min_dist_compact isCompact_singleton hcomp (Set.singleton_nonempty p)
  ⟨a,left_mem_segment ℝ a b⟩ (Set.disjoint_singleton_left.mpr h) |>
  fun ⟨δ,hδ,hm⟩ => ⟨δ,hδ,fun x hx => hm p (Set.mem_singleton p) x hx⟩
noncomputable def sidePt (a b : Pt) (t ε : ℝ) : Pt :=
 let w : ℂ := unitC (b - a)
 fromC (toC a + (t : ℂ) * (toC b - toC a) + (ε : ℂ) * (-Complex.I * w))
lemma det2_sidePt_neg {a b : Pt} (hab : a ≠ b) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
 det2 (b - a) (sidePt a b t ε - a) < 0 := by
 have hpos : 0 < eNorm (b - a) := eNorm_pos_of_ne hab.symm
 rw [det2_eq_im_mul_conj,toC_sub,sidePt,toC_fromC]
 have hsub : (toC a + (t : ℂ) * (toC b - toC a) + (ε : ℂ) * (-Complex.I * unitC (b - a))) - toC a =
  (t : ℂ) * (toC b - toC a) + (ε : ℂ) * (-Complex.I * unitC (b - a)) := by ring
 rw [hsub,toC_sub,add_mul]
 have h1 : ((t : ℂ) * (toC b - toC a) * starRingEnd ℂ (toC b - toC a)).im = 0 := by
  rw [mul_assoc,Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_im]
 have h2 : ((ε : ℂ) * (-Complex.I * unitC (b - a)) * starRingEnd ℂ (toC b - toC a)).im =
  -ε * eNorm (b - a) := by
  unfold unitC
  have hmul : (toC b - toC a) * starRingEnd ℂ (toC b - toC a) = ((eNorm (b - a) : ℝ) : ℂ) ^ 2 := by
   rw [Complex.mul_conj];simp [eNorm,Complex.normSq_eq_norm_sq,toC_sub]
  have hrew : (ε : ℂ) * (-Complex.I * (toC (b - a) / (eNorm (b - a) : ℂ))) * starRingEnd ℂ (toC b - toC a) =
   (-Complex.I) * ((ε : ℂ) * (((eNorm (b - a) : ℝ) : ℂ) ^ 2 / (eNorm (b - a) : ℂ))) := by
   rw [toC_sub];ring_nf;rw [← hmul];ring
  have hene : ((eNorm (b - a) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [hrew,show ((eNorm (b - a) : ℝ) : ℂ) ^ 2 / (eNorm (b - a) : ℂ) = (eNorm (b - a) : ℂ) by field_simp]
  simp [Complex.mul_im]
 rw [Complex.add_im,h1,h2,zero_add]
 nlinarith
lemma not_onSeg_sidePt {a b : Pt} (hab : a ≠ b) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
 ¬ onSeg (sidePt a b t ε) a b := by
 rintro ⟨u,v,_,_,huv,heq⟩
 have hneg := det2_sidePt_neg hab t hε
 have hzero : det2 (b - a) (sidePt a b t ε - a) = 0 := by
  rw [← heq,show u • a + v • b - a = v • (b - a) by ext<;>simp<;>rw [show u = 1 - v by linarith]<;>ring]
  simp [det2];ring
 linarith
lemma eNorm_sidePt_sub {a b : Pt} (hab : a ≠ b) (t ε : ℝ) :
 eNorm (sidePt a b t ε - (a + t • (b - a))) = |ε| := by
 unfold eNorm
 rw [toC_sub,sidePt,toC_fromC,toC_add,toC_smul,toC_sub]
 have heq : (toC a + (t : ℂ) * (toC b - toC a) + (ε : ℂ) * (-Complex.I * unitC (b - a))) -
  (toC a + (t : ℂ) * (toC b - toC a)) = (ε : ℂ) * (-Complex.I * unitC (b - a)) := by ring
 rw [heq,norm_mul,norm_mul,Complex.norm_real,norm_neg,Complex.norm_I,one_mul,
  norm_unitC (sub_ne_zero.mpr hab.symm),mul_one,Real.norm_eq_abs]
lemma wind_const_along_strip {γ : List Pt} {lam : ℝ}
 (hlen : 2 ≤ γ.length)
 (hnh : ∀ s ∈ cycleSegs γ,(shear lam s.1).2 ≠ (shear lam s.2).2)
 {a b : Pt} (hab : a ≠ b) {t1 t2 : ℝ} (ht12 : t1 ≤ t2)
 (havoid : ∀ s ∈ cycleSegs γ,s ≠ (a,b) → s ≠ (b,a) →
  ∀ t ∈ Set.Icc t1 t2,¬ onSeg (a + t • (b - a)) s.1 s.2) :
 ∃ δ : ℝ,0 < δ ∧ ∀ ε : ℝ,0 < ε → ε < δ →
  wind (γ.map (shear lam)) (shear lam (sidePt a b t1 ε)) =
  wind (γ.map (shear lam)) (shear lam (sidePt a b t2 ε)) := by
 let base : Set Pt := (fun t : ℝ => a + t • (b - a)) '' Set.Icc t1 t2
 have hb_comp : IsCompact base := isCompact_Icc.image (by fun_prop)
 have hb_ne : base.Nonempty := ⟨a + t1 • (b - a),t1,⟨le_rfl,ht12⟩,rfl⟩
 have hseg_gap : ∀ s : {s // s ∈ cycleSegs γ},∃ d : ℝ,0 < d ∧
  (s.1 ≠ (a,b) → s.1 ≠ (b,a) → ∀ t ∈ Set.Icc t1 t2,∀ x,onSeg x s.1.1 s.1.2 →
   d ≤ eNorm ((a + t • (b - a)) - x)) := by
  intro ⟨s,hs⟩
  by_cases h1 : s = (a,b)
  · exact ⟨1,one_pos,fun h => (h h1).elim⟩
  · by_cases h2 : s = (b,a)
    · exact ⟨1,one_pos,fun _ h => (h h2).elim⟩
    · have hs_comp : IsCompact (segment ℝ s.1 s.2) := by
       have : segment ℝ s.1 s.2 = (fun t : ℝ => (1 - t) • s.1 + t • s.2) '' Set.Icc 0 1 := by
        ext x;constructor
        · rintro ⟨u,v,hu,hv,huv,rfl⟩
          exact ⟨v,⟨hv,by linarith⟩,by dsimp only;rw [show 1 - v = u by linarith]⟩
        · rintro ⟨t,⟨h0,h1'⟩,rfl⟩;exact ⟨1 - t,t,by linarith,h0,by ring,rfl⟩
       rw [this];exact isCompact_Icc.image (by fun_prop)
      have hdisj : Disjoint base (segment ℝ s.1 s.2) := Set.disjoint_left.mpr fun x ⟨t,ht,hx⟩ hxs => by
       dsimp only at hx;rw [← hx] at hxs
       exact havoid s hs h1 h2 t ht hxs
      obtain ⟨d,hd,hm⟩ := exists_min_dist_compact hb_comp hs_comp hb_ne ⟨s.1,left_mem_segment ℝ _ _⟩ hdisj
      exact ⟨d,hd,fun _ _ t ht y hy => hm _ ⟨t,ht,rfl⟩ y hy⟩
 choose df hdf_pos hdf using hseg_gap
 let S := (cycleSegs γ).attach.toFinset
 have hS_ne : S.Nonempty := by
  cases γ with
  | nil => simp at hlen
  | cons x xs =>
    cases xs with
    | nil => simp at hlen
    | cons y ys => exact ⟨⟨(x,y),by simp [cycleSegs,cycleSegs.go]⟩,List.mem_toFinset.mpr (List.mem_attach _ _)⟩
 let δ := S.inf' hS_ne df
 have hδ : 0 < δ := (Finset.lt_inf'_iff hS_ne).mpr fun s _ => hdf_pos s
 refine ⟨δ,hδ,fun ε hε hlt => ?_⟩
 apply wind_const_on_seg hlen hnh
 intro α h0 h1 s hs hon
 have hlin : (1 - α) • sidePt a b t1 ε + α • sidePt a b t2 ε =
  sidePt a b ((1 - α) * t1 + α * t2) ε := by
  rw [← fromC_toC ((1 - α) • sidePt a b t1 ε + α • sidePt a b t2 ε)]
  congr 1;simp [toC_add,toC_smul,sidePt];push_cast;ring
 rw [hlin] at hon
 by_cases h1' : s = (a,b)
 · subst h1';exact not_onSeg_sidePt hab _ hε hon
 · by_cases h2' : s = (b,a)
   · subst h2';rw [onSeg,segment_symm] at hon;exact not_onSeg_sidePt hab _ hε hon
   · have hle : δ ≤ df ⟨s,hs⟩ := Finset.inf'_le _ (List.mem_toFinset.mpr (List.mem_attach _ ⟨s,hs⟩))
     have ht_mem : (1 - α) * t1 + α * t2 ∈ Set.Icc t1 t2 := ⟨by nlinarith,by nlinarith⟩
     have hd_ge := hdf ⟨s,hs⟩ h1' h2' _ ht_mem _ hon
     have hd_lt : eNorm ((a + ((1 - α) * t1 + α * t2) • (b - a)) - sidePt a b ((1 - α) * t1 + α * t2) ε) = ε := by
      rw [eNorm_sub_comm,eNorm_sidePt_sub hab,abs_of_pos hε]
     linarith
lemma wind_around_corner {γ : List Pt} {lam : ℝ}
 (hlen : 2 ≤ γ.length)
 (hnh : ∀ s ∈ cycleSegs γ,(shear lam s.1).2 ≠ (shear lam s.2).2)
 {a p b : Pt} (ha : a ≠ p) (hb : b ≠ p)
 (hno_back : unitC (a - p) ≠ unitC (b - p))
 (hno_other : ∀ s ∈ cycleSegs γ,
  ¬ onSeg p s.1 s.2 ∨
  (∃ t : ℝ,0 ≤ t ∧ s.2 = p + t • (a - p) ∧ s.1 = p) ∨
  (∃ t : ℝ,0 ≤ t ∧ s.1 = p + t • (a - p) ∧ s.2 = p) ∨
  (∃ t : ℝ,0 ≤ t ∧ s.2 = p + t • (b - p) ∧ s.1 = p) ∨
  (∃ t : ℝ,0 ≤ t ∧ s.1 = p + t • (b - p) ∧ s.2 = p)) :
 let len1 := eNorm (p - a)
 let len2 := eNorm (b - p)
 ∃ ρ1 ρ2 : ℝ,0 < ρ1 ∧ ρ1 < len1 ∧ 0 < ρ2 ∧ ρ2 < len2 ∧
  ∃ δ : ℝ,0 < δ ∧ ∀ ε : ℝ,0 < ε → ε < δ →
   wind (γ.map (shear lam)) (shear lam (sidePt a p (1 - ρ1 / len1) ε)) =
   wind (γ.map (shear lam)) (shear lam (sidePt p b (ρ2 / len2) ε)) := by
 intro len1 len2
 have hl1 : 0 < len1 := eNorm_pos_of_ne ha.symm
 have hl2 : 0 < len2 := eNorm_pos_of_ne hb
 set uin : ℂ := unitC (a - p)
 set uout : ℂ := unitC (b - p)
 have huin : ‖uin‖ = 1 := norm_unitC (sub_ne_zero.mpr ha)
 have huout : ‖uout‖ = 1 := norm_unitC (sub_ne_zero.mpr hb)
 have hΔ_pos : 0 < ccwAngle uin uout := ccwAngle_pos _ _
 have hΔ_lt : ccwAngle uin uout < 2 * Real.pi := ccwAngle_lt_two_pi huin huout hno_back
 have hnoninc_d : ∀ s : {s // s ∈ cycleSegs γ},∃ d : ℝ,0 < d ∧
  (¬ onSeg p s.1.1 s.1.2 → ∀ x,onSeg x s.1.1 s.1.2 → d ≤ eNorm (p - x)) := by
  intro ⟨s,_⟩
  by_cases h : onSeg p s.1 s.2
  · exact ⟨1,one_pos,fun hn => (hn h).elim⟩
  · obtain ⟨d,hd,hm⟩ := seg_dist_pos h
    exact ⟨d,hd,fun _ => hm⟩
 choose df hdf_pos hdf using hnoninc_d
 let S := (cycleSegs γ).attach.toFinset
 have hS_ne : S.Nonempty := by
  cases γ with
  | nil => simp at hlen
  | cons x xs =>
    cases xs with
    | nil => simp at hlen
    | cons y ys => exact ⟨⟨(x,y),by simp [cycleSegs,cycleSegs.go]⟩,List.mem_toFinset.mpr (List.mem_attach _ _)⟩
 let ρ : ℝ := min (min (len1 / 2) (len2 / 2)) ((S.inf' hS_ne df) / 2)
 have hρ_pos : 0 < ρ := by
  apply lt_min (lt_min (by linarith) (by linarith))
  have := (Finset.lt_inf'_iff hS_ne).mpr fun s _ => hdf_pos s;linarith
 have hρ_avoid : ∀ s ∈ cycleSegs γ,¬ onSeg p s.1 s.2 → ∀ x,onSeg x s.1 s.2 → ρ < eNorm (x - p) := by
  intro s hs hn x hx
  have hle : S.inf' hS_ne df ≤ df ⟨s,hs⟩ := Finset.inf'_le _ (List.mem_toFinset.mpr (List.mem_attach _ ⟨s,hs⟩))
  have hd := hdf ⟨s,hs⟩ hn x hx
  rw [eNorm_sub_comm] at hd
  have hρ_le : ρ ≤ (S.inf' hS_ne df) / 2 := min_le_right _ _
  have hinf_pos : 0 < S.inf' hS_ne df := (Finset.lt_inf'_iff hS_ne).mpr fun s' _ => hdf_pos s'
  linarith
 set α : ℝ := min (Real.pi / 4) (ccwAngle uin uout / 3)
 have hα_pos : 0 < α := lt_min (by linarith [Real.pi_pos]) (by linarith)
 have hα_lt_half_pi : α < Real.pi / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos])
 have hα_lt_Δ : α < ccwAngle uin uout - α := by
  have := min_le_right (Real.pi / 4) (ccwAngle uin uout / 3);linarith
 set ρ1 := ρ * Real.cos α
 set ρ2 := ρ * Real.cos α
 set ε0 := ρ * Real.sin α
 have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith,hα_lt_half_pi⟩
 have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith)
 have hρ1_pos : 0 < ρ1 := mul_pos hρ_pos hcos_pos
 have hρ1_lt : ρ1 < len1 := by
  have h1 : Real.cos α ≤ 1 := Real.cos_le_one α
  have h2 : ρ ≤ len1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  nlinarith
 have hρ2_lt : ρ2 < len2 := by
  have h1 : Real.cos α ≤ 1 := Real.cos_le_one α
  have h2 : ρ ≤ len2 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  nlinarith
 have hrot : uin * Complex.exp (↑(ccwAngle uin uout) * Complex.I) = uout := by
  have hu0 : uin ≠ 0 := by intro h;simp [h] at huin
  have hnorm : ‖uout / uin‖ = 1 := by rw [norm_div,huout,huin,div_one]
  have harg_eq : Complex.exp (↑(ccwAngle uin uout) * Complex.I) = uout / uin := by
   have hbase : Complex.exp (↑(Complex.arg (uout / uin)) * Complex.I) = uout / uin := by
    have := Complex.norm_mul_exp_arg_mul_I (uout / uin)
    rwa [hnorm,Complex.ofReal_one,one_mul] at this
   unfold ccwAngle;dsimp only;split_ifs with ha0
   · exact hbase
   · rw [show ((Complex.arg (uout / uin) + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
      ↑(Complex.arg (uout / uin)) * Complex.I + 2 * Real.pi * Complex.I by push_cast;ring,
      Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one,hbase]
  rw [harg_eq,mul_div_cancel₀ _ hu0]
 have hunit_pa : unitC (p - a) = -uin := by
  show toC (p - a) / (eNorm (p - a) : ℂ) = -(toC (a - p) / (eNorm (a - p) : ℂ))
  rw [eNorm_sub_comm p a,show toC (p - a) = -toC (a - p) by rw [toC_sub,toC_sub];ring,neg_div]
 have heq_in : fromC (toC p + (ρ : ℂ) * (uin * Complex.exp (↑α * Complex.I))) =
  sidePt a p (1 - ρ1 / len1) ε0 := by
  congr 1
  simp only [sidePt,toC_fromC,Complex.exp_mul_I]
  have hlen_eq : eNorm (p - a) = eNorm (a - p) := eNorm_sub_comm p a
  have ht_eq : ((1 - ρ1 / len1 : ℝ) : ℂ) * (toC p - toC a) =
   (toC p - toC a) + (ρ1 : ℂ) * uin := by
   have hl : (len1 : ℂ) ≠ 0 := by exact_mod_cast hl1.ne'
   have hu_eq : uin = toC (a - p) / (len1 : ℂ) := by
    show unitC (a - p) = toC (a - p) / (eNorm (p - a) : ℂ)
    unfold unitC;rw [hlen_eq]
   rw [hu_eq,toC_sub];push_cast;field_simp;ring
  have : toC a + ((1 - ρ1 / len1 : ℝ) : ℂ) * (toC p - toC a) = toC p + (ρ1 : ℂ) * uin := by
   rw [ht_eq];ring
  rw [this,hunit_pa]
  dsimp [ρ1,ε0];push_cast;ring
 have heq_out : fromC (toC p + (ρ : ℂ) * (uin * Complex.exp (↑(ccwAngle uin uout - α) * Complex.I))) =
  sidePt p b (ρ2 / len2) ε0 := by
  congr 1
  have hsub : uin * Complex.exp (↑(ccwAngle uin uout - α) * Complex.I) =
   uout * Complex.exp (↑(-α) * Complex.I) := by
   conv_rhs => rw [← hrot]
   rw [mul_assoc,← Complex.exp_add];congr 2;push_cast;ring
  rw [hsub,Complex.exp_mul_I,Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg]
  have ht_eq : ((ρ2 / len2 : ℝ) : ℂ) * (toC b - toC p) = (ρ2 : ℂ) * uout := by
   have hl : (len2 : ℂ) ≠ 0 := by exact_mod_cast hl2.ne'
   have hu_eq : uout = toC (b - p) / (len2 : ℂ) := rfl
   rw [hu_eq,toC_sub];push_cast;field_simp
  rw [ht_eq];dsimp [ρ2,ε0,uout];push_cast;ring
 have hccw_self : ccwAngle uin uin = 2 * Real.pi := by
  have hu0 : uin ≠ 0 := by intro h;simp [h] at huin
  unfold ccwAngle;dsimp only;rw [div_self hu0,Complex.arg_one];simp
 refine ⟨ρ1,ρ2,hρ1_pos,hρ1_lt,hρ1_pos,hρ2_lt,ε0,mul_pos hρ_pos hsin_pos,fun ε hε hlt => ?_⟩
 have harc : wind (γ.map (shear lam)) (shear lam (sidePt a p (1 - ρ1 / len1) ε0)) =
  wind (γ.map (shear lam)) (shear lam (sidePt p b (ρ2 / len2) ε0)) := by
  rw [← heq_in,← heq_out]
  apply wind_const_on_circle_arc hlen hnh p ρ hρ_pos uin huin hα_lt_Δ.le
  intro t ht1 ht2 s hs hon
  set pt := fromC (toC p + (ρ : ℂ) * (uin * Complex.exp (↑t * Complex.I)))
  have hpt_norm : eNorm (pt - p) = ρ := by
   unfold eNorm;rw [toC_sub,toC_fromC,add_sub_cancel_left,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg hρ_pos.le,huin,Complex.norm_exp_ofReal_mul_I,one_mul,mul_one]
  rcases hno_other s hs with hnot | ⟨k,hk,hs2,hs1⟩ | ⟨k,hk,hs1,hs2⟩ | ⟨k,hk,hs2,hs1⟩ | ⟨k,hk,hs1,hs2⟩
  · linarith [hρ_avoid s hs hnot pt hon]
  · obtain ⟨x0,y0,hx0,hy0,hxy,heq⟩ := hon
    have hpt_ray : uin * Complex.exp (↑t * Complex.I) = ((y0 * k * eNorm (a - p) / ρ : ℝ) : ℂ) * uin := by
     have h := congrArg toC (show pt - p = (y0 * k) • (a - p) by
      rw [← heq,hs1,hs2];ext<;>simp<;>rw [show x0 = 1 - y0 by linarith]<;>ring)
     rw [toC_sub,toC_fromC,add_sub_cancel_left,toC_smul] at h
     have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ_pos.ne'
     have hn0 : (eNorm (a - p) : ℂ) ≠ 0 := by exact_mod_cast (eNorm_pos_of_ne ha).ne'
     have hlhs : uin * Complex.exp (↑t * Complex.I) = ((y0 * k : ℝ) : ℂ) * toC (a - p) / (ρ : ℂ) := by
      rw [eq_div_iff hρ0,mul_comm];exact h
     rw [hlhs];change _ = _ * (toC (a - p) / (eNorm (a - p) : ℂ));push_cast;field_simp
    exact exp_mul_not_ray huin huin (by linarith) (by rw [hccw_self];linarith [ccwAngle_pos uin uout])
     (y0 * k * eNorm (a - p) / ρ) (div_nonneg (mul_nonneg (mul_nonneg hy0 hk) (eNorm_pos_of_ne ha).le) hρ_pos.le) hpt_ray
  · obtain ⟨x0,y0,hx0,hy0,hxy,heq⟩ := hon
    have hpt_ray : uin * Complex.exp (↑t * Complex.I) = ((x0 * k * eNorm (a - p) / ρ : ℝ) : ℂ) * uin := by
     have h := congrArg toC (show pt - p = (x0 * k) • (a - p) by
      rw [← heq,hs1,hs2];ext<;>simp<;>rw [show y0 = 1 - x0 by linarith]<;>ring)
     rw [toC_sub,toC_fromC,add_sub_cancel_left,toC_smul] at h
     have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ_pos.ne'
     have hn0 : (eNorm (a - p) : ℂ) ≠ 0 := by exact_mod_cast (eNorm_pos_of_ne ha).ne'
     have hlhs : uin * Complex.exp (↑t * Complex.I) = ((x0 * k : ℝ) : ℂ) * toC (a - p) / (ρ : ℂ) := by
      rw [eq_div_iff hρ0,mul_comm];exact h
     rw [hlhs];change _ = _ * (toC (a - p) / (eNorm (a - p) : ℂ));push_cast;field_simp
    exact exp_mul_not_ray huin huin (by linarith) (by rw [hccw_self];linarith [ccwAngle_pos uin uout])
     (x0 * k * eNorm (a - p) / ρ) (div_nonneg (mul_nonneg (mul_nonneg hx0 hk) (eNorm_pos_of_ne ha).le) hρ_pos.le) hpt_ray
  · obtain ⟨x0,y0,hx0,hy0,hxy,heq⟩ := hon
    have hpt_ray : uin * Complex.exp (↑t * Complex.I) = ((y0 * k * eNorm (b - p) / ρ : ℝ) : ℂ) * uout := by
     have h := congrArg toC (show pt - p = (y0 * k) • (b - p) by
      rw [← heq,hs1,hs2];ext<;>simp<;>rw [show x0 = 1 - y0 by linarith]<;>ring)
     rw [toC_sub,toC_fromC,add_sub_cancel_left,toC_smul] at h
     have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ_pos.ne'
     have hn0 : (eNorm (b - p) : ℂ) ≠ 0 := by exact_mod_cast (eNorm_pos_of_ne hb).ne'
     have hlhs : uin * Complex.exp (↑t * Complex.I) = ((y0 * k : ℝ) : ℂ) * toC (b - p) / (ρ : ℂ) := by
      rw [eq_div_iff hρ0,mul_comm];exact h
     rw [hlhs];change _ = _ * (toC (b - p) / (eNorm (b - p) : ℂ));push_cast;field_simp
    exact exp_mul_not_ray huin huout (by linarith) (by linarith)
     (y0 * k * eNorm (b - p) / ρ) (div_nonneg (mul_nonneg (mul_nonneg hy0 hk) (eNorm_pos_of_ne hb).le) hρ_pos.le) hpt_ray
  · obtain ⟨x0,y0,hx0,hy0,hxy,heq⟩ := hon
    have hpt_ray : uin * Complex.exp (↑t * Complex.I) = ((x0 * k * eNorm (b - p) / ρ : ℝ) : ℂ) * uout := by
     have h := congrArg toC (show pt - p = (x0 * k) • (b - p) by
      rw [← heq,hs1,hs2];ext<;>simp<;>rw [show y0 = 1 - x0 by linarith]<;>ring)
     rw [toC_sub,toC_fromC,add_sub_cancel_left,toC_smul] at h
     have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ_pos.ne'
     have hn0 : (eNorm (b - p) : ℂ) ≠ 0 := by exact_mod_cast (eNorm_pos_of_ne hb).ne'
     have hlhs : uin * Complex.exp (↑t * Complex.I) = ((x0 * k : ℝ) : ℂ) * toC (b - p) / (ρ : ℂ) := by
      rw [eq_div_iff hρ0,mul_comm];exact h
     rw [hlhs];change _ = _ * (toC (b - p) / (eNorm (b - p) : ℂ));push_cast;field_simp
    exact exp_mul_not_ray huin huout (by linarith) (by linarith)
     (x0 * k * eNorm (b - p) / ρ) (div_nonneg (mul_nonneg (mul_nonneg hx0 hk) (eNorm_pos_of_ne hb).le) hρ_pos.le) hpt_ray
 have hvert : ∀ (u v : Pt) (huv : u ≠ v) (t0 : ℝ)
  (hnorm_hi : eNorm (sidePt u v t0 ε0 - p) ≤ ρ)
  (hnorm_base : eNorm ((u + t0 • (v - u)) - p) ≤ ρ)
  (hbase_ray : u = p ∨ v = p)
  (hside_avoid : ∀ s ∈ cycleSegs γ,onSeg p s.1 s.2 → ∀ r : ℝ,0 < r → r ≤ ε0 →
   ¬ onSeg (sidePt u v t0 r) s.1 s.2),
  wind (γ.map (shear lam)) (shear lam (sidePt u v t0 ε)) =
  wind (γ.map (shear lam)) (shear lam (sidePt u v t0 ε0)) := by
  intro u v huv t0 hnh1 hnb _ hsav
  apply wind_const_on_seg hlen hnh
  intro α h0 h1 s hs hon
  set r := (1 - α) * ε + α * ε0
  have hr_pos : 0 < r := by
   by_cases ha0 : α = 0
   · subst ha0;linarith
   · nlinarith [lt_of_le_of_ne h0 (Ne.symm ha0)]
  have hr_le : r ≤ ε0 := by nlinarith
  have hlin : (1 - α) • sidePt u v t0 ε + α • sidePt u v t0 ε0 = sidePt u v t0 r := by
   rw [← fromC_toC ((1 - α) • sidePt u v t0 ε + α • sidePt u v t0 ε0)]
   dsimp only [sidePt,r]
   congr 1;simp only [toC_add,toC_smul,toC_fromC];push_cast;ring
  rw [hlin] at hon
  by_cases hps : onSeg p s.1 s.2
  · exact hsav s hs hps r hr_pos hr_le hon
  · have hnorm_r : eNorm (sidePt u v t0 r - p) ≤ ρ := by
     have htri := eNorm_add_le (sidePt u v t0 r - (u + t0 • (v - u))) ((u + t0 • (v - u)) - p)
     have : (sidePt u v t0 r - (u + t0 • (v - u))) + ((u + t0 • (v - u)) - p) = sidePt u v t0 r - p := by abel
     rw [this,eNorm_sidePt_sub huv,abs_of_pos hr_pos] at htri
     have hconv : sidePt u v t0 r - p =
      (1 - r / ε0) • ((u + t0 • (v - u)) - p) + (r / ε0) • (sidePt u v t0 ε0 - p) := by
      rw [← fromC_toC (sidePt u v t0 r - p)]
      symm;rw [← fromC_toC ((1 - r / ε0) • _ + _)]
      congr 1;simp [toC_add,toC_sub,toC_smul,sidePt,toC_fromC]
      have hε0ne : (ε0 : ℂ) ≠ 0 := by exact_mod_cast (mul_pos hρ_pos hsin_pos).ne'
      push_cast;field_simp;ring
     have hrε : r / ε0 ≤ 1 := (div_le_one (mul_pos hρ_pos hsin_pos)).mpr hr_le
     have hrε0 : 0 ≤ r / ε0 := div_nonneg hr_pos.le (mul_pos hρ_pos hsin_pos).le
     rw [hconv]
     calc eNorm ((1 - r / ε0) • ((u + t0 • (v - u)) - p) + (r / ε0) • (sidePt u v t0 ε0 - p))
         ≤ (1 - r / ε0) * eNorm ((u + t0 • (v - u)) - p) + (r / ε0) * eNorm (sidePt u v t0 ε0 - p) :=
           (eNorm_add_le _ _).trans (by rw [eNorm_smul_nonneg (by linarith),eNorm_smul_nonneg hrε0])
       _ ≤ (1 - r / ε0) * ρ + (r / ε0) * ρ := by nlinarith
       _ = ρ := by ring
    linarith [hρ_avoid s hs hps _ hon]
 have h1_side : ∀ r0 : ℝ,0 < r0 → r0 ≤ ε0 →
  ∀ s ∈ cycleSegs γ,onSeg p s.1 s.2 → ¬ onSeg (sidePt a p (1 - ρ1 / len1) r0) s.1 s.2 := by
  intro r0 hr0 hle s hs _ hon
  have hdet_ray_a : ∀ (x : Pt) (k : ℝ),x = p + k • (a - p) → det2 (p - a) (x - a) = 0 := by
   intro x k hx;rw [hx];simp [det2];ring
  have hvec : toC (sidePt a p (1 - ρ1 / len1) r0) - toC p =
   uin * ((ρ1 : ℂ) + (r0 : ℂ) * Complex.I) := by
   have hl : (len1 : ℂ) ≠ 0 := by exact_mod_cast hl1.ne'
   simp only [sidePt,toC_fromC,hunit_pa]
   have : toC a + ((1 - ρ1 / len1 : ℝ) : ℂ) * (toC p - toC a) - toC p = (ρ1 : ℂ) * uin := by
    unfold uin unitC;rw [← eNorm_sub_comm p a,toC_sub];dsimp [len1];push_cast;field_simp;ring
   calc toC a + ((1 - ρ1 / len1 : ℝ) : ℂ) * (toC p - toC a) + (r0 : ℂ) * (-Complex.I * -uin) - toC p
       = (toC a + ((1 - ρ1 / len1 : ℝ) : ℂ) * (toC p - toC a) - toC p) + (r0 : ℂ) * Complex.I * uin := by ring
     _ = (ρ1 : ℂ) * uin + (r0 : ℂ) * Complex.I * uin := by rw [this]
     _ = uin * ((ρ1 : ℂ) + (r0 : ℂ) * Complex.I) := by ring
  have harg_b : ∀ k : ℝ,0 ≤ k → sidePt a p (1 - ρ1 / len1) r0 = p + k • (b - p) → False := by
   intro k hk heq
   set z : ℂ := (ρ1 : ℂ) + (r0 : ℂ) * Complex.I
   have hz_ne : z ≠ 0 := fun h => by have := congrArg Complex.re h;simp [z] at this;linarith
   have hz_norm : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
   have hz_arg_pos : 0 < Complex.arg z := by
    have hnn : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.mpr (by simp [z];linarith)
    refine lt_of_le_of_ne hnn fun h0 => ?_
    have hs := Complex.sin_arg z
    rw [← h0,Real.sin_zero,show z.im = r0 by simp [z]] at hs
    have : r0 = 0 := by have h := congrArg (· * ‖z‖) hs.symm;simp [hz_norm.ne'] at h;exact h
    linarith
   have hz_arg_le : Complex.arg z ≤ α := by
    have h1 : Complex.arg z < Real.pi / 2 :=
     (Complex.arg_lt_pi_div_two_iff (z := z)).mpr (Or.inl (by simp [z];exact hρ1_pos))
    have h2 : Real.tan (Complex.arg z) ≤ Real.tan α := by
     rw [Complex.tan_arg,show z.im = r0 by simp [z],show z.re = ρ1 by simp [z]]
     have htα : Real.tan α = ε0 / ρ1 := by
      dsimp [ε0,ρ1];rw [Real.tan_eq_sin_div_cos,mul_div_mul_left _ _ hρ_pos.ne']
     rw [htα];exact div_le_div_of_nonneg_right hle hρ1_pos.le
    exact (Real.strictMonoOn_tan.le_iff_le ⟨by linarith [Real.pi_pos],h1⟩ ⟨by linarith [Real.pi_pos],hα_lt_half_pi⟩).mp h2
   have hdiv : uin * Complex.exp (↑(Complex.arg z) * Complex.I) =
    ((k * eNorm (b - p) / ‖z‖ : ℝ) : ℂ) * uout := by
    have h := congrArg toC (sub_eq_of_eq_add' heq)
    rw [show toC (sidePt a p (1 - ρ1 / len1) r0 - p) = toC (sidePt a p (1 - ρ1 / len1) r0) - toC p from toC_sub _ _,
     hvec,toC_smul] at h
    have hzz : z = (‖z‖ : ℂ) * Complex.exp (↑(Complex.arg z) * Complex.I) :=
     (Complex.norm_mul_exp_arg_mul_I z).symm
    rw [hzz] at h
    have hzn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hz_norm.ne'
    have hn0 : (eNorm (b - p) : ℂ) ≠ 0 := by exact_mod_cast (eNorm_pos_of_ne hb).ne'
    have hlhs : uin * Complex.exp (↑(Complex.arg z) * Complex.I) = ((k : ℝ) : ℂ) * toC (b - p) / (‖z‖ : ℂ) := by
     rw [eq_div_iff hzn];linear_combination h
    rw [hlhs];change _ = _ * (toC (b - p) / (eNorm (b - p) : ℂ));push_cast;field_simp
   exact exp_mul_not_ray huin huout hz_arg_pos (by linarith) _ (div_nonneg (mul_nonneg hk (eNorm_pos_of_ne hb).le) hz_norm.le) hdiv
  rcases hno_other s hs with hnot | ⟨k,hk,hs2,hs1⟩ | ⟨k,hk,hs1,hs2⟩ | ⟨k,hk,hs2,hs1⟩ | ⟨k,hk,hs1,hs2⟩
  · exact absurd ‹onSeg p s.1 s.2› hnot
  · obtain ⟨x0,y0,hx0,hy0,hxy,heq⟩ := hon
    have hd := hdet_ray_a (sidePt a p (1 - ρ1 / len1) r0) (y0 * k) (by
     rw [← heq,hs1,hs2];ext<;>simp<;>rw [show x0 = 1 - y0 by linarith]<;>ring)
    linarith [det2_sidePt_neg ha (1 - ρ1 / len1) hr0]
  · obtain ⟨x0,y0,hx0,hy0,hxy,heq⟩ := hon
    have hd := hdet_ray_a (sidePt a p (1 - ρ1 / len1) r0) (x0 * k) (by
     rw [← heq,hs1,hs2];ext<;>simp<;>rw [show y0 = 1 - x0 by linarith]<;>ring)
    linarith [det2_sidePt_neg ha (1 - ρ1 / len1) hr0]
  · obtain ⟨x0,y0,hx0,hy0,hxy,heq⟩ := hon
    exact harg_b (y0 * k) (mul_nonneg hy0 hk) (by rw [← heq,hs1,hs2];ext<;>simp<;>rw [show x0 = 1 - y0 by linarith]<;>ring)
  · obtain ⟨x0,y0,hx0,hy0,hxy,heq⟩ := hon
    exact harg_b (x0 * k) (mul_nonneg hx0 hk) (by rw [← heq,hs1,hs2];ext<;>simp<;>rw [show y0 = 1 - x0 by linarith]<;>ring)
 have h2_side : ∀ r0 : ℝ,0 < r0 → r0 ≤ ε0 →
  ∀ s ∈ cycleSegs γ,onSeg p s.1 s.2 → ¬ onSeg (sidePt p b (ρ2 / len2) r0) s.1 s.2 := by
  intro r0 hr0 hle s hs _ hon
  have hdet_ray_b : ∀ (x : Pt) (k : ℝ),x = p + k • (b - p) → det2 (b - p) (x - p) = 0 := by
   intro x k hx;rw [hx];simp [det2];ring
  have hvec : toC (sidePt p b (ρ2 / len2) r0) - toC p =
   uout * ((ρ2 : ℂ) - (r0 : ℂ) * Complex.I) := by
   have hl : (len2 : ℂ) ≠ 0 := by exact_mod_cast hl2.ne'
   simp only [sidePt,toC_fromC]
   have : ((ρ2 / len2 : ℝ) : ℂ) * (toC b - toC p) = (ρ2 : ℂ) * uout := by
    unfold uout unitC;rw [toC_sub];dsimp [len2];push_cast;field_simp
   rw [this];ring
  have harg_a : ∀ k : ℝ,0 ≤ k → sidePt p b (ρ2 / len2) r0 = p + k • (a - p) → False := by
   intro k hk heq
   set z : ℂ := (ρ2 : ℂ) - (r0 : ℂ) * Complex.I
   have hz_ne : z ≠ 0 := fun h => by have := congrArg Complex.re h;simp [z] at this;linarith
   have hz_norm : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
   have hz_arg_neg : Complex.arg z < 0 :=
    Complex.arg_neg_iff.mpr (by simp [z];exact hr0)
   have hneg_arg_le : -Complex.arg z ≤ α := by
    have h1 : -(Real.pi / 2) < Complex.arg z :=
     (Complex.neg_pi_div_two_lt_arg_iff (z := z)).mpr (Or.inl (by simp [z];exact hρ1_pos))
    have h2 : Real.tan (-Complex.arg z) ≤ Real.tan α := by
     rw [Real.tan_neg,Complex.tan_arg,show z.im = -r0 by simp [z],show z.re = ρ2 by simp [z]]
     have htα : Real.tan α = ε0 / ρ2 := by
      dsimp [ε0,ρ2];rw [Real.tan_eq_sin_div_cos,mul_div_mul_left _ _ hρ_pos.ne']
     rw [htα,neg_div,neg_neg];exact div_le_div_of_nonneg_right hle hρ1_pos.le
    exact (Real.strictMonoOn_tan.le_iff_le ⟨by linarith,by linarith⟩ ⟨by linarith [Real.pi_pos],hα_lt_half_pi⟩).mp h2
   have hdiv : uin * Complex.exp (↑(ccwAngle uin uout + Complex.arg z) * Complex.I) =
    ((k * eNorm (a - p) / ‖z‖ : ℝ) : ℂ) * uin := by
    have h := congrArg toC (sub_eq_of_eq_add' heq)
    rw [show toC (sidePt p b (ρ2 / len2) r0 - p) = toC (sidePt p b (ρ2 / len2) r0) - toC p from toC_sub _ _,
     hvec,toC_smul] at h
    have hzz : z = (‖z‖ : ℂ) * Complex.exp (↑(Complex.arg z) * Complex.I) :=
     (Complex.norm_mul_exp_arg_mul_I z).symm
    have hlhs : uin * Complex.exp (↑(ccwAngle uin uout + Complex.arg z) * Complex.I) =
     uout * Complex.exp (↑(Complex.arg z) * Complex.I) := by
     rw [show ((ccwAngle uin uout + Complex.arg z : ℝ) : ℂ) * Complex.I =
      ↑(ccwAngle uin uout) * Complex.I + ↑(Complex.arg z) * Complex.I by push_cast;ring,
      Complex.exp_add,← mul_assoc,hrot]
    rw [hzz] at h;rw [hlhs]
    have hzn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hz_norm.ne'
    have hn0 : (eNorm (a - p) : ℂ) ≠ 0 := by exact_mod_cast (eNorm_pos_of_ne ha).ne'
    have hlhs2 : uout * Complex.exp (↑(Complex.arg z) * Complex.I) = ((k : ℝ) : ℂ) * toC (a - p) / (‖z‖ : ℂ) := by
     rw [eq_div_iff hzn];linear_combination h
    rw [hlhs2];change _ = _ * (toC (a - p) / (eNorm (a - p) : ℂ));push_cast;field_simp
   exact exp_mul_not_ray huin huin (by linarith) (by rw [hccw_self];linarith) _ (div_nonneg (mul_nonneg hk (eNorm_pos_of_ne ha).le) hz_norm.le) hdiv
  rcases hno_other s hs with hnot | ⟨k,hk,hs2,hs1⟩ | ⟨k,hk,hs1,hs2⟩ | ⟨k,hk,hs2,hs1⟩ | ⟨k,hk,hs1,hs2⟩
  · exact absurd ‹onSeg p s.1 s.2› hnot
  · obtain ⟨x0,y0,hx0,hy0,hxy,heq⟩ := hon
    exact harg_a (y0 * k) (mul_nonneg hy0 hk) (by rw [← heq,hs1,hs2];ext<;>simp<;>rw [show x0 = 1 - y0 by linarith]<;>ring)
  · obtain ⟨x0,y0,hx0,hy0,hxy,heq⟩ := hon
    exact harg_a (x0 * k) (mul_nonneg hx0 hk) (by rw [← heq,hs1,hs2];ext<;>simp<;>rw [show y0 = 1 - x0 by linarith]<;>ring)
  · obtain ⟨x0,y0,hx0,hy0,hxy,heq⟩ := hon
    have hd := hdet_ray_b (sidePt p b (ρ2 / len2) r0) (y0 * k) (by
     rw [← heq,hs1,hs2];ext<;>simp<;>rw [show x0 = 1 - y0 by linarith]<;>ring)
    linarith [det2_sidePt_neg hb.symm (ρ2 / len2) hr0]
  · obtain ⟨x0,y0,hx0,hy0,hxy,heq⟩ := hon
    have hd := hdet_ray_b (sidePt p b (ρ2 / len2) r0) (x0 * k) (by
     rw [← heq,hs1,hs2];ext<;>simp<;>rw [show y0 = 1 - x0 by linarith]<;>ring)
    linarith [det2_sidePt_neg hb.symm (ρ2 / len2) hr0]
 have hnorm_in : eNorm (sidePt a p (1 - ρ1 / len1) ε0 - p) ≤ ρ := by
  rw [← heq_in];unfold eNorm
  rw [toC_sub,toC_fromC,add_sub_cancel_left,norm_mul,norm_mul,
   Complex.norm_real,Real.norm_of_nonneg hρ_pos.le,huin,Complex.norm_exp_ofReal_mul_I,mul_one,mul_one]
 have hnorm_out : eNorm (sidePt p b (ρ2 / len2) ε0 - p) ≤ ρ := by
  rw [← heq_out];unfold eNorm
  rw [toC_sub,toC_fromC,add_sub_cancel_left,norm_mul,norm_mul,
   Complex.norm_real,Real.norm_of_nonneg hρ_pos.le,huin,Complex.norm_exp_ofReal_mul_I,mul_one,mul_one]
 have hb_in : eNorm ((a + (1 - ρ1 / len1) • (p - a)) - p) ≤ ρ := by
  have heq : (a + (1 - ρ1 / len1) • (p - a)) - p = (ρ1 / len1) • (a - p) := by
   ext<;>simp<;>ring
  rw [heq,eNorm_smul_nonneg (div_nonneg hρ1_pos.le hl1.le),eNorm_sub_comm a p,
   div_mul_cancel₀ _ hl1.ne']
  exact mul_le_of_le_one_right hρ_pos.le (Real.cos_le_one α)
 have hb_out : eNorm ((p + (ρ2 / len2) • (b - p)) - p) ≤ ρ := by
  rw [add_sub_cancel_left,eNorm_smul_nonneg (div_nonneg hρ1_pos.le hl2.le),
   div_mul_cancel₀ _ hl2.ne']
  exact mul_le_of_le_one_right hρ_pos.le (Real.cos_le_one α)
 exact (hvert a p ha (1 - ρ1 / len1) hnorm_in hb_in (Or.inr rfl) (fun s hs hps r hr hle => h1_side r hr hle s hs hps)).trans
  (harc.trans (hvert p b hb.symm (ρ2 / len2) hnorm_out hb_out (Or.inl rfl) (fun s hs hps r hr hle => h2_side r hr hle s hs hps)).symm)
end OPGUps.PL
namespace OPGUps.PL
open OPGUps.Geom SimpleGraph
open scoped Real Classical
lemma ccwAngle_dartDir_lt {n : ℕ} {G : SimpleGraph (Fin n)} (D : PLDrawing G)
 {d1 d2 : PDart G} (hsrc : d1.1.1 = d2.1.1) (hne : d1 ≠ d2) :
 ccwAngle (dartDir D d1) (dartDir D d2) < 2 * Real.pi :=
 ccwAngle_lt_two_pi (norm_dartDir D d1) (norm_dartDir D d2) (dartDir_inj D hsrc hne)
noncomputable def outDarts {n : ℕ} {G : SimpleGraph (Fin n)} (v : Fin n) : Finset (PDart G) :=
 Finset.univ.filter fun d => d.1.1 = v
noncomputable def rotNext {n : ℕ} {G : SimpleGraph (Fin n)} (D : PLDrawing G) (d : PDart G) : PDart G :=
 let others := (outDarts (G := G) d.1.1).erase d
 if h : others.Nonempty then
  Classical.choose (Finset.exists_min_image others
   (fun e => ccwAngle (dartDir D d) (dartDir D e)) h)
 else d
lemma rotNext_src {n : ℕ} {G : SimpleGraph (Fin n)} (D : PLDrawing G) (d : PDart G) :
 (rotNext D d).1.1 = d.1.1 := by
 unfold rotNext;dsimp only
 split_ifs with h
 · have hm := (Classical.choose_spec (Finset.exists_min_image ((outDarts (G := G) d.1.1).erase d)
    (fun e => ccwAngle (dartDir D d) (dartDir D e)) h)).1
   exact (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).2
 · rfl
lemma rotNext_no_between {n : ℕ} {G : SimpleGraph (Fin n)} (D : PLDrawing G) (d e : PDart G)
 (he_src : e.1.1 = d.1.1) (he_ne : e ≠ d) :
 ccwAngle (dartDir D d) (dartDir D (rotNext D d)) ≤ ccwAngle (dartDir D d) (dartDir D e) := by
 have hmem : e ∈ (outDarts (G := G) d.1.1).erase d :=
  Finset.mem_erase.mpr ⟨he_ne,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he_src⟩⟩
 unfold rotNext;dsimp only
 rw [dif_pos ⟨e,hmem⟩]
 exact (Classical.choose_spec (Finset.exists_min_image ((outDarts (G := G) d.1.1).erase d)
  (fun e' => ccwAngle (dartDir D d) (dartDir D e')) ⟨e,hmem⟩)).2 e hmem
lemma rotNext_ne_of_deg_gt_one {n : ℕ} {G : SimpleGraph (Fin n)} (D : PLDrawing G) (d e : PDart G)
 (he_src : e.1.1 = d.1.1) (he_ne : e ≠ d) : rotNext D d ≠ d := by
 have hmem : e ∈ (outDarts (G := G) d.1.1).erase d :=
  Finset.mem_erase.mpr ⟨he_ne,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he_src⟩⟩
 unfold rotNext;dsimp only
 rw [dif_pos ⟨e,hmem⟩]
 exact (Finset.mem_erase.mp (Classical.choose_spec (Finset.exists_min_image ((outDarts (G := G) d.1.1).erase d)
  (fun e' => ccwAngle (dartDir D d) (dartDir D e')) ⟨e,hmem⟩)).1).1
private lemma ccwAngle_rot {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
 a * Complex.exp (↑(ccwAngle a b) * Complex.I) = b := by
 have ha0 : a ≠ 0 := by intro h;simp [h] at ha
 have hnorm : ‖b / a‖ = 1 := by rw [norm_div,hb,ha,div_one]
 have hbase : Complex.exp (↑(Complex.arg (b / a)) * Complex.I) = b / a := by
  have := Complex.norm_mul_exp_arg_mul_I (b / a)
  rwa [hnorm,Complex.ofReal_one,one_mul] at this
 have hexp : Complex.exp (↑(ccwAngle a b) * Complex.I) = b / a := by
  unfold ccwAngle;dsimp only;split_ifs
  · exact hbase
  · rw [show ((Complex.arg (b / a) + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
     ↑(Complex.arg (b / a)) * Complex.I + 2 * Real.pi * Complex.I by push_cast;ring,
     Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one,hbase]
 rw [hexp,mul_div_cancel₀ _ ha0]
private lemma ccwAngle_self {a : ℂ} (ha : ‖a‖ = 1) : ccwAngle a a = 2 * Real.pi := by
 have ha0 : a ≠ 0 := by intro h;simp [h] at ha
 unfold ccwAngle;dsimp only;rw [div_self ha0,Complex.arg_one];simp
private lemma dart_eq_of_ccwAngle_eq {n : ℕ} {G : SimpleGraph (Fin n)} (D : PLDrawing G)
 {d e1 e2 : PDart G} (h1 : e1.1.1 = d.1.1) (h2 : e2.1.1 = d.1.1)
 (heq : ccwAngle (dartDir D d) (dartDir D e1) = ccwAngle (dartDir D d) (dartDir D e2)) :
 e1 = e2 := by
 have h := congrArg (fun t : ℝ => dartDir D d * Complex.exp (↑t * Complex.I)) heq
 rw [ccwAngle_rot (norm_dartDir D d) (norm_dartDir D e1),
  ccwAngle_rot (norm_dartDir D d) (norm_dartDir D e2)] at h
 by_contra hne
 exact dartDir_inj D (h1.trans h2.symm) hne h
lemma ccwAngle_add {u w1 w2 : ℂ} (hu : ‖u‖ = 1) (hw1 : ‖w1‖ = 1) (hw2 : ‖w2‖ = 1)
 (hlt : ccwAngle u w1 < ccwAngle u w2) :
 ccwAngle u w1 + ccwAngle w1 w2 = ccwAngle u w2 := by
 set a1 := ccwAngle u w1
 set a2 := ccwAngle u w2
 have hp1 : 0 < a1 := ccwAngle_pos u w1
 have hp2 : a2 ≤ 2 * Real.pi := ccwAngle_le_two_pi u w2
 have hdiff_pos : 0 < a2 - a1 := by linarith
 have hdiff_lt : a2 - a1 < 2 * Real.pi := by linarith
 have hquot : w2 / w1 = Complex.exp (↑(a2 - a1) * Complex.I) := by
  have hw10 : w1 ≠ 0 := by intro h;simp [h] at hw1
  rw [div_eq_iff hw10,← ccwAngle_rot hu hw1,← ccwAngle_rot hu hw2,
   mul_comm (Complex.exp _),mul_assoc,← Complex.exp_add]
  congr 2;push_cast;ring
 have hccw : ccwAngle w1 w2 = a2 - a1 := by
  unfold ccwAngle;dsimp only;rw [hquot]
  by_cases hpi : a2 - a1 ≤ Real.pi
  · rw [arg_exp_mul_I_of_mem_Ioc (by linarith [Real.pi_pos]) hpi,if_pos hdiff_pos]
  · have h1 : Complex.exp (↑(a2 - a1) * Complex.I) = Complex.exp (↑((a2 - a1) - 2 * Real.pi) * Complex.I) := by
     rw [show (↑((a2 - a1) - 2 * Real.pi) : ℂ) * Complex.I = ↑(a2 - a1) * Complex.I - 2 * Real.pi * Complex.I by push_cast;ring,
      Complex.exp_sub,Complex.exp_two_pi_mul_I,div_one]
    rw [h1,arg_exp_mul_I_of_mem_Ioc (by linarith) (by linarith),if_neg (by linarith)];ring
 linarith
private lemma ccwAngle_compl {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) :
 ccwAngle a b + ccwAngle b a = 2 * Real.pi := by
 have hlt := ccwAngle_lt_two_pi ha hb hab
 have hs := ccwAngle_self ha
 have hadd := ccwAngle_add ha hb ha (by linarith)
 linarith
lemma rotNext_injective {n : ℕ} {G : SimpleGraph (Fin n)} (D : PLDrawing G) :
 Function.Injective (rotNext D) := by
 intro d1 d2 heq
 by_contra hne
 have hsrc : d1.1.1 = d2.1.1 := by rw [← rotNext_src D d1,heq,rotNext_src D d2]
 set r := rotNext D d1
 have hr_src : r.1.1 = d1.1.1 := rotNext_src D d1
 have hne1 : r ≠ d1 := rotNext_ne_of_deg_gt_one D d1 d2 hsrc.symm (Ne.symm hne)
 have hne2 : r ≠ d2 := heq ▸ rotNext_ne_of_deg_gt_one D d2 d1 hsrc hne
 have h1 := rotNext_no_between D d1 d2 hsrc.symm (Ne.symm hne)
 have h2 := rotNext_no_between D d2 d1 hsrc hne
 rw [← heq] at h2
 have hlt1 : ccwAngle (dartDir D d1) (dartDir D r) < ccwAngle (dartDir D d1) (dartDir D d2) :=
  lt_of_le_of_ne h1 (fun h => hne2 (dart_eq_of_ccwAngle_eq D hr_src hsrc.symm h))
 have hlt2 : ccwAngle (dartDir D d2) (dartDir D r) < ccwAngle (dartDir D d2) (dartDir D d1) :=
  lt_of_le_of_ne h2 (fun h => hne1 (dart_eq_of_ccwAngle_eq D (hr_src.trans hsrc) hsrc h))
 have hsum1 := ccwAngle_add (norm_dartDir D d1) (norm_dartDir D r) (norm_dartDir D d2) hlt1
 have hsum2 := ccwAngle_add (norm_dartDir D d2) (norm_dartDir D r) (norm_dartDir D d1) hlt2
 have c1 := ccwAngle_compl (norm_dartDir D d1) (norm_dartDir D r) (dartDir_inj D hr_src.symm hne1.symm)
 have c2 := ccwAngle_compl (norm_dartDir D d2) (norm_dartDir D r) (dartDir_inj D (hsrc.symm.trans hr_src.symm) hne2.symm)
 have c3 := ccwAngle_compl (norm_dartDir D d1) (norm_dartDir D d2) (dartDir_inj D hsrc hne)
 linarith [Real.pi_pos]
lemma rotNext_transitive {n : ℕ} {G : SimpleGraph (Fin n)} (D : PLDrawing G)
 (d1 d2 : PDart G) (hsrc : d1.1.1 = d2.1.1) :
 ∃ k : ℕ,(rotNext D)^[k] d1 = d2 := by
 by_cases h12 : d1 = d2
 · exact ⟨0,h12⟩
 suffices ∀ m : ℕ,∀ a : PDart G,a.1.1 = d2.1.1 → a ≠ d2 →
  ((outDarts (G := G) d2.1.1).filter fun e =>
   e ≠ a ∧ ccwAngle (dartDir D a) (dartDir D e) ≤ ccwAngle (dartDir D a) (dartDir D d2)).card ≤ m →
  ∃ k : ℕ,(rotNext D)^[k] a = d2 by
  exact this (outDarts (G := G) d2.1.1).card d1 hsrc h12 (Finset.card_filter_le _ _)
 intro m
 induction m with
 | zero =>
   intro a ha hne hcard
   exfalso
   have hm : d2 ∈ (outDarts (G := G) d2.1.1).filter fun e =>
    e ≠ a ∧ ccwAngle (dartDir D a) (dartDir D e) ≤ ccwAngle (dartDir D a) (dartDir D d2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,hne.symm,le_rfl⟩
   exact absurd (Finset.card_pos.mpr ⟨d2,hm⟩) (by omega)
 | succ m ih =>
   intro a ha hne hcard
   set b := rotNext D a
   by_cases hbd : b = d2
   · exact ⟨1,hbd⟩
   have hb_src : b.1.1 = d2.1.1 := (rotNext_src D a).trans ha
   have hb_ne_a : b ≠ a := rotNext_ne_of_deg_gt_one D a d2 ha.symm hne.symm
   have hle : ccwAngle (dartDir D a) (dartDir D b) ≤ ccwAngle (dartDir D a) (dartDir D d2) :=
    rotNext_no_between D a d2 ha.symm hne.symm
   have hlt : ccwAngle (dartDir D a) (dartDir D b) < ccwAngle (dartDir D a) (dartDir D d2) :=
    lt_of_le_of_ne hle (fun heq => hbd (dart_eq_of_ccwAngle_eq D (hb_src.trans ha.symm) ha.symm heq))
   set Sa := (outDarts (G := G) d2.1.1).filter fun e =>
    e ≠ a ∧ ccwAngle (dartDir D a) (dartDir D e) ≤ ccwAngle (dartDir D a) (dartDir D d2)
   set Sb := (outDarts (G := G) d2.1.1).filter fun e =>
    e ≠ b ∧ ccwAngle (dartDir D b) (dartDir D e) ≤ ccwAngle (dartDir D b) (dartDir D d2)
   have hsub : Sb ⊂ Sa := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro e he
      obtain ⟨he_out,he_neb,he_le⟩ := Finset.mem_filter.mp he
      have he_src : e.1.1 = d2.1.1 := (Finset.mem_filter.mp he_out).2
      have he_nea : e ≠ a := by
       intro hea;rw [hea] at he_le
       have hadd1 := ccwAngle_add (norm_dartDir D a) (norm_dartDir D b) (norm_dartDir D d2) hlt
       have hcompl := ccwAngle_compl (norm_dartDir D a) (norm_dartDir D b)
        (dartDir_inj D (ha.trans hb_src.symm) hb_ne_a.symm)
       have hlt_2pi := ccwAngle_lt_two_pi (norm_dartDir D a) (norm_dartDir D d2) (dartDir_inj D ha hne)
       linarith
      have hmin := rotNext_no_between D a e (he_src.trans ha.symm) he_nea
      have hlt_e : ccwAngle (dartDir D a) (dartDir D b) < ccwAngle (dartDir D a) (dartDir D e) :=
       lt_of_le_of_ne hmin (fun heq => he_neb (dart_eq_of_ccwAngle_eq D (hb_src.trans ha.symm) (he_src.trans ha.symm) heq).symm)
      have hadd1 := ccwAngle_add (norm_dartDir D a) (norm_dartDir D b) (norm_dartDir D d2) hlt
      have hadd2 := ccwAngle_add (norm_dartDir D a) (norm_dartDir D b) (norm_dartDir D e) hlt_e
      exact Finset.mem_filter.mpr ⟨he_out,he_nea,by linarith⟩
    · intro heq
      have hbm : b ∈ Sa := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb_src⟩,hb_ne_a,hle⟩
      rw [← heq] at hbm
      exact (Finset.mem_filter.mp hbm).2.1 rfl
   obtain ⟨k,hk⟩ := ih b hb_src hbd (Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card hsub) hcard))
   exact ⟨k + 1,by rw [Function.iterate_succ_apply];exact hk⟩
end OPGUps.PL
namespace OPGUps.PL
open OPGUps.Geom SimpleGraph
open scoped Real Classical
lemma pathSegs_append_head (L : List Pt) (hL : 2 ≤ L.length) (r : List Pt) (first : Pt)
 (hnext : match r with
  | [] => L.getLast (List.ne_nil_of_length_pos (by omega)) = first
  | y :: _ => L.getLast (List.ne_nil_of_length_pos (by omega)) = y) :
 cycleSegs.go first (L.head (List.ne_nil_of_length_pos (by omega))) (L.dropLast.tail ++ r) =
  pathSegs L ++ (match r with | [] => [] | y :: yr => cycleSegs.go first y yr) := by
 have aux : ∀ (cur : Pt) (xs : List Pt) (b : Pt) (r : List Pt),
  cycleSegs.go first cur (xs ++ b :: r) =
  pathSegs (cur :: xs ++ [b]) ++ cycleSegs.go first b r := by
  intro cur xs b r
  induction xs generalizing cur with
  | nil => simp [cycleSegs.go,pathSegs]
  | cons x xr ih =>
    simp only [List.cons_append,cycleSegs.go,pathSegs]
    rw [ih x]
    simp only [List.cons_append]
 have aux_nil : ∀ (cur : Pt) (xs : List Pt),
  cycleSegs.go first cur xs = pathSegs (cur :: xs ++ [first]) := by
  intro cur xs
  induction xs generalizing cur with
  | nil => simp [cycleSegs.go,pathSegs]
  | cons x xr ih => simp [cycleSegs.go,pathSegs,ih x]
 have hdl_ne : L.dropLast ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_dropLast];omega)
 have hhd_eq : L.dropLast.head hdl_ne = L.head (List.ne_nil_of_length_pos (by omega)) := by
  rw [List.head_eq_getElem_zero,List.head_eq_getElem_zero,List.getElem_dropLast]
 have hL_eq : L.head (List.ne_nil_of_length_pos (by omega)) :: L.dropLast.tail ++
  [L.getLast (List.ne_nil_of_length_pos (by omega))] = L := by
  rw [← hhd_eq,List.cons_head_tail hdl_ne,List.dropLast_append_getLast]
 cases r with
 | nil =>
   simp only [List.append_nil] at hnext ⊢
   rw [aux_nil,← hnext,hL_eq]
 | cons y yr =>
   dsimp only at hnext ⊢
   rw [aux,← hnext,hL_eq]
theorem cycleSegs_flatMap_dropLast_eq (Ls : List (List Pt)) (hne : Ls ≠ [])
 (hlen : ∀ L ∈ Ls,2 ≤ L.length)
 (hchain : ∀ i (hi : i + 1 < Ls.length),
  Ls[i].getLast (List.ne_nil_of_length_pos (by have h := hlen Ls[i] (List.getElem_mem (by omega));omega)) =
  Ls[i + 1].head (List.ne_nil_of_length_pos (by have h := hlen Ls[i + 1] (List.getElem_mem hi);omega)))
 (hwrap : (Ls[Ls.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) one_pos)).getLast
  (List.ne_nil_of_length_pos (by have h := hlen (Ls[Ls.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) one_pos)) (List.getElem_mem _);omega)) =
  (Ls[0]'(List.length_pos_iff.mpr hne)).head
  (List.ne_nil_of_length_pos (by have h := hlen (Ls[0]'(List.length_pos_iff.mpr hne)) (List.getElem_mem _);omega))) :
 cycleSegs (Ls.flatMap List.dropLast) = Ls.flatMap pathSegs := by
 have hgo : ∀ (first : Pt) (Ms : List (List Pt)) (hMne : Ms ≠ []) (hml : ∀ L ∈ Ms,2 ≤ L.length),
  (∀ i (hi : i + 1 < Ms.length),
   Ms[i].getLast (List.ne_nil_of_length_pos (by have h := hml Ms[i] (List.getElem_mem (by omega));omega)) =
   Ms[i + 1].head (List.ne_nil_of_length_pos (by have h := hml Ms[i + 1] (List.getElem_mem hi);omega))) →
  ((Ms[Ms.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hMne) one_pos)).getLast
   (List.ne_nil_of_length_pos (by have h := hml (Ms[Ms.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hMne) one_pos)) (List.getElem_mem _);omega)) = first) →
  cycleSegs.go first
   ((Ms[0]'(List.length_pos_iff.mpr hMne)).head
    (List.ne_nil_of_length_pos (by have h := hml (Ms[0]'(List.length_pos_iff.mpr hMne)) (List.getElem_mem _);omega)))
   (Ms.flatMap List.dropLast).tail = Ms.flatMap pathSegs := by
  intro first Ms
  induction Ms with
  | nil => intro h;exact absurd rfl h
  | cons L Mr ih =>
    intro _ hml hmc hmw
    have hL : 2 ≤ L.length := hml L (List.mem_cons_self ..)
    have hdl_ne : L.dropLast ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_dropLast];omega)
    have htail : ((L :: Mr).flatMap List.dropLast).tail = L.dropLast.tail ++ Mr.flatMap List.dropLast := by
     simp only [List.flatMap_cons]
     cases h : L.dropLast with
     | nil => exact absurd h hdl_ne
     | cons a as => simp
    rw [htail]
    cases Mr with
    | nil =>
      simp only [List.flatMap_nil,List.append_nil,List.getElem_cons_zero]
      have hw : L.getLast (List.ne_nil_of_length_pos (by omega)) = first := by simpa using hmw
      simpa using pathSegs_append_head L hL [] first hw
    | cons M2 Mr2 =>
      have hM2 : 2 ≤ M2.length := hml M2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hM2dl_ne : M2.dropLast ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_dropLast];omega)
      have hM2hd : M2.dropLast.head hM2dl_ne = M2.head (List.ne_nil_of_length_pos (by omega)) := by
       rw [List.head_eq_getElem_zero,List.head_eq_getElem_zero,List.getElem_dropLast]
      have hr_eq : (M2 :: Mr2).flatMap List.dropLast =
       M2.head (List.ne_nil_of_length_pos (by omega)) :: ((M2 :: Mr2).flatMap List.dropLast).tail := by
       simp only [List.flatMap_cons]
       cases h : M2.dropLast with
       | nil => exact absurd h hM2dl_ne
       | cons a as =>
         have ha : a = M2.head (List.ne_nil_of_length_pos (by omega)) := by
          rw [← hM2hd];simp [h]
         simp [ha]
      have hch0 : L.getLast (List.ne_nil_of_length_pos (by omega)) = M2.head (List.ne_nil_of_length_pos (by omega)) :=
       hmc 0 (by simp)
      rw [hr_eq]
      have hstep := pathSegs_append_head L hL
       (M2.head (List.ne_nil_of_length_pos (by omega)) :: ((M2 :: Mr2).flatMap List.dropLast).tail)
       first hch0
      dsimp only [List.getElem_cons_zero] at ⊢
      rw [hstep]
      simp only [List.flatMap_cons]
      congr 1
      exact ih (List.cons_ne_nil _ _)
       (fun x hx => hml x (List.mem_cons_of_mem _ hx))
       (fun i hi => hmc (i + 1) (by simp at hi ⊢;omega))
       (by simpa using hmw)
 have hlen_pos : 0 < Ls.length := List.length_pos_iff.mpr hne
 have h0 : 2 ≤ (Ls[0]'hlen_pos).length := hlen _ (List.getElem_mem hlen_pos)
 have hdl0 : (Ls[0]'hlen_pos).dropLast ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_dropLast];omega)
 have hflat_ne : Ls.flatMap List.dropLast ≠ [] := by
  cases Ls with
  | nil => exact absurd rfl hne
  | cons a as =>
    simp only [List.flatMap_cons]
    intro h;exact hdl0 (List.append_eq_nil_iff.mp h).1
 have hhd_flat : (Ls.flatMap List.dropLast).head hflat_ne =
  (Ls[0]'hlen_pos).head (List.ne_nil_of_length_pos (by omega)) := by
  cases Ls with
  | nil => exact absurd rfl hne
  | cons a as =>
    simp only [List.flatMap_cons,List.getElem_cons_zero]
    dsimp only [List.getElem_cons_zero] at hdl0
    rw [List.head_append_of_ne_nil hdl0,List.head_eq_getElem_zero,List.head_eq_getElem_zero,
     List.getElem_dropLast]
 obtain ⟨x,xs,hfx⟩ := List.exists_cons_of_ne_nil hflat_ne
 have hhd_eq : x = (Ls[0]'hlen_pos).head (List.ne_nil_of_length_pos (by omega)) := by
  rw [← hhd_flat];simp [hfx]
 have hres := hgo _ Ls hne hlen hchain hwrap
 rw [hfx] at hres ⊢
 simpa [cycleSegs,hhd_eq] using hres
def cyclePoly {m : ℕ} {H : SimpleGraph (Fin m)} (D : PLDrawing H) (γD : List (PDart H)) : List Pt :=
 (γD.map D.poly).flatMap List.dropLast
lemma cycleSegs_cyclePoly {m : ℕ} {H : SimpleGraph (Fin m)} (D : PLDrawing H) (γD : List (PDart H))
 (hne : γD ≠ [])
 (hchain : ∀ i (hi : i + 1 < γD.length),γD[i + 1].1.1 = γD[i].1.2)
 (hwrap : (γD[γD.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) one_pos)).1.2 =
  (γD[0]'(List.length_pos_iff.mpr hne)).1.1) :
 cycleSegs (cyclePoly D γD) = γD.flatMap fun d => pathSegs (D.poly d) := by
 have h := cycleSegs_flatMap_dropLast_eq (γD.map D.poly) (by simpa using hne)
  (by intro L hL;rw [List.mem_map] at hL;obtain ⟨d,_,rfl⟩ := hL;have := D.poly_len d;omega)
  (by
   intro i hi;simp only [List.length_map] at hi
   simp only [List.getElem_map]
   have h1 : (D.poly γD[i]).getLast? = some (D.pos γD[i].1.2) := D.poly_last _
   have h2 : (D.poly γD[i + 1]).head? = some (D.pos γD[i + 1].1.1) := D.poly_head _
   have hne1 : D.poly γD[i] ≠ [] := List.ne_nil_of_length_pos (by have := D.poly_len γD[i];omega)
   have hne2 : D.poly γD[i + 1] ≠ [] := List.ne_nil_of_length_pos (by have := D.poly_len γD[i + 1];omega)
   rw [List.getLast?_eq_some_getLast hne1] at h1
   rw [List.head?_eq_some_head hne2] at h2
   rw [Option.some.inj h1,Option.some.inj h2,hchain i hi])
  (by
   have hpos : 0 < γD.length := List.length_pos_iff.mpr hne
   have hlast : γD.length - 1 < γD.length := Nat.sub_lt hpos one_pos
   simp only [List.length_map,List.getElem_map]
   have h1 : (D.poly (γD[γD.length - 1]'hlast)).getLast? = some (D.pos (γD[γD.length - 1]'hlast).1.2) := D.poly_last _
   have h2 : (D.poly (γD[0]'hpos)).head? = some (D.pos (γD[0]'hpos).1.1) := D.poly_head _
   have hne1 : D.poly (γD[γD.length - 1]'hlast) ≠ [] := List.ne_nil_of_length_pos (by have := D.poly_len (γD[γD.length - 1]'hlast);omega)
   have hne2 : D.poly (γD[0]'hpos) ≠ [] := List.ne_nil_of_length_pos (by have := D.poly_len (γD[0]'hpos);omega)
   rw [List.getLast?_eq_some_getLast hne1] at h1
   rw [List.head?_eq_some_head hne2] at h2
   rw [Option.some.inj h1,Option.some.inj h2,hwrap])
 simpa [cyclePoly,List.flatMap_map] using h
lemma nearPt_neg_eq_sidePt {m : ℕ} {H : SimpleGraph (Fin m)} (D : PLDrawing H) (d : PDart H)
 (θ : ℝ) :
 let h0 := (D.poly_first d).1
 let s0 := (pathSegs (D.poly d))[0]'h0
 let len0 := eNorm (s0.2 - s0.1)
 nearPt D d (-θ) = sidePt s0.1 s0.2 ((D.r / 4) * Real.cos θ / len0) ((D.r / 4) * Real.sin θ) := by
 intro h0 s0 len0
 obtain ⟨h0',hsub,hge⟩ := D.poly_first d
 have hs0_1 : s0.1 = D.pos d.1.1 := by
  dsimp only [s0]
  rw [pathSegs_getElem _ 0 h0]
  have hh := D.poly_head d
  rw [List.head?_eq_some_head (List.ne_nil_of_length_pos (by have := D.poly_len d;omega)),
   List.head_eq_getElem_zero] at hh
  exact Option.some.inj hh
 have hs0_mem : s0.2 ∈ segment ℝ (D.pos d.1.1) (D.rayPt d) := hsub (right_mem_segment ℝ _ _)
 obtain ⟨a,b,ha,hb,hab,heq⟩ := hs0_mem
 have hvec : s0.2 - s0.1 = b • (D.rayPt d - D.pos d.1.1) := by
  rw [hs0_1,← heq];ext<;>simp<;>rw [show a = 1 - b by linarith]<;>ring
 have hb_pos : 0 < b := by
  by_contra hle;have : b = 0 := le_antisymm (le_of_not_gt hle) hb
  rw [this,zero_smul] at hvec
  have : eNorm (s0.2 - D.pos d.1.1) = 0 := by rw [← hs0_1,hvec,eNorm_eq_sqrt];simp
  dsimp only [s0] at this;linarith [D.r_pos]
 have hlen0_eq : len0 = b * D.r := by
  dsimp [len0];rw [hvec,eNorm_smul_nonneg hb_pos.le,D.ray_norm d]
 have hunit_eq : unitC (s0.2 - s0.1) = dartDir D d := by
  unfold unitC dartDir
  rw [hvec,toC_smul,eNorm_smul_nonneg hb_pos.le]
  have hbc : (b : ℂ) ≠ 0 := by exact_mod_cast hb_pos.ne'
  push_cast;field_simp;rfl
 dsimp only [nearPt,sidePt]
 congr 1
 rw [hunit_eq,hs0_1,show toC s0.2 - toC (D.pos d.1.1) = toC (s0.2 - s0.1) by rw [hs0_1,toC_sub]]
 have hl0_pos : 0 < len0 := by rw [hlen0_eq];exact mul_pos hb_pos D.r_pos
 have hl0c : (len0 : ℂ) ≠ 0 := by exact_mod_cast hl0_pos.ne'
 have hdir : toC (s0.2 - s0.1) = (len0 : ℂ) * dartDir D d := by
  rw [← hunit_eq];unfold unitC;dsimp only [len0] at hl0c ⊢;field_simp
 rw [hdir]
 have hexp : Complex.exp (↑(-θ) * Complex.I) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I];simp [Complex.cos_neg,Complex.sin_neg];ring
 rw [hexp];push_cast;field_simp;ring
lemma nearPt_pos_eq_sidePt_last {m : ℕ} {H : SimpleGraph (Fin m)} (D : PLDrawing H) (d : PDart H)
 (θ : ℝ) :
 let hl : 0 < (pathSegs (D.poly d)).length := by rw [pathSegs_length];have := D.poly_len d;omega
 let sl := (pathSegs (D.poly d))[(pathSegs (D.poly d)).length - 1]'(Nat.sub_lt hl one_pos)
 let lenl := eNorm (sl.2 - sl.1)
 nearPt D d.rev θ = sidePt sl.1 sl.2 (1 - (D.r / 4) * Real.cos θ / lenl) ((D.r / 4) * Real.sin θ) := by
 intro hl sl lenl
 have hrev_seg : sl = ((pathSegs (D.poly d.rev))[0]'(D.poly_first d.rev).1).swap := by
  have hps := pathSegs_reverse (D.poly d)
  rw [← D.poly_rev d] at hps
  have hlen_rev : (pathSegs (D.poly d)).length = (pathSegs (D.poly d.rev)).length := by
   rw [hps];simp
  have h0 : (pathSegs (D.poly d.rev))[0]'(D.poly_first d.rev).1 =
   ((pathSegs (D.poly d)).reverse.map Prod.swap)[0]'(by rw [← hps];exact (D.poly_first d.rev).1) := by
   congr 1
  simp only [List.getElem_map,List.getElem_reverse] at h0
  have : sl = (pathSegs (D.poly d))[(pathSegs (D.poly d)).length - 1 - 0]'(by omega) := rfl
  rw [this,h0];simp
 obtain ⟨h0r,hsub,hge⟩ := D.poly_first d.rev
 have hs0_1 : (pathSegs (D.poly d.rev))[0].1 = D.pos d.1.2 := by
  rw [pathSegs_getElem _ 0 h0r]
  have hh := D.poly_head d.rev
  rw [List.head?_eq_some_head (List.ne_nil_of_length_pos (by have := D.poly_len d.rev;omega)),
   List.head_eq_getElem_zero] at hh
  exact Option.some.inj hh
 have hs0_mem : (pathSegs (D.poly d.rev))[0].2 ∈ segment ℝ (D.pos d.1.2) (D.rayPt d.rev) :=
  hsub (right_mem_segment ℝ _ _)
 obtain ⟨a,b,ha,hb,hab,heq⟩ := hs0_mem
 have hvec_r : (pathSegs (D.poly d.rev))[0].2 - (pathSegs (D.poly d.rev))[0].1 =
  b • (D.rayPt d.rev - D.pos d.1.2) := by
  rw [hs0_1,← heq];ext<;>simp<;>rw [show a = 1 - b by linarith]<;>ring
 have hb_pos : 0 < b := by
  by_contra hle;have : b = 0 := le_antisymm (le_of_not_gt hle) hb
  rw [this,zero_smul] at hvec_r
  have : eNorm ((pathSegs (D.poly d.rev))[0].2 - D.pos d.1.2) = 0 := by rw [← hs0_1,hvec_r,eNorm_eq_sqrt];simp
  change D.r / 2 ≤ eNorm ((pathSegs (D.poly d.rev))[0].2 - D.pos d.1.2) at hge
  linarith [D.r_pos]
 have hlenl_eq : lenl = b * D.r := by
  dsimp [lenl];rw [hrev_seg];simp only [Prod.fst_swap,Prod.snd_swap]
  rw [eNorm_sub_comm _ _,hvec_r,eNorm_smul_nonneg hb_pos.le]
  exact congrArg (b * ·) (D.ray_norm d.rev)
 have hunit_l : unitC (sl.2 - sl.1) = -dartDir D d.rev := by
  rw [hrev_seg];simp only [Prod.fst_swap,Prod.snd_swap]
  unfold unitC dartDir
  have hsub_eq : (pathSegs (D.poly d.rev))[0].1 - (pathSegs (D.poly d.rev))[0].2 =
   -(b • (D.rayPt d.rev - D.pos d.1.2)) := by rw [← hvec_r];abel
  rw [eNorm_sub_comm _ _,hvec_r,toC_sub,show toC (pathSegs (D.poly d.rev))[0].1 - toC (pathSegs (D.poly d.rev))[0].2 =
   -((b : ℂ) * toC (D.rayPt d.rev - D.pos d.1.2)) by
    rw [← toC_sub,hsub_eq,← toC_smul];apply Complex.ext<;>simp [toC],
   eNorm_smul_nonneg hb_pos.le]
  have hbc : (b : ℂ) ≠ 0 := by exact_mod_cast hb_pos.ne'
  change _ / _ = -(toC (D.rayPt d.rev - D.pos d.1.2) / (eNorm (D.rayPt d.rev - D.pos d.1.2) : ℂ))
  push_cast;field_simp
 have hsl2 : sl.2 = D.pos d.1.2 := by rw [hrev_seg];exact hs0_1
 dsimp only [nearPt,sidePt]
 congr 1
 have hl_pos : 0 < lenl := by rw [hlenl_eq];exact mul_pos hb_pos D.r_pos
 have hlc : (lenl : ℂ) ≠ 0 := by exact_mod_cast hl_pos.ne'
 have hdir : toC sl.2 - toC sl.1 = -(lenl : ℂ) * dartDir D d.rev := by
  rw [← toC_sub]
  have : toC (sl.2 - sl.1) = (lenl : ℂ) * unitC (sl.2 - sl.1) := by
   unfold unitC;dsimp only [lenl] at hlc ⊢;field_simp
  rw [this,hunit_l];ring
 have hpos_eq : toC sl.1 + ((1 - (D.r / 4) * Real.cos θ / lenl : ℝ) : ℂ) * (toC sl.2 - toC sl.1) =
  toC sl.2 + (((D.r / 4) * Real.cos θ : ℝ) : ℂ) * dartDir D d.rev := by
  rw [hdir];push_cast;field_simp;linear_combination -4 * hdir
 change toC (D.pos d.1.2) + ((D.r / 4 : ℝ) : ℂ) * (dartDir D d.rev * Complex.exp (↑θ * Complex.I)) = _
 rw [hpos_eq,hunit_l,hsl2,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin];push_cast;ring
lemma wind_const_along_strip_sub {γ : List Pt} {lam : ℝ}
 (hlen : 2 ≤ γ.length)
 (hnh : ∀ s ∈ cycleSegs γ,(shear lam s.1).2 ≠ (shear lam s.2).2)
 {a b : Pt} (hab : a ≠ b) {lo hi : ℝ} (hlh : lo ≤ hi)
 (havoid : ∀ s ∈ cycleSegs γ,s ≠ (a,b) → s ≠ (b,a) →
  ∀ t ∈ Set.Icc lo hi,¬ onSeg (a + t • (b - a)) s.1 s.2) :
 ∃ δ : ℝ,0 < δ ∧ ∀ ε : ℝ,0 < ε → ε < δ →
  ∀ t1 ∈ Set.Icc lo hi,∀ t2 ∈ Set.Icc lo hi,
   wind (γ.map (shear lam)) (shear lam (sidePt a b t1 ε)) =
   wind (γ.map (shear lam)) (shear lam (sidePt a b t2 ε)) := by
 let base : Set Pt := (fun t : ℝ => a + t • (b - a)) '' Set.Icc lo hi
 have hb_comp : IsCompact base := isCompact_Icc.image (by fun_prop)
 have hb_ne : base.Nonempty := ⟨a + lo • (b - a),lo,⟨le_rfl,hlh⟩,rfl⟩
 have hseg_d : ∀ s : {s // s ∈ cycleSegs γ},∃ d : ℝ,0 < d ∧
  (s.1 ≠ (a,b) → s.1 ≠ (b,a) → ∀ x ∈ base,∀ y,onSeg y s.1.1 s.1.2 → d ≤ eNorm (x - y)) := by
  intro ⟨s,hs⟩
  by_cases h1 : s = (a,b)
  · exact ⟨1,one_pos,fun hn => (hn h1).elim⟩
  · by_cases h2 : s = (b,a)
    · exact ⟨1,one_pos,fun _ hn => (hn h2).elim⟩
    · have hcomp : IsCompact (segment ℝ s.1 s.2) := by
       have : segment ℝ s.1 s.2 = (fun t : ℝ => (1 - t) • s.1 + t • s.2) '' Set.Icc 0 1 := by
        ext x;constructor
        · rintro ⟨u,v,hu,hv,huv,rfl⟩
          exact ⟨v,⟨hv,by linarith⟩,by dsimp only;rw [show 1 - v = u by linarith]⟩
        · rintro ⟨t,⟨h0,h1⟩,rfl⟩;exact ⟨1 - t,t,by linarith,h0,by ring,rfl⟩
       rw [this];exact isCompact_Icc.image (by fun_prop)
      have hdisj : Disjoint base (segment ℝ s.1 s.2) := by
       refine Set.disjoint_left.mpr ?_
       rintro x ⟨t,ht,rfl⟩ hxs
       exact havoid s hs h1 h2 t ht hxs
      obtain ⟨d,hd,hmin⟩ := exists_min_dist_compact hb_comp hcomp hb_ne ⟨s.1,left_mem_segment ℝ _ _⟩ hdisj
      exact ⟨d,hd,fun _ _ => hmin⟩
 choose df hdf_pos hdf using hseg_d
 let S := (cycleSegs γ).attach.toFinset
 have hS_ne : S.Nonempty := by
  cases γ with
  | nil => simp at hlen
  | cons x xs =>
    cases xs with
    | nil => simp at hlen
    | cons y ys => exact ⟨⟨(x,y),by simp [cycleSegs,cycleSegs.go]⟩,List.mem_toFinset.mpr (List.mem_attach _ _)⟩
 let δ := S.inf' hS_ne df
 have hδ : 0 < δ := (Finset.lt_inf'_iff hS_ne).mpr fun s _ => hdf_pos s
 refine ⟨δ,hδ,fun ε hε hlt t1 ht1 t2 ht2 => ?_⟩
 apply wind_const_on_seg hlen hnh
 intro α h0 h1 s hs hon
 set t := (1 - α) * t1 + α * t2
 have ht_mem : t ∈ Set.Icc lo hi :=
  ⟨by nlinarith [ht1.1,ht2.1],by nlinarith [ht1.2,ht2.2]⟩
 have hlin : (1 - α) • sidePt a b t1 ε + α • sidePt a b t2 ε = sidePt a b t ε := by
  rw [← fromC_toC ((1 - α) • sidePt a b t1 ε + α • sidePt a b t2 ε)]
  dsimp only [sidePt,t]
  congr 1;simp only [toC_add,toC_smul,toC_fromC];push_cast;ring
 rw [hlin] at hon
 by_cases h1' : s = (a,b)
 · subst h1';exact not_onSeg_sidePt hab t hε hon
 · by_cases h2' : s = (b,a)
   · subst h2';exact not_onSeg_sidePt hab t hε (by rwa [onSeg,segment_symm] at hon)
   · have hle : δ ≤ df ⟨s,hs⟩ := Finset.inf'_le _ (List.mem_toFinset.mpr (List.mem_attach _ ⟨s,hs⟩))
     have hd := hdf ⟨s,hs⟩ h1' h2' (a + t • (b - a)) ⟨t,ht_mem,rfl⟩ _ hon
     rw [eNorm_sub_comm,eNorm_sidePt_sub hab t ε,abs_of_pos hε] at hd
     linarith
lemma poly_interior_avoid {m : ℕ} {H : SimpleGraph (Fin m)} (D : PLDrawing H)
 (γD : List (PDart H)) (hne : γD ≠ [])
 (hchain : ∀ i (hi : i + 1 < γD.length),γD[i + 1].1.1 = γD[i].1.2)
 (hwrap : (γD[γD.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) one_pos)).1.2 =
  (γD[0]'(List.length_pos_iff.mpr hne)).1.1)
 (d : PDart H) {i : ℕ} (hi : i < (pathSegs (D.poly d)).length)
 {lo hi' : ℝ} (hlo : 0 < lo) (hhi : hi' < 1) :
 let ps := pathSegs (D.poly d)
 let si := ps[i]'hi
 ∀ s ∈ cycleSegs (cyclePoly D γD),s ≠ si → s ≠ si.swap →
  ∀ t ∈ Set.Icc lo hi',¬ onSeg (si.1 + t • (si.2 - si.1)) s.1 s.2 := by
 intro ps si s hs hns1 hns2 t ht hon
 set x := si.1 + t • (si.2 - si.1)
 have hx_si : onSeg x si.1 si.2 :=
  ⟨1 - t,t,by linarith [ht.2],by linarith [ht.1],by ring,by ext<;>simp [x]<;>ring⟩
 have hsi_ne : si.1 ≠ si.2 := (D.poly_simple d).2.1 i hi
 have hx_ne1 : x ≠ si.1 := by
  intro h;have : t • (si.2 - si.1) = 0 := by simpa [x] using h
  have ht0 : 0 < t := lt_of_lt_of_le hlo ht.1
  exact hsi_ne (sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_left ht0.ne')).symm
 have hx_ne2 : x ≠ si.2 := by
  intro h
  have : (1 - t) • (si.2 - si.1) = 0 := by
   have : si.2 - x = (1 - t) • (si.2 - si.1) := by ext<;>simp [x]<;>ring
   rw [← this,h,sub_self]
  have h1t : 0 < 1 - t := by linarith [ht.2]
  exact hsi_ne (sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_left h1t.ne')).symm
 have hx_not_ends : ∀ j (hj : j < ps.length),j ≠ i → ¬ onSeg x ps[j].1 ps[j].2 := by
  intro j hj hji hx_j
  rcases lt_or_gt_of_ne hji with hlt | hgt
  · have hres := (D.poly_simple d).2.2 j i hj hi hlt x hx_j hx_si
    have hlink : ps[j].2 = ps[i].1 := by
     dsimp only [ps];rw [pathSegs_getElem _ j hj,pathSegs_getElem _ i hi];simp [hres.1]
    exact hx_ne1 (hres.2.trans hlink)
  · have hres := (D.poly_simple d).2.2 i j hi hj hgt x hx_si hx_j
    exact hx_ne2 hres.2
 rw [cycleSegs_cyclePoly D γD hne hchain hwrap,List.mem_flatMap] at hs
 obtain ⟨e,_,hs_e⟩ := hs
 by_cases hed : e = d
 · subst hed
   rw [List.mem_iff_getElem] at hs_e;obtain ⟨j,hj,rfl⟩ := hs_e
   have hji : j ≠ i := fun h => hns1 (by simp [h,si,ps])
   exact hx_not_ends j hj hji hon
 · by_cases hedr : e = d.rev
   · subst hedr
     rw [show pathSegs (D.poly d.rev) = (pathSegs (D.poly d)).reverse.map Prod.swap by
      rw [D.poly_rev d,pathSegs_reverse],List.mem_map] at hs_e
     obtain ⟨u,hu,rfl⟩ := hs_e;rw [List.mem_reverse,List.mem_iff_getElem] at hu
     obtain ⟨j,hj,rfl⟩ := hu
     have hji : j ≠ i := fun h => hns2 (by simp [h,si,ps])
     exact hx_not_ends j hj hji (by rwa [onSeg,segment_symm] at hon)
   · have hx_d : x ∈ pathSet (D.poly d) := Set.mem_biUnion (List.getElem_mem hi) hx_si
     have hx_e : x ∈ pathSet (D.poly e) := Set.mem_biUnion hs_e hon
     obtain ⟨u,hxu,_,_⟩ := D.poly_disj d e (Ne.symm hed) (fun h => hedr (by rw [h,PDart.rev_rev])) x hx_d hx_e
     have hlen_p : 2 ≤ ps.length := by rw [show ps.length = (D.poly d).length - 1 from pathSegs_length _];have := D.poly_len d;omega
     by_cases hv1 : u = d.1.1
     · subst hv1
       have h0p : D.pos d.1.1 = ps[0].1 := by
        rw [pathSegs_getElem _ 0 (by omega)]
        have hh := D.poly_head d
        rw [List.head?_eq_some_head (List.ne_nil_of_length_pos (by have := D.poly_len d;omega)),List.head_eq_getElem_zero] at hh
        exact (Option.some.inj hh).symm
       by_cases hi0 : i = 0
       · subst hi0;exact hx_ne1 (hxu.trans h0p)
       · exact hx_not_ends 0 (by omega) (Ne.symm hi0) (by rw [hxu,h0p];exact left_mem_segment ℝ _ _)
     · by_cases hv2 : u = d.1.2
       · subst hv2
         have hpl : ps.length = (D.poly d).length - 1 := pathSegs_length _
         have hlp : D.pos d.1.2 = ps[ps.length - 1].2 := by
          dsimp only [ps]
          rw [pathSegs_getElem _ ((pathSegs (D.poly d)).length - 1) (by rw [pathSegs_length];have := D.poly_len d;omega)]
          have hh := D.poly_last d
          rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by have := D.poly_len d;omega)),List.getLast_eq_getElem] at hh
          rw [← Option.some.inj hh];congr 1;rw [pathSegs_length] at *;omega
         by_cases hil : i = ps.length - 1
         · subst hil;exact hx_ne2 (hxu.trans hlp)
         · exact hx_not_ends (ps.length - 1) (by omega) (Ne.symm hil) (by rw [hxu,hlp];exact right_mem_segment ℝ _ _)
       · exact D.poly_avoid_vtx d u hv1 hv2 (hxu ▸ hx_d)
lemma wind_along_dart {m : ℕ} {H : SimpleGraph (Fin m)} (D : PLDrawing H)
 (γD : List (PDart H)) (hne : γD ≠ [])
 (hchain : ∀ i (hi : i + 1 < γD.length),γD[i + 1].1.1 = γD[i].1.2)
 (hwrap : (γD[γD.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) one_pos)).1.2 =
  (γD[0]'(List.length_pos_iff.mpr hne)).1.1)
 {lam : ℝ} (hnh : ∀ s ∈ cycleSegs (cyclePoly D γD),(shear lam s.1).2 ≠ (shear lam s.2).2)
 (d : PDart H) :
 ∃ δ : ℝ,0 < δ ∧ ∀ θ : ℝ,0 < θ → θ < δ →
  wind ((cyclePoly D γD).map (shear lam)) (shear lam (nearPt D d (-θ))) =
  wind ((cyclePoly D γD).map (shear lam)) (shear lam (nearPt D d.rev θ)) := by
 set γ := cyclePoly D γD
 have hlen_γ : 2 ≤ γ.length := by
  cases γD with
  | nil => exact absurd rfl hne
  | cons a ar =>
    simp only [γ,cyclePoly,List.map_cons,List.flatMap_cons,List.length_append,List.length_dropLast]
    have := D.poly_len a;omega
 have hsegs_eq : cycleSegs γ = γD.flatMap fun e => pathSegs (D.poly e) :=
  cycleSegs_cyclePoly D γD hne hchain hwrap
 set ps := pathSegs (D.poly d)
 have hps_len : 2 ≤ ps.length := by rw [show ps.length = (D.poly d).length - 1 from pathSegs_length _];have := D.poly_len d;omega
 have hsimple := D.poly_simple d
 have hps_chain : ∀ i (hi : i + 1 < ps.length),ps[i].2 = ps[i + 1].1 := fun i hi => by
  dsimp only [ps] at hi ⊢;rw [pathSegs_getElem _ i (by omega),pathSegs_getElem _ (i + 1) hi]
 have hps_ne : ∀ i (hi : i < ps.length),ps[i].1 ≠ ps[i].2 := fun i hi => hsimple.2.1 i hi
 have hcorner : ∀ i (hi : i + 1 < ps.length),
  ∃ ρ1 ρ2 δ : ℝ,0 < ρ1 ∧ ρ1 < eNorm (ps[i].2 - ps[i].1) ∧
   0 < ρ2 ∧ ρ2 < eNorm (ps[i + 1].2 - ps[i + 1].1) ∧ 0 < δ ∧
   ∀ ε : ℝ,0 < ε → ε < δ →
    wind (γ.map (shear lam)) (shear lam (sidePt ps[i].1 ps[i].2 (1 - ρ1 / eNorm (ps[i].2 - ps[i].1)) ε)) =
    wind (γ.map (shear lam)) (shear lam (sidePt ps[i + 1].1 ps[i + 1].2 (ρ2 / eNorm (ps[i + 1].2 - ps[i + 1].1)) ε)) := by
  intro i hi
  set a := ps[i].1;set p := ps[i].2;set b := ps[i + 1].2
  have hpa : a ≠ p := hps_ne i (by omega)
  have hpb : b ≠ p := by dsimp [b,p];rw [hps_chain i hi];exact (hps_ne (i + 1) hi).symm
  have hno_back : unitC (a - p) ≠ unitC (b - p) := by
   intro heq
   have h1 : 0 < eNorm (a - p) := eNorm_pos_of_ne hpa
   have h2 : 0 < eNorm (b - p) := eNorm_pos_of_ne hpb
   have hscale : a - p = (eNorm (a - p) / eNorm (b - p)) • (b - p) := by
    have ht : toC (a - p) = toC ((eNorm (a - p) / eNorm (b - p)) • (b - p)) := by
     have := congrArg (fun z => (eNorm (a - p) : ℂ) * z) heq
     unfold unitC at this
     have h1c : (eNorm (a - p) : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
     have h2c : (eNorm (b - p) : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
     rw [toC_smul];push_cast;field_simp at this ⊢;linear_combination this
    exact (fromC_toC (a - p)).symm.trans ((congrArg fromC ht).trans (fromC_toC _))
   by_cases hle : eNorm (a - p) ≤ eNorm (b - p)
   · have hta : 0 ≤ eNorm (a - p) / eNorm (b - p) ∧ eNorm (a - p) / eNorm (b - p) ≤ 1 :=
      ⟨div_nonneg h1.le h2.le,(div_le_one h2).mpr hle⟩
     have ha_on : onSeg a ps[i + 1].1 ps[i + 1].2 := by
      rw [← hps_chain i hi]
      refine ⟨1 - eNorm (a - p) / eNorm (b - p),eNorm (a - p) / eNorm (b - p),by linarith,hta.1,by ring,?_⟩
      have : (1 - eNorm (a - p) / eNorm (b - p)) • p + (eNorm (a - p) / eNorm (b - p)) • b = p + (eNorm (a - p) / eNorm (b - p)) • (b - p) := by
       ext<;>simp<;>ring
      rw [this,← hscale];abel
     exact hpa (hsimple.2.2 i (i + 1) (by dsimp only [ps] at hi;omega) hi (by omega) a (left_mem_segment ℝ _ _) ha_on).2
   · have htb : 0 ≤ eNorm (b - p) / eNorm (a - p) ∧ eNorm (b - p) / eNorm (a - p) ≤ 1 :=
      ⟨div_nonneg h2.le h1.le,(div_le_one h1).mpr (le_of_not_ge hle)⟩
     have hb_on : onSeg b ps[i].1 ps[i].2 := by
      refine ⟨eNorm (b - p) / eNorm (a - p),1 - eNorm (b - p) / eNorm (a - p),htb.1,by linarith,by ring,?_⟩
      have : (eNorm (b - p) / eNorm (a - p)) • a + (1 - eNorm (b - p) / eNorm (a - p)) • p =
       p + (eNorm (b - p) / eNorm (a - p)) • (a - p) := by ext<;>simp<;>ring
      have hsm : (eNorm (b - p) / eNorm (a - p)) • (a - p) = b - p := by
       calc (eNorm (b - p) / eNorm (a - p)) • (a - p)
           = (eNorm (b - p) / eNorm (a - p)) • ((eNorm (a - p) / eNorm (b - p)) • (b - p)) := congrArg _ hscale
         _ = (eNorm (b - p) / eNorm (a - p) * (eNorm (a - p) / eNorm (b - p))) • (b - p) := smul_smul ..
         _ = b - p := by rw [div_mul_div_cancel₀ h1.ne',div_self h2.ne',one_smul]
      rw [this,hsm];abel
     exact hpb (hsimple.2.2 i (i + 1) (by dsimp only [ps] at hi;omega) hi (by omega) b hb_on (right_mem_segment ℝ _ _)).2
  have hno_other : ∀ s ∈ cycleSegs γ,
   ¬ onSeg p s.1 s.2 ∨
   (∃ t : ℝ,0 ≤ t ∧ s.2 = p + t • (a - p) ∧ s.1 = p) ∨
   (∃ t : ℝ,0 ≤ t ∧ s.1 = p + t • (a - p) ∧ s.2 = p) ∨
   (∃ t : ℝ,0 ≤ t ∧ s.2 = p + t • (b - p) ∧ s.1 = p) ∨
   (∃ t : ℝ,0 ≤ t ∧ s.1 = p + t • (b - p) ∧ s.2 = p) := by
   intro s hs
   rw [hsegs_eq,List.mem_flatMap] at hs
   obtain ⟨e,he,hs_e⟩ := hs
   by_cases hed : e = d
   · rw [hed] at hs_e
     rw [List.mem_iff_getElem] at hs_e;obtain ⟨j,hj,rfl⟩ := hs_e
     by_cases hji : j = i
     · subst hji;exact Or.inr (Or.inr (Or.inl ⟨1,zero_le_one,by ext<;>simp [a,p]<;>rfl,rfl⟩))
     · by_cases hji1 : j = i + 1
       · subst hji1;exact Or.inr (Or.inr (Or.inr (Or.inl ⟨1,zero_le_one,by ext<;>simp [b,p]<;>rfl,(hps_chain i hi).symm⟩)))
       · refine Or.inl fun hon => ?_
         have hi_lt : i < ps.length := Nat.lt_of_succ_lt hi
         rcases lt_or_gt_of_ne hji with hlt | hgt
         · have hres := hsimple.2.2 j i hj hi_lt hlt p hon (right_mem_segment ℝ _ _)
           have hlk : (pathSegs (D.poly d))[j].2 = a := by
            dsimp only [a,ps];rw [pathSegs_getElem _ j hj,pathSegs_getElem _ i hi_lt];simp [hres.1]
           exact hpa (hlk.symm.trans hres.2.symm)
         · have hres := hsimple.2.2 (i + 1) j hi hj (by omega) p (by rw [← hps_chain i hi];exact left_mem_segment ℝ _ _) hon
           have hlk : (pathSegs (D.poly d))[i + 1].2 = b := rfl
           exact hpb (hlk.symm.trans hres.2.symm)
   · by_cases hedr : e = d.rev
     · rw [hedr] at hs_e
       rw [show pathSegs (D.poly d.rev) = (pathSegs (D.poly d)).reverse.map Prod.swap by
        rw [D.poly_rev d,pathSegs_reverse],List.mem_map] at hs_e
       obtain ⟨t,ht,rfl⟩ := hs_e;rw [List.mem_reverse,List.mem_iff_getElem] at ht
       obtain ⟨j,hj,rfl⟩ := ht
       by_cases hji : j = i
       · subst hji;exact Or.inr (Or.inl ⟨1,zero_le_one,by ext<;>simp [a,p]<;>rfl,rfl⟩)
       · by_cases hji1 : j = i + 1
         · subst hji1;exact Or.inr (Or.inr (Or.inr (Or.inr ⟨1,zero_le_one,by ext<;>simp [b,p]<;>rfl,(hps_chain i hi).symm⟩)))
         · refine Or.inl fun hon => ?_
           rw [onSeg,segment_symm] at hon
           have hi_lt : i < ps.length := Nat.lt_of_succ_lt hi
           rcases lt_or_gt_of_ne hji with hlt | hgt
           · have hres := hsimple.2.2 j i hj hi_lt hlt p hon (right_mem_segment ℝ _ _)
             have hlk : (pathSegs (D.poly d))[j].2 = a := by
              dsimp only [a,ps];rw [pathSegs_getElem _ j hj,pathSegs_getElem _ i hi_lt];simp [hres.1]
             exact hpa (hlk.symm.trans hres.2.symm)
           · have hres := hsimple.2.2 (i + 1) j hi hj (by omega) p (by rw [← hps_chain i hi];exact left_mem_segment ℝ _ _) hon
             exact hpb hres.2.symm
     · refine Or.inl fun hon => ?_
       have hi_lt : i < ps.length := Nat.lt_of_succ_lt hi
       have hp_d : p ∈ pathSet (D.poly d) := Set.mem_biUnion (List.getElem_mem hi_lt) (right_mem_segment ℝ _ _)
       have hp_e : p ∈ pathSet (D.poly e) := Set.mem_biUnion hs_e hon
       obtain ⟨u,hpu,_,_⟩ := D.poly_disj d e (Ne.symm hed) (fun h => hedr (by rw [h,PDart.rev_rev])) p hp_d hp_e
       by_cases hv1 : u = d.1.1
       · subst hv1
         have h0p : D.pos d.1.1 = ps[0].1 := by
          dsimp only [ps]
          rw [pathSegs_getElem _ 0 (by dsimp only [ps] at hi;omega)]
          have hh := D.poly_head d
          rw [List.head?_eq_some_head (List.ne_nil_of_length_pos (by have := D.poly_len d;omega)),List.head_eq_getElem_zero] at hh
          exact (Option.some.inj hh).symm
         rcases i with _ | i'
         · exact hpa (h0p.symm.trans hpu.symm)
         · have hp0 : onSeg p ps[0].1 ps[0].2 := by rw [hpu,h0p];exact left_mem_segment ℝ _ _
           have h0_lt : 0 < (pathSegs (D.poly d)).length := by rw [pathSegs_length];have := D.poly_len d;omega
           have hres := hsimple.2.2 0 (i' + 1) h0_lt hi_lt (Nat.zero_lt_succ i') p hp0 (right_mem_segment ℝ _ _)
           have hi0 : i' = 0 := by omega
           have hlk : (pathSegs (D.poly d))[0].2 = a := by
            dsimp only [a,ps];rw [pathSegs_getElem _ 0 h0_lt,pathSegs_getElem _ (i' + 1) hi_lt];simp [hi0]
           exact hpa (hlk.symm.trans hres.2.symm)
       · by_cases hv2 : u = d.1.2
         · subst hv2
           have hpl : ps.length = (D.poly d).length - 1 := pathSegs_length _
           have hlp : D.pos d.1.2 = ps[ps.length - 1].2 := by
            dsimp only [ps]
            rw [pathSegs_getElem _ ((pathSegs (D.poly d)).length - 1) (by rw [pathSegs_length];have := D.poly_len d;omega)]
            have hh := D.poly_last d
            rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by have := D.poly_len d;omega)),List.getLast_eq_getElem] at hh
            rw [← Option.some.inj hh];congr 1;rw [pathSegs_length] at *;omega
           by_cases hlast : i + 1 = ps.length - 1
           · have hbeq : b = ps[ps.length - 1].2 := by dsimp [b];simp only [hlast]
             exact hpb (hbeq.trans (hlp.symm.trans hpu.symm))
           · have hpl' : onSeg p ps[ps.length - 1].1 ps[ps.length - 1].2 := by rw [hpu,hlp];exact right_mem_segment ℝ _ _
             have hres := hsimple.2.2 i (ps.length - 1) hi_lt (Nat.sub_lt (by omega) one_pos) (by omega) p (right_mem_segment ℝ _ _) hpl'
             have hi_eq : i + 1 = ps.length - 1 := hres.1.symm
             exact hlast hi_eq
         · exact D.poly_avoid_vtx d u hv1 hv2 (by rw [← hpu];exact hp_d)
  obtain ⟨ρ1,ρ2,hρ1_p,hρ1_l,hρ2_p,hρ2_l,δ,hδ,hw⟩ :=
   wind_around_corner hlen_γ hnh hpa hpb hno_back hno_other
  refine ⟨ρ1,ρ2,δ,hρ1_p,hρ1_l,hρ2_p,?_,hδ,fun ε h1 h2 => ?_⟩
  · dsimp only [p] at hρ2_l;rw [hps_chain i hi] at hρ2_l;exact hρ2_l
  · have hw' := hw ε h1 h2
    dsimp only [a,p,b] at hw' ⊢
    rw [← hps_chain i hi];exact hw'
 have hchain_wind : ∀ (k : ℕ) (hk : k < ps.length),
  let sk := ps[k]'hk
  let lenk := eNorm (sk.2 - sk.1)
  ∃ (tk : ℝ) (htk : 0 < tk ∧ tk < 1) (δ : ℝ),0 < δ ∧
   ∀ θ : ℝ,0 < θ → θ < δ →
    wind (γ.map (shear lam)) (shear lam (nearPt D d (-θ))) =
    wind (γ.map (shear lam)) (shear lam (sidePt sk.1 sk.2 tk ((D.r / 4) * Real.sin θ))) := by
  intro k hk
  induction k with
  | zero =>
    set s0 := ps[0]'hk
    set len0 := eNorm (s0.2 - s0.1)
    have hge0 : D.r / 2 ≤ len0 := by
     obtain ⟨h0',_,hge⟩ := D.poly_first d
     have hs0_1 : s0.1 = D.pos d.1.1 := by
      dsimp only [s0];rw [pathSegs_getElem _ 0 h0']
      have hh := D.poly_head d
      rw [List.head?_eq_some_head (List.ne_nil_of_length_pos (by have := D.poly_len d;omega)),List.head_eq_getElem_zero] at hh
      exact Option.some.inj hh
     simpa [len0,hs0_1] using hge
    have hl0_pos : 0 < len0 := lt_of_lt_of_le (by linarith [D.r_pos]) hge0
    let lo0 := (D.r / 8) / len0
    let hi0 := (D.r / 4) / len0
    have hlo0_pos : 0 < lo0 := div_pos (by linarith [D.r_pos]) hl0_pos
    have hhi0_lt : hi0 < 1 := (div_lt_one hl0_pos).mpr (by linarith [D.r_pos])
    have hlh0 : lo0 ≤ hi0 := div_le_div_of_nonneg_right (by linarith [D.r_pos]) hl0_pos.le
    obtain ⟨δ0,hδ0,hstrip0⟩ := wind_const_along_strip_sub hlen_γ hnh (hps_ne 0 hk) hlh0
     (poly_interior_avoid D γD hne hchain hwrap d hk hlo0_pos hhi0_lt)
    set δ := min (Real.pi / 3) (δ0 / (D.r / 4 + 1))
    refine ⟨hi0,⟨div_pos (by linarith [D.r_pos]) hl0_pos,hhi0_lt⟩,δ,lt_min (by linarith [Real.pi_pos]) (div_pos hδ0 (by linarith [D.r_pos])),fun θ hθ hlt => ?_⟩
    have hθ_pi : θ < Real.pi / 3 := lt_of_lt_of_le hlt (min_le_left _ _)
    have hcos_gt : (1 : ℝ) / 2 < Real.cos θ := by
     have := Real.strictAntiOn_cos (show θ ∈ Set.Icc 0 Real.pi from ⟨hθ.le,by linarith [Real.pi_pos]⟩)
      (show Real.pi / 3 ∈ Set.Icc 0 Real.pi from ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩) hθ_pi
     simpa [Real.cos_pi_div_three] using this
    have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
    have hε_lt : (D.r / 4) * Real.sin θ < δ0 := by
     have h1 : θ < δ0 / (D.r / 4 + 1) := lt_of_lt_of_le hlt (min_le_right _ _)
     have h2 : Real.sin θ ≤ θ := Real.sin_le hθ.le
     have := (lt_div_iff₀ (by linarith [D.r_pos] : 0 < D.r / 4 + 1)).mp h1
     nlinarith [D.r_pos]
    have ht_mem : (D.r / 4) * Real.cos θ / len0 ∈ Set.Icc lo0 hi0 :=
     ⟨div_le_div_of_nonneg_right (by nlinarith [D.r_pos]) hl0_pos.le,
      div_le_div_of_nonneg_right (by nlinarith [D.r_pos]) hl0_pos.le⟩
    rw [nearPt_neg_eq_sidePt D d θ]
    exact hstrip0 _ (mul_pos (by linarith [D.r_pos]) hsin_pos) hε_lt _ ht_mem hi0 ⟨hlh0,le_rfl⟩
  | succ k ih =>
    obtain ⟨tk,⟨htk0,htk1⟩,δk,hδk,hwk⟩ := ih (by omega)
    obtain ⟨ρ1,ρ2,δc,hρ1_p,hρ1_l,hρ2_p,hρ2_l,hδc,hwc⟩ := hcorner k hk
    set lenk := eNorm (ps[k].2 - ps[k].1)
    set lenk1 := eNorm (ps[k + 1].2 - ps[k + 1].1)
    have hlk_pos : 0 < lenk := eNorm_pos_of_ne (hps_ne k (by omega)).symm
    have hlk1_pos : 0 < lenk1 := eNorm_pos_of_ne (hps_ne (k + 1) hk).symm
    set tend := 1 - ρ1 / lenk
    set tnext := ρ2 / lenk1
    have htend_Ioo : 0 < tend ∧ tend < 1 :=
     ⟨by dsimp [tend];have := (div_lt_one hlk_pos).mpr hρ1_l;linarith,
      by dsimp [tend];have := div_pos hρ1_p hlk_pos;linarith⟩
    have htnext_Ioo : 0 < tnext ∧ tnext < 1 :=
     ⟨div_pos hρ2_p hlk1_pos,(div_lt_one hlk1_pos).mpr hρ2_l⟩
    obtain ⟨δs,hδs,hws⟩ := wind_const_along_strip_sub hlen_γ hnh (hps_ne k (by omega))
     (le_trans (min_le_left tk tend) (le_max_left tk tend))
     (poly_interior_avoid D γD hne hchain hwrap d (by dsimp only [ps] at hk;omega) (lt_min htk0 htend_Ioo.1) (max_lt htk1 htend_Ioo.2))
    set δ := min δk (min (Real.pi / 2) (min δs δc / (D.r / 4 + 1)))
    refine ⟨tnext,htnext_Ioo,δ,lt_min hδk (lt_min (by linarith [Real.pi_pos]) (div_pos (lt_min hδs hδc) (by linarith [D.r_pos]))),fun θ hθ hlt => ?_⟩
    have hθk : θ < δk := lt_of_lt_of_le hlt (min_le_left _ _)
    have hθpi : θ < Real.pi / 2 := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
    have hε_lt : (D.r / 4) * Real.sin θ < min δs δc := by
     have h1 : θ < min δs δc / (D.r / 4 + 1) := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _))
     have h2 : Real.sin θ ≤ θ := Real.sin_le hθ.le
     have := (lt_div_iff₀ (by linarith [D.r_pos] : 0 < D.r / 4 + 1)).mp h1
     nlinarith [D.r_pos]
    have hεp : 0 < (D.r / 4) * Real.sin θ := mul_pos (by linarith [D.r_pos]) hsin_pos
    exact (hwk θ hθ hθk).trans
     ((hws _ hεp (lt_of_lt_of_le hε_lt (min_le_left _ _)) tk ⟨min_le_left _ _,le_max_left _ _⟩
      tend ⟨min_le_right _ _,le_max_right _ _⟩).trans
     (hwc _ hεp (lt_of_lt_of_le hε_lt (min_le_right _ _))))
 obtain ⟨tl,⟨htl0,htl1⟩,δl,hδl,hwl⟩ := hchain_wind (ps.length - 1) (by omega)
 set sl := ps[ps.length - 1]'(by omega)
 set lenl := eNorm (sl.2 - sl.1)
 have hgel : D.r / 2 ≤ lenl := by
  have hps_rev := pathSegs_reverse (D.poly d);rw [← D.poly_rev d] at hps_rev
  have h0r := (D.poly_first d.rev).1
  have hsl_eq : sl = ((pathSegs (D.poly d.rev))[0]'h0r).swap := by
   have h0' : (pathSegs (D.poly d.rev))[0]'h0r =
    ((pathSegs (D.poly d)).reverse.map Prod.swap)[0]'(by rw [← hps_rev];exact h0r) := by congr 1
   simp only [List.getElem_map,List.getElem_reverse] at h0'
   rw [h0'];simp [sl,ps]
  have hs0_1 : (pathSegs (D.poly d.rev))[0].1 = D.pos d.1.2 := by
   rw [pathSegs_getElem _ 0 h0r]
   have hh := D.poly_head d.rev
   rw [List.head?_eq_some_head (List.ne_nil_of_length_pos (by have := D.poly_len d.rev;omega)),List.head_eq_getElem_zero] at hh
   exact Option.some.inj hh
  have hg := (D.poly_first d.rev).2.2
  rw [show lenl = eNorm ((pathSegs (D.poly d.rev))[0].2 - (pathSegs (D.poly d.rev))[0].1) by
   dsimp [lenl];rw [hsl_eq];simp [eNorm_sub_comm]]
  rw [hs0_1];exact hg
 have hll_pos : 0 < lenl := lt_of_lt_of_le (by linarith [D.r_pos]) hgel
 let lo_end := 1 - (D.r / 4) / lenl
 let hi_end := 1 - (D.r / 8) / lenl
 have hlo_e_pos : 0 < lo_end := by dsimp [lo_end];have := (div_lt_one hll_pos).mpr (by linarith [D.r_pos] : D.r / 4 < lenl);linarith
 have hhi_e_lt : hi_end < 1 := by dsimp [hi_end];have : 0 < (D.r / 8) / lenl := div_pos (by linarith [D.r_pos]) hll_pos;linarith
 obtain ⟨δe,hδe,hwe⟩ := wind_const_along_strip_sub hlen_γ hnh (hps_ne (ps.length - 1) (by omega))
  (le_trans (min_le_left tl lo_end) (le_max_left tl hi_end))
  (poly_interior_avoid D γD hne hchain hwrap d (by dsimp only [ps] at hps_len ⊢;omega)
   (lt_min htl0 hlo_e_pos) (max_lt htl1 hhi_e_lt))
 set δ := min δl (min (Real.pi / 3) (δe / (D.r / 4 + 1)))
 refine ⟨δ,lt_min hδl (lt_min (by linarith [Real.pi_pos]) (div_pos hδe (by linarith [D.r_pos]))),fun θ hθ hlt => ?_⟩
 have hθl : θ < δl := lt_of_lt_of_le hlt (min_le_left _ _)
 have hθ_pi : θ < Real.pi / 3 := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))
 have hcos_gt : (1 : ℝ) / 2 < Real.cos θ := by
  have := Real.strictAntiOn_cos (show θ ∈ Set.Icc 0 Real.pi from ⟨hθ.le,by linarith [Real.pi_pos]⟩)
   (show Real.pi / 3 ∈ Set.Icc 0 Real.pi from ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩) hθ_pi
  simpa [Real.cos_pi_div_three] using this
 have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
 have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
 have hε_lt : (D.r / 4) * Real.sin θ < δe := by
  have h1 : θ < δe / (D.r / 4 + 1) := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _))
  have h2 : Real.sin θ ≤ θ := Real.sin_le hθ.le
  have := (lt_div_iff₀ (by linarith [D.r_pos] : 0 < D.r / 4 + 1)).mp h1
  nlinarith [D.r_pos]
 have htl_mem : tl ∈ Set.Icc (min tl lo_end) (max tl hi_end) :=
  ⟨min_le_left _ _,le_max_left _ _⟩
 have hte_mem : 1 - (D.r / 4) * Real.cos θ / lenl ∈ Set.Icc (min tl lo_end) (max tl hi_end) :=
  ⟨le_trans (min_le_right _ _) (by dsimp [lo_end];have := div_le_div_of_nonneg_right (by nlinarith [D.r_pos] : (D.r / 4) * Real.cos θ ≤ D.r / 4) hll_pos.le;linarith),
   le_trans (by dsimp [hi_end];have := div_le_div_of_nonneg_right (by nlinarith [D.r_pos] : D.r / 8 ≤ (D.r / 4) * Real.cos θ) hll_pos.le;linarith) (le_max_right _ _)⟩
 rw [nearPt_pos_eq_sidePt_last D d θ]
 exact (hwl θ hθ hθl).trans (hwe _ (mul_pos (by linarith [D.r_pos]) hsin_pos) hε_lt _ htl_mem _ hte_mem)
lemma wind_step_vertex {m : ℕ} {H : SimpleGraph (Fin m)} (D : PLDrawing H)
 (γD : List (PDart H)) (hne : γD ≠ [])
 (hchain : ∀ i (hi : i + 1 < γD.length),γD[i + 1].1.1 = γD[i].1.2)
 (hwrap : (γD[γD.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) one_pos)).1.2 =
  (γD[0]'(List.length_pos_iff.mpr hne)).1.1)
 {lam : ℝ} (hnh : ∀ s ∈ cycleSegs (cyclePoly D γD),(shear lam s.1).2 ≠ (shear lam s.2).2)
 (d : PDart H) :
 ∃ δ : ℝ,0 < δ ∧ ∀ θ : ℝ,0 < θ → θ < δ →
  wind ((cyclePoly D γD).map (shear lam)) (shear lam (nearPt D d θ)) =
  wind ((cyclePoly D γD).map (shear lam)) (shear lam (nearPt D (rotNext D d) (-θ))) := by
 set γ := cyclePoly D γD
 have hlen_γ : 2 ≤ γ.length := by
  cases γD with
  | nil => exact absurd rfl hne
  | cons a ar =>
    simp only [γ,cyclePoly,List.map_cons,List.flatMap_cons,List.length_append,List.length_dropLast]
    have := D.poly_len a;omega
 have hsegs_eq : cycleSegs γ = γD.flatMap fun e => pathSegs (D.poly e) :=
  cycleSegs_cyclePoly D γD hne hchain hwrap
 set d' := rotNext D d
 set Δ := ccwAngle (dartDir D d) (dartDir D d')
 have hΔ_pos : 0 < Δ := ccwAngle_pos _ _
 refine ⟨Δ / 3,by linarith,fun θ hθ hlt => ?_⟩
 have ht_le : θ ≤ Δ - θ := by linarith
 have hcw := wind_const_on_circle_arc hlen_γ hnh (D.pos d.1.1) (D.r / 4) (by linarith [D.r_pos])
  (dartDir D d) (norm_dartDir D d) ht_le (by
   intro t ht1 ht2 s hs hon
   set x := fromC (toC (D.pos d.1.1) + ((D.r / 4 : ℝ) : ℂ) * (dartDir D d * Complex.exp (↑t * Complex.I)))
   have hx_norm : eNorm (x - D.pos d.1.1) = D.r / 4 := by
    unfold eNorm;rw [toC_sub,toC_fromC,add_sub_cancel_left,norm_mul,norm_mul,
     Complex.norm_real,Real.norm_of_nonneg (by linarith [D.r_pos]),
     norm_dartDir D d,Complex.norm_exp_ofReal_mul_I,mul_one,mul_one]
   rw [hsegs_eq,List.mem_flatMap] at hs
   obtain ⟨e,_,hs_e⟩ := hs
   rw [List.mem_iff_getElem] at hs_e;obtain ⟨j,hj,rfl⟩ := hs_e
   have hlen_e : 2 ≤ (pathSegs (D.poly e)).length := by
    rw [pathSegs_length];have := D.poly_len e;omega
   by_cases h0 : j = 0
   · subst h0
     have hsub := (D.poly_first e).2.1
     obtain ⟨a,b,ha,hb,hab,heq⟩ := hsub hon
     have hrad_dir : toC x - toC (D.pos d.1.1) =
      ((D.r / 4 : ℝ) : ℂ) * (dartDir D d * Complex.exp (↑t * Complex.I)) := by
      rw [show toC x = _ from toC_fromC _];ring
     by_cases hev : e.1.1 = d.1.1
     · have hx_eq : x - D.pos d.1.1 = b • (D.rayPt e - D.pos e.1.1) := by
        rw [← heq,hev];ext<;>simp<;>rw [show a = 1 - b by linarith]<;>ring
       have hdiv : dartDir D d * Complex.exp (↑t * Complex.I) =
        ((b * D.r / (D.r / 4) : ℝ) : ℂ) * dartDir D e := by
        have h := congrArg toC hx_eq
        rw [toC_sub,hrad_dir,toC_smul] at h
        have hre : toC (D.rayPt e - D.pos e.1.1) = (D.r : ℂ) * dartDir D e := by
         unfold dartDir unitC;rw [D.ray_norm e];have : (D.r : ℂ) ≠ 0 := by exact_mod_cast D.r_pos.ne'
         field_simp
        rw [hre] at h
        have h2 : ((b * D.r / (D.r / 4) : ℝ) : ℂ) = 4 * (b : ℂ) := by
         have : (D.r : ℂ) ≠ 0 := by exact_mod_cast D.r_pos.ne'
         push_cast;field_simp
        have h3 := congrArg (fun z : ℂ => 4 / (D.r : ℂ) * z) h
        have : (D.r : ℂ) ≠ 0 := by exact_mod_cast D.r_pos.ne'
        rw [h2];push_cast at h3 ⊢;field_simp at h3 ⊢;linear_combination h3
       have ht_lt_e : t < ccwAngle (dartDir D d) (dartDir D e) := by
        by_cases hed : e = d
        · subst hed
          have hself : ccwAngle (dartDir D e) (dartDir D e) = 2 * Real.pi := by
           have h0 : dartDir D e ≠ 0 := by intro h;have := norm_dartDir D e;simp [h] at this
           unfold ccwAngle;dsimp only;rw [div_self h0,Complex.arg_one];simp
          have hΔ_le := ccwAngle_le_two_pi (dartDir D e) (dartDir D d')
          linarith
        · have hmin := rotNext_no_between D d e hev hed
          linarith
       exact exp_mul_not_ray (norm_dartDir D d) (norm_dartDir D e) (by linarith) ht_lt_e _
        (div_nonneg (mul_nonneg hb D.r_pos.le) (by linarith [D.r_pos])) hdiv
     · have hdisj := D.ball_disj d.1.1 e.1.1 (Ne.symm hev)
       have hd_xe : eNorm (x - D.pos e.1.1) ≤ D.r := by
        have := eNorm_dist_seg_le ⟨a,b,ha,hb,hab,heq⟩
        linarith [D.ray_norm e]
       have htri := eNorm_add_le (D.pos d.1.1 - x) (x - D.pos e.1.1)
       rw [show (D.pos d.1.1 - x) + (x - D.pos e.1.1) = D.pos d.1.1 - D.pos e.1.1 by abel,
        eNorm_sub_comm (D.pos d.1.1) x] at htri
       linarith [D.r_pos,hx_norm,hdisj,hd_xe]
   · by_cases hl : j = (pathSegs (D.poly e)).length - 1
     · subst hl
       have hrev_seg : (pathSegs (D.poly e))[(pathSegs (D.poly e)).length - 1] =
        ((pathSegs (D.poly e.rev))[0]'(D.poly_first e.rev).1).swap := by
        have hps := pathSegs_reverse (D.poly e);rw [← D.poly_rev e] at hps
        have h0' : (pathSegs (D.poly e.rev))[0]'(D.poly_first e.rev).1 =
         ((pathSegs (D.poly e)).reverse.map Prod.swap)[0]'(by rw [← hps];exact (D.poly_first e.rev).1) := by congr 1
        simp only [List.getElem_map,List.getElem_reverse] at h0'
        rw [h0'];simp
       rw [hrev_seg,Prod.fst_swap,Prod.snd_swap,onSeg,segment_symm] at hon
       obtain ⟨a,b,ha,hb,hab,heq⟩ := (D.poly_first e.rev).2.1 hon
       have hrad_dir : toC x - toC (D.pos d.1.1) =
        ((D.r / 4 : ℝ) : ℂ) * (dartDir D d * Complex.exp (↑t * Complex.I)) := by
        rw [show toC x = _ from toC_fromC _];ring
       by_cases hev : e.rev.1.1 = d.1.1
       · have hx_eq : x - D.pos d.1.1 = b • (D.rayPt e.rev - D.pos e.rev.1.1) := by
          rw [← heq,hev];ext<;>simp<;>rw [show a = 1 - b by linarith]<;>ring
         have hdiv : dartDir D d * Complex.exp (↑t * Complex.I) =
          ((b * D.r / (D.r / 4) : ℝ) : ℂ) * dartDir D e.rev := by
          have h := congrArg toC hx_eq
          rw [toC_sub,hrad_dir,toC_smul] at h
          have hre : toC (D.rayPt e.rev - D.pos e.rev.1.1) = (D.r : ℂ) * dartDir D e.rev := by
           unfold dartDir unitC;rw [D.ray_norm e.rev];have : (D.r : ℂ) ≠ 0 := by exact_mod_cast D.r_pos.ne'
           field_simp
          rw [hre] at h
          have h2 : ((b * D.r / (D.r / 4) : ℝ) : ℂ) = 4 * (b : ℂ) := by
           have : (D.r : ℂ) ≠ 0 := by exact_mod_cast D.r_pos.ne'
           push_cast;field_simp
          have h3 := congrArg (fun z : ℂ => 4 / (D.r : ℂ) * z) h
          have : (D.r : ℂ) ≠ 0 := by exact_mod_cast D.r_pos.ne'
          rw [h2];push_cast at h3 ⊢;field_simp at h3 ⊢;linear_combination h3
         have ht_lt_e : t < ccwAngle (dartDir D d) (dartDir D e.rev) := by
          by_cases hed : e.rev = d
          · rw [hed]
            have hself : ccwAngle (dartDir D d) (dartDir D d) = 2 * Real.pi := by
             have h0 : dartDir D d ≠ 0 := by intro h;have := norm_dartDir D d;simp [h] at this
             unfold ccwAngle;dsimp only;rw [div_self h0,Complex.arg_one];simp
            have hΔ_le := ccwAngle_le_two_pi (dartDir D d) (dartDir D d')
            linarith
          · have hmin := rotNext_no_between D d e.rev hev hed;linarith
         exact exp_mul_not_ray (norm_dartDir D d) (norm_dartDir D e.rev) (by linarith) ht_lt_e _
          (div_nonneg (mul_nonneg hb D.r_pos.le) (by linarith [D.r_pos])) hdiv
       · have hdisj := D.ball_disj d.1.1 e.rev.1.1 (Ne.symm hev)
         have hd_xe : eNorm (x - D.pos e.rev.1.1) ≤ D.r := by
          have := eNorm_dist_seg_le ⟨a,b,ha,hb,hab,heq⟩;linarith [D.ray_norm e.rev]
         have htri := eNorm_add_le (D.pos d.1.1 - x) (x - D.pos e.rev.1.1)
         rw [show (D.pos d.1.1 - x) + (x - D.pos e.rev.1.1) = D.pos d.1.1 - D.pos e.rev.1.1 by abel,
          eNorm_sub_comm (D.pos d.1.1) x] at htri
         linarith [D.r_pos,hx_norm,hdisj,hd_xe]
     · have hmid := D.poly_mid_out e j hj (by omega) (by omega) d.1.1 x hon
       linarith [D.r_pos,hx_norm,hmid])
 have heq_end : fromC (toC (D.pos d.1.1) + ((D.r / 4 : ℝ) : ℂ) * (dartDir D d * Complex.exp (↑(Δ - θ) * Complex.I))) =
  nearPt D d' (-θ) := by
  unfold nearPt
  congr 1
  have hsrc : d'.1.1 = d.1.1 := rotNext_src D d
  rw [hsrc]
  have hrot : dartDir D d * Complex.exp (↑Δ * Complex.I) = dartDir D d' := by
   have ha := norm_dartDir D d;have hb := norm_dartDir D d'
   have ha0 : dartDir D d ≠ 0 := by intro h;simp [h] at ha
   have hnorm : ‖dartDir D d' / dartDir D d‖ = 1 := by rw [norm_div,hb,ha,div_one]
   have hbase : Complex.exp (↑(Complex.arg (dartDir D d' / dartDir D d)) * Complex.I) =
    dartDir D d' / dartDir D d := by
    have := Complex.norm_mul_exp_arg_mul_I (dartDir D d' / dartDir D d)
    rwa [hnorm,Complex.ofReal_one,one_mul] at this
   have hexp : Complex.exp (↑Δ * Complex.I) = dartDir D d' / dartDir D d := by
    dsimp [Δ];unfold ccwAngle;dsimp only;split_ifs
    · exact hbase
    · rw [show ((Complex.arg _ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
       ↑(Complex.arg _) * Complex.I + 2 * Real.pi * Complex.I by push_cast;ring,
       Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one,hbase]
   rw [hexp,mul_div_cancel₀ _ ha0]
  rw [show ((Δ - θ : ℝ) : ℂ) * Complex.I = ↑Δ * Complex.I + ↑(-θ) * Complex.I by push_cast;ring,
   Complex.exp_add,
   show ((D.r / 4 : ℝ) : ℂ) * (dartDir D d * (Complex.exp (↑Δ * Complex.I) * Complex.exp (↑(-θ) * Complex.I))) =
    ((D.r / 4 : ℝ) : ℂ) * ((dartDir D d * Complex.exp (↑Δ * Complex.I)) * Complex.exp (↑(-θ) * Complex.I)) by ring,
   hrot]
 rw [← heq_end]
 exact hcw
lemma wind_cross_dart_same {m : ℕ} {H : SimpleGraph (Fin m)} (D : PLDrawing H)
 (γD : List (PDart H)) (hne : γD ≠ [])
 (hchain : ∀ i (hi : i + 1 < γD.length),γD[i + 1].1.1 = γD[i].1.2)
 (hwrap : (γD[γD.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) one_pos)).1.2 =
  (γD[0]'(List.length_pos_iff.mpr hne)).1.1)
 {lam : ℝ} (hnh : ∀ s ∈ cycleSegs (cyclePoly D γD),(shear lam s.1).2 ≠ (shear lam s.2).2)
 (d : PDart H) (hnot1 : d ∉ γD) (hnot2 : d.rev ∉ γD) :
 ∃ δ : ℝ,0 < δ ∧ ∀ θ : ℝ,0 < θ → θ < δ →
  wind ((cyclePoly D γD).map (shear lam)) (shear lam (nearPt D d (-θ))) =
  wind ((cyclePoly D γD).map (shear lam)) (shear lam (nearPt D d θ)) := by
 set γ := cyclePoly D γD
 have hlen_γ : 2 ≤ γ.length := by
  cases γD with
  | nil => exact absurd rfl hne
  | cons a ar =>
    simp only [γ,cyclePoly,List.map_cons,List.flatMap_cons,List.length_append,List.length_dropLast]
    have := D.poly_len a;omega
 have hsegs_eq : cycleSegs γ = γD.flatMap fun e => pathSegs (D.poly e) :=
  cycleSegs_cyclePoly D γD hne hchain hwrap
 let others := (outDarts (G := H) d.1.1).erase d
 let Δ := if h : others.Nonempty then
  others.inf' h (fun e => min (ccwAngle (dartDir D d) (dartDir D e)) (ccwAngle (dartDir D e) (dartDir D d)))
  else Real.pi / 2
 have hΔ_pos : 0 < Δ := by
  dsimp [Δ];split_ifs with h
  · exact (Finset.lt_inf'_iff h).mpr fun e _ => lt_min (ccwAngle_pos _ _) (ccwAngle_pos _ _)
  · linarith [Real.pi_pos]
 refine ⟨Δ / 2,by linarith,fun θ hθ hlt => ?_⟩
 have hcw := wind_const_on_circle_arc hlen_γ hnh (D.pos d.1.1) (D.r / 4) (by linarith [D.r_pos])
  (dartDir D d) (norm_dartDir D d) (by linarith : -θ ≤ θ) (by
   intro t ht1 ht2 s hs hon
   set x := fromC (toC (D.pos d.1.1) + ((D.r / 4 : ℝ) : ℂ) * (dartDir D d * Complex.exp (↑t * Complex.I)))
   have hx_norm : eNorm (x - D.pos d.1.1) = D.r / 4 := by
    unfold eNorm;rw [toC_sub,toC_fromC,add_sub_cancel_left,norm_mul,norm_mul,
     Complex.norm_real,Real.norm_of_nonneg (by linarith [D.r_pos]),
     norm_dartDir D d,Complex.norm_exp_ofReal_mul_I,mul_one,mul_one]
   rw [hsegs_eq,List.mem_flatMap] at hs
   obtain ⟨e,heγ,hs_e⟩ := hs
   have hed : e ≠ d := fun h => hnot1 (h ▸ heγ)
   have hedr : e.rev ≠ d := fun h => hnot2 (by rw [← h,PDart.rev_rev];exact heγ)
   have hbad_ray : ∀ (e' : PDart H),e'.1.1 = d.1.1 → e' ≠ d →
    x ∈ segment ℝ (D.pos e'.1.1) (D.rayPt e') → False := by
    intro e' hev he'd hxs
    obtain ⟨a,b,ha,hb,hab,heq⟩ := hxs
    have hx_eq : x - D.pos d.1.1 = b • (D.rayPt e' - D.pos e'.1.1) := by
     rw [← heq,hev];ext<;>simp<;>rw [show a = 1 - b by linarith]<;>ring
    have hdiv : dartDir D d * Complex.exp (↑t * Complex.I) =
     ((b * D.r / (D.r / 4) : ℝ) : ℂ) * dartDir D e' := by
     have h := congrArg toC hx_eq
     rw [toC_sub,show toC x = _ from toC_fromC _,add_sub_cancel_left,toC_smul] at h
     have hre : toC (D.rayPt e' - D.pos e'.1.1) = (D.r : ℂ) * dartDir D e' := by
      unfold dartDir unitC;rw [D.ray_norm e'];have : (D.r : ℂ) ≠ 0 := by exact_mod_cast D.r_pos.ne'
      field_simp
     rw [hre] at h
     have h2 : ((b * D.r / (D.r / 4) : ℝ) : ℂ) = 4 * (b : ℂ) := by
      have : (D.r : ℂ) ≠ 0 := by exact_mod_cast D.r_pos.ne'
      push_cast;field_simp
     have h3 := congrArg (fun z : ℂ => 4 / (D.r : ℂ) * z) h
     have : (D.r : ℂ) ≠ 0 := by exact_mod_cast D.r_pos.ne'
     rw [h2];push_cast at h3 ⊢;field_simp at h3 ⊢;linear_combination h3
    have hmem_o : e' ∈ others := Finset.mem_erase.mpr ⟨he'd,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hev⟩⟩
    have hΔ_le : Δ ≤ min (ccwAngle (dartDir D d) (dartDir D e')) (ccwAngle (dartDir D e') (dartDir D d)) := by
     dsimp [Δ];rw [dif_pos ⟨e',hmem_o⟩];exact Finset.inf'_le _ hmem_o
    by_cases htp : 0 < t
    · exact exp_mul_not_ray (norm_dartDir D d) (norm_dartDir D e') htp
       (by have := hΔ_le.trans (min_le_left _ _);linarith) _
       (div_nonneg (mul_nonneg hb D.r_pos.le) (by linarith [D.r_pos])) hdiv
    · by_cases ht0 : t = 0
      · subst ht0
        simp only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one] at hdiv
        have hnorm_s : b * D.r / (D.r / 4) = 1 := by
         have := congrArg (‖·‖) hdiv
         rw [norm_dartDir D d,norm_mul,Complex.norm_real,Real.norm_of_nonneg (div_nonneg (mul_nonneg hb D.r_pos.le) (by linarith [D.r_pos])),norm_dartDir D e',mul_one] at this
         exact this.symm
        rw [hnorm_s,Complex.ofReal_one,one_mul] at hdiv
        exact dartDir_inj D hev.symm he'd.symm hdiv
      · have htn : t < 0 := lt_of_le_of_ne (le_of_not_gt htp) ht0
        have hinv : dartDir D e' * Complex.exp (↑(-t) * Complex.I) =
         (((b * D.r / (D.r / 4))⁻¹ : ℝ) : ℂ) * dartDir D d := by
         have hs_pos : 0 < b * D.r / (D.r / 4) := by
          have hbn : ‖dartDir D d * Complex.exp (↑t * Complex.I)‖ = 1 := by
           rw [norm_mul,norm_dartDir D d,Complex.norm_exp_ofReal_mul_I,mul_one]
          have := congrArg (‖·‖) hdiv
          rw [hbn,norm_mul,Complex.norm_real,Real.norm_of_nonneg (div_nonneg (mul_nonneg hb D.r_pos.le) (by linarith [D.r_pos])),norm_dartDir D e',mul_one] at this
          linarith
         have hsc : ((b * D.r / (D.r / 4) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs_pos.ne'
         have h1 := congrArg (fun z => z * Complex.exp (↑(-t) * Complex.I)) hdiv
         have hexp_cancel : Complex.exp (↑t * Complex.I) * Complex.exp (↑(-t) * Complex.I) = 1 := by
          rw [← Complex.exp_add];simp
         rw [mul_assoc,hexp_cancel,mul_one] at h1
         have hsc' : ((b * D.r / (D.r / 4) : ℝ) : ℂ) ≠ 0 := hsc
         rw [show (((b * D.r / (D.r / 4))⁻¹ : ℝ) : ℂ) = ((b * D.r / (D.r / 4) : ℝ) : ℂ)⁻¹ by push_cast;rfl]
         rw [eq_inv_mul_iff_mul_eq₀ hsc',← mul_assoc]
         have hr0 : (D.r : ℂ) ≠ 0 := by exact_mod_cast D.r_pos.ne'
         calc ((b * D.r / (D.r / 4) : ℝ) : ℂ) * dartDir D e' * Complex.exp (↑(-t) * Complex.I)
             = (((b * D.r / (D.r / 4) : ℝ) : ℂ) * dartDir D e') * Complex.exp (↑(-t) * Complex.I) := rfl
           _ = dartDir D d := h1.symm
        exact exp_mul_not_ray (norm_dartDir D e') (norm_dartDir D d) (by linarith)
         (by linarith [hΔ_le.trans (min_le_right _ _)]) _ (inv_nonneg.mpr (div_nonneg (mul_nonneg hb D.r_pos.le) (by linarith [D.r_pos]))) hinv
   rw [List.mem_iff_getElem] at hs_e;obtain ⟨j,hj,rfl⟩ := hs_e
   have hlen_e : 2 ≤ (pathSegs (D.poly e)).length := by rw [pathSegs_length];have := D.poly_len e;omega
   by_cases h0 : j = 0
   · subst h0
     have hxs := (D.poly_first e).2.1 hon
     by_cases hev : e.1.1 = d.1.1
     · exact hbad_ray e hev hed hxs
     · have hdisj := D.ball_disj d.1.1 e.1.1 (Ne.symm hev)
       have hd_xe : eNorm (x - D.pos e.1.1) ≤ D.r := by
        have := eNorm_dist_seg_le hxs;linarith [D.ray_norm e]
       have htri := eNorm_add_le (D.pos d.1.1 - x) (x - D.pos e.1.1)
       rw [show (D.pos d.1.1 - x) + (x - D.pos e.1.1) = D.pos d.1.1 - D.pos e.1.1 by abel,eNorm_sub_comm (D.pos d.1.1) x] at htri
       linarith [D.r_pos,hx_norm,hdisj,hd_xe]
   · by_cases hl : j = (pathSegs (D.poly e)).length - 1
     · subst hl
       have hrev_seg : (pathSegs (D.poly e))[(pathSegs (D.poly e)).length - 1] =
        ((pathSegs (D.poly e.rev))[0]'(D.poly_first e.rev).1).swap := by
        have hps := pathSegs_reverse (D.poly e);rw [← D.poly_rev e] at hps
        have h0' : (pathSegs (D.poly e.rev))[0]'(D.poly_first e.rev).1 =
         ((pathSegs (D.poly e)).reverse.map Prod.swap)[0]'(by rw [← hps];exact (D.poly_first e.rev).1) := by congr 1
        simp only [List.getElem_map,List.getElem_reverse] at h0'
        rw [h0'];simp
       rw [hrev_seg,Prod.fst_swap,Prod.snd_swap,onSeg,segment_symm] at hon
       have hxs := (D.poly_first e.rev).2.1 hon
       by_cases hev : e.rev.1.1 = d.1.1
       · exact hbad_ray e.rev hev hedr hxs
       · have hdisj := D.ball_disj d.1.1 e.rev.1.1 (Ne.symm hev)
         have hd_xe : eNorm (x - D.pos e.rev.1.1) ≤ D.r := by
          have := eNorm_dist_seg_le hxs;linarith [D.ray_norm e.rev]
         have htri := eNorm_add_le (D.pos d.1.1 - x) (x - D.pos e.rev.1.1)
         rw [show (D.pos d.1.1 - x) + (x - D.pos e.rev.1.1) = D.pos d.1.1 - D.pos e.rev.1.1 by abel,eNorm_sub_comm (D.pos d.1.1) x] at htri
         linarith [D.r_pos,hx_norm,hdisj,hd_xe]
     · have hmid := D.poly_mid_out e j hj (by omega) (by omega) d.1.1 x hon
       linarith [D.r_pos,hx_norm,hmid])
 exact hcw
lemma wind_cross_dart_flip {m : ℕ} {H : SimpleGraph (Fin m)} (D : PLDrawing H)
 (γD : List (PDart H)) (hne : γD ≠ []) (hnd : γD.Nodup)
 (hno_rev : ∀ e1 ∈ γD,∀ e2 ∈ γD,e1 ≠ e2.rev)
 (hchain : ∀ i (hi : i + 1 < γD.length),γD[i + 1].1.1 = γD[i].1.2)
 (hwrap : (γD[γD.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) one_pos)).1.2 =
  (γD[0]'(List.length_pos_iff.mpr hne)).1.1)
 {lam : ℝ} (hnh : ∀ s ∈ cycleSegs (cyclePoly D γD),(shear lam s.1).2 ≠ (shear lam s.2).2)
 (d : PDart H) (hin : d ∈ γD ∨ d.rev ∈ γD) :
 ∃ δ : ℝ,0 < δ ∧ ∀ θ : ℝ,0 < θ → θ < δ →
  wind ((cyclePoly D γD).map (shear lam)) (shear lam (nearPt D d (-θ))) ≠
  wind ((cyclePoly D γD).map (shear lam)) (shear lam (nearPt D d θ)) := by
 set γ := cyclePoly D γD
 have hlen_γ : 2 ≤ γ.length := by
  cases γD with
  | nil => exact absurd rfl hne
  | cons a ar =>
    simp only [γ,cyclePoly,List.map_cons,List.flatMap_cons,List.length_append,List.length_dropLast]
    have := D.poly_len a;omega
 have hsegs_eq : cycleSegs γ = γD.flatMap fun e => pathSegs (D.poly e) :=
  cycleSegs_cyclePoly D γD hne hchain hwrap
 have h0d := (D.poly_first d).1
 set s0 := (pathSegs (D.poly d))[0]'h0d
 set len0 := eNorm (s0.2 - s0.1)
 have hs0_1 : s0.1 = D.pos d.1.1 := by
  dsimp only [s0];rw [pathSegs_getElem _ 0 h0d]
  have hh := D.poly_head d
  rw [List.head?_eq_some_head (List.ne_nil_of_length_pos (by have := D.poly_len d;omega)),
   List.head_eq_getElem_zero] at hh
  exact Option.some.inj hh
 have hge0 : D.r / 2 ≤ len0 := by simpa [len0,hs0_1] using (D.poly_first d).2.2
 have hl0_pos : 0 < len0 := lt_of_lt_of_le (by linarith [D.r_pos]) hge0
 have hs0_ne : s0.1 ≠ s0.2 := (D.poly_simple d).2.1 0 h0d
 have hcount_flat : ∀ (s : Pt × Pt),(s = s0 ∨ s = s0.swap) →
  (∀ e ∈ γD,e ≠ d → e ≠ d.rev → s ∉ pathSegs (D.poly e)) →
  (∃ e0 ∈ γD,(e0 = d ∨ e0 = d.rev) ∧ (pathSegs (D.poly e0)).count s = 1) →
  (cycleSegs γ).count s = 1 := by
  intro s _ hother ⟨e0,he0,he0d,hc1⟩
  rw [hsegs_eq]
  have hsum : ∀ (l : List (PDart H)),
   (l.flatMap fun e => pathSegs (D.poly e)).count s =
   (l.map fun e => (pathSegs (D.poly e)).count s).sum := by
   intro l;induction l with
   | nil => simp
   | cons a ar ih => simp [List.count_append,ih]
  rw [hsum]
  have huniq_e : ∀ e ∈ γD,e ≠ e0 → (pathSegs (D.poly e)).count s = 0 := by
   intro e he hnee0
   have hne1 : e ≠ d := by
    intro h;rcases he0d with heq | heq
    · exact hnee0 (h.trans heq.symm)
    · have hrev_e : e.rev = e0 := by rw [heq,h]
      exact hno_rev e he e.rev (hrev_e ▸ he0) rfl
   have hne2 : e ≠ d.rev := by
    intro h;rcases he0d with heq | heq
    · exact hno_rev e he d (heq ▸ he0) (by rw [h])
    · exact hnee0 (h.trans heq.symm)
   exact List.count_eq_zero.mpr (hother e he hne1 hne2)
  have hsum_one : ∀ (l : List (PDart H)),l.Nodup → e0 ∈ l →
   (∀ e ∈ l,e ≠ e0 → (pathSegs (D.poly e)).count s = 0) →
   (l.map fun e => (pathSegs (D.poly e)).count s).sum = (pathSegs (D.poly e0)).count s := by
   intro l hln hmem h0
   induction l with
   | nil => simp at hmem
   | cons a ar ih =>
     obtain ⟨han,har⟩ := List.nodup_cons.mp hln
     simp only [List.map_cons,List.sum_cons]
     rcases List.mem_cons.mp hmem with rfl | hmar
     · have : (ar.map fun e => (pathSegs (D.poly e)).count s).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx;rw [List.mem_map] at hx;obtain ⟨e,he,rfl⟩ := hx
        exact h0 e (List.mem_cons_of_mem _ he) (fun h => han (h ▸ he))
       omega
     · have ha0 : (pathSegs (D.poly a)).count s = 0 :=
        h0 a (List.mem_cons_self ..) (fun h => han (h ▸ hmar))
       rw [ha0,zero_add]
       exact ih har hmar (fun e he hne' => h0 e (List.mem_cons_of_mem _ he) hne')
  rw [hsum_one γD hnd he0 huniq_e,hc1]
 have hnodup_ps : (pathSegs (D.poly d)).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i,hi⟩ ⟨j,hj⟩ heq
  simp only [Fin.mk.injEq]
  by_contra hne'
  have hne_s : (pathSegs (D.poly d))[i].1 ≠ (pathSegs (D.poly d))[i].2 :=
   (D.poly_simple d).2.1 i hi
  have h1 := (D.poly_simple d).2.2
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have ⟨_,hmid1⟩ := h1 i j hi hj hlt (pathSegs (D.poly d))[i].1 (left_mem_segment ℝ _ _)
     (by rw [show (pathSegs (D.poly d))[j] = (pathSegs (D.poly d))[i] from heq.symm];exact left_mem_segment ℝ _ _)
    have ⟨_,hmid2⟩ := h1 i j hi hj hlt (pathSegs (D.poly d))[i].2 (right_mem_segment ℝ _ _)
     (by rw [show (pathSegs (D.poly d))[j] = (pathSegs (D.poly d))[i] from heq.symm];exact right_mem_segment ℝ _ _)
    exact hne_s (hmid1.trans hmid2.symm)
  · have ⟨_,hmid1⟩ := h1 j i hj hi hgt (pathSegs (D.poly d))[i].1
     (by rw [show (pathSegs (D.poly d))[j] = (pathSegs (D.poly d))[i] from heq.symm];exact left_mem_segment ℝ _ _)
     (left_mem_segment ℝ _ _)
    have ⟨_,hmid2⟩ := h1 j i hj hi hgt (pathSegs (D.poly d))[i].2
     (by rw [show (pathSegs (D.poly d))[j] = (pathSegs (D.poly d))[i] from heq.symm];exact right_mem_segment ℝ _ _)
     (right_mem_segment ℝ _ _)
    exact hne_s (hmid1.trans hmid2.symm)
 have hmid_not_other_seg : ∀ s ∈ cycleSegs γ,s ≠ s0 → s ≠ s0.swap →
  ¬ onSeg ((s0.1.1 + s0.2.1) / 2,(s0.1.2 + s0.2.2) / 2) s.1 s.2 := by
  intro s hs hns1 hns2 hon
  have hm_eq : ((s0.1.1 + s0.2.1) / 2,(s0.1.2 + s0.2.2) / 2) = s0.1 + (1 / 2 : ℝ) • (s0.2 - s0.1) := by
   ext<;>simp<;>ring
  rw [hm_eq] at hon
  exact poly_interior_avoid D γD hne hchain hwrap d h0d (by norm_num : (0 : ℝ) < 1 / 2)
   (by norm_num : (1 / 2 : ℝ) < 1) s hs hns1 hns2 (1 / 2) ⟨le_rfl,le_rfl⟩ hon
 have hjump_s0 : ∃ δj : ℝ,0 < δj ∧ ∀ ε : ℝ,0 < ε → ε < δj →
  wind (γ.map (shear lam)) (shear lam (sidePt s0.1 s0.2 (1 / 2) ε)) ≠
  wind (γ.map (shear lam)) (shear lam (sidePt s0.2 s0.1 (1 / 2) ε)) := by
  have hside_pos : ∀ ε : ℝ,
   (((s0.1.1 + s0.2.1) / 2,(s0.1.2 + s0.2.2) / 2).1 + ε * (rightNorm (s0.2.1 - s0.1.1,s0.2.2 - s0.1.2)).1,
    ((s0.1.1 + s0.2.1) / 2,(s0.1.2 + s0.2.2) / 2).2 + ε * (rightNorm (s0.2.1 - s0.1.1,s0.2.2 - s0.1.2)).2) =
   sidePt s0.1 s0.2 (1 / 2) (ε * len0) := fun ε => by
   have hl0r : eNorm (s0.2 - s0.1) ≠ 0 := hl0_pos.ne'
   simp only [sidePt,unitC,toC_sub,rightNorm,toC,fromC]
   dsimp only [len0]
   ext<;>simp<;>field_simp [hl0r]<;>ring
  have hside_neg : ∀ ε : ℝ,
   (((s0.1.1 + s0.2.1) / 2,(s0.1.2 + s0.2.2) / 2).1 - ε * (rightNorm (s0.2.1 - s0.1.1,s0.2.2 - s0.1.2)).1,
    ((s0.1.1 + s0.2.1) / 2,(s0.1.2 + s0.2.2) / 2).2 - ε * (rightNorm (s0.2.1 - s0.1.1,s0.2.2 - s0.1.2)).2) =
   sidePt s0.2 s0.1 (1 / 2) (ε * len0) := fun ε => by
   have hl0r : eNorm (s0.2 - s0.1) ≠ 0 := hl0_pos.ne'
   simp only [sidePt,unitC,toC_sub,rightNorm,toC,fromC,eNorm_sub_comm s0.1 s0.2]
   dsimp only [len0]
   ext<;>simp<;>field_simp [hl0r]<;>ring
  have hno_sw_in_γ : s0.swap ∉ cycleSegs γ → ∀ s ∈ cycleSegs γ,s ≠ s0 →
   ¬ onSeg ((s0.1.1 + s0.2.1) / 2,(s0.1.2 + s0.2.2) / 2) s.1 s.2 := fun hnosw s hs hns =>
   hmid_not_other_seg s hs hns (fun h => hnosw (h ▸ hs))
  have hnot_other_dart : ∀ e : PDart H,e ≠ d → e ≠ d.rev →
   s0 ∉ pathSegs (D.poly e) ∧ s0.swap ∉ pathSegs (D.poly e) := fun e h1 h2 => by
   have hmid_d : s0.1 + (1 / 2 : ℝ) • (s0.2 - s0.1) ∈ pathSet (D.poly d) :=
    Set.mem_biUnion (List.getElem_mem h0d)
     ⟨1 / 2,1 / 2,by norm_num,by norm_num,by norm_num,by ext<;>simp<;>ring⟩
   have hmid_not_vtx : ∀ u : Fin m,s0.1 + (1 / 2 : ℝ) • (s0.2 - s0.1) ≠ D.pos u := fun u hu => by
    have hm_d_len : 2 ≤ (pathSegs (D.poly d)).length := by
     rw [pathSegs_length];have := D.poly_len d;omega
    have hx_ne1 : s0.1 + (1 / 2 : ℝ) • (s0.2 - s0.1) ≠ s0.1 := by
     intro h;apply hs0_ne;ext<;>[have := congrArg Prod.fst h;have := congrArg Prod.snd h]<;>simp at this<;>linarith
    have hx_ne2 : s0.1 + (1 / 2 : ℝ) • (s0.2 - s0.1) ≠ s0.2 := by
     intro h;apply hs0_ne;ext<;>[have := congrArg Prod.fst h;have := congrArg Prod.snd h]<;>simp at this<;>linarith
    have hx_si : onSeg (s0.1 + (1 / 2 : ℝ) • (s0.2 - s0.1)) s0.1 s0.2 :=
     ⟨1 / 2,1 / 2,by norm_num,by norm_num,by norm_num,by ext<;>simp<;>ring⟩
    by_cases hu1 : u = d.1.1
    · subst hu1;exact hx_ne1 (hu.trans hs0_1.symm)
    · by_cases hu2 : u = d.1.2
      · subst hu2
        have hlp : D.pos d.1.2 = (pathSegs (D.poly d))[(pathSegs (D.poly d)).length - 1].2 := by
         rw [pathSegs_getElem _ _ (by omega)]
         have hh := D.poly_last d
         rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by have := D.poly_len d;omega)),List.getLast_eq_getElem] at hh
         have hidx : (pathSegs (D.poly d)).length - 1 + 1 = (D.poly d).length - 1 := by
          have := D.poly_len d;rw [pathSegs_length];omega
         rw [← Option.some.inj hh];congr 1;exact hidx.symm
        have hlast_on : onSeg (D.pos d.1.2) (pathSegs (D.poly d))[(pathSegs (D.poly d)).length - 1].1
         (pathSegs (D.poly d))[(pathSegs (D.poly d)).length - 1].2 := by
         rw [hlp];exact right_mem_segment ℝ _ _
        have ⟨_,hme⟩ := (D.poly_simple d).2.2 0 ((pathSegs (D.poly d)).length - 1) h0d (by omega) (by omega)
         _ hx_si (by rw [hu];exact hlast_on)
        exact hx_ne2 hme
      · exact D.poly_avoid_vtx d u hu1 hu2 (by rw [← hu];exact hmid_d)
   constructor<;>intro hm<;>{
    have hmid_e : s0.1 + (1 / 2 : ℝ) • (s0.2 - s0.1) ∈ pathSet (D.poly e) :=
     Set.mem_biUnion hm (by
      first
      | exact ⟨1 / 2,1 / 2,by norm_num,by norm_num,by norm_num,by ext<;>simp<;>ring⟩
      | exact (by rw [onSeg,segment_symm];exact ⟨1 / 2,1 / 2,by norm_num,by norm_num,by norm_num,by ext<;>simp<;>ring⟩))
    obtain ⟨u,hmu,_,_⟩ := D.poly_disj d e (Ne.symm h1) (fun h => h2 (by rw [h,PDart.rev_rev])) _ hmid_d hmid_e
    exact hmid_not_vtx u hmu }
  have hcnt_one : ∀ (l : List (Pt × Pt)) (x : Pt × Pt),l.Nodup → x ∈ l → l.count x = 1 := by
   intro l x hln hxm
   induction l with
   | nil => simp at hxm
   | cons a ar ih =>
     obtain ⟨han,har⟩ := List.nodup_cons.mp hln
     rcases List.mem_cons.mp hxm with rfl | hmar
     · simp [List.count_eq_zero.mpr han]
     · have : a ≠ x := fun h => han (h ▸ hmar)
       rw [List.count_cons_of_ne this,ih har hmar]
  have hnot_sw_self : s0.swap ∉ pathSegs (D.poly d) := by
   intro hm;rw [List.mem_iff_getElem] at hm;obtain ⟨j,hj,hje⟩ := hm
   have hj_ne : j ≠ 0 := fun h => by subst h;have h1 : s0.1 = s0.2 := congrArg Prod.fst hje;exact hs0_ne h1
   have ⟨_,hm1⟩ := (D.poly_simple d).2.2 0 j h0d hj (by omega) s0.1 (left_mem_segment ℝ _ _)
    (by rw [hje];exact right_mem_segment ℝ _ _)
   have ⟨_,hm2⟩ := (D.poly_simple d).2.2 0 j h0d hj (by omega) s0.2 (right_mem_segment ℝ _ _)
    (by rw [hje];exact left_mem_segment ℝ _ _)
   exact hs0_ne (hm1.trans hm2.symm)
  rcases hin with hd | hdr
  · have hs0_in : s0 ∈ cycleSegs γ := by
     rw [hsegs_eq,List.mem_flatMap];exact ⟨d,hd,List.getElem_mem h0d⟩
    have hcnt : (cycleSegs γ).count s0 = 1 := hcount_flat s0 (Or.inl rfl)
     (fun e _ h1 h2 => (hnot_other_dart e h1 h2).1)
     ⟨d,hd,Or.inl rfl,hcnt_one _ _ hnodup_ps (List.getElem_mem h0d)⟩
    have hnosw : s0.swap ∉ cycleSegs γ := by
     rw [hsegs_eq,List.mem_flatMap];rintro ⟨e,he,hse⟩
     by_cases hed : e = d
     · subst hed;exact hnot_sw_self hse
     · by_cases hedr : e = d.rev
       · exact hno_rev d hd e he (by rw [hedr,PDart.rev_rev])
       · exact (hnot_other_dart e hed hedr).2 hse
    obtain ⟨δ0,hδ0,hjp⟩ := wind_jump_sides hnh hs0_in hcnt (hno_sw_in_γ hnosw)
    refine ⟨δ0 * len0,mul_pos hδ0 hl0_pos,fun ε hε hlt => ?_⟩
    have hj := hjp (ε / len0) (div_pos hε hl0_pos) ((div_lt_iff₀ hl0_pos).mpr hlt)
    rw [hside_pos,hside_neg,div_mul_cancel₀ _ hl0_pos.ne'] at hj
    exact hj
  · have hs0r_in : s0.swap ∈ cycleSegs γ := by
     rw [hsegs_eq,List.mem_flatMap]
     refine ⟨d.rev,hdr,?_⟩
     rw [D.poly_rev d,pathSegs_reverse,List.mem_map]
     exact ⟨s0,List.mem_reverse.mpr (List.getElem_mem h0d),rfl⟩
    have hcnt : (cycleSegs γ).count s0.swap = 1 := hcount_flat s0.swap (Or.inr rfl)
     (fun e _ h1 h2 => (hnot_other_dart e h1 h2).2)
     ⟨d.rev,hdr,Or.inr rfl,by
      rw [D.poly_rev d,pathSegs_reverse]
      have hinj : Function.Injective (Prod.swap : Pt × Pt → Pt × Pt) := Prod.swap_injective
      rw [List.count_map_of_injective _ _ hinj,List.count_reverse]
      exact hcnt_one _ _ hnodup_ps (List.getElem_mem h0d)⟩
    have hnos0 : s0 ∉ cycleSegs γ := by
     rw [hsegs_eq,List.mem_flatMap];rintro ⟨e,he,hse⟩
     by_cases hed : e = d
     · exact hno_rev d.rev hdr e he (by rw [hed])
     · by_cases hedr : e = d.rev
       · subst hedr
         rw [D.poly_rev d,pathSegs_reverse,List.mem_map] at hse
         obtain ⟨t,ht,hts⟩ := hse;rw [List.mem_reverse] at ht
         have : t = s0.swap := by have := congrArg Prod.swap hts;simpa using this
         exact hnot_sw_self (this ▸ ht)
       · exact (hnot_other_dart e hed hedr).1 hse
    have hm_sw : ((s0.swap.1.1 + s0.swap.2.1) / 2,(s0.swap.1.2 + s0.swap.2.2) / 2) =
     ((s0.1.1 + s0.2.1) / 2,(s0.1.2 + s0.2.2) / 2) := by ext<;>simp<;>ring
    have hno_o : ∀ s ∈ cycleSegs γ,s ≠ s0.swap →
     ¬ onSeg ((s0.swap.1.1 + s0.swap.2.1) / 2,(s0.swap.1.2 + s0.swap.2.2) / 2) s.1 s.2 := by
     intro s hs hnsw;rw [hm_sw]
     exact hmid_not_other_seg s hs (fun h => hnos0 (h ▸ hs)) hnsw
    obtain ⟨δ0,hδ0,hjp⟩ := wind_jump_sides hnh hs0r_in hcnt hno_o
    refine ⟨δ0 * len0,mul_pos hδ0 hl0_pos,fun ε hε hlt => ?_⟩
    have hj := hjp (ε / len0) (div_pos hε hl0_pos) ((div_lt_iff₀ hl0_pos).mpr hlt)
    have hn_sw : rightNorm (s0.swap.2.1 - s0.swap.1.1,s0.swap.2.2 - s0.swap.1.2) =
     -rightNorm (s0.2.1 - s0.1.1,s0.2.2 - s0.1.2) := by ext<;>simp [rightNorm]<;>ring
    have h2_eq : ((s0.swap.1.1 + s0.swap.2.1) / 2 + (ε / len0) * -(rightNorm (s0.2.1 - s0.1.1,s0.2.2 - s0.1.2)).1,
     (s0.swap.1.2 + s0.swap.2.2) / 2 + (ε / len0) * -(rightNorm (s0.2.1 - s0.1.1,s0.2.2 - s0.1.2)).2) =
     sidePt s0.2 s0.1 (1 / 2) ε := by
     rw [show (s0.swap.1.1 + s0.swap.2.1) / 2 = (s0.1.1 + s0.2.1) / 2 by simp;ring,
      show (s0.swap.1.2 + s0.swap.2.2) / 2 = (s0.1.2 + s0.2.2) / 2 by simp;ring]
     simpa [sub_eq_add_neg,mul_neg,div_mul_cancel₀ _ hl0_pos.ne'] using hside_neg (ε / len0)
    have h1_eq : ((s0.swap.1.1 + s0.swap.2.1) / 2 - (ε / len0) * -(rightNorm (s0.2.1 - s0.1.1,s0.2.2 - s0.1.2)).1,
     (s0.swap.1.2 + s0.swap.2.2) / 2 - (ε / len0) * -(rightNorm (s0.2.1 - s0.1.1,s0.2.2 - s0.1.2)).2) =
     sidePt s0.1 s0.2 (1 / 2) ε := by
     rw [show (s0.swap.1.1 + s0.swap.2.1) / 2 = (s0.1.1 + s0.2.1) / 2 by simp;ring,
      show (s0.swap.1.2 + s0.swap.2.2) / 2 = (s0.1.2 + s0.2.2) / 2 by simp;ring]
     simpa [mul_neg,sub_neg_eq_add,div_mul_cancel₀ _ hl0_pos.ne'] using hside_pos (ε / len0)
    simp only [hm_sw,hn_sw,Prod.fst_neg,Prod.snd_neg] at hj
    rw [h2_eq,h1_eq] at hj
    exact hj.symm
 have hlo0 : 0 < (D.r / 8) / len0 := div_pos (by linarith [D.r_pos]) hl0_pos
 have hhi0 : (1 : ℝ) / 2 < 1 := by norm_num
 have hle_half : (D.r / 4) / len0 ≤ 1 / 2 := by
  rw [div_le_div_iff₀ hl0_pos (by norm_num : (0 : ℝ) < 2)];linarith
 have hlh : (D.r / 8) / len0 ≤ 1 / 2 := le_trans (div_le_div_of_nonneg_right (by linarith [D.r_pos]) hl0_pos.le) hle_half
 obtain ⟨δR,hδR,hwR⟩ := wind_const_along_strip_sub hlen_γ hnh hs0_ne hlh
  (poly_interior_avoid D γD hne hchain hwrap d h0d hlo0 hhi0)
 have hloL : (1 : ℝ) / 2 ≤ 1 - (D.r / 8) / len0 := by
  have := div_le_div_of_nonneg_right (by linarith [D.r_pos] : D.r / 8 ≤ D.r / 4) hl0_pos.le;linarith
 have hhiL_lt : 1 - (D.r / 8) / len0 < 1 := by have : 0 < (D.r / 8) / len0 := hlo0;linarith
 obtain ⟨δL,hδL,hwL⟩ := wind_const_along_strip_sub hlen_γ hnh hs0_ne.symm hloL (by
  intro s hs h1 h2 t ht hon
  have hrew : s0.2 + t • (s0.1 - s0.2) = s0.1 + (1 - t) • (s0.2 - s0.1) := by ext<;>simp<;>ring
  rw [hrew] at hon
  exact poly_interior_avoid D γD hne hchain hwrap d h0d hlo0 hhi0 s hs h2 h1 (1 - t)
   ⟨by linarith [ht.2],by linarith [ht.1]⟩ hon)
 obtain ⟨δj,hδj,hjp⟩ := hjump_s0
 set δ := min (Real.pi / 3) (min δj (min δR δL) / (D.r / 4 + 1))
 refine ⟨δ,lt_min (by linarith [Real.pi_pos]) (div_pos (lt_min hδj (lt_min hδR hδL)) (by linarith [D.r_pos])),fun θ hθ hlt => ?_⟩
 have hθ_pi : θ < Real.pi / 3 := lt_of_lt_of_le hlt (min_le_left _ _)
 have hcos_gt : (1 : ℝ) / 2 < Real.cos θ := by
  have := Real.strictAntiOn_cos (show θ ∈ Set.Icc 0 Real.pi from ⟨hθ.le,by linarith [Real.pi_pos]⟩)
   (show Real.pi / 3 ∈ Set.Icc 0 Real.pi from ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩) hθ_pi
  simpa [Real.cos_pi_div_three] using this
 have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
 have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
 set ε := (D.r / 4) * Real.sin θ
 have hε_pos : 0 < ε := mul_pos (by linarith [D.r_pos]) hsin_pos
 have hε_lt : ε < min δj (min δR δL) := by
  have h1 := lt_of_lt_of_le hlt (min_le_right _ _)
  have h2 : Real.sin θ ≤ θ := Real.sin_le hθ.le
  have h3 : θ * (D.r / 4 + 1) < min δj (min δR δL) :=
   (lt_div_iff₀ (by linarith [D.r_pos] : 0 < D.r / 4 + 1)).mp h1
  have h4 : (D.r / 4) * Real.sin θ ≤ (D.r / 4) * θ :=
   mul_le_mul_of_nonneg_left h2 (by linarith [D.r_pos])
  calc ε = (D.r / 4) * Real.sin θ := rfl
    _ ≤ (D.r / 4) * θ := h4
    _ < θ * (D.r / 4 + 1) := by linarith [hθ]
    _ < min δj (min δR δL) := h3
 have htR : (D.r / 4) * Real.cos θ / len0 ∈ Set.Icc ((D.r / 8) / len0) (1 / 2) :=
  ⟨div_le_div_of_nonneg_right (by nlinarith [D.r_pos]) hl0_pos.le,
   le_trans (div_le_div_of_nonneg_right (by nlinarith [D.r_pos]) hl0_pos.le) hle_half⟩
 have htL : 1 - (D.r / 4) * Real.cos θ / len0 ∈ Set.Icc (1 / 2) (1 - (D.r / 8) / len0) :=
  ⟨by have := le_trans (div_le_div_of_nonneg_right (by nlinarith [D.r_pos] : (D.r / 4) * Real.cos θ ≤ D.r / 4) hl0_pos.le) hle_half;linarith,
   by have := div_le_div_of_nonneg_right (by nlinarith [D.r_pos] : D.r / 8 ≤ (D.r / 4) * Real.cos θ) hl0_pos.le;linarith⟩
 have hpos_eq : nearPt D d θ = sidePt s0.2 s0.1 (1 - (D.r / 4) * Real.cos θ / len0) ε := by
  have h := nearPt_pos_eq_sidePt_last D d.rev θ
  rw [PDart.rev_rev] at h
  have hps_r := pathSegs_reverse (D.poly d);rw [← D.poly_rev d] at hps_r
  have hsl : (pathSegs (D.poly d.rev))[(pathSegs (D.poly d.rev)).length - 1]'(by rw [hps_r];simp;omega) = s0.swap := by
   have hl : (pathSegs (D.poly d.rev)).length = (pathSegs (D.poly d)).length := by rw [hps_r];simp
   simp only [hps_r,List.getElem_map,List.getElem_reverse,List.length_map,List.length_reverse]
   have : (pathSegs (D.poly d)).length - 1 - ((pathSegs (D.poly d)).length - 1) = 0 := Nat.sub_self _
   simp only [this];rfl
  simpa [hsl,eNorm_sub_comm s0.1 s0.2,len0,ε] using h
 rw [nearPt_neg_eq_sidePt D d θ,hpos_eq]
 rw [hwR ε hε_pos (lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_left _ _))) _ htR (1/2) ⟨hlh,le_rfl⟩,
  hwL ε hε_pos (lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_right _ _))) _ htL (1/2) ⟨le_rfl,hloL⟩]
 exact hjp ε hε_pos (lt_of_lt_of_le hε_lt (min_le_left _ _))
end OPGUps.PL
namespace OPGUps.Final
open OPGUps.Geom OPGUps.Enc SimpleGraph
open OPGUps.PL (PLDrawing cyclePoly cycleSegs_cyclePoly nearPt outDarts rotNext rotNext_injective rotNext_src rotNext_transitive wind_along_dart wind_cross_dart_flip wind_cross_dart_same wind_step_vertex)
open scoped Classical
lemma exists_spanning_tree {m : ℕ} {H : SimpleGraph (Fin m)} (hm : 1 ≤ m) (hconn : H.Connected) :
 ∃ T : SimpleGraph (Fin m),T ≤ H ∧ T.IsAcyclic ∧ T.Connected := by
 let acycs : Finset (SimpleGraph (Fin m)) :=
  Finset.univ.filter fun T => T ≤ H ∧ T.IsAcyclic
 have hbot : (⊥ : SimpleGraph (Fin m)) ∈ acycs := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,bot_le,?_⟩
  intro v p hp;cases p with
  | nil => exact hp.ne_nil rfl
  | cons h _ => exact h
 obtain ⟨T,hTm,hmax⟩ := Finset.exists_max_image acycs (fun G => G.edgeFinset.card) ⟨⊥,hbot⟩
 obtain ⟨hT_le,hT_acyc⟩ := (Finset.mem_filter.mp hTm).2
 have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
 refine ⟨T,hT_le,hT_acyc,⟨?_⟩⟩
 intro u v
 by_contra hnot
 obtain ⟨p⟩ := hconn.preconnected u v
 have hex_cross' : ∀ {x y : Fin m} (q : H.Walk x y),T.Reachable u x → ¬ T.Reachable u y →
  ∃ a b : Fin m,H.Adj a b ∧ T.Reachable u a ∧ ¬ T.Reachable u b := by
  intro x y q hx hy
  induction q with
  | nil => exact absurd hx hy
  | @cons x w y hxw qr ih =>
    by_cases hw : T.Reachable u w
    · exact ih hw hy
    · exact ⟨x,w,hxw,hx,hw⟩
 obtain ⟨a,b,hab,hua,hnb⟩ := hex_cross' p (SimpleGraph.Reachable.refl u) hnot
 let T' : SimpleGraph (Fin m) := T ⊔ SimpleGraph.fromEdgeSet {s(a,b)}
 have hT'_le : T' ≤ H := by
  intro x y hxy
  rcases hxy with h1 | ⟨h2,_⟩
  · exact hT_le h1
  · change s(x,y) ∈ ({s(a,b)} : Set (Sym2 (Fin m))) at h2
    rw [Set.mem_singleton_iff] at h2
    rcases Sym2.eq_iff.mp h2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hab
    · exact hab.symm
 have hnot_reach_ab : ¬ T.Reachable a b := fun hr => hnb (hua.trans hr)
 have hT'_acyc : T'.IsAcyclic := by
  intro x c hc
  have hlift : ∀ {p1 p2 : Fin m} (w : T'.Walk p1 p2),s(a,b) ∉ w.edges → T.Reachable p1 p2 := by
   intro p1 p2 w hno
   induction w with
   | nil => exact SimpleGraph.Reachable.refl _
   | @cons p1 q p2 hpq qr ihw =>
     have hne : s(p1,q) ≠ s(a,b) := fun h => hno (by simp [h])
     have hTpq : T.Adj p1 q := by
      rcases hpq with h1 | ⟨h2,_⟩
      · exact h1
      · change s(p1,q) ∈ ({s(a,b)} : Set (Sym2 (Fin m))) at h2
        rw [Set.mem_singleton_iff] at h2;exact absurd h2 hne
     exact hTpq.reachable.trans (ihw fun h => hno (by simp [h]))
  have hnot_ab : s(a,b) ∉ c.edges := by
   intro hmem
   have hT_ab : ∀ {p1 p2 : Fin m} (w : T'.Walk p1 p2),w.edges.Nodup → s(a,b) ∈ w.edges →
    (T.Reachable p1 a ∧ T.Reachable b p2) ∨ (T.Reachable p1 b ∧ T.Reachable a p2) := by
    intro p1 p2 w hnd hm
    induction w with
    | nil => simp at hm
    | @cons u v z huv qr ih =>
      rw [SimpleGraph.Walk.edges_cons,List.nodup_cons] at hnd
      rw [SimpleGraph.Walk.edges_cons,List.mem_cons] at hm
      rcases hm with heq | hqr
      · have hrest : T.Reachable v z := hlift qr (heq ▸ hnd.1)
        rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact Or.inl ⟨SimpleGraph.Reachable.refl _,hrest⟩
        · exact Or.inr ⟨SimpleGraph.Reachable.refl _,hrest⟩
      · have hne : s(u,v) ≠ s(a,b) := fun h => hnd.1 (h ▸ hqr)
        have hTuv : T.Adj u v := by
         rcases huv with h1 | ⟨h2,_⟩
         · exact h1
         · change s(u,v) ∈ ({s(a,b)} : Set (Sym2 (Fin m))) at h2
           rw [Set.mem_singleton_iff] at h2;exact absurd h2 hne
        rcases ih hnd.2 hqr with ⟨h1,h2⟩ | ⟨h1,h2⟩
        · exact Or.inl ⟨hTuv.reachable.trans h1,h2⟩
        · exact Or.inr ⟨hTuv.reachable.trans h1,h2⟩
   rcases hT_ab c hc.edges_nodup hmem with ⟨h1,h2⟩ | ⟨h1,h2⟩
   · exact hnot_reach_ab (h1.symm.trans h2.symm)
   · exact hnot_reach_ab (h2.trans h1)
  have hlift_cyc : ∀ {p1 p2 : Fin m} (w : T'.Walk p1 p2),s(a,b) ∉ w.edges →
   ∃ w' : T.Walk p1 p2,w'.edges = w.edges ∧ w'.support = w.support := by
   intro p1 p2 w hno
   induction w with
   | nil => exact ⟨.nil,rfl,rfl⟩
   | @cons p1 q p2 hpq qr ihw =>
     have hne : s(p1,q) ≠ s(a,b) := fun h => hno (by simp [h])
     have hTpq : T.Adj p1 q := by
      rcases hpq with h1 | ⟨h2,_⟩
      · exact h1
      · change s(p1,q) ∈ ({s(a,b)} : Set (Sym2 (Fin m))) at h2
        rw [Set.mem_singleton_iff] at h2;exact absurd h2 hne
     obtain ⟨qr',he,hs⟩ := ihw fun h => hno (by simp [h])
     exact ⟨.cons hTpq qr',by simp [he],by simp [hs]⟩
  obtain ⟨c',he,hs⟩ := hlift_cyc c hnot_ab
  have hne' : c' ≠ .nil := fun h => hc.ne_nil (by
   have := congrArg List.length he;rw [h,SimpleGraph.Walk.edges_nil,List.length_nil] at this
   cases c with | nil => rfl | cons _ _ => simp at this)
  have htr' : c'.IsTrail := ⟨by rw [he];exact hc.edges_nodup⟩
  exact hT_acyc c' ⟨⟨htr',hne'⟩,by rw [hs];exact hc.support_nodup⟩
 have hT'_mem : T' ∈ acycs := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT'_le,hT'_acyc⟩
 have hsub : T.edgeFinset ⊂ T'.edgeFinset := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro e he;rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono (le_sup_left : T ≤ T') he
  · intro heq
    have hmem' : s(a,b) ∈ T'.edgeFinset := by
     rw [SimpleGraph.mem_edgeFinset]
     exact Or.inr ⟨show s(a,b) ∈ ({s(a,b)} : Set (Sym2 (Fin m))) from Set.mem_singleton _,hab.ne⟩
    rw [← heq,SimpleGraph.mem_edgeFinset] at hmem'
    exact hnot_reach_ab hmem'.reachable
 have hlt := Finset.card_lt_card hsub
 have hle := hmax T' hT'_mem
 exact absurd hlt (not_lt.mpr (by convert hle))
lemma exists_leaf {V : Type} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
 (hacyc : T.IsAcyclic) (hconn : T.Connected) (hcard : 2 ≤ Fintype.card V) :
 ∃ (w p : V),T.Adj w p ∧ ∀ x : V,T.Adj w x → x = p := by
 have hpair : ∃ u v : V,u ≠ v := by
  by_contra hall;push Not at hall
  have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr (fun a b => hall a b)
  omega
 obtain ⟨u0,v0,huv0⟩ := hpair
 have hmax_len : ∃ len : ℕ,1 ≤ len ∧
  (∃ u v : V,∃ p : T.Path u v,p.1.length = len) ∧
  (∀ u v : V,∀ p : T.Path u v,p.1.length ≤ len) := by
  let lens : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun k =>
   ∃ u v : V,∃ p : T.Path u v,p.1.length = k
  have hbd : ∀ (u v : V) (p : T.Path u v),p.1.length ≤ Fintype.card V := fun u v p => by
   have := p.2.support_nodup.length_le_card
   rw [SimpleGraph.Walk.length_support] at this;omega
  obtain ⟨q0⟩ := hconn.preconnected u0 v0
  have hq0_pos : 1 ≤ q0.toPath.1.length := by
   have hne0 : ∀ {a b : V} (w : T.Walk a b),w.length = 0 → a = b := fun w hw => by
    cases w with
    | nil => rfl
    | cons _ _ => simp at hw
   by_contra h0;exact huv0 (hne0 q0.toPath.1 (by omega))
  have hne : lens.Nonempty := ⟨q0.toPath.1.length,Finset.mem_filter.mpr
   ⟨Finset.mem_range.mpr (by have := hbd u0 v0 q0.toPath;omega),u0,v0,q0.toPath,rfl⟩⟩
  let len := lens.max' hne
  have hm := (Finset.mem_filter.mp (Finset.max'_mem lens hne)).2
  have hq0_le : q0.toPath.1.length ≤ len := Finset.le_max' lens _ (Finset.mem_filter.mpr
   ⟨Finset.mem_range.mpr (by have := hbd u0 v0 q0.toPath;omega),u0,v0,q0.toPath,rfl⟩)
  exact ⟨len,le_trans hq0_pos hq0_le,hm,fun u v p =>
   Finset.le_max' lens _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbd u v p;omega),u,v,p,rfl⟩)⟩
 obtain ⟨len,hlen1,⟨w,v,p,hp_len⟩,hmax⟩ := hmax_len
 cases hp : p.1 with
 | nil => simp [hp] at hp_len;omega
 | @cons _ p0 _ hwp0 rest =>
   refine ⟨w,p0,hwp0,fun x hwx => ?_⟩
   by_contra hxp
   by_cases hx_in : x ∈ p.1.support
   ·
    have hx_rest : x ∈ rest.support := by
     rw [hp,SimpleGraph.Walk.support_cons,List.mem_cons] at hx_in
     exact hx_in.resolve_left hwx.ne.symm
    let pref := rest.takeUntil x hx_rest
    have hpref_path : pref.IsPath := by
     have hnd := p.2.support_nodup;rw [hp,SimpleGraph.Walk.support_cons,List.nodup_cons] at hnd
     have hrest_p : rest.IsPath := SimpleGraph.Walk.IsPath.mk' hnd.2
     exact hrest_p.takeUntil hx_rest
    have hnot_wx : s(w,x) ∉ (SimpleGraph.Walk.cons hwp0 pref).edges := by
     rw [SimpleGraph.Walk.edges_cons,List.mem_cons]
     push Not
     refine ⟨fun h => ?_,fun h => ?_⟩
     · simp only [Sym2.eq,Sym2.rel_iff',Prod.mk.injEq,Prod.swap_prod_mk] at h
       rcases h with ⟨_,h2⟩ | ⟨_,h2⟩
       · exact hxp h2
       · exact hwx.ne h2.symm
     · have hw_in : w ∈ pref.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges _ h
       have hw_r : w ∈ rest.support := SimpleGraph.Walk.support_takeUntil_subset_support rest hx_rest hw_in
       have hnd := p.2.support_nodup;rw [hp,SimpleGraph.Walk.support_cons,List.nodup_cons] at hnd
       exact hnd.1 hw_r
    have hpath_w : (SimpleGraph.Walk.cons hwp0 pref).IsPath := by
     refine SimpleGraph.Walk.IsPath.cons hpref_path ?_
     intro hw_in
     have hw_r : w ∈ rest.support := SimpleGraph.Walk.support_takeUntil_subset_support rest hx_rest hw_in
     have hnd := p.2.support_nodup
     rw [hp,SimpleGraph.Walk.support_cons,List.nodup_cons] at hnd
     exact hnd.1 hw_r
    have hcyc : (SimpleGraph.Walk.cons hwx.symm (SimpleGraph.Walk.cons hwp0 pref)).IsCycle := by
     exact (SimpleGraph.Walk.cons_isCycle_iff _ _).mpr ⟨hpath_w,by rwa [Sym2.eq_swap]⟩
    exact hacyc _ hcyc
   ·
    let p' : T.Path x v := ⟨SimpleGraph.Walk.cons hwx.symm p.1,SimpleGraph.Walk.IsPath.cons p.2 hx_in⟩
    have := hmax x v p'
    simp [p',hp_len] at this
noncomputable def skipRot {V : Type} [Fintype V] {H : SimpleGraph V}
 (rot : Equiv.Perm (PDart H)) (hsrc : ∀ d,(rot d).1.1 = d.1.1)
 (htrans : ∀ d1 d2 : PDart H,d1.1.1 = d2.1.1 → ∃ k : ℕ,(rot ^ k) d1 = d2)
 (P : PDart H → Prop) (hP_some : ∀ d,∃ k : ℕ,1 ≤ k ∧ P ((rot ^ k) d)) :
 {d : PDart H // P d} → {d : PDart H // P d} :=
 fun d =>
  let k := Nat.find (hP_some d.1)
  ⟨(rot ^ k) d.1,(Nat.find_spec (hP_some d.1)).2⟩
theorem tree_euler_cycle {V : Type} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
 (hacyc : T.IsAcyclic) (hconn : T.Connected) (hcard : 2 ≤ Fintype.card V)
 (rot : Equiv.Perm (PDart T)) (hsrc : ∀ d,(rot d).1.1 = d.1.1)
 (htrans : ∀ d1 d2 : PDart T,d1.1.1 = d2.1.1 → ∃ k : ℕ,(rot ^ k) d1 = d2) :
 ∃ LT : List (PDart T),
  LT.Nodup ∧ (∀ d : PDart T,d ∈ LT) ∧
  (∀ d ∈ LT,nextOf LT d = rot d.rev) ∧
  NonCrossing PDart.rev LT := by
 induction hn : Fintype.card V using Nat.strong_induction_on generalizing V T rot with
 | _ m ih =>
   by_cases hm2 : m = 2
   ·
    obtain ⟨w,p,hwp,honly⟩ := exists_leaf hacyc hconn hcard
    let d1 : PDart T := ⟨(w,p),hwp⟩
    let d2 : PDart T := d1.rev
    have hV_pair : ∀ x : V,x = w ∨ x = p := by
     intro x
     by_contra h;push Not at h
     have hlt : ({w,p} : Finset V).card ≤ 2 := Finset.card_le_two
     have hx_in : x ∉ ({w,p} : Finset V) := by simp [h.1,h.2]
     have h3 : 3 ≤ (insert x {w,p} : Finset V).card := by
      rw [Finset.card_insert_of_notMem hx_in,Finset.card_pair hwp.ne]
     have := Finset.card_le_univ (insert x {w,p})
     omega
    have hall_d : ∀ d : PDart T,d = d1 ∨ d = d2 := fun d => by
     rcases hV_pair d.1.1 with h1 | h1<;>rcases hV_pair d.1.2 with h2 | h2
     · exact absurd (h1.trans h2.symm) d.2.ne
     · exact Or.inl (Subtype.ext (Prod.ext h1 h2))
     · exact Or.inr (Subtype.ext (Prod.ext h1 h2))
     · exact absurd (h1.trans h2.symm) d.2.ne
    have hrot_d1 : rot d1 = d1 := by
     rcases hall_d (rot d1) with h | h;· exact h
     exfalso;have := hsrc d1;rw [h] at this;exact hwp.ne this.symm
    have hrot_d2 : rot d2 = d2 := by
     rcases hall_d (rot d2) with h | h
     · exfalso;have := hsrc d2;rw [h] at this;exact hwp.ne this
     · exact h
    have hnd : ([d1,d2] : List (PDart T)).Nodup := by simp [d2,(PDart.rev_ne d1).symm]
    refine ⟨[d1,d2],hnd,fun d => by rcases hall_d d with rfl | rfl<;>simp,?_,?_⟩
    · intro d hd;simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl | rfl
      · unfold nextOf;simp [hnd,d2,hrot_d2,(PDart.rev_ne d1).symm]
      · unfold nextOf;simp [d2,hrot_d1,(PDart.rev_ne d1).symm]
    · refine ⟨hnd,fun d hd => by rcases List.mem_cons.mp hd with rfl | h<;>[simp [d2];(simp at h;subst h;simp [d2])],
       fun d _ => PDart.rev_rev d,fun d _ => PDart.rev_ne d,?_⟩
      intro i j k l hi hj hk hl hij hjk hkl;simp at hl;omega
   have hm3 : 3 ≤ m := by omega
   obtain ⟨w,p,hwp,honly⟩ := exists_leaf hacyc hconn hcard
   let V' := {x : V // x ≠ w}
   let T' : SimpleGraph V' := T.induce {x : V | x ≠ w}
   have hcard' : Fintype.card V' = m - 1 := by
    have := Fintype.card_subtype_compl (fun x : V => x = w)
    simp only [Fintype.card_unique] at this;rw [← hn];exact this
   have hT'_acyc : T'.IsAcyclic := by
    intro x c hc
    let emb : T' →g T := SimpleGraph.Embedding.induce {x : V | x ≠ w} |>.toHom
    have hinj : Function.Injective emb := Subtype.val_injective
    have hce : (c.map emb).IsCycle := hc.map hinj
    exact hacyc _ hce
   have hT'_conn : T'.Connected := by
    have : Nonempty V' := ⟨⟨p,hwp.ne.symm⟩⟩
    refine ⟨?_⟩
    intro ⟨a,ha⟩ ⟨b,hb⟩
    obtain ⟨q⟩ := hconn.preconnected a b
    let qp := q.toPath
    have hw_not : w ∉ qp.1.support := by
     intro hw
     have hno_mid : ∀ {u v : V} (r : T.Walk u v),r.IsPath → u ≠ w → v ≠ w → w ∉ r.support := by
      intro u v r hrp hu hv hw'
      induction r with
      | nil => rw [SimpleGraph.Walk.support_nil,List.mem_singleton] at hw';exact hu hw'.symm
      | @cons u1 z v1 huz rest ih =>
        have hnd := hrp.support_nodup
        rw [SimpleGraph.Walk.support_cons,List.nodup_cons] at hnd
        have hw_r : w ∈ rest.support := by
         rw [SimpleGraph.Walk.support_cons,List.mem_cons] at hw';exact hw'.resolve_left (Ne.symm hu)
        have hrest_p : rest.IsPath := SimpleGraph.Walk.IsPath.mk' hnd.2
        cases rest with
        | nil => rw [SimpleGraph.Walk.support_nil,List.mem_singleton] at hw_r;exact hv hw_r.symm
        | @cons _ z2 v2 hz12 r2 =>
          by_cases hz : z = w
          · subst hz
            have h1p : u1 = p := honly u1 huz.symm
            have h3p : z2 = p := honly z2 hz12
            exact hnd.1 (by rw [SimpleGraph.Walk.support_cons,List.mem_cons];exact Or.inr (by rw [h1p,← h3p];exact SimpleGraph.Walk.start_mem_support r2))
          · exact ih hrest_p hz hv hw_r
     exact hno_mid qp.1 qp.2 ha hb hw
    have hpull : ∀ {u v : V} (r : T.Walk u v),w ∉ r.support →
     ∀ (hu : u ≠ w) (hv : v ≠ w),T'.Reachable ⟨u,hu⟩ ⟨v,hv⟩ := by
     intro u v r hno hu hv
     induction r with
     | nil => exact SimpleGraph.Reachable.refl _
     | @cons u z v huz qr ihq =>
       have hz : z ≠ w := fun h => hno (by rw [SimpleGraph.Walk.support_cons];exact List.mem_cons_of_mem _ (h ▸ SimpleGraph.Walk.start_mem_support _))
       have hadj : T'.Adj ⟨u,hu⟩ ⟨z,hz⟩ := huz
       exact hadj.reachable.trans (ihq (fun h => hno (by rw [SimpleGraph.Walk.support_cons];exact List.mem_cons_of_mem _ h)) hz hv)
    exact hpull qp.1 hw_not ha hb
   let dpw : PDart T := ⟨(p,w),hwp.symm⟩
   let dwp : PDart T := dpw.rev
   let toD : PDart T' → PDart T := fun d => ⟨(d.1.1.1,d.1.2.1),d.2⟩
   have htoD_inj : Function.Injective toD := fun a b h => by
    apply Subtype.ext;apply Prod.ext<;>apply Subtype.ext
    · exact congrArg (fun x : PDart T => x.1.1) h
    · exact congrArg (fun x : PDart T => x.1.2) h
   have htoD_ne : ∀ d : PDart T',toD d ≠ dpw ∧ toD d ≠ dwp := fun d =>
    ⟨fun h => d.1.2.2 (congrArg (fun x : PDart T => x.1.2) h),
     fun h => d.1.1.2 (congrArg (fun x : PDart T => x.1.1) h)⟩
   have hofD : ∀ x : PDart T,x ≠ dpw → x ≠ dwp → ∃ d : PDart T',toD d = x := by
    intro x h1 h2
    have hx1 : x.1.1 ≠ w := fun hw => h2 (Subtype.ext (Prod.ext hw (honly x.1.2 (hw ▸ x.2))))
    have hx2 : x.1.2 ≠ w := fun hw => h1 (Subtype.ext (Prod.ext (honly x.1.1 (hw ▸ x.2.symm)) hw))
    exact ⟨⟨(⟨x.1.1,hx1⟩,⟨x.1.2,hx2⟩),x.2⟩,Subtype.ext rfl⟩
   have hrot_dpw_ne : rot dpw ≠ dpw := by
    have hdeg : ∃ q : V,q ≠ w ∧ T.Adj p q := by
     have : ∃ x : V,x ≠ w ∧ x ≠ p := by
      have : ({w,p} : Finset V).card < (Finset.univ : Finset V).card := by
       rw [Finset.card_univ,hn];exact lt_of_le_of_lt Finset.card_le_two (by omega)
      obtain ⟨x,_,hx⟩ := Finset.exists_mem_notMem_of_card_lt_card this
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx;exact ⟨x,hx.1,hx.2⟩
     obtain ⟨x,hxw,hxp⟩ := this
     obtain ⟨q⟩ := hT'_conn.preconnected ⟨p,hwp.ne.symm⟩ ⟨x,hxw⟩
     cases q with
     | nil => exact absurd rfl hxp.symm
     | @cons _ z _ hxz _ => exact ⟨z.1,z.2,hxz⟩
    obtain ⟨q,hqw,hpq⟩ := hdeg
    let dq : PDart T := ⟨(p,q),hpq⟩
    have hdq_ne : dq ≠ dpw := fun h => hqw (congrArg (fun x : PDart T => x.1.2) h)
    obtain ⟨k,hk⟩ := htrans dpw dq rfl
    intro hfix
    have hpow : ∀ j,(rot ^ j) dpw = dpw := fun j => by
     induction j with | zero => rfl | succ j ihk => rw [pow_succ',Equiv.Perm.mul_apply,ihk,hfix]
    rw [hpow k] at hk;exact hdq_ne hk.symm
   let rotFun : PDart T' → PDart T' := fun d =>
    let y := if rot (toD d) = dpw then rot dpw else rot (toD d)
    have hy1 : y ≠ dpw := by
     dsimp [y];split_ifs with h
     · exact hrot_dpw_ne
     · exact h
    have hy2 : y ≠ dwp := by
     intro hw
     have hs : y.1.1 = p ∨ y.1.1 = d.1.1.1 := by
      dsimp [y];split_ifs with h
      · exact Or.inl (hsrc dpw)
      · exact Or.inr (hsrc (toD d))
     have hwy : y = dwp := hw
     rw [hwy] at hs
     rcases hs with hs | hs
     · exact hwp.ne hs
     · exact d.1.1.2 hs.symm
    Classical.choose (hofD y hy1 hy2)
   have hrotFun_spec : ∀ d : PDart T',toD (rotFun d) =
    if rot (toD d) = dpw then rot dpw else rot (toD d) :=
    fun d => Classical.choose_spec (hofD (if rot (toD d) = dpw then rot dpw else rot (toD d))
     (by split_ifs with h;exact hrot_dpw_ne;exact h)
     (by
      intro hw
      have hs : (if rot (toD d) = dpw then rot dpw else rot (toD d)).1.1 = p ∨
       (if rot (toD d) = dpw then rot dpw else rot (toD d)).1.1 = d.1.1.1 := by
       split_ifs with h
       · exact Or.inl (hsrc dpw)
       · exact Or.inr (hsrc (toD d))
      rw [hw] at hs
      rcases hs with hs | hs
      · exact hwp.ne hs
      · exact d.1.1.2 hs.symm))
   have hrotFun_inj : Function.Injective rotFun := by
    intro d1 d2 heq
    have h := congrArg toD heq;rw [hrotFun_spec,hrotFun_spec] at h
    split_ifs at h with h1 h2 h2
    · exact htoD_inj (rot.injective (h1.trans h2.symm))
    · exact absurd (rot.injective h) (htoD_ne d2).1.symm
    · exact absurd (rot.injective h) (htoD_ne d1).1
    · exact htoD_inj (rot.injective h)
   let rot' : Equiv.Perm (PDart T') := Equiv.ofBijective rotFun (Finite.injective_iff_bijective.mp hrotFun_inj)
   have hsrc' : ∀ d : PDart T',(rot' d).1.1 = d.1.1 := fun d => by
    apply Subtype.ext
    have h := congrArg (fun x : PDart T => x.1.1) (hrotFun_spec d)
    change (toD (rotFun d)).1.1 = d.1.1.1
    rw [h];split_ifs with he
    · exact (hsrc dpw).trans ((congrArg (fun x : PDart T => x.1.1) he).symm.trans (hsrc (toD d)))
    · exact hsrc (toD d)
   have htrans' : ∀ d1 d2 : PDart T',d1.1.1 = d2.1.1 → ∃ k : ℕ,(rot' ^ k) d1 = d2 := by
    intro d1 d2 hs
    obtain ⟨k,hk⟩ := htrans (toD d1) (toD d2) (congrArg Subtype.val hs)
    have hgo : ∀ m (a : PDart T'),(rot ^ m) (toD a) = toD d2 → ∃ k',(rot' ^ k') a = d2 := by
     intro m
     induction m using Nat.strong_induction_on with
     | _ m ihm =>
       intro a h
       cases m with
       | zero => exact ⟨0,htoD_inj h⟩
       | succ m =>
         rw [pow_succ,Equiv.Perm.mul_apply] at h
         by_cases hhit : rot (toD a) = dpw
         · rw [hhit] at h
           cases m with
           | zero => simp at h;exact absurd h (htoD_ne d2).1.symm
           | succ m' =>
             rw [pow_succ,Equiv.Perm.mul_apply] at h
             have hstep : toD (rot' a) = rot dpw := by
              rw [show rot' a = rotFun a from Equiv.ofBijective_apply _ _ _,hrotFun_spec,if_pos hhit]
             obtain ⟨k',hk'⟩ := ihm m' (by omega) (rot' a) (by rwa [hstep])
             exact ⟨k' + 1,by rw [pow_succ,Equiv.Perm.mul_apply,hk']⟩
         · have hstep : toD (rot' a) = rot (toD a) := by
            rw [show rot' a = rotFun a from Equiv.ofBijective_apply _ _ _,hrotFun_spec,if_neg hhit]
           obtain ⟨k',hk'⟩ := ihm m (by omega) (rot' a) (by rwa [hstep])
           exact ⟨k' + 1,by rw [pow_succ,Equiv.Perm.mul_apply,hk']⟩
    exact hgo k d1 hk
   obtain ⟨LT',hnd',hall',hnext',hnc'⟩ :=
    ih (m - 1) (by omega) hT'_acyc hT'_conn (by omega) rot' hsrc' htrans' hcard'
   have ha_ne1 : (rot.symm dpw).rev ≠ dpw := by
    intro h;have h1 := congrArg PDart.rev h;simp [dwp] at h1
    have : (rot.symm dpw).1.1 = p := by rw [← hsrc (rot.symm dpw),Equiv.apply_symm_apply]
    rw [h1] at this;exact hwp.ne this
   have ha_ne2 : (rot.symm dpw).rev ≠ dwp := by
    intro h;have h1 := congrArg PDart.rev h;simp [dwp,dpw] at h1
    have h2 := Equiv.apply_symm_apply rot dpw
    rw [h1] at h2;exact hrot_dpw_ne h2
   obtain ⟨a',ha'⟩ := hofD (rot.symm dpw).rev ha_ne1 ha_ne2
   have hLT_eq : ∃ A B : List (PDart T),LT'.map toD = A ++ [toD a'] ++ B := by
    have hm : toD a' ∈ LT'.map toD := List.mem_map.mpr ⟨a',hall' a',rfl⟩
    rw [List.mem_iff_getElem] at hm;obtain ⟨i,hi,hget⟩ := hm
    refine ⟨(LT'.map toD).take i,(LT'.map toD).drop (i + 1),?_⟩
    rw [← hget,List.append_assoc,List.singleton_append,← List.drop_eq_getElem_cons hi,List.take_append_drop]
   obtain ⟨A,B,hsp⟩ := hLT_eq
   let LT : List (PDart T) := A ++ [toD a'] ++ [dpw,dwp] ++ B
   have hnd_L' : (LT'.map toD).Nodup := hnd'.map htoD_inj
   have hno_in_L' : dpw ∉ LT'.map toD ∧ dwp ∉ LT'.map toD := by
    constructor<;>rintro hm<;>rw [List.mem_map] at hm<;>obtain ⟨x,_,hx⟩ := hm
    · exact (htoD_ne x).1 hx
    · exact (htoD_ne x).2 hx
   have hnd_LT : LT.Nodup := by
    have h1 := List.nodup_append.mp (hsp ▸ hnd_L')
    have h2 := List.nodup_append.mp h1.1
    have hd_ne : dpw ≠ dwp := (PDart.rev_ne dpw).symm
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨h1.1,by simp [hd_ne],fun x hx y hy heq => ?_⟩,h1.2.1,fun x hx y hy heq => ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl | rfl
      · exact hno_in_L'.1 (by rw [hsp];exact List.mem_append_left B (heq ▸ hx))
      · exact hno_in_L'.2 (by rw [hsp];exact List.mem_append_left B (heq ▸ hx))
    · rcases List.mem_append.mp hx with hAB | hpair
      · exact h1.2.2 x hAB y hy heq
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hpair
        rcases hpair with rfl | rfl
        · exact hno_in_L'.1 (by rw [hsp];exact List.mem_append_right _ (heq ▸ hy))
        · exact hno_in_L'.2 (by rw [hsp];exact List.mem_append_right _ (heq ▸ hy))
   have hall_LT : ∀ d : PDart T,d ∈ LT := fun d => by
    by_cases h1 : d = dpw;· subst h1;simp [LT]
    by_cases h2 : d = dwp;· subst h2;simp [LT]
    obtain ⟨d',rfl⟩ := hofD d h1 h2
    have hm : toD d' ∈ A ++ [toD a'] ++ B := hsp ▸ List.mem_map.mpr ⟨d',hall' d',rfl⟩
    simp only [List.mem_append,List.mem_singleton] at hm
    rcases hm with (hA | hd_eq) | hB<;>simp [LT, *]
   have hrot_w : rot dwp = dwp := by
    have hs := hsrc dwp
    have h2 : T.Adj (rot dwp).1.1 (rot dwp).1.2 := (rot dwp).2
    rw [hs] at h2
    have : (rot dwp).1.2 = p := honly _ h2
    exact Subtype.ext (Prod.ext hs this)
   have hnext_LT : ∀ d ∈ LT,nextOf LT d = rot d.rev := by
    intro d _
    have hlen_LT : LT.length = A.length + 1 + 2 + B.length := by simp [LT];omega
    have hlen_L' : (LT'.map toD).length = A.length + 1 + B.length := by rw [hsp];simp;omega
    have hidx_a : LT[A.length]'(by omega) = toD a' := by
     simp [LT,List.getElem_append_left,List.getElem_append_right]
    have hidx_pw : LT[A.length + 1]'(by omega) = dpw := by
     simp [LT,List.getElem_append_left,List.getElem_append_right]
    have hidx_wp : LT[A.length + 2]'(by omega) = dwp := by
     simp [LT,List.getElem_append_left,List.getElem_append_right]
    have hnx_L'_eq : ∀ x : PDart T',nextOf (LT'.map toD) (toD x) = toD (rot' x.rev) := by
     intro x
     have hx' : nextOf LT' x = rot' x.rev := hnext' x (hall' x)
     have hmx := hall' x
     rw [List.mem_iff_getElem] at hmx
     obtain ⟨i,hi,hgi⟩ := hmx
     have hi' : i < (LT'.map toD).length := by simp [hi]
     have hmap_i : (LT'.map toD)[i]'hi' = toD x := by simp [hgi]
     have hmap_nx : (LT'.map toD)[(i + 1) % (LT'.map toD).length]'(Nat.mod_lt _ (by omega)) =
      toD (LT'[(i + 1) % LT'.length]'(Nat.mod_lt _ (by omega))) := by
      simp only [List.length_map,List.getElem_map]
     have hx_val : LT'[(i + 1) % LT'.length]'(Nat.mod_lt _ (by omega)) = rot' x.rev := by
      rw [← hx'];exact (nextOf_at hnd' hi hgi rfl).symm
     exact nextOf_at hnd_L' hi' hmap_i (hmap_nx.trans (congrArg toD hx_val))
    by_cases h1 : d = toD a'
    · subst h1
      have hmod : (A.length + 1) % LT.length = A.length + 1 := Nat.mod_eq_of_lt (by omega)
      have hy : LT[(A.length + 1) % LT.length]'(Nat.mod_lt _ (by omega)) = dpw := by
       simp only [hmod];exact hidx_pw
      rw [nextOf_at hnd_LT (by omega) hidx_a hy,ha',PDart.rev_rev,Equiv.apply_symm_apply]
    · by_cases h2 : d = dpw
      · subst h2
        have hmod : (A.length + 1 + 1) % LT.length = A.length + 2 := Nat.mod_eq_of_lt (by omega)
        have hy : LT[(A.length + 1 + 1) % LT.length]'(Nat.mod_lt _ (by omega)) = dwp := by
         simp only [hmod];exact hidx_wp
        rw [nextOf_at hnd_LT (by omega) hidx_pw hy,hrot_w]
      · by_cases h3 : d = dwp
        · subst h3
          have hwrap_eq : LT[(A.length + 2 + 1) % LT.length]'(Nat.mod_lt _ (by omega)) =
           (LT'.map toD)[(A.length + 1) % (LT'.map toD).length]'(Nat.mod_lt _ (by omega)) := by
           by_cases hB : B ≠ []
           · have hBp : 0 < B.length := List.length_pos_iff.mpr hB
             have hm1 : (A.length + 2 + 1) % LT.length = A.length + 3 := Nat.mod_eq_of_lt (by omega)
             have hm2 : (A.length + 1) % (LT'.map toD).length = A.length + 1 := Nat.mod_eq_of_lt (by omega)
             simp only [hm1,hm2]
             simp only [LT,hsp]
             rw [List.getElem_append_right (show (A ++ [toD a'] ++ [dpw,dwp]).length ≤ A.length + 3 by simp),
              List.getElem_append_right (show (A ++ [toD a']).length ≤ A.length + 1 by simp)]
             congr 1;simp
           · have hBl : B.length = 0 := by simp [not_not.mp hB]
             have hm1 : (A.length + 2 + 1) % LT.length = 0 := by
              rw [show A.length + 2 + 1 = LT.length by omega,Nat.mod_self]
             have hm2 : (A.length + 1) % (LT'.map toD).length = 0 := by
              rw [show A.length + 1 = (LT'.map toD).length by omega,Nat.mod_self]
             simp only [hm1,hm2]
             by_cases hA : A ≠ []
             · have hAp : 0 < A.length := List.length_pos_iff.mpr hA
               simp [LT,hsp,List.getElem_append_left hAp]
             · have hAl : A.length = 0 := by simp [not_not.mp hA]
               simp [LT,hsp,List.getElem_append_right,hAl]
          rw [nextOf_at hnd_LT (by omega) hidx_wp hwrap_eq]
          have hia : (LT'.map toD)[A.length]'(by omega) = toD a' := by
           simp [hsp,List.getElem_append_left,List.getElem_append_right]
          rw [← nextOf_at hnd_L' (by omega) hia rfl,hnx_L'_eq a',
           show rot' a'.rev = rotFun a'.rev from Equiv.ofBijective_apply _ _ _,hrotFun_spec]
          have hr_eq : toD a'.rev = (toD a').rev := rfl
          rw [hr_eq,ha',PDart.rev_rev,Equiv.apply_symm_apply,if_pos rfl]
          simp [dwp,PDart.rev_rev]
        · obtain ⟨d',rfl⟩ := hofD d h2 h3
          have hne_rot : rot (toD d'.rev) ≠ dpw := by
           intro h;apply h1
           have hrev : toD d' = (rot.symm dpw).rev := (congrArg PDart.rev (rot.symm_apply_eq.mpr h.symm)).symm
           exact hrev.trans ha'.symm
          have hstep : rot (toD d').rev = toD (rot' d'.rev) := by
           rw [show rot' d'.rev = rotFun d'.rev from Equiv.ofBijective_apply _ _ _,hrotFun_spec]
           rw [if_neg hne_rot];rfl
          rw [hstep,← hnx_L'_eq d']
          have hm' : toD d' ∈ A ++ [toD a'] ++ B := hsp ▸ List.mem_map.mpr ⟨d',hall' d',rfl⟩
          rw [List.mem_iff_getElem] at hm';obtain ⟨k,hk,hgk⟩ := hm'
          have hlen_sp : (A ++ [toD a'] ++ B).length = A.length + 1 + B.length := by simp;omega
          have hk' : k < (LT'.map toD).length := by omega
          have hkne : k ≠ A.length := fun heq => h1 (by
           rw [← hgk];simp [heq,List.getElem_append_left,List.getElem_append_right])
          have h1L' : (LT'.map toD)[k]'hk' = toD d' := by
           simp only [hsp];exact hgk
          by_cases hkA : k < A.length
          · have hk1 : k + 1 < A.length ∨ k + 1 = A.length := by omega
            have h1L : LT[k]'(by omega) = toD d' := by
             have hA1 : LT[k]'(by omega) = A[k]'hkA := by
              simp [LT,List.getElem_append_left,hkA]
             have hA2 : (A ++ [toD a'] ++ B)[k]'hk = A[k]'hkA := by
              simp [List.getElem_append_left,hkA]
             exact hA1.trans (hA2.symm.trans hgk)
            have hnx_eq : LT[(k + 1) % LT.length]'(Nat.mod_lt _ (by omega)) =
             (LT'.map toD)[(k + 1) % (LT'.map toD).length]'(Nat.mod_lt _ (by omega)) := by
             have hm1 : (k + 1) % LT.length = k + 1 := Nat.mod_eq_of_lt (by omega)
             have hm2 : (k + 1) % (LT'.map toD).length = k + 1 := Nat.mod_eq_of_lt (by omega)
             simp only [hm1,hm2]
             rcases hk1 with hlt' | heq'
             · simp [LT,hsp,List.getElem_append_left,hlt']
             · simp [LT,hsp,List.getElem_append_left,List.getElem_append_right,heq']
            rw [nextOf_at hnd_LT (by omega) h1L hnx_eq,nextOf_at hnd_L' hk' h1L' rfl]
          · have hkB : A.length + 1 ≤ k := by omega
            have hkB' : k - (A.length + 1) < B.length := by omega
            have h1L : LT[k + 2]'(by omega) = toD d' := by
             have hB1 : LT[k + 2]'(by omega) = B[k - (A.length + 1)]'hkB' := by
              simp only [LT]
              rw [List.getElem_append_right (show (A ++ [toD a'] ++ [dpw,dwp]).length ≤ k + 2 by simp;omega)]
              congr 1;simp
             have hB2 : (A ++ [toD a'] ++ B)[k]'hk = B[k - (A.length + 1)]'hkB' := by
              rw [List.getElem_append_right (show (A ++ [toD a']).length ≤ k by simp;omega)]
              congr 1;simp
             exact hB1.trans (hB2.symm.trans hgk)
            have hnx_eq : LT[(k + 2 + 1) % LT.length]'(Nat.mod_lt _ (by omega)) =
             (LT'.map toD)[(k + 1) % (LT'.map toD).length]'(Nat.mod_lt _ (by omega)) := by
             by_cases hlast : k + 1 < (LT'.map toD).length
             · have hm1 : (k + 2 + 1) % LT.length = k + 3 := Nat.mod_eq_of_lt (by omega)
               have hm2 : (k + 1) % (LT'.map toD).length = k + 1 := Nat.mod_eq_of_lt hlast
               simp only [hm1,hm2]
               simp only [LT,hsp]
               rw [List.getElem_append_right (show (A ++ [toD a'] ++ [dpw,dwp]).length ≤ k + 3 by simp;omega),
                List.getElem_append_right (show (A ++ [toD a']).length ≤ k + 1 by simp;omega)]
               congr 1;simp
             · have hm1 : (k + 2 + 1) % LT.length = 0 := by
                rw [show k + 2 + 1 = LT.length by omega,Nat.mod_self]
               have hm2 : (k + 1) % (LT'.map toD).length = 0 := by
                rw [show k + 1 = (LT'.map toD).length by omega,Nat.mod_self]
               simp only [hm1,hm2]
               by_cases hA : A ≠ []
               · have hAp : 0 < A.length := List.length_pos_iff.mpr hA
                 simp [LT,hsp,List.getElem_append_left hAp]
               · have hAl : A.length = 0 := by simp [not_not.mp hA]
                 simp [LT,hsp,List.getElem_append_right,hAl]
            rw [nextOf_at hnd_LT (by omega) h1L hnx_eq,nextOf_at hnd_L' hk' h1L' rfl]
   have hnc_LT : NonCrossing PDart.rev LT := by
    refine ⟨hnd_LT,fun d _ => hall_LT d.rev,fun d _ => PDart.rev_rev d,fun d _ => PDart.rev_ne d,?_⟩
    intro i j k l hi hj hk hl hij hjk hkl hbad
    let p0 := A.length + 1
    have hp0_eq : LT[p0]'(by simp [LT,p0]) = dpw := by
     simp [LT,p0,List.getElem_append_left,List.getElem_append_right]
    have hp1_eq : LT[p0 + 1]'(by simp [LT,p0];omega) = dwp := by
     simp only [LT,p0]
     rw [List.getElem_append_left (by simp),List.getElem_append_right (by simp)]
     simp
    have hmap_back : ∀ m (hm : m < LT.length),m ≠ p0 → m ≠ p0 + 1 →
     ∃ m' : ℕ,∃ (hm' : m' < LT'.length),(if m < p0 then m else m - 2) = m' ∧ LT[m]'hm = toD (LT'[m']'hm') := by
     intro m hm h1 h2
     have hlen_LT : LT.length = A.length + 1 + 2 + B.length := by simp [LT];omega
     have hlen_L' : (LT'.map toD).length = A.length + 1 + B.length := by rw [hsp];simp;omega
     by_cases hlt : m < p0
     · refine ⟨m,by simp at hlen_L';omega,if_pos hlt,?_⟩
       have h1L : LT[m]'hm = (A ++ [toD a'])[m]'(by simp [p0] at hlt ⊢;omega) := by
        simp only [LT]
        rw [List.getElem_append_left (by simp [p0] at hlt ⊢;omega),
         List.getElem_append_left (by simp [p0] at hlt ⊢;omega)]
       have h1L' : (LT'.map toD)[m]'(by omega) = (A ++ [toD a'])[m]'(by simp [p0] at hlt ⊢;omega) := by
        simp only [hsp]
        rw [List.getElem_append_left (by simp [p0] at hlt ⊢;omega)]
       simpa using h1L.trans h1L'.symm
     · refine ⟨m - 2,by simp at hlen_L';omega,if_neg hlt,?_⟩
       have : LT[m]'hm = (LT'.map toD)[m - 2]'(by omega) := by
        simp only [LT,hsp]
        rw [List.getElem_append_right (by simp [p0] at hlt h1 h2 ⊢;omega),
         List.getElem_append_right (by simp [p0] at hlt h1 h2 ⊢;omega)]
        congr 1;simp;omega
       simpa using this
    have hnot_p : ∀ m (hm : m < LT.length),m ≠ p0 → m ≠ p0 + 1 → LT[m]'hm ≠ dpw ∧ LT[m]'hm ≠ dwp := by
     intro m hm h1 h2;obtain ⟨m',hm',_,heq⟩ := hmap_back m hm h1 h2;rw [heq];exact htoD_ne _
    have hne_p : ∀ m,(m = i ∨ m = j ∨ m = k ∨ m = l) → m ≠ p0 ∧ m ≠ p0 + 1 := by
     have hchk : ∀ a b (ha : a < LT.length) (hb : b < LT.length),LT[b] = (LT[a]).rev →
      (a = p0 ↔ b = p0 + 1) ∧ (a = p0 + 1 ↔ b = p0) := by
      intro a b ha hb hrev
      constructor<;>constructor<;>intro h
      · subst h;rw [hp0_eq] at hrev
        exact (List.Nodup.getElem_inj_iff hnd_LT).mp (hrev.trans hp1_eq.symm)
      · subst h;rw [hp1_eq] at hrev
        have h0 := congrArg PDart.rev hrev;rw [PDart.rev_rev] at h0
        exact (List.Nodup.getElem_inj_iff hnd_LT).mp (h0.symm.trans hp0_eq.symm)
      · subst h;rw [hp1_eq] at hrev
        have h0 : dwp.rev = dpw := PDart.rev_rev dpw;rw [h0] at hrev
        exact (List.Nodup.getElem_inj_iff hnd_LT).mp (hrev.trans hp0_eq.symm)
      · subst h;rw [hp0_eq] at hrev
        have h0 := congrArg PDart.rev hrev;rw [PDart.rev_rev] at h0
        exact (List.Nodup.getElem_inj_iff hnd_LT).mp (h0.symm.trans hp1_eq.symm)
     have cik := hchk i k hi hk hbad.1
     have cjl := hchk j l hj hl hbad.2
     rintro m (rfl | rfl | rfl | rfl)<;>constructor<;>intro h<;>{
      first
      | (have := cik.1.mp h;omega)
      | (have := cik.2.mp h;omega)
      | (have := cjl.1.mp h;omega)
      | (have := cjl.2.mp h;omega)
      | (have := cik.1.mpr h;omega)
      | (have := cik.2.mpr h;omega)
      | (have := cjl.1.mpr h;omega)
      | (have := cjl.2.mpr h;omega) }
    have hni := hne_p i (Or.inl rfl)
    have hnj := hne_p j (Or.inr (Or.inl rfl))
    have hnk := hne_p k (Or.inr (Or.inr (Or.inl rfl)))
    have hnl := hne_p l (Or.inr (Or.inr (Or.inr rfl)))
    obtain ⟨i',hi',hmi,hei⟩ := hmap_back i hi hni.1 hni.2
    obtain ⟨j',hj',hmj,hej⟩ := hmap_back j hj hnj.1 hnj.2
    obtain ⟨k',hk',hmk,hek⟩ := hmap_back k hk hnk.1 hnk.2
    obtain ⟨l',hl',hml,hel⟩ := hmap_back l hl hnl.1 hnl.2
    rw [hei,hek] at hbad;rw [hej,hel] at hbad
    have hbad' : LT'[k'] = (LT'[i']).rev ∧ LT'[l'] = (LT'[j']).rev :=
     ⟨htoD_inj hbad.1,htoD_inj hbad.2⟩
    exact hnc'.2.2.2.2 i' j' k' l' hi' hj' hk' hl'
     (by split_ifs at hmi hmj<;>omega) (by split_ifs at hmj hmk<;>omega) (by split_ifs at hmk hml<;>omega) hbad'
   exact ⟨LT,hnd_LT,hall_LT,hnext_LT,hnc_LT⟩
def plDrawing_comap {n m : ℕ} {G : SimpleGraph (Fin n)} (D : PLDrawing G)
 (ι : Fin m ↪ Fin n) : PLDrawing (G.comap ι) :=
 let liftD : PDart (G.comap ι) → PDart G := fun d => ⟨(ι d.1.1,ι d.1.2),d.2⟩
 { pos := fun v => D.pos (ι v)
   pos_inj := D.pos_inj.comp ι.injective
   r := D.r
   r_pos := D.r_pos
   ball_disj := fun u v hne => D.ball_disj (ι u) (ι v) (fun h => hne (ι.injective h))
   poly := fun d => D.poly (liftD d)
   rayPt := fun d => D.rayPt (liftD d)
   ray_norm := fun d => D.ray_norm (liftD d)
   ray_inj := fun d1 d2 hs hne => D.ray_inj (liftD d1) (liftD d2) (congrArg ι hs)
    (fun h => hne (Subtype.ext (Prod.ext (ι.injective (congrArg (fun x : PDart G => x.1.1) h))
     (ι.injective (congrArg (fun x : PDart G => x.1.2) h)))))
   poly_rev := fun d => D.poly_rev (liftD d)
   poly_simple := fun d => D.poly_simple (liftD d)
   poly_head := fun d => D.poly_head (liftD d)
   poly_last := fun d => D.poly_last (liftD d)
   poly_len := fun d => D.poly_len (liftD d)
   poly_first := fun d => D.poly_first (liftD d)
   poly_mid_out := fun d i hi h1 h2 u x hx => D.poly_mid_out (liftD d) i hi h1 h2 (ι u) x hx
   poly_disj := fun d1 d2 h1 h2 x hx1 hx2 => by
    have hne1 : liftD d1 ≠ liftD d2 := fun h => h1 (Subtype.ext (Prod.ext
     (ι.injective (congrArg (fun z : PDart G => z.1.1) h))
     (ι.injective (congrArg (fun z : PDart G => z.1.2) h))))
    have hne2 : liftD d1 ≠ (liftD d2).rev := fun h => h2 (Subtype.ext (Prod.ext
     (ι.injective (congrArg (fun z : PDart G => z.1.1) h))
     (ι.injective (congrArg (fun z : PDart G => z.1.2) h))))
    obtain ⟨u,hxu,hu1,hu2⟩ := D.poly_disj (liftD d1) (liftD d2) hne1 hne2 x hx1 hx2
    rcases hu1 with rfl | rfl
    · exact ⟨d1.1.1,hxu,Or.inl rfl,by rcases hu2 with h | h<;>[exact Or.inl (ι.injective h);exact Or.inr (ι.injective h)]⟩
    · exact ⟨d1.1.2,hxu,Or.inr rfl,by rcases hu2 with h | h<;>[exact Or.inl (ι.injective h);exact Or.inr (ι.injective h)]⟩
   poly_avoid_vtx := fun d u h1 h2 =>
    D.poly_avoid_vtx (liftD d) (ι u) (fun h => h1 (ι.injective h)) (fun h => h2 (ι.injective h)) }
def walkDarts {m : ℕ} {H T : SimpleGraph (Fin m)} (hT_le : T ≤ H) :
 ∀ {u v : Fin m},T.Walk u v → List (PDart H)
 | _,_,.nil => []
 | u,_,@SimpleGraph.Walk.cons _ _ _ w _ huw qr => ⟨(u,w),hT_le huw⟩ :: walkDarts hT_le qr
theorem exists_planar_tour {m : ℕ} {H : SimpleGraph (Fin m)} (hm : 1 ≤ m)
 (hconn : H.Connected) (D : PLDrawing H) :
 ∃ (T : SimpleGraph (Fin m)) (isT : PDart H → Bool) (L : List (PDart H))
  (hnd : L.Nodup) (hmem_all : ∀ d : PDart H,d ∈ L)
  (hisT : ∀ d,isT d = decide (T.Adj d.1.1 d.1.2)),
  T ≤ H ∧ T.IsAcyclic ∧ T.Connected ∧
  (∀ x ∈ L,(nextOf L x).1.1 = if isT x then x.1.2 else x.1.1) ∧
  (L.filter isT).length = 2 * (m - 1) ∧
  NonCrossing PDart.rev (L.filter isT) ∧
  NonCrossing PDart.rev (L.filter fun d => !isT d) ∧
  (∀ d1 d2 : PDart H,d1.1.1 = d2.1.1 →
   ∃ k : ℕ,(rotPerm L isT hnd (fun d _ => hmem_all d.rev) (by
    intro d;simp [hisT,PDart.rev,adj_comm]) ^ k) ⟨d1,hmem_all d1⟩ = ⟨d2,hmem_all d2⟩) := by
 obtain ⟨T,hT_le,hT_acyc,hT_conn⟩ := exists_spanning_tree hm hconn
 let isT : PDart H → Bool := fun d => decide (T.Adj d.1.1 d.1.2)
 have hrev_isT : ∀ d : PDart H,isT d.rev = isT d := fun d => by simp [isT,PDart.rev,adj_comm]
 by_cases hm1 : m = 1
 · subst hm1
   have hemp : ∀ d : PDart H,False := fun d => d.2.ne (Subsingleton.elim _ _)
   refine ⟨T,isT,[],List.nodup_nil,fun d => (hemp d).elim,fun _ => rfl,hT_le,hT_acyc,hT_conn,
    by simp,by simp,
    ⟨List.nodup_nil,by simp,by simp,by simp,by simp⟩,
    ⟨List.nodup_nil,by simp,by simp,by simp,by simp⟩,
    fun d1 _ _ => (hemp d1).elim⟩
 have hm2 : 2 ≤ m := by omega
 let rot : Equiv.Perm (PDart H) := Equiv.ofBijective (rotNext D)
  (Finite.injective_iff_bijective.mp (rotNext_injective D))
 have hrot_src : ∀ d,(rot d).1.1 = d.1.1 := rotNext_src D
 have hrot_trans : ∀ d1 d2 : PDart H,d1.1.1 = d2.1.1 → ∃ k : ℕ,(rot ^ k) d1 = d2 := by
  intro d1 d2 hs;obtain ⟨k,hk⟩ := rotNext_transitive D d1 d2 hs
  exact ⟨k,by
   have : ∀ j,(rot ^ j) d1 = (rotNext D)^[j] d1 := fun j => by
    induction j with | zero => rfl | succ j ih => rw [pow_succ',Equiv.Perm.mul_apply,ih,Function.iterate_succ_apply'];rfl
   rw [this];exact hk⟩
 have hhasT : ∀ v : Fin m,∃ d : PDart H,d.1.1 = v ∧ isT d = true := fun v => by
  have : ∃ w : Fin m,w ≠ v := by
   by_cases h0 : (⟨0,by omega⟩ : Fin m) = v
   · exact ⟨⟨1,by omega⟩,fun h => by have := congrArg Fin.val (h.trans h0.symm);dsimp at this;omega⟩
   · exact ⟨⟨0,by omega⟩,h0⟩
  obtain ⟨w,hw⟩ := this;obtain ⟨q⟩ := hT_conn.preconnected v w
  cases q with | nil => exact absurd rfl hw | @cons _ b _ hvb _ => exact ⟨⟨(v,b),hT_le hvb⟩,rfl,by simp [isT,hvb]⟩
 have hhitT : ∀ d : PDart H,∃ k : ℕ,1 ≤ k ∧ isT ((rot ^ k) d) = true := fun d => by
  obtain ⟨t,hts,htT⟩ := hhasT d.1.1
  obtain ⟨k,hk⟩ := hrot_trans (rot d) t ((hrot_src d).trans hts.symm)
  refine ⟨k + 1,by omega,?_⟩
  rw [pow_succ,Equiv.Perm.mul_apply,hk];exact htT
 let liftT : PDart T → PDart H := fun d => ⟨d.1,hT_le d.2⟩
 have hliftT_inj : Function.Injective liftT := fun a b h => Subtype.ext (congrArg (fun x : PDart H => x.1) h)
 let nextT_fn : PDart T → PDart T := fun d =>
  let k := Nat.find (hhitT (liftT d))
  let y := (rot ^ k) (liftT d)
  have hyT : T.Adj y.1.1 y.1.2 := by
   have hspec := (Nat.find_spec (hhitT (liftT d))).2
   exact of_decide_eq_true hspec
  ⟨y.1,hyT⟩
 have hnextT_spec : ∀ d : PDart T,
  liftT (nextT_fn d) = (rot ^ Nat.find (hhitT (liftT d))) (liftT d) := fun _ => rfl
 have hnextT_src : ∀ d : PDart T,(nextT_fn d).1.1 = d.1.1 := fun d => by
  have : ∀ j,((rot ^ j) (liftT d)).1.1 = d.1.1 := fun j => by
   induction j with | zero => rfl | succ j ih => rw [pow_succ',Equiv.Perm.mul_apply,hrot_src,ih]
  exact this _
 have hnextT_inj : Function.Injective nextT_fn := by
  intro d1 d2 heq
  set k1 := Nat.find (hhitT (liftT d1))
  set k2 := Nat.find (hhitT (liftT d2))
  have h1 := Nat.find_spec (hhitT (liftT d1))
  have h2 := Nat.find_spec (hhitT (liftT d2))
  have heq' : (rot ^ k1) (liftT d1) = (rot ^ k2) (liftT d2) := congrArg liftT heq
  have hmin1 : ∀ j,1 ≤ j → j < k1 → isT ((rot ^ j) (liftT d1)) = false := fun j hj hlt =>
   Bool.eq_false_iff.mpr fun h => Nat.find_min (hhitT (liftT d1)) hlt ⟨hj,h⟩
  have hmin2 : ∀ j,1 ≤ j → j < k2 → isT ((rot ^ j) (liftT d2)) = false := fun j hj hlt =>
   Bool.eq_false_iff.mpr fun h => Nat.find_min (hhitT (liftT d2)) hlt ⟨hj,h⟩
  by_cases hcmp : k1 = k2
  · rw [hcmp] at heq';exact hliftT_inj ((rot ^ k2).injective heq')
  · rcases lt_or_gt_of_ne hcmp with hlt | hgt
    · exfalso
      have hstep : (rot ^ (k2 - k1)) (liftT d2) = liftT d1 :=
       (rot ^ k1).injective (by rw [← Equiv.Perm.mul_apply,← pow_add,Nat.add_sub_cancel' hlt.le,heq'])
      have := hmin2 (k2 - k1) (by omega) (by omega)
      rw [hstep] at this
      exact absurd (show isT (liftT d1) = true from decide_eq_true d1.2) (by rw [this];decide)
    · exfalso
      have hstep : (rot ^ (k1 - k2)) (liftT d1) = liftT d2 :=
       (rot ^ k2).injective (by rw [← Equiv.Perm.mul_apply,← pow_add,Nat.add_sub_cancel' hgt.le,heq'.symm])
      have := hmin1 (k1 - k2) (by omega) (by omega)
      rw [hstep] at this
      exact absurd (show isT (liftT d2) = true from decide_eq_true d2.2) (by rw [this];decide)
 let rotT : Equiv.Perm (PDart T) := Equiv.ofBijective nextT_fn (Finite.injective_iff_bijective.mp hnextT_inj)
 have hrotT_trans : ∀ d1 d2 : PDart T,d1.1.1 = d2.1.1 → ∃ k : ℕ,(rotT ^ k) d1 = d2 := by
  intro d1 d2 hs
  obtain ⟨k,hk⟩ := hrot_trans (liftT d1) (liftT d2) hs
  have hgo : ∀ m (a : PDart T),(rot ^ m) (liftT a) = liftT d2 → ∃ k',(rotT ^ k') a = d2 := by
   intro m;induction m using Nat.strong_induction_on with
   | _ m ihm =>
     intro a ha
     by_cases h0 : m = 0
     · subst h0;exact ⟨0,hliftT_inj ha⟩
     · set ka := Nat.find (hhitT (liftT a))
       have hka_pos : 1 ≤ ka := (Nat.find_spec (hhitT (liftT a))).1
       have hka_le : ka ≤ m := Nat.find_min' (hhitT (liftT a)) ⟨by omega,by rw [ha];exact decide_eq_true d2.2⟩
       have hstep : (rot ^ (m - ka)) (liftT (rotT a)) = liftT d2 := by
        change (rot ^ (m - ka)) ((rot ^ ka) (liftT a)) = _
        rw [← Equiv.Perm.mul_apply,← pow_add,Nat.sub_add_cancel hka_le,ha]
       obtain ⟨k',hk'⟩ := ihm (m - ka) (by omega) (rotT a) hstep
       exact ⟨k' + 1,by rw [pow_succ,Equiv.Perm.mul_apply,hk']⟩
  exact hgo k d1 hk
 obtain ⟨LT_T,hLT_nd,hLT_all,hLT_next,hLT_nc⟩ :=
  tree_euler_cycle hT_acyc hT_conn (by rw [Fintype.card_fin];exact hm2) rotT hnextT_src hrotT_trans
 let LT : List (PDart H) := LT_T.map liftT
 let chordRun (t : PDart T) : List (PDart H) :=
  (List.range (Nat.find (hhitT (liftT t.rev)) - 1)).map fun j => (rot ^ (j + 1)) (liftT t.rev)
 let L : List (PDart H) := LT_T.flatMap fun t => liftT t :: chordRun t
 have hL_filterT : L.filter isT = LT := by
  have aux : ∀ (ts : List (PDart T)),(ts.flatMap fun t => liftT t :: chordRun t).filter isT = ts.map liftT := by
   intro ts;induction ts with
   | nil => simp
   | cons t tr ih =>
     simp only [List.flatMap_cons,List.filter_append,List.filter_cons_of_pos (show isT (liftT t) = true from decide_eq_true t.2),
      List.map_cons]
     have hcf : (chordRun t).filter isT = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx;rw [List.mem_map] at hx;obtain ⟨j,hj,rfl⟩ := hx
      rw [List.mem_range] at hj
      intro htr;exact Nat.find_min (hhitT (liftT t.rev)) (Nat.lt_sub_iff_add_lt.mp hj) ⟨Nat.succ_pos j,htr⟩
     rw [hcf,List.singleton_append];exact congrArg (liftT t :: ·) ih
  exact aux LT_T
 have hL_lenT : (L.filter isT).length = 2 * (m - 1) := by
  rw [hL_filterT,List.length_map]
  have : LT_T.toFinset = Finset.univ := by ext d;simp [hLT_all d]
  rw [← List.toFinset_card_of_nodup hLT_nd,this,Finset.card_univ,card_PDart_eq_two_mul]
  have htree_card : T.edgeFinset.card + 1 = m := by
   have h := SimpleGraph.IsTree.card_edgeFinset ⟨hT_conn,hT_acyc⟩
   rwa [Fintype.card_fin] at h
  omega
 have hblk_nd : ∀ t : PDart T,(liftT t :: chordRun t).Nodup := by
  intro t
  set k := Nat.find (hhitT (liftT t.rev))
  have hnot_in : liftT t ∉ chordRun t := by
   intro hx;rw [List.mem_map] at hx;obtain ⟨j,hj,heq⟩ := hx
   rw [List.mem_range] at hj
   exact Nat.find_min (hhitT (liftT t.rev)) (Nat.lt_sub_iff_add_lt.mp hj)
    ⟨Nat.succ_pos j,by rw [heq];exact decide_eq_true t.2⟩
  refine List.nodup_cons.mpr ⟨hnot_in,?_⟩
  rw [List.nodup_iff_injective_getElem]
  intro ⟨a,ha⟩ ⟨b,hb⟩ heq
  simp only [Fin.mk.injEq]
  simp only [chordRun,List.length_map,List.length_range] at ha hb
  simp only [chordRun,List.getElem_map,List.getElem_range] at heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hper : (rot ^ (b - a)) (liftT t.rev) = liftT t.rev :=
     (rot ^ (a + 1)).injective (by rw [← Equiv.Perm.mul_apply,← pow_add,show a + 1 + (b - a) = b + 1 by omega];exact heq.symm)
    have htree : isT ((rot ^ (k - (b - a))) (liftT t.rev)) = true := by
     have hk1 := (Nat.find_spec (hhitT (liftT t.rev))).2
     have hpow_eq : (rot ^ (k - (b - a))) (liftT t.rev) = (rot ^ k) (liftT t.rev) := by
      calc (rot ^ (k - (b - a))) (liftT t.rev)
          = (rot ^ (k - (b - a))) ((rot ^ (b - a)) (liftT t.rev)) := by rw [hper]
        _ = (rot ^ (k - (b - a) + (b - a))) (liftT t.rev) := by rw [← Equiv.Perm.mul_apply,← pow_add]
        _ = (rot ^ k) (liftT t.rev) := by rw [Nat.sub_add_cancel (by omega)]
     rw [hpow_eq];exact hk1
    exact Nat.find_min (hhitT (liftT t.rev)) (show k - (b - a) < k by omega) ⟨by omega,htree⟩
  · have hper : (rot ^ (a - b)) (liftT t.rev) = liftT t.rev :=
     (rot ^ (b + 1)).injective (by rw [← Equiv.Perm.mul_apply,← pow_add,show b + 1 + (a - b) = a + 1 by omega];exact heq)
    have htree : isT ((rot ^ (k - (a - b))) (liftT t.rev)) = true := by
     have hk1 := (Nat.find_spec (hhitT (liftT t.rev))).2
     have hpow_eq : (rot ^ (k - (a - b))) (liftT t.rev) = (rot ^ k) (liftT t.rev) := by
      calc (rot ^ (k - (a - b))) (liftT t.rev)
          = (rot ^ (k - (a - b))) ((rot ^ (a - b)) (liftT t.rev)) := by rw [hper]
        _ = (rot ^ (k - (a - b) + (a - b))) (liftT t.rev) := by rw [← Equiv.Perm.mul_apply,← pow_add]
        _ = (rot ^ k) (liftT t.rev) := by rw [Nat.sub_add_cancel (by omega)]
     rw [hpow_eq];exact hk1
    exact Nat.find_min (hhitT (liftT t.rev)) (show k - (a - b) < k by omega) ⟨by omega,htree⟩
 have hblk_disj : ∀ t1 t2 : PDart T,t1 ≠ t2 →
  ∀ x ∈ liftT t1 :: chordRun t1,x ∉ liftT t2 :: chordRun t2 := by
  intro t1 t2 hne x hx1 hx2
  rcases List.mem_cons.mp hx1 with rfl | hc1<;>rcases List.mem_cons.mp hx2 with h2 | hc2
  · exact hne (hliftT_inj h2)
  · rw [List.mem_map] at hc2;obtain ⟨j,hj,heq⟩ := hc2;rw [List.mem_range] at hj
    exact Nat.find_min (hhitT (liftT t2.rev)) (Nat.lt_sub_iff_add_lt.mp hj)
     ⟨Nat.succ_pos j,by rw [heq];exact decide_eq_true t1.2⟩
  · rw [List.mem_map] at hc1;obtain ⟨j,hj,heq⟩ := hc1;rw [List.mem_range] at hj
    exact Nat.find_min (hhitT (liftT t1.rev)) (Nat.lt_sub_iff_add_lt.mp hj)
     ⟨Nat.succ_pos j,by rw [heq,h2];exact decide_eq_true t2.2⟩
  · rw [List.mem_map] at hc1 hc2
    obtain ⟨j1,hj1,rfl⟩ := hc1;obtain ⟨j2,hj2,heq⟩ := hc2
    rw [List.mem_range] at hj1 hj2
    by_cases hj : j1 = j2
    · subst hj
      have hr := (rot ^ (j1 + 1)).injective heq
      exact hne (by have := congrArg PDart.rev (hliftT_inj hr);simpa using this.symm)
    · rcases lt_or_gt_of_ne hj with hlt | hgt
      · have hs : (rot ^ (j2 - j1)) (liftT t2.rev) = liftT t1.rev :=
         (rot ^ (j1 + 1)).injective (by rw [← Equiv.Perm.mul_apply,← pow_add,show j1 + 1 + (j2 - j1) = j2 + 1 by omega];exact heq)
        exact Nat.find_min (hhitT (liftT t2.rev)) (show j2 - j1 < _ by omega)
         ⟨by omega,by rw [hs];exact decide_eq_true t1.rev.2⟩
      · have hs : (rot ^ (j1 - j2)) (liftT t1.rev) = liftT t2.rev :=
         (rot ^ (j2 + 1)).injective (by rw [← Equiv.Perm.mul_apply,← pow_add,show j2 + 1 + (j1 - j2) = j1 + 1 by omega];exact heq.symm)
        exact Nat.find_min (hhitT (liftT t1.rev)) (show j1 - j2 < _ by omega)
         ⟨by omega,by rw [hs];exact decide_eq_true t2.rev.2⟩
 have hnd_L : L.Nodup := by
  have aux : ∀ (ts : List (PDart T)),ts.Nodup → (ts.flatMap fun t => liftT t :: chordRun t).Nodup := by
   intro ts hts;induction ts with
   | nil => simp
   | cons t tr ih =>
     obtain ⟨hnt,htr⟩ := List.nodup_cons.mp hts
     refine List.nodup_append.mpr ⟨hblk_nd t,ih htr,fun x hx y hy heq => ?_⟩
     change y ∈ tr.flatMap _ at hy
     rw [List.mem_flatMap] at hy;obtain ⟨t2,ht2,hyt2⟩ := hy
     exact hblk_disj t t2 (fun h => hnt (h ▸ ht2)) x hx (heq ▸ hyt2)
  exact aux LT_T hLT_nd
 have hnextL_eq : ∀ x ∈ L,nextOf L x = rot (if isT x then x.rev else x) := by
  intro x hx
  have hrot_cancel : ∀ (t : PDart T),
   (rot ^ Nat.find (hhitT (liftT t.rev))) (liftT t.rev) = liftT (nextOf LT_T t) := by
   intro t;rw [hLT_next t (hLT_all t)];exact (hnextT_spec t.rev).symm
  have hsplit_blk : ∀ (t : PDart T),t ∈ LT_T →
   ∃ P Q : List (PDart H),L = P ++ (liftT t :: chordRun t) ++ Q ∧
    (match Q with | [] => P.head? | y :: _ => some y) = some (liftT (nextOf LT_T t)) := by
   intro t ht
   have hidx : LT_T.idxOf t < LT_T.length := List.idxOf_lt_length_of_mem ht
   have hLT_sp : LT_T = LT_T.take (LT_T.idxOf t) ++ [t] ++ LT_T.drop (LT_T.idxOf t + 1) := by
    have hsp := List.take_append_drop (LT_T.idxOf t) LT_T
    rw [List.drop_eq_getElem_cons hidx,List.getElem_idxOf hidx] at hsp
    rw [List.append_assoc,List.singleton_append]
    exact hsp.symm
   refine ⟨(LT_T.take (LT_T.idxOf t)).flatMap (fun u => liftT u :: chordRun u),
    (LT_T.drop (LT_T.idxOf t + 1)).flatMap (fun u => liftT u :: chordRun u),?_,?_⟩
   · change LT_T.flatMap _ = _
     conv_lhs => rw [hLT_sp]
     simp [List.flatMap_append]
   · have hnx_t : nextOf LT_T t = LT_T[(LT_T.idxOf t + 1) % LT_T.length]'(Nat.mod_lt _ (List.length_pos_of_mem ht)) :=
      nextOf_at hLT_nd hidx (List.getElem_idxOf hidx) rfl
     rw [hnx_t]
     by_cases hlast : LT_T.idxOf t + 1 < LT_T.length
     · simp only [Nat.mod_eq_of_lt hlast]
       have hdrop : LT_T.drop (LT_T.idxOf t + 1) = LT_T[LT_T.idxOf t + 1] :: LT_T.drop (LT_T.idxOf t + 2) :=
        List.drop_eq_getElem_cons hlast
       simp only [hdrop,List.flatMap_cons];rfl
     · have heq : LT_T.idxOf t + 1 = LT_T.length := by omega
       simp only [heq,Nat.mod_self,List.drop_eq_nil_of_le (le_refl _),List.flatMap_nil]
       by_cases h0 : LT_T.idxOf t = 0
       · simp only [h0,List.take_zero,List.flatMap_nil]
         exfalso
         have hne_t : t ≠ t.rev := (PDart.rev_ne t).symm
         have h1 := List.idxOf_lt_length_of_mem (hLT_all t)
         have h2 := List.idxOf_lt_length_of_mem (hLT_all t.rev)
         have h0r : LT_T.idxOf t.rev = 0 := by omega
         have ht1 : LT_T[0]'(by omega) = t := by simpa [h0] using List.getElem_idxOf h1
         have ht2 : LT_T[0]'(by omega) = t.rev := by simpa [h0r] using List.getElem_idxOf h2
         exact hne_t (ht1.symm.trans ht2)
       · have htk_ne : LT_T.take (LT_T.idxOf t) ≠ [] := List.ne_nil_of_length_pos (by simp;omega)
         have htk : LT_T.take (LT_T.idxOf t) = LT_T[0]'(by omega) :: (LT_T.take (LT_T.idxOf t)).tail := by
          calc LT_T.take (LT_T.idxOf t)
              = (LT_T.take (LT_T.idxOf t)).head htk_ne :: (LT_T.take (LT_T.idxOf t)).tail := (List.cons_head_tail htk_ne).symm
            _ = LT_T[0]'(by omega) :: (LT_T.take (LT_T.idxOf t)).tail := by rw [List.head_eq_getElem_zero,List.getElem_take]
         rw [htk];simp
  have hmem_blk : ∃ t ∈ LT_T,x ∈ liftT t :: chordRun t := by
   change x ∈ LT_T.flatMap _ at hx;exact List.mem_flatMap.mp hx
  obtain ⟨t,ht,hxt⟩ := hmem_blk
  obtain ⟨P,Q,hLsp,hQhd⟩ := hsplit_blk t ht
  set k := Nat.find (hhitT (liftT t.rev))
  have hk_pos : 1 ≤ k := (Nat.find_spec (hhitT (liftT t.rev))).1
  have hlen_L : L.length = P.length + (1 + (chordRun t).length) + Q.length := by rw [hLsp];simp;omega
  have hclen : (chordRun t).length = k - 1 := by simp [chordRun,k]
  have hnx_at : ∀ i (hi : i < L.length),nextOf L L[i] = L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) :=
   fun i hi => nextOf_at hnd_L hi rfl rfl
  have hwrap_Q : L[(P.length + (1 + (chordRun t).length)) % L.length]'(Nat.mod_lt _ (by omega)) =
   liftT (nextOf LT_T t) := by
   have aux : ∀ (Q' : List (PDart H)),L = P ++ (liftT t :: chordRun t) ++ Q' →
    (match Q' with | [] => P.head? | y :: _ => some y) = some (liftT (nextOf LT_T t)) →
    L[(P.length + (1 + (chordRun t).length)) % L.length]'(Nat.mod_lt _ (by omega)) =
     liftT (nextOf LT_T t) := by
    intro Q' hsp' hhd'
    have hl' : L.length = P.length + (1 + (chordRun t).length) + Q'.length := by rw [hsp'];simp;omega
    cases Q' with
    | nil =>
      simp only [List.length_nil,add_zero] at hl'
      simp only [← hl',Nat.mod_self]
      cases P with
      | nil => simp at hhd'
      | cons a ar => simp at hhd';simp [hsp',hhd']
    | cons y yr =>
      simp at hhd'
      have hlt' : P.length + (1 + (chordRun t).length) < L.length := by simp at hl';omega
      simp only [Nat.mod_eq_of_lt hlt']
      calc L[P.length + (1 + (chordRun t).length)]'hlt'
          = (P ++ (liftT t :: chordRun t) ++ (y :: yr))[P.length + (1 + (chordRun t).length)]'(by simp;omega) := by
             simp only [hsp']
        _ = (y :: yr)[0]'(by simp) := by
           rw [List.getElem_append_right (by simp)]
           have hz : P.length + (1 + (chordRun t).length) - (P ++ (liftT t :: chordRun t)).length = 0 := by simp;omega
           simp only [hz]
        _ = liftT (nextOf LT_T t) := hhd'
   exact aux Q hLsp hQhd
  rcases List.mem_cons.mp hxt with rfl | hxc
  · have hget_t : L[P.length]'(by omega) = liftT t := by
     calc L[P.length]'(by omega)
         = (P ++ (liftT t :: chordRun t) ++ Q)[P.length]'(by simp) := by simp only [hLsp]
       _ = (P ++ (liftT t :: chordRun t))[P.length]'(by simp) := List.getElem_append_left (by simp)
       _ = (liftT t :: chordRun t)[0]'(by simp) := by rw [List.getElem_append_right (le_refl _)];simp
       _ = liftT t := rfl
    rw [← hget_t,hnx_at,hget_t,if_pos (show isT (liftT t) = true from decide_eq_true t.2)]
    by_cases hkr : 0 < (chordRun t).length
    · simp only [Nat.mod_eq_of_lt (show P.length + 1 < L.length by omega)]
      have : L[P.length + 1]'(by omega) = (chordRun t)[0]'hkr := by
       calc L[P.length + 1]'(by omega)
           = (P ++ (liftT t :: chordRun t) ++ Q)[P.length + 1]'(by simp;omega) := by simp only [hLsp]
         _ = (P ++ (liftT t :: chordRun t))[P.length + 1]'(by simp;omega) := List.getElem_append_left (by simp;omega)
         _ = (liftT t :: chordRun t)[1]'(by simp;omega) := by rw [List.getElem_append_right (by simp)];simp
         _ = (chordRun t)[0]'hkr := rfl
      rw [this];simp [chordRun];rfl
    · have hcl0 : (chordRun t).length = 0 := by omega
      have hk1 : k = 1 := by omega
      simp only [show P.length + 1 = P.length + (1 + (chordRun t).length) by omega]
      rw [hwrap_Q,← hrot_cancel t,show Nat.find (hhitT (liftT t.rev)) = k from rfl,hk1]
      simp [liftT,PDart.rev]
  · rw [List.mem_map] at hxc;obtain ⟨j,hj,rfl⟩ := hxc;rw [List.mem_range] at hj
    have hj' : j < k - 1 := hj
    have hget_j : L[P.length + 1 + j]'(by omega) = (rot ^ (j + 1)) (liftT t.rev) := by
     calc L[P.length + 1 + j]'(by omega)
         = (P ++ (liftT t :: chordRun t) ++ Q)[P.length + 1 + j]'(by simp;omega) := by simp only [hLsp]
       _ = (P ++ (liftT t :: chordRun t))[P.length + 1 + j]'(by simp;omega) := List.getElem_append_left (by simp;omega)
       _ = (liftT t :: chordRun t)[j + 1]'(by simp;omega) := by rw [List.getElem_append_right (by omega)];congr 1;omega
       _ = (chordRun t)[j]'(by omega) := rfl
       _ = (rot ^ (j + 1)) (liftT t.rev) := by
          simp only [chordRun,List.getElem_map,List.getElem_range]
    have hFj : isT ((rot ^ (j + 1)) (liftT t.rev)) = false :=
     Bool.eq_false_iff.mpr fun h => Nat.find_min (hhitT (liftT t.rev)) (Nat.lt_sub_iff_add_lt.mp hj) ⟨Nat.succ_pos j,h⟩
    rw [← hget_j,hnx_at,hget_j,if_neg (by simp [hFj])]
    by_cases hjn : j + 1 < k - 1
    · simp only [Nat.mod_eq_of_lt (show P.length + 1 + j + 1 < L.length by omega)]
      have : L[P.length + 1 + j + 1]'(by omega) = (rot ^ (j + 2)) (liftT t.rev) := by
       calc L[P.length + 1 + j + 1]'(by omega)
           = (P ++ (liftT t :: chordRun t) ++ Q)[P.length + 1 + j + 1]'(by simp;omega) := by simp only [hLsp]
         _ = (P ++ (liftT t :: chordRun t))[P.length + 1 + j + 1]'(by simp;omega) := List.getElem_append_left (by simp;omega)
         _ = (liftT t :: chordRun t)[j + 2]'(by simp;omega) := by rw [List.getElem_append_right (by omega)];congr 1;omega
         _ = (chordRun t)[j + 1]'(by omega) := rfl
         _ = (rot ^ (j + 2)) (liftT t.rev) := by
            simp only [chordRun,List.getElem_map,List.getElem_range]
      rw [this,pow_succ',Equiv.Perm.mul_apply]
    · have hjeq : j + 2 = k := by omega
      simp only [show P.length + 1 + j + 1 = P.length + (1 + (chordRun t).length) by omega]
      rw [hwrap_Q,← hrot_cancel t,show Nat.find (hhitT (liftT t.rev)) = k from rfl,
       ← hjeq,pow_succ',Equiv.Perm.mul_apply]
 have hmem_all : ∀ d : PDart H,d ∈ L := by
  intro d
  by_cases hdT : isT d = true
  · have : T.Adj d.1.1 d.1.2 := by simpa [isT] using hdT
    let dt : PDart T := ⟨d.1,this⟩
    change d ∈ LT_T.flatMap _
    rw [List.mem_flatMap];exact ⟨dt,hLT_all dt,List.mem_cons_self ..⟩
  · have hcancelR : ∀ (r : ℕ) (z : PDart H),(rot ^ r) ((rot.symm ^ r) z) = z := fun r z => by
     induction r generalizing z with
     | zero => rfl
     | succ r ih =>
       rw [pow_succ',pow_succ,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ih,Equiv.apply_symm_apply]
    have hcancelL : ∀ (r : ℕ) (z : PDart H),(rot.symm ^ r) ((rot ^ r) z) = z := fun r z => by
     induction r generalizing z with
     | zero => rfl
     | succ r ih =>
       rw [pow_succ',pow_succ,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ih,Equiv.symm_apply_apply]
    have hback : ∃ k : ℕ,1 ≤ k ∧ isT ((rot.symm ^ k) d) = true := by
     obtain ⟨t,hts,htT⟩ := hhasT d.1.1
     obtain ⟨k,hk⟩ := hrot_trans t (rot.symm d) (hts.trans (by
      have : (rot.symm d).1.1 = d.1.1 := by rw [← hrot_src (rot.symm d),Equiv.apply_symm_apply]
      exact this.symm))
     refine ⟨k + 1,by omega,?_⟩
     rw [pow_succ,Equiv.Perm.mul_apply]
     have : (rot.symm ^ k) (rot.symm d) = t := (rot ^ k).injective ((hcancelR k (rot.symm d)).trans hk.symm)
     rw [this];exact htT
    set k := Nat.find hback
    have ⟨hk1,hku⟩ := Nat.find_spec hback
    have huT : T.Adj ((rot.symm ^ k) d).1.1 ((rot.symm ^ k) d).1.2 := of_decide_eq_true hku
    let u : PDart T := ⟨((rot.symm ^ k) d).1,huT⟩
    have hd_eq : (rot ^ k) (liftT u) = d := hcancelR k d
    have hk_lt : k < Nat.find (hhitT (liftT u)) := by
     by_contra hge;push Not at hge
     set j := Nat.find (hhitT (liftT u))
     have ⟨hj1,hjT⟩ := Nat.find_spec (hhitT (liftT u))
     have hjT' : isT ((rot ^ j) (liftT u)) = true := hjT
     by_cases heq : j = k
     · rw [heq,hd_eq] at hjT';exact hdT hjT'
     · have hlt : j < k := lt_of_le_of_ne hge heq
       have hstep : (rot.symm ^ (k - j)) d = (rot ^ j) (liftT u) := by
        have hk_sp : (rot ^ k) (liftT u) = (rot ^ (k - j)) ((rot ^ j) (liftT u)) := by
         have hk_eq : k = (k - j) + j := (Nat.sub_add_cancel (le_of_lt hlt)).symm
         exact (congrArg (fun n => (rot ^ n) (liftT u)) hk_eq).trans (by rw [pow_add,Equiv.Perm.mul_apply])
        calc (rot.symm ^ (k - j)) d
            = (rot.symm ^ (k - j)) ((rot ^ k) (liftT u)) := by rw [hd_eq]
          _ = (rot.symm ^ (k - j)) ((rot ^ (k - j)) ((rot ^ j) (liftT u))) := by rw [hk_sp]
          _ = (rot ^ j) (liftT u) := hcancelL (k - j) _
       have hbd : 1 ≤ k - j ∧ isT ((rot.symm ^ (k - j)) d) = true := ⟨by omega,by rw [hstep];exact hjT'⟩
       exact Nat.find_min hback (m := k - j) (by omega) hbd
    change d ∈ LT_T.flatMap _
    rw [List.mem_flatMap]
    refine ⟨u.rev,hLT_all u.rev,List.mem_cons_of_mem _ ?_⟩
    simp only [chordRun,PDart.rev_rev,List.mem_map,List.mem_range]
    exact ⟨k - 1,by omega,by rwa [Nat.sub_add_cancel hk1]⟩
 have hT_nc : NonCrossing PDart.rev (L.filter isT) := by
  rw [hL_filterT]
  refine ⟨hLT_nd.map hliftT_inj,
   fun x hx => by rw [List.mem_map] at hx ⊢;obtain ⟨t,ht,rfl⟩ := hx;exact ⟨t.rev,hLT_all t.rev,rfl⟩,
   fun x _ => PDart.rev_rev x,fun x _ => PDart.rev_ne x,?_⟩
  intro i j k l hi hj hk hl hij hjk hkl hbad
  simp only [LT,List.length_map] at hi hj hk hl
  simp only [LT,List.getElem_map] at hbad
  exact hLT_nc.2.2.2.2 i j k l hi hj hk hl hij hjk hkl ⟨hliftT_inj hbad.1,hliftT_inj hbad.2⟩
 have hsrc_next : ∀ x ∈ L,(nextOf L x).1.1 = if isT x then x.1.2 else x.1.1 := by
  intro x hx;rw [hnextL_eq x hx,hrot_src];split_ifs<;>rfl
 have hM_nc : NonCrossing PDart.rev (L.filter fun d => !isT d) := by
  set M := L.filter (fun d => !isT d)
  refine ⟨hnd_L.filter _,fun d hd => List.mem_filter.mpr ⟨hmem_all d.rev,by rw [hrev_isT];exact (List.mem_filter.mp hd).2⟩,
   fun d _ => PDart.rev_rev d,fun d _ => PDart.rev_ne d,?_⟩
  intro i j k l hi hj hk hl hij hjk hkl ⟨hki,hlj⟩
  set e1 := M[i]'hi
  set e2 := M[j]'hj
  have he1_F : isT e1 = false := by have := (List.mem_filter.mp (List.getElem_mem hi)).2;simpa using this
  have he2_F : isT e2 = false := by have := (List.mem_filter.mp (List.getElem_mem hj)).2;simpa using this
  have he12_ne : e2 ≠ e1 ∧ e2 ≠ e1.rev := by
   constructor
   · intro h;have := (List.Nodup.getElem_inj_iff (hnd_L.filter _)).mp h;omega
   · intro h;have := (List.Nodup.getElem_inj_iff (hnd_L.filter _)).mp (h.trans hki.symm);omega
  obtain ⟨q0⟩ := hT_conn.preconnected e1.1.2 e1.1.1
  let qp := q0.toPath
  let γD := e1 :: walkDarts hT_le qp.1
  have hγ_ne : γD ≠ [] := List.cons_ne_nil _ _
  have hγ_verts_nd : (γD.map (·.1.1)).Nodup := by
   have hsup : (walkDarts hT_le qp.1).map (·.1.1) = qp.1.support.dropLast := by
    have aux : ∀ {u v : Fin m} (r : T.Walk u v),(walkDarts hT_le r).map (·.1.1) = r.support.dropLast := by
     intro u v r;induction r with
     | nil => simp [walkDarts]
     | @cons u w v huw qr ih =>
       simp only [walkDarts,List.map_cons,SimpleGraph.Walk.support_cons]
       cases qr with
       | nil => simp [walkDarts]
       | cons _ _ => rw [List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)];exact congrArg (u :: ·) ih
    exact aux qp.1
   change (e1.1.1 :: (walkDarts hT_le qp.1).map (·.1.1)).Nodup
   rw [hsup,List.nodup_cons]
   have hnd_s := qp.2.support_nodup
   have hlast : qp.1.support.getLast (SimpleGraph.Walk.support_ne_nil _) = e1.1.1 :=
    SimpleGraph.Walk.getLast_support _
   have hsp := List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil qp.1)
   rw [hlast] at hsp
   have := List.nodup_append.mp (hsp ▸ hnd_s)
   exact ⟨fun h => this.2.2 e1.1.1 h e1.1.1 (by simp) rfl,this.1⟩
  have hγ_len : 3 ≤ γD.length := by
   have hlen_ge2 : ∀ {a b : Fin m} (w : T.Walk a b),a ≠ b → ¬ T.Adj a b → 2 ≤ (walkDarts hT_le w).length := by
    intro a b w hab hna
    cases w with
    | nil => exact absurd rfl hab
    | @cons _ c _ hac rest =>
      cases rest with
      | nil => exact absurd hac hna
      | cons _ _ => simp [walkDarts]
   have hna : ¬ T.Adj e1.1.2 e1.1.1 := fun h => by
    have := decide_eq_true h.symm;rw [show decide (T.Adj e1.1.1 e1.1.2) = isT e1 from rfl,he1_F] at this
    exact absurd this (by decide)
   have := hlen_ge2 qp.1 e1.2.ne.symm hna
   simp only [γD,List.length_cons];omega
  have hγ_nd : γD.Nodup :=
   List.Nodup.of_map (·.1.1) hγ_verts_nd
  have hγ_chain : ∀ a (ha : a + 1 < γD.length),γD[a + 1].1.1 = γD[a].1.2 := by
   have hw_ch : ∀ {u v : Fin m} (r : T.Walk u v),
    (∀ (hne : 0 < (walkDarts hT_le r).length),((walkDarts hT_le r)[0]'hne).1.1 = u) ∧
    (∀ i (hi : i + 1 < (walkDarts hT_le r).length),
     ((walkDarts hT_le r)[i + 1]'hi).1.1 = ((walkDarts hT_le r)[i]'(by omega)).1.2) := by
    intro u v r;induction r with
    | nil => exact ⟨fun h => by simp [walkDarts] at h,by simp [walkDarts]⟩
    | @cons u w v huw qr ih =>
      refine ⟨fun _ => rfl,fun i hi => ?_⟩
      cases i with
      | zero =>
        cases qr with
        | nil => simp [walkDarts] at hi
        | cons _ _ => exact ih.1 (by simp [walkDarts])
      | succ i' => exact ih.2 i' (by simpa [walkDarts] using hi)
   intro a ha
   cases a with
   | zero => exact (hw_ch qp.1).1 (by simp only [γD,List.length_cons] at ha;omega)
   | succ a' => exact (hw_ch qp.1).2 a' (by simpa [γD] using ha)
  have hγ_wrap : (γD[γD.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hγ_ne) one_pos)).1.2 =
   (γD[0]'(List.length_pos_iff.mpr hγ_ne)).1.1 := by
   have hw_last : ∀ {u v : Fin m} (r : T.Walk u v) (hn : 0 < (walkDarts hT_le r).length),
    ((walkDarts hT_le r)[(walkDarts hT_le r).length - 1]'(by omega)).1.2 = v := by
    intro u v r;induction r with
    | nil => intro h;simp [walkDarts] at h
    | @cons u w v huw qr ih =>
      intro _
      cases qr with
      | nil => rfl
      | cons _ _ => exact ih (by simp [walkDarts])
   have hwl : 0 < (walkDarts hT_le qp.1).length := by simp [γD] at hγ_len;omega
   have h := hw_last qp.1 hwl
   have hidx : γD.length - 1 = (walkDarts hT_le qp.1).length := by simp [γD]
   have hget : γD[γD.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hγ_ne) one_pos) =
    (walkDarts hT_le qp.1)[(walkDarts hT_le qp.1).length - 1]'(by omega) := by
    simp only [γD,List.length_cons,Nat.add_sub_cancel]
    have hlen_s : (walkDarts hT_le qp.1).length = ((walkDarts hT_le qp.1).length - 1) + 1 := by omega
    have heq_i : (e1 :: walkDarts hT_le qp.1)[(walkDarts hT_le qp.1).length]'(by simp) =
     (e1 :: walkDarts hT_le qp.1)[(walkDarts hT_le qp.1).length - 1 + 1]'(by simp;omega) := by
     congr 1
    rw [heq_i,List.getElem_cons_succ]
   rw [hget];exact h
  have hγ_no_rev : ∀ a ∈ γD,∀ b ∈ γD,a ≠ b.rev := by
   intro a ha b hb heq
   rw [List.mem_iff_getElem] at ha hb
   obtain ⟨ia,hia,rfl⟩ := ha;obtain ⟨ib,hib,rfl⟩ := hb
   have hstep_v : ∀ i (hi : i < γD.length),(γD[(i + 1) % γD.length]'(Nat.mod_lt _ (by omega))).1.1 = (γD[i]'hi).1.2 := by
    intro i hi
    by_cases hl : i + 1 < γD.length
    · simp only [Nat.mod_eq_of_lt hl];exact hγ_chain i hl
    · have hi_eq : i = γD.length - 1 := by omega
      have hmod0 : (i + 1) % γD.length = 0 := by rw [show i + 1 = γD.length by omega,Nat.mod_self]
      have h1 := hγ_wrap.symm
      have h2 : γD[γD.length - 1]'(by omega) = γD[i]'hi := by congr 1;exact hi_eq.symm
      rw [h2] at h1
      exact (congrArg (fun x : PDart H => x.1.1)
       (show γD[(i + 1) % γD.length]'(Nat.mod_lt _ (by omega)) = γD[0]'(List.length_pos_iff.mpr hγ_ne) by congr 1)).trans h1
   have h1 : (γD[(ia + 1) % γD.length]'(Nat.mod_lt _ (by omega))).1.1 = (γD[ib]'hib).1.1 := by
    rw [hstep_v ia hia,heq];rfl
   have h2 : (γD[(ib + 1) % γD.length]'(Nat.mod_lt _ (by omega))).1.1 = (γD[ia]'hia).1.1 := by
    rw [hstep_v ib hib,show (γD[ib]'hib).1.2 = (γD[ia]'hia).1.1 from (congrArg (fun x : PDart H => x.1.1) heq).symm]
   have h_ia_nb : (ia + 1) % γD.length = ib := by
    have h' : (γD.map (·.1.1))[(ia + 1) % γD.length]'(by rw [List.length_map];exact Nat.mod_lt _ (by omega)) =
     (γD.map (·.1.1))[ib]'(by rw [List.length_map];exact hib) := by
     rw [List.getElem_map,List.getElem_map];exact h1
    exact (List.Nodup.getElem_inj_iff hγ_verts_nd).mp h'
   have h_ib_na : (ib + 1) % γD.length = ia := by
    have h' : (γD.map (·.1.1))[(ib + 1) % γD.length]'(by rw [List.length_map];exact Nat.mod_lt _ (by omega)) =
     (γD.map (·.1.1))[ia]'(by rw [List.length_map];exact hia) := by
     rw [List.getElem_map,List.getElem_map];exact h2
    exact (List.Nodup.getElem_inj_iff hγ_verts_nd).mp h'
   have h2mod : (ia + 2) % γD.length = ia := by
    have : ((ia + 1) % γD.length + 1) % γD.length = (ia + 2) % γD.length := by
     rw [Nat.mod_add_mod,add_assoc]
    rw [← this,h_ia_nb,h_ib_na]
   by_cases hlt : ia + 2 < γD.length
   · rw [Nat.mod_eq_of_lt hlt] at h2mod;omega
   · have hle : ia + 2 = γD.length + (ia + 2 - γD.length) := by omega
     rw [hle,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)] at h2mod;omega
  have hγ_only_e1 : ∀ d : PDart H,isT d = false → (d ∈ γD ∨ d.rev ∈ γD ↔ d = e1 ∨ d = e1.rev) := by
   intro d hdF
   have hwT : ∀ x ∈ walkDarts hT_le qp.1,isT x = true := by
    have aux : ∀ {u v : Fin m} (r : T.Walk u v),∀ x ∈ walkDarts hT_le r,isT x = true := by
     intro u v r x hx;induction r with
     | nil => simp [walkDarts] at hx
     | @cons _ _ _ huw qr ih =>
       rcases List.mem_cons.mp hx with rfl | h
       · simp [isT,huw]
       · exact ih h
    exact aux qp.1
   constructor
   · rintro (hm | hm)
     · rcases List.mem_cons.mp hm with rfl | hw
       · exact Or.inl rfl
       · exfalso;have := hwT d hw;rw [hdF] at this;exact absurd this (by decide)
     · rcases List.mem_cons.mp hm with heq | hw
       · exact Or.inr (by have := congrArg PDart.rev heq;simpa using this)
       · exfalso;have := hwT d.rev hw;rw [hrev_isT,hdF] at this;exact absurd this (by decide)
   · rintro (rfl | rfl)
     · exact Or.inl (List.mem_cons_self ..)
     · exact Or.inr (by simp [γD])
  have hseg_ne : ∀ s ∈ cycleSegs (cyclePoly D γD),s.1 ≠ s.2 := by
   intro s hs;rw [cycleSegs_cyclePoly D γD hγ_ne hγ_chain hγ_wrap,List.mem_flatMap] at hs
   obtain ⟨e,_,hse⟩ := hs
   rw [List.mem_iff_getElem] at hse;obtain ⟨i,hi,rfl⟩ := hse
   exact (D.poly_simple e).2.1 i hi
  obtain ⟨lam,hnh⟩ := exists_shear_nonhoriz _ hseg_ne
  have hδ_all : ∀ d : PDart H,∃ δ : ℝ,0 < δ ∧ ∀ θ : ℝ,0 < θ → θ < δ →
   wind ((cyclePoly D γD).map (shear lam)) (shear lam (nearPt D d (-θ))) =
   wind ((cyclePoly D γD).map (shear lam)) (shear lam (nearPt D d.rev θ)) ∧
   wind ((cyclePoly D γD).map (shear lam)) (shear lam (nearPt D d θ)) =
   wind ((cyclePoly D γD).map (shear lam)) (shear lam (nearPt D (rotNext D d) (-θ))) ∧
   (if d ∈ γD ∨ d.rev ∈ γD then
    wind ((cyclePoly D γD).map (shear lam)) (shear lam (nearPt D d (-θ))) ≠
    wind ((cyclePoly D γD).map (shear lam)) (shear lam (nearPt D d θ))
    else
     wind ((cyclePoly D γD).map (shear lam)) (shear lam (nearPt D d (-θ))) =
     wind ((cyclePoly D γD).map (shear lam)) (shear lam (nearPt D d θ))) := by
   intro d
   obtain ⟨δ1,h1,hw1⟩ := wind_along_dart D γD hγ_ne hγ_chain hγ_wrap hnh d
   obtain ⟨δ2,h2,hw2⟩ := wind_step_vertex D γD hγ_ne hγ_chain hγ_wrap hnh d
   by_cases hin : d ∈ γD ∨ d.rev ∈ γD
   · obtain ⟨δ3,h3,hw3⟩ := wind_cross_dart_flip D γD hγ_ne hγ_nd hγ_no_rev hγ_chain hγ_wrap hnh d hin
     exact ⟨min δ1 (min δ2 δ3),lt_min h1 (lt_min h2 h3),fun θ hθ hlt =>
      ⟨hw1 θ hθ (lt_of_lt_of_le hlt (min_le_left _ _)),
       hw2 θ hθ (lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))),
       by rw [if_pos hin];exact hw3 θ hθ (lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _)))⟩⟩
   · obtain ⟨hnot1,hnot2⟩ := not_or.mp hin
     obtain ⟨δ3,h3,hw3⟩ := wind_cross_dart_same D γD hγ_ne hγ_chain hγ_wrap hnh d hnot1 hnot2
     exact ⟨min δ1 (min δ2 δ3),lt_min h1 (lt_min h2 h3),fun θ hθ hlt =>
      ⟨hw1 θ hθ (lt_of_lt_of_le hlt (min_le_left _ _)),
       hw2 θ hθ (lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))),
       by rw [if_neg hin];exact hw3 θ hθ (lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _)))⟩⟩
  choose δf hδf_pos hδf using hδ_all
  have hD_ne : (Finset.univ : Finset (PDart H)).Nonempty := ⟨e1,Finset.mem_univ _⟩
  let θ := (Finset.univ.inf' hD_ne δf) / 2
  have hθ_pos : 0 < θ := by have := (Finset.lt_inf'_iff hD_ne).mpr fun d _ => hδf_pos d;dsimp [θ];linarith
  have hθ_lt : ∀ d : PDart H,θ < δf d := fun d => by
   have h1 := Finset.inf'_le δf (Finset.mem_univ d)
   have h2 := (Finset.lt_inf'_iff hD_ne).mpr fun x _ => hδf_pos x
   dsimp [θ];linarith
  let w (d : PDart H) : ZMod 2 := wind ((cyclePoly D γD).map (shear lam)) (shear lam (nearPt D d (-θ)))
  let w' (d : PDart H) : ZMod 2 := wind ((cyclePoly D γD).map (shear lam)) (shear lam (nearPt D d θ))
  have hW1 : ∀ d,w d = w' d.rev := fun d => (hδf d θ hθ_pos (hθ_lt d)).1
  have hW2 : ∀ d,w' d = w (rotNext D d) := fun d => (hδf d θ hθ_pos (hθ_lt d)).2.1
  have hW3 : ∀ d,isT d = false → w' d = w d + (if d = e1 ∨ d = e1.rev then 1 else 0) := fun d hdF => by
   have h := (hδf d θ hθ_pos (hθ_lt d)).2.2
   have hiff := hγ_only_e1 d hdF
   by_cases hde : d = e1 ∨ d = e1.rev
   · rw [if_pos (hiff.mpr hde)] at h;rw [if_pos hde]
     exact (by decide : ∀ a b : ZMod 2,a ≠ b → b = a + 1) _ _ h
   · rw [if_neg (fun hm => hde (hiff.mp hm))] at h;rw [if_neg hde,add_zero];exact h.symm
  let sideW (x : PDart H) : ZMod 2 := w (nextOf L x)
  have hside_step : ∀ x ∈ L,sideW (nextOf L x) =
   sideW x + if isT (nextOf L x) = false ∧ (nextOf L x = e1 ∨ nextOf L x = e1.rev) then 1 else 0 := by
   intro x _
   set y := nextOf L x
   have hy_mem : y ∈ L := hmem_all y
   dsimp only [sideW]
   rw [hnextL_eq y hy_mem]
   by_cases hyT : isT y = true
   · rw [if_pos hyT,if_neg (by simp [hyT]),add_zero]
     rw [show rot y.rev = rotNext D y.rev from Equiv.ofBijective_apply ..]
     exact ((hW1 y).trans (hW2 y.rev)).symm
   · have hyF : isT y = false := Bool.eq_false_iff.mpr hyT
     rw [if_neg hyT]
     have h2 : w (rot y) = w' y := by
      rw [show rot y = rotNext D y from Equiv.ofBijective_apply ..]
      exact (hW2 y).symm
     rw [h2,hW3 y hyF]
     simp only [hyF,true_and];rfl
  have he2_eq : w e2 = w e2.rev := by
   rw [hW1 e2,hW3 e2.rev (by rw [hrev_isT,he2_F]),
    if_neg (by rintro (h | h)<;>[exact he12_ne.2 (by have := congrArg PDart.rev h;simpa using this);
     exact he12_ne.1 (by have := congrArg PDart.rev h;simpa using this)]),add_zero]
  have hidx_mono : ∀ a b (ha : a < M.length) (hb : b < M.length),a < b → L.idxOf M[a] < L.idxOf M[b] := by
   have aux : ∀ (l : List (PDart H)) (p : PDart H → Bool) (a b : ℕ)
    (ha : a < (l.filter p).length) (hb : b < (l.filter p).length),
    a < b → l.Nodup → l.idxOf (l.filter p)[a] < l.idxOf (l.filter p)[b] := by
    intro l p;induction l with
    | nil => intro _ _ ha;simp at ha
    | cons x xs ih =>
      intro a b ha hb hab hnd
      obtain ⟨hxn,hxs⟩ := List.nodup_cons.mp hnd
      by_cases hp : p x = true
      · simp only [List.filter_cons_of_pos hp] at ha hb ⊢
        cases a with
        | zero =>
          cases b with
          | zero => omega
          | succ b' =>
            have hb' : b' < (xs.filter p).length := by simp at hb;omega
            simp only [List.getElem_cons_zero,List.getElem_cons_succ,List.idxOf_cons_self]
            have hne : (xs.filter p)[b']'hb' ≠ x := fun h => hxn (h ▸ (List.mem_filter.mp (List.getElem_mem hb')).1)
            rw [List.idxOf_cons_ne _ hne.symm];omega
        | succ a' =>
          cases b with
          | zero => omega
          | succ b' =>
            have ha' : a' < (xs.filter p).length := by simp at ha;omega
            have hb' : b' < (xs.filter p).length := by simp at hb;omega
            simp only [List.getElem_cons_succ]
            have hne1 : (xs.filter p)[a']'ha' ≠ x := fun h => hxn (h ▸ (List.mem_filter.mp (List.getElem_mem ha')).1)
            have hne2 : (xs.filter p)[b']'hb' ≠ x := fun h => hxn (h ▸ (List.mem_filter.mp (List.getElem_mem hb')).1)
            rw [List.idxOf_cons_ne _ hne1.symm,List.idxOf_cons_ne _ hne2.symm]
            exact Nat.succ_lt_succ (ih a' b' ha' hb' (by omega) hxs)
      · simp only [List.filter_cons_of_neg hp] at ha hb ⊢
        have hne1 : (xs.filter p)[a]'ha ≠ x := fun h => hxn (h ▸ (List.mem_filter.mp (List.getElem_mem ha)).1)
        have hne2 : (xs.filter p)[b]'hb ≠ x := fun h => hxn (h ▸ (List.mem_filter.mp (List.getElem_mem hb)).1)
        rw [List.idxOf_cons_ne _ hne1.symm,List.idxOf_cons_ne _ hne2.symm]
        exact Nat.succ_lt_succ (ih a b ha hb hab hxs)
   exact fun a b ha hb hab => aux L (fun d => !isT d) a b ha hb hab hnd_L
  let stepHit (idx : ℕ) : ZMod 2 :=
   if h : idx < L.length then
    if isT (L[idx]'h) = false ∧ (L[idx]'h = e1 ∨ L[idx]'h = e1.rev) then 1 else 0
   else 0
  have hstep_range : ∀ a b : ℕ,(hab : a ≤ b) → (hb : b < L.length) →
   sideW (L[b]'hb) = sideW (L[a]'(Nat.lt_of_le_of_lt hab hb)) + ∑ t ∈ Finset.range (b - a),stepHit (a + 1 + t) := by
   intro a b hab hb
   induction h : b - a generalizing b with
   | zero =>
     have heq : a = b := by omega
     subst heq;simp
   | succ d ih =>
     have hstep1 := hside_step (L[b - 1]'(by omega)) (List.getElem_mem (by omega))
     have hnx : nextOf L (L[b - 1]'(by omega)) = L[b]'hb :=
      nextOf_at hnd_L (by omega) rfl (by
       have hm : (b - 1 + 1) % L.length = b := by rw [show b - 1 + 1 = b by omega,Nat.mod_eq_of_lt hb]
       congr 1)
     rw [hnx] at hstep1
     have hsh : stepHit (a + 1 + d) =
      if isT (L[b]'hb) = false ∧ (L[b]'hb = e1 ∨ L[b]'hb = e1.rev) then 1 else 0 := by
      have hab_d : a + 1 + d = b := by omega
      simp only [stepHit,hab_d,dif_pos hb]
     rw [hstep1,ih (b - 1) (by omega) (by omega) (by omega),Finset.sum_range_succ,hsh,add_assoc]
  have hi1 : L.idxOf e1 < L.idxOf e2 := hidx_mono i j hi hj hij
  have hi2 : L.idxOf e2 < L.idxOf e1.rev := by
   have h := hidx_mono j k hj hk hjk
   change L.idxOf e2 < L.idxOf M[k] at h
   rwa [hki] at h
  have hi3 : L.idxOf e1.rev < L.idxOf e2.rev := by
   have h := hidx_mono k l hk hl hkl
   change L.idxOf M[k] < L.idxOf M[l] at h
   rwa [hki,hlj] at h
  have hpi : L.idxOf e1 < L.length := List.idxOf_lt_length_of_mem (hmem_all e1)
  have hpj : L.idxOf e2 < L.length := List.idxOf_lt_length_of_mem (hmem_all e2)
  have hpk : L.idxOf e1.rev < L.length := hki ▸ List.idxOf_lt_length_of_mem (hmem_all M[k])
  have hpl : L.idxOf e2.rev < L.length := hlj ▸ List.idxOf_lt_length_of_mem (hmem_all M[l])
  have hno_hit : ∀ idx,idx ≠ L.idxOf e1 → idx ≠ L.idxOf e1.rev → stepHit idx = 0 := by
   intro idx hn1 hn2
   dsimp only [stepHit]
   split_ifs with hlt hcond
   · exfalso
     rcases hcond.2 with heq1 | heq2
     · exact hn1 ((List.Nodup.getElem_inj_iff hnd_L).mp (heq1.trans (List.getElem_idxOf hpi).symm))
     · exact hn2 ((List.Nodup.getElem_inj_iff hnd_L).mp (heq2.trans (List.getElem_idxOf hpk).symm))
   · rfl
   · rfl
  have hs_e1_to_e2 : sideW (L[L.idxOf e2 - 1]'(by omega)) = sideW e1 := by
   have := hstep_range (L.idxOf e1) (L.idxOf e2 - 1) (by omega) (by omega)
   have h0 : ∑ t ∈ Finset.range (L.idxOf e2 - 1 - L.idxOf e1),stepHit (L.idxOf e1 + 1 + t) = 0 :=
    Finset.sum_eq_zero fun t ht => hno_hit _ (by rw [Finset.mem_range] at ht;omega) (by rw [Finset.mem_range] at ht;omega)
   rw [List.getElem_idxOf hpi,h0,add_zero] at this;exact this
  have hs_e2_is_e1 : w e2 = sideW e1 := by
   rw [← hs_e1_to_e2];dsimp [sideW]
   have hnx : nextOf L (L[L.idxOf e2 - 1]'(by omega)) = e2 :=
    nextOf_at hnd_L (by omega) rfl (by
     have hm : (L.idxOf e2 - 1 + 1) % L.length = L.idxOf e2 := by
      rw [show L.idxOf e2 - 1 + 1 = L.idxOf e2 by omega,Nat.mod_eq_of_lt hpj]
     exact (by congr 1 : L[(L.idxOf e2 - 1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[L.idxOf e2]'hpj).trans (List.getElem_idxOf hpj))
   rw [hnx]
  have hs_e1_to_e1r : sideW e1.rev = sideW e1 + 1 := by
   have := hstep_range (L.idxOf e1) (L.idxOf e1.rev) (by omega) hpk
   have hsum1 : ∑ t ∈ Finset.range (L.idxOf e1.rev - L.idxOf e1),stepHit (L.idxOf e1 + 1 + t) = 1 := by
    have hsp : L.idxOf e1.rev - L.idxOf e1 = (L.idxOf e1.rev - L.idxOf e1 - 1) + 1 := by omega
    rw [hsp,Finset.sum_range_succ]
    have h0 : ∑ t ∈ Finset.range (L.idxOf e1.rev - L.idxOf e1 - 1),stepHit (L.idxOf e1 + 1 + t) = 0 :=
     Finset.sum_eq_zero fun t ht => hno_hit _ (by rw [Finset.mem_range] at ht;omega) (by rw [Finset.mem_range] at ht;omega)
    have hlast : stepHit (L.idxOf e1 + 1 + (L.idxOf e1.rev - L.idxOf e1 - 1)) = 1 := by
     have heq_i : L.idxOf e1 + 1 + (L.idxOf e1.rev - L.idxOf e1 - 1) = L.idxOf e1.rev := by omega
     simp only [stepHit,heq_i,dif_pos hpk,List.getElem_idxOf hpk,hrev_isT,he1_F,or_true,and_self,↓reduceIte]
    rw [h0,zero_add,hlast]
   rw [List.getElem_idxOf hpi,List.getElem_idxOf hpk,hsum1] at this;exact this
  have hs_e1r_to_e2r : sideW (L[L.idxOf e2.rev - 1]'(by omega)) = sideW e1.rev := by
   have := hstep_range (L.idxOf e1.rev) (L.idxOf e2.rev - 1) (by omega) (by omega)
   have h0 : ∑ t ∈ Finset.range (L.idxOf e2.rev - 1 - L.idxOf e1.rev),stepHit (L.idxOf e1.rev + 1 + t) = 0 :=
    Finset.sum_eq_zero fun t ht => hno_hit _ (by rw [Finset.mem_range] at ht;omega) (by rw [Finset.mem_range] at ht;omega)
   rw [List.getElem_idxOf hpk,h0,add_zero] at this;exact this
  have hs_e2r_is_e1r : w e2.rev = sideW e1.rev := by
   rw [← hs_e1r_to_e2r];dsimp [sideW]
   have hnx : nextOf L (L[L.idxOf e2.rev - 1]'(by omega)) = e2.rev :=
    nextOf_at hnd_L (by omega) rfl (by
     have hm : (L.idxOf e2.rev - 1 + 1) % L.length = L.idxOf e2.rev := by
      rw [show L.idxOf e2.rev - 1 + 1 = L.idxOf e2.rev by omega,Nat.mod_eq_of_lt hpl]
     exact (by congr 1 : L[(L.idxOf e2.rev - 1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[L.idxOf e2.rev]'hpl).trans (List.getElem_idxOf hpl))
   rw [hnx]
  have hcontra : sideW e1 = sideW e1 + 1 := by
   calc sideW e1 = w e2 := hs_e2_is_e1.symm
     _ = w e2.rev := he2_eq
     _ = sideW e1.rev := hs_e2r_is_e1r
     _ = sideW e1 + 1 := hs_e1_to_e1r
  have : (1 : ZMod 2) = 0 := by
   have := congrArg (fun z => z - sideW e1) hcontra;simpa using this.symm
  exact one_ne_zero this
 have hrotP_trans : ∀ d1 d2 : PDart H,d1.1.1 = d2.1.1 →
  ∃ k : ℕ,(rotPerm L isT hnd_L (fun d _ => hmem_all d.rev) hrev_isT ^ k) ⟨d1,hmem_all d1⟩ = ⟨d2,hmem_all d2⟩ := by
  intro d1 d2 hs
  obtain ⟨k,hk⟩ := hrot_trans d1 d2 hs
  refine ⟨k,Subtype.ext ?_⟩
  have hpow : ∀ j,((rotPerm L isT hnd_L (fun d _ => hmem_all d.rev) hrev_isT ^ j) ⟨d1,hmem_all d1⟩).1 = (rot ^ j) d1 := by
   intro j;induction j with
   | zero => rfl
   | succ j ih =>
     rw [pow_succ',Equiv.Perm.mul_apply,pow_succ',Equiv.Perm.mul_apply]
     set x := (rotPerm L isT hnd_L (fun d _ => hmem_all d.rev) hrev_isT ^ j) ⟨d1,hmem_all d1⟩
     have hix : x.1 = (rot ^ j) d1 := ih
     dsimp only [rotPerm,nextOfPerm,Equiv.trans_apply,Equiv.coe_fn_mk]
     rw [nextOf_any]
     have hm : (if isT x.1 = true then x.1.rev else x.1) ∈ L := by
      split_ifs<;>exact hmem_all _
     rw [hnextL_eq _ hm]
     congr 1;rw [hix]
     by_cases h : isT ((rot ^ j) d1) = true
     · simp [h,hrev_isT]
     · simp [Bool.eq_false_iff.mpr h]
  rw [hpow k,hk]
 exact ⟨T,isT,L,hnd_L,hmem_all,fun _ => rfl,hT_le,hT_acyc,hT_conn,hsrc_next,hL_lenT,hT_nc,hM_nc,hrotP_trans⟩
end OPGUps.Final
theorem OMA.solution :
 OMA.R_opg_small_universal_point_sets_for_planar_graphs_R1_H2_R2.H1 := by
 refine ⟨24,0,fun n _ F hmax hnoniso => ?_⟩
 apply OPGUps.Enc.card_le_of_codes F hnoniso
 intro G hG
 obtain ⟨D⟩ := OPGUps.PL.plDrawing_of_isPlanar G (hmax G hG).prop
 refine OPGUps.Enc.encode_graph_of_components G ?_
 intro m H hm hconn ⟨ι,hι⟩
 have heq : H = G.comap ι := by ext a b;exact hι a b
 subst heq
 exact OPGUps.Final.exists_planar_tour hm hconn (OPGUps.Final.plDrawing_comap D ι)
