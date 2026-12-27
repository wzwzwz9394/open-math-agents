import OMAStatements.S_arxiv_1806_10184

/-!
# A lower bound for the dimension of the mean-median graph

Hoseana and Vivaldi, Geometrical properties of the mean-median map,
https://arxiv.org/abs/1806.10184, equations (1), (2) and Conjecture 3.

We use the median-limit graph in the statement. Two successive encounters
between pairs in the upper queue give a family of returns. The first
encounter separates the heights. The second gives more horizontal choices.
Combining the two scales proves positivity of Hausdorff measure at 51/50.
-/

namespace OMA.S_arxiv_1806_10184
noncomputable section
variable {x y z : ℝ}
/- One pop accounts for two appended terms. -/

variable {l a b : List ℝ} {t : ℝ}

lemma sorted_split (hp : l.Perm (a ++ t :: b))
    (ha : ∀ v ∈ a, v ≤ t) (hb : ∀ v ∈ b, t ≤ v) :
    l.insertionSort (· ≤ ·) =
      a.insertionSort (· ≤ ·) ++ t :: b.insertionSort (· ≤ ·) := by
  apply List.Perm.eq_of_pairwise' (List.pairwise_insertionSort (· ≤ ·) l)
  · rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨List.pairwise_insertionSort _ _, ⟨?_, List.pairwise_insertionSort _ _⟩, ?_⟩
    · exact fun v hv => hb v ((List.mem_insertionSort _).mp hv)
    · intro v hv w hw
      have hv' := ha v ((List.mem_insertionSort _).mp hv)
      rcases List.mem_cons.mp hw with h|h
      · exact h.symm ▸ hv'
      · exact hv'.trans (hb w ((List.mem_insertionSort _).mp h))
  · exact (List.perm_insertionSort _ _).trans (hp.trans
      ((List.perm_insertionSort _ _).symm.append_cons t (List.perm_insertionSort _ _).symm))

lemma odd_med (hp : l.Perm (a ++ t :: b)) (he : a.length = b.length)
    (ha : ∀ v ∈ a, v ≤ t) (hb : ∀ v ∈ b, t ≤ v) : median l = t := by
  have hl := hp.length_eq
  simp only [List.length_append, List.length_cons] at hl
  unfold median
  dsimp only
  rw [if_pos (by omega), sorted_split hp ha hb, show l.length / 2 = a.length by omega,
    List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
  simp

lemma even_med (hp : l.Perm (a ++ t :: y :: b)) (he : a.length = b.length)
    (ha : ∀ v ∈ a, v ≤ t) (ht : t ≤ y) (hb : ∀ v ∈ b, y ≤ v) :
    median l = (t+y)/2 := by
  have hl := hp.length_eq
  simp only [List.length_append, List.length_cons] at hl
  have hty : ∀ v ∈ y :: b, t ≤ v := by
    simp only [List.forall_mem_cons]
    exact ⟨ht,fun v hv => ht.trans (hb v hv)⟩
  have hy : (y :: b).insertionSort (· ≤ ·) = y :: b.insertionSort (· ≤ ·) :=
    sorted_split (a := []) (List.Perm.refl _) (by simp) hb
  unfold median
  dsimp only
  rw [if_neg (by omega), sorted_split hp ha hty, hy, show l.length/2 = a.length+1 by omega,
    Nat.add_sub_cancel, List.getD_eq_getElem _ _ (by simp),
    List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp),
    List.getElem_append_right (by simp)]
  simp

def Queue (i : ℕ) (l : List ℝ) (t : ℝ) (u : List ℝ) : Prop :=
  ∃ a : List ℝ, a.length = i+1 ∧ u.length = i+2 ∧
    (∀ v ∈ a, v ≤ t) ∧ (∀ v ∈ u, t ≤ v) ∧
    l.Perm (a ++ t :: u) ∧ l.sum = (2*i+4:ℝ)*t

variable {i n : ℕ} {u v : List ℝ}

lemma Queue.perm (h : Queue i l t u) (e : u.Perm v) : Queue i l t v := by
  obtain ⟨a,ha,hu,hlo,hhi,hp,hs⟩ := h
  exact ⟨a,ha,e.length_eq.symm.trans hu,hlo,fun w hw => hhi w (e.mem_iff.mpr hw),
    hp.trans ((e.cons t).append_left a),hs⟩

lemma Queue.step (h : Queue i (terms x n) t (y :: u)) (hm : ∀ w ∈ u, y ≤ w)
    (z : ℝ) (hz : z = y + (i+3/2:ℝ)*(y-t)) :
    median (terms x n) = (t+y)/2 ∧ median (terms x (n+1)) = y ∧
    next (terms x n) = z ∧ next (terms x (n+1)) = z+(y-t) ∧
    Queue (i+1) (terms x (n+2)) y (u ++ [z,z+(y-t)]) := by
  obtain ⟨a,ha,hu,hlo,hhi,hp,hs⟩ := h
  have ht := hhi y (List.mem_cons_self ..)
  simp only [List.length_cons] at hu
  have hl := hp.length_eq
  simp only [List.length_append,List.length_cons] at hl
  have hl' : (terms x n).length = 2*i+4 := by omega
  have he := even_med hp (by omega) hlo ht hm
  have h1 : next (terms x n) = z := by
    rw [next, hl', he, hs, hz]
    push_cast
    ring
  have hyz : y ≤ z := by
    rw [hz]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr ht))
  have hp' : (terms x (n+1)).Perm ((a ++ [t]) ++ y :: (u ++ [z])) := by
    rw [terms, h1]
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hp.append_right [z]
  have ha' : ∀ w ∈ a ++ [t], w ≤ y := by
    simp only [List.forall_mem_append,List.forall_mem_singleton]
    exact ⟨fun w hw => (hlo w hw).trans ht,ht⟩
  have ho := odd_med hp' (by simp; omega) ha' (by
    simp only [List.forall_mem_append,List.forall_mem_singleton]
    exact ⟨hm,hyz⟩)
  have h2 : next (terms x (n+1)) = z+(y-t) := by
    rw [next,ho,terms,h1,List.length_append,List.sum_append,hl',hs,hz]
    simp only [List.sum_singleton,List.length_singleton]
    push_cast
    ring
  refine ⟨he,ho,h1,h2,a ++ [t],by simp [ha],by simp; omega,ha',?_,?_,?_⟩
  · intro w hw
    rcases List.mem_append.mp hw with h|h
    · exact hm w h
    · simp at h
      rcases h with rfl|rfl <;> linarith
  · rw [terms,h2]
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hp'.append_right [z+(y-t)]
  · rw [terms,h2,List.sum_append,terms,h1,List.sum_append,hs,hz]
    simp only [List.sum_singleton]
    push_cast
    ring


open Filter Topology

/-- Current median and the explicitly tracked part of the queue, in affine
coordinates. Implicit entries are bounded below by H in the same coordinates. -/
def View (x o s H q t : ℝ) (L : List ℝ) : Prop :=
  0 < s ∧ ∃ (i : ℕ) (tail : List ℝ), q = (i:ℝ) + 3/2 ∧
    median (terms x (2*i)) = o+s*t ∧
    (∀ v ∈ tail, o+s*H ≤ v) ∧
    Queue i (terms x (2*i+1)) (o+s*t) ((L.map (fun v => o+s*v)) ++ tail)

section
variable {o s H q P Q T R : ℝ} {L M : List ℝ}

lemma View.reorder (h : View x o s H q T L) (p : L.Perm M) : View x o s H q T M := by
  obtain ⟨hs,i,r,hq,hm,hr,h⟩ := h
  exact ⟨hs,i,r,hq,hm,hr,h.perm ((p.map _).append_right r)⟩

lemma View.drop (h : View x o s H q T (L ++ M)) (b : ∀ v ∈ M, H ≤ v) :
    View x o s H q T L := by
  obtain ⟨hs,i,r,hq,hm,hr,h⟩ := h
  rw [List.map_append,List.append_assoc] at h
  refine ⟨hs,i,_,hq,hm,?_,h⟩
  simp only [List.forall_mem_append,List.forall_mem_map]
  exact ⟨fun v hv => by gcongr; exact b v hv, hr⟩

lemma View.pop (h : View x o s H q T (P :: L)) (hp : P ≤ H) (hl : ∀ v ∈ L, P ≤ v)
    (Q R : ℝ) (hQ : Q = P+q*(P-T)) (hR : R = Q+(P-T)) :
    View x o s H (q+1) P (L ++ [Q,R]) := by
  obtain ⟨hs,i,r,hq,hm,hr,h⟩ := h
  simp only [List.map_cons,List.cons_append] at h
  have minp : ∀ v ∈ L.map (fun v => o+s*v) ++ r, o+s*P ≤ v := by
    simp only [List.forall_mem_append,List.forall_mem_map]
    refine ⟨fun v hv => ?_, fun v hv => le_trans ?_ (hr v hv)⟩
    · gcongr; exact hl v hv
    · gcongr
  obtain ⟨_,ho,_,_,h'⟩ := h.step minp (o+s*Q) (by rw [hQ,hq]; ring)
  refine ⟨hs,i+1,r,by push_cast; linarith,?_,hr,?_⟩
  · rw [show 2*(i+1)=2*i+1+1 by omega,ho]
  · rw [show 2*(i+1)+1=2*i+1+2 by omega, List.map_append]
    rw [show o+s*Q+(o+s*P-(o+s*T))=o+s*R by rw [hR];ring] at h'
    simp only [List.map_cons,List.map_nil,List.append_assoc] at h' ⊢
    exact h'.perm (List.perm_append_comm.append_left _)

lemma View.skip (h : View x o s H q T (P :: L)) (hp : P ≤ H) (hl : ∀ v ∈ L, P ≤ v)
    (hgap : 0 ≤ P-T) (hfar : H ≤ P+q*(P-T)) :
    View x o s H (q+1) P L :=
  (h.pop hp hl _ _ rfl rfl).drop (by simp only [List.forall_mem_cons];exact ⟨hfar,by linarith,by simp⟩)

lemma View.affine (h : View x o s H q T L) (a u d B : ℝ) (hd : 0<d)
    (hb : a+d*B ≤ H) (ht : T = a+d*u)
    (hl : L = M.map (fun v => a+d*v)) :
    View x (o+s*a) (s*d) B q u M := by
  obtain ⟨hs,i,r,hq,hm,hr,h⟩ := h
  rw [hl,ht,List.map_map] at h
  have he : (fun v : ℝ => o+s*v) ∘ (fun v : ℝ => a+d*v) =
      fun v => o+s*a+s*d*v := by funext; simp only [Function.comp_apply];ring
  rw [he,show o+s*(a+d*u)=o+s*a+s*d*u by ring] at h
  refine ⟨by positivity,i,r,hq,by rw [hm,ht];ring,?_,h⟩
  intro v hv
  linarith only [hr v hv,mul_le_mul_of_nonneg_left hb hs.le]
end

section
variable {o s H q P Q T R g : ℝ} {L : List ℝ}

lemma View.pair (h : View x o s H q T (P :: (P+g) :: L))
    (hg : 0 ≤ g) (hp : P+g ≤ H) (hl : ∀ v ∈ L, P+g ≤ v)
    (hgap : 0 ≤ P-T) (hfar : H ≤ P+q*(P-T))
    (Q : ℝ) (hQ : Q = P + (q+2)*g) :
    View x o s H (q+2) (P+g) (L ++ [Q,Q+g]) := by
  have hs := h.skip (by linarith)
    (by simp only [List.forall_mem_cons]; exact ⟨by linarith,fun v hv => by linarith [hl v hv]⟩)
    hgap hfar
  rw [show q+2=q+1+1 by ring]
  exact hs.pop hp hl Q (Q+g) (by rw [hQ];ring) (by ring)

end

/- Merge two families of pairs in the order predicted by coprime indices. -/
structure Large (q K : ℝ) : Prop where
  big : 10000 ≤ K
  huge : 1000000*K^3 ≤ q

section
variable {q K e A B T o s : ℝ}

lemma Large.pos (u : Large q K) : 0<K := by linarith [u.big]
lemma Large.sq (u : Large q K) : 1000000*K^2 ≤ q := by
  apply le_trans _ u.huge
  have := u.pos
  linarith only [mul_le_mul_of_nonneg_right (show 1 ≤ K by linarith [u.big]) (sq_nonneg K)]
lemma Large.lin (u : Large q K) : 1000000*K ≤ q := by
  linarith only [u.sq,mul_le_mul_of_nonneg_left u.big u.pos.le,u.pos]
lemma Large.qpos (u : Large q K) : 0<q := by linarith [u.lin,u.big]
lemma Large.far (u : Large q K) (he : q ≤ e) (ht : 0 ≤ A) (hg : 20*K ≤ A-T) :
    10*K*q ≤ A+e*(A-T) := by
  have hq := u.qpos
  have hk := u.pos
  linarith only [ht,mul_nonneg hk.le hq.le,
    mul_le_mul he hg (by positivity) (by linarith)]

def Flight (x o s q K e z A B : ℝ) : Prop :=
  ∃ T, T+20*K ≤ A ∧ T+20*K ≤ 1+B*z ∧
    View x o s (10*K*q) e T [A,A+1,1+B*z,1+B*z+z]

lemma Flight.first (h : Flight x o s q K e z A B) (u : Large q K)
    (he : q ≤ e) (ha : 0 ≤ A) (hb : A+1 ≤ 10*K*q)
    (hz : 1 ≤ z) (hgap : A+40*K ≤ 1+B*z) :
    Flight x o s q K (e+2) z (A+(e+2)) B := by
  obtain ⟨T,h1,h2,h⟩ := h
  have hk := u.big
  have h3 : 20*K ≤ A-T := by linarith
  have h4 := h.pair (by norm_num) hb
    (by simp; constructor <;> linarith)
    (by linarith) (u.far he ha h3) (A+(e+2)) (by ring)
  refine ⟨A+1, by linarith [u.lin], by linarith, ?_⟩
  exact h4.reorder (List.perm_append_comm (l₁:=[1+B*z,1+B*z+z]) (l₂:=[A+(e+2),A+(e+2)+1]))

lemma Flight.second (h : Flight x o s q K e z A B) (u : Large q K)
    (he : q ≤ e) (ha : 0 ≤ 1+B*z) (hb : 1+B*z+z ≤ 10*K*q)
    (hz : 1 ≤ z) (hz' : z ≤ 2) (hgap : 1+B*z+40*K ≤ A) :
    Flight x o s q K (e+2) z A (B+(e+2)) := by
  obtain ⟨T,h1,h2,h⟩ := h
  have hk := u.big
  have h3 : 20*K ≤ 1+B*z-T := by linarith
  have h4 : View x o s (10*K*q) e T ((1+B*z) :: (1+B*z+z) :: [A,A+1]) :=
    h.reorder (List.perm_append_comm (l₁:=[A,A+1]) (l₂:=[1+B*z,1+B*z+z]))
  refine ⟨1+B*z+z,by linarith,?_,?_⟩
  · linarith only [u.lin,he,hk,hz,hz',mul_le_mul_of_nonneg_left hz (u.qpos.le.trans he)]
  · exact h4.pair (by linarith) hb (by simp; constructor <;> linarith)
      (by linarith) (u.far he ha h3) (1+(B+(e+2))*z) (by ring)
end

structure Track (q K h A : ℝ) : Prop where
  lo : h*q ≤ A
  hi : A ≤ h*q + h*(10*K)

structure CloseRatio (K j z : ℝ) : Prop where
  lo : 1 ≤ z
  hi : z ≤ 2
  err : K*|K*z-j| ≤ 1/100

section
variable {q K j h k A B e : ℝ}

lemma Track.inc (a : Track q K h A) (u : Large q K) (hl : q ≤ e) (he : e ≤ q+7*K) :
    Track q K (h+1) (A+(e+2)) :=
  ⟨by linarith [a.lo],by linarith [a.hi,u.big]⟩

lemma Track.bounds (a : Track q K h A) (u : Large q K) (hn : 0 ≤ h) (hb : h ≤ 2*K) :
    0 ≤ A ∧ A ≤ 3*K*q ∧ A ≤ h*q+20*K^2 := by
  have hq := u.qpos
  have hk := u.pos
  have ht : A ≤ h*q+20*K^2 := by linarith only [a.hi,mul_le_mul_of_nonneg_right hb hk.le]
  refine ⟨le_trans (mul_nonneg hn hq.le) a.lo,?_,ht⟩
  linarith only [ht,mul_le_mul_of_nonneg_right hb hq.le,
    mul_le_mul_of_nonneg_left u.lin hk.le,sq_nonneg K]

lemma Track.ceil (a : Track q K h A) (u : Large q K) (hn : 0 ≤ h) (hb : h ≤ 2*K)
    (hz : 1 ≤ z) (hz' : z ≤ 2) : 0 ≤ 1+A*z ∧ 1+A*z+z ≤ 10*K*q := by
  obtain ⟨ha,hm,_⟩ := a.bounds u hn hb
  have hk := u.big
  have hq := u.lin
  constructor
  · linarith only [mul_nonneg ha (show 0 ≤ z by linarith)]
  · linarith only [hm,hk,hq,hz',mul_le_mul_of_nonneg_left hz' ha,
      mul_le_mul_of_nonneg_right hk u.qpos.le]

lemma CloseRatio.cmp (hz : CloseRatio K j z) (u : Large q K)
    (a : Track q K h A) (b : Track q K k B)
    (hn : 0 ≤ h) (hb : h ≤ 2*K) (kn : 0 ≤ k) (kb : k ≤ K) :
    (h*K+1 ≤ k*j → A+40*K ≤ 1+B*z) ∧
    (k*j+1 ≤ h*K → 1+B*z+40*K ≤ A) := by
  have hk := u.pos
  have hq := u.qpos
  have hK := u.big
  have hh := (a.bounds u hn hb).2.2
  have bh := (b.bounds u kn (by linarith)).2.2
  have be : k*q*z ≤ B*z := mul_le_mul_of_nonneg_right b.lo (by linarith [hz.lo])
  have bt : B*z ≤ k*q*z+40*K^2 := by
    linarith only [mul_le_mul_of_nonneg_right bh (show 0 ≤ z by linarith [hz.lo]),
      mul_le_mul_of_nonneg_right hz.hi (sq_nonneg K)]
  have he : k*|K*z-j| ≤ 1/100 :=
    (mul_le_mul_of_nonneg_right kb (abs_nonneg _)).trans hz.err
  have h1 : k*j-1/100 ≤ k*K*z := by
    linarith only [he,mul_le_mul_of_nonneg_left (neg_le_abs (K*z-j)) kn]
  have h2 : k*K*z ≤ k*j+1/100 := by
    linarith only [he,mul_le_mul_of_nonneg_left (le_abs_self (K*z-j)) kn]
  constructor
  · intro h
    apply le_of_mul_le_mul_right _ hk
    linarith only [mul_le_mul_of_nonneg_right h hq.le,
      mul_le_mul_of_nonneg_right h1 hq.le,mul_le_mul_of_nonneg_right hh hk.le,
      mul_le_mul_of_nonneg_right be hk.le,u.huge,u.sq,hk,hq]
  · intro h
    apply le_of_mul_le_mul_right _ hk
    linarith only [mul_le_mul_of_nonneg_right h hq.le,
      mul_le_mul_of_nonneg_right h2 hq.le,mul_le_mul_of_nonneg_right a.lo hk.le,
      mul_le_mul_of_nonneg_right bt hk.le,u.huge,u.sq,u.lin,hk,hq]
end

def Merge (q : ℝ) (K j : ℕ) (e A B : ℝ) : Prop :=
  ∃ f U V : ℝ, q ≤ f ∧ f ≤ q + 7*K ∧ Track q K j U ∧ Track q K K V ∧
  ∀ {x o s z : ℝ}, CloseRatio K j z → Flight x o s q K e z A B → Flight x o s q K f z U V

section
variable {q e A B : ℝ} {j K : ℕ}
lemma Merge.before {f U V : ℝ} (h : Merge q K j f U V)
    (m : ∀ {x o s z : ℝ}, CloseRatio K j z → Flight x o s q K e z A B →
       Flight x o s q K f z U V) :
    Merge q K j e A B := by
  obtain ⟨a,b,c,ha,hb,hc,hd,hh⟩ := h
  exact ⟨a,b,c,ha,hb,hc,hd,fun r p => hh r (m r p)⟩

lemma merge_aux (u : Large q K) (hcop : j.Coprime K) (hjb : j ≤ 2*K)
    (steps : ℕ) {h k : ℕ} (bound : j+K ≤ h+k+steps)
    (hh : 1 ≤ h) (hj : h ≤ j) (hk : 1 ≤ k) (hK : k ≤ K)
    (he : q ≤ e) (hf : e ≤ q+2*((h:ℝ)+k))
    (a : Track q K h A) (b : Track q K k B) :
    Merge q K j e A B := by
  induction steps using Nat.strong_induction_on generalizing h k e A B with
  | h steps ih =>
    have hb : (h:ℝ) ≤ 2*K := by exact_mod_cast hj.trans hjb
    have kb : (k:ℝ) ≤ K := by exact_mod_cast hK
    have hu : e ≤ q+7*K := by linarith [u.big]
    have hpos : 0 < j := by omega
    have kpos : 0 < K := by omega
    rcases lt_trichotomy (h*K) (k*j) with lt|eq|gt
    · have hs : h<j := by
        by_contra! hp
        have le := Nat.mul_le_mul hK hp
        rw [Nat.mul_comm K] at le
        omega
      have ha : (h:ℝ)*K+1 ≤ k*(j:ℝ) := by exact_mod_cast lt
      have an := a.inc u he hu
      rw [← Nat.cast_succ] at an
      have m := ih (steps-1) (by omega) (h:=h+1) (k:=k)
        (by omega) (by omega) hs hk hK (by linarith : q ≤ e+2) (by push_cast; linarith) an b
      apply m.before
      intro x o s z r p
      obtain ⟨h1,h2,_⟩ := a.bounds u (by positivity) hb
      apply p.first u he h1 _ r.lo ((r.cmp u a b (by positivity) hb (by positivity) kb).1 ha)
      linarith only [h2,u.lin,u.big,mul_le_mul_of_nonneg_right u.big u.qpos.le]
    · have hd : j ∣ h := hcop.dvd_of_dvd_mul_right ⟨k,by rw [eq,Nat.mul_comm k]⟩
      have hj' : j=h := Nat.le_antisymm (Nat.le_of_dvd hh hd) hj
      subst h
      rw [Nat.mul_comm k] at eq
      have hk' : K=k := Nat.mul_left_cancel hpos eq
      subst k
      exact ⟨e,A,B,he,hu,a,b,fun _ h => h⟩
    · have hs : k<K := by
        by_contra! hp
        have le := Nat.mul_le_mul hj hp
        rw [Nat.mul_comm j] at le
        omega
      have ha : (k:ℝ)*j+1 ≤ h*(K:ℝ) := by exact_mod_cast gt
      have bn := b.inc u he hu
      rw [← Nat.cast_succ] at bn
      have m := ih (steps-1) (by omega) (h:=h) (k:=k+1)
        (by omega) hh hj (by omega) hs (by linarith : q ≤ e+2) (by push_cast; linarith) a bn
      apply m.before
      intro x o s z r p
      obtain ⟨h1,h2⟩ := b.ceil u (by positivity) (by linarith) r.lo r.hi
      exact p.second u he h1 h2 r.lo r.hi ((r.cmp u a b (by positivity) hb (by positivity) kb).2 ha)

lemma startMerge (u : Large q K) (hc : j.Coprime K) (hj : 1 ≤ j) (hb : j ≤ 2*K)
    (hl : q ≤ e) (hu : e ≤ q+3) : Merge q K j e (q+1) (q+2) := by
  have hk : (1:ℝ) ≤ K := by linarith [u.big]
  apply merge_aux u hc hb (j+K) (h:=1) (k:=1) (by omega) le_rfl hj le_rfl
    (by exact_mod_cast hk) hl (by push_cast; linarith)
  · constructor <;> push_cast <;> linarith
  · constructor <;> push_cast <;> linarith
end

def Seed (x o s q K z : ℝ) (more : Bool) : Prop :=
  ∃ E : ℝ, (more = true → 30*K ≤ E ∧ E ≤ q/10) ∧
    View x o s (10*K*q) q 0 (1 :: (1+z) :: (if more then [E] else []))

def startClock (q : ℝ) (more : Bool) : ℝ := if more then q+3 else q+2

section
variable {o s q K : ℝ} {more : Bool}

lemma seed_start (u : Large q K) (hz : 1 ≤ z) (hz' : z ≤ 2)
    (h : Seed x o s q K z more) :
    Flight x o s q K (startClock q more) z (q+1) (q+2) := by
  obtain ⟨E,hE,h⟩ := h
  have hk := u.big
  have hq := u.lin
  have hq' := u.qpos
  have hm : 5*q ≤ 10*K*q := by linarith only [mul_le_mul_of_nonneg_right hk hq'.le,hq']
  let S : List ℝ := if more then [E] else []
  have hl : ∀ v ∈ S, 1+z ≤ v := by
    unfold S
    split
    · rename_i hyp
      simp; linarith [(hE hyp).1]
    · simp
  have v1 : View x o s (10*K*q) (q+1) 1 ((1+z) :: (S ++ [q+1,q+1+1])) := by
    apply h.pop (by linarith) _ (q+1) (q+1+1) (by ring) (by ring)
    exact List.forall_mem_cons.mpr ⟨by linarith,fun w hw => by linarith [hl w hw]⟩
  have v2 := v1.pop (by linarith) (by
    rw [List.forall_mem_append]
    exact ⟨hl,by simp; constructor <;> linarith⟩)
    (1+(q+2)*z) (1+(q+2)*z+z) (by ring) (by ring)
  rw [List.append_assoc] at v2
  conv at v2 => arg 5; rw [show q+1+1=q+2 by ring]
  have hb : q+1 ≤ 1+(q+2)*z := by linarith only [hz,mul_le_mul_of_nonneg_left hz hq'.le]
  cases more
  · exact ⟨1+z,by linarith,by linarith,v2⟩
  · obtain ⟨he,he'⟩ := hE rfl
    refine ⟨E,by linarith,by linarith,?_⟩
    change View x o s (10*K*q) (q+2) (1+z)
      [E,q+1,q+1+1,1+(q+2)*z,1+(q+2)*z+z] at v2
    rw [show startClock q true=q+2+1 by unfold startClock; simp;ring]
    apply v2.skip (by linarith) (by simp; and_intros <;> linarith)
      (by linarith)
    apply u.far (by linarith) (by linarith) (by linarith)
end

/- At the first encounter a small pair is born. Follow it to the second. -/
def Run (x o s q K e P g : ℝ) (L : List ℝ) : Prop :=
  ∃ T, T+20*K ≤ P ∧ View x o s (10*K*q) e T (P :: (P+g) :: L)

section
variable {o s q K e A B g : ℝ}

lemma Flight.hit (f : Flight x o s q K e z A B) (u : Large q K)
    (he : q ≤ e) (ha : 0 ≤ A) (hb : A+3 ≤ 10*K*q) (hz : 1 ≤ z) (hz' : z ≤ 2)
    (hc : 1+B*z=A+g) (hg : 0<g) (hg' : g ≤ 1/100) (hfg : 50*K ≤ q*g)
    (M R : ℝ) (hm : M=A+1+(e+2)*(1-g)) (hr : R=A+1+(e+4)*(z-1+g)) :
    Run x o s q K (e+4) (A+(e+2)*g) g [M,M+(1-g),R,R+(z-1+g)] := by
  obtain ⟨T,h1,_,f⟩ := f
  rw [hc] at f
  have hk := u.big
  have hq := u.lin
  have f0 := f.skip (by linarith) (by simp; and_intros <;> linarith)
    (by linarith) (u.far he ha (by linarith))
  let S := A+(e+2)*g
  have f1 : View x o s (10*K*q) (e+1) A [A+g,A+1,A+g+z] :=
    f0.reorder (List.Perm.swap _ _ _)
  have f2 := f1.pop (by linarith) (by simp; constructor <;> linarith)
    S (S+g) (by unfold S; ring) (by ring)
  have slow : A+g+z+20*K ≤ S := by
    unfold S
    linarith only [hfg,hk,hg,hz',hg',mul_le_mul_of_nonneg_right he hg.le]
  have f3 := f2.pop (by linarith) (by simp; and_intros <;> linarith)
    M (M+(1-g)) (by rw [hm];ring) (by ring)
  have mlow : A+g+z ≤ M := by
    linarith only [hm,hg',hz',hq,hk,he,
      mul_nonneg (show 0 ≤ e by linarith) (show 0 ≤ 1/100-g by linarith)]
  have f4 := f3.pop (by linarith) (by simp; and_intros <;> linarith)
    R (R+(z-1+g)) (by rw [hr];ring) (by ring)
  rw [show e+1+1+1+1=e+4 by ring] at f4
  exact ⟨A+g+z,slow,f4⟩
end

def spanLen (e l : ℝ) := l*(e+l+3)-2

section
variable {o s q K e A g : ℝ} {L : List ℝ}

lemma train (u : Large q K) (he : q ≤ e) (ha : 0 ≤ A)
    (hg : 0<g) (hg' : g ≤ 1/100) (hfg : 50*K ≤ q*g)
    (base : Run x o s q K (e+4) (A+(e+2)*g) g L)
    (l : ℕ) (hl : 1 ≤ l)
    (hb : A+spanLen e l*g ≤ 10*K*q)
    (ht : ∀ v ∈ L, A+spanLen e l*g ≤ v) :
    Run x o s q K (e+2*l+2) (A+spanLen e l*g) g L := by
  induction l, hl using Nat.le_induction with
  | base =>
    rw [Nat.cast_one,show e+2*1+2=e+4 by ring,show spanLen e 1=e+2 by unfold spanLen;ring]
    exact base
  | succ n hn ih =>
    let P := A+spanLen e n*g
    let C := e+2*(n:ℝ)+2
    let Q := A+spanLen e (n+1:ℕ)*g
    have hk := u.big
    have hq := u.qpos
    have hc : q ≤ C := by unfold C;linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hp : 0 ≤ P := by
      unfold P spanLen
      apply add_nonneg ha
      exact mul_nonneg (sub_nonneg.mpr (le_trans (by norm_num : (2:ℝ) ≤ 1*2)
        (mul_le_mul hn' (by linarith only [he,hq,hn']) (by norm_num) (by linarith only [hn'])))) hg.le
    have hQ : Q=P+(C+2)*g := by unfold Q P C spanLen; push_cast;ring
    have hs : P+g+20*K ≤ Q := by
      linarith only [hQ,hfg,hg,hk,mul_le_mul_of_nonneg_right hc hg.le]
    change Q ≤ _ at hb
    change ∀ v ∈ L, Q ≤ v at ht
    have hpq : P+g ≤ Q := by linarith
    obtain ⟨T,hT,h⟩ := ih ((le_add_of_nonneg_right hg.le).trans (hpq.trans hb))
      (fun v hv => (le_add_of_nonneg_right hg.le).trans (hpq.trans (ht v hv)))
    have h' := h.pair hg.le (hpq.trans hb) (fun v hv => hpq.trans (ht v hv))
      (by linarith) (u.far hc hp (by linarith)) Q hQ
    rw [show e+2*((n+1:ℕ):ℝ)+2=C+2 by unfold C;push_cast;ring]
    exact ⟨P+g,hs,h'.reorder List.perm_append_comm⟩

lemma View.lower {H J T : ℝ} (h : View x o s H q T L) (hj : J ≤ H) :
    View x o s J q T L := by
  obtain ⟨hs,i,r,hq,hm,hr,h⟩ := h
  exact ⟨hs,i,r,hq,hm,fun v hv => le_trans (by gcongr) (hr v hv),h⟩
end

section
variable {o s q K e D g M R h w d : ℝ}

lemma Run.land (f : Run x o s q K e D g [M,M+(1-g),R,R+h])
    (u : Large q K) (he : q ≤ e) (ha : 0 ≤ D)
    (hg : 0<g) (hg' : g ≤ 1/100) (hh : 0 ≤ h)
    (hd : 0<d) (hr : R=D+d) (hw : g=d*(1+w))
    (J E : ℝ) (hx : h=d*(E-1)) (hl : 30*J ≤ E) (hu : E ≤ (e+1)/10)
    (hb : D+d*(10*J*(e+1)) ≤ 10*K*q)
    (hm : D+d*(10*J*(e+1)) ≤ M) (hj : 0 ≤ J) :
    Seed x (o+s*D) (s*d) (e+1) J w true := by
  obtain ⟨T,hT,f⟩ := f
  have hk := u.big
  have hq := u.qpos
  let H := D+d*(10*J*(e+1))
  have hep : 0<e := by linarith
  have hdH : D ≤ H := le_add_of_nonneg_right (by positivity)
  have f' := f.skip (hdH.trans hb)
    (by simp; and_intros <;> linarith) (by linarith) (u.far he ha (by linarith))
  have v : View x o s H (e+1) D ([D+g,R,R+h] ++ [M,M+(1-g)]) := by
    apply (f'.lower hb).reorder
    exact List.Perm.cons _ (List.perm_append_comm (l₁:=[M,M+(1-g)]) (l₂:=[R,R+h]))
  have v' : View x o s H (e+1) D [R,D+g,R+h] :=
    (v.drop (by simp; unfold H; constructor <;> linarith)).reorder (List.Perm.swap _ _ _)
  refine ⟨E,fun _ => ⟨hl,hu⟩,?_⟩
  apply v'.affine D 0 d _ hd le_rfl (by ring)
  simp only [if_true,List.map_cons,List.map_nil,List.cons.injEq]
  rw [hr,hw,hx]; and_intros <;> first | trivial | ring
end

/- Parameter estimates and exact return identities. -/
def zone := Set.Icc (5/4:ℝ) (3/2)

structure Align (q K j e A B r : ℝ) : Prop extends Large q K where
  jl : 13*K/10 ≤ j
  ju : j ≤ 29*K/20
  el : q ≤ e
  eu : e ≤ q+7*K
  a : Track q K j A
  b : Track q K K B
  center : 1+B*r=A

section
variable {q K j e A B r : ℝ}

lemma Large.prod (u : Large q K) : 10000*q ≤ K*q :=
  mul_le_mul_of_nonneg_right u.big u.qpos.le

lemma Align.Arange (p : Align q K j e A B r) : 0 ≤ A ∧ A ≤ 3/2*K*q := by
  have u := p.toLarge
  have hj := p.jl
  have hk := u.big
  obtain ⟨ha,_,hb⟩ := p.a.bounds u (by linarith) (by linarith [p.ju])
  exact ⟨ha,by linarith only [hb,mul_le_mul_of_nonneg_right p.ju u.qpos.le,
    mul_le_mul_of_nonneg_right u.lin u.pos.le,sq_nonneg K]⟩

lemma Align.Brange (p : Align q K j e A B r) : 0<B ∧ B ≤ 2*K*q := by
  have u := p.toLarge
  exact ⟨(mul_pos u.pos u.qpos).trans_le p.b.lo, by
    linarith only [p.b.hi,
    mul_le_mul_of_nonneg_right u.lin u.pos.le,sq_nonneg K]⟩

lemma Align.offset (p : Align q K j e A B r) :
    129/100 ≤ r ∧ r ≤ 1451/1000 ∧ |K*r-j| * q ≤ 60*K^2 := by
  have u := p.toLarge
  have hk := u.big
  have hq := u.lin
  have hq' := u.qpos
  have bp := p.Brange.1
  have jl := mul_le_mul_of_nonneg_right p.jl hq'.le
  have ju := mul_le_mul_of_nonneg_right p.ju hq'.le
  have hb := mul_le_mul_of_nonneg_right u.lin u.pos.le
  have hj := mul_le_mul_of_nonneg_right p.ju u.pos.le
  have hl : 129/100 ≤ r := by
    apply le_of_mul_le_mul_left _ bp
    linarith only [p.center,p.a.lo,p.b.hi,jl,hb,u.prod,hq,hk]
  have hu : r ≤ 1451/1000 := by
    apply le_of_mul_le_mul_left _ bp
    linarith only [p.center,p.a.hi,p.b.lo,ju,hb,hj,sq_nonneg K]
  refine ⟨hl,hu,?_⟩
  have ht : |(K*r-j)*q| ≤ 60*K^2 := by
    rw [abs_le]
    constructor
    · linarith only [p.center,p.a.lo,mul_le_mul_of_nonneg_right p.b.hi
        (show 0 ≤ r by linarith),mul_le_mul_of_nonneg_right hu (sq_nonneg K),
        show 1 ≤ K^2 by nlinarith]
    · linarith only [p.center,p.a.hi,hj,mul_le_mul_of_nonneg_right p.b.lo
        (show 0 ≤ r by linarith),sq_nonneg K]
  rwa [abs_mul,abs_of_pos hq'] at ht
end

structure Tune (q K j e A B r l T G H : ℝ) : Prop extends Align q K j e A B r where
  ll : 30*K ≤ l
  lu : l ≤ 40*K
  time : T=spanLen e l
  num : G=1+(e+4)*(r-1)
  den : H=T-(e+4)*(1+1/B)

def tick (e l : ℝ) := e+2*l+3

section
variable {q K j e A B r l T G H : ℝ}

lemma Tune.clock (p : Tune q K j e A B r l T G H) :
    q+1 ≤ tick e l ∧ tick e l ≤ 101/100*q := by
  unfold tick
  constructor <;> linarith [p.el,p.eu,p.ll,p.lu,p.big,p.toLarge.lin]

lemma Tune.top (p : Tune q K j e A B r l T G H) :
    29/100*q ≤ G ∧ G ≤ 46/100*q := by
  have u := p.toLarge
  obtain ⟨hl,hu,_⟩ := p.toAlign.offset
  have he : 0 ≤ e+4 := by linarith [p.el,u.qpos]
  constructor
  · linarith only [p.num,p.el,mul_le_mul_of_nonneg_left hl he]
  · linarith only [p.num,p.eu,mul_le_mul_of_nonneg_left hu he,u.lin,p.big]

lemma Tune.times (p : Tune q K j e A B r l T G H) :
    l*q ≤ T ∧ T ≤ 101/100*l*q ∧ T-3*q ≤ H ∧ H ≤ T := by
  have u := p.toLarge
  have hb := p.toAlign.Brange.1
  have b1 : 1/B ≤ 1 := (div_le_iff₀ hb).mpr (by linarith [p.b.lo,u.prod,u.lin,p.big])
  have b0 : 0 ≤ 1/B := by positivity
  have he : 0 ≤ e+4 := by linarith [p.el,u.qpos]
  have hl : 1 ≤ l := by linarith [p.ll,p.big]
  have hl' : 0 ≤ l := by linarith
  have ht := p.time
  unfold spanLen at ht
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [ht,hl,mul_le_mul_of_nonneg_left p.el hl',sq_nonneg l]
  · have hs : e+l+3 ≤ 101/100*q := by linarith [p.eu,p.lu,u.lin,p.big]
    linarith only [ht,mul_le_mul_of_nonneg_left hs hl']
  · linarith only [p.den,mul_le_mul_of_nonneg_left b1 he,p.eu,u.lin,p.big]
  · linarith only [p.den,mul_nonneg he (show 0 ≤ 1+1/B by linarith)]

lemma Tune.bot (p : Tune q K j e A B r l T G H) :
    29*K*q ≤ H ∧ T ≤ 41*K*q ∧ T ≤ 101/100*H := by
  obtain ⟨a,b,c,d⟩ := p.times
  have hq := p.toLarge.qpos.le
  have ll := mul_le_mul_of_nonneg_right p.ll hq
  have lu := mul_le_mul_of_nonneg_right p.lu hq
  have hp := p.toLarge.prod
  constructor
  · linarith
  constructor <;> linarith
end

def smallGap (G H w : ℝ) := G / (H*(1+w)+1)
def deltaGap (G H w : ℝ) := smallGap G H w * (1+w)
def into (r B G H w : ℝ) := r + deltaGap G H w / B

structure Crossing (q K j e A B r l T G H w d g z : ℝ) : Prop
    extends Tune q K j e A B r l T G H where
  zone_w : w ∈ zone
  small : d*(H*(1+w)+1)=G
  gap : g=d*(1+w)
  source : B*(z-r)=g

section
variable {q K j e A B r l T G H w d g : ℝ}

lemma Tune.Hpos (p : Tune q K j e A B r l T G H) : 0<H :=
  lt_of_lt_of_le (by have := p.toLarge.pos;
                      have hq := p.toLarge.qpos;
                      positivity) p.bot.1

lemma Tune.Gpos (p : Tune q K j e A B r l T G H) : 0<G :=
  lt_of_lt_of_le (by have := p.toLarge.qpos;
                      positivity) p.top.1

lemma Tune.cross (p : Tune q K j e A B r l T G H) (hw : w∈zone) :
    Crossing q K j e A B r l T G H w (smallGap G H w) (deltaGap G H w) (into r B G H w) := by
  have hp := p.Hpos
  have hb := p.toAlign.Brange.1
  have hw' : 0<w := by linarith [hw.1]
  refine ⟨p,hw,?_,rfl,?_⟩
  · exact div_mul_cancel₀ G (by positivity)
  · unfold into
    rw [add_sub_cancel_left,mul_div_cancel₀ _ hb.ne']

lemma Crossing.eqn (p : Crossing q K j e A B r l T G H w d g z) :
    H*g+d=G := by linarith only [p.small,congrArg (H * ·) p.gap]

lemma Crossing.db (p : Crossing q K j e A B r l T G H w d g z) :
    0<d ∧ 1 ≤ 500*K*d ∧ 100*K*d ≤ 1 := by
  have u := p.toLarge
  have hp := p.toTune.Hpos
  have hn := p.toTune.Gpos
  have hw : 9/4 ≤ 1+w := by linarith [p.zone_w.1]
  have hw' : 1+w ≤ 5/2 := by linarith [p.zone_w.2]
  have hd : 0<d := pos_of_mul_pos_left (p.small.symm ▸ hn : 0<d*(H*(1+w)+1))
    (by nlinarith)
  have hl : 65*K*q ≤ H*(1+w)+1 := by
    linarith only [mul_le_mul_of_nonneg_left hw hp.le,p.toTune.bot.1,u.prod,u.qpos]
  have hu : H*(1+w)+1 ≤ 104*K*q := by
    linarith only [mul_le_mul_of_nonneg_left hw' hp.le,p.toTune.times.2.2.2,
      p.toTune.bot.2.1,u.prod,u.lin,u.big]
  refine ⟨hd,?_,?_⟩
  · apply le_of_mul_le_mul_right _ u.qpos
    linarith only [mul_le_mul_of_nonneg_left hu hd.le,p.small,p.toTune.top.1,u.qpos]
  · apply le_of_mul_le_mul_right _ u.qpos
    linarith only [mul_le_mul_of_nonneg_left hl hd.le,p.small,p.toTune.top.2,u.qpos]

lemma Crossing.gb (p : Crossing q K j e A B r l T G H w d g z) :
    0<g ∧ g ≤ 1/100 ∧ 50*K ≤ q*g := by
  obtain ⟨hd,h1,h2⟩ := p.db
  have u := p.toLarge
  have hg : 2*d ≤ g := by linarith only [p.gap,hd,mul_le_mul_of_nonneg_left p.zone_w.1 hd.le]
  have hd' : d ≤ 1/1000 := by linarith [mul_le_mul_of_nonneg_right u.big hd.le]
  refine ⟨by linarith,?_,?_⟩
  · linarith only [p.gap,hd,mul_le_mul_of_nonneg_left p.zone_w.2 hd.le,hd']
  · linarith only [mul_le_mul_of_nonneg_right h1 u.pos.le,
      mul_le_mul_of_nonneg_right u.sq hd.le,mul_le_mul_of_nonneg_left hg u.qpos.le,u.pos]
end

section
variable {q K j e A B r l T G H w d g : ℝ}

lemma Crossing.zb (p : Crossing q K j e A B r l T G H w d g z) :
    r ≤ z ∧ z ≤ 146/100 ∧ |K*z-j| * q ≤ 61*K^2 := by
  have u := p.toLarge
  have bp := p.toAlign.Brange.1
  obtain ⟨hg,hg',_⟩ := p.gb
  obtain ⟨hr,hr',he⟩ := p.toAlign.offset
  have ho : r ≤ z := by apply le_of_mul_le_mul_left _ bp;linarith only [p.source,hg]
  have h1 := mul_le_mul_of_nonneg_right p.b.lo (sub_nonneg.mpr ho)
  have h2 : z ≤ r+1/1000 := by
    apply le_of_mul_le_mul_left _ bp
    linarith only [p.b.lo,u.prod,p.source,hg',u.lin,u.big]
  refine ⟨ho,by linarith,?_⟩
  have ht : |(K*z-j)*q| ≤ 61*K^2 := by
    have h0 : |(K*r-j)*q| ≤ 60*K^2 := by rw [abs_mul,abs_of_pos u.qpos];exact he
    rw [abs_le] at h0 ⊢
    constructor
    · linarith only [h0.1,mul_nonneg (mul_nonneg u.pos.le u.qpos.le)
        (sub_nonneg.mpr ho),sq_nonneg K]
    · linarith only [h0.2,h1,p.source,hg',show 1 ≤ K^2 by nlinarith [u.big]]
  rwa [abs_mul,abs_of_pos u.qpos] at ht

lemma Crossing.zmem (p : Crossing q K j e A B r l T G H w d g z) : z∈zone :=
  ⟨by linarith [p.zb.1,p.toAlign.offset.1],by linarith [p.zb.2.1]⟩

lemma Crossing.ratio (p : Crossing q K j e A B r l T G H w d g z) :
    CloseRatio K j z := by
  have u := p.toLarge
  refine ⟨by linarith [p.zmem.1],by linarith [p.zmem.2],?_⟩
  apply le_of_mul_le_mul_right _ u.qpos
  linarith only [mul_le_mul_of_nonneg_left p.zb.2.2 u.pos.le,u.huge,u.qpos]

lemma Crossing.hit1 (p : Crossing q K j e A B r l T G H w d g z) :
    1+B*z=A+g := by linarith only [p.center,p.source]

lemma Crossing.hit2 (p : Crossing q K j e A B r l T G H w d g z) :
    A+1+(e+4)*(z-1+g)=A+T*g+d := by
  have h : g*(1/B)=z-r := by
    rw [←p.source,mul_one_div,mul_div_cancel_left₀ _ p.toAlign.Brange.1.ne']
  have he : (T-H)*g=(e+4)*(g+(z-r)) := by
    rw [p.den,sub_sub_cancel,← h];ring
  linarith only [p.num,he,p.eqn]
end

section
variable {q K j e A B r l T G H w d g J : ℝ}

lemma Crossing.height (p : Crossing q K j e A B r l T G H w d g z) :
    29/100 ≤ z-1+g ∧ z-1+g ≤ 47/100 := by
  obtain ⟨hz,hz',_⟩ := p.zb
  obtain ⟨hg,hg',_⟩ := p.gb
  constructor <;> linarith [p.toAlign.offset.1]

lemma Crossing.extra (p : Crossing q K j e A B r l T G H w d g z) (hj : J ≤ 2*K) :
    ∃ E, z-1+g=d*(E-1) ∧ 30*J ≤ E ∧ E ≤ tick e l/10 := by
  have u := p.toLarge
  have hp := p.toTune.Hpos
  obtain ⟨hd,hd',_⟩ := p.db
  obtain ⟨h1,h2⟩ := p.height
  have ht : r-1 ≤ z-1+g := by linarith [p.zb.1,p.gb.1]
  have h3 : G ≤ 101/100*q*(z-1+g) := by
    have he := p.el
    have h4 := mul_le_mul_of_nonneg_left ht (show 0 ≤ e+4 by linarith [u.qpos])
    have h5 := mul_le_mul (show 1 ≤ 101/100*q-(e+4)-4 by linarith [p.eu,u.lin,u.big])
      h1 (by norm_num) (by linarith [p.eu,u.lin,u.big])
    linarith only [h4,h5,p.num,h1]
  have h6 : 65*K*q*d ≤ G := by
    have hh := mul_le_mul_of_nonneg_left (show 9/4 ≤ 1+w by linarith [p.zone_w.1]) hp.le
    have hu : 65*K*q ≤ H*(1+w)+1 := by linarith only [hh,p.toTune.bot.1,u.prod,u.qpos]
    linarith only [p.small,mul_le_mul_of_nonneg_right hu hd.le]
  have hdq : 100 ≤ q*d := by linarith only [mul_le_mul_of_nonneg_right u.lin hd.le,hd']
  let E := (z-1+g)/d+1
  have hE : z-1+g=d*(E-1) := by unfold E; rw [add_sub_cancel_right,mul_div_cancel₀ _ hd.ne']
  refine ⟨E,hE,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hd
    have hl : 60*K*d ≤ z-1+g := by
      apply le_of_mul_le_mul_right _ u.qpos
      linarith only [h3,h6,mul_nonneg u.qpos.le (show 0 ≤ z-1+g by linarith)]
    linarith only [hE,hl,hd,mul_le_mul_of_nonneg_right hj hd.le]
  · apply le_of_mul_le_mul_right _ hd
    linarith only [hE,h2,hdq,mul_le_mul_of_nonneg_right p.toTune.clock.1 hd.le,
      mul_le_mul_of_nonneg_right u.big hd.le,p.db.2.2]

lemma Crossing.disp (p : Crossing q K j e A B r l T G H w d g z) :
    0 ≤ A+T*g ∧ A+T*g ≤ A+q/2 ∧ A+T*g ≤ 2*K*q := by
  have u := p.toLarge
  have ht := p.toTune.Hpos.trans_le p.toTune.times.2.2.2
  have hl := add_nonneg p.toAlign.Arange.1 (mul_nonneg ht.le p.gb.1.le)
  have hu : A+T*g ≤ A+q/2 := by
    linarith only [p.hit2,mul_le_mul_of_nonneg_left p.height.2
      (show 0 ≤ e+4 by linarith [p.el,u.qpos]),p.eu,u.lin,u.big,p.db.1]
  exact ⟨hl,hu,by linarith only [hu,p.toAlign.Arange.2,u.prod,u.qpos]⟩

lemma Crossing.horizon (p : Crossing q K j e A B r l T G H w d g z)
    (hj : J ≤ 2*K) :
    A+T*g+d*(10*J*tick e l) ≤ 10*K*q ∧
    A+T*g+d*(10*J*tick e l) ≤ A+1+(e+2)*(1-g) := by
  have u := p.toLarge
  have hd := p.db.1
  have ht : 0 ≤ tick e l := by linarith [p.toTune.clock.1,u.qpos]
  have hx : d*(10*J*tick e l) ≤ q/4 := by
    have h : d*(10*J) ≤ 1/5 := by
      linarith only [mul_le_mul_of_nonneg_right hj hd.le,p.db.2.2]
    linarith only [mul_le_mul_of_nonneg_right h ht,p.toTune.clock.2,u.qpos]
  constructor
  · linarith only [hx,p.disp.2.2,u.prod,u.qpos]
  · linarith only [hx,p.disp.2.1,
      mul_le_mul_of_nonneg_left p.gb.2.1 (show 0 ≤ e+2 by linarith [p.el,u.qpos]),
      p.el,u.qpos]
end

section
variable {q K j e A B r T G H w d g J o s : ℝ} {l : ℕ}

lemma Crossing.back (p : Crossing q K j e A B r l T G H w d g z)
    (hj : J ≤ 2*K) (hj' : 0 ≤ J) (f : Flight x o s q K e z A B) :
    Seed x (o+s*(A+T*g)) (s*d) (tick e l) J w true := by
  have u := p.toLarge
  have ha := p.toAlign.Arange
  obtain ⟨hg,hg',hf⟩ := p.gb
  obtain ⟨hd,_,_⟩ := p.db
  obtain ⟨E,hE,hl,hu⟩ := p.extra hj
  obtain ⟨hb,hm⟩ := p.horizon hj
  have ht : 0<tick e l := by linarith [p.toTune.clock.1,u.qpos]
  have hpos : 0 ≤ d*(10*J*tick e l) := by positivity
  have hh : 0 ≤ z-1+g := by linarith [p.height.1]
  let M := A+1+(e+2)*(1-g)
  have hM : A+T*g ≤ M := by unfold M; linarith only [hm,hpos]
  have start := f.hit u p.el ha.1 (by linarith only [ha.2,u.prod,u.lin,u.big])
    p.ratio.lo p.ratio.hi p.hit1 hg hg' hf M (A+T*g+d) rfl p.hit2.symm
  have h1 : (1:ℝ) ≤ l := by linarith [p.ll,u.big]
  have arrival := train u p.el ha.1 hg hg' hf start l (by exact_mod_cast h1)
    (by rw [←p.time];linarith only [hb,hpos]) (by
      rw [←p.time]; simp; and_intros <;> linarith only [hM,hg',hd,hh])
  rw [←p.time] at arrival
  rw [show tick e l=e+2*(l:ℝ)+2+1 by unfold tick;ring] at hu hb hm ⊢
  exact arrival.land u (by linarith [p.el]) p.disp.1 hg hg' hh hd rfl p.gap J E hE hl hu hb hm hj'
end

/- Distortion and separation in the input coordinate. -/
structure Window (q K : ℝ) : Prop where
  big : 1000000000 ≤ K
  low : K^5 ≤ q
  high : q<32*K^5

section
variable {q K j e A B r l T G H w d g v b c y m U N : ℝ}

lemma Window.large (a : Window q K) : Large q K := by
  have hb := a.big
  have hk : 0<K := by linarith
  refine ⟨by linarith,le_trans ?_ a.low⟩
  linarith only [mul_le_mul_of_nonneg_right (show 1000000 ≤ K^2 by nlinarith)
    (show 0 ≤ K^3 by positivity)]

lemma Crossing.diff (p : Crossing q K j e A B r l T G H w d g z)
    (s : Crossing q K j e A B r m U G N v b c y) :
    G*(g-c) = d*b*((w-v)+(1+w)*(1+v)*(N-H)) ∧ |g-c| = B* |z-y| := by
  have hp := p.eqn
  have hs := s.eqn
  have he : G*(g-c)=(N*c+b)*g-(H*g+d)*c := by rw [hp,hs];ring
  constructor
  · rw [he,p.gap,s.gap];ring
  · rw [show g-c=B*(z-y) by linarith only [p.source,s.source],abs_mul,
      abs_of_pos p.toAlign.Brange.1]

lemma Crossing.lower (p : Crossing q K j e A B r l T G H w d g z)
    (s : Crossing q K j e A B r m U G N v b c y) (a : Window q K) :
    |(w-v)+(1+w)*(1+v)*(N-H)| ≤ K^14 * |z-y| := by
  obtain ⟨h,h'⟩ := p.diff s
  have hh := congrArg abs h
  simp only [abs_mul,abs_of_pos p.toTune.Gpos,abs_of_pos p.db.1,abs_of_pos s.db.1,h'] at hh
  have u := p.toLarge
  have hd : 1 ≤ 250000*K^2*(d*b) := by
    linarith only [one_le_mul_of_one_le_of_one_le p.db.2.1 s.db.2.1]
  have hb : G*B ≤ 2048*K^11 := by
    have hG : G ≤ 32*K^5 := by linarith [a.high,p.toTune.top.2,u.qpos]
    have hB : B ≤ 64*K^6 := by
      linarith only [p.toAlign.Brange.2,mul_le_mul_of_nonneg_left a.high.le u.pos.le]
    linarith only [mul_le_mul hG hB p.toAlign.Brange.1.le (p.toTune.Gpos.le.trans hG)]
  have hm : 250000*K^2*(G*B) ≤ K^14 := by
    have hk := u.pos
    linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg K),
      mul_le_mul_of_nonneg_right a.big (show 0 ≤ K^13 by positivity),
      show 0 ≤ K^13 by positivity]
  apply le_trans (le_mul_of_one_le_left (abs_nonneg _) hd)
  rw [mul_assoc,← hh]
  linarith only [mul_le_mul_of_nonneg_right hm (abs_nonneg (z-y))]
end

section
variable {q K j e A B r l T G H w d g v b c y m U N : ℝ}

lemma Crossing.shrink (p : Crossing q K j e A B r l T G H w d g z)
    (s : Crossing q K j e A B r l T G H v b c y) :
    2000*K^2*q* |g-c| ≤ |w-v| ∧ (100+2*K*q)* |z-y| ≤ 3* |g-c| := by
  obtain ⟨h,h'⟩ := p.diff s
  rw [sub_self,mul_zero,add_zero] at h
  have hh := congrArg abs h
  simp only [abs_mul,abs_of_pos p.toTune.Gpos,abs_of_pos p.db.1,abs_of_pos s.db.1] at hh
  have u := p.toLarge
  have hk := u.pos
  have hm : 10000*K^2*(d*b) ≤ 1 := by
    have hb := s.db.1
    linarith only [mul_le_mul p.db.2.2 s.db.2.2 (by positivity) (by norm_num)]
  have hn : 100+2*K*q ≤ 3*B := by linarith only [p.b.lo,u.prod,u.lin,u.big]
  constructor
  · have hl := mul_le_mul_of_nonneg_right p.toTune.top.1 (abs_nonneg (g-c))
    have hq := mul_le_mul_of_nonneg_right u.qpos.le (abs_nonneg (g-c))
    linarith only [mul_le_mul_of_nonneg_right hm (abs_nonneg (w-v)),
      congrArg (K^2 * ·) hh,mul_le_mul_of_nonneg_left hl (sq_nonneg K),
      mul_le_mul_of_nonneg_left hq (sq_nonneg K)]
  · rw [h']
    linarith only [mul_le_mul_of_nonneg_right hn (abs_nonneg (z-y))]

lemma Crossing.split_l (p : Crossing q K j e A B r l T G H w d g z)
    (s : Crossing q K j e A B r m U G N v b c y) (a : Window q K) (hlt : l+1 ≤ m) :
    1 ≤ K^14 * |z-y| := by
  have u := p.toLarge
  have he := p.el
  have hl : 0 ≤ l := by linarith [p.ll,u.big]
  have ht : T+q ≤ U := by
    rw [p.time,s.time]
    unfold spanLen
    have h1 : q ≤ e+l+3 := by linarith
    linarith only [h1,hl,mul_le_mul hlt (show e+l+3 ≤ e+m+3 by linarith)
      (by linarith [u.qpos]) (by linarith)]
  have hh : 1 ≤ N-H := by linarith only [p.den,s.den,ht,u.big,u.lin]
  apply le_trans _ (p.lower s a)
  apply le_trans _ (le_abs_self _)
  have h2 : 2 ≤ 1+w := by linarith [p.zone_w.1]
  have h3 : 2 ≤ 1+v := by linarith [s.zone_w.1]
  have h4 : 4 ≤ (1+w)*(1+v) := by nlinarith
  linarith only [mul_le_mul h4 hh (by norm_num) (by linarith),p.zone_w.1,s.zone_w.2]

end

/- Propagate the scale and the median variation through one return. -/
def unitAt (C η z : ℝ) := C/(1+z+η)

structure SizeAt (q C η : ℝ) : Prop where
  pos : 0<C
  nonneg : 0 ≤ η
  lim : q*η ≤ 2

section
variable {q C η : ℝ}

lemma SizeAt.eq (s : SizeAt q C η) (hz : z∈zone) :
    (1+z+η)*unitAt C η z=C := by
  have hp : 0<1+z+η := by linarith [hz.1,s.nonneg]
  exact mul_div_cancel₀ _ hp.ne'

lemma SizeAt.val (s : SizeAt q C η) (hz : z∈zone) :
    0<unitAt C η z ∧ unitAt C η z ≤ C := by
  have hp : 1 ≤ 1+z+η := by linarith [hz.1,s.nonneg]
  exact ⟨div_pos s.pos (by linarith), div_le_self s.pos.le hp⟩

lemma SizeAt.lip (s : SizeAt q C η) (hz : z∈zone) (hy : y∈zone) :
    |unitAt C η z-unitAt C η y| ≤ C* |z-y| := by
  have hp : 1 ≤ 1+z+η := by linarith [hz.1,s.nonneg]
  have he : (1+z+η)*(unitAt C η z-unitAt C η y)=(y-z)*unitAt C η y :=
    by linarith only [s.eq hz,s.eq hy]
  have ha := congrArg abs he
  rw [abs_mul,abs_of_pos (show 0<1+z+η by linarith),abs_mul,abs_of_pos (s.val hy).1,
    abs_sub_comm y z,mul_comm _ (unitAt C η y)] at ha
  exact le_trans (le_mul_of_one_le_left (abs_nonneg _) hp)
    (ha.le.trans (mul_le_mul_of_nonneg_right (s.val hy).2 (abs_nonneg _)))
end

section
variable {q K j e A B r l T G H C η : ℝ}

lemma Tune.resize (p : Tune q K j e A B r l T G H) (s : SizeAt q C η) :
    ∃ C' η', SizeAt (tick e l) C' η' ∧ C ≤ 1000*K*C' ∧ 100*K*C' ≤ C ∧
      ∀ w∈zone, unitAt C η (into r B G H w) * smallGap G H w = unitAt C' η' w := by
  have u := p.toLarge
  have hq := u.qpos
  have hk := u.pos
  have hp := p.Hpos
  have hg := p.Gpos
  have hc := s.pos
  have hb := p.toAlign.Brange.1
  let F := 1+r+η
  let P := F*H+G/B
  have hη : η ≤ 1/10 := by
    apply le_of_mul_le_mul_left _ hq
    linarith only [s.lim,u.lin,u.big]
  have hf : 2 ≤ F := by unfold F;linarith [p.toAlign.offset.1,s.nonneg]
  have hf' : F ≤ 3 := by unfold F;linarith [p.toAlign.offset.2.1]
  have hgb : G/B ≤ 1 := (div_le_iff₀ hb).mpr
    (by linarith only [p.top.2,p.b.lo,u.prod,hq])
  have hgb' : 0 ≤ G/B := by positivity
  have h1 : 58*K*q ≤ P := by
    unfold P
    linarith only [mul_le_mul_of_nonneg_right hf hp.le,p.bot.1,hgb']
  have h2 : P ≤ 130*K*q := by
    unfold P
    linarith only [mul_le_mul_of_nonneg_right hf' hp.le,p.times.2.2.2,p.bot.2.1,
      hgb,u.prod,u.lin,u.big]
  have hP : 0<P := lt_of_lt_of_le (by positivity) h1
  let C' := C*G/P
  let η' := F/P
  have h3 : C'*P = C*G := div_mul_cancel₀ _ hP.ne'
  have h4 : η'*P = F := div_mul_cancel₀ _ hP.ne'
  have ht : 0 ≤ tick e l := by linarith [p.clock.1]
  have ss : SizeAt (tick e l) C' η' := by
    refine ⟨div_pos (by positivity) hP, div_nonneg (by linarith) hP.le,?_⟩
    apply le_of_mul_le_mul_right _ hP
    rw [mul_assoc,h4]
    linarith only [h1,mul_le_mul_of_nonneg_left hf' ht,p.clock.2,u.prod,hq]
  refine ⟨C',η',ss,?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hP
    have he : P ≤ 1000*K*G := by
      linarith only [h2,mul_le_mul_of_nonneg_left p.top.1 hk.le,u.prod,hq]
    rw [mul_assoc _ C' P,h3]
    linarith only [mul_le_mul_of_nonneg_left he hc.le]
  · apply le_of_mul_le_mul_right _ hP
    have he : 100*K*G ≤ P := by
      linarith only [h1,mul_le_mul_of_nonneg_left p.top.2 hk.le,u.prod,hq]
    rw [mul_assoc _ C' P,h3]
    linarith only [mul_le_mul_of_nonneg_left he hc.le]
  intro w hw
  let z := into r B G H w
  let d := smallGap G H w
  have a := p.cross hw
  have hz : (G/B)*(d*(1+w))=G*(z-r) := by
    have hs : d*(1+w)=B*(z-r) := a.source.symm
    rw [hs,← mul_assoc,div_mul_cancel₀ _ hb.ne']
  have hi : d*(((1+w)+η')*P)=(1+z+η)*G := by
    rw [add_mul,h4]
    have he : d*(H*(1+w)+1)=G := a.small
    have hs := congrArg (F * ·) he
    unfold P; unfold F at hs ⊢
    linarith only [hs,hz]
  have hw' : 0<1+w+η' := by linarith [hw.1,ss.nonneg]
  apply mul_right_cancel₀ (mul_pos hw' hP).ne'
  rw [mul_assoc,hi,← mul_assoc _ _ P,mul_comm _ (1+w+η'),ss.eq hw,h3]
  rw [← mul_assoc,mul_comm _ (1+z+η),s.eq a.zmem]
end

def Lips (C : ℝ) (t : ℝ → ℝ) :=
  ∀ z∈zone, ∀ y∈zone, |t z-t y| ≤ 100*C* |z-y|

def move (t : ℝ → ℝ) (C η r B G H A T w : ℝ) :=
  let z := into r B G H w
  t z + unitAt C η z*(A+T*deltaGap G H w)

section
variable {q K j e A B r l T G H w d g C η C' : ℝ} {t : ℝ → ℝ}

lemma Tune.move_lip (p : Tune q K j e A B r l T G H) (s : SizeAt q C η)
    (hC : C ≤ 1000*K*C') (ht : Lips C t) :
    Lips C' (move t C η r B G H A T) := by
  intro w hw v hv
  let z := into r B G H w
  let y := into r B G H v
  let g := deltaGap G H w
  let b := deltaGap G H v
  have a := p.cross hw
  have a' := p.cross hv
  have u := p.toLarge
  have hc := s.pos
  have hk := u.pos
  have hq := u.qpos
  have hT := p.Hpos.trans_le p.times.2.2.2
  have hD : 0 ≤ A+T*g := a.disp.1
  obtain ⟨h1,h2⟩ := a.shrink a'
  have he : (100+2*K*q)* |z-y|+T* |g-b| ≤ 42*K*q* |g-b| := by
    have h3 : T+3 ≤ 42*K*q := by linarith only [p.bot.2.1,u.lin,u.big,u.prod]
    change (100+2*K*q)* |z-y| ≤ 3* |g-b| at h2
    linarith only [h2,mul_le_mul_of_nonneg_right h3 (abs_nonneg (g-b))]
  have h4 : C*(42*K*q* |g-b|) ≤ 100*C'* |w-v| := by
    apply le_of_mul_le_mul_left _ hk
    change 2000*K^2*q* |g-b| ≤ |w-v| at h1
    have hm := mul_le_mul_of_nonneg_left h1 hc.le
    have hn := mul_le_mul_of_nonneg_right hC (abs_nonneg (w-v))
    linarith only [hm,hn,mul_nonneg hc.le (abs_nonneg (w-v))]
  have h5 : |(unitAt C η z-unitAt C η y)*(A+T*g)| ≤ C* |z-y| *(2*K*q) := by
    rw [abs_mul,abs_of_nonneg hD]
    exact mul_le_mul (s.lip a.zmem a'.zmem) a.disp.2.2 hD (by positivity)
  have h6 : |unitAt C η y*T*(g-b)| ≤ C*T* |g-b| := by
    rw [abs_mul,abs_of_pos (mul_pos (s.val a'.zmem).1 hT)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (s.val a'.zmem).2 hT.le) (abs_nonneg _)
  have h7 : |t z-t y| ≤ 100*C* |z-y| := ht _ a.zmem _ a'.zmem
  apply le_trans _ ((mul_le_mul_of_nonneg_left he hc.le).trans h4)
  change |t z+unitAt C η z*(A+T*g)-(t y+unitAt C η y*(A+T*b))| ≤ _
  rw [abs_le] at h5 h6 h7 ⊢
  constructor <;> linarith only [h5.1,h5.2,h6.1,h6.2,h7.1,h7.2]
end

/- Vertical separation from the heights of the first encounters. -/
def level (K j : ℝ) := (K*j+j-K)/(K+j)

section
variable {q K j e A B r l T G H w d g C η i : ℝ}

lemma level_eq (hk : 10000 ≤ K) (hj : 13*K/10 ≤ j) :
    level K j*(K+j)=K*j+j-K := div_mul_cancel₀ _ (by linarith)

lemma level_gap (hk : 10000 ≤ K) (hj : 13*K/10 ≤ j) (hi : i ≤ 29*K/20) (hlt : j+2 ≤ i) :
    level K j+3/10 ≤ level K i := by
  have hp : 0<K := by linarith
  have hj' : 0<K+j := by linarith
  have hi' : 0<K+i := by linarith
  have h1 : (K+j)*(K+i) ≤ (5*K/2)*(5*K/2) :=
    mul_le_mul (by linarith) (by linarith) hi'.le (by linarith)
  have h2 : 2*(K^2+2*K) ≤ (i-j)*(K^2+2*K) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  apply le_of_mul_le_mul_right _ (mul_pos hj' hi')
  linarith only [congrArg (· * (K+i)) (level_eq hk hj),
    congrArg (· * (K+j)) (level_eq hk (show 13*K/10 ≤ i by linarith)),h1,h2,hp,sq_nonneg K]

lemma Crossing.model (p : Crossing q K j e A B r l T G H w d g z)
    (s : SizeAt q C η) :
    |(1+z+η)*level K j-(j+z-1)| ≤ 1/100 := by
  have u := p.toLarge
  have hk := u.pos
  have hj := p.jl
  have hi := p.ju
  have hK := u.big
  have he := level_eq hK hj
  have h0 : 1 ≤ level K j := by
    apply le_of_mul_le_mul_right _ (show 0<K+j by linarith)
    nlinarith
  have h1 : level K j ≤ 2*K := by
    apply le_of_mul_le_mul_right _ (show 0<K+j by linarith)
    nlinarith
  have h2 : |K*z-j| * |level K j-1| ≤ 1/50 := by
    rw [abs_of_nonneg (sub_nonneg.mpr h0)]
    linarith only [p.ratio.err,mul_le_mul_of_nonneg_left h1 (abs_nonneg (K*z-j)),
      abs_nonneg (K*z-j)]
  have h3 : η*level K j ≤ 1/1000 := by
    linarith only [mul_le_mul_of_nonneg_left h1 s.nonneg,s.lim,
      mul_le_mul_of_nonneg_right u.lin s.nonneg]
  have h4 := mul_nonneg s.nonneg (show 0 ≤ level K j by linarith)
  rw [←abs_mul,abs_le] at h2
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ hk <;>
    linarith only [he,h2.1,h2.2,mul_le_mul_of_nonneg_left h3 hk.le,
      mul_nonneg hk.le h4,hK]
end

section
variable {q K j e A B r l T G H w d g C η C' J : ℝ} {t : ℝ → ℝ}

lemma Crossing.derr (p : Crossing q K j e A B r l T G H w d g z) :
    |A+T*g-(j+z-1)*q| ≤ q/50 := by
  have u := p.toLarge
  have hq := u.qpos
  have ha := (p.a.bounds u (by linarith [p.jl,u.big]) (by linarith [p.ju,u.big])).2.2
  have hh : 0 ≤ z-1+g := by linarith [p.height.1]
  have he : 0 ≤ e+4-q := by linarith [p.el]
  have hd : d ≤ 1 := by linarith only [mul_le_mul_of_nonneg_right u.big p.db.1.le,p.db.2.2,p.db.1]
  rw [abs_le]
  constructor
  · linarith only [p.hit2,p.a.lo,mul_nonneg he hh,mul_nonneg p.gb.1.le hq.le,hd,hq]
  · linarith only [p.hit2,ha,mul_le_mul_of_nonneg_left p.height.2 he,
      mul_le_mul_of_nonneg_right p.gb.2.1 hq.le,p.db.1,p.eu,u.lin,u.big,u.sq]

lemma Crossing.vertical (p : Crossing q K j e A B r l T G H w d g z)
    (s : SizeAt q C η) (ht : Lips C t) :
    |t z+unitAt C η z*(A+T*g)-(t (5/4)+C*q*level K j)| ≤ C*q/25 := by
  have u := p.toLarge
  have hc := s.pos
  have hq := u.qpos
  have h1 := mul_le_mul_of_nonneg_right (p.model s) hq.le
  have h2 : |A+T*g-(1+z+η)*level K j*q| ≤ 3*q/100 := by
    have h0 : |((1+z+η)*level K j-(j+z-1))*q| ≤ 1/100*q := by
      rwa [abs_mul,abs_of_pos hq]
    rw [abs_le] at h0 ⊢
    constructor <;> linarith only [h0.1,h0.2,(abs_le.mp p.derr).1,(abs_le.mp p.derr).2]
  have h3 := mul_le_mul h2 (s.val p.zmem).2 (s.val p.zmem).1.le
    (show 0 ≤ 3*q/100 by positivity)
  have h4 : |(A+T*g-(1+z+η)*level K j*q)*unitAt C η z| ≤ 3*q/100*C := by
    rwa [abs_mul,abs_of_pos (s.val p.zmem).1]
  have h5 : |t z-t (5/4)| ≤ 100*C := by
    have h6 := ht z p.zmem (5/4) (by constructor <;> norm_num)
    apply h6.trans
    exact mul_le_of_le_one_right (by positivity) (abs_le.mpr
      ⟨by linarith [p.zmem.1],by linarith [p.zmem.2]⟩)
  have h7 := congrArg (· * (level K j*q)) (s.eq p.zmem)
  have h8 := mul_le_mul_of_nonneg_left (show 10000 ≤ q by linarith [u.lin,u.big]) hc.le
  rw [abs_le] at h4 h5 ⊢
  constructor <;> linarith only [h4.1,h4.2,h5.1,h5.2,h7,h8]

lemma block_decay (u : Large q K) (hc : 0<C') (hj : J ≤ 2*K) (hC : 100*K*C' ≤ C)
    {f : ℝ} (hf : 0 ≤ f) (hf' : f ≤ 101/100*q) :
    3*C'*J*f ≤ 7/100*C*q := by
  have hq := u.qpos
  have hk := u.pos
  have h1 : C'*J ≤ C/50 := by linarith only [mul_le_mul_of_nonneg_left hj hc.le,hC]
  have h2 : 0 ≤ C := le_trans (by positivity) hC
  linarith only [mul_le_mul h1 hf' hf (by positivity),mul_nonneg h2 hq.le]
end

/- Assemble the tree of nested regions, with two indices at each generation. -/
structure Mesh (q : ℝ) (K : ℕ) : Prop extends Window q K where
  hugeK : (10:ℝ)^200 ≤ K
  pow : ∃ n : ℕ, K=2^n
  dvd : 32 ∣ K

def row {K : ℕ} (i : Fin (K/16)) := 42*(K/32)+2*i.val+1
def repn {K : ℕ} (a : Fin K) := 30*K+a.val

section
variable {q f : ℝ} {K : ℕ}

lemma Mesh.dvd_eq (a : Mesh q K) : 32*(K/32)=K := Nat.mul_div_cancel' a.dvd

lemma Mesh.count (a : Mesh q K) : ((K/16:ℕ):ℝ)*16=K := by
  exact_mod_cast Nat.div_mul_cancel (show 16 ∣ K from dvd_trans (by decide : 16∣32) a.dvd)

lemma Mesh.pick (a : Mesh q K) (hf : q ≤ f) (hf' : f ≤ 101/100*q) :
    ∃ J : ℕ, Mesh f J ∧ K ≤ J ∧ J ≤ 2*K := by
  by_cases h : f<32*(K:ℝ)^5
  · exact ⟨K,⟨⟨a.big,a.low.trans hf,h⟩,a.hugeK,a.pow,a.dvd⟩,le_rfl,by omega⟩
  obtain ⟨n,hn⟩ := a.pow
  refine ⟨2*K,⟨⟨?_,?_,?_⟩,?_,⟨n+1,by rw [pow_succ,←hn,Nat.mul_comm]⟩,
    dvd_mul_of_dvd_right a.dvd _⟩,by omega,le_rfl⟩
  · push_cast;linarith only [a.big]
  · push_cast;linarith only [le_of_not_gt h]
  · push_cast
    linarith only [hf',a.high,a.toWindow.large.qpos]
  · push_cast;linarith only [a.hugeK,Nat.cast_nonneg (α:=ℝ) K]

lemma Mesh.rowprop (a : Mesh q K) (i : Fin (K/16)) :
    (row (K:=K) i).Coprime K ∧ 13*(K:ℝ)/10 ≤ row (K:=K) i ∧
    (row (K:=K) i:ℝ) ≤ 29*(K:ℝ)/20 ∧ 1 ≤ row (K:=K) i ∧ row (K:=K) i ≤ 2*K := by
  have hc : (row (K:=K) i).Coprime 2 := by
    apply Nat.coprime_two_right.mpr
    refine ⟨21*(K/32)+i.val,?_⟩
    unfold row;omega
  obtain ⟨n,hn⟩ := a.pow
  have hd := a.dvd_eq
  have h0 : (row (K:=K) i).Coprime K := hn.symm ▸ hc.pow_right n
  refine ⟨h0,?_,?_,?_,?_⟩
  · rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show 13*K ≤ row (K:=K) i*10 by unfold row;omega)
  · rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (show row (K:=K) i*20 ≤ 29*K by unfold row;omega)
  · unfold row;omega
  · unfold row;omega

lemma row_gap {i k : Fin (K/16)} (h : i<k) :
    (row (K:=K) i:ℝ)+2 ≤ row (K:=K) k := by
  exact_mod_cast (show row (K:=K) i+2 ≤ row (K:=K) k by unfold row;omega)

lemma repn_bounds (a : Fin K) :
    30*(K:ℝ) ≤ repn a ∧ (repn a:ℝ) ≤ 40*K := by
  constructor
  · exact_mod_cast (show 30*K ≤ repn a by unfold repn;omega)
  · exact_mod_cast (show repn a ≤ 40*K by unfold repn;omega)

lemma repn_gap {a b : Fin K} (h : a<b) : (repn a:ℝ)+1 ≤ repn b := by
  exact_mod_cast (show repn a+1 ≤ repn b by unfold repn;omega)
end

structure Node where
  q : ℝ
  K : ℕ
  C : ℝ
  η : ℝ
  slope : ℝ
  X : ℝ → ℝ
  t : ℝ → ℝ
  more : Bool
  mesh : Mesh q K
  size : SizeAt q C η
  sl : 0<slope
  su : 100*slope ≤ C*q
  cont : ContinuousOn X zone
  inputs : ∀ z∈zone, X z ∈ Set.Icc (1/2:ℝ) (2/3)
  lower : ∀ z∈zone, ∀ y∈zone, slope* |z-y| ≤ |X z-X y|
  lip : Lips C t
  seed : ∀ z∈zone, Seed (X z) (t z) (unitAt C η z) q K z more

namespace Node
variable (p : Node)
def U := p.slope/(2*(p.K:ℝ)^14)
def V := p.C*p.q/20
def ht := 3*p.C*p.K*p.q
def box : Set (ℝ × ℝ) :=
  {a | ∃ z∈zone, a.1=p.X z ∧ p.t z ≤ a.2 ∧ a.2 ≤ p.t z+p.ht}

lemma large : Large p.q p.K := p.mesh.toWindow.large
lemma kp : 0<(p.K:ℝ) := p.large.pos
lemma qp : 0<p.q := p.large.qpos
lemma cp : 0<p.C := p.size.pos
lemma hp : 0<p.ht := by
  have := p.cp
  have := p.qp
  have := p.kp
  unfold ht; positivity
lemma up : 0<p.U := div_pos p.sl (by have := p.kp; positivity)
lemma vp : 0<p.V := div_pos (mul_pos p.cp p.qp) (by norm_num)
lemma uv : p.U ≤ p.V := by
  have hk : 1 ≤ (p.K:ℝ)^14 := one_le_pow₀ (by linarith [p.large.big])
  have h := div_le_self p.sl.le (show 1 ≤ 2*(p.K:ℝ)^14 by linarith)
  unfold U V
  linarith only [h,p.su,p.sl]

structure Link (n : Node) : Prop where
  sub : n.box⊆p.box
  time : p.q+1 ≤ n.q
  vert : n.V ≤ p.V/2
  width : p.U ≤ (p.K:ℝ)^15*n.U
  depth : p.V ≤ 1000*p.K*n.V

structure Route (j : ℕ) (e A B r : ℝ) : Prop extends Align p.q p.K j e A B r where
  flight : ∀ z∈zone, CloseRatio p.K j z →
    Flight (p.X z) (p.t z) (unitAt p.C p.η z) p.q p.K e z A B

lemma route (i : Fin (p.K/16)) :
    ∃ e A B r, p.Route (row (K:=p.K) i) e A B r := by
  obtain ⟨hc,hj,hj',h1,h2⟩ := p.mesh.rowprop i
  have h0 : p.q ≤ startClock p.q p.more ∧ startClock p.q p.more ≤ p.q+3 := by
    unfold startClock; split <;> constructor <;> linarith
  obtain ⟨e,A,B,he,hf,ha,hb,m⟩ := startMerge p.large hc h1 h2 h0.1 h0.2
  have bp := (mul_pos p.kp p.qp).trans_le hb.lo
  refine ⟨e,A,B,(A-1)/B,⟨⟨p.large,hj,hj',he,hf,ha,hb,?_⟩,?_⟩⟩
  · rw [mul_div_cancel₀ _ bp.ne'];ring
  · intro z hz h
    exact m h (seed_start p.large h.lo h.hi (p.seed z hz))
end Node

namespace Node
variable {p n : Node}

lemma link_of (hsub : n.box⊆p.box) (hf : p.q+1 ≤ n.q) (hf' : n.q ≤ 101/100*p.q)
    (hC : p.C ≤ 1000*p.K*n.C) (hC' : 100*p.K*n.C ≤ p.C)
    (hJ : (n.K:ℝ) ≤ 2*p.K) (hs : n.slope=p.slope/(p.K:ℝ)^14) :
    p.Link n := by
  have hn := n.cp
  have hk := p.kp
  have hq := p.qp
  have hs' := p.sl
  refine ⟨hsub,hf,?_,?_,?_⟩
  · unfold V
    have h1 : 3*n.C ≤ p.C := by
      linarith only [mul_le_mul_of_nonneg_right p.large.big hn.le,hC',hn]
    linarith only [mul_le_mul_of_nonneg_right h1 hq.le,
      mul_le_mul_of_nonneg_left hf' hn.le,mul_pos hn hq]
  · have hp : 0<(n.K:ℝ) := n.kp
    have ht : (n.K:ℝ)^14 ≤ (p.K:ℝ)^15 := by
      have h1 := pow_le_pow_left₀ hp.le hJ 14
      linarith only [h1,mul_le_mul_of_nonneg_right p.mesh.big
        (show 0 ≤ (p.K:ℝ)^14 by positivity),show 0 ≤ (p.K:ℝ)^14 by positivity]
    unfold U
    rw [hs]
    field_simp
    exact ht
  · unfold V
    linarith only [mul_le_mul_of_nonneg_right hC hq.le,
      mul_le_mul_of_nonneg_left (show p.q ≤ n.q by linarith)
        (show 0 ≤ 1000*(p.K:ℝ)*n.C by positivity)]

lemma slope_bound (p : Node) {C f : ℝ} (hC : p.C ≤ 1000*p.K*C) (hc : 0<C)
    (hf : p.q+1 ≤ f) : 100*(p.slope/(p.K:ℝ)^14) ≤ C*f := by
  have hk := p.kp
  have hq := p.qp
  have ht : 1000*p.K ≤ (p.K:ℝ)^14 := by
    have hh : (p.K:ℝ)^2 ≤ (p.K:ℝ)^14 := pow_le_pow_right₀
      (by linarith [p.large.big]) (by decide)
    linarith only [hh,mul_le_mul_of_nonneg_right p.large.big hk.le,hk]
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [p.su,mul_le_mul_of_nonneg_right hC hq.le,
    mul_le_mul ht (mul_le_mul_of_nonneg_left (show p.q ≤ f by linarith) hc.le)
      (by positivity) (by positivity)]
end Node

namespace Node
variable {p n : Node} {j : ℕ} {e A B r : ℝ}

def Mark (p : Node) (j : ℕ) (e A B r : ℝ) (l : ℕ) (n : Node) :=
  ∀ a∈n.box, ∃ w d g z T H,
    Crossing p.q p.K j e A B r l T (1+(e+4)*(r-1)) H w d g z ∧ a.1=p.X z ∧
    |a.2-(p.t (5/4)+p.C*p.q*level p.K j)| ≤ 3/25*p.C*p.q

lemma Route.branch (b : p.Route j e A B r) (l : Fin p.K) :
    ∃ n, p.Link n ∧ p.Mark j e A B r (repn l) n := by
  let m := repn l
  let T := spanLen e m
  let G := 1+(e+4)*(r-1)
  let H := T-(e+4)*(1+1/B)
  let f := tick e m
  have h : Tune p.q p.K j e A B r m T G H :=
    ⟨b.toAlign,(repn_bounds l).1,(repn_bounds l).2,rfl,rfl,rfl⟩
  have hf : p.q+1 ≤ f := h.clock.1
  have hf' : f ≤ 101/100*p.q := h.clock.2
  have hf0 : 0 ≤ f := by linarith [p.qp]
  obtain ⟨J,mesh,_,hj⟩ := p.mesh.pick (by linarith : p.q ≤ f) hf'
  have hj' : (J:ℝ) ≤ 2*p.K := by exact_mod_cast hj
  obtain ⟨C,η,s,hC,hu,eq⟩ := h.resize p.size
  have hk := p.kp
  have hs := p.sl
  have hc : ContinuousOn (into r B G H) zone := by
    have hn : ∀ w∈zone, H*(1+w)+1≠0 := by
      intro w hw
      have hw' : 0<w := by linarith [hw.1]
      have hh := h.Hpos
      positivity
    unfold into deltaGap smallGap
    fun_prop (disch := assumption)
  have hmap : Set.MapsTo (into r B G H) zone zone := fun _ hw => (h.cross hw).zmem
  have hlo : ∀ w∈zone, ∀ v∈zone, p.slope/(p.K:ℝ)^14* |w-v| ≤ 
      |p.X (into r B G H w)-p.X (into r B G H v)| := by
    intro w hw v hv
    have ha := (h.cross hw).lower (h.cross hv) p.mesh.toWindow
    rw [sub_self,mul_zero,add_zero] at ha
    apply le_trans _ (p.lower _ (hmap hw) _ (hmap hv))
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left ha hs.le]
  let t := move p.t p.C p.η r B G H A T
  have hseed : ∀ w∈zone, Seed (p.X (into r B G H w)) (t w) (unitAt C η w) f J w true := by
    intro w hw
    have a := h.cross hw
    rw [←eq w hw]
    exact a.back hj' (by positivity) (b.flight _ a.zmem a.ratio)
  let n : Node := ⟨f,J,C,η,p.slope/(p.K:ℝ)^14,p.X ∘ into r B G H,t,true,mesh,s,
    by positivity,p.slope_bound hC s.pos hf,p.cont.comp hc hmap,
    fun _ hw => p.inputs _ (hmap hw),hlo,h.move_lip p.size hC p.lip,hseed⟩
  have decay : n.ht ≤ 7/100*p.C*p.q := block_decay p.large s.pos hj' hu hf0 hf'
  refine ⟨n,link_of ?_ hf hf' hC hu hj' rfl,?_⟩
  · rintro a ⟨w,hw,hx,hy,hz⟩
    have c := h.cross hw
    let z := into r B G H w
    let D := A+T*deltaGap G H w
    have hd : 0 ≤ D := c.disp.1
    have ha := p.size.val c.zmem
    have hi : unitAt p.C p.η z*D ≤ p.C*(2*p.K*p.q) :=
      mul_le_mul ha.2 c.disp.2.2 hd p.cp.le
    change p.t z+unitAt p.C p.η z*D ≤ a.2 at hy
    change a.2 ≤ p.t z+unitAt p.C p.η z*D+n.ht at hz
    refine ⟨z,c.zmem,hx,le_trans (le_add_of_nonneg_right (mul_nonneg ha.1.le hd)) hy,?_⟩
    unfold ht
    linarith only [hz,hi,decay,mul_le_mul_of_nonneg_left p.large.prod p.cp.le,
      mul_pos p.cp p.qp]
  · rintro a ⟨w,hw,hx,hy,hz⟩
    have c := h.cross hw
    refine ⟨_,_,_,_,_,_,c,hx,?_⟩
    have hv : |n.t w-(p.t (5/4)+p.C*p.q*level p.K j)| ≤ p.C*p.q/25 :=
      c.vertical p.size p.lip
    rw [abs_le] at hv ⊢
    constructor <;> linarith only [hv.1,hv.2,hy,hz,decay,mul_pos p.cp p.qp]
end Node

namespace Node

structure Split (p : Node) (kid : Fin (p.K/16) → Fin p.K → Node) : Prop where
  link : ∀ i k, p.Link (kid i k)
  across : ∀ i j, i<j → ∀ k l, ∀ a∈(kid i k).box, ∀ b∈(kid j l).box, p.V<dist a b
  along : ∀ i k l, k<l → ∀ a∈(kid i k).box, ∀ b∈(kid i l).box, p.U<dist a b

lemma split_exists (p : Node) : ∃ kid, p.Split kid := by
  choose e A B r h using p.route
  choose kid hs hm using fun i k => (h i).branch k
  refine ⟨kid,hs,?_,?_⟩
  · intro i j hij k l a ha b hb
    obtain ⟨_,_,_,_,_,_,u,_,ua⟩ := hm i k _ ha
    obtain ⟨_,_,_,_,_,_,v,_,vb⟩ := hm j l _ hb
    have hg := level_gap p.large.big u.jl v.ju (row_gap hij)
    have hc := mul_pos p.cp p.qp
    have hd : p.V<b.2-a.2 := by
      unfold V
      rw [abs_le] at ua vb
      linarith only [mul_le_mul_of_nonneg_left hg hc.le,ua.2,vb.1,hc]
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,abs_sub_comm a.2]
    exact hd.trans_le ((le_abs_self _).trans (le_max_right _ _))
  · intro i k l hkl a ha b hb
    obtain ⟨_,_,_,z,_,_,u,ua,_⟩ := hm i k _ ha
    obtain ⟨_,_,_,y,_,_,v,vb,_⟩ := hm i l _ hb
    have hg := u.split_l v p.mesh.toWindow (repn_gap hkl)
    have hx : p.U<p.slope* |z-y| := by
      have hk := p.kp
      unfold U
      rw [div_lt_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hg p.sl.le,p.sl]
    rw [Prod.dist_eq,Real.dist_eq,ua,vb]
    exact hx.trans_le ((p.lower _ u.zmem _ v.zmem).trans (le_max_left _ _))
end Node

/- A covering cost with horizontal exponent 3/50 and vertical exponent 48/50. -/
lemma depth_pow {K : ℝ} (hb : 10^200 ≤ K) :
    (1000*K)^(48/50:ℝ) ≤ K/16 := by
  have hk : 0<K := by linarith
  apply le_of_pow_le_pow_left₀ (by decide : (50:ℕ)≠0) (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity),show (48/50:ℝ)*(50:ℕ)=((48:ℕ):ℝ) by norm_num,
    Real.rpow_natCast,div_pow,mul_pow]
  rw [le_div_iff₀ (by positivity)]
  have h : (1000:ℝ)^48*16^50 ≤ K^2 := by
    exact le_trans (by norm_num : (1000:ℝ)^48*16^50 ≤ (10^200)^2) (pow_le_pow_left₀ (by positivity) hb 2)
  rw [show K^50=K^48*K^2 from pow_add K 48 2]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ K^48 by positivity)]

lemma width_pow {K : ℝ} (hb : 1 ≤ K) :
    (K^15)^(3/50:ℝ) ≤ K := by
  rw [← Real.rpow_natCast_mul (by linarith)]
  exact (Real.rpow_le_rpow_of_exponent_le hb (by norm_num : ((15:ℕ):ℝ)*(3/50) ≤ 1)).trans (Real.rpow_one _).le

lemma cut_growth {t s a r d : ℝ} (ht : 0<t) (hs : 0<s) (hr : 0<r)
    (ha : 1 ≤ a) (hb : t ≤ a*s) (hd : 0 ≤ d) :
    (min 1 (r/s))^d ≤ a^d * (min 1 (r/t))^d := by
  have hp : 0<a := by linarith
  rw [←Real.mul_rpow hp.le (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hd
  rw [mul_min_of_nonneg _ _ hp.le,mul_one]
  exact le_min ((min_le_left _ _).trans ha) ((min_le_right _ _).trans (by
    rw [← mul_div_assoc, div_le_div_iff₀ hs ht]
    linarith only [mul_le_mul_of_nonneg_left hb hr.le]))

structure Patch where
  S : Set (ℝ × ℝ)
  r : ℝ
  pos : 0<r
  bound : ∀ a∈S, ∀ b∈S, dist a b ≤ r

namespace Node
open scoped Classical
variable {p n : Node} {D : Patch}

def meets (p : Node) (D : Patch) := ∃ a∈p.box, a∈D.S
def weight (p : Node) (r : ℝ) :=
  (min 1 (r/p.U))^(3/50:ℝ) * (min 1 (r/p.V))^(48/50:ℝ)
def cost (p : Node) (D : Patch) := if p.meets D then p.weight D.r else 0

lemma wpos (p : Node) {r : ℝ} (hr : 0<r) : 0<p.weight r := by
  have := p.up
  have := p.vp
  unfold weight; positivity

lemma wle (p : Node) {r : ℝ} (hr : 0<r) : p.weight r ≤ 1 := by
  have := p.up
  have := p.vp
  unfold weight
  apply mul_le_one₀
  · exact Real.rpow_le_one (by positivity) (min_le_left _ _) (by norm_num)
  · positivity
  · exact Real.rpow_le_one (by positivity) (min_le_left _ _) (by norm_num)

lemma wfull {r : ℝ} (h : p.V ≤ r) : p.weight r=1 := by
  unfold weight
  rw [min_eq_left ((one_le_div p.up).mpr (p.uv.trans h)),
    min_eq_left ((one_le_div p.vp).mpr h),Real.one_rpow,Real.one_rpow,one_mul]

lemma cost_le (p : Node) (D : Patch) : 0 ≤ p.cost D ∧ p.cost D ≤ p.weight D.r := by
  unfold cost
  split <;> exact ⟨by first | exact (p.wpos D.pos).le | exact le_rfl,
    by first | exact le_rfl | exact (p.wpos D.pos).le⟩

lemma Link.grow (h : p.Link n) {r : ℝ} (hr : 0<r) :
    n.weight r ≤ ((p.K/16:ℕ):ℝ)*p.K*p.weight r ∧
    (p.U ≤ r → n.weight r ≤ ((p.K/16:ℕ):ℝ)*p.weight r) := by
  have hk : 1 ≤ (p.K:ℝ) := by linarith [p.large.big]
  have hp := p.up
  have hv := p.vp
  have hu := n.up
  have ht := n.vp
  have hm : (p.K:ℝ)/16=((p.K/16:ℕ):ℝ) := by linarith only [p.mesh.count]
  have ha : (min 1 (r/n.U))^(3/50:ℝ) ≤ p.K*(min 1 (r/p.U))^(3/50:ℝ) :=
    (cut_growth hp hu hr (one_le_pow₀ hk) h.width (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (width_pow hk) (by positivity))
  have hb : (min 1 (r/n.V))^(48/50:ℝ) ≤ ((p.K/16:ℕ):ℝ)*(min 1 (r/p.V))^(48/50:ℝ) :=
    (cut_growth hv ht hr (by linarith : (1:ℝ) ≤ 1000*p.K) h.depth (by norm_num)).trans
      (mul_le_mul_of_nonneg_right ((depth_pow p.mesh.hugeK).trans hm.le) (by positivity))
  unfold weight
  constructor
  · exact (mul_le_mul ha hb (by positivity) (by positivity)).trans (by apply le_of_eq; ring)
  intro he
  rw [min_eq_left ((one_le_div hp).mpr he),Real.one_rpow,one_mul]
  exact (mul_le_of_le_one_left (by positivity)
    (Real.rpow_le_one (by positivity) (min_le_left _ _) (by norm_num))).trans hb
end Node

lemma sum_unique_le {ι : Type} [Fintype ι] [LinearOrder ι] (f : ι → ℝ) (Q : ι → Prop)
    {B : ℝ} (hp : 0 ≤ B) (hd : ∀ i j, i<j → Q i → Q j → False)
    (hz : ∀ i, ¬Q i → f i=0) (hb : ∀ i, f i ≤ B) :
    ∑ i, f i ≤ B := by
  classical
  by_cases h : ∃ i, Q i
  · obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single i]
    · exact hb i
    · intro j _ hn
      apply hz
      intro hj
      rcases hn.lt_or_gt with h|h
      · exact hd j i h hj hi
      · exact hd i j h hi hj
    · simp
  · push Not at h
    rw [Finset.sum_eq_zero (fun i _ => hz i (h i))]
    exact hp

namespace Node
variable {p : Node} {kid : Fin (p.K/16) → Fin p.K → Node}

lemma Split.average (h : p.Split kid) (D : Patch) :
    ∑ i, ∑ k, (kid i k).cost D ≤ ((p.K/16:ℕ):ℝ)*p.K*p.cost D := by
  by_cases hm : p.meets D
  swap
  · have hz : ∀ i k, (kid i k).cost D=0 := by
      intro i k
      apply if_neg
      rintro ⟨a,ha,hb⟩
      exact hm ⟨a,(h.link i k).sub ha,hb⟩
    rw [show p.cost D=0 from if_neg hm]
    simp [hz]
  have hw : p.cost D=p.weight D.r := if_pos hm
  rw [hw]
  have hp := p.wpos D.pos
  rcases le_total D.r p.V with hv|hv
  · apply sum_unique_le _ (fun i => ∃ k, (kid i k).meets D) (by positivity)
    · rintro i j hij ⟨k,a,ha,ha'⟩ ⟨l,b,hb,hb'⟩
      exact (h.across i j hij k l a ha b hb).not_ge ((D.bound a ha' b hb').trans hv)
    · intro i hn
      apply Finset.sum_eq_zero
      intro k _
      exact if_neg (fun h => hn ⟨k,h⟩)
    intro i
    rcases le_total D.r p.U with hu|hu
    · apply sum_unique_le _ (fun k => (kid i k).meets D) (by positivity)
      · rintro k l hkl ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩
        exact (h.along i k l hkl a ha b hb).not_ge ((D.bound a ha' b hb').trans hu)
      · exact fun _ hn => if_neg hn
      · exact fun k => ((kid i k).cost_le D).2.trans ((h.link i k).grow D.pos).1
    calc
      _ ≤ ∑ _k : Fin p.K, ((p.K/16:ℕ):ℝ)*p.weight D.r :=
        Finset.sum_le_sum fun k _ => ((kid i k).cost_le D).2.trans
          (((h.link i k).grow D.pos).2 hu)
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring
  · rw [wfull hv]
    calc
      _ ≤ ∑ _i : Fin (p.K/16), ∑ _k : Fin p.K, (1:ℝ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
          ((kid i k).cost_le D).2.trans ((kid i k).wle D.pos)
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]
end Node

open scoped ENNReal

namespace Node
variable {p : Node} {kid : Fin (p.K/16) → Fin p.K → Node}

def total (p : Node) (D : ℕ → Patch) := ∑' m, ENNReal.ofReal (p.cost (D m))

lemma Split.cheap (h : p.Split kid) {D : ℕ → Patch} (ht : p.total D<1) :
    ∃ i k, (kid i k).total D<1 := by
  let M : ℝ≥0∞ := (↑(p.K/16:ℕ):ℝ≥0∞)*p.K
  have h1 : ∀ m, (∑' i, ∑' k, ENNReal.ofReal ((kid i k).cost (D m))) ≤ 
      M*ENNReal.ofReal (p.cost (D m)) := by
    intro m
    have ha := ENNReal.ofReal_le_ofReal (h.average (D m))
    have hn : ∀ i k, 0 ≤ (kid i k).cost (D m) := fun i k => ((kid i k).cost_le (D m)).1
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun k _ => hn i k)),
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast,ENNReal.ofReal_natCast] at ha
    simp only [tsum_fintype]
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => hn _ k)] at ha
    exact ha
  have h2 : (∑' i, ∑' k, (kid i k).total D) ≤ M*p.total D := by
    unfold total
    simp_rw [show ∀ i, (∑' k, ∑' m, ENNReal.ofReal ((kid i k).cost (D m)))=
      ∑' m, ∑' k, ENNReal.ofReal ((kid i k).cost (D m)) from fun _ => ENNReal.tsum_comm]
    rw [ENNReal.tsum_comm,←ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum h1
  have hk : 16 ≤ p.K := by
    exact_mod_cast (show (16:ℝ) ≤ p.K by linarith [p.large.big])
  have hn : 0<p.K/16 := by omega
  have hk' : 0<p.K := by omega
  have h3 : M*p.total D<M*1 :=
    ENNReal.mul_lt_mul_right (by unfold M; positivity) (by unfold M; finiteness) ht
  by_contra! hf
  have h4 := ENNReal.tsum_le_tsum (fun i => ENNReal.tsum_le_tsum (hf i))
  have h5 : M*1 ≤ ∑' i, ∑' k, (kid i k).total D := by
    simpa [M,tsum_fintype,nsmul_eq_mul] using h4
  exact h3.not_ge (h5.trans h2)
end Node

/- An infinite branch determines a point of the median-limit graph. -/
lemma start_state (hx : x ∈ Set.Icc (1/2:ℝ) (2/3)) :
    median (terms x 0)=x ∧ Queue 0 (terms x 1) x [3*x-1,1] := by
  obtain ⟨ha,hb⟩ := hx
  have hm : median (terms x 0) = x :=
    odd_med (a := [0]) (b := [1]) (List.Perm.refl _) rfl
      (by simp; linarith) (by simp; linarith)
  have hn : next (terms x 0) = 3*x-1 := by
    rw [next,hm,terms]
    simp
    ring
  refine ⟨hm,?_⟩
  rw [terms,hn,terms]
  refine ⟨[0],rfl,rfl,by simp; linarith,?_,?_,?_⟩
  · simp
    constructor <;> linarith
  · exact ((List.Perm.swap _ _ []).cons x).cons 0
  · simp
    ring

lemma Queue.advance (h : Queue i (terms x (2*i+1)) (median (terms x (2*i))) u) :
    median (terms x (2*i)) ≤ median (terms x (2*i+1)) ∧
    median (terms x (2*i+1)) ≤ median (terms x (2*i+2)) ∧
    ∃ v, Queue (i+1) (terms x (2*(i+1)+1)) (median (terms x (2*(i+1)))) v := by
  classical
  have hc := h
  obtain ⟨_,_,hu,_,hh,_,_⟩ := hc
  have hn : u.toFinset.Nonempty := by
    cases u with
    | nil => simp at hu
    | cons w v => exact ⟨w,List.mem_toFinset.mpr (List.mem_cons_self ..)⟩
  let y := u.toFinset.min' hn
  have hy : y∈u := List.mem_toFinset.mp (Finset.min'_mem _ _)
  have ht := hh y hy
  have hm : ∀ w∈u.erase y, y ≤ w :=
    fun w hw => Finset.min'_le _ _ (List.mem_toFinset.mpr (List.mem_of_mem_erase hw))
  obtain ⟨he,ho,_,_,h'⟩ := (h.perm (List.perm_cons_erase hy)).step hm _ rfl
  refine ⟨by linarith,by linarith,?_⟩
  rw [show 2*(i+1)=2*i+1+1 by omega,ho]
  exact ⟨_,h'⟩

lemma med_mono (hx : x ∈ Set.Icc (1/2:ℝ) (2/3)) :
    Monotone (fun n => median (terms x n)) := by
  have hs : ∀ i, ∃ u, Queue i (terms x (2*i+1)) (median (terms x (2*i))) u := by
    intro i
    induction i with
    | zero =>
      obtain ⟨h0,h1⟩ := start_state hx
      rw [Nat.mul_zero,h0]
      exact ⟨_,h1⟩
    | succ i ih => exact ih.choose_spec.advance.2.2
  apply monotone_nat_of_le_succ
  intro k
  obtain ⟨h0,h1,_⟩ := (hs (k/2)).choose_spec.advance
  rcases (show k=2*(k/2) ∨ k=2*(k/2)+1 by omega) with h|h
  · exact (congrArg (fun n => median (terms x n) ≤ median (terms x (n+1))) h).mpr h0
  · exact (congrArg (fun n => median (terms x n) ≤ median (terms x (n+1))) h).mpr h1

namespace Node
variable {p n : Node}

lemma foot (p : Node) {z : ℝ} (hz : z∈zone) : (p.X z,p.t z)∈p.box :=
  ⟨z,hz,rfl,le_rfl,le_add_of_nonneg_right p.hp.le⟩

lemma fiber (p : Node) {z : ℝ} (hz : z∈zone) (h : (p.X z,y)∈p.box) :
    y ≤ p.t z+p.ht := by
  obtain ⟨w,hw,he,_,hb⟩ := h
  change p.X z=p.X w at he
  have hs := p.lower z hz w hw
  rw [he,sub_self,abs_zero] at hs
  have hd : z=w := by
    by_contra hn
    exact (mul_pos p.sl (abs_pos.mpr (sub_ne_zero.mpr hn))).not_ge hs
  rw [hd];exact hb

lemma observed (p : Node) {z : ℝ} (hz : z∈zone) :
    ∃ i : ℕ, p.q=(i:ℝ)+3/2 ∧ median (terms (p.X z) (2*i))=p.t z := by
  obtain ⟨_,_,_,i,_,he,hm,_,_⟩ := p.seed z hz
  exact ⟨i,he,by simpa using hm⟩

lemma common (P : ℕ → Node) (h : ∀ k, (P k).Link (P (k+1))) :
    ∃ a∈limitGraph, ∀ k, a∈(P k).box := by
  let S (k : ℕ) := (P k).X '' zone
  have hsub : ∀ k, S (k+1)⊆S k := by
    rintro k _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw,he,_,_⟩ := (h k).sub ((P (k+1)).foot hz)
    exact ⟨w,hw,he.symm⟩
  have hn : ∀ k, (S k).Nonempty := fun k =>
    ⟨_,5/4,by constructor <;> norm_num,rfl⟩
  have hc : ∀ k, IsCompact (S k) := fun k =>
    (show IsCompact zone from isCompact_Icc).image_of_continuousOn (P k).cont
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    hsub hn (hc 0) (fun k => (hc k).isClosed)
  choose z hz he using (show ∀ k, ∃ z∈zone, (P k).X z=x from Set.mem_iInter.mp hx)
  have h0 := (P 0).inputs _ (hz 0)
  rw [he] at h0
  have hm := med_mono h0
  choose i hq hi using fun k => (P k).observed (hz k)
  have htime : ∀ k, k ≤ i k := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hl : (i k:ℝ)+1 ≤ i (k+1) := by linarith [(h k).time,hq k,hq (k+1)]
      have hl' : i k+1 ≤ i (k+1) := by exact_mod_cast hl
      omega
  have ha : Antitone (fun k => (P k).box) := antitone_nat_of_succ_le (fun k => (h k).sub)
  have hu : ∀ k m, median (terms x m) ≤ (P k).t (z k)+(P k).ht := by
    intro k m
    let j := k+m
    have hp : ((P j).X (z j),(P j).t (z j))∈(P k).box :=
      ha (show k ≤ j by unfold j;omega) ((P j).foot (hz j))
    rw [he,←he k] at hp
    have ht := (P k).fiber (hz k) hp
    rw [←hi j,he] at ht
    exact (hm (show m ≤ 2*i j by have := htime j;unfold j at *;omega)).trans ht
  let f := fun m => median (terms x m)
  have hb : BddAbove (Set.range f) := ⟨_,by rintro _ ⟨m,rfl⟩;exact hu 0 m⟩
  refine ⟨(x,⨆ m, f m),⟨⟨?_,?_⟩,tendsto_atTop_ciSup hm hb⟩,?_⟩
  · change 0 ≤ x; linarith [h0.1]
  · change x ≤ 1; linarith [h0.2]
  intro k
  refine ⟨z k,hz k,(he k).symm,?_,ciSup_le (hu k)⟩
  rw [←hi k,he]
  exact le_ciSup hb (2*i k)
end Node

namespace Node

lemma total_ge (forks : ∀ p : Node, ∃ kid, p.Split kid)
    (p : Node) (D : ℕ → Patch) (cover : limitGraph⊆⋃ i, (D i).S) :
    1 ≤ p.total D := by
  by_contra! ht
  let Good := {n : Node // n.total D<1}
  have step : ∀ n : Good, ∃ m : Good, n.val.Link m.val := by
    intro n
    obtain ⟨kid,hs⟩ := forks n.val
    obtain ⟨i,k,hk⟩ := hs.cheap n.property
    exact ⟨⟨kid i k,hk⟩,hs.link i k⟩
  choose g hg using step
  let F : ℕ → Good := Nat.rec ⟨p,ht⟩ (fun _ n => g n)
  let P : ℕ → Node := fun i => (F i).val
  have hl : ∀ k, (P k).Link (P (k+1)) := fun k => hg (F k)
  obtain ⟨a,ha,hb⟩ := common P hl
  obtain ⟨m,hm⟩ := Set.mem_iUnion.mp (cover ha)
  have hv : ∀ k : ℕ, (k:ℝ)*(P k).V ≤ p.V := by
    intro k
    induction k with
    | zero => rw [Nat.cast_zero,zero_mul];exact p.vp.le
    | succ k ih =>
      cases k with
      | zero => simpa [show P 0=p from rfl] using
          (show (P (0+1)).V ≤ (P 0).V from (hl 0).vert.trans (half_le_self (P 0).vp.le))
      | succ k =>
        have h : (1:ℝ) ≤ (k+1:ℕ) := by exact_mod_cast Nat.succ_pos k
        have h1 := mul_le_mul_of_nonneg_left (hl (k+1)).vert
          (Nat.cast_nonneg (α:=ℝ) (k+1))
        have h2 := mul_le_mul_of_nonneg_right h (P (k+1+1)).vp.le
        rw [Nat.cast_succ]
        linarith only [h1,h2,ih]
  obtain ⟨k,hk⟩ := exists_nat_gt (p.V/(D m).r)
  rw [div_lt_iff₀ (D m).pos] at hk
  have hkp : 0<(k:ℝ) := pos_of_mul_pos_left (p.vp.trans hk) (D m).pos.le
  have hf : (P k).V ≤ (D m).r := le_of_mul_le_mul_left ((hv k).trans hk.le) hkp
  have he : (P k).cost (D m)=1 :=
    (if_pos (show (P k).meets (D m) from ⟨a,hb k,hm⟩)).trans (wfull hf)
  have he' : ENNReal.ofReal ((P k).cost (D m)) ≤ (P k).total D :=
    ENNReal.le_tsum (f:=fun i => ENNReal.ofReal ((P k).cost (D i))) m
  rw [he,ENNReal.ofReal_one] at he'
  exact (F k).property.not_ge he'
end Node

/- Allow arbitrary covers, including sets of diameter zero. -/
open scoped NNReal
open Metric MeasureTheory

def expo : ℝ := 51/50

lemma expo_pos : 0<expo := by unfold expo;norm_num

namespace Node
lemma major (p : Node) {r : ℝ} (hr : 0<r) :
    p.weight r ≤ (r/p.U)^expo := by
  have hu := p.up
  have hv := p.vp
  have hs : min 1 (r/p.V) ≤ r/p.U :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_left hr.le hu p.uv)
  rw [show expo=(3/50:ℝ)+(48/50:ℝ) by unfold expo;norm_num, Real.rpow_add (by positivity)]
  exact mul_le_mul (Real.rpow_le_rpow (by positivity) (min_le_right _ _) (by norm_num))
    (Real.rpow_le_rpow (by positivity) hs (by norm_num)) (by positivity) (by positivity)

lemma pad (p : Node) (S : Set (ℝ × ℝ)) (h : ediam S ≤ 1) (ε : ℝ≥0) (he : 0<ε) :
    ∃ D : Patch, D.S=S ∧ ENNReal.ofReal (p.cost D) ≤ 
      (⨆ _ : S.Nonempty, ediam S ^ expo)/ENNReal.ofReal (p.U^expo)+(ε:ℝ≥0∞) := by
  have ht : ediam S≠⊤ := ne_of_lt (h.trans_lt ENNReal.one_lt_top)
  have hu := p.up
  have hd : ∀ a∈S, ∀ b∈S, dist a b ≤ (ediam S).toReal := by
    intro a ha b hb
    have hh := edist_le_ediam_of_mem ha hb
    rw [edist_dist] at hh
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
      (by rwa [ENNReal.ofReal_toReal ht])
  by_cases hz : ediam S=0
  · have hp : 0<(ε:ℝ) := by exact_mod_cast he
    let D : Patch := ⟨S,(ε:ℝ)*p.U,by positivity,by
      intro a ha b hb
      have hx := hd a ha b hb
      rw [hz,ENNReal.toReal_zero] at hx
      exact hx.trans (by positivity)⟩
    refine ⟨D,rfl,le_trans ?_ (le_add_self)⟩
    have hh : p.cost D ≤ (ε:ℝ) := by
      apply (p.cost_le D).2.trans
      rcases le_total 1 (ε:ℝ) with h1|h1
      · exact (p.wle D.pos).trans h1
      apply (p.major D.pos).trans
      change ((ε:ℝ)*p.U/p.U)^expo ≤ _
      rw [mul_div_cancel_right₀ _ hu.ne']
      exact (Real.rpow_le_rpow_of_exponent_ge hp h1
        (by unfold expo;norm_num : 1 ≤ expo)).trans (Real.rpow_one _).le
    exact (ENNReal.ofReal_le_ofReal hh).trans ENNReal.ofReal_coe_nnreal.le
  have hr := ENNReal.toReal_pos hz ht
  let D : Patch := ⟨S,_,hr,hd⟩
  have hn : S.Nonempty := Set.nonempty_iff_ne_empty.mpr (by rintro rfl; simp at hz)
  refine ⟨D,rfl,le_trans ?_ le_self_add⟩
  have hh := ENNReal.ofReal_le_ofReal ((p.cost_le D).2.trans (p.major D.pos))
  change _ ≤ ENNReal.ofReal (((ediam S).toReal/p.U)^expo) at hh
  rw [Real.div_rpow hr.le hu.le,ENNReal.ofReal_div_of_pos (by positivity),
    ← ENNReal.ofReal_rpow_of_pos hr,ENNReal.ofReal_toReal ht] at hh
  rw [iSup_pos hn]
  exact hh
end Node

lemma positive_measure (forks : ∀ p : Node, ∃ kid, p.Split kid) (p : Node) :
    Measure.hausdorffMeasure expo limitGraph≠0 := by
  let u := ENNReal.ofReal (p.U^expo)
  have hu : 0<u := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos p.up _)
  have hf : u≠∞ := ENNReal.ofReal_ne_top
  have half : (0:ℝ≥0∞)<1/2 := by norm_num
  intro he
  rw [Measure.hausdorffMeasure_apply] at he
  have h : (⨅ (S : ℕ → Set (ℝ × ℝ)) (_ : limitGraph⊆⋃ n, S n) (_ : ∀ n, ediam (S n) ≤ 1),
      ∑' n, ⨆ _ : (S n).Nonempty, ediam (S n) ^ expo) < (1/2:ℝ≥0∞)*u := by
    apply lt_of_le_of_lt _ (ENNReal.mul_pos half.ne' hu.ne')
    rw [← he]
    exact le_iSup₂_of_le 1 zero_lt_one le_rfl
  obtain ⟨S,h⟩ := iInf_lt_iff.mp h
  obtain ⟨hc,h⟩ := iInf_lt_iff.mp h
  obtain ⟨hd,h⟩ := iInf_lt_iff.mp h
  obtain ⟨ε,he,hε⟩ := ENNReal.exists_pos_sum_of_countable half.ne' ℕ
  choose D eq ht using fun n => p.pad (S n) (hd n) (ε n) (he n)
  have hl := Node.total_ge forks p D (by simp_rw [eq];exact hc)
  have hh := ENNReal.tsum_le_tsum ht
  rw [ENNReal.tsum_add] at hh
  simp_rw [div_eq_mul_inv] at hh
  rw [ENNReal.tsum_mul_right,←div_eq_mul_inv] at hh
  have hs := (ENNReal.div_lt_iff (Or.inl hu.ne') (Or.inl hf)).mpr h
  have heq := ENNReal.add_lt_add hs hε
  rw [ENNReal.add_halves] at heq
  exact heq.not_ge (hl.trans hh)

lemma finish_dim (forks : ∀ p : Node, ∃ kid, p.Split kid) (p : Node) :
    1<dimH limitGraph := by
  let d : ℝ≥0 := ⟨expo,expo_pos.le⟩
  apply lt_of_lt_of_le _ (le_dimH_of_hausdorffMeasure_ne_zero (d:=d) (positive_measure forks p))
  rw [← ENNReal.coe_one,ENNReal.coe_lt_coe]
  change (1:ℝ)<expo
  unfold expo;norm_num

/- Initialize the tree by a finite sequence of two-pop changes of coordinates. -/
def prepH (q z : ℝ) := 2+z+(q+4)^2/100
def prepT (x z a : ℝ) := 2*x-(2+z)*a
def Ready (x q z a : ℝ) :=
  View x (prepT x z a) a (prepH q z) q 0 [1,1+z]

section
variable {q a w : ℝ}

lemma Ready.change (h : Ready x q z a) (hq : 3/2 ≤ q) (hw : 5/4 ≤ w)
    (hz : z=q+1/(1+w)) : Ready x (q+2) w (a/(1+w)) := by
  let b := 1/(1+w)
  have hb : 0<b := by unfold b;exact div_pos (by norm_num) (by linarith)
  have he : b*(1+w)=1 := div_mul_cancel₀ _ (by linarith)
  have hu : b ≤ 4/9 := (div_le_iff₀ (by linarith : 0<1+w)).mpr (by linarith)
  change z=q+b at hz
  have hl : q+1 ≤ prepH q z := by unfold prepH;nlinarith
  unfold Ready at h
  have v := h.pop (by linarith) (by simp;linarith)
    (q+1) (q+2) (by ring) (by ring)
  have v' : View x (prepT x z a) a (prepH q z) (q+1) 1 [q+1,1+z,q+2] :=
    v.reorder (List.Perm.swap _ _ _)
  let P := 1+q+(q+1)*q
  have v2 := v'.pop hl (by simp;linarith) P (P+q) (by unfold P;ring) (by ring)
  let H := (q+1)+b*prepH (q+2) w
  have hH : H=2+z+b*(q+6)^2/100 := by
    unfold H prepH
    linarith only [he,hz]
  have h1 : H ≤ prepH q z := by
    unfold prepH
    linarith only [hH,mul_le_mul_of_nonneg_right hu (sq_nonneg (q+6)),hq,sq_nonneg q]
  have h2 : H ≤ P := by
    unfold P
    linarith only [hH,hz,hu,mul_le_mul_of_nonneg_right hu (sq_nonneg (q+6)),
      hq,show 9/4 ≤ q^2 by nlinarith]
  have v3 := (v2.lower h1).drop (by simp;constructor <;> linarith)
  have v4 : View x (prepT x z a+a*(q+1)) (a*b) (prepH (q+2) w) (q+1+1) 0 [1,1+w] := by
    apply v3.affine (q+1) 0 b _ hb le_rfl (by ring)
    simp only [List.map_cons,List.map_nil,List.cons.injEq]
    rw [he]; and_intros <;> first | trivial | linarith
  have ht : prepT x z a+a*(q+1)=prepT x w (a*b) := by
    unfold prepT
    linarith only [congrArg (a * ·) he,congrArg (a * ·) hz]
  rw [ht,show q+1+1=q+2 by ring,show a*b=a/(1+w) by unfold b;ring] at v4
  exact v4
end

structure Prep (q C η : ℝ) (X : ℝ → ℝ) : Prop where
  time : 3/2 ≤ q
  size : SizeAt q C η
  cap : C ≤ 1
  cont : ContinuousOn X (Set.Ici (5/4))
  inputs : ∀ z, 5/4 ≤ z → X z∈Set.Icc (1/2:ℝ) (2/3)
  diff : ∀ z, 5/4 ≤ z → ∀ y, 5/4 ≤ y →
    |X z-X y|=unitAt C η z * unitAt C η y * |z-y|
  ready : ∀ z, 5/4 ≤ z → Ready (X z) q z (unitAt C η z)

lemma prep_start : ∃ C η X, Prep (3/2) C η X := by
  let a := unitAt (1/2) (1/2)
  let X := fun z => (1+a z)/2
  have hs : ∀ z : ℝ, 5/4 ≤ z → 0<a z ∧ (3+2*z)*a z=1 := by
    intro z hz
    have he : 0<1+z+1/2 := by linarith
    unfold a unitAt
    refine ⟨by positivity,?_⟩
    rw [←mul_div_assoc,div_eq_iff he.ne'];ring
  have hx : ∀ z, 5/4 ≤ z → X z∈Set.Icc (1/2:ℝ) (2/3) := by
    intro z hz
    obtain ⟨hp,he⟩ := hs z hz
    unfold X; constructor <;> nlinarith
  refine ⟨1/2,1/2,X,le_rfl,⟨by norm_num,by norm_num,by norm_num⟩,by norm_num,?_,hx,?_,?_⟩
  · have h : ∀ z∈Set.Ici (5/4:ℝ), 1+z+1/2≠0 := fun z hz =>
      ne_of_gt (by linarith [show 5/4 ≤ z from hz])
    unfold X a unitAt
    fun_prop (disch := assumption)
  · intro z hz y hy
    obtain ⟨hp,he⟩ := hs z hz
    obtain ⟨hp',he'⟩ := hs y hy
    have hh : X z-X y=a z*a y*(y-z) := by
      unfold X
      linarith only [congrArg (· * a y) he,congrArg (· * a z) he']
    rw [hh,abs_mul,abs_of_pos (mul_pos hp hp'),abs_sub_comm y z]
  · intro z hz
    obtain ⟨hp,he⟩ := hs z hz
    have hl := hx z hz
    obtain ⟨hm,hq⟩ := start_state hl
    have ht : prepT (X z) z (a z)=X z := by unfold prepT X;linarith
    have h1 : X z+a z*1=3*X z-1 := by unfold X;ring
    have h2 : X z+a z*(1+z)=1 := by unfold X;linarith
    change Ready (X z) (3/2) z (a z)
    unfold Ready
    rw [ht]
    refine ⟨hp,0,[],by norm_num,by simpa using hm,by simp,?_⟩
    simp only [List.map_cons,List.map_nil,List.append_nil,mul_zero,add_zero,h1,h2]
    exact hq

lemma Prep.extend {q C η : ℝ} {X : ℝ → ℝ} (h : Prep q C η X) :
    ∃ C' η' X', Prep (q+2) C' η' X' := by
  let Z := fun w : ℝ => q+1/(1+w)
  let P := 1+q+η
  have hc := h.size.pos
  have ht := h.time
  have he := h.size.nonneg
  have hp : 1 ≤ P := by unfold P;linarith
  have hp' : 0<P := by linarith
  have hx : ∀ w : ℝ, 5/4 ≤ w → 0<1+w := by intros;linarith
  have hz : ∀ w : ℝ, 5/4 ≤ w → 5/4 ≤ Z w := by
    intro w hw
    unfold Z
    linarith only [ht,div_pos (by norm_num : (0:ℝ)<1) (hx w hw)]
  have eq : ∀ w : ℝ, 5/4 ≤ w → unitAt (C/P) (1/P) w=unitAt C η (Z w)/(1+w) := by
    intro w hw
    have h1 := hx w hw
    have h2 : 0<1+Z w+η := by linarith [hz w hw]
    have h3 : 0<1+w+1/P := by positivity
    unfold unitAt
    field_simp
    unfold P Z
    field_simp
    ring
  have hs : SizeAt (q+2) (C/P) (1/P) := by
    refine ⟨by positivity,by positivity,?_⟩
    rw [mul_one_div,div_le_iff₀ hp']
    unfold P;linarith
  refine ⟨C/P,1/P,X ∘ Z,by linarith,hs,(div_le_self hc.le hp).trans h.cap,?_,
    fun w hw => h.inputs _ (hz w hw),?_,?_⟩
  · apply h.cont.comp _ (show Set.MapsTo Z (Set.Ici (5/4)) (Set.Ici (5/4)) from
      fun w hw => hz w hw)
    have h1 : ∀ w∈Set.Ici (5/4:ℝ), 1+w≠0 := fun w hw => (hx w hw).ne'
    unfold Z;fun_prop (disch := assumption)
  · intro w hw v hv
    have h1 := hx w hw
    have h2 := hx v hv
    have h3 : |Z w-Z v|= |w-v| / ((1+w)*(1+v)) := by
      rw [show Z w-Z v=(v-w)/((1+w)*(1+v)) by unfold Z;field_simp;ring,
        abs_div,abs_of_pos (mul_pos h1 h2),abs_sub_comm v w]
    rw [Function.comp_apply,Function.comp_apply,h.diff _ (hz w hw) _ (hz v hv),
      h3,eq w hw,eq v hv]
    field_simp
  · intro w hw
    rw [eq w hw]
    exact (h.ready _ (hz w hw)).change ht hw rfl

lemma prepare (n : ℕ) : ∃ C η X, Prep (3/2+2*n) C η X := by
  induction n with
  | zero => simpa using prep_start
  | succ n ih =>
    obtain ⟨_,_,_,p⟩ := ih
    rw [show (3/2+2*((n+1:ℕ):ℝ))=3/2+2*n+2 by push_cast;ring]
    exact p.extend

section
variable {q C η : ℝ} {X : ℝ → ℝ} {K : ℕ}

lemma Prep.build (h : Prep q C η X) (m : Mesh q K) : Nonempty Node := by
  have u := m.toWindow.large
  have s := h.size
  have hc := s.pos
  have he := s.nonneg
  have he' : η ≤ 1 := by
    apply le_of_mul_le_mul_left _ u.qpos
    linarith only [s.lim,u.lin,u.big]
  have hu : ∀ z∈zone,C/4 ≤ unitAt C η z := by
    intro z hz
    apply le_of_mul_le_mul_left _ (show 0<1+z+η by linarith [hz.1])
    rw [s.eq hz]
    linarith only [mul_le_mul_of_nonneg_right (show 1+z+η ≤ 4 by linarith [hz.2]) hc.le]
  let t := fun z => prepT (X z) z (unitAt C η z)
  refine ⟨⟨q,K,C,η,(C/4)^2,X,t,false,m,s,by positivity,?_,
    h.cont.mono (fun _ hz => hz.1),fun z hz => h.inputs z hz.1,?_,?_,?_⟩⟩
  · linarith only [mul_le_mul_of_nonneg_right h.cap hc.le,
      mul_le_mul_of_nonneg_left (show 10 ≤ q by linarith [u.lin,u.big]) hc.le,hc]
  · intro z hz y hy
    rw [h.diff _ hz.1 _ hy.1,sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hu z hz) (hu y hy) (by positivity) (s.val hz).1.le) (abs_nonneg _)
  · intro z hz y hy
    have h1 : |X z-X y| ≤ C* |z-y| := by
      rw [h.diff _ hz.1 _ hy.1]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact (mul_le_of_le_one_right (s.val hz).1.le ((s.val hy).2.trans h.cap)).trans
        (s.val hz).2
    have h2 : |(1-η)*(unitAt C η z-unitAt C η y)| ≤ C* |z-y| := by
      rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ 1-η)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (s.lip hz hy)
    unfold t prepT
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,s.eq hz,s.eq hy,
      mul_nonneg hc.le (abs_nonneg (z-y))]
  · intro z hz
    refine ⟨0,by simp,?_⟩
    have h0 := h.ready _ hz.1
    unfold Ready at h0
    apply h0.lower
    unfold prepH
    linarith only [mul_le_mul_of_nonneg_right u.lin u.qpos.le,u.prod,u.qpos,hz.1]
end

lemma initial_node : Nonempty Node := by
  let K : ℕ := (2^7)^100
  have hK : (10:ℝ)^200 ≤ K := by
    unfold K; push_cast; norm_num
  have hb : (1000000000:ℝ) ≤ K := le_trans (by norm_num) hK
  have h : 1 ≤ (K:ℝ)^5 := one_le_pow₀ (by linarith only [hb])
  have hd : 32∣K := by
    change (2:ℕ)^5∣(2^7)^100
    rw [←pow_mul]
    exact pow_dvd_pow _ (by decide)
  have m : Mesh (3/2+2*((K^5:ℕ):ℝ)) K := by
    refine ⟨⟨hb,?_,?_⟩,hK,⟨7*100,(pow_mul 2 7 100).symm⟩,hd⟩ <;> push_cast <;> linarith only [h]
  obtain ⟨_,_,_,p⟩ := prepare (K^5)
  exact p.build m

lemma dimension_result : 1<dimH limitGraph := by
  obtain ⟨p⟩ := initial_node
  exact finish_dim Node.split_exists p

end
end OMA.S_arxiv_1806_10184

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_10184.main := by
  exact OMA.S_arxiv_1806_10184.dimension_result
